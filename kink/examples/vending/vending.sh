#!/bin/sh
# vending.sh: another implementation of the vending machine vending.k defines, an interpreter of
# one session in POSIX sh and awk, for `kink-flow compare` (FLOW.toml, `[[implementation]]`).
#
# kink runs it once per case, writes one JSON request of kink-implementation/6 on its stdin, and
# reads one JSON answer from its stdout. The request gives the session's text as
# `inputs.PGM["$text"]`, and no case id; the answer is
# - `{"end": "final", "cells": {"credit": "C", "vended": "V"}, ...}`: the machine ran every
#   command, ending with the credit C and V items sold, each cell's content as K text (an `Int`
#   token), which the end view `till` compares with vending.k's `<credit>` and `<vended>`;
# - `{"end": "rejected", "message": "short by N", "refused": {"end": "unpaid"}, ...}`: it stopped
#   at a `buy` its credit does not cover, the end vending.k's `unpaid` declares;
# - `{"end": "rejected", "message": "..."}`: the text is no session (it does not parse);
# - `{"end": "could-not-apply", "reason": "..."}`: an integer this interpreter cannot hold
#   exactly (awk's numbers are doubles);
# - `{"end": "unavailable", "reason": "..."}`: awk is not on this host's PATH, so nothing ran.
# Every answer but the last two states `metrics.commands`, the commands the interpreter executed.
# Every answer states `readings`, the ids of the readings of K's open points its run took: `[]`,
# since this interpreter is no K tool and takes none.
#
# A session is commands separated by `;` (`coin N`, `slug N`, `buy P`, `refund`), N and P
# integers (`[+-]?[0-9]+`), between which spaces, tabs, line breaks and `//` and `/* */`
# comments may stand. A worn coin (`slug N`) is always returned: the machine may keep or return
# one, and this implementation is the machine that returns it.

if ! command -v awk >/dev/null 2>&1; then
  printf '%s\n' '{"end": "unavailable", "readings": [], "reason": "vending.sh needs awk, which is not on PATH"}'
  exit 0
fi

exec awk '
# A JSON string of `s`, quoted and escaped.
function quoted(s) {
  gsub(/\\/, "\\\\", s)
  gsub(/"/, "\\\"", s)
  gsub(/\n/, "\\n", s)
  gsub(/\r/, "\\r", s)
  gsub(/\t/, "\\t", s)
  gsub(/[[:cntrl:]]/, "?", s)
  return "\"" s "\""
}

# The JSON string that starts after the opening quote at `at` in `json`, unescaped. An escape of a
# control character other than a line feed, a carriage return or a tab (`\b`, `\f`, `\u00XX`)
# reads as `?`: no session holds such a character, so it does not parse either way.
function unescaped(json, at,    out, c, e) {
  out = ""
  while (at <= length(json)) {
    c = substr(json, at, 1)
    if (c == "\"") return out
    if (c == "\\") {
      e = substr(json, at + 1, 1)
      if (e == "n") out = out "\n"
      else if (e == "r") out = out "\r"
      else if (e == "t") out = out "\t"
      else if (e == "\"" || e == "\\" || e == "/") out = out e
      else out = out "?"
      at += (e == "u") ? 6 : 2
      continue
    }
    out = out c
    at++
  }
  return out
}

function answer(text) { print text; exit 0 }

function rejected(message) {
  answer("{\"end\": \"rejected\", \"readings\": [], \"message\": " quoted(message) ", \"metrics\": {\"commands\": 0}}")
}

# Split `text` into tokens: words[1..n], each a keyword, `;` or an integer; rejected where a
# character starts no token.
function lex(text,    at, c, rest, closing) {
  n = 0
  at = 1
  while (at <= length(text)) {
    c = substr(text, at, 1)
    rest = substr(text, at)
    if (c == " " || c == "\t" || c == "\n" || c == "\r") { at++; continue }
    if (substr(rest, 1, 2) == "//") {
      if (match(rest, /[\n\r]/)) at += RSTART; else at = length(text) + 1
      continue
    }
    if (substr(rest, 1, 2) == "/*") {
      closing = index(substr(rest, 3), "*/")
      if (closing == 0) rejected("the session does not parse: a comment opened at character " at " is not closed")
      at += closing + 3
      continue
    }
    if (match(rest, /^(coin|slug|buy|refund|;)/) || match(rest, /^[+-]?[0-9]+/)) {
      words[++n] = substr(rest, 1, RLENGTH)
      start[n] = at
      at += RLENGTH
      continue
    }
    rejected("the session does not parse: no command starts at character " at " (`" c "`)")
  }
}

function integer(word) { return word ~ /^[+-]?[0-9]+$/ }

# Parse words[1..n] as `Cmd (";" Cmd)*`, a `Cmd` being `coin N`, `slug N`, `buy P` or `refund`,
# into commands[1..m] and amounts[1..m].
function parse(    i, word) {
  m = 0
  i = 1
  while (1) {
    if (i > n) rejected("the session does not parse: it ends where a command is expected")
    word = words[i]
    if (word == "refund") { commands[++m] = word; i++ }
    else if (word == "coin" || word == "slug" || word == "buy") {
      if (i + 1 > n || !integer(words[i + 1]))
        rejected("the session does not parse: `" word "` at character " start[i] " is not followed by an integer")
      commands[++m] = word
      amounts[m] = words[i + 1]
      i += 2
    } else rejected("the session does not parse: `" word "` at character " start[i] " starts no command")
    if (i > n) return
    if (words[i] != ";")
      rejected("the session does not parse: `" words[i] "` at character " start[i] " follows a command with no `;` between them")
    i++
  }
}

# The integer `word` as an awk number, where awk holds it exactly; could-not-apply otherwise.
function amount(word,    digits) {
  digits = word
  sub(/^[+-]?0*/, "", digits)
  if (length(digits) > 15) beyond("the integer " word)
  return word + 0
}

function beyond(what) {
  answer("{\"end\": \"could-not-apply\", \"readings\": [], \"reason\": " quoted(what " has more than 15 digits, beyond the integers awk holds exactly") "}")
}

{ request = request $0 "\n" }

END {
  key = "\"PGM\":{\"$text\":\""
  at = index(request, key)
  if (at == 0) answer("{\"end\": \"could-not-apply\", \"readings\": [], \"reason\": \"the request has no session text (inputs.PGM)\"}")
  lex(unescaped(request, at + length(key)))
  parse()
  credit = 0
  vended = 0
  ran = 0
  for (i = 1; i <= m; i++) {
    if (commands[i] == "coin") credit += amount(amounts[i])
    else if (commands[i] == "slug") amount(amounts[i])
    else if (commands[i] == "buy") {
      price = amount(amounts[i])
      if (price > credit)
        answer("{\"end\": \"rejected\", \"readings\": [], \"message\": \"short by " sprintf("%.0f", price - credit) "\", \"refused\": {\"end\": \"unpaid\"}, \"metrics\": {\"commands\": " ran "}}")
      credit -= price
      vended++
    } else credit = 0
    if (credit > 999999999999999 || credit < -999999999999999) beyond("the credit after command " i)
    ran++
  }
  answer("{\"end\": \"final\", \"readings\": [], \"cells\": {\"credit\": \"" sprintf("%.0f", credit) "\", \"vended\": \"" vended "\"}, \"metrics\": {\"commands\": " ran "}}")
}
'
