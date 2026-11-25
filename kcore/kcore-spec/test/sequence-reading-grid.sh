#!/usr/bin/env bash
# Pin the four t344 verdicts, with the two other default readings selected.
set -euo pipefail
cd "$(dirname "$0")/.."

fixture=test/fixtures/kk-t344-pred-user-equation-false/definition.kore
ctor='kk:t396-ctor-attribute-alone#no-confusion'
blocks='kk:t03-applied-rule-blocks#applied-blocks'
functional='kk:t397-functional-attribute-alone#functional-axiom'
sequences='kk:t104-kseq-attributes#free-sequences'
for attr in off on; do
  for seq in off on; do
    keys="$ctor"
    if [[ $attr == on ]]; then keys+=",$functional"; fi
    keys+=",$blocks"
    if [[ $seq == on ]]; then keys+=",$sequences"; fi
    lake exe tiecount "--readings=$keys" "$fixture" |
      jq -ce --arg attr "$attr" --arg seq "$seq" --arg functional "$functional" '
        {functionalAttr:$attr, kFreeSequences:$seq, read, accepted, reject:.complete.reject}
        | (if $attr == "on" then {kind:"unsupported", part:"reading", what:("no model under " + $functional)}
           else {part:"cons", rule:"Cons-Fun", label:"cons-fun kseq"} end) as $expected
        | if .read == "ok" and .accepted == false and .reject == $expected then .
          else error("unexpected t344 verdict: " + tostring) end'
  done
done
