#!/usr/bin/env bash
# Pin the four t344 verdicts, with the two other default readings selected.
set -euo pipefail
cd "$(dirname "$0")/.."

fixture=test/fixtures/kk-t344-pred-user-equation-false/definition.kore
ctor='kk:t396-ctor-attribute-alone#no-confusion'
blocks='kk:t03-applied-rule-blocks#applied-blocks'
functional='kk:t397-functional-attribute-alone#functional-axiom'
coverage='kk:t396-ctor-attribute-alone#constructors-for-sort'
for attr in off on; do
  for cover in off on; do
    keys="$ctor"
    if [[ $attr == on ]]; then keys+=",$functional"; fi
    keys+=",$blocks"
    if [[ $cover == on ]]; then keys+=",$coverage"; fi
    lake exe tiecount "--readings=$keys" "$fixture" |
      jq -ce --arg attr "$attr" --arg cover "$cover" --arg functional "$functional" '
        {functionalAttr:$attr, ctorsForSort:$cover, read, accepted, reject:.complete.reject}
        | (if $attr == "on" then {kind:"unsupported", part:"reading", what:("no model under " + $functional)}
           else {part:"cons", rule:"Cons-Fun", label:"cons-fun kseq"} end) as $expected
        | if .read == "ok" and .accepted == false and .reject == $expected then .
          else error("unexpected t344 verdict: " + tostring) end'
  done
done
