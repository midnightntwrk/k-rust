#!/usr/bin/env bash
# Check local Lean imports directly so a new, unbuilt source file is visible.
set -eu
cd "$(dirname "$0")/.."
shopt -s globstar nullglob

awk '
function source(module) {
  gsub(/\./, "/", module)
  return module ".lean"
}
function visit(file,    deps, n, i) {
  if (file in reached) return
  reached[file] = 1
  n = split(imports[file], deps)
  for (i = 1; i <= n; i++) visit(deps[i])
}
FNR == 1 { depth = 0 }
FILENAME == "KcoreSpec.lean" && !depth && $1 == "--" && $2 == "closure-exclude" && NF >= 4 {
  excluded[source($3)] = 1
}
{
  # Only read the import header. Ignore line comments and nested block comments.
  line = $0
  code = ""
  while (match(line, /\/-|-\/|--/)) {
    token = substr(line, RSTART, 2)
    if (!depth) {
      code = code substr(line, 1, RSTART - 1) " "
      if (token == "--") { line = ""; break }
    }
    if (token == "/-") depth++
    if (token == "-/" && depth) depth--
    line = substr(line, RSTART + 2)
  }
  $0 = code (depth ? "" : line)
  if (!NF || $1 == "module" || $1 == "prelude") next
  i = 1
  while ($i == "public" || $i == "meta") i++
  if ($i != "import") nextfile
  for (i++; i <= NF; i++)
    if ($i ~ /^KcoreSpec\./) imports[FILENAME] = imports[FILENAME] " " source($i)
}
END {
  visit("KcoreSpec.lean")
  for (i = 1; i < ARGC; i++) {
    file = ARGV[i]
    if (!(file in reached) && !(file in excluded)) {
      print "closure: " file " is outside the import closure of KcoreSpec.lean"
      failed = 1
    }
  }
  exit failed
}' KcoreSpec.lean KcoreSpec/**/*.lean
