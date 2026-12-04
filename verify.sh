#!/usr/bin/env bash
# Verifies, for every receipt in receipts/:
#   1. each proof file here is byte-identical to the file the site receipted (git blob + SHA-256 in the manifest),
#   2. the manifest carries a valid SSH signature (namespace lefttosolve-submit) by a key currently
#      published at https://github.com/<handle>.keys.
# Requires: bash, python3, git, ssh-keygen (OpenSSH >= 8.2), curl.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
status=0
for r in receipts/*.json; do
  python3 -I - "$r" "$tmp" <<'PY'
import json, sys
d = json.load(open(sys.argv[1])); t = sys.argv[2]
open(t + "/manifest", "w").write(d["manifest"])
open(t + "/sig", "w").write(d["signature"])
open(t + "/handle", "w").write(d["handle"])
PY
  handle=$(cat "$tmp/handle")
  echo "== $r (handle $handle)"
  # 1. file hashes
  while read -r kw path blob sha; do
    [ "$kw" = file ] || continue
    if [ ! -f "$path" ]; then echo "  MISSING $path"; status=1; continue; fi
    gb=$(git hash-object --no-filters "$path"); sh=$(sha256sum "$path" | cut -d' ' -f1)
    if [ "$gb" = "$blob" ] && [ "$sh" = "$sha" ]; then echo "  OK   $path"; else echo "  DIFF $path"; status=1; fi
  done < "$tmp/manifest"
  # 2. signature against the handle's GitHub keys
  curl -fsS "https://github.com/$handle.keys" | sed "s/^/$handle /" > "$tmp/allowed"
  if ssh-keygen -Y verify -f "$tmp/allowed" -I "$handle" -n lefttosolve-submit -s "$tmp/sig" < "$tmp/manifest"; then :; else status=1; fi
done
exit $status
