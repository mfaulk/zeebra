#!/bin/bash
# file-issue.sh TITLE BODYFILE LABELS PRIORITY(High|Medium|Low): file, add to board #7, set Priority and Status Todo.
set -euo pipefail
url="$(gh issue create --repo mfaulk/zeebra --title "$1" --body-file "$2" --label "$3")"
case "$4" in High) opt=49b808f8 ;; Medium) opt=1b6ac6c5 ;; *) opt=cef0662a ;; esac
item="$(gh project item-add 7 --owner mfaulk --url "$url" --format json --jq .id)"
gh project item-edit --id "$item" --project-id PVT_kwHOABTRqc4Bp4Jk --field-id PVTSSF_lAHOABTRqc4Bp4JkzhowG3I --single-select-option-id "$opt" > /dev/null
gh project item-edit --id "$item" --project-id PVT_kwHOABTRqc4Bp4Jk --field-id PVTSSF_lAHOABTRqc4Bp4JkzhoRuKA --single-select-option-id f75ad846 > /dev/null
echo "$url priority=$4 item=$item"
