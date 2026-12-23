#!/usr/bin/env bash
# Git credential helper for pushing to github.com from this machine.
#
# The token is read at run time from the local credential vault; its value is
# never stored in this repository, in .git/config, or in the remote URL.
# Usage (set once per repository):
#   git config credential.helper /mnt/f/AI-math/markov-uniqueness/scripts/git-credential-github.sh
#
# On a machine without the vault, this helper simply outputs nothing and git
# falls back to its other credential sources.
set -u

[ "${1:-}" = "get" ] || exit 0

VAULT_FILE="${MARKOV_GH_TOKEN_FILE:-/mnt/dsh/凭据/github/pat-2026-12-21.txt}"
[ -r "$VAULT_FILE" ] || exit 0

token="$(tr -d '\r\n' < "$VAULT_FILE")"
[ -n "$token" ] || exit 0

printf 'protocol=https\n'
printf 'host=github.com\n'
printf 'username=x-access-token\n'
printf 'password=%s\n' "$token"
