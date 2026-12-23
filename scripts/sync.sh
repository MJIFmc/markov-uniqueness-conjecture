#!/usr/bin/env bash
# Commit and push the repository to GitHub.
# Author identity is fixed to MJIF <MJIFmc@163.com> regardless of global git config.
#
# Usage:
#   scripts/sync.sh                     # auto message
#   scripts/sync.sh "feat: 形式化下降引理"   # explicit message
set -euo pipefail

REPO="/mnt/f/AI-math/markov-uniqueness"
cd "$REPO"

git config user.name "MJIF"
git config user.email "MJIFmc@163.com"

if [ -z "$(git status --porcelain)" ]; then
  echo "sync: nothing to commit"
  exit 0
fi

# Refuse to commit anything that looks like a credential.
if grep -rIlE 'ghp_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|gho_[A-Za-z0-9]{20,}|sk-[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}' . \
      --exclude-dir=.git --exclude=sync.sh; then
  echo "sync: secret-like string found in working tree; aborting" >&2
  exit 1
fi

msg="${1:-chore: sync $(date +%F)}"
git add -A
git commit -q -m "$msg"
GIT_TERMINAL_PROMPT=0 git push -q origin main
git log --format='sync: pushed %h %an <%ae> %s' -n 1
