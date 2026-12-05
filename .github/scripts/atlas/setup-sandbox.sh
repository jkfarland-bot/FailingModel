#!/usr/bin/env bash
set -euo pipefail

sudo apt-get update -qq
sudo apt-get install -y bubblewrap zstd
if ! bwrap --unshare-all --ro-bind / / --proc /proc --dev /dev -- true; then
  sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
fi
bwrap --unshare-all --ro-bind / / --proc /proc --dev /dev -- true

if [[ -n "${1:-}" ]]; then
  # This file lives on the disposable Ubuntu Actions runner.
  swapfile=$(mktemp "$RUNNER_TEMP/atlas-swap-XXXXXX")
  fallocate -l "$1" "$swapfile"
  sudo mkswap "$swapfile"
  sudo swapon "$swapfile"
fi
free -h
df -h "$RUNNER_TEMP"
