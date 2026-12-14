#!/bin/bash
# build a target and show only messages about FourteenCover files
export PATH=$HOME/.elan/toolchains/lean-v4.15.0/bin:$PATH
cd /home/claude/lean/FourteenCover
timeout ${2:-3000} lake build "$1" > /tmp/fcbuild.log 2>&1
status=$?
grep -n "error" /tmp/fcbuild.log | grep -v "^.*Replayed" | head -60
tail -3 /tmp/fcbuild.log
exit $status
