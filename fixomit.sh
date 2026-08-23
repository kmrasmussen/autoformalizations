#!/usr/bin/env bash
# Move any "omit ... in" line that is followed by a blank line to after the blank line(s).
F=/tmp/wt-ent4/policy-gradient/PolicyGradient/Proofs/Ent4.lean
awk '
{ lines[NR]=$0 } END {
  n=NR
  for(i=1;i<=n;i++){
    if (lines[i] ~ /^omit .* in$/ && lines[i+1] ~ /^[[:space:]]*$/) {
      # print blank(s) first, then the omit line right before the next non-blank
      j=i+1
      while (j<=n && lines[j] ~ /^[[:space:]]*$/) { print lines[j]; j++ }
      print lines[i]
      i=j-1
    } else print lines[i]
  }
}' "$F" > /tmp/wt-ent4/fixed && mv /tmp/wt-ent4/fixed "$F"
