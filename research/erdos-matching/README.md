# Erdős matching threshold attainment

Lean verifies the attainment clause in the frozen proposition for every admissible triple. The two candidate families consist of all edges on a vertex set of size `r*k-1` and all edges meeting a fixed set of size `k-1`. Their cardinalities are the two terms in the threshold. In a matching, the edge union in the first construction and the union of the intersections with the fixed set in the second construction are too large for the corresponding vertex sets.

The complement map also gives the two-color rainbow bound when the vertex count is twice the uniformity. If every edge of one color meets every edge of the other, the first family and the complements of the second family are disjoint in the set of all edges. Their total size is at most the middle binomial coefficient.

At the boundary `n = r*k`, Lean also verifies the upper bound. Permuting the vertices of one fixed partition gives `k` pairwise disjoint `r`-sets. At most `k-1` of those sets belong to a family without a `k`-matching. Counting the incidences by the chosen part and using equal fibers under relabeling bounds the family by `(r*k-1).choose r`.

Lean 4.35.0 with the Mathlib revision in `lean/environment` checked both results. From the checkout root, with that environment prepared, run these commands using a POSIX shell.

```sh
root=$(pwd)
proof="$root/research/erdos-matching"
target="$root/lean/targets/proposition"
lean_paths=$(cd "$root/lean/environment" && lake env printenv LEAN_PATH)
export LEAN_PATH="$proof:$target:$lean_paths"
cd "$proof"
lean +leanprover/lean4:v4.35.0 --trust=0 --root="$target" -o "$target/Target.olean" "$target/Target.lean"
lean +leanprover/lean4:v4.35.0 --trust=0 -o RainbowMatching.olean RainbowMatching.lean
lean +leanprover/lean4:v4.35.0 --trust=0 -o ErdosMatchingAttainment.olean ErdosMatchingAttainment.lean
lean +leanprover/lean4:v4.35.0 --trust=0 -o ErdosMatchingPartition.olean ErdosMatchingPartition.lean
lean +leanprover/lean4:v4.35.0 --trust=0 FrozenAttainment.lean
```

The general upper-bound clause remains open in this development. See Erdős’s original threshold constructions in the registered source and Zhi Ling’s fixed edition for the rainbow statement and the newer results. [Zhi Ling, arXiv v1](https://arxiv.org/pdf/2612.27190v1)
