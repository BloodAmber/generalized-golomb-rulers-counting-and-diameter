# Lean 4 verification scope

Run these commands in this directory with Lean 4.19.0. All three files use only the bundled Lean libraries.

```sh
lean Greedy.lean
lean ShortMass.lean
lean TwoCandidates.lean
```

Each file prints the axioms of the main results. The proof terms use only standard Lean foundations (propositional extensionality, quotient soundness and, in the first file, classical choice). No admitted proofs, custom axioms or native evaluation are used.

## [Greedy.lean](Greedy.lean)

The input is a list of positive gaps. The function `segSums` lists sums of all nonempty contiguous segments with multiplicity. These are the differences of the corresponding partial sums. Theorems `greedy_lower_bound_of_segSums` and `greedy_eq_iff_perm_of_segSums` prove the diameter lower bound and characterize equality under arbitrary distance capacities. Theorems `lm_ruler_lower_bound` and `lm_ruler_eq_iff_perm` specialize this to the explicit cubic expression and inventory in [Part II](../optimal.md). The exact excess identity gives the sum of the two nonnegative penalties for unused cheap gaps and gaps above the cutoff.

## [ShortMass.lean](ShortMass.lean)

Theorem `RulerMass.short_mass` proves the finite weighted pair-plus-triple inequality in [Part III, Section 4](../superlinear.md) in a denominator-cleared form. For its application take L to list the occupied letters once, a to vanish elsewhere and peak to bound a. Use a common integer scaling of the normalized rational weights h from Section 2 via the rational ratios $a_i/A=h_{T-i}-h_{T-i-1}$, with $h_0=0$. The two masses are homogeneous of degree two. D clears the remaining middle-letter denominators. The hypothesis clearDenom specifies the triple contribution r for each middle letter after that multiplication.

For d = T + u, the pair term uses x > u. In a triple the last letter is d − x − y. The restrictions x + y ≥ T and x ≤ u enforce the two adjacent-sum constraints. The program checks the algebraic inequality on lists of natural weights. The interpretation in terms of stationary paths and the normalization argument are in the manuscript.

## [TwoCandidates.lean](TwoCandidates.lean)

Theorem `RulerLong.at_most_two` proves the deterministic packing bound used in the long-distance estimates in all three parts. If partial sums are strictly increasing and every two-gap sum is at least T, the list of earlier marks compatible with a new gap in an interval of width less than T has length at most two.

## Limits

These are partial formalizations. The existence of extremizers, probabilistic estimates, asymptotic counting and limit laws in Theorems 1–6 have human-readable proofs in the manuscript and are not claimed to be kernel-checked. The Python checks are independent finite tests.
