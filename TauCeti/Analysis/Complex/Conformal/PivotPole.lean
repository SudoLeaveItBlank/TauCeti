/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.ValueDistribution.Disc.PivotMap
public import TauCeti.Analysis.Meromorphic.Basic

/-!
# Poles of the pivot rational expression

For `N ≥ 2`, consider the rational expression `z ↦ z^N/(z^N - 1)`. In Lean the value at `z^N = 1`
is `0`, because division by zero is `0`; this agrees with the totalized pivot map of §9.7, and the
expression is definitionally `TauCeti.pivotMap N` of main's
`TauCeti.Analysis.Complex.ValueDistribution.Disc.PivotMap` (`pivotMap_eq`). On the guard
`z^N ≠ 1` the expression is analytic (`analyticAt_pivotMap`), while at every `N`th root of unity
`ζ` it has a simple pole (`meromorphicOrderAt_pivotMap_eq_neg_one`) and is in particular not
analytic. Consequently the set of non-analytic points (the poles) of the expression is exactly the
set of `N`th roots of unity.

## Main results

* `TauCeti.analyticAt_pivotRat_of_pow_ne_one`: analyticity off the roots of unity (main's
  `analyticAt_pivotMap`, transported along `pivotMap_eq`).
* `TauCeti.not_analyticAt_pivotRat_of_pow_eq_one`: non-analyticity at every root of unity for
  `N ≥ 2` (from main's `meromorphicOrderAt_pivotMap_lt_zero_iff` and
  `AnalyticAt.meromorphicOrderAt_nonneg`).
* `TauCeti.poleSet_pivotRat`: the set of non-analytic points is `{x | x^N = 1}` for `N ≥ 2`.
-/

public section

noncomputable section

namespace TauCeti

/-- Off the roots of unity, the pivot rational expression `z ↦ z^N/(z^N - 1)` is analytic. -/
theorem analyticAt_pivotRat_of_pow_ne_one {N : ℕ} {x : ℂ} (hx : x ^ N ≠ 1) :
    AnalyticAt ℂ (fun z : ℂ => z ^ N / (z ^ N - 1)) x := by
  rw [← pivotMap_eq N]
  exact analyticAt_pivotMap hx

/-- At every `N`th root of unity and `N ≥ 2`, the pivot rational expression is not analytic: it has
a simple pole there (`meromorphicOrderAt_pivotMap_eq_neg_one`), whereas an analytic function has
nonnegative meromorphic order. -/
theorem not_analyticAt_pivotRat_of_pow_eq_one {N : ℕ} (hN : 2 ≤ N) {ζ : ℂ} (hζ : ζ ^ N = 1) :
    ¬ AnalyticAt ℂ (fun z : ℂ => z ^ N / (z ^ N - 1)) ζ := by
  intro h
  rw [← pivotMap_eq N] at h
  have hnonneg : 0 ≤ meromorphicOrderAt (pivotMap N) ζ := h.meromorphicOrderAt_nonneg
  have hlt : meromorphicOrderAt (pivotMap N) ζ < 0 :=
    (meromorphicOrderAt_pivotMap_lt_zero_iff (by omega)).2 hζ
  exact (not_lt_of_ge hnonneg) hlt

/-- For `N ≥ 2`, the set of non-analytic points of the pivot rational expression is exactly the
set of `N`th roots of unity. -/
theorem poleSet_pivotRat {N : ℕ} (hN : 2 ≤ N) :
    {x : ℂ | ¬ AnalyticAt ℂ (fun z : ℂ => z ^ N / (z ^ N - 1)) x} = {x : ℂ | x ^ N = 1} := by
  ext x
  constructor
  · intro hx
    by_contra h
    exact hx (analyticAt_pivotRat_of_pow_ne_one h)
  · intro hx
    exact not_analyticAt_pivotRat_of_pow_eq_one hN hx

end TauCeti
