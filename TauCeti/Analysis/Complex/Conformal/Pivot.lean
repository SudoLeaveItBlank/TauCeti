/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.ValueDistribution.Disc.PivotMap

/-!
# Basic values of the pivot rational function

For `N : ℕ`, the pivot rational function of `ConformalMappingPartII` §9.7 is
`p_N(x) = x^N / (x^N - 1)` on `ℂ \ μ_N`, totalized at the `N`th roots of unity by Lean's
division (`pivotMap N x = 0` when `x^N = 1`). The definition, its analyticity and pole theory,
the partial-fraction expansion and the characteristic comparisons against the `N`th power are
now provided on main by `TauCeti.Analysis.Complex.ValueDistribution.Disc.PivotMap`
(`TauCeti.pivotMap` and its API); this package reuses that API rather than restating it.

This file records the concrete values used to sanity-check the totalization:
`p_2(2) = 4 / 3` and `p_2(1) = 0` (at the pole `1` of `p_2`).

## Main results

* `TauCeti.pivotMap_two_two`: `p_2(2) = 4/3`.
* `TauCeti.pivotMap_two_one`: the totalized value at `x = 1`, a genuine pole of `p_2`, is `0`.
-/

public section

noncomputable section

open Complex

namespace TauCeti

/-- `p_2(2) = 4/3`. -/
theorem pivotMap_two_two : pivotMap 2 2 = 4 / 3 := by
  norm_num [pivotMap_def]

/-- The totalized value at `x = 1`, a genuine pole of `p_2`, is `0`. -/
theorem pivotMap_two_one : pivotMap 2 1 = 0 := by
  norm_num [pivotMap_def]

end TauCeti
