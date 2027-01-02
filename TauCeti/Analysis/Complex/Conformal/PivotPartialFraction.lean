/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.Analysis.Complex.Conformal.PivotRootCount
public import TauCeti.Analysis.Complex.ValueDistribution.Disc.PivotMap

/-!
# The pivot fraction-sum identity

For `N ≥ 2` and `x^N ≠ 1`, the pivot rational function satisfies
`p_N(x) = x^N / (x^N - 1) = (x / N) * ∑_{i < N} 1 / (x - ζ^i)`, where
`ζ = exp (2πi/N)` is a primitive `N`th root of unity. The roots `ζ^i` (`i < N`) are the `N`
distinct `N`th roots of unity.

Main's `TauCeti.Analysis.Complex.ValueDistribution.Disc.PivotMap` states the partial-fraction
expansion in the `nthRootsFinset` form (`TauCeti.pivotMap_eq_div_mul_sum`). This file records the
explicit primitive-root form over `Finset.range N`. The root-sum identity
`∑_{i < N} 1/(x - ζ^i) = N x^(N-1)/(x^N - 1)` is proved from the factorization
`z^N - 1 = ∏_{i < N} (z - ζ^i)` and its logarithmic derivative at `x`; the pivot identity is then
obtained from main's `pivotMap_eq_div_mul_sum` by reindexing the `nthRootsFinset` sum over
`Finset.range N` through the root-set equality `image_primitiveRoot_pow_eq_rootSet` and
`primitiveRoot_pow_injOn`.

## Main results

* `TauCeti.sum_inv_sub_primitiveRoot_eq`:
  `∑ i ∈ range N, 1/(x - ζ^i) = N * x^(N-1)/(x^N - 1)`.
* `TauCeti.pivotMap_sum_inv_eq`:
  `x^N/(x^N - 1) = (x/N) * ∑ i ∈ range N, 1/(x - ζ^i)`.
* `TauCeti.primitiveRoot_pow_injOn`: the roots `ζ^i` for `i < N` are distinct.
-/

public section

noncomputable section

open Complex Finset Polynomial
open scoped Topology

namespace TauCeti

/-- The primitive `N`th root of unity `ζ = exp (2πi/N)`. -/
noncomputable def pivotRoot (N : ℕ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi) / N)

private lemma isPrimitiveRoot_pivotRoot {N : ℕ} (hN : 0 < N) :
    IsPrimitiveRoot (pivotRoot N) N := by
  have h := Complex.isPrimitiveRoot_exp N (by omega)
  unfold pivotRoot
  convert h using 2
  ring

/-- The values `ζ^i` for `i < N` are distinct. -/
theorem primitiveRoot_pow_injOn {N : ℕ} (hN : 2 ≤ N) :
    Set.InjOn (fun i : ℕ => pivotRoot N ^ i) (Finset.range N) :=
  (isPrimitiveRoot_pivotRoot (by omega)).injOn_pow

/-- **The root-sum identity for the roots of unity.**
For `N ≥ 2` and `x^N ≠ 1`,
`∑_{i < N} 1/(x - ζ^i) = N * x^(N-1)/(x^N - 1)`. -/
theorem sum_inv_sub_primitiveRoot_eq {N : ℕ} (hN : 2 ≤ N) {x : ℂ} (hx : x ^ N ≠ 1) :
    ∑ i ∈ Finset.range N, 1 / (x - pivotRoot N ^ i) =
      (N : ℂ) * x ^ (N - 1) / (x ^ N - 1) := by
  have hNpos : 0 < N := by omega
  have hζ : IsPrimitiveRoot (pivotRoot N) N := isPrimitiveRoot_pivotRoot hNpos
  have hζpow (i : ℕ) : (pivotRoot N ^ i) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hne (i : ℕ) : x - pivotRoot N ^ i ≠ 0 := by
    intro hzero
    apply hx
    rw [sub_eq_zero.mp hzero]
    exact hζpow i
  have hfun : (fun z : ℂ => z ^ N - 1) = fun z => ∏ i ∈ Finset.range N, (z - pivotRoot N ^ i) := by
    funext z
    have hP := X_pow_sub_C_eq_prod (R := ℂ) hζ (α := (1 : ℂ)) (a := (1 : ℂ)) hNpos (one_pow N)
    have hPeval := congrArg (Polynomial.eval z) hP
    simpa [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_comm] using hPeval
  have hlogprod : logDeriv (fun z : ℂ => ∏ i ∈ Finset.range N, (z - pivotRoot N ^ i)) x =
      ∑ i ∈ Finset.range N, 1 / (x - pivotRoot N ^ i) := by
    have h := logDeriv_prod (s := Finset.range N) (x := x)
      (f := fun (i : ℕ) (z : ℂ) => z - pivotRoot N ^ i)
      (fun i _ => hne i) (fun i _ => differentiableAt_id.sub (differentiableAt_const _))
    have hprod_apply : (fun z : ℂ => ∏ i ∈ Finset.range N, (z - pivotRoot N ^ i)) =
        ∏ i ∈ Finset.range N, fun z : ℂ => z - pivotRoot N ^ i := by
      funext z
      rw [Finset.prod_apply]
    rw [hprod_apply, h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [logDeriv_apply]
    have hderiv : deriv (fun z : ℂ => z - pivotRoot N ^ i) x = 1 := by
      simp
    rw [hderiv, one_div]
  have hlogderiv : logDeriv (fun z : ℂ => z ^ N - 1) x =
      (N : ℂ) * x ^ (N - 1) / (x ^ N - 1) := by
    rw [logDeriv_apply]
    have hderiv : deriv (fun z : ℂ => z ^ N - 1) x = (N : ℂ) * x ^ (N - 1) := by
      rw [deriv_sub_const, deriv_pow_field]
    rw [hderiv]
  have hPlog : logDeriv (fun z : ℂ => z ^ N - 1) x =
      logDeriv (fun z : ℂ => ∏ i ∈ Finset.range N, (z - pivotRoot N ^ i)) x := by
    rw [hfun]
  rw [← hlogprod, ← hPlog, hlogderiv]

/-- **The pivot fraction-sum identity.** For `N ≥ 2` and `x^N ≠ 1`,
`x^N/(x^N - 1) = (x/N) * ∑_{i < N} 1/(x - ζ^i)` with `ζ = exp (2πi/N)`.

This is the explicit-primitive-root form of main's
`TauCeti.pivotMap_eq_div_mul_sum` (which sums over `Polynomial.nthRootsFinset N 1`),
reindexed using `image_primitiveRoot_pow_eq_rootSet`. -/
theorem pivotMap_sum_inv_eq {N : ℕ} (hN : 2 ≤ N) {x : ℂ} (hx : x ^ N ≠ 1) :
    x ^ N / (x ^ N - 1) =
      (x / (N : ℂ)) * ∑ i ∈ Finset.range N, 1 / (x - pivotRoot N ^ i) := by
  rw [← pivotMap_def, pivotMap_eq_div_mul_sum hx]
  congr 1
  rw [← image_primitiveRoot_pow_eq_rootSet hN, Finset.sum_image]
  · rfl
  · simpa only [pivotRoot] using primitiveRoot_pow_injOn hN

end TauCeti
