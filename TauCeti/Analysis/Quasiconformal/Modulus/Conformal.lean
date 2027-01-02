/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TauCeti.Analysis.Calculus.Rademacher
public import TauCeti.Analysis.Complex.Conformal.Area
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import TauCeti.Analysis.Quasiconformal.Modulus.Basic
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
public import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Conformal invariance of the modulus of a path family

The modulus `TauCeti.pathModulus` of a family of paths in the plane is the basic conformal
invariant of geometric function theory: a conformal map `h` sends a family `Γ` of paths to the
family `h ∘ Γ` of the same modulus, `M(h ∘ Γ) = M(Γ)`. This is the analytic half of the
quadrilateral and ring-domain calculus: together with the model computations for annuli and
rectangles it gives the modulus of a quadrilateral through its canonical conformal map.

The proof has two halves. On the side of densities, the change of variables formula for a
holomorphic injection (`TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul`) rescales the
energy `∫ ρ ^ 2 dA` by `‖deriv h‖ ^ 2`; on the side of paths, the chain rule `(h ∘ γ)' = h' (γ) γ'`
rescales the line integral `∫_γ ρ ds` by `‖deriv h‖`. The bridge between the two is the formula for
the line integral along an absolutely continuous path,
`TauCeti.lineIntegral_of_absolutelyContinuousOnInterval`:
`∫_γ ρ ds = ∫_0^1 ρ (γ t) ‖γ' t‖ dt`.
This is proved by identifying the arc-length measure `arcLengthMeasure γ` with the density
`‖deriv γ‖` against Lebesgue measure on `(0, 1]`, using the fundamental theorem for absolutely
continuous curves (`TauCeti.eVariationOn_eq_lintegral_enorm_deriv`).

## Main results

* `TauCeti.lineIntegral_of_absolutelyContinuousOnInterval`: the line integral of a density along
  an absolutely continuous path is the integral of the density against the speed.
* `TauCeti.lineIntegral_comp_conformal`: the change of variables
  `∫_{h ∘ γ} ρ ds = ∫_γ (ρ ∘ h) ‖h'‖ ds` for a holomorphic injection `h`.
* `TauCeti.pathModulus_image_conformal`: **conformal invariance of the modulus**,
  `M(h ∘ Γ) = M(Γ)` for every family `Γ` of absolutely continuous paths in an open set `U` and
  every injective holomorphic `h` on `U`.
* `TauCeti.pathModulus_image_conformal_of_contDiffOn`: the same for families of `C¹` paths.
* `TauCeti.pathModulus_image_moebius`, `TauCeti.pathModulus_image_inv`: invariance under Möbius
  transformations and under inversion `z ↦ z⁻¹`.

## Scope and open gap

The invariance is proved for families of *absolutely continuous* paths, which include `C¹`,
piecewise `C¹` and polygonal paths. The extension to all continuous rectifiable paths would need
the one-dimensional area formula `arcLength (h ∘ γ) = ∫ ‖h' (γ t)‖ ds(t)` for a rectifiable curve
`γ`; that length formula is not available in the current library and is left open. General
anti-conformal invariance (the case `z ↦ h (conj z)`) reduces to the conformal statement and
invariance under complex conjugation.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, Chapter I, Sections A and D.
* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, Chapter I.
-/

public section

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace TauCeti

/-! ### The line integral along an absolutely continuous path -/

/-- The length of an absolutely continuous path is the integral of the norm of its derivative. -/
private lemma arcLength_eq_lintegral_deriv {γ : ℝ → ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    arcLength γ 0 1 = ∫⁻ t in Ioc 0 1, ENNReal.ofReal ‖deriv γ t‖ := by
  simpa only [arcLength, uIcc_of_le zero_le_one, uIoc_of_le zero_le_one, ofReal_norm] using
    hγ.eVariationOn_eq_lintegral_enorm_deriv (a := 0) (b := 1)

/-- On a subinterval `[0, a]` of the unit interval, the length of an absolutely continuous path is
the integral of the norm of its derivative. -/
private lemma arcLength_eq_lintegral_deriv_of_nonneg {γ : ℝ → ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    arcLength γ 0 a = ∫⁻ t in Ioc 0 a, ENNReal.ofReal ‖deriv γ t‖ := by
  have hsub : uIcc 0 a ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ha0, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ha1
  simpa only [arcLength, uIcc_of_le ha0, uIoc_of_le ha0, ofReal_norm] using
    (hγ.mono hsub).eVariationOn_eq_lintegral_enorm_deriv (a := 0) (b := a)

/-- On a subinterval `[0, a]` of the unit interval, the cumulative speed of an absolutely
continuous path is the Lebesgue integral of the speed. -/
private lemma ofReal_integral_norm_deriv_eq_lintegral {γ : ℝ → ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ENNReal.ofReal (∫ t in (0:ℝ)..a, ‖deriv γ t‖) =
      ∫⁻ t in Ioc 0 a, ENNReal.ofReal ‖deriv γ t‖ := by
  have hbase : Integrable (fun t => ‖deriv γ t‖) (volume.restrict (Ioc 0 1)) :=
    (hγ.boundedVariationOn.intervalIntegrable_deriv_of_completeSpace).norm.1
  have hInt : Integrable (fun t => ‖deriv γ t‖) (volume.restrict (Ioc 0 a)) :=
    hbase.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ha1) le_rfl)
  rw [intervalIntegral.integral_of_le ha0]
  exact ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => norm_nonneg _)

/-- The set of parameters at which the cumulative length of a path has reached `t`. -/
private lemma Iic_inter_Ioc_zero_one (t : ℝ) :
    Iic t ∩ Ioc 0 1 = Ioc 0 (max 0 (min t 1)) := by
  ext s
  constructor
  · rintro ⟨hst, hs0, hs1⟩
    exact ⟨hs0, le_max_of_le_right (le_min hst hs1)⟩
  · rintro ⟨hs0, hs⟩
    have hmaxpos : 0 < max 0 (min t 1) := lt_of_lt_of_le hs0 hs
    have hminpos : 0 < min t 1 := by
      by_contra h
      have h' : min t 1 ≤ 0 := le_of_not_gt h
      rw [max_eq_left h'] at hmaxpos
      exact lt_irrefl 0 hmaxpos
    have hmax : max 0 (min t 1) = min t 1 := max_eq_right hminpos.le
    rw [hmax] at hs
    exact ⟨(le_min_iff.mp hs).1, hs0, (le_min_iff.mp hs).2⟩

/-- The cumulative length of an absolutely continuous path on `[0, 1]`, cut off at `1`, is the
cumulative speed up to `max 0 (min t 1)`. -/
private lemma arcLength_min_eq_lintegral {γ : ℝ → ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) (t : ℝ) :
    arcLength γ 0 (min t 1) =
      ∫⁻ s in Ioc 0 (max 0 (min t 1)), ENNReal.ofReal ‖deriv γ s‖ := by
  rcases le_or_gt t 0 with ht0 | ht0
  · have hzero : arcLength γ 0 (min t 1) = 0 :=
      arcLength_eq_zero_of_le γ (min_le_of_left_le ht0)
    have ha : max 0 (min t 1) = 0 := max_eq_left (min_le_of_left_le ht0)
    rw [hzero, ha]
    simp
  · have hpos : 0 < min t 1 := lt_min ht0 zero_lt_one
    have ha : max 0 (min t 1) = min t 1 := max_eq_right hpos.le
    rw [ha]
    exact arcLength_eq_lintegral_deriv_of_nonneg hγ hpos.le (min_le_right _ _)

/-- The cumulative length `t ↦ arcLength γ 0 (min t 1)` of an absolutely continuous path is
continuous. -/
private lemma continuous_arcLength_min_toReal {γ : ℝ → ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    Continuous fun t : ℝ => (arcLength γ 0 (min t 1)).toReal := by
  have hIntNorm : IntervalIntegrable (fun t => ‖deriv γ t‖) volume 0 1 :=
    (hγ.boundedVariationOn.intervalIntegrable_deriv_of_completeSpace).norm
  have hJcont : ContinuousOn (fun x : ℝ => ∫ s in (0:ℝ)..x, ‖deriv γ s‖) (uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval' hIntNorm (by simp)
  have hF : ∀ t : ℝ, (arcLength γ 0 (min t 1)).toReal =
      ∫ s in (0:ℝ)..max 0 (min t 1), ‖deriv γ s‖ := by
    intro t
    rw [arcLength_min_eq_lintegral hγ t,
      ← ofReal_integral_norm_deriv_eq_lintegral hγ (le_max_left 0 (min t 1))
        (max_le zero_le_one (min_le_right t 1))]
    exact ENNReal.toReal_ofReal
      (intervalIntegral.integral_nonneg_of_forall (le_max_left 0 (min t 1))
        fun _ => norm_nonneg _)
  have hcomp : Continuous ((fun x : ℝ => ∫ s in (0:ℝ)..x, ‖deriv γ s‖) ∘
      fun t : ℝ => max 0 (min t 1)) :=
    hJcont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun t => by
        rw [uIcc_of_le zero_le_one]
        exact ⟨le_max_left 0 (min t 1), max_le zero_le_one (min_le_right t 1)⟩
  have hfun : ((fun x : ℝ => ∫ s in (0:ℝ)..x, ‖deriv γ s‖) ∘
      fun t : ℝ => max 0 (min t 1)) = fun t : ℝ => (arcLength γ 0 (min t 1)).toReal := by
    funext t
    exact (hF t).symm
  rwa [hfun] at hcomp

/-- The arc-length measure of an absolutely continuous path on `(-∞, t]` is the cumulative speed
up to `max 0 (min t 1)`. -/
private lemma arcLengthMeasure_Iic_eq {γ : ℝ → ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) (t : ℝ) :
    arcLengthMeasure γ (Iic t) =
      ∫⁻ s in Ioc 0 (max 0 (min t 1)), ENNReal.ofReal ‖deriv γ s‖ := by
  have harc1 : arcLength γ 0 1 = ENNReal.ofReal (∫ s in (0:ℝ)..1, ‖deriv γ s‖) := by
    rw [arcLength_eq_lintegral_deriv hγ,
      ← ofReal_integral_norm_deriv_eq_lintegral hγ (a := 1) (by norm_num : (0:ℝ) ≤ 1) le_rfl]
  have hfin : arcLength γ 0 1 ≠ ∞ := by
    rw [harc1]
    exact ENNReal.ofReal_ne_top
  rw [arcLengthMeasure_Iic hfin t]
  have hright : Function.rightLim (fun s : ℝ => (arcLength γ 0 (min s 1)).toReal) t =
      ∫ s in (0:ℝ)..max 0 (min t 1), ‖deriv γ s‖ := by
    have hcont := continuous_arcLength_min_toReal hγ
    have hlim : Tendsto (fun s : ℝ => (arcLength γ 0 (min s 1)).toReal) (𝓝[>] t)
        (𝓝 ((arcLength γ 0 (min t 1)).toReal)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [rightLim_eq_of_tendsto hlim, arcLength_min_eq_lintegral hγ t,
      ← ofReal_integral_norm_deriv_eq_lintegral hγ (le_max_left 0 (min t 1))
        (max_le zero_le_one (min_le_right t 1))]
    exact ENNReal.toReal_ofReal
      (intervalIntegral.integral_nonneg_of_forall (le_max_left 0 (min t 1))
        fun _ => norm_nonneg _)
  rw [hright, ← ofReal_integral_norm_deriv_eq_lintegral hγ (le_max_left 0 (min t 1))
    (max_le zero_le_one (min_le_right t 1))]

/-- The arc-length measure of an absolutely continuous path is the density `‖γ'‖` against
Lebesgue measure on `(0, 1]`. -/
private lemma arcLengthMeasure_eq_withDensity {γ : ℝ → ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    arcLengthMeasure γ =
      (volume.restrict (Ioc 0 1)).withDensity (fun t => ENNReal.ofReal ‖deriv γ t‖) := by
  refine Measure.ext_of_Iic (arcLengthMeasure γ)
    ((volume.restrict (Ioc 0 1)).withDensity fun t => ENNReal.ofReal ‖deriv γ t‖) fun t => ?_
  rw [arcLengthMeasure_Iic_eq hγ t, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_zero_one t]

/-- **The line integral along an absolutely continuous path.** For an absolutely continuous path
`γ` on `[0, 1]` and a Borel density `ρ`, the line integral of `ρ` along `γ` is the integral of
`ρ (γ t)` against the speed `‖γ' t‖` over `[0, 1]`. -/
theorem lineIntegral_of_absolutelyContinuousOnInterval {γ : ℝ → ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    lineIntegral γ ρ = ∫⁻ t in Icc 0 1, ρ (γ t) * ENNReal.ofReal ‖deriv γ t‖ := by
  set f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ‖deriv γ t‖
  have hf : Measurable f :=
    (continuous_norm.measurable.comp (measurable_deriv γ)).ennreal_ofReal
  have harc1 : arcLength γ 0 1 = ENNReal.ofReal (∫ s in (0:ℝ)..1, ‖deriv γ s‖) := by
    rw [arcLength_eq_lintegral_deriv hγ,
      ← ofReal_integral_norm_deriv_eq_lintegral hγ (a := 1) (by norm_num : (0:ℝ) ≤ 1) le_rfl]
  have hfin : arcLength γ 0 1 ≠ ∞ := by
    rw [harc1]
    exact ENNReal.ofReal_ne_top
  have hγc : ContinuousOn γ (Ioc 0 1) := by
    have h := hγ.continuousOn'
    rw [uIcc_of_le zero_le_one] at h
    exact h.mono Ioc_subset_Icc_self
  have hg : AEMeasurable (fun t : ℝ => ρ (γ t)) (volume.restrict (Ioc 0 1)) :=
    hρ.comp_aemeasurable (hγc.aemeasurable measurableSet_Ioc)
  rw [lineIntegral_of_arcLength_ne_top hfin, arcLengthMeasure_eq_withDensity hγ]
  rw [setLIntegral_withDensity_eq_lintegral_mul₀ hf.aemeasurable hg measurableSet_Icc]
  rw [restrict_Ioc_eq_restrict_Icc, Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  simp only [Pi.mul_apply]
  exact mul_comm _ _

/-! ### Conformal change of variables for line integrals -/

/-- Extension of a map on an open set to the plane by zero. -/
private noncomputable def extOn (h : ℂ → ℂ) (U : Set ℂ) : ℂ → ℂ := by
  classical
  exact U.piecewise h fun _ => 0

/-- Extension of the inverse of a holomorphic injection to the plane by zero. -/
private noncomputable def invExt (h : ℂ → ℂ) (U : Set ℂ) : ℂ → ℂ := by
  classical
  exact (h '' U).piecewise (Function.invFunOn h U) fun _ => 0

private lemma measurable_extOn {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) : Measurable (extOn h U) := by
  classical
  rw [extOn]
  exact hh.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet

private lemma extOn_apply_mem {U : Set ℂ} {h : ℂ → ℂ} {z : ℂ} (hz : z ∈ U) :
    extOn h U z = h z := by
  classical
  rw [extOn]
  exact Set.piecewise_eq_of_mem U h (fun _ => 0) hz

private lemma measurable_invExt {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) (hinj : InjOn h U) : Measurable (invExt h U) := by
  have htarget : IsOpen (h '' U) := isOpen_image_of_differentiableOn_of_injOn hU hh hinj
  have hinvCont : ContinuousOn (Function.invFunOn h U) (h '' U) :=
    (DifferentiableOn.invFunOn hh hU hinj).continuousOn
  classical
  rw [invExt]
  exact hinvCont.measurable_piecewise continuousOn_const htarget.measurableSet

private lemma invExt_apply_mem {U : Set ℂ} {h : ℂ → ℂ} (hinj : InjOn h U) {z : ℂ} (hz : z ∈ U) :
    invExt h U (h z) = z := by
  have hmem : h z ∈ h '' U := ⟨z, hz, rfl⟩
  classical
  rw [invExt]
  have hpiece :=
    Set.piecewise_eq_of_mem (h '' U) (Function.invFunOn h U) (fun _ => 0) hmem
  rw [hpiece]
  exact hinj.leftInvOn_invFunOn hz

/-- Precomposition with a holomorphic map preserves absolute continuity of curves in its domain. -/
private lemma absolutelyContinuousOnInterval_comp_holomorphic {U : Set ℂ} (hU : IsOpen U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) {γ : ℝ → ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) (hγU : MapsTo γ (Icc 0 1) U) :
    AbsolutelyContinuousOnInterval (h ∘ γ) 0 1 := by
  refine hγ.comp_of_contDiffAt fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := hx
  have ht' : t ∈ Icc 0 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  exact (hh.analyticAt (hU.mem_nhds (hγU ht'))).contDiffAt.restrict_scalars ℝ

/-- The chain rule along an absolutely continuous curve in the domain of a holomorphic map: at
almost every time, `(h ∘ γ)' = h' (γ) γ'`. -/
private lemma deriv_comp_holomorphic_ae {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) {γ : ℝ → ℂ} (hγ : AbsolutelyContinuousOnInterval γ 0 1)
    (hγU : MapsTo γ (Icc 0 1) U) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 1), deriv (h ∘ γ) t = deriv h (γ t) * deriv γ t := by
  have hbv : BoundedVariationOn γ (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using hγ.boundedVariationOn
  have hloc : LocallyBoundedVariationOn γ (Ioo 0 1) := by
    intro a b ha hb
    exact hbv.mono (inter_subset_right.trans (Icc_subset_Icc ha.1.le hb.2.le))
  have hdiff : ∀ᵐ t, t ∈ Ioo 0 1 → DifferentiableAt ℝ γ t :=
    hloc.ae_differentiableAt_of_mem isOpen_Ioo
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hdiff, volume.ae_ne (1 : ℝ)] with t ht ht1 hmem
  have htIoo : t ∈ Ioo 0 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
  have hγt : γ t ∈ U := hγU (Ioc_subset_Icc_self hmem)
  exact deriv_comp t (hh.differentiableAt (hU.mem_nhds hγt)) (ht htIoo)

/-- **Conformal change of variables for the line integral.** Pulling a density back along a
holomorphic map `h` on an open set `U` gives
`∫_{h ∘ γ} ρ ds = ∫_γ (ρ ∘ h) ‖h'‖ ds` for every absolutely continuous path `γ` in `U`. -/
theorem lineIntegral_comp_conformal {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) {γ : ℝ → ℂ} (hγ : AbsolutelyContinuousOnInterval γ 0 1)
    (hγU : MapsTo γ (Icc 0 1) U) {σ : ℂ → ℝ≥0∞} (hσ : Measurable σ) :
    lineIntegral (h ∘ γ) σ =
      lineIntegral γ (fun z => σ (h z) * ENNReal.ofReal ‖deriv h z‖) := by
  have hcomp : AbsolutelyContinuousOnInterval (h ∘ γ) 0 1 :=
    absolutelyContinuousOnInterval_comp_holomorphic hU hh hγ hγU
  let ρ : ℂ → ℝ≥0∞ := fun z => σ (extOn h U z) * ENNReal.ofReal ‖deriv h z‖
  have hρ : Measurable ρ :=
    (hσ.comp (measurable_extOn hU hh)).mul
      ((continuous_norm.measurable.comp (measurable_deriv h)).ennreal_ofReal)
  have hcongr : lineIntegral γ ρ =
      lineIntegral γ (fun z => σ (h z) * ENNReal.ofReal ‖deriv h z‖) := by
    refine lineIntegral_congr ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [ρ, extOn_apply_mem (hγU ht)]
  rw [← hcongr, lineIntegral_of_absolutelyContinuousOnInterval hγ hρ,
    lineIntegral_of_absolutelyContinuousOnInterval hcomp hσ]
  have hcompd' : ∀ᵐ t ∂volume, t ∈ Ioc 0 1 →
      deriv (h ∘ γ) t = deriv h (γ t) * deriv γ t :=
    (ae_restrict_iff' measurableSet_Ioc).1 (deriv_comp_holomorphic_ae hU hh hγ hγU)
  refine setLIntegral_congr_fun_ae measurableSet_Icc ?_
  filter_upwards [hcompd', volume.ae_ne (0 : ℝ)] with t ht ht0 hIcc
  have hIoc : t ∈ Ioc 0 1 := ⟨lt_of_le_of_ne hIcc.1 (Ne.symm ht0), hIcc.2⟩
  have hργ : ρ (γ t) = σ (h (γ t)) * ENNReal.ofReal ‖deriv h (γ t)‖ := by
    simp only [ρ, extOn_apply_mem (hγU hIcc)]
  simp only [Function.comp_apply, hργ, ht hIoc, norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
    mul_assoc]

/-! ### Conformal invariance of the modulus -/

/-- The pullback density `w ↦ ρ (h⁻¹ w) ‖h' (h⁻¹ w)‖⁻¹` on the image of `U` pulls back to `ρ`
along `h`: pointwise on `U`, `σ (h z) ‖h' z‖ = ρ z`. -/
private lemma pullback_mul_deriv {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) (hinj : InjOn h U) {ρ : ℂ → ℝ≥0∞} {z : ℂ} (hz : z ∈ U) :
    (h '' U).indicator (fun w => ρ (invExt h U w) *
      ENNReal.ofReal (‖deriv h (invExt h U w)‖⁻¹)) (h z) * ENNReal.ofReal ‖deriv h z‖ = ρ z := by
  have hmem : h z ∈ h '' U := ⟨z, hz, rfl⟩
  have hleft : invExt h U (h z) = z := invExt_apply_mem hinj hz
  have hpos : 0 < ‖deriv h z‖ := norm_pos_iff.mpr (deriv_ne_zero_of_injOn hh hU hinj hz)
  have hd0 : ENNReal.ofReal ‖deriv h z‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hdtop : ENNReal.ofReal ‖deriv h z‖ ≠ ∞ := ENNReal.ofReal_ne_top
  simp only [Set.indicator_of_mem hmem, hleft]
  rw [ENNReal.ofReal_inv_of_pos hpos, mul_assoc, ENNReal.inv_mul_cancel hd0 hdtop, mul_one]

/-- The energy of the pullback density at a point of the image of `U`. -/
private lemma pullback_energy_pointwise {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) (hinj : InjOn h U) {ρ : ℂ → ℝ≥0∞} {z : ℂ} (hz : z ∈ U) :
    ‖deriv h z‖ₑ ^ 2 * ((h '' U).indicator (fun w => ρ (invExt h U w) *
      ENNReal.ofReal (‖deriv h (invExt h U w)‖⁻¹)) (h z)) ^ 2 = ρ z ^ 2 := by
  have hmem : h z ∈ h '' U := ⟨z, hz, rfl⟩
  have hleft : invExt h U (h z) = z := invExt_apply_mem hinj hz
  have hpos : 0 < ‖deriv h z‖ := norm_pos_iff.mpr (deriv_ne_zero_of_injOn hh hU hinj hz)
  have hσh : (h '' U).indicator (fun w => ρ (invExt h U w) *
      ENNReal.ofReal (‖deriv h (invExt h U w)‖⁻¹)) (h z) =
      ρ z * ENNReal.ofReal (‖deriv h z‖⁻¹) := by
    simp only [Set.indicator_of_mem hmem, hleft]
  rw [hσh, ENNReal.ofReal_inv_of_pos hpos, ← ofReal_norm (deriv h z), mul_pow,
    ← ENNReal.inv_pow, mul_comm (ρ z ^ 2), ← mul_assoc]
  have hd0 : ENNReal.ofReal ‖deriv h z‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hpos).ne'
  have hdtop : ENNReal.ofReal ‖deriv h z‖ ^ 2 ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.mul_inv_cancel hd0 hdtop, one_mul]

/-- **Energy bound for the pullback density.** The pullback density of `ρ` on the image of `U`
has energy at most that of `ρ`. -/
private lemma lintegral_pullback_le {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) (hinj : InjOn h U) {ρ : ℂ → ℝ≥0∞} :
    ∫⁻ w, ((h '' U).indicator (fun w => ρ (invExt h U w) *
        ENNReal.ofReal (‖deriv h (invExt h U w)‖⁻¹))) w ^ 2 ≤ ∫⁻ z, ρ z ^ 2 := by
  have htarget : IsOpen (h '' U) := isOpen_image_of_differentiableOn_of_injOn hU hh hinj
  have hcov : ∀ g : ℂ → ℝ≥0∞, ∫⁻ w in h '' U, g w = ∫⁻ z in U, ‖deriv h z‖ₑ ^ 2 * g (h z) :=
    fun g => lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun z hz => hh.differentiableAt (hU.mem_nhds hz)) hU.measurableSet hinj g
  calc ∫⁻ w, ((h '' U).indicator (fun w => ρ (invExt h U w) *
          ENNReal.ofReal (‖deriv h (invExt h U w)‖⁻¹))) w ^ 2
      = ∫⁻ w in h '' U, ((h '' U).indicator (fun w => ρ (invExt h U w) *
          ENNReal.ofReal (‖deriv h (invExt h U w)‖⁻¹))) w ^ 2 := by
        rw [← lintegral_indicator htarget.measurableSet]
        exact lintegral_congr fun w => by
          by_cases hw : w ∈ h '' U <;> simp [hw]
    _ = ∫⁻ z in U, ‖deriv h z‖ₑ ^ 2 * ((h '' U).indicator (fun w => ρ (invExt h U w) *
          ENNReal.ofReal (‖deriv h (invExt h U w)‖⁻¹)) (h z)) ^ 2 := hcov _
    _ = ∫⁻ z in U, ρ z ^ 2 :=
        setLIntegral_congr_fun hU.measurableSet fun z hz =>
          pullback_energy_pointwise hU hh hinj hz
    _ ≤ ∫⁻ z, ρ z ^ 2 := setLIntegral_le_lintegral U _

/-- **Conformal invariance of the modulus: upper bound.** A conformal map does not increase the
modulus of a family of absolutely continuous paths. -/
private lemma pathModulus_image_conformal_le {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) (hinj : InjOn h U) {Γ : Set (ℝ → ℂ)}
    (hΓ : ∀ γ ∈ Γ, AbsolutelyContinuousOnInterval γ 0 1 ∧ MapsTo γ (Icc 0 1) U) :
    pathModulus ((fun γ : ℝ → ℂ => h ∘ γ) '' Γ) ≤ pathModulus Γ := by
  have htarget : IsOpen (h '' U) := isOpen_image_of_differentiableOn_of_injOn hU hh hinj
  conv_rhs => rw [pathModulus_apply]
  refine le_iInf fun ρ => le_iInf fun hρ => le_iInf fun hadm => ?_
  let σ : ℂ → ℝ≥0∞ := (h '' U).indicator fun w =>
    ρ (invExt h U w) * ENNReal.ofReal (‖deriv h (invExt h U w)‖⁻¹)
  have hm : Measurable fun w : ℂ => ‖deriv h (invExt h U w)‖ :=
    (continuous_norm.measurable.comp (measurable_deriv h)).comp (measurable_invExt hU hh hinj)
  have hσ : Measurable σ :=
    Measurable.indicator ((hρ.comp (measurable_invExt hU hh hinj)).mul (hm.inv.ennreal_ofReal))
      htarget.measurableSet
  have hadm' : ∀ γ' ∈ (fun γ : ℝ → ℂ => h ∘ γ) '' Γ, 1 ≤ lineIntegral γ' σ := by
    rintro γ' ⟨γ, hγ, rfl⟩
    obtain ⟨hγAC, hγU⟩ := hΓ γ hγ
    rw [lineIntegral_comp_conformal hU hh hγAC hγU hσ]
    have heq : EqOn (fun z => σ (h z) * ENNReal.ofReal ‖deriv h z‖) ρ (γ '' Icc 0 1) := by
      rintro _ ⟨t, ht, rfl⟩
      exact pullback_mul_deriv hU hh hinj (hγU ht)
    rw [lineIntegral_congr heq]
    exact hadm γ hγ
  calc pathModulus ((fun γ : ℝ → ℂ => h ∘ γ) '' Γ)
      ≤ ∫⁻ w, σ w ^ 2 := pathModulus_le hσ hadm'
    _ ≤ ∫⁻ z, ρ z ^ 2 := lintegral_pullback_le hU hh hinj

/-- The energy of the pushforward density `z ↦ σ (h z) ‖h' z‖` at a point of `U`. -/
private lemma pushforward_energy_pointwise {U : Set ℂ} {h : ℂ → ℂ} {σ : ℂ → ℝ≥0∞} {z : ℂ}
    (hz : z ∈ U) :
    (U.indicator (fun z => σ (extOn h U z) * ENNReal.ofReal ‖deriv h z‖) z) ^ 2 =
      ‖deriv h z‖ₑ ^ 2 * σ (h z) ^ 2 := by
  have hρz : U.indicator (fun z => σ (extOn h U z) * ENNReal.ofReal ‖deriv h z‖) z =
      σ (h z) * ENNReal.ofReal ‖deriv h z‖ := by
    simp only [Set.indicator_of_mem hz, extOn_apply_mem hz]
  rw [hρz, mul_pow, ← ofReal_norm (deriv h z), mul_comm]

/-- **Conformal invariance of the modulus: lower bound.** The inverse of a conformal map does not
increase the modulus, by pulling admissible densities forward. -/
private lemma pathModulus_image_conformal_ge {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) (hinj : InjOn h U) {Γ : Set (ℝ → ℂ)}
    (hΓ : ∀ γ ∈ Γ, AbsolutelyContinuousOnInterval γ 0 1 ∧ MapsTo γ (Icc 0 1) U) :
    pathModulus Γ ≤ pathModulus ((fun γ : ℝ → ℂ => h ∘ γ) '' Γ) := by
  conv_rhs => rw [pathModulus_apply]
  refine le_iInf fun σ => le_iInf fun hσ => le_iInf fun hadm => ?_
  let ρ : ℂ → ℝ≥0∞ := U.indicator fun z => σ (extOn h U z) * ENNReal.ofReal ‖deriv h z‖
  have hρ : Measurable ρ :=
    Measurable.indicator
      ((hσ.comp (measurable_extOn hU hh)).mul
        ((continuous_norm.measurable.comp (measurable_deriv h)).ennreal_ofReal))
      hU.measurableSet
  have hadm' : ∀ γ ∈ Γ, 1 ≤ lineIntegral γ ρ := by
    intro γ hγ
    obtain ⟨hγAC, hγU⟩ := hΓ γ hγ
    have h1 : 1 ≤ lineIntegral (h ∘ γ) σ := hadm _ ⟨γ, hγ, rfl⟩
    rw [lineIntegral_comp_conformal hU hh hγAC hγU hσ] at h1
    have heq : EqOn ρ (fun z => σ (h z) * ENNReal.ofReal ‖deriv h z‖) (γ '' Icc 0 1) := by
      rintro _ ⟨t, ht, rfl⟩
      simp only [ρ, Set.indicator_of_mem (hγU ht), extOn_apply_mem (hγU ht)]
    rw [lineIntegral_congr heq]
    exact h1
  have henergy : ∫⁻ z, ρ z ^ 2 ≤ ∫⁻ w, σ w ^ 2 := by
    have hcov : ∀ g : ℂ → ℝ≥0∞, ∫⁻ w in h '' U, g w = ∫⁻ z in U, ‖deriv h z‖ₑ ^ 2 * g (h z) :=
      fun g => lintegral_image_eq_lintegral_enorm_deriv_sq_mul
        (fun z hz => hh.differentiableAt (hU.mem_nhds hz)) hU.measurableSet hinj g
    calc ∫⁻ z, ρ z ^ 2 = ∫⁻ z in U, ρ z ^ 2 := by
          rw [← lintegral_indicator hU.measurableSet]
          exact lintegral_congr fun z => by
            by_cases hz : z ∈ U <;> simp [ρ, hz]
      _ = ∫⁻ z in U, ‖deriv h z‖ₑ ^ 2 * σ (h z) ^ 2 :=
          setLIntegral_congr_fun hU.measurableSet fun z hz =>
            pushforward_energy_pointwise hz
      _ = ∫⁻ w in h '' U, σ w ^ 2 := (hcov (fun w => σ w ^ 2)).symm
      _ ≤ ∫⁻ w, σ w ^ 2 := by
          simpa using lintegral_mono_set (s := h '' U) (f := fun w => σ w ^ 2) (subset_univ _)
  calc pathModulus Γ ≤ ∫⁻ z, ρ z ^ 2 := pathModulus_le hρ hadm'
    _ ≤ ∫⁻ w, σ w ^ 2 := henergy

/-- **Conformal invariance of the modulus of a path family.** Let `h` be an injective holomorphic
map on an open set `U`, and let `Γ` be a family of absolutely continuous paths on `[0, 1]` whose
values lie in `U`. Then the family `h ∘ Γ` of images has the same modulus as `Γ`,
`M(h ∘ Γ) = M(Γ)`. The image family is the family of paths `t ↦ h (γ t)` for `γ ∈ Γ`. -/
theorem pathModulus_image_conformal {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) (hinj : InjOn h U) {Γ : Set (ℝ → ℂ)}
    (hΓ : ∀ γ ∈ Γ, AbsolutelyContinuousOnInterval γ 0 1 ∧ MapsTo γ (Icc 0 1) U) :
    pathModulus ((fun γ : ℝ → ℂ => h ∘ γ) '' Γ) = pathModulus Γ :=
  le_antisymm (pathModulus_image_conformal_le hU hh hinj hΓ)
    (pathModulus_image_conformal_ge hU hh hinj hΓ)

/-- Conformal invariance for families of `C¹` paths: a special case of
`TauCeti.pathModulus_image_conformal` for paths in the `C¹` class. -/
theorem pathModulus_image_conformal_of_contDiffOn {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) (hinj : InjOn h U) {Γ : Set (ℝ → ℂ)}
    (hΓ : ∀ γ ∈ Γ, ContDiffOn ℝ 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) U) :
    pathModulus ((fun γ : ℝ → ℂ => h ∘ γ) '' Γ) = pathModulus Γ :=
  pathModulus_image_conformal hU hh hinj fun γ hγ => by
    obtain ⟨hC, hU⟩ := hΓ γ hγ
    have hC' : ContDiffOn ℝ 1 γ (uIcc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using hC
    exact ⟨hC'.absolutelyContinuousOnInterval, hU⟩

/-! ### Möbius transformations and inversion -/

/-- **Invariance of the modulus under Möbius transformations.** For `a d - b c ≠ 0`, the
fractional linear map `z ↦ (a z + b) / (c z + d)` preserves the modulus of every family of
absolutely continuous paths that avoid its pole. -/
theorem pathModulus_image_moebius {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) {Γ : Set (ℝ → ℂ)}
    (hΓ : ∀ γ ∈ Γ, AbsolutelyContinuousOnInterval γ 0 1 ∧
      ∀ t ∈ Icc 0 1, c * γ t + d ≠ 0) :
    pathModulus ((fun γ : ℝ → ℂ => (fun z => (a * z + b) / (c * z + d)) ∘ γ) '' Γ) =
      pathModulus Γ := by
  have hU : IsOpen {z : ℂ | c * z + d ≠ 0} := by
    have hpre : {z : ℂ | c * z + d ≠ 0} = (fun z : ℂ => c * z + d) ⁻¹' {w : ℂ | w ≠ 0} := rfl
    rw [hpre]
    exact isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)
  refine pathModulus_image_conformal hU ?_ ?_ ?_
  · intro z hz
    have hnum : DifferentiableAt ℂ (fun z : ℂ => a * z + b) z := by fun_prop
    have hden : DifferentiableAt ℂ (fun z : ℂ => c * z + d) z := by fun_prop
    exact (hnum.div hden hz).differentiableWithinAt
  · intro z hz w hw hzw
    have hcross : (a * z + b) * (c * w + d) = (a * w + b) * (c * z + d) :=
      (div_eq_div_iff hz hw).mp hzw
    have hfactor : (a * d - b * c) * (z - w) = 0 := by
      have h := sub_eq_zero.mpr hcross
      ring_nf at h ⊢
      exact h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hdet)
  · intro γ hγ
    obtain ⟨hAC, hne⟩ := hΓ γ hγ
    exact ⟨hAC, fun t ht => hne t ht⟩

/-- **Invariance of the modulus under inversion.** Inversion `z ↦ z⁻¹` preserves the modulus of
every family of absolutely continuous paths that avoid the origin. -/
theorem pathModulus_image_inv {Γ : Set (ℝ → ℂ)}
    (hΓ : ∀ γ ∈ Γ, AbsolutelyContinuousOnInterval γ 0 1 ∧ ∀ t ∈ Icc 0 1, γ t ≠ 0) :
    pathModulus ((fun γ : ℝ → ℂ => (fun z : ℂ => z⁻¹) ∘ γ) '' Γ) = pathModulus Γ := by
  have h := pathModulus_image_moebius (a := 0) (b := 1) (c := 1) (d := 0) (by norm_num)
    (Γ := Γ) (fun γ hγ => ⟨(hΓ γ hγ).1, by simpa using (hΓ γ hγ).2⟩)
  have hfun : (fun z : ℂ => (0 * z + 1) / (1 * z + 0)) = fun z : ℂ => z⁻¹ := by
    funext z
    simp
  simpa only [hfun] using h

end TauCeti

end

end
