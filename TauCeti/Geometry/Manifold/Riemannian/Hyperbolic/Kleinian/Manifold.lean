/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.FiniteVolume
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Kleinian.Covolume
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Volume
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Covering
public import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
public import TauCeti.Topology.Homotopy.Monodromy.FundamentalGroup

/-!
# The hyperbolic manifold structure of a torsion-free Kleinian quotient

Let `Γ ≤ PSL(2, ℂ)` be a discrete torsion-free subgroup, a torsion-free Kleinian group. This file
packages the quotient `Γ \ ℍ³`, where `ℍ³ = UpperHalfSpace ℂ`, as a complete hyperbolic
three-manifold of finite volume exactly when `Γ` is cofinite.

The charted-space and manifold structures are the quotient manifold instances of the free,
properly discontinuous action of `Γ` on `ℍ³`; the Riemannian metric is the descent of the
hyperbolic metric of `ℍ³` along the orbit projection (`ContMDiffRiemannianMetric.quotient`), the
projection is a quotient covering map and a local Riemannian isometry, and the quotient metric is
complete. The metric has constant curvature `-1`, so it bundles as a `HyperbolicMetric`, and its
total Riemannian volume is the covolume of `Γ`. The subgroup `Γ` is cofinite exactly when this
canonical metric has finite volume.

## Main definitions

* `TauCeti.KleinianQuotient Γ`: the orbit space `Γ \ ℍ³` of a subgroup `Γ ≤ PSL(2, ℂ)`.
* `TauCeti.KleinianQuotient.riemannianMetric Γ`: the descended hyperbolic metric on `Γ \ ℍ³`.
* `TauCeti.KleinianQuotient.kleinianHyperbolicMetric Γ`: the quotient metric bundled with
  completeness and constant curvature `-1` as a `HyperbolicMetric`.

## Main results

* `TauCeti.KleinianQuotient.instChartedSpace`, `instIsManifold`: `Γ \ ℍ³` is a smooth manifold
  modelled on `WithLp 2 (ℂ × ℝ)`, and it is Hausdorff, regular, second countable and
  preconnected.
* `TauCeti.KleinianQuotient.isQuotientCoveringMap`: the projection `ℍ³ → Γ \ ℍ³` is a quotient
  covering map; `isLocalRiemannianIsometry_quotientMk`: it is a local Riemannian isometry.
* `TauCeti.KleinianQuotient.fundamentalGroupEquiv`: `π₁(Γ \ ℍ³) ≃* Γ`.
* `TauCeti.KleinianQuotient.isGeodesicallyCompleteAt`,
  `completeSpace_ofRiemannianMetric`: the quotient metric is complete.
* `TauCeti.KleinianQuotient.isHyperbolic`, `kleinianHyperbolicMetric`: `Γ \ ℍ³` is hyperbolic;
  `isGeodesicallyCompleteAt`/`completeSpace_ofRiemannianMetric` give completeness.
* `TauCeti.KleinianQuotient.riemannianVolume_univ`: the total volume of `Γ \ ℍ³` equals the
  covolume of `Γ` on `ℍ³`.
* `TauCeti.KleinianQuotient.hasFiniteVolume_iff_isCofiniteKleinian`: the canonical hyperbolic
  metric has finite volume exactly when `Γ` is a cofinite Kleinian group, and
  `isFiniteVolumeHyperbolic_of_isCofiniteKleinian` gives the corresponding
  `TauCeti.IsFiniteVolumeHyperbolic` instance.

## References

* A. F. Beardon, *The Geometry of Discrete Groups*, Springer GTM 91 (1983), §5.3.
* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Springer GTM 149 (2019),
  Chapter 10 (hyperbolic 3-manifolds).
* W. P. Thurston, *Three-dimensional manifolds, Kleinian groups and hyperbolic geometry*, Bull.
  Amer. Math. Soc. (N.S.) 6 (1982), 357–381.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold MatrixGroups Pointwise

namespace TauCeti

/-- The quotient `Γ \ ℍ³` of hyperbolic three-space by a subgroup `Γ ≤ PSL(2, ℂ)`. -/
abbrev KleinianQuotient (Γ : Subgroup PSL(2, ℂ)) : Type _ :=
  MulAction.orbitRel.Quotient Γ (UpperHalfSpace ℂ)

namespace KleinianQuotient

variable {Γ : Subgroup PSL(2, ℂ)}

local notation "J" => 𝓘(ℝ, WithLp 2 (ℂ × ℝ))

/-- The smooth (`C^∞`) hyperbolic metric of `ℍ³`, as used for descending to the quotient. -/
abbrev baseMetric : ContMDiffRiemannianMetric J ∞ (WithLp 2 (ℂ × ℝ))
    (fun x : UpperHalfSpace ℂ ↦ TangentSpace J x) :=
  (UpperHalfSpace.hyperbolicMetric (E := ℂ)).metric

/-! ### Topology and manifold structure -/

/-- The base point of `Γ \ ℍ³`, the orbit of `i = (0, 1)`. -/
def basePoint (Γ : Subgroup PSL(2, ℂ)) : KleinianQuotient Γ :=
  Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ)) (UpperHalfSpace.basePoint (E := ℂ))

/-- A Kleinian quotient is nonempty. -/
instance instNonempty : Nonempty (KleinianQuotient Γ) :=
  ⟨basePoint Γ⟩

/-- A Kleinian quotient is Hausdorff when the group is discrete, since a discrete subgroup
of `PSL(2, ℂ)` acts properly discontinuously on the Hausdorff space `ℍ³`. -/
instance instT2Space [DiscreteTopology Γ] : T2Space (KleinianQuotient Γ) :=
  t2Space_of_properlyDiscontinuousSMul_of_t2Space

/-- A Kleinian quotient is locally compact, as an open quotient of `ℍ³`. -/
instance instLocallyCompactSpace : LocallyCompactSpace (KleinianQuotient Γ) :=
  MulAction.isOpenQuotientMap_quotientMk.locallyCompactSpace

/-- A Kleinian quotient is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology (KleinianQuotient Γ) :=
  ContinuousConstSMul.secondCountableTopology

/-- A Kleinian quotient is regular Hausdorff: a Hausdorff locally compact quotient is regular. -/
instance instT3Space [DiscreteTopology Γ] : T3Space (KleinianQuotient Γ) :=
  inferInstance

/-- A Kleinian quotient is Lindelöf, being second countable. -/
instance instLindelofSpace : LindelofSpace (KleinianQuotient Γ) :=
  inferInstance

/-- A Kleinian quotient is preconnected, since `ℍ³` is. -/
instance instPreconnectedSpace : PreconnectedSpace (KleinianQuotient Γ) :=
  inferInstance

/-- The Borel structure on `Γ \ ℍ³` is the quotient Borel structure. -/
instance instBorelSpace [DiscreteTopology Γ] : BorelSpace (KleinianQuotient Γ) := by
  have : ProperSMul Γ (UpperHalfSpace ℂ) := by
    have hclosed : IsClosed (Γ : Set PSL(2, ℂ)) := Subgroup.isClosed_of_discreteTopology
    infer_instance
  exact MulAction.borelSpace_orbitRel_quotient

/-- The quotient of `ℍ³` by a torsion-free discrete subgroup is a charted space modelled on
`WithLp 2 (ℂ × ℝ)`, by the quotient charted-space structure of a free action. -/
@[instance_reducible] instance instChartedSpace [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    ChartedSpace (WithLp 2 (ℂ × ℝ)) (KleinianQuotient Γ) := by
  have : IsCancelSMul Γ (UpperHalfSpace ℂ) :=
    ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  infer_instance

/-- The quotient of `ℍ³` by a torsion-free discrete subgroup is a smooth manifold. -/
instance instIsManifold [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsManifold J ∞ (KleinianQuotient Γ) := by
  have : IsCancelSMul Γ (UpperHalfSpace ℂ) :=
    ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  infer_instance

/-! ### The quotient metric -/

/-- The smooth hyperbolic metric of `ℍ³` agrees with the installed metric on tangent vectors. -/
private theorem baseMetric_inner_eq (x : UpperHalfSpace ℂ) (v w : TangentSpace J x) :
    baseMetric.inner x v w = UpperHalfSpace.riemannianMetric.inner x v w := by
  change baseMetric.toRiemannianMetric.inner x v w =
    UpperHalfSpace.riemannianMetric.toRiemannianMetric.inner x v w
  exact congrArg
    (fun m : RiemannianMetric (fun x : UpperHalfSpace ℂ ↦ TangentSpace J x) ↦ m.inner x v w)
    (UpperHalfSpace.hyperbolicMetric_toRiemannianMetric (E := ℂ))

/-- The Möbius action of `Γ` on `ℍ³` preserves the hyperbolic metric. -/
theorem hyperbolicMetric_inner_mfderiv_smul (γ : Γ) (x : UpperHalfSpace ℂ)
    (v w : TangentSpace J x) :
    baseMetric.inner (γ • x)
        (mfderiv J J (γ • ·) x v) (mfderiv J J (γ • ·) x w) =
      baseMetric.inner x v w := by
  have h := (UpperHalfSpace.pslToIsom (γ : PSL(2, ℂ))).inner_mfderiv x v w
  have hfun : (fun z : UpperHalfSpace ℂ => (γ : PSL(2, ℂ)) • z) =
      ⇑(UpperHalfSpace.pslToIsom (γ : PSL(2, ℂ))) := by
    funext z
    exact (UpperHalfSpace.pslToIsom_apply _ z).symm
  rw [← hfun] at h
  rw [baseMetric_inner_eq (γ • x) (mfderiv J J (γ • ·) x v) (mfderiv J J (γ • ·) x w),
    baseMetric_inner_eq x v w]
  simpa [UpperHalfSpace.riemannianMetric_inner, UpperHalfSpace.inner_def, Subgroup.smul_def]
    using h

/-- **The metric of a torsion-free Kleinian quotient**: the descent of the hyperbolic metric of
`ℍ³` along the orbit projection. -/
abbrev riemannianMetric (Γ : Subgroup PSL(2, ℂ)) [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    ContMDiffRiemannianMetric J ∞ (WithLp 2 (ℂ × ℝ))
      (fun y : KleinianQuotient Γ ↦ TangentSpace J y) := by
  have : IsCancelSMul Γ (UpperHalfSpace ℂ) :=
    ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  exact Bundle.ContMDiffRiemannianMetric.quotient
    (G := Γ) (M := UpperHalfSpace ℂ) (g := baseMetric)
    (fun γ => hyperbolicMetric_inner_mfderiv_smul γ)

/-- The quotient carries the descended hyperbolic metric. -/
@[instance_reducible] instance instRiemannianBundle [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    RiemannianBundle (fun y : KleinianQuotient Γ ↦ TangentSpace J y) :=
  ⟨(riemannianMetric Γ).toRiemannianMetric⟩

/-- The descended metric is smooth. -/
instance instIsContMDiffRiemannianBundle [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsContMDiffRiemannianBundle J ∞ (WithLp 2 (ℂ × ℝ))
      (fun y : KleinianQuotient Γ ↦ TangentSpace J y) :=
  Bundle.instIsContMDiffRiemannianBundle (riemannianMetric Γ)

/-- The descended metric is continuous. -/
instance instIsContinuousRiemannianBundle [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsContinuousRiemannianBundle (WithLp 2 (ℂ × ℝ))
      (fun y : KleinianQuotient Γ ↦ TangentSpace J y) :=
  Bundle.instIsContinuousRiemannianBundle (riemannianMetric Γ).toContinuousRiemannianMetric

/-- The inner product of tangent vectors of a torsion-free Kleinian quotient is that of the
descended metric `riemannianMetric Γ`. -/
theorem inner_eq_riemannianMetric_inner [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (y : KleinianQuotient Γ) (v w : TangentSpace J y) :
    inner ℝ v w = (riemannianMetric Γ).inner y v w :=
  (rfl)

/-- The descended metric at the orbit of `x`, applied to the images of two tangent vectors at `x`,
is their hyperbolic inner product at `x`. -/
theorem riemannianMetric_inner_mfderiv [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (x : UpperHalfSpace ℂ) (v w : TangentSpace J x) :
    (riemannianMetric Γ).inner (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ)) x)
        (mfderiv J J (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) x v)
        (mfderiv J J (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) x w) =
      baseMetric.inner x v w := by
  have : IsCancelSMul Γ (UpperHalfSpace ℂ) :=
    ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  exact Bundle.ContMDiffRiemannianMetric.quotient_inner_mfderiv
    (G := Γ) (M := UpperHalfSpace ℂ) (g := baseMetric)
    (fun γ => hyperbolicMetric_inner_mfderiv_smul γ) x v w

/-- **The projection `ℍ³ → Γ \ ℍ³` is a local Riemannian isometry.** -/
theorem isLocalRiemannianIsometry_quotientMk [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsLocalRiemannianIsometry J J
      (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) := by
  have : IsCancelSMul Γ (UpperHalfSpace ℂ) :=
    ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  have h := Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_quotient
    (G := Γ) (M := UpperHalfSpace ℂ) (g := baseMetric)
    (fun γ => hyperbolicMetric_inner_mfderiv_smul γ)
  convert h using 2
  rw [UpperHalfSpace.riemannianBundle_g, baseMetric,
    UpperHalfSpace.hyperbolicMetric_toRiemannianMetric]

/-! ### The covering projection and its fundamental group -/

/-- **The projection `ℍ³ → Γ \ ℍ³` is a quotient covering map.** -/
theorem isQuotientCoveringMap [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) Γ := by
  have : IsCancelSMul Γ (UpperHalfSpace ℂ) :=
    ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- **The projection `ℍ³ → Γ \ ℍ³` is a covering map.** -/
theorem isCoveringMap [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) :=
  (isQuotientCoveringMap (Γ := Γ)).isCoveringMap

/-- **The projection `ℍ³ → Γ \ ℍ³` is a local homeomorphism.** -/
theorem isLocalHomeomorph_quotientMk [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) :=
  (isQuotientCoveringMap (Γ := Γ)).isLocalHomeomorph

/-- The projection `ℍ³ → Γ \ ℍ³` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_quotientMk [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsLocalDiffeomorph J J ∞
      (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) := by
  have : IsCancelSMul Γ (UpperHalfSpace ℂ) :=
    ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  exact TauCeti.isLocalDiffeomorph_quotientMk

/-- **The fundamental group of a torsion-free Kleinian quotient is `Γ`.** The isomorphism depends
on a point `x` of `ℍ³` over the base point; it sends the class of a loop whose lift from `x` ends
at `γ • x` to `γ⁻¹`. -/
def fundamentalGroupEquiv [DiscreteTopology Γ] [IsMulTorsionFree Γ] (x : UpperHalfSpace ℂ) :
    FundamentalGroup (KleinianQuotient Γ) (Quotient.mk _ x) ≃* Γ :=
  (isQuotientCoveringMap (Γ := Γ)).fundamentalGroupMulEquiv ⟨x, rfl⟩

/-- The isomorphism `fundamentalGroupEquiv Γ x` sends the class of a loop `p` to `γ⁻¹`, if the
lift `c` of `p` to `ℍ³` which starts at `x` ends at `γ • x`. -/
theorem fundamentalGroupEquiv_apply_of_lift [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    {x : UpperHalfSpace ℂ}
    {p : Path (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ)) x)
      (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ)) x)}
    {c : C(unitInterval, UpperHalfSpace ℂ)}
    (hc : Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ)) ∘ c = p)
    (h0 : c 0 = x) {γ : Γ} (h1 : c 1 = γ • x) :
    fundamentalGroupEquiv (Γ := Γ) x (.of (.mk p)) = γ⁻¹ :=
  (isQuotientCoveringMap (Γ := Γ)).fundamentalGroupMulEquiv_apply_of_lift hc h0 h1

/-! ### The quotient metric is the unique descended metric -/

/-- A smooth metric on `Γ \ ℍ³` is the descended hyperbolic metric exactly when the projection
pulls it back to the hyperbolic metric of `ℍ³`. -/
theorem eq_riemannianMetric_iff [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    {h : ContMDiffRiemannianMetric J ∞ (WithLp 2 (ℂ × ℝ))
      (fun y : KleinianQuotient Γ ↦ TangentSpace J y)} :
    h = riemannianMetric Γ ↔
      ∀ (x : UpperHalfSpace ℂ) (v w : TangentSpace J x),
        h.inner (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ)) x)
            (mfderiv J J (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) x v)
            (mfderiv J J (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) x w) =
          baseMetric.inner x v w := by
  refine ⟨fun hh x v w => hh ▸ riemannianMetric_inner_mfderiv x v w, fun hh => ?_⟩
  have : IsCancelSMul Γ (UpperHalfSpace ℂ) :=
    ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  have hπ : IsLocalDiffeomorph J J ((∞ : ℕ∞ω) + 1)
      (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) :=
    isLocalDiffeomorph_quotientMk
  refine (ContMDiffRiemannianMetric.pullback_eq_iff_eq_quotient
    (G := Γ) (M := UpperHalfSpace ℂ) (g := baseMetric)
    (hg := fun γ => hyperbolicMetric_inner_mfderiv_smul γ)
    h hπ.contMDiff fun x => (hπ.isInvertible_mfderiv (by simp) x).injective).1 ?_
  ext x v w
  rw [ContMDiffRiemannianMetric.pullback_inner]
  exact hh x v w

/-! ### Completeness -/

/-- Every geodesic of a torsion-free Kleinian quotient is defined for all time: it lifts to a
geodesic of the complete hyperbolic space `ℍ³`, and the projection is a local Riemannian
isometry. -/
theorem isGeodesicallyCompleteAt [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (y : KleinianQuotient Γ) : Manifold.IsGeodesicallyCompleteAt J (KleinianQuotient Γ) y := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  exact isLocalRiemannianIsometry_quotientMk.isGeodesicallyCompleteAt
    (TauCeti.Manifold.isGeodesicallyCompleteAt_of_completeSpace x)

/-- **The quotient metric of a torsion-free Kleinian quotient is complete** for its Riemannian
distance. -/
theorem completeSpace_ofRiemannianMetric [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    let : MetricSpace (KleinianQuotient Γ) := MetricSpace.ofRiemannianMetric J _
    CompleteSpace (KleinianQuotient Γ) := by
  let : MetricSpace (KleinianQuotient Γ) := MetricSpace.ofRiemannianMetric J _
  let y : KleinianQuotient Γ := Quotient.mk _ (TauCeti.UpperHalfSpace.basePoint (E := ℂ))
  exact (TauCeti.Manifold.completeSpace_iff_isGeodesicallyCompleteAt (I := J) y).2
    (isGeodesicallyCompleteAt y)

/-! ### Hyperbolicity -/

/-- **A torsion-free Kleinian quotient is hyperbolic**: the descended metric is complete and has
constant curvature `-1`. -/
noncomputable def kleinianHyperbolicMetric [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    HyperbolicMetric (I := J) (M := KleinianQuotient Γ) where
  metric := riemannianMetric Γ
  complete := by
    let : RiemannianBundle (fun y : KleinianQuotient Γ ↦ TangentSpace J y) :=
      ⟨(riemannianMetric Γ).toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (WithLp 2 (ℂ × ℝ))
        (fun y : KleinianQuotient Γ ↦ TangentSpace J y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := J) (n := ∞) (F := WithLp 2 (ℂ × ℝ))
        (V := fun y : KleinianQuotient Γ ↦ TangentSpace J y)
    exact completeSpace_ofRiemannianMetric
  curvature := by
    have : IsCancelSMul Γ (UpperHalfSpace ℂ) :=
      ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
    have h := Bundle.ContMDiffRiemannianMetric.isConstantCurvatureTensor_quotient_iff
      (G := Γ) (M := UpperHalfSpace ℂ) (g := baseMetric)
      (fun γ => hyperbolicMetric_inner_mfderiv_smul γ) (-1)
    exact h.mpr (UpperHalfSpace.hyperbolicMetric (E := ℂ)).curvature

/-- A torsion-free Kleinian quotient is a hyperbolic manifold. -/
theorem isHyperbolic [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsHyperbolic (I := J) (M := KleinianQuotient Γ) :=
  isHyperbolic_iff.mpr ⟨kleinianHyperbolicMetric⟩

/-! ### Volume and finite volume -/

/-- The group `Γ` has a fundamental domain for the Riemannian volume of `ℍ³`. -/
private theorem hasFundamentalDomain_riemannianVolume [DiscreteTopology Γ] :
    HasFundamentalDomain Γ (UpperHalfSpace ℂ) (riemannianVolume J (UpperHalfSpace ℂ)) := by
  rw [← UpperHalfSpace.volume_eq_riemannianVolume]
  infer_instance

/-- **The total volume of `Γ \ ℍ³` is the covolume of `Γ`.** -/
theorem riemannianVolume_univ [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    riemannianVolume J (KleinianQuotient Γ) univ =
      covolume Γ (UpperHalfSpace ℂ) (riemannianVolume J (UpperHalfSpace ℂ)) := by
  have hinner : ∀ x (v w : TangentSpace J x),
      ⟪mfderiv J J (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) x v,
        mfderiv J J (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) x w⟫_ℝ = ⟪v, w⟫_ℝ :=
    fun x v w => (isLocalRiemannianIsometry_quotientMk (Γ := Γ)).inner_mfderiv x v w
  have hdim : Module.finrank ℝ (WithLp 2 (ℂ × ℝ)) =
      Module.finrank ℝ (WithLp 2 (ℂ × ℝ)) := rfl
  have : HasFundamentalDomain Γ (UpperHalfSpace ℂ)
      (riemannianVolume J (UpperHalfSpace ℂ)) :=
    hasFundamentalDomain_riemannianVolume
  exact (isQuotientCoveringMap (Γ := Γ)).riemannianVolume_univ_eq_covolume hinner hdim

/-- The volume of a torsion-free Kleinian quotient is positive. -/
theorem riemannianVolume_univ_pos [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    0 < riemannianVolume J (KleinianQuotient Γ) univ := by
  rw [riemannianVolume_univ]
  have hcov : covolume Γ (UpperHalfSpace ℂ) (riemannianVolume J (UpperHalfSpace ℂ)) =
      covolume Γ (UpperHalfSpace ℂ) (volume : Measure (UpperHalfSpace ℂ)) := by
    rw [UpperHalfSpace.volume_eq_riemannianVolume]
  rw [hcov]
  exact TauCeti.UpperHalfSpace.covolume_pos (Γ := Γ)

/-- The volume of a torsion-free Kleinian quotient is finite exactly when the group is cofinite. -/
theorem riemannianVolume_univ_ne_top_iff [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    riemannianVolume J (KleinianQuotient Γ) univ ≠ (∞ : ℝ≥0∞) ↔ Γ.IsCofiniteKleinian := by
  rw [riemannianVolume_univ]
  have hcov : covolume Γ (UpperHalfSpace ℂ) (riemannianVolume J (UpperHalfSpace ℂ)) =
      covolume Γ (UpperHalfSpace ℂ) (volume : Measure (UpperHalfSpace ℂ)) := by
    rw [UpperHalfSpace.volume_eq_riemannianVolume]
  rw [hcov]
  exact (Subgroup.isCofiniteKleinian_iff_covolume_ne_top (Γ := Γ)).symm

/-- The volume of a torsion-free Kleinian quotient is a finite measure exactly when the group is
cofinite. -/
theorem isCofiniteKleinian_iff_isFiniteMeasure [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    Γ.IsCofiniteKleinian ↔ IsFiniteMeasure (riemannianVolume J (KleinianQuotient Γ)) := by
  rw [← riemannianVolume_univ_ne_top_iff]
  exact ⟨fun h => ⟨by simpa [lt_top_iff_ne_top] using h⟩,
    fun h => ne_of_lt h.measure_univ_lt_top⟩

/-- A cofinite torsion-free Kleinian quotient has finite total volume. -/
theorem riemannianVolume_univ_lt_top [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (h : Γ.IsCofiniteKleinian) :
    riemannianVolume J (KleinianQuotient Γ) univ < (∞ : ℝ≥0∞) :=
  lt_top_iff_ne_top.mpr ((riemannianVolume_univ_ne_top_iff).mpr h)

/-- **The canonical hyperbolic metric of `Γ \ ℍ³` has finite volume exactly when `Γ` is a
cofinite Kleinian group.** -/
theorem hasFiniteVolume_kleinianHyperbolicMetric_iff [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    (kleinianHyperbolicMetric (Γ := Γ)).HasFiniteVolume ↔ Γ.IsCofiniteKleinian := by
  rw [HyperbolicMetric.hasFiniteVolume_iff]
  have hmeas : riemannianVolume J (KleinianQuotient Γ) univ =
      covolume Γ (UpperHalfSpace ℂ) (riemannianVolume J (UpperHalfSpace ℂ)) :=
    riemannianVolume_univ
  have hcov : covolume Γ (UpperHalfSpace ℂ) (riemannianVolume J (UpperHalfSpace ℂ)) =
      covolume Γ (UpperHalfSpace ℂ) (volume : Measure (UpperHalfSpace ℂ)) := by
    rw [UpperHalfSpace.volume_eq_riemannianVolume]
  rw [hcov] at hmeas
  constructor
  · intro h
    have hlt : riemannianVolume J (KleinianQuotient Γ) univ ≠ (∞ : ℝ≥0∞) :=
      (ne_of_lt h.measure_univ_lt_top)
    rw [hmeas] at hlt
    exact (Subgroup.isCofiniteKleinian_iff_covolume_ne_top (Γ := Γ)).mpr hlt
  · intro h
    have hne : covolume Γ (UpperHalfSpace ℂ) (volume : Measure (UpperHalfSpace ℂ)) ≠
        (∞ : ℝ≥0∞) :=
      (Subgroup.isCofiniteKleinian_iff_covolume_ne_top (Γ := Γ)).mp h
    have hne' : riemannianVolume J (KleinianQuotient Γ) univ ≠ (∞ : ℝ≥0∞) := by
      rw [hmeas]
      exact hne
    exact ⟨lt_top_iff_ne_top.mpr hne'⟩

/-- **A cofinite torsion-free Kleinian quotient is hyperbolic of finite volume** (in the sense of
`TauCeti.IsFiniteVolumeHyperbolic`, using the canonical quotient metric). -/
theorem isFiniteVolumeHyperbolic_of_isCofiniteKleinian [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (h : Γ.IsCofiniteKleinian) : IsFiniteVolumeHyperbolic J (KleinianQuotient Γ) := by
  rw [isFiniteVolumeHyperbolic_iff]
  exact ⟨kleinianHyperbolicMetric (Γ := Γ),
    (hasFiniteVolume_kleinianHyperbolicMetric_iff (Γ := Γ)).mpr h⟩

/-- **Finite-volume criterion for a torsion-free Kleinian quotient.** If finiteness of the volume
of a hyperbolic metric on `Γ \ ℍ³` is independent of the chosen hyperbolic metric (the
hypothesis `hind`), then `Γ \ ℍ³` is hyperbolic of finite volume exactly when `Γ` is a cofinite
Kleinian group. The direction from cofinite `Γ` is unconditional
(`isFiniteVolumeHyperbolic_of_isCofiniteKleinian`); the converse for an arbitrary hyperbolic
metric would require metric independence (Mostow rigidity), which is not available here. -/
theorem isFiniteVolumeHyperbolic_iff_isCofiniteKleinian [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (hind : ∀ g : HyperbolicMetric (I := J) (M := KleinianQuotient Γ),
      g.HasFiniteVolume → (kleinianHyperbolicMetric (Γ := Γ)).HasFiniteVolume) :
    IsFiniteVolumeHyperbolic J (KleinianQuotient Γ) ↔ Γ.IsCofiniteKleinian := by
  rw [isFiniteVolumeHyperbolic_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact (hasFiniteVolume_kleinianHyperbolicMetric_iff (Γ := Γ)).mp (hind g hg)
  · intro h
    exact ⟨kleinianHyperbolicMetric (Γ := Γ),
      (hasFiniteVolume_kleinianHyperbolicMetric_iff (Γ := Γ)).mpr h⟩

end KleinianQuotient

end TauCeti
