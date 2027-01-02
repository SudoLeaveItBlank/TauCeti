/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Compactness.SigmaCompact
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Kleinian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.FixedPoint
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.ProperAction
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import TauCeti.Topology.Algebra.GroupAction.FiniteGeneration
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
public import TauCeti.Topology.Algebra.ProperAction.Basic
public import TauCeti.Topology.Covering.Quotient

/-!
# The proper action of `PGL(2, ℂ)` on hyperbolic three-space

The Möbius action of `PSL(2, ℂ)` on `ℍ³ = UpperHalfSpace ℂ` is proper (see
`TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.ProperAction`).
Over the algebraically closed field `ℂ`, every class in `PGL(2, ℂ)` has a representative of
determinant one, and the natural map `toPGL : PSL(2, ℂ) → PGL(2, ℂ)` is a homeomorphism: it is a
continuous bijection between locally compact groups, hence open by the open mapping theorem for
σ-compact topological groups. This lets us transport the action and its properness to
`PGL(2, ℂ)`.

The file also records the projective Kleinian discreteness bridge. A subgroup of
`PGL(2, ℂ)` acts properly discontinuously on `ℍ³` exactly when it is discrete, so a quotient
covering map `ℍ³ → X` forces the deck group to be discrete; conversely a discrete torsion-free
subgroup gives a quotient covering map. A discrete subgroup is closed, countable and has finite
point stabilisers, and its cobounded action is finitely generated.

## Main results

* `TauCeti.UpperHalfSpace.instProperSMulPGL`: `ProperSMul PGL(2, ℂ) (UpperHalfSpace ℂ)`.
* `TauCeti.UpperHalfSpace.isProperMap_pgl_smul`, `isQuotientMap_pgl_smul`,
  `isCompact_stabilizer_pgl`, `pglQuotientStabilizerHomeomorphAt`: the orbit map of the proper
  `PGL(2, ℂ)`-action is proper and a quotient map, stabilisers are compact, and `ℍ³` is the
  homogeneous space `PGL(2, ℂ) / PGL(2, ℂ)_z`.
* `Subgroup.properlyDiscontinuousSMul_iff_discreteTopology_upperHalfSpace`: a subgroup of
  `PGL(2, ℂ)` acts properly discontinuously on `ℍ³` exactly when it is discrete.
* `Subgroup.IsTorsionFreeKleinianPGL`: torsion-free Kleinian groups in the full projective
  group, with `Subgroup.isTorsionFreeKleinianPGL_iff_discreteTopology_and_isMulTorsionFree`.
* `IsQuotientCoveringMap.discreteTopology_upperHalfSpace`, `isClosed_upperHalfSpace`,
  `finite_stabilizer_upperHalfSpace`, `orbitRelQuotientHomeomorph_upperHalfSpace`: a quotient
  covering of `ℍ³` by a subgroup of `PGL(2, ℂ)` has discrete, closed deck group with finite
  stabilisers and identifies its base with the orbit space.
* `isQuotientCoveringMap_quotientMk_upperHalfSpace`,
  `isCoveringMap_quotientMk_upperHalfSpace`: a discrete torsion-free subgroup of `PGL(2, ℂ)`
  gives a quotient covering map of `ℍ³`.

## References

* A. F. Beardon, *The Geometry of Discrete Groups*, Springer GTM 91 (1983), §5.3.
* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups Acting on Hyperbolic Space*, Springer (1998),
  Chapter 1 and Chapter 2, §1.
-/

public section

noncomputable section

open scoped MatrixGroups
open Matrix.SpecialLinearGroup Topology TauCeti TauCeti.UpperHalfSpace

namespace TauCeti.UpperHalfSpace

/-! ### The projective general linear group over `ℂ` -/

/-- `SL(2, ℂ)` is σ-compact: it is a closed subset of the finite-dimensional space of
`2 × 2` complex matrices. -/
private instance instSigmaCompactSpaceSL2Complex : SigmaCompactSpace SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.sigmaCompactSpace

/-- `PSL(2, ℂ)` is σ-compact as a continuous image of `SL(2, ℂ)`. -/
private instance instSigmaCompactSpacePSL2Complex : SigmaCompactSpace PSL(2, ℂ) := by
  rw [← isSigmaCompact_univ_iff]
  have h := isSigmaCompact_range (f := (QuotientGroup.mk : SL(2, ℂ) → PSL(2, ℂ)))
    QuotientGroup.continuous_mk
  rwa [Set.range_eq_univ.mpr QuotientGroup.mk_surjective] at h

/-- `PGL(2, ℂ)` is weakly locally compact as an open quotient of `GL(2, ℂ)`. -/
private instance instWeaklyLocallyCompactSpacePGL2Complex :
    WeaklyLocallyCompactSpace PGL(2, ℂ) := by
  have : WeaklyLocallyCompactSpace (GL (Fin 2) ℂ) := inferInstance
  exact (Matrix.ProjGenLinGroup.isOpenQuotientMap_mk
    (n := Fin 2) (R := ℂ)).weaklyLocallyCompactSpace

/-- `PGL(2, ℂ)` is locally compact: it is regular Hausdorff and weakly locally compact. -/
private instance instLocallyCompactSpacePGL2Complex : LocallyCompactSpace PGL(2, ℂ) where
  local_compact_nhds x n hn := by
    have hcar : ∀ (y : PGL(2, ℂ)) (s : Set PGL(2, ℂ)), s ∈ 𝓝 y →
        ∃ t ∈ 𝓝 y, IsClosed t ∧ t ⊆ s :=
      Iff.mp ((regularSpace_tfae PGL(2, ℂ)).out 1 4) (inferInstance : RegularSpace PGL(2, ℂ))
    obtain ⟨K, hKc, hK⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds x
    obtain ⟨T, hT, hTc, hTsub⟩ := hcar x n hn
    exact ⟨K ∩ T, Filter.inter_mem hK hT, Set.inter_subset_right.trans hTsub,
      hKc.inter_right hTc⟩

/-- Over `ℂ`, the natural map `PSL(2, ℂ) → PGL(2, ℂ)` is surjective: every class has a
representative of determinant one. -/
private theorem toPGL_surjective_complex :
    Function.Surjective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℂ)) := by
  intro g
  let e := Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ)
  refine ⟨e g, ?_⟩
  rw [← Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed_symm_apply
    (n := Fin 2) (F := ℂ) (e g)]
  exact e.symm_apply_apply g

/-- Over `ℂ`, `toPGL : PSL(2, ℂ) → PGL(2, ℂ)` is open: it is a continuous surjection from a
σ-compact group onto a locally compact group. -/
private theorem isOpenMap_toPGL_complex :
    IsOpenMap (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℂ)) :=
  MonoidHom.isOpenMap_of_sigmaCompact
    (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℂ))
    toPGL_surjective_complex
    (Matrix.ProjectiveSpecialLinearGroup.continuous_toPGL (n := Fin 2) (R := ℂ))

/-- Over `ℂ`, the natural map `PSL(2, ℂ) → PGL(2, ℂ)` is an open embedding. -/
private theorem isOpenEmbedding_toPGL_complex :
    IsOpenEmbedding (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℂ)) :=
  .of_continuous_injective_isOpenMap
    (Matrix.ProjectiveSpecialLinearGroup.continuous_toPGL (n := Fin 2) (R := ℂ))
    Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
    isOpenMap_toPGL_complex

/-- The homeomorphism `PSL(2, ℂ) ≃ₜ PGL(2, ℂ)` given by `toPGL`. -/
private noncomputable def homeomorphPSLPGLComplex : PSL(2, ℂ) ≃ₜ PGL(2, ℂ) :=
  (Equiv.ofBijective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℂ))
      ⟨Matrix.ProjectiveSpecialLinearGroup.toPGL_injective,
        toPGL_surjective_complex⟩).toHomeomorphOfContinuousOpen
    (Matrix.ProjectiveSpecialLinearGroup.continuous_toPGL (n := Fin 2) (R := ℂ))
    isOpenMap_toPGL_complex

/-- The inverse `PGL(2, ℂ) → PSL(2, ℂ)` of `toPGL` is an embedding: it is the inverse of an
open embedding. -/
private theorem isEmbedding_isoPSL_complex :
    IsEmbedding (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ)) := by
  have hfun : (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ) :
      PGL(2, ℂ) → PSL(2, ℂ)) = homeomorphPSLPGLComplex.symm := by
    funext g
    apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
    have hleft : Matrix.ProjectiveSpecialLinearGroup.toPGL
        ((Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ)) g) = g := by
      rw [← Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed_symm_apply (n := Fin 2) (F := ℂ)]
      exact (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed
        (n := Fin 2) (F := ℂ)).symm_apply_apply g
    have hright : Matrix.ProjectiveSpecialLinearGroup.toPGL
        (homeomorphPSLPGLComplex.symm g) = g := by
      change homeomorphPSLPGLComplex (homeomorphPSLPGLComplex.symm g) = g
      exact homeomorphPSLPGLComplex.apply_symm_apply g
    exact hleft.trans hright.symm
  rw [hfun]
  exact homeomorphPSLPGLComplex.symm.isEmbedding

/-! ### The action and its properness -/

/-- `PGL(2, ℂ)` acts on `ℍ³` through the isomorphism `PGL(2, ℂ) ≃* PSL(2, ℂ)` over the
algebraically closed field `ℂ`. -/
instance instMulActionPGLUpperHalfSpace : MulAction PGL(2, ℂ) (UpperHalfSpace ℂ) :=
  MulAction.compHom (UpperHalfSpace ℂ)
    (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ)).toMonoidHom

/-- The `PGL(2, ℂ)`-action on `ℍ³` is the `PSL(2, ℂ)`-action through `isoPSLOfAlgClosed`. -/
@[simp]
theorem pgl_smul_def (g : PGL(2, ℂ)) (z : UpperHalfSpace ℂ) :
    g • z =
      (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ) g) • z :=
  rfl

/-- The action of `toPGL q` agrees with the action of `q ∈ PSL(2, ℂ)`. -/
theorem toPGL_smul (q : PSL(2, ℂ)) (z : UpperHalfSpace ℂ) :
    (Matrix.ProjectiveSpecialLinearGroup.toPGL q) • z = q • z := by
  rw [pgl_smul_def]
  have h : (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ)
      (Matrix.ProjectiveSpecialLinearGroup.toPGL q)) = q := by
    rw [← Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed_symm_apply (n := Fin 2) (F := ℂ) q]
    exact (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed
      (n := Fin 2) (F := ℂ)).apply_symm_apply q
  rw [h]

/-- `PGL(2, ℂ)` acts transitively on `ℍ³`, since `PSL(2, ℂ)` does. -/
private instance instIsPretransitivePGLUpperHalfSpace :
    MulAction.IsPretransitive PGL(2, ℂ) (UpperHalfSpace ℂ) where
  exists_smul_eq x y := by
    obtain ⟨q, hq⟩ := MulAction.IsPretransitive.exists_smul_eq (M := PSL(2, ℂ)) x y
    let e := Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ)
    refine ⟨e.symm q, ?_⟩
    rw [pgl_smul_def, e.apply_symm_apply]
    exact hq

/-- **`PGL(2, ℂ)` acts properly on `ℍ³`.** The action of `PSL(2, ℂ)` is proper and `toPGL` is
an open embedding, so properness transfers along the group embedding. -/
instance instProperSMulPGLUpperHalfSpace : ProperSMul PGL(2, ℂ) (UpperHalfSpace ℂ) := by
  refine Topology.IsEmbedding.properSMul_of_isEmbedding
    (G := PSL(2, ℂ)) (H := PGL(2, ℂ))
    (X := UpperHalfSpace ℂ) (Y := UpperHalfSpace ℂ)
    (f := id) (φ := Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ))
    IsEmbedding.id isEmbedding_isoPSL_complex ?_ ?_
  · intro h y
    rw [pgl_smul_def]
    rfl
  · intro g y y' _
    exact ⟨(Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ)).symm g,
      (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ)).apply_symm_apply
        g⟩

/-- The orbit map `g ↦ g • z` of the proper `PGL(2, ℂ)`-action is proper, for every `z : ℍ³`. -/
theorem isProperMap_pgl_smul (z : UpperHalfSpace ℂ) :
    IsProperMap fun g : PGL(2, ℂ) ↦ g • z :=
  ProperSMul.isProperMap_smul_const (G := PGL(2, ℂ)) (X := UpperHalfSpace ℂ) z

/-- The orbit map `g ↦ g • z` is a quotient map: `PGL(2, ℂ)` acts transitively and properly, so
the orbit map is continuous, surjective and closed. -/
theorem isQuotientMap_pgl_smul (z : UpperHalfSpace ℂ) :
    IsQuotientMap fun g : PGL(2, ℂ) ↦ g • z :=
  (isProperMap_pgl_smul z).isClosedMap.isQuotientMap (by fun_prop)
    (MulAction.surjective_smul (M := PGL(2, ℂ)) z)

/-- The orbit map at the base point `(0, 1)` is proper. -/
theorem isProperMap_pgl_smul_basePoint :
    IsProperMap fun g : PGL(2, ℂ) ↦ g • (basePoint : UpperHalfSpace ℂ) :=
  isProperMap_pgl_smul basePoint

/-- The orbit map at the base point `(0, 1)` is a quotient map. -/
theorem isQuotientMap_pgl_smul_basePoint :
    IsQuotientMap fun g : PGL(2, ℂ) ↦ g • (basePoint : UpperHalfSpace ℂ) :=
  isQuotientMap_pgl_smul basePoint

/-- Every point stabiliser of the proper `PGL(2, ℂ)`-action on `ℍ³` is compact. -/
theorem isCompact_stabilizer_pgl (z : UpperHalfSpace ℂ) :
    IsCompact (MulAction.stabilizer PGL(2, ℂ) z : Set PGL(2, ℂ)) :=
  ProperSMul.isCompact_stabilizer (G := PGL(2, ℂ)) (X := UpperHalfSpace ℂ) z

/-- **`ℍ³` is the homogeneous space `PGL(2, ℂ) / PGL(2, ℂ)_z`.** For every `z : ℍ³`, the orbit
map of `z` induces a homeomorphism from the coset space of its stabiliser onto `ℍ³`. -/
noncomputable def pglQuotientStabilizerHomeomorphAt (z : UpperHalfSpace ℂ) :
    (PGL(2, ℂ) ⧸ MulAction.stabilizer PGL(2, ℂ) z) ≃ₜ UpperHalfSpace ℂ :=
  (ProperSMul.isClosedEmbedding_ofQuotientStabilizer (G := PGL(2, ℂ)) (X := UpperHalfSpace ℂ)
    z).isEmbedding.toHomeomorphOfSurjective <| by
      intro w
      obtain ⟨g, rfl⟩ := MulAction.IsPretransitive.exists_smul_eq (M := PGL(2, ℂ)) z w
      exact ⟨QuotientGroup.mk g, by simp⟩

/-- **`ℍ³` is the homogeneous space `PGL(2, ℂ) / PGL(2, ℂ)_basePoint`.** -/
noncomputable def pglQuotientStabilizerHomeomorph :
    (PGL(2, ℂ) ⧸ MulAction.stabilizer PGL(2, ℂ) (basePoint : UpperHalfSpace ℂ)) ≃ₜ
      UpperHalfSpace ℂ :=
  pglQuotientStabilizerHomeomorphAt basePoint

/-- `pglQuotientStabilizerHomeomorphAt z` sends the coset of `g` to `g • z`. -/
@[simp]
theorem pglQuotientStabilizerHomeomorphAt_mk (z : UpperHalfSpace ℂ) (g : PGL(2, ℂ)) :
    pglQuotientStabilizerHomeomorphAt z (QuotientGroup.mk g) = g • z := by
  rfl

/-- `pglQuotientStabilizerHomeomorph` sends the coset of `g` to `g • basePoint`. -/
@[simp]
theorem pglQuotientStabilizerHomeomorph_mk (g : PGL(2, ℂ)) :
    pglQuotientStabilizerHomeomorph (QuotientGroup.mk g) =
      g • (basePoint : UpperHalfSpace ℂ) := by
  exact pglQuotientStabilizerHomeomorphAt_mk basePoint g

end TauCeti.UpperHalfSpace

namespace Subgroup

/-! ### Proper discontinuity and discreteness for projective Kleinian groups -/

/-- A closed subgroup of `PGL(2, ℂ)` acts properly on `ℍ³`. -/
instance properSMul_upperHalfSpace (Γ : Subgroup PGL(2, ℂ)) [IsClosed (Γ : Set PGL(2, ℂ))] :
    ProperSMul Γ (UpperHalfSpace ℂ) :=
  inferInstance

/-- **Proper discontinuity is discreteness for subgroups of `PGL(2, ℂ)`.** Since `PGL(2, ℂ)`
acts properly on `ℍ³`, a subgroup acts properly discontinuously exactly when it is discrete. -/
theorem properlyDiscontinuousSMul_iff_discreteTopology_upperHalfSpace
    (Γ : Subgroup PGL(2, ℂ)) :
    ProperlyDiscontinuousSMul Γ (UpperHalfSpace ℂ) ↔ DiscreteTopology Γ :=
  Subgroup.properlyDiscontinuousSMul_iff_discreteTopology Γ

/-- A discrete subgroup of `PGL(2, ℂ)` acts properly discontinuously on `ℍ³`. -/
instance properlyDiscontinuousSMul_upperHalfSpace (Γ : Subgroup PGL(2, ℂ)) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ (UpperHalfSpace ℂ) :=
  (properlyDiscontinuousSMul_iff_discreteTopology_upperHalfSpace Γ).2 ‹_›

/-- A discrete subgroup of `PGL(2, ℂ)` is countable, since it acts properly discontinuously on the
σ-compact space `ℍ³`. -/
theorem countable_upperHalfSpace (Γ : Subgroup PGL(2, ℂ)) [DiscreteTopology Γ] : Countable Γ :=
  TauCeti.countable_of_properlyDiscontinuousSMul Γ (T := UpperHalfSpace ℂ)

/-- A discrete subgroup of `PGL(2, ℂ)` is closed. -/
theorem isClosed_upperHalfSpace (Γ : Subgroup PGL(2, ℂ)) [DiscreteTopology Γ] :
    IsClosed (Γ : Set PGL(2, ℂ)) :=
  Subgroup.isClosed_of_discreteTopology

/-- The stabiliser in a discrete subgroup of `PGL(2, ℂ)` of any point of `ℍ³` is finite. -/
theorem finite_stabilizer_upperHalfSpace (Γ : Subgroup PGL(2, ℂ)) [DiscreteTopology Γ]
    (z : UpperHalfSpace ℂ) : Finite (MulAction.stabilizer Γ z) :=
  TauCeti.finite_stabilizer_of_properlyDiscontinuousSMul z

/-- **A discrete cocompact subgroup of `PGL(2, ℂ)` is finitely generated.** -/
theorem fg_of_compactSpace_quotient_upperHalfSpace (Γ : Subgroup PGL(2, ℂ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ (UpperHalfSpace ℂ))] : Group.FG Γ :=
  ProperlyDiscontinuousSMul.fg_of_compactSpace Γ (UpperHalfSpace ℂ)

/-- A subgroup `Γ` of `PGL(2, ℂ)` is a **torsion-free projective Kleinian group** when it acts on
`ℍ³` properly discontinuously and freely. -/
structure IsTorsionFreeKleinianPGL (Γ : Subgroup PGL(2, ℂ)) : Prop where
  /-- `Γ` acts properly discontinuously on `ℍ³`. -/
  properlyDiscontinuousSMul : ProperlyDiscontinuousSMul Γ (UpperHalfSpace ℂ)
  /-- `Γ` acts freely on `ℍ³`: every stabiliser is trivial. -/
  stabilizer_eq_bot (p : UpperHalfSpace ℂ) : MulAction.stabilizer Γ p = ⊥

variable {Γ Δ : Subgroup PGL(2, ℂ)}

/-- A torsion-free projective Kleinian group is discrete. -/
theorem IsTorsionFreeKleinianPGL.discreteTopology (hΓ : Γ.IsTorsionFreeKleinianPGL) :
    DiscreteTopology Γ :=
  (properlyDiscontinuousSMul_iff_discreteTopology_upperHalfSpace Γ).mp hΓ.properlyDiscontinuousSMul

/-- A finite-order element of `PGL(2, ℂ)` fixes a point of `ℍ³`, via its image in `PSL(2, ℂ)`. -/
private theorem exists_smul_eq_self_of_isOfFinOrder_pgl {g : PGL(2, ℂ)} (hg : IsOfFinOrder g) :
    ∃ p : UpperHalfSpace ℂ, g • p = p := by
  let e := Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ)
  have hg' : IsOfFinOrder (e g) := by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩
  obtain ⟨p, hp⟩ := TauCeti.UpperHalfSpace.exists_smul_eq_self_of_isOfFinOrder hg'
  refine ⟨p, ?_⟩
  change e g • p = p
  exact hp

/-- A torsion-free projective Kleinian group is torsion free. -/
theorem IsTorsionFreeKleinianPGL.isMulTorsionFree (hΓ : Γ.IsTorsionFreeKleinianPGL) :
    IsMulTorsionFree Γ := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.2 fun g hg hfin ↦ hg ?_
  obtain ⟨p, hp⟩ := exists_smul_eq_self_of_isOfFinOrder_pgl
    (Submonoid.isOfFinOrder_coe.2 hfin)
  have hmem : g ∈ MulAction.stabilizer Γ p := by
    rwa [MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  rwa [hΓ.stabilizer_eq_bot p, mem_bot] at hmem

/-- **Torsion-free projective Kleinian groups are the discrete torsion-free subgroups of
`PGL(2, ℂ)`.** -/
theorem isTorsionFreeKleinianPGL_iff_discreteTopology_and_isMulTorsionFree :
    Γ.IsTorsionFreeKleinianPGL ↔ DiscreteTopology Γ ∧ IsMulTorsionFree Γ := by
  refine ⟨fun hΓ ↦ ⟨hΓ.discreteTopology, hΓ.isMulTorsionFree⟩, fun ⟨_, _⟩ ↦ ⟨inferInstance, ?_⟩⟩
  intro p
  rw [eq_bot_iff]
  intro g hg
  exact mem_bot.2 (ProperlyDiscontinuousSMul.isOfFinOrder_of_smul_eq hg).eq_one'

/-- **Torsion-free projective Kleinian groups are closed under subgroups.** -/
theorem IsTorsionFreeKleinianPGL.of_le (hΓ : Γ.IsTorsionFreeKleinianPGL) (h : Δ ≤ Γ) :
    Δ.IsTorsionFreeKleinianPGL := by
  have := hΓ.discreteTopology
  have := hΓ.isMulTorsionFree
  exact isTorsionFreeKleinianPGL_iff_discreteTopology_and_isMulTorsionFree.2
    ⟨.of_subset (s := (Γ : Set PGL(2, ℂ))) ‹_› h,
      (inclusion_injective h).isMulTorsionFree (inclusion h)⟩

end Subgroup

namespace IsQuotientCoveringMap

/-! ### Quotient coverings of `ℍ³` by subgroups of `PGL(2, ℂ)` -/

/-- **A quotient covering of `ℍ³` by a subgroup of `PGL(2, ℂ)` has discrete deck group.** -/
theorem discreteTopology_upperHalfSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    {q : UpperHalfSpace ℂ → X} {Γ : Subgroup PGL(2, ℂ)}
    (hq : IsQuotientCoveringMap q Γ) : DiscreteTopology Γ :=
  (Subgroup.properlyDiscontinuousSMul_iff_discreteTopology_upperHalfSpace Γ).mp
    hq.properlyDiscontinuousSMul

/-- A quotient covering of `ℍ³` by a subgroup of `PGL(2, ℂ)` over a Hausdorff base has closed
deck group. -/
theorem isClosed_upperHalfSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    {q : UpperHalfSpace ℂ → X} {Γ : Subgroup PGL(2, ℂ)}
    (hq : IsQuotientCoveringMap q Γ) : IsClosed (Γ : Set PGL(2, ℂ)) := by
  have : DiscreteTopology Γ := hq.discreteTopology_upperHalfSpace
  exact inferInstance

/-- The deck group of a quotient covering of `ℍ³` acts properly on `ℍ³`. -/
theorem properSMul_upperHalfSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    {q : UpperHalfSpace ℂ → X} {Γ : Subgroup PGL(2, ℂ)}
    (hq : IsQuotientCoveringMap q Γ) : ProperSMul Γ (UpperHalfSpace ℂ) := by
  have : DiscreteTopology Γ := hq.discreteTopology_upperHalfSpace
  exact inferInstance

/-- The stabilisers of a quotient covering action of a subgroup of `PGL(2, ℂ)` on `ℍ³` are
finite. -/
theorem finite_stabilizer_upperHalfSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    {q : UpperHalfSpace ℂ → X} {Γ : Subgroup PGL(2, ℂ)} (hq : IsQuotientCoveringMap q Γ)
    (z : UpperHalfSpace ℂ) : Finite (MulAction.stabilizer Γ z) := by
  have : ProperlyDiscontinuousSMul Γ (UpperHalfSpace ℂ) := hq.properlyDiscontinuousSMul
  exact TauCeti.finite_stabilizer_of_properlyDiscontinuousSMul z

/-- A quotient covering action of a subgroup of `PGL(2, ℂ)` on `ℍ³` is free. -/
theorem stabilizer_eq_bot_upperHalfSpace {X : Type*} [TopologicalSpace X]
    {q : UpperHalfSpace ℂ → X} {Γ : Subgroup PGL(2, ℂ)} (hq : IsQuotientCoveringMap q Γ)
    (z : UpperHalfSpace ℂ) : MulAction.stabilizer Γ z = ⊥ :=
  hq.isCancelSMul.stabilizer_eq_bot z

/-- The deck group of a quotient covering of `ℍ³` is countable. -/
theorem countable_upperHalfSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    {q : UpperHalfSpace ℂ → X} {Γ : Subgroup PGL(2, ℂ)} (hq : IsQuotientCoveringMap q Γ) :
    Countable Γ := by
  have : DiscreteTopology Γ := hq.discreteTopology_upperHalfSpace
  exact Subgroup.countable_upperHalfSpace Γ

/-- **A quotient covering of `ℍ³` by `Γ ≤ PGL(2, ℂ)` identifies the base with the orbit space
`Γ ⧸ ℍ³`.** The homeomorphism sends the orbit of `x` to `q x`. -/
noncomputable def orbitRelQuotientHomeomorphUpperHalfSpace {X : Type*} [TopologicalSpace X]
    {q : UpperHalfSpace ℂ → X} {Γ : Subgroup PGL(2, ℂ)} (hq : IsQuotientCoveringMap q Γ) :
    MulAction.orbitRel.Quotient Γ (UpperHalfSpace ℂ) ≃ₜ X :=
  hq.toIsQuotientMap.orbitRelQuotientHomeomorph fun _ _ => hq.apply_eq_iff_mem_orbit

/-- `orbitRelQuotientHomeomorphUpperHalfSpace` sends the orbit of `x` to `q x`. -/
@[simp]
theorem orbitRelQuotientHomeomorphUpperHalfSpace_mk {X : Type*} [TopologicalSpace X]
    {q : UpperHalfSpace ℂ → X} {Γ : Subgroup PGL(2, ℂ)} (hq : IsQuotientCoveringMap q Γ)
    (x : UpperHalfSpace ℂ) :
    hq.orbitRelQuotientHomeomorphUpperHalfSpace (Quotient.mk _ x) = q x :=
  hq.toIsQuotientMap.orbitRelQuotientHomeomorph_mk (fun _ _ => hq.apply_eq_iff_mem_orbit) x

/-- **The deck group of a quotient covering of `ℍ³` over a compact base is finitely generated.** -/
theorem fg_of_compactSpace_upperHalfSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {q : UpperHalfSpace ℂ → X} {Γ : Subgroup PGL(2, ℂ)}
    (hq : IsQuotientCoveringMap q Γ) : Group.FG Γ := by
  have : DiscreteTopology Γ := hq.discreteTopology_upperHalfSpace
  have : CompactSpace (MulAction.orbitRel.Quotient Γ (UpperHalfSpace ℂ)) :=
    hq.orbitRelQuotientHomeomorphUpperHalfSpace.symm.compactSpace
  exact Subgroup.fg_of_compactSpace_quotient_upperHalfSpace Γ

end IsQuotientCoveringMap

/-- **Discrete torsion-free subgroups of `PGL(2, ℂ)` give quotient covering maps of `ℍ³`.** -/
theorem isQuotientCoveringMap_quotientMk_upperHalfSpace (Γ : Subgroup PGL(2, ℂ))
    [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) Γ := by
  have : IsCancelSMul Γ (UpperHalfSpace ℂ) :=
    ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- **Discrete torsion-free subgroups of `PGL(2, ℂ)` give covering maps of `ℍ³`.** -/
theorem isCoveringMap_quotientMk_upperHalfSpace (Γ : Subgroup PGL(2, ℂ))
    [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) :=
  (isQuotientCoveringMap_quotientMk_upperHalfSpace Γ).isCoveringMap

/-- The orbit projection of a subgroup of `PGL(2, ℂ)` is an open quotient map. -/
theorem isOpenQuotientMap_quotientMk_upperHalfSpace (Γ : Subgroup PGL(2, ℂ)) :
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace ℂ))) :=
  MulAction.isOpenQuotientMap_quotientMk
