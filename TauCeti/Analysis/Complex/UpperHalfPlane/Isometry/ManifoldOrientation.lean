/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry
public import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry.Orientation
public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction.Discrete
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Distance
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Isometry
public import TauCeti.Geometry.Manifold.Complex.Orientation.Determinant
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.SignDet
public import TauCeti.Topology.Covering.Quotient
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Homeomorph.Quotient

/-!
# The Riemannian isometry group of the upper half-plane and its orientation

Mathlib's hyperbolic distance on the upper half-plane `ℍ` is the Riemannian distance of the
Poincaré metric (`UpperHalfPlane.riemannianEDist_eq_edist`), and every distance-preserving map
`ℍ → ℍ` is the action of an element of `PGL(2, ℝ)` (`Isometry.exists_pgl_smul_eq`). Hence
`TauCeti.UpperHalfPlane.pglToIsom` is surjective, and `PGL(2, ℝ)` is the group
`TauCeti.Isom 𝓘(ℝ, ℂ) ℍ` of Riemannian isometries of `ℍ`
(`TauCeti.UpperHalfPlane.pglEquivIsom`).

Among these isometries, the ones preserving the canonical orientation
`TauCeti.complexManifoldOrientation ℂ ℍ` of the complex curve `ℍ` are exactly the elements of the
image of `PSL(2, ℝ)`
(`TauCeti.UpperHalfPlane.isom_isOrientationPreservingAt_iff_mem_pslToIsomRange`).
The input is `TauCeti.isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos`, which
reads orientation preservation from the real determinant of the manifold derivative, and the
computation of that determinant for the action of `PGL(2, ℝ)` through the inclusion chart, where it
is the determinant of Mathlib's `UpperHalfPlane.smulFDeriv`
(`TauCeti.UpperHalfPlane.det_mfderiv_eq_det_fderiv_comp_ofComplex` and
`TauCeti.UpperHalfPlane.det_fderiv_pgl_smul_pos_iff`). Consequently a Riemannian isometry of `ℍ` is
holomorphic exactly when it preserves orientation, every Riemannian isometry is holomorphic or
becomes holomorphic after composition with the reflection `z ↦ -conj z`, and the holomorphic ones
form the index-two subgroup `TauCeti.UpperHalfPlane.pslToIsom.range`.

Finally, a subgroup of `PGL(2, ℝ)` acting holomorphically is the image of a subgroup of
`PSL(2, ℝ)`: discreteness and torsion-freeness descend along `toPGL`, the orbit relation is
unchanged, the orbit quotients are homeomorphic, and a quotient covering map for one group is a
quotient covering map for the other
(`TauCeti.UpperHalfPlane.IsQuotientCoveringMap.map_toPGL`,
`TauCeti.UpperHalfPlane.IsQuotientCoveringMap.comap_toPGL_of_mdifferentiable`).

## Main results

* `TauCeti.UpperHalfPlane.pglToIsom_surjective`, `TauCeti.UpperHalfPlane.pglEquivIsom`:
  `PGL(2, ℝ) ≃* Isom 𝓘(ℝ, ℂ) ℍ`.
* `TauCeti.UpperHalfPlane.det_mfderiv_eq_det_fderiv_comp_ofComplex`: the real determinant of the
  manifold derivative of a real differentiable map `ℍ → ℍ`, read in the inclusion chart.
* `TauCeti.UpperHalfPlane.isometry_isOrientationPreservingAt_iff_exists_psl_smul_eq` and
  `TauCeti.UpperHalfPlane.isometry_isOrientationReversingAt_iff_not_exists_psl_smul_eq`.
* `TauCeti.UpperHalfPlane.isom_isOrientationPreservingAt_iff_mem_pslToIsomRange`,
  `TauCeti.UpperHalfPlane.isom_isOrientationReversingAt_iff_not_mem_pslToIsomRange`,
  `TauCeti.UpperHalfPlane.isom_isOrientationPreservingAt_iff`: the orientation type of a Riemannian
  isometry is independent of the point.
* `TauCeti.UpperHalfPlane.isom_mem_pslToIsomRange_iff_mdifferentiableAt`,
  `TauCeti.UpperHalfPlane.isom_mem_pslToIsomRange_iff_mdifferentiable`,
  `TauCeti.UpperHalfPlane.isom_mdifferentiable_or_reflectionIsom_mul_mdifferentiable`,
  `TauCeti.UpperHalfPlane.isom_eq_pslToIsom_or_eq_reflectionIsom_mul_pslToIsom`.
* `TauCeti.UpperHalfPlane.index_pslToIsom_range_eq_two`.
* `TauCeti.UpperHalfPlane.Subgroup.le_range_toPGL_of_mdifferentiable`,
  `TauCeti.UpperHalfPlane.Subgroup.discreteTopology_comap_toPGL`,
  `TauCeti.UpperHalfPlane.Subgroup.isMulTorsionFree_comap_toPGL`,
  `TauCeti.UpperHalfPlane.exists_discrete_torsionFree_psl_subgroup_map_toPGL_eq`,
  `TauCeti.UpperHalfPlane.Subgroup.orbitRel_map_toPGL`,
  `TauCeti.UpperHalfPlane.Subgroup.quotientMapToPGLHomeomorph`.
* `TauCeti.UpperHalfPlane.IsQuotientCoveringMap.map_toPGL`,
  `TauCeti.UpperHalfPlane.IsQuotientCoveringMap.comap_toPGL_of_mdifferentiable`.

## References

* Svetlana Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, Chapter 1.
* Alan Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91, Springer,
  1983, §7.
-/

public section

noncomputable section

open UpperHalfPlane Matrix Manifold
open _root_.UpperHalfPlane (I)
open scoped ContDiff MatrixGroups

namespace TauCeti.UpperHalfPlane

/-! ### The Riemannian isometry group of `ℍ` is `PGL(2, ℝ)` -/

/-- Every smooth Riemannian isometry of the upper half-plane is the action of an element of
`PGL(2, ℝ)`. -/
theorem Isom.exists_pgl_smul_eq (f : Isom 𝓘(ℝ, ℂ) ℍ) : ∃ c : PGL(2, ℝ), ∀ z, c • z = f z :=
  (IsometryClass.isometry f).exists_pgl_smul_eq

/-- `pglToIsom` is surjective: every smooth Riemannian isometry of the upper half-plane is the
isometry induced by an element of `PGL(2, ℝ)`. -/
theorem pglToIsom_surjective : Function.Surjective pglToIsom := fun f =>
  (Isom.exists_pgl_smul_eq f).imp fun c hc =>
    RiemannianIsometry.ext fun z => (pglToIsom_apply c z).trans (hc z)

/-- `pglToIsom` is bijective. -/
theorem pglToIsom_bijective : Function.Bijective pglToIsom :=
  ⟨pglToIsom_injective, pglToIsom_surjective⟩

/-- The group isomorphism from `PGL(2, ℝ)` onto the group `Isom 𝓘(ℝ, ℂ) ℍ` of Riemannian isometries
of the upper half-plane. -/
def pglEquivIsom : PGL(2, ℝ) ≃* Isom 𝓘(ℝ, ℂ) ℍ :=
  MulEquiv.ofBijective pglToIsom pglToIsom_bijective

/-- `pglEquivIsom` is `pglToIsom` as a function. -/
@[simp]
theorem coe_pglEquivIsom : ⇑pglEquivIsom = pglToIsom :=
  funext fun c => MulEquiv.ofBijective_apply pglToIsom _ c

/-- `pglEquivIsom` is `pglToIsom` as a group homomorphism. -/
theorem pglEquivIsom_toMonoidHom : pglEquivIsom.toMonoidHom = pglToIsom :=
  MonoidHom.ext fun c => MulEquiv.ofBijective_apply pglToIsom _ c

/-- `pglEquivIsom c` acts on `ℍ` by `c • z`. -/
theorem pglEquivIsom_apply (c : PGL(2, ℝ)) (z : ℍ) : pglEquivIsom c z = c • z := pglToIsom_apply c z

/-- The element of `PGL(2, ℝ)` attached to a Riemannian isometry acts on `ℍ` as that isometry. -/
@[simp]
theorem pglEquivIsom_symm_smul (f : Isom 𝓘(ℝ, ℂ) ℍ) (z : ℍ) :
    pglEquivIsom.symm f • z = f z := by
  rw [← pglToIsom_apply, ← coe_pglEquivIsom, MulEquiv.apply_symm_apply]

/-- Every Riemannian isometry of the upper half-plane is `pglToIsom c` for exactly one `c`. -/
theorem existsUnique_pglToIsom_eq (f : Isom 𝓘(ℝ, ℂ) ℍ) : ∃! c : PGL(2, ℝ), pglToIsom c = f :=
  (Function.bijective_iff_existsUnique pglToIsom).1 pglToIsom_bijective f

/-- The range of `pslToIsom` is the image under `pglToIsom` of the image of `PSL(2, ℝ)`. -/
theorem pslToIsom_range_eq_map : (pslToIsom (R := ℝ)).range =
    (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range.map pglToIsom := by
  ext f
  rw [Subgroup.mem_map]
  constructor
  · intro hf
    obtain ⟨q, hq⟩ := MonoidHom.mem_range.1 hf
    exact ⟨Matrix.ProjectiveSpecialLinearGroup.toPGL q, ⟨q, rfl⟩, (pglToIsom_toPGL q).trans hq⟩
  · rintro ⟨c, hc, hcf⟩
    obtain ⟨q, rfl⟩ := hc
    exact MonoidHom.mem_range.2 ⟨q, (pglToIsom_toPGL q).symm.trans hcf⟩

/-- An element of `PGL(2, ℝ)` induces a Riemannian isometry in the range of `pslToIsom` exactly
when it lies in the image of `PSL(2, ℝ)`. -/
theorem pglToIsom_mem_pslToIsomRange_iff (c : PGL(2, ℝ)) :
    pglToIsom c ∈ (pslToIsom (R := ℝ)).range ↔
      c ∈ Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range := by
  rw [pslToIsom_range_eq_map]
  exact Subgroup.mem_map_iff_mem pglToIsom_injective

/-- The index of the group of holomorphic Riemannian isometries in the Riemannian isometry group of
the upper half-plane is two. -/
theorem index_pslToIsom_range_eq_two : (pslToIsom (R := ℝ)).range.index = 2 := by
  rw [pslToIsom_range_eq_map]
  exact (Subgroup.index_map_of_bijective pglToIsom_bijective _).trans
    Matrix.ProjectiveSpecialLinearGroup.index_range_toPGL_eq_two

/-! ### The real determinant of the manifold derivative in the inclusion chart -/

/-- The real determinant of the manifold derivative of a map `f : ℍ → ℍ` real differentiable at
`z`, read in the inclusion chart, is the determinant of the Fréchet derivative on `ℂ` of `f`
composed with `ofComplex` and the coercion to `ℍ`'s ambient `ℂ`. -/
theorem det_mfderiv_eq_det_fderiv_comp_ofComplex {f : ℍ → ℍ} {z : ℍ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) :
    ContinuousLinearMap.det (M := ℂ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) =
      (fderiv ℝ (fun w : ℂ ↦ ((f (ofComplex w) : ℍ) : ℂ)) (z : ℂ)).det := by
  have key : ∀ v : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v =
        fderiv ℝ (fun w : ℂ ↦ ((f (ofComplex w) : ℍ) : ℂ)) (z : ℂ) v := by
    intro v
    have h := UpperHalfPlane.tangentSpaceCastModel_mfderiv_apply z hf v
    have hcast : ∀ (x : ℍ) (u : TangentSpace 𝓘(ℝ, ℂ) x),
        tangentSpaceCastModel 𝓘(ℝ, ℂ) x u = u := fun _ _ => rfl
    rw [hcast] at h
    have hext : extChartAt 𝓘(ℝ, ℂ) (f z) ∘ f ∘ ofComplex =
        (fun w : ℂ ↦ ((f (ofComplex w) : ℍ) : ℂ)) := by
      funext w
      simp
    rw [hext] at h
    exact h
  exact congrArg ContinuousLinearMap.det (ContinuousLinearMap.ext key)

/-- A map preserving the hyperbolic distance and real differentiable at `z` preserves the canonical
complex orientation at `z` exactly when it is the action of an element of `PSL(2, ℝ)`. -/
theorem isometry_isOrientationPreservingAt_iff_exists_psl_smul_eq {f : ℍ → ℍ} (hf : Isometry f)
    {z : ℍ} (hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) :
    (complexManifoldOrientation ℂ ℍ).IsOrientationPreservingAt
        (complexManifoldOrientation ℂ ℍ) f z ↔
      ∃ q : PSL(2, ℝ), ∀ w, q • w = f w := by
  obtain ⟨c, hc⟩ := hf.exists_pgl_smul_eq
  obtain rfl : (c • · : ℍ → ℍ) = f := funext hc
  rw [TauCeti.isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos,
    det_mfderiv_eq_det_fderiv_comp_ofComplex hfd, det_fderiv_pgl_smul_pos_iff,
    exists_psl_smul_eq_iff_mem_range]

/-- A map preserving the hyperbolic distance and real differentiable at `z` reverses the canonical
complex orientation at `z` exactly when it is not the action of an element of `PSL(2, ℝ)`. -/
theorem isometry_isOrientationReversingAt_iff_not_exists_psl_smul_eq {f : ℍ → ℍ}
    (hf : Isometry f) {z : ℍ} (hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) :
    (complexManifoldOrientation ℂ ℍ).IsOrientationReversingAt
        (complexManifoldOrientation ℂ ℍ) f z ↔
      ¬ ∃ q : PSL(2, ℝ), ∀ w, q • w = f w := by
  obtain ⟨c, hc⟩ := hf.exists_pgl_smul_eq
  obtain rfl : (c • · : ℍ → ℍ) = f := funext hc
  rw [TauCeti.isOrientationReversingAt_complexManifoldOrientation_iff_det_neg,
    det_mfderiv_eq_det_fderiv_comp_ofComplex hfd, det_fderiv_pgl_smul_neg_iff,
    exists_psl_smul_eq_iff_mem_range]

/-! ### The orientation-preserving Riemannian isometries are `PSL(2, ℝ)` -/

/-- Membership in the range of `pslToIsom`, in terms of the action on `ℍ`. -/
theorem isom_mem_pslToIsomRange_iff_exists_psl_smul_eq (f : Isom 𝓘(ℝ, ℂ) ℍ) :
    f ∈ (pslToIsom (R := ℝ)).range ↔ ∃ q : PSL(2, ℝ), ∀ w, q • w = f w := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, fun w => by rw [← pslToIsom_apply q w, hq]⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, RiemannianIsometry.ext fun w => (pslToIsom_apply q w).trans (hq w)⟩

/-- A smooth Riemannian isometry of the upper half-plane preserves the canonical complex
orientation at `z` exactly when it is induced by an element of `PSL(2, ℝ)`. -/
theorem isom_isOrientationPreservingAt_iff_mem_pslToIsomRange (f : Isom 𝓘(ℝ, ℂ) ℍ) (z : ℍ) :
    (complexManifoldOrientation ℂ ℍ).IsOrientationPreservingAt
        (complexManifoldOrientation ℂ ℍ) f z ↔
      f ∈ (pslToIsom (R := ℝ)).range := by
  rw [isometry_isOrientationPreservingAt_iff_exists_psl_smul_eq (IsometryClass.isometry f)
      (z := z) (f.mdifferentiableAt z), isom_mem_pslToIsomRange_iff_exists_psl_smul_eq]

/-- A smooth Riemannian isometry of the upper half-plane reverses the canonical complex
orientation at `z` exactly when it is not induced by an element of `PSL(2, ℝ)`. -/
theorem isom_isOrientationReversingAt_iff_not_mem_pslToIsomRange (f : Isom 𝓘(ℝ, ℂ) ℍ)
    (z : ℍ) :
    (complexManifoldOrientation ℂ ℍ).IsOrientationReversingAt
        (complexManifoldOrientation ℂ ℍ) f z ↔
      f ∉ (pslToIsom (R := ℝ)).range := by
  rw [isometry_isOrientationReversingAt_iff_not_exists_psl_smul_eq (IsometryClass.isometry f)
    (z := z) (f.mdifferentiableAt z), isom_mem_pslToIsomRange_iff_exists_psl_smul_eq]

/-- Whether a Riemannian isometry of the upper half-plane preserves the canonical orientation does
not depend on the point. -/
theorem isom_isOrientationPreservingAt_iff (f : Isom 𝓘(ℝ, ℂ) ℍ) {z z' : ℍ} :
    (complexManifoldOrientation ℂ ℍ).IsOrientationPreservingAt
        (complexManifoldOrientation ℂ ℍ) f z ↔
      (complexManifoldOrientation ℂ ℍ).IsOrientationPreservingAt
        (complexManifoldOrientation ℂ ℍ) f z' := by
  rw [isom_isOrientationPreservingAt_iff_mem_pslToIsomRange,
    isom_isOrientationPreservingAt_iff_mem_pslToIsomRange]

/-- Whether a Riemannian isometry of the upper half-plane reverses the canonical orientation does
not depend on the point. -/
theorem isom_isOrientationReversingAt_iff (f : Isom 𝓘(ℝ, ℂ) ℍ) {z z' : ℍ} :
    (complexManifoldOrientation ℂ ℍ).IsOrientationReversingAt
        (complexManifoldOrientation ℂ ℍ) f z ↔
      (complexManifoldOrientation ℂ ℍ).IsOrientationReversingAt
        (complexManifoldOrientation ℂ ℍ) f z' := by
  rw [isom_isOrientationReversingAt_iff_not_mem_pslToIsomRange,
    isom_isOrientationReversingAt_iff_not_mem_pslToIsomRange]

/-- Every Riemannian isometry of the upper half-plane preserves or reverses the canonical
orientation at each point. -/
theorem isom_isOrientationPreservingAt_or_isOrientationReversingAt (f : Isom 𝓘(ℝ, ℂ) ℍ)
    (z : ℍ) :
    (complexManifoldOrientation ℂ ℍ).IsOrientationPreservingAt
        (complexManifoldOrientation ℂ ℍ) f z ∨
      (complexManifoldOrientation ℂ ℍ).IsOrientationReversingAt
        (complexManifoldOrientation ℂ ℍ) f z := by
  rcases em (f ∈ (pslToIsom (R := ℝ)).range) with h | h
  · exact Or.inl ((isom_isOrientationPreservingAt_iff_mem_pslToIsomRange f z).2 h)
  · exact Or.inr ((isom_isOrientationReversingAt_iff_not_mem_pslToIsomRange f z).2 h)

/-- The Riemannian isometries induced by `PSL(2, ℝ)` preserve the canonical orientation. -/
theorem pslToIsom_isOrientationPreservingAt (q : PSL(2, ℝ)) (z : ℍ) :
    (complexManifoldOrientation ℂ ℍ).IsOrientationPreservingAt
        (complexManifoldOrientation ℂ ℍ) (pslToIsom q) z :=
  (isom_isOrientationPreservingAt_iff_mem_pslToIsomRange _ z).2 ⟨q, rfl⟩

/-- The Riemannian isometry induced by `c : PGL(2, ℝ)` preserves the canonical orientation at `z`
exactly when `c` lies in the image of `PSL(2, ℝ)`. -/
theorem pglToIsom_isOrientationPreservingAt_iff (c : PGL(2, ℝ)) (z : ℍ) :
    (complexManifoldOrientation ℂ ℍ).IsOrientationPreservingAt
        (complexManifoldOrientation ℂ ℍ) (pglToIsom c) z ↔
      c ∈ Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range := by
  rw [isom_isOrientationPreservingAt_iff_mem_pslToIsomRange, pglToIsom_mem_pslToIsomRange_iff]

/-- A Riemannian isometry preserving the canonical orientation at a point is the action of an
element of `PSL(2, ℝ)`. -/
theorem Isom.exists_psl_eq_of_isOrientationPreservingAt (f : Isom 𝓘(ℝ, ℂ) ℍ) (z : ℍ)
    (h : (complexManifoldOrientation ℂ ℍ).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ ℍ) f z) : ∃ q : PSL(2, ℝ), f = pslToIsom q := by
  obtain ⟨q, hq⟩ := (isom_isOrientationPreservingAt_iff_mem_pslToIsomRange f z).1 h
  exact ⟨q, hq.symm⟩

/-- A Riemannian isometry reversing the canonical orientation at a point is not the action of an
element of `PSL(2, ℝ)`. -/
theorem Isom.not_mem_pslToIsomRange_of_isOrientationReversingAt (f : Isom 𝓘(ℝ, ℂ) ℍ) (z : ℍ)
    (h : (complexManifoldOrientation ℂ ℍ).IsOrientationReversingAt
      (complexManifoldOrientation ℂ ℍ) f z) : f ∉ (pslToIsom (R := ℝ)).range :=
  (isom_isOrientationReversingAt_iff_not_mem_pslToIsomRange f z).1 h

/-- A subgroup of the Riemannian isometry group of `ℍ` whose elements all preserve the canonical
orientation at some point lies in the range of `pslToIsom`. -/
theorem Subgroup.le_pslToIsomRange_of_isOrientationPreservingAt {H : Subgroup (Isom 𝓘(ℝ, ℂ) ℍ)}
    (hH : ∀ f ∈ H, ∃ z : ℍ, (complexManifoldOrientation ℂ ℍ).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ ℍ) f z) : H ≤ (pslToIsom (R := ℝ)).range := by
  rintro f hf
  obtain ⟨z, hz⟩ := hH f hf
  exact (isom_isOrientationPreservingAt_iff_mem_pslToIsomRange f z).1 hz

/-! ### Holomorphy -/

/-- A smooth Riemannian isometry of the upper half-plane is induced by an element of `PSL(2, ℝ)`
exactly when it is holomorphic at `z`. -/
theorem isom_mem_pslToIsomRange_iff_mdifferentiableAt (f : Isom 𝓘(ℝ, ℂ) ℍ) (z : ℍ) :
    f ∈ (pslToIsom (R := ℝ)).range ↔ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := by
  rw [isom_mem_pslToIsomRange_iff_exists_psl_smul_eq]
  exact Isometry.exists_psl_smul_eq_iff_mdifferentiableAt (IsometryClass.isometry f) z

/-- A smooth Riemannian isometry of the upper half-plane is induced by an element of `PSL(2, ℝ)`
exactly when it is holomorphic. -/
theorem isom_mem_pslToIsomRange_iff_mdifferentiable (f : Isom 𝓘(ℝ, ℂ) ℍ) :
    f ∈ (pslToIsom (R := ℝ)).range ↔ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  rw [isom_mem_pslToIsomRange_iff_exists_psl_smul_eq]
  exact Isometry.exists_psl_smul_eq_iff_mdifferentiable (IsometryClass.isometry f)

/-- For a Riemannian isometry of the upper half-plane, being holomorphic at a point and preserving
the canonical orientation there are equivalent. -/
theorem isom_mdifferentiableAt_iff_isOrientationPreservingAt (f : Isom 𝓘(ℝ, ℂ) ℍ) (z : ℍ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z ↔
      (complexManifoldOrientation ℂ ℍ).IsOrientationPreservingAt
        (complexManifoldOrientation ℂ ℍ) f z := by
  rw [← isom_mem_pslToIsomRange_iff_mdifferentiableAt,
    isom_isOrientationPreservingAt_iff_mem_pslToIsomRange]

/-- For a Riemannian isometry of the upper half-plane, being holomorphic and preserving the
canonical orientation everywhere are equivalent. -/
theorem isom_mdifferentiable_iff_forall_isOrientationPreservingAt (f : Isom 𝓘(ℝ, ℂ) ℍ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ↔ ∀ z : ℍ,
      (complexManifoldOrientation ℂ ℍ).IsOrientationPreservingAt
        (complexManifoldOrientation ℂ ℍ) f z := by
  constructor
  · intro h z
    exact (isom_isOrientationPreservingAt_iff_mem_pslToIsomRange f z).2
      ((isom_mem_pslToIsomRange_iff_mdifferentiable f).2 h)
  · intro h
    exact (isom_mem_pslToIsomRange_iff_mdifferentiable f).1
      ((isom_isOrientationPreservingAt_iff_mem_pslToIsomRange f I).1 (h I))

/-- A Riemannian isometry of the upper half-plane that is holomorphic at one point is the action of
an element of `PSL(2, ℝ)`. -/
theorem Isom.exists_psl_eq_of_mdifferentiableAt (f : Isom 𝓘(ℝ, ℂ) ℍ) (z : ℍ)
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) : ∃ q : PSL(2, ℝ), f = pslToIsom q := by
  obtain ⟨q, hq⟩ := (isom_mem_pslToIsomRange_iff_mdifferentiableAt f z).2 h
  exact ⟨q, hq.symm⟩

/-- A subgroup of the Riemannian isometry group of `ℍ` whose elements are all holomorphic lies in
the range of `pslToIsom`. -/
theorem Subgroup.le_pslToIsomRange_of_mdifferentiable {H : Subgroup (Isom 𝓘(ℝ, ℂ) ℍ)}
    (hH : ∀ f ∈ H, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f : ℍ → ℍ)) : H ≤ (pslToIsom (R := ℝ)).range := by
  rintro f hf
  exact (isom_mem_pslToIsomRange_iff_mdifferentiable f).2 (hH f hf)

/-! ### Holomorphic or antiholomorphic -/

/-- The reflection `z ↦ -conj z` in the imaginary axis, as a Riemannian isometry of the upper
half-plane: the isometry induced by `UpperHalfPlane.J`. -/
def reflectionIsom : Isom 𝓘(ℝ, ℂ) ℍ := pglToIsom (Matrix.ProjGenLinGroup.mk UpperHalfPlane.J)

/-- `reflectionIsom` acts on `ℍ` by `z ↦ -conj z`, that is, by `J • z`. -/
@[simp]
theorem reflectionIsom_apply (z : ℍ) : reflectionIsom z = UpperHalfPlane.J • z := by
  rw [reflectionIsom, pglToIsom_apply, UpperHalfPlane.pglMk_smul]

/-- `UpperHalfPlane.J` is an involution. -/
theorem J_mul_J : UpperHalfPlane.J * UpperHalfPlane.J = 1 := by rw [← pow_two, UpperHalfPlane.J_sq]

/-- The class of `UpperHalfPlane.J` in `PGL(2, ℝ)` is an involution. -/
theorem mk_J_mul_mk_J : Matrix.ProjGenLinGroup.mk UpperHalfPlane.J *
    Matrix.ProjGenLinGroup.mk UpperHalfPlane.J = 1 := by
  rw [← map_mul, J_mul_J, Matrix.ProjGenLinGroup.mk_one]

/-- `reflectionIsom` is its own inverse. -/
@[simp]
theorem reflectionIsom_mul_self : reflectionIsom * reflectionIsom = 1 := by
  rw [reflectionIsom, ← map_mul, mk_J_mul_mk_J, map_one]

/-- The sign of the determinant of the class of `UpperHalfPlane.J` is `-1`. -/
theorem signDet_mk_J : (Matrix.ProjGenLinGroup.signDet
    (Matrix.ProjGenLinGroup.mk UpperHalfPlane.J) : SignType) = -1 := by
  rw [Matrix.ProjGenLinGroup.val_signDet_mk, UpperHalfPlane.det_J]
  simp

/-- The class of `UpperHalfPlane.J` is not in the image of `PSL(2, ℝ)`. -/
theorem mk_J_not_mem_range_toPGL : Matrix.ProjGenLinGroup.mk UpperHalfPlane.J ∉
    Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range := by
  intro h
  have hmem : Matrix.ProjGenLinGroup.mk UpperHalfPlane.J ∈
      (Matrix.ProjGenLinGroup.signDet (n := Fin 2) (R := ℝ)).ker := by
    rw [Matrix.ProjGenLinGroup.ker_signDet (n := Fin 2) (R := ℝ)]
    exact h
  have h1 := (MonoidHom.mem_ker).1 hmem
  have h2 := congrArg (fun u : SignTypeˣ => (u : SignType)) h1
  rw [signDet_mk_J] at h2
  norm_num at h2

/-- `reflectionIsom` is not in the range of `pslToIsom`. -/
theorem reflectionIsom_not_mem_pslToIsomRange : reflectionIsom ∉ (pslToIsom (R := ℝ)).range := by
  intro h
  have h' : pglToIsom (Matrix.ProjGenLinGroup.mk UpperHalfPlane.J) ∈ (pslToIsom (R := ℝ)).range := h
  exact mk_J_not_mem_range_toPGL ((pglToIsom_mem_pslToIsomRange_iff _).1 h')

/-- `reflectionIsom` reverses the canonical orientation at every point. -/
theorem reflectionIsom_isOrientationReversingAt (z : ℍ) :
    (complexManifoldOrientation ℂ ℍ).IsOrientationReversingAt
        (complexManifoldOrientation ℂ ℍ) reflectionIsom z :=
  (isom_isOrientationReversingAt_iff_not_mem_pslToIsomRange _ z).2
    reflectionIsom_not_mem_pslToIsomRange

/-- An element of `PGL(2, ℝ)` outside the image of `PSL(2, ℝ)` has sign of determinant `-1`. -/
theorem signDet_eq_neg_one_of_not_mem_range_toPGL {c : PGL(2, ℝ)}
    (hc : c ∉ Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range) :
    (Matrix.ProjGenLinGroup.signDet c : SignType) = -1 := by
  have hne : (Matrix.ProjGenLinGroup.signDet c : SignType) ≠ 0 :=
    (Matrix.ProjGenLinGroup.signDet c).ne_zero
  have h1 : (Matrix.ProjGenLinGroup.signDet c : SignType) ≠ 1 := by
    intro h1
    apply hc
    rw [← Matrix.ProjGenLinGroup.ker_signDet (n := Fin 2) (R := ℝ), MonoidHom.mem_ker,
      ← Units.val_eq_one]
    exact h1
  rcases hs : (Matrix.ProjGenLinGroup.signDet c : SignType) with _ | _ | _
  · exact absurd hs hne
  · simp
  · exact absurd (by simpa using hs) h1

/-- An element of `PGL(2, ℝ)` outside the image of `PSL(2, ℝ)` becomes an element of the image of
`PSL(2, ℝ)` after multiplication by `UpperHalfPlane.J`. -/
theorem mem_range_toPGL_mk_J_mul_of_not_mem {c : PGL(2, ℝ)}
    (hc : c ∉ Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range) :
    Matrix.ProjGenLinGroup.mk UpperHalfPlane.J * c ∈
      Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range := by
  rw [← Matrix.ProjGenLinGroup.ker_signDet (n := Fin 2) (R := ℝ), MonoidHom.mem_ker,
    ← Units.val_eq_one]
  have h := congrArg (fun u : SignTypeˣ => (u : SignType))
    (MonoidHom.map_mul (Matrix.ProjGenLinGroup.signDet (n := Fin 2) (R := ℝ))
      (Matrix.ProjGenLinGroup.mk UpperHalfPlane.J) c)
  rw [Units.val_mul, signDet_mk_J, signDet_eq_neg_one_of_not_mem_range_toPGL hc, neg_mul_neg,
    mul_one] at h
  exact h

/-- Every Riemannian isometry of the upper half-plane is holomorphic, or becomes holomorphic after
composition with the reflection `reflectionIsom`. -/
theorem isom_mdifferentiable_or_reflectionIsom_mul_mdifferentiable (f : Isom 𝓘(ℝ, ℂ) ℍ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∨ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (reflectionIsom * f) := by
  rcases em (f ∈ (pslToIsom (R := ℝ)).range) with h | h
  · exact Or.inl ((isom_mem_pslToIsomRange_iff_mdifferentiable f).1 h)
  · refine Or.inr ?_
    obtain ⟨c, rfl⟩ := pglToIsom_surjective f
    have hc : c ∉ Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range :=
      fun hmem => h ((pglToIsom_mem_pslToIsomRange_iff c).2 hmem)
    rw [← isom_mem_pslToIsomRange_iff_mdifferentiable, reflectionIsom, ← map_mul,
      pglToIsom_mem_pslToIsomRange_iff]
    exact mem_range_toPGL_mk_J_mul_of_not_mem hc

/-- Every Riemannian isometry of the upper half-plane is the action of an element of `PSL(2, ℝ)`,
or the reflection `reflectionIsom` followed by such an action. -/
theorem isom_eq_pslToIsom_or_eq_reflectionIsom_mul_pslToIsom (f : Isom 𝓘(ℝ, ℂ) ℍ) :
    ∃ q : PSL(2, ℝ), f = pslToIsom q ∨ f = reflectionIsom * pslToIsom q := by
  rcases em (f ∈ (pslToIsom (R := ℝ)).range) with h | h
  · obtain ⟨q, rfl⟩ := h
    exact ⟨q, Or.inl rfl⟩
  · obtain ⟨c, rfl⟩ := pglToIsom_surjective f
    have hc : c ∉ Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range :=
      fun hmem => h ((pglToIsom_mem_pslToIsomRange_iff c).2 hmem)
    obtain ⟨q, hq⟩ := mem_range_toPGL_mk_J_mul_of_not_mem hc
    refine ⟨q, Or.inr ?_⟩
    have key : c = Matrix.ProjGenLinGroup.mk UpperHalfPlane.J *
        Matrix.ProjectiveSpecialLinearGroup.toPGL q := by
      rw [hq, ← mul_assoc, mk_J_mul_mk_J, one_mul]
    rw [key, reflectionIsom, ← pglToIsom_toPGL, ← map_mul]

end TauCeti.UpperHalfPlane

/-! ### Subgroups of `PGL(2, ℝ)` acting holomorphically -/

namespace TauCeti.UpperHalfPlane

/-- A subgroup of `PGL(2, ℝ)` acting holomorphically on `ℍ` is contained in the image of
`PSL(2, ℝ)`. -/
theorem Subgroup.le_range_toPGL_of_mdifferentiable {Δ : Subgroup PGL(2, ℝ)}
    (hΔ : ∀ c ∈ Δ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((c : PGL(2, ℝ)) • · : ℍ → ℍ)) :
    Δ ≤ Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range := by
  rintro c hc
  exact (mdifferentiable_pgl_smul_iff c).1 (hΔ c hc)

/-- The homomorphism from the inverse image in `PSL(2, ℝ)` of a subgroup of `PGL(2, ℝ)` into
that subgroup, induced by `toPGL`. -/
@[expose]
def Subgroup.toPGLSubgroupHom (Δ : Subgroup PGL(2, ℝ)) :
    (Δ.comap Matrix.ProjectiveSpecialLinearGroup.toPGL) →* Δ where
  toFun a := ⟨Matrix.ProjectiveSpecialLinearGroup.toPGL a.val, a.prop⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' := fun _a _b => Subtype.ext (map_mul _ _ _)

/-- `toPGLSubgroupHom` maps `a` to `toPGL a`. -/
@[simp]
theorem Subgroup.coe_toPGLSubgroupHom_apply (Δ : Subgroup PGL(2, ℝ))
    (a : Δ.comap Matrix.ProjectiveSpecialLinearGroup.toPGL) :
    ((Subgroup.toPGLSubgroupHom Δ a : Δ) : PGL(2, ℝ)) =
      Matrix.ProjectiveSpecialLinearGroup.toPGL a.val := rfl

/-- `toPGLSubgroupHom` is injective. -/
theorem Subgroup.toPGLSubgroupHom_injective (Δ : Subgroup PGL(2, ℝ)) :
    Function.Injective (Subgroup.toPGLSubgroupHom Δ) := fun _a _b hab =>
  Subtype.ext (Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (congrArg Subtype.val hab))

/-- `toPGLSubgroupHom` is surjective onto a subgroup contained in the image of `PSL(2, ℝ)`. -/
theorem Subgroup.toPGLSubgroupHom_surjective (Δ : Subgroup PGL(2, ℝ))
    (hΔ : Δ ≤ Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range) :
    Function.Surjective (Subgroup.toPGLSubgroupHom Δ) := by
  rintro ⟨c, hc⟩
  obtain ⟨q, hq⟩ := MonoidHom.mem_range.1 (hΔ hc)
  refine ⟨⟨q, (Subgroup.mem_comap).2 (hq ▸ hc)⟩, ?_⟩
  apply Subtype.ext
  rw [Subgroup.coe_toPGLSubgroupHom_apply]
  exact hq

/-- The inverse image in `PSL(2, ℝ)` of a discrete subgroup of `PGL(2, ℝ)` is discrete. -/
theorem Subgroup.discreteTopology_comap_toPGL (Δ : Subgroup PGL(2, ℝ)) [DiscreteTopology Δ] :
    DiscreteTopology (Δ.comap Matrix.ProjectiveSpecialLinearGroup.toPGL) :=
  DiscreteTopology.preimage_of_continuous_injective (Δ : Set PGL(2, ℝ))
    Matrix.ProjectiveSpecialLinearGroup.continuous_toPGL
    Matrix.ProjectiveSpecialLinearGroup.toPGL_injective

/-- The inverse image in `PSL(2, ℝ)` of a torsion-free subgroup of `PGL(2, ℝ)` is torsion-free. -/
theorem Subgroup.isMulTorsionFree_comap_toPGL (Δ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Δ] :
    IsMulTorsionFree (Δ.comap Matrix.ProjectiveSpecialLinearGroup.toPGL) :=
  (Subgroup.toPGLSubgroupHom_injective Δ).isMulTorsionFree (Subgroup.toPGLSubgroupHom Δ)

/-- The group isomorphism from the inverse image in `PSL(2, ℝ)` of a subgroup of `PGL(2, ℝ)`
contained in the image of `PSL(2, ℝ)` onto that subgroup. -/
def Subgroup.comapToPGLEquiv (Δ : Subgroup PGL(2, ℝ))
    (hΔ : Δ ≤ Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range) :
    (Δ.comap Matrix.ProjectiveSpecialLinearGroup.toPGL) ≃* Δ :=
  MulEquiv.ofBijective (Subgroup.toPGLSubgroupHom Δ)
    ⟨Subgroup.toPGLSubgroupHom_injective Δ, Subgroup.toPGLSubgroupHom_surjective Δ hΔ⟩

/-- `comapToPGLEquiv` maps `a` to `toPGL a`. -/
@[simp]
theorem Subgroup.coe_comapToPGLEquiv_apply (Δ : Subgroup PGL(2, ℝ))
    (hΔ : Δ ≤ Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range)
    (a : Δ.comap Matrix.ProjectiveSpecialLinearGroup.toPGL) :
    ((Subgroup.comapToPGLEquiv Δ hΔ a : Δ) : PGL(2, ℝ)) =
      Matrix.ProjectiveSpecialLinearGroup.toPGL a.val :=
  (congrArg (fun d : Δ => (d : PGL(2, ℝ))) (MulEquiv.ofBijective_apply _ _ a)).trans
    (Subgroup.coe_toPGLSubgroupHom_apply Δ a)

/-- A subgroup of `PGL(2, ℝ)` contained in the image of `PSL(2, ℝ)` is the image of its inverse
image in `PSL(2, ℝ)`. -/
theorem Subgroup.map_comap_toPGL_eq_self {Δ : Subgroup PGL(2, ℝ)}
    (hΔ : Δ ≤ Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ).range) :
    (Δ.comap Matrix.ProjectiveSpecialLinearGroup.toPGL).map
        Matrix.ProjectiveSpecialLinearGroup.toPGL = Δ := by
  rw [Subgroup.map_comap_eq]
  exact le_antisymm inf_le_right (le_inf hΔ le_rfl)

/-- A discrete torsion-free subgroup of `PGL(2, ℝ)` acting holomorphically is the image of a
discrete torsion-free subgroup of `PSL(2, ℝ)`. -/
theorem exists_discrete_torsionFree_psl_subgroup_map_toPGL_eq {Δ : Subgroup PGL(2, ℝ)}
    [DiscreteTopology Δ] [IsMulTorsionFree Δ]
    (hΔ : ∀ c ∈ Δ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((c : PGL(2, ℝ)) • · : ℍ → ℍ)) :
    ∃ Γ : Subgroup PSL(2, ℝ), DiscreteTopology Γ ∧ IsMulTorsionFree Γ ∧
      Δ = Γ.map Matrix.ProjectiveSpecialLinearGroup.toPGL :=
  ⟨Δ.comap Matrix.ProjectiveSpecialLinearGroup.toPGL,
    Subgroup.discreteTopology_comap_toPGL Δ, Subgroup.isMulTorsionFree_comap_toPGL Δ,
    (Subgroup.map_comap_toPGL_eq_self (Subgroup.le_range_toPGL_of_mdifferentiable hΔ)).symm⟩

/-- The orbits of the image in `PGL(2, ℝ)` of a subgroup of `PSL(2, ℝ)` are the orbits of the
subgroup itself. -/
theorem Subgroup.mem_orbit_map_toPGL_iff (Γ : Subgroup PSL(2, ℝ)) {z w : ℍ} :
    z ∈ MulAction.orbit (Γ.map Matrix.ProjectiveSpecialLinearGroup.toPGL) w ↔
      z ∈ MulAction.orbit Γ w := by
  rw [MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨c, hz⟩
    obtain ⟨q, hq, hcq⟩ := Subgroup.mem_map.1 c.property
    rw [Subgroup.smul_def] at hz
    have hz' : Matrix.ProjectiveSpecialLinearGroup.toPGL q • w = z := by
      rw [hcq]
      exact hz
    refine ⟨⟨q, hq⟩, ?_⟩
    rw [Subgroup.smul_def, ← UpperHalfPlane.toPGL_smul]
    exact hz'
  · rintro ⟨q, hz⟩
    rw [Subgroup.smul_def] at hz
    refine ⟨⟨Matrix.ProjectiveSpecialLinearGroup.toPGL (q : PSL(2, ℝ)),
      Subgroup.mem_map_of_mem Matrix.ProjectiveSpecialLinearGroup.toPGL q.property⟩, ?_⟩
    rw [Subgroup.smul_def, UpperHalfPlane.toPGL_smul]
    exact hz

/-- The orbit relation of the image in `PGL(2, ℝ)` of a subgroup of `PSL(2, ℝ)` is the orbit
relation of the subgroup itself. -/
theorem Subgroup.orbitRel_map_toPGL (Γ : Subgroup PSL(2, ℝ)) :
    MulAction.orbitRel (Γ.map Matrix.ProjectiveSpecialLinearGroup.toPGL) ℍ =
      MulAction.orbitRel Γ ℍ :=
  Setoid.ext_iff.2 fun z w => by
    rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply, Subgroup.mem_orbit_map_toPGL_iff]

/-- The orbit quotient of a subgroup of `PSL(2, ℝ)` is homeomorphic to the orbit quotient of its
image in `PGL(2, ℝ)`. -/
def Subgroup.quotientMapToPGLHomeomorph (Γ : Subgroup PSL(2, ℝ)) :
    MulAction.orbitRel.Quotient Γ ℍ ≃ₜ MulAction.orbitRel.Quotient
      (Γ.map Matrix.ProjectiveSpecialLinearGroup.toPGL) ℍ :=
  Homeomorph.Quotient.congrRight fun z w => by
    rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply, Subgroup.mem_orbit_map_toPGL_iff]

/-- A quotient covering map stays one when the acting group is replaced by a group from which it is
isomorphic, the two groups acting in the same way. -/
theorem IsQuotientCoveringMap.of_smul_eq_symm {X : Type*} [TopologicalSpace X] {q : ℍ → X}
    {G G' : Type*} [Group G] [Group G'] [MulAction G ℍ] [MulAction G' ℍ]
    (hq : IsQuotientCoveringMap q G') (e : G ≃* G')
    (he : ∀ {g : G} {x : ℍ}, e g • x = g • x) : IsQuotientCoveringMap q G :=
  hq.of_smul_eq e.symm fun {g'} {x} => by
    rw [← he (g := e.symm g') (x := x), MulEquiv.apply_symm_apply]

/-- A quotient covering map for a subgroup of `PSL(2, ℝ)` is a quotient covering map for its image
in `PGL(2, ℝ)`. -/
theorem IsQuotientCoveringMap.map_toPGL {X : Type*} [TopologicalSpace X] {q : ℍ → X}
    {Γ : Subgroup PSL(2, ℝ)} (hq : IsQuotientCoveringMap q Γ) :
    IsQuotientCoveringMap q (Γ.map Matrix.ProjectiveSpecialLinearGroup.toPGL) :=
  hq.of_smul_eq (Γ.equivMapOfInjective _ Matrix.ProjectiveSpecialLinearGroup.toPGL_injective)
    (fun {g} {x} => by
      simp only [Subgroup.smul_def, Subgroup.coe_equivMapOfInjective_apply]
      exact UpperHalfPlane.toPGL_smul g.val x)

/-- A quotient covering map for a subgroup of `PGL(2, ℝ)` acting holomorphically on `ℍ` is a
quotient covering map for the corresponding subgroup of `PSL(2, ℝ)`; discreteness and
torsion-freeness of the subgroup descend along `toPGL` by `Subgroup.discreteTopology_comap_toPGL`
and `Subgroup.isMulTorsionFree_comap_toPGL`. -/
theorem IsQuotientCoveringMap.comap_toPGL_of_mdifferentiable {X : Type*} [TopologicalSpace X]
    {q : ℍ → X} {Δ : Subgroup PGL(2, ℝ)}
    (hΔ : ∀ c ∈ Δ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((c : PGL(2, ℝ)) • · : ℍ → ℍ))
    (hq : IsQuotientCoveringMap q Δ) :
    IsQuotientCoveringMap q
      (Δ.comap Matrix.ProjectiveSpecialLinearGroup.toPGL) :=
  IsQuotientCoveringMap.of_smul_eq_symm hq
    (Subgroup.comapToPGLEquiv Δ (Subgroup.le_range_toPGL_of_mdifferentiable hΔ))
    (fun {g} {x} => by
      simp only [Subgroup.smul_def, Subgroup.coe_comapToPGLEquiv_apply]
      exact UpperHalfPlane.toPGL_smul g.val x)

end TauCeti.UpperHalfPlane

end
