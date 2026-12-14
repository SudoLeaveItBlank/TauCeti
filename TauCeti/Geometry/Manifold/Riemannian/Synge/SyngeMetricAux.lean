/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Synge.SyngeInput
public import TauCeti.Geometry.Manifold.Riemannian.Synge.LocalReplacement
public import TauCeti.Geometry.Manifold.Riemannian.Synge.OrientationCharacter
public import TauCeti.Geometry.Manifold.Riemannian.Synge.FixedNormalHolonomy
public import TauCeti.Geometry.Manifold.Riemannian.Synge.SecondVariationSynge
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Topology.MappingSpace.FreeLoop

/-!
# Metric-space core of the Synge contradiction

The contradiction is split into small declarations.  A `SyngeData` bundle collects a closed
geodesic with its periodic parallel normal field and length-minimality hypothesis.  This keeps the
kernel proof terms small enough to check efficiently.
-/

public section

open Bundle CovariantDerivative Filter Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.Synge


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The data needed for the closed second-variation contradiction. -/
structure SyngeData where
  γ : ℝ → M
  V : ∀ t, TangentSpace I (γ t)
  hγ : IsGeodesicCurve I γ
  hγcont : ContinuousOn γ (Icc (0 : ℝ) 1)
  hγ1 : γ 1 = γ 0
  hvel : TauCeti.Manifold.curveVelocityLift I γ 0 =
    TauCeti.Manifold.curveVelocityLift I γ 1
  hvelne : ∀ t, TauCeti.Manifold.curveVelocity I γ t ≠ 0
  hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
    (fun t ↦ TotalSpace.mk' E (γ t) (V t))
  hVpar : ∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0
  hVnormal : ∀ t, inner ℝ (V t) (TauCeti.Manifold.curveVelocity I γ t) = 0
  hVne : ∀ t, V t ≠ 0
  hVend : hγ1 ▸ V 1 = V 0
  hmin : ∀ ⦃ℓ : C(Circle, M)⦄,
    Joined (loopOfClosedCurve γ hγcont hγ1.symm) ℓ →
    Manifold.pathELength I γ 0 1 ≤
      eVariationOn (fun t : unitInterval ↦ ℓ (TauCeti.unitToCircle t)) univ

/-- A bundle of contradiction data yields `False`. -/
theorem false_of_syngeData (d : SyngeData (I := I) (M := M))
    (hK : ∀ x (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ
        ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v v) u) : False := by
  exact false_of_freeLoop_length_min (I := I) (M := M) (γ := d.γ) (V := d.V)
    d.hγ d.hγcont d.hγ1 d.hvel d.hvelne d.hVsmooth d.hVpar d.hVnormal d.hVne d.hVend hK d.hmin

/-- Even-dimensional case: construct the contradiction data from a non-simply-connected manifold. -/
theorem exists_syngeData_even [ConnectedSpace M] [CompactSpace M] [TauCeti.Orientable I M]
    (heven : Even (Module.finrank ℝ E))
    (hns : ¬ SimplyConnectedSpace M) : Nonempty (SyngeData (I := I) (M := M)) := by
  obtain ⟨γ₀, -, hnc⟩ :=
    exists_smooth_noncontractible_loop_of_not_simplyConnected_synge (I := I) (M := M) hns
  obtain ⟨γ, -, _, _, _, hgeod, _, _, hper, hvel, hvelne0, _, _, hmin, _⟩ :=
    exists_smooth_closed_geodesic_of_noncontractible (I := I) (M := M) γ₀ hnc
  let Γ : ℝ → M := loopLift γ
  have hΓ1 : Γ 1 = Γ 0 := hper
  have hV := exists_parallel_normal_field_even_of_orientable_of_curveVelocityLift
    (I := I) (M := M) (γ := Γ) hgeod hΓ1 hvel hvelne0 heven
  obtain ⟨V, -, hVne, hVsmAt, hVpar, hVnormal, hVend⟩ := hV
  have hVsm : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (Γ t) (V t)) :=
    (show ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (Γ t) (V t)) from hVsmAt).of_le (by norm_num)
  have hvelne : ∀ t, TauCeti.Manifold.curveVelocity I Γ t ≠ 0 :=
    fun t => hgeod.curveVelocity_ne_zero (a := 0) (b := t) hvelne0
  have hΓcont : ContinuousOn Γ (Icc (0 : ℝ) 1) := (continuous_loopLift γ).continuousOn
  have hmin' : ∀ ⦃ℓ : C(Circle, M)⦄,
      Joined (loopOfClosedCurve Γ hΓcont hΓ1.symm) ℓ →
      Manifold.pathELength I Γ 0 1 ≤
        eVariationOn (fun t : unitInterval ↦ ℓ (TauCeti.unitToCircle t)) univ := by
    intro ℓ hℓ
    exact hmin ℓ hℓ
  exact ⟨
    { γ := Γ
      V := V
      hγ := hgeod
      hγcont := hΓcont
      hγ1 := hΓ1
      hvel := hvel
      hvelne := hvelne
      hVsmooth := hVsm
      hVpar := hVpar
      hVnormal := hVnormal
      hVne := hVne
      hVend := hVend
      hmin := hmin' }⟩

/-- Even-dimensional contradiction, assuming a `MetricSpace` structure inducing the manifold
topology and the Riemannian distance. -/
theorem false_of_not_simplyConnected_of_even [ConnectedSpace M] [CompactSpace M]
    [TauCeti.Orientable I M]
    (heven : Even (Module.finrank ℝ E))
    (hK : ∀ x (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ
        ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v v) u)
    (hns : ¬ SimplyConnectedSpace M) : False := by
  obtain ⟨d⟩ := exists_syngeData_even (I := I) (M := M) heven hns
  exact false_of_syngeData (I := I) (M := M) d hK

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private lemma orientationCharacter_loopPath_eq_neg_one {γ : ℝ → M}
    (hγ : IsGeodesicCurve I γ) (hγ1 : γ 1 = γ 0) {L : C(Circle, M)}
    (hL : (loopPath hγ hγ1).toCircle = L)
    (hfreeL : TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
      (fun x : M => TangentSpace I x)
      (Fintype.card_fin (Module.finrank ℝ E)) L = -1) :
    TauCeti.VectorBundleOrientationCover.orientationCharacter E
      (fun x : M => TangentSpace I x)
      (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
      (FundamentalGroup.fromPath (.mk (loopPath hγ hγ1))) = -1 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hfreePath : TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
      (fun x : M => TangentSpace I x)
      (Fintype.card_fin (Module.finrank ℝ E))
      ((loopPath hγ hγ1).toCircle) = -1 := by
    rw [hL]
    exact hfreeL
  have hchar0 :=
    TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_toCircle
      (F := E) (E := fun x : M => TangentSpace I x)
      (hι := Fintype.card_fin (Module.finrank ℝ E)) (loopPath hγ hγ1)
  exact hchar0.symm.trans hfreePath

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private lemma orientationCharacter_loopPath_eq_neg_one_of_mem_pathComponent
    {f γ : C(Circle, M)} (hγmem : γ ∈ pathComponent f)
    (hfchar : TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
      (fun x : M => TangentSpace I x)
      (Fintype.card_fin (Module.finrank ℝ E)) f = -1)
    {Γ : ℝ → M} (hgeod : IsGeodesicCurve I Γ) (hΓ1 : Γ 1 = Γ 0)
    (hloopEq : loopOfLift γ = γ)
    (hloopMapEq : (loopPath hgeod hΓ1).toCircle = loopOfLift γ) :
    TauCeti.VectorBundleOrientationCover.orientationCharacter E
      (fun x : M => TangentSpace I x)
      (Fintype.card_fin (Module.finrank ℝ E)) (Γ 0)
      (FundamentalGroup.fromPath (.mk (loopPath hgeod hΓ1))) = -1 := by
  have hjoin_f_γ : Joined f γ := mem_pathComponent_iff.mp hγmem
  have hjoin_f_loop : Joined f (loopOfLift γ) := by
    simpa [hloopEq] using hjoin_f_γ
  have hfreeLoop : TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
      (fun x : M => TangentSpace I x)
      (Fintype.card_fin (Module.finrank ℝ E)) (loopOfLift γ) = -1 :=
    freeLoopOrientationCharacter_eq_neg_one_of_joined (f := f) (g := loopOfLift γ) hfchar
      hjoin_f_loop
  exact orientationCharacter_loopPath_eq_neg_one hgeod hΓ1 hloopMapEq hfreeLoop

/-- Odd-dimensional case: construct the contradiction data from a nonorientable manifold. -/
theorem exists_syngeData_odd [ConnectedSpace M] [CompactSpace M]
    (hodd : Odd (Module.finrank ℝ E))
    (hnotO : ¬ TauCeti.Orientable I M) : Nonempty (SyngeData (I := I) (M := M)) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let x : M := Classical.choice (inferInstance : Nonempty M)
  obtain ⟨f, hfchar, hfnotjoin⟩ :=
    exists_freeLoop_orientationCharacter_eq_neg_one_and_not_joined_const (I := I) (M := M) hnotO x
  have hnc : f ∉ TauCeti.contractibleLoops M := by
    intro hmem
    obtain ⟨y, hy⟩ := TauCeti.mem_contractibleLoops_iff.mp hmem
    exact hfnotjoin y hy
  obtain ⟨γ, hγmem, _, _, _, hgeod, _, _, hper, hvel, hvelne0, _, hloopEq, hmin, _⟩ :=
    exists_smooth_closed_geodesic_of_noncontractible (I := I) (M := M) f hnc
  let Γ : ℝ → M := loopLift γ
  have hΓ1 : Γ 1 = Γ 0 := hper
  have hloopMapEq : (loopPath hgeod hΓ1).toCircle = loopOfLift γ := by
    apply ContinuousMap.ext_unitToCircle
    intro t
    rw [Path.toCircle_unitToCircle, loopPath_apply]
    unfold loopOfLift
    rw [loopOfClosedCurve_unitToCircle]
  have hchar := orientationCharacter_loopPath_eq_neg_one_of_mem_pathComponent
    (I := I) (M := M) hγmem hfchar hgeod hΓ1 hloopEq hloopMapEq
  have hV := exists_parallel_normal_field_odd_of_orientationReversing_of_curveVelocityLift
    (I := I) (M := M) (γ := Γ) hgeod hΓ1 hvel hvelne0 hodd hchar
  obtain ⟨V, -, hVne, hVsmAt, hVpar, hVnormal, hVend⟩ := hV
  have hVsm : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (Γ t) (V t)) :=
    (show ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (Γ t) (V t)) from hVsmAt).of_le (by norm_num)
  have hvelne : ∀ t, TauCeti.Manifold.curveVelocity I Γ t ≠ 0 :=
    fun t => hgeod.curveVelocity_ne_zero (a := 0) (b := t) hvelne0
  have hΓcont : ContinuousOn Γ (Icc (0 : ℝ) 1) := (continuous_loopLift γ).continuousOn
  exact ⟨
    { γ := Γ
      V := V
      hγ := hgeod
      hγcont := hΓcont
      hγ1 := hΓ1
      hvel := hvel
      hvelne := hvelne
      hVsmooth := hVsm
      hVpar := hVpar
      hVnormal := hVnormal
      hVne := hVne
      hVend := hVend
      hmin := fun ℓ hℓ ↦ hmin ℓ hℓ }⟩

/-- Odd-dimensional contradiction, assuming a `MetricSpace` structure inducing the manifold
topology and the Riemannian distance. -/
theorem false_of_not_orientable_of_odd [ConnectedSpace M] [CompactSpace M]
    (hodd : Odd (Module.finrank ℝ E))
    (hK : ∀ x (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ
        ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v v) u)
    (hnotO : ¬ TauCeti.Orientable I M) : False := by
  obtain ⟨d⟩ := exists_syngeData_odd (I := I) (M := M) hodd hnotO
  exact false_of_syngeData (I := I) (M := M) d hK

end TauCeti.Manifold.Synge
