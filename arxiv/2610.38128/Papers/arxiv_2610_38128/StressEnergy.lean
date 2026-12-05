module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. de Castro, "From gauge-covariant
   Noether invariants to electromagnetic velocity-dependent mechanics", arXiv:2610.38128 (v1),
   https://arxiv.org/abs/2610.38128. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38128.Defs
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import PaperLib.Geometry.PseudoRiemannian.VolumeForm
public import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.Algebra
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import PaperLib.Geometry.Manifold.CartanCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Composition
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm

/-!
# Electromagnetic Action, Stress-Energy Tensor, and Killing Conservation (`arXiv:2610.38128v1`)

Formalization of Section 4 (part 1, Eqs. (32)–(35)) of A. S. de Castro's
*"From gauge-covariant Noether invariants to electromagnetic velocity-dependent mechanics"*:

* Lorentzian Hodge dual `*F` on 2-forms, free electromagnetic action `S_em`, and Minkowski
  Lagrangian density `1/2 (ε₀ ‖E‖² - ‖B‖² / μ₀)` (Eq. (32)).
* Electromagnetic stress-energy tensor `T_em`, trace-freeness in 4D, non-negative Minkowski energy
  density `1/2 (ε₀ ‖E‖² + ‖B‖² / μ₀)`, and conservation `div T_em = 0` for vacuum Maxwell fields
  (Eq. (35)).
* Covariant Killing current `J_X = T(X, ·)^♯`, divergence vanishing `div J_X = 0`, spacetime
  integral vanishing on boundaryless manifolds, and Minkowski hypersurface charge conservation
  `d/dt Q_X[Σ_t] = 0` (Eqs. (33)–(34)).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Module MeasureTheory Set TauCeti
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2610_38128

section FrameHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contMDiffOn_sum {ι : Type*} (s : Finset ι) {f : ι → M → ℝ} {u : Set M}
    (hf : ∀ i ∈ s, ContMDiffOn I 𝓘(ℝ) ∞ (f i) u) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ ∑ i ∈ s, f i y) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffOn_const
  | @insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) =
        (fun y ↦ f a y + ∑ i ∈ s, f i y) := by
      ext y; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [FiniteDimensional ℝ E] in
private theorem contMDiffOn_sum_section {ι : Type*} (s : Finset ι)
    {f : ι → (x : M) → TangentSpace I x} {u : Set M}
    (hf : ∀ i ∈ s, ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (f i y)) u) :
    ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (∑ i ∈ s, f i y)) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun y : M ↦ TotalSpace.mk' E y (∑ i ∈ (∅ : Finset ι), f i y)) =
        Bundle.zeroSection E (TangentSpace I) := by
      funext y; rfl
    rw [h0]
    exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I) (n := ∞) (IB := I)).contMDiffOn
  | @insert a s ha ih =>
    have hfun : (fun y ↦ TotalSpace.mk' E y (∑ i ∈ insert a s, f i y)) =
        fun y ↦ TotalSpace.mk' E y (f a y + ∑ i ∈ s, f i y) :=
      funext fun y ↦ congrArg (TotalSpace.mk' E y) (Finset.sum_insert ha)
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add_section
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem contMDiffOn_localFrameCoeff (x : M) (i : Fin (Module.finrank ℝ E)) :
    let e := trivializationAt E (TangentSpace I) x
    let b := Module.finBasis ℝ E
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y
        (e.localFrameCoeff I b i y).toContinuousLinearMap)
      e.baseSet := by
  intro e b
  let e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x
  have he' : e'.baseSet = Set.univ := by simp [e', Bundle.Trivial.eq_trivialization]
  refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (J := I) (I := I) (n := ∞) b
    (e := e) (e' := e') (f := id) contMDiffOn_id (fun y hy ↦ ⟨hy, by simp [he']⟩) fun j ↦ ?_
  have hconst : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y
        (if i = j then (1 : ℝ) else 0)) e.baseSet := by
    intro y _
    refine (contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, ?_⟩).contMDiffWithinAt
    change ContMDiffAt I 𝓘(ℝ) ∞ (fun _ ↦ if i = j then (1 : ℝ) else 0) y
    exact contMDiffAt_const
  refine hconst.congr fun y hy ↦ ?_
  apply congrArg (TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y)
  change (e.localFrameCoeff I b i y).toContinuousLinearMap (e.localFrame b j (id y)) =
    if i = j then 1 else 0
  exact TauCeti.Manifold.localFrameCoeff_localFrame b hy i j

private theorem contMDiffOn_dualLocalFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    let e := trivializationAt E (TangentSpace I) x
    let b := Module.finBasis ℝ E
    ContMDiffOn I I.tangent ∞
      (fun y ↦ TotalSpace.mk' E y
        (g.sharp y (e.localFrameCoeff I b i y).toContinuousLinearMap))
      e.baseSet :=
  g.contMDiffOn_sharp le_rfl (contMDiffOn_localFrameCoeff x i)

private theorem localFrame_dualLocalFrame_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    {y : M} (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (i j : Fin (Module.finrank ℝ E)) :
    let e := trivializationAt E (TangentSpace I) x
    let b := Module.finBasis ℝ E
    g y (e.localFrame b i y) (g.sharp y (e.localFrameCoeff I b j y).toContinuousLinearMap) =
      if i = j then 1 else 0 := by
  intro e b
  rw [g.apply_comm, g.apply_sharp_apply]
  change e.localFrameCoeff I b j y (e.localFrame b i y) = if i = j then 1 else 0
  rw [TauCeti.Manifold.localFrameCoeff_localFrame b hy]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

private theorem contMDiffOn_trace_endomorphism
    {A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y))) :
    ContMDiff I 𝓘(ℝ) ∞
      (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap) := by
  intro x
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hsum : ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ ∑ i, e.localFrameCoeff I b i y (A y (e.localFrame b i y))) e.baseSet := by
    refine contMDiffOn_sum Finset.univ fun i _ ↦ ?_
    have h1 := (contMDiffOn_localFrameCoeff (I := I) x i).clm_bundle_apply
      (hA.contMDiffOn.clm_bundle_apply (e.contMDiffOn_localFrame_baseSet ∞ b i))
    intro y hy
    have hy1 := (contMDiffWithinAt_totalSpace_iff.mp (h1 y hy)).2
    simpa [e, Bundle.Trivial.eq_trivialization] using hy1
  have heq : (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, e.localFrameCoeff I b i y (A y (e.localFrame b i y)) :=
    Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦
      TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hy (A y).toLinearMap
  exact ((hsum x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)).congr_of_eventuallyEq heq

end FrameHelpers

section FieldOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (F : SmoothForm I M ℝ 2)

/-- Continuous bilinear form field on `TM` induced by a smooth 2-form `F`. -/
def emFieldBilin (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (F.bilinFormAt x).toContinuousBilinearMap

theorem emFieldBilin_def (x : M) :
    emFieldBilin F x = (F.bilinFormAt x).toContinuousBilinearMap := by rfl

@[simp, grind =]
theorem emFieldBilin_apply (x : M) (u v : TangentSpace I x) :
    emFieldBilin F x u v = F.1 x ![u, v] := by
  simp only [emFieldBilin_def, LinearMap.toContinuousBilinearMap_apply,
    SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]

/-- The `(1, 1)` electromagnetic field endomorphism `F_op` associated with a 2-form `F` via `g`,
characterized by `g x (emFieldOp g F x u) v = F.1 x ![u, v]`. -/
def emFieldOp (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  ((g x).toBilinForm.metricOp (g.nondegenerate x) (F.bilinFormAt x)).toContinuousLinearMap

theorem emFieldOp_def (x : M) :
    emFieldOp g F x =
      ((g x).toBilinForm.metricOp (g.nondegenerate x)
        (F.bilinFormAt x)).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem apply_emFieldOp_apply (x : M) (u v : TangentSpace I x) :
    g x (emFieldOp g F x u) v = F.1 x ![u, v] := by
  simp only [emFieldOp_def, LinearMap.coe_toContinuousLinearMap']
  rw [← ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.apply_metricOp_apply,
    SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]

theorem emFieldOp_skew (x : M) (u v : TangentSpace I x) :
    g x (emFieldOp g F x u) v = -g x u (emFieldOp g F x v) := by
  rw [apply_emFieldOp_apply, g.apply_comm x u, apply_emFieldOp_apply]
  have h := AlternatingMap.map_swap (F.1 x).toAlternatingMap ![u, v] (by decide : (0 : Fin 2) ≠ 1)
  have hswap : ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] := by
    ext k; fin_cases k <;> rfl
  rw [hswap] at h
  change F.1 x ![v, u] = -F.1 x ![u, v] at h
  linarith

omit [FiniteDimensional ℝ E] in
private theorem contMDiffOn_smoothForm_eval
    {k : ℕ} (φ : SmoothForm I M ℝ k)
    {s : Set M} {V : Fin k → (y : M) → TangentSpace I y}
    (hV : ∀ i, ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (V i y)) s) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ φ.1 y (fun i ↦ V i y)) s := by
  have hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z [⋀^Fin k]→L[ℝ] Bundle.Trivial M ℝ z) y
        (φ.toContMDiffSection y)) s := by
    convert φ.toContMDiffSection.contMDiff.contMDiffOn using 1
  have happ := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ)
    (b := fun y : M ↦ y) (v := V) hφ hV
  intro y hy
  have hy1 := (contMDiffWithinAt_totalSpace_iff.mp (happ y hy)).2
  simpa [Bundle.Trivial.eq_trivialization, SmoothForm.toContMDiffSection_apply] using hy1

theorem contMDiff_emFieldOp :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (emFieldOp g F x)) := by
  intro x
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hhom : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (emFieldOp g F y)) e.baseSet := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (J := I) (I := I) (n := ∞) b
      (e := e) (e' := e) (f := id) contMDiffOn_id (fun y hy ↦ ⟨hy, hy⟩) fun j ↦ ?_
    have hcoeff (i : Fin (Module.finrank ℝ E)) : ContMDiffOn I 𝓘(ℝ) ∞
        (fun y ↦ F.1 y ![e.localFrame b j y, e.localFrame b i y]) e.baseSet := by
      have happ := contMDiffOn_smoothForm_eval F (s := e.baseSet)
        (V := fun k y ↦ if k = 0 then e.localFrame b j y else e.localFrame b i y)
        (fun k ↦ by
          fin_cases k
          · simpa using e.contMDiffOn_localFrame_baseSet ∞ b j
          · simpa using e.contMDiffOn_localFrame_baseSet ∞ b i)
      refine happ.congr fun y _ ↦ ?_
      congr 1; ext k; fin_cases k <;> rfl
    have hsum : ContMDiffOn I I.tangent ∞
        (fun y ↦ TotalSpace.mk' E y
          (∑ i, F.1 y ![e.localFrame b j y, e.localFrame b i y] •
            g.sharp y (e.localFrameCoeff I b i y).toContinuousLinearMap)) e.baseSet :=
      contMDiffOn_sum_section Finset.univ fun i _ ↦
        (hcoeff i).smul_section (contMDiffOn_dualLocalFrame g x i)
    refine hsum.congr fun y hy ↦ ?_
    apply congrArg (TotalSpace.mk' E y)
    rw [← sub_eq_zero]
    refine (g.nondegenerate y).1 _ fun v ↦ ?_
    change g y (emFieldOp g F y (e.localFrame b j (id y)) -
      ∑ i, F.1 y ![e.localFrame b j y, e.localFrame b i y] •
        g.sharp y (e.localFrameCoeff I b i y).toContinuousLinearMap) v = 0
    rw [map_sub, sub_apply, map_sum, sum_apply]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      g.apply_sharp_apply, id_eq, apply_emFieldOp_apply]
    have hv := e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := fun _ ↦ v) hy
    have hlin : F.1 y ![e.localFrame b j y, v] =
        ∑ i, e.localFrameCoeff I b i y v *
          F.1 y ![e.localFrame b j y, e.localFrame b i y] := by
      nth_rw 1 [hv]
      have hupd (w : TangentSpace I y) :
          Function.update ![e.localFrame b j y, (0 : TangentSpace I y)] (1 : Fin 2) w =
            ![e.localFrame b j y, w] := by ext k; fin_cases k <;> rfl
      have hmap := (F.1 y).toAlternatingMap.map_update_sum Finset.univ (1 : Fin 2)
        (fun i ↦ e.localFrameCoeff I b i y v • e.localFrame b i y)
        ![e.localFrame b j y, (0 : TangentSpace I y)]
      simp only [hupd] at hmap
      convert hmap using 2 with i _
      have hsm := (F.1 y).toAlternatingMap.map_update_smul
        ![e.localFrame b j y, (0 : TangentSpace I y)] (1 : Fin 2)
        (e.localFrameCoeff I b i y v) (e.localFrame b i y)
      simp only [hupd] at hsm
      rw [hsm, smul_eq_mul]
      rfl
    rw [hlin]
    simp only [LinearMap.coe_toContinuousLinearMap, mul_comm]
    exact sub_self _
  exact (hhom x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)

end FieldOp

private theorem vec4_update_zero {α : Type*} (d u v z w : α) :
    Function.update ![d, v, z, w] (0 : Fin 4) u = ![u, v, z, w] := by
  ext k; fin_cases k <;> rfl

private theorem vec4_update_one {α : Type*} (u d v z w : α) :
    Function.update ![u, d, z, w] (1 : Fin 4) v = ![u, v, z, w] := by
  ext k; fin_cases k <;> rfl

private theorem vec4_update_two {α : Type*} (u v d z w : α) :
    Function.update ![u, v, d, w] (2 : Fin 4) z = ![u, v, z, w] := by
  ext k; fin_cases k <;> rfl

private theorem vec4_update_three {α : Type*} (u v z d w : α) :
    Function.update ![u, v, z, d] (3 : Fin 4) w = ![u, v, z, w] := by
  ext k; fin_cases k <;> rfl

section HodgeAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (vol : SmoothForm I M ℝ 4) (F : SmoothForm I M ℝ 2)

private def lorentzHodgeSlice (x : M) (u v : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun z₁ z₂ ↦ vol.1 x ![u, v, z₁, emFieldOp g F x z₂])
    (fun z₁ z₂ w ↦ by
      have h := (vol.1 x).map_update_add
        ![u, v, (0 : TangentSpace I x), emFieldOp g F x w] (2 : Fin 4) z₁ z₂
      simpa only [vec4_update_two] using h)
    (fun c z₁ w ↦ by
      have h := (vol.1 x).map_update_smul
        ![u, v, (0 : TangentSpace I x), emFieldOp g F x w] (2 : Fin 4) c z₁
      simpa only [vec4_update_two, smul_eq_mul] using h)
    (fun z₁ w₁ w₂ ↦ by
      have h := (vol.1 x).map_update_add
        ![u, v, z₁, (0 : TangentSpace I x)] (3 : Fin 4) (emFieldOp g F x w₁) (emFieldOp g F x w₂)
      simpa only [vec4_update_three, map_add] using h)
    (fun c z₁ w ↦ by
      have h := (vol.1 x).map_update_smul
        ![u, v, z₁, (0 : TangentSpace I x)] (3 : Fin 4) c (emFieldOp g F x w)
      simpa only [vec4_update_three, map_smul, smul_eq_mul] using h)

private def lorentzHodgeStar2Bilin (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  let eval : TangentSpace I x → TangentSpace I x → ℝ := fun u v ↦ (1 / 2 : ℝ) *
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (lorentzHodgeSlice g vol F x u v)
  have hadd1 (u₁ u₂ v : TangentSpace I x) : eval (u₁ + u₂) v = eval u₁ v + eval u₂ v := by
    have hadd : lorentzHodgeSlice g vol F x (u₁ + u₂) v =
        lorentzHodgeSlice g vol F x u₁ v + lorentzHodgeSlice g vol F x u₂ v := by
      ext z₁ z₂
      have h := (vol.1 x).map_update_add
        ![(0 : TangentSpace I x), v, z₁, emFieldOp g F x z₂] (0 : Fin 4) u₁ u₂
      simpa only [lorentzHodgeSlice, LinearMap.mk₂_apply, LinearMap.add_apply,
        vec4_update_zero] using h
    simp only [eval, hadd, LinearMap.BilinForm.metricTrace_add, mul_add]
  have hsmul1 (c : ℝ) (u v : TangentSpace I x) : eval (c • u) v = c * eval u v := by
    have hsmul : lorentzHodgeSlice g vol F x (c • u) v =
        c • lorentzHodgeSlice g vol F x u v := by
      ext z₁ z₂
      have h := (vol.1 x).map_update_smul
        ![(0 : TangentSpace I x), v, z₁, emFieldOp g F x z₂] (0 : Fin 4) c u
      simpa only [lorentzHodgeSlice, LinearMap.mk₂_apply, LinearMap.smul_apply,
        smul_eq_mul, vec4_update_zero] using h
    simp only [eval, hsmul, LinearMap.BilinForm.metricTrace_smul]; ring
  have hadd2 (u v₁ v₂ : TangentSpace I x) : eval u (v₁ + v₂) = eval u v₁ + eval u v₂ := by
    have hadd : lorentzHodgeSlice g vol F x u (v₁ + v₂) =
        lorentzHodgeSlice g vol F x u v₁ + lorentzHodgeSlice g vol F x u v₂ := by
      ext z₁ z₂
      have h := (vol.1 x).map_update_add
        ![u, (0 : TangentSpace I x), z₁, emFieldOp g F x z₂] (1 : Fin 4) v₁ v₂
      simpa only [lorentzHodgeSlice, LinearMap.mk₂_apply, LinearMap.add_apply,
        vec4_update_one] using h
    simp only [eval, hadd, LinearMap.BilinForm.metricTrace_add, mul_add]
  have hsmul2 (c : ℝ) (u v : TangentSpace I x) : eval u (c • v) = c * eval u v := by
    have hsmul : lorentzHodgeSlice g vol F x u (c • v) =
        c • lorentzHodgeSlice g vol F x u v := by
      ext z₁ z₂
      have h := (vol.1 x).map_update_smul
        ![u, (0 : TangentSpace I x), z₁, emFieldOp g F x z₂] (1 : Fin 4) c v
      simpa only [lorentzHodgeSlice, LinearMap.mk₂_apply, LinearMap.smul_apply,
        smul_eq_mul, vec4_update_one] using h
    simp only [eval, hsmul, LinearMap.BilinForm.metricTrace_smul]; ring
  LinearMap.mk₂ ℝ eval hadd1 hsmul1 hadd2 hsmul2

private lemma lorentzHodgeStar2Bilin_isAlt (x : M) :
    (lorentzHodgeStar2Bilin g vol F x).IsAlt := fun u ↦ by
  have hzero : lorentzHodgeSlice g vol F x u u = 0 := by
    ext z₁ z₂
    exact (vol.1 x).map_eq_zero_of_eq ![u, u, z₁, emFieldOp g F x z₂]
      (i := 0) (j := 1) rfl (by decide)
  change (1 / 2 : ℝ) * (g x).toBilinForm.metricTrace (g.nondegenerate x)
    (lorentzHodgeSlice g vol F x u u) = 0
  simp only [hzero, LinearMap.BilinForm.metricTrace_zero, mul_zero]

private def lorentzHodgeStar2At (x : M) : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap
    (lorentzHodgeStar2Bilin_isAlt g vol F x).toAlternatingMap

private lemma lorentzHodgeStar2At_apply (x : M) (w : Fin 2 → TangentSpace I x) :
    lorentzHodgeStar2At g vol F x w =
      (1 / 2 : ℝ) * (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (lorentzHodgeSlice g vol F x (w 0) (w 1)) := by
  rw [lorentzHodgeStar2At, AlternatingMap.coe_toContinuousAlternatingMap,
    LinearMap.IsAlt.toAlternatingMap_apply]
  rfl

private theorem isSmoothForm_lorentzHodgeStar2 :
    IsSmoothForm I ∞ (fun x ↦ lorentzHodgeStar2At g vol F x) := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hsymm (k : Fin 2) :
      ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (e.symmL ℝ y (v k))) e.baseSet := by
    have hsum : ContMDiffOn I I.tangent ∞
        (fun y ↦ TotalSpace.mk' E y (∑ i, b.repr (v k) i • e.localFrame b i y)) e.baseSet :=
      contMDiffOn_sum_section Finset.univ fun i _ ↦
        contMDiffOn_const.smul_section (e.contMDiffOn_localFrame_baseSet ∞ b i)
    refine hsum.congr fun y hy ↦ ?_
    apply congrArg (TotalSpace.mk' E y)
    calc
      e.symmL ℝ y (v k) = e.symmL ℝ y (∑ i, b.repr (v k) i • b i) := by rw [b.sum_repr]
      _ = ∑ i, b.repr (v k) i • e.symmL ℝ y (b i) := by simp only [map_sum, map_smul]
      _ = ∑ i, b.repr (v k) i • e.localFrame b i y := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TauCeti.Manifold.symmL_basis_eq_localFrame b hy]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ vol.1 y
        ![e.symmL ℝ y (v 0), e.symmL ℝ y (v 1), e.localFrame b i y,
          emFieldOp g F y (g.sharp y (e.localFrameCoeff I b i y).toContinuousLinearMap)])
        e.baseSet := by
    have h4 : ContMDiffOn I I.tangent ∞
        (fun y ↦ TotalSpace.mk' E y
          (emFieldOp g F y (g.sharp y (e.localFrameCoeff I b i y).toContinuousLinearMap)))
        e.baseSet := by
      have h4' := (contMDiff_emFieldOp g F).contMDiffOn.clm_bundle_apply
        (contMDiffOn_dualLocalFrame g x i)
      intro y hy
      exact contMDiffWithinAt_totalSpace_iff.2
        ⟨contMDiffWithinAt_id, (contMDiffWithinAt_totalSpace_iff.1 (h4' y hy)).2⟩
    have happ := contMDiffOn_smoothForm_eval vol (s := e.baseSet)
      (V := fun k y ↦
        match k with
        | 0 => e.symmL ℝ y (v 0)
        | 1 => e.symmL ℝ y (v 1)
        | 2 => e.localFrame b i y
        | 3 => emFieldOp g F y (g.sharp y (e.localFrameCoeff I b i y).toContinuousLinearMap))
      (fun k ↦ by
        fin_cases k
        · simpa using hsymm 0
        · simpa using hsymm 1
        · simpa using e.contMDiffOn_localFrame_baseSet ∞ b i
        · simpa using h4)
    refine happ.congr fun y _ ↦ ?_
    congr 1; ext k; fin_cases k <;> rfl
  have hsum : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ (1 / 2 : ℝ) * ∑ i, vol.1 y
      ![e.symmL ℝ y (v 0), e.symmL ℝ y (v 1), e.localFrame b i y,
        emFieldOp g F y (g.sharp y (e.localFrameCoeff I b i y).toContinuousLinearMap)])
      e.baseSet :=
    contMDiffOn_const.mul (contMDiffOn_sum Finset.univ fun i _ ↦ hterm i)
  have heq : (fun y ↦ lorentzHodgeStar2At g vol F y fun i ↦ e.symmL ℝ y (v i)) =ᶠ[𝓝 x]
      (fun y ↦ (1 / 2 : ℝ) * ∑ i, vol.1 y
        ![e.symmL ℝ y (v 0), e.symmL ℝ y (v 1), e.localFrame b i y,
          emFieldOp g F y (g.sharp y (e.localFrameCoeff I b i y).toContinuousLinearMap)]) := by
    refine Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦ ?_
    dsimp only
    rw [lorentzHodgeStar2At_apply]
    rw [LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm y) (g.nondegenerate y) _
      (e.basisAt b hy) (fun i ↦ g.sharp y (e.localFrameCoeff I b i y).toContinuousLinearMap)
      (fun i j ↦ by
        rw [ContinuousLinearMap.toBilinForm_apply, TauCeti.Manifold.basisAt_apply,
          TauCeti.Manifold.symmL_basis_eq_localFrame b hy]
        exact localFrame_dualLocalFrame_eq g x hy i j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [lorentzHodgeSlice, TauCeti.Manifold.basisAt_apply,
      TauCeti.Manifold.symmL_basis_eq_localFrame b hy]
  exact ((hsum x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)).congr_of_eventuallyEq heq

private def lorentzHodgeStar2OfVol : SmoothForm I M ℝ 2 :=
  ⟨fun x ↦ lorentzHodgeStar2At g vol F x,
    (isSmoothForm_lorentzHodgeStar2 g vol F).mem_smoothBundleForms⟩

private lemma lorentzHodgeSlice_neg (x : M) (u v : TangentSpace I x) :
    lorentzHodgeSlice g (-vol) F x u v = -lorentzHodgeSlice g vol F x u v := by
  ext z₁ z₂
  simp only [lorentzHodgeSlice, LinearMap.mk₂_apply, LinearMap.neg_apply,
    SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]

private lemma lorentzHodgeStar2OfVol_neg :
    lorentzHodgeStar2OfVol g (-vol) F = -lorentzHodgeStar2OfVol g vol F := by
  ext x w
  simp only [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
  change lorentzHodgeStar2At g (-vol) F x w = -lorentzHodgeStar2At g vol F x w
  rw [lorentzHodgeStar2At_apply, lorentzHodgeStar2At_apply, lorentzHodgeSlice_neg]
  have hneg : -lorentzHodgeSlice g vol F x (w 0) (w 1) =
      (-1 : ℝ) • lorentzHodgeSlice g vol F x (w 0) (w 1) := by
    ext z₁ z₂; simp
  rw [hneg, LinearMap.BilinForm.metricTrace_smul]
  ring

end

/-- The **Lorentzian Hodge dual** `*F` of a smooth 2-form `F` on an oriented 4-manifold `(M, o)`
with nondegenerate metric `g`, defined via the canonical metric volume form `vol = g.volumeForm o`
by `(*F)(u, v) = (1 / 2) tr_g((z₁, z₂) ↦ vol(u, v, z₁, F_op z₂))`. -/
def lorentzHodgeStar2 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : Manifold.Orientation I M (Fin 4)) (F : SmoothForm I M ℝ 2) : SmoothForm I M ℝ 2 :=
  lorentzHodgeStar2OfVol g (g.volumeForm o) F

@[simp, grind =]
theorem lorentzHodgeStar2_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : Manifold.Orientation I M (Fin 4)) (F : SmoothForm I M ℝ 2)
    (x : M) (u v : TangentSpace I x) :
    (lorentzHodgeStar2 g o F).1 x ![u, v] =
      (1 / 2 : ℝ) * (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (LinearMap.mk₂ ℝ (fun z₁ z₂ ↦ (g.volumeForm o).1 x ![u, v, z₁, emFieldOp g F x z₂])
          (fun z₁ z₂ w ↦ by
            have h := ((g.volumeForm o).1 x).map_update_add
              ![u, v, (0 : TangentSpace I x), emFieldOp g F x w] (2 : Fin 4) z₁ z₂
            simpa only [vec4_update_two] using h)
          (fun c z₁ w ↦ by
            have h := ((g.volumeForm o).1 x).map_update_smul
              ![u, v, (0 : TangentSpace I x), emFieldOp g F x w] (2 : Fin 4) c z₁
            simpa only [vec4_update_two, smul_eq_mul] using h)
          (fun z₁ w₁ w₂ ↦ by
            have h := ((g.volumeForm o).1 x).map_update_add
              ![u, v, z₁, (0 : TangentSpace I x)] (3 : Fin 4)
              (emFieldOp g F x w₁) (emFieldOp g F x w₂)
            simpa only [vec4_update_three, map_add] using h)
          (fun c z₁ w ↦ by
            have h := ((g.volumeForm o).1 x).map_update_smul
              ![u, v, z₁, (0 : TangentSpace I x)] (3 : Fin 4) c (emFieldOp g F x w)
            simpa only [vec4_update_three, map_smul, smul_eq_mul] using h)) := by
  exact lorentzHodgeStar2At_apply g (g.volumeForm o) F x ![u, v]

/-- Reversing the manifold orientation negates the Lorentzian Hodge dual `*F`. -/
theorem lorentzHodgeStar2_neg_orientation
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : Manifold.Orientation I M (Fin 4)) (F : SmoothForm I M ℝ 2) :
    lorentzHodgeStar2 g (-o) F = -lorentzHodgeStar2 g o F := by
  change lorentzHodgeStar2OfVol g (g.volumeForm (-o)) F =
    -lorentzHodgeStar2OfVol g (g.volumeForm o) F
  rw [ContMDiffNondegenerateMetric.volumeForm_neg_orientation, lorentzHodgeStar2OfVol_neg]

end HodgeAction

section ActionLagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Free electromagnetic Lagrangian 4-form `-(1 / (2 μ₀)) (F ∧ *F)` of Eq. (32). -/
def emLagrangianForm (μ₀ : ℝ) (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : Manifold.Orientation I M (Fin 4)) (F : SmoothForm I M ℝ 2) : SmoothForm I M ℝ 4 :=
  -(1 / (2 * μ₀)) • F.wedge (lorentzHodgeStar2 g o F)

theorem emLagrangianForm_def (μ₀ : ℝ) (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : Manifold.Orientation I M (Fin 4)) (F : SmoothForm I M ℝ 2) :
    emLagrangianForm μ₀ g o F =
      -(1 / (2 * μ₀)) • F.wedge (lorentzHodgeStar2 g o F) := by rfl

@[simp, grind =]
theorem emLagrangianForm_apply (μ₀ : ℝ) (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : Manifold.Orientation I M (Fin 4)) (F : SmoothForm I M ℝ 2) (x : M)
    (v : Fin 4 → TangentSpace I x) :
    (emLagrangianForm μ₀ g o F).1 x v =
      -(1 / (2 * μ₀)) * (F.wedge (lorentzHodgeStar2 g o F)).1 x v := by
  rw [emLagrangianForm_def, SmoothForm.smul_toRoughForm]
  rfl

/-- Reversing the manifold orientation negates the electromagnetic Lagrangian 4-form. -/
theorem emLagrangianForm_neg_orientation (μ₀ : ℝ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : Manifold.Orientation I M (Fin 4)) (F : SmoothForm I M ℝ 2) :
    emLagrangianForm μ₀ g (-o) F = -emLagrangianForm μ₀ g o F := by
  rw [emLagrangianForm_def, lorentzHodgeStar2_neg_orientation, map_neg, smul_neg,
    ← emLagrangianForm_def]

/-- Free electromagnetic action `S_em = -(1 / (2 μ₀)) ∫_M F ∧ *F` (Eq. (32)). -/
def emAction (μ₀ : ℝ) (o : Manifold.Orientation I M (Fin 4))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (F : SmoothForm I M ℝ 2) : ℝ :=
  -(1 / (2 * μ₀)) * TauCeti.integralTopForm o (F.wedge (lorentzHodgeStar2 g o F)).1

theorem emAction_def (μ₀ : ℝ) (o : Manifold.Orientation I M (Fin 4))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (F : SmoothForm I M ℝ 2) :
    emAction μ₀ o g F =
      -(1 / (2 * μ₀)) *
        TauCeti.integralTopForm o (F.wedge (lorentzHodgeStar2 g o F)).1 := by rfl

theorem emAction_eq_integralTopForm_emLagrangianForm (μ₀ : ℝ)
    (o : Manifold.Orientation I M (Fin 4))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (F : SmoothForm I M ℝ 2) :
    emAction μ₀ o g F =
      TauCeti.integralTopForm o (emLagrangianForm μ₀ g o F).1 := by
  rw [emAction_def, emLagrangianForm_def, SmoothForm.smul_toRoughForm,
    TauCeti.integralTopForm_smul]

/-- Reversing the manifold orientation leaves the electromagnetic action `S_em` invariant:
both the volume form `g.volumeForm o` and the top-form integral reverse sign, canceling out. -/
theorem emAction_neg_orientation (μ₀ : ℝ) (o : Manifold.Orientation I M (Fin 4))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (F : SmoothForm I M ℝ 2) :
    emAction μ₀ (-o) g F = emAction μ₀ o g F := by
  rw [emAction_eq_integralTopForm_emLagrangianForm,
    emAction_eq_integralTopForm_emLagrangianForm,
    emLagrangianForm_neg_orientation, SmoothForm.neg_toRoughForm]
  have hneg : -(emLagrangianForm μ₀ g o F).1 = (-1 : ℝ) • (emLagrangianForm μ₀ g o F).1 :=
    (neg_one_smul ℝ _).symm
  rw [hneg, TauCeti.integralTopForm_neg, TauCeti.integralTopForm_smul]
  ring

end ActionLagrangian

section MinkowskiLagrangian

private abbrev e4T (x : Euc4) (μ : Fin 4) : TangentSpace 𝓘(ℝ, Euc4) x :=
  (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ μ)

private lemma form2_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (φ : SmoothForm I M ℝ 2) (x : M) (u v : TangentSpace I x) :
    φ.1 x ![u, v] = -φ.1 x ![v, u] := by
  have h := (φ.1 x).toAlternatingMap.map_swap ![v, u] (by decide : (0 : Fin 2) ≠ 1)
  have hsw : (fun i ↦ ![v, u] (Equiv.swap (0 : Fin 2) 1 i)) = ![u, v] := by
    funext k; fin_cases k <;> rfl
  change (φ.1 x).toAlternatingMap (fun i ↦ ![v, u] (Equiv.swap (0 : Fin 2) 1 i)) =
    -(φ.1 x).toAlternatingMap ![v, u] at h
  rw [hsw] at h
  exact h

/-- Standard spacetime orientation on `Euc4` induced by `EuclideanSpace.basisFun (Fin 4) ℝ`. -/
def minkowskiStdOrientation4 : Manifold.Orientation 𝓘(ℝ, Euc4) Euc4 (Fin 4) :=
  Manifold.Orientation.model (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)

theorem minkowskiStdOrientation4_def :
    minkowskiStdOrientation4 =
      Manifold.Orientation.model (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
        (by simp) := by rfl

/-- The canonical oriented Minkowski volume 4-form evaluates to `1` on the standard inertial
basis `(e₀, e₁, e₂, e₃)` of `T_x ℝ⁴`. -/
theorem minkowski13Metric4_volumeForm_apply_basis (x : Euc4) :
    (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x
      ![(NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 0),
        (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 1),
        (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 2),
        (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 3)] = 1 := by
  let ε : Fin 4 → ℝ := ![1, -1, -1, -1]
  have hε : ∀ γ, ε γ ^ 2 = 1 := fun γ ↦ by fin_cases γ <;> norm_num [ε]
  let b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euc4) x) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
      (NormedSpace.fromTangentSpace x).symm.toLinearEquiv
  have hb_or : b.orientation = minkowskiStdOrientation4.orientationAt x := by
    rw [Module.Basis.orientation_map, minkowskiStdOrientation4_def,
      Manifold.Orientation.orientationAt_model]
    change (_root_.Orientation.map (Fin 4) (LinearEquiv.refl ℝ Euc4))
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation = _
    rw [_root_.Orientation.map_refl, Equiv.refl_apply]
  have hb : ∀ γ δ, (minkowski13Metric4 x).toBilinForm (b γ) (b δ) =
      if γ = δ then ε γ else 0 := fun γ δ ↦ by
    change minkowski13Metric4 x (e4T x γ) (e4T x δ) = if γ = δ then ε γ else 0
    rw [minkowski13Metric4_apply]
    simp only [e4T, ContinuousLinearEquiv.apply_symm_apply]
    fin_cases γ <;> fin_cases δ <;>
      simp [minkowski13BilinCLM_apply, EuclideanSpace.basisFun_apply, ε]
  have hbvec : (b : Fin 4 → TangentSpace 𝓘(ℝ, Euc4) x) = ![e4T x 0, e4T x 1, e4T x 2, e4T x 3] := by
    funext μ; fin_cases μ <;> rfl
  rw [← hbvec, ContMDiffNondegenerateMetric.volumeForm_apply]
  exact (minkowski13Metric4 x).toBilinForm.volumeForm_apply_pseudoOrthonormal
    _ (minkowskiStdOrientation4.orientationAt x) hb_or ε hε hb

private lemma minkowski13Vol4_perm (x : Euc4) (σ : Equiv.Perm (Fin 4)) :
    (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x (fun i : Fin 4 ↦ e4T x (σ i)) =
      (Equiv.Perm.sign σ : ℝ) := by
  let vol4 := (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x
  have h := vol4.toAlternatingMap.map_perm (fun i : Fin 4 ↦ e4T x i) σ
  change vol4 (fun i : Fin 4 ↦ e4T x (σ i)) =
    Equiv.Perm.sign σ • vol4 (fun i : Fin 4 ↦ e4T x i) at h
  have h1 : vol4 (fun i : Fin 4 ↦ e4T x i) = 1 := by
    have hvec : (fun i : Fin 4 ↦ e4T x i) = ![e4T x 0, e4T x 1, e4T x 2, e4T x 3] := by
      funext k; fin_cases k <;> rfl
    rw [hvec]
    exact minkowski13Metric4_volumeForm_apply_basis x
  rw [h, Units.smul_def, zsmul_eq_mul, h1, mul_one]

private lemma minkowski13Vol4_eq_zero_of_eq (x : Euc4) (a b c d : Fin 4)
    (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
    (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x
      ![e4T x a, e4T x b, e4T x c, e4T x d] = 0 := by
  let vol4 := (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact vol4.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  · exact vol4.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  · exact vol4.map_eq_zero_of_eq _ (i := 0) (j := 3) rfl (by decide)
  · exact vol4.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  · exact vol4.map_eq_zero_of_eq _ (i := 1) (j := 3) rfl (by decide)
  · exact vol4.map_eq_zero_of_eq _ (i := 2) (j := 3) rfl (by decide)

private lemma minkowski13Vol4_swap (x : Euc4) (u v w z : TangentSpace 𝓘(ℝ, Euc4) x) :
    (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x ![u, v, w, z] =
      -(minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x ![u, v, z, w] := by
  let vol4 := (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x
  have h := vol4.toAlternatingMap.map_swap ![u, v, z, w] (by decide : (2 : Fin 4) ≠ 3)
  have hsw : (fun i ↦ ![u, v, z, w] (Equiv.swap (2 : Fin 4) 3 i)) = ![u, v, w, z] := by
    funext k; fin_cases k <;> rfl
  change vol4.toAlternatingMap (fun i ↦ ![u, v, z, w] (Equiv.swap (2 : Fin 4) 3 i)) =
    -vol4.toAlternatingMap ![u, v, z, w] at h
  rw [hsw] at h
  exact h

private lemma minkowski13Vol4_even (x : Euc4) {a b c d : Fin 4}
    (σ : Equiv.Perm (Fin 4)) (hσ : (fun k ↦ σ k) = ![a, b, c, d])
    (hs : Equiv.Perm.sign σ = 1) :
    (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x
      ![e4T x a, e4T x b, e4T x c, e4T x d] = 1 := by
  have hvec : (fun i : Fin 4 ↦ e4T x (σ i)) = ![e4T x a, e4T x b, e4T x c, e4T x d] := by
    funext k; rw [congrFun hσ k]; fin_cases k <;> rfl
  have h := minkowski13Vol4_perm x σ
  rwa [hs, Units.val_one, Int.cast_one, hvec] at h

private lemma lorentzHodgeStar2_minkowski_basis (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2)
    (x : Euc4) (μ ν : Fin 4) :
    (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x ![e4T x μ, e4T x ν] =
      (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
        (if α = 0 then (1 : ℝ) else -1) * (if β = 0 then (1 : ℝ) else -1) *
          F.1 x ![e4T x α, e4T x β] *
            (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x
              ![e4T x μ, e4T x ν, e4T x α, e4T x β] := by
  rw [lorentzHodgeStar2_apply]
  let ε : Fin 4 → ℝ := ![1, -1, -1, -1]
  have hε_eq (γ : Fin 4) : ε γ = if γ = 0 then 1 else -1 := by
    fin_cases γ <;> rfl
  have hε : ∀ γ, ε γ ^ 2 = 1 := fun γ ↦ by fin_cases γ <;> norm_num [ε]
  let b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euc4) x) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
      (NormedSpace.fromTangentSpace x).symm.toLinearEquiv
  have hb_eq (γ : Fin 4) : b γ = e4T x γ := rfl
  have hb : ∀ γ δ, (minkowski13Metric4 x).toBilinForm (b γ) (b δ) =
      if γ = δ then ε γ else 0 := fun γ δ ↦ by
    change minkowski13Metric4 x (e4T x γ) (e4T x δ) = if γ = δ then ε γ else 0
    rw [minkowski13Metric4_apply]
    simp only [e4T, ContinuousLinearEquiv.apply_symm_apply]
    fin_cases γ <;> fin_cases δ <;>
      simp [minkowski13BilinCLM_apply, EuclideanSpace.basisFun_apply, ε]
  rw [LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ _ _ b ε hε hb]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hε_eq α, hb_eq α]
  simp only [LinearMap.mk₂_apply]
  change (if α = 0 then (1 : ℝ) else -1) *
      (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x
        ![e4T x μ, e4T x ν, e4T x α, emFieldOp minkowski13Metric4 F x (e4T x α)] = _
  let w : TangentSpace 𝓘(ℝ, Euc4) x := emFieldOp minkowski13Metric4 F x (e4T x α)
  have hw_sum : w = ∑ β : Fin 4, (NormedSpace.fromTangentSpace x w) β • e4T x β := by
    apply (NormedSpace.fromTangentSpace x).injective
    rw [map_sum]
    ext γ
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, Fin.sum_univ_four,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    fin_cases γ <;> simp
  have hw_coord (β : Fin 4) : (NormedSpace.fromTangentSpace x w) β =
      (if β = 0 then (1 : ℝ) else -1) * F.1 x ![e4T x α, e4T x β] := by
    have h := apply_emFieldOp_apply minkowski13Metric4 F x (e4T x α) (e4T x β)
    rw [minkowski13Metric4_apply, minkowski13BilinCLM_apply] at h
    have hft : NormedSpace.fromTangentSpace x (e4T x β) =
        EuclideanSpace.basisFun (Fin 4) ℝ β :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    rw [hft] at h
    change (NormedSpace.fromTangentSpace x (emFieldOp minkowski13Metric4 F x (e4T x α))) 0 *
        (EuclideanSpace.basisFun (Fin 4) ℝ β) 0 -
      (NormedSpace.fromTangentSpace x (emFieldOp minkowski13Metric4 F x (e4T x α))) 1 *
        (EuclideanSpace.basisFun (Fin 4) ℝ β) 1 -
      (NormedSpace.fromTangentSpace x (emFieldOp minkowski13Metric4 F x (e4T x α))) 2 *
        (EuclideanSpace.basisFun (Fin 4) ℝ β) 2 -
      (NormedSpace.fromTangentSpace x (emFieldOp minkowski13Metric4 F x (e4T x α))) 3 *
        (EuclideanSpace.basisFun (Fin 4) ℝ β) 3 = F.1 x ![e4T x α, e4T x β] at h
    dsimp only [w]
    fin_cases β <;> simp [EuclideanSpace.basisFun_apply] at h ⊢ <;> linarith
  have hvol :
      (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x
          ![e4T x μ, e4T x ν, e4T x α, w] =
        ∑ β : Fin 4, (if β = 0 then (1 : ℝ) else -1) * F.1 x ![e4T x α, e4T x β] *
          (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x
            ![e4T x μ, e4T x ν, e4T x α, e4T x β] := by
    let vol4 := (minkowski13Metric4.volumeForm minkowskiStdOrientation4).1 x
    conv_lhs => rw [hw_sum]
    have hmap := vol4.toAlternatingMap.map_update_sum Finset.univ (3 : Fin 4)
      (fun β ↦ (NormedSpace.fromTangentSpace x w) β • e4T x β)
      ![e4T x μ, e4T x ν, e4T x α, (0 : TangentSpace 𝓘(ℝ, Euc4) x)]
    simp only [vec4_update_three] at hmap
    change vol4.toAlternatingMap
      ![e4T x μ, e4T x ν, e4T x α,
        ∑ β : Fin 4, (NormedSpace.fromTangentSpace x w) β • e4T x β] = _
    rw [hmap]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hsm := vol4.toAlternatingMap.map_update_smul
      ![e4T x μ, e4T x ν, e4T x α, (0 : TangentSpace 𝓘(ℝ, Euc4) x)] (3 : Fin 4)
      ((NormedSpace.fromTangentSpace x w) β) (e4T x β)
    simp only [vec4_update_three, smul_eq_mul] at hsm
    change vol4.toAlternatingMap
      ![e4T x μ, e4T x ν, e4T x α, (NormedSpace.fromTangentSpace x w) β • e4T x β] = _
    rw [hsm, hw_coord β]
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap, vol4]
  rw [hvol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  ring

theorem lorentzHodgeStar2_minkowski_time_space (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2)
    (x : Euc4) :
    let e := fun μ ↦ (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ μ)
    (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x ![e 0, e 1] =
        F.1 x ![e 2, e 3] ∧
      (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x ![e 0, e 2] =
        F.1 x ![e 3, e 1] ∧
      (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x ![e 0, e 3] =
        F.1 x ![e 1, e 2] := by
  refine ⟨?_, ?_, ?_⟩
  · change (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x
      ![e4T x 0, e4T x 1] = _
    rw [lorentzHodgeStar2_minkowski_basis]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      minkowski13Vol4_eq_zero_of_eq, true_or, or_true, mul_zero, add_zero, zero_add]
    rw [minkowski13Vol4_swap x (e4T x 0) (e4T x 1) (e4T x 3) (e4T x 2),
      minkowski13Vol4_even x (Equiv.refl _) (by funext k; fin_cases k <;> rfl) (by decide),
      form2_swap F x (e4T x 3) (e4T x 2)]
    change _ = F.1 x ![e4T x 2, e4T x 3]; ring
  · change (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x
      ![e4T x 0, e4T x 2] = _
    rw [lorentzHodgeStar2_minkowski_basis]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      minkowski13Vol4_eq_zero_of_eq, true_or, or_true, mul_zero, add_zero, zero_add]
    rw [minkowski13Vol4_swap x (e4T x 0) (e4T x 2) (e4T x 1) (e4T x 3),
      minkowski13Vol4_even x ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
        rfl (by decide), form2_swap F x (e4T x 1) (e4T x 3)]
    change _ = F.1 x ![e4T x 3, e4T x 1]; ring
  · change (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x
      ![e4T x 0, e4T x 3] = _
    rw [lorentzHodgeStar2_minkowski_basis]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      minkowski13Vol4_eq_zero_of_eq, true_or, or_true, mul_zero, add_zero, zero_add]
    rw [minkowski13Vol4_swap x (e4T x 0) (e4T x 3) (e4T x 2) (e4T x 1),
      minkowski13Vol4_even x ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩
        rfl (by decide), form2_swap F x (e4T x 2) (e4T x 1)]
    change _ = F.1 x ![e4T x 1, e4T x 2]; ring

theorem lorentzHodgeStar2_minkowski_space_space (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2)
    (x : Euc4) :
    let e := fun μ ↦ (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ μ)
    (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x ![e 2, e 3] =
        -F.1 x ![e 0, e 1] ∧
      (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x ![e 3, e 1] =
        -F.1 x ![e 0, e 2] ∧
      (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x ![e 1, e 2] =
        -F.1 x ![e 0, e 3] := by
  refine ⟨?_, ?_, ?_⟩
  · change (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x
      ![e4T x 2, e4T x 3] = _
    rw [lorentzHodgeStar2_minkowski_basis]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      minkowski13Vol4_eq_zero_of_eq, true_or, or_true, mul_zero, add_zero, zero_add]
    rw [minkowski13Vol4_swap x (e4T x 2) (e4T x 3) (e4T x 1) (e4T x 0),
      minkowski13Vol4_even x ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
        rfl (by decide), form2_swap F x (e4T x 1) (e4T x 0)]
    change _ = -F.1 x ![e4T x 0, e4T x 1]; ring
  · change (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x
      ![e4T x 3, e4T x 1] = _
    rw [lorentzHodgeStar2_minkowski_basis]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      minkowski13Vol4_eq_zero_of_eq, true_or, or_true, mul_zero, add_zero, zero_add]
    rw [minkowski13Vol4_swap x (e4T x 3) (e4T x 1) (e4T x 2) (e4T x 0),
      minkowski13Vol4_even x ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩
        rfl (by decide), form2_swap F x (e4T x 2) (e4T x 0)]
    change _ = -F.1 x ![e4T x 0, e4T x 2]; ring
  · change (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x
      ![e4T x 1, e4T x 2] = _
    rw [lorentzHodgeStar2_minkowski_basis]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      minkowski13Vol4_eq_zero_of_eq, true_or, or_true, mul_zero, add_zero, zero_add]
    rw [minkowski13Vol4_swap x (e4T x 1) (e4T x 2) (e4T x 3) (e4T x 0),
      minkowski13Vol4_even x ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
        rfl (by decide), form2_swap F x (e4T x 3) (e4T x 0)]
    change _ = -F.1 x ![e4T x 0, e4T x 3]; ring

private lemma wedge_two_two_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (φ ψ : SmoothForm I M ℝ 2) (x : M) (a b c d : TangentSpace I x) :
    (φ.wedge ψ).1 x ![a, b, c, d] =
      φ.1 x ![a, b] * ψ.1 x ![c, d] - φ.1 x ![a, c] * ψ.1 x ![b, d] +
        φ.1 x ![a, d] * ψ.1 x ![b, c] + φ.1 x ![b, c] * ψ.1 x ![a, d] -
        φ.1 x ![b, d] * ψ.1 x ![a, c] + φ.1 x ![c, d] * ψ.1 x ![a, b] := by
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  exact ContinuousAlternatingMap.pairedWedge_mul_apply_two_two (φ.1 x) (ψ.1 x) a b c d

/-- Unconditional Minkowski electromagnetic Lagrangian density identity in terms of field tensor
components on the standard inertial basis `EuclideanSpace.basisFun (Fin 4) ℝ`. -/
theorem emLagrangianForm_minkowski_eq (μ₀ : ℝ) (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2)
    (x : Euc4) :
    let e := fun μ ↦ (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ μ)
    (emLagrangianForm μ₀ minkowski13Metric4 minkowskiStdOrientation4 F).1 x e =
      (1 / (2 * μ₀)) *
        ((F.1 x ![e 0, e 1] ^ 2 + F.1 x ![e 0, e 2] ^ 2 + F.1 x ![e 0, e 3] ^ 2) -
          (F.1 x ![e 2, e 3] ^ 2 + F.1 x ![e 3, e 1] ^ 2 + F.1 x ![e 1, e 2] ^ 2)) := by
  intro e
  have hvec : e = ![e4T x 0, e4T x 1, e4T x 2, e4T x 3] := by
    funext k; fin_cases k <;> rfl
  rw [hvec, emLagrangianForm_apply, wedge_two_two_apply]
  obtain ⟨hts1, hts2, hts3⟩ := lorentzHodgeStar2_minkowski_time_space F x
  obtain ⟨hss1, hss2, hss3⟩ := lorentzHodgeStar2_minkowski_space_space F x
  have hss2' :
      (lorentzHodgeStar2 minkowski13Metric4 minkowskiStdOrientation4 F).1 x ![e4T x 1, e4T x 3] =
        F.1 x ![e4T x 0, e4T x 2] := by
    rw [form2_swap _ x (e4T x 1) (e4T x 3), hss2, neg_neg]
  have hF13 : F.1 x ![e4T x 1, e4T x 3] = -F.1 x ![e4T x 3, e4T x 1] :=
    form2_swap F x (e4T x 1) (e4T x 3)
  rw [hts1, hts2, hts3, hss1, hss2', hss3, hF13]
  change _ = 1 / (2 * μ₀) * ((F.1 x ![e4T x 0, e4T x 1] ^ 2 + F.1 x ![e4T x 0, e4T x 2] ^ 2 +
    F.1 x ![e4T x 0, e4T x 3] ^ 2) - (F.1 x ![e4T x 2, e4T x 3] ^ 2 +
    F.1 x ![e4T x 3, e4T x 1] ^ 2 + F.1 x ![e4T x 1, e4T x 2] ^ 2))
  ring

/-- Minkowski free electromagnetic Lagrangian density `1/2 (ε₀ ‖E‖² - ‖B‖² / μ₀)` (Eq. (32)). -/
theorem emLagrangianForm_minkowski_apply {μ₀ ε₀ c : ℝ} (hc : c ≠ 0) (hμ : μ₀ ≠ 0)
    (hconst : ε₀ * μ₀ * c ^ 2 = 1) (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2) (x : Euc4)
    (E B : Vec3)
    (hE : ∀ i : Fin 3,
      F.1 x ![(NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 0),
        (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ i.succ)] =
        -E i / c)
    (hB : B 0 = F.1 x ![(NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 2),
          (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 3)] ∧
      B 1 = F.1 x ![(NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 3),
          (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 1)] ∧
      B 2 = F.1 x ![(NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 1),
          (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 2)]) :
    (emLagrangianForm μ₀ minkowski13Metric4 minkowskiStdOrientation4 F).1 x
        (fun μ : Fin 4 ↦
          (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ μ)) =
      (1 / 2 : ℝ) * (ε₀ * ‖E‖ ^ 2 - ‖B‖ ^ 2 / μ₀) := by
  rw [emLagrangianForm_minkowski_eq]
  dsimp only
  have hE0 : F.1 x ![e4T x 0, e4T x 1] = -E 0 / c := by simpa [e4T] using hE 0
  have hE1 : F.1 x ![e4T x 0, e4T x 2] = -E 1 / c := by simpa [e4T] using hE 1
  have hE2 : F.1 x ![e4T x 0, e4T x 3] = -E 2 / c := by simpa [e4T] using hE 2
  obtain ⟨hB0, hB1, hB2⟩ := hB
  have hEnorm : ‖E‖ ^ 2 = E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  have hBnorm : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  change 1 / (2 * μ₀) * ((F.1 x ![e4T x 0, e4T x 1] ^ 2 + F.1 x ![e4T x 0, e4T x 2] ^ 2 +
    F.1 x ![e4T x 0, e4T x 3] ^ 2) - (F.1 x ![e4T x 2, e4T x 3] ^ 2 +
    F.1 x ![e4T x 3, e4T x 1] ^ 2 + F.1 x ![e4T x 1, e4T x 2] ^ 2)) = _
  rw [hE0, hE1, hE2]
  change 1 / (2 * μ₀) * (((-E 0 / c) ^ 2 + (-E 1 / c) ^ 2 + (-E 2 / c) ^ 2) -
    (F.1 x ![e4T x 2, e4T x 3] ^ 2 + F.1 x ![e4T x 3, e4T x 1] ^ 2 +
      F.1 x ![e4T x 1, e4T x 2] ^ 2)) = _
  rw [← hB0, ← hB1, ← hB2, hEnorm, hBnorm]
  have hinv : 1 / (μ₀ * c ^ 2) = ε₀ := by
    field_simp
    linarith
  calc
    1 / (2 * μ₀) *
        (((-E 0 / c) ^ 2 + (-E 1 / c) ^ 2 + (-E 2 / c) ^ 2) -
          (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2))
      = (1 / 2 : ℝ) * ((1 / (μ₀ * c ^ 2)) * (E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) -
          (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) / μ₀) := by
        field_simp
    _ = (1 / 2 : ℝ) * (ε₀ * (E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) -
          (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) / μ₀) := by
        rw [hinv]

end MinkowskiLagrangian

end Papers.arxiv_2610_38128

end
