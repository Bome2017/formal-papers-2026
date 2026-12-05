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

public import Papers.arxiv_2610_38128.StressEnergy

import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Composition
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Electromagnetic Stress-Energy Tensor and Divergence Conservation (`arXiv:2610.38128v1`)

Formalization of Section 4 (Eqs. (33) and (35)) of A. S. de Castro's
*"From gauge-covariant Noether invariants to electromagnetic velocity-dependent mechanics"*:

* Basis-free electromagnetic stress-energy `(0, 2)`-tensor `emStressEnergy`, its symmetry,
  exact 4D conformal tracelessness, and Minkowski energy density and Poynting flux components
  (Eq. (35)).
* Electromagnetic divergence identity `divBilin T_em = -(1 / μ₀) (divBilin F) ∘ F_op`, vacuum
  conservation, and coupled total matter-field conservation `divBilin (T_matter + T_em) = 0`
  with Lorentz force balance (Eq. (33)).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Module MeasureTheory Set TauCeti
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2610_38128

section LocalFrameHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contMDiffOn_sum_real {ι : Type*} (s : Finset ι) {f : ι → M → ℝ} {u : Set M}
    (hf : ∀ i ∈ s, ContMDiffOn I 𝓘(ℝ) ∞ (f i) u) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ ∑ i ∈ s, f i y) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffOn_const
  | @insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem contMDiffOn_localFrameCoeff' (x : M) (i : Fin (Module.finrank ℝ E)) :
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

private theorem contMDiff_trace_endo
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
    refine contMDiffOn_sum_real Finset.univ fun i _ ↦ ?_
    have h1 := (contMDiffOn_localFrameCoeff' (I := I) x i).clm_bundle_apply
      (hA.contMDiffOn.clm_bundle_apply (e.contMDiffOn_localFrame_baseSet ∞ b i))
    intro y hy
    have hy1 := (contMDiffWithinAt_totalSpace_iff.mp (h1 y hy)).2
    simpa [e, Bundle.Trivial.eq_trivialization] using hy1
  have heq : (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, e.localFrameCoeff I b i y (A y (e.localFrame b i y)) :=
    Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦
      TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hy (A y).toLinearMap
  exact ((hsum x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)).congr_of_eventuallyEq heq

omit [FiniteDimensional ℝ E] in
private theorem eq_sum_dualBasis_smul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (w : TangentSpace I x) :
    w = ∑ j, g x w (b j) • (g x).toBilinForm.dualBasis (g.nondegenerate x) b j := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun v ↦ ?_
  rw [← b.sum_repr v]
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have hterm (k : Fin (Module.finrank ℝ E)) :
      g x w (b k) - ∑ j, g x w (b j) * g x (d j) (b k) = 0 := by
    have hdb (j : Fin (Module.finrank ℝ E)) : g x (d j) (b k) = if k = j then 1 else 0 :=
      LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate x) b j k
    simp only [hdb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sub_self]
  exact Finset.sum_eq_zero fun k _ ↦ by
    have hk := hterm k
    change (b.repr v) k * (g x w (b k) - ∑ j, g x w (b j) * g x (d j) (b k)) = 0
    rw [hk, mul_zero]

end LocalFrameHelpers

/-! ### 1. Basis-Free Electromagnetic Stress-Energy Tensor -/

section StressEnergyTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (F : SmoothForm I M ℝ 2)

/-- The bilinear contraction `(u, v) ↦ g(F_op u, F_op v) = F_{μα} F_ν^α u^μ v^ν`. -/
def emFieldSqBilin (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (g x).toBilinForm.comp (emFieldOp g F x).toLinearMap (emFieldOp g F x).toLinearMap

theorem emFieldSqBilin_def (x : M) :
    emFieldSqBilin g F x =
      (g x).toBilinForm.comp (emFieldOp g F x).toLinearMap (emFieldOp g F x).toLinearMap := by rfl

@[simp, grind =]
theorem emFieldSqBilin_apply (x : M) (u v : TangentSpace I x) :
    emFieldSqBilin g F x u v = g x (emFieldOp g F x u) (emFieldOp g F x v) := by rfl

theorem emFieldSqBilin_eq_neg_compLeft_sq (x : M) :
    emFieldSqBilin g F x =
      -((g x).toBilinForm.compLeft ((emFieldOp g F x).comp (emFieldOp g F x)).toLinearMap) := by
  ext u v
  simp only [emFieldSqBilin_apply, LinearMap.neg_apply, LinearMap.BilinForm.compLeft_apply,
    ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, emFieldOp_skew g F x (emFieldOp g F x u) v, neg_neg]

/-- The electromagnetic Lorentz scalar `F_{αβ} F^{αβ} = tr_g(emFieldSqBilin g F x)`. -/
def emFieldNormSq (x : M) : ℝ :=
  (g x).toBilinForm.metricTrace (g.nondegenerate x) (emFieldSqBilin g F x)

theorem emFieldNormSq_def (x : M) :
    emFieldNormSq g F x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (emFieldSqBilin g F x) := by rfl

theorem emFieldNormSq_eq_neg_trace_sq (x : M) :
    emFieldNormSq g F x =
      -LinearMap.trace ℝ (TangentSpace I x)
        ((emFieldOp g F x).comp (emFieldOp g F x)).toLinearMap := by
  rw [emFieldNormSq_def, emFieldSqBilin_eq_neg_compLeft_sq, LinearMap.BilinForm.metricTrace_neg,
    LinearMap.BilinForm.metricTrace_compLeft]

/-- Basis-free electromagnetic stress-energy `(0, 2)`-tensor
`T_em(u, v) = (1 / μ₀) (-g(F_op u, F_op v) + (1 / 4) g(u, v) F_{αβ} F^{αβ})`. -/
def emStressEnergy (μ₀ : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (1 / μ₀) • ((g x).comp ((emFieldOp g F x).comp (emFieldOp g F x)) +
    ((1 / 4 : ℝ) * emFieldNormSq g F x) • g x)

theorem emStressEnergy_def (μ₀ : ℝ) (x : M) :
    emStressEnergy g F μ₀ x =
      (1 / μ₀) • ((g x).comp ((emFieldOp g F x).comp (emFieldOp g F x)) +
        ((1 / 4 : ℝ) * emFieldNormSq g F x) • g x) := by rfl

@[simp, grind =]
theorem emStressEnergy_apply (μ₀ : ℝ) (x : M) (u v : TangentSpace I x) :
    emStressEnergy g F μ₀ x u v =
      (1 / μ₀) * (-g x (emFieldOp g F x u) (emFieldOp g F x v) +
        (1 / 4 : ℝ) * g x u v * emFieldNormSq g F x) := by
  rw [emStressEnergy_def]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    emFieldOp_skew g F x (emFieldOp g F x u) v]
  ring

theorem emStressEnergy_symm (μ₀ : ℝ) (x : M) (u v : TangentSpace I x) :
    emStressEnergy g F μ₀ x u v = emStressEnergy g F μ₀ x v u := by
  rw [emStressEnergy_apply, emStressEnergy_apply, g.apply_comm x (emFieldOp g F x u),
    g.apply_comm x u]

/-- Exact 4D conformal tracelessness of the electromagnetic stress-energy tensor:
`tr_g(T_em) = 0` whenever `dim M = 4`. -/
theorem metricTrace_emStressEnergy_eq_zero (μ₀ : ℝ) (hdim : Module.finrank ℝ E = 4) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (emStressEnergy g F μ₀ x).toBilinForm =
      0 := by
  have hbilin : (emStressEnergy g F μ₀ x).toBilinForm =
      (1 / μ₀) • (-emFieldSqBilin g F x +
        ((1 / 4 : ℝ) * emFieldNormSq g F x) • (g x).toBilinForm) := by
    ext u v
    simp only [ContinuousLinearMap.toBilinForm_apply, emStressEnergy_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.neg_apply, emFieldSqBilin_apply, smul_eq_mul]
    ring
  have hfr : Module.finrank ℝ (TangentSpace I x) = 4 :=
    (TauCeti.finrank_tangentSpace x).trans hdim
  rw [hbilin, LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_neg, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, ← emFieldNormSq_def, hfr]
  norm_num
  right
  ring

end StressEnergyTensor

/-! ### 2. Minkowski Stress-Energy Components -/

section MinkowskiStressEnergy

private abbrev e4 (x : Euc4) (μ : Fin 4) : TangentSpace 𝓘(ℝ, Euc4) x :=
  (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ μ)

private lemma form2_swap' (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2) (x : Euc4)
    (u v : TangentSpace 𝓘(ℝ, Euc4) x) :
    F.1 x ![u, v] = -F.1 x ![v, u] := by
  have h := (F.1 x).toAlternatingMap.map_swap ![v, u] (by decide : (0 : Fin 2) ≠ 1)
  have hsw : (fun i ↦ ![v, u] (Equiv.swap (0 : Fin 2) 1 i)) = ![u, v] := by
    funext k; fin_cases k <;> rfl
  change (F.1 x).toAlternatingMap (fun i ↦ ![v, u] (Equiv.swap (0 : Fin 2) 1 i)) =
    -(F.1 x).toAlternatingMap ![v, u] at h
  rw [hsw] at h
  exact h

private lemma emFieldOp_minkowski_coord (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2)
    (x : Euc4) (α β : Fin 4) :
    (NormedSpace.fromTangentSpace x (emFieldOp minkowski13Metric4 F x (e4 x α))) β =
      (if β = 0 then (1 : ℝ) else -1) * F.1 x ![e4 x α, e4 x β] := by
  have h := apply_emFieldOp_apply minkowski13Metric4 F x (e4 x α) (e4 x β)
  rw [minkowski13Metric4_apply, minkowski13BilinCLM_apply] at h
  have hft : NormedSpace.fromTangentSpace x (e4 x β) = EuclideanSpace.basisFun (Fin 4) ℝ β :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  rw [hft] at h
  fin_cases β <;> simp [EuclideanSpace.basisFun_apply] at h ⊢ <;> linarith

private lemma minkowski_emFieldSqBilin_basis (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2)
    (x : Euc4) (μ ν : Fin 4) :
    emFieldSqBilin minkowski13Metric4 F x (e4 x μ) (e4 x ν) =
      F.1 x ![e4 x μ, e4 x 0] * F.1 x ![e4 x ν, e4 x 0] -
        F.1 x ![e4 x μ, e4 x 1] * F.1 x ![e4 x ν, e4 x 1] -
        F.1 x ![e4 x μ, e4 x 2] * F.1 x ![e4 x ν, e4 x 2] -
        F.1 x ![e4 x μ, e4 x 3] * F.1 x ![e4 x ν, e4 x 3] := by
  rw [emFieldSqBilin_apply, minkowski13Metric4_apply, minkowski13BilinCLM_apply]
  simp only [emFieldOp_minkowski_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

private lemma form2_self_zero (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2) (x : Euc4)
    (u : TangentSpace 𝓘(ℝ, Euc4) x) : F.1 x ![u, u] = 0 :=
  (F.1 x).map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)

/-- Unconditional Minkowski component formula for `F_{αβ} F^{αβ}`. -/
theorem emFieldNormSq_minkowski_eq (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2) (x : Euc4) :
    let e := fun μ ↦ (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ μ)
    emFieldNormSq minkowski13Metric4 F x =
      2 * ((F.1 x ![e 2, e 3] ^ 2 + F.1 x ![e 3, e 1] ^ 2 + F.1 x ![e 1, e 2] ^ 2) -
        (F.1 x ![e 0, e 1] ^ 2 + F.1 x ![e 0, e 2] ^ 2 + F.1 x ![e 0, e 3] ^ 2)) := by
  intro e
  rw [emFieldNormSq_def]
  let ε : Fin 4 → ℝ := ![1, -1, -1, -1]
  have hε : ∀ γ, ε γ ^ 2 = 1 := fun γ ↦ by fin_cases γ <;> norm_num [ε]
  let b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euc4) x) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
      (NormedSpace.fromTangentSpace x).symm.toLinearEquiv
  have hb : ∀ γ δ, (minkowski13Metric4 x).toBilinForm (b γ) (b δ) =
      if γ = δ then ε γ else 0 := fun γ δ ↦ by
    change minkowski13Metric4 x (e4 x γ) (e4 x δ) = if γ = δ then ε γ else 0
    rw [minkowski13Metric4_apply]
    simp only [e4, ContinuousLinearEquiv.apply_symm_apply]
    fin_cases γ <;> fin_cases δ <;>
      simp [minkowski13BilinCLM_apply, EuclideanSpace.basisFun_apply, ε]
  rw [LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ _ _ b ε hε hb, Fin.sum_univ_four]
  have hε0 : ε 0 = 1 := rfl
  have hε1 : ε 1 = -1 := rfl
  have hε2 : ε 2 = -1 := rfl
  have hε3 : ε 3 = -1 := rfl
  change ε 0 * emFieldSqBilin minkowski13Metric4 F x (e4 x 0) (e4 x 0) +
      ε 1 * emFieldSqBilin minkowski13Metric4 F x (e4 x 1) (e4 x 1) +
      ε 2 * emFieldSqBilin minkowski13Metric4 F x (e4 x 2) (e4 x 2) +
      ε 3 * emFieldSqBilin minkowski13Metric4 F x (e4 x 3) (e4 x 3) = _
  rw [hε0, hε1, hε2, hε3]
  simp only [minkowski_emFieldSqBilin_basis, form2_self_zero]
  rw [form2_swap' F x (e4 x 1) (e4 x 0), form2_swap' F x (e4 x 2) (e4 x 0),
    form2_swap' F x (e4 x 3) (e4 x 0), form2_swap' F x (e4 x 1) (e4 x 3),
    form2_swap' F x (e4 x 2) (e4 x 1), form2_swap' F x (e4 x 3) (e4 x 2)]
  change _ = 2 * ((F.1 x ![e4 x 2, e4 x 3] ^ 2 + F.1 x ![e4 x 3, e4 x 1] ^ 2 +
    F.1 x ![e4 x 1, e4 x 2] ^ 2) - (F.1 x ![e4 x 0, e4 x 1] ^ 2 +
    F.1 x ![e4 x 0, e4 x 2] ^ 2 + F.1 x ![e4 x 0, e4 x 3] ^ 2))
  ring

/-- Minkowski Lorentz invariant `F_{αβ} F^{αβ} = 2 (‖B‖² - ‖E‖² / c²)`. -/
theorem emFieldNormSq_minkowski_apply {c : ℝ} (hc : c ≠ 0)
    (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2) (x : Euc4) (E B : Vec3)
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
    emFieldNormSq minkowski13Metric4 F x = 2 * (‖B‖ ^ 2 - ‖E‖ ^ 2 / c ^ 2) := by
  rw [emFieldNormSq_minkowski_eq]
  dsimp only
  have hE0 : F.1 x ![e4 x 0, e4 x 1] = -E 0 / c := by simpa [e4] using hE 0
  have hE1 : F.1 x ![e4 x 0, e4 x 2] = -E 1 / c := by simpa [e4] using hE 1
  have hE2 : F.1 x ![e4 x 0, e4 x 3] = -E 2 / c := by simpa [e4] using hE 2
  obtain ⟨hB0, hB1, hB2⟩ := hB
  have hEnorm : ‖E‖ ^ 2 = E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  have hBnorm : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  change 2 * ((F.1 x ![e4 x 2, e4 x 3] ^ 2 + F.1 x ![e4 x 3, e4 x 1] ^ 2 +
    F.1 x ![e4 x 1, e4 x 2] ^ 2) - (F.1 x ![e4 x 0, e4 x 1] ^ 2 +
    F.1 x ![e4 x 0, e4 x 2] ^ 2 + F.1 x ![e4 x 0, e4 x 3] ^ 2)) = _
  rw [hE0, hE1, hE2, ← hB0, ← hB1, ← hB2, hEnorm, hBnorm]
  field_simp

/-- Minkowski electromagnetic energy density `T_em(e₀, e₀) = 1/2 (ε₀ ‖E‖² + ‖B‖² / μ₀)`. -/
theorem emStressEnergy_minkowski_00 {μ₀ ε₀ c : ℝ} (hc : c ≠ 0) (hμ : μ₀ ≠ 0)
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
    let e0 := (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 0)
    emStressEnergy minkowski13Metric4 F μ₀ x e0 e0 =
      (1 / 2 : ℝ) * (ε₀ * ‖E‖ ^ 2 + ‖B‖ ^ 2 / μ₀) := by
  intro e0
  change emStressEnergy minkowski13Metric4 F μ₀ x (e4 x 0) (e4 x 0) = _
  rw [emStressEnergy_apply, ← emFieldSqBilin_apply, minkowski_emFieldSqBilin_basis,
    form2_self_zero, emFieldNormSq_minkowski_apply hc F x E B hE hB]
  have hg00 : minkowski13Metric4 x (e4 x 0) (e4 x 0) = 1 := by
    rw [minkowski13Metric4_apply, minkowski13BilinCLM_apply]
    simp [e4, EuclideanSpace.basisFun_apply]
  have hE0 : F.1 x ![e4 x 0, e4 x 1] = -E 0 / c := by simpa [e4] using hE 0
  have hE1 : F.1 x ![e4 x 0, e4 x 2] = -E 1 / c := by simpa [e4] using hE 1
  have hE2 : F.1 x ![e4 x 0, e4 x 3] = -E 2 / c := by simpa [e4] using hE 2
  have hEnorm : ‖E‖ ^ 2 = E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  rw [hg00, hE0, hE1, hE2]
  have hinv : 1 / (μ₀ * c ^ 2) = ε₀ := by field_simp; linarith
  have hsum : -((0 * 0 - (-E 0 / c) * (-E 0 / c) - (-E 1 / c) * (-E 1 / c) -
      (-E 2 / c) * (-E 2 / c))) = ‖E‖ ^ 2 / c ^ 2 := by
    rw [hEnorm]; field_simp; ring
  rw [hsum]
  calc
    (1 / μ₀) * (‖E‖ ^ 2 / c ^ 2 + 1 / 4 * 1 * (2 * (‖B‖ ^ 2 - ‖E‖ ^ 2 / c ^ 2)))
      = (1 / 2 : ℝ) * ((1 / (μ₀ * c ^ 2)) * ‖E‖ ^ 2 + ‖B‖ ^ 2 / μ₀) := by
          field_simp; ring
    _ = (1 / 2 : ℝ) * (ε₀ * ‖E‖ ^ 2 + ‖B‖ ^ 2 / μ₀) := by rw [hinv]

/-- Nonnegativity of the Minkowski electromagnetic energy density when `ε₀ > 0` and `μ₀ > 0`. -/
theorem emStressEnergy_minkowski_00_nonneg {μ₀ ε₀ c : ℝ} (hc : c ≠ 0) (hε : 0 < ε₀) (hμ : 0 < μ₀)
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
    let e0 := (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 0)
    0 ≤ emStressEnergy minkowski13Metric4 F μ₀ x e0 e0 := by
  intro e0
  rw [emStressEnergy_minkowski_00 hc hμ.ne' hconst F x E B hE hB]
  positivity

/-- Minkowski electromagnetic Poynting flux component
`T_em(e₀, eᵢ) = -(1 / (c μ₀)) (E × B)ᵢ` (so the raised component `T_em^{0i}` has `+` sign). -/
theorem emStressEnergy_minkowski_0i {μ₀ c : ℝ} (hc : c ≠ 0) (hμ : μ₀ ≠ 0)
    (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2) (x : Euc4)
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
          (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 2)])
    (i : Fin 3) :
    let e := fun μ ↦ (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ μ)
    emStressEnergy minkowski13Metric4 F μ₀ x (e 0) (e i.succ) =
      -(1 / (c * μ₀)) * (cross3 E B) i := by
  intro e
  change emStressEnergy minkowski13Metric4 F μ₀ x (e4 x 0) (e4 x i.succ) = _
  rw [emStressEnergy_apply, ← emFieldSqBilin_apply, minkowski_emFieldSqBilin_basis, form2_self_zero]
  have hg0i : minkowski13Metric4 x (e4 x 0) (e4 x i.succ) = 0 := by
    rw [minkowski13Metric4_apply, minkowski13BilinCLM_apply]
    fin_cases i <;> simp [e4, EuclideanSpace.basisFun_apply]
  have hE0 : F.1 x ![e4 x 0, e4 x 1] = -E 0 / c := by simpa [e4] using hE 0
  have hE1 : F.1 x ![e4 x 0, e4 x 2] = -E 1 / c := by simpa [e4] using hE 1
  have hE2 : F.1 x ![e4 x 0, e4 x 3] = -E 2 / c := by simpa [e4] using hE 2
  obtain ⟨hB0, hB1, hB2⟩ := hB
  rw [hg0i, hE0, hE1, hE2]
  fin_cases i
  · change 1 / μ₀ * (-(0 * F.1 x ![e4 x 1, e4 x 0] - (-E 0 / c) * F.1 x ![e4 x 1, e4 x 1] -
      (-E 1 / c) * F.1 x ![e4 x 1, e4 x 2] - (-E 2 / c) * F.1 x ![e4 x 1, e4 x 3]) + _) = _
    rw [form2_self_zero, form2_swap' F x (e4 x 1) (e4 x 3), ← hB1, ← hB2, cross3_apply]
    simp [WithLp.ofLp_toLp]; field_simp [hc, hμ]; ring
  · change 1 / μ₀ * (-(0 * F.1 x ![e4 x 2, e4 x 0] - (-E 0 / c) * F.1 x ![e4 x 2, e4 x 1] -
      (-E 1 / c) * F.1 x ![e4 x 2, e4 x 2] - (-E 2 / c) * F.1 x ![e4 x 2, e4 x 3]) + _) = _
    rw [form2_self_zero, form2_swap' F x (e4 x 2) (e4 x 1), ← hB0, ← hB2, cross3_apply]
    simp [WithLp.ofLp_toLp]; field_simp [hc, hμ]; ring
  · change 1 / μ₀ * (-(0 * F.1 x ![e4 x 3, e4 x 0] - (-E 0 / c) * F.1 x ![e4 x 3, e4 x 1] -
      (-E 1 / c) * F.1 x ![e4 x 3, e4 x 2] - (-E 2 / c) * F.1 x ![e4 x 3, e4 x 3]) + _) = _
    rw [form2_self_zero, form2_swap' F x (e4 x 3) (e4 x 2), ← hB0, ← hB1, cross3_apply]
    simp [WithLp.ofLp_toLp]; field_simp [hc, hμ]; ring

end MinkowskiStressEnergy

/-! ### 3. Electromagnetic Divergence Identity and Total Conservation -/

section DivergenceConservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private theorem contMDiff_emFieldNormSq (F : SmoothForm I M ℝ 2) :
    ContMDiff I 𝓘(ℝ) ∞ (emFieldNormSq g F) := by
  have hsq : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y ((emFieldOp g F y).comp (emFieldOp g F y))) :=
    (contMDiff_emFieldOp g F).clm_bundle_comp (contMDiff_emFieldOp g F)
  have hfun : emFieldNormSq g F = fun y ↦
      -LinearMap.trace ℝ (TangentSpace I y)
        ((emFieldOp g F y).comp (emFieldOp g F y)).toLinearMap :=
    funext (emFieldNormSq_eq_neg_trace_sq g F)
  rw [hfun]
  exact (contMDiff_trace_endo hsq).neg

private theorem derivBilinearTensor_emFieldBilin_antisymm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (F : SmoothForm I M ℝ 2) (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor (emFieldBilin F) x v w u =
      -cov.derivBilinearTensor (emFieldBilin F) x w v u := by
  have hFdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ emFieldBilin F y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    have hfun : (fun y ↦ emFieldBilin F y (σ y) (τ y)) =
        fun y ↦ g y (emFieldOp g F y (σ y)) (τ y) := by
      funext y; rw [emFieldBilin_apply, apply_emFieldOp_apply]
    rw [hfun]
    exact g.mdifferentiableAt_apply
      (((contMDiff_emFieldOp g F).mdifferentiableAt (by simp)).clm_bundle_apply hσ) hτ
  have hskew (y : M) (a b : TangentSpace I y) :
      emFieldBilin F y a b = -emFieldBilin F y b a := by
    rw [emFieldBilin_apply, emFieldBilin_apply, ← apply_emFieldOp_apply g,
      ← apply_emFieldOp_apply g, emFieldOp_skew, g.apply_comm]
  have hpair : (fun y ↦ emFieldBilin F y (FiberBundle.extend E v y)
        (FiberBundle.extend E w y)) =
      fun y ↦ -emFieldBilin F y (FiberBundle.extend E w y)
        (FiberBundle.extend E v y) := funext fun y ↦ hskew y _ _
  rw [cov.derivBilinearTensor_apply_eq_extend hFdiff,
    cov.derivBilinearTensor_apply_eq_extend hFdiff, hpair, mvfderiv_fun_neg,
    neg_apply, hskew x (cov (FiberBundle.extend E v) x u) w,
    hskew x v (cov (FiberBundle.extend E w) x u)]
  ring

private theorem derivBilinearTensor_emFieldBilin_cyclic
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (ht : cov.torsion = 0) (F : SmoothForm I M ℝ 2) (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor (emFieldBilin F) x v w u +
      cov.derivBilinearTensor (emFieldBilin F) x w u v +
      cov.derivBilinearTensor (emFieldBilin F) x u v w =
      mextDeriv F.1 x ![u, v, w] := by
  let U := FiberBundle.extend E u
  let V := FiberBundle.extend E v
  let W := FiberBundle.extend E w
  have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have hFdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ emFieldBilin F y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    have hfun : (fun y ↦ emFieldBilin F y (σ y) (τ y)) =
        fun y ↦ g y (emFieldOp g F y (σ y)) (τ y) := by
      funext y; rw [emFieldBilin_apply, apply_emFieldOp_apply]
    rw [hfun]
    exact g.mdifferentiableAt_apply
      (((contMDiff_emFieldOp g F).mdifferentiableAt (by simp)).clm_bundle_apply hσ) hτ
  have hskew (a b : TangentSpace I x) : F.1 x ![a, b] = -F.1 x ![b, a] := by
    rw [← apply_emFieldOp_apply g, ← apply_emFieldOp_apply g, emFieldOp_skew, g.apply_comm]
  have hd := SmoothForm.mextDeriv_apply_two (φ := F) hU hV hW
  have htUV := (cov.torsion_eq_zero_iff.1 ht) hU hV
  have htUW := (cov.torsion_eq_zero_iff.1 ht) hU hW
  have htVW := (cov.torsion_eq_zero_iff.1 ht) hV hW
  have h1 := cov.derivBilinearTensor_apply hFdiff hV hW (U x)
  have h2 := cov.derivBilinearTensor_apply hFdiff hW hU (V x)
  have h3 := cov.derivBilinearTensor_apply hFdiff hU hV (W x)
  have hWU : (fun y ↦ emFieldBilin F y (W y) (U y)) = fun y ↦ -F.1 y ![U y, W y] := by
    funext y
    rw [emFieldBilin_apply, ← apply_emFieldOp_apply g, ← apply_emFieldOp_apply g,
      emFieldOp_skew, g.apply_comm]
  have hVW' : (fun y ↦ emFieldBilin F y (V y) (W y)) = fun y ↦ F.1 y ![V y, W y] :=
    funext fun y ↦ emFieldBilin_apply F y _ _
  have hUV' : (fun y ↦ emFieldBilin F y (U y) (V y)) = fun y ↦ F.1 y ![U y, V y] :=
    funext fun y ↦ emFieldBilin_apply F y _ _
  simp only [U, V, W, FiberBundle.extend_apply_self] at hd htUV htUW htVW h1 h2 h3
  rw [hVW'] at h1; rw [hWU, mvfderiv_fun_neg, neg_apply] at h2; rw [hUV'] at h3
  rw [hd, ← htUV, ← htUW, ← htVW, h1, h2, h3]
  have hlinL (a b c : TangentSpace I x) : F.1 x ![a - b, c] = F.1 x ![a, c] - F.1 x ![b, c] := by
    rw [← apply_emFieldOp_apply g, ← apply_emFieldOp_apply g, ← apply_emFieldOp_apply g,
      map_sub, map_sub, sub_apply]
  simp only [emFieldBilin_apply, hlinL]
  rw [hskew (cov W x u) v, hskew (cov V x w) u, hskew (cov U x v) w,
    hskew (cov W x v) u, hskew (cov U x w) v, hskew (cov V x u) w]
  ring

private def emStressEnergyOp (μ₀ : ℝ) (F : SmoothForm I M ℝ 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (1 / μ₀) • ((emFieldOp g F x).comp (emFieldOp g F x) +
    ((1 / 4 : ℝ) * emFieldNormSq g F x) • ContinuousLinearMap.id ℝ (TangentSpace I x))

private theorem emStressEnergy_eq_apply_op (μ₀ : ℝ) (F : SmoothForm I M ℝ 2)
    (x : M) (u v : TangentSpace I x) :
    emStressEnergy g F μ₀ x u v = g x (emStressEnergyOp g μ₀ F x u) v := by
  simp only [emStressEnergy_apply, emStressEnergyOp, smul_apply,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, map_add, smul_eq_mul,
    emFieldOp_skew g F x (emFieldOp g F x u) v]
  ring

private theorem mdifferentiableAt_emStressEnergyOp (μ₀ : ℝ) (F : SmoothForm I M ℝ 2) (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (emStressEnergyOp g μ₀ F y)) x := by
  have hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (emFieldOp g F y)) x :=
    (contMDiff_emFieldOp g F).mdifferentiableAt (by simp)
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hId_on : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
          (ContinuousLinearMap.id ℝ (TangentSpace I y)))
      e.baseSet := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (J := I) (I := I) (n := ∞) b
      (e := e) (e' := e) (f := id) contMDiffOn_id (fun y hy ↦ ⟨hy, hy⟩) fun j ↦ ?_
    simpa using e.contMDiffOn_localFrame_baseSet ∞ b j
  have hId :=
    ((hId_on x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφ : MDiffAt (fun y ↦ (1 / 4 : ℝ) * emFieldNormSq g F y) x :=
    (contMDiff_const.mul (contMDiff_emFieldNormSq g F)).mdifferentiableAt (by simp)
  have hsum := mdifferentiableAt_add_section (hA.clm_bundle_comp hA) (hφ.smul_section hId)
  exact (mdifferentiableAt_const (c := (1 / μ₀ : ℝ))).smul_section hsum

/-- **Electromagnetic divergence identity**: for any smooth closed 2-form `F`
(`mextDerivₗ I 2 F = 0`) on a smooth pseudo-Riemannian manifold `(M, g)`,
`(div T_em)(z) = -(1 / μ₀) (div F)(F_op z)`. -/
theorem divBilin_emStressEnergy_eq (μ₀ : ℝ) (F : SmoothForm I M ℝ 2)
    (hF : mextDerivₗ I 2 F = 0) (x : M) (z : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection (emStressEnergy g F μ₀) x z =
      -(1 / μ₀) *
        g.divBilin g.leviCivitaConnection (emFieldBilin F) x (emFieldOp g F x z) := by
  let cov := g.leviCivitaConnection
  have hlc : g.IsLeviCivitaConnection cov := g.isLeviCivitaConnection_leviCivitaConnection
  have hcompat : g.IsMetricCompatible cov := hlc.isMetricCompatible
  have hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (emFieldOp g F y)) x :=
    (contMDiff_emFieldOp g F).mdifferentiableAt (by simp)
  have hA2 : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        ((emFieldOp g F y).comp (emFieldOp g F y))) x :=
    hA.clm_bundle_comp hA
  let e := trivializationAt E (TangentSpace I) x
  let b0 := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hId_on : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
          (ContinuousLinearMap.id ℝ (TangentSpace I y)))
      e.baseSet := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (J := I) (I := I) (n := ∞) b0
      (e := e) (e' := e) (f := id) contMDiffOn_id (fun y hy ↦ ⟨hy, hy⟩) fun j ↦ ?_
    simpa using e.contMDiffOn_localFrame_baseSet ∞ b0 j
  have hId :=
    ((hId_on x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφ : MDiffAt (fun y ↦ (1 / 4 : ℝ) * emFieldNormSq g F y) x :=
    (contMDiff_const.mul (contMDiff_emFieldNormSq g F)).mdifferentiableAt (by simp)
  have hQ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (emStressEnergyOp g μ₀ F y)) x :=
    mdifferentiableAt_emStressEnergyOp g μ₀ F x
  have hhomQ (u v : TangentSpace I x) :
      cov.hom cov (emStressEnergyOp g μ₀ F) x u v =
        (1 / μ₀) • (cov.hom cov (emFieldOp g F) x u (emFieldOp g F x v) +
          emFieldOp g F x (cov.hom cov (emFieldOp g F) x u v) +
          mvfderiv I (fun y ↦ (1 / 4 : ℝ) * emFieldNormSq g F y) x u • v) := by
    have hsm1 := (cov.hom cov).isCovariantDerivativeOnUniv.leibniz
      (mdifferentiableAt_add_section hA2 (hφ.smul_section hId))
      (mdifferentiableAt_const (c := (1 / μ₀ : ℝ))) (mem_univ x)
    have hadd := (cov.hom cov).isCovariantDerivativeOnUniv.add hA2 (hφ.smul_section hId)
      (mem_univ x)
    have hsm2 := (cov.hom cov).isCovariantDerivativeOnUniv.leibniz hId hφ (mem_univ x)
    have hcon := congrArg (fun L ↦ L u v) hsm1
    change cov.hom cov (emStressEnergyOp g μ₀ F) x u v = _ at hcon
    rw [hcon]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
      zero_apply, zero_smul, add_zero]
    congr 1
    have hcon2 := congrArg (fun L ↦ L u v) hadd
    have hcon3 := congrArg (fun L ↦ L u v) hsm2
    rw [hcon2]
    simp only [add_apply, cov.hom_comp cov cov hA hA u, ContinuousLinearMap.comp_apply]
    rw [hcon3]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, cov.hom_id,
      zero_apply, smul_zero, ContinuousLinearMap.id_apply]
    abel
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hdF_eq (u v w : TangentSpace I x) :
      g x (cov.hom cov (emFieldOp g F) x u v) w =
        cov.derivBilinearTensor (emFieldBilin F) x v w u :=
    (hcompat.derivBilinearTensor_eq_apply_hom hA
      (fun y a b ↦ by rw [emFieldBilin_apply, apply_emFieldOp_apply]) u v w).symm
  have hAb (i : Fin (Module.finrank ℝ E)) :
      emFieldOp g F x (b i) = ∑ j, F.1 x ![b i, b j] • d j := by
    conv_lhs => rw [eq_sum_dualBasis_smul g x b (emFieldOp g F x (b i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [apply_emFieldOp_apply]
    rfl
  have hphi_deriv (u : TangentSpace I x) :
      mvfderiv I (fun y ↦ (1 / 4 : ℝ) * emFieldNormSq g F y) x u =
        -(1 / 2 : ℝ) * ∑ i, ∑ j, F.1 x ![b i, b j] *
          cov.derivBilinearTensor (emFieldBilin F) x (d j) (d i) u := by
    have hfun : (fun y ↦ (1 / 4 : ℝ) * emFieldNormSq g F y) =
        fun y ↦ -(1 / 4 : ℝ) * LinearMap.trace ℝ (TangentSpace I y)
          ((emFieldOp g F y).comp (emFieldOp g F y)).toLinearMap := by
      funext y; rw [emFieldNormSq_eq_neg_trace_sq]; ring
    have htr_diff : MDiffAt (fun y ↦ LinearMap.trace ℝ (TangentSpace I y)
        ((emFieldOp g F y).comp (emFieldOp g F y)).toLinearMap) x :=
      (contMDiff_trace_endo
        ((contMDiff_emFieldOp g F).clm_bundle_comp (contMDiff_emFieldOp g F))).mdifferentiableAt
        (by simp)
    rw [hfun, mvfderiv_fun_mul (mdifferentiableAt_const (c := -(1 / 4 : ℝ))) htr_diff,
      add_apply, smul_apply, smul_apply, mvfderiv_const, zero_apply, smul_zero, add_zero,
      smul_eq_mul, cov.mvfderiv_trace_eq_trace_hom hA2 u, cov.hom_comp cov cov hA hA u]
    have htr_eq : LinearMap.trace ℝ (TangentSpace I x)
          ((cov.hom cov (emFieldOp g F) x u).comp (emFieldOp g F x) +
            (emFieldOp g F x).comp (cov.hom cov (emFieldOp g F) x u)).toLinearMap =
        2 * LinearMap.trace ℝ (TangentSpace I x)
          ((cov.hom cov (emFieldOp g F) x u).comp (emFieldOp g F x)).toLinearMap := by
      rw [ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_comp,
        ContinuousLinearMap.toLinearMap_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
        LinearMap.trace_mul_comm]
      ring
    rw [htr_eq]
    have htr_sum : LinearMap.trace ℝ (TangentSpace I x)
          ((cov.hom cov (emFieldOp g F) x u).comp (emFieldOp g F x)).toLinearMap =
        ∑ i, ∑ j, F.1 x ![b i, b j] *
          cov.derivBilinearTensor (emFieldBilin F) x (d j) (d i) u := by
      rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change g x (cov.hom cov (emFieldOp g F) x u (emFieldOp g F x (b i))) (d i) = _
      rw [hdF_eq, hAb i, map_sum, sum_apply, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_smul, smul_apply, smul_eq_mul]
    rw [htr_sum]; ring
  have hterm1 : ∑ i, g x (cov.hom cov (emFieldOp g F) x (d i) (emFieldOp g F x (b i))) z =
      (1 / 2 : ℝ) * ∑ i, ∑ j, F.1 x ![b i, b j] *
        cov.derivBilinearTensor (emFieldBilin F) x (d j) (d i) z := by
    have hS : ∑ i, g x (cov.hom cov (emFieldOp g F) x (d i) (emFieldOp g F x (b i))) z =
        ∑ i, ∑ j, F.1 x ![b i, b j] *
          cov.derivBilinearTensor (emFieldBilin F) x (d j) z (d i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdF_eq, hAb i, map_sum, sum_apply, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hS]
    have hswap : ∑ i, ∑ j, F.1 x ![b i, b j] *
          cov.derivBilinearTensor (emFieldBilin F) x (d j) z (d i) =
        ∑ i, ∑ j, F.1 x ![b i, b j] *
          cov.derivBilinearTensor (emFieldBilin F) x z (d i) (d j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hFswap : F.1 x ![b j, b i] = -F.1 x ![b i, b j] := by
        rw [← apply_emFieldOp_apply g, ← apply_emFieldOp_apply g, emFieldOp_skew, g.apply_comm]
      rw [hFswap, derivBilinearTensor_emFieldBilin_antisymm g cov F x (d j) (d i) z]
      ring
    have hbianchi (i j : Fin (Module.finrank ℝ E)) :
        cov.derivBilinearTensor (emFieldBilin F) x (d j) z (d i) +
          cov.derivBilinearTensor (emFieldBilin F) x z (d i) (d j) =
          cov.derivBilinearTensor (emFieldBilin F) x (d j) (d i) z := by
      have hcyc := derivBilinearTensor_emFieldBilin_cyclic g hlc.torsion F x (d i) (d j) z
      have hzero : mextDeriv F.1 x ![d i, d j, z] = 0 := by
        have h0 := congrArg (fun φ : SmoothForm I M ℝ 3 ↦ φ.1 x ![d i, d j, z]) hF
        simpa [mextDerivₗ_apply] using h0
      rw [hzero] at hcyc
      have hanti := derivBilinearTensor_emFieldBilin_antisymm g cov F x z (d i) (d j)
      linarith
    have h2S : 2 * ∑ i, ∑ j, F.1 x ![b i, b j] *
          cov.derivBilinearTensor (emFieldBilin F) x (d j) z (d i) =
        ∑ i, ∑ j, F.1 x ![b i, b j] *
          cov.derivBilinearTensor (emFieldBilin F) x (d j) (d i) z := by
      calc
        2 * ∑ i, ∑ j, F.1 x ![b i, b j] *
              cov.derivBilinearTensor (emFieldBilin F) x (d j) z (d i)
          = (∑ i, ∑ j, F.1 x ![b i, b j] *
              cov.derivBilinearTensor (emFieldBilin F) x (d j) z (d i)) +
            (∑ i, ∑ j, F.1 x ![b i, b j] *
              cov.derivBilinearTensor (emFieldBilin F) x z (d i) (d j)) := by
              rw [two_mul, ← hswap]
        _ = ∑ i, ∑ j, F.1 x ![b i, b j] *
              (cov.derivBilinearTensor (emFieldBilin F) x (d j) z (d i) +
                cov.derivBilinearTensor (emFieldBilin F) x z (d i) (d j)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i, ∑ j, F.1 x ![b i, b j] *
              cov.derivBilinearTensor (emFieldBilin F) x (d j) (d i) z := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hbianchi i j]
    linarith
  have hterm2 : ∑ i, g x (emFieldOp g F x (cov.hom cov (emFieldOp g F) x (d i) (b i))) z =
      -g.divBilin cov (emFieldBilin F) x (emFieldOp g F x z) := by
    rw [g.divBilin_eq_sum_dualBasis cov (emFieldBilin F) x b (emFieldOp g F x z),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [emFieldOp_skew, hdF_eq (d i) (b i) (emFieldOp g F x z)]
  have hterm3 : ∑ i, mvfderiv I (fun y ↦ (1 / 4 : ℝ) * emFieldNormSq g F y) x (d i) *
        g x (b i) z =
      mvfderiv I (fun y ↦ (1 / 4 : ℝ) * emFieldNormSq g F y) x z := by
    have hz : z = ∑ i, g x (b i) z • d i := by
      conv_lhs => rw [eq_sum_dualBasis_smul g x b z]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [g.apply_comm]; rfl
    conv_rhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [g.divBilin_eq_sum_dualBasis cov (emStressEnergy g F μ₀) x b z]
  have hstep : ∑ i, cov.derivBilinearTensor (emStressEnergy g F μ₀) x (b i) z (d i) =
      (1 / μ₀) * ((∑ i, g x (cov.hom cov (emFieldOp g F) x (d i) (emFieldOp g F x (b i))) z) +
        (∑ i, g x (emFieldOp g F x (cov.hom cov (emFieldOp g F) x (d i) (b i))) z) +
        (∑ i, mvfderiv I (fun y ↦ (1 / 4 : ℝ) * emFieldNormSq g F y) x (d i) * g x (b i) z)) := by
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcompat.derivBilinearTensor_eq_apply_hom hQ (emStressEnergy_eq_apply_op g μ₀ F),
      hhomQ (d i) (b i)]
    simp only [map_smul, map_add, smul_apply, add_apply, smul_eq_mul]
    ring
  rw [hstep, hterm1, hterm2, hterm3, hphi_deriv z]
  ring

/-- **Vacuum Maxwell stress-energy conservation**: a smooth 2-form satisfying both homogeneous
(`dF = 0`) and source-free inhomogeneous (`div F = 0`) Maxwell equations has divergence-free
stress-energy tensor `div T_em = 0`. -/
theorem divBilin_emStressEnergy_eq_zero (μ₀ : ℝ) (F : SmoothForm I M ℝ 2)
    (hF : mextDerivₗ I 2 F = 0) (x : M)
    (hdivF : g.divBilin g.leviCivitaConnection (emFieldBilin F) x = 0) :
    g.divBilin g.leviCivitaConnection (emStressEnergy g F μ₀) x = 0 := by
  ext z
  rw [divBilin_emStressEnergy_eq g μ₀ F hF x z, hdivF, LinearMap.zero_apply, mul_zero]
  rfl

/-- **Lorentz force density identity**: under the inhomogeneous Maxwell equation
`(div F)(w) = -μ₀ g(J, w)` and `dF = 0`, `(div T_em)(z) = F(z, J)`. -/
theorem divBilin_emStressEnergy_of_maxwell {μ₀ : ℝ} (hμ : μ₀ ≠ 0) (F : SmoothForm I M ℝ 2)
    (hF : mextDerivₗ I 2 F = 0) (J : Π x : M, TangentSpace I x) (x : M)
    (hMax : ∀ w : TangentSpace I x,
      g.divBilin g.leviCivitaConnection (emFieldBilin F) x w = -μ₀ * g x (J x) w)
    (z : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection (emStressEnergy g F μ₀) x z = F.1 x ![z, J x] := by
  rw [divBilin_emStressEnergy_eq g μ₀ F hF x z, hMax (emFieldOp g F x z), g.apply_comm x (J x),
    apply_emFieldOp_apply]
  field_simp

/-- Total matter-plus-electromagnetic stress-energy tensor `T_total = T_matter + T_em`. -/
def totalStressEnergy
    (T_matter : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (μ₀ : ℝ) (F : SmoothForm I M ℝ 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  T_matter x + emStressEnergy g F μ₀ x

theorem totalStressEnergy_def
    (T_matter : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (μ₀ : ℝ) (F : SmoothForm I M ℝ 2) (x : M) :
    totalStressEnergy g T_matter μ₀ F x = T_matter x + emStressEnergy g F μ₀ x := by rfl

@[simp, grind =]
theorem totalStressEnergy_apply
    (T_matter : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (μ₀ : ℝ) (F : SmoothForm I M ℝ 2) (x : M) (u v : TangentSpace I x) :
    totalStressEnergy g T_matter μ₀ F x u v =
      T_matter x u v + emStressEnergy g F μ₀ x u v := by rfl

theorem totalStressEnergy_symm
    {T_matter : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hTsym : ∀ x u v, T_matter x u v = T_matter x v u)
    (μ₀ : ℝ) (F : SmoothForm I M ℝ 2) (x : M) (u v : TangentSpace I x) :
    totalStressEnergy g T_matter μ₀ F x u v = totalStressEnergy g T_matter μ₀ F x v u := by
  rw [totalStressEnergy_apply, totalStressEnergy_apply, hTsym, emStressEnergy_symm]

private theorem mdifferentiableAt_emStressEnergy_apply (μ₀ : ℝ) (F : SmoothForm I M ℝ 2) (x : M) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ emStressEnergy g F μ₀ y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
  have hfun : (fun y ↦ emStressEnergy g F μ₀ y (σ y) (τ y)) =
      fun y ↦ g y (emStressEnergyOp g μ₀ F y (σ y)) (τ y) :=
    funext fun y ↦ emStressEnergy_eq_apply_op g μ₀ F y (σ y) (τ y)
  rw [hfun]
  exact g.mdifferentiableAt_apply
    ((mdifferentiableAt_emStressEnergyOp g μ₀ F x).clm_bundle_apply hσ) hτ

/-- Additivity of `divBilin` for `totalStressEnergy = T_matter + T_em`. -/
theorem divBilin_totalStressEnergy_eq
    {T_matter : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (μ₀ : ℝ) (F : SmoothForm I M ℝ 2) (x : M)
    (hT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T_matter y (σ y) (τ y)) x)
    (z : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection (totalStressEnergy g T_matter μ₀ F) x z =
      g.divBilin g.leviCivitaConnection T_matter x z +
        g.divBilin g.leviCivitaConnection (emStressEnergy g F μ₀) x z := by
  let cov := g.leviCivitaConnection
  have hEm := mdifferentiableAt_emStressEnergy_apply g μ₀ F x
  have hTot : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ totalStressEnergy g T_matter μ₀ F y (σ y) (τ y)) x := fun σ τ hσ hτ ↦
    (hT hσ hτ).add (hEm hσ hτ)
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [g.divBilin_eq_sum_dualBasis cov _ x b z, g.divBilin_eq_sum_dualBasis cov _ x b z,
    g.divBilin_eq_sum_dualBasis cov _ x b z, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cov.derivBilinearTensor_apply_eq_extend hTot, cov.derivBilinearTensor_apply_eq_extend hT,
    cov.derivBilinearTensor_apply_eq_extend hEm]
  have hsum_fn : (fun y ↦ totalStressEnergy g T_matter μ₀ F y
        (FiberBundle.extend E (b i) y) (FiberBundle.extend E z y)) =
      fun y ↦ T_matter y (FiberBundle.extend E (b i) y) (FiberBundle.extend E z y) +
        emStressEnergy g F μ₀ y (FiberBundle.extend E (b i) y) (FiberBundle.extend E z y) :=
    funext fun y ↦ totalStressEnergy_apply g T_matter μ₀ F y _ _
  rw [hsum_fn, mvfderiv_fun_add
    (hT (FiberBundle.mdifferentiableAt_extend I E (b i))
      (FiberBundle.mdifferentiableAt_extend I E z))
    (hEm (FiberBundle.mdifferentiableAt_extend I E (b i))
      (FiberBundle.mdifferentiableAt_extend I E z)),
    add_apply, totalStressEnergy_apply, totalStressEnergy_apply]
  ring

/-- Total stress-energy conservation `div T_total = 0` holds iff `div T_matter + div T_em = 0`. -/
theorem divBilin_totalStressEnergy_eq_zero_iff
    {T_matter : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (μ₀ : ℝ) (F : SmoothForm I M ℝ 2) (x : M)
    (hT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T_matter y (σ y) (τ y)) x) :
    g.divBilin g.leviCivitaConnection (totalStressEnergy g T_matter μ₀ F) x = 0 ↔
      ∀ z : TangentSpace I x,
        g.divBilin g.leviCivitaConnection T_matter x z +
          g.divBilin g.leviCivitaConnection (emStressEnergy g F μ₀) x z = 0 := by
  constructor
  · intro h z
    have hz := congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ ↦ L z) h
    simpa only [divBilin_totalStressEnergy_eq g μ₀ F x hT z, LinearMap.zero_apply] using hz
  · intro h
    ext z
    rw [divBilin_totalStressEnergy_eq g μ₀ F x hT z, h z, LinearMap.zero_apply]

/-- Coupled matter-field conservation `div T_total = 0` under Maxwell's equations with source `J`
is equivalent to the relativistic Lorentz force balance `(div T_matter)(z) = F(J, z)`. -/
theorem divBilin_totalStressEnergy_eq_zero_iff_lorentzForce
    {T_matter : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {μ₀ : ℝ} (hμ : μ₀ ≠ 0) (F : SmoothForm I M ℝ 2) (hF : mextDerivₗ I 2 F = 0)
    (J : Π x : M, TangentSpace I x) (x : M)
    (hT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T_matter y (σ y) (τ y)) x)
    (hMax : ∀ w : TangentSpace I x,
      g.divBilin g.leviCivitaConnection (emFieldBilin F) x w = -μ₀ * g x (J x) w) :
    g.divBilin g.leviCivitaConnection (totalStressEnergy g T_matter μ₀ F) x = 0 ↔
      ∀ z : TangentSpace I x,
        g.divBilin g.leviCivitaConnection T_matter x z = F.1 x ![J x, z] := by
  rw [divBilin_totalStressEnergy_eq_zero_iff g μ₀ F x hT]
  refine forall_congr' fun z ↦ ?_
  rw [divBilin_emStressEnergy_of_maxwell g hμ F hF J x hMax z]
  have hskew : F.1 x ![z, J x] = -F.1 x ![J x, z] := by
    rw [← apply_emFieldOp_apply g, ← apply_emFieldOp_apply g, emFieldOp_skew, g.apply_comm]
  rw [hskew]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end DivergenceConservation

end Papers.arxiv_2610_38128

end
