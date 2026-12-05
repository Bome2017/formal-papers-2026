module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Papers.arxiv_2606_26065.Defs

import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry

/-!
# Schatten Ideal Properties, Finite Compression, and Bessel Transfer for Four Flattenings

Formalizes Section 2.1 (`\label{lem:operator-ideal}`, `\eqref{eq:Schatten-interp}`,
`\eqref{eq:ideal-two-sided}`,
`\eqref{eq:bessel}`) of `arXiv:2606.26065` ("Localized Centered Second-Chaos Operators"):

1. **Hilbert-tensor functoriality, unitary regrouping, and tensor Hilbert bases:**
   `hilbertTensorMap`, `hilbertTensorComm`, and `hilbertBasisTensor`.
2. **Schatten ideal interpolation and invariance:**
   interpolation `‖T‖_{𝔖_r} ≤ ‖T‖_{\mathrm{op}}^{1 - 2/r} ‖T‖_{𝔖_2}^{2/r}` (`2 ≤ r`),
   two-sided ideal bound `‖A T B‖_{𝔖_r} ≤ ‖A‖ ‖T‖_{𝔖_r} ‖B‖`, Hilbert--Schmidt norm equality
   across `F₁, F₂, F₃, F₄`, and unimodular multiplier invariance on `L²(μ)`.
3. **Finite compression:**
   strong compression convergence `‖P_m T Q_m - T‖_{𝔖_r} → 0` and `‖F_{j,m} - F_j‖_{𝔖_r} → 0`.
4. **Covariance / Bessel transfer:**
   factorization under `H̃(ã, b̃, c, e) = H(U₁ ã, U₂ b̃, c, e)` and the transfer bound
   `max_j ‖F̃_j‖_{𝔖_r} ≤ ‖U₁‖ ‖U₂‖ max_j ‖F_j‖_{𝔖_r}` (`2 ≤ r ≤ ∞`).

## Main declarations

* `Papers.arxiv_2606_26065.hilbertTensorMap`, `Papers.arxiv_2606_26065.hilbertTensorComm`,
  `Papers.arxiv_2606_26065.hilbertBasisTensor`.
* `Papers.arxiv_2606_26065.schatten_gauge_rpow_le_opNorm_mul_hilbertSchmidt`,
  `Papers.arxiv_2606_26065.schatten_gauge_comp_comp_le`,
  `Papers.arxiv_2606_26065.hilbertSchmidtNorm_flattening_invariant`,
  `Papers.arxiv_2606_26065.mulUnimodularLp2`,
  `Papers.arxiv_2606_26065.schatten_gauge_unimodular_mul_eq`.
* `Papers.arxiv_2606_26065.tendsto_schatten_comp_proj_sub_zero`,
  `Papers.arxiv_2606_26065.fourLinearFormCompression`,
  `Papers.arxiv_2606_26065.tendsto_flattening_finiteCompression`.
* `Papers.arxiv_2606_26065.pullbackLeft`,
  `Papers.arxiv_2606_26065.maxFlatteningSchattenNorm`,
  `Papers.arxiv_2606_26065.maxFlatteningOpNorm`,
  `Papers.arxiv_2606_26065.max_schatten_flattening_pullback_le`,
  `Papers.arxiv_2606_26065.max_opNorm_flattening_pullback_le`.

## Source correspondence

Formalizes Section 2.1 (`\label{lem:operator-ideal}`, `\eqref{eq:Schatten-interp}`,
`\eqref{eq:ideal-two-sided}`,
`\eqref{eq:bessel}`) of `zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace TensorProduct Topology
open Filter MeasureTheory TauCeti TauCeti.OperatorIdealFamily UniformSpace

namespace Papers.arxiv_2606_26065

/-! ### 1. Hilbert-Tensor Functoriality, Unitary Regroupings, and Tensor Bases -/

section HilbertTensorAPI

variable {U V W U₁ U₂ V₁ V₂ : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup U₁] [InnerProductSpace ℝ U₁]
  [NormedAddCommGroup U₂] [InnerProductSpace ℝ U₂]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]

/-- Inner product of two elementary Hilbert tensors `⟪u₁ ⊗₂ v₁, u₂ ⊗₂ v₂⟫ = ⟪u₁, u₂⟫ ⟪v₁, v₂⟫`. -/
@[simp]
lemma inner_pureHilbertTensor (u₁ u₂ : U) (v₁ v₂ : V) :
    ⟪pureHilbertTensor u₁ v₁, pureHilbertTensor u₂ v₂⟫ = ⟪u₁, u₂⟫ * ⟪v₁, v₂⟫ := by
  simp [pureHilbertTensor_def, Completion.inner_coe, TensorProduct.inner_tmul]

/-- Norm of an elementary Hilbert tensor `‖u ⊗₂ v‖ = ‖u‖ ‖v‖`. -/
@[simp]
lemma norm_pureHilbertTensor (u : U) (v : V) :
    ‖pureHilbertTensor u v‖ = ‖u‖ * ‖v‖ := by
  simp [pureHilbertTensor_def, Completion.norm_coe, TensorProduct.norm_tmul]

/-- Two continuous linear maps out of `HilbertTensor U V` agreeing on elementary tensors are
equal. -/
lemma hilbertTensor_ext_pure {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T₁ T₂ : HilbertTensor U V →L[ℝ] Z}
    (h : ∀ (u : U) (v : V), T₁ (pureHilbertTensor u v) = T₂ (pureHilbertTensor u v)) :
    T₁ = T₂ := by
  ext z
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq T₁.continuous T₂.continuous
  | ih x =>
    induction x using TensorProduct.inductionOn with
    | tmul u v => simpa only [pureHilbertTensor_def] using h u v
    | add x y hx hy => simp [Completion.coe_add, map_add, hx, hy]

/-- Two elements of `HilbertTensor U V` with equal inner products against elementary tensors are
equal. -/
lemma hilbertTensor_ext_inner_pure {z₁ z₂ : HilbertTensor U V}
    (h : ∀ (u : U) (v : V), ⟪z₁, pureHilbertTensor u v⟫ = ⟪z₂, pureHilbertTensor u v⟫) :
    z₁ = z₂ := by
  refine ext_inner_right ℝ fun w ↦ ?_
  induction w using Completion.induction_on with
  | hp =>
    exact isClosed_eq (Completion.Continuous.inner continuous_const continuous_id)
      (Completion.Continuous.inner continuous_const continuous_id)
  | ih x =>
    induction x using TensorProduct.inductionOn with
    | tmul u v => simpa only [pureHilbertTensor_def] using h u v
    | add x y hx hy => simp [Completion.coe_add, inner_add_right, hx, hy]

/-- Two continuous linear maps out of `HilbertTensor (HilbertTensor U V) W` agreeing on triple
elementary tensors are equal. -/
lemma hilbertTensor3_ext_pure {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T₁ T₂ : HilbertTensor (HilbertTensor U V) W →L[ℝ] Z}
    (h : ∀ (u : U) (v : V) (w : W),
      T₁ (pureHilbertTensor (pureHilbertTensor u v) w) =
        T₂ (pureHilbertTensor (pureHilbertTensor u v) w)) :
    T₁ = T₂ := by
  refine hilbertTensor_ext_pure fun z w ↦ ?_
  have hcont : Continuous fun y : HilbertTensor U V ↦ pureHilbertTensor y w := by
    have heq : (fun y : HilbertTensor U V ↦ pureHilbertTensor y w) =
        fun y ↦ ((y ⊗ₜ[ℝ] w : HilbertTensor U V ⊗[ℝ] W) : HilbertTensor (HilbertTensor U V) W) :=
      funext fun y ↦ pureHilbertTensor_def y w
    rw [heq]; fun_prop
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (T₁.continuous.comp hcont) (T₂.continuous.comp hcont)
  | ih x =>
    induction x using TensorProduct.inductionOn with
    | tmul u v => simpa only [pureHilbertTensor_def] using h u v w
    | add x y hx hy =>
      rw [pureHilbertTensor_def, Completion.coe_add, TensorProduct.add_tmul,
        Completion.coe_add, map_add, map_add,
        ← pureHilbertTensor_def, ← pureHilbertTensor_def, hx, hy]

/-- Functorial tensor product `A ⊗₂ B : HilbertTensor U₁ V₁ →L[ℝ] HilbertTensor U₂ V₂`. -/
def hilbertTensorMap (A : U₁ →L[ℝ] U₂) (B : V₁ →L[ℝ] V₂) :
    HilbertTensor U₁ V₁ →L[ℝ] HilbertTensor U₂ V₂ :=
  (TensorProduct.mapL A B).completion

/-- Action of `hilbertTensorMap` on elementary tensors. -/
@[simp, grind =]
lemma hilbertTensorMap_pure (A : U₁ →L[ℝ] U₂) (B : V₁ →L[ℝ] V₂) (u : U₁) (v : V₁) :
    hilbertTensorMap A B (pureHilbertTensor u v) = pureHilbertTensor (A u) (B v) := by
  simp [hilbertTensorMap, pureHilbertTensor_def, ContinuousLinearMap.completion_apply_coe]

/-- Operator norm bound `‖A ⊗₂ B‖ ≤ ‖A‖ * ‖B‖`. -/
lemma norm_hilbertTensorMap_le (A : U₁ →L[ℝ] U₂) (B : V₁ →L[ℝ] V₂) :
    ‖hilbertTensorMap A B‖ ≤ ‖A‖ * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_le (hilbertTensorMap A B).continuous.norm (continuous_const.mul continuous_norm)
  | ih x =>
    rw [hilbertTensorMap, ContinuousLinearMap.completion_apply_coe, Completion.norm_coe,
      Completion.norm_coe]
    exact ((TensorProduct.mapL A B).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le A B) (norm_nonneg x))

/-- Identity law for `hilbertTensorMap`. -/
@[simp]
lemma hilbertTensorMap_id_id :
    hilbertTensorMap (ContinuousLinearMap.id ℝ U) (ContinuousLinearMap.id ℝ V) =
      ContinuousLinearMap.id ℝ (HilbertTensor U V) :=
  hilbertTensor_ext_pure fun u v ↦ by simp

/-- Hilbert-space adjoint `(A ⊗₂ B)* = A* ⊗₂ B*` on completed Hilbert tensor products. -/
@[simp]
lemma adjoint_hilbertTensorMap [CompleteSpace U₁] [CompleteSpace V₁]
    [CompleteSpace U₂] [CompleteSpace V₂]
    (A : U₁ →L[ℝ] U₂) (B : V₁ →L[ℝ] V₂) :
    ContinuousLinearMap.adjoint (hilbertTensorMap A B) =
      hilbertTensorMap (ContinuousLinearMap.adjoint A) (ContinuousLinearMap.adjoint B) := by
  refine hilbertTensor_ext_pure fun u₂ v₂ ↦ hilbertTensor_ext_inner_pure fun u₁ v₁ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hilbertTensorMap_pure, hilbertTensorMap_pure,
    inner_pureHilbertTensor, inner_pureHilbertTensor,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

/-- Strong convergence `A_m ⊗₂ B_m → id` from strong convergence of uniformly bounded factors. -/
lemma tendsto_hilbertTensorMap_of_strongTendsto
    {A : ℕ → U →L[ℝ] U} {B : ℕ → V →L[ℝ] V}
    {CA CB : ℝ} (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hA_bdd : ∀ m, ‖A m‖ ≤ CA) (hB_bdd : ∀ m, ‖B m‖ ≤ CB)
    (hA_str : ∀ u : U, Tendsto (fun m ↦ A m u) atTop (𝓝 u))
    (hB_str : ∀ v : V, Tendsto (fun m ↦ B m v) atTop (𝓝 v))
    (z : HilbertTensor U V) :
    Tendsto (fun m ↦ hilbertTensorMap (A m) (B m) z) atTop (𝓝 z) := by
  have h_pure : ∀ (u : U) (v : V),
      Tendsto (fun m ↦ hilbertTensorMap (A m) (B m) (pureHilbertTensor u v))
        atTop (𝓝 (pureHilbertTensor u v)) := by
    intro u v
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hA_str u)).mul_const
        (CB * ‖v‖)).add ((tendsto_iff_norm_sub_tendsto_zero.1 (hB_str v)).const_mul ‖u‖))
    have heq :
        hilbertTensorMap (A m) (B m) (pureHilbertTensor u v) - pureHilbertTensor u v =
          pureHilbertTensor (A m u - u) (B m v) + pureHilbertTensor u (B m v - v) := by
      rw [hilbertTensorMap_pure, pureHilbertTensor_def, pureHilbertTensor_def,
        pureHilbertTensor_def, pureHilbertTensor_def,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub, Completion.coe_sub, Completion.coe_sub]
      abel
    rw [heq]
    calc ‖pureHilbertTensor (A m u - u) (B m v) + pureHilbertTensor u (B m v - v)‖
        ≤ ‖A m u - u‖ * ‖B m v‖ + ‖u‖ * ‖B m v - v‖ := by
          simpa using norm_add_le (pureHilbertTensor (A m u - u) (B m v))
            (pureHilbertTensor u (B m v - v))
      _ ≤ ‖A m u - u‖ * (CB * ‖v‖) + ‖u‖ * ‖B m v - v‖ := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm (B m) v).trans
            (mul_le_mul_of_nonneg_right (hB_bdd m) (norm_nonneg v))
  have h_alg : ∀ x : U ⊗[ℝ] V,
      Tendsto (fun m ↦ hilbertTensorMap (A m) (B m) (x : HilbertTensor U V))
        atTop (𝓝 (x : HilbertTensor U V)) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul u v =>
      rw [← pureHilbertTensor_def]
      exact h_pure u v
    | add x y hx hy => simpa [Completion.coe_add, map_add] using hx.add hy
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := CA * CB + 1
  have hM : 0 < M := by positivity
  have hz_cl : z ∈ closure (Set.range (Completion.coe' : U ⊗[ℝ] V → HilbertTensor U V)) := by
    rw [Completion.denseRange_coe.closure_range]; trivial
  obtain ⟨y, hy_range, hx⟩ := Metric.mem_closure_iff.1 hz_cl (ε / (3 * M)) (by positivity)
  rcases hy_range with ⟨x, rfl⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h_alg x) (ε / 3) (by positivity)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hnorm_op : ‖hilbertTensorMap (A m) (B m)‖ ≤ CA * CB :=
    (norm_hilbertTensorMap_le (A m) (B m)).trans
      (mul_le_mul (hA_bdd m) (hB_bdd m) (norm_nonneg _) hCA)
  calc dist (hilbertTensorMap (A m) (B m) z) z
      ≤ dist (hilbertTensorMap (A m) (B m) z)
          (hilbertTensorMap (A m) (B m) (x : HilbertTensor U V)) +
        dist (hilbertTensorMap (A m) (B m) (x : HilbertTensor U V)) (x : HilbertTensor U V) +
        dist (x : HilbertTensor U V) z := dist_triangle4 _ _ _ _
    _ ≤ (CA * CB) * dist z (x : HilbertTensor U V) +
        dist (hilbertTensorMap (A m) (B m) (x : HilbertTensor U V)) (x : HilbertTensor U V) +
        dist z (x : HilbertTensor U V) := by
          gcongr
          · rw [dist_eq_norm, ← map_sub]
            refine ((hilbertTensorMap (A m) (B m)).le_opNorm _).trans ?_
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _)
          · exact (dist_comm _ z).le
    _ = M * dist z (x : HilbertTensor U V) +
        dist (hilbertTensorMap (A m) (B m) (x : HilbertTensor U V)) (x : HilbertTensor U V) := by
          dsimp [M]; ring
    _ < M * (ε / (3 * M)) + ε / 3 := by gcongr; exact hN m hm
    _ < ε := by
          have : M * (ε / (3 * M)) = ε / 3 := by field_simp [hM.ne']
          linarith

/-- Canonical unitary swap `HilbertTensor U V ≃ₗᵢ[ℝ] HilbertTensor V U`. -/
def hilbertTensorComm : HilbertTensor U V ≃ₗᵢ[ℝ] HilbertTensor V U :=
  let e := TensorProduct.commIsometry ℝ U V
  let fwd : HilbertTensor U V →L[ℝ] HilbertTensor V U :=
    e.toLinearIsometry.toContinuousLinearMap.completion
  let bwd : HilbertTensor V U →L[ℝ] HilbertTensor U V :=
    e.symm.toLinearIsometry.toContinuousLinearMap.completion
  { toFun := fwd
    invFun := bwd
    map_add' := map_add fwd
    map_smul' := map_smul fwd
    left_inv := fun z ↦ by
      induction z using Completion.induction_on with
      | hp => exact isClosed_eq (bwd.continuous.comp fwd.continuous) continuous_id
      | ih x =>
        dsimp only [fwd, bwd]
        rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe]
        simp only [LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply]
    right_inv := fun w ↦ by
      induction w using Completion.induction_on with
      | hp => exact isClosed_eq (fwd.continuous.comp bwd.continuous) continuous_id
      | ih y =>
        dsimp only [fwd, bwd]
        rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe]
        simp only [LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    norm_map' := fun z ↦ by
      induction z using Completion.induction_on with
      | hp => exact isClosed_eq fwd.continuous.norm continuous_norm
      | ih x =>
        change ‖fwd ↑x‖ = ‖(x : HilbertTensor U V)‖
        dsimp only [fwd]
        rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
        simp only [LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map] }

/-- Action of `hilbertTensorComm` on elementary tensors. -/
@[simp, grind =]
lemma hilbertTensorComm_pure (u : U) (v : V) :
    hilbertTensorComm (pureHilbertTensor u v) = pureHilbertTensor v u := by
  simp [hilbertTensorComm, pureHilbertTensor_def, ContinuousLinearMap.completion_apply_coe]

/-- Hilbert basis of `HilbertTensor U V` induced by Hilbert bases of `U` and `V`. -/
def hilbertBasisTensor {ι₁ ι₂ : Type*}
    (bU : HilbertBasis ι₁ ℝ U) (bV : HilbertBasis ι₂ ℝ V) :
    HilbertBasis (ι₁ × ι₂) ℝ (HilbertTensor U V) :=
  HilbertBasis.mk
    (v := fun p : ι₁ × ι₂ ↦ pureHilbertTensor (bU p.1) (bV p.2))
    (by
      classical
      rw [orthonormal_iff_ite]
      intro p q
      rw [inner_pureHilbertTensor]
      by_cases hpq : p = q
      · subst hpq; simp [bU.orthonormal.1, bV.orthonormal.1]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
        have h12 : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
          by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
        rcases h12 with h1 | h2
        · simp [bU.orthonormal.2 h1]
        · simp [bV.orthonormal.2 h2])
    (by
      intro z hz
      clear hz
      let S : Submodule ℝ (HilbertTensor U V) :=
        (Submodule.span ℝ (Set.range fun p : ι₁ × ι₂ ↦
          pureHilbertTensor (bU p.1) (bV p.2))).topologicalClosure
      have hS_closed : IsClosed (S : Set (HilbertTensor U V)) :=
        Submodule.isClosed_topologicalClosure _
      have h_span_span : ∀ u' ∈ Submodule.span ℝ (Set.range bU),
          ∀ v' ∈ Submodule.span ℝ (Set.range bV),
            pureHilbertTensor u' v' ∈ (S : Set (HilbertTensor U V)) := by
        intro u' hu'
        induction hu' using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨i, rfl⟩
          intro v' hv'
          induction hv' using Submodule.span_induction with
          | mem _ h2 =>
            rcases h2 with ⟨j, rfl⟩
            exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i, j), rfl⟩)
          | zero => simp [pureHilbertTensor_def, TensorProduct.tmul_zero]
          | add x y _ _ hx hy =>
            simpa [pureHilbertTensor_def, TensorProduct.tmul_add, Completion.coe_add] using
              S.add_mem hx hy
          | smul c x _ hx =>
            simpa [pureHilbertTensor_def, TensorProduct.tmul_smul, Completion.coe_smul] using
              S.smul_mem c hx
        | zero => intro _ _; simp [pureHilbertTensor_def, TensorProduct.zero_tmul]
        | add x y _ _ hx hy =>
          intro v' hv'
          simpa [pureHilbertTensor_def, TensorProduct.add_tmul, Completion.coe_add] using
            S.add_mem (hx v' hv') (hy v' hv')
        | smul c x _ hx =>
          intro v' hv'
          simpa [pureHilbertTensor_def, TensorProduct.smul_tmul, Completion.coe_smul] using
            S.smul_mem c (hx v' hv')
      have h_pure : ∀ (u : U) (v : V),
          pureHilbertTensor u v ∈ (S : Set (HilbertTensor U V)) := by
        intro u v
        have hv_cl : v ∈ closure (Submodule.span ℝ (Set.range bV) : Set V) := by
          change v ∈ (Submodule.span ℝ (Set.range bV)).topologicalClosure
          rw [bV.dense_span]; trivial
        have hu_cl : u ∈ closure (Submodule.span ℝ (Set.range bU) : Set U) := by
          change u ∈ (Submodule.span ℝ (Set.range bU)).topologicalClosure
          rw [bU.dense_span]; trivial
        have h_all_v : ∀ u' ∈ Submodule.span ℝ (Set.range bU),
            pureHilbertTensor u' v ∈ (S : Set (HilbertTensor U V)) := fun u' hu' ↦ by
          have hc : Continuous fun w : V ↦ pureHilbertTensor u' w := by
            rw [funext fun w ↦ pureHilbertTensor_def u' w]; fun_prop
          exact (hS_closed.preimage hc).closure_subset_iff.2 (h_span_span u' hu') hv_cl
        have hc2 : Continuous fun w : U ↦ pureHilbertTensor w v := by
          rw [funext fun w ↦ pureHilbertTensor_def w v]; fun_prop
        exact (hS_closed.preimage hc2).closure_subset_iff.2 h_all_v hu_cl
      induction z using Completion.induction_on with
      | hp => exact hS_closed
      | ih x =>
        induction x using TensorProduct.inductionOn with
        | tmul u v =>
          rw [← pureHilbertTensor_def]
          exact h_pure u v
        | add x y hx hy => rw [Completion.coe_add]; exact S.add_mem hx hy)

/-- Evaluation of `hilbertBasisTensor` on index pairs `(i, j)`. -/
@[simp, grind =]
lemma hilbertBasisTensor_apply {ι₁ ι₂ : Type*}
    (bU : HilbertBasis ι₁ ℝ U) (bV : HilbertBasis ι₂ ℝ V) (p : ι₁ × ι₂) :
    hilbertBasisTensor bU bV p = pureHilbertTensor (bU p.1) (bV p.2) := by
  rw [hilbertBasisTensor, HilbertBasis.coe_mk]

end HilbertTensorAPI

/-! ### 2. Schatten Ideal Properties, Interpolation, and Unitary Invariance -/

section OperatorIdealLemmas

/-- Each singular value is bounded by the operator norm: `T.singularValue n ≤ ‖T‖`. -/
lemma singularValue_le_opNorm {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : U →L[ℝ] V) (n : ℕ) :
    (T.singularValue n : ℝ) ≤ ‖T‖ := by
  have hle : T.singularValue n ≤ T.singularValue 0 := T.antitone_singularValue (Nat.zero_le n)
  have h0 : T.singularValue 0 = ‖T‖₊ := by simp
  exact_mod_cast hle.trans_eq h0

/-- **Lemma `lem:operator-ideal` (i), `\eqref{eq:Schatten-interp}`:**
`‖T‖_{𝔖_r} ≤ ‖T‖_{\mathrm{op}}^{1 - 2/r} ‖T‖_{𝔖_2}^{2/r}` for `2 ≤ r` and `T.IsHilbertSchmidt`. -/
theorem schatten_gauge_rpow_le_opNorm_mul_hilbertSchmidt {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {r : ℝ} (hr : 2 ≤ r) {T : U →L[ℝ] V} (hT : T.IsHilbertSchmidt) :
    ((schatten ℝ r (by linarith)).gauge T).toReal ≤
      ‖T‖ ^ (1 - 2 / r) * T.hilbertSchmidtNorm ^ (2 / r) := by
  have hr_pos : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr2 : 0 ≤ r - 2 := by linarith
  have hsumm2 : Summable (fun n ↦ (T.singularValue n : ℝ) ^ 2) :=
    (NNReal.summable_coe.2 ((mem_finiteSubmodule_schatten_iff 2 one_le_two T).1
      ((mem_schatten_two_iff_isHilbertSchmidt T).mpr hT))).congr fun n ↦ by
        rw [NNReal.coe_rpow, Real.rpow_two]
  have hterm_le : ∀ n : ℕ,
      (T.singularValue n : ℝ) ^ r ≤ ‖T‖ ^ (r - 2) * (T.singularValue n : ℝ) ^ 2 := by
    intro n
    set s : ℝ := (T.singularValue n : ℝ)
    have hs_le : s ≤ ‖T‖ := singularValue_le_opNorm T n
    rcases eq_or_lt_of_le (NNReal.coe_nonneg (T.singularValue n)) with hs0 | hs_pos
    · simp [s, ← hs0, Real.zero_rpow hr_pos.ne']
    · calc s ^ r = s ^ ((r - 2) + 2) := by ring_nf
        _ = s ^ (r - 2) * s ^ (2 : ℝ) := Real.rpow_add hs_pos (r - 2) 2
        _ ≤ ‖T‖ ^ (r - 2) * s ^ 2 := by rw [Real.rpow_two]; gcongr
  have hsumm_r : Summable (fun n ↦ (T.singularValue n : ℝ) ^ r) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) r) hterm_le
      (hsumm2.mul_left _)
  have htsum_r_le :
      (∑' n, (T.singularValue n : ℝ) ^ r) ≤ ‖T‖ ^ (r - 2) * T.hilbertSchmidtNorm ^ 2 := by
    rw [T.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq, ← tsum_mul_left]
    exact hsumm_r.tsum_le_tsum hterm_le (hsumm2.mul_left _)
  have htsum_r_nn : 0 ≤ ∑' n, (T.singularValue n : ℝ) ^ r :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) r
  have hgauge_eq :
      ((schatten ℝ r hr1).gauge T).toReal = (∑' n, (T.singularValue n : ℝ) ^ r) ^ (1 / r) := by
    rw [gauge_schatten]
    have h_ofReal :
        (∑' n, (T.singularValue n : ℝ≥0∞) ^ r) =
          ENNReal.ofReal (∑' n, (T.singularValue n : ℝ) ^ r) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) r) hsumm_r]
      exact tsum_congr fun n ↦ by
        rw [← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hr_pos.le]
    rw [h_ofReal, ENNReal.ofReal_rpow_of_nonneg htsum_r_nn (one_div_nonneg.mpr hr_pos.le),
      ENNReal.toReal_ofReal (Real.rpow_nonneg htsum_r_nn _)]
  rw [hgauge_eq]
  calc (∑' n, (T.singularValue n : ℝ) ^ r) ^ (1 / r)
      ≤ (‖T‖ ^ (r - 2) * T.hilbertSchmidtNorm ^ 2) ^ (1 / r) :=
        Real.rpow_le_rpow htsum_r_nn htsum_r_le (one_div_nonneg.mpr hr_pos.le)
    _ = (‖T‖ ^ (r - 2)) ^ (1 / r) * (T.hilbertSchmidtNorm ^ 2) ^ (1 / r) :=
        Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
    _ = ‖T‖ ^ ((r - 2) * (1 / r)) * (T.hilbertSchmidtNorm ^ (2 : ℝ)) ^ (1 / r) := by
        rw [← Real.rpow_mul (norm_nonneg _), Real.rpow_two]
    _ = ‖T‖ ^ (1 - 2 / r) * T.hilbertSchmidtNorm ^ (2 / r) := by
        rw [← Real.rpow_mul T.hilbertSchmidtNorm_nonneg]
        congr 2
        · field_simp [hr_pos.ne']
        · ring

/-- **Lemma `lem:operator-ideal` (ii), extended-norm form:**
`‖A ∘L T ∘L B‖_{𝔖_r} ≤ ‖A‖ₑ * ‖T‖_{𝔖_r} * ‖B‖ₑ` in `ℝ≥0∞` across arbitrary universes. -/
theorem gauge_schatten_comp_comp_le {U U' V V' : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [CompleteSpace U']
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
    {r : ℝ} (hr : 1 ≤ r) (A : V →L[ℝ] V') (T : U →L[ℝ] V) (B : U' →L[ℝ] U) :
    (schatten ℝ r hr).gauge (A ∘L T ∘L B) ≤
      ‖A‖ₑ * (schatten ℝ r hr).gauge T * ‖B‖ₑ := by
  simpa [schatten_def] using (SymmetricGauge.lpGauge r hr).opGauge_comp_comp_le A T B

/-- **Lemma `lem:operator-ideal` (ii), `\eqref{eq:ideal-two-sided}`:**
Two-sided Schatten ideal inequality `‖A T B‖_{𝔖_r} ≤ ‖A‖ ‖T‖_{𝔖_r} ‖B‖` for `T ∈ 𝔖_r`. -/
theorem schatten_gauge_comp_comp_le {U U' V V' : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [CompleteSpace U']
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
    {r : ℝ} (hr : 1 ≤ r) (A : V →L[ℝ] V') {T : U →L[ℝ] V}
    (hT : (schatten ℝ r hr).gauge T ≠ ∞) (B : U' →L[ℝ] U) :
    ((schatten ℝ r hr).gauge (A ∘L T ∘L B)).toReal ≤
      ‖A‖ * ((schatten ℝ r hr).gauge T).toReal * ‖B‖ := by
  have hfin : ‖A‖ₑ * (schatten ℝ r hr).gauge T * ‖B‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hT) eNorm_ne_top
  refine (ENNReal.toReal_mono hfin (gauge_schatten_comp_comp_le hr A T B)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]

/-- Unitary / linear-isometric equivalence invariance of the Schatten `r`-gauge. -/
theorem schatten_gauge_comp_linearIsometryEquiv {U U' V V' : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [CompleteSpace U']
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
    {r : ℝ} (hr : 1 ≤ r) (T : U →L[ℝ] V) (e : U' ≃ₗᵢ[ℝ] U) (f : V ≃ₗᵢ[ℝ] V') :
    (schatten ℝ r hr).gauge
        (f.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
          e.toLinearIsometry.toContinuousLinearMap) =
      (schatten ℝ r hr).gauge T := by
  simp [gauge_schatten, ContinuousLinearMap.singularValue_comp_linearIsometryEquiv]

/-- **Lemma `lem:operator-ideal` (iii), tensor regrouping invariance:**
All four oriented flattenings `F₁, F₂, F₃, F₄` of `H` have the exact same Hilbert--Schmidt norm. -/
theorem hilbertSchmidtNorm_flattening_invariant
    {𝒜 ℬ 𝒞 ℰ : Type*}
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
    {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H) :
    F.f1.hilbertSchmidtNorm = F.f2.hilbertSchmidtNorm ∧
      F.f2.hilbertSchmidtNorm = F.f3.hilbertSchmidtNorm ∧
      F.f3.hilbertSchmidtNorm = F.f4.hilbertSchmidtNorm := by
  obtain ⟨ιA, bA, -⟩ := exists_hilbertBasis ℝ 𝒜
  obtain ⟨ιB, bB, -⟩ := exists_hilbertBasis ℝ ℬ
  obtain ⟨ιC, bC, -⟩ := exists_hilbertBasis ℝ 𝒞
  obtain ⟨ιE, bE, -⟩ := exists_hilbertBasis ℝ ℰ
  set S : ℝ≥0∞ :=
    ∑' a, ∑' b, ∑' c, ∑' e, ‖H (bA a) (bB b) (bC c) (bE e)‖ₑ ^ 2
  have hE1 :
      F.f1.hilbertSchmidtEnergy (hilbertBasisTensor (hilbertBasisTensor bA bB) bC) = S := by
    rw [F.f1.hilbertSchmidtEnergy_eq_tsum_tsum
      (hilbertBasisTensor (hilbertBasisTensor bA bB) bC) bE]
    simp_rw [hilbertBasisTensor_apply]
    have h1 :
        (∑' i : (ιA × ιB) × ιC, ∑' j : ιE,
          ‖⟪bE j, F.f1 (pureHilbertTensor (pureHilbertTensor (bA i.1.1) (bB i.1.2))
            (bC i.2))⟫‖ₑ ^ 2) =
        ∑' i : (ιA × ιB) × ιC, ∑' j : ιE,
          ‖H (bA i.1.1) (bB i.1.2) (bC i.2) (bE j)‖ₑ ^ 2 :=
      tsum_congr fun i ↦ tsum_congr fun j ↦ by rw [real_inner_comm, F.inner_f1]
    rw [h1]
    simp_rw [tsum_prod']
    rfl
  have hE2 :
      F.f2.hilbertSchmidtEnergy (hilbertBasisTensor (hilbertBasisTensor bA bB) bE) = S := by
    rw [F.f2.hilbertSchmidtEnergy_eq_tsum_tsum
      (hilbertBasisTensor (hilbertBasisTensor bA bB) bE) bC]
    simp_rw [hilbertBasisTensor_apply]
    have h2 :
        (∑' i : (ιA × ιB) × ιE, ∑' j : ιC,
          ‖⟪bC j, F.f2 (pureHilbertTensor (pureHilbertTensor (bA i.1.1) (bB i.1.2))
            (bE i.2))⟫‖ₑ ^ 2) =
        ∑' i : (ιA × ιB) × ιE, ∑' j : ιC,
          ‖H (bA i.1.1) (bB i.1.2) (bC j) (bE i.2)‖ₑ ^ 2 :=
      tsum_congr fun i ↦ tsum_congr fun j ↦ by rw [real_inner_comm, F.inner_f2]
    rw [h2]
    simp_rw [tsum_prod']
    exact tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_comm
  have hE3 :
      F.f3.hilbertSchmidtEnergy (hilbertBasisTensor bA bC) = S := by
    rw [F.f3.hilbertSchmidtEnergy_eq_tsum_tsum
      (hilbertBasisTensor bA bC) (hilbertBasisTensor bB bE)]
    simp_rw [hilbertBasisTensor_apply]
    have h3 :
        (∑' i : ιA × ιC, ∑' j : ιB × ιE,
          ‖⟪pureHilbertTensor (bB j.1) (bE j.2),
            F.f3 (pureHilbertTensor (bA i.1) (bC i.2))⟫‖ₑ ^ 2) =
        ∑' i : ιA × ιC, ∑' j : ιB × ιE,
          ‖H (bA i.1) (bB j.1) (bC i.2) (bE j.2)‖ₑ ^ 2 :=
      tsum_congr fun i ↦ tsum_congr fun j ↦ by rw [real_inner_comm, F.inner_f3]
    rw [h3]
    simp_rw [tsum_prod']
    exact tsum_congr fun a ↦ tsum_comm
  have hE4 :
      F.f4.hilbertSchmidtEnergy (hilbertBasisTensor bB bC) = S := by
    rw [F.f4.hilbertSchmidtEnergy_eq_tsum_tsum
      (hilbertBasisTensor bB bC) (hilbertBasisTensor bA bE)]
    simp_rw [hilbertBasisTensor_apply]
    have h4 :
        (∑' i : ιB × ιC, ∑' j : ιA × ιE,
          ‖⟪pureHilbertTensor (bA j.1) (bE j.2),
            F.f4 (pureHilbertTensor (bB i.1) (bC i.2))⟫‖ₑ ^ 2) =
        ∑' i : ιB × ιC, ∑' j : ιA × ιE,
          ‖H (bA j.1) (bB i.1) (bC i.2) (bE j.2)‖ₑ ^ 2 :=
      tsum_congr fun i ↦ tsum_congr fun j ↦ by rw [real_inner_comm, F.inner_f4]
    rw [h4]
    simp_rw [tsum_prod']
    have h4' :
        (∑' b : ιB, ∑' c : ιC, ∑' a : ιA, ∑' e : ιE,
          ‖H (bA a) (bB b) (bC c) (bE e)‖ₑ ^ 2) =
        ∑' b : ιB, ∑' a : ιA, ∑' c : ιC, ∑' e : ιE,
          ‖H (bA a) (bB b) (bC c) (bE e)‖ₑ ^ 2 :=
      tsum_congr fun b ↦ tsum_comm
    rw [h4', tsum_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [F.f1.hilbertSchmidtNorm_eq_sqrt _, F.f2.hilbertSchmidtNorm_eq_sqrt _, hE1, hE2]
  · rw [F.f2.hilbertSchmidtNorm_eq_sqrt _, F.f3.hilbertSchmidtNorm_eq_sqrt _, hE2, hE3]
  · rw [F.f3.hilbertSchmidtNorm_eq_sqrt _, F.f4.hilbertSchmidtNorm_eq_sqrt _, hE3, hE4]

private lemma eLpNorm_mul_unimodular_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} (hφm : AEStronglyMeasurable φ μ) (hφ1 : ∀ᵐ x ∂μ, |φ x| = 1) (f : Lp ℝ 2 μ) :
    eLpNorm (fun x ↦ φ x * f x) 2 μ = eLpNorm f 2 μ := by
  have h1 : ∀ᵐ x ∂μ, ‖φ x * (f : α → ℝ) x‖ = ‖(f : α → ℝ) x‖ := by
    filter_upwards [hφ1] with x hx
    simp [Real.norm_eq_abs, hx]
  exact eLpNorm_congr_norm_ae
    (hφm.mul (Lp.aestronglyMeasurable f)) (Lp.aestronglyMeasurable f) h1

private lemma memLp_mul_unimodular {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} (hφm : AEStronglyMeasurable φ μ) (hφ1 : ∀ᵐ x ∂μ, |φ x| = 1)
    (f : Lp ℝ 2 μ) :
    MemLp (fun x ↦ φ x * f x) 2 μ :=
  (eLpNorm_mul_unimodular_eq hφm hφ1 f).trans_lt (Lp.eLpNorm_lt_top f)

/-- Multiplication by a real unimodular function (`|φ(x)| = 1` a.e.) as a unitary operator
(`LinearIsometryEquiv`) on `Lp ℝ 2 μ`. -/
def mulUnimodularLp2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : α → ℝ) (hφm : AEStronglyMeasurable φ μ) (hφ1 : ∀ᵐ x ∂μ, |φ x| = 1) :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun f := (memLp_mul_unimodular hφm hφ1 f).toLp (fun x ↦ φ x * f x)
  invFun f := (memLp_mul_unimodular hφm hφ1 f).toLp (fun x ↦ φ x * f x)
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_mul_unimodular hφm hφ1 (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_mul_unimodular hφm hφ1 f).toLp _)
        ((memLp_mul_unimodular hφm hφ1 g).toLp _),
      (memLp_mul_unimodular hφm hφ1 f).coeFn_toLp,
      (memLp_mul_unimodular hφm hφ1 g).coeFn_toLp,
      Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5 ⊢
    rw [h1, h2, h3, h4, h5, mul_add]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_mul_unimodular hφm hφ1 (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_mul_unimodular hφm hφ1 f).toLp _),
      (memLp_mul_unimodular hφm hφ1 f).coeFn_toLp,
      Lp.coeFn_smul c f] with x h1 h2 h3 h4
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h2 h4 ⊢
    rw [h1, h2, h3, h4]; ring
  left_inv f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_mul_unimodular hφm hφ1
        ((memLp_mul_unimodular hφm hφ1 f).toLp _)).coeFn_toLp,
      (memLp_mul_unimodular hφm hφ1 f).coeFn_toLp, hφ1] with x h1 h2 hx
    rw [h1, h2, ← mul_assoc]
    obtain hpos | hneg := (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).1 hx
    · simp [hpos]
    · simp [hneg]
  right_inv f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_mul_unimodular hφm hφ1
        ((memLp_mul_unimodular hφm hφ1 f).toLp _)).coeFn_toLp,
      (memLp_mul_unimodular hφm hφ1 f).coeFn_toLp, hφ1] with x h1 h2 hx
    rw [h1, h2, ← mul_assoc]
    obtain hpos | hneg := (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).1 hx
    · simp [hpos]
    · simp [hneg]
  norm_map' f := by
    change ‖(memLp_mul_unimodular hφm hφ1 f).toLp (fun x ↦ φ x * f x)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_mul_unimodular_eq hφm hφ1 f]

/-- Pointwise a.e. characterization of `mulUnimodularLp2`. -/
lemma mulUnimodularLp2_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : α → ℝ) (hφm : AEStronglyMeasurable φ μ) (hφ1 : ∀ᵐ x ∂μ, |φ x| = 1)
    (f : Lp ℝ 2 μ) :
    (mulUnimodularLp2 φ hφm hφ1 f : α → ℝ) =ᵐ[μ] fun x ↦ φ x * f x :=
  (memLp_mul_unimodular hφm hφ1 f).coeFn_toLp

/-- **Lemma `lem:operator-ideal` (iii), unimodular multiplier invariance:**
Composing on both sides with unimodular multipliers on `L²` preserves every Schatten `r`-gauge. -/
theorem schatten_gauge_unimodular_mul_eq
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    {φ : α → ℝ} (hφm : AEStronglyMeasurable φ μ) (hφ1 : ∀ᵐ x ∂μ, |φ x| = 1)
    {ψ : β → ℝ} (hψm : AEStronglyMeasurable ψ ν) (hψ1 : ∀ᵐ y ∂ν, |ψ y| = 1)
    {r : ℝ} (hr : 1 ≤ r) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν) :
    (schatten ℝ r hr).gauge
        ((mulUnimodularLp2 ψ hψm hψ1).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
          (mulUnimodularLp2 φ hφm hφ1).toLinearIsometry.toContinuousLinearMap) =
      (schatten ℝ r hr).gauge T :=
  schatten_gauge_comp_linearIsometryEquiv hr T
    (mulUnimodularLp2 φ hφm hφ1) (mulUnimodularLp2 ψ hψm hψ1)

end OperatorIdealLemmas

/-! ### 3. Finite Compression of Schatten Operators and Four Flattenings -/

section FiniteCompression

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma toReal_gauge_schatten_add_le {r : ℝ} (hr : 1 ≤ r) {S T : U →L[ℝ] V}
    (hS : (schatten ℝ r hr).gauge S ≠ ∞) (hT : (schatten ℝ r hr).gauge T ≠ ∞) :
    ((schatten ℝ r hr).gauge (S + T)).toReal ≤
      ((schatten ℝ r hr).gauge S).toReal + ((schatten ℝ r hr).gauge T).toReal := by
  rw [← ENNReal.toReal_add hS hT]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hS, hT⟩) ((schatten ℝ r hr).gauge_add_le S T)

private lemma eq_sum_rankOne_of_finiteRank (R : U →L[ℝ] V)
    (hR : Module.Finite ℝ (LinearMap.range (R : U →ₗ[ℝ] V))) :
    let W := LinearMap.range (R : U →ₗ[ℝ] V)
    let b := stdOrthonormalBasis ℝ W
    R = ∑ i : Fin (Module.finrank ℝ W),
      (innerSL ℝ (ContinuousLinearMap.adjoint R (b i : V))).smulRight (b i : V) := by
  intro W b
  ext x
  have hRx : R x ∈ W := LinearMap.mem_range_self (R : U →ₗ[ℝ] V) x
  have hsum : (⟨R x, hRx⟩ : W) = ∑ i : Fin (Module.finrank ℝ W), b.repr ⟨R x, hRx⟩ i • b i :=
    (b.sum_repr ⟨R x, hRx⟩).symm
  have hval : R x = ∑ i : Fin (Module.finrank ℝ W), ⟪(b i : V), R x⟫ • (b i : V) := by
    simpa [b.repr_apply_apply] using congrArg Subtype.val hsum
  rw [hval]
  simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.adjoint_inner_left]

private lemma tendsto_schatten_comp_rankOne_sub_zero {r : ℝ} (hr : 1 ≤ r)
    {P : ℕ → V →L[ℝ] V} {Q : ℕ → U →L[ℝ] U}
    {CP : ℝ} (hP_bdd : ∀ m, ‖P m‖ ≤ CP)
    (hP_str : ∀ v : V, Tendsto (fun m ↦ P m v) atTop (𝓝 v))
    (hQ_str : ∀ u : U, Tendsto (fun m ↦ ContinuousLinearMap.adjoint (Q m) u) atTop (𝓝 u))
    (u : U) (v : V) :
    Tendsto (fun m ↦
      ((schatten ℝ r hr).gauge
        (P m ∘L (innerSL ℝ u).smulRight v ∘L Q m - (innerSL ℝ u).smulRight v)).toReal)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun m ↦ ?_)
    (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hQ_str u)).mul_const
      (CP * ‖v‖)).add ((tendsto_iff_norm_sub_tendsto_zero.1 (hP_str v)).const_mul ‖u‖))
  have hdecomp :
      P m ∘L (innerSL ℝ u).smulRight v ∘L Q m - (innerSL ℝ u).smulRight v =
        (innerSL ℝ (ContinuousLinearMap.adjoint (Q m) u - u)).smulRight (P m v) +
          (innerSL ℝ u).smulRight (P m v - v) := by
    ext x
    simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_left, map_smul, map_sub]
    module
  rw [hdecomp]
  have htri := toReal_gauge_schatten_add_le hr
    (S := (innerSL ℝ (ContinuousLinearMap.adjoint (Q m) u - u)).smulRight (P m v))
    (T := (innerSL ℝ u).smulRight (P m v - v))
    (by rw [gauge_schatten_smulRight]; exact ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)
    (by rw [gauge_schatten_smulRight]; exact ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)
  rw [gauge_schatten_smulRight, gauge_schatten_smulRight, ENNReal.toReal_mul, ENNReal.toReal_mul,
    toReal_eNorm, toReal_eNorm, toReal_eNorm, toReal_eNorm] at htri
  refine htri.trans ?_
  gcongr
  exact (ContinuousLinearMap.le_opNorm (P m) v).trans
    (mul_le_mul_of_nonneg_right (hP_bdd m) (norm_nonneg v))

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Strong compression convergence `‖P_m T Q_m - T‖_{𝔖_r} → 0` for `T ∈ 𝔖_r(U, V)` under
uniformly bounded operators `P_m, Q_m` with `P_m → id` and `Q_m* → id` strongly. -/
theorem tendsto_schatten_comp_sub_zero {r : ℝ} (hr : 1 ≤ r)
    {T : U →L[ℝ] V} (hT : (schatten ℝ r hr).gauge T < ∞)
    {P : ℕ → V →L[ℝ] V} {Q : ℕ → U →L[ℝ] U}
    {CP CQ : ℝ} (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ)
    (hP_bdd : ∀ m, ‖P m‖ ≤ CP) (hQ_bdd : ∀ m, ‖Q m‖ ≤ CQ)
    (hP_str : ∀ v : V, Tendsto (fun m ↦ P m v) atTop (𝓝 v))
    (hQ_str : ∀ u : U, Tendsto (fun m ↦ ContinuousLinearMap.adjoint (Q m) u) atTop (𝓝 u)) :
    Tendsto (fun m ↦ ((schatten ℝ r hr).gauge (P m ∘L T ∘L Q m - T)).toReal)
      atTop (𝓝 0) := by
  have hT_mem : IsSchatten r hr T :=
    OperatorGauge.mem_finiteSubmodule.2 (by simpa [operatorGauge_apply] using hT)
  let A : SchattenSpace ℝ U V r hr := ⟨T, hT_mem⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := CP * CQ + 1
  have hM : 0 < M := by positivity
  obtain ⟨R_S, hR_fin, hAR_lt⟩ := A.exists_finiteRank_norm_sub_lt (by positivity : 0 < ε / (3 * M))
  set R : U →L[ℝ] V := R_S.toContinuousLinearMap
  have hTR_mem : T - R ∈ ((schatten ℝ r hr).operatorGauge U V).finiteSubmodule :=
    Submodule.sub_mem _ hT_mem R_S.mem_finiteSubmodule
  have hTR_ne_top : (schatten ℝ r hr).gauge (T - R) ≠ ∞ := by
    rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at hTR_mem
    exact hTR_mem.ne
  have hRT_ne_top : (schatten ℝ r hr).gauge (R - T) ≠ ∞ := by
    rwa [← neg_sub T R, (schatten ℝ r hr).gauge_neg]
  have hTR_norm : ((schatten ℝ r hr).gauge (T - R)).toReal < ε / (3 * M) := by
    simpa [SchattenSpace.norm_def, A, R] using hAR_lt
  have hRT_norm : ((schatten ℝ r hr).gauge (R - T)).toReal < ε / (3 * M) := by
    rwa [← neg_sub T R, (schatten ℝ r hr).gauge_neg]
  set W := LinearMap.range (R : U →ₗ[ℝ] V)
  have : Module.Finite ℝ W := hR_fin
  let b := stdOrthonormalBasis ℝ W
  let rk (i : Fin (Module.finrank ℝ W)) : U →L[ℝ] V :=
    (innerSL ℝ (ContinuousLinearMap.adjoint R (b i : V))).smulRight (b i : V)
  have hrk_mem (i : Fin (Module.finrank ℝ W)) :
      rk i ∈ ((schatten ℝ r hr).operatorGauge U V).finiteSubmodule :=
    mem_schatten_of_finiteRank r hr
      (Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ {(b i : V)}) (by
        rintro _ ⟨x, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
  have hR_eq : R = ∑ i, rk i := eq_sum_rankOne_of_finiteRank R hR_fin
  have hR_fin_m (m : ℕ) :
      (schatten ℝ r hr).gauge (P m ∘L R ∘L Q m - R) ≠ ∞ := by
    have hmem : P m ∘L R ∘L Q m - R ∈ ((schatten ℝ r hr).operatorGauge U V).finiteSubmodule :=
      Submodule.sub_mem _
        (comp_left_mem_finiteSubmodule (P m)
          (comp_right_mem_finiteSubmodule R_S.mem_finiteSubmodule (Q m)))
        R_S.mem_finiteSubmodule
    rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at hmem
    exact hmem.ne
  have hR_tendsto :
      Tendsto (fun m ↦ ((schatten ℝ r hr).gauge (P m ∘L R ∘L Q m - R)).toReal)
        atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun m ↦ ?_)
      (tendsto_finset_sum_zero Finset.univ _ fun i _ ↦
        tendsto_schatten_comp_rankOne_sub_zero hr hP_bdd hP_str hQ_str
          (ContinuousLinearMap.adjoint R (b i : V)) (b i : V))
    have hsub_eq : P m ∘L R ∘L Q m - R = ∑ i, (P m ∘L rk i ∘L Q m - rk i) := by
      conv_lhs => rw [hR_eq]
      ext x
      simp only [sub_apply, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
        map_sum, Finset.sum_sub_distrib]
    rw [hsub_eq]
    have hfin_sum :
        (∑ i : Fin (Module.finrank ℝ W),
          (schatten ℝ r hr).gauge (P m ∘L rk i ∘L Q m - rk i)) ≠ ∞ := by
      refine ENNReal.sum_ne_top.2 fun i _ ↦ ?_
      have h2 := Submodule.sub_mem _
        (comp_left_mem_finiteSubmodule (P m) (comp_right_mem_finiteSubmodule (hrk_mem i) (Q m)))
        (hrk_mem i)
      rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at h2
      exact h2.ne
    calc ((schatten ℝ r hr).gauge (∑ i, (P m ∘L rk i ∘L Q m - rk i))).toReal
        ≤ (∑ i, (schatten ℝ r hr).gauge (P m ∘L rk i ∘L Q m - rk i)).toReal :=
          ENNReal.toReal_mono hfin_sum ((schatten ℝ r hr).gauge_sum_le Finset.univ _)
      _ = ∑ i, ((schatten ℝ r hr).gauge (P m ∘L rk i ∘L Q m - rk i)).toReal :=
          ENNReal.toReal_sum fun i _ ↦ ENNReal.sum_ne_top.1 hfin_sum i (Finset.mem_univ i)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hR_tendsto (ε / 3) (by positivity)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hfin1 : (schatten ℝ r hr).gauge (P m ∘L (T - R) ∘L Q m) ≠ ∞ := by
    have h2 := comp_left_mem_finiteSubmodule (P m) (comp_right_mem_finiteSubmodule hTR_mem (Q m))
    rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at h2
    exact h2.ne
  have h_split :
      P m ∘L T ∘L Q m - T =
        P m ∘L (T - R) ∘L Q m + ((P m ∘L R ∘L Q m - R) + (R - T)) := by
    ext x
    simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply, map_sub]
    abel
  have h_tri1 :
      ((schatten ℝ r hr).gauge (P m ∘L T ∘L Q m - T)).toReal ≤
        ((schatten ℝ r hr).gauge (P m ∘L (T - R) ∘L Q m)).toReal +
          (((schatten ℝ r hr).gauge (P m ∘L R ∘L Q m - R)).toReal +
            ((schatten ℝ r hr).gauge (R - T)).toReal) := by
    rw [h_split]
    have hfin2 : (schatten ℝ r hr).gauge ((P m ∘L R ∘L Q m - R) + (R - T)) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hR_fin_m m, hRT_ne_top⟩)
        ((schatten ℝ r hr).gauge_add_le _ _)
    exact (toReal_gauge_schatten_add_le hr hfin1 hfin2).trans
      (add_le_add_right (toReal_gauge_schatten_add_le hr (hR_fin_m m) hRT_ne_top) _)
  have h_mid :
      ((schatten ℝ r hr).gauge (P m ∘L (T - R) ∘L Q m)).toReal ≤
        (CP * CQ) * ((schatten ℝ r hr).gauge (T - R)).toReal := by
    calc ((schatten ℝ r hr).gauge (P m ∘L (T - R) ∘L Q m)).toReal
        ≤ ‖P m‖ * ((schatten ℝ r hr).gauge (T - R)).toReal * ‖Q m‖ :=
          schatten_gauge_comp_comp_le hr (P m) hTR_ne_top (Q m)
      _ ≤ CP * ((schatten ℝ r hr).gauge (T - R)).toReal * CQ := by
          gcongr
          · exact hP_bdd m
          · exact hQ_bdd m
      _ = (CP * CQ) * ((schatten ℝ r hr).gauge (T - R)).toReal := by ring
  have hRm_lt : ((schatten ℝ r hr).gauge (P m ∘L R ∘L Q m - R)).toReal < ε / 3 := by
    simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN m hm
  calc ((schatten ℝ r hr).gauge (P m ∘L T ∘L Q m - T)).toReal
      ≤ ((schatten ℝ r hr).gauge (P m ∘L (T - R) ∘L Q m)).toReal +
          (((schatten ℝ r hr).gauge (P m ∘L R ∘L Q m - R)).toReal +
            ((schatten ℝ r hr).gauge (R - T)).toReal) := h_tri1
    _ ≤ (CP * CQ) * (ε / (3 * M)) + (ε / 3 + ε / (3 * M)) := by
        gcongr
        exact h_mid.trans (mul_le_mul_of_nonneg_left hTR_norm.le (by positivity))
    _ = M * (ε / (3 * M)) + ε / 3 := by dsimp [M]; ring
    _ < ε := by
        have : M * (ε / (3 * M)) = ε / 3 := by field_simp [hM.ne']
        linarith

private lemma adjoint_starProjection (K : Submodule ℝ U) [K.HasOrthogonalProjection] :
    ContinuousLinearMap.adjoint K.starProjection = K.starProjection := by
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 : ⟪x - K.starProjection x, K.starProjection y⟫ = 0 :=
    K.starProjection_inner_eq_zero x (K.starProjection y) (K.starProjection_apply_mem y)
  have h2 : ⟪K.starProjection x, y - K.starProjection y⟫ = 0 := by
    rw [real_inner_comm]
    exact K.starProjection_inner_eq_zero y (K.starProjection x) (K.starProjection_apply_mem x)
  rw [inner_sub_left] at h1
  rw [inner_sub_right] at h2
  linarith

/-- **Lemma `lem:finite-compression` (operator compression):**
If `T ∈ 𝔖_r(U, V)` (`1 ≤ r`) and `P_m, Q_m` are orthogonal projections converging strongly to the
identity, then `‖P_m T Q_m - T‖_{𝔖_r} → 0`. -/
theorem tendsto_schatten_comp_proj_sub_zero {r : ℝ} (hr : 1 ≤ r)
    {T : U →L[ℝ] V} (hT : (schatten ℝ r hr).gauge T < ∞)
    (KU : ℕ → Submodule ℝ U) [∀ m, (KU m).HasOrthogonalProjection]
    (KV : ℕ → Submodule ℝ V) [∀ m, (KV m).HasOrthogonalProjection]
    (hKU : ∀ u : U, Tendsto (fun m ↦ (KU m).starProjection u) atTop (𝓝 u))
    (hKV : ∀ v : V, Tendsto (fun m ↦ (KV m).starProjection v) atTop (𝓝 v)) :
    Tendsto (fun m ↦
      ((schatten ℝ r hr).gauge
        ((KV m).starProjection ∘L T ∘L (KU m).starProjection - T)).toReal)
      atTop (𝓝 0) :=
  tendsto_schatten_comp_sub_zero hr hT zero_le_one zero_le_one
    (fun m ↦ (KV m).starProjection_norm_le)
    (fun m ↦ (KU m).starProjection_norm_le)
    hKV
    (fun u ↦ by simpa [adjoint_starProjection] using hKU u)

section FourCompression

variable {𝒜 ℬ 𝒞 ℰ : Type*}
  [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
  [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]

omit [CompleteSpace 𝒜] [CompleteSpace ℬ] [CompleteSpace 𝒞] [CompleteSpace ℰ] in
/-- Compressed four-linear form `H_m(a, b, c, e) := H(P_A a, P_B b, P_C c, P_E e)`. -/
def fourLinearFormCompression (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    (PA : 𝒜 →L[ℝ] 𝒜) (PB : ℬ →L[ℝ] ℬ) (PC : 𝒞 →L[ℝ] 𝒞) (PE : ℰ →L[ℝ] ℰ) :
    FourLinearForm 𝒜 ℬ 𝒞 ℰ :=
  let preE : (ℰ →L[ℝ] ℝ) →L[ℝ] (ℰ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ ℰ ℰ ℝ).flip PE
  let preC : (𝒞 →L[ℝ] ℰ →L[ℝ] ℝ) →L[ℝ] (𝒞 →L[ℝ] ℰ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ 𝒞 (ℰ →L[ℝ] ℝ) (ℰ →L[ℝ] ℝ) preE).comp
      ((ContinuousLinearMap.compL ℝ 𝒞 𝒞 (ℰ →L[ℝ] ℝ)).flip PC)
  let preB : (ℬ →L[ℝ] 𝒞 →L[ℝ] ℰ →L[ℝ] ℝ) →L[ℝ] (ℬ →L[ℝ] 𝒞 →L[ℝ] ℰ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ ℬ (𝒞 →L[ℝ] ℰ →L[ℝ] ℝ) (𝒞 →L[ℝ] ℰ →L[ℝ] ℝ) preC).comp
      ((ContinuousLinearMap.compL ℝ ℬ ℬ (𝒞 →L[ℝ] ℰ →L[ℝ] ℝ)).flip PB)
  (preB.comp H).comp PA

omit [CompleteSpace 𝒜] [CompleteSpace ℬ] [CompleteSpace 𝒞] [CompleteSpace ℰ] in
/-- Pointwise evaluation of `fourLinearFormCompression`. -/
@[simp, grind =]
lemma fourLinearFormCompression_apply (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    (PA : 𝒜 →L[ℝ] 𝒜) (PB : ℬ →L[ℝ] ℬ) (PC : 𝒞 →L[ℝ] 𝒞) (PE : ℰ →L[ℝ] ℰ)
    (a : 𝒜) (b : ℬ) (c : 𝒞) (e : ℰ) :
    fourLinearFormCompression H PA PB PC PE a b c e = H (PA a) (PB b) (PC c) (PE e) := by
  unfold fourLinearFormCompression; rfl

/-- Factorization of `F_{1,m}` under orthogonal projections. -/
lemma flattening_compression_f1 (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    (KA : Submodule ℝ 𝒜) [KA.HasOrthogonalProjection]
    (KB : Submodule ℝ ℬ) [KB.HasOrthogonalProjection]
    (KC : Submodule ℝ 𝒞) [KC.HasOrthogonalProjection]
    (KE : Submodule ℝ ℰ) [KE.HasOrthogonalProjection]
    (F : FourFlatteningSystem H)
    (Fm : FourFlatteningSystem
      (fourLinearFormCompression H KA.starProjection KB.starProjection
        KC.starProjection KE.starProjection)) :
    Fm.f1 =
      KE.starProjection ∘L F.f1 ∘L
        hilbertTensorMap (hilbertTensorMap KA.starProjection KB.starProjection)
          KC.starProjection := by
  refine hilbertTensor3_ext_pure fun a b c ↦ ext_inner_right ℝ fun e ↦ ?_
  rw [Fm.inner_f1, fourLinearFormCompression_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hilbertTensorMap_pure, hilbertTensorMap_pure,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_starProjection, F.inner_f1]

/-- Factorization of `F_{2,m}` under orthogonal projections. -/
lemma flattening_compression_f2 (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    (KA : Submodule ℝ 𝒜) [KA.HasOrthogonalProjection]
    (KB : Submodule ℝ ℬ) [KB.HasOrthogonalProjection]
    (KC : Submodule ℝ 𝒞) [KC.HasOrthogonalProjection]
    (KE : Submodule ℝ ℰ) [KE.HasOrthogonalProjection]
    (F : FourFlatteningSystem H)
    (Fm : FourFlatteningSystem
      (fourLinearFormCompression H KA.starProjection KB.starProjection
        KC.starProjection KE.starProjection)) :
    Fm.f2 =
      KC.starProjection ∘L F.f2 ∘L
        hilbertTensorMap (hilbertTensorMap KA.starProjection KB.starProjection)
          KE.starProjection := by
  refine hilbertTensor3_ext_pure fun a b e ↦ ext_inner_right ℝ fun c ↦ ?_
  rw [Fm.inner_f2, fourLinearFormCompression_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hilbertTensorMap_pure, hilbertTensorMap_pure,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_starProjection, F.inner_f2]

/-- Factorization of `F_{3,m}` under orthogonal projections. -/
lemma flattening_compression_f3 (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    (KA : Submodule ℝ 𝒜) [KA.HasOrthogonalProjection]
    (KB : Submodule ℝ ℬ) [KB.HasOrthogonalProjection]
    (KC : Submodule ℝ 𝒞) [KC.HasOrthogonalProjection]
    (KE : Submodule ℝ ℰ) [KE.HasOrthogonalProjection]
    (F : FourFlatteningSystem H)
    (Fm : FourFlatteningSystem
      (fourLinearFormCompression H KA.starProjection KB.starProjection
        KC.starProjection KE.starProjection)) :
    Fm.f3 =
      hilbertTensorMap KB.starProjection KE.starProjection ∘L F.f3 ∘L
        hilbertTensorMap KA.starProjection KC.starProjection := by
  refine hilbertTensor_ext_pure fun a c ↦ hilbertTensor_ext_inner_pure fun b e ↦ ?_
  rw [Fm.inner_f3, fourLinearFormCompression_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hilbertTensorMap_pure,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_hilbertTensorMap,
    adjoint_starProjection, adjoint_starProjection, hilbertTensorMap_pure, F.inner_f3]

/-- Factorization of `F_{4,m}` under orthogonal projections. -/
lemma flattening_compression_f4 (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    (KA : Submodule ℝ 𝒜) [KA.HasOrthogonalProjection]
    (KB : Submodule ℝ ℬ) [KB.HasOrthogonalProjection]
    (KC : Submodule ℝ 𝒞) [KC.HasOrthogonalProjection]
    (KE : Submodule ℝ ℰ) [KE.HasOrthogonalProjection]
    (F : FourFlatteningSystem H)
    (Fm : FourFlatteningSystem
      (fourLinearFormCompression H KA.starProjection KB.starProjection
        KC.starProjection KE.starProjection)) :
    Fm.f4 =
      hilbertTensorMap KA.starProjection KE.starProjection ∘L F.f4 ∘L
        hilbertTensorMap KB.starProjection KC.starProjection := by
  refine hilbertTensor_ext_pure fun b c ↦ hilbertTensor_ext_inner_pure fun a e ↦ ?_
  rw [Fm.inner_f4, fourLinearFormCompression_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hilbertTensorMap_pure,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_hilbertTensorMap,
    adjoint_starProjection, adjoint_starProjection, hilbertTensorMap_pure, F.inner_f4]

private lemma norm_hilbertTensorMap_contractive {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {A : X →L[ℝ] X} {B : Y →L[ℝ] Y} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖hilbertTensorMap A B‖ ≤ 1 := by
  calc ‖hilbertTensorMap A B‖ ≤ ‖A‖ * ‖B‖ := norm_hilbertTensorMap_le A B
    _ ≤ 1 * 1 := mul_le_mul hA hB (norm_nonneg B) zero_le_one
    _ = 1 := mul_one 1

/-- **Lemma `lem:finite-compression`:**
If `2 ≤ r` and `F₁, F₂, F₃, F₄ ∈ 𝔖_r`, then for finite-rank orthogonal projections
`P_𝒜^{(m)}, P_ℬ^{(m)}, P_𝒞^{(m)}, P_ℰ^{(m)}` converging strongly to the identities, the
flattenings `F_{j,m}` of `H_m` converge to `F_j` in `𝔖_r`. -/
theorem tendsto_flattening_finiteCompression {r : ℝ} (hr : 2 ≤ r)
    {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hF1 : (schatten ℝ r (by linarith)).gauge F.f1 < ∞)
    (hF2 : (schatten ℝ r (by linarith)).gauge F.f2 < ∞)
    (hF3 : (schatten ℝ r (by linarith)).gauge F.f3 < ∞)
    (hF4 : (schatten ℝ r (by linarith)).gauge F.f4 < ∞)
    (KA : ℕ → Submodule ℝ 𝒜) [∀ m, FiniteDimensional ℝ (KA m)]
    (KB : ℕ → Submodule ℝ ℬ) [∀ m, FiniteDimensional ℝ (KB m)]
    (KC : ℕ → Submodule ℝ 𝒞) [∀ m, FiniteDimensional ℝ (KC m)]
    (KE : ℕ → Submodule ℝ ℰ) [∀ m, FiniteDimensional ℝ (KE m)]
    (hKA : ∀ a : 𝒜, Tendsto (fun m ↦ (KA m).starProjection a) atTop (𝓝 a))
    (hKB : ∀ b : ℬ, Tendsto (fun m ↦ (KB m).starProjection b) atTop (𝓝 b))
    (hKC : ∀ c : 𝒞, Tendsto (fun m ↦ (KC m).starProjection c) atTop (𝓝 c))
    (hKE : ∀ e : ℰ, Tendsto (fun m ↦ (KE m).starProjection e) atTop (𝓝 e))
    (Fm : ∀ m, FourFlatteningSystem
      (fourLinearFormCompression H (KA m).starProjection (KB m).starProjection
        (KC m).starProjection (KE m).starProjection)) :
    Tendsto (fun m ↦ ((schatten ℝ r (by linarith)).gauge ((Fm m).f1 - F.f1)).toReal)
        atTop (𝓝 0) ∧
      Tendsto (fun m ↦ ((schatten ℝ r (by linarith)).gauge ((Fm m).f2 - F.f2)).toReal)
        atTop (𝓝 0) ∧
      Tendsto (fun m ↦ ((schatten ℝ r (by linarith)).gauge ((Fm m).f3 - F.f3)).toReal)
        atTop (𝓝 0) ∧
      Tendsto (fun m ↦ ((schatten ℝ r (by linarith)).gauge ((Fm m).f4 - F.f4)).toReal)
        atTop (𝓝 0) := by
  have hr1 : 1 ≤ r := by linarith
  have hPAB_bdd : ∀ m, ‖hilbertTensorMap (KA m).starProjection (KB m).starProjection‖ ≤ 1 :=
    fun m ↦ norm_hilbertTensorMap_contractive (KA m).starProjection_norm_le
      (KB m).starProjection_norm_le
  have hPAB_str := tendsto_hilbertTensorMap_of_strongTendsto zero_le_one zero_le_one
    (fun m ↦ (KA m).starProjection_norm_le) (fun m ↦ (KB m).starProjection_norm_le) hKA hKB
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [flattening_compression_f1 H _ _ _ _ F (Fm _)]
    exact tendsto_schatten_comp_sub_zero hr1 hF1 zero_le_one zero_le_one
      (fun m ↦ (KE m).starProjection_norm_le)
      (fun m ↦ norm_hilbertTensorMap_contractive (hPAB_bdd m) (KC m).starProjection_norm_le) hKE
      (fun z ↦ by
        simp only [adjoint_hilbertTensorMap, adjoint_starProjection]
        exact tendsto_hilbertTensorMap_of_strongTendsto zero_le_one zero_le_one hPAB_bdd
          (fun m ↦ (KC m).starProjection_norm_le) hPAB_str hKC z)
  · simp_rw [flattening_compression_f2 H _ _ _ _ F (Fm _)]
    exact tendsto_schatten_comp_sub_zero hr1 hF2 zero_le_one zero_le_one
      (fun m ↦ (KC m).starProjection_norm_le)
      (fun m ↦ norm_hilbertTensorMap_contractive (hPAB_bdd m) (KE m).starProjection_norm_le) hKC
      (fun z ↦ by
        simp only [adjoint_hilbertTensorMap, adjoint_starProjection]
        exact tendsto_hilbertTensorMap_of_strongTendsto zero_le_one zero_le_one hPAB_bdd
          (fun m ↦ (KE m).starProjection_norm_le) hPAB_str hKE z)
  · simp_rw [flattening_compression_f3 H _ _ _ _ F (Fm _)]
    exact tendsto_schatten_comp_sub_zero hr1 hF3 zero_le_one zero_le_one
      (fun m ↦ norm_hilbertTensorMap_contractive (KB m).starProjection_norm_le
        (KE m).starProjection_norm_le)
      (fun m ↦ norm_hilbertTensorMap_contractive (KA m).starProjection_norm_le
        (KC m).starProjection_norm_le)
      (tendsto_hilbertTensorMap_of_strongTendsto zero_le_one zero_le_one
        (fun m ↦ (KB m).starProjection_norm_le) (fun m ↦ (KE m).starProjection_norm_le) hKB hKE)
      (fun z ↦ by
        simp only [adjoint_hilbertTensorMap, adjoint_starProjection]
        exact tendsto_hilbertTensorMap_of_strongTendsto zero_le_one zero_le_one
          (fun m ↦ (KA m).starProjection_norm_le) (fun m ↦ (KC m).starProjection_norm_le)
          hKA hKC z)
  · simp_rw [flattening_compression_f4 H _ _ _ _ F (Fm _)]
    exact tendsto_schatten_comp_sub_zero hr1 hF4 zero_le_one zero_le_one
      (fun m ↦ norm_hilbertTensorMap_contractive (KA m).starProjection_norm_le
        (KE m).starProjection_norm_le)
      (fun m ↦ norm_hilbertTensorMap_contractive (KB m).starProjection_norm_le
        (KC m).starProjection_norm_le)
      (tendsto_hilbertTensorMap_of_strongTendsto zero_le_one zero_le_one
        (fun m ↦ (KA m).starProjection_norm_le) (fun m ↦ (KE m).starProjection_norm_le) hKA hKE)
      (fun z ↦ by
        simp only [adjoint_hilbertTensorMap, adjoint_starProjection]
        exact tendsto_hilbertTensorMap_of_strongTendsto zero_le_one zero_le_one
          (fun m ↦ (KB m).starProjection_norm_le) (fun m ↦ (KC m).starProjection_norm_le)
          hKB hKC z)

end FourCompression

end FiniteCompression

/-! ### 4. Covariance / Bessel Transfer Across Four Flattenings -/

section BesselTransfer

variable {𝒜 ℬ 𝒜tilde ℬtilde 𝒞 ℰ : Type*}
  [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
  [NormedAddCommGroup 𝒜tilde] [InnerProductSpace ℝ 𝒜tilde] [CompleteSpace 𝒜tilde]
  [NormedAddCommGroup ℬtilde] [InnerProductSpace ℝ ℬtilde] [CompleteSpace ℬtilde]
  [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]

/-- Left pullback `H̃(ã, b̃, c, e) := H(U₁ ã, U₂ b̃, c, e)` via `covariancePullback`. -/
def pullbackLeft (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ) :
    FourLinearForm 𝒜tilde ℬtilde 𝒞 ℰ :=
  covariancePullback H (ContinuousLinearMap.adjoint U1) (ContinuousLinearMap.adjoint U2)

omit [CompleteSpace 𝒞] [CompleteSpace ℰ] in
/-- Pointwise evaluation of `pullbackLeft`. -/
@[simp, grind =]
lemma pullbackLeft_apply (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ)
    (a : 𝒜tilde) (b : ℬtilde) (c : 𝒞) (e : ℰ) :
    pullbackLeft H U1 U2 a b c e = H (U1 a) (U2 b) c e := by
  simp [pullbackLeft, covariancePullback_apply]

/-- Factorization `F̃₁ = F₁ ∘L ((U₁ ⊗₂ U₂) ⊗₂ id)` for `pullbackLeft H U1 U2`. -/
lemma flattening_pullback_f1 (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ)
    (F : FourFlatteningSystem H)
    (Ftilde : FourFlatteningSystem (pullbackLeft H U1 U2)) :
    Ftilde.f1 =
      F.f1 ∘L hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ 𝒞) := by
  refine hilbertTensor3_ext_pure fun a b c ↦ ext_inner_right ℝ fun e ↦ ?_
  rw [Ftilde.inner_f1, pullbackLeft_apply, ContinuousLinearMap.comp_apply,
    hilbertTensorMap_pure, hilbertTensorMap_pure, ContinuousLinearMap.id_apply, F.inner_f1]

/-- Factorization `F̃₂ = F₂ ∘L ((U₁ ⊗₂ U₂) ⊗₂ id)` for `pullbackLeft H U1 U2`. -/
lemma flattening_pullback_f2 (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ)
    (F : FourFlatteningSystem H)
    (Ftilde : FourFlatteningSystem (pullbackLeft H U1 U2)) :
    Ftilde.f2 =
      F.f2 ∘L hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ ℰ) := by
  refine hilbertTensor3_ext_pure fun a b e ↦ ext_inner_right ℝ fun c ↦ ?_
  rw [Ftilde.inner_f2, pullbackLeft_apply, ContinuousLinearMap.comp_apply,
    hilbertTensorMap_pure, hilbertTensorMap_pure, ContinuousLinearMap.id_apply, F.inner_f2]

/-- Factorization `F̃₃ = (U₂* ⊗₂ id) ∘L F₃ ∘L (U₁ ⊗₂ id)` for `pullbackLeft H U1 U2`. -/
lemma flattening_pullback_f3 (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ)
    (F : FourFlatteningSystem H)
    (Ftilde : FourFlatteningSystem (pullbackLeft H U1 U2)) :
    Ftilde.f3 =
      hilbertTensorMap (ContinuousLinearMap.adjoint U2) (ContinuousLinearMap.id ℝ ℰ) ∘L
        F.f3 ∘L hilbertTensorMap U1 (ContinuousLinearMap.id ℝ 𝒞) := by
  refine hilbertTensor_ext_pure fun a c ↦ hilbertTensor_ext_inner_pure fun b e ↦ ?_
  rw [Ftilde.inner_f3, pullbackLeft_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hilbertTensorMap_pure, ContinuousLinearMap.id_apply,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_hilbertTensorMap,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_id,
    hilbertTensorMap_pure, ContinuousLinearMap.id_apply, F.inner_f3]

/-- Factorization `F̃₄ = (U₁* ⊗₂ id) ∘L F₄ ∘L (U₂ ⊗₂ id)` for `pullbackLeft H U1 U2`. -/
lemma flattening_pullback_f4 (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ)
    (F : FourFlatteningSystem H)
    (Ftilde : FourFlatteningSystem (pullbackLeft H U1 U2)) :
    Ftilde.f4 =
      hilbertTensorMap (ContinuousLinearMap.adjoint U1) (ContinuousLinearMap.id ℝ ℰ) ∘L
        F.f4 ∘L hilbertTensorMap U2 (ContinuousLinearMap.id ℝ 𝒞) := by
  refine hilbertTensor_ext_pure fun b c ↦ hilbertTensor_ext_inner_pure fun a e ↦ ?_
  rw [Ftilde.inner_f4, pullbackLeft_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hilbertTensorMap_pure, ContinuousLinearMap.id_apply,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_hilbertTensorMap,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_id,
    hilbertTensorMap_pure, ContinuousLinearMap.id_apply, F.inner_f4]

/-- Maximum Schatten `r`-norm across the four flattenings `max_{j = 1..4} ‖F_j‖_{𝔖_r}`. -/
def maxFlatteningSchattenNorm (r : ℝ) (hr : 1 ≤ r)
    {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H) : ℝ :=
  max
    (max (((schatten ℝ r hr).gauge F.f1).toReal) (((schatten ℝ r hr).gauge F.f2).toReal))
    (max (((schatten ℝ r hr).gauge F.f3).toReal) (((schatten ℝ r hr).gauge F.f4).toReal))

/-- Definitional expansion of `maxFlatteningSchattenNorm`. -/
lemma maxFlatteningSchattenNorm_def (r : ℝ) (hr : 1 ≤ r)
    {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H) :
    maxFlatteningSchattenNorm r hr F =
      max
        (max (((schatten ℝ r hr).gauge F.f1).toReal) (((schatten ℝ r hr).gauge F.f2).toReal))
        (max (((schatten ℝ r hr).gauge F.f3).toReal) (((schatten ℝ r hr).gauge F.f4).toReal)) := by
  unfold maxFlatteningSchattenNorm; rfl

/-- Maximum operator norm across the four flattenings `max_{j = 1..4} ‖F_j‖_{\mathrm{op}}`. -/
def maxFlatteningOpNorm {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H) : ℝ :=
  max (max ‖F.f1‖ ‖F.f2‖) (max ‖F.f3‖ ‖F.f4‖)

/-- Definitional expansion of `maxFlatteningOpNorm`. -/
lemma maxFlatteningOpNorm_def {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H) :
    maxFlatteningOpNorm F = max (max ‖F.f1‖ ‖F.f2‖) (max ‖F.f3‖ ‖F.f4‖) := by
  unfold maxFlatteningOpNorm; rfl

omit [CompleteSpace 𝒜] [CompleteSpace ℬ] [CompleteSpace 𝒜tilde] [CompleteSpace ℬtilde] in
private lemma norm_hilbertTensorMap_tensor_id_le
    (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ) (Z : Type*)
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] :
    ‖hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ Z)‖ ≤
      ‖U1‖ * ‖U2‖ := by
  calc ‖hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ Z)‖
      ≤ ‖hilbertTensorMap U1 U2‖ * ‖ContinuousLinearMap.id ℝ Z‖ := norm_hilbertTensorMap_le _ _
    _ ≤ (‖U1‖ * ‖U2‖) * 1 := by
        gcongr
        · exact norm_hilbertTensorMap_le U1 U2
        · exact ContinuousLinearMap.norm_id_le
    _ = ‖U1‖ * ‖U2‖ := mul_one _

private lemma norm_hilbertTensorMap_id_le {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (T : X →L[ℝ] Y) :
    ‖hilbertTensorMap T (ContinuousLinearMap.id ℝ Z)‖ ≤ ‖T‖ := by
  calc ‖hilbertTensorMap T (ContinuousLinearMap.id ℝ Z)‖
      ≤ ‖T‖ * ‖ContinuousLinearMap.id ℝ Z‖ := norm_hilbertTensorMap_le _ _
    _ ≤ ‖T‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
    _ = ‖T‖ := mul_one _

private lemma max4_le_mul_max4 {c x1 x2 x3 x4 y1 y2 y3 y4 : ℝ} (hc : 0 ≤ c)
    (h1 : x1 ≤ c * y1) (h2 : x2 ≤ c * y2) (h3 : x3 ≤ c * y3) (h4 : x4 ≤ c * y4) :
    max (max x1 x2) (max x3 x4) ≤ c * max (max y1 y2) (max y3 y4) :=
  max_le
    (max_le
      (h1.trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) hc))
      (h2.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _)) hc)))
    (max_le
      (h3.trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hc))
      (h4.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hc)))

/-- **Lemma `lem:bessel`, `\eqref{eq:bessel}` (finite `2 ≤ r` Schatten case):**
`max_j ‖F̃_j‖_{𝔖_r} ≤ ‖U₁‖ ‖U₂‖ max_j ‖F_j‖_{𝔖_r}` for `pullbackLeft H U1 U2`. -/
theorem max_schatten_flattening_pullback_le {r : ℝ} (hr : 2 ≤ r)
    {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hF1 : (schatten ℝ r (by linarith)).gauge F.f1 ≠ ∞)
    (hF2 : (schatten ℝ r (by linarith)).gauge F.f2 ≠ ∞)
    (hF3 : (schatten ℝ r (by linarith)).gauge F.f3 ≠ ∞)
    (hF4 : (schatten ℝ r (by linarith)).gauge F.f4 ≠ ∞)
    (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ)
    (Ftilde : FourFlatteningSystem (pullbackLeft H U1 U2)) :
    maxFlatteningSchattenNorm r (by linarith) Ftilde ≤
      ‖U1‖ * ‖U2‖ * maxFlatteningSchattenNorm r (by linarith) F := by
  have hr1 : 1 ≤ r := by linarith
  rw [maxFlatteningSchattenNorm_def, maxFlatteningSchattenNorm_def]
  refine max4_le_mul_max4 (by positivity) ?_ ?_ ?_ ?_
  · rw [flattening_pullback_f1 H U1 U2 F Ftilde,
      ← ContinuousLinearMap.id_comp
        (F.f1 ∘L hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ 𝒞))]
    calc ((schatten ℝ r hr1).gauge _).toReal
        ≤ ‖ContinuousLinearMap.id ℝ ℰ‖ * ((schatten ℝ r hr1).gauge F.f1).toReal *
            ‖hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ 𝒞)‖ :=
          schatten_gauge_comp_comp_le hr1 _ hF1 _
      _ ≤ 1 * ((schatten ℝ r hr1).gauge F.f1).toReal * (‖U1‖ * ‖U2‖) := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · exact norm_hilbertTensorMap_tensor_id_le U1 U2 𝒞
      _ = ‖U1‖ * ‖U2‖ * ((schatten ℝ r hr1).gauge F.f1).toReal := by ring
  · rw [flattening_pullback_f2 H U1 U2 F Ftilde,
      ← ContinuousLinearMap.id_comp
        (F.f2 ∘L hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ ℰ))]
    calc ((schatten ℝ r hr1).gauge _).toReal
        ≤ ‖ContinuousLinearMap.id ℝ 𝒞‖ * ((schatten ℝ r hr1).gauge F.f2).toReal *
            ‖hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ ℰ)‖ :=
          schatten_gauge_comp_comp_le hr1 _ hF2 _
      _ ≤ 1 * ((schatten ℝ r hr1).gauge F.f2).toReal * (‖U1‖ * ‖U2‖) := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · exact norm_hilbertTensorMap_tensor_id_le U1 U2 ℰ
      _ = ‖U1‖ * ‖U2‖ * ((schatten ℝ r hr1).gauge F.f2).toReal := by ring
  · rw [flattening_pullback_f3 H U1 U2 F Ftilde]
    calc ((schatten ℝ r hr1).gauge _).toReal
        ≤ ‖hilbertTensorMap (ContinuousLinearMap.adjoint U2) (ContinuousLinearMap.id ℝ ℰ)‖ *
            ((schatten ℝ r hr1).gauge F.f3).toReal *
            ‖hilbertTensorMap U1 (ContinuousLinearMap.id ℝ 𝒞)‖ :=
          schatten_gauge_comp_comp_le hr1 _ hF3 _
      _ ≤ ‖ContinuousLinearMap.adjoint U2‖ * ((schatten ℝ r hr1).gauge F.f3).toReal * ‖U1‖ := by
          gcongr
          · exact norm_hilbertTensorMap_id_le _
          · exact norm_hilbertTensorMap_id_le _
      _ = ‖U1‖ * ‖U2‖ * ((schatten ℝ r hr1).gauge F.f3).toReal := by
          rw [ContinuousLinearMap.adjoint.norm_map]; ring
  · rw [flattening_pullback_f4 H U1 U2 F Ftilde]
    calc ((schatten ℝ r hr1).gauge _).toReal
        ≤ ‖hilbertTensorMap (ContinuousLinearMap.adjoint U1) (ContinuousLinearMap.id ℝ ℰ)‖ *
            ((schatten ℝ r hr1).gauge F.f4).toReal *
            ‖hilbertTensorMap U2 (ContinuousLinearMap.id ℝ 𝒞)‖ :=
          schatten_gauge_comp_comp_le hr1 _ hF4 _
      _ ≤ ‖ContinuousLinearMap.adjoint U1‖ * ((schatten ℝ r hr1).gauge F.f4).toReal * ‖U2‖ := by
          gcongr
          · exact norm_hilbertTensorMap_id_le _
          · exact norm_hilbertTensorMap_id_le _
      _ = ‖U1‖ * ‖U2‖ * ((schatten ℝ r hr1).gauge F.f4).toReal := by
          rw [ContinuousLinearMap.adjoint.norm_map]; ring

/-- **Lemma `lem:bessel`, `\eqref{eq:bessel}` (`r = ∞` operator-norm case):**
`max_j ‖F̃_j‖_{\mathrm{op}} ≤ ‖U₁‖ ‖U₂‖ max_j ‖F_j‖_{\mathrm{op}}`. -/
theorem max_opNorm_flattening_pullback_le
    {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ)
    (Ftilde : FourFlatteningSystem (pullbackLeft H U1 U2)) :
    maxFlatteningOpNorm Ftilde ≤ ‖U1‖ * ‖U2‖ * maxFlatteningOpNorm F := by
  rw [maxFlatteningOpNorm_def, maxFlatteningOpNorm_def]
  refine max4_le_mul_max4 (by positivity) ?_ ?_ ?_ ?_
  · rw [flattening_pullback_f1 H U1 U2 F Ftilde]
    calc ‖F.f1 ∘L hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ 𝒞)‖
        ≤ ‖F.f1‖ *
            ‖hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ 𝒞)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖F.f1‖ * (‖U1‖ * ‖U2‖) := by
          gcongr; exact norm_hilbertTensorMap_tensor_id_le U1 U2 𝒞
      _ = ‖U1‖ * ‖U2‖ * ‖F.f1‖ := by ring
  · rw [flattening_pullback_f2 H U1 U2 F Ftilde]
    calc ‖F.f2 ∘L hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ ℰ)‖
        ≤ ‖F.f2‖ *
            ‖hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ ℰ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖F.f2‖ * (‖U1‖ * ‖U2‖) := by
          gcongr; exact norm_hilbertTensorMap_tensor_id_le U1 U2 ℰ
      _ = ‖U1‖ * ‖U2‖ * ‖F.f2‖ := by ring
  · rw [flattening_pullback_f3 H U1 U2 F Ftilde]
    calc ‖hilbertTensorMap (ContinuousLinearMap.adjoint U2) (ContinuousLinearMap.id ℝ ℰ) ∘L
            F.f3 ∘L hilbertTensorMap U1 (ContinuousLinearMap.id ℝ 𝒞)‖
        ≤ ‖hilbertTensorMap (ContinuousLinearMap.adjoint U2) (ContinuousLinearMap.id ℝ ℰ)‖ *
            ‖F.f3 ∘L hilbertTensorMap U1 (ContinuousLinearMap.id ℝ 𝒞)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖hilbertTensorMap (ContinuousLinearMap.adjoint U2) (ContinuousLinearMap.id ℝ ℰ)‖ *
            (‖F.f3‖ * ‖hilbertTensorMap U1 (ContinuousLinearMap.id ℝ 𝒞)‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖ContinuousLinearMap.adjoint U2‖ * (‖F.f3‖ * ‖U1‖) := by
          gcongr
          · exact norm_hilbertTensorMap_id_le _
          · exact norm_hilbertTensorMap_id_le _
      _ = ‖U1‖ * ‖U2‖ * ‖F.f3‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]; ring
  · rw [flattening_pullback_f4 H U1 U2 F Ftilde]
    calc ‖hilbertTensorMap (ContinuousLinearMap.adjoint U1) (ContinuousLinearMap.id ℝ ℰ) ∘L
            F.f4 ∘L hilbertTensorMap U2 (ContinuousLinearMap.id ℝ 𝒞)‖
        ≤ ‖hilbertTensorMap (ContinuousLinearMap.adjoint U1) (ContinuousLinearMap.id ℝ ℰ)‖ *
            ‖F.f4 ∘L hilbertTensorMap U2 (ContinuousLinearMap.id ℝ 𝒞)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖hilbertTensorMap (ContinuousLinearMap.adjoint U1) (ContinuousLinearMap.id ℝ ℰ)‖ *
            (‖F.f4‖ * ‖hilbertTensorMap U2 (ContinuousLinearMap.id ℝ 𝒞)‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖ContinuousLinearMap.adjoint U1‖ * (‖F.f4‖ * ‖U2‖) := by
          gcongr
          · exact norm_hilbertTensorMap_id_le _
          · exact norm_hilbertTensorMap_id_le _
      _ = ‖U1‖ * ‖U2‖ * ‖F.f4‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]; ring

end BesselTransfer

end Papers.arxiv_2606_26065
