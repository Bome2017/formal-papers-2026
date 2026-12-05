module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhojan A. Rodriguez-Gil, César A. Uribe,
   "Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR",
   arXiv:2604.22138 (v2), https://arxiv.org/abs/2604.22138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_22138.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Initialization and Concentration Bounds for Effective Gains and Weight Norm

This module formalizes the Gaussian initialization model, sub-exponential / Chernoff concentration
machinery, Remark 1 (Section 2), and the initial-gain and norm-bound ingredients of Lemma 3 and
Remark 2 (Section 4) of Jhojan A. Rodriguez-Gil and César A. Uribe,
*Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR*
(`arXiv:2604.22138v2`, `main.tex`, up to `\end{document}`),
proved entirely under standard Lean axioms:

- Standard Gaussian cumulative distribution function `stdGaussianCDF`, independent Gaussian weight
  initialization `IsGaussianInit`, canonical product-space construction `exists_isGaussianInit`,
  standardized Gaussian coordinates `stdW` and `stdV`, and i.i.d. Chernoff tail bounds
  `chernoff_iid_sum`.
- Lemma 3 (`lemma_initialization`, `prob_initial_gains_mem_stabilizingSet`): high-probability
  membership of the initial effective gains `effectiveGains K₀ w₀ v₀` in `stabilizingSet a b δ`
  for a stabilizing baseline gain `K₀` satisfying `|a + b * K₀| ≤ 1 - δ₀` (Assumption 1).
- Lemma 3 (`lemma_initialization`, `prob_initial_norm_sq_le`): high-probability Euclidean norm
  bound `∑ j, (w₀ j ^ 2 + v₀ j ^ 2) ≤ R ^ 2`.
- Remark 1 (`remark_width_free`, `integral_sum_init_norm_sq`): expected total squared weight norm
  `∫ ω, ∑ j, (w₀ j ω ^ 2 + v₀ j ω ^ 2) ∂P = α + β` (specializing to `β⁻¹ ^ 2 + β` for `α = β⁻²`).
- Remark 2 (`remark_relu_subgradient`, `ae_init_w_ne_zero`): almost-sure nonvanishing of initial
  first-layer weights `∀ᵐ ω ∂P, ∀ j : Fin m, w₀ j ω ≠ 0`.

## Main declarations

- `Papers.«arxiv-2604.22138».stdGaussianCDF`,
  `Papers.«arxiv-2604.22138».IsGaussianInit`,
  `Papers.«arxiv-2604.22138».exists_isGaussianInit`,
  `Papers.«arxiv-2604.22138».stdW`,
  `Papers.«arxiv-2604.22138».stdV`,
  `Papers.«arxiv-2604.22138».chernoff_iid_sum`.
- `Papers.«arxiv-2604.22138».prob_initial_gains_mem_stabilizingSet`.
- `Papers.«arxiv-2604.22138».prob_initial_norm_sq_le`.
- `Papers.«arxiv-2604.22138».integral_sum_init_norm_sq`.
- `Papers.«arxiv-2604.22138».ae_init_w_ne_zero`.

## Source correspondence

- `main.tex` (Section 2 & Section 4 `\label{section_weights_level}`):
  - Remark 1 `\label{remark_width_free}`: `integral_sum_init_norm_sq`.
  - Gaussian initialization model (`w_{j,0} ~ 𝒩(0, β/m)`, `v_{j,0} ~ 𝒩(0, α/m)`):
    `stdGaussianCDF`, `IsGaussianInit`, `exists_isGaussianInit`.
  - Lemma 3 `\label{lemma_initialization}`, Eq. `\label{eq_good_event}` (initial gain stability
    and total squared norm concentration): `prob_initial_gains_mem_stabilizingSet`,
    `prob_initial_norm_sq_le`.
  - Remark 2 `\label{remark_relu_subgradient}`: `ae_init_w_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace Papers.arxiv_2604_22138

/-! ### Standard Gaussian CDF and independent Gaussian initialization -/

/-- Cumulative distribution function `Φ(x)` of the standard normal distribution `𝒩(0, 1)`. -/
def stdGaussianCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Defining formula for `stdGaussianCDF`. -/
theorem stdGaussianCDF_def (x : ℝ) :
    stdGaussianCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := rfl

/-- Nonnegativity of `stdGaussianCDF`. -/
theorem stdGaussianCDF_nonneg (x : ℝ) : 0 ≤ stdGaussianCDF x :=
  cdf_nonneg _ x

/-- Upper bound `stdGaussianCDF x ≤ 1`. -/
theorem stdGaussianCDF_le_one (x : ℝ) : stdGaussianCDF x ≤ 1 :=
  cdf_le_one _ x

/-- Monotonicity of `stdGaussianCDF`. -/
theorem monotone_stdGaussianCDF : Monotone stdGaussianCDF :=
  monotone_cdf _

/-- Real-measure evaluation `stdGaussianCDF x = (gaussianReal 0 1).real (Iic x)`. -/
theorem stdGaussianCDF_eq_real (x : ℝ) :
    stdGaussianCDF x = (gaussianReal 0 1).real (Iic x) :=
  cdf_eq_real _ x

/-- Symmetry identity `Φ(-x) = 1 - Φ(x)` for the standard Gaussian CDF. -/
theorem stdGaussianCDF_neg (x : ℝ) :
    stdGaussianCDF (-x) = 1 - stdGaussianCDF x := by
  let γ : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have hmap : γ.map (fun y : ℝ ↦ -y) = γ := by
    simpa [γ] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg_eq : γ.real (Iic (-x)) = γ.real (Ici x) := by
    conv_lhs => rw [← hmap]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1
    ext y
    simp
  have hIci : γ.real (Ici x) = γ.real (Ioi x) := by
    rw [← Ioi_union_left, measureReal_union (by simp) (measurableSet_singleton x)]
    simp [measureReal_def]
  have huniv : γ.real (Iic x) + γ.real (Ioi x) = 1 := by
    have hdisj : Disjoint (Iic x) (Ioi x) := Set.Iic_disjoint_Ioi le_rfl
    rw [← measureReal_union hdisj measurableSet_Ioi, Iic_union_Ioi, probReal_univ]
  rw [stdGaussianCDF_eq_real, stdGaussianCDF_eq_real, hneg_eq, hIci]
  linarith

/-- Independent Gaussian initialization of width `m`: `w_{j,0} ~ 𝒩(0, β/m)` and
`v_{j,0} ~ 𝒩(0, α/m)` independently for `j = 0, …, m - 1`, with `α, β > 0` and `m > 0`. -/
def IsGaussianInit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (α β : ℝ) (w₀ v₀ : Fin m → Ω → ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 < m ∧
    (∀ j : Fin m, HasLaw (w₀ j) (gaussianReal 0 (β / m).toNNReal) P) ∧
    (∀ j : Fin m, HasLaw (v₀ j) (gaussianReal 0 (α / m).toNNReal) P) ∧
    iIndepFun (Sum.elim w₀ v₀) P

/-- Defining formula for `IsGaussianInit`. -/
theorem isGaussianInit_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (α β : ℝ) (w₀ v₀ : Fin m → Ω → ℝ) :
    IsGaussianInit P α β w₀ v₀ =
      (0 < α ∧ 0 < β ∧ 0 < m ∧
        (∀ j : Fin m, HasLaw (w₀ j) (gaussianReal 0 (β / m).toNNReal) P) ∧
        (∀ j : Fin m, HasLaw (v₀ j) (gaussianReal 0 (α / m).toNNReal) P) ∧
        iIndepFun (Sum.elim w₀ v₀) P) := rfl

/-- Characterization of `IsGaussianInit`. -/
@[simp, grind =]
theorem isGaussianInit_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (α β : ℝ) (w₀ v₀ : Fin m → Ω → ℝ) :
    IsGaussianInit P α β w₀ v₀ ↔
      0 < α ∧ 0 < β ∧ 0 < m ∧
        (∀ j : Fin m, HasLaw (w₀ j) (gaussianReal 0 (β / m).toNNReal) P) ∧
        (∀ j : Fin m, HasLaw (v₀ j) (gaussianReal 0 (α / m).toNNReal) P) ∧
        iIndepFun (Sum.elim w₀ v₀) P := Iff.rfl

/-- Canonical product-space existence of an independent Gaussian initialization for any
`0 < α`, `0 < β`, and `0 < m`. -/
theorem exists_isGaussianInit {α β : ℝ} {m : ℕ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (w₀ v₀ : Fin m → Ω → ℝ), IsGaussianInit P α β w₀ v₀ := by
  let μ : Fin m ⊕ Fin m → Measure ℝ :=
    Sum.elim (fun _ ↦ gaussianReal 0 (β / m).toNNReal)
      (fun _ ↦ gaussianReal 0 (α / m).toNNReal)
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by
    cases i <;> dsimp [μ] <;> infer_instance
  refine ⟨(Fin m ⊕ Fin m) → ℝ, inferInstance, Measure.pi μ, inferInstance,
    fun j ω ↦ ω (Sum.inl j), fun j ω ↦ ω (Sum.inr j), hα, hβ, hm, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval μ (Sum.inl j)).map_eq⟩
  · intro j
    exact ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval μ (Sum.inr j)).map_eq⟩
  · have hind := iIndepFun_pi (μ := μ) (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
    have heq : (fun (i : Fin m ⊕ Fin m) (ω : (Fin m ⊕ Fin m) → ℝ) ↦ ω i) =
        Sum.elim (fun j ω ↦ ω (Sum.inl j)) (fun j ω ↦ ω (Sum.inr j)) := by
      ext i ω
      cases i <;> rfl
    rwa [← heq]

/-! ### Standardization, Gaussian MGF, and Chernoff helpers -/

/-- Standardized first-layer weight `Z^w_j = w_{j,0} / √(β / m)`. -/
def stdW {Ω : Type*} {m : ℕ} (β : ℝ) (w₀ : Fin m → Ω → ℝ)
    (j : Fin m) (ω : Ω) : ℝ :=
  w₀ j ω / Real.sqrt (β / m)

/-- Defining formula for `stdW`. -/
theorem stdW_def {Ω : Type*} {m : ℕ} (β : ℝ) (w₀ : Fin m → Ω → ℝ)
    (j : Fin m) (ω : Ω) :
    stdW β w₀ j ω = w₀ j ω / Real.sqrt (β / m) := rfl

/-- Standardized second-layer weight `Z^v_j = v_{j,0} / √(α / m)`. -/
def stdV {Ω : Type*} {m : ℕ} (α : ℝ) (v₀ : Fin m → Ω → ℝ)
    (j : Fin m) (ω : Ω) : ℝ :=
  v₀ j ω / Real.sqrt (α / m)

/-- Defining formula for `stdV`. -/
theorem stdV_def {Ω : Type*} {m : ℕ} (α : ℝ) (v₀ : Fin m → Ω → ℝ)
    (j : Fin m) (ω : Ω) :
    stdV α v₀ j ω = v₀ j ω / Real.sqrt (α / m) := rfl

/-- Rescaling identity `w_{j,0} = √(β / m) * stdW β w₀ j ω` when `0 < β` and `0 < m`. -/
theorem w₀_eq_mul_stdW {Ω : Type*} {m : ℕ} {β : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (w₀ : Fin m → Ω → ℝ) (j : Fin m) (ω : Ω) :
    w₀ j ω = Real.sqrt (β / m) * stdW β w₀ j ω := by
  have hpos : 0 < Real.sqrt (β / m) := Real.sqrt_pos.mpr (div_pos hβ (Nat.cast_pos.mpr hm))
  rw [stdW_def, mul_div_cancel₀ _ hpos.ne']

/-- Rescaling identity `v_{j,0} = √(α / m) * stdV α v₀ j ω` when `0 < α` and `0 < m`. -/
theorem v₀_eq_mul_stdV {Ω : Type*} {m : ℕ} {α : ℝ} (hα : 0 < α) (hm : 0 < m)
    (v₀ : Fin m → Ω → ℝ) (j : Fin m) (ω : Ω) :
    v₀ j ω = Real.sqrt (α / m) * stdV α v₀ j ω := by
  have hpos : 0 < Real.sqrt (α / m) := Real.sqrt_pos.mpr (div_pos hα (Nat.cast_pos.mpr hm))
  rw [stdV_def, mul_div_cancel₀ _ hpos.ne']

/-- Each standardized coordinate `stdW β w₀ j` is standard normal `𝒩(0, 1)`. -/
theorem hasLaw_stdW {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {α β : ℝ} {w₀ v₀ : Fin m → Ω → ℝ} (hinit : IsGaussianInit P α β w₀ v₀) (j : Fin m) :
    HasLaw (stdW β w₀ j) (gaussianReal 0 1) P := by
  rcases hinit with ⟨_, hβ, hm, hw, _, _⟩
  have hdiv := gaussianReal_div_const (hw j) (Real.sqrt (β / m))
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos : 0 < β / m := div_pos hβ hmpos
  have hv : (β / m).toNNReal / ⟨Real.sqrt (β / m) ^ 2, sq_nonneg _⟩ = 1 := by
    apply NNReal.eq
    change ((β / m).toNNReal : ℝ) / Real.sqrt (β / m) ^ 2 = 1
    rw [Real.coe_toNNReal _ hpos.le, Real.sq_sqrt hpos.le, div_self hpos.ne']
  have hzero : (0 : ℝ) / Real.sqrt (β / m) = 0 := zero_div _
  have hfn : stdW β w₀ j = fun ω ↦ w₀ j ω / Real.sqrt (β / m) := rfl
  rw [hfn, ← hzero, ← hv]
  exact hdiv

/-- Each standardized coordinate `stdV α v₀ j` is standard normal `𝒩(0, 1)`. -/
theorem hasLaw_stdV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {α β : ℝ} {w₀ v₀ : Fin m → Ω → ℝ} (hinit : IsGaussianInit P α β w₀ v₀) (j : Fin m) :
    HasLaw (stdV α v₀ j) (gaussianReal 0 1) P := by
  rcases hinit with ⟨hα, _, hm, _, hv_law, _⟩
  have hdiv := gaussianReal_div_const (hv_law j) (Real.sqrt (α / m))
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos : 0 < α / m := div_pos hα hmpos
  have hv : (α / m).toNNReal / ⟨Real.sqrt (α / m) ^ 2, sq_nonneg _⟩ = 1 := by
    apply NNReal.eq
    change ((α / m).toNNReal : ℝ) / Real.sqrt (α / m) ^ 2 = 1
    rw [Real.coe_toNNReal _ hpos.le, Real.sq_sqrt hpos.le, div_self hpos.ne']
  have hzero : (0 : ℝ) / Real.sqrt (α / m) = 0 := zero_div _
  have hfn : stdV α v₀ j = fun ω ↦ v₀ j ω / Real.sqrt (α / m) := rfl
  rw [hfn, ← hzero, ← hv]
  exact hdiv

/-- Joint independence of all `2m` standardized coordinates `(stdW β w₀, stdV α v₀)`. -/
theorem iIndepFun_std {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {α β : ℝ} {w₀ v₀ : Fin m → Ω → ℝ} (hinit : IsGaussianInit P α β w₀ v₀) :
    iIndepFun (Sum.elim (stdW β w₀) (stdV α v₀)) P := by
  rcases hinit with ⟨_, _, _, hw, hv, hind⟩
  let g : Fin m ⊕ Fin m → ℝ → ℝ :=
    Sum.elim (fun _ x ↦ x / Real.sqrt (β / m)) (fun _ x ↦ x / Real.sqrt (α / m))
  have hf : ∀ i, AEMeasurable (Sum.elim w₀ v₀ i) P := by
    intro i
    cases i with
    | inl j => exact (hw j).aemeasurable
    | inr j => exact (hv j).aemeasurable
  have hg : ∀ i, AEMeasurable (g i) (P.map (Sum.elim w₀ v₀ i)) := by
    intro i
    cases i <;> dsimp [g] <;> fun_prop
  have hcomp := hind.comp₀ g hf hg
  have heq : (fun i ↦ g i ∘ Sum.elim w₀ v₀ i) = Sum.elim (stdW β w₀) (stdV α v₀) := by
    ext i ω
    cases i <;> rfl
  rwa [heq] at hcomp

/-- Each standardized pair `(stdW β w₀ j, stdV α v₀ j)` has product law `𝒩(0, 1) ⊗ 𝒩(0, 1)`. -/
theorem hasLaw_stdPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {α β : ℝ} {w₀ v₀ : Fin m → Ω → ℝ} (hinit : IsGaussianInit P α β w₀ v₀) (j : Fin m) :
    HasLaw (fun ω ↦ (stdW β w₀ j ω, stdV α v₀ j ω))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) P := by
  have hZw := hasLaw_stdW hinit j
  have hZv := hasLaw_stdV hinit j
  have hind := (iIndepFun_std hinit).indepFun (Sum.inl_ne_inr (a := j) (b := j))
  have : IsProbabilityMeasure P := (iIndepFun_std hinit).isProbabilityMeasure
  refine ⟨hZw.aemeasurable.prodMk hZv.aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hZw.aemeasurable hZv.aemeasurable).mp hind,
    hZw.map_eq, hZv.map_eq]

/-- Measurable functions `φ j (stdW β w₀ j, stdV α v₀ j)` across neurons `j : Fin m` are mutually
independent under `IsGaussianInit`. -/
theorem iIndepFun_stdPair_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {α β : ℝ} {w₀ v₀ : Fin m → Ω → ℝ} (hinit : IsGaussianInit P α β w₀ v₀)
    {φ : Fin m → ℝ × ℝ → ℝ} (hφ : ∀ j, Measurable (φ j)) :
    iIndepFun (fun j ω ↦ φ j (stdW β w₀ j ω, stdV α v₀ j ω)) P := by
  have hZ := iIndepFun_std hinit
  have hZaem : ∀ i, AEMeasurable (Sum.elim (stdW β w₀) (stdV α v₀) i) P := by
    intro i
    cases i with
    | inl j => exact (hasLaw_stdW hinit j).aemeasurable
    | inr j => exact (hasLaw_stdV hinit j).aemeasurable
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert j S hjS ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hjS,
      ← ih (fun k hk ↦ hsets k (by simp [hk]))]
    let A : Finset (Fin m ⊕ Fin m) := {Sum.inl j, Sum.inr j}
    let B : Finset (Fin m ⊕ Fin m) := S.image Sum.inl ∪ S.image Sum.inr
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
        Finset.mem_image] at hxA hxB
      rcases hxA with rfl | rfl <;> rcases hxB with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
      · exact hjS (h ▸ hk)
      · exact hjS (h ▸ hk)
    have hindAB := hZ.indepFun_finset₀ A B hAB hZaem
    let fA : (A → ℝ) → ℝ := fun g ↦
      φ j (g ⟨Sum.inl j, by simp [A]⟩, g ⟨Sum.inr j, by simp [A]⟩)
    let fB : (B → ℝ) → (S → ℝ) := fun g k ↦
      φ k.1 (g ⟨Sum.inl k.1, by simp [B, k.2]⟩, g ⟨Sum.inr k.1, by simp [B, k.2]⟩)
    have hfA : Measurable fA :=
      (hφ j).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    have hfB : Measurable fB :=
      Measurable.of_eval fun k ↦
        (hφ k.1).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    have hind_comp := hindAB.comp hfA hfB
    have hE1 : MeasurableSet (sets j) := hsets j (by simp)
    have hE2 : MeasurableSet (Set.univ.pi fun k : S ↦ sets k.1) :=
      MeasurableSet.univ_pi fun k ↦ hsets k.1 (by simp [k.2])
    have hinter := hind_comp.measure_inter_preimage_eq_mul (sets j)
      (Set.univ.pi fun k : S ↦ sets k.1) hE1 hE2
    have hpre2 : ((fB ∘ fun ω (b : B) ↦ Sum.elim (stdW β w₀) (stdV α v₀) b.1 ω) ⁻¹'
        Set.univ.pi fun k : S ↦ sets k.1) =
        ⋂ k ∈ S, (fun ω ↦ φ k (stdW β w₀ k ω, stdV α v₀ k ω)) ⁻¹' sets k := by
      ext ω
      simp [fB]
    rw [hpre2] at hinter
    exact hinter

/-- i.i.d. Chernoff upper tail bound: if `X_0, …, X_{m-1}` are independent with common law `ν`
and `exp (-t * ε) * mgf id ν t ≤ r` for `t ≥ 0`, then `P {ε * m ≤ ∑ j, X j} ≤ r ^ m`. -/
theorem chernoff_iid_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : Fin m → Ω → ℝ}
    (hind : iIndepFun X P) (hmeas : ∀ j, AEMeasurable (X j) P)
    {ν : Measure ℝ} (hlaw : ∀ j, HasLaw (X j) ν P)
    {t ε r : ℝ} (ht : 0 ≤ t) (hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν)
    (hr : Real.exp (-t * ε) * mgf id ν t ≤ r) :
    P.real {ω | ε * m ≤ ∑ j : Fin m, X j ω} ≤ r ^ m := by
  have hint_X : ∀ j, Integrable (fun ω ↦ Real.exp (t * X j ω)) P := fun j ↦
    (hlaw j).integrable_comp hint
  have hint_sum : Integrable (fun ω ↦ Real.exp (t * ∑ j : Fin m, X j ω)) P := by
    have hmk : ∀ j, Measurable ((hmeas j).mk (X j)) := fun j ↦ (hmeas j).measurable_mk
    have hind_mk : iIndepFun (fun j ↦ (hmeas j).mk (X j)) P :=
      hind.congr fun j ↦ (hmeas j).ae_eq_mk
    have hint_mk : ∀ j ∈ Finset.univ,
        Integrable (fun ω ↦ Real.exp (t * (hmeas j).mk (X j) ω)) P := by
      intro j _
      refine (hint_X j).congr ?_
      filter_upwards [(hmeas j).ae_eq_mk] with ω hω
      simp [hω]
    have hsum_mk := hind_mk.integrable_exp_mul_sum hmk hint_mk
    refine hsum_mk.congr ?_
    have hae_all : ∀ᵐ ω ∂P, ∀ j : Fin m, (hmeas j).mk (X j) ω = X j ω :=
      ae_all_iff.mpr fun j ↦ (hmeas j).ae_eq_mk.symm
    filter_upwards [hae_all] with ω hω
    simp [hω]
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω ↦ ∑ j : Fin m, X j ω)
    (ε * m) ht hint_sum
  have hmgf_sum : mgf (fun ω ↦ ∑ j : Fin m, X j ω) P t = (mgf id ν t) ^ m := by
    have h1 : (fun ω ↦ ∑ j : Fin m, X j ω) = ∑ j ∈ (Finset.univ : Finset (Fin m)), X j := by
      ext ω
      simp
    rw [h1, hind.mgf_sum₀ hmeas]
    have hterm : ∀ j : Fin m, mgf (X j) P t = mgf id ν t := by
      intro j
      rw [← mgf_id_map (hmeas j), (hlaw j).map_eq]
    simp [hterm]
  rw [hmgf_sum] at hchernoff
  refine hchernoff.trans ?_
  have hexp_eq : Real.exp (-t * (ε * m)) = (Real.exp (-t * ε)) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp_eq, ← mul_pow]
  have hnonneg : 0 ≤ Real.exp (-t * ε) * mgf id ν t :=
    mul_nonneg (Real.exp_nonneg _) mgf_nonneg
  exact pow_le_pow_left₀ hnonneg hr m

/-- Integrability of `x ↦ exp (u * x ^ 2)` under the standard Gaussian `𝒩(0, 1)` for `u < 1 / 2`. -/
theorem integrable_exp_mul_sq_gaussianReal {u : ℝ} (hu : u < 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (u * x ^ 2)) (gaussianReal 0 1) := by
  have hmem : u ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure 1) := by
    rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure zero_lt_one]
    exact hu
  have hint_chi : Integrable (fun y : ℝ ↦ Real.exp (u * y))
      (TauCeti.Probability.chiSquaredMeasure 1) := by
    simpa [integrableExpSet, id_def] using hmem
  rw [← TauCeti.Probability.gaussianReal_map_sq] at hint_chi
  exact (integrable_map_measure hint_chi.aestronglyMeasurable
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable).mp hint_chi

/-- Closed-form Gaussian quadratic MGF `∫ exp (u * x ^ 2) ∂𝒩(0, 1) = (1 - 2 * u) ^ (-1 / 2)` for
`u < 1 / 2`. -/
theorem integral_exp_mul_sq_gaussianReal {u : ℝ} (hu : u < 1 / 2) :
    ∫ x : ℝ, Real.exp (u * x ^ 2) ∂gaussianReal 0 1 = (1 - 2 * u) ^ (-(1 / 2 : ℝ)) := by
  have hmgf := TauCeti.Probability.mgf_id_chiSquaredMeasure (k := 1) zero_le_one
    (by simpa [one_div] using hu)
  rw [← TauCeti.Probability.gaussianReal_map_sq, mgf_id_map (by fun_prop)] at hmgf
  simpa [mgf, id_def] using hmgf

/-- Joint bivariate Gaussian quadratic exponential integrability under `𝒩(0, 1) ⊗ 𝒩(0, 1)`. -/
theorem integrable_exp_weighted_sq {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t < 1 / (2 * max α β)) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (β * p.1 ^ 2 + α * p.2 ^ 2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hM : 0 < max α β := lt_max_of_lt_left hα
  have htβ : t * β < 1 / 2 := by
    have : t * (2 * max α β) < 1 := (lt_div_iff₀ (by positivity)).mp ht
    nlinarith [le_max_right α β]
  have htα : t * α < 1 / 2 := by
    have : t * (2 * max α β) < 1 := (lt_div_iff₀ (by positivity)).mp ht
    nlinarith [le_max_left α β]
  have heq : (fun p : ℝ × ℝ ↦ Real.exp (t * (β * p.1 ^ 2 + α * p.2 ^ 2))) =
      fun p : ℝ × ℝ ↦ Real.exp ((t * β) * p.1 ^ 2) * Real.exp ((t * α) * p.2 ^ 2) := by
    ext p
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact (integrable_exp_mul_sq_gaussianReal htβ).mul_prod (integrable_exp_mul_sq_gaussianReal htα)

/-- Any Borel predicate on `(Fin m → ℝ) × (Fin m → ℝ)` pulls back to a `NullMeasurableSet` under
`IsGaussianInit`. -/
theorem nullMeasurableSet_init_pred {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {α β : ℝ} {w₀ v₀ : Fin m → Ω → ℝ} (hinit : IsGaussianInit P α β w₀ v₀)
    (Q : (Fin m → ℝ) × (Fin m → ℝ) → Prop)
    (hQ : MeasurableSet {p : (Fin m → ℝ) × (Fin m → ℝ) | Q p}) :
    NullMeasurableSet {ω | Q (fun j ↦ w₀ j ω, fun j ↦ v₀ j ω)} P := by
  rcases hinit with ⟨_, _, _, hw, hv, _⟩
  have hae : AEMeasurable (fun ω ↦ (fun j ↦ w₀ j ω, fun j ↦ v₀ j ω)) P :=
    (aemeasurable_pi_iff.mpr fun j ↦ (hw j).aemeasurable).prodMk
      (aemeasurable_pi_iff.mpr fun j ↦ (hv j).aemeasurable)
  exact hae.nullMeasurable hQ

/-- Threshold width `m₀` above which `B ≤ Real.exp (c * m)` for any `B : ℝ` and `c > 0`. -/
theorem exists_nat_exp_ge (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → B ≤ Real.exp (c * m) := by
  have htend : Tendsto (fun m : ℕ ↦ Real.exp (c * (m : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop B)
  exact ⟨m₀, fun m hm ↦ hm₀ m hm⟩

/-! ### Lemma 3 (`lemma_initialization`): Initial effective gains stability -/

private lemma integrable_exp_reluProd {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1 / 2) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (s * p.2 * max 0 p.1)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hint1 : Integrable (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x ^ 2)) γ :=
    integrable_exp_mul_sq_gaussianReal (by norm_num)
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      Real.exp ((1 / 4 : ℝ) * p.1 ^ 2) * Real.exp ((1 / 4 : ℝ) * p.2 ^ 2)) (γ.prod γ) :=
    hint1.mul_prod hint1
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmax : |max 0 p.1| ≤ |p.1| := by
    rcases le_total 0 p.1 with h | h
    · simp [max_eq_right h, abs_of_nonneg h]
    · simp [max_eq_left h]
  have habs : t * (s * p.2 * max 0 p.1) ≤ (1 / 2 : ℝ) * (|p.1| * |p.2|) := by
    calc
      t * (s * p.2 * max 0 p.1) ≤ |t * (s * p.2 * max 0 p.1)| := le_abs_self _
      _ = |t| * (|s| * |p.2| * |max 0 p.1|) := by simp [abs_mul]
      _ ≤ (1 / 2 : ℝ) * (1 * |p.2| * |p.1|) := by gcongr
      _ = (1 / 2 : ℝ) * (|p.1| * |p.2|) := by ring
  have hsq : |p.1| * |p.2| ≤ (p.1 ^ 2 + p.2 ^ 2) / 2 := by
    have : 0 ≤ (|p.1| - |p.2|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs p.1, sq_abs p.2]
  linarith

private lemma mgf_reluProd_le {s t : ℝ} (hs : s ^ 2 = 1) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    mgf id (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ s * p.2 * max 0 p.1)) t ≤ Real.exp ((2 / 3 : ℝ) * t ^ 2) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have ht_abs : |t| ≤ 1 / 2 := by rwa [abs_of_nonneg ht0]
  have hs_abs : |s| ≤ 1 := by
    have : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  have hint_prod := integrable_exp_reluProd hs_abs ht_abs
  rw [mgf_id_map (by fun_prop), mgf, MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ x : ℝ,
      (∫ y : ℝ, Real.exp (t * (s * y * max 0 x)) ∂γ) ≤ Real.exp ((t ^ 2 / 2) * x ^ 2) := by
    intro x
    have heq : (fun y : ℝ ↦ Real.exp (t * (s * y * max 0 x))) =
        fun y : ℝ ↦ Real.exp ((t * s * max 0 x) * y) := by
      ext y
      ring_nf
    have hmgf : ∫ y : ℝ, Real.exp ((t * s * max 0 x) * y) ∂γ =
        Real.exp (0 * (t * s * max 0 x) + (1 : ℝ≥0) * (t * s * max 0 x) ^ 2 / 2) :=
      congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (t * s * max 0 x)
    rw [heq, hmgf]
    refine Real.exp_le_exp.mpr ?_
    have hmax_sq : max 0 x ^ 2 ≤ x ^ 2 := by
      rcases le_total 0 x with h | h
      · simp [max_eq_right h]
      · simp [max_eq_left h, sq_nonneg x]
    have hsq_eq : 0 * (t * s * max 0 x) + (1 : ℝ≥0) * (t * s * max 0 x) ^ 2 / 2 =
        (t ^ 2 / 2) * max 0 x ^ 2 := by
      calc
        0 * (t * s * max 0 x) + (1 : ℝ≥0) * (t * s * max 0 x) ^ 2 / 2
            = (t ^ 2 * s ^ 2 * max 0 x ^ 2) / 2 := by norm_num; ring
        _ = (t ^ 2 / 2) * max 0 x ^ 2 := by rw [hs]; ring
    rw [hsq_eq]
    exact mul_le_mul_of_nonneg_left hmax_sq (by positivity)
  have ht2 : t ^ 2 / 2 < 1 / 2 := by nlinarith
  have hint_outer : Integrable (fun x : ℝ ↦ Real.exp ((t ^ 2 / 2) * x ^ 2)) γ :=
    integrable_exp_mul_sq_gaussianReal ht2
  have hmono := integral_mono hint_prod.integral_prod_left hint_outer hinner
  refine hmono.trans ?_
  rw [integral_exp_mul_sq_gaussianReal ht2]
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hsub : 1 - 2 * (t ^ 2 / 2) = 1 - t ^ 2 := by ring
  rw [hsub, Real.rpow_neg h1t.le, ← Real.inv_rpow h1t.le]
  have hinv_le : (1 - t ^ 2)⁻¹ ≤ Real.exp ((4 / 3 : ℝ) * t ^ 2) := by
    have h1 : (1 - t ^ 2)⁻¹ ≤ 1 + (4 / 3 : ℝ) * t ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ h1t]
      have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [sq_nonneg t, ht2_le]
    exact h1.trans (by linarith [Real.add_one_le_exp ((4 / 3 : ℝ) * t ^ 2)])
  calc
    ((1 - t ^ 2)⁻¹) ^ (1 / 2 : ℝ) ≤ (Real.exp ((4 / 3 : ℝ) * t ^ 2)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (inv_nonneg.mpr h1t.le) hinv_le (by norm_num)
    _ = Real.exp ((2 / 3 : ℝ) * t ^ 2) := by
      rw [← Real.exp_mul]
      congr 1
      ring

private lemma prob_sum_reluProd_ge_le {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {m : ℕ} {α β : ℝ} {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P α β w₀ v₀ →
      ∀ (s flip : ℝ), s ^ 2 = 1 → flip ^ 2 = 1 →
        P.real {ω | ε * m ≤
          ∑ j : Fin m, s * stdV α v₀ j ω * max 0 (flip * stdW β w₀ j ω)} ≤
          Real.exp (-c * m) := by
  let t : ℝ := min (1 / 2) (3 * ε / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  have ht_eps : (2 / 3 : ℝ) * t ≤ ε / 2 := by
    have : t ≤ 3 * ε / 4 := min_le_right _ _
    linarith
  let c : ℝ := t * ε / 2
  refine ⟨c, by positivity, fun {Ω} _ {P} _ {m} {α β} {w₀ v₀} hinit s flip hs hflip ↦ ?_⟩
  let γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let φ : ℝ × ℝ → ℝ := fun p ↦ s * p.2 * max 0 (flip * p.1)
  have hφ_meas : Measurable φ := by fun_prop
  have hind : iIndepFun (fun j ω ↦ φ (stdW β w₀ j ω, stdV α v₀ j ω)) P :=
    iIndepFun_stdPair_comp hinit (fun _ ↦ hφ_meas)
  have hlaw : ∀ j : Fin m, HasLaw (fun ω ↦ φ (stdW β w₀ j ω, stdV α v₀ j ω)) (γ₂.map φ) P :=
    fun j ↦ HasLaw.comp ⟨hφ_meas.aemeasurable, rfl⟩ (hasLaw_stdPair hinit j)
  have hmeas : ∀ j : Fin m, AEMeasurable (fun ω ↦ φ (stdW β w₀ j ω, stdV α v₀ j ω)) P :=
    fun j ↦ (hlaw j).aemeasurable
  let Rflip : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ ↦ flip * x) id
  have hRflip_mp : MeasurePreserving Rflip γ₂ γ₂ := by
    have h1 : (gaussianReal 0 1).map (fun x : ℝ ↦ flip * x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext
        simp [hflip]
    refine ⟨by fun_prop, ?_⟩
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, h1, Measure.map_id]
  have hmap_eq : γ₂.map φ = γ₂.map (fun p : ℝ × ℝ ↦ s * p.2 * max 0 p.1) := by
    have hcomp : φ = (fun p : ℝ × ℝ ↦ s * p.2 * max 0 p.1) ∘ Rflip := by
      ext p
      simp [φ, Rflip]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hRflip_mp.map_eq]
  have hs_abs : |s| ≤ 1 := by
    have : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  have ht_abs : |t| ≤ 1 / 2 := by rwa [abs_of_nonneg ht_pos.le]
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (γ₂.map φ) := by
    rw [hmap_eq]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
      (integrable_exp_reluProd hs_abs ht_abs)
  have hr : Real.exp (-t * ε) * mgf id (γ₂.map φ) t ≤ Real.exp (-c) := by
    rw [hmap_eq]
    calc
      Real.exp (-t * ε) * mgf id (γ₂.map fun p : ℝ × ℝ ↦ s * p.2 * max 0 p.1) t
          ≤ Real.exp (-t * ε) * Real.exp ((2 / 3 : ℝ) * t ^ 2) :=
            mul_le_mul_of_nonneg_left (mgf_reluProd_le hs ht_pos.le ht_le) (Real.exp_nonneg _)
      _ = Real.exp (-t * ε + (2 / 3 : ℝ) * t ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-c) := by
            refine Real.exp_le_exp.mpr ?_
            have : (2 / 3 : ℝ) * t ^ 2 ≤ (ε / 2) * t := by nlinarith
            dsimp [c]
            linarith
  have hch := chernoff_iid_sum hind hmeas hlaw ht_pos.le hint_exp hr
  have hexp_m : (Real.exp (-c)) ^ m = Real.exp (-c * m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simpa [φ, hexp_m] using hch

private lemma residualGain1_eq_sum_std {Ω : Type*} {m : ℕ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) (w₀ v₀ : Fin m → Ω → ℝ) (ω : Ω) :
    residualGain1 (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) =
      (Real.sqrt (α * β) / m) *
        ∑ j : Fin m, stdV α v₀ j ω * max 0 (stdW β w₀ j ω) := by
  rw [residualGain1_def, posIndexSet, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hβm : 0 < β / m := div_pos hβ (Nat.cast_pos.mpr hm)
  have hαm : 0 < α / m := div_pos hα (Nat.cast_pos.mpr hm)
  have hscale : Real.sqrt (α / m) * Real.sqrt (β / m) = Real.sqrt (α * β) / m := by
    rw [← Real.sqrt_mul hαm.le, show (α / m) * (β / m) = (α * β) / (m : ℝ) ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg m)]
  split_ifs with hj
  · have hZw : 0 ≤ stdW β w₀ j ω :=
      div_nonneg hj.le (Real.sqrt_nonneg _)
    rw [w₀_eq_mul_stdW hβ hm w₀ j ω, v₀_eq_mul_stdV hα hm v₀ j ω, max_eq_right hZw]
    calc
      Real.sqrt (α / m) * stdV α v₀ j ω * (Real.sqrt (β / m) * stdW β w₀ j ω)
          = (Real.sqrt (α / m) * Real.sqrt (β / m)) * (stdV α v₀ j ω * stdW β w₀ j ω) := by ring
      _ = Real.sqrt (α * β) / m * (stdV α v₀ j ω * stdW β w₀ j ω) := by rw [hscale]
  · have hZw : stdW β w₀ j ω ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.mp hj) (Real.sqrt_nonneg _)
    simp [max_eq_left hZw]

private lemma residualGain2_eq_sum_std {Ω : Type*} {m : ℕ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) (w₀ v₀ : Fin m → Ω → ℝ) (ω : Ω) :
    residualGain2 (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) =
      -(Real.sqrt (α * β) / m) *
        ∑ j : Fin m, stdV α v₀ j ω * max 0 (-stdW β w₀ j ω) := by
  rw [residualGain2_def, negIndexSet, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hβm : 0 < β / m := div_pos hβ (Nat.cast_pos.mpr hm)
  have hαm : 0 < α / m := div_pos hα (Nat.cast_pos.mpr hm)
  have hscale : Real.sqrt (α / m) * Real.sqrt (β / m) = Real.sqrt (α * β) / m := by
    rw [← Real.sqrt_mul hαm.le, show (α / m) * (β / m) = (α * β) / (m : ℝ) ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg m)]
  split_ifs with hj
  · have hZw : 0 < -stdW β w₀ j ω :=
      neg_pos.mpr (div_neg_of_neg_of_pos hj (Real.sqrt_pos.mpr hβm))
    rw [w₀_eq_mul_stdW hβ hm w₀ j ω, v₀_eq_mul_stdV hα hm v₀ j ω, max_eq_right hZw.le]
    calc
      Real.sqrt (α / m) * stdV α v₀ j ω * (Real.sqrt (β / m) * stdW β w₀ j ω)
          = -(Real.sqrt (α / m) * Real.sqrt (β / m)) *
              (stdV α v₀ j ω * -stdW β w₀ j ω) := by ring
      _ = -(Real.sqrt (α * β) / m) * (stdV α v₀ j ω * -stdW β w₀ j ω) := by rw [hscale]
  · have hZw : -stdW β w₀ j ω ≤ 0 :=
      neg_nonpos.mpr (div_nonneg (not_lt.mp hj) (Real.sqrt_nonneg _))
    simp [max_eq_left hZw]

/-- **Lemma 3 (`lemma_initialization`, initial-gain stability event)**: for `b ≠ 0`, `δ < δ₀`,
baseline gain `K₀` with `|a + b * K₀| ≤ 1 - δ₀`, and `α, β > 0`, there exist `m₀ : ℕ` and
`C₁ > 0` such that for all `m ≥ m₀`, the Gaussian-initialized effective gains
`effectiveGains K₀ (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)` belong to `stabilizingSet a b δ` with
probability at least `1 - Real.exp (-C₁ * m)`. -/
theorem prob_initial_gains_mem_stabilizingSet {a b δ₀ δ α β : ℝ}
    (hb : b ≠ 0) (K₀ : ℝ) (hK₀ : |a + b * K₀| ≤ 1 - δ₀)
    (hδ_lt : δ < δ₀) (hα : 0 < α) (hβ : 0 < β) :
    ∃ m₀ : ℕ, ∃ C₁ > 0, ∀ (m : ℕ), m₀ ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P α β w₀ v₀ →
        1 - Real.exp (-C₁ * m) ≤
          P.real {ω | effectiveGains K₀ (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) ∈
            stabilizingSet a b δ} := by
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have hsab_pos : 0 < Real.sqrt (α * β) := Real.sqrt_pos.mpr (mul_pos hα hβ)
  let ε : ℝ := (δ₀ - δ) / (|b| * Real.sqrt (α * β))
  have hε : 0 < ε := div_pos (sub_pos.mpr hδ_lt) (mul_pos hb_pos hsab_pos)
  obtain ⟨c, hc_pos, hc_tail⟩ := prob_sum_reluProd_ge_le hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_exp_ge 4 (half_pos hc_pos)
  refine ⟨max 1 m₀, c / 2, half_pos hc_pos, fun m hm {Ω} _ {P} _ {w₀ v₀} hinit ↦ ?_⟩
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.one_pos ((le_max_left 1 m₀).trans hm)
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let S₁ : Fin m → Ω → ℝ := fun j ω ↦ stdV α v₀ j ω * max 0 (stdW β w₀ j ω)
  let S₂ : Fin m → Ω → ℝ := fun j ω ↦ stdV α v₀ j ω * max 0 (-stdW β w₀ j ω)
  let E₁ : Set Ω :=
    {ω | ε * m ≤ ∑ j : Fin m, (1 : ℝ) * stdV α v₀ j ω * max 0 ((1 : ℝ) * stdW β w₀ j ω)}
  let E₂ : Set Ω :=
    {ω | ε * m ≤ ∑ j : Fin m, (-1 : ℝ) * stdV α v₀ j ω * max 0 ((1 : ℝ) * stdW β w₀ j ω)}
  let E₃ : Set Ω :=
    {ω | ε * m ≤ ∑ j : Fin m, (1 : ℝ) * stdV α v₀ j ω * max 0 ((-1 : ℝ) * stdW β w₀ j ω)}
  let E₄ : Set Ω :=
    {ω | ε * m ≤ ∑ j : Fin m, (-1 : ℝ) * stdV α v₀ j ω * max 0 ((-1 : ℝ) * stdW β w₀ j ω)}
  let A : Set Ω :=
    {ω | effectiveGains K₀ (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) ∈ stabilizingSet a b δ}
  have hA_compl : Aᶜ ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    dsimp only [E₁, E₂, E₃, E₄, mem_ofPred_eq] at h1 h2 h3 h4
    have hsum1_abs : |∑ j : Fin m, S₁ j ω| ≤ ε * m := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hneg : ∑ j : Fin m, (-1 : ℝ) * stdV α v₀ j ω * max 0 ((1 : ℝ) * stdW β w₀ j ω) =
            -∑ j : Fin m, S₁ j ω := by simp [S₁, Finset.sum_neg_distrib]
        linarith [not_le.mp h2]
      · have hpos : ∑ j : Fin m, (1 : ℝ) * stdV α v₀ j ω * max 0 ((1 : ℝ) * stdW β w₀ j ω) =
            ∑ j : Fin m, S₁ j ω := by simp [S₁]
        linarith [not_le.mp h1]
    have hsum2_abs : |∑ j : Fin m, S₂ j ω| ≤ ε * m := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hneg : ∑ j : Fin m, (-1 : ℝ) * stdV α v₀ j ω * max 0 ((-1 : ℝ) * stdW β w₀ j ω) =
            -∑ j : Fin m, S₂ j ω := by simp [S₂, Finset.sum_neg_distrib]
        linarith [not_le.mp h4]
      · have hpos : ∑ j : Fin m, (1 : ℝ) * stdV α v₀ j ω * max 0 ((-1 : ℝ) * stdW β w₀ j ω) =
            ∑ j : Fin m, S₂ j ω := by simp [S₂]
        linarith [not_le.mp h3]
    have hK1_abs : |residualGain1 (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)| ≤ (δ₀ - δ) / |b| := by
      rw [residualGain1_eq_sum_std hα hβ hm_pos w₀ v₀ ω, abs_mul,
        abs_of_pos (div_pos hsab_pos hm_real)]
      calc
        Real.sqrt (α * β) / m * |∑ j : Fin m, S₁ j ω|
            ≤ Real.sqrt (α * β) / m * (ε * m) := by gcongr
        _ = (δ₀ - δ) / |b| := by
            dsimp [ε]
            field_simp [hm_real.ne', hb_pos.ne', hsab_pos.ne']
    have hK2_abs : |residualGain2 (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)| ≤ (δ₀ - δ) / |b| := by
      rw [residualGain2_eq_sum_std hα hβ hm_pos w₀ v₀ ω, abs_mul, abs_neg,
        abs_of_pos (div_pos hsab_pos hm_real)]
      calc
        Real.sqrt (α * β) / m * |∑ j : Fin m, S₂ j ω|
            ≤ Real.sqrt (α * β) / m * (ε * m) := by gcongr
        _ = (δ₀ - δ) / |b| := by
            dsimp [ε]
            field_simp [hm_real.ne', hb_pos.ne', hsab_pos.ne']
    apply hω
    simp only [A, mem_ofPred_eq, mem_stabilizingSet, effectiveGains_apply_zero,
      effectiveGains_apply_one, effectiveGain1_def, effectiveGain2_def]
    refine ⟨?_, ?_⟩
    · calc
        |a + b * (K₀ + residualGain1 (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω))|
            = |(a + b * K₀) + b * residualGain1 (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)| := by
              ring_nf
        _ ≤ |a + b * K₀| + |b * residualGain1 (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)| :=
              abs_add_le _ _
        _ = |a + b * K₀| + |b| * |residualGain1 (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)| := by
              rw [abs_mul]
        _ ≤ (1 - δ₀) + |b| * ((δ₀ - δ) / |b|) := by gcongr
        _ = 1 - δ := by field_simp [hb_pos.ne']; ring
    · calc
        |a + b * (K₀ + residualGain2 (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω))|
            = |(a + b * K₀) + b * residualGain2 (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)| := by
              ring_nf
        _ ≤ |a + b * K₀| + |b * residualGain2 (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)| :=
              abs_add_le _ _
        _ = |a + b * K₀| + |b| * |residualGain2 (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)| := by
              rw [abs_mul]
        _ ≤ (1 - δ₀) + |b| * ((δ₀ - δ) / |b|) := by gcongr
        _ = 1 - δ := by field_simp [hb_pos.ne']; ring
  have hA_null : NullMeasurableSet A P := by
    refine nullMeasurableSet_init_pred hinit
      (fun p ↦ effectiveGains K₀ p.1 p.2 ∈ stabilizingSet a b δ) ?_
    have hmeas_R1 : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ residualGain1 p.1 p.2 := by
      simp only [residualGain1_def, posIndexSet, Finset.sum_filter]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        (by fun_prop) measurable_const
    have hmeas_R2 : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ residualGain2 p.1 p.2 := by
      simp only [residualGain2_def, negIndexSet, Finset.sum_filter]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        (by fun_prop) measurable_const
    have hmeas_g :
        Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ effectiveGains K₀ p.1 p.2 := by
      simp only [effectiveGains_def, effectiveGain1_def, effectiveGain2_def, twoGain_def]
      exact (WithLp.measurable_toLp 2 _).comp
        (Measurable.of_eval fun i ↦ by
          fin_cases i
          · exact measurable_const.add hmeas_R1
          · exact measurable_const.add hmeas_R2)
    have hmeas_stab : MeasurableSet (stabilizingSet a b δ) := by
      have heq : stabilizingSet a b δ =
          {μ : EuclideanSpace ℝ (Fin 2) | |a + b * μ 0| ≤ 1 - δ} ∩
            {μ : EuclideanSpace ℝ (Fin 2) | |a + b * μ 1| ≤ 1 - δ} := by
        ext μ
        rfl
      rw [heq]
      exact (measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const)
    exact hmeas_g hmeas_stab
  have h1 := hc_tail hinit 1 1 (by norm_num) (by norm_num)
  have h2 := hc_tail hinit (-1) 1 (by norm_num) (by norm_num)
  have h3 := hc_tail hinit 1 (-1) (by norm_num) (by norm_num)
  have h4 := hc_tail hinit (-1) (-1) (by norm_num) (by norm_num)
  have hunion : P.real Aᶜ ≤ Real.exp (-(c / 2) * m) := by
    calc
      P.real Aᶜ ≤ P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄) := measureReal_mono hA_compl
      _ ≤ P.real (E₁ ∪ E₂ ∪ E₃) + P.real E₄ := measureReal_union_le (μ := P) _ _
      _ ≤ P.real (E₁ ∪ E₂) + P.real E₃ + P.real E₄ := by
            linarith [measureReal_union_le (μ := P) (E₁ ∪ E₂) E₃]
      _ ≤ P.real E₁ + P.real E₂ + P.real E₃ + P.real E₄ := by
            linarith [measureReal_union_le (μ := P) E₁ E₂]
      _ ≤ 4 * Real.exp (-c * m) := by linarith
      _ ≤ Real.exp ((c / 2) * m) * Real.exp (-c * m) :=
            mul_le_mul_of_nonneg_right (hm₀ m ((le_max_right 1 m₀).trans hm)) (Real.exp_nonneg _)
      _ = Real.exp (-(c / 2) * m) := by
            rw [← Real.exp_add]
            congr 1
            ring
  rw [probReal_compl_eq_one_sub₀ hA_null] at hunion
  linarith

/-! ### Lemma 3 (`lemma_initialization`): High-probability Euclidean norm bound -/

private lemma mgf_weighted_sq_le {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / (4 * max α β)) :
    mgf id (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ β * p.1 ^ 2 + α * p.2 ^ 2)) t ≤
      Real.exp (t * (α + β) + 4 * (α ^ 2 + β ^ 2) * t ^ 2) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hM : 0 < max α β := lt_max_of_lt_left hα
  have ht_lt : t < 1 / (2 * max α β) := by
    refine ht.trans_lt ?_
    exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
  have hint := integrable_exp_weighted_sq hα hβ ht_lt
  rw [mgf_id_map (by fun_prop), mgf]
  have heq : (fun p : ℝ × ℝ ↦ Real.exp (t * (β * p.1 ^ 2 + α * p.2 ^ 2))) =
      fun p : ℝ × ℝ ↦ Real.exp ((t * β) * p.1 ^ 2) * Real.exp ((t * α) * p.2 ^ 2) := by
    ext p
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_prod_mul (fun x : ℝ ↦ Real.exp ((t * β) * x ^ 2))
    (fun y : ℝ ↦ Real.exp ((t * α) * y ^ 2))]
  have h2tβ : 2 * (t * β) ≤ 1 / 2 := by
    have : t * (4 * max α β) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht
    nlinarith [le_max_right α β]
  have h2tα : 2 * (t * α) ≤ 1 / 2 := by
    have : t * (4 * max α β) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht
    nlinarith [le_max_left α β]
  have hone : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 →
      (∫ x : ℝ, Real.exp ((u / 2) * x ^ 2) ∂γ) ≤ Real.exp (u / 2 + u ^ 2) := by
    intro u hu0 hu1
    rw [integral_exp_mul_sq_gaussianReal (by linarith)]
    have h1u : 0 < 1 - u := by linarith
    have hsub : 1 - 2 * (u / 2) = 1 - u := by ring
    rw [hsub, Real.rpow_neg h1u.le, ← Real.inv_rpow h1u.le]
    have hinv_le : (1 - u)⁻¹ ≤ Real.exp (u + 2 * u ^ 2) := by
      have h1 : (1 - u)⁻¹ ≤ 1 + u + 2 * u ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ h1u]
        nlinarith [sq_nonneg u]
      exact h1.trans (by linarith [Real.add_one_le_exp (u + 2 * u ^ 2)])
    calc
      ((1 - u)⁻¹) ^ (1 / 2 : ℝ) ≤ (Real.exp (u + 2 * u ^ 2)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (inv_nonneg.mpr h1u.le) hinv_le (by norm_num)
      _ = Real.exp (u / 2 + u ^ 2) := by
        rw [← Real.exp_mul]
        congr 1
        ring
  have hβ_eq : t * β = (2 * t * β) / 2 := by ring
  have hα_eq : t * α = (2 * t * α) / 2 := by ring
  rw [hβ_eq, hα_eq]
  calc
    (∫ x : ℝ, Real.exp ((2 * t * β) / 2 * x ^ 2) ∂γ) *
        (∫ y : ℝ, Real.exp ((2 * t * α) / 2 * y ^ 2) ∂γ)
        ≤ Real.exp ((2 * t * β) / 2 + (2 * t * β) ^ 2) *
            Real.exp ((2 * t * α) / 2 + (2 * t * α) ^ 2) :=
          mul_le_mul (hone _ (by positivity) (by linarith))
            (hone _ (by positivity) (by linarith))
            (integral_nonneg fun _ ↦ Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (t * (α + β) + 4 * (α ^ 2 + β ^ 2) * t ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring

/-- **Lemma 3 (`lemma_initialization`, total weight-norm bound)**: for `0 < α`, `0 < β`, and
`α + β < R ^ 2`, there exists `C₂ > 0` such that for all `m ≥ 1`,
`1 - Real.exp (-C₂ * m) ≤ P.real {ω | ∑ j : Fin m, (w₀ j ω ^ 2 + v₀ j ω ^ 2) ≤ R ^ 2}`. -/
theorem prob_initial_norm_sq_le {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hR2 : α + β < R ^ 2) :
    ∃ C₂ > 0, ∀ (m : ℕ), 1 ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P α β w₀ v₀ →
        1 - Real.exp (-C₂ * m) ≤ P.real {ω | ∑ j : Fin m, (w₀ j ω ^ 2 + v₀ j ω ^ 2) ≤ R ^ 2} := by
  let M : ℝ := max α β
  have hM : 0 < M := lt_max_of_lt_left hα
  let Δ : ℝ := R ^ 2 - (α + β)
  have hΔ : 0 < Δ := sub_pos.mpr hR2
  let B : ℝ := 4 * (α ^ 2 + β ^ 2)
  have hB : 0 < B := by positivity
  let t : ℝ := min (1 / (4 * M)) (Δ / (2 * B))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_le1 : t ≤ 1 / (4 * M) := min_le_left _ _
  have ht_le2 : t ≤ Δ / (2 * B) := min_le_right _ _
  let C₂ : ℝ := t * Δ / 2
  refine ⟨C₂, by positivity, fun m hm {Ω} _ {P} _ {w₀ v₀} hinit ↦ ?_⟩
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.one_pos hm
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let ψ : ℝ × ℝ → ℝ := fun p ↦ β * p.1 ^ 2 + α * p.2 ^ 2
  have hψ_meas : Measurable ψ := by fun_prop
  have hind : iIndepFun (fun j ω ↦ ψ (stdW β w₀ j ω, stdV α v₀ j ω)) P :=
    iIndepFun_stdPair_comp hinit (fun _ ↦ hψ_meas)
  have hlaw : ∀ j : Fin m, HasLaw (fun ω ↦ ψ (stdW β w₀ j ω, stdV α v₀ j ω)) (γ₂.map ψ) P :=
    fun j ↦ HasLaw.comp ⟨hψ_meas.aemeasurable, rfl⟩ (hasLaw_stdPair hinit j)
  have hmeas : ∀ j : Fin m, AEMeasurable (fun ω ↦ ψ (stdW β w₀ j ω, stdV α v₀ j ω)) P :=
    fun j ↦ (hlaw j).aemeasurable
  have ht_lt : t < 1 / (2 * M) :=
    ht_le1.trans_lt (div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith))
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (γ₂.map ψ) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
      (integrable_exp_weighted_sq hα hβ ht_lt)
  have hr : Real.exp (-t * R ^ 2) * mgf id (γ₂.map ψ) t ≤ Real.exp (-C₂) := by
    calc
      Real.exp (-t * R ^ 2) * mgf id (γ₂.map ψ) t
          ≤ Real.exp (-t * R ^ 2) * Real.exp (t * (α + β) + B * t ^ 2) :=
            mul_le_mul_of_nonneg_left (mgf_weighted_sq_le hα hβ ht_pos.le ht_le1)
              (Real.exp_nonneg _)
      _ = Real.exp (-t * Δ + B * t ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            dsimp [Δ]
            ring
      _ ≤ Real.exp (-C₂) := by
            refine Real.exp_le_exp.mpr ?_
            have : (2 * B) * t ≤ Δ := (le_div_iff₀' (by positivity)).mp ht_le2
            dsimp [C₂]
            nlinarith
  have hch := chernoff_iid_sum hind hmeas hlaw ht_pos.le hint_exp hr
  let A : Set Ω := {ω | ∑ j : Fin m, (w₀ j ω ^ 2 + v₀ j ω ^ 2) ≤ R ^ 2}
  have hA_compl : Aᶜ ⊆ {ω | R ^ 2 * m ≤ ∑ j : Fin m, ψ (stdW β w₀ j ω, stdV α v₀ j ω)} := by
    intro ω hω
    have hgt : R ^ 2 < ∑ j : Fin m, (w₀ j ω ^ 2 + v₀ j ω ^ 2) := not_le.mp hω
    have hsum_eq : ∑ j : Fin m, (w₀ j ω ^ 2 + v₀ j ω ^ 2) =
        (1 / (m : ℝ)) * ∑ j : Fin m, ψ (stdW β w₀ j ω, stdV α v₀ j ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [w₀_eq_mul_stdW hβ hm_pos w₀ j ω, v₀_eq_mul_stdV hα hm_pos v₀ j ω,
        mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      dsimp [ψ]
      ring
    rw [hsum_eq] at hgt
    have hmul : R ^ 2 * m < ∑ j : Fin m, ψ (stdW β w₀ j ω, stdV α v₀ j ω) := by
      have h1 := (mul_lt_mul_iff_of_pos_right hm_real).mpr hgt
      have h2 : (1 / (m : ℝ)) * (∑ j : Fin m, ψ (stdW β w₀ j ω, stdV α v₀ j ω)) * m =
          ∑ j : Fin m, ψ (stdW β w₀ j ω, stdV α v₀ j ω) := by
        field_simp [hm_real.ne']
      linarith
    exact hmul.le
  have hA_null : NullMeasurableSet A P := by
    refine nullMeasurableSet_init_pred hinit
      (fun p ↦ ∑ j : Fin m, (p.1 j ^ 2 + p.2 j ^ 2) ≤ R ^ 2) ?_
    have hmeas_sum : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ∑ j : Fin m, (p.1 j ^ 2 + p.2 j ^ 2) := by
      refine Finset.measurable_sum _ fun j _ ↦ by fun_prop
    exact hmeas_sum measurableSet_Iic
  have hexp_m : (Real.exp (-C₂)) ^ m = Real.exp (-C₂ * m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hcompl_le : P.real Aᶜ ≤ Real.exp (-C₂ * m) := by
    refine (measureReal_mono hA_compl).trans ?_
    simpa [hexp_m] using hch
  rw [probReal_compl_eq_one_sub₀ hA_null] at hcompl_le
  linarith

/-! ### Remarks 1–2: Expected initial norm squared and a.s. nonzero weights -/

/-- **Remark 1 (`remark_width_free`)**: under `IsGaussianInit P α β w₀ v₀`, the expected
total squared initial weight norm satisfies
`∫ ω, ∑ j : Fin m, (w₀ j ω ^ 2 + v₀ j ω ^ 2) ∂P = α + β`
(which specializes to `β⁻¹ ^ 2 + β` for `α = β⁻²`). -/
theorem integral_sum_init_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {α β : ℝ} {w₀ v₀ : Fin m → Ω → ℝ} (hinit : IsGaussianInit P α β w₀ v₀) :
    ∫ ω, ∑ j : Fin m, (w₀ j ω ^ 2 + v₀ j ω ^ 2) ∂P = α + β := by
  rcases hinit with ⟨hα, hβ, hm, hw, hv, _⟩
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hint_w : ∀ j : Fin m, Integrable (fun ω ↦ w₀ j ω ^ 2) P := fun j ↦
    (hw j).integrable_comp (memLp_id_gaussianReal 2).integrable_sq
  have hint_v : ∀ j : Fin m, Integrable (fun ω ↦ v₀ j ω ^ 2) P := fun j ↦
    (hv j).integrable_comp (memLp_id_gaussianReal 2).integrable_sq
  have hint_term : ∀ j : Fin m, Integrable (fun ω ↦ w₀ j ω ^ 2 + v₀ j ω ^ 2) P := fun j ↦
    (hint_w j).add (hint_v j)
  have heq_w : ∀ j : Fin m, ∫ ω, w₀ j ω ^ 2 ∂P = β / m := by
    intro j
    have hcomp := (hw j).integral_comp
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 (β / m).toNNReal))
    change ∫ ω, w₀ j ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (β / m).toNNReal at hcomp
    rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal 0 (β / m).toNNReal,
      Real.coe_toNNReal _ (div_pos hβ hm_real).le]
    ring
  have heq_v : ∀ j : Fin m, ∫ ω, v₀ j ω ^ 2 ∂P = α / m := by
    intro j
    have hcomp := (hv j).integral_comp
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 (α / m).toNNReal))
    change ∫ ω, v₀ j ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (α / m).toNNReal at hcomp
    rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal 0 (α / m).toNNReal,
      Real.coe_toNNReal _ (div_pos hα hm_real).le]
    ring
  have hsum_int : ∀ S : Finset (Fin m),
      Integrable (fun ω ↦ ∑ j ∈ S, (w₀ j ω ^ 2 + v₀ j ω ^ 2)) P ∧
        (∫ ω, ∑ j ∈ S, (w₀ j ω ^ 2 + v₀ j ω ^ 2) ∂P) =
          ∑ j ∈ S, ∫ ω, (w₀ j ω ^ 2 + v₀ j ω ^ 2) ∂P := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_term a).add ih.1, by rw [integral_add (hint_term a) ih.1, ih.2]⟩
  have hsum : ∑ j : Fin m, ∫ ω, (w₀ j ω ^ 2 + v₀ j ω ^ 2) ∂P =
      ∑ _j : Fin m, (β / m + α / m) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_add (hint_w j) (hint_v j), heq_w j, heq_v j]
  rw [(hsum_int Finset.univ).2, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hm_real.ne']
  ring

/-- **Remark 2 (`remark_relu_subgradient`)**: under `IsGaussianInit P α β w₀ v₀`, almost surely
every initial first-layer weight is nonzero: `∀ᵐ ω ∂P, ∀ j : Fin m, w₀ j ω ≠ 0`. -/
theorem ae_init_w_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {α β : ℝ} {w₀ v₀ : Fin m → Ω → ℝ} (hinit : IsGaussianInit P α β w₀ v₀) :
    ∀ᵐ ω ∂P, ∀ j : Fin m, w₀ j ω ≠ 0 := by
  rcases hinit with ⟨_, hβ, hm, hw, _, _⟩
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hv_pos : 0 < ((β / m).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ (div_pos hβ hm_real).le]
    exact div_pos hβ hm_real
  have hv_ne : (β / m).toNNReal ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  have : NullSingletonClass (gaussianReal 0 (β / m).toNNReal) :=
    nullSingletonClass_gaussianReal hv_ne
  refine ae_all_iff.mpr fun j ↦ ?_
  rw [ae_iff]
  have hset : {ω | ¬ w₀ j ω ≠ 0} = w₀ j ⁻¹' {0} := by
    ext ω
    simp
  rw [hset, ← Measure.map_apply_of_aemeasurable (hw j).aemeasurable (measurableSet_singleton 0),
    (hw j).map_eq, measure_singleton]

end Papers.arxiv_2604_22138
