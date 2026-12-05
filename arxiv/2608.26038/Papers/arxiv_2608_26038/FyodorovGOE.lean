module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Feng, Dong Yao, "Rotated semicircle
   laws for permanental roots of Gaussian random matrices", arXiv:2608.26038,
   https://arxiv.org/abs/2608.26038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26038.FyodorovGUE

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fyodorov Two-Point Permanental Duality for GOE

Proves Fyodorov's two-point permanental character polynomial duality for the Gaussian Orthogonal
Ensemble (`β = 1`):
`𝔼_{H ~ GOE_N}[P_H(μ₁) P_H(μ₂)] =`
`∫_{Herm_2(ℂ)} ∫_ℂ (Per(diag(μ₁, μ₂) - q) + |η|^2)^N dγ_{η, N}(η) dγ_{q, N}(q)`.

## Main declarations

* `Papers.«arxiv-2608.26038».integral_permCharPoly_mul_goe`: Fyodorov's two-point GOE permanental
  duality (`\label{eq:GOE-per-duality}`).

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`):
* Section 1 (lines 141–164): GOE (`β = 1`) entry normalization.
* Section 2 (`\label{eq:GOE-per-duality}`, lines 399–410): `integral_permCharPoly_mul_goe`.

-/

public section

noncomputable section

open Complex Matrix MeasureTheory Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Real Topology Nat

namespace Papers.arxiv_2608_26038

/-! ### Basic finset, affine Gaussian, and Gaussian integrability helpers -/

private lemma continuous_finset_prod' {α β ι : Type*} [TopologicalSpace α] [CommMonoid α]
    [ContinuousMul α] [TopologicalSpace β] (s : Finset ι) {f : ι → β → α}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid α]
    [ContinuousAdd α] [TopologicalSpace β] (s : Finset ι) {f : ι → β → α}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero α ℂ μ
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_affineGaussianVar {ι : Type*} [Fintype ι] (μ₀ : ℂ) (c : ι → ℂ) :
    Continuous (affineGaussianVar μ₀ c) := by
  rw [show affineGaussianVar μ₀ c = fun g : ι → ℝ ↦ μ₀ + ∑ i : ι, c i * (g i : ℂ)
    from funext (affineGaussianVar_apply μ₀ c)]
  continuity

private lemma norm_affineGaussianVar_le {ι : Type*} [Fintype ι] (μ₀ : ℂ) (c : ι → ℂ) (g : ι → ℝ) :
    ‖affineGaussianVar μ₀ c g‖ ≤ ‖μ₀‖ + ∑ i : ι, ‖c i‖ * |g i| := by
  rw [affineGaussianVar_apply]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma integrable_exp_abs_mul_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; simp only [Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-c * x)]
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * x)]

private lemma pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ (k.factorial : ℝ) * Real.exp x := by
  have h1 := Real.pow_div_factorial_le_exp x hx k
  rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_comm] at h1

private lemma integrable_pow_lin_mul_exp_lin {ι : Type*} [Fintype ι] (k : ℕ) (B₀ D₀ : ℝ)
    (B D : ι → ℝ) (hB₀ : 0 ≤ B₀) (hB : ∀ i, 0 ≤ B i) :
    Integrable (fun g : ι → ℝ ↦
      (B₀ + ∑ i : ι, B i * |g i|) ^ k * Real.exp (D₀ + ∑ i : ι, D i * |g i|))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let C : ℝ := (k.factorial : ℝ) * Real.exp (B₀ + D₀)
  refine ((Integrable.fintype_prod (μ := fun _ : ι ↦ gaussianReal 0 1) fun i ↦
      integrable_exp_abs_mul_gaussianReal (B i + D i)).const_mul C).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun g ↦ ?_)
  have hy : 0 ≤ B₀ + ∑ i : ι, B i * |g i| :=
    add_nonneg hB₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hB i) (abs_nonneg _))
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hy k) (Real.exp_pos _).le)]
  have hsum : B₀ + ∑ i : ι, B i * |g i| + (D₀ + ∑ i : ι, D i * |g i|) =
      (B₀ + D₀) + ∑ i : ι, (B i + D i) * |g i| := by
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  calc (B₀ + ∑ i : ι, B i * |g i|) ^ k * Real.exp (D₀ + ∑ i : ι, D i * |g i|)
    _ ≤ ((k.factorial : ℝ) * Real.exp (B₀ + ∑ i : ι, B i * |g i|)) *
        Real.exp (D₀ + ∑ i : ι, D i * |g i|) := by gcongr; exact pow_le_factorial_mul_exp hy k
    _ = C * ∏ i : ι, Real.exp ((B i + D i) * |g i|) := by
        dsimp [C]; rw [mul_assoc, ← Real.exp_add, hsum, Real.exp_add, ← mul_assoc, Real.exp_sum]

@[fun_prop]
private lemma continuous_stdComplexCoord : Continuous stdComplexCoord := by
  rw [show stdComplexCoord = fun p : ℝ × ℝ ↦ ((p.1 : ℂ) + Complex.I * p.2) / (Real.sqrt 2 : ℝ)
    from funext stdComplexCoord_apply]
  continuity

private lemma norm_stdComplexCoord_le (p : ℝ × ℝ) : ‖stdComplexCoord p‖ ≤ |p.1| + |p.2| := by
  rw [stdComplexCoord_apply, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans
    ((norm_add_le _ _).trans (by simp [Complex.norm_real]))

private lemma integrable_stdComplexCoord_mul_pow (c : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ c)
      stdComplexGaussianMeasure := by
  rw [stdComplexGaussianMeasure_def]
  refine (((integrable_exp_abs_mul_gaussianReal 1).mul_prod
      (integrable_exp_abs_mul_gaussianReal 1)).const_mul ((c + 1).factorial : ℝ)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, Complex.norm_conj, norm_pow, ← pow_succ']
  calc ‖stdComplexCoord p‖ ^ (c + 1)
    _ ≤ (|p.1| + |p.2|) ^ (c + 1) := by gcongr; exact norm_stdComplexCoord_le p
    _ ≤ ((c + 1).factorial : ℝ) * Real.exp (|p.1| + |p.2|) :=
        pow_le_factorial_mul_exp (by positivity) (c + 1)
    _ = ((c + 1).factorial : ℝ) * (Real.exp (1 * |p.1|) * Real.exp (1 * |p.2|)) := by
        rw [Real.exp_add, one_mul, one_mul]

/-! ### Shared bounds, GOE entry coefficients, and covariance matching -/

private def zBound {N : ℕ} (w : Fin N → ℝ × ℝ) : ℝ :=
  1 + ∑ j : Fin N, (|(w j).1| + |(w j).2|)

private def qBound (y : Fin 4 → ℝ) : ℝ :=
  1 + ∑ i : Fin 4, 2 * |y i|

private def hBound {N : ℕ} (g : Fin N × Fin N → ℝ) : ℝ :=
  1 + ∑ p : Fin N × Fin N, 4 * |g p|

private lemma one_le_zBound {N : ℕ} (w : Fin N → ℝ × ℝ) : 1 ≤ zBound w := by
  have : 0 ≤ ∑ j : Fin N, (|(w j).1| + |(w j).2|) := Finset.sum_nonneg fun _ _ ↦ by positivity
  dsimp [zBound]; linarith

private lemma norm_stdComplexCoord_le_zBound {N : ℕ} (w : Fin N → ℝ × ℝ) (j : Fin N) :
    ‖stdComplexCoord (w j)‖ ≤ zBound w :=
  (norm_stdComplexCoord_le (w j)).trans ((Finset.single_le_sum
    (f := fun j ↦ |(w j).1| + |(w j).2|) (fun _ _ ↦ by positivity) (Finset.mem_univ j)).trans
    (by dsimp [zBound]; linarith))

private lemma integrable_zBound_pow (N m : ℕ) :
    Integrable (fun w : Fin N → ℝ × ℝ ↦ zBound w ^ m)
      (Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure) := by
  let C : ℝ := (m.factorial : ℝ) * Real.exp 1
  have hcoord : Integrable (fun p : ℝ × ℝ ↦ Real.exp (1 * |p.1|) * Real.exp (1 * |p.2|))
      stdComplexGaussianMeasure := by
    rw [stdComplexGaussianMeasure_def]
    exact (integrable_exp_abs_mul_gaussianReal 1).mul_prod (integrable_exp_abs_mul_gaussianReal 1)
  refine ((Integrable.fintype_prod (μ := fun _ : Fin N ↦ stdComplexGaussianMeasure)
    fun _ ↦ hcoord).const_mul C).mono'
    (by dsimp [zBound]; fun_prop) (Filter.Eventually.of_forall fun w ↦ ?_)
  have hy : 0 ≤ zBound w := zero_le_one.trans (one_le_zBound w)
  rw [Real.norm_of_nonneg (pow_nonneg hy _)]
  calc zBound w ^ m ≤ (m.factorial : ℝ) * Real.exp (zBound w) := pow_le_factorial_mul_exp hy m
    _ = C * ∏ j : Fin N, (Real.exp (1 * |(w j).1|) * Real.exp (1 * |(w j).2|)) := by
        dsimp [C, zBound]; rw [Real.exp_add, ← mul_assoc, Real.exp_sum]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ by rw [Real.exp_add, one_mul, one_mul]

private lemma one_le_qBound (y : Fin 4 → ℝ) : 1 ≤ qBound y := by
  have : 0 ≤ ∑ i : Fin 4, 2 * |y i| := Finset.sum_nonneg fun _ _ ↦ by positivity
  dsimp [qBound]; linarith

private lemma integrable_qBound_pow (m : ℕ) :
    Integrable (fun y : Fin 4 → ℝ ↦ qBound y ^ m)
      (Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1) := by
  simpa [qBound] using integrable_pow_lin_mul_exp_lin m 1 0 (fun _ ↦ 2) (fun _ ↦ 0)
    zero_le_one (fun _ ↦ by positivity)

private lemma one_le_hBound {N : ℕ} (g : Fin N × Fin N → ℝ) : 1 ≤ hBound g := by
  have : 0 ≤ ∑ p : Fin N × Fin N, 4 * |g p| := Finset.sum_nonneg fun _ _ ↦ by positivity
  dsimp [hBound]; linarith

private lemma integrable_hBound_pow (N m : ℕ) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ hBound g ^ m)
      (Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1) := by
  simpa [hBound] using integrable_pow_lin_mul_exp_lin m 1 0 (fun _ ↦ 4) (fun _ ↦ 0)
    zero_le_one (fun _ ↦ by positivity)

private lemma integrable_quad_boson_prod {Ω : Type*} [MeasurableSpace Ω] (P_aux : Measure Ω)
    (N : ℕ) (S_aux : Ω → ℝ) (C_aux : ℝ) (hC : 0 ≤ C_aux)
    (hS_nonneg : ∀ x, 0 ≤ S_aux x) (hS_aux : Integrable (fun x ↦ S_aux x ^ (2 * N)) P_aux)
    (L₁ L₂ : Ω → (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ) → Fin N → ℂ)
    (hL_meas : ∀ j : Fin N, Measurable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × Ω ↦
      L₁ p.2 p.1 j * L₂ p.2 p.1 j))
    (hL_bound : ∀ x w₁ w₂ j,
      ‖L₁ x (w₁, w₂) j‖ ≤ C_aux * S_aux x * zBound w₁ * zBound w₂ ∧
      ‖L₂ x (w₁, w₂) j‖ ≤ C_aux * S_aux x * zBound w₁ * zBound w₂) :
    Integrable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × Ω ↦
      ∏ j : Fin N,
        (starRingEnd ℂ (stdComplexCoord (p.1.1 j)) * starRingEnd ℂ (stdComplexCoord (p.1.2 j))) *
          (L₁ p.2 p.1 j * L₂ p.2 p.1 j))
      (((Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure).prod
        (Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure)).prod P_aux) := by
  have hmeas : Measurable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × Ω ↦
      ∏ j : Fin N,
        (starRingEnd ℂ (stdComplexCoord (p.1.1 j)) * starRingEnd ℂ (stdComplexCoord (p.1.2 j))) *
          (L₁ p.2 p.1 j * L₂ p.2 p.1 j)) := by
    refine Finset.measurable_fun_prod _ fun j _ ↦ ?_
    have hm1 : Measurable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × Ω ↦
        stdComplexCoord (p.1.1 j)) :=
      continuous_stdComplexCoord.measurable.comp
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
    have hm2 : Measurable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × Ω ↦
        stdComplexCoord (p.1.2 j)) :=
      continuous_stdComplexCoord.measurable.comp
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
    exact ((Complex.continuous_conj.measurable.comp hm1).mul
      (Complex.continuous_conj.measurable.comp hm2)).mul (hL_meas j)
  refine ((((integrable_zBound_pow N (3 * N)).mul_prod
      (integrable_zBound_pow N (3 * N))).mul_prod hS_aux).const_mul
        (C_aux ^ (2 * N))).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨⟨w₁, w₂⟩, x⟩ ↦ ?_)
  have hterm : ∀ j : Fin N,
      ‖(starRingEnd ℂ (stdComplexCoord (w₁ j)) * starRingEnd ℂ (stdComplexCoord (w₂ j))) *
        (L₁ x (w₁, w₂) j * L₂ x (w₁, w₂) j)‖ ≤
      C_aux ^ 2 * S_aux x ^ 2 * zBound w₁ ^ 3 * zBound w₂ ^ 3 := by
    intro j; obtain ⟨h1, h2⟩ := hL_bound x w₁ w₂ j
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have hz1 := norm_stdComplexCoord_le_zBound w₁ j; have hz2 := norm_stdComplexCoord_le_zBound w₂ j
    have hSx := hS_nonneg x
    have hzw1 : 0 ≤ zBound w₁ := zero_le_one.trans (one_le_zBound w₁)
    have hzw2 : 0 ≤ zBound w₂ := zero_le_one.trans (one_le_zBound w₂)
    calc ‖stdComplexCoord (w₁ j)‖ * ‖stdComplexCoord (w₂ j)‖ *
          (‖L₁ x (w₁, w₂) j‖ * ‖L₂ x (w₁, w₂) j‖)
      _ ≤ (zBound w₁ * zBound w₂) *
            ((C_aux * S_aux x * zBound w₁ * zBound w₂) *
              (C_aux * S_aux x * zBound w₁ * zBound w₂)) := by gcongr
      _ = C_aux ^ 2 * S_aux x ^ 2 * zBound w₁ ^ 3 * zBound w₂ ^ 3 := by ring
  calc ‖∏ j : Fin N,
        (starRingEnd ℂ (stdComplexCoord (w₁ j)) * starRingEnd ℂ (stdComplexCoord (w₂ j))) *
          (L₁ x (w₁, w₂) j * L₂ x (w₁, w₂) j)‖
    _ ≤ (C_aux ^ 2 * S_aux x ^ 2 * zBound w₁ ^ 3 * zBound w₂ ^ 3) ^
          (Finset.univ : Finset (Fin N)).card :=
        (Finset.norm_prod_le _ _).trans ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun j _ ↦ hterm j).trans_eq (Finset.prod_const _))
    _ = C_aux ^ (2 * N) * (zBound w₁ ^ (3 * N) * zBound w₂ ^ (3 * N) * S_aux x ^ (2 * N)) := by
        rw [Finset.card_univ, Fintype.card_fin]; simp_rw [mul_pow, pow_mul]; ring

private def goeEntryCoeff (N : ℕ) (j k r s : Fin N) : ℂ :=
  ((Real.sqrt N)⁻¹ : ℂ) *
    if r = s then if j = r ∧ k = r then (Real.sqrt 2 : ℝ) else 0
    else if r < s then if (j = r ∧ k = s) ∨ (j = s ∧ k = r) then 1 else 0
    else 0

private lemma gaussianEnsemble_one_eq_sum (N : ℕ) (g : Fin N × Fin N → ℝ) (j k : Fin N) :
    TauCeti.Probability.gaussianEnsemble 1 N g j k =
      ∑ p : Fin N × Fin N, goeEntryCoeff N j k p.1 p.2 * (g p : ℂ) := by
  have hsub : ∑ p : Fin N × Fin N, goeEntryCoeff N j k p.1 p.2 * (g p : ℂ) =
      ∑ p ∈ ({(j, k), (k, j)} : Finset (Fin N × Fin N)),
        goeEntryCoeff N j k p.1 p.2 * (g p : ℂ) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or, not_and] at hp
    have hne : ¬((j = p.1 ∧ k = p.2) ∨ (j = p.2 ∧ k = p.1)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hp.1 rfl rfl
      · exact hp.2 rfl rfl
    simp only [goeEntryCoeff, hne, ↓reduceIte]; split_ifs <;> simp_all
  rw [hsub]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rw [TauCeti.Probability.gaussianEnsemble_apply_of_lt_of_eq_one (g := g) rfl hjk,
      Finset.sum_pair (by simp [Prod.ext_iff, hjk.ne])]
    simp [goeEntryCoeff, hjk.ne, hjk.ne', hjk, hjk.not_gt]
  · rw [TauCeti.Probability.gaussianEnsemble_apply_self_of_eq_one (g := g) rfl j]
    simp [goeEntryCoeff, mul_assoc]
  · rw [TauCeti.Probability.gaussianEnsemble_apply_of_gt_of_eq_one (g := g) rfl hkj,
      Finset.sum_pair (by simp [Prod.ext_iff, hkj.ne'])]
    simp [goeEntryCoeff, hkj.ne, hkj.ne', hkj, hkj.not_gt]

private lemma goeEntryCoeff_cov {N : ℕ} (j k j' k' : Fin N) :
    ∑ p : Fin N × Fin N, goeEntryCoeff N j k p.1 p.2 * goeEntryCoeff N j' k' p.1 p.2 =
      ((N : ℝ)⁻¹ : ℂ) *
        ((if j = k' ∧ k = j' then 1 else 0) + (if j = j' ∧ k = k' then 1 else 0)) := by
  have hsqN : (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 = ((N : ℝ)⁻¹ : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsub : ∑ p : Fin N × Fin N, goeEntryCoeff N j k p.1 p.2 * goeEntryCoeff N j' k' p.1 p.2 =
      ∑ p ∈ ({(j, k), (k, j)} : Finset (Fin N × Fin N)),
        goeEntryCoeff N j k p.1 p.2 * goeEntryCoeff N j' k' p.1 p.2 := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or, not_and] at hp
    have hne : ¬((j = p.1 ∧ k = p.2) ∨ (j = p.2 ∧ k = p.1)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hp.1 rfl rfl
      · exact hp.2 rfl rfl
    simp only [goeEntryCoeff, hne, ↓reduceIte]; split_ifs <;> simp_all
  rw [hsub]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rw [Finset.sum_pair (by simp [Prod.ext_iff, hjk.ne])]
    simp only [goeEntryCoeff, hjk.ne, hjk.ne', hjk, hjk.not_gt, ↓reduceIte, true_and, false_and,
      true_or]
    by_cases h1 : j = k' ∧ k = j'
    · rcases h1 with ⟨rfl, rfl⟩; simp [← sq, hsqN, hjk.ne]
    · simp only [h1, ↓reduceIte, zero_add]
      by_cases h2 : j = j' ∧ k = k'
      · rcases h2 with ⟨rfl, rfl⟩; simp [← sq, hsqN]
      · have h1' : ¬(j' = k ∧ k' = j) := fun h ↦ h1 ⟨h.2.symm, h.1.symm⟩
        have h2' : ¬(j' = j ∧ k' = k) := fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩
        simp [h1', h2', h2]
  · simp only [Finset.pair_eq_singleton, Finset.sum_singleton, goeEntryCoeff, ↓reduceIte, true_and]
    by_cases h1 : j = k' ∧ j = j'
    · rcases h1 with ⟨rfl, rfl⟩; simp only [↓reduceIte, true_and]
      calc (((Real.sqrt N)⁻¹ : ℂ) * (Real.sqrt 2 : ℝ)) *
            (((Real.sqrt N)⁻¹ : ℂ) * (Real.sqrt 2 : ℝ))
        _ = (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 * (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 := by ring
        _ = ((N : ℝ)⁻¹ : ℂ) * (1 + 1) := by rw [hsqN, hsq2]; norm_num
    · simp only [h1, ↓reduceIte, zero_add]
      have h2 : ¬(j = j' ∧ j = k') := fun h ↦ h1 ⟨h.2, h.1⟩
      simp only [h2, ↓reduceIte]; split_ifs <;> simp_all
  · rw [Finset.sum_pair (by simp [Prod.ext_iff, hkj.ne'])]
    simp only [goeEntryCoeff, hkj.ne, hkj.ne', hkj, hkj.not_gt, ↓reduceIte, true_and, false_and,
      or_true]
    by_cases h1 : j = k' ∧ k = j'
    · rcases h1 with ⟨rfl, rfl⟩; simp [← sq, hsqN, hkj.ne']
    · simp only [h1, ↓reduceIte, zero_add]
      by_cases h2 : j = j' ∧ k = k'
      · rcases h2 with ⟨rfl, rfl⟩; simp [← sq, hsqN]
      · have h1' : ¬(j' = k ∧ k' = j) := fun h ↦ h1 ⟨h.2.symm, h.1.symm⟩
        have h2' : ¬(j' = j ∧ k' = k) := fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩
        simp [h1', h2', h2]

private lemma herm2OfStd_entry_le {N : ℕ} (hN : 1 ≤ N) (y : Fin 4 → ℝ) (a b : Fin 2) :
    ‖herm2OfStd N y a b‖ ≤ qBound y := by
  have hinvN : (Real.sqrt N)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN))
  have hinv2N : (Real.sqrt (2 * N))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ 2 * N)))
  have hi : ∀ i : Fin 4, |y i| ≤ ∑ k : Fin 4, 2 * |y k| := fun i ↦ by
    have h := Finset.single_le_sum (f := fun k : Fin 4 ↦ 2 * |y k|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
    linarith [abs_nonneg (y i)]
  have hoff : (Real.sqrt (2 * N))⁻¹ * |y 2| + (Real.sqrt (2 * N))⁻¹ * |y 3| ≤ qBound y := by
    have h2 : (Real.sqrt (2 * N))⁻¹ * |y 2| ≤ |y 2| := mul_le_of_le_one_left (abs_nonneg _) hinv2N
    have h3 : (Real.sqrt (2 * N))⁻¹ * |y 3| ≤ |y 3| := mul_le_of_le_one_left (abs_nonneg _) hinv2N
    have h23 : |y 2| + |y 3| ≤ ∑ k : Fin 4, 2 * |y k| := by
      rw [Fin.sum_univ_four]
      linarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2), abs_nonneg (y 3)]
    dsimp [qBound]; linarith
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, herm2OfStd_zero_zero, herm2OfStd_one_one,
      herm2OfStd_zero_one, herm2OfStd_one_zero]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have := (mul_le_of_le_one_left (abs_nonneg _) hinvN).trans (hi 0); dsimp [qBound]; linarith
  · refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]; exact hoff
  · refine (norm_sub_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]; exact hoff
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have := (mul_le_of_le_one_left (abs_nonneg _) hinvN).trans (hi 1); dsimp [qBound]; linarith

private lemma norm_herm2QuadRow_le {N : ℕ} (hN : 1 ≤ N) (μ₁ μ₂ : ℂ) (y : Fin 4 → ℝ)
    (w₁ w₂ : Fin N → ℝ × ℝ) (j : Fin N) :
    ‖(μ₁ - herm2OfStd N y 0 0) * stdComplexCoord (w₁ j) -
        herm2OfStd N y 0 1 * stdComplexCoord (w₂ j)‖ ≤
      2 * (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂ ∧
    ‖-herm2OfStd N y 1 0 * stdComplexCoord (w₁ j) +
        (μ₂ - herm2OfStd N y 1 1) * stdComplexCoord (w₂ j)‖ ≤
      2 * (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂ := by
  have hSq := one_le_qBound y; have hSw1 := one_le_zBound w₁; have hSw2 := one_le_zBound w₂
  have hz1 := norm_stdComplexCoord_le_zBound w₁ j; have hz2 := norm_stdComplexCoord_le_zBound w₂ j
  have hC1 : 1 ≤ 1 + ‖μ₁‖ + ‖μ₂‖ := by linarith [norm_nonneg μ₁, norm_nonneg μ₂]
  have hq : ∀ a b, ‖herm2OfStd N y a b‖ ≤ (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y := fun a b ↦ by
    have := herm2OfStd_entry_le hN y a b; nlinarith [norm_nonneg μ₁, norm_nonneg μ₂]
  have hM : (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ +
      (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₂ ≤
      2 * (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂ := by
    have hA1 : (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ ≤
        (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂ :=
      le_mul_of_one_le_right (by positivity) hSw2
    have hA2 : (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₂ ≤
        (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂ :=
      (le_mul_of_one_le_right (by positivity) hSw1).trans_eq (by ring)
    linarith
  refine ⟨(norm_sub_le _ _).trans ?_, (norm_add_le _ _).trans ?_⟩
  · rw [norm_mul, norm_mul]
    have ha : ‖μ₁ - herm2OfStd N y 0 0‖ ≤ (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y :=
      (norm_sub_le _ _).trans
        (by have := herm2OfStd_entry_le hN y 0 0; nlinarith [norm_nonneg μ₁, norm_nonneg μ₂])
    have := mul_le_mul ha hz1 (norm_nonneg _) (by positivity)
    have := mul_le_mul (hq 0 1) hz2 (norm_nonneg _) (by positivity); linarith
  · rw [norm_mul, norm_neg, norm_mul]
    have hb : ‖μ₂ - herm2OfStd N y 1 1‖ ≤ (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y :=
      (norm_sub_le _ _).trans
        (by have := herm2OfStd_entry_le hN y 1 1; nlinarith [norm_nonneg μ₁, norm_nonneg μ₂])
    have := mul_le_mul (hq 1 0) hz1 (norm_nonneg _) (by positivity)
    have := mul_le_mul hb hz2 (norm_nonneg _) (by positivity); linarith

private def herm2Coeff (N : ℕ) (z₁ z₂ : Fin N → ℂ) (p : Fin N × Fin 2) (i : Fin 4) : ℂ :=
  if p.2 = 0 then
    match i with
    | 0 => -((Real.sqrt N)⁻¹ : ℂ) * z₁ p.1
    | 1 => 0
    | 2 => -((Real.sqrt (2 * N))⁻¹ : ℂ) * z₂ p.1
    | 3 => -((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₂ p.1
  else
    match i with
    | 0 => 0
    | 1 => -((Real.sqrt N)⁻¹ : ℂ) * z₂ p.1
    | 2 => -((Real.sqrt (2 * N))⁻¹ : ℂ) * z₁ p.1
    | 3 => ((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₁ p.1

private lemma herm2Coeff_cov {N : ℕ} (z₁ z₂ : Fin N → ℂ) (p p' : Fin N × Fin 2) :
    ∑ i : Fin 4, herm2Coeff N z₁ z₂ p i * herm2Coeff N z₁ z₂ p' i =
      ((N : ℝ)⁻¹ : ℂ) *
        (if p.2 = 0 then z₁ p'.1 else z₂ p'.1) * (if p'.2 = 0 then z₁ p.1 else z₂ p.1) := by
  have hsqN : (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 = ((N : ℝ)⁻¹ : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hsq2N : (((Real.sqrt (2 * N))⁻¹ : ℂ)) ^ 2 = (2 * (N : ℂ))⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (N : ℝ))]
    push_cast; rfl
  rw [Fin.sum_univ_four]
  generalize hp : p.2 = a; generalize hp' : p'.2 = b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, herm2Coeff, hp, hp', ↓reduceIte, one_ne_zero,
      zero_mul, mul_zero, add_zero, zero_add]
  · have hcalc : (-((Real.sqrt N)⁻¹ : ℂ) * z₁ p.1) * (-((Real.sqrt N)⁻¹ : ℂ) * z₁ p'.1) +
        (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₂ p.1) * (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₂ p'.1) +
        (-((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₂ p.1) *
          (-((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₂ p'.1) =
        (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 * z₁ p'.1 * z₁ p.1 +
          (((Real.sqrt (2 * N))⁻¹ : ℂ)) ^ 2 * (1 + Complex.I ^ 2) * z₂ p.1 * z₂ p'.1 := by ring
    rw [hcalc, hsqN, Complex.I_sq]; norm_num
  · have hcalc : (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₂ p.1) *
        (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₁ p'.1) +
        (-((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₂ p.1) *
          (((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₁ p'.1) =
        (((Real.sqrt (2 * N))⁻¹ : ℂ)) ^ 2 * (1 - Complex.I ^ 2) * z₁ p'.1 * z₂ p.1 := by ring
    rw [hcalc, hsq2N, Complex.I_sq]; push_cast; field_simp; ring
  · have hcalc : (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₁ p.1) *
        (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₂ p'.1) +
        (((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₁ p.1) *
          (-((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₂ p'.1) =
        (((Real.sqrt (2 * N))⁻¹ : ℂ)) ^ 2 * (1 - Complex.I ^ 2) * z₂ p'.1 * z₁ p.1 := by ring
    rw [hcalc, hsq2N, Complex.I_sq]; push_cast; field_simp; ring
  · have hcalc : (-((Real.sqrt N)⁻¹ : ℂ) * z₂ p.1) * (-((Real.sqrt N)⁻¹ : ℂ) * z₂ p'.1) +
        (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₁ p.1) * (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₁ p'.1) +
        (((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₁ p.1) *
          (((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₁ p'.1) =
        (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 * z₂ p'.1 * z₂ p.1 +
          (((Real.sqrt (2 * N))⁻¹ : ℂ)) ^ 2 * (1 + Complex.I ^ 2) * z₁ p.1 * z₁ p'.1 := by ring
    rw [hcalc, hsqN, Complex.I_sq]; norm_num

/-! ### Proposition `\label{eq:GOE-per-duality}` -/

private def goeRowCoeff (N : ℕ) (z₁ z₂ : Fin N → ℂ) (p : Fin N × Fin 2) (q : Fin N × Fin N) : ℂ :=
  if q.1 = p.1 then -((Real.sqrt N)⁻¹ : ℂ) * (if p.2 = 0 then z₁ q.2 else z₂ q.2) else 0

private lemma integral_pi_curry {α β : Type*} [Fintype α] [Fintype β]
    {γ : Type*} [MeasurableSpace γ] (ν : Measure γ) [IsProbabilityMeasure ν]
    (F : (α × β → γ) → ℂ) :
    ∫ g : α × β → γ, F g ∂(Measure.pi fun _ : α × β ↦ ν) =
      ∫ M : α → β → γ, F (Function.uncurry M)
        ∂(Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ ν) := by
  let e : (α → β → γ) ≃ᵐ (α × β → γ) :=
    { toFun := Function.uncurry, invFun := Function.curry
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_eval fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      measurable_invFun := Measurable.of_eval fun a ↦
        Measurable.of_eval fun b ↦ measurable_pi_apply (a, b) }
  have hmp : MeasurePreserving e (Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ ν)
      (Measure.pi fun _ : α × β ↦ ν) := by
    refine ⟨e.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s = Set.univ.pi fun a ↦ Set.univ.pi fun b ↦ s (a, b) := by
      ext M; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun h a b ↦ h (a, b), fun h ⟨a, b⟩ ↦ h a b⟩
    rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ ↦ ?_; rw [Measure.pi_pi]
  exact (hmp.integral_comp' F).symm

private lemma integrable_stdComplex_normSq_pow_exp (m : ℕ) {t : ℝ} (ht : t < 1 / 4) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ m * Real.exp (t * (p.1 ^ 2 + p.2 ^ 2)))
      stdComplexGaussianMeasure := by
  rw [stdComplexGaussianMeasure_def]
  let C : ℝ := (m.factorial : ℝ) * (8 : ℝ) ^ m
  have hint1 : Integrable (fun x : ℝ ↦ Real.exp ((3 / 8 : ℝ) * x ^ 2)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun x ↦ by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top)]
    have hrew : (fun x : ℝ ↦ Real.exp ((3 / 8 : ℝ) * x ^ 2) * (gaussianPDF 0 1 x).toReal) =
        fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
      ext x; rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      rw [mul_comm, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hrew]; exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
  refine ((hint1.mul_prod hint1).const_mul C).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hu : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu m) (Real.exp_pos _).le)]
  have hpow' : (p.1 ^ 2 + p.2 ^ 2) ^ m ≤ C * Real.exp ((1 / 8 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) := by
    calc (p.1 ^ 2 + p.2 ^ 2) ^ m
      _ = (8 : ℝ) ^ m * ((1 / 8 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) ^ m := by rw [← mul_pow]; congr 1; ring
      _ ≤ (8 : ℝ) ^ m * ((m.factorial : ℝ) * Real.exp ((1 / 8 : ℝ) * (p.1 ^ 2 + p.2 ^ 2))) := by
          gcongr; exact pow_le_factorial_mul_exp (by positivity) m
      _ = C * Real.exp ((1 / 8 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) := by dsimp [C]; ring
  calc (p.1 ^ 2 + p.2 ^ 2) ^ m * Real.exp (t * (p.1 ^ 2 + p.2 ^ 2))
    _ ≤ C * Real.exp ((1 / 8 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) *
        Real.exp (t * (p.1 ^ 2 + p.2 ^ 2)) := by gcongr
    _ ≤ C * Real.exp ((3 / 8 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]; gcongr; nlinarith
    _ = C * (Real.exp ((3 / 8 : ℝ) * p.1 ^ 2) * Real.exp ((3 / 8 : ℝ) * p.2 ^ 2)) := by
        rw [mul_add, Real.exp_add]

private lemma complexGaussMeasure_eq_map_std {N : ℕ} (hN : 1 ≤ N) :
    complexGaussMeasure N =
      (stdComplexGaussianMeasure.map (fun p : ℝ × ℝ ↦
        ((Real.sqrt (2 * N))⁻¹ * p.1, (Real.sqrt (2 * N))⁻¹ * p.2))).map
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * p.2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let v : ℝ≥0 := NNReal.mk (2 * (N : ℝ))⁻¹ (by positivity)
  let s : ℝ → ℝ := ((Real.sqrt (2 * N))⁻¹ * ·)
  have hs : (gaussianReal 0 1).map s = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; dsimp [v]; rw [inv_pow, Real.sq_sqrt (by positivity)]; ring
  have hmap := Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
    (by fun_prop : Measurable s) (by fun_prop : Measurable s)
  rw [hs, ← stdComplexGaussianMeasure_def] at hmap
  have hmap' : (gaussianReal 0 (NNReal.mk (2 * (N : ℝ))⁻¹ (by positivity))).prod
      (gaussianReal 0 (NNReal.mk (2 * (N : ℝ))⁻¹ (by positivity))) =
      stdComplexGaussianMeasure.map (fun p : ℝ × ℝ ↦
        ((Real.sqrt (2 * N))⁻¹ * p.1, (Real.sqrt (2 * N))⁻¹ * p.2)) := hmap
  rw [complexGaussMeasure_def]; dsimp only; rw [hmap']

private lemma integrable_complexGaussMeasure_normSq_pow {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    Integrable (fun η ↦ ((Complex.normSq η : ℂ)) ^ m) (complexGaussMeasure N) := by
  rw [complexGaussMeasure_eq_map_std hN,
    integrable_map_measure (by fun_prop) (by fun_prop),
    integrable_map_measure (by fun_prop) (by fun_prop)]
  have hstd := integrable_stdComplex_normSq_pow_exp m (by norm_num : (0 : ℝ) < 1 / 4)
  simp only [zero_mul, Real.exp_zero, mul_one] at hstd
  refine (hstd.const_mul (((2 * (N : ℝ))⁻¹) ^ m)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hns : Complex.normSq ((((Real.sqrt (2 * N))⁻¹ * p.1 : ℝ) : ℂ) +
      Complex.I * (((Real.sqrt (2 * N))⁻¹ * p.2 : ℝ) : ℂ)) =
      (2 * (N : ℝ))⁻¹ * (p.1 ^ 2 + p.2 ^ 2) := by
    rw [mul_comm Complex.I, Complex.normSq_add_mul_I, mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (by positivity)]; ring
  dsimp [Function.comp]
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (Complex.normSq_nonneg _), hns, mul_pow]

private lemma integral_complexGaussMeasure_normSq_pow {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ∫ η, ((Complex.normSq η : ℂ)) ^ m ∂(complexGaussMeasure N) =
      (m.factorial : ℂ) * ((N : ℝ)⁻¹ : ℂ) ^ m := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hball : ∀ k : ℕ, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8),
      (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ^ k * Real.exp (t * (p.1 ^ 2 + p.2 ^ 2))
        ∂stdComplexGaussianMeasure) = (2 ^ k * (k.factorial : ℝ)) * (1 - 2 * t)⁻¹ ^ (k + 1) := by
    intro k; induction k with
    | zero =>
      intro t ht; simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
      have h12t : 0 < 1 - 2 * t := by linarith
      have h1d :
          (∫ x : ℝ, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1)) = (Real.sqrt (1 - 2 * t))⁻¹ := by
        rw [integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero]
        have hrew : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2)) =
            fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
          ext x; simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hrew, integral_const_mul, integral_gaussian (1 / 2 - t)]
        have hpi : Real.pi / (1 / 2 - t) = (2 * Real.pi) / (1 - 2 * t) := by field_simp
        rw [hpi, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_inv, div_eq_mul_inv]
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
          Real.sqrt_ne_zero'.mpr Real.pi_pos]
      simp only [pow_zero, one_mul, stdComplexGaussianMeasure_def, mul_add, Real.exp_add,
        zero_add, pow_one]
      rw [integral_prod_mul (fun x : ℝ ↦ Real.exp (t * x ^ 2)) (fun y : ℝ ↦ Real.exp (t * y ^ 2)),
        h1d, ← sq, inv_pow, Real.sq_sqrt h12t.le]
      simp
    | succ k ih =>
      intro t ht; have ht' := ht
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht'
      have h12t : 1 - 2 * t ≠ 0 := by linarith
      have hdL : HasDerivAt (fun s : ℝ ↦ ∫ p : ℝ × ℝ,
          (p.1 ^ 2 + p.2 ^ 2) ^ k * Real.exp (s * (p.1 ^ 2 + p.2 ^ 2)) ∂stdComplexGaussianMeasure)
          (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ^ (k + 1) *
            Real.exp (t * (p.1 ^ 2 + p.2 ^ 2)) ∂stdComplexGaussianMeasure) t := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t)
          (s := Metric.ball (0 : ℝ) (1 / 8))
          (bound := fun p : ℝ × ℝ ↦
            (p.1 ^ 2 + p.2 ^ 2) ^ (k + 1) * Real.exp ((1 / 8 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)))
          (F' := fun s (p : ℝ × ℝ) ↦
            (p.1 ^ 2 + p.2 ^ 2) ^ (k + 1) * Real.exp (s * (p.1 ^ 2 + p.2 ^ 2)))
          (Metric.isOpen_ball.mem_nhds ht)
          (.of_forall fun s ↦ (by fun_prop : Continuous fun p : ℝ × ℝ ↦
            (p.1 ^ 2 + p.2 ^ 2) ^ k * Real.exp (s * (p.1 ^ 2 + p.2 ^ 2))).aestronglyMeasurable)
          (integrable_stdComplex_normSq_pow_exp k (by linarith))
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦
            (p.1 ^ 2 + p.2 ^ 2) ^ (k + 1) * Real.exp (t * (p.1 ^ 2 + p.2 ^ 2))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p s hs ↦ ?_)
          (integrable_stdComplex_normSq_pow_exp (k + 1) (by norm_num))
          (Filter.Eventually.of_forall fun p s _ ↦ ?_)).2
        · simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hs
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
          gcongr; exact hs.2.le
        · refine ((((hasDerivAt_id s).mul_const (p.1 ^ 2 + p.2 ^ 2)).exp).const_mul
            ((p.1 ^ 2 + p.2 ^ 2) ^ k)).congr_deriv ?_
          dsimp only [id_eq]; ring
      have hdR : HasDerivAt (fun s : ℝ ↦ (2 ^ k * (k.factorial : ℝ)) * (1 - 2 * s)⁻¹ ^ (k + 1))
          ((2 ^ (k + 1) * ((k + 1).factorial : ℝ)) * (1 - 2 * t)⁻¹ ^ (k + 2)) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t :=
          (((hasDerivAt_id t).const_mul 2).const_sub 1).congr_deriv (by norm_num)
        refine (((hsub.inv h12t).pow (k + 1)).const_mul
          (2 ^ k * (k.factorial : ℝ))).congr_deriv ?_
        simp only [Pi.inv_apply, Nat.add_sub_cancel, Nat.factorial_succ, div_eq_mul_inv,
          ← inv_pow, pow_add, pow_one]
        push_cast; ring
      have hev : (fun s : ℝ ↦ ∫ p : ℝ × ℝ,
          (p.1 ^ 2 + p.2 ^ 2) ^ k * Real.exp (s * (p.1 ^ 2 + p.2 ^ 2))
            ∂stdComplexGaussianMeasure) =ᶠ[𝓝 t]
          fun s : ℝ ↦ (2 ^ k * (k.factorial : ℝ)) * (1 - 2 * s)⁻¹ ^ (k + 1) :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs ↦ ih s hs
      exact (hdL.congr_of_eventuallyEq hev.symm).unique hdR
  have hstd0 := hball m 0 (Metric.mem_ball_self (by norm_num))
  simp only [zero_mul, Real.exp_zero, mul_one] at hstd0
  rw [complexGaussMeasure_eq_map_std hN,
    integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  have hrew : (fun p : ℝ × ℝ ↦ ((Complex.normSq ((((Real.sqrt (2 * N))⁻¹ * p.1 : ℝ) : ℂ) +
      Complex.I * (((Real.sqrt (2 * N))⁻¹ * p.2 : ℝ) : ℂ)) : ℂ)) ^ m) =
      fun p : ℝ × ℝ ↦ ((((2 * (N : ℝ))⁻¹) ^ m * ((p.1 ^ 2 + p.2 ^ 2) ^ m) : ℝ) : ℂ) := by
    ext p
    have hns : Complex.normSq ((((Real.sqrt (2 * N))⁻¹ * p.1 : ℝ) : ℂ) +
        Complex.I * (((Real.sqrt (2 * N))⁻¹ * p.2 : ℝ) : ℂ)) =
        (2 * (N : ℝ))⁻¹ * (p.1 ^ 2 + p.2 ^ 2) := by
      rw [mul_comm Complex.I, Complex.normSq_add_mul_I, mul_pow, mul_pow, inv_pow,
        Real.sq_sqrt (by positivity)]; ring
    rw [hns, Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul]
  rw [hrew, integral_complex_ofReal, integral_const_mul, hstd0, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_pow]
  push_cast
  have h10 : ((1 : ℂ) - 2 * 0)⁻¹ ^ (m + 1) = 1 := by norm_num
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  rw [h10, mul_one]
  have h2N : (2 * (N : ℂ))⁻¹ * 2 = (N : ℂ)⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ h2ne, one_mul]
  calc ((2 * (N : ℂ))⁻¹) ^ m * (2 ^ m * (m.factorial : ℂ))
    _ = (m.factorial : ℂ) * (((2 * (N : ℂ))⁻¹) ^ m * 2 ^ m) := by ring
    _ = (m.factorial : ℂ) * (((2 * (N : ℂ))⁻¹ * 2) ^ m) := by rw [← mul_pow]
    _ = (m.factorial : ℂ) * ((N : ℂ)⁻¹) ^ m := by rw [h2N]

private lemma prod_add_mul_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y Z : ι → ℂ) (c : ℂ) :
    (∏ j : ι, (X j + (c * ∑ k : ι, Z k) * Y j)) =
      ∑ S : Finset ι,
        c ^ (Finset.univ \ S).card *
          ∑ f : Fin (Finset.univ \ S).card → ι,
            ∏ i : ι,
              ((if i ∈ S then X i else Y i) *
                Z i ^ (Finset.univ.filter fun r ↦ f r = i).card) := by
  rw [Fintype.prod_add (f := X) (g := fun j ↦ (c * ∑ k : ι, Z k) * Y j)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.compl_eq_univ_sdiff, Finset.prod_mul_distrib, Finset.prod_const, mul_pow,
    show (∏ j ∈ S, X j) *
      ((c ^ (Finset.univ \ S).card * (∑ k : ι, Z k) ^ (Finset.univ \ S).card) *
        ∏ j ∈ Finset.univ \ S, Y j) =
      c ^ (Finset.univ \ S).card *
        ((∑ k : ι, Z k) ^ (Finset.univ \ S).card *
          ((∏ j ∈ S, X j) * ∏ j ∈ Finset.univ \ S, Y j)) by ring]
  congr 1
  rw [Fintype.sum_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [mul_comm (∏ _i, _)]
  have hprod_S : (∏ j ∈ S, X j) * (∏ j ∈ Finset.univ \ S, Y j) =
      ∏ i : ι, if i ∈ S then X i else Y i := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    have h1 : (∏ i ∈ Finset.univ \ S, if i ∈ S then X i else Y i) =
        ∏ j ∈ Finset.univ \ S, Y j :=
      Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
    have h2 : (∏ i ∈ S, if i ∈ S then X i else Y i) = ∏ j ∈ S, X j :=
      Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    rw [h1, h2, mul_comm]
  have hprod_Z : (∏ r : Fin (Finset.univ \ S).card, Z (f r)) =
      ∏ i : ι, Z i ^ (Finset.univ.filter fun r ↦ f r = i).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := f)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    calc ∏ r ∈ Finset.univ.filter (fun r ↦ f r = i), Z (f r)
      _ = ∏ _r ∈ Finset.univ.filter (fun r ↦ f r = i), Z i :=
          Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      _ = Z i ^ (Finset.univ.filter fun r ↦ f r = i).card := Finset.prod_const _
  rw [hprod_S, hprod_Z, ← Finset.prod_mul_distrib]

private lemma integral_goe_boson_factor {N : ℕ} (hN : 1 ≤ N) (μ₁ μ₂ : ℂ)
    (q : Matrix (Fin 2) (Fin 2) ℂ) :
    ∫ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ),
      ∏ j : Fin N,
        (starRingEnd ℂ (stdComplexCoord (w.1 j)) * starRingEnd ℂ (stdComplexCoord (w.2 j))) *
          ((((μ₁ - q 0 0) * stdComplexCoord (w.1 j) - q 0 1 * stdComplexCoord (w.2 j)) *
            (-q 1 0 * stdComplexCoord (w.1 j) + (μ₂ - q 1 1) * stdComplexCoord (w.2 j))) +
           ((N : ℝ)⁻¹ : ℂ) * ∑ k : Fin N, stdComplexCoord (w.1 k) * stdComplexCoord (w.2 k))
      ∂((Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure).prod
        (Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure)) =
    ∫ η, (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q) + (Complex.normSq η : ℂ)) ^ N
      ∂(complexGaussMeasure N) := by
  let P_pair := stdComplexGaussianMeasure.prod stdComplexGaussianMeasure
  let X (u : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
    (starRingEnd ℂ (stdComplexCoord u.1) * starRingEnd ℂ (stdComplexCoord u.2)) *
      (((μ₁ - q 0 0) * stdComplexCoord u.1 - q 0 1 * stdComplexCoord u.2) *
       (-q 1 0 * stdComplexCoord u.1 + (μ₂ - q 1 1) * stdComplexCoord u.2))
  let Y (u : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
    starRingEnd ℂ (stdComplexCoord u.1) * starRingEnd ℂ (stdComplexCoord u.2)
  let Z (u : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
    stdComplexCoord u.1 * stdComplexCoord u.2
  have hmp := measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) (ℝ × ℝ) (Fin N)
    (fun _ ↦ stdComplexGaussianMeasure) (fun _ ↦ stdComplexGaussianMeasure)
  rw [← hmp.integral_comp']
  have hint_prod : ∀ (S : Finset (Fin N)) (c : Fin N → ℕ),
      Integrable (fun z : Fin N → (ℝ × ℝ) × (ℝ × ℝ) ↦
        ∏ i : Fin N, ((if i ∈ S then X (z i) else Y (z i)) * Z (z i) ^ c i))
        (Measure.pi fun _ : Fin N ↦ P_pair) := by
    intro S c
    refine Integrable.fintype_prod (μ := fun _ : Fin N ↦ P_pair)
      (f := fun i u ↦ (if i ∈ S then X u else Y u) * Z u ^ c i) fun i ↦ ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, X, Z]
      have hexp3 : ∀ u : (ℝ × ℝ) × (ℝ × ℝ),
          ((starRingEnd ℂ (stdComplexCoord u.1) * starRingEnd ℂ (stdComplexCoord u.2)) *
            (((μ₁ - q 0 0) * stdComplexCoord u.1 - q 0 1 * stdComplexCoord u.2) *
             (-q 1 0 * stdComplexCoord u.1 + (μ₂ - q 1 1) * stdComplexCoord u.2))) *
            (stdComplexCoord u.1 * stdComplexCoord u.2) ^ c i =
          (-(μ₁ - q 0 0) * q 1 0) *
            ((starRingEnd ℂ (stdComplexCoord u.1) * stdComplexCoord u.1 ^ (c i + 2)) *
              (starRingEnd ℂ (stdComplexCoord u.2) * stdComplexCoord u.2 ^ c i)) +
          ((μ₁ - q 0 0) * (μ₂ - q 1 1) + q 0 1 * q 1 0) *
            ((starRingEnd ℂ (stdComplexCoord u.1) * stdComplexCoord u.1 ^ (c i + 1)) *
              (starRingEnd ℂ (stdComplexCoord u.2) * stdComplexCoord u.2 ^ (c i + 1))) +
          (-q 0 1 * (μ₂ - q 1 1)) *
            ((starRingEnd ℂ (stdComplexCoord u.1) * stdComplexCoord u.1 ^ c i) *
              (starRingEnd ℂ (stdComplexCoord u.2) * stdComplexCoord u.2 ^ (c i + 2))) :=
        fun _ ↦ by ring
      simp_rw [hexp3]
      exact ((((integrable_stdComplexCoord_mul_pow (c i + 2)).mul_prod
          (integrable_stdComplexCoord_mul_pow (c i))).const_mul _).add
        (((integrable_stdComplexCoord_mul_pow (c i + 1)).mul_prod
          (integrable_stdComplexCoord_mul_pow (c i + 1))).const_mul _)).add
        (((integrable_stdComplexCoord_mul_pow (c i)).mul_prod
          (integrable_stdComplexCoord_mul_pow (c i + 2))).const_mul _)
    · simp only [hi, ↓reduceIte, Y, Z]
      have hrew_y : ∀ u : (ℝ × ℝ) × (ℝ × ℝ),
          (starRingEnd ℂ (stdComplexCoord u.1) * starRingEnd ℂ (stdComplexCoord u.2)) *
            (stdComplexCoord u.1 * stdComplexCoord u.2) ^ c i =
          (starRingEnd ℂ (stdComplexCoord u.1) * stdComplexCoord u.1 ^ c i) *
            (starRingEnd ℂ (stdComplexCoord u.2) * stdComplexCoord u.2 ^ c i) := fun _ ↦ by ring
      simp_rw [hrew_y]
      exact (integrable_stdComplexCoord_mul_pow (c i)).mul_prod
        (integrable_stdComplexCoord_mul_pow (c i))
  have hrew0 : (fun z : Fin N → (ℝ × ℝ) × (ℝ × ℝ) ↦
      ∏ j : Fin N,
        (starRingEnd ℂ (stdComplexCoord ((MeasurableEquiv.arrowProdEquivProdArrow
          (ℝ × ℝ) (ℝ × ℝ) (Fin N) z).1 j)) *
         starRingEnd ℂ (stdComplexCoord ((MeasurableEquiv.arrowProdEquivProdArrow
          (ℝ × ℝ) (ℝ × ℝ) (Fin N) z).2 j))) *
          ((((μ₁ - q 0 0) * stdComplexCoord ((MeasurableEquiv.arrowProdEquivProdArrow
              (ℝ × ℝ) (ℝ × ℝ) (Fin N) z).1 j) -
            q 0 1 * stdComplexCoord ((MeasurableEquiv.arrowProdEquivProdArrow
              (ℝ × ℝ) (ℝ × ℝ) (Fin N) z).2 j)) *
           (-q 1 0 * stdComplexCoord ((MeasurableEquiv.arrowProdEquivProdArrow
              (ℝ × ℝ) (ℝ × ℝ) (Fin N) z).1 j) +
            (μ₂ - q 1 1) * stdComplexCoord ((MeasurableEquiv.arrowProdEquivProdArrow
              (ℝ × ℝ) (ℝ × ℝ) (Fin N) z).2 j))) +
           ((N : ℝ)⁻¹ : ℂ) * ∑ k : Fin N,
             stdComplexCoord ((MeasurableEquiv.arrowProdEquivProdArrow
               (ℝ × ℝ) (ℝ × ℝ) (Fin N) z).1 k) *
             stdComplexCoord ((MeasurableEquiv.arrowProdEquivProdArrow
               (ℝ × ℝ) (ℝ × ℝ) (Fin N) z).2 k))) =
      fun z : Fin N → (ℝ × ℝ) × (ℝ × ℝ) ↦
        ∑ S : Finset (Fin N),
          ((N : ℝ)⁻¹ : ℂ) ^ (Finset.univ \ S).card *
            ∑ f : Fin (Finset.univ \ S).card → Fin N,
              ∏ i : Fin N,
                ((if i ∈ S then X (z i) else Y (z i)) *
                  Z (z i) ^ (Finset.univ.filter fun r ↦ f r = i).card) := by
    ext z
    calc _ = ∏ j : Fin N, (X (z j) + (((N : ℝ)⁻¹ : ℂ) * ∑ k : Fin N, Z (z k)) * Y (z j)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [MeasurableEquiv.arrowProdEquivProdArrow, X, Y, Z]; ring
      _ = _ := prod_add_mul_sum_eq (fun i ↦ X (z i)) (fun i ↦ Y (z i)) (fun i ↦ Z (z i)) _
  rw [hrew0]
  rw [integral_finset_sum' _ fun S _ ↦
    (integrable_finset_sum' _ fun f _ ↦ hint_prod S _).const_mul _]
  have hS_eval : ∀ S : Finset (Fin N),
      (∫ z : Fin N → (ℝ × ℝ) × (ℝ × ℝ),
        ((N : ℝ)⁻¹ : ℂ) ^ (Finset.univ \ S).card *
          ∑ f : Fin (Finset.univ \ S).card → Fin N,
            ∏ i : Fin N,
              ((if i ∈ S then X (z i) else Y (z i)) *
                Z (z i) ^ (Finset.univ.filter fun r ↦ f r = i).card)
        ∂(Measure.pi fun _ : Fin N ↦ P_pair)) =
      (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ S.card *
        (((Finset.univ \ S).card.factorial : ℂ) * ((N : ℝ)⁻¹ : ℂ) ^ (Finset.univ \ S).card) := by
    intro S
    have hprod_f : ∀ f : Fin (Finset.univ \ S).card → Fin N,
        (∫ z : Fin N → (ℝ × ℝ) × (ℝ × ℝ),
          ∏ i : Fin N, ((if i ∈ S then X (z i) else Y (z i)) *
            Z (z i) ^ (Finset.univ.filter fun r ↦ f r = i).card)
          ∂(Measure.pi fun _ : Fin N ↦ P_pair)) =
        ∏ i : Fin N, ∫ u : (ℝ × ℝ) × (ℝ × ℝ),
          ((if i ∈ S then X u else Y u) *
            Z u ^ (Finset.univ.filter fun r ↦ f r = i).card) ∂P_pair := fun f ↦
      integral_fintype_prod_eq_prod (μ := fun _ : Fin N ↦ P_pair)
        (fun i u ↦ (if i ∈ S then X u else Y u) *
          Z u ^ (Finset.univ.filter fun r ↦ f r = i).card)
    rw [integral_const_mul, integral_finset_sum' (s := Finset.univ)
      (f := fun f : Fin (Finset.univ \ S).card → Fin N ↦
        fun z : Fin N → (ℝ × ℝ) × (ℝ × ℝ) ↦
          ∏ i : Fin N, ((if i ∈ S then X (z i) else Y (z i)) *
            Z (z i) ^ (Finset.univ.filter fun r ↦ f r = i).card))
      (fun f _ ↦ hint_prod S _)]
    rw [Finset.sum_congr rfl fun f _ ↦ hprod_f f]
    have hcoord : ∀ (i : Fin N) (c : ℕ),
        (∫ u : (ℝ × ℝ) × (ℝ × ℝ), (if i ∈ S then X u else Y u) * Z u ^ c ∂P_pair) =
        if i ∈ S then (if c = 0 then Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q) else 0)
        else (if c = 1 then 1 else 0) := by
      intro i c; by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]; exact integral_herm2Step_mul_Z_pow μ₁ μ₂ q c
      · simp only [hi, ↓reduceIte, Y, Z, P_pair]
        rcases c with _ | k
        · simp only [pow_zero, mul_one, zero_ne_one, ↓reduceIte]
          rw [integral_prod_mul (fun p : ℝ × ℝ ↦ starRingEnd ℂ (stdComplexCoord p))
            (fun p : ℝ × ℝ ↦ starRingEnd ℂ (stdComplexCoord p))]
          have h0 :
              (∫ p : ℝ × ℝ, starRingEnd ℂ (stdComplexCoord p) ∂stdComplexGaussianMeasure) = 0 := by
            rw [stdComplexGaussianMeasure_def]; simp_rw [stdComplexCoord_apply]
            have hrew : (fun p : ℝ × ℝ ↦
                starRingEnd ℂ (((p.1 : ℂ) + Complex.I * p.2) / (Real.sqrt 2 : ℝ))) =
                fun p : ℝ × ℝ ↦
                  (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (p.1 : ℂ)) * (1 : ℂ) +
                    (1 : ℂ) * ((-Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (p.2 : ℂ)) := by
              ext p
              simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul]
              ring
            have hintx : Integrable (fun x : ℝ ↦ (x : ℂ)) (gaussianReal 0 1) :=
              (integrable_exp_abs_mul_gaussianReal 1).mono' (by fun_prop)
                (Filter.Eventually.of_forall fun x ↦ by
                  rw [Complex.norm_real, Real.norm_eq_abs, one_mul]
                  linarith [Real.add_one_le_exp |x|])
            rw [hrew, integral_add
                ((hintx.const_mul _).mul_prod (integrable_const _))
                ((integrable_const _).mul_prod (hintx.const_mul _)),
              integral_prod_mul (fun x : ℝ ↦ (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (x : ℂ)))
                (fun _ : ℝ ↦ (1 : ℂ)),
              integral_prod_mul (fun _ : ℝ ↦ (1 : ℂ))
                (fun y : ℝ ↦ (-Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (y : ℂ)),
              integral_const_mul, integral_const_mul,
              integral_complex_ofReal, integral_id_gaussianReal]
            simp
          rw [h0, mul_zero]
        · have hstep := integral_herm2Step_mul_Z_pow 1 1 0 k
          have hrew_k : (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦
              ((starRingEnd ℂ (stdComplexCoord u.1) * starRingEnd ℂ (stdComplexCoord u.2)) *
                (((1 - (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * stdComplexCoord u.1 -
                    (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * stdComplexCoord u.2) *
                 (-(0 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * stdComplexCoord u.1 +
                    (1 - (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * stdComplexCoord u.2))) *
              (stdComplexCoord u.1 * stdComplexCoord u.2) ^ k) =
              fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦
                (starRingEnd ℂ (stdComplexCoord u.1) * starRingEnd ℂ (stdComplexCoord u.2)) *
                  (stdComplexCoord u.1 * stdComplexCoord u.2) ^ (k + 1) := by
            ext u; simp [pow_succ]; ring
          rw [hrew_k, permanent_two_by_two_diag_sub] at hstep
          rw [hstep]; rcases k with _ | k <;> simp
    rw [Finset.sum_congr rfl fun f _ ↦ Finset.prod_congr rfl fun i _ ↦ hcoord i _]
    let m := (Finset.univ \ S).card
    have hf_term : ∀ f : Fin m → Fin N,
        (∏ i : Fin N, if i ∈ S then
            if (Finset.univ.filter fun r ↦ f r = i).card = 0 then
              Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q) else 0
          else if (Finset.univ.filter fun r ↦ f r = i).card = 1 then 1 else 0) =
        if (∀ i ∈ S, (Finset.univ.filter fun r ↦ f r = i).card = 0) ∧
           (∀ i ∉ S, (Finset.univ.filter fun r ↦ f r = i).card = 1) then
          (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ S.card
        else 0 := by
      intro f; split_ifs with hcond
      · rw [← Finset.prod_sdiff (Finset.subset_univ S),
          Finset.prod_eq_one fun i hi ↦ by
            have hni := (Finset.mem_sdiff.mp hi).2; simp [hni, hcond.2 i hni],
          Finset.prod_congr (g := fun _ ↦ Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) rfl
            fun i hi ↦ by simp [hi, hcond.1 i hi],
          Finset.prod_const, one_mul]
      · rw [not_and_or] at hcond; rcases hcond with h1 | h2
        · push Not at h1; obtain ⟨i₀, hi₀, hc0⟩ := h1
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hc0])
        · push Not at h2; obtain ⟨i₀, hi₀, hc1⟩ := h2
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hc1])
    rw [Finset.sum_congr rfl fun f _ ↦ hf_term f, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    have hcard_bij : (Finset.univ.filter fun f : Fin m → Fin N ↦
        (∀ i ∈ S, (Finset.univ.filter fun r ↦ f r = i).card = 0) ∧
        (∀ i ∉ S, (Finset.univ.filter fun r ↦ f r = i).card = 1)).card = m.factorial := by
      have hcard_sub : Fintype.card {i : Fin N // i ∉ S} = m := by
        rw [Fintype.card_subtype]; congr 1; ext i; simp
      have heq_equiv : (Fin m ≃ {i : Fin N // i ∉ S}) ≃
          {f : Fin m → Fin N //
            (∀ i ∈ S, (Finset.univ.filter fun r ↦ f r = i).card = 0) ∧
            (∀ i ∉ S, (Finset.univ.filter fun r ↦ f r = i).card = 1)} :=
        { toFun := fun e ↦ ⟨fun r ↦ (e r).1,
            ⟨fun i hi ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
              fun r _ h ↦ (e r).2 (by dsimp only at h; rwa [h])),
             fun i hi ↦ Finset.card_eq_one.mpr ⟨e.symm ⟨i, hi⟩, by
               ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
               exact ⟨fun h ↦ by
                 have : e r = ⟨i, hi⟩ := Subtype.ext h
                 rw [← this, Equiv.symm_apply_apply], fun h ↦ by simp [h]⟩⟩⟩⟩
          invFun := fun f ↦ Equiv.ofBijective
            (fun r ↦ ⟨f.1 r, fun hi ↦ by
              have h0 := f.2.1 (f.1 r) hi
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
              exact h0 (Finset.mem_univ r) rfl⟩)
            ((Fintype.bijective_iff_surjective_and_card _).mpr
              ⟨fun ⟨i, hi⟩ ↦ by
                obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (f.2.2 i hi)
                refine ⟨r, Subtype.ext ?_⟩
                have : r ∈ Finset.univ.filter (fun r ↦ f.1 r = i) := by rw [hr]; simp
                exact (Finset.mem_filter.mp this).2, (Fintype.card_fin m).trans hcard_sub.symm⟩)
          left_inv := fun e ↦ by ext r; rfl
          right_inv := fun f ↦ by ext r; rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr heq_equiv.symm,
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl _)
          (Fintype.equivOfCardEq (hcard_sub.trans (Fintype.card_fin m).symm))),
        Fintype.card_perm, Fintype.card_fin]
    rw [hcard_bij]; ring
  simp_rw [hS_eval]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
  have hbin : ∀ k ∈ Finset.range (N + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
        (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ S.card *
          (((Finset.univ \ S).card.factorial : ℂ) * ((N : ℝ)⁻¹ : ℂ) ^ (Finset.univ \ S).card)) =
      ∫ η, ((N.choose k : ℂ) * (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ k *
        ((Complex.normSq η : ℂ)) ^ (N - k)) ∂(complexGaussMeasure N) := by
    intro k _
    have hpowc : (Finset.univ.filter fun S : Finset (Fin N) ↦ S.card = k) =
        (Finset.univ : Finset (Fin N)).powersetCard k := by ext S; simp [Finset.mem_powersetCard]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ S.card *
          (((Finset.univ \ S).card.factorial : ℂ) * ((N : ℝ)⁻¹ : ℂ) ^ (Finset.univ \ S).card) =
        (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ k *
          (((N - k).factorial : ℂ) * ((N : ℝ)⁻¹ : ℂ) ^ (N - k)) := by
      intro S hS; rw [Finset.mem_powersetCard] at hS
      have hsc : (Finset.univ \ S).card = N - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS.2]
      rw [hS.2, hsc]
    rw [hpowc, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← integral_complexGaussMeasure_normSq_pow hN (N - k), integral_const_mul, mul_assoc]
  rw [Finset.sum_congr rfl hbin, ← integral_finset_sum' _ fun k _ ↦
    (integrable_complexGaussMeasure_normSq_pow hN (N - k)).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only
  rw [add_pow]; refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma norm_goeRow_le {N : ℕ} (hN : 1 ≤ N) (g : Fin N × Fin N → ℝ)
    (w : Fin N → ℝ × ℝ) (j : Fin N) :
    ‖∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w k) * (g (j, k) : ℂ)‖ ≤
      hBound g * zBound w := by
  have hinv : ‖((Real.sqrt N)⁻¹ : ℂ)‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN))
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fin N, ‖((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w k) * (g (j, k) : ℂ)‖
    _ ≤ ∑ k : Fin N, zBound w * (4 * |g (j, k)|) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖((Real.sqrt N)⁻¹ : ℂ)‖ * ‖stdComplexCoord (w k)‖ ≤ zBound w :=
          (mul_le_mul hinv (norm_stdComplexCoord_le_zBound w k)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact mul_le_mul h1 (by linarith [abs_nonneg (g (j, k))]) (abs_nonneg _)
          (zero_le_one.trans (one_le_zBound w))
    _ ≤ hBound g * zBound w := by
        rw [← Finset.mul_sum, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_zBound w))
        have hsub : ∑ k : Fin N, 4 * |g (j, k)| ≤ ∑ p : Fin N × Fin N, 4 * |g p| := by
          have himg : (∑ k : Fin N, 4 * |g (j, k)|) =
              ∑ p ∈ Finset.univ.image (fun k : Fin N ↦ (j, k)), 4 * |g p| :=
            (Finset.sum_image (f := fun p : Fin N × Fin N ↦ 4 * |g p|)
              (g := fun k : Fin N ↦ (j, k)) fun a _ b _ h ↦ (Prod.mk.inj h).2).symm
          rw [himg]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ by positivity)
        dsimp [hBound]; linarith

private lemma norm_goeQuadRow_le {N : ℕ} (hN : 1 ≤ N) (μ₁ μ₂ : ℂ) (y : Fin 4 → ℝ)
    (g : Fin N × Fin N → ℝ) (w₁ w₂ : Fin N → ℝ × ℝ) (j : Fin N) :
    ‖(μ₁ - herm2OfStd N y 0 0) * stdComplexCoord (w₁ j) -
        herm2OfStd N y 0 1 * stdComplexCoord (w₂ j) -
        ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w₁ k) * (g (j, k) : ℂ)‖ ≤
      3 * (1 + ‖μ₁‖ + ‖μ₂‖) * (qBound y * hBound g) * zBound w₁ * zBound w₂ ∧
    ‖-herm2OfStd N y 1 0 * stdComplexCoord (w₁ j) +
        (μ₂ - herm2OfStd N y 1 1) * stdComplexCoord (w₂ j) -
        ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w₂ k) * (g (j, k) : ℂ)‖ ≤
      3 * (1 + ‖μ₁‖ + ‖μ₂‖) * (qBound y * hBound g) * zBound w₁ * zBound w₂ := by
  obtain ⟨hA, hB⟩ := norm_herm2QuadRow_le hN μ₁ μ₂ y w₁ w₂ j
  have hR1 := norm_goeRow_le hN g w₁ j; have hR2 := norm_goeRow_le hN g w₂ j
  have hSq := one_le_qBound y; have hSH := one_le_hBound g
  have hSw1 := one_le_zBound w₁; have hSw2 := one_le_zBound w₂
  have hC1 : 1 ≤ 1 + ‖μ₁‖ + ‖μ₂‖ := by linarith [norm_nonneg μ₁, norm_nonneg μ₂]
  have hR1' : hBound g * zBound w₁ ≤
      (1 + ‖μ₁‖ + ‖μ₂‖) * (qBound y * hBound g) * zBound w₁ * zBound w₂ := by
    calc hBound g * zBound w₁
      _ = 1 * (1 * hBound g) * zBound w₁ * 1 := by ring
      _ ≤ (1 + ‖μ₁‖ + ‖μ₂‖) * (qBound y * hBound g) * zBound w₁ * zBound w₂ := by gcongr
  have hR2' : hBound g * zBound w₂ ≤
      (1 + ‖μ₁‖ + ‖μ₂‖) * (qBound y * hBound g) * zBound w₁ * zBound w₂ := by
    calc hBound g * zBound w₂
      _ = 1 * (1 * hBound g) * 1 * zBound w₂ := by ring
      _ ≤ (1 + ‖μ₁‖ + ‖μ₂‖) * (qBound y * hBound g) * zBound w₁ * zBound w₂ := by gcongr
  have hA' : 2 * (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂ ≤
      2 * (1 + ‖μ₁‖ + ‖μ₂‖) * (qBound y * hBound g) * zBound w₁ * zBound w₂ := by
    calc 2 * (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂
      _ = 2 * (1 + ‖μ₁‖ + ‖μ₂‖) * (qBound y * 1) * zBound w₁ * zBound w₂ := by ring
      _ ≤ 2 * (1 + ‖μ₁‖ + ‖μ₂‖) * (qBound y * hBound g) * zBound w₁ * zBound w₂ := by gcongr
  refine ⟨(norm_sub_le _ _).trans ?_, (norm_sub_le _ _).trans ?_⟩
  · linarith
  · linarith

private lemma integral_goe_inner_match {N : ℕ} (μ₁ μ₂ : ℂ)
    (w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) :
    (∫ g : Fin N × Fin N → ℝ,
      ∏ p : Fin N × Fin 2,
        if p.2 = 0 then
          μ₁ * stdComplexCoord (w.1 p.1) -
            ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble 1 N g p.1 k *
              stdComplexCoord (w.1 k)
        else
          μ₂ * stdComplexCoord (w.2 p.1) -
            ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble 1 N g p.1 k *
              stdComplexCoord (w.2 k)
      ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1)) =
    ∫ y : Fin 4 → ℝ, ∫ g : Fin N × Fin N → ℝ,
      ∏ j : Fin N,
        (((μ₁ - herm2OfStd N y 0 0) * stdComplexCoord (w.1 j) -
            herm2OfStd N y 0 1 * stdComplexCoord (w.2 j) -
            ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w.1 k) * (g (j, k) : ℂ)) *
         (-herm2OfStd N y 1 0 * stdComplexCoord (w.1 j) +
            (μ₂ - herm2OfStd N y 1 1) * stdComplexCoord (w.2 j) -
            ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w.2 k) * (g (j, k) : ℂ)))
      ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1)
      ∂(Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1) := by
  let P_q := Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 1)
  let P_H := Measure.pi (fun _ : Fin N × Fin N ↦ gaussianReal 0 1)
  rcases w with ⟨w₁, w₂⟩
  let z₁ : Fin N → ℂ := fun j ↦ stdComplexCoord (w₁ j)
  let z₂ : Fin N → ℂ := fun j ↦ stdComplexCoord (w₂ j)
  let m₀ : Fin N × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then μ₁ * z₁ p.1 else μ₂ * z₂ p.1
  let cGOE : (Fin N × Fin 2) → (Fin N × Fin N) → ℂ := fun p q ↦
    -∑ k : Fin N, goeEntryCoeff N p.1 k q.1 q.2 * (if p.2 = 0 then z₁ k else z₂ k)
  let cAux : (Fin N × Fin 2) → (Fin 4 ⊕ (Fin N × Fin N)) → ℂ := fun p ↦
    Sum.elim (herm2Coeff N z₁ z₂ p) (goeRowCoeff N z₁ z₂ p)
  have hL1 : ∀ g : Fin N × Fin N → ℝ,
      (∏ p : Fin N × Fin 2,
        if p.2 = 0 then
          μ₁ * z₁ p.1 - ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble 1 N g p.1 k * z₁ k
        else
          μ₂ * z₂ p.1 - ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble 1 N g p.1 k * z₂ k) =
      ∏ p : Fin N × Fin 2, affineGaussianVar (m₀ p) (cGOE p) g := by
    intro g; refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [affineGaussianVar_apply, m₀, cGOE, gaussianEnsemble_one_eq_sum]
    have hsum_swap : ∀ (z : Fin N → ℂ),
        ∑ k : Fin N, (∑ q : Fin N × Fin N, goeEntryCoeff N p.1 k q.1 q.2 * (g q : ℂ)) * z k =
        ∑ q : Fin N × Fin N, (∑ k : Fin N, goeEntryCoeff N p.1 k q.1 q.2 * z k) * (g q : ℂ) :=
      fun z ↦ by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    split_ifs <;> simp only [hsum_swap, sub_eq_add_neg, neg_mul, Finset.sum_neg_distrib]
  have hL2 : ∀ (y : Fin 4 → ℝ) (g : Fin N × Fin N → ℝ),
      (∏ j : Fin N,
        (((μ₁ - herm2OfStd N y 0 0) * z₁ j - herm2OfStd N y 0 1 * z₂ j -
            ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * z₁ k * (g (j, k) : ℂ)) *
         (-herm2OfStd N y 1 0 * z₁ j + (μ₂ - herm2OfStd N y 1 1) * z₂ j -
            ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * z₂ k * (g (j, k) : ℂ)))) =
      ∏ p : Fin N × Fin 2, affineGaussianVar (m₀ p) (cAux p) (Sum.elim y g) := by
    intro y g
    simp only [Fintype.prod_prod_type, Fin.prod_univ_two, ↓reduceIte, one_ne_zero,
      affineGaussianVar_apply, m₀, cAux, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      herm2Coeff, goeRowCoeff, herm2OfStd_zero_zero, herm2OfStd_one_one,
      herm2OfStd_zero_one, herm2OfStd_one_zero, Fin.sum_univ_four, Fintype.sum_prod_type]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hr0 : (∑ r : Fin N, ∑ k : Fin N,
        (if r = j then -((Real.sqrt N)⁻¹ : ℂ) * z₁ k else 0) * (g (r, k) : ℂ)) =
        -∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * z₁ k * (g (j, k) : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp [Finset.sum_neg_distrib, neg_mul]
      · intro r _ hr; simp [hr]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    have hr1 : (∑ r : Fin N, ∑ k : Fin N,
        (if r = j then -((Real.sqrt N)⁻¹ : ℂ) * z₂ k else 0) * (g (r, k) : ℂ)) =
        -∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * z₂ k * (g (j, k) : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp [Finset.sum_neg_distrib, neg_mul]
      · intro r _ hr; simp [hr]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    rw [hr0, hr1]; push_cast; ring
  have hcov : ∀ p p', ∑ q : Fin N × Fin N, cGOE p q * cGOE p' q =
      ∑ i : Fin 4 ⊕ (Fin N × Fin N), cAux p i * cAux p' i := by
    intro p p'; rw [Fintype.sum_sum_type]
    simp only [cAux, Sum.elim_inl, Sum.elim_inr, herm2Coeff_cov z₁ z₂ p p']
    have hrow : (∑ q : Fin N × Fin N, goeRowCoeff N z₁ z₂ p q * goeRowCoeff N z₁ z₂ p' q) =
        if p.1 = p'.1 then ((N : ℝ)⁻¹ : ℂ) *
          ∑ k : Fin N, (if p.2 = 0 then z₁ k else z₂ k) * (if p'.2 = 0 then z₁ k else z₂ k)
        else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
      · by_cases hp : p.1 = p'.1
        · simp only [hp, ↓reduceIte, goeRowCoeff, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsqN : (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 = ((N : ℝ)⁻¹ : ℂ) := by
            rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          calc (-((Real.sqrt N)⁻¹ : ℂ) * (if p.2 = 0 then z₁ k else z₂ k)) *
                (-((Real.sqrt N)⁻¹ : ℂ) * (if p'.2 = 0 then z₁ k else z₂ k))
            _ = (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 *
                  ((if p.2 = 0 then z₁ k else z₂ k) *
                    (if p'.2 = 0 then z₁ k else z₂ k)) := by ring
            _ = _ := by rw [hsqN]
        · simp only [hp, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [goeRowCoeff, hp]
      · intro r _ hr; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [goeRowCoeff, hr]
      · intro hp; exact (hp (Finset.mem_univ _)).elim
    rw [hrow]
    have hsplit : ∑ q : Fin N × Fin N, cGOE p q * cGOE p' q =
        (∑ k : Fin N, ∑ k' : Fin N,
            (if p.1 = k' ∧ k = p'.1 then ((N : ℝ)⁻¹ : ℂ) else 0) *
              ((if p.2 = 0 then z₁ k else z₂ k) * (if p'.2 = 0 then z₁ k' else z₂ k'))) +
          (∑ k : Fin N, ∑ k' : Fin N,
            (if p.1 = p'.1 ∧ k = k' then ((N : ℝ)⁻¹ : ℂ) else 0) *
              ((if p.2 = 0 then z₁ k else z₂ k) * (if p'.2 = 0 then z₁ k' else z₂ k'))) := by
      calc ∑ q : Fin N × Fin N, cGOE p q * cGOE p' q
        _ = ∑ q : Fin N × Fin N, ∑ k : Fin N, ∑ k' : Fin N,
              (goeEntryCoeff N p.1 k q.1 q.2 * goeEntryCoeff N p'.1 k' q.1 q.2) *
                ((if p.2 = 0 then z₁ k else z₂ k) * (if p'.2 = 0 then z₁ k' else z₂ k')) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            dsimp [cGOE]
            rw [neg_mul_neg, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k' _ ↦ by ring
        _ = ∑ k : Fin N, ∑ k' : Fin N,
              (∑ q : Fin N × Fin N,
                goeEntryCoeff N p.1 k q.1 q.2 * goeEntryCoeff N p'.1 k' q.1 q.2) *
                ((if p.2 = 0 then z₁ k else z₂ k) * (if p'.2 = 0 then z₁ k' else z₂ k')) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k' _ ↦ by rw [Finset.sum_mul]
        _ = _ := by
            simp_rw [goeEntryCoeff_cov, mul_add, add_mul, mul_ite, mul_one, mul_zero,
              Finset.sum_add_distrib]
    rw [hsplit]; congr 1
    · rw [Finset.sum_eq_single p'.1, Finset.sum_eq_single p.1]
      · generalize ha : p.2 = a; generalize hb : p'.2 = b
        fin_cases a <;> fin_cases b <;> simp [mul_assoc, mul_left_comm, mul_comm]
      · intro k' _ hk'; simp [Ne.symm hk']
      · intro hp'; exact (hp' (Finset.mem_univ _)).elim
      · intro k _ hk; simp [hk]
      · intro hp; exact (hp (Finset.mem_univ _)).elim
    · by_cases hp : p.1 = p'.1
      · simp only [hp, ↓reduceIte, true_and, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'; simp [Ne.symm hk']
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · simp only [hp, ↓reduceIte, false_and]; refine Finset.sum_eq_zero fun k _ ↦
          Finset.sum_eq_zero fun k' _ ↦ ?_; simp
  have hmp := (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin 4 ⊕ (Fin N × Fin N) ↦ gaussianReal 0 1)).symm
  change (∫ g : Fin N × Fin N → ℝ, ∏ p : Fin N × Fin 2,
        if p.2 = 0 then
          μ₁ * z₁ p.1 - ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble 1 N g p.1 k * z₁ k
        else
          μ₂ * z₂ p.1 -
            ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble 1 N g p.1 k * z₂ k ∂P_H) = _
  rw [funext hL1, integral_prod_affineGaussian_eq_of_cov (fun _ ↦ rfl) hcov, ← hmp.integral_comp']
  have hrew_sum : (fun p : (Fin 4 → ℝ) × (Fin N × Fin N → ℝ) ↦
      ∏ a : Fin N × Fin 2, affineGaussianVar (m₀ a) (cAux a)
        ((MeasurableEquiv.sumPiEquivProdPi
          (fun _ : Fin 4 ⊕ (Fin N × Fin N) ↦ ℝ)).symm p)) =
      fun p : (Fin 4 → ℝ) × (Fin N × Fin N → ℝ) ↦
        ∏ a : Fin N × Fin 2, affineGaussianVar (m₀ a) (cAux a) (Sum.elim p.1 p.2) := by
    ext ⟨y, g⟩; rfl
  rw [hrew_sum]
  have hint_aux : Integrable (fun p : (Fin 4 → ℝ) × (Fin N × Fin N → ℝ) ↦
      ∏ a : Fin N × Fin 2, affineGaussianVar (m₀ a) (cAux a) (Sum.elim p.1 p.2))
      (P_q.prod P_H) := by
    let B₀ : ℝ := ∑ a : Fin N × Fin 2, ‖m₀ a‖
    let B₁ : Fin 4 → ℝ := fun i ↦ ∑ a : Fin N × Fin 2, ‖cAux a (Sum.inl i)‖
    let B₂ : Fin N × Fin N → ℝ := fun q ↦ ∑ a : Fin N × Fin 2, ‖cAux a (Sum.inr q)‖
    let C : ℝ := ((2 * N).factorial : ℝ) * Real.exp B₀
    have hc_aux : Continuous (fun p : (Fin 4 → ℝ) × (Fin N × Fin N → ℝ) ↦
        ∏ a : Fin N × Fin 2, affineGaussianVar (m₀ a) (cAux a) (Sum.elim p.1 p.2)) :=
      continuous_finset_prod' _ fun a _ ↦
        (continuous_affineGaussianVar _ _).comp (continuous_pi fun i ↦ by
          rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
    refine (((Integrable.fintype_prod (μ := fun _ : Fin 4 ↦ gaussianReal 0 1)
        fun i ↦ integrable_exp_abs_mul_gaussianReal (B₁ i)).mul_prod
      (Integrable.fintype_prod (μ := fun _ : Fin N × Fin N ↦ gaussianReal 0 1)
        fun q ↦ integrable_exp_abs_mul_gaussianReal (B₂ q))).const_mul C).mono'
      hc_aux.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨y, g⟩ ↦ ?_)
    rw [norm_prod]
    have hterm : ∀ a : Fin N × Fin 2,
        ‖affineGaussianVar (m₀ a) (cAux a) (Sum.elim y g)‖ ≤
          B₀ + (∑ i : Fin 4, B₁ i * |y i|) + ∑ q : Fin N × Fin N, B₂ q * |g q| := by
      intro a; refine (norm_affineGaussianVar_le _ _ _).trans ?_
      rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
      have hm := Finset.single_le_sum (f := fun b ↦ ‖m₀ b‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ a)
      have h1 : ∑ i : Fin 4, ‖cAux a (Sum.inl i)‖ * |y i| ≤ ∑ i : Fin 4, B₁ i * |y i| :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b ↦ ‖cAux b (Sum.inl i)‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ a)) (abs_nonneg _)
      have h2 : ∑ q : Fin N × Fin N, ‖cAux a (Sum.inr q)‖ * |g q| ≤
          ∑ q : Fin N × Fin N, B₂ q * |g q| :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b ↦ ‖cAux b (Sum.inr q)‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ a)) (abs_nonneg _)
      dsimp [B₀] at hm ⊢; linarith
    have hy : 0 ≤ B₀ + (∑ i : Fin 4, B₁ i * |y i|) + ∑ q : Fin N × Fin N, B₂ q * |g q| := by
      have h1 : 0 ≤ ∑ i : Fin 4, B₁ i * |y i| := Finset.sum_nonneg fun _ _ ↦ by positivity
      have h2 : 0 ≤ ∑ q : Fin N × Fin N, B₂ q * |g q| := Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp [B₀]; positivity
    have hpow : (B₀ + (∑ i : Fin 4, B₁ i * |y i|) + ∑ q : Fin N × Fin N, B₂ q * |g q|) ^ (2 * N) ≤
        ((2 * N).factorial : ℝ) *
          Real.exp (B₀ + (∑ i : Fin 4, B₁ i * |y i|) + ∑ q : Fin N × Fin N, B₂ q * |g q|) :=
      pow_le_factorial_mul_exp hy (2 * N)
    calc ∏ a : Fin N × Fin 2, ‖affineGaussianVar (m₀ a) (cAux a) (Sum.elim y g)‖
      _ ≤ (B₀ + (∑ i : Fin 4, B₁ i * |y i|) + ∑ q : Fin N × Fin N, B₂ q * |g q|) ^
            (Finset.univ : Finset (Fin N × Fin 2)).card :=
          (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hterm a).trans_eq
            (Finset.prod_const _)
      _ = (B₀ + (∑ i : Fin 4, B₁ i * |y i|) + ∑ q : Fin N × Fin N, B₂ q * |g q|) ^ (2 * N) := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
      _ ≤ C * ((∏ i : Fin 4, Real.exp (B₁ i * |y i|)) *
            ∏ q : Fin N × Fin N, Real.exp (B₂ q * |g q|)) := by
          refine hpow.trans_eq ?_
          dsimp [C]
          rw [Real.exp_add, Real.exp_add, Real.exp_sum, Real.exp_sum, Real.exp_sum]
          ring
  rw [integral_prod _ hint_aux]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp_rw [← hL2 y]; rfl

/-- Proposition `\label{eq:GOE-per-duality}`: Fyodorov's two-point permanental duality for GOE
(`β = 1`):
`𝔼_{H ~ GOE_N}[P_H(μ₁) P_H(μ₂)] =`
`∫_{Herm_2(ℂ)} ∫_ℂ (Per(diag(μ₁, μ₂) - q) + |η|^2)^N dγ_{η, N}(η) dγ_{q, N}(q)`. -/
theorem integral_permCharPoly_mul_goe {N : ℕ} (hN : 1 ≤ N) (μ₁ μ₂ : ℂ) :
    ∫ H, (permCharPoly H).eval μ₁ * (permCharPoly H).eval μ₂ ∂(gaussianEnsembleLaw 1 N) =
      ∫ q, ∫ η,
        (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q) + (Complex.normSq η : ℂ)) ^ N
          ∂(complexGaussMeasure N) ∂(herm2Measure N) := by
  let P_z := Measure.pi (fun _ : Fin N ↦ stdComplexGaussianMeasure)
  let P_q := Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 1)
  let P_H := Measure.pi (fun _ : Fin N × Fin N ↦ gaussianReal 0 1)
  rw [integral_permCharPoly_mul_eq_boson hN μ₁ μ₂]
  simp_rw [integral_goe_inner_match μ₁ μ₂]
  let F : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) → (Fin 4 → ℝ) → (Fin N × Fin N → ℝ) → ℂ :=
    fun w y g ↦ ∏ j : Fin N,
      (starRingEnd ℂ (stdComplexCoord (w.1 j)) * starRingEnd ℂ (stdComplexCoord (w.2 j))) *
        (((μ₁ - herm2OfStd N y 0 0) * stdComplexCoord (w.1 j) -
            herm2OfStd N y 0 1 * stdComplexCoord (w.2 j) -
            ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w.1 k) * (g (j, k) : ℂ)) *
         (-herm2OfStd N y 1 0 * stdComplexCoord (w.1 j) +
            (μ₂ - herm2OfStd N y 1 1) * stdComplexCoord (w.2 j) -
            ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w.2 k) * (g (j, k) : ℂ)))
  have hF_int : Integrable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) ×
      ((Fin 4 → ℝ) × (Fin N × Fin N → ℝ)) ↦ F p.1 p.2.1 p.2.2)
      ((P_z.prod P_z).prod (P_q.prod P_H)) :=
    integrable_quad_boson_prod (P_q.prod P_H) N
      (fun x ↦ qBound x.1 * hBound x.2) (3 * (1 + ‖μ₁‖ + ‖μ₂‖)) (by positivity)
      (fun x ↦ mul_nonneg (zero_le_one.trans (one_le_qBound x.1))
        (zero_le_one.trans (one_le_hBound x.2)))
      (by
        have hmul := (integrable_qBound_pow (2 * N)).mul_prod (integrable_hBound_pow N (2 * N))
        refine hmul.congr (Filter.Eventually.of_forall fun ⟨y, g⟩ ↦ ?_)
        simp only [← mul_pow])
      (fun x w j ↦ (μ₁ - herm2OfStd N x.1 0 0) * stdComplexCoord (w.1 j) -
        herm2OfStd N x.1 0 1 * stdComplexCoord (w.2 j) -
        ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w.1 k) * (x.2 (j, k) : ℂ))
      (fun x w j ↦ -herm2OfStd N x.1 1 0 * stdComplexCoord (w.1 j) +
        (μ₂ - herm2OfStd N x.1 1 1) * stdComplexCoord (w.2 j) -
        ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w.2 k) * (x.2 (j, k) : ℂ))
      (fun j ↦ (by fun_prop : Continuous fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) ×
        ((Fin 4 → ℝ) × (Fin N × Fin N → ℝ)) ↦ _).measurable)
      (fun ⟨y, g⟩ w₁ w₂ j ↦ norm_goeQuadRow_le hN μ₁ μ₂ y g w₁ w₂ j)
  simp_rw [← integral_const_mul, ← Finset.prod_mul_distrib]
  have hswap :
      (∫ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ),
        ∫ y : Fin 4 → ℝ, ∫ g : Fin N × Fin N → ℝ, F w y g ∂P_H ∂P_q ∂(P_z.prod P_z)) =
      ∫ y : Fin 4 → ℝ, ∫ g : Fin N × Fin N → ℝ,
        ∫ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ), F w y g ∂(P_z.prod P_z) ∂P_H ∂P_q := by
    have h1 : (∫ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ),
          ∫ y : Fin 4 → ℝ, ∫ g : Fin N × Fin N → ℝ, F w y g ∂P_H ∂P_q ∂(P_z.prod P_z)) =
        ∫ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ),
          ∫ x : (Fin 4 → ℝ) × (Fin N × Fin N → ℝ),
            F w x.1 x.2 ∂(P_q.prod P_H) ∂(P_z.prod P_z) := by
      refine integral_congr_ae ?_
      filter_upwards [hF_int.prod_right_ae] with w hw
      exact (integral_prod (fun x : (Fin 4 → ℝ) × (Fin N × Fin N → ℝ) ↦ F w x.1 x.2) hw).symm
    rw [h1,
      integral_integral_swap (f := fun w (x : (Fin 4 → ℝ) × (Fin N × Fin N → ℝ)) ↦ F w x.1 x.2)
        hF_int,
      integral_prod (fun x : (Fin 4 → ℝ) × (Fin N × Fin N → ℝ) ↦
        ∫ w, F w x.1 x.2 ∂(P_z.prod P_z)) hF_int.integral_prod_right]
  rw [hswap]
  have hy_eval : ∀ y : Fin 4 → ℝ,
      (∫ g : Fin N × Fin N → ℝ, ∫ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ),
        F w y g ∂(P_z.prod P_z) ∂P_H) =
      ∫ η, (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - herm2OfStd N y) +
        (Complex.normSq η : ℂ)) ^ N ∂(complexGaussMeasure N) := by
    intro y
    have hFy_int : Integrable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × (Fin N × Fin N → ℝ) ↦
        F p.1 y p.2) ((P_z.prod P_z).prod P_H) :=
      integrable_quad_boson_prod P_H N hBound (3 * (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y)
        (by have := one_le_qBound y; positivity)
        (fun g ↦ zero_le_one.trans (one_le_hBound g)) (integrable_hBound_pow N (2 * N))
        (fun g w j ↦ (μ₁ - herm2OfStd N y 0 0) * stdComplexCoord (w.1 j) -
          herm2OfStd N y 0 1 * stdComplexCoord (w.2 j) -
          ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w.1 k) * (g (j, k) : ℂ))
        (fun g w j ↦ -herm2OfStd N y 1 0 * stdComplexCoord (w.1 j) +
          (μ₂ - herm2OfStd N y 1 1) * stdComplexCoord (w.2 j) -
          ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w.2 k) * (g (j, k) : ℂ))
        (fun j ↦ (by fun_prop : Continuous fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) ×
          (Fin N × Fin N → ℝ) ↦ _).measurable)
        (fun g w₁ w₂ j ↦ by
          obtain ⟨h1, h2⟩ := norm_goeQuadRow_le hN μ₁ μ₂ y g w₁ w₂ j
          refine ⟨h1.trans_eq (by ring), h2.trans_eq (by ring)⟩)
    rw [(integral_integral_swap (f := fun w g ↦ F w y g) hFy_int).symm]
    have hrow_int : ∀ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ),
        (∫ g : Fin N × Fin N → ℝ, F w y g ∂P_H) =
        ∏ j : Fin N,
          (starRingEnd ℂ (stdComplexCoord (w.1 j)) * starRingEnd ℂ (stdComplexCoord (w.2 j))) *
            ((((μ₁ - herm2OfStd N y 0 0) * stdComplexCoord (w.1 j) -
                herm2OfStd N y 0 1 * stdComplexCoord (w.2 j)) *
              (-herm2OfStd N y 1 0 * stdComplexCoord (w.1 j) +
                (μ₂ - herm2OfStd N y 1 1) * stdComplexCoord (w.2 j))) +
             ((N : ℝ)⁻¹ : ℂ) * ∑ k : Fin N, stdComplexCoord (w.1 k) * stdComplexCoord (w.2 k)) := by
      intro ⟨w₁, w₂⟩
      dsimp only [F]
      set q00 := herm2OfStd N y 0 0; set q01 := herm2OfStd N y 0 1
      set q10 := herm2OfStd N y 1 0; set q11 := herm2OfStd N y 1 1
      rw [integral_pi_curry (gaussianReal 0 1)]
      simp only [Function.uncurry_apply_pair]
      rw [integral_fintype_prod_eq_prod
        (μ := fun _ : Fin N ↦ Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)
        (f := fun j (r : Fin N → ℝ) ↦
          (starRingEnd ℂ (stdComplexCoord (w₁ j)) * starRingEnd ℂ (stdComplexCoord (w₂ j))) *
            (((μ₁ - q00) * stdComplexCoord (w₁ j) - q01 * stdComplexCoord (w₂ j) -
                ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w₁ k) * (r k : ℂ)) *
             (-q10 * stdComplexCoord (w₁ j) + (μ₂ - q11) * stdComplexCoord (w₂ j) -
                ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w₂ k) * (r k : ℂ))))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]; congr 1
      let A := (μ₁ - q00) * stdComplexCoord (w₁ j) - q01 * stdComplexCoord (w₂ j)
      let B := -q10 * stdComplexCoord (w₁ j) + (μ₂ - q11) * stdComplexCoord (w₂ j)
      let c₁ : Fin N → ℂ := fun k ↦ -((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w₁ k)
      let c₂ : Fin N → ℂ := fun k ↦ -((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w₂ k)
      have hrew_r : ∀ r : Fin N → ℝ,
          ((A - ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w₁ k) * (r k : ℂ)) *
           (B - ∑ k : Fin N, ((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w₂ k) * (r k : ℂ))) =
          (A * B) + (A * (affineGaussianVar 0 c₂ r - 0)) +
          (B * (affineGaussianVar 0 c₁ r - 0)) +
          ((affineGaussianVar 0 c₁ r - 0) * (affineGaussianVar 0 c₂ r - 0)) := by
        intro r
        simp only [affineGaussianVar_apply, c₁, c₂, sub_zero, zero_add, neg_mul,
          Finset.sum_neg_distrib]
        ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hrew_r)]
      have h1 := (integrable_affineGaussianVar_sub 0 c₂).const_mul A
      have h2 := (integrable_affineGaussianVar_sub 0 c₁).const_mul B
      have h3 := integrable_centered_affineGaussianVar_mul 0 0 c₁ c₂
      have h01 : Integrable (fun r : Fin N → ℝ ↦ A * B + A * (affineGaussianVar 0 c₂ r - 0))
          (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) := (integrable_const (A * B)).add h1
      have h012 : Integrable (fun r : Fin N → ℝ ↦
          A * B + A * (affineGaussianVar 0 c₂ r - 0) + B * (affineGaussianVar 0 c₁ r - 0))
          (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) := h01.add h2
      rw [integral_add h012 h3, integral_add h01 h2, integral_add (integrable_const _) h1,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        integral_centered_affineGaussianVar_mul]
      simp only [sub_zero, integral_affineGaussianVar, mul_zero, add_zero]
      congr 1; simp only [c₁, c₂, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsqN : (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 = ((N : ℝ)⁻¹ : ℂ) := by
        rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      rw [show (-((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w₁ k)) *
          (-((Real.sqrt N)⁻¹ : ℂ) * stdComplexCoord (w₂ k)) =
          (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 * (stdComplexCoord (w₁ k) * stdComplexCoord (w₂ k)) by ring,
        hsqN]
    simp_rw [hrow_int]
    exact integral_goe_boson_factor hN μ₁ μ₂ (herm2OfStd N y)
  have hc_outer : Continuous (fun q : Matrix (Fin 2) (Fin 2) ℂ ↦
      ∫ η, (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q) + (Complex.normSq η : ℂ)) ^ N
        ∂(complexGaussMeasure N)) := by
    have hc_perm : Continuous (fun q : Matrix (Fin 2) (Fin 2) ℂ ↦
        Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) := by
      simp_rw [permanent_two_by_two_diag_sub]; fun_prop
    have hrew_q : ∀ q : Matrix (Fin 2) (Fin 2) ℂ,
        (∫ η, (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q) + (Complex.normSq η : ℂ)) ^ N
          ∂(complexGaussMeasure N)) =
        ∑ k ∈ Finset.range (N + 1),
          (N.choose k : ℂ) * (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ k *
            ∫ η, ((Complex.normSq η : ℂ)) ^ (N - k) ∂(complexGaussMeasure N) := by
      intro q; simp_rw [add_pow]
      rw [integral_finset_sum' _ fun k _ ↦ by
        refine ((integrable_complexGaussMeasure_normSq_pow hN (N - k)).const_mul
          ((N.choose k : ℂ) * (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ k)).congr
          (Filter.Eventually.of_forall fun _ ↦ by ring)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : (fun η : ℂ ↦
          (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ k *
            ((Complex.normSq η : ℂ)) ^ (N - k) * (N.choose k : ℂ)) =
          fun η : ℂ ↦
            ((N.choose k : ℂ) * (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ k) *
              ((Complex.normSq η : ℂ)) ^ (N - k) := by
        ext η; ring
      rw [hterm, integral_const_mul, mul_assoc]
    rw [show (fun q : Matrix (Fin 2) (Fin 2) ℂ ↦
        ∫ η, (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q) + (Complex.normSq η : ℂ)) ^ N
          ∂(complexGaussMeasure N)) =
        fun q ↦ ∑ k ∈ Finset.range (N + 1),
          (N.choose k : ℂ) * (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ k *
            ∫ η, ((Complex.normSq η : ℂ)) ^ (N - k) ∂(complexGaussMeasure N) from funext hrew_q]
    refine continuous_finset_sum' _ fun k _ ↦ ?_
    exact (continuous_const.mul (hc_perm.pow k)).mul continuous_const
  rw [integral_congr_ae (Filter.Eventually.of_forall hy_eval),
    herm2Measure_eq_map_pi hN,
    integral_map (measurable_herm2OfStd N).aemeasurable hc_outer.aestronglyMeasurable]

end Papers.arxiv_2608_26038
