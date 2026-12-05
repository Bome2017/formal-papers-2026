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

public import Papers.arxiv_2608_26038.FyodorovGOE
public import Papers.arxiv_2608_26038.ScalarDuality

import Mathlib.Probability.HasLaw

/-!
# Scalar Two-Point Permanental Duality for GOE and GUE

Formalizes the `HasLaw` expectation wrappers for Propositions 2.3 (`\label{eq:GUE-per-duality}`)
and 2.4 (`\label{eq:GOE-per-duality}`), the `2 × 2` + `ℂ` auxiliary Gaussian reduction for GOE,
and Proposition 2.6 (`\label{prop:scalar-permanent-duality}`, `\label{eq:GUE-per-scalar}`,
`\label{eq:GOE-per-scalar}`) of Feng and Yao (`arXiv:2608.26038`, Section 2).

## Main declarations

* `Papers.«arxiv-2608.26038».integrable_permCharPoly_mul_gaussianEnsembleLaw`,
  `Papers.«arxiv-2608.26038».hasLaw_integral_permCharPoly_mul_gue`,
  `Papers.«arxiv-2608.26038».hasLaw_integral_permCharPoly_mul_goe`: integrability and `HasLaw`
  forms of Fyodorov's two-point permanental dualities.
* `Papers.«arxiv-2608.26038».integrable_gammaPairLaw_sub_I_pow`,
  `Papers.«arxiv-2608.26038».integral_goe_aux_per_diag_ix`,
  `Papers.«arxiv-2608.26038».integral_permCharPoly_ix_neg_ix_gue`,
  `Papers.«arxiv-2608.26038».integral_permCharPoly_ix_neg_ix_goe`,
  `Papers.«arxiv-2608.26038».hasLaw_integral_permCharPoly_ix_neg_ix_gue`,
  `Papers.«arxiv-2608.26038».hasLaw_integral_permCharPoly_ix_neg_ix_goe`,
  `Papers.«arxiv-2608.26038».integral_permCharPoly_ix_neg_ix_gaussianEnsembleLaw`:
  Proposition 2.6 (`\label{prop:scalar-permanent-duality}`).

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`),
Section 2 (`\label{eq:GUE-per-duality}`, `\label{eq:GOE-per-duality}`,
`\label{prop:scalar-permanent-duality}`, lines 389–621).

-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric Polynomial ProbabilityTheory Real Set
open TauCeti Topology
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2608_26038

/-! ### Polynomial growth bounds and `HasLaw` transfers for `permCharPoly` -/

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integrable_zero α ℂ μ
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hint_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Measurability of `TauCeti.Probability.gaussianEnsemble β N`. -/
theorem measurable_gaussianEnsemble (β N : ℕ) :
    Measurable (fun g : Fin N × Fin N → ℝ ↦ TauCeti.Probability.gaussianEnsemble β N g) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
    simp_rw [TauCeti.Probability.gaussianEnsemble_apply]; fun_prop

private lemma continuous_eval_permCharPoly (N : ℕ) (z : ℂ) :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ ↦ (permCharPoly A).eval z) := by
  simp_rw [eval_permCharPoly, Matrix.permanent]
  exact continuous_finsetSum _ fun σ _ ↦ continuous_finsetProd _ fun i _ ↦
    continuous_const.sub ((continuous_apply i).comp ((continuous_apply (σ i)).comp continuous_id))

/-- Entry-sum polynomial bound `‖P_A(z)‖ ≤ N! (‖z‖ + ∑_{i, j} ‖A_{i, j}‖)^N`. -/
theorem norm_eval_permCharPoly_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    ‖(permCharPoly A).eval z‖ ≤
      (N.factorial : ℝ) * (‖z‖ + ∑ p : Fin N × Fin N, ‖A p.1 p.2‖) ^ N := by
  let S : ℝ := ∑ p : Fin N × Fin N, ‖A p.1 p.2‖
  rw [eval_permCharPoly, Matrix.permanent]
  calc ‖∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, (Matrix.scalar (Fin N) z - A) (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, ‖(Matrix.scalar (Fin N) z - A) (σ i) i‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ Finset.norm_prod_le _ _)
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), (‖z‖ + S) ^ N := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        calc ∏ i : Fin N, ‖(Matrix.scalar (Fin N) z - A) (σ i) i‖
            ≤ ∏ _i : Fin N, (‖z‖ + S) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
              have hent : ‖A (σ i) i‖ ≤ S :=
                Finset.single_le_sum (f := fun p : Fin N × Fin N ↦ ‖A p.1 p.2‖)
                  (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (σ i, i))
              have hsc : ‖Matrix.scalar (Fin N) z (σ i) i‖ ≤ ‖z‖ := by
                by_cases h : σ i = i <;> simp [Matrix.scalar_apply, h]
              exact (norm_sub_le _ _).trans (add_le_add hsc hent)
          _ = (‖z‖ + S) ^ N := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (N.factorial : ℝ) * (‖z‖ + S) ^ N := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma norm_gaussianEnsemble_entry_le {β N : ℕ} (hN : 1 ≤ N)
    (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    ‖TauCeti.Probability.gaussianEnsemble β N g i j‖ ≤
      2 * ∑ q : Fin N × Fin N, |g q| := by
  have hinv_le : (Real.sqrt (N : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hN))
  have hle_sum (p : Fin N × Fin N) : |g p| ≤ ∑ q : Fin N × Fin N, |g q| :=
    Finset.single_le_sum (f := fun q : Fin N × Fin N ↦ |g q|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  rw [TauCeti.Probability.gaussianEnsemble_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) hinv_le).trans ?_
  by_cases hβ : β = 1
  · simp only [hβ, ↓reduceIte]
    split_ifs with hij hlt
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul hsqrt2_le (hle_sum (i, i)) (abs_nonneg _) (by norm_num)
    · rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [hle_sum (i, j), abs_nonneg (g (i, j))]
    · rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [hle_sum (j, i), abs_nonneg (g (j, i))]
  · simp only [hβ, ↓reduceIte]
    split_ifs with hij hlt
    · rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [hle_sum (i, i), abs_nonneg (g (i, i))]
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖(g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ)‖ ≤ |g (i, j)| + |g (j, i)| :=
        (norm_add_le _ _).trans (by simp [Real.norm_eq_abs])
      have h2 := div_le_self (norm_nonneg ((g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ))) hsqrt2_ge1
      linarith [hle_sum (i, j), hle_sum (j, i)]
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖(g (j, i) : ℂ) - Complex.I * (g (i, j) : ℂ)‖ ≤ |g (j, i)| + |g (i, j)| :=
        (norm_sub_le _ _).trans (by simp [Real.norm_eq_abs])
      have h2 := div_le_self (norm_nonneg ((g (j, i) : ℂ) - Complex.I * (g (i, j) : ℂ))) hsqrt2_ge1
      linarith [hle_sum (i, j), hle_sum (j, i)]

private lemma entry_sum_gaussianEnsemble_le {β N : ℕ} (hN : 1 ≤ N) (g : Fin N × Fin N → ℝ) :
    (∑ p : Fin N × Fin N, ‖TauCeti.Probability.gaussianEnsemble β N g p.1 p.2‖) ≤
      (2 * (N : ℝ) ^ 2) * ∑ q : Fin N × Fin N, |g q| := by
  calc ∑ p : Fin N × Fin N, ‖TauCeti.Probability.gaussianEnsemble β N g p.1 p.2‖
      ≤ ∑ _p : Fin N × Fin N, (2 * ∑ q : Fin N × Fin N, |g q|) :=
        Finset.sum_le_sum fun p _ ↦ norm_gaussianEnsemble_entry_le hN g p.1 p.2
    _ = (2 * (N : ℝ) ^ 2) * ∑ q : Fin N × Fin N, |g q| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

private lemma integrable_linear_pow_pi_gaussian {ι : Type*} [Fintype ι]
    (B₀ B₁ : ℝ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (k : ℕ) :
    Integrable (fun g : ι → ℝ ↦ (B₀ + B₁ * ∑ q : ι, |g q|) ^ k)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hexp_abs (c : ℝ) : Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
      (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; simp only [Pi.add_apply]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-c * x)]
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * x)]
  let C : ℝ := (k.factorial : ℝ) * Real.exp B₀
  have hcont_g : Continuous (fun g : ι → ℝ ↦ (B₀ + B₁ * ∑ q : ι, |g q|) ^ k) :=
    (continuous_const.add (continuous_const.mul
      (continuous_finsetSum _ fun q _ ↦ (continuous_apply q).abs))).pow k
  refine ((Integrable.fintype_prod (μ := fun _ : ι ↦ gaussianReal 0 1)
      fun _ ↦ hexp_abs B₁).const_mul C).mono'
    hcont_g.aestronglyMeasurable (Eventually.of_forall fun g ↦ ?_)
  have hnn : 0 ≤ B₀ + B₁ * ∑ q : ι, |g q| :=
    add_nonneg hB₀ (mul_nonneg hB₁ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  rw [Real.norm_of_nonneg (pow_nonneg hnn k)]
  have h1 := Real.pow_div_factorial_le_exp (B₀ + B₁ * ∑ q : ι, |g q|) hnn k
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h1
  refine h1.trans_eq ?_
  dsimp only [C]
  rw [Real.exp_add, Finset.mul_sum, Real.exp_sum]
  ring

/-- Integrability of any power of the entry `ℓ¹` sum under `gaussianEnsembleLaw β N` (`1 ≤ N`). -/
theorem integrable_entrySum_pow_gaussianEnsembleLaw {β N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    Integrable (fun A : Matrix (Fin N) (Fin N) ℂ ↦ (∑ p : Fin N × Fin N, ‖A p.1 p.2‖) ^ k)
      (gaussianEnsembleLaw β N) := by
  have hcont : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ ↦
      (∑ p : Fin N × Fin N, ‖A p.1 p.2‖) ^ k) :=
    (continuous_finsetSum _ fun p _ ↦
      ((continuous_apply p.2).comp (continuous_apply p.1)).norm).pow k
  rw [gaussianEnsembleLaw_def,
    integrable_map_measure hcont.aestronglyMeasurable
      (measurable_gaussianEnsemble β N).aemeasurable]
  refine (integrable_linear_pow_pi_gaussian 0 (2 * (N : ℝ) ^ 2) le_rfl (by positivity) k).mono'
    (hcont.measurable.comp (measurable_gaussianEnsemble β N)).aestronglyMeasurable
    (Eventually.of_forall fun g ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) k), zero_add]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (entry_sum_gaussianEnsemble_le hN g) k

/-- Integrability of `H ↦ P_H(μ₁) P_H(μ₂)` under `gaussianEnsembleLaw β N` for `1 ≤ N`. -/
theorem integrable_permCharPoly_mul_gaussianEnsembleLaw {β N : ℕ} (hN : 1 ≤ N) (μ₁ μ₂ : ℂ) :
    Integrable (fun H : Matrix (Fin N) (Fin N) ℂ ↦
      (permCharPoly H).eval μ₁ * (permCharPoly H).eval μ₂) (gaussianEnsembleLaw β N) := by
  have hc : Continuous (fun H : Matrix (Fin N) (Fin N) ℂ ↦
      (permCharPoly H).eval μ₁ * (permCharPoly H).eval μ₂) :=
    (continuous_eval_permCharPoly N μ₁).mul (continuous_eval_permCharPoly N μ₂)
  rw [gaussianEnsembleLaw_def,
    integrable_map_measure hc.aestronglyMeasurable (measurable_gaussianEnsemble β N).aemeasurable]
  let M₀ : ℝ := max ‖μ₁‖ ‖μ₂‖
  refine ((integrable_linear_pow_pi_gaussian M₀ (2 * (N : ℝ) ^ 2) (by positivity)
      (by positivity) (2 * N)).const_mul ((N.factorial : ℝ) ^ 2)).mono'
    (hc.measurable.comp (measurable_gaussianEnsemble β N)).aestronglyMeasurable
    (Eventually.of_forall fun g ↦ ?_)
  dsimp only [Function.comp_apply]
  let A := TauCeti.Probability.gaussianEnsemble β N g
  have h1 := (norm_eval_permCharPoly_le A μ₁).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (add_le_add (le_max_left ‖μ₁‖ ‖μ₂‖) (entry_sum_gaussianEnsemble_le hN g)) N)
      (Nat.cast_nonneg _))
  have h2 := (norm_eval_permCharPoly_le A μ₂).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (add_le_add (le_max_right ‖μ₁‖ ‖μ₂‖) (entry_sum_gaussianEnsemble_le hN g)) N)
      (Nat.cast_nonneg _))
  rw [norm_mul]
  calc ‖(permCharPoly A).eval μ₁‖ * ‖(permCharPoly A).eval μ₂‖
      ≤ ((N.factorial : ℝ) * (M₀ + 2 * (N : ℝ) ^ 2 * ∑ q : Fin N × Fin N, |g q|) ^ N) *
          ((N.factorial : ℝ) * (M₀ + 2 * (N : ℝ) ^ 2 * ∑ q : Fin N × Fin N, |g q|) ^ N) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (N.factorial : ℝ) ^ 2 *
          (M₀ + 2 * (N : ℝ) ^ 2 * ∑ q : Fin N × Fin N, |g q|) ^ (2 * N) := by
        rw [show 2 * N = N + N from two_mul N, pow_add]; ring

/-- `HasLaw` form of Proposition 2.3 (`\label{eq:GUE-per-duality}`): for any random matrix `H` on
`(Ω, P)` with law `gaussianEnsembleLaw 2 N` (`1 ≤ N`), `P_H(μ₁) P_H(μ₂)` is integrable and its
expectation equals the `2 × 2` Hermitian Gaussian integral. -/
theorem hasLaw_integral_permCharPoly_mul_gue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : HasLaw H (gaussianEnsembleLaw 2 N) P) (μ₁ μ₂ : ℂ) :
    Integrable (fun ω ↦ (permCharPoly (H ω)).eval μ₁ * (permCharPoly (H ω)).eval μ₂) P ∧
      ∫ ω, (permCharPoly (H ω)).eval μ₁ * (permCharPoly (H ω)).eval μ₂ ∂P =
        ∫ q, (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ N ∂(herm2Measure N) := by
  have hc : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ ↦
      (permCharPoly A).eval μ₁ * (permCharPoly A).eval μ₂) :=
    (continuous_eval_permCharPoly N μ₁).mul (continuous_eval_permCharPoly N μ₂)
  constructor
  · have hint := integrable_permCharPoly_mul_gaussianEnsembleLaw (β := 2) hN μ₁ μ₂
    rw [← hH.map_eq, integrable_map_measure hc.aestronglyMeasurable hH.aemeasurable] at hint
    exact hint
  · rw [← integral_permCharPoly_mul_gue hN μ₁ μ₂, ← hH.map_eq,
      integral_map hH.aemeasurable hc.aestronglyMeasurable]

/-- `HasLaw` form of Proposition 2.4 (`\label{eq:GOE-per-duality}`): for any random matrix `H` on
`(Ω, P)` with law `gaussianEnsembleLaw 1 N` (`1 ≤ N`), `P_H(μ₁) P_H(μ₂)` is integrable and its
expectation equals the `2 × 2` Hermitian plus scalar complex Gaussian integral. -/
theorem hasLaw_integral_permCharPoly_mul_goe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : HasLaw H (gaussianEnsembleLaw 1 N) P) (μ₁ μ₂ : ℂ) :
    Integrable (fun ω ↦ (permCharPoly (H ω)).eval μ₁ * (permCharPoly (H ω)).eval μ₂) P ∧
      ∫ ω, (permCharPoly (H ω)).eval μ₁ * (permCharPoly (H ω)).eval μ₂ ∂P =
        ∫ q, ∫ η,
          (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q) + (Complex.normSq η : ℂ)) ^ N
            ∂(complexGaussMeasure N) ∂(herm2Measure N) := by
  have hc : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ ↦
      (permCharPoly A).eval μ₁ * (permCharPoly A).eval μ₂) :=
    (continuous_eval_permCharPoly N μ₁).mul (continuous_eval_permCharPoly N μ₂)
  constructor
  · have hint := integrable_permCharPoly_mul_gaussianEnsembleLaw (β := 1) hN μ₁ μ₂
    rw [← hH.map_eq, integrable_map_measure hc.aestronglyMeasurable hH.aemeasurable] at hint
    exact hint
  · rw [← integral_permCharPoly_mul_goe hN μ₁ μ₂, ← hH.map_eq,
      integral_map hH.aemeasurable hc.aestronglyMeasurable]

/-! ### Proposition 2.6 (`\label{prop:scalar-permanent-duality}`) -/

private lemma integral_abs_sub_rpow_mul_exp_neg_sq {α b : ℝ} (hα : -1 < α) (hb : 0 < b) :
    (∫ y : ℝ × ℝ, |y.1 - y.2| ^ α * Real.exp (-b * (y.1 ^ 2 + y.2 ^ 2))) =
      2 ^ (α / 2) * Real.sqrt (Real.pi / b) * b ^ (-(α + 1) / 2) *
        Real.Gamma ((α + 1) / 2) := by
  rw [integral_prod_orth2]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsimp : (fun u : ℝ × ℝ ↦
      |(u.1 + u.2) / Real.sqrt 2 - (u.1 - u.2) / Real.sqrt 2| ^ α *
        Real.exp (-b * (((u.1 + u.2) / Real.sqrt 2) ^ 2 +
          ((u.1 - u.2) / Real.sqrt 2) ^ 2))) =
      fun u : ℝ × ℝ ↦ (2 ^ (α / 2) * Real.exp (-b * u.1 ^ 2)) *
        (|u.2| ^ α * Real.exp (-b * u.2 ^ 2)) := by
    ext u
    have hdiff : |(u.1 + u.2) / Real.sqrt 2 - (u.1 - u.2) / Real.sqrt 2| =
        Real.sqrt 2 * |u.2| := by
      have h1 : (u.1 + u.2) / Real.sqrt 2 - (u.1 - u.2) / Real.sqrt 2 =
          (2 / Real.sqrt 2) * u.2 := by ring
      have h2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by
        rw [div_eq_iff (by positivity), ← sq]; exact hsq2.symm
      rw [h1, h2, abs_mul, abs_of_pos (by positivity)]
    have hsum : ((u.1 + u.2) / Real.sqrt 2) ^ 2 + ((u.1 - u.2) / Real.sqrt 2) ^ 2 =
        u.1 ^ 2 + u.2 ^ 2 := by
      calc ((u.1 + u.2) / Real.sqrt 2) ^ 2 + ((u.1 - u.2) / Real.sqrt 2) ^ 2
          = 2 * (u.1 ^ 2 + u.2 ^ 2) / Real.sqrt 2 ^ 2 := by ring
        _ = u.1 ^ 2 + u.2 ^ 2 := by rw [hsq2]; ring
    have hpow2 : (Real.sqrt 2) ^ α = 2 ^ (α / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hdiff, hsum, Real.mul_rpow (by positivity) (abs_nonneg _), hpow2,
      show -b * (u.1 ^ 2 + u.2 ^ 2) = -b * u.1 ^ 2 + -b * u.2 ^ 2 by ring, Real.exp_add]
    ring
  rw [hsimp, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ 2 ^ (α / 2) * Real.exp (-b * x ^ 2))
      (fun y : ℝ ↦ |y| ^ α * Real.exp (-b * y ^ 2)),
    integral_const_mul, integral_gaussian b, integral_even_rpow_mul_exp_neg_mul_sq hα hb]
  ring

/-- Integrability of `(y₁, y₂) ↦ |y₁ - y₂|^α exp(-b (y₁² + y₂²))` on `ℝ × ℝ` (`-1 < α`, `0 < b`). -/
theorem integrable_abs_sub_rpow_mul_exp_neg_sq {α b : ℝ} (hα : -1 < α) (hb : 0 < b) :
    Integrable (fun y : ℝ × ℝ ↦ |y.1 - y.2| ^ α * Real.exp (-b * (y.1 ^ 2 + y.2 ^ 2)))
      volume := by
  have hne : (∫ y : ℝ × ℝ, |y.1 - y.2| ^ α * Real.exp (-b * (y.1 ^ 2 + y.2 ^ 2))) ≠ 0 := by
    rw [integral_abs_sub_rpow_mul_exp_neg_sq hα hb]
    exact (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb))) (Real.rpow_pos_of_pos hb _))
      (Real.Gamma_pos_of_pos (by linarith))).ne'
  by_contra hnot; rw [integral_undef hnot] at hne; exact hne rfl

/-- Absolute convergence of `∫ (x - i y₁)^N (x - i y₂)^N dΓ_{α, N}(y₁, y₂)` for `-1 < α` and
`0 < N` (`\label{prop:scalar-permanent-duality}`). -/
theorem integrable_gammaPairLaw_sub_I_pow {α : ℝ} (hα : -1 < α) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    Integrable (fun y : ℝ × ℝ ↦ ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N)
      (gammaPairLaw α N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hZpos : 0 < ZAlpha α N := ZAlpha_pos hα hN
  have hm_dens : Measurable (fun y : ℝ × ℝ ↦
      ENNReal.ofReal ((ZAlpha α N)⁻¹ * gammaKernelWeight α N y)) := by
    refine Measurable.ennreal_ofReal (measurable_const.mul ?_)
    rw [funext (gammaKernelWeight_apply α N)]
    fun_prop
  rw [gammaPairLaw_def,
    integrable_withDensity_iff_integrable_smul₀' hm_dens.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let C : ℝ := (ZAlpha α N)⁻¹ * ((x ^ 2 + 1) * Real.exp 1) ^ N
  refine ((integrable_abs_sub_rpow_mul_exp_neg_sq hα
      (by positivity : 0 < (N : ℝ) / 4)).const_mul C).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · refine (Measurable.smul hm_dens.ennreal_toReal ?_).aestronglyMeasurable
    fun_prop
  · have hnn : 0 ≤ (ZAlpha α N)⁻¹ * gammaKernelWeight α N y := by
      rw [gammaKernelWeight_apply]; positivity
    rw [ENNReal.toReal_ofReal hnn, norm_smul, Real.norm_of_nonneg hnn, ← mul_pow, norm_pow,
      gammaKernelWeight_apply]
    have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_I_mul_prod_le x y.1 y.2) N
    have h1 := pow_add_mul_exp_neg_le (N := N) (x ^ 2) ((y.1 ^ 2 + y.2 ^ 2) / 2) 1
      (sq_nonneg x) (by positivity) zero_lt_one
    simp only [inv_one, one_mul, mul_one] at h1
    have h2 : Real.exp (-((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2)) *
        ‖((x : ℂ) - Complex.I * (y.1 : ℂ)) * ((x : ℂ) - Complex.I * (y.2 : ℂ))‖ ^ N ≤
        ((x ^ 2 + 1) * Real.exp 1) ^ N * Real.exp (-((N : ℝ) / 4) * (y.1 ^ 2 + y.2 ^ 2)) := by
      calc Real.exp (-((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2)) *
            ‖((x : ℂ) - Complex.I * (y.1 : ℂ)) * ((x : ℂ) - Complex.I * (y.2 : ℂ))‖ ^ N
          ≤ (x ^ 2 + (y.1 ^ 2 + y.2 ^ 2) / 2) ^ N *
              Real.exp (-(N : ℝ) * ((y.1 ^ 2 + y.2 ^ 2) / 2)) := by
            rw [mul_comm, show -(N : ℝ) * ((y.1 ^ 2 + y.2 ^ 2) / 2) =
              -((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2) by ring]
            exact mul_le_mul_of_nonneg_right h0 (Real.exp_nonneg _)
        _ ≤ ((x ^ 2 + 1) * Real.exp 1) ^ N *
              Real.exp (-((N : ℝ) / 2) * ((y.1 ^ 2 + y.2 ^ 2) / 2)) := h1
        _ = ((x ^ 2 + 1) * Real.exp 1) ^ N *
              Real.exp (-((N : ℝ) / 4) * (y.1 ^ 2 + y.2 ^ 2)) := by congr 2; ring
    calc (ZAlpha α N)⁻¹ * (|y.1 - y.2| ^ α * Real.exp (-((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2))) *
          ‖((x : ℂ) - Complex.I * (y.1 : ℂ)) * ((x : ℂ) - Complex.I * (y.2 : ℂ))‖ ^ N
        = ((ZAlpha α N)⁻¹ * |y.1 - y.2| ^ α) *
            (Real.exp (-((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2)) *
              ‖((x : ℂ) - Complex.I * (y.1 : ℂ)) * ((x : ℂ) - Complex.I * (y.2 : ℂ))‖ ^ N) := by
          ring
      _ ≤ ((ZAlpha α N)⁻¹ * |y.1 - y.2| ^ α) *
            (((x ^ 2 + 1) * Real.exp 1) ^ N *
              Real.exp (-((N : ℝ) / 4) * (y.1 ^ 2 + y.2 ^ 2))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C * (|y.1 - y.2| ^ α * Real.exp (-((N : ℝ) / 4) * (y.1 ^ 2 + y.2 ^ 2))) := by
          dsimp only [C]; ring

private lemma complexGaussMeasure_integral_eq {N : ℕ} (hN : 0 < N) {g : ℂ → ℂ}
    (hg : Continuous g) :
    (∫ η : ℂ, g η ∂(complexGaussMeasure N)) =
      ∫ u : ℝ × ℝ,
        (((N : ℝ) / Real.pi) * Real.exp (-(N : ℝ) * (u.1 ^ 2 + u.2 ^ 2))) •
          g ((u.1 : ℂ) + Complex.I * u.2) ∂(volume.prod volume) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let v : ℝ≥0 := NNReal.mk (2 * (N : ℝ))⁻¹ (by positivity)
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (inv_ne_zero (mul_ne_zero two_ne_zero hNpos.ne'))
  rw [complexGaussMeasure_def]; dsimp only
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable,
    gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  congr 1
  simp only [gaussianPDF_def, ENNReal.toReal_mul, gaussianPDFReal_def, sub_zero, v, NNReal.coe_mk]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hsq : Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹) *
      Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹) = Real.pi * (N : ℝ)⁻¹ := by
    rw [Real.mul_self_sqrt (by positivity)]; field_simp
  calc (Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹))⁻¹ *
        Real.exp (-u.1 ^ 2 / (2 * (2 * (N : ℝ))⁻¹)) *
        ((Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹))⁻¹ *
          Real.exp (-u.2 ^ 2 / (2 * (2 * (N : ℝ))⁻¹)))
      = (Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹) *
          Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹))⁻¹ *
          (Real.exp (-u.1 ^ 2 / (2 * (2 * (N : ℝ))⁻¹)) *
            Real.exp (-u.2 ^ 2 / (2 * (2 * (N : ℝ))⁻¹))) := by ring
    _ = ((N : ℝ) / Real.pi) * Real.exp (-(N : ℝ) * (u.1 ^ 2 + u.2 ^ 2)) := by
        rw [hsq, ← Real.exp_add]
        have hpref : (Real.pi * (N : ℝ)⁻¹)⁻¹ = (N : ℝ) / Real.pi := by field_simp
        rw [hpref]; congr 2; field_simp; ring

private lemma integrable_complexGaussMeasure_normSq_pow' {N : ℕ} (hN : 0 < N) (m : ℕ) :
    Integrable (fun η : ℂ ↦ ((Complex.normSq η : ℂ)) ^ m) (complexGaussMeasure N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc_m : Continuous (fun η : ℂ ↦ ((Complex.normSq η : ℂ)) ^ m) := by
    simp_rw [Complex.normSq_apply]; fun_prop
  rw [complexGaussMeasure_def]; dsimp only
  rw [integrable_map_measure hc_m.aestronglyMeasurable (by fun_prop)]
  let v : ℝ≥0 := NNReal.mk (2 * (N : ℝ))⁻¹ (by positivity)
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (inv_ne_zero (mul_ne_zero two_ne_zero hNpos.ne'))
  rw [gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top)]
  let a : ℝ := (N : ℝ) / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  let C₁ : ℝ := ((N : ℝ) / Real.pi) * (m.factorial : ℝ) * a⁻¹ ^ m
  refine (((integrable_exp_neg_mul_sq ha).const_mul C₁).mul_prod
      (integrable_exp_neg_mul_sq ha)).mono'
    (by
      have hm1 : Measurable (fun x : ℝ × ℝ ↦ (gaussianPDF 0 v x.1 * gaussianPDF 0 v x.2).toReal) :=
        (((measurable_gaussianPDF 0 v).comp measurable_fst).mul
          ((measurable_gaussianPDF 0 v).comp measurable_snd)).ennreal_toReal
      have hm2 :
          Measurable (fun x : ℝ × ℝ ↦ ((Complex.normSq ((x.1 : ℂ) + Complex.I * x.2) : ℂ)) ^ m) :=
        (hc_m.comp (by fun_prop)).measurable
      exact (hm1.smul hm2).aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  have hpdf : (gaussianPDF 0 v u.1 * gaussianPDF 0 v u.2).toReal =
      ((N : ℝ) / Real.pi) * Real.exp (-(N : ℝ) * (u.1 ^ 2 + u.2 ^ 2)) := by
    simp only [gaussianPDF_def, ENNReal.toReal_mul, gaussianPDFReal_def, sub_zero, v,
      NNReal.coe_mk]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have hsq : Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹) *
        Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹) = Real.pi * (N : ℝ)⁻¹ := by
      rw [Real.mul_self_sqrt (by positivity)]; field_simp
    calc (Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹))⁻¹ *
          Real.exp (-u.1 ^ 2 / (2 * (2 * (N : ℝ))⁻¹)) *
          ((Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹))⁻¹ *
            Real.exp (-u.2 ^ 2 / (2 * (2 * (N : ℝ))⁻¹)))
        = (Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹) *
            Real.sqrt (2 * Real.pi * (2 * (N : ℝ))⁻¹))⁻¹ *
            (Real.exp (-u.1 ^ 2 / (2 * (2 * (N : ℝ))⁻¹)) *
              Real.exp (-u.2 ^ 2 / (2 * (2 * (N : ℝ))⁻¹))) := by ring
      _ = ((N : ℝ) / Real.pi) * Real.exp (-(N : ℝ) * (u.1 ^ 2 + u.2 ^ 2)) := by
          rw [hsq, ← Real.exp_add]
          have hpref : (Real.pi * (N : ℝ)⁻¹)⁻¹ = (N : ℝ) / Real.pi := by field_simp
          rw [hpref]; congr 2; field_simp; ring
  have hnsq : Complex.normSq ((u.1 : ℂ) + Complex.I * (u.2 : ℂ)) = u.1 ^ 2 + u.2 ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [hpdf, hnsq, norm_smul, Real.norm_of_nonneg (by positivity), norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set t : ℝ := u.1 ^ 2 + u.2 ^ 2
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hdiv := Real.pow_div_factorial_le_exp (a * t) (mul_nonneg ha.le ht) m
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)), mul_comm (Real.exp (a * t))] at hdiv
  have hpow_t : t ^ m = a⁻¹ ^ m * (a * t) ^ m := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
  calc ((N : ℝ) / Real.pi) * Real.exp (-(N : ℝ) * t) * t ^ m
      = ((N : ℝ) / Real.pi) * a⁻¹ ^ m * ((a * t) ^ m * Real.exp (-(2 * a) * t)) := by
        rw [hpow_t]; dsimp only [a]; ring_nf
    _ ≤ ((N : ℝ) / Real.pi) * a⁻¹ ^ m *
          (((m.factorial : ℝ) * Real.exp (a * t)) * Real.exp (-(2 * a) * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _))
          (by positivity)
    _ = C₁ * Real.exp (-a * u.1 ^ 2) * Real.exp (-a * u.2 ^ 2) := by
        dsimp only [C₁, t]
        rw [mul_assoc (m.factorial : ℝ), ← Real.exp_add,
          show a * (u.1 ^ 2 + u.2 ^ 2) + -(2 * a) * (u.1 ^ 2 + u.2 ^ 2) =
            -a * u.1 ^ 2 + -a * u.2 ^ 2 by ring, Real.exp_add]
        ring

/-- `2 × 2` Hermitian plus complex scalar Gaussian integral reduction for the GOE
(`\label{prop:scalar-permanent-duality}`). -/
theorem integral_goe_aux_per_diag_ix {N : ℕ} (hN : 0 < N) (x : ℝ) :
    (∫ q : Matrix (Fin 2) (Fin 2) ℂ,
      (∫ η : ℂ,
        (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] - q) +
          (Complex.normSq η : ℂ)) ^ N ∂(complexGaussMeasure N)) ∂(herm2Measure N)) =
      ∫ y : ℝ × ℝ, ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N
        ∂(gammaPairLaw 4 N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc_perm : Continuous (fun q : Matrix (Fin 2) (Fin 2) ℂ ↦
      Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] - q)) := by
    simp_rw [permanent_fin_two]
    have hent : ∀ i j : Fin 2, Continuous (fun q : Matrix (Fin 2) (Fin 2) ℂ ↦ q i j) :=
      fun i j ↦ (continuous_apply j).comp (continuous_apply i)
    exact ((continuous_const.sub (hent 0 0)).mul (continuous_const.sub (hent 1 1))).add
      ((continuous_const.sub (hent 0 1)).mul (continuous_const.sub (hent 1 0)))
  have hc_outer : Continuous (fun q : Matrix (Fin 2) (Fin 2) ℂ ↦
      ∫ η : ℂ, (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] - q) +
        (Complex.normSq η : ℂ)) ^ N ∂(complexGaussMeasure N)) := by
    have hrew_q (q : Matrix (Fin 2) (Fin 2) ℂ) :
        (∫ η : ℂ, (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] - q) +
          (Complex.normSq η : ℂ)) ^ N ∂(complexGaussMeasure N)) =
        ∑ k ∈ Finset.range (N + 1),
          (N.choose k : ℂ) *
            (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] - q)) ^ k *
            ∫ η : ℂ, ((Complex.normSq η : ℂ)) ^ (N - k) ∂(complexGaussMeasure N) := by
      simp_rw [add_pow]
      rw [integral_finset_sum_aux _ fun k _ ↦ by
        refine ((integrable_complexGaussMeasure_normSq_pow' hN (N - k)).const_mul
          ((N.choose k : ℂ) *
            (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] - q)) ^ k)).congr
          (Eventually.of_forall fun _ ↦ by ring)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : (fun η : ℂ ↦
          (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] - q)) ^ k *
            ((Complex.normSq η : ℂ)) ^ (N - k) * (N.choose k : ℂ)) =
          fun η : ℂ ↦
            ((N.choose k : ℂ) *
              (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] - q)) ^ k) *
              ((Complex.normSq η : ℂ)) ^ (N - k) := funext fun _ ↦ by ring
      rw [hterm, integral_const_mul, mul_assoc]
    rw [funext hrew_q]
    exact continuous_finsetSum _ fun k _ ↦
      (continuous_const.mul (hc_perm.pow k)).mul continuous_const
  rw [herm2Measure_integral_eq hN hc_outer]
  let eAssoc : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ := MeasurableEquiv.prodAssoc
  have heAssoc : Measure.map eAssoc ((volume.prod volume).prod (volume.prod volume)) =
      volume.prod (volume.prod (volume.prod volume)) := Measure.prodAssoc_prod
  rw [← heAssoc, integral_map_equiv eAssoc]
  have heAssoc_apply (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      eAssoc z = (z.1.1, z.1.2, z.2.1, z.2.2) := rfl
  simp_rw [heAssoc_apply]
  have hinner_u (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      (((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) *
        Real.exp (-((N : ℝ) / 2) * (z.1.1 ^ 2 + z.1.2 ^ 2) -
          (N : ℝ) * (z.2.1 ^ 2 + z.2.2 ^ 2))) •
        (∫ η : ℂ, (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] -
          herm2OfCoords (-z.1.1, z.1.2, z.2.1, z.2.2)) + (Complex.normSq η : ℂ)) ^ N
          ∂(complexGaussMeasure N)) =
      ∫ u : ℝ × ℝ,
        (((N : ℝ) ^ 3 / (2 * Real.pi ^ 3)) *
          Real.exp (-((N : ℝ) / 2) * (z.1.1 ^ 2 + z.1.2 ^ 2) -
            (N : ℝ) * (z.2.1 ^ 2 + z.2.2 ^ 2 + u.1 ^ 2 + u.2 ^ 2))) •
          (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] -
            herm2OfCoords (-z.1.1, z.1.2, z.2.1, z.2.2)) +
              (Complex.normSq ((u.1 : ℂ) + Complex.I * u.2) : ℂ)) ^ N := by
    rw [complexGaussMeasure_integral_eq hN (by simp_rw [Complex.normSq_apply]; fun_prop),
      ← Measure.volume_eq_prod ℝ ℝ, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [smul_smul]; congr 1
    rw [show -((N : ℝ) / 2) * (z.1.1 ^ 2 + z.1.2 ^ 2) -
        (N : ℝ) * (z.2.1 ^ 2 + z.2.2 ^ 2 + u.1 ^ 2 + u.2 ^ 2) =
        (-((N : ℝ) / 2) * (z.1.1 ^ 2 + z.1.2 ^ 2) - (N : ℝ) * (z.2.1 ^ 2 + z.2.2 ^ 2)) +
          -(N : ℝ) * (u.1 ^ 2 + u.2 ^ 2) by ring, Real.exp_add]
    ring
  simp_rw [hinner_u, ← Measure.volume_eq_prod]
  let g6 : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → ℂ := fun p ↦
    (((N : ℝ) ^ 3 / (2 * Real.pi ^ 3)) *
      Real.exp (-((N : ℝ) / 2) * (p.1.1.1 ^ 2 + p.1.1.2 ^ 2) -
        (N : ℝ) * (p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))) •
      (Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] -
        herm2OfCoords (-p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2)) +
          (Complex.normSq ((p.2.1 : ℂ) + Complex.I * p.2.2) : ℂ)) ^ N
  have hg6_cont : Continuous g6 := by
    dsimp only [g6]
    simp_rw [per_diag_sub_herm2OfCoords, Complex.normSq_apply]
    fun_prop
  let C₀ : ℝ := ((N : ℝ) ^ 3 / (2 * Real.pi ^ 3)) * ((x ^ 2 + 1) * Real.exp 1) ^ N
  have hg6_int : Integrable g6 (volume : Measure (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))) := by
    rw [Measure.volume_eq_prod (((ℝ × ℝ) × (ℝ × ℝ))) (ℝ × ℝ),
      Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]
    refine (((((integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 4)).const_mul
        C₀).mul_prod (integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 4))).mul_prod
        ((integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)).mul_prod
          (integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)))).mul_prod
        ((integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)).mul_prod
          (integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)))).mono'
      hg6_cont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [g6]
    have hper := per_diag_ix_sub_reflected_goe x (p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2)
      ((p.2.1 : ℂ) + Complex.I * p.2.2)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add] at hper
    rw [hper, norm_smul, Real.norm_of_nonneg (by positivity), norm_pow]
    set s := (p.1.1.1 + p.1.1.2) / 2
    set v := (p.1.1.1 - p.1.1.2) / 2
    set r := Real.sqrt (v ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)
    have hr2 : r ^ 2 = v ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hsr : s ^ 2 + r ^ 2 =
        (p.1.1.1 ^ 2 + p.1.1.2 ^ 2) / 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
      rw [hr2]; dsimp only [s, v]; ring
    have hexp_eq : -((N : ℝ) / 2) * (p.1.1.1 ^ 2 + p.1.1.2 ^ 2) -
        (N : ℝ) * (p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) =
        -(N : ℝ) * (s ^ 2 + r ^ 2) := by rw [hsr]; ring
    have h0 := norm_sub_I_mul_prod_le x (s + r) (s - r)
    push_cast at h0
    rw [show ((s + r) ^ 2 + (s - r) ^ 2) / 2 = s ^ 2 + r ^ 2 by ring] at h0
    have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 N
    have h2 := pow_add_mul_exp_neg_le (N := N) (x ^ 2) (s ^ 2 + r ^ 2) 1
      (sq_nonneg _) (by positivity) zero_lt_one
    simp only [inv_one, one_mul, mul_one] at h2
    rw [hexp_eq]
    calc (N : ℝ) ^ 3 / (2 * Real.pi ^ 3) * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2)) *
          ‖((x : ℂ) - Complex.I * ((s : ℂ) + (r : ℂ))) *
            ((x : ℂ) - Complex.I * ((s : ℂ) - (r : ℂ)))‖ ^ N
        ≤ (N : ℝ) ^ 3 / (2 * Real.pi ^ 3) *
            (((x ^ 2 + 1) * Real.exp 1) ^ N * Real.exp (-((N : ℝ) / 2) * (s ^ 2 + r ^ 2))) := by
          have h1' := (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans h2
          calc _ = (N : ℝ) ^ 3 / (2 * Real.pi ^ 3) *
                  (‖((x : ℂ) - Complex.I * ((s : ℂ) + (r : ℂ))) *
                    ((x : ℂ) - Complex.I * ((s : ℂ) - (r : ℂ)))‖ ^ N *
                    Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = C₀ * Real.exp (-((N : ℝ) / 4) * p.1.1.1 ^ 2) *
            Real.exp (-((N : ℝ) / 4) * p.1.1.2 ^ 2) *
            (Real.exp (-((N : ℝ) / 2) * p.1.2.1 ^ 2) *
              Real.exp (-((N : ℝ) / 2) * p.1.2.2 ^ 2)) *
            (Real.exp (-((N : ℝ) / 2) * p.2.1 ^ 2) *
              Real.exp (-((N : ℝ) / 2) * p.2.2 ^ 2)) := by
          rw [hsr, show -((N : ℝ) / 2) * ((p.1.1.1 ^ 2 + p.1.1.2 ^ 2) / 2 +
              p.1.2.1 ^ 2 + p.1.2.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) =
              -((N : ℝ) / 4) * p.1.1.1 ^ 2 + -((N : ℝ) / 4) * p.1.1.2 ^ 2 +
                (-((N : ℝ) / 2) * p.1.2.1 ^ 2 + -((N : ℝ) / 2) * p.1.2.2 ^ 2) +
                (-((N : ℝ) / 2) * p.2.1 ^ 2 + -((N : ℝ) / 2) * p.2.2 ^ 2) by ring]
          repeat rw [Real.exp_add]
          dsimp only [C₀]; ring
  change ∫ z : (ℝ × ℝ) × (ℝ × ℝ), ∫ u : ℝ × ℝ, g6 (z, u) = _
  have hg6_prod : Integrable g6 (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  rw [← integral_prod g6 hg6_prod]
  let e5 : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) :=
    MeasurableEquiv.prodAssoc
  have he5 : Measure.map e5 (((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))).prod
      (volume : Measure (ℝ × ℝ))) =
      (volume : Measure (ℝ × ℝ)).prod
        ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) :=
    Measure.prodAssoc_prod
  have he5_vol : Measure.map e5 (volume : Measure (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))) =
      (volume : Measure ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)))) := by
    simpa only [← Measure.volume_eq_prod] using he5
  let g6' : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → ℂ := fun w ↦ g6 ((w.1, w.2.1), w.2.2)
  have hg6'_cont : Continuous g6' := hg6_cont.comp (by fun_prop)
  have hg6'_comp : g6' ∘ e5 = g6 := funext fun _ ↦ rfl
  have hg6'_int : Integrable g6' ((volume : Measure (ℝ × ℝ)).prod
      (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ)))) := by
    rw [← Measure.volume_eq_prod, ← he5_vol,
      integrable_map_measure hg6'_cont.aestronglyMeasurable e5.measurable.aemeasurable, hg6'_comp]
    exact hg6_int
  have hswap5 :
      (∫ p, g6 p ∂((volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).prod (volume : Measure (ℝ × ℝ)))) =
      ∫ w : (ℝ × ℝ) × (ℝ × ℝ), ∫ q : ℝ × ℝ, g6 ((q, w.1), w.2) := by
    rw [← Measure.volume_eq_prod]
    simp_rw [show ∀ p, g6 p = g6' (e5 p) from fun _ ↦ rfl]
    rw [← integral_map_equiv e5 g6', he5_vol,
      Measure.volume_eq_prod (ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ)),
      integral_prod g6' hg6'_int, integral_integral_swap hg6'_int]
    rfl
  rw [hswap5]
  have hsub_sv (w : (ℝ × ℝ) × (ℝ × ℝ)) :
      (∫ q : ℝ × ℝ, g6 ((q, w.1), w.2)) =
      ∫ p : ℝ × ℝ,
        (((N : ℝ) ^ 3 / Real.pi ^ 3) *
          Real.exp (-(N : ℝ) * (p.1 ^ 2 + p.2 ^ 2 + w.1.1 ^ 2 + w.1.2 ^ 2 +
            w.2.1 ^ 2 + w.2.2 ^ 2))) •
          (((x : ℂ) - Complex.I * (p.1 +
            Real.sqrt (p.2 ^ 2 + w.1.1 ^ 2 + w.1.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))) ^ N *
            ((x : ℂ) - Complex.I * (p.1 -
              Real.sqrt (p.2 ^ 2 + w.1.1 ^ 2 + w.1.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))) ^ N) := by
    rw [integral_prod_sum_diff, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [g6]
    have hper := per_diag_ix_sub_reflected_goe x (p.1 + p.2, p.1 - p.2, w.1.1, w.1.2)
      ((w.2.1 : ℂ) + Complex.I * w.2.2)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add] at hper
    rw [show (p.1 + p.2 + (p.1 - p.2)) / 2 = p.1 by ring,
      show (p.1 + p.2 - (p.1 - p.2)) / 2 = p.2 by ring] at hper
    rw [hper, mul_pow, smul_smul]; congr 1
    rw [show -((N : ℝ) / 2) * ((p.1 + p.2) ^ 2 + (p.1 - p.2) ^ 2) -
        (N : ℝ) * (w.1.1 ^ 2 + w.1.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) =
        -(N : ℝ) * (p.1 ^ 2 + p.2 ^ 2 + w.1.1 ^ 2 + w.1.2 ^ 2 +
          w.2.1 ^ 2 + w.2.2 ^ 2) by ring]
    ring
  simp_rw [hsub_sv]
  let g5 : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) → ℂ := fun u ↦
    (((N : ℝ) ^ 3 / Real.pi ^ 3) *
      Real.exp (-(N : ℝ) * (u.1 ^ 2 + (u.2.1.1 ^ 2 + u.2.1.2.1 ^ 2 + u.2.1.2.2 ^ 2 +
        u.2.2.1 ^ 2 + u.2.2.2 ^ 2)))) •
      (((x : ℂ) - Complex.I * (u.1 + Real.sqrt (u.2.1.1 ^ 2 + u.2.1.2.1 ^ 2 + u.2.1.2.2 ^ 2 +
        u.2.2.1 ^ 2 + u.2.2.2 ^ 2))) ^ N *
        ((x : ℂ) - Complex.I * (u.1 - Real.sqrt (u.2.1.1 ^ 2 + u.2.1.2.1 ^ 2 + u.2.1.2.2 ^ 2 +
          u.2.2.1 ^ 2 + u.2.2.2 ^ 2))) ^ N)
  let eRearr : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ≃ᵐ ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
    (MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodAssoc.symm)
  have heRearr_apply (z : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
      eRearr z = (z.2.1, ((z.2.2, z.1.1), z.1.2)) := rfl
  have heRearr : Measure.map eRearr
      ((((volume : Measure ℝ).prod volume).prod (volume.prod volume)).prod
        (volume.prod volume)) =
      (volume : Measure ℝ).prod
        (((volume : Measure ℝ).prod (volume.prod volume)).prod (volume.prod volume)) := by
    dsimp only [eRearr]
    rw [MeasurableEquiv.coe_trans, MeasurableEquiv.coe_trans,
      ← Measure.map_map
        ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc.symm).measurable
        (MeasurableEquiv.prodAssoc.measurable.comp MeasurableEquiv.prodComm.measurable),
      ← Measure.map_map MeasurableEquiv.prodAssoc.measurable MeasurableEquiv.prodComm.measurable,
      show (⇑MeasurableEquiv.prodComm : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → _) = Prod.swap from rfl,
      (Measure.measurePreserving_swap).map_eq, Measure.prodAssoc_prod]
    let V : Measure ℝ := volume
    let V2 : Measure (ℝ × ℝ) := V.prod V
    have hsymm : Measure.map MeasurableEquiv.prodAssoc.symm (V.prod (V2.prod V2)) =
        (V.prod V2).prod V2 := by
      rw [← Measure.prodAssoc_prod (μ := V) (ν := V2) (τ := V2),
        Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable]
      simp
    have hp := Measure.map_prod_map V (V.prod (V2.prod V2))
      measurable_id MeasurableEquiv.prodAssoc.symm.measurable
    have hfun : ⇑((MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ × ℝ) (γ := ℝ × ℝ)).symm) =
        Prod.map id ⇑(MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ × ℝ) (γ := ℝ × ℝ)).symm :=
      funext fun _ ↦ rfl
    rw [hfun]
    simpa [V, V2, hsymm] using hp.symm
  have hg5_cont : Continuous g5 := by dsimp only [g5]; fun_prop
  have hg5_comp_int : Integrable (g5 ∘ eRearr)
      ((((volume : Measure ℝ).prod volume).prod (volume.prod volume)).prod
        (volume.prod volume)) := by
    refine (((((integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)).const_mul
        (((N : ℝ) ^ 3 / Real.pi ^ 3) * ((x ^ 2 + 1) * Real.exp 1) ^ N)).mul_prod
        (integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2))).mul_prod
        ((integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)).mul_prod
          (integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)))).mul_prod
        ((integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)).mul_prod
          (integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2)))).mono'
      (hg5_cont.measurable.comp eRearr.measurable).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [heRearr_apply]
    dsimp only [g5]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_pow, norm_pow]
    set s := z.2.1
    set r := Real.sqrt (z.2.2 ^ 2 + z.1.1.1 ^ 2 + z.1.1.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2)
    have hr2 : r ^ 2 = z.2.2 ^ 2 + z.1.1.1 ^ 2 + z.1.1.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h0 := norm_sub_I_mul_prod_le x (s + r) (s - r)
    push_cast at h0
    rw [show ((s + r) ^ 2 + (s - r) ^ 2) / 2 = s ^ 2 + r ^ 2 by ring] at h0
    have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 N
    have h2 := pow_add_mul_exp_neg_le (N := N) (x ^ 2) (s ^ 2 + r ^ 2) 1
      (sq_nonneg _) (by positivity) zero_lt_one
    simp only [inv_one, one_mul, mul_one] at h2
    rw [← hr2]
    calc (N : ℝ) ^ 3 / Real.pi ^ 3 * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2)) *
          ‖((x : ℂ) - Complex.I * ((s : ℂ) + (r : ℂ))) *
            ((x : ℂ) - Complex.I * ((s : ℂ) - (r : ℂ)))‖ ^ N
        ≤ (N : ℝ) ^ 3 / Real.pi ^ 3 *
            (((x ^ 2 + 1) * Real.exp 1) ^ N * Real.exp (-((N : ℝ) / 2) * (s ^ 2 + r ^ 2))) := by
          have h1' := (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans h2
          calc _ = (N : ℝ) ^ 3 / Real.pi ^ 3 *
                  (‖((x : ℂ) - Complex.I * ((s : ℂ) + (r : ℂ))) *
                    ((x : ℂ) - Complex.I * ((s : ℂ) - (r : ℂ)))‖ ^ N *
                    Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = ((N : ℝ) ^ 3 / Real.pi ^ 3 * ((x ^ 2 + 1) * Real.exp 1) ^ N *
            Real.exp (-((N : ℝ) / 2) * z.1.1.1 ^ 2) *
            Real.exp (-((N : ℝ) / 2) * z.1.1.2 ^ 2)) *
            (Real.exp (-((N : ℝ) / 2) * z.1.2.1 ^ 2) *
              Real.exp (-((N : ℝ) / 2) * z.1.2.2 ^ 2)) *
            (Real.exp (-((N : ℝ) / 2) * z.2.1 ^ 2) *
              Real.exp (-((N : ℝ) / 2) * z.2.2 ^ 2)) := by
          rw [hr2]; dsimp only [s]
          rw [show -((N : ℝ) / 2) * (z.2.1 ^ 2 + (z.2.2 ^ 2 + z.1.1.1 ^ 2 +
              z.1.1.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2)) =
              (-((N : ℝ) / 2) * z.1.1.1 ^ 2 + -((N : ℝ) / 2) * z.1.1.2 ^ 2) +
                (-((N : ℝ) / 2) * z.1.2.1 ^ 2 + -((N : ℝ) / 2) * z.1.2.2 ^ 2) +
                (-((N : ℝ) / 2) * z.2.1 ^ 2 + -((N : ℝ) / 2) * z.2.2 ^ 2) by ring]
          repeat rw [Real.exp_add]
          ring
  have hg5_int : Integrable g5
      ((volume : Measure ℝ).prod
        (((volume : Measure ℝ).prod (volume.prod volume)).prod (volume.prod volume))) := by
    rw [← heRearr]
    exact (eRearr.measurableEmbedding.integrable_map_iff).mpr hg5_comp_int
  have hswap5 :
      (∫ w : (ℝ × ℝ) × (ℝ × ℝ), ∫ p : ℝ × ℝ, g5 (eRearr (w, p))) =
      ∫ s : ℝ, ∫ u : (ℝ × ℝ × ℝ) × (ℝ × ℝ), g5 (s, u) := by
    have hvol5 : (((volume : Measure ℝ).prod (volume.prod volume)).prod (volume.prod volume) :
        Measure ((ℝ × ℝ × ℝ) × (ℝ × ℝ))) = volume := by
      simp only [← Measure.volume_eq_prod]
    have hvol4 : (((volume : Measure ℝ).prod volume).prod (volume.prod volume) :
        Measure ((ℝ × ℝ) × (ℝ × ℝ))) = volume := by
      simp only [← Measure.volume_eq_prod]
    have hvol2 : ((volume : Measure ℝ).prod volume : Measure (ℝ × ℝ)) = volume := by
      simp only [← Measure.volume_eq_prod]
    rw [← hvol4, ← hvol2, ← integral_prod (fun x ↦ g5 (eRearr x)) hg5_comp_int,
      ← integral_map_equiv eRearr, heRearr, integral_prod g5 hg5_int, hvol5]
  have hmatch_g5 (w : (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ) :
      (((N : ℝ) ^ 3 / Real.pi ^ 3) *
        Real.exp (-(N : ℝ) * (p.1 ^ 2 + p.2 ^ 2 + w.1.1 ^ 2 + w.1.2 ^ 2 +
          w.2.1 ^ 2 + w.2.2 ^ 2))) •
        (((x : ℂ) - Complex.I * (p.1 +
          Real.sqrt (p.2 ^ 2 + w.1.1 ^ 2 + w.1.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))) ^ N *
          ((x : ℂ) - Complex.I * (p.1 -
            Real.sqrt (p.2 ^ 2 + w.1.1 ^ 2 + w.1.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))) ^ N) =
      g5 (eRearr (w, p)) := by
    rw [heRearr_apply]
    dsimp only [g5]
    simp only [add_assoc]
  simp_rw [hmatch_g5]
  rw [hswap5]
  have hinner_5 (s : ℝ) :
      (∫ u : (ℝ × ℝ × ℝ) × (ℝ × ℝ), g5 (s, u)) =
        (8 * (N : ℝ) ^ 3 / (3 * Real.pi)) • ∫ r in Ioi (0 : ℝ),
          (r ^ 4 * Real.exp (-(N : ℝ) * (s ^ 2 + r ^ 2))) •
            (((x : ℂ) - Complex.I * (s + r)) ^ N * ((x : ℂ) - Complex.I * (s - r)) ^ N) := by
    let f : ℝ → ℂ := fun t ↦
      (((N : ℝ) ^ 3 / Real.pi ^ 3) * Real.exp (-(N : ℝ) * (s ^ 2 + t))) •
        (((x : ℂ) - Complex.I * (s + Real.sqrt t)) ^ N *
          ((x : ℂ) - Complex.I * (s - Real.sqrt t)) ^ N)
    have hf_cont : Continuous f := by dsimp only [f]; fun_prop
    obtain ⟨C, hCb⟩ := exists_exp_bound_gauss_poly hN x s
    have hf_bd : ∃ C' a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C' * Real.exp (-a * t) := by
      refine ⟨((N : ℝ) ^ 3 / Real.pi ^ 3) * Real.exp (-(N : ℝ) * s ^ 2) * C,
        (N : ℝ) / 2, by positivity, fun t ht ↦ ?_⟩
      dsimp only [f]
      have hfac : (((x : ℂ) - Complex.I * (s + Real.sqrt t)) ^ N *
          ((x : ℂ) - Complex.I * (s - Real.sqrt t)) ^ N) =
          (((x : ℂ) - Complex.I * s) ^ 2 + (t : ℂ)) ^ N := by
        rw [← mul_pow]; congr 1
        have hsq : ((Real.sqrt t : ℂ)) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht
        calc ((x : ℂ) - Complex.I * (s + Real.sqrt t)) *
              ((x : ℂ) - Complex.I * (s - Real.sqrt t))
            = ((x : ℂ) - Complex.I * s) ^ 2 - Complex.I ^ 2 * (Real.sqrt t : ℂ) ^ 2 := by ring
          _ = ((x : ℂ) - Complex.I * s) ^ 2 + (t : ℂ) := by rw [Complex.I_sq, hsq]; ring
      rw [hfac, show -(N : ℝ) * (s ^ 2 + t) = -(N : ℝ) * s ^ 2 + -(N : ℝ) * t by ring,
        Real.exp_add]
      have hsm : ((N : ℝ) ^ 3 / Real.pi ^ 3 *
          (Real.exp (-(N : ℝ) * s ^ 2) * Real.exp (-(N : ℝ) * t))) •
          (((x : ℂ) - Complex.I * s) ^ 2 + (t : ℂ)) ^ N =
          ((N : ℝ) ^ 3 / Real.pi ^ 3 * Real.exp (-(N : ℝ) * s ^ 2)) •
            (Real.exp (-(N : ℝ) * t) • (((x : ℂ) - Complex.I * s) ^ 2 + (t : ℂ)) ^ N) := by
        rw [smul_smul]; congr 1; ring
      rw [hsm, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_assoc ((N : ℝ) ^ 3 / Real.pi ^ 3 * Real.exp (-(N : ℝ) * s ^ 2)) C]
      exact mul_le_mul_of_nonneg_left (hCb t ht) (by positivity)
    have h5 := integral_spherical_five hf_cont hf_bd
    have hg5_eq : (fun u : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ g5 (s, u)) =
        fun u ↦ f (u.1.1 ^ 2 + u.1.2.1 ^ 2 + u.1.2.2 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) := by
      ext u; dsimp only [g5, f]
    rw [hg5_eq, h5, ← integral_smul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    dsimp only [f]
    rw [Real.sqrt_sq hr.le]
    simp only [smul_smul]
    congr 1; field_simp [Real.pi_ne_zero]
  simp_rw [hinner_5, integral_smul, integral_sr_Ioi_eq_gammaPairLaw 4 hN x, smul_smul]
  have hZ4 := ZAlpha_four hN
  have hconst :
      (8 * (N : ℝ) ^ 3 / (3 * Real.pi)) *
        ((2 : ℝ) ^ (-((4 : ℕ) : ℤ) - 2) * ZAlpha ((4 : ℕ) : ℝ) N) = 1 := by
    push_cast; rw [hZ4]; norm_num; field_simp [Real.pi_ne_zero, hNpos.ne']; ring
  rw [hconst, one_smul]; norm_num

/-- **Proposition 2.6, GUE case** (`\label{prop:scalar-permanent-duality}`,
`\label{eq:GUE-per-scalar}`):
`𝔼_{H ~ GUE_N}[P_H(i x) P_H(-i x)] = ∫_{ℝ^2} (x - i y₁)^N (x - i y₂)^N dΓ_{2, N}(y₁, y₂)`. -/
theorem integral_permCharPoly_ix_neg_ix_gue {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    ∫ H, (permCharPoly H).eval (Complex.I * x) * (permCharPoly H).eval (-Complex.I * x)
        ∂(gaussianEnsembleLaw 2 N) =
      ∫ y : ℝ × ℝ, ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N
        ∂(gammaPairLaw 2 N) := by
  rw [integral_permCharPoly_mul_gue hN, integral_herm2Measure_per_diag_ix (by omega)]

/-- **Proposition 2.6, GOE case** (`\label{prop:scalar-permanent-duality}`,
`\label{eq:GOE-per-scalar}`):
`𝔼_{H ~ GOE_N}[P_H(i x) P_H(-i x)] = ∫_{ℝ^2} (x - i y₁)^N (x - i y₂)^N dΓ_{4, N}(y₁, y₂)`. -/
theorem integral_permCharPoly_ix_neg_ix_goe {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    ∫ H, (permCharPoly H).eval (Complex.I * x) * (permCharPoly H).eval (-Complex.I * x)
        ∂(gaussianEnsembleLaw 1 N) =
      ∫ y : ℝ × ℝ, ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N
        ∂(gammaPairLaw 4 N) := by
  rw [integral_permCharPoly_mul_goe hN, integral_goe_aux_per_diag_ix (by omega)]

/-- `HasLaw` form of Proposition 2.6 for GUE (`\label{eq:GUE-per-scalar}`). -/
theorem hasLaw_integral_permCharPoly_ix_neg_ix_gue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : HasLaw H (gaussianEnsembleLaw 2 N) P) (x : ℝ) :
    ∫ ω, (permCharPoly (H ω)).eval (Complex.I * x) * (permCharPoly (H ω)).eval (-Complex.I * x)
        ∂P =
      ∫ y : ℝ × ℝ, ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N
        ∂(gammaPairLaw 2 N) := by
  rw [(hasLaw_integral_permCharPoly_mul_gue hN hH (Complex.I * x) (-Complex.I * x)).2,
    integral_herm2Measure_per_diag_ix (by omega)]

/-- `HasLaw` form of Proposition 2.6 for GOE (`\label{eq:GOE-per-scalar}`). -/
theorem hasLaw_integral_permCharPoly_ix_neg_ix_goe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : HasLaw H (gaussianEnsembleLaw 1 N) P) (x : ℝ) :
    ∫ ω, (permCharPoly (H ω)).eval (Complex.I * x) * (permCharPoly (H ω)).eval (-Complex.I * x)
        ∂P =
      ∫ y : ℝ × ℝ, ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N
        ∂(gammaPairLaw 4 N) := by
  rw [(hasLaw_integral_permCharPoly_mul_goe hN hH (Complex.I * x) (-Complex.I * x)).2,
    integral_goe_aux_per_diag_ix (by omega)]

/-- Unified Proposition 2.6 (`β ∈ {1, 2}`, `α = 4 / β`). -/
theorem integral_permCharPoly_ix_neg_ix_gaussianEnsembleLaw {β N : ℕ}
    (hβ : β ∈ ({1, 2} : Set ℕ)) (hN : 1 ≤ N) (x : ℝ) :
    ∫ H, (permCharPoly H).eval (Complex.I * x) * (permCharPoly H).eval (-Complex.I * x)
        ∂(gaussianEnsembleLaw β N) =
      ∫ y : ℝ × ℝ, ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N
        ∂(gammaPairLaw (4 / (β : ℝ)) N) := by
  rcases hβ with rfl | rfl
  · simp only [Nat.cast_one, div_one]
    exact integral_permCharPoly_ix_neg_ix_goe hN x
  · rw [show (4 : ℝ) / ((2 : ℕ) : ℝ) = 2 by norm_num]
    exact integral_permCharPoly_ix_neg_ix_gue hN x

end Papers.arxiv_2608_26038
