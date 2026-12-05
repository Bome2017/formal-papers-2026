module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, Anuj Yadav, Ayfer Ozgur,
   Nicholas Bambos, "Heavy-Tailed and Long-Range Dependent Noise in Stochastic Approximation: A
   Finite-Time Analysis", arXiv:2603.19648 (v1), https://arxiv.org/abs/2603.19648. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19648.Assumptions

import PaperLib.Probability.Martingale.HilbertVonBahr
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Heavy-Tailed Stochastic Approximation (Lemma 3 and Theorem 2)

Finite-time `L^p`-moment convergence (`1 < p < 2`) for stochastic approximation under heavy-tailed
independent noise (infinite second moment, bounded `p`-th moment), Jensen's `L^1` corollary, an
explicit i.i.d. dyadic witness on `Measure.infinitePi`, and Case 1 errata counterexamples.

## Main declarations

* `Papers.arxiv_2603_19648.avgNoise_rpow_le_heavy_tilde`,
  `Papers.arxiv_2603_19648.avgNoise_rpow_le_heavy`,
  `Papers.arxiv_2603_19648.auxIter_rpow_le_heavy`: `L^p` bounds.
* `Papers.arxiv_2603_19648.sa_heavy_rpow_bound`, `Papers.arxiv_2603_19648.sa_heavy_converges`,
  `Papers.arxiv_2603_19648.sa_heavy_mean_norm_bound`: Theorem 2.
* `Papers.arxiv_2603_19648.dyadicHeavyTailedMeasure`,
  `Papers.arxiv_2603_19648.dyadicHeavyTailedNoise`,
  `Papers.arxiv_2603_19648.isHeavyTailedNoise_dyadic`: dyadic witness (`p = 3 / 2`).
* `Papers.arxiv_2603_19648.lemma_heavy_unconditioned_false`,
  `Papers.arxiv_2603_19648.thm_heavy_uniform_quantifier_false`: Case 1 counterexamples.

## Source correspondence

* `\label{lemma:heavy}` (`main.tex:276-286, 511-591`, `arXiv:2603.19648v1`):
  `avgNoise_rpow_le_heavy_tilde`, `avgNoise_rpow_le_heavy`, `auxIter_rpow_le_heavy`.
* `\label{thm:heavy}` (`main.tex:180-184, 745-765`, `arXiv:2603.19648v1`):
  `sa_heavy_rpow_bound`, `sa_heavy_converges`, `sa_heavy_mean_norm_bound`.

## Formalization Notes

* `\label{lemma:heavy}` (`main.tex:276-286`, `arXiv:2603.19648v1`) omits `β ≥ C₄` and `K₀ ≥ C₅`
  used in `main.tex:521, 582-585`; without them (a)-(b) fail (`lemma_heavy_unconditioned_false`).
* `\label{thm:heavy}` (`main.tex:180-183`, `arXiv:2603.19648v1`) writes `(k + K₁)^{p-1}` (typo for
  `K₀`, cf. `main.tex:754`) and puts `∃ C₄, C₅, C₆` before `∀ β > C₄, K₀ ≥ C₅`
  (`thm_heavy_uniform_quantifier_false`), whereas `C₅` depends on `β` and `C₆` on `β, K₀`.
-/

public section

namespace Papers.arxiv_2603_19648

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Auxiliary Recurrence Unrolling and Heavy-Tailed Bounds (Lemma 3) -/

section HeavyTailedAnalysis

private lemma linear_recurrence_unroll {s c d : ℕ → ℝ}
    (hc : ∀ n : ℕ, 0 ≤ 1 - c n)
    (hstep : ∀ n : ℕ, s (n + 1) ≤ (1 - c n) * s n + d n) (k : ℕ) :
    s k ≤ s 0 * ∏ i ∈ Finset.range k, (1 - c i) +
      ∑ i ∈ Finset.range k, d i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - c j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ((hstep k).trans (add_le_add (mul_le_mul_of_nonneg_left ih (hc k)) le_rfl)).trans_eq ?_
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty,
      mul_one, mul_add, Finset.mul_sum]
    have hsum : ∑ i ∈ Finset.range k, (1 - c k) * (d i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - c j)) =
        ∑ i ∈ Finset.range k, d i * ∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 - c j) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]; ring
    rw [hsum]; ring

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ j ∈ s, 0 ≤ f j) (p : ℝ) : (∏ j ∈ s, f j) ^ p = ∏ j ∈ s, f j ^ p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hf a (Finset.mem_cons_self a s))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)]

/-- Lemma 3(a), `tildeStepSize` form: under `IsStronglyMonotoneLipschitz F μ L`,
`IsHeavyTailedNoise η P p σ`, `constC4 p μ L ≤ β`, and `constC5 β μ L ≤ K₀`,
`𝔼[‖U_k‖^p] ≤ 4 ζ^p σ^p β̃_k^(p-1)`. -/
theorem avgNoise_rpow_le_heavy_tilde {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {p σ : ℝ} (hη : IsHeavyTailedNoise η P p σ)
    {β K₀ : ℝ} (hβ : constC4 p μ L ≤ β) (hK₀ : constC5 β μ L ≤ K₀) (k : ℕ) :
    ∫ ω, ‖avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L (fun j ↦ η j ω)) k‖ ^ p ∂P ≤
      4 * contractionStep μ L ^ p * σ ^ p * (tildeStepSize β μ L K₀ k) ^ (p - 1) := by
  rcases isHeavyTailedNoise_iff.mp hη with ⟨hp₁, hp₂, hσ, hindep, hmeas, hmean, -, hmom⟩
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hμ := hF.mu_pos; have hL := hF.L_pos; have hμL := hF.mu_le_L
  have hζ := contractionStep_pos hμ hL
  have hlam' : 0 < 1 - contractionFactor μ L := sub_pos.mpr (contractionFactor_lt_one hμ hμL)
  have hlam'_le : 1 - contractionFactor μ L ≤ 1 := by linarith [contractionFactor_nonneg μ L]
  obtain ⟨hβ_pos, htb_ge⟩ := tildeBeta_bounds_of_constC4 hp₁ hμ hμL hβ
  obtain ⟨_, hstep_le⟩ := tildeStepSize_le_one_of_constC5 hp₁ hμ hμL hβ hK₀
  have hK₀_pos : 0 < K₀ := by linarith
  have htb_pos : 0 < tildeBeta β μ L := by rw [tildeBeta_def]; positivity
  let a : ℕ → ℝ := tildeStepSize β μ L K₀
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦ tildeStepSize_pos hβ_pos hμ hL hK₀_pos j
  have h1a_nn : ∀ j : ℕ, 0 ≤ 1 - a j := fun j ↦ sub_nonneg.mpr (hstep_le j)
  let c : ℕ → ℝ := fun i ↦ a i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - a j)
  have hc_nn : ∀ i : ℕ, 0 ≤ c i := fun i ↦
    mul_nonneg (ha_pos i).le (Finset.prod_nonneg fun j _ ↦ h1a_nn j)
  let ζ : ℝ := contractionStep μ L
  let g : ℕ → H → H := fun i x ↦ (c i * (-ζ)) • x
  let X : ℕ → Ω → H := fun i ω ↦ g i (η i ω)
  have hX_indep : iIndepFun X P :=
    hindep.comp g fun _ ↦ (continuous_const.smul continuous_id).measurable
  have hX_meas : ∀ i ∈ Finset.range k, AEStronglyMeasurable (X i) P := fun i _ ↦
    (hmeas i).const_smul (c i * (-ζ))
  have hX_int : ∀ i ∈ Finset.range k, Integrable (fun ω ↦ ‖X i ω‖ ^ p) P := fun i _ ↦ by
    have heq : ∀ ω, ‖X i ω‖ ^ p = |c i * (-ζ)| ^ p * ‖η i ω‖ ^ p := fun ω ↦ by
      dsimp only [X, g]; rw [norm_smul, Real.norm_eq_abs]
      exact Real.mul_rpow (abs_nonneg _) (norm_nonneg _)
    simp_rw [heq]; exact (hmom i).1.const_mul _
  have hX_mean : ∀ i ∈ Finset.range k, ∫ ω, X i ω ∂P = 0 := fun i _ ↦ by
    change ∫ ω, (c i * (-ζ)) • η i ω ∂P = 0; rw [integral_smul, hmean i, smul_zero]
  have hvbe := hX_indep.integral_norm_sum_rpow_le hp₁.le hp₂.le hX_meas hX_int hX_mean
  have hU_eq : ∀ ω, avgNoise a (tildeNoise μ L (fun j ↦ η j ω)) k =
      ∑ i ∈ Finset.range k, X i ω := fun ω ↦ by
    rw [avgNoise_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [X, g, tildeNoise_apply, smul_smul, c, ζ]
  simp_rw [← hU_eq] at hvbe
  have h2p : (2 : ℝ) ^ (2 - p) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, ∫ ω, ‖X i ω‖ ^ p ∂P :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hterm_le : ∀ i ∈ Finset.range k, ∫ ω, ‖X i ω‖ ^ p ∂P ≤
      ζ ^ p * σ ^ p * ((a i) ^ p * ∏ j ∈ Finset.Ico (i + 1) k, (1 - a j)) := fun i _ ↦ by
    have heq : ∀ ω, ‖X i ω‖ ^ p = (c i * ζ) ^ p * ‖η i ω‖ ^ p := fun ω ↦ by
      dsimp only [X, g]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hc_nn i),
        abs_of_nonneg hζ.le, Real.mul_rpow (mul_nonneg (hc_nn i) hζ.le) (norm_nonneg _)]
    simp_rw [heq, integral_const_mul]
    have hmom_i := mul_le_mul_of_nonneg_left (hmom i).2
      (Real.rpow_nonneg (mul_nonneg (hc_nn i) hζ.le) p)
    have hpow_split : (c i * ζ) ^ p =
        ζ ^ p * ((a i) ^ p * ∏ j ∈ Finset.Ico (i + 1) k, (1 - a j) ^ p) := by
      dsimp only [c]
      rw [Real.mul_rpow (hc_nn i) hζ.le, Real.mul_rpow (ha_pos i).le
        (Finset.prod_nonneg fun j _ ↦ h1a_nn j), finset_prod_rpow _ (fun j _ ↦ h1a_nn j)]; ring
    have hprod_le : ∏ j ∈ Finset.Ico (i + 1) k, (1 - a j) ^ p ≤
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - a j) := Finset.prod_le_prod₀
      (fun j _ ↦ Real.rpow_nonneg (h1a_nn j) p)
      (fun j _ ↦ (Real.rpow_le_rpow_of_exponent_ge' (h1a_nn j)
        (by linarith [(ha_pos j).le]) zero_le_one hp₁.le).trans_eq (Real.rpow_one _))
    have h1 : (c i * ζ) ^ p * σ ^ p =
        ζ ^ p * σ ^ p * ((a i) ^ p * ∏ j ∈ Finset.Ico (i + 1) k, (1 - a j) ^ p) := by
      rw [hpow_split]; ring
    exact hmom_i.trans (h1.symm ▸ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg (ha_pos i).le p)) (by positivity))
  have hcond : 2 * (p - 1) / 1 ≤ tildeBeta β μ L := by
    have hdiv := le_div_self (by linarith : 0 ≤ 2 + 4 * (p - 1)) hlam' hlam'_le
    linarith
  have haux := aux_sum_prod_le' htb_pos hK₀_pos (Real.rpow_pos_of_pos htb_pos p) hp₁ zero_lt_one
    hcond (fun i ↦ by rw [one_mul, ← tildeStepSize_apply]; exact hstep_le i) k
  have hlhs_eq :
      ∑ i ∈ Finset.range k, ((a i) ^ p * ∏ j ∈ Finset.Ico (i + 1) k, (1 - a j)) =
        ∑ i ∈ Finset.range k, ((tildeBeta β μ L ^ p / ((i : ℝ) + K₀) ^ p) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - (tildeBeta β μ L / ((j : ℝ) + K₀)) * 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi_nn : 0 ≤ (i : ℝ) + K₀ := by positivity
      simp only [a, tildeStepSize_apply, Real.div_rpow htb_pos.le hi_nn, mul_one]
  have hrhs_eq :
      (2 * tildeBeta β μ L ^ p / (1 * tildeBeta β μ L)) / ((k : ℝ) + K₀) ^ (p - 1) =
        2 * (a k) ^ (p - 1) := by
    have hk_nn : 0 ≤ (k : ℝ) + K₀ := by positivity
    have hpow_p : tildeBeta β μ L ^ p = tildeBeta β μ L ^ (p - 1) * tildeBeta β μ L := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add htb_pos, Real.rpow_one]
    rw [hpow_p, one_mul]; simp only [a, tildeStepSize_apply, Real.div_rpow htb_pos.le hk_nn]
    field_simp [htb_pos.ne']
  rw [← hlhs_eq, hrhs_eq] at haux
  have hsum_bound :
      ∑ i ∈ Finset.range k, ∫ ω, ‖X i ω‖ ^ p ∂P ≤ ζ ^ p * σ ^ p * (2 * (a k) ^ (p - 1)) :=
    (Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum _ _ _).symm |>.trans
      (mul_le_mul_of_nonneg_left haux (by positivity))
  refine hvbe.trans ((mul_le_mul_of_nonneg_right h2p hsum_nn).trans ?_)
  exact (mul_le_mul_of_nonneg_left hsum_bound zero_le_two).trans_eq (by ring)

/-- Lemma 3(a), explicit `β / (k + K₀)` form:
`𝔼[‖U_k‖^p] ≤ 4 ζ σ^p (β / (k + K₀))^(p - 1)`. -/
theorem avgNoise_rpow_le_heavy {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {p σ : ℝ} (hη : IsHeavyTailedNoise η P p σ)
    {β K₀ : ℝ} (hβ : constC4 p μ L ≤ β) (hK₀ : constC5 β μ L ≤ K₀) (k : ℕ) :
    ∫ ω, ‖avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L (fun j ↦ η j ω)) k‖ ^ p ∂P ≤
      4 * contractionStep μ L * σ ^ p * (β / ((k : ℝ) + K₀)) ^ (p - 1) := by
  have h1 := avgNoise_rpow_le_heavy_tilde hF hη hβ hK₀ k
  rcases isHeavyTailedNoise_iff.mp hη with ⟨hp₁, -, -, -, -, -, -, -⟩
  have hζ := contractionStep_pos hF.mu_pos hF.L_pos
  obtain ⟨hβ_pos, -⟩ := tildeBeta_bounds_of_constC4 hp₁ hF.mu_pos hF.mu_le_L hβ
  obtain ⟨hK₀_gt, -⟩ := tildeStepSize_le_one_of_constC5 hp₁ hF.mu_pos hF.mu_le_L hβ hK₀
  refine h1.trans_eq ?_
  rw [tildeStepSize_eq_div, saStepSize_apply, Real.div_rpow (by positivity) hζ.le,
    show 4 * contractionStep μ L ^ p * σ ^ p *
        ((β / ((k : ℝ) + K₀)) ^ (p - 1) / contractionStep μ L ^ (p - 1)) =
      4 * (contractionStep μ L ^ p / contractionStep μ L ^ (p - 1)) * σ ^ p *
        (β / ((k : ℝ) + K₀)) ^ (p - 1) by ring,
    ← Real.rpow_sub hζ, show p - (p - 1) = 1 by ring, Real.rpow_one]

/-- Lemma 3(b): under `IsStronglyMonotoneLipschitz F μ L`, `IsHeavyTailedNoise η P p σ`,
`constC4 p μ L ≤ β`, `constC5 β μ L ≤ K₀`, and `F xStar = 0`,
`𝔼[‖z_k - x^*‖^p] ≤ ‖x₀ - x^*‖^p (K₀ / (k + K₀)) + 144 ζ σ^p / (1 - λ)^2 * B^(p-1)`,
where `B = β / (k + K₀)`. -/
theorem auxIter_rpow_le_heavy {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {p σ : ℝ} (hη : IsHeavyTailedNoise η P p σ)
    {β K₀ : ℝ} (hβ : constC4 p μ L ≤ β) (hK₀ : constC5 β μ L ≤ K₀)
    (x₀ : H) {xStar : H} (hroot : F xStar = 0) (k : ℕ) :
    ∫ ω, ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ p ∂P ≤
      ‖x₀ - xStar‖ ^ p * (K₀ / ((k : ℝ) + K₀)) +
        144 * contractionStep μ L * σ ^ p / (1 - contractionFactor μ L) ^ 2 *
          (β / ((k : ℝ) + K₀)) ^ (p - 1) := by
  rcases isHeavyTailedNoise_iff.mp hη with ⟨hp₁, hp₂, hσ, hindep, hmeas, -, -, hmom⟩
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hμ := hF.mu_pos; have hL := hF.L_pos; have hμL := hF.mu_le_L
  have hζ := contractionStep_pos hμ hL
  let lam : ℝ := contractionFactor μ L
  let lam' : ℝ := 1 - lam
  have hlam_nn : 0 ≤ lam := contractionFactor_nonneg μ L
  have hlam'_pos : 0 < lam' := sub_pos.mpr (contractionFactor_lt_one hμ hμL)
  have hlam'_le : lam' ≤ 1 := by dsimp only [lam']; linarith
  obtain ⟨hβ_pos, htb_ge⟩ := tildeBeta_bounds_of_constC4 hp₁ hμ hμL hβ
  obtain ⟨hK₀_gt, hstep_le⟩ := tildeStepSize_le_one_of_constC5 hp₁ hμ hμL hβ hK₀
  have hK₀_pos : 0 < K₀ := by linarith
  have htb_pos : 0 < tildeBeta β μ L := by rw [tildeBeta_def]; positivity
  have hfix : contractionMap F μ L xStar = xStar :=
    (contractionMap_fixedPoint_iff hμ hL xStar).mpr hroot
  have hpt : ∀ (n : ℕ) (ω : Ω),
      ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ (n + 1) - xStar‖ ^ p ≤
        (1 - (lam' / 2) * tildeStepSize β μ L K₀ n) *
            ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ n - xStar‖ ^ p +
          (9 / lam') * tildeStepSize β μ L K₀ n *
            ‖avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L (fun j ↦ η j ω)) n‖ ^ p := by
    intro n ω
    let b : ℝ := tildeStepSize β μ L K₀ n
    let z : H := auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ n
    let Δ : H := auxDelta F β μ L K₀ (fun j ↦ η j ω) x₀ n
    have hb_pos : 0 < b := tildeStepSize_pos hβ_pos hμ hL hK₀_pos n
    have hb_le : b ≤ 1 := hstep_le n
    have h1lb_nn : 0 ≤ 1 - lam' * b := by nlinarith
    have h1lb_le : 1 - lam' * b ≤ 1 := by nlinarith
    have hz_succ : auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ (n + 1) - xStar =
        (1 - b) • (z - xStar) +
          b • ((contractionMap F μ L z - contractionMap F μ L xStar) + Δ) := by
      rw [auxIter_succ F β hμ hL K₀ (fun j ↦ η j ω) x₀ n]
      change z + b • (contractionMap F μ L z - z + Δ) - xStar = _
      rw [hfix]; module
    have hnorm_step : ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ (n + 1) - xStar‖ ≤
        (1 - lam' * b) * ‖z - xStar‖ + b * ‖Δ‖ := by
      rw [hz_succ]
      calc
        ‖(1 - b) • (z - xStar) + b • (contractionMap F μ L z - contractionMap F μ L xStar + Δ)‖
          ≤ ‖(1 - b) • (z - xStar)‖ +
              ‖b • (contractionMap F μ L z - contractionMap F μ L xStar + Δ)‖ := norm_add_le _ _
        _ = (1 - b) * ‖z - xStar‖ +
              b * ‖contractionMap F μ L z - contractionMap F μ L xStar + Δ‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hb_le),
              Real.norm_of_nonneg hb_pos.le]
        _ ≤ (1 - b) * ‖z - xStar‖ + b * (lam * ‖z - xStar‖ + ‖Δ‖) := by
            gcongr
            exact (norm_add_le _ _).trans
              (add_le_add (norm_contractionMap_sub_le hF z xStar) le_rfl)
        _ = (1 - lam' * b) * ‖z - xStar‖ + b * ‖Δ‖ := by dsimp only [lam', lam]; ring
    have hpow1 := Real.rpow_le_rpow (norm_nonneg _) hnorm_step (by linarith : 0 ≤ p)
    have hthree := add_rpow_le_three_term hp₁ hp₂
      (mul_nonneg h1lb_nn (norm_nonneg (z - xStar))) (mul_nonneg hb_pos.le (norm_nonneg Δ))
    rw [Real.mul_rpow h1lb_nn (norm_nonneg _), Real.mul_rpow hb_pos.le (norm_nonneg _),
      Real.mul_rpow h1lb_nn (norm_nonneg _)] at hthree
    have hc1 : (1 - lam' * b) ^ p ≤ 1 - lam' * b :=
      (Real.rpow_le_rpow_of_exponent_ge' h1lb_nn h1lb_le zero_le_one hp₁.le).trans_eq
        (Real.rpow_one _)
    have hc2 : (1 - lam' * b) ^ (p - 1) ≤ 1 := Real.rpow_le_one h1lb_nn h1lb_le (by linarith)
    have hyoung := rpow_sub_one_mul_le_young hp₁ hp₂ hlam'_pos hlam'_le
      (norm_nonneg (z - xStar)) (norm_nonneg Δ)
    have hcross : 2 * ((1 - lam' * b) ^ (p - 1) * ‖z - xStar‖ ^ (p - 1)) * (b * ‖Δ‖) ≤
        (lam' / 2) * b * ‖z - xStar‖ ^ p + (8 / lam') * b * ‖Δ‖ ^ p := by
      rw [show 2 * ((1 - lam' * b) ^ (p - 1) * ‖z - xStar‖ ^ (p - 1)) * (b * ‖Δ‖) =
        (2 * b) * (1 - lam' * b) ^ (p - 1) * (‖z - xStar‖ ^ (p - 1) * ‖Δ‖) by ring]
      have h1 : (2 * b) * (1 - lam' * b) ^ (p - 1) * (‖z - xStar‖ ^ (p - 1) * ‖Δ‖) ≤
          (2 * b) * 1 * (‖z - xStar‖ ^ (p - 1) * ‖Δ‖) := by
        have : 0 ≤ ‖z - xStar‖ ^ (p - 1) * ‖Δ‖ := by positivity
        gcongr
      have h2 := mul_le_mul_of_nonneg_left hyoung (by positivity : 0 ≤ 2 * b)
      rw [mul_one] at h1; exact (h1.trans h2).trans_eq (by ring)
    have hbp : b ^ p ≤ (1 / lam') * b :=
      ((Real.rpow_le_rpow_of_exponent_ge' hb_pos.le hb_le zero_le_one hp₁.le).trans_eq
        (Real.rpow_one _)).trans ((one_mul b).symm.trans_le
          (mul_le_mul_of_nonneg_right ((one_le_div hlam'_pos).mpr hlam'_le) hb_pos.le))
    have hΔp := Real.rpow_le_rpow (norm_nonneg _) (norm_auxDelta_le hF β K₀ (fun j ↦ η j ω) x₀ n)
      (by linarith : 0 ≤ p)
    have hsplit1 : (1 - lam' * b) * ‖z - xStar‖ ^ p + (lam' / 2) * b * ‖z - xStar‖ ^ p =
        (1 - (lam' / 2) * b) * ‖z - xStar‖ ^ p := by ring
    have hsplit2 : (8 / lam') * b * ‖Δ‖ ^ p + (1 / lam') * b * ‖Δ‖ ^ p =
        (9 / lam') * b * ‖Δ‖ ^ p := by ring
    linarith [mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg (norm_nonneg (z - xStar)) p),
      mul_le_mul_of_nonneg_right hbp (Real.rpow_nonneg (norm_nonneg Δ) p),
      mul_le_mul_of_nonneg_left hΔp (by positivity : 0 ≤ (9 / lam') * b)]
  let s : ℕ → ℝ := fun n ↦ ∫ ω, ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ n - xStar‖ ^ p ∂P
  let eps0 : ℝ := 36 * σ ^ p * β ^ p / lam'
  have hs_step : ∀ n : ℕ, s (n + 1) ≤
      (1 - (lam' / 2) * tildeStepSize β μ L K₀ n) * s n + eps0 / ((n : ℝ) + K₀) ^ p := fun n ↦ by
    have hz_int := integrable_norm_rpow_auxIter_sub hF β K₀ hmeas hp₁.le hp₂.le
      (fun j ↦ (hmom j).1) x₀ hroot n
    have hz1_int := integrable_norm_rpow_auxIter_sub hF β K₀ hmeas hp₁.le hp₂.le
      (fun j ↦ (hmom j).1) x₀ hroot (n + 1)
    have hU_int := integrable_norm_rpow_avgNoise (tildeStepSize β μ L K₀) μ L hmeas
      hp₁.le hp₂.le (fun j ↦ (hmom j).1) n
    have hint := integral_mono hz1_int ((hz_int.const_mul _).add (hU_int.const_mul _)) (hpt n)
    dsimp only [Pi.add_apply] at hint
    rw [integral_add (hz_int.const_mul _) (hU_int.const_mul _),
      integral_const_mul, integral_const_mul] at hint
    have hn_pos : 0 < (n : ℝ) + K₀ := by positivity
    have hU_mul := mul_le_mul_of_nonneg_left (avgNoise_rpow_le_heavy hF hη hβ hK₀ n)
      (by have := tildeStepSize_pos hβ_pos hμ hL hK₀_pos n; positivity :
        0 ≤ (9 / lam') * tildeStepSize β μ L K₀ n)
    have hterm_eq : (9 / lam') * tildeStepSize β μ L K₀ n *
        (4 * contractionStep μ L * σ ^ p * (β / ((n : ℝ) + K₀)) ^ (p - 1)) =
        eps0 / ((n : ℝ) + K₀) ^ p := by
      rw [tildeStepSize_apply, tildeBeta_def]
      have hpow_b : (β / ((n : ℝ) + K₀)) * (β / ((n : ℝ) + K₀)) ^ (p - 1) =
          β ^ p / ((n : ℝ) + K₀) ^ p := by
        nth_rw 1 [← Real.rpow_one (β / ((n : ℝ) + K₀))]
        rw [← Real.rpow_add (by positivity : 0 < β / ((n : ℝ) + K₀)),
          show (1 : ℝ) + (p - 1) = p by ring, Real.div_rpow hβ_pos.le hn_pos.le]
      dsimp only [eps0]
      rw [show (9 / lam') * (β / contractionStep μ L / ((n : ℝ) + K₀)) *
            (4 * contractionStep μ L * σ ^ p * (β / ((n : ℝ) + K₀)) ^ (p - 1)) =
          (36 * σ ^ p / lam') * (contractionStep μ L / contractionStep μ L) *
            ((β / ((n : ℝ) + K₀)) * (β / ((n : ℝ) + K₀)) ^ (p - 1)) by ring,
        div_self hζ.ne', mul_one, hpow_b]; ring
    linarith
  have hc_nn : ∀ n : ℕ, 0 ≤ 1 - (lam' / 2) * tildeStepSize β μ L K₀ n := fun n ↦ by
    have := hstep_le n; have := tildeStepSize_pos hβ_pos hμ hL hK₀_pos n; nlinarith
  have hunroll := linear_recurrence_unroll hc_nn hs_step k
  have hs0 : s 0 = ‖x₀ - xStar‖ ^ p := by
    simp only [s, auxIter_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have haphi : 1 / (lam' / 2) < tildeBeta β μ L :=
    (show (1 : ℝ) / (lam' / 2) = 2 / lam' by field_simp) ▸
      (div_lt_div_of_pos_right (by linarith : 2 < 2 + 4 * (p - 1)) hlam'_pos).trans_le htb_ge
  have hle_prod : ∀ i : ℕ, (lam' / 2) * (tildeBeta β μ L / ((i : ℝ) + K₀)) ≤ 1 := fun i ↦ by
    rw [← tildeStepSize_apply]
    have := hstep_le i; have := tildeStepSize_pos hβ_pos hμ hL hK₀_pos i; nlinarith
  have hprod := aux_prod_le (by positivity : 0 < lam' / 2) hK₀_pos haphi hle_prod k
  have hprod_eq : ∏ i ∈ Finset.range k, (1 - (lam' / 2) * tildeStepSize β μ L K₀ i) =
      ∏ i ∈ Finset.range k, (1 - (lam' / 2) * (tildeBeta β μ L / ((i : ℝ) + K₀))) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [tildeStepSize_apply]
  have hcond2 : 2 * (p - 1) / (lam' / 2) ≤ tildeBeta β μ L :=
    (show 2 * (p - 1) / (lam' / 2) = 4 * (p - 1) / lam' by field_simp; ring).symm ▸
      (div_le_div_of_nonneg_right (by linarith) hlam'_pos.le).trans htb_ge
  have hsum_prod := aux_sum_prod_le' htb_pos hK₀_pos (by dsimp only [eps0]; positivity : 0 < eps0)
    hp₁ (by positivity : 0 < lam' / 2) hcond2 hle_prod k
  have hsum_eq :
      ∑ i ∈ Finset.range k, (eps0 / ((i : ℝ) + K₀) ^ p) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - (lam' / 2) * tildeStepSize β μ L K₀ j) =
        ∑ i ∈ Finset.range k, (eps0 / ((i : ℝ) + K₀) ^ p) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - (tildeBeta β μ L / ((j : ℝ) + K₀)) * (lam' / 2)) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg _
      (Finset.prod_congr rfl fun j _ ↦ by rw [tildeStepSize_apply]; ring)
  have hrhs_eq :
      (2 * eps0 / ((lam' / 2) * tildeBeta β μ L)) / ((k : ℝ) + K₀) ^ (p - 1) =
        144 * contractionStep μ L * σ ^ p / (1 - contractionFactor μ L) ^ 2 *
          (β / ((k : ℝ) + K₀)) ^ (p - 1) := by
    have hk_nn : 0 ≤ (k : ℝ) + K₀ := by positivity
    have hβ_pow : β ^ p / β = β ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hβ_pos, Real.rpow_one]
      field_simp [hβ_pos.ne']
    rw [tildeBeta_def, Real.div_rpow hβ_pos.le hk_nn]; dsimp only [eps0, lam']
    rw [show (2 * (36 * σ ^ p * β ^ p / (1 - lam)) / (lam' / 2 * (β / contractionStep μ L))) /
          ((k : ℝ) + K₀) ^ (p - 1) =
        (144 * contractionStep μ L * σ ^ p / (1 - lam) ^ 2) *
          ((β ^ p / β) / ((k : ℝ) + K₀) ^ (p - 1)) by
        dsimp only [lam']; field_simp [hlam'_pos.ne', hβ_pos.ne', hζ.ne']; ring,
      hβ_pow]
  rw [hs0, hprod_eq, hsum_eq] at hunroll
  exact hunroll.trans (add_le_add
    (mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg (norm_nonneg _) p))
    (hsum_prod.trans_eq hrhs_eq))

end HeavyTailedAnalysis

/-! ### Theorem 2 (`sa_heavy_rpow_bound`, `sa_heavy_converges`, and Jensen Corollary) -/

section HeavyTailedTheorem

/-- Theorem 2 (explicit Appendix B constants): under `IsStronglyMonotoneLipschitz F μ L`,
`IsHeavyTailedNoise η P p σ`, `constC4 p μ L ≤ β`, `constC5 β μ L ≤ K₀`, and `F xStar = 0`,
`𝔼[‖x_k - x^*‖^p] ≤ C₆ / (k + K₀)^(p - 1)`. -/
theorem sa_heavy_rpow_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {p σ : ℝ} (hη : IsHeavyTailedNoise η P p σ)
    {β K₀ : ℝ} (hβ : constC4 p μ L ≤ β) (hK₀ : constC5 β μ L ≤ K₀)
    (x₀ : H) {xStar : H} (hroot : F xStar = 0) (k : ℕ) :
    ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ p ∂P ≤
      constC6 x₀ xStar p β K₀ μ L σ / ((k : ℝ) + K₀) ^ (p - 1) := by
  rcases isHeavyTailedNoise_iff.mp hη with ⟨hp₁, hp₂, hσ, hindep, hmeas, -, -, hmom⟩
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hμ := hF.mu_pos; have hL := hF.L_pos; have hμL := hF.mu_le_L
  obtain ⟨hβ_pos, -⟩ := tildeBeta_bounds_of_constC4 hp₁ hμ hμL hβ
  obtain ⟨hK₀_gt, -⟩ := tildeStepSize_le_one_of_constC5 hp₁ hμ hμL hβ hK₀
  have hsplit := integral_norm_saIter_sub_rpow_le F β μ L K₀ η x₀ xStar k hp₁.le hp₂.le
    (integrable_norm_rpow_saIter_sub hF β K₀ hmeas hp₁.le hp₂.le (fun j ↦ (hmom j).1) x₀ hroot k)
    (integrable_norm_rpow_auxIter_sub hF β K₀ hmeas hp₁.le hp₂.le (fun j ↦ (hmom j).1) x₀ hroot k)
    (integrable_norm_rpow_avgNoise (tildeStepSize β μ L K₀) μ L hmeas hp₁.le hp₂.le
      (fun j ↦ (hmom j).1) k)
  have hlemma_a := avgNoise_rpow_le_heavy hF hη hβ hK₀ k
  have hlemma_b := auxIter_rpow_le_heavy hF hη hβ hK₀ x₀ hroot k
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) + K₀ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_pos : 0 < (k : ℝ) + K₀ := by linarith
  have hk_pow_le : ((k : ℝ) + K₀) ^ (p - 1) ≤ (k : ℝ) + K₀ :=
    (Real.rpow_le_rpow_of_exponent_le hk_ge_one (by linarith)).trans_eq (Real.rpow_one _)
  have hdiv_le := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hk_pos _) hk_pow_le
  have hterm1 : 2 * (‖x₀ - xStar‖ ^ p * (K₀ / ((k : ℝ) + K₀))) ≤
      2 * K₀ * ‖x₀ - xStar‖ ^ p / ((k : ℝ) + K₀) ^ (p - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ 2 * K₀ * ‖x₀ - xStar‖ ^ p)
    linarith [show 2 * K₀ * ‖x₀ - xStar‖ ^ p * (1 / ((k : ℝ) + K₀)) =
        2 * (‖x₀ - xStar‖ ^ p * (K₀ / ((k : ℝ) + K₀))) by ring,
      show 2 * K₀ * ‖x₀ - xStar‖ ^ p * (1 / ((k : ℝ) + K₀) ^ (p - 1)) =
        2 * K₀ * ‖x₀ - xStar‖ ^ p / ((k : ℝ) + K₀) ^ (p - 1) by ring]
  have hlam' : 0 < 1 - contractionFactor μ L := sub_pos.mpr (contractionFactor_lt_one hμ hμL)
  have h8 : 8 ≤ 8 / (1 - contractionFactor μ L) ^ 2 :=
    le_div_self (by norm_num) (sq_pos_of_pos hlam') (by nlinarith [contractionFactor_nonneg μ L])
  have hcoeff_nn : 0 ≤ contractionStep μ L * σ ^ p * (β / ((k : ℝ) + K₀)) ^ (p - 1) := by
    have := contractionStep_pos hμ hL; positivity
  have hterm2 :
      2 * (144 * contractionStep μ L * σ ^ p / (1 - contractionFactor μ L) ^ 2 *
          (β / ((k : ℝ) + K₀)) ^ (p - 1)) +
        2 * (4 * contractionStep μ L * σ ^ p * (β / ((k : ℝ) + K₀)) ^ (p - 1)) ≤
        296 * (μ / L ^ 2) * (σ ^ p * β ^ (p - 1) / (1 - contractionFactor μ L) ^ 2) /
          ((k : ℝ) + K₀) ^ (p - 1) := by
    have h288 : 288 / (1 - contractionFactor μ L) ^ 2 + 8 ≤
        296 / (1 - contractionFactor μ L) ^ 2 := by
      have : (288 : ℝ) / (1 - contractionFactor μ L) ^ 2 + 8 / (1 - contractionFactor μ L) ^ 2 =
          296 / (1 - contractionFactor μ L) ^ 2 := by ring
      linarith [h8]
    refine (mul_le_mul_of_nonneg_right h288 hcoeff_nn).trans_eq' (by ring) |>.trans_eq ?_
    rw [contractionStep_def, Real.div_rpow hβ_pos.le hk_pos.le]; ring
  rw [constC6_def, add_div] at *; linarith

/-- Theorem 2 (sequential quantifier form): for strongly monotone Lipschitz `F` and heavy-tailed
noise `η`, there exist `C₄` (depending on `p, μ, L`), `C₅` (depending on `β, μ, L`), and
`C₆` (depending on `x₀, x^*, p, β, K₀, μ, L, σ`) with
`𝔼[‖x_k - x^*‖^p] ≤ C₆ / (k + K₀)^(p - 1)`. -/
theorem sa_heavy_converges {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {p σ : ℝ} (hη : IsHeavyTailedNoise η P p σ)
    (x₀ : H) {xStar : H} (hroot : F xStar = 0) :
    ∃ C4 : ℝ, ∀ β : ℝ, C4 < β → ∃ C5 : ℝ, ∀ K₀ : ℝ, C5 ≤ K₀ → ∃ C6 : ℝ, ∀ k : ℕ,
      ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ p ∂P ≤
        C6 / ((k : ℝ) + K₀) ^ (p - 1) :=
  ⟨constC4 p μ L, fun β hβ ↦ ⟨constC5 β μ L, fun K₀ hK₀ ↦
    ⟨constC6 x₀ xStar p β K₀ μ L σ, fun k ↦ sa_heavy_rpow_bound hF hη hβ.le hK₀ x₀ hroot k⟩⟩⟩

/-- Jensen's `L^1` corollary of Theorem 2:
`𝔼[‖x_k - x^*‖] ≤ C₆^(1 / p) / (k + K₀)^((p - 1) / p)`. -/
theorem sa_heavy_mean_norm_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {p σ : ℝ} (hη : IsHeavyTailedNoise η P p σ)
    {β K₀ : ℝ} (hβ : constC4 p μ L ≤ β) (hK₀ : constC5 β μ L ≤ K₀)
    (x₀ : H) {xStar : H} (hroot : F xStar = 0) (k : ℕ) :
    ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ∂P ≤
      (constC6 x₀ xStar p β K₀ μ L σ) ^ (1 / p) / ((k : ℝ) + K₀) ^ ((p - 1) / p) := by
  rcases isHeavyTailedNoise_iff.mp hη with ⟨hp₁, hp₂, hσ, hindep, hmeas, -, -, hmom⟩
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hμ := hF.mu_pos; have hμL := hF.mu_le_L
  obtain ⟨hβ_pos, -⟩ := tildeBeta_bounds_of_constC4 hp₁ hμ hμL hβ
  obtain ⟨hK₀_gt, -⟩ := tildeStepSize_le_one_of_constC5 hp₁ hμ hμL hβ hK₀
  let f : Ω → ℝ := fun ω ↦ ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖
  have hf_int_p : Integrable (fun ω ↦ f ω ^ p) P :=
    integrable_norm_rpow_saIter_sub hF β K₀ hmeas hp₁.le hp₂.le (fun j ↦ (hmom j).1) x₀ hroot k
  have hf_aesm : AEStronglyMeasurable f P :=
    continuous_norm.comp_aestronglyMeasurable
      ((aestronglyMeasurable_saIter hF.continuous β K₀ hmeas x₀ k).sub aestronglyMeasurable_const)
  have hf_int : Integrable f P := ((integrable_const (1 : ℝ)).add hf_int_p).mono' hf_aesm
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; change f ω ≤ 1 + f ω ^ p
      rcases le_or_gt (f ω) 1 with hf1 | hf1
      · linarith [Real.rpow_nonneg (show 0 ≤ f ω from norm_nonneg _) p]
      · exact ((Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le hf1.le hp₁.le)).trans
          (le_add_of_nonneg_left zero_le_one))
  have hjensen := (convexOn_rpow hp₁.le).map_integral_le
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn) isClosed_Ici
    (ae_of_all _ fun ω ↦ mem_Ici.mpr (norm_nonneg _)) hf_int hf_int_p
  have hint_nn : 0 ≤ ∫ ω, f ω ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn p)
    (hjensen.trans (sa_heavy_rpow_bound hF hη hβ hK₀ x₀ hroot k)) (by positivity : 0 ≤ 1 / p)
  have hC6_nn : 0 ≤ constC6 x₀ xStar p β K₀ μ L σ := by
    have hlam' : 0 < 1 - contractionFactor μ L := sub_pos.mpr (contractionFactor_lt_one hμ hμL)
    rw [constC6_def]; positivity
  have hk_nn : 0 ≤ (k : ℝ) + K₀ := by positivity
  rw [← Real.rpow_mul hint_nn, mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one] at hpow
  exact hpow.trans_eq (by
    rw [Real.div_rpow hC6_nn (Real.rpow_nonneg hk_nn _), ← Real.rpow_mul hk_nn, mul_one_div])

end HeavyTailedTheorem

/-! ### Explicit Dyadic Witness and Errata Counterexamples -/

section WitnessAndErrata

private lemma rpow_three_halves_sq {a : ℝ} (ha : 0 ≤ a) : (a ^ (3 / 2 : ℝ)) ^ 2 = a ^ 3 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha,
    show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma rpow_half_sq {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

private def natSumEquivNatProdBool : ℕ ⊕ ℕ ≃ ℕ × Bool where
  toFun := Sum.elim (fun n ↦ (n, true)) (fun n ↦ (n, false))
  invFun p := if p.2 then Sum.inl p.1 else Sum.inr p.1
  left_inv x := by rcases x with n | n <;> rfl
  right_inv p := by rcases p with ⟨n, true | false⟩ <;> rfl

private lemma hasSum_natProdBool {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {h : ℕ × Bool → α} {a b : α}
    (h1 : HasSum (fun n ↦ h (n, true)) a) (h2 : HasSum (fun n ↦ h (n, false)) b) :
    HasSum h (a + b) :=
  natSumEquivNatProdBool.hasSum_iff.mp (h1.sum h2)

private noncomputable def dyadicStepProb (x : ℕ × Bool) : ℝ≥0∞ :=
  (3⁻¹ : ℝ≥0∞) * (3⁻¹ : ℝ≥0∞) ^ x.1

private lemma hasSum_dyadicStepProb : HasSum dyadicStepProb 1 := by
  rw [CompleteLattice.summable.hasSum_iff]
  change ∑' x : ℕ × Bool, dyadicStepProb x = 1
  rw [_root_.tsum_prod' (f := dyadicStepProb)]
  have hbool : ∀ n : ℕ, ∑' _b : Bool, dyadicStepProb (n, _b) =
      2 * ((3⁻¹ : ℝ≥0∞) * (3⁻¹ : ℝ≥0∞) ^ n) := fun n ↦ by
    rw [tsum_fintype, Fintype.sum_bool, two_mul]; rfl
  simp_rw [hbool, ← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h13 : (1 : ℝ≥0∞) - 3⁻¹ = 2 * 3⁻¹ := ENNReal.sub_eq_of_eq_add (by simp)
    (by rw [← add_one_mul (2 : ℝ≥0∞) (3⁻¹ : ℝ≥0∞)]; norm_num [ENNReal.mul_inv_cancel])
  rw [h13]; exact ENNReal.mul_inv_cancel (by simp) (by finiteness)

private noncomputable def dyadicStepPMF : PMF (ℕ × Bool) :=
  ⟨dyadicStepProb, hasSum_dyadicStepProb⟩

/-- Canonical product probability measure on `ℕ → ℕ × Bool` with marginal `(1/3)(1/3)^n` on
`(n, b)`. -/
noncomputable def dyadicHeavyTailedMeasure : Measure (ℕ → ℕ × Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ dyadicStepPMF.toMeasure)

/-- `dyadicHeavyTailedMeasure` is a probability measure. -/
theorem isProbabilityMeasure_dyadicHeavyTailedMeasure :
    IsProbabilityMeasure dyadicHeavyTailedMeasure := by
  dsimp only [dyadicHeavyTailedMeasure]; infer_instance

private def dyadicStepVal (c : ℝ) (x : ℕ × Bool) : ℝ :=
  c * (if x.2 then (1 : ℝ) else (-1 : ℝ)) * (2 : ℝ) ^ x.1

/-- Explicit i.i.d. symmetric dyadic heavy-tailed noise sequence on `ℕ → ℕ × Bool`:
at step `k` with `(n, b) = ω k`, `η_k(ω) = c * (±1) * 2^n`. -/
def dyadicHeavyTailedNoise (c : ℝ) (k : ℕ) (ω : ℕ → ℕ × Bool) : ℝ :=
  c * (if (ω k).2 then (1 : ℝ) else (-1 : ℝ)) * (2 : ℝ) ^ (ω k).1

/-- Definitional equality for `dyadicHeavyTailedNoise`. -/
theorem dyadicHeavyTailedNoise_def (c : ℝ) :
    dyadicHeavyTailedNoise c =
      fun k ω ↦ c * (if (ω k).2 then (1 : ℝ) else (-1 : ℝ)) * (2 : ℝ) ^ (ω k).1 := by rfl

/-- Pointwise evaluation of `dyadicHeavyTailedNoise`. -/
@[simp, grind =]
theorem dyadicHeavyTailedNoise_apply (c : ℝ) (k : ℕ) (ω : ℕ → ℕ × Bool) :
    dyadicHeavyTailedNoise c k ω =
      c * (if (ω k).2 then (1 : ℝ) else (-1 : ℝ)) * (2 : ℝ) ^ (ω k).1 := by rfl

private lemma measurable_dyadicStepVal (c : ℝ) : Measurable (dyadicStepVal c) :=
  measurable_of_countable _

private lemma dyadic_integral_eval {f : ℕ × Bool → ℝ}
    (hf : AEStronglyMeasurable f dyadicStepPMF.toMeasure) (k : ℕ) :
    ∫ ω, f (ω k) ∂dyadicHeavyTailedMeasure = ∫ x, f x ∂dyadicStepPMF.toMeasure := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ dyadicStepPMF.toMeasure) k
  exact (integral_map (measurable_pi_apply k).aemeasurable (hmp.map_eq.symm ▸ hf)).symm.trans
    (congrArg (fun μ ↦ ∫ x, f x ∂μ) hmp.map_eq)

private lemma abs_dyadicStepVal {c : ℝ} (hc : 0 < c) (x : ℕ × Bool) :
    |dyadicStepVal c x| = c * (2 : ℝ) ^ x.1 := by
  dsimp only [dyadicStepVal]; cases x.2 <;> simp [abs_mul, abs_of_pos hc]

private lemma two_rpow_three_halves_lt_three : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 :=
  lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [rpow_three_halves_sq zero_le_two]; norm_num)

private lemma dyadicStepPMF_toReal (x : ℕ × Bool) :
    (dyadicStepPMF x).toReal = (3⁻¹ : ℝ) * (3⁻¹ : ℝ) ^ x.1 := by
  change ((3⁻¹ : ℝ≥0∞) * (3⁻¹ : ℝ≥0∞) ^ x.1).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow]; norm_num

private lemma integrable_of_hasSum_dyadic (f : ℕ × Bool → ℝ) {s : ℝ}
    (hs : HasSum (fun x ↦ (dyadicStepPMF x).toReal * ‖f x‖) s) :
    Integrable f dyadicStepPMF.toMeasure := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have hterm : ∀ x : ℕ × Bool,
      ‖f x‖ₑ * dyadicStepPMF.toMeasure {x} =
        ENNReal.ofReal ((dyadicStepPMF x).toReal * ‖f x‖) := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), mul_comm,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ofReal_norm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
    hs.summable]
  exact ENNReal.ofReal_lt_top

private lemma dyadicStep_geom_integral {a r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : ℕ × Bool → ℝ) (hf_nn : ∀ x, 0 ≤ f x)
    (hf : ∀ n b, (dyadicStepPMF (n, b)).toReal * f (n, b) = (3⁻¹ * a) * r ^ n) :
    Integrable f dyadicStepPMF.toMeasure ∧
      ∫ x, f x ∂dyadicStepPMF.toMeasure = 2 * a / (3 * (1 - r)) := by
  have hgeo := hasSum_geometric_of_lt_one hr0 hr1
  have hrow : ∀ b : Bool, HasSum (fun n ↦ (dyadicStepPMF (n, b)).toReal * f (n, b))
      ((3⁻¹ * a) * (1 - r)⁻¹) := fun b ↦ by
    simpa only [hf] using hgeo.mul_left (3⁻¹ * a)
  have hfull := hasSum_natProdBool (h := fun x ↦ (dyadicStepPMF x).toReal * f x)
    (hrow true) (hrow false)
  have hfull_norm : HasSum (fun x ↦ (dyadicStepPMF x).toReal * ‖f x‖)
      ((3⁻¹ * a) * (1 - r)⁻¹ + (3⁻¹ * a) * (1 - r)⁻¹) := by
    simpa only [fun x ↦ Real.norm_of_nonneg (hf_nn x)] using hfull
  have hint := integrable_of_hasSum_dyadic f hfull_norm
  refine ⟨hint, ?_⟩
  rw [PMF.integral_eq_tsum dyadicStepPMF f hint]; simp only [smul_eq_mul]
  rw [hfull.tsum_eq, div_eq_mul_inv _ (3 * (1 - r)), mul_inv_rev]; ring

private lemma dyadicStep_three_halves_eq {c : ℝ} (hc : 0 < c) :
    Integrable (fun x ↦ |dyadicStepVal c x| ^ (3 / 2 : ℝ)) dyadicStepPMF.toMeasure ∧
      ∫ x, |dyadicStepVal c x| ^ (3 / 2 : ℝ) ∂dyadicStepPMF.toMeasure =
        2 * c ^ (3 / 2 : ℝ) / (3 - (2 : ℝ) ^ (3 / 2 : ℝ)) := by
  have h := dyadicStep_geom_integral (by positivity)
    ((div_lt_one (by norm_num)).mpr two_rpow_three_halves_lt_three)
    (fun x ↦ |dyadicStepVal c x| ^ (3 / 2 : ℝ)) (fun _ ↦ by positivity) fun n b ↦ by
    rw [dyadicStepPMF_toReal, abs_dyadicStepVal hc, Real.mul_rpow hc.le (by positivity),
      ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two,
      mul_comm (n : ℝ) (3 / 2 : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast,
      div_eq_mul_inv _ 3, mul_pow]; ring
  exact ⟨h.1, h.2.trans (by congr 1; ring)⟩

private lemma dyadicStep_mean_zero {c : ℝ} (hc : 0 < c) :
    Integrable (dyadicStepVal c) dyadicStepPMF.toMeasure ∧
      ∫ x, dyadicStepVal c x ∂dyadicStepPMF.toMeasure = 0 := by
  have hgeo := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  have hnorm_term : ∀ (n : ℕ) (b : Bool),
      (dyadicStepPMF (n, b)).toReal * ‖dyadicStepVal c (n, b)‖ = (3⁻¹ * c) * (2 / 3 : ℝ) ^ n :=
    fun n b ↦ by
      rw [dyadicStepPMF_toReal, Real.norm_eq_abs, abs_dyadicStepVal hc, div_eq_mul_inv, mul_pow]
      ring
  have hnorm_row : ∀ b : Bool, HasSum
      (fun n ↦ (dyadicStepPMF (n, b)).toReal * ‖dyadicStepVal c (n, b)‖)
      ((3⁻¹ * c) * (1 - 2 / 3 : ℝ)⁻¹) := fun b ↦ by
    simpa only [hnorm_term] using hgeo.mul_left (3⁻¹ * c)
  have hint := integrable_of_hasSum_dyadic (dyadicStepVal c)
    (hasSum_natProdBool (hnorm_row true) (hnorm_row false))
  refine ⟨hint, ?_⟩
  rw [PMF.integral_eq_tsum dyadicStepPMF _ hint]
  have hpm : ∀ b : Bool,
      HasSum (fun n ↦ (dyadicStepPMF (n, b)).toReal • dyadicStepVal c (n, b))
        (if b then c else -c) := fun b ↦ by
    have h1 : ∀ n : ℕ, (dyadicStepPMF (n, b)).toReal • dyadicStepVal c (n, b) =
        ((if b then (1 : ℝ) else -1) * (3⁻¹ * c)) * (2 / 3 : ℝ) ^ n := fun n ↦ by
      cases b <;> simp [smul_eq_mul, dyadicStepPMF_toReal, dyadicStepVal, div_eq_mul_inv,
        mul_pow] <;> ring
    simp_rw [h1]; convert hgeo.mul_left ((if b then (1 : ℝ) else -1) * (3⁻¹ * c)) using 1
    cases b <;> (norm_num; ring)
  rw [(hasSum_natProdBool (hpm true) (hpm false)).tsum_eq]; simp

private lemma dyadicStep_second_moment_infinite {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, (‖dyadicStepVal c x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂dyadicStepPMF.toMeasure = ⊤ := by
  rw [MeasureTheory.lintegral_countable']
  have hsub := _root_.tsum_comp_le_tsum_of_injective
    (f := fun n : ℕ ↦ (n, true)) (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
    (fun x : ℕ × Bool ↦
      (‖dyadicStepVal c x‖₊ : ℝ≥0∞) ^ (2 : ℝ) * dyadicStepPMF.toMeasure {x})
  have heval : ∀ n : ℕ,
      (‖dyadicStepVal c (n, true)‖₊ : ℝ≥0∞) ^ (2 : ℝ) * dyadicStepPMF.toMeasure {(n, true)} =
        (ENNReal.ofReal c ^ 2 * 3⁻¹) * ((4 : ℝ≥0∞) * 3⁻¹) ^ n := fun n ↦ by
    rw [ENNReal.rpow_two, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← eNorm_eq_nnNorm, ← ofReal_norm, Real.norm_eq_abs, abs_dyadicStepVal hc,
      ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow zero_le_two,
      show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, mul_pow, ← pow_mul, mul_comm n 2, pow_mul,
      show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
    change _ * ((3⁻¹ : ℝ≥0∞) * (3⁻¹ : ℝ≥0∞) ^ n) = _; rw [mul_pow]; ring
  simp_rw [heval, ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at hsub
  have hge1 : (1 : ℝ≥0∞) ≤ (4 : ℝ≥0∞) * 3⁻¹ := by
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  rw [tsub_eq_zero_of_le hge1, ENNReal.inv_zero, ENNReal.mul_top (by simp [hc])] at hsub
  exact top_le_iff.mp hsub

/-- `dyadicHeavyTailedNoise c` on `dyadicHeavyTailedMeasure` satisfies `IsHeavyTailedNoise` with
exponent `p = 3 / 2` and moment bound `σ = 6 * c`. -/
theorem isHeavyTailedNoise_dyadic {c : ℝ} (hc : 0 < c) :
    IsHeavyTailedNoise (dyadicHeavyTailedNoise c) dyadicHeavyTailedMeasure (3 / 2) (6 * c) := by
  have _ : IsProbabilityMeasure dyadicHeavyTailedMeasure :=
    isProbabilityMeasure_dyadicHeavyTailedMeasure
  rw [isHeavyTailedNoise_iff]
  have hindep : iIndepFun (dyadicHeavyTailedNoise c) dyadicHeavyTailedMeasure :=
    iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_dyadicStepVal c)
  have haesm : ∀ k : ℕ, AEStronglyMeasurable (dyadicHeavyTailedNoise c k)
      dyadicHeavyTailedMeasure := fun k ↦
    ((measurable_dyadicStepVal c).comp (measurable_pi_apply k)).aestronglyMeasurable
  have hmp : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → ℕ × Bool ↦ ω k)
      dyadicHeavyTailedMeasure dyadicStepPMF.toMeasure := fun k ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ dyadicStepPMF.toMeasure) k
  have hmean : ∀ k : ℕ,
      ∫ ω, dyadicHeavyTailedNoise c k ω ∂dyadicHeavyTailedMeasure = 0 := fun k ↦ by
    change ∫ ω, dyadicStepVal c (ω k) ∂dyadicHeavyTailedMeasure = 0
    rw [dyadic_integral_eval (measurable_dyadicStepVal c).aestronglyMeasurable k]
    exact (dyadicStep_mean_zero hc).2
  have hinf : ∀ k : ℕ, ∫⁻ ω, (‖dyadicHeavyTailedNoise c k ω‖₊ : ℝ≥0∞) ^ (2 : ℝ)
      ∂dyadicHeavyTailedMeasure = ⊤ := fun k ↦ by
    have hm_lin : Measurable (fun x : ℕ × Bool ↦ (‖dyadicStepVal c x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) :=
      ((measurable_dyadicStepVal c).nnNorm.coe_nnreal_ennreal).pow_const (2 : ℝ)
    change ∫⁻ ω, (‖dyadicStepVal c (ω k)‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂dyadicHeavyTailedMeasure = ⊤
    rw [← lintegral_map hm_lin (measurable_pi_apply k), (hmp k).map_eq]
    exact dyadicStep_second_moment_infinite hc
  have hmom_bound :
      2 * c ^ (3 / 2 : ℝ) / (3 - (2 : ℝ) ^ (3 / 2 : ℝ)) ≤ (6 * c) ^ (3 / 2 : ℝ) := by
    have h17 : (2 : ℝ) ^ (3 / 2 : ℝ) < 17 / 6 := lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [rpow_three_halves_sq zero_le_two]; norm_num)
    have h6 : 12 < (6 : ℝ) ^ (3 / 2 : ℝ) := lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [rpow_three_halves_sq (by norm_num)]; norm_num)
    have hfrac : 2 / (3 - (2 : ℝ) ^ (3 / 2 : ℝ)) < 12 := by
      rw [div_lt_iff₀ (sub_pos.mpr two_rpow_three_halves_lt_three)]; linarith
    rw [Real.mul_rpow (by norm_num) hc.le, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (hfrac.le.trans h6.le) (Real.rpow_nonneg hc.le _)
  have hmom : ∀ k : ℕ, Integrable (fun ω ↦ ‖dyadicHeavyTailedNoise c k ω‖ ^ (3 / 2 : ℝ))
      dyadicHeavyTailedMeasure ∧
      ∫ ω, ‖dyadicHeavyTailedNoise c k ω‖ ^ (3 / 2 : ℝ) ∂dyadicHeavyTailedMeasure ≤
        (6 * c) ^ (3 / 2 : ℝ) := fun k ↦ by
    let g : ℕ × Bool → ℝ := fun x ↦ |dyadicStepVal c x| ^ (3 / 2 : ℝ)
    have hg_meas : AEStronglyMeasurable g dyadicStepPMF.toMeasure :=
      ((measurable_dyadicStepVal c).norm.pow_const (3 / 2 : ℝ)).aestronglyMeasurable
    refine ⟨((hmp k).integrable_comp hg_meas).mpr (dyadicStep_three_halves_eq hc).1, ?_⟩
    change ∫ ω, g (ω k) ∂dyadicHeavyTailedMeasure ≤ (6 * c) ^ (3 / 2 : ℝ)
    rw [dyadic_integral_eval hg_meas k, (dyadicStep_three_halves_eq hc).2]; exact hmom_bound
  exact ⟨by norm_num, by norm_num, by positivity, hindep, haesm, hmean, hinf, hmom⟩

private lemma isStronglyMonotoneLipschitz_id : IsStronglyMonotoneLipschitz (id : ℝ → ℝ) 1 1 :=
  isStronglyMonotoneLipschitz_iff.mpr
    ⟨zero_lt_one, zero_lt_one, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Case 1 counterexample for `\label{lemma:heavy}` (`main.tex:276-286`): omitting the threshold
assumptions `β ≥ C₄` and `K₀ ≥ C₅` renders both parts (a) and (b) false at `k = 1`, `K₀ = 1`,
`β = 10` on `F = (id : ℝ → ℝ)` (`μ = L = 1`, `x₀ = 1`, `x^* = 0`) with
`dyadicHeavyTailedNoise (1 / 1000)`. -/
theorem lemma_heavy_unconditioned_false :
    IsStronglyMonotoneLipschitz (id : ℝ → ℝ) 1 1 ∧
      IsHeavyTailedNoise (dyadicHeavyTailedNoise (1 / 1000))
        dyadicHeavyTailedMeasure (3 / 2) (6 * (1 / 1000)) ∧
      (id : ℝ → ℝ) 0 = 0 ∧ (0 : ℝ) < 10 ∧ (0 : ℝ) < 1 ∧
      4 * contractionStep 1 1 * (6 * (1 / 1000)) ^ (3 / 2 : ℝ) *
          ((10 : ℝ) / ((1 : ℕ) + 1)) ^ ((3 / 2 : ℝ) - 1) <
        ∫ ω, ‖avgNoise (tildeStepSize 10 1 1 1)
          (tildeNoise 1 1 (fun j ↦ dyadicHeavyTailedNoise (1 / 1000) j ω)) 1‖ ^
          (3 / 2 : ℝ) ∂dyadicHeavyTailedMeasure ∧
      ‖(1 : ℝ) - 0‖ ^ (3 / 2 : ℝ) * ((1 : ℝ) / ((1 : ℕ) + 1)) +
          144 * contractionStep 1 1 * (6 * (1 / 1000)) ^ (3 / 2 : ℝ) /
            (1 - contractionFactor 1 1) ^ 2 *
            ((10 : ℝ) / ((1 : ℕ) + 1)) ^ ((3 / 2 : ℝ) - 1) <
        ∫ ω, ‖auxIter (id : ℝ → ℝ) 10 1 1 1
          (fun j ↦ dyadicHeavyTailedNoise (1 / 1000) j ω) 1 1 - 0‖ ^
          (3 / 2 : ℝ) ∂dyadicHeavyTailedMeasure := by
  have _ : IsProbabilityMeasure dyadicHeavyTailedMeasure :=
    isProbabilityMeasure_dyadicHeavyTailedMeasure
  let c : ℝ := 1 / 1000
  have hc : 0 < c := by norm_num
  have hζ1 : contractionStep 1 1 = 1 := by rw [contractionStep_def]; norm_num
  have hlam1 : contractionFactor 1 1 = 0 := by rw [contractionFactor_def]; norm_num
  have hU_eq : ∀ ω, ‖avgNoise (tildeStepSize 10 1 1 1)
      (tildeNoise 1 1 (fun j ↦ dyadicHeavyTailedNoise c j ω)) 1‖ ^ (3 / 2 : ℝ) =
      (10 : ℝ) ^ (3 / 2 : ℝ) * |dyadicStepVal c (ω 0)| ^ (3 / 2 : ℝ) := fun ω ↦ by
    rw [avgNoise_succ, avgNoise_zero, smul_zero, zero_add, tildeStepSize_apply, tildeBeta_def,
      hζ1, tildeNoise_apply, hζ1]
    simp only [Nat.cast_zero, zero_add, div_one, smul_eq_mul]
    rw [Real.norm_eq_abs, show (10 : ℝ) * (-1 * dyadicHeavyTailedNoise c 0 ω) =
        (-10) * dyadicStepVal c (ω 0) from by simp [dyadicHeavyTailedNoise_apply, dyadicStepVal],
      abs_mul, show |(-10 : ℝ)| = 10 by norm_num, Real.mul_rpow (by norm_num) (abs_nonneg _)]
  have hint_U : ∫ ω, ‖avgNoise (tildeStepSize 10 1 1 1)
      (tildeNoise 1 1 (fun j ↦ dyadicHeavyTailedNoise c j ω)) 1‖ ^ (3 / 2 : ℝ)
      ∂dyadicHeavyTailedMeasure =
      (10 : ℝ) ^ (3 / 2 : ℝ) * (2 * c ^ (3 / 2 : ℝ) / (3 - (2 : ℝ) ^ (3 / 2 : ℝ))) := by
    simp_rw [hU_eq, integral_const_mul]
    rw [dyadic_integral_eval (f := fun x ↦ |dyadicStepVal c x| ^ (3 / 2 : ℝ))
      ((measurable_dyadicStepVal c).norm.pow_const (3 / 2 : ℝ)).aestronglyMeasurable 0,
      (dyadicStep_three_halves_eq hc).2]
  have hpart_a :
      4 * contractionStep 1 1 * (6 * c) ^ (3 / 2 : ℝ) *
          ((10 : ℝ) / ((1 : ℕ) + 1)) ^ ((3 / 2 : ℝ) - 1) <
        ∫ ω, ‖avgNoise (tildeStepSize 10 1 1 1)
          (tildeNoise 1 1 (fun j ↦ dyadicHeavyTailedNoise c j ω)) 1‖ ^ (3 / 2 : ℝ)
          ∂dyadicHeavyTailedMeasure := by
    rw [hint_U, hζ1, show (10 : ℝ) / ((1 : ℕ) + 1) = 5 by norm_num,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, Real.mul_rpow (by norm_num) hc.le]
    have h11 : (11 / 4 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [rpow_three_halves_sq zero_le_two]; norm_num)
    have h8 : 8 < 2 / (3 - (2 : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [lt_div_iff₀ (sub_pos.mpr two_rpow_three_halves_lt_three)]; linarith
    have hcmp : 4 * (6 : ℝ) ^ (3 / 2 : ℝ) * (5 : ℝ) ^ (1 / 2 : ℝ) < (10 : ℝ) ^ (3 / 2 : ℝ) * 8 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
        rw [mul_pow, mul_pow, mul_pow, rpow_three_halves_sq (by norm_num),
          rpow_half_sq (by norm_num), rpow_three_halves_sq (by norm_num)]; norm_num)
    have h1 : 4 * 1 * ((6 : ℝ) ^ (3 / 2 : ℝ) * c ^ (3 / 2 : ℝ)) * (5 : ℝ) ^ (1 / 2 : ℝ) <
        (10 : ℝ) ^ (3 / 2 : ℝ) * c ^ (3 / 2 : ℝ) * 8 := by
      rw [show 4 * 1 * ((6 : ℝ) ^ (3 / 2 : ℝ) * c ^ (3 / 2 : ℝ)) * (5 : ℝ) ^ (1 / 2 : ℝ) =
          (4 * (6 : ℝ) ^ (3 / 2 : ℝ) * (5 : ℝ) ^ (1 / 2 : ℝ)) * c ^ (3 / 2 : ℝ) by ring,
        show (10 : ℝ) ^ (3 / 2 : ℝ) * c ^ (3 / 2 : ℝ) * 8 =
          ((10 : ℝ) ^ (3 / 2 : ℝ) * 8) * c ^ (3 / 2 : ℝ) by ring]
      exact mul_lt_mul_of_pos_right hcmp (Real.rpow_pos_of_pos hc (3 / 2 : ℝ))
    exact h1.trans ((mul_lt_mul_of_pos_left h8 (by positivity)).trans_eq (by ring))
  have hz_eq : ∀ ω, ‖auxIter (id : ℝ → ℝ) 10 1 1 1
      (fun j ↦ dyadicHeavyTailedNoise c j ω) 1 1 - 0‖ ^ (3 / 2 : ℝ) = 27 := fun ω ↦ by
    have hval : auxIter (id : ℝ → ℝ) 10 1 1 1 (fun j ↦ dyadicHeavyTailedNoise c j ω) 1 1 =
        -9 := by
      rw [auxIter_apply, saIter_succ, saIter_zero, saStepSize_apply, avgNoise_succ, avgNoise_zero,
        tildeStepSize_apply, tildeBeta_def, hζ1, tildeNoise_apply, hζ1]
      simp only [Nat.cast_zero, zero_add, div_one, smul_eq_mul, id_eq, mul_zero]; ring
    rw [hval, sub_zero, Real.norm_eq_abs, show |(-9 : ℝ)| = 3 ^ 2 by norm_num,
      ← Real.rpow_natCast (3 : ℝ) 2, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hpart_b :
      ‖(1 : ℝ) - 0‖ ^ (3 / 2 : ℝ) * ((1 : ℝ) / ((1 : ℕ) + 1)) +
          144 * contractionStep 1 1 * (6 * c) ^ (3 / 2 : ℝ) /
            (1 - contractionFactor 1 1) ^ 2 *
            ((10 : ℝ) / ((1 : ℕ) + 1)) ^ ((3 / 2 : ℝ) - 1) <
        ∫ ω, ‖auxIter (id : ℝ → ℝ) 10 1 1 1
          (fun j ↦ dyadicHeavyTailedNoise c j ω) 1 1 - 0‖ ^ (3 / 2 : ℝ)
          ∂dyadicHeavyTailedMeasure := by
    simp_rw [hz_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]; rw [hζ1, hlam1]
    have h6c : (6 * c) ^ (3 / 2 : ℝ) ≤ 6 * c :=
      (Real.rpow_le_rpow_of_exponent_ge' (by norm_num [c]) (by norm_num [c]) zero_le_one
        (by norm_num)).trans_eq (Real.rpow_one _)
    have h5 : (5 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := le_of_pow_le_pow_left₀ (n := 2) (by norm_num)
      (by norm_num) (by rw [rpow_half_sq (by norm_num)]; norm_num)
    have hmul := mul_le_mul h6c h5 (by positivity) (by norm_num [c])
    norm_num [c] at hmul ⊢; nlinarith
  exact ⟨isStronglyMonotoneLipschitz_id, isHeavyTailedNoise_dyadic hc, rfl,
    by norm_num, zero_lt_one, hpart_a, hpart_b⟩

/-- Case 1 counterexample for `\label{thm:heavy}` (`main.tex:180-183`): the uniform quantifier
order `∃ C4 C5 C6, ∀ β > C4, 0 < β → ∀ K₀ ≥ C5, 0 < K₀ → ∀ k, ...` is false even for
`F = (id : ℝ → ℝ)` (`μ = L = 1`), `x₀ = 1`, `x^* = 0`, and `dyadicHeavyTailedNoise 1`. -/
theorem thm_heavy_uniform_quantifier_false :
    IsStronglyMonotoneLipschitz (id : ℝ → ℝ) 1 1 ∧
      IsHeavyTailedNoise (dyadicHeavyTailedNoise 1) dyadicHeavyTailedMeasure (3 / 2) (6 * 1) ∧
      (id : ℝ → ℝ) 0 = 0 ∧
      ¬ ∃ C4 C5 C6 : ℝ, ∀ β : ℝ, C4 < β → 0 < β → ∀ K₀ : ℝ, C5 ≤ K₀ → 0 < K₀ → ∀ k : ℕ,
        ∫ ω, ‖saIter (id : ℝ → ℝ) β K₀ (fun j ↦ dyadicHeavyTailedNoise 1 j ω) (1 : ℝ) k - 0‖ ^
          (3 / 2 : ℝ) ∂dyadicHeavyTailedMeasure ≤ C6 / ((k : ℝ) + K₀) ^ ((3 / 2 : ℝ) - 1) := by
  have _ : IsProbabilityMeasure dyadicHeavyTailedMeasure :=
    isProbabilityMeasure_dyadicHeavyTailedMeasure
  refine ⟨isStronglyMonotoneLipschitz_id, isHeavyTailedNoise_dyadic zero_lt_one, rfl, ?_⟩
  rintro ⟨C4, C5, C6, h⟩
  let β : ℝ := max C4 1 + 1
  let K₀ : ℝ := max C5 ((max C6 1) ^ 2 + 1)
  have hβ_pos : 0 < β := by linarith [le_max_right C4 1]
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hk := h β (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)) hβ_pos
    K₀ (le_max_left _ _) hK₀_pos 0
  have hlhs : ∫ ω, ‖saIter (id : ℝ → ℝ) β K₀
      (fun j ↦ dyadicHeavyTailedNoise 1 j ω) (1 : ℝ) 0 - 0‖ ^ (3 / 2 : ℝ)
      ∂dyadicHeavyTailedMeasure = 1 := by simp
  rw [hlhs, Nat.cast_zero, zero_add, show (3 / 2 : ℝ) - 1 = 1 / 2 by ring] at hk
  have hsqrt : max C6 1 < K₀ ^ (1 / 2 : ℝ) := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [rpow_half_sq (by positivity)]; exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
  have hrhs_lt : C6 / K₀ ^ (1 / 2 : ℝ) < 1 :=
    (div_lt_one (lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hsqrt)).mpr
      (lt_of_le_of_lt (le_max_left _ _) hsqrt)
  linarith

end WitnessAndErrata

end Papers.arxiv_2603_19648
