module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Birthday Estimators Are
   Uniformly Optimal for Renyi Entropy", arXiv:2610.28581 (v1),
   https://arxiv.org/abs/2610.28581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28581.Concentration

/-!
# Sample Complexity of the Birthday and Order-Capped Birthday Estimators

Formalization of Section 4.1.4 (`\label{eq:norm_estimation}` and sufficient sample size),
Theorem 3, and Corollary 4 of Maciej Skórski,
*Birthday Estimators Are Uniformly Optimal for Rényi Entropy* (`arXiv:2610.28581v1`).

## Main declarations (in `Papers.arxiv_2610_28581`)

- `collisionCount_pos_and_abs_birthdayEstimator_sub_renyiEntropy_le`: verification of Equation,
  showing that $|\widehat{C}_d(X)^{1/d} - m| \le (\varepsilon/4) m$
  implies $\widehat{C}_d(X) > 0$ and $|\widehat{H}_d(X) - H_d(p)| \le \varepsilon$.
- `birthdaySampleConst`, `birthdayEstimator_accuracy_of_sample_ge`,
  `ebirthdayEstimator_accuracy_of_sample_ge`,
  `exists_const_birthdayEstimator_sample_complexity`, and
  `exists_const_ebirthdayEstimator_sample_complexity`: distribution-dependent sample complexity
  $n \gtrsim \|p\|_d^{-1} (d / \varepsilon + \log(1 / \delta) / \varepsilon^2)$ of $\widehat{H}_d$
  (Theorem 3).
- `cappedBirthdaySampleConst`, `cappedBirthdayEstimator_accuracy_of_sample_ge`,
  `cappedEbirthdayEstimator_accuracy_of_sample_ge`,
  `exists_const_cappedBirthdayEstimator_sample_complexity`,
  `exists_const_cappedEbirthdayEstimator_sample_complexity`,
  `isMinimaxAccurateSampleSize_of_sample_ge`, and
  `isMinimaxAccurateSampleSizeEReal_of_sample_ge`: distribution-free sample complexity
  $n \gtrsim K (\min(d, \varepsilon^{-1}\log K)/\varepsilon + \log(1/\delta)/\varepsilon^2)$ of
  the order-capped birthday estimator $\widehat{H}_{d'}$ (Corollary 4).

## Source correspondence

In `main.tex`:
- Section 4.1 Equation (`\label{eq:norm_estimation}`, lines 333–337 & 454–457):
  `collisionCount_pos_and_abs_birthdayEstimator_sub_renyiEntropy_le`.
- Theorem 3 (`\label{thm:estimator}`, lines 245–252 & 443–458):
  `birthdaySampleConst`, `birthdayEstimator_accuracy_of_sample_ge`,
  `ebirthdayEstimator_accuracy_of_sample_ge`,
  `exists_const_birthdayEstimator_sample_complexity`,
  `exists_const_ebirthdayEstimator_sample_complexity`.
- Corollary 4 (`\label{cor:capped}`, lines 254–260 & 472–482):
  `cappedBirthdaySampleConst`, `cappedBirthdayEstimator_accuracy_of_sample_ge`,
  `cappedEbirthdayEstimator_accuracy_of_sample_ge`,
  `exists_const_cappedBirthdayEstimator_sample_complexity`,
  `exists_const_cappedEbirthdayEstimator_sample_complexity`,
  `isMinimaxAccurateSampleSize_of_sample_ge`,
  `isMinimaxAccurateSampleSizeEReal_of_sample_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2610_28581

variable {α : Type*}

/-! ### Section 4.1.4 & Section 3: Sample complexity of birthday Rényi entropy estimation -/

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h3 := exp_half_le_two
  have h4 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) exp_half_le_two
  rwa [Real.log_exp] at h

private lemma abs_log_le_two_mul_of_abs_sub_one_le {r u : ℝ}
    (hru : |r - 1| ≤ u) (hu : u ≤ 1 / 4) :
    |Real.log r| ≤ 2 * u := by
  have hu0 : 0 ≤ u := (abs_nonneg _).trans hru
  have hr_lo : 1 - u ≤ r := by linarith [(abs_le.mp hru).1]
  have hr_hi : r ≤ 1 + u := by linarith [(abs_le.mp hru).2]
  have hr_pos : 0 < r := by linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
    rw [Real.log_inv] at hinv
    have h1 : r⁻¹ - 1 ≤ 2 * u := by
      have hsub : r⁻¹ - 1 = (1 - r) / r := by field_simp [hr_pos.ne']
      rw [hsub, div_le_iff₀ hr_pos]
      nlinarith
    linarith
  · have hlog := Real.log_le_sub_one_of_pos hr_pos
    linarith

/-- Verification of `\label{eq:norm_estimation}`: for $2 \le d \le n$ and $\varepsilon \le 1$,
relative root accuracy $|\widehat{C}_d(X)^{1/d} - m| \le \frac{\varepsilon}{4} m$ implies
$\widehat{C}_d(X) > 0$ and $|\widehat{H}_d(X) - H_d(p)| \le \varepsilon$. -/
theorem collisionCount_pos_and_abs_birthdayEstimator_sub_renyiEntropy_le [DecidableEq α] [Fintype α]
    {n d : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hdn : d ≤ n) (hε1 : ε ≤ 1) (p : PMF α)
    {X : Fin n → α}
    (hdev : |(sampleCollisionCount d X) ^ (1 / (d : ℝ)) - expectedCollisionRoot n d p| ≤
      (ε / 4) * expectedCollisionRoot n d p) :
    0 < sampleCollisionCount d X ∧ |birthdayEstimator d X - renyiEntropy d p| ≤ ε := by
  set m : ℝ := expectedCollisionRoot n d p
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_pos : 0 < m := expectedCollisionRoot_pos hdn p
  have hroot_pos : 0 < (sampleCollisionCount d X) ^ (1 / (d : ℝ)) := by
    have := (abs_le.mp hdev).1
    nlinarith
  have hC_pos : 0 < sampleCollisionCount d X := by
    rcases (sampleCollisionCount_nonneg d X).eq_or_lt with h0 | hpos
    · exfalso
      rw [← h0, Real.zero_rpow (one_div_ne_zero hd_pos.ne')] at hroot_pos
      exact lt_irrefl 0 hroot_pos
    · exact hpos
  refine ⟨hC_pos, ?_⟩
  rw [abs_birthdayEstimator_sub_renyiEntropy hd hdn p hC_pos]
  set r : ℝ := (sampleCollisionCount d X) ^ (1 / (d : ℝ)) / m
  have hr1 : |r - 1| ≤ ε / 4 := by
    have h1 : r - 1 = ((sampleCollisionCount d X) ^ (1 / (d : ℝ)) - m) / m := by
      dsimp only [r]; rw [sub_div, div_self hm_pos.ne']
    rw [h1, abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
    exact hdev
  have hlog_r : |Real.log r| ≤ ε / 2 := by
    have := abs_log_le_two_mul_of_abs_sub_one_le hr1 (by linarith)
    linarith
  have hcoef_le : (d : ℝ) / ((d : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  calc ((d : ℝ) / ((d : ℝ) - 1)) * |Real.log r|
      ≤ 2 * (ε / 2) :=
        mul_le_mul hcoef_le hlog_r (abs_nonneg _) zero_le_two
    _ = ε := by ring

/-- Explicit absolute sample-size constant $C = 8192$ for the birthday Rényi entropy estimator. -/
def birthdaySampleConst : ℝ := 8192

/-- Definitional unfolding of `birthdaySampleConst`. -/
lemma birthdaySampleConst_def : birthdaySampleConst = 8192 := by rfl

/-- The constant `birthdaySampleConst` is strictly positive. -/
lemma birthdaySampleConst_pos : 0 < birthdaySampleConst := by
  norm_num [birthdaySampleConst_def]

/-- **Sample complexity of the birthday Rényi entropy estimator**: for any distribution
`p : PMF α`, integer order $d \ge 2$, accuracy $\varepsilon \in (0, 1]$, confidence parameter
$\delta \in (0, 1 / 2]$, and sample size
$n \ge C \|p\|_d^{-1} (d / \varepsilon + \log(1 / \delta) / \varepsilon^2)$ with
$C = \mathrm{birthdaySampleConst}$, the birthday estimator $\widehat{H}_d(X)$ satisfies
$\widehat{C}_d(X) > 0$ and $|\widehat{H}_d(X) - H_d(p)| \le \varepsilon$ with probability at least
$1 - \delta$. -/
theorem birthdayEstimator_accuracy_of_sample_ge [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n d : ℕ} {ε δ : ℝ}
    (hd : 2 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (p : PMF α)
    (hn : birthdaySampleConst * (collisionNorm d p)⁻¹ *
      ((d : ℝ) / ε + Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ)) :
    1 - δ ≤ (sampleMeasure n p).real
      {X : Fin n → α | 0 < sampleCollisionCount d X ∧
        |birthdayEstimator d X - renyiEntropy d p| ≤ ε} := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_pos : 0 < collisionNorm d p := collisionNorm_pos d p
  have hnorm_le : collisionNorm d p ≤ 1 := collisionNorm_le_one hd1 p
  have hinv_ge_one : 1 ≤ (collisionNorm d p)⁻¹ := (one_le_inv₀ hnorm_pos).mpr hnorm_le
  have hinv_δ_ge : 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hlog_δ_pos : 0 < Real.log (1 / δ) := Real.log_pos (by linarith)
  have hd_le_div : (d : ℝ) ≤ (d : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  have hdn : d ≤ n := by
    have h1 : (d : ℝ) ≤ birthdaySampleConst * (collisionNorm d p)⁻¹ *
        ((d : ℝ) / ε + Real.log (1 / δ) / ε ^ 2) := by
      rw [birthdaySampleConst_def]
      have hterm_nn : 0 ≤ Real.log (1 / δ) / ε ^ 2 := by positivity
      have hsum_ge : (d : ℝ) ≤ (d : ℝ) / ε + Real.log (1 / δ) / ε ^ 2 := by linarith
      have hprod_ge : 1 ≤ (8192 : ℝ) * (collisionNorm d p)⁻¹ := by linarith
      nlinarith
    exact_mod_cast h1.trans hn
  set m : ℝ := expectedCollisionRoot n d p
  have hm_ge : birthdaySampleConst * (1 / ε + Real.log (1 / δ) / ((d : ℝ) * ε ^ 2)) ≤ m := by
    refine le_trans ?_ (div_mul_collisionNorm_le_expectedCollisionRoot hd1 hdn p)
    have hmul := mul_le_mul_of_nonneg_right hn (div_nonneg hnorm_pos.le hd_pos.le)
    have hrhs : (n : ℝ) * (collisionNorm d p / (d : ℝ)) =
        ((n : ℝ) / (d : ℝ)) * collisionNorm d p := by ring
    rw [hrhs] at hmul
    refine le_trans ?_ hmul
    apply le_of_eq
    field_simp [hnorm_pos.ne', hd_pos.ne', hε0.ne']
  set t : ℝ := Real.log (2 / δ)
  have h2_div_δ : 4 ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  have ht_le : t ≤ 2 * Real.log (1 / δ) := by
    have hsq : 2 / δ ≤ (1 / δ) ^ 2 := by
      have h1 : 2 / δ = 2 * (1 / δ) := by ring
      have h2 : (1 / δ) ^ 2 = (1 / δ) * (1 / δ) := sq (1 / δ)
      nlinarith
    have hlog := Real.log_le_log (by positivity) hsq
    rwa [Real.log_pow, Nat.cast_two] at hlog
  have hm_ge_eps : 8192 / ε ≤ m := by
    have hterm_nn : 0 ≤ Real.log (1 / δ) / ((d : ℝ) * ε ^ 2) := by positivity
    have hm1 := hm_ge
    rw [birthdaySampleConst_def] at hm1
    have h8 : 8192 / ε = 8192 * (1 / ε) := by ring
    linarith
  have hm_eps : 8192 ≤ ε * m := by
    have := (div_le_iff₀ hε0).mp hm_ge_eps
    linarith
  have hm_ge_8192 : 8192 ≤ m := by nlinarith
  have hm_pos : 0 < m := by linarith
  have ht_div_le : t / (d : ℝ) ≤ (ε ^ 2 / 4096) * m := by
    have h1 : 8192 * (Real.log (1 / δ) / ((d : ℝ) * ε ^ 2)) ≤ m := by
      have hm1 := hm_ge
      rw [birthdaySampleConst_def] at hm1
      have : (0 : ℝ) ≤ 1 / ε := by positivity
      linarith
    have h2 : t / ((d : ℝ) * ε ^ 2) ≤ m / 4096 := by
      have hdiv : t / ((d : ℝ) * ε ^ 2) ≤ 2 * (Real.log (1 / δ) / ((d : ℝ) * ε ^ 2)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right ht_le (by positivity)
      linarith
    rw [← div_div, div_le_iff₀ (sq_pos_of_pos hε0)] at h2
    linarith
  set R : ℝ := 4 + 2 * Real.exp 1 +
    √(8 * Real.exp 1 * (m + 4) * t / (d : ℝ)) + 2 * Real.exp 1 * t / (d : ℝ)
  have hR_le : R ≤ (ε / 4) * m := by
    have he4 : Real.exp 1 ≤ 4 := exp_one_le_four
    have hpart1 : 4 + 2 * Real.exp 1 ≤ (ε / 16) * m := by linarith
    have hpart3 : 2 * Real.exp 1 * t / (d : ℝ) ≤ (ε / 16) * m := by
      have h1 : 2 * Real.exp 1 * t / (d : ℝ) = (2 * Real.exp 1) * (t / (d : ℝ)) :=
        mul_div_assoc _ _ _
      have h2 : (2 * Real.exp 1) * (t / (d : ℝ)) ≤ 8 * ((ε ^ 2 / 4096) * m) := by
        nlinarith [div_nonneg ht_pos.le hd_pos.le]
      have h3 : ε ^ 2 * m ≤ ε * m :=
        mul_le_mul_of_nonneg_right (by nlinarith) hm_pos.le
      linarith
    have hpart2 : √(8 * Real.exp 1 * (m + 4) * t / (d : ℝ)) ≤ (ε / 8) * m := by
      rw [Real.sqrt_le_left (by positivity)]
      have h1 : 8 * Real.exp 1 * (m + 4) * t / (d : ℝ) =
          (8 * Real.exp 1 * (m + 4)) * (t / (d : ℝ)) := mul_div_assoc _ _ _
      have h2 : 8 * Real.exp 1 * (m + 4) ≤ 64 * m := by nlinarith
      have h3 : (8 * Real.exp 1 * (m + 4)) * (t / (d : ℝ)) ≤
          (64 * m) * ((ε ^ 2 / 4096) * m) :=
        mul_le_mul h2 ht_div_le (by positivity) (by positivity)
      linarith
    dsimp only [R]; linarith
  have hgood_sub : {X : Fin n → α |
      |(sampleCollisionCount d X) ^ (1 / (d : ℝ)) - m| ≤ R} ⊆
      {X : Fin n → α | 0 < sampleCollisionCount d X ∧
        |birthdayEstimator d X - renyiEntropy d p| ≤ ε} := fun X hX ↦ by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    exact collisionCount_pos_and_abs_birthdayEstimator_sub_renyiEntropy_le hd hdn hε1 p
      (hX.trans hR_le)
  have htail := measureReal_abs_sampleCollisionCount_rpow_sub_gt_le (n := n) hd p ht_pos
  have hexp_t : 2 * Real.exp (-t) = δ := by
    dsimp only [t]
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hδ0.ne']
  rw [hexp_t] at htail
  have hcompl : {X : Fin n → α | R < |(sampleCollisionCount d X) ^ (1 / (d : ℝ)) - m|} =
      {X : Fin n → α | |(sampleCollisionCount d X) ^ (1 / (d : ℝ)) - m| ≤ R}ᶜ := by
    ext X; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete] at htail
  have hgood_prob : 1 - δ ≤ (sampleMeasure n p).real
      {X : Fin n → α | |(sampleCollisionCount d X) ^ (1 / (d : ℝ)) - m| ≤ R} := by linarith
  exact hgood_prob.trans (measureReal_mono hgood_sub)

/-- Extended-real (`EReal`-valued) version of `birthdayEstimator_accuracy_of_sample_ge`:
for $n \ge C \|p\|_d^{-1} (d / \varepsilon + \log(1 / \delta) / \varepsilon^2)$, the estimator
`ebirthdayEstimator d X` takes a finite real value $y$ with $|y - H_d(p)| \le \varepsilon$ with
probability at least $1 - \delta$. -/
theorem ebirthdayEstimator_accuracy_of_sample_ge [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n d : ℕ} {ε δ : ℝ}
    (hd : 2 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (p : PMF α)
    (hn : birthdaySampleConst * (collisionNorm d p)⁻¹ *
      ((d : ℝ) / ε + Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ)) :
    1 - δ ≤ (sampleMeasure n p).real
      {X : Fin n → α | ∃ y : ℝ, ebirthdayEstimator d X = (y : EReal) ∧
        |y - renyiEntropy d p| ≤ ε} := by
  refine (birthdayEstimator_accuracy_of_sample_ge hd hε0 hε1 hδ0 hδ1 p hn).trans_eq ?_
  congr 1; ext X
  exact (ebirthdayEstimator_accuracy_iff (d := d) (H := renyiEntropy d p) (ε := ε)).symm

/-- Existential absolute-constant formulation of the birthday Rényi entropy estimator sample
complexity guarantee. -/
theorem exists_const_birthdayEstimator_sample_complexity :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type*) [DecidableEq α] [Fintype α] [MeasurableSpace α]
      [MeasurableSingletonClass α] {n d : ℕ} {ε δ : ℝ},
      2 ≤ d → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 → ∀ p : PMF α,
      C * (collisionNorm d p)⁻¹ * ((d : ℝ) / ε + Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ) →
      1 - δ ≤ (sampleMeasure n p).real
        {X : Fin n → α | 0 < sampleCollisionCount d X ∧
          |birthdayEstimator d X - renyiEntropy d p| ≤ ε} :=
  ⟨birthdaySampleConst, birthdaySampleConst_pos,
    fun _ _ _ _ _ _ _ _ _ hd hε0 hε1 hδ0 hδ1 p hn ↦
      birthdayEstimator_accuracy_of_sample_ge hd hε0 hε1 hδ0 hδ1 p hn⟩

/-- Existential absolute-constant formulation of the extended-real birthday Rényi entropy
estimator sample complexity guarantee. -/
theorem exists_const_ebirthdayEstimator_sample_complexity :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type*) [DecidableEq α] [Fintype α] [MeasurableSpace α]
      [MeasurableSingletonClass α] {n d : ℕ} {ε δ : ℝ},
      2 ≤ d → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 → ∀ p : PMF α,
      C * (collisionNorm d p)⁻¹ * ((d : ℝ) / ε + Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ) →
      1 - δ ≤ (sampleMeasure n p).real
        {X : Fin n → α | ∃ y : ℝ, ebirthdayEstimator d X = (y : EReal) ∧
          |y - renyiEntropy d p| ≤ ε} :=
  ⟨birthdaySampleConst, birthdaySampleConst_pos,
    fun _ _ _ _ _ _ _ _ _ hd hε0 hε1 hδ0 hδ1 p hn ↦
      ebirthdayEstimator_accuracy_of_sample_ge hd hε0 hε1 hδ0 hδ1 p hn⟩

/-- Explicit absolute sample-size constant $C' = 24 \cdot \mathrm{birthdaySampleConst} = 196608$
for the order-capped birthday Rényi entropy estimator. -/
def cappedBirthdaySampleConst : ℝ := 24 * birthdaySampleConst

/-- Definitional unfolding of `cappedBirthdaySampleConst`. -/
lemma cappedBirthdaySampleConst_def : cappedBirthdaySampleConst = 24 * birthdaySampleConst := by rfl

/-- The constant `cappedBirthdaySampleConst` is strictly positive. -/
lemma cappedBirthdaySampleConst_pos : 0 < cappedBirthdaySampleConst := by
  norm_num [cappedBirthdaySampleConst_def, birthdaySampleConst_def]

/-- **Sample complexity of the order-capped birthday Rényi entropy estimator**: for any alphabet
$\alpha$ with $|\alpha| \le k$ ($k \ge 2$), integer order $d \ge 2$, accuracy
$\varepsilon \in (0, 1]$, confidence parameter $\delta \in (0, 1 / 2]$, distribution `p : PMF α`,
and sample size
$n \ge C' K (\min(d, \varepsilon^{-1} \log K) / \varepsilon + \log(1 / \delta) / \varepsilon^2)$
with $K = k^{1 - 1 / d}$ and $d' = \min(d, \lceil 1 + 2 \log k / \varepsilon \rceil)$, the capped
birthday estimator $\widehat{H}_{d'}(X)$ satisfies $\widehat{C}_{d'}(X) > 0$ and
$|\widehat{H}_{d'}(X) - H_d(p)| \le \varepsilon$ with probability at least $1 - \delta$. -/
theorem cappedBirthdayEstimator_accuracy_of_sample_ge [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {k n d : ℕ} {ε δ : ℝ}
    (hcard : Fintype.card α ≤ k) (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (p : PMF α)
    (hn : cappedBirthdaySampleConst * alphabetScale k d *
      (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
        Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ)) :
    1 - δ ≤ (sampleMeasure n p).real
      {X : Fin n → α | 0 < sampleCollisionCount (cappedOrder k d ε) X ∧
        |birthdayEstimator (cappedOrder k d ε) X - renyiEntropy d p| ≤ ε} := by
  set d' : ℕ := cappedOrder k d ε
  set K : ℝ := alphabetScale k d
  have hd'2 : 2 ≤ d' := two_le_cappedOrder hk hd hε0
  have hd'1 : 1 ≤ d' := by omega
  have hd1 : 1 ≤ d := by omega
  have hk1 : 1 ≤ k := by omega
  have hd'd : d' ≤ d := cappedOrder_le_left k d ε
  have hK_pos : 0 < K := alphabetScale_pos hk1 d
  have hinv_le_K : (collisionNorm d' p)⁻¹ ≤ K := by
    refine (inv_collisionNorm_le_alphabetScale hd'1 p).trans ?_
    exact (alphabetScale_mono_left hcard hd'1).trans (alphabetScale_mono_right hk1 hd'1 hd'd)
  have hd'_le_min : (d' : ℝ) ≤ 12 * min (d : ℝ) (ε⁻¹ * Real.log K) := by
    rw [mul_min_of_nonneg _ _ (by norm_num), le_min_iff]
    refine ⟨?_, ?_⟩
    · have : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd'd
      linarith
    · have hcap_right : d' ≤ ⌈1 + 2 * Real.log (k : ℝ) / ε⌉₊ := cappedOrder_le_right k d ε
      have hlog2_le : Real.log 2 ≤ Real.log (k : ℝ) :=
        Real.log_le_log zero_lt_two (by exact_mod_cast hk)
      have hhalf_le : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := half_le_log_two.trans hlog2_le
      have hceil_le : (⌈1 + 2 * Real.log (k : ℝ) / ε⌉₊ : ℝ) ≤
          2 + 2 * Real.log (k : ℝ) / ε := by
        have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 + 2 * Real.log (k : ℝ) / ε)).le
        linarith
      have hd'_real : (d' : ℝ) ≤ 2 + 2 * Real.log (k : ℝ) / ε :=
        (by exact_mod_cast hcap_right : (d' : ℝ) ≤ _).trans hceil_le
      have h1_le_div : 1 ≤ 2 * Real.log (k : ℝ) / ε := by
        rw [le_div_iff₀ hε0]; linarith
      have hlog_K : Real.log (k : ℝ) ≤ 2 * Real.log K :=
        log_le_two_mul_log_alphabetScale hk1 hd
      have hdiv_K : Real.log (k : ℝ) / ε ≤ 2 * (ε⁻¹ * Real.log K) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_K (inv_nonneg.mpr hε0.le)
        rw [div_eq_inv_mul]
        linarith
      have h2div : 2 * Real.log (k : ℝ) / ε = 2 * (Real.log (k : ℝ) / ε) :=
        mul_div_assoc _ _ _
      linarith
  have hn_d' : birthdaySampleConst * (collisionNorm d' p)⁻¹ *
      ((d' : ℝ) / (ε / 2) + Real.log (1 / δ) / (ε / 2) ^ 2) ≤ (n : ℝ) := by
    refine le_trans ?_ hn
    rw [cappedBirthdaySampleConst_def]
    have hlog_δ_nn : 0 ≤ Real.log (1 / δ) :=
      (Real.log_pos (by rw [one_lt_div hδ0]; linarith)).le
    have hmin_nn : 0 ≤ min (d : ℝ) (ε⁻¹ * Real.log K) := by
      refine le_min (by positivity) (mul_nonneg (by positivity) ?_)
      have : 1 ≤ K := one_le_alphabetScale hk1 hd1
      exact Real.log_nonneg this
    have hbracket : (d' : ℝ) / (ε / 2) + Real.log (1 / δ) / (ε / 2) ^ 2 ≤
        24 * (min (d : ℝ) (ε⁻¹ * Real.log K) / ε + Real.log (1 / δ) / ε ^ 2) := by
      have h1 : (d' : ℝ) / (ε / 2) = 2 * ((d' : ℝ) / ε) := by ring
      have h2 : Real.log (1 / δ) / (ε / 2) ^ 2 = 4 * (Real.log (1 / δ) / ε ^ 2) := by ring
      have h3 : (d' : ℝ) / ε ≤ 12 * (min (d : ℝ) (ε⁻¹ * Real.log K) / ε) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hd'_le_min hε0.le
      have h4 : 0 ≤ Real.log (1 / δ) / ε ^ 2 := by positivity
      linarith
    have hC_pos : 0 ≤ birthdaySampleConst := birthdaySampleConst_pos.le
    calc birthdaySampleConst * (collisionNorm d' p)⁻¹ *
          ((d' : ℝ) / (ε / 2) + Real.log (1 / δ) / (ε / 2) ^ 2)
        ≤ birthdaySampleConst * K *
          (24 * (min (d : ℝ) (ε⁻¹ * Real.log K) / ε + Real.log (1 / δ) / ε ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_le_K hC_pos) hbracket
            (by positivity) (by positivity)
      _ = 24 * birthdaySampleConst * K *
          (min (d : ℝ) (ε⁻¹ * Real.log K) / ε + Real.log (1 / δ) / ε ^ 2) := by ring
  have hacc := birthdayEstimator_accuracy_of_sample_ge hd'2 (half_pos hε0)
    (by linarith) hδ0 hδ1 p hn_d'
  refine hacc.trans (measureReal_mono fun X hX ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hX ⊢
  refine ⟨hX.1, ?_⟩
  have hbias_nn : 0 ≤ renyiEntropy d' p - renyiEntropy d p :=
    sub_renyiEntropy_nonneg_of_le hd'2 hd'd p
  have hbias_le : renyiEntropy d' p - renyiEntropy d p ≤ ε / 2 :=
    renyiEntropy_cappedOrder_sub_le_half hcard hk hd hε0 p
  have hbias_abs : |renyiEntropy d' p - renyiEntropy d p| ≤ ε / 2 := by
    rw [abs_of_nonneg hbias_nn]
    exact hbias_le
  have hsplit : birthdayEstimator d' X - renyiEntropy d p =
      (birthdayEstimator d' X - renyiEntropy d' p) + (renyiEntropy d' p - renyiEntropy d p) := by
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith [hX.2, hbias_abs])

/-- Extended-real (`EReal`-valued) version of `cappedBirthdayEstimator_accuracy_of_sample_ge`. -/
theorem cappedEbirthdayEstimator_accuracy_of_sample_ge [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {k n d : ℕ} {ε δ : ℝ}
    (hcard : Fintype.card α ≤ k) (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (p : PMF α)
    (hn : cappedBirthdaySampleConst * alphabetScale k d *
      (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
        Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ)) :
    1 - δ ≤ (sampleMeasure n p).real
      {X : Fin n → α | ∃ y : ℝ, ebirthdayEstimator (cappedOrder k d ε) X = (y : EReal) ∧
        |y - renyiEntropy d p| ≤ ε} := by
  refine (cappedBirthdayEstimator_accuracy_of_sample_ge hcard hk hd hε0 hε1 hδ0 hδ1 p hn).trans_eq
    ?_
  congr 1; ext X
  exact (ebirthdayEstimator_accuracy_iff (d := cappedOrder k d ε)
    (H := renyiEntropy d p) (ε := ε)).symm

/-- Existential absolute-constant formulation of the order-capped birthday Rényi entropy estimator
sample complexity guarantee. -/
theorem exists_const_cappedBirthdayEstimator_sample_complexity :
    ∃ C > (0 : ℝ), ∀ (α : Type*) [DecidableEq α] [Fintype α] [MeasurableSpace α]
      [MeasurableSingletonClass α] {k n d : ℕ} {ε δ : ℝ},
      Fintype.card α ≤ k → 2 ≤ k → 2 ≤ d → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
      ∀ p : PMF α,
      C * alphabetScale k d *
        (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
          Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ) →
      1 - δ ≤ (sampleMeasure n p).real
        {X : Fin n → α | 0 < sampleCollisionCount (cappedOrder k d ε) X ∧
          |birthdayEstimator (cappedOrder k d ε) X - renyiEntropy d p| ≤ ε} :=
  ⟨cappedBirthdaySampleConst, cappedBirthdaySampleConst_pos,
    fun _ _ _ _ _ _ _ _ _ _ hcard hk hd hε0 hε1 hδ0 hδ1 p hn ↦
      cappedBirthdayEstimator_accuracy_of_sample_ge hcard hk hd hε0 hε1 hδ0 hδ1 p hn⟩

/-- Existential absolute-constant formulation of the extended-real order-capped birthday Rényi
entropy estimator sample complexity guarantee. -/
theorem exists_const_cappedEbirthdayEstimator_sample_complexity :
    ∃ C > (0 : ℝ), ∀ (α : Type*) [DecidableEq α] [Fintype α] [MeasurableSpace α]
      [MeasurableSingletonClass α] {k n d : ℕ} {ε δ : ℝ},
      Fintype.card α ≤ k → 2 ≤ k → 2 ≤ d → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
      ∀ p : PMF α,
      C * alphabetScale k d *
        (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
          Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ) →
      1 - δ ≤ (sampleMeasure n p).real
        {X : Fin n → α | ∃ y : ℝ, ebirthdayEstimator (cappedOrder k d ε) X = (y : EReal) ∧
          |y - renyiEntropy d p| ≤ ε} :=
  ⟨cappedBirthdaySampleConst, cappedBirthdaySampleConst_pos,
    fun _ _ _ _ _ _ _ _ _ _ hcard hk hd hε0 hε1 hδ0 hδ1 p hn ↦
      cappedEbirthdayEstimator_accuracy_of_sample_ge hcard hk hd hε0 hε1 hδ0 hδ1 p hn⟩

/-- Whenever $n \ge C' K (\min(d, \varepsilon^{-1} \log K) / \varepsilon +
\log(1 / \delta) / \varepsilon^2)$, the sample size $n$ is minimax $(\varepsilon, \delta)$-accurate
for order-$d$ Rényi entropy over $k$ symbols, witnessed by the birthday estimator at capped order
$d' = \min(d, \lceil 1 + 2 \log k / \varepsilon \rceil)$. -/
theorem isMinimaxAccurateSampleSize_of_sample_ge {k n d : ℕ} {ε δ : ℝ}
    (hk : 2 ≤ k) (hd : 2 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hn : cappedBirthdaySampleConst * alphabetScale k d *
      (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
        Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ)) :
    IsMinimaxAccurateSampleSize k d ε δ n := by
  rw [isMinimaxAccurateSampleSize_def]
  refine ⟨birthdayEstimator (cappedOrder k d ε), Measurable.of_discrete, fun p ↦ ?_⟩
  have hacc := cappedBirthdayEstimator_accuracy_of_sample_ge
    (by simp : Fintype.card (Fin k) ≤ k) hk hd hε0 hε1 hδ0 hδ1 p hn
  exact hacc.trans (measureReal_mono fun _ hX ↦ hX.2)

/-- `EReal`-valued minimax $(\varepsilon, \delta)$-accuracy witnessed directly by
`ebirthdayEstimator (cappedOrder k d ε)`. -/
theorem isMinimaxAccurateSampleSizeEReal_of_sample_ge {k n d : ℕ} {ε δ : ℝ}
    (hk : 2 ≤ k) (hd : 2 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hn : cappedBirthdaySampleConst * alphabetScale k d *
      (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
        Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ)) :
    IsMinimaxAccurateSampleSizeEReal k d ε δ n := by
  rw [isMinimaxAccurateSampleSizeEReal_def]
  exact ⟨ebirthdayEstimator (cappedOrder k d ε), Measurable.of_discrete, fun p ↦
    cappedEbirthdayEstimator_accuracy_of_sample_ge
      (by simp : Fintype.card (Fin k) ≤ k) hk hd hε0 hε1 hδ0 hδ1 p hn⟩

end Papers.arxiv_2610_28581

end
