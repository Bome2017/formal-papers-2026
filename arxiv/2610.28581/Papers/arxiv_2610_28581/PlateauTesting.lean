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

public import Papers.arxiv_2610_28581.SpikedPlateau

import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Distinguishing a Hidden Spike on a Plateau

Formalization of Section 3 (Theorem 5) and the end of Section 4.2
(`\label{eq:plateau_sample_lower}` and the converse Chernoff union-bound test) of Maciej Skórski,
*Birthday Estimators Are Uniformly Optimal for Rényi Entropy* (`arXiv:2610.28581v1`).

## Main declarations

- `Papers.arxiv_2610_28581.plateau_testing_sample_lower_bound_event` and
  `Papers.arxiv_2610_28581.plateau_testing_sample_lower_bound`: necessary sample size
  $n \ge \frac{1}{16} \frac{K}{\eta^2} (\log |S| + \log(1 / \delta))$ for any $\delta$-test
  between $P = p_0^{\otimes n}$ and $Q = \frac{1}{|S|} \sum_{j \in S} p_j^{\otimes n}$.
- `Papers.arxiv_2610_28581.plateauMaxCountTest`,
  `Papers.arxiv_2610_28581.plateauMaxCountTest_eq_ite_sup'`,
  `Papers.arxiv_2610_28581.sampleMeasure_real_symbolCount_ge_le_exp`,
  `Papers.arxiv_2610_28581.sampleMeasure_real_symbolCount_le_le_exp`,
  `Papers.arxiv_2610_28581.plateau_testing_typeI_error_le`,
  `Papers.arxiv_2610_28581.plateau_testing_typeII_error_spikedPlateau_le`,
  `Papers.arxiv_2610_28581.plateau_testing_typeII_error_le`, and
  `Papers.arxiv_2610_28581.plateau_testing_sample_upper_bound`: matching converse via the
  maximum plateau symbol count test $\phi = \mathbf{1}\{\max_{j \in S} N_j \ge n(1 + \eta/2)/K\}$.
- `Papers.arxiv_2610_28581.IsPlateauTestingSampleSize`,
  `Papers.arxiv_2610_28581.minPlateauTestingSampleSize`,
  `Papers.arxiv_2610_28581.minPlateauTestingSampleSize_bounds`, and
  `Papers.arxiv_2610_28581.exists_consts_minPlateauTestingSampleSize_bounds`: two-sided minimax
  sample complexity rate $n_{\mathrm{test}}^* \asymp \frac{K}{\eta^2}(\log |S| + \log(1/\delta))$
  for distinguishing a hidden spike on a plateau.

## Source correspondence

In `main.tex`:
- Section 3, Theorem 5 (`\label{thm:plateau_testing}`, lines 274–289) and Section 4.2,
  `\label{eq:plateau_sample_lower}` and converse proof (lines 590–618):
  `plateau_testing_sample_lower_bound_event`, `plateau_testing_sample_lower_bound`,
  `plateauMaxCountTest`, `plateauMaxCountTest_eq_ite_sup'`,
  `sampleMeasure_real_symbolCount_ge_le_exp`, `sampleMeasure_real_symbolCount_le_le_exp`,
  `plateau_testing_typeI_error_le`, `plateau_testing_typeII_error_spikedPlateau_le`,
  `plateau_testing_typeII_error_le`, `plateau_testing_sample_upper_bound`,
  `IsPlateauTestingSampleSize`, `minPlateauTestingSampleSize`,
  `minPlateauTestingSampleSize_bounds`, `exists_consts_minPlateauTestingSampleSize_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_28581

/-! ### Section 3 & Section 4.2: Distinguishing a hidden spike (Theorem 5) -/

private lemma exp_one_eighth_lt_two : Real.exp (1 / 8 : ℝ) < 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Real.exp (1 / 2 : ℝ))
    have hcancel : Real.exp (-1 / 2 : ℝ) * (2 * Real.exp (1 / 2 : ℝ)) = 2 := by
      rw [mul_left_comm, ← Real.exp_add]; norm_num
    linarith
  exact (Real.exp_lt_exp.mpr (by norm_num : (1 / 8 : ℝ) < 1 / 2)).trans_le h2

private lemma log_two_le_div_three_log_inv_of_le_one_eighth {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 8) :
    Real.log 2 ≤ (1 / 3 : ℝ) * Real.log (1 / δ) := by
  have h8 : (8 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hlog8 : Real.log 8 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h8
  have h8_eq : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

/-- **Hidden-spike testing sample-complexity lower bound (event form)**: for $4 \le K$,
$1 \le |S| \le K / 2$, $|S| < k$, $0 < \eta \le K - |S|$, and $0 < \delta \le 1 / 8$, if an event
$T$ satisfies $P(T^c) \le \delta$ and $Q(T^c) \ge 1 - \delta$, then
$n \ge \frac{1}{16} \frac{K}{\eta^2} (\log |S| + \log(1 / \delta))$. -/
theorem plateau_testing_sample_lower_bound_event {k n : ℕ} {S : Finset (Fin k)} {K η δ : ℝ}
    (hK : 4 ≤ K) (hS : 1 ≤ S.card) (hSK : (S.card : ℝ) ≤ K / 2) (hSk : S.card < k)
    (hη0 : 0 < η) (hη : η ≤ K - (S.card : ℝ)) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    {T : Set (Fin n → Fin k)}
    (hPT : (plateauNullMeasure n S K (by linarith) (by linarith) hSk).real Tᶜ ≤ δ)
    (hQT : 1 - δ ≤ (spikedMixtureMeasure n S K η (by linarith) hSk hη0.le hη).real Tᶜ) :
    (1 / 16 : ℝ) * (K / η ^ 2) * (Real.log (S.card : ℝ) + Real.log (1 / δ)) ≤ (n : ℝ) := by
  have hK0 : 0 < K := by linarith
  have hSK_lt : (S.card : ℝ) < K := by linarith
  let _ : IsProbabilityMeasure (spikedMixtureMeasure n S K η hK0 hSk hη0.le hη) :=
    isProbabilityMeasure_spikedMixtureMeasure n S K η hK0 hS hSk hη0.le hη
  have htest := chiSq_testing_bound_event_of_finite
    (plateauNullMeasure_singleton_ne_zero n S K hK0 hSK_lt hSk) hδ0 (by linarith) hPT hQT
  have hchi_le := one_add_chiSqDiv_spikedMixtureMeasure_le n S K η hK0 hS hSK hSk hη0.le hη
  have h12d : 1 / (2 * δ) ≤ (1 - δ) ^ 2 / δ := by
    have h78 : (1 / 2 : ℝ) ≤ (1 - δ) ^ 2 := by
      have : (7 / 8 : ℝ) ^ 2 ≤ (1 - δ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      linarith
    rw [show 1 / (2 * δ) = (1 / 2) / δ by ring]
    exact div_le_div_of_nonneg_right h78 hδ0.le
  have hlow_up : 1 / (2 * δ) ≤
      Real.exp (2 * (n : ℝ) * η ^ 2 / K ^ 2) *
        (1 + (Real.exp ((n : ℝ) * η ^ 2 / K) - 1) / (S.card : ℝ)) :=
    (h12d.trans htest).trans hchi_le
  set z : ℝ := (n : ℝ) * η ^ 2 / K
  have hz_nn : 0 ≤ z := by positivity
  have hr1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hr0 : (0 : ℝ) < (S.card : ℝ) := by linarith
  have h2zK : 2 * (n : ℝ) * η ^ 2 / K ^ 2 = 2 * z / K := by dsimp [z]; field_simp [hK0.ne']
  rw [h2zK] at hlow_up
  have hexp1 : 0 ≤ Real.exp z - 1 := sub_nonneg.mpr (Real.one_le_exp hz_nn)
  have hbrack_nn : 0 ≤ 1 + (Real.exp z - 1) / (S.card : ℝ) := by positivity
  have hz_conf : (1 / 8 : ℝ) * Real.log (1 / δ) ≤ z := by
    have hbrack_le : 1 + (Real.exp z - 1) / (S.card : ℝ) ≤ Real.exp z := by
      linarith [div_le_self hexp1 hr1]
    have h2zK_le : 2 * z / K ≤ z / 2 := by
      rw [div_le_div_iff₀ hK0 (by norm_num)]; nlinarith
    have hprod_le : Real.exp (2 * z / K) * (1 + (Real.exp z - 1) / (S.card : ℝ)) ≤
        Real.exp ((3 / 2 : ℝ) * z) := by
      calc
        Real.exp (2 * z / K) * (1 + (Real.exp z - 1) / (S.card : ℝ))
          ≤ Real.exp (z / 2) * Real.exp z :=
            mul_le_mul (Real.exp_le_exp.mpr h2zK_le) hbrack_le hbrack_nn (by positivity)
        _ = Real.exp ((3 / 2 : ℝ) * z) := by rw [← Real.exp_add]; congr 1; ring
    have hlog_le : Real.log (1 / (2 * δ)) ≤ (3 / 2 : ℝ) * z := by
      rw [← Real.log_exp ((3 / 2 : ℝ) * z)]
      exact Real.log_le_log (by positivity) (hlow_up.trans hprod_le)
    have hlog_split : Real.log (1 / (2 * δ)) = Real.log (1 / δ) - Real.log 2 := by
      rw [show (1 : ℝ) / (2 * δ) = (1 / δ) / 2 by ring, Real.log_div (by positivity) (by norm_num)]
    have hlog2 := log_two_le_div_three_log_inv_of_le_one_eighth hδ0 hδ
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    linarith
  have hz_search : (1 / 8 : ℝ) * Real.log (S.card : ℝ) ≤ z := by
    by_contra hlt
    push Not at hlt
    have hlog_r_le : Real.log (S.card : ℝ) ≤ (S.card : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hr0]
    have h2zK_le : 2 * z / K ≤ 1 / 8 := by
      rw [div_le_iff₀ hK0]; linarith
    have hlog_r_nn : 0 ≤ Real.log (S.card : ℝ) := Real.log_nonneg hr1
    have hexp_z_le : Real.exp z ≤ (S.card : ℝ) :=
      (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hr0)
    have hbrack_le_two : 1 + (Real.exp z - 1) / (S.card : ℝ) ≤ 2 := by
      have : (Real.exp z - 1) / (S.card : ℝ) ≤ 1 := by rw [div_le_one hr0]; linarith
      linarith
    have hprod_lt_four :
        Real.exp (2 * z / K) * (1 + (Real.exp z - 1) / (S.card : ℝ)) < 4 := by
      have h1 : Real.exp (2 * z / K) * (1 + (Real.exp z - 1) / (S.card : ℝ)) ≤
          Real.exp (1 / 8 : ℝ) * 2 :=
        mul_le_mul (Real.exp_le_exp.mpr h2zK_le) hbrack_le_two hbrack_nn (by positivity)
      linarith [exp_one_eighth_lt_two]
    have hfour_le : (4 : ℝ) ≤ 1 / (2 * δ) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hz_sum : (1 / 16 : ℝ) * (Real.log (S.card : ℝ) + Real.log (1 / δ)) ≤ z := by linarith
  have hmul := mul_le_mul_of_nonneg_left hz_sum (div_nonneg hK0.le (sq_nonneg η))
  have hHz : (K / η ^ 2) * z = (n : ℝ) := by dsimp [z]; field_simp [hK0.ne', hη0.ne']
  linarith

/-- **Hidden-spike testing sample-complexity lower bound (test-function form)**: for $4 \le K$,
$1 \le |S| \le K / 2$, $|S| < k$, $0 < \eta \le K - |S|$, and $0 < \delta \le 1 / 8$, any
$\{0, 1\}$-valued test $\phi$ with $P(\phi = 1) \le \delta$ and $Q(\phi = 0) \le \delta$ requires
$n \ge \frac{1}{16} \frac{K}{\eta^2} (\log |S| + \log(1 / \delta))$. -/
theorem plateau_testing_sample_lower_bound {k n : ℕ} {S : Finset (Fin k)} {K η δ : ℝ}
    (hK : 4 ≤ K) (hS : 1 ≤ S.card) (hSK : (S.card : ℝ) ≤ K / 2) (hSk : S.card < k)
    (hη0 : 0 < η) (hη : η ≤ K - (S.card : ℝ)) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    {φ : (Fin n → Fin k) → ℝ} (hφ : ∀ X, φ X = 0 ∨ φ X = 1)
    (hPφ : (plateauNullMeasure n S K (by linarith) (by linarith) hSk).real {X | φ X = 1} ≤ δ)
    (hQφ : (spikedMixtureMeasure n S K η (by linarith) hSk hη0.le hη).real {X | φ X = 0} ≤ δ) :
    (1 / 16 : ℝ) * (K / η ^ 2) * (Real.log (S.card : ℝ) + Real.log (1 / δ)) ≤ (n : ℝ) := by
  have hK0 : 0 < K := by linarith
  let _ : IsProbabilityMeasure (spikedMixtureMeasure n S K η hK0 hSk hη0.le hη) :=
    isProbabilityMeasure_spikedMixtureMeasure n S K η hK0 hS hSk hη0.le hη
  have hcompl : ({X : Fin n → Fin k | φ X = 1}ᶜ : Set (Fin n → Fin k)) = {X | φ X = 0} := by
    ext X; rcases hφ X with h0 | h1
    · simp [h0]
    · simp [h1]
  have hprob := probReal_compl_eq_one_sub
    (μ := spikedMixtureMeasure n S K η hK0 hSk hη0.le hη)
    (s := {X : Fin n → Fin k | φ X = 1}) (MeasurableSet.of_discrete)
  rw [hcompl] at hprob
  exact plateau_testing_sample_lower_bound_event hK hS hSK hSk hη0 hη hδ0 hδ
    (T := {X | φ X = 1}ᶜ) (by simpa only [compl_compl] using hPφ)
    (by rw [compl_compl]; linarith)

/-- Maximum-count threshold test
$\phi(X) = \mathbf{1}\{\exists j \in S,\, N_j(X) \ge n(1+\eta/2)/K\}$ for detecting a hidden spike
on the plateau $S$. -/
def plateauMaxCountTest {k n : ℕ} (S : Finset (Fin k)) (K η : ℝ) (X : Fin n → Fin k) : ℝ :=
  if ∃ j ∈ S, (n : ℝ) * (1 + η / 2) / K ≤ (symbolCount j X : ℝ) then 1 else 0

/-- Definitional unfolding of `plateauMaxCountTest`. -/
lemma plateauMaxCountTest_def {k n : ℕ} (S : Finset (Fin k)) (K η : ℝ) (X : Fin n → Fin k) :
    plateauMaxCountTest S K η X =
      if ∃ j ∈ S, (n : ℝ) * (1 + η / 2) / K ≤ (symbolCount j X : ℝ) then 1 else 0 := by rfl

/-- `plateauMaxCountTest` takes values in $\{0, 1\}$. -/
lemma plateauMaxCountTest_eq_zero_or_one {k n : ℕ} (S : Finset (Fin k)) (K η : ℝ)
    (X : Fin n → Fin k) :
    plateauMaxCountTest S K η X = 0 ∨ plateauMaxCountTest S K η X = 1 := by
  rw [plateauMaxCountTest_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Explicit maximum-over-$S$ form $\phi(X) = \mathbf{1}\{\max_{j \in S} N_j(X) \ge n(1+\eta/2)/K\}$
of `plateauMaxCountTest` for nonempty $S$. -/
theorem plateauMaxCountTest_eq_ite_sup' {k n : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty)
    (K η : ℝ) (X : Fin n → Fin k) :
    plateauMaxCountTest S K η X =
      if (n : ℝ) * (1 + η / 2) / K ≤ S.sup' hS (fun j ↦ (symbolCount j X : ℝ)) then 1
        else 0 := by
  simp only [plateauMaxCountTest_def, Finset.le_sup'_iff]

private def coordSymbolIndicator {k n : ℕ} (j : Fin k) (t : Fin n) (X : Fin n → Fin k) : ℝ :=
  if X t = j then 1 else 0

private lemma sum_coordSymbolIndicator {k n : ℕ} (j : Fin k) (X : Fin n → Fin k) :
    ∑ t ∈ (Finset.univ : Finset (Fin n)), coordSymbolIndicator j t X = (symbolCount j X : ℝ) := by
  rw [symbolCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp [coordSymbolIndicator]; split_ifs <;> simp

private lemma iIndepFun_coordSymbolIndicator {k n : ℕ} (p : PMF (Fin k)) (j : Fin k) :
    iIndepFun (coordSymbolIndicator (n := n) j) (sampleMeasure n p) := by
  rw [sampleMeasure_def]
  exact iIndepFun_pi (X := fun (_ : Fin n) (x : Fin k) ↦ if x = j then (1 : ℝ) else 0)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)

private lemma integral_coordSymbolIndicator {k n : ℕ} (p : PMF (Fin k)) (j : Fin k) (t : Fin n) :
    ∫ X, coordSymbolIndicator j t X ∂(sampleMeasure n p) = (p j).toReal := by
  have heq : coordSymbolIndicator (n := n) j t =
      ({X : Fin n → Fin k | ∀ i ∈ ({t} : Finset (Fin n)), X i = j} :
        Set (Fin n → Fin k)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext X; by_cases h : X t = j <;> simp [coordSymbolIndicator, Set.indicator, h]
  rw [heq, integral_indicator (MeasurableSet.of_discrete), integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul, mul_one,
    sampleMeasure_real_cylinder_const ({t} : Finset (Fin n)) j p, Finset.card_singleton, pow_one]

private lemma sum_integral_coordSymbolIndicator {k n : ℕ} (p : PMF (Fin k)) (j : Fin k) :
    (∑ t ∈ (Finset.univ : Finset (Fin n)),
      ∫ X, coordSymbolIndicator j t X ∂(sampleMeasure n p)) = (n : ℝ) * (p j).toReal := by
  simp_rw [integral_coordSymbolIndicator]; simp

/-- Multiplicative Chernoff upper-tail bound for empirical symbol counts under `sampleMeasure n p`
(`δ ∈ [0, 1]`). -/
theorem sampleMeasure_real_symbolCount_ge_le_exp {k n : ℕ} (p : PMF (Fin k)) (j : Fin k)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (sampleMeasure n p).real {X | (1 + δ) * ((n : ℝ) * (p j).toReal) ≤ (symbolCount j X : ℝ)} ≤
      Real.exp (-((n : ℝ) * (p j).toReal) * δ ^ 2 / 3) := by
  have h :=
    (iIndepFun_coordSymbolIndicator (n := n) p j).measureReal_sum_ge_one_add_mul_le_exp_div_three
      (s := Finset.univ) (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
      (fun t _ ↦ Filter.Eventually.of_forall fun X ↦ by
        dsimp [coordSymbolIndicator]; split_ifs <;> constructor <;> norm_num)
      hδ0 hδ1
  simpa only [sum_integral_coordSymbolIndicator, sum_coordSymbolIndicator] using h

/-- Multiplicative Chernoff lower-tail bound for empirical symbol counts under `sampleMeasure n p`
(`0 ≤ δ`). -/
theorem sampleMeasure_real_symbolCount_le_le_exp {k n : ℕ} (p : PMF (Fin k)) (j : Fin k)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (sampleMeasure n p).real {X | (symbolCount j X : ℝ) ≤ (1 - δ) * ((n : ℝ) * (p j).toReal)} ≤
      Real.exp (-((n : ℝ) * (p j).toReal) * δ ^ 2 / 2) := by
  have h := (iIndepFun_coordSymbolIndicator (n := n) p j).measureReal_sum_le_one_sub_mul_le_exp
    (s := Finset.univ) (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun t _ ↦ Filter.Eventually.of_forall fun X ↦ by
      dsimp [coordSymbolIndicator]; split_ifs <;> constructor <;> norm_num)
    hδ0
  simpa only [sum_integral_coordSymbolIndicator, sum_coordSymbolIndicator] using h

/-- **Type I error bound for `plateauMaxCountTest`**: for $0 \le \eta \le 1$,
$P(\phi = 1) \le |S| \exp(-n \eta^2 / (16 K))$. -/
theorem plateau_testing_typeI_error_le {k n : ℕ} (S : Finset (Fin k)) (K η : ℝ)
    (hK : 0 < K) (hSK : (S.card : ℝ) ≤ K) (hSk : S.card < k) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (plateauNullMeasure n S K hK hSK hSk).real {X | plateauMaxCountTest S K η X = 1} ≤
      (S.card : ℝ) * Real.exp (-(n : ℝ) * η ^ 2 / (16 * K)) := by
  have hset : {X : Fin n → Fin k | plateauMaxCountTest S K η X = 1} =
      ⋃ j ∈ S, {X : Fin n → Fin k | (n : ℝ) * (1 + η / 2) / K ≤ (symbolCount j X : ℝ)} := by
    ext X; simp [plateauMaxCountTest_def]
  rw [hset]
  refine (measureReal_biUnion_finset_le S _).trans ?_
  have hterm : ∀ j ∈ S,
      (plateauNullMeasure n S K hK hSK hSk).real
        {X | (n : ℝ) * (1 + η / 2) / K ≤ (symbolCount j X : ℝ)} ≤
      Real.exp (-(n : ℝ) * η ^ 2 / (16 * K)) := fun j hj ↦ by
    rw [plateauNullMeasure_def]
    have hp0 : (plateauNullPMF S K hK hSK hSk j).toReal = 1 / K :=
      plateauNullPMF_toReal_of_mem S K hK hSK hSk hj
    have hrew : (n : ℝ) * (1 + η / 2) / K =
        (1 + η / 2) * ((n : ℝ) * (plateauNullPMF S K hK hSK hSk j).toReal) := by
      rw [hp0]; ring
    rw [hrew]
    refine (sampleMeasure_real_symbolCount_ge_le_exp (plateauNullPMF S K hK hSK hSk) j
      (by linarith) (by linarith)).trans ?_
    rw [hp0]
    refine Real.exp_le_exp.mpr ?_
    have h12 : -((n : ℝ) * (1 / K)) * (η / 2) ^ 2 / 3 = -((n : ℝ) * η ^ 2 / (12 * K)) := by ring
    have h16 : -(n : ℝ) * η ^ 2 / (16 * K) = -((n : ℝ) * η ^ 2 / (16 * K)) := by ring
    rw [h12, h16]
    exact neg_le_neg
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **Per-spike Type II error bound for `plateauMaxCountTest`**: for $0 \le \eta \le 1$ and
$j \in S$, $p_j^{\otimes n}(\phi = 0) \le \exp(-n \eta^2 / (16 K))$. -/
theorem plateau_testing_typeII_error_spikedPlateau_le {k n : ℕ} (S : Finset (Fin k)) (K η : ℝ)
    (hK : 0 < K) (hSk : S.card < k) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : η ≤ K - (S.card : ℝ)) {j : Fin k} (hj : j ∈ S) :
    (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real
      {X | plateauMaxCountTest S K η X = 0} ≤
      Real.exp (-(n : ℝ) * η ^ 2 / (16 * K)) := by
  have hpj : (spikedPlateauPMF S K η hK hSk hη0 hη j j).toReal = (1 + η) / K :=
    spikedPlateauPMF_toReal_self S K η hK hSk hη0 hη hj
  let δ₂ : ℝ := η / (2 * (1 + η))
  have hδ₂ : 0 ≤ δ₂ := by positivity
  have hthresh : (n : ℝ) * (1 + η / 2) / K =
      (1 - δ₂) * ((n : ℝ) * (spikedPlateauPMF S K η hK hSk hη0 hη j j).toReal) := by
    rw [hpj]; dsimp [δ₂]
    have h1η : (1 + η : ℝ) ≠ 0 := by linarith
    field_simp [hK.ne', h1η]; ring
  have hsub : {X : Fin n → Fin k | plateauMaxCountTest S K η X = 0} ⊆
      {X : Fin n → Fin k |
        (symbolCount j X : ℝ) ≤
          (1 - δ₂) * ((n : ℝ) * (spikedPlateauPMF S K η hK hSk hη0 hη j j).toReal)} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, plateauMaxCountTest_def, ite_eq_right_iff, one_ne_zero,
      imp_false, not_exists, not_and, not_le] at hX
    simp only [Set.mem_ofPred_eq, ← hthresh]
    exact (hX j hj).le
  refine (measureReal_mono hsub).trans ?_
  refine (sampleMeasure_real_symbolCount_le_le_exp
    (spikedPlateauPMF S K η hK hSk hη0 hη j) j hδ₂).trans ?_
  rw [hpj]
  refine Real.exp_le_exp.mpr ?_
  have hrate : (n : ℝ) * η ^ 2 / (16 * K) ≤ ((n : ℝ) * ((1 + η) / K)) * δ₂ ^ 2 / 2 := by
    dsimp [δ₂]
    have h1η : 0 < 1 + η := by linarith
    have halg : ((n : ℝ) * ((1 + η) / K)) * (η / (2 * (1 + η))) ^ 2 / 2 =
        (n : ℝ) * η ^ 2 / (8 * K * (1 + η)) := by
      field_simp [hK.ne', h1η.ne']; ring
    rw [halg]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  rw [show -((n : ℝ) * ((1 + η) / K)) * δ₂ ^ 2 / 2 =
      -(((n : ℝ) * ((1 + η) / K)) * δ₂ ^ 2 / 2) by ring,
    show -(n : ℝ) * η ^ 2 / (16 * K) = -((n : ℝ) * η ^ 2 / (16 * K)) by ring]
  exact neg_le_neg hrate

/-- **Mixture Type II error bound for `plateauMaxCountTest`**: for $1 \le |S|$ and
$0 \le \eta \le 1$, $Q(\phi = 0) \le \exp(-n \eta^2 / (16 K))$. -/
theorem plateau_testing_typeII_error_le {k n : ℕ} (S : Finset (Fin k)) (K η : ℝ)
    (hK : 0 < K) (hS : 1 ≤ S.card) (hSk : S.card < k) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : η ≤ K - (S.card : ℝ)) :
    (spikedMixtureMeasure n S K η hK hSk hη0 hη).real
      {X | plateauMaxCountTest S K η X = 0} ≤
      Real.exp (-(n : ℝ) * η ^ 2 / (16 * K)) := by
  rw [spikedMixtureMeasure_real_apply]
  have hr_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ j ∈ S,
      (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real
        {X | plateauMaxCountTest S K η X = 0} ≤
      (S.card : ℝ) * Real.exp (-(n : ℝ) * η ^ 2 / (16 * K)) := by
    refine (Finset.sum_le_sum fun j hj ↦
      plateau_testing_typeII_error_spikedPlateau_le S K η hK hSk hη0 hη1 hη hj).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  calc
    (1 / (S.card : ℝ)) * ∑ j ∈ S,
        (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real
          {X | plateauMaxCountTest S K η X = 0}
      ≤ (1 / (S.card : ℝ)) * ((S.card : ℝ) * Real.exp (-(n : ℝ) * η ^ 2 / (16 * K))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.exp (-(n : ℝ) * η ^ 2 / (16 * K)) := by field_simp [hr_pos.ne']

/-- **Hidden-spike testing sample-complexity upper bound**: for $0 < K$, $1 \le |S|$, $|S| < k$,
$0 < \eta \le 1$, $\eta \le K - |S|$, and $0 < \delta$, whenever
$n \ge 16 \frac{K}{\eta^2} (\log |S| + \log(1 / \delta))$, the maximum-count test
`plateauMaxCountTest S K η` achieves both $P(\phi = 1) \le \delta$ and $Q(\phi = 0) \le \delta$. -/
theorem plateau_testing_sample_upper_bound {k n : ℕ} {S : Finset (Fin k)} {K η δ : ℝ}
    (hK : 0 < K) (hS : 1 ≤ S.card) (hSk : S.card < k) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hη : η ≤ K - (S.card : ℝ)) (hδ0 : 0 < δ)
    (hn : 16 * (K / η ^ 2) * (Real.log (S.card : ℝ) + Real.log (1 / δ)) ≤ (n : ℝ)) :
    (plateauNullMeasure n S K hK (by linarith) hSk).real
      {X | plateauMaxCountTest S K η X = 1} ≤ δ ∧
    (spikedMixtureMeasure n S K η hK hSk hη0.le hη).real
      {X | plateauMaxCountTest S K η X = 0} ≤ δ := by
  have hr1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hr0 : (0 : ℝ) < (S.card : ℝ) := by linarith
  have hlog_le : Real.log (S.card : ℝ) + Real.log (1 / δ) ≤ (n : ℝ) * η ^ 2 / (16 * K) := by
    have hmul := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ η ^ 2 / (16 * K))
    have hlhs : 16 * (K / η ^ 2) * (Real.log (S.card : ℝ) + Real.log (1 / δ)) *
        (η ^ 2 / (16 * K)) = Real.log (S.card : ℝ) + Real.log (1 / δ) := by
      field_simp [hK.ne', hη0.ne']
    have hrhs : (n : ℝ) * (η ^ 2 / (16 * K)) = (n : ℝ) * η ^ 2 / (16 * K) := by ring
    linarith
  have hexp_le : (S.card : ℝ) * Real.exp (-(n : ℝ) * η ^ 2 / (16 * K)) ≤ δ := by
    have hneg : -(n : ℝ) * η ^ 2 / (16 * K) ≤ Real.log (δ / (S.card : ℝ)) := by
      rw [Real.log_div hδ0.ne' hr0.ne', show -(n : ℝ) * η ^ 2 / (16 * K) =
        -((n : ℝ) * η ^ 2 / (16 * K)) by ring]
      rw [one_div, Real.log_inv] at hlog_le
      linarith
    calc
      (S.card : ℝ) * Real.exp (-(n : ℝ) * η ^ 2 / (16 * K))
        ≤ (S.card : ℝ) * Real.exp (Real.log (δ / (S.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) hr0.le
      _ = δ := by rw [Real.exp_log (div_pos hδ0 hr0), mul_div_cancel₀ _ hr0.ne']
  have hexp_le' : Real.exp (-(n : ℝ) * η ^ 2 / (16 * K)) ≤ δ := by
    have : 1 * Real.exp (-(n : ℝ) * η ^ 2 / (16 * K)) ≤
        (S.card : ℝ) * Real.exp (-(n : ℝ) * η ^ 2 / (16 * K)) :=
      mul_le_mul_of_nonneg_right hr1 (Real.exp_pos _).le
    linarith
  exact ⟨(plateau_testing_typeI_error_le S K η hK (by linarith) hSk hη0.le hη1).trans hexp_le,
    (plateau_testing_typeII_error_le S K η hK hS hSk hη0.le hη1 hη).trans hexp_le'⟩

/-- Predicate stating that sample size $n$ admits a measurable $\{0, 1\}$-valued test $\phi$
distinguishing the plateau null $P = p_0^{\otimes n}$ from the spiked mixture alternative
$Q = \frac{1}{|S|} \sum_{j \in S} p_j^{\otimes n}$ with both Type I and Type II errors at most
$\delta$. -/
def IsPlateauTestingSampleSize {k : ℕ} (S : Finset (Fin k)) (K η δ : ℝ)
    (hK : 0 < K) (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) (n : ℕ) : Prop :=
  ∃ φ : (Fin n → Fin k) → ℝ, Measurable φ ∧ (∀ X, φ X = 0 ∨ φ X = 1) ∧
    (plateauNullMeasure n S K hK (by linarith) hSk).real {X | φ X = 1} ≤ δ ∧
    (spikedMixtureMeasure n S K η hK hSk hη0 hη).real {X | φ X = 0} ≤ δ

/-- Definitional unfolding of `IsPlateauTestingSampleSize`. -/
lemma isPlateauTestingSampleSize_def {k : ℕ} (S : Finset (Fin k)) (K η δ : ℝ)
    (hK : 0 < K) (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) (n : ℕ) :
    IsPlateauTestingSampleSize S K η δ hK hSk hη0 hη n =
      (∃ φ : (Fin n → Fin k) → ℝ, Measurable φ ∧ (∀ X, φ X = 0 ∨ φ X = 1) ∧
        (plateauNullMeasure n S K hK (by linarith) hSk).real {X | φ X = 1} ≤ δ ∧
        (spikedMixtureMeasure n S K η hK hSk hη0 hη).real {X | φ X = 0} ≤ δ) := by rfl

/-- Characterization of `IsPlateauTestingSampleSize`. -/
@[simp, grind =]
lemma isPlateauTestingSampleSize_iff {k : ℕ} (S : Finset (Fin k)) (K η δ : ℝ)
    (hK : 0 < K) (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) (n : ℕ) :
    IsPlateauTestingSampleSize S K η δ hK hSk hη0 hη n ↔
      ∃ φ : (Fin n → Fin k) → ℝ, Measurable φ ∧ (∀ X, φ X = 0 ∨ φ X = 1) ∧
        (plateauNullMeasure n S K hK (by linarith) hSk).real {X | φ X = 1} ≤ δ ∧
        (spikedMixtureMeasure n S K η hK hSk hη0 hη).real {X | φ X = 0} ≤ δ := Iff.rfl

/-- Least sample size $n$ of a $\delta$-test distinguishing the plateau null $P$ from the spiked
mixture alternative $Q$. -/
def minPlateauTestingSampleSize {k : ℕ} (S : Finset (Fin k)) (K η δ : ℝ)
    (hK : 0 < K) (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) : ℕ :=
  sInf {n : ℕ | IsPlateauTestingSampleSize S K η δ hK hSk hη0 hη n}

/-- Definitional unfolding of `minPlateauTestingSampleSize`. -/
lemma minPlateauTestingSampleSize_def {k : ℕ} (S : Finset (Fin k)) (K η δ : ℝ)
    (hK : 0 < K) (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) :
    minPlateauTestingSampleSize S K η δ hK hSk hη0 hη =
      sInf {n : ℕ | IsPlateauTestingSampleSize S K η δ hK hSk hη0 hη n} := by rfl

/-- **Two-sided minimax rate for hidden-spike plateau testing**: for $4 \le K$,
$1 \le |S| \le K / 2$, $|S| < k$, $0 < \eta \le 1$, and $0 < \delta \le 1 / 8$, the least sample
size $n_{\mathrm{test}}^*$ of a $\delta$-test satisfies
$\frac{1}{16} \frac{K}{\eta^2} (\log |S| + \log(1 / \delta)) \le n_{\mathrm{test}}^* \le
32 \frac{K}{\eta^2} (\log |S| + \log(1 / \delta))$. -/
theorem minPlateauTestingSampleSize_bounds {k : ℕ} {S : Finset (Fin k)} {K η δ : ℝ}
    (hK : 4 ≤ K) (hS : 1 ≤ S.card) (hSK : (S.card : ℝ) ≤ K / 2) (hSk : S.card < k)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    have hK0 : 0 < K := by linarith
    have hη_le : η ≤ K - (S.card : ℝ) := by linarith
    (1 / 16 : ℝ) * (K / η ^ 2) * (Real.log (S.card : ℝ) + Real.log (1 / δ)) ≤
      (minPlateauTestingSampleSize S K η δ hK0 hSk hη0.le hη_le : ℝ) ∧
    (minPlateauTestingSampleSize S K η δ hK0 hSk hη0.le hη_le : ℝ) ≤
      32 * (K / η ^ 2) * (Real.log (S.card : ℝ) + Real.log (1 / δ)) := by
  intro hK0 hη_le
  set B : ℝ := 16 * (K / η ^ 2) * (Real.log (S.card : ℝ) + Real.log (1 / δ))
  have hlog_S_nn : 0 ≤ Real.log (S.card : ℝ) := Real.log_nonneg (by exact_mod_cast hS)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h1
        (by positivity : (0 : ℝ) ≤ 2 * Real.exp (1 / 2 : ℝ))
      have hcancel : Real.exp (-1 / 2 : ℝ) * (2 * Real.exp (1 / 2 : ℝ)) = 2 := by
        rw [mul_left_comm, ← Real.exp_add]; norm_num
      linarith
    have hlog := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) h2
    rwa [Real.log_exp] at hlog
  have hlog_δ_ge : (3 / 2 : ℝ) ≤ Real.log (1 / δ) := by
    have := log_two_le_div_three_log_inv_of_le_one_eighth hδ0 hδ
    linarith
  have hK_div_ge : 4 ≤ K / η ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hη0)]
    have : η ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hB_ge_one : 1 ≤ B := by
    dsimp [B]
    have h1 : (4 : ℝ) * (3 / 2 : ℝ) ≤ (K / η ^ 2) * (Real.log (S.card : ℝ) + Real.log (1 / δ)) :=
      mul_le_mul hK_div_ge (by linarith) (by norm_num) (by positivity)
    linarith
  let n₀ : ℕ := ⌈B⌉₊
  have hn₀_mem : IsPlateauTestingSampleSize S K η δ hK0 hSk hη0.le hη_le n₀ := by
    refine ⟨plateauMaxCountTest S K η, Measurable.of_discrete,
      plateauMaxCountTest_eq_zero_or_one S K η, ?_⟩
    exact plateau_testing_sample_upper_bound hK0 hS hSk hη0 hη1 hη_le hδ0 (Nat.le_ceil B)
  have hne : ({n : ℕ | IsPlateauTestingSampleSize S K η δ hK0 hSk hη0.le hη_le n}).Nonempty :=
    ⟨n₀, hn₀_mem⟩
  refine ⟨?_, ?_⟩
  · have hmin_mem : IsPlateauTestingSampleSize S K η δ hK0 hSk hη0.le hη_le
        (minPlateauTestingSampleSize S K η δ hK0 hSk hη0.le hη_le) :=
      Nat.sInf_mem hne
    rcases hmin_mem with ⟨φ, _, hφ, hPφ, hQφ⟩
    exact plateau_testing_sample_lower_bound hK hS hSK hSk hη0 hη_le hδ0 hδ hφ hPφ hQφ
  · have hmin_le : minPlateauTestingSampleSize S K η δ hK0 hSk hη0.le hη_le ≤ n₀ := by
      rw [minPlateauTestingSampleSize_def]
      exact Nat.sInf_le hn₀_mem
    have hceil_le : (n₀ : ℝ) ≤ B + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hmin_real : (minPlateauTestingSampleSize S K η δ hK0 hSk hη0.le hη_le : ℝ) ≤ B + 1 :=
      (by exact_mod_cast hmin_le : (_ : ℝ) ≤ (n₀ : ℝ)).trans hceil_le
    dsimp [B] at hmin_real hB_ge_one
    linarith

/-- Existential absolute-constant form of the minimax sample complexity rate
$n_{\mathrm{test}}^* \asymp \frac{K}{\eta^2}(\log |S| + \log(1 / \delta))$ for distinguishing a
hidden spike on a plateau. -/
theorem exists_consts_minPlateauTestingSampleSize_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {k : ℕ} {S : Finset (Fin k)} {K η δ : ℝ}
        (hK : 4 ≤ K) (hS : 1 ≤ S.card) (hSK : (S.card : ℝ) ≤ K / 2) (hSk : S.card < k)
        (hη0 : 0 < η) (hη1 : η ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8),
        have hK0 : 0 < K := by linarith
        have hη_le : η ≤ K - (S.card : ℝ) := by linarith
        c * (K / η ^ 2) * (Real.log (S.card : ℝ) + Real.log (1 / δ)) ≤
          (minPlateauTestingSampleSize S K η δ hK0 hSk hη0.le hη_le : ℝ) ∧
        (minPlateauTestingSampleSize S K η δ hK0 hSk hη0.le hη_le : ℝ) ≤
          C * (K / η ^ 2) * (Real.log (S.card : ℝ) + Real.log (1 / δ)) :=
  ⟨1 / 16, 32, by norm_num, by norm_num,
    fun hK hS hSK hSk hη0 hη1 hδ0 hδ ↦
      minPlateauTestingSampleSize_bounds hK hS hSK hSk hη0 hη1 hδ0 hδ⟩

end Papers.arxiv_2610_28581

end
