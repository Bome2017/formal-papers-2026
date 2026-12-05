module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Cristi, Matteo Russo, Jiechen Zhang,
   "Moment Ambiguity and the Limits of Robust Stochastic Optimization", arXiv:2609.31090 (v3),
   https://arxiv.org/abs/2609.31090v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31090.BinarySeparator
public import Papers.arxiv_2609_31090.OnlineModels
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Order-Statistic Ambiguity: Binary Separator and Prophet Lower Bound

This module formalizes two core ingredients for Section 7 (`sections/prophet.tex`) of
`arXiv:2609.31090v3` under standard Lean axioms:
1. The order-statistic separation and tail estimates on the binary separator pair
   .
2. A self-contained logarithmic lower bound for the moment-based single-choice prophet guarantee
   , established via Kuhn's behavioral mixture of a deterministic
   mean-maximizing rule and dyadic threshold rules.

## Main declarations

* `Papers.arxiv_2609_31090.kappaOrderStat`: explicit positive order-statistic constant
  `exp (-1 / 4) / (8^r * r!)`.
* `Papers.arxiv_2609_31090.order_stat_separator`: order-statistic gap and high-tail bounds
  for i.i.d. draws from `binaryNu` and `binaryMu`.
* `Papers.arxiv_2609_31090.bddAbove_isMomentProphetGuarantee`: upper bound `≤ 1` on
  achievable moment-based prophet guarantees for `1 ≤ r ≤ m`.
* `Papers.arxiv_2609_31090.prophet_log_lowerbound`: logarithmic lower bound
  `a / Real.log m ≤ momentProphetRatio m 1` for `m ≥ 2`.

## Source correspondence

* `sections/prophet.tex` in `arXiv:2609.31090v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31090

open MeasureTheory ProbabilityTheory Set

/-! ### Shared Product-Measure Integrability and Order-Statistic Helpers -/

private lemma integral_coord_pi {m : ℕ} {ψ : Fin m → Measure ℝ}
    (hψ_prob : ∀ i : Fin m, IsProbabilityMeasure (ψ i)) (i : Fin m) :
    ∫ x : Fin m → ℝ, x i ∂Measure.pi ψ = ∫ y : ℝ, y ∂ψ i :=
  integral_eval_pi hψ_prob measurable_id i

private lemma integrable_if_ge_pi {m : ℕ} (T : ℝ) {ψ : Fin m → Measure ℝ}
    (hψ : IsAdmissibleProductInstance m ψ) (i : Fin m) :
    Integrable (fun x : Fin m → ℝ ↦ if T ≤ x i then x i else 0) (Measure.pi ψ) := by
  have hψ' := isAdmissibleProductInstance_iff.mp hψ
  have hprob : ∀ j : Fin m, IsProbabilityMeasure (ψ j) := fun j ↦ (hψ' j).1.isProbabilityMeasure
  refine (integrable_eval_pi hprob (fun j ↦ (hψ' j).2.integrable_id) i).mono'
    ((Measurable.ite measurableSet_Ici measurable_id measurable_const).comp
      (measurable_pi_apply i)).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_pi (fun j ↦ (hψ' j).1)] with x hx
  rw [Real.norm_eq_abs]; split_ifs <;> [rw [abs_of_nonneg (hx i)]; simpa using hx i]

private lemma integrable_if_bm_mem {m : ℕ} (hm : 1 ≤ m) {S : Set ℝ} (hS : MeasurableSet S)
    [DecidablePred (· ∈ S)] {ψ : Fin m → Measure ℝ} (hψ : IsAdmissibleProductInstance m ψ) :
    Integrable (fun z : Fin m → ℝ ↦
      if decreasingOrderStat 1 z ∈ S then decreasingOrderStat 1 z else 0) (Measure.pi ψ) := by
  have hψ' := isAdmissibleProductInstance_iff.mp hψ
  refine (integrable_decreasingOrderStat_pi le_rfl hm hψ).mono'
    (Measurable.ite (hS.preimage (measurable_decreasingOrderStat 1))
      (measurable_decreasingOrderStat 1) measurable_const).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz
  have hnn := decreasingOrderStat_nonneg_of_forall le_rfl hm hz
  rw [Real.norm_eq_abs]; split_ifs <;> [rw [abs_of_nonneg hnn]; simpa using hnn]

/-! ### Binomial Tail Dominance and Order-Statistic Separator -/

private def binomTail (m r : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc r m, (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)

private lemma binomTail_zero (m : ℕ) (p : ℝ) : binomTail m 0 p = 1 := by
  rw [binomTail]
  have hIcc : Finset.Icc 0 m = Finset.range (m + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc]
  calc ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)
      = ∑ k ∈ Finset.range (m + 1), p ^ k * (1 - p) ^ (m - k) * (m.choose k : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (p + (1 - p)) ^ m := (add_pow p (1 - p) m).symm
    _ = 1 := by simp

private lemma binomTail_succ_succ (m s : ℕ) (p : ℝ) :
    binomTail (m + 1) (s + 1) p = p * binomTail m s p + (1 - p) * binomTail m (s + 1) p := by
  simp only [binomTail]
  have hshift :
      ∑ k ∈ Finset.Icc (s + 1) (m + 1),
          ((m + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (m + 1 - k) =
        ∑ j ∈ Finset.Icc s m,
          ((m.choose j : ℝ) + (m.choose (j + 1) : ℝ)) * p ^ (j + 1) * (1 - p) ^ (m - j) := by
    refine (Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun j _ ↦ ?_).symm
    rw [Nat.choose_succ_succ, show m + 1 - (j + 1) = m - j by omega]; push_cast; rfl
  rw [hshift]
  have hsplit :
      ∑ j ∈ Finset.Icc s m,
          ((m.choose j : ℝ) + (m.choose (j + 1) : ℝ)) * p ^ (j + 1) * (1 - p) ^ (m - j) =
        p * (∑ j ∈ Finset.Icc s m, (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) +
          ∑ j ∈ Finset.Icc s m, (m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]; congr 1
  rcases lt_or_ge m (s + 1) with hm | hm
  · rw [Finset.Icc_eq_empty (not_le_of_gt hm), Finset.sum_empty, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hjm : j = m := by omega
    rw [hjm, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]; simp
  · have hsub :
        ∑ j ∈ Finset.Icc s m, (m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) =
          ∑ j ∈ Finset.Icc s (m - 1),
            (m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) := by
      have hIcc : Finset.Icc s m = insert m (Finset.Icc s (m - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hm_not : m ∉ Finset.Icc s (m - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hm_not, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]; simp
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [show m - j = (m - (j + 1)) + 1 by omega, pow_succ]; ring

private lemma binomTail_anti_r (m s : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTail m (s + 1) p ≤ binomTail m s p := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (Nat.le_succ s) le_rfl) ?_
  intro _ _ _; have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1; positivity

private lemma binomTail_mono_p (m r : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    binomTail m r p ≤ binomTail m r q := by
  induction m generalizing r with
  | zero =>
      cases r with
      | zero => simp [binomTail_zero]
      | succ s => simp [binomTail]
  | succ m ih =>
      cases r with
      | zero => simp [binomTail_zero]
      | succ s =>
          rw [binomTail_succ_succ, binomTail_succ_succ]
          have hq0 : 0 ≤ q := hp0.trans hpq
          have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
          have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq
          have h1 := mul_nonneg hq0 (sub_nonneg.mpr (ih s))
          have h2 := mul_nonneg h1q (sub_nonneg.mpr (ih (s + 1)))
          have h3 := mul_nonneg hqp (sub_nonneg.mpr (binomTail_anti_r m s hp0 (hpq.trans hq1)))
          linarith

private lemma measureReal_pi_card_eq_ge {n r : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (a : ℝ) :
    (Measure.pi (fun _ : Fin n ↦ ν)).real
        {x : Fin n → ℝ | r ≤ (Finset.univ.filter (fun i ↦ x i = a)).card} =
      binomTail n r (ν.real {a}) := by
  let A : Set ℝ := {a}
  have hA : MeasurableSet A := measurableSet_singleton a
  let rect : Finset (Fin n) → Set (Fin n → ℝ) :=
    fun S ↦ Set.univ.pi fun i ↦ if i ∈ S then A else Aᶜ
  have hrect_meas : ∀ S : Finset (Fin n), MeasurableSet (rect S) := fun S ↦
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> [exact hA; exact hA.compl]
  have hrect_disj :
      (↑(Finset.univ.filter (fun S : Finset (Fin n) ↦ r ≤ S.card)) :
          Set (Finset (Fin n))).PairwiseDisjoint rect := by
    intro S _ T _ hST; refine Set.disjoint_left.mpr fun x hxS hxT ↦ hST ?_
    ext i; have hiS := hxS i (Set.mem_univ i); have hiT := hxT i (Set.mem_univ i)
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp_all [A]
  have hset :
      {x : Fin n → ℝ | r ≤ (Finset.univ.filter (fun i ↦ x i = a)).card} =
        ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ r ≤ S.card), rect S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx; refine ⟨Finset.univ.filter (fun i ↦ x i = a), hx, fun i _ ↦ ?_⟩
      by_cases hi : x i = a <;> simp [A, hi]
    · rintro ⟨S, hS, hx⟩
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ x i = a) = S := by
        ext i; have hi := hx i (Set.mem_univ i)
        by_cases h1 : i ∈ S
        · simp only [A, h1, ↓reduceIte, Set.mem_singleton_iff, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true] at hi ⊢; exact hi
        · simp only [A, h1, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_false] at hi ⊢; exact hi
      rwa [hfilt]
  rw [hset, measureReal_biUnion_finset hrect_disj (fun S _ ↦ hrect_meas S)]
  have hrect_val : ∀ S : Finset (Fin n),
      (Measure.pi (fun _ : Fin n ↦ ν)).real (rect S) =
        (ν.real A) ^ S.card * (1 - ν.real A) ^ (n - S.card) := by
    intro S; rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have hterm : ∀ i : Fin n,
        (ν (if i ∈ S then A else Aᶜ)).toReal = if i ∈ S then ν.real A else 1 - ν.real A := by
      intro i; split_ifs
      · rfl
      · rw [← measureReal_def, measureReal_compl hA, measureReal_def, measure_univ,
          ENNReal.toReal_one]
    simp_rw [hterm]
    rw [← Finset.prod_mul_prod_compl S (fun i ↦ if i ∈ S then ν.real A else 1 - ν.real A)]
    have hp1 : ∏ i ∈ S, (if i ∈ S then ν.real A else 1 - ν.real A) = (ν.real A) ^ S.card :=
      (Finset.prod_congr rfl fun i hi ↦ by simp [hi]).trans (Finset.prod_const _)
    have hp2 :
        ∏ i ∈ Sᶜ, (if i ∈ S then ν.real A else 1 - ν.real A) = (1 - ν.real A) ^ (n - S.card) := by
      calc _ = ∏ _i ∈ Sᶜ, (1 - ν.real A) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
        _ = (1 - ν.real A) ^ (n - S.card) := by
            rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    rw [hp1, hp2]
  simp_rw [hrect_val]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc r n) (g := Finset.card)
    (fun S hS ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2,
      (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)⟩), binomTail]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hfib :
      (Finset.univ.filter (fun S : Finset (Fin n) ↦ r ≤ S.card)).filter (fun S ↦ S.card = k) =
        Finset.univ.powersetCard k := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hk.1, h⟩⟩
  rw [hfib]
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [A]; ring

private lemma choose_ge_div_factorial {n r : ℕ} (hn_ge : 2 * r ≤ n) :
    ((n : ℝ) / 2) ^ r / (r.factorial : ℝ) ≤ (n.choose r : ℝ) := by
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  rw [div_le_iff₀ hfac_pos]
  have hdesc_eq : (n.choose r : ℝ) * (r.factorial : ℝ) = (n.descFactorial r : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose n r)
    push_cast at h; linarith
  rw [hdesc_eq, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show ((n : ℝ) / 2) ^ r = ∏ _i ∈ Finset.range r, ((n : ℝ) / 2) by
      rw [Finset.prod_const, Finset.card_range]]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hi2_r : 2 * (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ n)
  rw [Nat.cast_sub (by omega : i ≤ n)]; linarith

private lemma exp_neg_quarter_le_one_sub_pow {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n) :
    Real.exp (-(1 / 4 : ℝ)) ≤ (1 - 1 / (4 * (n : ℝ))) ^ (n - r) := by
  have hn3 : (3 : ℝ) ≤ n := mod_cast hn
  have h4n1 : (0 : ℝ) < 4 * (n : ℝ) - 1 := by linarith
  have hbase_pos : 0 < 1 - 1 / (4 * (n : ℝ)) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hinv_eq : (1 - 1 / (4 * (n : ℝ)))⁻¹ = 1 / (4 * (n : ℝ) - 1) + 1 := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h4n10 : 4 * (n : ℝ) - 1 ≠ 0 := h4n1.ne'
    field_simp; ring
  have hexp1 : (1 - 1 / (4 * (n : ℝ)))⁻¹ ≤ Real.exp (1 / (4 * (n : ℝ) - 1)) :=
    hinv_eq.symm ▸ Real.add_one_le_exp (1 / (4 * (n : ℝ) - 1))
  have hpow1 := pow_le_pow_left₀ (inv_nonneg.mpr hbase_pos.le) hexp1 (n - r)
  have hexp_mul :
      (Real.exp (1 / (4 * (n : ℝ) - 1))) ^ (n - r) =
        Real.exp (((n - r : ℕ) : ℝ) / (4 * (n : ℝ) - 1)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hle_q : ((n - r : ℕ) : ℝ) / (4 * (n : ℝ) - 1) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h4n1 (by positivity)]
    have h4_r : ((4 * (n - r) : ℕ) : ℝ) ≤ ((4 * n - 1 : ℕ) : ℝ) :=
      mod_cast (by omega : 4 * (n - r) ≤ 4 * n - 1)
    push_cast [Nat.cast_sub hrn, Nat.cast_sub (by omega : 1 ≤ 4 * n)] at h4_r ⊢; linarith
  have hexp_q : ((1 - 1 / (4 * (n : ℝ))) ^ (n - r))⁻¹ ≤ Real.exp (1 / 4) := by
    rw [← inv_pow]; exact hpow1.trans (hexp_mul.symm ▸ Real.exp_le_exp.mpr hle_q)
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (pow_pos hbase_pos (n - r)) hexp_q

/-- Explicit positive constant `κ_r = exp (-1 / 4) / (8^r * r!)` in
`\label{cor:order-stat-separator}`. -/
noncomputable def kappaOrderStat (r : ℕ) : ℝ :=
  Real.exp (-(1 / 4 : ℝ)) / ((8 : ℝ) ^ r * (r.factorial : ℝ))

theorem kappaOrderStat_def :
    kappaOrderStat = fun r : ℕ ↦ Real.exp (-(1 / 4 : ℝ)) / ((8 : ℝ) ^ r * (r.factorial : ℝ)) :=
  by rfl

theorem kappaOrderStat_apply (r : ℕ) :
    kappaOrderStat r = Real.exp (-(1 / 4 : ℝ)) / ((8 : ℝ) ^ r * (r.factorial : ℝ)) := by rfl

/-- Strict positivity of `kappaOrderStat r` for every `r : ℕ`. -/
@[simp]
theorem kappaOrderStat_pos (r : ℕ) : 0 < kappaOrderStat r := by
  rw [kappaOrderStat_apply]; positivity

private lemma tail_sum_binary_le {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) {p : ℕ → ℝ}
    (hp_nn : ∀ j : ℕ, 0 ≤ p j) (hp_sum1 : HasSum p 1)
    (hp_bd : ∀ j : ℕ, p j ≤ |binaryWeight n B j| / binaryNormalizer n B)
    (hp_mom1 : Summable (fun j : ℕ ↦ (binaryNode n B j) ^ 1 * p j)) :
    ∫ x : Fin n → ℝ, (∑ i : Fin n, if binaryNode n B 3 ≤ x i then x i else 0)
        ∂Measure.pi (fun _ : Fin n ↦ discreteMeasure (binaryNode n B) p) ≤ 6 / (n : ℝ) := by
  let ψ : Measure ℝ := discreteMeasure (binaryNode n B) p
  let ψ_prod : Fin n → Measure ℝ := fun _ ↦ ψ
  let tailFn : ℝ → ℝ := fun t ↦ if binaryNode n B 3 ≤ t then t else 0
  have hW_pos : 0 < binaryNormalizer n B := binaryNormalizer_pos hn hB
  have hW_ge : (n : ℝ) ≤ binaryNormalizer n B := le_binaryNormalizer hn hB
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hprob : IsProbabilityMeasure ψ := isProbabilityMeasure_discreteMeasure hp_nn hp_sum1
  have hprob_vec : ∀ i : Fin n, IsProbabilityMeasure (ψ_prod i) := fun _ ↦ hprob
  have htail_meas : Measurable tailFn :=
    Measurable.ite measurableSet_Ici measurable_id measurable_const
  have hsum_abs : Summable (fun j : ℕ ↦ p j * |tailFn (binaryNode n B j)|) := by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hp_nn j) (abs_nonneg _)) (fun j ↦ ?_)
      hp_mom1
    have hxj_pos := binaryNode_pos hn hB j
    have hle : |tailFn (binaryNode n B j)| ≤ binaryNode n B j := by
      dsimp only [tailFn]; split_ifs <;> [rw [abs_of_nonneg hxj_pos.le]; simpa using hxj_pos.le]
    calc p j * |tailFn (binaryNode n B j)| ≤ p j * binaryNode n B j :=
          mul_le_mul_of_nonneg_left hle (hp_nn j)
      _ = (binaryNode n B j) ^ 1 * p j := by rw [pow_one, mul_comm]
  have hint_tail : Integrable tailFn ψ := integrable_discreteMeasure hp_nn hsum_abs
  have hint_coord : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ tailFn (x i))
      (Measure.pi ψ_prod) := fun i ↦
    (measurePreserving_eval ψ_prod i).integrable_comp_of_integrable hint_tail
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  have hcoord : ∀ i : Fin n, ∫ x : Fin n → ℝ, tailFn (x i) ∂Measure.pi ψ_prod = ∫ t, tailFn t ∂ψ :=
    fun i ↦ integral_eval_pi hprob_vec htail_meas i
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [ψ]; rw [integral_discreteMeasure hp_nn hsum_abs]
  have hterm_summ : Summable (fun j : ℕ ↦ p j * tailFn (binaryNode n B j)) :=
    Summable.of_nonneg_of_le (fun j ↦ by
      dsimp only [tailFn]; split_ifs
      · exact mul_nonneg (hp_nn j) (binaryNode_pos hn hB j).le
      · simp) (fun j ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (hp_nn j)) hsum_abs
  have hterm_le (j : ℕ) :
      p j * tailFn (binaryNode n B j) ≤
        if j < 3 then 0
        else (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) * (binaryNode n B j)⁻¹ := by
    have hxj_pos := binaryNode_pos hn hB j
    rcases lt_or_ge j 3 with hj3 | hj3
    · have hlt : ¬ binaryNode n B 3 ≤ binaryNode n B j :=
        not_le_of_gt ((strictMono_binaryNode hn hB) hj3)
      simp only [tailFn, hlt, hj3, ↓reduceIte, mul_zero, le_rfl]
    · have hle : binaryNode n B 3 ≤ binaryNode n B j := (strictMono_binaryNode hn hB).monotone hj3
      have hnot : ¬ j < 3 := by omega
      simp only [tailFn, hle, ↓reduceIte, hnot]
      have h1 : p j * binaryNode n B j ≤
          (|binaryWeight n B j| / binaryNormalizer n B) * binaryNode n B j :=
        mul_le_mul_of_nonneg_right (hp_bd j) hxj_pos.le
      have h2 : |binaryWeight n B j| / binaryNormalizer n B ≤
          (8 * ((n * B : ℕ) : ℝ) ^ 2 / (binaryNode n B j) ^ 2) / binaryNormalizer n B :=
        div_le_div_of_nonneg_right (abs_binaryWeight_le_sq hn hB j) hW_pos.le
      refine (h1.trans (mul_le_mul_of_nonneg_right h2 hxj_pos.le)).trans_eq ?_
      have hx0 : binaryNode n B j ≠ 0 := hxj_pos.ne'
      have hW0 : binaryNormalizer n B ≠ 0 := hW_pos.ne'
      field_simp
  have hinv_summ :
      Summable (fun j : ℕ ↦
        if j < 3 then (0 : ℝ)
        else (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) * (binaryNode n B j)⁻¹) := by
    rw [← summable_nat_add_iff 3]
    refine (((summable_nat_add_iff 3).mpr (summable_inv_binaryNode hn hB)).mul_left
      (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B)).congr
      fun m ↦ by simp only [show ¬ m + 3 < 3 by omega, ↓reduceIte]
  have hsplit :
      (∑' j : ℕ, if j < 3 then (0 : ℝ)
        else (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) * (binaryNode n B j)⁻¹) =
        (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) *
          ∑' m : ℕ, (binaryNode n B (m + 3))⁻¹ := by
    rw [← hinv_summ.sum_add_tsum_nat_add 3]
    have hinit :
        (∑ j ∈ Finset.range 3, if j < 3 then (0 : ℝ)
          else (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) * (binaryNode n B j)⁻¹) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_range] at hj; simp [hj]
    rw [hinit, zero_add, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by simp [show ¬ m + 3 < 3 by omega]
  have hsingle :
      (∑' j : ℕ, p j * tailFn (binaryNode n B j)) ≤
        (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) * (2 / binaryNode n B 3) := by
    refine (hterm_summ.tsum_le_tsum hterm_le hinv_summ).trans ?_
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (tsum_inv_binaryNode_add_le hn hB le_rfl)
      (div_nonneg (by positivity) hW_pos.le)
  have hnb : ((n * B : ℕ) : ℝ) = (n : ℝ) * B := Nat.cast_mul n B
  have hnb_pos : (0 : ℝ) < ((n * B : ℕ) : ℝ) := by positivity
  have hx3_ge : ((n * B : ℕ) : ℝ) ^ 3 ≤ binaryNode n B 3 := by
    change _ ≤ binaryNode n B (1 + 2); rw [binaryNode_add_two, pow_one]
    exact pow_le_pow_right₀
      (by have : (3 : ℝ) ≤ n := mod_cast hn; have : (3 : ℝ) ≤ B := mod_cast hB; nlinarith) hB
  have hmul_le :
      (n : ℝ) * ∑' j : ℕ, p j * tailFn (binaryNode n B j) ≤
        16 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNode n B 3 := by
    refine (mul_le_mul_of_nonneg_left hsingle hn_pos.le).trans ?_
    rw [show (n : ℝ) * ((8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) *
        (2 / binaryNode n B 3)) =
      ((n : ℝ) / binaryNormalizer n B) * (16 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNode n B 3) by ring]
    exact mul_le_of_le_one_left (div_nonneg (by positivity) (binaryNode_pos hn hB 3).le)
      ((div_le_one hW_pos).mpr hW_ge)
  have h16 : 16 * ((n * B : ℕ) : ℝ) ^ 2 / ((n * B : ℕ) : ℝ) ^ 3 = 16 / ((n : ℝ) * (B : ℝ)) := by
    have hnb0 : (n : ℝ) * (B : ℝ) ≠ 0 := by positivity
    rw [hnb]; field_simp
  refine hmul_le.trans ((div_le_div_of_nonneg_left (by positivity) (pow_pos hnb_pos 3) hx3_ge).trans
    ?_)
  rw [h16, div_le_div_iff₀ (by positivity) hn_pos]
  have hB3 : (3 : ℝ) ≤ B := mod_cast hB; nlinarith

/-- Order-statistic separation and high-tail bounds on the binary separator pair
`\label{cor:order-stat-separator}`: for `r ≥ 1`, `B, n ≥ 3`, and `n ≥ max (2 * B) (2 * r)`,
i.i.d. draws from `ν = binaryNu n B` have `r`-th order statistic at least `κ_r * n * B`,
i.i.d. draws from `μ = binaryMu n B` have maximum at most `2 * B`, and both total tail
expectations above `x_3` are at most `6 / n`. -/
theorem order_stat_separator {r B n : ℕ} (hr : 1 ≤ r) (hB : 3 ≤ B) (hn : 3 ≤ n)
    (hn_ge : max (2 * B) (2 * r) ≤ n) :
    let ν := binaryNu n B
    let μ := binaryMu n B
    let ψν := fun _ : Fin n ↦ ν
    let ψμ := fun _ : Fin n ↦ μ
    kappaOrderStat r * ((n : ℝ) * (B : ℝ)) ≤ orderStatBenchmark r ψν ∧
    orderStatBenchmark 1 ψμ ≤ 2 * (B : ℝ) ∧
    ∫ x : Fin n → ℝ,
      (∑ i : Fin n, if binaryNode n B 3 ≤ x i then x i else 0) ∂Measure.pi ψν ≤ 6 / (n : ℝ) ∧
    ∫ x : Fin n → ℝ,
      (∑ i : Fin n, if binaryNode n B 3 ≤ x i then x i else 0) ∂Measure.pi ψμ ≤ 6 / (n : ℝ) := by
  dsimp only
  have hrn : r ≤ n := by have := le_max_right (2 * B) (2 * r); omega
  have hn2r : 2 * r ≤ n := (le_max_right (2 * B) (2 * r)).trans hn_ge
  have hν_dist : IsNonnegDist (binaryNu n B) := isNonnegDist_binaryNu hn hB
  have hμ_dist : IsNonnegDist (binaryMu n B) := isNonnegDist_binaryMu hn hB
  have _ : IsProbabilityMeasure (binaryNu n B) := hν_dist.isProbabilityMeasure
  have _ : IsProbabilityMeasure (binaryMu n B) := hμ_dist.isProbabilityMeasure
  have hψν_adm : IsAdmissibleProductInstance n (fun _ : Fin n ↦ binaryNu n B) :=
    isAdmissibleProductInstance_iff.mpr fun _ ↦ ⟨hν_dist, hasAllMoments_binaryNu hn hB⟩
  have hψμ_adm : IsAdmissibleProductInstance n (fun _ : Fin n ↦ binaryMu n B) :=
    isAdmissibleProductInstance_iff.mpr fun _ ↦ ⟨hμ_dist, hasAllMoments_binaryMu hn hB⟩
  have hν_tail :
      ∫ x : Fin n → ℝ, (∑ i : Fin n, if binaryNode n B 3 ≤ x i then x i else 0)
          ∂Measure.pi (fun _ : Fin n ↦ binaryNu n B) ≤ 6 / (n : ℝ) := by
    rw [binaryNu_def]
    exact tail_sum_binary_le hn hB (binaryNuProb_nonneg hn hB) (hasSum_binaryNuProb hn hB)
      (fun j ↦ (le_add_of_nonneg_right (binaryMuProb_nonneg hn hB j)).trans_eq
        (binaryNuProb_add_binaryMuProb hn hB j))
      (by simpa only [pow_one] using summable_pow_mul_binaryNuProb hn hB 1)
  have hμ_tail :
      ∫ x : Fin n → ℝ, (∑ i : Fin n, if binaryNode n B 3 ≤ x i then x i else 0)
          ∂Measure.pi (fun _ : Fin n ↦ binaryMu n B) ≤ 6 / (n : ℝ) := by
    rw [binaryMu_def]
    exact tail_sum_binary_le hn hB (binaryMuProb_nonneg hn hB) (hasSum_binaryMuProb hn hB)
      (fun j ↦ (le_add_of_nonneg_left (binaryNuProb_nonneg hn hB j)).trans_eq
        (binaryNuProb_add_binaryMuProb hn hB j))
      (by simpa only [pow_one] using summable_pow_mul_binaryMuProb hn hB 1)
  refine ⟨?_, ?_, hν_tail, hμ_tail⟩
  · let x₂ : ℝ := binaryNode n B 2
    have hx₂_eq : x₂ = (n : ℝ) * (B : ℝ) := by dsimp only [x₂]; rw [binaryNode_two, Nat.cast_mul]
    have hnn : 0 ≤ᵐ[Measure.pi (fun _ : Fin n ↦ binaryNu n B)] decreasingOrderStat r := by
      filter_upwards [ae_nonneg_pi (fun _ ↦ hν_dist)] with x hx
      exact decreasingOrderStat_nonneg_of_forall hr hrn hx
    have hmarkov :
        x₂ * (Measure.pi (fun _ : Fin n ↦ binaryNu n B)).real
            {x : Fin n → ℝ | x₂ ≤ decreasingOrderStat r x} ≤
          orderStatBenchmark r (fun _ : Fin n ↦ binaryNu n B) := by
      rw [orderStatBenchmark_apply]
      exact mul_meas_ge_le_integral_of_nonneg hnn
        (integrable_decreasingOrderStat_pi hr hrn hψν_adm) x₂
    have hsub :
        {x : Fin n → ℝ | r ≤ (Finset.univ.filter (fun i ↦ x i = x₂)).card} ⊆
          {x : Fin n → ℝ | x₂ ≤ decreasingOrderStat r x} := by
      intro x hx; rw [Set.mem_ofPred_eq] at hx
      change x₂ ≤ decreasingOrderStat r x; rw [le_decreasingOrderStat_iff hr hrn]
      exact hx.trans (Finset.card_le_card fun _ hi ↦ by
        rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.ge⟩)
    have hmeas_ge :
        binomTail n r ((binaryNu n B).real {x₂}) ≤
          (Measure.pi (fun _ : Fin n ↦ binaryNu n B)).real
            {x : Fin n → ℝ | x₂ ≤ decreasingOrderStat r x} := by
      rw [← measureReal_pi_card_eq_ge (ν := binaryNu n B) x₂]; exact measureReal_mono hsub
    have hp2 : 1 / (4 * (n : ℝ)) ≤ (binaryNu n B).real {x₂} := by
      dsimp only [x₂]; rw [binaryNu_real_singleton hn hB 2]; exact binaryNuProb_two_ge hn hB
    have hmono := binomTail_mono_p n r (by positivity) hp2 measureReal_le_one
    have hterm_ge :
        ((n.choose r : ℝ) * (1 / (4 * (n : ℝ))) ^ r * (1 - 1 / (4 * (n : ℝ))) ^ (n - r)) ≤
          binomTail n r (1 / (4 * (n : ℝ))) := by
      have h1p : 0 ≤ 1 - 1 / (4 * (n : ℝ)) := by
        have : (3 : ℝ) ≤ n := mod_cast hn; rw [sub_nonneg, div_le_one (by positivity)]; linarith
      exact Finset.single_le_sum (s := Finset.Icc r n)
        (f := fun k ↦ (n.choose k : ℝ) * (1 / (4 * (n : ℝ))) ^ k *
          (1 - 1 / (4 * (n : ℝ))) ^ (n - k))
        (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hrn⟩)
    have hchoose :
        ((n : ℝ) / 2) ^ r / (r.factorial : ℝ) * (1 / (4 * (n : ℝ))) ^ r =
          1 / ((8 : ℝ) ^ r * (r.factorial : ℝ)) := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hfac0 : (r.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos r)).ne'
      rw [div_pow, div_pow, one_pow, mul_pow, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
      field_simp
    have hprod_ge :
        kappaOrderStat r ≤
          (n.choose r : ℝ) * (1 / (4 * (n : ℝ))) ^ r * (1 - 1 / (4 * (n : ℝ))) ^ (n - r) := by
      have h1 : 1 / ((8 : ℝ) ^ r * (r.factorial : ℝ)) ≤
          (n.choose r : ℝ) * (1 / (4 * (n : ℝ))) ^ r := by
        rw [← hchoose]
        exact mul_le_mul_of_nonneg_right (choose_ge_div_factorial hn2r) (by positivity)
      have hmul := mul_le_mul h1 (exp_neg_quarter_le_one_sub_pow hn hr hrn)
        (by positivity) (by positivity)
      refine le_trans ?_ hmul
      rw [kappaOrderStat_apply, div_eq_mul_inv, ← one_div, mul_comm]
    have hprob_ge := hprod_ge.trans (hterm_ge.trans (hmono.trans hmeas_ge))
    rw [← hx₂_eq]
    exact ((mul_le_mul_of_nonneg_left hprob_ge (by rw [hx₂_eq]; positivity)).trans'
      (by rw [mul_comm])).trans hmarkov
  · let tailFn : ℝ → ℝ := fun t ↦ if binaryNode n B 3 ≤ t then t else 0
    have hμ_ae : ∀ᵐ t ∂binaryMu n B, t ≤ (B : ℝ) + tailFn t := by
      have hnull := measure_union_null (binaryMu_Iio_B hn hB) (binaryMu_Ioo_B_x3 hn hB)
      rw [← compl_compl (Iio (B : ℝ) ∪ Ioo (B : ℝ) (binaryNode n B 3))] at hnull
      filter_upwards [ae_iff.mpr hnull] with t ht
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioo, not_or, not_lt, not_and] at ht
      have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      rcases eq_or_lt_of_le ht.1 with _ | hBt
      · have htail_nn : 0 ≤ tailFn t := by
          dsimp only [tailFn]; split_ifs <;> [exact hB0.trans ht.1; exact le_rfl]
        linarith
      · have hx3t : binaryNode n B 3 ≤ t := ht.2 hBt
        simp only [tailFn, hx3t, ↓reduceIte]; linarith
    have hpi_ae :
        ∀ᵐ y ∂Measure.pi (fun _ : Fin n ↦ binaryMu n B),
          ∀ i : Fin n, y i ≤ (B : ℝ) + tailFn (y i) := by
      rw [ae_all_iff]; intro i
      have hmeas : MeasurableSet {t : ℝ | ¬ t ≤ (B : ℝ) + tailFn t} :=
        (measurableSet_le measurable_id (measurable_const.add
          (Measurable.ite measurableSet_Ici measurable_id measurable_const))).compl
      refine ae_iff.mpr ?_
      change (Measure.pi (fun _ : Fin n ↦ binaryMu n B))
        ((Function.eval i) ⁻¹' {t : ℝ | ¬ t ≤ (B : ℝ) + tailFn t}) = 0
      rw [(measurePreserving_eval (fun _ : Fin n ↦ binaryMu n B) i).measure_preimage
        hmeas.nullMeasurableSet]
      exact ae_iff.mp hμ_ae
    have hbm_ae :
        ∀ᵐ y ∂Measure.pi (fun _ : Fin n ↦ binaryMu n B),
          decreasingOrderStat 1 y ≤ (B : ℝ) + ∑ i : Fin n, tailFn (y i) := by
      filter_upwards [ae_nonneg_pi (fun _ ↦ hμ_dist), hpi_ae] with y hy_nn hy_le
      by_contra hlt; push Not at hlt
      have hle : decreasingOrderStat 1 y ≤ decreasingOrderStat 1 y := le_rfl
      rw [le_decreasingOrderStat_iff le_rfl (by omega : 1 ≤ n)] at hle
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hle)
      rw [Finset.mem_filter] at hi
      have htail_nn : ∀ j : Fin n, 0 ≤ tailFn (y j) := fun j ↦ by
        dsimp only [tailFn]; split_ifs <;> [exact hy_nn j; exact le_rfl]
      linarith [hy_le i, Finset.single_le_sum (fun j _ ↦ htail_nn j) (Finset.mem_univ i)]
    have _ : IsProbabilityMeasure (Measure.pi (fun _ : Fin n ↦ binaryMu n B)) :=
      hψμ_adm.isProbabilityMeasure_pi
    have hint_sum := integrable_finsetSum Finset.univ fun i _ ↦
      integrable_if_ge_pi (binaryNode n B 3) hψμ_adm i
    rw [orderStatBenchmark_apply]
    have hint_mono := integral_mono_ae
      (integrable_decreasingOrderStat_pi le_rfl (by omega : 1 ≤ n) hψμ_adm)
      ((integrable_const (B : ℝ)).add hint_sum) hbm_ae
    simp_rw [Pi.add_apply] at hint_mono
    rw [integral_add (integrable_const (B : ℝ)) hint_sum, integral_const, smul_eq_mul,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hint_mono
    have h6n : 6 / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
      have : (3 : ℝ) ≤ n := mod_cast hn; linarith
    have h2B : (2 : ℝ) ≤ B := by have : (3 : ℝ) ≤ B := mod_cast hB; linarith
    linarith

/-! ### Boundedness and Behavioral Stopping Rules for the Prophet Lower Bound -/

/-- Upper bound `≤ 1` on every achievable moment-based `(m, r)`-prophet guarantee (`1 ≤ r ≤ m`),
established by evaluating at the deterministic constant-`1` product instance. -/
theorem bddAbove_isMomentProphetGuarantee {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    BddAbove {α : ℝ | IsMomentProphetGuarantee m r α} := by
  refine ⟨1, fun α hα ↦ ?_⟩
  rw [Set.mem_ofPred_eq, isMomentProphetGuarantee_iff] at hα
  rcases hα with ⟨_, pol, hpol⟩
  let ψ₁ : Fin m → Measure ℝ := fun _ ↦ Measure.dirac 1
  have hψ₁_nonneg : IsNonnegDist (Measure.dirac 1) := by
    rw [isNonnegDist_iff]; refine ⟨inferInstance, ?_⟩
    rw [Measure.dirac_apply' _ measurableSet_Iio]; simp
  have hψ₁_adm : IsAdmissibleProductInstance m ψ₁ :=
    isAdmissibleProductInstance_iff.mpr fun _ ↦
      ⟨hψ₁_nonneg, hasAllMoments_iff.mpr fun _ ↦ integrable_dirac (by simp)⟩
  have _ : IsProbabilityMeasure (Measure.pi ψ₁) := hψ₁_adm.isProbabilityMeasure_pi
  let z₁ : Fin m → ℝ := fun _ ↦ 1
  have hsingleton : (Measure.pi ψ₁) {z₁} = 1 := by rw [Measure.pi_singleton]; simp [ψ₁, z₁]
  have hae : ∀ᵐ z ∂Measure.pi ψ₁, z = z₁ := by
    have hcompl : (Measure.pi ψ₁) ({z₁}ᶜ) = 0 := by
      rw [measure_compl (measurableSet_singleton z₁) (measure_ne_top _ _), measure_univ,
        hsingleton, tsub_self]
    have hset : {z : Fin m → ℝ | ¬ z = z₁} = ({z₁}ᶜ) := by ext z; simp
    exact ae_iff.mpr (hset ▸ hcompl)
  have hbm_z₁ : decreasingOrderStat r z₁ = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra hlt; push Not at hlt
      have hle : decreasingOrderStat r z₁ ≤ decreasingOrderStat r z₁ := le_rfl
      rw [le_decreasingOrderStat_iff hr1 hrm] at hle
      obtain ⟨i, hi⟩ := Finset.card_pos.mp
        (lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1) hle)
      rw [Finset.mem_filter] at hi; dsimp only [z₁] at hi; linarith
    · rw [le_decreasingOrderStat_iff hr1 hrm]
      have hfilt : Finset.univ.filter (fun i : Fin m ↦ (1 : ℝ) ≤ z₁ i) = Finset.univ := by
        ext i; simp [z₁]
      rw [hfilt, Finset.card_univ, Fintype.card_fin]; exact hrm
  have hbm_eq : orderStatBenchmark r ψ₁ = 1 := by
    rw [orderStatBenchmark_apply]
    calc ∫ z, decreasingOrderStat r z ∂Measure.pi ψ₁
        = ∫ _, decreasingOrderStat r z₁ ∂Measure.pi ψ₁ :=
          integral_congr_ae (hae.mono fun z hz ↦ by rw [hz])
      _ = 1 := by simp [hbm_z₁]
  have hrew_le : momentStoppedReward pol ψ₁ ≤ 1 := by
    rw [momentStoppedReward_apply]
    calc ∫ z, onlineStoppedRewardOn (pol (fun i ↦ momentSeq (ψ₁ i))) z ∂Measure.pi ψ₁
        = ∫ _, onlineStoppedRewardOn (pol (fun i ↦ momentSeq (ψ₁ i))) z₁ ∂Measure.pi ψ₁ :=
          integral_congr_ae (hae.mono fun z hz ↦ by rw [hz])
      _ = onlineStoppedRewardOn (pol (fun i ↦ momentSeq (ψ₁ i))) z₁ := by simp
      _ = ∑ t : Fin m, onlineStopProbAt (pol (fun i ↦ momentSeq (ψ₁ i))) z₁ t := by
          rw [onlineStoppedRewardOn_apply]; simp [z₁]
      _ ≤ 1 := sum_onlineStopProbAt_le_one _ z₁
  have hguarantee := hpol ψ₁ hψ₁_adm
  rw [hbm_eq, mul_one] at hguarantee; exact hguarantee.trans hrew_le

private def prefixRestrict {t s : ℕ} (hs : s ≤ t) (h : Fin (t + 1) → ℝ) : Fin (s + 1) → ℝ :=
  fun r ↦ h ⟨r.1, by omega⟩

private lemma measurable_prefixRestrict {t s : ℕ} (hs : s ≤ t) : Measurable (prefixRestrict hs) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private lemma prefixRestrict_valuePrefix {m : ℕ} (z : Fin m → ℝ) {t s : Fin m}
    (hs : s.1 ≤ t.1) : prefixRestrict hs (valuePrefix t z) = valuePrefix s z := by
  ext r; simp [prefixRestrict, valuePrefix_apply]

private def reachProb {m : ℕ} (τ : OnlineStoppingRule m) (t : Fin m)
    (h : Fin (t.1 + 1) → ℝ) : ℝ :=
  ∏ s : Fin t.1, (1 - τ.stopProb ⟨s.1, by omega⟩ (prefixRestrict (Nat.le_of_lt s.2) h))

private lemma measurable_reachProb {m : ℕ} (τ : OnlineStoppingRule m) (t : Fin m) :
    Measurable (reachProb τ t) :=
  Finset.measurable_prod _ fun _ _ ↦
    measurable_const.sub ((τ.measurable_stopProb _).comp (measurable_prefixRestrict _))

private lemma reachProb_nonneg {m : ℕ} (τ : OnlineStoppingRule m) (t : Fin m)
    (h : Fin (t.1 + 1) → ℝ) : 0 ≤ reachProb τ t h :=
  Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (τ.stopProb_mem_Icc _ _).2

private lemma reachProb_valuePrefix {m : ℕ} (τ : OnlineStoppingRule m) (z : Fin m → ℝ) (t : Fin m) :
    reachProb τ t (valuePrefix t z) =
      ∏ s ∈ Finset.univ.filter (· < t), (1 - τ.stopProb s (valuePrefix s z)) := by
  rw [reachProb]
  refine Finset.prod_bij (fun (s : Fin t.1) _ ↦ (⟨s.1, by omega⟩ : Fin m))
    (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr s.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
    (fun u hu ↦ ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun s _ ↦ by rw [prefixRestrict_valuePrefix])

private def reachSum {m N : ℕ} (rule : Fin N → OnlineStoppingRule m) (t : Fin m)
    (h : Fin (t.1 + 1) → ℝ) : ℝ := ∑ j : Fin N, reachProb (rule j) t h

private def stopSum {m N : ℕ} (rule : Fin N → OnlineStoppingRule m) (t : Fin m)
    (h : Fin (t.1 + 1) → ℝ) : ℝ := ∑ j : Fin N, reachProb (rule j) t h * (rule j).stopProb t h

private noncomputable def mixRules {m N : ℕ} (rule : Fin N → OnlineStoppingRule m) :
    OnlineStoppingRule m where
  stopProb t h := if reachSum rule t h = 0 then 0 else stopSum rule t h / reachSum rule t h
  measurable_stopProb t := by
    have hreach : Measurable (reachSum rule t) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_reachProb (rule j) t
    have hstop : Measurable (stopSum rule t) :=
      Finset.measurable_sum _ fun j _ ↦
        (measurable_reachProb (rule j) t).mul ((rule j).measurable_stopProb t)
    exact Measurable.ite (measurableSet_eq_fun hreach measurable_const) measurable_const
      (hstop.div hreach)
  stopProb_mem_Icc t h := by
    split_ifs with h0
    · norm_num
    · have hnn : ∀ j : Fin N, 0 ≤ reachProb (rule j) t h := fun j ↦ reachProb_nonneg (rule j) t h
      have hreach_pos : 0 < reachSum rule t h :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hnn j) (Ne.symm h0)
      have hstop_nn : 0 ≤ stopSum rule t h :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn j) ((rule j).stopProb_mem_Icc t h).1
      have hstop_le : stopSum rule t h ≤ reachSum rule t h :=
        Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hnn j) ((rule j).stopProb_mem_Icc t h).2
      exact ⟨div_nonneg hstop_nn hreach_pos.le, (div_le_one hreach_pos).mpr hstop_le⟩

private lemma reach_mixRules {m N : ℕ} (hN : 0 < N) (rule : Fin N → OnlineStoppingRule m)
    (z : Fin m → ℝ) :
    ∀ k : ℕ, ∀ t : Fin m, t.1 = k →
      (∏ s ∈ Finset.univ.filter (· < t), (1 - (mixRules rule).stopProb s (valuePrefix s z))) =
        (1 / (N : ℝ)) * reachSum rule t (valuePrefix t z) := by
  intro k; induction k with
  | zero =>
      intro t ht
      have hfilt : Finset.univ.filter (· < t) = ∅ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rw [Fin.lt_def, ht]; exact Nat.not_lt_zero s.1
      have hreach_j : ∀ j : Fin N, reachProb (rule j) t (valuePrefix t z) = 1 := fun j ↦ by
        rw [reachProb_valuePrefix, hfilt, Finset.prod_empty]
      rw [hfilt, Finset.prod_empty, reachSum]
      simp_rw [hreach_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      field_simp
  | succ k ih =>
      intro t ht; let t₀ : Fin m := ⟨k, by omega⟩
      have hfilt : Finset.univ.filter (· < t) = insert t₀ (Finset.univ.filter (· < t₀)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff, t₀]; omega
      have ht₀_not : t₀ ∉ Finset.univ.filter (· < t₀) := by simp
      have hreach_succ : ∀ j : Fin N,
          reachProb (rule j) t (valuePrefix t z) =
            reachProb (rule j) t₀ (valuePrefix t₀ z) *
              (1 - (rule j).stopProb t₀ (valuePrefix t₀ z)) := fun j ↦ by
        rw [reachProb_valuePrefix, reachProb_valuePrefix, hfilt, Finset.prod_insert ht₀_not,
          mul_comm]
      rw [hfilt, Finset.prod_insert ht₀_not, mul_comm (1 - _), ih t₀ rfl]
      change ((1 / (N : ℝ)) * reachSum rule t₀ (valuePrefix t₀ z)) *
          (1 - if reachSum rule t₀ (valuePrefix t₀ z) = 0 then 0
            else stopSum rule t₀ (valuePrefix t₀ z) / reachSum rule t₀ (valuePrefix t₀ z)) =
        (1 / (N : ℝ)) * reachSum rule t (valuePrefix t z)
      by_cases hzero : reachSum rule t₀ (valuePrefix t₀ z) = 0
      · have hall_zero : ∀ j : Fin N, reachProb (rule j) t₀ (valuePrefix t₀ z) = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
            (fun j _ ↦ reachProb_nonneg (rule j) t₀ (valuePrefix t₀ z))).mp hzero
          exact fun j ↦ this j (Finset.mem_univ j)
        have hreach_t0 : reachSum rule t (valuePrefix t z) = 0 := by
          rw [reachSum]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [hreach_succ j, hall_zero j, zero_mul]
        simp [hzero, hreach_t0]
      · simp only [hzero, ↓reduceIte]
        have hdiff : reachSum rule t₀ (valuePrefix t₀ z) - stopSum rule t₀ (valuePrefix t₀ z) =
            reachSum rule t (valuePrefix t z) := by
          rw [reachSum, stopSum, ← Finset.sum_sub_distrib, reachSum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hreach_succ j]; ring
        rw [← hdiff]; field_simp [hzero]

private lemma onlineStoppedRewardOn_mixRules {m N : ℕ} (hN : 0 < N)
    (rule : Fin N → OnlineStoppingRule m) (z : Fin m → ℝ) :
    onlineStoppedRewardOn (mixRules rule) z =
      (1 / (N : ℝ)) * ∑ j : Fin N, onlineStoppedRewardOn (rule j) z := by
  have hstop : ∀ t : Fin m,
      onlineStopProbAt (mixRules rule) z t =
        (1 / (N : ℝ)) * ∑ j : Fin N, onlineStopProbAt (rule j) z t := by
    intro t; rw [onlineStopProbAt_apply, reach_mixRules hN rule z t.1 t rfl]
    change ((1 / (N : ℝ)) * reachSum rule t (valuePrefix t z)) *
        (if reachSum rule t (valuePrefix t z) = 0 then 0
          else stopSum rule t (valuePrefix t z) / reachSum rule t (valuePrefix t z)) =
      (1 / (N : ℝ)) * ∑ j : Fin N, onlineStopProbAt (rule j) z t
    have hrhs : ∑ j : Fin N, onlineStopProbAt (rule j) z t = stopSum rule t (valuePrefix t z) := by
      rw [stopSum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [onlineStopProbAt_apply, reachProb_valuePrefix]
    rw [hrhs]
    by_cases hzero : reachSum rule t (valuePrefix t z) = 0
    · have hall_zero : ∀ j : Fin N, reachProb (rule j) t (valuePrefix t z) = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (fun j _ ↦ reachProb_nonneg (rule j) t (valuePrefix t z))).mp hzero
        exact fun j ↦ this j (Finset.mem_univ j)
      have hstop_zero : stopSum rule t (valuePrefix t z) = 0 := by
        rw [stopSum]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hall_zero j, zero_mul]
      simp [hzero, hstop_zero]
    · simp only [hzero, ↓reduceIte]; field_simp [hzero]
  simp_rw [onlineStoppedRewardOn_apply, hstop, mul_left_comm (z _)]
  rw [← Finset.mul_sum]; congr 1
  simp_rw [Finset.mul_sum]; exact Finset.sum_comm

private noncomputable def detRule {m : ℕ} (i₀ : Fin m) : OnlineStoppingRule m where
  stopProb t _ := if t = i₀ then 1 else 0
  measurable_stopProb _ := measurable_const
  stopProb_mem_Icc t _ := by split_ifs <;> norm_num

private lemma onlineStoppedRewardOn_detRule {m : ℕ} (i₀ : Fin m) (z : Fin m → ℝ) :
    onlineStoppedRewardOn (detRule i₀) z = z i₀ := by
  rw [onlineStoppedRewardOn_apply]
  refine (Finset.sum_eq_single i₀ (fun t _ ht ↦ by simp [onlineStopProbAt_apply, detRule, ht])
    (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot)).trans ?_
  have hprod :
      ∏ s ∈ Finset.univ.filter (· < i₀), (1 - (detRule i₀).stopProb s (valuePrefix s z)) = 1 :=
    Finset.prod_eq_one fun s hs ↦ by
      have hne : s ≠ i₀ := ne_of_lt (Finset.mem_filter.mp hs).2; simp [detRule, hne]
  rw [onlineStopProbAt_apply, hprod, one_mul]; simp [detRule]

private noncomputable def threshRule {m : ℕ} (T : ℝ) : OnlineStoppingRule m where
  stopProb t h := if T ≤ h ⟨t.1, Nat.lt_succ_self t.1⟩ then 1 else 0
  measurable_stopProb t := Measurable.ite
    (measurableSet_le measurable_const
      (measurable_pi_apply (⟨t.1, Nat.lt_succ_self t.1⟩ : Fin (t.1 + 1))))
    measurable_const measurable_const
  stopProb_mem_Icc _ _ := by split_ifs <;> norm_num

private lemma onlineStopProbAt_threshRule {m : ℕ} (T : ℝ) (z : Fin m → ℝ) (t : Fin m) :
    onlineStopProbAt (threshRule T) z t =
      (∏ s ∈ Finset.univ.filter (· < t), (if z s < T then (1 : ℝ) else 0)) *
        (if T ≤ z t then 1 else 0) := by
  rw [onlineStopProbAt_apply]
  have hstop : ∀ u : Fin m, (threshRule T).stopProb u (valuePrefix u z) =
      if T ≤ z u then 1 else 0 := fun u ↦ by dsimp only [threshRule]; rw [valuePrefix_apply]
  rw [hstop t]; congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [hstop s]; split_ifs with h1 h2 <;> linarith

private lemma threshRule_ge_of_exists {m : ℕ} {T : ℝ} {z : Fin m → ℝ}
    (hz : ∀ i : Fin m, 0 ≤ z i) (hex : ∃ t : Fin m, T ≤ z t) :
    T ≤ onlineStoppedRewardOn (threshRule T) z := by
  let S : Finset (Fin m) := Finset.univ.filter (fun t ↦ T ≤ z t)
  have hS : S.Nonempty := by
    rcases hex with ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let t₀ : Fin m := S.min' hS
  have hT_le : T ≤ z t₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hprob_t₀ : onlineStopProbAt (threshRule T) z t₀ = 1 := by
    rw [onlineStopProbAt_threshRule]
    have hprod : ∏ s ∈ Finset.univ.filter (· < t₀), (if z s < T then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun s hs ↦ by
        have hnot : s ∉ S :=
          fun hsS ↦ not_le_of_gt (Finset.mem_filter.mp hs).2 (Finset.min'_le S s hsS)
        rw [Finset.mem_filter] at hnot; push Not at hnot; simp [hnot (Finset.mem_univ s)]
    simp [hprod, hT_le]
  rw [onlineStoppedRewardOn_apply]
  have hterm := Finset.single_le_sum
    (fun t _ ↦ mul_nonneg (hz t) (onlineStopProbAt_nonneg (threshRule T) z t)) (Finset.mem_univ t₀)
  rw [hprob_t₀, mul_one] at hterm; exact hT_le.trans hterm

private lemma integral_mul_onlineStopProbAt_threshRule {m : ℕ} (T : ℝ)
    {ψ : Fin m → Measure ℝ} (hψ : IsAdmissibleProductInstance m ψ) (t : Fin m) :
    ∫ z : Fin m → ℝ, z t * onlineStopProbAt (threshRule T) z t ∂Measure.pi ψ =
      (∏ s : {s : Fin m // s < t}, (ψ s.1).real (Iio T)) *
        ∫ y : ℝ, (if T ≤ y then y else 0) ∂ψ t := by
  have hψ' := isAdmissibleProductInstance_iff.mp hψ
  have _ : ∀ i : Fin m, IsProbabilityMeasure (ψ i) := fun i ↦ (hψ' i).1.isProbabilityMeasure
  let p : Fin m → Prop := fun s ↦ s < t
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) p
  have hmp := measurePreserving_piEquivPiSubtypeProd ψ p
  let f₁ : ({s : Fin m // p s} → ℝ) → ℝ := fun u ↦ ∏ s : {s // p s}, if u s < T then 1 else 0
  have ht_not : ¬ p t := lt_irrefl t
  let f₂ : ({s : Fin m // ¬ p s} → ℝ) → ℝ :=
    fun v ↦ if T ≤ v ⟨t, ht_not⟩ then v ⟨t, ht_not⟩ else 0
  have heq_fun : ∀ z : Fin m → ℝ,
      z t * onlineStopProbAt (threshRule T) z t = f₁ (e z).1 * f₂ (e z).2 := by
    intro z; rw [onlineStopProbAt_threshRule]
    have hprod_sub :
        (∏ s ∈ Finset.univ.filter (· < t), (if z s < T then (1 : ℝ) else 0)) = f₁ (e z).1 := by
      dsimp only [f₁]; rw [MeasurableEquiv.piEquivPiSubtypeProd_apply]
      refine (Finset.prod_bij (fun (s : {s : Fin m // p s}) _ ↦ s.1)
        (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun s hs ↦ ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl).symm
    have hf₂_eq : z t * (if T ≤ z t then 1 else 0) = f₂ (e z).2 := by
      dsimp only [f₂]; rw [MeasurableEquiv.piEquivPiSubtypeProd_apply]
      dsimp only; split_ifs <;> ring
    calc z t * ((∏ s ∈ Finset.univ.filter (· < t), if z s < T then (1 : ℝ) else 0) *
            if T ≤ z t then 1 else 0)
        = (∏ s ∈ Finset.univ.filter (· < t), if z s < T then (1 : ℝ) else 0) *
            (z t * if T ≤ z t then 1 else 0) := by ring
      _ = f₁ (e z).1 * f₂ (e z).2 := by rw [hprod_sub, hf₂_eq]
  simp_rw [heq_fun]
  rw [hmp.integral_comp' (fun w ↦ f₁ w.1 * f₂ w.2), integral_prod_mul]
  congr 1
  · have hind : f₁ = (Set.univ.pi (fun _ : {s : Fin m // p s} ↦ Iio T)).indicator 1 := by
      ext u; dsimp only [f₁]
      by_cases hu : u ∈ Set.univ.pi (fun _ : {s : Fin m // p s} ↦ Iio T)
      · rw [Set.indicator_of_mem hu]
        exact Finset.prod_eq_one fun s _ ↦ by
          have hs : u s < T := hu s (Set.mem_univ s); simp only [hs, ↓reduceIte]
      · rw [Set.indicator_of_notMem hu]
        simp only [Set.mem_univ_pi, Set.mem_Iio, not_forall, not_lt] at hu
        obtain ⟨s₀, hs₀⟩ := hu
        exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [not_lt_of_ge hs₀])
    rw [hind, integral_indicator_one (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio),
      measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  · exact integral_eval_pi (fun s : {s : Fin m // ¬ p s} ↦ (hψ' s.1).1.isProbabilityMeasure)
      (Measurable.ite measurableSet_Ici measurable_id measurable_const)
      (⟨t, ht_not⟩ : {s : Fin m // ¬ p s})

private lemma integral_threshRule_ge_of_le_half {m : ℕ} (hm : 1 ≤ m) (T : ℝ)
    {ψ : Fin m → Measure ℝ} (hψ : IsAdmissibleProductInstance m ψ)
    (hq : (Measure.pi ψ).real {z : Fin m → ℝ | ∃ t : Fin m, T ≤ z t} ≤ 1 / 2) :
    (1 / 2 : ℝ) * ∫ z : Fin m → ℝ,
          (if T ≤ decreasingOrderStat 1 z then decreasingOrderStat 1 z else 0) ∂Measure.pi ψ ≤
      ∫ z : Fin m → ℝ, onlineStoppedRewardOn (threshRule T) z ∂Measure.pi ψ := by
  have hψ' := isAdmissibleProductInstance_iff.mp hψ
  have hprob : ∀ i : Fin m, IsProbabilityMeasure (ψ i) := fun i ↦ (hψ' i).1.isProbabilityMeasure
  have _ : IsProbabilityMeasure (Measure.pi ψ) := hψ.isProbabilityMeasure_pi
  let E : Set (Fin m → ℝ) := {z : Fin m → ℝ | ∃ t : Fin m, T ≤ z t}
  have hE_meas : MeasurableSet E := by
    have hEq : E = ⋃ t : Fin m, (Function.eval t) ⁻¹' Ici T := by ext z; simp [E]
    rw [hEq]; exact MeasurableSet.iUnion fun t ↦ measurableSet_Ici.preimage (measurable_pi_apply t)
  have hcompl : Eᶜ = Set.univ.pi (fun _ : Fin m ↦ Iio T) := by ext z; simp [E]
  have hprod_all : 1 - (Measure.pi ψ).real E = ∏ s : Fin m, (ψ s).real (Iio T) := by
    have h1 : (Measure.pi ψ).real Set.univ = 1 := by simp [measureReal_def]
    rw [← h1, ← measureReal_compl hE_meas, hcompl, measureReal_def, Measure.pi_pi,
      ENNReal.toReal_prod]; rfl
  have hprod_ge : ∀ t : Fin m, 1 / 2 ≤ ∏ s : {s : Fin m // s < t}, (ψ s.1).real (Iio T) := by
    intro t
    have hfac := Fintype.prod_subtype_mul_prod_subtype (fun s : Fin m ↦ s < t)
      (fun s ↦ (ψ s).real (Iio T))
    have h1 : 0 ≤ ∏ s : {s : Fin m // s < t}, (ψ s.1).real (Iio T) :=
      Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
    have h2 : ∏ s : {s : Fin m // ¬ s < t}, (ψ s.1).real (Iio T) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ measureReal_nonneg) fun _ _ ↦ measureReal_le_one
    have hsub : 1 - (Measure.pi ψ).real E ≤
        ∏ s : {s : Fin m // s < t}, (ψ s.1).real (Iio T) := by
      rw [hprod_all, ← hfac]; exact mul_le_of_le_one_right h1 h2
    linarith
  have hcoord_ge : ∀ t : Fin m,
      (1 / 2 : ℝ) * ∫ z : Fin m → ℝ, (if T ≤ z t then z t else 0) ∂Measure.pi ψ ≤
        ∫ z : Fin m → ℝ, z t * onlineStopProbAt (threshRule T) z t ∂Measure.pi ψ := by
    intro t
    rw [integral_mul_onlineStopProbAt_threshRule T hψ t,
      integral_eval_pi hprob (f := fun y : ℝ ↦ if T ≤ y then y else 0)
        (Measurable.ite measurableSet_Ici measurable_id measurable_const) t]
    have hg_nn : 0 ≤ ∫ y : ℝ, (if T ≤ y then y else 0) ∂ψ t := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [(hψ' t).1.ae_nonneg] with y hy; split_ifs <;> [exact hy; exact le_rfl]
    exact mul_le_mul_of_nonneg_right (hprod_ge t) hg_nn
  have hint_g : ∀ t : Fin m,
      Integrable (fun z : Fin m → ℝ ↦ if T ≤ z t then z t else 0) (Measure.pi ψ) :=
    integrable_if_ge_pi T hψ
  have hint_stop : ∀ t : Fin m,
      Integrable (fun z : Fin m → ℝ ↦ z t * onlineStopProbAt (threshRule T) z t)
        (Measure.pi ψ) := by
    intro t
    refine (integrable_eval_pi hprob (fun j ↦ (hψ' j).2.integrable_id) t).mono'
      ((measurable_pi_apply t).mul
        (measurable_onlineStopProbAt (threshRule T) t)).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hz t) (onlineStopProbAt_nonneg _ z t))]
    exact mul_le_of_le_one_right (hz t) (onlineStopProbAt_le_one _ z t)
  have hsum_ge :
      (1 / 2 : ℝ) * ∫ z : Fin m → ℝ, (∑ t : Fin m, if T ≤ z t then z t else 0) ∂Measure.pi ψ ≤
        ∫ z : Fin m → ℝ, onlineStoppedRewardOn (threshRule T) z ∂Measure.pi ψ := by
    rw [integral_finsetSum Finset.univ fun t _ ↦ hint_g t, Finset.mul_sum]
    simp_rw [onlineStoppedRewardOn_def]
    rw [integral_finsetSum Finset.univ fun t _ ↦ hint_stop t]
    exact Finset.sum_le_sum fun t _ ↦ hcoord_ge t
  have htop_le :
      ∫ z : Fin m → ℝ,
          (if T ≤ decreasingOrderStat 1 z then decreasingOrderStat 1 z else 0) ∂Measure.pi ψ ≤
        ∫ z : Fin m → ℝ, (∑ t : Fin m, if T ≤ z t then z t else 0) ∂Measure.pi ψ := by
    refine integral_mono_ae (integrable_if_bm_mem hm measurableSet_Ici (S := Set.Ici T) hψ)
      (integrable_finsetSum Finset.univ fun t _ ↦ hint_g t) ?_
    filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz
    have hterm_nn : ∀ t : Fin m, 0 ≤ if T ≤ z t then z t else 0 := fun t ↦ by
      split_ifs <;> [exact hz t; exact le_rfl]
    split_ifs with hmem
    · have hle : decreasingOrderStat 1 z ≤ decreasingOrderStat 1 z := le_rfl
      rw [le_decreasingOrderStat_iff le_rfl hm] at hle
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hle)
      rw [Finset.mem_filter] at ht₀
      have hT_zt₀ : T ≤ z t₀ := hmem.trans ht₀.2
      have hsingle := Finset.single_le_sum (fun t _ ↦ hterm_nn t) (Finset.mem_univ t₀)
      simp only [hT_zt₀, ↓reduceIte] at hsingle; exact ht₀.2.trans hsingle
    · exact Finset.sum_nonneg fun t _ ↦ hterm_nn t
  linarith

private lemma integral_threshRule_Ico_bound {m : ℕ} (hm : 1 ≤ m) {T U : ℝ} (hT : 0 ≤ T)
    (hTU : U ≤ 2 * T) {ψ : Fin m → Measure ℝ} (hψ : IsAdmissibleProductInstance m ψ) :
    ∫ z : Fin m → ℝ,
        (if decreasingOrderStat 1 z ∈ Set.Ico T U then decreasingOrderStat 1 z else 0)
        ∂Measure.pi ψ ≤
      4 * ∫ z : Fin m → ℝ, onlineStoppedRewardOn (threshRule T) z ∂Measure.pi ψ := by
  have hψ' := isAdmissibleProductInstance_iff.mp hψ
  have _ : ∀ i : Fin m, IsProbabilityMeasure (ψ i) := fun i ↦ (hψ' i).1.isProbabilityMeasure
  have _ : IsProbabilityMeasure (Measure.pi ψ) := hψ.isProbabilityMeasure_pi
  let E : Set (Fin m → ℝ) := {z : Fin m → ℝ | ∃ t : Fin m, T ≤ z t}
  let q : ℝ := (Measure.pi ψ).real E
  have hE_meas : MeasurableSet E := by
    have hEq : E = ⋃ t : Fin m, (Function.eval t) ⁻¹' Ici T := by ext z; simp [E]
    rw [hEq]; exact MeasurableSet.iUnion fun t ↦ measurableSet_Ici.preimage (measurable_pi_apply t)
  have hint_rew := integrable_onlineStoppedRewardOn (threshRule T) hψ
  have hrew_nn : 0 ≤ᵐ[Measure.pi ψ] onlineStoppedRewardOn (threshRule T) := by
    filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz
    rw [onlineStoppedRewardOn_apply]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hz t) (onlineStopProbAt_nonneg _ z t)
  have hIco_int := integrable_if_bm_mem hm measurableSet_Ico (S := Set.Ico T U) hψ
  rcases le_or_gt (1 / 2 : ℝ) q with hq | hq
  · have hIco_le :
        ∫ z : Fin m → ℝ,
            (if decreasingOrderStat 1 z ∈ Set.Ico T U then decreasingOrderStat 1 z else 0)
            ∂Measure.pi ψ ≤ 2 * T := by
      calc ∫ z : Fin m → ℝ,
              (if decreasingOrderStat 1 z ∈ Set.Ico T U then decreasingOrderStat 1 z else 0)
              ∂Measure.pi ψ
          ≤ ∫ _ : Fin m → ℝ, (2 * T : ℝ) ∂Measure.pi ψ :=
            integral_mono hIco_int (integrable_const _) fun z ↦ by
              split_ifs with hmem <;> [exact hmem.2.le.trans hTU; linarith]
        _ = 2 * T := by simp
    have hind_le :
        E.indicator (fun _ : Fin m → ℝ ↦ T) ≤ᵐ[Measure.pi ψ]
          onlineStoppedRewardOn (threshRule T) := by
      filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz
      by_cases hzE : z ∈ E
      · rw [Set.indicator_of_mem hzE]; exact threshRule_ge_of_exists hz hzE
      · rw [Set.indicator_of_notMem hzE, onlineStoppedRewardOn_apply]
        exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hz t) (onlineStopProbAt_nonneg _ z t)
    have hT_le : T * q ≤ ∫ z, onlineStoppedRewardOn (threshRule T) z ∂Measure.pi ψ := by
      calc T * q = ∫ z, E.indicator (fun _ : Fin m → ℝ ↦ T) z ∂Measure.pi ψ := by
            rw [integral_indicator_const T hE_meas, smul_eq_mul, mul_comm]
        _ ≤ ∫ z, onlineStoppedRewardOn (threshRule T) z ∂Measure.pi ψ :=
            integral_mono_ae ((integrable_const T).indicator hE_meas) hint_rew hind_le
    have hhalf_T : T / 2 ≤ T * q :=
      (by ring : T / 2 = T * (1 / 2)) ▸ mul_le_mul_of_nonneg_left hq hT
    linarith
  · have hIco_le_ge :
        ∫ z : Fin m → ℝ,
            (if decreasingOrderStat 1 z ∈ Set.Ico T U then decreasingOrderStat 1 z else 0)
            ∂Measure.pi ψ ≤
          ∫ z : Fin m → ℝ,
            (if T ≤ decreasingOrderStat 1 z then decreasingOrderStat 1 z else 0)
            ∂Measure.pi ψ := by
      refine integral_mono_ae hIco_int
        (integrable_if_bm_mem hm measurableSet_Ici (S := Set.Ici T) hψ) ?_
      filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz
      have hnn := decreasingOrderStat_nonneg_of_forall le_rfl hm hz
      split_ifs with h1 h2 <;> [exact le_rfl; exact False.elim (h2 h1.1); exact hnn; exact le_rfl]
    have hge_half := integral_threshRule_ge_of_le_half hm T hψ hq.le
    have hrew_nn' : 0 ≤ ∫ z, onlineStoppedRewardOn (threshRule T) z ∂Measure.pi ψ :=
      integral_nonneg_of_ae hrew_nn
    linarith

/-! ### Logarithmic Prophet Lower Bound -/

private lemma nat_clog_two_ineq {m : ℕ} (hm : 2 ≤ m) :
    (Real.log 2 / 16) / Real.log (m : ℝ) ≤ 1 / (4 * ((Nat.clog 2 m + 2 : ℕ) : ℝ)) := by
  let K : ℕ := Nat.clog 2 m
  have hK_pos : 0 < K := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  have hpow_lt : 2 ^ (K - 1) < m :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hK_pos zero_lt_one)
  have hlog_pow : ((K - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (m : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) (by exact_mod_cast hpow_lt)
  have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  rw [Nat.cast_sub hK_pos, Nat.cast_one] at hlog_pow
  have hsum : ((K : ℝ) + 2) * Real.log 2 ≤ 4 * Real.log (m : ℝ) := by linarith
  have hK2_pos : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hlogm_pos (by positivity),
    show ((K + 2 : ℕ) : ℝ) = (K : ℝ) + 2 by push_cast; ring]
  linarith

private lemma partition_Ico_sum {K : ℕ} {μMax μSum y : ℝ} (hy : 0 ≤ y)
    (hcover : 2 * μSum ≤ (2 : ℝ) ^ (K + 1) * μMax) :
    y ≤ (if y ∈ Set.Ico 0 (2 * μMax) then y else 0) +
      (∑ k : Fin K,
        if y ∈ Set.Ico ((2 : ℝ) ^ (k.1 + 1) * μMax) ((2 : ℝ) ^ (k.1 + 2) * μMax)
        then y else 0) +
      (if 2 * μSum ≤ y then y else 0) := by
  have h1_nn : 0 ≤ if y ∈ Set.Ico 0 (2 * μMax) then y else 0 := by split_ifs <;> linarith
  have h2_nn : 0 ≤ ∑ k : Fin K,
      if y ∈ Set.Ico ((2 : ℝ) ^ (k.1 + 1) * μMax) ((2 : ℝ) ^ (k.1 + 2) * μMax)
      then y else 0 := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
  have h3_nn : 0 ≤ if 2 * μSum ≤ y then y else 0 := by split_ifs <;> linarith
  by_cases hhigh : 2 * μSum ≤ y
  · have hle : y ≤ if 2 * μSum ≤ y then y else 0 := by simp [hhigh]
    linarith
  · have hlt_top : y < (2 : ℝ) ^ (K + 1) * μMax := (lt_of_not_ge hhigh).trans_le hcover
    have hstep : ∀ M : ℕ, y < (2 : ℝ) ^ (M + 1) * μMax →
        y ≤ (if y ∈ Set.Ico 0 (2 * μMax) then y else 0) +
          ∑ k ∈ Finset.range M,
            if y ∈ Set.Ico ((2 : ℝ) ^ (k + 1) * μMax) ((2 : ℝ) ^ (k + 2) * μMax)
            then y else 0 := by
      intro M; induction M with
      | zero =>
          intro hy0; rw [pow_one] at hy0
          simp only [Finset.range_zero, Finset.sum_empty, add_zero, Set.mem_Ico, hy, hy0,
            and_self, ↓reduceIte, le_rfl]
      | succ M ih =>
          intro hyM
          by_cases hy_prev : y < (2 : ℝ) ^ (M + 1) * μMax
          · have hih := ih hy_prev; rw [Finset.sum_range_succ]
            have hterm : 0 ≤ if y ∈ Set.Ico ((2 : ℝ) ^ (M + 1) * μMax)
                ((2 : ℝ) ^ (M + 2) * μMax) then y else 0 := by split_ifs <;> linarith
            linarith
          · have hmem : y ∈ Set.Ico ((2 : ℝ) ^ (M + 1) * μMax) ((2 : ℝ) ^ (M + 2) * μMax) :=
              ⟨le_of_not_gt hy_prev, hyM⟩
            rw [Finset.sum_range_succ]
            have h2' : 0 ≤ ∑ k ∈ Finset.range M,
                if y ∈ Set.Ico ((2 : ℝ) ^ (k + 1) * μMax) ((2 : ℝ) ^ (k + 2) * μMax)
                then y else 0 := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
            simp only [hmem, ↓reduceIte]; linarith
    have hK_res := hstep K hlt_top
    have hsum_fin := Fin.sum_univ_eq_sum_range (fun k ↦
      if y ∈ Set.Ico ((2 : ℝ) ^ (k + 1) * μMax) ((2 : ℝ) ^ (k + 2) * μMax) then y else 0) K
    linarith

private noncomputable def prophetMixPolicy (m : ℕ) (hm : 2 ≤ m) :
    MomentBasedStoppingPolicy m := fun M ↦
  let μ : Fin m → ℝ := fun i ↦ max 0 (M i 1)
  let iMax : Fin m := Classical.choose
    (Finset.exists_max_image Finset.univ μ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  let μMax : ℝ := μ iMax
  let μSum : ℝ := ∑ i : Fin m, μ i
  let K : ℕ := Nat.clog 2 m
  let rule : Fin (K + 2) → OnlineStoppingRule m := fun j ↦
    if j.1 = 0 then detRule iMax
    else if j.1 ≤ K then threshRule ((2 : ℝ) ^ j.1 * μMax)
    else threshRule (2 * μSum)
  mixRules rule

private lemma prophetMixPolicy_guarantee {m : ℕ} (hm : 2 ≤ m) :
    IsMomentProphetGuarantee m 1 (1 / (4 * ((Nat.clog 2 m + 2 : ℕ) : ℝ))) := by
  let K : ℕ := Nat.clog 2 m
  let N : ℕ := K + 2
  let α : ℝ := 1 / (4 * (N : ℝ))
  rw [isMomentProphetGuarantee_iff]
  refine ⟨by positivity, prophetMixPolicy m hm, fun ψ hψ ↦ ?_⟩
  have hψ' := isAdmissibleProductInstance_iff.mp hψ
  have hprob : ∀ i : Fin m, IsProbabilityMeasure (ψ i) := fun i ↦ (hψ' i).1.isProbabilityMeasure
  have _ : IsProbabilityMeasure (Measure.pi ψ) := hψ.isProbabilityMeasure_pi
  let M : Fin m → ℕ → ℝ := fun i ↦ momentSeq (ψ i)
  let μ : Fin m → ℝ := fun i ↦ max 0 (M i 1)
  have hex_max := Finset.exists_max_image Finset.univ μ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let iMax : Fin m := Classical.choose hex_max
  have hiMax_spec : ∀ i : Fin m, μ i ≤ μ iMax := fun i ↦
    (Classical.choose_spec hex_max).2 i (Finset.mem_univ i)
  let μMax : ℝ := μ iMax
  let μSum : ℝ := ∑ i : Fin m, μ i
  have hμ_eq : ∀ i : Fin m, μ i = ∫ y : ℝ, y ∂ψ i := fun i ↦ by
    have hm1 : M i 1 = ∫ y : ℝ, y ∂ψ i := by dsimp only [M]; rw [momentSeq_eq_integral]; simp
    have hnn : 0 ≤ ∫ y : ℝ, y ∂ψ i := integral_nonneg_of_ae (hψ' i).1.ae_nonneg
    dsimp only [μ]; rw [hm1, max_eq_right hnn]
  have hμ_nn : ∀ i : Fin m, 0 ≤ μ i := fun _ ↦ le_max_left _ _
  have hμMax_nn : 0 ≤ μMax := hμ_nn iMax
  let rule : Fin N → OnlineStoppingRule m := fun j ↦
    if j.1 = 0 then detRule iMax
    else if j.1 ≤ K then threshRule ((2 : ℝ) ^ j.1 * μMax)
    else threshRule (2 * μSum)
  have hmix_rew :
      momentStoppedReward (prophetMixPolicy m hm) ψ =
        (1 / (N : ℝ)) * ∑ j : Fin N, ∫ z, onlineStoppedRewardOn (rule j) z ∂Measure.pi ψ := by
    rw [momentStoppedReward_apply]
    change ∫ z, onlineStoppedRewardOn (prophetMixPolicy m hm M) z ∂Measure.pi ψ = _
    have hpol_eq : prophetMixPolicy m hm M = mixRules rule := rfl
    rw [hpol_eq]
    simp_rw [onlineStoppedRewardOn_mixRules (by omega : 0 < N) rule, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ integrable_onlineStoppedRewardOn (rule j) hψ]
  rw [hmix_rew]
  have hrew_nn : ∀ j : Fin N, 0 ≤ ∫ z, onlineStoppedRewardOn (rule j) z ∂Measure.pi ψ := fun j ↦ by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz
    rw [onlineStoppedRewardOn_apply]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hz t) (onlineStopProbAt_nonneg (rule j) z t)
  rcases eq_or_lt_of_le hμMax_nn with hzero | hpos
  · have hμ_zero : ∀ i : Fin m, ∫ y : ℝ, y ∂ψ i = 0 := fun i ↦ by
      rw [← hμ_eq i]; exact le_antisymm ((hiMax_spec i).trans hzero.symm.le) (hμ_nn i)
    have hbm_le : orderStatBenchmark 1 ψ ≤ 0 := by
      rw [orderStatBenchmark_apply]
      have hint_sum : Integrable (fun z : Fin m → ℝ ↦ ∑ i : Fin m, z i) (Measure.pi ψ) :=
        integrable_finsetSum Finset.univ fun i _ ↦
          integrable_eval_pi hprob (fun j ↦ (hψ' j).2.integrable_id) i
      calc ∫ z, decreasingOrderStat 1 z ∂Measure.pi ψ
          ≤ ∫ z, (∑ i : Fin m, z i) ∂Measure.pi ψ := by
            refine integral_mono_ae (integrable_decreasingOrderStat_pi le_rfl (by omega) hψ)
              hint_sum ?_
            filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz
            exact decreasingOrderStat_le_sum_of_forall le_rfl (by omega) hz
        _ = ∑ i : Fin m, ∫ y : ℝ, y ∂ψ i := by
            rw [integral_finsetSum Finset.univ fun i _ ↦
              integrable_eval_pi hprob (fun j ↦ (hψ' j).2.integrable_id) i]
            exact Finset.sum_congr rfl fun i _ ↦ integral_coord_pi hprob i
        _ = 0 := by simp [hμ_zero]
    have hbm_nn : 0 ≤ orderStatBenchmark 1 ψ := by
      rw [orderStatBenchmark_apply]
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz
      exact decreasingOrderStat_nonneg_of_forall le_rfl (by omega) hz
    rw [le_antisymm hbm_le hbm_nn, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hrew_nn j)
  · have hcover : 2 * μSum ≤ (2 : ℝ) ^ (K + 1) * μMax := by
      have hmK_r : (m : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
      have hsum_le : μSum ≤ (m : ℝ) * μMax :=
        (Finset.sum_le_sum fun i _ ↦ hiMax_spec i).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      calc 2 * μSum ≤ 2 * ((m : ℝ) * μMax) := by linarith
        _ ≤ 2 * ((2 : ℝ) ^ K * μMax) := by gcongr
        _ = (2 : ℝ) ^ (K + 1) * μMax := by rw [pow_succ']; ring
    have hrule0 : rule ⟨0, by omega⟩ = detRule iMax := by simp [rule]
    have hrule0_val : ∫ z, onlineStoppedRewardOn (rule ⟨0, by omega⟩) z ∂Measure.pi ψ = μMax := by
      rw [hrule0]; simp_rw [onlineStoppedRewardOn_detRule]
      rw [integral_coord_pi hprob iMax]; exact (hμ_eq iMax).symm
    have hpiece0 :
        ∫ z : Fin m → ℝ,
            (if decreasingOrderStat 1 z ∈ Set.Ico 0 (2 * μMax)
              then decreasingOrderStat 1 z else 0) ∂Measure.pi ψ ≤
          4 * ∫ z, onlineStoppedRewardOn (rule ⟨0, by omega⟩) z ∂Measure.pi ψ := by
      rw [hrule0_val]
      calc ∫ z : Fin m → ℝ,
              (if decreasingOrderStat 1 z ∈ Set.Ico 0 (2 * μMax)
                then decreasingOrderStat 1 z else 0) ∂Measure.pi ψ
          ≤ ∫ _ : Fin m → ℝ, (2 * μMax : ℝ) ∂Measure.pi ψ :=
            integral_mono (integrable_if_bm_mem (by omega) measurableSet_Ico
              (S := Set.Ico 0 (2 * μMax)) hψ) (integrable_const _) fun z ↦ by
                split_ifs with hmem <;> [exact hmem.2.le; linarith]
        _ = 2 * μMax := by simp
        _ ≤ 4 * μMax := by linarith
    have hpieceK : ∀ k : Fin K,
        ∫ z : Fin m → ℝ,
            (if decreasingOrderStat 1 z ∈
                Set.Ico ((2 : ℝ) ^ (k.1 + 1) * μMax) ((2 : ℝ) ^ (k.1 + 2) * μMax)
              then decreasingOrderStat 1 z else 0) ∂Measure.pi ψ ≤
          4 * ∫ z, onlineStoppedRewardOn (rule ⟨k.1 + 1, by omega⟩) z ∂Measure.pi ψ := by
      intro k
      have hleK : k.1 + 1 ≤ K := by omega
      have hrulek : rule ⟨k.1 + 1, by omega⟩ = threshRule ((2 : ℝ) ^ (k.1 + 1) * μMax) := by
        dsimp only [rule]; simp [hleK]
      rw [hrulek]
      refine integral_threshRule_Ico_bound (by omega) (by positivity) ?_ hψ
      rw [pow_succ']; ring_nf; exact le_rfl
    have hpieceTop :
        ∫ z : Fin m → ℝ,
            (if 2 * μSum ≤ decreasingOrderStat 1 z then decreasingOrderStat 1 z else 0)
            ∂Measure.pi ψ ≤
          4 * ∫ z, onlineStoppedRewardOn (rule ⟨K + 1, by omega⟩) z ∂Measure.pi ψ := by
      have hnotK : ¬ K + 1 ≤ K := by omega
      have hruleTop : rule ⟨K + 1, by omega⟩ = threshRule (2 * μSum) := by
        dsimp only [rule]; simp [hnotK]
      rw [hruleTop]
      have hμSum_pos : 0 < μSum := lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ ↦ hμ_nn i)
        (Finset.mem_univ iMax))
      have hint_sum : Integrable (fun z : Fin m → ℝ ↦ ∑ i : Fin m, z i) (Measure.pi ψ) :=
        integrable_finsetSum Finset.univ fun i _ ↦
          integrable_eval_pi hprob (fun j ↦ (hψ' j).2.integrable_id) i
      have hsum_nn : 0 ≤ᵐ[Measure.pi ψ] fun z : Fin m → ℝ ↦ ∑ i : Fin m, z i := by
        filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz
        exact Finset.sum_nonneg fun i _ ↦ hz i
      have hsum_int : ∫ z : Fin m → ℝ, (∑ i : Fin m, z i) ∂Measure.pi ψ = μSum := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_eval_pi hprob (fun j ↦ (hψ' j).2.integrable_id) i]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_coord_pi hprob i, hμ_eq i]
      have hmarkov_sum :
          (2 * μSum) * (Measure.pi ψ).real {z : Fin m → ℝ | 2 * μSum ≤ ∑ i : Fin m, z i} ≤ μSum :=
        (mul_meas_ge_le_integral_of_nonneg hsum_nn hint_sum (2 * μSum)).trans_eq hsum_int
      have hq_sum_le :
          (Measure.pi ψ).real {z : Fin m → ℝ | 2 * μSum ≤ ∑ i : Fin m, z i} ≤ 1 / 2 := by nlinarith
      have hsub_ae :
          {z : Fin m → ℝ | ∃ t : Fin m, 2 * μSum ≤ z t} ≤ᵐ[Measure.pi ψ]
            {z : Fin m → ℝ | 2 * μSum ≤ ∑ i : Fin m, z i} := by
        filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz ⟨t, ht⟩
        exact ht.trans (Finset.single_le_sum (fun i _ ↦ hz i) (Finset.mem_univ t))
      have hE_le : (Measure.pi ψ).real {z : Fin m → ℝ | ∃ t : Fin m, 2 * μSum ≤ z t} ≤ 1 / 2 :=
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans hq_sum_le
      have hge_half := integral_threshRule_ge_of_le_half (by omega) (2 * μSum) hψ hE_le
      have hrew_nn' : 0 ≤ ∫ z, onlineStoppedRewardOn (threshRule (2 * μSum)) z ∂Measure.pi ψ :=
        hruleTop ▸ hrew_nn ⟨K + 1, by omega⟩
      linarith
    have hbm_int := integrable_decreasingOrderStat_pi le_rfl (by omega : 1 ≤ m) hψ
    have hint_p0 := integrable_if_bm_mem (by omega : 1 ≤ m) measurableSet_Ico
      (S := Set.Ico 0 (2 * μMax)) hψ
    have hint_pk : ∀ k : Fin K,
        Integrable (fun z : Fin m → ℝ ↦
          if decreasingOrderStat 1 z ∈
              Set.Ico ((2 : ℝ) ^ (k.1 + 1) * μMax) ((2 : ℝ) ^ (k.1 + 2) * μMax)
          then decreasingOrderStat 1 z else 0) (Measure.pi ψ) := fun k ↦
      integrable_if_bm_mem (by omega : 1 ≤ m) measurableSet_Ico
        (S := Set.Ico ((2 : ℝ) ^ (k.1 + 1) * μMax) ((2 : ℝ) ^ (k.1 + 2) * μMax)) hψ
    have hint_ptop := integrable_if_bm_mem (by omega : 1 ≤ m) measurableSet_Ici
      (S := Set.Ici (2 * μSum)) hψ
    have hbm_split :
        orderStatBenchmark 1 ψ ≤
          4 * ∫ z, onlineStoppedRewardOn (rule ⟨0, by omega⟩) z ∂Measure.pi ψ +
            (∑ k : Fin K,
              4 * ∫ z, onlineStoppedRewardOn (rule ⟨k.1 + 1, by omega⟩) z ∂Measure.pi ψ) +
            4 * ∫ z, onlineStoppedRewardOn (rule ⟨K + 1, by omega⟩) z ∂Measure.pi ψ := by
      rw [orderStatBenchmark_apply]
      have hmono := integral_mono_ae hbm_int
        ((hint_p0.add (integrable_finsetSum Finset.univ fun k _ ↦ hint_pk k)).add hint_ptop)
        (by
          filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz
          exact partition_Ico_sum (decreasingOrderStat_nonneg_of_forall le_rfl (by omega) hz)
            hcover)
      simp_rw [Pi.add_apply] at hmono
      have h12 : Integrable (fun x : Fin m → ℝ ↦
          (if decreasingOrderStat 1 x ∈ Set.Ico 0 (2 * μMax) then decreasingOrderStat 1 x else 0) +
            ∑ k : Fin K, if decreasingOrderStat 1 x ∈
              Set.Ico ((2 : ℝ) ^ (k.1 + 1) * μMax) ((2 : ℝ) ^ (k.1 + 2) * μMax)
            then decreasingOrderStat 1 x else 0) (Measure.pi ψ) :=
        hint_p0.add (integrable_finsetSum Finset.univ fun k _ ↦ hint_pk k)
      rw [integral_add h12 hint_ptop,
        integral_add hint_p0 (integrable_finsetSum Finset.univ fun k _ ↦ hint_pk k),
        integral_finsetSum Finset.univ fun k _ ↦ hint_pk k] at hmono
      simp only [Set.mem_Ici] at hmono
      exact hmono.trans (add_le_add (add_le_add hpiece0 (Finset.sum_le_sum fun k _ ↦ hpieceK k))
        hpieceTop)
    have hsum_N :
        ∑ j : Fin N, ∫ z, onlineStoppedRewardOn (rule j) z ∂Measure.pi ψ =
          ∫ z, onlineStoppedRewardOn (rule ⟨0, by omega⟩) z ∂Measure.pi ψ +
            (∑ k : Fin K,
              ∫ z, onlineStoppedRewardOn (rule ⟨k.1 + 1, by omega⟩) z ∂Measure.pi ψ) +
            ∫ z, onlineStoppedRewardOn (rule ⟨K + 1, by omega⟩) z ∂Measure.pi ψ := by
      have h1 :
          ∑ j : Fin (K + 2), ∫ z, onlineStoppedRewardOn (rule j) z ∂Measure.pi ψ =
            (∑ j : Fin (K + 1),
              ∫ z, onlineStoppedRewardOn (rule j.castSucc) z ∂Measure.pi ψ) +
              ∫ z, onlineStoppedRewardOn (rule ⟨K + 1, by omega⟩) z ∂Measure.pi ψ := by
        rw [Fin.sum_univ_castSucc]; rfl
      have h2 :
          ∑ j : Fin (K + 1),
              ∫ z, onlineStoppedRewardOn (rule j.castSucc) z ∂Measure.pi ψ =
            ∫ z, onlineStoppedRewardOn (rule ⟨0, by omega⟩) z ∂Measure.pi ψ +
              ∑ k : Fin K,
                ∫ z, onlineStoppedRewardOn (rule ⟨k.1 + 1, by omega⟩) z ∂Measure.pi ψ := by
        rw [Fin.sum_univ_succ]; rfl
      rw [h1, h2]
    have h4sum :
        4 * ∫ z, onlineStoppedRewardOn (rule ⟨0, by omega⟩) z ∂Measure.pi ψ +
          (∑ k : Fin K,
            4 * ∫ z, onlineStoppedRewardOn (rule ⟨k.1 + 1, by omega⟩) z ∂Measure.pi ψ) +
          4 * ∫ z, onlineStoppedRewardOn (rule ⟨K + 1, by omega⟩) z ∂Measure.pi ψ =
        4 * ∑ j : Fin N, ∫ z, onlineStoppedRewardOn (rule j) z ∂Measure.pi ψ := by
      rw [hsum_N]; simp_rw [← Finset.mul_sum]; ring
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have h4N0 : 4 * (N : ℝ) ≠ 0 := by positivity
    have hbm_4N :
        orderStatBenchmark 1 ψ ≤
          4 * (N : ℝ) *
            ((1 / (N : ℝ)) * ∑ j : Fin N, ∫ z, onlineStoppedRewardOn (rule j) z ∂Measure.pi ψ) :=
      (hbm_split.trans_eq h4sum).trans_eq (by field_simp)
    calc α * orderStatBenchmark 1 ψ
        ≤ α * (4 * (N : ℝ) *
            ((1 / (N : ℝ)) *
              ∑ j : Fin N, ∫ z, onlineStoppedRewardOn (rule j) z ∂Measure.pi ψ)) :=
          mul_le_mul_of_nonneg_left hbm_4N (by positivity)
      _ = (1 / (N : ℝ)) * ∑ j : Fin N, ∫ z, onlineStoppedRewardOn (rule j) z ∂Measure.pi ψ := by
          dsimp only [α]; rw [← mul_assoc, one_div_mul_cancel h4N0, one_mul]

/-- Explicit logarithmic lower bound at `m ≥ 2` for `momentProphetRatio m 1`. -/
theorem prophet_log_lowerbound_explicit {m : ℕ} (hm : 2 ≤ m) :
    (Real.log 2 / 16) / Real.log (m : ℝ) ≤ momentProphetRatio m 1 := by
  have hα_le : 1 / (4 * ((Nat.clog 2 m + 2 : ℕ) : ℝ)) ≤ momentProphetRatio m 1 := by
    rw [momentProphetRatio_apply]
    exact le_csSup (bddAbove_isMomentProphetGuarantee le_rfl (by omega : 1 ≤ m))
      (prophetMixPolicy_guarantee hm)
  exact (nat_clog_two_ineq hm).trans hα_le

/-- Self-contained logarithmic lower bound for the moment-based single-choice prophet guarantee
`\label{prop:log-lowerbound}`: there exist constants `a > 0` and `m_lb ≥ 2` such that
`a / Real.log m ≤ momentProphetRatio m 1` for every `m ≥ m_lb`. -/
theorem prophet_log_lowerbound :
    ∃ a > (0 : ℝ), ∃ m_lb ≥ (2 : ℕ),
      ∀ m ≥ m_lb, a / Real.log (m : ℝ) ≤ momentProphetRatio m 1 :=
  ⟨Real.log 2 / 16, div_pos (Real.log_pos (by norm_num)) (by norm_num), 2, le_rfl,
    fun _ hm ↦ prophet_log_lowerbound_explicit hm⟩

end Papers.arxiv_2609_31090
