module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Subhash Chand Bhoria, Pramod Eyyunni, Subhrangsu Santra, "On the number of missing integers in
partitions", arXiv:2604.12557, https://arxiv.org/abs/2604.12557. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.PiTopology

import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Analytic-to-Formal Power Series Transfer for Infinite $q$-Products

Transfers analytic $q$-series generating-function identities on small complex discs
$\lVert q \rVert < r$ of the form
$$\sum_{n=0}^{\infty} a_n q^n = \frac{(c_2 q; q)_\infty}{(c_1 q; q)_\infty}$$
to formal power series identities
$$\left(\sum_{n=0}^{\infty} a_n X^n\right) \prod_{n=0}^{\infty} (1 - c_1 X^{n+1}) =
\prod_{n=0}^{\infty} (1 - c_2 X^{n+1})$$
over `ℤ⟦X⟧` and over any Hausdorff commutative topological ring `R`.

## Main declarations

- `Papers.arxiv_2604_12557.powerSeries_mk_mul_tprod_eq_tprod_of_analytic`: transfer from a complex
  analytic
  disc identity to `ℤ⟦X⟧`.
- `Papers.arxiv_2604_12557.powerSeries_mk_mul_tprod_eq_tprod_ring`: functorial transfer via
  `Int.castRingHom R` to `R⟦X⟧` for any commutative topological ring `R` with `[T2Space R]`.

## Source correspondence

Supports the formal modular congruence proofs of Theorem 2.6 and
Theorem 3.7 in
`Missing_integers_BES.tex` (`arXiv:2604.12557`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open PowerSeries (C X)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2604_12557

private theorem dvd_one_sub_mul_X_pow {R : Type*} [CommRing R] (c : R) (d : ℕ) :
    ∀ i, i ∉ Finset.range (d + 1) →
      (X : R⟦X⟧) ^ (d + 1) ∣ (1 - C c * (X : R⟦X⟧) ^ (i + 1)) - 1 := by
  intro i hi
  have hle : d + 1 ≤ i + 1 := by
    have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
    omega
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hle) _)

private theorem hasProd_one_sub_mul_X_pow (R : Type*) [CommRing R] [TopologicalSpace R]
    (c : R) :
    Multipliable (fun n : ℕ ↦ (1 - C c * (X : R⟦X⟧) ^ (n + 1))) :=
  (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun d ↦ Finset.range (d + 1)) (dvd_one_sub_mul_X_pow c)).multipliable

private theorem coeff_tprod_one_sub_mul_X_pow_eq (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (c : R) {N n : ℕ} (hn : n ≤ N) :
    (∏' k : ℕ, (1 - C c * (X : R⟦X⟧) ^ (k + 1))).coeff n =
      (∏ k ∈ Finset.range (N + 1), (1 - C c * (X : R⟦X⟧) ^ (k + 1))).coeff n := by
  have hp := (hasProd_one_sub_mul_X_pow R c).hasProd
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hp
  have ht := hp n
  have hconst : Filter.Tendsto
      (fun s : Finset ℕ ↦ (∏ k ∈ s, (1 - C c * (X : R⟦X⟧) ^ (k + 1))).coeff n)
      Filter.atTop
      (nhds ((∏ k ∈ Finset.range (N + 1), (1 - C c * (X : R⟦X⟧) ^ (k + 1))).coeff n)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Finset.range (max (n + 1) (N + 1)))] with s hs
    have hdvd : (X : R⟦X⟧) ^ (n + 1) ∣
        (∏ k ∈ s, (1 - C c * (X : R⟦X⟧) ^ (k + 1))) -
          ∏ k ∈ Finset.range (N + 1), (1 - C c * (X : R⟦X⟧) ^ (k + 1)) := by
      have hsub : Finset.range (N + 1) ⊆ s :=
        (Finset.range_mono (le_max_right (n + 1) (N + 1))).trans hs
      exact PowerSeries.X_pow_dvd_iff.mpr fun k hk ↦ by
        rw [map_sub, sub_eq_zero]
        exact PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hsub
          fun i hi ↦ dvd_one_sub_mul_X_pow c k i fun hmem ↦
            (Finset.mem_sdiff.mp hi).2 (Finset.range_mono (by omega : k + 1 ≤ N + 1) hmem)
    have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  exact tendsto_nhds_unique ht hconst

private theorem isBigO_tsum_tail {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : Summable fun n : ℕ ↦ ‖a n‖ * r ^ n) (N : ℕ) :
    ∃ C > 0, ∀ q : ℂ, ‖q‖ ≤ r →
      ‖(∑' n : ℕ, a n * q ^ n) - ∑ n ∈ Finset.range (N + 1), a n * q ^ n‖ ≤
        C * ‖q‖ ^ (N + 1) := by
  have ha_shift : Summable fun k : ℕ ↦ ‖a (k + (N + 1))‖ * r ^ (k + (N + 1)) :=
    (summable_nat_add_iff (N + 1)).mpr ha
  have hdom : Summable fun k : ℕ ↦ ‖a (k + (N + 1))‖ * r ^ k := by
    refine (ha_shift.mul_right (r ^ (N + 1))⁻¹).congr fun k ↦ ?_
    rw [add_comm k (N + 1), pow_add]
    field_simp [pow_ne_zero (N + 1) hr.ne']
  have hnonneg : 0 ≤ ∑' k : ℕ, ‖a (k + (N + 1))‖ * r ^ k :=
    tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  refine ⟨(∑' k : ℕ, ‖a (k + (N + 1))‖ * r ^ k) + 1, by linarith, fun q hq ↦ ?_⟩
  have hqa : Summable fun n : ℕ ↦ a n * q ^ n := by
    refine Summable.of_norm_bounded ha fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hq n) (norm_nonneg _)
  rw [← hqa.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
  have htail_norm : Summable fun k : ℕ ↦ ‖a (k + (N + 1)) * q ^ (k + (N + 1))‖ :=
    (summable_nat_add_iff (N + 1)).mpr hqa.norm
  have hle_term : ∀ k : ℕ,
      ‖a (k + (N + 1)) * q ^ (k + (N + 1))‖ ≤ (‖a (k + (N + 1))‖ * r ^ k) * ‖q‖ ^ (N + 1) := by
    intro k
    rw [norm_mul, norm_pow, pow_add]
    calc ‖a (k + (N + 1))‖ * (‖q‖ ^ k * ‖q‖ ^ (N + 1))
        = (‖a (k + (N + 1))‖ * ‖q‖ ^ k) * ‖q‖ ^ (N + 1) := by ring
      _ ≤ (‖a (k + (N + 1))‖ * r ^ k) * ‖q‖ ^ (N + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hq k) (norm_nonneg _))
            (pow_nonneg (norm_nonneg q) (N + 1))
  calc ‖∑' k : ℕ, a (k + (N + 1)) * q ^ (k + (N + 1))‖
      ≤ ∑' k : ℕ, ‖a (k + (N + 1)) * q ^ (k + (N + 1))‖ := norm_tsum_le_tsum_norm htail_norm
    _ ≤ ∑' k : ℕ, (‖a (k + (N + 1))‖ * r ^ k) * ‖q‖ ^ (N + 1) :=
        htail_norm.tsum_le_tsum hle_term (hdom.mul_right _)
    _ = (∑' k : ℕ, ‖a (k + (N + 1))‖ * r ^ k) * ‖q‖ ^ (N + 1) := tsum_mul_right
    _ ≤ ((∑' k : ℕ, ‖a (k + (N + 1))‖ * r ^ k) + 1) * ‖q‖ ^ (N + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg q) (N + 1))

private theorem qPochhammerInf_mul_eq_tprod_one_sub (c : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (c * q) q = ∏' n : ℕ, (1 - c * q ^ (n + 1)) := by
  rw [TauCeti.qPochhammerInf_def]
  have hm : Multipliable fun n : ℕ ↦ 1 - c * q ^ (n + 1 + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul hq (c * q)).congr fun n ↦ by
      rw [pow_add, pow_one]; ring
  have htail :
      (∏' n : ℕ, (1 - q ^ (n + 1) * (c * q))) = ∏' n : ℕ, (1 - c * q ^ (n + 1 + 1)) :=
    tprod_congr fun n ↦ by rw [pow_add, pow_one]; ring
  rw [htail, show (1 - c * q) = 1 - c * q ^ (0 + 1) by simp]
  exact (tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - c * q ^ (n + 1)) hm).symm

private theorem isBigO_tprod_tail (c : ℤ) (N : ℕ) :
    ∃ M > 0, ∃ r > 0, ∀ q : ℂ, ‖q‖ < r →
      ‖(∏' n : ℕ, (1 - (c : ℂ) * q ^ (n + 1))) -
          ∑ n ∈ Finset.range (N + 1),
            (((∏' k : ℕ, (1 - PowerSeries.C c * (X : ℤ⟦X⟧) ^ (k + 1))).coeff n : ℤ) : ℂ) *
              q ^ n‖ ≤
        M * ‖q‖ ^ (N + 1) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let P : ℤ⟦X⟧ := ∏' k : ℕ, (1 - PowerSeries.C c * (X : ℤ⟦X⟧) ^ (k + 1))
  let Q : Polynomial ℤ := ∏ k ∈ Finset.range (N + 1),
    (1 - Polynomial.C c * Polynomial.X ^ (k + 1))
  have hP_coeff : ∀ n ≤ N, P.coeff n = Q.coeff n := by
    intro n hn
    rw [coeff_tprod_one_sub_mul_X_pow_eq ℤ c hn, ← Polynomial.coeff_coe]
    congr 1
    dsimp [Q]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [map_sub, map_one, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply]
  let Cpoly : ℝ := (Finset.range (Q.natDegree + 1)).sum fun n ↦ ‖((Q.coeff n : ℤ) : ℂ)‖
  let Cprod : ℝ := (1 + ‖(c : ℂ)‖) ^ (N + 1)
  let r : ℝ := min (1 / 2) (1 / (4 * (‖(c : ℂ)‖ + 1)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  refine ⟨Cprod * (4 * (‖(c : ℂ)‖ + 1)) + Cpoly + 1, by positivity, r, hr, fun q hq ↦ ?_⟩
  have hq1 : ‖q‖ ≤ 1 / 2 := hq.le.trans (min_le_left _ _)
  have hq_lt1 : ‖q‖ < 1 := hq1.trans_lt (by norm_num)
  have hsplit :
      (∏' n : ℕ, (1 - (c : ℂ) * q ^ (n + 1))) =
        (∏ n ∈ Finset.range (N + 1), (1 - (c : ℂ) * q ^ (n + 1))) *
          (∏' k : ℕ, (1 - (c : ℂ) * q ^ (k + (N + 1) + 1))) := by
    have hqP := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_lt1 ((c : ℂ) * q) (N + 1)
    have h1 : TauCeti.qPochhammerInf ((c : ℂ) * q) q = ∏' n : ℕ, (1 - (c : ℂ) * q ^ (n + 1)) :=
      qPochhammerInf_mul_eq_tprod_one_sub (c : ℂ) hq_lt1
    have h2 : TauCeti.qPochhammer ((c : ℂ) * q) q (N + 1) =
        ∏ n ∈ Finset.range (N + 1), (1 - (c : ℂ) * q ^ (n + 1)) := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [pow_add, pow_one]; ring
    have h3 : TauCeti.qPochhammerInf ((c : ℂ) * q * q ^ (N + 1)) q =
        ∏' k : ℕ, (1 - (c : ℂ) * q ^ (k + (N + 1) + 1)) := by
      have hm := qPochhammerInf_mul_eq_tprod_one_sub ((c : ℂ) * q ^ (N + 1)) hq_lt1
      rw [show (c : ℂ) * q ^ (N + 1) * q = (c : ℂ) * q * q ^ (N + 1) by ring] at hm
      rw [hm]
      refine tprod_congr fun k ↦ ?_
      rw [show k + (N + 1) + 1 = (N + 1) + (k + 1) by omega, pow_add]; ring
    rw [← h1, ← h2, ← h3]
    exact hqP
  have htail_bound :
      ‖(∏' k : ℕ, (1 - (c : ℂ) * q ^ (k + (N + 1) + 1))) - 1‖ ≤
        4 * (‖(c : ℂ)‖ + 1) * ‖q‖ ^ (N + 1) := by
    have heq_t :
        (∏' k : ℕ, (1 - (c : ℂ) * q ^ (k + (N + 1) + 1))) =
          ∏' k : ℕ, (1 - q ^ (k + 1) * ((c : ℂ) * q ^ (N + 1))) :=
      tprod_congr fun k ↦ by
        rw [show k + (N + 1) + 1 = (k + 1) + (N + 1) by omega, pow_add]; ring
    rw [heq_t]
    have hle := TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hq_lt1 ((c : ℂ) * q ^ (N + 1))
    let t : ℝ := ‖q‖ * ‖(c : ℂ) * q ^ (N + 1)‖ / (1 - ‖q‖)
    have ht0 : 0 ≤ t := div_nonneg (by positivity) (sub_pos.mpr hq_lt1).le
    have hqn : ‖q‖ ^ (N + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq_lt1.le
    have hc_le : ‖(c : ℂ) * q ^ (N + 1)‖ ≤ ‖(c : ℂ)‖ + 1 := by
      rw [norm_mul, norm_pow]
      calc ‖(c : ℂ)‖ * ‖q‖ ^ (N + 1) ≤ ‖(c : ℂ)‖ * 1 :=
            mul_le_mul_of_nonneg_left hqn (norm_nonneg _)
        _ ≤ ‖(c : ℂ)‖ + 1 := by linarith
    have h1q : (1 / 2 : ℝ) ≤ 1 - ‖q‖ := by linarith
    have ht1 : t ≤ 1 / 2 := by
      have hqr : ‖q‖ ≤ 1 / (4 * (‖(c : ℂ)‖ + 1)) := hq.le.trans (min_le_right _ _)
      calc t = ‖q‖ * ‖(c : ℂ) * q ^ (N + 1)‖ / (1 - ‖q‖) := rfl
        _ ≤ ‖q‖ * (‖(c : ℂ)‖ + 1) / (1 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hc_le (norm_nonneg q))
              (by norm_num) h1q
        _ = 2 * ‖q‖ * (‖(c : ℂ)‖ + 1) := by ring
        _ ≤ 2 * (1 / (4 * (‖(c : ℂ)‖ + 1))) * (‖(c : ℂ)‖ + 1) := by gcongr
        _ = 1 / 2 := by field_simp [show (‖(c : ℂ)‖ + 1) ≠ 0 by positivity]; norm_num
    have hexp : Real.exp t - 1 ≤ 2 * t := by
      have hb := Real.exp_bound_div_one_sub_of_interval ht0 (by linarith : t < 1)
      have h2 : 1 / (1 - t) - 1 ≤ 2 * t := by
        rw [sub_le_iff_le_add, one_div, inv_le_iff_one_le_mul₀' (by linarith : 0 < 1 - t)]
        nlinarith
      linarith
    have ht_le : 2 * t ≤ 4 * (‖(c : ℂ)‖ + 1) * ‖q‖ ^ (N + 1) := by
      have htn : t = ‖q‖ * (‖(c : ℂ)‖ * ‖q‖ ^ (N + 1)) / (1 - ‖q‖) := by
        dsimp only [t]; rw [norm_mul, norm_pow]
      calc 2 * t = 2 * (‖q‖ * (‖(c : ℂ)‖ * ‖q‖ ^ (N + 1)) / (1 - ‖q‖)) := by rw [htn]
        _ ≤ 2 * (1 * ((‖(c : ℂ)‖ + 1) * ‖q‖ ^ (N + 1)) / (1 / 2)) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) ?_ (by norm_num) h1q) (by norm_num)
            refine mul_le_mul hq_lt1.le (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
              (by positivity) zero_le_one
        _ = 4 * (‖(c : ℂ)‖ + 1) * ‖q‖ ^ (N + 1) := by ring
    exact hle.trans (hexp.trans ht_le)
  have hF_eval :
      (∏ n ∈ Finset.range (N + 1), (1 - (c : ℂ) * q ^ (n + 1))) =
        ∑ n ∈ Finset.range (Q.natDegree + 1), ((Q.coeff n : ℤ) : ℂ) * q ^ n := by
    have heval : (Q.map (Int.castRingHom ℂ)).eval q =
        ∏ n ∈ Finset.range (N + 1), (1 - (c : ℂ) * q ^ (n + 1)) := by
      dsimp [Q]
      rw [Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp
    have hdeg_le : (Q.map (Int.castRingHom ℂ)).natDegree ≤ Q.natDegree :=
      Polynomial.natDegree_map_le
    rw [← heval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  have hF_norm : ‖∏ n ∈ Finset.range (N + 1), (1 - (c : ℂ) * q ^ (n + 1))‖ ≤ Cprod := by
    rw [norm_prod]
    calc ∏ n ∈ Finset.range (N + 1), ‖1 - (c : ℂ) * q ^ (n + 1)‖
        ≤ ∏ _ ∈ Finset.range (N + 1), (1 + ‖(c : ℂ)‖) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun n _ ↦ ?_
          refine (norm_sub_le 1 _).trans ?_
          rw [norm_one, norm_mul, norm_pow]
          exact add_le_add_right (mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg q) hq_lt1.le)) 1
      _ = Cprod := by rw [Finset.prod_const, Finset.card_range]
  have hpoly_diff :
      ‖(∏ n ∈ Finset.range (N + 1), (1 - (c : ℂ) * q ^ (n + 1))) -
          ∑ n ∈ Finset.range (N + 1), ((P.coeff n : ℤ) : ℂ) * q ^ n‖ ≤
        Cpoly * ‖q‖ ^ (N + 1) := by
    rw [hF_eval]
    have hcoeff_match :
        (∑ n ∈ Finset.range (N + 1), ((P.coeff n : ℤ) : ℂ) * q ^ n) =
          ∑ n ∈ Finset.range (N + 1), ((Q.coeff n : ℤ) : ℂ) * q ^ n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hP_coeff n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    rw [hcoeff_match]
    by_cases hdeg : Q.natDegree + 1 ≤ N + 1
    · have hzero : (∑ n ∈ Finset.range (Q.natDegree + 1), ((Q.coeff n : ℤ) : ℂ) * q ^ n) =
          ∑ n ∈ Finset.range (N + 1), ((Q.coeff n : ℤ) : ℂ) * q ^ n := by
        refine Finset.sum_subset (Finset.range_mono hdeg) fun n _ hn ↦ ?_
        rw [Finset.mem_range, not_lt] at hn
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, zero_mul]
      rw [hzero, sub_self, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (pow_nonneg (norm_nonneg q) _)
    · have hlt : N + 1 ≤ Q.natDegree + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hlt, add_sub_cancel_left]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Finset.Ico (N + 1) (Q.natDegree + 1), ‖((Q.coeff n : ℤ) : ℂ) * q ^ n‖
          ≤ ∑ n ∈ Finset.Ico (N + 1) (Q.natDegree + 1),
              ‖((Q.coeff n : ℤ) : ℂ)‖ * ‖q‖ ^ (N + 1) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (norm_nonneg q) hq_lt1.le (Finset.mem_Ico.mp hn).1)
              (norm_nonneg _)
        _ = (∑ n ∈ Finset.Ico (N + 1) (Q.natDegree + 1), ‖((Q.coeff n : ℤ) : ℂ)‖) *
              ‖q‖ ^ (N + 1) := by rw [← Finset.sum_mul]
        _ ≤ Cpoly * ‖q‖ ^ (N + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) _)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
              fun _ _ _ ↦ norm_nonneg _
  rw [hsplit]
  let Fq := ∏ n ∈ Finset.range (N + 1), (1 - (c : ℂ) * q ^ (n + 1))
  let Tq := ∏' k : ℕ, (1 - (c : ℂ) * q ^ (k + (N + 1) + 1))
  let Sq := ∑ n ∈ Finset.range (N + 1), ((P.coeff n : ℤ) : ℂ) * q ^ n
  change ‖Fq * Tq - Sq‖ ≤ _
  have hid : Fq * Tq - Sq = Fq * (Tq - 1) + (Fq - Sq) := by ring
  rw [hid]
  calc ‖Fq * (Tq - 1) + (Fq - Sq)‖
      ≤ ‖Fq‖ * ‖Tq - 1‖ + ‖Fq - Sq‖ := (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ Cprod * (4 * (‖(c : ℂ)‖ + 1) * ‖q‖ ^ (N + 1)) + Cpoly * ‖q‖ ^ (N + 1) := by
        gcongr
    _ ≤ (Cprod * (4 * (‖(c : ℂ)‖ + 1)) + Cpoly + 1) * ‖q‖ ^ (N + 1) := by
        linarith [pow_nonneg (norm_nonneg q) (N + 1)]

theorem powerSeries_mk_mul_tprod_eq_tprod_of_analytic (a : ℕ → ℤ) (c₁ c₂ : ℤ) {r : ℝ}
    (hr : 0 < r) (ha : Summable fun n : ℕ ↦ ‖(a n : ℂ)‖ * r ^ n)
    (heq : ∀ q : ℂ, ‖q‖ < min 1 r →
      (∑' n : ℕ, (a n : ℂ) * q ^ n) =
        TauCeti.qPochhammerInf ((c₂ : ℂ) * q) q / TauCeti.qPochhammerInf ((c₁ : ℂ) * q) q) :
    PowerSeries.mk a *
        (∏' n : ℕ, (1 - C c₁ * (X : ℤ⟦X⟧) ^ (n + 1))) =
      ∏' n : ℕ, (1 - C c₂ * (X : ℤ⟦X⟧) ^ (n + 1)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let A : ℤ⟦X⟧ := PowerSeries.mk a
  let P₁ : ℤ⟦X⟧ := ∏' n : ℕ, (1 - C c₁ * (X : ℤ⟦X⟧) ^ (n + 1))
  let P₂ : ℤ⟦X⟧ := ∏' n : ℕ, (1 - C c₂ * (X : ℤ⟦X⟧) ^ (n + 1))
  ext N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    obtain ⟨Ca, hCa_pos, hCa⟩ := isBigO_tsum_tail (a := fun n ↦ (a n : ℂ)) hr ha N
    obtain ⟨C₁, hC₁_pos, r₁, hr₁, hP₁⟩ := isBigO_tprod_tail c₁ N
    obtain ⟨C₂, hC₂_pos, r₂, hr₂, hP₂⟩ := isBigO_tprod_tail c₂ N
    let ρ : ℝ := min (min r r₁) (min r₂ (min (1 / 2) (1 / (‖(c₁ : ℂ)‖ + 1))))
    have hρ : 0 < ρ := lt_min (lt_min hr hr₁) (lt_min hr₂ (lt_min (by norm_num) (by positivity)))
    let Ma : ℝ := ∑ n ∈ Finset.range (N + 1), ‖(a n : ℂ)‖
    let Mp1 : ℝ := ∑ n ∈ Finset.range (N + 1), ‖(P₁.coeff n : ℂ)‖
    let Crem : ℝ := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      if N + 1 ≤ i + j then ‖(a i : ℂ)‖ * ‖(P₁.coeff j : ℂ)‖ else 0
    have hdiff_bound : ∀ q : ℂ, ‖q‖ < ρ →
        ‖(((A * P₁).coeff N - P₂.coeff N : ℤ) : ℂ) * q ^ N‖ ≤
          (Ca * (Mp1 + C₁) + Ma * C₁ + C₂ + Crem) * ‖q‖ ^ (N + 1) := by
      intro q hq
      have hq_half : ‖q‖ < 1 / 2 :=
        hq.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hq1 : ‖q‖ < 1 := hq_half.trans (by norm_num)
      have hq_min : ‖q‖ < min 1 r :=
        lt_min hq1 (hq.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hqr : ‖q‖ ≤ r := (hq.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
      have hqr₁ : ‖q‖ < r₁ := hq.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hqr₂ : ‖q‖ < r₂ := hq.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hqc1 : ‖(c₁ : ℂ) * q‖ < 1 := by
        have hq_c : ‖q‖ < 1 / (‖(c₁ : ℂ)‖ + 1) :=
          hq.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        rw [norm_mul]
        calc ‖(c₁ : ℂ)‖ * ‖q‖
            ≤ ‖(c₁ : ℂ)‖ * (1 / (‖(c₁ : ℂ)‖ + 1)) :=
              mul_le_mul_of_nonneg_left hq_c.le (norm_nonneg _)
          _ < 1 := by
              rw [mul_one_div, div_lt_one (by positivity)]
              linarith
      have hanalytic := heq q hq_min
      have hden_ne : TauCeti.qPochhammerInf ((c₁ : ℂ) * q) q ≠ 0 :=
        TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hqc1
      have hmul_analytic :
          (∑' n : ℕ, (a n : ℂ) * q ^ n) * (∏' n : ℕ, (1 - (c₁ : ℂ) * q ^ (n + 1))) =
            ∏' n : ℕ, (1 - (c₂ : ℂ) * q ^ (n + 1)) := by
        rw [← qPochhammerInf_mul_eq_tprod_one_sub (c₁ : ℂ) hq1,
          ← qPochhammerInf_mul_eq_tprod_one_sub (c₂ : ℂ) hq1, hanalytic, div_mul_cancel₀ _ hden_ne]
      let Fa := ∑' n : ℕ, (a n : ℂ) * q ^ n
      let Fp1 := ∏' n : ℕ, (1 - (c₁ : ℂ) * q ^ (n + 1))
      let Fp2 := ∏' n : ℕ, (1 - (c₂ : ℂ) * q ^ (n + 1))
      let Sa := ∑ n ∈ Finset.range (N + 1), (a n : ℂ) * q ^ n
      let Sp1 := ∑ n ∈ Finset.range (N + 1), (P₁.coeff n : ℂ) * q ^ n
      let Sp2 := ∑ n ∈ Finset.range (N + 1), (P₂.coeff n : ℂ) * q ^ n
      let Rem := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        if N + 1 ≤ i + j then (a i : ℂ) * (P₁.coeff j : ℂ) * q ^ (i + j) else 0
      have hprod_expand :
          Sa * Sp1 = (∑ n ∈ Finset.range (N + 1), ((A * P₁).coeff n : ℂ) * q ^ n) + Rem := by
        have hdiag :
            (∑ n ∈ Finset.range (N + 1), ((A * P₁).coeff n : ℂ) * q ^ n) =
              ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                if i + j ≤ N then (a i : ℂ) * (P₁.coeff j : ℂ) * q ^ (i + j) else 0 := by
          have h1 : ∀ n ∈ Finset.range (N + 1), ((A * P₁).coeff n : ℂ) * q ^ n =
              ∑ kl ∈ Finset.antidiagonal n, (a kl.1 : ℂ) * (P₁.coeff kl.2 : ℂ) * q ^ n := by
            intro n _
            rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun kl _ ↦ ?_
            simp [A]
          rw [Finset.sum_congr rfl h1]
          have hbij :
              (∑ n ∈ Finset.range (N + 1), ∑ kl ∈ Finset.antidiagonal n,
                  (a kl.1 : ℂ) * (P₁.coeff kl.2 : ℂ) * q ^ n) =
                ∑ x ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
                    (fun x ↦ x.1 + x.2 ≤ N),
                  (a x.1 : ℂ) * (P₁.coeff x.2 : ℂ) * q ^ (x.1 + x.2) := by
            rw [Finset.sum_sigma' (Finset.range (N + 1))
              (fun n ↦ Finset.antidiagonal n)
              (fun n kl ↦ (a kl.1 : ℂ) * (P₁.coeff kl.2 : ℂ) * q ^ n)]
            refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
            · rintro ⟨n, ⟨i, j⟩⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              exact ⟨⟨by omega, by omega⟩, by omega⟩
            · rintro ⟨n₁, ⟨i₁, j₁⟩⟩ hp₁ ⟨n₂, ⟨i₂, j₂⟩⟩ hp₂ h
              simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp₁ hp₂
              dsimp at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              have hn : n₁ = n₂ := hp₁.2.symm.trans hp₂.2
              subst hn
              rfl
            · rintro ⟨i, j⟩ hx
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
              refine ⟨⟨i + j, (i, j)⟩, ?_, rfl⟩
              simp [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal, hx.2]
            · rintro ⟨n, ⟨i, j⟩⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
              rw [hp.2]
          rw [hbij, Finset.sum_filter, ← Finset.sum_product']
        rw [hdiag, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hid : (a i : ℂ) * q ^ i * ((P₁.coeff j : ℂ) * q ^ j) =
            (a i : ℂ) * (P₁.coeff j : ℂ) * q ^ (i + j) := by rw [pow_add]; ring
        by_cases hle : i + j ≤ N
        · rw [ite_eq_left hle, ite_eq_right (by omega : ¬ N + 1 ≤ i + j), add_zero, hid]
        · rw [ite_eq_right hle, ite_eq_left (by omega : N + 1 ≤ i + j), zero_add, hid]
      have hprefix :
          (∑ n ∈ Finset.range (N + 1), ((A * P₁).coeff n : ℂ) * q ^ n) - Sp2 =
            (((A * P₁).coeff N - P₂.coeff N : ℤ) : ℂ) * q ^ N := by
        rw [Finset.sum_range_succ (fun n ↦ ((A * P₁).coeff n : ℂ) * q ^ n) N]
        have hlt_eq :
            (∑ n ∈ Finset.range N, ((A * P₁).coeff n : ℂ) * q ^ n) =
              ∑ n ∈ Finset.range N, (P₂.coeff n : ℂ) * q ^ n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [ih n (Finset.mem_range.mp hn)]
        dsimp only [Sp2]
        rw [Finset.sum_range_succ (fun n ↦ (P₂.coeff n : ℂ) * q ^ n) N, hlt_eq]
        push_cast
        ring
      have hFa : ‖Fa - Sa‖ ≤ Ca * ‖q‖ ^ (N + 1) := hCa q hqr
      have hFp1 : ‖Fp1 - Sp1‖ ≤ C₁ * ‖q‖ ^ (N + 1) := hP₁ q hqr₁
      have hFp2 : ‖Fp2 - Sp2‖ ≤ C₂ * ‖q‖ ^ (N + 1) := hP₂ q hqr₂
      have hSa : ‖Sa‖ ≤ Ma := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq1.le)
      have hSp1 : ‖Sp1‖ ≤ Mp1 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq1.le)
      have hFp1_norm : ‖Fp1‖ ≤ Mp1 + C₁ := by
        have htri := norm_le_norm_sub_add Fp1 Sp1
        have hqpow : ‖q‖ ^ (N + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
        have hle1 : ‖Fp1 - Sp1‖ ≤ C₁ := hFp1.trans (mul_le_of_le_one_right hC₁_pos.le hqpow)
        linarith
      have hRem : ‖Rem‖ ≤ Crem * ‖q‖ ^ (N + 1) := by
        dsimp only [Rem, Crem]
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hij
        · rw [norm_mul, norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hij) (by positivity)
        · simp
      have hid_diff :
          (((A * P₁).coeff N - P₂.coeff N : ℤ) : ℂ) * q ^ N =
            -(Fa - Sa) * Fp1 - Sa * (Fp1 - Sp1) + (Fp2 - Sp2) - Rem := by
        have hsp : (∑ n ∈ Finset.range (N + 1), ((A * P₁).coeff n : ℂ) * q ^ n) =
            Sa * Sp1 - Rem := eq_sub_of_add_eq hprod_expand.symm
        have hmul' : Fa * Fp1 = Fp2 := hmul_analytic
        calc (((A * P₁).coeff N - P₂.coeff N : ℤ) : ℂ) * q ^ N
            = (Sa * Sp1 - Rem) - Sp2 := by rw [← hprefix, hsp]
          _ = -(Fa - Sa) * Fp1 - Sa * (Fp1 - Sp1) + (Fp2 - Sp2) - Rem := by
              rw [← hmul']; ring
      rw [hid_diff]
      calc ‖-(Fa - Sa) * Fp1 - Sa * (Fp1 - Sp1) + (Fp2 - Sp2) - Rem‖
          ≤ ‖-(Fa - Sa) * Fp1‖ + ‖Sa * (Fp1 - Sp1)‖ + ‖Fp2 - Sp2‖ + ‖Rem‖ := by
            have := norm_sub_le (-(Fa - Sa) * Fp1 - Sa * (Fp1 - Sp1) + (Fp2 - Sp2)) Rem
            have := norm_add_le (-(Fa - Sa) * Fp1 - Sa * (Fp1 - Sp1)) (Fp2 - Sp2)
            have := norm_sub_le (-(Fa - Sa) * Fp1) (Sa * (Fp1 - Sp1))
            linarith
        _ = ‖Fa - Sa‖ * ‖Fp1‖ + ‖Sa‖ * ‖Fp1 - Sp1‖ + ‖Fp2 - Sp2‖ + ‖Rem‖ := by
            simp only [norm_mul, norm_neg]
        _ ≤ Ca * ‖q‖ ^ (N + 1) * (Mp1 + C₁) + Ma * (C₁ * ‖q‖ ^ (N + 1)) +
              C₂ * ‖q‖ ^ (N + 1) + Crem * ‖q‖ ^ (N + 1) := by gcongr
        _ = (Ca * (Mp1 + C₁) + Ma * C₁ + C₂ + Crem) * ‖q‖ ^ (N + 1) := by ring
    let K : ℝ := Ca * (Mp1 + C₁) + Ma * C₁ + C₂ + Crem
    have hcoeff_zero : (((A * P₁).coeff N - P₂.coeff N : ℤ) : ℂ) = 0 := by
      by_contra hne
      let d : ℝ := ‖(((A * P₁).coeff N - P₂.coeff N : ℤ) : ℂ)‖
      have hpos : 0 < d := norm_pos_iff.mpr hne
      have hK0 : 0 ≤ K := by positivity
      let ε : ℝ := min (ρ / 2) (d / (2 * (K + 1)))
      have hK1 : 0 < K + 1 := add_pos_of_nonneg_of_pos hK0 zero_lt_one
      have hden_pos : 0 < 2 * (K + 1) := mul_pos two_pos hK1
      have hdiv_pos : 0 < d / (2 * (K + 1)) := by
        rw [div_eq_mul_inv]
        exact mul_pos hpos (inv_pos.mpr hden_pos)
      have hε_pos : 0 < ε := lt_min (half_pos hρ) hdiv_pos
      let q : ℂ := (ε : ℂ)
      have hq_norm : ‖q‖ = ε := by simp [q, abs_of_pos hε_pos]
      have hq_lt : ‖q‖ < ρ := hq_norm.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hρ)
      have hbd := hdiff_bound q hq_lt
      rw [norm_mul, norm_pow, hq_norm, pow_succ] at hbd
      have hcancel : d ≤ K * ε := by
        have hpos_pow : 0 < ε ^ N := pow_pos hε_pos N
        exact (mul_le_mul_iff_left₀ hpos_pow).mp (by
          calc d * ε ^ N ≤ K * (ε ^ N * ε) := hbd
            _ = (K * ε) * ε ^ N := by ring)
      have hε_le : K * ε ≤ d / 2 := by
        have hε2 : ε ≤ d / (2 * (K + 1)) := min_le_right _ _
        calc K * ε ≤ K * (d / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hε2 hK0
          _ ≤ (K + 1) * (d / (2 * (K + 1))) :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                (div_nonneg hpos.le hden_pos.le)
          _ = d / 2 := by field_simp [hK1.ne']
      linarith
    dsimp only [A, P₁, P₂] at hcoeff_zero
    exact sub_eq_zero.mp (Int.cast_injective (α := ℂ) (hcoeff_zero.trans Int.cast_zero.symm))

theorem powerSeries_mk_mul_tprod_eq_tprod_ring (a : ℕ → ℤ) (c₁ c₂ : ℤ) {r : ℝ}
    (hr : 0 < r) (ha : Summable fun n : ℕ ↦ ‖(a n : ℂ)‖ * r ^ n)
    (heq : ∀ q : ℂ, ‖q‖ < min 1 r →
      (∑' n : ℕ, (a n : ℂ) * q ^ n) =
        TauCeti.qPochhammerInf ((c₂ : ℂ) * q) q / TauCeti.qPochhammerInf ((c₁ : ℂ) * q) q)
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    PowerSeries.mk (fun n ↦ (a n : R)) *
        (∏' n : ℕ, (1 - C (c₁ : R) * (X : R⟦X⟧) ^ (n + 1))) =
      ∏' n : ℕ, (1 - C (c₂ : R) * (X : R⟦X⟧) ^ (n + 1)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hZ := powerSeries_mk_mul_tprod_eq_tprod_of_analytic a c₁ c₂ hr ha heq
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  rw [map_mul] at hmap
  have hmk : PowerSeries.map (Int.castRingHom R) (PowerSeries.mk a) =
      PowerSeries.mk (fun n ↦ (a n : R)) := by
    ext n; simp
  have htprod : ∀ c : ℤ,
      PowerSeries.map (Int.castRingHom R) (∏' n : ℕ, (1 - C c * (X : ℤ⟦X⟧) ^ (n + 1))) =
        ∏' n : ℕ, (1 - C (c : R) * (X : R⟦X⟧) ^ (n + 1)) := fun c ↦ by
    ext d
    rw [PowerSeries.coeff_map, coeff_tprod_one_sub_mul_X_pow_eq ℤ c (le_refl d),
      coeff_tprod_one_sub_mul_X_pow_eq R (c : R) (le_refl d), ← PowerSeries.coeff_map, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [map_sub, map_one, map_mul, map_pow, PowerSeries.map_X]
  rw [hmk, htprod c₁, htprod c₂] at hmap
  exact hmap

end Papers.arxiv_2604_12557
