module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of the
   Enots Wolley Sequence", arXiv:2609.18054, https://arxiv.org/abs/2609.18054. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18054.Setup
public import Papers.arxiv_2609_18054.AnalyticEstimates
public import Papers.arxiv_2609_18054.TargetDynamics

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Quantitative Prime Recurrence and Proper Records

Formalizes qualitative and quantitative prime recurrence, near-height prime-power rescaling,
post-cutoff proper replacements and full-value envelopes, prefix bounds at proper records, and the
lower bound on selected full terms for the Enots--Wolley sequence `ewSeq`.

## Main declarations
- Qualitative prime recurrence: `infinite_dvd_ewSeq_of_prime`.
- Near-height `p`-rescaling: `rescalingUp`, `rescalingUp_def`, `rescalingUp_pos`,
  `p_dvd_rescalingUp`, `rescalingUp_bounds`, `primeSupport_rescalingUp`, `rescalingDown`,
  `rescalingDown_def`, `rescalingDown_pos`, `rescalingDown_bounds`, `rescalingDown_eq_div_iff`,
  `div_lt_rescalingDown_of_not_pow`, `primeSupport_rescalingDown`.
- Quantitative recurrence from one prime maximum: `maxPrimeMult`, `maxPrimeMult_def`,
  `ewSeq_le_maxPrimeMult`, `p_le_maxPrimeMult`, `primeCounting_leastUnseenPrime_le`,
  `leastUnseenPrime_le_mul_log`, `prefixMax_le_sq_mul_log_sq`.
- Proper replacements, envelopes, record history, and source population:
  `exists_proper_lt_of_isTFull`, `properMax`, `properMax_def`, `ewSeq_le_properMax`,
  `properMax_mono`, `properMax_eq_of_isProperRecord`, `ewSeq_lt_mul_properMax`,
  `exists_properRecord_gt`, `tendsto_properMax`, `exists_record_history_bounds`,
  `exists_source_population_lower_bound`.

## Source correspondence
- `quantitative-recurrence.tex`:
  - `\label{thm:prime-recurrence}`: `infinite_dvd_ewSeq_of_prime`.
  - `\label{def:near-height-rescaling}`: `rescalingUp`, `rescalingDown`.
  - `\label{lem:rescaling-bounds}`: `rescalingUp_bounds`,
    `primeSupport_rescalingUp`, `rescalingDown_bounds`, `rescalingDown_eq_div_iff`,
    `div_lt_rescalingDown_of_not_pow`, `primeSupport_rescalingDown`.
  - `\label{lem:quantitative-recurrence}`: `maxPrimeMult`,
    `primeCounting_leastUnseenPrime_le`, `leastUnseenPrime_le_mul_log`,
    `prefixMax_le_sq_mul_log_sq`.
- `03-full-entry-and-records.tex`:
  - `\label{lem:protected-replacement}`: `exists_proper_lt_of_isTFull`.
  - `\label{cor:full-envelope}`: `properMax`,
    `ewSeq_lt_mul_properMax`, `exists_properRecord_gt`, `tendsto_properMax`.
  - `\label{lem:record-history}`: `exists_record_history_bounds`.
  - `\label{lem:source-population}`: `exists_source_population_lower_bound`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18054

section Helpers

private theorem exists_index_gt_of_ewSeq_le (B : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → B < ewSeq N := by
  have himg : (ewSeq '' {k : ℕ | 1 ≤ k ∧ ewSeq k ≤ B}).Finite := by
    refine (Set.finite_le_nat B).subset ?_
    rintro _ ⟨k, ⟨_, hle⟩, rfl⟩
    exact hle
  have hfin : {k : ℕ | 1 ≤ k ∧ ewSeq k ≤ B}.Finite :=
    himg.of_finite_image (fun a ha b hb hab ↦ ewSeq_injective ha.1 hb.1 hab)
  obtain ⟨N₁, hN₁⟩ := hfin.bddAbove
  refine ⟨max 1 (N₁ + 1), fun N hN ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hN_le := hN₁ ⟨le_trans (le_max_left _ _) hN, hle⟩
  have hN_gt : N₁ < N := by
    have := le_trans (le_max_right _ _) hN
    omega
  omega

private theorem primeSupport_prime {p : ℕ} (hp : p.Prime) : primeSupport p = {p} := by
  ext q
  rw [mem_primeSupport_of_ne_zero hp.ne_zero, Finset.mem_singleton]
  exact ⟨fun ⟨hq, hqp⟩ ↦ (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one,
    fun h ↦ h.symm ▸ ⟨hp, dvd_refl p⟩⟩

private theorem primeSupport_pow_mul {p u k : ℕ} (hp : p.Prime) (hu : 1 ≤ u) (hk : 1 ≤ k) :
    primeSupport (p ^ k * u) = insert p (primeSupport u) := by
  have hne : p ^ k * u ≠ 0 := Nat.mul_ne_zero (pow_ne_zero k hp.ne_zero) (by omega)
  have hu0 : u ≠ 0 := by omega
  ext q
  rw [Finset.mem_insert, mem_primeSupport_of_ne_zero hne, mem_primeSupport_of_ne_zero hu0]
  constructor
  · rintro ⟨hq, hdvd⟩
    rcases hq.dvd_mul.mp hdvd with hpow | hqu
    · left
      exact (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hpow) |>.resolve_left hq.ne_one
    · exact Or.inr ⟨hq, hqu⟩
  · rintro (hq_eq | ⟨hq, hqu⟩)
    · rw [hq_eq]
      exact ⟨hp, dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) u⟩
    · exact ⟨hq, dvd_mul_of_dvd_right hqu (p ^ k)⟩

private theorem debut_step_W_factor {q n b : ℕ} (hq_deb : DebutsAt q n) (hn3 : 3 ≤ n)
    (hb_pr : b.Prime) (hb_dvd_A : b ∣ ewSeq (n - 1)) (hBn : ewSeq n = b * q) :
    ¬ b ∣ ewSeq (n + 1) ∧ q ∣ ewSeq (n + 1) ∧ 1 ≤ ewSeq (n + 1) / q ∧
      ∃ u, u.Prime ∧ u ∣ ewSeq (n + 1) / q ∧ u ∈ primeSupport (ewSeq (n + 1)) ∧
        u ∉ primeSupport (ewSeq n) := by
  have hq_pr := hq_deb.2.1.1
  have hadm_W := ewSeq_isLocallyAdmissible (by omega : 3 ≤ n + 1)
  have hb_mem_A : b ∈ primeSupport (ewSeq (n - 1)) :=
    mem_primeSupport.mpr ⟨hb_pr, hb_dvd_A, ewSeq_ne_zero (by omega)⟩
  have hb_not_W : b ∉ primeSupport (ewSeq (n + 1)) := by
    have hlag := hadm_W.2.1
    rw [show n + 1 - 2 = n - 1 by omega, isLagTwoDisjoint_iff] at hlag
    exact fun hmem ↦ hlag b hmem hb_mem_A
  have hb_not_dvd_W : ¬ b ∣ ewSeq (n + 1) := fun hd ↦
    hb_not_W (mem_primeSupport.mpr ⟨hb_pr, hd, ewSeq_ne_zero (by omega)⟩)
  have hq_dvd_W : q ∣ ewSeq (n + 1) := by
    rcases hadm_W.1 with ⟨t, ht⟩
    rw [Finset.mem_inter, show n + 1 - 1 = n by omega] at ht
    rcases mem_primeSupport.mp ht.1 with ⟨ht_pr, htdW, _⟩
    have htdn : t ∣ b * q := by rw [← hBn]; exact (mem_primeSupport.mp ht.2).2.1
    rcases ht_pr.dvd_mul.mp htdn with htb | htq
    · have hteq : t = b := (Nat.dvd_prime hb_pr).mp htb |>.resolve_left ht_pr.ne_one
      exact absurd (hteq ▸ htdW) hb_not_dvd_W
    · have hteq : t = q := (Nat.dvd_prime hq_pr).mp htq |>.resolve_left ht_pr.ne_one
      rwa [← hteq]
  have hW_eq : ewSeq (n + 1) = q * (ewSeq (n + 1) / q) := (Nat.mul_div_cancel' hq_dvd_W).symm
  have hv_pos : 1 ≤ ewSeq (n + 1) / q := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hW_eq
    exact ewSeq_ne_zero (n := n + 1) (by omega) hW_eq
  have hnov_W : IsNovel (ewSeq n) (ewSeq (n + 1)) := by
    have h := hadm_W.2.2
    rwa [show n + 1 - 1 = n by omega] at h
  rcases hnov_W with ⟨u, hu_sdiff⟩
  rw [Finset.mem_sdiff] at hu_sdiff
  rcases hu_sdiff with ⟨hu_mem_W, hu_not_n⟩
  rcases mem_primeSupport.mp hu_mem_W with ⟨hu_pr, hu_dvd_W, _⟩
  have hu_ne_q : u ≠ q := fun heq ↦ hu_not_n (heq ▸ mem_primeSupport.mpr
    ⟨hq_pr, by rw [hBn]; exact dvd_mul_left q b, ewSeq_ne_zero (by omega)⟩)
  have hu_dvd_v : u ∣ ewSeq (n + 1) / q := by
    rw [hW_eq] at hu_dvd_W
    exact (hu_pr.dvd_mul.mp hu_dvd_W).resolve_left fun huq ↦
      hu_ne_q ((Nat.dvd_prime hq_pr).mp huq |>.resolve_left hu_pr.ne_one)
  exact ⟨hb_not_dvd_W, hq_dvd_W, hv_pos, u, hu_pr, hu_dvd_v, hu_mem_W, hu_not_n⟩

private theorem debut_pQ_adm_unused {p q n b : ℕ} (hp : p.Prime) (hq_deb : DebutsAt q n)
    (hBn : ewSeq n = b * q) (hb_ne_p : b ≠ p) (hnot_A : ¬ p ∣ ewSeq (n - 1))
    (hnot_n : ¬ p ∣ ewSeq n) (hn3 : 3 ≤ n) :
    ewSeq (n + 1) ≤ p * q := by
  have hq_pr := hq_deb.2.1.1
  have hunused : ∀ i, 1 ≤ i → i < n + 1 → ewSeq i ≠ p * q := by
    intro i hi1 hin hi_eq
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hin) with hin_lt | rfl
    · exact hq_deb.2.1.2 i hi1 hin_lt (by rw [hi_eq]; exact dvd_mul_left q p)
    · rw [hBn] at hi_eq
      exact hb_ne_p (Nat.mul_right_cancel hq_pr.pos hi_eq)
  have hadm : IsLocallyAdmissible (ewSeq n) (ewSeq (n - 1)) (p * q) := by
    have hq_mem : q ∈ primeSupport (ewSeq n) :=
      mem_primeSupport.mpr ⟨hq_pr, by rw [hBn]; exact dvd_mul_left q b, ewSeq_ne_zero (by omega)⟩
    have hq_not_A : q ∉ primeSupport (ewSeq (n - 1)) := fun hmem ↦
      hq_deb.2.1.2 (n - 1) (by omega) (by omega) (mem_primeSupport.mp hmem).2.1
    have hp_not_n : p ∉ primeSupport (ewSeq n) := fun hmem ↦
      hnot_n (mem_primeSupport.mp hmem).2.1
    have hp_not_A : p ∉ primeSupport (ewSeq (n - 1)) := fun hmem ↦
      hnot_A (mem_primeSupport.mp hmem).2.1
    rw [mul_comm]
    exact isLocallyAdmissible_mul_prime hq_mem hq_not_A hp hp_not_n hp_not_A
  exact ewSeq_le_of_isLocallyAdmissible (by omega : 3 ≤ n + 1) hunused hadm

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have hpos : 0 < Real.exp (-1 / 2) := Real.exp_pos _
  have hinv : Real.exp (1 / 2) ≤ 2 := by
    have heq : Real.exp (1 / 2) = (Real.exp (-1 / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [heq]
    calc (Real.exp (-1 / 2))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hhalf
      _ = 2 := by norm_num
  have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

end Helpers

section QualitativePrimeRecurrence

/-- Every prime divides infinitely many terms of the Enots--Wolley sequence `ewSeq`. -/
theorem infinite_dvd_ewSeq_of_prime {p : ℕ} (hp : p.Prime) :
    {n : ℕ | 1 ≤ n ∧ p ∣ ewSeq n}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N_p, hN_p⟩ := hfin.bddAbove
  obtain ⟨B_p, hB_p⟩ := (hfin.image ewSeq).bddAbove
  let J : ℕ := B_p + 1
  have hp_pow_gt : ∀ j : ℕ, 1 ≤ j → p ∣ ewSeq j → ewSeq j < p ^ J := by
    intro j hj hdvd
    have hle : ewSeq j ≤ B_p := hB_p ⟨j, ⟨hj, hdvd⟩, rfl⟩
    have hlt : J < p ^ J := Nat.lt_pow_self hp.one_lt
    omega
  obtain ⟨M₀, hM₀⟩ := exists_index_gt_of_ewSeq_le (p ^ (J + 1))
  let K : ℕ := max 2 (max (N_p + 1) M₀)
  obtain ⟨Q, hQ_ge, hQ_prime⟩ := Nat.exists_infinite_primes (max p (prefixMax K) + 1)
  have hp_lt_Q : p < Q := by omega
  have hpref_lt_Q : prefixMax K < Q := by omega
  obtain ⟨n, hn2, hQ_deb⟩ := exists_debutsAt_of_prime hQ_prime
  have hK_lt_n : K < n := by
    by_contra hnK
    push Not at hnK
    have hle_max : ewSeq n ≤ prefixMax K := ewSeq_le_prefixMax (by omega) hnK
    have hle_Q : Q ≤ ewSeq n := Nat.le_of_dvd (one_le_ewSeq (by omega)) hQ_deb.2.2
    omega
  have hn3 : 3 ≤ n := by omega
  have hnot_A : ¬ p ∣ ewSeq (n - 1) := fun h ↦ by have := hN_p ⟨by omega, h⟩; omega
  have hnot_n : ¬ p ∣ ewSeq n := fun h ↦ by have := hN_p ⟨by omega, h⟩; omega
  have hnot_W : ¬ p ∣ ewSeq (n + 1) := fun h ↦ by have := hN_p ⟨by omega, h⟩; omega
  obtain ⟨b, ⟨hb_prime, hb_dvd_A, hBn⟩, _⟩ := exists_prime_eq_mul_of_debutsAt hQ_deb hn3
  have hb_ne_p : b ≠ p := fun h ↦ hnot_A (h ▸ hb_dvd_A)
  have hW_le_pQ : ewSeq (n + 1) ≤ p * Q :=
    debut_pQ_adm_unused hp hQ_deb hBn hb_ne_p hnot_A hnot_n hn3
  have hW_lt_pQ : ewSeq (n + 1) < p * Q :=
    lt_of_le_of_ne hW_le_pQ fun heq ↦ hnot_W (by rw [heq]; exact dvd_mul_right p Q)
  obtain ⟨hb_not_dvd_W, hQ_dvd_W, hv_pos, u, hu_prime, hu_dvd_v, hu_mem_W, hu_not_n⟩ :=
    debut_step_W_factor hQ_deb hn3 hb_prime hb_dvd_A hBn
  let v := ewSeq (n + 1) / Q
  have hW_eq : ewSeq (n + 1) = Q * v := (Nat.mul_div_cancel' hQ_dvd_W).symm
  have hv_lt_p : v < p := by
    have h1 : Q * v < Q * p := by rw [← hW_eq, mul_comm Q p]; exact hW_lt_pQ
    exact Nat.lt_of_mul_lt_mul_left h1
  let m := p ^ J * v
  have hm_unused : ∀ i, 1 ≤ i → i < n + 2 → ewSeq i ≠ m := by
    intro i hi1 _ heq
    have hp_dvd_i : p ∣ ewSeq i :=
      heq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) v
    have hlt := hp_pow_gt i hi1 hp_dvd_i
    have hle : p ^ J ≤ ewSeq i := heq ▸ Nat.le_mul_of_pos_right (p ^ J) hv_pos
    omega
  have hm_adm : IsLocallyAdmissible (ewSeq (n + 1)) (ewSeq n) m := by
    have hm0 : m ≠ 0 := Nat.mul_ne_zero (pow_ne_zero J hp.ne_zero) (by omega)
    have hu_mem_m : u ∈ primeSupport m :=
      mem_primeSupport.mpr ⟨hu_prime, dvd_mul_of_dvd_right hu_dvd_v (p ^ J), hm0⟩
    have hp_mem_m : p ∈ primeSupport m :=
      mem_primeSupport.mpr ⟨hp, dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) v, hm0⟩
    have hp_not_W : p ∉ primeSupport (ewSeq (n + 1)) := fun hmem ↦
      hnot_W (mem_primeSupport.mp hmem).2.1
    refine ⟨⟨u, Finset.mem_inter.mpr ⟨hu_mem_m, hu_mem_W⟩⟩, ?_,
      ⟨p, Finset.mem_sdiff.mpr ⟨hp_mem_m, hp_not_W⟩⟩⟩
    rw [isLagTwoDisjoint_iff]
    intro t ht htn
    rcases mem_primeSupport.mp ht with ⟨ht_pr, htdm, _⟩
    have htdn : t ∣ b * Q := by rw [← hBn]; exact (mem_primeSupport.mp htn).2.1
    rcases ht_pr.dvd_mul.mp htdm with htpow | htv
    · have htp : t = p :=
        (Nat.dvd_prime hp).mp (ht_pr.dvd_of_dvd_pow htpow) |>.resolve_left ht_pr.ne_one
      exact hnot_n (htp ▸ (mem_primeSupport.mp htn).2.1)
    · rcases ht_pr.dvd_mul.mp htdn with htb | htQ
      · have hteq : t = b := (Nat.dvd_prime hb_prime).mp htb |>.resolve_left ht_pr.ne_one
        exact hb_not_dvd_W (hteq ▸ dvd_trans htv (by rw [hW_eq]; exact dvd_mul_left v Q))
      · have hteq : t = Q := (Nat.dvd_prime hQ_prime).mp htQ |>.resolve_left ht_pr.ne_one
        have hQv : Q ≤ v := Nat.le_of_dvd hv_pos (hteq ▸ htv)
        omega
  have hadm_eq : IsLocallyAdmissible (ewSeq (n + 2 - 1)) (ewSeq (n + 2 - 2)) m := by
    simpa [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] using hm_adm
  have hC_le_m : ewSeq (n + 2) ≤ m :=
    ewSeq_le_of_isLocallyAdmissible (by omega : 3 ≤ n + 2) hm_unused hadm_eq
  have hm_lt : m < p ^ (J + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hv_lt_p (pow_pos hp.pos J)
  have hC_gt : p ^ (J + 1) < ewSeq (n + 2) := hM₀ (n + 2) (by omega)
  omega

end QualitativePrimeRecurrence

section NearHeightRescaling

/-- For `2 ≤ p` and `1 ≤ u`, some power `p ^ j * u` strictly exceeds any real `X`. -/
theorem exists_pow_mul_gt {p u : ℕ} (hp : 2 ≤ p) (hu : 1 ≤ u) (X : ℝ) :
    ∃ j : ℕ, X < ((p ^ j * u : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt X
  refine ⟨N, hN.trans ?_⟩
  have hlt : N < p ^ N := Nat.lt_pow_self (by omega)
  have hle : p ^ N ≤ p ^ N * u := Nat.le_mul_of_pos_right (p ^ N) (by omega)
  exact_mod_cast lt_of_lt_of_le hlt hle

/-- For `2 ≤ p` and `1 ≤ u`, some power `p ^ j * u` is at least any real `X`. -/
theorem exists_pow_mul_ge {p u : ℕ} (hp : 2 ≤ p) (hu : 1 ≤ u) (X : ℝ) :
    ∃ j : ℕ, X ≤ ((p ^ j * u : ℕ) : ℝ) := by
  obtain ⟨j, hj⟩ := exists_pow_mul_gt hp hu X
  exact ⟨j, hj.le⟩

/-- Upward near-height `p`-rescaling `R_p^+(X; u)`: the least `p ^ j * u` strictly greater than
`X`, returning `0` when the guards `2 ≤ p` and `1 ≤ u` fail. -/
noncomputable def rescalingUp (p u : ℕ) (X : ℝ) : ℕ :=
  if h : 2 ≤ p ∧ 1 ≤ u then
    p ^ Nat.find (exists_pow_mul_gt h.1 h.2 X) * u
  else 0

/-- Definitional unfolding of `rescalingUp`. -/
theorem rescalingUp_def (p u : ℕ) (X : ℝ) :
    rescalingUp p u X =
      if h : 2 ≤ p ∧ 1 ≤ u then
        p ^ Nat.find (exists_pow_mul_gt h.1 h.2 X) * u
      else 0 :=
  rfl

/-- Downward near-height `p`-rescaling `R_p^-(X; u)`: the largest `p ^ j * u` strictly below
`X` (for `X > u`), returning `0` when the guards `2 ≤ p` and `1 ≤ u` fail. -/
noncomputable def rescalingDown (p u : ℕ) (X : ℝ) : ℕ :=
  if h : 2 ≤ p ∧ 1 ≤ u then
    p ^ (Nat.find (exists_pow_mul_ge h.1 h.2 X) - 1) * u
  else 0

/-- Definitional unfolding of `rescalingDown`. -/
theorem rescalingDown_def (p u : ℕ) (X : ℝ) :
    rescalingDown p u X =
      if h : 2 ≤ p ∧ 1 ≤ u then
        p ^ (Nat.find (exists_pow_mul_ge h.1 h.2 X) - 1) * u
      else 0 :=
  rfl

/-- `rescalingUp p u X` is positive whenever `p` is prime and `1 ≤ u`. -/
theorem rescalingUp_pos {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) (X : ℝ) :
    0 < rescalingUp p u X := by
  rw [rescalingUp_def, dite_eq_left ⟨hp.two_le, hu⟩]
  exact Nat.mul_pos (pow_pos hp.pos _) hu

private lemma one_le_find_rescalingUp {p u : ℕ} (hp : 2 ≤ p) (hu : 1 ≤ u) {X : ℝ}
    (hX : (u : ℝ) ≤ X) :
    1 ≤ Nat.find (exists_pow_mul_gt hp hu X) := by
  have hj_gt := Nat.find_spec (exists_pow_mul_gt hp hu X)
  by_contra hj0
  have h0 : Nat.find (exists_pow_mul_gt hp hu X) = 0 := by omega
  rw [h0, pow_zero, one_mul] at hj_gt
  linarith

/-- `p` divides `rescalingUp p u X` whenever `p` is prime, `1 ≤ u`, and `u ≤ X`. -/
theorem p_dvd_rescalingUp {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) {X : ℝ} (hX : (u : ℝ) ≤ X) :
    p ∣ rescalingUp p u X := by
  have hcond : 2 ≤ p ∧ 1 ≤ u := ⟨hp.two_le, hu⟩
  rw [rescalingUp_def, dite_eq_left hcond]
  have hj1 := one_le_find_rescalingUp hcond.1 hcond.2 hX
  exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) u

/-- Upward rescaling bounds: for `p` prime, `1 ≤ u`, and `u ≤ X`,
`X < rescalingUp p u X ≤ p * X`. -/
theorem rescalingUp_bounds {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) {X : ℝ} (hX : (u : ℝ) ≤ X) :
    X < (rescalingUp p u X : ℝ) ∧ (rescalingUp p u X : ℝ) ≤ (p : ℝ) * X := by
  have hcond : 2 ≤ p ∧ 1 ≤ u := ⟨hp.two_le, hu⟩
  rw [rescalingUp_def, dite_eq_left hcond]
  set j := Nat.find (exists_pow_mul_gt hcond.1 hcond.2 X)
  have hj_gt := Nat.find_spec (exists_pow_mul_gt hcond.1 hcond.2 X)
  have hj1 := one_le_find_rescalingUp hcond.1 hcond.2 hX
  have hprev_le : ((p ^ (j - 1) * u : ℕ) : ℝ) ≤ X := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min (exists_pow_mul_gt hcond.1 hcond.2 X) (by omega : j - 1 < j) hgt
  refine ⟨hj_gt, ?_⟩
  have hpow : p ^ j * u = p * (p ^ (j - 1) * u) := by
    calc p ^ j * u = p ^ (j - 1 + 1) * u := by rw [Nat.sub_add_cancel hj1]
      _ = p * (p ^ (j - 1) * u) := by rw [pow_succ']; ring
  rw [hpow, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hprev_le (Nat.cast_nonneg p)

/-- Prime support of `rescalingUp p u X` equals `insert p (primeSupport u)` for `p` prime,
`1 ≤ u`, and `u ≤ X`. -/
theorem primeSupport_rescalingUp {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) {X : ℝ}
    (hX : (u : ℝ) ≤ X) :
    primeSupport (rescalingUp p u X) = insert p (primeSupport u) := by
  have hcond : 2 ≤ p ∧ 1 ≤ u := ⟨hp.two_le, hu⟩
  rw [rescalingUp_def, dite_eq_left hcond]
  exact primeSupport_pow_mul hp hu (one_le_find_rescalingUp hcond.1 hcond.2 hX)

/-- `rescalingDown p u X` is positive whenever `p` is prime and `1 ≤ u`. -/
theorem rescalingDown_pos {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) (X : ℝ) :
    0 < rescalingDown p u X := by
  rw [rescalingDown_def, dite_eq_left ⟨hp.two_le, hu⟩]
  exact Nat.mul_pos (pow_pos hp.pos _) hu

private lemma one_le_find_rescalingDown {p u : ℕ} (hp : 2 ≤ p) (hu : 1 ≤ u) {X : ℝ}
    (hX : (u : ℝ) < X) :
    1 ≤ Nat.find (exists_pow_mul_ge hp hu X) := by
  have hj₀_ge := Nat.find_spec (exists_pow_mul_ge hp hu X)
  by_contra hj0
  have h0 : Nat.find (exists_pow_mul_ge hp hu X) = 0 := by omega
  rw [h0, pow_zero, one_mul] at hj₀_ge
  linarith

/-- Downward rescaling bounds: for `p` prime, `1 ≤ u`, and `u < X`,
`X / p ≤ rescalingDown p u X < X`. -/
theorem rescalingDown_bounds {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) {X : ℝ} (hX : (u : ℝ) < X) :
    X / (p : ℝ) ≤ (rescalingDown p u X : ℝ) ∧ (rescalingDown p u X : ℝ) < X := by
  have hcond : 2 ≤ p ∧ 1 ≤ u := ⟨hp.two_le, hu⟩
  rw [rescalingDown_def, dite_eq_left hcond]
  set j₀ := Nat.find (exists_pow_mul_ge hcond.1 hcond.2 X)
  have hj₀_ge := Nat.find_spec (exists_pow_mul_ge hcond.1 hcond.2 X)
  have hj₀1 := one_le_find_rescalingDown hcond.1 hcond.2 hX
  have hlt : ((p ^ (j₀ - 1) * u : ℕ) : ℝ) < X := by
    by_contra hge
    push Not at hge
    exact Nat.find_min (exists_pow_mul_ge hcond.1 hcond.2 X) (by omega : j₀ - 1 < j₀) hge
  refine ⟨?_, hlt⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [div_le_iff₀ hp_pos, mul_comm]
  have hpow : p ^ j₀ * u = p * (p ^ (j₀ - 1) * u) := by
    calc p ^ j₀ * u = p ^ (j₀ - 1 + 1) * u := by rw [Nat.sub_add_cancel hj₀1]
      _ = p * (p ^ (j₀ - 1) * u) := by rw [pow_succ']; ring
  exact_mod_cast (hpow ▸ hj₀_ge)

/-- Equality at the lower endpoint of `rescalingDown_bounds` holds if and only if `X` has the
form `p ^ j * u` for some `j : ℕ`. -/
theorem rescalingDown_eq_div_iff {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) {X : ℝ}
    (hX : (u : ℝ) < X) :
    (rescalingDown p u X : ℝ) = X / (p : ℝ) ↔ ∃ j : ℕ, X = ((p ^ j * u : ℕ) : ℝ) := by
  have hcond : 2 ≤ p ∧ 1 ≤ u := ⟨hp.two_le, hu⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [rescalingDown_def, dite_eq_left hcond]
  set j₀ := Nat.find (exists_pow_mul_ge hcond.1 hcond.2 X)
  have hj₀_ge : X ≤ ((p ^ j₀ * u : ℕ) : ℝ) := Nat.find_spec (exists_pow_mul_ge hcond.1 hcond.2 X)
  have hj₀1 := one_le_find_rescalingDown hcond.1 hcond.2 hX
  have hpow : p ^ j₀ * u = p * (p ^ (j₀ - 1) * u) := by
    calc p ^ j₀ * u = p ^ (j₀ - 1 + 1) * u := by rw [Nat.sub_add_cancel hj₀1]
      _ = p * (p ^ (j₀ - 1) * u) := by rw [pow_succ']; ring
  constructor
  · intro heq
    refine ⟨j₀, ?_⟩
    have hmul : (p : ℝ) * ((p ^ (j₀ - 1) * u : ℕ) : ℝ) = X := by
      rw [heq, mul_div_cancel₀ _ hp_pos.ne']
    rw [hpow, Nat.cast_mul]
    exact hmul.symm
  · rintro ⟨j, rfl⟩
    have hj_le : j₀ ≤ j := Nat.find_min' (exists_pow_mul_ge hcond.1 hcond.2 _) le_rfl
    have hj_ge : j ≤ j₀ := by
      have hnat : p ^ j * u ≤ p ^ j₀ * u := by exact_mod_cast hj₀_ge
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_mul_le_mul_right hnat hu)
    have heq_j : j₀ = j := le_antisymm hj_le hj_ge
    rw [← heq_j, eq_div_iff hp_pos.ne', mul_comm]
    exact_mod_cast hpow.symm

/-- Strict lower bound `X / p < rescalingDown p u X` when `X` is not of the form `p ^ j * u`. -/
theorem div_lt_rescalingDown_of_not_pow {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) {X : ℝ}
    (hX : (u : ℝ) < X) (hnot : ∀ j : ℕ, X ≠ ((p ^ j * u : ℕ) : ℝ)) :
    X / (p : ℝ) < (rescalingDown p u X : ℝ) := by
  have hbd := (rescalingDown_bounds hp hu hX).1
  have hne : (rescalingDown p u X : ℝ) ≠ X / (p : ℝ) := fun heq ↦ by
    obtain ⟨j, hj⟩ := (rescalingDown_eq_div_iff hp hu hX).mp heq
    exact hnot j hj
  exact lt_of_le_of_ne hbd hne.symm

/-- Prime support of `rescalingDown p u X` equals `insert p (primeSupport u)` whenever `p` is
prime, `1 ≤ u`, and `p * u < X`. -/
theorem primeSupport_rescalingDown {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) {X : ℝ}
    (hX : ((p * u : ℕ) : ℝ) < X) :
    primeSupport (rescalingDown p u X) = insert p (primeSupport u) := by
  have hcond : 2 ≤ p ∧ 1 ≤ u := ⟨hp.two_le, hu⟩
  rw [rescalingDown_def, dite_eq_left hcond]
  set j₀ := Nat.find (exists_pow_mul_ge hcond.1 hcond.2 X)
  have hj₀_ge : X ≤ ((p ^ j₀ * u : ℕ) : ℝ) := Nat.find_spec (exists_pow_mul_ge hcond.1 hcond.2 X)
  have hj₀2 : 2 ≤ j₀ := by
    by_contra hj1
    rcases (by omega : j₀ = 0 ∨ j₀ = 1) with h0 | h1
    · rw [h0, pow_zero, one_mul] at hj₀_ge
      have hup : ((u : ℕ) : ℝ) ≤ ((p * u : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left u hp.pos
      linarith
    · rw [h1, pow_one] at hj₀_ge
      linarith
  exact primeSupport_pow_mul hp hu (by omega)

end NearHeightRescaling

section QuantitativeRecurrence

/-- Largest multiple of `p` appearing among `ewSeq 1, ..., ewSeq N` (`U_{p,N}`), or `0` if none
exists. -/
noncomputable def maxPrimeMult (p N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun i ↦ p ∣ ewSeq i)).sup ewSeq

/-- Definitional unfolding of `maxPrimeMult`. -/
theorem maxPrimeMult_def (p N : ℕ) :
    maxPrimeMult p N = ((Finset.Icc 1 N).filter (fun i ↦ p ∣ ewSeq i)).sup ewSeq :=
  rfl

/-- Every term `ewSeq i` with `1 ≤ i ≤ N` and `p ∣ ewSeq i` is at most `maxPrimeMult p N`. -/
theorem ewSeq_le_maxPrimeMult {p N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) (hdvd : p ∣ ewSeq i) :
    ewSeq i ≤ maxPrimeMult p N :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hiN⟩, hdvd⟩)

/-- Whenever `p` divides some term `ewSeq i` (`1 ≤ i ≤ N`), `p ≤ maxPrimeMult p N`. -/
theorem p_le_maxPrimeMult {p N : ℕ} (hocc : ∃ i ∈ Finset.Icc 1 N, p ∣ ewSeq i) :
    p ≤ maxPrimeMult p N := by
  rcases hocc with ⟨i, hi, hdvd⟩
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hiN⟩
  exact le_trans (Nat.le_of_dvd (one_le_ewSeq hi1) hdvd) (ewSeq_le_maxPrimeMult hi1 hiN hdvd)

private lemma primeCounting_le_self (n : ℕ) : n.primeCounting ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hsub : Nat.primesLE n ⊆ Finset.Icc 1 n := fun q hq ↦ by
    rw [Nat.mem_primesLE] at hq
    exact Finset.mem_Icc.mpr ⟨hq.2.one_le, hq.1⟩
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma card_debutsAt_gt_two_le_one {S : Finset ℕ} {k : ℕ}
    (hS : ∀ q ∈ S, 2 < q ∧ DebutsAt q k) : S.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ ?_
  obtain ⟨hq1_gt, hq1_deb⟩ := hS q₁ hq₁
  obtain ⟨_, hq2_deb⟩ := hS q₂ hq₂
  have hk2 : 2 ≤ k := two_le_of_debutsAt hq1_deb
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk_eq : k = 2 := by omega
    have := Nat.le_of_dvd (by norm_num) (ewSeq_two ▸ hk_eq ▸ hq1_deb.2.2)
    omega
  exact debutsAt_unique hq1_deb hq2_deb hk3

/-- Quantitative unseen-frontier rank bound: for `N ≥ 2` and a prime `p` dividing some term in the
prefix `1..N`, `(leastUnseenPrime N).primeCounting` is at most
`(maxPrimeMult p N).primeCounting + p * maxPrimeMult p N + 3`. -/
theorem primeCounting_leastUnseenPrime_le {p N : ℕ} (hp : p.Prime) (hN : 2 ≤ N)
    (hocc : ∃ i ∈ Finset.Icc 1 N, p ∣ ewSeq i) :
    (leastUnseenPrime N).primeCounting ≤
      (maxPrimeMult p N).primeCounting + p * maxPrimeMult p N + 3 := by
  classical
  let U := maxPrimeMult p N
  let QN := leastUnseenPrime N
  have hpU : p ≤ U := p_le_maxPrimeMult hocc
  let P_all : Finset ℕ := Nat.primesLE QN
  let P_le : Finset ℕ := P_all.filter (fun q ↦ q ≤ U)
  let P_top : Finset ℕ := {QN}
  let P_last : Finset ℕ := P_all.filter (fun q ↦ U < q ∧ q < QN ∧
    (DebutsAt q (N - 1) ∨ DebutsAt q N))
  let P_comp : Finset ℕ := P_all.filter (fun q ↦ U < q ∧ q < QN ∧
    ¬ (DebutsAt q (N - 1) ∨ DebutsAt q N))
  have hP_sub : P_all ⊆ P_le ∪ P_top ∪ P_last ∪ P_comp := by
    intro q hq
    rw [Nat.mem_primesLE] at hq
    rcases eq_or_lt_of_le hq.1 with hq_eq | hq_lt
    · rw [hq_eq]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_singleton_self QN))))))
    · by_cases hqU : q ≤ U
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr hq, hqU⟩))))))
      · push Not at hqU
        by_cases hlast : DebutsAt q (N - 1) ∨ DebutsAt q N
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr hq, hqU, hq_lt, hlast⟩))))
        · exact Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr hq, hqU, hq_lt, hlast⟩))
  have hle_card : P_le.card ≤ U.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    refine Finset.card_le_card fun q hq ↦ ?_
    rw [Finset.mem_filter, Nat.mem_primesLE] at hq
    exact Nat.mem_primesLE.mpr ⟨hq.2, hq.1.2⟩
  have htop_card : P_top.card = 1 := Finset.card_singleton QN
  have hlast_card : P_last.card ≤ 2 := by
    let P_N1 := P_last.filter (fun q ↦ DebutsAt q (N - 1))
    let P_N := P_last.filter (fun q ↦ DebutsAt q N)
    have hP_last_sub : P_last ⊆ P_N1 ∪ P_N := fun q hq ↦
      ((Finset.mem_filter.mp hq).2.2.2).elim
        (fun h1 ↦ Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hq, h1⟩)))
        (fun h2 ↦ Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hq, h2⟩)))
    have hN1_card : P_N1.card ≤ 1 :=
      card_debutsAt_gt_two_le_one (k := N - 1) fun q hq ↦ by
        have hm := Finset.mem_filter.mp hq
        have hU := (Finset.mem_filter.mp hm.1).2.1
        have h2p := hp.two_le
        exact ⟨by omega, hm.2⟩
    have hN_card : P_N.card ≤ 1 :=
      card_debutsAt_gt_two_le_one (k := N) fun q hq ↦ by
        have hm := Finset.mem_filter.mp hq
        have hU := (Finset.mem_filter.mp hm.1).2.1
        have h2p := hp.two_le
        exact ⟨by omega, hm.2⟩
    calc P_last.card ≤ (P_N1 ∪ P_N).card := Finset.card_le_card hP_last_sub
      _ ≤ P_N1.card + P_N.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add hN1_card hN_card
      _ = 2 := by norm_num
  have hcomp_step : ∀ q ∈ P_comp,
      ∃ n : ℕ, 3 ≤ n ∧ n + 2 ≤ N ∧ DebutsAt q n ∧ ewSeq (n + 2) ≤ p * U := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_all, hqU, hq_lt_Q, hnot_last⟩
    have hq_pr : q.Prime := (Nat.mem_primesLE.mp hq_all).2
    obtain ⟨i, hi1, hiN, hq_dvd⟩ := dvd_ewSeq_of_prime_lt_leastUnseenPrime hq_pr hq_lt_Q
    obtain ⟨n, hn2, hni, hq_deb⟩ := exists_debutsAt_le_of_dvd hq_pr hi1 hq_dvd
    have hnN : n ≤ N := le_trans hni hiN
    have hn3 : 3 ≤ n := by
      by_contra hlt
      have hn2eq : n = 2 := by omega
      have hq2 : q ≤ 2 := Nat.le_of_dvd (by norm_num) (ewSeq_two ▸ hn2eq ▸ hq_deb.2.2)
      have h2p := hp.two_le
      omega
    have hn2N : n + 2 ≤ N := by
      by_contra hlt
      rcases (by omega : n = N - 1 ∨ n = N) with rfl | rfl
      · exact hnot_last (Or.inl hq_deb)
      · exact hnot_last (Or.inr hq_deb)
    refine ⟨n, hn3, hn2N, hq_deb, ?_⟩
    obtain ⟨b, ⟨hb_prime, hb_dvd_A, hBn⟩, _⟩ := exists_prime_eq_mul_of_debutsAt hq_deb hn3
    have hnot_p_B : ¬ p ∣ ewSeq n := fun hpB ↦ by
      have hleU := ewSeq_le_maxPrimeMult (by omega) hnN hpB
      have hq_le_B := Nat.le_of_dvd (one_le_ewSeq (by omega)) hq_deb.2.2
      omega
    have hb_ne_p : b ≠ p := fun h ↦ hnot_p_B (by rw [hBn, h]; exact dvd_mul_right p q)
    obtain ⟨hb_not_dvd_W, hq_dvd_W, hv_pos, u, hu_prime, hu_dvd_v, hu_mem_W, hu_not_n⟩ :=
      debut_step_W_factor hq_deb hn3 hb_prime hb_dvd_A hBn
    have hnot_p_W : ¬ p ∣ ewSeq (n + 1) := fun hpW ↦ by
      have hleU := ewSeq_le_maxPrimeMult (N := N) (i := n + 1) (by omega) (by omega) hpW
      have hq_le_W := Nat.le_of_dvd (one_le_ewSeq (by omega)) hq_dvd_W
      omega
    let v := ewSeq (n + 1) / q
    have hW_eq : ewSeq (n + 1) = q * v := (Nat.mul_div_cancel' hq_dvd_W).symm
    have hu_le_v : u ≤ v := Nat.le_of_dvd hv_pos hu_dvd_v
    have hv_le_U : v ≤ U := by
      by_cases hpA : p ∣ ewSeq (n - 1)
      · have hA_le_U := ewSeq_le_maxPrimeMult (N := N) (i := n - 1) (by omega) (by omega) hpA
        have hA_ne2 : ewSeq (n - 1) ≠ 2 := fun hA2 ↦ by
          rw [hA2] at hpA hb_dvd_A
          have hp2 := (Nat.dvd_prime Nat.prime_two).mp hpA |>.resolve_left hp.ne_one
          have hb2 := (Nat.dvd_prime Nat.prime_two).mp hb_dvd_A |>.resolve_left hb_prime.ne_one
          exact hb_ne_p (hb2.trans hp2.symm)
        have hA_ge2 : 2 ≤ ewSeq (n - 1) :=
          le_trans hp.two_le (Nat.le_of_dvd (one_le_ewSeq (by omega)) hpA)
        let r := (ewSeq (n - 1) - 1).minFac
        have hr_pr : r.Prime := Nat.minFac_prime (by omega)
        have hr_dvd : r ∣ ewSeq (n - 1) - 1 := Nat.minFac_dvd _
        have hr_le : r ≤ ewSeq (n - 1) - 1 := Nat.le_of_dvd (by omega) hr_dvd
        have hr_not_A : ¬ r ∣ ewSeq (n - 1) := fun hrA ↦ by
          have hd := Nat.dvd_sub hrA hr_dvd
          rw [show ewSeq (n - 1) - (ewSeq (n - 1) - 1) = 1 by omega] at hd
          exact hr_pr.not_dvd_one hd
        have hr_ne_b : r ≠ b := fun h ↦ hr_not_A (h ▸ hb_dvd_A)
        have hr_not_B : ¬ r ∣ ewSeq n := by
          rw [hBn]
          intro hrbq
          rcases hr_pr.dvd_mul.mp hrbq with hrb | hrq
          · exact hr_ne_b ((Nat.dvd_prime hb_prime).mp hrb |>.resolve_left hr_pr.ne_one)
          · have hreq := (Nat.dvd_prime hq_pr).mp hrq |>.resolve_left hr_pr.ne_one
            omega
        have hqr_unused : ∀ j, 1 ≤ j → j < n + 1 → ewSeq j ≠ q * r := fun j hj1 hjn hjeq ↦ by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjn) with hjn_lt | rfl
          · exact hq_deb.2.1.2 j hj1 hjn_lt (by rw [hjeq]; exact dvd_mul_right q r)
          · rw [hBn] at hjeq
            exact hr_ne_b (Nat.mul_right_cancel hq_pr.pos (by rw [mul_comm r q]; exact hjeq)).symm
        have hqr_adm : IsLocallyAdmissible (ewSeq n) (ewSeq (n - 1)) (q * r) := by
          have hq_mem_B : q ∈ primeSupport (ewSeq n) := mem_primeSupport.mpr
            ⟨hq_pr, by rw [hBn]; exact dvd_mul_left q b, ewSeq_ne_zero (by omega)⟩
          have hq_not_A : q ∉ primeSupport (ewSeq (n - 1)) := fun hmem ↦
            hq_deb.2.1.2 (n - 1) (by omega) (by omega) (mem_primeSupport.mp hmem).2.1
          have hr_not_Bm : r ∉ primeSupport (ewSeq n) := fun hmem ↦
            hr_not_B (mem_primeSupport.mp hmem).2.1
          have hr_not_Am : r ∉ primeSupport (ewSeq (n - 1)) := fun hmem ↦
            hr_not_A (mem_primeSupport.mp hmem).2.1
          exact isLocallyAdmissible_mul_prime hq_mem_B hq_not_A hr_pr hr_not_Bm hr_not_Am
        have hW_le := ewSeq_le_of_isLocallyAdmissible (by omega : 3 ≤ n + 1) hqr_unused hqr_adm
        rw [hW_eq] at hW_le
        have hv_le_r := Nat.le_of_mul_le_mul_left hW_le hq_pr.pos
        omega
      · have hW_le := debut_pQ_adm_unused hp hq_deb hBn hb_ne_p hpA hnot_p_B hn3
        rw [hW_eq, mul_comm p q] at hW_le
        exact le_trans (Nat.le_of_mul_le_mul_left hW_le hq_pr.pos) hpU
    have huU_R : (u : ℝ) ≤ (U : ℝ) := by exact_mod_cast le_trans hu_le_v hv_le_U
    let m := rescalingUp p u U
    have hm_bd := rescalingUp_bounds hp hu_prime.one_le huU_R
    have hm_gt_U : U < m := by exact_mod_cast hm_bd.1
    have hm_le_pU : m ≤ p * U := by exact_mod_cast hm_bd.2
    have hm_supp : primeSupport m = insert p {u} := by
      rw [primeSupport_rescalingUp hp hu_prime.one_le huU_R, primeSupport_prime hu_prime]
    have hm_unused : ∀ j, 1 ≤ j → j < n + 2 → ewSeq j ≠ m := fun j hj1 hjn hjeq ↦ by
      have hp_dvd_j : p ∣ ewSeq j := hjeq ▸ p_dvd_rescalingUp hp hu_prime.one_le huU_R
      have hj_le_U := ewSeq_le_maxPrimeMult (N := N) hj1 (by omega) hp_dvd_j
      omega
    have hm_adm : IsLocallyAdmissible (ewSeq (n + 1)) (ewSeq n) m := by
      have hu_mem_m : u ∈ primeSupport m := by rw [hm_supp]; simp
      have hp_mem_m : p ∈ primeSupport m := by rw [hm_supp]; simp
      have hp_not_W : p ∉ primeSupport (ewSeq (n + 1)) := fun hmem ↦
        hnot_p_W (mem_primeSupport.mp hmem).2.1
      refine ⟨⟨u, Finset.mem_inter.mpr ⟨hu_mem_m, hu_mem_W⟩⟩, ?_,
        ⟨p, Finset.mem_sdiff.mpr ⟨hp_mem_m, hp_not_W⟩⟩⟩
      rw [isLagTwoDisjoint_iff]
      intro t ht htn
      rw [hm_supp, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hnot_p_B (mem_primeSupport.mp htn).2.1
      · exact hu_not_n htn
    have hadm_eq : IsLocallyAdmissible (ewSeq (n + 2 - 1)) (ewSeq (n + 2 - 2)) m := by
      simpa [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] using hm_adm
    exact le_trans (ewSeq_le_of_isLocallyAdmissible (by omega : 3 ≤ n + 2) hm_unused hadm_eq)
      hm_le_pU
  let idx : ℕ → ℕ := fun q ↦ if h : q ∈ P_comp then Classical.choose (hcomp_step q h) else 0
  have hcomp_card : P_comp.card ≤ p * U := by
    have hinj : Set.InjOn (fun q ↦ ewSeq (idx q + 2)) (P_comp : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      dsimp only at heq
      have h1 : q₁ ∈ P_comp := Finset.mem_coe.mp hq₁
      have h2 : q₂ ∈ P_comp := Finset.mem_coe.mp hq₂
      let c₁ := Classical.choose (hcomp_step q₁ h1)
      let c₂ := Classical.choose (hcomp_step q₂ h2)
      have hs1 := Classical.choose_spec (hcomp_step q₁ h1)
      have hs2 := Classical.choose_spec (hcomp_step q₂ h2)
      have hidx1 : idx q₁ = c₁ := by simp [idx, h1, c₁]
      have hidx2 : idx q₂ = c₂ := by simp [idx, h2, c₂]
      rw [hidx1, hidx2] at heq
      have hc1 : 1 ≤ c₁ + 2 := by omega
      have hc2 : 1 ≤ c₂ + 2 := by omega
      have hinj_idx := ewSeq_injective hc1 hc2 heq
      have heq_idx : c₁ = c₂ := by omega
      have hs1_deb : DebutsAt q₁ c₁ := hs1.2.2.1
      have hs2_deb : DebutsAt q₂ c₂ := hs2.2.2.1
      exact debutsAt_unique hs1_deb (heq_idx ▸ hs2_deb) hs1.1
    have hmap : ∀ q ∈ P_comp, ewSeq (idx q + 2) ∈ Finset.Icc 1 (p * U) := fun q hq ↦ by
      have hs := Classical.choose_spec (hcomp_step q hq)
      have hidx : idx q = Classical.choose (hcomp_step q hq) := by simp [idx, hq]
      rw [hidx]
      exact Finset.mem_Icc.mpr ⟨one_le_ewSeq (by omega), hs.2.2.2⟩
    simpa using Finset.card_le_card_of_injOn (fun q ↦ ewSeq (idx q + 2)) hmap hinj
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc P_all.card ≤ (P_le ∪ P_top ∪ P_last ∪ P_comp).card := Finset.card_le_card hP_sub
    _ ≤ (P_le ∪ P_top ∪ P_last).card + P_comp.card := Finset.card_union_le _ _
    _ ≤ (P_le ∪ P_top).card + P_last.card + P_comp.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (P_le.card + P_top.card) + P_last.card + P_comp.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ (U.primeCounting + 1) + 2 + p * U :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hle_card (le_of_eq htop_card)) hlast_card)
          hcomp_card
    _ = U.primeCounting + p * U + 3 := by omega

/-- Quantitative unseen-frontier bound in terms of `maxPrimeMult p N`:
`Q_N ≤ C * U_{p,N} * log (U_{p,N} + 2)`. -/
theorem leastUnseenPrime_le_mul_log {p : ℕ} (hp : p.Prime) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N → (∃ i ∈ Finset.Icc 1 N, p ∣ ewSeq i) →
      (leastUnseenPrime N : ℝ) ≤
        C * (maxPrimeMult p N : ℝ) * Real.log ((maxPrimeMult p N : ℝ) + 2) := by
  obtain ⟨C₀, hC₀_pos, hpi⟩ := exists_const_prime_le_mul_log_of_primeCounting_le
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hp2 : 2 ≤ p := hp.two_le
  have h3p_ge6 : (6 : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast (by omega : 6 ≤ 3 * p)
  have hlog3p_pos : 0 < Real.log (3 * (p : ℝ)) := Real.log_pos (by linarith)
  let K : ℝ := Real.log (3 * (p : ℝ)) / Real.log 4 + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨C₀ * (3 * (p : ℝ)) * K, by positivity, fun {N} hN hocc ↦ ?_⟩
  let U := maxPrimeMult p N
  have hpU : p ≤ U := p_le_maxPrimeMult hocc
  have h2U : 2 ≤ U := le_trans hp2 hpU
  have hrank : (leastUnseenPrime N).primeCounting ≤ U.primeCounting + p * U + 3 :=
    primeCounting_leastUnseenPrime_le hp hN hocc
  have hU_pi : U.primeCounting ≤ U := primeCounting_le_self U
  have h3_le_pU : 3 ≤ p * U := by nlinarith
  have hU_le_pU : U ≤ p * U := Nat.le_mul_of_pos_left U hp.pos
  have hrank_le : (leastUnseenPrime N).primeCounting ≤ 3 * p * U := by
    calc (leastUnseenPrime N).primeCounting ≤ U.primeCounting + p * U + 3 := hrank
      _ ≤ p * U + p * U + p * U := Nat.add_le_add (Nat.add_le_add (le_trans hU_pi hU_le_pU) le_rfl)
          h3_le_pU
      _ = 3 * p * U := by ring
  let B : ℝ := 3 * (p : ℝ) * (U : ℝ)
  have hB_ge2 : 2 ≤ B := by
    have h12 : (12 : ℝ) ≤ 3 * (p : ℝ) * (U : ℝ) := by exact_mod_cast (by nlinarith : 12 ≤ 3 * p * U)
    dsimp only [B]; linarith
  have hrank_R : ((leastUnseenPrime N).primeCounting : ℝ) ≤ B := by
    dsimp only [B]; exact_mod_cast hrank_le
  have hQ_le := hpi (leastUnseenPrime N) (leastUnseenPrime_prime N) B hB_ge2 hrank_R
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have h4_le_U2 : (4 : ℝ) ≤ (U : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ U + 2)
  have hlog4_le : Real.log 4 ≤ Real.log ((U : ℝ) + 2) := Real.log_le_log (by norm_num) h4_le_U2
  have hlogU_le : Real.log (U : ℝ) ≤ Real.log ((U : ℝ) + 2) := Real.log_le_log hU_pos (by linarith)
  have hlogB_le : Real.log B ≤ K * Real.log ((U : ℝ) + 2) := by
    have hB_eq : B = (3 * (p : ℝ)) * (U : ℝ) := rfl
    rw [hB_eq, Real.log_mul (by positivity) hU_pos.ne']
    have hterm1 : Real.log (3 * (p : ℝ)) ≤
        (Real.log (3 * (p : ℝ)) / Real.log 4) * Real.log ((U : ℝ) + 2) := by
      have heq : Real.log (3 * (p : ℝ)) =
          (Real.log (3 * (p : ℝ)) / Real.log 4) * Real.log 4 := by field_simp [hlog4_pos.ne']
      calc Real.log (3 * (p : ℝ))
          = (Real.log (3 * (p : ℝ)) / Real.log 4) * Real.log 4 := heq
        _ ≤ (Real.log (3 * (p : ℝ)) / Real.log 4) * Real.log ((U : ℝ) + 2) := by gcongr
    have heqK : K * Real.log ((U : ℝ) + 2) =
        (Real.log (3 * (p : ℝ)) / Real.log 4) * Real.log ((U : ℝ) + 2) +
          Real.log ((U : ℝ) + 2) := by dsimp only [K]; ring
    linarith
  have hC₀B_nn : 0 ≤ C₀ * B := by positivity
  calc (leastUnseenPrime N : ℝ)
      ≤ C₀ * B * Real.log B := hQ_le
    _ ≤ C₀ * B * (K * Real.log ((U : ℝ) + 2)) := mul_le_mul_of_nonneg_left hlogB_le hC₀B_nn
    _ = (C₀ * (3 * (p : ℝ)) * K) * (U : ℝ) * Real.log ((U : ℝ) + 2) := by
        dsimp only [B]; ring

/-- Quantitative prefix-maximum bound in terms of `maxPrimeMult p N`:
`M_N ≤ C * U_{p,N} ^ 2 * (log (U_{p,N} + 2)) ^ 2`. -/
theorem prefixMax_le_sq_mul_log_sq {p : ℕ} (hp : p.Prime) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N → (∃ i ∈ Finset.Icc 1 N, p ∣ ewSeq i) →
      (prefixMax N : ℝ) ≤
        C * (maxPrimeMult p N : ℝ) ^ 2 * (Real.log ((maxPrimeMult p N : ℝ) + 2)) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hQ⟩ := leastUnseenPrime_le_mul_log hp
  refine ⟨C₁ ^ 2, sq_pos_of_pos hC₁_pos, fun {N} hN hocc ↦ ?_⟩
  have hlt : (prefixMax N : ℝ) ≤ ((leastUnseenPrime N : ℝ)) ^ 2 := by
    exact_mod_cast (prefixMax_lt_leastUnseenPrime_sq hN).le
  have hQ_le := hQ hN hocc
  have hQ_nn : 0 ≤ (leastUnseenPrime N : ℝ) := Nat.cast_nonneg _
  have hsq : ((leastUnseenPrime N : ℝ)) ^ 2 ≤
      (C₁ * (maxPrimeMult p N : ℝ) * Real.log ((maxPrimeMult p N : ℝ) + 2)) ^ 2 := by
    nlinarith [hQ_nn, hQ_le]
  calc (prefixMax N : ℝ)
      ≤ ((leastUnseenPrime N : ℝ)) ^ 2 := hlt
    _ ≤ (C₁ * (maxPrimeMult p N : ℝ) * Real.log ((maxPrimeMult p N : ℝ) + 2)) ^ 2 := hsq
    _ = C₁ ^ 2 * (maxPrimeMult p N : ℝ) ^ 2 *
          (Real.log ((maxPrimeMult p N : ℝ) + 2)) ^ 2 := by ring

end QuantitativeRecurrence

section FullEntryAndRecords

/-- Near-height proper replacement: for a finite set `T` of at least two primes and `p ∈ T`,
any `T`-full term `ewSeq i` (`i ≥ 3`) whose predecessor `ewSeq (i - 1)` is `T`-free or `T`-full
is preceded by a `T`-proper term `ewSeq j` (`1 ≤ j < i`) with `ewSeq i / p < ewSeq j < ewSeq i`. -/
theorem exists_proper_lt_of_isTFull {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime)
    (hcard : 2 ≤ T.card) {p : ℕ} (hpT : p ∈ T) {i : ℕ} (hi : 3 ≤ i)
    (hfull : IsTFull T (ewSeq i))
    (hpred : IsTFree T (ewSeq (i - 1)) ∨ IsTFull T (ewSeq (i - 1))) :
    ∃ j, 1 ≤ j ∧ j < i ∧ IsTProper T (ewSeq j) ∧
      (ewSeq i : ℝ) / (p : ℝ) < (ewSeq j : ℝ) ∧ ewSeq j < ewSeq i := by
  have hp : p.Prime := hT p hpT
  have hadm := ewSeq_isLocallyAdmissible hi
  have hi0 : ewSeq i ≠ 0 := ewSeq_ne_zero (by omega)
  obtain ⟨q, hqT, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) p
  have hq : q.Prime := hT q hqT
  have h_choice : ∃ h, h ∈ primeSupport (ewSeq i) ∧ h ∉ T ∧
      ((IsTFree T (ewSeq (i - 1)) ∧ h ∈ primeSupport (ewSeq (i - 1))) ∨
       (IsTFull T (ewSeq (i - 1)) ∧ h ∉ primeSupport (ewSeq (i - 1)))) := by
    rcases hpred with hB_free | hB_full
    · rcases hadm.1 with ⟨h, hh⟩
      rw [Finset.mem_inter] at hh
      exact ⟨h, hh.1, isTFree_iff.mp hB_free h hh.2, Or.inl ⟨hB_free, hh.2⟩⟩
    · rcases hadm.2.2 with ⟨h, hh⟩
      rw [Finset.mem_sdiff] at hh
      exact ⟨h, hh.1, fun hmem ↦ hh.2 (hB_full hmem), Or.inr ⟨hB_full, hh.2⟩⟩
  rcases h_choice with ⟨h, hh_mem, hh_not_T, hB_cases⟩
  rcases mem_primeSupport.mp hh_mem with ⟨hh_pr, hh_dvd, _⟩
  have hp_dvd : p ∣ ewSeq i := (mem_primeSupport.mp (hfull hpT)).2.1
  have hq_dvd : q ∣ ewSeq i := (mem_primeSupport.mp (hfull hqT)).2.1
  have hp_ne_h : p ≠ h := fun heq ↦ hh_not_T (heq ▸ hpT)
  have hq_ne_h : q ≠ h := fun heq ↦ hh_not_T (heq ▸ hqT)
  have hph_dvd : p * h ∣ ewSeq i :=
    ((Nat.coprime_primes hp hh_pr).mpr hp_ne_h).mul_dvd_of_dvd_of_dvd hp_dvd hh_dvd
  have hcop_q_ph : Nat.Coprime q (p * h) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hq hp).mpr hqp)
      ((Nat.coprime_primes hq hh_pr).mpr hq_ne_h)
  have hqph_le : q * (p * h) ≤ ewSeq i :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) (hcop_q_ph.mul_dvd_of_dvd_of_dvd hq_dvd hph_dvd)
  have hph_lt : p * h < ewSeq i := by
    have h2q : 2 ≤ q := hq.two_le
    have hph_pos : 0 < p * h := Nat.mul_pos hp.pos hh_pr.pos
    have : 2 * (p * h) ≤ q * (p * h) := Nat.mul_le_mul_right (p * h) h2q
    omega
  have h_lt_R : (h : ℝ) < (ewSeq i : ℝ) := by
    have h2p : 2 ≤ p := hp.two_le
    have : h < p * h := by nlinarith [hh_pr.pos]
    exact_mod_cast lt_trans this hph_lt
  have hph_lt_R : ((p * h : ℕ) : ℝ) < (ewSeq i : ℝ) := by exact_mod_cast hph_lt
  have hnot_pow : ∀ k : ℕ, (ewSeq i : ℝ) ≠ ((p ^ k * h : ℕ) : ℝ) := fun k heq ↦ by
    have hnat : ewSeq i = p ^ k * h := by exact_mod_cast heq
    rcases hq.dvd_mul.mp (hnat ▸ hq_dvd) with hqpow | hqh
    · exact hqp ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hqpow) |>.resolve_left hq.ne_one)
    · exact hq_ne_h ((Nat.dvd_prime hh_pr).mp hqh |>.resolve_left hq.ne_one)
  let w := rescalingDown p h (ewSeq i : ℝ)
  have hw_bd := rescalingDown_bounds hp hh_pr.one_le h_lt_R
  have hw_div_lt := div_lt_rescalingDown_of_not_pow hp hh_pr.one_le h_lt_R hnot_pow
  have hw_lt : w < ewSeq i := by exact_mod_cast hw_bd.2
  have hw_supp : primeSupport w = insert p {h} := by
    rw [primeSupport_rescalingDown hp hh_pr.one_le hph_lt_R, primeSupport_prime hh_pr]
  have hw_prop : IsTProper T w := by
    have hp_mem_w : p ∈ primeSupport w := by rw [hw_supp]; simp
    refine ⟨⟨p, Finset.mem_inter.mpr ⟨hp_mem_w, hpT⟩⟩, fun hsub ↦ ?_⟩
    have hq_mem_w := hsub hqT
    rw [hw_supp, Finset.mem_insert, Finset.mem_singleton] at hq_mem_w
    rcases hq_mem_w with rfl | rfl
    · exact hqp rfl
    · exact hq_ne_h rfl
  have hw_adm : IsLocallyAdmissible (ewSeq (i - 1)) (ewSeq (i - 2)) w := by
    have hp_mem_w : p ∈ primeSupport w := by rw [hw_supp]; simp
    have hh_mem_w : h ∈ primeSupport w := by rw [hw_supp]; simp
    have hlag : IsLagTwoDisjoint (ewSeq (i - 2)) w := by
      rw [isLagTwoDisjoint_iff]
      intro t ht htA
      rw [hw_supp, Finset.mem_insert, Finset.mem_singleton] at ht
      have hlag_i := hadm.2.1
      rw [isLagTwoDisjoint_iff] at hlag_i
      rcases ht with ht_eq | ht_eq
      · rw [ht_eq] at htA; exact hlag_i p (hfull hpT) htA
      · rw [ht_eq] at htA; exact hlag_i h hh_mem htA
    rcases hB_cases with ⟨hB_free, hh_mem_B⟩ | ⟨_, hh_not_B⟩
    · have hp_not_B : p ∉ primeSupport (ewSeq (i - 1)) :=
        Finset.disjoint_right.mp hB_free hpT
      exact ⟨⟨h, Finset.mem_inter.mpr ⟨hh_mem_w, hh_mem_B⟩⟩, hlag,
        ⟨p, Finset.mem_sdiff.mpr ⟨hp_mem_w, hp_not_B⟩⟩⟩
    · rename_i hB_full
      exact ⟨⟨p, Finset.mem_inter.mpr ⟨hp_mem_w, hB_full hpT⟩⟩, hlag,
        ⟨h, Finset.mem_sdiff.mpr ⟨hh_mem_w, hh_not_B⟩⟩⟩
  obtain ⟨j, hj1, hji, hj_eq⟩ :=
    exists_index_lt_of_lt_ewSeq_of_isLocallyAdmissible hi hw_adm hw_lt
  refine ⟨j, hj1, hji, ?_, ?_, ?_⟩
  · simpa [hj_eq] using hw_prop
  · simpa [hj_eq] using hw_div_lt
  · simpa [hj_eq] using hw_lt

/-- Largest `T`-proper term `H_N` among `ewSeq 1, ..., ewSeq N` (`0` if none has occurred). -/
noncomputable def properMax (T : Finset ℕ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun i ↦ IsTProper T (ewSeq i))).sup ewSeq

/-- Definitional unfolding of `properMax`. -/
theorem properMax_def (T : Finset ℕ) (N : ℕ) :
    properMax T N = ((Finset.Icc 1 N).filter (fun i ↦ IsTProper T (ewSeq i))).sup ewSeq :=
  rfl

/-- Every `T`-proper term `ewSeq i` with `1 ≤ i ≤ N` is at most `properMax T N`. -/
theorem ewSeq_le_properMax {T : Finset ℕ} {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N)
    (hprop : IsTProper T (ewSeq i)) : ewSeq i ≤ properMax T N :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hiN⟩, hprop⟩)

/-- `properMax T` is monotone in `N`. -/
theorem properMax_mono (T : Finset ℕ) : Monotone (properMax T) := fun _ _ hab ↦
  Finset.sup_mono (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab))

/-- At a proper record index `N`, `properMax T N = ewSeq N`. -/
theorem properMax_eq_of_isProperRecord {T : Finset ℕ} {N : ℕ} (hrec : IsProperRecord T N) :
    properMax T N = ewSeq N := by
  refine le_antisymm ?_ (ewSeq_le_properMax hrec.1 le_rfl hrec.2.1)
  refine Finset.sup_le fun i hi ↦ ?_
  rcases Finset.mem_filter.mp hi with ⟨hi_icc, hi_prop⟩
  rcases Finset.mem_Icc.mp hi_icc with ⟨hi1, hiN⟩
  rcases eq_or_lt_of_le hiN with rfl | hilt
  · exact le_rfl
  · exact (hrec.2.2 i hi1 hilt hi_prop).le

/-- Post-cutoff full-value envelope: every `T`-full term `ewSeq i` with `m < i ≤ N` satisfies
`ewSeq i < p * properMax T N` for every `p ∈ T`. -/
theorem ewSeq_lt_mul_properMax {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) (hcard : 2 ≤ T.card)
    {p : ℕ} (hpT : p ∈ T) {n₀ m N i : ℕ} (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1)) (hmi : m < i) (hiN : i ≤ N)
    (hfull : IsTFull T (ewSeq i)) :
    ewSeq i < p * properMax T N := by
  obtain ⟨hi3, hpred⟩ := isTFree_or_isTFull_pred_of_isTFull_gt hcard hcut hm hstart hmi hfull
  obtain ⟨j, hj1, hji, hj_prop, hj_div_lt, _⟩ :=
    exists_proper_lt_of_isTFull hT hcard hpT hi3 hfull hpred
  have hj_le_max : ewSeq j ≤ properMax T N := ewSeq_le_properMax hj1 (le_trans hji.le hiN) hj_prop
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hT p hpT).pos
  have h_lt_mul_j : ewSeq i < p * ewSeq j := by
    exact_mod_cast (div_lt_iff₀' hp_pos).mp hj_div_lt
  exact lt_of_lt_of_le h_lt_mul_j (Nat.mul_le_mul_left p hj_le_max)

/-- Under infinitely many post-cutoff `T`-covered episodes, there exist arbitrarily large
proper-record indices `N > max B m` with `ewSeq N > B`. -/
theorem exists_properRecord_gt {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) (hcard : 2 ≤ T.card)
    {n₀ m : ℕ} (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1))
    (hinf : {s : ℕ | n₀ < s ∧ StartsTCoveredEpisode T s}.Infinite) (B : ℕ) :
    ∃ N, B < N ∧ m < N ∧ IsProperRecord T N ∧ B < ewSeq N := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  let p := T.min' hne
  have hpT : p ∈ T := Finset.min'_mem T hne
  have hp : p.Prime := hT p hpT
  let K : ℕ := max (prefixMax B) (properMax T m)
  obtain ⟨M₀, hM₀⟩ := exists_index_gt_of_ewSeq_le (p * K)
  obtain ⟨s, ⟨hs_gt, hs_start⟩, hs_large⟩ := hinf.exists_gt (max (max n₀ m) M₀)
  have hms : m < s := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hs_large
  have hs_full : IsTFull T (ewSeq s) := isTFull_of_startsTCoveredEpisode_gt hcut hs_start hs_gt
  obtain ⟨hs3, hpred⟩ := isTFree_or_isTFull_pred_of_isTFull_gt hcard hcut hm hstart hms hs_full
  obtain ⟨j, hj1, _, hj_prop, hj_div_lt, _⟩ :=
    exists_proper_lt_of_isTFull hT hcard hpT hs3 hs_full hpred
  have hs_gt_pK : p * K < ewSeq s := hM₀ s (lt_of_le_of_lt (le_max_right _ _) hs_large).le
  have hK_lt_j : K < ewSeq j := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hK_lt_div : (K : ℝ) < (ewSeq s : ℝ) / (p : ℝ) := by
      rw [lt_div_iff₀' hp_pos]
      exact_mod_cast hs_gt_pK
    exact_mod_cast lt_trans hK_lt_div hj_div_lt
  let S : Finset ℕ := (Finset.Icc 1 j).filter (fun k ↦ IsTProper T (ewSeq k))
  have hj_mem_S : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, le_rfl⟩, hj_prop⟩
  obtain ⟨N, hN_mem, hN_sup⟩ := Finset.exists_mem_eq_sup S ⟨j, hj_mem_S⟩ ewSeq
  rcases Finset.mem_filter.mp hN_mem with ⟨hN_icc, hN_prop⟩
  rcases Finset.mem_Icc.mp hN_icc with ⟨hN1, hNj⟩
  have hK_lt_N : K < ewSeq N := by
    have hj_le_sup : ewSeq j ≤ S.sup ewSeq := Finset.le_sup hj_mem_S
    rw [hN_sup] at hj_le_sup
    exact lt_of_lt_of_le hK_lt_j hj_le_sup
  have hB_lt_ewN : B < ewSeq N := by
    have h1 := le_prefixMax B
    have h2 : prefixMax B ≤ K := le_max_left _ _
    omega
  have hB_lt_N : B < N := by
    by_contra hNB
    push Not at hNB
    have h1 := ewSeq_le_prefixMax hN1 hNB
    have h2 : prefixMax B ≤ K := le_max_left _ _
    omega
  have hm_lt_N : m < N := by
    by_contra hNm
    push Not at hNm
    have h1 := ewSeq_le_properMax hN1 hNm hN_prop
    have h2 : properMax T m ≤ K := le_max_right _ _
    omega
  have hrec : IsProperRecord T N := by
    refine ⟨hN1, hN_prop, fun i hi1 hiN hi_prop ↦ ?_⟩
    have hiS : i ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, le_trans hiN.le hNj⟩, hi_prop⟩
    have hle : ewSeq i ≤ ewSeq N := by rw [← hN_sup]; exact Finset.le_sup hiS
    have hne_ew : ewSeq i ≠ ewSeq N := fun heq ↦ by
      have := ewSeq_injective hi1 hN1 heq; omega
    exact lt_of_le_of_ne hle hne_ew
  exact ⟨N, hB_lt_N, hm_lt_N, hrec, hB_lt_ewN⟩

/-- Under infinitely many post-cutoff `T`-covered episodes, `properMax T N → ∞` as `N → ∞`. -/
theorem tendsto_properMax {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) (hcard : 2 ≤ T.card)
    {n₀ : ℕ} (hcut : IsNegSatCutoff T n₀)
    (hinf : {s : ℕ | n₀ < s ∧ StartsTCoveredEpisode T s}.Infinite) :
    Filter.Tendsto (properMax T) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  obtain ⟨s, hs_gt, hs_start⟩ := hinf.nonempty
  have hs2 : 2 ≤ s := hs_start.1
  let m := s - 1
  have hm : n₀ < m + 1 := by omega
  have hstart : StartsTCoveredEpisode T (m + 1) := by
    simpa [m, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  intro B
  obtain ⟨N, _, _, hrec, hB_lt⟩ := exists_properRecord_gt hT hcard hcut hm hstart hinf B
  refine ⟨N, fun K hNK ↦ ?_⟩
  have h1 : ewSeq N ≤ properMax T N := ewSeq_le_properMax hrec.1 le_rfl hrec.2.1
  have h2 : properMax T N ≤ properMax T K := properMax_mono T hNK
  omega

/-- Quantitative prefix bounds at sufficiently large post-cutoff proper records `N > m`:
`Q_N ≤ C₁ H_N log H_N`, `M_N ≤ C₂ H_N ^ 2 (log H_N) ^ 2`, and `M_N ≤ H_N ^ 4`. -/
theorem exists_record_history_bounds {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime)
    (hcard : 2 ≤ T.card) {n₀ m : ℕ} (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m < N → IsProperRecord T N →
      (leastUnseenPrime N : ℝ) ≤ C₁ * (ewSeq N : ℝ) * Real.log (ewSeq N : ℝ) ∧
      (prefixMax N : ℝ) ≤ C₂ * (ewSeq N : ℝ) ^ 2 * (Real.log (ewSeq N : ℝ)) ^ 2 ∧
      prefixMax N ≤ (ewSeq N) ^ 4 := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  let p := T.min' hne
  have hpT : p ∈ T := Finset.min'_mem T hne
  have hp : p.Prime := hT p hpT
  obtain ⟨C_a, hC_a, h_q⟩ := leastUnseenPrime_le_mul_log hp
  obtain ⟨C_b, hC_b, h_m⟩ := prefixMax_le_sq_mul_log_sq hp
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlogp1_pos : 0 < Real.log ((p : ℝ) + 1) := Real.log_pos (by linarith)
  let K_log : ℝ := Real.log ((p : ℝ) + 1) + 1
  have hK_log_pos : 0 < K_log := by positivity
  let C₁ : ℝ := C_a * (p : ℝ) * K_log
  let C₂ : ℝ := C_b * (p : ℝ) ^ 2 * K_log ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  let B : ℕ := max 3 (max (prefixMax m) (Nat.ceil (4 * C₂)))
  obtain ⟨N₀, hN₀⟩ := exists_index_gt_of_ewSeq_le B
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, N₀, fun N hNN₀ hmN hrec ↦ ?_⟩
  have hB_lt_H : B < ewSeq N := hN₀ N hNN₀
  have h4_le_H : 4 ≤ ewSeq N := by have : 3 ≤ B := le_max_left _ _; omega
  have hm_pref_lt : prefixMax m < ewSeq N := by
    have : prefixMax m ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have h4C2_le_H : 4 * C₂ ≤ (ewSeq N : ℝ) := by
    have h1 : Nat.ceil (4 * C₂) ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : (Nat.ceil (4 * C₂) : ℝ) ≤ (ewSeq N : ℝ) := by
      exact_mod_cast (lt_of_le_of_lt h1 hB_lt_H).le
    exact (Nat.le_ceil (4 * C₂)).trans h2
  have hm2 : 2 ≤ m + 1 := hstart.1
  have hN2 : 2 ≤ N := by omega
  have hocc : ∃ i ∈ Finset.Icc 1 N, p ∣ ewSeq i := by
    refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, hmN⟩, ?_⟩
    exact (mem_primeSupport.mp ((isTFull_of_startsTCoveredEpisode_gt hcut hstart hm) hpT)).2.1
  have hU_le : maxPrimeMult p N ≤ p * ewSeq N := by
    rw [maxPrimeMult_def]
    refine Finset.sup_le fun i hi ↦ ?_
    rcases Finset.mem_filter.mp hi with ⟨hi_icc, hi_dvd⟩
    rcases Finset.mem_Icc.mp hi_icc with ⟨hi1, hiN⟩
    by_cases him : i ≤ m
    · have h1 := ewSeq_le_prefixMax hi1 him
      have h2 := Nat.le_mul_of_pos_left (ewSeq N) hp.pos
      omega
    · push Not at him
      have hi_mem : p ∈ primeSupport (ewSeq i) :=
        mem_primeSupport.mpr ⟨hp, hi_dvd, ewSeq_ne_zero hi1⟩
      rcases isTFree_or_isTFull_or_isTProper T (ewSeq i) with hfree | hfull | hprop
      · exact absurd hpT (isTFree_iff.mp hfree p hi_mem)
      · have hlt := ewSeq_lt_mul_properMax hT hcard hpT hcut hm hstart him hiN hfull
        rw [properMax_eq_of_isProperRecord hrec] at hlt
        exact hlt.le
      · have hle := ewSeq_le_properMax hi1 hiN hprop
        rw [properMax_eq_of_isProperRecord hrec] at hle
        exact le_trans hle (Nat.le_mul_of_pos_left (ewSeq N) hp.pos)
  have hU2_le : maxPrimeMult p N + 2 ≤ (p + 1) * ewSeq N := by
    have : 2 ≤ ewSeq N := by omega
    nlinarith
  have hH_pos : (0 : ℝ) < (ewSeq N : ℝ) := by positivity
  have h1_le_logH : 1 ≤ Real.log (ewSeq N : ℝ) := by
    have h2 : (4 : ℝ) ≤ (ewSeq N : ℝ) := by exact_mod_cast h4_le_H
    have hexp : Real.exp 1 ≤ (ewSeq N : ℝ) := exp_one_le_four.trans h2
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hlogH_pos : 0 < Real.log (ewSeq N : ℝ) := by linarith
  have hlogU_le : Real.log ((maxPrimeMult p N : ℝ) + 2) ≤ K_log * Real.log (ewSeq N : ℝ) := by
    have hU2_pos : (0 : ℝ) < (maxPrimeMult p N : ℝ) + 2 := by positivity
    have hU2_R : (maxPrimeMult p N : ℝ) + 2 ≤ ((p : ℝ) + 1) * (ewSeq N : ℝ) := by
      exact_mod_cast hU2_le
    calc Real.log ((maxPrimeMult p N : ℝ) + 2)
        ≤ Real.log (((p : ℝ) + 1) * (ewSeq N : ℝ)) := Real.log_le_log hU2_pos hU2_R
      _ = Real.log ((p : ℝ) + 1) + Real.log (ewSeq N : ℝ) :=
          Real.log_mul (by positivity) hH_pos.ne'
      _ ≤ Real.log ((p : ℝ) + 1) * Real.log (ewSeq N : ℝ) + 1 * Real.log (ewSeq N : ℝ) :=
          add_le_add (le_mul_of_one_le_right hlogp1_pos.le h1_le_logH) (by linarith)
      _ = K_log * Real.log (ewSeq N : ℝ) := by dsimp only [K_log]; ring
  have hU_R : (maxPrimeMult p N : ℝ) ≤ (p : ℝ) * (ewSeq N : ℝ) := by exact_mod_cast hU_le
  have hU_nn : 0 ≤ (maxPrimeMult p N : ℝ) := Nat.cast_nonneg _
  have hlogU_nn : 0 ≤ Real.log ((maxPrimeMult p N : ℝ) + 2) :=
    Real.log_nonneg (by linarith : (1 : ℝ) ≤ (maxPrimeMult p N : ℝ) + 2)
  have h_frontier : (leastUnseenPrime N : ℝ) ≤ C₁ * (ewSeq N : ℝ) * Real.log (ewSeq N : ℝ) := by
    calc (leastUnseenPrime N : ℝ)
        ≤ C_a * (maxPrimeMult p N : ℝ) * Real.log ((maxPrimeMult p N : ℝ) + 2) := h_q hN2 hocc
      _ ≤ C_a * ((p : ℝ) * (ewSeq N : ℝ)) * (K_log * Real.log (ewSeq N : ℝ)) := by gcongr
      _ = C₁ * (ewSeq N : ℝ) * Real.log (ewSeq N : ℝ) := by dsimp only [C₁]; ring
  have h_history : (prefixMax N : ℝ) ≤ C₂ * (ewSeq N : ℝ) ^ 2 * (Real.log (ewSeq N : ℝ)) ^ 2 := by
    have hsq1 : (maxPrimeMult p N : ℝ) ^ 2 ≤ ((p : ℝ) * (ewSeq N : ℝ)) ^ 2 := by nlinarith
    have hsq2 : (Real.log ((maxPrimeMult p N : ℝ) + 2)) ^ 2 ≤
        (K_log * Real.log (ewSeq N : ℝ)) ^ 2 := by nlinarith
    calc (prefixMax N : ℝ)
        ≤ C_b * (maxPrimeMult p N : ℝ) ^ 2 * (Real.log ((maxPrimeMult p N : ℝ) + 2)) ^ 2 :=
          h_m hN2 hocc
      _ ≤ C_b * ((p : ℝ) * (ewSeq N : ℝ)) ^ 2 * (K_log * Real.log (ewSeq N : ℝ)) ^ 2 := by
          gcongr
      _ = C₂ * (ewSeq N : ℝ) ^ 2 * (Real.log (ewSeq N : ℝ)) ^ 2 := by dsimp only [C₂]; ring
  have h_poly : prefixMax N ≤ (ewSeq N) ^ 4 := by
    have hsqr_pos : 0 < Real.sqrt (ewSeq N : ℝ) := Real.sqrt_pos.mpr hH_pos
    have hlog_sqr : Real.log (ewSeq N : ℝ) ≤ 2 * Real.sqrt (ewSeq N : ℝ) := by
      have h1 : Real.log (Real.sqrt (ewSeq N : ℝ)) ≤ Real.sqrt (ewSeq N : ℝ) :=
        (Real.log_le_sub_one_of_pos hsqr_pos).trans (by linarith)
      rw [Real.log_sqrt hH_pos.le] at h1
      linarith
    have hlog_sq : (Real.log (ewSeq N : ℝ)) ^ 2 ≤ 4 * (ewSeq N : ℝ) := by
      calc (Real.log (ewSeq N : ℝ)) ^ 2
          ≤ (2 * Real.sqrt (ewSeq N : ℝ)) ^ 2 := by nlinarith [hlogH_pos]
        _ = 4 * (Real.sqrt (ewSeq N : ℝ)) ^ 2 := by ring
        _ = 4 * (ewSeq N : ℝ) := by rw [Real.sq_sqrt hH_pos.le]
    have h_R : (prefixMax N : ℝ) ≤ (ewSeq N : ℝ) ^ 4 := by
      calc (prefixMax N : ℝ)
          ≤ C₂ * (ewSeq N : ℝ) ^ 2 * (Real.log (ewSeq N : ℝ)) ^ 2 := h_history
        _ ≤ C₂ * (ewSeq N : ℝ) ^ 2 * (4 * (ewSeq N : ℝ)) := by gcongr
        _ = (4 * C₂) * (ewSeq N : ℝ) ^ 3 := by ring
        _ ≤ (ewSeq N : ℝ) * (ewSeq N : ℝ) ^ 3 := by gcongr
        _ = (ewSeq N : ℝ) ^ 4 := by ring
    exact_mod_cast h_R
  exact ⟨h_frontier, h_history, h_poly⟩

/-- Lower bound for the selected `T`-full population at large proper records:
`F_N ≥ c * (H_N / log log H_N)` for all sufficiently large proper-record indices `N > m`. -/
theorem exists_source_population_lower_bound {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime)
    (hcard : 2 ≤ T.card) {n₀ m : ℕ} (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m < N → IsProperRecord T N →
      c * ((ewSeq N : ℝ) / Real.log (Real.log (ewSeq N : ℝ))) ≤ (fullCount T N : ℝ) := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  let p := T.min' hne
  have hpT : p ∈ T := Finset.min'_mem T hne
  have hp : p.Prime := hT p hpT
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  obtain ⟨q, hqT, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) p
  obtain ⟨_, _, _, _, N₁, hrec_bd⟩ := exists_record_history_bounds hT hcard hcut hm hstart
  obtain ⟨c₀, hc₀_pos, _, _, hrho_bd⟩ :=
    exists_const_div_log_log_le_rho (by norm_num : (0 : ℝ) < 9)
  rename_i X₀ hX₀_ge3
  obtain ⟨X₁, _, homega_bd⟩ :=
    exists_two_pow_omega_le_rpow (by norm_num : (0 : ℝ) < 9) (by norm_num : (0 : ℝ) < 1 / 2)
  let M_R : ℝ := max (max X₀ X₁) (max (Real.exp 2)
    (max ((24 * (p : ℝ) / c₀) ^ 4) ((8 * (p : ℝ) * (properCount T m : ℝ) / c₀) ^ 2)))
  let B_H : ℕ := max (max (rad T) (p + 1)) (Nat.ceil M_R)
  obtain ⟨N₂, hN₂⟩ := exists_index_gt_of_ewSeq_le B_H
  refine ⟨c₀ / (4 * (p : ℝ)), by positivity, max N₁ N₂, fun N hNN₀ hmN hrec ↦ ?_⟩
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNN₀
  have hB_lt_H : B_H < ewSeq N := hN₂ N (le_trans (le_max_right _ _) hNN₀)
  have h_poly : prefixMax N ≤ (ewSeq N) ^ 4 := (hrec_bd N hN₁ hmN hrec).2.2
  have hpred := isTFull_pred_of_isTProper_gt hcut hm hstart hmN hrec.2.1
  have hm2N : m + 2 ≤ N := hpred.1
  have hV_full : IsTFull T (ewSeq (N - 1)) := hpred.2.1
  have hA_free : IsTFree T (ewSeq (N - 2)) := hpred.2.2
  have hN3 : 3 ≤ N := by have := hstart.1; omega
  let A := ewSeq (N - 2)
  let V := ewSeq (N - 1)
  let H := ewSeq N
  let D := rad T * A * V
  have hD_pos : 1 ≤ D := Nat.mul_pos
    (Nat.mul_pos (one_le_rad_of_prime hT) (one_le_ewSeq (by omega))) (one_le_ewSeq (by omega))
  have hrad_le_H : rad T ≤ H := by
    have : rad T ≤ B_H := le_trans (le_max_left _ _) (le_max_left _ _); omega
  have hp_lt_H : p < H := by
    have : p + 1 ≤ B_H := le_trans (le_max_right _ _) (le_max_left _ _); omega
  have hA_le_H4 : A ≤ H ^ 4 := le_trans (ewSeq_le_prefixMax (by omega) (by omega)) h_poly
  have hV_le_H4 : V ≤ H ^ 4 := le_trans (ewSeq_le_prefixMax (by omega) (by omega)) h_poly
  have hD_le_H9 : D ≤ H ^ 9 := by
    calc D = rad T * A * V := rfl
      _ ≤ H * H ^ 4 * H ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul hrad_le_H hA_le_H4) hV_le_H4
      _ = H ^ 9 := by ring
  have hM_le_H : M_R ≤ (H : ℝ) := by
    have h1 : Nat.ceil M_R ≤ B_H := le_max_right _ _
    have h2 : (Nat.ceil M_R : ℝ) ≤ (H : ℝ) := by exact_mod_cast (lt_of_le_of_lt h1 hB_lt_H).le
    exact (Nat.le_ceil M_R).trans h2
  have hH_ge_X₀ : X₀ ≤ (H : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM_le_H
  have hH_ge_X₁ : X₁ ≤ (H : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM_le_H
  have hH_ge_e2 : Real.exp 2 ≤ (H : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_le_H
  have hH_ge_24 : (24 * (p : ℝ) / c₀) ^ 4 ≤ (H : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM_le_H
  have hH_ge_Pm : (8 * (p : ℝ) * (properCount T m : ℝ) / c₀) ^ 2 ≤ (H : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      hM_le_H
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (lt_trans hp.pos hp_lt_H)
  have hD_le_Hr9 : (D : ℝ) ≤ (H : ℝ) ^ (9 : ℝ) := by
    have : ((H ^ 9 : ℕ) : ℝ) = (H : ℝ) ^ (9 : ℝ) := by norm_cast
    rw [← this]; exact_mod_cast hD_le_H9
  have hrho_D := hrho_bd (H : ℝ) hH_ge_X₀ D hD_pos hD_le_Hr9
  have homega_D := homega_bd (H : ℝ) hH_ge_X₁ D hD_pos hD_le_Hr9
  let z : ℝ := (H : ℝ) / (p : ℝ)
  have hz_pos : 0 < z := div_pos hH_pos hp_pos_R
  have hcop_ge : z * rho D - 2 * (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors D ≤
      (coprimeCount z D : ℝ) := by
    linarith [(abs_le.mp (abs_coprimeCount_sub_mul_rho_le hz_pos hD_pos)).1]
  let S_u : Finset ℕ := ((Finset.Ico 1 ⌈z⌉₊).filter (fun u ↦ Nat.Coprime u D)).erase 1
  have hcop_sub_le : coprimeCount z D - 1 ≤ S_u.card := by
    rw [coprimeCount_def]
    let s₀ := (Finset.Ico 1 ⌈z⌉₊).filter (fun u ↦ Nat.Coprime u D)
    by_cases h1 : 1 ∈ s₀
    · have hcard := Finset.card_erase_add_one h1
      change S_u.card + 1 = s₀.card at hcard
      exact Nat.sub_le_of_le_add (le_of_eq hcard.symm)
    · have heq : S_u = s₀ := Finset.erase_eq_of_notMem h1
      rw [heq]
      exact Nat.sub_le s₀.card 1
  have hS_u_le_proper : S_u.card ≤ properCount T N := by
    have hinj_pu : Function.Injective (fun u : ℕ ↦ p * u) := mul_right_injective₀ hp.ne_zero
    have hsub_img : S_u.image (fun u ↦ p * u) ⊆
        ((Finset.Icc 1 N).filter (fun i ↦ IsTProper T (ewSeq i))).image ewSeq := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      have hu_ne1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
      have hu_filt := Finset.mem_filter.mp (Finset.mem_erase.mp hu).2
      rcases mem_Ico_one_ceil_iff.mp hu_filt.1 with ⟨hu1, hu_lt_z⟩
      have hu2 : 2 ≤ u := by omega
      have huD : Nat.Coprime u D := hu_filt.2
      have hpu_lt_H : p * u < H := by
        exact_mod_cast (lt_div_iff₀' hp_pos_R).mp hu_lt_z
      have hu_disj_T : Disjoint (primeSupport u) T := by
        rw [Finset.disjoint_left]
        intro t ht_u ht_T
        have ht_dvd_D : t ∣ D := dvd_trans (Finset.dvd_prod_of_mem _ ht_T)
          (dvd_trans (dvd_mul_right _ A) (dvd_mul_right _ V))
        have hgcd := Nat.dvd_gcd (mem_primeSupport.mp ht_u).2.1 ht_dvd_D
        rw [huD] at hgcd
        exact (hT t ht_T).not_dvd_one hgcd
      have hpu_supp : primeSupport (p * u) = insert p (primeSupport u) := by
        simpa [pow_one] using primeSupport_pow_mul hp hu1 (by omega : 1 ≤ 1)
      have hpu_prop : IsTProper T (p * u) := by
        have hp_mem : p ∈ primeSupport (p * u) := by rw [hpu_supp]; simp
        refine ⟨⟨p, Finset.mem_inter.mpr ⟨hp_mem, hpT⟩⟩, fun hsub ↦ ?_⟩
        have hq_mem := hsub hqT
        rw [hpu_supp, Finset.mem_insert] at hq_mem
        rcases hq_mem with rfl | hq_u
        · exact hqp rfl
        · exact Finset.disjoint_left.mp hu_disj_T hq_u hqT
      have hpu_adm : IsLocallyAdmissible (ewSeq (N - 1)) (ewSeq (N - 2)) (p * u) := by
        have hp_mem_pu : p ∈ primeSupport (p * u) := by rw [hpu_supp]; simp
        let r := u.minFac
        have hr_pr : r.Prime := Nat.minFac_prime (by omega)
        have hr_dvd_u : r ∣ u := Nat.minFac_dvd u
        have hr_mem_pu : r ∈ primeSupport (p * u) := by
          rw [hpu_supp]
          exact Finset.mem_insert_of_mem (mem_primeSupport.mpr ⟨hr_pr, hr_dvd_u, by omega⟩)
        have hr_not_D : ¬ r ∣ D := fun hrD ↦ by
          have h := Nat.dvd_gcd hr_dvd_u hrD; rw [huD] at h; exact hr_pr.not_dvd_one h
        have hr_not_V : r ∉ primeSupport V := fun hmem ↦
          hr_not_D (dvd_trans (mem_primeSupport.mp hmem).2.1 (dvd_mul_left V (rad T * A)))
        have hlag : IsLagTwoDisjoint A (p * u) := by
          rw [isLagTwoDisjoint_iff]
          intro t ht htA
          rw [hpu_supp, Finset.mem_insert] at ht
          rcases ht with rfl | ht_u
          · exact isTFree_iff.mp hA_free p htA hpT
          · have ht_dvd_D : t ∣ D := dvd_trans (mem_primeSupport.mp htA).2.1
              (dvd_trans (dvd_mul_left A (rad T)) (dvd_mul_right _ V))
            have h := Nat.dvd_gcd (mem_primeSupport.mp ht_u).2.1 ht_dvd_D
            rw [huD] at h
            exact (mem_primeSupport.mp ht_u).1.not_dvd_one h
        exact ⟨⟨p, Finset.mem_inter.mpr ⟨hp_mem_pu, hV_full hpT⟩⟩, hlag,
          ⟨r, Finset.mem_sdiff.mpr ⟨hr_mem_pu, hr_not_V⟩⟩⟩
      obtain ⟨j, hj1, hjN_lt, hj_eq⟩ :=
        exists_index_lt_of_lt_ewSeq_of_isLocallyAdmissible hN3 hpu_adm hpu_lt_H
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hj1, hjN_lt.le⟩, ?_⟩, hj_eq⟩
      rwa [hj_eq]
    calc S_u.card = (S_u.image (fun u ↦ p * u)).card :=
          (Finset.card_image_of_injective S_u hinj_pu).symm
      _ ≤ (((Finset.Icc 1 N).filter (fun i ↦ IsTProper T (ewSeq i))).image ewSeq).card :=
          Finset.card_le_card hsub_img
      _ ≤ ((Finset.Icc 1 N).filter (fun i ↦ IsTProper T (ewSeq i))).card := Finset.card_image_le
      _ = properCount T N := (properCount_def T N).symm
  have hlogH_ge2 : 2 ≤ Real.log (H : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hH_ge_e2
  have hlogH_pos : 0 < Real.log (H : ℝ) := by linarith
  have hloglogH_pos : 0 < Real.log (Real.log (H : ℝ)) := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    have := Real.log_le_log (by norm_num) hlogH_ge2
    linarith
  have hloglogH_le_4 : Real.log (Real.log (H : ℝ)) ≤ 4 * (H : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (Real.log (H : ℝ)) ≤ Real.log (H : ℝ) :=
      (Real.log_le_sub_one_of_pos hlogH_pos).trans (by linarith)
    have h2 : Real.log ((H : ℝ) ^ (1 / 4 : ℝ)) ≤ (H : ℝ) ^ (1 / 4 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH_pos _)).trans (by linarith)
    rw [Real.log_rpow hH_pos] at h2
    linarith
  have hloglogH_le_2sqrt : Real.log (Real.log (H : ℝ)) ≤ 2 * Real.sqrt (H : ℝ) := by
    have h1 : Real.log (Real.log (H : ℝ)) ≤ Real.log (H : ℝ) :=
      (Real.log_le_sub_one_of_pos hlogH_pos).trans (by linarith)
    have hsqr_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hH_pos
    have h2 : Real.log (Real.sqrt (H : ℝ)) ≤ Real.sqrt (H : ℝ) :=
      (Real.log_le_sub_one_of_pos hsqr_pos).trans (by linarith)
    rw [Real.log_sqrt hH_pos.le] at h2
    linarith
  have h_err_bd : 2 * (H : ℝ) ^ (1 / 2 : ℝ) + 1 ≤
      (c₀ / (2 * (p : ℝ))) * ((H : ℝ) / Real.log (Real.log (H : ℝ))) := by
    rw [show (c₀ / (2 * (p : ℝ))) * ((H : ℝ) / Real.log (Real.log (H : ℝ))) =
      ((c₀ / (2 * (p : ℝ))) * (H : ℝ)) / Real.log (Real.log (H : ℝ)) by ring,
      le_div_iff₀ hloglogH_pos]
    have hH_ge1 : 1 ≤ (H : ℝ) := (Real.one_le_exp (by norm_num)).trans hH_ge_e2
    have h_one_le_rpow : 1 ≤ (H : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hH_ge1 (by norm_num)
    have h_lhs1 : (2 * (H : ℝ) ^ (1 / 2 : ℝ) + 1) * Real.log (Real.log (H : ℝ)) ≤
        (3 * (H : ℝ) ^ (1 / 2 : ℝ)) * (4 * (H : ℝ) ^ (1 / 4 : ℝ)) :=
      mul_le_mul (by linarith) hloglogH_le_4 hloglogH_pos.le (by positivity)
    have h_mul_eq : (3 * (H : ℝ) ^ (1 / 2 : ℝ)) * (4 * (H : ℝ) ^ (1 / 4 : ℝ)) =
        12 * (H : ℝ) ^ (3 / 4 : ℝ) := by
      calc (3 * (H : ℝ) ^ (1 / 2 : ℝ)) * (4 * (H : ℝ) ^ (1 / 4 : ℝ))
          = 12 * ((H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = 12 * (H : ℝ) ^ ((1 / 2 : ℝ) + 1 / 4) := by rw [← Real.rpow_add hH_pos]
        _ = 12 * (H : ℝ) ^ (3 / 4 : ℝ) := by norm_num
    have h_H14 : 24 * (p : ℝ) / c₀ ≤ (H : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hH_ge_24 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (24 * (p : ℝ) / c₀) 4, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; exact h1
    have h_12_le : 12 ≤ (c₀ / (2 * (p : ℝ))) * (H : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (c₀ / (2 * (p : ℝ))) * (24 * (p : ℝ) / c₀) = 12 := by
        field_simp [hc₀_pos.ne', hp_pos_R.ne']; norm_num
      calc 12 = (c₀ / (2 * (p : ℝ))) * (24 * (p : ℝ) / c₀) := h1.symm
        _ ≤ (c₀ / (2 * (p : ℝ))) * (H : ℝ) ^ (1 / 4 : ℝ) := by gcongr
    have h_rhs : 12 * (H : ℝ) ^ (3 / 4 : ℝ) ≤ (c₀ / (2 * (p : ℝ))) * (H : ℝ) := by
      have hH_split : (H : ℝ) ^ (1 / 4 : ℝ) * (H : ℝ) ^ (3 / 4 : ℝ) = (H : ℝ) := by
        rw [← Real.rpow_add hH_pos]; norm_num
      calc 12 * (H : ℝ) ^ (3 / 4 : ℝ)
          ≤ ((c₀ / (2 * (p : ℝ))) * (H : ℝ) ^ (1 / 4 : ℝ)) * (H : ℝ) ^ (3 / 4 : ℝ) := by
            gcongr
        _ = (c₀ / (2 * (p : ℝ))) * ((H : ℝ) ^ (1 / 4 : ℝ) * (H : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ = (c₀ / (2 * (p : ℝ))) * (H : ℝ) := by rw [hH_split]
    exact (h_lhs1.trans h_mul_eq.le).trans h_rhs
  have hP_lb : (c₀ / (2 * (p : ℝ))) * ((H : ℝ) / Real.log (Real.log (H : ℝ))) ≤
      (properCount T N : ℝ) := by
    have hcop_sub_R : (coprimeCount z D : ℝ) - 1 ≤ (properCount T N : ℝ) := by
      have h1 : ((coprimeCount z D - 1 : ℕ) : ℝ) ≤ (properCount T N : ℝ) := by
        exact_mod_cast le_trans hcop_sub_le hS_u_le_proper
      have h2 : (coprimeCount z D : ℝ) - 1 ≤ ((coprimeCount z D - 1 : ℕ) : ℝ) := by
        by_cases h0 : coprimeCount z D = 0
        · simp [h0]
        · rw [Nat.cast_sub (Nat.pos_of_ne_zero h0)]; norm_num
      exact h2.trans h1
    have hz_rho : (c₀ / (p : ℝ)) * ((H : ℝ) / Real.log (Real.log (H : ℝ))) ≤ z * rho D := by
      rw [show (c₀ / (p : ℝ)) * ((H : ℝ) / Real.log (Real.log (H : ℝ))) =
        z * (c₀ / Real.log (Real.log (H : ℝ))) by dsimp only [z]; ring]
      exact mul_le_mul_of_nonneg_left hrho_D hz_pos.le
    calc (c₀ / (2 * (p : ℝ))) * ((H : ℝ) / Real.log (Real.log (H : ℝ)))
        = (c₀ / (p : ℝ)) * ((H : ℝ) / Real.log (Real.log (H : ℝ))) -
            (c₀ / (2 * (p : ℝ))) * ((H : ℝ) / Real.log (Real.log (H : ℝ))) := by ring
      _ ≤ z * rho D - (2 * (H : ℝ) ^ (1 / 2 : ℝ) + 1) := by linarith
      _ ≤ z * rho D - 2 * (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors D - 1 := by linarith
      _ ≤ (coprimeCount z D : ℝ) - 1 := by linarith
      _ ≤ (properCount T N : ℝ) := hcop_sub_R
  have hPm_le : (properCount T m : ℝ) ≤
      (c₀ / (4 * (p : ℝ))) * ((H : ℝ) / Real.log (Real.log (H : ℝ))) := by
    have hsqrt_ge : 8 * (p : ℝ) * (properCount T m : ℝ) / c₀ ≤ Real.sqrt (H : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hH_ge_Pm
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hdiv_ge : Real.sqrt (H : ℝ) / 2 ≤ (H : ℝ) / Real.log (Real.log (H : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) hloglogH_pos]
      calc Real.sqrt (H : ℝ) * Real.log (Real.log (H : ℝ))
          ≤ Real.sqrt (H : ℝ) * (2 * Real.sqrt (H : ℝ)) := by gcongr
        _ = 2 * (Real.sqrt (H : ℝ)) ^ 2 := by ring
        _ = (H : ℝ) * 2 := by rw [Real.sq_sqrt hH_pos.le]; ring
    calc (properCount T m : ℝ)
        = (c₀ / (4 * (p : ℝ))) * ((8 * (p : ℝ) * (properCount T m : ℝ) / c₀) / 2) := by
          field_simp [hc₀_pos.ne', hp_pos_R.ne']; ring
      _ ≤ (c₀ / (4 * (p : ℝ))) * (Real.sqrt (H : ℝ) / 2) := by gcongr
      _ ≤ (c₀ / (4 * (p : ℝ))) * ((H : ℝ) / Real.log (Real.log (H : ℝ))) := by gcongr
  have hP_le_F : (properCount T N : ℝ) ≤ (fullCount T N : ℝ) + (properCount T m : ℝ) := by
    exact_mod_cast properCount_le_fullCount_add hcut hm hstart
  have h2x : (c₀ / (2 * (p : ℝ))) * ((H : ℝ) / Real.log (Real.log (H : ℝ))) =
      2 * ((c₀ / (4 * (p : ℝ))) * ((H : ℝ) / Real.log (Real.log (H : ℝ)))) := by ring
  dsimp only [H] at hP_lb hPm_le h2x
  linarith

end FullEntryAndRecords

end Papers.arxiv_2609_18054
