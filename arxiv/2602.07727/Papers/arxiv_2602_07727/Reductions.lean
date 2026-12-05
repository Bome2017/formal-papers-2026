module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Bachman, "On Heights and Diameters
   of Ternary Cyclotomic and Inclusion-Exclusion Polynomials", arXiv:2602.07727,
   https://arxiv.org/abs/2602.07727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07727.CoordinateEvaluations
public import Mathlib.Order.Bounds.Basic

import Mathlib.Tactic.Zify

/-!
# Reductions for Theorem 3 (Section 5.1, Lemmas 7–8)

This module formalizes the extremal reductions and **Lemmas 7–8** from Section 5.1
(*Preparation and Reductions*) of Gennady Bachman's *On Heights and Diameters of Ternary
Cyclotomic and Inclusion-Exclusion Polynomials* (`arXiv:2602.07727`, `main.tex:459-526`), reducing
the evaluation of extremal coefficients $A^\pm(T)$ under condition `(6)` with $t \ge 2$ and
$r > pq$ to maximizing the shifted sums $S(Q, R; M)$ over the admissible family $\mathcal{M}$.

## Main declarations

- `card_dvd_r_eq_two_of_exists`, `card_dvd_q_eq_two_of_exists`,
  `filter_dvd_q_eq_of_mem_subRange`, `filter_dvd_q_eq_of_mem_subRange_add`: any range
  $\mathcal{N}_M$ containing a multiple of $r$ (resp. $q$) contains exactly two of them
  (`main.tex:459-462`).
- `lemma7_coeffMax`, `lemma7_coeffMin`: **Lemma 7** (`main.tex:463-488`, equations `(6.1)-(6.4)`).
- `ieCoeff_eq_shiftSum_neg_neg`, `ieCoeff_eq_shiftSum_pos_pos`,
  `neg_ieCoeff_eq_shiftSum_neg_pos`, `neg_ieCoeff_eq_shiftSum_pos_neg`, `nonneg_of_memM`,
  `shiftSum_le_coeffMax_of_memM_same_sign`, `exists_memM_same_sign_eq_coeffMax`,
  `isGreatest_coeffMax_shiftSum`, `shiftSum_le_neg_coeffMin_of_memM_opp_sign`,
  `exists_memM_opp_sign_eq_neg_coeffMin`, `isGreatest_neg_coeffMin_shiftSum`:
  **Lemma 8** (`main.tex:490-526`, equations `(6.5)-(6.12)`).

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 5.1 (`main.tex:459-526`): Lemmas 7 and 8, equations `(6.1)-(6.12)`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement discrepancies.
-/

public section

namespace Papers.arxiv_2602_07727

open Polynomial

section MultiplesInArgRange

private theorem card_filter_pair_dvd_r_le_one {p q r : ℕ} (hp : 3 ≤ p) (hpq_lt : p < q)
    (hpqr : p * q < r) {Q : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (X : ℤ) :
    (((subRange p X ∪ subRange p (X + Q)).filter (fun u ↦ (r : ℤ) ∣ u)).card) ≤ 1 := by
  have hpq_sum_lt : (p : ℤ) + q < r := by
    have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp
    have hqz : (p : ℤ) < q := Int.ofNat_lt.2 hpq_lt
    have hrz : (p : ℤ) * q < r := by exact_mod_cast hpqr
    nlinarith only [hpz, hqz, hrz]
  refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_union, mem_subRange] at ha hb
  obtain ⟨k, hk⟩ := dvd_sub ha.2 hb.2
  have hdiff : -(r : ℤ) < a - b ∧ a - b < r := by
    rcases hQ with rfl | rfl
    · constructor <;>
        rcases ha.1 with ha' | ha' <;> rcases hb.1 with hb' | hb' <;> omega
    · constructor <;>
        rcases ha.1 with ha' | ha' <;> rcases hb.1 with hb' | hb' <;> omega
  have hk0 : k = 0 := by nlinarith only [hdiff.1, hdiff.2, hk]
  rw [hk0, mul_zero] at hk
  omega

/-- Any range $\mathcal{N}_M$ with $r > pq$, $q > p \ge 3$ containing a multiple of $r$ contains
exactly two multiples of $r$ (`main.tex:459-460`). -/
theorem card_dvd_r_eq_two_of_exists {p q r : ℕ} (hp : 3 ≤ p) (hpq_lt : p < q) (hpqr : p * q < r)
    {Q R M : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hex : ∃ u ∈ argRange p Q R M, (r : ℤ) ∣ u) :
    ((argRange p Q R M).filter (fun u ↦ (r : ℤ) ∣ u)).card = 2 := by
  let FA := (subRange p M ∪ subRange p (M + Q)).filter (fun u ↦ (r : ℤ) ∣ u)
  let FB := (subRange p (M + R) ∪ subRange p (M + Q + R)).filter (fun u ↦ (r : ℤ) ∣ u)
  have hFA_le : FA.card ≤ 1 := card_filter_pair_dvd_r_le_one hp hpq_lt hpqr hQ M
  have hFB_le : FB.card ≤ 1 := by
    have hEq : M + Q + R = (M + R) + Q := by ring
    dsimp only [FB]
    rw [hEq]
    exact card_filter_pair_dvd_r_le_one hp hpq_lt hpqr hQ (M + R)
  have hr_dvd_R : (r : ℤ) ∣ R := by
    rcases hR with rfl | rfl
    · exact dvd_rfl
    · exact dvd_neg.2 dvd_rfl
  have hR_ne : R ≠ 0 := by
    have hr_pos : 0 < r := by nlinarith
    rcases hR with rfl | rfl <;> omega
  have hsplit : (argRange p Q R M).filter (fun u ↦ (r : ℤ) ∣ u) = FA ∪ FB := by
    ext u
    simp only [FA, FB, Finset.mem_union, Finset.mem_filter, mem_argRange]
    tauto
  have htoB : ∀ u ∈ FA, u + R ∈ FB := by
    intro u hu
    simp only [FA, FB, Finset.mem_filter, Finset.mem_union, mem_subRange] at hu ⊢
    refine ⟨?_, dvd_add hu.2 hr_dvd_R⟩
    rcases hu.1 with h | h
    · left; omega
    · right; omega
  have htoA : ∀ v ∈ FB, v - R ∈ FA := by
    intro v hv
    simp only [FA, FB, Finset.mem_filter, Finset.mem_union, mem_subRange] at hv ⊢
    refine ⟨?_, dvd_sub hv.2 hr_dvd_R⟩
    rcases hv.1 with h | h
    · left; omega
    · right; omega
  obtain ⟨u, hu_mem, hu_dvd⟩ := hex
  have hu_union : u ∈ FA ∪ FB := by
    rw [← hsplit]
    exact Finset.mem_filter.2 ⟨hu_mem, hu_dvd⟩
  have hexA : ∃ u₀, u₀ ∈ FA := by
    rcases Finset.mem_union.1 hu_union with huA | huB
    · exact ⟨u, huA⟩
    · exact ⟨u - R, htoA u huB⟩
  obtain ⟨u₀, hu₀A⟩ := hexA
  have hu₀B : u₀ + R ∈ FB := htoB u₀ hu₀A
  have hFA_eq : FA = {u₀} := by
    ext x
    simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ Finset.card_le_one.1 hFA_le x hx u₀ hu₀A, fun h ↦ h ▸ hu₀A⟩
  have hFB_eq : FB = {u₀ + R} := by
    ext x
    simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ Finset.card_le_one.1 hFB_le x hx (u₀ + R) hu₀B, fun h ↦ h ▸ hu₀B⟩
  rw [hsplit, hFA_eq, hFB_eq]
  have hpair : ({u₀} ∪ {u₀ + R} : Finset ℤ) = {u₀, u₀ + R} := by ext x; simp
  rw [hpair, Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]

private theorem card_filter_subRange_dvd_q_le_one {p q : ℕ} (hpq_lt : p < q) (X : ℤ) :
    ((subRange p X).filter (fun u ↦ (q : ℤ) ∣ u)).card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
  rw [Finset.mem_filter, mem_subRange] at ha hb
  obtain ⟨k, hk⟩ := dvd_sub ha.2 hb.2
  have hk0 : k = 0 := by nlinarith only [ha.1.1, ha.1.2, hb.1.1, hb.1.2, hk, hpq_lt]
  rw [hk0, mul_zero] at hk
  omega

private theorem not_both_subRange_dvd_q {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R M l₁ l₂ : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hl₁ : l₁ ∈ subRange p M) (hdl₁ : (q : ℤ) ∣ l₁)
    (hl₂ : l₂ ∈ subRange p (M + R)) (hdl₂ : (q : ℤ) ∣ l₂) :
    False := by
  rw [mem_subRange] at hl₁ hl₂
  have hrt_q : (r : ℤ) * t ≡ 1 [ZMOD q] := by
    have hrt_pq : (r : ℤ) * t ≡ 1 [ZMOD (p * q : ℕ)] := by exact_mod_cast hrt_mod
    exact hrt_pq.of_dvd (by exact_mod_cast dvd_mul_left q p)
  have hmain : ∀ j : ℤ, -(p : ℤ) < j → j < p → ¬ (q : ℤ) ∣ ((r : ℤ) - j) := by
    intro j hj_lo hj_hi hdvd
    have hdvd_t : (q : ℤ) ∣ ((r : ℤ) - j) * t := dvd_mul_of_dvd_left hdvd t
    have hmod_sub : ((r : ℤ) - j) * t ≡ 1 - (t : ℤ) * j [ZMOD q] := by
      have hEq : ((r : ℤ) - j) * t = (r : ℤ) * t - (t : ℤ) * j := by ring
      rw [hEq]
      exact hrt_q.sub_right _
    have hq_dvd_diff : (q : ℤ) ∣ 1 - (t : ℤ) * j :=
      (Int.ModEq.dvd_iff hmod_sub).1 hdvd_t
    have hne0 : 1 - (t : ℤ) * j ≠ 0 := by
      by_cases hj0 : j ≤ 0
      · have hnonpos : (t : ℤ) * j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hj0
        omega
      · have hj1 : 1 ≤ j := by omega
        have hge2 : (2 : ℤ) ≤ (t : ℤ) * j := by
          have htz : (2 : ℤ) ≤ t := Int.ofNat_le.2 ht2
          nlinarith only [htz, hj1]
        omega
    have hbound : -(q : ℤ) < 1 - (t : ℤ) * j ∧ 1 - (t : ℤ) * j < q := by
      have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp
      have htz : (2 : ℤ) ≤ t := Int.ofNat_le.2 ht2
      have htpz : (t : ℤ) ≤ (p : ℤ) - 1 := by omega
      have hp2qz : (p : ℤ) ^ 2 < q := by exact_mod_cast hp2q
      have hj_le : j ≤ (p : ℤ) - 1 := by omega
      have hj_ge : -((p : ℤ) - 1) ≤ j := by omega
      have hprod_hi : (t : ℤ) * j ≤ ((p : ℤ) - 1) ^ 2 := by nlinarith
      have hprod_lo : -(((p : ℤ) - 1) ^ 2) ≤ (t : ℤ) * j := by nlinarith
      constructor <;> nlinarith
    obtain ⟨k, hk⟩ := hq_dvd_diff
    have hk0 : k = 0 := by nlinarith only [hbound.1, hbound.2, hk]
    rw [hk0, mul_zero] at hk
    exact hne0 hk
  rcases hR with rfl | rfl
  · have hdvd : (q : ℤ) ∣ (r : ℤ) - (l₁ - l₂ + r) := by
      rw [show (r : ℤ) - (l₁ - l₂ + r) = l₂ - l₁ by ring]
      exact dvd_sub hdl₂ hdl₁
    exact hmain (l₁ - l₂ + r) (by omega) (by omega) hdvd
  · have hdvd : (q : ℤ) ∣ (r : ℤ) - (l₂ - l₁ + r) := by
      rw [show (r : ℤ) - (l₂ - l₁ + r) = l₁ - l₂ by ring]
      exact dvd_sub hdl₁ hdl₂
    exact hmain (l₂ - l₁ + r) (by omega) (by omega) hdvd

/-- Under condition `(6)` with $t \ge 2$, any range $\mathcal{N}_M$ containing a multiple of $q$
contains exactly two multiples of $q$ (`main.tex:460-462`). -/
theorem card_dvd_q_eq_two_of_exists {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R M : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hex : ∃ u ∈ argRange p Q R M, (q : ℤ) ∣ u) :
    ((argRange p Q R M).filter (fun u ↦ (q : ℤ) ∣ u)).card = 2 := by
  have hpq_lt : p < q := by nlinarith
  have hq_dvd_Q : (q : ℤ) ∣ Q := by
    rcases hQ with rfl | rfl
    · exact dvd_rfl
    · exact dvd_neg.2 dvd_rfl
  have hQ_ne : Q ≠ 0 := by
    rcases hQ with rfl | rfl <;> omega
  have hpair_card : ∀ X : ℤ,
      (∃ u ∈ subRange p X ∪ subRange p (X + Q), (q : ℤ) ∣ u) →
        (((subRange p X ∪ subRange p (X + Q)).filter (fun u ↦ (q : ℤ) ∣ u)).card = 2 ∧
          ∃ l ∈ subRange p X, (q : ℤ) ∣ l) := by
    intro X ⟨u, hu_mem, hu_dvd⟩
    let A := (subRange p X).filter (fun v ↦ (q : ℤ) ∣ v)
    let B := (subRange p (X + Q)).filter (fun v ↦ (q : ℤ) ∣ v)
    have hA_le : A.card ≤ 1 := card_filter_subRange_dvd_q_le_one hpq_lt X
    have hB_le : B.card ≤ 1 := card_filter_subRange_dvd_q_le_one hpq_lt (X + Q)
    have hexA : ∃ l, l ∈ A := by
      rcases Finset.mem_union.1 hu_mem with hu0 | hu1
      · exact ⟨u, Finset.mem_filter.2 ⟨hu0, hu_dvd⟩⟩
      · refine ⟨u - Q, Finset.mem_filter.2 ⟨?_, dvd_sub hu_dvd hq_dvd_Q⟩⟩
        rw [mem_subRange] at hu1 ⊢
        omega
    obtain ⟨l, hlA⟩ := hexA
    have hlB : l + Q ∈ B := by
      simp only [A, B, Finset.mem_filter, mem_subRange] at hlA ⊢
      exact ⟨⟨by omega, by omega⟩, dvd_add hlA.2 hq_dvd_Q⟩
    have hA_eq : A = {l} := by
      ext v
      simp only [Finset.mem_singleton]
      exact ⟨fun hv ↦ Finset.card_le_one.1 hA_le v hv l hlA, fun h ↦ h ▸ hlA⟩
    have hB_eq : B = {l + Q} := by
      ext v
      simp only [Finset.mem_singleton]
      exact ⟨fun hv ↦ Finset.card_le_one.1 hB_le v hv (l + Q) hlB, fun h ↦ h ▸ hlB⟩
    have hunion : (subRange p X ∪ subRange p (X + Q)).filter (fun v ↦ (q : ℤ) ∣ v) = A ∪ B := by
      ext v
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hunion, hA_eq, hB_eq]
    have hp_ins : ({l} ∪ {l + Q} : Finset ℤ) = {l, l + Q} := by ext v; simp
    rw [hp_ins, Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    exact ⟨rfl, l, (Finset.mem_filter.1 hlA).1, (Finset.mem_filter.1 hlA).2⟩
  have hsplit : (argRange p Q R M).filter (fun u ↦ (q : ℤ) ∣ u) =
      ((subRange p M ∪ subRange p (M + Q)).filter (fun u ↦ (q : ℤ) ∣ u)) ∪
        ((subRange p (M + R) ∪ subRange p ((M + R) + Q)).filter (fun u ↦ (q : ℤ) ∣ u)) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, mem_argRange]
    rw [show M + Q + R = (M + R) + Q by ring]
    tauto
  obtain ⟨u, hu_mem, hu_dvd⟩ := hex
  have hu_split : u ∈ ((subRange p M ∪ subRange p (M + Q)).filter (fun v ↦ (q : ℤ) ∣ v)) ∪
      ((subRange p (M + R) ∪ subRange p ((M + R) + Q)).filter (fun v ↦ (q : ℤ) ∣ v)) := by
    rw [← hsplit]
    exact Finset.mem_filter.2 ⟨hu_mem, hu_dvd⟩
  rcases Finset.mem_union.1 hu_split with hu_left | hu_right
  · obtain ⟨hcard1, l₁, hl₁, hdl₁⟩ := hpair_card M
      ⟨u, (Finset.mem_filter.1 hu_left).1, (Finset.mem_filter.1 hu_left).2⟩
    have hright_empty :
        (subRange p (M + R) ∪ subRange p ((M + R) + Q)).filter (fun v ↦ (q : ℤ) ∣ v) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun v hv hdv ↦ ?_
      obtain ⟨_, l₂, hl₂, hdl₂⟩ := hpair_card (M + R) ⟨v, hv, hdv⟩
      exact not_both_subRange_dvd_q hp ht2 htp hp2q hrt_mod hR hl₁ hdl₁ hl₂ hdl₂
    rw [hsplit, hright_empty, Finset.union_empty]
    exact hcard1
  · obtain ⟨hcard2, l₂, hl₂, hdl₂⟩ := hpair_card (M + R)
      ⟨u, (Finset.mem_filter.1 hu_right).1, (Finset.mem_filter.1 hu_right).2⟩
    have hleft_empty :
        (subRange p M ∪ subRange p (M + Q)).filter (fun v ↦ (q : ℤ) ∣ v) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun v hv hdv ↦ ?_
      obtain ⟨_, l₁, hl₁, hdl₁⟩ := hpair_card M ⟨v, hv, hdv⟩
      exact not_both_subRange_dvd_q hp ht2 htp hp2q hrt_mod hR hl₁ hdl₁ hl₂ hdl₂
    rw [hsplit, hleft_empty, Finset.empty_union]
    exact hcard2

private theorem finset_eq_pair_of_card_eq_two {s : Finset ℤ} {a b : ℤ}
    (hc : s.card = 2) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    s = {a, b} := by
  have hsub : ({a, b} : Finset ℤ) ⊆ s := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu'
    · exact ha
    · exact Finset.mem_singleton.1 hu' ▸ hb
  have hp_card : ({a, b} : Finset ℤ).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- When $q \mid l' \in I_M$ under `(6)` ($t \ge 2$), the multiples of $q$ in $\mathcal{N}_M$
are `{l', l' + Q}`. -/
theorem filter_dvd_q_eq_of_mem_subRange {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R M l' : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hl' : l' ∈ subRange p M) (hdl' : (q : ℤ) ∣ l') :
    (argRange p Q R M).filter (fun u ↦ (q : ℤ) ∣ u) = {l', l' + Q} := by
  have hq_dvd_Q : (q : ℤ) ∣ Q := by
    rcases hQ with rfl | rfl <;> [exact dvd_rfl; exact dvd_neg.2 dvd_rfl]
  have hl'_arg : l' ∈ argRange p Q R M := mem_argRange.2 (Or.inl hl')
  have hl'Q_arg : l' + Q ∈ argRange p Q R M :=
    mem_argRange.2 (Or.inr (Or.inl (mem_subRange.2 (by rw [mem_subRange] at hl'; omega))))
  have hcard := card_dvd_q_eq_two_of_exists hp ht2 htp hp2q hrt_mod hQ hR ⟨l', hl'_arg, hdl'⟩
  have hQ_ne : Q ≠ 0 := by rcases hQ with rfl | rfl <;> omega
  exact finset_eq_pair_of_card_eq_two hcard (Finset.mem_filter.2 ⟨hl'_arg, hdl'⟩)
    (Finset.mem_filter.2 ⟨hl'Q_arg, dvd_add hdl' hq_dvd_Q⟩) (by omega)

/-- When $q \mid l' \in I_{M+Q+R}$ under `(6)` ($t \ge 2$), the multiples of $q$ in
$\mathcal{N}_M$ are `{l', l' - Q}`. -/
theorem filter_dvd_q_eq_of_mem_subRange_add {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R M l' : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hl' : l' ∈ subRange p (M + Q + R)) (hdl' : (q : ℤ) ∣ l') :
    (argRange p Q R M).filter (fun u ↦ (q : ℤ) ∣ u) = {l', l' - Q} := by
  have hq_dvd_Q : (q : ℤ) ∣ Q := by
    rcases hQ with rfl | rfl <;> [exact dvd_rfl; exact dvd_neg.2 dvd_rfl]
  have hl'_arg : l' ∈ argRange p Q R M := mem_argRange.2 (Or.inr (Or.inr (Or.inr hl')))
  have hl'Q_arg : l' - Q ∈ argRange p Q R M :=
    mem_argRange.2 (Or.inr (Or.inr (Or.inl (mem_subRange.2 (by rw [mem_subRange] at hl'; omega)))))
  have hcard := card_dvd_q_eq_two_of_exists hp ht2 htp hp2q hrt_mod hQ hR ⟨l', hl'_arg, hdl'⟩
  have hQ_ne : Q ≠ 0 := by rcases hQ with rfl | rfl <;> omega
  exact finset_eq_pair_of_card_eq_two hcard (Finset.mem_filter.2 ⟨hl'_arg, hdl'⟩)
    (Finset.mem_filter.2 ⟨hl'Q_arg, dvd_sub hdl' hq_dvd_Q⟩) (by omega)

end MultiplesInArgRange

section Lemma7

private theorem mem_argRange_of_diag {p q r : ℕ} {m u : ℤ}
    (hu : u ∈ subRange p m ∪ subRange p (m - q - r)) :
    u ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) m := by
  rcases Finset.mem_union.1 hu with h | h
  · exact mem_argRange.2 (Or.inl h)
  · refine mem_argRange.2 (Or.inr (Or.inr (Or.inr ?_)))
    simpa [sub_eq_add_neg, add_assoc] using h

private theorem mem_argRange_of_offdiag {p q r : ℕ} {m u : ℤ}
    (hu : u ∈ subRange p (m - r) ∪ subRange p (m - q)) :
    u ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) m := by
  rcases Finset.mem_union.1 hu with h | h
  · refine mem_argRange.2 (Or.inr (Or.inr (Or.inl ?_)))
    simpa [sub_eq_add_neg] using h
  · refine mem_argRange.2 (Or.inr (Or.inl ?_))
    simpa [sub_eq_add_neg] using h

private theorem pair_vanish_of_card_two {p q r d : ℕ} (hd0 : 0 < d) {s : Finset ℤ} {a b : ℤ}
    (hcard : (s.filter (fun u ↦ (d : ℤ) ∣ u)).card = 2)
    (ha_s : a ∈ s) (hb_s : b ∈ s) (hda : (d : ℤ) ∣ a) (hdb : (d : ℤ) ∣ b) (hab : a ≠ b)
    (hchi_b : chi p q r b = 0) :
    (a + d ∈ s → chi p q r (a + d) = 0) ∧ (a - d ∈ s → chi p q r (a - d) = 0) := by
  have hfeq := finset_eq_pair_of_card_eq_two hcard
    (Finset.mem_filter.2 ⟨ha_s, hda⟩) (Finset.mem_filter.2 ⟨hb_s, hdb⟩) hab
  constructor
  · intro hmem
    have hin : a + d ∈ ({a, b} : Finset ℤ) :=
      hfeq ▸ Finset.mem_filter.2 ⟨hmem, dvd_add hda dvd_rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hin
    rw [hin.resolve_left (by omega), hchi_b]
  · intro hmem
    have hin : a - d ∈ ({a, b} : Finset ℤ) :=
      hfeq ▸ Finset.mem_filter.2 ⟨hmem, dvd_sub hda dvd_rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hin
    rw [hin.resolve_left (by omega), hchi_b]

private theorem pos_and_coprime_of_hyp {p t q r : ℕ} (hp : 3 ≤ p) (hp2q : p ^ 2 < q)
    (hpqr : p * q < r) (ht_cop : t.Coprime p) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    0 < p ∧ 0 < q ∧ 0 < r ∧ p.Coprime q ∧ q.Coprime r ∧ r.Coprime p :=
  ⟨by omega, by nlinarith, by nlinarith, coprime_pq_of_hyp ht_cop hq_mod,
    coprime_qr_of_hyp hrt_mod, coprime_rp_of_hyp hrt_mod⟩

/-- **Lemma 7** (`main.tex:463-488`, equations `(6.1)`, `(6.3)`, `(6.4)` for $A^+(T)$): if $m$ is
the smallest natural index with $a_m = A^+(T)$, then $\mathcal{N}_m$ contains exactly two multiples
of $r$ and two multiples of $q$, with $l, l' \in I_m \cup I_{m-q-r}$ satisfying `(6.3)` and
`(6.4)`. -/
theorem lemma7_coeffMax {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {m : ℕ} (hm_le : m ≤ phiTriple p q r)
    (hm_eq : ieCoeff p q r (m : ℤ) = (inclusionExclusionTernary p q r ℤ).coeffMax)
    (hm_min : ∀ k < m, ieCoeff p q r (k : ℤ) ≠ (inclusionExclusionTernary p q r ℤ).coeffMax) :
    ((argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ)).filter (fun u ↦ (r : ℤ) ∣ u)).card = 2 ∧
      ((argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ)).filter (fun u ↦ (q : ℤ) ∣ u)).card = 2 ∧
      (∃ l ∈ subRange p (m : ℤ) ∪ subRange p ((m : ℤ) - q - r),
        (r : ℤ) ∣ l ∧ chi p q r l = 1 ∧
          (l + r ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ) → chi p q r (l + r) = 0) ∧
          (l - r ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ) → chi p q r (l - r) = 0)) ∧
      (∃ l' ∈ subRange p (m : ℤ) ∪ subRange p ((m : ℤ) - q - r),
        (q : ℤ) ∣ l' ∧ chi p q r l' = 1 ∧
          (l' + q ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ) → chi p q r (l' + q) = 0) ∧
          (l' - q ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ) → chi p q r (l' - q) = 0)) := by
  have hpq_lt : p < q := by nlinarith
  have hpr_lt : p < r := lt_trans hpq_lt (q_lt_of_mul_modEq_one hp ht2 htp hp2q hrt_mod)
  obtain ⟨hp0, hq0, hr0, hpq, hqr, hrp⟩ :=
    pos_and_coprime_of_hyp hp hp2q hpqr ht_cop hq_mod hrt_mod
  have hmax_ge1 : 1 ≤ (inclusionExclusionTernary p q r ℤ).coeffMax :=
    le_coeffMax_of_mem ((ieCoeff_mem_coeffSet_iff (by omega) (by omega) (by omega) hpq hqr hrp).2
      ⟨0, le_rfl, Int.natCast_nonneg _, ieCoeff_zero p q r⟩)
  have hdiff_pos : ∀ step : ℕ, 0 < step →
      1 ≤ ieCoeff p q r (m : ℤ) - ieCoeff p q r ((m : ℤ) - step) := by
    intro step hstep
    by_cases hneg : (m : ℤ) - step < 0
    · rw [ieCoeff_of_neg hneg, hm_eq]; omega
    · have hle_m : step ≤ m := by omega
      have hne := hm_min (m - step) (Nat.sub_lt (by omega) hstep)
      have hle_max := ieCoeff_le_coeffMax (by omega) (by omega) (by omega) hpq hqr hrp
        ((m - step : ℕ) : ℤ)
      rw [Nat.cast_sub hle_m] at hne hle_max; rw [hm_eq]; omega
  have hdiff_pq : 1 ≤ ieCoeff p q r (m : ℤ) - ieCoeff p q r ((m : ℤ) - p * q) := by
    simpa [Nat.cast_mul] using hdiff_pos (p * q) (Nat.mul_pos hp0 hq0)
  have hdiff_pr : 1 ≤ ieCoeff p q r (m : ℤ) - ieCoeff p q r ((m : ℤ) - p * r) := by
    simpa [Nat.cast_mul] using hdiff_pos (p * r) (Nat.mul_pos hp0 hr0)
  have hex_r : ∃ u ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ), (r : ℤ) ∣ u := by
    by_contra hno; push Not at hno
    have := ieCoeff_eq_sub_pq (by omega) (by omega) (by omega) hpq hqr hrp hno; omega
  have hex_q : ∃ u ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ), (q : ℤ) ∣ u := by
    by_contra hno; push Not at hno
    have := ieCoeff_eq_sub_pr (by omega) (by omega) (by omega) hpq hqr hrp hno; omega
  have hcard_r := card_dvd_r_eq_two_of_exists hp hpq_lt hpqr (Or.inr rfl) (Or.inr rfl) hex_r
  have hcard_q := card_dvd_q_eq_two_of_exists hp ht2 htp hp2q hrt_mod (Or.inr rfl) (Or.inr rfl)
    hex_q
  have hm_lt : (m : ℤ) < (p : ℤ) * q * r := by
    exact_mod_cast lt_of_le_of_lt hm_le (phiTriple_lt_mul hp0 hq0 hr0)
  obtain ⟨⟨l, l₂⟩, ⟨hdl, hl_mem, hl₂_mem, hl₂_eq⟩, _⟩ :=
    existsUnique_pair_dvd_r_of_card_eq_two hpq_lt hpr_lt (m : ℤ) hcard_r
  dsimp only at hdl hl_mem hl₂_mem hl₂_eq
  have hL6_r := ieCoeff_sub_pq_of_two_dvd hp0 hpq_lt hpr_lt hpq hqr hrp hm_lt hcard_r hdl hl_mem
    hl₂_mem hl₂_eq
  have hchi_r : chi p q r l = 1 ∧ chi p q r l₂ = 0 := by
    rcases chi_zero_or_one p q r l with h0 | h1 <;>
      rcases chi_zero_or_one p q r l₂ with h0' | h1' <;> omega
  have hdl₂ : (r : ℤ) ∣ l₂ := by
    rcases hl₂_eq with rfl | rfl <;> [exact dvd_sub hdl dvd_rfl; exact dvd_add hdl dvd_rfl]
  have hvan_r := pair_vanish_of_card_two hr0 hcard_r (mem_argRange_of_diag hl_mem)
    (mem_argRange_of_offdiag hl₂_mem) hdl hdl₂ (by rcases hl₂_eq with rfl | rfl <;> omega) hchi_r.2
  obtain ⟨⟨l', l₂'⟩, ⟨hdl', hl'_mem, hl₂'_mem, hl₂'_eq⟩, _⟩ :=
    existsUnique_pair_dvd_q_of_card_eq_two hpq_lt hpr_lt (m : ℤ) hcard_q
  dsimp only at hdl' hl'_mem hl₂'_mem hl₂'_eq
  have hL6_q := ieCoeff_sub_pr_of_two_dvd hp0 hpq_lt hpr_lt hpq hqr hrp hm_lt hcard_q hdl'
    hl'_mem hl₂'_mem hl₂'_eq
  have hchi_q : chi p q r l' = 1 ∧ chi p q r l₂' = 0 := by
    rcases chi_zero_or_one p q r l' with h0 | h1 <;>
      rcases chi_zero_or_one p q r l₂' with h0' | h1' <;> omega
  have hdl₂' : (q : ℤ) ∣ l₂' := by
    rcases hl₂'_eq with rfl | rfl <;> [exact dvd_sub hdl' dvd_rfl; exact dvd_add hdl' dvd_rfl]
  have hl₂'_swap : l₂' ∈ subRange p ((m : ℤ) - r) ∪ subRange p ((m : ℤ) - q) := by
    rwa [Finset.union_comm]
  have hvan_q := pair_vanish_of_card_two hq0 hcard_q (mem_argRange_of_diag hl'_mem)
    (mem_argRange_of_offdiag hl₂'_swap) hdl' hdl₂'
    (by rcases hl₂'_eq with rfl | rfl <;> omega) hchi_q.2
  exact ⟨hcard_r, hcard_q, ⟨l, hl_mem, hdl, hchi_r.1, hvan_r.1, hvan_r.2⟩,
    ⟨l', hl'_mem, hdl', hchi_q.1, hvan_q.1, hvan_q.2⟩⟩

/-- **Lemma 7** (`main.tex:463-488`, equations `(6.2)`, `(6.3)`, `(6.4)` for $A^-(T)$): if $m$ is
the smallest natural index with $a_m = A^-(T)$, then $\mathcal{N}_m$ contains exactly two multiples
of $r$ and two multiples of $q$, with $l, l' \in I_{m-r} \cup I_{m-q}$ satisfying `(6.3)` and
`(6.4)`. -/
theorem lemma7_coeffMin {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {m : ℕ} (hm_le : m ≤ phiTriple p q r)
    (hm_eq : ieCoeff p q r (m : ℤ) = (inclusionExclusionTernary p q r ℤ).coeffMin)
    (hm_min : ∀ k < m, ieCoeff p q r (k : ℤ) ≠ (inclusionExclusionTernary p q r ℤ).coeffMin) :
    ((argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ)).filter (fun u ↦ (r : ℤ) ∣ u)).card = 2 ∧
      ((argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ)).filter (fun u ↦ (q : ℤ) ∣ u)).card = 2 ∧
      (∃ l ∈ subRange p ((m : ℤ) - r) ∪ subRange p ((m : ℤ) - q),
        (r : ℤ) ∣ l ∧ chi p q r l = 1 ∧
          (l + r ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ) → chi p q r (l + r) = 0) ∧
          (l - r ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ) → chi p q r (l - r) = 0)) ∧
      (∃ l' ∈ subRange p ((m : ℤ) - r) ∪ subRange p ((m : ℤ) - q),
        (q : ℤ) ∣ l' ∧ chi p q r l' = 1 ∧
          (l' + q ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ) → chi p q r (l' + q) = 0) ∧
          (l' - q ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ) → chi p q r (l' - q) = 0)) := by
  have hpq_lt : p < q := by nlinarith
  have hpr_lt : p < r := lt_trans hpq_lt (q_lt_of_mul_modEq_one hp ht2 htp hp2q hrt_mod)
  obtain ⟨hp0, hq0, hr0, hpq, hqr, hrp⟩ :=
    pos_and_coprime_of_hyp hp hp2q hpqr ht_cop hq_mod hrt_mod
  have hmin_le := coeffMin_inclusionExclusionTernary_le_neg_one
    (p := p) (by omega) (by omega) (by omega) hpq hqr hrp
  have hdiff_neg : ∀ step : ℕ, 0 < step →
      ieCoeff p q r (m : ℤ) - ieCoeff p q r ((m : ℤ) - step) ≤ -1 := by
    intro step hstep
    by_cases hneg : (m : ℤ) - step < 0
    · rw [ieCoeff_of_neg hneg, hm_eq]; omega
    · have hle_m : step ≤ m := by omega
      have hne := hm_min (m - step) (Nat.sub_lt (by omega) hstep)
      have hge_min := coeffMin_le_ieCoeff (p := p) (by omega) (by omega) (by omega) hpq hqr hrp
        ((m - step : ℕ) : ℤ)
      rw [Nat.cast_sub hle_m] at hne hge_min; rw [hm_eq]; omega
  have hdiff_pq : ieCoeff p q r (m : ℤ) - ieCoeff p q r ((m : ℤ) - p * q) ≤ -1 := by
    simpa [Nat.cast_mul] using hdiff_neg (p * q) (Nat.mul_pos hp0 hq0)
  have hdiff_pr : ieCoeff p q r (m : ℤ) - ieCoeff p q r ((m : ℤ) - p * r) ≤ -1 := by
    simpa [Nat.cast_mul] using hdiff_neg (p * r) (Nat.mul_pos hp0 hr0)
  have hex_r : ∃ u ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ), (r : ℤ) ∣ u := by
    by_contra hno; push Not at hno
    have := ieCoeff_eq_sub_pq (p := p) (by omega) (by omega) (by omega) hpq hqr hrp hno; omega
  have hex_q : ∃ u ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) (m : ℤ), (q : ℤ) ∣ u := by
    by_contra hno; push Not at hno
    have := ieCoeff_eq_sub_pr (p := p) (by omega) (by omega) (by omega) hpq hqr hrp hno; omega
  have hcard_r := card_dvd_r_eq_two_of_exists hp hpq_lt hpqr (Or.inr rfl) (Or.inr rfl) hex_r
  have hcard_q := card_dvd_q_eq_two_of_exists hp ht2 htp hp2q hrt_mod (Or.inr rfl) (Or.inr rfl)
    hex_q
  have hm_lt : (m : ℤ) < (p : ℤ) * q * r := by
    exact_mod_cast lt_of_le_of_lt hm_le (phiTriple_lt_mul hp0 hq0 hr0)
  obtain ⟨⟨l₁, l⟩, ⟨hdl₁, hl₁_mem, hl_mem, hl_eq⟩, _⟩ :=
    existsUnique_pair_dvd_r_of_card_eq_two hpq_lt hpr_lt (m : ℤ) hcard_r
  dsimp only at hdl₁ hl₁_mem hl_mem hl_eq
  have hL6_r := ieCoeff_sub_pq_of_two_dvd hp0 hpq_lt hpr_lt hpq hqr hrp hm_lt hcard_r hdl₁ hl₁_mem
    hl_mem hl_eq
  have hchi_r : chi p q r l₁ = 0 ∧ chi p q r l = 1 := by
    rcases chi_zero_or_one p q r l₁ with h0 | h1 <;>
      rcases chi_zero_or_one p q r l with h0' | h1' <;> omega
  have hdl : (r : ℤ) ∣ l := by
    rcases hl_eq with rfl | rfl <;> [exact dvd_sub hdl₁ dvd_rfl; exact dvd_add hdl₁ dvd_rfl]
  have hvan_r := pair_vanish_of_card_two hr0 hcard_r (mem_argRange_of_offdiag hl_mem)
    (mem_argRange_of_diag hl₁_mem) hdl hdl₁ (by rcases hl_eq with rfl | rfl <;> omega) hchi_r.1
  obtain ⟨⟨l₁', l'⟩, ⟨hdl₁', hl₁'_mem, hl'_mem, hl'_eq⟩, _⟩ :=
    existsUnique_pair_dvd_q_of_card_eq_two hpq_lt hpr_lt (m : ℤ) hcard_q
  dsimp only at hdl₁' hl₁'_mem hl'_mem hl'_eq
  have hL6_q := ieCoeff_sub_pr_of_two_dvd hp0 hpq_lt hpr_lt hpq hqr hrp hm_lt hcard_q hdl₁'
    hl₁'_mem hl'_mem hl'_eq
  have hchi_q : chi p q r l₁' = 0 ∧ chi p q r l' = 1 := by
    rcases chi_zero_or_one p q r l₁' with h0 | h1 <;>
      rcases chi_zero_or_one p q r l' with h0' | h1' <;> omega
  have hdl' : (q : ℤ) ∣ l' := by
    rcases hl'_eq with rfl | rfl <;> [exact dvd_sub hdl₁' dvd_rfl; exact dvd_add hdl₁' dvd_rfl]
  have hl'_swap : l' ∈ subRange p ((m : ℤ) - r) ∪ subRange p ((m : ℤ) - q) := by
    rwa [Finset.union_comm]
  have hvan_q := pair_vanish_of_card_two hq0 hcard_q (mem_argRange_of_offdiag hl'_swap)
    (mem_argRange_of_diag hl₁'_mem) hdl' hdl₁'
    (by rcases hl'_eq with rfl | rfl <;> omega) hchi_q.1
  exact ⟨hcard_r, hcard_q, ⟨l, hl_mem, hdl, hchi_r.2, hvan_r.1, hvan_r.2⟩,
    ⟨l', hl'_swap, hdl', hchi_q.2, hvan_q.1, hvan_q.2⟩⟩

end Lemma7

section ShiftSumAndLemma8

/-- Expresses $a_m$ as the shifted sum $S(-q, -r; m)$ for $m < pqr$. -/
theorem ieCoeff_eq_shiftSum_neg_neg {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m : ℤ} (hm : m < p * q * r) :
    ieCoeff p q r m = shiftSum p q r (-(q : ℤ)) (-(r : ℤ)) m := by
  rw [ieCoeff_eq_sum_chi hp hq hr hpq hqr hrp hm, shiftSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show n + -(q : ℤ) = n - q by ring, show n + -(r : ℤ) = n - r by ring,
    show n - (q : ℤ) + -(r : ℤ) = n - q - r by ring]

/-- Expresses $a_m$ as the shifted sum $S(q, r; m - q - r)$ for $m < pqr$. -/
theorem ieCoeff_eq_shiftSum_pos_pos {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m : ℤ} (hm : m < p * q * r) :
    ieCoeff p q r m = shiftSum p q r (q : ℤ) (r : ℤ) (m - q - r) := by
  rw [ieCoeff_eq_sum_chi hp hq hr hpq hqr hrp hm, shiftSum_def]
  refine Finset.sum_nbij' (fun n ↦ n - q - r) (fun u ↦ u + q + r)
    (fun n hn ↦ by rw [mem_subRange] at hn ⊢; omega)
    (fun u hu ↦ by rw [mem_subRange] at hu ⊢; omega)
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) fun n _ ↦ ?_
  rw [show n - (q : ℤ) - r + q = n - r by ring, show n - (q : ℤ) - r + r = n - q by ring,
    show n - (r : ℤ) + r = n by ring]
  ring

/-- Expresses $-a_m$ as the shifted sum $S(-q, r; m - r)$ for $m < pqr$. -/
theorem neg_ieCoeff_eq_shiftSum_neg_pos {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m : ℤ} (hm : m < p * q * r) :
    -ieCoeff p q r m = shiftSum p q r (-(q : ℤ)) (r : ℤ) (m - r) := by
  rw [ieCoeff_eq_sum_chi hp hq hr hpq hqr hrp hm, ← Finset.sum_neg_distrib, shiftSum_def]
  refine Finset.sum_nbij' (fun n ↦ n - r) (fun u ↦ u + r)
    (fun n hn ↦ by rw [mem_subRange] at hn ⊢; omega)
    (fun u hu ↦ by rw [mem_subRange] at hu ⊢; omega)
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) fun n _ ↦ ?_
  rw [show n - (r : ℤ) + -(q : ℤ) = n - q - r by ring, show n - (r : ℤ) + r = n by ring,
    show n - (q : ℤ) - r + r = n - q by ring]
  ring

/-- Expresses $-a_m$ as the shifted sum $S(q, -r; m - q)$ for $m < pqr$. -/
theorem neg_ieCoeff_eq_shiftSum_pos_neg {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m : ℤ} (hm : m < p * q * r) :
    -ieCoeff p q r m = shiftSum p q r (q : ℤ) (-(r : ℤ)) (m - q) := by
  rw [ieCoeff_eq_sum_chi hp hq hr hpq hqr hrp hm, ← Finset.sum_neg_distrib, shiftSum_def]
  refine Finset.sum_nbij' (fun n ↦ n - q) (fun u ↦ u + q)
    (fun n hn ↦ by rw [mem_subRange] at hn ⊢; omega)
    (fun u hu ↦ by rw [mem_subRange] at hu ⊢; omega)
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) fun n _ ↦ ?_
  rw [show n - (q : ℤ) + q = n by ring, show n - (q : ℤ) + -(r : ℤ) = n - q - r by ring,
    show n + -(r : ℤ) = n - r by ring]
  ring

/-- Any admissible parameter $M$ with `(Q, R; M) ∈ ℳ` satisfies $0 \le M$. -/
theorem nonneg_of_memM {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {Q R M : ℤ} (hM : memM p q r Q R M) :
    0 ≤ M := by
  obtain ⟨_, _, _, ⟨l, hl_mem, _, hchi_l, _⟩, _⟩ := (memM_iff p q r Q R M).1 hM
  have hl_le : l ≤ M := (mem_subRange.1 hl_mem).2
  by_contra hlt
  have h0 := chi_of_neg hp hq hr hpq hqr hrp (by omega : l < 0)
  omega

private theorem phiTriple_add_qr_lt_mul {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    (phiTriple p q r : ℤ) + q + r < (p : ℤ) * q * r := by
  rw [phiTriple_def]
  zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ r by omega]
  have hEq : (p : ℤ) * q * r - (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) + q + r) =
      (p : ℤ) * ((q : ℤ) - 1) + (q : ℤ) * ((r : ℤ) - 2) + (r : ℤ) * ((p : ℤ) - 2) + 1 := by ring
  nlinarith [hEq, Int.ofNat_le.2 hp, Int.ofNat_le.2 hq, Int.ofNat_le.2 hr]

/-- For `(Q, R; M) ∈ ℳ` with `sgn Q = sgn R`, $S(Q, R; M) \le A^+(T)$. -/
theorem shiftSum_le_coeffMax_of_memM_same_sign {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {Q R M : ℤ} (hM : memM p q r Q R M)
    (hsign : (Q = (q : ℤ) ∧ R = (r : ℤ)) ∨ (Q = -(q : ℤ) ∧ R = -(r : ℤ))) :
    shiftSum p q r Q R M ≤ (inclusionExclusionTernary p q r ℤ).coeffMax := by
  have hM_le : M ≤ phiTriple p q r := ((memM_iff p q r Q R M).1 hM).2.2.1
  have hbound := phiTriple_add_qr_lt_mul hp hq hr
  rcases hsign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have heq := ieCoeff_eq_shiftSum_pos_pos (p := p) (by omega) (by omega) (by omega) hpq hqr hrp
      (by omega : M + q + r < (p : ℤ) * q * r)
    rw [show M + (q : ℤ) + r - q - r = M by ring] at heq; rw [← heq]
    exact ieCoeff_le_coeffMax (p := p) (by omega) (by omega) (by omega) hpq hqr hrp (M + q + r)
  · rw [← ieCoeff_eq_shiftSum_neg_neg (p := p) (by omega) (by omega) (by omega) hpq hqr hrp
      (by omega)]
    exact ieCoeff_le_coeffMax (p := p) (by omega) (by omega) (by omega) hpq hqr hrp M

/-- For `(Q, R; M) ∈ ℳ` with `sgn Q = -sgn R`, $S(Q, R; M) \le -A^-(T)$. -/
theorem shiftSum_le_neg_coeffMin_of_memM_opp_sign {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {Q R M : ℤ} (hM : memM p q r Q R M)
    (hsign : (Q = -(q : ℤ) ∧ R = (r : ℤ)) ∨ (Q = (q : ℤ) ∧ R = -(r : ℤ))) :
    shiftSum p q r Q R M ≤ -(inclusionExclusionTernary p q r ℤ).coeffMin := by
  have hM_le : M ≤ phiTriple p q r := ((memM_iff p q r Q R M).1 hM).2.2.1
  have hbound := phiTriple_add_qr_lt_mul hp hq hr
  rcases hsign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have heq := neg_ieCoeff_eq_shiftSum_neg_pos (p := p) (by omega) (by omega) (by omega) hpq hqr
      hrp (by omega : M + r < (p : ℤ) * q * r)
    rw [show M + (r : ℤ) - r = M by ring] at heq; rw [← heq]
    exact neg_le_neg (coeffMin_le_ieCoeff hp hq hr hpq hqr hrp (M + r))
  · have heq := neg_ieCoeff_eq_shiftSum_pos_neg (p := p) (by omega) (by omega) (by omega) hpq hqr
      hrp (by omega : M + q < (p : ℤ) * q * r)
    rw [show M + (q : ℤ) - q = M by ring] at heq; rw [← heq]
    exact neg_le_neg (coeffMin_le_ieCoeff hp hq hr hpq hqr hrp (M + q))

private theorem argRange_pos_pos_eq (p q r : ℕ) (m : ℤ) :
    argRange p (q : ℤ) (r : ℤ) (m - q - r) = argRange p (-(q : ℤ)) (-(r : ℤ)) m := by
  ext u; simp only [mem_argRange]
  rw [show m - (q : ℤ) - r + q = m + -(r : ℤ) by ring,
    show m - (q : ℤ) - r + r = m + -(q : ℤ) by ring,
    show m + -(r : ℤ) + r = m by ring, show m + -(q : ℤ) + -(r : ℤ) = m - q - r by ring]
  tauto

private theorem argRange_neg_pos_eq (p q r : ℕ) (m : ℤ) :
    argRange p (-(q : ℤ)) (r : ℤ) (m - r) = argRange p (-(q : ℤ)) (-(r : ℤ)) m := by
  ext u; simp only [mem_argRange]
  rw [show m - (r : ℤ) = m + -(r : ℤ) by ring,
    show m + -(r : ℤ) + -(q : ℤ) = m + -(q : ℤ) + -(r : ℤ) by ring,
    show m + -(r : ℤ) + r = m by ring, show m + -(q : ℤ) + -(r : ℤ) + r = m + -(q : ℤ) by ring]
  tauto

private theorem argRange_pos_neg_eq (p q r : ℕ) (m : ℤ) :
    argRange p (q : ℤ) (-(r : ℤ)) (m - q) = argRange p (-(q : ℤ)) (-(r : ℤ)) m := by
  ext u; simp only [mem_argRange]
  rw [show m - (q : ℤ) = m + -(q : ℤ) by ring, show m + -(q : ℤ) + q = m by ring]
  tauto

/-- Produces a triple `(Q, R; M) ∈ ℳ` with `sgn Q = sgn R` realizing `coeffMax` under condition
`(6)` with `t ≥ 2` and `r > pq`. -/
theorem exists_memM_same_sign_eq_coeffMax {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    ∃ Q R M : ℤ, memM p q r Q R M ∧
      ((Q = (q : ℤ) ∧ R = (r : ℤ)) ∨ (Q = -(q : ℤ) ∧ R = -(r : ℤ))) ∧
      shiftSum p q r Q R M = (inclusionExclusionTernary p q r ℤ).coeffMax := by
  obtain ⟨hp0, hq0, hr0, hpq, hqr, hrp⟩ :=
    pos_and_coprime_of_hyp hp hp2q hpqr ht_cop hq_mod hrt_mod
  let P : ℕ → Prop := fun m ↦ m ≤ phiTriple p q r ∧
    ieCoeff p q r (m : ℤ) = (inclusionExclusionTernary p q r ℤ).coeffMax
  have hP_ex : ∃ m : ℕ, P m := by
    obtain ⟨m, hm0, hm_le, hm_eq⟩ := exists_ieCoeff_eq_coeffMax hp0 hq0 hr0 hpq hqr hrp
    exact ⟨m.toNat, by omega, by rwa [Int.toNat_of_nonneg hm0]⟩
  classical
  let m := Nat.find hP_ex
  have hm_spec : P m := Nat.find_spec hP_ex
  have hm_min : ∀ k < m,
      ieCoeff p q r (k : ℤ) ≠ (inclusionExclusionTernary p q r ℤ).coeffMax :=
    fun k hk heq ↦ Nat.find_min hP_ex hk ⟨le_trans hk.le hm_spec.1, heq⟩
  obtain ⟨_, _, ⟨l, hl_mem, hdl, hchi_l, hlr_add, hlr_sub⟩,
      ⟨l', hl'_mem, hdl', hchi_l', hl'q_add, hl'q_sub⟩⟩ :=
    lemma7_coeffMax hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hm_spec.1 hm_spec.2 hm_min
  have hm_lt : (m : ℤ) < (p : ℤ) * q * r := by
    exact_mod_cast lt_of_le_of_lt hm_spec.1 (phiTriple_lt_mul hp0 hq0 hr0)
  have hm_le_z := Int.ofNat_le.2 hm_spec.1
  rcases Finset.mem_union.1 hl_mem with hl_m | hl_qr
  · refine ⟨-(q : ℤ), -(r : ℤ), (m : ℤ), ?_, Or.inr ⟨rfl, rfl⟩,
      by rw [← ieCoeff_eq_shiftSum_neg_neg hp0 hq0 hr0 hpq hqr hrp hm_lt, hm_spec.2]⟩
    rw [memM_iff]
    refine ⟨Or.inr rfl, Or.inr rfl, hm_le_z, ⟨l, hl_m, hdl, hchi_l, ?_⟩,
      ⟨l', by simpa [sub_eq_add_neg, add_assoc] using hl'_mem, hdl', hchi_l',
        by rw [show l' + -(q : ℤ) = l' - q by ring]; exact hl'q_sub,
        by rw [show l' - -(q : ℤ) = l' + q by ring]; exact hl'q_add⟩⟩
    rw [show l + -(r : ℤ) = l - r by ring]
    exact hlr_sub (mem_argRange.2 (Or.inr (Or.inr (Or.inl
      (mem_subRange.2 (by rw [mem_subRange] at hl_m; omega))))))
  · refine ⟨(q : ℤ), (r : ℤ), (m : ℤ) - q - r, ?_, Or.inl ⟨rfl, rfl⟩,
      by rw [← ieCoeff_eq_shiftSum_pos_pos hp0 hq0 hr0 hpq hqr hrp hm_lt, hm_spec.2]⟩
    rw [memM_iff]
    have hl'_pos : l' ∈ subRange p ((m : ℤ) - q - r) ∪ subRange p ((m : ℤ) - q - r + q + r) := by
      rw [show (m : ℤ) - q - r + q + r = (m : ℤ) by ring]; rwa [Finset.union_comm]
    refine ⟨Or.inl rfl, Or.inl rfl, by omega, ⟨l, hl_qr, hdl, hchi_l, ?_⟩,
      ⟨l', hl'_pos, hdl', hchi_l',
        by rw [argRange_pos_pos_eq]; exact hl'q_add,
        by rw [argRange_pos_pos_eq]; exact hl'q_sub⟩⟩
    exact hlr_add (mem_argRange.2 (Or.inr (Or.inl
      (mem_subRange.2 (by rw [mem_subRange] at hl_qr; omega)))))

/-- Produces a triple `(Q, R; M) ∈ ℳ` with `sgn Q = -sgn R` realizing `-coeffMin` under
condition `(6)` with `t ≥ 2` and `r > pq`. -/
theorem exists_memM_opp_sign_eq_neg_coeffMin {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    ∃ Q R M : ℤ, memM p q r Q R M ∧
      ((Q = -(q : ℤ) ∧ R = (r : ℤ)) ∨ (Q = (q : ℤ) ∧ R = -(r : ℤ))) ∧
      shiftSum p q r Q R M = -(inclusionExclusionTernary p q r ℤ).coeffMin := by
  obtain ⟨hp0, hq0, hr0, hpq, hqr, hrp⟩ :=
    pos_and_coprime_of_hyp hp hp2q hpqr ht_cop hq_mod hrt_mod
  let P : ℕ → Prop := fun m ↦ m ≤ phiTriple p q r ∧
    ieCoeff p q r (m : ℤ) = (inclusionExclusionTernary p q r ℤ).coeffMin
  have hP_ex : ∃ m : ℕ, P m := by
    obtain ⟨m, hm0, hm_le, hm_eq⟩ := exists_ieCoeff_eq_coeffMin hp0 hq0 hr0 hpq hqr hrp
    exact ⟨m.toNat, by omega, by rwa [Int.toNat_of_nonneg hm0]⟩
  classical
  let m := Nat.find hP_ex
  have hm_spec : P m := Nat.find_spec hP_ex
  have hm_min : ∀ k < m,
      ieCoeff p q r (k : ℤ) ≠ (inclusionExclusionTernary p q r ℤ).coeffMin :=
    fun k hk heq ↦ Nat.find_min hP_ex hk ⟨le_trans hk.le hm_spec.1, heq⟩
  obtain ⟨_, _, ⟨l, hl_mem, hdl, hchi_l, hlr_add, hlr_sub⟩,
      ⟨l', hl'_mem, hdl', hchi_l', hl'q_add, hl'q_sub⟩⟩ :=
    lemma7_coeffMin hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hm_spec.1 hm_spec.2 hm_min
  have hm_lt : (m : ℤ) < (p : ℤ) * q * r := by
    exact_mod_cast lt_of_le_of_lt hm_spec.1 (phiTriple_lt_mul hp0 hq0 hr0)
  have hm_le_z := Int.ofNat_le.2 hm_spec.1
  rcases Finset.mem_union.1 hl_mem with hl_r | hl_q
  · refine ⟨-(q : ℤ), (r : ℤ), (m : ℤ) - r, ?_, Or.inl ⟨rfl, rfl⟩,
      by rw [← neg_ieCoeff_eq_shiftSum_neg_pos hp0 hq0 hr0 hpq hqr hrp hm_lt, hm_spec.2]⟩
    rw [memM_iff]
    refine ⟨Or.inr rfl, Or.inl rfl, by omega, ⟨l, hl_r, hdl, hchi_l, ?_⟩,
      ⟨l', by rw [show (m : ℤ) - r + -(q : ℤ) + r = (m : ℤ) - q by ring]; exact hl'_mem,
        hdl', hchi_l',
        by rw [argRange_neg_pos_eq, show l' + -(q : ℤ) = l' - q by ring]; exact hl'q_sub,
        by rw [argRange_neg_pos_eq, show l' - -(q : ℤ) = l' + q by ring]; exact hl'q_add⟩⟩
    exact hlr_add (mem_argRange.2 (Or.inl (mem_subRange.2 (by rw [mem_subRange] at hl_r; omega))))
  · refine ⟨(q : ℤ), -(r : ℤ), (m : ℤ) - q, ?_, Or.inr ⟨rfl, rfl⟩,
      by rw [← neg_ieCoeff_eq_shiftSum_pos_neg hp0 hq0 hr0 hpq hqr hrp hm_lt, hm_spec.2]⟩
    rw [memM_iff]
    have hl'_pn : l' ∈ subRange p ((m : ℤ) - q) ∪ subRange p ((m : ℤ) - q + q + -(r : ℤ)) := by
      rw [show (m : ℤ) - q + q + -(r : ℤ) = (m : ℤ) - r by ring]; rwa [Finset.union_comm]
    refine ⟨Or.inl rfl, Or.inr rfl, by omega, ⟨l, hl_q, hdl, hchi_l, ?_⟩,
      ⟨l', hl'_pn, hdl', hchi_l',
        by rw [argRange_pos_neg_eq]; exact hl'q_add,
        by rw [argRange_pos_neg_eq]; exact hl'q_sub⟩⟩
    rw [show l + -(r : ℤ) = l - r by ring]
    exact hlr_sub (mem_argRange.2 (Or.inr (Or.inr (Or.inr
      (mem_subRange.2 (by rw [mem_subRange] at hl_q; omega))))))

/-- **Lemma 8** (`main.tex:512-526`, equation `(6.11)`):
$A^+(T) = \max_{(Q, R; M) \in \mathcal{M},\, \mathrm{sgn}\, Q = \mathrm{sgn}\, R} S(Q, R; M)$. -/
theorem isGreatest_coeffMax_shiftSum {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    IsGreatest
      {s : ℤ | ∃ Q R M : ℤ, memM p q r Q R M ∧
        ((Q = (q : ℤ) ∧ R = (r : ℤ)) ∨ (Q = -(q : ℤ) ∧ R = -(r : ℤ))) ∧
        shiftSum p q r Q R M = s}
      (inclusionExclusionTernary p q r ℤ).coeffMax := by
  refine ⟨exists_memM_same_sign_eq_coeffMax hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod, ?_⟩
  rintro s ⟨Q, R, M, hM, hsign, rfl⟩
  exact shiftSum_le_coeffMax_of_memM_same_sign (p := p) (by omega) (by nlinarith) (by nlinarith)
    (coprime_pq_of_hyp ht_cop hq_mod) (coprime_qr_of_hyp hrt_mod) (coprime_rp_of_hyp hrt_mod) hM
    hsign

/-- **Lemma 8** (`main.tex:512-526`, equation `(6.12)`):
$-A^-(T) = \max_{(Q, R; M) \in \mathcal{M},\, \mathrm{sgn}\, Q = -\mathrm{sgn}\, R} S(Q, R; M)$. -/
theorem isGreatest_neg_coeffMin_shiftSum {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    IsGreatest
      {s : ℤ | ∃ Q R M : ℤ, memM p q r Q R M ∧
        ((Q = -(q : ℤ) ∧ R = (r : ℤ)) ∨ (Q = (q : ℤ) ∧ R = -(r : ℤ))) ∧
        shiftSum p q r Q R M = s}
      (-(inclusionExclusionTernary p q r ℤ).coeffMin) := by
  refine ⟨exists_memM_opp_sign_eq_neg_coeffMin hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod, ?_⟩
  rintro s ⟨Q, R, M, hM, hsign, rfl⟩
  exact shiftSum_le_neg_coeffMin_of_memM_opp_sign (p := p) (by omega) (by nlinarith) (by nlinarith)
    (coprime_pq_of_hyp ht_cop hq_mod) (coprime_qr_of_hyp hrt_mod) (coprime_rp_of_hyp hrt_mod) hM
    hsign

end ShiftSumAndLemma8

end Papers.arxiv_2602_07727
