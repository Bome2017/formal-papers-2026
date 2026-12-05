module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.LinearCombinationsZeros

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eventual Reality, Simplicity, and Regional Interlacing for GKP Linear Combinations

Formalizes Theorem 1.3, Part (2) (`\label{th6.3i-2}`, `GKP-pol-para-arxiv.tex`, lines 240–244
and 1236–1367) of Durán, Pérez, and Varona: when `|v| + u < 0` and `P` has only real roots
avoiding `{u + v - 2l, -u + v + 2l}`, for all sufficiently large `n` the polynomial `q_n^{v, u}`
has only simple real zeros (`posFlipCount v u P` in `(0, +∞)`, `negFlipCount (-v) u P` in
`(-∞, -1)`, and `n - posFlipCount v u P - negFlipCount (-v) u P` in `(-1, 0)`), with regional
interlacing across consecutive degrees.

## Main declarations

* `gkpLinComb_eventually_allRealSimpleZeros`: induction on `K` showing that for `|v| + u < 0`,
  `q_n^{v, u}` has only simple real zeros for all sufficiently large `n`.
* `gkpLinComb_zero_eventually_allRealSimpleZeros`: specialization to `v = 0` (`u < 0`).
* `gkpLinComb_eventually_allRealSimpleZeros_and_regional_interlaces`: Theorem 1.3, Part (2)
  (`\label{th6.3i-2}`).
* `theorem_1_3_negFlipCount_counterexample`: counterexample showing `N^-` requires `P(-u+v+2l)`.
* `eqref_conci_l_zero_counterexample`: counterexample showing `\eqref{conci}` requires `l = 0`.
* `theorem_1_3_conci_sign_counterexample`: counterexample showing `\eqref{conci}` requires
  `P(-u + v + 2l) ≠ 0` rather than `P(-u - v + 2l) ≠ 0`.

## Source correspondence

* `GKP-pol-para-arxiv.tex`: Theorem 1.3 (`\label{th6.3i}`, lines
  212–244) and Section 6.2 (lines 1227–1367).

## Formalization notes

* In `arXiv:2607.06578v1`, Theorem `\ref{th6.3i}` defines `N^-` using `P(-u - v + 2l)` instead of
  `P(-u + v + 2l)` (`negFlipCount (-v) u P`, which agrees with `N^-` when `v = 0`), writes
  `l ∈ ℕ` (meaning `l ≥ 1`) in `\eqref{conci}` omitting `l = 0`, and evaluates at
  `-u - v + 2l` instead of `-u + v + 2l`; see `theorem_1_3_negFlipCount_counterexample`,
  `eqref_conci_l_zero_counterexample`, and `theorem_1_3_conci_sign_counterexample`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter Topology

namespace Papers.arxiv_2607_06578

section Theorem13Part2Main

private lemma card_filter_Ioo_neg_one_zero {p : ℝ[X]} (hsimp : AllRealSimpleZeros p)
    (hp0 : p.eval 0 ≠ 0) (hpm1 : p.eval (-1) ≠ 0) :
    {x ∈ realZeroSet p | -1 < x ∧ x < 0}.card =
      p.natDegree - ((realZeroSet p).filter (fun x ↦ 0 < x)).card -
        ((realZeroSet p).filter (fun x ↦ x < -1)).card := by
  set S_mid := {x ∈ realZeroSet p | -1 < x ∧ x < 0}
  have hdisj1 : Disjoint ((realZeroSet p).filter (fun x ↦ x < -1))
      (S_mid ∪ (realZeroSet p).filter (fun x ↦ 0 < x)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have h1 := (Finset.mem_filter.mp hx1).2
      rcases Finset.mem_union.mp hx2 with hm | hp
      · linarith [(Finset.mem_filter.mp hm).2.1]
      · linarith [(Finset.mem_filter.mp hp).2]
  have hdisj2 : Disjoint S_mid ((realZeroSet p).filter (fun x ↦ 0 < x)) :=
    Finset.disjoint_left.mpr fun x hm hp ↦ by
      linarith [(Finset.mem_filter.mp hm).2.2, (Finset.mem_filter.mp hp).2]
  have hunion : realZeroSet p = (realZeroSet p).filter (fun x ↦ x < -1) ∪
      (S_mid ∪ (realZeroSet p).filter (fun x ↦ 0 < x)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, S_mid]
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
    have hne_m1 : x ≠ -1 := fun h ↦ hpm1 (h ▸ (mem_realZeroSet_iff hsimp.1).mp hx)
    have hne_0 : x ≠ 0 := fun h ↦ hp0 (h ▸ (mem_realZeroSet_iff hsimp.1).mp hx)
    rcases lt_or_gt_of_ne hne_m1 with hlt1 | hgt1
    · exact Or.inl ⟨hx, hlt1⟩
    · rcases lt_or_gt_of_ne hne_0 with hlt0 | hgt0
      · exact Or.inr (Or.inl ⟨hx, hgt1, hlt0⟩)
      · exact Or.inr (Or.inr ⟨hx, hgt0⟩)
  have hc_tot := (allRealSimpleZeros_iff_card_eq_natDegree.mp hsimp).2
  rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2] at hc_tot
  omega

private lemma eval_zero_gkpLinComb_ne_zero {v u : ℝ} (h : |v| + u < 0) (γ : ℕ → ℝ) {K m : ℕ}
    (hm : K ≤ m) (hP0 : (charPoly γ K).eval (u + v) ≠ 0) :
    (gkpLinComb v u γ K m).eval 0 ≠ 0 := by
  have heval0 : ∀ (a b : ℝ) (k : ℕ), (shiftedGkpSeq a b k).eval 0 = (b + a) ^ k := fun a b k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [shiftedGkpSeq_succ, ← coe_evalRingHom]; simp [ih, pow_succ']
  rw [eval_gkpLinComb]
  have hterm : ∀ j ∈ range (K + 1), γ j * (shiftedGkpSeq v u (m - j)).eval 0 =
      (u + v) ^ (m - K) * (γ j * (u + v) ^ (K - j)) := fun j hj ↦ by
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [heval0, show m - j = (m - K) + (K - j) by omega, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← eval_charPoly]
  have huv_neg : u + v < 0 := by have := le_abs_self v; linarith
  exact mul_ne_zero (pow_ne_zero _ huv_neg.ne) hP0

private lemma eval_neg_one_gkpLinComb_ne_zero {v u : ℝ} (h : |v| + u < 0) (γ : ℕ → ℝ) {K m : ℕ}
    (hm : K ≤ m) (hPm1 : (charPoly γ K).eval (-u + v) ≠ 0) :
    (gkpLinComb v u γ K m).eval (-1) ≠ 0 := by
  have heval0 : ∀ (a b : ℝ) (k : ℕ), (shiftedGkpSeq a b k).eval 0 = (b + a) ^ k := fun a b k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [shiftedGkpSeq_succ, ← coe_evalRingHom]; simp [ih, pow_succ']
  rw [eval_gkpLinComb_reflection v u γ hm, show -1 - (-1 : ℝ) = 0 by ring, eval_gkpLinComb]
  have hterm : ∀ j ∈ range (K + 1),
      ((-1 : ℝ) ^ j * γ j) * (shiftedGkpSeq (-v) u (m - j)).eval 0 =
      (-1 : ℝ) ^ K * (u - v) ^ (m - K) * (γ j * (-u + v) ^ (K - j)) := fun j hj ↦ by
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow1 : (-1 : ℝ) ^ j = (-1 : ℝ) ^ K * (-1 : ℝ) ^ (K - j) := by
      rw [← pow_add, show K + (K - j) = j + 2 * (K - j) by omega, pow_add,
        pow_mul, neg_one_sq, one_pow, mul_one]
    have hpow2 : (-1 : ℝ) ^ (K - j) * (u - v) ^ (K - j) = (-u + v) ^ (K - j) := by
      rw [← mul_pow]; congr 1; ring
    rw [heval0, show u + -v = u - v by ring,
      show m - j = (m - K) + (K - j) by omega, pow_add, hpow1]
    linear_combination (-1 : ℝ) ^ K * (u - v) ^ (m - K) * γ j * hpow2
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← eval_charPoly]
  have humv_neg : u - v < 0 := by have := neg_le_abs v; linarith
  exact mul_ne_zero (pow_ne_zero m (by norm_num))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero K (by norm_num)) (pow_ne_zero _ humv_neg.ne)) hPm1)

private lemma gkpLinComb_succ_step_card_sub_one_contra {φ_last : ℝ} {n k₀ M s₀ N_pos N_neg : ℕ}
    {p_n p_nm1 q_n : ℝ[X]} (hφ_pos : 0 < φ_last)
    (hrel : q_n = p_n + C φ_last * p_nm1)
    (hlead_qn : 0 < (-1 : ℝ) ^ n * q_n.leadingCoeff)
    (hlead_pnm1 : 0 < (-1 : ℝ) ^ (n - 1) * p_nm1.leadingCoeff)
    (hdeg_qn : q_n.natDegree = n) (hp_nm1_deg : p_nm1.natDegree = n - 1)
    (hsimp_n : AllRealSimpleZeros p_n) (hsimp_nm1 : AllRealSimpleZeros p_nm1)
    (hp_nm1_0 : p_nm1.eval 0 ≠ 0)
    (hpos_nm1 : ((realZeroSet p_nm1).filter (fun x ↦ 0 < x)).card = N_pos)
    (hpos_q : ((realZeroSet q_n).filter (fun x ↦ 0 < x)).card = N_pos - 1)
    (hneg_q : ((realZeroSet q_n).filter (fun x ↦ x < -1)).card = N_neg)
    (hinter_mid : Interlaces {x ∈ realZeroSet p_n | -1 < x ∧ x < 0}
      {x ∈ realZeroSet p_nm1 | -1 < x ∧ x < 0})
    (hS_mid_card : {x ∈ realZeroSet p_n | -1 < x ∧ x < 0}.card = M)
    (hS_nm1_card : {y ∈ realZeroSet p_nm1 | -1 < y ∧ y < 0}.card = M - 1)
    (hN_pos_pos : 1 ≤ N_pos) (hM_eq : M = n - N_pos - N_neg) (hk₀1 : 1 ≤ k₀)
    (hM_ge : k₀ + 2 ≤ M) (hs₀_eq : s₀ = M - (k₀ - 1))
    (hEs_eq_rm : {x ∈ realZeroSet p_n | -1 < x ∧ x < 0}.orderEmbOfFin rfl
      ⟨s₀ - 1, by rw [hS_mid_card]; omega⟩ = rightmostNegZero p_n k₀)
    (hrm_lt : rightmostNegZero p_n k₀ < rightmostNegZero q_n k₀)
    (hk₀_le_q : k₀ ≤ ((realZeroSet q_n).filter (fun x ↦ x < 0)).card)
    (hsimp_rm_q : ∀ r ∈ Finset.Icc 1 k₀, q_n.rootMultiplicity (rightmostNegZero q_n r) = 1)
    (hsimp_q_pos : ∀ x ∈ (realZeroSet q_n).filter (fun x ↦ 0 < x), q_n.rootMultiplicity x = 1)
    (hlower_card : s₀ - 1 ≤ {z ∈ realZeroSet q_n | -1 < z ∧
      z < {x ∈ realZeroSet p_n | -1 < x ∧ x < 0}.orderEmbOfFin rfl
        ⟨s₀ - 1, by rw [hS_mid_card]; omega⟩}.card)
    (hcard_eq_nm1 : (realZeroSet q_n).card = n - 1) : False := by
  set S_mid_p := {x ∈ realZeroSet p_n | -1 < x ∧ x < 0}
  have hS_mid_card' : S_mid_p.card = M := hS_mid_card
  have hEs_idx : s₀ - 1 < S_mid_p.card := by rw [hS_mid_card']; omega
  set E := S_mid_p.orderEmbOfFin rfl
  have hx₀_mem_p := Finset.mem_filter.mp (orderEmbOfFin_mem S_mid_p rfl ⟨s₀ - 1, hEs_idx⟩)
  set x₀ : ℝ := E ⟨s₀ - 1, hEs_idx⟩
  set S_left_q := {z ∈ realZeroSet q_n | -1 < z ∧ z < x₀}
  set S_right_q := {z ∈ realZeroSet q_n | x₀ < z ∧ z < 0}
  set S_neg_q := (realZeroSet q_n).filter (fun x ↦ x < -1)
  set S_pos_q := (realZeroSet q_n).filter (fun x ↦ 0 < x)
  have hlower_card' : s₀ - 1 ≤ S_left_q.card := hlower_card
  have hright_card : k₀ ≤ S_right_q.card := by
    set F_neg_q := (realZeroSet q_n).filter (fun x ↦ x < 0)
    have hF_neg_q_card : k₀ ≤ F_neg_q.card := hk₀_le_q
    let g_up : Fin k₀ → ℝ := fun j ↦
      F_neg_q.orderEmbOfFin rfl ⟨F_neg_q.card - k₀ + j.1, by omega⟩
    have hg_sm : StrictMono g_up := fun a b hab ↦
      (F_neg_q.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hg_sub : Finset.univ.image g_up ⊆ S_right_q := by
      intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      have hj_idx : F_neg_q.card - k₀ + j.1 < F_neg_q.card := by omega
      have hmem_F := Finset.mem_filter.mp (orderEmbOfFin_mem F_neg_q rfl ⟨_, hj_idx⟩)
      have hge_rm : rightmostNegZero q_n k₀ ≤ g_up j := by
        rw [rightmostNegZero_def]; split_ifs with hcond_rm
        swap
        · exfalso; exact hcond_rm ⟨hk₀1, hF_neg_q_card⟩
        change F_neg_q.orderEmbOfFin rfl ⟨F_neg_q.card - k₀, by omega⟩ ≤
          F_neg_q.orderEmbOfFin rfl ⟨F_neg_q.card - k₀ + j.1, hj_idx⟩
        exact (F_neg_q.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))
      exact Finset.mem_filter.mpr ⟨hmem_F.1, by linarith [hEs_eq_rm, hrm_lt], hmem_F.2⟩
    calc k₀ = (Finset.univ.image g_up).card := by
          rw [Finset.card_image_of_injective _ hg_sm.injective, Finset.card_univ, Fintype.card_fin]
      _ ≤ S_right_q.card := Finset.card_le_card hg_sub
  have hdisj_12 : Disjoint S_neg_q (S_left_q ∪ (S_right_q ∪ S_pos_q)) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      have hx1 := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with hL | h3
      · linarith [(Finset.mem_filter.mp hL).2.1]
      · rcases Finset.mem_union.mp h3 with hR | hP
        · linarith [(Finset.mem_filter.mp hR).2.1, hx₀_mem_p.2.1]
        · linarith [(Finset.mem_filter.mp hP).2]
  have hdisj_23 : Disjoint S_left_q (S_right_q ∪ S_pos_q) :=
    Finset.disjoint_left.mpr fun x hL h3 ↦ by
      have hxL := (Finset.mem_filter.mp hL).2.2
      rcases Finset.mem_union.mp h3 with hR | hP
      · linarith [(Finset.mem_filter.mp hR).2.1]
      · linarith [(Finset.mem_filter.mp hP).2, hx₀_mem_p.2.2]
  have hdisj_34 : Disjoint S_right_q S_pos_q :=
    Finset.disjoint_left.mpr fun x hR hP ↦ by
      linarith [(Finset.mem_filter.mp hR).2.2, (Finset.mem_filter.mp hP).2]
  have hsub_tot : S_neg_q ∪ (S_left_q ∪ (S_right_q ∪ S_pos_q)) ⊆ realZeroSet q_n := by
    intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · rcases Finset.mem_union.mp h2 with hL | h3
      · exact (Finset.mem_filter.mp hL).1
      · rcases Finset.mem_union.mp h3 with hR | hP
        · exact (Finset.mem_filter.mp hR).1
        · exact (Finset.mem_filter.mp hP).1
  have hcard_eq_nm1' : (realZeroSet q_n).card = n - 1 := hcard_eq_nm1
  have hcard_sub : (realZeroSet q_n).card = q_n.natDegree - 1 := by omega
  have hunion_eq : S_neg_q ∪ (S_left_q ∪ (S_right_q ∪ S_pos_q)) = realZeroSet q_n := by
    refine Finset.eq_of_subset_of_card_le hsub_tot ?_
    rw [Finset.card_union_of_disjoint hdisj_12, Finset.card_union_of_disjoint hdisj_23,
      Finset.card_union_of_disjoint hdisj_34, hneg_q, hpos_q, hcard_eq_nm1']
    omega
  have hright_eq_k₀ : S_right_q.card = k₀ := by
    have hle := Finset.card_le_card hsub_tot
    rw [Finset.card_union_of_disjoint hdisj_12, Finset.card_union_of_disjoint hdisj_23,
      Finset.card_union_of_disjoint hdisj_34, hneg_q, hpos_q, hcard_eq_nm1'] at hle
    omega
  have hx₀_zero_pn : p_n.eval x₀ = 0 := (mem_realZeroSet_iff hsimp_n.1).mp hx₀_mem_p.1
  have hp_nm1_x₀_ne : p_nm1.eval x₀ ≠ 0 := by
    intro hpx₀
    have hx_mem : x₀ ∈ realZeroSet p_nm1 := (mem_realZeroSet_iff hsimp_nm1.1).mpr hpx₀
    have hx_S : x₀ ∈ {y ∈ realZeroSet p_nm1 | -1 < y ∧ y < 0} :=
      Finset.mem_filter.mpr ⟨hx_mem, hx₀_mem_p.2.1, hx₀_mem_p.2.2⟩
    obtain ⟨_, h1, h2⟩ := hinter_mid
    set S_nm1 := {y ∈ realZeroSet p_nm1 | -1 < y ∧ y < 0}
    have hS_nm1_card' : S_nm1.card = M - 1 := hS_nm1_card
    have hx_range : x₀ ∈ Set.range (S_nm1.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]; exact hx_S
    obtain ⟨j, hj⟩ := hx_range
    by_cases hj_lt : j.1 < s₀ - 1
    · have hle := (S_nm1.orderEmbOfFin rfl).monotone
        (show j ≤ ⟨s₀ - 2, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      have hlt2 : (S_nm1.orderEmbOfFin rfl) ⟨s₀ - 2, by omega⟩ < x₀ := by
        have := h2 ⟨s₀ - 2, by omega⟩
        simpa [x₀, E, S_mid_p, S_nm1, show s₀ - 2 + 1 = s₀ - 1 by omega] using this
      linarith [hj]
    · have hge := (S_nm1.orderEmbOfFin rfl).monotone
        (show (⟨s₀ - 1, by omega⟩ : Fin S_nm1.card) ≤ j from Fin.mk_le_mk.mpr (by omega))
      have hlt1 : x₀ < (S_nm1.orderEmbOfFin rfl) ⟨s₀ - 1, by omega⟩ := by
        simpa [x₀, E, S_mid_p, S_nm1] using h1 ⟨s₀ - 1, by omega⟩
      linarith [hj]
  have hqx₀_eq : q_n.eval x₀ = φ_last * p_nm1.eval x₀ := by
    rw [hrel, eval_add, eval_mul, eval_C, hx₀_zero_pn, zero_add]
  have hqx₀_ne : q_n.eval x₀ ≠ 0 := by
    rw [hqx₀_eq]; exact mul_ne_zero hφ_pos.ne' hp_nm1_x₀_ne
  have hgt_q_eq : (realZeroSet q_n).filter (fun x ↦ x₀ < x) = S_right_q ∪ S_pos_q := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hx, hgt⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [← hunion_eq] at hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · linarith [(Finset.mem_filter.mp h1).2, hx₀_mem_p.2.1]
      · rcases Finset.mem_union.mp h2 with hL | h3
        · linarith [(Finset.mem_filter.mp hL).2.2]
        · exact Finset.mem_union.mp h3
    · rcases h with hR | hP
      · exact ⟨(Finset.mem_filter.mp hR).1, (Finset.mem_filter.mp hR).2.1⟩
      · exact ⟨(Finset.mem_filter.mp hP).1, by linarith [(Finset.mem_filter.mp hP).2,
          hx₀_mem_p.2.2]⟩
  have hgt_q_card : ((realZeroSet q_n).filter (fun x ↦ x₀ < x)).card = k₀ + (N_pos - 1) := by
    rw [hgt_q_eq, Finset.card_union_of_disjoint hdisj_34, hright_eq_k₀, hpos_q]
  have hgt_q_simp : ∀ x ∈ (realZeroSet q_n).filter (fun x ↦ x₀ < x),
      q_n.rootMultiplicity x = 1 := by
    intro x hx
    rw [hgt_q_eq] at hx
    rcases Finset.mem_union.mp hx with hR | hP
    · set F_neg_q := (realZeroSet q_n).filter (fun y ↦ y < 0)
      have hF_neg_q_card : k₀ ≤ F_neg_q.card := hk₀_le_q
      let g_up : Fin k₀ → ℝ := fun j ↦
        F_neg_q.orderEmbOfFin rfl ⟨F_neg_q.card - k₀ + j.1, by omega⟩
      have hg_sm : StrictMono g_up := fun a b hab ↦
        (F_neg_q.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hg_sub : Finset.univ.image g_up ⊆ S_right_q := by
        intro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        have hj_idx : F_neg_q.card - k₀ + j.1 < F_neg_q.card := by omega
        have hmem_F := Finset.mem_filter.mp (orderEmbOfFin_mem F_neg_q rfl ⟨_, hj_idx⟩)
        have hge_rm : rightmostNegZero q_n k₀ ≤ g_up j := by
          rw [rightmostNegZero_def]; split_ifs with hcond_rm
          swap
          · exfalso; exact hcond_rm ⟨hk₀1, hF_neg_q_card⟩
          change F_neg_q.orderEmbOfFin rfl ⟨F_neg_q.card - k₀, by omega⟩ ≤
            F_neg_q.orderEmbOfFin rfl ⟨F_neg_q.card - k₀ + j.1, hj_idx⟩
          exact (F_neg_q.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))
        exact Finset.mem_filter.mpr ⟨hmem_F.1, by linarith [hEs_eq_rm, hrm_lt], hmem_F.2⟩
      have hg_eq : Finset.univ.image g_up = S_right_q :=
        Finset.eq_of_subset_of_card_le hg_sub (by
          rw [Finset.card_image_of_injective _ hg_sm.injective, Finset.card_univ,
            Fintype.card_fin, hright_eq_k₀])
      rw [← hg_eq] at hR
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hR
      have hrm_eq : g_up j = rightmostNegZero q_n (k₀ - j.1) := by
        rw [rightmostNegZero_def]; split_ifs with hcond_rm
        swap
        · exfalso; exact hcond_rm ⟨by omega, le_trans (Nat.sub_le k₀ j.1) hF_neg_q_card⟩
        have hidx_eq : F_neg_q.card - k₀ + j.1 =
            ((realZeroSet q_n).filter (fun x ↦ x < 0)).card - (k₀ - j.1) := by
          change F_neg_q.card - k₀ + j.1 = F_neg_q.card - (k₀ - j.1); omega
        exact congrArg (F_neg_q.orderEmbOfFin rfl) (Fin.ext hidx_eq)
      rw [hrm_eq]
      exact hsimp_rm_q (k₀ - j.1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · exact hsimp_q_pos x hP
  have hlead_qn' : 0 < (-1 : ℝ) ^ q_n.natDegree * q_n.leadingCoeff := by rwa [hdeg_qn]
  have hsign_q_x₀ := eval_sign_at_point_of_card_sub_one_lt (by omega : 1 ≤ q_n.natDegree)
    hlead_qn' hqx₀_ne hcard_sub hgt_q_simp
  rw [hdeg_qn, hgt_q_card] at hsign_q_x₀
  have hgt_pnm1_card : ((realZeroSet p_nm1).filter (fun y ↦ x₀ < y)).card =
      (k₀ - 1) + N_pos := by
    obtain ⟨_, h1, h2⟩ := hinter_mid
    set S_nm1 := {y ∈ realZeroSet p_nm1 | -1 < y ∧ y < 0}
    have hS_nm1_card' : S_nm1.card = M - 1 := hS_nm1_card
    let g_mid : Fin (k₀ - 1) → ℝ := fun j ↦
      (S_nm1.orderEmbOfFin rfl) ⟨s₀ - 1 + j.1, by rw [hS_nm1_card']; omega⟩
    have hg_mid_sm : StrictMono g_mid := fun a b hab ↦
      (S_nm1.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
    let S_mid_gt := Finset.univ.image g_mid
    let S_pos_nm1 := (realZeroSet p_nm1).filter (fun y ↦ 0 < y)
    have hpart_pnm1 : (realZeroSet p_nm1).filter (fun y ↦ x₀ < y) = S_mid_gt ∪ S_pos_nm1 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_union, S_mid_gt, Finset.mem_image,
        Finset.mem_univ, true_and, S_pos_nm1]
      refine ⟨fun ⟨hy, hgt⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hy_ne0 : y ≠ 0 := fun h0 ↦
          hp_nm1_0 (h0 ▸ (mem_realZeroSet_iff hsimp_nm1.1).mp hy)
        rcases lt_or_gt_of_ne hy_ne0 with hy0 | hy0
        · left
          have hy_S : y ∈ S_nm1 :=
            Finset.mem_filter.mpr ⟨hy, by linarith [hx₀_mem_p.2.1], hy0⟩
          have hy_range : y ∈ Set.range (S_nm1.orderEmbOfFin rfl) := by
            rw [range_orderEmbOfFin]; exact hy_S
          obtain ⟨j, hj⟩ := hy_range
          have hj_ge : s₀ - 1 ≤ j.1 := by
            by_contra hlt_j; push Not at hlt_j
            have hle := (S_nm1.orderEmbOfFin rfl).monotone
              (show j ≤ ⟨s₀ - 2, by rw [hS_nm1_card']; omega⟩ from Fin.mk_le_mk.mpr (by omega))
            have hlt2 : (S_nm1.orderEmbOfFin rfl) ⟨s₀ - 2, by rw [hS_nm1_card']; omega⟩ < x₀ := by
              have := h2 ⟨s₀ - 2, by rw [hS_mid_card']; omega⟩
              simpa [x₀, E, S_mid_p, S_nm1, show s₀ - 2 + 1 = s₀ - 1 by omega] using this
            linarith [hj]
          have hj_lt : j.1 - (s₀ - 1) < k₀ - 1 := by
            have hj_b : j.1 < M - 1 := hS_nm1_card' ▸ j.2
            omega
          refine ⟨⟨j.1 - (s₀ - 1), hj_lt⟩, ?_⟩
          exact (congrArg (S_nm1.orderEmbOfFin rfl) (Fin.ext (by dsimp; omega))).trans hj
        · right; exact ⟨hy, hy0⟩
      · rcases h with ⟨j, rfl⟩ | ⟨hy, hy0⟩
        · have hj_pos := j.2
          have hmem_S := Finset.mem_filter.mp
            (orderEmbOfFin_mem S_nm1 rfl ⟨s₀ - 1 + j.1, by rw [hS_nm1_card']; omega⟩)
          have hlt1 : x₀ < (S_nm1.orderEmbOfFin rfl) ⟨s₀ - 1, by rw [hS_nm1_card']; omega⟩ := by
            simpa [x₀, E, S_mid_p, S_nm1] using h1 ⟨s₀ - 1, by rw [hS_nm1_card']; omega⟩
          have hle := (S_nm1.orderEmbOfFin rfl).monotone
            (show (⟨s₀ - 1, by rw [hS_nm1_card']; omega⟩ : Fin S_nm1.card) ≤
                ⟨s₀ - 1 + j.1, by rw [hS_nm1_card']; omega⟩ from
              Fin.mk_le_mk.mpr (Nat.le_add_right _ _))
          exact ⟨hmem_S.1, by linarith⟩
        · exact ⟨hy, by linarith [hx₀_mem_p.2.2]⟩
    have hdisj_pnm1 : Disjoint S_mid_gt S_pos_nm1 :=
      Finset.disjoint_left.mpr fun y h1 h2 ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
        have hmem_S := Finset.mem_filter.mp
          (orderEmbOfFin_mem S_nm1 rfl ⟨s₀ - 1 + j.1, by rw [hS_nm1_card']; omega⟩)
        linarith [hmem_S.2.2, (Finset.mem_filter.mp h2).2]
    have hcard_mid_gt : S_mid_gt.card = k₀ - 1 := by
      rw [Finset.card_image_of_injective _ hg_mid_sm.injective, Finset.card_univ, Fintype.card_fin]
    rw [hpart_pnm1, Finset.card_union_of_disjoint hdisj_pnm1, hcard_mid_gt, hpos_nm1]
  have hlead_pnm1' : 0 < (-1 : ℝ) ^ p_nm1.natDegree * p_nm1.leadingCoeff := by rwa [hp_nm1_deg]
  have hsign_pnm1_x₀ := eval_sign_at_point_of_allRealSimpleZeros hsimp_nm1
    hlead_pnm1' hp_nm1_x₀_ne
  rw [hp_nm1_deg, hgt_pnm1_card] at hsign_pnm1_x₀
  have hexp_succ : n - (k₀ + (N_pos - 1)) = ((n - 1) - ((k₀ - 1) + N_pos)) + 1 := by omega
  rw [hexp_succ, pow_succ'] at hsign_q_x₀
  have hprod_pos : ((-1 : ℝ) * (-1 : ℝ) ^ ((n - 1) - ((k₀ - 1) + N_pos)) * q_n.eval x₀) *
      ((-1 : ℝ) ^ ((n - 1) - ((k₀ - 1) + N_pos)) * p_nm1.eval x₀) > 0 :=
    mul_pos hsign_q_x₀ hsign_pnm1_x₀
  have hsq_one : (-1 : ℝ) ^ ((n - 1) - ((k₀ - 1) + N_pos)) *
      (-1 : ℝ) ^ ((n - 1) - ((k₀ - 1) + N_pos)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hid_contra : ((-1 : ℝ) * (-1 : ℝ) ^ ((n - 1) - ((k₀ - 1) + N_pos)) * q_n.eval x₀) *
      ((-1 : ℝ) ^ ((n - 1) - ((k₀ - 1) + N_pos)) * p_nm1.eval x₀) =
      -(q_n.eval x₀ * p_nm1.eval x₀) := by
    linear_combination -(q_n.eval x₀ * p_nm1.eval x₀) * hsq_one
  rw [hid_contra, hqx₀_eq] at hprod_pos
  have hsq_pos : 0 ≤ φ_last * p_nm1.eval x₀ ^ 2 := by positivity
  nlinarith

private lemma rightmostNegZero_asymp_lt {v u : ℝ} (h : |v| + u < 0)
    (γK γK1 : ℕ → ℝ) (hγK0 : γK 0 = 1) (hγK10 : γK1 0 = 1) {K k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hPK : ∀ l : ℕ, (charPoly γK K).eval (u + v - 2 * (l : ℝ)) ≠ 0)
    (hPK1 : ∀ l : ℕ, (charPoly γK1 (K + 1)).eval (u + v - 2 * (l : ℝ)) ≠ 0)
    (hglt : posNonFlipEnum v u (charPoly γK1 (K + 1)) k₀ <
      posNonFlipEnum v u (charPoly γK K) k₀) :
    ∀ᶠ n : ℕ in Filter.atTop,
      rightmostNegZero (gkpLinComb v u γK K n) k₀ <
        rightmostNegZero (gkpLinComb v u γK1 (K + 1) n) k₀ := by
  have hu : u < 0 := by have := abs_nonneg v; linarith
  have huv_neg : u + v < 0 := by have := le_abs_self v; linarith
  set P := charPoly γK K
  set P_tilde := charPoly γK1 (K + 1)
  set g_P := posNonFlipEnum v u P k₀
  set g_Q := posNonFlipEnum v u P_tilde k₀
  have hgt_g : (g_Q : ℝ) < (g_P : ℝ) := Nat.cast_lt.mpr hglt
  have hlim_P := (tendsto_rightmostNegZero_gkpLinComb h hγK0 hPK hk₀).2
  have hlim_Q := (tendsto_rightmostNegZero_gkpLinComb h hγK10 hPK1 hk₀).2
  set C_P := (((g_P : ℝ) + 1) / (u - (g_P : ℝ))) *
    (P.eval (u + v - 2 * (g_P : ℝ)) / P.eval (u + v - 2 * (g_P : ℝ) - 2))
  set C_Q := (((g_Q : ℝ) + 1) / (u - (g_Q : ℝ))) *
    (P_tilde.eval (u + v - 2 * (g_Q : ℝ)) / P_tilde.eval (u + v - 2 * (g_Q : ℝ) - 2))
  set ρ_P := (u + v - 2 * (g_P : ℝ)) / (u + v - 2 * (g_P : ℝ) - 2)
  set ρ_Q := (u + v - 2 * (g_Q : ℝ)) / (u + v - 2 * (g_Q : ℝ) - 2)
  have hCP_neg : C_P < 0 := by
    have hnot := not_posFlipPred_posNonFlipEnum (v := v) (u := u) (P := P) hk₀
    rw [posFlipPred_def] at hnot
    change ¬ P.eval (u + v - 2 * (g_P : ℝ)) * P.eval (u + v - 2 * (g_P : ℝ) - 2) < 0 at hnot
    push Not at hnot
    have hne1 : P.eval (u + v - 2 * (g_P : ℝ)) ≠ 0 := hPK g_P
    have hne2 : P.eval (u + v - 2 * ((g_P + 1 : ℕ) : ℝ)) ≠ 0 := hPK (g_P + 1)
    have harg2 : u + v - 2 * ((g_P + 1 : ℕ) : ℝ) = u + v - 2 * (g_P : ℝ) - 2 := by
      push_cast; ring
    rw [harg2] at hne2
    have hpos_mul : 0 < P.eval (u + v - 2 * (g_P : ℝ)) *
        P.eval (u + v - 2 * (g_P : ℝ) - 2) :=
      lt_of_le_of_ne hnot (mul_ne_zero hne1 hne2).symm
    have hpos_div : 0 < P.eval (u + v - 2 * (g_P : ℝ)) / P.eval (u + v - 2 * (g_P : ℝ) - 2) := by
      rcases lt_or_gt_of_ne hne1 with h1 | h1
      · exact div_pos_of_neg_of_neg h1 (by nlinarith)
      · exact div_pos h1 (by nlinarith)
    have hneg_fac : ((g_P : ℝ) + 1) / (u - (g_P : ℝ)) < 0 :=
      div_neg_of_pos_of_neg (by positivity) (by linarith)
    exact mul_neg_of_neg_of_pos hneg_fac hpos_div
  have hCQ_neg : C_Q < 0 := by
    have hnot := not_posFlipPred_posNonFlipEnum (v := v) (u := u) (P := P_tilde) hk₀
    rw [posFlipPred_def] at hnot
    change ¬ P_tilde.eval (u + v - 2 * (g_Q : ℝ)) *
      P_tilde.eval (u + v - 2 * (g_Q : ℝ) - 2) < 0 at hnot
    push Not at hnot
    have hne1 : P_tilde.eval (u + v - 2 * (g_Q : ℝ)) ≠ 0 := hPK1 g_Q
    have hne2 : P_tilde.eval (u + v - 2 * ((g_Q + 1 : ℕ) : ℝ)) ≠ 0 := hPK1 (g_Q + 1)
    have harg2 : u + v - 2 * ((g_Q + 1 : ℕ) : ℝ) = u + v - 2 * (g_Q : ℝ) - 2 := by
      push_cast; ring
    rw [harg2] at hne2
    have hpos_mul : 0 < P_tilde.eval (u + v - 2 * (g_Q : ℝ)) *
        P_tilde.eval (u + v - 2 * (g_Q : ℝ) - 2) :=
      lt_of_le_of_ne hnot (mul_ne_zero hne1 hne2).symm
    have hpos_div : 0 < P_tilde.eval (u + v - 2 * (g_Q : ℝ)) /
        P_tilde.eval (u + v - 2 * (g_Q : ℝ) - 2) := by
      rcases lt_or_gt_of_ne hne1 with h1 | h1
      · exact div_pos_of_neg_of_neg h1 (by nlinarith)
      · exact div_pos h1 (by nlinarith)
    have hneg_fac : ((g_Q : ℝ) + 1) / (u - (g_Q : ℝ)) < 0 :=
      div_neg_of_pos_of_neg (by positivity) (by linarith)
    exact mul_neg_of_neg_of_pos hneg_fac hpos_div
  have hρP_pos : 0 < ρ_P := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hρQ_pos : 0 < ρ_Q := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hρQ_lt_ρP : ρ_Q < ρ_P := by
    dsimp only [ρ_Q, ρ_P]
    rw [← neg_div_neg_eq (u + v - 2 * (g_Q : ℝ)), ← neg_div_neg_eq (u + v - 2 * (g_P : ℝ)),
      div_lt_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) g_Q])
        (by linarith [Nat.cast_nonneg (α := ℝ) g_P])]
    nlinarith
  have hratio_lt1 : ρ_Q / ρ_P < 1 := (div_lt_one hρP_pos).mpr hρQ_lt_ρP
  have hpow_lim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρQ_pos.le hρP_pos.le)
    hratio_lt1
  rw [Metric.tendsto_nhds] at hlim_P hlim_Q hpow_lim
  set δ_ratio : ℝ := (-C_P) * ρ_P / (3 * (-C_Q))
  have hδ_pos : 0 < δ_ratio :=
    div_pos (mul_pos (neg_pos.mpr hCP_neg) hρP_pos) (mul_pos (by norm_num) (neg_pos.mpr hCQ_neg))
  have hP_ev := hlim_P (1 / 2) (by norm_num)
  have hQ_ev := hlim_Q (1 / 2) (by norm_num)
  have hpow_ev := (Filter.tendsto_sub_atTop_nat (K + 1)).eventually (hpow_lim δ_ratio hδ_pos)
  refine ((Filter.eventually_ge_atTop (K + 1)).and
    (hP_ev.and (hQ_ev.and hpow_ev))).mono fun n ⟨hn, hP_dist, hQ_dist, hpow_dist⟩ ↦ ?_
  rw [Real.dist_eq, abs_lt] at hP_dist hQ_dist hpow_dist
  have hdenP_neg : C_P * ρ_P ^ ((n : ℝ) - (K : ℝ)) < 0 :=
    mul_neg_of_neg_of_pos hCP_neg (Real.rpow_pos_of_pos hρP_pos _)
  have hdenQ_neg : C_Q * ρ_Q ^ ((n : ℝ) - ((K + 1 : ℕ) : ℝ)) < 0 :=
    mul_neg_of_neg_of_pos hCQ_neg (Real.rpow_pos_of_pos hρQ_pos _)
  have hP_ub : rightmostNegZero (gkpLinComb v u γK K n) k₀ <
      (1 / 2 : ℝ) * (C_P * ρ_P ^ (n - K)) := by
    have h1 : 1 / 2 < rightmostNegZero (gkpLinComb v u γK K n) k₀ /
        (C_P * ρ_P ^ ((n : ℝ) - (K : ℝ))) := by linarith [hP_dist.1]
    rw [lt_div_iff_of_neg hdenP_neg] at h1
    have hpow_nat_P : ρ_P ^ ((n : ℝ) - (K : ℝ)) = ρ_P ^ (n - K) := by
      rw [← Nat.cast_sub (by omega : K ≤ n), Real.rpow_natCast]
    rw [← hpow_nat_P]; linarith
  have hQ_lb : (3 / 2 : ℝ) * (C_Q * ρ_Q ^ (n - (K + 1))) <
      rightmostNegZero (gkpLinComb v u γK1 (K + 1) n) k₀ := by
    have h1 : rightmostNegZero (gkpLinComb v u γK1 (K + 1) n) k₀ /
        (C_Q * ρ_Q ^ ((n : ℝ) - ((K + 1 : ℕ) : ℝ))) < 3 / 2 := by linarith [hQ_dist.2]
    rw [div_lt_iff_of_neg hdenQ_neg] at h1
    have hpow_nat_Q : ρ_Q ^ ((n : ℝ) - ((K + 1 : ℕ) : ℝ)) = ρ_Q ^ (n - (K + 1)) := by
      rw [← Nat.cast_sub (by omega : K + 1 ≤ n), Real.rpow_natCast]
    rw [← hpow_nat_Q]; linarith
  have hpP_split : ρ_P ^ (n - K) = ρ_P * ρ_P ^ (n - (K + 1)) := by
    rw [← pow_succ', show n - (K + 1) + 1 = n - K by omega]
  have hpQ_eq : ρ_Q ^ (n - (K + 1)) =
      (ρ_Q / ρ_P) ^ (n - (K + 1)) * ρ_P ^ (n - (K + 1)) := by
    rw [← mul_pow, div_mul_cancel₀ _ hρP_pos.ne']
  have hmid_lt : (1 / 2 : ℝ) * (C_P * ρ_P ^ (n - K)) <
      (3 / 2 : ℝ) * (C_Q * ρ_Q ^ (n - (K + 1))) := by
    rw [hpP_split]
    have h1 : (ρ_Q / ρ_P) ^ (n - (K + 1)) * (-C_Q) < δ_ratio * (-C_Q) :=
      mul_lt_mul_of_pos_right (by linarith [hpow_dist.2]) (by linarith)
    have h2 : δ_ratio * (-C_Q) = (1 / 3 : ℝ) * ((-C_P) * ρ_P) := by
      dsimp only [δ_ratio]
      have hCQ_ne : C_Q ≠ 0 := hCQ_neg.ne
      field_simp [hCQ_ne]
    have h4 : -(C_Q * ρ_Q ^ (n - (K + 1))) <
        -(1 / 3 : ℝ) * (C_P * (ρ_P * ρ_P ^ (n - (K + 1)))) := by
      calc -(C_Q * ρ_Q ^ (n - (K + 1)))
          = ((-C_Q) * (ρ_Q / ρ_P) ^ (n - (K + 1))) * ρ_P ^ (n - (K + 1)) := by rw [hpQ_eq]; ring
        _ < (δ_ratio * (-C_Q)) * ρ_P ^ (n - (K + 1)) :=
            mul_lt_mul_of_pos_right (by linarith [h1]) (pow_pos hρP_pos _)
        _ = -(1 / 3 : ℝ) * (C_P * (ρ_P * ρ_P ^ (n - (K + 1)))) := by rw [h2]; ring
    linarith
  exact lt_trans hP_ub (lt_trans hmid_lt hQ_lb)

private lemma gkpLinComb_succ_step_case_flip {v u : ℝ} (h : |v| + u < 0) (K : ℕ) (θ : ℕ → ℝ)
    (hlast : θ (K + 1) < u + v)
    (hP_all : ∀ l : ℕ,
      (∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ i))).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      (∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ i))).eval (-u + v + 2 * (l : ℝ)) ≠ 0)
    (hIH : ∀ᶠ n : ℕ in Filter.atTop,
      AllRealSimpleZeros (gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K n))
    (hm₀_flip : posFlipPred v u (charPoly (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K)
      (Int.toNat ⌊(u + v + (-θ (K + 1))) / 2⌋)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      AllRealSimpleZeros
        (gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ (K + 1)) (K + 1) j) (K + 1) n) := by
  have huv_neg : u + v < 0 := by have := le_abs_self v; linarith
  let γK := fun j ↦ elemSymmSeq (truncNegSeq θ K) K j
  let γK1 := fun j ↦ elemSymmSeq (truncNegSeq θ (K + 1)) (K + 1) j
  let P := charPoly γK K
  let P_tilde := charPoly γK1 (K + 1)
  let φ_last : ℝ := -θ (K + 1)
  have hφ_gt : -u - v < φ_last := by dsimp only [φ_last]; linarith
  have hφ_pos : 0 < φ_last := by dsimp only [φ_last]; linarith
  have hP_tilde_eq : P_tilde = (X + C φ_last) * P := by
    dsimp only [P_tilde, P, γK1, γK, φ_last]
    rw [charPoly_eq_prod_elemSymmSeq θ (K + 1), charPoly_eq_prod_elemSymmSeq θ K,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ K + 1), mul_comm, sub_eq_add_neg, map_neg]
  have hP_tilde_ne : ∀ l : ℕ, ((X + C φ_last) * P).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      ((X + C φ_last) * P).eval (-u + v + 2 * (l : ℝ)) ≠ 0 := fun l ↦ by
    rw [← hP_tilde_eq]; dsimp only [P_tilde, γK1]; rw [charPoly_eq_prod_elemSymmSeq]
    exact hP_all l
  have hP_ne : ∀ l : ℕ, P.eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      P.eval (-u + v + 2 * (l : ℝ)) ≠ 0 := fun l ↦
    ⟨right_ne_zero_of_mul (by rw [← eval_mul]; exact (hP_tilde_ne l).1),
     right_ne_zero_of_mul (by rw [← eval_mul]; exact (hP_tilde_ne l).2)⟩
  have hγK0 : γK 0 = 1 := by simp [γK, elemSymmSeq_zero]
  have hγK10 : γK1 0 = 1 := by simp [γK1, elemSymmSeq_zero]
  set N_pos := posFlipCount v u P
  set N_neg := negFlipCount (-v) u P
  have hN_pos_pos : 1 ≤ N_pos := by
    dsimp only [N_pos]; rw [posFlipCount_def]
    exact Finset.card_pos.mpr ⟨_, mem_posFlipFinset_iff.mpr hm₀_flip⟩
  have hflips := posFlip_changes_at_m0 (v := v) (u := u) (φ_last := φ_last) h hφ_gt hP_tilde_ne
  dsimp only at hflips
  obtain ⟨_, _, hneg_cnt, _, _⟩ := hflips
  obtain ⟨hpos_cnt_raw, hk₀_lt⟩ := posNonFlipEnum_mul_linear_lt h hφ_gt hP_tilde_eq hP_tilde_ne
    hm₀_flip
  have hpos_cnt : posFlipCount v u P_tilde = N_pos - 1 := hpos_cnt_raw
  let m₀ := Int.toNat ⌊(u + v + φ_last) / 2⌋
  let k₀ : ℕ := m₀ + 1
  have hk₀1 : 1 ≤ k₀ := by omega
  have hrm_lt_ev := rightmostNegZero_asymp_lt h γK γK1 hγK0 hγK10 hk₀1
    (fun l ↦ (hP_ne l).1)
    (fun l ↦ by
      change P_tilde.eval (u + v - 2 * (l : ℝ)) ≠ 0
      rw [hP_tilde_eq]; exact (hP_tilde_ne l).1)
    hk₀_lt
  have hQ_all := (tendsto_rightmostNegZero_gkpLinComb h hγK10
    (fun l ↦ by
      change P_tilde.eval (u + v - 2 * (l : ℝ)) ≠ 0
      rw [hP_tilde_eq]; exact (hP_tilde_ne l).1) hk₀1).1
  have hcor_P := gkpLinComb_eventually_pos_and_lt_neg_one_zeros_simple h hγK0 hP_ne
  have hcor_Q := gkpLinComb_eventually_pos_and_lt_neg_one_zeros_simple h hγK10
    (fun l ↦ by
      change P_tilde.eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧ P_tilde.eval (-u + v + 2 * (l : ℝ)) ≠ 0
      rw [hP_tilde_eq]; exact hP_tilde_ne l)
  have hIH_m1 := (Filter.tendsto_sub_atTop_nat 1).eventually hIH
  have hcor_P_m1 := (Filter.tendsto_sub_atTop_nat 1).eventually hcor_P
  refine ((Filter.eventually_ge_atTop (K + N_pos + N_neg + k₀ + 4)).and
    (hIH.and (hIH_m1.and (hcor_P.and (hcor_P_m1.and
      (hcor_Q.and (hQ_all.and hrm_lt_ev))))))).mono ?_
  rintro n ⟨hn, hsimp_n, hsimp_nm1, hP_c, hPm1_c, hQ_c, ⟨_, hsimp_rm_q⟩, hrm_lt⟩
  change ((realZeroSet (gkpLinComb v u γK K n)).filter (fun x ↦ 0 < x)).card = N_pos ∧
    (∀ x ∈ (realZeroSet (gkpLinComb v u γK K n)).filter (fun x ↦ 0 < x),
      (gkpLinComb v u γK K n).rootMultiplicity x = 1) ∧
    ((realZeroSet (gkpLinComb v u γK K n)).filter (fun x ↦ x < -1)).card = N_neg ∧
    (∀ x ∈ (realZeroSet (gkpLinComb v u γK K n)).filter (fun x ↦ x < -1),
      (gkpLinComb v u γK K n).rootMultiplicity x = 1) at hP_c
  change ((realZeroSet (gkpLinComb v u γK K (n - 1))).filter (fun x ↦ 0 < x)).card = N_pos ∧
    (∀ x ∈ (realZeroSet (gkpLinComb v u γK K (n - 1))).filter (fun x ↦ 0 < x),
      (gkpLinComb v u γK K (n - 1)).rootMultiplicity x = 1) ∧
    ((realZeroSet (gkpLinComb v u γK K (n - 1))).filter (fun x ↦ x < -1)).card = N_neg ∧
    (∀ x ∈ (realZeroSet (gkpLinComb v u γK K (n - 1))).filter (fun x ↦ x < -1),
      (gkpLinComb v u γK K (n - 1)).rootMultiplicity x = 1) at hPm1_c
  change ((realZeroSet (gkpLinComb v u γK1 (K + 1) n)).filter (fun x ↦ 0 < x)).card =
      posFlipCount v u P_tilde ∧
    (∀ x ∈ (realZeroSet (gkpLinComb v u γK1 (K + 1) n)).filter (fun x ↦ 0 < x),
      (gkpLinComb v u γK1 (K + 1) n).rootMultiplicity x = 1) ∧
    ((realZeroSet (gkpLinComb v u γK1 (K + 1) n)).filter (fun x ↦ x < -1)).card =
      negFlipCount (-v) u P_tilde ∧
    (∀ x ∈ (realZeroSet (gkpLinComb v u γK1 (K + 1) n)).filter (fun x ↦ x < -1),
      (gkpLinComb v u γK1 (K + 1) n).rootMultiplicity x = 1) at hQ_c
  have hpos_n := hP_c.1
  have hneg_n := hP_c.2.2.1
  have hpos_nm1 := hPm1_c.1
  have hneg_nm1 := hPm1_c.2.2.1
  have hpos_q :
      ((realZeroSet (gkpLinComb v u γK1 (K + 1) n)).filter (fun x ↦ 0 < x)).card =
        N_pos - 1 := by
    rw [hQ_c.1, hpos_cnt]
  have hneg_q :
      ((realZeroSet (gkpLinComb v u γK1 (K + 1) n)).filter (fun x ↦ x < -1)).card = N_neg := by
    rw [hQ_c.2.2.1, hP_tilde_eq]; exact hneg_cnt
  have hsimp_q_pos := hQ_c.2.1
  set p_n := gkpLinComb v u γK K n
  set p_nm1 := gkpLinComb v u γK K (n - 1)
  set q_n := gkpLinComb v u γK1 (K + 1) n
  have hrel : q_n = p_n + C φ_last * p_nm1 := gkpLinComb_succ_eq_add_mul θ K v u n
  have hlead_qn : 0 < (-1 : ℝ) ^ n * q_n.leadingCoeff :=
    leadingCoeff_gkpLinComb_sign h hγK10 (by omega : K + 1 ≤ n)
  have hlead_pnm1 : 0 < (-1 : ℝ) ^ (n - 1) * p_nm1.leadingCoeff :=
    leadingCoeff_gkpLinComb_sign h hγK0 (by omega : K ≤ n - 1)
  have hdeg_qn : q_n.natDegree = n :=
    natDegree_gkpLinComb_of_abs_add_lt h (by norm_num [hγK10]) (by omega)
  have hP0_ne : P.eval (u + v) ≠ 0 := by simpa using (hP_ne 0).1
  have hPm1_ne : P.eval (-u + v) ≠ 0 := by simpa using (hP_ne 0).2
  have hreg := gkpLinComb_allRealSimpleZeros_and_regional_interlaces_of_le h γK
    (by omega : K ≤ n - 1) hP0_ne hPm1_ne hsimp_nm1 (le_refl (n - 1))
  obtain ⟨_, hinter_mid, _, _⟩ := hreg
  rw [show (n - 1) + 1 = n by omega] at hinter_mid
  have hp_n_deg : p_n.natDegree = n :=
    natDegree_gkpLinComb_of_abs_add_lt h (by norm_num [hγK0]) (by omega)
  have hp_nm1_deg : p_nm1.natDegree = n - 1 :=
    natDegree_gkpLinComb_of_abs_add_lt h (by norm_num [hγK0]) (by omega)
  have hpn0_ne : p_n.eval 0 ≠ 0 := eval_zero_gkpLinComb_ne_zero h γK (by omega) hP0_ne
  have hp_nm1_0 : p_nm1.eval 0 ≠ 0 := eval_zero_gkpLinComb_ne_zero h γK (by omega) hP0_ne
  have hpnm1_ne : p_n.eval (-1) ≠ 0 := eval_neg_one_gkpLinComb_ne_zero h γK (by omega) hPm1_ne
  have hp_nm1_m1 : p_nm1.eval (-1) ≠ 0 := eval_neg_one_gkpLinComb_ne_zero h γK (by omega) hPm1_ne
  set S_mid_p := {x ∈ realZeroSet p_n | -1 < x ∧ x < 0}
  have hS_mid_card : S_mid_p.card = n - N_pos - N_neg := by
    rw [card_filter_Ioo_neg_one_zero hsimp_n hpn0_ne hpnm1_ne, hp_n_deg, hpos_n, hneg_n]
  set M : ℕ := n - N_pos - N_neg
  have hM_def : M = n - N_pos - N_neg := rfl
  have hk₀_def : k₀ = m₀ + 1 := rfl
  have hM_ge : k₀ + 2 ≤ M := by omega
  have hS_nm1_card : {y ∈ realZeroSet p_nm1 | -1 < y ∧ y < 0}.card = M - 1 := by
    rw [card_filter_Ioo_neg_one_zero hsimp_nm1 hp_nm1_0 hp_nm1_m1, hp_nm1_deg, hpos_nm1, hneg_nm1]
    omega
  set E := S_mid_p.orderEmbOfFin rfl
  set s₀ : ℕ := M - m₀
  have hs₀_def : s₀ = M - m₀ := rfl
  have hs₀_ge : 3 ≤ s₀ := by omega
  have hs₀_le_card : s₀ ≤ S_mid_p.card := by rw [hS_mid_card]; omega
  have hlower := lower_bound_zeros_in_Ioo_of_interlaces
    (fun hq0 ↦ by simp [hq0] at hdeg_qn; omega)
    hsimp_n hsimp_nm1 hφ_pos hrel hinter_mid (by omega : 1 ≤ s₀) hs₀_le_card
  dsimp only at hlower
  have hneg_eq_p : (realZeroSet p_n).filter (fun x ↦ x < 0) =
      (realZeroSet p_n).filter (fun x ↦ x < -1) ∪ S_mid_p := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union, S_mid_p]
    refine ⟨fun ⟨hx, hx0⟩ ↦ ?_, fun h ↦ by rcases h with ⟨hx, h1⟩ | ⟨hx, _, h0⟩ <;>
      exact ⟨hx, by linarith⟩⟩
    have hne_m1 : x ≠ -1 := fun h ↦ hpnm1_ne (h ▸ (mem_realZeroSet_iff hsimp_n.1).mp hx)
    rcases lt_or_gt_of_ne hne_m1 with h1 | h1
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, h1, hx0⟩
  have hdisj_p : Disjoint ((realZeroSet p_n).filter (fun x ↦ x < -1)) S_mid_p :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]
  have hneg_card_p : ((realZeroSet p_n).filter (fun x ↦ x < 0)).card = N_neg + M := by
    rw [hneg_eq_p, Finset.card_union_of_disjoint hdisj_p, hneg_n, hS_mid_card]
  have hEs_idx : s₀ - 1 < S_mid_p.card := by rw [hS_mid_card]; omega
  have hEs_eq_rm : E ⟨s₀ - 1, hEs_idx⟩ = rightmostNegZero p_n k₀ := by
    rw [rightmostNegZero_def]; split_ifs with hcond_rm
    swap
    · exfalso; exact hcond_rm ⟨hk₀1, by rw [hneg_card_p]; omega⟩
    set F_neg := (realZeroSet p_n).filter (fun x ↦ x < 0)
    have hF_neg_card : F_neg.card = N_neg + M := hneg_card_p
    have hEs_in : E ⟨s₀ - 1, hEs_idx⟩ ∈ F_neg := by
      rw [hneg_eq_p]; exact Finset.mem_union_right _ (orderEmbOfFin_mem S_mid_p rfl _)
    have hEs_range : E ⟨s₀ - 1, hEs_idx⟩ ∈ Set.range (F_neg.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]; exact hEs_in
    obtain ⟨idx, hidx⟩ := hEs_range
    have hidx_eq : idx.1 = F_neg.card - k₀ := by
      refine le_antisymm ?_ ?_
      · by_contra hgt_i; push Not at hgt_i
        let g_up : Fin k₀ → ℝ := fun j ↦ E ⟨s₀ - 1 + j.1, by rw [hS_mid_card]; omega⟩
        have hg_sm : StrictMono g_up := fun a b hab ↦
          E.strictMono (Fin.mk_lt_mk.mpr (by omega))
        let g_tgt : Fin (F_neg.card - idx.1) → ℝ := fun t ↦
          F_neg.orderEmbOfFin rfl ⟨idx.1 + t.1, by omega⟩
        have hg_sub : Finset.univ.image g_up ⊆ Finset.univ.image g_tgt := by
          intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          have hx_F : g_up j ∈ F_neg := by
            rw [hneg_eq_p]; exact Finset.mem_union_right _ (orderEmbOfFin_mem S_mid_p rfl _)
          have hx_range : g_up j ∈ Set.range (F_neg.orderEmbOfFin rfl) := by
            rw [range_orderEmbOfFin]; exact hx_F
          obtain ⟨i, hi⟩ := hx_range
          have hge_Es : E ⟨s₀ - 1, hEs_idx⟩ ≤ g_up j :=
            E.monotone (Fin.mk_le_mk.mpr (by omega))
          rw [← hidx, ← hi] at hge_Es
          have hi_ge : idx.1 ≤ i.1 :=
            Fin.mk_le_mk.mp ((F_neg.orderEmbOfFin rfl).le_iff_le.mp hge_Es)
          have hi_lt : i.1 - idx.1 < F_neg.card - idx.1 := by have := i.2; omega
          refine Finset.mem_image.mpr ⟨⟨i.1 - idx.1, hi_lt⟩, Finset.mem_univ _, ?_⟩
          exact (congrArg (F_neg.orderEmbOfFin rfl) (Fin.ext (by dsimp; omega))).trans hi
        have hcard_le := Finset.card_le_card hg_sub
        rw [Finset.card_image_of_injective _ hg_sm.injective, Finset.card_univ, Fintype.card_fin]
          at hcard_le
        have hcard_r : (Finset.univ.image g_tgt).card ≤ F_neg.card - idx.1 :=
          Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
        have : idx.1 < F_neg.card := idx.2
        omega
      · by_contra hlt_i; push Not at hlt_i
        let g_up : Fin (F_neg.card - idx.1) → ℝ := fun j ↦
          F_neg.orderEmbOfFin rfl ⟨idx.1 + j.1, by omega⟩
        have hg_sm : StrictMono g_up := fun a b hab ↦
          (F_neg.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
        let g_tgt : Fin k₀ → ℝ := fun t ↦ E ⟨s₀ - 1 + t.1, by rw [hS_mid_card]; omega⟩
        have hg_sub : Finset.univ.image g_up ⊆ Finset.univ.image g_tgt := by
          intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          have hmem_F := Finset.mem_filter.mp
            (orderEmbOfFin_mem F_neg rfl ⟨idx.1 + j.1, by omega⟩)
          have hge_Es : E ⟨s₀ - 1, hEs_idx⟩ ≤ g_up j := by
            rw [← hidx]; exact (F_neg.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))
          have hEs_gt : -1 < E ⟨s₀ - 1, hEs_idx⟩ :=
            (Finset.mem_filter.mp (orderEmbOfFin_mem S_mid_p rfl ⟨s₀ - 1, hEs_idx⟩)).2.1
          have hx_S : g_up j ∈ S_mid_p :=
            Finset.mem_filter.mpr ⟨hmem_F.1, by linarith, hmem_F.2⟩
          have hx_range : g_up j ∈ Set.range E := by rw [range_orderEmbOfFin]; exact hx_S
          obtain ⟨i, hi⟩ := hx_range
          have hi_ge : s₀ - 1 ≤ i.1 := by
            rw [← hi] at hge_Es; exact Fin.mk_le_mk.mp (E.le_iff_le.mp hge_Es)
          have hi_lt : i.1 - (s₀ - 1) < k₀ := by
            have hi_b : i.1 < M := hS_mid_card ▸ i.2
            omega
          refine Finset.mem_image.mpr ⟨⟨i.1 - (s₀ - 1), hi_lt⟩, Finset.mem_univ _, ?_⟩
          exact (congrArg E (Fin.ext (by dsimp; omega))).trans hi
        have hcard_le := Finset.card_le_card hg_sub
        rw [Finset.card_image_of_injective _ hg_sm.injective, Finset.card_univ, Fintype.card_fin]
          at hcard_le
        have hcard_r : (Finset.univ.image g_tgt).card ≤ k₀ :=
          Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
        omega
    rw [← hidx]; exact congrArg (F_neg.orderEmbOfFin rfl) (Fin.ext hidx_eq)
  set S_left_q := {z ∈ realZeroSet q_n | -1 < z ∧ z < E ⟨s₀ - 1, hEs_idx⟩}
  set S_right_q := {z ∈ realZeroSet q_n | E ⟨s₀ - 1, hEs_idx⟩ < z ∧ z < 0}
  set S_neg_q := (realZeroSet q_n).filter (fun x ↦ x < -1)
  set S_pos_q := (realZeroSet q_n).filter (fun x ↦ 0 < x)
  have hlower_card : s₀ - 1 ≤ S_left_q.card := hlower.2
  have hk₀_le_q : k₀ ≤ ((realZeroSet q_n).filter (fun x ↦ x < 0)).card := by
    have hE_lt : E ⟨s₀ - 1, hEs_idx⟩ < 0 :=
      (Finset.mem_filter.mp (orderEmbOfFin_mem S_mid_p rfl ⟨s₀ - 1, hEs_idx⟩)).2.2
    have hsub : S_neg_q ∪ S_left_q ⊆ (realZeroSet q_n).filter (fun x ↦ x < 0) := by
      intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
      · exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp h1).1, by linarith [(Finset.mem_filter.mp h1).2]⟩
      · exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp h2).1, lt_trans (Finset.mem_filter.mp h2).2.2 hE_lt⟩
    have hdisj : Disjoint S_neg_q S_left_q := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hneg_q] at hle
    omega
  have hright_card : k₀ ≤ S_right_q.card := by
    set F_neg_q := (realZeroSet q_n).filter (fun x ↦ x < 0)
    have hF_neg_q_card : k₀ ≤ F_neg_q.card := hk₀_le_q
    let g_up : Fin k₀ → ℝ := fun j ↦
      F_neg_q.orderEmbOfFin rfl ⟨F_neg_q.card - k₀ + j.1, by omega⟩
    have hg_sm : StrictMono g_up := fun a b hab ↦
      (F_neg_q.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hg_sub : Finset.univ.image g_up ⊆ S_right_q := by
      intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      have hj_idx : F_neg_q.card - k₀ + j.1 < F_neg_q.card := by omega
      have hmem_F := Finset.mem_filter.mp (orderEmbOfFin_mem F_neg_q rfl ⟨_, hj_idx⟩)
      have hge_rm : rightmostNegZero q_n k₀ ≤ g_up j := by
        rw [rightmostNegZero_def]; split_ifs with hcond_rm
        swap
        · exfalso; exact hcond_rm ⟨hk₀1, hF_neg_q_card⟩
        change F_neg_q.orderEmbOfFin rfl ⟨F_neg_q.card - k₀, by omega⟩ ≤
          F_neg_q.orderEmbOfFin rfl ⟨F_neg_q.card - k₀ + j.1, hj_idx⟩
        exact (F_neg_q.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))
      exact Finset.mem_filter.mpr ⟨hmem_F.1, by linarith [hEs_eq_rm, hrm_lt], hmem_F.2⟩
    calc k₀ = (Finset.univ.image g_up).card := by
          rw [Finset.card_image_of_injective _ hg_sm.injective, Finset.card_univ, Fintype.card_fin]
      _ ≤ S_right_q.card := Finset.card_le_card hg_sub
  have hdisj_12 : Disjoint S_neg_q (S_left_q ∪ (S_right_q ∪ S_pos_q)) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      have hx1 := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with hL | h3
      · linarith [(Finset.mem_filter.mp hL).2.1]
      · rcases Finset.mem_union.mp h3 with hR | hP
        · have hEs_gt : -1 < E ⟨s₀ - 1, hEs_idx⟩ :=
            (Finset.mem_filter.mp (orderEmbOfFin_mem S_mid_p rfl ⟨s₀ - 1, hEs_idx⟩)).2.1
          linarith [(Finset.mem_filter.mp hR).2.1]
        · linarith [(Finset.mem_filter.mp hP).2]
  have hdisj_23 : Disjoint S_left_q (S_right_q ∪ S_pos_q) :=
    Finset.disjoint_left.mpr fun x hL h3 ↦ by
      have hxL := (Finset.mem_filter.mp hL).2.2
      rcases Finset.mem_union.mp h3 with hR | hP
      · linarith [(Finset.mem_filter.mp hR).2.1]
      · have hEs_lt0 : E ⟨s₀ - 1, hEs_idx⟩ < 0 :=
          (Finset.mem_filter.mp (orderEmbOfFin_mem S_mid_p rfl ⟨s₀ - 1, hEs_idx⟩)).2.2
        linarith [(Finset.mem_filter.mp hP).2]
  have hdisj_34 : Disjoint S_right_q S_pos_q :=
    Finset.disjoint_left.mpr fun x hR hP ↦ by
      linarith [(Finset.mem_filter.mp hR).2.2, (Finset.mem_filter.mp hP).2]
  have hsub_tot : S_neg_q ∪ (S_left_q ∪ (S_right_q ∪ S_pos_q)) ⊆ realZeroSet q_n := by
    intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · rcases Finset.mem_union.mp h2 with hL | h3
      · exact (Finset.mem_filter.mp hL).1
      · rcases Finset.mem_union.mp h3 with hR | hP
        · exact (Finset.mem_filter.mp hR).1
        · exact (Finset.mem_filter.mp hP).1
  have hcard_ge_nm1 : n - 1 ≤ (realZeroSet q_n).card := by
    have hle := Finset.card_le_card hsub_tot
    rw [Finset.card_union_of_disjoint hdisj_12, Finset.card_union_of_disjoint hdisj_23,
      Finset.card_union_of_disjoint hdisj_34, hneg_q, hpos_q] at hle
    omega
  have hcard_le_n : (realZeroSet q_n).card ≤ n := by
    rw [realZeroSet_def, ← hdeg_qn]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  rcases Nat.eq_or_lt_of_le hcard_ge_nm1 with hcard_eq_nm1 | hcard_gt_nm1
  · exact False.elim (gkpLinComb_succ_step_card_sub_one_contra hφ_pos hrel hlead_qn hlead_pnm1
      hdeg_qn hp_nm1_deg hsimp_n hsimp_nm1 hp_nm1_0 hpos_nm1 hpos_q hneg_q hinter_mid hS_mid_card
      hS_nm1_card hN_pos_pos rfl hk₀1 hM_ge rfl hEs_eq_rm hrm_lt hk₀_le_q hsimp_rm_q hsimp_q_pos
      hlower.2 hcard_eq_nm1.symm)
  · have hq_ne : q_n ≠ 0 := fun hq0 ↦ by rw [hq0, natDegree_zero] at hdeg_qn; omega
    have hcard_eq : (realZeroSet q_n).card = q_n.natDegree := by omega
    exact allRealSimpleZeros_iff_card_eq_natDegree.mpr ⟨hq_ne, hcard_eq⟩

private lemma gkpLinComb_succ_step_case_no_flip {v u : ℝ} (h : |v| + u < 0) (K : ℕ) (θ : ℕ → ℝ)
    (hlast : θ (K + 1) < u + v)
    (hP_all : ∀ l : ℕ,
      (∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ i))).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      (∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ i))).eval (-u + v + 2 * (l : ℝ)) ≠ 0)
    (hIH : ∀ᶠ n : ℕ in Filter.atTop,
      AllRealSimpleZeros (gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K n))
    (hnot_flip : ¬ posFlipPred v u (charPoly (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K)
      (Int.toNat ⌊(u + v + (-θ (K + 1))) / 2⌋)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      AllRealSimpleZeros
        (gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ (K + 1)) (K + 1) j) (K + 1) n) := by
  let γK := fun j ↦ elemSymmSeq (truncNegSeq θ K) K j
  let γK1 := fun j ↦ elemSymmSeq (truncNegSeq θ (K + 1)) (K + 1) j
  let P := charPoly γK K
  let P_tilde := charPoly γK1 (K + 1)
  let φ_last : ℝ := -θ (K + 1)
  have hφ_gt : -u - v < φ_last := by dsimp only [φ_last]; linarith
  have hφ_pos : 0 < φ_last := by have := le_abs_self v; dsimp only [φ_last]; linarith
  have hP_tilde_eq : P_tilde = (X + C φ_last) * P := by
    dsimp only [P_tilde, P, γK1, γK, φ_last]
    rw [charPoly_eq_prod_elemSymmSeq θ (K + 1), charPoly_eq_prod_elemSymmSeq θ K,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ K + 1), mul_comm, sub_eq_add_neg, map_neg]
  have hP_tilde_ne : ∀ l : ℕ, ((X + C φ_last) * P).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      ((X + C φ_last) * P).eval (-u + v + 2 * (l : ℝ)) ≠ 0 := fun l ↦ by
    rw [← hP_tilde_eq]; dsimp only [P_tilde, γK1]; rw [charPoly_eq_prod_elemSymmSeq]
    exact hP_all l
  have hP_ne : ∀ l : ℕ, P.eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      P.eval (-u + v + 2 * (l : ℝ)) ≠ 0 := fun l ↦
    ⟨right_ne_zero_of_mul (by rw [← eval_mul]; exact (hP_tilde_ne l).1),
     right_ne_zero_of_mul (by rw [← eval_mul]; exact (hP_tilde_ne l).2)⟩
  have hγK0 : γK 0 = 1 := by simp [γK, elemSymmSeq_zero]
  have hγK10 : γK1 0 = 1 := by simp [γK1, elemSymmSeq_zero]
  set N_pos := posFlipCount v u P
  set N_neg := negFlipCount (-v) u P
  have hcor_P := gkpLinComb_eventually_pos_and_lt_neg_one_zeros_simple h hγK0 hP_ne
  have hcor_Q := gkpLinComb_eventually_pos_and_lt_neg_one_zeros_simple h hγK10
    (fun l ↦ by
      change P_tilde.eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧ P_tilde.eval (-u + v + 2 * (l : ℝ)) ≠ 0
      rw [hP_tilde_eq]; exact hP_tilde_ne l)
  have hflips := posFlip_changes_at_m0 (v := v) (u := u) (φ_last := φ_last) h hφ_gt hP_tilde_ne
  dsimp only at hflips
  obtain ⟨_, _, hneg_cnt, hcase1, _⟩ := hflips
  have hpos_cnt : posFlipCount v u ((X + C φ_last) * P) = posFlipCount v u P + 1 :=
    hcase1 hnot_flip
  have hIH_m1 := (Filter.tendsto_sub_atTop_nat 1).eventually hIH
  refine ((Filter.eventually_ge_atTop (K + N_pos + N_neg + 4)).and
    (hIH.and (hIH_m1.and (hcor_P.and hcor_Q)))).mono ?_
  rintro n ⟨hn, hsimp_n, hsimp_nm1, hP_c, hQ_c⟩
  change ((realZeroSet (gkpLinComb v u γK K n)).filter (fun x ↦ 0 < x)).card = N_pos ∧
    (∀ x ∈ (realZeroSet (gkpLinComb v u γK K n)).filter (fun x ↦ 0 < x),
      (gkpLinComb v u γK K n).rootMultiplicity x = 1) ∧
    ((realZeroSet (gkpLinComb v u γK K n)).filter (fun x ↦ x < -1)).card = N_neg ∧
    (∀ x ∈ (realZeroSet (gkpLinComb v u γK K n)).filter (fun x ↦ x < -1),
      (gkpLinComb v u γK K n).rootMultiplicity x = 1) at hP_c
  change ((realZeroSet (gkpLinComb v u γK1 (K + 1) n)).filter (fun x ↦ 0 < x)).card =
      posFlipCount v u P_tilde ∧
    (∀ x ∈ (realZeroSet (gkpLinComb v u γK1 (K + 1) n)).filter (fun x ↦ 0 < x),
      (gkpLinComb v u γK1 (K + 1) n).rootMultiplicity x = 1) ∧
    ((realZeroSet (gkpLinComb v u γK1 (K + 1) n)).filter (fun x ↦ x < -1)).card =
      negFlipCount (-v) u P_tilde ∧
    (∀ x ∈ (realZeroSet (gkpLinComb v u γK1 (K + 1) n)).filter (fun x ↦ x < -1),
      (gkpLinComb v u γK1 (K + 1) n).rootMultiplicity x = 1) at hQ_c
  have hpos_n := hP_c.1
  have hneg_n := hP_c.2.2.1
  have hpos_q :
      ((realZeroSet (gkpLinComb v u γK1 (K + 1) n)).filter (fun x ↦ 0 < x)).card =
        N_pos + 1 := by
    rw [hQ_c.1, hP_tilde_eq, hpos_cnt]
  have hneg_q :
      ((realZeroSet (gkpLinComb v u γK1 (K + 1) n)).filter (fun x ↦ x < -1)).card = N_neg := by
    rw [hQ_c.2.2.1, hP_tilde_eq]; exact hneg_cnt
  set p_n := gkpLinComb v u γK K n
  set p_nm1 := gkpLinComb v u γK K (n - 1)
  set q_n := gkpLinComb v u γK1 (K + 1) n
  have hrel : q_n = p_n + C φ_last * p_nm1 := gkpLinComb_succ_eq_add_mul θ K v u n
  have hdeg_qn : q_n.natDegree = n :=
    natDegree_gkpLinComb_of_abs_add_lt h (by norm_num [hγK10]) (by omega)
  have hP0_ne : P.eval (u + v) ≠ 0 := by simpa using (hP_ne 0).1
  have hPm1_ne : P.eval (-u + v) ≠ 0 := by simpa using (hP_ne 0).2
  have hreg := gkpLinComb_allRealSimpleZeros_and_regional_interlaces_of_le h γK
    (by omega : K ≤ n - 1) hP0_ne hPm1_ne hsimp_nm1 (le_refl (n - 1))
  obtain ⟨_, hinter_mid, _, _⟩ := hreg
  rw [show (n - 1) + 1 = n by omega] at hinter_mid
  have hp_n_deg : p_n.natDegree = n :=
    natDegree_gkpLinComb_of_abs_add_lt h (by norm_num [hγK0]) (by omega)
  have hpn0_ne : p_n.eval 0 ≠ 0 := eval_zero_gkpLinComb_ne_zero h γK (by omega) hP0_ne
  have hpnm1_ne : p_n.eval (-1) ≠ 0 := eval_neg_one_gkpLinComb_ne_zero h γK (by omega) hPm1_ne
  set S_mid_p := {x ∈ realZeroSet p_n | -1 < x ∧ x < 0}
  have hS_mid_card : S_mid_p.card = n - N_pos - N_neg := by
    rw [card_filter_Ioo_neg_one_zero hsimp_n hpn0_ne hpnm1_ne, hp_n_deg, hpos_n, hneg_n]
  set M : ℕ := n - N_pos - N_neg
  have hM_def : M = n - N_pos - N_neg := rfl
  have hM1 : 1 ≤ M := by omega
  set E := S_mid_p.orderEmbOfFin rfl
  have hM_le_card : M ≤ S_mid_p.card := by rw [hS_mid_card]
  have hq_ne : q_n ≠ 0 := fun hq0 ↦ by rw [hq0, natDegree_zero] at hdeg_qn; omega
  have hlower := lower_bound_zeros_in_Ioo_of_interlaces hq_ne
    hsimp_n hsimp_nm1 hφ_pos hrel hinter_mid hM1 hM_le_card
  dsimp only at hlower
  have hE_idx : M - 1 < S_mid_p.card := by rw [hS_mid_card]; omega
  set S_mid_q := {z ∈ realZeroSet q_n | -1 < z ∧ z < E ⟨M - 1, hE_idx⟩}
  set S_neg_q := (realZeroSet q_n).filter (fun x ↦ x < -1)
  set S_pos_q := (realZeroSet q_n).filter (fun x ↦ 0 < x)
  have hlower2 : M - 1 ≤ S_mid_q.card := hlower.2
  have hdisj1 : Disjoint S_neg_q (S_mid_q ∪ S_pos_q) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rcases Finset.mem_union.mp h2 with hM | hP
      · linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp hM).2.1]
      · linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp hP).2]
  have hdisj2 : Disjoint S_mid_q S_pos_q :=
    Finset.disjoint_left.mpr fun x hM hP ↦ by
      have hE_lt : E ⟨M - 1, hE_idx⟩ < 0 :=
        (Finset.mem_filter.mp (orderEmbOfFin_mem S_mid_p rfl ⟨M - 1, hE_idx⟩)).2.2
      linarith [(Finset.mem_filter.mp hM).2.2, (Finset.mem_filter.mp hP).2]
  have hsub : S_neg_q ∪ (S_mid_q ∪ S_pos_q) ⊆ realZeroSet q_n := by
    intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · rcases Finset.mem_union.mp h2 with hM | hP
      · exact (Finset.mem_filter.mp hM).1
      · exact (Finset.mem_filter.mp hP).1
  have hcard_ge_n : n ≤ (realZeroSet q_n).card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      hneg_q, hpos_q] at hle
    omega
  have hcard_le_n : (realZeroSet q_n).card ≤ n := by
    rw [realZeroSet_def, ← hdeg_qn]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have hcard_eq : (realZeroSet q_n).card = q_n.natDegree := by omega
  exact allRealSimpleZeros_iff_card_eq_natDegree.mpr ⟨hq_ne, hcard_eq⟩

private lemma gkpLinComb_succ_step_of_last_lt_add {v u : ℝ} (h : |v| + u < 0) (K : ℕ)
    (θ : ℕ → ℝ) (hlast : θ (K + 1) < u + v)
    (hP_all : ∀ l : ℕ,
      (∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ i))).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      (∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ i))).eval (-u + v + 2 * (l : ℝ)) ≠ 0)
    (hIH : ∀ᶠ n : ℕ in Filter.atTop,
      AllRealSimpleZeros (gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K n)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      AllRealSimpleZeros
        (gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ (K + 1)) (K + 1) j) (K + 1) n) := by
  by_cases hm₀_flip :
      posFlipPred v u (charPoly (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K)
        (Int.toNat ⌊(u + v + (-θ (K + 1))) / 2⌋)
  · exact gkpLinComb_succ_step_case_flip h K θ hlast hP_all hIH hm₀_flip
  · exact gkpLinComb_succ_step_case_no_flip h K θ hlast hP_all hIH hm₀_flip

/-- **Theorem 1.3, Part (2) (induction on `K`)**: if `|v| + u < 0` and
`P(x) = \prod_{i=1}^K (x - \theta_i)` satisfies `P(u + v - 2l) ≠ 0` and `P(-u + v + 2l) ≠ 0` for
all `l : ℕ`, then for sufficiently large `n`, `q_n^{v, u}` has only simple real zeros. -/
theorem gkpLinComb_eventually_allRealSimpleZeros {v u : ℝ} (h : |v| + u < 0) :
    ∀ (K : ℕ) (θ : ℕ → ℝ),
      (∀ l : ℕ, (∏ i ∈ Finset.Icc 1 K, (X - C (θ i))).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
        (∏ i ∈ Finset.Icc 1 K, (X - C (θ i))).eval (-u + v + 2 * (l : ℝ)) ≠ 0) →
      ∃ n₀ ≥ K, ∀ n ≥ n₀,
        AllRealSimpleZeros
          (gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K n) := by
  intro K
  revert v
  induction K with
  | zero =>
    intro v h θ _
    refine ⟨0, le_rfl, fun n _ ↦ ?_⟩
    have hP0 : charPoly (fun j ↦ elemSymmSeq (truncNegSeq θ 0) 0 j) 0 =
        ∏ i ∈ Finset.Icc 1 0, (X - C (θ i)) := charPoly_eq_prod_elemSymmSeq θ 0
    have hθ0 : ∀ i ∈ Finset.Icc 1 0, θ i ∈ Set.Ioo (v + u) (v - u) := by simp
    exact (gkpLinComb_allRealSimpleZeros_Ioo_interlaces_of_roots_Ioo
      h hP0 hθ0 (Nat.zero_le n)).1
  | succ K ih =>
    intro v h θ hP_all
    by_cases h_in_Ioo : ∀ i ∈ Finset.Icc 1 (K + 1), θ i ∈ Set.Ioo (v + u) (v - u)
    · refine ⟨K + 1, le_rfl, fun n hn ↦ ?_⟩
      exact (gkpLinComb_allRealSimpleZeros_Ioo_interlaces_of_roots_Ioo
        h (charPoly_eq_prod_elemSymmSeq θ (K + 1)) h_in_Ioo hn).1
    · push Not at h_in_Ioo
      obtain ⟨i₀, hi₀_mem, hi₀_not⟩ := h_in_Ioo
      have hi₀_b := Finset.mem_Icc.mp hi₀_mem
      let sw := Equiv.swap i₀ (K + 1)
      let θ₁ : ℕ → ℝ := fun i ↦ θ (sw i)
      have hprod_sw : ∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ₁ i)) =
          ∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ i)) := by
        refine Finset.prod_bij (fun i _ ↦ sw i) ?_ ?_ ?_ ?_
        · intro i hi; obtain ⟨hi1, hiK⟩ := Finset.mem_Icc.mp hi
          rw [Finset.mem_Icc]; dsimp only [sw]; rw [Equiv.swap_apply_def]
          split_ifs <;> omega
        · intro a _ b _ hab; exact sw.injective hab
        · intro b hb; obtain ⟨hb1, hbK⟩ := Finset.mem_Icc.mp hb
          refine ⟨sw b, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Equiv.swap_apply_self i₀ (K + 1) b⟩
          · dsimp only [sw]; rw [Equiv.swap_apply_def]; split_ifs <;> omega
          · dsimp only [sw]; rw [Equiv.swap_apply_def]; split_ifs <;> omega
        · intro _ _; rfl
      have hlin_sw : ∀ n ≥ K + 1,
          gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ (K + 1)) (K + 1) j) (K + 1) n =
            gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ₁ (K + 1)) (K + 1) j) (K + 1) n := by
        intro n _
        simp only [gkpLinComb_def]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjK1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [elemSymmSeq_truncNegSeq_eq_of_prod_eq hprod_sw hjK1]
      have hP1_all : ∀ l : ℕ,
          (∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ₁ i))).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
          (∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ₁ i))).eval (-u + v + 2 * (l : ℝ)) ≠ 0 := by
        rw [hprod_sw]; exact hP_all
      have hθ1_last : θ₁ (K + 1) ∉ Set.Ioo (v + u) (v - u) := by
        have : θ₁ (K + 1) = θ i₀ := by dsimp only [θ₁, sw]; simp
        rwa [this]
      have hθ1_ne_add : θ₁ (K + 1) ≠ u + v := by
        intro heq; have h0 := (hP1_all 0).1
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ K + 1), eval_mul, eval_sub, eval_X, eval_C]
          at h0
        simp [heq] at h0
      have hθ1_ne_sub : θ₁ (K + 1) ≠ -u + v := by
        intro heq; have h0 := (hP1_all 0).2
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ K + 1), eval_mul, eval_sub, eval_X, eval_C]
          at h0
        simp [heq] at h0
      have hθ1_cases : θ₁ (K + 1) < u + v ∨ v - u < θ₁ (K + 1) := by
        rcases lt_or_gt_of_ne hθ1_ne_add with hlt | hgt
        · exact Or.inl hlt
        · refine Or.inr (lt_of_le_of_ne ?_ (by intro heq; exact hθ1_ne_sub (by linarith)))
          by_contra hle; push Not at hle; exact hθ1_last ⟨by linarith, by linarith⟩
      rcases hθ1_cases with hlast_lt | hlast_gt
      · have hP1_K : ∀ l : ℕ,
            (∏ i ∈ Finset.Icc 1 K, (X - C (θ₁ i))).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
            (∏ i ∈ Finset.Icc 1 K, (X - C (θ₁ i))).eval (-u + v + 2 * (l : ℝ)) ≠ 0 := fun l ↦ by
          have hl := hP1_all l
          simp only [Finset.prod_Icc_succ_top (by omega : 1 ≤ K + 1), eval_mul] at hl
          exact ⟨left_ne_zero_of_mul hl.1, left_ne_zero_of_mul hl.2⟩
        obtain ⟨n₁, _, hn₁⟩ := ih h θ₁ hP1_K
        have hev := gkpLinComb_succ_step_of_last_lt_add h K θ₁ hlast_lt hP1_all
          (Filter.eventually_atTop.mpr ⟨n₁, hn₁⟩)
        obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp hev
        refine ⟨max (K + 1) n₂, le_max_left _ _, fun n hn ↦ ?_⟩
        rw [hlin_sw n (le_trans (le_max_left _ _) hn)]
        exact hn₂ n (le_trans (le_max_right _ _) hn)
      · -- Reflect `θ₂ i = -θ₁ i` so `θ₂ (K + 1) < u + (-v)`.
        have h_neg_v : |-v| + u < 0 := by simpa using h
        let θ₂ : ℕ → ℝ := fun i ↦ -θ₁ i
        have hlast2 : θ₂ (K + 1) < u + -v := by dsimp only [θ₂]; linarith
        have hP2_all : ∀ l : ℕ,
            (∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ₂ i))).eval (u + -v - 2 * (l : ℝ)) ≠ 0 ∧
            (∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ₂ i))).eval (-u + -v + 2 * (l : ℝ)) ≠ 0 :=
          fun l ↦ by
            have hprod_neg : (∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ₂ i))).comp (-X) =
                (-1 : ℝ) ^ (K + 1) • ∏ i ∈ Finset.Icc 1 (K + 1), (X - C (θ₁ i)) := by
              rw [Polynomial.prod_comp, Algebra.smul_def, ← C_eq_algebraMap,
                show (-1 : ℝ) ^ (K + 1) = ∏ _i ∈ Finset.Icc 1 (K + 1), (-1 : ℝ) by simp,
                map_prod, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp only [θ₂, sub_comp, X_comp, neg_comp, C_comp, map_neg, map_one]; ring
            have hl := hP1_all l
            refine ⟨?_, ?_⟩
            · have hev := congrArg (fun p : ℝ[X] ↦ p.eval (-u + v + 2 * (l : ℝ))) hprod_neg
              rw [eval_comp, eval_neg, eval_X,
                show -(-u + v + 2 * (l : ℝ)) = u + -v - 2 * (l : ℝ) by ring,
                eval_smul, smul_eq_mul] at hev
              intro hz; rw [hz, zero_eq_mul] at hev
              rcases hev with hp0 | hP0
              · exact pow_ne_zero (K + 1) (by norm_num) hp0
              · exact hl.2 hP0
            · have hev := congrArg (fun p : ℝ[X] ↦ p.eval (u + v - 2 * (l : ℝ))) hprod_neg
              rw [eval_comp, eval_neg, eval_X,
                show -(u + v - 2 * (l : ℝ)) = -u + -v + 2 * (l : ℝ) by ring,
                eval_smul, smul_eq_mul] at hev
              intro hz; rw [hz, zero_eq_mul] at hev
              rcases hev with hp0 | hP0
              · exact pow_ne_zero (K + 1) (by norm_num) hp0
              · exact hl.1 hP0
        have hP2_K : ∀ l : ℕ,
            (∏ i ∈ Finset.Icc 1 K, (X - C (θ₂ i))).eval (u + -v - 2 * (l : ℝ)) ≠ 0 ∧
            (∏ i ∈ Finset.Icc 1 K, (X - C (θ₂ i))).eval (-u + -v + 2 * (l : ℝ)) ≠ 0 :=
          fun l ↦ by
            have hl := hP2_all l
            simp only [Finset.prod_Icc_succ_top (by omega : 1 ≤ K + 1), eval_mul] at hl
            exact ⟨left_ne_zero_of_mul hl.1, left_ne_zero_of_mul hl.2⟩
        obtain ⟨n₁, _, hn₁⟩ := ih h_neg_v θ₂ hP2_K
        have hev := gkpLinComb_succ_step_of_last_lt_add h_neg_v K θ₂ hlast2 hP2_all
          (Filter.eventually_atTop.mpr ⟨n₁, hn₁⟩)
        obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp hev
        refine ⟨max (K + 1) n₂, le_max_left _ _, fun n hn ↦ ?_⟩
        rw [hlin_sw n (le_trans (le_max_left _ _) hn)]
        have hrefl := gkpLinComb_reflection v u
          (fun j ↦ elemSymmSeq (truncNegSeq θ₁ (K + 1)) (K + 1) j)
          (le_trans (le_max_left _ _) hn)
        have hgam_eq : gkpLinComb (-v) u
            (fun j ↦ (-1 : ℝ) ^ j * elemSymmSeq (truncNegSeq θ₁ (K + 1)) (K + 1) j) (K + 1) n =
            gkpLinComb (-v) u
              (fun j ↦ elemSymmSeq (truncNegSeq θ₂ (K + 1)) (K + 1) j) (K + 1) n := by
          simp only [gkpLinComb_def]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjK1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [elemSymmSeq_truncNegSeq_neg θ₁ (K + 1) hjK1]
        rw [hgam_eq] at hrefl
        have h2_simp := (allRealSimpleZeros_comp_neg_one_sub_iff _).mpr
          (hn₂ n (le_trans (le_max_right _ _) hn))
        rw [hrefl]
        have hne_s : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        obtain ⟨hq_ne, hq_card⟩ := allRealSimpleZeros_iff_card_eq_natDegree.mp h2_simp
        refine allRealSimpleZeros_iff_card_eq_natDegree.mpr ⟨smul_ne_zero hne_s hq_ne, ?_⟩
        have hroots_smul :
            (((-1 : ℝ) ^ n) • (gkpLinComb (-v) u
              (fun j ↦ elemSymmSeq (truncNegSeq θ₂ (K + 1)) (K + 1) j) (K + 1) n).comp
              (-1 - X)).roots =
            ((gkpLinComb (-v) u
              (fun j ↦ elemSymmSeq (truncNegSeq θ₂ (K + 1)) (K + 1) j) (K + 1) n).comp
              (-1 - X)).roots := by
          rw [Algebra.smul_def, ← C_eq_algebraMap, roots_C_mul _ hne_s]
        rw [natDegree_smul _ hne_s, realZeroSet_def, hroots_smul, ← realZeroSet_def, hq_card]

/-- **Theorem 1.3, Part (2) (`v = 0` specialization)**: if `u < 0` and
`P(x) = \prod_{i=1}^K (x - \theta_i)` satisfies `P(u - 2l) ≠ 0` and `P(-u + 2l) ≠ 0` for all
`l : ℕ`, then for sufficiently large `n`, `q_n^{0, u}` has only simple real zeros. -/
theorem gkpLinComb_zero_eventually_allRealSimpleZeros {u : ℝ} (hu : u < 0) :
    ∀ (K : ℕ) (θ : ℕ → ℝ),
      (∀ l : ℕ, (∏ i ∈ Finset.Icc 1 K, (X - C (θ i))).eval (u - 2 * (l : ℝ)) ≠ 0 ∧
        (∏ i ∈ Finset.Icc 1 K, (X - C (θ i))).eval (-u + 2 * (l : ℝ)) ≠ 0) →
      ∃ n₀ ≥ K, ∀ n ≥ n₀,
        AllRealSimpleZeros
          (gkpLinComb 0 u (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K n) := by
  intro K θ hP
  have h0 : |(0 : ℝ)| + u < 0 := by simpa using hu
  refine gkpLinComb_eventually_allRealSimpleZeros h0 K θ (fun l ↦ ?_)
  simpa using hP l

/-- **Theorem 1.3, Part (2)** (`\label{th6.3i-2}`, general `v, u` with `|v| + u < 0`):
assume `|v| + u < 0`, `\gamma_0 = 1`, and `P(x) = \sum_{j=0}^K \gamma_j x^{K - j} =
\prod_{i=1}^K (x - \theta_i)` has only real roots `\theta_i` satisfying
`P(u + v - 2l) ≠ 0` and `P(-u + v + 2l) ≠ 0` for all `l : ℕ`.
Then there exists `n_0 ≥ K` such that for every `n ≥ n_0`, `q_n^{v, u}` has only simple real
zeros (`N^+ = posFlipCount v u P` in `(0, +∞)`, `negFlipCount (-v) u P` in `(-∞, -1)`, and the
remaining `n - N^+ - negFlipCount (-v) u P` in `(-1, 0)`), and across consecutive degrees
`q_{n+1}^{v, u}` interlaces `q_n^{v, u}` in `(-1, 0)` and `(0, +∞)`, while `q_n^{v, u}`
interlaces `q_{n+1}^{v, u}` in `(-∞, -1)`. -/
theorem gkpLinComb_eventually_allRealSimpleZeros_and_regional_interlaces {v u : ℝ} (h : |v| + u < 0)
    {γ θ : ℕ → ℝ} (hγ0 : γ 0 = 1) {K : ℕ}
    (hP : charPoly γ K = ∏ i ∈ Finset.Icc 1 K, (X - C (θ i)))
    (hP_ne : ∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      (charPoly γ K).eval (-u + v + 2 * (l : ℝ)) ≠ 0) :
    ∃ n₀ ≥ K, ∀ n ≥ n₀,
      let q := gkpLinComb v u γ K n
      let P := charPoly γ K
      AllRealSimpleZeros q ∧
      ((realZeroSet q).filter (fun x ↦ 0 < x)).card = posFlipCount v u P ∧
      ((realZeroSet q).filter (fun x ↦ x < -1)).card = negFlipCount (-v) u P ∧
      ((realZeroSet q).filter (fun x ↦ -1 < x ∧ x < 0)).card =
        n - posFlipCount v u P - negFlipCount (-v) u P ∧
      Interlaces {x ∈ realZeroSet (gkpLinComb v u γ K (n + 1)) | -1 < x ∧ x < 0}
        {x ∈ realZeroSet q | -1 < x ∧ x < 0} ∧
      Interlaces {x ∈ realZeroSet (gkpLinComb v u γ K (n + 1)) | 0 < x}
        {x ∈ realZeroSet q | 0 < x} ∧
      Interlaces {x ∈ realZeroSet q | x < -1}
        {x ∈ realZeroSet (gkpLinComb v u γ K (n + 1)) | x < -1} := by
  have hP_ne' : ∀ l : ℕ,
      (∏ i ∈ Finset.Icc 1 K, (X - C (θ i))).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      (∏ i ∈ Finset.Icc 1 K, (X - C (θ i))).eval (-u + v + 2 * (l : ℝ)) ≠ 0 := fun l ↦ by
    rw [← hP]; exact hP_ne l
  obtain ⟨n₁, hn₁K, hn₁⟩ := gkpLinComb_eventually_allRealSimpleZeros h K θ hP_ne'
  have hγ_eq : ∀ j ≤ K, γ j = elemSymmSeq (truncNegSeq θ K) K j := fun j hj ↦ by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (K - j))
      (hP.trans (charPoly_eq_prod_elemSymmSeq θ K).symm)
    have hcoeff_sum : ∀ f : ℕ → ℝ,
        (charPoly f K).coeff (K - j) = f j := fun f ↦ by
      rw [charPoly_def, ← lcoeff_apply, map_sum]; simp only [lcoeff_apply, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r hr hrj; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact ite_eq_right_iff.mpr (fun heq ↦ absurd (by omega : r = j) hrj)
      · intro hj_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hj_not
    simpa [hcoeff_sum] using hc
  have hq_eq : ∀ n ≥ K,
      gkpLinComb v u γ K n =
        gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K n := fun n _ ↦ by
    simp only [gkpLinComb_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hγ_eq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have hcor := gkpLinComb_eventually_pos_and_lt_neg_one_zeros_simple h hγ0 hP_ne
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp hcor
  let n₀ : ℕ := max (max K n₁) n₂
  refine ⟨n₀, le_trans (le_max_left _ _) (le_max_left _ _), fun n hn ↦ ?_⟩
  have hnK : K ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hsimple_n : AllRealSimpleZeros (gkpLinComb v u γ K n) := by
    rw [hq_eq n hnK]
    exact hn₁ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hP0_ne : (charPoly γ K).eval (u + v) ≠ 0 := by simpa using (hP_ne 0).1
  have hPm1_ne : (charPoly γ K).eval (-u + v) ≠ 0 := by simpa using (hP_ne 0).2
  obtain ⟨_, hinter_mid, hinter_pos, hinter_neg⟩ :=
    gkpLinComb_allRealSimpleZeros_and_regional_interlaces_of_le h γ hnK hP0_ne hPm1_ne
      hsimple_n (le_refl n)
  obtain ⟨hpos_c, _, hneg_c, _⟩ := hn₂ n (le_trans (le_max_right _ _) hn)
  have hdeg_n : (gkpLinComb v u γ K n).natDegree = n :=
    natDegree_gkpLinComb_of_abs_add_lt h (by norm_num [hγ0]) hnK
  have hq0_ne : (gkpLinComb v u γ K n).eval 0 ≠ 0 :=
    eval_zero_gkpLinComb_ne_zero h γ hnK hP0_ne
  have hqm1_ne : (gkpLinComb v u γ K n).eval (-1) ≠ 0 :=
    eval_neg_one_gkpLinComb_ne_zero h γ hnK hPm1_ne
  let S_mid := {x ∈ realZeroSet (gkpLinComb v u γ K n) | -1 < x ∧ x < 0}
  have hmid_c :
      S_mid.card = n - posFlipCount v u (charPoly γ K) - negFlipCount (-v) u (charPoly γ K) := by
    rw [card_filter_Ioo_neg_one_zero hsimple_n hq0_ne hqm1_ne, hdeg_n, hpos_c, hneg_c]
  exact ⟨hsimple_n, hpos_c, hneg_c, hmid_c, hinter_mid, hinter_pos, hinter_neg⟩

/-- Counterexample to the formula `N^- = |{l ≥ 0 : P(-u - v + 2l) P(-u - v + 2l + 2) < 0}|` in
`arXiv:2607.06578v1` (Theorem 1.3, `\label{th6.3i}`, `\eqref{conci}`): for `v = 1`, `u = -2`,
`K = 2`, and `P(x) = (x - 2)(x + 9/2)`, all hypotheses hold yet `q_n^{v, u}` eventually has all
real simple zeros with `negFlipCount (-1) (-2) P = 0` zeros in `(-∞, -1)` while
`negFlipCount 1 (-2) P = 1`. -/
theorem theorem_1_3_negFlipCount_counterexample :
    let v : ℝ := 1; let u : ℝ := -2; let K : ℕ := 2
    let θ : ℕ → ℝ := fun i ↦ if i = 1 then 2 else -9 / 2
    let γ : ℕ → ℝ := fun j ↦ elemSymmSeq (truncNegSeq θ K) K j
    let P : ℝ[X] := charPoly γ K
    |v| + u < 0 ∧ γ 0 = 1 ∧ γ K ≠ 0 ∧ P = (X - C 2) * (X - C (-9 / 2)) ∧ P.Splits ∧
      θ 2 ∉ Set.Ioo (v + u) (v - u) ∧
      (∀ l : ℕ, P.eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
        P.eval (-u + v + 2 * (l : ℝ)) ≠ 0 ∧ P.eval (-u - v + 2 * (l : ℝ)) ≠ 0) ∧
      negFlipCount (-v) u P = 0 ∧ negFlipCount v u P = 1 ∧
      ∃ n₀ ≥ K, ∀ n ≥ n₀, AllRealSimpleZeros (gkpLinComb v u γ K n) ∧
        ((realZeroSet (gkpLinComb v u γ K n)).filter (fun x ↦ x < -1)).card = 0 ∧
        ((realZeroSet (gkpLinComb v u γ K n)).filter (fun x ↦ x < -1)).card ≠
          negFlipCount v u P := by
  dsimp only
  set θ : ℕ → ℝ := fun i ↦ if i = 1 then 2 else -9 / 2
  set γ : ℕ → ℝ := fun j ↦ elemSymmSeq (truncNegSeq θ 2) 2 j
  set P : ℝ[X] := charPoly γ 2
  have hv_u : |(1 : ℝ)| + (-2) < 0 := by norm_num
  have hγ0 : γ 0 = 1 := elemSymmSeq_zero _ 2
  have hP_prod : P = ∏ i ∈ Finset.Icc 1 2, (X - C (θ i)) := charPoly_eq_prod_elemSymmSeq θ 2
  have hP_eq : P = (X - C 2) * (X - C (-9 / 2)) := by
    rw [hP_prod, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.prod_pair (by omega)]
    norm_num [θ]
  have hγ2 : γ 2 ≠ 0 := by
    have hc0 : P.eval 0 = γ 2 := by simp [P, eval_charPoly, Finset.sum_range_succ]
    rw [hP_eq] at hc0; norm_num at hc0; intro h0; linarith
  have hP_splits : P.Splits := by rw [hP_eq]; exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  have hθ2 : θ 2 ∉ Set.Ioo ((1 : ℝ) + (-2)) ((1 : ℝ) - (-2)) := by norm_num [θ]
  have hne : ∀ l : ℕ, P.eval (-2 + 1 - 2 * (l : ℝ)) ≠ 0 ∧
      P.eval (-(-2) + 1 + 2 * (l : ℝ)) ≠ 0 ∧ P.eval (-(-2) - 1 + 2 * (l : ℝ)) ≠ 0 := fun l ↦ by
    rw [hP_eq]; simp only [eval_mul, eval_sub, eval_X, eval_C]
    refine ⟨mul_ne_zero (by linarith) (fun h ↦ by
        have : 4 * l = 7 := by
          exact_mod_cast (show ((4 * l : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by push_cast; linarith)
        omega), mul_ne_zero (by linarith) (by linarith),
      mul_ne_zero (fun h ↦ by
        have : 2 * l = 1 := by
          exact_mod_cast (show ((2 * l : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by push_cast; linarith)
        omega) (by linarith)⟩
  have hneg_m : negFlipCount (-1) (-2) P = 0 := by
    rw [negFlipCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro l hl; rw [mem_negFlipFinset_iff, negFlipPred_def, hP_eq] at hl
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hl
    have h1 := mul_pos (by linarith : 0 < (-(-2 : ℝ) - (-1) + 2 * (l : ℝ) - 2))
      (by linarith : 0 < (-(-2 : ℝ) - (-1) + 2 * (l : ℝ) - (-9 / 2)))
    have h2 := mul_pos (by linarith : 0 < (-(-2 : ℝ) - (-1) + 2 * (l : ℝ) + 2 - 2))
      (by linarith : 0 < (-(-2 : ℝ) - (-1) + 2 * (l : ℝ) + 2 - (-9 / 2)))
    linarith [mul_pos h1 h2]
  have hneg_p : negFlipCount 1 (-2) P = 1 := by
    have hfin : negFlipFinset 1 (-2) P = {0} := by
      ext l; rw [mem_negFlipFinset_iff, negFlipPred_def, hP_eq, Finset.mem_singleton]
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      refine ⟨fun hl ↦ by
        by_contra hl0; have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl0
        have h1 := mul_pos (by linarith : 0 < (-(-2 : ℝ) - 1 + 2 * (l : ℝ) - 2))
          (by linarith : 0 < (-(-2 : ℝ) - 1 + 2 * (l : ℝ) - (-9 / 2)))
        have h2 := mul_pos (by linarith : 0 < (-(-2 : ℝ) - 1 + 2 * (l : ℝ) + 2 - 2))
          (by linarith : 0 < (-(-2 : ℝ) - 1 + 2 * (l : ℝ) + 2 - (-9 / 2)))
        linarith [mul_pos h1 h2], by rintro rfl; norm_num⟩
    rw [negFlipCount_def, hfin, Finset.card_singleton]
  obtain ⟨n₀, hn₀, hmain⟩ := gkpLinComb_eventually_allRealSimpleZeros_and_regional_interlaces
    hv_u hγ0 hP_prod (fun l ↦ ⟨(hne l).1, (hne l).2.1⟩)
  refine ⟨hv_u, hγ0, hγ2, hP_eq, hP_splits, hθ2, hne, hneg_m, hneg_p, n₀, hn₀, fun n hn ↦ ?_⟩
  obtain ⟨hs, _, hneg_c, _⟩ := hmain n hn
  exact ⟨hs, hneg_c.trans hneg_m, by rw [hneg_c, hneg_m, hneg_p]; omega⟩

private lemma sum_region_cards_lt_of_eval_eq_zero {q : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : q.natDegree = n) (hq_ne : q ≠ 0) {x₀ : ℝ} (hx₀ : q.eval x₀ = 0)
    (h1 : ¬ x₀ < -1) (h2 : ¬ (-1 < x₀ ∧ x₀ < 0)) (h3 : ¬ 0 < x₀) :
    ((realZeroSet q).filter (fun x ↦ x < -1)).card +
      ((realZeroSet q).filter (fun x ↦ -1 < x ∧ x < 0)).card +
      ((realZeroSet q).filter (fun x ↦ 0 < x)).card < n := by
  let S₁ := (realZeroSet q).filter (fun x ↦ x < -1)
  let S₂ := (realZeroSet q).filter (fun x ↦ -1 < x ∧ x < 0)
  let S₃ := (realZeroSet q).filter (fun x ↦ 0 < x)
  have hd1 : Disjoint S₁ (S₂ ∪ S₃) := Finset.disjoint_left.mpr fun x hx1 hx23 ↦ by
    have hlt := (Finset.mem_filter.mp hx1).2
    rcases Finset.mem_union.mp hx23 with hx2 | hx3
    · linarith [(Finset.mem_filter.mp hx2).2.1]
    · linarith [(Finset.mem_filter.mp hx3).2]
  have hd2 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun x hx2 hx3 ↦
    by linarith [(Finset.mem_filter.mp hx2).2.2, (Finset.mem_filter.mp hx3).2]
  have hsub : S₁ ∪ (S₂ ∪ S₃) ⊆ (realZeroSet q).erase x₀ := by
    intro x hx; refine Finset.mem_erase.mpr ⟨fun hxx₀ ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hx with hx1 | hx23
      · exact h1 (hxx₀ ▸ (Finset.mem_filter.mp hx1).2)
      · rcases Finset.mem_union.mp hx23 with hx2 | hx3
        · exact h2 (hxx₀ ▸ (Finset.mem_filter.mp hx2).2)
        · exact h3 (hxx₀ ▸ (Finset.mem_filter.mp hx3).2)
    · rcases Finset.mem_union.mp hx with hx1 | hx23
      · exact (Finset.mem_filter.mp hx1).1
      · rcases Finset.mem_union.mp hx23 with hx2 | hx3
        · exact (Finset.mem_filter.mp hx2).1
        · exact (Finset.mem_filter.mp hx3).1
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.card_erase_of_mem ((mem_realZeroSet_iff hq_ne).mpr hx₀)] at hcard_le
  have htot : (realZeroSet q).card ≤ n := by
    rw [realZeroSet_def]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg)
  dsimp only [S₁, S₂, S₃] at hcard_le
  omega

/-- Counterexample showing that `\eqref{conci}` (`P(u + v - 2l) ≠ 0`) must hold at `l = 0` as
well as `l ≥ 1` (`arXiv:2607.06578v1` writes `l ∈ ℕ` meaning `l ≥ 1`): for `v = 0`, `u = -2`,
`K = 1`, and `P(x) = x + 2`, every `l ≥ 1` satisfies `P(u + v - 2l) ≠ 0` and
`P(-u ± v + 2l) ≠ 0`, yet `P(u + v) = 0` and `(gkpLinComb 0 (-2) γ 1 n).eval 0 = 0` for all
`n ≥ 1`, so the open intervals `(-∞, -1)`, `(-1, 0)`, and `(0, +∞)` contain `< n` zeros. -/
theorem eqref_conci_l_zero_counterexample :
    let v : ℝ := 0; let u : ℝ := -2; let K : ℕ := 1
    let γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 2
    let P : ℝ[X] := charPoly γ K
    |v| + u < 0 ∧ γ 0 = 1 ∧ γ K ≠ 0 ∧ P = X + C 2 ∧ P.Splits ∧
      (∀ l ≥ 1, P.eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
        P.eval (-u + v + 2 * (l : ℝ)) ≠ 0 ∧ P.eval (-u - v + 2 * (l : ℝ)) ≠ 0) ∧
      ∀ n ≥ 1, (gkpLinComb v u γ K n).eval 0 = 0 ∧
        ((realZeroSet (gkpLinComb v u γ K n)).filter (fun x ↦ x < -1)).card +
          ((realZeroSet (gkpLinComb v u γ K n)).filter (fun x ↦ -1 < x ∧ x < 0)).card +
          ((realZeroSet (gkpLinComb v u γ K n)).filter (fun x ↦ 0 < x)).card < n := by
  dsimp only
  set γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 2
  set P : ℝ[X] := charPoly γ 1
  have hv_u : |(0 : ℝ)| + (-2) < 0 := by norm_num
  have hγ0 : γ 0 = 1 := rfl
  have hγ1 : γ 1 ≠ 0 := by norm_num [γ]
  have hP_eq : P = X + C 2 := by
    simp [P, charPoly_def, Finset.sum_range_succ, γ]
  have hP_splits : P.Splits := by
    rw [hP_eq, show (X + C 2 : ℝ[X]) = X - C (-2) by simp]
    exact Splits.X_sub_C _
  have hne : ∀ l ≥ 1, P.eval (-2 + 0 - 2 * (l : ℝ)) ≠ 0 ∧
      P.eval (-(-2) + 0 + 2 * (l : ℝ)) ≠ 0 ∧ P.eval (-(-2) - 0 + 2 * (l : ℝ)) ≠ 0 :=
    fun l hl ↦ by
      rw [hP_eq]; simp only [eval_add, eval_X, eval_C]
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨hv_u, hγ0, hγ1, hP_eq, hP_splits, hne, fun n hn ↦ ?_⟩
  have hev0 : ∀ r : ℕ, (shiftedGkpSeq 0 (-2) r).eval 0 = (-2 : ℝ) ^ r := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [shiftedGkpSeq_succ, ← coe_evalRingHom]; simp [ih, pow_succ']
  have hev_n : (shiftedGkpSeq 0 (-2) n).eval 0 = (-2 : ℝ) * (-2 : ℝ) ^ (n - 1) := by
    rw [hev0]
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hq0 : (gkpLinComb 0 (-2) γ 1 n).eval 0 = 0 := by
    rw [eval_gkpLinComb, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero,
      show γ 0 = 1 from rfl, show γ 1 = 2 by norm_num [γ], one_mul, hev_n, hev0]
    ring
  exact ⟨hq0, sum_region_cards_lt_of_eval_eq_zero hn
    (natDegree_gkpLinComb_of_abs_add_lt hv_u (by simp [hγ0]) hn)
    (gkpLinComb_ne_zero_of_abs_add_lt hv_u (by simp [hγ0]) hn)
    hq0 (by norm_num) (by norm_num) (by norm_num)⟩

/-- Counterexample refuting the non-vanishing condition `P(-u - v + 2l) ≠ 0` in `\eqref{conci}` /
`\eqref{conc}` (Theorem 1.3, `GKP-pol-para-arxiv.tex:226, 1099`): for `v = 1/2`, `u = -2`,
`K = 1`, and `P(x) = x - 5/2`, both `P(u + v - 2l) ≠ 0` and `P(-u - v + 2l) ≠ 0` hold for every
`l : ℕ`, yet `P(-u + v + 2 * 0) = 0` and `(gkpLinComb (1/2) (-2) γ 1 n).eval (-1) = 0` for all
`n ≥ 1`, so the open intervals `(-∞, -1)`, `(-1, 0)`, and `(0, +∞)` contain `< n` zeros. -/
theorem theorem_1_3_conci_sign_counterexample :
    let v : ℝ := 1 / 2; let u : ℝ := -2; let K : ℕ := 1
    let γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else -5 / 2
    let P : ℝ[X] := charPoly γ K
    |v| + u < 0 ∧ γ 0 = 1 ∧ γ K ≠ 0 ∧ P = X - C (5 / 2) ∧ P.Splits ∧
      (∀ l : ℕ, P.eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧ P.eval (-u - v + 2 * (l : ℝ)) ≠ 0) ∧
      P.eval (-u + v + 2 * (0 : ℝ)) = 0 ∧
      ∀ n ≥ 1, (gkpLinComb v u γ K n).eval (-1) = 0 ∧
        ((realZeroSet (gkpLinComb v u γ K n)).filter (fun x ↦ x < -1)).card +
          ((realZeroSet (gkpLinComb v u γ K n)).filter (fun x ↦ -1 < x ∧ x < 0)).card +
          ((realZeroSet (gkpLinComb v u γ K n)).filter (fun x ↦ 0 < x)).card < n := by
  dsimp only
  set γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else -5 / 2
  set P : ℝ[X] := charPoly γ 1
  have hv_u : |(1 / 2 : ℝ)| + (-2) < 0 := by norm_num
  have hγ0 : γ 0 = 1 := rfl
  have hγ1 : γ 1 ≠ 0 := by norm_num [γ]
  have hP_eq : P = X - C (5 / 2) := by
    dsimp only [P]
    rw [charPoly_def, Finset.sum_range_succ, Finset.sum_range_one,
      show γ 0 = 1 from rfl, show γ 1 = -5 / 2 by norm_num [γ]]
    simp only [Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, mul_one, map_one, one_mul]
    rw [show (-5 / 2 : ℝ) = -(5 / 2) by norm_num, map_neg]
    ring
  have hP_splits : P.Splits := by rw [hP_eq]; exact Splits.X_sub_C _
  have hne : ∀ l : ℕ, P.eval (-2 + 1 / 2 - 2 * (l : ℝ)) ≠ 0 ∧
      P.eval (-(-2) - 1 / 2 + 2 * (l : ℝ)) ≠ 0 := fun l ↦ by
    rw [hP_eq]; simp only [eval_sub, eval_X, eval_C]
    refine ⟨by linarith, fun h ↦ ?_⟩
    have : 2 * l = 1 := by
      exact_mod_cast (show ((2 * l : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by push_cast; linarith)
    omega
  have hP_zero : P.eval (-(-2) + 1 / 2 + 2 * (0 : ℝ)) = 0 := by rw [hP_eq]; norm_num
  refine ⟨hv_u, hγ0, hγ1, hP_eq, hP_splits, hne, hP_zero, fun n hn ↦ ?_⟩
  have hev0 : ∀ r : ℕ, (shiftedGkpSeq (-(1 / 2)) (-2) r).eval 0 = (-5 / 2 : ℝ) ^ r := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [shiftedGkpSeq_succ, ← coe_evalRingHom]
      simp only [coe_evalRingHom, eval_add, eval_mul, eval_neg, eval_ofNat, eval_X, eval_one,
        eval_C, mul_zero, zero_mul, ih]
      rw [pow_succ']; ring
  have hev_n : (shiftedGkpSeq (-(1 / 2)) (-2) n).eval 0 =
      (-5 / 2 : ℝ) * (-5 / 2 : ℝ) ^ (n - 1) := by
    rw [hev0]
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hqm1 : (gkpLinComb (1 / 2) (-2) γ 1 n).eval (-1) = 0 := by
    rw [eval_gkpLinComb_reflection (1 / 2) (-2) γ hn, show -1 - (-1 : ℝ) = 0 by ring,
      eval_gkpLinComb, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero,
      show γ 0 = 1 from rfl, show γ 1 = -5 / 2 by norm_num [γ], hev_n, hev0]
    simp only [pow_zero, pow_one, one_mul]
    ring
  exact ⟨hqm1, sum_region_cards_lt_of_eval_eq_zero hn
    (natDegree_gkpLinComb_of_abs_add_lt hv_u (by simp [hγ0]) hn)
    (gkpLinComb_ne_zero_of_abs_add_lt hv_u (by simp [hγ0]) hn)
    hqm1 (by norm_num) (by norm_num) (by norm_num)⟩

end Theorem13Part2Main

end Papers.arxiv_2607_06578
