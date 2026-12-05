module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2610_20135.Defs
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Algebra.Polynomial.Roots
import Papers.arxiv_2610_20135.MockThetaAnalytic
import Papers.arxiv_2610_20135.OpenDiscEval

/-!
# Bailey Partial-Fraction Expansion for Ramanujan's Third-Order Mock Theta Function $\psi(-z)$

Analytic partial-fraction expansion of $(z^4; z^4)_\infty \psi(-z)$ on the open disc
$\lVert z \rVert < 1 / 32$, proved via Lagrange polynomial interpolation at $q^{-s}$ and
$q^{s+1}$ ($0 \le s \le n$) and Durfee-square summation.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `qPochhammerInf_mul_evalAt_mockThetaPsi_neg`: bilateral partial-fraction expansion of
  $(z^4; z^4)_\infty \psi(-z)$ for $z \ne 0$ with $\lVert z \rVert < 1 / 32$.

## Source correspondence

Supporting analytic Bailey-pair expansion for `\eqref{W2}` in Section 2 (`\label{thm:watson}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries

section BaileyPsi

private lemma two_dvd_mul_add_one_nat (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma tri_succ_nat (m : ℕ) :
    (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
  rw [show (m + 1) * (m + 2) = m * (m + 1) + (m + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ (by norm_num)]

private noncomputable def baileyAlphaPsi (z : ℂ) (r : ℕ) : ℂ :=
  (-1 : ℂ) ^ (r + 1) * z ^ (2 * r ^ 2 + 2 * r + 1) / (1 + z ^ (4 * r + 1)) +
    (-1 : ℂ) ^ r * z ^ (2 * r ^ 2 + 6 * r + 4) / (1 + z ^ (4 * r + 3))

private lemma add_zpow_ne_zero {z : ℂ} (hz : ‖z‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    1 + z ^ m ≠ 0 := fun h ↦ by
  have hlt : ‖z ^ m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma baileyAlphaPsi_eq {z : ℂ} (hz : ‖z‖ < 1 / 32) (r : ℕ) :
    baileyAlphaPsi z r =
      (-1 : ℂ) ^ (r + 1) * z ^ (2 * r ^ 2 + 2 * r + 1) * (1 - z ^ (8 * r + 4)) /
        ((1 + z ^ (4 * r + 1)) * (1 + z ^ (4 * r + 3))) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have h1 := add_zpow_ne_zero hz1 (m := 4 * r + 1) (by omega)
  have h3 := add_zpow_ne_zero hz1 (m := 4 * r + 3) (by omega)
  dsimp only [baileyAlphaPsi]
  rw [pow_succ (-1 : ℂ) r]
  have hp1 : z ^ (2 * r ^ 2 + 6 * r + 4) = z ^ (2 * r ^ 2 + 2 * r + 1) * z ^ (4 * r + 3) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : z ^ (8 * r + 4) = z ^ (4 * r + 1) * z ^ (4 * r + 3) := by
    rw [← pow_add]; congr 1; omega
  rw [hp1, hp2]
  field_simp [h1, h3]
  ring

private lemma qPochhammer_self_eq_prod_succ (q : ℂ) (s : ℕ) :
    TauCeti.qPochhammer q q s = ∏ j ∈ Finset.range s, (1 - q ^ (j + 1)) := by
  rw [TauCeti.qPochhammer_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ']

private lemma prod_rev_sub (q : ℂ) (s : ℕ) :
    (∏ j ∈ Finset.range s, (1 - q ^ (j + 1))) = ∏ k ∈ Finset.range s, (1 - q ^ (s - k)) := by
  refine Finset.prod_bij (fun j _ ↦ s - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨s - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj; rw [Finset.mem_range] at hj; congr 2; omega

private lemma sum_range_succ_eq_tri (s : ℕ) :
    (∑ k ∈ Finset.range s, (k + 1)) = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + 1 = m + 2 by ring, tri_succ_nat]

private lemma sum_range_sub_eq_tri (s : ℕ) :
    (∑ k ∈ Finset.range s, (s - k)) = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [ih, show m + 1 + 1 = m + 2 by ring, tri_succ_nat, add_comm]

private lemma erase_range_eq_union {n s : ℕ} (hs : s ≤ n) :
    (Finset.range (n + 1)).erase s = Finset.range s ∪ Finset.Ico (s + 1) (n + 1) := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
  omega

private lemma disjoint_range_ico (n s : ℕ) :
    Disjoint (Finset.range s) (Finset.Ico (s + 1) (n + 1)) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  rw [Finset.mem_range] at hk1
  rw [Finset.mem_Ico] at hk2
  omega

private lemma prod_q_inv_sub_pow {q : ℂ} (hq0 : q ≠ 0) (n s : ℕ) (hs : s ≤ n) :
    (∏ k ∈ (Finset.range (n + 1)).erase s, (1 - q ^ k * (q⁻¹ ^ s))) =
      (-1 : ℂ) ^ s * (q⁻¹) ^ (s * (s + 1) / 2) *
        TauCeti.qPochhammer q q s * TauCeti.qPochhammer q q (n - s) := by
  rw [erase_range_eq_union hs, Finset.prod_union (disjoint_range_ico n s)]
  have hleft : (∏ k ∈ Finset.range s, (1 - q ^ k * (q⁻¹ ^ s))) =
      (-1 : ℂ) ^ s * (q⁻¹) ^ (s * (s + 1) / 2) * TauCeti.qPochhammer q q s := by
    rw [qPochhammer_self_eq_prod_succ, prod_rev_sub]
    have hpow_sum : (q⁻¹) ^ (s * (s + 1) / 2) = ∏ k ∈ Finset.range s, (q⁻¹) ^ (s - k) := by
      rw [← sum_range_sub_eq_tri s, Finset.prod_pow_eq_pow_sum]
    rw [show (-1 : ℂ) ^ s = ∏ _k ∈ Finset.range s, (-1 : ℂ) by simp, hpow_sum,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hqsk : q ^ k * (q⁻¹) ^ s = (q⁻¹) ^ (s - k) := by
      conv_lhs => rw [show s = k + (s - k) by omega]
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_mul]
    have hinv : q ^ (s - k) * (q⁻¹) ^ (s - k) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    rw [hqsk]
    linear_combination -hinv
  have hright : (∏ k ∈ Finset.Ico (s + 1) (n + 1), (1 - q ^ k * (q⁻¹ ^ s))) =
      TauCeti.qPochhammer q q (n - s) := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_bij (fun k _ ↦ k - (s + 1)) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨s + 1 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hqk : q ^ k * (q⁻¹) ^ s = q ^ (k - (s + 1) + 1) := by
        conv_lhs => rw [show k = s + (k - (s + 1) + 1) by omega]
        rw [pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_mul]
      rw [hqk, pow_succ']
  rw [hleft, hright]

private lemma prod_q_pow_sub_pow {q : ℂ} (n s : ℕ) (hs : s ≤ n) :
    (∏ k ∈ (Finset.range (n + 1)).erase s, (q ^ (s + 1) - q ^ (k + 1))) =
      (-1 : ℂ) ^ s * q ^ (s * (s + 1) / 2) * q ^ ((s + 1) * (n - s)) *
        TauCeti.qPochhammer q q s * TauCeti.qPochhammer q q (n - s) := by
  rw [erase_range_eq_union hs, Finset.prod_union (disjoint_range_ico n s)]
  have hleft : (∏ k ∈ Finset.range s, (q ^ (s + 1) - q ^ (k + 1))) =
      (-1 : ℂ) ^ s * q ^ (s * (s + 1) / 2) * TauCeti.qPochhammer q q s := by
    rw [qPochhammer_self_eq_prod_succ, prod_rev_sub,
      show (-1 : ℂ) ^ s = ∏ _k ∈ Finset.range s, (-1 : ℂ) by simp,
      show q ^ (s * (s + 1) / 2) = ∏ k ∈ Finset.range s, q ^ (k + 1) by
        rw [← sum_range_succ_eq_tri, Finset.prod_pow_eq_pow_sum],
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : s + 1 = (k + 1) + (s - k) := by omega
    nth_rw 1 [hsub]
    rw [pow_add]
    ring
  have hright : (∏ k ∈ Finset.Ico (s + 1) (n + 1), (q ^ (s + 1) - q ^ (k + 1))) =
      q ^ ((s + 1) * (n - s)) * TauCeti.qPochhammer q q (n - s) := by
    rw [qPochhammer_self_eq_prod_succ]
    have hbij : (∏ j ∈ Finset.range (n - s), (1 - q ^ (j + 1))) =
        ∏ k ∈ Finset.Ico (s + 1) (n + 1), (1 - q ^ (k - s)) := by
      refine Finset.prod_bij (fun j _ ↦ s + 1 + j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro j₁ hj₁ j₂ hj₂ h; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨k - (s + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; congr 2; omega
    have hcard : (Finset.Ico (s + 1) (n + 1)).card = n - s := by simp [Nat.card_Ico]
    rw [hbij, ← hcard,
      show q ^ ((s + 1) * (Finset.Ico (s + 1) (n + 1)).card) =
        ∏ _k ∈ Finset.Ico (s + 1) (n + 1), q ^ (s + 1) by simp [pow_mul],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hsub : k + 1 = (s + 1) + (k - s) := by omega
    rw [hsub, pow_add]
    ring
  rw [hleft, hright]
  ring

private lemma bailey_psi_poly_eval {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) (b : ℂ) :
    b ^ (n + 1) =
      ∑ r ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ r * q ^ (r * (r + 1) / 2) /
          (TauCeti.qPochhammer q q (n - r) * TauCeti.qPochhammer q q (n + r + 1)) *
          (1 - q ^ (2 * r + 1)) * b *
          (∏ k ∈ (Finset.range (n + 1)).erase r, (1 - q ^ k * b)) *
          (∏ k ∈ (Finset.range (n + 1)).erase r, (b - q ^ (k + 1))) := by
  have hqp_ne : ∀ m : ℕ, TauCeti.qPochhammer q q m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1
  let c : ℕ → ℂ := fun r ↦
    (-1 : ℂ) ^ r * q ^ (r * (r + 1) / 2) /
      (TauCeti.qPochhammer q q (n - r) * TauCeti.qPochhammer q q (n + r + 1)) *
      (1 - q ^ (2 * r + 1))
  let term : ℕ → Polynomial ℂ := fun r ↦
    Polynomial.C (c r) * Polynomial.X *
      (∏ k ∈ (Finset.range (n + 1)).erase r, (1 - Polynomial.C (q ^ k) * Polynomial.X)) *
      (∏ k ∈ (Finset.range (n + 1)).erase r, (Polynomial.X - Polynomial.C (q ^ (k + 1))))
  let P : Polynomial ℂ := Polynomial.X ^ (n + 1) - ∑ r ∈ Finset.range (n + 1), term r
  have hdeg_cx : ∀ a : ℂ, (Polynomial.C a * Polynomial.X).natDegree ≤ 1 := fun a ↦
    (Polynomial.natDegree_mul_le).trans (by simp)
  have hdeg_term : ∀ r ∈ Finset.range (n + 1), (term r).natDegree ≤ 2 * n + 1 := by
    intro r hr
    have hcard : ((Finset.range (n + 1)).erase r).card = n := by
      rw [Finset.card_erase_of_mem hr, Finset.card_range, Nat.add_sub_cancel]
    have hd1 : (∏ k ∈ (Finset.range (n + 1)).erase r,
        (1 - Polynomial.C (q ^ k) * Polynomial.X)).natDegree ≤ n := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (hdeg_cx _))).trans ?_
      simp [hcard]
    have hd2 : (∏ k ∈ (Finset.range (n + 1)).erase r,
        (Polynomial.X - Polynomial.C (q ^ (k + 1)))).natDegree ≤ n := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le Polynomial.natDegree_X_le (by simp))).trans ?_
      simp [hcard]
    dsimp only [term]
    calc (Polynomial.C (c r) * Polynomial.X *
            (∏ k ∈ (Finset.range (n + 1)).erase r, (1 - Polynomial.C (q ^ k) * Polynomial.X)) *
            (∏ k ∈ (Finset.range (n + 1)).erase r,
              (Polynomial.X - Polynomial.C (q ^ (k + 1))))).natDegree
        ≤ (Polynomial.C (c r) * Polynomial.X *
            (∏ k ∈ (Finset.range (n + 1)).erase r,
              (1 - Polynomial.C (q ^ k) * Polynomial.X))).natDegree + n :=
          (Polynomial.natDegree_mul_le).trans (Nat.add_le_add_left hd2 _)
      _ ≤ (Polynomial.C (c r) * Polynomial.X).natDegree + n + n :=
          Nat.add_le_add_right ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add_left hd1 _)) n
      _ ≤ 1 + n + n := Nat.add_le_add_right (Nat.add_le_add_right (hdeg_cx _) n) n
      _ = 2 * n + 1 := by omega
  have hdeg_P : P.natDegree ≤ 2 * n + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp; omega) ?_)
    exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r hr ↦ hdeg_term r hr)
  let S1 : Finset ℂ := (Finset.range (n + 1)).image (fun s ↦ (q⁻¹) ^ s)
  let S2 : Finset ℂ := (Finset.range (n + 1)).image (fun s ↦ q ^ (s + 1))
  let S : Finset ℂ := S1 ∪ S2
  have hqinv1 : 1 < ‖q⁻¹‖ := by
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hq0)).mpr hq1
  have hS1_inj : Set.InjOn (fun s : ℕ ↦ (q⁻¹) ^ s) (Finset.range (n + 1)) := by
    intro s₁ _ s₂ _ h
    by_contra hne
    have hnorm : ‖(q⁻¹) ^ s₁‖ = ‖(q⁻¹) ^ s₂‖ := congrArg norm h
    rw [norm_pow, norm_pow] at hnorm
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (pow_lt_pow_right₀ hqinv1 hlt).ne hnorm
    · exact (pow_lt_pow_right₀ hqinv1 hlt).ne' hnorm
  have hS2_inj : Set.InjOn (fun s : ℕ ↦ q ^ (s + 1)) (Finset.range (n + 1)) := by
    intro s₁ _ s₂ _ h
    by_contra hne
    have hnorm : ‖q ^ (s₁ + 1)‖ = ‖q ^ (s₂ + 1)‖ := congrArg norm h
    rw [norm_pow, norm_pow] at hnorm
    have hQp : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (pow_lt_pow_right_of_lt_one₀ hQp hq1 (by omega)).ne' hnorm
    · exact (pow_lt_pow_right_of_lt_one₀ hQp hq1 (by omega)).ne hnorm
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨s₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨s₂, _, h⟩
    have h1 : 1 ≤ ‖(q⁻¹) ^ s₁‖ := by rw [norm_pow]; exact one_le_pow₀ hqinv1.le
    have h2 : ‖q ^ (s₂ + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [h] at h2
    linarith
  have hS_card : S.card = 2 * n + 2 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hS1_inj,
      Finset.card_image_of_injOn hS2_inj, Finset.card_range]
    omega
  have hqp_split_aux : ∀ s ∈ Finset.range (n + 1),
      (∏ k ∈ Finset.range (n + 1), (1 - q ^ (s + k + 1))) =
        TauCeti.qPochhammer q q (n + s + 1) / TauCeti.qPochhammer q q s := fun s _ ↦ by
    have hadd := TauCeti.qPochhammer_add q q s (n + 1)
    rw [show s + (n + 1) = n + s + 1 by omega, TauCeti.qPochhammer_def (q * q ^ s)] at hadd
    have hpr : (∏ k ∈ Finset.range (n + 1), (1 - q * q ^ s * q ^ k)) =
        ∏ k ∈ Finset.range (n + 1), (1 - q ^ (s + k + 1)) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [← pow_succ', ← pow_add]; congr 2; omega
    rw [hpr] at hadd
    exact eq_div_of_mul_eq (hqp_ne s) (by rw [mul_comm, ← hadd])
  have hPeval : ∀ x ∈ S, P.eval x = 0 := by
    intro x hx
    dsimp only [P]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.coe_evalRingHom,
      map_sum, sub_eq_zero]
    simp only [Polynomial.coe_evalRingHom]
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨s, hs_mem, rfl⟩
      have hs : s ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hs_mem)
      rw [Finset.sum_eq_single s]
      · dsimp only [term, c]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_one]
        rw [prod_q_inv_sub_pow hq0 n s hs]
        have hfac2 : (1 - q ^ (2 * s + 1)) * (q⁻¹) ^ s *
            (∏ k ∈ (Finset.range (n + 1)).erase s, ((q⁻¹) ^ s - q ^ (k + 1))) =
            (q⁻¹) ^ (s * (n + 1)) *
              (TauCeti.qPochhammer q q (n + s + 1) / TauCeti.qPochhammer q q s) := by
          have hterm_eq : ∀ k ∈ Finset.range (n + 1),
              (q⁻¹) ^ s - q ^ (k + 1) = (q⁻¹) ^ s * (1 - q ^ (s + k + 1)) := fun k _ ↦ by
            rw [show s + k + 1 = s + (k + 1) by omega]
            nth_rw 2 [pow_add]
            rw [mul_sub, mul_one, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, one_mul]
          have hprod_eq : (∏ k ∈ (Finset.range (n + 1)).erase s, ((q⁻¹) ^ s - q ^ (k + 1))) =
              (q⁻¹) ^ (s * n) *
                ∏ k ∈ (Finset.range (n + 1)).erase s, (1 - q ^ (s + k + 1)) := by
            rw [Finset.prod_congr rfl fun k hk ↦ hterm_eq k (Finset.erase_subset _ _ hk),
              Finset.prod_mul_distrib, Finset.prod_const,
              Finset.card_erase_of_mem hs_mem, Finset.card_range, Nat.add_sub_cancel, ← pow_mul]
          have hmul_erase : (1 - q ^ (2 * s + 1)) *
              ∏ k ∈ (Finset.range (n + 1)).erase s, (1 - q ^ (s + k + 1)) =
              ∏ k ∈ Finset.range (n + 1), (1 - q ^ (s + k + 1)) := by
            rw [show 2 * s + 1 = s + s + 1 by omega]
            exact Finset.mul_prod_erase (Finset.range (n + 1))
              (fun k ↦ 1 - q ^ (s + k + 1)) hs_mem
          rw [hprod_eq, show (1 - q ^ (2 * s + 1)) * (q⁻¹) ^ s * ((q⁻¹) ^ (s * n) *
              ∏ k ∈ (Finset.range (n + 1)).erase s, (1 - q ^ (s + k + 1))) =
              ((q⁻¹) ^ s * (q⁻¹) ^ (s * n)) * ((1 - q ^ (2 * s + 1)) *
              ∏ k ∈ (Finset.range (n + 1)).erase s, (1 - q ^ (s + k + 1))) by ring,
            hmul_erase, hqp_split_aux s hs_mem, ← pow_add, show s + s * n = s * (n + 1) by ring]
        have hre : (-1 : ℂ) ^ s * q ^ (s * (s + 1) / 2) /
            (TauCeti.qPochhammer q q (n - s) * TauCeti.qPochhammer q q (n + s + 1)) *
            (1 - q ^ (2 * s + 1)) * (q⁻¹) ^ s *
            ((-1 : ℂ) ^ s * (q⁻¹) ^ (s * (s + 1) / 2) *
              TauCeti.qPochhammer q q s * TauCeti.qPochhammer q q (n - s)) *
            (∏ k ∈ (Finset.range (n + 1)).erase s, ((q⁻¹) ^ s - q ^ (k + 1))) =
            (-1 : ℂ) ^ s * (-1 : ℂ) ^ s * (q ^ (s * (s + 1) / 2) * (q⁻¹) ^ (s * (s + 1) / 2)) *
              (TauCeti.qPochhammer q q (n - s) / TauCeti.qPochhammer q q (n - s)) *
              (TauCeti.qPochhammer q q s / TauCeti.qPochhammer q q (n + s + 1)) *
              ((1 - q ^ (2 * s + 1)) * (q⁻¹) ^ s *
                ∏ k ∈ (Finset.range (n + 1)).erase s, ((q⁻¹) ^ s - q ^ (k + 1))) := by ring
        rw [hre, hfac2, show (-1 : ℂ) ^ s * (-1 : ℂ) ^ s = 1 by rw [← mul_pow]; norm_num,
          show q ^ (s * (s + 1) / 2) * (q⁻¹) ^ (s * (s + 1) / 2) = 1 by
            rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow],
          div_self (hqp_ne (n - s))]
        field_simp [hqp_ne s, hqp_ne (n + s + 1)]
        rw [← pow_mul, mul_comm s (n + 1)]
      · intro r _ hne
        dsimp only [term]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_one]
        have hs_er : s ∈ (Finset.range (n + 1)).erase r := Finset.mem_erase.mpr ⟨hne.symm, hs_mem⟩
        have hzero : (∏ k ∈ (Finset.range (n + 1)).erase r, (1 - q ^ k * (q⁻¹) ^ s)) = 0 :=
          Finset.prod_eq_zero hs_er (by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow, sub_self])
        rw [hzero, mul_zero, zero_mul]
      · intro hs_not; exact (hs_not hs_mem).elim
    · rcases Finset.mem_image.mp hx2 with ⟨s, hs_mem, rfl⟩
      have hs : s ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hs_mem)
      rw [Finset.sum_eq_single s]
      · dsimp only [term, c]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_one]
        rw [prod_q_pow_sub_pow n s hs]
        have hfac1 : (1 - q ^ (2 * s + 1)) *
            (∏ k ∈ (Finset.range (n + 1)).erase s, (1 - q ^ k * q ^ (s + 1))) =
            TauCeti.qPochhammer q q (n + s + 1) / TauCeti.qPochhammer q q s := by
          have hpr : (∏ k ∈ (Finset.range (n + 1)).erase s, (1 - q ^ k * q ^ (s + 1))) =
              ∏ k ∈ (Finset.range (n + 1)).erase s, (1 - q ^ (s + k + 1)) :=
            Finset.prod_congr rfl fun k _ ↦ by
              rw [← pow_add, show k + (s + 1) = s + k + 1 by omega]
          have hmul_erase : (1 - q ^ (2 * s + 1)) *
              ∏ k ∈ (Finset.range (n + 1)).erase s, (1 - q ^ (s + k + 1)) =
              ∏ k ∈ Finset.range (n + 1), (1 - q ^ (s + k + 1)) := by
            rw [show 2 * s + 1 = s + s + 1 by omega]
            exact Finset.mul_prod_erase (Finset.range (n + 1))
              (fun k ↦ 1 - q ^ (s + k + 1)) hs_mem
          rw [hpr, hmul_erase, hqp_split_aux s hs_mem]
        have hre : (-1 : ℂ) ^ s * q ^ (s * (s + 1) / 2) /
            (TauCeti.qPochhammer q q (n - s) * TauCeti.qPochhammer q q (n + s + 1)) *
            (1 - q ^ (2 * s + 1)) * q ^ (s + 1) *
            (∏ k ∈ (Finset.range (n + 1)).erase s, (1 - q ^ k * q ^ (s + 1))) *
            ((-1 : ℂ) ^ s * q ^ (s * (s + 1) / 2) * q ^ ((s + 1) * (n - s)) *
              TauCeti.qPochhammer q q s * TauCeti.qPochhammer q q (n - s)) =
            (-1 : ℂ) ^ s * (-1 : ℂ) ^ s *
              (q ^ (s * (s + 1) / 2) * q ^ (s * (s + 1) / 2) * q ^ (s + 1) *
                q ^ ((s + 1) * (n - s))) *
              ((TauCeti.qPochhammer q q s * TauCeti.qPochhammer q q (n - s)) /
                (TauCeti.qPochhammer q q (n - s) * TauCeti.qPochhammer q q (n + s + 1))) *
              ((1 - q ^ (2 * s + 1)) *
                ∏ k ∈ (Finset.range (n + 1)).erase s, (1 - q ^ k * q ^ (s + 1))) := by ring
        rw [hre, hfac1, show (-1 : ℂ) ^ s * (-1 : ℂ) ^ s = 1 by rw [← mul_pow]; norm_num]
        have hexp : s * (s + 1) / 2 + s * (s + 1) / 2 + (s + 1) + (s + 1) * (n - s) =
            (s + 1) * (n + 1) := by
          obtain ⟨m, hm⟩ := two_dvd_mul_add_one_nat s
          rw [hm, Nat.mul_div_right m (by norm_num)]
          zify [hs] at hm ⊢
          nlinarith
        rw [one_mul, ← pow_add, ← pow_add, ← pow_add, hexp, pow_mul]
        field_simp [hqp_ne s, hqp_ne (n - s), hqp_ne (n + s + 1)]
      · intro r _ hne
        dsimp only [term]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_one]
        have hs_er : s ∈ (Finset.range (n + 1)).erase r := Finset.mem_erase.mpr ⟨hne.symm, hs_mem⟩
        have hzero : (∏ k ∈ (Finset.range (n + 1)).erase r, (q ^ (s + 1) - q ^ (k + 1))) = 0 :=
          Finset.prod_eq_zero hs_er (sub_self _)
        rw [hzero, mul_zero]
      · intro hs_not; exact (hs_not hs_mem).elim
  have hP0 : P = 0 := by
    by_contra hne
    have hsub : S ⊆ P.roots.toFinset := Finset.subset_iff.mpr fun x hx ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hPeval x hx))
    have hle := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    omega
  have heval := congrArg (Polynomial.eval b) hP0
  dsimp only [P, term, c] at heval
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
    ← Polynomial.coe_evalRingHom, map_sum, sub_eq_zero] at heval
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one] at heval
  exact heval

private lemma bailey_psi_finite {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 32) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), baileyAlphaPsi z r /
      (TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n - r) *
        TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n + r + 1))) =
    -z / TauCeti.qPochhammer (-z) (z ^ 2) (2 * n + 2) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hq0 : z ^ 4 ≠ 0 := pow_ne_zero 4 hz0
  have hq1 : ‖z ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num)
  have hpoly := bailey_psi_poly_eval hq0 hq1 n (-z)
  have h1k : ∀ k ∈ Finset.range (n + 1), 1 - (z ^ 4) ^ k * (-z) ≠ 0 := fun k _ h ↦ by
    have hlt : ‖(z ^ 4) ^ k * (-z)‖ < 1 := by
      rw [norm_mul, norm_pow, norm_neg, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg z)
        (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg z) hz1.le))).trans_lt hz1
    rw [← sub_eq_zero.mp h, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h2k : ∀ k ∈ Finset.range (n + 1), (-z) - (z ^ 4) ^ (k + 1) ≠ 0 := fun k _ h ↦ by
    have hlt : ‖(z ^ 4) ^ (k + 1)‖ < ‖-z‖ := by
      rw [norm_neg, norm_pow, norm_pow, ← pow_mul]
      simpa using pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hz0) hz1
        (show 1 < 4 * (k + 1) by omega)
    rw [sub_eq_zero.mp h] at hlt
    exact lt_irrefl _ hlt
  have hD_ne : (∏ k ∈ Finset.range (n + 1), (1 - (z ^ 4) ^ k * (-z))) *
      (∏ k ∈ Finset.range (n + 1), ((-z) - (z ^ 4) ^ (k + 1))) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr h1k) (Finset.prod_ne_zero_iff.mpr h2k)
  have hsplit_qp : TauCeti.qPochhammer (-z) (z ^ 2) (2 * n + 2) =
      TauCeti.qPochhammer (-z) (z ^ 4) (n + 1) *
        TauCeti.qPochhammer (-z ^ 3) (z ^ 4) (n + 1) := by
    clear hpoly h1k h2k hD_ne
    induction n with
    | zero =>
      simp only [mul_zero, zero_add, TauCeti.qPochhammer_one]
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]
      ring
    | succ m ih =>
      have ha1 : 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 := by omega
      rw [ha1, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih,
        TauCeti.qPochhammer_succ (-z) (z ^ 4) (m + 1),
        TauCeti.qPochhammer_succ (-z ^ 3) (z ^ 4) (m + 1)]
      have hp1 : (-z) * (z ^ 2) ^ (2 * m + 2) = (-z) * (z ^ 4) ^ (m + 1) := by
        rw [← pow_mul, ← pow_mul]; congr 2; ring
      have hp2 : (-z) * (z ^ 2) ^ (2 * m + 2 + 1) = (-z ^ 3) * (z ^ 4) ^ (m + 1) := by
        rw [← pow_mul, ← pow_mul]; ring
      rw [hp1, hp2]
      ring
  have hD_eq : (-z) ^ (n + 1) /
      ((∏ k ∈ Finset.range (n + 1), (1 - (z ^ 4) ^ k * (-z))) *
        (∏ k ∈ Finset.range (n + 1), ((-z) - (z ^ 4) ^ (k + 1)))) =
      1 / TauCeti.qPochhammer (-z) (z ^ 2) (2 * n + 2) := by
    rw [hsplit_qp, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
    have h1 : (∏ k ∈ Finset.range (n + 1), (1 - (z ^ 4) ^ k * (-z))) =
        ∏ k ∈ Finset.range (n + 1), (1 - (-z) * (z ^ 4) ^ k) :=
      Finset.prod_congr rfl fun k _ ↦ by ring
    have h2 : (∏ k ∈ Finset.range (n + 1), ((-z) - (z ^ 4) ^ (k + 1))) =
        (-z) ^ (n + 1) * ∏ k ∈ Finset.range (n + 1), (1 - (-z ^ 3) * (z ^ 4) ^ k) := by
      have hcard : (Finset.range (n + 1)).card = n + 1 := Finset.card_range _
      rw [show (-z) ^ (n + 1) = ∏ _k ∈ Finset.range (n + 1), (-z) by simp [hcard],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
      field_simp [hz0]
      ring
    rw [h1, h2]
    have hp1 : (∏ k ∈ Finset.range (n + 1), (1 - (-z) * (z ^ 4) ^ k)) ≠ 0 := by
      rw [← h1]; exact Finset.prod_ne_zero_iff.mpr h1k
    have hp2 : (∏ k ∈ Finset.range (n + 1), (1 - (-z ^ 3) * (z ^ 4) ^ k)) ≠ 0 := fun hz' ↦ by
      apply hD_ne
      rw [h1, h2, hz', mul_zero, mul_zero]
    field_simp [hp1, hp2, pow_ne_zero (n + 1) (neg_ne_zero.mpr hz0)]
  have hsum_div : (∑ r ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ r * (z ^ 4) ^ (r * (r + 1) / 2) /
        (TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n - r) *
          TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n + r + 1)) *
        (1 - (z ^ 4) ^ (2 * r + 1)) * (-z) *
        (∏ k ∈ (Finset.range (n + 1)).erase r, (1 - (z ^ 4) ^ k * (-z))) *
        (∏ k ∈ (Finset.range (n + 1)).erase r, ((-z) - (z ^ 4) ^ (k + 1)))) /
      ((∏ k ∈ Finset.range (n + 1), (1 - (z ^ 4) ^ k * (-z))) *
        (∏ k ∈ Finset.range (n + 1), ((-z) - (z ^ 4) ^ (k + 1)))) =
      ∑ r ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ r * z ^ (2 * r ^ 2 + 2 * r) * (1 - z ^ (8 * r + 4)) /
          ((1 + z ^ (4 * r + 1)) * (1 + z ^ (4 * r + 3)) *
            TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n - r) *
            TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n + r + 1)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hm1 : (∏ k ∈ Finset.range (n + 1), (1 - (z ^ 4) ^ k * (-z))) =
        (1 + z ^ (4 * r + 1)) *
          ∏ k ∈ (Finset.range (n + 1)).erase r, (1 - (z ^ 4) ^ k * (-z)) := by
      have hm := (Finset.mul_prod_erase (Finset.range (n + 1))
        (fun k ↦ 1 - (z ^ 4) ^ k * (-z)) hr).symm
      rw [hm, ← pow_mul]
      congr 1; ring
    have hm2 : (∏ k ∈ Finset.range (n + 1), ((-z) - (z ^ 4) ^ (k + 1))) =
        (-z) * (1 + z ^ (4 * r + 3)) *
          ∏ k ∈ (Finset.range (n + 1)).erase r, ((-z) - (z ^ 4) ^ (k + 1)) := by
      have hm := (Finset.mul_prod_erase (Finset.range (n + 1))
        (fun k ↦ (-z) - (z ^ 4) ^ (k + 1)) hr).symm
      rw [hm, ← pow_mul]
      have ha : (-z) - z ^ (4 * (r + 1)) = (-z) * (1 + z ^ (4 * r + 3)) := by
        rw [show 4 * (r + 1) = 1 + (4 * r + 3) by omega, pow_add]; ring
      rw [ha, mul_assoc]
    have hpe1 : (∏ k ∈ (Finset.range (n + 1)).erase r, (1 - (z ^ 4) ^ k * (-z))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦ h1k k (Finset.erase_subset _ _ hk)
    have hpe2 : (∏ k ∈ (Finset.range (n + 1)).erase r, ((-z) - (z ^ 4) ^ (k + 1))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦ h2k k (Finset.erase_subset _ _ hk)
    have h1a := add_zpow_ne_zero hz1 (m := 4 * r + 1) (by omega)
    have h3a := add_zpow_ne_zero hz1 (m := 4 * r + 3) (by omega)
    have hexp1 : 4 * (r * (r + 1) / 2) = 2 * r ^ 2 + 2 * r := by
      obtain ⟨m, hm⟩ := two_dvd_mul_add_one_nat r
      rw [hm, Nat.mul_div_right m (by norm_num)]
      nlinarith
    have hqp1 : TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n - r) ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 _
    have hqp2 : TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n + r + 1) ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 _
    set P1 := ∏ k ∈ (Finset.range (n + 1)).erase r, (1 - (z ^ 4) ^ k * (-z))
    set P2 := ∏ k ∈ (Finset.range (n + 1)).erase r, ((-z) - (z ^ 4) ^ (k + 1))
    rw [hm1, hm2]
    change ((-1 : ℂ) ^ r * (z ^ 4) ^ (r * (r + 1) / 2) /
          (TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n - r) *
            TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n + r + 1)) *
          (1 - (z ^ 4) ^ (2 * r + 1)) * (-z) * P1 * P2) /
        ((1 + z ^ (4 * r + 1)) * P1 * (-z * (1 + z ^ (4 * r + 3)) * P2)) = _
    rw [← pow_mul, ← pow_mul, hexp1, show 4 * (2 * r + 1) = 8 * r + 4 by omega]
    field_simp [hz0, hpe1, hpe2, h1a, h3a, hqp1, hqp2]
  have h1div := congrArg (· / ((∏ k ∈ Finset.range (n + 1), (1 - (z ^ 4) ^ k * (-z))) *
      (∏ k ∈ Finset.range (n + 1), ((-z) - (z ^ 4) ^ (k + 1))))) hpoly
  rw [hD_eq, hsum_div] at h1div
  have hmul_negz := congrArg (-z * ·) h1div
  rw [Finset.mul_sum] at hmul_negz
  symm
  calc -z / TauCeti.qPochhammer (-z) (z ^ 2) (2 * n + 2)
      = -z * (1 / TauCeti.qPochhammer (-z) (z ^ 2) (2 * n + 2)) := by ring
    _ = ∑ r ∈ Finset.range (n + 1),
          -z * ((-1 : ℂ) ^ r * z ^ (2 * r ^ 2 + 2 * r) * (1 - z ^ (8 * r + 4)) /
            ((1 + z ^ (4 * r + 1)) * (1 + z ^ (4 * r + 3)) *
              TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n - r) *
              TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n + r + 1))) := hmul_negz
    _ = ∑ r ∈ Finset.range (n + 1), baileyAlphaPsi z r /
          (TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n - r) *
            TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n + r + 1)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [baileyAlphaPsi_eq hz r, pow_succ (-1 : ℂ) r, pow_succ' z (2 * r ^ 2 + 2 * r), div_div,
          mul_assoc ((1 + z ^ (4 * r + 1)) * (1 + z ^ (4 * r + 3)))]
        ring

private lemma tsum_nat_pair_of_zero {g : ℕ → ℂ} (hg : Summable g) (hg0 : g 0 = 0) :
    (∑' m : ℕ, g m) = ∑' n : ℕ, (g (2 * n + 1) + g (2 * n + 2)) := by
  have h1 : (∑' m : ℕ, g m) = ∑' m : ℕ, g (m + 1) := by
    rw [hg.tsum_eq_zero_add, hg0, zero_add]
  have hg1 : Summable fun m : ℕ ↦ g (m + 1) := (summable_nat_add_iff 1).mpr hg
  let e' : ℕ × Bool ≃ ℕ :=
    { toFun := fun p ↦ if p.2 then 2 * p.1 + 1 else 2 * p.1
      invFun := fun m ↦ (m / 2, m % 2 = 1)
      left_inv := fun ⟨n, b⟩ ↦ by
        cases b
        · exact Prod.ext (by dsimp; omega) (by simp)
        · exact Prod.ext (by dsimp; omega) (by simp [Nat.add_mod])
      right_inv := fun m ↦ by
        by_cases h : m % 2 = 1
        · simp [h]; omega
        · simp [h]; omega }
  have hsum_prod : Summable fun p : ℕ × Bool ↦ g (e' p + 1) := e'.summable_iff.mpr hg1
  rw [h1, ← e'.tsum_eq (fun m ↦ g (m + 1)), hsum_prod.tsum_prod]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, Fintype.sum_bool]
  dsimp [e']
  rw [add_comm, show 2 * n + 1 + 1 = 2 * n + 2 by omega]

private lemma three_mul_tri_div_two_nat (r : ℕ) :
    3 * (r : ℤ) * ((r : ℤ) + 1) / 2 = ((3 * r * (r + 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨m, hm⟩ := two_dvd_mul_add_one_nat r
  have h1 : 3 * (r : ℤ) * ((r : ℤ) + 1) = 2 * (3 * (m : ℤ)) := by
    zify at hm; linear_combination 3 * hm
  have h2 : 3 * r * (r + 1) = 2 * (3 * m) := by linarith
  rw [h1, Int.mul_ediv_cancel_left _ (by norm_num), h2, Nat.mul_div_right _ (by norm_num)]
  push_cast
  rfl

private lemma three_mul_tri_neg_div_two (r : ℕ) :
    3 * (-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) + 1) / 2 =
      ((3 * r * (r + 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨m, hm⟩ := two_dvd_mul_add_one_nat r
  have h1 : 3 * (-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) + 1) = 2 * (3 * (m : ℤ)) := by
    zify at hm; push_cast; linear_combination 3 * hm
  have h2 : 3 * r * (r + 1) = 2 * (3 * m) := by linarith
  rw [h1, Int.mul_ediv_cancel_left _ (by norm_num), h2, Nat.mul_div_right _ (by norm_num)]
  push_cast
  rfl

private lemma four_mul_three_tri_div_two (r : ℕ) :
    4 * (3 * r * (r + 1) / 2) = 6 * r ^ 2 + 6 * r := by
  obtain ⟨m, hm⟩ := two_dvd_mul_add_one_nat r
  rw [show 3 * r * (r + 1) = 2 * (3 * m) by linarith, Nat.mul_div_right _ (by norm_num)]
  nlinarith

/-- Watson's bilateral partial-fraction expansion for `(z^4; z^4)_∞ * ψ(-z)` on
`z ≠ 0` with `‖z‖ < 1 / 32`. -/
theorem qPochhammerInf_mul_evalAt_mockThetaPsi_neg {z : ℂ} (hz0 : z ≠ 0)
    (hz : ‖z‖ < 1 / 32) :
    TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) * (mockThetaPsi ℂ).evalAt (-z) =
      -z * ∑' n : ℤ, (-1 : ℂ) ^ n * (z ^ 4) ^ (3 * n * (n + 1) / 2) /
        (1 - (-z) * (z ^ 4) ^ n) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hz4 : ‖z ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num)
  have hz4' : ‖‖z ^ 4‖‖ < 1 := by simpa using hz4
  have hqp4_ne : ∀ m : ℕ, TauCeti.qPochhammer (z ^ 4) (z ^ 4) m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hz4
  have hcz := norm_qPochhammerInf_le_norm_qPochhammer hz4 hz4
  have hpz : 0 < ‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖ :=
    norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz4' hz4')
  have hadd_ge : ∀ m : ℕ, 1 ≤ m → 1 - ‖z‖ ≤ ‖1 + z ^ m‖ := fun m hm ↦ by
    have h1 := norm_sub_norm_le (1 : ℂ) (-z ^ m)
    rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at h1
    have hpow : ‖z‖ ^ m ≤ ‖z‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg z) hz1.le hm
    linarith
  have h1z_pos : 0 < 1 - ‖z‖ := by linarith
  have halpha_bdd : ∀ r : ℕ, ‖baileyAlphaPsi z r‖ ≤ 2 / (1 - ‖z‖) := fun r ↦ by
    dsimp [baileyAlphaPsi]
    have h1 : ‖(-1 : ℂ) ^ (r + 1) * z ^ (2 * r ^ 2 + 2 * r + 1) / (1 + z ^ (4 * r + 1))‖ ≤
        1 / (1 - ‖z‖) := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      exact div_le_div₀ (by positivity) (pow_le_one₀ (norm_nonneg z) hz1.le) h1z_pos
        (hadd_ge (4 * r + 1) (by omega))
    have h2 : ‖(-1 : ℂ) ^ r * z ^ (2 * r ^ 2 + 6 * r + 4) / (1 + z ^ (4 * r + 3))‖ ≤
        1 / (1 - ‖z‖) := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      exact div_le_div₀ (by positivity) (pow_le_one₀ (norm_nonneg z) hz1.le) h1z_pos
        (hadd_ge (4 * r + 3) (by omega))
    exact (norm_add_le _ _).trans (by
      linarith [show 2 / (1 - ‖z‖) = 1 / (1 - ‖z‖) + 1 / (1 - ‖z‖) by ring])
  have hpsi_sum : Summable fun m : ℕ ↦
      if m = 0 then (0 : ℂ) else (-z) ^ (m ^ 2) / TauCeti.qPochhammer (-z) (z ^ 2) m := by
    have hz2' : ‖‖z ^ 2‖‖ < 1 := by simpa using hz2
    have hnegz : ‖-z‖ < 1 := by simpa using hz1
    have hcn := norm_qPochhammerInf_le_norm_qPochhammer hnegz hz2
    have hpn : 0 < ‖TauCeti.qPochhammerInf (‖z‖) (‖z ^ 2‖)‖ := by
      rw [← norm_neg z]
      exact norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz2'
        (by simpa using hnegz))
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left
        (1 / ‖TauCeti.qPochhammerInf (‖z‖) (‖z ^ 2‖)‖))
      fun m ↦ ?_
    split_ifs with hm
    · rw [norm_zero]; positivity
    · rw [norm_div, norm_pow, norm_neg]
      have hp : ‖z‖ ^ (m ^ 2) ≤ ‖z‖ ^ m :=
        pow_le_pow_of_le_one (norm_nonneg z) hz1.le (by nlinarith)
      have hcn' : ‖TauCeti.qPochhammerInf (‖z‖) (‖z ^ 2‖)‖ ≤
          ‖TauCeti.qPochhammer (-z) (z ^ 2) m‖ := by simpa [norm_neg] using hcn m
      rw [div_eq_mul_inv, mul_comm (1 / _), one_div]
      exact mul_le_mul hp (inv_anti₀ hpn hcn') (by positivity) (by positivity)
  have hpair : (mockThetaPsi ℂ).evalAt (-z) =
      ∑' n : ℕ, (-z ^ (4 * n * (n + 1) + 1)) / TauCeti.qPochhammer (-z) (z ^ 2) (2 * n + 2) := by
    rw [evalAt_mockThetaPsi (by simpa using hz)]
    have hsq : (-z) ^ 2 = z ^ 2 := by ring
    simp_rw [hsq]
    rw [tsum_nat_pair_of_zero hpsi_sum rfl]
    refine tsum_congr fun n ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, OfNat.ofNat_ne_zero]
    have hqp_step : TauCeti.qPochhammer (-z) (z ^ 2) (2 * n + 2) =
        TauCeti.qPochhammer (-z) (z ^ 2) (2 * n + 1) * (1 + z ^ (4 * n + 3)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_mul, show 2 * (2 * n + 1) = 4 * n + 2 by omega,
        show (-z) * z ^ (4 * n + 2) = -(z ^ (4 * n + 3)) by
          rw [show 4 * n + 3 = 1 + (4 * n + 2) by omega, pow_add]; ring,
        sub_neg_eq_add]
    have hq_ne1 : TauCeti.qPochhammer (-z) (z ^ 2) (2 * n + 1) ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ h ↦ by
        rw [← pow_mul, show (-z) * z ^ (2 * k) = -(z ^ (2 * k + 1)) by
          rw [show 2 * k + 1 = 1 + 2 * k by omega, pow_add]; ring] at h
        exact add_zpow_ne_zero hz1 (m := 2 * k + 1) (by omega)
          (by linear_combination -h)
    have hadd_ne := add_zpow_ne_zero hz1 (m := 4 * n + 3) (by omega)
    have hs1 : (-z) ^ ((2 * n + 1) ^ 2) = -(z ^ (4 * n * (n + 1) + 1)) := by
      have hexp : (2 * n + 1) ^ 2 = 4 * n * (n + 1) + 1 := by ring
      rw [neg_pow, Odd.neg_one_pow (⟨2 * n * (n + 1), by ring⟩), hexp]
      ring
    have hs2 : (-z) ^ ((2 * n + 2) ^ 2) = z ^ ((4 * n * (n + 1) + 1) + (4 * n + 3)) := by
      rw [neg_pow, Even.neg_one_pow (⟨2 * (n + 1) ^ 2, by ring⟩), one_mul]; congr 1; ring
    rw [hqp_step, hs1, hs2, pow_add]
    field_simp [hq_ne1, hadd_ne]
    ring
  let C : ℝ := (2 / (1 - ‖z‖)) /
    (‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖ *
      ‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖)
  have hs : Summable fun p : ℕ × ℕ ↦
      z ^ (4 * (p.1 + p.2) * ((p.1 + p.2) + 1)) * (baileyAlphaPsi z p.1 /
        (TauCeti.qPochhammer (z ^ 4) (z ^ 4) (p.1 + p.2 - p.1) *
          TauCeti.qPochhammer (z ^ 4) (z ^ 4) (p.1 + p.2 + p.1 + 1))) := by
    refine Summable.of_norm_bounded
      (summable_prod_mul_pow (C := C) (by positivity) (norm_nonneg z) hz1) fun ⟨r, m⟩ ↦ ?_
    rw [Nat.add_sub_cancel_left, norm_mul, norm_div, norm_mul, norm_pow]
    have h1 : ‖z‖ ^ (4 * (r + m) * (r + m + 1)) ≤ ‖z‖ ^ (r + m) :=
      pow_le_pow_of_le_one (norm_nonneg z) hz1.le (by nlinarith)
    calc ‖z‖ ^ (4 * (r + m) * (r + m + 1)) * (‖baileyAlphaPsi z r‖ /
            (‖TauCeti.qPochhammer (z ^ 4) (z ^ 4) m‖ *
              ‖TauCeti.qPochhammer (z ^ 4) (z ^ 4) (r + m + r + 1)‖))
        ≤ ‖z‖ ^ (r + m) * ((2 / (1 - ‖z‖)) /
            (‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖ *
              ‖TauCeti.qPochhammerInf (‖z ^ 4‖) (‖z ^ 4‖)‖)) :=
          mul_le_mul h1 (div_le_div₀ (by positivity) (halpha_bdd r) (mul_pos hpz hpz)
            (mul_le_mul (hcz m) (hcz (r + m + r + 1)) hpz.le (norm_nonneg _)))
            (by positivity) (by positivity)
      _ = C * ‖z‖ ^ (r + m) := by dsimp [C]; ring
  have hrew : (mockThetaPsi ℂ).evalAt (-z) =
      ∑' r : ℕ, baileyAlphaPsi z r * ∑' m : ℕ, z ^ (4 * (r + m) * (r + m + 1)) /
        (TauCeti.qPochhammer (z ^ 4) (z ^ 4) m *
          TauCeti.qPochhammer (z ^ 4) (z ^ 4) (2 * r + m + 1)) := by
    rw [hpair]
    have h1 : (∑' n : ℕ, (-z ^ (4 * n * (n + 1) + 1)) /
          TauCeti.qPochhammer (-z) (z ^ 2) (2 * n + 2)) =
        ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1),
          z ^ (4 * n * (n + 1)) * (baileyAlphaPsi z r /
            (TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n - r) *
              TauCeti.qPochhammer (z ^ 4) (z ^ 4) (n + r + 1))) := by
      refine tsum_congr fun n ↦ ?_
      rw [← Finset.mul_sum, bailey_psi_finite hz0 hz n, pow_add, pow_one]
      ring
    rw [h1, tsum_sum_range_succ_eq hs]
    refine tsum_congr fun r ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [Nat.add_sub_cancel_left]
    have hidx : r + m + r + 1 = 2 * r + m + 1 := by omega
    rw [hidx]; ring
  have hinner : ∀ r : ℕ, (∑' m : ℕ, z ^ (4 * (r + m) * (r + m + 1)) /
      (TauCeti.qPochhammer (z ^ 4) (z ^ 4) m *
        TauCeti.qPochhammer (z ^ 4) (z ^ 4) (2 * r + m + 1))) =
      z ^ (4 * r * (r + 1)) / TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) := fun r ↦ by
    have hzr_ne : TauCeti.qPochhammerInf (z ^ (8 * r + 8)) (z ^ 4) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz4
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega))
    have hdur := QCalculus.tsum_durfee (q := z ^ 4) (z := z ^ (8 * r + 8)) hz4 hzr_ne
    have hsplit_inf : TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) =
        TauCeti.qPochhammer (z ^ 4) (z ^ 4) (2 * r + 1) *
          TauCeti.qPochhammerInf (z ^ (8 * r + 8)) (z ^ 4) := by
      have harg : z ^ 4 * (z ^ 4) ^ (2 * r + 1) = z ^ (8 * r + 8) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [← harg]
      exact TauCeti.qPochhammerInf_eq_qPochhammer_mul hz4 (z ^ 4) (2 * r + 1)
    have hterm : (∑' m : ℕ, z ^ (4 * (r + m) * (r + m + 1)) /
        (TauCeti.qPochhammer (z ^ 4) (z ^ 4) m *
          TauCeti.qPochhammer (z ^ 4) (z ^ 4) (2 * r + m + 1))) =
        (z ^ (4 * r * (r + 1)) / TauCeti.qPochhammer (z ^ 4) (z ^ 4) (2 * r + 1)) *
          ∑' m : ℕ, (z ^ 4) ^ (m * (m - 1)) * (z ^ (8 * r + 8)) ^ m /
            (TauCeti.qPochhammer (z ^ 4) (z ^ 4) m *
              TauCeti.qPochhammer (z ^ (8 * r + 8)) (z ^ 4) m) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hqp_split : TauCeti.qPochhammer (z ^ 4) (z ^ 4) (2 * r + m + 1) =
          TauCeti.qPochhammer (z ^ 4) (z ^ 4) (2 * r + 1) *
            TauCeti.qPochhammer (z ^ (8 * r + 8)) (z ^ 4) m := by
        have hidx : 2 * r + m + 1 = (2 * r + 1) + m := by omega
        have harg : z ^ 4 * (z ^ 4) ^ (2 * r + 1) = z ^ (8 * r + 8) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hidx, ← harg]
        exact TauCeti.qPochhammer_add (z ^ 4) (z ^ 4) (2 * r + 1) m
      have hexp : 4 * (r + m) * (r + m + 1) =
          4 * r * (r + 1) + (4 * (m * (m - 1)) + (8 * r + 8) * m) := by
        cases m with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; nlinarith
      rw [hqp_split, hexp, pow_add, pow_add, ← pow_mul, ← pow_mul]
      field_simp [hqp4_ne m, hqp4_ne (2 * r + 1),
        show TauCeti.qPochhammer (z ^ (8 * r + 8)) (z ^ 4) m ≠ 0 from
          TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
            rw [← pow_mul, ← pow_add]
            have h1 : ‖z ^ (8 * r + 8 + 4 * k)‖ < 1 := by
              rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
            intro h; rw [h, norm_one] at h1; linarith]
    rw [hterm, hdur, hsplit_inf]
    field_simp [hqp4_ne (2 * r + 1), hzr_ne]
  have hinf4_ne : TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz4 hz4
  have hmul : TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) * (mockThetaPsi ℂ).evalAt (-z) =
      ∑' r : ℕ, baileyAlphaPsi z r * z ^ (4 * r * (r + 1)) := by
    rw [hrew, tsum_congr fun r ↦ by rw [hinner r], ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    field_simp [hinf4_ne]
  rw [hmul]
  have hsum_pos : Summable fun r : ℕ ↦
      (-1 : ℂ) ^ (r + 1) * z ^ (6 * r ^ 2 + 6 * r + 1) / (1 + z ^ (4 * r + 1)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left
      (1 / (1 - ‖z‖))) fun r ↦ ?_
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have hpow : ‖z‖ ^ (6 * r ^ 2 + 6 * r + 1) ≤ ‖z‖ ^ r :=
      pow_le_pow_of_le_one (norm_nonneg z) hz1.le (by nlinarith)
    rw [div_eq_mul_inv, mul_comm (1 / _), one_div]
    exact mul_le_mul hpow (inv_anti₀ h1z_pos (hadd_ge (4 * r + 1) (by omega))) (by positivity)
      (by positivity)
  have hsum_neg : Summable fun r : ℕ ↦
      (-1 : ℂ) ^ r * z ^ (6 * r ^ 2 + 10 * r + 4) / (1 + z ^ (4 * r + 3)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left
      (1 / (1 - ‖z‖))) fun r ↦ ?_
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have hpow : ‖z‖ ^ (6 * r ^ 2 + 10 * r + 4) ≤ ‖z‖ ^ r :=
      pow_le_pow_of_le_one (norm_nonneg z) hz1.le (by nlinarith)
    rw [div_eq_mul_inv, mul_comm (1 / _), one_div]
    exact mul_le_mul hpow (inv_anti₀ h1z_pos (hadd_ge (4 * r + 3) (by omega))) (by positivity)
      (by positivity)
  have hsplit_alpha : (∑' r : ℕ, baileyAlphaPsi z r * z ^ (4 * r * (r + 1))) =
      (∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * z ^ (6 * r ^ 2 + 6 * r + 1) / (1 + z ^ (4 * r + 1))) +
      (∑' r : ℕ, (-1 : ℂ) ^ r * z ^ (6 * r ^ 2 + 10 * r + 4) / (1 + z ^ (4 * r + 3))) := by
    rw [← hsum_pos.tsum_add hsum_neg]
    refine tsum_congr fun r ↦ ?_
    dsimp only [baileyAlphaPsi]
    rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    · rw [mul_assoc, ← pow_add]; congr 2; ring
    · rw [mul_assoc, ← pow_add]; congr 2; ring
  have hpos_term : ∀ r : ℕ,
      -z * ((-1 : ℂ) ^ (r : ℤ) * (z ^ 4) ^ (3 * (r : ℤ) * ((r : ℤ) + 1) / 2) /
        (1 - (-z) * (z ^ 4) ^ (r : ℤ))) =
      (-1 : ℂ) ^ (r + 1) * z ^ (6 * r ^ 2 + 6 * r + 1) / (1 + z ^ (4 * r + 1)) := fun r ↦ by
    rw [three_mul_tri_div_two_nat r, zpow_natCast, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul,
      four_mul_three_tri_div_two r, pow_succ (-1 : ℂ) r, pow_succ z (6 * r ^ 2 + 6 * r),
      show 1 - (-z) * z ^ (4 * r) = 1 + z ^ (4 * r + 1) by rw [pow_succ']; ring]
    ring
  have hneg_term : ∀ r : ℕ,
      -z * ((-1 : ℂ) ^ (-((r : ℤ) + 1)) *
          (z ^ 4) ^ (3 * (-((r : ℤ) + 1)) * (-((r : ℤ) + 1) + 1) / 2) /
          (1 - (-z) * (z ^ 4) ^ (-((r : ℤ) + 1)))) =
      (-1 : ℂ) ^ r * z ^ (6 * r ^ 2 + 10 * r + 4) / (1 + z ^ (4 * r + 3)) := fun r ↦ by
    have hcast : ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by push_cast; rfl
    have hsign : (-1 : ℂ) ^ (-((r + 1 : ℕ) : ℤ)) = -((-1 : ℂ) ^ r) := by
      rw [zpow_neg, zpow_natCast, pow_succ]
      have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
      exact inv_eq_of_mul_eq_one_left (by linear_combination hsq)
    rw [hcast, three_mul_tri_neg_div_two r, hsign, zpow_natCast, zpow_neg, zpow_natCast,
      ← pow_mul, ← pow_mul, four_mul_three_tri_div_two r]
    have h13 := add_zpow_ne_zero hz1 (m := 4 * r + 3) (by omega)
    have hz_pow1 : z ^ (4 * (r + 1)) = z * z ^ (4 * r + 3) := by
      rw [show 4 * (r + 1) = 1 + (4 * r + 3) by omega, pow_add, pow_one]
    have hz_pow2 : z ^ (6 * r ^ 2 + 10 * r + 4) =
        z * z ^ (6 * r ^ 2 + 6 * r) * z ^ (4 * r + 3) := by
      rw [show 6 * r ^ 2 + 10 * r + 4 = 1 + (6 * r ^ 2 + 6 * r) + (4 * r + 3) by ring,
        pow_add, pow_add, pow_one]
    rw [hz_pow1, hz_pow2]
    set w := z ^ (4 * r + 3)
    have hw0 : w ≠ 0 := pow_ne_zero _ hz0
    have h13' : 1 + w ≠ 0 := h13
    have hden : 1 - (-z) * (z * w)⁻¹ = (1 + w) / w := by
      field_simp [hz0, hw0]
      ring
    rw [hden]
    field_simp [hz0, hw0, h13']
  have hsum_pos' : Summable fun r : ℕ ↦
      -z * ((-1 : ℂ) ^ (r : ℤ) * (z ^ 4) ^ (3 * (r : ℤ) * ((r : ℤ) + 1) / 2) /
        (1 - (-z) * (z ^ 4) ^ (r : ℤ))) := hsum_pos.congr fun r ↦ (hpos_term r).symm
  have hsum_neg' : Summable fun r : ℕ ↦
      -z * ((-1 : ℂ) ^ (-((r : ℤ) + 1)) *
          (z ^ 4) ^ (3 * (-((r : ℤ) + 1)) * (-((r : ℤ) + 1) + 1) / 2) /
          (1 - (-z) * (z ^ 4) ^ (-((r : ℤ) + 1)))) :=
    hsum_neg.congr fun r ↦ (hneg_term r).symm
  have htsum_pos : (∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * z ^ (6 * r ^ 2 + 6 * r + 1) /
      (1 + z ^ (4 * r + 1))) =
      ∑' r : ℕ, -z * ((-1 : ℂ) ^ (r : ℤ) * (z ^ 4) ^ (3 * (r : ℤ) * ((r : ℤ) + 1) / 2) /
        (1 - (-z) * (z ^ 4) ^ (r : ℤ))) :=
    tsum_congr fun r ↦ (hpos_term r).symm
  have htsum_neg : (∑' r : ℕ, (-1 : ℂ) ^ r * z ^ (6 * r ^ 2 + 10 * r + 4) /
      (1 + z ^ (4 * r + 3))) =
      ∑' r : ℕ, -z * ((-1 : ℂ) ^ (-((r : ℤ) + 1)) *
        (z ^ 4) ^ (3 * (-((r : ℤ) + 1)) * (-((r : ℤ) + 1) + 1) / 2) /
        (1 - (-z) * (z ^ 4) ^ (-((r : ℤ) + 1)))) :=
    tsum_congr fun r ↦ (hneg_term r).symm
  rw [hsplit_alpha, htsum_pos, htsum_neg,
    ← tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦
      -z * ((-1 : ℂ) ^ n * (z ^ 4) ^ (3 * n * (n + 1) / 2) / (1 - (-z) * (z ^ 4) ^ n)))
      hsum_pos' hsum_neg',
    tsum_mul_left]

end BaileyPsi

end Papers.arxiv_2610_20135
