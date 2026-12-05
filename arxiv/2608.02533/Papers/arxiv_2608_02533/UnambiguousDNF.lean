module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Pabbaraju, "Optimal Unambiguous DNFs
   and Alon-Saks-Seymour", arXiv:2608.02533, https://arxiv.org/abs/2608.02533. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02533.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Unambiguous DNF Separation (Section 3, Theorem 1)

Formalization of Section 3 (`dnf.tex`), Theorem 1 (`thm:unambigous-dnf`), and the general
structural bounds `deg(f) ≤ UC₁(f)`, `#{sat terms} ≤ 2^w`, and `C₀(f) ≤ UC₁(f)²` from
Chirag Pabbaraju, *Optimal Unambiguous DNFs and Alon-Saks-Seymour* (`arXiv:2608.02533`).

## Main definitions

* `minRank`: the 1-indexed minimum image rank of a subset under a permutation of `Fin n`.
* `goodPermFamily`: a choice of bucket-pair bijections witnessing total prefix-set sum at most
  `10 * n` for every `(i, S)`.
* `pabbarajuPosSet`, `pabbarajuPrefixSet`, `pabbarajuNegSet`: the signed set-pair system.
* `pabbarajuDNF`, `pabbarajuFun`: the unambiguous DNF and Boolean function on `n²` variables.

## Main results

* `thm_unambiguous_dnf` (`thm:unambigous-dnf`): for all `n ≥ 2`, `UC₁(f) ≤ 11 * n` and
  `C₀(f) ≥ n * (n - ⌊n/2⌋ + 1)`.
* `degree_le_unambiguousOneCertComplexity`: `deg(f) ≤ UC₁(f)`.
* `card_satisfiable_terms_le_two_pow_width`: an unambiguous DNF of width `w` has at most `2^w`
  satisfiable terms.
* `zeroCertComplexity_le_unambiguousOneCertComplexity_sq`: `C₀(f) ≤ UC₁(f)²` (Göös 2015).
-/

public section

open Finset Cslib Cslib.QueryComplexity Cslib.Logic.PL Cslib.BitString

namespace Papers.arxiv_2608_02533

/-! ### Probabilistic existence of low-prefix-sum permutations -/

section ProbabilisticPerms

/-- The 1-indexed minimum value of `σ` on a subset `S ⊆ Fin n`, or `0` if `S` is empty. -/
@[expose] def minRank {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℕ :=
  if h : S.Nonempty then (S.image fun x => (σ x).val).min' (h.image _) + 1 else 0

theorem minRank_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Finset (Fin n)} (hS : S.Nonempty) :
    1 ≤ minRank σ S := by
  simp only [minRank, hS, ↓reduceDIte]
  omega

theorem minRank_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    minRank σ S ≤ n := by
  by_cases hS : S.Nonempty
  · simp only [minRank, hS, ↓reduceDIte]
    have hmem := Finset.min'_mem (S.image fun x => (σ x).val) (hS.image _)
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
    rw [← hx]
    exact (σ x).isLt
  · simp [minRank, hS]

theorem exists_mem_minRank {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Finset (Fin n)}
    (hS : S.Nonempty) : ∃ x ∈ S, (σ x).val + 1 = minRank σ S := by
  simp only [minRank, hS, ↓reduceDIte]
  have hmem := Finset.min'_mem (S.image fun x => (σ x).val) (hS.image _)
  obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp hmem
  exact ⟨x, hxS, by omega⟩

theorem minRank_le_val_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ S) : minRank σ S ≤ (σ x).val + 1 := by
  have hS : S.Nonempty := ⟨x, hx⟩
  simp only [minRank, hS, ↓reduceDIte]
  have hle : (S.image fun y => (σ y).val).min' (hS.image _) ≤ (σ x).val :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  omega

theorem lt_minRank_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Finset (Fin n)} (hS : S.Nonempty)
    (t : ℕ) : t < minRank σ S ↔ ∀ x ∈ S, t ≤ (σ x).val := by
  simp only [minRank, hS, ↓reduceDIte, Nat.lt_succ_iff, Finset.le_min'_iff, Finset.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- All image fibers `{σ : Perm (Fin n) | S.image σ = B}` for `#B = #S` have equal cardinality. -/
private theorem card_perm_image_eq {n : ℕ} {S B : Finset (Fin n)} (hcard : B.card = S.card) :
    #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) => S.image σ = B) =
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) => S.image σ = S) := by
  classical
  have hcompl : Sᶜ.card = Bᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  have heS : Nonempty (S ≃ B) :=
    Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hcard])
  have heC : Nonempty (({x : Fin n // x ∈ Sᶜ}) ≃ ({x : Fin n // x ∈ Bᶜ})) :=
    Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hcompl])
  obtain ⟨eS⟩ := heS
  obtain ⟨eC⟩ := heC
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr eS
        ((Equiv.subtypeEquivRight fun x => by simp).symm.trans
          (eC.trans (Equiv.subtypeEquivRight fun x => by simp)))).trans
        (Equiv.sumCompl (· ∈ B)))
  have hτ : S.image τ = B := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : τ x = (eS ⟨x, hx⟩).val := by
        simp [τ, Equiv.sumCompl_symm_apply_of_pos hx]
      rw [this]
      exact (eS ⟨x, hx⟩).2
    · intro hy
      refine ⟨(eS.symm ⟨y, hy⟩).val, (eS.symm ⟨y, hy⟩).2, ?_⟩
      simp [τ, Equiv.sumCompl_symm_apply_of_pos (eS.symm ⟨y, hy⟩).2]
  have himg_mul : ∀ (α β : Equiv.Perm (Fin n)), S.image (⇑(α * β)) = (S.image (⇑β)).image (⇑α) := by
    intro α β
    ext z
    simp [Finset.mem_image]
  refine Finset.card_bij (fun (σ : Equiv.Perm (Fin n)) _ => τ⁻¹ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [himg_mul, hσ, ← hτ, ← himg_mul, inv_mul_cancel]
    ext z
    simp
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨τ * σ, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [himg_mul, hσ, hτ]

/-- The tail probability of `minRank σ S` over a uniformly random permutation `σ : Perm (Fin n)`
equals `((n - t).choose k) / (n.choose k)`. -/
private theorem card_perm_lt_minRank_mul {n k t : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    (hk : 1 ≤ k) :
    (#(Finset.univ.filter fun σ : Equiv.Perm (Fin n) => t < minRank σ S) : ℚ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℚ) =
      ((n - t).choose k : ℚ) / (n.choose k : ℚ) := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let F : ℕ := #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) => S.image σ = S)
  have hFpos : 0 < F := Finset.card_pos.mpr ⟨1, by simp⟩
  have htotal : Fintype.card (Equiv.Perm (Fin n)) = n.choose k * F := by
    have hmap : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        S.image (⇑σ) ∈ (Finset.univ : Finset (Fin n)).powersetCard k := fun σ _ => by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ σ.injective, hS]⟩
    have hfib := Finset.card_eq_sum_card_fiberwise hmap
    rw [Finset.card_univ] at hfib
    rw [hfib]
    have hconst : ∀ B ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) => S.image (⇑σ) = B) = F := fun B hB =>
      card_perm_image_eq ((Finset.mem_powersetCard.mp hB).2.trans hS.symm)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  let T : Finset (Fin n) := Finset.univ.filter fun y : Fin n => t ≤ y.val
  have hTcard : T.card = n - t := by
    have heq : T.image Fin.val = Finset.Ico t n := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico, T]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, y.isLt⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨a, h2⟩, h1, rfl⟩
    rw [← Finset.card_image_of_injective T Fin.val_injective, heq, Nat.card_Ico]
  have hsub : #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) => t < minRank σ S) =
      (n - t).choose k * F := by
    let A : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) => t < minRank σ S
    have hmap : ∀ σ ∈ A, S.image (⇑σ) ∈ T.powersetCard k := fun σ hσ => by
      rw [Finset.mem_powersetCard]
      have hlt := (lt_minRank_iff σ hSne t).mp (Finset.mem_filter.mp hσ).2
      refine ⟨fun y hy => ?_, by rw [Finset.card_image_of_injective _ σ.injective, hS]⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt x hx⟩
    have hfib := Finset.card_eq_sum_card_fiberwise hmap
    rw [hfib]
    have hconst : ∀ B ∈ T.powersetCard k,
        #(A.filter fun σ : Equiv.Perm (Fin n) => S.image (⇑σ) = B) = F := fun B hB => by
      have hBT : B ⊆ T := (Finset.mem_powersetCard.mp hB).1
      have hBc : B.card = k := (Finset.mem_powersetCard.mp hB).2
      have hfilt : A.filter (fun σ : Equiv.Perm (Fin n) => S.image (⇑σ) = B) =
          Finset.univ.filter fun σ : Equiv.Perm (Fin n) => S.image (⇑σ) = B := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, and_iff_right_iff_imp]
        intro hSB
        rw [lt_minRank_iff σ hSne t]
        intro x hx
        have hmem : σ x ∈ T := hBT (hSB ▸ Finset.mem_image_of_mem _ hx)
        exact (Finset.mem_filter.mp hmem).2
      rw [hfilt]
      exact card_perm_image_eq (hBc.trans hS.symm)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hTcard,
      smul_eq_mul]
  rw [htotal, hsub]
  have hFne : (F : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Consecutive binomial ratio bound: when `1 ≤ k` and `3 * k ≥ n`,
`((n - (t + 1)).choose k) ≤ (2 / 3) * ((n - t).choose k)`. -/
private theorem choose_sub_succ_le_two_thirds {n k : ℕ} (hk : 1 ≤ k) (h3k : n ≤ 3 * k) (t : ℕ) :
    ((n - (t + 1)).choose k : ℚ) ≤ (2 / 3 : ℚ) * ((n - t).choose k : ℚ) := by
  by_cases h : k < n - t
  · set m := n - t - 1
    have hm1 : n - t = m + 1 := by omega
    have hm2 : n - (t + 1) = m := by omega
    rw [hm1, hm2]
    have hid : m.choose k * (m + 1) = (m + 1).choose k * (m + 1 - k) := by
      have hk' : k ≤ m := by omega
      have hmul : m.choose k * (Nat.factorial k * Nat.factorial (m - k)) = Nat.factorial m := by
        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk']
      have hmul2 : (m + 1).choose k * (Nat.factorial k * Nat.factorial (m + 1 - k)) =
          Nat.factorial (m + 1) := by
        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m + 1)]
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      have hfac : Nat.factorial (m + 1 - k) = (m + 1 - k) * Nat.factorial (m - k) := by
        rw [hsub, Nat.factorial_succ]
      have hpos : 0 < Nat.factorial k * Nat.factorial (m - k) := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc m.choose k * (m + 1) * (Nat.factorial k * Nat.factorial (m - k))
          = (m + 1) * (m.choose k * (Nat.factorial k * Nat.factorial (m - k))) := by ring
        _ = (m + 1) * Nat.factorial m := by rw [hmul]
        _ = Nat.factorial (m + 1) := (Nat.factorial_succ m).symm
        _ = (m + 1).choose k * (Nat.factorial k * Nat.factorial (m + 1 - k)) := hmul2.symm
        _ = (m + 1).choose k * (Nat.factorial k * ((m + 1 - k) * Nat.factorial (m - k))) := by
            rw [hfac]
        _ = (m + 1).choose k * (m + 1 - k) * (Nat.factorial k * Nat.factorial (m - k)) := by ring
    have hidq : (m.choose k : ℚ) * (m + 1 : ℚ) =
        ((m + 1).choose k : ℚ) * ((m + 1 - k : ℕ) : ℚ) := by
      exact_mod_cast hid
    have hbound : 3 * (m + 1 - k) ≤ 2 * (m + 1) := by omega
    have hboundq : (3 : ℚ) * ((m + 1 - k : ℕ) : ℚ) ≤ 2 * (m + 1 : ℚ) := by
      exact_mod_cast hbound
    have hmpos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
    have hch : (0 : ℚ) ≤ ((m + 1).choose k : ℚ) := by positivity
    nlinarith
  · have hzero : (n - (t + 1)).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero]
    positivity

private theorem tail_ratio_le_pow {n k : ℕ} (hk : 1 ≤ k) (h3k : n ≤ 3 * k) (hkn : k ≤ n) (t : ℕ) :
    ((n - t).choose k : ℚ) / (n.choose k : ℚ) ≤ (2 / 3 : ℚ) ^ t := by
  induction t with
  | zero =>
    have hpos : (0 : ℚ) < (n.choose k : ℚ) := by exact_mod_cast Nat.choose_pos hkn
    simp [div_self hpos.ne']
  | succ t ih =>
    have hpos : (0 : ℚ) < (n.choose k : ℚ) := by exact_mod_cast Nat.choose_pos hkn
    calc ((n - (t + 1)).choose k : ℚ) / (n.choose k : ℚ)
        ≤ ((2 / 3 : ℚ) * ((n - t).choose k : ℚ)) / (n.choose k : ℚ) := by
          gcongr
          exact choose_sub_succ_le_two_thirds hk h3k t
      _ = (2 / 3 : ℚ) * (((n - t).choose k : ℚ) / (n.choose k : ℚ)) := by ring
      _ ≤ (2 / 3 : ℚ) * (2 / 3 : ℚ) ^ t := by gcongr
      _ = (2 / 3 : ℚ) ^ (t + 1) := by ring

private theorem pow_seven_sixths_eq_sum (m : ℕ) (hm : 1 ≤ m) :
    (7 / 6 : ℚ) ^ m = 7 / 6 + (1 / 6 : ℚ) * ∑ t ∈ Finset.Ico 1 m, (7 / 6 : ℚ) ^ t := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp
    · rw [Finset.sum_Ico_succ_top hm', mul_add, ← add_assoc, ← ih hm']
      ring

private theorem sum_Ico_seven_ninths_le (n : ℕ) :
    ∑ t ∈ Finset.Ico 1 n, (7 / 9 : ℚ) ^ t ≤ 7 / 2 := by
  suffices h : (2 / 9 : ℚ) * ∑ t ∈ Finset.Ico 1 n, (7 / 9 : ℚ) ^ t ≤ 7 / 9 by linarith
  rcases le_or_gt n 1 with hn | hn
  · rw [Finset.Ico_eq_empty_of_le hn]
    norm_num
  · have htel : ∀ m : ℕ, 1 < m →
        (2 / 9 : ℚ) * ∑ t ∈ Finset.Ico 1 m, (7 / 9 : ℚ) ^ t =
          (7 / 9 : ℚ) - (7 / 9 : ℚ) ^ m := by
      intro m
      induction m with
      | zero => intro hm; omega
      | succ m ih =>
        intro hm
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hm'
        · norm_num
        · rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih hm']
          ring
    rw [htel n hn]
    have hnn : (0 : ℚ) ≤ (7 / 9 : ℚ) ^ n := by positivity
    linarith

/-- Moment-generating-function bound: the average of `(7/6)^(minRank σ S)` over `Perm (Fin n)` is
at most `2`. -/
private theorem sum_pow_minRank_le {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)}
    (hS : S.card = n / 2) :
    ∑ σ : Equiv.Perm (Fin n), (7 / 6 : ℚ) ^ (minRank σ S) ≤
      2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
  classical
  set k := n / 2
  have hk : 1 ≤ k := by omega
  have h3k : n ≤ 3 * k := by omega
  have hkn : k ≤ n := by omega
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hNpos : (0 : ℚ) < (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
    have : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    exact_mod_cast this
  rw [← div_le_iff₀ hNpos]
  have hsplit : ∑ σ : Equiv.Perm (Fin n), (7 / 6 : ℚ) ^ (minRank σ S) =
      ∑ σ : Equiv.Perm (Fin n),
        (7 / 6 + (1 / 6 : ℚ) *
          ∑ t ∈ Finset.Ico 1 n, if t < minRank σ S then (7 / 6 : ℚ) ^ t else 0) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pow_seven_sixths_eq_sum _ (minRank_pos σ hSne)]
    congr 2
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_Ico, Finset.mem_filter]
    have hle := minRank_le σ S
    omega
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∑ t ∈ Finset.Ico 1 n, ∑ σ : Equiv.Perm (Fin n),
      (if t < minRank σ S then (7 / 6 : ℚ) ^ t else 0) =
      ∑ t ∈ Finset.Ico 1 n,
        (7 / 6 : ℚ) ^ t *
          (#(Finset.univ.filter fun σ : Equiv.Perm (Fin n) => t < minRank σ S) : ℚ) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hinner, add_div, mul_div_cancel_left₀ _ hNpos.ne', mul_div_assoc, Finset.sum_div]
  have hterm : ∀ t ∈ Finset.Ico 1 n,
      (7 / 6 : ℚ) ^ t *
          (#(Finset.univ.filter fun σ : Equiv.Perm (Fin n) => t < minRank σ S) : ℚ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≤ (7 / 9 : ℚ) ^ t := by
    intro t _
    rw [mul_div_assoc, card_perm_lt_minRank_mul hS hk]
    calc (7 / 6 : ℚ) ^ t * (((n - t).choose k : ℚ) / (n.choose k : ℚ))
        ≤ (7 / 6 : ℚ) ^ t * (2 / 3 : ℚ) ^ t := by
          gcongr
          exact tail_ratio_le_pow hk h3k hkn t
      _ = (7 / 9 : ℚ) ^ t := by rw [← mul_pow]; norm_num
  have hsum : ∑ t ∈ Finset.Ico 1 n,
      (7 / 6 : ℚ) ^ t *
          (#(Finset.univ.filter fun σ : Equiv.Perm (Fin n) => t < minRank σ S) : ℚ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≤ 7 / 2 :=
    (Finset.sum_le_sum hterm).trans (sum_Ico_seven_ninths_le n)
  linarith

/-- For every `n ≥ 2`, there exists a family of `n - 1` permutations of `Fin n` such that every
`⌊n/2⌋`-subset `S ⊆ Fin n` has total minimum-rank sum at most `10 * n`. -/
theorem exists_good_perm_tuple {n : ℕ} (hn : 2 ≤ n) :
    ∃ σs : Fin (n - 1) → Equiv.Perm (Fin n),
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n / 2),
        ∑ r : Fin (n - 1), minRank (σs r) S ≤ 10 * n := by
  classical
  set k := n / 2
  set Ω := Fin (n - 1) → Equiv.Perm (Fin n)
  let bad (S : Finset (Fin n)) : Finset Ω :=
    Finset.univ.filter fun σs => 10 * n < ∑ r : Fin (n - 1), minRank (σs r) S
  have hmarkov : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ((bad S).card : ℚ) * (7 / 6 : ℚ) ^ (10 * n) ≤
        (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) ^ (n - 1) := by
    intro S hS
    have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have h1 : ((bad S).card : ℚ) * (7 / 6 : ℚ) ^ (10 * n) ≤
        ∑ σs ∈ bad S, (7 / 6 : ℚ) ^ (∑ r : Fin (n - 1), minRank (σs r) S) := by
      have hconst : ((bad S).card : ℚ) * (7 / 6 : ℚ) ^ (10 * n) =
          ∑ _σs ∈ bad S, (7 / 6 : ℚ) ^ (10 * n) := by simp
      rw [hconst]
      refine Finset.sum_le_sum fun σs hσs => ?_
      have hgt : 10 * n < ∑ r : Fin (n - 1), minRank (σs r) S := (Finset.mem_filter.mp hσs).2
      exact pow_le_pow_right₀ (by norm_num) hgt.le
    have h2 : ∑ σs ∈ bad S, (7 / 6 : ℚ) ^ (∑ r : Fin (n - 1), minRank (σs r) S) ≤
        ∑ σs : Ω, (7 / 6 : ℚ) ^ (∑ r : Fin (n - 1), minRank (σs r) S) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    have h3 : ∑ σs : Ω, (7 / 6 : ℚ) ^ (∑ r : Fin (n - 1), minRank (σs r) S) =
        ∏ _r : Fin (n - 1), ∑ σ : Equiv.Perm (Fin n), (7 / 6 : ℚ) ^ (minRank σ S) := by
      calc ∑ σs : Ω, (7 / 6 : ℚ) ^ (∑ r : Fin (n - 1), minRank (σs r) S)
          = ∑ σs : Ω, ∏ r : Fin (n - 1), (7 / 6 : ℚ) ^ (minRank (σs r) S) := by
            refine Finset.sum_congr rfl fun σs _ => ?_
            rw [Finset.prod_pow_eq_pow_sum]
        _ = ∏ _r : Fin (n - 1), ∑ σ : Equiv.Perm (Fin n), (7 / 6 : ℚ) ^ (minRank σ S) := by
            exact (Fintype.prod_sum fun (_ : Fin (n - 1)) (σ : Equiv.Perm (Fin n)) =>
              (7 / 6 : ℚ) ^ (minRank σ S)).symm
    have h4 : ∏ _r : Fin (n - 1), ∑ σ : Equiv.Perm (Fin n), (7 / 6 : ℚ) ^ (minRank σ S) ≤
        (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) ^ (n - 1) := by
      have hle_each : ∑ σ : Equiv.Perm (Fin n), (7 / 6 : ℚ) ^ (minRank σ S) ≤
          2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := sum_pow_minRank_le hn hSc
      have hnn : 0 ≤ ∑ σ : Equiv.Perm (Fin n), (7 / 6 : ℚ) ^ (minRank σ S) :=
        Finset.sum_nonneg fun _ _ => by positivity
      calc ∏ _r : Fin (n - 1), ∑ σ : Equiv.Perm (Fin n), (7 / 6 : ℚ) ^ (minRank σ S)
          = (∑ σ : Equiv.Perm (Fin n), (7 / 6 : ℚ) ^ (minRank σ S)) ^ (n - 1) := by simp
        _ ≤ (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) ^ (n - 1) :=
            pow_le_pow_left₀ hnn hle_each _
    exact h1.trans (h2.trans (h3.trans_le h4))
  let allBad : Finset Ω := ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion bad
  have hcard_lt : allBad.card < Fintype.card Ω := by
    have hpow_pos : (0 : ℚ) < (7 / 6 : ℚ) ^ (10 * n) := by positivity
    suffices hq : (allBad.card : ℚ) * (7 / 6 : ℚ) ^ (10 * n) <
        (Fintype.card Ω : ℚ) * (7 / 6 : ℚ) ^ (10 * n) by
      exact_mod_cast lt_of_mul_lt_mul_right hq hpow_pos.le
    have h1 : (allBad.card : ℚ) ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ((bad S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : (allBad.card : ℚ) * (7 / 6 : ℚ) ^ (10 * n) ≤
        (n.choose k : ℚ) * (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) ^ (n - 1) := by
      calc (allBad.card : ℚ) * (7 / 6 : ℚ) ^ (10 * n)
          ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((bad S).card : ℚ)) *
              (7 / 6 : ℚ) ^ (10 * n) := by gcongr
        _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ((bad S).card : ℚ) * (7 / 6 : ℚ) ^ (10 * n) := Finset.sum_mul _ _ _
        _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) ^ (n - 1) :=
            Finset.sum_le_sum hmarkov
        _ = (n.choose k : ℚ) * (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) ^ (n - 1) := by
            simp [Finset.card_powersetCard]
    have hchoose : (n.choose k : ℚ) ≤ (2 : ℚ) ^ n := by
      exact_mod_cast Nat.choose_le_two_pow n k
    have htwo : (2 : ℚ) ^ (n - 1) < (2 : ℚ) ^ n :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hfour : (4 : ℚ) ^ n ≤ (7 / 6 : ℚ) ^ (10 * n) := by
      rw [pow_mul]
      gcongr
      norm_num
    have hcardΩ : (Fintype.card Ω : ℚ) = (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ^ (n - 1) := by
      simp only [Ω, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hΩpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := by
      have : 0 < Fintype.card Ω := Fintype.card_pos
      exact_mod_cast this
    calc (allBad.card : ℚ) * (7 / 6 : ℚ) ^ (10 * n)
        ≤ (n.choose k : ℚ) * (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) ^ (n - 1) := h2
      _ = (n.choose k : ℚ) * (2 : ℚ) ^ (n - 1) * (Fintype.card Ω : ℚ) := by
          rw [mul_pow, hcardΩ]; ring
      _ < (2 : ℚ) ^ n * (2 : ℚ) ^ n * (Fintype.card Ω : ℚ) := by
          have hpos2 : (0 : ℚ) < (2 : ℚ) ^ (n - 1) := by positivity
          have hprod : (n.choose k : ℚ) * (2 : ℚ) ^ (n - 1) < (2 : ℚ) ^ n * (2 : ℚ) ^ n := by
            calc (n.choose k : ℚ) * (2 : ℚ) ^ (n - 1)
                ≤ (2 : ℚ) ^ n * (2 : ℚ) ^ (n - 1) := by gcongr
              _ < (2 : ℚ) ^ n * (2 : ℚ) ^ n := by gcongr
          exact mul_lt_mul_of_pos_right hprod hΩpos
      _ = (Fintype.card Ω : ℚ) * (4 : ℚ) ^ n := by rw [← mul_pow]; norm_num; ring
      _ ≤ (Fintype.card Ω : ℚ) * (7 / 6 : ℚ) ^ (10 * n) := by gcongr
  have hne : (Finset.univ \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ allBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨σs, hσs⟩ := hne
  have hnotbad : σs ∉ allBad := (Finset.mem_sdiff.mp hσs).2
  refine ⟨σs, fun S hS => ?_⟩
  by_contra hgt
  push Not at hgt
  exact hnotbad (Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩)

/-- Explicit bijection between `{j : Fin n // j ≠ i}` and `Fin (n - 1)` for `n ≥ 1`. -/
private def eraseEquiv {n : ℕ} (i : Fin n) :
    {j : Fin n // j ≠ i} ≃ Fin (n - 1) where
  toFun x := ⟨if x.val.val < i.val then x.val.val else x.val.val - 1, by
    have hne : x.val.val ≠ i.val := fun h => x.2 (Fin.ext h)
    split_ifs <;> omega⟩
  invFun r := ⟨⟨if r.val < i.val then r.val else r.val + 1, by split_ifs <;> omega⟩, by
    intro h
    have := congrArg Fin.val h
    dsimp only at this
    split_ifs at this <;> omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have hne : x.val.val ≠ i.val := fun h => x.2 (Fin.ext h)
    dsimp only
    split_ifs <;> omega
  right_inv r := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega

/-- For every `n ≥ 2`, there exists a family of bijections `π i j : Perm (Fin n)` (for ordered
pairs `i, j : Fin n`) such that for every bucket `i` and every `⌊n/2⌋`-subset `S ⊆ Fin n`,
`∑ j ∈ univ.erase i, minRank (π i j) S ≤ 10 * n`. -/
theorem exists_good_bucket_perms {n : ℕ} (hn : 2 ≤ n) :
    ∃ π : Fin n → Fin n → Equiv.Perm (Fin n),
      ∀ (i : Fin n), ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n / 2),
        ∑ j ∈ Finset.univ.erase i, minRank (π i j) S ≤ 10 * n := by
  obtain ⟨σs, hσs⟩ := exists_good_perm_tuple hn
  let π : Fin n → Fin n → Equiv.Perm (Fin n) := fun i j =>
    if h : j ≠ i then σs (eraseEquiv i ⟨j, h⟩) else 1
  refine ⟨π, fun i S hS => ?_⟩
  have hsum : ∑ j ∈ Finset.univ.erase i, minRank (π i j) S =
      ∑ r : Fin (n - 1), minRank (σs r) S := by
    refine Finset.sum_bij (fun j hj => eraseEquiv i ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ h
      have := (eraseEquiv i).injective h
      exact congrArg Subtype.val this
    · intro r _
      let j := (eraseEquiv i).symm r
      exact ⟨j.val, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, by simp [j]⟩
    · intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [π, hne]
  rw [hsum]
  exact hσs S hS

end ProbabilisticPerms

/-! ### Signed set-pair system and the optimal unambiguous DNF -/

section SignedSetPairSystem

/-- Chosen good bucket-pair bijections `π i j : Perm (Fin n)` for `n ≥ 2`. -/
noncomputable def goodPermFamily (n : ℕ) (hn : 2 ≤ n) : Fin n → Fin n → Equiv.Perm (Fin n) :=
  (exists_good_bucket_perms hn).choose

theorem goodPermFamily_sum_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {S : Finset (Fin n)}
    (hS : S.card = n / 2) :
    ∑ j ∈ Finset.univ.erase i, minRank (goodPermFamily n hn i j) S ≤ 10 * n :=
  (exists_good_bucket_perms hn).choose_spec i S
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩)

/-- Canonical embedding of bucket `i` (`Fin n`) into `Fin (n * n)`. -/
@[expose] def bucketEmb (n : ℕ) (i : Fin n) : Fin n ↪ Fin (n * n) where
  toFun u := finProdFinEquiv (i, u)
  inj' _ _ h := (Prod.mk.inj (finProdFinEquiv.injective h)).2

theorem bucketEmb_disjoint {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Finset (Fin n)) : Disjoint (A.map (bucketEmb n i)) (B.map (bucketEmb n j)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h1
  obtain ⟨v, _, hv⟩ := Finset.mem_map.mp h2
  have := Prod.mk.inj (finProdFinEquiv.injective hv)
  exact hij this.1.symm

/-- The positive set `P_{i, S}` in `Fin (n * n)` corresponding to `S ⊆ B_i`. -/
@[expose] def pabbarajuPosSet (n : ℕ) (i : Fin n) (S : Finset (Fin n)) : Finset (Fin (n * n)) :=
  S.map (bucketEmb n i)

/-- The cross-bucket prefix set `A_{i, j}(S) ⊆ B_j` (elements of `B_j` whose `π j i`-rank is at
most `minRank (π i j) S`). -/
@[expose] def pabbarajuPrefixSet (n : ℕ) (π : Fin n → Fin n → Equiv.Perm (Fin n))
    (i j : Fin n) (S : Finset (Fin n)) : Finset (Fin (n * n)) :=
  (Finset.univ.filter fun y : Fin n => (π j i y).val + 1 ≤ minRank (π i j) S).map (bucketEmb n j)

/-- The negative set `N_{i, S}`: complement `(B_i \ S)` together with all cross-bucket prefix
sets `A_{i, j}(S)` for `j ≠ i`. -/
@[expose] def pabbarajuNegSet (n : ℕ) (π : Fin n → Fin n → Equiv.Perm (Fin n))
    (i : Fin n) (S : Finset (Fin n)) : Finset (Fin (n * n)) :=
  (Finset.univ \ S).map (bucketEmb n i) ∪
    (Finset.univ.erase i).biUnion fun j => pabbarajuPrefixSet n π i j S

theorem card_pabbarajuPosSet (n : ℕ) (i : Fin n) (S : Finset (Fin n)) :
    (pabbarajuPosSet n i S).card = S.card :=
  Finset.card_map _

/-- Product over `pabbarajuPosSet n i S` pulls back along `bucketEmb n i`. -/
theorem prod_pabbarajuPosSet {α : Type*} [CommMonoid α] (n : ℕ) (i : Fin n) (S : Finset (Fin n))
    (f : Fin (n * n) → α) :
    ∏ u ∈ pabbarajuPosSet n i S, f u = ∏ v ∈ S, f (bucketEmb n i v) :=
  Finset.prod_map S (bucketEmb n i) f

/-- Membership characterization for `pabbarajuNegSet`. -/
theorem mem_pabbarajuNegSet_iff {n : ℕ} {π : Fin n → Fin n → Equiv.Perm (Fin n)}
    {i : Fin n} {S : Finset (Fin n)} {v : Fin (n * n)} :
    v ∈ pabbarajuNegSet n π i S ↔
      v ∈ (Finset.univ \ S).map (bucketEmb n i) ∨
        v ∈ (Finset.univ.erase i).biUnion fun j => pabbarajuPrefixSet n π i j S :=
  Finset.mem_union

theorem card_pabbarajuPrefixSet {n : ℕ} (π : Fin n → Fin n → Equiv.Perm (Fin n))
    (i j : Fin n) (S : Finset (Fin n)) :
    (pabbarajuPrefixSet n π i j S).card = minRank (π i j) S := by
  rw [pabbarajuPrefixSet, Finset.card_map]
  set m := minRank (π i j) S
  have hm : m ≤ n := minRank_le (π i j) S
  have himg : (Finset.univ.filter fun y : Fin n => (π j i y).val + 1 ≤ m).image
      (fun y => (π j i y).val) = Finset.range m := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩; omega
    · intro ha
      refine ⟨(π j i).symm ⟨a, by omega⟩, ?_, ?_⟩
      · simp; omega
      · simp
  have hinj : Function.Injective (fun y : Fin n => (π j i y).val) :=
    Fin.val_injective.comp (π j i).injective
  rw [← Finset.card_image_of_injective _ hinj, himg, Finset.card_range]

theorem disjoint_pabbarajuPosSet_negSet {n : ℕ} (π : Fin n → Fin n → Equiv.Perm (Fin n))
    (i : Fin n) (S : Finset (Fin n)) :
    Disjoint (pabbarajuPosSet n i S) (pabbarajuNegSet n π i S) := by
  rw [pabbarajuNegSet, Finset.disjoint_union_right]
  constructor
  · rw [pabbarajuPosSet, Finset.disjoint_map]
    exact disjoint_sdiff_self_right
  · rw [Finset.disjoint_biUnion_right]
    intro j hj
    exact bucketEmb_disjoint (Finset.mem_erase.mp hj).1.symm _ _

theorem card_pabbarajuPosSet_add_negSet {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {S : Finset (Fin n)}
    (hS : S.card = n / 2) :
    (pabbarajuPosSet n i S).card + (pabbarajuNegSet n (goodPermFamily n hn) i S).card ≤ 11 * n := by
  have h1 : (pabbarajuNegSet n (goodPermFamily n hn) i S).card ≤
      ((Finset.univ \ S).map (bucketEmb n i)).card +
        ((Finset.univ.erase i).biUnion fun j =>
          pabbarajuPrefixSet n (goodPermFamily n hn) i j S).card :=
    Finset.card_union_le _ _
  have h2 : ((Finset.univ.erase i).biUnion fun j =>
        pabbarajuPrefixSet n (goodPermFamily n hn) i j S).card ≤
      ∑ j ∈ Finset.univ.erase i, (pabbarajuPrefixSet n (goodPermFamily n hn) i j S).card :=
    Finset.card_biUnion_le
  have h3 : ∑ j ∈ Finset.univ.erase i, (pabbarajuPrefixSet n (goodPermFamily n hn) i j S).card =
      ∑ j ∈ Finset.univ.erase i, minRank (goodPermFamily n hn i j) S :=
    Finset.sum_congr rfl fun j _ => card_pabbarajuPrefixSet _ _ _ _
  have h4 : ((Finset.univ \ S).map (bucketEmb n i)).card = n - S.card := by
    rw [Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have h5 : S.card ≤ n := by omega
  have h6 := goodPermFamily_sum_le hn i hS
  rw [card_pabbarajuPosSet]
  omega

/-- Pairwise incompatibility of the signed set-pair system: for any two distinct pairs `(i, S)`
and `(j, S')` with `#S = #S' ≥ 1`, either `P_{i, S}` meets `N_{j, S'}` or `P_{j, S'}` meets
`N_{i, S}`. -/
theorem pairwise_incompatible {n k : ℕ} (hk : 1 ≤ k) (π : Fin n → Fin n → Equiv.Perm (Fin n))
    {i j : Fin n} {S S' : Finset (Fin n)} (hS : S.card = k) (hS' : S'.card = k)
    (hne : (i, S) ≠ (j, S')) :
    (pabbarajuPosSet n i S ∩ pabbarajuNegSet n π j S').Nonempty ∨
      (pabbarajuPosSet n j S' ∩ pabbarajuNegSet n π i S).Nonempty := by
  by_cases hij : i = j
  · subst hij
    have hSS' : S ≠ S' := fun h => hne (by rw [h])
    have hnsub : ¬ S' ⊆ S := fun hsub =>
      hSS' (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨u, huS', huS⟩ := Finset.not_subset.mp hnsub
    right
    refine ⟨bucketEmb n i u, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_map.mpr ⟨u, huS', rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩, rfl⟩)
  · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    set a := minRank (π i j) S
    set b := minRank (π j i) S'
    rcases le_or_gt a b with hab | hba
    · obtain ⟨x, hxS, hxa⟩ := exists_mem_minRank (π i j) hSne
      left
      refine ⟨bucketEmb n i x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_map.mpr ⟨x, hxS, rfl⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, ?_⟩)
        exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩, rfl⟩
    · obtain ⟨y, hyS', hyb⟩ := exists_mem_minRank (π j i) hS'ne
      right
      refine ⟨bucketEmb n j y, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_map.mpr ⟨y, hyS', rfl⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩, ?_⟩)
        exact Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩, rfl⟩

/-- Convert a pair `(P, N)` of finsets of variables into a DNF term
`⋀_{u ∈ P} x_u ∧ ⋀_{v ∈ N} ¬x_v`. -/
noncomputable def termOfSetPair {m : ℕ} (P N : Finset (Fin m)) : Term (Fin m) :=
  P.toList.map (fun u => (u, true)) ++ N.toList.map (fun u => (u, false))

theorem termOfSetPair_eval_iff {m : ℕ} (P N : Finset (Fin m)) (x : BitString m) :
    (termOfSetPair P N).eval x = true ↔ (∀ u ∈ P, x u = true) ∧ ∀ v ∈ N, x v = false := by
  rw [Term.eval_eq_true_iff]
  simp only [termOfSetPair, List.mem_append, List.mem_map, Finset.mem_toList]
  constructor
  · intro h
    exact ⟨fun u hu => h (u, true) (Or.inl ⟨u, hu, rfl⟩),
      fun v hv => h (v, false) (Or.inr ⟨v, hv, rfl⟩)⟩
  · rintro ⟨hP, hN⟩ l (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact hP u hu
    · exact hN v hv

theorem length_termOfSetPair {m : ℕ} (P N : Finset (Fin m)) :
    (termOfSetPair P N).length = P.card + N.card := by
  simp [termOfSetPair]

/-- The list of all term indices `(i, S)` with `i : Fin n` and `S ⊆ Fin n`, `#S = ⌊n/2⌋`. -/
noncomputable def pabbarajuTermIndices (n : ℕ) : List (Fin n × Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)).powersetCard (n / 2)).toList

theorem nodup_pabbarajuTermIndices (n : ℕ) : (pabbarajuTermIndices n).Nodup :=
  Finset.nodup_toList _

theorem mem_pabbarajuTermIndices {n : ℕ} {p : Fin n × Finset (Fin n)} :
    p ∈ pabbarajuTermIndices n ↔ p.2.card = n / 2 := by
  simp [pabbarajuTermIndices, Finset.mem_powersetCard]

/-- The unambiguous DNF constructed in Section 3 (`dnf.tex`) for `n ≥ 2`. -/
noncomputable def pabbarajuDNF (n : ℕ) (hn : 2 ≤ n) : DNF (Fin (n * n)) :=
  (pabbarajuTermIndices n).map fun p =>
    termOfSetPair (pabbarajuPosSet n p.1 p.2) (pabbarajuNegSet n (goodPermFamily n hn) p.1 p.2)

/-- The Boolean function `f : {0,1}^{n²} → {0,1}` computed by `pabbarajuDNF n hn`. -/
noncomputable def pabbarajuFun (n : ℕ) (hn : 2 ≤ n) : BooleanFunction (n * n) :=
  fun x => (pabbarajuDNF n hn).eval x

/-- Evaluation of `pabbarajuDNF n hn` agrees pointwise with `pabbarajuFun n hn`. -/
theorem pabbarajuDNF_eval {n : ℕ} (hn : 2 ≤ n) (x : BitString (n * n)) :
    (pabbarajuDNF n hn).eval x = pabbarajuFun n hn x := by
  rfl

/-- Function-level equality between `(pabbarajuDNF n hn).eval` and `pabbarajuFun n hn`. -/
theorem pabbarajuDNF_eval_eq_fun {n : ℕ} (hn : 2 ≤ n) :
    (fun x => (pabbarajuDNF n hn).eval x) = pabbarajuFun n hn := by
  rfl

/-- Semantic evaluation characterization of `pabbarajuFun`. -/
theorem pabbarajuFun_eq_true_iff {n : ℕ} (hn : 2 ≤ n) (x : BitString (n * n)) :
    pabbarajuFun n hn x = true ↔
      ∃ (i : Fin n) (S : Finset (Fin n)), S.card = n / 2 ∧
        (∀ u ∈ pabbarajuPosSet n i S, x u = true) ∧
        (∀ v ∈ pabbarajuNegSet n (goodPermFamily n hn) i S, x v = false) := by
  simp only [pabbarajuFun, pabbarajuDNF, DNF.eval_eq_true_iff, List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨i, S⟩, hp, rfl⟩, heval⟩
    rw [termOfSetPair_eval_iff] at heval
    exact ⟨i, S, mem_pabbarajuTermIndices.mp hp, heval.1, heval.2⟩
  · rintro ⟨i, S, hS, hP, hN⟩
    exact ⟨_, ⟨(i, S), mem_pabbarajuTermIndices.mpr hS, rfl⟩,
      (termOfSetPair_eval_iff _ _ x).mpr ⟨hP, hN⟩⟩

/-- For every `i` and `S` of size `⌊n/2⌋`, the indicator vector `1_{P_{i, S}}` satisfies
`pabbarajuFun n hn`. -/
theorem pabbarajuFun_indicator_eq_true {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {S : Finset (Fin n)}
    (hS : S.card = n / 2) :
    pabbarajuFun n hn (fun u => decide (u ∈ pabbarajuPosSet n i S)) = true := by
  rw [pabbarajuFun_eq_true_iff]
  refine ⟨i, S, hS, fun u hu => by simp [hu], fun v hv => ?_⟩
  have hnot : v ∉ pabbarajuPosSet n i S :=
    Finset.disjoint_right.mp (disjoint_pabbarajuPosSet_negSet _ i S) hv
  simp [hnot]

/-- The all-zeros input evaluates `pabbarajuFun` to `false`. -/
theorem pabbarajuFun_zero {n : ℕ} (hn : 2 ≤ n) :
    pabbarajuFun n hn (fun _ => false) = false := by
  rw [← Bool.not_eq_true, pabbarajuFun_eq_true_iff]
  rintro ⟨i, S, hS, hP, _⟩
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hne
  have := hP (bucketEmb n i u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
  cases this

/-- `pabbarajuDNF n hn` is unambiguous. -/
theorem isUnambiguous_pabbarajuDNF {n : ℕ} (hn : 2 ≤ n) :
    IsUnambiguousDNF (pabbarajuDNF n hn) := by
  intro x a b ha hb
  have hlen : (pabbarajuDNF n hn).length = (pabbarajuTermIndices n).length := List.length_map _
  have ha_lt : a.val < (pabbarajuTermIndices n).length := hlen ▸ a.isLt
  have hb_lt : b.val < (pabbarajuTermIndices n).length := hlen ▸ b.isLt
  let pa := (pabbarajuTermIndices n)[a.val]'ha_lt
  let pb := (pabbarajuTermIndices n)[b.val]'hb_lt
  have hget_a : (pabbarajuDNF n hn)[a] =
      termOfSetPair (pabbarajuPosSet n pa.1 pa.2)
        (pabbarajuNegSet n (goodPermFamily n hn) pa.1 pa.2) := by
    change ((pabbarajuTermIndices n).map _)[a.val] = _
    rw [List.getElem_map]
  have hget_b : (pabbarajuDNF n hn)[b] =
      termOfSetPair (pabbarajuPosSet n pb.1 pb.2)
        (pabbarajuNegSet n (goodPermFamily n hn) pb.1 pb.2) := by
    change ((pabbarajuTermIndices n).map _)[b.val] = _
    rw [List.getElem_map]
  rw [hget_a, termOfSetPair_eval_iff] at ha
  rw [hget_b, termOfSetPair_eval_iff] at hb
  have hpa : pa.2.card = n / 2 := mem_pabbarajuTermIndices.mp (List.getElem_mem _)
  have hpb : pb.2.card = n / 2 := mem_pabbarajuTermIndices.mp (List.getElem_mem _)
  have heq : pa = pb := by
    by_contra hne
    rcases pairwise_incompatible (by omega : 1 ≤ n / 2) (goodPermFamily n hn) hpa hpb hne with
      ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [Finset.mem_inter] at hu
      have h1 := ha.1 u hu.1
      have h2 := hb.2 u hu.2
      rw [h1] at h2
      cases h2
    · rw [Finset.mem_inter] at hu
      have h1 := hb.1 u hu.1
      have h2 := ha.2 u hu.2
      rw [h1] at h2
      cases h2
  exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_pabbarajuTermIndices n)).mp heq)

/-- `pabbarajuDNF n hn` has term-width at most `11 * n`. -/
theorem dnfWidth_pabbarajuDNF_le {n : ℕ} (hn : 2 ≤ n) :
    dnfWidth (pabbarajuDNF n hn) ≤ 11 * n := by
  rw [dnfWidth_le_iff]
  intro t ht
  simp only [pabbarajuDNF, List.mem_map] at ht
  obtain ⟨⟨i, S⟩, hp, rfl⟩ := ht
  rw [length_termOfSetPair]
  exact card_pabbarajuPosSet_add_negSet hn i (mem_pabbarajuTermIndices.mp hp)

/-- Any hitting set for the positive sets `{P_{i, S}}` has cardinality at least
`n * (n - ⌊n/2⌋ + 1)`. -/
theorem card_ge_of_hits_pabbarajuPosSet {n : ℕ} (hn : 2 ≤ n) {H : Finset (Fin (n * n))}
    (hH : ∀ (i : Fin n) (S : Finset (Fin n)), S.card = n / 2 →
      (H ∩ pabbarajuPosSet n i S).Nonempty) :
    n * (n - n / 2 + 1) ≤ H.card := by
  classical
  let slice (i : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun u : Fin n => bucketEmb n i u ∈ H
  have hslice_ge : ∀ i : Fin n, n - n / 2 + 1 ≤ (slice i).card := by
    intro i
    by_contra hlt
    push Not at hlt
    have hcompl_ge : n / 2 ≤ (Finset.univ \ slice i).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcompl_ge
    obtain ⟨w, hw⟩ := hH i S hScard
    rw [Finset.mem_inter] at hw
    obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hw.2
    have hnot : u ∉ slice i := (Finset.mem_sdiff.mp (hSsub huS)).2
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hw.1⟩)
  have hsub : (Finset.univ.biUnion fun i : Fin n => (slice i).map (bucketEmb n i)) ⊆ H := by
    intro w hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hwi
    exact (Finset.mem_filter.mp hu).2
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => (slice i).map (bucketEmb n i)) := fun i _ j _ hij =>
    bucketEmb_disjoint hij _ _
  calc n * (n - n / 2 + 1)
      = ∑ _i : Fin n, (n - n / 2 + 1) := by simp
    _ ≤ ∑ i : Fin n, (slice i).card := Finset.sum_le_sum fun i _ => hslice_ge i
    _ = ∑ i : Fin n, ((slice i).map (bucketEmb n i)).card := by
        refine Finset.sum_congr rfl fun i _ => (Finset.card_map _).symm
    _ = (Finset.univ.biUnion fun i : Fin n => (slice i).map (bucketEmb n i)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ H.card := Finset.card_le_card hsub

/-- Lower bound on `C₀(pabbarajuFun, 0)`. -/
theorem certificateComplexityAt_pabbarajuFun_zero_ge {n : ℕ} (hn : 2 ≤ n) :
    n * (n - n / 2 + 1) ≤ certificateComplexityAt (pabbarajuFun n hn) (fun _ => false) := by
  refine le_certificateComplexityAt fun H hH => ?_
  refine card_ge_of_hits_pabbarajuPosSet hn fun i S hS => ?_
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hdisj : Disjoint H (pabbarajuPosSet n i S) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
  let x' : BitString (n * n) := fun u => decide (u ∈ pabbarajuPosSet n i S)
  have hagrees : ∀ u ∈ H, x' u = false := fun u hu => by
    have hnot : u ∉ pabbarajuPosSet n i S := Finset.disjoint_left.mp hdisj hu
    simp [x', hnot]
  have h0 := hH x' hagrees
  rw [pabbarajuFun_zero hn, pabbarajuFun_indicator_eq_true hn i hS] at h0
  cases h0

/-- **Theorem 1 (`thm:unambigous-dnf`, `intro.tex:53-59`, `dnf.tex:5-115`)**: For every `n ≥ 2`,
the unambiguous DNF `pabbarajuFun n hn : {0,1}^{n²} → {0,1}` satisfies `UC₁(f) ≤ 11 * n` and
`C₀(f) ≥ n * (n - ⌊n/2⌋ + 1)` (in particular `C₀(f) ≥ n² / 2`). -/
theorem thm_unambiguous_dnf (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : BooleanFunction (n * n),
      unambiguousOneCertComplexity f ≤ 11 * n ∧
        n * (n - n / 2 + 1) ≤ zeroCertComplexity f :=
  ⟨pabbarajuFun n hn,
    unambiguousOneCertComplexity_le (isUnambiguous_pabbarajuDNF hn) (fun _ => rfl)
      (dnfWidth_pabbarajuDNF_le hn),
    (certificateComplexityAt_pabbarajuFun_zero_ge hn).trans
      (certificateComplexityAt_le_zeroCertComplexity (pabbarajuFun_zero hn))⟩

end SignedSetPairSystem

/-! ### General unambiguous DNF bounds: degree, term count, and `C₀ ≤ UC₁²` -/

section GeneralUnambiguousBounds

/-- Every Boolean function `f` has exact real polynomial degree at most its unambiguous
1-certificate complexity: `deg(f) ≤ UC₁(f)`. -/
theorem degree_le_unambiguousOneCertComplexity {m : ℕ} (f : BooleanFunction m) :
    QueryComplexity.degree f ≤ unambiguousOneCertComplexity f := by
  classical
  obtain ⟨φ, hunamb, heval, hw⟩ := exists_unambiguousDNF_width_le f
  rw [degree_le_iff_mem_lowDegree]
  have hterm_mem : ∀ t ∈ φ, (fun x : BitString m => bitVal ℝ (t.eval x)) ∈
      lowDegree ℝ (Fin m) (unambiguousOneCertComplexity f) := by
    intro t ht
    have hlen : t.length ≤ unambiguousOneCertComplexity f := (length_le_dnfWidth ht).trans hw
    have hprod : (fun x : BitString m => bitVal ℝ (t.eval x)) =
        ∏ i : Fin t.length, fun x : BitString m => bitVal ℝ (Literal.eval x t[i]) := by
      funext x
      rw [Finset.prod_apply]
      by_cases htx : t.eval x = true
      · rw [htx, bitVal_true]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        have hli : Literal.eval x t[i] = true := by
          rw [Literal.eval_eq_true_iff]
          exact (Term.eval_eq_true_iff x t).mp htx _ (List.getElem_mem _)
        rw [hli, bitVal_true]
      · have hfx : t.eval x = false := Bool.eq_false_iff.mpr htx
        rw [hfx, bitVal_false]
        have hne : ¬ ∀ l ∈ t, x l.1 = l.2 := fun h => htx ((Term.eval_eq_true_iff x t).mpr h)
        push Not at hne
        obtain ⟨l, hl, hxl⟩ := hne
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : Fin t.length)) ?_
        have hlf : Literal.eval x t[i] = false := by
          rw [← Bool.not_eq_true, Literal.eval_eq_true_iff]
          exact hxl
        change bitVal ℝ (Literal.eval x t[i]) = 0
        rw [hlf, bitVal_false]
    rw [hprod]
    have hmem_lit : ∀ i : Fin t.length,
        (fun x : BitString m => bitVal ℝ (Literal.eval x t[i])) ∈ lowDegree ℝ (Fin m) 1 := by
      intro i
      rcases t[i] with ⟨v, b⟩
      cases b
      · have hfn : (fun x : BitString m => bitVal ℝ (Literal.eval x (v, false))) =
            1 - fun x : BitString m => bitVal ℝ (x v) := by
          funext x
          cases hx : x v <;> simp [Literal.eval, hx, bitVal]
        rw [hfn]
        exact one_sub_mem_lowDegree (bitVal_mem_lowDegree v)
      · have hfn : (fun x : BitString m => bitVal ℝ (Literal.eval x (v, true))) =
            fun x : BitString m => bitVal ℝ (x v) := by
          funext x
          cases hx : x v <;> simp [Literal.eval, hx, bitVal]
        rw [hfn]
        exact bitVal_mem_lowDegree v
    have hpm := prod_mem_lowDegree (Finset.univ : Finset (Fin t.length)) fun i _ => hmem_lit i
    simp only [Finset.card_univ, Fintype.card_fin, mul_one] at hpm
    exact lowDegree_mono hlen hpm
  have hsum : (fun x : BitString m => bitVal ℝ (f x)) =
      ∑ i : Fin φ.length, fun x : BitString m => bitVal ℝ ((φ[i]).eval x) := by
    funext x
    rw [← heval x, Finset.sum_apply]
    by_cases hx : φ.eval x = true
    · rw [hx, bitVal_true]
      obtain ⟨t, ht, htx⟩ := (DNF.eval_eq_true_iff x φ).mp hx
      obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem ht
      symm
      rw [Finset.sum_eq_single (⟨i₀, hi₀⟩ : Fin φ.length)]
      · change bitVal ℝ ((φ[i₀]).eval x) = 1
        rw [htx, bitVal_true]
      · intro j _ hji
        have hjf : (φ[j]).eval x = false := by
          rw [← Bool.not_eq_true]
          intro hjt
          exact hji (hunamb x j ⟨i₀, hi₀⟩ hjt htx)
        rw [hjf, bitVal_false]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hxf : φ.eval x = false := Bool.eq_false_iff.mpr hx
      rw [hxf, bitVal_false]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hif : (φ[i]).eval x = false := by
        rw [← Bool.not_eq_true]
        intro hit
        exact hx ((DNF.eval_eq_true_iff x φ).mpr ⟨φ[i], List.getElem_mem _, hit⟩)
      rw [hif, bitVal_false]
  rw [hsum]
  exact sum_mem_lowDegree Finset.univ fun i _ => hterm_mem φ[i] (List.getElem_mem _)

/-- Each satisfiable term `t` of length at most `w` accepts at least `2^(m - w)` inputs in
`BitString m`. -/
theorem card_term_sat_ge {m w : ℕ} {t : Term (Fin m)} (hlen : t.length ≤ w)
    (hsat : ∃ x : BitString m, t.eval x = true) :
    2 ^ (m - w) ≤ #(Finset.univ.filter fun x : BitString m => t.eval x = true) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hsat
  let vars : Finset (Fin m) := (t.map Prod.fst).toFinset
  have hvars_le : vars.card ≤ w :=
    (List.toFinset_card_le _).trans ((List.length_map _).le.trans hlen)
  let free : Finset (Fin m) := Finset.univ \ vars
  have hfree : m - w ≤ free.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let embed : (free → Bool) → BitString m := fun g i =>
    if h : i ∈ free then g ⟨i, h⟩ else x₀ i
  have hinj : Function.Injective embed := by
    intro g₁ g₂ h
    funext ⟨i, hi⟩
    have := congrFun h i
    simpa [embed, hi] using this
  have hmem : ∀ g : free → Bool, embed g ∈ Finset.univ.filter fun x : BitString m =>
      t.eval x = true := by
    intro g
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (Term.eval_eq_true_iff _ t).mpr fun l hl => ?_⟩
    have hlv : l.1 ∈ vars := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
    have hnot : l.1 ∉ free := fun hf => (Finset.mem_sdiff.mp hf).2 hlv
    simp only [embed, hnot, ↓reduceDIte]
    exact (Term.eval_eq_true_iff x₀ t).mp hx₀ l hl
  calc 2 ^ (m - w)
      ≤ 2 ^ free.card := Nat.pow_le_pow_right (by norm_num) hfree
    _ = Fintype.card (free → Bool) := by simp
    _ = (Finset.univ.image embed).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ #(Finset.univ.filter fun x : BitString m => t.eval x = true) :=
        Finset.card_le_card fun x hx => by
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
          exact hmem g

/-- An unambiguous DNF of term-width at most `w` has at most `2^w` satisfiable terms. -/
theorem card_satisfiable_terms_le_two_pow_width {m w : ℕ} {φ : DNF (Fin m)}
    (hunamb : IsUnambiguousDNF φ) (hw : dnfWidth φ ≤ w) :
    #(Finset.univ.filter fun i : Fin φ.length => ∃ x : BitString m, (φ[i]).eval x = true) ≤
      2 ^ w := by
  classical
  let satIdx := Finset.univ.filter fun i : Fin φ.length => ∃ x : BitString m, (φ[i]).eval x = true
  let fiber (i : Fin φ.length) : Finset (BitString m) :=
    Finset.univ.filter fun x : BitString m => (φ[i]).eval x = true
  have hdisj : (satIdx : Set (Fin φ.length)).PairwiseDisjoint fiber := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    exact hij (hunamb x i j (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2)
  rcases le_or_gt w m with hwm | hwm
  · have hpos : 0 < 2 ^ (m - w) := by positivity
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc satIdx.card * 2 ^ (m - w)
        = ∑ _i ∈ satIdx, 2 ^ (m - w) := by simp
      _ ≤ ∑ i ∈ satIdx, (fiber i).card := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact card_term_sat_ge ((length_le_dnfWidth (List.getElem_mem _)).trans hw)
            (Finset.mem_filter.mp hi).2
      _ = (satIdx.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (BitString m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ m := by simp
      _ = 2 ^ w * 2 ^ (m - w) := by rw [← pow_add, Nat.add_sub_cancel' hwm]
  · calc satIdx.card
        = ∑ _i ∈ satIdx, 1 := by simp
      _ ≤ ∑ i ∈ satIdx, (fiber i).card := by
          refine Finset.sum_le_sum fun i hi => Finset.card_pos.mpr ?_
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      _ = (satIdx.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (BitString m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ m := by simp
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hwm.le

/-- **Göös (2015) upper bound** (`intro.tex:10`): `C₀(f) ≤ UC₁(f)²` for every Boolean function. -/
theorem zeroCertComplexity_le_unambiguousOneCertComplexity_sq {m : ℕ} (f : BooleanFunction m) :
    zeroCertComplexity f ≤ unambiguousOneCertComplexity f ^ 2 := by
  classical
  obtain ⟨φ, hunamb, heval, hw⟩ := exists_unambiguousDNF_width_le f
  set u := unambiguousOneCertComplexity f
  refine zeroCertComplexity_le fun x hfx => ?_
  have hstep : ∀ d : ℕ, ∀ S : Finset (Fin m),
      (∀ i : Fin φ.length, (∃ y : BitString m, (∀ v ∈ S, y v = x v) ∧ (φ[i]).eval y = true) →
        (((φ[i]).map Prod.fst).toFinset \ S).card ≤ d) →
      ∃ T : Finset (Fin m), S ⊆ T ∧ T.card ≤ S.card + d * u ∧ IsCertificate f x T := by
    intro d
    induction d with
    | zero =>
      intro S hS
      refine ⟨S, subset_rfl, by simp, fun y hy => ?_⟩
      rw [hfx, ← Bool.not_eq_true, ← heval y, DNF.eval_eq_true_iff]
      rintro ⟨t, ht, hty⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have h0 : (((φ[i]).map Prod.fst).toFinset \ S).card = 0 :=
        Nat.le_zero.mp (hS ⟨i, hi⟩ ⟨y, hy, hty⟩)
      have hsub : ((φ[i]).map Prod.fst).toFinset ⊆ S :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      have htx : (φ[i]).eval x = true := by
        rw [Term.eval_eq_true_iff]
        intro l hl
        have hv : l.1 ∈ S := hsub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))
        exact (hy l.1 hv).symm.trans ((Term.eval_eq_true_iff y _).mp hty l hl)
      have hfx1 : f x = true := (heval x).symm.trans
        ((DNF.eval_eq_true_iff x φ).mpr ⟨φ[i], List.getElem_mem _, htx⟩)
      rw [hfx] at hfx1
      cases hfx1
    | succ d ih =>
      intro S hS
      by_cases hcert : IsCertificate f x S
      · exact ⟨S, subset_rfl, Nat.le_add_right _ _, hcert⟩
      · have hex : ∃ y₀ : BitString m, (∀ v ∈ S, y₀ v = x v) ∧ f y₀ ≠ f x := by
          by_contra hno
          push Not at hno
          exact hcert hno
        obtain ⟨y₀, hy₀S, hfy₀⟩ := hex
        have hfy₀t : f y₀ = true := by cases h : f y₀ <;> simp_all
        obtain ⟨t₀, ht₀, ht₀y₀⟩ := (DNF.eval_eq_true_iff y₀ φ).mp ((heval y₀).trans hfy₀t)
        obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem ht₀
        let V₀ : Finset (Fin m) := ((φ[i₀]).map Prod.fst).toFinset
        let S' : Finset (Fin m) := S ∪ V₀
        have hV₀ : V₀.card ≤ u :=
          (List.toFinset_card_le _).trans ((List.length_map _).le.trans
            ((length_le_dnfWidth (List.getElem_mem _)).trans hw))
        have hS' : ∀ i : Fin φ.length,
            (∃ y : BitString m, (∀ v ∈ S', y v = x v) ∧ (φ[i]).eval y = true) →
            (((φ[i]).map Prod.fst).toFinset \ S').card ≤ d := by
          intro i ⟨y, hyS', hiy⟩
          have hyS : ∀ v ∈ S, y v = x v := fun v hv => hyS' v (Finset.mem_union_left _ hv)
          have hle : (((φ[i]).map Prod.fst).toFinset \ S).card ≤ d + 1 := hS i ⟨y, hyS, hiy⟩
          by_cases heqi : i = ⟨i₀, hi₀⟩
          · subst heqi
            have hsub : ((φ[(⟨i₀, hi₀⟩ : Fin φ.length)]).map Prod.fst).toFinset ⊆ S' :=
              Finset.subset_union_right
            rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]
            exact Nat.zero_le d
          · have hconflict : ∃ v ∈ ((φ[i]).map Prod.fst).toFinset, v ∈ V₀ ∧ v ∉ S := by
              by_contra hno
              push Not at hno
              let z : BitString m := fun v => if v ∈ V₀ then y₀ v else y v
              have hz0 : (φ[i₀]).eval z = true := by
                rw [Term.eval_eq_true_iff]
                intro l hl
                have hlv : l.1 ∈ V₀ := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
                simp only [z, hlv, ↓reduceIte]
                exact (Term.eval_eq_true_iff y₀ _).mp ht₀y₀ l hl
              have hzi : (φ[i]).eval z = true := by
                rw [Term.eval_eq_true_iff]
                intro l hl
                have hlv : l.1 ∈ ((φ[i]).map Prod.fst).toFinset :=
                  List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
                by_cases h0 : l.1 ∈ V₀
                · have hvS : l.1 ∈ S := hno l.1 hlv h0
                  simp only [z, h0, ↓reduceIte]
                  rw [hy₀S l.1 hvS, ← hyS l.1 hvS]
                  exact (Term.eval_eq_true_iff y _).mp hiy l hl
                · simp only [z, h0, ↓reduceIte]
                  exact (Term.eval_eq_true_iff y _).mp hiy l hl
              exact heqi (hunamb z i ⟨i₀, hi₀⟩ hzi hz0)
            obtain ⟨v, hvi, hv0, hvS⟩ := hconflict
            have hssub : ((φ[i]).map Prod.fst).toFinset \ S' ⊂
                ((φ[i]).map Prod.fst).toFinset \ S := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_left,
                fun h => ?_⟩
              have hmem : v ∈ ((φ[i]).map Prod.fst).toFinset \ S := Finset.mem_sdiff.mpr ⟨hvi, hvS⟩
              rw [← h] at hmem
              exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right _ hv0)
            have hlt := Finset.card_lt_card hssub
            omega
        obtain ⟨T, hST, hTcard, hTcert⟩ := ih S' hS'
        refine ⟨T, Finset.subset_union_left.trans hST, ?_, hTcert⟩
        have hS'card : S'.card ≤ S.card + u := (Finset.card_union_le S V₀).trans (by omega)
        calc T.card ≤ S'.card + d * u := hTcard
          _ ≤ (S.card + u) + d * u := by omega
          _ = S.card + (d + 1) * u := by ring
  obtain ⟨T, _, hTcard, hTcert⟩ := hstep u ∅ fun i _ => by
    simp only [Finset.sdiff_empty]
    exact (List.toFinset_card_le _).trans ((List.length_map _).le.trans
      ((length_le_dnfWidth (List.getElem_mem _)).trans hw))
  calc certificateComplexityAt f x
      ≤ T.card := certificateComplexityAt_le hTcert
    _ ≤ (∅ : Finset (Fin m)).card + u * u := hTcard
    _ = u ^ 2 := by simp [sq]

end GeneralUnambiguousBounds

end Papers.arxiv_2608_02533
