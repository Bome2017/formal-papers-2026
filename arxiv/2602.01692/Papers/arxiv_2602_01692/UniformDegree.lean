module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Rui Rao, "On the $\ell$-th
   largest degree of an intersecting family", arXiv:2602.01692,
   https://arxiv.org/abs/2602.01692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.JohnsonIncidence
public import Mathlib.Order.UpperLower.Closure
public import Papers.arxiv_2602_01692.Defs

import Mathlib.Data.Nat.Choose.Vandermonde
import PaperLib.Combinatorics.SetFamily.LexInitialSegment

/-!
# Spectral Minimum-Degree Bound, Uniform Low $m$-Degrees, and the $(2k+1)$-th Largest Degree

This module proves the Huang–Zhao minimum-degree theorem via Johnson-scheme spectral decomposition,
develops $m$-degrees and upward closures for non-uniform intersecting families, establishes the
uniform low $m$-degree lemma via Kruskal–Katona upper shadows, proves the sharp $(2k+1)$-th largest
degree bound $\binom{n-2}{k-2}$ together with $1$-star sharpness, and analyzes the Hilton–Milner
degree profile for `arXiv:2602.01692` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_01692.minDegreeAt_one_le_binom_of_sized_intersecting`,
  `Papers.arxiv_2602_01692.nthLargestDegree_self_eq_minDegreeAt`,
  `Papers.arxiv_2602_01692.huangZhao_minDegree_le`,
  `Papers.arxiv_2602_01692.huangZhao_minDegree_le_choose`: spectral proof of the Huang–Zhao
  minimum-degree theorem on arbitrary finite types and on `Fin n`.
- `Papers.arxiv_2602_01692.mDegree`, `Papers.arxiv_2602_01692.upwardClosure`,
  `Papers.arxiv_2602_01692.coe_upwardClosure_eq_upperClosure`: $m$-degrees
  $d_i^{(m)}(\mathcal{G})$ and upward closures $\overline{\mathcal{G}}$ of finite set families on
  `Fin n`, bridged to Mathlib's `upperClosure`.
- `Papers.arxiv_2602_01692.exists_mDegree_upwardClosure_le`,
  `Papers.arxiv_2602_01692.exists_mDegree_le`: uniform low $m$-degree existence for upward
  closures and general intersecting families.
- `Papers.arxiv_2602_01692.card_filter_inter_finInitialSegment_le`,
  `Papers.arxiv_2602_01692.degree_two_mul_add_one_le`,
  `Papers.arxiv_2602_01692.degree_two_mul_add_one_le_choose`: sharp upper bound
  $d_{2k+1}(\mathcal{F}) \le \binom{n-2}{k-2}$ for $k$-uniform intersecting families when
  $n \ge 2k + 1$.
- `Papers.arxiv_2602_01692.oneStarFamily`,
  `Papers.arxiv_2602_01692.nthLargestDegree_oneStarFamily_two_mul_add_one`,
  `Papers.arxiv_2602_01692.nthLargestDegree_oneStarFamily_self`: $1$-star families attaining
  $\binom{n-2}{k-2}$ at both the $(2k+1)$-th and $n$-th largest degrees.
- `Papers.arxiv_2602_01692.hiltonMilnerExample`,
  `Papers.arxiv_2602_01692.hiltonMilnerExample_eq_hiltonMilnerFamily`,
  `Papers.arxiv_2602_01692.sized_hiltonMilnerExample`,
  `Papers.arxiv_2602_01692.intersecting_hiltonMilnerExample`,
  `Papers.arxiv_2602_01692.nthLargestDegree_hiltonMilnerExample_one`,
  `Papers.arxiv_2602_01692.nthLargestDegree_hiltonMilnerExample_of_mem_Icc`: Hilton–Milner
  construction bridged to `Finset.hiltonMilnerFamily`, with $d_1 = \binom{n-1}{k-1} -
  \binom{n-k-1}{k-1}$ and $d_2 = \dots = d_{k+1} = \binom{n-2}{k-2} + 1$.

## Source correspondence

From `main.tex` (`arXiv:2602.01692`):

-  (lines 92–93): `oneStarFamily`,
  `nthLargestDegree_oneStarFamily_two_mul_add_one`, `nthLargestDegree_oneStarFamily_self`.
-  (lines 102–106): `minDegreeAt_one_le_binom_of_sized_intersecting`,
  `nthLargestDegree_self_eq_minDegreeAt`, `huangZhao_minDegree_le`,
  `huangZhao_minDegree_le_choose`.
-  (lines 118–122, 521–539): `degree_two_mul_add_one_le`,
  `degree_two_mul_add_one_le_choose`.
-  (lines 125–132): `hiltonMilnerExample`,
  `hiltonMilnerExample_eq_hiltonMilnerFamily`, `sized_hiltonMilnerExample`,
  `intersecting_hiltonMilnerExample`, `nthLargestDegree_hiltonMilnerExample_one`,
  `nthLargestDegree_hiltonMilnerExample_of_mem_Icc`.
- Definition of $m$-degree (lines 450–456): `mDegree`, `mDegree_def`, `mDegree_empty`,
  `mDegree_zero`, `mDegree_mono`.
- Upward closure $\overline{\mathcal{G}}$ (lines 474–478): `upwardClosure`, `upwardClosure_def`,
  `mem_upwardClosure`, `subset_upwardClosure`, `coe_upwardClosure_eq_upperClosure`,
  `isUpperSet_upwardClosure`, `intersecting_upwardClosure`.
-  (lines 466–501): `exists_mDegree_upwardClosure_le`,
  `exists_mDegree_le`.

## Formalization notes

None.
-/

public section

open Finset PaperLib.Finset
open scoped FinsetFamily RealInnerProductSpace

namespace Papers.arxiv_2602_01692

/-! ### 1. Spectral proof of the Huang–Zhao minimum-degree theorem -/

section HuangZhao

private lemma choose_add_mono (d : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    (d + r₁).choose r₁ ≤ (d + r₂).choose r₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ]
    exact ih.trans (Nat.le_add_right _ _)

private lemma sub_mul_choose_pred {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    (n - k) * (n - 1).choose (k - 1) = (n - 1) * (n - 2).choose (k - 1) := by
  have h1 : (n - 1).choose (k - 1) = (n - 1).choose (n - k) := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ n - 1)]
    congr 1
    omega
  have h2 : (n - 2).choose (k - 1) = (n - 2).choose (n - k - 1) := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ n - 2)]
    congr 1
    omega
  have h3 := Nat.add_one_mul_choose_eq (n - 2) (n - k - 1)
  rw [show n - 2 + 1 = n - 1 by omega, show n - k - 1 + 1 = n - k by omega] at h3
  rw [h1, h2]
  linarith

private lemma kneser_tail_eigenvalue_ge {n k j : ℕ} (hn : 2 * k < n) (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    -(if 3 ≤ k then ((n - k - 3).choose (k - 3) : ℝ) else 0) ≤
      (-1 : ℝ) ^ j * ((n - k - j).choose (k - j) : ℝ) := by
  set μ : ℝ := if 3 ≤ k then ((n - k - 3).choose (k - 3) : ℝ) else 0
  have hμ_nonneg : 0 ≤ μ := by
    dsimp only [μ]
    split_ifs <;> positivity
  rcases Nat.even_or_odd j with hj_even | hj_odd
  · rw [hj_even.neg_one_pow, one_mul]
    have hnonneg : (0 : ℝ) ≤ ((n - k - j).choose (k - j) : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [hj_odd.neg_one_pow, neg_one_mul, neg_le_neg_iff]
    have hj3 : 3 ≤ j := by
      rcases hj_odd with ⟨t, rfl⟩
      omega
    have hk3 : 3 ≤ k := hj3.trans hjk
    dsimp only [μ]
    rw [ite_eq_left hk3]
    have hmono : (n - k - j).choose (k - j) ≤ (n - k - 3).choose (k - 3) := by
      have heq₁ : n - k - j = (n - 2 * k) + (k - j) := by omega
      have heq₂ : n - k - 3 = (n - 2 * k) + (k - 3) := by omega
      rw [heq₁, heq₂]
      exact choose_add_mono (n - 2 * k) (by omega)
    exact_mod_cast hmono

private lemma kneser_mu_lt_and_mul_le {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k < n) :
    let μ : ℝ := if 3 ≤ k then ((n - k - 3).choose (k - 3) : ℝ) else 0
    let lam1 : ℝ := ((n - k - 1).choose (k - 1) : ℝ)
    μ < lam1 ∧ (k : ℝ) * μ ≤ ((k : ℝ) - 1) * lam1 := by
  dsimp only
  by_cases hk3 : 3 ≤ k
  · rw [ite_eq_left hk3]
    set c₁ := (n - k - 1).choose (k - 1)
    set c₃ := (n - k - 3).choose (k - 3)
    have hc₁_pos : 0 < c₁ := Nat.choose_pos (by omega : k - 1 ≤ n - k - 1)
    have hstep₁ := Nat.add_one_mul_choose_eq (n - k - 2) (k - 2)
    rw [show n - k - 2 + 1 = n - k - 1 by omega, show k - 2 + 1 = k - 1 by omega] at hstep₁
    have hstep₂ := Nat.add_one_mul_choose_eq (n - k - 3) (k - 3)
    rw [show n - k - 3 + 1 = n - k - 2 by omega, show k - 3 + 1 = k - 2 by omega] at hstep₂
    have hprod_eq : (k - 1) * (k - 2) * c₁ = (n - k - 1) * (n - k - 2) * c₃ := by
      calc
        (k - 1) * (k - 2) * c₁ = (k - 2) * (c₁ * (k - 1)) := by ring
        _ = (k - 2) * ((n - k - 1) * (n - k - 2).choose (k - 2)) := by rw [← hstep₁]
        _ = (n - k - 1) * ((n - k - 2).choose (k - 2) * (k - 2)) := by ring
        _ = (n - k - 1) * ((n - k - 2) * c₃) := by rw [← hstep₂]
        _ = (n - k - 1) * (n - k - 2) * c₃ := by ring
    have hprod_ge : k * (k - 1) * c₃ ≤ (k - 1) * (k - 2) * c₁ := by
      rw [hprod_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
    have hmul_nat : k * c₃ ≤ (k - 2) * c₁ := by
      have hpos : 0 < k - 1 := by omega
      refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc
        (k - 1) * (k * c₃) = k * (k - 1) * c₃ := by ring
        _ ≤ (k - 1) * (k - 2) * c₁ := hprod_ge
        _ = (k - 1) * ((k - 2) * c₁) := by ring
    have hlt_nat : c₃ < c₁ := by
      by_contra! hle
      have h1 : k * c₁ ≤ k * c₃ := Nat.mul_le_mul_left k hle
      have h2 : k * c₁ ≤ (k - 2) * c₁ := h1.trans hmul_nat
      have hsub : (k - 2) * c₁ + 2 * c₁ = k * c₁ := by
        rw [← Nat.add_mul, show k - 2 + 2 = k by omega]
      omega
    have hle_nat : k * c₃ ≤ (k - 1) * c₁ :=
      hmul_nat.trans (Nat.mul_le_mul_right c₁ (by omega : k - 2 ≤ k - 1))
    refine ⟨by exact_mod_cast hlt_nat, ?_⟩
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hle_real : (k : ℝ) * (c₃ : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (c₁ : ℝ) := by
      exact_mod_cast hle_nat
    rwa [hcast] at hle_real
  · rw [ite_eq_right hk3]
    have hk2 : k = 2 := by omega
    subst hk2
    have hpos : 0 < (n - 2 - 1).choose (2 - 1) := Nat.choose_pos (by omega)
    refine ⟨by exact_mod_cast hpos, ?_⟩
    norm_num

private lemma empty_starAt {α : Type*} [DecidableEq α] (X : Finset α) :
    (∅ : Finset (Finset α)).starAt X = ∅ := by
  ext
  simp

private lemma sum_starAt_singleton_eq {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) :
    ∑ x : α, #(ℱ.starAt {x}) = k * #ℱ := by
  have hbij : (∑ x : α, #(ℱ.starAt {x})) =
      ∑ S ∈ (univ : Finset α).powersetCard 1, #(ℱ.starAt S) := by
    refine sum_bij (fun x _ ↦ {x}) ?_ ?_ ?_ ?_
    · intro x _
      exact mem_powersetCard_univ.mpr (card_singleton x)
    · intro x₁ _ x₂ _ h
      exact singleton_injective h
    · intro S hS
      obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard_univ.mp hS)
      exact ⟨x, mem_univ x, rfl⟩
    · intro _ _
      rfl
  rw [hbij, sum_card_starAt_powersetCard hsz, Nat.choose_one_right]

private lemma sum_sq_starAt_singleton_le {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) :
    ∑ x : α, (#(ℱ.starAt {x}) : ℝ) ^ 2 ≤
      (k : ℝ) * (#ℱ : ℝ) ^ 2 - ((Fintype.card α : ℝ) - (k : ℝ)) * (ℱ.minDegreeAt 1 : ℝ) * #ℱ := by
  set δ : ℝ := (ℱ.minDegreeAt 1 : ℝ)
  set m : ℝ := (#ℱ : ℝ)
  have hpoint : ∀ x : α, (#(ℱ.starAt {x}) : ℝ) ^ 2 ≤
      (δ + m) * (#(ℱ.starAt {x}) : ℝ) - δ * m := by
    intro x
    have hlow : (ℱ.minDegreeAt 1 : ℝ) ≤ (#(ℱ.starAt {x}) : ℝ) :=
      Nat.cast_le.mpr (minDegreeAt_le_card_starAt ℱ (card_singleton x))
    have hhigh : (#(ℱ.starAt {x}) : ℝ) ≤ (#ℱ : ℝ) :=
      Nat.cast_le.mpr (card_starAt_le_card ℱ {x})
    have hprod : 0 ≤ ((#(ℱ.starAt {x}) : ℝ) - δ) * (m - (#(ℱ.starAt {x}) : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hhigh)
    nlinarith
  have hsum_deg : (∑ x : α, (#(ℱ.starAt {x}) : ℝ)) = (k : ℝ) * m := by
    dsimp only [m]
    exact_mod_cast sum_starAt_singleton_eq hsz
  calc
    ∑ x : α, (#(ℱ.starAt {x}) : ℝ) ^ 2
        ≤ ∑ x : α, ((δ + m) * (#(ℱ.starAt {x}) : ℝ) - δ * m) :=
          sum_le_sum fun x _ ↦ hpoint x
    _ = (δ + m) * (∑ x : α, (#(ℱ.starAt {x}) : ℝ)) - (Fintype.card α : ℝ) * (δ * m) := by
          rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    _ = (δ + m) * ((k : ℝ) * m) - (Fintype.card α : ℝ) * (δ * m) := by rw [hsum_deg]
    _ = (k : ℝ) * m ^ 2 - ((Fintype.card α : ℝ) - (k : ℝ)) * δ * m := by ring

private lemma norm_sq_inclOp_one_sliceIndicator {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) :
    ‖Johnson.inclOp 1 k (Johnson.sliceIndicator k ℱ)‖ ^ 2 =
      ∑ x : α, (#(ℱ.starAt {x}) : ℝ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Johnson.inner_space_eq]
  refine (sum_bij (fun x _ ↦ (⟨{x}, card_singleton x⟩ : Johnson.Slice α 1)) ?_ ?_ ?_ ?_).symm
  · intro x _
    exact mem_univ _
  · intro x₁ _ x₂ _ h
    exact singleton_injective (congrArg Subtype.val h)
  · intro S _
    obtain ⟨x, hx⟩ := card_eq_one.mp S.2
    exact ⟨x, mem_univ x, Subtype.ext hx.symm⟩
  · intro x _
    rw [Johnson.inclOp_sliceIndicator_apply hsz]
    ring

/-- **Huang–Zhao Minimum-Degree Theorem** on an arbitrary finite ground type `α`: if
`2 * k < Fintype.card α` and `ℱ` is a `k`-uniform intersecting family of subsets of `α`, then the
minimum `1`-degree `ℱ.minDegreeAt 1` is at most `binom (Fintype.card α - 2) ((k : ℤ) - 2)`. -/
theorem minDegreeAt_one_le_binom_of_sized_intersecting {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hn : 2 * k < Fintype.card α) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).Intersecting) :
    ℱ.minDegreeAt 1 ≤ binom (Fintype.card α - 2) ((k : ℤ) - 2) := by
  rcases k with _ | _ | k'
  · rw [binom_of_neg (by omega)]
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    have hℱ : ℱ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro A hA
      exact hint.ne_bot hA (card_eq_zero.mp (hsz hA))
    subst hℱ
    exact (minDegreeAt_le_card_starAt ∅ (card_singleton x)).trans_eq (by simp [empty_starAt])
  · rw [binom_of_neg (by omega)]
    by_cases hne : ℱ.Nonempty
    · obtain ⟨A₀, hA₀⟩ := hne
      have hA₀_card : #A₀ = 1 := hsz hA₀
      have hsdiff : 0 < #(univ \ A₀) := by
        rw [card_sdiff_of_subset (subset_univ A₀), card_univ, hA₀_card]
        omega
      obtain ⟨x, hx⟩ := card_pos.mp hsdiff
      have hxA₀ : x ∉ A₀ := (mem_sdiff.mp hx).2
      have hstar_empty : ℱ.starAt {x} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro B hB
        rcases mem_starAt.mp hB with ⟨hBℱ, hxB⟩
        obtain ⟨y, hy⟩ := not_disjoint_iff.mp (hint hBℱ hA₀)
        obtain ⟨a, rfl⟩ := card_eq_one.mp hA₀_card
        obtain ⟨b, rfl⟩ := card_eq_one.mp (hsz hBℱ)
        have hya : y = a := mem_singleton.mp hy.2
        have hyb : y = b := mem_singleton.mp hy.1
        have hxb : x = b := mem_singleton.mp (singleton_subset_iff.mp hxB)
        exact hxA₀ (mem_singleton.mpr (hxb.trans (hyb.symm.trans hya)))
      exact (minDegreeAt_le_card_starAt ℱ (card_singleton x)).trans_eq
        (by rw [hstar_empty, card_empty])
    · rw [not_nonempty_iff_eq_empty.mp hne]
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
      exact (minDegreeAt_le_card_starAt ∅ (card_singleton x)).trans_eq (by simp [empty_starAt])
  · set k := k' + 2
    have hk : 2 ≤ k := by omega
    set n := Fintype.card α
    have h2 : (k : ℤ) - 2 = (k : ℤ) - ((2 : ℕ) : ℤ) := rfl
    rw [h2, binom_sub_nat_of_le hk]
    set m := #ℱ
    set δ := ℱ.minDegreeAt 1
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hℱ : ℱ = ∅ := card_eq_zero.mp hm0
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < n)
      exact (minDegreeAt_le_card_starAt ℱ (card_singleton x)).trans
        (by simp [hℱ, empty_starAt])
    · have hekr_nat : m ≤ (n - 1).choose (k - 1) := by
        by_contra! hlt
        exact not_choose_pred_lt_of_crossIntersecting (by omega : 2 * k ≤ Fintype.card α)
          hsz hsz (fun _ ha _ hb ↦ hint ha hb) ⟨hlt, hlt⟩
      set C₁ : ℝ := ((n - 1).choose (k - 1) : ℝ)
      have hC₁_pos : 0 < C₁ := Nat.cast_pos.mpr (Nat.choose_pos (by omega : k - 1 ≤ n - 1))
      have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hm_le_C₁ : (m : ℝ) ≤ C₁ := Nat.cast_le.mpr hekr_nat
      set v : Johnson.Space α k := Johnson.sliceIndicator k ℱ
      set vj : ℕ → Johnson.Space α k := fun j ↦ Johnson.harmonicProj k j v
      have hv_norm : ‖v‖ ^ 2 = (m : ℝ) := Johnson.norm_sq_sliceIndicator hsz
      have hparseval : ∑ j ∈ range (k + 1), ‖vj j‖ ^ 2 = (m : ℝ) :=
        (Johnson.norm_sq_eq_sum_harmonicProj k v).symm.trans hv_norm
      have hv₀_eq : (n : ℝ) * C₁ * ‖vj 0‖ ^ 2 = (k : ℝ) * (m : ℝ) ^ 2 := by
        have hz := Johnson.norm_sq_harmonicProj_zero (by omega : k ≤ n) v
        rw [Johnson.sum_sliceIndicator hsz] at hz
        change ‖vj 0‖ ^ 2 = (m : ℝ) ^ 2 / (n.choose k : ℝ) at hz
        have habs_nat := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
        rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at habs_nat
        have habs_real : (n : ℝ) * C₁ = (n.choose k : ℝ) * (k : ℝ) := by
          dsimp only [C₁]
          exact_mod_cast habs_nat
        have hchoose_ne : (n.choose k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ n)).ne'
        rw [hz, habs_real]
        field_simp [hchoose_ne]
      have hincl_spec : (k : ℝ) * C₁ * ‖vj 0‖ ^ 2 + ((n - 2).choose (k - 1) : ℝ) * ‖vj 1‖ ^ 2 =
          ∑ x : α, (#(ℱ.starAt {x}) : ℝ) ^ 2 := by
        have hspec := Johnson.norm_sq_inclOp_eq_sum_harmonicProj (by omega : 2 * k ≤ n)
          (by omega : 1 ≤ k) v
        rw [norm_sq_inclOp_one_sliceIndicator hsz, sum_range_succ, sum_range_one] at hspec
        have hch0 : k.choose (k - 1) = k := by
          rw [← Nat.choose_symm (by omega : k - 1 ≤ k), show k - (k - 1) = 1 by omega,
            Nat.choose_one_right]
        simp only [Nat.sub_zero, hch0, Nat.choose_self, Nat.cast_one, one_mul] at hspec
        exact hspec.symm
      have hv₁_bound : (n : ℝ) * C₁ * ‖vj 1‖ ^ 2 ≤
          ((n : ℝ) - 1) * (m : ℝ) * ((k : ℝ) * (m : ℝ) - (n : ℝ) * (δ : ℝ)) := by
        have hdeg_le : (k : ℝ) * C₁ * ‖vj 0‖ ^ 2 + ((n - 2).choose (k - 1) : ℝ) * ‖vj 1‖ ^ 2 ≤
            (k : ℝ) * (m : ℝ) ^ 2 - ((n : ℝ) - (k : ℝ)) * (δ : ℝ) * (m : ℝ) :=
          hincl_spec.trans_le (sum_sq_starAt_singleton_le hsz)
        have hsub_rel : ((n : ℝ) - 1) * ((n - 2).choose (k - 1) : ℝ) =
            ((n : ℝ) - (k : ℝ)) * C₁ := by
          have hnat := (sub_mul_choose_pred hk (by omega : k + 1 ≤ n)).symm
          have hcast : ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 1) : ℝ) =
              ((n - k : ℕ) : ℝ) * C₁ := by
            dsimp only [C₁]
            exact_mod_cast hnat
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : k ≤ n),
            Nat.cast_one] at hcast
          exact hcast
        have hn_pos : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
          have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hdeg_le hn_pos
        have hlhs : (n : ℝ) * ((n : ℝ) - 1) *
            ((k : ℝ) * C₁ * ‖vj 0‖ ^ 2 + ((n - 2).choose (k - 1) : ℝ) * ‖vj 1‖ ^ 2) =
            ((n : ℝ) - 1) * (k : ℝ) * ((n : ℝ) * C₁ * ‖vj 0‖ ^ 2) +
              (n : ℝ) * (((n : ℝ) - 1) * ((n - 2).choose (k - 1) : ℝ)) * ‖vj 1‖ ^ 2 := by ring
        rw [hlhs, hv₀_eq, hsub_rel] at hmul
        have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
          have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (show k < n by omega)
          linarith
        refine le_of_mul_le_mul_left ?_ hnk_pos
        nlinarith
      set lam0 : ℝ := ((n - k).choose k : ℝ)
      set lam1 : ℝ := ((n - k - 1).choose (k - 1) : ℝ)
      set μ : ℝ := if 3 ≤ k then ((n - k - 3).choose (k - 3) : ℝ) else 0
      have hkneser : (lam0 + μ) * ‖vj 0‖ ^ 2 ≤ (lam1 - μ) * ‖vj 1‖ ^ 2 + μ * (m : ℝ) := by
        have h0 := (Johnson.inner_sliceIndicator_kneserOp_eq_zero hint).symm.trans
          (Johnson.inner_kneserOp_eq_sum_harmonicProj (by omega : 1 ≤ k) (by omega : 2 * k ≤ n) v)
        rw [← sum_range_add_sum_Ico _ (by omega : 2 ≤ k + 1), sum_range_succ, sum_range_one] at h0
        simp only [pow_zero, Nat.sub_zero, one_mul, pow_one, neg_one_mul] at h0
        change 0 = lam0 * ‖vj 0‖ ^ 2 + -lam1 * ‖vj 1‖ ^ 2 +
          ∑ j ∈ Ico 2 (k + 1),
            (-1 : ℝ) ^ j * ((n - k - j).choose (k - j) : ℝ) * ‖vj j‖ ^ 2 at h0
        have htail_ge : -(μ * ∑ j ∈ Ico 2 (k + 1), ‖vj j‖ ^ 2) ≤
            ∑ j ∈ Ico 2 (k + 1),
              (-1 : ℝ) ^ j * ((n - k - j).choose (k - j) : ℝ) * ‖vj j‖ ^ 2 := by
          rw [← neg_mul, mul_sum]
          refine sum_le_sum fun j hj ↦ ?_
          rcases mem_Ico.mp hj with ⟨hj2, hj_lt⟩
          exact mul_le_mul_of_nonneg_right
            (kneser_tail_eigenvalue_ge hn hj2 (Nat.lt_succ_iff.mp hj_lt)) (sq_nonneg _)
        have htail_norm : ∑ j ∈ Ico 2 (k + 1), ‖vj j‖ ^ 2 =
            (m : ℝ) - ‖vj 0‖ ^ 2 - ‖vj 1‖ ^ 2 := by
          have hp := hparseval
          rw [← sum_range_add_sum_Ico _ (by omega : 2 ≤ k + 1), sum_range_succ, sum_range_one] at hp
          linarith
        rw [htail_norm] at htail_ge
        linarith
      obtain ⟨hμ_lt, hkμ_le⟩ := kneser_mu_lt_and_mul_le hk hn
      have hlam_diff_pos : 0 < lam1 - μ := sub_pos.mpr hμ_lt
      have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        linarith
      have hscaled : (lam0 + μ) * ((k : ℝ) * (m : ℝ) ^ 2) ≤
          (lam1 - μ) * (((n : ℝ) - 1) * (m : ℝ) * ((k : ℝ) * (m : ℝ) - (n : ℝ) * (δ : ℝ))) +
            μ * (n : ℝ) * C₁ * (m : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hkneser (mul_pos hn_real_pos hC₁_pos).le
        have hlhs : (n : ℝ) * C₁ * ((lam0 + μ) * ‖vj 0‖ ^ 2) =
            (lam0 + μ) * ((n : ℝ) * C₁ * ‖vj 0‖ ^ 2) := by ring
        have hrhs : (n : ℝ) * C₁ * ((lam1 - μ) * ‖vj 1‖ ^ 2 + μ * (m : ℝ)) =
            (lam1 - μ) * ((n : ℝ) * C₁ * ‖vj 1‖ ^ 2) + μ * (n : ℝ) * C₁ * (m : ℝ) := by ring
        rw [hlhs, hrhs, hv₀_eq] at hmul
        have hv₁_mul := mul_le_mul_of_nonneg_left hv₁_bound hlam_diff_pos.le
        linarith
      have hdiv_m : (lam0 + μ) * (k : ℝ) * (m : ℝ) ≤
          (lam1 - μ) * ((n : ℝ) - 1) * ((k : ℝ) * (m : ℝ) - (n : ℝ) * (δ : ℝ)) +
            μ * (n : ℝ) * C₁ := by
        refine le_of_mul_le_mul_right ?_ hm_real_pos
        nlinarith
      have hklam0 : (k : ℝ) * lam0 = ((n : ℝ) - (k : ℝ)) * lam1 := by
        have habs := Nat.add_one_mul_choose_eq (n - k - 1) (k - 1)
        rw [show n - k - 1 + 1 = n - k by omega, show k - 1 + 1 = k by omega] at habs
        have hcast : ((n - k : ℕ) : ℝ) * lam1 = lam0 * (k : ℝ) := by
          dsimp only [lam0, lam1]
          exact_mod_cast habs
        rw [Nat.cast_sub (by omega : k ≤ n)] at hcast
        linarith
      have hiso : (lam1 - μ) * ((n : ℝ) - 1) * (n : ℝ) * (δ : ℝ) ≤
          (n : ℝ) * (((k : ℝ) - 1) * lam1 - (k : ℝ) * μ) * (m : ℝ) + μ * (n : ℝ) * C₁ := by
        nlinarith
      have hcoeff_nonneg : 0 ≤ (n : ℝ) * (((k : ℝ) - 1) * lam1 - (k : ℝ) * μ) :=
        mul_nonneg hn_real_pos.le (sub_nonneg.mpr hkμ_le)
      have hC₂_rel : ((k : ℝ) - 1) * C₁ =
          ((n : ℝ) - 1) * ((n - 2).choose (k - 2) : ℝ) := by
        have habs := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
        rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at habs
        have hcast : ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ) =
            C₁ * ((k - 1 : ℕ) : ℝ) := by
          dsimp only [C₁]
          exact_mod_cast habs
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k),
          Nat.cast_one] at hcast
        linarith
      have hfinal_mul : (lam1 - μ) * ((n : ℝ) - 1) * (n : ℝ) * (δ : ℝ) ≤
          (lam1 - μ) * ((n : ℝ) - 1) * (n : ℝ) * ((n - 2).choose (k - 2) : ℝ) := by
        have hm_mul := mul_le_mul_of_nonneg_left hm_le_C₁ hcoeff_nonneg
        calc
          (lam1 - μ) * ((n : ℝ) - 1) * (n : ℝ) * (δ : ℝ)
              ≤ (n : ℝ) * (((k : ℝ) - 1) * lam1 - (k : ℝ) * μ) * C₁ + μ * (n : ℝ) * C₁ := by
                linarith
          _ = (lam1 - μ) * (n : ℝ) * (((k : ℝ) - 1) * C₁) := by ring
          _ = (lam1 - μ) * (n : ℝ) * (((n : ℝ) - 1) * ((n - 2).choose (k - 2) : ℝ)) := by
                rw [hC₂_rel]
          _ = (lam1 - μ) * ((n : ℝ) - 1) * (n : ℝ) * ((n - 2).choose (k - 2) : ℝ) := by ring
      have hfactor_pos : 0 < (lam1 - μ) * ((n : ℝ) - 1) * (n : ℝ) :=
        mul_pos (mul_pos hlam_diff_pos hn1_pos) hn_real_pos
      exact Nat.cast_le.mp (le_of_mul_le_mul_left hfinal_mul hfactor_pos)

/-- For `1 ≤ n`, the `n`-th largest degree `nthLargestDegree ℱ n` of a family `ℱ` on `Fin n`
coincides with the minimum `1`-degree `ℱ.minDegreeAt 1`. -/
theorem nthLargestDegree_self_eq_minDegreeAt {n : ℕ} (hn : 1 ≤ n)
    (ℱ : Finset (Finset (Fin n))) :
    nthLargestDegree ℱ n = ℱ.minDegreeAt 1 := by
  apply le_antisymm
  · obtain ⟨X, hX, hXeq⟩ :=
      exists_card_starAt_eq_minDegreeAt ℱ (by simpa [Fintype.card_fin] using hn)
    obtain ⟨i, rfl⟩ := card_eq_one.mp hX
    exact (nthLargestDegree_self_le_elemDegree ℱ i).trans_eq
      ((elemDegree_eq_card_starAt ℱ i).trans hXeq)
  · obtain ⟨i, hi⟩ := exists_elemDegree_eq_nthLargestDegree_self hn ℱ
    exact (minDegreeAt_le_card_starAt ℱ (card_singleton i)).trans_eq
      ((elemDegree_eq_card_starAt ℱ i).symm.trans hi)

/-- **Huang–Zhao Minimum-Degree Theorem** on `Fin n`: for `2 * k < n` and any `k`-uniform
intersecting family `ℱ` on `Fin n`, `nthLargestDegree ℱ n ≤ binom (n - 2) ((k : ℤ) - 2)`. -/
theorem huangZhao_minDegree_le {n k : ℕ} (hn : 2 * k < n)
    {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    nthLargestDegree ℱ n ≤ binom (n - 2) ((k : ℤ) - 2) := by
  rw [nthLargestDegree_self_eq_minDegreeAt (by omega : 1 ≤ n) ℱ]
  simpa [Fintype.card_fin] using
    minDegreeAt_one_le_binom_of_sized_intersecting (by simpa [Fintype.card_fin] using hn) hsz hint

/-- `Nat.choose` form of the Huang–Zhao minimum-degree bound when `2 ≤ k` and `2 * k < n`:
`nthLargestDegree ℱ n ≤ (n - 2).choose (k - 2)`. -/
theorem huangZhao_minDegree_le_choose {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k < n)
    {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    nthLargestDegree ℱ n ≤ (n - 2).choose (k - 2) := by
  have h2 : (k : ℤ) - 2 = (k : ℤ) - ((2 : ℕ) : ℤ) := rfl
  simpa [h2, binom_sub_nat_of_le hk] using huangZhao_minDegree_le hn hsz hint

end HuangZhao

/-! ### 2. $m$-degree, upward closure, and uniform low $m$-degrees -/

section UniformLowMDegree

/-- The *$m$-degree* $d_i^{(m)}(\mathcal{G})$ of an element $i \in [n]$ in a (not necessarily
uniform) family $\mathcal{G}$ on `Fin n`, counting members of $\mathcal{G}$ of cardinality $m$ that
contain $i$. -/
@[expose] def mDegree {n : ℕ} (𝒢 : Finset (Finset (Fin n))) (i : Fin n) (m : ℕ) : ℕ :=
  #{A ∈ 𝒢 | i ∈ A ∧ #A = m}

/-- Definitional unfolding of `mDegree`. -/
theorem mDegree_def {n : ℕ} (𝒢 : Finset (Finset (Fin n))) (i : Fin n) (m : ℕ) :
    mDegree 𝒢 i m = #{A ∈ 𝒢 | i ∈ A ∧ #A = m} := rfl

@[simp]
theorem mDegree_empty {n : ℕ} (i : Fin n) (m : ℕ) :
    mDegree (∅ : Finset (Finset (Fin n))) i m = 0 := by
  simp [mDegree_def]

@[simp]
theorem mDegree_zero {n : ℕ} (𝒢 : Finset (Finset (Fin n))) (i : Fin n) :
    mDegree 𝒢 i 0 = 0 := by
  rw [mDegree_def, card_eq_zero, filter_eq_empty_iff]
  rintro A _ ⟨hiA, hA0⟩
  exact notMem_empty i (card_eq_zero.mp hA0 ▸ hiA)

/-- Monotonicity of `mDegree` with respect to family inclusion. -/
theorem mDegree_mono {n : ℕ} {𝒢₁ 𝒢₂ : Finset (Finset (Fin n))} (h : 𝒢₁ ⊆ 𝒢₂)
    (i : Fin n) (m : ℕ) :
    mDegree 𝒢₁ i m ≤ mDegree 𝒢₂ i m :=
  card_le_card (filter_subset_filter _ h)

/-- Identification of `mDegree 𝒢 i m` with `elemDegree` on the `m`-uniform slice of `𝒢`. -/
theorem mDegree_eq_elemDegree_filter {n : ℕ} (𝒢 : Finset (Finset (Fin n))) (i : Fin n) (m : ℕ) :
    mDegree 𝒢 i m = elemDegree {A ∈ 𝒢 | #A = m} i := by
  rw [mDegree_def, elemDegree_def]
  congr 1
  ext A
  simp only [mem_filter]
  tauto

/-- The upward closure $\overline{\mathcal{G}} = \{A \subseteq [n] \mid \exists B \in \mathcal{G},\
B \subseteq A\}$ of a finite set family $\mathcal{G}$ on `Fin n`. -/
@[expose] def upwardClosure {n : ℕ} (𝒢 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  univ.filter fun A ↦ ∃ B ∈ 𝒢, B ⊆ A

/-- Definitional unfolding of `upwardClosure`. -/
theorem upwardClosure_def {n : ℕ} (𝒢 : Finset (Finset (Fin n))) :
    upwardClosure 𝒢 = univ.filter fun A ↦ ∃ B ∈ 𝒢, B ⊆ A := rfl

@[simp, grind =]
theorem mem_upwardClosure {n : ℕ} {𝒢 : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ upwardClosure 𝒢 ↔ ∃ B ∈ 𝒢, B ⊆ A := by
  simp [upwardClosure_def]

@[simp]
theorem upwardClosure_empty {n : ℕ} :
    upwardClosure (∅ : Finset (Finset (Fin n))) = ∅ := by
  ext A
  simp

/-- Every family `𝒢` is contained in its upward closure `upwardClosure 𝒢`. -/
theorem subset_upwardClosure {n : ℕ} (𝒢 : Finset (Finset (Fin n))) :
    𝒢 ⊆ upwardClosure 𝒢 :=
  fun A hA ↦ mem_upwardClosure.mpr ⟨A, hA, Subset.rfl⟩

/-- `upwardClosure 𝒢` coincides on `Set` coercion with Mathlib's `upperClosure`. -/
theorem coe_upwardClosure_eq_upperClosure {n : ℕ} (𝒢 : Finset (Finset (Fin n))) :
    (upwardClosure 𝒢 : Set (Finset (Fin n))) =
      (upperClosure (𝒢 : Set (Finset (Fin n))) : Set (Finset (Fin n))) := by
  ext A
  simp only [mem_upwardClosure, SetLike.mem_coe, mem_upperClosure]

/-- `upwardClosure 𝒢` is upward closed (`IsUpperSet`) under subset inclusion. -/
theorem isUpperSet_upwardClosure {n : ℕ} (𝒢 : Finset (Finset (Fin n))) :
    IsUpperSet (upwardClosure 𝒢 : Set (Finset (Fin n))) := by
  rw [coe_upwardClosure_eq_upperClosure]
  exact (upperClosure (𝒢 : Set (Finset (Fin n)))).upper'

/-- Superset closure of membership in `upwardClosure 𝒢`. -/
theorem mem_upwardClosure_of_subset {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    {A B : Finset (Fin n)} (hA : A ∈ upwardClosure 𝒢) (hAB : A ⊆ B) :
    B ∈ upwardClosure 𝒢 :=
  isUpperSet_upwardClosure 𝒢 hAB hA

/-- If `𝒢` is intersecting, then its upward closure `upwardClosure 𝒢` is also intersecting. -/
theorem intersecting_upwardClosure {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hint : (𝒢 : Set (Finset (Fin n))).Intersecting) :
    ((upwardClosure 𝒢 : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Intersecting := by
  intro A₁ hA₁ A₂ hA₂ hdisj
  obtain ⟨B₁, hB₁, hsub₁⟩ := mem_upwardClosure.mp hA₁
  obtain ⟨B₂, hB₂, hsub₂⟩ := mem_upwardClosure.mp hA₂
  exact hint hB₁ hB₂ (hdisj.mono hsub₁ hsub₂)

private def finNeEquiv {n : ℕ} (i : Fin n) : {x : Fin n // x ≠ i} ≃ Fin (n - 1) where
  toFun x :=
    ⟨if x.1.val < i.val then x.1.val else x.1.val - 1, by
      have hxlt := x.1.isLt
      have hxne : x.1.val ≠ i.val := fun h ↦ x.2 (Fin.ext h)
      split_ifs <;> omega⟩
  invFun y :=
    ⟨⟨if y.val < i.val then y.val else y.val + 1, by
        have hylt := y.isLt
        have hilt := i.isLt
        split_ifs <;> omega⟩,
      by
        intro h
        have hval := congrArg Fin.val h
        dsimp only at hval
        split_ifs at hval <;> omega⟩
  left_inv x := by
    ext
    dsimp only
    have hxne : x.1.val ≠ i.val := fun h ↦ x.2 (Fin.ext h)
    split_ifs <;> omega
  right_inv y := by
    ext
    dsimp only
    split_ifs <;> omega

private def finNeEmb {n : ℕ} (i : Fin n) : Fin (n - 1) ↪ Fin n :=
  (finNeEquiv i).symm.toEmbedding.trans (Function.Embedding.subtype fun x : Fin n ↦ x ≠ i)

private lemma finNeEmb_ne {n : ℕ} (i : Fin n) (y : Fin (n - 1)) :
    finNeEmb i y ≠ i :=
  ((finNeEquiv i).symm y).2

private def unliftAround {n : ℕ} (i : Fin n) (A : Finset (Fin n)) : Finset (Fin (n - 1)) :=
  univ.filter fun y ↦ finNeEmb i y ∈ A

private def liftAround {n : ℕ} (i : Fin n) (B : Finset (Fin (n - 1))) : Finset (Fin n) :=
  insert i (B.map (finNeEmb i))

private lemma unliftAround_liftAround {n : ℕ} (i : Fin n) (B : Finset (Fin (n - 1))) :
    unliftAround i (liftAround i B) = B := by
  ext y
  simp only [unliftAround, liftAround, mem_filter, mem_univ, true_and, mem_insert,
    finNeEmb_ne i y, false_or, mem_map, (finNeEmb i).injective.eq_iff, exists_eq_right]

private lemma liftAround_unliftAround {n : ℕ} (i : Fin n) {A : Finset (Fin n)} (hiA : i ∈ A) :
    liftAround i (unliftAround i A) = A := by
  ext z
  simp only [liftAround, unliftAround, mem_insert, mem_map, mem_filter, mem_univ, true_and]
  by_cases hzi : z = i
  · subst hzi
    simp [hiA]
  · simp only [hzi, false_or]
    constructor
    · rintro ⟨y, hyA, rfl⟩
      exact hyA
    · intro hzA
      refine ⟨finNeEquiv i ⟨z, hzi⟩, ?_, ?_⟩
      · change ((finNeEquiv i).symm (finNeEquiv i ⟨z, hzi⟩)).1 ∈ A
        simpa using hzA
      · change ((finNeEquiv i).symm (finNeEquiv i ⟨z, hzi⟩)).1 = z
        simp

private lemma card_liftAround {n : ℕ} (i : Fin n) (B : Finset (Fin (n - 1))) :
    #(liftAround i B) = #B + 1 := by
  have hi_not : i ∉ B.map (finNeEmb i) := by
    rw [mem_map]
    rintro ⟨y, _, hy⟩
    exact finNeEmb_ne i y hy
  rw [liftAround, card_insert_of_notMem hi_not, card_map]

private lemma liftAround_mono {n : ℕ} (i : Fin n) {B₁ B₂ : Finset (Fin (n - 1))}
    (h : B₁ ⊆ B₂) :
    liftAround i B₁ ⊆ liftAround i B₂ :=
  insert_subset_insert i (map_subset_map.mpr h)

/-- **Uniform Low $m$-Degree Lemma (Upward-Closure Form)**: if `2 * k < n` and `𝒢` is an
intersecting family of subsets of `Fin n`, there exists an element `i : Fin n` such that
`mDegree (upwardClosure 𝒢) i m ≤ binom (n - 2) ((m : ℤ) - 2)` for every `m ≤ k`. -/
theorem exists_mDegree_upwardClosure_le {n k : ℕ} (hn : 2 * k < n)
    {𝒢 : Finset (Finset (Fin n))}
    (hint : (𝒢 : Set (Finset (Fin n))).Intersecting) :
    ∃ i : Fin n, ∀ m ≤ k, mDegree (upwardClosure 𝒢) i m ≤ binom (n - 2) ((m : ℤ) - 2) := by
  set 𝒰 := upwardClosure 𝒢
  set ℋk : Finset (Finset (Fin n)) := {A ∈ 𝒰 | #A = k}
  have hℋk_sz : (ℋk : Set (Finset (Fin n))).Sized k := fun _A hA ↦ (mem_filter.mp hA).2
  have hℋk_int : (ℋk : Set (Finset (Fin n))).Intersecting :=
    (intersecting_upwardClosure hint).mono (coe_subset.mpr (filter_subset _ _))
  have hmin_le : nthLargestDegree ℋk n ≤ binom (n - 2) ((k : ℤ) - 2) :=
    huangZhao_minDegree_le hn hℋk_sz hℋk_int
  obtain ⟨i, hi_eq⟩ := exists_elemDegree_eq_nthLargestDegree_self (by omega : 1 ≤ n) ℋk
  have hbase : mDegree 𝒰 i k ≤ binom (n - 2) ((k : ℤ) - 2) := by
    rw [mDegree_eq_elemDegree_filter]
    exact hi_eq.trans_le hmin_le
  suffices hdown : ∀ d ≤ k, mDegree 𝒰 i (k - d) ≤ binom (n - 2) (((k - d : ℕ) : ℤ) - 2) by
    refine ⟨i, fun m hmk ↦ ?_⟩
    simpa [Nat.sub_sub_self hmk] using hdown (k - m) (Nat.sub_le k m)
  intro d
  induction d with
  | zero =>
    intro _
    simpa using hbase
  | succ d ih =>
    intro hdk
    have hd_le : d ≤ k := by omega
    have hih := ih hd_le
    set m := k - (d + 1)
    have hm_succ : k - d = m + 1 := by omega
    rw [hm_succ] at hih
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0, mDegree_zero]
      exact Nat.zero_le _
    · by_contra! hgt
      set 𝒜m : Finset (Finset (Fin n)) := {A ∈ 𝒰 | i ∈ A ∧ #A = m}
      set 𝒮 : Finset (Finset (Fin (n - 1))) := 𝒜m.image (unliftAround i)
      have h𝒮_card : #𝒮 = mDegree 𝒰 i m := by
        change #𝒮 = #𝒜m
        refine card_image_of_injOn fun A₁ hA₁ A₂ hA₂ heq ↦ ?_
        have hi₁ : i ∈ A₁ := (mem_filter.mp (mem_coe.mp hA₁)).2.1
        have hi₂ : i ∈ A₂ := (mem_filter.mp (mem_coe.mp hA₂)).2.1
        rw [← liftAround_unliftAround i hi₁, ← liftAround_unliftAround i hi₂, heq]
      have h𝒮_sz : (𝒮 : Set (Finset (Fin (n - 1)))).Sized (m - 1) := by
        intro B hB
        rcases mem_image.mp (mem_coe.mp hB) with ⟨A, hA, rfl⟩
        rcases mem_filter.mp hA with ⟨_, hiA, hAm⟩
        have hc := card_liftAround i (unliftAround i A)
        rw [liftAround_unliftAround i hiA, hAm] at hc
        omega
      have hbinom_eq₁ : binom ((n - 1) - 1) (((m - 1 : ℕ) : ℤ) - 1) =
          binom (n - 2) ((m : ℤ) - 2) := by
        have h1 : (n - 1) - 1 = n - 2 := by omega
        have h2 : ((m - 1 : ℕ) : ℤ) - 1 = (m : ℤ) - 2 := by omega
        rw [h1, h2]
      have hkk := card_upShadow_gt_of_binom_lt (n := n - 1) (k := m - 1) (by omega) h𝒮_sz
        (by rwa [hbinom_eq₁, h𝒮_card])
      have hshad_le : #(∂⁺ 𝒮) ≤ mDegree 𝒰 i (m + 1) := by
        rw [mDegree_def]
        refine card_le_card_of_injOn (liftAround i) ?_ ?_
        · intro C hC
          rcases mem_upShadow_iff.mp (mem_coe.mp hC) with ⟨B, hB, x, hxB, rfl⟩
          rcases mem_image.mp hB with ⟨A, hA, rfl⟩
          rcases mem_filter.mp hA with ⟨hA𝒰, hiA, hAm⟩
          have hsub : A ⊆ liftAround i (insert x (unliftAround i A)) := by
            conv_lhs => rw [← liftAround_unliftAround i hiA]
            exact liftAround_mono i (subset_insert x _)
          have hmem𝒰 : liftAround i (insert x (unliftAround i A)) ∈ 𝒰 :=
            mem_upwardClosure_of_subset hA𝒰 hsub
          have hcardC : #(liftAround i (insert x (unliftAround i A))) = m + 1 := by
            rw [card_liftAround, card_insert_of_notMem hxB]
            have hc := card_liftAround i (unliftAround i A)
            rw [liftAround_unliftAround i hiA, hAm] at hc
            omega
          exact mem_coe.mpr (mem_filter.mpr ⟨hmem𝒰, mem_insert_self i _, hcardC⟩)
        · intro C₁ _ C₂ _ heq
          rw [← unliftAround_liftAround i C₁, ← unliftAround_liftAround i C₂, heq]
      have hbinom_eq₂ : binom (n - 2) (((m + 1 : ℕ) : ℤ) - 2) =
          ((n - 1) - 1).choose (m - 1) := by
        have hcast : ((m + 1 : ℕ) : ℤ) - 2 = ((m - 1 : ℕ) : ℤ) := by omega
        rw [hcast, binom_natCast, show n - 2 = (n - 1) - 1 by omega]
      rw [hbinom_eq₂] at hih
      omega

/-- **Uniform Low $m$-Degree Lemma**: if `2 * k < n` and `𝒢` is a (not necessarily uniform)
intersecting family of subsets of `Fin n`, there exists `i : Fin n` such that
`mDegree 𝒢 i m ≤ binom (n - 2) ((m : ℤ) - 2)` for every `m ≤ k`. -/
theorem exists_mDegree_le {n k : ℕ} (hn : 2 * k < n)
    {𝒢 : Finset (Finset (Fin n))}
    (hint : (𝒢 : Set (Finset (Fin n))).Intersecting) :
    ∃ i : Fin n, ∀ m ≤ k, mDegree 𝒢 i m ≤ binom (n - 2) ((m : ℤ) - 2) := by
  obtain ⟨i, hi⟩ := exists_mDegree_upwardClosure_le hn hint
  exact ⟨i, fun m hmk ↦ (mDegree_mono (subset_upwardClosure 𝒢) i m).trans (hi m hmk)⟩

end UniformLowMDegree

/-! ### 3. The $(2k+1)$-th largest degree upper bound and $1$-star sharpness -/

section TwoMulAddOneDegree

/-- Fiber cardinality bound for `prefixTrace`: in any `k`-uniform family `ℱ` on `Fin n` with
`ℓ ≤ n`, at most `(n - ℓ).choose (k - #X)` sets `A ∈ ℱ` have prefix intersection
`A ∩ finInitialSegment n ℓ = X`. -/
theorem card_filter_inter_finInitialSegment_le {n k ℓ : ℕ} (hℓn : ℓ ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (X : Finset (Fin n)) :
    #{A ∈ ℱ | A ∩ finInitialSegment n ℓ = X} ≤ (n - ℓ).choose (k - #X) := by
  set P := finInitialSegment n ℓ
  by_cases hXk : #X ≤ k
  · have hrem : #(univ \ P) = n - ℓ := by
      rw [card_sdiff_of_subset (subset_univ P), card_univ, Fintype.card_fin,
        card_finInitialSegment_of_le hℓn]
    have hpart : ∀ S : Finset (Fin n), (S ∩ P) ∪ (S \ P) = S := fun S ↦ by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    rw [← hrem, ← card_powersetCard (k - #X) (univ \ P)]
    refine card_le_card_of_injOn (fun A ↦ A \ P) ?_ ?_
    · intro A hA
      rcases mem_filter.mp (mem_coe.mp hA) with ⟨hAℱ, hAP⟩
      refine mem_coe.mpr (mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ A) Subset.rfl, ?_⟩)
      dsimp only
      have hsplit := card_inter_add_card_sdiff A P
      rw [hAP, hsz hAℱ] at hsplit
      omega
    · intro A₁ hA₁ A₂ hA₂ heq
      dsimp only at heq
      rcases mem_filter.mp (mem_coe.mp hA₁) with ⟨_, hAP₁⟩
      rcases mem_filter.mp (mem_coe.mp hA₂) with ⟨_, hAP₂⟩
      rw [← hpart A₁, ← hpart A₂, hAP₁, hAP₂, heq]
  · refine (card_eq_zero.mpr ?_).trans_le (Nat.zero_le _)
    rw [filter_eq_empty_iff]
    intro A hAℱ hAP
    apply hXk
    rw [← hAP]
    exact (card_le_card inter_subset_left).trans_eq (hsz hAℱ)

private lemma sum_binom_vandermonde_two_mul_add_one {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    ∑ m ∈ Icc 1 k, binom (2 * k - 1) ((m : ℤ) - 2) * (n - 2 * k - 1).choose (k - m) =
      binom (n - 2) ((k : ℤ) - 2) := by
  by_cases hk : 2 ≤ k
  · have hsub : Icc 2 k ⊆ Icc 1 k := Icc_subset_Icc_left (by omega)
    rw [← sum_subset hsub (fun m hm hm2 ↦ by
      rw [mem_Icc] at hm hm2
      rw [binom_of_neg (by omega), zero_mul])]
    have hbij : (∑ m ∈ Icc 2 k,
          binom (2 * k - 1) ((m : ℤ) - 2) * (n - 2 * k - 1).choose (k - m)) =
        ∑ r ∈ range (k - 2 + 1),
          (2 * k - 1).choose r * (n - 2 * k - 1).choose ((k - 2) - r) := by
      refine sum_bij (fun m _ ↦ m - 2) ?_ ?_ ?_ ?_
      · intro m hm
        rw [mem_Icc] at hm
        rw [mem_range]
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        rw [mem_Icc] at hm₁ hm₂
        omega
      · intro r hr
        rw [mem_range] at hr
        exact ⟨r + 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [mem_Icc] at hm
        have h2 : (m : ℤ) - 2 = (m : ℤ) - ((2 : ℕ) : ℤ) := rfl
        rw [h2, binom_sub_nat_of_le hm.1, show k - m = (k - 2) - (m - 2) by omega]
    rw [hbij]
    have hv := Nat.add_choose_eq (2 * k - 1) (n - 2 * k - 1) (k - 2)
    rw [Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (2 * k - 1).choose x * (n - 2 * k - 1).choose y)] at hv
    have hk2 : (k : ℤ) - 2 = (k : ℤ) - ((2 : ℕ) : ℤ) := rfl
    rw [← hv, show 2 * k - 1 + (n - 2 * k - 1) = n - 2 by omega, hk2,
      binom_sub_nat_of_le hk]
  · rw [binom_of_neg (by omega)]
    refine sum_eq_zero fun m hm ↦ ?_
    rw [mem_Icc] at hm
    rw [binom_of_neg (by omega), zero_mul]

private def pullPrefixSet {n ℓ : ℕ} (hℓn : ℓ ≤ n) (X : Finset (Fin n)) : Finset (Fin ℓ) :=
  univ.filter fun x ↦ Fin.castLE hℓn x ∈ X

private lemma map_pullPrefixSet_eq {n ℓ : ℕ} (hℓn : ℓ ≤ n) {X : Finset (Fin n)}
    (hX : X ⊆ finInitialSegment n ℓ) :
    (pullPrefixSet hℓn X).map (Fin.castLEEmb hℓn) = X := by
  ext y
  simp only [pullPrefixSet, mem_map, mem_filter, mem_univ, true_and, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    have hylt : y.val < ℓ := mem_finInitialSegment.mp (hX hy)
    exact ⟨⟨y.val, hylt⟩, hy, rfl⟩

/-- **The $(2k+1)$-th Largest Degree Bound**: if `2 * k + 1 ≤ n` and `ℱ` is a `k`-uniform
intersecting family of subsets of `Fin n`, then
`nthLargestDegree ℱ (2 * k + 1) ≤ binom (n - 2) ((k : ℤ) - 2)`. -/
theorem degree_two_mul_add_one_le {n k : ℕ} (hn : 2 * k + 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    nthLargestDegree ℱ (2 * k + 1) ≤ binom (n - 2) ((k : ℤ) - 2) := by
  set ℓ := 2 * k + 1
  obtain ⟨ℱ', hsh, hsz', hint', -, hdeg, -, -⟩ :=
    exists_isLShifted_intersecting_reduction (ℓ := ℓ) hsz hint
  set P := finInitialSegment n ℓ
  set 𝒢 := prefixTrace ℓ ℱ'
  have h𝒢_int : (𝒢 : Set (Finset (Fin n))).Intersecting :=
    intersecting_prefixTrace hsh hsz' hint' (by omega : 2 * k ≤ ℓ)
  set 𝒢₀ : Finset (Finset (Fin ℓ)) := 𝒢.image (pullPrefixSet hn)
  have hpull_inj : Set.InjOn (pullPrefixSet hn) (𝒢 : Set (Finset (Fin n))) := by
    intro X₁ hX₁ X₂ hX₂ heq
    rw [← map_pullPrefixSet_eq hn (subset_finInitialSegment_of_mem_prefixTrace hX₁),
      ← map_pullPrefixSet_eq hn (subset_finInitialSegment_of_mem_prefixTrace hX₂), heq]
  have h𝒢₀_int : (𝒢₀ : Set (Finset (Fin ℓ))).Intersecting := by
    intro Y₁ hY₁ Y₂ hY₂ hdisj
    rcases mem_image.mp (mem_coe.mp hY₁) with ⟨X₁, hX₁, rfl⟩
    rcases mem_image.mp (mem_coe.mp hY₂) with ⟨X₂, hX₂, rfl⟩
    have hmap := (disjoint_map (Fin.castLEEmb hn)).mpr hdisj
    rw [map_pullPrefixSet_eq hn (subset_finInitialSegment_of_mem_prefixTrace hX₁),
      map_pullPrefixSet_eq hn (subset_finInitialSegment_of_mem_prefixTrace hX₂)] at hmap
    exact h𝒢_int hX₁ hX₂ hmap
  obtain ⟨x₀, hx₀⟩ := exists_mDegree_le (n := ℓ) (k := k) (by omega : 2 * k < ℓ) h𝒢₀_int
  set i₀ : Fin n := Fin.castLE hn x₀
  have hi₀P : i₀ ∈ P := mem_finInitialSegment.mpr x₀.isLt
  have hmDeg_eq : ∀ m : ℕ, #{X ∈ 𝒢 | i₀ ∈ X ∧ #X = m} = mDegree 𝒢₀ x₀ m := by
    intro m
    rw [mDegree_def]
    refine card_nbij' (pullPrefixSet hn) (fun Y ↦ Y.map (Fin.castLEEmb hn)) ?_ ?_ ?_ ?_
    · intro X hX
      rcases mem_filter.mp (mem_coe.mp hX) with ⟨hX𝒢, hi₀X, hXm⟩
      have hcardY : #(pullPrefixSet hn X) = m := by
        rw [← card_map (Fin.castLEEmb hn),
          map_pullPrefixSet_eq hn (subset_finInitialSegment_of_mem_prefixTrace hX𝒢), hXm]
      exact mem_coe.mpr (mem_filter.mpr
        ⟨mem_image_of_mem _ hX𝒢, mem_filter.mpr ⟨mem_univ x₀, hi₀X⟩, hcardY⟩)
    · intro Y hY
      rcases mem_filter.mp (mem_coe.mp hY) with ⟨hY𝒢₀, hx₀Y, hYm⟩
      rcases mem_image.mp hY𝒢₀ with ⟨X, hX𝒢, rfl⟩
      dsimp only
      rw [map_pullPrefixSet_eq hn (subset_finInitialSegment_of_mem_prefixTrace hX𝒢)]
      have hcardX : #X = m := by
        rw [← map_pullPrefixSet_eq hn (subset_finInitialSegment_of_mem_prefixTrace hX𝒢),
          card_map, hYm]
      exact mem_coe.mpr (mem_filter.mpr ⟨hX𝒢, (mem_filter.mp hx₀Y).2, hcardX⟩)
    · intro X hX
      exact map_pullPrefixSet_eq hn
        (subset_finInitialSegment_of_mem_prefixTrace (mem_filter.mp (mem_coe.mp hX)).1)
    · intro Y hY
      rcases mem_image.mp (mem_filter.mp (mem_coe.mp hY)).1 with ⟨X, hX𝒢, rfl⟩
      dsimp only
      rw [map_pullPrefixSet_eq hn (subset_finInitialSegment_of_mem_prefixTrace hX𝒢)]
  have hstar_decomp : {A ∈ ℱ' | i₀ ∈ A} =
      ({X ∈ 𝒢 | i₀ ∈ X}).biUnion (fun X ↦ {A ∈ ℱ' | A ∩ P = X}) := by
    ext A
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hAℱ', hi₀A⟩
      exact ⟨A ∩ P, ⟨mem_prefixTrace.mpr ⟨A, hAℱ', rfl⟩, mem_inter.mpr ⟨hi₀A, hi₀P⟩⟩, hAℱ', rfl⟩
    · rintro ⟨X, ⟨_, hi₀X⟩, hAℱ', rfl⟩
      exact ⟨hAℱ', (mem_inter.mp hi₀X).1⟩
  have hdisj_X : (({X ∈ 𝒢 | i₀ ∈ X} : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).PairwiseDisjoint (fun X ↦ {A ∈ ℱ' | A ∩ P = X}) := by
    intro X₁ _ X₂ _ hne
    refine disjoint_left.mpr fun A hA₁ hA₂ ↦ hne ?_
    exact (mem_filter.mp hA₁).2.symm.trans (mem_filter.mp hA₂).2
  have hlayer_decomp : {X ∈ 𝒢 | i₀ ∈ X} =
      (Icc 1 k).biUnion (fun m ↦ {X ∈ 𝒢 | i₀ ∈ X ∧ #X = m}) := by
    ext X
    simp only [mem_filter, mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨hX𝒢, hi₀X⟩
      rcases mem_prefixTrace.mp hX𝒢 with ⟨A, hAℱ', hAP⟩
      have h1 : 1 ≤ #X := card_pos.mpr ⟨i₀, hi₀X⟩
      have hk_le : #X ≤ k := by
        rw [← hAP]
        exact (card_le_card inter_subset_left).trans_eq (hsz' hAℱ')
      exact ⟨#X, ⟨h1, hk_le⟩, hX𝒢, hi₀X, rfl⟩
    · rintro ⟨m, _, hX𝒢, hi₀X, _⟩
      exact ⟨hX𝒢, hi₀X⟩
  have hdisj_m : ((Icc 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m ↦ {X ∈ 𝒢 | i₀ ∈ X ∧ #X = m}) := by
    intro m₁ _ m₂ _ hne
    refine disjoint_left.mpr fun X hX₁ hX₂ ↦ hne ?_
    exact (mem_filter.mp hX₁).2.2.symm.trans (mem_filter.mp hX₂).2.2
  have helem_bound : elemDegree ℱ' i₀ ≤ binom (n - 2) ((k : ℤ) - 2) := by
    rw [elemDegree_def, hstar_decomp, card_biUnion hdisj_X, hlayer_decomp, sum_biUnion hdisj_m]
    calc
      ∑ m ∈ Icc 1 k, ∑ X ∈ {X ∈ 𝒢 | i₀ ∈ X ∧ #X = m}, #{A ∈ ℱ' | A ∩ P = X}
          ≤ ∑ m ∈ Icc 1 k,
              ∑ _X ∈ {X ∈ 𝒢 | i₀ ∈ X ∧ #X = m}, (n - ℓ).choose (k - m) := by
            refine sum_le_sum fun m _ ↦ sum_le_sum fun X hX ↦ ?_
            have hXm : #X = m := (mem_filter.mp hX).2.2
            simpa [P, hXm] using card_filter_inter_finInitialSegment_le hn hsz' X
      _ = ∑ m ∈ Icc 1 k, mDegree 𝒢₀ x₀ m * (n - 2 * k - 1).choose (k - m) := by
            refine sum_congr rfl fun m _ ↦ ?_
            rw [sum_const, smul_eq_mul, hmDeg_eq m, show n - ℓ = n - 2 * k - 1 by omega]
      _ ≤ ∑ m ∈ Icc 1 k, binom (2 * k - 1) ((m : ℤ) - 2) * (n - 2 * k - 1).choose (k - m) := by
            refine sum_le_sum fun m hm ↦ ?_
            have hmk : m ≤ k := (mem_Icc.mp hm).2
            have hℓ2 : ℓ - 2 = 2 * k - 1 := by omega
            exact Nat.mul_le_mul_right _ (hℓ2 ▸ hx₀ m hmk)
      _ = binom (n - 2) ((k : ℤ) - 2) := sum_binom_vandermonde_two_mul_add_one hn
  exact (hdeg i₀ hi₀P).trans helem_bound

/-- `Nat.choose` form of the $(2k+1)$-th largest degree bound when `2 ≤ k` and `2 * k + 1 ≤ n`:
`nthLargestDegree ℱ (2 * k + 1) ≤ (n - 2).choose (k - 2)`. -/
theorem degree_two_mul_add_one_le_choose {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    nthLargestDegree ℱ (2 * k + 1) ≤ (n - 2).choose (k - 2) := by
  have h2 : (k : ℤ) - 2 = (k : ℤ) - ((2 : ℕ) : ℤ) := rfl
  simpa [h2, binom_sub_nat_of_le hk] using degree_two_mul_add_one_le hn hsz hint

/-- The $k$-uniform $1$-star family $\{A \in \binom{[n]}{k} \mid x_0 \in A\}$ centered at
`x₀ : Fin n`. -/
@[expose] def oneStarFamily (n k : ℕ) (x₀ : Fin n) : Finset (Finset (Fin n)) :=
  {A ∈ (univ : Finset (Fin n)).powersetCard k | x₀ ∈ A}

/-- Definitional unfolding of `oneStarFamily`. -/
theorem oneStarFamily_def (n k : ℕ) (x₀ : Fin n) :
    oneStarFamily n k x₀ = {A ∈ (univ : Finset (Fin n)).powersetCard k | x₀ ∈ A} := rfl

@[simp, grind =]
theorem mem_oneStarFamily {n k : ℕ} {x₀ : Fin n} {A : Finset (Fin n)} :
    A ∈ oneStarFamily n k x₀ ↔ #A = k ∧ x₀ ∈ A := by
  simp [oneStarFamily_def]

/-- Exact identification of `oneStarFamily n k x₀` with `Finset.starFamily x₀ k`. -/
theorem oneStarFamily_eq_starFamily (n k : ℕ) (x₀ : Fin n) :
    oneStarFamily n k x₀ = starFamily x₀ k := by
  ext A
  simp

/-- Every `oneStarFamily n k x₀` is `k`-uniform (`Set.Sized k`). -/
theorem sized_oneStarFamily (n k : ℕ) (x₀ : Fin n) :
    ((oneStarFamily n k x₀ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized k := by
  rw [oneStarFamily_eq_starFamily]
  exact sized_starFamily x₀ k

/-- Every `oneStarFamily n k x₀` is intersecting (`Set.Intersecting`). -/
theorem intersecting_oneStarFamily (n k : ℕ) (x₀ : Fin n) :
    ((oneStarFamily n k x₀ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Intersecting := by
  rw [oneStarFamily_eq_starFamily]
  exact intersecting_starFamily x₀ k

/-- For `1 ≤ k`, the center `x₀` of `oneStarFamily n k x₀` has degree `(n - 1).choose (k - 1)`. -/
theorem elemDegree_oneStarFamily_self {n k : ℕ} (hk : 1 ≤ k) (x₀ : Fin n) :
    elemDegree (oneStarFamily n k x₀) x₀ = (n - 1).choose (k - 1) := by
  rw [elemDegree_def]
  have heq : {A ∈ oneStarFamily n k x₀ | x₀ ∈ A} = oneStarFamily n k x₀ := by
    ext A
    simp only [mem_filter, mem_oneStarFamily, and_iff_left_iff_imp]
    exact And.right
  rw [heq, oneStarFamily_eq_starFamily, card_starFamily x₀ hk, Fintype.card_fin]

/-- For `2 ≤ k` and `i ≠ x₀`, element `i` has degree `(n - 2).choose (k - 2)` in
`oneStarFamily n k x₀`. -/
theorem elemDegree_oneStarFamily_of_ne {n k : ℕ} (hk : 2 ≤ k) {x₀ i : Fin n} (hne : i ≠ x₀) :
    elemDegree (oneStarFamily n k x₀) i = (n - 2).choose (k - 2) := by
  rw [elemDegree_def]
  have heq : {A ∈ oneStarFamily n k x₀ | i ∈ A} =
      ((univ : Finset (Fin n)).powersetCard k).filter ({x₀, i} ⊆ ·) := by
    ext A
    simp only [mem_filter, mem_oneStarFamily, mem_powersetCard_univ, insert_subset_iff,
      singleton_subset_iff, and_assoc]
  rw [heq, Johnson.card_powersetCard_filter_subset (subset_univ {x₀, i}) k]
  have hpair : #({x₀, i} : Finset (Fin n)) = 2 := card_pair hne.symm
  rw [hpair, card_univ, Fintype.card_fin, ite_eq_left hk]

/-- For `2 ≤ k` and every `2 ≤ ℓ ≤ n`, the `ℓ`-th largest degree of `oneStarFamily n k x₀` is
`(n - 2).choose (k - 2)`. -/
theorem nthLargestDegree_oneStarFamily_of_mem_Icc {n k ℓ : ℕ} (hk : 2 ≤ k)
    (hℓ1 : 2 ≤ ℓ) (hℓ2 : ℓ ≤ n) (x₀ : Fin n) :
    nthLargestDegree (oneStarFamily n k x₀) ℓ = (n - 2).choose (k - 2) := by
  set M := (n - 2).choose (k - 2)
  have hcenter_ge : M ≤ elemDegree (oneStarFamily n k x₀) x₀ := by
    rw [elemDegree_oneStarFamily_self (by omega : 1 ≤ k) x₀]
    have hp := Nat.choose_succ_succ (n - 2) (k - 2)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 2 + 1 = n - 1 by omega,
      show k - 2 + 1 = k - 1 by omega] at hp
    omega
  apply le_antisymm
  · rw [nthLargestDegree_le_iff_card_filter_lt (by omega : 1 ≤ ℓ) hℓ2]
    have hsub : ({i ∈ univ | M < elemDegree (oneStarFamily n k x₀) i} : Finset (Fin n)) ⊆ {x₀} := by
      intro i hi
      rw [mem_singleton]
      by_contra hne
      have hdeg := elemDegree_oneStarFamily_of_ne hk hne
      exact (mem_filter.mp hi).2.ne' hdeg
    exact (card_le_card hsub).trans_lt (by rw [card_singleton]; omega)
  · rw [le_nthLargestDegree_iff_le_card_filter (by omega : 1 ≤ ℓ) hℓ2]
    have huniv :
        ({i ∈ univ | M ≤ elemDegree (oneStarFamily n k x₀) i} : Finset (Fin n)) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      by_cases hix : i = x₀
      · subst hix
        exact hcenter_ge
      · exact (elemDegree_oneStarFamily_of_ne hk hix).ge
    rw [huniv, card_univ, Fintype.card_fin]
    exact hℓ2

/-- **Sharpness at $\ell = 2k + 1$**: for `2 ≤ k` and `2 * k + 1 ≤ n`, `oneStarFamily n k x₀`
attains `nthLargestDegree (oneStarFamily n k x₀) (2 * k + 1) = (n - 2).choose (k - 2)`. -/
theorem nthLargestDegree_oneStarFamily_two_mul_add_one {n k : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k + 1 ≤ n) (x₀ : Fin n) :
    nthLargestDegree (oneStarFamily n k x₀) (2 * k + 1) = (n - 2).choose (k - 2) :=
  nthLargestDegree_oneStarFamily_of_mem_Icc hk (by omega) hn x₀

/-- **Sharpness at $\ell = n$**: for `2 ≤ k` and `2 ≤ n` (in particular whenever `2 * k + 1 ≤ n`),
`oneStarFamily n k x₀` attains `nthLargestDegree (oneStarFamily n k x₀) n = (n - 2).choose (k - 2)`.
-/
theorem nthLargestDegree_oneStarFamily_self {n k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (x₀ : Fin n) :
    nthLargestDegree (oneStarFamily n k x₀) n = (n - 2).choose (k - 2) :=
  nthLargestDegree_oneStarFamily_of_mem_Icc hk hn le_rfl x₀

end TwoMulAddOneDegree

/-! ### 4. Hilton–Milner extremal degree example -/

section HiltonMilnerExample

/-- The Hilton–Milner $k$-uniform intersecting family on `Fin n` (for `k + 1 ≤ n`), instantiating
`Finset.hiltonMilnerFamily` at center $c = 0$ and edge
$E = \{1, \dots, k\} = [k+1] \setminus \{0\}$, totalized to `∅` when `n < k + 1`. -/
@[expose] def hiltonMilnerExample (n k : ℕ) : Finset (Finset (Fin n)) :=
  if hn : k + 1 ≤ n then
    let c : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hn⟩
    hiltonMilnerFamily c ((finInitialSegment n (k + 1)).erase c)
  else ∅

/-- Definitional unfolding of `hiltonMilnerExample`. -/
theorem hiltonMilnerExample_def (n k : ℕ) :
    hiltonMilnerExample n k =
      if hn : k + 1 ≤ n then
        let c : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hn⟩
        hiltonMilnerFamily c ((finInitialSegment n (k + 1)).erase c)
      else ∅ := rfl

@[simp]
theorem hiltonMilnerExample_zero_left (k : ℕ) :
    hiltonMilnerExample 0 k = ∅ := by
  simp [hiltonMilnerExample_def]

/-- Exact identification of `hiltonMilnerExample n k` with `Finset.hiltonMilnerFamily` when
`k + 1 ≤ n`. -/
theorem hiltonMilnerExample_eq_hiltonMilnerFamily {n k : ℕ} (hn : k + 1 ≤ n) :
    hiltonMilnerExample n k =
      hiltonMilnerFamily (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hn⟩ : Fin n)
        ((finInitialSegment n (k + 1)).erase
          ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hn⟩) := by
  rw [hiltonMilnerExample_def, dite_eq_left hn]

/-- When `k + 1 ≤ n`, `hiltonMilnerExample n k` is `k`-uniform (`Set.Sized k`). -/
theorem sized_hiltonMilnerExample {n k : ℕ} (hn : k + 1 ≤ n) :
    ((hiltonMilnerExample n k : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized k := by
  set c : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hn⟩
  set E : Finset (Fin n) := (finInitialSegment n (k + 1)).erase c
  have hc_mem : c ∈ finInitialSegment n (k + 1) := mem_finInitialSegment.mpr (Nat.zero_lt_succ k)
  have hE_card : #E = k := by
    rw [card_erase_of_mem hc_mem, card_finInitialSegment_of_le hn]
    omega
  rw [hiltonMilnerExample_eq_hiltonMilnerFamily hn]
  have h := sized_hiltonMilnerFamily c E
  rwa [hE_card] at h

/-- When `1 ≤ k` and `k + 1 ≤ n`, `hiltonMilnerExample n k` is intersecting (`Set.Intersecting`). -/
theorem intersecting_hiltonMilnerExample {n k : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    ((hiltonMilnerExample n k : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Intersecting := by
  set c : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hn⟩
  set E : Finset (Fin n) := (finInitialSegment n (k + 1)).erase c
  have hc_mem : c ∈ finInitialSegment n (k + 1) := mem_finInitialSegment.mpr (Nat.zero_lt_succ k)
  have hE_ge : 1 ≤ #E := by
    rw [card_erase_of_mem hc_mem, card_finInitialSegment_of_le hn]
    omega
  rw [hiltonMilnerExample_eq_hiltonMilnerFamily hn]
  exact intersecting_hiltonMilnerFamily hE_ge

private lemma elemDegree_hiltonMilnerExample_zero {n k : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    elemDegree (hiltonMilnerExample n k) ⟨0, by omega⟩ =
      (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) := by
  have hn1 : 1 ≤ n := by omega
  set c : Fin n := ⟨0, hn1⟩
  set P := finInitialSegment n (k + 1)
  set E := P.erase c
  have hcP : c ∈ P := mem_finInitialSegment.mpr (Nat.zero_lt_succ k)
  have hcE : c ∉ E := notMem_erase c P
  have hE_card : #E = k := by
    rw [card_erase_of_mem hcP, card_finInitialSegment_of_le hn]
    omega
  rw [elemDegree_def, hiltonMilnerExample_eq_hiltonMilnerFamily hn, hiltonMilnerFamily_def,
    hE_card]
  have hfilter_eq :
      {A ∈ insert E {A ∈ (univ : Finset (Fin n)).powersetCard k | c ∈ A ∧ ¬ Disjoint A E} |
        c ∈ A} =
      starFamily c k \ {A ∈ starFamily c k | Disjoint A E} := by
    ext A
    simp only [mem_filter, mem_insert, mem_powersetCard_univ, mem_sdiff, mem_starFamily]
    constructor
    · rintro ⟨rfl | ⟨hAk, hcA, hnd⟩, hcA'⟩
      · exact (hcE hcA').elim
      · exact ⟨⟨hAk, hcA⟩, fun ⟨_, hd⟩ ↦ hnd hd⟩
    · rintro ⟨⟨hAk, hcA⟩, hnot⟩
      exact ⟨Or.inr ⟨hAk, hcA, fun hd ↦ hnot ⟨⟨hAk, hcA⟩, hd⟩⟩, hcA⟩
  have hsub : {A ∈ starFamily c k | Disjoint A E} ⊆ starFamily c k := filter_subset _ _
  have hdisj_card : #{A ∈ starFamily c k | Disjoint A E} = (n - k - 1).choose (k - 1) := by
    have hrem : #(univ \ P) = n - k - 1 := by
      rw [card_sdiff_of_subset (subset_univ P), card_univ, Fintype.card_fin,
        card_finInitialSegment_of_le hn]
      omega
    rw [← hrem, ← card_powersetCard (k - 1) (univ \ P)]
    refine card_nbij' (fun A ↦ A.erase c) (fun B ↦ insert c B) ?_ ?_ ?_ ?_
    · intro A hA
      rcases mem_filter.mp (mem_coe.mp hA) with ⟨hAs, hdAE⟩
      rcases mem_starFamily.mp hAs with ⟨hAk, hcA⟩
      refine mem_coe.mpr (mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩)
      · rcases mem_erase.mp hx with ⟨hxc, hxA⟩
        refine mem_sdiff.mpr ⟨mem_univ x, fun hxP ↦ ?_⟩
        exact disjoint_left.mp hdAE hxA (mem_erase.mpr ⟨hxc, hxP⟩)
      · rw [card_erase_of_mem hcA, hAk]
    · intro B hB
      rcases mem_powersetCard.mp (mem_coe.mp hB) with ⟨hBU, hBk⟩
      have hcB : c ∉ B := fun hcB ↦ (mem_sdiff.mp (hBU hcB)).2 hcP
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_starFamily.mpr ⟨?_, mem_insert_self c B⟩, ?_⟩)
      · rw [card_insert_of_notMem hcB, hBk]
        omega
      · rw [disjoint_left]
        intro x hxins hxE
        rcases mem_insert.mp hxins with rfl | hxB
        · exact hcE hxE
        · exact (mem_sdiff.mp (hBU hxB)).2 (mem_of_mem_erase hxE)
    · intro A hA
      exact insert_erase (mem_starFamily.mp (mem_filter.mp (mem_coe.mp hA)).1).2
    · intro B hB
      have hcB : c ∉ B := fun hcB ↦
        (mem_sdiff.mp ((mem_powersetCard.mp (mem_coe.mp hB)).1 hcB)).2 hcP
      exact erase_insert hcB
  rw [hfilter_eq, card_sdiff_of_subset hsub, card_starFamily c hk, Fintype.card_fin, hdisj_card]

private lemma elemDegree_hiltonMilnerExample_of_mem_erase {n k : ℕ} (hk : 2 ≤ k)
    (hn : k + 1 ≤ n) {x : Fin n} (hx : x ∈ (finInitialSegment n (k + 1)).erase ⟨0, x.pos⟩) :
    elemDegree (hiltonMilnerExample n k) x = (n - 2).choose (k - 2) + 1 := by
  have hn1 : 1 ≤ n := x.pos
  set c : Fin n := ⟨0, hn1⟩
  set P := finInitialSegment n (k + 1)
  set E : Finset (Fin n) := P.erase c
  have hcP : c ∈ P := mem_finInitialSegment.mpr (Nat.zero_lt_succ k)
  have hE_card : #E = k := by
    rw [card_erase_of_mem hcP, card_finInitialSegment_of_le hn]
    omega
  have hxc : x ≠ c := (mem_erase.mp hx).1
  have hxE : x ∈ E := hx
  have hcE : c ∉ E := notMem_erase c _
  rw [elemDegree_def, hiltonMilnerExample_eq_hiltonMilnerFamily hn, hiltonMilnerFamily_def,
    hE_card]
  have hfilter_eq :
      {A ∈ insert E {A ∈ (univ : Finset (Fin n)).powersetCard k | c ∈ A ∧ ¬ Disjoint A E} |
        x ∈ A} =
      insert E (((univ : Finset (Fin n)).powersetCard k).filter ({c, x} ⊆ ·)) := by
    ext A
    simp only [mem_filter, mem_insert, mem_powersetCard_univ, insert_subset_iff,
      singleton_subset_iff]
    constructor
    · rintro ⟨rfl | ⟨hAk, hcA, _⟩, hxA⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hAk, hcA, hxA⟩
    · rintro (rfl | ⟨hAk, hcA, hxA⟩)
      · exact ⟨Or.inl rfl, hxE⟩
      · exact ⟨Or.inr ⟨hAk, hcA, not_disjoint_iff.mpr ⟨x, hxA, hxE⟩⟩, hxA⟩
  have hE_not : E ∉ ((univ : Finset (Fin n)).powersetCard k).filter ({c, x} ⊆ ·) := by
    intro hm
    exact hcE ((insert_subset_iff.mp (mem_filter.mp hm).2).1)
  rw [hfilter_eq, card_insert_of_notMem hE_not,
    Johnson.card_powersetCard_filter_subset (subset_univ {c, x}) k,
    card_pair hxc.symm, card_univ, Fintype.card_fin, ite_eq_left hk, add_comm]

private lemma elemDegree_hiltonMilnerExample_le_of_notMem {n k : ℕ} (hk : 2 ≤ k)
    (hn : k + 1 ≤ n) {x : Fin n} (hx : x ∉ finInitialSegment n (k + 1)) :
    elemDegree (hiltonMilnerExample n k) x ≤ (n - 2).choose (k - 2) := by
  have hn1 : 1 ≤ n := x.pos
  set c : Fin n := ⟨0, hn1⟩
  set P := finInitialSegment n (k + 1)
  set E : Finset (Fin n) := P.erase c
  have hcP : c ∈ P := mem_finInitialSegment.mpr (Nat.zero_lt_succ k)
  have hE_card : #E = k := by
    rw [card_erase_of_mem hcP, card_finInitialSegment_of_le hn]
    omega
  have hxc : x ≠ c := fun h ↦ hx (h ▸ hcP)
  have hxE : x ∉ E := fun h ↦ hx (mem_of_mem_erase h)
  rw [elemDegree_def, hiltonMilnerExample_eq_hiltonMilnerFamily hn, hiltonMilnerFamily_def,
    hE_card]
  have hsub :
      {A ∈ insert E {A ∈ (univ : Finset (Fin n)).powersetCard k | c ∈ A ∧ ¬ Disjoint A E} |
        x ∈ A} ⊆
      ((univ : Finset (Fin n)).powersetCard k).filter ({c, x} ⊆ ·) := by
    intro A hA
    rcases mem_filter.mp hA with ⟨hAins, hxA⟩
    rcases mem_insert.mp hAins with rfl | hAf
    · exact (hxE hxA).elim
    · rcases mem_filter.mp hAf with ⟨hAk, hcA, _⟩
      exact mem_filter.mpr ⟨hAk, insert_subset_iff.mpr ⟨hcA, singleton_subset_iff.mpr hxA⟩⟩
  exact (card_le_card hsub).trans_eq <| by
    rw [Johnson.card_powersetCard_filter_subset (subset_univ {c, x}) k,
      card_pair hxc.symm, card_univ, Fintype.card_fin, ite_eq_left hk]

private lemma choose_add_one_le_hiltonMilner_center {n k : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    (n - 2).choose (k - 2) + 1 ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) := by
  have hp := Nat.choose_succ_succ (n - 2) (k - 2)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 2 + 1 = n - 1 by omega,
    show k - 2 + 1 = k - 1 by omega] at hp
  suffices hstep : 1 + (n - k - 1).choose (k - 1) ≤ (n - 2).choose (k - 1) by omega
  by_cases hlt : n - k - 1 < k - 1
  · rw [Nat.choose_eq_zero_of_lt hlt, add_zero]
    exact Nat.choose_pos (by omega : k - 1 ≤ n - 2)
  · have hp₂ := Nat.choose_succ_succ (n - k - 1) (k - 2)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - k - 1 + 1 = n - k by omega,
      show k - 2 + 1 = k - 1 by omega] at hp₂
    have hpos : 1 ≤ (n - k - 1).choose (k - 2) := Nat.choose_pos (by omega)
    have hmono : (n - k).choose (k - 1) ≤ (n - 2).choose (k - 1) :=
      Nat.choose_le_choose (k - 1) (by omega)
    omega

/-- **Maximum Degree of the Hilton–Milner Family**: for `2 ≤ k` and `k + 1 ≤ n`,
`nthLargestDegree (hiltonMilnerExample n k) 1` equals
`(n - 1).choose (k - 1) - (n - k - 1).choose (k - 1)`. -/
theorem nthLargestDegree_hiltonMilnerExample_one {n k : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    nthLargestDegree (hiltonMilnerExample n k) 1 =
      (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) := by
  set M := (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1)
  set c : Fin n := ⟨0, by omega⟩
  have hcenter : elemDegree (hiltonMilnerExample n k) c = M :=
    elemDegree_hiltonMilnerExample_zero (by omega) hn
  have hdom : (n - 2).choose (k - 2) + 1 ≤ M := choose_add_one_le_hiltonMilner_center hk hn
  have hall_le : ∀ x : Fin n, elemDegree (hiltonMilnerExample n k) x ≤ M := by
    intro x
    by_cases hxc : x = c
    · subst hxc
      exact hcenter.le
    · by_cases hxP : x ∈ finInitialSegment n (k + 1)
      · have hxE : x ∈ (finInitialSegment n (k + 1)).erase c := mem_erase.mpr ⟨hxc, hxP⟩
        exact (elemDegree_hiltonMilnerExample_of_mem_erase hk hn hxE).trans_le hdom
      · exact (elemDegree_hiltonMilnerExample_le_of_notMem hk hn hxP).trans (by omega)
  apply le_antisymm
  · rw [nthLargestDegree_le_iff_card_filter_lt le_rfl (by omega : 1 ≤ n)]
    have hemp : ({i ∈ univ | M < elemDegree (hiltonMilnerExample n k) i} : Finset (Fin n)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x _
      exact not_lt.mpr (hall_le x)
    rw [hemp, card_empty]
    exact Nat.zero_lt_one
  · rw [le_nthLargestDegree_iff_le_card_filter le_rfl (by omega : 1 ≤ n)]
    exact card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcenter.ge⟩⟩

/-- **Second through $(k+1)$-th Largest Degrees of the Hilton–Milner Family**: for `2 ≤ k`,
`k + 1 ≤ n`, and every `j` with `2 ≤ j ≤ k + 1`,
`nthLargestDegree (hiltonMilnerExample n k) j = (n - 2).choose (k - 2) + 1`. -/
theorem nthLargestDegree_hiltonMilnerExample_of_mem_Icc {n k : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    {j : ℕ} (hj1 : 2 ≤ j) (hj2 : j ≤ k + 1) :
    nthLargestDegree (hiltonMilnerExample n k) j = (n - 2).choose (k - 2) + 1 := by
  set M := (n - 2).choose (k - 2) + 1
  set c : Fin n := ⟨0, by omega⟩
  set P := finInitialSegment n (k + 1)
  have hcenter_ge : M ≤ elemDegree (hiltonMilnerExample n k) c := by
    rw [elemDegree_hiltonMilnerExample_zero (by omega) hn]
    exact choose_add_one_le_hiltonMilner_center hk hn
  apply le_antisymm
  · rw [nthLargestDegree_le_iff_card_filter_lt (by omega : 1 ≤ j) (hj2.trans hn)]
    have hsub :
        ({x ∈ univ | M < elemDegree (hiltonMilnerExample n k) x} : Finset (Fin n)) ⊆ {c} := by
      intro x hx
      rw [mem_singleton]
      by_contra hxc
      have hx_gt := (mem_filter.mp hx).2
      by_cases hxP : x ∈ P
      · have hxE : x ∈ P.erase c := mem_erase.mpr ⟨hxc, hxP⟩
        exact hx_gt.ne' (elemDegree_hiltonMilnerExample_of_mem_erase hk hn hxE)
      · have hle := elemDegree_hiltonMilnerExample_le_of_notMem hk hn hxP
        omega
    exact (card_le_card hsub).trans_lt (by rw [card_singleton]; omega)
  · rw [le_nthLargestDegree_iff_le_card_filter (by omega : 1 ≤ j) (hj2.trans hn)]
    have hsub : P ⊆ {x ∈ (univ : Finset (Fin n)) | M ≤ elemDegree (hiltonMilnerExample n k) x} := by
      intro x hxP
      refine mem_filter.mpr ⟨mem_univ x, ?_⟩
      by_cases hxc : x = c
      · subst hxc
        exact hcenter_ge
      · exact (elemDegree_hiltonMilnerExample_of_mem_erase hk hn
          (mem_erase.mpr ⟨hxc, hxP⟩)).ge
    calc
      j ≤ k + 1 := hj2
      _ = #P := (card_finInitialSegment_of_le (n := n) hn).symm
      _ ≤ #{x ∈ (univ : Finset (Fin n)) | M ≤ elemDegree (hiltonMilnerExample n k) x} :=
            card_le_card hsub

end HiltonMilnerExample

end Papers.arxiv_2602_01692
