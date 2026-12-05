module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Abel Castellanos-Joo, Deepak Kapur,
   "Computing Certificates in Archimedean Univariate Saturated Quadratic Modules",
   arXiv:2605.18980 (v1), https://arxiv.org/abs/2605.18980. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.Optimization.SumOfSquares.UnivariateBasicLemma
public import Papers.arxiv_2605_18980.Defs

import PaperLib.FieldTheory.IsRealClosed.Polynomial

/-!
# Preordering Product Certificates (Appendix B)

Formalization of Appendix B (`sec:addit-constr-from` and `sec:addit-constr-from-corr`,
`main.tex:2475-2512`) of `arXiv:2605.18980v1`:

1. Squarefree subset-product identities (`prod_mul_prod_eq_sq_inter_mul_symmDiff`) and
   Proposition B.1 (`preordering_squarefree_product_cert`).
2. Even-power semialgebraic-set sensitivity (`uniBasicClosedSet_even_pow_mul_ne_iff`) and
   even-power extraction over natural generators (`preordering_even_pow_extraction_cert`).
3. Explicit preordering multiplication coefficients (`preorderingMulCoeffs`) and Corollary B.2
   (`preordering_mul_explicit_cert`).
-/

public section

namespace Papers.arxiv_2605_18980

open Polynomial Set

/-! ### Helper Lemmas on Ordered Intervals -/

section Helpers

private lemma IsOrderedIntervalFamily.le {K : Type*} [Preorder K] {n : ℕ} {a b : Fin n → K}
    (ho : IsOrderedIntervalFamily a b) (i : Fin n) : a i ≤ b i :=
  (isOrderedIntervalFamily_iff.mp ho).1 i

private lemma IsOrderedIntervalFamily.lt {K : Type*} [Preorder K] {n : ℕ} {a b : Fin n → K}
    (ho : IsOrderedIntervalFamily a b) {i j : Fin n} (hij : i < j) : b i < a j :=
  (isOrderedIntervalFamily_iff.mp ho).2 i j hij

private lemma IsOrderedIntervalFamily.b_lt_b {K : Type*} [Preorder K] {n : ℕ} {a b : Fin n → K}
    (ho : IsOrderedIntervalFamily a b) {i j : Fin n} (hij : i < j) : b i < b j :=
  (ho.lt hij).trans_le (ho.le j)

end Helpers

/-! ### Appendix B: Preordering Product Certificates (`sec:addit-constr-from`) -/

section AppendixBPreorderingProducts

/-- Combinatorial identity for products of generator subsets:
`(∏ g ∈ I, g) * (∏ g ∈ J, g) = (∏ g ∈ I ∩ J, g) ^ 2 * ∏ g ∈ symmDiff I J, g`. -/
theorem prod_mul_prod_eq_sq_inter_mul_symmDiff {R : Type*} [CommRing R] [DecidableEq R]
    (I J : Finset R) :
    (∏ g ∈ I, g) * (∏ g ∈ J, g) =
      (∏ g ∈ I ∩ J, g) ^ 2 * ∏ g ∈ symmDiff I J, g := by
  have hd1 : Disjoint (I ∩ J) (I \ J) := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd2 : Disjoint (I ∩ J) (J \ I) := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hpI : ∏ g ∈ I, g = (∏ g ∈ I ∩ J, g) * ∏ g ∈ I \ J, g := by
    rw [← Finset.prod_union hd1]; congr 1
    ext; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hpJ : ∏ g ∈ J, g = (∏ g ∈ I ∩ J, g) * ∏ g ∈ J \ I, g := by
    rw [← Finset.prod_union hd2]; congr 1
    ext; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [hpI, hpJ, Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]; ring

/-- **Appendix B, Proposition B.1 (squarefree product certificate)**
(`sec:addit-constr-from`, `main.tex:2475-2498`):
for `I, J ⊆ G` and sums of squares `σ_i, σ_j`, `(σ_i * ∏ g ∈ I, g) * (σ_j * ∏ g ∈ J, g)` equals
`(σ_i * σ_j * (∏ g ∈ I ∩ J, g) ^ 2) * ∏ g ∈ symmDiff I J, g` with `symmDiff I J ⊆ G` and
`IsSumSq (σ_i * σ_j * (∏ g ∈ I ∩ J, g) ^ 2)`. -/
theorem preordering_squarefree_product_cert {R : Type*} [CommRing R] [DecidableEq R]
    (G : Finset R) {I J : Finset R} (hI : I ∈ G.powerset) (hJ : J ∈ G.powerset)
    {σ_i σ_j : R} (hσ_i : IsSumSq σ_i) (hσ_j : IsSumSq σ_j) :
    symmDiff I J ∈ G.powerset ∧
      IsSumSq (σ_i * σ_j * (∏ g ∈ I ∩ J, g) ^ 2) ∧
      (σ_i * ∏ g ∈ I, g) * (σ_j * ∏ g ∈ J, g) =
        (σ_i * σ_j * (∏ g ∈ I ∩ J, g) ^ 2) * ∏ g ∈ symmDiff I J, g := by
  refine ⟨Finset.mem_powerset.mpr (Finset.symmDiff_subset_union.trans (Finset.union_subset
      (Finset.mem_powerset.mp hI) (Finset.mem_powerset.mp hJ))),
    (hσ_i.mul hσ_j).mul (IsSquare.sq _).isSumSq, ?_⟩
  rw [mul_mul_mul_comm, prod_mul_prod_eq_sq_inter_mul_symmDiff]; ring

/-- **Even-power semialgebraic-set sensitivity characterization** (`main.tex:2488-2491`):
for `n > 0`, multiplying `q` by `(X - C r) ^ (2 * n)` changes the basic closed set if and only
if `q.eval r < 0`. -/
theorem uniBasicClosedSet_even_pow_mul_ne_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (q : K[X]) (r : K) {n : ℕ} (hn : 0 < n) :
    uniBasicClosedSet ({(X - C r) ^ (2 * n) * q} : Set K[X]) ≠
        uniBasicClosedSet ({q} : Set K[X]) ↔
      q.eval r < 0 := by
  have hsub : uniBasicClosedSet ({q} : Set K[X]) ⊆
      uniBasicClosedSet ({(X - C r) ^ (2 * n) * q} : Set K[X]) := by
    rintro x hx p (rfl : p = _)
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rw [mul_comm 2 n, pow_mul]
    exact mul_nonneg (sq_nonneg _) (hx q (Set.mem_singleton q))
  have hrmem : r ∈ uniBasicClosedSet ({(X - C r) ^ (2 * n) * q} : Set K[X]) := by
    rintro p (rfl : p = _)
    simp [zero_pow (by omega : 2 * n ≠ 0)]
  refine ⟨fun hne ↦ lt_of_not_ge fun hqr ↦ hne (Set.Subset.antisymm ?_ hsub),
    fun hqr heq ↦ hqr.not_ge ((heq ▸ hrmem) q (Set.mem_singleton q))⟩
  intro x hx p hp
  rw [Set.mem_singleton_iff.mp hp]
  rcases eq_or_ne x r with rfl | hxr
  · exact hqr
  · have hpow_pos : 0 < (x - r) ^ (2 * n) := by
      rw [mul_comm 2 n, pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero n (sub_ne_zero.mpr hxr))
    have hev : 0 ≤ (x - r) ^ (2 * n) * q.eval x := by
      simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using hx _ (Set.mem_singleton _)
    exact (mul_nonneg_iff_of_pos_left hpow_pos).mp hev

private lemma rootMultiplicity_prod_X_sub_C_pow {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K) (e : K → ℕ) (r : K) :
    (∏ a ∈ S, (X - C a) ^ e a).rootMultiplicity r = if r ∈ S then e r else 0 := by
  by_cases hr : r ∈ S
  · have her : (∏ a ∈ S.erase r, (X - C a) ^ e a).eval r ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro a ha; simp [pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase ha).symm)]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr)), ← Finset.mul_prod_erase S _ hr,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero r))
        (Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (X_sub_C_ne_zero a))),
      rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero her, add_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr h))]
    refine rootMultiplicity_eq_zero ?_
    change _ ≠ 0; rw [eval_prod, Finset.prod_ne_zero_iff]
    intro a ha
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hr (h ▸ ha))

private lemma naturalGenerators_mem_splits_and_ne {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b)
    {g : K[X]} (hg : g ∈ naturalGenerators (unionIcc a b)) :
    g ≠ 0 ∧ g.Splits ∧ ∀ r : K, g.rootMultiplicity r ≤ 1 := by
  rw [mem_naturalGenerators_unionIcc_iff ho] at hg
  rcases hg with rfl | rfl | ⟨i, hi, rfl⟩
  · exact ⟨X_sub_C_ne_zero _, Splits.X_sub_C _, fun r ↦ by
      rw [rootMultiplicity_X_sub_C]; split_ifs <;> omega⟩
  · exact ⟨neg_ne_zero.mpr (X_sub_C_ne_zero _), (Splits.X_sub_C _).neg, fun r ↦ by
      rw [rootMultiplicity_neg, rootMultiplicity_X_sub_C]; split_ifs <;> omega⟩
  · have hne : b ⟨i, by omega⟩ ≠ a ⟨i + 1, hi⟩ :=
      (ho.lt (show (⟨i, by omega⟩ : Fin (m + 1)) < ⟨i + 1, hi⟩ by simp [Fin.lt_def])).ne
    have hmul0 : (X - C (b ⟨i, by omega⟩)) * (X - C (a ⟨i + 1, hi⟩)) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    refine ⟨hmul0, (Splits.X_sub_C _).mul (Splits.X_sub_C _), fun r ↦ ?_⟩
    rw [rootMultiplicity_mul hmul0, rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
    split_ifs with h1 h2 <;> [exact False.elim (hne (h1.symm.trans h2)); omega; omega; omega]

private lemma naturalGenerators_root_mem_and_deriv {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b)
    {g : K[X]} (hg : g ∈ naturalGenerators (unionIcc a b)) {r : K} (hr : g.eval r = 0) :
    r ∈ unionIcc a b ∧
      ((0 < g.derivative.eval r ∧
          ((r = a 0 ∧ g = X - C (a 0)) ∨
           ∃ (i : ℕ) (hi : i + 1 < m + 1), r = a ⟨i + 1, hi⟩ ∧
             g = (X - C (b ⟨i, by omega⟩)) * (X - C (a ⟨i + 1, hi⟩)))) ∨
       (g.derivative.eval r < 0 ∧
          ((r = b (Fin.last m) ∧ g = -(X - C (b (Fin.last m)))) ∨
           ∃ (i : ℕ) (hi : i + 1 < m + 1), r = b ⟨i, by omega⟩ ∧
             g = (X - C (b ⟨i, by omega⟩)) * (X - C (a ⟨i + 1, hi⟩))))) := by
  rw [mem_naturalGenerators_unionIcc_iff ho] at hg
  rcases hg with rfl | rfl | ⟨i, hi, rfl⟩
  · obtain rfl : r = a 0 := sub_eq_zero.mp (by simpa using hr)
    exact ⟨mem_unionIcc_iff.mpr ⟨0, le_rfl, ho.le 0⟩, Or.inl ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩⟩
  · obtain rfl : r = b (Fin.last m) := sub_eq_zero.mp (neg_eq_zero.mp (by simpa using hr))
    exact ⟨mem_unionIcc_iff.mpr ⟨Fin.last m, ho.le _, le_rfl⟩,
      Or.inr ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩⟩
  · have hbi_ai1 := ho.lt (show (⟨i, by omega⟩ : Fin (m + 1)) < ⟨i + 1, hi⟩ by simp [Fin.lt_def])
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hr
    rcases hr with rfl | rfl
    · exact ⟨mem_unionIcc_iff.mpr ⟨⟨i, by omega⟩, ho.le _, le_rfl⟩,
        Or.inr ⟨by simp; linarith, Or.inr ⟨i, hi, rfl, rfl⟩⟩⟩
    · exact ⟨mem_unionIcc_iff.mpr ⟨⟨i + 1, hi⟩, le_rfl, ho.le _⟩,
        Or.inl ⟨by simp; linarith, Or.inr ⟨i, hi, rfl, rfl⟩⟩⟩

private lemma naturalGenerators_filter_root_card_le_two {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b)
    {G : Finset K[X]} (hG : (G : Set K[X]) = naturalGenerators (unionIcc a b)) (r : K) :
    let Gr := G.filter fun g ↦ g.eval r = 0
    Gr.card ≤ 2 ∧ (Gr.card = 2 → ∃ g₁ ∈ Gr, ∃ g₂ ∈ Gr, g₁ ≠ g₂ ∧
      0 < g₁.derivative.eval r ∧ g₂.derivative.eval r < 0) := by
  intro Gr
  let Gpos := Gr.filter fun g ↦ 0 < g.derivative.eval r
  let Gneg := Gr.filter fun g ↦ g.derivative.eval r < 0
  have hspec : ∀ {g : K[X]}, g ∈ Gr →
      (0 < g.derivative.eval r ∧ ((r = a 0 ∧ g = X - C (a 0)) ∨
        ∃ (i : ℕ) (hi : i + 1 < m + 1), r = a ⟨i + 1, hi⟩ ∧
          g = (X - C (b ⟨i, by omega⟩)) * (X - C (a ⟨i + 1, hi⟩)))) ∨
      (g.derivative.eval r < 0 ∧ ((r = b (Fin.last m) ∧ g = -(X - C (b (Fin.last m)))) ∨
        ∃ (i : ℕ) (hi : i + 1 < m + 1), r = b ⟨i, by omega⟩ ∧
          g = (X - C (b ⟨i, by omega⟩)) * (X - C (a ⟨i + 1, hi⟩)))) := fun hg ↦
    (naturalGenerators_root_mem_and_deriv ho (hG ▸ Finset.mem_coe.mpr
      (Finset.mem_filter.mp hg).1) (Finset.mem_filter.mp hg).2).2
  have hcover : Gr = Gpos ∪ Gneg := by
    ext g; simp only [Gr, Gpos, Gneg, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hg, hr⟩ ↦ (hspec (Finset.mem_filter.mpr ⟨hg, hr⟩)).elim
      (fun h ↦ Or.inl ⟨⟨hg, hr⟩, h.1⟩) (fun h ↦ Or.inr ⟨⟨hg, hr⟩, h.1⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint Gpos Gneg := Finset.disjoint_left.mpr fun g h1 h2 ↦
    by linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hpos_card : Gpos.card ≤ 1 := Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ ↦ by
    rcases (hspec (Finset.mem_filter.mp hg₁).1).resolve_right
        (fun h ↦ by linarith [(Finset.mem_filter.mp hg₁).2, h.1]) with
      ⟨_, ⟨h1, rfl⟩ | ⟨i, hi, h1, rfl⟩⟩ <;>
      rcases (hspec (Finset.mem_filter.mp hg₂).1).resolve_right
        (fun h ↦ by linarith [(Finset.mem_filter.mp hg₂).2, h.1]) with
        ⟨_, ⟨h2, rfl⟩ | ⟨j, hj, h2, rfl⟩⟩
    · rfl
    · exfalso; linarith [ho.a_lt_a (show (0 : Fin (m + 1)) < ⟨j + 1, hj⟩ by simp [Fin.lt_def])]
    · exfalso; linarith [ho.a_lt_a (show (0 : Fin (m + 1)) < ⟨i + 1, hi⟩ by simp [Fin.lt_def])]
    · obtain rfl : i = j := by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
        (fun h ↦ (ho.a_lt_a (Fin.lt_def.mpr (Nat.succ_lt_succ h))).ne (h1.symm.trans h2))
        (fun h ↦ (ho.a_lt_a (Fin.lt_def.mpr (Nat.succ_lt_succ h))).ne' (h1.symm.trans h2))
      rfl
  have hneg_card : Gneg.card ≤ 1 := Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ ↦ by
    rcases (hspec (Finset.mem_filter.mp hg₁).1).resolve_left
        (fun h ↦ by linarith [(Finset.mem_filter.mp hg₁).2, h.1]) with
      ⟨_, ⟨h1, rfl⟩ | ⟨i, hi, h1, rfl⟩⟩ <;>
      rcases (hspec (Finset.mem_filter.mp hg₂).1).resolve_left
        (fun h ↦ by linarith [(Finset.mem_filter.mp hg₂).2, h.1]) with
        ⟨_, ⟨h2, rfl⟩ | ⟨j, hj, h2, rfl⟩⟩
    · rfl
    · exfalso; linarith [ho.b_lt_b (show (⟨j, by omega⟩ : Fin (m + 1)) < Fin.last m by
        simp [Fin.lt_def]; omega)]
    · exfalso; linarith [ho.b_lt_b (show (⟨i, by omega⟩ : Fin (m + 1)) < Fin.last m by
        simp [Fin.lt_def]; omega)]
    · obtain rfl : i = j := by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
        (fun h ↦ (ho.b_lt_b (Fin.lt_def.mpr h)).ne (h1.symm.trans h2))
        (fun h ↦ (ho.b_lt_b (Fin.lt_def.mpr h)).ne' (h1.symm.trans h2))
      rfl
  have hcard : Gr.card = Gpos.card + Gneg.card := by
    rw [hcover, Finset.card_union_of_disjoint hdisj]
  refine ⟨by omega, fun _ ↦ ?_⟩
  obtain ⟨g₁, hg₁⟩ := Finset.card_eq_one.mp (show Gpos.card = 1 by omega)
  obtain ⟨g₂, hg₂⟩ := Finset.card_eq_one.mp (show Gneg.card = 1 by omega)
  have hg₁m : g₁ ∈ Gpos := hg₁ ▸ Finset.mem_singleton_self g₁
  have hg₂m : g₂ ∈ Gneg := hg₂ ▸ Finset.mem_singleton_self g₂
  exact ⟨g₁, (Finset.mem_filter.mp hg₁m).1, g₂, (Finset.mem_filter.mp hg₂m).1,
    fun heq ↦ Finset.disjoint_left.mp hdisj hg₁m (heq ▸ hg₂m),
    (Finset.mem_filter.mp hg₁m).2, (Finset.mem_filter.mp hg₂m).2⟩

private lemma rootMultiplicity_finset_prod_of_subset {K : Type*} [Field K] [DecidableEq K]
    {G S : Finset K[X]} (hS : S ⊆ G)
    (hsplit : ∀ g ∈ G, g ≠ 0 ∧ ∀ r : K, g.rootMultiplicity r ≤ 1) (r : K) :
    (∏ g ∈ S, g).rootMultiplicity r = (S.filter fun g ↦ g.eval r = 0).card := by
  induction S using Finset.induction with
  | empty => simp
  | insert g S hgS ih =>
    have hgG := hS (Finset.mem_insert_self _ _)
    have hSG := (Finset.subset_insert _ _).trans hS
    have hg0 := (hsplit g hgG).1
    have hS0 : ∏ x ∈ S, x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx ↦ (hsplit x (hSG hx)).1
    rw [Finset.prod_insert hgS, rootMultiplicity_mul (mul_ne_zero hg0 hS0), ih hSG]
    by_cases hgr : g.eval r = 0
    · have hgm := le_antisymm ((hsplit g hgG).2 r) ((rootMultiplicity_pos hg0).mpr hgr)
      rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgr)),
        Finset.card_insert_of_notMem (fun h ↦ hgS (Finset.mem_filter.mp h).1), hgm, add_comm]
    · rw [Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ False.elim (hgr h)),
        rootMultiplicity_eq_zero hgr, zero_add]

private lemma splits_eq_of_leadingCoeff_and_rootMultiplicity {K : Type*} [Field K]
    {p q : K[X]} (hp : p.Splits) (hq : q.Splits) (hlc : p.leadingCoeff = q.leadingCoeff)
    (hmult : ∀ r : K, p.rootMultiplicity r = q.rootMultiplicity r) : p = q := by
  classical
  have hroots : p.roots = q.roots := Multiset.ext.mpr fun r ↦ by simp only [count_roots, hmult]
  rw [hp.eq_prod_roots, hq.eq_prod_roots, hlc, hroots]

private lemma squarefree_of_splits_rootMultiplicity_le_one {K : Type*} [Field K] {t : K[X]}
    (ht0 : t ≠ 0) (ht : t.Splits) (hmult : ∀ r : K, t.rootMultiplicity r ≤ 1) : Squarefree t := by
  intro q hq; by_contra hnu
  have hq0 : q ≠ 0 := fun h ↦ by
    rw [h, zero_mul, zero_dvd_iff] at hq
    exact ht0 hq
  have hdeg : q.natDegree ≠ 0 := fun hd0 ↦ by
    have heq := eq_C_of_natDegree_eq_zero hd0
    exact hnu (heq ▸ isUnit_C.mpr ((show q.coeff 0 ≠ 0 from fun h ↦
      hq0 (by rw [heq, h, map_zero])).isUnit))
  rw [(ht.of_dvd ht0 (dvd_trans ⟨q, rfl⟩ hq)).natDegree_eq_card_roots] at hdeg
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hdeg)
  have h1 := hmult r
  have h2 := (le_rootMultiplicity_iff ht0).mpr (dvd_trans
    (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ((mem_roots hq0).mp hr)) 2) (by rwa [sq]))
  omega

private lemma naturalGenerators_filter_inter_symmDiff_bounds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b)
    {G I J : Finset K[X]} (hG : (G : Set K[X]) = naturalGenerators (unionIcc a b))
    (hI : I ⊆ G) (hJ : J ⊆ G) (r : K) :
    (I ∩ J ∩ G.filter (fun g ↦ g.eval r = 0)).card +
        (symmDiff I J ∩ G.filter (fun g ↦ g.eval r = 0)).card ≤
      (G.filter (fun g ↦ g.eval r = 0)).card ∧
      (G.filter (fun g ↦ g.eval r = 0)).card ≤ 2 ∧
      ((∏ g ∈ I, g) * (∏ g ∈ J, g)).rootMultiplicity r =
        2 * (I ∩ J ∩ G.filter (fun g ↦ g.eval r = 0)).card +
          (symmDiff I J ∩ G.filter (fun g ↦ g.eval r = 0)).card ∧
      ((∏ g ∈ I ∩ J, g) ^ 2).rootMultiplicity r =
        2 * (I ∩ J ∩ G.filter (fun g ↦ g.eval r = 0)).card := by
  have hG_prop : ∀ g ∈ G, g ≠ 0 ∧ ∀ r : K, g.rootMultiplicity r ≤ 1 := fun g hg ↦
    let h := naturalGenerators_mem_splits_and_ne ho (hG ▸ Finset.mem_coe.mpr hg); ⟨h.1, h.2.2⟩
  have hsymm_sub : symmDiff I J ⊆ G :=
    Finset.symmDiff_subset_union.trans (Finset.union_subset hI hJ)
  have hinter_sub : I ∩ J ⊆ G := Finset.inter_subset_left.trans hI
  have hsymm0 : ∏ g ∈ symmDiff I J, g ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun g hg ↦ (hG_prop g (hsymm_sub hg)).1
  have hinter0 : ∏ g ∈ I ∩ J, g ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun g hg ↦ (hG_prop g (hinter_sub hg)).1
  have hinter_Gr : (I ∩ J).filter (fun g ↦ g.eval r = 0) =
      I ∩ J ∩ G.filter (fun g ↦ g.eval r = 0) := by
    ext g; simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨⟨h1, h2⟩, hr⟩ ↦ ⟨⟨h1, h2⟩, hinter_sub (Finset.mem_inter.mpr ⟨h1, h2⟩), hr⟩,
      fun ⟨h, _, hr⟩ ↦ ⟨h, hr⟩⟩
  have hsymm_Gr : (symmDiff I J).filter (fun g ↦ g.eval r = 0) =
      symmDiff I J ∩ G.filter (fun g ↦ g.eval r = 0) := by
    ext g; simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨h, hr⟩ ↦ ⟨h, hsymm_sub h, hr⟩, fun ⟨h, _, hr⟩ ↦ ⟨h, hr⟩⟩
  have hdisj : Disjoint (I ∩ J ∩ G.filter (fun g ↦ g.eval r = 0))
      (symmDiff I J ∩ G.filter (fun g ↦ g.eval r = 0)) := Finset.disjoint_left.mpr fun g h1 h2 ↦
    by have := Finset.mem_inter.mp (Finset.mem_inter.mp h1).1
       have := Finset.mem_symmDiff.mp (Finset.mem_inter.mp h2).1; tauto
  have hsum_le : (I ∩ J ∩ G.filter (fun g ↦ g.eval r = 0)).card +
      (symmDiff I J ∩ G.filter (fun g ↦ g.eval r = 0)).card ≤
      (G.filter (fun g ↦ g.eval r = 0)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hm_sq : ((∏ g ∈ I ∩ J, g) ^ 2).rootMultiplicity r =
      2 * (I ∩ J ∩ G.filter (fun g ↦ g.eval r = 0)).card := by
    rw [sq, rootMultiplicity_mul (mul_ne_zero hinter0 hinter0),
      rootMultiplicity_finset_prod_of_subset hinter_sub hG_prop r, hinter_Gr, two_mul]
  refine ⟨hsum_le, (naturalGenerators_filter_root_card_le_two ho hG r).1, ?_, hm_sq⟩
  rw [prod_mul_prod_eq_sq_inter_mul_symmDiff,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hinter0) hsymm0), hm_sq,
    rootMultiplicity_finset_prod_of_subset hsymm_sub hG_prop r, hsymm_Gr]

/-- **Appendix B, Proposition B.1 (even-power extraction)**
(`sec:addit-constr-from`, `main.tex:2475-2498`):
for `G` equal to `naturalGenerators (unionIcc a b)` and `I, J ⊆ G`, decomposing
`(∏ g ∈ I, g) * (∏ g ∈ J, g) = s * t` with `s = ∏ r, (X - C r) ^ (2 * n r)` and `t` squarefree,
retaining the even-power factors `(X - C r) ^ (2 * n r)` that change `uniBasicClosedSet {t}`
yields `s = s₁ * s_tilde`, `s₁ = (∏ g ∈ I ∩ J, g) ^ 2`, and `s_tilde * t = ∏ g ∈ symmDiff I J, g`.
-/
theorem preordering_even_pow_extraction_cert {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} {a b : Fin (m + 1) → K}
    (ho : IsOrderedIntervalFamily a b) {G : Finset K[X]}
    (hG : (G : Set K[X]) = naturalGenerators (unionIcc a b)) {I J : Finset K[X]}
    (hI : I ⊆ G) (hJ : J ⊆ G) {σ_i σ_j : K[X]} (hσ_i : IsSumSq σ_i) (hσ_j : IsSumSq σ_j) :
    let gProd : K[X] := (∏ g ∈ I, g) * (∏ g ∈ J, g)
    let R : Finset K := gProd.roots.toFinset
    let n : K → ℕ := fun r ↦ gProd.rootMultiplicity r / 2
    let s : K[X] := ∏ r ∈ R, (X - C r) ^ (2 * n r)
    let t : K[X] := gProd /ₘ s
    let R_keep : Finset K := R.filter fun r ↦
      uniBasicClosedSet ({(X - C r) ^ (2 * n r) * t} : Set K[X]) ≠
        uniBasicClosedSet ({t} : Set K[X])
    let s_tilde : K[X] := ∏ r ∈ R_keep, (X - C r) ^ (2 * n r)
    let s₁ : K[X] := ∏ r ∈ R \ R_keep, (X - C r) ^ (2 * n r)
    let t₁ : K[X] := s_tilde * t
    gProd = s * t ∧ s = s₁ * s_tilde ∧ Squarefree t ∧ IsSumSq s₁ ∧
      s₁ = (∏ g ∈ I ∩ J, g) ^ 2 ∧ t₁ = ∏ g ∈ symmDiff I J, g ∧ symmDiff I J ⊆ G ∧
      (σ_i * ∏ g ∈ I, g) * (σ_j * ∏ g ∈ J, g) = (σ_i * σ_j * s₁) * t₁ ∧
      IsSumSq (σ_i * σ_j * s₁) := by
  intro gProd R n s t R_keep s_tilde s₁ t₁
  have hG_prop : ∀ g ∈ G, g ≠ 0 ∧ g.Splits ∧ ∀ r : K, g.rootMultiplicity r ≤ 1 := fun g hg ↦
    naturalGenerators_mem_splits_and_ne ho (hG ▸ Finset.mem_coe.mpr hg)
  have hgProd0 : gProd ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun g hg ↦ (hG_prop g (hI hg)).1)
    (Finset.prod_ne_zero_iff.mpr fun g hg ↦ (hG_prop g (hJ hg)).1)
  have hsymm_sub : symmDiff I J ⊆ G :=
    Finset.symmDiff_subset_union.trans (Finset.union_subset hI hJ)
  have hinter_sub : I ∩ J ⊆ G := Finset.inter_subset_left.trans hI
  have hinter0 : ∏ g ∈ I ∩ J, g ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun g hg ↦ (hG_prop g (hinter_sub hg)).1
  have hgProd_splits : gProd.Splits :=
    (Splits.prod fun g hg ↦ (hG_prop g (hI hg)).2.1).mul
      (Splits.prod fun g hg ↦ (hG_prop g (hJ hg)).2.1)
  let t₀ : K[X] := C gProd.leadingCoeff * ∏ r ∈ R, (X - C r) ^ (gProd.rootMultiplicity r % 2)
  have hgProd_eq_st₀ : gProd = s * t₀ := by
    have hp := hgProd_splits.eq_prod_roots; rw [prod_multiset_root_eq_finset_root] at hp
    change gProd = C gProd.leadingCoeff * ∏ r ∈ R, (X - C r) ^ gProd.rootMultiplicity r at hp
    conv_lhs => rw [hp]
    dsimp only [s, t₀, n]; rw [mul_left_comm, ← Finset.prod_mul_distrib]
    exact congrArg (C gProd.leadingCoeff * ·)
      (Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add, Nat.div_add_mod])
  have ht_eq : t = t₀ := by
    dsimp only [t]
    rw [hgProd_eq_st₀, mul_divByMonic_cancel_left _
      (monic_prod_of_monic R _ fun r _ ↦ (monic_X_sub_C r).pow _)]
  have hgProd_st : gProd = s * t := ht_eq ▸ hgProd_eq_st₀
  have ht0 : t ≠ 0 := fun h0 ↦ hgProd0 (by rw [hgProd_st, h0, mul_zero])
  have ht_mult : ∀ r : K, t.rootMultiplicity r ≤ 1 := fun r ↦ by
    rw [ht_eq]; dsimp only [t₀]
    rw [rootMultiplicity_C_mul (leadingCoeff_ne_zero.mpr hgProd0),
      rootMultiplicity_prod_X_sub_C_pow]
    split_ifs <;> [exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos); exact zero_le_one]
  have hs_split : s = s₁ * s_tilde := by
    dsimp only [s, s₁, s_tilde]
    rw [← Finset.prod_union disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
  have hs₁_ss : IsSumSq s₁ := IsSquare.isSumSq ⟨∏ r ∈ R \ R_keep, (X - C r) ^ n r, by
    dsimp only [s₁]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ by rw [two_mul, pow_add]⟩
  have hgProd_symm : gProd = (∏ g ∈ I ∩ J, g) ^ 2 * ∏ g ∈ symmDiff I J, g :=
    prod_mul_prod_eq_sq_inter_mul_symmDiff I J
  have hkeep_iff : ∀ r : K, r ∈ R_keep ↔
      (symmDiff I J ∩ G.filter (fun g ↦ g.eval r = 0)).card = 2 := by
    intro r
    have ⟨hsum_le, hGr_card, hm_formula, hm_sq⟩ :=
      naturalGenerators_filter_inter_symmDiff_bounds ho hG hI hJ r
    change gProd.rootMultiplicity r = _ at hm_formula
    have hn_def : n r = gProd.rootMultiplicity r / 2 := rfl
    have hs_er_pos : 0 < (∏ r' ∈ R.erase r, (X - C r') ^ (2 * n r')).eval r := by
      rw [eval_prod]; refine Finset.prod_pos fun r' hr' ↦ ?_
      rw [eval_pow, mul_comm 2 (n r'), pow_mul, eval_sub, eval_X, eval_C]
      exact sq_pos_of_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hr').symm))
    constructor
    · intro hr_keep
      obtain ⟨hrR, hne⟩ := Finset.mem_filter.mp hr_keep
      have hn_pos : 0 < n r := by_contra fun hn0 ↦ by
        rw [show n r = 0 by omega, mul_zero, pow_zero, one_mul] at hne; exact hne rfl
      have htr : t.eval r < 0 := (uniBasicClosedSet_even_pow_mul_ne_iff t r hn_pos).mp hne
      by_contra hnot
      rcases (show (symmDiff I J ∩ G.filter (fun g ↦ g.eval r = 0)).card = 0 ∨
          (symmDiff I J ∩ G.filter (fun g ↦ g.eval r = 0)).card = 1 by omega) with hm1_0 | hm1_1
      · have hsymm_pos : 0 < (∏ g ∈ symmDiff I J, g).eval r := by
          have hr0 : gProd.eval r = 0 := (mem_roots hgProd0).mp (Multiset.mem_toFinset.mp hrR)
          rw [eval_mul, mul_eq_zero, eval_prod, eval_prod, Finset.prod_eq_zero_iff,
            Finset.prod_eq_zero_iff] at hr0
          have hrS : r ∈ unionIcc a b := hr0.elim
            (fun ⟨g, hg, hgr⟩ ↦ (naturalGenerators_root_mem_and_deriv ho
              (hG ▸ Finset.mem_coe.mpr (hI hg)) hgr).1)
            (fun ⟨g, hg, hgr⟩ ↦ (naturalGenerators_root_mem_and_deriv ho
              (hG ▸ Finset.mem_coe.mpr (hJ hg)) hgr).1)
          rw [eval_prod]; refine Finset.prod_pos fun g hg ↦ lt_of_le_of_ne
            (eval_nonneg_of_mem_naturalGenerators (hG ▸ Finset.mem_coe.mpr (hsymm_sub hg)) hrS)
            fun h0 ↦ by
              have : 0 < (symmDiff I J ∩ G.filter (fun g ↦ g.eval r = 0)).card :=
                Finset.card_pos.mpr ⟨g, Finset.mem_inter.mpr
                  ⟨hg, Finset.mem_filter.mpr ⟨hsymm_sub hg, h0.symm⟩⟩⟩
              omega
        obtain ⟨Q, hPQ, hQdvd⟩ :=
          (∏ g ∈ I ∩ J, g).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hinter0 r
        have hmult_inter : (∏ g ∈ I ∩ J, g).rootMultiplicity r = n r := by
          rw [sq, rootMultiplicity_mul (mul_ne_zero hinter0 hinter0), two_mul] at hm_sq; omega
        have hcancel : (∏ r' ∈ R.erase r, (X - C r') ^ (2 * n r')) * t =
            Q ^ 2 * ∏ g ∈ symmDiff I J, g := by
          refine mul_left_cancel₀ (pow_ne_zero (2 * n r) (X_sub_C_ne_zero r)) ?_
          have hs_fac : s = (X - C r) ^ (2 * n r) *
              ∏ r' ∈ R.erase r, (X - C r') ^ (2 * n r') := by
            dsimp only [s]; rw [← Finset.mul_prod_erase R _ hrR]
          rw [← mul_assoc, ← hs_fac, ← hgProd_st, hgProd_symm, hPQ, hmult_inter]; ring
        have hev := congrArg (Polynomial.eval r) hcancel; rw [eval_mul, eval_mul, eval_pow] at hev
        linarith [mul_neg_of_pos_of_neg hs_er_pos htr,
          mul_pos (sq_pos_of_ne_zero fun h0 ↦ hQdvd (dvd_iff_isRoot.mpr h0)) hsymm_pos]
      · have hgProd_odd : gProd.rootMultiplicity r % 2 = 1 := by omega
        have ht_r : t.rootMultiplicity r = 1 := by
          rw [ht_eq]; dsimp only [t₀]
          rw [rootMultiplicity_C_mul (leadingCoeff_ne_zero.mpr hgProd0),
            rootMultiplicity_prod_X_sub_C_pow,
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hrR)), hgProd_odd]
        have : t.eval r = 0 := dvd_iff_isRoot.mp
          (pow_one (X - C r) ▸ (le_rootMultiplicity_iff ht0).mp ht_r.ge)
        linarith
    · intro hm1_2
      obtain ⟨g₁, hg₁, g₂, hg₂, hne12, hd₁, hd₂⟩ :=
        (naturalGenerators_filter_root_card_le_two ho hG r).2 (by omega)
      have hsub : symmDiff I J ∩ G.filter (fun g ↦ g.eval r = 0) =
          G.filter (fun g ↦ g.eval r = 0) :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hg₁_symm : g₁ ∈ symmDiff I J := (Finset.mem_inter.mp (hsub ▸ hg₁)).1
      have hg₂_symm : g₂ ∈ symmDiff I J := (Finset.mem_inter.mp (hsub ▸ hg₂)).1
      have hg₁_r : g₁.eval r = 0 := (Finset.mem_filter.mp hg₁).2
      have hg₂_r : g₂.eval r = 0 := (Finset.mem_filter.mp hg₂).2
      have hrR : r ∈ R := Multiset.mem_toFinset.mpr ((mem_roots hgProd0).mpr (by
        rw [IsRoot, hgProd_symm, eval_mul, eval_prod,
          Finset.prod_eq_zero hg₁_symm hg₁_r, mul_zero]))
      have hn1 : n r = 1 := by omega
      obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr hg₁_r
      obtain ⟨q₂, hq₂⟩ := dvd_iff_isRoot.mpr hg₂_r
      have hq_r : ∀ {g q : K[X]}, g = (X - C r) * q → q.eval r = g.derivative.eval r :=
        fun hq ↦ by rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
          one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
      have hrS := (naturalGenerators_root_mem_and_deriv ho
        (hG ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hg₁).1) hg₁_r).1
      have hGr_eq : G.filter (fun g ↦ g.eval r = 0) = {g₁, g₂} := (Finset.eq_of_subset_of_card_le
        (fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ hg₁) fun h ↦
          (Finset.mem_singleton.mp h) ▸ hg₂) (by rw [Finset.card_pair hne12]; omega)).symm
      have hrest_pos : 0 < (∏ g ∈ ((symmDiff I J).erase g₁).erase g₂, g).eval r := by
        rw [eval_prod]; refine Finset.prod_pos fun g hg ↦ lt_of_le_of_ne
          (eval_nonneg_of_mem_naturalGenerators (hG ▸ Finset.mem_coe.mpr
            (hsymm_sub (Finset.erase_subset _ _ (Finset.erase_subset _ _ hg)))) hrS) fun h0 ↦ by
          have hgGr : g ∈ ({g₁, g₂} : Finset K[X]) := hGr_eq ▸ Finset.mem_filter.mpr
            ⟨hsymm_sub (Finset.erase_subset _ _ (Finset.erase_subset _ _ hg)), h0.symm⟩
          rcases Finset.mem_insert.mp hgGr with rfl | h2
          · exact Finset.ne_of_mem_erase (Finset.erase_subset _ _ hg) rfl
          · exact Finset.ne_of_mem_erase hg (Finset.mem_singleton.mp h2)
      have hinter_r_pos : 0 < (∏ g ∈ I ∩ J, g).eval r ^ 2 := sq_pos_of_ne_zero (by
        rw [eval_prod, Finset.prod_ne_zero_iff]; intro g hg h0
        have : 0 < (I ∩ J ∩ G.filter (fun g ↦ g.eval r = 0)).card := Finset.card_pos.mpr
          ⟨g, Finset.mem_inter.mpr ⟨hg, Finset.mem_filter.mpr ⟨hinter_sub hg, h0⟩⟩⟩
        omega)
      have hcancel : (∏ r' ∈ R.erase r, (X - C r') ^ (2 * n r')) * t =
          (∏ g ∈ I ∩ J, g) ^ 2 * (q₁ * q₂ * ∏ g ∈ ((symmDiff I J).erase g₁).erase g₂, g) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero r))
        have hs_fac : s = (X - C r) ^ 2 * ∏ r' ∈ R.erase r, (X - C r') ^ (2 * n r') := by
          dsimp only [s]; rw [← Finset.mul_prod_erase R _ hrR, hn1, mul_one]
        have hsymm_fac : ∏ g ∈ symmDiff I J, g =
            (X - C r) ^ 2 * (q₁ * q₂ * ∏ g ∈ ((symmDiff I J).erase g₁).erase g₂, g) := by
          rw [← Finset.mul_prod_erase (symmDiff I J) _ hg₁_symm,
            ← Finset.mul_prod_erase ((symmDiff I J).erase g₁) _
              (Finset.mem_erase.mpr ⟨hne12.symm, hg₂_symm⟩), hq₁, hq₂]; ring
        rw [← mul_assoc, ← hs_fac, ← hgProd_st, hgProd_symm, hsymm_fac]; ring
      have htr : t.eval r < 0 := by
        have hev := congrArg (Polynomial.eval r) hcancel
        rw [eval_mul, eval_mul, eval_pow, eval_mul, eval_mul, hq_r hq₁, hq_r hq₂] at hev
        have hneg := mul_neg_of_pos_of_neg hinter_r_pos
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd₁ hd₂) hrest_pos)
        by_contra! htnn; linarith [mul_nonneg hs_er_pos.le htnn]
      exact Finset.mem_filter.mpr ⟨hrR, (uniBasicClosedSet_even_pow_mul_ne_iff t r
        (by omega : 0 < n r)).mpr htr⟩
  have hs₁_0 : s₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (X_sub_C_ne_zero r)
  have hs₁_eq : s₁ = (∏ g ∈ I ∩ J, g) ^ 2 := by
    have hlc : s₁.leadingCoeff = ((∏ g ∈ I ∩ J, g) ^ 2).leadingCoeff := by
      rw [(monic_prod_of_monic _ _ fun r _ ↦ (monic_X_sub_C r).pow _ : s₁.Monic).leadingCoeff,
        leadingCoeff_pow, leadingCoeff_prod, eq_comm, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun g hg ↦ ?_
      rcases (mem_naturalGenerators_unionIcc_iff ho).mp
          (hG ▸ Finset.mem_coe.mpr (hinter_sub hg)) with rfl | rfl | ⟨_, _, rfl⟩
      · rw [(monic_X_sub_C _).leadingCoeff, one_pow]
      · rw [leadingCoeff_neg, (monic_X_sub_C _).leadingCoeff]; norm_num
      · rw [((monic_X_sub_C _).mul (monic_X_sub_C _)).leadingCoeff, one_pow]
    refine splits_eq_of_leadingCoeff_and_rootMultiplicity
        (Splits.prod fun r _ ↦ (Splits.X_sub_C r).pow _)
        ((Splits.prod fun g hg ↦ (hG_prop g (hinter_sub hg)).2.1).pow 2) hlc fun r ↦ ?_
    have ⟨hsum_le, hGr_card, hm_formula, hrhs_mult⟩ :=
      naturalGenerators_filter_inter_symmDiff_bounds ho hG hI hJ r
    change gProd.rootMultiplicity r = _ at hm_formula
    rw [hrhs_mult]; dsimp only [s₁]; rw [rootMultiplicity_prod_X_sub_C_pow]
    have hn_def : n r = gProd.rootMultiplicity r / 2 := rfl
    by_cases hmem : r ∈ R \ R_keep
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem))]
      have : (symmDiff I J ∩ G.filter (fun g ↦ g.eval r = 0)).card ≠ 2 :=
        fun h ↦ (Finset.mem_sdiff.mp hmem).2 ((hkeep_iff r).mpr h)
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem h))]
      by_cases hrR : r ∈ R
      · have := (hkeep_iff r).mp (by_contra fun hn ↦ hmem (Finset.mem_sdiff.mpr ⟨hrR, hn⟩)); omega
      · have : gProd.rootMultiplicity r = 0 :=
          rootMultiplicity_eq_zero fun h ↦ hrR
            (Multiset.mem_toFinset.mpr ((mem_roots hgProd0).mpr h))
        omega
  have ht₁_eq : t₁ = ∏ g ∈ symmDiff I J, g := by
    apply mul_left_cancel₀ hs₁_0
    calc s₁ * t₁ = (s₁ * s_tilde) * t := by dsimp only [t₁]; ring
      _ = s * t := by rw [← hs_split]
      _ = gProd := hgProd_st.symm
      _ = s₁ * ∏ g ∈ symmDiff I J, g := by rw [hgProd_symm, hs₁_eq]
  refine ⟨hgProd_st, hs_split, squarefree_of_splits_rootMultiplicity_le_one ht0
      (ht_eq ▸ (Splits.C _).mul (Splits.prod fun r _ ↦ (Splits.X_sub_C r).pow _)) ht_mult,
    hs₁_ss, hs₁_eq, ht₁_eq, hsymm_sub, ?_, (hσ_i.mul hσ_j).mul hs₁_ss⟩
  calc (σ_i * ∏ g ∈ I, g) * (σ_j * ∏ g ∈ J, g)
      = (σ_i * σ_j) * gProd := by dsimp only [gProd]; ring
    _ = (σ_i * σ_j) * ((∏ g ∈ I ∩ J, g) ^ 2 * ∏ g ∈ symmDiff I J, g) := by rw [hgProd_symm]
    _ = (σ_i * σ_j * s₁) * t₁ := by rw [← hs₁_eq, ← ht₁_eq]; ring

/-- Explicit sum-of-squares coefficients for multiplying two preordering representations over a
finite generator set `G` (`sec:addit-constr-from-corr`, `main.tex:2500-2512`). -/
def preorderingMulCoeffs {R : Type*} [CommRing R] [DecidableEq R] (G : Finset R)
    (σ τ : Finset R → R) (K : Finset R) : R :=
  ∑ I ∈ G.powerset, ∑ J ∈ G.powerset,
    if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0

/-- Definitional formula for `preorderingMulCoeffs`. -/
theorem preorderingMulCoeffs_def {R : Type*} [CommRing R] [DecidableEq R] (G : Finset R)
    (σ τ : Finset R → R) :
    preorderingMulCoeffs G σ τ = fun K ↦
      ∑ I ∈ G.powerset, ∑ J ∈ G.powerset,
        if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0 := by rfl

/-- Evaluation formula for `preorderingMulCoeffs`. -/
@[simp]
theorem preorderingMulCoeffs_apply {R : Type*} [CommRing R] [DecidableEq R] (G : Finset R)
    (σ τ : Finset R → R) (K : Finset R) :
    preorderingMulCoeffs G σ τ K =
      ∑ I ∈ G.powerset, ∑ J ∈ G.powerset,
        if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0 := by rfl

/-- **Appendix B, Corollary B.2** (`sec:addit-constr-from-corr`, `main.tex:2500-2512`):
given explicit preordering representations `p = ∑ I ∈ G.powerset, σ I * ∏ g ∈ I, g` and
`q = ∑ J ∈ G.powerset, τ J * ∏ g ∈ J, g` with `IsSumSq` multipliers, `preorderingMulCoeffs G σ τ`
provides `IsSumSq` multipliers witnessing `p * q = ∑ K ∈ G.powerset, ρ K * ∏ g ∈ K, g`. -/
theorem preordering_mul_explicit_cert {R : Type*} [CommRing R] [DecidableEq R] (G : Finset R)
    {σ τ : Finset R → R} (hσ : ∀ I ∈ G.powerset, IsSumSq (σ I))
    (hτ : ∀ J ∈ G.powerset, IsSumSq (τ J)) {p q : R}
    (hp : p = ∑ I ∈ G.powerset, σ I * ∏ g ∈ I, g)
    (hq : q = ∑ J ∈ G.powerset, τ J * ∏ g ∈ J, g) :
    (∀ K ∈ G.powerset, IsSumSq (preorderingMulCoeffs G σ τ K)) ∧
      p * q = ∑ K ∈ G.powerset, preorderingMulCoeffs G σ τ K * ∏ g ∈ K, g := by
  refine ⟨fun K _ ↦ preorderingMulCoeffs_apply G σ τ K ▸ IsSumSq.sum fun I hI ↦
    IsSumSq.sum fun J hJ ↦ by
      split_ifs <;> [exact ((hσ I hI).mul (hτ J hJ)).mul (IsSquare.sq _).isSumSq; exact .zero], ?_⟩
  rw [hp, hq, Finset.sum_mul_sum]
  calc ∑ I ∈ G.powerset, ∑ J ∈ G.powerset, (σ I * ∏ g ∈ I, g) * (τ J * ∏ g ∈ J, g)
      = ∑ I ∈ G.powerset, ∑ J ∈ G.powerset, ∑ K ∈ G.powerset,
          (if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0) * ∏ g ∈ K, g := by
        refine Finset.sum_congr rfl fun I hI ↦ Finset.sum_congr rfl fun J hJ ↦ ?_
        rw [mul_mul_mul_comm, prod_mul_prod_eq_sq_inter_mul_symmDiff,
          Finset.sum_eq_single (symmDiff I J)]
        · simp [mul_assoc]
        · intro K _ hK; simp [hK.symm]
        · intro hbad; exact False.elim (hbad (Finset.mem_powerset.mpr
            (Finset.symmDiff_subset_union.trans (Finset.union_subset
              (Finset.mem_powerset.mp hI) (Finset.mem_powerset.mp hJ)))))
    _ = ∑ I ∈ G.powerset, ∑ K ∈ G.powerset, ∑ J ∈ G.powerset,
          (if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0) * ∏ g ∈ K, g :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ K ∈ G.powerset, ∑ I ∈ G.powerset, ∑ J ∈ G.powerset,
          (if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0) * ∏ g ∈ K, g :=
        Finset.sum_comm
    _ = ∑ K ∈ G.powerset, preorderingMulCoeffs G σ τ K * ∏ g ∈ K, g :=
        Finset.sum_congr rfl fun K _ ↦ by simp only [preorderingMulCoeffs_apply, Finset.sum_mul]

end AppendixBPreorderingProducts

end Papers.arxiv_2605_18980
