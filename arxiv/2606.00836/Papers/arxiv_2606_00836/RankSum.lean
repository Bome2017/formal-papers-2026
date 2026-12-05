module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung Nguyen, Tung T. Nguyen, "On gcd-graphs
   over matrix rings", arXiv:2606.00836, https://arxiv.org/abs/2606.00836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2606_00836.Basic

import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sums of Matrix Rank Subsets

Formalization of Section 3.3 of Dung Nguyen and Tung T. Nguyen,
*On gcd-graphs over matrix rings* (`involve-final.tex`), characterizing sums of two fixed-rank
matrix subsets $V_k + V_m$ and iterated sums $V_k + \cdots + V_k$ over any field $F$:

* Pointwise set addition (`Set.add` via `Pointwise`), iterated set addition
  `Matrix.iteratedSetAdd`, and the $\mathrm{GL}_n(F)$-reduction lemma for two-sided
  unit-stable subsets.
* Rank-sum representation below and at $m$ ($m - k \le r \le m$) and above $m$
  ($m < r \le \min(m + k, n)$) under the standing assumptions $2 \le n$ and $k \le m \le n$.
* Full characterization of $V_k + V_m$ as $\bigcup_{i = m - k}^{\min(m + k, n)} V_i$ (and its
  order-symmetric generalization) and of $m$-fold iterated sums of $V_k$ ($m \ge 2$) as
  $\bigcup_{i = 0}^{\min(mk, n)} V_i$.
* Concrete witnesses for the three numerical examples over $\mathbb{Z}/2\mathbb{Z}$ in the paper,
  together with a non-example verifying how altering the $(3,2)$-entry in the $M_3(\mathbb{F}_2)$
  witness drops the second summand's rank to $2$.

## Main declarations

* **Iterated set addition and $\mathrm{GL}_n(F)$-reduction**: `Matrix.iteratedSetAdd`,
  `Matrix.iteratedSetAdd_zero`, `Matrix.iteratedSetAdd_succ`, `Matrix.iteratedSetAdd_one`,
  `Matrix.iteratedSetAdd_two`, `Matrix.mem_iteratedSetAdd_iff_exists_fin`,
  `Matrix.mem_add_of_rankNormalForm_mem_add`.
* **Rank-sum lemmas**: `Matrix.rankNormalForm_mem_rankSet_add_of_le`,
  `Matrix.exists_rank_eq_add_rank_eq_of_le`, `Matrix.rankNormalForm_mem_rankSet_add_of_gt`,
  `Matrix.exists_rank_eq_add_rank_eq_of_gt`.
* **Sum-set theorems**: `Matrix.exists_rank_eq_add_rank_eq_iff`, `Matrix.rankSet_add_rankSet`,
  `Matrix.rankSet_add_rankSet_comm`, `Matrix.exists_sum_rank_eq_of_le`,
  `Matrix.iteratedSetAdd_rankSet`.
* **Concrete examples over `ZMod 2`**: `Matrix.rankNormalForm_five_three_mem_rankSet_four_add_two`,
  `Matrix.rankNormalForm_three_two_mem_rankSet_three_add_three`,
  `Matrix.example_two_printed_xk_rank_ne_three`,
  `Matrix.rankNormalForm_four_four_mem_rankSet_three_add_two`.

## Source correspondence

* `involve-final.tex`:
  - Definition 3.5: `Set.add` (`Pointwise`),
    `Matrix.iteratedSetAdd`, `Matrix.mem_iteratedSetAdd_iff_exists_fin`.
  - $\mathrm{GL}_n(F)$-reduction: `Matrix.mem_add_of_rankNormalForm_mem_add`.
  - Lemma 3.6:
    `Matrix.rankNormalForm_mem_rankSet_add_of_le`, `Matrix.exists_rank_eq_add_rank_eq_of_le`.
  - Examples 3.7 and 3.8: `Matrix.rankNormalForm_five_three_mem_rankSet_four_add_two`,
    `Matrix.rankNormalForm_three_two_mem_rankSet_three_add_three`,
    `Matrix.example_two_printed_xk_rank_ne_three`.
  - Lemma 3.9:
    `Matrix.rankNormalForm_mem_rankSet_add_of_gt`, `Matrix.exists_rank_eq_add_rank_eq_of_gt`.
  - Example 3.10: `Matrix.rankNormalForm_four_four_mem_rankSet_three_add_two`.
  - Theorem 3.11:
    `Matrix.exists_rank_eq_add_rank_eq_iff`, `Matrix.rankSet_add_rankSet`,
    `Matrix.rankSet_add_rankSet_comm`.
  - Corollary 3.12:
    `Matrix.exists_sum_rank_eq_of_le`, `Matrix.iteratedSetAdd_rankSet`.
-/

@[expose] public section

namespace Papers.arxiv_2606_00836

namespace Matrix

open _root_.Matrix

/-! ### Section 1: Set Addition, Iterated Set Addition, and GL_n(F)-Reduction -/

section SetAddition

open scoped Pointwise

/-- Iterated pointwise set addition of `m` copies of `S`, sending `0 ↦ {0}` and
`m + 1 ↦ iteratedSetAdd m S + S`. -/
def iteratedSetAdd {α : Type*} [AddZeroClass α] : ℕ → Set α → Set α
  | 0, _ => {0}
  | m + 1, S => iteratedSetAdd m S + S

@[simp]
theorem iteratedSetAdd_zero {α : Type*} [AddZeroClass α] (S : Set α) :
    iteratedSetAdd 0 S = {0} :=
  rfl

theorem iteratedSetAdd_succ {α : Type*} [AddZeroClass α] (m : ℕ) (S : Set α) :
    iteratedSetAdd (m + 1) S = iteratedSetAdd m S + S :=
  rfl

@[simp]
theorem iteratedSetAdd_one {α : Type*} [AddZeroClass α] (S : Set α) :
    iteratedSetAdd 1 S = S := by
  rw [iteratedSetAdd_succ, iteratedSetAdd_zero, Set.singleton_zero, zero_add]

theorem iteratedSetAdd_two {α : Type*} [AddZeroClass α] (S : Set α) :
    iteratedSetAdd 2 S = S + S := by
  rw [iteratedSetAdd_succ, iteratedSetAdd_one]

/-- Membership in the `m`-fold iterated set sum `Matrix.iteratedSetAdd m S` holds if and only if
the element is a sum of `m` elements of `S`. -/
theorem mem_iteratedSetAdd_iff_exists_fin {α : Type*} [AddCommMonoid α] (m : ℕ) (S : Set α)
    (A : α) :
    A ∈ iteratedSetAdd m S ↔ ∃ f : Fin m → α, (∀ i, f i ∈ S) ∧ ∑ i, f i = A := by
  induction m generalizing A with
  | zero =>
    rw [iteratedSetAdd_zero, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, Fin.sum_univ_zero _⟩
    · rintro ⟨f, -, rfl⟩
      exact (Fin.sum_univ_zero f).symm
  | succ m ih =>
    rw [iteratedSetAdd_succ, Set.mem_add]
    constructor
    · rintro ⟨X, hX, Y, hY, rfl⟩
      obtain ⟨f, hf, rfl⟩ := (ih X).mp hX
      refine ⟨Fin.snoc f Y, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using hY
        · simpa using hf j
      · rw [Fin.sum_univ_castSucc]
        simp
    · rintro ⟨g, hg, rfl⟩
      refine ⟨∑ i : Fin m, g i.castSucc, (ih _).mpr ⟨fun i ↦ g i.castSucc,
        fun i ↦ hg i.castSucc, rfl⟩, g (Fin.last m), hg (Fin.last m), ?_⟩
      rw [Fin.sum_univ_castSucc]

/-- Reduction to rank normal form: if `X` and `Y` are two-sided `GL_n(F)`-stable subsets of
`Matrix (Fin n) (Fin n) F` and `rankNormalForm F n n A.rank ∈ X + Y`, then `A ∈ X + Y`. -/
theorem mem_add_of_rankNormalForm_mem_add {n : ℕ} {F : Type*} [Field F]
    {X Y : Set (Matrix (Fin n) (Fin n) F)}
    (hX : Ring.IsTwoSidedUnitStable X) (hY : Ring.IsTwoSidedUnitStable Y)
    {A : Matrix (Fin n) (Fin n) F} (hNF : rankNormalForm F n n A.rank ∈ X + Y) :
    A ∈ X + Y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp hNF
  obtain ⟨P, Q, ⟨uP, rfl⟩, ⟨uQ, rfl⟩, hPQ⟩ := exists_isUnit_mul_mul_eq_rankNormalForm A
  have hA : A = ((uP⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F) *
      rankNormalForm F n n A.rank *
      ((uQ⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F) := by
    rw [← hPQ]
    simp [← Matrix.mul_assoc]
  rw [hA, ← hxy, Matrix.mul_add, Matrix.add_mul]
  exact Set.add_mem_add (hX uP⁻¹ uQ⁻¹ x hx) (hY uP⁻¹ uQ⁻¹ y hy)

end SetAddition

/-! ### Section 2: Matrix Rank Helpers -/

section Helpers

private lemma rankNormalForm_eq_diagonal (F : Type*) [Zero F] [One F] (n r : ℕ) :
    rankNormalForm F n n r = Matrix.diagonal fun i : Fin n ↦ if i.1 < r then 1 else 0 := by
  ext i j
  rw [rankNormalForm_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Fin.val_ne_of_ne hij]

private lemma card_subtype_Ico (a b n : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    Fintype.card {i : Fin n // a ≤ i.1 ∧ i.1 < b} = b - a := by
  let e : Fin (b - a) ≃ {i : Fin n // a ≤ i.1 ∧ i.1 < b} :=
    { toFun := fun t ↦ ⟨⟨a + t.1, by have := t.2; omega⟩, by dsimp; have := t.2; omega⟩
      invFun := fun x ↦ ⟨x.1.1 - a, by have := x.2; omega⟩
      left_inv := fun t ↦ Fin.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (Fin.ext (by have := x.2; simp; omega)) }
  simpa using (Fintype.card_congr e).symm

private lemma rank_diagonal_Ico {n : ℕ} {F : Type*} [Field F] (a b : ℕ) (hab : a ≤ b)
    (hbn : b ≤ n) (w : Fin n → F) (hw : ∀ i : Fin n, w i ≠ 0 ↔ a ≤ i.1 ∧ i.1 < b) :
    (Matrix.diagonal w).rank = b - a := by
  classical
  rw [Matrix.rank_diagonal]
  have hcongr : {i : Fin n // w i ≠ 0} ≃ {i : Fin n // a ≤ i.1 ∧ i.1 < b} :=
    Equiv.subtypeEquivRight hw
  rw [Fintype.card_congr hcongr, card_subtype_Ico a b n hab hbn]

private lemma rank_eq_of_submatrix_topLeft_rank_eq {m n : ℕ} {F : Type*} [Field F]
    (hmn : m ≤ n) (M : Matrix (Fin n) (Fin n) F)
    (hzero : ∀ i j : Fin n, m ≤ i.1 → M i j = 0)
    (hrank : (M.submatrix (Fin.castLE hmn) (Fin.castLE hmn)).rank = m) :
    M.rank = m := by
  classical
  refine le_antisymm ?_ ?_
  · let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < m
    have hs_card : s.card = m := by
      change (Finset.univ.filter fun i : Fin n ↦ i.1 < m).card = m
      rw [← Fintype.card_subtype]
      have hcongr : {i : Fin n // i.1 < m} ≃ {i : Fin n // 0 ≤ i.1 ∧ i.1 < m} :=
        Equiv.subtypeEquivRight fun i ↦ by simp
      rw [Fintype.card_congr hcongr, card_subtype_Ico 0 m n (Nat.zero_le m) hmn, Nat.sub_zero]
    have hsupp : Function.support M.row ⊆ s := by
      intro i hi
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hlt
      apply hi
      ext j
      exact hzero i j (Nat.le_of_not_lt hlt)
    exact (Matrix.rank_le_card_of_support_subset M s hsupp).trans_eq hs_card
  · exact hrank ▸ Matrix.rank_submatrix_le M (Fin.castLE hmn) (Fin.castLE hmn)

private lemma rank_eq_of_submatrix_topLeft_det_ne_zero {m n : ℕ} {F : Type*} [Field F]
    (hmn : m ≤ n) (M : Matrix (Fin n) (Fin n) F)
    (hzero : ∀ i j : Fin n, m ≤ i.1 → M i j = 0)
    (hdet : (M.submatrix (Fin.castLE hmn) (Fin.castLE hmn)).det ≠ 0) :
    M.rank = m :=
  rank_eq_of_submatrix_topLeft_rank_eq hmn M hzero
    (by simpa using Matrix.rank_of_det_ne_zero hdet)

private lemma rank_eq_of_upperTriangular_topLeft {m n : ℕ} {F : Type*} [Field F]
    (hmn : m ≤ n) (M : Matrix (Fin n) (Fin n) F)
    (hzero : ∀ i j : Fin n, m ≤ i.1 → M i j = 0)
    (hut : (M.submatrix (Fin.castLE hmn) (Fin.castLE hmn)).IsUpperTriangular)
    (hdiag : ∀ i : Fin m, M (Fin.castLE hmn i) (Fin.castLE hmn i) ≠ 0) :
    M.rank = m :=
  rank_eq_of_submatrix_topLeft_det_ne_zero hmn M hzero <| by
    rw [Matrix.det_of_isUpperTriangular hut, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ hdiag i

private lemma rank_shift_diag_block {n k d r0 hi : ℕ} {F : Type*} [Field F]
    (c : F) (hc : c ≠ 0) (hd : d < r0) (hr0 : r0 ≤ hi) (hhi : hi ≤ n)
    (hk : d + (hi - r0) = k) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i j : Fin n,
      M i j = if (i.1 < d ∧ j.1 = i.1 + 1) ∨ (r0 ≤ i.1 ∧ i.1 < hi ∧ j.1 = i.1) then c else 0) :
    M.rank = k := by
  classical
  refine le_antisymm ?_ ?_
  · let s1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < d
    let s2 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ r0 ≤ i.1 ∧ i.1 < hi
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have hs1 : s1.card = d := by
      change (Finset.univ.filter fun i : Fin n ↦ i.1 < d).card = d
      rw [← Fintype.card_subtype]
      have hcongr : {i : Fin n // i.1 < d} ≃ {i : Fin n // 0 ≤ i.1 ∧ i.1 < d} :=
        Equiv.subtypeEquivRight fun i ↦ by simp
      rw [Fintype.card_congr hcongr, card_subtype_Ico 0 d n (Nat.zero_le d) (by omega),
        Nat.sub_zero]
    have hs2 : s2.card = hi - r0 := by
      change (Finset.univ.filter fun i : Fin n ↦ r0 ≤ i.1 ∧ i.1 < hi).card = hi - r0
      rw [← Fintype.card_subtype, card_subtype_Ico r0 hi n hr0 hhi]
    have hsupp : Function.support M.row ⊆ ↑(s1 ∪ s2) := by
      intro i hi_supp
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_contra hnot
      apply hi_supp
      ext j
      change M i j = 0
      rw [hM i j]
      simp only [Finset.mem_univ, true_and, not_or] at hnot
      have hcond : ¬ ((i.1 < d ∧ j.1 = i.1 + 1) ∨ (r0 ≤ i.1 ∧ i.1 < hi ∧ j.1 = i.1)) := by
        rintro (⟨h1, -⟩ | ⟨h1, h2, -⟩)
        · exact hnot.1 h1
        · exact hnot.2 ⟨h1, h2⟩
      simp [hcond]
    calc
      M.rank ≤ (s1 ∪ s2).card := Matrix.rank_le_card_of_support_subset M (s1 ∪ s2) hsupp
      _ = s1.card + s2.card := Finset.card_union_of_disjoint hdisj
      _ = k := by rw [hs1, hs2, hk]
  · let rEmb : Fin k → Fin n := fun t ↦
      ⟨if t.1 < d then t.1 else r0 + (t.1 - d), by have := t.2; split_ifs <;> omega⟩
    let cEmb : Fin k → Fin n := fun t ↦
      ⟨if t.1 < d then t.1 + 1 else r0 + (t.1 - d), by have := t.2; split_ifs <;> omega⟩
    have hsub : M.submatrix rEmb cEmb = Matrix.diagonal (fun _ : Fin k ↦ c) := by
      ext s t
      have hs_lt := s.2
      have ht_lt := t.2
      rw [Matrix.submatrix_apply, hM, Matrix.diagonal_apply]
      by_cases hs : s.1 < d <;> by_cases ht : t.1 < d
      · have hst : s = t ↔ t.1 + 1 = s.1 + 1 :=
          ⟨fun h ↦ by subst h; rfl, fun h ↦ Fin.ext (by omega)⟩
        simp [rEmb, cEmb, hs, ht, hst, show ¬ (r0 ≤ s.1) by omega]
      · have hne : s ≠ t := fun h ↦ ht (h ▸ hs)
        simp [rEmb, cEmb, hs, ht, hne, show ¬ (r0 ≤ s.1) by omega,
          show r0 + (t.1 - d) ≠ s.1 + 1 by omega]
      · have hne : s ≠ t := fun h ↦ hs (h ▸ ht)
        simp [rEmb, cEmb, hs, ht, hne, show ¬ (r0 + (s.1 - d) < d) by omega,
          show r0 ≤ r0 + (s.1 - d) by omega, show r0 + (s.1 - d) < hi by omega,
          show t.1 + 1 ≠ r0 + (s.1 - d) by omega]
      · have hst : s = t ↔ r0 + (t.1 - d) = r0 + (s.1 - d) :=
          ⟨fun h ↦ by subst h; rfl, fun h ↦ Fin.ext (by omega)⟩
        simp [rEmb, cEmb, hs, ht, hst, show ¬ (r0 + (s.1 - d) < d) by omega,
          show r0 ≤ r0 + (s.1 - d) by omega, show r0 + (s.1 - d) < hi by omega]
    have hdiag : (Matrix.diagonal (fun _ : Fin k ↦ c)).rank = k := by
      rw [Matrix.rank_diagonal]
      simp [hc]
    calc
      k = (M.submatrix rEmb cEmb).rank := by rw [hsub, hdiag]
      _ ≤ M.rank := Matrix.rank_submatrix_le M rEmb cEmb

end Helpers

/-! ### Section 3: Sum-of-Ranks Lemmas (r ≤ m and m < r) -/

section RankSumLemmas

open scoped Pointwise

private lemma rankNormalForm_mem_rankSet_add_of_lt {n m k r : ℕ} {F : Type*} [Field F]
    (hkm : k < m) (hmn : m ≤ n) (hmk_r : m - k ≤ r) (hrm : r ≤ m) :
    rankNormalForm F n n r ∈ rankSet n F m + rankSet n F k := by
  let d := r - (m - k)
  let Xm : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if i.1 < m ∧ j.1 < m then
      if i.1 = j.1 then 1 else if i.1 < d ∧ j.1 = i.1 + 1 then 1 else 0
    else 0
  let Xk : Matrix (Fin n) (Fin n) F := rankNormalForm F n n r - Xm
  have hXm : Xm.rank = m := by
    refine rank_eq_of_upperTriangular_topLeft hmn Xm
      (fun i j hi ↦ by simp [Xm, show ¬ (i.1 < m) by omega]) ?_
      (fun i ↦ by simp [Xm, i.2])
    intro i j hij
    have hi_ne : i.1 ≠ j.1 := Fin.val_ne_of_ne (ne_of_gt hij)
    have hnot : ¬ (i.1 < d ∧ j.1 = i.1 + 1) := by
      rintro ⟨-, h⟩
      have hlt : j.1 < i.1 := hij
      omega
    simp [Xm, i.2, j.2, hi_ne, hnot]
  have hXk : Xk.rank = k := by
    refine rank_shift_diag_block (-1 : F) (neg_ne_zero.mpr one_ne_zero)
      (by omega : d < r) hrm hmn (by omega : d + (m - r) = k) Xk ?_
    intro i j
    dsimp [Xk, Xm]
    by_cases hij : i = j
    · subst hij
      by_cases him : i.1 < m <;> by_cases hir : i.1 < r <;>
        simp [him, hir]; omega
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      by_cases hid : i.1 < d ∧ j.1 = i.1 + 1
      · simp [hid, show i.1 < m by omega, show i.1 + 1 < m by omega]
      · simp [hne, hid, hne.symm]
  refine Set.mem_add.mpr ⟨Xm, ?_, Xk, ?_, ?_⟩
  · rw [mem_rankSet]
    exact hXm
  · rw [mem_rankSet]
    exact hXk
  · simp [Xk]

private lemma rankNormalForm_mem_rankSet_add_of_eq_lt {n m r : ℕ} {F : Type*} [Field F]
    (hmn : m ≤ n) (hrm : r < m) :
    rankNormalForm F n n r ∈ rankSet n F m + rankSet n F m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let Xm : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if i.1 < m' + 1 ∧ j.1 < m' + 1 then
      if (i.1 + 1) % (m' + 1) = j.1 then 1 else 0
    else 0
  let Xk : Matrix (Fin n) (Fin n) F := rankNormalForm F n n r - Xm
  let Bm : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F :=
    Xm.submatrix (Fin.castLE hmn) (Fin.castLE hmn)
  have hBm_eq : Bm = (1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F).submatrix
      (Equiv.addRight (1 : Fin (m' + 1))) (Equiv.refl (Fin (m' + 1))) := by
    ext i j
    simp only [Bm, Xm, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castLE, i.2, j.2,
      and_self, ↓reduceIte, Equiv.coe_addRight, Equiv.coe_refl, id_eq, Matrix.one_apply,
      Fin.ext_iff, Fin.val_add, Fin.val_one']
    simp
  have hXm : Xm.rank = m' + 1 := by
    refine rank_eq_of_submatrix_topLeft_rank_eq hmn Xm (fun i j hi ↦ ?_) ?_
    · dsimp only [Xm]
      rw [Matrix.of_apply, ite_eq_right_iff]
      intro h
      omega
    · change Bm.rank = m' + 1
      rw [hBm_eq, Matrix.rank_submatrix, Matrix.rank_one, Fintype.card_fin]
  let Bk : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F :=
    Xk.submatrix (Fin.castLE hmn) (Fin.castLE hmn)
  have hBk_row : ∀ j : Fin (m' + 1), Bk (Fin.last m') j = if j = 0 then -1 else 0 := by
    intro j
    have hlt : ¬ (m' < r) := by omega
    have hmod : (m' + 1) % (m' + 1) = 0 := Nat.mod_self _
    have hj' := j.2
    dsimp [Bk, Xk, Xm]
    by_cases hj : j = 0
    · subst hj
      simp [hlt, hmod]
    · have hjv : j.1 ≠ 0 := Fin.val_ne_of_ne hj
      simp [hj, hlt, hj', hmod, hjv.symm]
  let M : Matrix (Fin m') (Fin m') F :=
    Bk.submatrix Fin.castSucc Fin.succ
  have hM_lt : M.IsLowerTriangular := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    have hi' := i.2
    have hj' := j.2
    have hmod : (i.1 + 1) % (m' + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    simp [M, Bk, Xk, Xm, hmod, hij'.ne, show i.1 ≠ j.1 + 1 by omega]
  have hM_diag : ∀ i : Fin m', M i i = -1 := by
    intro i
    have hi' := i.2
    have hmod : (i.1 + 1) % (m' + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    simp [M, Bk, Xk, Xm, hmod]
  have hM_det : M.det = (-1 : F) ^ m' := by
    rw [Matrix.det_of_isLowerTriangular M hM_lt]
    simp [hM_diag]
  have hBk_det : Bk.det ≠ 0 := by
    rw [Matrix.det_succ_row Bk (Fin.last m')]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hBk_row j, hj]) (by simp)]
    rw [hBk_row 0]
    simp only [Fin.val_last, Fin.val_zero, add_zero, ↓reduceIte, Fin.succAbove_last,
      Fin.succAbove_zero]
    change (-1 : F) ^ m' * (-1) * M.det ≠ 0
    rw [hM_det]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hXk : Xk.rank = m' + 1 := by
    refine rank_eq_of_submatrix_topLeft_det_ne_zero hmn Xk (fun i j hi ↦ ?_) hBk_det
    have hi1 : ¬ (i.1 < r) := by omega
    dsimp only [Xk, Xm]
    rw [Matrix.sub_apply, rankNormalForm_apply, Matrix.of_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hi1), zero_sub, neg_eq_zero, ite_eq_right_iff]
    intro h
    omega
  refine Set.mem_add.mpr ⟨Xm, ?_, Xk, ?_, by simp [Xk]⟩
  · rw [mem_rankSet]
    exact hXm
  · rw [mem_rankSet]
    exact hXk

private lemma rankNormalForm_mem_rankSet_add_of_eq_eq_two_le {n m : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) = 0) (hmn : m ≤ n) (hm : 2 ≤ m) :
    rankNormalForm F n n m ∈ rankSet n F m + rankSet n F m := by
  obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le' hm
  let Xm : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if i.1 < m'' + 2 ∧ j.1 < m'' + 2 then
      if (i.1 + 1 < m'' + 2 ∧ j.1 = i.1 + 1) ∨ (i.1 = m'' + 1 ∧ (j.1 = 0 ∨ j.1 = 1)) then 1
      else 0
    else 0
  let Xk : Matrix (Fin n) (Fin n) F := rankNormalForm F n n (m'' + 2) - Xm
  let Bm : Matrix (Fin (m'' + 2)) (Fin (m'' + 2)) F :=
    Xm.submatrix (Fin.castLE hmn) (Fin.castLE hmn)
  have hBm_col : ∀ i : Fin (m'' + 2), Bm i 0 = if i = Fin.last (m'' + 1) then 1 else 0 := by
    intro i
    simp only [Bm, Xm, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castLE, Fin.val_zero,
      i.2, true_and]
    by_cases hi : i = Fin.last (m'' + 1)
    · subst hi
      simp
    · have hi_lt : i.1 < m'' + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
        (fun h ↦ hi (Fin.ext (by simp [h])))
      simp [hi, hi_lt.ne]
  have hBm_minor : Bm.submatrix Fin.castSucc Fin.succ = 1 := by
    ext i j
    have hi' := i.2
    have hj' := j.2
    simp only [Bm, Xm, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply, Fin.val_castLE,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    simp [show i.1 < m'' + 2 by omega, show j.1 + 1 < m'' + 2 by omega,
      show i.1 + 1 < m'' + 2 by omega, show i.1 ≠ m'' + 1 by omega, eq_comm]
  have hXm : Xm.rank = m'' + 2 := by
    refine rank_eq_of_submatrix_topLeft_det_ne_zero hmn Xm (fun i j hi ↦ ?_) ?_
    · have hi' : ¬ (i.1 < m'' + 2) := by omega
      simp [Xm, hi']
    · change Bm.det ≠ 0
      rw [Matrix.det_succ_column_zero Bm]
      rw [Finset.sum_eq_single (Fin.last (m'' + 1))
        (fun i _ hi ↦ by simp [hBm_col i, hi]) (by simp)]
      rw [hBm_col (Fin.last (m'' + 1))]
      simp only [Fin.val_last, ↓reduceIte, mul_one, Fin.succAbove_last, hBm_minor, Matrix.det_one]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  let Bk : Matrix (Fin (m'' + 2)) (Fin (m'' + 2)) F :=
    Xk.submatrix (Fin.castLE hmn) (Fin.castLE hmn)
  let T : Matrix (Fin (m'' + 2)) (Fin (m'' + 2)) F :=
    Matrix.transvection (Fin.last (m'' + 1)) 0 1
  have hT_det : T.det = 1 := Matrix.det_transvection_of_ne _ _
    (by simp [Fin.ext_iff]) _
  have hTBk_ut : (T * Bk).IsUpperTriangular := by
    intro i j hij
    have hij' : j.1 < i.1 := hij
    have hj' := j.2
    by_cases hi : i = Fin.last (m'' + 1)
    · subst hi
      dsimp [T]
      rw [Matrix.transvection_mul_apply_same]
      have hj_lt : j.1 < m'' + 1 := hij'
      dsimp [Bk, Xk, Xm]
      rw [one_mul]
      rcases eq_or_ne j.1 0 with hj0 | hj0
      · simp [hj0, show m'' + 1 < m'' + 2 by omega]
      · rcases eq_or_ne j.1 1 with hj1 | hj1
        · have hm0 : m'' ≠ 0 := by omega
          have h11 : (1 : F) + 1 = 0 := by simpa only [one_add_one_eq_two] using h2
          have hneg : (-1 : F) + -1 = 0 := by
            rw [show (-1 : F) + -1 = -((1 : F) + 1) by ring, h11, neg_zero]
          simp [hj1, hm0, show m'' + 1 < m'' + 2 by omega, hneg]
        · simp [hj', show m'' + 1 < m'' + 2 by omega, show m'' + 1 ≠ j.1 by omega,
            show (0 : ℕ) ≠ j.1 by omega, hj0, hj1]
    · dsimp [T]
      rw [Matrix.transvection_mul_apply_of_ne (Fin.last (m'' + 1)) 0 i j hi]
      have hi_lt : i.1 < m'' + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
        (fun h ↦ hi (Fin.ext (by simp [h])))
      dsimp [Bk, Xk, Xm]
      simp [i.2, j.2, hij'.ne', show j.1 ≠ i.1 + 1 by omega, hi_lt.ne]
  have hTBk_diag : ∀ i : Fin (m'' + 2), (T * Bk) i i ≠ 0 := by
    intro i
    by_cases hi : i = Fin.last (m'' + 1)
    · subst hi
      dsimp [T]
      rw [Matrix.transvection_mul_apply_same]
      dsimp [Bk, Xk, Xm]
      rw [one_mul]
      by_cases hm0 : m'' = 0
      · subst hm0
        simp
      · simp [hm0, show m'' + 1 < m'' + 2 by omega]
    · dsimp [T]
      rw [Matrix.transvection_mul_apply_of_ne (Fin.last (m'' + 1)) 0 i i hi]
      have hi_lt : i.1 < m'' + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
        (fun h ↦ hi (Fin.ext (by simp [h])))
      dsimp [Bk, Xk, Xm]
      simp [i.2, hi_lt.ne]
  have hXk : Xk.rank = m'' + 2 := by
    refine rank_eq_of_submatrix_topLeft_rank_eq hmn Xk (fun i j hi ↦ ?_) ?_
    · have hi' : ¬ (i.1 < m'' + 2) := by omega
      simp [Xk, Xm, hi']
    change Bk.rank = m'' + 2
    rw [← Matrix.rank_mul_eq_right_of_det_ne_zero T Bk (by rw [hT_det]; exact one_ne_zero)]
    have hdet : (T * Bk).det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hTBk_ut, Finset.prod_ne_zero_iff]
      exact fun i _ ↦ hTBk_diag i
    simpa using Matrix.rank_of_det_ne_zero hdet
  refine Set.mem_add.mpr ⟨Xm, ?_, Xk, ?_, by simp [Xk]⟩
  · rw [mem_rankSet]
    exact hXm
  · rw [mem_rankSet]
    exact hXk

private lemma rankNormalForm_mem_rankSet_add_of_one {n : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) = 0) (hn : 2 ≤ n) :
    rankNormalForm F n n 1 ∈ rankSet n F 1 + rankSet n F 1 := by
  let Xm : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if i.1 = 0 ∧ (j.1 = 0 ∨ j.1 = 1) then 1 else 0
  let Xk : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then 1 else 0
  let z : Fin n := ⟨0, by omega⟩
  have hXm : Xm.rank = 1 := by
    refine le_antisymm ?_ ?_
    · refine (Matrix.rank_le_card_of_support_subset Xm {z} fun i hi ↦ ?_).trans_eq
        (Finset.card_singleton _)
      rw [Finset.mem_coe, Finset.mem_singleton]
      by_contra h0
      apply hi
      ext j
      simp [Xm, show i.1 ≠ 0 from fun h ↦ h0 (Fin.ext h)]
    · have hsub : Xm.submatrix (fun _ : Fin 1 ↦ z) (fun _ : Fin 1 ↦ z) = 1 := by
        ext i j
        simp [Xm, z, Matrix.one_apply, Fin.eq_zero]
      calc
        1 = (Xm.submatrix (fun _ : Fin 1 ↦ z) (fun _ : Fin 1 ↦ z)).rank := by
          rw [hsub, Matrix.rank_one, Fintype.card_fin]
        _ ≤ Xm.rank := Matrix.rank_submatrix_le _ _ _
  have hXk : Xk.rank = 1 := by
    refine le_antisymm ?_ ?_
    · refine (Matrix.rank_le_card_of_support_subset Xk {z} fun i hi ↦ ?_).trans_eq
        (Finset.card_singleton _)
      rw [Finset.mem_coe, Finset.mem_singleton]
      by_contra h0
      apply hi
      ext j
      simp [Xk, show i.1 ≠ 0 from fun h ↦ h0 (Fin.ext h)]
    · have hsub : Xk.submatrix (fun _ : Fin 1 ↦ z)
          (fun _ : Fin 1 ↦ (⟨1, by omega⟩ : Fin n)) = 1 := by
        ext i j
        simp [Xk, z, Matrix.one_apply, Fin.eq_zero]
      calc
        1 = (Xk.submatrix (fun _ : Fin 1 ↦ z)
            (fun _ : Fin 1 ↦ (⟨1, by omega⟩ : Fin n))).rank := by
          rw [hsub, Matrix.rank_one, Fintype.card_fin]
        _ ≤ Xk.rank := Matrix.rank_submatrix_le _ _ _
  refine Set.mem_add.mpr ⟨Xm, ?_, Xk, ?_, ?_⟩
  · rw [mem_rankSet]
    exact hXm
  · rw [mem_rankSet]
    exact hXk
  · ext i j
    simp only [Matrix.add_apply, Xm, Xk, Matrix.of_apply, rankNormalForm_apply]
    by_cases hi0 : i.1 = 0
    · by_cases hj0 : j.1 = 0
      · simp [hi0, hj0]
      · by_cases hj1 : j.1 = 1
        · have h11 : (1 : F) + 1 = 0 := by simpa only [one_add_one_eq_two] using h2
          simp [hi0, hj1, h11]
        · simp [hi0, hj1, hj0, Ne.symm hj0]
    · simp [hi0]

/-- Representation of `Matrix.rankNormalForm F n n r` in `Matrix.rankSet n F m +`
`Matrix.rankSet n F k` when `2 ≤ n`, `k ≤ m ≤ n`, and `m - k ≤ r ≤ m`. -/
theorem rankNormalForm_mem_rankSet_add_of_le {n m k r : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hkm : k ≤ m) (hmn : m ≤ n) (hmk_r : m - k ≤ r) (hrm : r ≤ m) :
    rankNormalForm F n n r ∈ rankSet n F m + rankSet n F k := by
  by_cases h2 : (2 : F) = 0
  · rcases lt_or_eq_of_le hkm with hlt | rfl
    · exact rankNormalForm_mem_rankSet_add_of_lt hlt hmn hmk_r hrm
    · rcases lt_or_eq_of_le hrm with hrm_lt | rfl
      · exact rankNormalForm_mem_rankSet_add_of_eq_lt hmn hrm_lt
      · rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr2
        · have hr_zero : r = 0 := by omega
          subst hr_zero
          refine Set.mem_add.mpr ⟨0, ?_, 0, ?_, ?_⟩
          · rw [mem_rankSet, Matrix.rank_zero]
          · rw [mem_rankSet, Matrix.rank_zero]
          · ext i j
            simp [rankNormalForm_apply]
        · exact rankNormalForm_mem_rankSet_add_of_one h2 hn
        · exact rankNormalForm_mem_rankSet_add_of_eq_eq_two_le h2 hmn hr2
  · let Xm : Matrix (Fin n) (Fin n) F := Matrix.diagonal fun i ↦
      if i.1 < m - k then 1 else if i.1 < r then -1 else if i.1 < m then 1 else 0
    let Xk : Matrix (Fin n) (Fin n) F := Matrix.diagonal fun i ↦
      if i.1 < m - k then 0 else if i.1 < r then 2 else if i.1 < m then -1 else 0
    have hXm : Xm.rank = m := by
      refine (rank_diagonal_Ico 0 m (Nat.zero_le m) hmn _ fun i ↦ ?_).trans (Nat.sub_zero m)
      by_cases h1 : i.1 < m - k <;> by_cases h2' : i.1 < r <;> by_cases h3 : i.1 < m
      all_goals simp [h1, h2', h3]
      all_goals omega
    have hXk : Xk.rank = k := by
      refine (rank_diagonal_Ico (m - k) m (Nat.sub_le m k) hmn _ fun i ↦ ?_).trans
        (by omega)
      by_cases h1 : i.1 < m - k <;> by_cases h2' : i.1 < r <;> by_cases h3 : i.1 < m
      all_goals simp [h1, h2', h3, h2]
      all_goals omega
    refine Set.mem_add.mpr ⟨Xm, ?_, Xk, ?_, ?_⟩
    · rw [mem_rankSet]
      exact hXm
    · rw [mem_rankSet]
      exact hXk
    · rw [rankNormalForm_eq_diagonal, Matrix.diagonal_add]
      congr 1
      ext i
      by_cases h1 : i.1 < m - k
      · simp [h1, show i.1 < r by omega]
      · by_cases h2' : i.1 < r
        · simp [h1, h2']
          ring
        · by_cases h3 : i.1 < m
          · simp [h1, h2', h3]
          · simp [h1, h2', h3]

/-- Any `n × n` matrix `A` over a field `F` with `m - k ≤ A.rank ≤ m` (assuming `2 ≤ n` and
`k ≤ m ≤ n`) is a sum of a matrix of rank `m` and a matrix of rank `k`. -/
theorem exists_rank_eq_add_rank_eq_of_le {n m k : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hkm : k ≤ m) (hmn : m ≤ n) (A : Matrix (Fin n) (Fin n) F)
    (hmk_r : m - k ≤ A.rank) (hrm : A.rank ≤ m) :
    ∃ X Y : Matrix (Fin n) (Fin n) F, X.rank = m ∧ Y.rank = k ∧ A = X + Y := by
  have hmem : A ∈ rankSet n F m + rankSet n F k :=
    mem_add_of_rankNormalForm_mem_add (rankSet_isTwoSidedUnitStable n F m)
      (rankSet_isTwoSidedUnitStable n F k)
      (rankNormalForm_mem_rankSet_add_of_le hn hkm hmn hmk_r hrm)
  obtain ⟨X, hX, Y, hY, hXY⟩ := Set.mem_add.mp hmem
  rw [mem_rankSet] at hX hY
  exact ⟨X, Y, hX, hY, hXY.symm⟩

/-- Representation of `Matrix.rankNormalForm F n n r` in `Matrix.rankSet n F m +`
`Matrix.rankSet n F k` when `k ≤ m` and `m < r ≤ min (m + k) n`. -/
theorem rankNormalForm_mem_rankSet_add_of_gt {n m k r : ℕ} {F : Type*} [Field F]
    (hkm : k ≤ m) (hmr : m < r) (hr : r ≤ min (m + k) n) :
    rankNormalForm F n n r ∈ rankSet n F m + rankSet n F k := by
  have hr_sum : r ≤ m + k := le_trans hr (min_le_left _ _)
  have hrn : r ≤ n := le_trans hr (min_le_right _ _)
  have hmn : m ≤ n := by omega
  let d := m + k - r
  have hd_lt : d < m := by omega
  let Xm : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if i.1 < m ∧ j.1 < m then
      if i.1 = j.1 then 1 else if i.1 < d ∧ j.1 = i.1 + 1 then -1 else 0
    else 0
  let Xk : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if (i.1 < d ∧ j.1 = i.1 + 1) ∨ (m ≤ i.1 ∧ i.1 < r ∧ j.1 = i.1) then 1 else 0
  have hXm : Xm.rank = m := by
    refine rank_eq_of_upperTriangular_topLeft hmn Xm
      (fun i j hi ↦ by simp [Xm, show ¬ (i.1 < m) by omega]) ?_
      (fun i ↦ by simp [Xm, i.2])
    intro i j hij
    have hi_ne : i.1 ≠ j.1 := Fin.val_ne_of_ne (ne_of_gt hij)
    have hnot : ¬ (i.1 < d ∧ j.1 = i.1 + 1) := by
      rintro ⟨-, h⟩
      have hlt : j.1 < i.1 := hij
      omega
    simp [Xm, i.2, j.2, hi_ne, hnot]
  have hXk : Xk.rank = k :=
    rank_shift_diag_block (1 : F) one_ne_zero hd_lt hmr.le hrn (by omega) Xk fun _ _ ↦ rfl
  refine Set.mem_add.mpr ⟨Xm, ?_, Xk, ?_, ?_⟩
  · rw [mem_rankSet]
    exact hXm
  · rw [mem_rankSet]
    exact hXk
  · ext i j
    dsimp [Xm, Xk]
    by_cases hij : i = j
    · subst hij
      by_cases him : i.1 < m <;> by_cases hir : i.1 < r
      · simp [him, hir, show ¬ (m ≤ i.1) by omega]
      · exfalso; omega
      · simp [him, hir, Nat.le_of_not_lt him]
      · simp [him, hir]
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      by_cases hid : i.1 < d ∧ j.1 = i.1 + 1
      · simp [hid, show i.1 < m by omega, show i.1 + 1 < m by omega]
      · simp [hne, hid, hne.symm]

/-- Any `n × n` matrix `A` over a field `F` with `m < A.rank ≤ min (m + k) n` (assuming `k ≤ m`)
is a sum of a matrix of rank `m` and a matrix of rank `k`. -/
theorem exists_rank_eq_add_rank_eq_of_gt {n m k : ℕ} {F : Type*} [Field F]
    (hkm : k ≤ m) (A : Matrix (Fin n) (Fin n) F)
    (hmr : m < A.rank) (hr : A.rank ≤ min (m + k) n) :
    ∃ X Y : Matrix (Fin n) (Fin n) F, X.rank = m ∧ Y.rank = k ∧ A = X + Y := by
  have hmem : A ∈ rankSet n F m + rankSet n F k :=
    mem_add_of_rankNormalForm_mem_add (rankSet_isTwoSidedUnitStable n F m)
      (rankSet_isTwoSidedUnitStable n F k)
      (rankNormalForm_mem_rankSet_add_of_gt hkm hmr hr)
  obtain ⟨X, hX, Y, hY, hXY⟩ := Set.mem_add.mp hmem
  rw [mem_rankSet] at hX hY
  exact ⟨X, Y, hX, hY, hXY.symm⟩

end RankSumLemmas

/-! ### Section 4: Sum of Rank Subsets and Iterated Sums -/

section SumRankSets

open scoped Pointwise

/-- Characterization of sums of two fixed-rank matrices: for `2 ≤ n` and `k ≤ m ≤ n`, an
`n × n` matrix `A` over a field `F` is a sum `X + Y` with `X.rank = m` and `Y.rank = k` if and
only if `m - k ≤ A.rank ≤ min (m + k) n`. -/
theorem exists_rank_eq_add_rank_eq_iff {n m k : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hkm : k ≤ m) (hmn : m ≤ n) (A : Matrix (Fin n) (Fin n) F) :
    (∃ X Y : Matrix (Fin n) (Fin n) F, X.rank = m ∧ Y.rank = k ∧ A = X + Y) ↔
      m - k ≤ A.rank ∧ A.rank ≤ min (m + k) n := by
  constructor
  · rintro ⟨X, Y, hX, hY, rfl⟩
    refine ⟨?_, le_min ?_ (Matrix.rank_le_height _)⟩
    · have hle : m ≤ (X + Y).rank + k := by
        calc
          m = X.rank := hX.symm
          _ = (X + Y + -Y).rank := by simp
          _ ≤ (X + Y).rank + (-Y).rank := Matrix.rank_add_le _ _
          _ = (X + Y).rank + k := by rw [Matrix.rank_neg, hY]
      omega
    · calc
        (X + Y).rank ≤ X.rank + Y.rank := Matrix.rank_add_le X Y
        _ = m + k := by rw [hX, hY]
  · rintro ⟨hmk_r, hr_le⟩
    rcases le_or_gt A.rank m with hrm | hmr
    · exact exists_rank_eq_add_rank_eq_of_le hn hkm hmn A hmk_r hrm
    · exact exists_rank_eq_add_rank_eq_of_gt hkm A hmr hr_le

/-- Sumset formula for rank subsets when `2 ≤ n` and `k ≤ m ≤ n`:
`rankSet n F k + rankSet n F m = ⋃ i ∈ Set.Icc (m - k) (min (m + k) n), rankSet n F i`. -/
theorem rankSet_add_rankSet {n m k : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hkm : k ≤ m) (hmn : m ≤ n) :
    rankSet n F k + rankSet n F m = ⋃ i ∈ Set.Icc (m - k) (min (m + k) n), rankSet n F i := by
  ext A
  simp only [Set.mem_add, mem_rankSet, Set.mem_iUnion, Set.mem_Icc, exists_prop]
  trans (m - k ≤ A.rank ∧ A.rank ≤ min (m + k) n)
  · rw [← exists_rank_eq_add_rank_eq_iff hn hkm hmn A]
    constructor
    · rintro ⟨Y, hY, X, hX, rfl⟩
      exact ⟨X, Y, hX, hY, (add_comm X Y).symm⟩
    · rintro ⟨X, Y, hX, hY, hXY⟩
      exact ⟨Y, hY, X, hX, by rw [add_comm, hXY]⟩
  · simp

/-- Symmetric sumset formula for rank subsets without assuming `k ≤ m`: for `2 ≤ n`, `k ≤ n`,
and `m ≤ n`, `rankSet n F k + rankSet n F m` equals the union of `rankSet n F i` over
`max k m - min k m ≤ i ≤ min (k + m) n`. -/
theorem rankSet_add_rankSet_comm {n m k : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hk : k ≤ n) (hm : m ≤ n) :
    rankSet n F k + rankSet n F m =
      ⋃ i ∈ Set.Icc (max k m - min k m) (min (k + m) n), rankSet n F i := by
  rcases le_total k m with hkm | hmk
  · simpa [max_eq_right hkm, min_eq_left hkm, add_comm k m] using
      rankSet_add_rankSet (F := F) hn hkm hm
  · rw [add_comm (rankSet n F k) (rankSet n F m)]
    simpa [max_eq_left hmk, min_eq_right hmk] using rankSet_add_rankSet (F := F) hn hmk hk

/-- Iterated sumset formula: for `2 ≤ n`, `k ≤ n`, and `2 ≤ m`, the `m`-fold iterated sum of
`rankSet n F k` equals `⋃ i ∈ Set.Icc 0 (min (m * k) n), rankSet n F i`. -/
theorem iteratedSetAdd_rankSet {n m k : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hk : k ≤ n) (hm : 2 ≤ m) :
    iteratedSetAdd m (rankSet n F k) = ⋃ i ∈ Set.Icc 0 (min (m * k) n), rankSet n F i := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [iteratedSetAdd_two, rankSet_add_rankSet hn le_rfl hk, Nat.sub_self, two_mul]
  | succ m hm ih =>
    rw [iteratedSetAdd_succ, ih]
    ext A
    simp only [Set.mem_add, Set.mem_iUnion, Set.mem_Icc, mem_rankSet, exists_prop]
    constructor
    · rintro ⟨X, ⟨i, ⟨-, hi_le⟩, hXi⟩, Y, hYk, rfl⟩
      refine ⟨(X + Y).rank, ⟨Nat.zero_le _, le_min ?_ (Matrix.rank_le_height _)⟩, rfl⟩
      calc
        (X + Y).rank ≤ X.rank + Y.rank := Matrix.rank_add_le X Y
        _ ≤ m * k + k := by
          rw [hXi, hYk]
          exact Nat.add_le_add_right (le_trans hi_le (min_le_left _ _)) k
        _ = (m + 1) * k := (Nat.succ_mul m k).symm
    · rintro ⟨j, ⟨-, hj_le⟩, hAj⟩
      have hj_mul : j ≤ (m + 1) * k := le_trans hj_le (min_le_left _ _)
      rcases le_or_gt A.rank k with hAk | hkA
      · have hmem : A ∈ rankSet n F k + rankSet n F k := by
          rw [rankSet_add_rankSet hn le_rfl hk]
          exact Set.mem_iUnion₂.mpr ⟨A.rank, ⟨by simp, le_min (by omega)
            (Matrix.rank_le_height _)⟩, rfl⟩
        obtain ⟨X, hX, Y, hY, rfl⟩ := Set.mem_add.mp hmem
        rw [mem_rankSet] at hX hY
        refine ⟨X, ⟨k, ⟨Nat.zero_le _, le_min ?_ hk⟩, hX⟩, Y, hY, rfl⟩
        exact Nat.le_mul_of_pos_left k (by omega)
      · let i := A.rank - k
        have hi_le : i ≤ min (m * k) n := by
          have hi_mul : i ≤ m * k := by
            have : A.rank ≤ (m + 1) * k := hAj ▸ hj_mul
            rw [Nat.succ_mul] at this
            omega
          exact le_min hi_mul (by omega)
        have hmem : A ∈ rankSet n F i + rankSet n F k := by
          rw [rankSet_add_rankSet_comm hn (le_trans hi_le (min_le_right _ _)) hk]
          refine Set.mem_iUnion₂.mpr ⟨A.rank, ⟨?_, le_min ?_ (Matrix.rank_le_height _)⟩, rfl⟩
          · rcases le_total i k with hik | hki
            · simp [max_eq_right hik, min_eq_left hik]
              omega
            · simp [max_eq_left hki, min_eq_right hki]
              omega
          · omega
        obtain ⟨X, hX, Y, hY, rfl⟩ := Set.mem_add.mp hmem
        rw [mem_rankSet] at hX hY
        exact ⟨X, ⟨i, ⟨Nat.zero_le _, hi_le⟩, hX⟩, Y, hY, rfl⟩

/-- Any `n × n` matrix `A` over a field `F` with `A.rank ≤ m * k` (assuming `2 ≤ n`, `k ≤ n`, and
`2 ≤ m`) can be written as a sum of `m` matrices of rank `k`. -/
theorem exists_sum_rank_eq_of_le {n m k : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hk : k ≤ n) (hm : 2 ≤ m)
    (A : Matrix (Fin n) (Fin n) F) (hmk : A.rank ≤ m * k) :
    ∃ f : Fin m → Matrix (Fin n) (Fin n) F, (∀ i, (f i).rank = k) ∧ ∑ i, f i = A := by
  have hmem : A ∈ iteratedSetAdd m (rankSet n F k) := by
    rw [iteratedSetAdd_rankSet hn hk hm]
    exact Set.mem_iUnion₂.mpr ⟨A.rank, ⟨Nat.zero_le _, le_min hmk A.rank_le_height⟩, rfl⟩
  simpa only [mem_rankSet] using (mem_iteratedSetAdd_iff_exists_fin m (rankSet n F k) A).mp hmem

end SumRankSets

/-! ### Section 5: Concrete Examples over ZMod 2 -/

section Examples

open scoped Pointwise

/-- First concrete example: in `M_5(ZMod 2)`, `rankNormalForm (ZMod 2) 5 5 3` is the sum of a
rank-`4` matrix and a rank-`2` matrix. -/
theorem rankNormalForm_five_three_mem_rankSet_four_add_two :
    rankNormalForm (ZMod 2) 5 5 3 ∈ rankSet 5 (ZMod 2) 4 + rankSet 5 (ZMod 2) 2 := by
  let Xm : Matrix (Fin 5) (Fin 5) (ZMod 2) := Matrix.of fun i j ↦
    if (i.1 < 4 ∧ i.1 = j.1) ∨ (i.1 = 0 ∧ j.1 = 1) then 1 else 0
  let Xk : Matrix (Fin 5) (Fin 5) (ZMod 2) := Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 3 ∧ j.1 = 3) then 1 else 0
  have hXm : Xm.rank = 4 := by
    refine rank_eq_of_upperTriangular_topLeft (by omega : 4 ≤ 5) Xm (fun i j hi ↦ ?_) ?_
      (fun i ↦ by simp [Xm, i.2])
    · dsimp only [Xm]
      rw [Matrix.of_apply, ite_eq_right_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
    · intro i j hij
      have hlt : j.1 < i.1 := hij
      dsimp only [Xm]
      rw [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castLE, Fin.val_castLE, ite_eq_right_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact absurd h hlt.ne'
      · omega
  have hXk : Xk.rank = 2 :=
    rank_shift_diag_block (1 : ZMod 2) one_ne_zero (by omega : 1 < 3) (by omega : 3 ≤ 4)
      (by omega : 4 ≤ 5) rfl Xk fun i j ↦ by
      have hiff : (i.1 = 0 ∧ j.1 = 1 ∨ i.1 = 3 ∧ j.1 = 3) ↔
          (i.1 < 1 ∧ j.1 = i.1 + 1 ∨ 3 ≤ i.1 ∧ i.1 < 4 ∧ j.1 = i.1) := by
        constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
      dsimp [Xk]
      simp only [hiff]
  refine Set.mem_add.mpr ⟨Xm, ?_, Xk, ?_, ?_⟩
  · rw [mem_rankSet]
    exact hXm
  · rw [mem_rankSet]
    exact hXk
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- Second concrete example (Example 3.8): in `M_3(ZMod 2)`,
`rankNormalForm (ZMod 2) 3 3 2` is the sum of two rank-`3` matrices. -/
theorem rankNormalForm_three_two_mem_rankSet_three_add_three :
    rankNormalForm (ZMod 2) 3 3 2 ∈ rankSet 3 (ZMod 2) 3 + rankSet 3 (ZMod 2) 3 := by
  let Xm : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
    if (i.1 + 1) % 3 = j.1 then 1 else 0
  let Xk : Matrix (Fin 3) (Fin 3) (ZMod 2) := rankNormalForm (ZMod 2) 3 3 2 - Xm
  have hXm : Xm.rank = 3 := by
    refine (Matrix.rank_of_det_ne_zero (A := Xm) (by decide)).trans (Fintype.card_fin 3)
  have hXk : Xk.rank = 3 := by
    refine (Matrix.rank_of_det_ne_zero (A := Xk) (by decide)).trans (Fintype.card_fin 3)
  refine Set.mem_add.mpr ⟨Xm, ?_, Xk, ?_, by simp [Xk]⟩
  · rw [mem_rankSet]
    exact hXm
  · rw [mem_rankSet]
    exact hXk

/-- Verification in `M_3(ZMod 2)` that altering the `(3,2)`-entry of the cyclic shift matrix
`Xm` to `1` produces a matrix `Xk` with identical first and third rows and therefore
`Xk.rank = 2 ≠ 3`, contrasting with the cyclic shift witness in Example 3.8 of
`involve-final.tex`. -/
theorem example_two_printed_xk_rank_ne_three :
    let Xm : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ (j.1 = 0 ∨ j.1 = 1)) then 1
      else 0
    let Xk : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
      if (i.1 = 0 ∧ (j.1 = 0 ∨ j.1 = 1)) ∨ (i.1 = 1 ∧ (j.1 = 1 ∨ j.1 = 2)) ∨
        (i.1 = 2 ∧ (j.1 = 0 ∨ j.1 = 1)) then 1 else 0
    Xm.rank = 3 ∧ Xm + Xk = rankNormalForm (ZMod 2) 3 3 2 ∧ Xk.rank = 2 := by
  intro Xm Xk
  refine ⟨?_, ?_, ?_⟩
  · exact (Matrix.rank_of_det_ne_zero (A := Xm) (by decide)).trans (Fintype.card_fin 3)
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · refine le_antisymm ?_ ?_
    · let T : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.transvection 2 0 1
      have hT : (T * Xk).rank = Xk.rank :=
        Matrix.rank_mul_eq_right_of_det_ne_zero T Xk
          (by rw [Matrix.det_transvection_of_ne _ _ (by decide)]; exact one_ne_zero)
      rw [← hT]
      refine (Matrix.rank_le_card_of_support_subset (T * Xk) {0, 1} fun i hi ↦ ?_).trans_eq
        (by decide)
      fin_cases i
      · simp
      · simp
      · exfalso
        apply hi
        ext j
        fin_cases j <;> decide
    · have hdet : (Xk.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by decide
      simpa using (Matrix.rank_of_det_ne_zero hdet).symm.trans_le
        (Matrix.rank_submatrix_le Xk Fin.castSucc Fin.castSucc)

/-- Third concrete example: in `M_4(ZMod 2)`, `rankNormalForm (ZMod 2) 4 4 4` is the sum of a
rank-`3` matrix and a rank-`2` matrix. -/
theorem rankNormalForm_four_four_mem_rankSet_three_add_two :
    rankNormalForm (ZMod 2) 4 4 4 ∈ rankSet 4 (ZMod 2) 3 + rankSet 4 (ZMod 2) 2 := by
  let Xm : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦
    if (i.1 < 3 ∧ i.1 = j.1) ∨ (i.1 = 0 ∧ j.1 = 1) then 1 else 0
  let Xk : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 3 ∧ j.1 = 3) then 1 else 0
  have hXm : Xm.rank = 3 := by
    refine rank_eq_of_upperTriangular_topLeft (by omega : 3 ≤ 4) Xm (fun i j hi ↦ ?_) ?_
      (fun i ↦ by simp [Xm, i.2])
    · dsimp only [Xm]
      rw [Matrix.of_apply, ite_eq_right_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
    · intro i j hij
      have hlt : j.1 < i.1 := hij
      dsimp only [Xm]
      rw [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castLE, Fin.val_castLE, ite_eq_right_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact absurd h hlt.ne'
      · omega
  have hXk : Xk.rank = 2 :=
    rank_shift_diag_block (1 : ZMod 2) one_ne_zero (by omega : 1 < 3) (by omega : 3 ≤ 4)
      (by omega : 4 ≤ 4) rfl Xk fun i j ↦ by
      have hiff : (i.1 = 0 ∧ j.1 = 1 ∨ i.1 = 3 ∧ j.1 = 3) ↔
          (i.1 < 1 ∧ j.1 = i.1 + 1 ∨ 3 ≤ i.1 ∧ i.1 < 4 ∧ j.1 = i.1) := by
        constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
      dsimp [Xk]
      simp only [hiff]
  refine Set.mem_add.mpr ⟨Xm, ?_, Xk, ?_, ?_⟩
  · rw [mem_rankSet]
    exact hXm
  · rw [mem_rankSet]
    exact hXk
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

end Examples

end Matrix

end Papers.arxiv_2606_00836
