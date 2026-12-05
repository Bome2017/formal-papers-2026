module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Santos-Pérez, "Multi-Index Recovery
   for Total-Degree Multivariate Vandermonde Matrices", arXiv:2610.03775 (v1),
   https://arxiv.org/abs/2610.03775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Fin.ColexRanking
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Polynomial Space, Monomial Orderings, Vandermonde Matrices, and Block Counting

This module formalizes Section 2 and the block-counting definition of Section 3 of
*Multi-Index Recovery for Total-Degree Multivariate Vandermonde Matrices* (`arXiv:2610.03775v1`):

1. **Total-degree multi-index space and stars-and-bars identities**: the bounded-degree exponent
   simplex `monomialExponentFinset d n` ($\mathcal{M}_{n, d}$), exact-degree slices
   `exactDegreeExponentFinset d k`, the polynomial subspace `totalDegreeSubmodule d n R`, the
   hockey-stick binomial sum identity, and the stars-and-bars cardinality decomposition
   $|\mathcal{M}_{n, d}| = \sum_{k=0}^n \binom{k + d - 1}{d - 1} = \binom{n + d}{d}$.
2. **Direct vs. inverse lexicographic orderings**: `directLexLt` (`<` on `Lex (MultiIndex d)`) and
   `invLexLt` (`<` on `Colex (MultiIndex d)`), equivalence of `invLexLt` with direct lexicographic
   comparison of reversed exponent tuples via `Fin.revPerm`, the $1$-based column-to-multi-index
   map `invLexMultiIndex`, level-$i$ block structure, and concrete ordering examples for
   $(d, n) \in \{(2, 2), (3, 2), (3, 3), (4, 2)\}$ and the level-$2$ block at $(d, n) = (3, 3)$.
3. **Univariate and multivariate Vandermonde matrices**: `univVandermonde` built on
   `Matrix.rectVandermonde` and `mvVandermonde` indexed by `MultiIndex.colexUnrank d n`, with
   $0$-based and $1$-based entry lemmas.
4. **The block-counting function**: `blockCount N s q` ($f(N, s, q) = \binom{N + s}{s} -
   \binom{N + s - q}{s}$), boundary values, successive block-size difference, strict monotonicity,
   and cumulative slice-sum identity.

## Main declarations

- `Papers.arxiv_2610_03775.monomialExponentFinset`,
  `Papers.arxiv_2610_03775.exactDegreeExponentFinset`,
  `Papers.arxiv_2610_03775.totalDegreeSubmodule`: total-degree exponent sets and polynomial
  subspace $\mathcal{M}_{n, d}$.
- `Papers.arxiv_2610_03775.hockey_stick_Icc`,
  `Papers.arxiv_2610_03775.card_exactDegreeExponentFinset`,
  `Papers.arxiv_2610_03775.sum_card_exactDegreeExponentFinset`: hockey-stick identity and
  stars-and-bars degree-slice summation.
- `Papers.arxiv_2610_03775.directLexLt`, `Papers.arxiv_2610_03775.invLexLt`,
  `Papers.arxiv_2610_03775.invLexLt_iff_directLexLt_rev`,
  `Papers.arxiv_2610_03775.invLexMultiIndex`, `Papers.arxiv_2610_03775.levelBlock`:
  direct/inverse lexicographic orders, tuple-reversal characterization, $1$-based column map, and
  level-$i$ blocks.
- `Papers.arxiv_2610_03775.univVandermonde`, `Papers.arxiv_2610_03775.mvVandermonde`:
  univariate and multivariate Vandermonde matrices in inverse lexicographic total-degree order.
- `Papers.arxiv_2610_03775.blockCount`, `Papers.arxiv_2610_03775.blockCount_succ_sub`,
  `Papers.arxiv_2610_03775.sum_choose_eq_blockCount`: the block-counting function $f(N, s, q)$,
  step difference, and cumulative slice-sum formula.

## Source correspondence

- `vandermonde_article.tex` (`arXiv:2610.03775v1`):
  -  (lines 87–235): `monomialExponentFinset`, `exactDegreeExponentFinset`,
    `totalDegreeSubmodule`, `hockey_stick_Icc`, `card_exactDegreeExponentFinset`,
    `sum_card_exactDegreeExponentFinset`, `directLexLt`, `invLexLt`,
    `invLexLt_iff_directLexLt_rev`, `invLexMultiIndex`, `levelBlock`, `univVandermonde`,
    `mvVandermonde`.
  -  (lines 141–152): `invLexMultiIndex_two_two_list`.
  -  (lines 153–163): `card_monomialExponentFinset_three_two`.
  - Unlabelled examples (lines 164–185): `card_monomialExponentFinset_three_three`,
    `card_monomialExponentFinset_four_two`.
  -  (lines 206–221): `card_levelBlock_three_three_one`.
  -  (lines 239–260): `blockCount`, `blockCount_zero`, `blockCount_succ_self`,
    `blockCount_succ_sub`, `blockCount_strictMonoOn`, `sum_choose_eq_blockCount`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_03775

section PolynomialSpace

/-- The finite set of $d$-dimensional multi-indices $\boldsymbol{a} \in \mathbb{N}_0^d$ with total
degree $|\boldsymbol{a}| \le n$, indexing the monomial basis of $\mathcal{M}_{n, d}$. -/
def monomialExponentFinset (d n : ℕ) : Finset (MultiIndex d) :=
  MultiIndex.degreeLeFinset d n

/-- Defining formula for `monomialExponentFinset`. -/
theorem monomialExponentFinset_def (d n : ℕ) :
    monomialExponentFinset d n = MultiIndex.degreeLeFinset d n := rfl

/-- Membership in `monomialExponentFinset d n` is equivalent to $|\boldsymbol{a}| \le n$. -/
@[simp]
theorem mem_monomialExponentFinset_iff {d n : ℕ} {a : MultiIndex d} :
    a ∈ monomialExponentFinset d n ↔ a.degree ≤ n :=
  MultiIndex.mem_degreeLeFinset_iff

/-- Cardinality of `monomialExponentFinset d n` is $\binom{n + d}{d}$. -/
@[simp]
theorem card_monomialExponentFinset (d n : ℕ) :
    (monomialExponentFinset d n).card = Nat.choose (n + d) d :=
  MultiIndex.card_degreeLeFinset_eq_choose d n

/-- The finite set of $d$-dimensional multi-indices $\boldsymbol{a} \in \mathbb{N}_0^d$ with total
degree $|\boldsymbol{a}| = k$. -/
def exactDegreeExponentFinset (d k : ℕ) : Finset (MultiIndex d) :=
  (monomialExponentFinset d k).filter fun a ↦ a.degree = k

/-- Defining formula for `exactDegreeExponentFinset`. -/
theorem exactDegreeExponentFinset_def (d k : ℕ) :
    exactDegreeExponentFinset d k =
      (monomialExponentFinset d k).filter fun a ↦ a.degree = k := rfl

/-- Membership in `exactDegreeExponentFinset d k` is equivalent to $|\boldsymbol{a}| = k$. -/
@[simp]
theorem mem_exactDegreeExponentFinset_iff {d k : ℕ} {a : MultiIndex d} :
    a ∈ exactDegreeExponentFinset d k ↔ a.degree = k := by
  rw [exactDegreeExponentFinset_def, mem_filter, mem_monomialExponentFinset_iff]
  exact ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩

/-- Hockey-stick binomial identity: for all $r \le m$,
$\sum_{i=r}^{m} \binom{i}{r} = \binom{m + 1}{r + 1}$. -/
theorem hockey_stick_Icc (r m : ℕ) (hrm : r ≤ m) :
    ∑ i ∈ Finset.Icc r m, Nat.choose i r = Nat.choose (m + 1) (r + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrm
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hle : r ≤ r + k + 1 := by omega
    rw [← Nat.add_assoc r k 1, Finset.sum_Icc_succ_top hle, ih (by omega),
      add_comm (Nat.choose (r + k + 1) (r + 1)),
      ← Nat.choose_succ_succ (r + k + 1) r]

private lemma sum_range_choose_add_eq (m n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (k + m) m = Nat.choose (n + m + 1) (m + 1) := by
  have hreindex : ∑ k ∈ Finset.range (n + 1), Nat.choose (k + m) m =
      ∑ i ∈ Finset.Icc m (n + m), Nat.choose i m := by
    refine Finset.sum_nbij (fun k ↦ k + m) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro a _ b _ hab
      dsimp only at hab
      omega
    · intro i hi
      have hi' := Finset.mem_Icc.mp (Finset.mem_coe.mp hi)
      refine ⟨i - m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro _ _
      rfl
  rw [hreindex, hockey_stick_Icc m (n + m) (Nat.le_add_left m n)]

/-- For $d \ge 1$, the number of multi-indices in $\mathbb{N}_0^d$ of exact total degree $k$ is
$\binom{k + d - 1}{d - 1}$ (stars-and-bars slice count). -/
theorem card_exactDegreeExponentFinset (d k : ℕ) (hd : 1 ≤ d) :
    (exactDegreeExponentFinset d k).card = Nat.choose (k + d - 1) (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  induction m generalizing k with
  | zero =>
    have hsingleton : exactDegreeExponentFinset 1 k = {fun _ : Fin 1 ↦ k} := by
      ext a
      simp only [mem_exactDegreeExponentFinset_iff, MultiIndex.degree_def, Fin.sum_univ_one,
        mem_singleton]
      exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by simp [h]⟩
    rw [hsingleton]
    simp
  | succ m ih =>
    let liftSlice (t : ℕ) : Finset (MultiIndex (m + 2)) :=
      (exactDegreeExponentFinset (m + 1) (k - t)).image
        (fun b : MultiIndex (m + 1) ↦ (Fin.snoc b t : MultiIndex (m + 2)))
    have hpart : exactDegreeExponentFinset (m + 2) k =
        (Finset.range (k + 1)).biUnion liftSlice := by
      ext a
      simp only [liftSlice, mem_exactDegreeExponentFinset_iff, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_image]
      constructor
      · intro hdeg
        refine ⟨a (Fin.last (m + 1)), ?_, Fin.init a, ?_, ?_⟩
        · have hle : a (Fin.last (m + 1)) ≤ a.degree := MultiIndex.apply_le_degree a _
          omega
        · rw [MultiIndex.degree_def, Fin.sum_univ_castSucc] at hdeg
          rw [MultiIndex.degree_def]
          simp only [Fin.init]
          omega
        · ext i
          cases i using Fin.lastCases with
          | last => simp
          | cast i => simp [Fin.init]
      · rintro ⟨t, _, b, hb, rfl⟩
        rw [MultiIndex.degree_def, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [MultiIndex.degree_def] at hb
        omega
    rw [hpart, Finset.card_biUnion]
    · have hterm : ∀ t ∈ Finset.range (k + 1), (liftSlice t).card = Nat.choose (k - t + m) m := by
        intro t _
        rw [Finset.card_image_of_injective, ih (k - t) (by omega)]
        · simp
        · intro b₁ b₂ h
          ext i
          simpa using congr_fun h i.castSucc
      rw [Finset.sum_congr rfl hterm]
      have hrev : ∑ t ∈ Finset.range (k + 1), Nat.choose (k - t + m) m =
          ∑ r ∈ Finset.range (k + 1), Nat.choose (r + m) m := by
        refine Finset.sum_nbij (fun t ↦ k - t) ?_ ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_range] at ht ⊢
          omega
        · intro a ha b hb hab
          have ha' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
          have hb' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
          dsimp only at hab
          omega
        · intro r hr
          have hr' := Finset.mem_range.mp (Finset.mem_coe.mp hr)
          refine ⟨k - r, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro _ _
          rfl
      rw [hrev, sum_range_choose_add_eq m k]
      congr 1
    · intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha₁ ha₂
      rcases Finset.mem_image.mp ha₁ with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp ha₂ with ⟨b₂, _, heq⟩
      have hlast := congr_fun heq (Fin.last (m + 1))
      simp at hlast
      exact hne hlast.symm

/-- Summing the exact-degree slice counts $\binom{k + d - 1}{d - 1}$ over $k = 0, \dots, n$ via
the hockey-stick identity yields $\binom{n + d}{d}$ for every $d \ge 1$. -/
theorem sum_card_exactDegreeExponentFinset (d n : ℕ) (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range (n + 1), (exactDegreeExponentFinset d k).card = Nat.choose (n + d) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hslice : ∀ k ∈ Finset.range (n + 1),
      (exactDegreeExponentFinset (m + 1) k).card = Nat.choose (k + m) m := fun k _ ↦ by
    rw [card_exactDegreeExponentFinset (m + 1) k (by omega)]
    simp
  rw [Finset.sum_congr rfl hslice, sum_range_choose_add_eq m n]
  congr 1

/-- The $R$-submodule of multivariate polynomials in $d$ variables of total degree at most $n$,
spanned by the monomials $x^{\boldsymbol{a}}$ with $|\boldsymbol{a}| \le n$. -/
noncomputable def totalDegreeSubmodule (d n : ℕ) (R : Type*) [CommSemiring R] :
    Submodule R (MvPolynomial (Fin d) R) :=
  Submodule.span R
    ((fun a ↦ (MvPolynomial.monomial (MultiIndex.equivFinsupp a) (1 : R))) ''
      (monomialExponentFinset d n : Set (MultiIndex d)))

/-- Every monomial $x^{\boldsymbol{a}}$ with $|\boldsymbol{a}| \le n$ lies in
`totalDegreeSubmodule d n R`. -/
theorem monomial_mem_totalDegreeSubmodule {d n : ℕ} {R : Type*} [CommSemiring R]
    {a : MultiIndex d} (ha : a.degree ≤ n) :
    MvPolynomial.monomial (MultiIndex.equivFinsupp a) (1 : R) ∈ totalDegreeSubmodule d n R :=
  Submodule.subset_span ⟨a, Finset.mem_coe.mpr (mem_monomialExponentFinset_iff.mpr ha), rfl⟩

end PolynomialSpace

section MonomialOrdering

/-- Direct lexicographic strict order on $d$-dimensional exponent tuples $(a_0, \dots, a_{d-1})$,
comparing from the first coordinate ($0$) to the last ($d - 1$). -/
def directLexLt {d : ℕ} (a b : MultiIndex d) : Prop :=
  toLex a < toLex b

/-- Inverse lexicographic strict order on $d$-dimensional exponent tuples $(a_0, \dots, a_{d-1})$,
comparing from the last coordinate ($d - 1$) down to the first ($0$). -/
def invLexLt {d : ℕ} (a b : MultiIndex d) : Prop :=
  toColex a < toColex b

/-- Inverse lexicographic order on $(a_0, \dots, a_{d-1})$ is equivalent to direct lexicographic
order on the reversed tuple $(a_{d-1}, \dots, a_0)$ via `Fin.revPerm`. -/
theorem invLexLt_iff_directLexLt_rev {d : ℕ} (a b : MultiIndex d) :
    invLexLt a b ↔ directLexLt (a ∘ Fin.revPerm) (b ∘ Fin.revPerm) := by
  rw [invLexLt, directLexLt, MultiIndex.toColex_lt_toColex_iff]
  change (∃ k : Fin d, (∀ j : Fin d, k < j → a j = b j) ∧ a k < b k) ↔
    ∃ i : Fin d, (∀ j : Fin d, j < i → a (Fin.revPerm j) = b (Fin.revPerm j)) ∧
      a (Fin.revPerm i) < b (Fin.revPerm i)
  constructor
  · rintro ⟨k, hgt, hlt⟩
    refine ⟨Fin.revPerm k, ?_, ?_⟩
    · intro j hj
      have hkj : k < Fin.revPerm j := by
        simpa [Fin.revPerm] using Fin.rev_lt_rev.mpr hj
      exact hgt (Fin.revPerm j) hkj
    · simpa [Fin.revPerm] using hlt
  · rintro ⟨i, hlt_prev, hlt⟩
    refine ⟨Fin.revPerm i, ?_, hlt⟩
    intro j hj
    have hji : Fin.revPerm j < i := by
      have : Fin.rev j < Fin.rev (Fin.rev i) := Fin.rev_lt_rev.mpr hj
      simpa [Fin.revPerm] using this
    have heq := hlt_prev (Fin.revPerm j) hji
    simpa [Fin.revPerm] using heq

/-- The $1$-based global column index $j \in \{1, \dots, \binom{n + d}{d}\}$ mapped to its
multi-index $\boldsymbol{a}(j) \in \mathbb{N}_0^d$ in the inverse lexicographic total-degree
ordering (defaulting to $0$ outside $1 \le j \le \binom{n + d}{d}$). -/
noncomputable def invLexMultiIndex (d n j : ℕ) : MultiIndex d :=
  if h : 1 ≤ j ∧ j ≤ Nat.choose (n + d) d then
    (MultiIndex.colexUnrank d n ⟨j - 1, by omega⟩).1
  else
    0

/-- Defining formula for `invLexMultiIndex` on valid $1$-based indices
$1 \le j \le \binom{n + d}{d}$. -/
theorem invLexMultiIndex_of_mem {d n j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ Nat.choose (n + d) d) :
    invLexMultiIndex d n j = (MultiIndex.colexUnrank d n ⟨j - 1, by omega⟩).1 := by
  simp [invLexMultiIndex, h1, h2]

/-- Every valid $1$-based index $1 \le j \le \binom{n + d}{d}$ maps under `invLexMultiIndex` to a
multi-index of total degree at most $n$. -/
theorem degree_invLexMultiIndex_le {d n j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ Nat.choose (n + d) d) :
    (invLexMultiIndex d n j).degree ≤ n := by
  rw [invLexMultiIndex_of_mem h1 h2]
  exact MultiIndex.mem_degreeLeFinset_iff.mp (MultiIndex.colexUnrank d n ⟨j - 1, by omega⟩).2

/-- Strict monotonicity of `invLexMultiIndex` with respect to `invLexLt`: for
$1 \le j_1 < j_2 \le \binom{n + d}{d}$, $\boldsymbol{a}(j_1) <_{\mathrm{invLex}}
\boldsymbol{a}(j_2)$. -/
theorem invLexMultiIndex_strictMono {d n j₁ j₂ : ℕ} (h1 : 1 ≤ j₁) (hlt : j₁ < j₂)
    (h2 : j₂ ≤ Nat.choose (n + d) d) :
    invLexLt (invLexMultiIndex d n j₁) (invLexMultiIndex d n j₂) := by
  rw [invLexMultiIndex_of_mem h1 (hlt.le.trans h2), invLexMultiIndex_of_mem (by omega) h2,
    invLexLt, ← MultiIndex.colexRank_lt_colexRank_iff, MultiIndex.colexRank_colexUnrank,
    MultiIndex.colexRank_colexUnrank, Fin.mk_lt_mk]
  omega

/-- The level-$i$ block of $1$-based column indices $j \in \{1, \dots, \binom{n + d}{d}\}$ whose
later coordinates $(a_i, \dots, a_{d-1})$ match a fixed suffix $c : \mathrm{Fin}\,(d - i) \to
\mathbb{N}$. -/
noncomputable def levelBlock (d n i : ℕ) (hi : i ≤ d) (c : Fin (d - i) → ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.choose (n + d) d)).filter fun j ↦
    ∀ k : Fin (d - i), invLexMultiIndex d n j ⟨i + k.val, by omega⟩ = c k

/-- Example (`d = 2`, `n = 2`): the $6$ multi-indices of total degree $\le 2$ in inverse
lexicographic order are $(0,0), (1,0), (2,0), (0,1), (1,1), (0,2)$. -/
theorem invLexMultiIndex_two_two_list :
    (List.range 6).map (fun idx ↦ invLexMultiIndex 2 2 (idx + 1)) =
      [![0, 0], ![1, 0], ![2, 0], ![0, 1], ![1, 1], ![0, 2]] := by
  have hchoose : Nat.choose (2 + 2) 2 = 6 := by decide
  let tbl : List (MultiIndex 2) := [![0, 0], ![1, 0], ![2, 0], ![0, 1], ![1, 1], ![0, 2]]
  have hcol (k : Fin 6) :
      (MultiIndex.colexUnrank 2 2 ⟨k.val, k.isLt.trans_eq hchoose.symm⟩).1 = tbl[k.val] := by
    have hlt : ∀ a b : Fin 6, a < b → toColex tbl[a.val] < toColex tbl[b.val] := by
      intro a b hab
      rw [← MultiIndex.colexLtBool_eq_true_iff]
      revert a b hab
      decide
    have hmem : ∀ a : Fin 6, tbl[a.val] ∈ MultiIndex.degreeLeFinset 2 2 := by
      intro a
      rw [MultiIndex.mem_degreeLeFinset_iff]
      revert a
      decide
    let f : Fin 6 → MultiIndex.DegreeLeIndex 2 2 := fun a ↦ ⟨tbl[a.val], hmem a⟩
    have hf_strict : StrictMono (fun a : Fin 6 ↦ MultiIndex.colexRank (f a)) := fun a b hab ↦
      MultiIndex.colexRank_lt_colexRank_iff.mpr (hlt a b hab)
    have hval : ∀ a : Fin 6, (MultiIndex.colexRank (f a)).val = a.val := by
      have h0 : 0 ≤ (MultiIndex.colexRank (f 0)).val := Nat.zero_le _
      have h5 : (MultiIndex.colexRank (f 5)).val < 6 :=
        (MultiIndex.colexRank (f 5)).isLt.trans_eq hchoose
      have h01 : (MultiIndex.colexRank (f 0)).val < (MultiIndex.colexRank (f 1)).val :=
        hf_strict (by decide : (0 : Fin 6) < 1)
      have h12 : (MultiIndex.colexRank (f 1)).val < (MultiIndex.colexRank (f 2)).val :=
        hf_strict (by decide : (1 : Fin 6) < 2)
      have h23 : (MultiIndex.colexRank (f 2)).val < (MultiIndex.colexRank (f 3)).val :=
        hf_strict (by decide : (2 : Fin 6) < 3)
      have h34 : (MultiIndex.colexRank (f 3)).val < (MultiIndex.colexRank (f 4)).val :=
        hf_strict (by decide : (3 : Fin 6) < 4)
      have h45 : (MultiIndex.colexRank (f 4)).val < (MultiIndex.colexRank (f 5)).val :=
        hf_strict (by decide : (4 : Fin 6) < 5)
      intro a
      fin_cases a
      · change (MultiIndex.colexRank (f 0)).val = 0; omega
      · change (MultiIndex.colexRank (f 1)).val = 1; omega
      · change (MultiIndex.colexRank (f 2)).val = 2; omega
      · change (MultiIndex.colexRank (f 3)).val = 3; omega
      · change (MultiIndex.colexRank (f 4)).val = 4; omega
      · change (MultiIndex.colexRank (f 5)).val = 5; omega
    have hrk : MultiIndex.colexRank (f k) = ⟨k.val, k.isLt.trans_eq hchoose.symm⟩ :=
      Fin.ext (hval k)
    have hun := congrArg (fun x ↦ (MultiIndex.colexUnrank 2 2 x).1) hrk
    simpa [MultiIndex.colexUnrank_colexRank, f] using hun.symm
  refine List.ext_getElem (by simp) fun idx hidx1 hidx2 ↦ ?_
  simp only [List.length_map, List.length_range] at hidx1
  simp only [List.getElem_map, List.getElem_range]
  rw [invLexMultiIndex_of_mem (by omega) (by omega)]
  exact hcol ⟨idx, hidx1⟩

/-- Example (`d = 3`, `n = 2`): total monomial count is $\binom{2 + 3}{3} = 10$. -/
theorem card_monomialExponentFinset_three_two :
    (monomialExponentFinset 3 2).card = 10 := by
  rw [card_monomialExponentFinset]
  decide

/-- Example (`d = 3`, `n = 3`): total monomial count is $\binom{3 + 3}{3} = 20$. -/
theorem card_monomialExponentFinset_three_three :
    (monomialExponentFinset 3 3).card = 20 := by
  rw [card_monomialExponentFinset]
  decide

/-- Example (`d = 4`, `n = 2`): total monomial count is $\binom{2 + 4}{4} = 15$. -/
theorem card_monomialExponentFinset_four_two :
    (monomialExponentFinset 4 2).card = 15 := by
  rw [card_monomialExponentFinset]
  decide

/-- Example (`d = 3`, `n = 3`, level-$2$ block with last exponent $c = 1$): the level-$2$ block
has cardinality $\binom{2 + 2}{2} = 6$. -/
theorem card_levelBlock_three_three_one :
    (levelBlock 3 3 2 (by omega) ![1]).card = 6 := by
  have hchoose : Nat.choose (3 + 3) 3 = 20 := by decide
  have hbij : (levelBlock 3 3 2 (by omega) ![1]).card =
      ((monomialExponentFinset 3 3).filter fun a ↦ a 2 = 1).card := by
    refine Finset.card_nbij (fun j ↦ invLexMultiIndex 3 3 j) ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      have hj_icc := Finset.mem_Icc.mp hj'.1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_monomialExponentFinset_iff.mpr
        (degree_invLexMultiIndex_le hj_icc.1 hj_icc.2), ?_⟩)
      simpa using hj'.2 ⟨0, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁' := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).1
      have hj₂' := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).1
      dsimp only at heq
      rw [invLexMultiIndex_of_mem hj₁'.1 hj₁'.2,
        invLexMultiIndex_of_mem hj₂'.1 hj₂'.2] at heq
      have hsub : MultiIndex.colexUnrank 3 3 ⟨j₁ - 1, by omega⟩ =
          MultiIndex.colexUnrank 3 3 ⟨j₂ - 1, by omega⟩ := Subtype.ext heq
      have hinj := (MultiIndex.colexRankEquiv 3 3).symm.injective hsub
      have hval := congrArg Fin.val hinj
      dsimp only at hval
      omega
    · intro a ha
      have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      have hdeg := mem_monomialExponentFinset_iff.mp ha'.1
      let idx : MultiIndex.DegreeLeIndex 3 3 := ⟨a, MultiIndex.mem_degreeLeFinset_iff.mpr hdeg⟩
      let rk := MultiIndex.colexRank idx
      refine ⟨rk.val + 1, ?_, ?_⟩
      · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩)
        · have := rk.isLt
          omega
        · intro k
          fin_cases k
          have hrk_lt : rk.val < Nat.choose (3 + 3) 3 := rk.isLt
          rw [invLexMultiIndex_of_mem (by omega) (by omega)]
          have hfin : (⟨rk.val + 1 - 1, by omega⟩ : Fin (Nat.choose (3 + 3) 3)) = rk := by
            ext
            simp
          rw [hfin, MultiIndex.colexUnrank_colexRank]
          exact ha'.2
      · dsimp only
        have hrk_lt : rk.val < Nat.choose (3 + 3) 3 := rk.isLt
        rw [invLexMultiIndex_of_mem (by omega) (by omega)]
        have hfin : (⟨rk.val + 1 - 1, by omega⟩ : Fin (Nat.choose (3 + 3) 3)) = rk := by
          ext
          simp
        rw [hfin, MultiIndex.colexUnrank_colexRank]
  rw [hbij]
  have himg : ((monomialExponentFinset 3 3).filter fun a ↦ a 2 = 1) =
      (monomialExponentFinset 2 2).image (fun b : MultiIndex 2 ↦ ![b 0, b 1, 1]) := by
    ext a
    simp only [mem_filter, mem_monomialExponentFinset_iff, mem_image, MultiIndex.degree_def,
      Fin.sum_univ_three, Fin.sum_univ_two]
    constructor
    · rintro ⟨hdeg, ha2⟩
      refine ⟨![a 0, a 1], ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · ext i
        fin_cases i <;> simp [ha2]
    · rintro ⟨b, hb, rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      exact ⟨by omega, trivial⟩
  rw [himg, Finset.card_image_of_injective, card_monomialExponentFinset]
  · decide
  · intro b₁ b₂ h
    ext i
    fin_cases i
    · simpa using congr_fun h 0
    · simpa using congr_fun h 1

end MonomialOrdering

section VandermondeMatrices

/-- The univariate Vandermonde matrix $V_v \in R^{r \times (n + 1)}$ with entries
$(V_v)_{i, t} = v_i^t$ for $0$-based column $t \in \mathrm{Fin}\,(n + 1)$, defined via
`Matrix.rectVandermonde v 1 (n + 1)`. -/
def univVandermonde {r : ℕ} {R : Type*} [CommRing R] (n : ℕ) (v : Fin r → R) :
    Matrix (Fin r) (Fin (n + 1)) R :=
  Matrix.rectVandermonde v 1 (n + 1)

/-- Entry evaluation of `univVandermonde` at $0$-based column $t \in \mathrm{Fin}\,(n + 1)$. -/
@[simp]
theorem univVandermonde_apply {r : ℕ} {R : Type*} [CommRing R] (n : ℕ) (v : Fin r → R)
    (i : Fin r) (t : Fin (n + 1)) :
    univVandermonde n v i t = v i ^ (t : ℕ) := by
  simp [univVandermonde, Matrix.rectVandermonde_apply]

/-- Entry evaluation of `univVandermonde` at $1$-based column $1 \le j \le n + 1$:
$(V_v)_{i, j} = v_i^{j - 1}$. -/
theorem univVandermonde_apply_oneBased {r : ℕ} {R : Type*} [CommRing R] (n : ℕ) (v : Fin r → R)
    (i : Fin r) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    univVandermonde n v i ⟨j - 1, by omega⟩ = v i ^ (j - 1) := by
  simp

/-- The multivariate Vandermonde matrix $V^{(d)} \in R^{r \times \binom{n + d}{d}}$ for data
points $\boldsymbol{x}_i = (x_{i,0}, \dots, x_{i,d-1})$ in the inverse lexicographic total-degree
column ordering: $(V^{(d)})_{i, \mathrm{col}} = \prod_{k=0}^{d-1} x_{i,k}^{a_k(\mathrm{col})}$. -/
noncomputable def mvVandermonde {r d : ℕ} {R : Type*} [CommRing R] (n : ℕ)
    (X : Fin r → Fin d → R) : Matrix (Fin r) (Fin (Nat.choose (n + d) d)) R :=
  Matrix.of fun i col ↦ MultiIndex.monomial (X i) (MultiIndex.colexUnrank d n col).1

/-- Entry evaluation of `mvVandermonde` at $0$-based column `col`. -/
@[simp]
theorem mvVandermonde_apply {r d : ℕ} {R : Type*} [CommRing R] (n : ℕ)
    (X : Fin r → Fin d → R) (i : Fin r) (col : Fin (Nat.choose (n + d) d)) :
    mvVandermonde n X i col =
      ∏ k : Fin d, X i k ^ ((MultiIndex.colexUnrank d n col).1 k) := rfl

/-- Entry evaluation of `mvVandermonde` at $1$-based column $1 \le j \le \binom{n + d}{d}$. -/
theorem mvVandermonde_apply_oneBased {r d : ℕ} {R : Type*} [CommRing R] (n : ℕ)
    (X : Fin r → Fin d → R) (i : Fin r) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (n + d) d) :
    mvVandermonde n X i ⟨j - 1, by omega⟩ =
      ∏ k : Fin d, X i k ^ (invLexMultiIndex d n j k) := by
  rw [mvVandermonde_apply, invLexMultiIndex_of_mem hj1 hj2]

end VandermondeMatrices

section BlockCountingDef

/-- The block-counting function $f(N, s, q) := \binom{N + s}{s} - \binom{N + s - q}{s}$, counting
monomials in $s$ variables of total degree at most $N$ whose last-variable exponent is strictly
less than $q$. -/
def blockCount (N s q : ℕ) : ℕ :=
  Nat.choose (N + s) s - Nat.choose (N + s - q) s

/-- Defining formula for `blockCount`. -/
theorem blockCount_def (N s q : ℕ) :
    blockCount N s q = Nat.choose (N + s) s - Nat.choose (N + s - q) s := rfl

/-- At $q = 0$, $f(N, s, 0) = 0$. -/
@[simp]
theorem blockCount_zero (N s : ℕ) : blockCount N s 0 = 0 := by
  simp [blockCount]

/-- At $q = N + 1$ with $s \ge 1$, $f(N, s, N + 1) = \binom{N + s}{s}$. -/
@[simp]
theorem blockCount_succ_self (N s : ℕ) (hs : 1 ≤ s) :
    blockCount N s (N + 1) = Nat.choose (N + s) s := by
  have hlt : N + s - (N + 1) < s := by omega
  simp [blockCount, Nat.choose_eq_zero_of_lt hlt]

/-- Successive difference identity: for $s \ge 1$ and $q \le N$,
$f(N, s, q + 1) - f(N, s, q) = \binom{N - q + s - 1}{s - 1}$. -/
theorem blockCount_succ_sub (N s q : ℕ) (hs : 1 ≤ s) (hq : q ≤ N) :
    blockCount N s (q + 1) - blockCount N s q = Nat.choose (N - q + s - 1) (s - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hle1 : Nat.choose (N + (m + 1) - q) (m + 1) ≤ Nat.choose (N + (m + 1)) (m + 1) :=
    Nat.choose_le_choose (m + 1) (by omega)
  have hsplit : N + (m + 1) - q = (N - q + m) + 1 := by omega
  have hsplit2 : N + (m + 1) - (q + 1) = N - q + m := by omega
  have hpascal : Nat.choose (N + (m + 1) - q) (m + 1) =
      Nat.choose (N - q + m) m + Nat.choose (N - q + m) (m + 1) := by
    rw [hsplit]
    exact Nat.choose_succ_succ (N - q + m) m
  have hle2 : Nat.choose (N - q + m) (m + 1) ≤ Nat.choose (N + (m + 1) - q) (m + 1) := by
    omega
  have hsub1 : N - q + (m + 1) - 1 = N - q + m := by omega
  have hsub2 : m + 1 - 1 = m := by omega
  rw [blockCount_def, blockCount_def, hsplit2, hsub1, hsub2]
  change (Nat.choose (N + (m + 1)) (m + 1) - Nat.choose (N - q + m) (m + 1)) -
      (Nat.choose (N + (m + 1)) (m + 1) - Nat.choose (N + (m + 1) - q) (m + 1)) =
    Nat.choose (N - q + m) m
  omega

/-- Monotonicity of `q ↦ blockCount N s q`: for $q_1 \le q_2$,
$f(N, s, q_1) \le f(N, s, q_2)$. -/
theorem blockCount_mono {N s q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    blockCount N s q₁ ≤ blockCount N s q₂ := by
  have hle : Nat.choose (N + s - q₂) s ≤ Nat.choose (N + s - q₁) s :=
    Nat.choose_le_choose s (by omega)
  simp only [blockCount_def]
  omega

/-- Strict monotonicity of `q ↦ blockCount N s q` on $\{0, \dots, N + 1\}$ for $s \ge 1$. -/
theorem blockCount_strictMonoOn (N s : ℕ) (hs : 1 ≤ s) :
    StrictMonoOn (blockCount N s) {q : ℕ | q ≤ N + 1} := by
  intro q₁ _ q₂ hq₂ hlt
  have hq₂' : q₂ ≤ N + 1 := hq₂
  have hstep : blockCount N s q₁ < blockCount N s (q₁ + 1) := by
    have hdiff := blockCount_succ_sub N s q₁ hs (by omega)
    have hpos : 0 < Nat.choose (N - q₁ + s - 1) (s - 1) :=
      Nat.choose_pos (by omega)
    have hle : blockCount N s q₁ ≤ blockCount N s (q₁ + 1) :=
      blockCount_mono (Nat.le_succ q₁)
    omega
  exact hstep.trans_le (blockCount_mono (Nat.succ_le_of_lt hlt))

/-- Cumulative slice-sum formula: for $s \ge 1$ and $q \le N + 1$,
$\sum_{t=0}^{q-1} \binom{N - t + s - 1}{s - 1} = f(N, s, q)$. -/
theorem sum_choose_eq_blockCount (N s q : ℕ) (hs : 1 ≤ s) (hq : q ≤ N + 1) :
    ∑ t ∈ Finset.range q, Nat.choose (N - t + s - 1) (s - 1) = blockCount N s q := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hdiff := blockCount_succ_sub N s q hs (by omega)
    have hle : blockCount N s q ≤ blockCount N s (q + 1) := blockCount_mono (Nat.le_succ q)
    omega

end BlockCountingDef

end Papers.arxiv_2610_03775
