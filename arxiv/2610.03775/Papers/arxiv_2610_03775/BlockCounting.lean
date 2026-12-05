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

public import Papers.arxiv_2610_03775.Defs

/-!
# Block-Interval Partition, Local Indices, and Colexicographical Decomposition

This module formalizes Proposition , Corollary , and
Remark  of Section 3 of
*Multi-Index Recovery for Total-Degree Multivariate Vandermonde Matrices* (`arXiv:2610.03775v1`),
together with the colexicographical block-decomposition theorem relating `invLexMultiIndex` in
$d + 1$ variables to `blockCount` and `invLexMultiIndex` in $d$ variables:

1. **Block-interval existence and uniqueness**: for $s \ge 1$ and $1 \le j \le \binom{N + s}{s}$,
   there exists a unique $q \in \{0, \dots, N\}$ such that $f(N, s, q) < j \le f(N, s, q + 1)$,
   computed constructively by `findBlock N s j`.
2. **Local block-index bounds**: the reduced local index $j' = j - f(N, s, q)$ satisfies
   $1 \le j' \le \binom{N - q + s - 1}{s - 1}$.
3. **Colexicographical block decomposition**: for $d \ge 1$ and
   $1 \le j \le \binom{N + d + 1}{d + 1}$, with $q = \mathrm{findBlock}(N, d + 1, j)$ and
   $j' = j - f(N, d + 1, q)$, the $j$-th multi-index in $\mathcal{M}_{N, d + 1}$ decomposes as
   $\boldsymbol{a}(j) = (\boldsymbol{a}_{d, N - q}(j'), q)$ via `Fin.snoc`.

## Main declarations

- `Papers.arxiv_2610_03775.existsUnique_blockIndex`: existence and uniqueness of the block index
  $q \in \{0, \dots, N\}$ with $f(N, s, q) < j \le f(N, s, q + 1)$.
- `Papers.arxiv_2610_03775.findBlock`, `Papers.arxiv_2610_03775.findBlock_spec`,
  `Papers.arxiv_2610_03775.findBlock_unique`: computable block-index lookup and specification.
- `Papers.arxiv_2610_03775.localIndex_bounds`: bounds $1 \le j' \le \binom{N - q + s - 1}{s - 1}$
  for the reduced local index $j' = j - f(N, s, q)$.
- `Papers.arxiv_2610_03775.invLexMultiIndex_succ_eq_snoc`,
  `Papers.arxiv_2610_03775.invLexMultiIndex_succ_decompose`: block decomposition of the inverse
  lexicographic multi-index map across dimensions $d$ and $d + 1$.

## Source correspondence

- `vandermonde_article.tex` (`arXiv:2610.03775v1`):
  - ,  (lines 262–280): `existsUnique_blockIndex`,
    `findBlock`, `findBlock_spec`, `findBlock_unique`.
  -  (lines 282–301): `localIndex_bounds`.
  -  (lines 303–311): `invLexMultiIndex_succ_eq_snoc`,
    `invLexMultiIndex_succ_decompose`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2610_03775

section BlockPartition

private lemma exists_blockIndex_le_prefix (N s j k : ℕ) (hj1 : 1 ≤ j)
    (hjk : j ≤ blockCount N s k) :
    ∃ q < k, blockCount N s q < j ∧ j ≤ blockCount N s (q + 1) := by
  induction k with
  | zero =>
    rw [blockCount_zero] at hjk
    omega
  | succ k ih =>
    by_cases hle : j ≤ blockCount N s k
    · rcases ih hle with ⟨q, hqk, hq1, hq2⟩
      exact ⟨q, Nat.lt_succ_of_lt hqk, hq1, hq2⟩
    · exact ⟨k, Nat.lt_succ_self k, by omega, hjk⟩

/-- Proposition: for $s \ge 1$ and
$1 \le j \le \binom{N + s}{s}$, there is a unique $q \in \{0, \dots, N\}$ satisfying
$f(N, s, q) < j \le f(N, s, q + 1)$. -/
theorem existsUnique_blockIndex (N s j : ℕ) (hs : 1 ≤ s) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (N + s) s) :
    ∃! q : ℕ, q ≤ N ∧ blockCount N s q < j ∧ j ≤ blockCount N s (q + 1) := by
  have htop : j ≤ blockCount N s (N + 1) := by
    rwa [blockCount_succ_self N s hs]
  rcases exists_blockIndex_le_prefix N s j (N + 1) hj1 htop with ⟨q, hq_lt, hq1, hq2⟩
  refine ⟨q, ⟨by omega, hq1, hq2⟩, ?_⟩
  rintro q' ⟨_, hq'1, hq'2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : blockCount N s (q' + 1) ≤ blockCount N s q :=
      blockCount_mono (Nat.succ_le_of_lt hlt)
    omega
  · have hmono : blockCount N s (q + 1) ≤ blockCount N s q' :=
      blockCount_mono (Nat.succ_le_of_lt hgt)
    omega

private def findBlockPrefix (N s j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if blockCount N s (k + 1) < j then k + 1 else findBlockPrefix N s j k

private lemma findBlockPrefix_spec (N s j k : ℕ) (hj1 : 1 ≤ j)
    (hjk : j ≤ blockCount N s (k + 1)) :
    findBlockPrefix N s j k ≤ k ∧
      blockCount N s (findBlockPrefix N s j k) < j ∧
      j ≤ blockCount N s (findBlockPrefix N s j k + 1) := by
  induction k with
  | zero =>
    simp only [findBlockPrefix, Nat.zero_le, true_and]
    rw [blockCount_zero]
    exact ⟨hj1, hjk⟩
  | succ k ih =>
    simp only [findBlockPrefix]
    split_ifs with hlt
    · exact ⟨le_rfl, hlt, hjk⟩
    · have hle : j ≤ blockCount N s (k + 1) := by omega
      rcases ih hle with ⟨hk1, hk2, hk3⟩
      exact ⟨Nat.le_succ_of_le hk1, hk2, hk3⟩

/-- Computable block-index finder returning the unique $q \in \{0, \dots, N\}$ satisfying
$f(N, s, q) < j \le f(N, s, q + 1)$. -/
def findBlock (N s j : ℕ) : ℕ :=
  findBlockPrefix N s j N

/-- Specification of `findBlock`: for $s \ge 1$ and $1 \le j \le \binom{N + s}{s}$,
`q = findBlock N s j` satisfies $q \le N$ and $f(N, s, q) < j \le f(N, s, q + 1)$. -/
theorem findBlock_spec (N s j : ℕ) (hs : 1 ≤ s) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (N + s) s) :
    findBlock N s j ≤ N ∧
      blockCount N s (findBlock N s j) < j ∧
      j ≤ blockCount N s (findBlock N s j + 1) := by
  have htop : j ≤ blockCount N s (N + 1) := by
    rwa [blockCount_succ_self N s hs]
  exact findBlockPrefix_spec N s j N hj1 htop

/-- Uniqueness characterization for `findBlock`: any $q \le N$ with
$f(N, s, q) < j \le f(N, s, q + 1)$ equals `findBlock N s j`. -/
theorem findBlock_unique {N s j q : ℕ} (hs : 1 ≤ s) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (N + s) s) (hq : q ≤ N)
    (hlo : blockCount N s q < j) (hhi : j ≤ blockCount N s (q + 1)) :
    findBlock N s j = q := by
  rcases existsUnique_blockIndex N s j hs hj1 hj2 with ⟨q₀, _, huniq⟩
  have h1 : findBlock N s j = q₀ := huniq _ (findBlock_spec N s j hs hj1 hj2)
  have h2 : q = q₀ := huniq q ⟨hq, hlo, hhi⟩
  exact h1.trans h2.symm

/-- Corollary: for $s \ge 1$ and $1 \le j \le \binom{N + s}{s}$, setting
$q = \mathrm{findBlock}(N, s, j)$ and $j' = j - f(N, s, q)$, we have
$1 \le j' \le \binom{N - q + s - 1}{s - 1}$. -/
theorem localIndex_bounds (N s j : ℕ) (hs : 1 ≤ s) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (N + s) s) :
    let q := findBlock N s j
    1 ≤ j - blockCount N s q ∧ j - blockCount N s q ≤ Nat.choose (N - q + s - 1) (s - 1) := by
  dsimp only
  obtain ⟨hqN, hlo, hhi⟩ := findBlock_spec N s j hs hj1 hj2
  have hdiff := blockCount_succ_sub N s (findBlock N s j) hs hqN
  have hmono : blockCount N s (findBlock N s j) ≤ blockCount N s (findBlock N s j + 1) :=
    blockCount_mono (Nat.le_succ _)
  omega

end BlockPartition

section ColexBlockDecomposition

private lemma snoc_mem_degreeLeFinset_iff {d N q : ℕ} {b : MultiIndex d} :
    (Fin.snoc b q : MultiIndex (d + 1)) ∈ MultiIndex.degreeLeFinset (d + 1) N ↔
      q ≤ N ∧ b ∈ MultiIndex.degreeLeFinset d (N - q) := by
  simp only [MultiIndex.mem_degreeLeFinset_iff, MultiIndex.degree_def, Fin.sum_univ_castSucc,
    Fin.snoc_last, Fin.snoc_castSucc]
  omega

private lemma snoc_injective_left {d q : ℕ} :
    Function.Injective (fun b : MultiIndex d ↦ (Fin.snoc b q : MultiIndex (d + 1))) := by
  intro b₁ b₂ h
  ext k
  simpa using congr_fun h k.castSucc

private lemma toColex_lt_snoc_iff {d q : ℕ} {β : MultiIndex (d + 1)} {b₀ : MultiIndex d} :
    toColex β < toColex (Fin.snoc b₀ q : MultiIndex (d + 1)) ↔
      β (Fin.last d) < q ∨
        (β (Fin.last d) = q ∧ toColex (Fin.init β) < toColex b₀) := by
  rw [MultiIndex.toColex_lt_toColex_iff]
  constructor
  · rintro ⟨k, hgt, hlt⟩
    cases k using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last] at hlt
      exact Or.inl hlt
    | cast k =>
      have hlast : β (Fin.last d) = q := by
        simpa only [Fin.snoc_last] using hgt (Fin.last d) (Fin.castSucc_lt_last k)
      refine Or.inr ⟨hlast, MultiIndex.toColex_lt_toColex_iff.mpr ⟨k, ?_, ?_⟩⟩
      · intro j hj
        have h := hgt j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
        simpa only [Fin.init, Fin.snoc_castSucc] using h
      · simpa only [Fin.init, Fin.snoc_castSucc] using hlt
  · rintro (hlt_last | ⟨hlast, hinit⟩)
    · refine ⟨Fin.last d, ?_, by simpa only [Fin.snoc_last] using hlt_last⟩
      intro j hj
      exact absurd hj (not_lt_of_ge (Fin.le_last j))
    · rcases MultiIndex.toColex_lt_toColex_iff.mp hinit with ⟨k, hgt, hlt⟩
      refine ⟨k.castSucc, ?_, by simpa only [Fin.init, Fin.snoc_castSucc] using hlt⟩
      intro j hj
      cases j using Fin.lastCases with
      | last =>
        simpa only [Fin.snoc_last] using hlast
      | cast j =>
        have h := hgt j (Fin.castSucc_lt_castSucc_iff.mp hj)
        simpa only [Fin.init, Fin.snoc_castSucc] using h

private lemma card_filter_last_lt_eq_blockCount (d N q : ℕ) (hq : q ≤ N) :
    ((MultiIndex.degreeLeFinset (d + 1) N).filter fun β ↦ β (Fin.last d) < q).card =
      blockCount N (d + 1) q := by
  have hpart : ((MultiIndex.degreeLeFinset (d + 1) N).filter fun β ↦ β (Fin.last d) < q) =
      (Finset.range q).biUnion fun t ↦
        (MultiIndex.degreeLeFinset d (N - t)).image
          (fun b : MultiIndex d ↦ (Fin.snoc b t : MultiIndex (d + 1))) := by
    ext β
    simp only [mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hβ, hlt⟩
      refine ⟨β (Fin.last d), hlt, Fin.init β, ?_, ?_⟩
      · exact (snoc_mem_degreeLeFinset_iff.mp (by
          have hrecon : (Fin.snoc (Fin.init β) (β (Fin.last d)) : MultiIndex (d + 1)) = β := by
            ext i
            cases i using Fin.lastCases with
            | last => simp
            | cast i => simp [Fin.init]
          rwa [hrecon])).2
      · ext i
        cases i using Fin.lastCases with
        | last => simp
        | cast i => simp [Fin.init]
    · rintro ⟨t, ht, b, hb, rfl⟩
      exact ⟨snoc_mem_degreeLeFinset_iff.mpr ⟨by omega, hb⟩, by simpa using ht⟩
  rw [hpart, Finset.card_biUnion]
  · have hterm : ∀ t ∈ Finset.range q,
        ((MultiIndex.degreeLeFinset d (N - t)).image
          (fun b : MultiIndex d ↦ (Fin.snoc b t : MultiIndex (d + 1)))).card =
        Nat.choose (N - t + (d + 1) - 1) (d + 1 - 1) := by
      intro t _
      rw [Finset.card_image_of_injective _ snoc_injective_left,
        MultiIndex.card_degreeLeFinset_eq_choose]
      congr 1
    rw [Finset.sum_congr rfl hterm, sum_choose_eq_blockCount N (d + 1) q (by omega) (by omega)]
  · intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro β hβ₁ hβ₂
    rcases Finset.mem_image.mp hβ₁ with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp hβ₂ with ⟨b₂, _, heq⟩
    have hlast := congr_fun heq (Fin.last d)
    simp at hlast
    exact hne hlast.symm

private lemma card_filter_last_eq_and_lt_eq_rank (d N q : ℕ) (hq : q ≤ N)
    (b₀ : MultiIndex.DegreeLeIndex d (N - q)) :
    ((MultiIndex.degreeLeFinset (d + 1) N).filter fun β ↦
        decide (β (Fin.last d) = q) && MultiIndex.colexLtBool (Fin.init β) b₀.1).card =
      (MultiIndex.colexRank b₀).val := by
  have himg : ((MultiIndex.degreeLeFinset (d + 1) N).filter fun β ↦
        decide (β (Fin.last d) = q) && MultiIndex.colexLtBool (Fin.init β) b₀.1) =
      ((MultiIndex.degreeLeFinset d (N - q)).filter fun b ↦
          MultiIndex.colexLtBool b b₀.1 = true).image
        (fun b : MultiIndex d ↦ (Fin.snoc b q : MultiIndex (d + 1))) := by
    ext β
    simp only [mem_filter, mem_image, Bool.and_eq_true, decide_eq_true_eq,
      MultiIndex.colexLtBool_eq_true_iff]
    constructor
    · rintro ⟨hβ, hlast, hlt⟩
      have hrecon : (Fin.snoc (Fin.init β) q : MultiIndex (d + 1)) = β := by
        ext i
        cases i using Fin.lastCases with
        | last => simpa using hlast.symm
        | cast i => simp [Fin.init]
      refine ⟨Fin.init β, ⟨?_, hlt⟩, hrecon⟩
      exact (snoc_mem_degreeLeFinset_iff.mp (hrecon.symm ▸ hβ)).2
    · rintro ⟨b, ⟨hb, hlt⟩, rfl⟩
      refine ⟨snoc_mem_degreeLeFinset_iff.mpr ⟨hq, hb⟩, by simp, ?_⟩
      have hinit : Fin.init (Fin.snoc b q : MultiIndex (d + 1)) = b := by
        ext i
        simp [Fin.init]
      rwa [hinit]
  rw [himg, Finset.card_image_of_injective _ snoc_injective_left,
    MultiIndex.val_colexRank_eq_card_filter]

/-- Remark: starting from block index $q \in \{0, \dots, N\}$ and local
position $1 \le j' \le \binom{N - q + d}{d}$, the global index $j = f(N, d + 1, q) + j'$ lies in
$\{1, \dots, \binom{N + d + 1}{d + 1}\}$, has $\mathrm{findBlock}(N, d + 1, j) = q$, and maps to
$\boldsymbol{a}_{d + 1, N}(j) = (\boldsymbol{a}_{d, N - q}(j'), q)$. -/
theorem invLexMultiIndex_succ_eq_snoc (d N q j' : ℕ) (hq : q ≤ N)
    (hj'1 : 1 ≤ j') (hj'2 : j' ≤ Nat.choose (N - q + d) d) :
    let j := blockCount N (d + 1) q + j'
    (1 ≤ j ∧ j ≤ Nat.choose (N + (d + 1)) (d + 1)) ∧
    findBlock N (d + 1) j = q ∧
    invLexMultiIndex (d + 1) N j = Fin.snoc (invLexMultiIndex d (N - q) j') q := by
  dsimp only
  have hdiff : blockCount N (d + 1) (q + 1) - blockCount N (d + 1) q =
      Nat.choose (N - q + d) d := by
    have h := blockCount_succ_sub N (d + 1) q (by omega) hq
    have hsub1 : N - q + (d + 1) - 1 = N - q + d := by omega
    have hsub2 : d + 1 - 1 = d := by omega
    rwa [hsub1, hsub2] at h
  have hmono1 : blockCount N (d + 1) q ≤ blockCount N (d + 1) (q + 1) :=
    blockCount_mono (Nat.le_succ q)
  have hmono2 : blockCount N (d + 1) (q + 1) ≤ blockCount N (d + 1) (N + 1) :=
    blockCount_mono (by omega)
  rw [blockCount_succ_self N (d + 1) (by omega)] at hmono2
  have hj1 : 1 ≤ blockCount N (d + 1) q + j' := by omega
  have hj2 : blockCount N (d + 1) q + j' ≤ Nat.choose (N + (d + 1)) (d + 1) := by omega
  have hfb : findBlock N (d + 1) (blockCount N (d + 1) q + j') = q :=
    findBlock_unique (by omega) hj1 hj2 hq (by omega) (by omega)
  refine ⟨⟨hj1, hj2⟩, hfb, ?_⟩
  let b₀ : MultiIndex.DegreeLeIndex d (N - q) :=
    MultiIndex.colexUnrank d (N - q) ⟨j' - 1, by omega⟩
  have hb₀_val : b₀.1 = invLexMultiIndex d (N - q) j' :=
    (invLexMultiIndex_of_mem hj'1 hj'2).symm
  let α : MultiIndex (d + 1) := Fin.snoc b₀.1 q
  have hα_mem : α ∈ MultiIndex.degreeLeFinset (d + 1) N :=
    snoc_mem_degreeLeFinset_iff.mpr ⟨hq, b₀.2⟩
  let idx : MultiIndex.DegreeLeIndex (d + 1) N := ⟨α, hα_mem⟩
  have hrank : (MultiIndex.colexRank idx).val = blockCount N (d + 1) q + j' - 1 := by
    rw [MultiIndex.val_colexRank_eq_card_filter]
    have hsplit : ((MultiIndex.degreeLeFinset (d + 1) N).filter
          fun β ↦ MultiIndex.colexLtBool β α = true) =
        ((MultiIndex.degreeLeFinset (d + 1) N).filter fun β ↦ β (Fin.last d) < q) ∪
          ((MultiIndex.degreeLeFinset (d + 1) N).filter fun β ↦
            decide (β (Fin.last d) = q) && MultiIndex.colexLtBool (Fin.init β) b₀.1) := by
      ext β
      simp only [mem_filter, mem_union, Bool.and_eq_true, decide_eq_true_eq,
        MultiIndex.colexLtBool_eq_true_iff]
      constructor
      · rintro ⟨hβ, hlt⟩
        rcases toColex_lt_snoc_iff.mp hlt with h1 | h2
        · exact Or.inl ⟨hβ, h1⟩
        · exact Or.inr ⟨hβ, h2⟩
      · rintro (⟨hβ, h1⟩ | ⟨hβ, h2⟩)
        · exact ⟨hβ, toColex_lt_snoc_iff.mpr (Or.inl h1)⟩
        · exact ⟨hβ, toColex_lt_snoc_iff.mpr (Or.inr h2)⟩
    have hdisj : Disjoint
        ((MultiIndex.degreeLeFinset (d + 1) N).filter fun β ↦ β (Fin.last d) < q)
        ((MultiIndex.degreeLeFinset (d + 1) N).filter fun β ↦
          decide (β (Fin.last d) = q) && MultiIndex.colexLtBool (Fin.init β) b₀.1) := by
      rw [Finset.disjoint_left]
      intro β h1 h2
      simp only [mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      card_filter_last_lt_eq_blockCount d N q hq,
      card_filter_last_eq_and_lt_eq_rank d N q hq b₀]
    have hb₀_rank : (MultiIndex.colexRank b₀).val = j' - 1 := by
      simp [b₀]
    omega
  have hfin : (⟨blockCount N (d + 1) q + j' - 1, by omega⟩ :
      Fin (Nat.choose (N + (d + 1)) (d + 1))) = MultiIndex.colexRank idx :=
    Fin.ext hrank.symm
  rw [invLexMultiIndex_of_mem hj1 hj2, hfin, MultiIndex.colexUnrank_colexRank]
  dsimp only [idx, α]
  rw [hb₀_val]

/-- Inductive block decomposition of `invLexMultiIndex (d + 1) N j`: for every
$1 \le j \le \binom{N + d + 1}{d + 1}$, setting $q = \mathrm{findBlock}(N, d + 1, j)$ and
$j' = j - f(N, d + 1, q)$, we have $\boldsymbol{a}_{d + 1, N}(j) =
(\boldsymbol{a}_{d, N - q}(j'), q)$. -/
theorem invLexMultiIndex_succ_decompose (d N j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (N + (d + 1)) (d + 1)) :
    let q := findBlock N (d + 1) j
    let j' := j - blockCount N (d + 1) q
    invLexMultiIndex (d + 1) N j = Fin.snoc (invLexMultiIndex d (N - q) j') q := by
  dsimp only
  obtain ⟨hqN, hlo, _⟩ := findBlock_spec N (d + 1) j (by omega) hj1 hj2
  have hloc := localIndex_bounds N (d + 1) j (by omega) hj1 hj2
  dsimp only at hloc
  have hsub1 : N - findBlock N (d + 1) j + (d + 1) - 1 = N - findBlock N (d + 1) j + d := by
    omega
  have hsub2 : d + 1 - 1 = d := by omega
  rw [hsub1, hsub2] at hloc
  have hdecomp := invLexMultiIndex_succ_eq_snoc d N (findBlock N (d + 1) j)
    (j - blockCount N (d + 1) (findBlock N (d + 1) j)) hqN hloc.1 hloc.2
  dsimp only at hdecomp
  have hj_eq : blockCount N (d + 1) (findBlock N (d + 1) j) +
      (j - blockCount N (d + 1) (findBlock N (d + 1) j)) = j := by
    omega
  rw [hj_eq] at hdecomp
  exact hdecomp.2.2

end ColexBlockDecomposition

end Papers.arxiv_2610_03775
