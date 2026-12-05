module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski, Piotr Krasoń,
"Compatible Bases and Actuator Scheduling", arXiv:2610.03353 (v2),
https://arxiv.org/abs/2610.03353. Original paper copyright (c) 2026 Dawid E. Kędzierski,
Piotr Krasoń, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rectangular Tail Matrices, Rank Profiles, and Compatible Bases of Representatives

This module formalizes Sections 2 and 3 of Dawid E. Kędzierski and Piotr Krasoń,
*"Compatible Bases and Actuator Scheduling"* (`arXiv:2610.03353v2`).

Given an ordered sequence $B = (B_1, \ldots, B_n)$ of square $d \times d$ matrices over a field
$L$, the horizontal tail matrices $B_{\ge k} = [B_k \mid \cdots \mid B_n]$ induce a descending
flag of column spaces
$$\{0\} = W_{n+1} \subseteq W_n \subseteq \cdots \subseteq W_1 \subseteq L^d,$$
with tail rank profile $w_k = \mathrm{rank}(B_{\ge k}) = \dim_L W_k$ (and $w_{n+1} = 0$) and
nonnegative block quotas $r_k = w_k - w_{k+1} = \dim_L(W_k / W_{k+1})$.

For each column position $i \in \{1, \ldots, d\}$, a representative system selects a block index
$j_i \in \{1, \ldots, n\}$ together with the $i$-th column $b_{j_i}^i$ of $B_{j_i}$. We prove:
- **Necessity of block quotas**: every basis of representatives compatible with the tail-space
  flag selects exactly $r_k$ vectors from block $B_k$ at every level $k$, and $w_k$ vectors from
  the tail blocks $B_k, \ldots, B_n$.
- **Quota characterization**: among bases of representatives, compatibility with the entire
  tail-space flag holds if and only if the number of representatives selected from block $B_k$
  equals $r_k$ for every $k$ (and, equivalently, is bounded above by $r_k$ for every $k$).
- **Trimming**: when $n \ge 1$, letting $k_0$ be the largest index attaining the full block-matrix
  rank $\mathrm{rank}(B)$ (in particular $k_0 = \max\{k : w_k = d\}$ when $\mathrm{rank}(B) = d$),
  all preceding quotas $r_1, \ldots, r_{k_0 - 1}$ vanish, no compatible basis selects from
  $B_1, \ldots, B_{k_0 - 1}$, and index shifting establishes a canonical bijection between
  compatible bases of representatives for $B$ and those for the trimmed sequence
  $B_{\mathrm{trim}} = B_{\ge k_0}$.

## Main declarations

- `Matrix.blockConcat`, `Matrix.tailBlockMatrix`: horizontal block concatenation
  $[B_1 \mid \cdots \mid B_n]$ and rectangular level-$k$ tail matrix
  $B_{\ge k} = [B_k \mid \cdots \mid B_n]$.
- `Matrix.tailColSpace`, `Matrix.tailRankExt`, `Matrix.tailRankProfile`, `Matrix.blockQuota`:
  tail column spaces $W_k$, extended tail ranks $w_1, \ldots, w_{n+1}$, tail rank profile
  $(w_1, \ldots, w_n)$, and intrinsic block quotas $r_k = w_k - w_{k+1}$, together with
  `Matrix.tailColSpace_antitone`, `Matrix.sum_Ici_blockQuota`, `Matrix.sum_blockQuota_eq_rank`,
  and `Matrix.blockQuota_eq_finrank_quotient`.
- `Matrix.indexedColFamily`, `Matrix.repCol`, `Matrix.repMatrix`, `Matrix.repTailSet`,
  `Matrix.IsRepBasis`, `Matrix.repBasis`, `Matrix.IsCompatibleRepBasis`: indexed column families
  $\mathcal{V}^i$, selected representative columns $b_{j_i}^i$, representative matrix, tail subsets
  $\mathcal{B}_{\ge k}$, bases of representatives, and flag-compatible bases of representatives.
- `Matrix.card_eq_blockQuota_of_isCompatibleRepBasis`,
  `Matrix.card_Ici_eq_tailRankProfile_of_isCompatibleRepBasis`: block-count and tail-count
  necessity for compatible bases of representatives.
- `Matrix.isCompatibleRepBasis_iff_card_eq_blockQuota`,
  `Matrix.isCompatibleRepBasis_iff_isRepBasis_and_card_eq_blockQuota`,
  `Matrix.isCompatibleRepBasis_of_card_le_blockQuota`: quota characterizations of compatibility.
- `Matrix.trimLevel`, `Matrix.trimmedBlockSeq`, `Matrix.blockQuota_eq_zero_of_lt_trimLevel`,
  `Matrix.trimLevel_le_of_isCompatibleRepBasis`, `Matrix.compatibleRepBasisTrimEquiv`,
  `Matrix.exists_isCompatibleRepBasis_iff_trimmed`: trimming level $k_0$, trimmed block sequence
  $B_{\mathrm{trim}}$, vanishing of pre-trim quotas, and canonical equivalence of the
  compatible-basis problem under trimming.

## Source correspondence

- Section 2 (`\label{sec:tails}`, lines 475–536):
  - Full block matrix $B = [B_1 \mid \cdots \mid B_n]$: `Matrix.blockConcat`,
    `Matrix.range_mulVecLin_blockConcat`, `Matrix.rank_blockConcat_le`.
  - Definition 2.1 (tail matrix $B_{\ge k}$, lines 485–494): `Matrix.tailBlockMatrix`,
    `Matrix.range_mulVecLin_tailBlockMatrix_zero`, `Matrix.rank_tailBlockMatrix_zero`.
  - Definition 2.2 (tail rank profile $(w_1, \ldots, w_n)$, lines 496–504): `Matrix.tailRankExt`,
    `Matrix.tailRankProfile`, `Matrix.tailRankExt_antitone`, `Matrix.tailRankProfile_antitone`,
    `Matrix.tailRankExt_le_dim`, `Matrix.tailRankProfile_le_dim`.
  - Block quotas $r_k = w_k - w_{k+1}$ and quotient dimension (lines 506–535) and Flag (2.1)
    (`\label{eq:flag}`, lines 511–525): `Matrix.tailColSpace`, `Matrix.tailColSpace_last`,
    `Matrix.tailColSpace_castSucc_eq_range`, `Matrix.tailColSpace_antitone`, `Matrix.blockQuota`,
    `Matrix.tailRankExt_succ_add_blockQuota`, `Matrix.sum_Ici_blockQuota`,
    `Matrix.sum_blockQuota_eq_rank`, `Matrix.sum_blockQuota_eq_dim_of_rank_eq`,
    `Matrix.blockQuota_eq_finrank_quotient`.
- Section 3 (`\label{sec:compatible}`, lines 537–670):
  - Indexed families $\mathcal{V}^i$ and representative systems (lines 541–548):
    `Matrix.indexedColFamily`, `Matrix.repCol`, `Matrix.repMatrix`, `Matrix.repTailSet`,
    `Matrix.IsRepBasis`, `Matrix.repBasis`.
  - Definition 3.1 (compatible basis of representatives, lines 550–562) and Problem 3.4
    (`\label{problem:compatiblebasis}`, lines 664–669; rank obstruction line 1022):
    `Matrix.IsCompatibleRepBasis`, `Matrix.rank_blockConcat_eq_of_isRepBasis`,
    `Matrix.not_exists_isRepBasis_of_rank_lt`,
    `Matrix.not_exists_isCompatibleRepBasis_of_rank_lt`.
  - Proposition 3.1 (`\label{prop:required}`, lines 568–585):
    `Matrix.card_Ici_eq_tailRankProfile_of_isCompatibleRepBasis`,
    `Matrix.card_eq_blockQuota_of_isCompatibleRepBasis`.
  - Proposition 3.2 (`\label{prop:quota-characterization}`, lines 587–624):
    `Matrix.isCompatibleRepBasis_iff_card_eq_blockQuota`,
    `Matrix.isCompatibleRepBasis_iff_isRepBasis_and_card_eq_blockQuota`,
    `Matrix.isCompatibleRepBasis_of_card_le_blockQuota`.
  - Proposition 3.3 (`\label{prop:trimming}`, lines 634–662): `Matrix.trimLevel`,
    `Matrix.tailRankProfile_trimLevel`, `Matrix.le_trimLevel_iff_tailRankProfile_eq_rank`,
    `Matrix.tailRankProfile_trimLevel_of_rank_eq`,
    `Matrix.le_trimLevel_iff_tailRankProfile_eq_dim`,
    `Matrix.blockQuota_eq_zero_of_lt_trimLevel`,
    `Matrix.trimLevel_le_of_isCompatibleRepBasis`, `Matrix.trimmedBlockSeq`,
    `Matrix.tailColSpace_trimmedBlockSeq`, `Matrix.tailRankProfile_trimmedBlockSeq`,
    `Matrix.blockQuota_trimmedBlockSeq`, `Matrix.rank_blockConcat_trimmedBlockSeq`,
    `Matrix.trimLevel_trimmedBlockSeq`, `Matrix.compatibleRepBasisTrimEquiv`,
    `Matrix.exists_isCompatibleRepBasis_iff_trimmed`.

-/

@[expose] public section

namespace Papers.arxiv_2610_03353

open Matrix

/-! ### Block concatenation and rectangular tail matrices -/

section TailMatrixDefs

variable {L : Type*} {d n : ℕ}

/-- Horizontal concatenation $[B_1 \mid \cdots \mid B_n]$ of an ordered sequence of $n$ square
$d \times d$ matrices over `L`, with columns indexed lexicographically by `Fin n × Fin d`. -/
def blockConcat (B : Fin n → Matrix (Fin d) (Fin d) L) : Matrix (Fin d) (Fin n × Fin d) L :=
  Matrix.of fun r p ↦ B p.1 r p.2

/-- Definitional characterization of `Matrix.blockConcat`. -/
theorem blockConcat_def (B : Fin n → Matrix (Fin d) (Fin d) L) :
    blockConcat B = Matrix.of fun r p ↦ B p.1 r p.2 :=
  rfl

/-- Entrywise evaluation of `Matrix.blockConcat`. -/
@[simp, grind =]
theorem blockConcat_apply (B : Fin n → Matrix (Fin d) (Fin d) L) (r : Fin d)
    (p : Fin n × Fin d) :
    blockConcat B r p = B p.1 r p.2 :=
  rfl

/-- Column `(j, i)` of `Matrix.blockConcat B` is column `i` of block `B j`. -/
@[simp, grind =]
theorem col_blockConcat (B : Fin n → Matrix (Fin d) (Fin d) L) (p : Fin n × Fin d) :
    (blockConcat B).col p = (B p.1).col p.2 :=
  rfl

/-- Rectangular tail block matrix $B_{\ge k} = [B_k \mid B_{k+1} \mid \cdots \mid B_n]$ of level
`k : Fin n`, collecting all blocks `B j` with `k ≤ j`. -/
def tailBlockMatrix (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    Matrix (Fin d) ({j : Fin n // k ≤ j} × Fin d) L :=
  Matrix.of fun r p ↦ B p.1.1 r p.2

/-- Definitional characterization of `Matrix.tailBlockMatrix`. -/
theorem tailBlockMatrix_def (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    tailBlockMatrix B k = Matrix.of fun r p ↦ B p.1.1 r p.2 :=
  rfl

/-- Entrywise evaluation of `Matrix.tailBlockMatrix`. -/
@[simp, grind =]
theorem tailBlockMatrix_apply (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) (r : Fin d)
    (p : {j : Fin n // k ≤ j} × Fin d) :
    tailBlockMatrix B k r p = B p.1.1 r p.2 :=
  rfl

/-- Column `(j, i)` of `Matrix.tailBlockMatrix B k` is column `i` of block `B j.1`. -/
@[simp, grind =]
theorem col_tailBlockMatrix (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n)
    (p : {j : Fin n // k ≤ j} × Fin d) :
    (tailBlockMatrix B k).col p = (B p.1.1).col p.2 :=
  rfl

end TailMatrixDefs

/-! ### Tail column spaces, rank profiles, and block quotas -/

section TailRankProfile

variable {L : Type*} [Field L] {d n : ℕ}

/-- The column space of `Matrix.blockConcat B` is spanned by all columns `(B j).col i` across all
blocks `j : Fin n` and column positions `i : Fin d`. -/
theorem range_mulVecLin_blockConcat (B : Fin n → Matrix (Fin d) (Fin d) L) :
    LinearMap.range (blockConcat B).mulVecLin =
      Submodule.span L { v | ∃ (j : Fin n) (i : Fin d), (B j).col i = v } := by
  rw [range_mulVecLin]
  congr 1
  ext v
  simp only [Set.mem_range, Prod.exists]
  rfl

/-- The rank of `Matrix.blockConcat B` is bounded above by the ambient row dimension `d`. -/
theorem rank_blockConcat_le (B : Fin n → Matrix (Fin d) (Fin d) L) :
    (blockConcat B).rank ≤ d := by
  simpa using (blockConcat B).rank_le_card_height

/-- For an empty sequence of blocks (`n = 0`), `Matrix.blockConcat B` has rank zero. -/
@[simp, grind =]
theorem rank_blockConcat_zero_blocks (B : Fin 0 → Matrix (Fin d) (Fin d) L) :
    (blockConcat B).rank = 0 := by
  have hle : (blockConcat B).rank ≤ Fintype.card (Fin 0 × Fin d) :=
    (blockConcat B).rank_le_card_width
  simpa using hle

/-- At level `0 : Fin n`, the column space of `Matrix.tailBlockMatrix B 0` agrees with the column
space of the full block concatenation `Matrix.blockConcat B`. -/
theorem range_mulVecLin_tailBlockMatrix_zero [NeZero n]
    (B : Fin n → Matrix (Fin d) (Fin d) L) :
    LinearMap.range (tailBlockMatrix B 0).mulVecLin =
      LinearMap.range (blockConcat B).mulVecLin := by
  rw [range_mulVecLin, range_mulVecLin_blockConcat]
  congr 1
  ext v
  simp only [Set.mem_range, Prod.exists, Subtype.exists, Fin.zero_le, exists_true_left]
  rfl

/-- At level `0 : Fin n`, the rank of `Matrix.tailBlockMatrix B 0` equals the rank of
`Matrix.blockConcat B`. -/
@[simp, grind =]
theorem rank_tailBlockMatrix_zero [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    (tailBlockMatrix B 0).rank = (blockConcat B).rank := by
  rw [Matrix.rank, Matrix.rank, range_mulVecLin_tailBlockMatrix_zero]

/-- The rank of any tail block matrix `Matrix.tailBlockMatrix B k` is at most `d`. -/
theorem rank_tailBlockMatrix_le (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    (tailBlockMatrix B k).rank ≤ d := by
  simpa using (tailBlockMatrix B k).rank_le_card_height

/-- Extended tail column space $W_k \le L^d$ indexed by `k : Fin (n + 1)`, spanned by all columns
`(B j).col i` with `k.val ≤ j.val` (so that `k = Fin.last n` gives the zero subspace). -/
def tailColSpace (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin (n + 1)) :
    Submodule L (Fin d → L) :=
  Submodule.span L { v | ∃ (j : Fin n) (i : Fin d), k.val ≤ j.val ∧ (B j).col i = v }

/-- Definitional characterization of `Matrix.tailColSpace`. -/
theorem tailColSpace_def (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin (n + 1)) :
    tailColSpace B k =
      Submodule.span L { v | ∃ (j : Fin n) (i : Fin d), k.val ≤ j.val ∧ (B j).col i = v } :=
  rfl

/-- Terminal boundary condition $W_{n+1} = \{0\}$: at `Fin.last n`, the tail column space is
trivial. -/
@[simp, grind =]
theorem tailColSpace_last (B : Fin n → Matrix (Fin d) (Fin d) L) :
    tailColSpace B (Fin.last n) = ⊥ := by
  rw [tailColSpace_def, Submodule.span_eq_bot]
  rintro v ⟨j, _, hj, rfl⟩
  simp only [Fin.val_last] at hj
  omega

/-- For `k : Fin n`, the tail column space `tailColSpace B k.castSucc` equals the column space of
the rectangular tail matrix `tailBlockMatrix B k`. -/
theorem tailColSpace_castSucc_eq_range (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    tailColSpace B k.castSucc = LinearMap.range (tailBlockMatrix B k).mulVecLin := by
  rw [tailColSpace_def, range_mulVecLin]
  congr 1
  ext v
  simp only [Fin.val_castSucc, Set.mem_range, Prod.exists, Subtype.exists, Fin.le_def]
  constructor
  · rintro ⟨j, i, hj, rfl⟩
    exact ⟨j, hj, i, rfl⟩
  · rintro ⟨j, hj, i, rfl⟩
    exact ⟨j, i, hj, rfl⟩

/-- Any column `(B j).col i` from a block `j` with `k.val ≤ j.val` belongs to
`Matrix.tailColSpace B k`. -/
theorem col_mem_tailColSpace {B : Fin n → Matrix (Fin d) (Fin d) L} {k : Fin (n + 1)}
    {j : Fin n} {i : Fin d} (hj : k.val ≤ j.val) :
    (B j).col i ∈ tailColSpace B k :=
  Submodule.subset_span ⟨j, i, hj, rfl⟩

/-- Any column `(B j).col i` with `k ≤ j` in `Fin n` belongs to `tailColSpace B k.castSucc`. -/
theorem col_mem_tailColSpace_castSucc {B : Fin n → Matrix (Fin d) (Fin d) L} {k j : Fin n}
    {i : Fin d} (hj : k ≤ j) :
    (B j).col i ∈ tailColSpace B k.castSucc :=
  col_mem_tailColSpace (Fin.val_castSucc k ▸ hj)

/-- At level `0 : Fin (n + 1)`, the tail column space equals the column space of
`Matrix.blockConcat B`. -/
theorem tailColSpace_zero_eq_range_blockConcat (B : Fin n → Matrix (Fin d) (Fin d) L) :
    tailColSpace B 0 = LinearMap.range (blockConcat B).mulVecLin := by
  rw [tailColSpace_def, range_mulVecLin_blockConcat]
  congr 1
  ext v
  simp

/-- The tail column spaces form a descending flag: if `k₁ ≤ k₂`, then
`tailColSpace B k₂ ≤ tailColSpace B k₁`. -/
theorem tailColSpace_antitone (B : Fin n → Matrix (Fin d) (Fin d) L) :
    Antitone (tailColSpace B) := by
  intro k₁ k₂ hk
  rw [tailColSpace_def, tailColSpace_def]
  apply Submodule.span_mono
  rintro v ⟨j, i, hj, rfl⟩
  exact ⟨j, i, le_trans hk hj, rfl⟩

/-- Recursive decomposition $W_k = \mathrm{Col}(B_k) \sqcup W_{k+1}$ of consecutive tail column
spaces. -/
theorem tailColSpace_castSucc_eq_sup_succ (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    tailColSpace B k.castSucc = LinearMap.range (B k).mulVecLin ⊔ tailColSpace B k.succ := by
  rw [tailColSpace_def, tailColSpace_def, range_mulVecLin, ← Submodule.span_union]
  congr 1
  ext v
  simp only [Fin.val_castSucc, Fin.val_succ, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨j, i, hj, rfl⟩
    rcases eq_or_lt_of_le hj with hjk | hjk
    · left
      have hjeq : j = k := Fin.ext hjk.symm
      exact ⟨i, by rw [hjeq]⟩
    · right
      exact ⟨j, i, hjk, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, i, hj, rfl⟩)
    · exact ⟨k, i, le_rfl, rfl⟩
    · exact ⟨j, i, Nat.le_of_succ_le hj, rfl⟩

/-- The final nontrivial tail column space `tailColSpace B (Fin.last n).castSucc` is the column
space of the last block `B (Fin.last n)`. -/
theorem tailColSpace_castSucc_last_eq_range (B : Fin (n + 1) → Matrix (Fin d) (Fin d) L) :
    tailColSpace B (Fin.last n).castSucc = LinearMap.range (B (Fin.last n)).mulVecLin := by
  rw [tailColSpace_castSucc_eq_sup_succ, Fin.succ_last, tailColSpace_last, sup_bot_eq]

/-- Extended tail rank sequence $w_k = \dim_L W_k$ indexed by `k : Fin (n + 1)`, satisfying
$w_{n+1} = 0$. -/
noncomputable def tailRankExt (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin (n + 1)) : ℕ :=
  Module.finrank L (tailColSpace B k)

/-- Definitional characterization of `Matrix.tailRankExt`. -/
theorem tailRankExt_def (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin (n + 1)) :
    tailRankExt B k = Module.finrank L (tailColSpace B k) :=
  rfl

/-- Tail rank profile $(w_1, \ldots, w_n)$ of an ordered block sequence `B`, defined at level
`k : Fin n` as the matrix rank of `Matrix.tailBlockMatrix B k`. -/
noncomputable def tailRankProfile (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) : ℕ :=
  (tailBlockMatrix B k).rank

/-- Definitional characterization of `Matrix.tailRankProfile`. -/
theorem tailRankProfile_def (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    tailRankProfile B k = (tailBlockMatrix B k).rank :=
  rfl

/-- For `k : Fin n`, the extended tail rank `tailRankExt B k.castSucc` agrees with
`tailRankProfile B k`. -/
@[simp, grind =]
theorem tailRankExt_castSucc (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    tailRankExt B k.castSucc = tailRankProfile B k := by
  rw [tailRankExt_def, tailColSpace_castSucc_eq_range, tailRankProfile_def, Matrix.rank]

/-- For `k : Fin n`, `tailRankProfile B k` equals the vector-space dimension of
`tailColSpace B k.castSucc`. -/
theorem tailRankProfile_eq_finrank_tailColSpace (B : Fin n → Matrix (Fin d) (Fin d) L)
    (k : Fin n) :
    tailRankProfile B k = Module.finrank L (tailColSpace B k.castSucc) :=
  (tailRankExt_castSucc B k).symm

/-- Terminal boundary value $w_{n+1} = 0$ of the extended tail rank sequence. -/
@[simp, grind =]
theorem tailRankExt_last (B : Fin n → Matrix (Fin d) (Fin d) L) :
    tailRankExt B (Fin.last n) = 0 := by
  simp [tailRankExt_def]

/-- The extended tail rank sequence is antitone: `k₁ ≤ k₂` implies
`tailRankExt B k₂ ≤ tailRankExt B k₁`. -/
theorem tailRankExt_antitone (B : Fin n → Matrix (Fin d) (Fin d) L) :
    Antitone (tailRankExt B) :=
  fun _ _ hk ↦ Submodule.finrank_mono (tailColSpace_antitone B hk)

/-- The tail rank profile is antitone: `k₁ ≤ k₂` implies
`tailRankProfile B k₂ ≤ tailRankProfile B k₁`. -/
theorem tailRankProfile_antitone (B : Fin n → Matrix (Fin d) (Fin d) L) :
    Antitone (tailRankProfile B) := by
  intro k₁ k₂ hk
  rw [← tailRankExt_castSucc, ← tailRankExt_castSucc]
  exact tailRankExt_antitone B (Fin.castSucc_le_castSucc_iff.mpr hk)

/-- Every extended tail rank is bounded above by the ambient dimension `d`. -/
theorem tailRankExt_le_dim (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin (n + 1)) :
    tailRankExt B k ≤ d := by
  calc tailRankExt B k
      = Module.finrank L (tailColSpace B k) := rfl
    _ ≤ Module.finrank L (Fin d → L) := Submodule.finrank_le _
    _ = d := Module.finrank_fin_fun L

/-- Every entry of the tail rank profile is bounded above by the ambient dimension `d`. -/
theorem tailRankProfile_le_dim (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    tailRankProfile B k ≤ d := by
  rw [← tailRankExt_castSucc]
  exact tailRankExt_le_dim B k.castSucc

/-- At level `0 : Fin (n + 1)`, the extended tail rank equals the rank of `Matrix.blockConcat B`. -/
@[simp, grind =]
theorem tailRankExt_zero (B : Fin n → Matrix (Fin d) (Fin d) L) :
    tailRankExt B 0 = (blockConcat B).rank := by
  rw [tailRankExt_def, tailColSpace_zero_eq_range_blockConcat, Matrix.rank]

/-- At level `0 : Fin n`, the tail rank profile equals the rank of `Matrix.blockConcat B`. -/
@[simp, grind =]
theorem tailRankProfile_zero [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    tailRankProfile B 0 = (blockConcat B).rank := by
  have h0 : (0 : Fin n).castSucc = (0 : Fin (n + 1)) := Fin.ext (by simp)
  rw [← tailRankExt_castSucc, h0, tailRankExt_zero]

/-- Every entry of the tail rank profile is bounded above by `(blockConcat B).rank`. -/
theorem tailRankProfile_le_rank_blockConcat (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    tailRankProfile B k ≤ (blockConcat B).rank := by
  have hne : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  calc tailRankProfile B k
      ≤ tailRankProfile B 0 := tailRankProfile_antitone B (Fin.zero_le k)
    _ = (blockConcat B).rank := tailRankProfile_zero B

/-- At the final block `Fin.last n`, the tail rank equals the rank of `B (Fin.last n)`. -/
@[simp, grind =]
theorem tailRankProfile_last (B : Fin (n + 1) → Matrix (Fin d) (Fin d) L) :
    tailRankProfile B (Fin.last n) = (B (Fin.last n)).rank := by
  rw [← tailRankExt_castSucc, tailRankExt_def, tailColSpace_castSucc_last_eq_range, Matrix.rank]

/-- A tail column space has full dimension `d` if and only if it equals `⊤`. -/
theorem tailRankProfile_eq_dim_iff_tailColSpace_eq_top (B : Fin n → Matrix (Fin d) (Fin d) L)
    (k : Fin n) :
    tailRankProfile B k = d ↔ tailColSpace B k.castSucc = ⊤ := by
  rw [tailRankProfile_eq_finrank_tailColSpace]
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [h, Module.finrank_fin_fun]
  · intro h
    rw [h, finrank_top, Module.finrank_fin_fun]

/-- Intrinsic block quota $r_k = w_k - w_{k+1}$ of block `k : Fin n`, measuring the dimension
increment contributed at level `k` relative to the subsequent tail. -/
noncomputable def blockQuota (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) : ℕ :=
  tailRankExt B k.castSucc - tailRankExt B k.succ

/-- Definitional characterization of `Matrix.blockQuota`. -/
theorem blockQuota_def (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    blockQuota B k = tailRankExt B k.castSucc - tailRankExt B k.succ :=
  rfl

/-- Exact non-truncated addition law $w_{k+1} + r_k = w_k$ relating consecutive extended tail
ranks and `Matrix.blockQuota`. -/
theorem tailRankExt_succ_add_blockQuota (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    tailRankExt B k.succ + blockQuota B k = tailRankExt B k.castSucc :=
  Nat.add_sub_of_le (tailRankExt_antitone B (Fin.castSucc_le_succ k))

/-- Commuted addition law $r_k + w_{k+1} = w_k$. -/
theorem blockQuota_add_tailRankExt_succ (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    blockQuota B k + tailRankExt B k.succ = tailRankExt B k.castSucc := by
  rw [add_comm, tailRankExt_succ_add_blockQuota]

private lemma sum_filter_le_blockQuota (B : Fin n → Matrix (Fin d) (Fin d) L) :
    ∀ m : Fin (n + 1),
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m.val ≤ j.val), blockQuota B j) =
        tailRankExt B m := by
  intro m
  refine Fin.reverseInduction ?_ ?_ m
  · have hemp : (Finset.univ.filter fun j : Fin n ↦ (Fin.last n).val ≤ j.val) = ∅ := by
      ext j
      simp only [Fin.val_last, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty, tailRankExt_last]
  · intro k ih
    have hsplit :
        (Finset.univ.filter fun j : Fin n ↦ k.castSucc.val ≤ j.val) =
          insert k (Finset.univ.filter fun j : Fin n ↦ k.succ.val ≤ j.val) := by
      ext j
      simp only [Fin.val_castSucc, Fin.val_succ, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : k ∉ Finset.univ.filter (fun j : Fin n ↦ k.succ.val ≤ j.val) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, ih, blockQuota_add_tailRankExt_succ]

/-- Telescoping tail sum identity $\sum_{j \ge k} r_j = w_k$. -/
theorem sum_Ici_blockQuota (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    (∑ j ∈ Finset.Ici k, blockQuota B j) = tailRankProfile B k := by
  have hset : Finset.Ici k = Finset.univ.filter (fun j : Fin n ↦ k.castSucc.val ≤ j.val) := by
    ext j
    simp
  rw [hset, sum_filter_le_blockQuota, tailRankExt_castSucc]

/-- Total block-quota sum identity $\sum_{k=1}^n r_k = \mathrm{rank}(B)$, valid for all `n`
including `n = 0`. -/
theorem sum_blockQuota_eq_rank (B : Fin n → Matrix (Fin d) (Fin d) L) :
    (∑ k : Fin n, blockQuota B k) = (blockConcat B).rank := by
  have hset : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun j : Fin n ↦ (0 : Fin (n + 1)).val ≤ j.val) := by
    ext j
    simp
  rw [hset, sum_filter_le_blockQuota, tailRankExt_zero]

/-- When `Matrix.blockConcat B` has full row rank `d`, the block quotas sum to `d`. -/
theorem sum_blockQuota_eq_dim_of_rank_eq {B : Fin n → Matrix (Fin d) (Fin d) L}
    (h : (blockConcat B).rank = d) :
    (∑ k : Fin n, blockQuota B k) = d := by
  rw [sum_blockQuota_eq_rank, h]

/-- Quotient dimension formula $r_k = \dim_L(W_k / W_{k+1})$ expressing each block quota as the
dimension of the quotient of `tailColSpace B k.castSucc` by the pullback of
`tailColSpace B k.succ`. -/
theorem blockQuota_eq_finrank_quotient (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    blockQuota B k =
      Module.finrank L
        (tailColSpace B k.castSucc ⧸
          (tailColSpace B k.succ).comap (tailColSpace B k.castSucc).subtype) := by
  set W₁ := tailColSpace B k.castSucc
  set W₂ := tailColSpace B k.succ
  set N := W₂.comap W₁.subtype
  have hle : W₂ ≤ W₁ := tailColSpace_antitone B (Fin.castSucc_le_succ k)
  have hmap : Submodule.map W₁.subtype N = W₂ := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hle]
  have hequiv : N ≃ₗ[L] W₂ :=
    (Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype N).trans
      (LinearEquiv.ofEq _ _ hmap)
  have hfinN : Module.finrank L N = tailRankExt B k.succ :=
    LinearEquiv.finrank_eq hequiv
  have hquot : Module.finrank L (W₁ ⧸ N) + Module.finrank L N = tailRankExt B k.castSucc :=
    Submodule.finrank_quotient_add_finrank N
  rw [blockQuota_def]
  omega

end TailRankProfile

/-! ### Representative systems and compatible bases of representatives -/

section RepDefs

variable {L : Type*} {d n : ℕ}

/-- Indexed column family $\mathcal{V}^i = \{(m, b_m^i) : m \in \mathrm{Fin}\,n\}$ at column
position `i : Fin d`, recording the block index alongside the column vector. -/
def indexedColFamily (B : Fin n → Matrix (Fin d) (Fin d) L) (i : Fin d) :
    Set (Fin n × (Fin d → L)) :=
  { p | p.2 = (B p.1).col i }

/-- Definitional characterization of `Matrix.indexedColFamily`. -/
theorem indexedColFamily_def (B : Fin n → Matrix (Fin d) (Fin d) L) (i : Fin d) :
    indexedColFamily B i = { p | p.2 = (B p.1).col i } :=
  rfl

/-- Membership in `Matrix.indexedColFamily B i`. -/
@[simp, grind =]
theorem mem_indexedColFamily_iff {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d}
    {p : Fin n × (Fin d → L)} :
    p ∈ indexedColFamily B i ↔ p.2 = (B p.1).col i :=
  Iff.rfl

/-- Representative vector $b_{j_i}^i \in L^d$ selected at column position `i : Fin d` by a block
assignment `j : Fin d → Fin n`. -/
def repCol (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) (i : Fin d) :
    Fin d → L :=
  (B (j i)).col i

/-- Definitional characterization of `Matrix.repCol`. -/
theorem repCol_def (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) (i : Fin d) :
    repCol B j i = (B (j i)).col i :=
  rfl

/-- Entrywise evaluation of `Matrix.repCol` at row `r : Fin d`. -/
@[simp, grind =]
theorem repCol_apply (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) (i r : Fin d) :
    repCol B j i r = B (j i) r i :=
  rfl

/-- For every column position `i`, the indexed pair `(j i, repCol B j i)` belongs to the
corresponding family `Matrix.indexedColFamily B i`. -/
theorem pair_repCol_mem_indexedColFamily (B : Fin n → Matrix (Fin d) (Fin d) L)
    (j : Fin d → Fin n) (i : Fin d) :
    (j i, repCol B j i) ∈ indexedColFamily B i :=
  rfl

/-- Square $d \times d$ matrix $[b_{j_1}^1 \ \cdots \ b_{j_d}^d]$ whose $i$-th column is the
selected representative `repCol B j i`. -/
def repMatrix (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) :
    Matrix (Fin d) (Fin d) L :=
  Matrix.of fun r i ↦ repCol B j i r

/-- Definitional characterization of `Matrix.repMatrix`. -/
theorem repMatrix_def (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) :
    repMatrix B j = Matrix.of fun r i ↦ repCol B j i r :=
  rfl

/-- Entrywise evaluation of `Matrix.repMatrix`. -/
@[simp, grind =]
theorem repMatrix_apply (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n)
    (r i : Fin d) :
    repMatrix B j r i = B (j i) r i :=
  rfl

/-- Column `i` of `Matrix.repMatrix B j` is `Matrix.repCol B j i`. -/
@[simp, grind =]
theorem col_repMatrix (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) (i : Fin d) :
    (repMatrix B j).col i = repCol B j i :=
  rfl

/-- Tail subset $\mathcal{B}_{\ge k} = \{b_{j_s}^s : k \le j_s\}$ of selected representative
vectors originating from blocks at or after level `k : Fin n`. -/
def repTailSet (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) (k : Fin n) :
    Set (Fin d → L) :=
  repCol B j '' { s : Fin d | k ≤ j s }

/-- Definitional characterization of `Matrix.repTailSet`. -/
theorem repTailSet_def (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) (k : Fin n) :
    repTailSet B j k = repCol B j '' { s : Fin d | k ≤ j s } :=
  rfl

/-- Membership in `Matrix.repTailSet B j k`. -/
@[simp, grind =]
theorem mem_repTailSet_iff {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n}
    {k : Fin n} {v : Fin d → L} :
    v ∈ repTailSet B j k ↔ ∃ s : Fin d, k ≤ j s ∧ repCol B j s = v := by
  simp [repTailSet_def]

/-- At level `0 : Fin n`, `Matrix.repTailSet B j 0` is the full range of `Matrix.repCol B j`. -/
@[simp, grind =]
theorem repTailSet_zero [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) :
    repTailSet B j 0 = Set.range (repCol B j) := by
  ext v
  simp

end RepDefs

section CompatibleRepBasis

variable {L : Type*} [Field L] {d n : ℕ}

/-- The span of the representative tail subset `repTailSet B j k` is always contained in the
ambient tail column space `tailColSpace B k.castSucc`. -/
theorem span_repTailSet_le_tailColSpace (B : Fin n → Matrix (Fin d) (Fin d) L)
    (j : Fin d → Fin n) (k : Fin n) :
    Submodule.span L (repTailSet B j k) ≤ tailColSpace B k.castSucc := by
  rw [Submodule.span_le]
  rintro v ⟨s, hs, rfl⟩
  exact col_mem_tailColSpace_castSucc hs

/-- The column space of `Matrix.repMatrix B j` is the span of the selected representative columns
`Set.range (repCol B j)`. -/
theorem range_mulVecLin_repMatrix (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) :
    LinearMap.range (repMatrix B j).mulVecLin = Submodule.span L (Set.range (repCol B j)) := by
  rw [range_mulVecLin]
  rfl

/-- Predicate stating that a block-index selection `j : Fin d → Fin n` yields a basis of
representatives `(repCol B j 0, …, repCol B j (d - 1))` of $L^d$. -/
def IsRepBasis (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) : Prop :=
  LinearIndependent L (repCol B j) ∧ Submodule.span L (Set.range (repCol B j)) = ⊤

/-- Definitional characterization of `Matrix.IsRepBasis`. -/
theorem isRepBasis_def (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) :
    IsRepBasis B j =
      (LinearIndependent L (repCol B j) ∧ Submodule.span L (Set.range (repCol B j)) = ⊤) :=
  rfl

/-- Equivalence unfolding `Matrix.IsRepBasis`. -/
@[simp, grind =]
theorem isRepBasis_iff {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n} :
    IsRepBasis B j ↔
      LinearIndependent L (repCol B j) ∧ Submodule.span L (Set.range (repCol B j)) = ⊤ :=
  Iff.rfl

/-- Linear independence of the selected columns of a basis of representatives. -/
theorem IsRepBasis.linearIndependent {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n}
    (h : IsRepBasis B j) :
    LinearIndependent L (repCol B j) :=
  h.1

/-- Spanning property of the selected columns of a basis of representatives. -/
theorem IsRepBasis.span_eq_top {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n}
    (h : IsRepBasis B j) :
    Submodule.span L (Set.range (repCol B j)) = ⊤ :=
  h.2

/-- Because `Fin d` has cardinality equal to `Module.finrank L (Fin d → L)`, a representative
system forms a basis if and only if its vectors are linearly independent. -/
theorem isRepBasis_iff_linearIndependent {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin d → Fin n} :
    IsRepBasis B j ↔ LinearIndependent L (repCol B j) := by
  rw [isRepBasis_iff, and_iff_left_iff_imp]
  intro hli
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]

/-- Because `Fin d` has cardinality equal to `Module.finrank L (Fin d → L)`, a representative
system forms a basis if and only if its vectors span $L^d$. -/
theorem isRepBasis_iff_span_eq_top {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n} :
    IsRepBasis B j ↔ Submodule.span L (Set.range (repCol B j)) = ⊤ := by
  rw [isRepBasis_iff, and_iff_right_iff_imp]
  intro hspan
  apply linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge
  rw [Fintype.card_fin, Module.finrank_fin_fun]

/-- A representative system forms a basis if and only if `Matrix.repMatrix B j` has full rank
`d`. -/
theorem isRepBasis_iff_rank_repMatrix_eq_dim {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin d → Fin n} :
    IsRepBasis B j ↔ (repMatrix B j).rank = d := by
  rw [isRepBasis_iff_span_eq_top, Matrix.rank, range_mulVecLin_repMatrix]
  constructor
  · intro h
    rw [h, finrank_top, Module.finrank_fin_fun]
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [h, Module.finrank_fin_fun]

/-- A representative system forms a basis if and only if `Matrix.repMatrix B j` has nonzero
determinant. -/
theorem isRepBasis_iff_det_repMatrix_ne_zero {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin d → Fin n} :
    IsRepBasis B j ↔ (repMatrix B j).det ≠ 0 := by
  have hcol : repCol B j = (repMatrix B j).col := rfl
  rw [isRepBasis_iff_linearIndependent, hcol, ← Matrix.mulVec_injective_iff,
    mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Every vector in a basis of representatives is nonzero. -/
theorem repCol_ne_zero_of_isRepBasis {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n}
    (h : IsRepBasis B j) (i : Fin d) :
    repCol B j i ≠ 0 :=
  h.linearIndependent.ne_zero i

/-- Distinct column positions in a basis of representatives select distinct vectors. -/
theorem repCol_injective_of_isRepBasis {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin d → Fin n} (h : IsRepBasis B j) :
    Function.Injective (repCol B j) :=
  h.linearIndependent.injective

/-- Bundled `Module.Basis (Fin d) L (Fin d → L)` constructed from a proof of
`Matrix.IsRepBasis B j`. -/
noncomputable def repBasis {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n}
    (h : IsRepBasis B j) :
    Module.Basis (Fin d) L (Fin d → L) :=
  Module.Basis.mk h.linearIndependent h.span_eq_top.ge

/-- Evaluation of the bundled basis `Matrix.repBasis` at index `i : Fin d`. -/
@[simp, grind =]
theorem repBasis_apply {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n}
    (h : IsRepBasis B j) (i : Fin d) :
    repBasis h i = repCol B j i :=
  Module.Basis.mk_apply h.linearIndependent h.span_eq_top.ge i

/-- If `B` admits a basis of representatives, then `Matrix.blockConcat B` has full row rank `d`. -/
theorem rank_blockConcat_eq_of_isRepBasis {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin d → Fin n} (h : IsRepBasis B j) :
    (blockConcat B).rank = d := by
  have hle : Submodule.span L (Set.range (repCol B j)) ≤
      LinearMap.range (blockConcat B).mulVecLin := by
    rw [range_mulVecLin_blockConcat]
    apply Submodule.span_mono
    rintro v ⟨i, rfl⟩
    exact ⟨j i, i, rfl⟩
  rw [h.span_eq_top, top_le_iff] at hle
  rw [Matrix.rank, hle, finrank_top, Module.finrank_fin_fun]

/-- When `(blockConcat B).rank < d`, no basis of representatives exists. -/
theorem not_exists_isRepBasis_of_rank_lt {B : Fin n → Matrix (Fin d) (Fin d) L}
    (h : (blockConcat B).rank < d) :
    ¬ ∃ j, IsRepBasis B j := by
  rintro ⟨j, hj⟩
  exact h.ne (rank_blockConcat_eq_of_isRepBasis hj)

/-- Predicate stating that `j : Fin d → Fin n` defines a basis of representatives compatible with
the induced tail-space flag, i.e., a basis of representatives such that at every level `k : Fin n`
the tail representatives `repTailSet B j k` span `tailColSpace B k.castSucc`. -/
def IsCompatibleRepBasis (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) : Prop :=
  IsRepBasis B j ∧ ∀ k : Fin n, Submodule.span L (repTailSet B j k) = tailColSpace B k.castSucc

/-- Definitional characterization of `Matrix.IsCompatibleRepBasis`. -/
theorem isCompatibleRepBasis_def (B : Fin n → Matrix (Fin d) (Fin d) L) (j : Fin d → Fin n) :
    IsCompatibleRepBasis B j =
      (IsRepBasis B j ∧
        ∀ k : Fin n, Submodule.span L (repTailSet B j k) = tailColSpace B k.castSucc) :=
  rfl

/-- Equivalence unfolding `Matrix.IsCompatibleRepBasis`. -/
@[simp, grind =]
theorem isCompatibleRepBasis_iff {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n} :
    IsCompatibleRepBasis B j ↔
      IsRepBasis B j ∧
        ∀ k : Fin n, Submodule.span L (repTailSet B j k) = tailColSpace B k.castSucc :=
  Iff.rfl

/-- Underlying representative-basis proof of a compatible basis of representatives. -/
theorem IsCompatibleRepBasis.isRepBasis {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin d → Fin n} (h : IsCompatibleRepBasis B j) :
    IsRepBasis B j :=
  h.1

/-- Flag-spanning equality at level `k : Fin n` for a compatible basis of representatives. -/
theorem IsCompatibleRepBasis.span_repTailSet {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin d → Fin n} (h : IsCompatibleRepBasis B j) (k : Fin n) :
    Submodule.span L (repTailSet B j k) = tailColSpace B k.castSucc :=
  h.2 k

/-- When `(blockConcat B).rank < d`, no compatible basis of representatives exists. -/
theorem not_exists_isCompatibleRepBasis_of_rank_lt {B : Fin n → Matrix (Fin d) (Fin d) L}
    (h : (blockConcat B).rank < d) :
    ¬ ∃ j, IsCompatibleRepBasis B j := by
  rintro ⟨j, hj⟩
  exact not_exists_isRepBasis_of_rank_lt h ⟨j, hj.isRepBasis⟩

/-- When `n ≥ 1` and `(blockConcat B).rank = d`, matching the tail column spaces at all levels
`k : Fin n` already implies the basis condition at `k = 0`, characterizing
`Matrix.IsCompatibleRepBasis` purely by the tail-span equations. -/
theorem isCompatibleRepBasis_iff_forall_span_repTailSet [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} (hrank : (blockConcat B).rank = d)
    {j : Fin d → Fin n} :
    IsCompatibleRepBasis B j ↔
      ∀ k : Fin n, Submodule.span L (repTailSet B j k) = tailColSpace B k.castSucc := by
  rw [isCompatibleRepBasis_iff, and_iff_right_iff_imp]
  intro hspan
  rw [isRepBasis_iff_span_eq_top, ← repTailSet_zero B j, hspan 0]
  refine (tailRankProfile_eq_dim_iff_tailColSpace_eq_top B 0).mp ?_
  rw [tailRankProfile_zero, hrank]

/-- For any basis of representatives, the span of `repTailSet B j k` has dimension equal to the
number of column positions assigned to blocks `≥ k`. -/
theorem finrank_span_repTailSet_of_isRepBasis {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin d → Fin n} (hb : IsRepBasis B j) (k : Fin n) :
    Module.finrank L (Submodule.span L (repTailSet B j k)) =
      (Finset.univ.filter fun i : Fin d ↦ k ≤ j i).card := by
  set S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ k ≤ j i
  have hset : repTailSet B j k = Set.range (fun s : S ↦ repCol B j s.1) := by
    ext v
    simp [S, Subtype.exists]
  have hli : LinearIndependent L (fun s : S ↦ repCol B j s.1) :=
    hb.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [hset, finrank_span_eq_card hli, Fintype.card_coe]

/-- A basis of representatives compatible with the tail-space flag selects `tailRankProfile B k`
representatives from the tail blocks `≥ k`. -/
theorem card_Ici_eq_tailRankProfile_of_isCompatibleRepBasis
    {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n} (h : IsCompatibleRepBasis B j)
    (k : Fin n) :
    (Finset.univ.filter fun i : Fin d ↦ k ≤ j i).card = tailRankProfile B k := by
  rw [← finrank_span_repTailSet_of_isRepBasis h.isRepBasis k, h.span_repTailSet k,
    ← tailRankProfile_eq_finrank_tailColSpace]

private lemma card_val_le_eq_tailRankExt_of_isCompatibleRepBasis
    {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n} (h : IsCompatibleRepBasis B j)
    (m : Fin (n + 1)) :
    (Finset.univ.filter fun i : Fin d ↦ m.val ≤ (j i).val).card = tailRankExt B m := by
  refine Fin.lastCases ?_ ?_ m
  · have hemp : (Finset.univ.filter fun i : Fin d ↦ (Fin.last n).val ≤ (j i).val) = ∅ := by
      ext i
      simp only [Fin.val_last, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.card_empty, tailRankExt_last]
  · intro k
    have hset : (Finset.univ.filter fun i : Fin d ↦ k.castSucc.val ≤ (j i).val) =
        Finset.univ.filter (fun i : Fin d ↦ k ≤ j i) := by
      ext i
      simp
    rw [hset, tailRankExt_castSucc, card_Ici_eq_tailRankProfile_of_isCompatibleRepBasis h k]

/-- Every basis of representatives compatible with the tail-space flag selects `blockQuota B k`
representatives from block `k`, for every `k : Fin n`. -/
theorem card_eq_blockQuota_of_isCompatibleRepBasis {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin d → Fin n} (h : IsCompatibleRepBasis B j) (k : Fin n) :
    (Finset.univ.filter fun i : Fin d ↦ j i = k).card = blockQuota B k := by
  have hpart :
      (Finset.univ.filter fun i : Fin d ↦ k.castSucc.val ≤ (j i).val) =
        (Finset.univ.filter fun i : Fin d ↦ j i = k) ∪
          (Finset.univ.filter fun i : Fin d ↦ k.succ.val ≤ (j i).val) := by
    ext i
    simp only [Fin.val_castSucc, Fin.val_succ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Fin.ext_iff]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin d ↦ j i = k)
      (Finset.univ.filter fun i : Fin d ↦ k.succ.val ≤ (j i).val) := by
    rw [Finset.disjoint_filter]
    intro i _ hik hle
    rw [hik, Fin.val_succ] at hle
    omega
  have hcard :
      (Finset.univ.filter fun i : Fin d ↦ j i = k).card + tailRankExt B k.succ =
        tailRankExt B k.castSucc := by
    rw [← card_val_le_eq_tailRankExt_of_isCompatibleRepBasis h k.succ,
      ← card_val_le_eq_tailRankExt_of_isCompatibleRepBasis h k.castSucc,
      hpart, Finset.card_union_of_disjoint hdisj]
  rw [blockQuota_def]
  omega

/-- Quota characterization of compatibility: a basis of representatives `j` is compatible with the
tail-space flag if and only if it selects `blockQuota B k` representatives from block `k` for
every `k : Fin n`. -/
theorem isCompatibleRepBasis_iff_card_eq_blockQuota {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin d → Fin n} (hb : IsRepBasis B j) :
    IsCompatibleRepBasis B j ↔
      ∀ k : Fin n, (Finset.univ.filter fun i : Fin d ↦ j i = k).card = blockQuota B k := by
  constructor
  · exact card_eq_blockQuota_of_isCompatibleRepBasis
  · intro hq
    refine ⟨hb, fun k ↦ ?_⟩
    have hcard :
        (Finset.univ.filter fun i : Fin d ↦ k ≤ j i).card = tailRankProfile B k := by
      have hfib :
          (Finset.univ.filter fun i : Fin d ↦ k ≤ j i).card =
            ∑ m ∈ Finset.Ici k, (Finset.univ.filter fun i : Fin d ↦ j i = m).card := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := j) (t := Finset.Ici k)
          (fun _ hi ↦ Finset.mem_Ici.mpr (Finset.mem_filter.mp hi).2)]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        rintro rfl
        exact Finset.mem_Ici.mp hm
      rw [hfib]
      calc ∑ m ∈ Finset.Ici k, (Finset.univ.filter fun i : Fin d ↦ j i = m).card
          = ∑ m ∈ Finset.Ici k, blockQuota B m := Finset.sum_congr rfl fun m _ ↦ hq m
        _ = tailRankProfile B k := sum_Ici_blockQuota B k
    apply Submodule.eq_of_le_of_finrank_eq (span_repTailSet_le_tailColSpace B j k)
    rw [finrank_span_repTailSet_of_isRepBasis hb k, hcard,
      tailRankProfile_eq_finrank_tailColSpace]

/-- Combined characterization of `Matrix.IsCompatibleRepBasis` as the conjunction of
`Matrix.IsRepBasis` and the exact block-quota counts. -/
theorem isCompatibleRepBasis_iff_isRepBasis_and_card_eq_blockQuota
    {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n} :
    IsCompatibleRepBasis B j ↔
      IsRepBasis B j ∧
        ∀ k : Fin n, (Finset.univ.filter fun i : Fin d ↦ j i = k).card = blockQuota B k :=
  ⟨fun h ↦ ⟨h.isRepBasis, card_eq_blockQuota_of_isCompatibleRepBasis h⟩,
    fun ⟨hb, hq⟩ ↦ (isCompatibleRepBasis_iff_card_eq_blockQuota hb).mpr hq⟩

/-- Upper-bound quota criterion: if `j` is a basis of representatives and selects at most
`blockQuota B k` vectors from every block `k`, then equality holds in every block and `j` is
compatible with the tail-space flag. -/
theorem isCompatibleRepBasis_of_card_le_blockQuota {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin d → Fin n} (hb : IsRepBasis B j)
    (hle : ∀ k : Fin n, (Finset.univ.filter fun i : Fin d ↦ j i = k).card ≤ blockQuota B k) :
    IsCompatibleRepBasis B j := by
  rw [isCompatibleRepBasis_iff_card_eq_blockQuota hb]
  have hsum_card : (∑ k : Fin n, (Finset.univ.filter fun i : Fin d ↦ j i = k).card) = d := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin d))) (t := (Finset.univ : Finset (Fin n))) (f := j)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa using hfib.symm
  have hsum_quota : (∑ k : Fin n, blockQuota B k) = d :=
    sum_blockQuota_eq_dim_of_rank_eq (rank_blockConcat_eq_of_isRepBasis hb)
  have heq : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      (Finset.univ.filter fun i : Fin d ↦ j i = k).card = blockQuota B k :=
    (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hle k).mp (hsum_card.trans hsum_quota.symm)
  exact fun k ↦ heq k (Finset.mem_univ k)

end CompatibleRepBasis

/-! ### Trimming to the shortest full-rank tail -/

section Trimming

variable {L : Type*} [Field L] {d n : ℕ}

/-- Largest block index `k₀ : Fin n` whose tail matrix retains the full rank `(blockConcat B).rank`
of `B`. When `(blockConcat B).rank = d`, this is $\max\{k : w_k = d\}$. -/
noncomputable def trimLevel (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n] : Fin n :=
  (Finset.univ.filter fun k : Fin n ↦ tailRankProfile B k = (blockConcat B).rank).max'
    ⟨0, by simp⟩

/-- Definitional characterization of `Matrix.trimLevel`. -/
theorem trimLevel_def (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n] :
    trimLevel B =
      (Finset.univ.filter fun k : Fin n ↦ tailRankProfile B k = (blockConcat B).rank).max'
        ⟨0, by simp⟩ :=
  rfl

/-- At `Matrix.trimLevel B`, the tail rank profile attains `(blockConcat B).rank`. -/
@[simp, grind =]
theorem tailRankProfile_trimLevel (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n] :
    tailRankProfile B (trimLevel B) = (blockConcat B).rank :=
  (Finset.mem_filter.mp
    (Finset.max'_mem
      (Finset.univ.filter fun k : Fin n ↦ tailRankProfile B k = (blockConcat B).rank)
      ⟨0, by simp⟩)).2

/-- Order characterization of `Matrix.trimLevel`: an index `k : Fin n` satisfies
`k ≤ trimLevel B` if and only if `tailRankProfile B k = (blockConcat B).rank`. -/
theorem le_trimLevel_iff_tailRankProfile_eq_rank [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {k : Fin n} :
    k ≤ trimLevel B ↔ tailRankProfile B k = (blockConcat B).rank := by
  constructor
  · intro hk
    apply le_antisymm (tailRankProfile_le_rank_blockConcat B k)
    calc (blockConcat B).rank
        = tailRankProfile B (trimLevel B) := (tailRankProfile_trimLevel B).symm
      _ ≤ tailRankProfile B k := tailRankProfile_antitone B hk
  · intro hk
    exact Finset.le_max' _ k (by simp [hk])

/-- When `(blockConcat B).rank = d`, the tail rank at `Matrix.trimLevel B` equals `d`. -/
theorem tailRankProfile_trimLevel_of_rank_eq [NeZero n] {B : Fin n → Matrix (Fin d) (Fin d) L}
    (hrank : (blockConcat B).rank = d) :
    tailRankProfile B (trimLevel B) = d := by
  rw [tailRankProfile_trimLevel, hrank]

/-- When `(blockConcat B).rank = d`, `k ≤ trimLevel B` holds if and only if
`tailRankProfile B k = d`. -/
theorem le_trimLevel_iff_tailRankProfile_eq_dim [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} (hrank : (blockConcat B).rank = d) {k : Fin n} :
    k ≤ trimLevel B ↔ tailRankProfile B k = d := by
  rw [le_trimLevel_iff_tailRankProfile_eq_rank, hrank]

/-- Every block strictly preceding `Matrix.trimLevel B` has block quota zero
($r_1 = \cdots = r_{k_0 - 1} = 0$). -/
theorem blockQuota_eq_zero_of_lt_trimLevel [NeZero n] {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin n} (hj : j < trimLevel B) :
    blockQuota B j = 0 := by
  let j' : Fin n := ⟨j.val + 1, by omega⟩
  have hj_le : j ≤ trimLevel B := hj.le
  have hj'_le : j' ≤ trimLevel B := Fin.le_def.mpr hj
  have hsucc : j.succ = j'.castSucc := Fin.ext rfl
  rw [blockQuota_def, hsucc, tailRankExt_castSucc, tailRankExt_castSucc,
    le_trimLevel_iff_tailRankProfile_eq_rank.mp hj_le,
    le_trimLevel_iff_tailRankProfile_eq_rank.mp hj'_le, Nat.sub_self]

/-- No compatible basis of representatives selects a vector from any block preceding
`Matrix.trimLevel B`. -/
theorem trimLevel_le_of_isCompatibleRepBasis [NeZero n] {B : Fin n → Matrix (Fin d) (Fin d) L}
    {j : Fin d → Fin n} (h : IsCompatibleRepBasis B j) (i : Fin d) :
    trimLevel B ≤ j i := by
  by_contra hlt
  have hjlt : j i < trimLevel B := lt_of_not_ge hlt
  have hcard : (Finset.univ.filter fun s : Fin d ↦ j s = j i).card = 0 := by
    rw [card_eq_blockQuota_of_isCompatibleRepBasis h (j i),
      blockQuota_eq_zero_of_lt_trimLevel hjlt]
  have hmem : i ∈ Finset.univ.filter (fun s : Fin d ↦ j s = j i) := by simp
  rw [Finset.card_eq_zero.mp hcard] at hmem
  exact Finset.notMem_empty i hmem

/-- The trimmed length `n - (trimLevel B).val` is positive whenever `n ≥ 1`. -/
instance instNeZeroSubTrimLevel (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n] :
    NeZero (n - (trimLevel B).val) :=
  ⟨by omega⟩

/-- Trimmed ordered block sequence $B_{\mathrm{trim}} = (B_{k_0}, \ldots, B_n)$ starting at
`Matrix.trimLevel B`. -/
noncomputable def trimmedBlockSeq (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n] :
    Fin (n - (trimLevel B).val) → Matrix (Fin d) (Fin d) L :=
  fun m ↦ B ⟨(trimLevel B).val + m.val, by omega⟩

/-- Definitional characterization of `Matrix.trimmedBlockSeq`. -/
theorem trimmedBlockSeq_def (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n] :
    trimmedBlockSeq B = fun m ↦ B ⟨(trimLevel B).val + m.val, by omega⟩ :=
  rfl

/-- Evaluation of `Matrix.trimmedBlockSeq` at block offset `m`. -/
@[simp, grind =]
theorem trimmedBlockSeq_apply (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n]
    (m : Fin (n - (trimLevel B).val)) :
    trimmedBlockSeq B m = B ⟨(trimLevel B).val + m.val, by omega⟩ :=
  rfl

/-- Extended tail column spaces of `Matrix.trimmedBlockSeq B` coincide with those of `B` shifted
by `(trimLevel B).val`. -/
@[simp, grind =]
theorem tailColSpace_trimmedBlockSeq (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n]
    (m : Fin (n - (trimLevel B).val + 1)) :
    tailColSpace (trimmedBlockSeq B) m =
      tailColSpace B ⟨(trimLevel B).val + m.val, by omega⟩ := by
  rw [tailColSpace_def, tailColSpace_def]
  congr 1
  ext v
  constructor
  · rintro ⟨j', i, hj', rfl⟩
    exact ⟨⟨(trimLevel B).val + j'.val, by omega⟩, i, by dsimp; omega, rfl⟩
  · rintro ⟨j, i, hj, rfl⟩
    dsimp at hj
    refine ⟨⟨j.val - (trimLevel B).val, by omega⟩, i, by dsimp; omega, ?_⟩
    have hidx : (⟨(trimLevel B).val + (j.val - (trimLevel B).val), by omega⟩ : Fin n) = j :=
      Fin.ext (by dsimp; omega)
    simp [hidx]

/-- Extended tail ranks of `Matrix.trimmedBlockSeq B` coincide with those of `B` shifted by
`(trimLevel B).val`. -/
@[simp, grind =]
theorem tailRankExt_trimmedBlockSeq (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n]
    (m : Fin (n - (trimLevel B).val + 1)) :
    tailRankExt (trimmedBlockSeq B) m =
      tailRankExt B ⟨(trimLevel B).val + m.val, by omega⟩ := by
  rw [tailRankExt_def, tailColSpace_trimmedBlockSeq, tailRankExt_def]

/-- Tail rank profile of `Matrix.trimmedBlockSeq B` coincides with that of `B` shifted by
`(trimLevel B).val`. -/
@[simp, grind =]
theorem tailRankProfile_trimmedBlockSeq (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n]
    (m : Fin (n - (trimLevel B).val)) :
    tailRankProfile (trimmedBlockSeq B) m =
      tailRankProfile B ⟨(trimLevel B).val + m.val, by omega⟩ := by
  rw [← tailRankExt_castSucc, ← tailRankExt_castSucc, tailRankExt_trimmedBlockSeq]
  rfl

/-- Block quotas of `Matrix.trimmedBlockSeq B` coincide with those of `B` shifted by
`(trimLevel B).val`. -/
@[simp, grind =]
theorem blockQuota_trimmedBlockSeq (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n]
    (m : Fin (n - (trimLevel B).val)) :
    blockQuota (trimmedBlockSeq B) m =
      blockQuota B ⟨(trimLevel B).val + m.val, by omega⟩ := by
  rw [blockQuota_def, blockQuota_def, tailRankExt_trimmedBlockSeq, tailRankExt_trimmedBlockSeq]
  have hsucc :
      (⟨(trimLevel B).val + m.succ.val, by omega⟩ : Fin (n + 1)) =
        (⟨(trimLevel B).val + m.val, by omega⟩ : Fin n).succ :=
    Fin.ext (by simp [Nat.add_assoc])
  rw [hsucc]
  rfl

/-- Trimming preserves the full block-concatenation rank:
`(blockConcat (trimmedBlockSeq B)).rank = (blockConcat B).rank`. -/
@[simp, grind =]
theorem rank_blockConcat_trimmedBlockSeq (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n] :
    (blockConcat (trimmedBlockSeq B)).rank = (blockConcat B).rank := by
  rw [← tailRankExt_zero, tailRankExt_trimmedBlockSeq]
  have h0 :
      (⟨(trimLevel B).val + (0 : Fin (n - (trimLevel B).val + 1)).val, by omega⟩ : Fin (n + 1)) =
        (trimLevel B).castSucc :=
    Fin.ext (by simp)
  rw [h0, tailRankExt_castSucc, tailRankProfile_trimLevel]

/-- `Matrix.trimmedBlockSeq B` is already trimmed: its own `trimLevel` is `0` (it is the shortest
tail of `B` attaining `(blockConcat B).rank`). -/
@[simp, grind =]
theorem trimLevel_trimmedBlockSeq (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n] :
    trimLevel (trimmedBlockSeq B) = 0 := by
  apply Fin.ext
  by_contra hne
  have hpos : 0 < (trimLevel (trimmedBlockSeq B)).val := Nat.pos_of_ne_zero hne
  have hprof := tailRankProfile_trimLevel (trimmedBlockSeq B)
  rw [tailRankProfile_trimmedBlockSeq, rank_blockConcat_trimmedBlockSeq] at hprof
  have hle :
      (⟨(trimLevel B).val + (trimLevel (trimmedBlockSeq B)).val, by omega⟩ : Fin n) ≤
        trimLevel B :=
    le_trimLevel_iff_tailRankProfile_eq_rank.mpr hprof
  rw [Fin.le_def] at hle
  dsimp at hle
  omega

/-- Shifting block indices downward by `(trimLevel B).val` sends any compatible basis of
representatives for `B` to one for `Matrix.trimmedBlockSeq B`. -/
theorem isCompatibleRepBasis_trimmed_of_isCompatibleRepBasis [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n} (hj : IsCompatibleRepBasis B j) :
    IsCompatibleRepBasis (trimmedBlockSeq B)
      (fun i ↦ ⟨(j i).val - (trimLevel B).val, by omega⟩) := by
  set j' : Fin d → Fin (n - (trimLevel B).val) :=
    fun i ↦ ⟨(j i).val - (trimLevel B).val, by omega⟩
  have hge : ∀ i : Fin d, (trimLevel B).val ≤ (j i).val :=
    fun i ↦ trimLevel_le_of_isCompatibleRepBasis hj i
  have hrep : repCol (trimmedBlockSeq B) j' = repCol B j := by
    ext i r
    have hge_i := hge i
    have hidx : (⟨(trimLevel B).val + (j' i).val, by omega⟩ : Fin n) = j i :=
      Fin.ext (by dsimp [j']; omega)
    simp [hidx]
  have hb' : IsRepBasis (trimmedBlockSeq B) j' := by
    rw [isRepBasis_iff_linearIndependent, hrep]
    exact hj.isRepBasis.linearIndependent
  rw [isCompatibleRepBasis_iff_card_eq_blockQuota hb']
  intro m
  rw [blockQuota_trimmedBlockSeq,
    ← card_eq_blockQuota_of_isCompatibleRepBasis hj ⟨(trimLevel B).val + m.val, by omega⟩]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, j']
  have hge_i := hge i
  omega

/-- Shifting block indices upward by `(trimLevel B).val` lifts any compatible basis of
representatives for `Matrix.trimmedBlockSeq B` to one for `B`. -/
theorem isCompatibleRepBasis_of_isCompatibleRepBasis_trimmed [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {j' : Fin d → Fin (n - (trimLevel B).val)}
    (hj' : IsCompatibleRepBasis (trimmedBlockSeq B) j') :
    IsCompatibleRepBasis B (fun i ↦ ⟨(trimLevel B).val + (j' i).val, by omega⟩) := by
  set j : Fin d → Fin n := fun i ↦ ⟨(trimLevel B).val + (j' i).val, by omega⟩
  have hrep : repCol B j = repCol (trimmedBlockSeq B) j' := by
    ext i r
    simp [j]
  have hb : IsRepBasis B j := by
    rw [isRepBasis_iff_linearIndependent, hrep]
    exact hj'.isRepBasis.linearIndependent
  rw [isCompatibleRepBasis_iff_card_eq_blockQuota hb]
  intro k
  by_cases hk : k < trimLevel B
  · rw [blockQuota_eq_zero_of_lt_trimLevel hk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp only [Fin.ext_iff, j]
    have hklt : k.val < (trimLevel B).val := hk
    omega
  · have hkle : (trimLevel B).val ≤ k.val := le_of_not_gt hk
    let m : Fin (n - (trimLevel B).val) := ⟨k.val - (trimLevel B).val, by omega⟩
    have hkm : (⟨(trimLevel B).val + m.val, by omega⟩ : Fin n) = k :=
      Fin.ext (by dsimp [m]; omega)
    rw [← hkm, ← blockQuota_trimmedBlockSeq,
      ← card_eq_blockQuota_of_isCompatibleRepBasis hj' m]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, j, m]
    omega

/-- Canonical bijection between compatible bases of representatives for `B` and compatible bases
of representatives for `Matrix.trimmedBlockSeq B`, given by shifting block indices by
`(trimLevel B).val`. -/
noncomputable def compatibleRepBasisTrimEquiv (B : Fin n → Matrix (Fin d) (Fin d) L)
    [NeZero n] :
    { j : Fin d → Fin n // IsCompatibleRepBasis B j } ≃
      { j' : Fin d → Fin (n - (trimLevel B).val) //
        IsCompatibleRepBasis (trimmedBlockSeq B) j' } where
  toFun x :=
    ⟨fun i ↦ ⟨(x.1 i).val - (trimLevel B).val, by omega⟩,
      isCompatibleRepBasis_trimmed_of_isCompatibleRepBasis x.2⟩
  invFun y :=
    ⟨fun i ↦ ⟨(trimLevel B).val + (y.1 i).val, by omega⟩,
      isCompatibleRepBasis_of_isCompatibleRepBasis_trimmed y.2⟩
  left_inv x := by
    ext i
    have hge : (trimLevel B).val ≤ (x.1 i).val := trimLevel_le_of_isCompatibleRepBasis x.2 i
    dsimp
    omega
  right_inv y := by
    ext i
    dsimp
    omega

/-- Forward evaluation of `Matrix.compatibleRepBasisTrimEquiv` on the underlying block-index
selection. -/
@[simp, grind =]
theorem compatibleRepBasisTrimEquiv_apply_coe (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n]
    (x : { j : Fin d → Fin n // IsCompatibleRepBasis B j }) (i : Fin d) :
    (compatibleRepBasisTrimEquiv B x : Fin d → Fin (n - (trimLevel B).val)) i =
      ⟨(x.1 i).val - (trimLevel B).val, by omega⟩ :=
  rfl

/-- Inverse evaluation of `Matrix.compatibleRepBasisTrimEquiv` on the underlying block-index
selection. -/
@[simp, grind =]
theorem compatibleRepBasisTrimEquiv_symm_apply_coe (B : Fin n → Matrix (Fin d) (Fin d) L)
    [NeZero n]
    (y : { j' : Fin d → Fin (n - (trimLevel B).val) //
      IsCompatibleRepBasis (trimmedBlockSeq B) j' })
    (i : Fin d) :
    ((compatibleRepBasisTrimEquiv B).symm y : Fin d → Fin n) i =
      ⟨(trimLevel B).val + (y.1 i).val, by omega⟩ :=
  rfl

/-- `Matrix.compatibleRepBasisTrimEquiv` preserves the selected representative vectors. -/
@[simp, grind =]
theorem repCol_compatibleRepBasisTrimEquiv (B : Fin n → Matrix (Fin d) (Fin d) L) [NeZero n]
    (x : { j : Fin d → Fin n // IsCompatibleRepBasis B j }) :
    repCol (trimmedBlockSeq B) (compatibleRepBasisTrimEquiv B x).1 = repCol B x.1 := by
  ext i r
  have hge : (trimLevel B).val ≤ (x.1 i).val := trimLevel_le_of_isCompatibleRepBasis x.2 i
  have hidx :
      (⟨(trimLevel B).val + ((x.1 i).val - (trimLevel B).val), by omega⟩ : Fin n) = x.1 i :=
    Fin.ext (by dsimp; omega)
  simp [hidx]

/-- `(Matrix.compatibleRepBasisTrimEquiv B).symm` preserves the selected representative vectors. -/
@[simp, grind =]
theorem repCol_compatibleRepBasisTrimEquiv_symm (B : Fin n → Matrix (Fin d) (Fin d) L)
    [NeZero n]
    (y : { j' : Fin d → Fin (n - (trimLevel B).val) //
      IsCompatibleRepBasis (trimmedBlockSeq B) j' }) :
    repCol B ((compatibleRepBasisTrimEquiv B).symm y).1 = repCol (trimmedBlockSeq B) y.1 := by
  ext i r
  simp

/-- Existence equivalence of the compatible-basis problem under trimming: `B` admits a compatible
basis of representatives if and only if `Matrix.trimmedBlockSeq B` admits one. -/
theorem exists_isCompatibleRepBasis_iff_trimmed (B : Fin n → Matrix (Fin d) (Fin d) L)
    [NeZero n] :
    (∃ j, IsCompatibleRepBasis B j) ↔
      (∃ j', IsCompatibleRepBasis (trimmedBlockSeq B) j') := by
  rw [← nonempty_subtype, ← nonempty_subtype]
  exact (compatibleRepBasisTrimEquiv B).nonempty_congr

end Trimming

end Papers.arxiv_2610_03353
