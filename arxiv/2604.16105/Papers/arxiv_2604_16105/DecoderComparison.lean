module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.FibreWiseDecoding
public import Papers.arxiv_2604_16105.Interleaving
public import Papers.arxiv_2604_16105.RadicalDecoding
public import Papers.arxiv_2604_16105.TensorCounting
public import Papers.arxiv_2604_16105.TensorRankBounds
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Tactic.Ring

/-!
# Decoder Comparisons, Subcode $\mathcal{C}^\star$, and Tensor-Rank Guarantees

This module formalizes the finite-parameter decoder comparisons and subcode $\mathcal{C}^\star$
results in Subsections 5.2 and 5.3 (lines 1371–1454) of Eimear Byrne, Alain Couvreur, and
Lucien François, *"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`):

1. **Remark 5.2 (lines 1374–1378)**: Min-max column-rank lower bound
   `sInf_max_col_vecRankWeight_le`, equality witness `matrixTensorRank_constCols_eq`, and the
   maximal-gap pair `remark5_2_T1`, `remark5_2_T2`.
2. **Proposition 5.3 & Table 1 Finite-$n$ Bounds (lines 1381–1407) + Erratum**: Counts `snNat`,
   `t1Nat`, `t2Nat`, exact dimensions `finrank_evalRothCode_rect_sub_three` ($n(n-2)$) and
   `finrank_evalRothCode_sq_sub_three` ($(n-2)^2$), counterexample `table1_dim_counterexample` at
   $n = 3$, row-wise `correctableErrsAlg1Row` (Algorithm 1'), and finite-$n$ lower bounds.
3. **Remark 5.4 ($\mathcal{C}^\star$, lines 1410–1429) +
   Erratum**: Excluded index set `exclIndexSet` ($|\mathcal{I}| = 2n - 3$), exact count
   `card_rothParityPairs_three` ($|\mathcal{S}(n, 3, 3; q)| = 3$), subcode `subcodeCStar`
   ($\dim_L \mathcal{C}^\star = n^2 - 2n$), counterexample `remark5_4_poly_swap_counterexample`,
   surjectivity `surjective_restrict_evalRothCode_rothSupport_three`, minimum distance
   `le_minTensorRankDist_evalRothCode_rothSupport_three`, and `subcodeCStar_unique_decoding`.
4. **Proposition 5.5 (`\label{prop:comparisonfibreradical}`, lines 1433–1454) + Errata**:
   `prop5_5_part1` ($\mu + 3 \le n$) and `prop5_5_part1_counterexample` ($\mu \in \{n-2, n-1\}$);
   `prop5_5_part2_impl`, `prop5_5_remark_l1452`, `prop5_5_part2_witness` ($\mu + 4 \le n$), and
   `prop5_5_part2_counterexample` ($\mu = n - 3$).

(Asymptotic equivalents, Corollary 5.7, Proposition 5.9, Remark 5.10, and the Subsection 5.4
interleaved comparison live in `DecoderAsymptotics.lean`.)

## Source correspondence

- Subsection 5.2 (lines 1371–1429): Remark 5.2, Proposition 5.3 (finite-$n$ bounds), Table 1,
  and Remark 5.4.
- Subsection 5.3 (lines 1431–1455): Proposition 5.5 and
  Remark 5.6 (line 1452).

## Formalization Notes

- Table 1 (line 1391) prints dimensions $n(n - 3)$ and $(n - 3)^2$ instead of $n(n - 2)$ and
  $(n - 2)^2$ (`table1_dim_counterexample`).
- Remark 5.4 (line 1418) swaps $X$ and $Y$ in $f(X, Y)$ (`remark5_4_poly_swap_counterexample`).
- Proposition 5.5 (lines 1435–1451) requires $\mu + 3 \le n$ for Part 1
  (`prop5_5_part1_counterexample`) and $\mu + 4 \le n$ for the second clause of Part 2
  (`prop5_5_part2_counterexample`).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2604_16105

/-! ### Shared Basis-Span Helpers -/

section Helpers

private lemma vecRankWeight_eq_card_basis_image {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n m : ℕ} (α : Module.Basis (Fin n) F L) (w : Fin m → L) (S : Finset (Fin n))
    (h1 : ∀ i : Fin m, w i = 0 ∨ ∃ j ∈ S, w i = α j)
    (h2 : ∀ j ∈ S, ∃ i : Fin m, w i = α j) :
    vecRankWeight F w = S.card := by
  have hspan : Submodule.span F (Set.range w) = Submodule.span F (α '' (S : Set (Fin n))) := by
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨i, rfl⟩
      rcases h1 i with h0 | ⟨j, hj, hij⟩
      · rw [h0]; exact Submodule.zero_mem _
      · exact hij ▸ Submodule.subset_span ⟨j, hj, rfl⟩
    · rintro _ ⟨j, hj, rfl⟩
      obtain ⟨i, hi⟩ := h2 j hj
      exact hi ▸ Submodule.subset_span ⟨i, rfl⟩
  rw [vecRankWeight_def, hspan, Set.image_eq_range]
  exact (finrank_span_eq_card (α.linearIndependent.comp Subtype.val Subtype.val_injective)).trans
    (Fintype.card_coe S)

private lemma vecRankWeight_prefix_basis {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n : ℕ} (α : Module.Basis (Fin n) F L) {a : ℕ} (ha : a ≤ n) :
    vecRankWeight F (fun i₁ : Fin n ↦ if i₁.1 < a then α i₁ else 0) = a := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < a
  have hScard : S.card = a := by
    refine (Finset.card_bij (fun (i : Fin n) _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ?_).trans (Finset.card_range a)
    exact ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  have hcard := vecRankWeight_eq_card_basis_image α
    (fun i₁ : Fin n ↦ if i₁.1 < a then α i₁ else 0) S
    (fun i ↦ by
      by_cases hi : i.1 < a
      · exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, by simp [hi]⟩
      · exact Or.inl (by simp [hi]))
    (fun j hj ↦ ⟨j, by simp [(Finset.mem_filter.mp hj).2]⟩)
  exact hcard.trans hScard

end Helpers

/-! ### Remark 5.2 (lines 1374–1378): Min-Max Column Rank Bound and Gap Witnesses -/

section Remark5_2

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **Remark 5.2 (lines 1374–1375)**: For $1 \le \kappa \le n$ (and indeed any $\kappa \le n$) and
$T \in L^{n \times n}$,
$$\min_{|J| = \kappa} \max_{i_2 \in J} \mathrm{rank}_F(T[:, i_2]) \le \mathrm{trank}_F(T).$$ -/
theorem sInf_max_col_vecRankWeight_le [FiniteDimensional F L] {n κ : ℕ}
    (hκn : κ ≤ n) (T : Matrix (Fin n) (Fin n) L) :
    sInf {m : ℕ | ∃ J : Finset (Fin n),
        J.card = κ ∧ J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ T i₁ i₂)) = m} ≤
      matrixTensorRank F T := by
  obtain ⟨J, _, hJ⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hκn)
  have hmem : J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ T i₁ i₂)) ∈
      {m : ℕ | ∃ J : Finset (Fin n),
        J.card = κ ∧ J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ T i₁ i₂)) = m} :=
    ⟨J, hJ, rfl⟩
  exact (Nat.sInf_le hmem).trans
    (Finset.sup_le fun i₂ _ ↦ vecRankWeight_col_le_matrixTensorRank T i₂)

/-- **Remark 5.2 (line 1375)**: A matrix $T = [c^\top, \dots, c^\top]$ with all columns equal to
$c \in L^n$ satisfies $\mathrm{trank}_F(T) = \mathrm{rank}_F(c)$. -/
theorem matrixTensorRank_constCols_eq [FiniteDimensional F L] {n : ℕ} [NeZero n]
    (c : Fin n → L) :
    matrixTensorRank F (Matrix.of fun i₁ (_ : Fin n) ↦ c i₁) = vecRankWeight F c := by
  let T : Matrix (Fin n) (Fin n) L := Matrix.of fun i₁ _ ↦ c i₁
  refine le_antisymm ?_ (vecRankWeight_col_le_matrixTensorRank T 0)
  let W : Submodule F L := Submodule.span F (Set.range c)
  let b : Module.Basis (Fin (Module.finrank F W)) F W := Module.finBasis F W
  let a : Fin (Module.finrank F W) → Fin n → F := fun k i₁ ↦
    b.repr ⟨c i₁, Submodule.subset_span ⟨i₁, rfl⟩⟩ k
  let bVec : Fin (Module.finrank F W) → Fin n → F := fun _ _ ↦ 1
  let γ : Fin (Module.finrank F W) → L := fun k ↦ (b k : L)
  refine matrixTensorRank_le_of_hasMatrixTensorRankLe ⟨a, bVec, γ, ?_⟩
  ext i₁ i₂
  simp only [Matrix.of_apply, Matrix.sum_apply, scaleBaseMatrix_apply, outerMatrix_apply,
    bVec, mul_one]
  have hsum : c i₁ = ∑ k, (b.repr ⟨c i₁, Submodule.subset_span ⟨i₁, rfl⟩⟩ k : F) • (b k : L) := by
    have h := congrArg Subtype.val (b.sum_repr ⟨c i₁, Submodule.subset_span ⟨i₁, rfl⟩⟩).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
  exact hsum.trans rfl

/-- **Remark 5.2 (line 1375)**: For $1 \le \kappa \le n$ and $T = [c^\top, \dots, c^\top]$, the
min-max column-rank lower bound equals $\mathrm{rank}_F(c) = \mathrm{trank}_F(T)$. -/
theorem sInf_max_col_vecRankWeight_constCols_eq {n κ : ℕ}
    (hκ1 : 1 ≤ κ) (hκn : κ ≤ n) (c : Fin n → L) :
    let T : Matrix (Fin n) (Fin n) L := Matrix.of fun i₁ _ ↦ c i₁
    sInf {m : ℕ | ∃ J : Finset (Fin n),
        J.card = κ ∧ J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ T i₁ i₂)) = m} =
      vecRankWeight F c := by
  intro T
  obtain ⟨J₀, _, hJ₀⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hκn)
  have hS : {m : ℕ | ∃ J : Finset (Fin n),
      J.card = κ ∧ J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ T i₁ i₂)) = m} =
      {vecRankWeight F c} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨J, hJ, rfl⟩
      simpa [T] using Finset.sup_const (Finset.card_pos.mp (hJ.symm ▸ hκ1)) (vecRankWeight F c)
    · rintro rfl
      exact ⟨J₀, hJ₀, by
        simpa [T] using Finset.sup_const (Finset.card_pos.mp (hJ₀.symm ▸ hκ1)) (vecRankWeight F c)⟩
  rw [hS, csInf_singleton]

/-- First gap-pair matrix $T_1$ of Remark 5.2 (line 1377, 0-indexed): entries are $\alpha_{i_1}$
for $i_1 < a$ and $i_2 < n - \kappa$, and $0$ otherwise. -/
def remark5_2_T1 {n : ℕ} (α : Fin n → L) (a κ : ℕ) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i₁ i₂ ↦ if i₁.1 < a ∧ i₂.1 < n - κ then α i₁ else 0

/-- Second gap-pair matrix $T_2$ of Remark 5.2 (line 1377, 0-indexed): entries are $\alpha_{i_1}$
for $i_1 < a$, and $0$ otherwise. -/
def remark5_2_T2 {n : ℕ} (α : Fin n → L) (a : ℕ) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i₁ _ ↦ if i₁.1 < a then α i₁ else 0

@[simp] lemma remark5_2_T1_apply {n : ℕ} (α : Fin n → L) (a κ : ℕ) (i₁ i₂ : Fin n) :
    remark5_2_T1 α a κ i₁ i₂ = if i₁.1 < a ∧ i₂.1 < n - κ then α i₁ else 0 := by rfl

@[simp] lemma remark5_2_T2_apply {n : ℕ} (α : Fin n → L) (a : ℕ) (i₁ i₂ : Fin n) :
    remark5_2_T2 α a i₁ i₂ = if i₁.1 < a then α i₁ else 0 := by rfl

/-- **Remark 5.2 (line 1377)**: For $a \le n$ and $1 \le \kappa < n$,
$\mathrm{trank}_F(T_1) = a$ and the min-max RHS for $T_1$ equals $0$. -/
theorem remark5_2_T1_spec {n a κ : ℕ} (α : Module.Basis (Fin n) F L)
    (ha : a ≤ n) (hκ1 : 1 ≤ κ) (hκn : κ < n) :
    matrixTensorRank F (remark5_2_T1 (α : Fin n → L) a κ) = a ∧
      sInf {m : ℕ | ∃ J : Finset (Fin n),
          J.card = κ ∧
            J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ remark5_2_T1 α a κ i₁ i₂)) = m} = 0 := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have hwc := vecRankWeight_prefix_basis α ha
  have hrk : matrixTensorRank F (remark5_2_T1 (α : Fin n → L) a κ) = a := by
    refine le_antisymm ?_ ?_
    · let aVec : Fin a → Fin n → F := fun k i₁ ↦ if i₁.1 = k.1 then 1 else 0
      let bVec : Fin a → Fin n → F := fun _ i₂ ↦ if i₂.1 < n - κ then 1 else 0
      let γ : Fin a → L := fun k ↦ α ⟨k.1, lt_of_lt_of_le k.2 ha⟩
      refine matrixTensorRank_le_of_hasMatrixTensorRankLe ⟨aVec, bVec, γ, ?_⟩
      ext i₁ i₂
      simp only [remark5_2_T1_apply, Matrix.sum_apply, scaleBaseMatrix_apply, outerMatrix_apply]
      by_cases h1 : i₁.1 < a
      · rw [Finset.sum_eq_single (⟨i₁.1, h1⟩ : Fin a)]
        · by_cases h2 : i₂.1 < n - κ <;> simp [aVec, bVec, γ, h1, h2]
        · intro k _ hk; simp [aVec, show i₁.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · have hzero : (∑ k : Fin a, (aVec k i₁ * bVec k i₂) • γ k) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [aVec, show i₁.1 ≠ k.1 by omega]
        simp [hzero, h1]
    · let col0 : Fin n := ⟨0, by omega⟩
      have hcol0 : (fun i₁ ↦ remark5_2_T1 (α : Fin n → L) a κ i₁ col0) =
          (fun i₁ ↦ if i₁.1 < a then α i₁ else 0) := by
        ext i₁; simp [remark5_2_T1_apply, col0, show 0 < n - κ by omega]
      have h := vecRankWeight_col_le_matrixTensorRank (F := F)
        (remark5_2_T1 (α : Fin n → L) a κ) col0
      rwa [hcol0, hwc] at h
  have hmin : sInf {m : ℕ | ∃ J : Finset (Fin n),
      J.card = κ ∧
        J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ remark5_2_T1 α a κ i₁ i₂)) = m} = 0 := by
    let J : Finset (Fin n) := Finset.univ.filter fun i₂ : Fin n ↦ n - κ ≤ i₂.1
    have hJcard : J.card = κ := by
      have hbij : J.card = (Finset.Ico (n - κ) n).card := Finset.card_bij
        (fun (i : Fin n) _ ↦ i.1)
        (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    have hJsup : J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ remark5_2_T1 α a κ i₁ i₂)) = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i₂ hi₂ ↦ ?_)
      have hge := (Finset.mem_filter.mp hi₂).2
      have hcol : (fun i₁ ↦ remark5_2_T1 (α : Fin n → L) a κ i₁ i₂) = 0 := by
        ext i₁; simp [remark5_2_T1_apply, show ¬ i₂.1 < n - κ by omega]
      rw [hcol, vecRankWeight_zero]
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨J, hJcard, hJsup⟩)
  exact ⟨hrk, hmin⟩

/-- **Remark 5.2 (line 1377)**: For $a \le n$ and $1 \le \kappa \le n$,
$\mathrm{trank}_F(T_2) = a$ and the min-max RHS for $T_2$ equals $a$. -/
theorem remark5_2_T2_spec {n a κ : ℕ} (α : Module.Basis (Fin n) F L)
    (ha : a ≤ n) (hκ1 : 1 ≤ κ) (hκn : κ ≤ n) :
    matrixTensorRank F (remark5_2_T2 (α : Fin n → L) a) = a ∧
      sInf {m : ℕ | ∃ J : Finset (Fin n),
          J.card = κ ∧
            J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ remark5_2_T2 α a i₁ i₂)) = m} = a := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have : NeZero n := ⟨by omega⟩
  have hwc := vecRankWeight_prefix_basis α ha
  exact ⟨(matrixTensorRank_constCols_eq (F := F) _).trans hwc,
    (sInf_max_col_vecRankWeight_constCols_eq (F := F) hκ1 hκn _).trans hwc⟩

end Remark5_2

/-! ### Proposition 5.3 & Table 1: Finite-$n$ Dimensions and Correctable Error Counts -/

section Proposition5_3Finite

/-- The count $S_n = 1 + \binom{n}{1}_q^2 (q - 1)$ of vectors in $L^n$ of $\mathbb{F}_q$-rank
weight at most $1$ (proof of Proposition 5.3, line 1399). -/
def snNat (q n : ℕ) : ℕ :=
  1 + qBinom q n 1 ^ 2 * (q - 1)

theorem snNat_def (q n : ℕ) : snNat q n = 1 + qBinom q n 1 ^ 2 * (q - 1) := by rfl

/-- Identification of `snNat q n` with $\sum_{r=0}^1 \mathfrak{n}(\mathbb{F}_q^{n \times n}, r)$.
-/
theorem snNat_eq_sum_rankCount (q n : ℕ) :
    snNat q n = ∑ r ∈ Finset.range 2, Matrix.rankCount q n n r := by
  rw [Finset.sum_range_succ, Finset.sum_range_one, Matrix.rankCount_zero_rank,
    Matrix.rankCount_def, Matrix.cardGL_one, ← sq, snNat_def]

/-- Finite-$n$ cardinality lower bound $T_n^{(1)} = S_n^n$ for Algorithm 1 / 1' in Proposition 5.3
(line 1400). -/
def t1Nat (q n : ℕ) : ℕ :=
  snNat q n ^ n

theorem t1Nat_def (q n : ℕ) : t1Nat q n = snNat q n ^ n := by rfl

/-- Finite-$n$ cardinality lower bound $T_n^{(2)} = n S_n^{n-1}(q^{n^2} - S_n) + S_n^n$ for
Algorithm 2 in Proposition 5.3 (line 1400). -/
def t2Nat (q n : ℕ) : ℕ :=
  n * snNat q n ^ (n - 1) * (q ^ (n ^ 2) - snNat q n) + snNat q n ^ n

theorem t2Nat_def (q n : ℕ) :
    t2Nat q n = n * snNat q n ^ (n - 1) * (q ^ (n ^ 2) - snNat q n) + snNat q n ^ n := by rfl

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- Exact dimension of $\mathcal{C}_\alpha(\llbracket 0, n - 1 \rrbracket \times
\llbracket 0, n - 3 \rrbracket)$ for $n \ge 3$ (repaired Table 1, line 1391):
$n(n - 2)$, correcting the printed $n(n - 3)$. -/
theorem finrank_evalRothCode_rect_sub_three {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    Module.finrank L (evalRothCode α (finIic (n - 1) ×ˢ finIic (n - 3))) = n * (n - 2) := by
  rw [finrank_evalRothCode, Finset.card_product, card_finIic (by omega), card_finIic (by omega),
    Nat.sub_add_cancel (by omega), show n - 3 + 1 = n - 2 by omega]

/-- Exact dimension of $\mathcal{C}_\alpha(\llbracket 0, n - 3 \rrbracket^2)$ for $n \ge 3$
(repaired Table 1, line 1391): $(n - 2)^2$, correcting the printed $(n - 3)^2$. -/
theorem finrank_evalRothCode_sq_sub_three {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    Module.finrank L (evalRothCode α (finIic (n - 3) ×ˢ finIic (n - 3))) = (n - 2) ^ 2 := by
  rw [finrank_evalRothCode, Finset.card_product, card_finIic (by omega),
    show n - 3 + 1 = n - 2 by omega, ← sq]

/-- **Erratum in Table 1 (line 1391)**: At $n = 3$, Table 1 prints dimensions $n(n-3) = 0$ and
$(n-3)^2 = 0$, whereas the actual dimensions are $3 \ne 0$ and $1 \ne 0$. -/
theorem table1_dim_counterexample (α : Module.Basis (Fin 3) F L) :
    Module.finrank L (evalRothCode α (finIic (3 - 1) ×ˢ finIic (3 - 3))) = 3 ∧
      Module.finrank L (evalRothCode α (finIic (3 - 1) ×ˢ finIic (3 - 3))) ≠ 3 * (3 - 3) ∧
      Module.finrank L (evalRothCode α (finIic (3 - 3) ×ˢ finIic (3 - 3))) = 1 ∧
      Module.finrank L (evalRothCode α (finIic (3 - 3) ×ˢ finIic (3 - 3))) ≠ (3 - 3) ^ 2 := by
  have h1 := finrank_evalRothCode_rect_sub_three (by omega : 3 ≤ 3) α
  have h2 := finrank_evalRothCode_sq_sub_three (by omega : 3 ≤ 3) α
  omega

/-- Correctable error set of row-wise Algorithm 1' (`alg1RowDec`) on
$\mathcal{C}_\alpha(\llbracket 0, \mu_1 \rrbracket \times \llbracket 0, \mu_2 \rrbracket)$. -/
def correctableErrsAlg1Row {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ) :
    Set (Matrix (Fin n) (Fin n) L) :=
  {E : Matrix (Fin n) (Fin n) L |
    ∀ C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂),
      alg1RowDec α (finIic μ₁ ×ˢ finIic μ₂) (C + E) = C}

theorem correctableErrsAlg1Row_def {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ) :
    correctableErrsAlg1Row α μ₁ μ₂ =
      {E : Matrix (Fin n) (Fin n) L |
        ∀ C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂),
          alg1RowDec α (finIic μ₁ ×ˢ finIic μ₂) (C + E) = C} := by rfl

@[simp, grind =] lemma mem_correctableErrsAlg1Row {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ) (E : Matrix (Fin n) (Fin n) L) :
    E ∈ correctableErrsAlg1Row α μ₁ μ₂ ↔
      ∀ C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂),
        alg1RowDec α (finIic μ₁ ×ˢ finIic μ₂) (C + E) = C := Iff.rfl

/-- **Proposition 5.3 (finite-$n$ bound for Algorithm 1, line 1400)**: For $n \ge 3$ and any
$\mu_2$, $|\mathcal{E}_1(\llbracket 0, n-3 \rrbracket \times \llbracket 0, \mu_2 \rrbracket)|
\ge T_n^{(1)} = S_n^n$. -/
theorem card_correctableErrsAlg1_sub_three_ge {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (α : Module.Basis (Fin n) F L) (μ₂ : ℕ) :
    t1Nat (Fintype.card F) n ≤ Nat.card (correctableErrsAlg1 α (n - 3) μ₂) := by
  have hge := card_correctableErrsAlg1_ge α (by omega : n - 3 < n) μ₂
  have hrad : (n - (n - 3) - 1) / 2 + 1 = 2 := by omega
  rwa [hrad, ← snNat_eq_sum_rankCount] at hge

/-- **Proposition 5.3 (finite-$n$ bound for row-wise Algorithm 1' on
$\llbracket 0, n-1 \rrbracket \times \llbracket 0, n-3 \rrbracket$, line 1400)**: For $n \ge 3$,
Algorithm 1' corrects at least $T_n^{(1)} = S_n^n$ errors. -/
theorem card_correctableErrsAlg1Row_rect_sub_three_ge {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    t1Nat (Fintype.card F) n ≤ Nat.card (correctableErrsAlg1Row α (n - 1) (n - 3)) := by
  have hswap : ∀ {a b : ℕ} (ha : a < n) (hb : b < n) (C : Matrix (Fin n) (Fin n) L),
      C ∈ evalRothCode α (finIic a ×ˢ finIic b) →
        Cᵀ ∈ evalRothCode α (finIic b ×ˢ finIic a) := fun ha hb C hC ↦ by
    rw [mem_evalRothCode_product_iff α hb ha]
    have hC' := (mem_evalRothCode_product_iff α ha hb C).mp hC
    exact ⟨fun i₁ ↦ hC'.2 i₁, fun i₂ ↦ hC'.1 i₂⟩
  have heq : Nat.card (correctableErrsAlg1Row α (n - 1) (n - 3)) =
      Nat.card (correctableErrsAlg1 α (n - 3) (n - 1)) := by
    refine Nat.card_congr
      { toFun := fun E ↦ ⟨E.1ᵀ, (mem_correctableErrsAlg1 _ _ _ _).mpr fun C hC ↦ ?_⟩
        invFun := fun E ↦ ⟨E.1ᵀ, (mem_correctableErrsAlg1Row _ _ _ _).mpr fun C hC ↦ ?_⟩
        left_inv := fun E ↦ Subtype.ext (Matrix.transpose_transpose E.1)
        right_inv := fun E ↦ Subtype.ext (Matrix.transpose_transpose E.1) }
    · have hdec := (mem_correctableErrsAlg1Row _ _ _ _).mp E.2 Cᵀ (hswap (by omega) (by omega) C hC)
      ext i₁ i₂
      have hdec' := congr_fun (congr_fun hdec i₂) i₁
      rw [alg1RowDec_apply, maxProj2_finIic_prod (n - 1) (by omega : n - 3 < n),
        Matrix.transpose_apply] at hdec'
      rw [alg1ColDec_apply, maxProj1_finIic_prod (by omega : n - 3 < n) (n - 1)]
      have heqfun : (fun r ↦ (C + E.1ᵀ) r i₂) = (Cᵀ + E.1) i₂ := by ext r; simp
      rwa [heqfun]
    · have hdec := (mem_correctableErrsAlg1 _ _ _ _).mp E.2 Cᵀ (hswap (by omega) (by omega) C hC)
      ext i₁ i₂
      have hdec' := congr_fun (congr_fun hdec i₂) i₁
      rw [alg1ColDec_apply, maxProj1_finIic_prod (by omega : n - 3 < n) (n - 1),
        Matrix.transpose_apply] at hdec'
      rw [alg1RowDec_apply, maxProj2_finIic_prod (n - 1) (by omega : n - 3 < n)]
      have heqfun : (C + E.1ᵀ) i₁ = (fun r ↦ (Cᵀ + E.1) r i₁) := by ext r; simp
      rwa [heqfun]
  rw [heq]
  exact card_correctableErrsAlg1_sub_three_ge hn α (n - 1)

/-- Column-wise Algorithm 1 (`alg1ColDec`) on $\mathcal{C}_\alpha(\llbracket 0, n-1 \rrbracket
\times \llbracket 0, n-3 \rrbracket)$ has column decoding radius $0$ and only corrects $E = 0$,
explaining why Table 1 / line 1400 apply row-wise Algorithm 1' (`alg1RowDec`) on that code. -/
theorem correctableErrsAlg1_rect_sub_three_eq_singleton_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    correctableErrsAlg1 α (n - 1) (n - 3) = {0} := by
  ext E
  simp only [mem_correctableErrsAlg1, Set.mem_singleton_iff]
  constructor
  · intro hE
    have h0 := hE 0 (evalRothCode α _).zero_mem
    rw [zero_add] at h0
    have hmax : maxProj1 (finIic (n := n) (n - 1) ×ˢ finIic (n - 3)) = n - 1 :=
      maxProj1_finIic_prod (by omega : n - 1 < n) (n - 3)
    have hid : alg1ColDec α (finIic (n - 1) ×ˢ finIic (n - 3)) E = E := by
      ext i₁ i₂
      rw [alg1ColDec_apply, hmax, Nat.sub_add_cancel (by omega), gabDec_eq_self_of_le le_rfl]
    rwa [hid] at h0
  · rintro rfl C hC
    exact alg1ColDec_eq_of_colMaxRankWeight_le α _ hC
      (colMaxRankWeight_zero.le.trans (Nat.zero_le _))

/-- **Proposition 5.3 (finite-$n$ bound for Algorithm 2, line 1400)**: For $n \ge 3$,
$|\mathcal{E}_2(\llbracket 0, n-3 \rrbracket^2)| \ge T_n^{(2)} =
n S_n^{n-1} (q^{n^2} - S_n) + S_n^n$. -/
theorem card_correctableErrsAlg2_sq_sub_three_ge {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    t2Nat (Fintype.card F) n ≤ Nat.card (correctableErrsAlg2 α (n - 3) (n - 3)) := by
  have hge := card_correctableErrsAlg2_ge α (by omega : n - 3 < n) (by omega : n - 3 < n)
  dsimp only at hge
  have hrad : (n - (n - 3) - 1) / 2 + 1 = 2 := by omega
  have hκ : (n + (n - 3) + 2) / 2 = n - 1 := by omega
  have hn1 : n - (n - 1) = 1 := by omega
  rw [hrad, ← snNat_eq_sum_rankCount, hκ] at hge
  have hIcc : Finset.Icc (n - 1) n = {n - 1, n} := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_pair (by omega : n - 1 ≠ n), Nat.choose_symm (by omega : 1 ≤ n),
    Nat.choose_one_right, Nat.choose_self, hn1, pow_one, Nat.sub_self, pow_zero, one_mul,
    mul_one] at hge
  rwa [t2Nat_def]

end Proposition5_3Finite

/-! ### Remark 5.4 (`\label{rq:ContextualisationTabular}`, lines 1410–1429) -/

section Remark5_4

/-- The excluded index set $\mathcal{I} = \{(i_1, i_2) \in (\mathrm{Fin}\,n)^2 \mid
i_1 = n - 1 \lor (i_1 = n - 2 \land i_2 \ge 3)\}$ from Remark 5.4 (line 1412, 0-indexed). -/
def exclIndexSet (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1.1 = n - 1 ∨ (p.1.1 = n - 2 ∧ 3 ≤ p.2.1)

theorem exclIndexSet_def (n : ℕ) :
    exclIndexSet n = Finset.univ.filter (fun p : Fin n × Fin n ↦
      p.1.1 = n - 1 ∨ (p.1.1 = n - 2 ∧ 3 ≤ p.2.1)) := by rfl

@[simp, grind =] lemma mem_exclIndexSet {n : ℕ} (p : Fin n × Fin n) :
    p ∈ exclIndexSet n ↔ p.1.1 = n - 1 ∨ (p.1.1 = n - 2 ∧ 3 ≤ p.2.1) := by
  simp [exclIndexSet_def]

/-- Cardinality $|\mathcal{I}| = 2n - 3$ for $n \ge 4$ (Remark 5.4, line 1412). -/
theorem card_exclIndexSet {n : ℕ} (hn : 4 ≤ n) :
    (exclIndexSet n).card = 2 * n - 3 := by
  let A : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1.1 = n - 1
  let B : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1.1 = n - 2 ∧ 3 ≤ p.2.1
  have hU : exclIndexSet n = A ∪ B := by ext p; simp [exclIndexSet_def, A, B]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p hpA hpB ↦ by
    have h1 := (Finset.mem_filter.mp hpA).2
    have h2 := (Finset.mem_filter.mp hpB).2.1
    omega
  have hA : A.card = n :=
    (Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun p hp q hq h2 ↦ Prod.ext (Fin.ext ((Finset.mem_filter.mp hp).2.trans
        (Finset.mem_filter.mp hq).2.symm)) h2)
      fun j _ ↦ ⟨(⟨n - 1, by omega⟩, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        rfl⟩).trans (Finset.card_fin n)
  have hB : B.card = n - 3 :=
    (Finset.card_bij (fun p _ ↦ p.2.1)
      (fun p hp ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hp).2.2, p.2.2⟩)
      (fun p hp q hq h2 ↦ Prod.ext (Fin.ext ((Finset.mem_filter.mp hp).2.1.trans
        (Finset.mem_filter.mp hq).2.1.symm)) (Fin.ext h2))
      fun k hk ↦ ⟨(⟨n - 2, by omega⟩, ⟨k, (Finset.mem_Ico.mp hk).2⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_Ico.mp hk).1⟩, rfl⟩).trans
      (Nat.card_Ico 3 n)
  rw [hU, Finset.card_union_of_disjoint hdisj, hA, hB]
  omega

private lemma hammingMinDist_span_singleton {F : Type*} [Field F] {m : ℕ}
    (v : Fin m → F) (hv : v ≠ 0) :
    @Set.hammingMinDist (Fin m) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
      (Submodule.span F {v} : Set (Fin m → F)) =
      @hammingNorm (Fin m) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F) _ v := by
  classical
  let C : Submodule F (Fin m → F) := Submodule.span F {v}
  have hvC : v ∈ C := Submodule.subset_span (Set.mem_singleton v)
  refine le_antisymm (Set.hammingMinDist_le_hammingNorm C.zero_mem hvC hv) ?_
  have hne : C.toAddSubgroup ≠ ⊥ := fun hbot ↦
    hv (AddSubgroup.mem_bot.mp (hbot ▸ (hvC : v ∈ C.toAddSubgroup)))
  change hammingNorm v ≤ (C.toAddSubgroup : Set (Fin m → F)).hammingMinDist
  rw [Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hne]
  intro x hx hx0
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
  have hc : c ≠ 0 := fun h ↦ hx0 (by simp [h])
  change (Finset.univ.filter fun i ↦ (c • v) i ≠ 0).card ≥ hammingNorm v
  simp [hammingNorm, hc]

/-- Exact count of parity-check pairs for Roth's code $\mathcal{C}(n, 3, 3; q)$: for all
$n \ge 2$ and every finite field $F$, $\mathcal{S}(n, 3, 3; q) = \{(0, 0), (1, 0), (0, 1)\}$ has
cardinality $3$, witnessed by $[2, 1, 1]$, $[2, 2, 1]$, and $[2, 1, 2]$ linear codes over $F$. -/
theorem rothParityPairs_three_eq {F : Type*} [Field F] [Fintype F]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    rothParityPairs F n 3 = {(0 : Fin n × Fin n), (⟨1, by omega⟩, 0), (0, ⟨1, by omega⟩)} := by
  classical
  ext ⟨r₁, r₂⟩
  rw [mem_rothParityPairs]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨hsum, _⟩
    have hr1 : r₁.1 ≤ 1 := by omega
    have hr2 : r₂.1 ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with hr10 | hr11 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr2 with hr20 | hr21
    · exact Or.inl ⟨Fin.ext hr10, Fin.ext hr20⟩
    · exact Or.inr (Or.inr ⟨Fin.ext hr10, Fin.ext hr21⟩)
    · exact Or.inr (Or.inl ⟨Fin.ext hr11, Fin.ext hr20⟩)
    · omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · subst h1 h2
      have hv : (![(1 : F), 0] : Fin 2 → F) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
      refine ⟨by simp, Submodule.span F {![(1 : F), 0]}, finrank_span_singleton hv, ?_⟩
      have h10 : hammingNorm (![(1 : F), 0] : Fin 2 → F) = 1 := by
        rw [hammingNorm, Finset.card_eq_one]
        exact ⟨0, by ext x; fin_cases x <;> simp⟩
      exact (hammingMinDist_span_singleton _ hv).trans h10
    · subst h1 h2
      have hv : (![(1 : F), 0] : Fin 2 → F) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
      refine ⟨by simp, (⊤ : Submodule F (Fin (3 - 1) → F)), by simp, ?_⟩
      have h10 : hammingNorm (![(1 : F), 0] : Fin 2 → F) = 1 := by
        rw [hammingNorm, Finset.card_eq_one]
        exact ⟨0, by ext x; fin_cases x <;> simp⟩
      have hmin1 : Set.hammingMinDist ((⊤ : Submodule F (Fin 2 → F)) : Set (Fin 2 → F)) = 1 := by
        refine le_antisymm ((Set.hammingMinDist_le_hammingNorm
          (⊤ : Submodule F (Fin 2 → F)).zero_mem
          (Submodule.mem_top : ![(1 : F), 0] ∈ (⊤ : Submodule F (Fin 2 → F))) hv).trans_eq h10) ?_
        have hmem : (![(1 : F), 0] : Fin 2 → F) ∈ (⊤ : Submodule F (Fin 2 → F)).toAddSubgroup :=
          Submodule.mem_top (R := F)
        have hne : (⊤ : Submodule F (Fin 2 → F)).toAddSubgroup ≠ ⊥ := fun hbot ↦
          hv (AddSubgroup.mem_bot.mp (hbot ▸ hmem))
        change 1 ≤ ((⊤ : Submodule F (Fin 2 → F)).toAddSubgroup : Set (Fin 2 → F)).hammingMinDist
        rw [Set.le_hammingMinDist_iff_hammingNorm (E := (⊤ : Submodule F (Fin 2 → F)).toAddSubgroup)
          hne]
        exact fun x _ hx ↦ hammingNorm_pos_iff.mpr hx
      simpa using hmin1
    · subst h1 h2
      have hv : (![(1 : F), 1] : Fin 2 → F) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
      refine ⟨by simp, Submodule.span F {![(1 : F), 1]}, finrank_span_singleton hv, ?_⟩
      have h11 : hammingNorm (![(1 : F), 1] : Fin 2 → F) = 2 := by
        have hflt : (Finset.univ.filter fun i : Fin 2 ↦ ![(1 : F), 1] i ≠ 0) = Finset.univ := by
          ext x; fin_cases x <;> simp
        rw [hammingNorm, hflt, Finset.card_univ, Fintype.card_fin]
      exact (hammingMinDist_span_singleton _ hv).trans h11

/-- For $n \ge 2$, $|\mathcal{S}(n, 3, 3; q)| = 3$ and
$|\mathcal{S}^{(\mathrm{Roth})}_3| = n^2 - 3$. -/
theorem card_rothParityPairs_three {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 2 ≤ n) :
    (rothParityPairs F n 3).card = 3 ∧ (rothSupport F n 3).card = n ^ 2 - 3 := by
  have : NeZero n := ⟨by omega⟩
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  have hcard : (rothParityPairs F n 3).card = 3 := by
    rw [rothParityPairs_three_eq hn, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Prod.ext_iff, h10]
    · simp [Prod.ext_iff, h10.symm]
  have hsupp : (rothSupport F n 3).card = n ^ 2 - 3 := by
    rw [rothSupport_def, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, hcard, sq]
  exact ⟨hcard, hsupp⟩

/-- Subcode $\mathcal{C}^\star = \{C \in \mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_3)
\mid \forall i \in \mathcal{I},\; C[i] = 0\}$ from Remark 5.4 (line 1414). -/
noncomputable def subcodeCStar {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) :
    Submodule L (Matrix (Fin n) (Fin n) L) where
  carrier := {C ∈ evalRothCode α (rothSupport F n 3) | ∀ i ∈ exclIndexSet n, C i.1 i.2 = 0}
  add_mem' {_ _} h₁ h₂ :=
    ⟨(evalRothCode α _).add_mem h₁.1 h₂.1, fun i hi ↦ by simp [h₁.2 i hi, h₂.2 i hi]⟩
  zero_mem' := ⟨(evalRothCode α _).zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' c {_} hC :=
    ⟨(evalRothCode α _).smul_mem c hC.1, fun i hi ↦ by simp [hC.2 i hi]⟩

theorem subcodeCStar_def {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) :
    subcodeCStar α =
      { carrier := {C ∈ evalRothCode α (rothSupport F n 3) | ∀ i ∈ exclIndexSet n, C i.1 i.2 = 0}
        add_mem' := fun {_ _} h₁ h₂ ↦
          ⟨(evalRothCode α _).add_mem h₁.1 h₂.1, fun i hi ↦ by simp [h₁.2 i hi, h₂.2 i hi]⟩
        zero_mem' := ⟨(evalRothCode α _).zero_mem, fun _ _ ↦ rfl⟩
        smul_mem' := fun c {_} hC ↦
          ⟨(evalRothCode α _).smul_mem c hC.1, fun i hi ↦ by simp [hC.2 i hi]⟩ } := by rfl

@[simp, grind =] lemma mem_subcodeCStar {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (C : Matrix (Fin n) (Fin n) L) :
    C ∈ subcodeCStar α ↔
      C ∈ evalRothCode α (rothSupport F n 3) ∧ ∀ i ∈ exclIndexSet n, C i.1 i.2 = 0 := Iff.rfl

/-- **Erratum in Remark 5.4 (line 1418)**: With $X$ and $Y$ in the literal formula
$f_{\mathrm{lit}}(X, Y) = L_{n-1}(Y)^{q^{n-2}} f_n(X) + L_n(Y)^{q^{n-2}} f_{n-1}(X)$ (0-indexed
$L_2(Y)^{q^2} f_3(X) + L_3(Y)^{q^2} f_2(X)$ at $n = 4$), for the target vector $y_{(3, 0)} = 1$
and $y_i = 0$ elsewhere on $\mathcal{I}$, every valid choice of $L_2, L_3, f_2, f_3$ gives
$f_{\mathrm{lit}}$ vanishing identically on $\mathcal{I}$, failing to interpolate $y_{(3, 0)} = 1$.
-/
theorem remark5_4_poly_swap_counterexample {F L : Type*} [Field F] [Fintype F] [Field L]
    [Algebra F L] (α : Module.Basis (Fin 4) F L) :
    let y : exclIndexSet 4 → L := fun p ↦ if p.1 = (3, 0) then 1 else 0
    ∀ (L2 L3 f2 f3 : LinearizedPoly L),
      evalUniLinearMap F L2 (α 2) = 1 → evalUniLinearMap F L2 (α 3) = 0 →
      evalUniLinearMap F L3 (α 2) = 0 → evalUniLinearMap F L3 (α 3) = 1 →
      f2.support ⊆ Finset.Iic 0 →
      evalUniLinearMap F f2 (α 3) = y ⟨(2, 3), by decide⟩ →
      (∀ i₂ : Fin 4, evalUniLinearMap F f3 (α i₂) =
        y ⟨(3, i₂), (mem_exclIndexSet _).mpr (Or.inl rfl)⟩) →
      let fLit : L → L → L := fun x yVal ↦
        (evalUniLinearMap F L2 yVal) ^ (Fintype.card F ^ 2) * evalUniLinearMap F f3 x +
          (evalUniLinearMap F L3 yVal) ^ (Fintype.card F ^ 2) * evalUniLinearMap F f2 x
      (∀ p ∈ exclIndexSet 4, fLit (α p.1) (α p.2) = 0) ∧
        fLit (α 3) (α 0) ≠ y ⟨(3, 0), by decide⟩ := by
  intro y L2 L3 f2 f3 _ hL23 _ _ hf2_supp hf2_val hf3_val fLit
  have hf2_zero : ∀ x : L, evalUniLinearMap F f2 x = 0 := by
    have hsupp : f2.support ⊆ {0} := fun k hk ↦ by
      simp [Nat.le_zero.mp (Finset.mem_Iic.mp (hf2_supp hk))]
    have hcoeff : f2 0 = 0 := by
      have h0 : evalUniLinearMap F f2 (α 3) = 0 := by rw [hf2_val]; simp [y]
      rw [evalUniLinearMap_apply, Finset.sum_subset hsupp (fun k _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]),
        Finset.sum_singleton, pow_zero, pow_one] at h0
      exact (mul_eq_zero.mp h0).resolve_right (α.ne_zero 3)
    intro x
    rw [evalUniLinearMap_apply]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Nat.le_zero.mp (Finset.mem_Iic.mp (hf2_supp hk)), hcoeff, zero_mul]
  have hf3_at3 : evalUniLinearMap F f3 (α 3) = 0 := by rw [hf3_val 3]; simp [y]
  have hvan : ∀ p ∈ exclIndexSet 4, fLit (α p.1) (α p.2) = 0 := by
    intro p hp
    dsimp only [fLit]
    rcases (mem_exclIndexSet p).mp hp with hp1 | ⟨_, hp2⟩
    · have hp1' : p.1 = 3 := Fin.ext hp1
      rw [hp1', hf3_at3, hf2_zero (α 3), mul_zero, mul_zero, add_zero]
    · have hp2' : p.2 = 3 := Fin.ext (by omega)
      rw [hp2', hL23, zero_pow (pow_ne_zero 2 Fintype.card_ne_zero), zero_mul,
        hf2_zero (α p.1), mul_zero, add_zero]
  refine ⟨hvan, ?_⟩
  rw [hvan (3, 0) (by decide)]
  simp [y]

section Remark5_4Surjective

private lemma evalUniLinearMap_polyToLinearizedPoly {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {P : Polynomial L} (hP : P.IsQLinearized (Fintype.card F)) (z : L) :
    evalUniLinearMap F (polyToLinearizedPoly F P) z = P.eval z := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  rw [evalUniLinearMap_apply, Polynomial.eval_eq_sum]
  have hsupp_V : (polyToLinearizedPoly F P).support ⊆ Finset.range (P.natDegree + 1) := by
    rw [polyToLinearizedPoly_def]; exact Finsupp.support_onFinset_subset
  rw [Finset.sum_subset hsupp_V (fun ℓ _ hnot ↦ by
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]),
    show (∑ ℓ ∈ Finset.range (P.natDegree + 1), polyToLinearizedPoly F P ℓ * z ^ (q ^ ℓ)) =
      ∑ m ∈ (Finset.range (P.natDegree + 1)).image (fun ℓ ↦ q ^ ℓ), P.coeff m * z ^ m from by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.pow_right_injective hq h)]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [polyToLinearizedPoly_apply]]
  have hsupp_P : P.support ⊆ (Finset.range (P.natDegree + 1)).image (fun ℓ ↦ q ^ ℓ) := by
    intro m hm
    obtain ⟨ℓ, rfl⟩ := hP m (Polynomial.mem_support_iff.mp hm)
    have hlt : ℓ < q ^ ℓ := Nat.lt_pow_self hq
    have hle : q ^ ℓ ≤ P.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hm)
    exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_range.mpr (by omega), rfl⟩
  exact (Finset.sum_subset hsupp_P fun m _ hm ↦ by
    simp only [Polynomial.notMem_support_iff.mp hm, zero_mul]).symm

private lemma evalBilinear_finset_sum {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {ι : Type*} (s : Finset ι) (f : ι → BilinearizedPoly L) (x y : L) :
    evalBilinear F (∑ i ∈ s, f i) x y = ∑ i ∈ s, evalBilinear F (f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, evalBilinear_add, LinearMap.add_apply, LinearMap.add_apply, ih,
      Finset.sum_insert ha]

private lemma exists_lagrange_linearized_pair {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} (hn : 4 ≤ n) (α : Module.Basis (Fin n) F L) :
    ∃ (Lprev Llast : LinearizedPoly L),
      Lprev.support ⊆ {0, 1} ∧ Llast.support ⊆ {0, 1} ∧
      evalUniLinearMap F Lprev (α ⟨n - 2, by omega⟩) = 1 ∧
      evalUniLinearMap F Lprev (α ⟨n - 1, by omega⟩) = 0 ∧
      evalUniLinearMap F Llast (α ⟨n - 2, by omega⟩) = 0 ∧
      evalUniLinearMap F Llast (α ⟨n - 1, by omega⟩) = 1 := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  let q : ℕ := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let iPrev : Fin n := ⟨n - 2, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hij : iPrev ≠ iLast := fun h ↦ by
    have := congrArg Fin.val h; dsimp [iPrev, iLast] at this; omega
  let makeL : Fin n → Fin n → LinearizedPoly L := fun u v ↦
    let W : Submodule F L := Submodule.span F ({α v} : Set L)
    let _ : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_singleton _)
    (W.subspacePolynomial.eval (α u))⁻¹ • polyToLinearizedPoly F W.subspacePolynomial
  have hmake : ∀ u v : Fin n, u ≠ v →
      (makeL u v).support ⊆ {0, 1} ∧
        evalUniLinearMap F (makeL u v) (α u) = 1 ∧
        evalUniLinearMap F (makeL u v) (α v) = 0 := by
    intro u v huv
    let W : Submodule F L := Submodule.span F ({α v} : Set L)
    let _ : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_singleton _)
    let P : Polynomial L := W.subspacePolynomial
    have hW_dim : Module.finrank F W = 1 := by
      change Module.finrank F (Submodule.span F ({α v} : Set L)) = 1
      exact finrank_span_singleton (α.ne_zero v)
    have hP_lin : P.IsQLinearized q := by
      dsimp [P, q]; rw [← Nat.card_eq_fintype_card]
      exact Submodule.isQLinearized_subspacePolynomial W
    have hP_deg : P.natDegree = q := by
      dsimp [P, q]
      rw [Submodule.natDegree_subspacePolynomial, Nat.card_eq_fintype_card, hW_dim, pow_one]
    have hu_not : α u ∉ W := fun hu ↦ by
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, hc⟩
      have hdep : Finsupp.single v c - Finsupp.single u (1 : F) = 0 :=
        α.linearIndependent (by simp [Finsupp.linearCombination_single, hc])
      have hv0 := congrArg (fun f : Fin n →₀ F ↦ f u) hdep
      simp [huv] at hv0
    have hPu_ne : P.eval (α u) ≠ 0 :=
      fun h0 ↦ hu_not ((Submodule.eval_subspacePolynomial_eq_zero_iff W).mp h0)
    have hPv_zero : P.eval (α v) = 0 :=
      (Submodule.eval_subspacePolynomial_eq_zero_iff W).mpr (Submodule.subset_span rfl)
    have hev_eq : ∀ z : L,
        evalUniLinearMap F (makeL u v) z = (P.eval (α u))⁻¹ * P.eval z := fun z ↦ by
      change evalUniLinearMap F ((P.eval (α u))⁻¹ • polyToLinearizedPoly F P) z = _
      rw [evalUniLinearMap_smul, evalUniLinearMap_polyToLinearizedPoly hP_lin]
    refine ⟨fun k hk ↦ ?_, by rw [hev_eq, inv_mul_cancel₀ hPu_ne],
      by rw [hev_eq, hPv_zero, mul_zero]⟩
    have hk' : (P.eval (α u))⁻¹ * polyToLinearizedPoly F P k ≠ 0 := by
      simpa [makeL, P, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using
        Finsupp.mem_support_iff.mp hk
    have h1 : P.coeff (q ^ k) ≠ 0 := by
      simpa [q, polyToLinearizedPoly_apply] using right_ne_zero_of_mul hk'
    have hdeg_le : q ^ k ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero h1
    rw [hP_deg] at hdeg_le
    have hk_le : k ≤ 1 := by
      by_contra hgt
      have hlt : q < q ^ k := by
        conv_lhs => rw [← pow_one q]
        exact Nat.pow_lt_pow_right hq (by omega)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  obtain ⟨h1a, h1b, h1c⟩ := hmake iPrev iLast hij
  obtain ⟨h2a, h2b, h2c⟩ := hmake iLast iPrev hij.symm
  exact ⟨makeL iPrev iLast, makeL iLast iPrev, h1a, h2a, h1b, h1c, h2c, h2b⟩

private lemma add_pow_card_pow_aux {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    (k : ℕ) (x y : L) :
    (x + y) ^ (Fintype.card F ^ k) =
      x ^ (Fintype.card F ^ k) + y ^ (Fintype.card F ^ k) := by
  have h := map_add (FiniteField.frobeniusAlgHom F L ^ k) x y
  simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h

/-- **Remark 5.4 (lines 1416–1427)**: For $n \ge 4$, the coordinate restriction map
$\mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_3) \toₗ[L] (\mathcal{I} \to L)$ is surjective,
realized via the corrected bivariate interpolant
$L_{n-2}(X)^{q^{n-2}} f_{n-2}(Y) + L_{n-1}(X)^{q^{n-2}} f_{n-1}(Y)$. -/
theorem surjective_restrict_evalRothCode_rothSupport_three
    {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {n : ℕ} [NeZero n] (hn : 4 ≤ n) (α : Module.Basis (Fin n) F L) :
    Function.Surjective (fun C : evalRothCode α (rothSupport F n 3) ↦
      (fun p : exclIndexSet n ↦ C.1 p.1.1 p.1.2)) := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  intro y
  obtain ⟨Lprev, Llast, hLp_supp, hLl_supp, hLp1, hLp0, hLl0, hLl1⟩ :=
    exists_lagrange_linearized_pair hn α
  let q : ℕ := Fintype.card F
  let iPrev : Fin n := ⟨n - 2, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let uLast : Fin n → L := fun i₂ ↦
    y ⟨(iLast, i₂), (mem_exclIndexSet _).mpr (Or.inl rfl)⟩
  let vLast : Fin n → L := uLast ᵥ* (mooreMatrix F (dualBasis α))ᵀ
  have hvLast : ∀ i₂ : Fin n, evalLinearized F vLast (α i₂) = uLast i₂ := fun i₂ ↦ by
    have hmul : vLast ᵥ* mooreMatrix F α = uLast := by
      dsimp [vLast]
      rw [Matrix.vecMul_vecMul, transpose_dualBasis_mul_mooreMatrix α, Matrix.vecMul_one]
    simpa [Matrix.vecMul, dotProduct, mooreMatrix_apply, evalLinearized_apply] using
      congr_fun hmul i₂
  let w : Fin (n - 3) → L := fun k ↦ α ⟨k.1 + 3, by omega⟩
  have hw_li : LinearIndependent F w :=
    α.linearIndependent.comp (fun k : Fin (n - 3) ↦ ⟨k.1 + 3, by omega⟩)
      (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  obtain ⟨B, hMB⟩ := exists_mul_eq_one_mooreSubmatrix (F := F) hw_li
  let uPrev : Fin (n - 3) → L := fun k ↦
    y ⟨(iPrev, ⟨k.1 + 3, by omega⟩), (mem_exclIndexSet _).mpr (Or.inr ⟨rfl, by dsimp; omega⟩)⟩
  let vPrev : Fin (n - 3) → L := B *ᵥ uPrev
  have hvPrev : ∀ k : Fin (n - 3), evalLinearized F vPrev (w k) = uPrev k := fun k ↦ by
    have hmul : mooreSubmatrix (F := F) w *ᵥ vPrev = uPrev := by
      dsimp [vPrev]; rw [Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
    have h2 := congr_fun hmul k
    simp only [Matrix.mulVec, dotProduct, mooreSubmatrix_apply] at h2
    rw [evalLinearized_apply]
    convert h2 using 2 with r; ring
  let P1 : BilinearizedPoly L :=
    ∑ e ∈ ({0, 1} : Finset ℕ), ∑ r : Fin (n - 3),
      Finsupp.single (e + (n - 2), r.1) ((Lprev e) ^ (q ^ (n - 2)) * vPrev r)
  let P2 : BilinearizedPoly L :=
    ∑ e ∈ ({0, 1} : Finset ℕ), ∑ r : Fin n,
      Finsupp.single (e + (n - 2), r.1) ((Llast e) ^ (q ^ (n - 2)) * vLast r)
  let P : BilinearizedPoly L := P1 + P2
  have supp_term : ∀ {m : ℕ} (hm : m ≤ n) (V : LinearizedPoly L) (v : Fin m → L) {s : ℕ × ℕ},
      s ∈ (∑ e ∈ ({0, 1} : Finset ℕ), ∑ r : Fin m,
        Finsupp.single (e + (n - 2), r.1) ((V e) ^ (q ^ (n - 2)) * v r)).support →
      (s.1 = n - 2 ∨ s.1 = n - 1) ∧ s.2 < n := by
    intro m hm V v s hs
    by_contra hnot
    apply Finsupp.mem_support_iff.mp hs
    rw [Finset.sum_apply']
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [Finset.sum_apply']
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs with hEq
    · exfalso; apply hnot
      rcases Prod.ext_iff.mp hEq with ⟨hs1, hs2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      exact ⟨by rcases he with rfl | rfl <;> [left; right] <;> omega, by omega⟩
    · rfl
  have hP_supp : ∀ s ∈ P.support, ∃ p ∈ rothSupport F n 3, (p.1.1, p.2.1) = s := by
    intro s hs
    have hcond : (s.1 = n - 2 ∨ s.1 = n - 1) ∧ s.2 < n := by
      rcases Finset.mem_union.mp (Finsupp.support_add hs) with h1 | h2
      · exact supp_term (by omega) Lprev vPrev h1
      · exact supp_term le_rfl Llast vLast h2
    refine ⟨(⟨s.1, by rcases hcond.1 with h | h <;> omega⟩, ⟨s.2, hcond.2⟩), ?_, rfl⟩
    rw [rothSupport_def, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hpar ↦ ?_⟩
    have hle := ((mem_rothParityPairs _).mp hpar).1
    dsimp only at hle
    rcases hcond.1 with h | h <;> omega
  have hC_mem : Matrix.of (fun i₁ i₂ ↦ evalBilinear F P (α i₁) (α i₂)) ∈
      evalRothCode α (rothSupport F n 3) := by
    let qP : BilinearizedPoly L ⧸ subspaceUXY L n := Submodule.Quotient.mk P
    have hqP : qP ∈ polyRothCode L (rothSupport F n 3) := by
      have hPsum : P = ∑ s ∈ P.support, Finsupp.single s (P s) := (Finsupp.sum_single P).symm
      have hqsum : qP = ∑ s ∈ P.support,
          P s • Submodule.Quotient.mk (Finsupp.single s (1 : L)) := by
        change (subspaceUXY L n).mkQ P = _
        conv_lhs => rw [hPsum, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        change Submodule.Quotient.mk (Finsupp.single s (P s)) = _
        rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hqsum]
      refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
      obtain ⟨p, hp, hp_eq⟩ := hP_supp s hs
      rw [show Submodule.Quotient.mk (Finsupp.single s (1 : L)) = quotBasis L n p by
        rw [quotBasis_apply, ← hp_eq], polyRothCode_def]
      exact Submodule.subset_span ⟨p, hp, rfl⟩
    rw [evalRothCode_def, Submodule.mem_map]
    refine ⟨qP, hqP, ?_⟩
    ext i₁ i₂
    exact quotEvalEquiv_mk_apply α P i₁ i₂
  have hLpow : ∀ (V : LinearizedPoly L) (hV : V.support ⊆ {0, 1}) (x : L),
      (evalUniLinearMap F V x) ^ (q ^ (n - 2)) =
        ∑ e ∈ ({0, 1} : Finset ℕ), (V e) ^ (q ^ (n - 2)) * x ^ (q ^ (e + (n - 2))) := by
    intro V hV x
    have hev : evalUniLinearMap F V x = V 0 * x + V 1 * x ^ q := by
      rw [evalUniLinearMap_apply, Finset.sum_subset hV (fun k _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]),
        Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, pow_one]
    rw [hev, add_pow_card_pow_aux, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1),
      zero_add, mul_pow, mul_pow, ← pow_mul x q (q ^ (n - 2)),
      show q * q ^ (n - 2) = q ^ (1 + (n - 2)) by rw [pow_add, pow_one]]
  have hsum_eval : ∀ {m : ℕ} (V : LinearizedPoly L) (hV : V.support ⊆ {0, 1})
      (v : Fin m → L) (x yVal : L),
      evalBilinear F (∑ e ∈ ({0, 1} : Finset ℕ), ∑ r : Fin m,
          Finsupp.single (e + (n - 2), r.1) ((V e) ^ (q ^ (n - 2)) * v r)) x yVal =
        (evalUniLinearMap F V x) ^ (q ^ (n - 2)) * evalLinearized F v yVal := by
    intro m V hV v x yVal
    simp_rw [evalBilinear_finset_sum, evalBilinear_single]
    rw [hLpow V hV x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [evalLinearized_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [q]; ring
  have hP_eval : ∀ x yVal : L,
      evalBilinear F P x yVal =
        (evalUniLinearMap F Lprev x) ^ (q ^ (n - 2)) * evalLinearized F vPrev yVal +
          (evalUniLinearMap F Llast x) ^ (q ^ (n - 2)) * evalLinearized F vLast yVal :=
    fun x yVal ↦ by
      dsimp only [P]
      rw [evalBilinear_add, LinearMap.add_apply, LinearMap.add_apply,
        hsum_eval Lprev hLp_supp vPrev x yVal, hsum_eval Llast hLl_supp vLast x yVal]
  refine ⟨⟨Matrix.of (fun i₁ i₂ ↦ evalBilinear F P (α i₁) (α i₂)), hC_mem⟩, ?_⟩
  ext ⟨⟨i₁, i₂⟩, hi⟩
  dsimp only [Matrix.of_apply]
  rw [hP_eval]
  rcases (mem_exclIndexSet (i₁, i₂)).mp hi with hi1 | ⟨hi1, hi2⟩
  · have hi1' : i₁ = iLast := Fin.ext hi1
    rw [show α i₁ = α iLast from congrArg α hi1', hLp0, hLl1,
      zero_pow (pow_ne_zero (n - 2) Fintype.card_ne_zero), one_pow, zero_mul, one_mul, zero_add,
      hvLast]
    exact congrArg y (Subtype.ext (Prod.ext hi1'.symm rfl))
  · have hi1' : i₁ = iPrev := Fin.ext hi1
    change 3 ≤ i₂.1 at hi2
    have hi2_lt : (i₂.1 - 3) + 3 < n := by have := i₂.2; omega
    have hi2' : i₂ = ⟨(i₂.1 - 3) + 3, hi2_lt⟩ := Fin.ext (by dsimp only; omega)
    rw [show α i₁ = α iPrev from congrArg α hi1', hLp1, hLl0, one_pow,
      zero_pow (pow_ne_zero (n - 2) Fintype.card_ne_zero), one_mul, zero_mul, add_zero,
      show α i₂ = w ⟨i₂.1 - 3, by omega⟩ from congrArg α hi2', hvPrev]
    exact congrArg y (Subtype.ext (Prod.ext hi1'.symm hi2'.symm))

end Remark5_4Surjective

/-- **Remark 5.4 (line 1427)**: For $n \ge 4$, $\dim_L \mathcal{C}^\star = n^2 - 2n$. -/
theorem finrank_subcodeCStar {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] (hn : 4 ≤ n) (α : Module.Basis (Fin n) F L) :
    Module.finrank L (subcodeCStar α) = n ^ 2 - 2 * n := by
  let restr : evalRothCode α (rothSupport F n 3) →ₗ[L] (exclIndexSet n → L) :=
    { toFun := fun C p ↦ C.1 p.1.1 p.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective restr := surjective_restrict_evalRothCode_rothSupport_three hn α
  have hker_eq : Module.finrank L (LinearMap.ker restr) = Module.finrank L (subcodeCStar α) :=
    ({ toFun := fun ⟨⟨C, hC⟩, hker⟩ ↦ ⟨C, hC, fun i hi ↦ congr_fun hker ⟨i, hi⟩⟩
       invFun := fun ⟨C, hC, h0⟩ ↦ ⟨⟨C, hC⟩, funext fun ⟨i, hi⟩ ↦ h0 i hi⟩
       left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
       right_inv := fun ⟨_, _, _⟩ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : LinearMap.ker restr ≃ₗ[L] subcodeCStar α).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker restr
  have hrange : Module.finrank L (LinearMap.range restr) = 2 * n - 3 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, card_exclIndexSet hn]
  have hdom : Module.finrank L (evalRothCode α (rothSupport F n 3)) = n ^ 2 - 3 := by
    rw [finrank_evalRothCode, (card_rothParityPairs_three (by omega : 2 ≤ n)).2]
  rw [hrange, hdom, hker_eq] at hrn
  have h2n3 : 2 * n - 3 ≤ n ^ 2 - 3 := by
    have hle : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    rw [sq]; omega
  omega

/-- **Remark 5.4**: For $n \ge 2$, Roth's code $\mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_3)$
has minimum tensor-rank distance at least $3$. -/
theorem le_minTensorRankDist_evalRothCode_rothSupport_three
    {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (α : Module.Basis (Fin n) F L) :
    3 ≤ minTensorRankDist F (evalRothCode α (rothSupport F n 3)) := by
  have h11 : ((⟨1, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) ∈ rothSupport F n 3 := by
    rw [rothSupport_def, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hpar ↦ ?_⟩
    have hle := ((mem_rothParityPairs _).mp hpar).1; dsimp only at hle; omega
  rw [le_minTensorRankDist_iff _ (exists_ne_zero_mem_evalRothCode α _ ⟨_, h11⟩)]
  intro C hC hCne
  refine le_matrixTensorRank_of_mem_evalRothCode_of_disjoint_initialTriangle α _ 3
    (fun s hs hle ↦ ?_) hC hCne
  rw [rothSupport_def, Finset.mem_sdiff] at hs
  apply hs.2
  rw [rothParityPairs_three_eq hn]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  have hs1 : s.1.1 ≤ 1 := by omega
  have hs2 : s.2.1 ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs1 with h1 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs2 with h2 | h2
  · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
  · exact Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
  · exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
  · omega

/-- The set of errors $E = E_1 + E_2$ correctable by the Remark 5.4 two-stage decoder on
$\mathcal{C}^\star$: $E_1$ vanishes on rows $\{n - 2, n - 1\}$ with
$\mathrm{trank}_F(E_1) \le 1$, and $E_2$ vanishes outside $\mathcal{I}$. -/
def cStarCorrectableErrs {F L : Type*} [Field F] [Field L] [Algebra F L]
    (n : ℕ) : Set (Matrix (Fin n) (Fin n) L) :=
  {E : Matrix (Fin n) (Fin n) L |
    ∃ E₁ E₂ : Matrix (Fin n) (Fin n) L,
      matrixTensorRank F E₁ ≤ 1 ∧
      (∀ i₁ i₂ : Fin n, (i₁.1 = n - 2 ∨ i₁.1 = n - 1) → E₁ i₁ i₂ = 0) ∧
      (∀ p : Fin n × Fin n, p ∉ exclIndexSet n → E₂ p.1 p.2 = 0) ∧
      E = E₁ + E₂}

theorem cStarCorrectableErrs_def {F L : Type*} [Field F] [Field L] [Algebra F L]
    (n : ℕ) :
    cStarCorrectableErrs (F := F) (L := L) n =
      {E : Matrix (Fin n) (Fin n) L |
        ∃ E₁ E₂ : Matrix (Fin n) (Fin n) L,
          matrixTensorRank F E₁ ≤ 1 ∧
          (∀ i₁ i₂ : Fin n, (i₁.1 = n - 2 ∨ i₁.1 = n - 1) → E₁ i₁ i₂ = 0) ∧
          (∀ p : Fin n × Fin n, p ∉ exclIndexSet n → E₂ p.1 p.2 = 0) ∧
          E = E₁ + E₂} := by rfl

/-- Two-stage decoder for $\mathcal{C}^\star$ (Remark 5.4, lines 1428–1429): zero out entries in
$\mathcal{I}$ (`exclIndexSet n`) to obtain $R'$, then return the unique codeword $C \in
\mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_3)$ with $\mathrm{trank}_F(R' - C) \le 1$ (or
$R'$ on failure). -/
noncomputable def subcodeCStarDec {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (R : Matrix (Fin n) (Fin n) L) : Matrix (Fin n) (Fin n) L :=
  let R' : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun i₁ i₂ ↦ if (i₁, i₂) ∈ exclIndexSet n then 0 else R i₁ i₂
  @dite _ (∃ C ∈ evalRothCode α (rothSupport F n 3), matrixTensorRank F (R' - C) ≤ 1)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ R')

theorem subcodeCStarDec_def {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (R : Matrix (Fin n) (Fin n) L) :
    subcodeCStarDec α R =
      let R' : Matrix (Fin n) (Fin n) L :=
        Matrix.of fun i₁ i₂ ↦ if (i₁, i₂) ∈ exclIndexSet n then 0 else R i₁ i₂
      @dite _ (∃ C ∈ evalRothCode α (rothSupport F n 3), matrixTensorRank F (R' - C) ≤ 1)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ R') := by rfl

/-- **Remark 5.4 (unique decodability, lines 1428–1429)**: For $n \ge 4$, $C \in
\mathcal{C}^\star$, and $E \in \mathrm{cStarCorrectableErrs}\ n$, `C + E` uniquely determines
$(C, E)$ and `subcodeCStarDec α (C + E) = C`. -/
theorem subcodeCStar_unique_decoding {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] (hn : 4 ≤ n) (α : Module.Basis (Fin n) F L)
    {C : Matrix (Fin n) (Fin n) L} (hC : C ∈ subcodeCStar α)
    {E : Matrix (Fin n) (Fin n) L} (hE : E ∈ cStarCorrectableErrs (F := F) (L := L) n) :
    subcodeCStarDec α (C + E) = C ∧
      ∀ C' ∈ subcodeCStar α, ∀ E' ∈ cStarCorrectableErrs (F := F) (L := L) n,
        C' + E' = C + E → C' = C ∧ E' = E := by
  have hdist : 3 ≤ minTensorRankDist F (evalRothCode α (rothSupport F n 3)) :=
    le_minTensorRankDist_evalRothCode_rothSupport_three (by omega : 2 ≤ n) α
  have h11 : ((⟨1, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) ∈ rothSupport F n 3 := by
    rw [rothSupport_def, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hpar ↦ ?_⟩
    have hle := ((mem_rothParityPairs _).mp hpar).1; dsimp only at hle; omega
  have hdist_mem := (le_minTensorRankDist_iff _
    (exists_ne_zero_mem_evalRothCode α _ ⟨_, h11⟩) 3).mp hdist
  have hdrop : ∀ (M M₁ M₂ : Matrix (Fin n) (Fin n) L),
      M ∈ subcodeCStar α → matrixTensorRank F M₁ ≤ 1 →
      (∀ i₁ i₂ : Fin n, (i₁.1 = n - 2 ∨ i₁.1 = n - 1) → M₁ i₁ i₂ = 0) →
      (∀ p : Fin n × Fin n, p ∉ exclIndexSet n → M₂ p.1 p.2 = 0) →
      Matrix.of (fun i₁ i₂ ↦ if (i₁, i₂) ∈ exclIndexSet n then 0 else (M + (M₁ + M₂)) i₁ i₂) =
        M + M₁ := by
    intro M M₁ M₂ hM _ hM1 hM2
    ext i₁ i₂
    simp only [Matrix.of_apply, Matrix.add_apply]
    by_cases hi : (i₁, i₂) ∈ exclIndexSet n
    · have hM0 : M i₁ i₂ = 0 := ((mem_subcodeCStar α M).mp hM).2 _ hi
      have hM10 : M₁ i₁ i₂ = 0 := hM1 i₁ i₂
        ((mem_exclIndexSet (i₁, i₂)).mp hi |>.elim Or.inr (fun ⟨h, _⟩ ↦ Or.inl h))
      simp [hi, hM0, hM10]
    · simp [hi, hM2 (i₁, i₂) hi]
  rcases hE with ⟨E₁, E₂, hE1_rk, hE1_rows, hE2_supp, rfl⟩
  let R' : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun i₁ i₂ ↦ if (i₁, i₂) ∈ exclIndexSet n then 0 else (C + (E₁ + E₂)) i₁ i₂
  have hR' : R' = C + E₁ := hdrop C E₁ E₂ hC hE1_rk hE1_rows hE2_supp
  have uniq_roth : ∀ C₁ ∈ evalRothCode α (rothSupport F n 3),
      ∀ C₂ ∈ evalRothCode α (rothSupport F n 3),
      matrixTensorRank F (R' - C₁) ≤ 1 → matrixTensorRank F (R' - C₂) ≤ 1 → C₁ = C₂ := by
    intro C₁ hC1 C₂ hC2 h1 h2
    by_contra hne
    have h3 : 3 ≤ matrixTensorRank F (C₁ - C₂) :=
      hdist_mem (C₁ - C₂) ((evalRothCode α _).sub_mem hC1 hC2) (sub_ne_zero.mpr hne)
    have htri : matrixTensorRank F (C₁ - C₂) ≤
        matrixTensorRank F (R' - C₂) + matrixTensorRank F (R' - C₁) := by
      rw [show C₁ - C₂ = (R' - C₂) + (-(R' - C₁)) by abel]
      exact (matrixTensorRank_add_le _ _).trans_eq (by rw [matrixTensorRank_neg])
    omega
  have hex : ∃ C₀ ∈ evalRothCode α (rothSupport F n 3), matrixTensorRank F (R' - C₀) ≤ 1 :=
    ⟨C, ((mem_subcodeCStar α C).mp hC).1, by rwa [hR', add_sub_cancel_left]⟩
  have hdec : subcodeCStarDec α (C + (E₁ + E₂)) = C := by
    rw [subcodeCStarDec_def]; dsimp only; rw [dite_eq_left hex]
    exact uniq_roth hex.choose hex.choose_spec.1 C ((mem_subcodeCStar α C).mp hC).1
      hex.choose_spec.2 (by rwa [hR', add_sub_cancel_left])
  refine ⟨hdec, fun C' hC' E' hE' heq ↦ ?_⟩
  rcases hE' with ⟨E₁', E₂', hE1'_rk, hE1'_rows, hE2'_supp, rfl⟩
  have hR'_eq : R' = C' + E₁' := by
    dsimp only [R']; rw [← heq]
    exact hdrop C' E₁' E₂' hC' hE1'_rk hE1'_rows hE2'_supp
  have hCC' : C' = C := uniq_roth C' ((mem_subcodeCStar α C').mp hC').1 C
    ((mem_subcodeCStar α C).mp hC).1 (by rwa [hR'_eq, add_sub_cancel_left])
    (by rwa [hR', add_sub_cancel_left])
  subst hCC'
  exact ⟨rfl, add_left_cancel heq⟩

end Remark5_4

/-! ### Proposition 5.5 & Errata (lines 1433–1454) -/

section Proposition5_5

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **Proposition 5.5, Part 1 (line 1435, repaired range $\mu + 3 \le n$)**: For $\mu + 3 \le n$,
the identity matrix $I_n \in L^{n \times n}$ satisfies Equation (5) for both $j = 1$ and $j = 2$
while failing Equation (11) ($w_{\Sigma\mathrm{ss}}(I_n) = n + 1 > n - \mu - 1$). -/
theorem prop5_5_part1 [FiniteDimensional F L] {n μ : ℕ} (hμ : μ + 3 ≤ n) :
    colMaxRankWeight F (1 : Matrix (Fin n) (Fin n) L) ≤ (n - μ - 1) / 2 ∧
      rowMaxRankWeight F (1 : Matrix (Fin n) (Fin n) L) ≤ (n - μ - 1) / 2 ∧
      n - μ - 1 < sumSliceWeight F (1 : Matrix (Fin n) (Fin n) L) := by
  have : NeZero n := ⟨by omega⟩
  have hcol1 : colMaxRankWeight F (1 : Matrix (Fin n) (Fin n) L) ≤ 1 := by
    rw [colMaxRankWeight_def]
    exact Finset.sup_le fun i₂ _ ↦
      (vecRankWeight_col_le_fibreWeight3 1 i₂).trans_eq fibreWeight3_one
  have hrow1 : rowMaxRankWeight F (1 : Matrix (Fin n) (Fin n) L) ≤ 1 := by
    rw [rowMaxRankWeight_def]
    exact Finset.sup_le fun i₁ _ ↦
      (vecRankWeight_row_le_fibreWeight3 1 i₁).trans_eq fibreWeight3_one
  have hss1 : sliceWeight1 F (1 : Matrix (Fin n) (Fin n) L) = n := by
    rw [sliceWeight1_def, rowSpanSubmodule_def]
    have hli : LinearIndependent F (fun i₁ : Fin n ↦ (1 : Matrix (Fin n) (Fin n) L) i₁) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hci : ∑ j : Fin n, c j • (1 : Matrix (Fin n) (Fin n) L) j i = 0 := by
        simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congr_fun hc i
      rw [Finset.sum_eq_single i] at hci
      · simp only [Matrix.one_apply_eq, Algebra.smul_def, mul_one] at hci
        exact (algebraMap F L).injective (by simpa using hci)
      · intro j _ hji
        rw [Matrix.one_apply_ne hji, smul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin n)
  have hss2 : sliceWeight2 F (1 : Matrix (Fin n) (Fin n) L) = n := by
    rw [← sliceWeight1_transpose, Matrix.transpose_one, hss1]
  have hsum : sumSliceWeight F (1 : Matrix (Fin n) (Fin n) L) = 1 + n := by
    rw [sumSliceWeight_def, fibreWeight3_one, hss1, hss2, min_self]
  refine ⟨hcol1.trans (by omega), hrow1.trans (by omega), ?_⟩
  omega

/-- **Erratum in Proposition 5.5, Part 1 (line 1435)**: For $n \ge 2$ and
$\mu \in \{n - 2, n - 1\}$, Equation (5) has decoding radius $\lfloor (n - \mu - 1)/2 \rfloor = 0$,
so every matrix satisfying Equation (5) for $j = 1$ or $j = 2$ is $0$ and therefore also satisfies
Equation (11). -/
theorem prop5_5_part1_counterexample {n μ : ℕ} (hμ : μ = n - 2 ∨ μ = n - 1)
    (E : Matrix (Fin n) (Fin n) L)
    (h3 : colMaxRankWeight F E ≤ (n - μ - 1) / 2 ∨ rowMaxRankWeight F E ≤ (n - μ - 1) / 2) :
    sumSliceWeight F E ≤ n - μ - 1 := by
  have hrad : (n - μ - 1) / 2 = 0 := by rcases hμ with rfl | rfl <;> omega
  rw [hrad] at h3
  have hE0 : E = 0 := by
    rcases h3 with h | h
    · exact (colMaxRankWeight_eq_zero_iff E).mp (Nat.eq_zero_of_le_zero h)
    · exact (rowMaxRankWeight_eq_zero_iff E).mp (Nat.eq_zero_of_le_zero h)
  subst hE0
  simp [sumSliceWeight_def]

/-- **Proposition 5.5, Part 2 first clause (lines 1436, 1440–1441)**: For every $\mu$,
$w_{\Sigma\mathrm{ss}}(E) \le n - \mu - 1$ implies Equation (5) holds for at least one
$j \in \{1, 2\}$. -/
theorem prop5_5_part2_impl [FiniteDimensional F L] {n μ : ℕ}
    (E : Matrix (Fin n) (Fin n) L) (hsum : sumSliceWeight F E ≤ n - μ - 1) :
    colMaxRankWeight F E ≤ (n - μ - 1) / 2 ∨ rowMaxRankWeight F E ≤ (n - μ - 1) / 2 := by
  rw [sumSliceWeight_def] at hsum
  rcases le_total (sliceWeight1 F E) (sliceWeight2 F E) with h12 | h21
  · left; rw [min_eq_left h12] at hsum
    rcases le_or_gt (fibreWeight3 F E) ((n - μ - 1) / 2) with hf | hf
    · exact (colMaxRankWeight_le_fibreWeight3 E).trans hf
    · exact (colMaxRankWeight_le_sliceWeight1 E).trans (by omega)
  · right; rw [min_eq_right h21] at hsum
    rcases le_or_gt (fibreWeight3 F E) ((n - μ - 1) / 2) with hf | hf
    · exact (rowMaxRankWeight_le_fibreWeight3 E).trans hf
    · exact (rowMaxRankWeight_le_sliceWeight2 E).trans (by omega)

/-- **Remark 5.6 (line 1452)**: Any error $E$ satisfying Equation (11) for
$\mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^2)$ ($\mu < n$) has $E$ or $E^\top$ correctable
by both Algorithm 1 and Algorithm 2. -/
theorem prop5_5_remark_l1452 [Fintype F] {n μ : ℕ} [NeZero n] (hμ : μ < n)
    (α : Module.Basis (Fin n) F L) (E : Matrix (Fin n) (Fin n) L)
    (hsum : sumSliceWeight F E ≤ n - μ - 1) :
    (E ∈ correctableErrsAlg1 α μ μ ∨ Eᵀ ∈ correctableErrsAlg1 α μ μ) ∧
      (E ∈ correctableErrsAlg2 α μ μ ∨ Eᵀ ∈ correctableErrsAlg2 α μ μ) := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have h1 : E ∈ correctableErrsAlg1 α μ μ ∨ Eᵀ ∈ correctableErrsAlg1 α μ μ := by
    rcases prop5_5_part2_impl (F := F) (μ := μ) E hsum with hc | hr
    · exact Or.inl ((mem_correctableErrsAlg1 α μ μ E).mpr fun C hC ↦
        alg1ColDec_eq_of_max_vecRankWeight_le_product α hμ hC fun i₂ ↦
          (Finset.le_sup (f := fun j ↦ vecRankWeight F (fun i₁ ↦ E i₁ j))
            (Finset.mem_univ i₂)).trans hc)
    · exact Or.inr ((mem_correctableErrsAlg1 α μ μ Eᵀ).mpr fun C hC ↦
        alg1ColDec_eq_of_max_vecRankWeight_le_product α hμ hC fun i₂ ↦
          (Finset.le_sup (f := fun i ↦ vecRankWeight F (E i)) (Finset.mem_univ i₂)).trans hr)
  have hsub := correctableErrsAlg1_subset_correctableErrsAlg2 α μ μ
  exact ⟨h1, h1.elim (fun h ↦ Or.inl (hsub h)) (fun h ↦ Or.inr (hsub h))⟩

/-- The matrix $E_2$ from Proposition 5.5 (lines 1441–1449), with top $a = n - \mu - 2$ rows
constant equal to $\alpha_0, \dots, \alpha_{a - 1}$ and remaining rows zero. -/
def prop5_5_E2 {n : ℕ} (α : Fin n → L) (μ : ℕ) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i₁ _ ↦ if i₁.1 < n - μ - 2 then α i₁ else 0

@[simp] lemma prop5_5_E2_apply {n : ℕ} (α : Fin n → L) (μ : ℕ) (i₁ i₂ : Fin n) :
    prop5_5_E2 α μ i₁ i₂ = if i₁.1 < n - μ - 2 then α i₁ else 0 := by rfl

/-- Exact weights of $E_2$ (line 1450) and failure of Equation (5) for $j = 1$ when
$\mu + 4 \le n$. -/
theorem prop5_5_part2_witness {n μ : ℕ} (hμ : μ + 4 ≤ n) (α : Module.Basis (Fin n) F L) :
    let a : ℕ := n - μ - 2
    let E₂ : Matrix (Fin n) (Fin n) L := prop5_5_E2 (α : Fin n → L) μ
    sliceWeight1 F E₂ = a ∧
      sliceWeight2 F E₂ = 1 ∧
      fibreWeight3 F E₂ = a ∧
      sumSliceWeight F E₂ = n - μ - 1 ∧
      colMaxRankWeight F E₂ = a ∧
      rowMaxRankWeight F E₂ = 1 ∧
      (n - μ - 1) / 2 < colMaxRankWeight F E₂ := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have : NeZero n := ⟨by omega⟩
  intro a E₂
  have han : a ≤ n := by dsimp [a]; omega
  have hn0 : 0 < n := by omega
  let c : Fin n → L := fun i₁ ↦ if i₁.1 < a then α i₁ else 0
  have hwc : vecRankWeight F c = a := vecRankWeight_prefix_basis α han
  have hcol : colMaxRankWeight F E₂ = a := by
    rw [colMaxRankWeight_def]
    simp_rw [show ∀ i₂ : Fin n, vecRankWeight F (fun i₁ ↦ E₂ i₁ i₂) = a from fun _ ↦ hwc]
    exact Finset.sup_const Finset.univ_nonempty a
  have hrow_each : ∀ i₁ : Fin n, vecRankWeight F (E₂ i₁) = if i₁.1 < a then 1 else 0 := fun i₁ ↦ by
    by_cases hi : i₁.1 < a
    · have hsp : Submodule.span F (Set.range (E₂ i₁)) = Submodule.span F ({α i₁} : Set L) := by
        apply le_antisymm <;> rw [Submodule.span_le]
        · rintro _ ⟨i₂, rfl⟩; exact Submodule.subset_span (by simp [E₂, a, hi])
        · rintro _ rfl; exact Submodule.subset_span ⟨⟨0, hn0⟩, by simp [E₂, a, hi]⟩
      rw [vecRankWeight_def, hsp, finrank_span_singleton (α.ne_zero i₁)]
      simp [hi]
    · have hz : E₂ i₁ = 0 := by ext i₂; simp [E₂, a, hi]
      rw [hz, vecRankWeight_zero]; simp [hi]
  have hrow : rowMaxRankWeight F E₂ = 1 := by
    rw [rowMaxRankWeight_def]; simp_rw [hrow_each]
    refine le_antisymm (Finset.sup_le fun i₁ _ ↦ by split_ifs <;> omega) ?_
    have h0 := Finset.le_sup (f := fun i₁ : Fin n ↦ if i₁.1 < a then 1 else 0)
      (Finset.mem_univ (⟨0, hn0⟩ : Fin n))
    dsimp only at h0
    simpa [show 0 < a by omega] using h0
  have hss2 : sliceWeight2 F E₂ = 1 := by
    rw [sliceWeight2_def, colSpanSubmodule_def]
    have hsp : Submodule.span F (Set.range fun i₂ : Fin n ↦ fun i₁ ↦ E₂ i₁ i₂) =
        Submodule.span F ({c} : Set (Fin n → L)) := by
      apply le_antisymm <;> rw [Submodule.span_le]
      · rintro _ ⟨i₂, rfl⟩; exact Submodule.subset_span rfl
      · rintro _ rfl; exact Submodule.subset_span ⟨⟨0, hn0⟩, rfl⟩
    have hcne : c ≠ 0 := fun h ↦
      α.ne_zero ⟨0, hn0⟩ (by simpa [c, show 0 < a by omega] using congr_fun h ⟨0, hn0⟩)
    rw [hsp, finrank_span_singleton hcne]
  have hfw3 : fibreWeight3 F E₂ = a := by
    refine le_antisymm ?_ (hcol ▸ colMaxRankWeight_le_fibreWeight3 E₂)
    have hsub : entrySpan F E₂ ≤ Submodule.span F (Set.range c) := by
      rw [entrySpan_def, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨p.1, (prop5_5_E2_apply (α : Fin n → L) μ p.1 p.2).symm⟩
    rw [fibreWeight3_def, ← hwc, vecRankWeight_def]
    exact Submodule.finrank_mono hsub
  have hss1 : sliceWeight1 F E₂ = a := by
    refine le_antisymm ?_ (hcol ▸ colMaxRankWeight_le_sliceWeight1 E₂)
    rw [sliceWeight1_def, rowSpanSubmodule_def]
    let f : Fin a → (Fin n → L) := fun k ↦ E₂ ⟨k.1, lt_of_lt_of_le k.2 han⟩
    have hsub : Submodule.span F (Set.range fun i₁ : Fin n ↦ E₂ i₁) ≤
        Submodule.span F (Set.range f) := by
      rw [Submodule.span_le]; rintro _ ⟨i₁, rfl⟩
      by_cases hi : i₁.1 < a
      · exact Submodule.subset_span ⟨⟨i₁.1, hi⟩, rfl⟩
      · have hz : E₂ i₁ = 0 := by ext i₂; simp [E₂, a, hi]
        change E₂ i₁ ∈ Submodule.span F (Set.range f); rw [hz]; exact Submodule.zero_mem _
    have _ : Module.Finite F (Submodule.span F (Set.range f)) :=
      Module.Finite.span_of_finite F (Set.finite_range f)
    exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card (Set.range f)).trans
      (by rw [Set.toFinset_range]; exact le_trans Finset.card_image_le (by simp)))
  have hsum : sumSliceWeight F E₂ = n - μ - 1 := by
    rw [sumSliceWeight_def, hfw3, hss1, hss2, min_eq_right (by omega)]; dsimp [a]; omega
  refine ⟨hss1, hss2, hfw3, hsum, hcol, hrow, ?_⟩
  rw [hcol]; dsimp [a]; omega

/-- **Erratum in Proposition 5.5, Part 2 (lines 1436, 1440–1451)**: When $\mu = n - 3$ ($n \ge 3$),
$n - \mu - 1 = 2$ and $\lfloor (n - \mu - 1)/2 \rfloor = 1$, so EVERY matrix $E$ satisfying
Equation (11) ($w_{\Sigma\mathrm{ss}}(E) \le 2$) satisfies Equation (5) for BOTH $j = 1$ and
$j = 2$. -/
theorem prop5_5_part2_counterexample [FiniteDimensional F L] {n : ℕ} (hn : 3 ≤ n)
    (E : Matrix (Fin n) (Fin n) L) (hsum : sumSliceWeight F E ≤ n - (n - 3) - 1) :
    colMaxRankWeight F E ≤ (n - (n - 3) - 1) / 2 ∧
      rowMaxRankWeight F E ≤ (n - (n - 3) - 1) / 2 := by
  have harith : n - (n - 3) - 1 = 2 := by omega
  have hrad : (n - (n - 3) - 1) / 2 = 1 := by omega
  rw [harith, sumSliceWeight_def] at hsum
  rw [hrad]
  by_cases hE : E = 0
  · subst hE; simp
  · have h1 : 1 ≤ sliceWeight1 F E := Nat.pos_of_ne_zero (mt (sliceWeight1_eq_zero_iff E).mp hE)
    have h2 : 1 ≤ sliceWeight2 F E := Nat.pos_of_ne_zero (mt (sliceWeight2_eq_zero_iff E).mp hE)
    have hfw : fibreWeight3 F E ≤ 1 := by omega
    exact ⟨(colMaxRankWeight_le_fibreWeight3 E).trans hfw,
      (rowMaxRankWeight_le_fibreWeight3 E).trans hfw⟩

end Proposition5_5

end Papers.arxiv_2604_16105
