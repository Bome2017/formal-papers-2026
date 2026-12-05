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

public import Papers.arxiv_2604_16105.Distances
public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot

/-!
# Fibre-Wise Decoding Algorithms (Algorithms 1, 1', and 2)

This module formalizes Subsection 4.1 (`\label{subsec:decodingfibrewise}`, lines 906–1058) of
Eimear Byrne, Alain Couvreur, and Lucien François, *"Decoding Algorithms for Tensor Codes"*
(`arXiv:2604.16105v1`):

1. **Canonical Bounded-Distance Gabidulin Decoder (`gabDec`)**:
   - Uniqueness within the bounded-distance radius $\lfloor \frac{n - k}{2} \rfloor$
     (`exists_unique_gabidulin_within_radius`).
   - Totalized decoder `gabDec` returning the unique codeword $c \in \mathscr{G}_k(\alpha)$ with
     $\mathrm{rank}_F(r - c) \le \lfloor \frac{n - k}{2} \rfloor$, or $r$ on decoding failure, with
     correctness `gabDec_add_eq`, `gabDec_eq_self`, and `gabDec_mem_or_eq`.

2. **Algorithms 1 and 1' and Equation (5)**:
   - Column-wise (`alg1ColDec`) and row-wise (`alg1RowDec`) fibre decoders applying `gabDec` at
     dimensions $\max(\pi_1(\mathcal{S})) + 1$ and $\max(\pi_2(\mathcal{S})) + 1$.
   - Soundness up to column/row max-rank radius (`alg1ColDec_eq_of_colMaxRankWeight_le`,
     `alg1RowDec_eq_of_rowMaxRankWeight_le`).

3. **Lemma 4.1, Algorithm 2, and Theorem 4.2**:
   - Hamming weight (`hammingNorm`), the min-max criterion equivalence for Equation (6)
     (`min_sup_vecRankWeight_col_le_iff`), and Lemma 4.1
     (`\label{lemma:ErrorMaxRankcolumnsHammingRows}`, `hammingWeight_row_sub_le`).
   - Two-way fibre-wise decoder `alg2TwoWayDec` (Algorithm 2) and Theorem 4.2
     (`\label{thm:twowayscriterion}`, `alg2TwoWayDec_eq_of_exists_col_subset`).

4. **Correctable Error Sets, Counting Lower Bounds (Equations (8)–(9)), Example 4.3, Remark 4.4**:
   - Correctable error sets `correctableErrsAlg1` ($\mathcal{E}_1$), `correctableErrsAlg2`
     ($\mathcal{E}_2$), and `correctableErrsAlg2RowFirst`, together with $\mathcal{E}_1 \subseteq
     \mathcal{E}_2$ (`correctableErrsAlg1_subset_correctableErrsAlg2`).
   - Landsberg rank-weight counting `natCard_vecRankWeight_eq` and the cardinality lower bounds in
     Equations (8) and (9) (`card_correctableErrsAlg1_ge`, `card_correctableErrsAlg2_ge`).
   - Verification of Example 4.3 ($E_1 \in \mathcal{E}_1$, $E_2 \notin \mathcal{E}_1$,
     $E_2 \in \mathcal{E}_2$) and Remark 4.4 (row-first vs. column-first asymmetry and exact row
     ranks of $E_2$), with an explicit finite-field witness over $\mathbb{F}_{3^5}$.

## Main declarations

- `Papers.arxiv_2604_16105.exists_unique_gabidulin_within_radius`,
  `Papers.arxiv_2604_16105.gabDec`, `Papers.arxiv_2604_16105.gabDec_add_eq`,
  `Papers.arxiv_2604_16105.gabDec_eq_self`, `Papers.arxiv_2604_16105.gabDec_mem_or_eq`
- `Papers.arxiv_2604_16105.alg1ColDec`, `Papers.arxiv_2604_16105.alg1RowDec`,
  `Papers.arxiv_2604_16105.alg1ColDec_eq_of_max_vecRankWeight_le`,
  `Papers.arxiv_2604_16105.alg1RowDec_eq_of_max_vecRankWeight_le`
- `Papers.arxiv_2604_16105.vecRankWeight_le_hammingNorm`,
  `Papers.arxiv_2604_16105.min_sup_vecRankWeight_col_le_iff`,
  `Papers.arxiv_2604_16105.hammingWeight_row_sub_le`
- `Papers.arxiv_2604_16105.alg2TwoWayDec`,
  `Papers.arxiv_2604_16105.alg2TwoWayDec_eq_of_exists_col_subset`,
  `Papers.arxiv_2604_16105.alg2TwoWayDec_eq_of_sInf_le`
- `Papers.arxiv_2604_16105.correctableErrsAlg1`,
  `Papers.arxiv_2604_16105.correctableErrsAlg2`,
  `Papers.arxiv_2604_16105.correctableErrsAlg1_subset_correctableErrsAlg2`,
  `Papers.arxiv_2604_16105.natCard_vecRankWeight_eq`,
  `Papers.arxiv_2604_16105.card_correctableErrsAlg1_ge`,
  `Papers.arxiv_2604_16105.card_correctableErrsAlg2_ge`
- `Papers.arxiv_2604_16105.ex4_5_E1`, `Papers.arxiv_2604_16105.ex4_5_E2`,
  `Papers.arxiv_2604_16105.ex4_5_E1_mem_correctableErrsAlg1`,
  `Papers.arxiv_2604_16105.ex4_5_E2_not_mem_correctableErrsAlg1`,
  `Papers.arxiv_2604_16105.ex4_5_E2_mem_correctableErrsAlg2`,
  `Papers.arxiv_2604_16105.exists_field_ex4_5`,
  `Papers.arxiv_2604_16105.alg2RowFirstDec`,
  `Papers.arxiv_2604_16105.ex4_5_E2_row3_rank_eq`,
  `Papers.arxiv_2604_16105.ex4_5_E2_row4_rank_eq`,
  `Papers.arxiv_2604_16105.exists_ex4_6_asymmetry`

## Source correspondence

- Subsection 4.1, lines 906–1058: `gabDec`, Algorithms 1 and 1', Equation (5), Lemma 4.1
  and Equation (6), Algorithm 2, Theorem 4.2 and Equation (7), Example 4.3, Equations (8)–(9),
  and Remark 4.4.

## Formalization Notes

- In Remark 4.4 (line 1055), it is stated that each row of $E_2$ from Example 4.3 has
  $\mathbb{F}_3$-rank at least $3$. In fact, rows $4$ and $5$ (0-indexed rows $3$ and $4$) are
  $(\alpha_1, \alpha_2, 0, 0, \alpha_2)$ and $(\alpha_1, \alpha_2, 0, 0, \alpha_1)$, each of
  $\mathbb{F}_3$-rank $2$ (`ex4_5_E2_row3_rank_eq`, `ex4_5_E2_row4_rank_eq`). The conclusion that
  no row of $E_2$ decodes to $0$ still holds since every row has rank at least $2 > 1$, and
  row-first decoding asymmetry holds (tested explicitly in `exists_ex4_6_asymmetry`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_16105

/-! ### Bounded-Distance Gabidulin Decoder `gabDec` -/

section GabidulinDecoder

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- Uniqueness of bounded-distance Gabidulin decoding within rank radius
$\lfloor \frac{n - k}{2} \rfloor$. -/
theorem exists_unique_gabidulin_within_radius {n : ℕ} (k : ℕ) (α : Module.Basis (Fin n) F L)
    (r c₁ c₂ : Fin n → L) (hc₁ : c₁ ∈ gabidulinCode F k α) (hc₂ : c₂ ∈ gabidulinCode F k α)
    (hr₁ : vecRankWeight F (r - c₁) ≤ (n - k) / 2)
    (hr₂ : vecRankWeight F (r - c₂) ≤ (n - k) / 2) : c₁ = c₂ := by
  rcases le_or_gt k n with hkn | hnk
  · rcases eq_or_ne k 0 with rfl | hk0
    · obtain ⟨v₁, hv₁⟩ := (mem_gabidulinCode 0 α c₁).mp hc₁
      obtain ⟨v₂, hv₂⟩ := (mem_gabidulinCode 0 α c₂).mp hc₂
      ext i
      have h1 : c₁ i = 0 := by simpa [evalLinearized_apply] using (hv₁ i).symm
      have h2 : c₂ i = 0 := by simpa [evalLinearized_apply] using (hv₂ i).symm
      rw [h1, h2]
    · by_contra hne
      have hdiff : c₁ - c₂ ∈ gabidulinCode F k α := (gabidulinCode F k α).sub_mem hc₁ hc₂
      have hwt := le_vecRankWeight_of_mem_gabidulinCode hkn α hdiff (sub_ne_zero.mpr hne)
      have hsplit : c₁ - c₂ = (r - c₂) + -(r - c₁) := by abel
      have htri : vecRankWeight F (c₁ - c₂) ≤
          vecRankWeight F (r - c₂) + vecRankWeight F (r - c₁) := by
        calc vecRankWeight F (c₁ - c₂)
            = vecRankWeight F ((r - c₂) + -(r - c₁)) := by rw [hsplit]
          _ ≤ vecRankWeight F (r - c₂) + vecRankWeight F (-(r - c₁)) :=
              vecRankWeight_add_le (F := F) (r - c₂) (-(r - c₁))
          _ = vecRankWeight F (r - c₂) + vecRankWeight F (r - c₁) := by rw [vecRankWeight_neg]
      omega
  · have hzero : (n - k) / 2 = 0 := by omega
    rw [hzero, Nat.le_zero, vecRankWeight_eq_zero_iff, sub_eq_zero] at hr₁ hr₂
    exact hr₁.symm.trans hr₂

/-- Canonical bounded-distance Gabidulin decoder $\texttt{GabDec}(r, k, \alpha)$: returns the
unique codeword $c \in \mathscr{G}_k(\alpha)$ satisfying
$\mathrm{rank}_F(r - c) \le \lfloor \frac{n - k}{2} \rfloor$, or returns $r$ on decoding failure
(Subsection 4.1, line 912). -/
noncomputable def gabDec {n : ℕ} (r : Fin n → L) (k : ℕ) (α : Module.Basis (Fin n) F L) :
    Fin n → L :=
  @dite _ (∃ c ∈ gabidulinCode F k α, vecRankWeight F (r - c) ≤ (n - k) / 2)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ r)

/-- Unfolding definition of `gabDec`. -/
theorem gabDec_def {n : ℕ} (r : Fin n → L) (k : ℕ) (α : Module.Basis (Fin n) F L) :
    gabDec r k α =
      @dite _ (∃ c ∈ gabidulinCode F k α, vecRankWeight F (r - c) ≤ (n - k) / 2)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ r) := (rfl)

/-- Characterization of `gabDec` when a codeword lies within the decoding radius
$\lfloor \frac{n - k}{2} \rfloor$. -/
theorem gabDec_eq_of_dist_le {n : ℕ} {k : ℕ} {α : Module.Basis (Fin n) F L}
    {r c : Fin n → L} (hc : c ∈ gabidulinCode F k α)
    (hdist : vecRankWeight F (r - c) ≤ (n - k) / 2) :
    gabDec r k α = c := by
  have hex : ∃ c' ∈ gabidulinCode F k α, vecRankWeight F (r - c') ≤ (n - k) / 2 := ⟨c, hc, hdist⟩
  rw [gabDec_def, dite_eq_left hex]
  exact exists_unique_gabidulin_within_radius k α r hex.choose c hex.choose_spec.1 hc
    hex.choose_spec.2 hdist

/-- Soundness of `gabDec`: if $c \in \mathscr{G}_k(\alpha)$ and
$\mathrm{rank}_F(e) \le \lfloor \frac{n - k}{2} \rfloor$, then
$\texttt{GabDec}(c + e, k, \alpha) = c$. -/
theorem gabDec_add_eq {n : ℕ} {k : ℕ} {α : Module.Basis (Fin n) F L}
    {c e : Fin n → L} (hc : c ∈ gabidulinCode F k α)
    (he : vecRankWeight F e ≤ (n - k) / 2) :
    gabDec (c + e) k α = c :=
  gabDec_eq_of_dist_le hc (by simpa [add_sub_cancel_left] using he)

/-- Idempotence on Gabidulin codewords: if $c \in \mathscr{G}_k(\alpha)$, then
$\texttt{GabDec}(c, k, \alpha) = c$. -/
theorem gabDec_eq_self {n : ℕ} {k : ℕ} {α : Module.Basis (Fin n) F L}
    {c : Fin n → L} (hc : c ∈ gabidulinCode F k α) :
    gabDec c k α = c := by
  simpa using gabDec_add_eq hc (e := 0) (by simp)

/-- Every output of $\texttt{GabDec}(r, k, \alpha)$ is either a Gabidulin codeword in
$\mathscr{G}_k(\alpha)$ or the received word $r$ itself (Subsection 4.1, lines 912 and 970). -/
theorem gabDec_mem_or_eq {n : ℕ} (r : Fin n → L) (k : ℕ) (α : Module.Basis (Fin n) F L) :
    gabDec r k α ∈ gabidulinCode F k α ∨ gabDec r k α = r := by
  classical
  rw [gabDec_def]
  split_ifs with h
  · exact Or.inl h.choose_spec.1
  · exact Or.inr rfl

/-- $\texttt{GabDec}(r, k, \alpha) = 0$ if and only if
$\mathrm{rank}_F(r) \le \lfloor \frac{n - k}{2} \rfloor$. -/
@[simp] theorem gabDec_eq_zero_iff {n : ℕ} (r : Fin n → L) (k : ℕ)
    (α : Module.Basis (Fin n) F L) :
    gabDec r k α = 0 ↔ vecRankWeight F r ≤ (n - k) / 2 := by
  constructor
  · intro hzero
    classical
    rw [gabDec_def] at hzero
    split_ifs at hzero with h
    · have hdist := h.choose_spec.2
      rw [hzero, sub_zero] at hdist
      exact hdist
    · rw [hzero, vecRankWeight_zero]
      exact Nat.zero_le _
  · intro hr
    simpa using gabDec_add_eq (c := 0) (e := r) (gabidulinCode F k α).zero_mem hr

/-- When $k \ge n$, `gabDec` has radius $0$ and acts as the identity on all vectors. -/
theorem gabDec_eq_self_of_le {n k : ℕ} (hnk : n ≤ k) (r : Fin n → L)
    (α : Module.Basis (Fin n) F L) : gabDec r k α = r := by
  classical
  rw [gabDec_def]
  split_ifs with h
  · have hzero : (n - k) / 2 = 0 := by omega
    have hr : vecRankWeight F (r - h.choose) ≤ 0 := h.choose_spec.2.trans_eq hzero
    rw [Nat.le_zero, vecRankWeight_eq_zero_iff, sub_eq_zero] at hr
    exact hr.symm
  · rfl

end GabidulinDecoder

/-! ### Algorithms 1, 1', Equation (5), and Lemma 4.1 -/

section AlgorithmOne

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- Algorithm 1: Column-wise fibre decoding applying `gabDec` at
dimension $\max(\pi_1(\mathcal{S})) + 1$ to each column $R[:, i_2]$. -/
noncomputable def alg1ColDec {n : ℕ} (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) (R : Matrix (Fin n) (Fin n) L) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i₁ i₂ ↦ gabDec (fun r ↦ R r i₂) (maxProj1 S + 1) α i₁

/-- Unfolding definition of `alg1ColDec`. -/
theorem alg1ColDec_def {n : ℕ} (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n))
    (R : Matrix (Fin n) (Fin n) L) :
    alg1ColDec α S R =
      Matrix.of fun i₁ i₂ ↦ gabDec (fun r ↦ R r i₂) (maxProj1 S + 1) α i₁ := (rfl)

@[simp] lemma alg1ColDec_apply {n : ℕ} (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) (R : Matrix (Fin n) (Fin n) L) (i₁ i₂ : Fin n) :
    alg1ColDec α S R i₁ i₂ = gabDec (fun r ↦ R r i₂) (maxProj1 S + 1) α i₁ := (rfl)

/-- Algorithm 1': Row-wise fibre decoding applying `gabDec` at
dimension $\max(\pi_2(\mathcal{S})) + 1$ to each row $R[i_1, :]$. -/
noncomputable def alg1RowDec {n : ℕ} (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) (R : Matrix (Fin n) (Fin n) L) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i₁ i₂ ↦ gabDec (R i₁) (maxProj2 S + 1) α i₂

/-- Unfolding definition of `alg1RowDec`. -/
theorem alg1RowDec_def {n : ℕ} (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n))
    (R : Matrix (Fin n) (Fin n) L) :
    alg1RowDec α S R =
      Matrix.of fun i₁ i₂ ↦ gabDec (R i₁) (maxProj2 S + 1) α i₂ := (rfl)

@[simp] lemma alg1RowDec_apply {n : ℕ} (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) (R : Matrix (Fin n) (Fin n) L) (i₁ i₂ : Fin n) :
    alg1RowDec α S R i₁ i₂ = gabDec (R i₁) (maxProj2 S + 1) α i₂ := (rfl)

/-- Maximum first projection of a rectangular product $\llbracket 0, \mu_1 \rrbracket \times
\llbracket 0, \mu_2 \rrbracket$ when $\mu_1 < n$. -/
theorem maxProj1_finIic_prod {n : ℕ} [NeZero n] {μ₁ : ℕ} (hμ₁ : μ₁ < n) (μ₂ : ℕ) :
    maxProj1 (finIic (n := n) μ₁ ×ˢ finIic (n := n) μ₂) = μ₁ := by
  rw [maxProj1_def]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro s hs
    exact (mem_finIic μ₁ s.1).mp (Finset.mem_product.mp hs).1
  · have hmem : ((⟨μ₁, hμ₁⟩ : Fin n), (0 : Fin n)) ∈ finIic μ₁ ×ˢ finIic μ₂ :=
      Finset.mem_product.mpr
        ⟨(mem_finIic μ₁ _).mpr le_rfl, (mem_finIic μ₂ _).mpr (Nat.zero_le μ₂)⟩
    exact Finset.le_sup (f := fun p : Fin n × Fin n ↦ p.1.val) hmem

/-- Maximum second projection of a rectangular product $\llbracket 0, \mu_1 \rrbracket \times
\llbracket 0, \mu_2 \rrbracket$ when $\mu_2 < n$. -/
theorem maxProj2_finIic_prod {n : ℕ} [NeZero n] (μ₁ : ℕ) {μ₂ : ℕ} (hμ₂ : μ₂ < n) :
    maxProj2 (finIic (n := n) μ₁ ×ˢ finIic (n := n) μ₂) = μ₂ := by
  rw [maxProj2_def]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro s hs
    exact (mem_finIic μ₂ s.2).mp (Finset.mem_product.mp hs).2
  · have hmem : ((0 : Fin n), (⟨μ₂, hμ₂⟩ : Fin n)) ∈ finIic μ₁ ×ˢ finIic μ₂ :=
      Finset.mem_product.mpr
        ⟨(mem_finIic μ₁ _).mpr (Nat.zero_le μ₁), (mem_finIic μ₂ _).mpr le_rfl⟩
    exact Finset.le_sup (f := fun p : Fin n × Fin n ↦ p.2.val) hmem

/-- **Equation (5) (`\label{eq:CriterionFibreWiseNaive}`, $j = 1$)**: Algorithm 1 recovers
$C \in \mathcal{C}_\alpha(\mathcal{S})$ from $R = C + E$ whenever every column of $E$ has
$F$-rank weight at most $\lfloor \frac{n - \max \pi_1(\mathcal{S}) - 1}{2} \rfloor$. -/
theorem alg1ColDec_eq_of_max_vecRankWeight_le {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n))
    {C E : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α S)
    (hE : ∀ i₂ : Fin n,
      vecRankWeight F (fun i₁ ↦ E i₁ i₂) ≤ (n - maxProj1 S - 1) / 2) :
    alg1ColDec α S (C + E) = C := by
  ext i₁ i₂
  have hcol : (fun r ↦ C r i₂) ∈ gabidulinCode F (maxProj1 S + 1) α :=
    col_mem_gabidulinCode_of_mem_evalRothCode α S hC i₂
  have he : vecRankWeight F (fun r ↦ E r i₂) ≤ (n - (maxProj1 S + 1)) / 2 := by
    rw [← Nat.sub_sub]
    exact hE i₂
  have hdec := gabDec_add_eq hcol he
  rw [alg1ColDec_apply]
  exact congr_fun hdec i₁

/-- **Equation (5) in `colMaxRankWeight` form**: Algorithm 1 recovers $C$ whenever
$w_{\mathrm{rk}_1}(E) \le \lfloor \frac{n - \max \pi_1(\mathcal{S}) - 1}{2} \rfloor$. -/
theorem alg1ColDec_eq_of_colMaxRankWeight_le {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n))
    {C E : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α S)
    (hE : colMaxRankWeight F E ≤ (n - maxProj1 S - 1) / 2) :
    alg1ColDec α S (C + E) = C := by
  refine alg1ColDec_eq_of_max_vecRankWeight_le α S hC fun i₂ ↦ ?_
  have hle : vecRankWeight F (fun i₁ ↦ E i₁ i₂) ≤ colMaxRankWeight F E := by
    rw [colMaxRankWeight_def]
    exact Finset.le_sup (f := fun j : Fin n ↦ vecRankWeight F (fun i₁ ↦ E i₁ j))
      (Finset.mem_univ i₂)
  exact hle.trans hE

/-- **Equation (5) (`\label{eq:CriterionFibreWiseNaive}`, $j = 2$)**: Algorithm 1' recovers
$C \in \mathcal{C}_\alpha(\mathcal{S})$ from $R = C + E$ whenever every row of $E$ has
$F$-rank weight at most $\lfloor \frac{n - \max \pi_2(\mathcal{S}) - 1}{2} \rfloor$. -/
theorem alg1RowDec_eq_of_max_vecRankWeight_le {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n))
    {C E : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α S)
    (hE : ∀ i₁ : Fin n, vecRankWeight F (E i₁) ≤ (n - maxProj2 S - 1) / 2) :
    alg1RowDec α S (C + E) = C := by
  ext i₁ i₂
  have hrow : C i₁ ∈ gabidulinCode F (maxProj2 S + 1) α :=
    row_mem_gabidulinCode_of_mem_evalRothCode α S hC i₁
  have he : vecRankWeight F (E i₁) ≤ (n - (maxProj2 S + 1)) / 2 := by
    rw [← Nat.sub_sub]
    exact hE i₁
  have hdec := gabDec_add_eq hrow he
  rw [alg1RowDec_apply]
  exact congr_fun hdec i₂

/-- **Equation (5) in `rowMaxRankWeight` form**: Algorithm 1' recovers $C$ whenever
$w_{\mathrm{rk}_2}(E) \le \lfloor \frac{n - \max \pi_2(\mathcal{S}) - 1}{2} \rfloor$. -/
theorem alg1RowDec_eq_of_rowMaxRankWeight_le {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n))
    {C E : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α S)
    (hE : rowMaxRankWeight F E ≤ (n - maxProj2 S - 1) / 2) :
    alg1RowDec α S (C + E) = C := by
  refine alg1RowDec_eq_of_max_vecRankWeight_le α S hC fun i₁ ↦ ?_
  have hle : vecRankWeight F (E i₁) ≤ rowMaxRankWeight F E := by
    rw [rowMaxRankWeight_def]
    exact Finset.le_sup (f := fun i : Fin n ↦ vecRankWeight F (E i)) (Finset.mem_univ i₁)
  exact hle.trans hE

/-- **Equation (5) specialized to rectangular support $\llbracket 0, \mu_1 \rrbracket \times
\llbracket 0, \mu_2 \rrbracket$ ($j = 1$)**. -/
theorem alg1ColDec_eq_of_max_vecRankWeight_le_product {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n)
    {C E : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂))
    (hE : ∀ i₂ : Fin n, vecRankWeight F (fun i₁ ↦ E i₁ i₂) ≤ (n - μ₁ - 1) / 2) :
    alg1ColDec α (finIic μ₁ ×ˢ finIic μ₂) (C + E) = C := by
  refine alg1ColDec_eq_of_max_vecRankWeight_le α (finIic μ₁ ×ˢ finIic μ₂) hC ?_
  rw [maxProj1_finIic_prod hμ₁ μ₂]
  exact hE

/-- **Equation (5) specialized to rectangular support $\llbracket 0, \mu_1 \rrbracket \times
\llbracket 0, \mu_2 \rrbracket$ ($j = 2$)**. -/
theorem alg1RowDec_eq_of_max_vecRankWeight_le_product {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ₁ : ℕ) {μ₂ : ℕ} (hμ₂ : μ₂ < n)
    {C E : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂))
    (hE : ∀ i₁ : Fin n, vecRankWeight F (E i₁) ≤ (n - μ₂ - 1) / 2) :
    alg1RowDec α (finIic μ₁ ×ˢ finIic μ₂) (C + E) = C := by
  refine alg1RowDec_eq_of_max_vecRankWeight_le α (finIic μ₁ ×ˢ finIic μ₂) hC ?_
  rw [maxProj2_finIic_prod μ₁ hμ₂]
  exact hE

end AlgorithmOne

section HammingAndLemma43

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The $F$-rank weight of $u \in L^n$ is bounded from above by its Hamming weight `hammingNorm u`
(Subsection 4.1, line 952). -/
theorem vecRankWeight_le_hammingNorm [DecidableEq L] {n : ℕ} (u : Fin n → L) :
    vecRankWeight F u ≤ hammingNorm u := by
  simpa [hammingNorm] using vecRankWeight_le_hammingWeight (F := F) u

/-- Equivalence between the min-max formulation of Equation (6) via `sInf` and the existence of a
$\kappa$-element column subset $J$ of rank at most $\theta$ when $\kappa \le n$. -/
theorem min_sup_vecRankWeight_col_le_iff {n : ℕ} (θ κ : ℕ) (hκ : κ ≤ n)
    (E : Matrix (Fin n) (Fin n) L) :
    sInf {m : ℕ | ∃ J : Finset (Fin n),
        J.card = κ ∧ J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ E i₁ i₂)) = m} ≤ θ ↔
      ∃ J : Finset (Fin n), J.card = κ ∧ ∀ i₂ ∈ J, vecRankWeight F (fun i₁ ↦ E i₁ i₂) ≤ θ := by
  obtain ⟨J₀, _, hJ₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simpa using hκ)
  have hne : {m : ℕ | ∃ J : Finset (Fin n),
      J.card = κ ∧ J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ E i₁ i₂)) = m}.Nonempty :=
    ⟨J₀.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ E i₁ i₂)), J₀, hJ₀, rfl⟩
  constructor
  · intro hsInf
    obtain ⟨J, hJ, hsup⟩ := Nat.sInf_mem hne
    refine ⟨J, hJ, fun i₂ hi₂ ↦ ?_⟩
    have hle : vecRankWeight F (fun i₁ ↦ E i₁ i₂) ≤
        J.sup (fun j ↦ vecRankWeight F (fun i₁ ↦ E i₁ j)) :=
      Finset.le_sup (f := fun j ↦ vecRankWeight F (fun i₁ ↦ E i₁ j)) hi₂
    omega
  · rintro ⟨J, hJ, hle⟩
    have hmem : J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ E i₁ i₂)) ∈
        {m : ℕ | ∃ J : Finset (Fin n),
          J.card = κ ∧ J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ E i₁ i₂)) = m} :=
      ⟨J, hJ, rfl⟩
    exact (Nat.sInf_le hmem).trans (Finset.sup_le hle)

/-- **Lemma 4.1**: If $E$ has at least $\kappa$
columns of $F$-rank weight at most $\theta$ (Equation (6)), and $\tilde{C}$ agrees with $C$ on
every column where $E$ has $F$-rank weight at most $\theta$, then every row of $\tilde{E} :=
\tilde{C} - C$ has Hamming weight at most $n - \kappa$. -/
theorem hammingWeight_row_sub_le [DecidableEq L] {n : ℕ} (θ κ : ℕ)
    (E C tildeC : Matrix (Fin n) (Fin n) L)
    (hE : ∃ J : Finset (Fin n),
      J.card = κ ∧ ∀ i₂ ∈ J, vecRankWeight F (fun i₁ ↦ E i₁ i₂) ≤ θ)
    (hdec : ∀ i₂ : Fin n,
      vecRankWeight F (fun i₁ ↦ E i₁ i₂) ≤ θ →
        (fun i₁ ↦ C i₁ i₂) = (fun i₁ ↦ tildeC i₁ i₂)) :
    ∀ i₁ : Fin n, hammingNorm ((tildeC - C) i₁) ≤ n - κ := by
  obtain ⟨J, hJcard, hJle⟩ := hE
  intro i₁
  rw [hammingNorm]
  have hsub : Finset.univ.filter (fun i₂ : Fin n ↦ (tildeC - C) i₁ i₂ ≠ 0) ⊆ Finset.univ \ J := by
    intro i₂ hi₂
    rw [Finset.mem_filter] at hi₂
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi₂J ↦ hi₂.2 ?_⟩
    have heq := congr_fun (hdec i₂ (hJle i₂ hi₂J)) i₁
    simp [Matrix.sub_apply, heq]
  calc (Finset.univ.filter (fun i₂ : Fin n ↦ (tildeC - C) i₁ i₂ ≠ 0)).card
      ≤ (Finset.univ \ J).card := Finset.card_le_card hsub
    _ = n - κ := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin,
          hJcard]

end HammingAndLemma43

section Lemma43Alg1

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- **Lemma 4.1 applied to Algorithm 1**: If $E$
has $\kappa$ columns of $F$-rank weight at most $\lfloor \frac{n - \max \pi_1(\mathcal{S}) - 1}{2}
\rfloor$, then every row of $\texttt{Alg1}(C + E) - C$ has Hamming weight at most $n - \kappa$. -/
theorem hammingWeight_row_alg1ColDec_sub_le [DecidableEq L] {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) (κ : ℕ)
    {C E : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α S)
    (hE : ∃ J : Finset (Fin n),
      J.card = κ ∧ ∀ i₂ ∈ J, vecRankWeight F (fun i₁ ↦ E i₁ i₂) ≤ (n - maxProj1 S - 1) / 2) :
    ∀ i₁ : Fin n, hammingNorm ((alg1ColDec α S (C + E) - C) i₁) ≤ n - κ := by
  refine hammingWeight_row_sub_le ((n - maxProj1 S - 1) / 2) κ E C
    (alg1ColDec α S (C + E)) hE fun i₂ hi₂ ↦ ?_
  have hcol : (fun r ↦ C r i₂) ∈ gabidulinCode F (maxProj1 S + 1) α :=
    col_mem_gabidulinCode_of_mem_evalRothCode α S hC i₂
  have he : vecRankWeight F (fun r ↦ E r i₂) ≤ (n - (maxProj1 S + 1)) / 2 := by
    rw [← Nat.sub_sub]
    exact hi₂
  ext i₁
  rw [alg1ColDec_apply]
  exact (congr_fun (gabDec_add_eq hcol he) i₁).symm

end Lemma43Alg1

/-! ### Algorithm 2 and Theorem 4.2 -/

section AlgorithmTwo

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- Algorithm 2: Two-way fibre-wise decoding on
$\mathcal{C}_\alpha(\llbracket 0, \mu_1 \rrbracket \times \llbracket 0, \mu_2 \rrbracket)$,
first decoding columns with `gabDec` at dimension $\mu_1 + 1$ and then decoding rows of the
intermediate matrix with `gabDec` at dimension $\mu_2 + 1$. -/
noncomputable def alg2TwoWayDec {n : ℕ} (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ)
    (R : Matrix (Fin n) (Fin n) L) : Matrix (Fin n) (Fin n) L :=
  let tildeC : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun i₁ i₂ ↦ gabDec (fun r ↦ R r i₂) (μ₁ + 1) α i₁
  Matrix.of fun i₁ i₂ ↦ gabDec (tildeC i₁) (μ₂ + 1) α i₂

/-- Unfolding definition of `alg2TwoWayDec`. -/
theorem alg2TwoWayDec_def {n : ℕ} (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ)
    (R : Matrix (Fin n) (Fin n) L) :
    alg2TwoWayDec α μ₁ μ₂ R =
      let tildeC : Matrix (Fin n) (Fin n) L :=
        Matrix.of fun i₁ i₂ ↦ gabDec (fun r ↦ R r i₂) (μ₁ + 1) α i₁
      Matrix.of fun i₁ i₂ ↦ gabDec (tildeC i₁) (μ₂ + 1) α i₂ := (rfl)

@[simp] lemma alg2TwoWayDec_apply {n : ℕ} (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ)
    (R : Matrix (Fin n) (Fin n) L) (i₁ i₂ : Fin n) :
    alg2TwoWayDec α μ₁ μ₂ R i₁ i₂ =
      gabDec (fun j ↦ gabDec (fun r ↦ R r j) (μ₁ + 1) α i₁) (μ₂ + 1) α i₂ := (rfl)

/-- When $\mu_1, \mu_2 < n$, Algorithm 2 is the composition of `alg1RowDec` and `alg1ColDec`
for $S = \llbracket 0, \mu_1 \rrbracket \times \llbracket 0, \mu_2 \rrbracket$. -/
theorem alg2TwoWayDec_eq_alg1RowDec_comp_alg1ColDec {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    (R : Matrix (Fin n) (Fin n) L) :
    alg2TwoWayDec α μ₁ μ₂ R =
      alg1RowDec α (finIic μ₁ ×ˢ finIic μ₂) (alg1ColDec α (finIic μ₁ ×ˢ finIic μ₂) R) := by
  ext i₁ i₂
  rw [alg2TwoWayDec_apply, alg1RowDec_apply, maxProj2_finIic_prod μ₁ hμ₂]
  congr 1
  ext j
  rw [alg1ColDec_apply, maxProj1_finIic_prod hμ₁ μ₂]

/-- **Theorem 4.2 (`\label{thm:twowayscriterion}`, Equation (7))**: For $\mu_1, \mu_2 < n$,
$C \in \mathcal{C}_\alpha(\llbracket 0, \mu_1 \rrbracket \times \llbracket 0, \mu_2 \rrbracket)$,
and $E$ having at least $\lceil \frac{n + \mu_2 + 1}{2} \rceil = \lfloor \frac{n + \mu_2 + 2}{2}
\rfloor$ columns of $F$-rank weight at most $\lfloor \frac{n - \mu_1 - 1}{2} \rfloor$,
Algorithm 2 on $C + E$ returns $C$. -/
theorem alg2TwoWayDec_eq_of_exists_col_subset {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    {C E : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂))
    (hE : ∃ J : Finset (Fin n),
      J.card = (n + μ₂ + 2) / 2 ∧
        ∀ i₂ ∈ J, vecRankWeight F (fun i₁ ↦ E i₁ i₂) ≤ (n - μ₁ - 1) / 2) :
    alg2TwoWayDec α μ₁ μ₂ (C + E) = C := by
  classical
  let S := finIic (n := n) μ₁ ×ˢ finIic (n := n) μ₂
  let tildeC := alg1ColDec α S (C + E)
  have hrows := (mem_evalRothCode_product_iff α hμ₁ hμ₂ C).mp hC
  have hham : ∀ i₁ : Fin n, hammingNorm ((tildeC - C) i₁) ≤ n - (n + μ₂ + 2) / 2 := by
    refine hammingWeight_row_alg1ColDec_sub_le α S ((n + μ₂ + 2) / 2) hC ?_
    simpa [S, maxProj1_finIic_prod hμ₁ μ₂] using hE
  have harith : n - (n + μ₂ + 2) / 2 = (n - (μ₂ + 1)) / 2 := by omega
  rw [alg2TwoWayDec_eq_alg1RowDec_comp_alg1ColDec α hμ₁ hμ₂]
  ext i₁ i₂
  have hrank : vecRankWeight F (tildeC i₁ - C i₁) ≤ (n - (μ₂ + 1)) / 2 := by
    have h1 := vecRankWeight_le_hammingNorm (F := F) ((tildeC - C) i₁)
    have h2 := (hham i₁).trans_eq harith
    change vecRankWeight F ((tildeC - C) i₁) ≤ _
    exact h1.trans h2
  have hsum : tildeC i₁ = C i₁ + (tildeC i₁ - C i₁) := by abel
  have hdec : gabDec (tildeC i₁) (μ₂ + 1) α = C i₁ := by
    rw [hsum]
    exact gabDec_add_eq (hrows.1 i₁) hrank
  simp only [alg1RowDec_apply, maxProj2_finIic_prod μ₁ hμ₂]
  exact congr_fun hdec i₂

/-- **Theorem 4.2 (`\label{thm:twowayscriterion}`, min-max `sInf` form of Equation (7))**:
if $E$ satisfies Equation (7) in `sInf` min-max form, Algorithm 2 on $C + E$ returns $C$. -/
theorem alg2TwoWayDec_eq_of_sInf_le {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    {C E : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂))
    (hE : sInf {m : ℕ | ∃ J : Finset (Fin n),
        J.card = (n + μ₂ + 2) / 2 ∧
          J.sup (fun i₂ ↦ vecRankWeight F (fun i₁ ↦ E i₁ i₂)) = m} ≤ (n - μ₁ - 1) / 2) :
    alg2TwoWayDec α μ₁ μ₂ (C + E) = C := by
  have hκ : (n + μ₂ + 2) / 2 ≤ n := by omega
  rw [min_sup_vecRankWeight_col_le_iff _ _ hκ] at hE
  exact alg2TwoWayDec_eq_of_exists_col_subset α hμ₁ hμ₂ hC hE

end AlgorithmTwo

/-! ### Correctable Error Sets and Counting Lower Bounds (Equations (8) and (9)) -/

section CorrectableErrorsAndCounting

private lemma vecRankWeight_matrixToVecEquiv {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n : ℕ} (α : Module.Basis (Fin n) F L) (M : Matrix (Fin n) (Fin n) F) :
    vecRankWeight F (matrixToVecEquiv α M) = M.rank := by
  have hmap :
      (Submodule.span F (Set.range (matrixToVecEquiv α M))).map α.equivFun.toLinearMap =
        Submodule.span F (Set.range Mᵀ.col) := by
    rw [Submodule.map_span]
    refine congr_arg (Submodule.span F) ?_
    ext v
    simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      ext j
      change Mᵀ j i = α.equivFun (α.equivFun.symm (M i)) j
      rw [α.equivFun.apply_symm_apply, Matrix.transpose_apply]
    · rintro ⟨i, rfl⟩
      refine ⟨matrixToVecEquiv α M i, ⟨i, rfl⟩, ?_⟩
      ext j
      change α.equivFun (α.equivFun.symm (M i)) j = Mᵀ j i
      rw [α.equivFun.apply_symm_apply, Matrix.transpose_apply]
  have hfin : Module.finrank F (Submodule.span F (Set.range (matrixToVecEquiv α M))) =
      Module.finrank F (Submodule.span F (Set.range Mᵀ.col)) := by
    rw [← hmap]
    exact (α.equivFun.submoduleMap
      (Submodule.span F (Set.range (matrixToVecEquiv α M)))).finrank_eq
  rw [vecRankWeight_def, hfin, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose]

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- The set $\mathcal{E}_1$ of errors corrected by Algorithm 1 on
$\mathcal{C}_\alpha(\llbracket 0, \mu_1 \rrbracket \times \llbracket 0, \mu_2 \rrbracket)$
(Subsection 4.1, line 1029). -/
def correctableErrsAlg1 {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ) :
    Set (Matrix (Fin n) (Fin n) L) :=
  {E : Matrix (Fin n) (Fin n) L |
    ∀ C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂),
      alg1ColDec α (finIic μ₁ ×ˢ finIic μ₂) (C + E) = C}

/-- Unfolding definition of `correctableErrsAlg1`. -/
theorem correctableErrsAlg1_def {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (μ₁ μ₂ : ℕ) :
    correctableErrsAlg1 α μ₁ μ₂ =
      {E : Matrix (Fin n) (Fin n) L |
        ∀ C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂),
          alg1ColDec α (finIic μ₁ ×ˢ finIic μ₂) (C + E) = C} := (rfl)

@[simp, grind =] lemma mem_correctableErrsAlg1 {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ) (E : Matrix (Fin n) (Fin n) L) :
    E ∈ correctableErrsAlg1 α μ₁ μ₂ ↔
      ∀ C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂),
        alg1ColDec α (finIic μ₁ ×ˢ finIic μ₂) (C + E) = C := (Iff.rfl)

/-- The set $\mathcal{E}_2$ of errors corrected by Algorithm 2 on
$\mathcal{C}_\alpha(\llbracket 0, \mu_1 \rrbracket \times \llbracket 0, \mu_2 \rrbracket)$
(Subsection 4.1, line 1030). -/
def correctableErrsAlg2 {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ) :
    Set (Matrix (Fin n) (Fin n) L) :=
  {E : Matrix (Fin n) (Fin n) L |
    ∀ C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂),
      alg2TwoWayDec α μ₁ μ₂ (C + E) = C}

/-- Unfolding definition of `correctableErrsAlg2`. -/
theorem correctableErrsAlg2_def {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (μ₁ μ₂ : ℕ) :
    correctableErrsAlg2 α μ₁ μ₂ =
      {E : Matrix (Fin n) (Fin n) L |
        ∀ C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂),
          alg2TwoWayDec α μ₁ μ₂ (C + E) = C} := (rfl)

@[simp, grind =] lemma mem_correctableErrsAlg2 {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ) (E : Matrix (Fin n) (Fin n) L) :
    E ∈ correctableErrsAlg2 α μ₁ μ₂ ↔
      ∀ C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂),
        alg2TwoWayDec α μ₁ μ₂ (C + E) = C := (Iff.rfl)

/-- Every error corrected by Algorithm 1 is also corrected by Algorithm 2:
$\mathcal{E}_1 \subseteq \mathcal{E}_2$ (Subsection 4.1, line 1034). -/
theorem correctableErrsAlg1_subset_correctableErrsAlg2 {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ) :
    correctableErrsAlg1 α μ₁ μ₂ ⊆ correctableErrsAlg2 α μ₁ μ₂ := by
  intro E hE C hC
  have hcol := hE C hC
  have hfirst : (Matrix.of fun i₁ i₂ ↦
      gabDec (fun r ↦ (C + E) r i₂) (μ₁ + 1) α i₁) = C := by
    rcases lt_or_ge μ₁ n with hμ₁ | hnμ₁
    · simpa [alg1ColDec_def, maxProj1_finIic_prod hμ₁ μ₂] using hcol
    · have hmax : maxProj1 (finIic (n := n) μ₁ ×ˢ finIic (n := n) μ₂) < n := maxProj1_lt _
      have h1 : ∀ r, gabDec r (maxProj1 (finIic (n := n) μ₁ ×ˢ finIic (n := n) μ₂) + 1) α =
          gabDec r (μ₁ + 1) α := fun r ↦ by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmax) with heq | hlt
        · rw [← Nat.succ_eq_add_one, heq, gabDec_eq_self_of_le le_rfl,
            gabDec_eq_self_of_le (by omega)]
        · have hmem : ((⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n), (0 : Fin n)) ∈
              finIic μ₁ ×ˢ finIic μ₂ :=
            Finset.mem_product.mpr
              ⟨(mem_finIic μ₁ _).mpr (by omega), (mem_finIic μ₂ _).mpr (Nat.zero_le μ₂)⟩
          have hle := fst_le_maxProj1 hmem
          dsimp only at hle
          omega
      ext i₁ i₂
      have hcol_ij := congr_fun (congr_fun hcol i₁) i₂
      simpa [alg1ColDec_apply, h1] using hcol_ij
  rw [alg2TwoWayDec_def]
  dsimp only
  rw [hfirst]
  ext i₁ i₂
  dsimp only [Matrix.of_apply]
  rcases lt_or_ge μ₂ n with hμ₂ | hnμ₂
  · have hrow : C i₁ ∈ gabidulinCode F (μ₂ + 1) α := by
      simpa [maxProj2_finIic_prod μ₁ hμ₂] using
        row_mem_gabidulinCode_of_mem_evalRothCode α (finIic μ₁ ×ˢ finIic μ₂) hC i₁
    simpa using congr_fun (gabDec_eq_self hrow) i₂
  · rw [gabDec_eq_self_of_le (by omega)]

/-- Exact Landsberg rank count for vectors in $L^n$ of $\mathbb{F}_q$-rank weight $r$:
$|\{u \in L^n \mid \mathrm{rank}_F(u) = r\}| = \mathfrak{n}(\mathbb{F}_q^{n \times n}, r)$. -/
theorem natCard_vecRankWeight_eq {n : ℕ} (α : Module.Basis (Fin n) F L) (r : ℕ) :
    Nat.card {u : Fin n → L // vecRankWeight F u = r} =
      Matrix.rankCount (Fintype.card F) n n r := by
  let e : {M : Matrix (Fin n) (Fin n) F // M.rank = r} ≃
      {u : Fin n → L // vecRankWeight F u = r} :=
    { toFun := fun M ↦ ⟨matrixToVecEquiv α M.1, (vecRankWeight_matrixToVecEquiv α M.1).trans M.2⟩
      invFun := fun u ↦ ⟨(matrixToVecEquiv α).symm u.1, by
        rw [← vecRankWeight_matrixToVecEquiv α, (matrixToVecEquiv α).apply_symm_apply, u.2]⟩
      left_inv := fun M ↦ Subtype.ext ((matrixToVecEquiv α).symm_apply_apply M.1)
      right_inv := fun u ↦ Subtype.ext ((matrixToVecEquiv α).apply_symm_apply u.1) }
  rw [← Nat.card_congr e, Matrix.natCard_fin_rank_eq]

private lemma card_filter_vecRankWeight_le {n : ℕ} [Fintype L]
    (α : Module.Basis (Fin n) F L) (θ : ℕ) :
    (Finset.univ.filter fun u : Fin n → L ↦ vecRankWeight F u ≤ θ).card =
      ∑ r ∈ Finset.range (θ + 1), Matrix.rankCount (Fintype.card F) n n r := by
  classical
  have hpart :
      (Finset.univ.filter fun u : Fin n → L ↦ vecRankWeight F u ≤ θ).card =
        ∑ r ∈ Finset.range (θ + 1),
          ((Finset.univ.filter fun u : Fin n → L ↦ vecRankWeight F u ≤ θ).filter
            fun u ↦ vecRankWeight F u = r).card := by
    refine Finset.card_eq_sum_card_fiberwise
      (f := fun u : Fin n → L ↦ vecRankWeight F u) fun u hu ↦ ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hu
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact hu.2
  rw [hpart]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ θ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfilt :
      (Finset.univ.filter fun u : Fin n → L ↦ vecRankWeight F u ≤ θ).filter
          (fun u ↦ vecRankWeight F u = r) =
        Finset.univ.filter (fun u : Fin n → L ↦ vecRankWeight F u = r) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hrle, h⟩⟩
  rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_vecRankWeight_eq α r]

/-- **Equation (8)**: Lower bound on the cardinality of the
set $\mathcal{E}_1$ of errors corrected by Algorithm 1:
$$|\mathcal{E}_1| \ge \left(\sum_{r=0}^{\lfloor (n - \mu_1 - 1)/2 \rfloor}
\mathfrak{n}(\mathbb{F}_q^{n \times n}, r)\right)^n.$$ -/
theorem card_correctableErrsAlg1_ge {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ : ℕ} (hμ₁ : μ₁ < n) (μ₂ : ℕ) :
    (∑ r ∈ Finset.range ((n - μ₁ - 1) / 2 + 1), Matrix.rankCount (Fintype.card F) n n r) ^ n ≤
      Nat.card (correctableErrsAlg1 α μ₁ μ₂) := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have : Finite L := Module.finite_of_finite F
  let _ : Fintype L := Fintype.ofFinite L
  let θ := (n - μ₁ - 1) / 2
  let GoodVec : Type _ := {u : Fin n → L // vecRankWeight F u ≤ θ}
  let ι : (Fin n → GoodVec) → correctableErrsAlg1 α μ₁ μ₂ := fun f ↦
    ⟨Matrix.of fun i₁ i₂ ↦ (f i₂).1 i₁, fun C hC ↦
      alg1ColDec_eq_of_max_vecRankWeight_le_product α hμ₁ hC fun i₂ ↦ (f i₂).2⟩
  have hinj : Function.Injective ι := by
    intro f g hfg
    ext i₂ i₁
    exact congr_fun (congr_fun (congrArg Subtype.val hfg) i₁) i₂
  have hle := Nat.card_le_card_of_injective ι hinj
  have hcard : Nat.card (Fin n → GoodVec) =
      (∑ r ∈ Finset.range (θ + 1), Matrix.rankCount (Fintype.card F) n n r) ^ n := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_subtype, card_filter_vecRankWeight_le α θ]
  exact hcard ▸ hle

/-- **Equation (9)**: Lower bound on the cardinality of the
set $\mathcal{E}_2$ of errors corrected by Algorithm 2:
$$|\mathcal{E}_2| \ge \sum_{k=\lceil (n+\mu_2+1)/2 \rceil}^n \binom{n}{k}
S_1^k (q^{n^2} - S_1)^{n - k},$$
where $S_1 = \sum_{r=0}^{\lfloor (n-\mu_1-1)/2 \rfloor} \mathfrak{n}(\mathbb{F}_q^{n \times n},
r)$. -/
theorem card_correctableErrsAlg2_ge {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n) :
    let S₁ := ∑ r ∈ Finset.range ((n - μ₁ - 1) / 2 + 1), Matrix.rankCount (Fintype.card F) n n r
    (∑ k ∈ Finset.Icc ((n + μ₂ + 2) / 2) n,
        n.choose k * S₁ ^ k * (Fintype.card F ^ (n ^ 2) - S₁) ^ (n - k)) ≤
      Nat.card (correctableErrsAlg2 α μ₁ μ₂) := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have : Finite L := Module.finite_of_finite F
  let _ : Fintype L := Fintype.ofFinite L
  let θ := (n - μ₁ - 1) / 2
  let κ := (n + μ₂ + 2) / 2
  let S₁ := ∑ r ∈ Finset.range (θ + 1), Matrix.rankCount (Fintype.card F) n n r
  let goodCols : Matrix (Fin n) (Fin n) L → Finset (Fin n) := fun E ↦
    Finset.univ.filter fun i₂ : Fin n ↦ vecRankWeight F (fun i₁ ↦ E i₁ i₂) ≤ θ
  let target : Finset (Matrix (Fin n) (Fin n) L) :=
    Finset.univ.filter fun E ↦ κ ≤ (goodCols E).card
  have hS₁_eq : S₁ = (Finset.univ.filter fun u : Fin n → L ↦ vecRankWeight F u ≤ θ).card :=
    (card_filter_vecRankWeight_le α θ).symm
  have hcardL : Fintype.card L = Fintype.card F ^ n := by
    have h := Module.card_eq_pow_finrank (K := F) (V := L)
    have hfin : Module.finrank F L = n := by
      rw [Module.finrank_eq_card_basis α, Fintype.card_fin]
    simpa [hfin] using h
  have hcardVec : Fintype.card (Fin n → L) = Fintype.card F ^ (n ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardL, ← pow_mul, sq]
  have hcompl_card :
      (Finset.univ.filter fun u : Fin n → L ↦ ¬ vecRankWeight F u ≤ θ).card =
        Fintype.card F ^ (n ^ 2) - S₁ := by
    have hsum := Finset.card_filter_add_card_filter_not
      (fun u : Fin n → L ↦ vecRankWeight F u ≤ θ) (s := Finset.univ)
    rw [Finset.card_univ, hcardVec, ← hS₁_eq] at hsum
    omega
  have htarget_card :
      target.card = ∑ k ∈ Finset.Icc κ n,
        n.choose k * S₁ ^ k * (Fintype.card F ^ (n ^ 2) - S₁) ^ (n - k) := by
    have hpart_k :
        target.card = ∑ k ∈ Finset.Icc κ n,
          (target.filter fun E ↦ (goodCols E).card = k).card := by
      refine Finset.card_eq_sum_card_fiberwise
        (f := fun E ↦ (goodCols E).card) fun E hE ↦ ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hE
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨hE.2, ?_⟩
      simpa using (Finset.card_le_univ (goodCols E))
    rw [hpart_k]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hfilt_k :
        target.filter (fun E ↦ (goodCols E).card = k) =
          Finset.univ.filter (fun E ↦ (goodCols E).card = k) := by
      ext E
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, target]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_Icc.mp hk).1, h⟩⟩
    rw [hfilt_k]
    have hpart_J :
        (Finset.univ.filter fun E : Matrix (Fin n) (Fin n) L ↦ (goodCols E).card = k).card =
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ((Finset.univ.filter fun E : Matrix (Fin n) (Fin n) L ↦
              (goodCols E).card = k).filter fun E ↦ goodCols E = J).card := by
      refine Finset.card_eq_sum_card_fiberwise (f := goodCols) fun E hE ↦ ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hE
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hE.2⟩)
    rw [hpart_J]
    have hterm :
        ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((Finset.univ.filter fun E : Matrix (Fin n) (Fin n) L ↦
              (goodCols E).card = k).filter fun E ↦ goodCols E = J).card =
            S₁ ^ k * (Fintype.card F ^ (n ^ 2) - S₁) ^ (n - k) := by
      intro J hJ
      have hJcard : J.card = k := (Finset.mem_powersetCard.mp hJ).2
      have hfiltJ :
          (Finset.univ.filter fun E : Matrix (Fin n) (Fin n) L ↦
              (goodCols E).card = k).filter (fun E ↦ goodCols E = J) =
            Finset.univ.filter (fun E ↦ goodCols E = J) := by
        ext E
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hJcard, h⟩⟩
      rw [hfiltJ]
      let GoodU := {u : Fin n → L // vecRankWeight F u ≤ θ}
      let BadU := {u : Fin n → L // ¬ vecRankWeight F u ≤ θ}
      let φ : {E : Matrix (Fin n) (Fin n) L // goodCols E = J} ≃
          ((i₂ : J) → GoodU) × ((i₂ : (Finset.univ \ J : Finset (Fin n))) → BadU) :=
        { toFun := fun E ↦
            (fun i₂ ↦ ⟨fun i₁ ↦ E.1 i₁ i₂.1, by
                have hi₂ : i₂.1 ∈ goodCols E.1 := by rw [E.2]; exact i₂.2
                exact (Finset.mem_filter.mp hi₂).2⟩,
             fun i₂ ↦ ⟨fun i₁ ↦ E.1 i₁ i₂.1, by
                have hi₂ : i₂.1 ∉ goodCols E.1 := by
                  rw [E.2]
                  exact (Finset.mem_sdiff.mp i₂.2).2
                simpa [goodCols] using hi₂⟩)
          invFun := fun p ↦
            ⟨Matrix.of fun i₁ i₂ ↦
                if h : i₂ ∈ J then (p.1 ⟨i₂, h⟩).1 i₁
                else (p.2 ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1 i₁,
              by
                ext i₂
                simp only [goodCols, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases h : i₂ ∈ J
                · simp only [h, iff_true]
                  simpa [h] using (p.1 ⟨i₂, h⟩).2
                · simp only [h, iff_false]
                  simpa [h] using (p.2 ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).2⟩
          left_inv := fun E ↦ Subtype.ext <| by
            ext i₁ i₂
            by_cases h : i₂ ∈ J <;> simp
          right_inv := fun p ↦ Prod.ext
            (funext fun i₂ ↦ Subtype.ext <| funext fun i₁ ↦ by simp [i₂.2])
            (funext fun i₂ ↦ Subtype.ext <| funext fun i₁ ↦ by
              have hnot : i₂.1 ∉ J := (Finset.mem_sdiff.mp i₂.2).2
              simp [hnot]) }
      rw [← Fintype.card_subtype, Fintype.card_congr φ, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hJcard,
        Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin,
        Fintype.card_subtype, Fintype.card_subtype, ← hS₁_eq, hcompl_card, hJcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_assoc]
  let ι : target → correctableErrsAlg2 α μ₁ μ₂ := fun E ↦
    ⟨E.1, fun C hC ↦ by
      have hcard_ge : κ ≤ (goodCols E.1).card := (Finset.mem_filter.mp E.2).2
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hcard_ge
      refine alg2TwoWayDec_eq_of_exists_col_subset α hμ₁ hμ₂ hC ⟨J, hJcard, fun i₂ hi₂ ↦ ?_⟩
      exact (Finset.mem_filter.mp (hJsub hi₂)).2⟩
  have hinj : Function.Injective ι :=
    fun E₁ E₂ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(correctableErrsAlg2 α μ₁ μ₂) → _) h)
  have hle := Nat.card_le_card_of_injective ι hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, htarget_card] at hle
  exact hle

end CorrectableErrorsAndCounting

/-! ### Example 4.3 and Remark 4.4 -/

section Example45AndRemark46

/-- The first $5 \times 5$ error matrix $E_1$ of Example 4.3. -/
def ex4_5_E1 {L : Type*} [Zero L] (α : Fin 5 → L) : Matrix (Fin 5) (Fin 5) L :=
  Matrix.of fun i₁ i₂ : Fin 5 ↦ match i₂.val with
    | 0 => α 0 | 1 => α 1 | 2 => if i₁.val = 0 then α 2 else 0
    | 3 => if i₁.val = 0 then α 3 else 0 | _ => α 4

/-- Unfolding definition of `ex4_5_E1`. -/
theorem ex4_5_E1_def {L : Type*} [Zero L] (α : Fin 5 → L) :
    ex4_5_E1 α = Matrix.of fun i₁ i₂ : Fin 5 ↦ match i₂.val with
      | 0 => α 0 | 1 => α 1 | 2 => if i₁.val = 0 then α 2 else 0
      | 3 => if i₁.val = 0 then α 3 else 0 | _ => α 4 := (rfl)

@[simp] lemma ex4_5_E1_apply {L : Type*} [Zero L] (α : Fin 5 → L) (i₁ i₂ : Fin 5) :
    ex4_5_E1 α i₁ i₂ = match i₂.val with
      | 0 => α 0 | 1 => α 1 | 2 => if i₁.val = 0 then α 2 else 0
      | 3 => if i₁.val = 0 then α 3 else 0 | _ => α 4 := (rfl)

/-- The second $5 \times 5$ error matrix $E_2$ of Example 4.3. -/
def ex4_5_E2 {L : Type*} [Zero L] (α : Fin 5 → L) : Matrix (Fin 5) (Fin 5) L :=
  Matrix.of fun i₁ i₂ : Fin 5 ↦ match i₂.val with
    | 0 => α 0 | 1 => α 1 | 2 => if i₁.val = 0 then α 2 else 0
    | 3 => if i₁.val = 0 then α 3 else 0 | _ => α ⟨4 - i₁.val, by omega⟩

/-- Unfolding definition of `ex4_5_E2`. -/
theorem ex4_5_E2_def {L : Type*} [Zero L] (α : Fin 5 → L) :
    ex4_5_E2 α = Matrix.of fun i₁ i₂ : Fin 5 ↦ match i₂.val with
      | 0 => α 0 | 1 => α 1 | 2 => if i₁.val = 0 then α 2 else 0
      | 3 => if i₁.val = 0 then α 3 else 0 | _ => α ⟨4 - i₁.val, by omega⟩ := (rfl)

@[simp] lemma ex4_5_E2_apply {L : Type*} [Zero L] (α : Fin 5 → L) (i₁ i₂ : Fin 5) :
    ex4_5_E2 α i₁ i₂ = match i₂.val with
      | 0 => α 0 | 1 => α 1 | 2 => if i₁.val = 0 then α 2 else 0
      | 3 => if i₁.val = 0 then α 3 else 0 | _ => α ⟨4 - i₁.val, by omega⟩ := (rfl)

private lemma vecRankWeight_le_one_of_subset_span_singleton {F L : Type*} [Field F] [Field L]
    [Algebra F L] {n : ℕ} (w : Fin n → L) (x : L) (hx : ∀ i : Fin n, w i = x ∨ w i = 0) :
    vecRankWeight F w ≤ 1 := by
  have hsub : Submodule.span F (Set.range w) ≤ Submodule.span F (({x} : Finset L) : Set L) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases hx i with h | h
    · rw [h]; exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self x))
    · rw [h]; exact Submodule.zero_mem _
  have _ : Module.Finite F (Submodule.span F (({x} : Finset L) : Set L)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Finset.finite_toSet _))
  rw [vecRankWeight_def]
  exact (Submodule.finrank_mono hsub).trans
    ((finrank_span_finset_le_card ({x} : Finset L)).trans_eq (Finset.card_singleton x))

/-- In Example 4.3, every column of $E_1$ has rank weight at most $1$. -/
theorem vecRankWeight_col_ex4_5_E1_le_one {F L : Type*} [Field F] [Field L] [Algebra F L]
    (α : Fin 5 → L) (i₂ : Fin 5) :
    vecRankWeight F (fun i₁ ↦ ex4_5_E1 α i₁ i₂) ≤ 1 := by
  fin_cases i₂
  · exact vecRankWeight_le_one_of_subset_span_singleton _ (α 0) fun _ ↦ Or.inl rfl
  · exact vecRankWeight_le_one_of_subset_span_singleton _ (α 1) fun _ ↦ Or.inl rfl
  · exact vecRankWeight_le_one_of_subset_span_singleton _ (α 2) fun i₁ ↦ by fin_cases i₁ <;> simp
  · exact vecRankWeight_le_one_of_subset_span_singleton _ (α 3) fun i₁ ↦ by fin_cases i₁ <;> simp
  · exact vecRankWeight_le_one_of_subset_span_singleton _ (α 4) fun _ ↦ Or.inl rfl

/-- **Example 4.3**: $E_1 \in \mathcal{E}_1$ for $n = 5$, $q = 3$,
$\mu_1 = \mu_2 = 2$. -/
theorem ex4_5_E1_mem_correctableErrsAlg1 {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (α : Module.Basis (Fin 5) (ZMod 3) L) :
    ex4_5_E1 (α : Fin 5 → L) ∈ correctableErrsAlg1 α 2 2 := fun C hC ↦
  alg1ColDec_eq_of_max_vecRankWeight_le_product α (by decide : 2 < 5) hC
    fun i₂ ↦ vecRankWeight_col_ex4_5_E1_le_one (α : Fin 5 → L) i₂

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

/-- In Example 4.3, columns $0, 1, 2, 3$ of $E_2$ have $\mathbb{F}_3$-rank weight at most $1$,
while column $4$ has $\mathbb{F}_3$-rank weight $5$. -/
theorem ex4_5_E2_col_ranks {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (α : Module.Basis (Fin 5) (ZMod 3) L) :
    (∀ i₂ ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
        vecRankWeight (ZMod 3) (fun i₁ ↦ ex4_5_E2 (α : Fin 5 → L) i₁ i₂) ≤ 1) ∧
      vecRankWeight (ZMod 3) (fun i₁ ↦ ex4_5_E2 (α : Fin 5 → L) i₁ 4) = 5 := by
  constructor
  · intro i₂ hi₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi₂
    rcases hi₂ with rfl | rfl | rfl | rfl
    · exact vecRankWeight_le_one_of_subset_span_singleton _ (α 0) fun _ ↦ Or.inl rfl
    · exact vecRankWeight_le_one_of_subset_span_singleton _ (α 1) fun _ ↦ Or.inl rfl
    · exact vecRankWeight_le_one_of_subset_span_singleton _ (α 2) fun i₁ ↦ by fin_cases i₁ <;> simp
    · exact vecRankWeight_le_one_of_subset_span_singleton _ (α 3) fun i₁ ↦ by fin_cases i₁ <;> simp
  · simpa using vecRankWeight_eq_card_basis_image α (fun i₁ ↦ ex4_5_E2 (α : Fin 5 → L) i₁ 4)
      Finset.univ (fun i₁ ↦ Or.inr ⟨⟨4 - i₁.val, by omega⟩, Finset.mem_univ _, by simp⟩)
      (fun j _ ↦ ⟨⟨4 - j.val, by omega⟩, by fin_cases j <;> simp⟩)

/-- **Example 4.3**: $E_2 \notin \mathcal{E}_1$ for $n = 5$, $q = 3$,
$\mu_1 = \mu_2 = 2$ (witnessed by $M = 0 \in \mathcal{C}_\alpha(\llbracket 0, 2 \rrbracket^2)$,
whose column $4$ has error rank $5 > 1$). -/
theorem ex4_5_E2_not_mem_correctableErrsAlg1 {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (α : Module.Basis (Fin 5) (ZMod 3) L) :
    ex4_5_E2 (α : Fin 5 → L) ∉ correctableErrsAlg1 α 2 2 := by
  intro hmem
  have hdec := hmem 0 (evalRothCode α _).zero_mem
  rw [zero_add] at hdec
  have hcol4 : gabDec (fun i₁ ↦ ex4_5_E2 (α : Fin 5 → L) i₁ 4) (2 + 1) α = 0 := by
    have hmax := maxProj1_finIic_prod (n := 5) (by decide : 2 < 5) 2
    ext i₁
    simpa [alg1ColDec_apply, hmax] using congr_fun (congr_fun hdec i₁) 4
  rw [gabDec_eq_zero_iff] at hcol4
  have hrank5 := (ex4_5_E2_col_ranks α).2
  omega

/-- **Example 4.3**: $E_2 \in \mathcal{E}_2$ for $n = 5$, $q = 3$,
$\mu_1 = \mu_2 = 2$. -/
theorem ex4_5_E2_mem_correctableErrsAlg2 {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (α : Module.Basis (Fin 5) (ZMod 3) L) :
    ex4_5_E2 (α : Fin 5 → L) ∈ correctableErrsAlg2 α 2 2 := fun C hC ↦
  alg2TwoWayDec_eq_of_exists_col_subset α (by decide : 2 < 5) (by decide : 2 < 5) hC
    ⟨{0, 1, 2, 3}, by decide, (ex4_5_E2_col_ranks α).1⟩

/-- Non-vacuity witness for Example 4.3: $\mathbb{F}_{3^5}$ exists as a degree-$5$ field extension
of $\mathbb{F}_3 = \mathrm{ZMod}\ 3$ with an $\mathbb{F}_3$-basis of length $5$. -/
theorem exists_field_ex4_5 :
    ∃ (L : Type) (_ : Field L) (_ : Algebra (ZMod 3) L),
      Nonempty (Module.Basis (Fin 5) (ZMod 3) L) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨GaloisField 3 5, inferInstance, inferInstance,
    ⟨Module.finBasisOfFinrankEq (ZMod 3) (GaloisField 3 5) (GaloisField.finrank 3 (by decide))⟩⟩

/-- Row-first variant of Algorithm 2 (Remark 4.4): decodes rows first at dimension $\mu_2 + 1$,
then columns at dimension $\mu_1 + 1$. -/
noncomputable def alg2RowFirstDec {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {n : ℕ} (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ)
    (R : Matrix (Fin n) (Fin n) L) : Matrix (Fin n) (Fin n) L :=
  let tildeC : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun i₁ i₂ ↦ gabDec (R i₁) (μ₂ + 1) α i₂
  Matrix.of fun i₁ i₂ ↦ gabDec (fun r ↦ tildeC r i₂) (μ₁ + 1) α i₁

/-- Unfolding definition of `alg2RowFirstDec`. -/
theorem alg2RowFirstDec_def {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {n : ℕ} (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ)
    (R : Matrix (Fin n) (Fin n) L) :
    alg2RowFirstDec α μ₁ μ₂ R =
      let tildeC : Matrix (Fin n) (Fin n) L :=
        Matrix.of fun i₁ i₂ ↦ gabDec (R i₁) (μ₂ + 1) α i₂
      Matrix.of fun i₁ i₂ ↦ gabDec (fun r ↦ tildeC r i₂) (μ₁ + 1) α i₁ := (rfl)

@[simp] lemma alg2RowFirstDec_apply {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {n : ℕ} (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ)
    (R : Matrix (Fin n) (Fin n) L) (i₁ i₂ : Fin n) :
    alg2RowFirstDec α μ₁ μ₂ R i₁ i₂ =
      gabDec (fun r ↦ gabDec (R r) (μ₂ + 1) α i₂) (μ₁ + 1) α i₁ := (rfl)

/-- The set of errors corrected by the row-first variant of Algorithm 2 on
$\mathcal{C}_\alpha(\llbracket 0, \mu_1 \rrbracket \times \llbracket 0, \mu_2 \rrbracket)$. -/
def correctableErrsAlg2RowFirst {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ) :
    Set (Matrix (Fin n) (Fin n) L) :=
  {E : Matrix (Fin n) (Fin n) L |
    ∀ C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂), alg2RowFirstDec α μ₁ μ₂ (C + E) = C}

@[simp, grind =] lemma mem_correctableErrsAlg2RowFirst {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) (μ₁ μ₂ : ℕ)
    (E : Matrix (Fin n) (Fin n) L) :
    E ∈ correctableErrsAlg2RowFirst α μ₁ μ₂ ↔
      ∀ C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂),
        alg2RowFirstDec α μ₁ μ₂ (C + E) = C := (Iff.rfl)

/-- Exact $\mathbb{F}_3$-rank weight of row $0$ of $E_2$ is $5$. -/
theorem ex4_5_E2_row0_rank_eq {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (α : Module.Basis (Fin 5) (ZMod 3) L) :
    vecRankWeight (ZMod 3) (ex4_5_E2 (α : Fin 5 → L) 0) = 5 := by
  simpa using vecRankWeight_eq_card_basis_image α (ex4_5_E2 (α : Fin 5 → L) 0) Finset.univ
    (fun i₂ ↦ Or.inr ⟨i₂, Finset.mem_univ _, by fin_cases i₂ <;> simp⟩)
    (fun j _ ↦ ⟨j, by fin_cases j <;> simp⟩)

/-- Exact $\mathbb{F}_3$-rank weight of row $1$ of $E_2$ is $3$. -/
theorem ex4_5_E2_row1_rank_eq {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (α : Module.Basis (Fin 5) (ZMod 3) L) :
    vecRankWeight (ZMod 3) (ex4_5_E2 (α : Fin 5 → L) 1) = 3 := by
  simpa using vecRankWeight_eq_card_basis_image α (ex4_5_E2 (α : Fin 5 → L) 1) {0, 1, 3}
    (fun i₂ ↦ by fin_cases i₂ <;> simp)
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨4, by simp⟩)

/-- Exact $\mathbb{F}_3$-rank weight of row $2$ of $E_2$ is $3$. -/
theorem ex4_5_E2_row2_rank_eq {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (α : Module.Basis (Fin 5) (ZMod 3) L) :
    vecRankWeight (ZMod 3) (ex4_5_E2 (α : Fin 5 → L) 2) = 3 := by
  simpa using vecRankWeight_eq_card_basis_image α (ex4_5_E2 (α : Fin 5 → L) 2) {0, 1, 2}
    (fun i₂ ↦ by fin_cases i₂ <;> simp)
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨4, by simp⟩)

/-- Exact $\mathbb{F}_3$-rank weight of row $3$ (1-indexed row $4$) of $E_2$ is $2$ (refuting the
claim in Remark 4.4 that every row of $E_2$ has rank at least $3$). -/
theorem ex4_5_E2_row3_rank_eq {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (α : Module.Basis (Fin 5) (ZMod 3) L) :
    vecRankWeight (ZMod 3) (ex4_5_E2 (α : Fin 5 → L) 3) = 2 := by
  simpa using vecRankWeight_eq_card_basis_image α (ex4_5_E2 (α : Fin 5 → L) 3) {0, 1}
    (fun i₂ ↦ by fin_cases i₂ <;> simp)
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩)

/-- Exact $\mathbb{F}_3$-rank weight of row $4$ (1-indexed row $5$) of $E_2$ is $2$ (refuting the
claim in Remark 4.4 that every row of $E_2$ has rank at least $3$). -/
theorem ex4_5_E2_row4_rank_eq {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (α : Module.Basis (Fin 5) (ZMod 3) L) :
    vecRankWeight (ZMod 3) (ex4_5_E2 (α : Fin 5 → L) 4) = 2 := by
  simpa using vecRankWeight_eq_card_basis_image α (ex4_5_E2 (α : Fin 5 → L) 4) {0, 1}
    (fun i₂ ↦ by fin_cases i₂ <;> simp)
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩)

/-- Every row of $E_2$ has $\mathbb{F}_3$-rank weight at least $2 > 1 = \lfloor (5-2-1)/2 \rfloor$,
so for $M = 0$ no row decodes to $0$ in the first pass of row-first decoding. -/
theorem ex4_5_E2_row_rank_ge_two {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (α : Module.Basis (Fin 5) (ZMod 3) L) (i₁ : Fin 5) :
    2 ≤ vecRankWeight (ZMod 3) (ex4_5_E2 (α : Fin 5 → L) i₁) ∧
      gabDec (ex4_5_E2 (α : Fin 5 → L) i₁) 3 α ≠ 0 := by
  have hge : 2 ≤ vecRankWeight (ZMod 3) (ex4_5_E2 (α : Fin 5 → L) i₁) := by
    fin_cases i₁
    · exact (ex4_5_E2_row0_rank_eq α).symm ▸ by decide
    · exact (ex4_5_E2_row1_rank_eq α).symm ▸ by decide
    · exact (ex4_5_E2_row2_rank_eq α).symm ▸ by decide
    · exact (ex4_5_E2_row3_rank_eq α).symm ▸ by decide
    · exact (ex4_5_E2_row4_rank_eq α).symm ▸ by decide
  exact ⟨hge, by rw [ne_eq, gabDec_eq_zero_iff]; omega⟩

private lemma zmod3_charP {L : Type*} [Field L] [Algebra (ZMod 3) L] : CharP L 3 :=
  ⟨fun n ↦ by
    rw [← map_natCast (algebraMap (ZMod 3) L) n,
      map_eq_zero_iff (algebraMap (ZMod 3) L) (RingHom.injective _), ZMod.natCast_eq_zero_iff]⟩

private lemma x5_sub_x_add_one_natDegree :
    (Polynomial.X ^ 5 - Polynomial.X + 1 : Polynomial (ZMod 3)).natDegree = 5 := by
  have hlt : (-Polynomial.X + (1 : Polynomial (ZMod 3))).natDegree <
      (Polynomial.X ^ 5 : Polynomial (ZMod 3)).natDegree := by
    have h1 : (-Polynomial.X + (1 : Polynomial (ZMod 3))).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    rw [Polynomial.natDegree_X_pow]; omega
  rw [show (Polynomial.X ^ 5 - Polynomial.X + 1 : Polynomial (ZMod 3)) =
      Polynomial.X ^ 5 + (-Polynomial.X + 1) from by ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private lemma irreducibility_x5_sub_x_add_one :
    Irreducible (Polynomial.X ^ 5 - Polynomial.X + 1 : Polynomial (ZMod 3)) := by
  let p : Polynomial (ZMod 3) := Polynomial.X ^ 5 - Polynomial.X + 1
  have hp_deg : p.natDegree = 5 := x5_sub_x_add_one_natDegree
  have hp_ne : p ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hp_deg; omega
  have hp_no_root : ∀ x : ZMod 3, p.eval x ≠ 0 := fun x ↦ by
    simp only [p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    fin_cases x <;> decide
  have hp_no_lin :
      ∀ a b : ZMod 3, a ≠ 0 → ¬ (Polynomial.C a * Polynomial.X + Polynomial.C b ∣ p) := by
    rintro a b ha ⟨q, hq⟩
    have hroot : p.eval (-b / a) = 0 := by
      simp only [hq, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      have hz : a * (-b / a) + b = 0 := by field_simp [ha]; ring
      rw [hz, zero_mul]
    exact hp_no_root (-b / a) hroot
  have hp_no_quad : ∀ a b : ZMod 3,
      ¬ (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b ∣ p) := by
    rintro a b hdiv
    let g : Polynomial (ZMod 3) := Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b
    have hg_deg : g.natDegree = 2 := by
      have hlt : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree <
          (Polynomial.X ^ 2 : Polynomial (ZMod 3)).natDegree := by
        have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans
            (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
        rw [Polynomial.natDegree_X_pow]; omega
      rw [show g = Polynomial.X ^ 2 + (Polynomial.C a * Polynomial.X + Polynomial.C b) from by ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    let q0 : Polynomial (ZMod 3) :=
      Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 +
        Polynomial.C (a ^ 2 - b) * Polynomial.X + Polynomial.C (2 * a * b - a ^ 3)
    let r1 : ZMod 3 := -1 - b * (a ^ 2 - b) - a * (2 * a * b - a ^ 3)
    let r0 : ZMod 3 := 1 - b * (2 * a * b - a ^ 3)
    have hrem : p - g * q0 = Polynomial.C r1 * Polynomial.X + Polynomial.C r0 := by
      simp only [p, g, q0, r1, r0, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
      ring
    have hdivr : g ∣ Polynomial.C r1 * Polynomial.X + Polynomial.C r0 :=
      hrem ▸ dvd_sub hdiv (dvd_mul_right g q0)
    have hzero : Polynomial.C r1 * Polynomial.X + Polynomial.C r0 = 0 := by
      by_contra hne
      have hr_deg : (Polynomial.C r1 * Polynomial.X + Polynomial.C r0).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
      have hle := Polynomial.natDegree_le_of_dvd hdivr hne
      omega
    have hr1 : r1 = 0 := by
      simpa [Polynomial.coeff_X] using congrArg (fun f : Polynomial (ZMod 3) ↦ f.coeff 1) hzero
    have hr0 : r0 = 0 := by
      simpa [Polynomial.coeff_X] using congrArg (fun f : Polynomial (ZMod 3) ↦ f.coeff 0) hzero
    fin_cases a <;> fin_cases b <;> revert hr1 hr0 <;> decide
  refine ⟨fun hunit ↦ by rw [Polynomial.natDegree_eq_zero_of_isUnit hunit] at hp_deg; omega, ?_⟩
  intro r s hrs
  have hrs' : p = r * s := hrs
  by_contra hnot
  rw [not_or] at hnot
  have hr_ne : r ≠ 0 := fun h ↦ hp_ne (by simpa [h] using hrs')
  have hs_ne : s ≠ 0 := fun h ↦ hp_ne (by simpa [h] using hrs')
  have hr_pos : 0 < r.natDegree := Nat.pos_of_ne_zero fun h ↦ hnot.1 <|
    Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hr_ne, h]; rfl)
  have hs_pos : 0 < s.natDegree := Nat.pos_of_ne_zero fun h ↦ hnot.2 <|
    Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hs_ne, h]; rfl)
  have hdeg : r.natDegree + s.natDegree = 5 := by
    have h := (congrArg Polynomial.natDegree hrs').symm
    rwa [hp_deg, Polynomial.natDegree_mul hr_ne hs_ne] at h
  have hdiv_le2 :
      ∀ f : Polynomial (ZMod 3), f ∣ p → 0 < f.natDegree → f.natDegree ≤ 2 → False := by
    intro f hfp hfpos hf2
    interval_cases hfdeg : f.natDegree
    · have hf_exp : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow f, hfdeg]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, mul_one, pow_one]
        ring
      have hc1 : f.coeff 1 ≠ 0 := fun h ↦ by
        have hlc : f.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, hfdeg, h]
        rw [Polynomial.leadingCoeff_eq_zero.mp hlc, Polynomial.natDegree_zero] at hfdeg; omega
      exact hp_no_lin (f.coeff 1) (f.coeff 0) hc1 (hf_exp ▸ hfp)
    · have hc2 : f.coeff 2 ≠ 0 := fun h ↦ by
        have hlc : f.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, hfdeg, h]
        rw [Polynomial.leadingCoeff_eq_zero.mp hlc, Polynomial.natDegree_zero] at hfdeg; omega
      let inv2 : ZMod 3 := (f.coeff 2)⁻¹
      have hmon : (Polynomial.C inv2 * f) ∣ p := dvd_trans
        ⟨Polynomial.C (f.coeff 2), by
          rw [mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc2, map_one, one_mul]⟩ hfp
      have hf_exp : Polynomial.C inv2 * f = Polynomial.X ^ 2 +
          Polynomial.C (inv2 * f.coeff 1) * Polynomial.X + Polynomial.C (inv2 * f.coeff 0) := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow f, hfdeg]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, mul_one, pow_one, mul_add, ← mul_assoc, ← map_mul, inv2,
          inv_mul_cancel₀ hc2, map_one, one_mul]
        ring
      exact hp_no_quad _ _ (hf_exp ▸ hmon)
  rcases show r.natDegree ≤ 2 ∨ s.natDegree ≤ 2 by omega with h | h
  · exact hdiv_le2 r ⟨s, hrs'⟩ hr_pos h
  · exact hdiv_le2 s ⟨r, by rw [hrs', mul_comm]⟩ hs_pos h

/-- **Remark 4.4 (Decoding order asymmetry)**: There exists a degree-$5$ field extension
$L / \mathbb{F}_3$, an $\mathbb{F}_3$-basis $\alpha$ of $L$, and an error matrix
$E \in L^{5 \times 5}$ (with every row having $\mathbb{F}_3$-rank at least $3$ and columns
$0, 1, 2, 3$ having $\mathbb{F}_3$-rank $1$) such that $E \in \mathcal{E}_2$ (column-first
Algorithm 2 succeeds) while $E \notin \mathcal{E}_2^{\mathrm{row\text{-}first}}$ (row-first
Algorithm 2 fails). -/
theorem exists_ex4_6_asymmetry :
    ∃ (L : Type) (_ : Field L) (_ : Algebra (ZMod 3) L) (α : Module.Basis (Fin 5) (ZMod 3) L)
      (E : Matrix (Fin 5) (Fin 5) L),
      (∀ i₁ : Fin 5, 3 ≤ vecRankWeight (ZMod 3) (E i₁)) ∧
        E ∈ correctableErrsAlg2 (n := 5) α 2 2 ∧
        E ∉ correctableErrsAlg2RowFirst (n := 5) α 2 2 := by
  let p : Polynomial (ZMod 3) := Polynomial.X ^ 5 - Polynomial.X + 1
  have hp_irr : Irreducible p := irreducibility_x5_sub_x_add_one
  have : Fact (Irreducible p) := ⟨hp_irr⟩
  let L := AdjoinRoot p
  let b : L := AdjoinRoot.root p
  have : CharP L 3 := zmod3_charP
  have h3 : (3 : L) = 0 := CharP.cast_eq_zero L 3
  have hb5 : b ^ 5 = b - 1 := by
    have hroot : b ^ 5 - b + 1 = 0 := by simpa [b, p] using AdjoinRoot.eval₂_root p
    linear_combination hroot
  have hb6 : b ^ 6 = b ^ 2 - b := by linear_combination b * hb5
  have hb7 : b ^ 7 = b ^ 3 - b ^ 2 := by linear_combination b ^ 2 * hb5
  have hb8 : b ^ 8 = b ^ 4 - b ^ 3 := by linear_combination b ^ 3 * hb5
  have hb9 : b ^ 9 = b - 1 - b ^ 4 := by linear_combination b ^ 4 * hb5 + hb5
  have hb12 : b ^ 12 = b ^ 2 + b ^ 3 + b ^ 4 := by
    have h12 : b ^ 12 = b ^ 9 * b ^ 3 := by ring
    rw [h12, hb9]; linear_combination -hb7 - h3 * b ^ 3
  let hpb := AdjoinRoot.powerBasis hp_irr.ne_zero
  have hdim : hpb.dim = 5 := by
    rw [AdjoinRoot.powerBasis_dim]; exact x5_sub_x_add_one_natDegree
  let α : Module.Basis (Fin 5) (ZMod 3) L := hpb.basis.reindex (finCongr hdim)
  have : Module.Finite (ZMod 3) L := Module.Finite.of_basis α
  have hα : ∀ j : Fin 5, α j = b ^ j.val := fun j ↦ by
    rw [Module.Basis.reindex_apply, hpb.basis_eq_pow]; rfl
  have hα0 : α 0 = 1 := by simpa using hα 0
  have hα1 : α 1 = b := by simpa using hα 1
  have hα2 : α 2 = b ^ 2 := by simpa using hα 2
  have hα3 : α 3 = b ^ 3 := by rw [hα 3]; rfl
  have hα4 : α 4 = b ^ 4 := by rw [hα 4]; rfl
  let v0 : L := 2 * b ^ 2 + 2 * b ^ 3 + b ^ 4
  let v1 : L := 2 * b ^ 2 + b ^ 3
  let v2 : L := 1 + 2 * b ^ 2 + 2 * b ^ 4
  let c1 : Fin 5 → L := gabidulinEncodeLinearMap (F := ZMod 3) 3 α ![v0, v1, v2]
  have hc1_mem : c1 ∈ gabidulinCode (ZMod 3) 3 α := LinearMap.mem_range_self _ _
  have hc1_at : ∀ j : Fin 5, c1 j = v0 * α j + v1 * α j ^ 3 + v2 * α j ^ 9 := fun j ↦ by
    simp only [c1, gabidulinEncodeLinearMap_apply, evalLinearized_apply, Fin.sum_univ_three,
      ZMod.card, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl,
      show ((2 : Fin 3) : ℕ) = 2 from rfl]
    norm_num [pow_one]
  have hc1_0 : c1 0 = 1 := by
    rw [hc1_at 0, hα0]; dsimp [v0, v1, v2]; linear_combination (b ^ 4 + b ^ 3 + 2 * b ^ 2) * h3
  have hc1_1 : c1 1 = b := by
    rw [hc1_at 1, hα1, hb9]; dsimp [v0, v1, v2]; ring_nf; rw [hb8, hb6, hb5]
    linear_combination (-b ^ 4 + 2 * b ^ 3 - b ^ 2 + 2 * b - 2) * h3
  have hc1_2 : c1 2 = 1 + b + 2 * b ^ 3 + 2 * b ^ 4 := by
    have hb18 : b ^ 18 = -b + b ^ 2 - b ^ 3 := by
      rw [show b ^ 18 = (b ^ 6) ^ 3 by ring, hb6, sub_eq_add_neg, add_pow_char,
        show (-b) ^ 3 = -(b ^ 3) by ring, show (b ^ 2) ^ 3 = b ^ 6 by ring, hb6]
      ring
    rw [hc1_at 2, hα2, show (b ^ 2) ^ 9 = b ^ 18 by ring, show (b ^ 2) ^ 3 = b ^ 6 by ring,
      hb18, hb6]
    dsimp [v0, v1, v2]; ring_nf; rw [hb7, hb6, hb5]
    linear_combination (b ^ 4 - 3 * b ^ 3 + 2 * b ^ 2 - 2 * b) * h3
  have hc1_3 : c1 3 = 0 := by
    have hb27 : b ^ 27 = -1 - b ^ 2 - b ^ 4 := by
      rw [show b ^ 27 = (b ^ 9) ^ 3 by ring, hb9, sub_eq_add_neg, sub_eq_add_neg, add_pow_char,
        add_pow_char, show (-1 : L) ^ 3 = -1 by ring, show (-b ^ 4) ^ 3 = -(b ^ 12) by ring, hb12]
      ring
    rw [hc1_at 3, hα3, show (b ^ 3) ^ 9 = b ^ 27 by ring, show (b ^ 3) ^ 3 = b ^ 9 by ring,
      hb27, hb9]
    dsimp [v0, v1, v2]; ring_nf; rw [hb8, hb6, hb5]
    linear_combination (-2 * b ^ 4 + b ^ 3 - 3 * b ^ 2 + 2 * b - 1) * h3
  let u : L := 1 + b + 2 * b ^ 3 + 2 * b ^ 4
  let y : L := c1 4
  have hy_eq : y = 2 * b + b ^ 2 + 2 * b ^ 3 + 2 * b ^ 4 := by
    have hb36 : b ^ 36 = -1 + 2 * b ^ 2 + b ^ 3 := by
      rw [show b ^ 36 = (b ^ 12) ^ 3 by ring, hb12, add_pow_char, add_pow_char,
        show (b ^ 2) ^ 3 = b ^ 6 by ring, show (b ^ 3) ^ 3 = b ^ 9 by ring,
        show (b ^ 4) ^ 3 = b ^ 12 by ring, hb6, hb9, hb12]
      ring
    change c1 4 = _
    rw [hc1_at 4, hα4, show (b ^ 4) ^ 9 = b ^ 36 by ring, show (b ^ 4) ^ 3 = b ^ 12 by ring,
      hb36, hb12]
    dsimp [v0, v1, v2]; ring_nf; rw [hb8, hb7, hb6, hb5]
    linear_combination (b ^ 4 + b ^ 3 + b ^ 2 - 2 * b - 2) * h3
  let rowAlt : Fin 5 → L := ![1, b, 0, 0, y]
  let E : Matrix (Fin 5) (Fin 5) L :=
    Matrix.of fun i₁ i₂ ↦ if i₁ = 0 then α i₂ else rowAlt i₂
  have hrowAlt_li : LinearIndependent (ZMod 3) ![1, b, y] := by
    rw [Fintype.linearIndependent_iff]
    intro d hd i
    have hsum : d 0 • α 0 + d 1 • α 1 +
        d 2 • ((2 : ZMod 3) • α 1 + α 2 + (2 : ZMod 3) • α 3 + (2 : ZMod 3) • α 4) = 0 := by
      have hd0 : d 0 • (1 : L) + d 1 • b + d 2 • y = 0 := by simpa [Fin.sum_univ_three] using hd
      rw [← hd0, hα0, hα1, hα2, hα3, hα4, hy_eq]
      simp only [Algebra.smul_def, map_ofNat]
    have hcoeff : ∀ k : Fin 5, α.repr (d 0 • α 0 + d 1 • α 1 +
        d 2 • ((2 : ZMod 3) • α 1 + α 2 + (2 : ZMod 3) • α 3 +
          (2 : ZMod 3) • α 4)) k = 0 := fun k ↦ by rw [hsum, map_zero]; rfl
    have h2 : d 2 = 0 := by simpa using hcoeff 2
    have h0 : d 0 = 0 := by simpa [h2] using hcoeff 0
    have h1 : d 1 = 0 := by simpa [h0, h2] using hcoeff 1
    fin_cases i <;> assumption
  have hrowAlt_rank : vecRankWeight (ZMod 3) rowAlt = 3 := by
    have hspan : Submodule.span (ZMod 3) (Set.range rowAlt) =
        Submodule.span (ZMod 3) (Set.range ![1, b, y]) := by
      apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩ <;> fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨4, rfl⟩
    rw [vecRankWeight_def, hspan, finrank_span_eq_card hrowAlt_li, Fintype.card_fin]
  have hrow0_rank : vecRankWeight (ZMod 3) (E 0) = 5 := by
    rw [show E 0 = α from funext fun j ↦ by simp [E], vecRankWeight_def, α.span_eq,
      finrank_top, Module.finrank_eq_card_basis α, Fintype.card_fin]
  have hrows_ge3 : ∀ i₁ : Fin 5, 3 ≤ vecRankWeight (ZMod 3) (E i₁) := fun i₁ ↦ by
    rcases eq_or_ne i₁ 0 with rfl | hi₁
    · rw [hrow0_rank]; decide
    · rw [show E i₁ = rowAlt from funext fun j ↦ by simp [E, hi₁], hrowAlt_rank]
  have hE_alg2 : E ∈ correctableErrsAlg2 (n := 5) α 2 2 := fun C hC ↦ by
    refine alg2TwoWayDec_eq_of_exists_col_subset α (by decide : 2 < 5) (by decide : 2 < 5) hC
      ⟨{0, 1, 2, 3}, by decide, fun i₂ hi₂ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi₂
    rcases hi₂ with rfl | rfl | rfl | rfl
    · exact vecRankWeight_le_one_of_subset_span_singleton _ 1 fun i₁ ↦ by
        fin_cases i₁ <;> simp [E, rowAlt, hα0]
    · exact vecRankWeight_le_one_of_subset_span_singleton _ b fun i₁ ↦ by
        fin_cases i₁ <;> simp [E, rowAlt, hα1]
    · exact vecRankWeight_le_one_of_subset_span_singleton _ (b ^ 2) fun i₁ ↦ by
        fin_cases i₁ <;> simp [E, rowAlt, hα2]
    · exact vecRankWeight_le_one_of_subset_span_singleton _ (b ^ 3) fun i₁ ↦ by
        fin_cases i₁ <;> simp [E, rowAlt, hα3]
  have hE_not_rowFirst : E ∉ correctableErrsAlg2RowFirst (n := 5) α 2 2 := by
    intro hmem
    have hdec := hmem 0 (evalRothCode α _).zero_mem
    rw [zero_add] at hdec
    have hc0_mem : (α : Fin 5 → L) ∈ gabidulinCode (ZMod 3) 3 α :=
      (mem_gabidulinCode 3 α (α : Fin 5 → L)).mpr
        ⟨![1, 0, 0], fun j ↦ by simp [evalLinearized_apply, Fin.sum_univ_three]⟩
    have hrow0_dec : gabDec (E 0) 3 α = α := by
      rw [show E 0 = α from funext fun j ↦ by simp [E]]
      exact gabDec_eq_self hc0_mem
    let err1 : Fin 5 → L := ![0, 0, -u, 0, 0]
    have herr1_rank : vecRankWeight (ZMod 3) err1 ≤ 1 :=
      vecRankWeight_le_one_of_subset_span_singleton err1 (-u) fun i ↦ by fin_cases i <;> simp [err1]
    have hrow1_eq : E 1 = c1 + err1 := by
      ext j
      fin_cases j <;> simp [E, rowAlt, err1, u, hc1_0, hc1_1, hc1_2, hc1_3, y]
    have hrow1_dec : gabDec (E 1) 3 α = c1 := by
      rw [hrow1_eq]; exact gabDec_add_eq hc1_mem herr1_rank
    have hcol2_zero : gabDec (fun r ↦ gabDec (E r) 3 α 2) 3 α = 0 := by
      ext i₁; simpa [alg2RowFirstDec_apply] using congr_fun (congr_fun hdec i₁) 2
    rw [gabDec_eq_zero_iff] at hcol2_zero
    have hcol2_li : LinearIndependent (ZMod 3) ![b ^ 2, u] := by
      rw [Fintype.linearIndependent_iff]
      intro d hd i
      have hsum : d 0 • α 2 +
          d 1 • (α 0 + α 1 + (2 : ZMod 3) • α 3 + (2 : ZMod 3) • α 4) = 0 := by
        have hd0 : d 0 • (b ^ 2) + d 1 • u = 0 := by simpa [Fin.sum_univ_two] using hd
        rw [← hd0, hα0, hα1, hα2, hα3, hα4]
        simp only [u, Algebra.smul_def, map_ofNat]
      have hcoeff : ∀ k : Fin 5, α.repr (d 0 • α 2 +
          d 1 • (α 0 + α 1 + (2 : ZMod 3) • α 3 + (2 : ZMod 3) • α 4)) k = 0 := fun k ↦ by
        rw [hsum, map_zero]; rfl
      have h1 : d 1 = 0 := by simpa using hcoeff 0
      have h0d : d 0 = 0 := by simpa [h1] using hcoeff 2
      fin_cases i <;> assumption
    have hcol2_ge2 : 2 ≤ vecRankWeight (ZMod 3) (fun r ↦ gabDec (E r) 3 α 2) := by
      have hsub : Submodule.span (ZMod 3) (Set.range ![b ^ 2, u]) ≤
          Submodule.span (ZMod 3) (Set.range fun r ↦ gabDec (E r) 3 α 2) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span
            ⟨0, by change gabDec (E 0) 3 α 2 = b ^ 2; rw [hrow0_dec, hα2]⟩
        · exact Submodule.subset_span
            ⟨1, by change gabDec (E 1) 3 α 2 = u; rw [hrow1_dec]; exact hc1_2⟩
      have hfin := Submodule.finrank_mono hsub
      rw [finrank_span_eq_card hcol2_li, Fintype.card_fin] at hfin
      exact hfin
    omega
  exact ⟨L, inferInstance, inferInstance, α, E, hrows_ge3, hE_alg2, hE_not_rowFirst⟩

end Example45AndRemark46

end Papers.arxiv_2604_16105
