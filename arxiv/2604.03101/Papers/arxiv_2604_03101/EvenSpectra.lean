module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather, "Spectral Properties of
   Zero-Divisor Graphs of Truncated Polynomial Rings", arXiv:2604.03101,
   https://arxiv.org/abs/2604.03101v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather,
"Spectral Properties of Zero-Divisor Graphs of Truncated Polynomial Rings",
arXiv:2604.03101 (v1), https://arxiv.org/abs/2604.03101v1.
Original paper copyright (c) 2026 Bilal Ahmad Rather, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2604_03101/README.md.
-/

public import Papers.arxiv_2604_03101.EvenStructure
public import Papers.arxiv_2604_03101.TruncatedSpectra

/-!
# Even-Exponent Spectra of Zero-Divisor Graphs of Truncated Polynomial Rings

This module specializes the unified spectral decomposition (`TruncatedSpectra`) and even-exponent
structure (`EvenStructure`) to the zero-divisor graph $\Gamma(R)$ of
$R = \mathbb{Z}_p[X] / \langle X^{2b} \rangle$ (`TruncatedPoly p (2 * b)`) for every prime $p$ and
$b \ge 1$, under standard Lean axioms:

1. **Quotient matrices, $2 \times 2$ block decomposition, and $A_\alpha$-spectrum**:
   explicit four-case entrywise formulas for $Q$ (`TruncatedPoly.adjQuotientMatrix p (2 * b)`) and
   $B(\alpha)$ (`TruncatedPoly.convexAdjQuotientMatrix p (2 * b) α`), the $(b - 1) + b$ block
   decomposition along `TruncatedPoly.evenBlockEquiv`, the total zero-sum multiplicity sum
   $p^{2b-1} - 2b$, and the explicit $A_\alpha$-characteristic polynomial and spectrum.
2. **Adjacency and signless Laplacian spectra**:
   closed-form lower and upper multiplicity sums $p^{2b-1} - p^b - (b - 1)$ and $p^b - 1 - b$,
   quotient root counts, and the explicit adjacency and signless Laplacian spectra.
3. **Laplacian spectrum and integrality**:
   explicit Laplacian quotient entries, characteristic polynomial and roots, full closed-form
   Laplacian spectrum, Laplacian integrality for all $b \in \mathbb{N}$, and the $b = 1$ base case.
4. **Worked $(p, b) = (2, 3)$ benchmark**:
   explicit $A_\alpha$-spectrum, five-root quotient count, and Laplacian spectrum for
   $\Gamma(\mathbb{Z}_2[X] / \langle X^6 \rangle)$.

## Main declarations

* **Even-exponent quotient matrices and block decomposition** (`TruncatedPoly` namespace):
  `stratumSize_even`, `stratumDeg_even`, `adjQuotientMatrix_even_apply`,
  `convexAdjQuotientMatrix_even_apply`, `convexAdjQuotientMatrix_even_apply_lower_lower`,
  `convexAdjQuotientMatrix_even_apply_lower_upper`,
  `convexAdjQuotientMatrix_even_apply_upper_lower`,
  `convexAdjQuotientMatrix_even_apply_upper_upper`, `evenBlockEquiv`, `evenBlockEquiv_def`,
  `evenBlockEquiv_inl`, `evenBlockEquiv_inr`, `reindex_convexAdjQuotientMatrix_even_fromBlocks`,
  `convexAdjQuotientMatrix_even_block21_row_zero`, `lapQuotientMatrix_even_apply`,
  `charpoly_lapQuotientMatrix_even`, `roots_charpoly_lapQuotientMatrix_even`.
* **Even-exponent spectra and benchmarks** (`Papers.arxiv_2604_03101` namespace):
  `sum_zeroSumMult_even`, `convexAdjCharpoly_zeroDivisorGraph_even`,
  `card_roots_charpoly_convexAdjQuotientMatrix_even`, `convexAdjSpectrum_zeroDivisorGraph_even`,
  `sum_lowerZeroSumMult_even`, `sum_upperZeroSumMult_even`,
  `card_roots_charpoly_adjQuotientMatrix_even`, `spectrumMultiset_zeroDivisorGraph_even`,
  `spectrumMultiset_zeroDivisorGraph_even_closed`,
  `card_roots_charpoly_signlessLapQuotientMatrix_even`, `signlessLapSpectrum_zeroDivisorGraph_even`,
  `charpoly_lapMatrix_zeroDivisorGraph_even`, `lapSpectrum_zeroDivisorGraph_even`,
  `isLaplacianIntegral_zeroDivisorGraph_even`, `lapSpectrum_zeroDivisorGraph_even_one`,
  `card_roots_charpoly_convexAdjQuotientMatrix_two_six`,
  `convexAdjSpectrum_zeroDivisorGraph_two_six`, `lapSpectrum_zeroDivisorGraph_two_six`.

## Source correspondence

`Adjacency_spectra_of_zero_div_graphs_genral_case.tex`
(`arXiv:2604.03101v1`):
* `\label{spectra thm even}` (Section 1), `\label{cor:adj-Q-even}` (Section 2),
  `\label{L integral even}` (Section 3), and the worked $(p, b) = (2, 3)$ example (Section 4).

## Formalization Notes

* In the proof of `\label{spectra thm even}` (`arXiv:2604.03101v1`), the display of the
  $b \times (b - 1)$ lower-left block $B^{(21)}$ omits its all-zero top row corresponding to
  stratum $i = b$ (where $i + j \le 2b - 1 < 2b$ for all $1 \le j \le b - 1$, as reflected in the
  entrywise formula of `\label{spectra thm even}` and the worked $(p, b) = (2, 3)$ matrix);
  formalized in `TruncatedPoly.reindex_convexAdjQuotientMatrix_even_fromBlocks` and
  `TruncatedPoly.convexAdjQuotientMatrix_even_block21_row_zero`.
-/

public section

open Matrix
open scoped Polynomial

namespace Papers.arxiv_2604_03101

/-! ### Private Reindexing and Summation Helpers -/

@[to_additive]
private lemma prod_fin_eq_prod_Icc {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∏ i : Fin m, f (i.1 + 1)) = ∏ i ∈ Finset.Icc 1 m, f i :=
  Finset.prod_bij (fun (i : Fin m) _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i.1, i.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun k hk ↦ ⟨⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_Icc] at hk; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

@[to_additive]
private lemma prod_fin_ne_eq_prod_Icc_erase {M : Type*} [CommMonoid M] (m k : ℕ) (f : ℕ → M) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 + 1 ≠ k), f (i.1 + 1)) =
      ∏ i ∈ (Finset.Icc 1 m).erase k, f i :=
  Finset.prod_bij (fun (i : Fin m) _ ↦ i.1 + 1)
    (fun i hi ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_filter.mp hi).2, Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i.1, i.2⟩⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun j hj ↦ by
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      exact ⟨⟨j - 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma disjoint_Icc_even (b : ℕ) :
    Disjoint (Finset.Icc 1 (b - 1)) (Finset.Icc b (2 * b - 1)) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega

private lemma union_Icc_even {b : ℕ} (hb : 1 ≤ b) :
    Finset.Icc 1 (b - 1) ∪ Finset.Icc b (2 * b - 1) = Finset.Icc 1 (2 * b - 1) := by
  ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega

private lemma sum_sub_one_add_card {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ i ∈ s, 1 ≤ f i) :
    (∑ i ∈ s, (f i - 1)) + s.card = ∑ i ∈ s, f i := by
  rw [show s.card = ∑ _i ∈ s, 1 by simp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hf i hi)

private lemma one_le_evenStratumFormula {p b : ℕ} [Fact p.Prime] (i : ℕ) :
    1 ≤ (p - 1) * p ^ (2 * b - 1 - i) :=
  mul_pos (Nat.sub_pos_of_lt (Fact.out : p.Prime).two_le) (pow_pos (Fact.out : p.Prime).pos _)

private lemma sum_evenStratumFormula_lower {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (∑ i ∈ Finset.Icc 1 (b - 1), (p - 1) * p ^ (2 * b - 1 - i)) = p ^ (2 * b - 1) - p ^ b := by
  have hcard := TruncatedPoly.card_evenLowerSet (p := p) hb
  rw [TruncatedPoly.evenLowerSet_def,
    Finset.card_biUnion (fun _ _ _ _ hij ↦ TruncatedPoly.disjoint_minDegStratum_of_ne hij)] at hcard
  rw [← hcard]
  exact Finset.sum_congr rfl fun i hi ↦
    (TruncatedPoly.card_minDegStratum_even hb (Finset.mem_Icc.mp hi).1
      (by have := (Finset.mem_Icc.mp hi).2; omega)).symm

private lemma sum_evenStratumFormula_upper {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (∑ i ∈ Finset.Icc b (2 * b - 1), (p - 1) * p ^ (2 * b - 1 - i)) = p ^ b - 1 := by
  have hcard := TruncatedPoly.card_evenUpperSet (p := p) hb
  rw [TruncatedPoly.evenUpperSet_def,
    Finset.card_biUnion (fun _ _ _ _ hij ↦ TruncatedPoly.disjoint_minDegStratum_of_ne hij)] at hcard
  rw [← hcard]
  exact Finset.sum_congr rfl fun i hi ↦
    (TruncatedPoly.card_minDegStratum_even hb (by have := (Finset.mem_Icc.mp hi).1; omega)
      (Finset.mem_Icc.mp hi).2).symm

private lemma sum_replicate_eq_replicate_sum_nat {α : Type*} (s : Finset ℕ) (m : ℕ → ℕ) (a : α) :
    (∑ i ∈ s, Multiset.replicate (m i) a) = Multiset.replicate (∑ i ∈ s, m i) a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hxt ih => rw [Finset.sum_cons, Finset.sum_cons, ih, Multiset.replicate_add]

/-! ### 1. Even-Exponent Quotient Matrices, Block Decomposition, and $A_\alpha$-Spectrum -/

namespace TruncatedPoly

/-- Even-exponent stratum size $n_{i+1} = (p - 1) p^{2b - 1 - (i + 1)}$ for
`i : Fin (2 * b - 1)`. -/
theorem stratumSize_even (p b : ℕ) (i : Fin (2 * b - 1)) :
    stratumSize p (2 * b) i = (p - 1) * p ^ (2 * b - 1 - (i.1 + 1)) := by
  rw [stratumSize_def, show 2 * b - 2 - i.1 = 2 * b - 1 - (i.1 + 1) by omega]

/-- Even-exponent stratum degree $d_{i+1}$ for `i : Fin (2 * b - 1)`: $p^{i+1} - 1$ for
$1 \le i + 1 \le b - 1$ and $p^{i+1} - 2$ for $b \le i + 1 \le 2b - 1$. -/
theorem stratumDeg_even (p b : ℕ) (i : Fin (2 * b - 1)) :
    stratumDeg p (2 * b) i =
      if i.1 + 1 ≤ b - 1 then p ^ (i.1 + 1) - 1 else p ^ (i.1 + 1) - 2 := by
  rw [stratumDeg_def]
  simp only [show 2 * (i.1 + 1) < 2 * b ↔ i.1 + 1 ≤ b - 1 by have := i.2; omega]

/-- Four-case entrywise characterization of the adjacency quotient matrix
`adjQuotientMatrix p (2 * b)` with respect to the minimal-degree strata $V_1, \dots, V_{2b - 1}$. -/
theorem adjQuotientMatrix_even_apply (p b : ℕ) (i j : Fin (2 * b - 1)) :
    adjQuotientMatrix p (2 * b) i j =
      if i = j then
        if i.1 + 1 ≤ b - 1 then 0 else ((stratumSize p (2 * b) i - 1 : ℕ) : ℝ)
      else
        if 2 * b ≤ (i.1 + 1) + (j.1 + 1) then (stratumSize p (2 * b) j : ℝ) else 0 := by
  rw [adjQuotientMatrix_apply]
  simp only [show 2 * (i.1 + 1) < 2 * b ↔ i.1 + 1 ≤ b - 1 by have := i.2; omega]

/-- Four-case entrywise characterization of the Nikiforov quotient matrix
`convexAdjQuotientMatrix p (2 * b) α` for `TruncatedPoly p (2 * b)`. -/
theorem convexAdjQuotientMatrix_even_apply (p b : ℕ) (α : ℝ) (i j : Fin (2 * b - 1)) :
    convexAdjQuotientMatrix p (2 * b) α i j =
      if i = j then
        if i.1 + 1 ≤ b - 1 then α * (stratumDeg p (2 * b) i : ℝ)
        else α * (stratumDeg p (2 * b) i : ℝ) +
          (1 - α) * ((stratumSize p (2 * b) i - 1 : ℕ) : ℝ)
      else
        if 2 * b ≤ (i.1 + 1) + (j.1 + 1) then (1 - α) * (stratumSize p (2 * b) j : ℝ)
        else 0 := by
  rw [convexAdjQuotientMatrix_apply, degQuotientMatrix_apply, adjQuotientMatrix_even_apply]
  split_ifs <;> ring

/-- Entrywise evaluation of `convexAdjQuotientMatrix p (2 * b) α` in the top-left
$(b - 1) \times (b - 1)$ block $B^{(11)}$ (`i.1 + 1 ≤ b - 1`, `j.1 + 1 ≤ b - 1`). -/
theorem convexAdjQuotientMatrix_even_apply_lower_lower {p b : ℕ} [Fact p.Prime] (α : ℝ)
    {i j : Fin (2 * b - 1)} (hi : i.1 + 1 ≤ b - 1) (hj : j.1 + 1 ≤ b - 1) :
    convexAdjQuotientMatrix p (2 * b) α i j =
      if i = j then α * ((p : ℝ) ^ (i.1 + 1) - 1) else 0 := by
  rw [convexAdjQuotientMatrix_even_apply, cast_stratumDeg]
  simp [hi, show 2 * (i.1 + 1) < 2 * b by have := i.2; omega,
    show ¬ (2 * b ≤ (i.1 + 1) + (j.1 + 1)) by omega]

/-- Entrywise evaluation of `convexAdjQuotientMatrix p (2 * b) α` in the top-right
$(b - 1) \times b$ block $B^{(12)}$ (`i.1 + 1 ≤ b - 1`, `b ≤ j.1 + 1`). -/
theorem convexAdjQuotientMatrix_even_apply_lower_upper {p b : ℕ} (α : ℝ)
    {i j : Fin (2 * b - 1)} (hi : i.1 + 1 ≤ b - 1) (hj : b ≤ j.1 + 1) :
    convexAdjQuotientMatrix p (2 * b) α i j =
      if 2 * b ≤ (i.1 + 1) + (j.1 + 1) then (1 - α) * (stratumSize p (2 * b) j : ℝ)
      else 0 := by
  rw [convexAdjQuotientMatrix_even_apply]
  simp [show i ≠ j from fun h ↦ by subst h; omega]

/-- Entrywise evaluation of `convexAdjQuotientMatrix p (2 * b) α` in the bottom-left
$b \times (b - 1)$ block $B^{(21)}$ (`b ≤ i.1 + 1`, `j.1 + 1 ≤ b - 1`). -/
theorem convexAdjQuotientMatrix_even_apply_upper_lower {p b : ℕ} (α : ℝ)
    {i j : Fin (2 * b - 1)} (hi : b ≤ i.1 + 1) (hj : j.1 + 1 ≤ b - 1) :
    convexAdjQuotientMatrix p (2 * b) α i j =
      if 2 * b ≤ (i.1 + 1) + (j.1 + 1) then (1 - α) * (stratumSize p (2 * b) j : ℝ)
      else 0 := by
  rw [convexAdjQuotientMatrix_even_apply]
  simp [show i ≠ j from fun h ↦ by subst h; omega]

/-- Entrywise evaluation of `convexAdjQuotientMatrix p (2 * b) α` in the bottom-right
$b \times b$ block $B^{(22)}$ (`b ≤ i.1 + 1`, `b ≤ j.1 + 1`). -/
theorem convexAdjQuotientMatrix_even_apply_upper_upper {p b : ℕ} [Fact p.Prime] (α : ℝ)
    {i j : Fin (2 * b - 1)} (hi : b ≤ i.1 + 1) (hj : b ≤ j.1 + 1) :
    convexAdjQuotientMatrix p (2 * b) α i j =
      if i = j then
        α * ((p : ℝ) ^ (i.1 + 1) - 2) + (1 - α) * ((stratumSize p (2 * b) i - 1 : ℕ) : ℝ)
      else (1 - α) * (stratumSize p (2 * b) j : ℝ) := by
  rw [convexAdjQuotientMatrix_even_apply, cast_stratumDeg]
  simp [show ¬ (i.1 + 1 ≤ b - 1) by omega, show ¬ (2 * (i.1 + 1) < 2 * b) by omega,
    show 2 * b ≤ (i.1 + 1) + (j.1 + 1) by omega]

/-- Canonical block-index equivalence `Fin (b - 1) ⊕ Fin b ≃ Fin (2 * b - 1)` separating the
lower independent strata $1, \dots, b - 1$ from the upper clique strata $b, \dots, 2b - 1$ for
`1 ≤ b`. -/
def evenBlockEquiv (b : ℕ) (hb : 1 ≤ b) : Fin (b - 1) ⊕ Fin b ≃ Fin (2 * b - 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Definitional unfolding of `TruncatedPoly.evenBlockEquiv`. -/
theorem evenBlockEquiv_def (b : ℕ) (hb : 1 ≤ b) :
    evenBlockEquiv b hb = finSumFinEquiv.trans (finCongr (by omega)) := by rfl

/-- Evaluation of `TruncatedPoly.evenBlockEquiv` on the lower-strata summand `Sum.inl`. -/
@[simp, grind =]
theorem evenBlockEquiv_inl (b : ℕ) (hb : 1 ≤ b) (i : Fin (b - 1)) :
    (evenBlockEquiv b hb (Sum.inl i)).1 = i.1 := by simp [evenBlockEquiv]

/-- Evaluation of `TruncatedPoly.evenBlockEquiv` on the upper-strata summand `Sum.inr`. -/
@[simp, grind =]
theorem evenBlockEquiv_inr (b : ℕ) (hb : 1 ≤ b) (i : Fin b) :
    (evenBlockEquiv b hb (Sum.inr i)).1 = b - 1 + i.1 := by simp [evenBlockEquiv]

/-- Explicit $2 \times 2$ block decomposition
$B(\alpha) = \begin{pmatrix} B^{(11)} & B^{(12)} \\ B^{(21)} & B^{(22)} \end{pmatrix}$ of
`convexAdjQuotientMatrix p (2 * b) α` into $(b - 1) \times (b - 1)$, $(b - 1) \times b$,
$b \times (b - 1)$, and $b \times b$ blocks via `evenBlockEquiv b hb`. -/
theorem reindex_convexAdjQuotientMatrix_even_fromBlocks {p b : ℕ} [Fact p.Prime]
    (hb : 1 ≤ b) (α : ℝ) :
    (convexAdjQuotientMatrix p (2 * b) α).reindex
        (evenBlockEquiv b hb).symm (evenBlockEquiv b hb).symm =
      Matrix.fromBlocks
        (Matrix.diagonal fun i : Fin (b - 1) ↦ α * ((p : ℝ) ^ (i.1 + 1) - 1))
        (Matrix.of fun (i : Fin (b - 1)) (j : Fin b) ↦
          if b - 1 ≤ i.1 + j.1 then
            (1 - α) * (((p - 1) * p ^ (b - 1 - j.1) : ℕ) : ℝ)
          else 0)
        (Matrix.of fun (i : Fin b) (j : Fin (b - 1)) ↦
          if b - 1 ≤ i.1 + j.1 then
            (1 - α) * (((p - 1) * p ^ (2 * b - 2 - j.1) : ℕ) : ℝ)
          else 0)
        (Matrix.of fun (i j : Fin b) ↦
          if i = j then
            α * ((p : ℝ) ^ (b + i.1) - 2) +
              (1 - α) * (((p - 1) * p ^ (b - 1 - i.1) - 1 : ℕ) : ℝ)
          else (1 - α) * (((p - 1) * p ^ (b - 1 - j.1) : ℕ) : ℝ)) := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      rw [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply,
        convexAdjQuotientMatrix_even_apply_lower_lower α
          (by rw [evenBlockEquiv_inl]; exact i.2) (by rw [evenBlockEquiv_inl]; exact j.2),
        evenBlockEquiv_inl]
      simp
    | inr j =>
      rw [Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
        convexAdjQuotientMatrix_even_apply_lower_upper α
          (by rw [evenBlockEquiv_inl]; exact i.2) (by rw [evenBlockEquiv_inr]; omega),
        evenBlockEquiv_inl, evenBlockEquiv_inr, stratumSize_even, evenBlockEquiv_inr,
        show 2 * b - 1 - (b - 1 + j.1 + 1) = b - 1 - j.1 by omega]
      simp only [show 2 * b ≤ (i.1 + 1) + (b - 1 + j.1 + 1) ↔ b - 1 ≤ i.1 + j.1 by omega]
  | inr i =>
    cases v with
    | inl j =>
      rw [Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
        convexAdjQuotientMatrix_even_apply_upper_lower α
          (by rw [evenBlockEquiv_inr]; omega) (by rw [evenBlockEquiv_inl]; exact j.2),
        evenBlockEquiv_inr, evenBlockEquiv_inl, stratumSize_even, evenBlockEquiv_inl,
        show 2 * b - 1 - (j.1 + 1) = 2 * b - 2 - j.1 by omega]
      simp only [show 2 * b ≤ (b - 1 + i.1 + 1) + (j.1 + 1) ↔ b - 1 ≤ i.1 + j.1 by omega]
    | inr j =>
      rw [Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        convexAdjQuotientMatrix_even_apply_upper_upper α
          (by rw [evenBlockEquiv_inr]; omega) (by rw [evenBlockEquiv_inr]; omega),
        evenBlockEquiv_inr, stratumSize_even, stratumSize_even,
        evenBlockEquiv_inr, evenBlockEquiv_inr,
        show b - 1 + i.1 + 1 = b + i.1 by omega,
        show 2 * b - 1 - (b + i.1) = b - 1 - i.1 by omega,
        show 2 * b - 1 - (b - 1 + j.1 + 1) = b - 1 - j.1 by omega]
      simp

/-- The first row of the bottom-left block $B^{(21)}$ (corresponding to stratum $i = b$) vanishes
identically across all lower-strata columns $1 \le j \le b - 1$. -/
theorem convexAdjQuotientMatrix_even_block21_row_zero {p b : ℕ} [Fact p.Prime]
    (hb : 1 ≤ b) (α : ℝ) (j : Fin (b - 1)) :
    (convexAdjQuotientMatrix p (2 * b) α).reindex
        (evenBlockEquiv b hb).symm (evenBlockEquiv b hb).symm
        (Sum.inr ⟨0, hb⟩) (Sum.inl j) = 0 := by
  rw [reindex_convexAdjQuotientMatrix_even_fromBlocks hb α, Matrix.fromBlocks_apply₂₁,
    Matrix.of_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp only; have := j.2; omega)

end TruncatedPoly

/-- Total zero-sum stratum multiplicity sum for `TruncatedPoly p (2 * b)` (`1 ≤ b`, `p` prime):
$\sum_{i=1}^{2b - 1} (n_i - 1) = p^{2b - 1} - 2b$. -/
theorem sum_zeroSumMult_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (∑ i ∈ Finset.Icc 1 (2 * b - 1), ((p - 1) * p ^ (2 * b - 1 - i) - 1)) =
      p ^ (2 * b - 1) - 2 * b := by
  have hsum := sum_sub_one_add_card (s := Finset.Icc 1 (2 * b - 1))
    (f := fun i ↦ (p - 1) * p ^ (2 * b - 1 - i)) (fun i _ ↦ one_le_evenStratumFormula i)
  have htot : (∑ i ∈ Finset.Icc 1 (2 * b - 1), (p - 1) * p ^ (2 * b - 1 - i)) =
      p ^ (2 * b - 1) - 1 := by
    rw [← union_Icc_even hb, Finset.sum_union (disjoint_Icc_even b),
      sum_evenStratumFormula_lower hb, sum_evenStratumFormula_upper hb]
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have := Nat.one_le_pow b p hp_pos
    have := Nat.pow_le_pow_right hp_pos (show b ≤ 2 * b - 1 by omega)
    omega
  rw [htot, Nat.card_Icc] at hsum; omega

/-- **Even-exponent $A_\alpha$-characteristic polynomial factorization**: for every prime `p`,
`1 ≤ b`, and `α : ℝ`, the $A_\alpha$-characteristic polynomial of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` factors into the $(2b - 1) \times (2b - 1)$
quotient factor and the explicit lower and upper stratum linear factors. -/
theorem convexAdjCharpoly_zeroDivisorGraph_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) (α : ℝ) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).convexAdjCharpoly α =
      (TruncatedPoly.convexAdjQuotientMatrix p (2 * b) α).charpoly *
        (∏ i ∈ Finset.Icc 1 (b - 1),
          (Polynomial.X - Polynomial.C (α * ((p : ℝ) ^ i - 1))) ^
            ((p - 1) * p ^ (2 * b - 1 - i) - 1)) *
        ∏ i ∈ Finset.Icc b (2 * b - 1),
          (Polynomial.X - Polynomial.C (α * ((p : ℝ) ^ i - 1) - 1)) ^
            ((p - 1) * p ^ (2 * b - 1 - i) - 1) := by
  rw [convexAdjCharpoly_zeroDivisorGraph_truncatedPoly (Nat.mul_le_mul_left 2 hb) α, mul_assoc]
  congr 1
  have hprod :
      (∏ i : Fin (2 * b - 1),
          (Polynomial.X - Polynomial.C (TruncatedPoly.zeroSumConvexAdjEig p (2 * b) α i)) ^
            (TruncatedPoly.stratumSize p (2 * b) i - 1)) =
        ∏ i ∈ Finset.Icc 1 (2 * b - 1),
          (Polynomial.X - Polynomial.C
            (if 2 * i < 2 * b then α * ((p : ℝ) ^ i - 1) else α * ((p : ℝ) ^ i - 1) - 1)) ^
            ((p - 1) * p ^ (2 * b - 1 - i) - 1) := by
    rw [← prod_fin_eq_prod_Icc]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [TruncatedPoly.zeroSumConvexAdjEig_def, TruncatedPoly.stratumSize_even]
  rw [hprod, ← union_Icc_even hb, Finset.prod_union (disjoint_Icc_even b)]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by
      rw [ite_eq_left_iff.mpr (by have := Finset.mem_Icc.mp hi; omega)]
  · exact Finset.prod_congr rfl fun i hi ↦ by
      rw [ite_eq_right_iff.mpr (by have := Finset.mem_Icc.mp hi; omega)]

/-- Counting multiplicity, `TruncatedPoly.convexAdjQuotientMatrix p (2 * b) α` has `2 * b - 1`
real eigenvalues (`1 ≤ b`, `p` prime). -/
theorem card_roots_charpoly_convexAdjQuotientMatrix_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b)
    (α : ℝ) :
    (TruncatedPoly.convexAdjQuotientMatrix p (2 * b) α).charpoly.roots.card = 2 * b - 1 :=
  card_roots_charpoly_convexAdjQuotientMatrix (Nat.mul_le_mul_left 2 hb) α

/-- **Even-exponent $A_\alpha$-spectrum multiset**: for every prime `p`, `1 ≤ b`, and `α : ℝ`, the
$A_\alpha$-spectrum of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` consists of
$\alpha(p^i - 1)$ for $1 \le i \le b - 1$ and $\alpha(p^i - 1) - 1$ for $b \le i \le 2b - 1$ (each
with multiplicity $(p - 1) p^{2b - 1 - i} - 1$), together with the $2b - 1$ eigenvalues of
`TruncatedPoly.convexAdjQuotientMatrix p (2 * b) α`. -/
theorem convexAdjSpectrum_zeroDivisorGraph_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) (α : ℝ) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).convexAdjSpectrum α =
      (∑ i ∈ Finset.Icc 1 (b - 1),
        Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - i) - 1) (α * ((p : ℝ) ^ i - 1))) +
      (∑ i ∈ Finset.Icc b (2 * b - 1),
        Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - i) - 1) (α * ((p : ℝ) ^ i - 1) - 1)) +
      (TruncatedPoly.convexAdjQuotientMatrix p (2 * b) α).charpoly.roots := by
  rw [convexAdjSpectrum_zeroDivisorGraph_truncatedPoly (Nat.mul_le_mul_left 2 hb) α, add_comm]
  congr 1
  have hsum :
      (∑ i : Fin (2 * b - 1),
          Multiset.replicate (TruncatedPoly.stratumSize p (2 * b) i - 1)
            (TruncatedPoly.zeroSumConvexAdjEig p (2 * b) α i)) =
        ∑ i ∈ Finset.Icc 1 (2 * b - 1),
          Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - i) - 1)
            (if 2 * i < 2 * b then α * ((p : ℝ) ^ i - 1) else α * ((p : ℝ) ^ i - 1) - 1) := by
    rw [← sum_fin_eq_sum_Icc]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [TruncatedPoly.zeroSumConvexAdjEig_def, TruncatedPoly.stratumSize_even]
  rw [hsum, ← union_Icc_even hb, Finset.sum_union (disjoint_Icc_even b)]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by
      rw [ite_eq_left_iff.mpr (by have := Finset.mem_Icc.mp hi; omega)]
  · exact Finset.sum_congr rfl fun i hi ↦ by
      rw [ite_eq_right_iff.mpr (by have := Finset.mem_Icc.mp hi; omega)]

/-! ### 2. Even-Exponent Adjacency and Signless Laplacian Spectra -/

/-- Closed-form lower zero-sum multiplicity sum (`1 ≤ b`, `p` prime):
$\sum_{i=1}^{b - 1} (n_i - 1) = p^{2b - 1} - p^b - (b - 1)$. -/
theorem sum_lowerZeroSumMult_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (∑ i ∈ Finset.Icc 1 (b - 1), ((p - 1) * p ^ (2 * b - 1 - i) - 1)) =
      p ^ (2 * b - 1) - p ^ b - (b - 1) := by
  have hsum := sum_sub_one_add_card (s := Finset.Icc 1 (b - 1))
    (f := fun i ↦ (p - 1) * p ^ (2 * b - 1 - i)) (fun i _ ↦ one_le_evenStratumFormula i)
  rw [sum_evenStratumFormula_lower hb, Nat.card_Icc] at hsum; omega

/-- Closed-form upper zero-sum multiplicity sum (`1 ≤ b`, `p` prime):
$\sum_{i=b}^{2b - 1} (n_i - 1) = p^b - 1 - b$. -/
theorem sum_upperZeroSumMult_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (∑ i ∈ Finset.Icc b (2 * b - 1), ((p - 1) * p ^ (2 * b - 1 - i) - 1)) = p ^ b - 1 - b := by
  have hsum := sum_sub_one_add_card (s := Finset.Icc b (2 * b - 1))
    (f := fun i ↦ (p - 1) * p ^ (2 * b - 1 - i)) (fun i _ ↦ one_le_evenStratumFormula i)
  rw [sum_evenStratumFormula_upper hb, Nat.card_Icc] at hsum; omega

/-- Counting multiplicity, `TruncatedPoly.adjQuotientMatrix p (2 * b)` has `2 * b - 1` real
eigenvalues (`1 ≤ b`, `p` prime). -/
theorem card_roots_charpoly_adjQuotientMatrix_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (TruncatedPoly.adjQuotientMatrix p (2 * b)).charpoly.roots.card = 2 * b - 1 :=
  card_roots_charpoly_adjQuotientMatrix (Nat.mul_le_mul_left 2 hb)

/-- **Even-exponent adjacency spectrum** ($\alpha = 0$): for every prime `p` and `1 ≤ b`, the
adjacency spectrum of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` consists of `0` with
multiplicity $\sum_{i=1}^{b-1}(n_i - 1)$, `-1` with multiplicity $\sum_{i=b}^{2b-1}(n_i - 1)$, and
the `2 * b - 1` eigenvalues of `TruncatedPoly.adjQuotientMatrix p (2 * b)`. -/
theorem spectrumMultiset_zeroDivisorGraph_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).spectrumMultiset =
      Multiset.replicate
        (∑ i ∈ Finset.Icc 1 (b - 1), ((p - 1) * p ^ (2 * b - 1 - i) - 1)) 0 +
      Multiset.replicate
        (∑ i ∈ Finset.Icc b (2 * b - 1), ((p - 1) * p ^ (2 * b - 1 - i) - 1)) (-1) +
      (TruncatedPoly.adjQuotientMatrix p (2 * b)).charpoly.roots := by
  rw [← SimpleGraph.convexAdjSpectrum_zero_eq_spectrumMultiset,
    convexAdjSpectrum_zeroDivisorGraph_even hb 0, TruncatedPoly.convexAdjQuotientMatrix_zero]
  simp only [zero_mul, zero_sub, sum_replicate_eq_replicate_sum_nat]

/-- Closed-form adjacency spectrum of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))`
expressing the `0` and `-1` multiplicities as $p^{2b - 1} - p^b - (b - 1)$ and $p^b - 1 - b$. -/
theorem spectrumMultiset_zeroDivisorGraph_even_closed {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).spectrumMultiset =
      Multiset.replicate (p ^ (2 * b - 1) - p ^ b - (b - 1)) 0 +
      Multiset.replicate (p ^ b - 1 - b) (-1) +
      (TruncatedPoly.adjQuotientMatrix p (2 * b)).charpoly.roots := by
  rw [spectrumMultiset_zeroDivisorGraph_even hb, sum_lowerZeroSumMult_even hb,
    sum_upperZeroSumMult_even hb]

/-- Counting multiplicity, `TruncatedPoly.signlessLapQuotientMatrix p (2 * b)` has `2 * b - 1` real
eigenvalues (`1 ≤ b`, `p` prime). -/
theorem card_roots_charpoly_signlessLapQuotientMatrix_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (TruncatedPoly.signlessLapQuotientMatrix p (2 * b)).charpoly.roots.card = 2 * b - 1 :=
  card_roots_charpoly_signlessLapQuotientMatrix (Nat.mul_le_mul_left 2 hb)

/-- **Even-exponent signless Laplacian spectrum** ($Q = 2 A_{1/2}$): for every prime `p` and
`1 ≤ b`, the signless Laplacian spectrum of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` consists of $p^i - 1$ for
$1 \le i \le b - 1$ and $p^i - 3$ for $b \le i \le 2b - 1$ (each with multiplicity
$(p - 1) p^{2b - 1 - i} - 1$), together with the `2 * b - 1` eigenvalues of
`TruncatedPoly.signlessLapQuotientMatrix p (2 * b)`. -/
theorem signlessLapSpectrum_zeroDivisorGraph_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).signlessLapSpectrum =
      (∑ i ∈ Finset.Icc 1 (b - 1),
        Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - i) - 1) ((p : ℝ) ^ i - 1)) +
      (∑ i ∈ Finset.Icc b (2 * b - 1),
        Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - i) - 1) ((p : ℝ) ^ i - 3)) +
      (TruncatedPoly.signlessLapQuotientMatrix p (2 * b)).charpoly.roots := by
  rw [signlessLapSpectrum_zeroDivisorGraph_truncatedPoly (Nat.mul_le_mul_left 2 hb), add_comm]
  congr 1
  have hsum :
      (∑ i : Fin (2 * b - 1),
          Multiset.replicate (TruncatedPoly.stratumSize p (2 * b) i - 1)
            (if 2 * (i.1 + 1) < 2 * b then (p : ℝ) ^ (i.1 + 1) - 1
              else (p : ℝ) ^ (i.1 + 1) - 3)) =
        ∑ i ∈ Finset.Icc 1 (2 * b - 1),
          Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - i) - 1)
            (if 2 * i < 2 * b then (p : ℝ) ^ i - 1 else (p : ℝ) ^ i - 3) := by
    rw [← sum_fin_eq_sum_Icc]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [TruncatedPoly.stratumSize_even]
  rw [hsum, ← union_Icc_even hb, Finset.sum_union (disjoint_Icc_even b)]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by
      rw [ite_eq_left_iff.mpr (by have := Finset.mem_Icc.mp hi; omega)]
  · exact Finset.sum_congr rfl fun i hi ↦ by
      rw [ite_eq_right_iff.mpr (by have := Finset.mem_Icc.mp hi; omega)]

/-! ### 3. Even-Exponent Laplacian Spectrum and Laplacian Integrality -/

namespace TruncatedPoly

/-- Four-case entrywise characterization of the Laplacian quotient matrix
`lapQuotientMatrix p (2 * b)` for `TruncatedPoly p (2 * b)`. -/
theorem lapQuotientMatrix_even_apply {p b : ℕ} [Fact p.Prime] (i j : Fin (2 * b - 1)) :
    lapQuotientMatrix p (2 * b) i j =
      if i = j then
        if i.1 + 1 ≤ b - 1 then (p : ℝ) ^ (i.1 + 1) - 1
        else (p : ℝ) ^ (i.1 + 1) - 1 - (stratumSize p (2 * b) i : ℝ)
      else
        if 2 * b ≤ (i.1 + 1) + (j.1 + 1) then -(stratumSize p (2 * b) j : ℝ)
        else 0 := by
  rw [lapQuotientMatrix_apply_cases]
  simp only [show 2 * (i.1 + 1) < 2 * b ↔ i.1 + 1 ≤ b - 1 by have := i.2; omega]

/-- Closed-form characteristic polynomial of `lapQuotientMatrix p (2 * b)` (`1 ≤ b`, `p` prime):
$\chi_{\overline{L}}(X) = X \prod_{1 \le i \le 2b - 1,\ i \neq b} (X - (p^i - 1))$. -/
theorem charpoly_lapQuotientMatrix_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (lapQuotientMatrix p (2 * b)).charpoly =
      Polynomial.X *
        ∏ i ∈ (Finset.Icc 1 (2 * b - 1)).erase b,
          (Polynomial.X - Polynomial.C ((p : ℝ) ^ i - 1)) := by
  rw [charpoly_lapQuotientMatrix (Nat.mul_le_mul_left 2 hb), Nat.mul_div_right b zero_lt_two]
  exact congrArg (Polynomial.X * ·) <|
    prod_fin_ne_eq_prod_Icc_erase (2 * b - 1) b
      (fun k ↦ Polynomial.X - Polynomial.C ((p : ℝ) ^ k - 1))

/-- Multiset of roots of `(lapQuotientMatrix p (2 * b)).charpoly` (`1 ≤ b`, `p` prime): `0`
together with $p^i - 1$ for all $1 \le i \le 2b - 1$ with $i \neq b$. -/
theorem roots_charpoly_lapQuotientMatrix_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (lapQuotientMatrix p (2 * b)).charpoly.roots =
      0 ::ₘ (((Finset.Icc 1 (2 * b - 1)).erase b).val.map fun i ↦ (p : ℝ) ^ i - 1) := by
  have hP_monic :
      (∏ i ∈ (Finset.Icc 1 (2 * b - 1)).erase b,
        (Polynomial.X - Polynomial.C ((p : ℝ) ^ i - 1))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  rw [charpoly_lapQuotientMatrix_even hb,
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hP_monic.ne_zero),
    Polynomial.roots_X, Polynomial.roots_prod _ _ hP_monic.ne_zero]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rfl

end TruncatedPoly

/-- Closed-form factorization of the combinatorial Laplacian characteristic polynomial of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` (`1 ≤ b`, `p` prime). -/
theorem charpoly_lapMatrix_zeroDivisorGraph_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).lapMatrix ℝ).charpoly =
      Polynomial.X *
        (∏ i ∈ (Finset.Icc 1 (2 * b - 1)).erase b,
          (Polynomial.X - Polynomial.C ((p : ℝ) ^ i - 1)) ^
            ((p - 1) * p ^ (2 * b - 1 - i))) *
        (Polynomial.X - Polynomial.C ((p : ℝ) ^ b - 1)) ^ ((p - 1) * p ^ (b - 1) - 1) := by
  rw [charpoly_lapMatrix_zeroDivisorGraph_truncatedPoly_factor (Nat.mul_le_mul_left 2 hb),
    show TruncatedPoly.stratumSize p (2 * b) ⟨(2 * b) / 2 - 1, by omega⟩ =
      (p - 1) * p ^ (b - 1) by rw [TruncatedPoly.stratumSize_def]; dsimp only; congr 2; omega,
    Nat.mul_div_right b zero_lt_two]
  congr 2
  rw [Finset.prod_congr rfl fun i _ ↦ by rw [TruncatedPoly.stratumSize_even]]
  exact prod_fin_ne_eq_prod_Icc_erase (2 * b - 1) b
    (fun k ↦ (Polynomial.X - Polynomial.C ((p : ℝ) ^ k - 1)) ^ ((p - 1) * p ^ (2 * b - 1 - k)))

/-- **Even-exponent closed-form combinatorial Laplacian spectrum**: for every prime `p` and
`1 ≤ b`, the Laplacian spectrum of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))`
consists of `0`, $p^i - 1$ with multiplicity $(p - 1) p^{2b - 1 - i}$ for
$1 \le i \le 2b - 1$ ($i \neq b$), and $p^b - 1$ with multiplicity $(p - 1) p^{b - 1} - 1$. -/
theorem lapSpectrum_zeroDivisorGraph_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).lapSpectrum =
      {0} +
        (∑ i ∈ (Finset.Icc 1 (2 * b - 1)).erase b,
          Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - i)) ((p : ℝ) ^ i - 1)) +
        Multiset.replicate ((p - 1) * p ^ (b - 1) - 1) ((p : ℝ) ^ b - 1) := by
  rw [lapSpectrum_zeroDivisorGraph_truncatedPoly (Nat.mul_le_mul_left 2 hb),
    show TruncatedPoly.stratumSize p (2 * b) ⟨(2 * b) / 2 - 1, by omega⟩ =
      (p - 1) * p ^ (b - 1) by rw [TruncatedPoly.stratumSize_def]; dsimp only; congr 2; omega,
    Nat.mul_div_right b zero_lt_two]
  congr 2
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [TruncatedPoly.stratumSize_even]]
  exact sum_fin_ne_eq_sum_Icc_erase (2 * b - 1) b
    (fun k ↦ Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - k)) ((p : ℝ) ^ k - 1))

/-- **Even-exponent Laplacian integrality**: for every prime `p` and every `b : ℕ`,
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` is Laplacian integral. -/
theorem isLaplacianIntegral_zeroDivisorGraph_even (p b : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).IsLaplacianIntegral :=
  isLaplacianIntegral_zeroDivisorGraph_truncatedPoly p (2 * b)

/-- Base-case Laplacian spectrum (`b = 1`): for every prime `p`,
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p 2)` ($\cong K_{p - 1}$) has Laplacian spectrum
`{0} + Multiset.replicate (p - 2) ((p : ℝ) - 1)`. -/
theorem lapSpectrum_zeroDivisorGraph_even_one (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 2)).lapSpectrum =
      {0} + Multiset.replicate (p - 2) ((p : ℝ) - 1) := by
  have h := lapSpectrum_zeroDivisorGraph_even (p := p) (b := 1) (le_refl 1)
  rw [show (Finset.Icc 1 (2 * 1 - 1)).erase 1 = ∅ by decide, Finset.sum_empty, add_zero] at h
  simpa only [Nat.reduceMul, Nat.sub_self, pow_zero, mul_one, pow_one,
    show p - 1 - 1 = p - 2 by omega] using h

/-! ### 4. Worked Benchmark for $\mathbb{Z}_2[X] / \langle X^6 \rangle$ ($p = 2, b = 3$) -/

/-- Concrete benchmark (`p = 2, b = 3`): counting multiplicity, the $5 \times 5$ Nikiforov
quotient matrix `TruncatedPoly.convexAdjQuotientMatrix 2 6 α` has `5` real eigenvalues. -/
theorem card_roots_charpoly_convexAdjQuotientMatrix_two_six (α : ℝ) :
    (TruncatedPoly.convexAdjQuotientMatrix 2 6 α).charpoly.roots.card = 5 :=
  card_roots_charpoly_convexAdjQuotientMatrix_even (p := 2) (b := 3) (by decide) α

/-- Concrete benchmark (`p = 2, b = 3`): explicit $A_\alpha$-spectrum of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)`. -/
theorem convexAdjSpectrum_zeroDivisorGraph_two_six (α : ℝ) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).convexAdjSpectrum α =
      Multiset.replicate 15 α +
      Multiset.replicate 7 (3 * α) +
      Multiset.replicate 3 (7 * α - 1) +
      {15 * α - 1} +
      (TruncatedPoly.convexAdjQuotientMatrix 2 6 α).charpoly.roots := by
  have h := convexAdjSpectrum_zeroDivisorGraph_even (p := 2) (b := 3) (by decide) α
  rw [show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) by decide,
    show Finset.Icc 3 (2 * 3 - 1) = ({3, 4, 5} : Finset ℕ) by decide] at h
  rw [h]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, Nat.cast_ofNat]
  rw [show α * ((2 : ℝ) ^ 1 - 1) = α by ring, show α * ((2 : ℝ) ^ 2 - 1) = 3 * α by ring,
    show α * ((2 : ℝ) ^ 3 - 1) - 1 = 7 * α - 1 by ring,
    show α * ((2 : ℝ) ^ 4 - 1) - 1 = 15 * α - 1 by ring]
  change Multiset.replicate 15 α + Multiset.replicate 7 (3 * α) +
      (Multiset.replicate 3 (7 * α - 1) + (Multiset.replicate 1 (15 * α - 1) +
        Multiset.replicate 0 (α * ((2 : ℝ) ^ 5 - 1) - 1))) +
      (TruncatedPoly.convexAdjQuotientMatrix 2 6 α).charpoly.roots = _
  rw [Multiset.replicate_zero, add_zero, Multiset.replicate_one]; ac_rfl

/-- Concrete benchmark (`p = 2, b = 3`): explicit combinatorial Laplacian spectrum of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)`. -/
theorem lapSpectrum_zeroDivisorGraph_two_six :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).lapSpectrum =
      {0} + Multiset.replicate 16 1 + Multiset.replicate 8 3 +
      Multiset.replicate 3 7 + Multiset.replicate 2 15 + {31} := by
  have h := lapSpectrum_zeroDivisorGraph_even (p := 2) (b := 3) (by decide)
  rw [show (Finset.Icc 1 (2 * 3 - 1)).erase 3 = ({1, 2, 4, 5} : Finset ℕ) by decide] at h
  rw [h]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, Nat.cast_ofNat]
  rw [show (2 : ℝ) ^ 1 - 1 = 1 by norm_num, show (2 : ℝ) ^ 2 - 1 = 3 by norm_num,
    show (2 : ℝ) ^ 3 - 1 = 7 by norm_num, show (2 : ℝ) ^ 4 - 1 = 15 by norm_num,
    show (2 : ℝ) ^ 5 - 1 = 31 by norm_num]
  change ({0} : Multiset ℝ) + (Multiset.replicate 16 1 + (Multiset.replicate 8 3 +
      (Multiset.replicate 2 15 + Multiset.replicate 1 31))) + Multiset.replicate 3 7 = _
  rw [Multiset.replicate_one]; ac_rfl

end Papers.arxiv_2604_03101
