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

public import Papers.arxiv_2604_03101.DistanceLaplacian
public import Papers.arxiv_2604_03101.EvenSpectra

/-!
# Compiled-Source Discrepancy Witnesses for `arXiv:2604.03101v1`

This module formalizes compiling counterexamples on genuine carriers satisfying all standing
hypotheses of `arXiv:2604.03101v1` (`Adjacency_spectra_of_zero_div_graphs_genral_case.tex`) for
all seven compiled-source discrepancies identified in `README.md#formalization-notes`:

1. **Erratum 1 (`\label{even case}` item 4, L160)**: for $b = 1$,
   $\Gamma(\mathbb{Z}_p[X] / \langle X^2 \rangle) \cong K_{p - 1}$ fails to have diameter $2$ at
   every prime $p$ (diameter $0$ at $p = 2$, diameter $1$ at $p \ge 3$) and fails to have girth
   $3$ at $p \in \{2, 3\}$ (acyclic: `egirth = ⊤`, `girth = 0`).
2. **Erratum 2 (Proof of `\label{spectra thm even}`, L615–624)**: in the $b \times (b - 1)$
   lower-left block $B^{(21)}$ of $B(\alpha)$, the printed first row places $(1 - \alpha) n_{b - 1}$
   in the last column instead of `0`; for every prime $p$, $2 \le b$, and $\alpha \ne 1$, the actual
   `(Sum.inr 0, Sum.inl ⟨b - 2, ...⟩)` entry is `0` while `(1 - α) * n_{b - 1} ≠ 0` (witnessed
   concretely at `(p, b, α) = (2, 3, 0)` where `0 ≠ 8`).
3. **Erratum 3 (`\label{odd case}` item 4, L1136)**: at $p = 2, b = 1$,
   $\Gamma(\mathbb{Z}_2[X] / \langle X^3 \rangle) \cong P_3$ is a tree and fails to have girth
   $3$ (`egirth = ⊤`, `girth = 0`).
4. **Erratum 4 ($b = 2$ illustration, L1256)**: the independence number
   $|V_1| + |V_2| = (p^4 - p^3) + (p^3 - p^2)$ is printed as $p^4 - p$ instead of $p^4 - p^2$;
   for every prime $p$, `p ^ 4 - p ^ 2 ≠ p ^ 4 - p` (witnessed concretely at $p = 2$: `12 ≠ 14`).
5. **Erratum 5 (`\label{ah lemma}`, L1769)**: the closing sentence of Lemma 4.1 identifies the
   combinatorial Laplacian eigenspace of $\lambda_i^L$ with the distance Laplacian eigenspace of
   $2n - \lambda_{n - i}^L$ (rather than $2n - \lambda_i^L$). We exhibit concrete counterexamples
   both on `SimpleGraph.pathGraph 3` and directly on
   `SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)` ($n = 3$, $\mathrm{diam} = 2$,
   $\lambda_0^L = 3$, $\lambda_1^L = 1$, $2n - \lambda_1^L = 5$).
6. **Erratum 6 (Section 4 even distance Laplacian displays, L1787–1807)**: the printed even
   distance Laplacian spectrum multiset `printedEvenDistLapSpectrum p b` retains both $\{0\}$ and
   $\{2p^{2b - 1} - 2\}$, giving $|V| + 1$ entries and an eigenvalue $2p^{2b - 1} - 2$ outside the
   actual spectrum for every prime $p$ and every $b \ge 1$.
7. **Erratum 7 (Section 4 odd distance Laplacian displays, L1820–1830)**: the printed odd
   distance Laplacian spectrum multiset `printedOddDistLapSpectrum p b` replaces $\{0\}$ with
   $\{2p^{2b} - 2\}$, omitting the mandatory zero eigenvalue for every prime $p$ and every
   $b \ge 1$ (with concrete witness $\{5, 3, 0\} \ne \{6, 5, 3\}$ at $p = 2, b = 1$).

## Main declarations

* **Erratum 1 (even diameter and girth boundary cases)**:
  `erratum_even_diam_two_two`, `erratum_even_diam_three_two`,
  `erratum_even_diam_one_of_prime`, `erratum_even_girth_two_two`,
  `erratum_even_egirth_two_two`, `erratum_even_girth_three_two`,
  `erratum_even_egirth_three_two`.
* **Erratum 2 (even lower-left block $B^{(21)}$ top row)**:
  `erratum_even_block21_top_row_ne`, `erratum_even_block21_top_row_two_three`.
* **Erratum 3 (odd girth boundary case)**:
  `erratum_odd_girth_two_three`, `erratum_odd_egirth_two_three`.
* **Erratum 4 ($b = 2$ independence number sum)**:
  `erratum_odd_five_indepNum_ne`, `erratum_odd_five_indepNum_two`.
* **Erratum 5 (Aouchiche–Hansen eigenspace index reversal)**:
  `eigenvalues₀_lapMatrix_pathGraph_three_zero`, `eigenvalues₀_lapMatrix_pathGraph_three_one`,
  `eigenvalues₀_lapMatrix_pathGraph_three_two`,
  `erratum_ah_lemma_eigenspace_pathGraph_three`,
  `eigenvalues₀_lapMatrix_zeroDivisorGraph_two_three_zero`,
  `eigenvalues₀_lapMatrix_zeroDivisorGraph_two_three_one`,
  `erratum_ah_lemma_eigenspace_zeroDivisorGraph_two_three`.
* **Erratum 6 (printed even distance Laplacian displays)**:
  `printedEvenDistLapSpectrum`, `printedEvenDistLapSpectrum_def`,
  `printedEvenDistLapSpectrum_eq_add_distLapSpectrum`,
  `erratum_printedEvenDistLapSpectrum_card_ne`,
  `erratum_two_mul_pow_sub_two_not_mem_distLapSpectrum_even`,
  `erratum_printedEvenDistLapSpectrum_ne`,
  `erratum_printedEvenDistLapSpectrum_two_one`,
  `erratum_printedEvenDistLapSpectrum_two_two`.
* **Erratum 7 (printed odd distance Laplacian displays)**:
  `printedOddDistLapSpectrum`, `printedOddDistLapSpectrum_def`,
  `erratum_zero_not_mem_printedOddDistLapSpectrum`,
  `erratum_printedOddDistLapSpectrum_ne`,
  `erratum_printedOddDistLapSpectrum_two_one`.

## Source correspondence

`Adjacency_spectra_of_zero_div_graphs_genral_case.tex`
(`arXiv:2604.03101v1`):
* `\label{even case}` item 4 (L160): Section 1 below.
* Proof of `\label{spectra thm even}`, block $B^{(21)}$ (L615–624): Section 2 below.
* `\label{odd case}` item 4 (L1136): Section 3 below.
* $b = 2$ illustration independence number (L1256): Section 4 below.
* `\label{ah lemma}` (L1768–1770): Section 5 below.
* Section 4 even distance Laplacian displays (L1787–1807): Section 6 below.
* Section 4 odd distance Laplacian displays (L1820–1830): Section 7 below.

## Formalization Notes

This module provides machine-checked counterexamples and exact discrepancy witnesses for all seven
compiled-source discrepancies summarized above; the corresponding repaired statements are proved in
`EvenStructure.lean`, `EvenSpectra.lean`, `OddStructure.lean`, and `DistanceLaplacian.lean`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_03101

/-! ### 1. Erratum 1 (`\label{even case}` item 4): Diameter and Girth at $b = 1$ -/

/-- Counterexample at `(p, b) = (2, 1)`: `SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)` is
$K_1$ with diameter `0 ≠ 2`. -/
theorem erratum_even_diam_two_two :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)).diam ≠ 2 := by
  rw [diam_zeroDivisorGraph_two_two]
  decide

/-- Counterexample at `(p, b) = (3, 1)`: `SimpleGraph.zeroDivisorGraph (TruncatedPoly 3 2)` is
$K_2$ with diameter `1 ≠ 2`. -/
theorem erratum_even_diam_three_two :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 3 2)).diam ≠ 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [diam_zeroDivisorGraph_even_one_of_three_le (p := 3) (le_refl 3)]
  decide

/-- Family counterexample at `b = 1`: for every prime `p`,
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p 2)` has diameter different from `2`. -/
theorem erratum_even_diam_one_of_prime (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 2)).diam ≠ 2 := by
  intro h
  have hb2 : 2 ≤ 1 := (diam_zeroDivisorGraph_even_eq_two_iff (p := p) (b := 1) (le_refl 1)).mp h
  omega

/-- Counterexample at `(p, b) = (2, 1)`: `SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)` is
acyclic and has girth `0 ≠ 3`. -/
theorem erratum_even_girth_two_two :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)).girth ≠ 3 := by
  rw [isAcyclic_zeroDivisorGraph_two_two.girth_eq_zero]
  decide

/-- Counterexample at `(p, b) = (2, 1)`: `SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)` has
extended girth `⊤ ≠ 3`. -/
theorem erratum_even_egirth_two_two :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)).egirth ≠ 3 := by
  rw [isAcyclic_zeroDivisorGraph_two_two.egirth_eq_top]
  decide

/-- Counterexample at `(p, b) = (3, 1)`: `SimpleGraph.zeroDivisorGraph (TruncatedPoly 3 2)` is
acyclic and has girth `0 ≠ 3`. -/
theorem erratum_even_girth_three_two :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 3 2)).girth ≠ 3 := by
  rw [isAcyclic_zeroDivisorGraph_three_two.girth_eq_zero]
  decide

/-- Counterexample at `(p, b) = (3, 1)`: `SimpleGraph.zeroDivisorGraph (TruncatedPoly 3 2)` has
extended girth `⊤ ≠ 3`. -/
theorem erratum_even_egirth_three_two :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 3 2)).egirth ≠ 3 := by
  rw [isAcyclic_zeroDivisorGraph_three_two.egirth_eq_top]
  decide

/-! ### 2. Erratum 2 (Proof of `\label{spectra thm even}`, L615–624): Top Row of $B^{(21)}$ -/

/-- Counterexample to the printed top-right entry of $B^{(21)}$ in the proof of the even
$A_\alpha$-spectral theorem: for every prime `p`, `2 ≤ b`, and `α ≠ 1`, the actual entry at row `0`
(`i = b`) and column `b - 2` (`j = b - 1`) is `0`, whereas the printed entry
`(1 - α) * ((p - 1) * p ^ b)` is nonzero. -/
theorem erratum_even_block21_top_row_ne {p b : ℕ} [Fact p.Prime] (hb : 2 ≤ b) {α : ℝ}
    (hα : α ≠ 1) :
    (TruncatedPoly.convexAdjQuotientMatrix p (2 * b) α).reindex
        (TruncatedPoly.evenBlockEquiv b (by omega)).symm
        (TruncatedPoly.evenBlockEquiv b (by omega)).symm
        (Sum.inr ⟨0, by omega⟩) (Sum.inl ⟨b - 2, by omega⟩) ≠
      (1 - α) * (((p - 1) * p ^ b : ℕ) : ℝ) := by
  rw [TruncatedPoly.convexAdjQuotientMatrix_even_block21_row_zero (by omega)]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hn_pos : (0 : ℝ) < (((p - 1) * p ^ b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  exact Ne.symm (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hα)) hn_pos.ne')

/-- Concrete witness at `(p, b, α) = (2, 3, 0)`: the `(Sum.inr 0, Sum.inl 1)` entry of the
reindexed $B(0)$ matrix is `0`, whereas the printed entry `(1 - 0) * n_2` is `8`. -/
theorem erratum_even_block21_top_row_two_three :
    (TruncatedPoly.convexAdjQuotientMatrix 2 6 0).reindex
        (TruncatedPoly.evenBlockEquiv 3 (by decide)).symm
        (TruncatedPoly.evenBlockEquiv 3 (by decide)).symm
        (Sum.inr ⟨0, by decide⟩) (Sum.inl ⟨1, by decide⟩) = 0 ∧
      ((0 : ℝ) ≠ (1 - 0) * (((2 - 1) * 2 ^ 3 : ℕ) : ℝ)) := by
  refine ⟨TruncatedPoly.convexAdjQuotientMatrix_even_block21_row_zero (by decide) 0 _, ?_⟩
  norm_num

/-! ### 3. Erratum 3 (`\label{odd case}` item 4): Girth at $(p, b) = (2, 1)$ -/

/-- Counterexample at `(p, b) = (2, 1)`: `SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)` is
isomorphic to $P_3$ (acyclic) and has girth `0 ≠ 3`. -/
theorem erratum_odd_girth_two_three :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).girth ≠ 3 := by
  rw [girth_zeroDivisorGraph_two_three]
  decide

/-- Counterexample at `(p, b) = (2, 1)`: `SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)` has
extended girth `⊤ ≠ 3`. -/
theorem erratum_odd_egirth_two_three :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).egirth ≠ 3 := by
  rw [egirth_zeroDivisorGraph_two_three]
  decide

/-! ### 4. Erratum 4 ($b = 2$ Illustration, L1256): Printed $|V_1| + |V_2| = p^4 - p$ -/

/-- Counterexample to the printed $b = 2$ independence number formula $p^4 - p$: for every prime
`p`, the actual independence number `p ^ 4 - p ^ 2` of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p 5)` differs from `p ^ 4 - p`. -/
theorem erratum_odd_five_indepNum_ne (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 5)).indepNum ≠ p ^ 4 - p := by
  rw [indepNum_zeroDivisorGraph_five]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_lt : p < p ^ 2 := by
    calc p = p * 1 := (mul_one p).symm
      _ < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = p ^ 2 := (sq p).symm
  have hp2_le : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

/-- Concrete witness at `p = 2`: `indepNum (zeroDivisorGraph (TruncatedPoly 2 5)) = 12 ≠ 14`
(where `2 ^ 4 - 2 = 14`). -/
theorem erratum_odd_five_indepNum_two :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).indepNum = 12 ∧
      (12 ≠ 2 ^ 4 - 2) := by
  refine ⟨?_, by decide⟩
  rw [indepNum_zeroDivisorGraph_five]
  decide

/-! ### 5. Erratum 5: Eigenspace Index Reversal -/

private lemma eq_of_antitone_of_multiset_map_eq {n : ℕ} {f g : Fin n → ℝ} (hf : Antitone f)
    (hg : Antitone g) (hmult : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    f = g := by
  have hcoe : ∀ h : Fin n → ℝ, (List.ofFn h : Multiset ℝ) = Multiset.map h Finset.univ.val :=
    fun h ↦ by rw [List.ofFn_eq_map]; rfl
  have hperm : List.Perm (List.ofFn f) (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe, hcoe, hcoe, hmult]
  have hlist := hperm.eq_of_pairwise' (r := fun a b : ℝ ↦ b ≤ a)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hf hij.le)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hg hij.le)
  funext i
  simpa [List.getElem?_ofFn, i.isLt] using congrArg (fun l : List ℝ ↦ l[i.val]?) hlist

private lemma eigenvalues₀_lapMatrix_pathGraph_three_eq :
    ((SimpleGraph.pathGraph 3).isHermitian_lapMatrix ℝ).eigenvalues₀ =
      (![3, 1, 0] : Fin 3 → ℝ) := by
  have hanti_rhs : Antitone (![3, 1, 0] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def]
  have hmult_rhs :
      Multiset.map (![3, 1, 0] : Fin 3 → ℝ) Finset.univ.val = ({3, 1, 0} : Multiset ℝ) := by
    have huniv : (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} := by decide
    rw [huniv]
    change Multiset.map (![3, 1, 0] : Fin 3 → ℝ) ((0 : Fin 3) ::ₘ (1 : Fin 3) ::ₘ {2}) =
      (3 : ℝ) ::ₘ (1 : ℝ) ::ₘ {0}
    simp
  have hmult :
      Multiset.map ((SimpleGraph.pathGraph 3).isHermitian_lapMatrix ℝ).eigenvalues₀
          Finset.univ.val =
        Multiset.map (![3, 1, 0] : Fin 3 → ℝ) Finset.univ.val := by
    rw [← SimpleGraph.lapSpectrum_eq_map_univ_eigenvalues₀,
      SimpleGraph.lapSpectrum_pathGraph_three, hmult_rhs]
  exact eq_of_antitone_of_multiset_map_eq
    ((SimpleGraph.pathGraph 3).isHermitian_lapMatrix ℝ).eigenvalues₀_antitone hanti_rhs hmult

/-- The largest sorted Laplacian eigenvalue of `SimpleGraph.pathGraph 3` is `3`. -/
theorem eigenvalues₀_lapMatrix_pathGraph_three_zero :
    ((SimpleGraph.pathGraph 3).isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by decide⟩ = 3 := by
  rw [eigenvalues₀_lapMatrix_pathGraph_three_eq]
  rfl

/-- The middle sorted Laplacian eigenvalue of `SimpleGraph.pathGraph 3` is `1`. -/
theorem eigenvalues₀_lapMatrix_pathGraph_three_one :
    ((SimpleGraph.pathGraph 3).isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨1, by decide⟩ = 1 := by
  rw [eigenvalues₀_lapMatrix_pathGraph_three_eq]
  rfl

/-- The smallest sorted Laplacian eigenvalue of `SimpleGraph.pathGraph 3` is `0`. -/
theorem eigenvalues₀_lapMatrix_pathGraph_three_two :
    ((SimpleGraph.pathGraph 3).isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨2, by decide⟩ = 0 := by
  rw [eigenvalues₀_lapMatrix_pathGraph_three_eq]
  rfl

/-- Counterexample on `SimpleGraph.pathGraph 3` (connected, `diam = 2`, `n = 3`): the Laplacian
eigenspace of `λ_0^L = 3` does not equal the distance Laplacian eigenspace of
`2 * 3 - λ_1^L = 5` (whereas it equals the distance Laplacian eigenspace of `2 * 3 - λ_0^L = 3`).
-/
theorem erratum_ah_lemma_eigenspace_pathGraph_three :
    (SimpleGraph.pathGraph 3).lapEigenspace
        (((SimpleGraph.pathGraph 3).isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by decide⟩) ≠
      (SimpleGraph.pathGraph 3).distLapEigenspace
        (2 * (Fintype.card (Fin 3) : ℝ) -
          ((SimpleGraph.pathGraph 3).isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨1, by decide⟩) := by
  rw [eigenvalues₀_lapMatrix_pathGraph_three_zero, eigenvalues₀_lapMatrix_pathGraph_three_one]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [show (2 : ℝ) * 3 - 1 = 5 by norm_num]
  exact SimpleGraph.lapEigenspace_three_ne_distLapEigenspace_five_pathGraph_three

private lemma card_nonZeroZeroDivisors_two_three :
    Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly 2 3)) = 3 := by
  simpa using card_zeroDivisorGraph_odd (p := 2) (b := 1) (le_refl 1)

private lemma eigenvalues₀_lapMatrix_iso_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (i : Fin (Fintype.card V)) (j : Fin (Fintype.card W)) (hij : i.1 = j.1) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i =
      (H.isHermitian_lapMatrix ℝ).eigenvalues₀ j := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  let f : Fin (Fintype.card W) → ℝ :=
    fun k ↦ (G.isHermitian_lapMatrix ℝ).eigenvalues₀ (finCongr hcard.symm k)
  have hf_anti : Antitone f := fun _ _ hab ↦
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone (Fin.le_def.mpr (Fin.le_def.mp hab))
  have hmult :
      Multiset.map f Finset.univ.val =
        Multiset.map (H.isHermitian_lapMatrix ℝ).eigenvalues₀ Finset.univ.val := by
    rw [← H.lapSpectrum_eq_map_univ_eigenvalues₀, ← e.lapSpectrum_eq,
      G.lapSpectrum_eq_map_univ_eigenvalues₀]
    have hmap :
        Multiset.map (finCongr hcard.symm) (Finset.univ : Finset (Fin (Fintype.card W))).val =
          (Finset.univ : Finset (Fin (Fintype.card V))).val := by
      have hfs : Finset.map (finCongr hcard.symm).toEmbedding
          (Finset.univ : Finset (Fin (Fintype.card W))) = Finset.univ := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
        exact ⟨finCongr hcard x, by simp⟩
      have hval := congrArg Finset.val hfs
      rwa [Finset.map_val] at hval
    rw [← hmap, Multiset.map_map]
    rfl
  have hfun : f = (H.isHermitian_lapMatrix ℝ).eigenvalues₀ :=
    eq_of_antitone_of_multiset_map_eq hf_anti
      (H.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone hmult
  have hval := congrFun hfun j
  have hi_eq : finCongr hcard.symm j = i := Fin.ext (by simpa using hij.symm)
  dsimp only [f] at hval
  rwa [hi_eq] at hval

/-- The largest sorted Laplacian eigenvalue of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)` equals `3`. -/
theorem eigenvalues₀_lapMatrix_zeroDivisorGraph_two_three_zero :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).isHermitian_lapMatrix ℝ).eigenvalues₀
        ⟨0, by rw [card_nonZeroZeroDivisors_two_three]; decide⟩ = 3 := by
  rw [eigenvalues₀_lapMatrix_iso_congr zeroDivisorGraphTwoThreeIsoPathGraphThree
      ⟨0, by rw [card_nonZeroZeroDivisors_two_three]; decide⟩ ⟨0, by decide⟩ rfl]
  exact eigenvalues₀_lapMatrix_pathGraph_three_zero

/-- The middle sorted Laplacian eigenvalue of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)` equals `1`. -/
theorem eigenvalues₀_lapMatrix_zeroDivisorGraph_two_three_one :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).isHermitian_lapMatrix ℝ).eigenvalues₀
        ⟨1, by rw [card_nonZeroZeroDivisors_two_three]; decide⟩ = 1 := by
  rw [eigenvalues₀_lapMatrix_iso_congr zeroDivisorGraphTwoThreeIsoPathGraphThree
      ⟨1, by rw [card_nonZeroZeroDivisors_two_three]; decide⟩ ⟨1, by decide⟩ rfl]
  exact eigenvalues₀_lapMatrix_pathGraph_three_one

private lemma mem_lapEigenspace_iso_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (μ : ℝ) (y : W → ℝ) :
    (y ∘ e) ∈ G.lapEigenspace μ ↔ y ∈ H.lapEigenspace μ := by
  rw [SimpleGraph.mem_lapEigenspace_iff, SimpleGraph.mem_lapEigenspace_iff]
  have hmul : H.lapMatrix ℝ *ᵥ y = ((G.lapMatrix ℝ *ᵥ (y ∘ e)) ∘ e.symm) := by
    rw [← e.reindex_lapMatrix ℝ]
    ext w
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
      (Equiv.sum_comp e.toEquiv.symm (fun v ↦ G.lapMatrix ℝ (e.symm w) v * y (e v)))
    change G.lapMatrix ℝ (e.symm w) (e.symm u) * y u =
      G.lapMatrix ℝ (e.symm w) (e.symm u) * y (e (e.symm u))
    rw [e.apply_symm_apply]
  constructor
  · intro h
    ext w
    rw [hmul, Function.comp_apply, h, Pi.smul_apply, Function.comp_apply, e.apply_symm_apply,
      Pi.smul_apply]
  · intro h
    ext v
    have hw := congrFun h (e v)
    rw [hmul, Function.comp_apply, e.symm_apply_apply] at hw
    simpa [Function.comp_apply] using hw

private lemma mem_distLapEigenspace_iso_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (μ : ℝ) (y : W → ℝ) :
    (y ∘ e) ∈ G.distLapEigenspace μ ↔ y ∈ H.distLapEigenspace μ := by
  rw [SimpleGraph.mem_distLapEigenspace_iff, SimpleGraph.mem_distLapEigenspace_iff]
  have hmul : H.distLapMatrix ℝ *ᵥ y = ((G.distLapMatrix ℝ *ᵥ (y ∘ e)) ∘ e.symm) := by
    rw [← e.reindex_distLapMatrix ℝ]
    ext w
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
      (Equiv.sum_comp e.toEquiv.symm (fun v ↦ G.distLapMatrix ℝ (e.symm w) v * y (e v)))
    change G.distLapMatrix ℝ (e.symm w) (e.symm u) * y u =
      G.distLapMatrix ℝ (e.symm w) (e.symm u) * y (e (e.symm u))
    rw [e.apply_symm_apply]
  constructor
  · intro h
    ext w
    rw [hmul, Function.comp_apply, h, Pi.smul_apply, Function.comp_apply, e.apply_symm_apply,
      Pi.smul_apply]
  · intro h
    ext v
    have hw := congrFun h (e v)
    rw [hmul, Function.comp_apply, e.symm_apply_apply] at hw
    simpa [Function.comp_apply] using hw

/-- Counterexample directly on `SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)` (connected,
`diam = 2`, `n = 3`): the Laplacian eigenspace of `λ_0^L = 3` differs from the distance Laplacian
eigenspace of `2 * n - λ_1^L = 5`. -/
theorem erratum_ah_lemma_eigenspace_zeroDivisorGraph_two_three :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).lapEigenspace
        (((SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).isHermitian_lapMatrix ℝ).eigenvalues₀
          ⟨0, by rw [card_nonZeroZeroDivisors_two_three]; decide⟩) ≠
      (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).distLapEigenspace
        (2 * (Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly 2 3)) : ℝ) -
          ((SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).isHermitian_lapMatrix ℝ).eigenvalues₀
            ⟨1, by rw [card_nonZeroZeroDivisors_two_three]; decide⟩) := by
  rw [eigenvalues₀_lapMatrix_zeroDivisorGraph_two_three_zero,
    eigenvalues₀_lapMatrix_zeroDivisorGraph_two_three_one, card_nonZeroZeroDivisors_two_three]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * 3 - 1 = 5 by norm_num]
  intro heq
  apply SimpleGraph.lapEigenspace_three_ne_distLapEigenspace_five_pathGraph_three
  ext y
  rw [← mem_lapEigenspace_iso_iff zeroDivisorGraphTwoThreeIsoPathGraphThree 3 y,
    ← mem_distLapEigenspace_iso_iff zeroDivisorGraphTwoThreeIsoPathGraphThree 5 y, heq]

/-! ### 6. Erratum 6: Printed Even Distance Laplacian Displays -/

/-- The printed even-exponent distance Laplacian spectrum multiset, which includes both `{0}` and
the spurious extra entry `{2 * p ^ (2 * b - 1) - 2}`. -/
noncomputable def printedEvenDistLapSpectrum (p b : ℕ) : Multiset ℝ :=
  {0} + {2 * (p : ℝ) ^ (2 * b - 1) - 2} +
    (∑ i ∈ (Finset.Icc 1 (2 * b - 1)).erase b,
      Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - i))
        (2 * (p : ℝ) ^ (2 * b - 1) - (p : ℝ) ^ i - 1)) +
    Multiset.replicate ((p - 1) * p ^ (b - 1) - 1)
      (2 * (p : ℝ) ^ (2 * b - 1) - (p : ℝ) ^ b - 1)

/-- Definitional unfolding of `printedEvenDistLapSpectrum`. -/
theorem printedEvenDistLapSpectrum_def (p b : ℕ) :
    printedEvenDistLapSpectrum p b =
      {0} + {2 * (p : ℝ) ^ (2 * b - 1) - 2} +
        (∑ i ∈ (Finset.Icc 1 (2 * b - 1)).erase b,
          Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - i))
            (2 * (p : ℝ) ^ (2 * b - 1) - (p : ℝ) ^ i - 1)) +
        Multiset.replicate ((p - 1) * p ^ (b - 1) - 1)
          (2 * (p : ℝ) ^ (2 * b - 1) - (p : ℝ) ^ b - 1) := by rfl

/-- For every prime `p` and `1 ≤ b`, `printedEvenDistLapSpectrum p b` equals the true distance
Laplacian spectrum of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` plus one spurious
copy of `2 * p ^ (2 * b - 1) - 2`. -/
theorem printedEvenDistLapSpectrum_eq_add_distLapSpectrum {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    printedEvenDistLapSpectrum p b =
      (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).distLapSpectrum +
        {2 * (p : ℝ) ^ (2 * b - 1) - 2} := by
  rw [printedEvenDistLapSpectrum_def, distLapSpectrum_zeroDivisorGraph_even hb]
  ac_rfl

/-- Cardinality discrepancy for every prime `p` and `1 ≤ b`: `printedEvenDistLapSpectrum p b` has
`|V| + 1` elements rather than `|V|`, so it disagrees with the true distance Laplacian spectrum. -/
theorem erratum_printedEvenDistLapSpectrum_card_ne {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (printedEvenDistLapSpectrum p b).card =
      Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b))) + 1 ∧
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).distLapSpectrum ≠
      printedEvenDistLapSpectrum p b := by
  have hcard :
      (printedEvenDistLapSpectrum p b).card =
        Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b))) + 1 := by
    rw [printedEvenDistLapSpectrum_eq_add_distLapSpectrum hb, Multiset.card_add,
      SimpleGraph.card_distLapSpectrum, Multiset.card_singleton]
  refine ⟨hcard, fun heq ↦ ?_⟩
  have hc := congrArg Multiset.card heq
  rw [SimpleGraph.card_distLapSpectrum, hcard] at hc
  omega

private lemma mem_finset_sum_replicate_even {ι α : Type*} (s : Finset ι) (m : ι → ℕ) (f : ι → α)
    (x : α) : x ∈ ∑ i ∈ s, Multiset.replicate (m i) (f i) → ∃ i ∈ s, x = f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.sum_cons]
    intro hx
    rcases Multiset.mem_add.mp hx with ha | ht
    · exact ⟨a, Finset.mem_cons_self a t, Multiset.eq_of_mem_replicate ha⟩
    · obtain ⟨i, hit, rfl⟩ := ih ht
      exact ⟨i, Finset.mem_cons_of_mem hit, rfl⟩

/-- Spurious-eigenvalue witness: for every prime `p` and `1 ≤ b`, `2 * p ^ (2 * b - 1) - 2` is not
a distance Laplacian eigenvalue of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))`. -/
theorem erratum_two_mul_pow_sub_two_not_mem_distLapSpectrum_even {p b : ℕ} [Fact p.Prime]
    (hb : 1 ≤ b) :
    2 * (p : ℝ) ^ (2 * b - 1) - 2 ∉
      (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).distLapSpectrum := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) < p := by linarith
  rw [distLapSpectrum_zeroDivisorGraph_even hb]
  intro hmem
  rcases Multiset.mem_add.mp hmem with h1 | hmid
  · rcases Multiset.mem_add.mp h1 with h0 | hsum
    · have hzero := Multiset.mem_singleton.mp h0
      have hpow : (2 : ℝ) ≤ (p : ℝ) ^ (2 * b - 1) := by
        calc (2 : ℝ) ≤ (p : ℝ) ^ 1 := by simpa using hp2
          _ ≤ (p : ℝ) ^ (2 * b - 1) := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    · obtain ⟨i, hi, heq⟩ := mem_finset_sum_replicate_even _ _ _ _ hsum
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).1
      have hpow : (2 : ℝ) ≤ (p : ℝ) ^ i := by
        calc (2 : ℝ) ≤ (p : ℝ) ^ 1 := by simpa using hp2
          _ ≤ (p : ℝ) ^ i := pow_le_pow_right₀ (by linarith) hi1
      linarith
  · have heq := Multiset.eq_of_mem_replicate hmid
    have hpow : (2 : ℝ) ≤ (p : ℝ) ^ b := by
      calc (2 : ℝ) ≤ (p : ℝ) ^ 1 := by simpa using hp2
        _ ≤ (p : ℝ) ^ b := pow_le_pow_right₀ (by linarith) hb
    linarith

/-- For every prime `p` and `1 ≤ b`, the true even distance Laplacian spectrum differs from
`printedEvenDistLapSpectrum p b`. -/
theorem erratum_printedEvenDistLapSpectrum_ne {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).distLapSpectrum ≠
      printedEvenDistLapSpectrum p b :=
  (erratum_printedEvenDistLapSpectrum_card_ne hb).2

/-- Concrete witness at `(p, b) = (2, 1)`: the true distance Laplacian spectrum `{0}` (card `1`)
differs from `printedEvenDistLapSpectrum 2 1 = {0, 2}` (card `2`). -/
theorem erratum_printedEvenDistLapSpectrum_two_one :
    printedEvenDistLapSpectrum 2 1 = {2, 0} ∧
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)).distLapSpectrum ≠
      printedEvenDistLapSpectrum 2 1 := by
  refine ⟨?_, erratum_printedEvenDistLapSpectrum_ne (p := 2) (b := 1) (le_refl 1)⟩
  rw [printedEvenDistLapSpectrum_eq_add_distLapSpectrum (p := 2) (b := 1) (le_refl 1),
    distLapSpectrum_zeroDivisorGraph_two_two]
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  rw [show (2 : ℝ) * 2 - 2 = 2 by norm_num]
  change ({0} : Multiset ℝ) + {2} = (2 : ℝ) ::ₘ {0}
  rw [add_comm, Multiset.singleton_add]

/-- Concrete witness at `(p, b) = (2, 2)`: `printedEvenDistLapSpectrum 2 2` adds a spurious `14`
(card `8`) to the true 7-vertex distance Laplacian spectrum `{0} + replicate 4 13 + {11} + {7}`. -/
theorem erratum_printedEvenDistLapSpectrum_two_two :
    printedEvenDistLapSpectrum 2 2 =
      {0} + Multiset.replicate 4 13 + {11} + {7} + {14} ∧
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 4)).distLapSpectrum ≠
      printedEvenDistLapSpectrum 2 2 := by
  refine ⟨?_, erratum_printedEvenDistLapSpectrum_ne (p := 2) (b := 2) (by decide)⟩
  rw [printedEvenDistLapSpectrum_eq_add_distLapSpectrum (p := 2) (b := 2) (by decide),
    distLapSpectrum_zeroDivisorGraph_two_four]
  rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) ^ (2 * 2 - 1) - 2 = 14 by norm_num]

/-! ### 7. Erratum 7: Printed Odd Distance Laplacian Displays -/

/-- The printed odd-exponent distance Laplacian spectrum multiset, which starts with
`{2 * p ^ (2 * b) - 2}` instead of `{0}`. -/
noncomputable def printedOddDistLapSpectrum (p b : ℕ) : Multiset ℝ :=
  {2 * (p : ℝ) ^ (2 * b) - 2} +
    (∑ i ∈ (Finset.Icc 1 (2 * b)).erase b,
      Multiset.replicate ((p - 1) * p ^ (2 * b - i))
        (2 * (p : ℝ) ^ (2 * b) - (p : ℝ) ^ i - 1)) +
    Multiset.replicate ((p - 1) * p ^ b - 1)
      (2 * (p : ℝ) ^ (2 * b) - (p : ℝ) ^ b - 1)

/-- Definitional unfolding of `printedOddDistLapSpectrum`. -/
theorem printedOddDistLapSpectrum_def (p b : ℕ) :
    printedOddDistLapSpectrum p b =
      {2 * (p : ℝ) ^ (2 * b) - 2} +
        (∑ i ∈ (Finset.Icc 1 (2 * b)).erase b,
          Multiset.replicate ((p - 1) * p ^ (2 * b - i))
            (2 * (p : ℝ) ^ (2 * b) - (p : ℝ) ^ i - 1)) +
        Multiset.replicate ((p - 1) * p ^ b - 1)
          (2 * (p : ℝ) ^ (2 * b) - (p : ℝ) ^ b - 1) := by rfl

/-- For every prime `p` and `1 ≤ b`, `0` does not belong to `printedOddDistLapSpectrum p b`
(whereas `0` always belongs to the true distance Laplacian spectrum). -/
theorem erratum_zero_not_mem_printedOddDistLapSpectrum {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (0 : ℝ) ∉ printedOddDistLapSpectrum p b := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have h2b_pos : (4 : ℝ) ≤ (p : ℝ) ^ (2 * b) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hp2 2
      _ ≤ (p : ℝ) ^ (2 * b) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [printedOddDistLapSpectrum_def]
  intro hmem
  rcases Multiset.mem_add.mp hmem with h1 | hmid
  · rcases Multiset.mem_add.mp h1 with hhead | hsum
    · have heq := Multiset.mem_singleton.mp hhead
      linarith
    · obtain ⟨i, hi, heq⟩ := mem_finset_sum_replicate_even _ _ _ _ hsum
      have hi2 : i ≤ 2 * b := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).2
      have hpow : (p : ℝ) ^ i ≤ (p : ℝ) ^ (2 * b) := pow_le_pow_right₀ (by linarith) hi2
      linarith
  · have heq := Multiset.eq_of_mem_replicate hmid
    have hpow : (p : ℝ) ^ b ≤ (p : ℝ) ^ (2 * b) := pow_le_pow_right₀ (by linarith) (by omega)
    linarith

/-- For every prime `p` and `1 ≤ b`, the true distance Laplacian spectrum of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))` differs from
`printedOddDistLapSpectrum p b`. -/
theorem erratum_printedOddDistLapSpectrum_ne {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).distLapSpectrum ≠
      printedOddDistLapSpectrum p b := fun heq ↦
  erratum_zero_not_mem_printedOddDistLapSpectrum hb
    (heq ▸ zero_mem_distLapSpectrum_zeroDivisorGraph_odd hb)

/-- Concrete witness at `(p, b) = (2, 1)`: the true distance Laplacian spectrum of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)` is `{5, 3, 0}`, whereas
`printedOddDistLapSpectrum 2 1 = {6, 5, 3}`. -/
theorem erratum_printedOddDistLapSpectrum_two_one :
    printedOddDistLapSpectrum 2 1 = {6, 5, 3} ∧
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).distLapSpectrum = {5, 3, 0} ∧
    ({5, 3, 0} : Multiset ℝ) ≠ {6, 5, 3} := by
  refine ⟨?_, distLapSpectrum_zeroDivisorGraph_two_three, ?_⟩
  · rw [printedOddDistLapSpectrum_def, show (Finset.Icc 1 (2 * 1)).erase 1 = {2} by decide,
      Finset.sum_singleton]
    have h2 : (2 - 1) * 2 ^ (2 * 1 - 2) = 1 := by decide
    have h1 : (2 - 1) * 2 ^ 1 - 1 = 1 := by decide
    rw [h2, h1, Multiset.replicate_one, Multiset.replicate_one, Nat.cast_ofNat,
      show (2 : ℝ) * (2 : ℝ) ^ (2 * 1) - 2 = 6 by norm_num,
      show (2 : ℝ) * (2 : ℝ) ^ (2 * 1) - (2 : ℝ) ^ 2 - 1 = 3 by norm_num,
      show (2 : ℝ) * (2 : ℝ) ^ (2 * 1) - (2 : ℝ) ^ 1 - 1 = 5 by norm_num]
    change ({6} : Multiset ℝ) + {3} + {5} = (6 : ℝ) ::ₘ (5 : ℝ) ::ₘ {3}
    simp only [← Multiset.singleton_add]
    ac_rfl
  · intro heq
    have h0_mem : (0 : ℝ) ∈ ({5, 3, 0} : Multiset ℝ) := by
      change (0 : ℝ) ∈ (5 : ℝ) ::ₘ (3 : ℝ) ::ₘ {0}
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 0))
    rw [heq] at h0_mem
    change (0 : ℝ) ∈ (6 : ℝ) ::ₘ (5 : ℝ) ::ₘ {3} at h0_mem
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at h0_mem
    norm_num at h0_mem

end Papers.arxiv_2604_03101
