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

public import Papers.arxiv_2604_03101.OddStructure
public import Papers.arxiv_2604_03101.TruncatedSpectra

/-!
# Odd-Exponent $A_\alpha$, Adjacency, Signless Laplacian, and Laplacian Spectra

This module specializes the unified spectral decomposition (`TruncatedSpectra`) and equitable
quotient matrices (`QuotientMatrices`) to odd exponents $c = 2b + 1$ ($b \ge 1$) for the
zero-divisor graph $\Gamma(R)$ of $R = \mathbb{Z}_p[X] / \langle X^{2b + 1} \rangle$
(`TruncatedPoly p (2 * b + 1)`) over a prime field $\mathbb{Z}_p$:

1. **Quotient matrices and $2 \times 2$ block decomposition**: explicit entrywise characterizations
   of the $2b \times 2b$ adjacency quotient matrix $Q$ (`TruncatedPoly.adjQuotientMatrix`) and the
   $A_\alpha$ quotient matrix $B(\alpha) = \alpha D^\ast + (1 - \alpha) Q$
   (`TruncatedPoly.convexAdjQuotientMatrix`) across the four index cases and the four $b \times b$
   blocks $B^{(11)}, B^{(12)}, B^{(21)}, B^{(22)}$.
2. **$A_\alpha$-characteristic polynomial and spectrum**: closed-form
   factorization of `convexAdjCharpoly α` and multiset decomposition of `convexAdjSpectrum α` over
   the lower independent strata $1 \le i \le b$ (eigenvalue $\alpha(p^i - 1)$) and upper clique
   strata $b + 1 \le i \le 2b$ (eigenvalue $\alpha(p^i - 1) - 1$), each with multiplicity
   $(p - 1) p^{2b - i} - 1$, plus the $2b$ real eigenvalues of $B(\alpha)$ and the total zero-sum
   multiplicity sum $p^{2b} - (2b + 1)$.
3. **Worked example $(p, b) = (2, 2)$, $c = 5$** (Example 3.3): explicit $A_\alpha$-spectrum
   `Multiset.replicate 7 α + Multiset.replicate 3 (3 * α) + {7 * α - 1} + B(α).charpoly.roots`
   (with `4` quotient eigenvalues) and full combinatorial Laplacian spectrum
   `{0} + Multiset.replicate 8 1 + Multiset.replicate 3 3 + Multiset.replicate 2 7 + {15}`.
4. **Adjacency and signless Laplacian spectra**: specialization to
   $\alpha = 0$ (eigenvalues $0$ and $-1$ with closed-form multiplicity sums
   $p^{2b} - p^b - b$ and $p^b - 1 - b$, plus $\sigma(Q)$) and $Q = 2 A_{1/2}$ (eigenvalues
   $p^i - 1$ for $1 \le i \le b$ and $p^i - 3$ for $b + 1 \le i \le 2b$, plus
   $\sigma(D^\ast + Q)$).
5. **Laplacian integrality and spectrum**: Laplacian integrality and
   closed-form spectrum
   $\{0\} \cup \bigcup_{1 \le i \le 2b,\ i \neq b} \{(p^i - 1)^{[n_i]}\} \cup
   \{(p^b - 1)^{[n_b - 1]}\}$, together with the concrete check `{0, 1, 3}` for
   $\Gamma(\mathbb{Z}_2[X]/\langle X^3 \rangle) \cong P_3$.

## Main declarations

* **Quotient matrices and $2 \times 2$ blocks**
  (`namespace Papers.arxiv_2604_03101.TruncatedPoly`):
  `TruncatedPoly.stratumSize_odd`, `TruncatedPoly.stratumDeg_odd`,
  `TruncatedPoly.adjQuotientMatrix_odd_apply`,
  `TruncatedPoly.convexAdjQuotientMatrix_odd_apply`,
  `TruncatedPoly.convexAdjQuotientMatrix_odd_block11`,
  `TruncatedPoly.convexAdjQuotientMatrix_odd_block12`,
  `TruncatedPoly.convexAdjQuotientMatrix_odd_block21`,
  `TruncatedPoly.convexAdjQuotientMatrix_odd_block22`,
  `TruncatedPoly.sum_stratumSize_sub_one_odd`,
  `TruncatedPoly.sum_stratumSize_sub_one_odd_lower`,
  `TruncatedPoly.sum_stratumSize_sub_one_odd_upper`.
* **$A_\alpha$-spectrum and Example 3.3** (`namespace Papers.arxiv_2604_03101`):
  `convexAdjCharpoly_zeroDivisorGraph_odd`,
  `convexAdjSpectrum_zeroDivisorGraph_odd`,
  `card_roots_charpoly_convexAdjQuotientMatrix_odd`,
  `convexAdjSpectrum_zeroDivisorGraph_two_five`,
  `card_roots_charpoly_convexAdjQuotientMatrix_two_five`,
  `lapSpectrum_zeroDivisorGraph_two_five`.
* **Adjacency, signless Laplacian, and Laplacian spectra** (`namespace Papers.arxiv_2604_03101`):
  `spectrumMultiset_zeroDivisorGraph_odd`,
  `spectrumMultiset_zeroDivisorGraph_odd_closed`,
  `card_roots_charpoly_adjQuotientMatrix_odd`,
  `signlessLapSpectrum_zeroDivisorGraph_odd`,
  `card_roots_charpoly_signlessLapQuotientMatrix_odd`,
  `isLaplacianIntegral_zeroDivisorGraph_odd`,
  `lapSpectrum_zeroDivisorGraph_odd`,
  `lapSpectrum_zeroDivisorGraph_two_three`.

## Source correspondence

`Adjacency_spectra_of_zero_div_graphs_genral_case.tex`
(`arXiv:2604.03101v1`):
* Theorem 3.2: entrywise $Q$ and $B(\alpha)$ formulas, $2 \times 2$
  block decomposition $B^{(11)}, B^{(12)}, B^{(21)}, B^{(22)}$, characteristic polynomial,
  $A_\alpha$-spectrum multiset, and zero-sum multiplicity sum $p^{2b} - (2b + 1)$.
* Example 3.3 ($p = 2, b = 2$, $c = 5$): explicit $A_\alpha$-spectrum and Laplacian spectrum of
  $\Gamma(\mathbb{Z}_2[x] / \langle x^5 \rangle)$.
* Corollary 3.4: adjacency spectrum ($\alpha = 0$) and signless
  Laplacian spectrum ($Q = 2 A_{1/2}$).
* Corollary 3.5: Laplacian integrality and complete Laplacian spectrum
  of $\Gamma(\mathbb{Z}_p[x] / \langle x^{2b + 1} \rangle)$, plus the $(p, b) = (2, 1)$ check.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Polynomial

namespace Papers.arxiv_2604_03101

namespace TruncatedPoly

/-! ### 1. Odd-Exponent Quotient Matrix Entries, $2 \times 2$ Blocks, and Multiplicity Sums -/

/-- For odd exponent $c = 2b + 1$, `stratumSize p (2 * b + 1) i` equals
$(p - 1) p^{2b - (i + 1)}$. -/
theorem stratumSize_odd (p b : ℕ) (i : Fin (2 * b + 1 - 1)) :
    stratumSize p (2 * b + 1) i = (p - 1) * p ^ (2 * b - (i.1 + 1)) := by
  rw [stratumSize_def, show 2 * b + 1 - 2 - i.1 = 2 * b - (i.1 + 1) by omega]

/-- For odd exponent $c = 2b + 1$, `stratumDeg p (2 * b + 1) i` equals $p^{i + 1} - 1$ for
$i + 1 \le b$ and $p^{i + 1} - 2$ for $b + 1 \le i + 1$. -/
theorem stratumDeg_odd (p b : ℕ) (i : Fin (2 * b + 1 - 1)) :
    stratumDeg p (2 * b + 1) i =
      if i.1 + 1 ≤ b then p ^ (i.1 + 1) - 1 else p ^ (i.1 + 1) - 2 := by
  rw [stratumDeg_def]
  have hiff : (2 * (i.1 + 1) < 2 * b + 1) ↔ i.1 + 1 ≤ b := by omega
  simp [hiff]

/-- Four-case entrywise formula for the odd-exponent adjacency quotient matrix $Q$
(`adjQuotientMatrix p (2 * b + 1)`):
* `0` if `i = j` and `i.1 + 1 ≤ b`;
* `(p - 1) * p ^ (2 * b - (i.1 + 1)) - 1` if `i = j` and `b + 1 ≤ i.1 + 1`;
* `(p - 1) * p ^ (2 * b - (j.1 + 1))` if `i ≠ j` and `2 * b + 1 ≤ (i.1 + 1) + (j.1 + 1)`;
* `0` if `i ≠ j` and `(i.1 + 1) + (j.1 + 1) ≤ 2 * b`. -/
theorem adjQuotientMatrix_odd_apply (p b : ℕ) (i j : Fin (2 * b + 1 - 1)) :
    adjQuotientMatrix p (2 * b + 1) i j =
      if i = j then
        (if i.1 + 1 ≤ b then 0
         else (((p - 1) * p ^ (2 * b - (i.1 + 1)) - 1 : ℕ) : ℝ))
      else
        (if 2 * b + 1 ≤ (i.1 + 1) + (j.1 + 1) then
          (((p - 1) * p ^ (2 * b - (j.1 + 1)) : ℕ) : ℝ)
         else 0) := by
  rw [adjQuotientMatrix_apply, stratumSize_odd, stratumSize_odd]
  have hiff : (2 * (i.1 + 1) < 2 * b + 1) ↔ i.1 + 1 ≤ b := by omega
  simp only [hiff]

/-- Four-case entrywise formula for the odd-exponent $A_\alpha$ quotient matrix
$B(\alpha) = \alpha D^\ast + (1 - \alpha) Q$ (`convexAdjQuotientMatrix p (2 * b + 1) α`). -/
theorem convexAdjQuotientMatrix_odd_apply (p b : ℕ) (α : ℝ) (i j : Fin (2 * b + 1 - 1)) :
    convexAdjQuotientMatrix p (2 * b + 1) α i j =
      if i = j then
        (if i.1 + 1 ≤ b then α * (stratumDeg p (2 * b + 1) i : ℝ)
         else α * (stratumDeg p (2 * b + 1) i : ℝ) +
           (1 - α) * (((p - 1) * p ^ (2 * b - (i.1 + 1)) - 1 : ℕ) : ℝ))
      else
        (if 2 * b + 1 ≤ (i.1 + 1) + (j.1 + 1) then
          (1 - α) * (((p - 1) * p ^ (2 * b - (j.1 + 1)) : ℕ) : ℝ)
         else 0) := by
  rw [convexAdjQuotientMatrix_apply, degQuotientMatrix_apply, adjQuotientMatrix_odd_apply]
  split_ifs <;> ring

/-- Top-left $b \times b$ block $B^{(11)}$ of `convexAdjQuotientMatrix p (2 * b + 1) α`
($1 \le i + 1 \le b$, $1 \le j + 1 \le b$): diagonal matrix
$\mathrm{diag}(\alpha d_1, \dots, \alpha d_b)$. -/
theorem convexAdjQuotientMatrix_odd_block11 (p b : ℕ) (α : ℝ) {i j : Fin (2 * b + 1 - 1)}
    (hi : i.1 + 1 ≤ b) (hj : j.1 + 1 ≤ b) :
    convexAdjQuotientMatrix p (2 * b + 1) α i j =
      if i = j then α * (stratumDeg p (2 * b + 1) i : ℝ) else 0 := by
  rw [convexAdjQuotientMatrix_odd_apply]
  have hsum : ¬ (2 * b + 1 ≤ (i.1 + 1) + (j.1 + 1)) := by omega
  simp [hi, hsum]

/-- Top-right $b \times b$ block $B^{(12)}$ of `convexAdjQuotientMatrix p (2 * b + 1) α`
($1 \le i + 1 \le b$, $b + 1 \le j + 1 \le 2b$): anti-lower-triangular block with entries
$(1 - \alpha) n_{j + 1}$ for $(i + 1) + (j + 1) \ge 2b + 1$ and $0$ otherwise. -/
theorem convexAdjQuotientMatrix_odd_block12 (p b : ℕ) (α : ℝ) {i j : Fin (2 * b + 1 - 1)}
    (hi : i.1 + 1 ≤ b) (hj : b + 1 ≤ j.1 + 1) :
    convexAdjQuotientMatrix p (2 * b + 1) α i j =
      if 2 * b + 1 ≤ (i.1 + 1) + (j.1 + 1) then
        (1 - α) * (((p - 1) * p ^ (2 * b - (j.1 + 1)) : ℕ) : ℝ)
      else 0 := by
  have hij : i ≠ j := fun h ↦ by subst h; omega
  rw [convexAdjQuotientMatrix_odd_apply]
  simp [hij]

/-- Bottom-left $b \times b$ block $B^{(21)}$ of `convexAdjQuotientMatrix p (2 * b + 1) α`
($b + 1 \le i + 1 \le 2b$, $1 \le j + 1 \le b$): anti-lower-triangular block with entries
$(1 - \alpha) n_{j + 1}$ for $(i + 1) + (j + 1) \ge 2b + 1$ and $0$ otherwise. -/
theorem convexAdjQuotientMatrix_odd_block21 (p b : ℕ) (α : ℝ) {i j : Fin (2 * b + 1 - 1)}
    (hi : b + 1 ≤ i.1 + 1) (hj : j.1 + 1 ≤ b) :
    convexAdjQuotientMatrix p (2 * b + 1) α i j =
      if 2 * b + 1 ≤ (i.1 + 1) + (j.1 + 1) then
        (1 - α) * (((p - 1) * p ^ (2 * b - (j.1 + 1)) : ℕ) : ℝ)
      else 0 := by
  have hij : i ≠ j := fun h ↦ by subst h; omega
  rw [convexAdjQuotientMatrix_odd_apply]
  simp [hij]

/-- Bottom-right $b \times b$ block $B^{(22)}$ of `convexAdjQuotientMatrix p (2 * b + 1) α`
($b + 1 \le i + 1 \le 2b$, $b + 1 \le j + 1 \le 2b$): diagonal entries
$\alpha d_{i + 1} + (1 - \alpha)(n_{i + 1} - 1)$ and off-diagonal entries
$(1 - \alpha) n_{j + 1}$. -/
theorem convexAdjQuotientMatrix_odd_block22 (p b : ℕ) (α : ℝ) {i j : Fin (2 * b + 1 - 1)}
    (hi : b + 1 ≤ i.1 + 1) (hj : b + 1 ≤ j.1 + 1) :
    convexAdjQuotientMatrix p (2 * b + 1) α i j =
      if i = j then
        α * (stratumDeg p (2 * b + 1) i : ℝ) +
          (1 - α) * (((p - 1) * p ^ (2 * b - (i.1 + 1)) - 1 : ℕ) : ℝ)
      else
        (1 - α) * (((p - 1) * p ^ (2 * b - (j.1 + 1)) : ℕ) : ℝ) := by
  have hnot : ¬ (i.1 + 1 ≤ b) := by omega
  have hsum : 2 * b + 1 ≤ (i.1 + 1) + (j.1 + 1) := by omega
  rw [convexAdjQuotientMatrix_odd_apply]
  simp [hnot, hsum]

private lemma sum_sub_one_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    ∑ i ∈ s, (f i - 1) = (∑ i ∈ s, f i) - s.card := by
  have hadd : (∑ i ∈ s, (f i - 1)) + s.card = ∑ i ∈ s, f i := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hf i hi)
  omega

private lemma one_le_oddStratumSize {p b i : ℕ} [Fact p.Prime] :
    1 ≤ (p - 1) * p ^ (2 * b - i) :=
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

private lemma sum_oddStratumSize_Icc_eq {p b m n : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hn : n ≤ 2 * b) :
    ∑ i ∈ Finset.Icc m n, (p - 1) * p ^ (2 * b - i) =
      ∑ i ∈ Finset.Icc m n, (minDegStratum p (2 * b + 1) i).card :=
  Finset.sum_congr rfl fun _ hi ↦
    (card_minDegStratum_odd (hm.trans (Finset.mem_Icc.mp hi).1)
      ((Finset.mem_Icc.mp hi).2.trans hn)).symm

/-- Total dimension $\dim W = \sum_{i = 1}^{2b} (n_i - 1) = p^{2b} - (2b + 1)$ of the odd-exponent
zero-sum stratum eigenspaces. -/
theorem sum_stratumSize_sub_one_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    ∑ i ∈ Finset.Icc 1 (2 * b), ((p - 1) * p ^ (2 * b - i) - 1) =
      p ^ (2 * b) - (2 * b + 1) := by
  have hsum := sum_card_minDegStratum_Icc (p := p) (c := 2 * b + 1) (m := 1)
    (by omega) (le_refl 1) (by omega)
  rw [Nat.add_sub_cancel] at hsum
  rw [sum_sub_one_nat _ _ (fun _ _ ↦ one_le_oddStratumSize),
    sum_oddStratumSize_Icc_eq (le_refl 1) (le_refl _), hsum, Nat.card_Icc]
  omega

/-- Closed-form lower zero-sum multiplicity sum
$\sum_{i = 1}^b (n_i - 1) = p^{2b} - p^b - b$ (multiplicity of the zero-sum adjacency eigenvalue
`0`). -/
theorem sum_stratumSize_sub_one_odd_lower {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    ∑ i ∈ Finset.Icc 1 b, ((p - 1) * p ^ (2 * b - i) - 1) = p ^ (2 * b) - p ^ b - b := by
  have hcard := card_oddLowerSet (p := p) hb
  rw [oddLowerSet_def,
    Finset.card_biUnion (fun _ _ _ _ hab ↦ disjoint_minDegStratum_of_ne hab)] at hcard
  rw [sum_sub_one_nat _ _ (fun _ _ ↦ one_le_oddStratumSize),
    sum_oddStratumSize_Icc_eq (le_refl 1) (by omega), hcard, Nat.card_Icc]
  omega

/-- Closed-form upper zero-sum multiplicity sum
$\sum_{i = b + 1}^{2b} (n_i - 1) = p^b - 1 - b$ (multiplicity of the zero-sum adjacency eigenvalue
`-1`). -/
theorem sum_stratumSize_sub_one_odd_upper {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    ∑ i ∈ Finset.Icc (b + 1) (2 * b), ((p - 1) * p ^ (2 * b - i) - 1) = p ^ b - 1 - b := by
  have hcard := card_oddUpperSet (p := p) hb
  rw [oddUpperSet_def,
    Finset.card_biUnion (fun _ _ _ _ hab ↦ disjoint_minDegStratum_of_ne hab)] at hcard
  rw [sum_sub_one_nat _ _ (fun _ _ ↦ one_le_oddStratumSize),
    sum_oddStratumSize_Icc_eq (by omega) (le_refl _), hcard, Nat.card_Icc]
  omega

end TruncatedPoly

/-! ### 2. Reindexing Helpers Between `Fin (2 * b + 1 - 1)` and `Finset.Icc` -/

private lemma fin_odd_filter_sum {M : Type*} [AddCommMonoid M] {b : ℕ} (hb : 1 ≤ b)
    (P : ℕ → Prop) [DecidablePred P] (t : Finset ℕ)
    (ht : ∀ m, m ∈ t ↔ 1 ≤ m ∧ m ≤ 2 * b ∧ P m)
    (f : Fin (2 * b + 1 - 1) → M) (g : ℕ → M)
    (hfg : ∀ i : Fin (2 * b + 1 - 1), P (i.1 + 1) → f i = g (i.1 + 1)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * b + 1 - 1) ↦ P (i.1 + 1)), f i) =
      ∑ m ∈ t, g m := by
  refine Finset.sum_nbij' (fun i ↦ i.1 + 1)
    (fun m ↦ ⟨(m - 1) % (2 * b + 1 - 1), Nat.mod_lt _ (by omega)⟩)
    (fun i hi ↦ (ht _).mpr
      ⟨Nat.le_add_left 1 i.1, by have := i.2; omega, (Finset.mem_filter.mp hi).2⟩)
    (fun m hm ↦ by
      rcases (ht m).mp hm with ⟨hm1, hm2, hpm⟩
      have hmod : (m - 1) % (2 * b + 1 - 1) + 1 = m := by
        rw [Nat.mod_eq_of_lt (by omega : m - 1 < 2 * b + 1 - 1)]; omega
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hmod] using hpm)
    (fun i _ ↦ Fin.ext (by dsimp; exact Nat.mod_eq_of_lt i.2))
    (fun m hm ↦ by
      rcases (ht m).mp hm with ⟨hm1, hm2, _⟩
      dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    (fun i hi ↦ hfg i (Finset.mem_filter.mp hi).2)

private lemma fin_odd_filter_prod {M : Type*} [CommMonoid M] {b : ℕ} (hb : 1 ≤ b)
    (P : ℕ → Prop) [DecidablePred P] (t : Finset ℕ)
    (ht : ∀ m, m ∈ t ↔ 1 ≤ m ∧ m ≤ 2 * b ∧ P m)
    (f : Fin (2 * b + 1 - 1) → M) (g : ℕ → M)
    (hfg : ∀ i : Fin (2 * b + 1 - 1), P (i.1 + 1) → f i = g (i.1 + 1)) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * b + 1 - 1) ↦ P (i.1 + 1)), f i) =
      ∏ m ∈ t, g m := by
  refine Finset.prod_nbij' (fun i ↦ i.1 + 1)
    (fun m ↦ ⟨(m - 1) % (2 * b + 1 - 1), Nat.mod_lt _ (by omega)⟩)
    (fun i hi ↦ (ht _).mpr
      ⟨Nat.le_add_left 1 i.1, by have := i.2; omega, (Finset.mem_filter.mp hi).2⟩)
    (fun m hm ↦ by
      rcases (ht m).mp hm with ⟨hm1, hm2, hpm⟩
      have hmod : (m - 1) % (2 * b + 1 - 1) + 1 = m := by
        rw [Nat.mod_eq_of_lt (by omega : m - 1 < 2 * b + 1 - 1)]; omega
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hmod] using hpm)
    (fun i _ ↦ Fin.ext (by dsimp; exact Nat.mod_eq_of_lt i.2))
    (fun m hm ↦ by
      rcases (ht m).mp hm with ⟨hm1, hm2, _⟩
      dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    (fun i hi ↦ hfg i (Finset.mem_filter.mp hi).2)

private lemma fin_odd_split_sum {M : Type*} [AddCommMonoid M] {b : ℕ} (hb : 1 ≤ b)
    (f : Fin (2 * b + 1 - 1) → M) (g₁ g₂ : ℕ → M)
    (h₁ : ∀ i : Fin (2 * b + 1 - 1), i.1 + 1 ≤ b → f i = g₁ (i.1 + 1))
    (h₂ : ∀ i : Fin (2 * b + 1 - 1), b + 1 ≤ i.1 + 1 → f i = g₂ (i.1 + 1)) :
    (∑ i : Fin (2 * b + 1 - 1), f i) =
      (∑ i ∈ Finset.Icc 1 b, g₁ i) + ∑ i ∈ Finset.Icc (b + 1) (2 * b), g₂ i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (2 * b + 1 - 1) ↦ i.1 + 1 ≤ b)]
  congr 1
  · exact fin_odd_filter_sum hb (· ≤ b) (Finset.Icc 1 b)
      (fun m ↦ by simp only [Finset.mem_Icc]; omega) f g₁ h₁
  · exact fin_odd_filter_sum hb (fun m ↦ ¬ m ≤ b) (Finset.Icc (b + 1) (2 * b))
      (fun m ↦ by simp only [Finset.mem_Icc]; omega) f g₂ (fun i hi ↦ h₂ i (by omega))

private lemma fin_odd_split_prod {M : Type*} [CommMonoid M] {b : ℕ} (hb : 1 ≤ b)
    (f : Fin (2 * b + 1 - 1) → M) (g₁ g₂ : ℕ → M)
    (h₁ : ∀ i : Fin (2 * b + 1 - 1), i.1 + 1 ≤ b → f i = g₁ (i.1 + 1))
    (h₂ : ∀ i : Fin (2 * b + 1 - 1), b + 1 ≤ i.1 + 1 → f i = g₂ (i.1 + 1)) :
    (∏ i : Fin (2 * b + 1 - 1), f i) =
      (∏ i ∈ Finset.Icc 1 b, g₁ i) * ∏ i ∈ Finset.Icc (b + 1) (2 * b), g₂ i := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin (2 * b + 1 - 1) ↦ i.1 + 1 ≤ b)]
  congr 1
  · exact fin_odd_filter_prod hb (· ≤ b) (Finset.Icc 1 b)
      (fun m ↦ by simp only [Finset.mem_Icc]; omega) f g₁ h₁
  · exact fin_odd_filter_prod hb (fun m ↦ ¬ m ≤ b) (Finset.Icc (b + 1) (2 * b))
      (fun m ↦ by simp only [Finset.mem_Icc]; omega) f g₂ (fun i hi ↦ h₂ i (by omega))

/-! ### 3. Theorem 3.2: Odd-Exponent $A_\alpha$-Characteristic Polynomial and Spectrum -/

/-- Odd-exponent $A_\alpha$-characteristic polynomial factorization: for every prime `p`, `1 ≤ b`,
and `α : ℝ`, the $A_\alpha$-characteristic polynomial of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))` factors into the lower zero-sum
factors $(X - \alpha(p^i - 1))^{n_i - 1}$ ($1 \le i \le b$), the upper zero-sum factors
$(X - (\alpha(p^i - 1) - 1))^{n_i - 1}$ ($b + 1 \le i \le 2b$), and the characteristic polynomial
of the $2b \times 2b$ quotient matrix `TruncatedPoly.convexAdjQuotientMatrix p (2 * b + 1) α`. -/
theorem convexAdjCharpoly_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) (α : ℝ) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).convexAdjCharpoly α =
      (∏ i ∈ Finset.Icc 1 b,
        (Polynomial.X - Polynomial.C (α * ((p : ℝ) ^ i - 1))) ^
          ((p - 1) * p ^ (2 * b - i) - 1)) *
      (∏ i ∈ Finset.Icc (b + 1) (2 * b),
        (Polynomial.X - Polynomial.C (α * ((p : ℝ) ^ i - 1) - 1)) ^
          ((p - 1) * p ^ (2 * b - i) - 1)) *
      (TruncatedPoly.convexAdjQuotientMatrix p (2 * b + 1) α).charpoly := by
  rw [convexAdjCharpoly_zeroDivisorGraph_truncatedPoly (by omega : 2 ≤ 2 * b + 1) α]
  have hprod :
      (∏ i : Fin (2 * b + 1 - 1),
          (Polynomial.X - Polynomial.C (TruncatedPoly.zeroSumConvexAdjEig p (2 * b + 1) α i)) ^
            (TruncatedPoly.stratumSize p (2 * b + 1) i - 1)) =
        (∏ i ∈ Finset.Icc 1 b,
          (Polynomial.X - Polynomial.C (α * ((p : ℝ) ^ i - 1))) ^
            ((p - 1) * p ^ (2 * b - i) - 1)) *
        (∏ i ∈ Finset.Icc (b + 1) (2 * b),
          (Polynomial.X - Polynomial.C (α * ((p : ℝ) ^ i - 1) - 1)) ^
            ((p - 1) * p ^ (2 * b - i) - 1)) :=
    fin_odd_split_prod hb _ _ _
      (fun i hi ↦ by
        rw [TruncatedPoly.zeroSumConvexAdjEig_def, TruncatedPoly.stratumSize_odd,
          ite_eq_left_iff.mpr fun h ↦ by omega])
      (fun i hi ↦ by
        rw [TruncatedPoly.zeroSumConvexAdjEig_def, TruncatedPoly.stratumSize_odd,
          ite_eq_right_iff.mpr fun h ↦ by omega])
  rw [hprod, mul_comm]

/-- Counting multiplicity, `TruncatedPoly.convexAdjQuotientMatrix p (2 * b + 1) α` has exactly
`2 * b` real eigenvalues. -/
theorem card_roots_charpoly_convexAdjQuotientMatrix_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b)
    (α : ℝ) :
    (TruncatedPoly.convexAdjQuotientMatrix p (2 * b + 1) α).charpoly.roots.card = 2 * b := by
  simpa using card_roots_charpoly_convexAdjQuotientMatrix (p := p) (c := 2 * b + 1) (by omega) α

/-- Odd-exponent $A_\alpha$-spectrum multiset: for every prime `p`, `1 ≤ b`, and `α : ℝ`, the
$A_\alpha$-spectrum of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))` consists of
$\alpha(p^i - 1)$ ($1 \le i \le b$) and $\alpha(p^i - 1) - 1$ ($b + 1 \le i \le 2b$) with
multiplicity $(p - 1) p^{2b - i} - 1$, together with the $2b$ real eigenvalues of
`TruncatedPoly.convexAdjQuotientMatrix p (2 * b + 1) α`. -/
theorem convexAdjSpectrum_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) (α : ℝ) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).convexAdjSpectrum α =
      (∑ i ∈ Finset.Icc 1 b,
        Multiset.replicate ((p - 1) * p ^ (2 * b - i) - 1) (α * ((p : ℝ) ^ i - 1))) +
      (∑ i ∈ Finset.Icc (b + 1) (2 * b),
        Multiset.replicate ((p - 1) * p ^ (2 * b - i) - 1) (α * ((p : ℝ) ^ i - 1) - 1)) +
      (TruncatedPoly.convexAdjQuotientMatrix p (2 * b + 1) α).charpoly.roots := by
  rw [convexAdjSpectrum_zeroDivisorGraph_truncatedPoly (by omega : 2 ≤ 2 * b + 1) α]
  have hsum :
      (∑ i : Fin (2 * b + 1 - 1),
          Multiset.replicate (TruncatedPoly.stratumSize p (2 * b + 1) i - 1)
            (TruncatedPoly.zeroSumConvexAdjEig p (2 * b + 1) α i)) =
        (∑ i ∈ Finset.Icc 1 b,
          Multiset.replicate ((p - 1) * p ^ (2 * b - i) - 1) (α * ((p : ℝ) ^ i - 1))) +
        (∑ i ∈ Finset.Icc (b + 1) (2 * b),
          Multiset.replicate ((p - 1) * p ^ (2 * b - i) - 1) (α * ((p : ℝ) ^ i - 1) - 1)) :=
    fin_odd_split_sum hb _ _ _
      (fun i hi ↦ by
        rw [TruncatedPoly.zeroSumConvexAdjEig_def, TruncatedPoly.stratumSize_odd,
          ite_eq_left_iff.mpr fun h ↦ by omega])
      (fun i hi ↦ by
        rw [TruncatedPoly.zeroSumConvexAdjEig_def, TruncatedPoly.stratumSize_odd,
          ite_eq_right_iff.mpr fun h ↦ by omega])
  rw [hsum, add_comm]

/-! ### 4. Corollary 3.4: Odd-Exponent Adjacency and Signless Laplacian Spectra -/

/-- Counting multiplicity, `TruncatedPoly.adjQuotientMatrix p (2 * b + 1)` has `2 * b` real
eigenvalues. -/
theorem card_roots_charpoly_adjQuotientMatrix_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (TruncatedPoly.adjQuotientMatrix p (2 * b + 1)).charpoly.roots.card = 2 * b := by
  simpa using card_roots_charpoly_adjQuotientMatrix (p := p) (c := 2 * b + 1) (by omega)

/-- Odd-exponent adjacency spectrum: for every prime `p` and `1 ≤ b`, the adjacency spectrum of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))` consists of `0` with multiplicity
$\sum_{i = 1}^b (n_i - 1)$, `-1` with multiplicity $\sum_{i = b + 1}^{2b} (n_i - 1)$, and the
$2b$ real eigenvalues of `TruncatedPoly.adjQuotientMatrix p (2 * b + 1)`. -/
theorem spectrumMultiset_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).spectrumMultiset =
      Multiset.replicate (∑ i ∈ Finset.Icc 1 b, ((p - 1) * p ^ (2 * b - i) - 1)) 0 +
      Multiset.replicate (∑ i ∈ Finset.Icc (b + 1) (2 * b), ((p - 1) * p ^ (2 * b - i) - 1)) (-1) +
      (TruncatedPoly.adjQuotientMatrix p (2 * b + 1)).charpoly.roots := by
  rw [spectrumMultiset_zeroDivisorGraph_truncatedPoly (by omega : 2 ≤ 2 * b + 1),
    fin_odd_filter_sum hb (fun m ↦ 2 * m < 2 * b + 1) (Finset.Icc 1 b)
      (fun m ↦ by simp only [Finset.mem_Icc]; omega) _
      (fun m ↦ (p - 1) * p ^ (2 * b - m) - 1)
      (fun i _ ↦ by rw [TruncatedPoly.stratumSize_odd]),
    fin_odd_filter_sum hb (fun m ↦ 2 * b + 1 ≤ 2 * m) (Finset.Icc (b + 1) (2 * b))
      (fun m ↦ by simp only [Finset.mem_Icc]; omega) _
      (fun m ↦ (p - 1) * p ^ (2 * b - m) - 1)
      (fun i _ ↦ by rw [TruncatedPoly.stratumSize_odd])]
  abel

/-- Closed-form multiplicity version of the odd-exponent adjacency spectrum: `0` occurs with
zero-sum multiplicity $p^{2b} - p^b - b$ and `-1` with zero-sum multiplicity $p^b - 1 - b$,
together with the $2b$ real eigenvalues of `TruncatedPoly.adjQuotientMatrix p (2 * b + 1)`. -/
theorem spectrumMultiset_zeroDivisorGraph_odd_closed {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).spectrumMultiset =
      Multiset.replicate (p ^ (2 * b) - p ^ b - b) 0 +
      Multiset.replicate (p ^ b - 1 - b) (-1) +
      (TruncatedPoly.adjQuotientMatrix p (2 * b + 1)).charpoly.roots := by
  rw [spectrumMultiset_zeroDivisorGraph_odd hb,
    TruncatedPoly.sum_stratumSize_sub_one_odd_lower hb,
    TruncatedPoly.sum_stratumSize_sub_one_odd_upper hb]

/-- Counting multiplicity, `TruncatedPoly.signlessLapQuotientMatrix p (2 * b + 1)` has `2 * b`
real eigenvalues. -/
theorem card_roots_charpoly_signlessLapQuotientMatrix_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (TruncatedPoly.signlessLapQuotientMatrix p (2 * b + 1)).charpoly.roots.card = 2 * b := by
  simpa using card_roots_charpoly_signlessLapQuotientMatrix (p := p) (c := 2 * b + 1) (by omega)

/-- Odd-exponent signless Laplacian spectrum: for every prime `p` and `1 ≤ b`, the signless
Laplacian spectrum of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))` consists of
$p^i - 1$ ($1 \le i \le b$) and $p^i - 3$ ($b + 1 \le i \le 2b$), each with multiplicity
$(p - 1) p^{2b - i} - 1$, together with the $2b$ real eigenvalues of
`TruncatedPoly.signlessLapQuotientMatrix p (2 * b + 1)`. -/
theorem signlessLapSpectrum_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).signlessLapSpectrum =
      (∑ i ∈ Finset.Icc 1 b,
        Multiset.replicate ((p - 1) * p ^ (2 * b - i) - 1) ((p : ℝ) ^ i - 1)) +
      (∑ i ∈ Finset.Icc (b + 1) (2 * b),
        Multiset.replicate ((p - 1) * p ^ (2 * b - i) - 1) ((p : ℝ) ^ i - 3)) +
      (TruncatedPoly.signlessLapQuotientMatrix p (2 * b + 1)).charpoly.roots := by
  rw [signlessLapSpectrum_zeroDivisorGraph_truncatedPoly (by omega : 2 ≤ 2 * b + 1)]
  have hsum :
      (∑ i : Fin (2 * b + 1 - 1),
          Multiset.replicate (TruncatedPoly.stratumSize p (2 * b + 1) i - 1)
            (if 2 * (i.1 + 1) < 2 * b + 1 then (p : ℝ) ^ (i.1 + 1) - 1
             else (p : ℝ) ^ (i.1 + 1) - 3)) =
        (∑ i ∈ Finset.Icc 1 b,
          Multiset.replicate ((p - 1) * p ^ (2 * b - i) - 1) ((p : ℝ) ^ i - 1)) +
        (∑ i ∈ Finset.Icc (b + 1) (2 * b),
          Multiset.replicate ((p - 1) * p ^ (2 * b - i) - 1) ((p : ℝ) ^ i - 3)) :=
    fin_odd_split_sum hb _ _ _
      (fun i hi ↦ by
        rw [TruncatedPoly.stratumSize_odd, ite_eq_left_iff.mpr fun h ↦ by omega])
      (fun i hi ↦ by
        rw [TruncatedPoly.stratumSize_odd, ite_eq_right_iff.mpr fun h ↦ by omega])
  rw [hsum, add_comm]

/-! ### 5. Corollary 3.5: Odd-Exponent Laplacian Integrality and Spectrum -/

/-- Odd-exponent Laplacian integrality: for every prime `p` and `b : ℕ`, the zero-divisor graph of
`TruncatedPoly p (2 * b + 1)` is Laplacian integral. -/
theorem isLaplacianIntegral_zeroDivisorGraph_odd (p b : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsLaplacianIntegral :=
  isLaplacianIntegral_zeroDivisorGraph_truncatedPoly p (2 * b + 1)

/-- Odd-exponent combinatorial Laplacian spectrum: for every prime `p` and `1 ≤ b`, the
combinatorial Laplacian spectrum of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))`
equals
$\{0\} \cup \bigcup_{1 \le i \le 2b,\ i \neq b} \{(p^i - 1)^{[n_i]}\} \cup
\{(p^b - 1)^{[n_b - 1]}\}$ where $n_i = (p - 1) p^{2b - i}$. -/
theorem lapSpectrum_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).lapSpectrum =
      {0} +
        (∑ i ∈ (Finset.Icc 1 (2 * b)).erase b,
          Multiset.replicate ((p - 1) * p ^ (2 * b - i)) ((p : ℝ) ^ i - 1)) +
        Multiset.replicate ((p - 1) * p ^ b - 1) ((p : ℝ) ^ b - 1) := by
  rw [lapSpectrum_zeroDivisorGraph_truncatedPoly (by omega : 2 ≤ 2 * b + 1)]
  have hdiv : (2 * b + 1) / 2 = b := by omega
  have hsum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * b + 1 - 1) ↦ i.1 + 1 ≠ (2 * b + 1) / 2),
          Multiset.replicate (TruncatedPoly.stratumSize p (2 * b + 1) i)
            ((p : ℝ) ^ (i.1 + 1) - 1)) =
        ∑ i ∈ (Finset.Icc 1 (2 * b)).erase b,
          Multiset.replicate ((p - 1) * p ^ (2 * b - i)) ((p : ℝ) ^ i - 1) :=
    fin_odd_filter_sum hb (fun m ↦ m ≠ (2 * b + 1) / 2) ((Finset.Icc 1 (2 * b)).erase b)
      (fun m ↦ by simp only [Finset.mem_erase, Finset.mem_Icc]; omega) _ _
      (fun i _ ↦ by rw [TruncatedPoly.stratumSize_odd])
  have hmid :
      TruncatedPoly.stratumSize p (2 * b + 1) ⟨(2 * b + 1) / 2 - 1, by omega⟩ =
        (p - 1) * p ^ b := by
    rw [TruncatedPoly.stratumSize_odd]
    dsimp only
    rw [show 2 * b - ((2 * b + 1) / 2 - 1 + 1) = b by omega]
  rw [hsum, hmid, hdiv]

/-! ### 6. Example 3.3 (`p = 2, b = 2`) and Path-Graph Check (`p = 2, b = 1`) -/

/-- Counting multiplicity, the $4 \times 4$ quotient matrix
`TruncatedPoly.convexAdjQuotientMatrix 2 5 α` has `4` real eigenvalues. -/
theorem card_roots_charpoly_convexAdjQuotientMatrix_two_five (α : ℝ) :
    (TruncatedPoly.convexAdjQuotientMatrix 2 5 α).charpoly.roots.card = 4 := by
  simpa using card_roots_charpoly_convexAdjQuotientMatrix_odd (p := 2) (b := 2) (by decide) α

/-- Explicit $A_\alpha$-spectrum of $\Gamma(\mathbb{Z}_2[X] / \langle X^5 \rangle)$:
$\alpha$ (multiplicity $7$), $3\alpha$ (multiplicity $3$), $7\alpha - 1$ (multiplicity $1$), and
the four real eigenvalues of `TruncatedPoly.convexAdjQuotientMatrix 2 5 α`. -/
theorem convexAdjSpectrum_zeroDivisorGraph_two_five (α : ℝ) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).convexAdjSpectrum α =
      Multiset.replicate 7 α + Multiset.replicate 3 (3 * α) + {7 * α - 1} +
        (TruncatedPoly.convexAdjQuotientMatrix 2 5 α).charpoly.roots := by
  have h := convexAdjSpectrum_zeroDivisorGraph_odd (p := 2) (b := 2) (by decide) α
  have h12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have h34 : Finset.Icc (2 + 1) (2 * 2) = ({3, 4} : Finset ℕ) := by decide
  rw [show (2 * 2 + 1 : ℕ) = 5 by decide, h12, h34,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)] at h
  have hc1 : (2 - 1) * 2 ^ (2 * 2 - 1) - 1 = 7 := by decide
  have hc2 : (2 - 1) * 2 ^ (2 * 2 - 2) - 1 = 3 := by decide
  have hc3 : (2 - 1) * 2 ^ (2 * 2 - 3) - 1 = 1 := by decide
  have hc4 : (2 - 1) * 2 ^ (2 * 2 - 4) - 1 = 0 := by decide
  have hv1 : α * (((2 : ℕ) : ℝ) ^ 1 - 1) = α := by push_cast; ring
  have hv2 : α * (((2 : ℕ) : ℝ) ^ 2 - 1) = 3 * α := by push_cast; ring
  have hv3 : α * (((2 : ℕ) : ℝ) ^ 3 - 1) - 1 = 7 * α - 1 := by push_cast; ring
  rw [hc1, hc2, hc3, hc4, hv1, hv2, hv3, Multiset.replicate_zero, add_zero,
    Multiset.replicate_one] at h
  exact h

/-- Explicit combinatorial Laplacian spectrum of $\Gamma(\mathbb{Z}_2[X] / \langle X^5 \rangle)$
($p = 2, b = 2$):
`{0} + Multiset.replicate 8 1 + Multiset.replicate 3 3 + Multiset.replicate 2 7 + {15}`. -/
theorem lapSpectrum_zeroDivisorGraph_two_five :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).lapSpectrum =
      {0} + Multiset.replicate 8 1 + Multiset.replicate 3 3 + Multiset.replicate 2 7 + {15} := by
  have h := lapSpectrum_zeroDivisorGraph_odd (p := 2) (b := 2) (by decide)
  have hset : (Finset.Icc 1 (2 * 2)).erase 2 = ({1, 3, 4} : Finset ℕ) := by decide
  rw [show (2 * 2 + 1 : ℕ) = 5 by decide, hset,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)] at h
  have hc1 : (2 - 1) * 2 ^ (2 * 2 - 1) = 8 := by decide
  have hc2 : (2 - 1) * 2 ^ 2 - 1 = 3 := by decide
  have hc3 : (2 - 1) * 2 ^ (2 * 2 - 3) = 2 := by decide
  have hc4 : (2 - 1) * 2 ^ (2 * 2 - 4) = 1 := by decide
  have hv1 : ((2 : ℕ) : ℝ) ^ 1 - 1 = 1 := by norm_num
  have hv2 : ((2 : ℕ) : ℝ) ^ 2 - 1 = 3 := by norm_num
  have hv3 : ((2 : ℕ) : ℝ) ^ 3 - 1 = 7 := by norm_num
  have hv4 : ((2 : ℕ) : ℝ) ^ 4 - 1 = 15 := by norm_num
  rw [hc1, hc2, hc3, hc4, hv1, hv2, hv3, hv4, Multiset.replicate_one] at h
  rw [h]
  abel

/-- Concrete check at $(p, b) = (2, 1)$ ($c = 3$): the Laplacian spectrum of
$\Gamma(\mathbb{Z}_2[X] / \langle X^3 \rangle) \cong P_3$ equals `{0, 1, 3}`. -/
theorem lapSpectrum_zeroDivisorGraph_two_three :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).lapSpectrum = {0, 1, 3} := by
  have h := lapSpectrum_zeroDivisorGraph_odd (p := 2) (b := 1) (le_refl 1)
  have hset : (Finset.Icc 1 (2 * 1)).erase 1 = ({2} : Finset ℕ) := by decide
  rw [show (2 * 1 + 1 : ℕ) = 3 by decide, hset, Finset.sum_singleton] at h
  have hc1 : (2 - 1) * 2 ^ 1 - 1 = 1 := by decide
  have hc2 : (2 - 1) * 2 ^ (2 * 1 - 2) = 1 := by decide
  have hv1 : ((2 : ℕ) : ℝ) ^ 1 - 1 = 1 := by norm_num
  have hv2 : ((2 : ℕ) : ℝ) ^ 2 - 1 = 3 := by norm_num
  rw [hc1, hc2, hv1, hv2, Multiset.replicate_one, Multiset.replicate_one] at h
  rw [h, add_assoc, add_comm ({3} : Multiset ℝ) {1}]
  change ({0} + ({1} + {3}) : Multiset ℝ) = 0 ::ₘ 1 ::ₘ {3}
  simp only [Multiset.singleton_add]

end Papers.arxiv_2604_03101
