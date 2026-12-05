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
public import Papers.arxiv_2604_03101.OddStructure
public import Papers.arxiv_2604_03101.TruncatedSpectra

/-!
# Distance Laplacian Spectra and Integrality for Zero-Divisor Graphs of Truncated Polynomial Rings

This module formalizes Section 4 (`Comments`) of `arXiv:2604.03101v1`, deriving the exact distance
Laplacian spectra and proving distance Laplacian integrality for the zero-divisor graph
$\Gamma(\mathbb{Z}_p[X] / \langle X^c \rangle)$ (`SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)`)
for every prime $p$ and every exponent $c \in \mathbb{N}$:

1. **Aouchiche–Hansen diameter $\le 2$ theorem**: for every finite connected
   simple graph $G$ with $\mathrm{diam}(G) \le 2$, the ordered distance Laplacian eigenvalues
   satisfy $\partial_i^L = 2|V| - \lambda_{|V| - 2 - i}^L > 0$ ($0 \le i < |V| - 1$) and
   $\partial_{|V| - 1}^L = 0$, the spectrum multiset satisfies
   $\sigma(D^L(G)) = \{0\} + (\sigma(L(G)) \setminus \{0\}) \mapsto (2|V| - \cdot)$, and for every
   index $i$ with $i + 1 < |V|$, the eigenspace of $\lambda_i^L$ coincides with the distance
   Laplacian eigenspace of $2|V| - \lambda_i^L$ (repaired index from `\label{ah lemma}`).
2. **Unified and parity-split distance Laplacian spectra**: closed-form distance Laplacian
   spectrum multisets for `TruncatedPoly p c` ($c \ge 2$), the even-exponent family
   `TruncatedPoly p (2 * b)` ($b \ge 1$), and the odd-exponent family
   `TruncatedPoly p (2 * b + 1)` ($b \ge 1$), together with the explicit matrix identity
   $D^L(\Gamma(R)) = 2(p^{c - 1} - 1) I - L(\Gamma(R)) - 2 J$ and vertex transmission formula.
3. **Distance Laplacian integrality**:
   `SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` is distance Laplacian integral for every
   prime $p$ and all $c \in \mathbb{N}$, with explicit even and odd corollaries.
4. **Concrete benchmarks**: exact distance Laplacian spectra at $(p, c) = (2, 2)$, $(3, 2)$,
   $(2, 3)$, $(2, 4)$, $(2, 5)$, and $(2, 6)$.

## Main declarations

* **Aouchiche–Hansen diameter `≤ 2` theorem**:
  `aouchiche_hansen_diam_le_two`.
* **Unified and parity-split distance Laplacian spectra**:
  `transmission_zeroDivisorGraph_truncatedPoly`, `distLapMatrix_zeroDivisorGraph_truncatedPoly`,
  `distLapSpectrum_zeroDivisorGraph_truncatedPoly`, `zero_mem_distLapSpectrum_truncatedPoly`,
  `distLapSpectrum_zeroDivisorGraph_even`, `zero_mem_distLapSpectrum_zeroDivisorGraph_even`,
  `distLapSpectrum_zeroDivisorGraph_odd`, `zero_mem_distLapSpectrum_zeroDivisorGraph_odd`.
* **Distance Laplacian integrality**:
  `isDistLapIntegral_zeroDivisorGraph_truncatedPoly`,
  `isDistLapIntegral_zeroDivisorGraph_even`, `isDistLapIntegral_zeroDivisorGraph_odd`.
* **Concrete benchmarks**:
  `distLapSpectrum_zeroDivisorGraph_two_two`, `distLapSpectrum_zeroDivisorGraph_three_two`,
  `distLapSpectrum_zeroDivisorGraph_two_three`, `distLapSpectrum_zeroDivisorGraph_two_four`,
  `distLapSpectrum_zeroDivisorGraph_two_five`, `distLapSpectrum_zeroDivisorGraph_two_six`.

## Source correspondence

`Adjacency_spectra_of_zero_div_graphs_genral_case.tex`
(`arXiv:2604.03101v1`):
* Section 4 (`Comments`), Lemma 4.1 (`\label{ah lemma}`, L1768–1770):
  `aouchiche_hansen_diam_le_two` (combining the component theorems in
  `PaperLib.Combinatorics.DistanceSpectrum.DiameterTwo`).
* Section 4 even-exponent distance Laplacian spectrum (L1773–1807):
  `distLapSpectrum_zeroDivisorGraph_even` (repaired display).
* Section 4 odd-exponent distance Laplacian spectrum (L1815–1830):
  `distLapSpectrum_zeroDivisorGraph_odd` (repaired display).
* Section 4 Corollary 4.2 (`\label{cor distance}`, L1833–1835):
  `isDistLapIntegral_zeroDivisorGraph_truncatedPoly`, `isDistLapIntegral_zeroDivisorGraph_even`,
  and `isDistLapIntegral_zeroDivisorGraph_odd`.

## Formalization Notes

* In Lemma 4.1 (`\label{ah lemma}`, L1769, `arXiv:2604.03101v1`), the closing sentence states that
  the eigenspaces of $\lambda_i^L$ and $2n - \lambda_{n - i}^L$ coincide for
  $i \in \{1, \dots, n - 1\}$; the matching distance Laplacian eigenvalue is $2n - \lambda_i^L$
  ($= \partial_{n - i}^L$), not $2n - \lambda_{n - i}^L$ ($= \partial_i^L$). We formalize the
  repaired correspondence here and provide explicit counterexamples in `Errata.lean`.
* In Section 4 even displays (L1787–1807, `arXiv:2604.03101v1`), the zero Laplacian eigenvalue is
  both retained as $\{0\}$ and mapped to $\{2n - 0\} = \{2p^{2b - 1} - 2\}$, producing $n + 1$
  eigenvalues and a spurious entry $2p^{2b - 1} - 2$. `distLapSpectrum_zeroDivisorGraph_even`
  formalizes the exact spectrum without $\{2p^{2b - 1} - 2\}$.
* In Section 4 odd displays (L1820–1830, `arXiv:2604.03101v1`), the zero Laplacian eigenvalue is
  mapped to $\{2n - 0\} = \{2p^{2b} - 2\}$ and $\{0\}$ is omitted.
  `distLapSpectrum_zeroDivisorGraph_odd` formalizes the exact spectrum with $\{0\}$ in place of
  $\{2p^{2b} - 2\}$.
-/

public section

namespace Papers.arxiv_2604_03101

/-! ### 1. Lemma 4.1: Aouchiche–Hansen Theorem for Diameter at Most Two -/

section AouchicheHansen

/-- **Aouchiche–Hansen theorem for graphs of diameter at most two**: bundles the ordered
eigenvalue formula, terminal zero eigenvalue, strict positivity of all remaining eigenvalues,
multiset spectrum transformation, and repaired eigenspace equality. -/
theorem aouchiche_hansen_diam_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    (∀ (i : Fin (Fintype.card V)) (hi : i.1 + 1 < Fintype.card V),
        (G.isHermitian_distLapMatrix ℝ).eigenvalues₀ i =
          2 * (Fintype.card V : ℝ) -
            (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2 - i.1, by omega⟩) ∧
    ((G.isHermitian_distLapMatrix ℝ).eigenvalues₀
        ⟨Fintype.card V - 1,
          Nat.sub_lt (Fintype.card_pos_iff.mpr hG.nonempty) Nat.zero_lt_one⟩ = 0) ∧
    (∀ (i : Fin (Fintype.card V)), i.1 + 1 < Fintype.card V →
        0 < (G.isHermitian_distLapMatrix ℝ).eigenvalues₀ i) ∧
    (G.distLapSpectrum =
        {0} + (G.lapSpectrum.erase 0).map (fun μ ↦ 2 * (Fintype.card V : ℝ) - μ)) ∧
    (∀ (i : Fin (Fintype.card V)), i.1 + 1 < Fintype.card V →
        G.lapEigenspace ((G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) =
          G.distLapEigenspace
            (2 * (Fintype.card V : ℝ) - (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i)) :=
  ⟨fun _ hi ↦ hG.eigenvalues₀_distLapMatrix_of_diam_le_two hdiam hi,
    hG.eigenvalues₀_distLapMatrix_last_of_diam_le_two hdiam,
    fun _ hi ↦ hG.eigenvalues₀_distLapMatrix_pos_of_diam_le_two hdiam hi,
    hG.distLapSpectrum_eq_of_diam_le_two hdiam,
    fun _ hi ↦ hG.lapEigenspace_eigenvalues₀_eq_distLapEigenspace_of_diam_le_two hdiam hi⟩

end AouchicheHansen

/-! ### 2. Unified and Parity-Split Distance Laplacian Spectra -/

private lemma multiset_map_finset_sum {ι α β : Type*} (s : Finset ι) (g : ι → Multiset α)
    (f : α → β) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih => rw [Finset.sum_cons, Finset.sum_cons, Multiset.map_add, ih]

private lemma cast_card_nonZeroZeroDivisors_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 1 ≤ c) :
    (Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly p c)) : ℝ) =
      (p : ℝ) ^ (c - 1) - 1 := by
  rw [card_nonZeroZeroDivisors_truncatedPoly hc]
  have hp1 : 1 ≤ p ^ (c - 1) := Nat.one_le_pow (c - 1) p (Fact.out : p.Prime).pos
  rw [Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]

private lemma sum_filter_fin_eq_sum_erase_Icc {α : Type*} [AddCommMonoid α] {c : ℕ}
    (f : ℕ → α) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ i.1 + 1 ≠ c / 2), f (i.1 + 1)) =
      ∑ k ∈ (Finset.Icc 1 (c - 1)).erase (c / 2), f k := by
  refine Finset.sum_nbij (fun i : Fin (c - 1) ↦ i.1 + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_erase, Finset.mem_Icc]
    exact ⟨hi, by omega, by omega⟩
  · intro i _ j _ hij
    dsimp only at hij
    exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro _ _
    rfl

/-- Vertex transmission formula for `SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` (`p` prime,
`2 ≤ c`): every vertex `v` has transmission `2 * p ^ (c - 1) - 4 - degree v`. -/
theorem transmission_zeroDivisorGraph_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c)
    (v : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).transmission v : ℝ) =
      2 * (p : ℝ) ^ (c - 1) - 4 -
        ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).degree v : ℝ) := by
  rw [(zeroDivisorGraph_truncatedPoly_connected hc).transmission_eq_of_diam_le_two
    (zeroDivisorGraph_truncatedPoly_diam_le_two hc) v,
    cast_card_nonZeroZeroDivisors_truncatedPoly (by omega)]
  ring

/-- Distance Laplacian matrix identity for `SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)`
(`p` prime, `2 ≤ c`): `D^L(Γ(R)) = 2(p^{c - 1} - 1) • I - L(Γ(R)) - 2 • J`. -/
theorem distLapMatrix_zeroDivisorGraph_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).distLapMatrix ℝ =
      (2 * ((p : ℝ) ^ (c - 1) - 1)) •
          (1 : Matrix (Ring.nonZeroZeroDivisors (TruncatedPoly p c))
            (Ring.nonZeroZeroDivisors (TruncatedPoly p c)) ℝ) -
        (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).lapMatrix ℝ -
        (2 : ℝ) • Matrix.of
          (fun _ _ : Ring.nonZeroZeroDivisors (TruncatedPoly p c) ↦ (1 : ℝ)) := by
  rw [(zeroDivisorGraph_truncatedPoly_connected hc).distLapMatrix_eq_of_diam_le_two
    (zeroDivisorGraph_truncatedPoly_diam_le_two hc),
    cast_card_nonZeroZeroDivisors_truncatedPoly (by omega)]

/-- **Unified closed-form distance Laplacian spectrum** of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` for every prime `p` and `2 ≤ c`. -/
theorem distLapSpectrum_zeroDivisorGraph_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).distLapSpectrum =
      {0} +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ i.1 + 1 ≠ c / 2),
          Multiset.replicate (TruncatedPoly.stratumSize p c i)
            (2 * (p : ℝ) ^ (c - 1) - (p : ℝ) ^ (i.1 + 1) - 1)) +
        Multiset.replicate (TruncatedPoly.stratumSize p c ⟨c / 2 - 1, by omega⟩ - 1)
          (2 * (p : ℝ) ^ (c - 1) - (p : ℝ) ^ (c / 2) - 1) := by
  rw [(zeroDivisorGraph_truncatedPoly_connected hc).distLapSpectrum_eq_of_diam_le_two
      (zeroDivisorGraph_truncatedPoly_diam_le_two hc),
    lapSpectrum_zeroDivisorGraph_truncatedPoly hc,
    cast_card_nonZeroZeroDivisors_truncatedPoly (by omega)]
  have her :
      ({0} +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ i.1 + 1 ≠ c / 2),
            Multiset.replicate (TruncatedPoly.stratumSize p c i) ((p : ℝ) ^ (i.1 + 1) - 1)) +
          Multiset.replicate (TruncatedPoly.stratumSize p c ⟨c / 2 - 1, by omega⟩ - 1)
            ((p : ℝ) ^ (c / 2) - 1)).erase (0 : ℝ) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ i.1 + 1 ≠ c / 2),
          Multiset.replicate (TruncatedPoly.stratumSize p c i) ((p : ℝ) ^ (i.1 + 1) - 1)) +
        Multiset.replicate (TruncatedPoly.stratumSize p c ⟨c / 2 - 1, by omega⟩ - 1)
          ((p : ℝ) ^ (c / 2) - 1) := by
    rw [add_assoc, Multiset.singleton_add, Multiset.erase_cons_head]
  rw [her, Multiset.map_add, multiset_map_finset_sum, Multiset.map_replicate, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Multiset.map_replicate]
    congr 1
    ring
  · congr 1
    ring

/-- Zero belongs to the distance Laplacian spectrum of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` for every prime `p` and `2 ≤ c`. -/
theorem zero_mem_distLapSpectrum_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (0 : ℝ) ∈ (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).distLapSpectrum := by
  rw [distLapSpectrum_zeroDivisorGraph_truncatedPoly hc]
  exact Multiset.mem_add.mpr
    (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self 0))))

/-- **Even-exponent distance Laplacian spectrum** (`p` prime, `1 ≤ b`): exact closed-form distance
Laplacian spectrum of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))`, removing the
spurious extra entry `2 * p ^ (2 * b - 1) - 2`. -/
theorem distLapSpectrum_zeroDivisorGraph_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).distLapSpectrum =
      {0} +
        (∑ i ∈ (Finset.Icc 1 (2 * b - 1)).erase b,
          Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - i))
            (2 * (p : ℝ) ^ (2 * b - 1) - (p : ℝ) ^ i - 1)) +
        Multiset.replicate ((p - 1) * p ^ (b - 1) - 1)
          (2 * (p : ℝ) ^ (2 * b - 1) - (p : ℝ) ^ b - 1) := by
  have hc : 2 ≤ 2 * b := by omega
  have hdiv : 2 * b / 2 = b := by omega
  rw [distLapSpectrum_zeroDivisorGraph_truncatedPoly hc]
  have hsum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * b - 1) ↦ i.1 + 1 ≠ 2 * b / 2),
          Multiset.replicate (TruncatedPoly.stratumSize p (2 * b) i)
            (2 * (p : ℝ) ^ (2 * b - 1) - (p : ℝ) ^ (i.1 + 1) - 1)) =
        ∑ k ∈ (Finset.Icc 1 (2 * b - 1)).erase b,
          Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - k))
            (2 * (p : ℝ) ^ (2 * b - 1) - (p : ℝ) ^ k - 1) := by
    have hcongr :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * b - 1) ↦ i.1 + 1 ≠ 2 * b / 2),
            Multiset.replicate (TruncatedPoly.stratumSize p (2 * b) i)
              (2 * (p : ℝ) ^ (2 * b - 1) - (p : ℝ) ^ (i.1 + 1) - 1)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * b - 1) ↦ i.1 + 1 ≠ 2 * b / 2),
            Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - (i.1 + 1)))
              (2 * (p : ℝ) ^ (2 * b - 1) - (p : ℝ) ^ (i.1 + 1) - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TruncatedPoly.stratumSize_def, show 2 * b - 2 - i.1 = 2 * b - 1 - (i.1 + 1) by omega]
    rw [hcongr, sum_filter_fin_eq_sum_erase_Icc (c := 2 * b)
      (fun k ↦ Multiset.replicate ((p - 1) * p ^ (2 * b - 1 - k))
        (2 * (p : ℝ) ^ (2 * b - 1) - (p : ℝ) ^ k - 1)), hdiv]
  have hmid :
      TruncatedPoly.stratumSize p (2 * b) ⟨2 * b / 2 - 1, by omega⟩ =
        (p - 1) * p ^ (b - 1) := by
    rw [TruncatedPoly.stratumSize_def, show 2 * b - 2 - (2 * b / 2 - 1) = b - 1 by omega]
  rw [hsum, hmid, hdiv]

/-- Zero belongs to the distance Laplacian spectrum of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` for every prime `p` and `1 ≤ b`. -/
theorem zero_mem_distLapSpectrum_zeroDivisorGraph_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (0 : ℝ) ∈ (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).distLapSpectrum :=
  zero_mem_distLapSpectrum_truncatedPoly (by omega)

/-- **Odd-exponent distance Laplacian spectrum** (`p` prime, `1 ≤ b`): exact closed-form distance
Laplacian spectrum of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))`, restoring the
zero eigenvalue `{0}` in place of `{2 * p ^ (2 * b) - 2}`. -/
theorem distLapSpectrum_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).distLapSpectrum =
      {0} +
        (∑ i ∈ (Finset.Icc 1 (2 * b)).erase b,
          Multiset.replicate ((p - 1) * p ^ (2 * b - i))
            (2 * (p : ℝ) ^ (2 * b) - (p : ℝ) ^ i - 1)) +
        Multiset.replicate ((p - 1) * p ^ b - 1)
          (2 * (p : ℝ) ^ (2 * b) - (p : ℝ) ^ b - 1) := by
  have hc : 2 ≤ 2 * b + 1 := by omega
  have hdiv : (2 * b + 1) / 2 = b := by omega
  have hsub : 2 * b + 1 - 1 = 2 * b := Nat.add_sub_cancel (2 * b) 1
  rw [distLapSpectrum_zeroDivisorGraph_truncatedPoly hc]
  have hsum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * b + 1 - 1) ↦ i.1 + 1 ≠ (2 * b + 1) / 2),
          Multiset.replicate (TruncatedPoly.stratumSize p (2 * b + 1) i)
            (2 * (p : ℝ) ^ (2 * b + 1 - 1) - (p : ℝ) ^ (i.1 + 1) - 1)) =
        ∑ k ∈ (Finset.Icc 1 (2 * b)).erase b,
          Multiset.replicate ((p - 1) * p ^ (2 * b - k))
            (2 * (p : ℝ) ^ (2 * b) - (p : ℝ) ^ k - 1) := by
    have hcongr :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * b + 1 - 1) ↦ i.1 + 1 ≠ (2 * b + 1) / 2),
            Multiset.replicate (TruncatedPoly.stratumSize p (2 * b + 1) i)
              (2 * (p : ℝ) ^ (2 * b + 1 - 1) - (p : ℝ) ^ (i.1 + 1) - 1)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * b + 1 - 1) ↦ i.1 + 1 ≠ (2 * b + 1) / 2),
            Multiset.replicate ((p - 1) * p ^ (2 * b - (i.1 + 1)))
              (2 * (p : ℝ) ^ (2 * b) - (p : ℝ) ^ (i.1 + 1) - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TruncatedPoly.stratumSize_def]
      refine congrArg₂ Multiset.replicate (by congr 1; congr 1; omega) ?_
      simp only [hsub]
    rw [hcongr, sum_filter_fin_eq_sum_erase_Icc (c := 2 * b + 1)
      (fun k ↦ Multiset.replicate ((p - 1) * p ^ (2 * b - k))
        (2 * (p : ℝ) ^ (2 * b) - (p : ℝ) ^ k - 1)), hsub, hdiv]
  have hmid :
      TruncatedPoly.stratumSize p (2 * b + 1) ⟨(2 * b + 1) / 2 - 1, by omega⟩ =
        (p - 1) * p ^ b := by
    rw [TruncatedPoly.stratumSize_def,
      show 2 * b + 1 - 2 - ((2 * b + 1) / 2 - 1) = b by omega]
  rw [hsum, hmid, hsub, hdiv]

/-- Zero belongs to the distance Laplacian spectrum of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))` for every prime `p` and `1 ≤ b`. -/
theorem zero_mem_distLapSpectrum_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (0 : ℝ) ∈ (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).distLapSpectrum :=
  zero_mem_distLapSpectrum_truncatedPoly (by omega)

/-! ### 3. Corollary 4.2: Distance Laplacian Integrality -/

/-- **Distance Laplacian integrality for truncated polynomial rings**: for every prime `p` and
every `c : ℕ`, the zero-divisor graph `SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` is
distance Laplacian integral. -/
theorem isDistLapIntegral_zeroDivisorGraph_truncatedPoly (p c : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).IsDistLapIntegral := by
  by_cases hc : c ≤ 1
  · have : IsEmpty (Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :=
      isEmpty_nonZeroZeroDivisors_truncatedPoly_of_le_one hc
    exact SimpleGraph.isDistLapIntegral_of_isEmpty _
  · have hc2 : 2 ≤ c := by omega
    have hiff :=
      SimpleGraph.Connected.isDistLapIntegral_iff_isLaplacianIntegral_of_diam_le_two
        (zeroDivisorGraph_truncatedPoly_connected (p := p) hc2)
        (zeroDivisorGraph_truncatedPoly_diam_le_two (p := p) hc2)
    exact hiff.mpr (isLaplacianIntegral_zeroDivisorGraph_truncatedPoly p c)

/-- **Even-exponent distance Laplacian integrality**: for every prime `p` and every `b : ℕ`,
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` is distance Laplacian integral. -/
theorem isDistLapIntegral_zeroDivisorGraph_even (p b : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).IsDistLapIntegral :=
  isDistLapIntegral_zeroDivisorGraph_truncatedPoly p (2 * b)

/-- **Odd-exponent distance Laplacian integrality**: for every prime `p` and every `b : ℕ`,
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))` is distance Laplacian integral. -/
theorem isDistLapIntegral_zeroDivisorGraph_odd (p b : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsDistLapIntegral :=
  isDistLapIntegral_zeroDivisorGraph_truncatedPoly p (2 * b + 1)

/-! ### 4. Concrete Distance Laplacian Spectrum Benchmarks -/

/-- Concrete benchmark (`p = 2, c = 2`, $K_1$): the distance Laplacian spectrum of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)` is `{0}`. -/
theorem distLapSpectrum_zeroDivisorGraph_two_two :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)).distLapSpectrum = {0} := by
  rw [distLapSpectrum_zeroDivisorGraph_even (p := 2) (b := 1) (le_refl 1)]
  rw [show (Finset.Icc 1 (2 * 1 - 1)).erase 1 = ∅ by decide]
  simp

/-- Concrete benchmark (`p = 3, c = 2`, $K_2$): the distance Laplacian spectrum of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly 3 2)` is `{2, 0}`. -/
theorem distLapSpectrum_zeroDivisorGraph_three_two :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 3 2)).distLapSpectrum = {2, 0} := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [distLapSpectrum_zeroDivisorGraph_even (p := 3) (b := 1) (le_refl 1)]
  rw [show (Finset.Icc 1 (2 * 1 - 1)).erase 1 = ∅ by decide]
  simp only [Finset.sum_empty, add_zero, Nat.reduceSub, pow_zero, mul_one, Nat.cast_ofNat,
    pow_one, Multiset.replicate_one]
  rw [show (2 : ℝ) * 3 - 3 - 1 = 2 by norm_num]
  change ({0} : Multiset ℝ) + {2} = (2 : ℝ) ::ₘ {0}
  rw [add_comm, Multiset.singleton_add]

/-- Concrete benchmark (`p = 2, c = 3`, $P_3$): the distance Laplacian spectrum of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)` is `{5, 3, 0}`. -/
theorem distLapSpectrum_zeroDivisorGraph_two_three :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).distLapSpectrum = {5, 3, 0} :=
  zeroDivisorGraphTwoThreeIsoPathGraphThree.distLapSpectrum_eq.trans
    SimpleGraph.distLapSpectrum_pathGraph_three

/-- Concrete benchmark (`p = 2, c = 4`, $b = 2$ even, 7 vertices): the distance Laplacian spectrum
of `SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 4)` is
`{0} + Multiset.replicate 4 13 + {11} + {7}`. -/
theorem distLapSpectrum_zeroDivisorGraph_two_four :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 4)).distLapSpectrum =
      {0} + Multiset.replicate 4 13 + {11} + {7} := by
  rw [distLapSpectrum_zeroDivisorGraph_even (p := 2) (b := 2) (by decide)]
  rw [show (Finset.Icc 1 (2 * 2 - 1)).erase 2 = {1, 3} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
  have h1 : (2 - 1) * 2 ^ (2 * 2 - 1 - 1) = 4 := by decide
  have h3 : (2 - 1) * 2 ^ (2 * 2 - 1 - 3) = 1 := by decide
  have h2 : (2 - 1) * 2 ^ (2 - 1) - 1 = 1 := by decide
  rw [h1, h3, h2, Multiset.replicate_one, Multiset.replicate_one, Nat.cast_ofNat,
    show (2 : ℝ) * (2 : ℝ) ^ (2 * 2 - 1) - (2 : ℝ) ^ 1 - 1 = 13 by norm_num,
    show (2 : ℝ) * (2 : ℝ) ^ (2 * 2 - 1) - (2 : ℝ) ^ 3 - 1 = 7 by norm_num,
    show (2 : ℝ) * (2 : ℝ) ^ (2 * 2 - 1) - (2 : ℝ) ^ 2 - 1 = 11 by norm_num]
  ac_rfl

/-- Concrete benchmark (`p = 2, c = 5`, $b = 2$ odd, 15 vertices): the distance Laplacian spectrum
of `SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)` is
`{0} + Multiset.replicate 8 29 + Multiset.replicate 3 27 + Multiset.replicate 2 23 + {15}`. -/
theorem distLapSpectrum_zeroDivisorGraph_two_five :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).distLapSpectrum =
      {0} + Multiset.replicate 8 29 + Multiset.replicate 3 27 + Multiset.replicate 2 23 + {15} := by
  rw [distLapSpectrum_zeroDivisorGraph_odd (p := 2) (b := 2) (by decide)]
  rw [show (Finset.Icc 1 (2 * 2)).erase 2 = {1, 3, 4} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
  have h1 : (2 - 1) * 2 ^ (2 * 2 - 1) = 8 := by decide
  have h3 : (2 - 1) * 2 ^ (2 * 2 - 3) = 2 := by decide
  have h4 : (2 - 1) * 2 ^ (2 * 2 - 4) = 1 := by decide
  have h2 : (2 - 1) * 2 ^ 2 - 1 = 3 := by decide
  rw [h1, h3, h4, h2, Multiset.replicate_one, Nat.cast_ofNat,
    show (2 : ℝ) * (2 : ℝ) ^ (2 * 2) - (2 : ℝ) ^ 1 - 1 = 29 by norm_num,
    show (2 : ℝ) * (2 : ℝ) ^ (2 * 2) - (2 : ℝ) ^ 3 - 1 = 23 by norm_num,
    show (2 : ℝ) * (2 : ℝ) ^ (2 * 2) - (2 : ℝ) ^ 4 - 1 = 15 by norm_num,
    show (2 : ℝ) * (2 : ℝ) ^ (2 * 2) - (2 : ℝ) ^ 2 - 1 = 27 by norm_num]
  ac_rfl

/-- Concrete benchmark (`p = 2, c = 6`, $b = 3$ even, 31 vertices): the distance Laplacian spectrum
of `SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)` is
`{0} + Multiset.replicate 16 61 + Multiset.replicate 8 59 + Multiset.replicate 3 55 +
Multiset.replicate 2 47 + {31}`. -/
theorem distLapSpectrum_zeroDivisorGraph_two_six :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).distLapSpectrum =
      {0} + Multiset.replicate 16 61 + Multiset.replicate 8 59 + Multiset.replicate 3 55 +
        Multiset.replicate 2 47 + {31} := by
  rw [distLapSpectrum_zeroDivisorGraph_even (p := 2) (b := 3) (by decide)]
  rw [show (Finset.Icc 1 (2 * 3 - 1)).erase 3 = {1, 2, 4, 5} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_pair (by decide : (4 : ℕ) ≠ 5)]
  have h1 : (2 - 1) * 2 ^ (2 * 3 - 1 - 1) = 16 := by decide
  have h2 : (2 - 1) * 2 ^ (2 * 3 - 1 - 2) = 8 := by decide
  have h4 : (2 - 1) * 2 ^ (2 * 3 - 1 - 4) = 2 := by decide
  have h5 : (2 - 1) * 2 ^ (2 * 3 - 1 - 5) = 1 := by decide
  have h3 : (2 - 1) * 2 ^ (3 - 1) - 1 = 3 := by decide
  rw [h1, h2, h4, h5, h3, Multiset.replicate_one, Nat.cast_ofNat,
    show (2 : ℝ) * (2 : ℝ) ^ (2 * 3 - 1) - (2 : ℝ) ^ 1 - 1 = 61 by norm_num,
    show (2 : ℝ) * (2 : ℝ) ^ (2 * 3 - 1) - (2 : ℝ) ^ 2 - 1 = 59 by norm_num,
    show (2 : ℝ) * (2 : ℝ) ^ (2 * 3 - 1) - (2 : ℝ) ^ 4 - 1 = 47 by norm_num,
    show (2 : ℝ) * (2 : ℝ) ^ (2 * 3 - 1) - (2 : ℝ) ^ 5 - 1 = 31 by norm_num,
    show (2 : ℝ) * (2 : ℝ) ^ (2 * 3 - 1) - (2 : ℝ) ^ 3 - 1 = 55 by norm_num]
  ac_rfl

end Papers.arxiv_2604_03101
