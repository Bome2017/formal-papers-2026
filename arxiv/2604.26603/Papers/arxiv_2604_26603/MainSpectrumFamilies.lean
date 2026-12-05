module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Jain, Y. M. Borse, R. Barabde, "On
   main eigenvalues of zero-divisor graphs of reduced rings", arXiv:2604.26603,
   https://arxiv.org/abs/2604.26603v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2604_26603.FullSpectrum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Non-Main Eigenvalue Duality, Prime-Power Infinite Families, and $\mathbb{Z}_2^4$ Illustration

This module completes the formalization of `arXiv:2604.26603v2`:

1. **Nonzero non-main eigenvalue duality**: for every finite field $\mathbb{F}_m$ ($m \ge 2$) and
   $n \ge 2$, the nonzero non-main eigenvalues of $\Gamma(\mathbb{F}_m^n)$ are precisely the
   negatives of the main eigenvalues of the induced bipartite subgraph $\Gamma'(\mathbb{F}_m^n)$.
2. **Connectedness and prime-power infinite families**: both $\Gamma(\mathbb{F}_m^n)$ and
   $\Gamma'(\mathbb{F}_m^n)$ are simple connected graphs for $n \ge 2$; instantiating over
   `GaloisField p k` ($m = p^k \ge 2$) yields infinite families of arbitrarily large simple
   connected graphs with prescribed main-eigenvalue count $s$ ($s \ge 2$, and more generally any
   $s \ge 1$).
3. **Explicit $\mathbb{Z}_2^4$ illustration**: exact vertex and edge counts ($14$ vertices and $25$
   edges in $\Gamma(\mathbb{Z}_2^4)$; $8$ vertices and $9$ edges in $\Gamma'(\mathbb{Z}_2^4)$),
   explicit walk matrices $W(P[2, 4])$ and $W(Q[2, 4])$ with determinants $-12$ and $-1$, and closed
   radical sets of main eigenvalues $\{-1, \frac{5 - \sqrt{21}}{2}, \frac{5 + \sqrt{21}}{2}\}$ and
   $\{-1, \frac{3 - \sqrt{5}}{2}, \frac{3 + \sqrt{5}}{2}\}$.

## Main declarations

- `isEigenvalue_adjMatrix_iff_isRoot_charpoly`: equivalence between existence of a nonzero real
  eigenvector of $G.\mathrm{adjMatrix}\,\mathbb{R}$ and being a root of its characteristic
  polynomial.
- `nonMainEigenvalues_zeroDivisorGraph_eq_neg_mainEigenvalues_bipartite`: the set of nonzero
  non-main eigenvalues of $\Gamma(\mathbb{F}_m^n)$ equals `Neg.neg '' mainEigenvalues(Γ'(F_m^n))`.
- `connected_zeroDivisorGraph_pi` and `connected_bipartiteZeroDivisorSubgraph`: connectedness of
  $\Gamma(\mathbb{F}_m^n)$ and $\Gamma'(\mathbb{F}_m^n)$ for $n \ge 2$.
- `ncard_mainEigenvalues_prime_pow_family` and `infinite_family_mainEigenvalues`: prime-power
  theorem and arbitrarily large simple connected graphs with $s$ main eigenvalues.
- `walkMatrix_quotientP_two_four`, `walkMatrix_quotientQ_two_four`,
  `det_walkMatrix_quotientP_two_four`, `det_walkMatrix_quotientQ_two_four`,
  `card_vertices_zeroDivisorGraph_zmod2_fin4`, `card_edges_zeroDivisorGraph_zmod2_fin4`,
  `card_vertices_bipartite_zmod2_fin4`, `card_edges_bipartite_zmod2_fin4`,
  `mainEigenvalues_zeroDivisorGraph_zmod2_fin4`, and
  `mainEigenvalues_bipartiteZeroDivisorSubgraph_zmod2_fin4`.

## Source correspondence

Corresponds to Section 5 (`\label{non-main}` at L859–861, prime-power family theorem and infinite
family remark at L865–868, explicit $m = 2, n = 4$ illustration at L872–1068) and Section 6
(Conclusion at L1070–1075) of
`V2_Arxiv_Main_eigenvalues_of_ZDG_RR.tex` (`arXiv:2604.26603v2`).

## Formalization Notes

None.

All results in this module are proved under standard Lean axioms.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2604_26603

/-! ### 1. Nonzero Non-Main Eigenvalue Duality -/

section NonMainDuality

/-- A real number $\mu$ admits a nonzero eigenvector for the real adjacency matrix of a finite
simple graph $G$ if and only if $\mu$ is a root of
$(G.\mathrm{adjMatrix}\,\mathbb{R}).\mathrm{charpoly}$. -/
theorem isEigenvalue_adjMatrix_iff_isRoot_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    (∃ v : V → ℝ, v ≠ 0 ∧ G.adjMatrix ℝ *ᵥ v = μ • v) ↔
      (G.adjMatrix ℝ).charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, heq⟩
    refine ⟨v, hv, ?_⟩
    ext u
    simp [Matrix.sub_mulVec, heq, Matrix.scalar_apply, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨v, hv, h0⟩
    refine ⟨v, hv, ?_⟩
    ext u
    have hu := congrFun h0 u
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
      Pi.zero_apply, sub_eq_zero] at hu
    simpa [Pi.smul_apply, smul_eq_mul] using hu.symm

private lemma isRoot_charpoly_quotientQ_iff_neg {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) :
    (-quotientQ m n).charpoly.IsRoot μ ↔ (quotientQ m n).charpoly.IsRoot (-μ) := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [quotientQ_eq_quotientQReal (by omega : 1 ≤ m) n, charpoly_neg_quotientQReal hm1 hn,
    charpoly_quotientQReal hm1 hn, Polynomial.IsRoot.def, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, heq⟩
    exact ⟨i, hi, neg_injective heq⟩

/-- For every finite field $F$ ($m = |F| \ge 2$) and integer $n \ge 2$, the nonzero non-main
eigenvalues of $\Gamma(\mathbb{F}_m^n)$ are precisely the negatives of the main eigenvalues of the
induced bipartite subgraph $\Gamma'(\mathbb{F}_m^n)$. -/
theorem nonMainEigenvalues_zeroDivisorGraph_eq_neg_mainEigenvalues_bipartite
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (hn : 2 ≤ n) :
    {μ : ℝ | ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly.IsRoot μ ∧
        μ ∉ (SimpleGraph.zeroDivisorGraph (Fin n → F)).mainEigenvalues ∧ μ ≠ 0} =
      (fun x : ℝ ↦ -x) '' (bipartiteZeroDivisorSubgraph F n hn).mainEigenvalues := by
  have hm : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hmainG := (mainEigenvalues_zeroDivisorGraph_eq_charpoly_roots (F := F) hn).1
  have hmainB := (mainEigenvalues_bipartiteZeroDivisorSubgraph_eq_charpoly_roots (F := F) hn).1
  have hdisj := disjoint_roots_quotientP_neg_quotientQ hm hn
  rw [hmainG, hmainB]
  ext μ
  have hneg_equiv :
      μ ∈ (fun x : ℝ ↦ -x) '' {x : ℝ | (quotientQ (Fintype.card F) n).charpoly.IsRoot x} ↔
        (-quotientQ (Fintype.card F) n).charpoly.IsRoot μ := by
    rw [Set.mem_image, isRoot_charpoly_quotientQ_iff_neg hm hn μ]
    constructor
    · rintro ⟨x, hx, hneg⟩
      rw [Set.mem_ofPred] at hx
      rwa [← hneg, neg_neg]
    · intro h
      exact ⟨-μ, h, neg_neg μ⟩
  rw [hneg_equiv, Set.mem_ofPred]
  by_cases hm3 : 3 ≤ Fintype.card F
  · have hspec := (spectrum_zeroDivisorGraph_of_three_le (F := F) hm3 hn).1
    have hmem_G :
        ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly.IsRoot μ ↔
          ((quotientP (Fintype.card F) n).charpoly.IsRoot μ ∨
            (-quotientQ (Fintype.card F) n).charpoly.IsRoot μ) ∨ μ = 0 := by
      have hiff := Set.ext_iff.mp hspec μ
      rwa [Set.mem_ofPred, Set.mem_union, Set.mem_union, Set.mem_ofPred, Set.mem_ofPred,
        Set.mem_singleton_iff] at hiff
    rw [hmem_G, Set.mem_ofPred]
    constructor
    · rintro ⟨((hP | hQ) | rfl), hnotP, hne0⟩
      · exact absurd hP hnotP
      · exact hQ
      · exact absurd rfl hne0
    · intro hQ
      have hnotP : ¬ (quotientP (Fintype.card F) n).charpoly.IsRoot μ :=
        Set.disjoint_right.mp hdisj hQ
      have hne0 : μ ≠ 0 :=
        (rootMultiplicity_charpoly_neg_quotientQ_eq_one hm hn hQ).2
      exact ⟨Or.inl (Or.inr hQ), hnotP, hne0⟩
  · have hm_eq2 : Fintype.card F = 2 := by omega
    have hspec := (spectrum_zeroDivisorGraph_card_two (F := F) hm_eq2 hn).1
    have hmem_G :
        ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly.IsRoot μ ↔
          (quotientP (Fintype.card F) n).charpoly.IsRoot μ ∨
            (-quotientQ (Fintype.card F) n).charpoly.IsRoot μ := by
      have hiff := Set.ext_iff.mp hspec μ
      rw [hm_eq2]
      rwa [Set.mem_ofPred, Set.mem_union, Set.mem_ofPred, Set.mem_ofPred] at hiff
    rw [hmem_G, Set.mem_ofPred]
    constructor
    · rintro ⟨(hP | hQ), hnotP, _⟩
      · exact absurd hP hnotP
      · exact hQ
    · intro hQ
      have hnotP : ¬ (quotientP (Fintype.card F) n).charpoly.IsRoot μ :=
        Set.disjoint_right.mp hdisj hQ
      have hne0 : μ ≠ 0 :=
        (rootMultiplicity_charpoly_neg_quotientQ_eq_one hm hn hQ).2
      exact ⟨Or.inr hQ, hnotP, hne0⟩

end NonMainDuality

/-! ### 2. Connectedness and Prime-Power Infinite Families -/

section ConnectedAndInfiniteFamilies

private def singleCoordZeroDivisor {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    Ring.nonZeroZeroDivisors (Fin n → F) :=
  ⟨fun j : Fin n ↦ if j = r then 1 else 0, by
    rw [mem_nonZeroZeroDivisors_pi_iff]
    refine ⟨⟨r, by simp⟩, ?_⟩
    by_cases hr0 : r = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have hne : (⟨1, by omega⟩ : Fin n) ≠ r := by
        rw [hr0]
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
      simp [hne]
    · exact ⟨⟨0, by omega⟩, by simp [Ne.symm hr0]⟩⟩

private lemma adj_singleCoordZeroDivisor_of_eq_zero {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    {v : Ring.nonZeroZeroDivisors (Fin n → F)} {r : Fin n} (hvr : v.1 r = 0) :
    (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj v (singleCoordZeroDivisor hn r) := by
  rw [SimpleGraph.zeroDivisorGraph_adj_iff_val_ne]
  refine ⟨?_, ?_⟩
  · intro heq
    have h1 : (singleCoordZeroDivisor (F := F) hn r).1 r = 1 := by
      simp [singleCoordZeroDivisor]
    rw [← heq, hvr] at h1
    exact zero_ne_one h1
  · ext j
    simp only [Pi.mul_apply, Pi.zero_apply, singleCoordZeroDivisor]
    by_cases hj : j = r
    · subst hj
      simp [hvr]
    · simp [hj]

private lemma adj_singleCoordZeroDivisor_ne {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    {r s : Fin n} (hrs : r ≠ s) :
    (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj
      (singleCoordZeroDivisor hn r) (singleCoordZeroDivisor hn s) := by
  apply adj_singleCoordZeroDivisor_of_eq_zero hn
  simp [singleCoordZeroDivisor, hrs.symm]

/-- For every field $F$ and integer $n \ge 2$, the zero-divisor graph $\Gamma(F^n)$ is connected. -/
theorem connected_zeroDivisorGraph_pi {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.zeroDivisorGraph (Fin n → F)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let e₀ := singleCoordZeroDivisor (F := F) hn ⟨0, by omega⟩
  refine ⟨e₀, fun v ↦ ?_⟩
  obtain ⟨_, ⟨r, hvr⟩⟩ := mem_nonZeroZeroDivisors_pi_iff.mp v.2
  have hadj_ve : (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj v
      (singleCoordZeroDivisor hn r) :=
    adj_singleCoordZeroDivisor_of_eq_zero hn hvr
  by_cases hr0 : r = ⟨0, by omega⟩
  · subst hr0
    exact hadj_ve.symm.reachable
  · have hadj_e0 : (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj e₀
        (singleCoordZeroDivisor hn r) :=
      adj_singleCoordZeroDivisor_ne hn (Ne.symm hr0)
    exact hadj_e0.reachable.trans hadj_ve.symm.reachable

/-- For every field $F$ and integer $n \ge 2$, the induced bipartite subgraph $\Gamma'(F^n)$ is
connected. -/
theorem connected_bipartiteZeroDivisorSubgraph {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (bipartiteZeroDivisorSubgraph F n hn).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have hne_idx : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro heq
    have hv := congrArg Fin.val heq
    change n - 2 = n - 1 at hv
    omega
  let uL : bipartiteVertexSet F n hn :=
    ⟨singleCoordZeroDivisor (F := F) hn ⟨n - 2, by omega⟩, Or.inl (by
      simp [singleCoordZeroDivisor, hne_idx.symm])⟩
  let uR : bipartiteVertexSet F n hn :=
    ⟨singleCoordZeroDivisor (F := F) hn ⟨n - 1, by omega⟩, Or.inr (by
      simp [singleCoordZeroDivisor, hne_idx])⟩
  have hadj_LR : (bipartiteZeroDivisorSubgraph F n hn).Adj uL uR := by
    rw [bipartiteZeroDivisorSubgraph_adj]
    exact adj_singleCoordZeroDivisor_ne hn hne_idx
  refine ⟨uL, fun v ↦ ?_⟩
  rcases v.2 with hvL | hvR
  · have hadj_vR : (bipartiteZeroDivisorSubgraph F n hn).Adj v uR := by
      rw [bipartiteZeroDivisorSubgraph_adj]
      exact adj_singleCoordZeroDivisor_of_eq_zero hn hvL.2
    exact hadj_LR.reachable.trans hadj_vR.symm.reachable
  · have hadj_vL : (bipartiteZeroDivisorSubgraph F n hn).Adj v uL := by
      rw [bipartiteZeroDivisorSubgraph_adj]
      exact adj_singleCoordZeroDivisor_of_eq_zero hn hvR.1
    exact hadj_vL.symm.reachable

/-- Finite type structure on `GaloisField p k`. -/
noncomputable scoped instance instFintypeGaloisField (p k : ℕ) [Fact (Nat.Prime p)] :
    Fintype (GaloisField p k) :=
  Fintype.ofFinite (GaloisField p k)

/-- Classical decidable equality on `GaloisField p k`. -/
noncomputable scoped instance instDecidableEqGaloisField (p k : ℕ) [Fact (Nat.Prime p)] :
    DecidableEq (GaloisField p k) :=
  Classical.decEq _

/-- For every prime power $m = p^k$ ($p$ prime, $k \ge 1$) and integer $s \ge 1$ (in particular all
$s \ge 2$), the Galois-field zero-divisor graph $\Gamma(\mathbb{F}_{p^k}^{s+1})$ and its induced
bipartite subgraph $\Gamma'(\mathbb{F}_{p^k}^{s+1})$ are simple connected graphs, each having
exactly $s$ main eigenvalues. -/
theorem ncard_mainEigenvalues_prime_pow_family (p : ℕ) [Fact (Nat.Prime p)] {k : ℕ} (hk : 1 ≤ k)
    {s : ℕ} (hs : 1 ≤ s) :
    let F := GaloisField p k
    Nat.card F = p ^ k ∧
      (SimpleGraph.zeroDivisorGraph (Fin (s + 1) → F)).Connected ∧
      (SimpleGraph.zeroDivisorGraph (Fin (s + 1) → F)).mainEigenvalues.ncard = s ∧
      (bipartiteZeroDivisorSubgraph F (s + 1) (by omega)).Connected ∧
      (bipartiteZeroDivisorSubgraph F (s + 1) (by omega)).mainEigenvalues.ncard = s := by
  dsimp only
  have hk0 : k ≠ 0 := by omega
  have hs2 : 2 ≤ s + 1 := by omega
  refine ⟨GaloisField.card p k hk0,
    connected_zeroDivisorGraph_pi hs2,
    ?_,
    connected_bipartiteZeroDivisorSubgraph hs2,
    ?_⟩
  · simpa using ncard_mainEigenvalues_zeroDivisorGraph (F := GaloisField p k) hs2
  · simpa using ncard_mainEigenvalues_bipartiteZeroDivisorSubgraph (F := GaloisField p k) hs2

/-- **Infinite families with $s$ main eigenvalues**: for every positive integer $s \ge 1$ and every
size threshold $N \in \mathbb{N}$, there exists a prime $p$ such that both the zero-divisor graph
$\Gamma(\mathbb{F}_p^{s+1})$ and its induced bipartite subgraph $\Gamma'(\mathbb{F}_p^{s+1})$ are
simple connected graphs on more than $N$ vertices, each having exactly $s$ main eigenvalues. -/
theorem infinite_family_mainEigenvalues {s : ℕ} (hs : 1 ≤ s) (N : ℕ) :
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)),
      N < Nat.card (Ring.nonZeroZeroDivisors (Fin (s + 1) → ZMod p)) ∧
      (SimpleGraph.zeroDivisorGraph (Fin (s + 1) → ZMod p)).Connected ∧
      (SimpleGraph.zeroDivisorGraph (Fin (s + 1) → ZMod p)).mainEigenvalues.ncard = s ∧
      N < Nat.card (bipartiteVertexSet (ZMod p) (s + 1) (by omega)) ∧
      (bipartiteZeroDivisorSubgraph (ZMod p) (s + 1) (by omega)).Connected ∧
      (bipartiteZeroDivisorSubgraph (ZMod p) (s + 1) (by omega)).mainEigenvalues.ncard = s := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (N + 3)
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hs2 : 2 ≤ s + 1 := by omega
  have hp2 : 2 ≤ p := hp_prime.two_le
  refine ⟨p, ⟨hp_prime⟩, ?_, connected_zeroDivisorGraph_pi hs2, ?_, ?_,
    connected_bipartiteZeroDivisorSubgraph hs2, ?_⟩
  · rw [Nat.card_eq_fintype_card, card_nonZeroZeroDivisors_pi (F := ZMod p) (by omega : 1 ≤ s + 1),
      ZMod.card p]
    have hpow_ge : (p - 1) ^ (s + 1) + 2 * (p - 1) + 1 ≤ p ^ (s + 1) := by
      have hstep : ∀ t : ℕ, 2 ≤ t → (p - 1) ^ t + 2 * (p - 1) + 1 ≤ p ^ t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          have h1 : (p - 1) ^ 2 + 2 * (p - 1) + 1 = ((p - 1) + 1) ^ 2 := by ring
          rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        | succ t ht ih =>
          have h1_le_p : 1 ≤ p := by omega
          have hp_sub_le : p - 1 ≤ p := Nat.sub_le p 1
          calc
            (p - 1) ^ (t + 1) + 2 * (p - 1) + 1
                = (p - 1) ^ (t + 1) + (2 * (p - 1) + 1) := by ring
            _ ≤ (p - 1) ^ (t + 1) + p * (2 * (p - 1) + 1) :=
                  Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hp_prime.pos) _
            _ ≤ p * (p - 1) ^ t + p * (2 * (p - 1) + 1) := by
                  rw [pow_succ']
                  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hp_sub_le) _
            _ = p * ((p - 1) ^ t + 2 * (p - 1) + 1) := by ring
            _ ≤ p * p ^ t := Nat.mul_le_mul_left _ ih
            _ = p ^ (t + 1) := (pow_succ' p t).symm
      exact hstep (s + 1) hs2
    have hN_lt : N < 2 * (p - 1) := by omega
    have h2p_le : 2 * (p - 1) ≤ p ^ (s + 1) - (p - 1) ^ (s + 1) - 1 := by omega
    exact lt_of_lt_of_le hN_lt h2p_le
  · simpa using ncard_mainEigenvalues_zeroDivisorGraph (F := ZMod p) hs2
  · rw [Nat.card_eq_fintype_card, card_bipartiteVertexSet (F := ZMod p) (s + 1) hs2, ZMod.card p]
    have hpow_pos : 1 ≤ p ^ (s + 1 - 2) := Nat.one_le_pow _ _ hp_prime.pos
    have hge : 2 * (p - 1) ≤ 2 * (p - 1) * p ^ (s + 1 - 2) :=
      Nat.le_mul_of_pos_right _ hpow_pos
    omega
  · simpa using ncard_mainEigenvalues_bipartiteZeroDivisorSubgraph (F := ZMod p) hs2

end ConnectedAndInfiniteFamilies

/-! ### 3. Explicit Illustration: $\Gamma(\mathbb{Z}_2^4)$ and $\Gamma'(\mathbb{Z}_2^4)$ -/

section ZModTwoFinFourIllustration

/-- Explicit walk matrix
$W(P[2, 4]) = \begin{bmatrix} 1 & 1 & 7 \\ 1 & 3 & 17 \\ 1 & 7 & 31 \end{bmatrix}$. -/
theorem walkMatrix_quotientP_two_four :
    (walkMatrix (quotientP 2 4)).submatrix id (finCongr (Fintype.card_fin 3).symm) =
      Matrix.of ![![1, 1, 7], ![1, 3, 17], ![1, 7, 31]] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [walkMatrix_apply, quotientP_two_four, pow_two, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

/-- Explicit walk matrix
$W(Q[2, 4]) = \begin{bmatrix} 1 & 1 & 4 \\ 1 & 2 & 6 \\ 1 & 4 & 9 \end{bmatrix}$. -/
theorem walkMatrix_quotientQ_two_four :
    (walkMatrix (quotientQ 2 4)).submatrix id (finCongr (Fintype.card_fin 3).symm) =
      Matrix.of ![![1, 1, 4], ![1, 2, 6], ![1, 4, 9]] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [walkMatrix_apply, quotientQ_two_four, pow_two, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

/-- $\det(W(P[2, 4])) = -12$. -/
theorem det_walkMatrix_quotientP_two_four :
    ((walkMatrix (quotientP 2 4)).submatrix id
        (finCongr (Fintype.card_fin 3).symm)).det = -12 := by
  rw [walkMatrix_quotientP_two_four, Matrix.det_fin_three]
  norm_num

/-- $\det(W(Q[2, 4])) = -1$. -/
theorem det_walkMatrix_quotientQ_two_four :
    ((walkMatrix (quotientQ 2 4)).submatrix id
        (finCongr (Fintype.card_fin 3).symm)).det = -1 := by
  rw [walkMatrix_quotientQ_two_four, Matrix.det_fin_three]
  norm_num

/-- $\Gamma(\mathbb{Z}_2^4)$ has exactly $14$ vertices. -/
theorem card_vertices_zeroDivisorGraph_zmod2_fin4 :
    Fintype.card (Ring.nonZeroZeroDivisors (Fin 4 → ZMod 2)) = 14 := by
  rw [card_nonZeroZeroDivisors_pi (F := ZMod 2) (by decide : 1 ≤ 4), ZMod.card 2]
  norm_num

private lemma adjMatrix_mulVec_one_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.adjMatrix ℝ *ᵥ fun _ ↦ (1 : ℝ)) v = (G.degree v : ℝ) := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, mul_one, Finset.sum_boole]
  congr 2
  ext u
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact and_iff_right (Finset.mem_univ u)

/-- $\Gamma(\mathbb{Z}_2^4)$ has exactly $25$ edges. -/
theorem card_edges_zeroDivisorGraph_zmod2_fin4 :
    (SimpleGraph.zeroDivisorGraph (Fin 4 → ZMod 2)).edgeFinset.card = 25 := by
  let G := SimpleGraph.zeroDivisorGraph (Fin 4 → ZMod 2)
  have hdeg_sum : (∑ v : Ring.nonZeroZeroDivisors (Fin 4 → ZMod 2), (G.degree v : ℝ)) = 50 := by
    have heq := isEquitablePartition_zeroCoordPartition (F := ZMod 2) 4
    have hdeg_eq : ∀ v : Ring.nonZeroZeroDivisors (Fin 4 → ZMod 2),
        (G.degree v : ℝ) = ∑ j : Fin 3, quotientP 2 4 (zeroCoordPartition v) j := by
      intro v
      have hv := congrFun (pow_mulVec_one_of_isEquitablePartition heq 1) v
      simp only [pow_one, Function.comp_apply, ZMod.card 2] at hv
      rw [← adjMatrix_mulVec_one_eq_degree G v, hv]
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hdeg_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := zeroCoordPartition (F := ZMod 2) (n := 4))
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ i : Fin 3,
        ∑ v ∈ Finset.univ.filter (fun v ↦ zeroCoordPartition (F := ZMod 2) (n := 4) v = i),
          (∑ j : Fin 3, quotientP 2 4 (zeroCoordPartition v) j) =
        ((4 : ℕ).choose (i.1 + 1) : ℝ) * ∑ j : Fin 3, quotientP 2 4 i j := by
      intro i
      have hcongr :
          ∑ v ∈ Finset.univ.filter (fun v ↦ zeroCoordPartition (F := ZMod 2) (n := 4) v = i),
            (∑ j : Fin 3, quotientP 2 4 (zeroCoordPartition v) j) =
          ∑ _v ∈ Finset.univ.filter (fun v ↦ zeroCoordPartition (F := ZMod 2) (n := 4) v = i),
            (∑ j : Fin 3, quotientP 2 4 i j) :=
        Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
      rw [hcongr, Finset.sum_const, card_zeroCoordPartition_fiber (F := ZMod 2) (n := 4) i,
        ZMod.card 2, nsmul_eq_mul]
      simp
    rw [Finset.sum_congr rfl fun i _ ↦ hfib i, Fin.sum_univ_three]
    have h41 : (4 : ℕ).choose 1 = 4 := by decide
    have h42 : (4 : ℕ).choose 2 = 6 := by decide
    have h43 : (4 : ℕ).choose 3 = 4 := by decide
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, zero_add, Fin.val_one,
      Fin.val_two, h41, h42, h43, quotientP_two_four, Matrix.of_apply]
    norm_num
  have htwice : 2 * G.edgeFinset.card = ∑ v, G.degree v :=
    G.sum_degrees_eq_twice_card_edges.symm
  have hcast : ((∑ v, G.degree v : ℕ) : ℝ) = 50 := by
    simpa [Nat.cast_sum] using hdeg_sum
  have hnat : ∑ v, G.degree v = 50 := by exact_mod_cast hcast
  rw [hnat] at htwice
  exact Nat.mul_left_cancel (by decide : 0 < 2) htwice

/-- $\Gamma'(\mathbb{Z}_2^4)$ has exactly $8$ vertices. -/
theorem card_vertices_bipartite_zmod2_fin4 :
    Fintype.card (bipartiteVertexSet (ZMod 2) 4 (by decide)) = 8 := by
  rw [card_bipartiteVertexSet (F := ZMod 2) 4 (by decide), ZMod.card 2]
  norm_num

private lemma card_bipartite_fiber_zmod2_fin4 (i : Fin 3) :
    (Finset.univ.filter
      (fun v : bipartiteVertexSet (ZMod 2) 4 (by decide) ↦
        bipartiteZeroCoordPartition v = i)).card = 2 * (2 : ℕ).choose i.1 := by
  let f : bipartiteVertexSet (ZMod 2) 4 (by decide) → Fin 4 → ZMod 2 := fun v ↦ v.1.1
  have hf_inj : Function.Injective f := fun u v h ↦ Subtype.ext (Subtype.ext h)
  let T : Finset (Fin 4 → ZMod 2) :=
    Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦
      ((a 2 ≠ 0 ∧ a 3 = 0) ∨ (a 2 = 0 ∧ a 3 ≠ 0)) ∧
        (Finset.univ.filter fun j : Fin 4 ↦ a j = 0).card = i.1 + 1
  have himg :
      (Finset.univ.filter
        (fun v : bipartiteVertexSet (ZMod 2) 4 (by decide) ↦
          bipartiteZeroCoordPartition v = i)).image f = T := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T, f]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hzc : zeroCoordCount v.1 = i.1 + 1 :=
        (zeroCoordCount_eq_iff_zeroCoordPartition_eq (n := 4) v.1 i).mpr hv
      rw [zeroCoordCount_def] at hzc
      exact ⟨v.2, hzc⟩
    · rintro ⟨hbip, hcard⟩
      have hmem : a ∈ Ring.nonZeroZeroDivisors (Fin 4 → ZMod 2) := by
        rw [mem_nonZeroZeroDivisors_pi_iff]
        rcases hbip with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact ⟨⟨2, h2⟩, ⟨3, h3⟩⟩
        · exact ⟨⟨3, h3⟩, ⟨2, h2⟩⟩
      refine ⟨⟨⟨a, hmem⟩, hbip⟩, ?_, rfl⟩
      rw [bipartiteZeroCoordPartition_apply]
      exact (zeroCoordCount_eq_iff_zeroCoordPartition_eq (n := 4) ⟨a, hmem⟩ i).mp hcard
  rw [← Finset.card_image_of_injective _ hf_inj, himg]
  dsimp only [T]
  fin_cases i <;> decide

/-- $\Gamma'(\mathbb{Z}_2^4)$ has exactly $9$ edges. -/
theorem card_edges_bipartite_zmod2_fin4 :
    (bipartiteZeroDivisorSubgraph (ZMod 2) 4 (by decide)).edgeFinset.card = 9 := by
  let H := bipartiteZeroDivisorSubgraph (ZMod 2) 4 (by decide)
  have hdeg_sum : (∑ v : bipartiteVertexSet (ZMod 2) 4 (by decide), (H.degree v : ℝ)) = 18 := by
    have heq := isEquitablePartition_bipartiteZeroCoordPartition (F := ZMod 2) (by decide : 2 ≤ 4)
    have hdeg_eq : ∀ v : bipartiteVertexSet (ZMod 2) 4 (by decide),
        (H.degree v : ℝ) = ∑ j : Fin 3, quotientQ 2 4 (bipartiteZeroCoordPartition v) j := by
      intro v
      have hv := congrFun (pow_mulVec_one_of_isEquitablePartition heq 1) v
      simp only [pow_one, Function.comp_apply, ZMod.card 2] at hv
      rw [← adjMatrix_mulVec_one_eq_degree H v, hv]
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hdeg_eq]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := bipartiteZeroCoordPartition (F := ZMod 2) (hn := (by decide : 2 ≤ 4)))
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ i : Fin 3,
        ∑ v ∈ Finset.univ.filter
          (fun v : bipartiteVertexSet (ZMod 2) 4 (by decide) ↦
            bipartiteZeroCoordPartition v = i),
          (∑ j : Fin 3, quotientQ 2 4 (bipartiteZeroCoordPartition v) j) =
        ((2 * (2 : ℕ).choose i.1 : ℕ) : ℝ) * ∑ j : Fin 3, quotientQ 2 4 i j := by
      intro i
      have hcongr :
          ∑ v ∈ Finset.univ.filter
            (fun v : bipartiteVertexSet (ZMod 2) 4 (by decide) ↦
              bipartiteZeroCoordPartition v = i),
            (∑ j : Fin 3, quotientQ 2 4 (bipartiteZeroCoordPartition v) j) =
          ∑ _v ∈ Finset.univ.filter
            (fun v : bipartiteVertexSet (ZMod 2) 4 (by decide) ↦
              bipartiteZeroCoordPartition v = i),
            (∑ j : Fin 3, quotientQ 2 4 i j) :=
        Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
      rw [hcongr, Finset.sum_const, card_bipartite_fiber_zmod2_fin4 i, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ hfib i, Fin.sum_univ_three]
    have h20 : (2 : ℕ).choose 0 = 1 := by decide
    have h21 : (2 : ℕ).choose 1 = 2 := by decide
    have h22 : (2 : ℕ).choose 2 = 1 := by decide
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      h20, h21, h22, quotientQ_two_four, Matrix.of_apply]
    norm_num
  have htwice : 2 * H.edgeFinset.card = ∑ v, H.degree v :=
    H.sum_degrees_eq_twice_card_edges.symm
  have hcast : ((∑ v, H.degree v : ℕ) : ℝ) = 18 := by
    simpa [Nat.cast_sum] using hdeg_sum
  have hnat : ∑ v, H.degree v = 18 := by exact_mod_cast hcast
  rw [hnat] at htwice
  exact Nat.mul_left_cancel (by decide : 0 < 2) htwice

/-- Characteristic polynomial of $P[2, 4]$:
$$\chi_{P[2, 4]}(X) = (X + 1)(X^2 - 5X + 1).$$ -/
theorem charpoly_quotientP_two_four :
    (quotientP 2 4).charpoly =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 - 5 * Polynomial.X + 1) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, quotientP_two_four, Matrix.of_apply,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  simp only [map_ofNat]
  ring

/-- Characteristic polynomial of $Q[2, 4]$:
$$\chi_{Q[2, 4]}(X) = (X + 1)(X^2 - 3X + 1).$$ -/
theorem charpoly_quotientQ_two_four :
    (quotientQ 2 4).charpoly =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 - 3 * Polynomial.X + 1) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, quotientQ_two_four, Matrix.of_apply,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  simp only [map_ofNat]
  ring

/-- Explicit main eigenvalues of $\Gamma(\mathbb{Z}_2^4)$:
$$\mathrm{mainEigenvalues}(\Gamma(\mathbb{Z}_2^4)) =
  \left\{-1,\, \frac{5 - \sqrt{21}}{2},\, \frac{5 + \sqrt{21}}{2}\right\}.$$ -/
theorem mainEigenvalues_zeroDivisorGraph_zmod2_fin4 :
    (SimpleGraph.zeroDivisorGraph (Fin 4 → ZMod 2)).mainEigenvalues =
      {-1, (5 - Real.sqrt 21) / 2, (5 + Real.sqrt 21) / 2} := by
  have hmain :=
    (mainEigenvalues_zeroDivisorGraph_eq_charpoly_roots (F := ZMod 2) (by decide : 2 ≤ 4)).1
  rw [hmain, ZMod.card 2, charpoly_quotientP_two_four]
  have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Polynomial.IsRoot.def,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    mul_eq_zero]
  have hquad : μ ^ 2 - 5 * μ + 1 =
      (μ - (5 - Real.sqrt 21) / 2) * (μ - (5 + Real.sqrt 21) / 2) := by
    calc
      μ ^ 2 - 5 * μ + 1 = (μ - 5 / 2) ^ 2 - 21 / 4 := by ring
      _ = (μ - 5 / 2) ^ 2 - (Real.sqrt 21 / 2) ^ 2 := by
        rw [div_pow, hsq]
        norm_num
      _ = (μ - (5 - Real.sqrt 21) / 2) * (μ - (5 + Real.sqrt 21) / 2) := by ring
  rw [hquad, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro (h1 | h2 | h3)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Explicit main eigenvalues of $\Gamma'(\mathbb{Z}_2^4)$:
$$\mathrm{mainEigenvalues}(\Gamma'(\mathbb{Z}_2^4)) =
  \left\{-1,\, \frac{3 - \sqrt{5}}{2},\, \frac{3 + \sqrt{5}}{2}\right\}.$$ -/
theorem mainEigenvalues_bipartiteZeroDivisorSubgraph_zmod2_fin4 :
    (bipartiteZeroDivisorSubgraph (ZMod 2) 4 (by decide)).mainEigenvalues =
      {-1, (3 - Real.sqrt 5) / 2, (3 + Real.sqrt 5) / 2} := by
  have hmain :=
    (mainEigenvalues_bipartiteZeroDivisorSubgraph_eq_charpoly_roots
      (F := ZMod 2) (by decide : 2 ≤ 4)).1
  rw [hmain, ZMod.card 2, charpoly_quotientQ_two_four]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Polynomial.IsRoot.def,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    mul_eq_zero]
  have hquad : μ ^ 2 - 3 * μ + 1 =
      (μ - (3 - Real.sqrt 5) / 2) * (μ - (3 + Real.sqrt 5) / 2) := by
    calc
      μ ^ 2 - 3 * μ + 1 = (μ - 3 / 2) ^ 2 - 5 / 4 := by ring
      _ = (μ - 3 / 2) ^ 2 - (Real.sqrt 5 / 2) ^ 2 := by
        rw [div_pow, hsq]
        norm_num
      _ = (μ - (3 - Real.sqrt 5) / 2) * (μ - (3 + Real.sqrt 5) / 2) := by ring
  rw [hquad, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro (h1 | h2 | h3)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

end ZModTwoFinFourIllustration

end Papers.arxiv_2604_26603
