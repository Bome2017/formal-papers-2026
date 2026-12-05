module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Celine Prabha S, Dhivviyanandam I, "Degree
   Adjacency Diametrical Matrix of Graphs Spectral Properties and Energy Bounds",
   arXiv:2610.13114, https://arxiv.org/abs/2610.13114. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import Papers.arxiv_2610_13114.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Spectral Moments, Wiener Index, Energy Lower Bound, and Largest Eigenvalue Bound

This module formalizes the general spectral identities and bounds for the
Degree–Adjacency–Diametrical matrix `dadMatrix`:

- **Theorem 2.8**: Spectral moments $\sum_i \mu_i = 2m$ and
  $\sum_i \mu_i^2 = \sum_v d(v)^2 + 2m + D^2 \hat{d}(G)$ for connected graphs with diameter
  $D \ge 2$, together with the unconditional inequality $\sum_i \mu_i^2 \le \cdots$ valid for all
  diameters.
- **Theorem 2.7**: Expression for the Wiener index $W(G)$ of a connected diameter-$2$ graph in terms
  of $n$, vertex degrees, and $\sum_i \mu_i^2$.
- **Corollary 2.9**: Repaired lower bound on `dadEnergy` for connected graphs with $D \ge 2$, and a
  formal disproof on $K_2$ (`⊤ : SimpleGraph (Fin 2)`) of the literal diameter-unconstrained bound.
- **Theorem 2.10**: Unconditional upper bound on the largest DAD eigenvalue $\mu_1$ for every
  connected graph.

## Main declarations

- `Papers.arxiv_2610_13114.sum_dadEigenvalues_sq_le`
- `Papers.arxiv_2610_13114.sum_dadEigenvalues_sq_eq_of_two_le_diam`
- `Papers.arxiv_2610_13114.spectral_moments_of_two_le_diam`
- `Papers.arxiv_2610_13114.wienerIndex_eq_of_diam_eq_two`
- `Papers.arxiv_2610_13114.dadEnergy_ge_sqrt_of_two_le_diam`
- `Papers.arxiv_2610_13114.exists_connected_dadEnergy_lt_sqrt`
- `Papers.arxiv_2610_13114.not_forall_connected_dadEnergy_ge_sqrt`
- `Papers.arxiv_2610_13114.dadEigenvalues_zero_le`

## Source correspondence

Corresponds to Section 2, Theorems 2.7, 2.8, Corollary 2.9, and Theorem 2.10
(`main.tex:604-861`).

## Formalization Notes

Corollary 2.9 (`main.tex:716-743`) omits the hypothesis `2 ≤ G.diam` from Theorem 2.8
(`main.tex:658`) and fails at $K_2$ (`E_{DAD}(K_2) = 2 < \sqrt{6}`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_13114

open SimpleGraph

/-! ### 1. Pairwise Entry Decomposition and Spectral Moments (Theorem 2.8) -/

private lemma dadMatrix_entry_sq_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (dadMatrix G ℝ u v) ^ 2 =
      (if u = v then (G.degree u : ℝ) ^ 2 else 0) +
      (if G.Adj u v then (1 : ℝ) else 0) +
      (if u ≠ v ∧ ¬ G.Adj u v ∧ G.dist u v = G.diam then (G.diam : ℝ) ^ 2 else 0) := by
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hadj : G.Adj u v
    · simp [huv, hadj]
    · by_cases hdist : G.dist u v = G.diam
      · rw [dadMatrix_apply_of_dist_eq_diam ℝ huv hadj hdist]
        simp [huv, hadj, hdist]
      · rw [dadMatrix_apply_of_dist_ne_diam ℝ huv hadj hdist]
        simp [huv, hadj, hdist]

private lemma sum_adj_eq_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) = 2 * (G.edgeFinset.card : ℝ) := by
  have hrow : ∀ u : V, ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
    intro u
    rw [Finset.sum_boole]
    congr 1
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hrow, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

private lemma diamPairCount_mul_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ) =
      ∑ u : V, ∑ v : V, (if u ≠ v ∧ G.dist u v = G.diam then (G.diam : ℝ) ^ 2 else 0) := by
  classical
  rw [diamPairCount_def, ← Fintype.sum_prod_type']
  have hsum :
      ∑ p : V × V, (if p.1 ≠ p.2 ∧ G.dist p.1 p.2 = G.diam then (G.diam : ℝ) ^ 2 else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2 ∧ G.dist p.1 p.2 = G.diam),
          (G.diam : ℝ) ^ 2 := by
    rw [← Finset.sum_filter]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Second-moment upper bound for `dadEigenvalues`: for every finite simple graph `G`,
`∑ i, (dadEigenvalues G i)^2 ≤ ∑ v, d(v)^2 + 2m + D^2 * d_hat(G)`, with equality whenever
`2 ≤ G.diam`. -/
theorem sum_dadEigenvalues_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), dadEigenvalues G i ^ 2 ≤
      ∑ v : V, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
        (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ) := by
  classical
  rw [sum_dadEigenvalues_sq_eq_sum_entries_sq]
  simp_rw [dadMatrix_entry_sq_decomp, Finset.sum_add_distrib]
  have hdiag : ∑ u : V, ∑ v : V, (if u = v then (G.degree u : ℝ) ^ 2 else 0) =
      ∑ v : V, (G.degree v : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  rw [hdiag, sum_adj_eq_two_mul_card_edgeFinset, diamPairCount_mul_sq_eq]
  have hle :
      ∑ u : V, ∑ v : V,
          (if u ≠ v ∧ ¬ G.Adj u v ∧ G.dist u v = G.diam then (G.diam : ℝ) ^ 2 else 0) ≤
        ∑ u : V, ∑ v : V,
          (if u ≠ v ∧ G.dist u v = G.diam then (G.diam : ℝ) ^ 2 else 0) := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.2⟩ h2
    · positivity
    · exact le_rfl
  exact add_le_add le_rfl hle

/-- Second spectral moment identity: for every finite connected graph `G` with `2 ≤ G.diam`,
`∑ i, μ_i^2 = ∑ v, d(v)^2 + 2m + D^2 * d_hat(G)`. -/
theorem sum_dadEigenvalues_sq_eq_of_two_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hD : 2 ≤ G.diam) :
    ∑ i : Fin (Fintype.card V), dadEigenvalues G i ^ 2 =
      ∑ v : V, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
        (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ) := by
  classical
  rw [sum_dadEigenvalues_sq_eq_sum_entries_sq]
  simp_rw [dadMatrix_entry_sq_decomp, Finset.sum_add_distrib]
  have hdiag : ∑ u : V, ∑ v : V, (if u = v then (G.degree u : ℝ) ^ 2 else 0) =
      ∑ v : V, (G.degree v : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  have htail :
      ∑ u : V, ∑ v : V,
          (if u ≠ v ∧ ¬ G.Adj u v ∧ G.dist u v = G.diam then (G.diam : ℝ) ^ 2 else 0) =
        (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ) := by
    rw [diamPairCount_mul_sq_eq]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hiff :
        (u ≠ v ∧ ¬ G.Adj u v ∧ G.dist u v = G.diam) ↔ (u ≠ v ∧ G.dist u v = G.diam) := by
      refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, fun hadj ↦ ?_, h.2⟩⟩
      have hed1 : G.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
      have hcoe : (G.dist u v : ℕ∞) = 1 := (hG u v).coe_dist_eq_edist.trans hed1
      have hd1 : G.dist u v = 1 := Nat.cast_injective hcoe
      omega
    simp only [hiff]
  rw [hdiag, sum_adj_eq_two_mul_card_edgeFinset, htail]

/-- Combined first and second DAD spectral moment identities for every finite connected graph
`G` with `2 ≤ G.diam`: `∑ i, μ_i = 2m` and `∑ i, μ_i^2 = ∑ v, d(v)^2 + 2m + D^2 * d_hat(G)`. -/
theorem spectral_moments_of_two_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hD : 2 ≤ G.diam) :
    (∑ i : Fin (Fintype.card V), dadEigenvalues G i = 2 * (G.edgeFinset.card : ℝ)) ∧
      (∑ i : Fin (Fintype.card V), dadEigenvalues G i ^ 2 =
        ∑ v : V, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
          (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) :=
  ⟨sum_dadEigenvalues_eq_two_mul_card_edgeFinset G,
    sum_dadEigenvalues_sq_eq_of_two_le_diam hG hD⟩

/-! ### 2. Wiener Index of Diameter-2 Graphs (Theorem 2.7) -/

private lemma ediam_eq_natCast_of_diam_pos {V : Type*} {G : SimpleGraph V} (hD : G.diam ≠ 0) :
    G.ediam = (G.diam : ℕ∞) := by
  have hne : G.ediam ≠ ⊤ := by
    intro htop
    rw [SimpleGraph.diam, htop, ENat.toNat_top] at hD
    exact hD rfl
  exact (ENat.natCast_toNat hne).symm

private lemma diamPairCount_eq_of_diam_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hD : G.diam = 2) :
    (diamPairCount G : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - 2 * (G.edgeFinset.card : ℝ) := by
  classical
  have hediam : G.ediam = 2 := by
    rw [ediam_eq_natCast_of_diam_pos (by omega), hD]
    rfl
  have hsum_nonadj :
      (diamPairCount G : ℝ) =
        ∑ u : V, ∑ v : V, (if u ≠ v ∧ ¬ G.Adj u v then (1 : ℝ) else 0) := by
    have hboole :
        (diamPairCount G : ℝ) =
          ∑ p : V × V, (if p.1 ≠ p.2 ∧ G.dist p.1 p.2 = G.diam then (1 : ℝ) else 0) := by
      rw [diamPairCount_def, Finset.sum_boole]
    rw [hboole, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hiff : (u ≠ v ∧ G.dist u v = G.diam) ↔ (u ≠ v ∧ ¬ G.Adj u v) := by
      constructor
      · rintro ⟨hne, hdist⟩
        refine ⟨hne, fun hadj ↦ ?_⟩
        have hd1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        omega
      · rintro ⟨hne, hnadj⟩
        refine ⟨hne, ?_⟩
        have hreach : G.Reachable u v := hG u v
        have hpos : 0 < G.dist u v := hreach.pos_dist_of_ne hne
        have hne1 : G.dist u v ≠ 1 := fun h1 ↦ hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
        have hle : G.dist u v ≤ 2 := by
          have hed : (G.dist u v : ℕ∞) ≤ 2 := by
            rw [hreach.coe_dist_eq_edist, ← hediam]
            exact SimpleGraph.edist_le_ediam
          exact Nat.cast_le.mp hed
        omega
    simp only [hiff]
  have hsplit : ∀ u v : V,
      (if u ≠ v then (1 : ℝ) else 0) =
        (if G.Adj u v then (1 : ℝ) else 0) +
        (if u ≠ v ∧ ¬ G.Adj u v then (1 : ℝ) else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp
    · by_cases hadj : G.Adj u v <;> simp [huv, hadj]
  have htot :
      ∑ u : V, ∑ v : V, (if u ≠ v then (1 : ℝ) else 0) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hrow : ∀ u : V, ∑ v : V, (if u ≠ v then (1 : ℝ) else 0) =
        (Fintype.card V : ℝ) - 1 := by
      intro u
      have h1 : ∀ v : V,
          (if u ≠ v then (1 : ℝ) else 0) = (1 : ℝ) - (if u = v then 1 else 0) := by
        intro v
        by_cases huv : u = v <;> simp [huv]
      simp_rw [h1]
      simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hrow]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsum_split :
      ∑ u : V, ∑ v : V, (if u ≠ v then (1 : ℝ) else 0) =
        2 * (G.edgeFinset.card : ℝ) + (diamPairCount G : ℝ) := by
    simp_rw [hsplit, Finset.sum_add_distrib, sum_adj_eq_two_mul_card_edgeFinset, hsum_nonadj]
  linarith

/-- For a connected finite simple graph `G` with `G.diam = 2`, the Wiener index satisfies
`W(G) = (1 / 6) * (2 * n * (n - 1) - ∑ v, d(v)^2 + ∑ i, μ_i^2)`. -/
theorem wienerIndex_eq_of_diam_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hD : G.diam = 2) :
    (G.wienerIndex : ℝ) =
      (1 / 6 : ℝ) *
        (2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) -
          ∑ v : V, (G.degree v : ℝ) ^ 2 +
          ∑ i : Fin (Fintype.card V), dadEigenvalues G i ^ 2) := by
  have hed_le : G.ediam ≤ 2 := by
    rw [ediam_eq_natCast_of_diam_pos (by omega), hD]
    rfl
  have hwiener_nat :
      Fintype.card V * (Fintype.card V - 1) = G.wienerIndex + G.edgeFinset.card :=
    (hG.card_mul_pred_eq_wienerIndex_add_card_edgeFinset_iff_ediam_le_two).mpr hed_le
  have hne_card : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hwiener :
      (G.wienerIndex : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - (G.edgeFinset.card : ℝ) := by
    have hcast := congrArg (fun k : ℕ ↦ (k : ℝ)) hwiener_nat
    push_cast [hne_card] at hcast
    linarith
  have hmom := sum_dadEigenvalues_sq_eq_of_two_le_diam hG (by omega)
  rw [hD, diamPairCount_eq_of_diam_eq_two hG hD] at hmom
  norm_num at hmom
  linarith

/-! ### 3. DAD Energy Lower Bound and `K₂` Disproof (Corollary 2.9) -/

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs_nn
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ih' := ih hs_nn
    nlinarith [mul_nonneg ha_nn hsum_nn]

/-- Lower bound on the DAD energy for every connected finite simple graph `G` with `2 ≤ G.diam`:
`Real.sqrt (∑ v, d(v)^2 + 2m + D^2 * d_hat(G)) ≤ dadEnergy G`. -/
theorem dadEnergy_ge_sqrt_of_two_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hD : 2 ≤ G.diam) :
    Real.sqrt
        (∑ v : V, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
          (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) ≤
      dadEnergy G := by
  refine Real.sqrt_le_iff.mpr ⟨dadEnergy_nonneg G, ?_⟩
  rw [← sum_dadEigenvalues_sq_eq_of_two_le_diam hG hD, dadEnergy_def]
  have hle :
      ∑ i : Fin (Fintype.card V), |dadEigenvalues G i| ^ 2 ≤
        (∑ i : Fin (Fintype.card V), |dadEigenvalues G i|) ^ 2 :=
    sum_sq_le_sq_sum_nonneg Finset.univ fun i _ ↦ abs_nonneg _
  simpa only [sq_abs] using hle

private lemma dadMatrix_completeGraph_two :
    dadMatrix (⊤ : SimpleGraph (Fin 2)) ℝ = Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ) := by
  have h0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
  have h1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dadMatrix_apply, h0, h1]

private lemma charpoly_dadMatrix_completeGraph_two :
    (dadMatrix (⊤ : SimpleGraph (Fin 2)) ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 0) := by
  rw [dadMatrix_completeGraph_two, Matrix.charpoly, Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ h01,
    Matrix.charmatrix_apply_ne _ _ _ h10, Matrix.of_apply]
  norm_num [Polynomial.C_ofNat]
  ring

private lemma dadEnergy_completeGraph_two :
    dadEnergy (⊤ : SimpleGraph (Fin 2)) = 2 := by
  let f : Fin (Fintype.card (Fin 2)) → ℝ := fun i ↦ if i.val = 0 then 2 else 0
  have hf : Antitone f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f]
    · norm_num
    · norm_num
    · have hle : (1 : ℕ) ≤ 0 := hij
      exact absurd hle (by decide)
    · norm_num
  have hroots : (dadMatrix (⊤ : SimpleGraph (Fin 2)) ℝ).charpoly.roots =
      Multiset.map f Finset.univ.val := by
    rw [charpoly_dadMatrix_completeGraph_two,
      Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2) (Polynomial.X_sub_C_ne_zero 0)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    have huniv :
        (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))).val =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      decide
    rw [huniv]
    simp [Multiset.insert_eq_cons, Multiset.singleton_add, f]
  have heig := dadEigenvalues_eq_of_roots_eq (⊤ : SimpleGraph (Fin 2)) f hf hroots
  rw [dadEnergy_def, heig]
  change ∑ i : Fin 2, |if i.val = 0 then (2 : ℝ) else 0| = 2
  rw [Fin.sum_univ_two]
  norm_num

/-- Counterexample witnessing that the diameter-unconstrained DAD energy lower bound fails at
`K₂ = (⊤ : SimpleGraph (Fin 2))`, which is connected with `dadEnergy K₂ = 2 < √6`. -/
theorem exists_connected_dadEnergy_lt_sqrt :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj),
      G.Connected ∧
        dadEnergy G <
          Real.sqrt
            (∑ v : Fin 2, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
              (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) := by
  refine ⟨⊤, inferInstance, SimpleGraph.connected_top, ?_⟩
  rw [dadEnergy_completeGraph_two]
  have hdeg : ∑ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).degree v : ℝ) ^ 2 = 2 := by
    have h0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
    have h1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
    rw [Fin.sum_univ_two, h0, h1]
    norm_num
  have hedge : ((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ) = 1 := by
    have hc : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
    rw [hc, Nat.cast_one]
  have hdiam : (⊤ : SimpleGraph (Fin 2)).diam = 1 := by
    have hed : (⊤ : SimpleGraph (Fin 2)).ediam = 1 := by
      refine le_antisymm (SimpleGraph.ediam_le_iff.mpr fun u v ↦ ?_) ?_
      · by_cases huv : u = v
        · subst huv; simp
        · rw [SimpleGraph.edist_top_of_ne huv]
      · have h01 : (⊤ : SimpleGraph (Fin 2)).edist 0 1 = 1 :=
          SimpleGraph.edist_top_of_ne (by decide)
        exact h01 ▸ SimpleGraph.edist_le_ediam
    rw [SimpleGraph.diam, hed]
    rfl
  have hdpair : diamPairCount (⊤ : SimpleGraph (Fin 2)) = 2 := by
    rw [diamPairCount_def]
    have hfilt :
        (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦
            p.1 ≠ p.2 ∧ (⊤ : SimpleGraph (Fin 2)).dist p.1 p.2 =
              (⊤ : SimpleGraph (Fin 2)).diam) =
          {(0, 1), (1, 0)} := by
      ext p
      rcases p with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [hdiam]
    rw [hfilt]
    decide
  rw [hdeg, hedge, hdiam, hdpair]
  norm_num
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Formal disproof of the diameter-unconstrained DAD energy lower bound over connected finite
simple graphs. -/
theorem not_forall_connected_dadEnergy_ge_sqrt :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected →
          Real.sqrt
              (∑ v : V, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
                (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) ≤
            dadEnergy G := by
  intro hall
  obtain ⟨G, instG, hG, hlt⟩ := exists_connected_dadEnergy_lt_sqrt
  have hge := @hall (Fin 2) inferInstance inferInstance G instG hG
  linarith

/-! ### 4. Upper Bound on the Largest DAD Eigenvalue (Theorem 2.10) -/

/-- Upper bound on the largest DAD eigenvalue `μ₁ = dadEigenvalues G ⟨0, ...⟩` for every
connected finite simple graph `G`:
`μ₁ ≤ (2m + √((n - 1) * (n * (∑ d(v)^2 + 2m + D^2 * d_hat(G)) - 4m^2))) / n`. -/
theorem dadEigenvalues_zero_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    dadEigenvalues G ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ ≤
      (2 * (G.edgeFinset.card : ℝ) +
          Real.sqrt
            (((Fintype.card V : ℝ) - 1) *
              ((Fintype.card V : ℝ) *
                  (∑ v : V, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
                    (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) -
                4 * (G.edgeFinset.card : ℝ) ^ 2))) /
        (Fintype.card V : ℝ) := by
  let i0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩
  let μ₁ : ℝ := dadEigenvalues G i0
  let nR : ℝ := (Fintype.card V : ℝ)
  let mR : ℝ := (G.edgeFinset.card : ℝ)
  let S : ℝ :=
    ∑ v : V, (G.degree v : ℝ) ^ 2 + 2 * mR + (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hn_pos : 0 < nR := Nat.cast_pos.mpr hcard_pos
  have hn1_nn : 0 ≤ nR - 1 := by
    have h1 : (1 : ℝ) ≤ nR := Nat.one_le_cast.mpr hcard_pos
    linarith
  have hsum1 :
      ∑ i ∈ Finset.univ.erase i0, dadEigenvalues G i = 2 * mR - μ₁ := by
    have htot := sum_dadEigenvalues_eq_two_mul_card_edgeFinset G
    have hsplit := Finset.add_sum_erase Finset.univ (dadEigenvalues G) (Finset.mem_univ i0)
    change μ₁ + ∑ i ∈ Finset.univ.erase i0, dadEigenvalues G i =
      ∑ i : Fin (Fintype.card V), dadEigenvalues G i at hsplit
    linarith
  have hsum2 :
      ∑ i ∈ Finset.univ.erase i0, dadEigenvalues G i ^ 2 ≤ S - μ₁ ^ 2 := by
    have htot := sum_dadEigenvalues_sq_le G
    have hsplit :=
      Finset.add_sum_erase Finset.univ (fun i ↦ dadEigenvalues G i ^ 2) (Finset.mem_univ i0)
    change μ₁ ^ 2 + ∑ i ∈ Finset.univ.erase i0, dadEigenvalues G i ^ 2 =
      ∑ i : Fin (Fintype.card V), dadEigenvalues G i ^ 2 at hsplit
    linarith
  have hcs :
      (∑ i ∈ Finset.univ.erase i0, dadEigenvalues G i) ^ 2 ≤
        ((Finset.univ.erase i0).card : ℝ) *
          ∑ i ∈ Finset.univ.erase i0, dadEigenvalues G i ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard_erase : ((Finset.univ.erase i0).card : ℝ) = nR - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ Fintype.card V := hcard_pos
    push_cast [h1]
    ring
  rw [hsum1, hcard_erase] at hcs
  have hquad : (2 * mR - μ₁) ^ 2 ≤ (nR - 1) * (S - μ₁ ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsum2 hn1_nn)
  have hcomp : (nR * μ₁ - 2 * mR) ^ 2 ≤ (nR - 1) * (nR * S - 4 * mR ^ 2) := by
    have hid :
        (nR - 1) * (nR * S - 4 * mR ^ 2) - (nR * μ₁ - 2 * mR) ^ 2 =
          nR * ((nR - 1) * (S - μ₁ ^ 2) - (2 * mR - μ₁) ^ 2) := by
      ring
    have hdiff : 0 ≤ (nR - 1) * (S - μ₁ ^ 2) - (2 * mR - μ₁) ^ 2 := sub_nonneg.mpr hquad
    have hprod := mul_nonneg hn_pos.le hdiff
    linarith
  have hsqrt : nR * μ₁ - 2 * mR ≤ Real.sqrt ((nR - 1) * (nR * S - 4 * mR ^ 2)) := by
    calc
      nR * μ₁ - 2 * mR ≤ |nR * μ₁ - 2 * mR| := le_abs_self _
      _ = Real.sqrt ((nR * μ₁ - 2 * mR) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((nR - 1) * (nR * S - 4 * mR ^ 2)) := Real.sqrt_le_sqrt hcomp
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

/-! ### 5. Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness on `SimpleGraph.pathGraph 3` (connected with `diam = 2`)
simultaneously satisfying the Wiener-index formula, second-moment identity, DAD energy lower
bound, and largest-eigenvalue upper bound. -/
theorem spectral_bounds_pathGraph_three_witness :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    G.Connected ∧ G.diam = 2 ∧
      ((G.wienerIndex : ℝ) =
        (1 / 6 : ℝ) *
          (2 * (3 : ℝ) * (3 - 1) - ∑ v : Fin 3, (G.degree v : ℝ) ^ 2 +
            ∑ i : Fin 3, dadEigenvalues G i ^ 2)) ∧
      (∑ i : Fin 3, dadEigenvalues G i ^ 2 =
        ∑ v : Fin 3, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
          (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) ∧
      Real.sqrt
          (∑ v : Fin 3, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
            (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) ≤
        dadEnergy G ∧
      dadEigenvalues G ⟨0, by decide⟩ ≤
        (2 * (G.edgeFinset.card : ℝ) +
            Real.sqrt
              (((3 : ℝ) - 1) *
                ((3 : ℝ) *
                    (∑ v : Fin 3, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
                      (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) -
                  4 * (G.edgeFinset.card : ℝ) ^ 2))) /
          (3 : ℝ) := by
  intro G
  have hG : G.Connected := (SimpleGraph.connected_pathGraph).mpr (by decide)
  have hD : G.diam = 2 := by
    have hed : G.ediam = 2 := by
      refine le_antisymm (SimpleGraph.ediam_le_iff.mpr fun u v ↦ ?_) ?_
      · rw [← (hG u v).coe_dist_eq_edist, SimpleGraph.dist_pathGraph_eq_natDist, Nat.dist]
        have hu := u.isLt
        have hv := v.isLt
        have hd : (u.val - v.val) + (v.val - u.val) ≤ 2 := by omega
        exact_mod_cast hd
      · have h02 : G.edist 0 2 = 2 := by
          rw [← (hG 0 2).coe_dist_eq_edist, SimpleGraph.dist_pathGraph_eq_natDist]
          decide
        exact h02 ▸ SimpleGraph.edist_le_ediam
    rw [SimpleGraph.diam, hed]
    rfl
  have hc : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  refine ⟨hG, hD, ?_, ?_, ?_, ?_⟩
  · have h := wienerIndex_eq_of_diam_eq_two hG hD
    rw [hc] at h
    exact h
  · exact sum_dadEigenvalues_sq_eq_of_two_le_diam hG (by omega)
  · exact dadEnergy_ge_sqrt_of_two_le_diam hG (by omega)
  · have h := dadEigenvalues_zero_le hG
    rw [hc] at h
    exact h

/-- Joint non-vacuity witness on `SimpleGraph.cycleGraph 4` (connected with `diam = 2`)
simultaneously satisfying the Wiener-index formula, second-moment identity, DAD energy lower
bound, and largest-eigenvalue upper bound. -/
theorem spectral_bounds_cycleGraph_four_witness :
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    G.Connected ∧ G.diam = 2 ∧
      ((G.wienerIndex : ℝ) =
        (1 / 6 : ℝ) *
          (2 * (4 : ℝ) * (4 - 1) - ∑ v : Fin 4, (G.degree v : ℝ) ^ 2 +
            ∑ i : Fin 4, dadEigenvalues G i ^ 2)) ∧
      (∑ i : Fin 4, dadEigenvalues G i ^ 2 =
        ∑ v : Fin 4, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
          (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) ∧
      Real.sqrt
          (∑ v : Fin 4, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
            (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) ≤
        dadEnergy G ∧
      dadEigenvalues G ⟨0, by decide⟩ ≤
        (2 * (G.edgeFinset.card : ℝ) +
            Real.sqrt
              (((4 : ℝ) - 1) *
                ((4 : ℝ) *
                    (∑ v : Fin 4, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
                      (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) -
                  4 * (G.edgeFinset.card : ℝ) ^ 2))) /
          (4 : ℝ) := by
  intro G
  have hsc : G.IsSelfCentered (4 / 2) := SimpleGraph.isSelfCentered_cycleGraph 4
  have hG : G.Connected := hsc.connected
  have hD : G.diam = 2 := hsc.diam_eq
  have hc : (Fintype.card (Fin 4) : ℝ) = 4 := by simp
  refine ⟨hG, hD, ?_, ?_, ?_, ?_⟩
  · have h := wienerIndex_eq_of_diam_eq_two hG hD
    rw [hc] at h
    exact h
  · exact sum_dadEigenvalues_sq_eq_of_two_le_diam hG (by omega)
  · exact dadEnergy_ge_sqrt_of_two_le_diam hG (by omega)
  · have h := dadEigenvalues_zero_le hG
    rw [hc] at h
    exact h

/-- Joint non-vacuity witness with diameter strictly greater than `2`: `SimpleGraph.pathGraph 4`
is connected with `diam = 3`, hence satisfies the second-moment identity, DAD energy lower bound,
and largest-eigenvalue upper bound. -/
theorem spectral_bounds_pathGraph_four_witness :
    let G : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
    G.Connected ∧ G.diam = 3 ∧
      (∑ i : Fin 4, dadEigenvalues G i ^ 2 =
        ∑ v : Fin 4, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
          (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) ∧
      Real.sqrt
          (∑ v : Fin 4, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
            (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) ≤
        dadEnergy G ∧
      dadEigenvalues G ⟨0, by decide⟩ ≤
        (2 * (G.edgeFinset.card : ℝ) +
            Real.sqrt
              (((4 : ℝ) - 1) *
                ((4 : ℝ) *
                    (∑ v : Fin 4, (G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) +
                      (G.diam : ℝ) ^ 2 * (diamPairCount G : ℝ)) -
                  4 * (G.edgeFinset.card : ℝ) ^ 2))) /
          (4 : ℝ) := by
  intro G
  have hG : G.Connected := (SimpleGraph.connected_pathGraph).mpr (by decide)
  have hD : G.diam = 3 := by
    have hed : G.ediam = 3 := by
      refine le_antisymm (SimpleGraph.ediam_le_iff.mpr fun u v ↦ ?_) ?_
      · rw [← (hG u v).coe_dist_eq_edist, SimpleGraph.dist_pathGraph_eq_natDist, Nat.dist]
        have hu := u.isLt
        have hv := v.isLt
        have hd : (u.val - v.val) + (v.val - u.val) ≤ 3 := by omega
        exact_mod_cast hd
      · have h03 : G.edist 0 3 = 3 := by
          rw [← (hG 0 3).coe_dist_eq_edist, SimpleGraph.dist_pathGraph_eq_natDist]
          decide
        exact h03 ▸ SimpleGraph.edist_le_ediam
    rw [SimpleGraph.diam, hed]
    rfl
  have hc : (Fintype.card (Fin 4) : ℝ) = 4 := by simp
  refine ⟨hG, hD, ?_, ?_, ?_⟩
  · exact sum_dadEigenvalues_sq_eq_of_two_le_diam hG (by omega)
  · exact dadEnergy_ge_sqrt_of_two_le_diam hG (by omega)
  · have h := dadEigenvalues_zero_le hG
    rw [hc] at h
    exact h

end Papers.arxiv_2610_13114
