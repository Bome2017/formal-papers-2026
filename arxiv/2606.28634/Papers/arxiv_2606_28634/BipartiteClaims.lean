module

/- Source paper attribution (adapted work):
Authors: Amin Bahmanian, Anna Johnsen-Yu.
Title: "The Andersen-Hoffman Theorem for Equitable Rectangles",
arXiv:2606.28634v1 (arXiv:2606.28634, v1), https://arxiv.org/abs/2606.28634.
Copyright © 2026 Amin Bahmanian, Anna Johnsen-Yu.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode.
Disclaimer of warranties: provided without warranties per CC BY 4.0 Section 5.
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied. -/

public import PaperLib.Combinatorics.Graph.Biadjacency
public import PaperLib.Combinatorics.Network.MatrixRounding
public import Papers.arxiv_2606_28634.Defs

import PaperLib.Combinatorics.GraphFactor.SimpleBipartite

/-!
# Bipartite Slack Multigraph, Complement Reduction, and Cymer–Kano Characterization

Bipartite slack-capacity multigraph $\Gamma[X, [k]]$, spanning-subgraph realization of the
detachment-target degree and multiplicity system `\eqref{AHThetaconditions}`, complement
reduction to $\tilde{\Theta} \subseteq \tilde{\Gamma}$ (`\eqref{AHtildeThetaconditions}`),
equivalence with the Cymer–Kano capacity-cut conditions `NCond4` and `NCond5`
(`\eqref{ncond4}`--`\eqref{ncond5}`), and the boundary `r = n` characterization from Section 3 of
*The Andersen-Hoffman Theorem for Equitable Rectangles* (`arXiv:2606.28634v1`).

## Main declarations

All declarations in this file live in `namespace Papers.arxiv_2606_28634`:

- `slackCapMatrix`, `slackCapGraph`, `natCast_slackCapMatrix_apply`,
  `degree_slackCapGraph_inl`, `degree_slackCapGraph_inr`,
  `edgeMultiplicity_slackCapGraph_inl_inr`, `sub_le_degree_slackCapGraph_inl`: biadjacency matrix
  and bipartite multigraph $\Gamma[X, [k]]$ with vertex-degree and edge-multiplicity identities
  (`\eqref{degeqGamma}`).
- `exists_isSpanningSubgraph_slackCapGraph_iff_thetaMatrix`: equivalence between spanning subgraphs
  `H ≤s slackCapGraph n ρ M` of size `r * (n - r)` realizing `\eqref{AHThetaconditions}` and
  nonnegative integer matrices `Θ : Matrix (Fin r) (Fin k) ℕ`.
- `IsTildeThetaMatrix`, `exists_thetaMatrix_iff_tildeThetaMatrix`: complement-matrix predicates for
  $\tilde{\Theta} \subseteq \tilde{\Gamma}$ (`\eqref{AHtildeThetaconditions}`) and equivalence with
  `\eqref{AHThetaconditions}` (Claim 3).
- `exists_tildeThetaMatrix_iff_nCond4_and_nCond5`, `exists_thetaMatrix_iff_nCond4_and_nCond5`,
  `exists_isSpanningSubgraph_slackCapGraph_iff_nCond4_and_nCond5`: bipartite `(g, f)`-factor and
  Cymer–Kano characterization reducing `IsTildeThetaMatrix` and `\eqref{AHThetaconditions}` to
  `NCond4 ∧ NCond5`.
- `isEquitableRhoLatinSquare_and_hasDiagonalTail_iff_of_eq`: full-size boundary case `r = n` of the
  main extension characterization.

## Source correspondence

`arXiv_The_Andersen_Hoffman_Theorem_for_Equitable_Rectangles.tex`
(`arXiv:2606.28634v1`):
- Section 3 (`\eqref{degeqGamma}` and `\eqref{AHThetaconditions}`, lines 293--335):
  `slackCapMatrix`, `slackCapGraph`, `degree_slackCapGraph_inl`, `degree_slackCapGraph_inr`,
  `edgeMultiplicity_slackCapGraph_inl_inr`, `sub_le_degree_slackCapGraph_inl`,
  `exists_isSpanningSubgraph_slackCapGraph_iff_thetaMatrix`.
- Section 3 (Claim 3, `\eqref{AHtildeThetaconditions}`, lines 426--479):
  `IsTildeThetaMatrix`, `exists_thetaMatrix_iff_tildeThetaMatrix`.
- Section 3 (bipartite `(g, f)`-factor reduction to `\eqref{ncond4}`--`\eqref{ncond5}` via
  `\label{gffactorthm2}`, lines 481--515, and boundary case `r = n` of `\label{mainthm}`):
  `exists_tildeThetaMatrix_iff_nCond4_and_nCond5`,
  `exists_thetaMatrix_iff_nCond4_and_nCond5`,
  `exists_isSpanningSubgraph_slackCapGraph_iff_nCond4_and_nCond5`,
  `isEquitableRhoLatinSquare_and_hasDiagonalTail_iff_of_eq`.
-/

@[expose] public section

open scoped Graph

namespace Papers.arxiv_2606_28634

open Matrix

/-! ### 1. Capacity Bipartite Multigraph $\Gamma[X, [k]]$ -/

section SlackCapGraph

/-- Biadjacency matrix of the slack capacity multigraph $\Gamma[X, [k]]$, whose `(i, ℓ)` entry is
the maximum number of occurrences of symbol `ℓ` that can be added to row `i` of `M` without
exceeding `⌈(ρ ℓ : ℚ) / n⌉`. -/
noncomputable def slackCapMatrix (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) : Matrix (Fin r) (Fin k) ℕ :=
  Matrix.of fun i ℓ ↦ (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - (rowSymbolCount M) i ℓ).toNat

/-- Definitional unfolding of `slackCapMatrix`. -/
lemma slackCapMatrix_def (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (slackCapMatrix n ρ M) =
      Matrix.of fun i ℓ ↦ (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - (rowSymbolCount M) i ℓ).toNat :=
  rfl

/-- Entrywise evaluation of `slackCapMatrix`. -/
@[simp, grind =]
lemma slackCapMatrix_apply (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (i : Fin r) (ℓ : Fin k) :
    (slackCapMatrix n ρ M) i ℓ = (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - (rowSymbolCount M) i ℓ).toNat :=
  rfl

/-- For an equitable `ρ`-Latin rectangle `M` of order `n`, casting `slackCapMatrix n ρ M i ℓ` to
`ℤ` equals `⌈(ρ ℓ : ℚ) / n⌉ - rowSymbolCount M i ℓ`. -/
theorem natCast_slackCapMatrix_apply {n r k : ℕ} {ρ : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)} (hM_rect : (IsEquitableRhoLatinRect n ρ M))
    (i : Fin r) (ℓ : Fin k) :
    ((slackCapMatrix n ρ M) i ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - (rowSymbolCount M) i ℓ := by
  have hrow := ((isEquitableRhoLatinRect_iff n ρ M).mp hM_rect).2.1 i ℓ
  rw [slackCapMatrix_apply, Int.toNat_of_nonneg (by omega)]

/-- The slack capacity bipartite multigraph $\Gamma[X, [k]]$ on `Fin r ⊕ Fin k` associated to
`slackCapMatrix n ρ M`. -/
noncomputable def slackCapGraph (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) : Graph (Fin r ⊕ Fin k) (Fin r × Fin k × ℕ) :=
  Graph.ofBiadjMatrix ((slackCapMatrix n ρ M))

/-- Definitional unfolding of `slackCapGraph`. -/
lemma slackCapGraph_def (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (slackCapGraph n ρ M) = Graph.ofBiadjMatrix ((slackCapMatrix n ρ M)) :=
  rfl

/-- Left-vertex degree in `slackCapGraph n ρ M`: for an equitable `ρ`-Latin rectangle `M`, row
vertex `Sum.inl i` has degree `∑ ℓ, ⌈(ρ ℓ : ℚ) / n⌉ - r` in `ℤ`. -/
theorem degree_slackCapGraph_inl {n r k : ℕ} {ρ : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)} (hM_rect : (IsEquitableRhoLatinRect n ρ M)) (i : Fin r) :
    (((slackCapGraph n ρ M)).degree (.inl i) : ℤ) = ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - r := by
  rw [slackCapGraph_def, Graph.degree_ofBiadjMatrix_inl, Nat.cast_sum]
  simp_rw [natCast_slackCapMatrix_apply hM_rect, Finset.sum_sub_distrib, ← Nat.cast_sum,
    (sum_rowSymbolCount_univ M), Fintype.card_fin]

/-- Right-vertex degree in `slackCapGraph n ρ M`: for an equitable `ρ`-Latin rectangle `M`, symbol
vertex `Sum.inr ℓ` has degree `r * ⌈(ρ ℓ : ℚ) / n⌉ - symbolCount M ℓ` in `ℤ`. -/
theorem degree_slackCapGraph_inr {n r k : ℕ} {ρ : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)} (hM_rect : (IsEquitableRhoLatinRect n ρ M)) (ℓ : Fin k) :
    (((slackCapGraph n ρ M)).degree (.inr ℓ) : ℤ) =
      (r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - (symbolCount M) ℓ := by
  rw [slackCapGraph_def, Graph.degree_ofBiadjMatrix_inr, Nat.cast_sum]
  simp_rw [natCast_slackCapMatrix_apply hM_rect, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum,
    (sum_rowSymbolCount_eq_symbolCount M)]

/-- Edge multiplicity in `slackCapGraph n ρ M`: for an equitable `ρ`-Latin rectangle `M`, the
multiplicity between `Sum.inl i` and `Sum.inr ℓ` is `⌈(ρ ℓ : ℚ) / n⌉ - rowSymbolCount M i ℓ` in
`ℤ`. -/
theorem edgeMultiplicity_slackCapGraph_inl_inr {n r k : ℕ} {ρ : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)} (hM_rect : (IsEquitableRhoLatinRect n ρ M))
    (i : Fin r) (ℓ : Fin k) :
    (((slackCapGraph n ρ M)).edgeMultiplicity (.inl i) (.inr ℓ) : ℤ) =
      ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - (rowSymbolCount M) i ℓ := by
  rw [slackCapGraph_def, Graph.edgeMultiplicity_ofBiadjMatrix_inl_inr,
    natCast_slackCapMatrix_apply hM_rect]

/-- Under `1 ≤ n`, `r ≤ n`, `IsSymbolBudget n ρ`, and `IsEquitableRhoLatinRect n ρ M`, every row
vertex `Sum.inl i` in `slackCapGraph n ρ M` has degree at least `n - r`. -/
theorem sub_le_degree_slackCapGraph_inl {n r k : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    {ρ : Fin k → ℕ} (hρ : IsSymbolBudget n ρ)
    {M : Matrix (Fin r) (Fin r) (Fin k)} (hM_rect : (IsEquitableRhoLatinRect n ρ M)) (i : Fin r) :
    n - r ≤ ((slackCapGraph n ρ M)).degree (.inl i) := by
  have hsum := hρ.le_sum_ceil_div hn
  have hdeg := degree_slackCapGraph_inl hM_rect i
  rw [← Int.ofNat_le, Nat.cast_sub hr, hdeg]
  omega

end SlackCapGraph

/-! ### 2. Spanning-Subgraph Realization on `slackCapGraph` -/

section SpanningSubgraphBridge

private noncomputable def slackLeftEquiv (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    Fin r ≃ Graph.ofBiadjMatrixLeftFinset ((slackCapMatrix n ρ M)) :=
  Equiv.ofBijective
    (fun i ↦ ⟨⟨.inl i, (Graph.vertexSet_ofBiadjMatrix _).symm ▸ Set.mem_univ _⟩,
      (Graph.mem_ofBiadjMatrixLeftFinset_iff _ _).mpr ⟨i, rfl⟩⟩)
    ⟨fun _ _ h ↦ Sum.inl_injective (congrArg (fun v ↦ v.1.1) h), fun v ↦
      let ⟨i, hi⟩ := (Graph.mem_ofBiadjMatrixLeftFinset_iff _ v.1).mp v.2
      ⟨i, Subtype.ext (Subtype.ext hi.symm)⟩⟩

private noncomputable def slackRightEquiv (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    Fin k ≃ Graph.ofBiadjMatrixRightFinset ((slackCapMatrix n ρ M)) :=
  Equiv.ofBijective
    (fun ℓ ↦ ⟨⟨.inr ℓ, (Graph.vertexSet_ofBiadjMatrix _).symm ▸ Set.mem_univ _⟩,
      (Graph.mem_ofBiadjMatrixRightFinset_iff _ _).mpr ⟨ℓ, rfl⟩⟩)
    ⟨fun _ _ h ↦ Sum.inr_injective (congrArg (fun v ↦ v.1.1) h), fun v ↦
      let ⟨ℓ, hℓ⟩ := (Graph.mem_ofBiadjMatrixRightFinset_iff _ v.1).mp v.2
      ⟨ℓ, Subtype.ext (Subtype.ext hℓ.symm)⟩⟩

@[simp]
private lemma coe_slackLeftEquiv (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (i : Fin r) :
    ((slackLeftEquiv n ρ M i).1 : Fin r ⊕ Fin k) = .inl i :=
  rfl

@[simp]
private lemma coe_slackRightEquiv (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (ℓ : Fin k) :
    ((slackRightEquiv n ρ M ℓ).1 : Fin r ⊕ Fin k) = .inr ℓ :=
  rfl

private lemma degree_inl_of_isSpanningSubgraph_slackCapGraph {n r k : ℕ} {ρ : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    {H : Graph (Fin r ⊕ Fin k) (Fin r × Fin k × ℕ)} (hHG : H ≤s (slackCapGraph n ρ M))
    (i : Fin r) :
    H.degree (.inl i) = ∑ ℓ : Fin k, H.edgeMultiplicity (.inl i) (.inr ℓ) := by
  rw [slackCapGraph_def] at hHG
  have hB := Graph.isBipartition_ofBiadjMatrix ((slackCapMatrix n ρ M))
  have hdeg := hB.degree_of_isSpanningSubgraph_eq_sum_edgeMultiplicity_left
    (Graph.finite_edgeSet_ofBiadjMatrix _) hHG (slackLeftEquiv n ρ M i)
  rwa [coe_slackLeftEquiv, ← (slackRightEquiv n ρ M).sum_comp] at hdeg

private lemma degree_inr_of_isSpanningSubgraph_slackCapGraph {n r k : ℕ} {ρ : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    {H : Graph (Fin r ⊕ Fin k) (Fin r × Fin k × ℕ)} (hHG : H ≤s (slackCapGraph n ρ M))
    (ℓ : Fin k) :
    H.degree (.inr ℓ) = ∑ i : Fin r, H.edgeMultiplicity (.inl i) (.inr ℓ) := by
  rw [slackCapGraph_def] at hHG
  have hB := Graph.isBipartition_ofBiadjMatrix ((slackCapMatrix n ρ M))
  have hdeg := hB.degree_of_isSpanningSubgraph_eq_sum_edgeMultiplicity_right
    (Graph.finite_edgeSet_ofBiadjMatrix _) hHG (slackRightEquiv n ρ M ℓ)
  rwa [coe_slackRightEquiv, ← (slackLeftEquiv n ρ M).sum_comp] at hdeg

private lemma ncard_edgeSet_of_isSpanningSubgraph_slackCapGraph {n r k : ℕ} {ρ : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    {H : Graph (Fin r ⊕ Fin k) (Fin r × Fin k × ℕ)} (hHG : H ≤s (slackCapGraph n ρ M)) :
    H.edgeSet.ncard = ∑ i : Fin r, H.degree (.inl i) := by
  have hV : V(H) = Set.univ := by
    rw [hHG.vertexSet_eq, slackCapGraph_def, Graph.vertexSet_ofBiadjMatrix]
  have hfinG : E((slackCapGraph n ρ M)).Finite := by
    rw [slackCapGraph_def]; exact Graph.finite_edgeSet_ofBiadjMatrix ((slackCapMatrix n ρ M))
  have hfinH : Finite E(H) := hfinG.subset hHG.le.edgeSet_mono
  let eV : (Fin r ⊕ Fin k) ≃ V(H) :=
    { toFun := fun u ↦ ⟨u, hV.symm ▸ Set.mem_univ u⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype V(H) := Fintype.ofEquiv (Fin r ⊕ Fin k) eV
  have hhand := H.sum_degree_eq_two_mul_ncard_edgeSet
  rw [← eV.sum_comp] at hhand
  have heV : ∀ u : Fin r ⊕ Fin k, (eV u).1 = u := fun _ ↦ rfl
  simp_rw [heV] at hhand
  rw [Fintype.sum_sum_type] at hhand
  have hsumR : ∑ ℓ : Fin k, H.degree (.inr ℓ) = ∑ i : Fin r, H.degree (.inl i) := by
    simp_rw [degree_inr_of_isSpanningSubgraph_slackCapGraph hHG,
      degree_inl_of_isSpanningSubgraph_slackCapGraph hHG]
    exact Finset.sum_comm
  rw [hsumR] at hhand; change H.edgeSet.ncard = _; omega

/-- Equivalence between spanning subgraphs `H ≤s slackCapGraph n ρ M` with `r * (n - r)` edges
satisfying the degree and multiplicity conditions on `Fin r ⊕ Fin k` and nonnegative integer
matrices `Θ : Matrix (Fin r) (Fin k) ℕ` satisfying the corresponding row-sum, column-sum, and
entrywise conditions. -/
theorem exists_isSpanningSubgraph_slackCapGraph_iff_thetaMatrix (n : ℕ) {r k : ℕ}
    (ρ d : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (∃ H : Graph (Fin r ⊕ Fin k) (Fin r × Fin k × ℕ),
      H ≤s (slackCapGraph n ρ M) ∧
      H.edgeSet.ncard = r * (n - r) ∧
      (∀ i : Fin r, H.degree (.inl i) = n - r) ∧
      (∀ ℓ : Fin k, FloorRing.ApproxEq
        ((((ρ ℓ : ℤ) - (symbolCount M) ℓ - (H.degree (.inr ℓ) : ℤ)) : ℚ) /
          ((n - r : ℕ) : ℚ))
        ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ ℓ : Fin k,
        (H.degree (.inr ℓ) : ℤ) ≤ ⌊((ρ ℓ : ℚ) - (symbolCount M) ℓ - d ℓ) / 2⌋) ∧
      (∀ (i : Fin r) (ℓ : Fin k),
        FloorRing.ApproxEq
          (((H.edgeMultiplicity (.inl i) (.inr ℓ) + (rowSymbolCount M) i ℓ : ℕ) : ℤ) : ℚ)
          ((ρ ℓ : ℚ) / (n : ℚ)))) ↔
    (∃ Θ : Matrix (Fin r) (Fin k) ℕ,
      (∀ i : Fin r, ∑ ℓ : Fin k, Θ i ℓ = n - r) ∧
      (∀ ℓ : Fin k, FloorRing.ApproxEq
        ((((ρ ℓ : ℤ) - (symbolCount M) ℓ - ∑ i : Fin r, (Θ i ℓ : ℤ)) : ℚ) /
          ((n - r : ℕ) : ℚ))
        ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ ℓ : Fin k,
        (∑ i : Fin r, (Θ i ℓ : ℤ)) ≤ ⌊((ρ ℓ : ℚ) - (symbolCount M) ℓ - d ℓ) / 2⌋) ∧
      (∀ (i : Fin r) (ℓ : Fin k),
        FloorRing.ApproxEq (((Θ i ℓ + (rowSymbolCount M) i ℓ : ℕ) : ℤ) : ℚ)
          ((ρ ℓ : ℚ) / (n : ℚ)))) := by
  constructor
  · rintro ⟨H, hHG, -, hdegL, hdegR, hflR, hmult⟩
    have hsumR : ∀ ℓ : Fin k,
        ∑ i : Fin r, ((Matrix.of fun i ℓ ↦ H.edgeMultiplicity (.inl i) (.inr ℓ)) i ℓ : ℤ) =
          (H.degree (.inr ℓ) : ℤ) := fun ℓ ↦ by
      rw [degree_inr_of_isSpanningSubgraph_slackCapGraph hHG ℓ, Nat.cast_sum]; rfl
    refine ⟨Matrix.of fun i ℓ ↦ H.edgeMultiplicity (.inl i) (.inr ℓ),
      fun i ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun i ℓ ↦ hmult i ℓ⟩
    · simpa only [Matrix.of_apply, ← degree_inl_of_isSpanningSubgraph_slackCapGraph hHG i]
        using hdegL i
    · rw [hsumR ℓ]; exact hdegR ℓ
    · rw [hsumR ℓ]; exact hflR ℓ
  · rintro ⟨Θ, hrow, hcol, hfl, hentry⟩
    have hB := Graph.isBipartition_ofBiadjMatrix ((slackCapMatrix n ρ M))
    have hfin := Graph.finite_edgeSet_ofBiadjMatrix ((slackCapMatrix n ρ M))
    let B : Matrix (Graph.ofBiadjMatrixLeftFinset ((slackCapMatrix n ρ M)))
        (Graph.ofBiadjMatrixRightFinset ((slackCapMatrix n ρ M))) ℕ :=
      Matrix.of fun x y ↦ Θ ((slackLeftEquiv n ρ M).symm x) ((slackRightEquiv n ρ M).symm y)
    have hle : ∀ x y, B x y ≤ (Graph.ofBiadjMatrix ((slackCapMatrix n ρ M))).biadjMatrix
        (Graph.ofBiadjMatrixLeftFinset ((slackCapMatrix n ρ M)))
        (Graph.ofBiadjMatrixRightFinset ((slackCapMatrix n ρ M))) x y := by
      intro x y
      obtain ⟨i, rfl⟩ := (slackLeftEquiv n ρ M).surjective x
      obtain ⟨ℓ, rfl⟩ := (slackRightEquiv n ρ M).surjective y
      simp only [B, Matrix.of_apply, Equiv.symm_apply_apply, Graph.biadjMatrix_apply,
        coe_slackLeftEquiv, coe_slackRightEquiv, Graph.edgeMultiplicity_ofBiadjMatrix_inl_inr,
        slackCapMatrix_apply]
      have hceil := ((FloorRing.intCast_approxEq_iff _ _).mp (hentry i ℓ)).2
      rw [Nat.cast_add] at hceil
      exact (Int.le_toNat (by omega)).mpr (by omega)
    obtain ⟨H, hHG', hHmult⟩ :=
      (hB.exists_isSpanningSubgraph_edgeMultiplicity_eq_iff hfin B).mpr hle
    have hHG : H ≤s (slackCapGraph n ρ M) := by rwa [slackCapGraph_def]
    have hmult_eq : ∀ (i : Fin r) (ℓ : Fin k), H.edgeMultiplicity (.inl i) (.inr ℓ) = Θ i ℓ := by
      intro i ℓ
      simpa only [B, Matrix.of_apply, Equiv.symm_apply_apply, coe_slackLeftEquiv,
        coe_slackRightEquiv] using hHmult (slackLeftEquiv n ρ M i) (slackRightEquiv n ρ M ℓ)
    have hdegL : ∀ i : Fin r, H.degree (.inl i) = n - r := fun i ↦ by
      rw [degree_inl_of_isSpanningSubgraph_slackCapGraph hHG i]
      simp_rw [hmult_eq]
      exact hrow i
    have hdegR : ∀ ℓ : Fin k, (H.degree (.inr ℓ) : ℤ) = ∑ i : Fin r, (Θ i ℓ : ℤ) := fun ℓ ↦ by
      rw [degree_inr_of_isSpanningSubgraph_slackCapGraph hHG ℓ, Nat.cast_sum]
      simp_rw [hmult_eq]
    refine ⟨H, hHG, ?_, hdegL, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun i ℓ ↦ ?_⟩
    · rw [ncard_edgeSet_of_isSpanningSubgraph_slackCapGraph hHG]
      simp_rw [hdegL, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · rw [hdegR ℓ]; exact hcol ℓ
    · rw [hdegR ℓ]; exact hfl ℓ
    · rw [hmult_eq i ℓ]; exact hentry i ℓ

end SpanningSubgraphBridge

/-! ### 3. Complement Matrix Reduction (`IsTildeThetaMatrix`) and Cymer–Kano Equivalence -/

section TildeThetaAndCymerKano

/-- Complement subgraph condition $\tilde{\Theta} \subseteq \tilde{\Gamma}$ and row/column degree
bounds encoded on a matrix `Θ_tilde : Matrix (Fin r) (Fin k) ℕ`. -/
def IsTildeThetaMatrix (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (Θ_tilde : Matrix (Fin r) (Fin k) ℕ) : Prop :=
  (∀ (i : Fin r) (ℓ : Fin k),
    Θ_tilde i ℓ ≤
      if ¬ n ∣ ρ ℓ ∧ ((rowSymbolCount M) i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ then 1 else 0) ∧
  (∀ i : Fin r, (∑ ℓ : Fin k, (Θ_tilde i ℓ : ℤ)) = ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) ∧
  (∀ ℓ : Fin k, (∑ i : Fin r, (Θ_tilde i ℓ : ℤ)) ≤ (n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ∧
  (∀ ℓ : Fin k,
    (n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ +
        (r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) - ρ ℓ ≤
      ∑ i : Fin r, (Θ_tilde i ℓ : ℤ)) ∧
  ∀ ℓ : Fin k,
    (r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋ ≤
      ∑ i : Fin r, (Θ_tilde i ℓ : ℤ)

/-- Definitional unfolding of `IsTildeThetaMatrix`. -/
lemma isTildeThetaMatrix_def (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (Θ_tilde : Matrix (Fin r) (Fin k) ℕ) :
    (IsTildeThetaMatrix n ρ d M) Θ_tilde =
      ((∀ (i : Fin r) (ℓ : Fin k),
        Θ_tilde i ℓ ≤
          if ¬ n ∣ ρ ℓ ∧ ((rowSymbolCount M) i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ then 1 else 0) ∧
      (∀ i : Fin r, (∑ ℓ : Fin k, (Θ_tilde i ℓ : ℤ)) = ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) ∧
      (∀ ℓ : Fin k, (∑ i : Fin r, (Θ_tilde i ℓ : ℤ)) ≤ (n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ∧
      (∀ ℓ : Fin k,
        (n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ +
            (r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) - ρ ℓ ≤
          ∑ i : Fin r, (Θ_tilde i ℓ : ℤ)) ∧
      ∀ ℓ : Fin k,
        (r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋ ≤
          ∑ i : Fin r, (Θ_tilde i ℓ : ℤ)) :=
  rfl

/-- Characterization of `IsTildeThetaMatrix`. -/
@[simp, grind =]
lemma isTildeThetaMatrix_iff (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (Θ_tilde : Matrix (Fin r) (Fin k) ℕ) :
    (IsTildeThetaMatrix n ρ d M) Θ_tilde ↔
      (∀ (i : Fin r) (ℓ : Fin k),
        Θ_tilde i ℓ ≤
          if ¬ n ∣ ρ ℓ ∧ ((rowSymbolCount M) i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ then 1 else 0) ∧
      (∀ i : Fin r, (∑ ℓ : Fin k, (Θ_tilde i ℓ : ℤ)) = ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) ∧
      (∀ ℓ : Fin k, (∑ i : Fin r, (Θ_tilde i ℓ : ℤ)) ≤ (n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ∧
      (∀ ℓ : Fin k,
        (n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ +
            (r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) - ρ ℓ ≤
          ∑ i : Fin r, (Θ_tilde i ℓ : ℤ)) ∧
      ∀ ℓ : Fin k,
        (r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋ ≤
          ∑ i : Fin r, (Θ_tilde i ℓ : ℤ) :=
  Iff.rfl

private lemma floor_add_symbolCount_div_two (a c m : ℕ) :
    ⌊((a : ℚ) + m - c) / 2⌋ = ⌊((a : ℚ) - m - c) / 2⌋ + (m : ℤ) := by
  have heq : ((a : ℚ) + m - c) / 2 = ((a : ℚ) - m - c) / 2 + ((m : ℤ) : ℚ) := by
    push_cast; ring
  rw [heq, Int.floor_add_intCast]

private lemma approxEq_residual_div_iff {n r : ℕ} (hrlt : r < n) (a m : ℕ) (D : ℤ) (b : ℚ) :
    FloorRing.ApproxEq ((((a : ℤ) - m - D) : ℚ) / ((n - r : ℕ) : ℚ)) b ↔
      ((n : ℤ) - r) * ⌊b⌋ ≤ (a : ℤ) - m - D ∧ (a : ℤ) - m - D ≤ ((n : ℤ) - r) * ⌈b⌉ := by
  have hpos : (0 : ℚ) < ((n - r : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hrlt
  have hnum : (((a : ℤ) - m - D) : ℚ) = (((a : ℤ) - (m : ℤ) - D : ℤ) : ℚ) := by push_cast; ring
  have hsub : (((n - r : ℕ) : ℤ) : ℚ) = ((n - r : ℕ) : ℚ) := Int.cast_natCast (n - r)
  have hZ : ((n - r : ℕ) : ℤ) = (n : ℤ) - r := Nat.cast_sub hrlt.le
  rw [hnum, FloorRing.approxEq_iff, le_div_iff₀ hpos, div_le_iff₀ hpos, ← hsub,
    mul_comm (⌊b⌋ : ℚ), mul_comm (⌈b⌉ : ℚ), ← Int.cast_mul, ← Int.cast_mul, Int.cast_le,
    Int.cast_le, hZ]

private lemma tilde_le_slackCapMatrix {n r k : ℕ} {ρ : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)} {Θ_tilde : Matrix (Fin r) (Fin k) ℕ}
    (hcap : ∀ (i : Fin r) (ℓ : Fin k),
      Θ_tilde i ℓ ≤
        if ¬ n ∣ ρ ℓ ∧ ((rowSymbolCount M) i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ then 1 else 0)
    (i : Fin r) (ℓ : Fin k) :
    Θ_tilde i ℓ ≤ (slackCapMatrix n ρ M) i ℓ := by
  have hc := hcap i ℓ
  rw [slackCapMatrix_apply]
  split_ifs at hc with h
  · exact hc.trans ((Int.le_toNat (by omega)).mpr (by omega))
  · omega

private lemma tilde_le_ceil_sub_floor {n r k : ℕ} (hn : 1 ≤ n) {ρ : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)} {Θ_tilde : Matrix (Fin r) (Fin k) ℕ}
    (hcap : ∀ (i : Fin r) (ℓ : Fin k),
      Θ_tilde i ℓ ≤
        if ¬ n ∣ ρ ℓ ∧ ((rowSymbolCount M) i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ then 1 else 0)
    (i : Fin r) (ℓ : Fin k) :
    (Θ_tilde i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ := by
  have hc := hcap i ℓ
  have hfc : ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ := Int.floor_le_ceil _
  split_ifs at hc with h
  · have hdiff := (not_dvd_iff_ceil_div_eq_floor_div_add_one hn).mp h.1; omega
  · omega

private lemma le_tildeCap_of_bounds {n : ℕ} (hn : 1 ≤ n) {m r_cnt t : ℕ}
    (hlo : ⌊(m : ℚ) / (n : ℚ)⌋ ≤ (r_cnt : ℤ) + (⌈(m : ℚ) / (n : ℚ)⌉ - r_cnt - t))
    (hhi : (r_cnt : ℤ) ≤ ⌈(m : ℚ) / (n : ℚ)⌉)
    (ht : (t : ℤ) ≤ ⌈(m : ℚ) / (n : ℚ)⌉ - r_cnt) :
    t ≤ if ¬ n ∣ m ∧ (r_cnt : ℤ) < ⌈(m : ℚ) / (n : ℚ)⌉ then 1 else 0 := by
  split_ifs with h
  · have hdiff := (not_dvd_iff_ceil_div_eq_floor_div_add_one hn).mp h.1; omega
  · by_cases hdiv : n ∣ m
    · have heq := (dvd_iff_ceil_div_eq_floor_div hn).mp hdiv; omega
    · have hge : ⌈(m : ℚ) / (n : ℚ)⌉ ≤ (r_cnt : ℤ) := by
        by_contra hlt; exact h ⟨hdiv, not_le.mp hlt⟩
      omega

private noncomputable def complSlackMatrix (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (A : Matrix (Fin r) (Fin k) ℕ) :
    Matrix (Fin r) (Fin k) ℕ :=
  Matrix.of fun i ℓ ↦ (slackCapMatrix n ρ M) i ℓ - A i ℓ

private lemma complSlackMatrix_cast {n r k : ℕ} {ρ : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)} (hM_rect : (IsEquitableRhoLatinRect n ρ M))
    {A : Matrix (Fin r) (Fin k) ℕ} (hle : ∀ i ℓ, A i ℓ ≤ (slackCapMatrix n ρ M) i ℓ)
    (i : Fin r) (ℓ : Fin k) :
    (complSlackMatrix n ρ M A i ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - (rowSymbolCount M) i ℓ - A i ℓ :=
      by
  change (((slackCapMatrix n ρ M) i ℓ - A i ℓ : ℕ) : ℤ) = _
  rw [Nat.cast_sub (hle i ℓ), natCast_slackCapMatrix_apply hM_rect]

private lemma sum_complSlackMatrix_col {n r k : ℕ} {ρ : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)} (hM_rect : (IsEquitableRhoLatinRect n ρ M))
    {A : Matrix (Fin r) (Fin k) ℕ} (hle : ∀ i ℓ, A i ℓ ≤ (slackCapMatrix n ρ M) i ℓ) (ℓ : Fin k) :
    ∑ i : Fin r, (complSlackMatrix n ρ M A i ℓ : ℤ) =
      (r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - (symbolCount M) ℓ - ∑ i : Fin r, (A i ℓ : ℤ) := by
  simp_rw [complSlackMatrix_cast hM_rect hle, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum,
    (sum_rowSymbolCount_eq_symbolCount M)]

/-- For `1 ≤ n`, `r < n`, and an equitable `ρ`-Latin rectangle `M` of order `n`, there exists a
matrix `Θ : Matrix (Fin r) (Fin k) ℕ` satisfying the row-sum, residual-average, diagonal-slack,
and entrywise near-equality conditions if and only if its complement in `slackCapMatrix n ρ M`
satisfies `IsTildeThetaMatrix n ρ d M`. -/
theorem exists_thetaMatrix_iff_tildeThetaMatrix {n r k : ℕ}
    (hn : 1 ≤ n) (hrlt : r < n) {ρ d : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    (hM_rect : (IsEquitableRhoLatinRect n ρ M)) :
    (∃ Θ : Matrix (Fin r) (Fin k) ℕ,
      (∀ i : Fin r, ∑ ℓ : Fin k, Θ i ℓ = n - r) ∧
      (∀ ℓ : Fin k, FloorRing.ApproxEq
        ((((ρ ℓ : ℤ) - (symbolCount M) ℓ - ∑ i : Fin r, (Θ i ℓ : ℤ)) : ℚ) /
          ((n - r : ℕ) : ℚ))
        ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ ℓ : Fin k,
        (∑ i : Fin r, (Θ i ℓ : ℤ)) ≤ ⌊((ρ ℓ : ℚ) - (symbolCount M) ℓ - d ℓ) / 2⌋) ∧
      (∀ (i : Fin r) (ℓ : Fin k),
        FloorRing.ApproxEq (((Θ i ℓ + (rowSymbolCount M) i ℓ : ℕ) : ℤ) : ℚ)
          ((ρ ℓ : ℚ) / (n : ℚ)))) ↔
      ∃ Θ_tilde : Matrix (Fin r) (Fin k) ℕ, (IsTildeThetaMatrix n ρ d M) Θ_tilde := by
  constructor
  · rintro ⟨Θ, hrow, hcol, hfl, hentry⟩
    have hΘ_le : ∀ i ℓ, Θ i ℓ ≤ (slackCapMatrix n ρ M) i ℓ := fun i ℓ ↦ by
      have hhi := ((FloorRing.intCast_approxEq_iff _ _).mp (hentry i ℓ)).2
      rw [Nat.cast_add] at hhi
      rw [← Int.ofNat_le, natCast_slackCapMatrix_apply hM_rect]; omega
    have hcast := complSlackMatrix_cast hM_rect hΘ_le
    have hcol_sum := sum_complSlackMatrix_col hM_rect hΘ_le
    refine ⟨complSlackMatrix n ρ M Θ, (isTildeThetaMatrix_iff n ρ d M _).mpr
      ⟨fun i ℓ ↦ ?_, fun i ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩⟩
    · have hlo := ((FloorRing.intCast_approxEq_iff _ _).mp (hentry i ℓ)).1
      rw [Nat.cast_add] at hlo
      have hrow_le := ((isEquitableRhoLatinRect_iff n ρ M).mp hM_rect).2.1 i ℓ
      exact le_tildeCap_of_bounds hn (by linarith [hcast i ℓ]) hrow_le (by linarith [hcast i ℓ])
    · simp_rw [hcast, Finset.sum_sub_distrib, ← Nat.cast_sum, (sum_rowSymbolCount_univ M),
        Fintype.card_fin, hrow i, Nat.cast_sub hrlt.le]
      ring
    · have hhi := ((approxEq_residual_div_iff hrlt (ρ ℓ) ((symbolCount M) ℓ) _ _).mp (hcol ℓ)).2
      rw [hcol_sum ℓ]; linarith
    · have hlo := ((approxEq_residual_div_iff hrlt (ρ ℓ) ((symbolCount M) ℓ) _ _).mp (hcol ℓ)).1
      rw [hcol_sum ℓ]; linarith
    · have hshift := floor_add_symbolCount_div_two (ρ ℓ) (d ℓ) ((symbolCount M) ℓ)
      rw [hcol_sum ℓ, hshift]; linarith [hfl ℓ]
  · rintro ⟨Θ_tilde, htilde⟩
    obtain ⟨hcap, hrow_t, hcol_hi, hcol_lo, hcol_slack⟩ :=
      (isTildeThetaMatrix_iff n ρ d M Θ_tilde).mp htilde
    have hle_cap := tilde_le_slackCapMatrix hcap
    have hcast := complSlackMatrix_cast hM_rect hle_cap
    have hcol_sum := sum_complSlackMatrix_col hM_rect hle_cap
    refine ⟨complSlackMatrix n ρ M Θ_tilde, fun i ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun i ℓ ↦ ?_⟩
    · apply Int.ofNat_inj.mp
      rw [Nat.cast_sum, Nat.cast_sub hrlt.le]
      simp_rw [hcast, Finset.sum_sub_distrib, hrow_t i, ← Nat.cast_sum, (sum_rowSymbolCount_univ M),
        Fintype.card_fin]
      ring
    · rw [approxEq_residual_div_iff hrlt (ρ ℓ) ((symbolCount M) ℓ), hcol_sum ℓ]
      exact ⟨by linarith [hcol_lo ℓ], by linarith [hcol_hi ℓ]⟩
    · have hshift := floor_add_symbolCount_div_two (ρ ℓ) (d ℓ) ((symbolCount M) ℓ)
      rw [hcol_sum ℓ]; linarith [hcol_slack ℓ]
    · rw [FloorRing.intCast_approxEq_iff, Nat.cast_add, hcast i ℓ]
      have hdiff := tilde_le_ceil_sub_floor hn hcap i ℓ
      exact ⟨by omega, by omega⟩

private noncomputable def freeBipGraph (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) : SimpleGraph (Fin r ⊕ freeSymbols n ρ) :=
  SimpleGraph.ofBipartiteRel fun i y ↦ ((rowSymbolCount M) i y.1 : ℤ) < ⌈(ρ y.1 : ℚ) / (n : ℚ)⌉

private def rowTargetZ (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) : ℤ :=
  ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n

private def symCapUpperZ (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (ℓ : Fin k) : ℤ :=
  (n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ

private noncomputable def symCapLowerZ (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (ℓ : Fin k) : ℤ :=
  max ((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋)
    (max ((n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ +
      (r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) - ρ ℓ) 0)

private noncomputable def tildeLower (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) : Fin r ⊕ freeSymbols n ρ → ℕ :=
  Sum.elim (fun _ ↦ (rowTargetZ n ρ).toNat) (fun y ↦ (symCapLowerZ n ρ d M y.1).toNat)

private def tildeUpper (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ) : Fin r ⊕ freeSymbols n ρ → ℕ :=
  Sum.elim (fun _ ↦ (rowTargetZ n ρ).toNat) (fun y ↦ (symCapUpperZ n ρ y.1).toNat)

private lemma symCapLowerZ_le_symCapUpperZ {n r k : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    {ρ d : Fin k → ℕ} {M : Matrix (Fin r) (Fin r) (Fin k)} {ℓ : Fin k}
    (h1 : (ρ ℓ : ℤ) - (symbolCount M) ℓ ≤ 2 * ((n : ℤ) - r) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - d ℓ) :
    symCapLowerZ n ρ d M ℓ ≤ symCapUpperZ n ρ ℓ := by
  have hup0 : 0 ≤ symCapUpperZ n ρ ℓ := by
    dsimp [symCapUpperZ]; linarith [le_mul_ceil_div (ρ ℓ) hn]
  refine max_le ?_ (max_le ?_ hup0)
  · dsimp [symCapUpperZ]
    suffices hfl :
        (r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ≤
          ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋ by omega
    rw [Int.le_floor]
    have h2 :
        2 * ((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ)) ≤
          (ρ ℓ : ℤ) + (symbolCount M) ℓ - d ℓ := by linarith
    have h2q :
        2 * (((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ -
          ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) : ℤ) : ℚ) ≤
          (ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ := by exact_mod_cast h2
    linarith
  · have hfc : ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ := Int.floor_le_ceil _
    have hnr : 0 ≤ ((n : ℤ) - r) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) :=
      mul_nonneg (by omega) (by omega)
    dsimp [symCapUpperZ]; linarith

private lemma degree_bipartite_sub_inl {X Y : Type*} [Fintype X] [Fintype Y]
    {F : SimpleGraph (X ⊕ Y)} [DecidableRel F.Adj]
    (hL : ∀ x₁ x₂ : X, ¬ F.Adj (.inl x₁) (.inl x₂)) (x : X) :
    F.degree (.inl x) = ∑ y : Y, if F.Adj (.inl x) (.inr y) then 1 else 0 := by
  have hfin : F.neighborFinset (.inl x) =
      Finset.univ.filter (fun v : X ⊕ Y ↦ F.Adj (.inl x) v) := by
    ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [← F.card_neighborFinset_eq_degree, hfin, Finset.card_filter, Fintype.sum_sum_type]
  have hzero : (∑ x' : X, if F.Adj (.inl x) (.inl x') then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun x' _ ↦ by simp [hL x x']
  rw [hzero, zero_add]

private lemma degree_bipartite_sub_inr {X Y : Type*} [Fintype X] [Fintype Y]
    {F : SimpleGraph (X ⊕ Y)} [DecidableRel F.Adj]
    (hR : ∀ y₁ y₂ : Y, ¬ F.Adj (.inr y₁) (.inr y₂)) (y : Y) :
    F.degree (.inr y) = ∑ x : X, if F.Adj (.inl x) (.inr y) then 1 else 0 := by
  have hfin : F.neighborFinset (.inr y) =
      Finset.univ.filter (fun v : X ⊕ Y ↦ F.Adj (.inr y) v) := by
    ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [← F.card_neighborFinset_eq_degree, hfin, Finset.card_filter, Fintype.sum_sum_type]
  have hzero : (∑ y' : Y, if F.Adj (.inr y) (.inr y') then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun y' _ ↦ by simp [hR y y']
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [F.adj_comm]

private noncomputable def tildeSubgraph (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (Θ_tilde : Matrix (Fin r) (Fin k) ℕ) : SimpleGraph (Fin r ⊕ freeSymbols n ρ) :=
  SimpleGraph.ofBipartiteRel fun i y ↦ Θ_tilde i y.1 = 1

private noncomputable def factorTildeMatrix (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (F : SimpleGraph (Fin r ⊕ freeSymbols n ρ)) : Matrix (Fin r) (Fin k) ℕ := by
  classical exact Matrix.of fun i ℓ ↦
    if h : ℓ ∈ freeSymbols n ρ then (if F.Adj (.inl i) (.inr ⟨ℓ, h⟩) then 1 else 0) else 0

private lemma factorTildeMatrix_apply_of_mem (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (F : SimpleGraph (Fin r ⊕ freeSymbols n ρ)) [DecidableRel F.Adj]
    (i : Fin r) {ℓ : Fin k} (h : ℓ ∈ freeSymbols n ρ) :
    factorTildeMatrix n ρ F i ℓ = if F.Adj (.inl i) (.inr ⟨ℓ, h⟩) then 1 else 0 := by
  classical simp only [factorTildeMatrix, Matrix.of_apply, h, ↓reduceDIte]; split_ifs <;> rfl

private lemma factorTildeMatrix_apply_of_notMem (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (F : SimpleGraph (Fin r ⊕ freeSymbols n ρ))
    (i : Fin r) {ℓ : Fin k} (h : ℓ ∉ freeSymbols n ρ) :
    factorTildeMatrix n ρ F i ℓ = 0 := by
  classical simp only [factorTildeMatrix, Matrix.of_apply, h, ↓reduceDIte]

private lemma freeBipGraph_bipartite (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (∀ x₁ x₂, ¬ (freeBipGraph n ρ M).Adj (.inl x₁) (.inl x₂)) ∧
      (∀ y₁ y₂, ¬ (freeBipGraph n ρ M).Adj (.inr y₁) (.inr y₂)) :=
  SimpleGraph.ofBipartiteRel_bipartite _

private lemma exists_tildeThetaMatrix_iff_hasGFFactor {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ d : Fin k → ℕ} (hρ : IsSymbolBudget n ρ)
    {M : Matrix (Fin r) (Fin r) (Fin k)} (h1 : (NCond1 n ρ d M)) :
    (∃ Θ_tilde : Matrix (Fin r) (Fin k) ℕ, (IsTildeThetaMatrix n ρ d M) Θ_tilde) ↔
      (freeBipGraph n ρ M).HasGFFactor (tildeLower n ρ d M) (tildeUpper n ρ) := by
  classical
  have hbip := freeBipGraph_bipartite n ρ M
  have hrow_cast : ((rowTargetZ n ρ).toNat : ℤ) = rowTargetZ n ρ :=
    Int.toNat_of_nonneg (by dsimp [rowTargetZ]; linarith [hρ.le_sum_ceil_div hn])
  have hup_nonneg : ∀ ℓ : Fin k, 0 ≤ symCapUpperZ n ρ ℓ := fun ℓ ↦ by
    dsimp [symCapUpperZ]; linarith [le_mul_ceil_div (ρ ℓ) hn]
  have hlo_nonneg : ∀ ℓ : Fin k, 0 ≤ symCapLowerZ n ρ d M ℓ := fun ℓ ↦ by
    dsimp [symCapLowerZ]; omega
  rw [SimpleGraph.hasGFFactor_iff]
  constructor
  · rintro ⟨Θ_tilde, htilde⟩
    obtain ⟨hcap, hrow, hhi, hlo_round, hlo_slack⟩ :=
      (isTildeThetaMatrix_iff n ρ d M Θ_tilde).mp htilde
    have hval : ∀ (i : Fin r) (y : freeSymbols n ρ),
        (if (tildeSubgraph n ρ Θ_tilde).Adj (.inl i) (.inr y) then 1 else 0) =
          Θ_tilde i y.1 := fun i y ↦ by
      have hadj : (tildeSubgraph n ρ Θ_tilde).Adj (.inl i) (.inr y) ↔ Θ_tilde i y.1 = 1 := Iff.rfl
      simp only [hadj]; have hc := hcap i y.1; split_ifs at hc ⊢ <;> omega
    have hFG : tildeSubgraph n ρ Θ_tilde ≤ freeBipGraph n ρ M := by
      rintro (i₁ | y₁) (i₂ | y₂) hadj
      · exact False.elim (SimpleGraph.not_ofBipartiteRel_adj_inl_inl _ i₁ i₂ hadj)
      · rw [tildeSubgraph, SimpleGraph.ofBipartiteRel_adj_inl_inr] at hadj
        rw [freeBipGraph, SimpleGraph.ofBipartiteRel_adj_inl_inr]
        have hc := hcap i₁ y₂.1; rw [hadj] at hc; split_ifs at hc with h
        · exact h.2
        · omega
      · rw [tildeSubgraph, SimpleGraph.ofBipartiteRel_adj_inr_inl] at hadj
        rw [freeBipGraph, SimpleGraph.ofBipartiteRel_adj_inr_inl]
        have hc := hcap i₂ y₁.1; rw [hadj] at hc; split_ifs at hc with h
        · exact h.2
        · omega
      · exact False.elim (SimpleGraph.not_ofBipartiteRel_adj_inr_inr _ y₁ y₂ hadj)
    refine ⟨tildeSubgraph n ρ Θ_tilde, SimpleGraph.isGFFactor_iff_degree.mpr ⟨hFG, ?_⟩⟩
    rintro (i | y)
    · have hL_t : ∀ x₁ x₂ : Fin r, ¬ (tildeSubgraph n ρ Θ_tilde).Adj (.inl x₁) (.inl x₂) :=
        SimpleGraph.not_ofBipartiteRel_adj_inl_inl _
      have hdeg : ((tildeSubgraph n ρ Θ_tilde).degree (.inl i) : ℤ) =
          ∑ ℓ : Fin k, (Θ_tilde i ℓ : ℤ) := by
        rw [degree_bipartite_sub_inl hL_t, Nat.cast_sum,
          Finset.sum_congr rfl fun y _ ↦ congrArg (Nat.cast : ℕ → ℤ) (hval i y),
          Finset.sum_coe_sort (freeSymbols n ρ) (fun ℓ ↦ (Θ_tilde i ℓ : ℤ))]
        refine Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hnot ↦ ?_
        have hdiv : n ∣ ρ ℓ := not_not.mp ((mem_freeSymbols_iff n ρ ℓ).not.mp hnot)
        have hc := hcap i ℓ
        simp only [hdiv, not_true_eq_false, false_and, ↓reduceIte, nonpos_iff_eq_zero] at hc
        exact_mod_cast hc
      have hEq : (tildeSubgraph n ρ Θ_tilde).degree (.inl i) = (rowTargetZ n ρ).toNat := by
        apply Int.ofNat_inj.mp; rw [hdeg, hrow i, hrow_cast]; rfl
      simp [tildeLower, tildeUpper, hEq]
    · have hR_t : ∀ y₁ y₂ : freeSymbols n ρ,
          ¬ (tildeSubgraph n ρ Θ_tilde).Adj (.inr y₁) (.inr y₂) :=
        SimpleGraph.not_ofBipartiteRel_adj_inr_inr _
      have hdeg : ((tildeSubgraph n ρ Θ_tilde).degree (.inr y) : ℤ) =
          ∑ i : Fin r, (Θ_tilde i y.1 : ℤ) := by
        rw [degree_bipartite_sub_inr hR_t, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg (Nat.cast : ℕ → ℤ) (hval i y)
      dsimp only [tildeLower, tildeUpper, Sum.elim_inr]
      exact ⟨by
        rw [← Int.ofNat_le, Int.toNat_of_nonneg (hlo_nonneg y.1), hdeg]
        exact max_le (hlo_slack y.1) (max_le (hlo_round y.1) (by omega)),
        by rw [← Int.ofNat_le, Int.toNat_of_nonneg (hup_nonneg y.1), hdeg]; exact hhi y.1⟩
  · rintro ⟨F, hF⟩
    obtain ⟨hFG, hdeg⟩ := SimpleGraph.isGFFactor_iff_degree.mp hF
    have hL_F : ∀ x₁ x₂ : Fin r, ¬ F.Adj (.inl x₁) (.inl x₂) := fun x₁ x₂ h ↦ hbip.1 x₁ x₂ (hFG h)
    have hR_F : ∀ y₁ y₂ : freeSymbols n ρ, ¬ F.Adj (.inr y₁) (.inr y₂) :=
      fun y₁ y₂ h ↦ hbip.2 y₁ y₂ (hFG h)
    have hcol_free : ∀ y : freeSymbols n ρ,
        ∑ i : Fin r, (factorTildeMatrix n ρ F i y.1 : ℤ) = (F.degree (.inr y) : ℤ) := fun y ↦ by
      rw [degree_bipartite_sub_inr hR_F, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        congrArg (Nat.cast : ℕ → ℤ) (factorTildeMatrix_apply_of_mem n ρ F i y.2)
    have hcol_forced : ∀ ℓ : Fin k, n ∣ ρ ℓ → ∑ i : Fin r, (factorTildeMatrix n ρ F i ℓ : ℤ) = 0 :=
      fun ℓ hdiv ↦ Finset.sum_eq_zero fun i _ ↦ by
        have hnot : ℓ ∉ freeSymbols n ρ := (mem_freeSymbols_iff n ρ ℓ).not.mpr (not_not.mpr hdiv)
        rw [factorTildeMatrix_apply_of_notMem n ρ F i hnot, Nat.cast_zero]
    have hfree_lo : ∀ (ℓ : Fin k) (hfree : ℓ ∈ freeSymbols n ρ),
        symCapLowerZ n ρ d M ℓ ≤ ∑ i : Fin r, (factorTildeMatrix n ρ F i ℓ : ℤ) :=
      fun ℓ hfree ↦ by
        have hb := (hdeg (.inr ⟨ℓ, hfree⟩)).1
        dsimp only [tildeLower, Sum.elim_inr] at hb
        rw [hcol_free ⟨ℓ, hfree⟩, ← Int.toNat_of_nonneg (hlo_nonneg ℓ)]
        exact_mod_cast hb
    refine ⟨factorTildeMatrix n ρ F, (isTildeThetaMatrix_iff n ρ d M _).mpr
      ⟨fun i ℓ ↦ ?_, fun i ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩⟩
    · by_cases hfree : ℓ ∈ freeSymbols n ρ
      · rw [factorTildeMatrix_apply_of_mem n ρ F i hfree]
        have hndiv : ¬ n ∣ ρ ℓ := (mem_freeSymbols_iff n ρ ℓ).mp hfree
        by_cases hadj : F.Adj (.inl i) (.inr ⟨ℓ, hfree⟩)
        · have hG := hFG hadj
          rw [freeBipGraph, SimpleGraph.ofBipartiteRel_adj_inl_inr] at hG
          simp [hadj, hndiv, hG]
        · simp [hadj]
      · rw [factorTildeMatrix_apply_of_notMem n ρ F i hfree]; exact Nat.zero_le _
    · have hsum_row : ∑ ℓ : Fin k, factorTildeMatrix n ρ F i ℓ = F.degree (.inl i) := by
        have h1' : ∑ ℓ : Fin k, factorTildeMatrix n ρ F i ℓ =
            ∑ ℓ ∈ freeSymbols n ρ, factorTildeMatrix n ρ F i ℓ :=
          (Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hnot ↦
            factorTildeMatrix_apply_of_notMem n ρ F i hnot).symm
        have huniv : (Finset.univ : Finset (freeSymbols n ρ)) = (freeSymbols n ρ).attach :=
          Finset.ext fun _ ↦ by simp
        rw [h1', ← Finset.sum_attach (freeSymbols n ρ) (fun ℓ ↦ factorTildeMatrix n ρ F i ℓ),
          degree_bipartite_sub_inl hL_F, huniv]
        exact Finset.sum_congr rfl fun y _ ↦ factorTildeMatrix_apply_of_mem n ρ F i y.2
      have hb := hdeg (.inl i)
      dsimp only [tildeLower, tildeUpper, Sum.elim_inl] at hb
      rw [← Nat.cast_sum, hsum_row, le_antisymm hb.2 hb.1, hrow_cast]; rfl
    · by_cases hfree : ℓ ∈ freeSymbols n ρ
      · have hb := (hdeg (.inr ⟨ℓ, hfree⟩)).2
        dsimp only [tildeUpper, Sum.elim_inr] at hb
        change _ ≤ symCapUpperZ n ρ ℓ
        rw [hcol_free ⟨ℓ, hfree⟩, ← Int.toNat_of_nonneg (hup_nonneg ℓ)]
        exact_mod_cast hb
      · have hdiv : n ∣ ρ ℓ := not_not.mp ((mem_freeSymbols_iff n ρ ℓ).not.mp hfree)
        rw [hcol_forced ℓ hdiv]; linarith [mul_ceil_div_eq_of_dvd hn hdiv]
    · by_cases hfree : ℓ ∈ freeSymbols n ρ
      · exact (le_max_of_le_right (le_max_left _ _)).trans (hfree_lo ℓ hfree)
      · have hdiv : n ∣ ρ ℓ := not_not.mp ((mem_freeSymbols_iff n ρ ℓ).not.mp hfree)
        rw [hcol_forced ℓ hdiv, (dvd_iff_ceil_div_eq_floor_div hn).mp hdiv,
          mul_floor_div_eq_of_dvd hdiv]
        omega
    · by_cases hfree : ℓ ∈ freeSymbols n ρ
      · exact (le_max_left _ _).trans (hfree_lo ℓ hfree)
      · have hdiv : n ∣ ρ ℓ := not_not.mp ((mem_freeSymbols_iff n ρ ℓ).not.mp hfree)
        rw [hcol_forced ℓ hdiv]
        have hle := symCapLowerZ_le_symCapUpperZ hn hr (((nCond1_iff n ρ d M).mp h1 ℓ).2)
        have hup0 : symCapUpperZ n ρ ℓ = 0 := by
          dsimp [symCapUpperZ]; linarith [mul_ceil_div_eq_of_dvd hn hdiv]
        exact (le_max_left _ _).trans (hle.trans_eq hup0)

/-- Under `1 ≤ n`, `r ≤ n`, `IsSymbolBudget n ρ`, and `NCond1 n ρ d M`, there exists a matrix
`Θ_tilde : Matrix (Fin r) (Fin k) ℕ` satisfying `IsTildeThetaMatrix n ρ d M Θ_tilde` if and only if
`NCond4 n ρ M` and `NCond5 n ρ d M` both hold. -/
theorem exists_tildeThetaMatrix_iff_nCond4_and_nCond5 {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ d : Fin k → ℕ} (hρ : IsSymbolBudget n ρ)
    {M : Matrix (Fin r) (Fin r) (Fin k)} (h1 : (NCond1 n ρ d M)) :
    (∃ Θ_tilde : Matrix (Fin r) (Fin k) ℕ, (IsTildeThetaMatrix n ρ d M) Θ_tilde) ↔
      (NCond4 n ρ M) ∧ (NCond5 n ρ d M) := by
  classical
  have hbip := freeBipGraph_bipartite n ρ M
  have hgf : ∀ v : Fin r ⊕ freeSymbols n ρ, tildeLower n ρ d M v ≤ tildeUpper n ρ v := by
    rintro (_ | y)
    · exact le_rfl
    · exact Int.toNat_le_toNat
        (symCapLowerZ_le_symCapUpperZ hn hr (((nCond1_iff n ρ d M).mp h1 y.1).2))
  rw [exists_tildeThetaMatrix_iff_hasGFFactor hn hr hρ h1,
    SimpleGraph.hasGFFactor_sum_iff_cymerKano hbip hgf, nCond4_iff, nCond5_iff]
  have hrow_cast : ((rowTargetZ n ρ).toNat : ℤ) = rowTargetZ n ρ :=
    Int.toNat_of_nonneg (by dsimp [rowTargetZ]; linarith [hρ.le_sum_ceil_div hn])
  have hsub_iff : ∀ {P : Finset (freeSymbols n ρ) → Prop},
      (∀ B : Finset (freeSymbols n ρ), P B) ↔
        ∀ K ⊆ freeSymbols n ρ, P (K.subtype (· ∈ freeSymbols n ρ)) :=
    ⟨fun h K _ ↦ h _, fun h B ↦ by
      let K : Finset (Fin k) := B.map ⟨Subtype.val, Subtype.val_injective⟩
      have hK : K ⊆ freeSymbols n ρ := fun _ hℓ ↦ by
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hℓ; exact y.2
      have hEq : K.subtype (· ∈ freeSymbols n ρ) = B := by ext y; simp [K]
      exact hEq ▸ h K hK⟩
  rw [hsub_iff]
  refine and_congr (forall_congr' fun I ↦ ?_) (forall₂_congr fun K hK ↦ ?_)
  · rw [← Int.ofNat_le]
    dsimp only [tildeLower, tildeUpper, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_const, smul_eq_mul, Nat.cast_mul, hrow_cast, Nat.cast_sum,
      ← Finset.sum_coe_sort (freeSymbols n ρ)]
    have hRHS :
        (∑ y : freeSymbols n ρ,
          ((min (symCapUpperZ n ρ y.1).toNat
            (I.filter fun i ↦ (freeBipGraph n ρ M).Adj (.inl i) (.inr y)).card : ℕ) : ℤ)) =
        ∑ y : freeSymbols n ρ, min (symCapUpperZ n ρ y.1) ((etaSym n ρ M) I y.1) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy : ¬ n ∣ ρ y.1 := (mem_freeSymbols_iff n ρ y.1).mp y.2
      have hup0 : 0 ≤ symCapUpperZ n ρ y.1 := by
        dsimp [symCapUpperZ]; linarith [le_mul_ceil_div (ρ y.1) hn]
      rw [Nat.cast_min, Int.toNat_of_nonneg hup0, etaSym_def]
      simp [hy, freeBipGraph]
    rw [hRHS]; rfl
  · rw [← Int.ofNat_le, Nat.cast_sum, Nat.cast_sum]
    dsimp only [tildeLower, tildeUpper, Sum.elim_inl, Sum.elim_inr]
    have hLHS :
        (∑ y ∈ K.subtype (· ∈ freeSymbols n ρ), ((symCapLowerZ n ρ d M y.1).toNat : ℤ)) =
        ∑ ℓ ∈ K,
          max ((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋)
            (max ((r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) +
                (n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ - ρ ℓ) 0) := by
      have h1' : ∀ y : freeSymbols n ρ,
          ((symCapLowerZ n ρ d M y.1).toNat : ℤ) = symCapLowerZ n ρ d M y.1 := fun y ↦
        Int.toNat_of_nonneg (by dsimp [symCapLowerZ]; omega)
      simp_rw [h1']
      rw [Finset.sum_subtype_of_mem _ fun ℓ hℓ ↦ hK hℓ]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp [symCapLowerZ]; rw [add_comm ((n : ℤ) * _)]
    have hRHS :
        (∑ i : Fin r,
          ((min (rowTargetZ n ρ).toNat
            (((K.subtype (· ∈ freeSymbols n ρ)).filter fun y ↦
              (freeBipGraph n ρ M).Adj (.inl i) (.inr y)).card) : ℕ) : ℤ)) =
        ∑ i : Fin r, min (rowTargetZ n ρ) ((etaRow n ρ M) K i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_min, hrow_cast]; congr 2
      rw [etaRow_def, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      congr 1; ext ℓ
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_subtype,
        Function.Embedding.coeFn_mk, Subtype.exists, freeBipGraph,
        SimpleGraph.ofBipartiteRel_adj_inl_inr, mem_freeSymbols_iff]
      exact ⟨fun ⟨a, ha, ⟨haK, hcnt⟩, hEq⟩ ↦ hEq ▸ ⟨haK, ha, hcnt⟩,
        fun ⟨hK', ha, hcnt⟩ ↦ ⟨ℓ, ha, ⟨hK', hcnt⟩, rfl⟩⟩
    rw [hLHS, hRHS]; rfl

/-- Under `1 ≤ n`, `r < n`, `IsSymbolBudget n ρ`, `IsEquitableRhoLatinRect n ρ M`, and
`NCond1 n ρ d M`, there exists a matrix `Θ : Matrix (Fin r) (Fin k) ℕ` satisfying the row-sum,
residual-average, diagonal-slack, and entrywise near-equality target conditions if and only if
`NCond4 n ρ M` and `NCond5 n ρ d M` both hold. -/
theorem exists_thetaMatrix_iff_nCond4_and_nCond5 {n r k : ℕ}
    (hn : 1 ≤ n) (hrlt : r < n) {ρ d : Fin k → ℕ} (hρ : IsSymbolBudget n ρ)
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    (hM_rect : (IsEquitableRhoLatinRect n ρ M)) (h1 : (NCond1 n ρ d M)) :
    (∃ Θ : Matrix (Fin r) (Fin k) ℕ,
      (∀ i : Fin r, ∑ ℓ : Fin k, Θ i ℓ = n - r) ∧
      (∀ ℓ : Fin k, FloorRing.ApproxEq
        ((((ρ ℓ : ℤ) - (symbolCount M) ℓ - ∑ i : Fin r, (Θ i ℓ : ℤ)) : ℚ) /
          ((n - r : ℕ) : ℚ))
        ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ ℓ : Fin k,
        (∑ i : Fin r, (Θ i ℓ : ℤ)) ≤ ⌊((ρ ℓ : ℚ) - (symbolCount M) ℓ - d ℓ) / 2⌋) ∧
      (∀ (i : Fin r) (ℓ : Fin k),
        FloorRing.ApproxEq (((Θ i ℓ + (rowSymbolCount M) i ℓ : ℕ) : ℤ) : ℚ)
          ((ρ ℓ : ℚ) / (n : ℚ)))) ↔
      (NCond4 n ρ M) ∧ (NCond5 n ρ d M) :=
  (exists_thetaMatrix_iff_tildeThetaMatrix hn hrlt hM_rect).trans
    (exists_tildeThetaMatrix_iff_nCond4_and_nCond5 hn hrlt.le hρ h1)

/-- Spanning-subgraph form of `exists_thetaMatrix_iff_nCond4_and_nCond5`: under `1 ≤ n`, `r < n`,
`IsSymbolBudget n ρ`, `IsEquitableRhoLatinRect n ρ M`, and `NCond1 n ρ d M`, the slack capacity
multigraph `slackCapGraph n ρ M` admits a spanning subgraph `H` of size `r * (n - r)` realizing the
target degree and multiplicity bounds if and only if `NCond4 n ρ M` and `NCond5 n ρ d M` hold. -/
theorem exists_isSpanningSubgraph_slackCapGraph_iff_nCond4_and_nCond5 {n r k : ℕ}
    (hn : 1 ≤ n) (hrlt : r < n) {ρ d : Fin k → ℕ} (hρ : IsSymbolBudget n ρ)
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    (hM_rect : (IsEquitableRhoLatinRect n ρ M)) (h1 : (NCond1 n ρ d M)) :
    (∃ H : Graph (Fin r ⊕ Fin k) (Fin r × Fin k × ℕ),
      H ≤s (slackCapGraph n ρ M) ∧
      H.edgeSet.ncard = r * (n - r) ∧
      (∀ i : Fin r, H.degree (.inl i) = n - r) ∧
      (∀ ℓ : Fin k, FloorRing.ApproxEq
        ((((ρ ℓ : ℤ) - (symbolCount M) ℓ - (H.degree (.inr ℓ) : ℤ)) : ℚ) /
          ((n - r : ℕ) : ℚ))
        ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ ℓ : Fin k,
        (H.degree (.inr ℓ) : ℤ) ≤ ⌊((ρ ℓ : ℚ) - (symbolCount M) ℓ - d ℓ) / 2⌋) ∧
      (∀ (i : Fin r) (ℓ : Fin k),
        FloorRing.ApproxEq
          (((H.edgeMultiplicity (.inl i) (.inr ℓ) + (rowSymbolCount M) i ℓ : ℕ) : ℤ) : ℚ)
          ((ρ ℓ : ℚ) / (n : ℚ)))) ↔
      (NCond4 n ρ M) ∧ (NCond5 n ρ d M) :=
  (exists_isSpanningSubgraph_slackCapGraph_iff_thetaMatrix n ρ d M).trans
    (exists_thetaMatrix_iff_nCond4_and_nCond5 hn hrlt hρ hM_rect h1)

end TildeThetaAndCymerKano

/-! ### 4. Boundary Case `r = n` -/

section BoundaryEq

/-- Boundary case `r = n`: for `1 ≤ n`, a symbol budget `ρ`, a diagonal tail `d` at `r = n`
(`∑ ℓ, d ℓ ≤ 0`), and an externally symmetric `n × n` equitable `ρ`-Latin rectangle `M`, `M` is
already an equitable `ρ`-Latin square with diagonal tail `d` if and only if `M` is equitably
`(ρ, d)`-admissible and satisfies `NCond4` and `NCond5`. -/
theorem isEquitableRhoLatinSquare_and_hasDiagonalTail_iff_of_eq {n k : ℕ}
    (hn : 1 ≤ n) {ρ d : Fin k → ℕ}
    (hρ : IsSymbolBudget n ρ) (hd : IsDiagonalTail n n d)
    {M : Matrix (Fin n) (Fin n) (Fin k)}
    (hM_symm : (IsExternallySymmetric M)) (hM_rect : (IsEquitableRhoLatinRect n ρ M)) :
    ((IsEquitableRhoLatinSquare ρ M) ∧ (HasDiagonalTail n d M)) ↔
      (IsEquitablyAdmissible n ρ d M) ∧ (NCond4 n ρ M) ∧ (NCond5 n ρ d M) := by
  obtain ⟨hcnt_le, hrow_hi, hcol_hi⟩ := (isEquitableRhoLatinRect_iff n ρ M).mp hM_rect
  have hcnt_eq : ∀ ℓ : Fin k, (symbolCount M) ℓ = ρ ℓ := by
    have hsum : ∑ ℓ : Fin k, (symbolCount M) ℓ = ∑ ℓ : Fin k, ρ ℓ := by
      rw [(sum_symbolCount_eq_sq M), ((isSymbolBudget_iff n ρ).mp hρ).2]
    exact fun ℓ ↦ (Finset.sum_eq_sum_iff_of_le fun ℓ' _ ↦ hcnt_le ℓ').mp hsum ℓ (Finset.mem_univ ℓ)
  have hd_zero : ∀ ℓ : Fin k, d ℓ = 0 := by
    have hsum : ∑ ℓ : Fin k, d ℓ ≤ 0 := by
      simpa only [Nat.sub_self] using (isDiagonalTail_iff n n d).mp hd
    exact fun ℓ ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)).trans hsum)
  have h1 : (NCond1 n ρ d M) := by rw [nCond1_iff]; intro ℓ; simp [hcnt_eq ℓ, hd_zero ℓ]
  have hadm : (IsEquitablyAdmissible n ρ d M) := by
    rw [isEquitablyAdmissible_iff]
    refine ⟨by rw [nCond0_iff]; intro ℓ; simp [hcnt_eq ℓ, hd_zero ℓ], h1, ?_,
      nCond3_of_sum_eq_sq ((isSymbolBudget_iff n ρ).mp hρ).2 M⟩
    rw [nCond2_iff]
    have hemp : (oddSlackSymbols ρ d M) = ∅ := by
      rw [oddSlackSymbols_def, Finset.filter_eq_empty_iff]; intro ℓ _; simp [hcnt_eq ℓ, hd_zero ℓ]
    simp [hemp, hd_zero]
  have hcol_slack : ∀ ℓ : Fin k,
      ∑ i : Fin n, ((slackCapMatrix n ρ M) i ℓ : ℤ) = (n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ :=
    fun ℓ ↦ by
      simp_rw [natCast_slackCapMatrix_apply hM_rect, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum,
        (sum_rowSymbolCount_eq_symbolCount M), hcnt_eq ℓ]
  constructor
  · rintro ⟨hsq, -⟩
    have hrow_lo : ∀ (i : Fin n) (ℓ : Fin k),
        ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ ((rowSymbolCount M) i ℓ : ℤ) :=
      fun i ℓ ↦ (((isEquitableRhoLatinSquare_iff ρ M).mp hsq).2.1 i ℓ).1
    refine ⟨hadm, (exists_tildeThetaMatrix_iff_nCond4_and_nCond5 hn le_rfl hρ h1).mp
      ⟨(slackCapMatrix n ρ M), (isTildeThetaMatrix_iff n ρ d M _).mpr
        ⟨fun i ℓ ↦ ?_, fun i ↦ ?_, fun ℓ ↦ (hcol_slack ℓ).le, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩⟩⟩
    · have hval := natCast_slackCapMatrix_apply hM_rect i ℓ
      exact le_tildeCap_of_bounds hn (by linarith [hrow_lo i ℓ]) (hrow_hi i ℓ) (by linarith)
    · simp_rw [natCast_slackCapMatrix_apply hM_rect, Finset.sum_sub_distrib, ← Nat.cast_sum,
        (sum_rowSymbolCount_univ M), Fintype.card_fin]
    · rw [hcol_slack ℓ]; linarith
    · rw [hcol_slack ℓ, hcnt_eq ℓ, hd_zero ℓ]
      have hfl : ⌊((ρ ℓ : ℚ) + (ρ ℓ : ℕ) - (0 : ℕ)) / 2⌋ = (ρ ℓ : ℤ) := by
        have hq : ((ρ ℓ : ℚ) + (ρ ℓ : ℕ) - (0 : ℕ)) / 2 = ((ρ ℓ : ℤ) : ℚ) := by push_cast; ring
        rw [hq, Int.floor_intCast]
      linarith
  · rintro ⟨-, h45⟩
    obtain ⟨Θ_tilde, htilde⟩ :=
      (exists_tildeThetaMatrix_iff_nCond4_and_nCond5 hn le_rfl hρ h1).mpr h45
    obtain ⟨hcap, hrow_t, -, -, -⟩ := (isTildeThetaMatrix_iff n ρ d M Θ_tilde).mp htilde
    have hle_cap := tilde_le_slackCapMatrix hcap
    have heq_cap : ∀ (i : Fin n) (ℓ : Fin k), Θ_tilde i ℓ = (slackCapMatrix n ρ M) i ℓ := by
      intro i ℓ
      have hsum_eq : ∑ ℓ' : Fin k, Θ_tilde i ℓ' = ∑ ℓ' : Fin k, (slackCapMatrix n ρ M) i ℓ' := by
        apply Int.ofNat_inj.mp
        rw [Nat.cast_sum, Nat.cast_sum, hrow_t i]
        simp_rw [natCast_slackCapMatrix_apply hM_rect, Finset.sum_sub_distrib, ← Nat.cast_sum,
          (sum_rowSymbolCount_univ M), Fintype.card_fin]
      exact (Finset.sum_eq_sum_iff_of_le fun ℓ' _ ↦ hle_cap i ℓ').mp hsum_eq ℓ (Finset.mem_univ ℓ)
    have hrow_lo : ∀ (i : Fin n) (ℓ : Fin k),
        ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ ((rowSymbolCount M) i ℓ : ℤ) := fun i ℓ ↦ by
      have hdiff := tilde_le_ceil_sub_floor hn hcap i ℓ
      have hval : (Θ_tilde i ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - (rowSymbolCount M) i ℓ := by
        rw [heq_cap i ℓ, natCast_slackCapMatrix_apply hM_rect]
      omega
    refine ⟨(isEquitableRhoLatinSquare_iff ρ M).mpr ⟨hcnt_eq,
      fun i ℓ ↦ ⟨hrow_lo i ℓ, hrow_hi i ℓ⟩, fun j ℓ ↦ ?_⟩,
      (hasDiagonalTail_iff n d M).mpr fun ℓ ↦ by rw [hd_zero ℓ]; exact Nat.zero_le _⟩
    exact ⟨((isExternallySymmetric_iff M).mp hM_symm j ℓ) ▸ hrow_lo j ℓ, hcol_hi j ℓ⟩

end BoundaryEq

end Papers.arxiv_2606_28634
