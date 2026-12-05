module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Cao, Houshan Fu, "Characteristic
   quasi-polynomials of truncated arrangements", arXiv:2601.02912,
   https://arxiv.org/abs/2601.02912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02912.ColoringApplications

/-!
# Nowhere-Zero Nonhomogeneous Flow Applications (Corollary 4.2)

Formalizes Corollary 4.2 (`\label{Modular-Flow}`, `Manuscript.tex`, lines 1103--1150) of Ying
Cao and Houshan Fu, *Characteristic quasi-polynomials of truncated arrangements*
(`arXiv:2601.02912v1`), inside `namespace Papers.arxiv_2601_02912`, under standard Lean axioms.

## Main declarations

* `flowAugMatrix`, `flowAugMatrix_def`, `flow_isCentralSubset_iff_intRank_eq`, `flowThreshold`,
  `flowThreshold_eq_thresholdQ0`, `flowTildeD`, `flowTildeD_eq_tildeDJ`, `modularFlowPoly`,
  `modularFlowPoly_def`, `modularFlowPoly_eq_truncCharPoly`,
  `natCard_nowhereZeroFlowSet_eq_truncComplementCard`, `natCard_nowhereZeroFlowSet_eq_sum`,
  `natCard_nowhereZeroFlowSet_eq_modularFlowPoly_of_gt`, `modularFlowPoly_eq_charPolyAffine`,
  `modularFlowPoly_eq_zero_of_empty`, `modularFlowPoly_eq_zero_of_univ`,
  `natCard_nowhereZeroFlowSet_le_mul`: Corollary 4.2.

## Source correspondence

Section 4 (`\label{Sec4}`, `Manuscript.tex`, lines 1103--1150):

* Corollary 4.2 (`\label{Modular-Flow}`, lines 1103--1148):
  `natCard_nowhereZeroFlowSet_eq_truncComplementCard`, `natCard_nowhereZeroFlowSet_eq_sum`,
  `natCard_nowhereZeroFlowSet_eq_modularFlowPoly_of_gt`, `modularFlowPoly_eq_charPolyAffine`,
  `modularFlowPoly_eq_zero_of_empty`, `modularFlowPoly_eq_zero_of_univ`,
  `natCard_nowhereZeroFlowSet_le_mul`.

## Formalization Notes

In `Manuscript.tex`, line 1134, $b$ is written with domain $E(G)$ rather
than $V(G)$ (consistent with lines 1028 and 1103). When $V(M_G, \bm b) = \emptyset$ or a
coordinate hyperplane $x_e = 0$ equals $V(M_G, \bm b)$, the paper's characteristic polynomial is $0$
(whereas `HyperplaneArrangement.charPolyAffine` filters zero-linear-part hyperplanes via
`affineFlatFinset`); both the nondegenerate `charPolyAffine` formula and the exact `= 0`
degenerate theorems are proved here.
-/

public section

open Finset Matrix Polynomial
open scoped Graph Matrix

namespace Papers.arxiv_2601_02912

/-! ### 1. Flow-Truncation `Fin` Bridges -/

section FlowFinBridges

universe u v

variable {α : Type u} {β : Type v}

private noncomputable def flowSumEquiv (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (S : Finset E(G)) :
    Fin (Fintype.card V(G) + (toFinEdges G S).card) ≃
      (Fin (Fintype.card V(G)) ⊕ (toFinEdges G S)) :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl _) ((toFinEdges G S).orderIsoOfFin rfl).toEquiv)

private lemma flow_truncMatrix_eq_reindex {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (S : Finset E(G)) :
    truncMatrix (signedIncidenceFinMatrix o)
        (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ)
        (toFinEdges G S) =
      (Matrix.fromRows (signedIncidenceFinMatrix o)
        ((1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ).submatrix
          (fun j : toFinEdges G S ↦ j.1) id)).reindex
        (flowSumEquiv G S).symm (Equiv.refl _) := by
  ext r c
  simp only [Matrix.reindex_apply, Equiv.symm_symm, truncMatrix_apply, flowSumEquiv]
  cases hr : finSumFinEquiv.symm r with
  | inl i₁ =>
    simp [hr, Matrix.fromRows_apply_inl]
  | inr i₂ =>
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, RelIso.coe_fn_toEquiv,
      Matrix.submatrix_apply, hr, Sum.map_inr, Matrix.fromRows_apply_inr]
    rfl

private lemma flow_truncMatrix_isTotallyUnimodular {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (S : Finset E(G)) :
    (truncMatrix (signedIncidenceFinMatrix o)
      (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ)
      (toFinEdges G S)).IsTotallyUnimodular := by
  rw [flow_truncMatrix_eq_reindex]
  exact (flowTruncFinMatrix_isTotallyUnimodular o (toFinEdges G S)).submatrix _ _

private lemma flow_subRank_eq {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (S : Finset E(G)) :
    subRank (signedIncidenceFinMatrix o)
      (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ)
      (toFinEdges G S) = Fintype.card E(G) - nullityDelete G S := by
  rw [← intRank_truncMatrix_eq_subRank, flow_truncMatrix_eq_reindex, intRank_def]
  have hmat :
      ((Matrix.fromRows (signedIncidenceFinMatrix o)
          ((1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ).submatrix
            (fun j : toFinEdges G S ↦ j.1) id)).reindex
          (flowSumEquiv G S).symm (Equiv.refl _)).map (Int.cast : ℤ → ℚ) =
        ((Matrix.fromRows (signedIncidenceFinMatrix o)
          ((1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ).submatrix
            (fun j : toFinEdges G S ↦ j.1) id)).map (Int.cast : ℤ → ℚ)).reindex
          (flowSumEquiv G S).symm (Equiv.refl _) := rfl
  rw [hmat, Matrix.rank_reindex, rank_flowTruncFinMatrix_map, map_symm_toFinEdges]

private lemma flow_dim_sub_subRank_eq {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (S : Finset E(G)) :
    Fintype.card E(G) -
      subRank (signedIncidenceFinMatrix o)
        (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ)
        (toFinEdges G S) = nullityDelete G S := by
  rw [flow_subRank_eq]
  have hle := nullityDelete_le_card_edgeSet G S
  omega

private lemma flow_lcmPeriod_eq_one {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (bZ : V(G) → ℤ) :
    lcmPeriod (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
      (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0 = 1 := by
  classical
  rw [lcmPeriod_def]
  refine Nat.dvd_antisymm ?_ (Nat.one_dvd _)
  refine Finset.lcm_dvd fun J _ ↦ ?_
  have hJ : J = toFinEdges G (J.map (equivFinEdge G).symm.toEmbedding) := by
    ext j; simp [mem_toFinEdges_iff]
  have htum : (truncMatrix (signedIncidenceFinMatrix o)
      (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ)
      J).IsTotallyUnimodular := by
    rw [hJ]; exact flow_truncMatrix_isTotallyUnimodular o _
  rw [maxInvFactor_eq_one_of_isTotallyUnimodular htum, Int.natAbs_one]

end FlowFinBridges

/-! ### 2. Corollary 4.2: Nowhere-Zero Nonhomogeneous Flows -/

section FlowCorollaries

universe u v

variable {α : Type u} {β : Type v}

/-- The augmented flow-truncation matrix `\bar M_S = [M_G, b; I_S, 0]` for edge subset
`S : Finset E(G)`. -/
noncomputable def flowAugMatrix {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (bZ : V(G) → ℤ) (S : Finset E(G)) :
    Matrix (Fin (Fintype.card V(G) + (toFinEdges G S).card)) (Fin (Fintype.card E(G) + 1)) ℤ :=
  truncAugMatrix (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
    (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0 (toFinEdges G S)

/-- Definitional equation for `flowAugMatrix`. -/
theorem flowAugMatrix_def {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (bZ : V(G) → ℤ) (S : Finset E(G)) :
    flowAugMatrix o bZ S =
      truncAugMatrix (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
        (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0
        (toFinEdges G S) := by
  rfl

/-- Centrality of `toFinEdges G S` for the flow truncation system equals
`intRank (flowAugMatrix o bZ S) = |E(G)| - m(G - S)`. -/
theorem flow_isCentralSubset_iff_intRank_eq {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (bZ : V(G) → ℤ) (S : Finset E(G)) :
    IsCentralSubset (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
        (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0
        (toFinEdges G S) ↔
      intRank (flowAugMatrix o bZ S) = Fintype.card E(G) - nullityDelete G S := by
  rw [flowAugMatrix_def, isCentralSubset_iff_intRank_truncAugMatrix_eq,
    intRank_truncMatrix_eq_subRank, flow_subRank_eq o S]

/-- Threshold `q_b` for modular nonhomogeneous flows (`Manuscript.tex`, line 1120): maximum of
`|d(\bar M_S)|` over subsets `S ⊆ E(G)` with `r(\bar M_S) ≠ |E(G)| - m(G - S)`. -/
noncomputable def flowThreshold {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (bZ : V(G) → ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset E(G) ↦
      intRank (flowAugMatrix o bZ S) ≠ Fintype.card E(G) - nullityDelete G S).sup
    fun S ↦ (maxInvFactor (flowAugMatrix o bZ S)).natAbs

theorem flowThreshold_eq_thresholdQ0 {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (bZ : V(G) → ℤ) :
    flowThreshold o bZ =
      thresholdQ0 (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
        (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0 := by
  classical
  rw [flowThreshold, thresholdQ0_def]
  refine le_antisymm (Finset.sup_le fun S hS ↦ ?_) (Finset.sup_le fun J hJ ↦ ?_)
  · have hnc : ¬ IsCentralSubset (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
        (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0
        (toFinEdges G S) := by
      rw [flow_isCentralSubset_iff_intRank_eq]
      exact (Finset.mem_filter.mp hS).2
    exact Finset.le_sup (f := fun J ↦ (maxInvFactor (truncAugMatrix _ _ _ _ J)).natAbs)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩)
  · have hJnc := (Finset.mem_filter.mp hJ).2
    let S := J.map (equivFinEdge G).symm.toEmbedding
    have hJS : toFinEdges G S = J := by
      ext j; simp [S, mem_toFinEdges_iff]
    have hS_ne : intRank (flowAugMatrix o bZ S) ≠ Fintype.card E(G) - nullityDelete G S := by
      rw [ne_eq, ← flow_isCentralSubset_iff_intRank_eq o bZ S, hJS]
      exact hJnc
    have hmem : S ∈ Finset.univ.filter fun T : Finset E(G) ↦
        intRank (flowAugMatrix o bZ T) ≠ Fintype.card E(G) - nullityDelete G T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS_ne⟩
    have hle := Finset.le_sup (f := fun T : Finset E(G) ↦
      (maxInvFactor (flowAugMatrix o bZ T)).natAbs) hmem
    rw [← hJS]
    simpa only [flowAugMatrix_def] using hle

/-- Weight `\tilde d_S(q)` for nowhere-zero nonhomogeneous flows (`Manuscript.tex`, lines
1124--1130). -/
noncomputable def flowTildeD {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (q : ℕ) (o : G.Orientation) (bZ : V(G) → ℤ) (S : Finset E(G)) : ℕ := by
  classical
  exact if intRank (flowAugMatrix o bZ S) = Fintype.card E(G) - nullityDelete G S ∨
      q ∣ (maxInvFactor (flowAugMatrix o bZ S)).natAbs
    then 1 else 0

theorem flowTildeD_eq_tildeDJ {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (q : ℕ) (o : G.Orientation) (bZ : V(G) → ℤ) (S : Finset E(G)) :
    flowTildeD q o bZ S =
      tildeDJ q (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
        (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0
        (toFinEdges G S) := by
  classical
  rw [tildeDJ_eq_ite_of_isTotallyUnimodular q _ _ _ _ (toFinEdges G S)
    (flow_truncMatrix_isTotallyUnimodular o S)]
  simp only [flowTildeD, flow_isCentralSubset_iff_intRank_eq, flowAugMatrix_def]

/-- The modular flow (assigning) polynomial `τ(G, b; t)` (`Manuscript.tex`, line 1142). -/
noncomputable def modularFlowPoly {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (bZ : V(G) → ℤ) : Polynomial ℤ := by
  classical
  exact ∑ S : Finset E(G) with
      intRank (flowAugMatrix o bZ S) = Fintype.card E(G) - nullityDelete G S,
    Polynomial.C ((-1 : ℤ) ^ S.card) * Polynomial.X ^ nullityDelete G S

/-- Definitional equation for `modularFlowPoly`. -/
theorem modularFlowPoly_def {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (bZ : V(G) → ℤ)
    [DecidablePred fun S : Finset E(G) ↦
      intRank (flowAugMatrix o bZ S) = Fintype.card E(G) - nullityDelete G S] :
    modularFlowPoly o bZ =
      ∑ S : Finset E(G) with
          intRank (flowAugMatrix o bZ S) = Fintype.card E(G) - nullityDelete G S,
        Polynomial.C ((-1 : ℤ) ^ S.card) * Polynomial.X ^ nullityDelete G S := by
  classical
  dsimp [modularFlowPoly]
  rw [Finset.filter_congr_decidable]

theorem modularFlowPoly_eq_truncCharPoly {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (bZ : V(G) → ℤ) :
    modularFlowPoly o bZ =
      truncCharPoly (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
        (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0 := by
  classical
  rw [modularFlowPoly_def, truncCharPoly_def]
  refine (Finset.sum_bij (fun S _ ↦ toFinEdges G S) ?_ ?_ ?_ ?_)
  · intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [flow_isCentralSubset_iff_intRank_eq]
    exact (Finset.mem_filter.mp hS).2
  · intro S₁ _ S₂ _ h; exact toFinEdges_injective G h
  · intro J hJ
    obtain ⟨S, hS⟩ := toFinEdges_surjective G J
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hS⟩
    rw [← flow_isCentralSubset_iff_intRank_eq, hS]
    exact (Finset.mem_filter.mp hJ).2
  · intro S _
    rw [card_toFinEdges, flow_dim_sub_subRank_eq o S]

/-- For `b = [bZ]_q`, `F*(G, b; ZMod q)` has the same cardinality as the truncated coordinate
arrangement complement `truncComplementMod q M_G bZ I 0`. -/
theorem natCard_nowhereZeroFlowSet_eq_truncComplementCard {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] (q : ℕ) (o : G.Orientation) (b : V(G) → ZMod q) (bZ : V(G) → ℤ)
    (hb : ∀ v : V(G), b v = (bZ v : ZMod q)) :
    Nat.card (nowhereZeroFlowSet o b) =
      truncComplementCard q (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
        (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0 := by
  have hbeq : b = fun v : V(G) ↦ (bZ v : ZMod q) := funext hb
  subst hbeq
  rw [truncComplementCard_def, truncComplementMod_def]
  have hb' : Matrix.intCastVecHom (Fin (Fintype.card V(G))) q (vertexFunEquivFin G ℤ bZ) =
      vertexFunEquivFin G (ZMod q) (fun v : V(G) ↦ (bZ v : ZMod q)) := by
    ext i; simp [vertexFunEquivFin_apply]
  have heqv := nowhereZeroFlowSetEquivFin o q (fun v : V(G) ↦ (bZ v : ZMod q))
  have hset : {f : Fin (Fintype.card E(G)) → ZMod q |
      (signedIncidenceFinMatrix o).map (Int.cast : ℤ → ZMod q) *ᵥ f =
          vertexFunEquivFin G (ZMod q) (fun v : V(G) ↦ (bZ v : ZMod q)) ∧
        ∀ j : Fin (Fintype.card E(G)), f j ≠ 0} =
      {x : Fin (Fintype.card E(G)) → ZMod q |
        x ∈ modSolSet q (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ) ∧
          ∀ j : Fin (Fintype.card E(G)),
            x ∉ truncHyperplaneMod q (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
              (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0 j} := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_modSolSet_iff, mem_truncHyperplaneMod_iff, hb', not_and]
    have hmul : Matrix.modMulVec q (signedIncidenceFinMatrix o) f =
        (signedIncidenceFinMatrix o).map (Int.cast : ℤ → ZMod q) *ᵥ f := by
      ext i; simp [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct]
    rw [hmul]
    refine and_congr_right fun hB ↦ forall_congr' fun j ↦ ?_
    have hsum : ∑ k : Fin (Fintype.card E(G)),
        ((1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) j k : ZMod q) *
          f k = f j := by
      simp [Matrix.one_apply]
    simp [hB, hsum]
  exact Nat.card_congr (heqv.trans (Equiv.cast (congrArg Set.Elem hset)))

/-- **Corollary 4.2(1) (`\label{Modular-Flow}`, lines 1136--1139):** for all `0 < q` and
`b = [bZ]_q`, `#F*(G, b; ZMod q) = ∑ S ⊆ E(G), (-1)^|S| * flowTildeD q o bZ S * q^{m(G - S)}`.
-/
theorem natCard_nowhereZeroFlowSet_eq_sum {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    {q : ℕ} (hq : 0 < q) (o : G.Orientation) (b : V(G) → ZMod q) (bZ : V(G) → ℤ)
    (hb : ∀ v : V(G), b v = (bZ v : ZMod q)) :
    (Nat.card (nowhereZeroFlowSet o b) : ℤ) =
      ∑ S : Finset E(G), (-1 : ℤ) ^ S.card * (flowTildeD q o bZ S : ℤ) *
        (q : ℤ) ^ nullityDelete G S := by
  rw [natCard_nowhereZeroFlowSet_eq_truncComplementCard q o b bZ hb, truncComplementCard_eq_sum hq]
  refine (Finset.sum_bij (fun S _ ↦ toFinEdges G S) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ toFinEdges_injective G h)
    (fun J _ ↦ let ⟨S, hS⟩ := toFinEdges_surjective G J; ⟨S, Finset.mem_univ _, hS⟩)
    fun S _ ↦ ?_).symm
  rw [card_toFinEdges, flowTildeD_eq_tildeDJ, flow_dim_sub_subRank_eq o S]

/-- **Corollary 4.2(1) (`\label{Modular-Flow}`, lines 1140--1143):** for all
`q > flowThreshold o bZ` and `b = [bZ]_q`,
`#F*(G, b; ZMod q) = (modularFlowPoly o bZ).eval (q : ℤ)`. -/
theorem natCard_nowhereZeroFlowSet_eq_modularFlowPoly_of_gt {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] {q : ℕ} (o : G.Orientation) (b : V(G) → ZMod q) (bZ : V(G) → ℤ)
    (hb : ∀ v : V(G), b v = (bZ v : ZMod q)) (hq : flowThreshold o bZ < q) :
    (Nat.card (nowhereZeroFlowSet o b) : ℤ) = (modularFlowPoly o bZ).eval (q : ℤ) := by
  have hq' : thresholdQ0 (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
      (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0 < q := by
    rwa [← flowThreshold_eq_thresholdQ0]
  have hcop : Nat.Coprime q (lcmPeriod (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
      (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0) := by
    rw [flow_lcmPeriod_eq_one]
    exact Nat.coprime_one_right q
  rw [natCard_nowhereZeroFlowSet_eq_truncComplementCard q o b bZ hb,
    truncComplementCard_eq_charQuasiPoly_of_gt _ _ _ _ hq',
    ← truncCharPoly_eval_eq_charQuasiPoly_of_coprime _ _ _ _ hcop,
    modularFlowPoly_eq_truncCharPoly]

/-- **Corollary 4.2(2) (`\label{Modular-Flow}`, nondegenerate case):** when a real flow
`x₀ ∈ V(M_G, bZ)` exists and no coordinate hyperplane `x_e = 0` contains all of `V(M_G, bZ)`,
`modularFlowPoly o bZ` equals `HyperplaneArrangement.charPolyAffine` of the truncated coordinate
arrangement. -/
theorem modularFlowPoly_eq_charPolyAffine {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (bZ : V(G) → ℤ)
    {x₀ : Fin (Fintype.card E(G)) → ℝ}
    (hx₀ : x₀ ∈ realSolSet (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ))
    (hne_univ : ∀ j : Fin (Fintype.card E(G)),
      HyperplaneArrangement.affineHyperplaneSet
        (truncAffineArr (signedIncidenceFinMatrix o)
          (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0 x₀ j) ≠
        Set.univ) :
    modularFlowPoly o bZ =
      HyperplaneArrangement.charPolyAffine
        (truncAffineArr (signedIncidenceFinMatrix o)
          (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0 x₀) := by
  rw [modularFlowPoly_eq_truncCharPoly]
  exact truncCharPoly_eq_charPolyAffine _ _ _ _ hx₀ hne_univ

/-- **Flow vanishing when `V(M_G, bZ) = ∅` (`Manuscript.tex`, lines 555--558, 1144):**
when no real `(ℝ, bZ)`-flow exists, `modularFlowPoly o bZ = 0`. -/
theorem modularFlowPoly_eq_zero_of_empty {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (bZ : V(G) → ℤ)
    (hempty : realSolSet (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ) = ∅) :
    modularFlowPoly o bZ = 0 := by
  have hnc : ¬ IsCentralSubset (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ)
      (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0 ∅ := by
    rw [isCentralSubset_iff, truncSubspace_empty, hempty]
    exact Set.not_nonempty_empty
  rw [modularFlowPoly_eq_truncCharPoly]
  exact (truncCharPoly_eq_zero_of_not_central_empty _ _ _ _ hnc).1

/-- **Flow vanishing when a coordinate hyperplane equals `V(M_G, bZ)`** (e.g. a bridge with
forced zero flow): `modularFlowPoly o bZ = 0`. -/
theorem modularFlowPoly_eq_zero_of_univ {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (bZ : V(G) → ℤ)
    {x₀ : Fin (Fintype.card E(G)) → ℝ}
    (hx₀ : x₀ ∈ realSolSet (signedIncidenceFinMatrix o) (vertexFunEquivFin G ℤ bZ))
    (j : Fin (Fintype.card E(G)))
    (huniv : HyperplaneArrangement.affineHyperplaneSet
      (truncAffineArr (signedIncidenceFinMatrix o)
        (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0 x₀ j) =
      Set.univ) :
    modularFlowPoly o bZ = 0 := by
  classical
  let B := signedIncidenceFinMatrix o
  let b := vertexFunEquivFin G ℤ bZ
  let I := (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ)
  have hall_zero : ∀ x ∈ realSolSet B b, x j = 0 := by
    intro x hx
    have hdiff : x - x₀ ∈ LinearMap.ker ((B.map (Int.cast : ℤ → ℝ)).mulVecLin) := by
      rw [mem_realSolSet_iff] at hx hx₀
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hx, hx₀, sub_self]
    have hmem : (⟨x - x₀, hdiff⟩ :
        LinearMap.ker ((B.map (Int.cast : ℤ → ℝ)).mulVecLin)) ∈
        HyperplaneArrangement.affineHyperplaneSet (truncAffineArr B I 0 x₀ j) := by
      rw [huniv]; trivial
    rw [mem_affineHyperplaneSet_truncAffineArr_iff] at hmem
    have hsum : ∑ k : Fin (Fintype.card E(G)), (I j k : ℝ) * (x - x₀) k = x j - x₀ j := by
      simp [I, Matrix.one_apply]
    have hsum0 : ∑ k : Fin (Fintype.card E(G)), (I j k : ℝ) * x₀ k = x₀ j := by
      simp [I, Matrix.one_apply]
    dsimp only at hmem
    rw [hsum, hsum0, Pi.zero_apply, Int.cast_zero] at hmem
    linarith
  have hrow_ker : (I.map (Int.cast : ℤ → ℚ)).row j ∈ rowSpanSub B I ∅ := by
    have hnot : ¬ (∃ v : Fin (Fintype.card E(G)) → ℝ,
        B.map (Int.cast : ℤ → ℝ) *ᵥ v = 0 ∧ v j ≠ 0) := by
      rintro ⟨v, hvB, hvj⟩
      apply hvj
      have hv_sum : x₀ + v ∈ realSolSet B b := by
        rw [mem_realSolSet_iff] at hx₀ ⊢
        rw [Matrix.mulVec_add, hx₀, hvB, add_zero]
      have h1 := hall_zero x₀ hx₀
      have h2 := hall_zero (x₀ + v) hv_sum
      simp only [Pi.add_apply] at h2
      linarith
    by_contra hnot_mem
    obtain ⟨f, hfj, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot_mem inferInstance
    let v : Fin (Fintype.card E(G)) → ℝ := fun k ↦ (f (Pi.single k 1) : ℝ)
    have hfv : ∀ u : Fin (Fintype.card E(G)) → ℚ,
        ∑ k : Fin (Fintype.card E(G)), (u k : ℝ) * v k = (f u : ℝ) := fun u ↦ by
      have hu : u = ∑ k, u k • Pi.single k 1 := by ext k; simp [Pi.single_apply]
      have hfu : f u = ∑ k, u k * f (Pi.single k 1) := by
        conv_lhs => rw [hu]
        simp [map_sum, smul_eq_mul]
      rw [hfu]; push_cast; rfl
    apply hnot
    refine ⟨v, ?_, ?_⟩
    · ext i
      have hiB : (B.map (Int.cast : ℤ → ℚ)).row i ∈ rowSpanSub B I ∅ := by
        rw [rowSpanSub_def]; exact Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)
      have hf0 : f ((B.map (Int.cast : ℤ → ℚ)).row i) = 0 := by
        have hm := Submodule.mem_map_of_mem (f := f) hiB
        rwa [hfW, Submodule.mem_bot] at hm
      have hd := hfv ((B.map (Int.cast : ℤ → ℚ)).row i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.row_apply, Rat.cast_intCast]
        at hd ⊢
      rw [hd, hf0, Rat.cast_zero, Pi.zero_apply]
    · have hd := hfv ((I.map (Int.cast : ℤ → ℚ)).row j)
      have hsum_j : ∑ k : Fin (Fintype.card E(G)),
          (((I.map (Int.cast : ℤ → ℚ)).row j k : ℝ) * v k) = v j := by
        rw [Finset.sum_eq_single j]
        · simp [I]
        · intro k _ hkj; simp [I, hkj.symm]
        · simp
      rw [hsum_j] at hd
      rw [hd]
      exact_mod_cast hfj
  have hcent_toggle : ∀ J : Finset (Fin (Fintype.card E(G))),
      IsCentralSubset B b I 0 (if j ∈ J then J.erase j else insert j J) ↔
        IsCentralSubset B b I 0 J := by
    intro J
    rw [isCentralSubset_iff, isCentralSubset_iff]
    constructor
    · rintro ⟨x, hx⟩
      rw [mem_truncSubspace_iff] at hx
      refine ⟨x, (mem_truncSubspace_iff _ _ _ _ _ _).mpr ⟨hx.1, fun i hi ↦ ?_⟩⟩
      by_cases hij : i = j
      · subst hij
        have hxj := hall_zero x ((mem_realSolSet_iff B b x).mpr hx.1)
        simp [I, Matrix.one_apply, hxj]
      · refine hx.2 i ?_
        split_ifs
        · exact Finset.mem_erase.mpr ⟨hij, hi⟩
        · exact Finset.mem_insert_of_mem hi
    · rintro ⟨x, hx⟩
      rw [mem_truncSubspace_iff] at hx
      refine ⟨x, (mem_truncSubspace_iff _ _ _ _ _ _).mpr ⟨hx.1, fun i hi ↦ ?_⟩⟩
      by_cases hij : i = j
      · subst hij
        have hxj := hall_zero x ((mem_realSolSet_iff B b x).mpr hx.1)
        simp [I, Matrix.one_apply, hxj]
      · refine hx.2 i ?_
        split_ifs at hi
        · exact Finset.mem_of_mem_erase hi
        · exact (Finset.mem_insert.mp hi).resolve_left hij
  have hrank_toggle : ∀ J : Finset (Fin (Fintype.card E(G))),
      subRank B I (if j ∈ J then J.erase j else insert j J) = subRank B I J := by
    intro J
    have hins_eq : ∀ K : Finset (Fin (Fintype.card E(G))),
        subRank B I (insert j K) = subRank B I K := fun K ↦ by
      rw [subRank_def, subRank_def]
      refine congrArg (fun M : Submodule ℚ (Fin (Fintype.card E(G)) → ℚ) ↦ Module.finrank ℚ M) ?_
      apply le_antisymm
      · rw [rowSpanSub_def]
        refine Submodule.span_le.mpr ?_
        rintro v (hB | ⟨k, hk, rfl⟩)
        · rw [SetLike.mem_coe, rowSpanSub_def]
          exact Submodule.subset_span (Set.mem_union_left _ hB)
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hk) with rfl | hkK
          · exact rowSpanSub_mono B I (Finset.empty_subset K) hrow_ker
          · rw [SetLike.mem_coe, rowSpanSub_def]
            exact Submodule.subset_span (Set.mem_union_right _ ⟨k, hkK, rfl⟩)
      · exact rowSpanSub_mono B I (Finset.subset_insert j K)
    split_ifs with hjJ
    · conv_rhs => rw [← Finset.insert_erase hjJ]
      exact (hins_eq (J.erase j)).symm
    · exact hins_eq J
  rw [modularFlowPoly_eq_truncCharPoly, truncCharPoly_def]
  let togg : Finset (Fin (Fintype.card E(G))) → Finset (Fin (Fintype.card E(G))) :=
    fun J ↦ if j ∈ J then J.erase j else insert j J
  have hne : ∀ J, togg J ≠ J := fun J h ↦ by
    by_cases hjJ : j ∈ J
    · have : j ∈ togg J := h.symm ▸ hjJ
      simp [togg, hjJ] at this
    · have : j ∉ togg J := h.symm ▸ hjJ
      simp [togg, hjJ] at this
  have hinv : ∀ J, togg (togg J) = J := fun J ↦ by
    ext x
    by_cases hx : x = j
    · subst hx; dsimp [togg]; split_ifs <;> simp_all
    · dsimp [togg]; split_ifs <;> simp [Finset.mem_erase, Finset.mem_insert, hx]
  refine Finset.sum_involution (fun J _ ↦ togg J) ?_ ?_ ?_ ?_
  · intro J _
    have hr := hrank_toggle J
    have hcard : (-1 : ℤ) ^ (togg J).card = -((-1 : ℤ) ^ J.card) := by
      dsimp [togg]; split_ifs with hjJ
      · rw [← Finset.card_erase_add_one hjJ, pow_succ]; ring
      · rw [Finset.card_insert_of_notMem hjJ, pow_succ]; ring
    rw [hr, hcard, map_neg, neg_mul, add_neg_cancel]
  · intro J _ _; exact hne J
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
    exact (hcent_toggle J).mpr hJ
  · exact fun J _ ↦ hinv J

/-- **Corollary 4.2(3) (`\label{Modular-Flow}`, lines 1145--1147):** for any positive integers
`p, q`, if `b = [bZ]_q`, `b' = [bZ]_{pq}`, and `G` admits a nonhomogeneous `(ZMod (p * q), b')`-
flow, then `#F*(G, b; ZMod q) ≤ #F*(G, b'; ZMod (p * q))`. -/
theorem natCard_nowhereZeroFlowSet_le_mul {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (o : G.Orientation)
    (b : V(G) → ZMod q) (b' : V(G) → ZMod (p * q)) (bZ : V(G) → ℤ)
    (hb : ∀ v : V(G), b v = (bZ v : ZMod q))
    (hb' : ∀ v : V(G), b' v = (bZ v : ZMod (p * q)))
    (hflow : ∃ f : E(G) → ZMod (p * q), IsNonhomogFlow o b' f) :
    Nat.card (nowhereZeroFlowSet o b) ≤ Nat.card (nowhereZeroFlowSet o b') := by
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite E(G)
  rw [natCard_nowhereZeroFlowSet_eq_truncComplementCard q o b bZ hb,
    natCard_nowhereZeroFlowSet_eq_truncComplementCard (p * q) o b' bZ hb']
  have hdvd : ∀ i : Fin (intRank (signedIncidenceFinMatrix o)),
      Nat.gcd p (invFactor (signedIncidenceFinMatrix o) i).natAbs *
          Nat.gcd q (invFactor (signedIncidenceFinMatrix o) i).natAbs ∣
        (invFactor (signedIncidenceFinMatrix o) i).natAbs := fun i ↦ by
    rw [invFactor_eq_one_of_isTotallyUnimodular
      (signedIncidenceFinMatrix_isTotallyUnimodular o) i.isLt]
    simp
  have hbeq' : b' = fun v : V(G) ↦ (bZ v : ZMod (p * q)) := funext hb'
  have hb_col : Matrix.intCastVecHom (Fin (Fintype.card V(G))) (p * q) (vertexFunEquivFin G ℤ bZ) ∈
      Matrix.modSubgroup (p * q) (signedIncidenceFinMatrix o) := by
    obtain ⟨f, hf⟩ := hflow
    rw [hbeq', isNonhomogFlow_iff_mulVec] at hf
    refine ⟨edgeFunEquivFin G (ZMod (p * q)) f, ?_⟩
    ext i
    simp only [Matrix.modMulVec_apply, Int.coe_castRingHom,
      Matrix.intCastVecHom_apply, vertexFunEquivFin_apply]
    have hmul : ((signedIncidenceFinMatrix o).map (Int.cast : ℤ → ZMod (p * q)) *ᵥ
        edgeFunEquivFin G (ZMod (p * q)) f) i =
        ((bZ ((equivFinVertex G).symm i) : ℤ) : ZMod (p * q)) := by
      rw [signedIncidenceFinMatrix_mulVec_eq]
      have hsymm :
          (edgeFunEquivFin G (ZMod (p * q))).symm (edgeFunEquivFin G (ZMod (p * q)) f) = f :=
        (edgeFunEquivFin G (ZMod (p * q))).symm_apply_apply f
      rw [hsymm]
      exact congrFun hf ((equivFinVertex G).symm i)
    simpa [Matrix.mulVec, dotProduct] using hmul
  exact truncComplementCard_le_mul hp hq (signedIncidenceFinMatrix o)
    (vertexFunEquivFin G ℤ bZ)
    (1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ) 0 hdvd hb_col

end FlowCorollaries

end Papers.arxiv_2601_02912
