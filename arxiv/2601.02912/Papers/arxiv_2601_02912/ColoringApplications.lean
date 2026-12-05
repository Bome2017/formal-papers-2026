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

public import Papers.arxiv_2601_02912.CountingComparison
public import Papers.arxiv_2601_02912.GraphColoringFlow

/-!
# Group Coloring Applications (Corollary 4.1)

Formalizes the totally unimodular parameter simplification and Corollary 4.1
(`\label{Modular-Coloring}`, `Manuscript.tex`, lines 1043--1102)
of Ying Cao and Houshan Fu, *Characteristic quasi-polynomials of truncated arrangements*
(`arXiv:2601.02912v1`), inside `namespace Papers.arxiv_2601_02912`, under standard Lean axioms.

## Main declarations

* `dJFactor_eq_one_of_isTotallyUnimodular`, `tildeDJ_eq_ite_of_isTotallyUnimodular`:
  simplification of $d_J(q)$ and $\tilde{d}_J(q)$ when $C_J$ is totally unimodular.
* `toFinEdges`, `toFinEdges_def`, `toFinEdges_injective`, `toFinEdges_surjective`,
  `mem_toFinEdges_iff`, `card_toFinEdges`: edge-subset `Fin`-reindexing API shared with flows.
* `coloringAugMatrix`, `coloringAugMatrix_def`, `coloringThreshold`, `coloringTildeD`,
  `modularChromaticPoly`, `modularChromaticPoly_def`,
  `natCard_groupColoringSet_eq_truncComplementCard`, `natCard_groupColoringSet_eq_sum`,
  `natCard_groupColoringSet_eq_modularChromaticPoly_of_gt`,
  `modularChromaticPoly_eq_charPolyAffine`, `modularChromaticPoly_eq_zero_of_isLoopAt`,
  `modularChromaticPoly_eq_of_central_iff`, `natCard_groupColoringSet_le_mul`: Corollary 4.1.

## Source correspondence

Section 4 (`\label{Sec4}`, `Manuscript.tex`, lines 1043--1102):

* `\label{IDT}` / unimodular parameters: `dJFactor_eq_one_of_isTotallyUnimodular`,
  `tildeDJ_eq_ite_of_isTotallyUnimodular`.
* Corollary 4.1 (`\label{Modular-Coloring}`, lines 1052--1102):
  `natCard_groupColoringSet_eq_truncComplementCard`, `natCard_groupColoringSet_eq_sum`,
  `natCard_groupColoringSet_eq_modularChromaticPoly_of_gt`,
  `modularChromaticPoly_eq_charPolyAffine`, `modularChromaticPoly_eq_zero_of_isLoopAt`,
  `modularChromaticPoly_eq_of_central_iff`, `natCard_groupColoringSet_le_mul`.

## Formalization Notes

When $G$ has a loop $e$ with $w(e) = 0$ (`Manuscript.tex`, lines 1047--1048), the paper sets the
characteristic polynomial to $0$ (whereas `HyperplaneArrangement.charPolyAffine` filters out
zero-linear-part hyperplanes in `affineFlatFinset`); both the nondegenerate `charPolyAffine`
equality and the exact loop-vanishing theorem are proved here.
-/

public section

open Finset Matrix Polynomial
open scoped Graph Matrix

namespace Papers.arxiv_2601_02912

/-! ### 1. Totally Unimodular Simplification of `dJFactor` and `tildeDJ` -/

section TUMParameters

/-- If every positive invariant factor of `truncMatrix B A J` is `1` (e.g. when `truncMatrix B A J`
is totally unimodular), then `dJFactor q B A J = 1`. -/
theorem dJFactor_eq_one_of_isTotallyUnimodular {l m n : ℕ} (q : ℕ)
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m))
    (htum : (truncMatrix B A J).IsTotallyUnimodular) :
    dJFactor q B A J = 1 := by
  rw [dJFactor_def]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [invFactor_eq_one_of_isTotallyUnimodular htum j.isLt, Int.natAbs_one, Nat.gcd_one_right]

/-- For a subset `J` whose truncation matrix `truncMatrix B A J` is totally unimodular,
`tildeDJ q B b A a J` equals `1` if either `J` is central or `q` divides
`|(maxInvFactor (truncAugMatrix B b A a J))|`, and `0` otherwise. -/
theorem tildeDJ_eq_ite_of_isTotallyUnimodular {l m n : ℕ} (q : ℕ)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m))
    (htum : (truncMatrix B A J).IsTotallyUnimodular)
    [Decidable (IsCentralSubset B b A a J ∨
      q ∣ (maxInvFactor (truncAugMatrix B b A a J)).natAbs)] :
    tildeDJ q B b A a J =
      if IsCentralSubset B b A a J ∨ q ∣ (maxInvFactor (truncAugMatrix B b A a J)).natAbs
      then 1 else 0 := by
  classical
  have hd1 : dJFactor q B A J = 1 := dJFactor_eq_one_of_isTotallyUnimodular q B A J htum
  rw [tildeDJ_def, hd1]
  have hth := thompson_interlacing_col (truncMatrix B A J) (truncRhs b a J)
  have hle_rank : intRank (truncMatrix B A J) ≤ intRank (truncAugMatrix B b A a J) := by
    rw [truncAugMatrix_def]; exact hth.1.1
  have hrank_le : intRank (truncAugMatrix B b A a J) ≤ intRank (truncMatrix B A J) + 1 := by
    rw [truncAugMatrix_def]; exact hth.1.2
  have hinv_aug_lt : ∀ j < intRank (truncMatrix B A J),
      (invFactor (truncAugMatrix B b A a J) j).natAbs = 1 := by
    intro j hj
    have hdvd : invFactor (truncAugMatrix B b A a J) j ∣ invFactor (truncMatrix B A J) j := by
      rw [truncAugMatrix_def]; exact (hth.2 j).1
    rw [invFactor_eq_one_of_isTotallyUnimodular htum hj] at hdvd
    have hpos : 0 < invFactor (truncAugMatrix B b A a J) j :=
      invFactor_pos _ (lt_of_lt_of_le hj hle_rank)
    have heq1 : invFactor (truncAugMatrix B b A a J) j = 1 :=
      Int.eq_one_of_dvd_one hpos.le hdvd
    rw [heq1, Int.natAbs_one]
  have hcond :
      (∀ j < intRank (truncAugMatrix B b A a J),
        Nat.gcd q (invFactor (truncMatrix B A J) j).natAbs =
          Nat.gcd q (invFactor (truncAugMatrix B b A a J) j).natAbs) ↔
        (IsCentralSubset B b A a J ∨
          q ∣ (maxInvFactor (truncAugMatrix B b A a J)).natAbs) := by
    by_cases hcent : IsCentralSubset B b A a J
    · have hrank_eq : intRank (truncAugMatrix B b A a J) = intRank (truncMatrix B A J) :=
        (isCentralSubset_iff_intRank_truncAugMatrix_eq B b A a J).mp hcent
      refine ⟨fun _ ↦ Or.inl hcent, fun _ j hj ↦ ?_⟩
      have hj' : j < intRank (truncMatrix B A J) := hrank_eq ▸ hj
      rw [invFactor_eq_one_of_isTotallyUnimodular htum hj', Int.natAbs_one, hinv_aug_lt j hj']
    · have hrank_succ : intRank (truncAugMatrix B b A a J) = intRank (truncMatrix B A J) + 1 := by
        have hne : intRank (truncAugMatrix B b A a J) ≠ intRank (truncMatrix B A J) :=
          mt (isCentralSubset_iff_intRank_truncAugMatrix_eq B b A a J).mpr hcent
        omega
      have hmax : (maxInvFactor (truncAugMatrix B b A a J)).natAbs =
          (invFactor (truncAugMatrix B b A a J) (intRank (truncMatrix B A J))).natAbs := by
        rw [maxInvFactor_def, ite_eq_left (by omega), hrank_succ, Nat.add_sub_cancel]
      simp only [hcent, false_or, hmax]
      constructor
      · intro hall
        have hlast := hall (intRank (truncMatrix B A J)) (by omega)
        rw [invFactor_eq_zero_of_ge (truncMatrix B A J) le_rfl, Int.natAbs_zero,
          Nat.gcd_zero_right] at hlast
        rw [hlast]
        exact Nat.gcd_dvd_right q _
      · intro hdvd j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hrank_succ ▸ hj) with hj_lt | rfl
        · rw [invFactor_eq_one_of_isTotallyUnimodular htum hj_lt, Int.natAbs_one,
            hinv_aug_lt j hj_lt]
        · rw [invFactor_eq_zero_of_ge (truncMatrix B A J) le_rfl, Int.natAbs_zero,
            Nat.gcd_zero_right, Nat.gcd_eq_left hdvd]
  by_cases hP : IsCentralSubset B b A a J ∨ q ∣ (maxInvFactor (truncAugMatrix B b A a J)).natAbs
  · rw [ite_eq_left hP, ite_eq_left (hcond.mpr hP)]
  · rw [ite_eq_right hP, ite_eq_right (mt hcond.mp hP)]

end TUMParameters

/-! ### 2. Edge-Subset `Fin` Reindexing and Coloring Submatrix Bridges -/

section EdgeFinBridges

universe u v

variable {α : Type u} {β : Type v}

/-- Edge-index subset image of `S : Finset E(G)` inside `Fin |E(G)|` under `equivFinEdge G`. -/
noncomputable def toFinEdges (G : Graph α β) [Fintype E(G)] (S : Finset E(G)) :
    Finset (Fin (Fintype.card E(G))) :=
  S.map (equivFinEdge G).toEmbedding

/-- Definitional equation for `toFinEdges`. -/
theorem toFinEdges_def (G : Graph α β) [Fintype E(G)] (S : Finset E(G)) :
    toFinEdges G S = S.map (equivFinEdge G).toEmbedding := by
  rfl

theorem mem_toFinEdges_iff (G : Graph α β) [Fintype E(G)] (S : Finset E(G))
    (j : Fin (Fintype.card E(G))) :
    j ∈ toFinEdges G S ↔ (equivFinEdge G).symm j ∈ S := by
  simp only [toFinEdges_def, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨e, he, rfl⟩
    simpa using he
  · intro he
    exact ⟨(equivFinEdge G).symm j, he, by simp⟩

theorem map_symm_toFinEdges (G : Graph α β) [Fintype E(G)] (S : Finset E(G)) :
    (toFinEdges G S).map (equivFinEdge G).symm.toEmbedding = S := by
  ext e
  simp only [toFinEdges_def, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, ⟨e', he', rfl⟩, rfl⟩
    simpa using he'
  · intro he
    exact ⟨equivFinEdge G e, ⟨e, he, rfl⟩, by simp⟩

theorem card_toFinEdges (G : Graph α β) [Fintype E(G)] (S : Finset E(G)) :
    (toFinEdges G S).card = S.card := by
  rw [toFinEdges_def, Finset.card_map]

theorem toFinEdges_injective (G : Graph α β) [Fintype E(G)] :
    Function.Injective (toFinEdges G) := by
  intro S₁ S₂ h
  have := congrArg (fun T ↦ T.map (equivFinEdge G).symm.toEmbedding) h
  simpa [map_symm_toFinEdges] using this

theorem toFinEdges_surjective (G : Graph α β) [Fintype E(G)] :
    Function.Surjective (toFinEdges G) := by
  intro J
  refine ⟨J.map (equivFinEdge G).symm.toEmbedding, ?_⟩
  ext j
  simp [mem_toFinEdges_iff]

private lemma coloring_truncMatrix_eq_reindex {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (S : Finset E(G)) :
    ∃ e : Fin (0 + (toFinEdges G S).card) ≃ toFinEdges G S,
      ∀ r c, truncMatrix (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ)
          (signedIncidenceFinMatrix o)ᵀ (toFinEdges G S) r c =
        ((signedIncidenceFinMatrix o)ᵀ.submatrix (fun j : toFinEdges G S ↦ j.1) id)
          (e r) c := by
  let iso := (toFinEdges G S).orderIsoOfFin rfl
  let e : Fin (0 + (toFinEdges G S).card) ≃ toFinEdges G S :=
    (Fin.castOrderIso (Nat.zero_add _)).toEquiv.trans iso.toEquiv
  refine ⟨e, fun r c ↦ ?_⟩
  have hr : ∃ i₂ : Fin (toFinEdges G S).card, r = finSumFinEquiv (Sum.inr i₂) := by
    cases hs : finSumFinEquiv.symm r with
    | inl i₁ => exact Fin.elim0 i₁
    | inr i₂ => exact ⟨i₂, by rw [← hs, Equiv.apply_symm_apply]⟩
  rcases hr with ⟨i₂, rfl⟩
  rw [truncMatrix_apply (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ),
    Equiv.symm_apply_apply]
  have he : e (finSumFinEquiv (Sum.inr i₂)) = iso i₂ := by
    apply Subtype.ext
    simp [e, iso, finSumFinEquiv]
  rw [he]
  rfl

private lemma coloring_truncMatrix_isTotallyUnimodular {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] (o : G.Orientation) (S : Finset E(G)) :
    (truncMatrix (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ)
      (signedIncidenceFinMatrix o)ᵀ (toFinEdges G S)).IsTotallyUnimodular := by
  obtain ⟨e, he⟩ := coloring_truncMatrix_eq_reindex o S
  have hmat : truncMatrix (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ)
      (signedIncidenceFinMatrix o)ᵀ (toFinEdges G S) =
      ((signedIncidenceFinMatrix o)ᵀ.submatrix (fun j : toFinEdges G S ↦ j.1) id).reindex
        e.symm (Equiv.refl _) := by
    ext r c
    simpa [Matrix.reindex_apply] using he r c
  rw [hmat]
  exact ((signedIncidenceFinMatrix_transpose_isTotallyUnimodular o).submatrix _ _).submatrix _ _

private lemma coloring_subRank_eq {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (S : Finset E(G)) :
    subRank (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ)
      (signedIncidenceFinMatrix o)ᵀ (toFinEdges G S) = rankSubgraph G S := by
  obtain ⟨e, he⟩ := coloring_truncMatrix_eq_reindex o S
  rw [← intRank_truncMatrix_eq_subRank (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ),
    intRank_def]
  have hmat : (truncMatrix (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ)
      (signedIncidenceFinMatrix o)ᵀ (toFinEdges G S)).map (Int.cast : ℤ → ℚ) =
      (((signedIncidenceFinMatrix o)ᵀ.submatrix (fun j : toFinEdges G S ↦ j.1) id).map
        (Int.cast : ℤ → ℚ)).reindex e.symm (Equiv.refl _) := by
    ext r c
    simpa [Matrix.reindex_apply, Matrix.map_apply] using congrArg (Int.cast : ℤ → ℚ) (he r c)
  rw [hmat, Matrix.rank_reindex, rank_signedIncidenceFinMatrix_transpose_submatrix_map,
    map_symm_toFinEdges]

private lemma coloring_componentCount_eq {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (S : Finset E(G)) :
    Fintype.card V(G) -
        subRank (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ)
          (signedIncidenceFinMatrix o)ᵀ (toFinEdges G S) =
      (spanningSubgraph G S).componentCount := by
  rw [coloring_subRank_eq o S, rankSubgraph_def]
  have hle := componentCount_spanningSubgraph_le_card G S
  omega

private lemma coloring_lcmPeriod_eq_one {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (wZ : E(G) → ℤ) :
    lcmPeriod (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
      (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) = 1 := by
  classical
  rw [lcmPeriod_def]
  refine Nat.dvd_antisymm ?_ (Nat.one_dvd _)
  refine Finset.lcm_dvd fun J _ ↦ ?_
  have hJ : J = toFinEdges G (J.map (equivFinEdge G).symm.toEmbedding) := by
    ext j; simp [mem_toFinEdges_iff]
  have htum : (truncMatrix (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ)
      (signedIncidenceFinMatrix o)ᵀ J).IsTotallyUnimodular := by
    rw [hJ]; exact coloring_truncMatrix_isTotallyUnimodular o _
  rw [maxInvFactor_eq_one_of_isTotallyUnimodular htum, Int.natAbs_one]

end EdgeFinBridges

/-! ### 3. Corollary 4.1: Group Colorings -/

section GroupColoringCorollaries

universe u v

variable {α : Type u} {β : Type v}

/-- The augmented edge-submatrix `[M_Gᵀ, w]_S` of an orientation `o : G.Orientation` and integer
weight vector `wZ : E(G) → ℤ` on edge subset `S : Finset E(G)`. -/
noncomputable def coloringAugMatrix {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (wZ : E(G) → ℤ) (S : Finset E(G)) :
    Matrix (Fin (0 + (toFinEdges G S).card)) (Fin (Fintype.card V(G) + 1)) ℤ :=
  truncAugMatrix (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
    (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) (toFinEdges G S)

/-- Definitional equation for `coloringAugMatrix`. -/
theorem coloringAugMatrix_def {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (wZ : E(G) → ℤ) (S : Finset E(G)) :
    coloringAugMatrix o wZ S =
      truncAugMatrix (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
        (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) (toFinEdges G S) := by
  rfl

/-- An edge subset `S` has `r([M_Gᵀ, w]_S) = r(G|S)` (i.e., is balanced / central for
`(o, wZ)`). -/
theorem coloring_isCentralSubset_iff_intRank_eq {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (wZ : E(G) → ℤ) (S : Finset E(G)) :
    IsCentralSubset (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
        (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) (toFinEdges G S) ↔
      intRank (coloringAugMatrix o wZ S) = rankSubgraph G S := by
  rw [coloringAugMatrix_def, isCentralSubset_iff_intRank_truncAugMatrix_eq,
    intRank_truncMatrix_eq_subRank, coloring_subRank_eq o S]

/-- Threshold `q_w` for modular group colorings (`Manuscript.tex`, line 1063): maximum of
`|d([M_Gᵀ, w]_S)|` over unbalanced subsets `S ⊆ E(G)`. -/
noncomputable def coloringThreshold {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (wZ : E(G) → ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset E(G) ↦
      intRank (coloringAugMatrix o wZ S) ≠ rankSubgraph G S).sup
    fun S ↦ (maxInvFactor (coloringAugMatrix o wZ S)).natAbs

theorem coloringThreshold_eq_thresholdQ0 {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (wZ : E(G) → ℤ) :
    coloringThreshold o wZ =
      thresholdQ0 (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
        (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) := by
  classical
  rw [coloringThreshold, thresholdQ0_def]
  refine le_antisymm (Finset.sup_le fun S hS ↦ ?_) (Finset.sup_le fun J hJ ↦ ?_)
  · have hnc : ¬ IsCentralSubset (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
        (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) (toFinEdges G S) := by
      rw [coloring_isCentralSubset_iff_intRank_eq]
      exact (Finset.mem_filter.mp hS).2
    exact Finset.le_sup (f := fun J ↦ (maxInvFactor (truncAugMatrix _ _ _ _ J)).natAbs)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩)
  · have hJnc := (Finset.mem_filter.mp hJ).2
    let S := J.map (equivFinEdge G).symm.toEmbedding
    have hJS : toFinEdges G S = J := by
      ext j; simp [S, mem_toFinEdges_iff]
    have hS_ne : intRank (coloringAugMatrix o wZ S) ≠ rankSubgraph G S := by
      rw [ne_eq, ← coloring_isCentralSubset_iff_intRank_eq o wZ S, hJS]
      exact hJnc
    have hmem : S ∈ Finset.univ.filter fun T : Finset E(G) ↦
        intRank (coloringAugMatrix o wZ T) ≠ rankSubgraph G T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS_ne⟩
    have hle := Finset.le_sup (f := fun T : Finset E(G) ↦
      (maxInvFactor (coloringAugMatrix o wZ T)).natAbs) hmem
    rw [← hJS]
    simpa only [coloringAugMatrix_def] using hle

/-- Weight `\tilde d_S(q)` for group coloring (`Manuscript.tex`, lines 1067--1073). -/
noncomputable def coloringTildeD {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (q : ℕ) (o : G.Orientation) (wZ : E(G) → ℤ) (S : Finset E(G)) : ℕ := by
  classical
  exact if intRank (coloringAugMatrix o wZ S) = rankSubgraph G S ∨
      q ∣ (maxInvFactor (coloringAugMatrix o wZ S)).natAbs
    then 1 else 0

theorem coloringTildeD_eq_tildeDJ {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (q : ℕ) (o : G.Orientation) (wZ : E(G) → ℤ) (S : Finset E(G)) :
    coloringTildeD q o wZ S =
      tildeDJ q (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
        (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) (toFinEdges G S) := by
  classical
  rw [tildeDJ_eq_ite_of_isTotallyUnimodular q _ _ _ _ (toFinEdges G S)
    (coloring_truncMatrix_isTotallyUnimodular o S)]
  simp only [coloringTildeD, coloring_isCentralSubset_iff_intRank_eq, coloringAugMatrix_def]

/-- The modular chromatic polynomial `χ(G, w; t)` (`Manuscript.tex`, line 1081). -/
noncomputable def modularChromaticPoly {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (wZ : E(G) → ℤ) : Polynomial ℤ := by
  classical
  exact ∑ S : Finset E(G) with intRank (coloringAugMatrix o wZ S) = rankSubgraph G S,
    Polynomial.C ((-1 : ℤ) ^ S.card) * Polynomial.X ^ (spanningSubgraph G S).componentCount

/-- Definitional equation for `modularChromaticPoly`. -/
theorem modularChromaticPoly_def {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (wZ : E(G) → ℤ)
    [DecidablePred fun S : Finset E(G) ↦
      intRank (coloringAugMatrix o wZ S) = rankSubgraph G S] :
    modularChromaticPoly o wZ =
      ∑ S : Finset E(G) with intRank (coloringAugMatrix o wZ S) = rankSubgraph G S,
        Polynomial.C ((-1 : ℤ) ^ S.card) *
          Polynomial.X ^ (spanningSubgraph G S).componentCount := by
  classical
  dsimp [modularChromaticPoly]
  rw [Finset.filter_congr_decidable]

theorem modularChromaticPoly_eq_truncCharPoly {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (wZ : E(G) → ℤ) :
    modularChromaticPoly o wZ =
      truncCharPoly (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
        (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) := by
  classical
  rw [modularChromaticPoly_def, truncCharPoly_def]
  refine (Finset.sum_bij (fun S _ ↦ toFinEdges G S) ?_ ?_ ?_ ?_)
  · intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [coloring_isCentralSubset_iff_intRank_eq]
    exact (Finset.mem_filter.mp hS).2
  · intro S₁ _ S₂ _ h; exact toFinEdges_injective G h
  · intro J hJ
    obtain ⟨S, hS⟩ := toFinEdges_surjective G J
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hS⟩
    rw [← coloring_isCentralSubset_iff_intRank_eq, hS]
    exact (Finset.mem_filter.mp hJ).2
  · intro S _
    rw [card_toFinEdges, coloring_componentCount_eq o S]

/-- **Corollary 4.1:** for `w = [wZ]_q`, `C(G, w; ZMod q)` is
in bijection with `truncComplementMod q 0 0 (M_G^T) wZ`, so their cardinalities coincide. -/
theorem natCard_groupColoringSet_eq_truncComplementCard {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] (q : ℕ) (o : G.Orientation) (w : E(G) → ZMod q) (wZ : E(G) → ℤ)
    (hw : ∀ e : E(G), w e = (wZ e : ZMod q)) :
    Nat.card (groupColoringSet o w) =
      truncComplementCard q (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
        (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) := by
  have hweq : w = fun e : E(G) ↦ (wZ e : ZMod q) := funext hw
  subst hweq
  rw [truncComplementCard_def q (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ),
    truncComplementMod_zero_rows]
  have hw' : ∀ j : Fin (Fintype.card E(G)),
      edgeFunEquivFin G (ZMod q) (fun e : E(G) ↦ (wZ e : ZMod q)) j =
        (edgeFunEquivFin G ℤ wZ j : ZMod q) := fun j ↦ by simp
  have heqv := groupColoringSetEquivFin o q (fun e : E(G) ↦ (wZ e : ZMod q))
  have hset : {x : Fin (Fintype.card V(G)) → ZMod q |
      ∀ j : Fin (Fintype.card E(G)),
        (((signedIncidenceFinMatrix o).map (Int.cast : ℤ → ZMod q))ᵀ *ᵥ x) j ≠
          edgeFunEquivFin G (ZMod q) (fun e : E(G) ↦ (wZ e : ZMod q)) j} =
      {x : Fin (Fintype.card V(G)) → ZMod q |
        ∀ j : Fin (Fintype.card E(G)),
          ∑ k : Fin (Fintype.card V(G)),
            ((signedIncidenceFinMatrix o)ᵀ j k : ZMod q) * x k ≠
              (edgeFunEquivFin G ℤ wZ j : ZMod q)} := by
    ext x
    simp only [Set.mem_ofPred_eq, hw', Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.map_apply]
  exact Nat.card_congr (heqv.trans (Equiv.cast (congrArg Set.Elem hset)))

/-- **Corollary 4.1(1) (`\label{Modular-Coloring}`, lines 1089--1092):** for all `0 < q` and
`w = [wZ]_q`, `#C(G, w; ZMod q) = ∑ S ⊆ E(G), (-1)^|S| * coloringTildeD q o wZ S * q^c(G|S)`. -/
theorem natCard_groupColoringSet_eq_sum {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    {q : ℕ} (hq : 0 < q) (o : G.Orientation) (w : E(G) → ZMod q) (wZ : E(G) → ℤ)
    (hw : ∀ e : E(G), w e = (wZ e : ZMod q)) :
    (Nat.card (groupColoringSet o w) : ℤ) =
      ∑ S : Finset E(G), (-1 : ℤ) ^ S.card * (coloringTildeD q o wZ S : ℤ) *
        (q : ℤ) ^ (spanningSubgraph G S).componentCount := by
  rw [natCard_groupColoringSet_eq_truncComplementCard q o w wZ hw, truncComplementCard_eq_sum hq]
  refine (Finset.sum_bij (fun S _ ↦ toFinEdges G S) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ toFinEdges_injective G h)
    (fun J _ ↦ let ⟨S, hS⟩ := toFinEdges_surjective G J; ⟨S, Finset.mem_univ _, hS⟩)
    fun S _ ↦ ?_).symm
  rw [card_toFinEdges, coloringTildeD_eq_tildeDJ, coloring_componentCount_eq o S]

/-- **Corollary 4.1(1) (`\label{Modular-Coloring}`, lines 1093--1096):** for all
`q > coloringThreshold o wZ` and `w = [wZ]_q`,
`#C(G, w; ZMod q) = (modularChromaticPoly o wZ).eval (q : ℤ)`. -/
theorem natCard_groupColoringSet_eq_modularChromaticPoly_of_gt {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] {q : ℕ} (o : G.Orientation) (w : E(G) → ZMod q) (wZ : E(G) → ℤ)
    (hw : ∀ e : E(G), w e = (wZ e : ZMod q)) (hq : coloringThreshold o wZ < q) :
    (Nat.card (groupColoringSet o w) : ℤ) = (modularChromaticPoly o wZ).eval (q : ℤ) := by
  have hq' : thresholdQ0 (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
      (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) < q := by
    rwa [← coloringThreshold_eq_thresholdQ0]
  have hcop : Nat.Coprime q
      (lcmPeriod (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
        (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ)) := by
    rw [coloring_lcmPeriod_eq_one]
    exact Nat.coprime_one_right q
  rw [natCard_groupColoringSet_eq_truncComplementCard q o w wZ hw,
    truncComplementCard_eq_charQuasiPoly_of_gt _ _ _ _ hq',
    ← truncCharPoly_eval_eq_charQuasiPoly_of_coprime _ _ _ _ hcop,
    modularChromaticPoly_eq_truncCharPoly]

/-- **Corollary 4.1(2) (`\label{Modular-Coloring}`, nondegenerate case):** when every loop edge
`e` has `wZ e ≠ 0` (so no affinographic hyperplane is the whole space `ℝ^{V(G)}`),
`modularChromaticPoly o wZ` equals `HyperplaneArrangement.charPolyAffine` of the affinographic
arrangement. -/
theorem modularChromaticPoly_eq_charPolyAffine {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (wZ : E(G) → ℤ)
    (hloop : ∀ e : E(G), o.tail e = o.head e → wZ e ≠ 0) :
    modularChromaticPoly o wZ =
      HyperplaneArrangement.charPolyAffine
        (truncAffineArr (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ)
          (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) 0) := by
  classical
  rw [modularChromaticPoly_eq_truncCharPoly]
  refine truncCharPoly_eq_charPolyAffine _ _ _ _ ?_ fun j huniv ↦ ?_
  · rw [mem_realSolSet_iff]
    ext i; exact Fin.elim0 i
  · let B0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ := 0
    let e : E(G) := (equivFinEdge G).symm j
    have hmem_all : ∀ v : Fin (Fintype.card V(G)) → ℝ,
        ∑ k : Fin (Fintype.card V(G)), ((signedIncidenceFinMatrix o)ᵀ j k : ℝ) * v k =
          (edgeFunEquivFin G ℤ wZ j : ℝ) := by
      intro v
      have hv_ker : v ∈ LinearMap.ker ((B0.map (Int.cast : ℤ → ℝ)).mulVecLin) := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext i; exact Fin.elim0 i
      have hmem : (⟨v, hv_ker⟩ : LinearMap.ker ((B0.map (Int.cast : ℤ → ℝ)).mulVecLin)) ∈
          HyperplaneArrangement.affineHyperplaneSet
            (truncAffineArr B0 (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) 0 j) := by
        rw [huniv]; trivial
      rw [mem_affineHyperplaneSet_truncAffineArr_iff] at hmem
      simpa using hmem
    have hv0 := hmem_all 0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hv0
    have hw0 : wZ e = 0 := by
      have : (wZ e : ℝ) = 0 := by simpa [e, edgeFunEquivFin_apply] using hv0.symm
      exact Int.cast_eq_zero.mp this
    have hnonloop : o.tail e ≠ o.head e := fun hth ↦ hloop e hth hw0
    let v0 : Fin (Fintype.card V(G)) → ℝ := fun k ↦
      if k = equivFinVertex G (o.head e) then 1 else 0
    have hsum1 := hmem_all v0
    have hmul : ∑ k : Fin (Fintype.card V(G)),
        ((signedIncidenceFinMatrix o)ᵀ j k : ℝ) * v0 k = 1 := by
      simp only [v0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.transpose_apply, signedIncidenceFinMatrix_apply]
      rw [signedIncidenceMatrix_apply_of_head o hnonloop]
      · simp
      · simp
    rw [hmul] at hsum1
    linarith

private lemma componentCount_spanningSubgraph_toggle {G : Graph α β} [DecidableEq E(G)]
    {S : Finset E(G)} {e : E(G)} {v : α} (hl : G.IsLoopAt e.1 v) :
    (spanningSubgraph G (if e ∈ S then S.erase e else insert e S)).componentCount =
      (spanningSubgraph G S).componentCount := by
  let S' := if e ∈ S then S.erase e else insert e S
  have h1 : ∀ (T : Finset E(G)) (x y : α),
      (spanningSubgraph G T).Adj x y ↔ ∃ f ∈ T, G.IsLink f.1 x y := by
    intro T x y
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨⟨e', he', rfl⟩, hlink⟩ := (spanningSubgraph_isLink G T b x y).mp hb
      exact ⟨e', he', hlink⟩
    · rintro ⟨f, hf, hlink⟩
      exact ⟨f.1, (spanningSubgraph_isLink G T f.1 x y).mpr ⟨⟨f, hf, rfl⟩, hlink⟩⟩
  have hadj : ∀ x y : α, x ≠ y →
      ((spanningSubgraph G S').Adj x y ↔ (spanningSubgraph G S).Adj x y) := by
    intro x y hne
    rw [h1, h1]
    constructor
    · rintro ⟨f, hf, hlink⟩
      by_cases hfe : f = e
      · subst hfe
        have hx : x = v := (hl.eq_of_inc hlink.inc_left).symm
        have hy : y = v := (hl.eq_of_inc hlink.inc_right).symm
        exact False.elim (hne (hx.trans hy.symm))
      · refine ⟨f, ?_, hlink⟩
        dsimp only [S'] at hf
        split_ifs at hf with heS
        · exact Finset.mem_of_mem_erase hf
        · exact (Finset.mem_insert.mp hf).resolve_left hfe
    · rintro ⟨f, hf, hlink⟩
      by_cases hfe : f = e
      · subst hfe
        have hx : x = v := (hl.eq_of_inc hlink.inc_left).symm
        have hy : y = v := (hl.eq_of_inc hlink.inc_right).symm
        exact False.elim (hne (hx.trans hy.symm))
      · refine ⟨f, ?_, hlink⟩
        dsimp only [S']
        split_ifs with heS
        · exact Finset.mem_erase.mpr ⟨hfe, hf⟩
        · exact Finset.mem_insert_of_mem hf
  have hVeq : ∀ z : α, z ∈ V(spanningSubgraph G S') ↔ z ∈ V(spanningSubgraph G S) := by
    intro z; rw [vertexSet_spanningSubgraph, vertexSet_spanningSubgraph]
  let vEquiv : V(spanningSubgraph G S') ≃ V(spanningSubgraph G S) :=
    Equiv.subtypeEquivRight hVeq
  let gIso : (spanningSubgraph G S').toSimpleGraph ≃g (spanningSubgraph G S).toSimpleGraph :=
    { toEquiv := vEquiv
      map_rel_iff' := by
        intro x y
        simp only [Graph.toSimpleGraph_adj, ne_eq, vEquiv, Equiv.subtypeEquivRight_apply,
          Subtype.mk.injEq]
        constructor
        · rintro ⟨hne, hxy⟩
          have hne' : x.1 ≠ y.1 := hne
          exact ⟨fun h ↦ hne' (congrArg Subtype.val h), (hadj x.1 y.1 hne').mpr hxy⟩
        · rintro ⟨hne, hxy⟩
          have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
          exact ⟨hne', (hadj x.1 y.1 hne').mp hxy⟩ }
  rw [Graph.componentCount_eq_natCard_toSimpleGraph,
    Graph.componentCount_eq_natCard_toSimpleGraph]
  exact Nat.card_congr gIso.connectedComponentEquiv

/-- **Loop vanishing (`Manuscript.tex`, lines 1047--1048):** if `G` has a loop `e` with `wZ e = 0`,
then the modular chromatic polynomial `modularChromaticPoly o wZ` is identically `0` (matching the
paper's geometric convention where `H_e = ℝ^{V(G)}` forces `χ = 0`). -/
theorem modularChromaticPoly_eq_zero_of_isLoopAt {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) {wZ : E(G) → ℤ} {e : E(G)} {v : α}
    (hl : G.IsLoopAt e.1 v) (hw : wZ e = 0) :
    modularChromaticPoly o wZ = 0 := by
  classical
  let j₀ : Fin (Fintype.card E(G)) := equivFinEdge G e
  have hrow0 : ∀ k : Fin (Fintype.card V(G)),
      (signedIncidenceFinMatrix o)ᵀ j₀ k = 0 := fun k ↦ by
    simp only [Matrix.transpose_apply, signedIncidenceFinMatrix_apply, j₀,
      Equiv.symm_apply_apply]
    exact signedIncidenceMatrix_apply_of_isLoopAt o hl _
  have hw0 : edgeFunEquivFin G ℤ wZ j₀ = 0 := by
    simp [edgeFunEquivFin_apply, j₀, hw]
  let togg : Finset E(G) → Finset E(G) := fun S ↦ if e ∈ S then S.erase e else insert e S
  have hsub_eq : ∀ S : Finset E(G),
      truncSubspace (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
          (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) (toFinEdges G (togg S)) =
        truncSubspace (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) 0
          (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin G ℤ wZ) (toFinEdges G S) := by
    intro S
    ext x
    rw [mem_truncSubspace_iff, mem_truncSubspace_iff]
    refine and_congr_right fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
    · by_cases hj0 : j = j₀
      · rw [hj0]
        simp only [Int.cast_zero, hw0]
        rw [Finset.sum_eq_zero]
        intro k _
        rw [hrow0 k, Int.cast_zero, zero_mul]
      · refine h j ?_
        rw [mem_toFinEdges_iff] at hj ⊢
        have hne_e : (equivFinEdge G).symm j ≠ e := fun h' ↦ hj0 (by
          rw [← (equivFinEdge G).apply_symm_apply j, h'])
        dsimp [togg]; split_ifs with heS
        · exact Finset.mem_erase.mpr ⟨hne_e, hj⟩
        · exact Finset.mem_insert_of_mem hj
    · by_cases hj0 : j = j₀
      · rw [hj0]
        simp only [Int.cast_zero, hw0]
        rw [Finset.sum_eq_zero]
        intro k _
        rw [hrow0 k, Int.cast_zero, zero_mul]
      · refine h j ?_
        rw [mem_toFinEdges_iff] at hj ⊢
        have hne_e : (equivFinEdge G).symm j ≠ e := fun h' ↦ hj0 (by
          rw [← (equivFinEdge G).apply_symm_apply j, h'])
        dsimp [togg] at hj; split_ifs at hj with heS
        · exact Finset.mem_of_mem_erase hj
        · exact (Finset.mem_insert.mp hj).resolve_left hne_e
  have hrank_toggle : ∀ S : Finset E(G),
      intRank (coloringAugMatrix o wZ (togg S)) = intRank (coloringAugMatrix o wZ S) ∧
      rankSubgraph G (togg S) = rankSubgraph G S := by
    intro S
    have hcomp : (spanningSubgraph G (togg S)).componentCount =
        (spanningSubgraph G S).componentCount :=
      componentCount_spanningSubgraph_toggle hl
    have hrank_sub : rankSubgraph G (togg S) = rankSubgraph G S := by
      rw [rankSubgraph_def, rankSubgraph_def, hcomp]
    have hcent_iff : intRank (coloringAugMatrix o wZ (togg S)) = rankSubgraph G (togg S) ↔
        intRank (coloringAugMatrix o wZ S) = rankSubgraph G S := by
      rw [← coloring_isCentralSubset_iff_intRank_eq, ← coloring_isCentralSubset_iff_intRank_eq,
        isCentralSubset_iff, isCentralSubset_iff, hsub_eq S]
    have hle1 := (thompson_interlacing_col (truncMatrix
        (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) (signedIncidenceFinMatrix o)ᵀ
        (toFinEdges G (togg S)))
      (truncRhs 0 (edgeFunEquivFin G ℤ wZ) (toFinEdges G (togg S)))).1
    have hle2 := (thompson_interlacing_col (truncMatrix
        (0 : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) (signedIncidenceFinMatrix o)ᵀ
        (toFinEdges G S))
      (truncRhs 0 (edgeFunEquivFin G ℤ wZ) (toFinEdges G S))).1
    rw [← truncAugMatrix_def, ← coloringAugMatrix_def,
      intRank_truncMatrix_eq_subRank, coloring_subRank_eq] at hle1 hle2
    refine ⟨?_, hrank_sub⟩
    by_cases hc : intRank (coloringAugMatrix o wZ S) = rankSubgraph G S
    · rw [hcent_iff.mpr hc, hc, hrank_sub]
    · have hc' : intRank (coloringAugMatrix o wZ (togg S)) ≠ rankSubgraph G (togg S) :=
        fun h ↦ hc (hcent_iff.mp h)
      omega
  rw [modularChromaticPoly_def]
  have hne : ∀ S, togg S ≠ S := fun S h ↦ by
    by_cases heS : e ∈ S
    · have : e ∈ togg S := h.symm ▸ heS
      simp [togg, heS] at this
    · have : e ∉ togg S := h.symm ▸ heS
      simp [togg, heS] at this
  have hinv : ∀ S, togg (togg S) = S := fun S ↦ by
    ext x
    by_cases hx : x = e
    · subst hx; dsimp [togg]; split_ifs <;> simp_all
    · dsimp [togg]; split_ifs <;> simp [Finset.mem_erase, Finset.mem_insert, hx]
  refine Finset.sum_involution (fun S _ ↦ togg S) ?_ ?_ ?_ ?_
  · intro S _
    have hcomp := componentCount_spanningSubgraph_toggle (S := S) hl
    have hcard : (-1 : ℤ) ^ (togg S).card = -((-1 : ℤ) ^ S.card) := by
      dsimp [togg]; split_ifs with heS
      · rw [← Finset.card_erase_add_one heS, pow_succ]; ring
      · rw [Finset.card_insert_of_notMem heS, pow_succ]; ring
    rw [hcomp, hcard, map_neg, neg_mul, add_neg_cancel]
  · intro S _ _; exact hne S
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    rw [(hrank_toggle S).1, (hrank_toggle S).2, hS]
  · exact fun S _ ↦ hinv S

/-- **Orientation invariance (`Manuscript.tex`, line 1101):** two orientations `o₁, o₂` of `G` with
weights `w₁, w₂ : E(G) → ℤ` sharing the same family of balanced (central) edge subsets yield the
same modular chromatic polynomial `χ(G, w₁; t) = χ(G, w₂; t)`. -/
theorem modularChromaticPoly_eq_of_central_iff {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    (o₁ o₂ : G.Orientation) (w₁ w₂ : E(G) → ℤ)
    (hbal : ∀ S : Finset E(G),
      intRank (coloringAugMatrix o₁ w₁ S) = rankSubgraph G S ↔
        intRank (coloringAugMatrix o₂ w₂ S) = rankSubgraph G S) :
    modularChromaticPoly o₁ w₁ = modularChromaticPoly o₂ w₂ := by
  classical
  rw [modularChromaticPoly_def, modularChromaticPoly_def]
  refine Finset.sum_congr (Finset.filter_congr fun S _ ↦ hbal S) fun _ _ ↦ rfl

/-- **Corollary 4.1(3) (`\label{Modular-Coloring}`, lines 1098--1099):** for any positive integers
`p, q`, if `w = [wZ]_q` and `w' = [wZ]_{pq}`, then
`#C(G, w; ZMod q) ≤ #C(G, w'; ZMod (p * q))`. -/
theorem natCard_groupColoringSet_le_mul {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (o : G.Orientation)
    (w : E(G) → ZMod q) (w' : E(G) → ZMod (p * q)) (wZ : E(G) → ℤ)
    (hw : ∀ e : E(G), w e = (wZ e : ZMod q))
    (hw' : ∀ e : E(G), w' e = (wZ e : ZMod (p * q))) :
    Nat.card (groupColoringSet o w) ≤ Nat.card (groupColoringSet o w') := by
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite E(G)
  rw [natCard_groupColoringSet_eq_truncComplementCard q o w wZ hw,
    natCard_groupColoringSet_eq_truncComplementCard (p * q) o w' wZ hw']
  have hle := truncComplementCard_le_mul_full hp hq (signedIncidenceFinMatrix o)ᵀ
    (edgeFunEquivFin G ℤ wZ)
  rwa [show (![] : Matrix (Fin 0) (Fin (Fintype.card V(G))) ℤ) = 0 from Subsingleton.elim _ _,
    show (![] : Fin 0 → ℤ) = 0 from Subsingleton.elim _ _] at hle

end GroupColoringCorollaries

end Papers.arxiv_2601_02912
