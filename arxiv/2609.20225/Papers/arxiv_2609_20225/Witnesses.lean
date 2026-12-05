module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongtao Li, Lele Liu, and Bo Ning, "The spectral Erdős book theorem: sharp bounds and stability",
arXiv:2609.20225, https://arxiv.org/abs/2609.20225. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_20225.ExtremalFamilies
public import Papers.arxiv_2609_20225.SpectralBounds
public import Papers.arxiv_2609_20225.Stability

/-!
# Problem Corollaries and Non-Degenerate Intended-Domain Witnesses (`arXiv:2609.20225`)

Provides the direct real-valued statements answering the Zhai–Lin spectral Erdős book problem
and the Li–Liu–Zhang Nosal book problem, together with
concrete non-degenerate finite-graph witnesses establishing joint hypothesis satisfiability across
the main theorems of the formalization.

## Main declarations

- **Problem resolutions**:
  - `SimpleGraph.SpectralBook.bookSize_gt_sixth_card_of_adjSpectralRadius_gt`: strict spectral
    Erdős book bound `bk(G) > n / 6` whenever `λ(G) > λ(T_{n,2})`.
  - `SimpleGraph.SpectralBook.bookSize_gt_third_sqrt_edges_of_nosal`: Nosal book bound
    `bk(G) > (1 / 3) * √m` whenever `m ≥ 1` and `λ(G) > √m`.
- **Non-degenerate intended-domain witnesses**:
  - `SimpleGraph.SpectralBook.witness_efrGraph_five_one`: `H_{5,1}` on `15` vertices jointly
    witnessing `bookSize_ge_edgeSpectral`, `bookSize_eq_edgeSpectral_iff`,
    `bookSize_ge_third_adjSpectralRadius`, `bookSize_ge_floor_sixth_add_one`,
    `bookSize_ge_fixedOrder`, and `bookSize_eq_lambda_sub_third_card_iff`.
  - `SimpleGraph.SpectralBook.witness_turanGraph_nine_three`: `T_{9,3}` on `9` vertices jointly
    witnessing `bookSize_ge_two_lambda`, `bookSize_eq_two_lambda_iff`,
    `bookSize_eq_two_lambda_sub_card_iff`, and `spectral_khadziivanov`.
  - `SimpleGraph.SpectralBook.witness_completeGraph_four_BN_refined`: `K₄` jointly witnessing
    `three_mul_card_cliqueFinset_three_eq_refined_iff`.
  - `SimpleGraph.SpectralBook.witness_efrGraph_four_one_tight`: `H_{4,1}` on `12` vertices jointly
    witnessing `IsTight`, `bookSize_eq_third_adjSpectralRadius_iff`, and
    `adjSpectralRadius_eq_of_bookSize_eq_third`.
  - `SimpleGraph.SpectralBook.witness_triangleLift_icosaComplement`: unbalanced triangle lift on
    `15` vertices from `icosaComplement` (`12` vertices) witnessing `triangleLift_properties` and
    `bookSize_gt_sixth_card_of_adjSpectralRadius_gt`.
  - `SimpleGraph.SpectralBook.witness_stability_efrGraph_four_one`: `H_{4,1}` (`12` vertices, `36`
    edges) witnessing `vertex_spectral_book_stability_explicit` and
    `edge_spectral_book_stability_explicit`.

## Source correspondence

Corresponds to `Sharp_spectral_booksize-9-16.tex`:
- `\label{prob-ZL}`, `\label{thm-confirm-Zhai-Lin}`:
  `bookSize_gt_sixth_card_of_adjSpectralRadius_gt`.
- `\label{prob-LLZ}`, `\label{thm:edge-spectral-intro}`:
  `bookSize_gt_third_sqrt_edges_of_nosal`.
- `\label{ex:EFR}`, `\label{thm:main-3}`:
  intended-domain witnesses.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace SimpleGraph.SpectralBook

/-! ### 1. Direct Problem Resolutions (`prob-ZL`, `prob-LLZ`) -/

section ProblemResolutions

/-- **Resolution of the Zhai–Lin spectral Erdős book problem**: every
`n`-vertex graph `G` with `λ(G) > λ(T_{n,2})` satisfies `bk(G) > n / 6`. -/
theorem bookSize_gt_sixth_card_of_adjSpectralRadius_gt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hρ : (turanGraph (Fintype.card V) 2).adjSpectralRadius < G.adjSpectralRadius) :
    (Fintype.card V : ℝ) / 6 < (G.bookSize : ℝ) := by
  have hnat := bookSize_ge_floor_sixth_add_one G hρ
  have hmod : Fintype.card V < 6 * (Fintype.card V / 6 + 1) := by omega
  have hreal : (Fintype.card V : ℝ) < 6 * (G.bookSize : ℝ) := by
    exact_mod_cast hmod.trans_le (Nat.mul_le_mul_left 6 hnat)
  linarith

/-- **Resolution of the Li–Liu–Zhang Nosal book problem**:
every finite simple graph `G` with `m` edges and `λ(G) > √m` satisfies
`bk(G) > (1 / 3) * √m`. -/
theorem bookSize_gt_third_sqrt_edges_of_nosal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hρ : Real.sqrt (#G.edgeFinset : ℝ) < G.adjSpectralRadius) :
    (1 / 3 : ℝ) * Real.sqrt (#G.edgeFinset : ℝ) < (G.bookSize : ℝ) := by
  have hρ_pos : 0 < G.adjSpectralRadius := (Real.sqrt_nonneg _).trans_lt hρ
  have hm : 1 ≤ #G.edgeFinset := by
    by_contra! h0
    have he0 : #G.edgeFinset = 0 := by omega
    have hbot : G = ⊥ := edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp he0)
    subst hbot
    exact lt_irrefl 0 (adjSpectralRadius_bot (V := V) ▸ hρ_pos)
  let H := G.induce {v : V | 0 < G.degree v}
  have hnbip : ¬ H.IsCompleteBipartite := fun hcb ↦ by
    have hsq := hcb.adjSpectralRadius_sq_eq_card_edgeFinset
    rw [adjSpectralRadius_induce_posDegree_eq, card_edgeFinset_induce_posDegree_eq] at hsq
    have hmul := mul_self_lt_mul_self (Real.sqrt_nonneg _) hρ
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _), ← sq] at hmul
    exact hmul.ne' hsq
  have hbound := bookSize_ge_edgeSpectral_of_not_iso_completeBipartite_posDegree G hm hρ.le hnbip
  have hm_pos : (0 : ℝ) < (#G.edgeFinset : ℝ) := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt (#G.edgeFinset : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hdiv : 2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) <
      2 * Real.sqrt (#G.edgeFinset : ℝ) / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hsq : Real.sqrt (#G.edgeFinset : ℝ) ^ 2 = (#G.edgeFinset : ℝ) := Real.sq_sqrt hm_pos.le
    nlinarith
  linarith

end ProblemResolutions

/-! ### 2. Non-Degenerate Intended-Domain Joint Witnesses -/

section Witnesses

/-- Non-degenerate intended-domain witness `H_{5,1}` on `15` vertices (`8`-regular with `60`
edges and book size `3`), jointly inhabiting the hypotheses and equality conditions of
`bookSize_ge_edgeSpectral`, `bookSize_eq_edgeSpectral_iff`, `bookSize_ge_third_adjSpectralRadius`,
`bookSize_ge_floor_sixth_add_one`, `bookSize_ge_fixedOrder`, and
`bookSize_eq_lambda_sub_third_card_iff`. -/
theorem witness_efrGraph_five_one :
    let G := efrGraph 5 1
    1 ≤ #G.edgeFinset ∧
      (∀ v, 0 < G.degree v) ∧
      (#G.edgeFinset : ℝ) < G.adjSpectralRadius ^ 2 ∧
      (turanGraph (Fintype.card ((Fin 3 × Fin 5) × Fin 1)) 2).adjSpectralRadius <
        G.adjSpectralRadius ∧
      ¬ Nonempty (G ≃g turanGraph (Fintype.card ((Fin 3 × Fin 5) × Fin 1)) 2) ∧
      (G.bookSize : ℝ) =
        G.adjSpectralRadius - 2 * (#G.edgeFinset : ℝ) / (3 * G.adjSpectralRadius) ∧
      (G.bookSize : ℝ) =
        G.adjSpectralRadius - (Fintype.card ((Fin 3 × Fin 5) × Fin 1) : ℝ) / 3 := by
  intro G
  have hm : 1 ≤ #G.edgeFinset := by
    change 1 ≤ #(efrGraph 5 1).edgeFinset
    rw [card_edgeFinset_efrGraph]; decide
  have hdeg : ∀ v, 0 < G.degree v := fun v ↦ by
    change 0 < (efrGraph 5 1).degree v
    rw [degree_efrGraph]; decide
  have hsq : (#G.edgeFinset : ℝ) < G.adjSpectralRadius ^ 2 := by
    have hsub := adjSpectralRadius_sq_sub_card_edgeFinset_efrGraph (s := 5) (t := 1)
      (by decide) (by decide)
    change (efrGraph 5 1).adjSpectralRadius ^ 2 - (#(efrGraph 5 1).edgeFinset : ℝ) = _ at hsub
    norm_num at hsub
    linarith
  have htur : (turanGraph (Fintype.card ((Fin 3 × Fin 5) × Fin 1)) 2).adjSpectralRadius <
      G.adjSpectralRadius := by
    have hc : Fintype.card ((Fin 3 × Fin 5) × Fin 1) = 3 * 5 * 1 := card_efrGraph 5 1
    rw [hc]
    exact adjSpectralRadius_turanGraph_two_lt_efrGraph (by decide) (by decide)
  have hnot : ¬ Nonempty (G ≃g turanGraph (Fintype.card ((Fin 3 × Fin 5) × Fin 1)) 2) :=
    fun ⟨e⟩ ↦ htur.ne' e.adjSpectralRadius_eq
  exact ⟨hm, hdeg, hsq, htur, hnot,
    bookSize_efrGraph_eq_edgeSpectral (by decide) (by decide),
    bookSize_efrGraph_eq_fixedOrder (by decide) (by decide)⟩

/-- Non-degenerate intended-domain witness `T_{9,3}` (`K_{3,3,3}`) on `9` vertices (`6`-regular,
`27` edges, book size `3`), jointly inhabiting `bookSize_ge_two_lambda`,
`bookSize_eq_two_lambda_iff`, `bookSize_eq_two_lambda_sub_card_iff`, and `spectral_khadziivanov`.
-/
theorem witness_turanGraph_nine_three :
    let G := turanGraph 9 3
    1 ≤ #G.edgeFinset ∧
      (∀ v, 0 < G.degree v) ∧
      ¬ Nonempty (G ≃g turanGraph (Fintype.card (Fin 9)) 2) ∧
      (turanGraph (Fintype.card (Fin 9)) 2).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      ((3 : ℝ) ^ 2 / (2 * (Nat.gcd 2 3 : ℝ)) < (Fintype.card (Fin 9) : ℝ)) ∧
      (G.bookSize : ℝ) = 2 * G.adjSpectralRadius - (Fintype.card (Fin 9) : ℝ) ∧
      ((3 : ℝ) - 2) / 3 * (Fintype.card (Fin 9) : ℝ) ≤ (G.bookSize : ℝ) := by
  intro G
  have h1 : 1 ≤ #G.edgeFinset := by
    change 1 ≤ #(turanGraph 9 3).edgeFinset
    exact Finset.card_pos.mpr ⟨s(0, 1), mem_edgeFinset.mpr (by decide)⟩
  have hdeg : ∀ v : Fin 9, 0 < G.degree v := fun v ↦ by
    refine (G.degree_pos_iff_exists_adj v).mpr ?_
    by_cases hv : v.1 % 3 = 0
    · exact ⟨⟨1, by decide⟩, by rw [turanGraph_adj]; change v.1 % 3 ≠ 1 % 3; omega⟩
    · exact ⟨⟨0, by decide⟩, by rw [turanGraph_adj]; change v.1 % 3 ≠ 0 % 3; omega⟩
  have hnot2 : ¬ Nonempty (G ≃g turanGraph (Fintype.card (Fin 9)) 2) := fun ⟨e⟩ ↦ by
    have hcl : G.IsNClique 3 ({0, 1, 2} : Finset (Fin 9)) := by
      refine ⟨fun x hx y hy hxy ↦ ?_, by decide⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hxy rfl).elim | rw [turanGraph_adj]; decide
    have hcf2 : (turanGraph (Fintype.card (Fin 9)) 2).CliqueFree 3 :=
      turanGraph_cliqueFree zero_lt_two
    exact (hcf2.comap e.toCopy.isContained) {0, 1, 2} hcl
  have hρ_le : (turanGraph (Fintype.card (Fin 9)) 2).adjSpectralRadius ≤ G.adjSpectralRadius := by
    rw [Fintype.card_fin]
    have hρ9 : G.adjSpectralRadius = 6 := by
      have h := adjSpectralRadius_eq_of_dvd_card_of_iso_turanGraph (G := G) (r := 3)
        (by decide) (by decide) ⟨SimpleGraph.Iso.refl⟩
      rw [Fintype.card_fin] at h; linarith
    have htur2 := adjSpectralRadius_turanGraph_two_le_half 9
    linarith
  have hgcd : (3 : ℝ) ^ 2 / (2 * (Nat.gcd 2 3 : ℝ)) < (Fintype.card (Fin 9) : ℝ) := by
    rw [Fintype.card_fin, show Nat.gcd 2 3 = 1 by decide]; norm_num
  have hkh := spectral_khadziivanov G (r := 3) (by decide) hgcd (by rw [Fintype.card_fin])
  have heq : (G.bookSize : ℝ) = 2 * G.adjSpectralRadius - (Fintype.card (Fin 9) : ℝ) := by
    rw [bookSize_eq_two_lambda_sub_card_iff G hnot2 hρ_le]
    exact ⟨3, by decide, by rw [Fintype.card_fin]; decide, ⟨SimpleGraph.Iso.refl⟩⟩
  exact ⟨h1, hdeg, hnot2, hρ_le, hgcd, heq, hkh⟩

/-- Non-degenerate intended-domain witness `K₄` jointly inhabiting
`three_mul_card_cliqueFinset_three_eq_refined_iff` at equality. -/
theorem witness_completeGraph_four_BN_refined :
    let G : SimpleGraph (Fin 4) := ⊤
    1 ≤ #G.edgeFinset ∧
      (∀ v, 0 < G.degree v) ∧
      (#(G.cliqueFinset 3) : ℝ) =
        (1 / 3 : ℝ) * (G.adjSpectralRadius + 1) *
          (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) := by
  intro G
  have hm : 1 ≤ #G.edgeFinset := Finset.card_pos.mpr ⟨s(0, 1), mem_edgeFinset.mpr (by decide)⟩
  have hdeg : ∀ v : Fin 4, 0 < G.degree v := fun v ↦
    (G.degree_pos_iff_exists_adj v).mpr
      ⟨if v = 0 then 1 else 0, by fin_cases v <;> decide⟩
  exact ⟨hm, hdeg, (three_mul_card_cliqueFinset_three_eq_refined_iff G hm hdeg).mpr (Or.inl rfl)⟩

/-- Non-degenerate intended-domain witness `H_{4,1}` on `12` vertices jointly inhabiting `IsTight`,
`bookSize_eq_third_adjSpectralRadius_iff`, and `adjSpectralRadius_eq_of_bookSize_eq_third`. -/
theorem witness_efrGraph_four_one_tight :
    let G := efrGraph 4 1
    IsTight G ∧
      ¬ Nonempty (G ≃g turanGraph (Fintype.card ((Fin 3 × Fin 4) × Fin 1)) 2) ∧
      (turanGraph (Fintype.card ((Fin 3 × Fin 4) × Fin 1)) 2).adjSpectralRadius ≤
        G.adjSpectralRadius ∧
      (G.bookSize : ℝ) = G.adjSpectralRadius / 3 := by
  intro G
  have ht : IsTight G := isTight_efrGraph_four (by decide)
  have hnot := ht.not_iso_turanGraph_two
  have hρ : (turanGraph (Fintype.card ((Fin 3 × Fin 4) × Fin 1)) 2).adjSpectralRadius ≤
      G.adjSpectralRadius := by
    have htur := adjSpectralRadius_turanGraph_two_le_half
      (Fintype.card ((Fin 3 × Fin 4) × Fin 1))
    linarith [ht.adjSpectralRadius_eq]
  exact ⟨ht, hnot, hρ, (bookSize_eq_third_adjSpectralRadius_iff G hnot hρ).mpr ht⟩

/-- Non-degenerate intended-domain witness `triangleLift icosaComplement T 1` on `15` vertices
(from `icosaComplement` on `12` vertices with a concrete triangle `T`), jointly inhabiting
`triangleLift_properties` and `bookSize_gt_sixth_card_of_adjSpectralRadius_gt`. -/
theorem witness_triangleLift_icosaComplement :
    let T : Finset (Fin 12) := {0, 1, 11}
    let G := triangleLift icosaComplement T 1
    icosaComplement.IsNClique 3 T ∧
      Fintype.card ((v : Fin 12) × Fin (triangleLiftWeight T 1 v)) = 15 ∧
      #G.edgeFinset = 57 ∧
      G.bookSize = 3 ∧
      (turanGraph 15 2).adjSpectralRadius < G.adjSpectralRadius := by
  intro T G
  have hT : icosaComplement.IsNClique 3 T := by
    refine ⟨fun x hx y hy hxy ↦ ?_, by decide⟩
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | rw [icosaComplement_adj]; decide
  obtain ⟨hn, hm, hbk, hρ⟩ := triangleLift_properties isTight_icosaComplement hT (t := 1) le_rfl
  rw [Fintype.card_fin] at hn
  have hn15 : Fintype.card ((v : Fin 12) × Fin (triangleLiftWeight T 1 v)) = 15 := by omega
  rw [hn15] at hm hbk hρ
  exact ⟨hT, hn15, by omega, by omega, hρ⟩

/-- Non-degenerate stability witness `H_{4,1}` (`12` vertices, `36` edges, spectral radius `6`,
book size `2`): at `ε = 1 / 100`, `H_{4,1}` satisfies the spectral hypotheses of both
`vertex_spectral_book_stability` and `edge_spectral_book_stability`, falls in the large-booksize
alternative `(1 / 6 - ε) * 12 ≤ 2` / `(1 / 3 - ε) * 6 ≤ 2`, and is applied directly to both
explicit stability theorems. -/
theorem witness_stability_efrGraph_four_one :
    let G := efrGraph 4 1
    let n : ℕ := Fintype.card ((Fin 3 × Fin 4) × Fin 1)
    let ε : ℝ := 1 / 100
    (1 / 2 - min ((10 : ℝ) ^ (-6 : ℤ)) ((ε / 17) ^ 3)) * (n : ℝ) ≤ G.adjSpectralRadius ∧
      (1 - (min ε (1 / 6)) ^ 3 / 1000) * Real.sqrt (#G.edgeFinset : ℝ) ≤
        G.adjSpectralRadius ∧
      ((1 / 6 - ε) * (n : ℝ) ≤ (G.bookSize : ℝ) ∨
        ∃ K : SimpleGraph ((Fin 3 × Fin 4) × Fin 1), ∃ _ : DecidableRel K.Adj,
          Nonempty (K ≃g turanGraph n 2) ∧ (edgeEditDist G K : ℝ) ≤ ε * (n : ℝ) ^ 2) ∧
      ((1 / 3 - ε) * Real.sqrt (#G.edgeFinset : ℝ) ≤ (G.bookSize : ℝ) ∨
        ∃ A B : Finset ((Fin 3 × Fin 4) × Fin 1), Disjoint A B ∧
          (edgeEditDist G (completeBipartiteOn A B) : ℝ) ≤ ε * (#G.edgeFinset : ℝ)) := by
  intro G n ε
  have ht : IsTight G := isTight_efrGraph_four (by decide)
  have hρ : G.adjSpectralRadius = 6 := by
    have hn : n = 12 := card_efrGraph 4 1
    rw [ht.adjSpectralRadius_eq]; change ((n : ℝ) / 2) = 6; rw [hn]; norm_num
  have hm1 : 1 ≤ #G.edgeFinset := by
    change 1 ≤ #(efrGraph 4 1).edgeFinset
    rw [card_edgeFinset_efrGraph]; decide
  have hm36 : (#G.edgeFinset : ℝ) = 36 := by
    change (#(efrGraph 4 1).edgeFinset : ℝ) = 36
    rw [card_edgeFinset_efrGraph]; norm_num
  have hsqrt : Real.sqrt (#G.edgeFinset : ℝ) = 6 := by
    rw [hm36, show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn12 : (n : ℝ) = 12 := by
    change ((Fintype.card ((Fin 3 × Fin 4) × Fin 1) : ℕ) : ℝ) = 12; simp
  have hv_hyp :
      (1 / 2 - min ((10 : ℝ) ^ (-6 : ℤ)) ((ε / 17) ^ 3)) * (n : ℝ) ≤ G.adjSpectralRadius := by
    have hmin_nn : 0 ≤ min ((10 : ℝ) ^ (-6 : ℤ)) ((ε / 17) ^ 3) :=
      le_min (by norm_num) (by dsimp [ε]; positivity)
    rw [hρ, hn12]; nlinarith
  have he_hyp :
      (1 - (min ε (1 / 6)) ^ 3 / 1000) * Real.sqrt (#G.edgeFinset : ℝ) ≤
        G.adjSpectralRadius := by
    have hmin_nn : 0 ≤ (min ε (1 / 6)) ^ 3 / 1000 := by
      have h0 : 0 ≤ min ε (1 / 6) := le_min (by dsimp [ε]; norm_num) (by norm_num)
      positivity
    rw [hρ, hsqrt]; nlinarith
  exact ⟨hv_hyp, he_hyp,
    vertex_spectral_book_stability_explicit G (by dsimp [ε]; norm_num) hv_hyp,
    edge_spectral_book_stability_explicit G (by dsimp [ε]; norm_num) hm1 he_hyp⟩

end Witnesses

end SimpleGraph.SpectralBook
