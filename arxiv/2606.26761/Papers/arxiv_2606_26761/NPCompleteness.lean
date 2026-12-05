module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "Maximum Forest Number of
   General Bipartite Graphs: Structural and Complexity Results", arXiv:2606.26761 (v1),
   https://arxiv.org/abs/2606.26761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.MaxKCover.Basic
public import Papers.arxiv_2606_26761.BalancedBipartiteReduction

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Papers.arxiv_2606_26761.PolyTimeAcyclic

/-!
# $\mathrm{NP}$-Completeness of the Forest Number Problem on Balanced Bipartite Graphs

Formalizes the Karp reduction, unconditional $\mathrm{NP}$-completeness, and forbidden induced
subgraph non-characterization of Daniel Iľkovič, *Maximum Forest Number of General Bipartite
Graphs: Structural and Complexity Results* (`arXiv:2606.26761v1`), over `SimpleGraph.FinGraph` and
`SimpleGraph.encodeFinGraph` under standard Lean axioms:

1. **Soundness, completeness & polynomial-time computability of the Karp reduction**:
   exact language equivalence `Papers.arxiv_2606_26761.normalizedMisToBalancedBipartite_mem_iff`
   on normalized instances, deterministic polynomial-time computability
   `Papers.arxiv_2606_26761.computableInPolyTime_normalizedMisToBalancedBipartite`, composition
   with `Papers.arxiv_2606_26761.normalizeIndependentSet` into the total reduction
   `Papers.arxiv_2606_26761.misToBalancedBipartite` (and its subtype lift
   `Papers.arxiv_2606_26761.misToBalancedBipartiteSubtype`), and
   `Papers.arxiv_2606_26761.polyTimeManyOneReducible_independentSet_balancedBipartiteForest`.
2. **Unconditional $\mathrm{NP}$-completeness & forbidden induced subgraphs**:
   `Papers.arxiv_2606_26761.isNPHard_balancedBipartiteForestLanguage`,
   `Papers.arxiv_2606_26761.isNPComplete_balancedBipartiteForestLanguage`,
   `Papers.arxiv_2606_26761.isNPComplete_balancedBipartiteSubtypeForestLanguage`,
   `Papers.arxiv_2606_26761.inP_balancedBipartiteForestLanguage_iff_pEqNP`, and the Section 5
   impossibility of finite forbidden-induced-subgraph characterizations of $f(B) = n + 1$ under
   `¬ Computability.PEqNP`
   (`Papers.arxiv_2606_26761.pEqNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one`,
   `Papers.arxiv_2606_26761.eq_inP_inNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one`,
   `Papers.arxiv_2606_26761.not_exists_forbiddenInducedSubgraphs_forestNum_eq_add_one`).

## Main declarations

- **Normalized reduction correctness & total Karp reduction**:
  `Papers.arxiv_2606_26761.normalizedMisToBalancedBipartite_mem_iff`,
  `Papers.arxiv_2606_26761.computableInPolyTime_normalizedMisToBalancedBipartite`,
  `Papers.arxiv_2606_26761.misToBalancedBipartite`,
  `Papers.arxiv_2606_26761.misToBalancedBipartite_def`,
  `Papers.arxiv_2606_26761.isBalancedBipartiteFinGraph_misToBalancedBipartite`,
  `Papers.arxiv_2606_26761.pos_numVertices_misToBalancedBipartite`,
  `Papers.arxiv_2606_26761.misToBalancedBipartite_mem_iff`,
  `Papers.arxiv_2606_26761.computableInPolyTime_misToBalancedBipartite`,
  `Papers.arxiv_2606_26761.polyTimeManyOneReducible_independentSet_balancedBipartiteForest`,
  `Papers.arxiv_2606_26761.misToBalancedBipartiteSubtype`,
  `Papers.arxiv_2606_26761.misToBalancedBipartiteSubtype_def`,
  `Papers.arxiv_2606_26761.misToBalancedBipartiteSubtype_mem_iff`,
  `Papers.arxiv_2606_26761.computableInPolyTime_misToBalancedBipartiteSubtype`,
  `Papers.arxiv_2606_26761.polyTimeManyOneReducible_independentSet_balancedBipartiteSubtype`.
- **$\mathrm{NP}$-completeness & forbidden induced subgraph impossibility**:
  `Papers.arxiv_2606_26761.polyTimeManyOneReducible_threeSAT_balancedBipartiteForest`,
  `Papers.arxiv_2606_26761.isNPHard_balancedBipartiteForestLanguage`,
  `Papers.arxiv_2606_26761.isNPComplete_balancedBipartiteForestLanguage`,
  `Papers.arxiv_2606_26761.polyTimeManyOneReducible_threeSAT_balancedBipartiteSubtypeForest`,
  `Papers.arxiv_2606_26761.isNPHard_balancedBipartiteSubtypeForestLanguage`,
  `Papers.arxiv_2606_26761.isNPComplete_balancedBipartiteSubtypeForestLanguage`,
  `Papers.arxiv_2606_26761.inP_balancedBipartiteForestLanguage_iff_eq`,
  `Papers.arxiv_2606_26761.inP_balancedBipartiteForestLanguage_iff_pEqNP`,
  `Papers.arxiv_2606_26761.inP_balancedBipartiteSubtypeForestLanguage_iff_pEqNP`,
  `Papers.arxiv_2606_26761.pEqNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one`,
  `Papers.arxiv_2606_26761.eq_inP_inNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one`,
  `Papers.arxiv_2606_26761.not_exists_forbiddenInducedSubgraphs_forestNum_eq_add_one`.
- **Concrete non-vacuity witnesses**:
  `Papers.arxiv_2606_26761.misToBalancedBipartite_yesWitness_mem`,
  `Papers.arxiv_2606_26761.misToBalancedBipartite_noWitness_not_mem`,
  `Papers.arxiv_2606_26761.forestNum_misToBalancedBipartite_noWitness`,
  `Papers.arxiv_2606_26761.exists_mem_and_not_mem_balancedBipartiteForestLanguage`.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2606.26761v1`):
- Section 3, second theorem (lines 186--227):
  `Papers.arxiv_2606_26761.normalizedMisToBalancedBipartite_mem_iff`,
  `Papers.arxiv_2606_26761.misToBalancedBipartite`,
  `Papers.arxiv_2606_26761.isNPComplete_balancedBipartiteForestLanguage`, and
  `Papers.arxiv_2606_26761.isNPComplete_balancedBipartiteSubtypeForestLanguage`.
- Section 5, Conclusions (lines 240--242):
  `Papers.arxiv_2606_26761.pEqNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one`,
  `Papers.arxiv_2606_26761.eq_inP_inNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one`, and
  `Papers.arxiv_2606_26761.not_exists_forbiddenInducedSubgraphs_forestNum_eq_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_26761

open Computability

/-! ### Section 1: Exact Soundness and Completeness of the Normalized Reduction -/

private lemma mul_add_lt_mul {a b e M : ℕ} (ha : a < e) (hb : b < M) : a * M + b < M * e := by
  calc a * M + b < a * M + M := Nat.add_lt_add_left hb _
    _ = (a + 1) * M := (Nat.succ_mul a M).symm
    _ ≤ e * M := Nat.mul_le_mul_right M ha
    _ = M * e := Nat.mul_comm e M

private lemma mul_add_inj {a₁ b₁ a₂ b₂ M : ℕ} (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (h : a₁ * M + b₁ = a₂ * M + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hM : 0 < M := by omega
  have ha : a₁ = a₂ := by
    have hdiv : (b₁ + a₁ * M) / M = (b₂ + a₂ * M) / M :=
      congrArg (· / M) (by omega : b₁ + a₁ * M = b₂ + a₂ * M)
    rwa [Nat.add_mul_div_right _ _ hM, Nat.add_mul_div_right _ _ hM,
      Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂, zero_add, zero_add] at hdiv
  exact ⟨ha, by subst ha; omega⟩

private lemma misHalf_bounds {I : IndependentSetInstance}
    (hv : 3 ≤ I.1.1) (he : 1 ≤ upperEdgeCount I.1) (hK : 3 ≤ I.2) :
    9 ≤ misMult I ∧ 2 * I.1.1 + 1 < misMult I ∧
      I.1.1 < misHalf I ∧ misMult I * upperEdgeCount I.1 < misHalf I := by
  have hM9 : 9 ≤ misMult I := by rw [misMult_def]; nlinarith
  have hM2v : 2 * I.1.1 + 1 < misMult I := by rw [misMult_def]; nlinarith
  have hvMe : I.1.1 < misMult I * upperEdgeCount I.1 :=
    calc I.1.1 < misMult I * 1 := by omega
      _ ≤ misMult I * upperEdgeCount I.1 := Nat.mul_le_mul_left _ he
  have hdef := misHalf_def I
  exact ⟨hM9, hM2v, by omega, by omega⟩

private noncomputable def bipEmbV {I : IndependentSetInstance} (hvn : I.1.1 ≤ misHalf I) :
    Fin I.1.1 ↪ Fin (normalizedMisToBalancedBipartite I).1 :=
  ⟨fun u ↦ ⟨u.1, by rw [numVertices_bip]; have := u.2; omega⟩,
   fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

private noncomputable def bipEmbE {I : IndependentSetInstance}
    (hMen : misMult I * upperEdgeCount I.1 ≤ misHalf I) :
    (Fin (upperEdgeCount I.1) × Fin (misMult I)) ↪ Fin (normalizedMisToBalancedBipartite I).1 :=
  ⟨fun p ↦ ⟨misHalf I + (p.1.1 * misMult I + p.2.1), by
      rw [numVertices_bip]; have := mul_add_lt_mul p.1.2 p.2.2; omega⟩,
   fun p₁ p₂ h ↦ by
     have hsum : p₁.1.1 * misMult I + p₁.2.1 = p₂.1.1 * misMult I + p₂.2.1 := by
       have := Fin.mk.inj h; omega
     obtain ⟨h1, h2⟩ := mul_add_inj p₁.2.2 p₂.2.2 hsum
     exact Prod.ext (Fin.ext h1) (Fin.ext h2)⟩

private lemma val_bipEmbV {I : IndependentSetInstance} (hvn : I.1.1 ≤ misHalf I)
    (u : Fin I.1.1) : (bipEmbV hvn u).1 = u.1 := rfl

private lemma val_bipEmbE {I : IndependentSetInstance}
    (hMen : misMult I * upperEdgeCount I.1 ≤ misHalf I)
    (p : Fin (upperEdgeCount I.1) × Fin (misMult I)) :
    (bipEmbE hMen p).1 = misHalf I + (p.1.1 * misMult I + p.2.1) := rfl

private lemma bip_adj_D1 {I : IndependentSetInstance}
    {d₁ w₂ : Fin (normalizedMisToBalancedBipartite I).1}
    (hd1 : I.1.1 ≤ d₁.1) (hd2 : d₁.1 < misHalf I) (hw : misHalf I ≤ w₂.1) :
    (normalizedMisToBalancedBipartite I).2.Adj d₁ w₂ :=
  (normalizedMisToBalancedBipartite_adj_iff I d₁ w₂).mpr (Or.inl ⟨hd2, hw, Or.inl hd1⟩)

private lemma bip_adj_D2 {I : IndependentSetInstance}
    {z₁ d₂ : Fin (normalizedMisToBalancedBipartite I).1}
    (hz : z₁.1 < misHalf I) (hd : misHalf I + misMult I * upperEdgeCount I.1 ≤ d₂.1) :
    (normalizedMisToBalancedBipartite I).2.Adj z₁ d₂ :=
  (normalizedMisToBalancedBipartite_adj_iff I z₁ d₂).mpr
    (Or.inl ⟨hz, by omega, Or.inr (Or.inl (by rw [misMult_def] at hd; omega))⟩)

private lemma bip_adj_VE_iff {I : IndependentSetInstance} [DecidableRel I.1.2.Adj]
    (hvn : I.1.1 ≤ misHalf I) (hMen : misMult I * upperEdgeCount I.1 ≤ misHalf I)
    (u : Fin I.1.1) (p : Fin (upperEdgeCount I.1) × Fin (misMult I)) :
    (normalizedMisToBalancedBipartite I).2.Adj (bipEmbV hvn u) (bipEmbE hMen p) ↔
      u ∈ ((upperEdgeEquiv I.1 p.1).1 : Sym2 (Fin I.1.1)) := by
  rw [normalizedMisToBalancedBipartite_adj_iff]
  have hu_lt_v : (bipEmbV hvn u).1 < I.1.1 := u.2
  have hu_lt_n : (bipEmbV hvn u).1 < misHalf I := lt_of_lt_of_le hu_lt_v hvn
  have hp_ge_n : misHalf I ≤ (bipEmbE hMen p).1 := by rw [val_bipEmbE]; omega
  have hp_sub_lt : (bipEmbE hMen p).1 - misHalf I < (I.1.1 * I.1.1) * upperEdgeCount I.1 := by
    rw [val_bipEmbE]
    have hlt := mul_add_lt_mul p.1.2 p.2.2
    change misHalf I + (p.1.1 * misMult I + p.2.1) - misHalf I < misMult I * upperEdgeCount I.1
    omega
  have hp_div : ((bipEmbE hMen p).1 - misHalf I) / (I.1.1 * I.1.1) = p.1.1 := by
    rw [val_bipEmbE]
    have hMpos : 0 < misMult I := by have := p.2.2; omega
    have hsub : misHalf I + (p.1.1 * misMult I + p.2.1) - misHalf I =
        p.2.1 + p.1.1 * misMult I := by omega
    rw [hsub]
    change (p.2.1 + p.1.1 * misMult I) / misMult I = p.1.1
    rw [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt p.2.2, zero_add]
  constructor
  · rintro (⟨_, _, hv_le | hMe_le | hend⟩ | ⟨h2, _, _⟩)
    · omega
    · omega
    · rw [hp_div] at hend; exact (isEndpointOfEdgeIdx_eq_true_iff I.1 p.1 u).mp hend
    · omega
  · intro hmem
    refine Or.inl ⟨hu_lt_n, hp_ge_n, Or.inr (Or.inr ?_)⟩
    rw [hp_div]; exact (isEndpointOfEdgeIdx_eq_true_iff I.1 p.1 u).mpr hmem

private lemma card_filter_mem_sym2_le_two {V : Type*} [Fintype V] [DecidableEq V] (e₀ : Sym2 V) :
    ((Finset.univ : Finset V).filter fun u ↦ u ∈ e₀).card ≤ 2 := by
  induction e₀ using Sym2.ind with
  | _ a b =>
    have hsub : ((Finset.univ : Finset V).filter fun u ↦ u ∈ s(a, b)) ⊆ ({a, b} : Finset V) :=
      fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hu; simp [hu]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le a {b})

private lemma card_prod_filter_compl_le {e M : ℕ} (FE : Finset (Fin e × Fin M))
    (S : Finset (Fin e)) {b : ℕ} (hS : ∀ idx ∈ S, (FE.filter fun p ↦ p.1 = idx).card ≤ b) :
    FE.card + M * S.card ≤ b * S.card + M * e := by
  have hsum : FE.card = ∑ idx ∈ (Finset.univ : Finset (Fin e)),
      (FE.filter fun p ↦ p.1 = idx).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun p _ ↦ Finset.mem_univ p.1)
  have hfib_le_M : ∀ idx : Fin e, (FE.filter fun p ↦ p.1 = idx).card ≤ M := fun idx ↦ by
    have hinj : Set.InjOn Prod.snd (FE.filter fun p ↦ p.1 = idx : Set (Fin e × Fin M)) :=
      fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
    exact (Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
      (by simp)
  rw [hsum, ← Finset.sum_add_sum_compl S]
  have h1 : ∑ idx ∈ S, (FE.filter fun p ↦ p.1 = idx).card ≤ b * S.card :=
    (Finset.sum_le_sum hS).trans_eq (by simp [Nat.mul_comm])
  have h2 : ∑ idx ∈ Sᶜ, (FE.filter fun p ↦ p.1 = idx).card ≤ M * (Sᶜ).card :=
    (Finset.sum_le_sum fun idx _ ↦ hfib_le_M idx).trans_eq (by simp [Nat.mul_comm])
  have hcompl : (Sᶜ).card + S.card = e := by simp
  calc (∑ idx ∈ S, (FE.filter fun p ↦ p.1 = idx).card +
          ∑ idx ∈ Sᶜ, (FE.filter fun p ↦ p.1 = idx).card) + M * S.card
      ≤ b * S.card + (M * (Sᶜ).card + M * S.card) := by omega
    _ = b * S.card + M * ((Sᶜ).card + S.card) := by rw [Nat.mul_add]
    _ = b * S.card + M * e := by rw [hcompl]

private lemma normalizedMis_forward {I : IndependentSetInstance}
    (hv : 3 ≤ I.1.1) (he : 1 ≤ upperEdgeCount I.1) (hK : 3 ≤ I.2)
    (hmem : I ∈ independentSetLanguage) :
    normalizedMisToBalancedBipartite I ∈ balancedBipartiteForestLanguage := by
  classical
  obtain ⟨_, _, hv_lt_n, hMe_lt_n⟩ := misHalf_bounds hv he hK
  obtain ⟨S, hS⟩ := mem_independentSetLanguage_iff.mp hmem
  rw [mem_balancedBipartiteForestLanguage_iff]
  refine ⟨isBalancedBipartiteFinGraph_normalizedMisToBalancedBipartite I, ?_⟩
  have hBdiv : (normalizedMisToBalancedBipartite I).1 / 2 = misHalf I := by
    rw [numVertices_bip]; omega
  rw [hBdiv, le_forestNum_iff]
  let d₂ : Fin (normalizedMisToBalancedBipartite I).1 :=
    ⟨misHalf I + misMult I * upperEdgeCount I.1, by rw [numVertices_bip]; omega⟩
  let SV := S.map (bipEmbV hv_lt_n.le)
  let SE := (Finset.univ : Finset (Fin (upperEdgeCount I.1) × Fin (misMult I))).map
    (bipEmbE hMe_lt_n.le)
  have hdisj_SV_d2 : Disjoint SV {d₂} := Finset.disjoint_singleton_right.mpr fun h ↦ by
    obtain ⟨u, _, hu_eq⟩ := Finset.mem_map.mp h
    have hval := Fin.mk.inj hu_eq; have := u.2; omega
  have hdisj_SV_SE : Disjoint SV SE := Finset.disjoint_left.mpr fun _ hz₁ hz₂ ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz₁
    obtain ⟨p, _, hp_eq⟩ := Finset.mem_map.mp hz₂
    have hval := Fin.mk.inj hp_eq; have := u.2; omega
  have hdisj_d2_SE : Disjoint ({d₂} : Finset _) SE := Finset.disjoint_singleton_left.mpr fun h ↦ by
    obtain ⟨p, _, hp_eq⟩ := Finset.mem_map.mp h
    have hval := Fin.mk.inj hp_eq; have := mul_add_lt_mul p.1.2 p.2.2; omega
  let F := (SV ∪ {d₂}) ∪ SE
  have hF_card : F.card = misHalf I + 2 := by
    dsimp only [F]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_SV_SE, hdisj_d2_SE⟩),
      Finset.card_union_of_disjoint hdisj_SV_d2, Finset.card_map, Finset.card_singleton,
      Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      hS.card_eq]
    have hnh := misHalf_def I
    have hcomm : upperEdgeCount I.1 * misMult I = misMult I * upperEdgeCount I.1 :=
      Nat.mul_comm _ _
    omega
  refine ⟨F, isInducedForest_iff.mpr ?_, hF_card.ge⟩
  let height : ↥(F : Set (Fin (normalizedMisToBalancedBipartite I).1)) → ℕ := fun z ↦
    if z.1 = d₂ then 0 else if z.1.1 < misHalf I then 1 else 2
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq height fun z a b hza hzb hfa hfb ↦ ?_
  by_cases hzd : z.1 = d₂
  · dsimp only [height] at hfa hfb; simp only [hzd, ↓reduceIte, Nat.le_zero] at hfa hfb
    have had : a.1 = d₂ := by split_ifs at hfa with h1; exact h1
    have hbd : b.1 = d₂ := by split_ifs at hfb with h1; exact h1
    exact Subtype.ext (had.trans hbd.symm)
  · by_cases hzn : z.1.1 < misHalf I
    · have hz_ht : height z = 1 := by simp only [height, hzd, hzn, ↓reduceIte]
      rw [hz_ht] at hfa hfb
      have h_must_d2 : ∀ w : ↥(F : Set (Fin (normalizedMisToBalancedBipartite I).1)),
          (normalizedMisToBalancedBipartite I).2.Adj z.1 w.1 → height w ≤ 1 → w.1 = d₂ := by
        intro w hzw hw_le
        have hw_ge : misHalf I ≤ w.1.1 := by
          rcases (normalizedMisToBalancedBipartite_adj_iff I z.1 w.1).mp hzw with
            ⟨_, h2, _⟩ | ⟨h1, _, _⟩
          · exact h2
          · omega
        dsimp only [height] at hw_le
        split_ifs at hw_le with hwd <;> [exact hwd; omega; omega]
      exact Subtype.ext ((h_must_d2 a hza hfa).trans (h_must_d2 b hzb hfb).symm)
    · have hzF : z.1 ∈ F := z.2
      have hzSE : z.1 ∈ SE := by
        simp only [F, Finset.mem_union, Finset.mem_singleton] at hzF
        rcases hzF with (hzSV | hzeq) | hzSE
        · obtain ⟨u, _, hzu⟩ := Finset.mem_map.mp hzSV
          exact (hzn (by rw [← hzu, val_bipEmbV]; exact lt_trans u.2 hv_lt_n)).elim
        · exact (hzd hzeq).elim
        · exact hzSE
      obtain ⟨p, _, hz_eq⟩ := Finset.mem_map.mp hzSE
      have h_in_SV : ∀ w : ↥(F : Set (Fin (normalizedMisToBalancedBipartite I).1)),
          (normalizedMisToBalancedBipartite I).2.Adj z.1 w.1 →
          ∃ u ∈ S, w.1 = bipEmbV hv_lt_n.le u ∧
            u ∈ ((upperEdgeEquiv I.1 p.1).1 : Sym2 (Fin I.1.1)) := fun w hzw ↦ by
        have hw_lt : w.1.1 < misHalf I := by
          rcases (normalizedMisToBalancedBipartite_adj_iff I z.1 w.1).mp hzw with
            ⟨h1, _, _⟩ | ⟨h1, _, _⟩
          · omega
          · exact h1
        have hwF : w.1 ∈ F := w.2
        have hwSV : w.1 ∈ SV := by
          simp only [F, Finset.mem_union, Finset.mem_singleton] at hwF
          rcases hwF with (hwSV | hweq) | hwSE
          · exact hwSV
          · rw [hweq] at hw_lt; dsimp [d₂] at hw_lt; omega
          · obtain ⟨q, _, hq_eq⟩ := Finset.mem_map.mp hwSE
            have hval : misHalf I + (q.1.1 * misMult I + q.2.1) = w.1.1 := congrArg Fin.val hq_eq
            omega
        obtain ⟨u, huS, hwu_eq⟩ := Finset.mem_map.mp hwSV
        refine ⟨u, huS, hwu_eq.symm, (bip_adj_VE_iff hv_lt_n.le hMe_lt_n.le u p).mp ?_⟩
        rw [hz_eq, hwu_eq]; exact hzw.symm
      obtain ⟨u₁, hu₁S, ha_eq, hu₁_mem⟩ := h_in_SV a hza
      obtain ⟨u₂, hu₂S, hb_eq, hu₂_mem⟩ := h_in_SV b hzb
      have hu_eq : u₁ = u₂ := by
        by_contra hne
        rcases heq_e : upperEdgeEquiv I.1 p.1 with ⟨e₀, he₀⟩
        rw [heq_e] at hu₁_mem hu₂_mem
        induction e₀ using Sym2.ind with
        | _ x₀ y₀ =>
          have hx₀y₀ : I.1.2.Adj x₀ y₀ := I.1.2.mem_edgeFinset.mp he₀
          simp only [Sym2.mem_iff] at hu₁_mem hu₂_mem
          rcases hu₁_mem with rfl | rfl <;> rcases hu₂_mem with rfl | rfl
          · exact hne rfl
          · exact hS.isIndepSet hu₁S hu₂S hne hx₀y₀
          · exact hS.isIndepSet hu₁S hu₂S hne hx₀y₀.symm
          · exact hne rfl
      exact Subtype.ext (ha_eq.trans ((congrArg (bipEmbV hv_lt_n.le) hu_eq).trans hb_eq.symm))

private lemma card_half_filter_le (I : IndependentSetInstance)
    (F : Finset (Fin (normalizedMisToBalancedBipartite I).1)) :
    (F.filter fun z ↦ z.1 < misHalf I).card ≤ misHalf I ∧
      (F.filter fun z ↦ ¬ z.1 < misHalf I).card ≤ misHalf I := by
  have hB1 : (normalizedMisToBalancedBipartite I).1 = 2 * misHalf I := numVertices_bip I
  let fL : Fin (misHalf I) ↪ Fin (normalizedMisToBalancedBipartite I).1 :=
    ⟨fun i ↦ ⟨i.1, by rw [hB1]; omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  set U₁ := (Finset.univ : Finset (Fin (normalizedMisToBalancedBipartite I).1)).filter
    fun z ↦ z.1 < misHalf I
  set U₂ := (Finset.univ : Finset (Fin (normalizedMisToBalancedBipartite I).1)).filter
    fun z ↦ ¬ z.1 < misHalf I
  have hsum : U₁.card + U₂.card = 2 * misHalf I := by
    have h := Finset.card_filter_add_card_filter_not (fun z ↦ z.1 < misHalf I)
      (s := (Finset.univ : Finset (Fin (normalizedMisToBalancedBipartite I).1)))
    rwa [Finset.card_univ, Fintype.card_fin, hB1] at h
  have hle₁ : (F.filter fun z ↦ z.1 < misHalf I).card ≤ U₁.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ F))
  have hle₂ : (F.filter fun z ↦ ¬ z.1 < misHalf I).card ≤ U₂.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ F))
  have hU₁_eq : U₁ = Finset.univ.map fL := Finset.ext fun z ↦
    ⟨fun hz ↦ Finset.mem_map.mpr ⟨⟨z.1, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _,
      Fin.ext rfl⟩, fun hz ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
  have hU₁ : U₁.card = misHalf I := by
    rw [hU₁_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact ⟨hle₁.trans_eq hU₁, by omega⟩

private lemma inducedForest_partition_cards {I : IndependentSetInstance}
    (hv_lt_n : I.1.1 < misHalf I) (hMe_lt_n : misMult I * upperEdgeCount I.1 < misHalf I)
    (F : Finset (Fin (normalizedMisToBalancedBipartite I).1)) :
    (F.filter fun z ↦ z.1 < misHalf I).card =
      (Finset.univ.filter fun u ↦ bipEmbV hv_lt_n.le u ∈ F).card +
        (F.filter fun z ↦ I.1.1 ≤ z.1 ∧ z.1 < misHalf I).card ∧
    (F.filter fun z ↦ ¬ z.1 < misHalf I).card =
      (Finset.univ.filter fun p ↦ bipEmbE hMe_lt_n.le p ∈ F).card +
        (F.filter fun z ↦ misHalf I + misMult I * upperEdgeCount I.1 ≤ z.1).card := by
  classical
  let F₁ := F.filter fun z ↦ z.1 < misHalf I
  let F₂ := F.filter fun z ↦ ¬ z.1 < misHalf I
  have h1 : F₁.card =
      (Finset.univ.filter fun u ↦ bipEmbV hv_lt_n.le u ∈ F).card +
        (F.filter fun z ↦ I.1.1 ≤ z.1 ∧ z.1 < misHalf I).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun z ↦ z.1 < I.1.1) (s := F₁)]
    have hL : (F₁.filter fun z ↦ z.1 < I.1.1) =
        (Finset.univ.filter fun u ↦ bipEmbV hv_lt_n.le u ∈ F).map (bipEmbV hv_lt_n.le) := by
      ext z; simp only [F₁, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hzF, _⟩, hzv⟩ ↦ ⟨⟨z.1, hzv⟩, hzF, Fin.ext rfl⟩,
        fun ⟨u, huF, hzu⟩ ↦ by subst hzu; exact ⟨⟨huF, lt_trans u.2 hv_lt_n⟩, u.2⟩⟩
    have hR : (F₁.filter fun z ↦ ¬ z.1 < I.1.1) =
        F.filter fun z ↦ I.1.1 ≤ z.1 ∧ z.1 < misHalf I := by
      ext z; simp only [F₁, Finset.mem_filter]
      exact ⟨fun ⟨⟨hzF, h1⟩, h2⟩ ↦ ⟨hzF, by omega, h1⟩,
        fun ⟨hzF, h1, h2⟩ ↦ ⟨⟨hzF, h2⟩, by omega⟩⟩
    rw [hL, hR, Finset.card_map]
  have h2 : F₂.card =
      (Finset.univ.filter fun p ↦ bipEmbE hMe_lt_n.le p ∈ F).card +
        (F.filter fun z ↦ misHalf I + misMult I * upperEdgeCount I.1 ≤ z.1).card := by
    rw [← Finset.card_filter_add_card_filter_not
      (fun z ↦ z.1 < misHalf I + misMult I * upperEdgeCount I.1) (s := F₂)]
    have hL : (F₂.filter fun z ↦ z.1 < misHalf I + misMult I * upperEdgeCount I.1) =
        (Finset.univ.filter fun p ↦ bipEmbE hMe_lt_n.le p ∈ F).map (bipEmbE hMe_lt_n.le) := by
      ext z; simp only [F₂, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hzF, hzn⟩, hzlt⟩
        have hge : misHalf I ≤ z.1 := by omega
        let y := z.1 - misHalf I
        have hy_lt : y < misMult I * upperEdgeCount I.1 := by omega
        have hMpos : 0 < misMult I := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hy_lt
        let idx : Fin (upperEdgeCount I.1) := ⟨y / misMult I, Nat.div_lt_of_lt_mul hy_lt⟩
        let c : Fin (misMult I) := ⟨y % misMult I, Nat.mod_lt y hMpos⟩
        have hemb : bipEmbE hMe_lt_n.le (idx, c) = z := Fin.ext (by
          rw [val_bipEmbE]; dsimp only [idx, c]
          have hdm := Nat.div_add_mod y (misMult I); rw [Nat.mul_comm] at hdm; omega)
        exact ⟨(idx, c), hemb ▸ hzF, hemb⟩
      · rintro ⟨p, hpF, rfl⟩
        have := mul_add_lt_mul p.1.2 p.2.2; have := val_bipEmbE hMe_lt_n.le p
        exact ⟨⟨hpF, by omega⟩, by omega⟩
    have hR : (F₂.filter fun z ↦ ¬ z.1 < misHalf I + misMult I * upperEdgeCount I.1) =
        F.filter fun z ↦ misHalf I + misMult I * upperEdgeCount I.1 ≤ z.1 := by
      ext z; simp only [F₂, Finset.mem_filter]
      exact ⟨fun ⟨⟨hzF, _⟩, h⟩ ↦ ⟨hzF, by omega⟩, fun ⟨hzF, h⟩ ↦ ⟨⟨hzF, by omega⟩, by omega⟩⟩
    rw [hL, hR, Finset.card_map]
  exact ⟨h1, h2⟩

private lemma normalizedMis_backward_fd1_zero {I : IndependentSetInstance}
    (hM_gt_2v : 2 * I.1.1 + 1 < misMult I)
    (hv_lt_n : I.1.1 < misHalf I) (hMe_lt_n : misMult I * upperEdgeCount I.1 < misHalf I)
    (hindep_bound : ∀ T : Finset (Fin I.1.1),
      I.1.2.IsIndepSet (T : Set (Fin I.1.1)) → T.card ≤ I.2 - 1)
    {F : Finset (Fin (normalizedMisToBalancedBipartite I).1)}
    (hF : IsInducedForest (normalizedMisToBalancedBipartite I).2 (F : Set _))
    (hFD2_le : (F.filter fun z ↦ misHalf I + misMult I * upperEdgeCount I.1 ≤ z.1).card ≤ 1) :
    (Finset.univ.filter fun u ↦ bipEmbV hv_lt_n.le u ∈ F).card +
      (Finset.univ.filter fun p ↦ bipEmbE hMe_lt_n.le p ∈ F).card +
      (F.filter fun z ↦ misHalf I + misMult I * upperEdgeCount I.1 ≤ z.1).card ≤ misHalf I + 1 := by
  classical
  have hnh := misHalf_def I
  set FV : Finset (Fin I.1.1) := Finset.univ.filter fun u ↦ bipEmbV hv_lt_n.le u ∈ F
  set FE : Finset (Fin (upperEdgeCount I.1) × Fin (misMult I)) :=
    Finset.univ.filter fun p ↦ bipEmbE hMe_lt_n.le p ∈ F
  set FD2 := F.filter fun z ↦ misHalf I + misMult I * upperEdgeCount I.1 ≤ z.1
  have hFE_le_Me : FE.card ≤ misMult I * upperEdgeCount I.1 :=
    (Finset.card_le_univ FE).trans_eq (by simp [Nat.mul_comm])
  have hFV_le_v : FV.card ≤ I.1.1 := (Finset.card_le_univ FV).trans_eq (Fintype.card_fin I.1.1)
  by_cases hind : I.1.2.IsIndepSet (FV : Set (Fin I.1.1))
  · have := hindep_bound FV hind; omega
  · rw [SimpleGraph.IsIndepSet, Set.Pairwise] at hind; push Not at hind
    obtain ⟨u₁, hu₁_coe, u₂, hu₂_coe, hne_u, hadj_u⟩ := hind
    have hu₁F := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁_coe)).2
    have hu₂F := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂_coe)).2
    let idx₀ := (upperEdgeEquiv I.1).symm ⟨s(u₁, u₂), I.1.2.mem_edgeFinset.mpr hadj_u⟩
    have hidx₀_eq : (upperEdgeEquiv I.1 idx₀).1 = s(u₁, u₂) :=
      congrArg Subtype.val ((upperEdgeEquiv I.1).apply_symm_apply _)
    have hadj_u12 : ∀ p : Fin (upperEdgeCount I.1) × Fin (misMult I), p.1 = idx₀ →
        (normalizedMisToBalancedBipartite I).2.Adj
          (bipEmbV hv_lt_n.le u₁) (bipEmbE hMe_lt_n.le p) ∧
        (normalizedMisToBalancedBipartite I).2.Adj
          (bipEmbV hv_lt_n.le u₂) (bipEmbE hMe_lt_n.le p) :=
      fun p hp ↦ ⟨(bip_adj_VE_iff hv_lt_n.le hMe_lt_n.le u₁ p).mpr (by rw [hp, hidx₀_eq]; simp),
        (bip_adj_VE_iff hv_lt_n.le hMe_lt_n.le u₂ p).mpr (by rw [hp, hidx₀_eq]; simp)⟩
    by_cases hFD2_one : FD2.card = 1
    · obtain ⟨d₂, hd₂_eq⟩ := Finset.card_eq_one.mp hFD2_one
      obtain ⟨hd₂F, hd₂m⟩ := Finset.mem_filter.mp (hd₂_eq.symm ▸ Finset.mem_singleton_self d₂)
      have hFE_add : FE.card + misMult I ≤ misMult I * upperEdgeCount I.1 := by
        simpa using card_prod_filter_compl_le FE {idx₀} (b := 0) fun idx hidx ↦ by
          obtain rfl := Finset.mem_singleton.mp hidx
          refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr
            (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_))
          obtain ⟨hpFE, hp_fst⟩ := Finset.mem_filter.mp hp
          have hne_pd2 : bipEmbE hMe_lt_n.le p ≠ d₂ := fun h ↦ by
            have hv_eq : misHalf I + (p.1.1 * misMult I + p.2.1) = d₂.1 := congrArg Fin.val h
            have := mul_add_lt_mul p.1.2 p.2.2; omega
          exact IsInducedForest.not_four_cycle hF hu₁F hu₂F (Finset.mem_filter.mp hpFE).2 hd₂F
            ((bipEmbV hv_lt_n.le).injective.ne hne_u) hne_pd2 (hadj_u12 p hp_fst).1
            (bip_adj_D2 (lt_trans u₁.2 hv_lt_n) hd₂m) (hadj_u12 p hp_fst).2
            (bip_adj_D2 (lt_trans u₂.2 hv_lt_n) hd₂m)
      omega
    · have hFE_add : FE.card + misMult I ≤ 1 + misMult I * upperEdgeCount I.1 := by
        simpa using card_prod_filter_compl_le FE {idx₀} (b := 1) fun idx hidx ↦ by
          obtain rfl := Finset.mem_singleton.mp hidx
          refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
          by_contra hp_ne
          obtain ⟨hp₁FE, hp₁_fst⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hp₂FE, hp₂_fst⟩ := Finset.mem_filter.mp hp₂
          exact IsInducedForest.not_four_cycle hF hu₁F hu₂F
            (Finset.mem_filter.mp hp₁FE).2 (Finset.mem_filter.mp hp₂FE).2
            ((bipEmbV hv_lt_n.le).injective.ne hne_u) ((bipEmbE hMe_lt_n.le).injective.ne hp_ne)
            (hadj_u12 p₁ hp₁_fst).1 (hadj_u12 p₂ hp₂_fst).1
            (hadj_u12 p₁ hp₁_fst).2 (hadj_u12 p₂ hp₂_fst).2
      omega

private lemma normalizedMis_backward_small_dummies {I : IndependentSetInstance}
    (hnoIso : I.1.2.HasNoIsolatedVertices)
    (hM_ge : 9 ≤ misMult I) (hM_gt_2v : 2 * I.1.1 + 1 < misMult I)
    (hv_lt_n : I.1.1 < misHalf I) (hMe_lt_n : misMult I * upperEdgeCount I.1 < misHalf I)
    (hindep_bound : ∀ T : Finset (Fin I.1.1),
      I.1.2.IsIndepSet (T : Set (Fin I.1.1)) → T.card ≤ I.2 - 1)
    {F : Finset (Fin (normalizedMisToBalancedBipartite I).1)}
    (hF : IsInducedForest (normalizedMisToBalancedBipartite I).2 (F : Set _))
    (hFD1_le : (F.filter fun z ↦ I.1.1 ≤ z.1 ∧ z.1 < misHalf I).card ≤ 1)
    (hFD2_le : (F.filter fun z ↦ misHalf I + misMult I * upperEdgeCount I.1 ≤ z.1).card ≤ 1) :
    (Finset.univ.filter fun u ↦ bipEmbV hv_lt_n.le u ∈ F).card +
      (F.filter fun z ↦ I.1.1 ≤ z.1 ∧ z.1 < misHalf I).card +
      (Finset.univ.filter fun p ↦ bipEmbE hMe_lt_n.le p ∈ F).card +
      (F.filter fun z ↦ misHalf I + misMult I * upperEdgeCount I.1 ≤ z.1).card ≤ misHalf I + 1 := by
  classical
  have hnh := misHalf_def I
  set FV : Finset (Fin I.1.1) := Finset.univ.filter fun u ↦ bipEmbV hv_lt_n.le u ∈ F
  set FD1 := F.filter fun z ↦ I.1.1 ≤ z.1 ∧ z.1 < misHalf I
  set FE : Finset (Fin (upperEdgeCount I.1) × Fin (misMult I)) :=
    Finset.univ.filter fun p ↦ bipEmbE hMe_lt_n.le p ∈ F
  set FD2 := F.filter fun z ↦ misHalf I + misMult I * upperEdgeCount I.1 ≤ z.1
  by_cases hFD1_one : FD1.card = 1
  · have hFE_le_Me : FE.card ≤ misMult I * upperEdgeCount I.1 :=
      (Finset.card_le_univ FE).trans_eq (by simp [Nat.mul_comm])
    have hFV_le_v : FV.card ≤ I.1.1 := (Finset.card_le_univ FV).trans_eq (Fintype.card_fin I.1.1)
    let incEdges : Finset (Fin (upperEdgeCount I.1)) :=
      Finset.univ.filter fun idx ↦ ∃ u ∈ FV, u ∈ ((upperEdgeEquiv I.1 idx).1 : Sym2 (Fin I.1.1))
    have hexists_inc : ∀ u : Fin I.1.1, ∃ idx : Fin (upperEdgeCount I.1),
        u ∈ ((upperEdgeEquiv I.1 idx).1 : Sym2 (Fin I.1.1)) := fun u ↦ by
      obtain ⟨w, hadj⟩ := SimpleGraph.hasNoIsolatedVertices_iff.mp hnoIso u
      let idx := (upperEdgeEquiv I.1).symm ⟨s(u, w), I.1.2.mem_edgeFinset.mpr hadj⟩
      exact ⟨idx, by
        have h := congrArg Subtype.val ((upperEdgeEquiv I.1).apply_symm_apply
          ⟨s(u, w), I.1.2.mem_edgeFinset.mpr hadj⟩)
        dsimp at h; rw [h]; simp⟩
    have hFV_le_2inc : FV.card ≤ 2 * incEdges.card := by
      have hsub : FV ⊆ incEdges.biUnion (fun idx ↦
          Finset.univ.filter fun u ↦ u ∈ ((upperEdgeEquiv I.1 idx).1 : Sym2 (Fin I.1.1))) :=
        fun u hu ↦ let ⟨idx, hmem⟩ := hexists_inc u; Finset.mem_biUnion.mpr
          ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hmem⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun idx _ ↦
          card_filter_mem_sym2_le_two (upperEdgeEquiv I.1 idx).1).trans_eq
          (by simp [Nat.mul_comm])))
    obtain ⟨d₁, hd₁_eq⟩ := Finset.card_eq_one.mp hFD1_one
    obtain ⟨hd₁F, hd₁v, hd₁n⟩ := Finset.mem_filter.mp (hd₁_eq.symm ▸ Finset.mem_singleton_self d₁)
    by_cases hFD2_one : FD2.card = 1
    · obtain ⟨d₂, hd₂_eq⟩ := Finset.card_eq_one.mp hFD2_one
      obtain ⟨hd₂F, hd₂m⟩ := Finset.mem_filter.mp (hd₂_eq.symm ▸ Finset.mem_singleton_self d₂)
      have hFE_add : FE.card + misMult I * incEdges.card ≤ misMult I * upperEdgeCount I.1 := by
        simpa using card_prod_filter_compl_le FE incEdges (b := 0) fun idx hidx ↦ by
          obtain ⟨_, u, huFV, hu_mem⟩ := Finset.mem_filter.mp hidx
          refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr
            (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_))
          obtain ⟨hpFE, rfl⟩ := Finset.mem_filter.mp hp
          have hne_ud1 : bipEmbV hv_lt_n.le u ≠ d₁ := fun h ↦ by
            have hv_eq : u.1 = d₁.1 := congrArg Fin.val h; have := u.2; omega
          have hne_pd2 : bipEmbE hMe_lt_n.le p ≠ d₂ := fun h ↦ by
            have hv_eq : misHalf I + (p.1.1 * misMult I + p.2.1) = d₂.1 := congrArg Fin.val h
            have := mul_add_lt_mul p.1.2 p.2.2; omega
          exact IsInducedForest.not_four_cycle hF (Finset.mem_filter.mp huFV).2 hd₁F
            (Finset.mem_filter.mp hpFE).2 hd₂F hne_ud1 hne_pd2
            ((bip_adj_VE_iff hv_lt_n.le hMe_lt_n.le u p).mpr hu_mem)
            (bip_adj_D2 (lt_trans u.2 hv_lt_n) hd₂m)
            (bip_adj_D1 hd₁v hd₁n (by rw [val_bipEmbE]; omega))
            (bip_adj_D1 hd₁v hd₁n (by omega))
      have h9k := Nat.mul_le_mul hM_ge hFV_le_2inc
      have hmul2 : misMult I * (2 * incEdges.card) = 2 * (misMult I * incEdges.card) := by ring
      omega
    · have hFD2_zero : FD2.card = 0 := by omega
      by_cases hk0 : FV.card = 0
      · omega
      · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hk0)
        obtain ⟨idx₀, hidx₀⟩ := hexists_inc u₀
        have hinc_pos : 1 ≤ incEdges.card := Finset.card_pos.mpr
          ⟨idx₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hu₀, hidx₀⟩⟩
        have hdeg_le_one : ∀ u ∈ FV,
            (FE.filter fun p ↦ (normalizedMisToBalancedBipartite I).2.Adj
              (bipEmbV hv_lt_n.le u) (bipEmbE hMe_lt_n.le p)).card ≤ 1 := fun u huFV ↦ by
          have hne_ud1 : bipEmbV hv_lt_n.le u ≠ d₁ := fun h ↦ by
            have hv_eq : u.1 = d₁.1 := congrArg Fin.val h; have := u.2; omega
          refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
          by_contra hp_ne
          obtain ⟨hp₁FE, hadj₁⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hp₂FE, hadj₂⟩ := Finset.mem_filter.mp hp₂
          exact IsInducedForest.not_four_cycle hF (Finset.mem_filter.mp huFV).2 hd₁F
            (Finset.mem_filter.mp hp₁FE).2 (Finset.mem_filter.mp hp₂FE).2
            hne_ud1 ((bipEmbE hMe_lt_n.le).injective.ne hp_ne) hadj₁ hadj₂
            (bip_adj_D1 hd₁v hd₁n (by rw [val_bipEmbE]; omega))
            (bip_adj_D1 hd₁v hd₁n (by rw [val_bipEmbE]; omega))
        let FE_inc := FE.filter fun p ↦ p.1 ∈ incEdges
        let FE_noninc := FE.filter fun p ↦ p.1 ∉ incEdges
        have hFE_part : FE.card = FE_inc.card + FE_noninc.card :=
          (Finset.card_filter_add_card_filter_not (fun p ↦ p.1 ∈ incEdges) (s := FE)).symm
        have hFE_inc_le : FE_inc.card ≤ FV.card := by
          have hsub : FE_inc ⊆ FV.biUnion (fun u ↦ FE.filter fun p ↦
              (normalizedMisToBalancedBipartite I).2.Adj
                (bipEmbV hv_lt_n.le u) (bipEmbE hMe_lt_n.le p)) := fun p hp ↦ by
            obtain ⟨hpFE, hp_inc⟩ := Finset.mem_filter.mp hp
            obtain ⟨_, u, huFV, hu_mem⟩ := Finset.mem_filter.mp hp_inc
            exact Finset.mem_biUnion.mpr ⟨u, huFV, Finset.mem_filter.mpr
              ⟨hpFE, (bip_adj_VE_iff hv_lt_n.le hMe_lt_n.le u p).mpr hu_mem⟩⟩
          exact (Finset.card_le_card hsub).trans
            (Finset.card_biUnion_le.trans ((Finset.sum_le_sum hdeg_le_one).trans_eq (by simp)))
        have h0 : FE_noninc.card + misMult I * incEdges.card ≤ misMult I * upperEdgeCount I.1 := by
          simpa using card_prod_filter_compl_le FE_noninc incEdges (b := 0) fun idx hidx ↦ by
            refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr
              (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_))
            obtain ⟨hp_ninc, rfl⟩ := Finset.mem_filter.mp hp
            exact (Finset.mem_filter.mp hp_ninc).2 hidx
        have hM_le : misMult I * 1 ≤ misMult I * incEdges.card := Nat.mul_le_mul_left _ hinc_pos
        omega
  · have hFD1_zero : FD1.card = 0 := by omega
    have hz := normalizedMis_backward_fd1_zero hM_gt_2v hv_lt_n hMe_lt_n hindep_bound hF hFD2_le
    change FV.card + FE.card + FD2.card ≤ misHalf I + 1 at hz
    omega

private lemma normalizedMis_backward {I : IndependentSetInstance}
    (hnoIso : I.1.2.HasNoIsolatedVertices)
    (hv : 3 ≤ I.1.1) (he : 1 ≤ upperEdgeCount I.1) (hK : 3 ≤ I.2)
    (hnot_indep : I ∉ independentSetLanguage) :
    normalizedMisToBalancedBipartite I ∉ balancedBipartiteForestLanguage := by
  classical
  obtain ⟨hM_ge, hM_gt_2v, hv_lt_n, hMe_lt_n⟩ := misHalf_bounds hv he hK
  rw [mem_balancedBipartiteForestLanguage_iff, not_and]
  intro _
  have hBdiv : (normalizedMisToBalancedBipartite I).1 / 2 = misHalf I := by
    rw [numVertices_bip]; omega
  rw [hBdiv, not_le, Nat.lt_succ_iff, forestNum_le_iff]
  have hindep_bound : ∀ T : Finset (Fin I.1.1),
      I.1.2.IsIndepSet (T : Set (Fin I.1.1)) → T.card ≤ I.2 - 1 := fun T hT ↦ by
    by_contra hlt
    exact hnot_indep ((mem_independentSetLanguage_iff_exists_isIndepSet_le I).mpr ⟨T, hT, by omega⟩)
  intro F hF
  have hF_split12 :=
    (Finset.card_filter_add_card_filter_not (fun z ↦ z.1 < misHalf I) (s := F)).symm
  obtain ⟨hF1_le_n, hF2_le_n⟩ := card_half_filter_le I F
  obtain ⟨hF1_eq, hF2_eq⟩ := inducedForest_partition_cards hv_lt_n hMe_lt_n F
  have hsmall_imp := normalizedMis_backward_small_dummies hnoIso hM_ge hM_gt_2v hv_lt_n hMe_lt_n
    hindep_bound hF
  set F₁ := F.filter fun z ↦ z.1 < misHalf I
  set F₂ := F.filter fun z ↦ ¬ z.1 < misHalf I
  set FV : Finset (Fin I.1.1) := Finset.univ.filter fun u ↦ bipEmbV hv_lt_n.le u ∈ F
  set FD1 := F.filter fun z ↦ I.1.1 ≤ z.1 ∧ z.1 < misHalf I
  set FE : Finset (Fin (upperEdgeCount I.1) × Fin (misMult I)) :=
    Finset.univ.filter fun p ↦ bipEmbE hMe_lt_n.le p ∈ F
  set FD2 := F.filter fun z ↦ misHalf I + misMult I * upperEdgeCount I.1 ≤ z.1
  by_cases hFD1_ge2 : 2 ≤ FD1.card
  · have hF2_le_1 : F₂.card ≤ 1 := by
      by_contra hgt1
      obtain ⟨d₁, hd₁, d₁', hd₁', hd_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < FD1.card)
      obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < F₂.card)
      obtain ⟨hd₁F, hd₁v, hd₁n⟩ := Finset.mem_filter.mp hd₁
      obtain ⟨hd₁'F, hd₁'v, hd₁'n⟩ := Finset.mem_filter.mp hd₁'
      obtain ⟨hy₁F, hy₁n⟩ := Finset.mem_filter.mp hy₁
      obtain ⟨hy₂F, hy₂n⟩ := Finset.mem_filter.mp hy₂
      exact IsInducedForest.not_four_cycle hF hd₁F hd₁'F hy₁F hy₂F hd_ne hy_ne
        (bip_adj_D1 hd₁v hd₁n (by omega)) (bip_adj_D1 hd₁v hd₁n (by omega))
        (bip_adj_D1 hd₁'v hd₁'n (by omega)) (bip_adj_D1 hd₁'v hd₁'n (by omega))
    omega
  · by_cases hFD2_ge2 : 2 ≤ FD2.card
    · have hF1_le_1 : F₁.card ≤ 1 := by
        by_contra hgt1
        obtain ⟨z₁, hz₁, z₂, hz₂, hz_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < F₁.card)
        obtain ⟨d₂, hd₂, d₂', hd₂', hd_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < FD2.card)
        obtain ⟨hz₁F, hz₁n⟩ := Finset.mem_filter.mp hz₁
        obtain ⟨hz₂F, hz₂n⟩ := Finset.mem_filter.mp hz₂
        obtain ⟨hd₂F, hd₂m⟩ := Finset.mem_filter.mp hd₂
        obtain ⟨hd₂'F, hd₂'m⟩ := Finset.mem_filter.mp hd₂'
        exact IsInducedForest.not_four_cycle hF hz₁F hz₂F hd₂F hd₂'F hz_ne hd_ne
          (bip_adj_D2 hz₁n hd₂m) (bip_adj_D2 hz₁n hd₂'m)
          (bip_adj_D2 hz₂n hd₂m) (bip_adj_D2 hz₂n hd₂'m)
      omega
    · have := hsmall_imp (by omega) (by omega); omega

/-- Exact soundness and completeness of the balanced-bipartite reduction gadget on normalized
Independent Set instances (`G.HasNoIsolatedVertices`, `3 ≤ v`, `1 ≤ e`, `3 ≤ K`). -/
theorem normalizedMisToBalancedBipartite_mem_iff {I : IndependentSetInstance}
    (hnoIso : I.1.2.HasNoIsolatedVertices)
    (hv : 3 ≤ I.1.1) (he : 1 ≤ upperEdgeCount I.1) (hK : 3 ≤ I.2) :
    normalizedMisToBalancedBipartite I ∈ balancedBipartiteForestLanguage ↔
      I ∈ independentSetLanguage :=
  ⟨fun h ↦ by by_contra hni; exact normalizedMis_backward hnoIso hv he hK hni h,
    normalizedMis_forward hv he hK⟩

/-! ### Section 2: Polynomial-Time Computability and Total Karp Reduction -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
end LocalCombinators

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private noncomputable def bipAdjBit (I : IndependentSetInstance) (z₁ z₂ : ℕ) : Bool :=
  let v := I.1.1; let M := v * v; let e := upperEdgeCount I.1; let n := M * e + I.2 - 1
  (decide (z₁ < n) && decide (n ≤ z₂) &&
    (decide (v ≤ z₁) || decide (M * e ≤ z₂ - n) || isEndpointOfEdgeIdx I.1 ((z₂ - n) / M) z₁)) ||
  (decide (z₂ < n) && decide (n ≤ z₁) &&
    (decide (v ≤ z₂) || decide (M * e ≤ z₁ - n) || isEndpointOfEdgeIdx I.1 ((z₁ - n) / M) z₂))

private lemma bipAdjBit_eq (I : IndependentSetInstance)
    (z₁ z₂ : Fin (normalizedMisToBalancedBipartite I).1) :
    (let _ := Classical.decRel (normalizedMisToBalancedBipartite I).2.Adj
     decide ((normalizedMisToBalancedBipartite I).2.Adj z₁ z₂)) = bipAdjBit I z₁.1 z₂.1 := by
  let _ := Classical.decRel (normalizedMisToBalancedBipartite I).2.Adj
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, normalizedMisToBalancedBipartite_adj_iff]
  simp only [bipAdjBit, bipCrossAdj_def, misHalf_def, misMult_def, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc, or_assoc]

/-- `normalizedMisToBalancedBipartite` is computable in deterministic polynomial time from
`encodeIndependentSet` to `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_normalizedMisToBalancedBipartite :
    ComputableInPolyTime encodeIndependentSet SimpleGraph.encodeFinGraph
      normalizedMisToBalancedBipartite := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hv0 : ComputableInPolyTime encodeIndependentSet unaryUnit (fun I ↦ I.1.1) :=
    computableInPolyTime_numVertices_independentSet
  have hM0 := pmul hv0 hv0
  have he0 := computableInPolyTime_graph_independentSet.comp computableInPolyTime_upperEdgeCount
  have hn0 := psub (padd (pmul hM0 he0) computableInPolyTime_target_independentSet) (pconst 1)
  have h2n0 := pmul (pconst 2) hn0
  have h2n1 : ComputableInPolyTime enc1 unaryUnit _ := pfst.comp h2n0
  have hI : ComputableInPolyTime enc2 encodeIndependentSet (fun q ↦ q.1.1) := pfst.comp pfst
  have hG := hI.comp computableInPolyTime_graph_independentSet
  have hv := hI.comp hv0
  have hM := pmul hv hv
  have hMe := pmul hM (hI.comp he0)
  have hn := hI.comp hn0
  have hz1 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hz2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
  have hend12 :=
    (hG.prodMk ((pdiv (psub hz2 hn) hM).prodMk hz1)).comp computableInPolyTime_isEndpointOfEdgeIdx
  have hend21 :=
    (hG.prodMk ((pdiv (psub hz1 hn) hM).prodMk hz2)).comp computableInPolyTime_isEndpointOfEdgeIdx
  have hdir12 := ((plt hz1 hn).and (ple hn hz2)).and
    (((ple hv hz1).or (ple hMe (psub hz2 hn))).or hend12)
  have hdir21 := ((plt hz2 hn).and (ple hn hz1)).and
    (((ple hv hz2).or (ple hMe (psub hz1 hn))).or hend21)
  have hedge : ComputableInPolyTime enc2 encodeBool (fun q ↦ bipAdjBit q.1.1 q.1.2 q.2) :=
    hdir12.or hdir21
  refine (h2n0.build_flatMap_bool (h2n1.build_bool_list hedge)).of_encode_eq fun I ↦ ?_
  rw [SimpleGraph.encodeFinGraph_def]
  refine flatMap_finRange_eq_range (normalizedMisToBalancedBipartite I).1 _ _ fun z₁ ↦ ?_
  exact map_finRange_eq_range (normalizedMisToBalancedBipartite I).1 _ _ fun z₂ ↦
    bipAdjBit_eq I z₁ z₂

/-- Total polynomial-time Karp reduction from `independentSetLanguage` to
`balancedBipartiteForestLanguage`, composing `normalizeIndependentSet` with
`normalizedMisToBalancedBipartite`. -/
noncomputable def misToBalancedBipartite (I : IndependentSetInstance) : SimpleGraph.FinGraph :=
  normalizedMisToBalancedBipartite (normalizeIndependentSet I)

lemma misToBalancedBipartite_def (I : IndependentSetInstance) :
    misToBalancedBipartite I = normalizedMisToBalancedBipartite (normalizeIndependentSet I) := rfl

/-- `misToBalancedBipartite I` is balanced bipartite for every `I : IndependentSetInstance`. -/
theorem isBalancedBipartiteFinGraph_misToBalancedBipartite (I : IndependentSetInstance) :
    IsBalancedBipartiteFinGraph (misToBalancedBipartite I) :=
  isBalancedBipartiteFinGraph_normalizedMisToBalancedBipartite (normalizeIndependentSet I)

/-- `misToBalancedBipartite I` always has strictly positive vertex count (`22 ≤ |V(B)|`). -/
theorem pos_numVertices_misToBalancedBipartite (I : IndependentSetInstance) :
    0 < (misToBalancedBipartite I).1 := by
  rw [misToBalancedBipartite_def, normalizedMisToBalancedBipartite_numVertices]
  have hv := three_le_numVertices_normalizeIndependentSet I
  have he : 1 ≤ upperEdgeCount (normalizeIndependentSet I).1 := by
    rw [upperEdgeCount_eq_card_edgeFinset]; exact one_le_card_edgeFinset_normalizeIndependentSet I
  have hK := three_le_target_normalizeIndependentSet I
  have hMe : 9 ≤ ((normalizeIndependentSet I).1.1 * (normalizeIndependentSet I).1.1) *
      upperEdgeCount (normalizeIndependentSet I).1 :=
    calc 9 ≤ (normalizeIndependentSet I).1.1 * (normalizeIndependentSet I).1.1 * 1 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ he
  omega

/-- Exact language equivalence of the total reduction `misToBalancedBipartite`:
`misToBalancedBipartite I ∈ balancedBipartiteForestLanguage ↔ I ∈ independentSetLanguage`. -/
theorem misToBalancedBipartite_mem_iff (I : IndependentSetInstance) :
    misToBalancedBipartite I ∈ balancedBipartiteForestLanguage ↔ I ∈ independentSetLanguage := by
  rw [misToBalancedBipartite_def,
    normalizedMisToBalancedBipartite_mem_iff (hasNoIsolatedVertices_normalizeIndependentSet I)
      (three_le_numVertices_normalizeIndependentSet I)
      (by rw [upperEdgeCount_eq_card_edgeFinset]
          exact one_le_card_edgeFinset_normalizeIndependentSet I)
      (three_le_target_normalizeIndependentSet I),
    normalizeIndependentSet_mem_iff]

/-- `misToBalancedBipartite` is computable in deterministic polynomial time from
`encodeIndependentSet` to `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_misToBalancedBipartite :
    ComputableInPolyTime encodeIndependentSet SimpleGraph.encodeFinGraph misToBalancedBipartite :=
  computableInPolyTime_normalizeIndependentSet.comp
    computableInPolyTime_normalizedMisToBalancedBipartite

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`balancedBipartiteForestLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_balancedBipartiteForest :
    PolyTimeManyOneReducible encodeIndependentSet SimpleGraph.encodeFinGraph
      independentSetLanguage balancedBipartiteForestLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨misToBalancedBipartite, computableInPolyTime_misToBalancedBipartite,
      fun I ↦ (misToBalancedBipartite_mem_iff I).symm⟩

/-- Balanced-bipartite subtype lift of `misToBalancedBipartite` landing directly in
`BalancedBipartiteFinGraph`. -/
noncomputable def misToBalancedBipartiteSubtype (I : IndependentSetInstance) :
    BalancedBipartiteFinGraph :=
  ⟨misToBalancedBipartite I, isBalancedBipartiteFinGraph_misToBalancedBipartite I⟩

lemma misToBalancedBipartiteSubtype_def (I : IndependentSetInstance) :
    misToBalancedBipartiteSubtype I =
      ⟨misToBalancedBipartite I, isBalancedBipartiteFinGraph_misToBalancedBipartite I⟩ := rfl

/-- Exact language equivalence for `misToBalancedBipartiteSubtype`:
`misToBalancedBipartiteSubtype I ∈ balancedBipartiteSubtypeForestLanguage ↔
  I ∈ independentSetLanguage`. -/
theorem misToBalancedBipartiteSubtype_mem_iff (I : IndependentSetInstance) :
    misToBalancedBipartiteSubtype I ∈ balancedBipartiteSubtypeForestLanguage ↔
      I ∈ independentSetLanguage := by
  rw [mem_balancedBipartiteSubtypeForestLanguage_iff, ← misToBalancedBipartite_mem_iff,
    mem_balancedBipartiteForestLanguage_iff]
  exact ⟨fun h ↦ ⟨isBalancedBipartiteFinGraph_misToBalancedBipartite I, h⟩, And.right⟩

/-- `misToBalancedBipartiteSubtype` is computable in deterministic polynomial time from
`encodeIndependentSet` to `encodeBalancedBipartiteFinGraph`. -/
theorem computableInPolyTime_misToBalancedBipartiteSubtype :
    ComputableInPolyTime encodeIndependentSet encodeBalancedBipartiteFinGraph
      misToBalancedBipartiteSubtype := by
  rcases computableInPolyTime_iff.mp computableInPolyTime_misToBalancedBipartite with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ M.outputsFun I }⟩

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`balancedBipartiteSubtypeForestLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_balancedBipartiteSubtype :
    PolyTimeManyOneReducible encodeIndependentSet encodeBalancedBipartiteFinGraph
      independentSetLanguage balancedBipartiteSubtypeForestLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨misToBalancedBipartiteSubtype, computableInPolyTime_misToBalancedBipartiteSubtype,
      fun I ↦ (misToBalancedBipartiteSubtype_mem_iff I).symm⟩

/-! ### Section 3: Unconditional $\mathrm{NP}$-Completeness and Forbidden Induced Subgraphs -/

/-- Polynomial-time many-one reduction from canonical 3-SAT (`threeSATLanguage`) to
`balancedBipartiteForestLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_balancedBipartiteForest :
    PolyTimeManyOneReducible encodeThreeSAT SimpleGraph.encodeFinGraph
      threeSATLanguage balancedBipartiteForestLanguage :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    polyTimeManyOneReducible_independentSet_balancedBipartiteForest

/-- Deciding whether a balanced bipartite graph on $2n$ vertices satisfies $f(B) \ge n + 2$ is
unconditionally $\mathrm{NP}$-hard under `SimpleGraph.encodeFinGraph`. -/
theorem isNPHard_balancedBipartiteForestLanguage :
    IsNPHard SimpleGraph.encodeFinGraph balancedBipartiteForestLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_balancedBipartiteForest

/-- Deciding whether a balanced bipartite graph on $2n$ vertices satisfies $f(B) \ge n + 2$ is
unconditionally $\mathrm{NP}$-complete under `SimpleGraph.encodeFinGraph`. -/
theorem isNPComplete_balancedBipartiteForestLanguage :
    IsNPComplete SimpleGraph.encodeFinGraph balancedBipartiteForestLanguage :=
  IsNPComplete.of_threeSAT_reducible inNP_balancedBipartiteForestLanguage
    polyTimeManyOneReducible_threeSAT_balancedBipartiteForest

/-- Polynomial-time many-one reduction from canonical 3-SAT (`threeSATLanguage`) to
`balancedBipartiteSubtypeForestLanguage` on `BalancedBipartiteFinGraph`. -/
theorem polyTimeManyOneReducible_threeSAT_balancedBipartiteSubtypeForest :
    PolyTimeManyOneReducible encodeThreeSAT encodeBalancedBipartiteFinGraph
      threeSATLanguage balancedBipartiteSubtypeForestLanguage :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    polyTimeManyOneReducible_independentSet_balancedBipartiteSubtype

/-- Deciding $f(B) \ge n + 2$ over `BalancedBipartiteFinGraph` is unconditionally
$\mathrm{NP}$-hard under `encodeBalancedBipartiteFinGraph`. -/
theorem isNPHard_balancedBipartiteSubtypeForestLanguage :
    IsNPHard encodeBalancedBipartiteFinGraph balancedBipartiteSubtypeForestLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_balancedBipartiteSubtypeForest

/-- Deciding $f(B) \ge n + 2$ over `BalancedBipartiteFinGraph` is unconditionally
$\mathrm{NP}$-complete under `encodeBalancedBipartiteFinGraph`. -/
theorem isNPComplete_balancedBipartiteSubtypeForestLanguage :
    IsNPComplete encodeBalancedBipartiteFinGraph balancedBipartiteSubtypeForestLanguage :=
  IsNPComplete.of_threeSAT_reducible inNP_balancedBipartiteSubtypeForestLanguage
    polyTimeManyOneReducible_threeSAT_balancedBipartiteSubtypeForest

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `balancedBipartiteForestLanguage` over
`SimpleGraph.FinGraph`: `balancedBipartiteForestLanguage` belongs to
`InP SimpleGraph.encodeFinGraph` if and only if `InP SimpleGraph.encodeFinGraph` and
`InNP SimpleGraph.encodeFinGraph` coincide. -/
theorem inP_balancedBipartiteForestLanguage_iff_eq :
    InP SimpleGraph.encodeFinGraph balancedBipartiteForestLanguage ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  isNPComplete_balancedBipartiteForestLanguage.inP_iff_eq

def PEqNP : Prop :=
  ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InNP ea L → InP ea L

private lemma pEqNP_iff :
    PEqNP ↔
      ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InNP ea L → InP ea L :=
  Iff.rfl

private lemma pEqNP_iff_inP_of_inNP_of_threeSAT_reducible {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} {L : Set β} (hNP : InNP eb L)
    (hred : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage L) :
    PEqNP ↔ InP eb L := by
  refine ⟨fun h ↦ h eb L hNP, fun hL α αΓ _ ea S hS ↦ ?_⟩
  exact InP.of_manyOneReducible ((polyTimeManyOneReducible_of_inNP_threeSAT hS).trans hred) hL

/-- Canonical `PEqNP` collapse equivalence for `balancedBipartiteForestLanguage`:
`InP SimpleGraph.encodeFinGraph balancedBipartiteForestLanguage ↔ PEqNP`. -/
theorem inP_balancedBipartiteForestLanguage_iff_pEqNP :
    InP SimpleGraph.encodeFinGraph balancedBipartiteForestLanguage ↔ PEqNP :=
  (pEqNP_iff_inP_of_inNP_of_threeSAT_reducible inNP_balancedBipartiteForestLanguage
    polyTimeManyOneReducible_threeSAT_balancedBipartiteForest).symm

/-- Canonical `PEqNP` collapse equivalence for `balancedBipartiteSubtypeForestLanguage`:
`InP encodeBalancedBipartiteFinGraph balancedBipartiteSubtypeForestLanguage ↔ PEqNP`. -/
theorem inP_balancedBipartiteSubtypeForestLanguage_iff_pEqNP :
    InP encodeBalancedBipartiteFinGraph balancedBipartiteSubtypeForestLanguage ↔ PEqNP :=
  (pEqNP_iff_inP_of_inNP_of_threeSAT_reducible inNP_balancedBipartiteSubtypeForestLanguage
    polyTimeManyOneReducible_threeSAT_balancedBipartiteSubtypeForest).symm

/-- If there exists a finite list `ℋ : List SimpleGraph.FinGraph` of forbidden induced subgraphs
characterizing the nonempty balanced bipartite graphs `B` on $2n$ vertices that satisfy
$f(B) = n + 1$, then `PEqNP` ($\mathrm{P} = \mathrm{NP}$) holds. -/
theorem pEqNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one
    (h : ∃ ℋ : List SimpleGraph.FinGraph,
      ∀ B : SimpleGraph.FinGraph, IsBalancedBipartiteFinGraph B → 0 < B.1 →
        (forestNum B.2 = B.1 / 2 + 1 ↔ ∀ H ∈ ℋ, IsEmpty (H.2 ↪g B.2))) :
    PEqNP := by
  obtain ⟨ℋ, hℋ⟩ := h
  have hforb_inP := inP_forbiddenInducedSubgraphs computableInPolyTime_misToBalancedBipartite ℋ
  have hcompl_eq :
      {I : IndependentSetInstance | ∀ H ∈ ℋ, IsEmpty (H.2 ↪g (misToBalancedBipartite I).2)}ᶜ =
        independentSetLanguage := Set.ext fun I ↦ by
    have hbal := isBalancedBipartiteFinGraph_misToBalancedBipartite I
    have hpos := pos_numVertices_misToBalancedBipartite I
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    rw [← not_iff_not.mpr (hℋ _ hbal hpos),
      IsBalancedBipartiteFinGraph.forestNum_eq_div_two_add_one_iff hbal hpos, not_not,
      ← misToBalancedBipartite_mem_iff I, mem_balancedBipartiteForestLanguage_iff]
    exact ⟨fun hge ↦ ⟨hbal, hge⟩, fun ⟨_, hge⟩ ↦ hge⟩
  have hmis_inP : InP encodeIndependentSet independentSetLanguage := hcompl_eq ▸ hforb_inP.compl
  rw [pEqNP_iff]
  intro α αΓ _ ea L hNP
  exact InP.of_manyOneReducible ((polyTimeManyOneReducible_of_inNP_threeSAT hNP).trans
    polyTimeManyOneReducible_threeSAT_independentSet) hmis_inP

/-- If there exists a finite list `ℋ : List SimpleGraph.FinGraph` of forbidden induced subgraphs
characterizing the nonempty balanced bipartite graphs `B` on $2n$ vertices that satisfy
$f(B) = n + 1$, then `InP SimpleGraph.encodeFinGraph` and `InNP SimpleGraph.encodeFinGraph`
coincide. -/
theorem eq_inP_inNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one
    (h : ∃ ℋ : List SimpleGraph.FinGraph,
      ∀ B : SimpleGraph.FinGraph, IsBalancedBipartiteFinGraph B → 0 < B.1 →
        (forestNum B.2 = B.1 / 2 + 1 ↔ ∀ H ∈ ℋ, IsEmpty (H.2 ↪g B.2))) :
    {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
      {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  inP_balancedBipartiteForestLanguage_iff_eq.mp
    (inP_balancedBipartiteForestLanguage_iff_pEqNP.mpr
      (pEqNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one h))

/-- Under `¬ PEqNP` ($\mathrm{P} \ne \mathrm{NP}$), no finite list
`ℋ : List SimpleGraph.FinGraph` of forbidden induced subgraphs can characterize the nonempty
balanced bipartite graphs `B` on $2n$ vertices satisfying $f(B) = n + 1$. -/
theorem not_exists_forbiddenInducedSubgraphs_forestNum_eq_add_one (hPNeNP : ¬ PEqNP) :
    ¬ ∃ ℋ : List SimpleGraph.FinGraph,
      ∀ B : SimpleGraph.FinGraph, IsBalancedBipartiteFinGraph B → 0 < B.1 →
        (forestNum B.2 = B.1 / 2 + 1 ↔ ∀ H ∈ ℋ, IsEmpty (H.2 ↪g B.2)) :=
  fun h ↦ hPNeNP (pEqNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one h)

/-! ### Section 4: Concrete Non-Vacuity Witnesses -/

/-- Concrete positive witness: `misToBalancedBipartite yesWitnessIndependentSet` belongs to
`balancedBipartiteForestLanguage`. -/
theorem misToBalancedBipartite_yesWitness_mem :
    misToBalancedBipartite yesWitnessIndependentSet ∈ balancedBipartiteForestLanguage :=
  (misToBalancedBipartite_mem_iff yesWitnessIndependentSet).mpr yesWitnessIndependentSet_mem

/-- Concrete negative witness: `misToBalancedBipartite noWitnessIndependentSet` does not belong to
`balancedBipartiteForestLanguage`. -/
theorem misToBalancedBipartite_noWitness_not_mem :
    misToBalancedBipartite noWitnessIndependentSet ∉ balancedBipartiteForestLanguage := fun h ↦
  noWitnessIndependentSet_not_mem ((misToBalancedBipartite_mem_iff noWitnessIndependentSet).mp h)

/-- `misToBalancedBipartite noWitnessIndependentSet` attains $f(B) = |V(B)| / 2 + 1$. -/
theorem forestNum_misToBalancedBipartite_noWitness :
    forestNum (misToBalancedBipartite noWitnessIndependentSet).2 =
      (misToBalancedBipartite noWitnessIndependentSet).1 / 2 + 1 :=
  (IsBalancedBipartiteFinGraph.forestNum_eq_div_two_add_one_iff
    (isBalancedBipartiteFinGraph_misToBalancedBipartite _)
    (pos_numVertices_misToBalancedBipartite _)).mpr fun hge ↦
      misToBalancedBipartite_noWitness_not_mem
        ⟨isBalancedBipartiteFinGraph_misToBalancedBipartite _, hge⟩

/-- Non-vacuity within balanced bipartite graphs: both positive and negative instances exist. -/
theorem exists_mem_and_not_mem_balancedBipartiteForestLanguage :
    ∃ B₁ B₂ : SimpleGraph.FinGraph,
      B₁ ∈ balancedBipartiteForestLanguage ∧ B₂ ∉ balancedBipartiteForestLanguage ∧
        IsBalancedBipartiteFinGraph B₁ ∧ IsBalancedBipartiteFinGraph B₂ :=
  ⟨_, _, misToBalancedBipartite_yesWitness_mem, misToBalancedBipartite_noWitness_not_mem,
    isBalancedBipartiteFinGraph_misToBalancedBipartite yesWitnessIndependentSet,
    isBalancedBipartiteFinGraph_misToBalancedBipartite noWitnessIndependentSet⟩

end Papers.arxiv_2606_26761
