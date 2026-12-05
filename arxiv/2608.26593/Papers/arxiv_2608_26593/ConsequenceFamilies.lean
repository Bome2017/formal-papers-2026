module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sena Das, Sagnik Sen, "On identifying
   codes on oriented graphs", arXiv:2608.26593 (v1), https://arxiv.org/abs/2608.26593v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
public import PaperLib.Computability.Complexity.PlanarGraph
public import Papers.arxiv_2608_26593.PartialTwoTreeNP

import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Blocks
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

/-!
# $\mathrm{NP}$-Completeness Consequences for Graph Families

This module formalizes the five $\mathrm{NP}$-completeness consequences stated in Section 1
(lines 217--219) of Soura Sena Das and Sagnik Sen, *"On identifying codes on oriented graphs"*
(`arXiv:2608.26593v1`), under standard Lean axioms: for $\mathcal{F}$ equal to

1. **bipartite graphs** (`bipartiteCodeIdCodeLanguage`),
2. **outerplanar graphs** (`outerplanarCodeIdCodeLanguage`),
3. **partial $2$-tree graphs** (`partialTwoTreeCodeIdCodeLanguage`),
4. **planar graphs** (`planarCodeIdCodeLanguage`), and
5. **graphs having maximum degree at most $\Delta$** for every $\Delta \ge 2$
   (`maxDegLeCodeIdCodeLanguage Δ`),

the $\mathcal{F}$-\textsc{Id-Code} decision problem (`fIdCodeLanguage`) belongs to $\mathrm{NP}$,
admits a polynomial-time many-one reduction from $\mathcal{B}_2$-\textsc{Id-Code} (and hence from
canonical 3-SAT), is $\mathrm{NP}$-hard and $\mathrm{NP}$-complete, and is non-vacuous.

## Main declarations

- **Code-subgraph family languages**:
  `bipartiteCodeIdCodeLanguage`, `outerplanarCodeIdCodeLanguage`,
  `partialTwoTreeCodeIdCodeLanguage`, `planarCodeIdCodeLanguage`,
  `maxDegLeCodeIdCodeLanguage`.
- **$\mathrm{NP}$ membership**:
  `bipartiteCodeIdCodeLanguage_inNP`, `outerplanarCodeIdCodeLanguage_inNP`,
  `partialTwoTreeCodeIdCodeLanguage_inNP`, `planarCodeIdCodeLanguage_inNP`,
  `maxDegLeCodeIdCodeLanguage_inNP`.
- **$\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and non-vacuity**:
  `bipartiteCodeIdCodeLanguage_isNPHard`, `bipartiteCodeIdCodeLanguage_isNPComplete`,
  `outerplanarCodeIdCodeLanguage_isNPHard`, `outerplanarCodeIdCodeLanguage_isNPComplete`,
  `partialTwoTreeCodeIdCodeLanguage_isNPHard`, `partialTwoTreeCodeIdCodeLanguage_isNPComplete`,
  `planarCodeIdCodeLanguage_isNPHard`, `planarCodeIdCodeLanguage_isNPComplete`,
  `maxDegLeCodeIdCodeLanguage_isNPHard`, `maxDegLeCodeIdCodeLanguage_isNPComplete`,
  and `exists_mem_and_not_mem_*` for all five families.

## Source correspondence

- `IsIDCode_v5__1_.tex`:
  - Section 1 (lines 217--219): $\mathrm{NP}$-completeness of $\mathcal{F}$-\textsc{Id-Code} for
    bipartite graphs, outerplanar graphs, partial $2$-trees, planar graphs, and graphs of maximum
    degree at most $\Delta$ ($\Delta \ge 2$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_26593

open Computability Finset Function

/-! ### Section 1: Isolated-Vertex Invariance for Outerplanarity, Planarity, and Degree Bounds -/

section SpanningInvariance

private theorem isTopologicallyPlanar_sum_bot_of_finite {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    (G.sum (⊥ : SimpleGraph W)).IsTopologicallyPlanar := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rcases isEmpty_or_nonempty V with hV | v₀
  · let isoW : (G.sum (⊥ : SimpleGraph W)) ≃g (⊥ : SimpleGraph W) :=
      { toEquiv := Equiv.emptySum V W
        map_rel_iff' := @fun x y ↦ by
          rcases x with x | x <;> rcases y with y | y
          · exact False.elim (IsEmpty.false x)
          · exact False.elim (IsEmpty.false x)
          · exact False.elim (IsEmpty.false y)
          · simp [SimpleGraph.sum] }
    rw [isoW.isTopologicallyPlanar_iff]
    let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    refine SimpleGraph.isTopologicallyPlanar_iff.mpr
      ⟨fun w ↦ ((eW w).1 : ℂ), fun {u v} hadj ↦ False.elim hadj,
        SimpleGraph.isPlanarDrawing_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro w₁ w₂ heq
      have hreal : ((eW w₁).1 : ℝ) = ((eW w₂).1 : ℝ) := Complex.ofReal_inj.mp heq
      exact eW.injective (Fin.ext (Nat.cast_injective hreal))
    · intro _ _ hadj; exact False.elim hadj
    · intro _ _ hadj; exact False.elim hadj
    · intro _ _ hadj _; exact False.elim hadj
    · intro _ _ _ _ hadj; exact False.elim hadj
  rcases v₀ with ⟨v₀⟩
  rcases SimpleGraph.isTopologicallyPlanar_iff.mp hG with ⟨ν, γ, hD⟩
  let fV : Finset V := Finset.univ
  have hbound : ∃ R : ℝ, 0 < R ∧
      (∀ v : V, ‖ν v‖ < R) ∧
      (∀ (u v : V) (h : G.Adj u v) (t : unitInterval), ‖γ h t‖ < R) := by
    let rv : ℝ := fV.sup' ⟨v₀, Finset.mem_univ _⟩ (fun v ↦ ‖ν v‖)
    by_cases hE : ∃ p : V × V, G.Adj p.1 p.2
    · let S_arcs : Finset ℝ :=
        (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).image fun p ↦
          if h : G.Adj p.1 p.2 then
            sSup (Set.range fun t : unitInterval ↦ ‖γ h t‖)
          else 0
      rcases hE with ⟨p₀, hp₀⟩
      have hSne : S_arcs.Nonempty :=
        ⟨if h : G.Adj p₀.1 p₀.2 then sSup (Set.range fun t : unitInterval ↦ ‖γ h t‖) else 0,
          Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩, rfl⟩⟩
      let re : ℝ := S_arcs.max' hSne
      refine ⟨max rv re + 1, by
        have h0 : 0 ≤ rv :=
          (norm_nonneg _).trans
            (Finset.le_sup' (fun v ↦ ‖ν v‖) (Finset.mem_univ v₀))
        have h1 : rv ≤ max rv re := le_max_left _ _
        linarith, fun v ↦ ?_, fun u v h t ↦ ?_⟩
      · have hv : ‖ν v‖ ≤ rv := Finset.le_sup' (fun x ↦ ‖ν x‖) (Finset.mem_univ v)
        linarith [le_max_left rv re]
      · have hcomp : IsCompact (Set.range fun s : unitInterval ↦ ‖γ h s‖) :=
          isCompact_range ((continuous_norm).comp (γ h).continuous)
        have hmem_rng : ‖γ h t‖ ∈ Set.range fun s : unitInterval ↦ ‖γ h s‖ := ⟨t, rfl⟩
        have hle_sup : ‖γ h t‖ ≤ sSup (Set.range fun s : unitInterval ↦ ‖γ h s‖) :=
          le_csSup hcomp.bddAbove hmem_rng
        have hmem_S : sSup (Set.range fun s : unitInterval ↦ ‖γ h s‖) ∈ S_arcs := by
          refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
          simp [h]
        have hle_re : sSup (Set.range fun s : unitInterval ↦ ‖γ h s‖) ≤ re :=
          Finset.le_max' S_arcs _ hmem_S
        linarith [le_max_right rv re]
    · push Not at hE
      refine ⟨rv + 1, by
        have h0 : 0 ≤ rv :=
          (norm_nonneg _).trans
            (Finset.le_sup' (fun v ↦ ‖ν v‖) (Finset.mem_univ v₀))
        linarith, fun v ↦ ?_, fun u v h _ ↦ (hE (u, v) h).elim⟩
      have hv : ‖ν v‖ ≤ rv := Finset.le_sup' (fun x ↦ ‖ν x‖) (Finset.mem_univ v)
      linarith
  rcases hbound with ⟨R, hR_pos, hνR, hγR⟩
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let ν' : V ⊕ W → ℂ := Sum.elim ν (fun w ↦ ((R + (eW w).1 : ℝ) : ℂ))
  have hν'_inj : Function.Injective ν' := by
    rintro (v₁ | w₁) (v₂ | w₂) heq
    · exact congrArg Sum.inl (hD.injective_vertex heq)
    · exfalso
      have hn1 := hνR v₁
      have hn2 : ‖ν' (Sum.inr w₂)‖ = R + (eW w₂).1 := by
        dsimp [ν']
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcast : (eW w₂).1 ≥ (0 : ℝ) := Nat.cast_nonneg _
      have heq_n : ‖ν v₁‖ = ‖ν' (Sum.inr w₂)‖ := congrArg norm heq
      linarith
    · exfalso
      have hn2 := hνR v₂
      have hn1 : ‖ν' (Sum.inr w₁)‖ = R + (eW w₁).1 := by
        dsimp [ν']
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcast : (eW w₁).1 ≥ (0 : ℝ) := Nat.cast_nonneg _
      have heq_n : ‖ν' (Sum.inr w₁)‖ = ‖ν v₂‖ := congrArg norm heq
      linarith
    · dsimp [ν'] at heq
      have hreal : R + ((eW w₁).1 : ℝ) = R + ((eW w₂).1 : ℝ) := Complex.ofReal_inj.mp heq
      have hnat : (eW w₁).1 = (eW w₂).1 := Nat.cast_injective (add_left_cancel hreal)
      exact congrArg Sum.inr (eW.injective (Fin.ext hnat))
  let γ' : ∀ ⦃x y : V ⊕ W⦄, (G.sum (⊥ : SimpleGraph W)).Adj x y → _root_.Path (ν' x) (ν' y) :=
    fun {x y} hadj ↦ match x, y with
      | Sum.inl u, Sum.inl v => γ hadj
      | Sum.inl _, Sum.inr _ => False.elim (by simp [SimpleGraph.sum] at hadj)
      | Sum.inr _, Sum.inl _ => False.elim (by simp [SimpleGraph.sum] at hadj)
      | Sum.inr _, Sum.inr _ => False.elim (by simp [SimpleGraph.sum] at hadj)
  refine SimpleGraph.isTopologicallyPlanar_iff.mpr ⟨ν', γ',
    SimpleGraph.isPlanarDrawing_iff.mpr ⟨hν'_inj, ?_, ?_, ?_, ?_⟩⟩
  · rintro (u | u) (v | v) hadj
    · exact hD.injective_arc hadj
    all_goals simp [SimpleGraph.sum] at hadj
  · rintro (u | u) (v | v) hadj
    · exact hD.range_symm hadj
    all_goals simp [SimpleGraph.sum] at hadj
  · rintro (u | u) (v | v) hadj (z | w)
    · exact hD.vertex_notMem_image_Ioo hadj z
    · rintro ⟨t, _, ht⟩
      have h1 := hγR u v hadj t
      have h2 : ‖ν' (Sum.inr w)‖ = R + (eW w).1 := by
        dsimp [ν']
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcast : (eW w).1 ≥ (0 : ℝ) := Nat.cast_nonneg _
      have heq_n : ‖γ hadj t‖ = ‖ν' (Sum.inr w)‖ := congrArg norm ht
      linarith
    all_goals simp [SimpleGraph.sum] at hadj
  · intro a b c d hadj hadj' hne
    rcases a with u | u <;> rcases b with v | v
    · rcases c with u' | u' <;> rcases d with v' | v'
      · exact hD.disjoint_image_Ioo hadj hadj' fun h ↦ hne (congrArg (Sym2.map Sum.inl) h)
      · simp [SimpleGraph.sum] at hadj'
      · simp [SimpleGraph.sum] at hadj'
      · simp [SimpleGraph.sum] at hadj'
    · simp [SimpleGraph.sum] at hadj
    · simp [SimpleGraph.sum] at hadj
    · simp [SimpleGraph.sum] at hadj

private noncomputable def codeSpanningGraphIsoSum (I : IdCodeInstance) :
    I.codeSpanningGraph ≃g
      I.codeSubgraph ⊕g (⊥ : SimpleGraph {u : Fin I.numVerts // u ∉ I.code}) := by
  classical
  let toFun : Fin I.numVerts → I.code ⊕ {u : Fin I.numVerts // u ∉ I.code} :=
    fun u ↦ if hu : u ∈ I.code then Sum.inl ⟨u, hu⟩ else Sum.inr ⟨u, hu⟩
  let invFun : I.code ⊕ {u : Fin I.numVerts // u ∉ I.code} → Fin I.numVerts :=
    Sum.elim Subtype.val Subtype.val
  exact
    { toEquiv :=
        { toFun := toFun
          invFun := invFun
          left_inv := fun u ↦ by
            dsimp only [toFun, invFun]
            by_cases hu : u ∈ I.code
            · rw [dite_eq_left hu]; rfl
            · rw [dite_eq_right hu]; rfl
          right_inv := by
            rintro (⟨u, hu⟩ | ⟨u, hu⟩)
            · dsimp only [toFun, invFun, Sum.elim_inl]; rw [dite_eq_left hu]
            · dsimp only [toFun, invFun, Sum.elim_inr]; rw [dite_eq_right hu] }
      map_rel_iff' := @fun x y ↦ by
        change (I.codeSubgraph ⊕g
            (⊥ : SimpleGraph {u : Fin I.numVerts // u ∉ I.code})).Adj (toFun x) (toFun y) ↔
          I.codeSpanningGraph.Adj x y
        dsimp only [toFun]
        by_cases hx : x ∈ I.code <;> by_cases hy : y ∈ I.code
        · rw [dite_eq_left hx, dite_eq_left hy]; simp [hx, hy]
        · rw [dite_eq_left hx, dite_eq_right hy]; simp [hx, hy]
        · rw [dite_eq_right hx, dite_eq_left hy]; simp [hx, hy]
        · rw [dite_eq_right hx, dite_eq_right hy]; simp [hx, hy] }

private lemma codeSpanningGraph_prop_iff_codeSpanningFinGraph (I : IdCodeInstance)
    (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) :
    P I.codeSpanningGraph ↔ P I.codeSpanningFinGraph.2 := by
  have hfst := IdCodeInstance.codeSpanningFinGraph_fst I
  have hsnd := IdCodeInstance.codeSpanningFinGraph_snd I
  rcases hfg : I.codeSpanningFinGraph with ⟨m, H⟩
  rw [hfg] at hfst
  subst hfst
  have hH : H = I.codeSpanningGraph :=
    eq_of_heq (Sigma.mk.inj_iff.mp (hfg.symm.trans (Sigma.ext (by rw [hfg]) (heq_of_eq hsnd)))).2
  subst hH
  rfl

/-- `I.codeSubgraph` is topologically planar if and only if `I.codeSpanningFinGraph.2` is
topologically planar. -/
theorem isTopologicallyPlanar_codeSubgraph_iff_codeSpanningFinGraph (I : IdCodeInstance) :
    I.codeSubgraph.IsTopologicallyPlanar ↔ I.codeSpanningFinGraph.2.IsTopologicallyPlanar := by
  rw [← codeSpanningGraph_prop_iff_codeSpanningFinGraph I SimpleGraph.IsTopologicallyPlanar,
    (codeSpanningGraphIsoSum I).isTopologicallyPlanar_iff]
  refine ⟨fun h ↦ isTopologicallyPlanar_sum_bot_of_finite h, fun h ↦ ?_⟩
  let emb : I.codeSubgraph ↪g
      I.codeSubgraph ⊕g (⊥ : SimpleGraph {u : Fin I.numVerts // u ∉ I.code}) :=
    { toEmbedding := ⟨Sum.inl, Sum.inl_injective⟩, map_rel_iff' := by simp [SimpleGraph.sum] }
  exact emb.toCopy.isTopologicallyPlanar h

/-- `I.codeSubgraph` is outerplanar if and only if `I.codeSpanningFinGraph.2` is outerplanar. -/
theorem isOuterplanar_codeSubgraph_iff_codeSpanningFinGraph (I : IdCodeInstance) :
    I.codeSubgraph.IsOuterplanar ↔ I.codeSpanningFinGraph.2.IsOuterplanar := by
  rw [← codeSpanningGraph_prop_iff_codeSpanningFinGraph I SimpleGraph.IsOuterplanar,
    (codeSpanningGraphIsoSum I).isOuterplanar_iff, SimpleGraph.isOuterplanar_sum_iff]
  exact ⟨fun h ↦ ⟨h, SimpleGraph.isOuterplanar_bot⟩, And.left⟩

/-- Every codeword of `I.codeSubgraph` has degree at most `Δ` if and only if
`I.codeSpanningFinGraph ∈ maxDegLeFinGraphLanguage Δ`. -/
theorem forall_codeSubgraph_degree_le_iff_codeSpanningFinGraph (I : IdCodeInstance) (Δ : ℕ) :
    (∀ v : I.code, (let _ := Classical.decRel I.codeSubgraph.Adj; I.codeSubgraph.degree v ≤ Δ)) ↔
      I.codeSpanningFinGraph ∈ maxDegLeFinGraphLanguage Δ := by
  classical
  rw [mem_maxDegLeFinGraphLanguage_iff,
    ← codeSpanningGraph_prop_iff_codeSpanningFinGraph I
      (fun {n} G ↦ ∀ u : Fin n, (let _ := Classical.decRel G.Adj; G.degree u ≤ Δ))]
  constructor
  · intro h u
    dsimp only
    by_cases hu : u ∈ I.code
    · have h2 := h ⟨u, hu⟩
      dsimp only at h2
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at h2 ⊢
      have hcard_eq :
          (I.codeSpanningGraph.neighborFinset u).card =
            (I.codeSubgraph.neighborFinset ⟨u, hu⟩).card := by
        refine Finset.card_bij (fun w hw ↦ ⟨w, ?_⟩) (fun w hw ↦ ?_)
          (fun _ _ _ _ heq ↦ congrArg Subtype.val heq) (fun w hw ↦ ?_)
        · rw [SimpleGraph.mem_neighborFinset] at hw; exact hw.2.1
        · rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.2.2
        · rw [SimpleGraph.mem_neighborFinset] at hw
          exact ⟨w.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hu, w.2, hw⟩, rfl⟩
      rw [hcard_eq]; exact h2
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hempty : I.codeSpanningGraph.neighborFinset u = ∅ := by
        ext w; simp [SimpleGraph.mem_neighborFinset, hu]
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  · intro h v
    dsimp only
    have h2 := h v.1
    dsimp only at h2
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h2 ⊢
    have hcard_eq :
        (I.codeSubgraph.neighborFinset v).card =
          (I.codeSpanningGraph.neighborFinset v.1).card := by
      refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
        (fun _ _ _ _ heq ↦ Subtype.ext heq) (fun w hw ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact ⟨v.2, w.2, hw⟩
      · rw [SimpleGraph.mem_neighborFinset] at hw
        exact ⟨⟨w, hw.2.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2.2, rfl⟩
    rw [hcard_eq]; exact h2

end SpanningInvariance

/-! ### Section 2: Definitions and $\mathrm{NP}$ Membership of the Five Consequence Families -/

section FamilyLanguagesAndInNP

/-- $\mathcal{F}$-\textsc{Id-Code} for the family of bipartite graphs ($G[C]$ is bipartite). -/
def bipartiteCodeIdCodeLanguage : Set IdCodeInstance :=
  fIdCodeLanguage fun I ↦ I.codeSubgraph.IsBipartite
/-- Definitional unfolding of `bipartiteCodeIdCodeLanguage`. -/
lemma bipartiteCodeIdCodeLanguage_def :
    bipartiteCodeIdCodeLanguage = fIdCodeLanguage fun I ↦ I.codeSubgraph.IsBipartite := rfl
/-- Membership characterization for `bipartiteCodeIdCodeLanguage`. -/
@[simp, grind =] theorem mem_bipartiteCodeIdCodeLanguage_iff {I : IdCodeInstance} :
    I ∈ bipartiteCodeIdCodeLanguage ↔
      IsCode I.codeSet ∧ I.codeSubgraph.IsBipartite ∧ I.IsOrientedIdCode := Iff.rfl

/-- $\mathcal{F}$-\textsc{Id-Code} for the family of outerplanar graphs ($G[C]$ is outerplanar). -/
def outerplanarCodeIdCodeLanguage : Set IdCodeInstance :=
  fIdCodeLanguage fun I ↦ I.codeSubgraph.IsOuterplanar
/-- Definitional unfolding of `outerplanarCodeIdCodeLanguage`. -/
lemma outerplanarCodeIdCodeLanguage_def :
    outerplanarCodeIdCodeLanguage = fIdCodeLanguage fun I ↦ I.codeSubgraph.IsOuterplanar := rfl
/-- Membership characterization for `outerplanarCodeIdCodeLanguage`. -/
@[simp, grind =] theorem mem_outerplanarCodeIdCodeLanguage_iff {I : IdCodeInstance} :
    I ∈ outerplanarCodeIdCodeLanguage ↔
      IsCode I.codeSet ∧ I.codeSubgraph.IsOuterplanar ∧ I.IsOrientedIdCode := Iff.rfl

/-- $\mathcal{F}$-\textsc{Id-Code} for the family of partial $2$-trees (`HasTreewidthLe 2`). -/
def partialTwoTreeCodeIdCodeLanguage : Set IdCodeInstance :=
  fIdCodeLanguage fun I ↦ I.codeSubgraph.HasTreewidthLe 2
/-- Definitional unfolding of `partialTwoTreeCodeIdCodeLanguage`. -/
lemma partialTwoTreeCodeIdCodeLanguage_def :
    partialTwoTreeCodeIdCodeLanguage =
      fIdCodeLanguage fun I ↦ I.codeSubgraph.HasTreewidthLe 2 := rfl
/-- Membership characterization for `partialTwoTreeCodeIdCodeLanguage`. -/
@[simp, grind =] theorem mem_partialTwoTreeCodeIdCodeLanguage_iff {I : IdCodeInstance} :
    I ∈ partialTwoTreeCodeIdCodeLanguage ↔
      IsCode I.codeSet ∧ I.codeSubgraph.HasTreewidthLe 2 ∧ I.IsOrientedIdCode := Iff.rfl

/-- $\mathcal{F}$-\textsc{Id-Code} for the family of planar graphs (`IsTopologicallyPlanar`). -/
def planarCodeIdCodeLanguage : Set IdCodeInstance :=
  fIdCodeLanguage fun I ↦ I.codeSubgraph.IsTopologicallyPlanar
/-- Definitional unfolding of `planarCodeIdCodeLanguage`. -/
lemma planarCodeIdCodeLanguage_def :
    planarCodeIdCodeLanguage = fIdCodeLanguage fun I ↦ I.codeSubgraph.IsTopologicallyPlanar := rfl
/-- Membership characterization for `planarCodeIdCodeLanguage`. -/
@[simp, grind =] theorem mem_planarCodeIdCodeLanguage_iff {I : IdCodeInstance} :
    I ∈ planarCodeIdCodeLanguage ↔
      IsCode I.codeSet ∧ I.codeSubgraph.IsTopologicallyPlanar ∧ I.IsOrientedIdCode := Iff.rfl

/-- $\mathcal{F}$-\textsc{Id-Code} for the family of graphs having maximum degree at most `Δ`. -/
def maxDegLeCodeIdCodeLanguage (Δ : ℕ) : Set IdCodeInstance :=
  fIdCodeLanguage fun I ↦
    ∀ v : I.code, (let _ := Classical.decRel I.codeSubgraph.Adj; I.codeSubgraph.degree v ≤ Δ)
/-- Definitional unfolding of `maxDegLeCodeIdCodeLanguage`. -/
lemma maxDegLeCodeIdCodeLanguage_def (Δ : ℕ) :
    maxDegLeCodeIdCodeLanguage Δ =
      fIdCodeLanguage fun I ↦
        ∀ v : I.code, (let _ := Classical.decRel I.codeSubgraph.Adj; I.codeSubgraph.degree v ≤ Δ) :=
  rfl
/-- Membership characterization for `maxDegLeCodeIdCodeLanguage`. -/
@[simp, grind =] theorem mem_maxDegLeCodeIdCodeLanguage_iff {Δ : ℕ} {I : IdCodeInstance} :
    I ∈ maxDegLeCodeIdCodeLanguage Δ ↔
      IsCode I.codeSet ∧
        (∀ v : I.code,
          (let _ := Classical.decRel I.codeSubgraph.Adj; I.codeSubgraph.degree v ≤ Δ)) ∧
        I.IsOrientedIdCode := Iff.rfl

/-- `bipartiteCodeIdCodeLanguage` belongs to `InNP encodeIdCodeInstance`. -/
theorem bipartiteCodeIdCodeLanguage_inNP :
    InNP encodeIdCodeInstance bipartiteCodeIdCodeLanguage :=
  fIdCodeLanguage_inNP_of_inP inP_isCodeBipartite

/-- `partialTwoTreeCodeIdCodeLanguage` belongs to `InNP encodeIdCodeInstance`. -/
theorem partialTwoTreeCodeIdCodeLanguage_inNP :
    InNP encodeIdCodeInstance partialTwoTreeCodeIdCodeLanguage := by
  refine fIdCodeLanguage_inNP_of_inNP ?_
  refine InNP.of_manyOneReducible ?_ partialTwoTreeFinGraphLanguage_inNP
  exact polyTimeManyOneReducible_iff.mpr ⟨IdCodeInstance.codeSpanningFinGraph,
    computableInPolyTime_codeSpanningFinGraph, fun I ↦ by
      rw [Set.mem_ofPred_eq, mem_partialTwoTreeFinGraphLanguage_iff,
        IdCodeInstance.codeSpanningFinGraph_snd]
      exact hasTreewidthLe_codeSubgraph_iff_codeSpanningGraph I 2⟩

/-- `planarCodeIdCodeLanguage` belongs to `InNP encodeIdCodeInstance`. -/
theorem planarCodeIdCodeLanguage_inNP :
    InNP encodeIdCodeInstance planarCodeIdCodeLanguage := by
  refine fIdCodeLanguage_inNP_of_inNP ?_
  refine InNP.of_manyOneReducible ?_ planarFinGraphLanguage_inNP
  exact polyTimeManyOneReducible_iff.mpr ⟨IdCodeInstance.codeSpanningFinGraph,
    computableInPolyTime_codeSpanningFinGraph, fun I ↦ by
      rw [Set.mem_ofPred_eq, mem_planarFinGraphLanguage_iff]
      exact isTopologicallyPlanar_codeSubgraph_iff_codeSpanningFinGraph I⟩

private def joinBotFinGraph (I : SimpleGraph.FinGraph) : SimpleGraph.FinGraph :=
  ⟨I.1 + 1,
    { Adj := fun u v ↦
        (∃ (hu : u.1 < I.1) (hv : v.1 < I.1), I.2.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
          (u.1 < I.1 ∧ v.1 = I.1) ∨ (u.1 = I.1 ∧ v.1 < I.1)
      symm := ⟨fun _ _ h ↦ h.elim
        (fun ⟨hu, hv, hadj⟩ ↦ Or.inl ⟨hv, hu, hadj.symm⟩)
        (fun h' ↦ h'.elim (fun h1 ↦ Or.inr (Or.inr ⟨h1.2, h1.1⟩))
          (fun h2 ↦ Or.inr (Or.inl ⟨h2.2, h2.1⟩)))⟩
      loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, hadj⟩ ↦ I.2.loopless.irrefl _ hadj)
        (fun h' ↦ h'.elim (fun h1 ↦ by omega) (fun h2 ↦ by omega))⟩ }⟩

private lemma joinBotFinGraph_isTopologicallyPlanar_iff (I : SimpleGraph.FinGraph) :
    (joinBotFinGraph I).2.IsTopologicallyPlanar ↔ I.2.IsOuterplanar := by
  let toFun : Fin (joinBotFinGraph I).1 → Fin I.1 ⊕ Unit :=
    fun u ↦ if hu : u.1 < I.1 then Sum.inl ⟨u.1, hu⟩ else Sum.inr ()
  let invFun : Fin I.1 ⊕ Unit → Fin (joinBotFinGraph I).1 :=
    Sum.elim (fun v ↦ ⟨v.1, Nat.lt_succ_of_lt v.2⟩) (fun _ ↦ ⟨I.1, Nat.lt_succ_self I.1⟩)
  let isoJoin : (joinBotFinGraph I).2 ≃g I.2.join (⊥ : SimpleGraph Unit) :=
    { toEquiv :=
        { toFun := toFun
          invFun := invFun
          left_inv := fun u ↦ by
            dsimp only [toFun, invFun]
            have hu2 : u.1 < I.1 + 1 := u.2
            by_cases hu : u.1 < I.1
            · rw [dite_eq_left hu]; rfl
            · rw [dite_eq_right hu]; simp only [Sum.elim_inr]; ext; dsimp; omega
          right_inv := by
            rintro (v | ⟨⟩)
            · dsimp only [toFun, invFun, Sum.elim_inl]; rw [dite_eq_left v.2]
            · dsimp only [toFun, invFun, Sum.elim_inr]; rw [dite_eq_right (Nat.lt_irrefl I.1)] }
      map_rel_iff' := @fun x y ↦ by
        change (I.2.join (⊥ : SimpleGraph Unit)).Adj (toFun x) (toFun y) ↔
          (joinBotFinGraph I).2.Adj x y
        dsimp only [toFun]
        have hx2 : x.1 < I.1 + 1 := x.2
        have hy2 : y.1 < I.1 + 1 := y.2
        by_cases hx : x.1 < I.1 <;> by_cases hy : y.1 < I.1
        · rw [dite_eq_left hx, dite_eq_left hy]
          simp [hx, hy, show x.1 ≠ I.1 by omega, show y.1 ≠ I.1 by omega, joinBotFinGraph]
        · rw [dite_eq_left hx, dite_eq_right hy]
          simp [hx, show y.1 = I.1 by omega, joinBotFinGraph]
        · rw [dite_eq_right hx, dite_eq_left hy]
          simp [hy, show x.1 = I.1 by omega, joinBotFinGraph]
        · rw [dite_eq_right hx, dite_eq_right hy]
          simp [show x.1 = I.1 by omega, show y.1 = I.1 by omega, joinBotFinGraph] }
  rw [isoJoin.isTopologicallyPlanar_iff, SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar,
    SimpleGraph.isOuterplanar_iff_isWagnerPlanar_join_bot]

private lemma encodeFinGraph_getD_eq (I : SimpleGraph.FinGraph) (u v : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v.1) false =
      (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj u v)) := by
  classical
  rw [SimpleGraph.encodeFinGraph_def]
  let f : Fin I.1 → List Bool := fun a ↦
    (List.finRange I.1).map fun b ↦ (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj a b))
  have hrow : ∀ (xs : List (Fin I.1)) (idx : ℕ) (hidx : idx < xs.length),
      (xs.flatMap f).getD (idx * I.1 + v.1) false =
        (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj (xs[idx]'hidx) v)) := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons a tl ih =>
      intro idx hidx
      have hlenf : (f a).length = I.1 := by simp [f]
      cases idx with
      | zero =>
        simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlenf]; exact v.2),
          ← List.getD_eq_getElem?_getD, List.getD_eq_getElem _ _ (by rw [hlenf]; exact v.2)]
        simp [f]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [hlenf, Nat.succ_mul]; omega)]
        simp only [hlenf, show (k + 1) * I.1 + v.1 - I.1 = k * I.1 + v.1 by
          rw [Nat.succ_mul]; omega, ← List.getD_eq_getElem?_getD]
        exact ih k (by simpa using hidx)
  simpa [f] using hrow (List.finRange I.1) u.1 (by simp)

private lemma computableInPolyTime_joinBotFinGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph joinBotFinGraph := by
  classical
  let enc0 := SimpleGraph.encodeFinGraph
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hI0 : ComputableInPolyTime enc0 enc0 id := computableInPolyTime_id enc0
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun I ↦ I.1) :=
    (((computableInPolyTime_length enc0).of_eq fun I ↦
      SimpleGraph.length_encodeFinGraph I).comp computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]; exact Nat.sqrt_eq I.1
  have hm0 : ComputableInPolyTime enc0 unaryUnit (fun I ↦ I.1 + 1) :=
    (hn0.prodMk (computableInPolyTime_const enc0 unaryUnit 1)).comp computableInPolyTime_add_unary
  have hp10 : ComputableInPolyTime enc1 enc0 Prod.fst := computableInPolyTime_fst enc0 unaryUnit
  have hu1 : ComputableInPolyTime enc1 unaryUnit Prod.snd := computableInPolyTime_snd enc0 unaryUnit
  have hp21 : ComputableInPolyTime enc2 enc1 Prod.fst := computableInPolyTime_fst enc1 unaryUnit
  have hv2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := computableInPolyTime_snd enc1 unaryUnit
  have hI2 : ComputableInPolyTime enc2 enc0 (fun q ↦ q.1.1) := hp21.comp hp10
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1) := hI2.comp hn0
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := hp21.comp hu1
  have hult := (hu2.prodMk hn2).comp computableInPolyTime_lt_unary
  have hvlt := (hv2.prodMk hn2).comp computableInPolyTime_lt_unary
  have hueq := (hu2.prodMk hn2).comp computableInPolyTime_eq_unary
  have hveq := (hv2.prodMk hn2).comp computableInPolyTime_eq_unary
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1) :=
    hI2.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hidx2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2 * q.1.1.1 + q.2) :=
    (((hu2.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk hv2).comp
      computableInPolyTime_add_unary
  have hadj2 := (hbits2.prodMk hidx2).comp computableInPolyTime_list_getD
  have hbit2 := ((hult.and hvlt).and hadj2).or ((hult.and hveq).or (hueq.and hvlt))
  have hrow : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ (List.range (p.1.1 + 1)).map fun v ↦
        (decide (p.2 < p.1.1) && decide (v < p.1.1) &&
          (SimpleGraph.encodeFinGraph p.1).getD (p.2 * p.1.1 + v) false) ||
          (decide (p.2 < p.1.1) && decide (v = p.1.1) ||
            decide (p.2 = p.1.1) && decide (v < p.1.1))) :=
    (hp10.comp hm0).build_bool_list hbit2
  have hmat := hm0.build_flatMap_bool hrow
  rcases computableInPolyTime_iff.mp hmat with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun I ↦ ?_ }⟩
  have hout := M.outputsFun I
  have hmap : List.range (I.1 + 1) = (List.finRange (I.1 + 1)).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have heq : (List.range (I.1 + 1)).flatMap (fun u ↦
      (List.range (I.1 + 1)).map fun v ↦
        (decide (u < I.1) && decide (v < I.1) &&
          (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false) ||
          (decide (u < I.1) && decide (v = I.1) ||
            decide (u = I.1) && decide (v < I.1))) =
      SimpleGraph.encodeFinGraph (joinBotFinGraph I) := by
    rw [SimpleGraph.encodeFinGraph_def, hmap, List.flatMap_map]
    refine List.flatMap_congr fun u _ ↦ ?_
    rw [List.map_map]; refine List.map_congr_left fun v _ ↦ ?_
    dsimp only [Function.comp_apply, joinBotFinGraph]; rw [Bool.eq_iff_iff]
    have hu2 : u.1 < I.1 + 1 := u.2
    have hv2 : v.1 < I.1 + 1 := v.2
    by_cases hu : u.1 < I.1 <;> by_cases hv : v.1 < I.1
    · have hne_u : ¬ (u.1 = I.1) := by omega
      have hne_v : ¬ (v.1 = I.1) := by omega
      simp only [hu, hv, hne_u, hne_v, decide_true, decide_false, Bool.true_and,
        Bool.false_and, Bool.or_false, ← SimpleGraph.encodeFinGraph_def,
        encodeFinGraph_getD_eq I ⟨u.1, hu⟩ ⟨v.1, hv⟩, decide_eq_true_eq]
      simp
    · simp [hu, show v.1 = I.1 by omega]
    · simp [hv, show u.1 = I.1 by omega]
    · simp [show u.1 = I.1 by omega, show v.1 = I.1 by omega]
  rwa [heq] at hout

/-- `outerplanarCodeIdCodeLanguage` belongs to `InNP encodeIdCodeInstance`. -/
theorem outerplanarCodeIdCodeLanguage_inNP :
    InNP encodeIdCodeInstance outerplanarCodeIdCodeLanguage := by
  refine fIdCodeLanguage_inNP_of_inNP ?_
  refine InNP.of_manyOneReducible ?_ planarFinGraphLanguage_inNP
  refine polyTimeManyOneReducible_iff.mpr ⟨joinBotFinGraph ∘ IdCodeInstance.codeSpanningFinGraph,
    computableInPolyTime_codeSpanningFinGraph.comp computableInPolyTime_joinBotFinGraph, fun I ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [Set.mem_ofPred_eq, mem_planarFinGraphLanguage_iff,
    joinBotFinGraph_isTopologicallyPlanar_iff,
    ← isOuterplanar_codeSubgraph_iff_codeSpanningFinGraph]

/-- `maxDegLeCodeIdCodeLanguage Δ` belongs to `InNP encodeIdCodeInstance`. -/
theorem maxDegLeCodeIdCodeLanguage_inNP (Δ : ℕ) :
    InNP encodeIdCodeInstance (maxDegLeCodeIdCodeLanguage Δ) := by
  refine fIdCodeLanguage_inNP_of_inP ?_
  refine InP.of_manyOneReducible ?_ (inP_maxDegLeFinGraphLanguage Δ)
  exact polyTimeManyOneReducible_iff.mpr ⟨IdCodeInstance.codeSpanningFinGraph,
    computableInPolyTime_codeSpanningFinGraph, fun I ↦ by
      rw [Set.mem_ofPred_eq]
      exact forall_codeSubgraph_degree_le_iff_codeSpanningFinGraph I Δ⟩

end FamilyLanguagesAndInNP

/-! ### Section 3: $\mathrm{NP}$-Hardness, $\mathrm{NP}$-Completeness, and Non-Vacuity -/

section ReductionsAndCompleteness

private noncomputable def b2ToFamilyInstance (I : IdCodeInstance) : IdCodeInstance :=
  if hasNonemptyCodeDecider I && isCodeTwoRegularBipartiteEvenDecider I then I
  else twoRegularIdCodeOf unsatWitnessThreeFourSAT

private lemma computableInPolyTime_b2ToFamilyInstance :
    ComputableInPolyTime encodeIdCodeInstance encodeIdCodeInstance b2ToFamilyInstance :=
  ComputableInPolyTime.ite
    (computableInPolyTime_hasNonemptyCodeDecider.and
      computableInPolyTime_isCodeTwoRegularBipartiteEven)
    (computableInPolyTime_id encodeIdCodeInstance)
    (computableInPolyTime_const encodeIdCodeInstance encodeIdCodeInstance
      (twoRegularIdCodeOf unsatWitnessThreeFourSAT))

private lemma twoRegular_implies_all_families {I : IdCodeInstance}
    (hreg : I.IsCodeRegularOfDegree 2) :
    I.codeSubgraph.IsOuterplanar ∧
      I.codeSubgraph.HasTreewidthLe 2 ∧
      I.codeSubgraph.IsTopologicallyPlanar ∧
      ∀ Δ ≥ 2, ∀ v : I.code,
        (let _ := Classical.decRel I.codeSubgraph.Adj; I.codeSubgraph.degree v ≤ Δ) := by
  classical
  have hreg' : I.codeSubgraph.IsRegularOfDegree 2 := by
    simpa [IdCodeInstance.isCodeRegularOfDegree_iff] using hreg
  have hout : I.codeSubgraph.IsOuterplanar := hreg'.isOuterplanar (le_refl 2)
  have htw : I.codeSubgraph.HasTreewidthLe 2 :=
    IsCodeRegularOfDegree.hasTreewidthLe_two_codeSubgraph hreg
  have hpl : I.codeSubgraph.IsTopologicallyPlanar :=
    (SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar _).mpr hout.isWagnerPlanar
  refine ⟨hout, htw, hpl, fun Δ hΔ v ↦ ?_⟩
  have hv : I.codeSubgraph.degree v = 2 := by simpa using hreg' v
  omega

private lemma b2ToFamilyInstance_mem_iff {P : IdCodeInstance → Prop}
    (hP_B2 : ∀ I : IdCodeInstance, IsCodeTwoRegularBipartiteEven I → P I) (I : IdCodeInstance) :
    b2ToFamilyInstance I ∈ fIdCodeLanguage P ↔ I ∈ bipartiteTwoRegularEvenIdCodeLanguage := by
  unfold b2ToFamilyInstance
  by_cases hcond : (hasNonemptyCodeDecider I && isCodeTwoRegularBipartiteEvenDecider I) = true
  · rw [ite_eq_left hcond]
    rw [Bool.and_eq_true, hasNonemptyCodeDecider_eq_true_iff,
      isCodeTwoRegularBipartiteEvenDecider_eq_true_iff] at hcond
    rw [mem_fIdCodeLanguage_iff, mem_bipartiteTwoRegularEvenIdCodeLanguage_iff]
    exact ⟨fun ⟨_, _, hId⟩ ↦ ⟨hcond.1, hcond.2, hId⟩,
      fun ⟨_, _, hId⟩ ↦ ⟨hcond.1, hP_B2 I hcond.2, hId⟩⟩
  · rw [ite_eq_right hcond]
    rw [mem_fIdCodeLanguage_iff, mem_bipartiteTwoRegularEvenIdCodeLanguage_iff,
      isOrientedIdCode_twoRegularIdCodeOf_iff isThreeFourSAT_unsatWitnessThreeFourSAT]
    exact ⟨fun ⟨_, _, hSat⟩ ↦ (unsatWitnessThreeFourSAT_not_isSatisfiable hSat).elim,
      fun ⟨hcode, hB2, _⟩ ↦
        (hcond (Bool.and_eq_true _ _ |>.mpr
          ⟨(hasNonemptyCodeDecider_eq_true_iff I).mpr hcode,
            (isCodeTwoRegularBipartiteEvenDecider_eq_true_iff I).mpr hB2⟩)).elim⟩

private lemma polyTimeManyOneReducible_b2_to_family {P : IdCodeInstance → Prop}
    (hP_B2 : ∀ I : IdCodeInstance, IsCodeTwoRegularBipartiteEven I → P I) :
    PolyTimeManyOneReducible encodeIdCodeInstance encodeIdCodeInstance
      bipartiteTwoRegularEvenIdCodeLanguage (fIdCodeLanguage P) :=
  polyTimeManyOneReducible_iff.mpr ⟨b2ToFamilyInstance,
    computableInPolyTime_b2ToFamilyInstance, fun I ↦ (b2ToFamilyInstance_mem_iff hP_B2 I).symm⟩

/-- Polynomial-time many-one reduction from $\mathcal{B}_2$-\textsc{Id-Code} to
`bipartiteCodeIdCodeLanguage`. -/
theorem polyTimeManyOneReducible_b2_bipartite :
    PolyTimeManyOneReducible encodeIdCodeInstance encodeIdCodeInstance
      bipartiteTwoRegularEvenIdCodeLanguage bipartiteCodeIdCodeLanguage :=
  polyTimeManyOneReducible_b2_to_family fun _ hB2 ↦ hB2.2.1

/-- Polynomial-time many-one reduction from $\mathcal{B}_2$-\textsc{Id-Code} to
`outerplanarCodeIdCodeLanguage`. -/
theorem polyTimeManyOneReducible_b2_outerplanar :
    PolyTimeManyOneReducible encodeIdCodeInstance encodeIdCodeInstance
      bipartiteTwoRegularEvenIdCodeLanguage outerplanarCodeIdCodeLanguage :=
  polyTimeManyOneReducible_b2_to_family fun _ hB2 ↦ (twoRegular_implies_all_families hB2.1).1

/-- Polynomial-time many-one reduction from $\mathcal{B}_2$-\textsc{Id-Code} to
`partialTwoTreeCodeIdCodeLanguage`. -/
theorem polyTimeManyOneReducible_b2_partialTwoTree :
    PolyTimeManyOneReducible encodeIdCodeInstance encodeIdCodeInstance
      bipartiteTwoRegularEvenIdCodeLanguage partialTwoTreeCodeIdCodeLanguage :=
  polyTimeManyOneReducible_b2_to_family fun _ hB2 ↦ (twoRegular_implies_all_families hB2.1).2.1

/-- Polynomial-time many-one reduction from $\mathcal{B}_2$-\textsc{Id-Code} to
`planarCodeIdCodeLanguage`. -/
theorem polyTimeManyOneReducible_b2_planar :
    PolyTimeManyOneReducible encodeIdCodeInstance encodeIdCodeInstance
      bipartiteTwoRegularEvenIdCodeLanguage planarCodeIdCodeLanguage :=
  polyTimeManyOneReducible_b2_to_family fun _ hB2 ↦ (twoRegular_implies_all_families hB2.1).2.2.1

/-- Polynomial-time many-one reduction from $\mathcal{B}_2$-\textsc{Id-Code} to
`maxDegLeCodeIdCodeLanguage Δ` for every `Δ ≥ 2`. -/
theorem polyTimeManyOneReducible_b2_maxDegLe {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    PolyTimeManyOneReducible encodeIdCodeInstance encodeIdCodeInstance
      bipartiteTwoRegularEvenIdCodeLanguage (maxDegLeCodeIdCodeLanguage Δ) :=
  polyTimeManyOneReducible_b2_to_family fun _ hB2 ↦
    (twoRegular_implies_all_families hB2.1).2.2.2 Δ hΔ

/-- **$\mathrm{NP}$-Hardness of bipartite $\mathcal{F}$-\textsc{Id-Code}**. -/
theorem bipartiteCodeIdCodeLanguage_isNPHard :
    IsNPHard encodeIdCodeInstance bipartiteCodeIdCodeLanguage :=
  bipartiteTwoRegularEvenIdCodeLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_b2_bipartite

/-- **$\mathrm{NP}$-Completeness of bipartite $\mathcal{F}$-\textsc{Id-Code}**. -/
theorem bipartiteCodeIdCodeLanguage_isNPComplete :
    IsNPComplete encodeIdCodeInstance bipartiteCodeIdCodeLanguage :=
  bipartiteTwoRegularEvenIdCodeLanguage_isNPComplete.of_manyOneReducible
    bipartiteCodeIdCodeLanguage_inNP polyTimeManyOneReducible_b2_bipartite

/-- **$\mathrm{NP}$-Hardness of outerplanar $\mathcal{F}$-\textsc{Id-Code}**. -/
theorem outerplanarCodeIdCodeLanguage_isNPHard :
    IsNPHard encodeIdCodeInstance outerplanarCodeIdCodeLanguage :=
  bipartiteTwoRegularEvenIdCodeLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_b2_outerplanar

/-- **$\mathrm{NP}$-Completeness of outerplanar $\mathcal{F}$-\textsc{Id-Code}**. -/
theorem outerplanarCodeIdCodeLanguage_isNPComplete :
    IsNPComplete encodeIdCodeInstance outerplanarCodeIdCodeLanguage :=
  bipartiteTwoRegularEvenIdCodeLanguage_isNPComplete.of_manyOneReducible
    outerplanarCodeIdCodeLanguage_inNP polyTimeManyOneReducible_b2_outerplanar

/-- **$\mathrm{NP}$-Hardness of partial $2$-tree $\mathcal{F}$-\textsc{Id-Code}**. -/
theorem partialTwoTreeCodeIdCodeLanguage_isNPHard :
    IsNPHard encodeIdCodeInstance partialTwoTreeCodeIdCodeLanguage :=
  bipartiteTwoRegularEvenIdCodeLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_b2_partialTwoTree

/-- **$\mathrm{NP}$-Completeness of partial $2$-tree $\mathcal{F}$-\textsc{Id-Code}**. -/
theorem partialTwoTreeCodeIdCodeLanguage_isNPComplete :
    IsNPComplete encodeIdCodeInstance partialTwoTreeCodeIdCodeLanguage :=
  bipartiteTwoRegularEvenIdCodeLanguage_isNPComplete.of_manyOneReducible
    partialTwoTreeCodeIdCodeLanguage_inNP polyTimeManyOneReducible_b2_partialTwoTree

/-- **$\mathrm{NP}$-Hardness of planar $\mathcal{F}$-\textsc{Id-Code}**. -/
theorem planarCodeIdCodeLanguage_isNPHard :
    IsNPHard encodeIdCodeInstance planarCodeIdCodeLanguage :=
  bipartiteTwoRegularEvenIdCodeLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_b2_planar

/-- **$\mathrm{NP}$-Completeness of planar $\mathcal{F}$-\textsc{Id-Code}**. -/
theorem planarCodeIdCodeLanguage_isNPComplete :
    IsNPComplete encodeIdCodeInstance planarCodeIdCodeLanguage :=
  bipartiteTwoRegularEvenIdCodeLanguage_isNPComplete.of_manyOneReducible
    planarCodeIdCodeLanguage_inNP polyTimeManyOneReducible_b2_planar

/-- **$\mathrm{NP}$-Hardness of bounded-degree $\mathcal{F}$-\textsc{Id-Code}** for `Δ ≥ 2`. -/
theorem maxDegLeCodeIdCodeLanguage_isNPHard {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    IsNPHard encodeIdCodeInstance (maxDegLeCodeIdCodeLanguage Δ) :=
  bipartiteTwoRegularEvenIdCodeLanguage_isNPHard.of_manyOneReducible
    (polyTimeManyOneReducible_b2_maxDegLe hΔ)

/-- **$\mathrm{NP}$-Completeness of bounded-degree $\mathcal{F}$-\textsc{Id-Code}** for `Δ ≥ 2`. -/
theorem maxDegLeCodeIdCodeLanguage_isNPComplete {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    IsNPComplete encodeIdCodeInstance (maxDegLeCodeIdCodeLanguage Δ) :=
  bipartiteTwoRegularEvenIdCodeLanguage_isNPComplete.of_manyOneReducible
    (maxDegLeCodeIdCodeLanguage_inNP Δ) (polyTimeManyOneReducible_b2_maxDegLe hΔ)

/-- Non-vacuity of `bipartiteCodeIdCodeLanguage`. -/
theorem exists_mem_and_not_mem_bipartiteCodeIdCodeLanguage :
    ∃ I₁ I₂ : IdCodeInstance,
      IsCode I₁.codeSet ∧ IsCode I₂.codeSet ∧
        I₁.codeSubgraph.IsBipartite ∧ I₂.codeSubgraph.IsBipartite ∧
        I₁ ∈ bipartiteCodeIdCodeLanguage ∧ I₂ ∉ bipartiteCodeIdCodeLanguage := by
  obtain ⟨I₁, I₂, hc₁, hc₂, hB₁, hB₂, hm₁, hm₂⟩ :=
    exists_mem_and_not_mem_bipartiteTwoRegularEvenIdCodeLanguage
  exact ⟨I₁, I₂, hc₁, hc₂, hB₁.2.1, hB₂.2.1, ⟨hc₁, hB₁.2.1, hm₁.2.2⟩,
    fun h ↦ hm₂ ⟨hc₂, hB₂, h.2.2⟩⟩

/-- Non-vacuity of `outerplanarCodeIdCodeLanguage`. -/
theorem exists_mem_and_not_mem_outerplanarCodeIdCodeLanguage :
    ∃ I₁ I₂ : IdCodeInstance,
      IsCode I₁.codeSet ∧ IsCode I₂.codeSet ∧
        I₁.codeSubgraph.IsOuterplanar ∧ I₂.codeSubgraph.IsOuterplanar ∧
        I₁ ∈ outerplanarCodeIdCodeLanguage ∧ I₂ ∉ outerplanarCodeIdCodeLanguage := by
  obtain ⟨I₁, I₂, hc₁, hc₂, hB₁, hB₂, hm₁, hm₂⟩ :=
    exists_mem_and_not_mem_bipartiteTwoRegularEvenIdCodeLanguage
  have ho₁ := (twoRegular_implies_all_families hB₁.1).1
  have ho₂ := (twoRegular_implies_all_families hB₂.1).1
  exact ⟨I₁, I₂, hc₁, hc₂, ho₁, ho₂, ⟨hc₁, ho₁, hm₁.2.2⟩, fun h ↦ hm₂ ⟨hc₂, hB₂, h.2.2⟩⟩

/-- Non-vacuity of `partialTwoTreeCodeIdCodeLanguage`. -/
theorem exists_mem_and_not_mem_partialTwoTreeCodeIdCodeLanguage :
    ∃ I₁ I₂ : IdCodeInstance,
      IsCode I₁.codeSet ∧ IsCode I₂.codeSet ∧
        I₁.codeSubgraph.HasTreewidthLe 2 ∧ I₂.codeSubgraph.HasTreewidthLe 2 ∧
        I₁ ∈ partialTwoTreeCodeIdCodeLanguage ∧ I₂ ∉ partialTwoTreeCodeIdCodeLanguage := by
  obtain ⟨I₁, I₂, hc₁, hc₂, hB₁, hB₂, hm₁, hm₂⟩ :=
    exists_mem_and_not_mem_bipartiteTwoRegularEvenIdCodeLanguage
  have ht₁ := (twoRegular_implies_all_families hB₁.1).2.1
  have ht₂ := (twoRegular_implies_all_families hB₂.1).2.1
  exact ⟨I₁, I₂, hc₁, hc₂, ht₁, ht₂, ⟨hc₁, ht₁, hm₁.2.2⟩, fun h ↦ hm₂ ⟨hc₂, hB₂, h.2.2⟩⟩

/-- Non-vacuity of `planarCodeIdCodeLanguage`. -/
theorem exists_mem_and_not_mem_planarCodeIdCodeLanguage :
    ∃ I₁ I₂ : IdCodeInstance,
      IsCode I₁.codeSet ∧ IsCode I₂.codeSet ∧
        I₁.codeSubgraph.IsTopologicallyPlanar ∧ I₂.codeSubgraph.IsTopologicallyPlanar ∧
        I₁ ∈ planarCodeIdCodeLanguage ∧ I₂ ∉ planarCodeIdCodeLanguage := by
  obtain ⟨I₁, I₂, hc₁, hc₂, hB₁, hB₂, hm₁, hm₂⟩ :=
    exists_mem_and_not_mem_bipartiteTwoRegularEvenIdCodeLanguage
  have hp₁ := (twoRegular_implies_all_families hB₁.1).2.2.1
  have hp₂ := (twoRegular_implies_all_families hB₂.1).2.2.1
  exact ⟨I₁, I₂, hc₁, hc₂, hp₁, hp₂, ⟨hc₁, hp₁, hm₁.2.2⟩, fun h ↦ hm₂ ⟨hc₂, hB₂, h.2.2⟩⟩

/-- Non-vacuity of `maxDegLeCodeIdCodeLanguage Δ` for every `Δ ≥ 2`. -/
theorem exists_mem_and_not_mem_maxDegLeCodeIdCodeLanguage {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ∃ I₁ I₂ : IdCodeInstance,
      IsCode I₁.codeSet ∧ IsCode I₂.codeSet ∧
        (∀ v : I₁.code,
          (let _ := Classical.decRel I₁.codeSubgraph.Adj; I₁.codeSubgraph.degree v ≤ Δ)) ∧
        (∀ v : I₂.code,
          (let _ := Classical.decRel I₂.codeSubgraph.Adj; I₂.codeSubgraph.degree v ≤ Δ)) ∧
        I₁ ∈ maxDegLeCodeIdCodeLanguage Δ ∧ I₂ ∉ maxDegLeCodeIdCodeLanguage Δ := by
  obtain ⟨I₁, I₂, hc₁, hc₂, hB₁, hB₂, hm₁, hm₂⟩ :=
    exists_mem_and_not_mem_bipartiteTwoRegularEvenIdCodeLanguage
  have hd₁ := (twoRegular_implies_all_families hB₁.1).2.2.2 Δ hΔ
  have hd₂ := (twoRegular_implies_all_families hB₂.1).2.2.2 Δ hΔ
  exact ⟨I₁, I₂, hc₁, hc₂, hd₁, hd₂, ⟨hc₁, hd₁, hm₁.2.2⟩, fun h ↦ hm₂ ⟨hc₂, hB₂, h.2.2⟩⟩

end ReductionsAndCompleteness

end Papers.arxiv_2608_26593
