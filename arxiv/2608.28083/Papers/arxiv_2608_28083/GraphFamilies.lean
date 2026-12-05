module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Rinaldo, Francesco Romeo,
   "Diagonal F-threshold of binomial edge ideals", arXiv:2608.28083,
   https://arxiv.org/abs/2608.28083. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28083/README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Papers.arxiv_2608_28083.CombinatorialFormula
public import Papers.arxiv_2608_28083.IndepAndMatching

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Graphs with 2-Factors, the Petersen Graph, Whiskers, and Pendant Cliques

This module formalizes Subsections 5.1 and 5.2 of `Block.tex` (`\label{sec:blocks}`):
- **Graphs with a $2$-factor** (`\label{thm:2fac}`): every finite graph `G` admitting a $2$-factor
  (`G.IsKFactor H 2` or a spanning disjoint union of cycles `cycleGraph (len i)` with `3 ≤ len i`,
  including Hamiltonian graphs) satisfies $v_G(k) = |V| (k - 1)$ and $c_G(\mathfrak{m}) = |V|$.
- **Petersen graph** (`\label{fig:pet}`): constructs both a $2$-factor and a $1$-factor (perfect
  matching) on `SimpleGraph.petersenGraph`, proving $v_G(k) = 10 (k - 1)$ and
  $c_G(\mathfrak{m}) = 10$.
- **Whisker lemma** (`\label{lem:whi}`): removing endpoints $\{u, v\}$ of a whisker (a degree-$1$
  vertex `u` adjacent to `v`) shifts `combThreshold` by $2$, $v_G(k)$ by $2(k - 1)$, and
  $c_G(\mathfrak{m})$ by $2$.
- **Pendant complete graph $K_m$** (`\label{lem:cli}`): if a clique `S` of cardinality $m \ge 3$
  has a unique vertex `v₀` adjacent to `Sᶜ`, then
  $c_{G[S^c]}(\mathfrak{m}') + m - 1 \le c_G(\mathfrak{m}) \le c_{G[S^c]}(\mathfrak{m}') + m$, so
  $c_G(\mathfrak{m}) \in \{c + m - 1, c + m\}$.

## Main declarations

- `Papers.arxiv_2608_28083.diagNu_of_isKFactor_two`,
  `Papers.arxiv_2608_28083.diagFThreshold_of_isKFactor_two`,
  `Papers.arxiv_2608_28083.diagNu_of_spanning_cycles`,
  `Papers.arxiv_2608_28083.diagFThreshold_of_spanning_cycles`,
  `Papers.arxiv_2608_28083.diagFThreshold_of_hamiltonian_cycle`.
- `Papers.arxiv_2608_28083.petersenTwoFactor`,
  `Papers.arxiv_2608_28083.isKFactor_two_petersenGraph`,
  `Papers.arxiv_2608_28083.petersenOneFactor`,
  `Papers.arxiv_2608_28083.exists_isPerfectMatching_petersenGraph`,
  `Papers.arxiv_2608_28083.diagNu_petersenGraph`,
  `Papers.arxiv_2608_28083.diagFThreshold_petersenGraph`.
- `Papers.arxiv_2608_28083.combThreshold_whisker`,
  `Papers.arxiv_2608_28083.diagNu_whisker`,
  `Papers.arxiv_2608_28083.diagFThreshold_whisker`,
  `Papers.arxiv_2608_28083.diagFThreshold_whisker_of_degree_eq_one`.
- `Papers.arxiv_2608_28083.combThreshold_pendantClique_bounds`,
  `Papers.«arxiv-2608.28083».diagFThreshold_pendantClique_bounds`,
  `Papers.«arxiv-2608.28083».diagFThreshold_pendantClique_mem`.

## Source correspondence

- `Block.tex` (lines 205–222, `\label{thm:2fac}`): `diagNu_of_isKFactor_two`,
  `diagFThreshold_of_isKFactor_two`, `diagNu_of_spanning_cycles`,
  `diagFThreshold_of_spanning_cycles`, `diagFThreshold_of_hamiltonian_cycle`.
- `Block.tex` (lines 224–264, `\label{fig:pet}`): `petersenTwoFactor`,
  `isKFactor_two_petersenGraph`, `petersenOneFactor`, `exists_isPerfectMatching_petersenGraph`,
  `diagNu_petersenGraph`, `diagFThreshold_petersenGraph`.
- `Block.tex` (lines 267–290, `\label{lem:whi}`): `combThreshold_whisker`, `diagNu_whisker`,
  `diagFThreshold_whisker`, `diagFThreshold_whisker_of_degree_eq_one`.
- `Block.tex` (lines 293–311, `\label{lem:cli}`): `combThreshold_pendantClique_bounds`,
  `diagFThreshold_pendantClique_bounds`, `diagFThreshold_pendantClique_mem`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_28083

/-! ### 1. Auxiliary `combThreshold` Interface -/

section CombThresholdHelpers

private theorem sum_comp_eq_of_fintype {V : Type*} (G : SimpleGraph V) (S : Set V)
    [Finite S] [Fintype (G.induce S).ConnectedComponent]
    (hF : ∀ C : (G.induce S).ConnectedComponent, Fintype C.supp) :
    (∑ C : (G.induce S).ConnectedComponent, max 2 (@Fintype.card C.supp (hF C))) =
      let _ : Fintype (G.induce S).ConnectedComponent := Fintype.ofFinite _
      ∑ C : (G.induce S).ConnectedComponent,
        let _ : Fintype C.supp := Fintype.ofFinite _
        max 2 (Fintype.card C.supp) := by
  let f₁ : Fintype (G.induce S).ConnectedComponent := inferInstance
  let f₂ : Fintype (G.induce S).ConnectedComponent := Fintype.ofFinite _
  have hf : f₁ = f₂ := Subsingleton.elim f₁ f₂
  subst hf
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  congr 2
  exact Subsingleton.elim (hF C) (Fintype.ofFinite C.supp)

private theorem le_combThreshold_of_finset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) [Fintype (G.induce (S : Set V)).ConnectedComponent]
    (hF : ∀ C : (G.induce (S : Set V)).ConnectedComponent, Fintype C.supp) :
    (∑ C : (G.induce (S : Set V)).ConnectedComponent, max 2 (@Fintype.card C.supp (hF C))) ≤
      combThreshold G := by
  rw [sum_comp_eq_of_fintype G (S : Set V) hF, combThreshold_def]
  exact Finset.le_sup (f := fun T : Finset V ↦
    let _ : Fintype (G.induce (T : Set V)).ConnectedComponent := Fintype.ofFinite _
    ∑ C : (G.induce (T : Set V)).ConnectedComponent,
      let _ : Fintype C.supp := Fintype.ofFinite _
      max 2 (Fintype.card C.supp)) (Finset.mem_powerset.mpr (Finset.subset_univ S))

private theorem exists_finset_combThreshold_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V,
      ∀ [Fintype (G.induce (S : Set V)).ConnectedComponent]
        (hF : ∀ C : (G.induce (S : Set V)).ConnectedComponent, Fintype C.supp),
        (∑ C : (G.induce (S : Set V)).ConnectedComponent, max 2 (@Fintype.card C.supp (hF C))) =
          combThreshold G := by
  rw [combThreshold_def]
  have hne : (Finset.univ : Finset V).powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V).powerset hne
    (fun T : Finset V ↦
      let _ : Fintype (G.induce (T : Set V)).ConnectedComponent := Fintype.ofFinite _
      ∑ C : (G.induce (T : Set V)).ConnectedComponent,
        let _ : Fintype C.supp := Fintype.ofFinite _
        max 2 (Fintype.card C.supp))
  refine ⟨S, @fun _ hF ↦ ?_⟩
  rw [sum_comp_eq_of_fintype G (S : Set V) hF]
  exact hS.symm

private theorem sum_comp_card_eq {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [Fintype (G.induce (S : Set V)).ConnectedComponent]
    (hF : ∀ C : (G.induce (S : Set V)).ConnectedComponent, Fintype C.supp) :
    (∑ C : (G.induce (S : Set V)).ConnectedComponent, @Fintype.card C.supp (hF C)) = S.card := by
  classical
  let _ : Fintype (S : Set V) := Fintype.ofFinite _
  have hsum1 : (∑ C : (G.induce (S : Set V)).ConnectedComponent, @Fintype.card C.supp (hF C)) =
      ∑ C : (G.induce (S : Set V)).ConnectedComponent, ∑ _u : C, (1 : ℕ) := by
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    exact @Fintype.card_congr C.supp C (hF C) _ (Equiv.refl _)
  rw [hsum1, ← Fintype.sum_sigma (fun p : (Σ C : (G.induce (S : Set V)).ConnectedComponent, C) ↦
    (1 : ℕ))]
  rw [← Fintype.sum_equiv (G.induce (S : Set V)).verticesEquivSigmaConnectedComponent
    (fun _ : ↥(S : Set V) ↦ (1 : ℕ)) (fun _ ↦ (1 : ℕ)) (fun _ ↦ rfl)]
  simp [Fintype.card_coe]

private theorem sum_comp_induce_equiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (S : Set V) (T : Set W) (e : G.induce S ≃g H.induce T)
    [Fintype (G.induce S).ConnectedComponent] [Fintype (H.induce T).ConnectedComponent]
    (hFS : ∀ C : (G.induce S).ConnectedComponent, Fintype C.supp)
    (hFT : ∀ C : (H.induce T).ConnectedComponent, Fintype C.supp) :
    (∑ C : (G.induce S).ConnectedComponent, max 2 (@Fintype.card C.supp (hFS C))) =
      ∑ C' : (H.induce T).ConnectedComponent, max 2 (@Fintype.card C'.supp (hFT C')) := by
  refine Fintype.sum_equiv e.connectedComponentEquiv _ _ fun C ↦ ?_
  exact congrArg (max 2) (@Fintype.card_congr C.supp (e.connectedComponentEquiv C).supp
    (hFS C) (hFT _) (C.isoEquivSupp e))

private theorem sum_walk_inl {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {x y : V₁ ⊕ V₂} (p : (H₁ ⊕g H₂).Walk x y) :
    ∀ a : V₁, x = Sum.inl a → ∃ b : V₁, y = Sum.inl b ∧ H₁.Reachable a b := by
  induction p with
  | nil => intro a ha; exact ⟨a, ha, .refl _⟩
  | @cons x z y hxz _ ih =>
    intro a ha
    subst ha
    rcases z with z₁ | z₂
    · obtain ⟨b, rfl, hr⟩ := ih z₁ rfl
      exact ⟨b, rfl, (SimpleGraph.sum_adj_inl.mp hxz).reachable.trans hr⟩
    · cases hxz

private theorem sum_walk_inr {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {x y : V₁ ⊕ V₂} (p : (H₁ ⊕g H₂).Walk x y) :
    ∀ a : V₂, x = Sum.inr a → ∃ b : V₂, y = Sum.inr b ∧ H₂.Reachable a b := by
  induction p with
  | nil => intro a ha; exact ⟨a, ha, .refl _⟩
  | @cons x z y hxz _ ih =>
    intro a ha
    subst ha
    rcases z with z₁ | z₂
    · cases hxz
    · obtain ⟨b, rfl, hr⟩ := ih z₂ rfl
      exact ⟨b, rfl, (SimpleGraph.sum_adj_inr.mp hxz).reachable.trans hr⟩

private theorem sum_reachable_inl_iff {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {a b : V₁} :
    (H₁ ⊕g H₂).Reachable (Sum.inl a) (Sum.inl b) ↔ H₁.Reachable a b := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h.map ⟨Sum.inl, fun h ↦ SimpleGraph.sum_adj_inl.mpr h⟩⟩
  obtain ⟨b', hb', hr⟩ := sum_walk_inl p a rfl
  exact (Sum.inl.inj hb') ▸ hr

private theorem sum_reachable_inr_iff {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {a b : V₂} :
    (H₁ ⊕g H₂).Reachable (Sum.inr a) (Sum.inr b) ↔ H₂.Reachable a b := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h.map ⟨Sum.inr, fun h ↦ SimpleGraph.sum_adj_inr.mpr h⟩⟩
  obtain ⟨b', hb', hr⟩ := sum_walk_inr p a rfl
  exact (Sum.inr.inj hb') ▸ hr

private theorem not_sum_reachable_inl_inr {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} (a : V₁) (b : V₂) :
    ¬ (H₁ ⊕g H₂).Reachable (Sum.inl a) (Sum.inr b) := by
  rintro ⟨p⟩
  obtain ⟨_, hbot, -⟩ := sum_walk_inl p a rfl
  cases hbot

private def connectedComponentEquivSum {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) :
    H₁.ConnectedComponent ⊕ H₂.ConnectedComponent ≃ (H₁ ⊕g H₂).ConnectedComponent where
  toFun := Sum.elim
    (SimpleGraph.ConnectedComponent.map ⟨Sum.inl, fun h ↦ SimpleGraph.sum_adj_inl.mpr h⟩)
    (SimpleGraph.ConnectedComponent.map ⟨Sum.inr, fun h ↦ SimpleGraph.sum_adj_inr.mpr h⟩)
  invFun := Quot.lift
    (Sum.elim (fun v₁ ↦ Sum.inl (H₁.connectedComponentMk v₁))
      (fun v₂ ↦ Sum.inr (H₂.connectedComponentMk v₂)))
    (fun x y h ↦ by
      rcases x with a | a <;> rcases y with b | b
      · exact congrArg Sum.inl
          (SimpleGraph.ConnectedComponent.eq.mpr (sum_reachable_inl_iff.mp h))
      · exact False.elim (not_sum_reachable_inl_inr a b h)
      · exact False.elim (not_sum_reachable_inl_inr b a h.symm)
      · exact congrArg Sum.inr
          (SimpleGraph.ConnectedComponent.eq.mpr (sum_reachable_inr_iff.mp h)))
  left_inv := by
    rintro (C | C) <;> refine C.ind fun v ↦ rfl
  right_inv := by
    refine SimpleGraph.ConnectedComponent.ind fun x ↦ ?_
    cases x <;> rfl

private theorem sum_comp_max_sum {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [Fintype H₁.ConnectedComponent] [Fintype H₂.ConnectedComponent]
    [Fintype (H₁ ⊕g H₂).ConnectedComponent]
    (hF₁ : ∀ C : H₁.ConnectedComponent, Fintype C.supp)
    (hF₂ : ∀ C : H₂.ConnectedComponent, Fintype C.supp)
    (hF : ∀ C : (H₁ ⊕g H₂).ConnectedComponent, Fintype C.supp) :
    (∑ C : (H₁ ⊕g H₂).ConnectedComponent, max 2 (@Fintype.card C.supp (hF C))) =
      (∑ C : H₁.ConnectedComponent, max 2 (@Fintype.card C.supp (hF₁ C))) +
        (∑ C : H₂.ConnectedComponent, max 2 (@Fintype.card C.supp (hF₂ C))) := by
  let inlH : H₁ →g H₁ ⊕g H₂ := ⟨Sum.inl, fun h ↦ SimpleGraph.sum_adj_inl.mpr h⟩
  let inrH : H₂ →g H₁ ⊕g H₂ := ⟨Sum.inr, fun h ↦ SimpleGraph.sum_adj_inr.mpr h⟩
  have hcard₁ : ∀ C₁ : H₁.ConnectedComponent,
      @Fintype.card (SimpleGraph.ConnectedComponent.map inlH C₁).supp (hF _) =
        @Fintype.card C₁.supp (hF₁ C₁) := by
    intro C₁
    revert C₁
    refine SimpleGraph.ConnectedComponent.ind fun a ↦ ?_
    refine @Fintype.card_congr _ _ (hF _) (hF₁ _)
      { toFun := fun y ↦
          match hy : y.1 with
          | Sum.inl b => ⟨b, by
              have hm := y.2
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm
              have hm' : (H₁ ⊕g H₂).connectedComponentMk y.1 =
                  (H₁ ⊕g H₂).connectedComponentMk (Sum.inl a) :=
                hm.trans (SimpleGraph.ConnectedComponent.map_mk inlH a)
              rw [hy, SimpleGraph.ConnectedComponent.eq, sum_reachable_inl_iff] at hm'
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
              exact hm'⟩
          | Sum.inr b => False.elim (by
              have hm := y.2
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm
              have hm' : (H₁ ⊕g H₂).connectedComponentMk y.1 =
                  (H₁ ⊕g H₂).connectedComponentMk (Sum.inl a) :=
                hm.trans (SimpleGraph.ConnectedComponent.map_mk inlH a)
              rw [hy, SimpleGraph.ConnectedComponent.eq] at hm'
              exact not_sum_reachable_inl_inr a b hm'.symm)
        invFun := fun x ↦ ⟨Sum.inl x.1, by
          have hm := x.2
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
            SimpleGraph.ConnectedComponent.map_mk,
            SimpleGraph.ConnectedComponent.eq]
          exact sum_reachable_inl_iff.mpr (SimpleGraph.ConnectedComponent.eq.mp hm)⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          rcases v with b | b
          · exact Subtype.ext rfl
          · have hm := hv
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm
            have hm' : (H₁ ⊕g H₂).connectedComponentMk (Sum.inr b) =
                (H₁ ⊕g H₂).connectedComponentMk (Sum.inl a) :=
              hm.trans (SimpleGraph.ConnectedComponent.map_mk inlH a)
            rw [SimpleGraph.ConnectedComponent.eq] at hm'
            exact False.elim (not_sum_reachable_inl_inr a b hm'.symm)
        right_inv := fun _ ↦ Subtype.ext rfl }
  have hcard₂ : ∀ C₂ : H₂.ConnectedComponent,
      @Fintype.card (SimpleGraph.ConnectedComponent.map inrH C₂).supp (hF _) =
        @Fintype.card C₂.supp (hF₂ C₂) := by
    intro C₂
    revert C₂
    refine SimpleGraph.ConnectedComponent.ind fun a ↦ ?_
    refine @Fintype.card_congr _ _ (hF _) (hF₂ _)
      { toFun := fun y ↦
          match hy : y.1 with
          | Sum.inr b => ⟨b, by
              have hm := y.2
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm
              have hm' : (H₁ ⊕g H₂).connectedComponentMk y.1 =
                  (H₁ ⊕g H₂).connectedComponentMk (Sum.inr a) :=
                hm.trans (SimpleGraph.ConnectedComponent.map_mk inrH a)
              rw [hy, SimpleGraph.ConnectedComponent.eq, sum_reachable_inr_iff] at hm'
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
              exact hm'⟩
          | Sum.inl b => False.elim (by
              have hm := y.2
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm
              have hm' : (H₁ ⊕g H₂).connectedComponentMk y.1 =
                  (H₁ ⊕g H₂).connectedComponentMk (Sum.inr a) :=
                hm.trans (SimpleGraph.ConnectedComponent.map_mk inrH a)
              rw [hy, SimpleGraph.ConnectedComponent.eq] at hm'
              exact not_sum_reachable_inl_inr b a hm')
        invFun := fun x ↦ ⟨Sum.inr x.1, by
          have hm := x.2
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
            SimpleGraph.ConnectedComponent.map_mk,
            SimpleGraph.ConnectedComponent.eq]
          exact sum_reachable_inr_iff.mpr (SimpleGraph.ConnectedComponent.eq.mp hm)⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          rcases v with b | b
          · have hm := hv
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm
            have hm' : (H₁ ⊕g H₂).connectedComponentMk (Sum.inl b) =
                (H₁ ⊕g H₂).connectedComponentMk (Sum.inr a) :=
              hm.trans (SimpleGraph.ConnectedComponent.map_mk inrH a)
            rw [SimpleGraph.ConnectedComponent.eq] at hm'
            exact False.elim (not_sum_reachable_inl_inr b a hm')
          · exact Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.sum_equiv (connectedComponentEquivSum H₁ H₂) _ _ (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  dsimp only [connectedComponentEquivSum, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · exact Finset.sum_congr rfl fun C₁ _ ↦ congrArg (max 2) (hcard₁ C₁)
  · exact Finset.sum_congr rfl fun C₂ _ ↦ congrArg (max 2) (hcard₂ C₂)

private theorem combThreshold_add_clique_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S₀ : Set V) [Fintype S₀] (K : Finset V) (hdisj : ∀ x ∈ K, x ∉ S₀)
    (hK_ne : K.Nonempty) (hK_cl : G.IsClique (K : Set V))
    (hno : ∀ u ∈ K, ∀ w ∈ S₀, ¬ G.Adj u w) :
    combThreshold (G.induce S₀) + max 2 K.card ≤ combThreshold G := by
  classical
  obtain ⟨T₀, hT₀⟩ := exists_finset_combThreshold_eq (G.induce S₀)
  let T : Finset V := T₀.map ⟨Subtype.val, Subtype.coe_injective⟩ ∪ K
  let G_T0 := (G.induce S₀).induce (T₀ : Set S₀)
  let G_K := G.induce (K : Set V)
  let G_T := G.induce (T : Set V)
  let _ : Fintype G_T0.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype G_K.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype G_T.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (G_T0 ⊕g G_K).ConnectedComponent := Fintype.ofFinite _
  let hF0 : ∀ C : G_T0.ConnectedComponent, Fintype C.supp := fun _ ↦ Fintype.ofFinite _
  let hFK : ∀ C : G_K.ConnectedComponent, Fintype C.supp := fun _ ↦ Fintype.ofFinite _
  let hFT : ∀ C : G_T.ConnectedComponent, Fintype C.supp := fun _ ↦ Fintype.ofFinite _
  let hFS : ∀ C : (G_T0 ⊕g G_K).ConnectedComponent, Fintype C.supp :=
    fun _ ↦ Fintype.ofFinite _
  let toFun : (↥(T₀ : Set S₀) ⊕ ↥(K : Set V)) → ↥(T : Set V) :=
    Sum.elim
      (fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩))⟩)
      (fun x ↦ ⟨x.1, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp x.2))⟩)
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · rintro (a | a) (b | b) h
      · dsimp only [toFun, Sum.elim_inl] at h
        have h' : a.1.1 = b.1.1 := Subtype.mk.inj h
        exact congrArg Sum.inl (Subtype.ext (Subtype.ext h'))
      · dsimp only [toFun, Sum.elim_inl, Sum.elim_inr] at h
        have h' : a.1.1 = b.1 := congrArg Subtype.val h
        exact False.elim (hdisj b.1 (Finset.mem_coe.mp b.2) (h' ▸ a.1.2))
      · dsimp only [toFun, Sum.elim_inl, Sum.elim_inr] at h
        have h' : a.1 = b.1.1 := congrArg Subtype.val h
        exact False.elim (hdisj a.1 (Finset.mem_coe.mp a.2) (h'.symm ▸ b.1.2))
      · dsimp only [toFun, Sum.elim_inr] at h
        have h' : a.1 = b.1 := Subtype.mk.inj h
        exact congrArg Sum.inr (Subtype.ext h')
    · intro y
      rcases Finset.mem_union.mp (Finset.mem_coe.mp y.2) with hy | hy
      · obtain ⟨x₀, hx₀, hxy⟩ := Finset.mem_map.mp hy
        exact ⟨Sum.inl ⟨x₀, Finset.mem_coe.mpr hx₀⟩, Subtype.ext hxy⟩
      · exact ⟨Sum.inr ⟨y.1, Finset.mem_coe.mpr hy⟩, Subtype.ext rfl⟩
  let e : (G_T0 ⊕g G_K) ≃g G_T :=
    { toEquiv := Equiv.ofBijective toFun hbij
      map_rel_iff' := by
        rintro (a | a) (b | b)
        · exact Iff.rfl
        · refine ⟨fun h ↦ False.elim (hno b.1 (Finset.mem_coe.mp b.2) a.1.1 a.1.2 h.symm),
            fun h ↦ by simp at h⟩
        · refine ⟨fun h ↦ False.elim (hno a.1 (Finset.mem_coe.mp a.2) b.1.1 b.1.2 h),
            fun h ↦ by simp at h⟩
        · exact Iff.rfl }
  have hiso : (∑ C : (G_T0 ⊕g G_K).ConnectedComponent, max 2 (@Fintype.card C.supp (hFS C))) =
      ∑ C : G_T.ConnectedComponent, max 2 (@Fintype.card C.supp (hFT C)) := by
    refine Fintype.sum_equiv e.connectedComponentEquiv _ _ fun C ↦ ?_
    exact congrArg (max 2) (@Fintype.card_congr C.supp (e.connectedComponentEquiv C).supp
      (hFS C) (hFT _) (C.isoEquivSupp e))
  have hsum := sum_comp_max_sum G_T0 G_K hF0 hFK hFS
  obtain ⟨u₀, hu₀⟩ := hK_ne
  let c₀ : G_K.ConnectedComponent := G_K.connectedComponentMk ⟨u₀, Finset.mem_coe.mpr hu₀⟩
  have hc₀_uniq : ∀ C : G_K.ConnectedComponent, C = c₀ :=
    SimpleGraph.ConnectedComponent.ind fun x ↦ by
      rw [SimpleGraph.ConnectedComponent.eq]
      by_cases hx : x.1 = u₀
      · have heq : x = ⟨u₀, Finset.mem_coe.mpr hu₀⟩ := Subtype.ext hx
        rw [heq]
      · exact SimpleGraph.Adj.reachable
          (show G_K.Adj x ⟨u₀, Finset.mem_coe.mpr hu₀⟩ from
            hK_cl (Finset.mem_coe.mp x.2) (Finset.mem_coe.mpr hu₀) hx)
  have hc₀_equiv : c₀.supp ≃ K :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mp x.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1, Finset.mem_coe.mpr x.2⟩, by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact hc₀_uniq _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hc₀_card : @Fintype.card c₀.supp (hFK c₀) = K.card := by
    rw [@Fintype.card_congr _ _ (hFK c₀) inferInstance hc₀_equiv, Fintype.card_coe]
  have hK_sum : (∑ C : G_K.ConnectedComponent, max 2 (@Fintype.card C.supp (hFK C))) =
      max 2 K.card := by
    rw [Finset.sum_eq_single c₀]
    · exact congrArg (max 2) hc₀_card
    · intro C _ hne; exact False.elim (hne (hc₀_uniq C))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ c₀))
  have hT_le := le_combThreshold_of_finset G T hFT
  rw [← hiso, hsum, hT₀ hF0, hK_sum] at hT_le
  exact hT_le

end CombThresholdHelpers

/-! ### 2. Graphs with a 2-Factor (`\label{thm:2fac}`) -/

section TwoFactor

private theorem combThreshold_le_card_of_isRegularOfDegree_two {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hreg : ∀ v : V, (H.neighborSet v).encard = 2) :
    combThreshold H ≤ Fintype.card V := by
  classical
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  have hdeg : ∀ v : V, H.degree v = 2 := fun v ↦ by
    have henc := hreg v
    rw [H.encard_neighborSet v] at henc
    exact Nat.cast_injective henc
  obtain ⟨S, hS⟩ := exists_finset_combThreshold_eq H
  let G_S := H.induce (S : Set V)
  let _ : Fintype G_S.ConnectedComponent := Fintype.ofFinite _
  let hFS : ∀ C : G_S.ConnectedComponent, Fintype C.supp := fun _ ↦ Fintype.ofFinite _
  let Iso : Finset V := S.filter (fun u ↦ ∀ w ∈ S, ¬ H.Adj u w)
  have hcomp_le : ∀ C : G_S.ConnectedComponent,
      max 2 (@Fintype.card C.supp (hFS C)) ≤
        @Fintype.card C.supp (hFS C) + ∑ u : C.supp, (if u.1.1 ∈ Iso then 1 else 0) := by
    intro C
    by_cases hcard : @Fintype.card C.supp (hFS C) ≤ 1
    · obtain ⟨⟨u, hu⟩, huC⟩ := C.nonempty_supp
      have hu_iso : u ∈ Iso := by
        rw [Finset.mem_filter]
        refine ⟨hu, fun w hw hadj ↦ ?_⟩
        have hwC : (⟨w, hw⟩ : ↥(S : Set V)) ∈ C.supp := C.mem_supp_of_adj_mem_supp huC hadj
        have hsub : Subsingleton C.supp :=
          (@Fintype.card_le_one_iff_subsingleton C.supp (hFS C)).mp hcard
        have heq : (⟨⟨w, hw⟩, hwC⟩ : C.supp) = ⟨⟨u, hu⟩, huC⟩ := Subsingleton.elim _ _
        exact H.ne_of_adj hadj (congrArg (fun p : C.supp ↦ p.1.1) heq).symm
      let x₀ : C.supp := ⟨⟨u, hu⟩, huC⟩
      have hsum_ge : 1 ≤ ∑ x : C.supp, (if x.1.1 ∈ Iso then 1 else 0) := by
        calc
          1 = if x₀.1.1 ∈ Iso then 1 else 0 := by simp [x₀, hu_iso]
          _ ≤ ∑ x : C.supp, (if x.1.1 ∈ Iso then 1 else 0) :=
            Finset.single_le_sum (f := fun x : C.supp ↦ if x.1.1 ∈ Iso then 1 else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀)
      have hcard_pos : 1 ≤ @Fintype.card C.supp (hFS C) :=
        (@Fintype.card_pos_iff C.supp (hFS C)).mpr ⟨⟨⟨u, hu⟩, huC⟩⟩
      have hcard_eq : @Fintype.card C.supp (hFS C) = 1 := le_antisymm hcard hcard_pos
      omega
    · have hcard2 : 2 ≤ @Fintype.card C.supp (hFS C) := by omega
      rw [Nat.max_eq_right hcard2]
      exact Nat.le_add_right _ _
  have hiso_sum :
      (∑ C : G_S.ConnectedComponent, ∑ u : C.supp, (if u.1.1 ∈ Iso then 1 else 0)) =
        Iso.card := by
    let _ : Fintype (S : Set V) := FinsetCoe.fintype S
    calc
      (∑ C : G_S.ConnectedComponent, ∑ u : C.supp, (if u.1.1 ∈ Iso then 1 else 0)) =
          ∑ C : G_S.ConnectedComponent, ∑ u : C, (if u.1.1 ∈ Iso then 1 else 0) := by
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ ↦ rfl)
      _ = ∑ p : (Σ C : G_S.ConnectedComponent, C), (if p.2.1.1 ∈ Iso then 1 else 0) :=
        (Fintype.sum_sigma (fun p : (Σ C : G_S.ConnectedComponent, C) ↦
          if p.2.1.1 ∈ Iso then 1 else 0)).symm
      _ = ∑ x : ↥(S : Set V), (if x.1 ∈ Iso then 1 else 0) := by
        symm
        exact Fintype.sum_equiv G_S.verticesEquivSigmaConnectedComponent _ _ (fun _ ↦ rfl)
      _ = ∑ u ∈ S, (if u ∈ Iso then 1 else 0) := by
        symm
        exact Finset.sum_bij (fun u hu ↦ ⟨u, Finset.mem_coe.mpr hu⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun x _ ↦ ⟨x.1, Finset.mem_coe.mp x.2, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
      _ = Iso.card := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.card_eq_sum_ones]
  have hdouble : 2 * Iso.card ≤ 2 * Sᶜ.card := by
    have hL : (∑ u ∈ Iso, ∑ v ∈ Sᶜ, (if H.Adj u v then 1 else 0)) = 2 * Iso.card := by
      calc
        (∑ u ∈ Iso, ∑ v ∈ Sᶜ, (if H.Adj u v then 1 else 0)) =
            ∑ u ∈ Iso, (Sᶜ.filter (fun v ↦ H.Adj u v)).card := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.card_filter]
        _ = ∑ u ∈ Iso, H.degree u := by
          refine Finset.sum_congr rfl fun u hu ↦ congrArg Finset.card ?_
          ext v
          simp only [Finset.mem_filter, Finset.mem_compl, SimpleGraph.mem_neighborFinset]
          exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨fun hvS ↦ (Finset.mem_filter.mp hu).2 v hvS hadj, hadj⟩⟩
        _ = 2 * Iso.card := by
          simp [hdeg, mul_comm]
    have hR : (∑ v ∈ Sᶜ, ∑ u ∈ Iso, (if H.Adj u v then 1 else 0)) ≤ 2 * Sᶜ.card := by
      calc
        (∑ v ∈ Sᶜ, ∑ u ∈ Iso, (if H.Adj u v then 1 else 0)) =
            ∑ v ∈ Sᶜ, (Iso.filter (fun u ↦ H.Adj v u)).card := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.card_filter]
          exact Finset.sum_congr rfl fun u _ ↦ by simp only [H.adj_comm u v]
        _ ≤ ∑ v ∈ Sᶜ, H.degree v := by
          refine Finset.sum_le_sum fun v _ ↦ Finset.card_le_card fun u hu ↦ ?_
          rw [SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp hu).2
        _ = 2 * Sᶜ.card := by
          simp [hdeg, mul_comm]
    rw [← hL, Finset.sum_comm]
    exact hR
  have hiso_le : Iso.card ≤ Sᶜ.card := by omega
  have hsum_bound :
      (∑ C : G_S.ConnectedComponent, max 2 (@Fintype.card C.supp (hFS C))) ≤
        (∑ C : G_S.ConnectedComponent, @Fintype.card C.supp (hFS C)) +
          ∑ C : G_S.ConnectedComponent, ∑ u : C.supp, (if u.1.1 ∈ Iso then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun C _ ↦ hcomp_le C
  rw [sum_comp_card_eq H S hFS, hiso_sum, hS hFS] at hsum_bound
  have hcard_split : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  omega

/-- **Theorem 5.7 (`\label{thm:2fac}`, `diagNu` form)**: if `G` admits a $2$-factor `H`
(`G.IsKFactor H 2`), then `diagNu G K k = Fintype.card V * (k - 1)` for every `1 ≤ k`. -/
theorem diagNu_of_isKFactor_two {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hH : G.IsKFactor H 2) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = Fintype.card V * (k - 1) := by
  refine le_antisymm ?_ (card_mul_pred_le_diagNu G K hk)
  have h1 : diagNu G K k ≤ diagNu H K k := diagNu_anti K hH.le hk
  rw [diagNu_eq_combThreshold_mul_pred H K hk] at h1
  exact h1.trans (Nat.mul_le_mul_right (k - 1)
    (combThreshold_le_card_of_isRegularOfDegree_two hH.encard_neighborSet))

/-- **Theorem 5.7 (`\label{thm:2fac}`)**: if `G` admits a $2$-factor `H` (`G.IsKFactor H 2`), then
$c_G(\mathfrak{m}) = |V|$. -/
theorem diagFThreshold_of_isKFactor_two {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hH : G.IsKFactor H 2) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = (Fintype.card V : ℝ) :=
  diagFThreshold_eq_of_diagNu_eq G K (fun hk ↦ diagNu_of_isKFactor_two hH K hk)

/-- Existential $2$-factor version of `diagNu_of_isKFactor_two`. -/
theorem diagNu_of_exists_isKFactor_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfac : ∃ H : SimpleGraph V, G.IsKFactor H 2) (K : Type*) [CommRing K] [Nontrivial K]
    {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = Fintype.card V * (k - 1) := by
  obtain ⟨H, hH⟩ := hfac
  exact diagNu_of_isKFactor_two hH K hk

/-- Existential $2$-factor version of `diagFThreshold_of_isKFactor_two` (`\label{thm:2fac}`). -/
theorem diagFThreshold_of_exists_isKFactor_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfac : ∃ H : SimpleGraph V, G.IsKFactor H 2) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = (Fintype.card V : ℝ) := by
  obtain ⟨H, hH⟩ := hfac
  exact diagFThreshold_of_isKFactor_two hH K

private theorem cycleGraph_encard_neighborSet {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ((SimpleGraph.cycleGraph n).neighborSet v).encard = 2 := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm] at hm
  subst hm
  have h2val : (2 : Fin (m + 3)).val = 2 := by
    change 2 % (m + 3) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have hne : v + (1 : Fin (m + 3)) ≠ v - (1 : Fin (m + 3)) := by
    intro h
    have h2 : (2 : Fin (m + 3)) = 0 := by
      calc
        (2 : Fin (m + 3)) = (1 : Fin (m + 3)) + 1 := Fin.ext (by
          change 2 % (m + 3) = (1 % (m + 3) + 1 % (m + 3)) % (m + 3)
          simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega),
            Nat.mod_eq_of_lt (show 2 < m + 3 by omega)])
        _ = (v + 1) - (v - 1) := by abel
        _ = (v - 1) - (v - 1) := by rw [h]
        _ = 0 := sub_self _
    have hv := congrArg Fin.val h2
    rw [h2val, Fin.val_zero] at hv
    omega
  have hset : (SimpleGraph.cycleGraph (m + 3)).neighborSet v =
      {v + (1 : Fin (m + 3)), v - (1 : Fin (m + 3))} := by
    ext w
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · right; rw [sub_eq_iff_eq_add.mp h]; abel
      · left; rw [sub_eq_iff_eq_add.mp h]; abel
    · rintro (rfl | rfl)
      · right; abel
      · left; abel
  rw [hset, Set.encard_pair hne]

/-- **Theorem 5.7 (`\label{thm:2fac}`, spanning cycle union form)**: if `G` is spanned by a
disjoint family of cycles `cycleGraph (len i)` (`3 ≤ len i`) via an equivalence
`e : (Σ i : ι, Fin (len i)) ≃ V` preserving cycle adjacency, then
`diagNu G K k = Fintype.card V * (k - 1)` for every `1 ≤ k`. -/
theorem diagNu_of_spanning_cycles {V ι : Type*} [Fintype V] (G : SimpleGraph V) (len : ι → ℕ)
    (hlen : ∀ i : ι, 3 ≤ len i) (e : (Σ i : ι, Fin (len i)) ≃ V)
    (hadj : ∀ (i : ι) (a b : Fin (len i)),
      (SimpleGraph.cycleGraph (len i)).Adj a b → G.Adj (e ⟨i, a⟩) (e ⟨i, b⟩))
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = Fintype.card V * (k - 1) := by
  let H : SimpleGraph V :=
    { Adj := fun u v ↦
        ∃ i : ι, ∃ a b : Fin (len i),
          e ⟨i, a⟩ = u ∧ e ⟨i, b⟩ = v ∧ (SimpleGraph.cycleGraph (len i)).Adj a b
      symm := ⟨fun _ _ ⟨i, a, b, ha, hb, h⟩ ↦ ⟨i, b, a, hb, ha, h.symm⟩⟩
      loopless := ⟨fun _ ⟨i, a, b, ha, hb, h⟩ ↦
        (SimpleGraph.cycleGraph (len i)).ne_of_adj h
          (Sigma.mk.inj_iff.mp (e.injective (ha.trans hb.symm)) |>.2 |> eq_of_heq)⟩ }
  have hH : G.IsKFactor H 2 := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rintro u v ⟨i, a, b, rfl, rfl, h⟩
      exact hadj i a b h
    · obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective v
      let toH : (SimpleGraph.cycleGraph (len i)).neighborSet a → H.neighborSet (e ⟨i, a⟩) :=
        fun b ↦ ⟨e ⟨i, b.1⟩, i, a, b.1, rfl, rfl, b.2⟩
      have hbij_toH : Function.Bijective toH := by
        refine ⟨fun b₁ b₂ h ↦ ?_, fun ⟨w, j, a', b', ha', hb', h⟩ ↦ ?_⟩
        · have hinj := Sigma.mk.inj_iff.mp (e.injective (congrArg Subtype.val h))
          exact Subtype.ext (eq_of_heq hinj.2)
        · have hinj := Sigma.mk.inj_iff.mp (e.injective ha')
          obtain rfl : j = i := hinj.1
          have ha_eq : a' = a := eq_of_heq hinj.2
          subst ha_eq
          exact ⟨⟨b', h⟩, Subtype.ext hb'⟩
      have hbij := Equiv.ofBijective toH hbij_toH
      rw [← ENat.card_coe_set_eq, ← ENat.card_congr hbij, ENat.card_coe_set_eq]
      exact cycleGraph_encard_neighborSet (hlen i) a
  exact diagNu_of_isKFactor_two hH K hk

/-- **Theorem 5.7 (`\label{thm:2fac}`, spanning cycle union form)**: $c_G(\mathfrak{m}) = |V|$ for
any graph spanned by disjoint cycles of length $\ge 3$. -/
theorem diagFThreshold_of_spanning_cycles {V ι : Type*} [Fintype V] (G : SimpleGraph V)
    (len : ι → ℕ) (hlen : ∀ i : ι, 3 ≤ len i) (e : (Σ i : ι, Fin (len i)) ≃ V)
    (hadj : ∀ (i : ι) (a b : Fin (len i)),
      (SimpleGraph.cycleGraph (len i)).Adj a b → G.Adj (e ⟨i, a⟩) (e ⟨i, b⟩))
    (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = (Fintype.card V : ℝ) :=
  diagFThreshold_eq_of_diagNu_eq G K
    (fun hk ↦ diagNu_of_spanning_cycles G len hlen e hadj K hk)

/-- Hamiltonian graph corollary of Theorem 5.7 (`\label{thm:2fac}`): if `3 ≤ Fintype.card V` and
`f : SimpleGraph.cycleGraph (Fintype.card V) →g G` is bijective, then
`diagNu G K k = Fintype.card V * (k - 1)` for `1 ≤ k`. -/
theorem diagNu_of_hamiltonian_cycle {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V)
    (hham : ∃ f : SimpleGraph.cycleGraph (Fintype.card V) →g G, Function.Bijective f)
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = Fintype.card V * (k - 1) := by
  obtain ⟨f, hbij⟩ := hham
  let e : (Σ _ : Unit, Fin (Fintype.card V)) ≃ V :=
    { toFun := fun p ↦ f p.2
      invFun := fun v ↦ ⟨(), (Equiv.ofBijective f hbij).symm v⟩
      left_inv := fun ⟨(), a⟩ ↦ by simp
      right_inv := fun v ↦ (Equiv.ofBijective f hbij).right_inv v }
  exact diagNu_of_spanning_cycles G (fun _ ↦ Fintype.card V) (fun _ ↦ hcard) e
    (fun _ a b hab ↦ f.map_rel hab) K hk

/-- Hamiltonian graph corollary of Theorem 5.7 (`\label{thm:2fac}`): $c_G(\mathfrak{m}) = |V|$. -/
theorem diagFThreshold_of_hamiltonian_cycle {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V)
    (hham : ∃ f : SimpleGraph.cycleGraph (Fintype.card V) →g G, Function.Bijective f)
    (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = (Fintype.card V : ℝ) :=
  diagFThreshold_eq_of_diagNu_eq G K
    (fun hk ↦ diagNu_of_hamiltonian_cycle G hcard hham K hk)

end TwoFactor

/-! ### 3. The Petersen Graph Example (`Block.tex`, Figure `\ref{fig:pet}`) -/

section PetersenGraph

/-- Canonical $2$-factor of `SimpleGraph.petersenGraph` consisting of the outer $5$-cycle
`(·, false)` and inner $5$-star `(·, true)`. -/
def petersenTwoFactor : SimpleGraph (Fin 5 × Bool) where
  Adj x y := x.2 = y.2 ∧ SimpleGraph.petersenGraph.Adj x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ SimpleGraph.petersenGraph.loopless.irrefl x h.2⟩

private instance instDecidableRelPetersenTwoFactor : DecidableRel petersenTwoFactor.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- `petersenTwoFactor` is a $2$-factor of `SimpleGraph.petersenGraph`. -/
theorem isKFactor_two_petersenGraph :
    SimpleGraph.petersenGraph.IsKFactor petersenTwoFactor 2 := by
  rw [SimpleGraph.isKFactor_iff_isRegularOfDegree]
  refine ⟨fun _ _ h ↦ h.2, fun x ↦ ?_⟩
  rcases x with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- Canonical $1$-factor (spokes matching) `fun x ↦ (x.1, !x.2)` of `SimpleGraph.petersenGraph`. -/
theorem petersenOneFactor :
    SimpleGraph.petersenGraph.IsOneFactor (fun x : Fin 5 × Bool ↦ (x.1, !x.2)) := by
  refine ⟨fun x ↦ by simp, fun x ↦ ?_⟩
  rcases x with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- The Petersen graph admits a perfect matching (the $5$ spoke edges). -/
theorem exists_isPerfectMatching_petersenGraph :
    ∃ M : SimpleGraph.petersenGraph.Subgraph, M.IsPerfectMatching :=
  ⟨petersenOneFactor.toSubgraph, petersenOneFactor.isPerfectMatching_toSubgraph⟩

/-- Exact $v$-function of the Petersen graph: $v_G(k) = 10(k - 1)$ for every `1 ≤ k`. -/
theorem diagNu_petersenGraph (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu SimpleGraph.petersenGraph K k = 10 * (k - 1) :=
  (diagNu_of_isKFactor_two isKFactor_two_petersenGraph K hk).trans (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool])

/-- Exact diagonal $F$-threshold of the Petersen graph: $c_G(\mathfrak{m}) = 10$. -/
theorem diagFThreshold_petersenGraph (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold SimpleGraph.petersenGraph K = 10 := by
  simpa using diagFThreshold_eq_of_diagNu_eq SimpleGraph.petersenGraph K
    (fun hk ↦ diagNu_petersenGraph K hk)

end PetersenGraph

/-! ### 4. Whisker Lemma (`\label{lem:whi}`) -/

section WhiskerLemma

/-- Equivalence between `G.neighborSet u = {v}` and `G.degree u = 1 ∧ G.Adj u v`. -/
theorem neighborSet_eq_singleton_iff_degree_eq_one_and_adj {V : Type*} {G : SimpleGraph V}
    {u v : V} [Fintype (G.neighborSet u)] :
    G.neighborSet u = {v} ↔ G.degree u = 1 ∧ G.Adj u v := by
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one]
  constructor
  · intro h
    refine ⟨⟨v, ?_⟩, ?_⟩
    · ext z
      rw [G.mem_neighborFinset, Finset.mem_singleton, ← G.mem_neighborSet, h, Set.mem_singleton_iff]
    · rw [← G.mem_neighborSet, h]
      exact Set.mem_singleton v
  · rintro ⟨⟨w, hw⟩, hadj⟩
    have hv_fin : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
    rw [hw, Finset.mem_singleton] at hv_fin
    subst hv_fin
    ext z
    rw [G.mem_neighborSet, ← G.mem_neighborFinset, hw, Finset.mem_singleton, Set.mem_singleton_iff]

/-- Upper bound `diagNu G K k ≤ diagNu (G.induce ({u, v}ᶜ : Set V)) K k + 2 * (k - 1)` when `u`
and `v` are distinct adjacent vertices in `G`. -/
theorem diagNu_le_induce_compl_pair_add_two {V : Type*} [Finite V] (G : SimpleGraph V)
    {u v : V} (hadj : G.Adj u v) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ}
    (hk : 1 ≤ k) :
    diagNu G K k ≤ diagNu (G.induce ({u, v}ᶜ : Set V)) K k + 2 * (k - 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S₀ : Set V := ({u, v}ᶜ : Set V)
  let _ : Fintype S₀ := Fintype.ofFinite S₀
  let fFun : S₀ ⊕ Fin 2 → V := Sum.elim Subtype.val ![u, v]
  have hf_inj : Function.Injective fFun := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · fin_cases b
      · change a.1 = u at h; exact False.elim (a.2 (by simp [h]))
      · change a.1 = v at h; exact False.elim (a.2 (by simp [h]))
    · fin_cases a
      · change u = b.1 at h; exact False.elim (b.2 (by simp [h]))
      · change v = b.1 at h; exact False.elim (b.2 (by simp [h]))
    · fin_cases a <;> fin_cases b
      · rfl
      · change u = v at h; exact False.elim (G.ne_of_adj hadj h)
      · change v = u at h; exact False.elim (G.ne_of_adj hadj h.symm)
      · rfl
  let f : (G.induce S₀ ⊕g (⊤ : SimpleGraph (Fin 2))) →g G :=
    { toFun := fFun
      map_rel' := by
        rintro (a | a) (b | b) hab
        · exact hab
        · cases hab
        · cases hab
        · fin_cases a <;> fin_cases b
          · exact False.elim (hab rfl)
          · exact hadj
          · exact hadj.symm
          · exact False.elim (hab rfl) }
  have hcard : Fintype.card (S₀ ⊕ Fin 2) = Fintype.card V := by
    have hsurj : Function.Surjective fFun := by
      intro w
      by_cases hwu : w = u
      · exact ⟨Sum.inr 0, by simp [fFun, hwu]⟩
      · by_cases hwv : w = v
        · exact ⟨Sum.inr 1, by simp [fFun, hwv]⟩
        · exact ⟨Sum.inl ⟨w, by simp [S₀, hwu, hwv]⟩, rfl⟩
    exact Fintype.card_of_bijective ⟨hf_inj, hsurj⟩
  have hle := diagNu_le_of_injective_hom f hf_inj K hk
  rw [hcard, Nat.sub_self, mul_zero, zero_mul, add_zero, diagNu_sum _ _ K hk,
    diagNu_top_fin_two K hk] at hle
  exact hle

/-- **Whisker Lemma (`\label{lem:whi}`, `combThreshold` form)**: if `u` is a free vertex whose
unique neighbor in `G` is `v` (`G.neighborSet u = {v}`), then
`combThreshold G = combThreshold (G.induce ({u, v}ᶜ : Set V)) + 2`. -/
theorem combThreshold_whisker {V : Type*} [Fintype V] (G : SimpleGraph V) {u v : V}
    (hwhi : G.neighborSet u = {v}) [Fintype ({u, v}ᶜ : Set V)] :
    combThreshold G = combThreshold (G.induce ({u, v}ᶜ : Set V)) + 2 := by
  classical
  have hadj : G.Adj u v := by
    rw [← SimpleGraph.mem_neighborSet, hwhi]
    exact Set.mem_singleton v
  refine le_antisymm ?_ ?_
  · have h2 := diagNu_le_induce_compl_pair_add_two G hadj ℝ (by decide : 1 ≤ 2)
    rw [diagNu_eq_combThreshold_mul_pred G ℝ (by decide : 1 ≤ 2),
      diagNu_eq_combThreshold_mul_pred (G.induce ({u, v}ᶜ : Set V)) ℝ (by decide : 1 ≤ 2)] at h2
    omega
  · have hle := combThreshold_add_clique_le G ({u, v}ᶜ : Set V) {u}
      (fun x hx hmem ↦ by
        rw [Finset.mem_singleton] at hx
        rw [hx] at hmem
        exact hmem (Set.mem_insert u _))
      ⟨u, Finset.mem_singleton_self u⟩
      (by intro x hx y hy hne
          rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
          exact False.elim (hne (hx.trans hy.symm)))
      (fun x hx w hw hadjw ↦ by
        rw [Finset.mem_singleton] at hx
        rw [hx, ← SimpleGraph.mem_neighborSet, hwhi, Set.mem_singleton_iff] at hadjw
        rw [hadjw] at hw
        exact hw (Set.mem_insert_of_mem u (Set.mem_singleton v)))
    simpa only [Finset.card_singleton, Nat.max_eq_left (by decide : 1 ≤ 2)] using hle

/-- **Whisker Lemma (`\label{lem:whi}`, `diagNu` form)**: if `G.neighborSet u = {v}`, then
`diagNu G K k = diagNu (G.induce ({u, v}ᶜ : Set V)) K k + 2 * (k - 1)` for every `1 ≤ k`. -/
theorem diagNu_whisker {V : Type*} [Finite V] (G : SimpleGraph V) {u v : V}
    (hwhi : G.neighborSet u = {v}) (K : Type*) [CommRing K] [Nontrivial K]
    {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = diagNu (G.induce ({u, v}ᶜ : Set V)) K k + 2 * (k - 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ({u, v}ᶜ : Set V) := Fintype.ofFinite ({u, v}ᶜ : Set V)
  rw [diagNu_eq_combThreshold_mul_pred G K hk,
    diagNu_eq_combThreshold_mul_pred (G.induce ({u, v}ᶜ : Set V)) K hk,
    combThreshold_whisker G hwhi, add_mul]

/-- **Whisker Lemma (`\label{lem:whi}`)**: if `G.neighborSet u = {v}`, then
$c_G(\mathfrak{m}) = c_{G \setminus \{u, v\}}(\mathfrak{m}') + 2$. -/
theorem diagFThreshold_whisker {V : Type*} [Finite V] (G : SimpleGraph V) {u v : V}
    (hwhi : G.neighborSet u = {v}) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = diagFThreshold (G.induce ({u, v}ᶜ : Set V)) K + 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ({u, v}ᶜ : Set V) := Fintype.ofFinite ({u, v}ᶜ : Set V)
  rw [diagFThreshold_eq_combThreshold G K,
    diagFThreshold_eq_combThreshold (G.induce ({u, v}ᶜ : Set V)) K,
    combThreshold_whisker G hwhi, Nat.cast_add, Nat.cast_ofNat]

/-- Degree-$1$ formulation of `diagFThreshold_whisker`: if `G.degree u = 1` and `G.Adj u v`, then
$c_G(\mathfrak{m}) = c_{G \setminus \{u, v\}}(\mathfrak{m}') + 2$. -/
theorem diagFThreshold_whisker_of_degree_eq_one {V : Type*} [Finite V] (G : SimpleGraph V)
    {u v : V} [Fintype (G.neighborSet u)] (hdeg : G.degree u = 1) (hadj : G.Adj u v)
    (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = diagFThreshold (G.induce ({u, v}ᶜ : Set V)) K + 2 :=
  diagFThreshold_whisker G (neighborSet_eq_singleton_iff_degree_eq_one_and_adj.mpr ⟨hdeg, hadj⟩) K

end WhiskerLemma

/-! ### 5. Pendant Complete Graph $K_m$ (`\label{lem:cli}`) -/

section PendantCliqueLemma

/-- **Proposition 5.10 (`\label{lem:cli}`, `combThreshold` form)**: if `S : Set V` is a clique of
size $m \ge 3$ with a unique non-free vertex `v₀ ∈ S` (every `u ∈ S \ {v₀}` has all `G`-neighbors
in `S`), then `combThreshold (G.induce Sᶜ) + (S.ncard - 1) ≤ combThreshold G` and
`combThreshold G ≤ combThreshold (G.induce Sᶜ) + S.ncard`. -/
theorem combThreshold_pendantClique_bounds {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    [Fintype (Sᶜ : Set V)] {v₀ : V} (hv₀ : v₀ ∈ S) (hcard : 3 ≤ S.ncard) (hclique : G.IsClique S)
    (hfree : ∀ u ∈ S, u ≠ v₀ → ∀ w : V, G.Adj u w → w ∈ S) :
    combThreshold (G.induce Sᶜ) + (S.ncard - 1) ≤ combThreshold G ∧
      combThreshold G ≤ combThreshold (G.induce Sᶜ) + S.ncard := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hS_card : Fintype.card S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  refine ⟨?_, ?_⟩
  · let K : Finset V := (S \ {v₀}).toFinset
    have hK_card : K.card = S.ncard - 1 := by
      rw [← Set.ncard_eq_toFinset_card' (S \ {v₀}), Set.ncard_sdiff_singleton_of_mem hv₀]
    have hK_ge2 : 2 ≤ K.card := by omega
    have hle := combThreshold_add_clique_le G Sᶜ K
      (fun x hx hmem ↦ hmem (Set.mem_toFinset.mp hx).1)
      (Finset.card_pos.mp (by omega))
      (fun x hx y hy hne ↦ by
        dsimp only [K] at hx hy
        simp only [Finset.mem_coe, Set.mem_toFinset, Set.mem_sdiff] at hx hy
        exact hclique hx.1 hy.1 hne)
      (fun u hu w hw hadj ↦ by
        have hu' := Set.mem_toFinset.mp hu
        exact hw (hfree u hu'.1 hu'.2 w hadj))
    rwa [hK_card, Nat.max_eq_right (by omega : 2 ≤ S.ncard - 1)] at hle
  · let fFun : (Sᶜ : Set V) ⊕ S → V := Sum.elim Subtype.val Subtype.val
    have hf_inj : Function.Injective fFun := by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · dsimp only [fFun, Sum.elim_inl, Sum.elim_inr] at h
        exact False.elim (a.2 (h ▸ b.2))
      · dsimp only [fFun, Sum.elim_inl, Sum.elim_inr] at h
        exact False.elim (b.2 (h.symm ▸ a.2))
      · exact congrArg Sum.inr (Subtype.ext h)
    let f : (G.induce Sᶜ ⊕g G.induce S) →g G :=
      { toFun := fFun
        map_rel' := by
          rintro (a | a) (b | b) hab
          · exact hab
          · cases hab
          · cases hab
          · exact hab }
    have hf_surj : Function.Surjective fFun := fun w ↦ by
      by_cases hw : w ∈ S
      · exact ⟨Sum.inr ⟨w, hw⟩, rfl⟩
      · exact ⟨Sum.inl ⟨w, hw⟩, rfl⟩
    have hcard_eq : Fintype.card ((Sᶜ : Set V) ⊕ S) = Fintype.card V :=
      Fintype.card_of_bijective ⟨hf_inj, hf_surj⟩
    have hsub := diagNu_le_of_injective_hom f hf_inj ℝ (by decide : 1 ≤ 2)
    rw [hcard_eq, Nat.sub_self, mul_zero, zero_mul, add_zero, diagNu_sum _ _ ℝ (by decide)] at hsub
    have hS_ind : G.induce S = ⊤ := by
      ext a b
      simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj]
      exact ⟨fun hadj h ↦ G.ne_of_adj hadj (congrArg Subtype.val h),
        fun hne ↦ hclique a.2 b.2 (fun h ↦ hne (Subtype.ext h))⟩
    let eFin := Fintype.equivFin S
    have hS_ham : ∃ g : SimpleGraph.cycleGraph (Fintype.card S) →g G.induce S,
        Function.Bijective g := by
      refine ⟨⟨eFin.symm, fun {a b} hab ↦ ?_⟩, eFin.symm.bijective⟩
      rw [hS_ind, SimpleGraph.top_adj]
      exact eFin.symm.injective.ne ((SimpleGraph.cycleGraph _).ne_of_adj hab)
    have hS_nu : diagNu (G.induce S) ℝ 2 = Fintype.card S * (2 - 1) :=
      diagNu_of_hamiltonian_cycle (G.induce S) (by omega) hS_ham ℝ (by decide)
    rw [diagNu_eq_combThreshold_mul_pred G ℝ (by decide),
      diagNu_eq_combThreshold_mul_pred (G.induce Sᶜ) ℝ (by decide), hS_nu, hS_card] at hsub
    omega

/-- **Proposition 5.10 (`\label{lem:cli}`)**: if `S : Set V` is a clique of size $m \ge 3$ with a
unique non-free vertex `v₀ ∈ S`, then
$c_{G[S^c]}(\mathfrak{m}') + (|S| - 1) \le c_G(\mathfrak{m}) \le c_{G[S^c]}(\mathfrak{m}') + |S|$.
-/
theorem diagFThreshold_pendantClique_bounds {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V)
    {v₀ : V} (hv₀ : v₀ ∈ S) (hcard : 3 ≤ S.ncard) (hclique : G.IsClique S)
    (hfree : ∀ u ∈ S, u ≠ v₀ → ∀ w : V, G.Adj u w → w ∈ S)
    (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold (G.induce Sᶜ) K + ((S.ncard - 1 : ℕ) : ℝ) ≤ diagFThreshold G K ∧
      diagFThreshold G K ≤ diagFThreshold (G.induce Sᶜ) K + (S.ncard : ℝ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite (Sᶜ : Set V)
  obtain ⟨hlo, hhi⟩ := combThreshold_pendantClique_bounds G S hv₀ hcard hclique hfree
  rw [diagFThreshold_eq_combThreshold G K, diagFThreshold_eq_combThreshold (G.induce Sᶜ) K]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- **Proposition 5.10 (`\label{lem:cli}`, two-value form)**: in the setting of
`diagFThreshold_pendantClique_bounds`, $c_G(\mathfrak{m}) \in \{c + m - 1, c + m\}$. -/
theorem diagFThreshold_pendantClique_mem {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V)
    {v₀ : V} (hv₀ : v₀ ∈ S) (hcard : 3 ≤ S.ncard) (hclique : G.IsClique S)
    (hfree : ∀ u ∈ S, u ≠ v₀ → ∀ w : V, G.Adj u w → w ∈ S)
    (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = diagFThreshold (G.induce Sᶜ) K + ((S.ncard - 1 : ℕ) : ℝ) ∨
      diagFThreshold G K = diagFThreshold (G.induce Sᶜ) K + (S.ncard : ℝ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite (Sᶜ : Set V)
  obtain ⟨hlo, hhi⟩ := combThreshold_pendantClique_bounds G S hv₀ hcard hclique hfree
  rw [diagFThreshold_eq_combThreshold G K, diagFThreshold_eq_combThreshold (G.induce Sᶜ) K]
  have hcases : combThreshold G = combThreshold (G.induce Sᶜ) + (S.ncard - 1) ∨
      combThreshold G = combThreshold (G.induce Sᶜ) + S.ncard := by omega
  rcases hcases with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

end PendantCliqueLemma

end Papers.arxiv_2608_28083
