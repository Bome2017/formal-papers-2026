module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.LCADP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Algorithm for LCA Trees (`thm:LCA-correct`)

This module proves Theorem `thm:LCA-correct` (Section 1.2, lines 252–254; Section 3.1,
lines 758–836) of Dominik Scheder and Johannes Tantow, *Solving Stackelberg Vertex Cover on trees
using split and join* (`arXiv:2607.16078`): both the optimal revenue and an optimal pricing of the
Stackelberg Vertex Cover game on an LCA tree with arbitrary nonnegative weights `w : V → ℝ≥0` can
be computed in linear time `O(|V|)` without calling an LP solver.

## Main results

* `Papers.arxiv_2607_16078.solveLCATree_spec`: exact optimal revenue, optimal feasible pricing,
  and `≤ 4 * t.size` runtime for LCA trees with independent `P`.
* `Papers.arxiv_2607_16078.solveLCATreeGeneral_spec` (`thm:LCA-correct`): exact optimal revenue,
  optimal feasible pricing (or `⊤` when two priceable vertices are adjacent), and `≤ 6 * t.size`
  runtime for arbitrary LCA trees.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators
open Cslib.Algorithms.Lean
open SimpleGraph

section LinearTimeLCATrees

variable {V : Type*}

/-- Helper for `lcaDPAux_spec` in the fixed-price root case `x ∉ P`. -/
private lemma lcaDPAux_node_fixed_spec [DecidableEq V] {T : SimpleGraph V}
    {P : Finset V} (w : V → ℝ≥0) (x : V) (cs : List (RootedTree V))
    (hatMostOne : x ∉ P → ∀ c₁ ∈ cs, ∀ c₂ ∈ cs,
      (∃ p₁ ∈ c₁.verts, p₁ ∈ P) → (∃ p₂ ∈ c₂.verts, p₂ ∈ P) → c₁ = c₂)
    (hnd' : x ∉ cs.flatMap RootedTree.verts ∧ (cs.flatMap RootedTree.verts).Nodup)
    (hdisj : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ → ∀ v ∈ c₁.verts, v ∉ c₂.verts)
    (hnoCrossC : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ → ∀ a ∈ c₁.verts, ∀ b ∈ c₂.verts, ¬T.Adj a b)
    (hxAdjC : ∀ c ∈ cs, ∀ y ∈ c.verts, T.Adj x y ↔ y = c.root)
    (hchildIH : ∀ c ∈ cs, LCANodeSpec T P w c (lcaDPAux P w c).ret)
    (hxP : x ∉ P) :
    LCANodeSpec T P w (RootedTree.node x cs) (lcaDPAux P w (RootedTree.node x cs)).ret := by
  rw [lcaDPAux_node_notMem w hxP cs]
  have hfold : ∀ (ds : List (RootedTree V)), (∀ d ∈ ds, d ∈ cs) →
      (ds.flatMap RootedTree.verts).Nodup →
      match (lcaFoldFixed P w ds).ret.priceChild with
      | none =>
        (∀ v ∈ ds.flatMap RootedTree.verts, v ∉ P) ∧
        ((lcaFoldFixed P w ds).ret.sumMin : ℝ≥0∞) =
          boundaryVC T (ds.flatMap RootedTree.verts).toFinset (fun v => (w v : ℝ≥0∞))
            (fun _ => True) ∧
        ((lcaFoldFixed P w ds).ret.sumInc : ℝ≥0∞) =
          boundaryVC T (ds.flatMap RootedTree.verts).toFinset (fun v => (w v : ℝ≥0∞))
            (fun X => (ds.map RootedTree.root).toFinset ⊆ X)
      | some (v, a11, a10, b11, b10, revY, revN, chY, chN) =>
        v ∈ ds.flatMap RootedTree.verts ∧ v ∈ P ∧
        chY.root = v ∧ chY.sold = true ∧ chN.root = v ∧ chN.sold = false ∧
        ∃ (topS botS : Finset V) (hvBot : v ∈ botS),
          v ∈ topS ∧
          (∀ y ∈ topS, y ∈ P → y = v) ∧
          topS ∪ botS = (ds.flatMap RootedTree.verts).toFinset ∧ topS ∩ botS = {v} ∧
          (∀ a ∈ topS, ∀ b ∈ botS, T.Adj a b → a = v ∨ b = v) ∧
          (ds.map RootedTree.root).toFinset ⊆ topS ∧
          let cTop : V → ℝ≥0∞ := fun y => if y = v then 0 else (w y : ℝ≥0∞)
          (((lcaFoldFixed P w ds).ret.sumMin + a11 : ℝ≥0) : ℝ≥0∞) =
            boundaryVC T topS cTop (fun X => v ∈ X) ∧
          (((lcaFoldFixed P w ds).ret.sumMin + a10 : ℝ≥0) : ℝ≥0∞) =
            boundaryVC T topS cTop (fun X => v ∉ X) ∧
          (((lcaFoldFixed P w ds).ret.sumInc + b11 : ℝ≥0) : ℝ≥0∞) =
            boundaryVC T topS cTop (fun X => (ds.map RootedTree.root).toFinset ⊆ X ∧ v ∈ X) ∧
          coeWithTopNNReal (addNNWithTop (lcaFoldFixed P w ds).ret.sumInc b10) =
            boundaryVC T topS cTop (fun X => (ds.map RootedTree.root).toFinset ⊆ X ∧ v ∉ X) ∧
          let Tbot := inducedSubgraph T botS
          let Pbot := restrictFinset botS P
          let wbot : {y // y ∈ botS} → ℝ≥0 := fun y => w y.1
          let vBot : {y // y ∈ botS} := ⟨v, hvBot⟩
          WithBot.some (revY : ℝ≥0∞) = optRev Tbot Pbot wbot (Commitment.singletonYes vBot) ∧
          WithBot.some (revN : ℝ≥0∞) = optRev Tbot Pbot wbot (Commitment.singletonNo vBot) ∧
          chY.keys.Nodup ∧ (∀ y, y ∈ chY.keys ↔ y ∈ botS ∧ y ∈ P) ∧
          IsFeasiblePricing Tbot Pbot wbot (Commitment.singletonYes vBot)
            (fun y => chY.evalPricing 0 y.1) ∧
          revenue Pbot (fun y => chY.evalPricing 0 y.1) = revY ∧
          chN.keys.Nodup ∧ (∀ y, y ∈ chN.keys ↔ y ∈ botS ∧ y ∈ P) ∧
          IsFeasiblePricing Tbot Pbot wbot (Commitment.singletonNo vBot)
            (fun y => chN.evalPricing 0 y.1) ∧
          revenue Pbot (fun y => chN.evalPricing 0 y.1) = revN := by
    intro ds hdsSub hdsNd
    induction ds with
    | nil =>
      dsimp only
      rw [lcaFoldFixed_nil]
      simp only [List.flatMap_nil, List.toFinset_nil, List.map_nil,
        List.not_mem_nil, false_implies, implies_true, true_and]
      exact ⟨(boundaryVC_empty_eq_zero T _ _ trivial).symm,
        (boundaryVC_empty_eq_zero T _ _ (Finset.empty_subset _)).symm⟩
    | cons d rest ihrest =>
      have hdCs : d ∈ cs := hdsSub d List.mem_cons_self
      have hrestCs : ∀ e ∈ rest, e ∈ cs := fun e he => hdsSub e (List.mem_cons_of_mem _ he)
      simp only [List.flatMap_cons, List.nodup_append] at hdsNd
      have hrestSpec := ihrest hrestCs hdsNd.2.1
      dsimp only at hrestSpec
      have hdSpec := hchildIH d hdCs
      have hdisjDR : Disjoint d.verts.toFinset (rest.flatMap RootedTree.verts).toFinset := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact hdsNd.2.2 y (List.mem_toFinset.mp hy1) y (List.mem_toFinset.mp hy2) rfl
      have hnoCrossDR : ∀ a ∈ d.verts.toFinset, ∀ b ∈ (rest.flatMap RootedTree.verts).toFinset,
          ¬T.Adj a b := fun a ha b hb => by
        obtain ⟨e, heR, hbe⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hb)
        have hed : d ≠ e := fun h =>
          Finset.disjoint_left.mp hdisjDR ha (List.mem_toFinset.mpr
            (List.mem_flatMap.mpr ⟨e, heR, h ▸ List.mem_toFinset.mp ha⟩))
        exact hnoCrossC d hdCs e (hrestCs e heR) hed a (List.mem_toFinset.mp ha) b hbe
      have hScons : ((d :: rest).flatMap RootedTree.verts).toFinset =
          d.verts.toFinset ∪ (rest.flatMap RootedTree.verts).toFinset := by simp
      have hRcons : ((d :: rest).map RootedTree.root).toFinset =
          insert d.root (rest.map RootedTree.root).toFinset := by simp
      have hRrest_sub : (rest.map RootedTree.root).toFinset ⊆
          (rest.flatMap RootedTree.verts).toFinset := fun y hy => by
        obtain ⟨e, heR, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, heR, RootedTree.root_mem_verts e⟩)
      dsimp only
      rw [lcaFoldFixed_cons]
      cases hret : (lcaDPAux P w d).ret with
      | pureFixed inc exc =>
        rw [hret, LCANodeSpec_pureFixed_iff] at hdSpec
        obtain ⟨hdNoP, hinc, hexc⟩ := hdSpec
        have hminD : ((min inc exc : ℝ≥0) : ℝ≥0∞) =
            boundaryVC T d.verts.toFinset (fun y => (w y : ℝ≥0∞)) (fun _ => True) := by
          rw [ENNReal.coe_min, hinc, hexc]
          have h1 := boundaryVC_min_split T d.verts.toFinset (fun y => (w y : ℝ≥0∞))
            (fun _ => True) d.root
          rw [← h1]
          congr 1 <;> exact boundaryVC_congr_pred T _ _ fun _ _ => by simp
        cases hpc : (lcaFoldFixed P w rest).ret.priceChild with
        | none =>
          rw [hpc] at hrestSpec
          obtain ⟨hrestNoP, hrestMin, hrestInc⟩ := hrestSpec
          refine ⟨fun y hy => ?_, ?_, ?_⟩
          · simp only [List.flatMap_cons, List.mem_append] at hy
            exact hy.elim (hdNoP y) (hrestNoP y)
          · rw [hScons, ENNReal.coe_add, hminD, hrestMin,
              boundaryVC_disjoint_union T hdisjDR hnoCrossDR _ _ _ (fun _ => Iff.rfl)
                (fun _ => Iff.rfl)]
            exact boundaryVC_congr_pred T _ _ fun _ _ => by simp
          · rw [hScons, hRcons, ENNReal.coe_add, hinc, hrestInc,
              boundaryVC_disjoint_union T hdisjDR hnoCrossDR _
                (fun X => d.root ∈ X) (fun X => (rest.map RootedTree.root).toFinset ⊆ X)
                (fun X => by simp [List.mem_toFinset.mpr (RootedTree.root_mem_verts d)])
                (fun X => ⟨fun h y hy => (Finset.mem_inter.mp (h hy)).1,
                  fun h y hy => Finset.mem_inter.mpr ⟨h hy, hRrest_sub hy⟩⟩)]
            exact boundaryVC_congr_pred T _ _ fun _ _ => by simp [Finset.insert_subset_iff]
        | some tup =>
          rcases tup with ⟨v, a11, a10, b11, b10, revY, revN, chY, chN⟩
          rw [hpc] at hrestSpec
          rcases hrestSpec with ⟨hvR, hvP, hchYrt, hchYs, hchNrt, hchNs, topR, botR, hvBotR,
            hvTopR, htopRP, hunionR, hinterR, hnoCrossR, hRsubTopR,
            ha11, ha10, hb11, hb10, hoptY, hoptN, hchYNd, hchYKeys, hfeasY, hrevY,
            hchNNd, hchNKeys, hfeasN, hrevN⟩
          have hvNotD : v ∉ d.verts.toFinset := fun h => hdNoP v (List.mem_toFinset.mp h) hvP
          have hdisjDTop : Disjoint d.verts.toFinset topR :=
            hdisjDR.mono_right (hunionR ▸ Finset.subset_union_left)
          have hnoCrossDTop : ∀ a ∈ d.verts.toFinset, ∀ b ∈ topR, ¬T.Adj a b := fun a ha b hb =>
            hnoCrossDR a ha b (hunionR ▸ Finset.mem_union_left _ hb)
          have hdisjDBot : Disjoint d.verts.toFinset botR :=
            hdisjDR.mono_right (hunionR ▸ Finset.subset_union_right)
          have hnoCrossDBot : ∀ a ∈ d.verts.toFinset, ∀ b ∈ botR, ¬T.Adj a b := fun a ha b hb =>
            hnoCrossDR a ha b (hunionR ▸ Finset.mem_union_right _ hb)
          let cTop : V → ℝ≥0∞ := fun y => if y = v then 0 else (w y : ℝ≥0∞)
          have hcTopD : ∀ y ∈ d.verts.toFinset, cTop y = (w y : ℝ≥0∞) := fun y hy => by
            have hne : y ≠ v := fun h => hvNotD (h ▸ hy)
            simp [cTop, hne]
          refine ⟨List.mem_append_right _ hvR, hvP, hchYrt, hchYs, hchNrt, hchNs,
            d.verts.toFinset ∪ topR, botR, hvBotR, Finset.mem_union_right _ hvTopR,
            fun y hy hyP => by
              rcases Finset.mem_union.mp hy with hyD | hyT
              · exact absurd hyP (hdNoP y (List.mem_toFinset.mp hyD))
              · exact htopRP y hyT hyP,
            by rw [Finset.union_assoc, hunionR, hScons],
            by
              ext y; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
              constructor
              · rintro ⟨hyD | hyT, hyB⟩
                · exact absurd hyB (Finset.disjoint_left.mp hdisjDBot hyD)
                · exact Finset.mem_singleton.mp (hinterR ▸ Finset.mem_inter.mpr ⟨hyT, hyB⟩)
              · rintro rfl; exact ⟨Or.inr hvTopR, hvBotR⟩,
            fun a ha b hb hab => by
              rcases Finset.mem_union.mp ha with haD | haT
              · exact absurd hab (hnoCrossDBot a haD b hb)
              · exact hnoCrossR a haT b hb hab,
            by
              rw [hRcons]
              exact Finset.insert_subset
                (Finset.mem_union_left _ (List.mem_toFinset.mpr (RootedTree.root_mem_verts d)))
                (hRsubTopR.trans Finset.subset_union_right),
            ?_, ?_, ?_, ?_, hoptY, hoptN, hchYNd, hchYKeys, hfeasY, hrevY,
            hchNNd, hchNKeys, hfeasN, hrevN⟩
          · dsimp only
            rw [add_assoc, ENNReal.coe_add, hminD, ha11,
              ← boundaryVC_congr_weight T d.verts.toFinset hcTopD,
              boundaryVC_disjoint_union T hdisjDTop hnoCrossDTop cTop (fun _ => True)
                (fun X => v ∈ X) (fun _ => Iff.rfl) (fun X => by simp [hvTopR])]
            exact boundaryVC_congr_pred T _ _ fun _ _ => by simp
          · dsimp only
            rw [add_assoc, ENNReal.coe_add, hminD, ha10,
              ← boundaryVC_congr_weight T d.verts.toFinset hcTopD,
              boundaryVC_disjoint_union T hdisjDTop hnoCrossDTop cTop (fun _ => True)
                (fun X => v ∉ X) (fun _ => Iff.rfl) (fun X => by simp [hvTopR])]
            exact boundaryVC_congr_pred T _ _ fun _ _ => by simp
          · dsimp only
            rw [add_assoc, ENNReal.coe_add, hinc, hb11,
              ← boundaryVC_congr_weight T d.verts.toFinset hcTopD,
              boundaryVC_disjoint_union T hdisjDTop hnoCrossDTop cTop (fun X => d.root ∈ X)
                (fun X => (rest.map RootedTree.root).toFinset ⊆ X ∧ v ∈ X)
                (fun X => by simp [List.mem_toFinset.mpr (RootedTree.root_mem_verts d)])
                (fun X => ⟨fun ⟨h1, h2⟩ => ⟨fun y hy => (Finset.mem_inter.mp (h1 hy)).1,
                    (Finset.mem_inter.mp h2).1⟩,
                  fun ⟨h1, h2⟩ => ⟨fun y hy => Finset.mem_inter.mpr ⟨h1 hy, hRsubTopR hy⟩,
                    Finset.mem_inter.mpr ⟨h2, hvTopR⟩⟩⟩)]
            rw [hRcons]
            exact boundaryVC_congr_pred T _ _ fun _ _ => by
              simp only [Finset.insert_subset_iff]; tauto
          · dsimp only
            rw [coe_addNNWithTop, ENNReal.coe_add, add_assoc, ← coe_addNNWithTop, hinc, hb10,
              ← boundaryVC_congr_weight T d.verts.toFinset hcTopD,
              boundaryVC_disjoint_union T hdisjDTop hnoCrossDTop cTop (fun X => d.root ∈ X)
                (fun X => (rest.map RootedTree.root).toFinset ⊆ X ∧ v ∉ X)
                (fun X => by simp [List.mem_toFinset.mpr (RootedTree.root_mem_verts d)])
                (fun X => ⟨fun ⟨h1, h2⟩ => ⟨fun y hy => (Finset.mem_inter.mp (h1 hy)).1,
                    fun hvX => h2 (Finset.mem_inter.mpr ⟨hvX, hvTopR⟩)⟩,
                  fun ⟨h1, h2⟩ => ⟨fun y hy => Finset.mem_inter.mpr ⟨h1 hy, hRsubTopR hy⟩,
                    fun hvX => h2 (Finset.mem_inter.mp hvX).1⟩⟩)]
            rw [hRcons]
            exact boundaryVC_congr_pred T _ _ fun _ _ => by
              simp only [Finset.insert_subset_iff]; tauto
      | priceable v revY revN chY chN =>
        rw [hret, LCANodeSpec_priceable_iff] at hdSpec
        obtain ⟨rfl, hvP, hchYrt, hchYs, hchNrt, hchNs, hoptY, hoptN, hchYNd, hchYKeys,
          hfeasY, hrevY, hchNNd, hchNKeys, hfeasN, hrevN⟩ := hdSpec
        have hrestNone : (lcaFoldFixed P w rest).ret.priceChild = none := by
          cases hpc : (lcaFoldFixed P w rest).ret.priceChild with
          | none => rfl
          | some tup =>
            exfalso
            rcases tup with ⟨p₂, _, _, _, _, _, _, _, _⟩
            rw [hpc] at hrestSpec
            obtain ⟨hp₂mem, hp₂P, _⟩ := hrestSpec
            obtain ⟨e, heR, hp₂e⟩ := List.mem_flatMap.mp hp₂mem
            have heq := hatMostOne hxP d hdCs e (hrestCs e heR)
              ⟨d.root, RootedTree.root_mem_verts d, hvP⟩ ⟨p₂, hp₂e, hp₂P⟩
            subst heq
            exact Finset.disjoint_left.mp hdisjDR (List.mem_toFinset.mpr hp₂e)
              (List.mem_toFinset.mpr hp₂mem)
        rw [hrestNone] at hrestSpec
        obtain ⟨hrestNoP, hrestMin, hrestInc⟩ := hrestSpec
        have hvNotR : d.root ∉ (rest.flatMap RootedTree.verts).toFinset :=
          Finset.disjoint_left.mp hdisjDR (List.mem_toFinset.mpr (RootedTree.root_mem_verts d))
        let topS := insert d.root (rest.flatMap RootedTree.verts).toFinset
        let botS := d.verts.toFinset
        let cTop : V → ℝ≥0∞ := fun y => if y = d.root then 0 else (w y : ℝ≥0∞)
        have hnoEdgeRt : ∀ y ∈ (rest.flatMap RootedTree.verts).toFinset, ¬T.Adj d.root y :=
          fun y hy => hnoCrossDR d.root (List.mem_toFinset.mpr (RootedTree.root_mem_verts d)) y hy
        have hcTopR : ∀ y ∈ (rest.flatMap RootedTree.verts).toFinset, cTop y = (w y : ℝ≥0∞) :=
          fun y hy => by
            have hne : y ≠ d.root := fun h => hvNotR (h ▸ hy)
            simp [cTop, hne]
        have hnbEmpty : ∀ y ∈ (rest.flatMap RootedTree.verts).toFinset,
            T.Adj d.root y ↔ y ∈ (∅ : Finset V) := fun y hy => by simp [hnoEdgeRt y hy]
        refine ⟨List.mem_append_left _ (RootedTree.root_mem_verts d), hvP,
          hchYrt, hchYs, hchNrt, hchNs, topS, botS,
          List.mem_toFinset.mpr (RootedTree.root_mem_verts d), Finset.mem_insert_self _ _,
          fun y hy hyP => by
            rcases Finset.mem_insert.mp hy with rfl | hyR
            · rfl
            · exact absurd hyP (hrestNoP y (List.mem_toFinset.mp hyR)),
          by
            rw [hScons]; ext y; simp only [topS, botS, Finset.mem_union, Finset.mem_insert]
            exact ⟨fun h => h.elim (fun h' => h'.elim
                (fun heq => Or.inl (heq ▸ List.mem_toFinset.mpr (RootedTree.root_mem_verts d)))
                Or.inr)
              Or.inl, fun h => h.elim Or.inr (fun hyR => Or.inl (Or.inr hyR))⟩,
          by
            ext y; simp only [topS, botS, Finset.mem_inter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hyR, hyD⟩
              · rfl
              · exact absurd hyR (Finset.disjoint_left.mp hdisjDR hyD)
            · rintro rfl
              exact ⟨Or.inl rfl, List.mem_toFinset.mpr (RootedTree.root_mem_verts d)⟩,
          fun a ha b hb hab => by
            rcases Finset.mem_insert.mp ha with rfl | haR
            · exact Or.inl rfl
            · exact absurd hab.symm (hnoCrossDR b hb a haR),
          by rw [hRcons]; exact Finset.insert_subset_insert _ hRrest_sub,
          ?_, ?_, ?_, ?_, hoptY, hoptN, hchYNd, hchYKeys, hfeasY, hrevY,
          hchNNd, hchNKeys, hfeasN, hrevN⟩
        · dsimp only
          rw [add_zero, hrestMin, ← boundaryVC_congr_weight T _ hcTopR]
          have hins := (boundaryVC_insert_root T hvNotR (Finset.empty_subset _) hnbEmpty cTop
            (fun _ => True) (fun _ => Iff.rfl)).1
          simp only [cTop, ↓reduceIte, zero_add] at hins
          rw [hins]
          exact boundaryVC_congr_pred T _ _ fun _ _ => by simp
        · dsimp only
          rw [add_zero, hrestMin, ← boundaryVC_congr_weight T _ hcTopR]
          have hins := (boundaryVC_insert_root T hvNotR (Finset.empty_subset _) hnbEmpty cTop
            (fun _ => True) (fun _ => Iff.rfl)).2
          refine (boundaryVC_congr_pred T _ _ fun _ _ => by simp).trans
            (hins.trans (boundaryVC_congr_pred T _ _ fun _ _ => by simp))
        · dsimp only
          rw [add_zero, hrestInc, ← boundaryVC_congr_weight T _ hcTopR]
          have hins := (boundaryVC_insert_root T hvNotR (Finset.empty_subset _) hnbEmpty cTop
            (fun X => (rest.map RootedTree.root).toFinset ⊆ X) (fun X => by
              constructor
              · exact fun h => h.trans (Finset.erase_subset _ _)
              · exact fun h y hy => Finset.mem_erase.mpr
                  ⟨fun heq => hvNotR (heq ▸ hRrest_sub hy), h hy⟩)).1
          simp only [cTop, ↓reduceIte, zero_add] at hins
          rw [hins, hRcons]
          exact boundaryVC_congr_pred T _ _ fun _ _ => by
            simp only [Finset.insert_subset_iff]; tauto
        · dsimp only
          rw [coe_addNNWithTop, coeWithTopNNReal_top, add_top]
          symm
          exact boundaryVC_eq_top_of_empty T topS cTop _ fun X _ _ ⟨hRsub, hnot⟩ =>
            hnot (hRsub (by rw [hRcons]; exact Finset.mem_insert_self _ _))
      | fixedWithPrice v m11 m10 m01 m00 revY revN chY chN =>
        rw [hret, LCANodeSpec_fixedWithPrice_iff] at hdSpec
        rcases hdSpec with ⟨_, hvD, hvP, hchYrt, hchYs, hchNrt, hchNs, topD, botD, hvBotD,
          hrtTopD, hvTopD, htopDP, hunionD, hinterD, hnoCrossD, hm11, hm10, hm01, hm00,
          hoptY, hoptN, hchYNd, hchYKeys, hfeasY, hrevY, hchNNd, hchNKeys, hfeasN, hrevN⟩
        have hrestNone : (lcaFoldFixed P w rest).ret.priceChild = none := by
          cases hpc : (lcaFoldFixed P w rest).ret.priceChild with
          | none => rfl
          | some tup =>
            exfalso
            rcases tup with ⟨p₂, _, _, _, _, _, _, _, _⟩
            rw [hpc] at hrestSpec
            obtain ⟨hp₂mem, hp₂P, _⟩ := hrestSpec
            obtain ⟨e, heR, hp₂e⟩ := List.mem_flatMap.mp hp₂mem
            have heq := hatMostOne hxP d hdCs e (hrestCs e heR) ⟨v, hvD, hvP⟩ ⟨p₂, hp₂e, hp₂P⟩
            subst heq
            exact Finset.disjoint_left.mp hdisjDR (List.mem_toFinset.mpr hp₂e)
              (List.mem_toFinset.mpr hp₂mem)
        rw [hrestNone] at hrestSpec
        obtain ⟨hrestNoP, hrestMin, hrestInc⟩ := hrestSpec
        have hvNotR : v ∉ (rest.flatMap RootedTree.verts).toFinset :=
          Finset.disjoint_left.mp hdisjDR (List.mem_toFinset.mpr hvD)
        have hdisjTopR : Disjoint topD (rest.flatMap RootedTree.verts).toFinset :=
          hdisjDR.mono_left (hunionD ▸ Finset.subset_union_left)
        have hdisjBotR : Disjoint botD (rest.flatMap RootedTree.verts).toFinset :=
          hdisjDR.mono_left (hunionD ▸ Finset.subset_union_right)
        have hnoCrossTopR :
            ∀ a ∈ topD, ∀ b ∈ (rest.flatMap RootedTree.verts).toFinset, ¬T.Adj a b :=
          fun a ha b hb => hnoCrossDR a (hunionD ▸ Finset.mem_union_left _ ha) b hb
        have hnoCrossBotR :
            ∀ a ∈ botD, ∀ b ∈ (rest.flatMap RootedTree.verts).toFinset, ¬T.Adj a b :=
          fun a ha b hb => hnoCrossDR a (hunionD ▸ Finset.mem_union_right _ ha) b hb
        let cTop : V → ℝ≥0∞ := fun y => if y = v then 0 else (w y : ℝ≥0∞)
        have hcTopR : ∀ y ∈ (rest.flatMap RootedTree.verts).toFinset, cTop y = (w y : ℝ≥0∞) :=
          fun y hy => by
            have hne : y ≠ v := fun h => hvNotR (h ▸ hy)
            simp [cTop, hne]
        refine ⟨List.mem_append_left _ hvD, hvP, hchYrt, hchYs, hchNrt, hchNs,
          topD ∪ (rest.flatMap RootedTree.verts).toFinset, botD, hvBotD,
          Finset.mem_union_left _ hvTopD,
          fun y hy hyP => by
            rcases Finset.mem_union.mp hy with hyT | hyR
            · exact htopDP y hyT hyP
            · exact absurd hyP (hrestNoP y (List.mem_toFinset.mp hyR)),
          by rw [Finset.union_right_comm, hunionD, hScons],
          by
            ext y; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro ⟨hyT | hyR, hyB⟩
              · exact Finset.mem_singleton.mp (hinterD ▸ Finset.mem_inter.mpr ⟨hyT, hyB⟩)
              · exact absurd hyR (Finset.disjoint_left.mp hdisjBotR hyB)
            · rintro rfl; exact ⟨Or.inl hvTopD, hvBotD⟩,
          fun a ha b hb hab => by
            rcases Finset.mem_union.mp ha with haT | haR
            · exact hnoCrossD a haT b hb hab
            · exact absurd hab.symm (hnoCrossBotR b hb a haR),
          by rw [hRcons]; exact Finset.insert_subset (Finset.mem_union_left _ hrtTopD)
              (hRrest_sub.trans Finset.subset_union_right),
          ?_, ?_, ?_, ?_, hoptY, hoptN, hchYNd, hchYKeys, hfeasY, hrevY,
          hchNNd, hchNKeys, hfeasN, hrevN⟩
        · dsimp only
          rw [ENNReal.coe_add, ENNReal.coe_min, hrestMin, hm11, hm01,
            ← boundaryVC_congr_weight T _ hcTopR, add_comm]
          have hmin := boundaryVC_min_split T topD cTop (fun X => v ∈ X) d.root
          rw [hmin, boundaryVC_disjoint_union T hdisjTopR hnoCrossTopR cTop (fun X => v ∈ X)
            (fun _ => True) (fun X => by simp [hvTopD]) (fun _ => Iff.rfl)]
          exact boundaryVC_congr_pred T _ _ fun _ _ => by simp
        · dsimp only
          rw [ENNReal.coe_add, coe_minNNWithTop, hrestMin, hm10, hm00,
            ← boundaryVC_congr_weight T _ hcTopR, add_comm]
          have hmin := boundaryVC_min_split T topD cTop (fun X => v ∉ X) d.root
          rw [hmin, boundaryVC_disjoint_union T hdisjTopR hnoCrossTopR cTop (fun X => v ∉ X)
            (fun _ => True) (fun X => by simp [hvTopD]) (fun _ => Iff.rfl)]
          exact boundaryVC_congr_pred T _ _ fun _ _ => by simp
        · dsimp only
          rw [ENNReal.coe_add, hrestInc, hm11, ← boundaryVC_congr_weight T _ hcTopR, add_comm,
            boundaryVC_disjoint_union T hdisjTopR hnoCrossTopR cTop
              (fun X => d.root ∈ X ∧ v ∈ X) (fun X => (rest.map RootedTree.root).toFinset ⊆ X)
              (fun X => by simp [hrtTopD, hvTopD])
              (fun X => ⟨fun h y hy => (Finset.mem_inter.mp (h hy)).1,
                fun h y hy => Finset.mem_inter.mpr ⟨h hy, hRrest_sub hy⟩⟩)]
          rw [hRcons]
          exact boundaryVC_congr_pred T _ _ fun _ _ => by
            simp only [Finset.insert_subset_iff]; tauto
        · dsimp only
          change coeWithTopNNReal
            (addNNWithTop (lcaFoldFixed P w rest).ret.sumInc (m10 : WithTop ℝ≥0)) = _
          rw [coe_addNNWithTop, coeWithTopNNReal_coe, hrestInc, hm10,
            ← boundaryVC_congr_weight T _ hcTopR, add_comm,
            boundaryVC_disjoint_union T hdisjTopR hnoCrossTopR cTop
              (fun X => d.root ∈ X ∧ v ∉ X) (fun X => (rest.map RootedTree.root).toFinset ⊆ X)
              (fun X => by simp [hrtTopD, hvTopD])
              (fun X => ⟨fun h y hy => (Finset.mem_inter.mp (h hy)).1,
                fun h y hy => Finset.mem_inter.mpr ⟨h hy, hRrest_sub hy⟩⟩)]
          rw [hRcons]
          exact boundaryVC_congr_pred T _ _ fun _ _ => by
            simp only [Finset.insert_subset_iff]; tauto
  have hf := hfold cs (fun _ h => h) hnd'.2
  have hS_eq : (RootedTree.node x cs).verts.toFinset =
      insert x (cs.flatMap RootedTree.verts).toFinset := by
    rw [RootedTree.verts_node, List.toFinset_cons]
  have hxNotCsF : x ∉ (cs.flatMap RootedTree.verts).toFinset := by
    simpa [List.mem_toFinset] using hnd'.1
  have hRcs_sub : (cs.map RootedTree.root).toFinset ⊆ (cs.flatMap RootedTree.verts).toFinset :=
    fun y hy => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, RootedTree.root_mem_verts c⟩)
  have hxNbCs : ∀ y ∈ (cs.flatMap RootedTree.verts).toFinset,
      T.Adj x y ↔ y ∈ (cs.map RootedTree.root).toFinset := fun y hy => by
    obtain ⟨c, hc, hyc⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hy)
    rw [hxAdjC c hc y hyc]
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro rfl; exact ⟨c, hc, rfl⟩
    · rintro ⟨d, hd, hdy⟩
      by_cases hdc : d = c
      · subst hdc; exact hdy.symm
      · exact absurd hyc (hdisj d hd c hc hdc y (hdy ▸ RootedTree.root_mem_verts d))
  dsimp only
  cases hpc : (lcaFoldFixed P w cs).ret.priceChild with
  | none =>
    rw [hpc] at hf
    obtain ⟨hNoP, hMin, hInc⟩ := hf
    have hins := boundaryVC_insert_root T hxNotCsF hRcs_sub hxNbCs (fun y => (w y : ℝ≥0∞))
      (fun _ => True) (fun _ => Iff.rfl)
    rw [LCANodeSpec_pureFixed_iff]
    refine ⟨fun y hy => ?_, ?_, ?_⟩
    · rw [RootedTree.verts_node, List.mem_cons] at hy
      exact hy.elim (fun heq => heq ▸ hxP) (hNoP y)
    · rw [hS_eq, RootedTree.root_node, ENNReal.coe_add, hMin, hins.1]
      exact boundaryVC_congr_pred T _ _ fun _ _ => by simp
    · rw [hS_eq, RootedTree.root_node, hInc]
      exact (boundaryVC_congr_pred T _ _ fun _ _ => by simp).trans
        (hins.2.trans (boundaryVC_congr_pred T _ _ fun _ _ => by simp))
  | some tup =>
    rcases tup with ⟨v, a11, a10, b11, b10, revY, revN, chY, chN⟩
    rw [hpc] at hf
    rcases hf with ⟨hvCs, hvP, hchYrt, hchYs, hchNrt, hchNs, topS, botS, hvBot,
      hvTop, htopP, hunion, hinter, hnoCross, hRsubTop,
      ha11, ha10, hb11, hb10, hoptY, hoptN, hchYNd, hchYKeys, hfeasY, hrevY,
      hchNNd, hchNKeys, hfeasN, hrevN⟩
    have hxv : x ≠ v := fun h => hxP (h ▸ hvP)
    have hxNotTop : x ∉ topS := fun h => hxNotCsF (hunion ▸ Finset.mem_union_left _ h)
    have hxNotBot : x ∉ botS := fun h => hxNotCsF (hunion ▸ Finset.mem_union_right _ h)
    let cTop : V → ℝ≥0∞ := fun y => if y = v then 0 else (w y : ℝ≥0∞)
    have hxNbTop : ∀ y ∈ topS, T.Adj x y ↔ y ∈ (cs.map RootedTree.root).toFinset := fun y hy =>
      hxNbCs y (hunion ▸ Finset.mem_union_left _ hy)
    have hinsY := boundaryVC_insert_root T hxNotTop hRsubTop hxNbTop cTop (fun X => v ∈ X)
      (fun X => by simp [hxv.symm])
    have hinsN := boundaryVC_insert_root T hxNotTop hRsubTop hxNbTop cTop (fun X => v ∉ X)
      (fun X => by simp [hxv.symm])
    rw [LCANodeSpec_fixedWithPrice_iff]
    refine ⟨by rw [RootedTree.root_node]; exact hxP,
      by rw [RootedTree.verts_node]; exact List.mem_cons_of_mem _ hvCs, hvP,
      hchYrt, hchYs, hchNrt, hchNs, insert x topS, botS, hvBot,
      by rw [RootedTree.root_node]; exact Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem hvTop,
      fun y hy hyP => by
        rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact absurd hyP hxP
        · exact htopP y hyT hyP,
      by rw [Finset.insert_union, hunion, hS_eq],
      by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hyT, hyB⟩
          · exact absurd hyB hxNotBot
          · exact Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hyT, hyB⟩)
        · rintro rfl; exact ⟨Or.inr hvTop, hvBot⟩,
      fun a ha b hb hab => by
        rcases Finset.mem_insert.mp ha with rfl | haT
        · have hbR : b ∈ (cs.map RootedTree.root).toFinset :=
            (hxNbCs b (hunion ▸ Finset.mem_union_right _ hb)).mp hab
          exact Or.inr (Finset.mem_singleton.mp
            (hinter ▸ Finset.mem_inter.mpr ⟨hRsubTop hbR, hb⟩))
        · exact hnoCross a haT b hb hab,
      ?_, ?_, ?_, ?_, hoptY, hoptN, hchYNd, hchYKeys, hfeasY, hrevY,
      hchNNd, hchNKeys, hfeasN, hrevN⟩
    · simp only [RootedTree.root_node]
      rw [add_assoc, ENNReal.coe_add, ha11]
      have hcx : cTop x = (w x : ℝ≥0∞) := by simp [cTop, hxv]
      rw [← hcx, hinsY.1]
    · simp only [RootedTree.root_node]
      rw [add_assoc, ENNReal.coe_add, ha10]
      have hcx : cTop x = (w x : ℝ≥0∞) := by simp [cTop, hxv]
      rw [← hcx, hinsN.1]
    · simp only [RootedTree.root_node]
      rw [hb11, hinsY.2]
    · simp only [RootedTree.root_node]
      rw [hb10, hinsN.2]

/-- Main bottom-up correctness theorem: on every subtree `s` of a rooted LCA tree with independent
`P`, `(lcaDPAux P w s).ret` satisfies `LCANodeSpec T P w s`. -/
private lemma lcaDPAux_spec [Finite V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {P : Finset V} (hInd : T.IsIndepSet (P : Set V)) (w : V → ℝ≥0) :
    ∀ s : RootedTree V, s.IsLCASubtree P →
      (∀ a ∈ s.verts, ∀ b ∈ s.verts, T.Adj a b ↔ s.AdjRel a b) →
      LCANodeSpec T P w s (lcaDPAux P w s).ret := by
  refine RootedTree.recOn' (P := fun s => s.IsLCASubtree P →
      (∀ a ∈ s.verts, ∀ b ∈ s.verts, T.Adj a b ↔ s.AdjRel a b) →
      LCANodeSpec T P w s (lcaDPAux P w s).ret) (fun x cs ih hLCA hAdj => ?_)
  rw [RootedTree.isLCASubtree_node_iff] at hLCA
  obtain ⟨hnd, hchildLCA, hatMostOne⟩ := hLCA
  have hnd' : x ∉ cs.flatMap RootedTree.verts ∧ (cs.flatMap RootedTree.verts).Nodup := by
    rw [RootedTree.verts_node, List.nodup_cons] at hnd; exact hnd
  have hdisj : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ → ∀ v ∈ c₁.verts, v ∉ c₂.verts := by
    intro c₁ hc₁ c₂ hc₂ hne v hv₁ hv₂
    have hcs := hnd'.2
    clear hnd hnd' ih hchildLCA hatMostOne hAdj
    induction cs with
    | nil => cases hc₁
    | cons d rest ihr =>
      simp only [List.flatMap_cons, List.nodup_append] at hcs
      rcases List.mem_cons.mp hc₁ with rfl | h1
      · rcases List.mem_cons.mp hc₂ with rfl | h2
        · exact hne rfl
        · exact hcs.2.2 v hv₁ v (List.mem_flatMap.mpr ⟨c₂, h2, hv₂⟩) rfl
      · rcases List.mem_cons.mp hc₂ with rfl | h2
        · exact hcs.2.2 v hv₂ v (List.mem_flatMap.mpr ⟨c₁, h1, hv₁⟩) rfl
        · exact ihr h1 h2 hcs.2.1
  have hxNotC : ∀ c ∈ cs, x ∉ c.verts := fun c hc h => hnd'.1 (List.mem_flatMap.mpr ⟨c, hc, h⟩)
  have hnoCrossC : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ → ∀ a ∈ c₁.verts, ∀ b ∈ c₂.verts, ¬T.Adj a b := by
    intro c₁ hc₁ c₂ hc₂ hne a ha b hb hab
    have haS : a ∈ (RootedTree.node x cs).verts := by
      rw [RootedTree.verts_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c₁, hc₁, ha⟩)
    have hbS : b ∈ (RootedTree.node x cs).verts := by
      rw [RootedTree.verts_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c₂, hc₂, hb⟩)
    have h1 := (hAdj a haS b hbS).mp hab
    rw [RootedTree.adjRel_node_iff] at h1
    rcases h1 with ⟨d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨d, hd, hsub⟩
    · exact hxNotC c₁ hc₁ ha
    · exact hxNotC c₂ hc₂ hb
    · obtain ⟨haD, hbD⟩ := RootedTree.mem_verts_of_adjRel hsub
      by_cases h1 : d = c₁
      · subst h1; exact hdisj d hd c₂ hc₂ hne b hbD hb
      · exact hdisj d hd c₁ hc₁ h1 a haD ha
  have hxAdjC : ∀ c ∈ cs, ∀ y ∈ c.verts, T.Adj x y ↔ y = c.root := by
    intro c hc y hy
    have hxS : x ∈ (RootedTree.node x cs).verts := by
      rw [RootedTree.verts_node]; exact List.mem_cons_self
    have hyS : y ∈ (RootedTree.node x cs).verts := by
      rw [RootedTree.verts_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hy⟩)
    rw [hAdj x hxS y hyS, RootedTree.adjRel_node_iff]
    constructor
    · rintro (⟨d, hd, ⟨_, rfl⟩ | ⟨hxd, _⟩⟩ | ⟨d, hd, hsub⟩)
      · by_cases hdc : d = c
        · subst hdc; rfl
        · exact absurd hy (hdisj d hd c hc hdc d.root (RootedTree.root_mem_verts d))
      · exact absurd (hxd ▸ RootedTree.root_mem_verts d) (hxNotC d hd)
      · exact absurd (RootedTree.mem_verts_of_adjRel hsub).1 (hxNotC d hd)
    · rintro rfl
      exact Or.inl ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩
  have hchildIH : ∀ c ∈ cs, LCANodeSpec T P w c (lcaDPAux P w c).ret := fun c hc =>
    ih c hc (hchildLCA c hc) fun a ha b hb => by
      have haS : a ∈ (RootedTree.node x cs).verts := by
        rw [RootedTree.verts_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, ha⟩)
      have hbS : b ∈ (RootedTree.node x cs).verts := by
        rw [RootedTree.verts_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hb⟩)
      rw [hAdj a haS b hbS, RootedTree.adjRel_node_iff]
      constructor
      · rintro (⟨d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨d, hd, hsub⟩)
        · exact absurd ha (hxNotC c hc)
        · exact absurd hb (hxNotC c hc)
        · obtain ⟨haD, _⟩ := RootedTree.mem_verts_of_adjRel hsub
          by_cases hdc : d = c
          · subst hdc; exact hsub
          · exact absurd ha (hdisj d hd c hc hdc a haD)
      · intro hab; exact Or.inr ⟨c, hc, hab⟩
  by_cases hxP : x ∈ P
  · -- Case 1: `x ∈ P` (priceable root). Fold children by induction on suffixes of `cs`.
    rw [lcaDPAux_node_mem w hxP cs]
    have hfold : ∀ (ds : List (RootedTree V)), (∀ d ∈ ds, d ∈ cs) →
        (ds.flatMap RootedTree.verts).Nodup →
        let acc := (lcaFoldPriceable P w ds).ret
        let Sd := insert x (ds.flatMap RootedTree.verts).toFinset
        let Td := inducedSubgraph T Sd
        let Pd := restrictFinset Sd P
        let wd : {v // v ∈ Sd} → ℝ≥0 := fun z => w z.1
        let xSub : {v // v ∈ Sd} := ⟨x, Finset.mem_insert_self x _⟩
        WithBot.some (acc.sumYes : ℝ≥0∞) = optRev Td Pd wd (Commitment.singletonYes xSub) ∧
        WithBot.some (acc.sumNo : ℝ≥0∞) = optRev Td Pd wd (Commitment.singletonNo xSub) ∧
        (LCAChoice.keysList acc.csYes).Nodup ∧
        (∀ v, v ∈ LCAChoice.keysList acc.csYes ↔
          v ∈ (ds.flatMap RootedTree.verts).toFinset ∧ v ∈ P) ∧
        IsFeasiblePricing Td Pd wd (Commitment.singletonYes xSub)
          (fun z => if z.1 = x then (acc.locYes : ℝ≥0∞) else
            LCAChoice.evalPricingList acc.csYes z.1) ∧
        revenue Pd (fun z => if z.1 = x then (acc.locYes : ℝ≥0∞) else
            LCAChoice.evalPricingList acc.csYes z.1) = acc.sumYes ∧
        (LCAChoice.keysList acc.csNo).Nodup ∧
        (∀ v, v ∈ LCAChoice.keysList acc.csNo ↔
          v ∈ (ds.flatMap RootedTree.verts).toFinset ∧ v ∈ P) ∧
        IsFeasiblePricing Td Pd wd (Commitment.singletonNo xSub)
          (fun z => if z.1 = x then ⊤ else
            LCAChoice.evalPricingList acc.csNo z.1) ∧
        revenue Pd (fun z => if z.1 = x then ⊤ else
            LCAChoice.evalPricingList acc.csNo z.1) = acc.sumNo := by
      intro ds hdsSub hdsNd
      induction ds with
      | nil =>
        set S0 : Finset V := insert x ∅
        let xSub : {v // v ∈ S0} := ⟨x, Finset.mem_insert_self x _⟩
        have hP0 : restrictFinset S0 P = {xSub} := by
          ext z
          have hz : z.1 = x := by simpa [S0] using z.2
          simp [xSub, Subtype.ext_iff, hz, hxP]
        have hvc : ∀ Q : Finset {v // v ∈ S0}, vcOpt (inducedSubgraph T S0)
            (wQ (restrictFinset S0 P) Q (fun z => w z.1)) = 0 := fun Q => by
          apply le_antisymm
          · have hcov : (inducedSubgraph T S0).IsVertexCover
                ((∅ : Finset {v // v ∈ S0}) : Set {v // v ∈ S0}) := by
              intro a b hab
              change T.Adj a.1 b.1 at hab
              have ha : a.1 = x := by simpa [S0] using a.2
              have hb : b.1 = x := by simpa [S0] using b.2
              rw [ha, hb] at hab; exact absurd hab (T.loopless.irrefl x)
            exact (vcOpt_le_of_isVertexCover hcov).trans (by simp [vcWeight_eq_sum])
          · exact bot_le
        have hS1 := singletonOptPricing_spec (G := inducedSubgraph T S0)
          (P := restrictFinset S0 P) (u := xSub) (by rw [hP0]; simp) (w := fun z => w z.1)
          (du := 0) (d0 := 0) (hvc {xSub}) (hvc ∅)
        have hS0 := emptyOptPricing_spec (G := inducedSubgraph T S0)
          (P := restrictFinset S0 P) (w :=
            fun z => w z.1) (by rw [hvc ∅]; exact ENNReal.zero_lt_top)
        have hYesEq : exactSoldCommitment (restrictFinset S0 P) {xSub} =
            Commitment.singletonYes xSub := by ext z <;> simp [hP0]
        have hNoEq : exactSoldCommitment (restrictFinset S0 P) ∅ =
            Commitment.singletonNo xSub := by ext z <;> simp [hP0]
        rw [hYesEq, tsub_self] at hS1
        rw [hNoEq] at hS0
        dsimp only
        rw [lcaFoldPriceable_nil]
        simp only [List.flatMap_nil, List.toFinset_nil]
        refine ⟨hS1.2.2, hS0.2.2, by rw [LCAChoice.keysList_nil]; exact List.nodup_nil,
          by simp [LCAChoice.keysList_nil], ?_, ?_,
          by rw [LCAChoice.keysList_nil]; exact List.nodup_nil,
          by simp [LCAChoice.keysList_nil], ?_, ?_⟩
        · refine (isFeasiblePricing_congr (fun _ _ => rfl) fun z _ => ?_).mp hS1.1
          have hz : z.1 = x := by simpa [S0] using z.2
          have hzx : z = xSub := Subtype.ext hz
          subst hzx; simp only [xSub, ↓reduceIte]
        · refine Eq.trans ?_ hS1.2.1
          rw [revenue_eq_sum, revenue_eq_sum]
          refine Finset.sum_congr rfl fun z _ => congrArg ENNReal.toNNReal ?_
          have hz : z.1 = x := by simpa [S0] using z.2
          have hzx : z = xSub := Subtype.ext hz
          subst hzx; simp only [xSub, ↓reduceIte]
        · refine (isFeasiblePricing_congr (fun _ _ => rfl) fun z _ => ?_).mp hS0.1
          have hz : z.1 = x := by simpa [S0] using z.2
          simp only [hz, ↓reduceIte]
        · refine Eq.trans ?_ hS0.2.1
          rw [revenue_eq_sum, revenue_eq_sum]
          refine Finset.sum_congr rfl fun z _ => congrArg ENNReal.toNNReal ?_
          have hz : z.1 = x := by simpa [S0] using z.2
          simp only [hz, ↓reduceIte]
      | cons d rest ihrest =>
        have hdCs : d ∈ cs := hdsSub d List.mem_cons_self
        have hrestCs : ∀ e ∈ rest, e ∈ cs := fun e he => hdsSub e (List.mem_cons_of_mem _ he)
        simp only [List.flatMap_cons, List.nodup_append] at hdsNd
        have hrestSpec := ihrest hrestCs hdsNd.2.1
        dsimp only at hrestSpec
        have hdSpec := hchildIH d hdCs
        set Sall := insert x ((d :: rest).flatMap RootedTree.verts).toFinset
        set brD := insert x d.verts.toFinset
        set Srest := insert x (rest.flatMap RootedTree.verts).toFinset
        set Tall := inducedSubgraph T Sall
        set Pall := restrictFinset Sall P
        set wall : {v // v ∈ Sall} → ℝ≥0 := fun z => w z.1
        let xAll : {v // v ∈ Sall} := ⟨x, Finset.mem_insert_self x _⟩
        have hbrD_sub : brD ⊆ Sall := fun v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (by
              simpa [List.flatMap_cons, List.mem_toFinset] using Or.inl (List.mem_toFinset.mp hv'))
        have hSrest_sub : Srest ⊆ Sall := fun v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (by
              simpa [List.flatMap_cons, List.mem_toFinset] using Or.inr (List.mem_toFinset.mp hv'))
        let partD : Finset {v // v ∈ Sall} := restrictFinset Sall brD
        let partR : Finset {v // v ∈ Sall} := restrictFinset Sall Srest
        have hdisjDR : ∀ v ∈ d.verts, v ∉ rest.flatMap RootedTree.verts := fun v hv1 hv2 =>
          hdsNd.2.2 v hv1 v hv2 rfl
        have hsplitX : IsSplitAt Tall xAll (fun b : Bool => if b then partD else partR) := by
          refine ⟨⟨true⟩, fun b => by cases b <;> simp [partD, partR, xAll, brD, Srest],
            fun z => ?_, fun i j hij z hz1 hz2 => ?_, fun {a b} hab => ?_⟩
          · rcases Finset.mem_insert.mp z.2 with hzX | hzL
            · exact ⟨true, mem_restrictFinset.mpr (hzX ▸ Finset.mem_insert_self _ _)⟩
            · rw [List.mem_toFinset, List.flatMap_cons, List.mem_append] at hzL
              rcases hzL with h1 | h2
              · exact ⟨true, mem_restrictFinset.mpr
                  (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h1))⟩
              · exact ⟨false, mem_restrictFinset.mpr
                  (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h2))⟩
          · have h1 : z.1 ∈ brD ∧ z.1 ∈ Srest := by
              cases i <;> cases j
              · exact absurd rfl hij
              · exact ⟨mem_restrictFinset.mp hz2, mem_restrictFinset.mp hz1⟩
              · exact ⟨mem_restrictFinset.mp hz1, mem_restrictFinset.mp hz2⟩
              · exact absurd rfl hij
            rcases Finset.mem_insert.mp h1.1 with hzX | hzD
            · exact Subtype.ext hzX
            · rcases Finset.mem_insert.mp h1.2 with hzX | hzR
              · exact Subtype.ext hzX
              · exact absurd (List.mem_toFinset.mp hzR) (hdisjDR z.1 (List.mem_toFinset.mp hzD))
          · by_cases haD : a.1 ∈ brD
            · by_cases hbD : b.1 ∈ brD
              · exact ⟨true, mem_restrictFinset.mpr haD, mem_restrictFinset.mpr hbD⟩
              · have hbR : b.1 ∈ rest.flatMap RootedTree.verts := by
                  have hbL := (Finset.mem_insert.mp b.2).resolve_left fun h =>
                    hbD (h ▸ Finset.mem_insert_self _ _)
                  exact (List.mem_append.mp (List.mem_toFinset.mp hbL)).resolve_left fun h =>
                    hbD (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h))
                rcases Finset.mem_insert.mp haD with haX | haD'
                · exact ⟨false, mem_restrictFinset.mpr (haX ▸ Finset.mem_insert_self _ _),
                    mem_restrictFinset.mpr (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hbR))⟩
                · obtain ⟨e, heR, hbe⟩ := List.mem_flatMap.mp hbR
                  have hed : e ≠ d := fun h => hdisjDR b.1 (h ▸ hbe) hbR
                  exact absurd hab (hnoCrossC d hdCs e (hrestCs e heR) hed.symm
                    a.1 (List.mem_toFinset.mp haD') b.1 hbe)
            · have haR : a.1 ∈ rest.flatMap RootedTree.verts := by
                have haL := (Finset.mem_insert.mp a.2).resolve_left fun h =>
                  haD (h ▸ Finset.mem_insert_self _ _)
                exact (List.mem_append.mp (List.mem_toFinset.mp haL)).resolve_left fun h =>
                  haD (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h))
              by_cases hbR : b.1 ∈ Srest
              · exact ⟨false,
                  mem_restrictFinset.mpr (Finset.mem_insert_of_mem (List.mem_toFinset.mpr haR)),
                  mem_restrictFinset.mpr hbR⟩
              · have hbD : b.1 ∈ d.verts := by
                  have hbL := (Finset.mem_insert.mp b.2).resolve_left fun h =>
                    hbR (h ▸ Finset.mem_insert_self _ _)
                  exact (List.mem_append.mp (List.mem_toFinset.mp hbL)).resolve_right fun h =>
                    hbR (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h))
                obtain ⟨e, heR, hae⟩ := List.mem_flatMap.mp haR
                have hed : e ≠ d := fun h => hdisjDR a.1 (h ▸ hae) haR
                exact absurd hab (hnoCrossC e (hrestCs e heR) d hdCs hed a.1 hae b.1 hbD)
        let eD : {z : {v // v ∈ Sall} // z ∈ partD} ≃ {v // v ∈ brD} :=
          { toFun := fun z => ⟨z.1.1, mem_restrictFinset.mp z.2⟩
            invFun := fun v => ⟨⟨v.1, hbrD_sub v.2⟩, mem_restrictFinset.mpr v.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let eR : {z : {v // v ∈ Sall} // z ∈ partR} ≃ {v // v ∈ Srest} :=
          { toFun := fun z => ⟨z.1.1, mem_restrictFinset.mp z.2⟩
            invFun := fun v => ⟨⟨v.1, hSrest_sub v.2⟩, mem_restrictFinset.mpr v.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have heD_adj : ∀ a₁ a₂, (inducedSubgraph Tall partD).Adj a₁ a₂ ↔
            (inducedSubgraph T brD).Adj (eD a₁) (eD a₂) := fun _ _ => Iff.rfl
        have heR_adj : ∀ a₁ a₂, (inducedSubgraph Tall partR).Adj a₁ a₂ ↔
            (inducedSubgraph T Srest).Adj (eR a₁) (eR a₂) := fun _ _ => Iff.rfl
        have hTall_bip : Tall.IsBipartite := (hT.isAcyclic.induce _).isBipartite
        have hjoinX : ∀ (xSold : Bool) (revD revR locD locR : ℝ≥0)
            (pD_other pR_other : Pricing V),
            let C_all : Commitment {v // v ∈ Sall} :=
              if xSold then Commitment.singletonYes xAll else Commitment.singletonNo xAll
            let C_D : Commitment {v // v ∈ brD} :=
              if xSold then Commitment.singletonYes ⟨x, Finset.mem_insert_self x _⟩
              else Commitment.singletonNo ⟨x, Finset.mem_insert_self x _⟩
            let C_R : Commitment {v // v ∈ Srest} :=
              if xSold then Commitment.singletonYes ⟨x, Finset.mem_insert_self x _⟩
              else Commitment.singletonNo ⟨x, Finset.mem_insert_self x _⟩
            (∀ v ∈ d.verts, pR_other v = ⊤) →
            (∀ v ∈ rest.flatMap RootedTree.verts, pD_other v = ⊤) →
            WithBot.some (revD : ℝ≥0∞) =
              optRev (inducedSubgraph T brD) (restrictFinset brD P) (fun v => w v.1) C_D →
            WithBot.some (revR : ℝ≥0∞) =
              optRev (inducedSubgraph T Srest) (restrictFinset Srest P) (fun v => w v.1) C_R →
            IsFeasiblePricing (inducedSubgraph T brD) (restrictFinset brD P) (fun v => w v.1) C_D
              (fun v => if v.1 = x then (if xSold then (locD : ℝ≥0∞) else ⊤) else pD_other v.1) →
            revenue (restrictFinset brD P)
              (fun v => if v.1 = x then (if xSold then (locD : ℝ≥0∞) else ⊤) else pD_other v.1) =
              revD →
            IsFeasiblePricing (inducedSubgraph T Srest) (restrictFinset Srest P) (fun v => w v.1)
              C_R (fun v => if v.1 = x then (if xSold then (locR : ℝ≥0∞) else ⊤)
                else pR_other v.1) →
            revenue (restrictFinset Srest P)
              (fun v => if v.1 = x then (if xSold then (locR : ℝ≥0∞) else ⊤) else pR_other v.1) =
              revR →
            WithBot.some (((revD + revR : ℝ≥0) : ℝ≥0∞)) = optRev Tall Pall wall C_all ∧
            IsFeasiblePricing Tall Pall wall C_all
              (fun v => if v.1 = x then (if xSold then ((locD + locR : ℝ≥0) : ℝ≥0∞) else ⊤)
                else min (pD_other v.1) (pR_other v.1)) ∧
            revenue Pall
              (fun v => if v.1 = x then (if xSold then ((locD + locR : ℝ≥0) : ℝ≥0∞) else ⊤)
                else min (pD_other v.1) (pR_other v.1)) = revD + revR := by
          intro xSold revD revR locD locR pD_other pR_other C_all C_D C_R hpRtop hpDtop
            hoptD hoptR hfeasD hrevD hfeasR hrevR
          have hCx : C_all.HasAt xAll := by
            cases xSold <;> simp [C_all, Commitment.hasAt_iff]
          have hopt_eq :
              WithBot.some (((revD + revR : ℝ≥0) : ℝ≥0∞)) = optRev Tall Pall wall C_all := by
            rw [optRev_split_at_priceable hTall_bip hsplitX Pall wall C_all
              (mem_restrictFinset.mpr hxP) hCx, Fintype.sum_bool]
            have h1 : optRev (inducedSubgraph Tall (if true then partD else partR))
                (restrictFinset (if true then partD else partR) Pall)
                (fun z => wall z.1) (C_all.restrictSub (if true then partD else partR)) =
                optRev (inducedSubgraph T brD) (restrictFinset brD P) (fun v => w v.1) C_D :=
              iso_optRev_eq eD heD_adj
                (PA := restrictFinset partD Pall) (PB := restrictFinset brD P)
                (fun _ => by simp [Pall, eD])
                (wA := fun z => wall z.1) (wB := fun v => w v.1) (fun _ => rfl)
                (CA := C_all.restrictSub partD) (CB := C_D)
                (fun z => by cases xSold <;> simp [C_all, C_D, Commitment.mem_restrictSub_yes,
                  xAll, eD, Subtype.ext_iff])
                (fun z => by cases xSold <;> simp [C_all, C_D, Commitment.mem_restrictSub_no,
                  xAll, eD, Subtype.ext_iff])
            have h2 : optRev (inducedSubgraph Tall (if false then partD else partR))
                (restrictFinset (if false then partD else partR) Pall)
                (fun z => wall z.1) (C_all.restrictSub (if false then partD else partR)) =
                optRev (inducedSubgraph T Srest) (restrictFinset Srest P) (fun v => w v.1) C_R :=
              iso_optRev_eq eR heR_adj
                (PA := restrictFinset partR Pall) (PB := restrictFinset Srest P)
                (fun _ => by simp [Pall, eR])
                (wA := fun z => wall z.1) (wB := fun v => w v.1) (fun _ => rfl)
                (CA := C_all.restrictSub partR) (CB := C_R)
                (fun z => by cases xSold <;> simp [C_all, C_R, Commitment.mem_restrictSub_yes,
                  xAll, eR, Subtype.ext_iff])
                (fun z => by cases xSold <;> simp [C_all, C_R, Commitment.mem_restrictSub_no,
                  xAll, eR, Subtype.ext_iff])
            rw [h1, h2, ← hoptD, ← hoptR]
            simp [WithBot.coe_add, ENNReal.coe_add]
          let ps : ∀ b : Bool, Pricing {z : {v // v ∈ Sall} // z ∈ if b then partD else partR} :=
            fun b => match b with
            | true => fun z =>
              if z.1.1 = x then (if xSold then (locD : ℝ≥0∞) else ⊤) else pD_other z.1.1
            | false => fun z =>
              if z.1.1 = x then (if xSold then (locR : ℝ≥0∞) else ⊤) else pR_other z.1.1
          have hisoD := iso_isFeasiblePricing_iff eD heD_adj
            (PA := restrictFinset partD Pall) (PB := restrictFinset brD P)
            (fun _ => by simp [Pall, eD])
            (wA := fun z => wall z.1) (wB := fun v => w v.1) (fun _ => rfl)
            (CA := C_all.restrictSub partD) (CB := C_D)
            (fun z => by cases xSold <;> simp [C_all, C_D, Commitment.mem_restrictSub_yes,
              xAll, eD, Subtype.ext_iff])
            (fun z => by cases xSold <;> simp [C_all, C_D, Commitment.mem_restrictSub_no,
              xAll, eD, Subtype.ext_iff])
            (pA := ps true) (pB := fun v =>
              if v.1 = x then (if xSold then (locD : ℝ≥0∞) else ⊤) else pD_other v.1)
            (fun _ => rfl)
          have hisoR := iso_isFeasiblePricing_iff eR heR_adj
            (PA := restrictFinset partR Pall) (PB := restrictFinset Srest P)
            (fun _ => by simp [Pall, eR])
            (wA := fun z => wall z.1) (wB := fun v => w v.1) (fun _ => rfl)
            (CA := C_all.restrictSub partR) (CB := C_R)
            (fun z => by cases xSold <;> simp [C_all, C_R, Commitment.mem_restrictSub_yes,
              xAll, eR, Subtype.ext_iff])
            (fun z => by cases xSold <;> simp [C_all, C_R, Commitment.mem_restrictSub_no,
              xAll, eR, Subtype.ext_iff])
            (pA := ps false) (pB := fun v =>
              if v.1 = x then (if xSold then (locR : ℝ≥0∞) else ⊤) else pR_other v.1)
            (fun _ => rfl)
          have hpsF : ∀ b : Bool,
              IsFeasiblePricing (inducedSubgraph Tall (if b then partD else partR))
                (restrictFinset (if b then partD else partR) Pall) (fun z => wall z.1)
                (C_all.restrictSub (if b then partD else partR)) (ps b) := by
            intro b; cases b
            · exact hisoR.1.mpr hfeasR
            · exact hisoD.1.mpr hfeasD
          have hpsRd : revenue (restrictFinset partD Pall) (ps true) = revD := hisoD.2.trans hrevD
          have hpsRr : revenue (restrictFinset partR Pall) (ps false) = revR := hisoR.2.trans hrevR
          obtain ⟨hJ, hJrev⟩ :=
            stackelbergSplitting_join hsplitX Pall C_all hCx (fun _ z => wall z.1) ps hpsF
          have hsum_w : ∀ z ∉ Pall, sumOnParts (fun b : Bool => if b then partD else partR)
              (fun _ z => wall z.1) z = wall z := fun z hzNot => by
            have hzx : z ≠ xAll := fun h => hzNot (h ▸ mem_restrictFinset.mpr hxP)
            obtain ⟨b, hzb⟩ := hsplitX.cover_verts z
            exact sumOnParts_of_ne_cut hsplitX _ hzb hzx
          have hsum_p : ∀ z ∈ Pall,
              sumOnParts (fun b : Bool => if b then partD else partR) ps z =
                (if z.1 = x then (if xSold then ((locD + locR : ℝ≥0) : ℝ≥0∞) else ⊤)
                 else min (pD_other z.1) (pR_other z.1)) := by
            intro z _
            by_cases hzx : z = xAll
            · subst hzx
              rw [sumOnParts_at_cut hsplitX ps, Fintype.sum_bool]
              cases xSold <;> simp [ps, xAll, ENNReal.coe_add]
            · have hz1x : z.1 ≠ x := fun h => hzx (Subtype.ext h)
              have hzL := (Finset.mem_insert.mp z.2).resolve_left hz1x
              rw [List.mem_toFinset, List.flatMap_cons, List.mem_append] at hzL
              rcases hzL with hzD | hzR
              · rw [sumOnParts_of_ne_cut hsplitX ps (i := true)
                  (mem_restrictFinset.mpr
                    (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hzD))) hzx]
                simp [ps, hz1x, hpRtop z.1 hzD]
              · rw [sumOnParts_of_ne_cut hsplitX ps (i := false)
                  (mem_restrictFinset.mpr
                    (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hzR))) hzx]
                simp [ps, hz1x, hpDtop z.1 hzR]
          have hfeasF := (isFeasiblePricing_congr hsum_w hsum_p).mp hJ
          have hrevF : revenue Pall
              (fun v => if v.1 = x then (if xSold then ((locD + locR : ℝ≥0) : ℝ≥0∞) else ⊤)
                else min (pD_other v.1) (pR_other v.1)) = revD + revR := by
            refine Eq.trans ?_
              (hJrev.trans ((Fintype.sum_bool _).trans (congrArg₂ (· + ·) hpsRd hpsRr)))
            rw [revenue_eq_sum, revenue_eq_sum]
            exact Finset.sum_congr rfl fun z hz => congrArg ENNReal.toNNReal (hsum_p z hz).symm
          exact ⟨hopt_eq, hfeasF, hrevF⟩
        have hd_root_F : d.root ∉ P := fun hdP =>
          hInd hxP hdP ((hxAdjC d hdCs d.root (RootedTree.root_mem_verts d)).mpr rfl).ne
            ((hxAdjC d hdCs d.root (RootedTree.root_mem_verts d)).mpr rfl)
        dsimp only
        rw [lcaFoldPriceable_cons]
        cases hret : (lcaDPAux P w d).ret with
        | priceable u rY rN cY cN =>
          rw [hret, LCANodeSpec_priceable_iff] at hdSpec; exact absurd hdSpec.2.1 hd_root_F
        | pureFixed inc exc =>
          rw [hret, LCANodeSpec_pureFixed_iff] at hdSpec
          obtain ⟨hdNoP, hinc, hexc⟩ := hdSpec
          set p0 := inc - min inc exc
          let xD : {v // v ∈ brD} := ⟨x, Finset.mem_insert_self x _⟩
          have hPD : restrictFinset brD P = {xD} := by
            ext z; simp only [mem_restrictFinset, Finset.mem_singleton, Subtype.ext_iff, xD]
            constructor
            · intro hzP
              rcases Finset.mem_insert.mp z.2 with hzX | hzD
              · exact hzX
              · exact absurd hzP (hdNoP z.1 (List.mem_toFinset.mp hzD))
            · intro h; exact h ▸ hxP
          have hxNotD : x ∉ d.verts.toFinset := by simpa [List.mem_toFinset] using hxNotC d hdCs
          have hnbD : ∀ y ∈ d.verts.toFinset, T.Adj x y ↔ y ∈ ({d.root} : Finset V) := fun y hy =>
            by simp [hxAdjC d hdCs y (List.mem_toFinset.mp hy)]
          have hvc_x : vcOpt (inducedSubgraph T brD)
              (wQ (restrictFinset brD P) {xD} (fun z => w z.1)) =
              ((min inc exc : ℝ≥0) : ℝ≥0∞) := by
            have h1 : vcOpt (inducedSubgraph T brD)
                (wQ (restrictFinset brD P) {xD} (fun z => w z.1)) =
                boundaryVC T brD (fun y => if y = x then 0 else (w y : ℝ≥0∞)) (fun _ => True) := by
              rw [boundaryVC_eq_vcOpt]; congr 1; funext z
              by_cases hzx : z = xD
              · subst hzx; simp [wQ_of_mem, xD]
              · have hzNotP : z ∉ restrictFinset brD P := by rw [hPD]; simp [hzx]
                rw [wQ_of_notMem hzNotP (by simp [hzx])]
                simp [show z.1 ≠ x from fun h => hzx (Subtype.ext h)]
            rw [h1, boundaryVC_update_zero T _ (Finset.mem_insert_self x _) _ (fun _ => Iff.rfl),
              ← (boundaryVC_insert_root T hxNotD
                (Finset.singleton_subset_iff.mpr
                  (List.mem_toFinset.mpr (RootedTree.root_mem_verts d)))
                hnbD (fun y => if y = x then 0 else (w y : ℝ≥0∞))
                (fun _ => True) (fun _ => Iff.rfl)).1]
            simp only [↓reduceIte, zero_add]
            rw [boundaryVC_congr_weight T d.verts.toFinset (c₂ := fun y => (w y : ℝ≥0∞))
                (fun y hy => by
                  have hne : y ≠ x := fun h => hxNotD (h ▸ hy)
                  simp [hne]),
              ← boundaryVC_min_split T d.verts.toFinset _ (fun _ => True) d.root, ENNReal.coe_min]
            rw [hinc, hexc]
            congr 1 <;> exact boundaryVC_congr_pred T _ _ fun _ _ => by simp
          have hvc_0 : vcOpt (inducedSubgraph T brD)
              (wQ (restrictFinset brD P) ∅ (fun z => w z.1)) = (inc : ℝ≥0∞) := by
            have h1 : vcOpt (inducedSubgraph T brD)
                (wQ (restrictFinset brD P) ∅ (fun z => w z.1)) =
                boundaryVC T brD (fun y => if y = x then ⊤ else (w y : ℝ≥0∞)) (fun _ => True) := by
              rw [boundaryVC_eq_vcOpt]; congr 1; funext z
              by_cases hzx : z = xD
              · subst hzx
                rw [wQ_of_mem_sdiff (by rw [hPD]; simp) (Finset.notMem_empty _)]; simp [xD]
              · have hzNotP : z ∉ restrictFinset brD P := by rw [hPD]; simp [hzx]
                rw [wQ_of_notMem hzNotP (Finset.notMem_empty _)]
                simp [show z.1 ≠ x from fun h => hzx (Subtype.ext h)]
            rw [h1, boundaryVC_update_top T brD _ x (fun _ => True),
              ← (boundaryVC_insert_root T hxNotD
                (Finset.singleton_subset_iff.mpr
                  (List.mem_toFinset.mpr (RootedTree.root_mem_verts d)))
                hnbD (fun y => (w y : ℝ≥0∞)) (fun _ => True) (fun _ => Iff.rfl)).2, hinc]
            exact boundaryVC_congr_pred T _ _ fun _ _ => by simp
          have hS1 := singletonOptPricing_spec (G := inducedSubgraph T brD)
            (P := restrictFinset brD P) (u := xD) (by rw [hPD]; simp) hvc_x hvc_0
          have hS0 := emptyOptPricing_spec (G := inducedSubgraph T brD)
            (P := restrictFinset brD P) (w := fun z => w z.1)
            (by rw [hvc_0]; exact ENNReal.coe_lt_top)
          have hYesEq : exactSoldCommitment (restrictFinset brD P) {xD} =
              Commitment.singletonYes xD := by ext z <;> simp [hPD]
          have hNoEq : exactSoldCommitment (restrictFinset brD P) ∅ =
              Commitment.singletonNo xD := by ext z <;> simp [hPD]
          rw [hYesEq] at hS1; rw [hNoEq] at hS0
          have hlist_top : ∀ l : List (ℝ≥0 × LCAChoice V),
              (∀ v, v ∈ LCAChoice.keysList l ↔
                v ∈ (rest.flatMap RootedTree.verts).toFinset ∧ v ∈ P) →
              ∀ v ∈ d.verts, LCAChoice.evalPricingList l v = ⊤ := fun l hl v hv => by
            have hvNot : v ∉ LCAChoice.keysList l := fun h =>
              hdNoP v hv ((hl v).mp h).2
            clear hl hrestSpec
            induction l with
            | nil => exact LCAChoice.evalPricingList_nil v
            | cons q rs ihq =>
              rcases q with ⟨qv, qc⟩
              rw [LCAChoice.keysList_cons, List.mem_append, not_or] at hvNot
              rw [LCAChoice.evalPricingList_cons,
                evalPricing_eq_top_of_notMem_keys qc qv hvNot.1, ihq hvNot.2, min_self]
          have hJY := hjoinX true p0 (lcaFoldPriceable P w rest).ret.sumYes
            p0 (lcaFoldPriceable P w rest).ret.locYes (fun _ => ⊤)
            (LCAChoice.evalPricingList (lcaFoldPriceable P w rest).ret.csYes)
            (hlist_top _ hrestSpec.2.2.2.1) (fun _ _ => rfl)
            hS1.2.2 hrestSpec.1
            (by
              refine (isFeasiblePricing_congr (fun _ _ => rfl) fun z _ => ?_).mp hS1.1
              by_cases hz : z = xD
              · subst hz; simp only [xD, ↓reduceIte]; rfl
              · have hz' : z.1 ≠ x := fun h => hz (Subtype.ext h)
                simp only [hz, hz', ↓reduceIte])
            (by
              refine Eq.trans ?_ hS1.2.1
              rw [revenue_eq_sum, revenue_eq_sum]
              refine Finset.sum_congr rfl fun z _ => congrArg ENNReal.toNNReal ?_
              by_cases hz : z = xD
              · subst hz; simp only [xD, ↓reduceIte]; rfl
              · have hz' : z.1 ≠ x := fun h => hz (Subtype.ext h)
                simp only [hz, hz', ↓reduceIte])
            hrestSpec.2.2.2.2.1 hrestSpec.2.2.2.2.2.1
          have hJN := hjoinX false 0 (lcaFoldPriceable P w rest).ret.sumNo
            0 0 (fun _ => ⊤)
            (LCAChoice.evalPricingList (lcaFoldPriceable P w rest).ret.csNo)
            (hlist_top _ hrestSpec.2.2.2.2.2.2.2.1) (fun _ _ => rfl)
            hS0.2.2 hrestSpec.2.1
            (by
              refine (isFeasiblePricing_congr (fun _ _ => rfl) fun z _ => ?_).mp hS0.1
              by_cases hz : z.1 = x <;> simp [hz])
            (by
              refine Eq.trans ?_ hS0.2.1
              rw [revenue_eq_sum, revenue_eq_sum]
              refine Finset.sum_congr rfl fun z _ => congrArg ENNReal.toNNReal ?_
              by_cases hz : z.1 = x <;> simp [hz])
            hrestSpec.2.2.2.2.2.2.2.2.1 hrestSpec.2.2.2.2.2.2.2.2.2
          have hkeysEq : ∀ v, (v ∈ (rest.flatMap RootedTree.verts).toFinset ∧ v ∈ P) ↔
              (v ∈ ((d :: rest).flatMap RootedTree.verts).toFinset ∧ v ∈ P) := fun v => by
            simp only [List.flatMap_cons, List.mem_toFinset, List.mem_append]
            exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩,
              fun ⟨h1, h2⟩ => ⟨h1.resolve_left fun hd => hdNoP v hd h2, h2⟩⟩
          have hpY_eq : ∀ z : {v // v ∈ Sall},
              (if z.1 = x then (if true =
                true then ((p0 + (lcaFoldPriceable P w rest).ret.locYes : ℝ≥0) : ℝ≥0∞) else ⊤)
               else min ⊤ (LCAChoice.evalPricingList (lcaFoldPriceable P w rest).ret.csYes z.1)) =
              (if z.1 = x then ((p0 + (lcaFoldPriceable P w rest).ret.locYes : ℝ≥0) : ℝ≥0∞)
               else LCAChoice.evalPricingList (lcaFoldPriceable P w rest).ret.csYes z.1) :=
            fun z => by simp
          have hpN_eq : ∀ z : {v // v ∈ Sall},
              (if z.1 = x then (if false = true then ((0 + 0 : ℝ≥0) : ℝ≥0∞) else ⊤)
               else min ⊤ (LCAChoice.evalPricingList (lcaFoldPriceable P w rest).ret.csNo z.1)) =
              (if z.1 = x then ⊤
               else LCAChoice.evalPricingList (lcaFoldPriceable P w rest).ret.csNo z.1) :=
            fun z => by simp
          have hJN1 := hJN.1
          rw [zero_add] at hJN1
          have hJN22 := hJN.2.2.trans (zero_add _)
          refine ⟨hJY.1, hJN1,
            hrestSpec.2.2.1, fun v => (hrestSpec.2.2.2.1 v).trans (hkeysEq v),
            (isFeasiblePricing_congr (fun _ _ => rfl) fun z _ => hpY_eq z).mp hJY.2.1,
            by refine Eq.trans ?_ hJY.2.2; rw [revenue_eq_sum, revenue_eq_sum]
               exact Finset.sum_congr rfl fun z _ => congrArg ENNReal.toNNReal (hpY_eq z).symm,
            hrestSpec.2.2.2.2.2.2.1, fun v => (hrestSpec.2.2.2.2.2.2.2.1 v).trans (hkeysEq v),
            (isFeasiblePricing_congr (fun _ _ => rfl) fun z _ => hpN_eq z).mp hJN.2.1,
            by refine Eq.trans ?_ hJN22
               rw [revenue_eq_sum, revenue_eq_sum]
               exact Finset.sum_congr rfl fun z _ => congrArg ENNReal.toNNReal (hpN_eq z).symm⟩
        | fixedWithPrice v m11 m10 m01 m00 rY rN cY cN =>
          rw [hret] at hdSpec
          have hbr := lcaBranchCombine_spec hT hxP (hxNotC d hdCs) (hxAdjC d hdCs) hdSpec
          dsimp only at hbr ⊢
          set cb := lcaBranchCombine m11 m10 m01 m00 rY rN cY cN
          have hlist_top : ∀ l : List (ℝ≥0 × LCAChoice V),
              (∀ w', w' ∈ LCAChoice.keysList l ↔
                w' ∈ (rest.flatMap RootedTree.verts).toFinset ∧ w' ∈ P) →
              ∀ w' ∈ d.verts, LCAChoice.evalPricingList l w' = ⊤ := fun l hl w' hw' => by
            have hvNot : w' ∉ LCAChoice.keysList l := fun h =>
              hdisjDR w' hw' (List.mem_toFinset.mp ((hl w').mp h).1)
            clear hl hrestSpec hdSpec hbr
            induction l with
            | nil => exact LCAChoice.evalPricingList_nil w'
            | cons q rs ihq =>
              rcases q with ⟨qv, qc⟩
              rw [LCAChoice.keysList_cons, List.mem_append, not_or] at hvNot
              rw [LCAChoice.evalPricingList_cons,
                evalPricing_eq_top_of_notMem_keys qc qv hvNot.1, ihq hvNot.2, min_self]
          have hch_top : ∀ (ch' : LCAChoice V) (pv' : ℝ≥0),
              (∀ w', w' ∈ ch'.keys ↔ w' ∈ d.verts.toFinset ∧ w' ∈ P) →
              ∀ w' ∈ rest.flatMap RootedTree.verts, ch'.evalPricing pv' w' = ⊤ :=
            fun ch' pv' hch w' hw' =>
              evalPricing_eq_top_of_notMem_keys ch' pv' fun h =>
                hdisjDR w' (List.mem_toFinset.mp ((hch w').mp h).1) hw'
          have hJY := hjoinX true cb.1.1 (lcaFoldPriceable P w rest).ret.sumYes
            cb.1.2.1 (lcaFoldPriceable P w rest).ret.locYes
            (cb.1.2.2.2.evalPricing cb.1.2.2.1)
            (LCAChoice.evalPricingList (lcaFoldPriceable P w rest).ret.csYes)
            (hlist_top _ hrestSpec.2.2.2.1) (hch_top _ _ hbr.2.2.2.1)
            hbr.1 hrestSpec.1
            (by simpa using hbr.2.2.2.2.1) (by simpa using hbr.2.2.2.2.2.1)
            hrestSpec.2.2.2.2.1 hrestSpec.2.2.2.2.2.1
          have hJN := hjoinX false cb.2.1 (lcaFoldPriceable P w rest).ret.sumNo
            0 0 (cb.2.2.2.evalPricing cb.2.2.1)
            (LCAChoice.evalPricingList (lcaFoldPriceable P w rest).ret.csNo)
            (hlist_top _ hrestSpec.2.2.2.2.2.2.2.1) (hch_top _ _ hbr.2.2.2.2.2.2.2.1)
            hbr.2.1 hrestSpec.2.1
            (by simpa using hbr.2.2.2.2.2.2.2.2.1) (by simpa using hbr.2.2.2.2.2.2.2.2.2)
            hrestSpec.2.2.2.2.2.2.2.2.1 hrestSpec.2.2.2.2.2.2.2.2.2
          have hkeysY : ∀ w', w' ∈ LCAChoice.keysList
              ((cb.1.2.2.1, cb.1.2.2.2) :: (lcaFoldPriceable P w rest).ret.csYes) ↔
              w' ∈ ((d :: rest).flatMap RootedTree.verts).toFinset ∧ w' ∈ P := fun w' => by
            simp only [LCAChoice.keysList_cons, List.flatMap_cons, List.mem_append,
              hbr.2.2.2.1, hrestSpec.2.2.2.1, List.mem_toFinset]
            tauto
          have hkeysN : ∀ w', w' ∈ LCAChoice.keysList
              ((cb.2.2.1, cb.2.2.2) :: (lcaFoldPriceable P w rest).ret.csNo) ↔
              w' ∈ ((d :: rest).flatMap RootedTree.verts).toFinset ∧ w' ∈ P := fun w' => by
            simp only [LCAChoice.keysList_cons, List.flatMap_cons, List.mem_append,
              hbr.2.2.2.2.2.2.2.1, hrestSpec.2.2.2.2.2.2.2.1, List.mem_toFinset]
            tauto
          have hndY : (LCAChoice.keysList
              ((cb.1.2.2.1, cb.1.2.2.2) :: (lcaFoldPriceable P w rest).ret.csYes)).Nodup := by
            rw [LCAChoice.keysList_cons, List.nodup_append]
            refine ⟨hbr.2.2.1, hrestSpec.2.2.1, fun a ha b hb hab => ?_⟩
            subst hab
            exact hdisjDR a (List.mem_toFinset.mp ((hbr.2.2.2.1 a).mp ha).1)
              (List.mem_toFinset.mp ((hrestSpec.2.2.2.1 a).mp hb).1)
          have hndN : (LCAChoice.keysList
              ((cb.2.2.1, cb.2.2.2) :: (lcaFoldPriceable P w rest).ret.csNo)).Nodup := by
            rw [LCAChoice.keysList_cons, List.nodup_append]
            refine ⟨hbr.2.2.2.2.2.2.1, hrestSpec.2.2.2.2.2.2.1, fun a ha b hb hab => ?_⟩
            subst hab
            exact hdisjDR a (List.mem_toFinset.mp ((hbr.2.2.2.2.2.2.2.1 a).mp ha).1)
              (List.mem_toFinset.mp ((hrestSpec.2.2.2.2.2.2.2.1 a).mp hb).1)
          have hminY : ∀ z : {w' // w' ∈ Sall},
              (if z.1 = x then
                  ((cb.1.2.1 + (lcaFoldPriceable P w rest).ret.locYes : ℝ≥0) : ℝ≥0∞)
               else LCAChoice.evalPricingList
                 ((cb.1.2.2.1, cb.1.2.2.2) :: (lcaFoldPriceable P w rest).ret.csYes) z.1) =
              (if z.1 = x then
                  (if true = true then
                    ((cb.1.2.1 + (lcaFoldPriceable P w rest).ret.locYes : ℝ≥0) : ℝ≥0∞)
                   else ⊤)
               else min (cb.1.2.2.2.evalPricing cb.1.2.2.1 z.1)
                 (LCAChoice.evalPricingList (lcaFoldPriceable P w rest).ret.csYes z.1)) := fun z =>
            by rw [LCAChoice.evalPricingList_cons]; rfl
          have hminN : ∀ z : {w' // w' ∈ Sall},
              (if z.1 = x then ⊤ else LCAChoice.evalPricingList
                ((cb.2.2.1, cb.2.2.2) :: (lcaFoldPriceable P w rest).ret.csNo) z.1) =
              (if z.1 = x then (if false = true then ((0 + 0 : ℝ≥0) : ℝ≥0∞) else ⊤)
               else min (cb.2.2.2.evalPricing cb.2.2.1 z.1)
                (LCAChoice.evalPricingList (lcaFoldPriceable P w rest).ret.csNo z.1)) := fun z =>
            by rw [LCAChoice.evalPricingList_cons]; rfl
          refine ⟨hJY.1, hJN.1, hndY, hkeysY,
            (isFeasiblePricing_congr (fun _ _ => rfl) fun z _ => (hminY z).symm).mp hJY.2.1,
            by refine Eq.trans ?_ hJY.2.2; rw [revenue_eq_sum, revenue_eq_sum]
               exact Finset.sum_congr rfl fun z _ => congrArg ENNReal.toNNReal (hminY z),
            hndN, hkeysN,
            (isFeasiblePricing_congr (fun _ _ => rfl) fun z _ => (hminN z).symm).mp hJN.2.1,
            by refine Eq.trans ?_ hJN.2.2; rw [revenue_eq_sum, revenue_eq_sum]
               exact Finset.sum_congr rfl fun z _ => congrArg ENNReal.toNNReal (hminN z)⟩
    have hf := hfold cs (fun _ h => h) hnd'.2
    have hS_eq : (RootedTree.node x cs).verts.toFinset =
        insert x (cs.flatMap RootedTree.verts).toFinset := by
      rw [RootedTree.verts_node, List.toFinset_cons]
    let eNode : {v // v ∈ (RootedTree.node x cs).verts.toFinset} ≃
        {v // v ∈ insert x (cs.flatMap RootedTree.verts).toFinset} :=
      { toFun := fun z => ⟨z.1, hS_eq ▸ z.2⟩
        invFun := fun z => ⟨z.1, hS_eq.symm ▸ z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have heNode_adj : ∀ a₁ a₂,
        (inducedSubgraph T (RootedTree.node x cs).verts.toFinset).Adj a₁ a₂ ↔
        (inducedSubgraph T (insert x (cs.flatMap RootedTree.verts).toFinset)).Adj
          (eNode a₁) (eNode a₂) := fun _ _ => Iff.rfl
    have hisoNodeY := iso_isFeasiblePricing_iff eNode heNode_adj
      (PA := restrictFinset (RootedTree.node x cs).verts.toFinset P)
      (PB := restrictFinset (insert x (cs.flatMap RootedTree.verts).toFinset) P)
      (fun _ => by simp [eNode])
      (wA := fun z => w z.1) (wB := fun z => w z.1) (fun _ => rfl)
      (CA := Commitment.singletonYes ⟨(RootedTree.node x cs).root,
        List.mem_toFinset.mpr (RootedTree.root_mem_verts _)⟩)
      (CB := Commitment.singletonYes ⟨x, Finset.mem_insert_self x _⟩)
      (fun _ => by simp [Subtype.ext_iff, eNode, RootedTree.root_node]) (fun _ => by simp)
      (pA := fun z => (LCAChoice.mk x true (lcaFoldPriceable P w cs).ret.locYes
          (lcaFoldPriceable P w cs).ret.csYes).evalPricing 0 z.1)
      (pB := fun z => if z.1 = x then ((lcaFoldPriceable P w cs).ret.locYes : ℝ≥0∞)
          else LCAChoice.evalPricingList (lcaFoldPriceable P w cs).ret.csYes z.1)
      (fun z => by rw [LCAChoice.evalPricing_mk]; simp only [zero_add, ↓reduceIte]; rfl)
    have hisoNodeN := iso_isFeasiblePricing_iff eNode heNode_adj
      (PA := restrictFinset (RootedTree.node x cs).verts.toFinset P)
      (PB := restrictFinset (insert x (cs.flatMap RootedTree.verts).toFinset) P)
      (fun _ => by simp [eNode])
      (wA := fun z => w z.1) (wB := fun z => w z.1) (fun _ => rfl)
      (CA := Commitment.singletonNo ⟨(RootedTree.node x cs).root,
        List.mem_toFinset.mpr (RootedTree.root_mem_verts _)⟩)
      (CB := Commitment.singletonNo ⟨x, Finset.mem_insert_self x _⟩)
      (fun _ => by simp) (fun _ => by simp [Subtype.ext_iff, eNode, RootedTree.root_node])
      (pA := fun z => (LCAChoice.mk x false 0
          (lcaFoldPriceable P w cs).ret.csNo).evalPricing 0 z.1)
      (pB := fun z => if z.1 = x then ⊤
          else LCAChoice.evalPricingList (lcaFoldPriceable P w cs).ret.csNo z.1)
      (fun z => by rw [LCAChoice.evalPricing_mk]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
    dsimp only
    rw [LCANodeSpec_priceable_iff]
    refine ⟨by rw [RootedTree.root_node], by rw [RootedTree.root_node]; exact hxP,
      LCAChoice.root_mk .., LCAChoice.sold_mk .., LCAChoice.root_mk .., LCAChoice.sold_mk ..,
      ?_, ?_, ?_, ?_, hisoNodeY.1.mpr hf.2.2.2.2.1, hisoNodeY.2.trans hf.2.2.2.2.2.1,
      ?_, ?_, hisoNodeN.1.mpr hf.2.2.2.2.2.2.2.2.1, hisoNodeN.2.trans hf.2.2.2.2.2.2.2.2.2⟩
    · exact hf.1.trans (iso_optRev_eq eNode heNode_adj
        (PA := restrictFinset (RootedTree.node x cs).verts.toFinset P)
        (PB := restrictFinset (insert x (cs.flatMap RootedTree.verts).toFinset) P)
        (fun _ => by simp [eNode]) (wA := fun z => w z.1) (wB := fun z => w z.1) (fun _ => rfl)
        (CA := Commitment.singletonYes ⟨(RootedTree.node x cs).root,
          List.mem_toFinset.mpr (RootedTree.root_mem_verts _)⟩)
        (CB := Commitment.singletonYes ⟨x, Finset.mem_insert_self x _⟩)
        (fun _ => by simp [Subtype.ext_iff, eNode, RootedTree.root_node]) (fun _ => by simp)).symm
    · exact hf.2.1.trans (iso_optRev_eq eNode heNode_adj
        (PA := restrictFinset (RootedTree.node x cs).verts.toFinset P)
        (PB := restrictFinset (insert x (cs.flatMap RootedTree.verts).toFinset) P)
        (fun _ => by simp [eNode]) (wA := fun z => w z.1) (wB := fun z => w z.1) (fun _ => rfl)
        (CA := Commitment.singletonNo ⟨(RootedTree.node x cs).root,
          List.mem_toFinset.mpr (RootedTree.root_mem_verts _)⟩)
        (CB := Commitment.singletonNo ⟨x, Finset.mem_insert_self x _⟩)
        (fun _ => by simp) (fun _ => by simp [Subtype.ext_iff, eNode, RootedTree.root_node])).symm
    · rw [LCAChoice.keys_mk, List.nodup_cons]
      exact ⟨fun h => hnd'.1 (List.mem_toFinset.mp ((hf.2.2.2.1 x).mp h).1), hf.2.2.1⟩
    · intro v; simp only [LCAChoice.keys_mk, List.mem_cons, hf.2.2.2.1, hS_eq, Finset.mem_insert]
      exact ⟨fun h => h.elim (fun heq => ⟨Or.inl heq, heq ▸ hxP⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩),
        fun ⟨h1, h2⟩ => h1.imp id fun hv => ⟨hv, h2⟩⟩
    · rw [LCAChoice.keys_mk, List.nodup_cons]
      exact ⟨fun h => hnd'.1 (List.mem_toFinset.mp ((hf.2.2.2.2.2.2.2.1 x).mp h).1),
        hf.2.2.2.2.2.2.1⟩
    · intro v
      simp only [LCAChoice.keys_mk, List.mem_cons, hf.2.2.2.2.2.2.2.1, hS_eq, Finset.mem_insert]
      exact ⟨fun h => h.elim (fun heq => ⟨Or.inl heq, heq ▸ hxP⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩),
        fun ⟨h1, h2⟩ => h1.imp id fun hv => ⟨hv, h2⟩⟩
  · exact lcaDPAux_node_fixed_spec w x cs hatMostOne hnd' hdisj hnoCrossC hxAdjC hchildIH hxP

/-- **Theorem `thm:LCA-correct` (Section 1.2, lines 252–254 & Section 3.1, line 836 of
`arXiv:2607.16078`)**: on any LCA tree `T` rooted at `t` with independent priceable set `P` and
arbitrary nonnegative weights `w : V → ℝ≥0`, `solveLCATree P w t` computes both the exact optimal
revenue and an explicit feasible optimal pricing in strictly linear time `≤ 4 * t.size`. -/
theorem solveLCATree_spec [Finite V] [DecidableEq V] {T : SimpleGraph V} {t : RootedTree V}
    (ht : t.IsRootingOf T) {P : Finset V} (hInd : T.IsIndepSet (P : Set V))
    (hLCA : IsLCATree T P t.root) (w : V → ℝ≥0) :
    let res := solveLCATree P w t
    let p := priceLookup res.ret.2
    res.time ≤ 4 * t.size ∧
    WithBot.some ((res.ret.1 : ℝ≥0∞)) = optRev T P w Commitment.empty ∧
    IsFeasiblePricing T P w Commitment.empty p ∧
    revenue P p = res.ret.1 := by
  have hT : T.IsTree := ht.isTree
  have hSub := RootedTree.isLCASubtree_of_isLCATree ht hLCA
  have hspec := lcaDPAux_spec hT hInd w t hSub fun a _ b _ => (ht.adj_iff a b).symm
  have htime := solveLCATree_time_le P w t
  cases hret : (lcaDPAux P w t).ret with
  | pureFixed _ _ =>
    rw [hret, LCANodeSpec_pureFixed_iff] at hspec
    exact absurd hLCA.root_mem (hspec.1 t.root (RootedTree.root_mem_verts t))
  | fixedWithPrice _ _ _ _ _ _ _ _ _ =>
    rw [hret, LCANodeSpec_fixedWithPrice_iff] at hspec
    exact absurd hLCA.root_mem hspec.1
  | priceable u revY revN chY chN =>
    rw [hret, LCANodeSpec_priceable_iff] at hspec
    rcases hspec with ⟨rfl, _, _, _, _, _, hoptY, hoptN, hchYNd, hchYKeys, hfeasY, hrevY,
      hchNNd, hchNKeys, hfeasN, hrevN⟩
    let eAll : {v // v ∈ t.verts.toFinset} ≃ V :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, List.mem_toFinset.mpr (ht.mem_all v)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have heAll_adj : ∀ a₁ a₂, (inducedSubgraph T t.verts.toFinset).Adj a₁ a₂ ↔
        T.Adj (eAll a₁) (eAll a₂) := fun _ _ => Iff.rfl
    have hoptY' : WithBot.some (revY : ℝ≥0∞) = optRev T P w (Commitment.singletonYes t.root) :=
      hoptY.trans (iso_optRev_eq eAll heAll_adj
        (PA := restrictFinset t.verts.toFinset P) (PB := P) (fun _ => by simp [eAll])
        (wA := fun x => w x.1) (wB := w) (fun _ => rfl)
        (CA := Commitment.singletonYes ⟨t.root,
          List.mem_toFinset.mpr (RootedTree.root_mem_verts t)⟩)
        (CB := Commitment.singletonYes t.root)
        (fun _ => by simp [Subtype.ext_iff, eAll]) (fun _ => by simp))
    have hoptN' : WithBot.some (revN : ℝ≥0∞) = optRev T P w (Commitment.singletonNo t.root) :=
      hoptN.trans (iso_optRev_eq eAll heAll_adj
        (PA := restrictFinset t.verts.toFinset P) (PB := P) (fun _ => by simp [eAll])
        (wA := fun x => w x.1) (wB := w) (fun _ => rfl)
        (CA := Commitment.singletonNo ⟨t.root, List.mem_toFinset.mpr (RootedTree.root_mem_verts t)⟩)
        (CB := Commitment.singletonNo t.root)
        (fun _ => by simp) (fun _ => by simp [Subtype.ext_iff, eAll]))
    have hoptAll : optRev T P w Commitment.empty = WithBot.some ((max revY revN : ℝ≥0) : ℝ≥0∞) := by
      rw [optRev_root_eq_max T P w t.root, ← hoptY', ← hoptN']
      simp [ENNReal.coe_max]
    have hweaken : ∀ {C : Commitment V} {p : Pricing V},
        IsFeasiblePricing T P w C p → IsFeasiblePricing T P w Commitment.empty p := fun hp => by
      obtain ⟨X, h1, h2, h3, _⟩ := hp.exists_witness
      exact isFeasiblePricing_of_witness h1 h2 h3 (Commitment.satisfies_empty X)
    dsimp only
    rw [solveLCATree_of_priceable hret]
    by_cases hle : revN ≤ revY
    · simp only [hle, ↓reduceIte]
      have hex := extractPricesAcc_spec chY 0 []
      have hagree : ∀ v ∈ P, priceLookup (extractPricesAcc 0 [] chY).ret v = chY.evalPricing 0 v :=
        fun v hvP => (hex.2.2 hchYNd v).1
          ((hchYKeys v).mpr ⟨List.mem_toFinset.mpr (ht.mem_all v), hvP⟩)
      have hisoY := iso_isFeasiblePricing_iff eAll heAll_adj
        (PA := restrictFinset t.verts.toFinset P) (PB := P) (fun _ => by simp [eAll])
        (wA := fun x => w x.1) (wB := w) (fun _ => rfl)
        (CA := Commitment.singletonYes ⟨t.root,
          List.mem_toFinset.mpr (RootedTree.root_mem_verts t)⟩)
        (CB := Commitment.singletonYes t.root)
        (fun _ => by simp [Subtype.ext_iff, eAll]) (fun _ => by simp)
        (pA := fun x => chY.evalPricing 0 x.1) (pB := chY.evalPricing 0) (fun _ => rfl)
      have hfeasT : IsFeasiblePricing T P w (Commitment.singletonYes t.root) (chY.evalPricing 0) :=
        hisoY.1.mp hfeasY
      have hrevT : revenue P (chY.evalPricing 0) = revY := hisoY.2.symm.trans hrevY
      refine ⟨by simpa only [solveLCATree_of_priceable hret, hle, ↓reduceIte] using htime,
        by rw [hoptAll, max_eq_left hle],
        hweaken
          ((isFeasiblePricing_congr (fun _ _ => rfl) fun v hv => (hagree v hv).symm).mp hfeasT),
        by rw [← hrevT, revenue_eq_sum, revenue_eq_sum]
           exact Finset.sum_congr rfl fun v hv => congrArg ENNReal.toNNReal (hagree v hv)⟩
    · simp only [hle, ↓reduceIte]
      have hex := extractPricesAcc_spec chN 0 []
      have hagree : ∀ v ∈ P, priceLookup (extractPricesAcc 0 [] chN).ret v = chN.evalPricing 0 v :=
        fun v hvP => (hex.2.2 hchNNd v).1
          ((hchNKeys v).mpr ⟨List.mem_toFinset.mpr (ht.mem_all v), hvP⟩)
      have hisoN := iso_isFeasiblePricing_iff eAll heAll_adj
        (PA := restrictFinset t.verts.toFinset P) (PB := P) (fun _ => by simp [eAll])
        (wA := fun x => w x.1) (wB := w) (fun _ => rfl)
        (CA := Commitment.singletonNo ⟨t.root, List.mem_toFinset.mpr (RootedTree.root_mem_verts t)⟩)
        (CB := Commitment.singletonNo t.root)
        (fun _ => by simp) (fun _ => by simp [Subtype.ext_iff, eAll])
        (pA := fun x => chN.evalPricing 0 x.1) (pB := chN.evalPricing 0) (fun _ => rfl)
      have hfeasT : IsFeasiblePricing T P w (Commitment.singletonNo t.root) (chN.evalPricing 0) :=
        hisoN.1.mp hfeasN
      have hrevT : revenue P (chN.evalPricing 0) = revN := hisoN.2.symm.trans hrevN
      refine ⟨by simpa only [solveLCATree_of_priceable hret, hle, ↓reduceIte] using htime,
        by rw [hoptAll, max_eq_right (le_of_not_ge hle)],
        hweaken
          ((isFeasiblePricing_congr (fun _ _ => rfl) fun v hv => (hagree v hv).symm).mp hfeasT),
        by rw [← hrevT, revenue_eq_sum, revenue_eq_sum]
           exact Finset.sum_congr rfl fun v hv => congrArg ENNReal.toNNReal (hagree v hv)⟩

/-- **Full Theorem `thm:LCA-correct` without independence assumption**: `solveLCATreeGeneral P w t`
runs in at most `6 * t.size` steps, returns `⊤` iff `optRev = ⊤` (adjacent priceable vertices),
and otherwise returns `some (optVal, priceList)` attaining the exact optimal value and pricing. -/
theorem solveLCATreeGeneral_spec [Finite V] [DecidableEq V] {T : SimpleGraph V} {t : RootedTree V}
    (ht : t.IsRootingOf T) {P : Finset V} (hLCA : IsLCATree T P t.root) (w : V → ℝ≥0) :
    let res := solveLCATreeGeneral P w t
    res.time ≤ 6 * t.size ∧
    match res.ret with
    | ⊤ => optRev T P w Commitment.empty = WithBot.some ⊤
    | some (val, ls) =>
      WithBot.some (val : ℝ≥0∞) = optRev T P w Commitment.empty ∧
      IsFeasiblePricing T P w Commitment.empty (priceLookup ls) ∧
      revenue P (priceLookup ls) = val := by
  refine ⟨solveLCATreeGeneral_time_le P w t, ?_⟩
  cases hchk : (hasAdjPriceable P t).ret with
  | true =>
    rw [solveLCATreeGeneral_of_hasAdj hchk]
    obtain ⟨a, b, hab, haP, hbP⟩ := (hasAdjPriceable_ret_iff P t).mp hchk
    exact optRev_eq_top_of_adj_priceable haP hbP ((ht.adj_iff a b).mp hab)
  | false =>
    rw [solveLCATreeGeneral_of_not_hasAdj hchk]
    have hInd : T.IsIndepSet (P : Set V) := by
      intro a ha b hb _ hab
      have htrue := (hasAdjPriceable_ret_iff P t).mpr ⟨a, b, (ht.adj_iff a b).mpr hab, ha, hb⟩
      rw [hchk] at htrue; exact Bool.false_ne_true htrue
    have h := solveLCATree_spec ht hInd hLCA w
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

end LinearTimeLCATrees

end Papers.arxiv_2607_16078
