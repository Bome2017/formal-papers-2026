module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinni Lin, Fernando Antoneli, Yangyang
   Wang, "Automated Classification of Homeostasis Structure in Input-Output Networks",
   arXiv:2603.08882 (v1), https://arxiv.org/abs/2603.08882v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homeostasis.BlockFactorization
public import PaperLib.Dynamics.Homeostasis.BlockIrreducibility
public import PaperLib.Dynamics.Homeostasis.CoreReduction
public import PaperLib.Dynamics.Homeostasis.CycleSeparation
public import PaperLib.Dynamics.Homeostasis.MultipleInput
public import PaperLib.Dynamics.Homeostasis.VectorDeterminant
public import Papers.arxiv_2603_08882.AugmentedMISO

import Mathlib.Tactic.FinCases

/-!
# Hepatic One-Carbon Metabolism Network and `met`-Input Classifications

Formalizes the network definitions and `met`-input structural classifications in Subsection 4.4
(`\label{sec:sexdiff}`, Table 5, and Figures 13–14) of Xinni Lin, Fernando Antoneli, and Yangyang
Wang, *Automated Classification of Homeostasis Structure in Input-Output Networks*
(`arXiv:2603.08882v1`), under standard Lean axioms:

1. **17-node biochemical network and 18-node `MTHFR`-augmented network**: `oneCarbonDigraph`,
   `oneCarbonMthfrInputs`, `oneCarbonMthfrAugDigraph`, `oneCarbonMisoInputs`,
   `oneCarbonMisoSupports`, and core-set equivalence across all four input-output configurations
   (`oneCarbon_coreVertexSet_all`).
2. **Exhaustive structural classifications for the `met` input**:
   - `met → cho` (54 `ιo`-simple paths, `A₁ = {bet-ald}`, blocks `L'(met, sam)`, `L'(sam, pc)`,
     `L'(pc, cho)`): `oneCarbon_met_cho_classification`.
   - `met → hcy` (45 `ιo`-simple paths, 0 no-cycle appendages, blocks `L'(met, sam)`,
     `L'(sam, hcy)`): `oneCarbon_met_hcy_classification`.

The `MTHFR`-input classifications and the pleiotropic vs. coincidental dichotomy appear in
`Papers.arxiv_2603_08882.OneCarbonMTHFR` and `Papers.arxiv_2603_08882.OneCarbonPleiotropy`.
-/

public section

namespace Papers.arxiv_2603_08882

open Dynamics Filter Finset Function Matrix Relation
open scoped Topology

/-! ### Section 1: 17-Node Network Definitions, Augmentation, and Core Equivalence -/

section NetworkDefs

/-- Node `1` (`met`, Methionine) of the hepatic one-carbon network (Table 5). -/
abbrev oc_met : Fin 17 := 0
/-- Node `2` (`sam`, S-adenosylmethionine). -/ abbrev oc_sam : Fin 17 := 1
/-- Node `3` (`sah`, S-adenosylhomocysteine). -/ abbrev oc_sah : Fin 17 := 2
/-- Node `4` (`hcy`, Homocysteine). -/ abbrev oc_hcy : Fin 17 := 3
/-- Node `5` (`dhf`, Dihydrofolate). -/ abbrev oc_dhf : Fin 17 := 4
/-- Node `6` (`thf`, Tetrahydrofolate). -/ abbrev oc_thf : Fin 17 := 5
/-- Node `7` (`fthf`, 10-formyltetrahydrofolate). -/ abbrev oc_fthf : Fin 17 := 6
/-- Node `8` (`ch`, 5,10-methenyltetrahydrofolate). -/ abbrev oc_ch : Fin 17 := 7
/-- Node `9` (`ch2`, 5,10-methylenetetrahydrofolate). -/ abbrev oc_ch2 : Fin 17 := 8
/-- Node `10` (`mthf`, 5-methyltetrahydrofolate). -/ abbrev oc_mthf : Fin 17 := 9
/-- Node `11` (`gnmt`, Glycine N-methyltransferase). -/ abbrev oc_gnmt : Fin 17 := 10
/-- Node `12` (`gnmtf`, GNMT-5mTHF). -/ abbrev oc_gnmtf : Fin 17 := 11
/-- Node `13` (`fgnmtf`, 5mTHF-GNMT-5mTHF). -/ abbrev oc_fgnmtf : Fin 17 := 12
/-- Node `14` (`bet`, Betaine). -/ abbrev oc_bet : Fin 17 := 13
/-- Node `15` (`bet-ald`, Betaine aldehyde). -/ abbrev oc_betald : Fin 17 := 14
/-- Node `16` (`cho`, Choline). -/ abbrev oc_cho : Fin 17 := 15
/-- Node `17` (`pc`, PtCho). -/ abbrev oc_pc : Fin 17 := 16

/-- Sorted out-neighbor lists for the 53 directed arcs of the 17-node hepatic one-carbon network. -/
@[expose] def oneCarbonOutNeighbors (u : Fin 17) : List (Fin 17) :=
  match u.1 with
  | 0 => [1]
  | 1 => [0, 2, 3, 8, 9, 13, 16]
  | 2 => [0, 1, 3, 9, 13, 16]
  | 3 => [0, 2, 5, 9, 13]
  | 4 => [5]
  | 5 => [6, 8]
  | 6 => [5, 7]
  | 7 => [6, 8]
  | 8 => [4, 5, 7, 9]
  | 9 => [0, 1, 3, 5, 10, 11, 12]
  | 10 => [1, 2, 9, 11]
  | 11 => [1, 2, 9, 10, 12]
  | 12 => [9, 11]
  | 13 => [0, 3]
  | 14 => [13]
  | 15 => [14]
  | 16 => [15]
  | _ => []

/-- Decidable adjacency table for the 53 directed arcs of `oneCarbonDigraph`. -/
@[expose] def oneCarbonAdjBool (u v : Fin 17) : Bool :=
  (oneCarbonOutNeighbors u).contains v

/-- The 17-node hepatic one-carbon metabolism digraph (`\label{sec:sexdiff}`, Table 5). -/
@[expose] def oneCarbonDigraph : Digraph (Fin 17) :=
  ⟨fun u v ↦ oneCarbonAdjBool u v = true⟩

instance instDecidableRelOneCarbonAdj : DecidableRel oneCarbonDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (oneCarbonAdjBool u v = true))

/-- Characterization of adjacency in `oneCarbonDigraph` via `oneCarbonOutNeighbors`. -/
@[simp, grind =] theorem oneCarbonDigraph_adj_iff_mem {u v : Fin 17} :
    oneCarbonDigraph.Adj u v ↔ v ∈ oneCarbonOutNeighbors u := by
  simp [oneCarbonDigraph, oneCarbonAdjBool, List.contains_eq_mem]

/-- The two input nodes `(ch2, mthf)` affected by MTHFR activity. -/
@[expose] def oneCarbonMthfrInputs : Fin 2 → Fin 17 := ![oc_ch2, oc_mthf]

/-- Definitional unfolding of `oneCarbonMthfrInputs`. -/
theorem oneCarbonMthfrInputs_def : oneCarbonMthfrInputs = ![oc_ch2, oc_mthf] := by rfl

/-- The 18-node MTHFR-augmented input-output digraph `G^◇` (`none = MTHFR`, `some v = v`). -/
@[expose] def oneCarbonMthfrAugDigraph : Digraph (Option (Fin 17)) :=
  augmentedDigraph oneCarbonDigraph oneCarbonMthfrInputs

/-- Definitional unfolding of `oneCarbonMthfrAugDigraph`. -/
theorem oneCarbonMthfrAugDigraph_def :
    oneCarbonMthfrAugDigraph = augmentedDigraph oneCarbonDigraph oneCarbonMthfrInputs := by rfl

/-- Decidable adjacency table for `oneCarbonMthfrAugDigraph`. -/
@[expose] def oneCarbonMthfrAdjBool (r c : Option (Fin 17)) : Bool :=
  match r, c with
  | none, none => true
  | none, some v => v == oc_ch2 || v == oc_mthf
  | some _, none => false
  | some u, some v => oneCarbonAdjBool u v

theorem oneCarbonMthfrAugDigraph_adj_iff_bool (r c : Option (Fin 17)) :
    oneCarbonMthfrAugDigraph.Adj r c ↔ oneCarbonMthfrAdjBool r c = true := by
  rcases r with _ | u <;> rcases c with _ | v
  · simp [oneCarbonMthfrAugDigraph, oneCarbonMthfrAdjBool, augmentedDigraph_adj_none_none]
  · simp only [oneCarbonMthfrAugDigraph, augmentedDigraph_adj_none_some, Set.mem_range,
      oneCarbonMthfrInputs, oneCarbonMthfrAdjBool, Bool.or_eq_true, beq_iff_eq]
    exact ⟨fun ⟨m, hm⟩ ↦ by fin_cases m <;> simp [hm.symm],
      fun h ↦ h.elim (fun hv ↦ ⟨0, hv.symm⟩) (fun hv ↦ ⟨1, hv.symm⟩)⟩
  · simp [oneCarbonMthfrAugDigraph, oneCarbonMthfrAdjBool, augmentedDigraph_adj_some_none]
  · simp [oneCarbonMthfrAugDigraph, oneCarbonMthfrAdjBool, augmentedDigraph_adj_some_some,
      oneCarbonDigraph, oneCarbonAdjBool]

instance instDecidableRelMthfrAugAdj : DecidableRel oneCarbonMthfrAugDigraph.Adj :=
  fun r c ↦ decidable_of_iff (oneCarbonMthfrAdjBool r c = true)
    (oneCarbonMthfrAugDigraph_adj_iff_bool r c).symm

/-- Full MISO input node vector `![oc_met, oc_ch2, oc_mthf]` for both parameters `(met, MTHFR)`. -/
@[expose] def oneCarbonMisoInputs : Fin 3 → Fin 17 := ![oc_met, oc_ch2, oc_mthf]

/-- Definitional unfolding of `oneCarbonMisoInputs`. -/
theorem oneCarbonMisoInputs_def : oneCarbonMisoInputs = ![oc_met, oc_ch2, oc_mthf] := by rfl

/-- Parameter input-node support map `S 0 = {0}` (`met`) and `S 1 = {1, 2}` (`MTHFR`). -/
@[expose] def oneCarbonMisoSupports : Fin 2 → Set (Fin 3) := ![{0}, {1, 2}]

/-- Definitional unfolding of `oneCarbonMisoSupports`. -/
theorem oneCarbonMisoSupports_def : oneCarbonMisoSupports = ![{0}, {1, 2}] := by rfl

private lemma reflTransGen_of_walk {W : Type*} {G : Digraph W} :
    ∀ u L v, (u :: (L ++ [v])).IsChain G.Adj → ReflTransGen G.Adj u v
  | _, [], _, h => .single (List.isChain_cons_cons.mp h).1
  | _, w :: tl, v, h => .head (List.isChain_cons_cons.mp h).1
      (reflTransGen_of_walk w tl v (List.isChain_cons_cons.mp h).2)

private lemma oneCarbon_isCore_met_cho_and_hcy :
    IsCoreSISO oneCarbonDigraph oc_met oc_cho ∧ IsCoreSISO oneCarbonDigraph oc_met oc_hcy := by
  let w (u : Fin 17) (L : List (Fin 17)) (v : Fin 17)
      (h : (u :: (L ++ [v])).IsChain oneCarbonDigraph.Adj := by decide) :=
    reflTransGen_of_walk u L v h
  have hFromMet : ∀ v : Fin 17, IsDownstream oneCarbonDigraph oc_met v := fun v ↦ by
    fin_cases v
    exacts [.refl, w 0 [] 1, w 0 [1] 2, w 0 [1] 3, w 0 [1, 8] 4, w 0 [1, 3] 5,
      w 0 [1, 3, 5] 6, w 0 [1, 3, 5, 6] 7, w 0 [1] 8, w 0 [1] 9, w 0 [1, 9] 10,
      w 0 [1, 9] 11, w 0 [1, 9] 12, w 0 [1] 13, w 0 [1, 16, 15] 14, w 0 [1, 16] 15,
      w 0 [1] 16]
  have hToCho : ∀ v : Fin 17, IsUpstream oneCarbonDigraph oc_cho v := fun v ↦ by
    fin_cases v
    exacts [w 0 [1] 16 |>.trans (w 16 [] 15), w 1 [] 16 |>.trans (w 16 [] 15),
      w 2 [] 16 |>.trans (w 16 [] 15), w 3 [2] 16 |>.trans (w 16 [] 15),
      w 4 [5, 8, 9, 1] 16 |>.trans (w 16 [] 15), w 5 [8, 9, 1] 16 |>.trans (w 16 [] 15),
      w 6 [7, 8, 9, 1] 16 |>.trans (w 16 [] 15), w 7 [8, 9, 1] 16 |>.trans (w 16 [] 15),
      w 8 [9, 1] 16 |>.trans (w 16 [] 15), w 9 [1] 16 |>.trans (w 16 [] 15),
      w 10 [1] 16 |>.trans (w 16 [] 15), w 11 [1] 16 |>.trans (w 16 [] 15),
      w 12 [9, 1] 16 |>.trans (w 16 [] 15), w 13 [0, 1] 16 |>.trans (w 16 [] 15),
      w 14 [13, 0, 1] 16 |>.trans (w 16 [] 15), .refl, w 16 [] 15]
  have hToHcy : ∀ v : Fin 17, IsUpstream oneCarbonDigraph oc_hcy v := fun v ↦ by
    fin_cases v
    exacts [w 0 [1] 3, w 1 [] 3, w 2 [] 3, .refl, w 4 [5, 8, 9] 3, w 5 [8, 9] 3,
      w 6 [7, 8, 9] 3, w 7 [8, 9] 3, w 8 [9] 3, w 9 [] 3, w 10 [9] 3, w 11 [9] 3,
      w 12 [9] 3, w 13 [] 3, w 14 [13] 3, w 15 [14, 13] 3, w 16 [15, 14, 13] 3]
  exact ⟨fun v ↦ ⟨hFromMet v, hToCho v⟩, fun v ↦ ⟨hFromMet v, hToHcy v⟩⟩

private lemma oneCarbon_isDownstream_from_ch2 (v : Fin 17) :
    IsDownstream oneCarbonDigraph oc_ch2 v := by
  let w (u : Fin 17) (L : List (Fin 17)) (v : Fin 17)
      (h : (u :: (L ++ [v])).IsChain oneCarbonDigraph.Adj := by decide) :=
    reflTransGen_of_walk u L v h
  fin_cases v
  exacts [w 8 [9] 0, w 8 [9] 1, w 8 [9, 1] 2, w 8 [9] 3, w 8 [] 4, w 8 [] 5,
    w 8 [5] 6, w 8 [] 7, .refl, w 8 [] 9, w 8 [9] 10, w 8 [9] 11, w 8 [9] 12,
    w 8 [9, 1] 13, w 8 [9, 1, 16, 15] 14, w 8 [9, 1, 16] 15, w 8 [9, 1] 16]

/-- **Core Vertex Set Equivalence Across All 4 Configurations**:
every node of the 17-node network lies in the core for `met → cho` and `met → hcy`, every node
of the 18-node augmented network lies in the core for `MTHFR → cho` and `MTHFR → hcy`, and both
MISO specialized core sets equal `Set.univ` for every parameter and output choice. -/
theorem oneCarbon_coreVertexSet_all :
    (IsCoreSISO oneCarbonDigraph oc_met oc_cho ∧
      coreVertexSet oneCarbonDigraph oc_met oc_cho = Set.univ) ∧
    (IsCoreSISO oneCarbonDigraph oc_met oc_hcy ∧
      coreVertexSet oneCarbonDigraph oc_met oc_hcy = Set.univ) ∧
    (IsCoreSISO oneCarbonMthfrAugDigraph none (some oc_cho) ∧
      coreVertexSet oneCarbonMthfrAugDigraph none (some oc_cho) = Set.univ) ∧
    (IsCoreSISO oneCarbonMthfrAugDigraph none (some oc_hcy) ∧
      coreVertexSet oneCarbonMthfrAugDigraph none (some oc_hcy) = Set.univ) ∧
    (IsCoreMISO oneCarbonDigraph oneCarbonMisoInputs oc_cho ∧
      IsCoreMISO oneCarbonDigraph oneCarbonMisoInputs oc_hcy ∧
      (∀ M : Fin 2, specializedCoreVertexSet oneCarbonDigraph oneCarbonMisoInputs
        oneCarbonMisoSupports oc_cho M = Set.univ) ∧
      (∀ M : Fin 2, specializedCoreVertexSet oneCarbonDigraph oneCarbonMisoInputs
        oneCarbonMisoSupports oc_hcy M = Set.univ)) := by
  obtain ⟨hMetCho, hMetHcy⟩ := oneCarbon_isCore_met_cho_and_hcy
  have hFromMthfr : ∀ v : Fin 17, IsDownstream oneCarbonMthfrAugDigraph none (some v) := fun v ↦
    (isDownstream_of_adj ((augmentedDigraph_adj_none_some oneCarbonDigraph
      oneCarbonMthfrInputs oc_ch2).mpr ⟨0, rfl⟩)).trans
      ((isDownstream_iff.mp (oneCarbon_isDownstream_from_ch2 v)).lift some fun _ _ h ↦
        (augmentedDigraph_adj_some_some oneCarbonDigraph oneCarbonMthfrInputs _ _).mpr h)
  have hAugCho : IsCoreSISO oneCarbonMthfrAugDigraph none (some oc_cho) := fun r ↦ by
    rcases r with _ | v
    · exact ⟨.refl, hFromMthfr oc_cho⟩
    · exact ⟨hFromMthfr v, (isDownstream_iff.mp (hMetCho v).2).lift some fun _ _ h ↦
        (augmentedDigraph_adj_some_some oneCarbonDigraph oneCarbonMthfrInputs _ _).mpr h⟩
  have hAugHcy : IsCoreSISO oneCarbonMthfrAugDigraph none (some oc_hcy) := fun r ↦ by
    rcases r with _ | v
    · exact ⟨.refl, hFromMthfr oc_hcy⟩
    · exact ⟨hFromMthfr v, (isDownstream_iff.mp (hMetHcy v).2).lift some fun _ _ h ↦
        (augmentedDigraph_adj_some_some oneCarbonDigraph oneCarbonMthfrInputs _ _).mpr h⟩
  have hSpec (o : Fin 17) (hUp : ∀ v, IsUpstream oneCarbonDigraph o v) (M : Fin 2) :
      specializedCoreVertexSet oneCarbonDigraph oneCarbonMisoInputs
        oneCarbonMisoSupports o M = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun v ↦ mem_misoCoreVertexSet.mpr ⟨?_, hUp v⟩
    fin_cases M
    · exact ⟨0, by simp [oneCarbonMisoSupports], (hMetCho v).1⟩
    · exact ⟨1, by simp [oneCarbonMisoSupports], oneCarbon_isDownstream_from_ch2 v⟩
  refine ⟨⟨hMetCho, Set.eq_univ_iff_forall.mpr hMetCho⟩,
    ⟨hMetHcy, Set.eq_univ_iff_forall.mpr hMetHcy⟩,
    ⟨hAugCho, Set.eq_univ_iff_forall.mpr hAugCho⟩,
    ⟨hAugHcy, Set.eq_univ_iff_forall.mpr hAugHcy⟩,
    isCoreMISO_iff.mpr fun v ↦ ⟨⟨0, (hMetCho v).1⟩, (hMetCho v).2⟩,
    isCoreMISO_iff.mpr fun v ↦ ⟨⟨0, (hMetHcy v).1⟩, (hMetHcy v).2⟩,
    hSpec oc_cho (fun v ↦ (hMetCho v).2),
    hSpec oc_hcy (fun v ↦ (hMetHcy v).2)⟩

end NetworkDefs

/-! ### Section 2: Path Enumeration and Structural Classifications (Figs. 13–15) -/

section Classifications

private def enumOutPaths (out : Fin 17 → List (Fin 17)) (o : Fin 17) :
    ℕ → Fin 17 → Nat → List (List (Fin 17))
  | 0, u, _ => if u == o then [[o]] else []
  | k + 1, u, mask => if u == o then [[o]] else (out u).flatMap fun w ↦
      if !mask.testBit w.1 && w != u then
        (enumOutPaths out o k w (mask ||| (1 <<< u.1))).map (u :: ·) else []

private lemma testBit_or_one_shiftLeft (mask u w : ℕ) :
    (mask ||| (1 <<< u)).testBit w = (mask.testBit w || (u == w)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hwu : u ≤ w
  · rcases eq_or_ne u w with rfl | hne
    · simp
    · have h0 : Nat.testBit 1 (w - u) = false := Bool.eq_false_iff.mpr fun h ↦ by
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega
      simp [hwu, h0, beq_false_of_ne hne]
  · simp [hwu, beq_false_of_ne (by omega : u ≠ w)]

private lemma enumOutPaths_sound {out : Fin 17 → List (Fin 17)} {D : Digraph (Fin 17)}
    (hadj : ∀ a b, D.Adj a b ↔ b ∈ out a) (o : Fin 17) :
    ∀ k u mask {P}, mask.testBit u.1 = false → P ∈ enumOutPaths out o k u mask →
      D.IsDirectedPathFromTo P u o ∧ ∀ x : Fin 17, x ∈ P → mask.testBit x.1 = false
  | k, u, mask, _, hu, hm => by
    have hbase : ∀ {P}, P = [o] → u = o →
        D.IsDirectedPathFromTo P u o ∧ ∀ x : Fin 17, x ∈ P → mask.testBit x.1 = false :=
      fun h1 h2 ↦ h1 ▸ h2 ▸ ⟨⟨⟨by simp, List.nodup_singleton u, List.isChain_singleton u⟩,
        rfl, rfl⟩, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hu⟩
    cases k with
    | zero =>
      simp only [enumOutPaths, beq_iff_eq] at hm; split_ifs at hm with huo
      · exact hbase (List.mem_singleton.mp hm) huo
      · simp at hm
    | succ k =>
      simp only [enumOutPaths, beq_iff_eq] at hm; split_ifs at hm with huo
      · exact hbase (List.mem_singleton.mp hm) huo
      · rw [List.mem_flatMap] at hm; obtain ⟨w, hwo, hw⟩ := hm; split_ifs at hw with hc
        · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hw
          have hwMask : (mask ||| (1 <<< u.1)).testBit w.1 = false := by
            rw [testBit_or_one_shiftLeft, hc.1, Bool.false_or, beq_eq_false_iff_ne]
            exact Fin.val_injective.ne hc.2.symm
          obtain ⟨hQp, hQd⟩ := enumOutPaths_sound hadj o k w (mask ||| (1 <<< u.1)) hwMask hQ
          rcases Q with _ | ⟨y, qs⟩; · exact absurd rfl hQp.1.1
          have hyw : y = w := Option.some.inj hQp.2.1; subst hyw
          have hnod : (u :: y :: qs).Nodup := List.nodup_cons.mpr ⟨fun h ↦ by
            have hb := hQd u h
            rw [testBit_or_one_shiftLeft, beq_self_eq_true, Bool.or_true] at hb
            exact Bool.false_ne_true hb.symm, hQp.1.2.1⟩
          refine ⟨⟨⟨by simp, hnod, List.isChain_cons_cons.mpr ⟨(hadj u y).mpr hwo, hQp.1.2.2⟩⟩,
            rfl, hQp.2.2⟩, fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hu) fun hxQ ↦ ?_⟩
          have hx_bit := hQd x hxQ
          rw [testBit_or_one_shiftLeft, Bool.or_eq_false_iff] at hx_bit
          exact hx_bit.1
        · simp at hw

private lemma enumOutPaths_complete {out : Fin 17 → List (Fin 17)} {D : Digraph (Fin 17)}
    (hadj : ∀ a b, D.Adj a b ↔ b ∈ out a) (o : Fin 17) :
    ∀ k u mask {P}, D.IsDirectedPathFromTo P u o →
      (∀ x : Fin 17, x ∈ P → mask.testBit x.1 = false) → P.length ≤ k + 1 →
      P ∈ enumOutPaths out o k u mask
  | k, u, mask, P, hP, hdisj, hlen => by
    rcases P with _ | ⟨x, tail⟩; · exact absurd rfl hP.1.1
    obtain rfl : x = u := Option.some.inj hP.2.1; by_cases huo : x = o
    · subst o; rcases tail with _ | ⟨w, rest⟩
      · cases k <;> simp [enumOutPaths]
      · have hl : (x :: w :: rest).getLast (by simp) = x :=
          Option.some.inj ((List.getLast?_eq_some_getLast (by simp)).symm.trans hP.2.2)
        have hc := List.getLast_cons (l := w :: rest) (a := x) (by simp)
        exact absurd (hl.symm ▸ hc ▸ List.getLast_mem (by simp)) (List.nodup_cons.mp hP.1.2.1).1
    · rcases tail with _ | ⟨w, rest⟩; · exact absurd (Option.some.inj hP.2.2) huo
      rcases k with _ | k; · simp at hlen
      simp only [enumOutPaths, beq_iff_eq]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h huo]
      rw [List.mem_flatMap]
      have hnd := List.nodup_cons.mp hP.1.2.1; have hch := List.isChain_cons_cons.mp hP.1.2.2
      have hc : (!mask.testBit w.1 && w != x) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
        exact ⟨hdisj w (List.mem_cons_of_mem x List.mem_cons_self),
          fun hwx ↦ hnd.1 (hwx ▸ List.mem_cons_self)⟩
      refine ⟨w, (hadj x w).mp hch.1, ?_⟩; rw [hc]; simp only [↓reduceIte, List.mem_map]
      refine ⟨w :: rest, enumOutPaths_complete hadj o k w (mask ||| (1 <<< x.1))
        ⟨⟨by simp, hnd.2, hch.2⟩, rfl, hP.2.2⟩ (fun z hz ↦ ?_) (by simpa using hlen), rfl⟩
      rw [testBit_or_one_shiftLeft, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨hdisj z (List.mem_cons_of_mem x hz), fun hxz ↦ hnd.1 (Fin.ext hxz ▸ hz)⟩

private lemma isIOPath_iff_mem_enumOutPaths {o : Fin 17} (hne : oc_met ≠ o) {P : List (Fin 17)} :
    IsIOPath oneCarbonDigraph oc_met o P ↔
      P ∈ enumOutPaths oneCarbonOutNeighbors o 17 oc_met 0 := by
  refine ⟨fun h ↦ enumOutPaths_complete (fun _ _ ↦ oneCarbonDigraph_adj_iff_mem) o 17 oc_met 0
    h.1 (by simp) (h.1.1.2.1.length_le_card.trans (by decide)), fun hm ↦ ?_⟩
  have hP := (enumOutPaths_sound (fun _ _ ↦ oneCarbonDigraph_adj_iff_mem) o 17 oc_met 0
    (by simp) hm).1
  refine ⟨hP, ?_⟩; rcases P with _ | ⟨_, _ | ⟨_, _⟩⟩
  · exact absurd rfl hP.1.1
  · exact absurd ((Option.some.inj hP.2.1).symm.trans (Option.some.inj hP.2.2)) hne
  · simp

/-- An appendage component whose incoming edges all originate from super-simple nodes satisfies the
no-cycle condition. -/
theorem noCycle_of_in_superSimple {W : Type*} [Finite W] {G : Digraph W} {ι o : W}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) (K : AppendageComponent G ι o)
    (hIn : ∀ x : appendageVertexSet G ι o, x.1 ∈ K.vertexSet →
      ∀ u : W, G.Adj u x.1 → IsSuperSimpleNode G ι o u) :
    SatisfiesNoCycleCondition G ι o K := by
  by_contra hnot
  obtain ⟨C, hC, ⟨x, hxC, hxK⟩, -⟩ := (not_satisfiesNoCycleCondition_iff hne hdown K).mp hnot
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hxC
  cases idx with
  | zero =>
    have hadj : G.Adj (C.getLast hC.ne_nil).1 x.1 := Digraph.induce_adj.mp
      (((List.head_eq_getElem_zero hC.ne_nil).trans hget) ▸ hC.adj_getLast_head)
    exact (C.getLast hC.ne_nil).2 (hIn ⟨x.1, K.vertexSet_subset hxK⟩ hxK _ hadj)
  | succ k =>
    have hadj : G.Adj C[k].1 x.1 :=
      Digraph.induce_adj.mp (hget ▸ List.isChain_iff_getElem.mp hC.isChain k (by omega))
    exact C[k].2 (hIn ⟨x.1, K.vertexSet_subset hxK⟩ hxK _ hadj)

/-- Identifies `superSimpleOrderCount` and `superSimpleSeq` from an explicit ordered list `L` of
super-simple nodes agreeing with their order along a witness `ιo`-simple path `P₀`. -/
theorem superSimpleSeq_eq_of_list {W : Type*} [Finite W] [DecidableEq W] {G : Digraph W}
    {ι o : W} (hne : ι ≠ o) (hdown : IsDownstream G ι o) (n : ℕ)
    (L : List W) (hnd : L.Nodup) (hL_len : L.length = n + 1)
    (hss : ∀ v : W, IsSuperSimpleNode G ι o v ↔ v ∈ L)
    (P₀ : List W) (hP₀ : IsIOPath G ι o P₀)
    (hidx : ∀ u ∈ L, ∀ v ∈ L, L.idxOf v < L.idxOf u → P₀.idxOf v < P₀.idxOf u) :
    ∃ (hq : superSimpleOrderCount G ι o = n) (hcast : superSimpleOrderCount G ι o + 1 = n + 1),
      ∀ i : Fin (superSimpleOrderCount G ι o + 1),
        superSimpleSeq G ι o i = L[(i.cast hcast).1]'(by omega) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hFin_set : ∃ s : Finset W, s.card = n + 1 ∧ ∀ v : W, IsSuperSimpleNode G ι o v ↔ v ∈ s :=
    ⟨L.toFinset, by rw [List.toFinset_card_of_nodup hnd, hL_len],
      fun v ↦ (hss v).trans (List.mem_toFinset).symm⟩
  obtain ⟨s, hs_card, hs_mem⟩ := hFin_set
  have hq : superSimpleOrderCount G ι o = n := by
    rw [superSimpleOrderCount_def, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype s (fun v ↦ (hs_mem v).symm), hs_card]; omega
  have hcast : superSimpleOrderCount G ι o + 1 = n + 1 := by rw [hq]
  refine ⟨hq, hcast, fun i ↦ ?_⟩
  let f : Fin (n + 1) → W := fun k ↦ superSimpleSeq G ι o (k.cast hcast.symm)
  have h_inv_mem : ∀ k : Fin (n + 1), f k ∈ L := fun k ↦
    (hss _).mp ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨k.cast hcast.symm, rfl⟩)
  let idxOfF : Fin (n + 1) → Fin (n + 1) := fun k ↦
    ⟨L.idxOf (f k), by rw [← hL_len]; exact List.idxOf_lt_length_of_mem (h_inv_mem k)⟩
  have hmono : StrictMono idxOfF := fun a b hab ↦ by
    have huv : superSimplePrecedes G ι o (f a) (f b) :=
      (superSimplePrecedes_superSimpleSeq_iff (i := a.cast hcast.symm) (j := b.cast hcast.symm)
        hne hdown).mpr hab
    by_contra hnot
    rcases eq_or_lt_of_le (Nat.le_of_not_lt (Fin.lt_def.not.mp hnot)) with heq | hlt
    · have hfab : f a = f b :=
        ((List.idxOf_inj (h_inv_mem b)).mp heq).symm
      rw [hfab] at huv; exact absurd huv superSimplePrecedes_irrefl
    · exact (superSimplePrecedes_asymm huv) (superSimplePrecedes_iff_idxOf.mpr
        ⟨huv.2.1, huv.1, P₀, hP₀, hidx _ (h_inv_mem a) _ (h_inv_mem b) hlt⟩)
  have hle : ∀ m : ℕ, ∀ hm : m < n + 1, m ≤ (idxOfF ⟨m, hm⟩).1 := fun m ↦ by
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm; have h1 := ih (by omega)
      have h2 : (idxOfF ⟨m, by omega⟩).1 < (idxOfF ⟨m + 1, hm⟩).1 :=
        hmono (Fin.lt_def.mpr (by simp))
      omega
  have hge : ∀ d : ℕ, ∀ k : Fin (n + 1), n - k.1 = d → (idxOfF k).1 ≤ k.1 := fun d ↦ by
    induction d with
    | zero =>
      intro k hk; have hklt := k.2; have hkn : k.1 = n := by omega
      have hilt := (idxOfF k).2; omega
    | succ d ih =>
      intro k hk; have hk1 : k.1 + 1 < n + 1 := by omega
      have hnext := ih ⟨k.1 + 1, hk1⟩ (by dsimp; omega)
      have hlt : (idxOfF k).1 < (idxOfF ⟨k.1 + 1, hk1⟩).1 := hmono (Fin.lt_def.mpr (by simp))
      dsimp at hnext; omega
  have hval : (idxOfF (i.cast hcast)).1 = i.1 := by
    have h1 := hle (i.cast hcast).1 (i.cast hcast).2
    have h2 := hge (n - (i.cast hcast).1) (i.cast hcast) rfl
    have hfin : (⟨(i.cast hcast).1, (i.cast hcast).2⟩ : Fin (n + 1)) = i.cast hcast := rfl
    rw [hfin] at h1
    have hi : (i.cast hcast).1 = i.1 := Fin.val_cast hcast i
    omega
  have hget := List.getElem_idxOf (show L.idxOf (f (i.cast hcast)) < L.length by
    dsimp [idxOfF] at hval; rw [hL_len, hval, ← hcast]; exact i.2)
  have hfx : f (i.cast hcast) = superSimpleSeq G ι o i :=
    congrArg (superSimpleSeq G ι o) (Fin.ext rfl)
  rw [← hfx, ← hget]; congr 1

/-- Constructs a 2-cycle `[a, b]` in the induced digraph `G.induce S`. -/
theorem isDirectedCycle_of_walk_pair {W : Type*} {G : Digraph W} {S : Set W}
    (a b : {x : W // x ∈ S}) (hne : a ≠ b) (hab : G.Adj a.1 b.1) (hba : G.Adj b.1 a.1) :
    (G.induce S).IsDirectedCycle [a, b] :=
  ⟨by simp, by simpa using hne, List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr hab,
    .singleton _⟩, Digraph.induce_adj.mpr hba⟩

/-- Constructs a 3-cycle `[a, b, c]` in the induced digraph `G.induce S`. -/
theorem isDirectedCycle_of_walk_triple {W : Type*} {G : Digraph W} {S : Set W}
    (a b c : {x : W // x ∈ S}) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (hab : G.Adj a.1 b.1) (hbc : G.Adj b.1 c.1) (hca : G.Adj c.1 a.1) :
    (G.induce S).IsDirectedCycle [a, b, c] :=
  ⟨by simp, by simp [h1, h2, h3], List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr hab,
    List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr hbc, .singleton _⟩⟩,
    Digraph.induce_adj.mpr hca⟩

/-- The exact 54 `ιo`-simple paths from `oc_met` (`0`) to `oc_cho` (`15`) (`Fig. 13`). -/
@[expose] def oneCarbonMetChoPaths : List (List (Fin 17)) :=
  [[0, 1, 2, 16, 15], [0, 1, 3, 2, 16, 15], [0, 1, 3, 5, 6, 7, 8, 9, 10, 2, 16, 15],
   [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 2, 16, 15], [0, 1, 3, 5, 6, 7, 8, 9, 11, 2, 16, 15],
   [0, 1, 3, 5, 6, 7, 8, 9, 11, 10, 2, 16, 15], [0, 1, 3, 5, 6, 7, 8, 9, 12, 11, 2, 16, 15],
   [0, 1, 3, 5, 6, 7, 8, 9, 12, 11, 10, 2, 16, 15], [0, 1, 3, 5, 8, 9, 10, 2, 16, 15],
   [0, 1, 3, 5, 8, 9, 10, 11, 2, 16, 15], [0, 1, 3, 5, 8, 9, 11, 2, 16, 15],
   [0, 1, 3, 5, 8, 9, 11, 10, 2, 16, 15], [0, 1, 3, 5, 8, 9, 12, 11, 2, 16, 15],
   [0, 1, 3, 5, 8, 9, 12, 11, 10, 2, 16, 15], [0, 1, 3, 9, 10, 2, 16, 15],
   [0, 1, 3, 9, 10, 11, 2, 16, 15], [0, 1, 3, 9, 11, 2, 16, 15],
   [0, 1, 3, 9, 11, 10, 2, 16, 15], [0, 1, 3, 9, 12, 11, 2, 16, 15],
   [0, 1, 3, 9, 12, 11, 10, 2, 16, 15], [0, 1, 8, 9, 3, 2, 16, 15], [0, 1, 8, 9, 10, 2, 16, 15],
   [0, 1, 8, 9, 10, 11, 2, 16, 15], [0, 1, 8, 9, 11, 2, 16, 15],
   [0, 1, 8, 9, 11, 10, 2, 16, 15], [0, 1, 8, 9, 12, 11, 2, 16, 15],
   [0, 1, 8, 9, 12, 11, 10, 2, 16, 15], [0, 1, 9, 3, 2, 16, 15], [0, 1, 9, 10, 2, 16, 15],
   [0, 1, 9, 10, 11, 2, 16, 15], [0, 1, 9, 11, 2, 16, 15], [0, 1, 9, 11, 10, 2, 16, 15],
   [0, 1, 9, 12, 11, 2, 16, 15], [0, 1, 9, 12, 11, 10, 2, 16, 15], [0, 1, 13, 3, 2, 16, 15],
   [0, 1, 13, 3, 5, 6, 7, 8, 9, 10, 2, 16, 15], [0, 1, 13, 3, 5, 6, 7, 8, 9, 10, 11, 2, 16, 15],
   [0, 1, 13, 3, 5, 6, 7, 8, 9, 11, 2, 16, 15], [0, 1, 13, 3, 5, 6, 7, 8, 9, 11, 10, 2, 16, 15],
   [0, 1, 13, 3, 5, 6, 7, 8, 9, 12, 11, 2, 16, 15],
   [0, 1, 13, 3, 5, 6, 7, 8, 9, 12, 11, 10, 2, 16, 15], [0, 1, 13, 3, 5, 8, 9, 10, 2, 16, 15],
   [0, 1, 13, 3, 5, 8, 9, 10, 11, 2, 16, 15], [0, 1, 13, 3, 5, 8, 9, 11, 2, 16, 15],
   [0, 1, 13, 3, 5, 8, 9, 11, 10, 2, 16, 15], [0, 1, 13, 3, 5, 8, 9, 12, 11, 2, 16, 15],
   [0, 1, 13, 3, 5, 8, 9, 12, 11, 10, 2, 16, 15], [0, 1, 13, 3, 9, 10, 2, 16, 15],
   [0, 1, 13, 3, 9, 10, 11, 2, 16, 15], [0, 1, 13, 3, 9, 11, 2, 16, 15],
   [0, 1, 13, 3, 9, 11, 10, 2, 16, 15], [0, 1, 13, 3, 9, 12, 11, 2, 16, 15],
   [0, 1, 13, 3, 9, 12, 11, 10, 2, 16, 15], [0, 1, 16, 15]]

/-- Exact enumeration equivalence for `met → cho` simple paths. -/
theorem isIOPath_oneCarbon_met_cho_iff (P : List (Fin 17)) :
    IsIOPath oneCarbonDigraph oc_met oc_cho P ↔ P ∈ oneCarbonMetChoPaths := by
  rw [isIOPath_iff_mem_enumOutPaths (by decide : oc_met ≠ oc_cho)]
  exact Iff.of_eq (congrArg (P ∈ ·) (by decide))

/-- The exact 45 `ιo`-simple paths from `oc_met` (`0`) to `oc_hcy` (`3`) (`Fig. 14`). -/
@[expose] def oneCarbonMetHcyPaths : List (List (Fin 17)) :=
  [[0, 1, 2, 3], [0, 1, 2, 9, 3], [0, 1, 2, 13, 3], [0, 1, 2, 16, 15, 14, 13, 3], [0, 1, 3],
   [0, 1, 8, 9, 3], [0, 1, 8, 9, 10, 2, 3], [0, 1, 8, 9, 10, 2, 13, 3],
   [0, 1, 8, 9, 10, 2, 16, 15, 14, 13, 3], [0, 1, 8, 9, 10, 11, 2, 3],
   [0, 1, 8, 9, 10, 11, 2, 13, 3], [0, 1, 8, 9, 10, 11, 2, 16, 15, 14, 13, 3],
   [0, 1, 8, 9, 11, 2, 3], [0, 1, 8, 9, 11, 2, 13, 3], [0, 1, 8, 9, 11, 2, 16, 15, 14, 13, 3],
   [0, 1, 8, 9, 11, 10, 2, 3], [0, 1, 8, 9, 11, 10, 2, 13, 3],
   [0, 1, 8, 9, 11, 10, 2, 16, 15, 14, 13, 3], [0, 1, 8, 9, 12, 11, 2, 3],
   [0, 1, 8, 9, 12, 11, 2, 13, 3], [0, 1, 8, 9, 12, 11, 2, 16, 15, 14, 13, 3],
   [0, 1, 8, 9, 12, 11, 10, 2, 3], [0, 1, 8, 9, 12, 11, 10, 2, 13, 3],
   [0, 1, 8, 9, 12, 11, 10, 2, 16, 15, 14, 13, 3], [0, 1, 9, 3], [0, 1, 9, 10, 2, 3],
   [0, 1, 9, 10, 2, 13, 3], [0, 1, 9, 10, 2, 16, 15, 14, 13, 3], [0, 1, 9, 10, 11, 2, 3],
   [0, 1, 9, 10, 11, 2, 13, 3], [0, 1, 9, 10, 11, 2, 16, 15, 14, 13, 3], [0, 1, 9, 11, 2, 3],
   [0, 1, 9, 11, 2, 13, 3], [0, 1, 9, 11, 2, 16, 15, 14, 13, 3], [0, 1, 9, 11, 10, 2, 3],
   [0, 1, 9, 11, 10, 2, 13, 3], [0, 1, 9, 11, 10, 2, 16, 15, 14, 13, 3],
   [0, 1, 9, 12, 11, 2, 3], [0, 1, 9, 12, 11, 2, 13, 3],
   [0, 1, 9, 12, 11, 2, 16, 15, 14, 13, 3], [0, 1, 9, 12, 11, 10, 2, 3],
   [0, 1, 9, 12, 11, 10, 2, 13, 3], [0, 1, 9, 12, 11, 10, 2, 16, 15, 14, 13, 3], [0, 1, 13, 3],
   [0, 1, 16, 15, 14, 13, 3]]

/-- Exact enumeration equivalence for `met → hcy` simple paths. -/
theorem isIOPath_oneCarbon_met_hcy_iff (P : List (Fin 17)) :
    IsIOPath oneCarbonDigraph oc_met oc_hcy P ↔ P ∈ oneCarbonMetHcyPaths := by
  rw [isIOPath_iff_mem_enumOutPaths (by decide : oc_met ≠ oc_hcy)]
  exact Iff.of_eq (congrArg (P ∈ ·) (by decide))

/-- **Classification for `met → cho` (Fig. 13)**: 54 `ιo`-simple paths, super-simple order
`met < sam < pc < cho` (`superSimpleOrderCount = 3`), 11 simple non-super-simple nodes, two
appendage components (`{bet-ald}` no-cycle and `{dhf}` cycle-attached to `L'(sam, pc)`), and
three structural blocks `L'(met, sam)` (2 nodes), `L'(sam, pc)` (14 nodes), `L'(pc, cho)` (2). -/
theorem oneCarbon_met_cho_classification :
    let G := oneCarbonDigraph
    (∀ P, IsIOPath G oc_met oc_cho P ↔ P ∈ oneCarbonMetChoPaths) ∧
      oneCarbonMetChoPaths.length = 54 ∧
      superSimpleOrderCount G oc_met oc_cho = 3 ∧
      (∀ v, IsSuperSimpleNode G oc_met oc_cho v ↔
        v = oc_met ∨ v = oc_sam ∨ v = oc_pc ∨ v = oc_cho) ∧
      (∀ v, IsSimpleNode G oc_met oc_cho v ↔ v ≠ oc_dhf ∧ v ≠ oc_betald) ∧
      (∀ v, IsAppendageNode G oc_met oc_cho v ↔ v = oc_dhf ∨ v = oc_betald) ∧
      ∃ (j₀ j₁ j₂ : Fin (superSimpleOrderCount G oc_met oc_cho))
        (K_bet K_dhf : AppendageComponent G oc_met oc_cho),
        j₀.1 = 0 ∧ j₁.1 = 1 ∧ j₂.1 = 2 ∧
        K_bet.vertexSet = {oc_betald} ∧ SatisfiesNoCycleCondition G oc_met oc_cho K_bet ∧
        K_dhf.vertexSet = {oc_dhf} ∧ ¬ SatisfiesNoCycleCondition G oc_met oc_cho K_dhf ∧
        (∀ K : AppendageComponent G oc_met oc_cho, K = K_bet ∨ K = K_dhf) ∧
        attachedStructuralIdx G oc_met oc_cho K_bet = none ∧
        attachedStructuralIdx G oc_met oc_cho K_dhf = some j₁ ∧
        superSimpleStructuralVertexSet G oc_met oc_cho j₀ = {oc_met, oc_sam} ∧
        superSimpleStructuralVertexSet G oc_met oc_cho j₁ =
          {oc_sam, oc_sah, oc_hcy, oc_dhf, oc_thf, oc_fthf, oc_ch, oc_ch2,
           oc_mthf, oc_gnmt, oc_gnmtf, oc_fgnmtf, oc_bet, oc_pc} ∧
        superSimpleStructuralVertexSet G oc_met oc_cho j₂ = {oc_pc, oc_cho} := by
  classical
  intro G
  have hSimp : ∀ v, IsSimpleNode G oc_met oc_cho v ↔ v ≠ oc_dhf ∧ v ≠ oc_betald := fun v ↦ by
    simp only [G, isSimpleNode_iff, isIOPath_oneCarbon_met_cho_iff]; fin_cases v <;> decide
  have hSS : ∀ v, IsSuperSimpleNode G oc_met oc_cho v ↔
      v = oc_met ∨ v = oc_sam ∨ v = oc_pc ∨ v = oc_cho := fun v ↦ by
    simp only [G, isSuperSimpleNode_iff, isSimpleNode_iff, isIOPath_oneCarbon_met_cho_iff]
    fin_cases v <;> decide
  have hApp : ∀ v, IsAppendageNode G oc_met oc_cho v ↔ v = oc_dhf ∨ v = oc_betald := fun v ↦ by
    rw [isAppendageNode_iff, hSimp]; fin_cases v <;> decide
  have hne : oc_met ≠ oc_cho := by decide
  have hdown : IsDownstream G oc_met oc_cho := (oneCarbon_isCore_met_cho_and_hcy.1 oc_cho).1
  have hP0 : IsIOPath G oc_met oc_cho [0, 1, 16, 15] :=
    (isIOPath_oneCarbon_met_cho_iff _).mpr (by decide)
  obtain ⟨hq, hcast, hseq⟩ := superSimpleSeq_eq_of_list hne hdown 3 [0, 1, 16, 15]
    (by decide) rfl (fun v ↦ by rw [hSS v]; fin_cases v <;> decide) [0, 1, 16, 15] hP0 (by decide)
  let j₀ : Fin (superSimpleOrderCount G oc_met oc_cho) := ⟨0, by rw [hq]; omega⟩
  let j₁ : Fin (superSimpleOrderCount G oc_met oc_cho) := ⟨1, by rw [hq]; omega⟩
  let j₂ : Fin (superSimpleOrderCount G oc_met oc_cho) := ⟨2, by rw [hq]; omega⟩
  have hj1_int : ∀ v : Fin 17, v ∈ ({2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Set (Fin 17)) →
      v ∈ simpleInterval G oc_met oc_cho j₁ := by
    have hmem (P L M R : List (Fin 17)) (hP : P ∈ oneCarbonMetChoPaths)
        (hEq : P = L ++ (1 : Fin 17) :: (M ++ (16 : Fin 17) :: R)) {v : Fin 17}
        (hv : v ∈ M) : v ∈ simpleInterval G oc_met oc_cho j₁ :=
      mem_simpleInterval_of_isIOPath_between hne hdown j₁
        ((isIOPath_oneCarbon_met_cho_iff P).mpr hP) (by rw [hseq, hseq]; exact hEq) hv
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmem [0, 1, 2, 16, 15] [0] [2] [15] (by decide) rfl (by simp)
    · exact hmem [0, 1, 3, 2, 16, 15] [0] [3, 2] [15] (by decide) rfl (by simp)
    · exact hmem [0, 1, 3, 5, 6, 7, 8, 9, 10, 2, 16, 15] [0] [3, 5, 6, 7, 8, 9, 10, 2] [15]
        (by decide) rfl (by simp)
    · exact hmem [0, 1, 3, 5, 6, 7, 8, 9, 10, 2, 16, 15] [0] [3, 5, 6, 7, 8, 9, 10, 2] [15]
        (by decide) rfl (by simp)
    · exact hmem [0, 1, 3, 5, 6, 7, 8, 9, 10, 2, 16, 15] [0] [3, 5, 6, 7, 8, 9, 10, 2] [15]
        (by decide) rfl (by simp)
    · exact hmem [0, 1, 3, 5, 8, 9, 10, 2, 16, 15] [0] [3, 5, 8, 9, 10, 2] [15] (by decide) rfl
        (by simp)
    · exact hmem [0, 1, 3, 5, 8, 9, 10, 2, 16, 15] [0] [3, 5, 8, 9, 10, 2] [15] (by decide) rfl
        (by simp)
    · exact hmem [0, 1, 3, 5, 8, 9, 10, 2, 16, 15] [0] [3, 5, 8, 9, 10, 2] [15] (by decide) rfl
        (by simp)
    · exact hmem [0, 1, 9, 11, 2, 16, 15] [0] [9, 11, 2] [15] (by decide) rfl (by simp)
    · exact hmem [0, 1, 9, 12, 11, 2, 16, 15] [0] [9, 12, 11, 2] [15] (by decide) rfl (by simp)
    · exact hmem [0, 1, 13, 3, 2, 16, 15] [0] [13, 3, 2] [15] (by decide) rfl (by simp)
  have h14_app : IsAppendageNode G oc_met oc_cho 14 := (hApp 14).mpr (.inr rfl)
  have h4_app : IsAppendageNode G oc_met oc_cho 4 := (hApp 4).mpr (.inl rfl)
  let K_bet : AppendageComponent G oc_met oc_cho :=
    (appendageSubnetwork G oc_met oc_cho).toSCC ⟨14, h14_app⟩
  let K_dhf : AppendageComponent G oc_met oc_cho :=
    (appendageSubnetwork G oc_met oc_cho).toSCC ⟨4, h4_app⟩
  have hSCC_sub : ∀ {a b : appendageVertexSet G oc_met oc_cho},
      (a.1 = 14 ∧ b.1 = 4) ∨ (a.1 = 4 ∧ b.1 = 14) →
      ¬ ReflTransGen (appendageSubnetwork G oc_met oc_cho).Adj a b := fun hab hwalk ↦ by
    induction hwalk using ReflTransGen.head_induction_on with
    | refl => rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    | @head x y hxy _ ih =>
      have hx : x.1 = 4 ∨ x.1 = 14 := (hApp x.1).mp x.2
      have hy : y.1 = 4 ∨ y.1 = 14 := (hApp y.1).mp y.2
      have hxyG : G.Adj x.1 y.1 := Digraph.induce_adj.mp hxy
      rcases hx with hx4 | hx14 <;> rcases hy with hy4 | hy14
      · exact ih (hab.imp (fun h ↦ by omega) (fun h ↦ ⟨hx4.trans hy4.symm ▸ h.1, h.2⟩))
      · rw [hx4, hy14] at hxyG; exact absurd hxyG (by decide)
      · rw [hx14, hy4] at hxyG; exact absurd hxyG (by decide)
      · exact ih (hab.imp (fun h ↦ ⟨hx14.trans hy14.symm ▸ h.1, h.2⟩) (fun h ↦ by omega))
  have hKbet_set : K_bet.vertexSet = {14} := by
    ext v; refine ⟨fun ⟨hv, hc⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨h14_app, rfl⟩⟩
    rcases (hApp v).mp hv with rfl | rfl
    · exact absurd (Digraph.SCC.reflTransGen_of_mem_carrier
        (rfl : ⟨14, h14_app⟩ ∈ K_bet.carrier) hc) (hSCC_sub (.inl ⟨rfl, rfl⟩))
    · rfl
  have hKdhf_set : K_dhf.vertexSet = {4} := by
    ext v; refine ⟨fun ⟨hv, hc⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨h4_app, rfl⟩⟩
    rcases (hApp v).mp hv with rfl | rfl
    · rfl
    · exact absurd (Digraph.SCC.reflTransGen_of_mem_carrier
        (rfl : ⟨4, h4_app⟩ ∈ K_dhf.carrier) hc) (hSCC_sub (.inr ⟨rfl, rfl⟩))
  have hSat_bet : SatisfiesNoCycleCondition G oc_met oc_cho K_bet :=
    noCycle_of_in_superSimple hne hdown K_bet fun x hx u hu ↦ by
      have hx14 : x.1 = 14 := by simpa [hKbet_set] using hx
      rw [hx14] at hu
      have hu15 : u = 15 := by revert hu; fin_cases u <;> decide
      exact (hSS u).mpr (by simp [hu15])
  have hAtt_bet : attachedStructuralIdx G oc_met oc_cho K_bet = none :=
    attachedStructuralIdx_eq_none_of_satisfies hSat_bet
  let S_nss : Set (Fin 17) := {x | ¬ IsSuperSimpleNode G oc_met oc_cho x}
  have h4_nss : (4 : Fin 17) ∈ S_nss := fun h ↦ absurd ((hSS 4).mp h) (by decide)
  have h5_nss : (5 : Fin 17) ∈ S_nss := fun h ↦ absurd ((hSS 5).mp h) (by decide)
  have h8_nss : (8 : Fin 17) ∈ S_nss := fun h ↦ absurd ((hSS 8).mp h) (by decide)
  let cyc4 : List {x : Fin 17 // x ∈ S_nss} := [⟨8, h8_nss⟩, ⟨4, h4_nss⟩, ⟨5, h5_nss⟩]
  have hCyc4 : (G.induce S_nss).IsDirectedCycle cyc4 :=
    isDirectedCycle_of_walk_triple ⟨8, h8_nss⟩ ⟨4, h4_nss⟩ ⟨5, h5_nss⟩
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
      (show oneCarbonDigraph.Adj 8 4 by decide) (show oneCarbonDigraph.Adj 4 5 by decide)
      (show oneCarbonDigraph.Adj 5 8 by decide)
  have hNot_dhf : ¬ SatisfiesNoCycleCondition G oc_met oc_cho K_dhf :=
    (not_satisfiesNoCycleCondition_iff hne hdown K_dhf).mpr
      ⟨cyc4, hCyc4, ⟨⟨4, h4_nss⟩, by simp [cyc4], by simp [hKdhf_set]⟩,
        ⟨⟨8, h8_nss⟩, by simp [cyc4], by simp [hKdhf_set]⟩⟩
  have hAtt_dhf : attachedStructuralIdx G oc_met oc_cho K_dhf = some j₁ :=
    (attachedStructuralIdx_eq_some_iff hne hdown K_dhf j₁).mpr
      ⟨hNot_dhf, cyc4, hCyc4, ⟨⟨4, h4_nss⟩, by simp [cyc4], by simp [hKdhf_set]⟩,
        ⟨⟨8, h8_nss⟩, by simp [cyc4], hj1_int 8 (by simp)⟩⟩
  have hK_all : ∀ K : AppendageComponent G oc_met oc_cho, K = K_bet ∨ K = K_dhf := fun K ↦ by
    obtain ⟨x, hx⟩ := K.carrier_nonempty
    rcases (hApp x.1).mp x.2 with hx4 | hx14
    · exact .inr (hx.symm.trans (congrArg _ (Subtype.ext hx4)))
    · exact .inl (hx.symm.trans (congrArg _ (Subtype.ext hx14)))
  have hmem_st (j : Fin (superSimpleOrderCount G oc_met oc_cho)) (v : Fin 17) :
      v ∈ superSimpleStructuralVertexSet G oc_met oc_cho j ↔
        v = superSimpleSeq G oc_met oc_cho j.castSucc ∨
        v = superSimpleSeq G oc_met oc_cho j.succ ∨
        (j = j₁ ∧ (v ∈ ({2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Set (Fin 17)) ∨ v = 4)) := by
    rw [mem_superSimpleStructuralVertexSet_iff]
    refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
    · rintro (hv | ⟨K, hK, hvK⟩)
      · have hvs : v ∈ ({2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Set (Fin 17)) := by
          have h1 := (hSimp v).mp (isSimpleNode_of_mem_simpleInterval hv)
          have h2 := not_isSuperSimpleNode_of_mem_simpleInterval hv; rw [hSS] at h2
          revert h1 h2; fin_cases v <;> decide
        exact ⟨by_contra fun hne' ↦ Set.disjoint_left.mp
          (pairwise_disjoint_simpleInterval hne hdown hne') hv (hj1_int v hvs), .inl hvs⟩
      · rcases hK_all K with rfl | rfl
        · rw [hAtt_bet] at hK; cases hK
        · rw [hAtt_dhf] at hK
          exact ⟨(Option.some.inj hK).symm, .inr (by simpa [hKdhf_set] using hvK)⟩
    · rintro ⟨rfl, hvs | rfl⟩
      · exact .inl (hj1_int v hvs)
      · exact .inr ⟨K_dhf, hAtt_dhf, by simp [hKdhf_set]⟩
  have hV (k : Fin 3) (S : Set (Fin 17))
      (hdec : ∀ v : Fin 17, (v = ([0, 1, 16, 15] : List (Fin 17))[k.1]'(by simp; omega) ∨
        v = ([0, 1, 16, 15] : List (Fin 17))[k.1 + 1]'(by simp; omega) ∨
        (k.1 = 1 ∧ (v ∈ ({2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Set (Fin 17)) ∨ v = 4))) ↔
          v ∈ S) :
      superSimpleStructuralVertexSet G oc_met oc_cho (k.cast hq.symm) = S := by
    ext v; rw [hmem_st, hseq, hseq, show (k.cast hq.symm = j₁) ↔ k.1 = 1 from Fin.ext_iff]
    exact hdec v
  refine ⟨isIOPath_oneCarbon_met_cho_iff, by decide, hq, hSS, hSimp, hApp,
    j₀, j₁, j₂, K_bet, K_dhf, rfl, rfl, rfl, hKbet_set, hSat_bet, hKdhf_set, hNot_dhf, hK_all,
    hAtt_bet, hAtt_dhf,
    hV 0 _ (fun v ↦ by fin_cases v <;> decide),
    hV 1 _ (fun v ↦ by fin_cases v <;> decide),
    hV 2 _ (fun v ↦ by fin_cases v <;> decide)⟩

/-- **Classification for `met → hcy` (Fig. 14)**: 45 `ιo`-simple paths, super-simple order
`met < sam < hcy` (`superSimpleOrderCount = 2`), appendage set `{dhf, thf, fthf, ch}` split into
`{dhf}` and `{thf, fthf, ch}` (both violating `SatisfiesNoCycleCondition` and attaching to
`L'(sam, hcy)`), 0 no-cycle appendage blocks, and structural blocks `L'(met, sam)` (2 nodes) and
`L'(sam, hcy)` (16 nodes). -/
theorem oneCarbon_met_hcy_classification :
    let G := oneCarbonDigraph
    (∀ P, IsIOPath G oc_met oc_hcy P ↔ P ∈ oneCarbonMetHcyPaths) ∧
      oneCarbonMetHcyPaths.length = 45 ∧
      superSimpleOrderCount G oc_met oc_hcy = 2 ∧
      (∀ v, IsSuperSimpleNode G oc_met oc_hcy v ↔ v = oc_met ∨ v = oc_sam ∨ v = oc_hcy) ∧
      (∀ v, IsSimpleNode G oc_met oc_hcy v ↔
        v ≠ oc_dhf ∧ v ≠ oc_thf ∧ v ≠ oc_fthf ∧ v ≠ oc_ch) ∧
      (∀ v, IsAppendageNode G oc_met oc_hcy v ↔
        v = oc_dhf ∨ v = oc_thf ∨ v = oc_fthf ∨ v = oc_ch) ∧
      (∀ K : AppendageComponent G oc_met oc_hcy, ¬ SatisfiesNoCycleCondition G oc_met oc_hcy K) ∧
      ∃ (j₀ j₁ : Fin (superSimpleOrderCount G oc_met oc_hcy))
        (K_dhf K_thf : AppendageComponent G oc_met oc_hcy),
        j₀.1 = 0 ∧ j₁.1 = 1 ∧
        K_dhf.vertexSet = {oc_dhf} ∧ K_thf.vertexSet = {oc_thf, oc_fthf, oc_ch} ∧
        (∀ K : AppendageComponent G oc_met oc_hcy, K = K_dhf ∨ K = K_thf) ∧
        attachedStructuralIdx G oc_met oc_hcy K_dhf = some j₁ ∧
        attachedStructuralIdx G oc_met oc_hcy K_thf = some j₁ ∧
        superSimpleStructuralVertexSet G oc_met oc_hcy j₀ = {oc_met, oc_sam} ∧
        superSimpleStructuralVertexSet G oc_met oc_hcy j₁ = {v : Fin 17 | v ≠ oc_met} := by
  classical
  intro G
  have hSimp : ∀ v, IsSimpleNode G oc_met oc_hcy v ↔
      v ≠ oc_dhf ∧ v ≠ oc_thf ∧ v ≠ oc_fthf ∧ v ≠ oc_ch := fun v ↦ by
    simp only [G, isSimpleNode_iff, isIOPath_oneCarbon_met_hcy_iff]; fin_cases v <;> decide
  have hSS : ∀ v, IsSuperSimpleNode G oc_met oc_hcy v ↔
      v = oc_met ∨ v = oc_sam ∨ v = oc_hcy := fun v ↦ by
    simp only [G, isSuperSimpleNode_iff, isSimpleNode_iff, isIOPath_oneCarbon_met_hcy_iff]
    fin_cases v <;> decide
  have hApp : ∀ v, IsAppendageNode G oc_met oc_hcy v ↔
      v = oc_dhf ∨ v = oc_thf ∨ v = oc_fthf ∨ v = oc_ch := fun v ↦ by
    rw [isAppendageNode_iff, hSimp]; fin_cases v <;> decide
  have hne : oc_met ≠ oc_hcy := by decide
  have hdown : IsDownstream G oc_met oc_hcy := (oneCarbon_isCore_met_cho_and_hcy.2 oc_hcy).1
  have hP0 : IsIOPath G oc_met oc_hcy [0, 1, 3] :=
    (isIOPath_oneCarbon_met_hcy_iff _).mpr (by decide)
  obtain ⟨hq, hcast, hseq⟩ := superSimpleSeq_eq_of_list hne hdown 2 [0, 1, 3] (by decide) rfl
    (fun v ↦ by rw [hSS v]; fin_cases v <;> decide) [0, 1, 3] hP0 (by decide)
  let j₀ : Fin (superSimpleOrderCount G oc_met oc_hcy) := ⟨0, by rw [hq]; omega⟩
  let j₁ : Fin (superSimpleOrderCount G oc_met oc_hcy) := ⟨1, by rw [hq]; omega⟩
  have hj1_int : ∀ v : Fin 17, v ∈ ({2, 8, 9, 10, 11, 12, 13, 14, 15, 16} : Set (Fin 17)) →
      v ∈ simpleInterval G oc_met oc_hcy j₁ := by
    have hmem (P L M R : List (Fin 17)) (hP : P ∈ oneCarbonMetHcyPaths)
        (hEq : P = L ++ (1 : Fin 17) :: (M ++ (3 : Fin 17) :: R)) {v : Fin 17}
        (hv : v ∈ M) : v ∈ simpleInterval G oc_met oc_hcy j₁ :=
      mem_simpleInterval_of_isIOPath_between hne hdown j₁
        ((isIOPath_oneCarbon_met_hcy_iff P).mpr hP) (by rw [hseq, hseq]; exact hEq) hv
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmem [0, 1, 2, 3] [0] [2] [] (by decide) rfl (by simp)
    · exact hmem [0, 1, 8, 9, 3] [0] [8, 9] [] (by decide) rfl (by simp)
    · exact hmem [0, 1, 8, 9, 3] [0] [8, 9] [] (by decide) rfl (by simp)
    · exact hmem [0, 1, 9, 10, 2, 3] [0] [9, 10, 2] [] (by decide) rfl (by simp)
    · exact hmem [0, 1, 9, 11, 2, 3] [0] [9, 11, 2] [] (by decide) rfl (by simp)
    · exact hmem [0, 1, 9, 12, 11, 2, 3] [0] [9, 12, 11, 2] [] (by decide) rfl (by simp)
    · exact hmem [0, 1, 13, 3] [0] [13] [] (by decide) rfl (by simp)
    · exact hmem [0, 1, 16, 15, 14, 13, 3] [0] [16, 15, 14, 13] [] (by decide) rfl (by simp)
    · exact hmem [0, 1, 16, 15, 14, 13, 3] [0] [16, 15, 14, 13] [] (by decide) rfl (by simp)
    · exact hmem [0, 1, 16, 15, 14, 13, 3] [0] [16, 15, 14, 13] [] (by decide) rfl (by simp)
  have h4_app : IsAppendageNode G oc_met oc_hcy 4 := (hApp 4).mpr (.inl rfl)
  have h5_app : IsAppendageNode G oc_met oc_hcy 5 := (hApp 5).mpr (.inr (.inl rfl))
  have h6_app : IsAppendageNode G oc_met oc_hcy 6 := (hApp 6).mpr (.inr (.inr (.inl rfl)))
  have h7_app : IsAppendageNode G oc_met oc_hcy 7 := (hApp 7).mpr (.inr (.inr (.inr rfl)))
  let K_dhf : AppendageComponent G oc_met oc_hcy :=
    (appendageSubnetwork G oc_met oc_hcy).toSCC ⟨4, h4_app⟩
  let K_thf : AppendageComponent G oc_met oc_hcy :=
    (appendageSubnetwork G oc_met oc_hcy).toSCC ⟨5, h5_app⟩
  have hno4 : ∀ u : appendageVertexSet G oc_met oc_hcy, u.1 ≠ 4 →
      ¬ (appendageSubnetwork G oc_met oc_hcy).Adj u ⟨4, h4_app⟩ := fun u hu h ↦ by
    have hmem : u.1 = 4 ∨ u.1 = 5 ∨ u.1 = 6 ∨ u.1 = 7 := (hApp u.1).mp u.2
    have h4 : G.Adj u.1 4 := Digraph.induce_adj.mp h
    rcases hmem with h' | h' | h' | h' <;> rw [h'] at hu h4
    exacts [hu rfl, absurd h4 (by decide), absurd h4 (by decide), absurd h4 (by decide)]
  have h4_unique : ∀ {x : appendageVertexSet G oc_met oc_hcy},
      ReflTransGen (appendageSubnetwork G oc_met oc_hcy).Adj x ⟨4, h4_app⟩ → x.1 = 4 := by
    intro x hx; rcases ReflTransGen.cases_tail hx with rfl | ⟨w, _, hw4⟩
    · rfl
    · by_cases hw : w.1 = 4
      · exact absurd (by simpa [hw] using Digraph.induce_adj.mp hw4 : G.Adj 4 4) (by decide)
      · exact absurd hw4 (hno4 w hw)
  have hKdhf_set : K_dhf.vertexSet = {4} := by
    ext v; refine ⟨fun ⟨hv, hc⟩ ↦ h4_unique (Digraph.SCC.reflTransGen_of_mem_carrier hc rfl),
      fun hv ↦ hv ▸ ⟨h4_app, rfl⟩⟩
  have h567_reach : ∀ {a b : appendageVertexSet G oc_met oc_hcy},
      a.1 ∈ ({5, 6, 7} : Set (Fin 17)) → b.1 ∈ ({5, 6, 7} : Set (Fin 17)) →
      ReflTransGen (appendageSubnetwork G oc_met oc_hcy).Adj a b := fun {a b} ha hb ↦ by
    have h56 : (appendageSubnetwork G oc_met oc_hcy).Adj ⟨5, h5_app⟩ ⟨6, h6_app⟩ :=
      Digraph.induce_adj.mpr (show oneCarbonDigraph.Adj 5 6 by decide)
    have h65 : (appendageSubnetwork G oc_met oc_hcy).Adj ⟨6, h6_app⟩ ⟨5, h5_app⟩ :=
      Digraph.induce_adj.mpr (show oneCarbonDigraph.Adj 6 5 by decide)
    have h67 : (appendageSubnetwork G oc_met oc_hcy).Adj ⟨6, h6_app⟩ ⟨7, h7_app⟩ :=
      Digraph.induce_adj.mpr (show oneCarbonDigraph.Adj 6 7 by decide)
    have h76 : (appendageSubnetwork G oc_met oc_hcy).Adj ⟨7, h7_app⟩ ⟨6, h6_app⟩ :=
      Digraph.induce_adj.mpr (show oneCarbonDigraph.Adj 7 6 by decide)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · rw [Subtype.ext (ha.trans hb.symm)]
    · obtain rfl : a = ⟨5, h5_app⟩ := Subtype.ext ha
      obtain rfl : b = ⟨6, h6_app⟩ := Subtype.ext hb; exact .single h56
    · obtain rfl : a = ⟨5, h5_app⟩ := Subtype.ext ha
      obtain rfl : b = ⟨7, h7_app⟩ := Subtype.ext hb; exact (ReflTransGen.single h56).tail h67
    · obtain rfl : a = ⟨6, h6_app⟩ := Subtype.ext ha
      obtain rfl : b = ⟨5, h5_app⟩ := Subtype.ext hb; exact .single h65
    · rw [Subtype.ext (ha.trans hb.symm)]
    · obtain rfl : a = ⟨6, h6_app⟩ := Subtype.ext ha
      obtain rfl : b = ⟨7, h7_app⟩ := Subtype.ext hb; exact .single h67
    · obtain rfl : a = ⟨7, h7_app⟩ := Subtype.ext ha
      obtain rfl : b = ⟨5, h5_app⟩ := Subtype.ext hb; exact (ReflTransGen.single h76).tail h65
    · obtain rfl : a = ⟨7, h7_app⟩ := Subtype.ext ha
      obtain rfl : b = ⟨6, h6_app⟩ := Subtype.ext hb; exact .single h76
    · rw [Subtype.ext (ha.trans hb.symm)]
  have hKthf_set : K_thf.vertexSet = {5, 6, 7} := by
    ext v; refine ⟨fun ⟨hv, hc⟩ ↦ ?_, fun hv ↦ ?_⟩
    · rcases (hApp v).mp hv with rfl | rfl | rfl | rfl
      · have h54 : (5 : Fin 17) = 4 := h4_unique (Digraph.SCC.reflTransGen_of_mem_carrier rfl hc)
        omega
      · simp
      · simp
      · simp
    · have hv_app : IsAppendageNode G oc_met oc_hcy v := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      exact ⟨hv_app, Digraph.toSCC_eq_iff.mpr ⟨h567_reach hv (by simp), h567_reach (by simp) hv⟩⟩
  have hK_all : ∀ K : AppendageComponent G oc_met oc_hcy, K = K_dhf ∨ K = K_thf := fun K ↦ by
    obtain ⟨x, hx⟩ := K.carrier_nonempty
    rcases (hApp x.1).mp x.2 with hx4 | hx5 | hx6 | hx7
    · exact .inl (hx.symm.trans (congrArg _ (Subtype.ext hx4)))
    · exact .inr (hx.symm.trans (congrArg _ (Subtype.ext hx5)))
    · exact .inr (hx.symm.trans (Digraph.toSCC_eq_iff.mpr ⟨h567_reach (by simp [hx6]) (by simp),
        h567_reach (by simp) (by simp [hx6])⟩))
    · exact .inr (hx.symm.trans (Digraph.toSCC_eq_iff.mpr ⟨h567_reach (by simp [hx7]) (by simp),
        h567_reach (by simp) (by simp [hx7])⟩))
  let S_nss : Set (Fin 17) := {x | ¬ IsSuperSimpleNode G oc_met oc_hcy x}
  have h4_nss : (4 : Fin 17) ∈ S_nss := fun h ↦ absurd ((hSS 4).mp h) (by decide)
  have h5_nss : (5 : Fin 17) ∈ S_nss := fun h ↦ absurd ((hSS 5).mp h) (by decide)
  have h8_nss : (8 : Fin 17) ∈ S_nss := fun h ↦ absurd ((hSS 8).mp h) (by decide)
  let cyc4 : List {x : Fin 17 // x ∈ S_nss} := [⟨8, h8_nss⟩, ⟨4, h4_nss⟩, ⟨5, h5_nss⟩]
  have hCyc4 : (G.induce S_nss).IsDirectedCycle cyc4 :=
    isDirectedCycle_of_walk_triple ⟨8, h8_nss⟩ ⟨4, h4_nss⟩ ⟨5, h5_nss⟩
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
      (show oneCarbonDigraph.Adj 8 4 by decide) (show oneCarbonDigraph.Adj 4 5 by decide)
      (show oneCarbonDigraph.Adj 5 8 by decide)
  let cyc5 : List {x : Fin 17 // x ∈ S_nss} := [⟨8, h8_nss⟩, ⟨5, h5_nss⟩]
  have hCyc5 : (G.induce S_nss).IsDirectedCycle cyc5 :=
    isDirectedCycle_of_walk_pair ⟨8, h8_nss⟩ ⟨5, h5_nss⟩
      (fun h ↦ by cases h)
      (show oneCarbonDigraph.Adj 8 5 by decide) (show oneCarbonDigraph.Adj 5 8 by decide)
  have hNot_dhf : ¬ SatisfiesNoCycleCondition G oc_met oc_hcy K_dhf :=
    (not_satisfiesNoCycleCondition_iff hne hdown K_dhf).mpr
      ⟨cyc4, hCyc4, ⟨⟨4, h4_nss⟩, by simp [cyc4], by simp [hKdhf_set]⟩,
        ⟨⟨8, h8_nss⟩, by simp [cyc4], by simp [hKdhf_set]⟩⟩
  have hNot_thf : ¬ SatisfiesNoCycleCondition G oc_met oc_hcy K_thf :=
    (not_satisfiesNoCycleCondition_iff hne hdown K_thf).mpr
      ⟨cyc5, hCyc5, ⟨⟨5, h5_nss⟩, by simp [cyc5], by simp [hKthf_set]⟩,
        ⟨⟨8, h8_nss⟩, by simp [cyc5], by simp [hKthf_set]⟩⟩
  have hAtt_dhf : attachedStructuralIdx G oc_met oc_hcy K_dhf = some j₁ :=
    (attachedStructuralIdx_eq_some_iff hne hdown K_dhf j₁).mpr
      ⟨hNot_dhf, cyc4, hCyc4, ⟨⟨4, h4_nss⟩, by simp [cyc4], by simp [hKdhf_set]⟩,
        ⟨⟨8, h8_nss⟩, by simp [cyc4], hj1_int 8 (by simp)⟩⟩
  have hAtt_thf : attachedStructuralIdx G oc_met oc_hcy K_thf = some j₁ :=
    (attachedStructuralIdx_eq_some_iff hne hdown K_thf j₁).mpr
      ⟨hNot_thf, cyc5, hCyc5, ⟨⟨5, h5_nss⟩, by simp [cyc5], by simp [hKthf_set]⟩,
        ⟨⟨8, h8_nss⟩, by simp [cyc5], hj1_int 8 (by simp)⟩⟩
  have hmem_st (j : Fin (superSimpleOrderCount G oc_met oc_hcy)) (v : Fin 17) :
      v ∈ superSimpleStructuralVertexSet G oc_met oc_hcy j ↔
        v = superSimpleSeq G oc_met oc_hcy j.castSucc ∨
        v = superSimpleSeq G oc_met oc_hcy j.succ ∨
        (j = j₁ ∧ (v ∈ ({2, 8, 9, 10, 11, 12, 13, 14, 15, 16} : Set (Fin 17)) ∨
          v = 4 ∨ v ∈ ({5, 6, 7} : Set (Fin 17)))) := by
    rw [mem_superSimpleStructuralVertexSet_iff]
    refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
    · rintro (hv | ⟨K, hK, hvK⟩)
      · have hvs : v ∈ ({2, 8, 9, 10, 11, 12, 13, 14, 15, 16} : Set (Fin 17)) := by
          have h1 := (hSimp v).mp (isSimpleNode_of_mem_simpleInterval hv)
          have h2 := not_isSuperSimpleNode_of_mem_simpleInterval hv; rw [hSS] at h2
          revert h1 h2; fin_cases v <;> decide
        exact ⟨by_contra fun hne' ↦ Set.disjoint_left.mp
          (pairwise_disjoint_simpleInterval hne hdown hne') hv (hj1_int v hvs), .inl hvs⟩
      · rcases hK_all K with rfl | rfl
        · rw [hAtt_dhf] at hK
          exact ⟨(Option.some.inj hK).symm, .inr (.inl (by simpa [hKdhf_set] using hvK))⟩
        · rw [hAtt_thf] at hK
          exact ⟨(Option.some.inj hK).symm, .inr (.inr (by simpa [hKthf_set] using hvK))⟩
    · rintro ⟨rfl, hvs | rfl | hv5⟩
      · exact .inl (hj1_int v hvs)
      · exact .inr ⟨K_dhf, hAtt_dhf, by simp [hKdhf_set]⟩
      · exact .inr ⟨K_thf, hAtt_thf, by simp [hKthf_set, hv5]⟩
  have hV (k : Fin 2) (S : Set (Fin 17))
      (hdec : ∀ v : Fin 17, (v = ([0, 1, 3] : List (Fin 17))[k.1]'(by simp; omega) ∨
        v = ([0, 1, 3] : List (Fin 17))[k.1 + 1]'(by simp; omega) ∨
        (k.1 = 1 ∧ (v ∈ ({2, 8, 9, 10, 11, 12, 13, 14, 15, 16} : Set (Fin 17)) ∨
          v = 4 ∨ v ∈ ({5, 6, 7} : Set (Fin 17))))) ↔ v ∈ S) :
      superSimpleStructuralVertexSet G oc_met oc_hcy (k.cast hq.symm) = S := by
    ext v; rw [hmem_st, hseq, hseq, show (k.cast hq.symm = j₁) ↔ k.1 = 1 from Fin.ext_iff]
    exact hdec v
  refine ⟨isIOPath_oneCarbon_met_hcy_iff, by decide, hq, hSS, hSimp, hApp,
    fun K ↦ (hK_all K).elim (fun h ↦ h ▸ hNot_dhf) (fun h ↦ h ▸ hNot_thf),
    j₀, j₁, K_dhf, K_thf, rfl, rfl, hKdhf_set, hKthf_set, hK_all, hAtt_dhf, hAtt_thf,
    hV 0 _ (fun v ↦ by fin_cases v <;> decide),
    hV 1 _ (fun v ↦ by fin_cases v <;> decide)⟩


end Classifications

end Papers.arxiv_2603_08882
