module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.UniversalSimWellFormed

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Data.List.GetD

/-!
# Exact Classical Routing Permutation Semantics of `univRouteLayers`

This module proves the exact wire-permutation semantics of the four-stage binary-tree `CSWAP`
routing network `univRouteLayers` in the universal layered simulator (`UniversalSimulator.lean`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Papers.arxiv_2608_19158.isClassical_univRouteLayers`.
* `Papers.arxiv_2608_19158.classicalRun_univRouteLayers`.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum

namespace Papers.arxiv_2608_19158

lemma flatten_reverse_map_reverse {α : Type*} (L : List (List α)) :
    (L.reverse.map List.reverse).flatten = L.flatten.reverse := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.reverse_append, ih]

lemma classicalRun_reverse_eq_classicalUnrun {m : ℕ} (gs : List GateCode)
    (x : Fin m → Bool) :
    GateCode.classicalRun gs.reverse x = GateCode.classicalUnrun gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons, GateCode.classicalRun_append, GateCode.classicalRun_cons,
      GateCode.classicalRun_nil, GateCode.classicalUnrun_cons, ih]

lemma classicalRun_eq_of_matrix_eq {m : ℕ} {gs₁ gs₂ : List GateCode}
    (h₁ : GateCode.IsClassical m gs₁) (h₂ : GateCode.IsClassical m gs₂)
    (hmat : (Circuit.ofCodes m gs₁).matrix = (Circuit.ofCodes m gs₂).matrix)
    (x : Fin m → Bool) :
    GateCode.classicalRun gs₁ x = GateCode.classicalRun gs₂ x := by
  have hket : ket (GateCode.classicalRun gs₁ x) = ket (GateCode.classicalRun gs₂ x) := by
    rw [← Circuit.eval_ofCodes_ket h₁, ← Circuit.eval_ofCodes_ket h₂, Circuit.eval, Circuit.eval,
      hmat]
  by_contra hne
  have h0 := congrArg (fun ψ : Qubits m ↦ ψ.ofLp (GateCode.classicalRun gs₁ x)) hket
  simp [ket_apply, hne] at h0

private lemma flatMap_range_map_three {α : Type*} (h : ℕ) (F : ℕ → ℕ → α) :
    ((List.range h).flatMap fun r ↦ (List.range 3).map fun s ↦ F r s) =
      (List.range (3 * h)).map fun t ↦ F (t / 3) (t % 3) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ (n := h), List.flatMap_append, List.flatMap_singleton, ih]
    have hr : List.range (3 * (h + 1)) =
        List.range (3 * h) ++ [3 * h, 3 * h + 1, 3 * h + 2] := by
      have h3 : 3 * (h + 1) = 3 * h + 1 + 1 + 1 := by omega
      conv_lhs => rw [h3, List.range_succ, List.range_succ, List.range_succ]
      simp [List.append_assoc]
    rw [hr, List.map_append]
    congr 1
    simp only [show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil,
      show (3 * h) / 3 = h by omega, show (3 * h) % 3 = 0 by omega,
      show (3 * h + 1) / 3 = h by omega, show (3 * h + 1) % 3 = 1 by omega,
      show (3 * h + 2) / 3 = h by omega, show (3 * h + 2) % 3 = 2 by omega]

private lemma getD_routeTreeLayers {h leafBase step ctrlBase t : ℕ} (ht : t < 3 * h) :
    (routeTreeLayers h leafBase step ctrlBase).getD t [] =
      (routeTreeLevel h leafBase step ctrlBase (t / 3)).getD (t % 3) [] := by
  have hdiv : t / 3 < h := by omega
  have hmod : t % 3 < 3 := Nat.mod_lt t (by norm_num)
  have hdecomp : t = (t / 3) * 3 + (t % 3) := by omega
  rw [routeTreeLayers_eq]
  have hstep : ∀ n ≤ h, ∀ r < n, ∀ s < 3,
      ((List.range n).flatMap (routeTreeLevel h leafBase step ctrlBase)).getD (r * 3 + s) [] =
        (routeTreeLevel h leafBase step ctrlBase r).getD s [] := by
    intro n hn
    induction n with
    | zero => intro r hr; omega
    | succ n ih =>
      intro r hr s hs
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen : ((List.range n).flatMap (routeTreeLevel h leafBase step ctrlBase)).length =
          3 * n := by
        simp only [List.length_flatMap, routeTreeLevel_eq, List.length_cons, List.length_nil,
          List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
        ring
      by_cases hrn : r < n
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
        exact ih (by omega) r hrn s hs
      · have hreq : r = n := by omega
        subst r
        have hlen3 : (routeTreeLevel h leafBase step ctrlBase n).length = 3 := by
          simp [routeTreeLevel_eq]
        rw [List.getD_eq_getElem _ _ (by simp [hlen, hlen3]; omega),
          List.getElem_append_right (by omega)]
        have hsub : n * 3 + s -
            ((List.range n).flatMap (routeTreeLevel h leafBase step ctrlBase)).length = s := by
          rw [hlen]; omega
        simp only [hsub]
        exact (List.getD_eq_getElem _ _ (by rw [hlen3]; omega)).symm
  conv_lhs => rw [hdecomp]
  exact hstep h le_rfl (t / 3) hdiv (t % 3) hmod

lemma isClassical_univRouteLayers {p D ℓ : ℕ} (hℓ : ℓ < D) :
    GateCode.IsClassical (univWidthW (2 ^ p) D) (univRouteLayers p (2 ^ p) D ℓ).flatten := by
  let W := 2 ^ p
  have hwf := (LayeredCircuit.wellFormed_iff _ _).mp (wellFormed_universalLayeredSimFromW p D)
  have h4W : 2 ^ (p + 2) = 4 * W := by simp [W, pow_add]; ring
  have hcap1 : 2 ^ (p + 2) ≤ 4 * W := le_of_eq h4W
  have hcap2 : 2 ^ p ≤ 4 * W := by change W ≤ 4 * W; omega
  intro g hg
  rw [List.mem_flatten] at hg
  obtain ⟨L, hL, hgL⟩ := hg
  have hLmem : L ∈ (universalLayeredSimFromW p W D).layers := by
    simp only [universalLayeredSimFromW_eq, List.mem_flatMap, List.mem_range]
    exact ⟨ℓ, hℓ, by
      dsimp only [W]
      simp only [univMacroLayer_eq, List.mem_append]
      exact Or.inl (Or.inl hL)⟩
  have hgw : g.WellFormed (univWidthW W D) :=
    ((wellFormedGateLayer_iff _ _).mp (hwf.2.2 L hLmem)).1 g hgL
  refine ⟨?_, hgw⟩
  simp only [univRouteLayers_eq, List.mem_append] at hL
  rcases hL with ((hL | hL) | hL) | hL
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
    obtain ⟨i, _, hg'⟩ := List.mem_flatMap.mp hgL
    rw [cswapLayers_eq] at hg'
    rcases s with _ | _ | _ | s <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.mem_singleton,
        List.not_mem_nil] at hg' <;> (subst hg'; rfl)
  · obtain ⟨r, hr, hL⟩ := List.mem_flatMap.mp hL
    have hr' := List.mem_range.mp hr
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
    obtain ⟨i, _, hg'⟩ := List.mem_flatMap.mp hgL
    rw [routeTreeLevelFromW_eq hcap1 hr', routeTreeLevel_eq] at hg'
    rcases s with _ | _ | _ | s <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.mem_map,
        List.not_mem_nil] at hg' <;> (obtain ⟨_, _, rfl⟩ := hg'; rfl)
  · obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
    rw [List.mem_reverse] at hgL hL₀
    obtain ⟨r, hr, hL₀⟩ := List.mem_flatMap.mp hL₀
    have hr' := List.mem_range.mp hr
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL₀
    obtain ⟨k, _, hg'⟩ := List.mem_flatMap.mp hgL
    rw [routeTreeLevelFromW_eq hcap2 hr', routeTreeLevel_eq] at hg'
    rcases s with _ | _ | _ | s <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.mem_map,
        List.not_mem_nil] at hg' <;> (obtain ⟨_, _, rfl⟩ := hg'; rfl)
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
    obtain ⟨k, _, hg'⟩ := List.mem_flatMap.mp hgL
    rw [cswapLayers_eq] at hg'
    rcases s with _ | _ | _ | s <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.mem_singleton,
        List.not_mem_nil] at hg' <;> (subst hg'; rfl)

private lemma classicalRun_univRowActive {p W D ℓ : ℕ} (hW : W = 2 ^ p) (hℓ : ℓ < D)
    (layer : List GateCode) (x : Fin (univWidthW W D) → Bool)
    (hrowActBit : ∀ i < W,
      readBit x (univRowCtrlW W ℓ i) = (portOfWire W layer i).isSome)
    (hgrid0 : ∀ i < W, readBit x (univGridWireW W D i 0) = false)
    (q' : ℕ) :
    readBit (GateCode.classicalRun (univRowActiveLayers W D ℓ).flatten x) q' =
      if q' < W then
        (if (portOfWire W layer q').isSome then false else readBit x q')
      else if isGridWire W D q' ∧ gridCol W D q' = 0 then
        (if (portOfWire W layer (gridRow W D q')).isSome then
          readBit x (gridRow W D q') else false)
      else readBit x q' := by
  have hWpos : 0 < W := by rw [hW]; exact pow_pos (by norm_num) p
  have hinp : univInputLenW W D + 1 ≤ univWidthW W D := by simp only [univWidthW_eq]; omega
  have hcl1 : GateCode.IsClassical (univWidthW W D) (univRowActiveLayers W D ℓ).flatten := by
    rw [hW]
    have hrt := isClassical_univRouteLayers (p := p) hℓ
    simp only [univRouteLayers_eq, List.flatten_append, GateCode.IsClassical.append] at hrt
    exact hrt.1.1.1
  have htr := ofCodes_transpose_eq_flatMap (m := univWidthW W D) 3
    ((List.range W).map fun i ↦ cswapLayers (univRowCtrlW W ℓ i) i (univGridWireW W D i 0))
    (fun B hB ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB; simp [cswapLayers_eq])
    (by
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro a b ha hb hab l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
      simp only [List.length_range] at ha hb
      simp only [List.getElem_range] at hl₁ hl₂
      obtain ⟨s₁, hs₁, rfl⟩ := List.mem_iff_getElem.mp hl₁
      obtain ⟨s₂, hs₂, rfl⟩ := List.mem_iff_getElem.mp hl₂
      rw [← List.getD_eq_getElem _ [] hs₁] at hg₁
      rw [← List.getD_eq_getElem _ [] hs₂] at hg₂
      have h1 := mem_gateCodeWires_cswap_getD hg₁ hw₁
      have h2 := mem_gateCodeWires_cswap_getD hg₂ hw₂
      have ha1 := univRowCtrlW_lt_inputLen hℓ ha (off := 0) (by omega)
      have hb1 := univRowCtrlW_lt_inputLen hℓ hb (off := 0) (by omega)
      have ha_ge : W ≤ univRowCtrlW W ℓ a := by
        simp only [univRowCtrlW_eq, univLayerCtrlW_eq]; omega
      have hb_ge : W ≤ univRowCtrlW W ℓ b := by
        simp only [univRowCtrlW_eq, univLayerCtrlW_eq]; omega
      have hga_ge : univInputLenW W D ≤ univGridWireW W D a 0 := by
        simp only [univGridWireW_eq]; omega
      have hgb_ge : univInputLenW W D ≤ univGridWireW W D b 0 := by
        simp only [univGridWireW_eq]; omega
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
      · exact univRowCtrlW_disj (W := W) (ℓ := ℓ) (off₁ := 0) (off₂ := 0) (Nat.ne_of_lt hab)
          (by omega) (by omega) (by simpa using h)
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact Nat.ne_of_lt hab (univGridWireW_inj (by omega) (by omega) h).1)
  have hlhs : ((List.range 3).map fun s ↦
        ((List.range W).map fun i ↦
          cswapLayers (univRowCtrlW W ℓ i) i (univGridWireW W D i 0)).flatMap
          fun B ↦ B.getD s []).flatten = (univRowActiveLayers W D ℓ).flatten := by
    simp [univRowActiveLayers_eq, List.flatMap_map]
  rw [hlhs, List.flatMap_map] at htr
  have hcl_seq : GateCode.IsClassical (univWidthW W D)
      ((List.range W).flatMap fun i ↦
        (cswapLayers (univRowCtrlW W ℓ i) i (univGridWireW W D i 0)).flatten) :=
    GateCode.IsClassical.flatMap fun i hi ↦ by
      have hi' := List.mem_range.mp hi
      have hrc := univRowCtrlW_lt_inputLen hℓ hi' (off := 0) (by omega)
      have hrc_ge : W ≤ univRowCtrlW W ℓ i := by
        simp only [univRowCtrlW_eq, univLayerCtrlW_eq]; omega
      have hgw := univGridWireW_lt_width (D := D) hi' (k := 0) (by omega)
      have hgw_ge : univInputLenW W D ≤ univGridWireW W D i 0 := by
        simp only [univGridWireW_eq]; omega
      exact isClassical_cswapLayers (by omega) (by omega) hgw (by omega) (by omega) (by omega)
  have hrun : GateCode.classicalRun (univRowActiveLayers W D ℓ).flatten x =
      (List.range W).foldl (fun y i ↦
        GateCode.classicalRun
          (cswapLayers (univRowCtrlW W ℓ i) i (univGridWireW W D i 0)).flatten y) x := by
    rw [← GateCode.classicalRun_flatMap]
    exact classicalRun_eq_of_matrix_eq hcl1 hcl_seq htr x
  have hfold : ∀ n ≤ W, ∀ q',
      readBit ((List.range n).foldl (fun y i ↦
        GateCode.classicalRun
          (cswapLayers (univRowCtrlW W ℓ i) i (univGridWireW W D i 0)).flatten y) x) q' =
      if q' < n then
        (if (portOfWire W layer q').isSome then false else readBit x q')
      else if isGridWire W D q' ∧ gridRow W D q' < n ∧ gridCol W D q' = 0 then
        (if (portOfWire W layer (gridRow W D q')).isSome then
          readBit x (gridRow W D q') else false)
      else readBit x q' := by
    intro n hn
    induction n with
    | zero => intro q'; simp
    | succ i ih =>
      intro q'
      have hi : i < W := by omega
      have hrc := univRowCtrlW_lt_inputLen hℓ hi (off := 0) (by omega)
      have hrc_ge : W ≤ univRowCtrlW W ℓ i := by
        simp only [univRowCtrlW_eq, univLayerCtrlW_eq]; omega
      have hgw := univGridWireW_lt_width (D := D) hi (k := 0) (by omega)
      have hgw_ge : univInputLenW W D ≤ univGridWireW W D i 0 := by
        simp only [univGridWireW_eq]; omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set y := (List.range i).foldl (fun y j ↦
        GateCode.classicalRun
          (cswapLayers (univRowCtrlW W ℓ j) j (univGridWireW W D j 0)).flatten y) x
      rw [readBit_classicalRun_cswap (by omega) (by omega) hgw (by omega) (by omega) (by omega)]
      have hyc : readBit y (univRowCtrlW W ℓ i) = (portOfWire W layer i).isSome := by
        rw [ih (by omega)]
        have h1 : ¬univRowCtrlW W ℓ i < i := by omega
        have h2 : ¬isGridWire W D (univRowCtrlW W ℓ i) := by simp only [isGridWire_iff]; omega
        simp only [h1, h2, false_and, ↓reduceIte, hrowActBit i hi]
      have hyi : readBit y i = readBit x i := by
        rw [ih (by omega)]
        have h2 : ¬isGridWire W D i := by simp only [isGridWire_iff, univInputLenW_eq]; omega
        simp only [Nat.lt_irrefl, h2, false_and, ↓reduceIte]
      have hyg : readBit y (univGridWireW W D i 0) = false := by
        rw [ih (by omega)]
        have h1 : ¬univGridWireW W D i 0 < i := by
          simp only [univGridWireW_eq, univInputLenW_eq]; omega
        have hr := gridRow_univGridWireW (W := W) (D := D) (i := i) (k := 0) (by omega)
        simp only [h1, hr, Nat.lt_irrefl, false_and, and_false, ↓reduceIte, hgrid0 i hi]
      rw [hyc, hyi, hyg]
      by_cases hqi : q' = i
      · subst hqi
        simp only [↓reduceIte, Nat.lt_succ_self]
        cases (portOfWire W layer q').isSome <;> simp [hyi]
      · by_cases hqg : q' = univGridWireW W D i 0
        · subst hqg
          have h1 : ¬univGridWireW W D i 0 < i + 1 := by
            simp only [univGridWireW_eq, univInputLenW_eq]; omega
          have his := isGridWire_univGridWireW (D := D) hi (k := 0) (by omega)
          have hr := gridRow_univGridWireW (W := W) (D := D) (i := i) (k := 0) (by omega)
          have hc := gridCol_univGridWireW (W := W) (D := D) (i := i) (k := 0) (by omega)
          simp only [hqi, h1, his, hr, hc, Nat.lt_succ_self, and_self, ↓reduceIte]
          cases (portOfWire W layer i).isSome <;> simp [hyg]
        · have hno : (if (portOfWire W layer i).isSome = true then
              if q' = i then false else if q' = univGridWireW W D i 0 then readBit x i
              else readBit y q' else readBit y q') = readBit y q' := by
            cases (portOfWire W layer i).isSome <;> simp [hqi, hqg]
          rw [hno, ih (by omega)]
          have hne_gr : ¬(isGridWire W D q' ∧ gridRow W D q' = i ∧ gridCol W D q' = 0) := by
            rintro ⟨hgq, hr, hc⟩
            have := univGridWireW_gridRow_gridCol hgq
            rw [hr, hc] at this; exact hqg this.symm
          by_cases hqlt : q' < i
          · simp [hqlt, show q' < i + 1 by omega]
          · simp only [hqlt, show ¬q' < i + 1 by omega, ↓reduceIte]
            by_cases hG : isGridWire W D q' ∧ gridRow W D q' < i ∧ gridCol W D q' = 0
            · simp [hG.1, hG.2.1, hG.2.2, show gridRow W D q' < i + 1 by omega]
            · have hG' : ¬(isGridWire W D q' ∧ gridRow W D q' < i + 1 ∧ gridCol W D q' = 0) := by
                rintro ⟨a, b, c⟩
                by_cases hri : gridRow W D q' = i
                · exact hne_gr ⟨a, hri, c⟩
                · exact hG ⟨a, by omega, c⟩
              simp only [hG, hG', ↓reduceIte]
  rw [hrun, hfold W le_rfl q']
  by_cases hqW : q' < W
  · simp [hqW]
  · simp only [hqW, ↓reduceIte]
    by_cases hG : isGridWire W D q'
    · simp [hG, gridRow_lt hWpos hG]
    · simp [hG]

private lemma classicalRun_univRowTree {p W D ℓ : ℕ} (hW : W = 2 ^ p) (hℓ : ℓ < D)
    {layer : List GateCode} (hlayer : WellFormedGateLayer W layer)
    (x x₁ : Fin (univWidthW W D) → Bool)
    (hrowTreeBit : ∀ i < W, ∀ r < p + 2, ∀ j < 2 ^ r,
      readBit x (univRowCtrlW W ℓ i + 1 + (2 ^ r - 1 + j)) =
        match portOfWire W layer i with | none => false | some k => routeBit (p + 2) k r j)
    (hgrid : ∀ i < W, ∀ k < 4 * W, readBit x (univGridWireW W D i k) = false)
    (hx₁ : ∀ q', readBit x₁ q' =
      if q' < W then
        (if (portOfWire W layer q').isSome then false else readBit x q')
      else if isGridWire W D q' ∧ gridCol W D q' = 0 then
        (if (portOfWire W layer (gridRow W D q')).isSome then
          readBit x (gridRow W D q') else false)
      else readBit x q')
    (q' : ℕ) :
    readBit (GateCode.classicalRun (univRowTreeLayers p W D ℓ).flatten x₁) q' =
      if q' < W then
        (if (portOfWire W layer q').isSome then false else readBit x q')
      else if isGridWire W D q' then
        (if portOfWire W layer (gridRow W D q') = some (gridCol W D q') then
          readBit x (gridRow W D q') else false)
      else readBit x q' := by
  have hWpos : 0 < W := by rw [hW]; exact pow_pos (by norm_num) p
  have h4W : 2 ^ (p + 2) = 4 * W := by rw [hW, pow_add]; ring
  have hcap1 : 2 ^ (p + 2) ≤ 4 * W := le_of_eq h4W
  have hinp : univInputLenW W D + 1 ≤ univWidthW W D := by simp only [univWidthW_eq]; omega
  have hcl2 : GateCode.IsClassical (univWidthW W D) (univRowTreeLayers p W D ℓ).flatten := by
    rw [hW]
    have hrt := isClassical_univRouteLayers (p := p) hℓ
    simp only [univRouteLayers_eq, List.flatten_append, GateCode.IsClassical.append] at hrt
    exact hrt.1.1.2
  let rowBlocks : List (List (List GateCode)) := (List.range W).map fun i ↦
    routeTreeLayers (p + 2) (univGridWireW W D i 0) 1 (univRowCtrlW W ℓ i + 1)
  have htr := ofCodes_transpose_eq_flatMap (m := univWidthW W D) (3 * (p + 2)) rowBlocks
    (fun B hB ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB; exact length_routeTreeLayers ..)
    (by
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro a b ha hb hab l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
      simp only [List.length_range] at ha hb
      simp only [List.getElem_range, routeTreeLayers_eq] at hl₁ hl₂
      obtain ⟨r₁, hr₁, hl₁'⟩ := List.mem_flatMap.mp hl₁
      obtain ⟨r₂, hr₂, hl₂'⟩ := List.mem_flatMap.mp hl₂
      have hr₁' := List.mem_range.mp hr₁; have hr₂' := List.mem_range.mp hr₂
      obtain ⟨s₁, hs₁, rfl⟩ := List.mem_iff_getElem.mp hl₁'
      obtain ⟨s₂, hs₂, rfl⟩ := List.mem_iff_getElem.mp hl₂'
      rw [← List.getD_eq_getElem _ [] hs₁] at hg₁
      rw [← List.getD_eq_getElem _ [] hs₂] at hg₂
      have h1 := mem_gateCodeWires_routeTreeLevel hr₁' hg₁ hw₁
      have h2 := mem_gateCodeWires_routeTreeLevel hr₂' hg₂ hw₂
      rcases h1 with ⟨t₁, ht₁, rfl⟩ | ⟨c₁, hc₁, rfl⟩ <;>
        rcases h2 with ⟨t₂, ht₂, he⟩ | ⟨c₂, hc₂, he⟩
      · have he' : univGridWireW W D a t₁ = univGridWireW W D b t₂ := by
          simp only [univGridWireW_eq] at *; omega
        exact Nat.ne_of_lt hab
          (univGridWireW_inj (by rw [h4W] at ht₁; omega) (by rw [h4W] at ht₂; omega) he').1
      · have hc := univRowCtrlW_lt_inputLen hℓ hb (off := 1 + c₂) (by rw [h4W] at hc₂; omega)
        have hg : univInputLenW W D ≤ univGridWireW W D a 0 + t₁ * 1 := by
          simp only [univGridWireW_eq]; omega
        omega
      · have hc := univRowCtrlW_lt_inputLen hℓ ha (off := 1 + c₁) (by rw [h4W] at hc₁; omega)
        have hg : univInputLenW W D ≤ univGridWireW W D b 0 + t₂ * 1 := by
          simp only [univGridWireW_eq]; omega
        omega
      · exact univRowCtrlW_disj (W := W) (ℓ := ℓ) (off₁ := 1 + c₁) (off₂ := 1 + c₂)
          (Nat.ne_of_lt hab) (by rw [h4W] at hc₁; omega) (by rw [h4W] at hc₂; omega) (by omega))
  have hlhs : ((List.range (3 * (p + 2))).map fun t ↦
        rowBlocks.flatMap fun B ↦ B.getD t []).flatten = (univRowTreeLayers p W D ℓ).flatten := by
    congr 1
    simp only [univRowTreeLayers_eq]
    rw [flatMap_range_map_three]
    refine List.map_congr_left fun t ht ↦ ?_
    have ht' := List.mem_range.mp ht
    simp only [rowBlocks, List.flatMap_map]
    refine List.flatMap_congr fun i _ ↦ ?_
    rw [getD_routeTreeLayers ht', routeTreeLevelFromW_eq hcap1 (by omega)]
  rw [hlhs, List.flatMap_map] at htr
  have hcl_seq : GateCode.IsClassical (univWidthW W D)
      ((List.range W).flatMap fun i ↦
        (routeTreeLayers (p + 2) (univGridWireW W D i 0) 1 (univRowCtrlW W ℓ i + 1)).flatten) :=
    GateCode.IsClassical.flatMap fun i hi ↦ by
      have hi' := List.mem_range.mp hi
      have hiu : (i + 1) * (4 * W) ≤ W * (4 * W) := Nat.mul_le_mul_right _ hi'
      have hrc := univRowCtrlW_lt_inputLen hℓ hi' (off := 4 * W - 1) (by omega)
      exact isClassical_routeTreeLayers Nat.one_pos
        (by rw [h4W]; simp only [univGridWireW_eq, univWidthW_eq]; nlinarith) (by rw [h4W]; omega)
        (fun t ht c hc ↦ by
          have h1 := univRowCtrlW_lt_inputLen hℓ hi' (off := 1 + c) (by rw [h4W] at hc; omega)
          have h2 : univInputLenW W D ≤ univGridWireW W D i 0 + t * 1 := by
            simp only [univGridWireW_eq]; omega
          omega)
  have hrun : GateCode.classicalRun (univRowTreeLayers p W D ℓ).flatten x₁ =
      (List.range W).foldl (fun y i ↦
        GateCode.classicalRun
          (routeTreeLayers (p + 2) (univGridWireW W D i 0) 1 (univRowCtrlW W ℓ i + 1)).flatten
          y) x₁ := by
    rw [← GateCode.classicalRun_flatMap]
    exact classicalRun_eq_of_matrix_eq hcl2 hcl_seq htr x₁
  have hfold : ∀ n ≤ W, ∀ q',
      readBit ((List.range n).foldl (fun y i ↦
        GateCode.classicalRun
          (routeTreeLayers (p + 2) (univGridWireW W D i 0) 1 (univRowCtrlW W ℓ i + 1)).flatten
          y) x₁) q' =
      if q' < W then
        (if (portOfWire W layer q').isSome then false else readBit x q')
      else if isGridWire W D q' then
        (if gridRow W D q' < n then
          (if portOfWire W layer (gridRow W D q') = some (gridCol W D q') then
            readBit x (gridRow W D q') else false)
        else if gridCol W D q' = 0 then
          (if (portOfWire W layer (gridRow W D q')).isSome then
            readBit x (gridRow W D q') else false)
        else false)
      else readBit x q' := by
    intro n hn
    induction n with
    | zero =>
      intro q'
      simp only [List.range_zero, List.foldl_nil, hx₁]
      by_cases hqW : q' < W
      · simp [hqW]
      · simp only [hqW, Nat.not_lt_zero, ↓reduceIte]
        by_cases hG : isGridWire W D q'
        · by_cases hC : gridCol W D q' = 0
          · simp [hG, hC]
          · simp only [hG, hC, and_false, ↓reduceIte]
            have heq := univGridWireW_gridRow_gridCol hG
            rw [← heq, hgrid _ (gridRow_lt hWpos hG) _ (gridCol_lt hWpos)]
        · simp [hG]
    | succ i ih =>
      intro q'
      have hi : i < W := by omega
      have hiu : (i + 1) * (4 * W) ≤ W * (4 * W) := Nat.mul_le_mul_right _ hi
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set y := (List.range i).foldl (fun y j ↦
        GateCode.classicalRun
          (routeTreeLayers (p + 2) (univGridWireW W D j 0) 1 (univRowCtrlW W ℓ j + 1)).flatten
          y) x₁
      have hrc := univRowCtrlW_lt_inputLen hℓ hi (off := 4 * W - 1) (by omega)
      have hleaf : univGridWireW W D i 0 + 2 ^ (p + 2) * 1 ≤ univWidthW W D := by
        rw [h4W]; simp only [univGridWireW_eq, univWidthW_eq]; nlinarith
      have hctrl_ub : univRowCtrlW W ℓ i + 1 + 2 ^ (p + 2) ≤ univWidthW W D := by
        rw [h4W]; omega
      have hdisj : ∀ t < 2 ^ (p + 2), ∀ c < 2 ^ (p + 2) - 1,
          univGridWireW W D i 0 + t * 1 ≠ univRowCtrlW W ℓ i + 1 + c := fun t ht c hc ↦ by
        have h1 := univRowCtrlW_lt_inputLen hℓ hi (off := 1 + c) (by rw [h4W] at hc; omega)
        have h2 : univInputLenW W D ≤ univGridWireW W D i 0 + t * 1 := by
          simp only [univGridWireW_eq]; omega
        omega
      have hy_ctrl : ∀ r < p + 2, ∀ j < 2 ^ r,
          readBit y (univRowCtrlW W ℓ i + 1 + (2 ^ r - 1 + j)) =
            match portOfWire W layer i with | none => false | some k => routeBit (p + 2) k r j := by
        intro r hr j hj
        have hjlt : 1 + (2 ^ r - 1 + j) < 4 * W := by
          have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
          have h2 : 2 ^ (r + 1) ≤ 2 ^ (p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ, mul_two] at h2; omega
        have hlt_in := univRowCtrlW_lt_inputLen hℓ hi hjlt
        rw [ih (by omega)]
        have h1 : ¬univRowCtrlW W ℓ i + 1 + (2 ^ r - 1 + j) < W := by
          simp only [univRowCtrlW_eq, univLayerCtrlW_eq]; omega
        have h2 : ¬isGridWire W D (univRowCtrlW W ℓ i + 1 + (2 ^ r - 1 + j)) := by
          simp only [isGridWire_iff]; omega
        simp only [h1, h2, ↓reduceIte]
        exact hrowTreeBit i hi r hr j hj
      have hy_grid_i : ∀ k < 4 * W, readBit y (univGridWireW W D i k) =
          if k = 0 then (if (portOfWire W layer i).isSome then readBit x i else false)
          else false := by
        intro k hk
        rw [ih (by omega)]
        have h1 : ¬univGridWireW W D i k < W := by
          simp only [univGridWireW_eq, univInputLenW_eq]; omega
        have his := isGridWire_univGridWireW (D := D) hi hk
        have hr := gridRow_univGridWireW (W := W) (D := D) (i := i) hk
        have hc := gridCol_univGridWireW (W := W) (D := D) (i := i) hk
        simp only [h1, his, hr, hc, Nat.lt_irrefl, ↓reduceIte]
      have hleaf_eq : ∀ t, univGridWireW W D i 0 + t * 1 = univGridWireW W D i t := fun t ↦ by
        simp only [univGridWireW_eq]; omega
      cases hp : portOfWire W layer i with
      | none =>
        have hrun_id := classicalRun_routeTree_inactive Nat.one_pos hleaf hctrl_ub hdisj y
          (fun r hr j hj ↦ by rw [hy_ctrl r hr j hj, hp])
        rw [hrun_id, ih (by omega)]
        by_cases hqW : q' < W
        · simp [hqW]
        · simp only [hqW, ↓reduceIte]
          by_cases hG : isGridWire W D q'
          · simp only [hG, ↓reduceIte]
            by_cases hri : gridRow W D q' = i
            · simp [hri, hp]
            · by_cases hlt : gridRow W D q' < i
              · simp [hlt, show gridRow W D q' < i + 1 by omega]
              · simp [hlt, show ¬gridRow W D q' < i + 1 by omega]
          · simp [hG]
      | some k =>
        have hklt : k < 2 ^ (p + 2) := by
          have := (wireOfPort_lt_of_eq_some hlayer ((portOfWire_eq_some_iff hlayer).mp hp)).1
          omega
        have hrun_act := readBit_classicalRun_routeTree_active Nat.one_pos hklt hleaf hctrl_ub
          hdisj y
          (fun t ht0 htlt ↦ by rw [hleaf_eq, hy_grid_i t (by omega), ite_eq_right (by omega)])
          (fun r hr j hj ↦ by rw [hy_ctrl r hr j hj, hp]) q'
        rw [hrun_act]
        have hbase : readBit y (univGridWireW W D i 0) = readBit x i := by
          rw [hy_grid_i 0 (by omega)]; simp [hp]
        by_cases hqW : q' < W
        · have hne1 : q' ≠ univGridWireW W D i 0 + k * 1 := by
            simp only [univGridWireW_eq, univInputLenW_eq]; omega
          have hne2 : ¬∃ t < 2 ^ (p + 2), q' = univGridWireW W D i 0 + t * 1 := by
            rintro ⟨t, _, he⟩; simp only [univGridWireW_eq, univInputLenW_eq] at he; omega
          simp only [hne1, hne2, ↓reduceIte, ih (by omega), hqW]
        · simp only [hqW, ↓reduceIte]
          by_cases hG : isGridWire W D q'
          · simp only [hG, ↓reduceIte]
            have hq_eq := univGridWireW_gridRow_gridCol hG
            have hgr_lt := gridRow_lt hWpos hG
            have hgc_lt := gridCol_lt (D := D) (q := q') hWpos
            by_cases hri : gridRow W D q' = i
            · simp only [hri, Nat.lt_succ_self, hp, ↓reduceIte]
              by_cases hck : gridCol W D q' = k
              · have he1 : q' = univGridWireW W D i 0 + k * 1 := by
                  rw [hleaf_eq, ← hri, ← hck, hq_eq]
                rw [ite_eq_left he1, hbase, hck]; simp
              · have hne1 : q' ≠ univGridWireW W D i 0 + k * 1 := by
                  rw [hleaf_eq, ← hq_eq]; intro he
                  exact hck (univGridWireW_inj hgc_lt (by omega) he).2
                have hex2 : ∃ t < 2 ^ (p + 2), q' = univGridWireW W D i 0 + t * 1 :=
                  ⟨gridCol W D q', by omega, by rw [hleaf_eq, ← hri, hq_eq]⟩
                rw [ite_eq_right hne1, ite_eq_left hex2]
                simp [Ne.symm hck]
            · have hne1 : q' ≠ univGridWireW W D i 0 + k * 1 := by
                rw [hleaf_eq, ← hq_eq]; intro he
                exact hri (univGridWireW_inj hgc_lt (by omega) he).1
              have hne2 : ¬∃ t < 2 ^ (p + 2), q' = univGridWireW W D i 0 + t * 1 := by
                rintro ⟨t, ht, he⟩; rw [hleaf_eq, ← hq_eq] at he
                exact hri (univGridWireW_inj hgc_lt (by omega) he).1
              rw [ite_eq_right hne1, ite_eq_right hne2, ih (by omega), ite_eq_right hqW,
                ite_eq_left hG]
              by_cases hlt : gridRow W D q' < i
              · simp [hlt, show gridRow W D q' < i + 1 by omega]
              · simp only [hlt, show ¬gridRow W D q' < i + 1 by omega, ↓reduceIte]
          · have hne1 : q' ≠ univGridWireW W D i 0 + k * 1 := by
              intro he; rw [hleaf_eq] at he
              exact hG (he ▸ isGridWire_univGridWireW (D := D) hi (by omega))
            have hne2 : ¬∃ t < 2 ^ (p + 2), q' = univGridWireW W D i 0 + t * 1 := by
              rintro ⟨t, ht, he⟩; rw [hleaf_eq] at he
              exact hG (he ▸ isGridWire_univGridWireW (D := D) hi (by omega))
            simp only [hne1, hne2, ih (by omega), hqW, hG, ↓reduceIte]
  rw [hrun, hfold W le_rfl q']
  by_cases hqW : q' < W
  · simp [hqW]
  · simp only [hqW, ↓reduceIte]
    by_cases hG : isGridWire W D q'
    · simp [hG, gridRow_lt hWpos hG]
    · simp [hG]

private lemma classicalRun_univColTree {p W D ℓ : ℕ} (hW : W = 2 ^ p) (hℓ : ℓ < D)
    {layer : List GateCode} (hlayer : WellFormedGateLayer W layer)
    (x x₂ : Fin (univWidthW W D) → Bool)
    (hcolTreeBit : ∀ k < 4 * W, ∀ r < p, ∀ j < 2 ^ r,
      readBit x (univColCtrlW W ℓ k + 1 + (2 ^ r - 1 + j)) =
        match wireOfPort layer k with | none => false | some i => routeBit p i r j)
    (hx₂ : ∀ q', readBit x₂ q' =
      if q' < W then
        (if (portOfWire W layer q').isSome then false else readBit x q')
      else if isGridWire W D q' then
        (if portOfWire W layer (gridRow W D q') = some (gridCol W D q') then
          readBit x (gridRow W D q') else false)
      else readBit x q')
    (q' : ℕ) :
    readBit (GateCode.classicalRun (univColTreeLayers p W D ℓ).flatten x₂) q' =
      if q' < W then
        (if (portOfWire W layer q').isSome then false else readBit x q')
      else if isGridWire W D q' then
        (if gridRow W D q' = 0 then
          (match wireOfPort layer (gridCol W D q') with
           | some i => readBit x i | none => false)
        else false)
      else readBit x q' := by
  have hWpos : 0 < W := by rw [hW]; exact pow_pos (by norm_num) p
  have hcap2 : 2 ^ p ≤ 4 * W := by omega
  have hinp : univInputLenW W D + 1 ≤ univWidthW W D := by simp only [univWidthW_eq]; omega
  let fwdColLayers : List (List GateCode) :=
    (List.range p).flatMap fun r ↦
      (List.range 3).map fun s ↦
        (List.range (4 * W)).flatMap fun k ↦
          (routeTreeLevelFromW (4 * W) p (univGridWireW W D 0 k) (4 * W)
            (univColCtrlW W ℓ k + 1) r).getD s []
  have hcl3 : GateCode.IsClassical (univWidthW W D) (univColTreeLayers p W D ℓ).flatten := by
    rw [hW]
    have hrt := isClassical_univRouteLayers (p := p) hℓ
    simp only [univRouteLayers_eq, List.flatten_append, GateCode.IsClassical.append] at hrt
    exact hrt.1.2
  have hcl_fwd : GateCode.IsClassical (univWidthW W D) fwdColLayers.flatten := by
    intro g hg
    have hg' : g ∈ (univColTreeLayers p W D ℓ).flatten := by
      change g ∈ (fwdColLayers.reverse.map List.reverse).flatten
      rw [flatten_reverse_map_reverse, List.mem_reverse]; exact hg
    exact hcl3 g hg'
  let x₃ : Fin (univWidthW W D) → Bool := fun idx ↦
    if idx.val < W then
      (if (portOfWire W layer idx.val).isSome then false else readBit x idx.val)
    else if isGridWire W D idx.val then
      (if gridRow W D idx.val = 0 then
        (match wireOfPort layer (gridCol W D idx.val) with
         | some i => readBit x i | none => false)
      else false)
    else readBit x idx.val
  have hx₃_read : ∀ q', readBit x₃ q' =
      if q' < W then
        (if (portOfWire W layer q').isSome then false else readBit x q')
      else if isGridWire W D q' then
        (if gridRow W D q' = 0 then
          (match wireOfPort layer (gridCol W D q') with
           | some i => readBit x i | none => false)
        else false)
      else readBit x q' := by
    intro q'
    by_cases hqm : q' < univWidthW W D
    · rw [readBit_of_lt _ hqm]
    · rw [readBit_of_le _ (not_lt.mp hqm)]
      have h1 : ¬q' < W := by simp only [univWidthW_eq, univInputLenW_eq] at hqm; omega
      have h2 : ¬isGridWire W D q' := by
        simp only [isGridWire_iff, univPortWireW_eq, univWidthW_eq] at *; omega
      simp only [h1, h2, ↓reduceIte, readBit_of_le _ (not_lt.mp hqm)]
  have hfwd_eq : GateCode.classicalRun fwdColLayers.flatten x₃ = x₂ := by
    let colBlocks : List (List (List GateCode)) := (List.range (4 * W)).map fun k ↦
      routeTreeLayers p (univGridWireW W D 0 k) (4 * W) (univColCtrlW W ℓ k + 1)
    have htr := ofCodes_transpose_eq_flatMap (m := univWidthW W D) (3 * p) colBlocks
      (fun B hB ↦ by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hB; exact length_routeTreeLayers ..)
      (by
        rw [List.pairwise_map, List.pairwise_iff_getElem]
        intro a b ha hb hab l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
        simp only [List.length_range] at ha hb
        simp only [List.getElem_range, routeTreeLayers_eq] at hl₁ hl₂
        obtain ⟨r₁, hr₁, hl₁'⟩ := List.mem_flatMap.mp hl₁
        obtain ⟨r₂, hr₂, hl₂'⟩ := List.mem_flatMap.mp hl₂
        have hr₁' := List.mem_range.mp hr₁; have hr₂' := List.mem_range.mp hr₂
        obtain ⟨s₁, hs₁, rfl⟩ := List.mem_iff_getElem.mp hl₁'
        obtain ⟨s₂, hs₂, rfl⟩ := List.mem_iff_getElem.mp hl₂'
        rw [← List.getD_eq_getElem _ [] hs₁] at hg₁
        rw [← List.getD_eq_getElem _ [] hs₂] at hg₂
        have h1 := mem_gateCodeWires_routeTreeLevel hr₁' hg₁ hw₁
        have h2 := mem_gateCodeWires_routeTreeLevel hr₂' hg₂ hw₂
        rcases h1 with ⟨t₁, ht₁, rfl⟩ | ⟨c₁, hc₁, rfl⟩ <;>
          rcases h2 with ⟨t₂, ht₂, he⟩ | ⟨c₂, hc₂, he⟩
        · have he' : univGridWireW W D t₁ a = univGridWireW W D t₂ b := by
            simp only [univGridWireW_eq] at *; omega
          exact Nat.ne_of_lt hab (univGridWireW_inj ha hb he').2
        · have hc₂' : c₂ < W - 1 := by omega
          have hc := univColCtrlW_lt_inputLen hℓ hb (off := 1 + c₂) (by omega)
          have hg : univInputLenW W D ≤ univGridWireW W D 0 a + t₁ * (4 * W) := by
            simp only [univGridWireW_eq]; omega
          omega
        · have hc₁' : c₁ < W - 1 := by omega
          have hc := univColCtrlW_lt_inputLen hℓ ha (off := 1 + c₁) (by omega)
          have hg : univInputLenW W D ≤ univGridWireW W D 0 b + t₂ * (4 * W) := by
            simp only [univGridWireW_eq]; omega
          omega
        · have hc₁' : c₁ < W - 1 := by omega
          have hc₂' : c₂ < W - 1 := by omega
          exact univColCtrlW_disj (W := W) (ℓ := ℓ) (off₁ := 1 + c₁) (off₂ := 1 + c₂)
            (Nat.ne_of_lt hab) (by omega) (by omega) (by omega))
    have hlhs : ((List.range (3 * p)).map fun t ↦
          colBlocks.flatMap fun B ↦ B.getD t []).flatten = fwdColLayers.flatten := by
      congr 1
      dsimp only [fwdColLayers]
      rw [flatMap_range_map_three]
      refine List.map_congr_left fun t ht ↦ ?_
      have ht' := List.mem_range.mp ht
      simp only [colBlocks, List.flatMap_map]
      refine List.flatMap_congr fun k _ ↦ ?_
      rw [getD_routeTreeLayers ht', routeTreeLevelFromW_eq hcap2 (by omega)]
    rw [hlhs, List.flatMap_map] at htr
    have hcl_seq : GateCode.IsClassical (univWidthW W D)
        ((List.range (4 * W)).flatMap fun k ↦
          (routeTreeLayers p (univGridWireW W D 0 k) (4 * W) (univColCtrlW W ℓ k + 1)).flatten) :=
      GateCode.IsClassical.flatMap fun k hk ↦ by
        have hk' := List.mem_range.mp hk
        have hcc := univColCtrlW_lt_inputLen hℓ hk' (off := W - 1) (by omega)
        exact isClassical_routeTreeLayers (by omega)
          (by rw [← hW]; simp only [univGridWireW_eq, univWidthW_eq]; nlinarith)
          (by rw [← hW]; omega)
          (fun t ht c hc ↦ by
            have hc' : c < W - 1 := by omega
            have h1 := univColCtrlW_lt_inputLen hℓ hk' (off := 1 + c) (by omega)
            have h2 : univInputLenW W D ≤ univGridWireW W D 0 k + t * (4 * W) := by
              simp only [univGridWireW_eq]; omega
            omega)
    have hrun : GateCode.classicalRun fwdColLayers.flatten x₃ =
        (List.range (4 * W)).foldl (fun y k ↦
        GateCode.classicalRun
          (routeTreeLayers p (univGridWireW W D 0 k) (4 * W) (univColCtrlW W ℓ k + 1)).flatten
          y) x₃ := by
      rw [← GateCode.classicalRun_flatMap]
      exact classicalRun_eq_of_matrix_eq hcl_fwd hcl_seq htr x₃
    have hfold : ∀ n ≤ 4 * W, ∀ q',
        readBit ((List.range n).foldl (fun y k ↦
          GateCode.classicalRun
            (routeTreeLayers p (univGridWireW W D 0 k) (4 * W) (univColCtrlW W ℓ k + 1)).flatten
            y) x₃) q' =
        if q' < W then
          (if (portOfWire W layer q').isSome then false else readBit x q')
        else if isGridWire W D q' then
          (if gridCol W D q' < n then
            (if wireOfPort layer (gridCol W D q') = some (gridRow W D q') then
              readBit x (gridRow W D q') else false)
          else if gridRow W D q' = 0 then
            (match wireOfPort layer (gridCol W D q') with
             | some i => readBit x i | none => false)
          else false)
        else readBit x q' := by
      intro n hn
      induction n with
      | zero => intro q'; simp [hx₃_read]
      | succ k ih =>
        intro q'
        have hk : k < 4 * W := by omega
        have hcc := univColCtrlW_lt_inputLen hℓ hk (off := W - 1) (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set y := (List.range k).foldl (fun y k' ↦
          GateCode.classicalRun
            (routeTreeLayers p (univGridWireW W D 0 k') (4 * W) (univColCtrlW W ℓ k' + 1)).flatten
            y) x₃
        have hleaf : univGridWireW W D 0 k + 2 ^ p * (4 * W) ≤ univWidthW W D := by
          rw [← hW]; simp only [univGridWireW_eq, univWidthW_eq]; nlinarith
        have hctrl_ub : univColCtrlW W ℓ k + 1 + 2 ^ p ≤ univWidthW W D := by
          rw [← hW]; omega
        have hdisj : ∀ t < 2 ^ p, ∀ c < 2 ^ p - 1,
            univGridWireW W D 0 k + t * (4 * W) ≠ univColCtrlW W ℓ k + 1 + c := fun t ht c hc ↦ by
          have hc' : c < W - 1 := by omega
          have h1 := univColCtrlW_lt_inputLen hℓ hk (off := 1 + c) (by omega)
          have h2 : univInputLenW W D ≤ univGridWireW W D 0 k + t * (4 * W) := by
            simp only [univGridWireW_eq]; omega
          omega
        have hleaf_eq : ∀ t, univGridWireW W D 0 k + t * (4 * W) = univGridWireW W D t k := by
          intro t; simp only [univGridWireW_eq]; omega
        have hy_ctrl : ∀ r < p, ∀ j < 2 ^ r,
            readBit y (univColCtrlW W ℓ k + 1 + (2 ^ r - 1 + j)) =
              match wireOfPort layer k with | none => false | some i => routeBit p i r j := by
          intro r hr j hj
          have hjlt : 1 + (2 ^ r - 1 + j) < W := by
            have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
            have h2 : 2 ^ (r + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [pow_succ, mul_two] at h2; omega
          have hlt_in := univColCtrlW_lt_inputLen hℓ hk hjlt
          rw [ih (by omega)]
          have h1 : ¬univColCtrlW W ℓ k + 1 + (2 ^ r - 1 + j) < W := by
            simp only [univColCtrlW_eq, univLayerCtrlW_eq]; omega
          have h2 : ¬isGridWire W D (univColCtrlW W ℓ k + 1 + (2 ^ r - 1 + j)) := by
            simp only [isGridWire_iff]; omega
          simp only [h1, h2, ↓reduceIte]
          exact hcolTreeBit k hk r hr j hj
        have hy_grid_k : ∀ i < W, readBit y (univGridWireW W D i k) =
            if i = 0 then
              (match wireOfPort layer k with | some i₀ => readBit x i₀ | none => false)
            else false := by
          intro i hi
          rw [ih (by omega)]
          have h1 : ¬univGridWireW W D i k < W := by
            simp only [univGridWireW_eq, univInputLenW_eq]; omega
          have his := isGridWire_univGridWireW (D := D) hi hk
          have hr := gridRow_univGridWireW (W := W) (D := D) (i := i) hk
          have hc := gridCol_univGridWireW (W := W) (D := D) (i := i) hk
          simp only [h1, his, hr, hc, Nat.lt_irrefl, ↓reduceIte]
        cases hw : wireOfPort layer k with
        | none =>
          have hrun_id := classicalRun_routeTree_inactive (by omega) hleaf hctrl_ub hdisj y
            (fun r hr j hj ↦ by rw [hy_ctrl r hr j hj, hw])
          rw [hrun_id, ih (by omega)]
          by_cases hqW : q' < W
          · simp [hqW]
          · simp only [hqW, ↓reduceIte]
            by_cases hG : isGridWire W D q'
            · simp only [hG, ↓reduceIte]
              by_cases hck : gridCol W D q' = k
              · simp [hck, hw]
              · by_cases hlt : gridCol W D q' < k
                · simp [hlt, show gridCol W D q' < k + 1 by omega]
                · simp [hlt, show ¬gridCol W D q' < k + 1 by omega]
            · simp [hG]
        | some i =>
          have hiltW : i < W := (wireOfPort_lt_of_eq_some hlayer hw).2
          have hilt : i < 2 ^ p := by omega
          have hrun_act := readBit_classicalRun_routeTree_active (by omega) hilt hleaf hctrl_ub
            hdisj y
            (fun t ht0 htlt ↦ by rw [hleaf_eq, hy_grid_k t (by omega), ite_eq_right (by omega)])
            (fun r hr j hj ↦ by rw [hy_ctrl r hr j hj, hw]) q'
          rw [hrun_act]
          have hbase : readBit y (univGridWireW W D 0 k) = readBit x i := by
            rw [hy_grid_k 0 hWpos]; simp [hw]
          by_cases hqW : q' < W
          · have hne1 : q' ≠ univGridWireW W D 0 k + i * (4 * W) := by
              simp only [univGridWireW_eq, univInputLenW_eq]; omega
            have hne2 : ¬∃ t < 2 ^ p, q' = univGridWireW W D 0 k + t * (4 * W) := by
              rintro ⟨t, _, he⟩; simp only [univGridWireW_eq, univInputLenW_eq] at he; omega
            simp only [hne1, hne2, ↓reduceIte, ih (by omega), hqW]
          · simp only [hqW, ↓reduceIte]
            by_cases hG : isGridWire W D q'
            · simp only [hG, ↓reduceIte]
              have hq_eq := univGridWireW_gridRow_gridCol hG
              have hgr_lt := gridRow_lt hWpos hG
              have hgc_lt := gridCol_lt (D := D) (q := q') hWpos
              by_cases hck : gridCol W D q' = k
              · simp only [hck, Nat.lt_succ_self, hw, ↓reduceIte]
                by_cases hri : gridRow W D q' = i
                · have he1 : q' = univGridWireW W D 0 k + i * (4 * W) := by
                    rw [hleaf_eq, ← hri, ← hck, hq_eq]
                  rw [ite_eq_left he1, hbase, hri]; simp
                · have hne1 : q' ≠ univGridWireW W D 0 k + i * (4 * W) := by
                    rw [hleaf_eq, ← hq_eq]; intro he
                    exact hri (univGridWireW_inj hgc_lt hk he).1
                  have hex2 : ∃ t < 2 ^ p, q' = univGridWireW W D 0 k + t * (4 * W) :=
                    ⟨gridRow W D q', by omega, by rw [hleaf_eq, ← hck, hq_eq]⟩
                  simp [hne1, hex2, Ne.symm hri]
              · have hne1 : q' ≠ univGridWireW W D 0 k + i * (4 * W) := by
                  rw [hleaf_eq, ← hq_eq]; intro he
                  exact hck (univGridWireW_inj hgc_lt hk he).2
                have hne2 : ¬∃ t < 2 ^ p, q' = univGridWireW W D 0 k + t * (4 * W) := by
                  rintro ⟨t, ht, he⟩; rw [hleaf_eq, ← hq_eq] at he
                  exact hck (univGridWireW_inj hgc_lt hk he).2
                rw [ite_eq_right hne1, ite_eq_right hne2, ih (by omega), ite_eq_right hqW,
                  ite_eq_left hG]
                by_cases hlt : gridCol W D q' < k
                · simp [hlt, show gridCol W D q' < k + 1 by omega]
                · simp only [hlt, show ¬gridCol W D q' < k + 1 by omega, ↓reduceIte]
            · have hne1 : q' ≠ univGridWireW W D 0 k + i * (4 * W) := by
                intro he; rw [hleaf_eq] at he
                exact hG (he ▸ isGridWire_univGridWireW (D := D) hiltW hk)
              have hne2 : ¬∃ t < 2 ^ p, q' = univGridWireW W D 0 k + t * (4 * W) := by
                rintro ⟨t, ht, he⟩; rw [hleaf_eq] at he
                exact hG (he ▸ isGridWire_univGridWireW (D := D) (by omega) hk)
              simp only [hne1, hne2, ih (by omega), hqW, hG, ↓reduceIte]
    refine funext_readBit fun q' ↦ ?_
    rw [hrun, hfold (4 * W) le_rfl q', hx₂ q']
    by_cases hqW : q' < W
    · simp [hqW]
    · simp only [hqW, ↓reduceIte]
      by_cases hG : isGridWire W D q'
      · simp only [hG, gridCol_lt hWpos, ↓reduceIte]
        have hiff : (wireOfPort layer (gridCol W D q') = some (gridRow W D q')) ↔
            (portOfWire W layer (gridRow W D q') = some (gridCol W D q')) :=
          (portOfWire_eq_some_iff hlayer).symm
        simp [hiff]
      · simp [hG]
  have hx₃_eq : GateCode.classicalRun (univColTreeLayers p W D ℓ).flatten x₂ = x₃ := by
    change GateCode.classicalRun (fwdColLayers.reverse.map List.reverse).flatten x₂ = x₃
    rw [flatten_reverse_map_reverse, classicalRun_reverse_eq_classicalUnrun, ← hfwd_eq,
      GateCode.classicalUnrun_classicalRun hcl_fwd]
  rw [hx₃_eq, hx₃_read]

private lemma classicalRun_univColActive {p W D ℓ : ℕ} (hW : W = 2 ^ p) (hℓ : ℓ < D)
    (layer : List GateCode) (x x₃ : Fin (univWidthW W D) → Bool)
    (hcolActBit : ∀ k < 4 * W,
      readBit x (univColCtrlW W ℓ k) = (wireOfPort layer k).isSome)
    (hgrid : ∀ i < W, ∀ k < 4 * W, readBit x (univGridWireW W D i k) = false)
    (hport : ∀ k < 4 * W, readBit x (univPortWireW W D k) = false)
    (hx₃ : ∀ q', readBit x₃ q' =
      if q' < W then
        (if (portOfWire W layer q').isSome then false else readBit x q')
      else if isGridWire W D q' then
        (if gridRow W D q' = 0 then
          (match wireOfPort layer (gridCol W D q') with
           | some i => readBit x i | none => false)
        else false)
      else readBit x q')
    (q' : ℕ) :
    readBit (GateCode.classicalRun (univColActiveLayers W D ℓ).flatten x₃) q' =
      if q' < W then
        (if (portOfWire W layer q').isSome then false else readBit x q')
      else if univPortWireW W D 0 ≤ q' ∧ q' < univPortWireW W D (4 * W) then
        match wireOfPort layer (q' - univPortWireW W D 0) with
        | some i => readBit x i
        | none => false
      else readBit x q' := by
  have hWpos : 0 < W := by rw [hW]; exact pow_pos (by norm_num) p
  have hinp : univInputLenW W D + 1 ≤ univWidthW W D := by simp only [univWidthW_eq]; omega
  have hcl4 : GateCode.IsClassical (univWidthW W D) (univColActiveLayers W D ℓ).flatten := by
    rw [hW]
    have hrt := isClassical_univRouteLayers (p := p) hℓ
    simp only [univRouteLayers_eq, List.flatten_append, GateCode.IsClassical.append] at hrt
    exact hrt.2
  have htr := ofCodes_transpose_eq_flatMap (m := univWidthW W D) 3
    ((List.range (4 * W)).map fun k ↦
      cswapLayers (univColCtrlW W ℓ k) (univPortWireW W D k) (univGridWireW W D 0 k))
    (fun B hB ↦ by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hB; simp [cswapLayers_eq])
    (by
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro a b ha hb hab l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
      simp only [List.length_range] at ha hb
      simp only [List.getElem_range] at hl₁ hl₂
      obtain ⟨s₁, hs₁, rfl⟩ := List.mem_iff_getElem.mp hl₁
      obtain ⟨s₂, hs₂, rfl⟩ := List.mem_iff_getElem.mp hl₂
      rw [← List.getD_eq_getElem _ [] hs₁] at hg₁
      rw [← List.getD_eq_getElem _ [] hs₂] at hg₂
      have h1 := mem_gateCodeWires_cswap_getD hg₁ hw₁
      have h2 := mem_gateCodeWires_cswap_getD hg₂ hw₂
      have hc1 := univColCtrlW_lt_inputLen hℓ ha (off := 0) (by omega)
      have hc2 := univColCtrlW_lt_inputLen hℓ hb (off := 0) (by omega)
      have hg1p := univGridWireW_lt_port (D := D) hWpos ha
      have hg2p := univGridWireW_lt_port (D := D) hWpos hb
      have hg1_ge : univInputLenW W D ≤ univGridWireW W D 0 a := by
        simp only [univGridWireW_eq]; omega
      have hg2_ge : univInputLenW W D ≤ univGridWireW W D 0 b := by
        simp only [univGridWireW_eq]; omega
      have hp1_ge : univPortWireW W D 0 ≤ univPortWireW W D a := by
        simp only [univPortWireW_eq]; omega
      have hp2_ge : univPortWireW W D 0 ≤ univPortWireW W D b := by
        simp only [univPortWireW_eq]; omega
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
      · exact univColCtrlW_disj (W := W) (ℓ := ℓ) (off₁ := 0) (off₂ := 0) (Nat.ne_of_lt hab)
          (by omega) (by omega) (by simpa using h)
      · omega
      · omega
      · omega
      · simp only [univPortWireW_eq] at h; omega
      · omega
      · omega
      · omega
      · simp only [univGridWireW_eq] at h; omega)
  have hlhs : ((List.range 3).map fun s ↦
        ((List.range (4 * W)).map fun k ↦
          cswapLayers (univColCtrlW W ℓ k) (univPortWireW W D k)
            (univGridWireW W D 0 k)).flatMap fun B ↦ B.getD s []).flatten =
      (univColActiveLayers W D ℓ).flatten := by
    simp [univColActiveLayers_eq, List.flatMap_map]
  rw [hlhs, List.flatMap_map] at htr
  have hcl_seq : GateCode.IsClassical (univWidthW W D)
      ((List.range (4 * W)).flatMap fun k ↦
        (cswapLayers (univColCtrlW W ℓ k) (univPortWireW W D k)
          (univGridWireW W D 0 k)).flatten) :=
    GateCode.IsClassical.flatMap fun k hk ↦ by
      have hk' := List.mem_range.mp hk
      have hcc := univColCtrlW_lt_inputLen hℓ hk' (off := 0) (by omega)
      have hgp := univGridWireW_lt_port (D := D) hWpos hk'
      have hpw := univPortWireW_lt_width (D := D) hk'
      have hgw := univGridWireW_lt_width (D := D) hWpos hk'
      have hg_ge : univInputLenW W D ≤ univGridWireW W D 0 k := by
        simp only [univGridWireW_eq]; omega
      have hp_ge : univPortWireW W D 0 ≤ univPortWireW W D k := by
        simp only [univPortWireW_eq]; omega
      exact isClassical_cswapLayers (by omega) hpw hgw (by omega) (by omega) (by omega)
  have hrun : GateCode.classicalRun (univColActiveLayers W D ℓ).flatten x₃ =
      (List.range (4 * W)).foldl (fun y k ↦
        GateCode.classicalRun (cswapLayers (univColCtrlW W ℓ k) (univPortWireW W D k)
          (univGridWireW W D 0 k)).flatten y) x₃ := by
    rw [← GateCode.classicalRun_flatMap]
    exact classicalRun_eq_of_matrix_eq hcl4 hcl_seq htr x₃
  have hfold : ∀ n ≤ 4 * W, ∀ q',
      readBit ((List.range n).foldl (fun y k ↦
        GateCode.classicalRun (cswapLayers (univColCtrlW W ℓ k) (univPortWireW W D k)
          (univGridWireW W D 0 k)).flatten y) x₃) q' =
      if q' < W then
        (if (portOfWire W layer q').isSome then false else readBit x q')
      else if univPortWireW W D 0 ≤ q' ∧ q' < univPortWireW W D n then
        (match wireOfPort layer (q' - univPortWireW W D 0) with
         | some i => readBit x i | none => false)
      else if isGridWire W D q' ∧ gridRow W D q' = 0 ∧ n ≤ gridCol W D q' then
        (match wireOfPort layer (gridCol W D q') with
         | some i => readBit x i | none => false)
      else readBit x q' := by
    intro n hn
    induction n with
    | zero =>
      intro q'
      simp only [List.range_zero, List.foldl_nil, hx₃]
      by_cases hqW : q' < W
      · simp [hqW]
      · simp only [hqW, ↓reduceIte]
        have hnoP : ¬(univPortWireW W D 0 ≤ q' ∧ q' < univPortWireW W D 0) := by omega
        simp only [hnoP, Nat.zero_le, and_true, ↓reduceIte]
        by_cases hG : isGridWire W D q'
        · by_cases hR : gridRow W D q' = 0
          · simp [hG, hR]
          · simp only [hG, hR, and_false, ↓reduceIte]
            have heq := univGridWireW_gridRow_gridCol hG
            rw [← heq, hgrid _ (gridRow_lt hWpos hG) _ (gridCol_lt hWpos)]
        · simp [hG]
    | succ k ih =>
      intro q'
      have hk : k < 4 * W := by omega
      have hcc := univColCtrlW_lt_inputLen hℓ hk (off := 0) (by omega)
      have hgp := univGridWireW_lt_port (D := D) hWpos hk
      have hpw := univPortWireW_lt_width (D := D) hk
      have hgw := univGridWireW_lt_width (D := D) hWpos hk
      have hg_ge : univInputLenW W D ≤ univGridWireW W D 0 k := by
        simp only [univGridWireW_eq]; omega
      have hp_ge : univPortWireW W D 0 ≤ univPortWireW W D k := by
        simp only [univPortWireW_eq]; omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set y := (List.range k).foldl (fun y k' ↦
        GateCode.classicalRun (cswapLayers (univColCtrlW W ℓ k') (univPortWireW W D k')
          (univGridWireW W D 0 k')).flatten y) x₃
      rw [readBit_classicalRun_cswap (by omega) hpw hgw (by omega) (by omega) (by omega)]
      have hyc : readBit y (univColCtrlW W ℓ k) = (wireOfPort layer k).isSome := by
        rw [ih (by omega)]
        have h1 : ¬univColCtrlW W ℓ k < W := by
          simp only [univColCtrlW_eq, univLayerCtrlW_eq]; omega
        have h2 : ¬(univPortWireW W D 0 ≤ univColCtrlW W ℓ k ∧
            univColCtrlW W ℓ k < univPortWireW W D k) := by
          have : univInputLenW W D ≤ univPortWireW W D 0 := by simp only [univPortWireW_eq]; omega
          omega
        have h3 : ¬isGridWire W D (univColCtrlW W ℓ k) := by simp only [isGridWire_iff]; omega
        simp only [h1, h2, h3, false_and, ↓reduceIte]
        exact hcolActBit k hk
      have hyp : readBit y (univPortWireW W D k) = false := by
        rw [ih (by omega)]
        have h1 : ¬univPortWireW W D k < W := by
          simp only [univPortWireW_eq, univInputLenW_eq]; omega
        have h2 : ¬(univPortWireW W D 0 ≤ univPortWireW W D k ∧
            univPortWireW W D k < univPortWireW W D k) := by omega
        have h3 : ¬isGridWire W D (univPortWireW W D k) := by simp only [isGridWire_iff]; omega
        simp only [h1, h2, h3, false_and, ↓reduceIte]
        exact hport k hk
      have hyg : readBit y (univGridWireW W D 0 k) =
          match wireOfPort layer k with | some i => readBit x i | none => false := by
        rw [ih (by omega)]
        have h1 : ¬univGridWireW W D 0 k < W := by
          simp only [univGridWireW_eq, univInputLenW_eq]; omega
        have h2 : ¬(univPortWireW W D 0 ≤ univGridWireW W D 0 k ∧
            univGridWireW W D 0 k < univPortWireW W D k) := by omega
        have his := isGridWire_univGridWireW (D := D) hWpos hk
        have hr := gridRow_univGridWireW (W := W) (D := D) (i := 0) hk
        have hc := gridCol_univGridWireW (W := W) (D := D) (i := 0) hk
        simp only [h1, h2, his, hr, hc, le_rfl, and_self, ↓reduceIte]
      rw [hyc, hyp, hyg]
      by_cases hqp : q' = univPortWireW W D k
      · subst hqp
        have h1 : ¬univPortWireW W D k < W := by
          simp only [univPortWireW_eq, univInputLenW_eq]; omega
        have h2 : univPortWireW W D 0 ≤ univPortWireW W D k ∧
            univPortWireW W D k < univPortWireW W D (k + 1) := by
              simp only [univPortWireW_eq]; omega
        have hsub : univPortWireW W D k - univPortWireW W D 0 = k := by
          simp only [univPortWireW_eq]; omega
        simp only [h1, h2, hsub, ↓reduceIte]
        cases hw : wireOfPort layer k <;> simp [hyp]
      · by_cases hqg : q' = univGridWireW W D 0 k
        · subst hqg
          have h1 : ¬univGridWireW W D 0 k < W := by
            simp only [univGridWireW_eq, univInputLenW_eq]; omega
          have h2 : ¬(univPortWireW W D 0 ≤ univGridWireW W D 0 k ∧
              univGridWireW W D 0 k < univPortWireW W D (k + 1)) := by omega
          have hc := gridCol_univGridWireW (W := W) (D := D) (i := 0) hk
          have h3 : ¬k + 1 ≤ gridCol W D (univGridWireW W D 0 k) := by omega
          simp only [hqp, h1, h2, h3, and_false, ↓reduceIte, hgrid 0 hWpos k hk]
          cases hw : wireOfPort layer k <;> simp [hyg, hw]
        · have hno : (if (wireOfPort layer k).isSome = true then
              if q' = univPortWireW W D k then
                match wireOfPort layer k with | some i => readBit x i | none => false
              else if q' = univGridWireW W D 0 k then false else readBit y q'
              else readBit y q') = readBit y q' := by
            cases (wireOfPort layer k).isSome <;> simp [hqp, hqg]
          rw [hno, ih (by omega)]
          have hne_g0k : ¬(isGridWire W D q' ∧ gridRow W D q' = 0 ∧ gridCol W D q' = k) := by
            rintro ⟨hgq, hr, hc⟩
            have := univGridWireW_gridRow_gridCol hgq
            rw [hr, hc] at this; exact hqg this.symm
          by_cases hqW : q' < W
          · simp [hqW]
          · simp only [hqW, ↓reduceIte]
            by_cases hP : univPortWireW W D 0 ≤ q' ∧ q' < univPortWireW W D k
            · simp [hP.1, hP.2,
                show q' < univPortWireW W D (k + 1) by simp only [univPortWireW_eq] at *; omega]
            · have hP' : ¬(univPortWireW W D 0 ≤ q' ∧ q' < univPortWireW W D (k + 1)) := by
                intro h; exact hP ⟨h.1, by simp only [univPortWireW_eq] at *; omega⟩
              simp only [hP, hP', ↓reduceIte]
              by_cases hG : isGridWire W D q' ∧ gridRow W D q' = 0 ∧ k ≤ gridCol W D q'
              · have hne_ck : gridCol W D q' ≠ k := fun h ↦ hne_g0k ⟨hG.1, hG.2.1, h⟩
                simp [hG.1, hG.2.1, hG.2.2, show k + 1 ≤ gridCol W D q' by omega]
              · have hG' : ¬(isGridWire W D q' ∧ gridRow W D q' = 0 ∧
                    k + 1 ≤ gridCol W D q') := by
                  rintro ⟨a, b, c⟩; exact hG ⟨a, b, by omega⟩
                simp only [hG, hG', ↓reduceIte]
  rw [hrun, hfold (4 * W) le_rfl q']
  by_cases hqW : q' < W
  · simp [hqW]
  · simp only [hqW, ↓reduceIte]
    by_cases hP : univPortWireW W D 0 ≤ q' ∧ q' < univPortWireW W D (4 * W)
    · simp [hP]
    · have hnoG : ¬(isGridWire W D q' ∧ gridRow W D q' = 0 ∧ 4 * W ≤ gridCol W D q') := by
        rintro ⟨_, _, hge⟩; have := gridCol_lt (D := D) (q := q') hWpos; omega
      simp [hP, hnoG]

/-- Exact classical wire-permutation semantics of `univRouteLayers`. -/
lemma classicalRun_univRouteLayers {p D ℓ : ℕ} (hℓ : ℓ < D)
    {C : LayeredCircuit} (x₀ : List Bool)
    (hlayer : WellFormedGateLayer (2 ^ p) (C.layers.getD ℓ []))
    (x : Fin (univWidthW (2 ^ p) D) → Bool)
    (hctrl : ∀ c, 2 ^ p ≤ c → c < univInputLenW (2 ^ p) D →
      readBit x c = (encodeGridCircuitFromW p (2 ^ p) D C x₀).getD c false)
    (hgrid : ∀ i < 2 ^ p, ∀ k < 4 * 2 ^ p, readBit x (univGridWireW (2 ^ p) D i k) = false)
    (hport : ∀ k < 4 * 2 ^ p, readBit x (univPortWireW (2 ^ p) D k) = false)
    (q : ℕ) :
    let W := 2 ^ p
    let layer := C.layers.getD ℓ []
    readBit (GateCode.classicalRun (univRouteLayers p W D ℓ).flatten x) q =
      if q < W then
        (if (portOfWire W layer q).isSome then false else readBit x q)
      else if univPortWireW W D 0 ≤ q ∧ q < univPortWireW W D (4 * W) then
        match wireOfPort layer (q - univPortWireW W D 0) with
        | some i => readBit x i
        | none => false
      else readBit x q := by
  let W := 2 ^ p
  let layer := C.layers.getD ℓ []
  have hWpos : 0 < W := pow_pos (by norm_num) p
  have h4W : 2 ^ (p + 2) = 4 * W := by simp [W, pow_add]; ring
  have hrowActBit : ∀ i < W, readBit x (univRowCtrlW W ℓ i) = (portOfWire W layer i).isSome := by
    intro i hi
    have hlt := univRowCtrlW_lt_inputLen hℓ hi (off := 0) (by omega)
    rw [hctrl (univRowCtrlW W ℓ i)
      (by dsimp only [W]; simp only [univRowCtrlW_eq, univLayerCtrlW_eq]; omega)
      (by dsimp only [W] at hlt ⊢; omega)]
    exact getD_encodeGridCircuitFromW_rowActive C x₀ hℓ hi
  have hrowTreeBit : ∀ i < W, ∀ r < p + 2, ∀ j < 2 ^ r,
      readBit x (univRowCtrlW W ℓ i + 1 + (2 ^ r - 1 + j)) =
        match portOfWire W layer i with | none => false | some k => routeBit (p + 2) k r j := by
    intro i hi r hr j hj
    have hjlt : 1 + (2 ^ r - 1 + j) < 4 * W := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (r + 1) ≤ 2 ^ (p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ, mul_two] at h2; omega
    have hlt := univRowCtrlW_lt_inputLen hℓ hi hjlt
    rw [hctrl (univRowCtrlW W ℓ i + 1 + (2 ^ r - 1 + j))
      (by dsimp only [W]; simp only [univRowCtrlW_eq, univLayerCtrlW_eq]; omega)
      (by dsimp only [W] at hlt ⊢; omega)]
    exact getD_encodeGridCircuitFromW_rowTree C x₀ hℓ hi hr hj
  have hcolActBit : ∀ k < 4 * W,
      readBit x (univColCtrlW W ℓ k) = (wireOfPort layer k).isSome := by
    intro k hk
    have hlt := univColCtrlW_lt_inputLen hℓ hk (off := 0) (by omega)
    rw [hctrl (univColCtrlW W ℓ k)
      (by dsimp only [W]; simp only [univColCtrlW_eq, univLayerCtrlW_eq]; omega)
      (by dsimp only [W] at hlt ⊢; omega)]
    exact getD_encodeGridCircuitFromW_colActive C x₀ hℓ hk
  have hcolTreeBit : ∀ k < 4 * W, ∀ r < p, ∀ j < 2 ^ r,
      readBit x (univColCtrlW W ℓ k + 1 + (2 ^ r - 1 + j)) =
        match wireOfPort layer k with | none => false | some i => routeBit p i r j := by
    intro k hk r hr j hj
    have hjlt : 1 + (2 ^ r - 1 + j) < W := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (r + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ, mul_two] at h2; change 1 + (2 ^ r - 1 + j) < 2 ^ p; omega
    have hlt := univColCtrlW_lt_inputLen hℓ hk hjlt
    rw [hctrl (univColCtrlW W ℓ k + 1 + (2 ^ r - 1 + j))
      (by dsimp only [W]; simp only [univColCtrlW_eq, univLayerCtrlW_eq]; omega)
      (by dsimp only [W] at hlt ⊢; omega)]
    exact getD_encodeGridCircuitFromW_colTree C x₀ hℓ hk hr hj
  have hx₁ := classicalRun_univRowActive (rfl : W = 2 ^ p) hℓ layer x hrowActBit
    (fun i hi ↦ hgrid i hi 0 (by omega))
  have hx₂ := classicalRun_univRowTree (rfl : W = 2 ^ p) hℓ hlayer x _ hrowTreeBit hgrid hx₁
  have hx₃ := classicalRun_univColTree (rfl : W = 2 ^ p) hℓ hlayer x _ hcolTreeBit hx₂
  have hx₄ := classicalRun_univColActive (rfl : W = 2 ^ p) hℓ layer x _ hcolActBit hgrid hport hx₃ q
  dsimp only at hx₄ ⊢
  simp only [univRouteLayers_eq, List.flatten_append, GateCode.classicalRun_append]
  exact hx₄

end Papers.arxiv_2608_19158
