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

public import Papers.arxiv_2608_19158.UniversalSimRouting

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Data.List.GetD

/-!
# Exact Soundness of the Universal Layered Quantum Simulator

This module proves register-width padding invariance (`acceptProb_of_width_le`) and exact
acceptance-probability soundness of `universalLayeredSimFromW` (`acceptProb_universalLayeredSim`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Papers.arxiv_2608_19158.wellFormedGateLayer_mono`,
  `Papers.arxiv_2608_19158.acceptProb_of_width_le`.
* `Papers.arxiv_2608_19158.acceptProb_universalLayeredSim`.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Register-Width Padding Invariance -/

lemma wellFormedGateLayer_mono {W₁ W₂ : ℕ} (hW : W₁ ≤ W₂) {layer : List GateCode}
    (h : WellFormedGateLayer W₁ layer) : WellFormedGateLayer W₂ layer := by
  rw [wellFormedGateLayer_iff] at h ⊢
  refine ⟨fun g hg ↦ ?_, h.2⟩
  have hgw := h.1 g hg
  rcases g with ⟨_ | _, t, cs⟩
  · exact ⟨hgw.1, hgw.2.1, fun w hw ↦ lt_of_lt_of_le (hgw.2.2 w hw) hW⟩
  · exact ⟨lt_of_lt_of_le hgw.1 hW, hgw.2⟩

/-- Running a well-formed `LayeredCircuit` on a wider register `W ≥ C.width` preserves its
acceptance probability identically. -/
lemma acceptProb_of_width_le {W : ℕ} {C : LayeredCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) (hW : C.width ≤ W) :
    Cslib.Quantum.acceptProb W C.layers.flatten x = C.acceptProb x := by
  have hwf := (LayeredCircuit.wellFormed_iff _ _).mp hC
  have hWpos : 0 < W := lt_of_lt_of_le hwf.2.1 hW
  have hgs : ∀ g ∈ C.layers.flatten, g.WellFormed C.width := by
    simpa only [LayeredCircuit.toCodes_eq] using LayeredCircuit.wellFormed_toCodes hC
  let e : Fin C.width ↪ Fin W := blockEmb 0 (by omega)
  have hmap : Circuit.ofCodes W C.layers.flatten =
      (Circuit.ofCodes C.width C.layers.flatten).mapWires e := by
    have hshift := Circuit.ofCodes_map_shift (o := 0) (m := C.width) (N := W) (by omega) hgs
    rw [List.map_congr_left (fun g _ ↦ GateCode.shift_zero g), List.map_id'] at hshift
    exact hshift
  have hinp : inputState W x ∘ e = inputState C.width x := by
    funext i
    simp [inputState, e, blockEmb]
  rw [LayeredCircuit.acceptProb_eq, Cslib.Quantum.acceptProb, Cslib.Quantum.acceptProb,
    measureProb, measureProb]
  simp only [Circuit.run, hmap, Circuit.eval_ket_apply, Circuit.matrix_mapWires, hinp]
  have hfilt : Finset.filter (fun y : Fin W → Bool ↦ y ∈ accepting W) Finset.univ =
      accepting W := by
    ext y; simp
  have hrewrite :
      ∑ y ∈ accepting W,
        ‖if AgreeOff e y (inputState W x) then
          (Circuit.matrix (Circuit.ofCodes C.width C.layers.flatten) : Matrix _ _ ℂ)
            (y ∘ e) (inputState C.width x)
        else 0‖ ^ 2 =
      ∑ y : Fin W → Bool,
        if AgreeOff e y (inputState W x) then
          (if y ∈ accepting W then
            ‖(Circuit.matrix (Circuit.ofCodes C.width C.layers.flatten) : Matrix _ _ ℂ)
              (y ∘ e) (inputState C.width x)‖ ^ 2
          else 0)
        else 0 := by
    conv_lhs => rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hA : AgreeOff e y (inputState W x) <;> by_cases hy : y ∈ accepting W <;> simp [hA, hy]
  rw [hrewrite, sum_agreeOff e (inputState W x)]
  have hfiltC : Finset.filter (fun z : Fin C.width → Bool ↦ z ∈ accepting C.width) Finset.univ =
      accepting C.width := by
    ext z; simp
  conv_rhs => rw [← hfiltC, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hmem : glue e z (inputState W x) ∈ accepting W ↔ z ∈ accepting C.width := by
    rw [mem_accepting hWpos, mem_accepting hwf.2.1]
    have h0 : (⟨0, hWpos⟩ : Fin W) = e ⟨0, hwf.2.1⟩ := by ext; simp [e, blockEmb]
    rw [h0, glue_apply_emb]
  simp only [hmem, glue_comp]

/-! ### Part 2: Exact Macro-Layer State Invariant & Execution Soundness -/

private lemma univHAncWireW_lt_width {W D ℓ g : ℕ} (hℓ : ℓ < D) (hg : g < W) :
    univHAncWireW W D ℓ g < univWidthW W D := by
  simp only [univHAncWireW_eq, univWidthW_eq]
  have h1 : (ℓ + 1) * W ≤ D * W := Nat.mul_le_mul_right W hℓ
  nlinarith

private lemma classicalUnrun_reverse_eq_classicalRun {m : ℕ} (gs : List GateCode)
    (x : Fin m → Bool) :
    GateCode.classicalUnrun gs.reverse x = GateCode.classicalRun gs x := by
  rw [← classicalRun_reverse_eq_classicalUnrun, List.reverse_reverse]

private def dataVec {W D : ℕ} (y : Fin (univWidthW W D) → Bool) : Fin W → Bool :=
  fun i ↦ readBit y i.val

private def midDataVec {W D : ℕ} (layer : List GateCode) (y : Fin (univWidthW W D) → Bool) :
    Fin W → Bool :=
  fun i ↦
    match portOfWire W layer i.val with
    | some k => readBit y (univPortWireW W D k)
    | none => readBit y i.val

private def unrouteVec {W D : ℕ} (layer : List GateCode) (y : Fin (univWidthW W D) → Bool) :
    Fin (univWidthW W D) → Bool :=
  fun idx ↦
    if idx.val < W then
      match portOfWire W layer idx.val with
      | some k => readBit y (univPortWireW W D k)
      | none => readBit y idx.val
    else if univPortWireW W D 0 ≤ idx.val ∧ idx.val < univPortWireW W D (4 * W) then
      false
    else readBit y idx.val

private lemma readBit_unrouteVec {W D : ℕ} (layer : List GateCode)
    (y : Fin (univWidthW W D) → Bool) (q : ℕ) :
    readBit (unrouteVec layer y) q =
      if q < W then
        match portOfWire W layer q with
        | some k => readBit y (univPortWireW W D k)
        | none => readBit y q
      else if univPortWireW W D 0 ≤ q ∧ q < univPortWireW W D (4 * W) then
        false
      else readBit y q := by
  by_cases hq : q < univWidthW W D
  · rw [readBit_of_lt _ hq]; rfl
  · rw [readBit_of_le _ (not_lt.mp hq)]
    have h1 : ¬q < W := by simp only [univWidthW_eq, univInputLenW_eq] at hq; omega
    have h2 : ¬(univPortWireW W D 0 ≤ q ∧ q < univPortWireW W D (4 * W)) := by
      simp only [univPortWireW_eq, univWidthW_eq] at hq ⊢; omega
    simp only [h1, h2, ↓reduceIte, readBit_of_le _ (not_lt.mp hq)]

private lemma dataVec_unrouteVec {W D : ℕ} (layer : List GateCode)
    (y : Fin (univWidthW W D) → Bool) :
    dataVec (unrouteVec layer y) = midDataVec layer y := by
  funext i
  simp only [dataVec, midDataVec, readBit_unrouteVec, i.isLt, ↓reduceIte]

private def nonHCount (W : ℕ) (C : LayeredCircuit) (ℓ : ℕ) : ℕ :=
  ∑ ℓ' ∈ Finset.range ℓ, ∑ g ∈ Finset.range W,
    if (encodeGateFlags (C.layers.getD ℓ' []) g).getD 0 false = false then 1 else 0

private def nonHPrefix (W : ℕ) (C : LayeredCircuit) (ℓ n : ℕ) : ℕ :=
  nonHCount W C ℓ + ∑ g ∈ Finset.range n,
    if (encodeGateFlags (C.layers.getD ℓ []) g).getD 0 false = false then 1 else 0

private lemma nonHPrefix_zero (W : ℕ) (C : LayeredCircuit) (ℓ : ℕ) :
    nonHPrefix W C ℓ 0 = nonHCount W C ℓ := by
  simp [nonHPrefix]

private lemma nonHPrefix_full (W : ℕ) (C : LayeredCircuit) (ℓ : ℕ) :
    nonHPrefix W C ℓ W = nonHCount W C (ℓ + 1) := by
  simp [nonHPrefix, nonHCount, Finset.sum_range_succ]

private def GoodBefore (p D : ℕ) (C : LayeredCircuit) (x : List Bool) (ℓ : ℕ)
    (y : Fin (univWidthW (2 ^ p) D) → Bool) : Prop :=
  (∀ q, 2 ^ p ≤ q → q < univInputLenW (2 ^ p) D →
    readBit y q = (encodeGridCircuitFromW p (2 ^ p) D C x).getD q false) ∧
  (∀ q, univInputLenW (2 ^ p) D ≤ q → q < univHAncWireW (2 ^ p) D 0 0 → readBit y q = false) ∧
  (∀ ℓ' < D, ∀ g < 2 ^ p,
    (ℓ ≤ ℓ' ∨ (encodeGateFlags (C.layers.getD ℓ' []) g).getD 0 false = true) →
    readBit y (univHAncWireW (2 ^ p) D ℓ' g) = false)

private def GoodMidAt (p D : ℕ) (C : LayeredCircuit) (x : List Bool) (ℓ n : ℕ)
    (y : Fin (univWidthW (2 ^ p) D) → Bool) : Prop :=
  (∀ q, 2 ^ p ≤ q → q < univInputLenW (2 ^ p) D →
    readBit y q = (encodeGridCircuitFromW p (2 ^ p) D C x).getD q false) ∧
  (∀ i < 2 ^ p, (portOfWire (2 ^ p) (C.layers.getD ℓ []) i).isSome → readBit y i = false) ∧
  (∀ q, univInputLenW (2 ^ p) D ≤ q → q < univPortWireW (2 ^ p) D 0 → readBit y q = false) ∧
  (∀ k < 4 * 2 ^ p, wireOfPort (C.layers.getD ℓ []) k = none →
    readBit y (univPortWireW (2 ^ p) D k) = false) ∧
  (∀ q, univTmpWireW (2 ^ p) D 0 ≤ q → q < univHAncWireW (2 ^ p) D 0 0 → readBit y q = false) ∧
  (∀ ℓ' < D, ∀ g < 2 ^ p,
    (ℓ < ℓ' ∨ (ℓ' = ℓ ∧ n ≤ g) ∨
      (encodeGateFlags (C.layers.getD ℓ' []) g).getD 0 false = true) →
    readBit y (univHAncWireW (2 ^ p) D ℓ' g) = false)

private lemma routing_goodBefore_to_goodMid {p D ℓ : ℕ} (hℓ : ℓ < D)
    {C : LayeredCircuit} (x : List Bool)
    (hlayer : WellFormedGateLayer (2 ^ p) (C.layers.getD ℓ []))
    {y : Fin (univWidthW (2 ^ p) D) → Bool} (hy : GoodBefore p D C x ℓ y) :
    GoodMidAt p D C x ℓ 0 (GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten y) ∧
    unrouteVec (C.layers.getD ℓ [])
      (GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten y) = y := by
  have hgrid : ∀ i < 2 ^ p, ∀ k < 4 * 2 ^ p,
      readBit y (univGridWireW (2 ^ p) D i k) = false := fun i hi k hk ↦
    hy.2.1 _ (by simp only [univGridWireW_eq]; omega)
      (by
        have h1 := univGridWireW_lt_port (D := D) hi hk
        simp only [univPortWireW_eq, univHAncWireW_eq] at h1 ⊢; omega)
  have hport : ∀ k < 4 * 2 ^ p, readBit y (univPortWireW (2 ^ p) D k) = false := fun k hk ↦
    hy.2.1 _ (by simp only [univPortWireW_eq]; omega)
      (by simp only [univPortWireW_eq, univHAncWireW_eq]; omega)
  have hrt := classicalRun_univRouteLayers hℓ x hlayer y hy.1 hgrid hport
  dsimp only at hrt
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, funext_readBit fun q ↦ ?_⟩
  · intro q hq1 hq2
    rw [hrt q]
    have h1 : ¬q < 2 ^ p := by omega
    have h2 : ¬(univPortWireW (2 ^ p) D 0 ≤ q ∧ q < univPortWireW (2 ^ p) D (4 * 2 ^ p)) := by
      simp only [univPortWireW_eq]; omega
    simp only [h1, h2, ↓reduceIte, hy.1 q hq1 hq2]
  · intro i hi hsome
    rw [hrt i]
    simp only [hi, hsome, ↓reduceIte]
  · intro q hq1 hq2
    rw [hrt q]
    have h1 : ¬q < 2 ^ p := by simp only [univInputLenW_eq] at hq1; omega
    have h2 : ¬(univPortWireW (2 ^ p) D 0 ≤ q ∧ q < univPortWireW (2 ^ p) D (4 * 2 ^ p)) := by
      omega
    simp only [h1, h2, ↓reduceIte]
    exact hy.2.1 q hq1 (by simp only [univPortWireW_eq, univHAncWireW_eq] at hq2 ⊢; omega)
  · intro k hk hnone
    rw [hrt (univPortWireW (2 ^ p) D k)]
    have h1 : ¬univPortWireW (2 ^ p) D k < 2 ^ p := by
      simp only [univPortWireW_eq, univInputLenW_eq]; omega
    have h2 : univPortWireW (2 ^ p) D 0 ≤ univPortWireW (2 ^ p) D k ∧
        univPortWireW (2 ^ p) D k < univPortWireW (2 ^ p) D (4 * 2 ^ p) := by
      simp only [univPortWireW_eq]; omega
    have hsub : univPortWireW (2 ^ p) D k - univPortWireW (2 ^ p) D 0 = k := by
      simp only [univPortWireW_eq]; omega
    simp only [h1, h2, and_self, hsub, hnone, ↓reduceIte]
  · intro q hq1 hq2
    rw [hrt q]
    have h1 : ¬q < 2 ^ p := by simp only [univTmpWireW_eq, univInputLenW_eq] at hq1; omega
    have h2 : ¬(univPortWireW (2 ^ p) D 0 ≤ q ∧ q < univPortWireW (2 ^ p) D (4 * 2 ^ p)) := by
      simp only [univTmpWireW_eq, univPortWireW_eq] at hq1 ⊢; omega
    simp only [h1, h2, ↓reduceIte]
    exact hy.2.1 q (by simp only [univTmpWireW_eq] at hq1; omega) hq2
  · intro ℓ' hℓ' g hg hcond
    rw [hrt (univHAncWireW (2 ^ p) D ℓ' g)]
    have h1 : ¬univHAncWireW (2 ^ p) D ℓ' g < 2 ^ p := by
      simp only [univHAncWireW_eq, univInputLenW_eq]; omega
    have h2 : ¬(univPortWireW (2 ^ p) D 0 ≤ univHAncWireW (2 ^ p) D ℓ' g ∧
        univHAncWireW (2 ^ p) D ℓ' g < univPortWireW (2 ^ p) D (4 * 2 ^ p)) := by
      simp only [univHAncWireW_eq, univPortWireW_eq]; omega
    simp only [h1, h2, ↓reduceIte]
    apply hy.2.2 ℓ' hℓ' g hg
    rcases hcond with h1' | ⟨rfl, _⟩ | h3'
    · left; omega
    · left; exact le_rfl
    · right; exact h3'
  · rw [readBit_unrouteVec]
    by_cases hqW : q < 2 ^ p
    · simp only [hqW, ↓reduceIte]
      cases hp : portOfWire (2 ^ p) (C.layers.getD ℓ []) q with
      | none =>
        rw [hrt q]
        simp only [hqW, hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      | some k =>
        dsimp only
        have hklt := (wireOfPort_lt_of_eq_some hlayer ((portOfWire_eq_some_iff hlayer).mp hp)).1
        have hw := (portOfWire_eq_some_iff hlayer).mp hp
        rw [hrt (univPortWireW (2 ^ p) D k)]
        have h1 : ¬univPortWireW (2 ^ p) D k < 2 ^ p := by
          simp only [univPortWireW_eq, univInputLenW_eq]; omega
        have h2 : univPortWireW (2 ^ p) D 0 ≤ univPortWireW (2 ^ p) D k ∧
            univPortWireW (2 ^ p) D k < univPortWireW (2 ^ p) D (4 * 2 ^ p) := by
          simp only [univPortWireW_eq]; omega
        have hsub : univPortWireW (2 ^ p) D k - univPortWireW (2 ^ p) D 0 = k := by
          simp only [univPortWireW_eq]; omega
        simp only [h1, h2, and_self, hsub, hw, ↓reduceIte]
    · simp only [hqW, ↓reduceIte]
      by_cases hP : univPortWireW (2 ^ p) D 0 ≤ q ∧ q < univPortWireW (2 ^ p) D (4 * 2 ^ p)
      · simp only [hP, and_self, ↓reduceIte]
        have hqeq : q = univPortWireW (2 ^ p) D (q - univPortWireW (2 ^ p) D 0) := by
          simp only [univPortWireW_eq] at hP ⊢; omega
        rw [hqeq, hport (q - univPortWireW (2 ^ p) D 0)
          (by simp only [univPortWireW_eq] at hP ⊢; omega)]
      · simp only [hP, ↓reduceIte, hrt q, hqW]

private lemma routing_goodMid_to_goodBefore {p D ℓ : ℕ} (hℓ : ℓ < D)
    {C : LayeredCircuit} (x : List Bool)
    (hlayer : WellFormedGateLayer (2 ^ p) (C.layers.getD ℓ []))
    {y : Fin (univWidthW (2 ^ p) D) → Bool} (hy : GoodMidAt p D C x ℓ 0 y) :
    GoodBefore p D C x ℓ (unrouteVec (C.layers.getD ℓ []) y) ∧
    GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten
      (unrouteVec (C.layers.getD ℓ []) y) = y := by
  set u := unrouteVec (C.layers.getD ℓ []) y
  have hu : GoodBefore p D C x ℓ u := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq1 hq2
      rw [readBit_unrouteVec]
      have h1 : ¬q < 2 ^ p := by omega
      have h2 : ¬(univPortWireW (2 ^ p) D 0 ≤ q ∧ q < univPortWireW (2 ^ p) D (4 * 2 ^ p)) := by
        simp only [univPortWireW_eq]; omega
      simp only [h1, h2, ↓reduceIte, hy.1 q hq1 hq2]
    · intro q hq1 hq2
      rw [readBit_unrouteVec]
      have h1 : ¬q < 2 ^ p := by simp only [univInputLenW_eq] at hq1; omega
      simp only [h1, ↓reduceIte]
      by_cases hP : univPortWireW (2 ^ p) D 0 ≤ q ∧ q < univPortWireW (2 ^ p) D (4 * 2 ^ p)
      · simp only [hP, and_self, ↓reduceIte]
      · simp only [hP, ↓reduceIte]
        by_cases hlt : q < univPortWireW (2 ^ p) D 0
        · exact hy.2.2.1 q hq1 hlt
        · exact hy.2.2.2.2.1 q (by simp only [univTmpWireW_eq,
          univPortWireW_eq] at hP hlt ⊢; omega) hq2
    · intro ℓ' hℓ' g hg hcond
      rw [readBit_unrouteVec]
      have h1 : ¬univHAncWireW (2 ^ p) D ℓ' g < 2 ^ p := by
        simp only [univHAncWireW_eq, univInputLenW_eq]; omega
      have h2 : ¬(univPortWireW (2 ^ p) D 0 ≤ univHAncWireW (2 ^ p) D ℓ' g ∧
          univHAncWireW (2 ^ p) D ℓ' g < univPortWireW (2 ^ p) D (4 * 2 ^ p)) := by
        simp only [univHAncWireW_eq, univPortWireW_eq]; omega
      simp only [h1, h2, ↓reduceIte]
      apply hy.2.2.2.2.2 ℓ' hℓ' g hg
      rcases hcond with hle | hH
      · by_cases heq : ℓ' = ℓ
        · exact Or.inr (Or.inl ⟨heq, Nat.zero_le g⟩)
        · exact Or.inl (by omega)
      · exact Or.inr (Or.inr hH)
  refine ⟨hu, ?_⟩
  have hgrid : ∀ i < 2 ^ p, ∀ k < 4 * 2 ^ p,
      readBit u (univGridWireW (2 ^ p) D i k) = false := fun i hi k hk ↦
    hu.2.1 _ (by simp only [univGridWireW_eq]; omega)
      (by
        have h1 := univGridWireW_lt_port (D := D) hi hk
        simp only [univPortWireW_eq, univHAncWireW_eq] at h1 ⊢; omega)
  have hport : ∀ k < 4 * 2 ^ p, readBit u (univPortWireW (2 ^ p) D k) = false := fun k hk ↦
    hu.2.1 _ (by simp only [univPortWireW_eq]; omega)
      (by simp only [univPortWireW_eq, univHAncWireW_eq]; omega)
  have hrt := classicalRun_univRouteLayers hℓ x hlayer u hu.1 hgrid hport
  dsimp only at hrt
  refine funext_readBit fun q ↦ ?_
  rw [hrt q]
  by_cases hqW : q < 2 ^ p
  · simp only [hqW, ↓reduceIte]
    cases hp : portOfWire (2 ^ p) (C.layers.getD ℓ []) q with
    | none =>
      dsimp only [u]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, readBit_unrouteVec, hqW, hp]
    | some k =>
      simp only [Option.isSome_some, ↓reduceIte]
      exact (hy.2.1 q hqW (by rw [hp]; rfl)).symm
  · simp only [hqW, ↓reduceIte]
    by_cases hP : univPortWireW (2 ^ p) D 0 ≤ q ∧ q < univPortWireW (2 ^ p) D (4 * 2 ^ p)
    · simp only [hP, and_self, ↓reduceIte]
      set k := q - univPortWireW (2 ^ p) D 0
      have hklt : k < 4 * 2 ^ p := by simp only [k, univPortWireW_eq] at hP ⊢; omega
      have hqeq : univPortWireW (2 ^ p) D k = q := by simp only [k, univPortWireW_eq] at hP ⊢; omega
      cases hw : wireOfPort (C.layers.getD ℓ []) k with
      | none => exact (hqeq ▸ hy.2.2.2.1 k hklt hw).symm
      | some i =>
        dsimp only [u]
        have hi := (wireOfPort_lt_of_eq_some hlayer hw).2
        have hp := (portOfWire_eq_some_iff hlayer).mpr hw
        rw [readBit_unrouteVec]
        simp only [hi, hp, hqeq, ↓reduceIte]
    · dsimp only [u]
      simp only [hP, ↓reduceIte, readBit_unrouteVec, hqW]

private lemma routeLayers_wires_lt_hAnc {p D ℓ : ℕ} (hℓ : ℓ < D)
    {g : GateCode} (hg : g ∈ (univRouteLayers p (2 ^ p) D ℓ).flatten)
    {w : ℕ} (hw : w ∈ gateCodeWires g) :
    w < univHAncWireW (2 ^ p) D 0 0 := by
  rw [List.mem_flatten] at hg
  obtain ⟨L, hL, hgL⟩ := hg
  have h4W : 2 ^ (p + 2) = 4 * 2 ^ p := by rw [pow_add]; ring
  have hcap1 : 2 ^ (p + 2) ≤ 4 * 2 ^ p := le_of_eq h4W
  have hcap2 : 2 ^ p ≤ 4 * 2 ^ p := by omega
  have hWpos : 0 < 2 ^ p := pow_pos (by norm_num) p
  simp only [univRouteLayers_eq, List.mem_append] at hL
  rcases hL with ((hL | hL) | hL) | hL
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
    obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp hgL
    have hi' := List.mem_range.mp hi
    rcases mem_gateCodeWires_cswap_getD hg' hw with rfl | rfl | rfl
    · have := univRowCtrlW_lt_inputLen hℓ hi' (off := 0) (by omega)
      simp only [univHAncWireW_eq]; omega
    · simp only [univHAncWireW_eq, univInputLenW_eq]; omega
    · have := univGridWireW_lt_port (D := D) hi' (k := 0) (by omega)
      simp only [univHAncWireW_eq, univPortWireW_eq] at this ⊢; omega
  · obtain ⟨r, hr, hL⟩ := List.mem_flatMap.mp hL
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
    obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp hgL
    have hr' := List.mem_range.mp hr; have hi' := List.mem_range.mp hi
    rw [routeTreeLevelFromW_eq hcap1 hr'] at hg'
    rcases mem_gateCodeWires_routeTreeLevel hr' hg' hw with ⟨t, ht, rfl⟩ | ⟨c, hc, rfl⟩
    · have := univGridWireW_lt_port (D := D) hi' (k := t) (by omega)
      simp only [univGridWireW_eq, univHAncWireW_eq, univPortWireW_eq] at this ⊢; omega
    · have := univRowCtrlW_lt_inputLen hℓ hi' (off := 1 + c) (by omega)
      simp only [univHAncWireW_eq]; omega
  · obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
    rw [List.mem_reverse] at hgL hL₀
    obtain ⟨r, hr, hL₀⟩ := List.mem_flatMap.mp hL₀
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL₀
    obtain ⟨k, hk, hg'⟩ := List.mem_flatMap.mp hgL
    have hr' := List.mem_range.mp hr; have hk' := List.mem_range.mp hk
    rw [routeTreeLevelFromW_eq hcap2 hr'] at hg'
    rcases mem_gateCodeWires_routeTreeLevel hr' hg' hw with ⟨t, ht, rfl⟩ | ⟨c, hc, rfl⟩
    · have := univGridWireW_lt_port (D := D) (i := t) ht hk'
      simp only [univGridWireW_eq, univHAncWireW_eq, univPortWireW_eq] at this ⊢; omega
    · have := univColCtrlW_lt_inputLen hℓ hk' (off := 1 + c) (by omega)
      simp only [univHAncWireW_eq]; omega
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
    obtain ⟨k, hk, hg'⟩ := List.mem_flatMap.mp hgL
    have hk' := List.mem_range.mp hk
    rcases mem_gateCodeWires_cswap_getD hg' hw with rfl | rfl | rfl
    · have := univColCtrlW_lt_inputLen hℓ hk' (off := 0) (by omega)
      simp only [univHAncWireW_eq]; omega
    · simp only [univHAncWireW_eq, univPortWireW_eq]; omega
    · have := univGridWireW_lt_port (D := D) hWpos hk'
      simp only [univHAncWireW_eq, univPortWireW_eq] at this ⊢; omega

private lemma routing_goodBefore_succ_iff {p D ℓ : ℕ} (hℓ : ℓ < D)
    {C : LayeredCircuit} (x : List Bool)
    (hlayer : WellFormedGateLayer (2 ^ p) (C.layers.getD ℓ []))
    (y : Fin (univWidthW (2 ^ p) D) → Bool) :
    GoodBefore p D C x (ℓ + 1) y ↔
      GoodMidAt p D C x ℓ (2 ^ p)
        (GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten y) := by
  have hcl := isClassical_univRouteLayers (p := p) (D := D) hℓ
  have htouch : ∀ ℓ' < D, ∀ g < 2 ^ p,
      readBit (GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten y)
        (univHAncWireW (2 ^ p) D ℓ' g) = readBit y (univHAncWireW (2 ^ p) D ℓ' g) := by
    intro ℓ' hℓ' g hg
    refine GateCode.readBit_classicalRun_of_forall_ne (fun g' hg' ↦ ?_) y
    have hgt : g'.target < univHAncWireW (2 ^ p) D 0 0 :=
      routeLayers_wires_lt_hAnc hℓ hg' (by rw [gateCodeWires_eq]; exact List.mem_cons_self ..)
    have hle : univHAncWireW (2 ^ p) D 0 0 ≤ univHAncWireW (2 ^ p) D ℓ' g := by
      simp only [univHAncWireW_eq]; omega
    omega
  let zeroRow (z : Fin (univWidthW (2 ^ p) D) → Bool) : Fin (univWidthW (2 ^ p) D) → Bool :=
    fun idx ↦
      if univHAncWireW (2 ^ p) D ℓ 0 ≤ idx.val ∧ idx.val < univHAncWireW (2 ^ p) D (ℓ + 1) 0 then
        false
      else z idx
  have hzr_read : ∀ z q, readBit (zeroRow z) q =
      if univHAncWireW (2 ^ p) D ℓ 0 ≤ q ∧ q < univHAncWireW (2 ^ p) D (ℓ + 1) 0 then false
      else readBit z q := by
    intro z q
    by_cases hq : q < univWidthW (2 ^ p) D
    · rw [readBit_of_lt _ hq]; simp [zeroRow, readBit_of_lt _ hq]
    · rw [readBit_of_le _ (not_lt.mp hq), readBit_of_le _ (not_lt.mp hq)]
      split_ifs <;> rfl
  have hrt_zeroRow :
      GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten (zeroRow y) =
        zeroRow (GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten y) := by
    have hcomm : ∀ gs : List GateCode,
        (∀ g ∈ gs, ∀ w ∈ gateCodeWires g, w < univHAncWireW (2 ^ p) D 0 0) →
        ∀ z : Fin (univWidthW (2 ^ p) D) → Bool,
          GateCode.classicalRun gs (zeroRow z) = zeroRow (GateCode.classicalRun gs z) := by
      intro gs hgs
      induction gs with
      | nil => intro z; rfl
      | cons g gs ih =>
        intro z
        simp only [GateCode.classicalRun_cons]
        rw [← ih (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg'))]
        congr 1
        refine funext_readBit fun q ↦ ?_
        have hgt : g.target < univHAncWireW (2 ^ p) D 0 0 :=
          hgs g (List.mem_cons_self ..) _ (by rw [gateCodeWires_eq]; exact List.mem_cons_self ..)
        have hctrl_eq : g.controls.all (readBit (zeroRow z)) = g.controls.all (readBit z) := by
          rw [Bool.eq_iff_iff]
          simp only [List.all_eq_true]
          refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
          · have hclt := hgs g (List.mem_cons_self ..) c
              (by rw [gateCodeWires_eq]; exact List.mem_cons_of_mem _ hc)
            have h' := h c hc
            rw [hzr_read] at h'
            have hnot : ¬(univHAncWireW (2 ^ p) D ℓ 0 ≤ c ∧
                c < univHAncWireW (2 ^ p) D (ℓ + 1) 0) := by
              simp only [univHAncWireW_eq] at hclt ⊢; omega
            simpa only [hnot, ↓reduceIte] using h'
          · have hclt := hgs g (List.mem_cons_self ..) c
              (by rw [gateCodeWires_eq]; exact List.mem_cons_of_mem _ hc)
            rw [hzr_read]
            have hnot : ¬(univHAncWireW (2 ^ p) D ℓ 0 ≤ c ∧
                c < univHAncWireW (2 ^ p) D (ℓ + 1) 0) := by
              simp only [univHAncWireW_eq] at hclt ⊢; omega
            simp only [hnot, ↓reduceIte, h c hc]
        rw [GateCode.readBit_classicalStep, hzr_read, hzr_read, GateCode.readBit_classicalStep,
          hctrl_eq]
        by_cases hR : univHAncWireW (2 ^ p) D ℓ 0 ≤ q ∧ q < univHAncWireW (2 ^ p) D (ℓ + 1) 0
        · have hne : q ≠ g.target := by simp only [univHAncWireW_eq] at hR hgt; omega
          simp [hR, hne]
        · simp [hR]
    exact hcomm _ (fun g hg w hw ↦ routeLayers_wires_lt_hAnc hℓ hg hw) y
  have hzr_lt : ∀ q < univHAncWireW (2 ^ p) D 0 0, ∀ z,
      readBit (zeroRow z) q = readBit z q := by
    intro q hq z
    rw [hzr_read]
    have : ¬(univHAncWireW (2 ^ p) D ℓ 0 ≤ q ∧ q < univHAncWireW (2 ^ p) D (ℓ + 1) 0) := by
      simp only [univHAncWireW_eq] at hq ⊢; omega
    simp [this]
  constructor
  · intro hy
    have hy0 : GoodBefore p D C x ℓ (zeroRow y) := by
      refine ⟨fun q hq1 hq2 ↦ ?_, fun q hq1 hq2 ↦ ?_, fun ℓ' hℓ' g hg hcond ↦ ?_⟩
      · rw [hzr_lt q (by simp only [univHAncWireW_eq]; omega)]
        exact hy.1 q hq1 hq2
      · rw [hzr_lt q hq2]; exact hy.2.1 q hq1 hq2
      · rw [hzr_read]
        by_cases hR : univHAncWireW (2 ^ p) D ℓ 0 ≤ univHAncWireW (2 ^ p) D ℓ' g ∧
            univHAncWireW (2 ^ p) D ℓ' g < univHAncWireW (2 ^ p) D (ℓ + 1) 0
        · simp only [hR, and_self, ↓reduceIte]
        · simp only [hR, ↓reduceIte]
          apply hy.2.2 ℓ' hℓ' g hg
          rcases hcond with hle | hH
          · left
            by_contra hlt
            have heq : ℓ' = ℓ := by omega
            subst heq
            exact hR ⟨by simp only [univHAncWireW_eq]; omega,
              by simp only [univHAncWireW_eq]; nlinarith⟩
          · right; exact hH
    have hmid0 := (routing_goodBefore_to_goodMid hℓ x hlayer hy0).1
    rw [hrt_zeroRow] at hmid0
    refine ⟨fun q hq1 hq2 ↦ ?_, fun i hi hsome ↦ ?_, fun q hq1 hq2 ↦ ?_,
      fun k hk hnone ↦ ?_, fun q hq1 hq2 ↦ ?_, fun ℓ' hℓ' g hg hcond ↦ ?_⟩
    · rw [← hzr_lt q (by simp only [univHAncWireW_eq]; omega)]
      exact hmid0.1 q hq1 hq2
    · rw [← hzr_lt i (by simp only [univHAncWireW_eq, univInputLenW_eq]; omega)]
      exact hmid0.2.1 i hi hsome
    · rw [← hzr_lt q (by simp only [univHAncWireW_eq, univPortWireW_eq] at hq2 ⊢; omega)]
      exact hmid0.2.2.1 q hq1 hq2
    · rw [← hzr_lt _ (by simp only [univHAncWireW_eq, univPortWireW_eq]; omega)]
      exact hmid0.2.2.2.1 k hk hnone
    · rw [← hzr_lt q hq2]; exact hmid0.2.2.2.2.1 q hq1 hq2
    · rw [htouch ℓ' hℓ' g hg]
      apply hy.2.2 ℓ' hℓ' g hg
      rcases hcond with h1 | ⟨_, h2⟩ | h3
      · left; omega
      · omega
      · right; exact h3
  · intro hz
    have hmid0 : GoodMidAt p D C x ℓ 0
        (zeroRow (GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten y)) := by
      refine ⟨fun q hq1 hq2 ↦ ?_, fun i hi hsome ↦ ?_, fun q hq1 hq2 ↦ ?_,
        fun k hk hnone ↦ ?_, fun q hq1 hq2 ↦ ?_, fun ℓ' hℓ' g hg hcond ↦ ?_⟩
      · rw [hzr_lt q (by simp only [univHAncWireW_eq]; omega)]
        exact hz.1 q hq1 hq2
      · rw [hzr_lt i (by simp only [univHAncWireW_eq, univInputLenW_eq]; omega)]
        exact hz.2.1 i hi hsome
      · rw [hzr_lt q (by simp only [univHAncWireW_eq, univPortWireW_eq] at hq2 ⊢; omega)]
        exact hz.2.2.1 q hq1 hq2
      · rw [hzr_lt _ (by simp only [univHAncWireW_eq, univPortWireW_eq]; omega)]
        exact hz.2.2.2.1 k hk hnone
      · rw [hzr_lt q hq2]; exact hz.2.2.2.2.1 q hq1 hq2
      · rw [hzr_read]
        by_cases hR : univHAncWireW (2 ^ p) D ℓ 0 ≤ univHAncWireW (2 ^ p) D ℓ' g ∧
            univHAncWireW (2 ^ p) D ℓ' g < univHAncWireW (2 ^ p) D (ℓ + 1) 0
        · simp only [hR, and_self, ↓reduceIte]
        · simp only [hR, ↓reduceIte]
          apply hz.2.2.2.2.2 ℓ' hℓ' g hg
          rcases hcond with h1 | ⟨rfl, _⟩ | h3
          · exact Or.inl h1
          · exact absurd ⟨by simp only [univHAncWireW_eq]; omega,
              by simp only [univHAncWireW_eq]; nlinarith⟩ hR
          · exact Or.inr (Or.inr h3)
    have hbef := routing_goodMid_to_goodBefore hℓ x hlayer hmid0
    have hrun_eq : GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten (zeroRow y) =
        GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten
          (unrouteVec (C.layers.getD ℓ [])
            (zeroRow (GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten y))) := by
      rw [hrt_zeroRow, hbef.2]
    have hzy_eq : zeroRow y =
        unrouteVec (C.layers.getD ℓ [])
          (zeroRow (GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten y)) := by
      have := congrArg (GateCode.classicalUnrun (univRouteLayers p (2 ^ p) D ℓ).flatten) hrun_eq
      rwa [GateCode.classicalUnrun_classicalRun hcl, GateCode.classicalUnrun_classicalRun hcl]
        at this
    have hy0 : GoodBefore p D C x ℓ (zeroRow y) := hzy_eq ▸ hbef.1
    refine ⟨fun q hq1 hq2 ↦ ?_, fun q hq1 hq2 ↦ ?_, fun ℓ' hℓ' g hg hcond ↦ ?_⟩
    · rw [← hzr_lt q (by simp only [univHAncWireW_eq]; omega)]
      exact hy0.1 q hq1 hq2
    · rw [← hzr_lt q hq2]; exact hy0.2.1 q hq1 hq2
    · rw [← htouch ℓ' hℓ' g hg]
      apply hz.2.2.2.2.2 ℓ' hℓ' g hg
      rcases hcond with hle | hH
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr hH)

private lemma midDataVec_classicalRun_univRouteLayers {p D ℓ : ℕ} (hℓ : ℓ < D)
    {C : LayeredCircuit} (x : List Bool)
    (hlayer : WellFormedGateLayer (2 ^ p) (C.layers.getD ℓ []))
    {y : Fin (univWidthW (2 ^ p) D) → Bool} (hy : GoodBefore p D C x (ℓ + 1) y) :
    midDataVec (C.layers.getD ℓ [])
      (GateCode.classicalRun (univRouteLayers p (2 ^ p) D ℓ).flatten y) = dataVec y := by
  have hgrid : ∀ i < 2 ^ p, ∀ k < 4 * 2 ^ p,
      readBit y (univGridWireW (2 ^ p) D i k) = false := fun i hi k hk ↦
    hy.2.1 _ (by simp only [univGridWireW_eq]; omega)
      (by
        have h1 := univGridWireW_lt_port (D := D) hi hk
        simp only [univPortWireW_eq, univHAncWireW_eq] at h1 ⊢; omega)
  have hport : ∀ k < 4 * 2 ^ p, readBit y (univPortWireW (2 ^ p) D k) = false := fun k hk ↦
    hy.2.1 _ (by simp only [univPortWireW_eq]; omega)
      (by simp only [univPortWireW_eq, univHAncWireW_eq]; omega)
  have hrt := classicalRun_univRouteLayers hℓ x hlayer y hy.1 hgrid hport
  dsimp only at hrt
  funext i
  simp only [midDataVec, dataVec]
  cases hp : portOfWire (2 ^ p) (C.layers.getD ℓ []) i.val with
  | none =>
    rw [hrt i.val]
    simp only [i.isLt, hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  | some k =>
    dsimp only
    have hw := (portOfWire_eq_some_iff hlayer).mp hp
    have hklt := (wireOfPort_lt_of_eq_some hlayer hw).1
    rw [hrt (univPortWireW (2 ^ p) D k)]
    have h1 : ¬univPortWireW (2 ^ p) D k < 2 ^ p := by
      simp only [univPortWireW_eq, univInputLenW_eq]; omega
    have h2 : univPortWireW (2 ^ p) D 0 ≤ univPortWireW (2 ^ p) D k ∧
        univPortWireW (2 ^ p) D k < univPortWireW (2 ^ p) D (4 * 2 ^ p) := by
      simp only [univPortWireW_eq]; omega
    have hsub : univPortWireW (2 ^ p) D k - univPortWireW (2 ^ p) D 0 = k := by
      simp only [univPortWireW_eq]; omega
    simp only [h1, h2, and_self, hsub, hw, ↓reduceIte]

private lemma midDataVec_update_port {W D : ℕ} {layer : List GateCode}
    (hlayer : WellFormedGateLayer W layer) {k t : ℕ} (hk : k < 4 * W)
    (hw : wireOfPort layer k = some t)
    (y : Fin (univWidthW W D) → Bool) (b : Bool) :
    midDataVec layer (Function.update y ⟨univPortWireW W D k, univPortWireW_lt_width hk⟩ b) =
      Function.update (midDataVec layer y)
        ⟨t, (wireOfPort_lt_of_eq_some hlayer hw).2⟩ b := by
  have ht : t < W := (wireOfPort_lt_of_eq_some hlayer hw).2
  have hpt : portOfWire W layer t = some k := (portOfWire_eq_some_iff hlayer).mpr hw
  funext i
  by_cases hit : i = ⟨t, ht⟩
  · subst hit
    simp only [midDataVec, hpt, Function.update_self]
    rw [readBit_update]
    simp
  · have hne : i.val ≠ t := fun h ↦ hit (Fin.ext h)
    rw [Function.update_of_ne hit]
    simp only [midDataVec]
    cases hp : portOfWire W layer i.val with
    | none =>
      rw [readBit_update]
      have : i.val ≠ univPortWireW W D k := by
        have := i.isLt; simp only [univPortWireW_eq, univInputLenW_eq]; omega
      simp [this]
    | some k' =>
      dsimp only
      have hw' := (portOfWire_eq_some_iff hlayer).mp hp
      have hkne : k' ≠ k := fun h ↦ by
        rw [h, hw] at hw'; exact hne (Option.some.inj hw').symm
      rw [readBit_update]
      have : univPortWireW W D k' ≠ univPortWireW W D k := by simp only [univPortWireW_eq]; omega
      simp [this]

private lemma midDataVec_update_hAnc {W D ℓ g : ℕ} (hℓ : ℓ < D) (hg : g < W)
    {layer : List GateCode} (hlayer : WellFormedGateLayer W layer)
    (y : Fin (univWidthW W D) → Bool) (b : Bool) :
    midDataVec layer
      (Function.update y ⟨univHAncWireW W D ℓ g, univHAncWireW_lt_width hℓ hg⟩ b) =
      midDataVec layer y := by
  funext i
  simp only [midDataVec]
  cases hp : portOfWire W layer i.val with
  | none =>
    rw [readBit_update]
    have : i.val ≠ univHAncWireW W D ℓ g := by
      have := i.isLt; simp only [univHAncWireW_eq, univInputLenW_eq]; omega
    simp [this]
  | some k =>
    dsimp only
    rw [readBit_update]
    have hk := (wireOfPort_lt_of_eq_some hlayer ((portOfWire_eq_some_iff hlayer).mp hp)).1
    have : univPortWireW W D k ≠ univHAncWireW W D ℓ g := by
      simp only [univPortWireW_eq, univHAncWireW_eq]; omega
    simp [this]

private lemma eval_univExecLayers {p D ℓ : ℕ} (hℓ : ℓ < D)
    {C : LayeredCircuit} (x : List Bool)
    (hlayer : WellFormedGateLayer (2 ^ p) (C.layers.getD ℓ []))
    (φ : Qubits (2 ^ p)) (ψ : Qubits (univWidthW (2 ^ p) D))
    (hψ : ∀ y : Fin (univWidthW (2 ^ p) D) → Bool,
      ψ.ofLp y =
        @ite _ (GoodMidAt p D C x ℓ 0 y) (Classical.propDecidable _)
          ((((Real.sqrt 2)⁻¹ : ℝ) ^ (nonHCount (2 ^ p) C ℓ) : ℂ) *
            φ.ofLp (midDataVec (C.layers.getD ℓ []) y))
          0)
    (y : Fin (univWidthW (2 ^ p) D) → Bool) :
    (Circuit.eval (Circuit.ofCodes (univWidthW (2 ^ p) D)
      (univExecLayers (2 ^ p) D ℓ).flatten) ψ).ofLp y =
      @ite _ (GoodMidAt p D C x ℓ (2 ^ p) y) (Classical.propDecidable _)
        ((((Real.sqrt 2)⁻¹ : ℝ) ^ (nonHCount (2 ^ p) C (ℓ + 1)) : ℂ) *
          (Circuit.eval (Circuit.ofCodes (2 ^ p) (C.layers.getD ℓ [])) φ).ofLp
            (midDataVec (C.layers.getD ℓ []) y))
        0 := by
  classical
  let W := 2 ^ p
  let layer := C.layers.getD ℓ []
  have hWpos : 0 < W := pow_pos (by norm_num) p
  let slotBlock (g : ℕ) : List (List GateCode) :=
    execSlotLayers
      (univPortWireW W D (3 * g))
      (univPortWireW W D (3 * g + 1))
      (univPortWireW W D (3 * g + 2))
      (univGateCtrlW W ℓ g)
      (univGateCtrlW W ℓ g + 1)
      (univGateCtrlW W ℓ g + 2)
      (univGateCtrlW W ℓ g + 3)
      (univTmpWireW W D g)
      (univHAncWireW W D ℓ g)
  have htr := ofCodes_transpose_eq_flatMap (m := univWidthW W D) 12
    ((List.range W).map slotBlock)
    (fun B hB ↦ by obtain ⟨g, _, rfl⟩ := List.mem_map.mp hB; exact length_execSlotLayers ..)
    (by
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro a b ha hb hab l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
      simp only [List.length_range] at ha hb
      simp only [List.getElem_range] at hl₁ hl₂
      obtain ⟨s₁, hs₁, rfl⟩ := List.mem_iff_getElem.mp hl₁
      obtain ⟨s₂, hs₂, rfl⟩ := List.mem_iff_getElem.mp hl₂
      rw [← List.getD_eq_getElem _ [] hs₁] at hg₁
      rw [← List.getD_eq_getElem _ [] hs₂] at hg₂
      exact execSlot_disj hℓ ha hb (Nat.ne_of_lt hab)
        (mem_gateCodeWires_execSlot_getD hg₁ hw₁) (mem_gateCodeWires_execSlot_getD hg₂ hw₂))
  have hlhs : ((List.range 12).map fun s ↦
        ((List.range W).map slotBlock).flatMap fun B ↦ B.getD s []).flatten =
      (univExecLayers W D ℓ).flatten := by
    simp [univExecLayers_eq, slotBlock, List.flatMap_map]
  rw [hlhs, List.flatMap_map] at htr
  have heval_eq :
      Circuit.eval (Circuit.ofCodes (univWidthW W D) (univExecLayers W D ℓ).flatten) ψ =
      Circuit.eval (Circuit.ofCodes (univWidthW W D)
        ((List.range W).flatMap fun g ↦ (slotBlock g).flatten)) ψ := by
    simp only [Circuit.eval, htr]
  rw [heval_eq]
  have hind : ∀ n ≤ W, ∀ y : Fin (univWidthW W D) → Bool,
      (Circuit.eval (Circuit.ofCodes (univWidthW W D)
        ((List.range n).flatMap fun g ↦ (slotBlock g).flatten)) ψ).ofLp y =
      if GoodMidAt p D C x ℓ n y then
        (((Real.sqrt 2)⁻¹ : ℝ) ^ (nonHPrefix W C ℓ n) : ℂ) *
          (Circuit.eval (Circuit.ofCodes W (layer.take n)) φ).ofLp (midDataVec layer y)
      else 0 := by
    intro n hn
    induction n with
    | zero =>
      intro y
      simp only [List.range_zero, List.flatMap_nil, List.take_zero, Circuit.ofCodes_nil,
        Circuit.eval_nil, nonHPrefix_zero]
      exact hψ y
    | succ g ih =>
      intro y
      have hg : g < W := by omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        Circuit.ofCodes_append, Circuit.eval_append]
      set ψg := Circuit.eval (Circuit.ofCodes (univWidthW W D)
        ((List.range g).flatMap fun g' ↦ (slotBlock g').flatten)) ψ
      set φg := Circuit.eval (Circuit.ofCodes W (layer.take g)) φ
      have hnl := execSlot_nodup_lt (D := D) hWpos hℓ hg
      let bH := (encodeGateFlags layer g).getD 0 false
      let bNot := (encodeGateFlags layer g).getD 1 false
      let bCnot := (encodeGateFlags layer g).getD 2 false
      let bTof := (encodeGateFlags layer g).getD 3 false
      have hmut : (bH = true → bNot = false ∧ bCnot = false ∧ bTof = false) ∧
          (bNot = true → bCnot = false ∧ bTof = false) ∧
          (bCnot = true → bTof = false) := by
        simp only [bH, bNot, bCnot, bTof, encodeGateFlags_eq]
        split_ifs with hgl
        · rcases layer.getD g (false, 0, []) with ⟨_ | _, _, cs⟩ <;>
            rcases cs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp
        · simp
      have hsupp : ∀ z : Fin (univWidthW W D) → Bool, ψg.ofLp z ≠ 0 →
          readBit z (univGateCtrlW W ℓ g) = bH ∧
          readBit z (univGateCtrlW W ℓ g + 1) = bNot ∧
          readBit z (univGateCtrlW W ℓ g + 2) = bCnot ∧
          readBit z (univGateCtrlW W ℓ g + 3) = bTof ∧
          readBit z (univTmpWireW W D g) = false ∧
          readBit z (univHAncWireW W D ℓ g) = false := by
        intro z hz
        have hgz : GoodMidAt p D C x ℓ g z := by
          by_contra hng
          exact hz (by rw [ih (by omega) z, ite_eq_right hng])
        have hflag : ∀ f < 4, readBit z (univGateCtrlW W ℓ g + f) =
            (encodeGateFlags layer g).getD f false := fun f hf ↦ by
          rw [hgz.1 (univGateCtrlW W ℓ g + f)
            (by simp only [univGateCtrlW_eq, univLayerCtrlW_eq]; omega)
            (univGateCtrlW_lt_inputLen hℓ hg hf)]
          exact getD_encodeGridCircuitFromW_gateFlags C x hℓ hg hf
        refine ⟨hflag 0 (by omega), hflag 1 (by omega), hflag 2 (by omega), hflag 3 (by omega),
          hgz.2.2.2.2.1 _ (by simp only [W]; simp only [univTmpWireW_eq]; omega)
            (by simp only [W]; simp only [univTmpWireW_eq, univHAncWireW_eq]; omega),
          hgz.2.2.2.2.2 ℓ hℓ g hg (Or.inr (Or.inl ⟨rfl, le_rfl⟩))⟩
      have heval := eval_execSlotLayers hnl.1 hnl.2 bH bNot bCnot bTof hmut ψg hsupp y
      rw [heval]
      have hgood_hAnc : ∀ z : Fin (univWidthW W D) → Bool, bH = false →
          (GoodMidAt p D C x ℓ g
            (Function.update z ⟨univHAncWireW W D ℓ g, univHAncWireW_lt_width hℓ hg⟩ false) ↔
          GoodMidAt p D C x ℓ (g + 1) z) := by
        intro z hbH
        dsimp only [W] at *
        have hlt_hAnc : ∀ q < univHAncWireW (2 ^ p) D 0 0,
            readBit (Function.update z
              ⟨univHAncWireW (2 ^ p) D ℓ g, univHAncWireW_lt_width hℓ hg⟩ false)
              q = readBit z q := fun q hq ↦ by
          rw [readBit_update]
          have : q ≠ univHAncWireW (2 ^ p) D ℓ g := by simp only [univHAncWireW_eq] at hq ⊢; omega
          simp [this]
        constructor
        · intro hz
          refine ⟨fun q hq1 hq2 ↦ ?_, fun i hi hsome ↦ ?_, fun q hq1 hq2 ↦ ?_,
            fun k hk hnone ↦ ?_, fun q hq1 hq2 ↦ ?_, fun ℓ' hℓ' g' hg' hcond ↦ ?_⟩
          · rw [← hlt_hAnc q (by simp only [univHAncWireW_eq]; omega)]
            exact hz.1 q hq1 hq2
          · rw [← hlt_hAnc i (by simp only [univHAncWireW_eq, univInputLenW_eq]; omega)]
            exact hz.2.1 i hi hsome
          · rw [← hlt_hAnc q (by simp only [univHAncWireW_eq, univPortWireW_eq] at hq2 ⊢; omega)]
            exact hz.2.2.1 q hq1 hq2
          · rw [← hlt_hAnc _ (by simp only [univHAncWireW_eq, univPortWireW_eq]; omega)]
            exact hz.2.2.2.1 k hk hnone
          · rw [← hlt_hAnc q hq2]; exact hz.2.2.2.2.1 q hq1 hq2
          · have hne : univHAncWireW (2 ^ p) D ℓ' g' ≠ univHAncWireW (2 ^ p) D ℓ g := by
              intro heq
              have hpair : ℓ' = ℓ ∧ g' = g := by
                simp only [univHAncWireW_eq] at heq
                have hdiv : 2 ^ p * ℓ' + g' = 2 ^ p * ℓ + g := by nlinarith
                have h1 := congrArg (· / 2 ^ p) hdiv
                have h2 := congrArg (· % 2 ^ p) hdiv
                rw [Nat.mul_add_div hWpos, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hg',
                  Nat.div_eq_of_lt hg, add_zero, add_zero] at h1
                rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hg',
                  Nat.mod_eq_of_lt hg] at h2
                exact ⟨h1, h2⟩
              rcases hpair with ⟨rfl, rfl⟩
              rcases hcond with h1 | ⟨_, h2⟩ | h3
              · omega
              · omega
              · exact Bool.false_ne_true (hbH.symm.trans h3)
            have hrb := hz.2.2.2.2.2 ℓ' hℓ' g' hg' (by
              rcases hcond with h1 | ⟨h2a, h2b⟩ | h3
              · exact Or.inl h1
              · exact Or.inr (Or.inl ⟨h2a, by omega⟩)
              · exact Or.inr (Or.inr h3))
            rw [readBit_update, ite_eq_right hne] at hrb
            exact hrb
        · intro hz
          refine ⟨fun q hq1 hq2 ↦ ?_, fun i hi hsome ↦ ?_, fun q hq1 hq2 ↦ ?_,
            fun k hk hnone ↦ ?_, fun q hq1 hq2 ↦ ?_, fun ℓ' hℓ' g' hg' hcond ↦ ?_⟩
          · rw [hlt_hAnc q (by simp only [univHAncWireW_eq]; omega)]
            exact hz.1 q hq1 hq2
          · rw [hlt_hAnc i (by simp only [univHAncWireW_eq, univInputLenW_eq]; omega)]
            exact hz.2.1 i hi hsome
          · rw [hlt_hAnc q (by simp only [univHAncWireW_eq, univPortWireW_eq] at hq2 ⊢; omega)]
            exact hz.2.2.1 q hq1 hq2
          · rw [hlt_hAnc _ (by simp only [univHAncWireW_eq, univPortWireW_eq]; omega)]
            exact hz.2.2.2.1 k hk hnone
          · rw [hlt_hAnc q hq2]; exact hz.2.2.2.2.1 q hq1 hq2
          · rw [readBit_update]
            by_cases heq : univHAncWireW (2 ^ p) D ℓ' g' = univHAncWireW (2 ^ p) D ℓ g
            · simp only [heq, ↓reduceIte]
            · simp only [heq, ↓reduceIte]
              apply hz.2.2.2.2.2 ℓ' hℓ' g' hg'
              rcases hcond with h1 | ⟨rfl, h2⟩ | h3
              · exact Or.inl h1
              · have hne_g : g' ≠ g := fun h ↦ heq (by rw [h])
                exact Or.inr (Or.inl ⟨rfl, by omega⟩)
              · exact Or.inr (Or.inr h3)
      have hgood_port : ∀ z : Fin (univWidthW W D) → Bool, ∀ n' ≤ W, ∀ b : Bool,
          (wireOfPort layer (3 * g)).isSome →
          (GoodMidAt p D C x ℓ n'
            (Function.update z ⟨univPortWireW W D (3 * g), univPortWireW_lt_width (by omega)⟩ b) ↔
          GoodMidAt p D C x ℓ n' z) := by
        intro z n' _ b hsome
        dsimp only [W, layer] at *
        have hup : ∀ q, q ≠ univPortWireW (2 ^ p) D (3 * g) →
            readBit (Function.update z
              ⟨univPortWireW (2 ^ p) D (3 * g), univPortWireW_lt_width (by omega)⟩ b) q =
              readBit z q := fun q hne ↦ by rw [readBit_update, ite_eq_right hne]
        have hstep : ∀ {z₁ z₂ : Fin (univWidthW (2 ^ p) D) → Bool},
            (∀ q, q ≠ univPortWireW (2 ^ p) D (3 * g) → readBit z₁ q = readBit z₂ q) →
            GoodMidAt p D C x ℓ n' z₁ → GoodMidAt p D C x ℓ n' z₂ := by
          intro z₁ z₂ hdiff hz₁
          refine ⟨fun q hq1 hq2 ↦ ?_, fun i hi hsi ↦ ?_, fun q hq1 hq2 ↦ ?_,
            fun k hk hnone ↦ ?_, fun q hq1 hq2 ↦ ?_, fun ℓ' hℓ' g' hg' hcond ↦ ?_⟩
          · rw [← hdiff q (by simp only [univPortWireW_eq]; omega)]; exact hz₁.1 q hq1 hq2
          · rw [← hdiff i (by simp only [univPortWireW_eq, univInputLenW_eq]; omega)]
            exact hz₁.2.1 i hi hsi
          · rw [← hdiff q (by simp only [univPortWireW_eq] at hq2 ⊢; omega)];
            exact hz₁.2.2.1 q hq1 hq2
          · have hkne : k ≠ 3 * g := fun h ↦ by rw [← h, hnone] at hsome; simp at hsome
            rw [← hdiff _ (by simp only [univPortWireW_eq]; omega)]; exact hz₁.2.2.2.1 k hk hnone
          · rw [← hdiff q (by simp only [univTmpWireW_eq, univPortWireW_eq] at hq1 ⊢; omega)]
            exact hz₁.2.2.2.2.1 q hq1 hq2
          · rw [← hdiff _ (by simp only [univHAncWireW_eq, univPortWireW_eq]; omega)]
            exact hz₁.2.2.2.2.2 ℓ' hℓ' g' hg' hcond
        exact ⟨hstep hup, hstep fun q hne ↦ (hup q hne).symm⟩
      -- Case split on whether `g < layer.length`
      by_cases hgl : g < layer.length
      · have htake : layer.take (g + 1) = layer.take g ++ [layer[g]] :=
          List.take_succ_eq_append_getElem hgl
        have hcode_eq : layer.getD g (false, 0, []) = layer[g] :=
          List.getD_eq_getElem _ _ hgl
        have hcode_wf : layer[g].WellFormed W :=
          ((wellFormedGateLayer_iff _ _).mp hlayer).1 _ (List.getElem_mem hgl)
        rw [htake, Circuit.ofCodes_append, Circuit.eval_append]
        have hwp : ∀ r < (gateCodeWires layer[g]).length,
            wireOfPort layer (3 * g + r) = some ((gateCodeWires layer[g]).getD r 0) := by
          intro r hr
          have hr3 : r < 3 := by
            rcases hce : layer[g] with ⟨_ | _, t, cs⟩
            · rw [hce] at hcode_wf hr
              simp only [gateCodeWires_eq, List.length_cons] at hr
              have := hcode_wf.1; omega
            · rw [hce] at hcode_wf hr
              simp only [gateCodeWires_eq, hcode_wf.2, List.length_cons, List.length_nil] at hr
              omega
          rw [wireOfPort_eq_some_iff hlayer]
          have hd : (3 * g + r) / 3 = g := by omega
          have hm : (3 * g + r) % 3 = r := by omega
          refine ⟨by rw [hd]; exact hgl, by simpa only [hd, hm] using hr, ?_⟩
          simp only [hd, hm, List.getD_eq_getElem _ _ hr]
          rfl
        have hport_read : ∀ r < (gateCodeWires layer[g]).length,
            ∀ ht : (gateCodeWires layer[g]).getD r 0 < W,
              readBit y (univPortWireW W D (3 * g + r)) =
                (midDataVec layer y) ⟨(gateCodeWires layer[g]).getD r 0, ht⟩ := by
          intro r hr ht
          have hpw := (portOfWire_eq_some_iff hlayer).mpr (hwp r hr)
          dsimp only [midDataVec]
          rw [hpw]
        rcases hce : layer[g] with ⟨_ | _, t, cs⟩
        · -- Classical gate (`NOT`, `CNOT`, or `Toffoli`)
          have hbH : bH = false := by
            simp [bH, encodeGateFlags_eq, hgl, hce]
          have hpref : nonHPrefix W C ℓ (g + 1) = nonHPrefix W C ℓ g + 1 := by
            simp only [nonHPrefix, Finset.sum_range_succ]
            have : (encodeGateFlags (C.layers.getD ℓ []) g).getD 0 false = false := hbH
            simp only [this, ↓reduceIte]
            omega
          have ht : t < W := by
            rw [hce] at hcode_wf
            exact hcode_wf.2.2 t (List.mem_cons_self ..)
          have hwp0 : wireOfPort layer (3 * g) = some t := by
            simpa [hce, gateCodeWires_eq] using hwp 0 (by simp [hce, gateCodeWires_eq])
          have hcl_g : GateCode.IsClassical W [(false, t, cs)] := by
            intro g' hg'
            rw [List.mem_singleton.mp hg']
            exact ⟨rfl, hce ▸ hcode_wf⟩
          have hstep_eq :
              (Circuit.eval (Circuit.ofCodes W [(false, t, cs)]) φg).ofLp (midDataVec layer y) =
                φg.ofLp (Function.update (midDataVec layer y) ⟨t, ht⟩
                  (readBit y (univPortWireW W D (3 * g)) ^^
                    (bNot || (bCnot && readBit y (univPortWireW W D (3 * g + 1))) ||
                      (bTof && readBit y (univPortWireW W D (3 * g + 1)) &&
                        readBit y (univPortWireW W D (3 * g + 2)))))) := by
            rw [Circuit.eval_ofCodes_apply hcl_g]
            simp only [GateCode.classicalUnrun_cons, GateCode.classicalUnrun_nil]
            refine congrArg (fun z ↦ φg.ofLp z) (funext_readBit fun q ↦ ?_)
            rw [GateCode.readBit_classicalStep, readBit_update]
            by_cases hqt : q = t
            · subst hqt
              simp only [GateCode.target_mk, GateCode.controls_mk, ht, ↓reduceIte,
                readBit_of_lt _ ht]
              have h0 := hport_read 0 (by simp [hce, gateCodeWires_eq])
                (by simpa [hce, gateCodeWires_eq] using ht)
              simp only [hce, gateCodeWires_eq, List.getD_cons_zero, Nat.add_zero] at h0
              rw [← h0]
              congr 1
              rw [hce] at hcode_wf
              rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩
              · simp [bNot, bCnot, bTof, encodeGateFlags_eq, hgl, hce]
              · have hc₁ : c₁ < W := hcode_wf.2.2 c₁ (by simp)
                have h1 := hport_read 1 (by simp [hce, gateCodeWires_eq])
                  (by simpa [hce, gateCodeWires_eq] using hc₁)
                simp only [hce, gateCodeWires_eq, List.getD_cons_succ, List.getD_cons_zero] at h1
                simp [bNot, bCnot, bTof, encodeGateFlags_eq, hgl, hce, h1,
                  readBit_of_lt _ hc₁]
              · have hc₁ : c₁ < W := hcode_wf.2.2 c₁ (by simp)
                have hc₂ : c₂ < W := hcode_wf.2.2 c₂ (by simp)
                have h1 := hport_read 1 (by simp [hce, gateCodeWires_eq])
                  (by simpa [hce, gateCodeWires_eq] using hc₁)
                have h2 := hport_read 2 (by simp [hce, gateCodeWires_eq])
                  (by simpa [hce, gateCodeWires_eq] using hc₂)
                simp only [hce, gateCodeWires_eq, List.getD_cons_succ, List.getD_cons_zero] at h1 h2
                simp [bNot, bCnot, bTof, encodeGateFlags_eq, hgl, hce, h1, h2,
                  readBit_of_lt _ hc₁, readBit_of_lt _ hc₂]
              · exact absurd hcode_wf.1 (by simp)
            · simp [hqt]
          simp only [hbH, Bool.false_eq_true, ↓reduceIte]
          rw [ih (by omega)]
          have hgm_iff : GoodMidAt p D C x ℓ g
              (Function.update (Function.update y
                ⟨univPortWireW W D (3 * g), univPortWireW_lt_width (by omega)⟩
                (readBit y (univPortWireW W D (3 * g)) ^^
                  (bNot || (bCnot && readBit y (univPortWireW W D (3 * g + 1))) ||
                    (bTof && readBit y (univPortWireW W D (3 * g + 1)) &&
                      readBit y (univPortWireW W D (3 * g + 2))))))
                ⟨univHAncWireW W D ℓ g, univHAncWireW_lt_width hℓ hg⟩ false) ↔
              GoodMidAt p D C x ℓ (g + 1) y := by
            rw [hgood_hAnc _ hbH, hgood_port _ (g + 1) (by omega) _ (by simp [hwp0])]
          rw [if_congr hgm_iff rfl rfl]
          by_cases hG : GoodMidAt p D C x ℓ (g + 1) y
          · simp only [hG, ↓reduceIte, hpref, pow_succ]
            rw [midDataVec_update_hAnc hℓ hg hlayer,
              midDataVec_update_port hlayer (by omega) hwp0]
            rw [show ((Circuit.ofCodes W [(false, t, cs)]).eval
              ((Circuit.ofCodes W (layer.take g)).eval φ)).ofLp (midDataVec layer y) =
              φg.ofLp (Function.update (midDataVec layer y) ⟨t, ht⟩
                (readBit y (univPortWireW W D (3 * g)) ^^
                  (bNot || (bCnot && readBit y (univPortWireW W D (3 * g + 1))) ||
                    (bTof && readBit y (univPortWireW W D (3 * g + 1)) &&
                      readBit y (univPortWireW W D (3 * g + 2)))))) from hstep_eq]
            ring
          · simp [hG]
        · -- Hadamard gate `(true, t, [])`
          have ht : t < W := (hce ▸ hcode_wf).1
          have hcs : cs = [] := (hce ▸ hcode_wf).2
          subst hcs
          have hbH : bH = true := by
            simp [bH, encodeGateFlags_eq, hgl, hce]
          have hpref : nonHPrefix W C ℓ (g + 1) = nonHPrefix W C ℓ g := by
            simp only [nonHPrefix, Finset.sum_range_succ]
            have : (encodeGateFlags (C.layers.getD ℓ []) g).getD 0 false = true := hbH
            simp only [this, Bool.true_eq_false, ↓reduceIte, add_zero]
          have hwp0 : wireOfPort layer (3 * g) = some t := by
            simpa [hce, gateCodeWires_eq] using hwp 0 (by simp [hce, gateCodeWires_eq])
          have hgm_eq : ∀ z : Fin (univWidthW W D) → Bool,
              GoodMidAt p D C x ℓ g z ↔
                GoodMidAt p D C x ℓ (g + 1) z := fun z ↦ by
            refine ⟨fun hz ↦ ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1,
              fun ℓ' hℓ' g' hg' hcond ↦ hz.2.2.2.2.2 ℓ' hℓ' g' hg' (by
                rcases hcond with h1 | ⟨h2a, h2b⟩ | h3
                · exact Or.inl h1
                · exact Or.inr (Or.inl ⟨h2a, by omega⟩)
                · exact Or.inr (Or.inr h3))⟩,
              fun hz ↦ ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1,
                fun ℓ' hℓ' g' hg' hcond ↦ hz.2.2.2.2.2 ℓ' hℓ' g' hg' (by
                  rcases hcond with h1 | ⟨rfl, h2⟩ | h3
                  · exact Or.inl h1
                  · by_cases hgg : g' = g
                    · subst hgg; exact Or.inr (Or.inr hbH)
                    · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
                  · exact Or.inr (Or.inr h3))⟩⟩
          simp only [hbH, ↓reduceIte]
          by_cases hG : GoodMidAt p D C x ℓ (g + 1) y
          · have hhAnc0 : readBit y (univHAncWireW W D ℓ g) = false :=
              hG.2.2.2.2.2 ℓ hℓ g hg (Or.inr (Or.inr hbH))
            have hGf : GoodMidAt p D C x ℓ g
                (Function.update y
                  ⟨univPortWireW W D (3 * g), univPortWireW_lt_width (by omega)⟩ false) := by
              rw [hgm_eq, hgood_port _ (g + 1) (by omega) _ (by simp [hwp0])]; exact hG
            have hGt : GoodMidAt p D C x ℓ g
                (Function.update y
                  ⟨univPortWireW W D (3 * g), univPortWireW_lt_width (by omega)⟩ true) := by
              rw [hgm_eq, hgood_port _ (g + 1) (by omega) _ (by simp [hwp0])]; exact hG
            have h0 := hport_read 0 (by simp [hce, gateCodeWires_eq])
              (by simpa [hce, gateCodeWires_eq] using ht)
            simp only [hce, gateCodeWires_eq, List.getD_cons_zero, Nat.add_zero] at h0
            simp only [hhAnc0, hG, ↓reduceIte, ih (by omega), hGf, hGt, hpref]
            rw [midDataVec_update_port hlayer (by omega) hwp0,
              midDataVec_update_port hlayer (by omega) hwp0,
              eval_hadamardCode_apply ht φg (midDataVec layer y), h0]
            ring
          · simp only [hG, ↓reduceIte]
            by_cases hh0 : readBit y (univHAncWireW W D ℓ g) = false
            · simp only [hh0, ↓reduceIte]
              have hGf : ¬GoodMidAt p D C x ℓ g
                  (Function.update y
                    ⟨univPortWireW W D (3 * g), univPortWireW_lt_width (by omega)⟩ false) := by
                rw [hgm_eq, hgood_port _ (g + 1) (by omega) _ (by simp [hwp0])]; exact hG
              have hGt : ¬GoodMidAt p D C x ℓ g
                  (Function.update y
                    ⟨univPortWireW W D (3 * g), univPortWireW_lt_width (by omega)⟩ true) := by
                rw [hgm_eq, hgood_port _ (g + 1) (by omega) _ (by simp [hwp0])]; exact hG
              simp [ih (by omega), hGf, hGt]
            · simp [hh0]
      · -- Unused slot (`g ≥ layer.length`): all flags false, `layer.take (g + 1) = layer.take g`
        have htake : layer.take (g + 1) = layer.take g := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        have hbH : bH = false := by simp [bH, encodeGateFlags_eq, hgl]
        have hbNot : bNot = false := by simp [bNot, encodeGateFlags_eq, hgl]
        have hbCnot : bCnot = false := by simp [bCnot, encodeGateFlags_eq, hgl]
        have hbTof : bTof = false := by simp [bTof, encodeGateFlags_eq, hgl]
        have hpref : nonHPrefix W C ℓ (g + 1) = nonHPrefix W C ℓ g + 1 := by
          simp only [nonHPrefix, Finset.sum_range_succ]
          have : (encodeGateFlags (C.layers.getD ℓ []) g).getD 0 false = false := hbH
          simp only [this, ↓reduceIte]
          omega
        have hupd_id : Function.update y
            ⟨univPortWireW W D (3 * g), univPortWireW_lt_width (by omega)⟩
            (readBit y (univPortWireW W D (3 * g)) ^^ false) = y := by
          rw [Bool.xor_false, readBit_of_lt y (univPortWireW_lt_width (by omega))]
          exact Function.update_eq_self _ y
        simp only [hbH, hbNot, hbCnot, hbTof, Bool.false_and, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte, hupd_id, htake]
        rw [ih (by omega), if_congr (hgood_hAnc y hbH) rfl rfl]
        by_cases hG : GoodMidAt p D C x ℓ (g + 1) y
        · simp only [hG, ↓reduceIte, hpref, pow_succ]
          rw [midDataVec_update_hAnc hℓ hg hlayer]
          ring
        · simp [hG]
  have hlen_le : layer.length ≤ W := length_le_width_of_wellFormedGateLayer hlayer
  simpa only [nonHPrefix_full, List.take_of_length_le hlen_le] using hind W le_rfl y

/-- Exact acceptance-probability soundness of `universalLayeredSimFromW p (2^p) D`: for every
well-formed `LayeredCircuit` `C` with `C.width ≤ 2^p` and `C.depth ≤ D` and every input `x`,
running the universal layered simulator on `encodeGridCircuitFromW p (2^p) D C x` accepts with
exact probability `C.acceptProb x`. -/
theorem acceptProb_universalLayeredSim {p D : ℕ} {C : LayeredCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) (hCw : C.width ≤ 2 ^ p) (hCd : C.depth ≤ D) :
    (universalLayeredSimFromW p (2 ^ p) D).acceptProb (encodeGridCircuitFromW p (2 ^ p) D C x) =
      C.acceptProb x := by
  classical
  let W := 2 ^ p
  let m := univWidthW W D
  let w := encodeGridCircuitFromW p W D C x
  have hWpos : 0 < W := pow_pos (by norm_num) p
  have hwf := (LayeredCircuit.wellFormed_iff _ _).mp hC
  have hwlen : w.length = univInputLenW W D := length_encodeGridCircuitFromW p D C x
  have hinp_le : univInputLenW W D ≤ m := univInputLenW_le_width W D
  have hmpos : 0 < m := by simp only [m, univWidthW_eq, univInputLenW_eq]; omega
  have hlayerW : ∀ ℓ, WellFormedGateLayer W (C.layers.getD ℓ []) := fun ℓ ↦ by
    by_cases hℓ : ℓ < C.layers.length
    · rw [List.getD_eq_getElem _ _ hℓ]
      exact wellFormedGateLayer_mono hCw (hwf.2.2 _ (List.getElem_mem hℓ))
    · rw [List.getD_eq_default _ _ (not_lt.mp hℓ)]
      rw [wellFormedGateLayer_iff]
      simp
  -- Induction on macro-layers `0 .. D`
  have hinv : ∀ ℓ ≤ D, ∀ y : Fin m → Bool,
      (Circuit.run (Circuit.ofCodes m ((List.range ℓ).flatMap (univMacroLayer p W D)).flatten)
        (inputState m w)).ofLp y =
      if GoodBefore p D C x ℓ y then
        (((Real.sqrt 2)⁻¹ : ℝ) ^ (nonHCount W C ℓ) : ℂ) *
          (Circuit.run (Circuit.ofCodes W (C.layers.take ℓ).flatten) (inputState W x)).ofLp
            (dataVec y)
      else 0 := by
    intro ℓ hℓD
    induction ℓ with
    | zero =>
      intro y
      simp only [List.range_zero, List.flatMap_nil, List.flatten_nil, List.take_zero,
        Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, nonHCount, Finset.range_zero,
        Finset.sum_empty, pow_zero, one_mul, ket_apply]
      by_cases hy : y = inputState m w
      · subst hy
        have hgb : GoodBefore p D C x 0 (inputState m w) := by
          refine ⟨fun q hq1 hq2 ↦ ?_, fun q hq1 hq2 ↦ ?_, fun ℓ' hℓ' g hg _ ↦ ?_⟩
          · rw [readBit_inputState (by rw [hwlen]; exact hinp_le)]
          · rw [readBit_inputState_of_le (by rw [hwlen]; exact hq1)]
          · rw [readBit_inputState_of_le (by
              rw [hwlen]; simp only [W]; simp only [univHAncWireW_eq]; omega)]
        have hdv : dataVec (inputState m w) = inputState W x := by
          funext i
          dsimp only [dataVec]
          rw [readBit_inputState (by rw [hwlen]; exact hinp_le)]
          exact getD_encodeGridCircuitFromW_data C x i.isLt
        simp [hgb, hdv]
      · simp only [hy, ↓reduceIte]
        by_cases hgb : GoodBefore p D C x 0 y
        · simp only [hgb, ↓reduceIte]
          have hne : dataVec y ≠ inputState W x := by
            intro hdv
            apply hy
            refine funext_readBit fun q ↦ ?_
            rw [readBit_inputState (by rw [hwlen]; exact hinp_le)]
            by_cases hqW : q < W
            · have := congrFun hdv ⟨q, hqW⟩
              simp only [dataVec, inputState] at this
              rw [this, getD_encodeGridCircuitFromW_data C x hqW]
            · by_cases hqin : q < univInputLenW W D
              · exact hgb.1 q (not_lt.mp hqW) hqin
              · rw [List.getD_eq_default _ _ (by rw [hwlen]; omega)]
                by_cases hqh : q < univHAncWireW W D 0 0
                · exact hgb.2.1 q (not_lt.mp hqin) hqh
                · by_cases hqm : q < m
                  · let off := q - univHAncWireW W D 0 0
                    have hoff : off < D * W := by
                      dsimp only [m, off] at hqm ⊢
                      simp only [univWidthW_eq, univHAncWireW_eq] at hqm hqh ⊢
                      omega
                    have hℓ' : off / W < D := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                    have hg' : off % W < W := Nat.mod_lt off hWpos
                    have hqeq : q = univHAncWireW W D (off / W) (off % W) := by
                      have hdm : (off / W) * W + off % W = off := by
                        rw [mul_comm]; exact Nat.div_add_mod off W
                      have h0 : univHAncWireW W D (off / W) (off % W) =
                          univHAncWireW W D 0 0 + ((off / W) * W + off % W) := by
                        simp only [univHAncWireW_eq]; omega
                      rw [h0, hdm]; dsimp only [off]; omega
                    rw [hqeq]
                    exact hgb.2.2 (off / W) hℓ' (off % W) hg' (Or.inl (Nat.zero_le _))
                  · exact readBit_of_le y (not_lt.mp hqm)
          simp [hne]
        · simp [hgb]
    | succ ℓ ih =>
      intro y
      have hℓ : ℓ < D := by omega
      have htake_eq : (C.layers.take (ℓ + 1)).flatten =
          (C.layers.take ℓ).flatten ++ C.layers.getD ℓ [] := by
        by_cases hlt : ℓ < C.layers.length
        · rw [List.take_succ_eq_append_getElem hlt, List.flatten_append, List.flatten_singleton,
            List.getD_eq_getElem _ _ hlt]
        · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
            List.getD_eq_default _ _ (not_lt.mp hlt), List.append_nil]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatten_append,
        Circuit.run, Circuit.ofCodes_append, Circuit.eval_append, htake_eq, Circuit.run,
        Circuit.ofCodes_append, Circuit.eval_append]
      set ψℓ := Circuit.run (Circuit.ofCodes m
        ((List.range ℓ).flatMap (univMacroLayer p W D)).flatten) (inputState m w)
      set φℓ := Circuit.run (Circuit.ofCodes W (C.layers.take ℓ).flatten) (inputState W x)
      simp only [univMacroLayer_eq, List.flatten_append, Circuit.ofCodes_append,
        Circuit.eval_append]
      have hcl_rt := isClassical_univRouteLayers (p := p) (D := D) hℓ
      have hcl_rev : GateCode.IsClassical m
          ((univRouteLayers p W D ℓ).reverse.map List.reverse).flatten := by
        rw [flatten_reverse_map_reverse]
        intro g hg; exact hcl_rt g (List.mem_reverse.mp hg)
      -- Step 1: Forward route `univRouteLayers`
      have hstep1 : ∀ z : Fin m → Bool,
          (Circuit.eval (Circuit.ofCodes m (univRouteLayers p W D ℓ).flatten) ψℓ).ofLp z =
          if GoodMidAt p D C x ℓ 0 z then
            (((Real.sqrt 2)⁻¹ : ℝ) ^ (nonHCount W C ℓ) : ℂ) *
              φℓ.ofLp (midDataVec (C.layers.getD ℓ []) z)
          else 0 := by
        intro z
        rw [Circuit.eval_ofCodes_apply hcl_rt, ih (by omega)]
        by_cases hmz : GoodMidAt p D C x ℓ 0 z
        · have hmb := routing_goodMid_to_goodBefore hℓ x (hlayerW ℓ) hmz
          have hun : GateCode.classicalUnrun (univRouteLayers p W D ℓ).flatten z =
              unrouteVec (C.layers.getD ℓ []) z := by
            conv_lhs => rw [← hmb.2]
            exact GateCode.classicalUnrun_classicalRun hcl_rt _
          rw [hun, ite_eq_left hmb.1, ite_eq_left hmz, dataVec_unrouteVec]
        · rw [ite_eq_right hmz]
          have hnb : ¬GoodBefore p D C x ℓ
              (GateCode.classicalUnrun (univRouteLayers p W D ℓ).flatten z) := by
            intro hb
            have hmb := (routing_goodBefore_to_goodMid hℓ x (hlayerW ℓ) hb).1
            rw [GateCode.classicalRun_classicalUnrun hcl_rt] at hmb
            exact hmz hmb
          rw [ite_eq_right hnb]
      -- Step 2: Parallel execution `univExecLayers`
      -- Step 3: Unroute `rt.reverse.map List.reverse`
      rw [Circuit.eval_ofCodes_apply hcl_rev, flatten_reverse_map_reverse,
        classicalUnrun_reverse_eq_classicalRun]
      have hstep2 := eval_univExecLayers hℓ x (hlayerW ℓ) φℓ _ hstep1
        (GateCode.classicalRun (univRouteLayers p W D ℓ).flatten y)
      dsimp only [W, m, ψℓ, φℓ, Circuit.run] at hstep2 ⊢
      rw [hstep2]
      rw [if_congr (routing_goodBefore_succ_iff hℓ x (hlayerW ℓ) y).symm rfl rfl]
      by_cases hy : GoodBefore p D C x (ℓ + 1) y
      · simp only [hy, ↓reduceIte, midDataVec_classicalRun_univRouteLayers hℓ x (hlayerW ℓ) hy]
      · simp [hy]
  -- Evaluate `acceptProb` at `ℓ = D` by summing over free non-Hadamard ancillas
  rw [← acceptProb_of_width_le hC hCw, LayeredCircuit.acceptProb_eq,
    Cslib.Quantum.acceptProb, Cslib.Quantum.acceptProb, measureProb, measureProb]
  have htakeD : C.layers.take D = C.layers := by
    rw [LayeredCircuit.depth_eq] at hCd
    exact List.take_of_length_le hCd
  have hpsiD : ∀ y : Fin m → Bool,
      (Circuit.run (Circuit.ofCodes m (universalLayeredSimFromW p W D).layers.flatten)
        (inputState m w)).ofLp y =
      if GoodBefore p D C x D y then
        (((Real.sqrt 2)⁻¹ : ℝ) ^ (nonHCount W C D) : ℂ) *
          (Circuit.run (Circuit.ofCodes W C.layers.flatten) (inputState W x)).ofLp (dataVec y)
      else 0 := by
    intro y
    simpa only [universalLayeredSimFromW_eq, htakeD] using hinv D le_rfl y
  -- Identify the free `hAnc` wire indices `S : Finset (Fin m)`
  let freeSlots : Finset (ℕ × ℕ) :=
    ((Finset.range D) ×ˢ (Finset.range W)).filter fun sg ↦
      (encodeGateFlags (C.layers.getD sg.1 []) sg.2).getD 0 false = false
  have hcard_free : freeSlots.card = nonHCount W C D := by
    simp only [freeSlots, nonHCount, Finset.card_filter, Finset.sum_product]
  let hAncEmb : (ℕ × ℕ) → ℕ := fun sg ↦ univHAncWireW W D sg.1 sg.2
  let freeWires : Finset (Fin m) :=
    Finset.univ.filter fun q : Fin m ↦
      ∃ ℓ' < D, ∃ g < W, (encodeGateFlags (C.layers.getD ℓ' []) g).getD 0 false = false ∧
        q.val = univHAncWireW W D ℓ' g
  have hcard_wires : freeWires.card = nonHCount W C D := by
    rw [← hcard_free]
    symm
    refine Finset.card_bij
      (fun sg hsg ↦ ⟨univHAncWireW W D sg.1 sg.2,
        univHAncWireW_lt_width (Finset.mem_range.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hsg).1).1)
          (Finset.mem_range.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hsg).1).2)⟩)
      (fun sg hsg ↦ by
        rcases Finset.mem_filter.mp hsg with ⟨hprod, hfl⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sg.1, Finset.mem_range.mp h1,
          sg.2, Finset.mem_range.mp h2, hfl, rfl⟩)
      (fun sg₁ hsg₁ sg₂ hsg₂ heq ↦ by
        have hv := congrArg Fin.val heq
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hsg₁).1 with ⟨_, hg₁⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hsg₂).1 with ⟨_, hg₂⟩
        have hg₁' := Finset.mem_range.mp hg₁; have hg₂' := Finset.mem_range.mp hg₂
        simp only [univHAncWireW_eq] at hv
        have hsum : W * sg₁.1 + sg₁.2 = W * sg₂.1 + sg₂.2 := by nlinarith
        have h1 := congrArg (· / W) hsum
        have h2 := congrArg (· % W) hsum
        rw [Nat.mul_add_div hWpos, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hg₁',
          Nat.div_eq_of_lt hg₂', add_zero, add_zero] at h1
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hg₁',
          Nat.mod_eq_of_lt hg₂'] at h2
        exact Prod.ext h1 h2)
      (fun q hq ↦ by
        rcases (Finset.mem_filter.mp hq).2 with ⟨ℓ', hℓ', g, hg, hfl, hv⟩
        exact ⟨(ℓ', g), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hℓ', Finset.mem_range.mpr hg⟩, hfl⟩, Fin.ext hv.symm⟩)
  -- Bijection between `{y ∈ accepting m | GoodBefore D y}` and `accepting W ×ˢ (freeWires → Bool)`
  let mkY (d : Fin W → Bool) (h : freeWires → Bool) : Fin m → Bool := fun q ↦
    if hqW : q.val < W then d ⟨q.val, hqW⟩
    else if q.val < univInputLenW W D then w.getD q.val false
    else if hqf : q ∈ freeWires then h ⟨q, hqf⟩
    else false
  let projH (y : Fin m → Bool) : freeWires → Bool := fun q ↦ y q.1
  let goodAcc : Finset (Fin m → Bool) :=
    (accepting m).filter (fun y ↦ GoodBefore p D C x D y)
  have hsum_eq :
      ∑ y ∈ accepting m,
        ‖(Circuit.run (Circuit.ofCodes m (universalLayeredSimFromW p W D).layers.flatten)
          (inputState m w)).ofLp y‖ ^ 2 =
      ∑ y ∈ goodAcc,
        ((2 : ℝ)⁻¹ ^ (nonHCount W C D)) *
          ‖(Circuit.run (Circuit.ofCodes W C.layers.flatten) (inputState W x)).ofLp
            (dataVec y)‖ ^ 2 := by
    dsimp only [goodAcc]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hpsiD y]
    split_ifs with hG
    · rw [norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← pow_mul, mul_comm (nonHCount W C D) 2, pow_mul, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp
  change ∑ y ∈ accepting m,
      ‖(Circuit.run (Circuit.ofCodes m (universalLayeredSimFromW p W D).layers.flatten)
        (inputState m w)).ofLp y‖ ^ 2 = _
  rw [hsum_eq]
  have hbij :
      ∑ y ∈ goodAcc,
        ((2 : ℝ)⁻¹ ^ (nonHCount W C D)) *
          ‖(Circuit.run (Circuit.ofCodes W C.layers.flatten) (inputState W x)).ofLp
            (dataVec y)‖ ^ 2 =
      ∑ dh ∈ (accepting W) ×ˢ (Finset.univ : Finset (freeWires → Bool)),
        ((2 : ℝ)⁻¹ ^ (nonHCount W C D)) *
          ‖(Circuit.run (Circuit.ofCodes W C.layers.flatten) (inputState W x)).ofLp dh.1‖ ^ 2 := by
    refine Finset.sum_nbij' (fun y ↦ (dataVec y, projH y)) (fun dh ↦ mkY dh.1 dh.2)
      (fun y hy ↦ ?_) (fun dh hdh ↦ ?_) (fun y hy ↦ ?_) (fun dh _ ↦ ?_) (fun y _ ↦ rfl)
    · rcases Finset.mem_filter.mp hy with ⟨hyacc, _⟩
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      rw [mem_accepting hWpos]; rw [mem_accepting hmpos] at hyacc
      simp only [dataVec, readBit_of_lt _ hmpos, hyacc]
    · rcases Finset.mem_product.mp hdh with ⟨hdacc, _⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [mem_accepting hmpos]; rw [mem_accepting hWpos] at hdacc
        simp only [mkY, hWpos, ↓reduceDIte, hdacc]
      · intro q hq1 hq2
        have hq1' : W ≤ q := hq1
        have hq2' : q < univInputLenW W D := hq2
        rw [readBit_of_lt _ (lt_of_lt_of_le hq2' hinp_le)]
        simp only [mkY, show ¬q < W by omega, hq2', ↓reduceDIte, ↓reduceIte]
        rfl
      · intro q hq1 hq2
        have hq1' : univInputLenW W D ≤ q := hq1
        have hq2' : q < univHAncWireW W D 0 0 := hq2
        have hqm : q < m := lt_of_lt_of_le hq2' (by
          simp only [m]; simp only [univWidthW_eq, univHAncWireW_eq]; omega)
        rw [readBit_of_lt _ hqm]
        have hnotf : (⟨q, hqm⟩ : Fin m) ∉ freeWires := by
          intro hf
          rcases (Finset.mem_filter.mp hf).2 with ⟨ℓ', _, g, _, _, hv⟩
          simp only [univHAncWireW_eq] at hq2' hv; omega
        simp only [mkY, show ¬q < W by simp only [univInputLenW_eq] at hq1'; omega,
          show ¬q < univInputLenW W D by omega, hnotf, ↓reduceDIte, ↓reduceIte]
      · intro ℓ' hℓ' g hg hcond
        have hqm : univHAncWireW W D ℓ' g < m := univHAncWireW_lt_width hℓ' hg
        rw [readBit_of_lt _ hqm]
        have hnotf : (⟨univHAncWireW W D ℓ' g, hqm⟩ : Fin m) ∉ freeWires := by
          intro hf
          rcases (Finset.mem_filter.mp hf).2 with ⟨ℓ'', hℓ'', g'', hg'', hfl, hv⟩
          simp only [univHAncWireW_eq] at hv
          have hsum : W * ℓ' + g = W * ℓ'' + g'' := by nlinarith
          have h1 := congrArg (· / W) hsum
          have h2 := congrArg (· % W) hsum
          rw [Nat.mul_add_div hWpos, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hg,
            Nat.div_eq_of_lt hg'', add_zero, add_zero] at h1
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hg,
            Nat.mod_eq_of_lt hg''] at h2
          subst h1 h2
          rcases hcond with hle | htrue
          · omega
          · exact Bool.false_ne_true (hfl.symm.trans htrue)
        have h1 : ¬univHAncWireW W D ℓ' g < W := by
          simp only [univHAncWireW_eq, univInputLenW_eq]; omega
        have h2 : ¬univHAncWireW W D ℓ' g < univInputLenW W D := by
          simp only [univHAncWireW_eq]; omega
        simp only [mkY, h1, h2, hnotf, ↓reduceDIte, ↓reduceIte]
    · rcases Finset.mem_filter.mp hy with ⟨_, hgb⟩
      funext q
      simp only [mkY]
      by_cases hqW : q.val < W
      · simp only [hqW, ↓reduceDIte, dataVec, readBit_of_lt _ q.isLt]
      · simp only [hqW, ↓reduceDIte]
        by_cases hqin : q.val < univInputLenW W D
        · simp only [hqin, ↓reduceIte]
          have h1 := hgb.1 q.val (not_lt.mp hqW) hqin
          rw [readBit_of_lt _ q.isLt] at h1
          exact h1.symm
        · simp only [hqin, ↓reduceIte]
          by_cases hqf : q ∈ freeWires
          · simp only [hqf, ↓reduceDIte, projH]
          · simp only [hqf, ↓reduceDIte]
            by_cases hqh : q.val < univHAncWireW W D 0 0
            · have h1 := hgb.2.1 q.val (not_lt.mp hqin) hqh
              rw [readBit_of_lt _ q.isLt] at h1
              exact h1.symm
            · let off := q.val - univHAncWireW W D 0 0
              have hoff : off < D * W := by
                have hqlt := q.isLt
                dsimp only [m, off] at hqlt ⊢
                simp only [univWidthW_eq, univHAncWireW_eq] at hqlt hqh ⊢
                omega
              have hℓ' : off / W < D := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
              have hg' : off % W < W := Nat.mod_lt off hWpos
              have hqeq : q.val = univHAncWireW W D (off / W) (off % W) := by
                have hdm : (off / W) * W + off % W = off := by
                  rw [mul_comm]; exact Nat.div_add_mod off W
                have h0 : univHAncWireW W D (off / W) (off % W) =
                    univHAncWireW W D 0 0 + ((off / W) * W + off % W) := by
                  simp only [univHAncWireW_eq]; omega
                rw [h0, hdm]; dsimp only [off]; omega
              have hfl : (encodeGateFlags (C.layers.getD (off / W) []) (off % W)).getD 0 false =
                  true := by
                by_contra hnt
                have hfl0 : (encodeGateFlags (C.layers.getD (off / W) []) (off % W)).getD 0 false =
                    false := by cases h : (encodeGateFlags _ _).getD 0 false <;> simp_all
                exact hqf (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, off / W, hℓ', off % W, hg', hfl0, hqeq⟩)
              have h1 := hgb.2.2 (off / W) hℓ' (off % W) hg' (Or.inr hfl)
              rw [← hqeq, readBit_of_lt _ q.isLt] at h1
              exact h1.symm
    · ext i
      · have hilt : i.val < m := lt_of_lt_of_le i.isLt
          (by simp only [m]; simp only [univWidthW_eq, univInputLenW_eq]; omega)
        dsimp only [dataVec]
        rw [readBit_of_lt _ hilt]
        simp only [mkY, i.isLt, ↓reduceDIte]
      · rcases i with ⟨q, hqf⟩
        rcases (Finset.mem_filter.mp hqf).2 with ⟨ℓ', _, g, _, _, hv⟩
        have h1 : ¬q.val < W := by
          rw [hv]; simp only [univHAncWireW_eq, univInputLenW_eq]; omega
        have h2 : ¬q.val < univInputLenW W D := by
          rw [hv]; simp only [univHAncWireW_eq]; omega
        simp only [projH, mkY, h1, h2, hqf, ↓reduceDIte, ↓reduceIte]
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    hcard_wires, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]

end Papers.arxiv_2608_19158
