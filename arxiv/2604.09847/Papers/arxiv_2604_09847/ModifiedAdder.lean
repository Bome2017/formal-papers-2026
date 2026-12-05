module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Sun, Anton Borissov, "A
   Logarithmic-Depth Quantum Multiplier", arXiv:2604.09847, https://arxiv.org/abs/2604.09847.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09847.CarryProp
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modified Shifted QCLA (`Add_d`)

This module formalizes the three-stage modified quantum carry-lookahead adder from Section 2.4.1
of Sun and Borissov (`arXiv:2604.09847`), computing `aL + 2 ^ sL * aR` into a clean output
register without operating on redundant leading or trailing zeros:

1. `suffixCopyLayer`: copies the least significant `sL` bits of `L` to `O` in a single pure-CNOT
   layer executed in parallel with the overlapping QCLA.
2. `modifiedAdderStage12`: runs `suffixCopyLayer` in parallel with `qclaCircuit` on the
   overlapping `n`-bit (or `(n - 1)`-bit at level 1) region, storing the carry-out in `c`.
3. `modifiedAdderStage3`: propagates the carry `c` across the upper `sR` bits of `R` (via
   `carryPropCircuit` when `sR ≥ 2`, a 5-layer carry-add at level 1, or empty when `sR = 1` at
   levels `d ≥ 2`), automatically uncomputing `c` back to `false`.

## Main definitions

* `Papers.arxiv_2604_09847.regLen`: bit-width `if s = 1 then n else n + s` of a tree node
  covering `s` partial products.
* `Papers.arxiv_2604_09847.suffixCopyLayer`: parallel CNOT layer copying the lower `sL` bits.
* `Papers.arxiv_2604_09847.modifiedAdderStage12`,
  `Papers.arxiv_2604_09847.modifiedAdderStage3`,
  `Papers.arxiv_2604_09847.modifiedAdderCircuit`: the three-stage modified shifted QCLA.

## Main results

* `Papers.arxiv_2604_09847.modifiedAdderCircuit_valid`,
  `Papers.arxiv_2604_09847.modifiedAdderCircuit_exec`: validity and exact shifted-addition
  correctness (`readReg y O = readReg x L + 2 ^ sL * readReg x R`) with full restoration of `L`,
  `R`, `c`, and `anc`.
* `Papers.arxiv_2604_09847.modifiedAdderStage12_depth_le`,
  `Papers.arxiv_2604_09847.modifiedAdderStage12_hasToffoli_eq_false`,
  `Papers.arxiv_2604_09847.modifiedAdderStage3_depth_le`,
  `Papers.arxiv_2604_09847.modifiedAdderStage3_hasToffoli_eq_false`,
  `Papers.arxiv_2604_09847.modifiedAdderCircuit_toffoliCount_le`,
  `Papers.arxiv_2604_09847.modifiedAdderCircuit_gateCount_le`: depth, Toffoli-layer,
  Toffoli-count, and gate-count bounds matching Section 2.4.1.
-/

public section

namespace Papers.arxiv_2604_09847

open Cslib.Quantum

private theorem getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Bit-width of a partial-sum register covering `s` partial products in an `n`-bit multiplier:
`n` qubits for a single leaf partial product (`s = 1`), and `n + s` qubits for any combined node
(`s ≥ 2`). -/
def regLen (n s : ℕ) : ℕ := if s = 1 then n else n + s

@[simp] theorem regLen_one (n : ℕ) : regLen n 1 = n := by rfl

theorem regLen_of_ne_one {n s : ℕ} (hs : s ≠ 1) : regLen n s = n + s := by
  simp [regLen, hs]

/-- Single pure-CNOT layer implementing `suffix_copying` (Stage 1 of Section 2.4.1): copies the
lowest `sL` bits of `L` into the lowest `sL` bits of `O`. -/
def suffixCopyLayer (sL : ℕ) (L O : List ℕ) : RevLayer :=
  (List.range sL).map fun i => RevGate.cnot (L.getD i 0) (O.getD i 0)

theorem suffixCopyLayer_hasToffoli (sL : ℕ) (L O : List ℕ) :
    RevLayer.hasToffoli (suffixCopyLayer sL L O) = false :=
  RevLayer.hasToffoli_eq_false_of_forall fun g hg => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
    exact RevGate.isToffoli_cnot _ _

/-- Stages 1 and 2 of the modified QCLA (`suffix_copying` in parallel with `overlapping_sum`). -/
def modifiedAdderStage12 (n sL sR : ℕ) (L R O : List ℕ) (c : ℕ) (anc : List ℕ) :
    LayeredCircuit :=
  if sL = 1 then
    LayeredCircuit.parTwo [suffixCopyLayer 1 L O]
      (qclaCircuit (n - 1) (L.drop 1) (R.take (n - 1))
        ((O.drop 1).take (n - 1) ++ [c]) anc)
  else if sR = 1 then
    LayeredCircuit.parTwo [suffixCopyLayer sL L O]
      (qclaCircuit n (L.drop sL) R (O.drop sL) anc)
  else
    LayeredCircuit.parTwo [suffixCopyLayer sL L O]
      (qclaCircuit n (L.drop sL) (R.take n) ((O.drop sL).take n ++ [c]) anc)

/-- Stage 3 of the modified QCLA (`carry_propagation` + carry uncomputation). -/
def modifiedAdderStage3 (n sL sR : ℕ) (R O : List ℕ) (c : ℕ) (anc : List ℕ) : LayeredCircuit :=
  if sL = 1 then
    let r := R.getD (n - 1) 0
    let o0 := O.getD n 0
    let o1 := O.getD (n + 1) 0
    [ [RevGate.toffoli r c o1],
      [RevGate.cnot r o0],
      [RevGate.cnot c o0],
      [RevGate.cnot r c],
      [RevGate.cnot o0 c] ]
  else if sR = 1 then
    []
  else
    carryPropCircuit sR (R.drop n) c (O.drop (sL + n)) anc

/-- Full three-stage modified shifted QCLA (`Add_d` in Section 2.4.1). -/
def modifiedAdderCircuit (n sL sR : ℕ) (L R O : List ℕ) (c : ℕ) (anc : List ℕ) :
    LayeredCircuit :=
  modifiedAdderStage12 n sL sR L R O c anc ++ modifiedAdderStage3 n sL sR R O c anc

private theorem suffixCopyLayer_wires_subset {sL : ℕ} {L O : List ℕ}
    (hL : sL ≤ L.length) (hO : sL ≤ O.length) :
    ∀ w ∈ RevLayer.wires (suffixCopyLayer sL L O), w ∈ L.take sL ++ O.take sL := by
  intro w hw
  rw [RevLayer.mem_wires_iff] at hw
  obtain ⟨g, hg, hgw⟩ := hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hilt := List.mem_range.mp hi
  simp only [RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hgw
  rcases hgw with h | h <;> rw [h]
  · refine List.mem_append_right _ ?_
    have hiO : i < (O.take sL).length := by simp; omega
    have hmem : (O.take sL)[i]'hiO ∈ O.take sL := List.getElem_mem hiO
    rw [getD_eq O 0 (by omega)]
    simpa [List.getElem_take] using hmem
  · refine List.mem_append_left _ ?_
    have hiL : i < (L.take sL).length := by simp; omega
    have hmem : (L.take sL)[i]'hiL ∈ L.take sL := List.getElem_mem hiL
    rw [getD_eq L 0 (by omega)]
    simpa [List.getElem_take] using hmem

private theorem nodup_take_drop_disj {l : List ℕ} (h : l.Nodup) (k : ℕ) :
    ∀ a ∈ l.take k, ∀ b ∈ l.drop k, a ≠ b := by
  have h1 : (l.take k ++ l.drop k).Nodup := by rwa [List.take_append_drop]
  exact (List.nodup_append.mp h1).2.2

/-- Shared helper proving that `suffixCopyLayer k L O` is wire-disjoint from any `qclaCircuit`
operating inside `L.drop k`, `R`, `O.drop k ++ [c]`, and `anc`. -/
private theorem suffix_qcla_disj {k m : ℕ} {L R O anc B Z : List ℕ} {c : ℕ}
    (hkL : k ≤ L.length) (hkO : k ≤ O.length) (hnd : (L ++ R ++ O ++ [c] ++ anc).Nodup)
    (hA : (L.drop k).length = m) (hB : B.length = m) (hZ : Z.length = m + 1)
    (hanc : draperAncCount m ≤ anc.length)
    (hBR : ∀ w ∈ B, w ∈ R) (hZOc : ∀ w ∈ Z, w ∈ O.drop k ++ [c]) :
    ∀ w ∈ LayeredCircuit.wires [suffixCopyLayer k L O],
      w ∉ LayeredCircuit.wires (qclaCircuit m (L.drop k) B Z anc) := by
  have ⟨hndLROc, _, hdisjLROc_Anc⟩ := List.nodup_append.mp hnd
  have ⟨hndLRO, _, hdisjLRO_c⟩ := List.nodup_append.mp hndLROc
  have ⟨hndLR, hndO, hdisjLR_O⟩ := List.nodup_append.mp hndLRO
  have ⟨hndL, _, hdisjL_R⟩ := List.nodup_append.mp hndLR
  intro w hw1 hw2
  simp only [LayeredCircuit.wires_cons, LayeredCircuit.wires_nil, List.append_nil] at hw1
  have h1s := suffixCopyLayer_wires_subset hkL hkO w hw1
  have h2s := qclaCircuit_wires_subset hA hB hZ hanc w hw2
  simp only [List.mem_append] at h1s h2s
  rcases h1s with hwL | hwO
  · rcases h2s with (((h1' | h2') | h3') | h4')
    · exact nodup_take_drop_disj hndL k w hwL w h1' rfl
    · exact hdisjL_R w (List.mem_of_mem_take hwL) w (hBR w h2') rfl
    · rcases List.mem_append.mp (hZOc w h3') with hwOd | hwc
      · exact hdisjLR_O w (List.mem_append_left _ (List.mem_of_mem_take hwL)) w
          (List.mem_of_mem_drop hwOd) rfl
      · exact hdisjLRO_c w (List.mem_append_left _ (List.mem_append_left _
          (List.mem_of_mem_take hwL))) w hwc rfl
    · exact hdisjLROc_Anc w (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_of_mem_take hwL)))) w h4' rfl
  · rcases h2s with (((h1' | h2') | h3') | h4')
    · exact hdisjLR_O w (List.mem_append_left _ (List.mem_of_mem_drop h1')) w
        (List.mem_of_mem_take hwO) rfl
    · exact hdisjLR_O w (List.mem_append_right _ (hBR w h2')) w (List.mem_of_mem_take hwO) rfl
    · rcases List.mem_append.mp (hZOc w h3') with hwOd | hwc
      · exact nodup_take_drop_disj hndO k w hwO w hwOd rfl
      · exact hdisjLRO_c w (List.mem_append_right _ (List.mem_of_mem_take hwO)) w hwc rfl
    · exact hdisjLROc_Anc w (List.mem_append_left _ (List.mem_append_right _
        (List.mem_of_mem_take hwO))) w h4' rfl

private theorem sub_qcla_nodup {L R O anc A B Z : List ℕ} {c : ℕ}
    (hnd : (L ++ R ++ O ++ [c] ++ anc).Nodup)
    (hA' : A.Nodup) (hB' : B.Nodup) (hZ' : Z.Nodup)
    (hAL : ∀ w ∈ A, w ∈ L) (hBR : ∀ w ∈ B, w ∈ R) (hZOc : ∀ w ∈ Z, w ∈ O ++ [c]) :
    (A ++ B ++ Z ++ anc).Nodup := by
  have ⟨hndLROc, hndAnc, hdisjLROc_Anc⟩ := List.nodup_append.mp hnd
  have ⟨hndLRO, _, hdisjLRO_c⟩ := List.nodup_append.mp hndLROc
  have ⟨hndLR, _, hdisjLR_O⟩ := List.nodup_append.mp hndLRO
  have ⟨_, _, hdisjL_R⟩ := List.nodup_append.mp hndLR
  have hAB : (A ++ B).Nodup := List.nodup_append.mpr ⟨hA', hB', fun a ha b hb =>
    hdisjL_R a (hAL a ha) b (hBR b hb)⟩
  have hABZ : (A ++ B ++ Z).Nodup := List.nodup_append.mpr ⟨hAB, hZ', fun a ha z hz => by
    have haLR : a ∈ L ++ R := by
      rcases List.mem_append.mp ha with h1' | h2'
      · exact List.mem_append_left _ (hAL a h1')
      · exact List.mem_append_right _ (hBR a h2')
    rcases List.mem_append.mp (hZOc z hz) with hzO | hzc
    · exact hdisjLR_O a haLR z hzO
    · exact hdisjLRO_c a (List.mem_append_left _ haLR) z hzc⟩
  refine List.nodup_append.mpr ⟨hABZ, hndAnc, fun a ha b hb => hdisjLROc_Anc a ?_ b hb⟩
  rcases List.mem_append.mp ha with hAB' | hZ'
  · rcases List.mem_append.mp hAB' with hA'' | hB''
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hAL a hA'')))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (hBR a hB'')))
  · rcases List.mem_append.mp (hZOc a hZ') with haO | hac
    · exact List.mem_append_left _ (List.mem_append_right _ haO)
    · exact List.mem_append_right _ hac

theorem modifiedAdderStage12_wires_subset {n sL sR : ℕ} {L R O anc : List ℕ} {c : ℕ}
    (hn : 2 ≤ n) (hsL : 1 ≤ sL) (hsR : 1 ≤ sR) (h1 : sL = 1 → sR = 1)
    (hL : L.length = regLen n sL) (hR : R.length = regLen n sR) (hO : O.length = n + sL + sR)
    (hanc : draperAncCount n ≤ anc.length) :
    ∀ w ∈ LayeredCircuit.wires (modifiedAdderStage12 n sL sR L R O c anc),
      w ∈ L ++ R ++ O ++ [c] ++ anc := by
  intro w hw
  unfold modifiedAdderStage12 at hw
  split_ifs at hw with hL1 hR1
  · have hR1' : sR = 1 := h1 hL1
    subst hL1; subst hR1'
    simp only [regLen, ↓reduceIte] at hL hR
    rcases LayeredCircuit.wires_parTwo_subset _ _ w hw with h1w | h2w
    · simp only [LayeredCircuit.wires_cons, LayeredCircuit.wires_nil, List.append_nil] at h1w
      have hsub := suffixCopyLayer_wires_subset (by omega) (by omega) w h1w
      rcases List.mem_append.mp hsub with hLm | hOm
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_of_mem_take hLm))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_of_mem_take hOm)))
    · have hanc' : draperAncCount (n - 1) ≤ anc.length :=
        le_trans (draperAncCount_mono (by omega)) hanc
      have hsub := qclaCircuit_wires_subset (m := n - 1) (by simp; omega) (by simp; omega)
        (by simp; omega) hanc' w h2w
      simp only [List.mem_append] at hsub ⊢
      rcases hsub with (((h1' | h2') | (h3' | h4')) | h5')
      · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop h1'))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_of_mem_take h2'))))
      · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h3'))))
      · exact Or.inl (Or.inr h4')
      · exact Or.inr h5'
  · subst hR1
    simp only [regLen, hL1, ↓reduceIte] at hL hR
    rcases LayeredCircuit.wires_parTwo_subset _ _ w hw with h1w | h2w
    · simp only [LayeredCircuit.wires_cons, LayeredCircuit.wires_nil, List.append_nil] at h1w
      have hsub := suffixCopyLayer_wires_subset (by omega) (by omega) w h1w
      rcases List.mem_append.mp hsub with hLm | hOm
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_of_mem_take hLm))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_of_mem_take hOm)))
    · have hsub := qclaCircuit_wires_subset (m := n) (by simp; omega) hR
        (by simp; omega) hanc w h2w
      simp only [List.mem_append] at hsub ⊢
      rcases hsub with (((h1' | h2') | h3') | h4')
      · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop h1'))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2')))
      · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop h3')))
      · exact Or.inr h4'
  · simp only [regLen, hL1, hR1, ↓reduceIte] at hL hR
    rcases LayeredCircuit.wires_parTwo_subset _ _ w hw with h1w | h2w
    · simp only [LayeredCircuit.wires_cons, LayeredCircuit.wires_nil, List.append_nil] at h1w
      have hsub := suffixCopyLayer_wires_subset (by omega) (by omega) w h1w
      rcases List.mem_append.mp hsub with hLm | hOm
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_of_mem_take hLm))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_of_mem_take hOm)))
    · have hsub := qclaCircuit_wires_subset (m := n) (by simp; omega) (by simp; omega)
        (by simp; omega) hanc w h2w
      simp only [List.mem_append] at hsub ⊢
      rcases hsub with (((h1' | h2') | (h3' | h4')) | h5')
      · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop h1'))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_of_mem_take h2'))))
      · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h3'))))
      · exact Or.inl (Or.inr h4')
      · exact Or.inr h5'

theorem modifiedAdderStage3_wires_subset {n sL sR : ℕ} {L R O anc : List ℕ} {c : ℕ}
    (hn : 2 ≤ n) (hsR : 1 ≤ sR) (h1 : sL = 1 → sR = 1) (hsRn : sR ≤ n)
    (hR : R.length = regLen n sR) (hO : O.length = n + sL + sR)
    (hanc : draperAncCount n ≤ anc.length) :
    ∀ w ∈ LayeredCircuit.wires (modifiedAdderStage3 n sL sR R O c anc),
      w ∈ L ++ R ++ O ++ [c] ++ anc := by
  intro w hw
  unfold modifiedAdderStage3 at hw
  dsimp only at hw
  split_ifs at hw with hL1 hR1
  · have hR1' : sR = 1 := h1 hL1
    subst hL1; subst hR1'
    simp only [regLen, ↓reduceIte] at hR
    rw [LayeredCircuit.mem_wires_iff] at hw
    obtain ⟨L', hL', hwL⟩ := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL'
    have hRn : R.getD (n - 1) 0 ∈ R := by rw [getD_eq R 0 (by omega)]; exact List.getElem_mem _
    have hOn : O.getD n 0 ∈ O := by rw [getD_eq O 0 (by omega)]; exact List.getElem_mem _
    have hOn1 : O.getD (n + 1) 0 ∈ O := by rw [getD_eq O 0 (by omega)]; exact List.getElem_mem _
    have hc : c ∈ [c] := List.mem_singleton_self c
    rcases hL' with rfl | rfl | rfl | rfl | rfl <;>
      simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil,
        RevGate.wires_toffoli, RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hwL
    · rcases hwL with h | h | h <;> rw [h] <;> simp only [List.mem_append] <;> tauto
    · rcases hwL with h | h <;> rw [h] <;> simp only [List.mem_append] <;> tauto
    · rcases hwL with h | h <;> rw [h] <;> simp only [List.mem_append] <;> tauto
    · rcases hwL with h | h <;> rw [h] <;> simp only [List.mem_append] <;> tauto
    · rcases hwL with h | h <;> rw [h] <;> simp only [List.mem_append] <;> tauto
  · simp [LayeredCircuit.wires_nil] at hw
  · simp only [regLen, hR1, ↓reduceIte] at hR
    have hanc' : draperAncCount (sR - 1) ≤ anc.length :=
      le_trans (draperAncCount_mono (by omega)) hanc
    have hsub := carryPropCircuit_wires_subset (m := sR) (by simp; omega) (by simp; omega)
      hanc' w hw
    simp only [List.mem_append] at hsub ⊢
    rcases hsub with (((h1' | h2') | h3') | h4')
    · exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop h1'))))
    · exact Or.inl (Or.inr h2')
    · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop h3')))
    · exact Or.inr h4'

theorem modifiedAdderCircuit_wires_subset {n sL sR : ℕ} {L R O anc : List ℕ} {c : ℕ}
    (hn : 2 ≤ n) (hsL : 1 ≤ sL) (hsR : 1 ≤ sR) (h1 : sL = 1 → sR = 1) (hsRn : sR ≤ n)
    (hL : L.length = regLen n sL) (hR : R.length = regLen n sR) (hO : O.length = n + sL + sR)
    (hanc : draperAncCount n ≤ anc.length) :
    ∀ w ∈ LayeredCircuit.wires (modifiedAdderCircuit n sL sR L R O c anc),
      w ∈ L ++ R ++ O ++ [c] ++ anc := by
  intro w hw
  unfold modifiedAdderCircuit at hw
  rw [LayeredCircuit.wires_append, List.mem_append] at hw
  rcases hw with hw1 | hw2
  · exact modifiedAdderStage12_wires_subset hn hsL hsR h1 hL hR hO hanc w hw1
  · exact modifiedAdderStage3_wires_subset hn hsR h1 hsRn hR hO hanc w hw2

theorem modifiedAdderStage12_valid {W n sL sR : ℕ} {L R O anc : List ℕ} {c : ℕ}
    (hn : 2 ≤ n) (hsL : 1 ≤ sL) (hsR : 1 ≤ sR) (h1 : sL = 1 → sR = 1)
    (hL : L.length = regLen n sL) (hR : R.length = regLen n sR) (hO : O.length = n + sL + sR)
    (hanc : draperAncCount n ≤ anc.length)
    (hnd : (L ++ R ++ O ++ [c] ++ anc).Nodup)
    (hlt : ∀ w ∈ L ++ R ++ O ++ [c] ++ anc, w < W) :
    LayeredCircuit.Valid W (modifiedAdderStage12 n sL sR L R O c anc) := by
  have ⟨hndLROc, _, _⟩ := List.nodup_append.mp hnd
  have ⟨hndLRO, _, hdisjLRO_c⟩ := List.nodup_append.mp hndLROc
  have ⟨hndLR, hndO, hdisjLR_O⟩ := List.nodup_append.mp hndLRO
  have ⟨hndL, hndR, _⟩ := List.nodup_append.mp hndLR
  have hndLO : (L ++ O).Nodup := List.nodup_append.mpr ⟨hndL, hndO, fun a ha b hb =>
    hdisjLR_O a (List.mem_append_left _ ha) b hb⟩
  have hsuf_valid (k : ℕ) (hkL : k ≤ L.length) (hkO : k ≤ O.length) :
      LayeredCircuit.Valid W [suffixCopyLayer k L O] := by
    rw [LayeredCircuit.valid_iff]
    intro L' hL'
    rw [List.mem_singleton.mp hL', RevLayer.valid_iff]
    refine ⟨nodup_cnot_range hndLO hkL hkO, fun w hw => ?_⟩
    rcases List.mem_append.mp (suffixCopyLayer_wires_subset hkL hkO w hw) with hLm | hOm
    · exact hlt w (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl
        (List.mem_of_mem_take hLm)))))
    · exact hlt w (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr
        (List.mem_of_mem_take hOm))))
  unfold modifiedAdderStage12
  split_ifs with hL1 hR1
  · have hR1' : sR = 1 := h1 hL1
    subst hL1; subst hR1'
    simp only [regLen, ↓reduceIte] at hL hR
    have hZnd : ((O.drop 1).take (n - 1) ++ [c]).Nodup :=
      List.nodup_append.mpr ⟨hndO.drop.take, List.nodup_singleton c, fun a ha b hb =>
        hdisjLRO_c a (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take ha)))
          b hb⟩
    have hndQ := sub_qcla_nodup (A := L.drop 1) (B := R.take (n - 1))
      (Z := (O.drop 1).take (n - 1) ++ [c]) hnd hndL.drop hndR.take hZnd
      (fun _ h => List.mem_of_mem_drop h) (fun _ h => List.mem_of_mem_take h)
      (fun _ h => by
        rcases List.mem_append.mp h with h1' | h2'
        · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take h1'))
        · exact List.mem_append_right _ h2')
    have hltQ : ∀ w ∈ L.drop 1 ++ R.take (n - 1) ++ ((O.drop 1).take (n - 1) ++ [c]) ++ anc,
        w < W := fun w hw => by
      apply hlt; simp only [List.mem_append] at hw ⊢
      rcases hw with (((h1' | h2') | (h3' | h4')) | h5')
      · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop h1'))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_of_mem_take h2'))))
      · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h3'))))
      · exact Or.inl (Or.inr h4')
      · exact Or.inr h5'
    have hanc' : draperAncCount (n - 1) ≤ anc.length :=
      le_trans (draperAncCount_mono (by omega)) hanc
    refine LayeredCircuit.parTwo_valid (hsuf_valid 1 (by omega) (by omega))
      (qclaCircuit_valid (by simp; omega) (by simp; omega) (by simp; omega) hanc' hndQ hltQ) ?_
    exact suffix_qcla_disj (by omega) (by omega) hnd (by simp; omega) (by simp; omega)
      (by simp; omega) hanc' (fun _ h => List.mem_of_mem_take h) fun _ h => by
        rcases List.mem_append.mp h with h1' | h2'
        · exact List.mem_append_left _ (List.mem_of_mem_take h1')
        · exact List.mem_append_right _ h2'
  · subst hR1
    simp only [regLen, hL1, ↓reduceIte] at hL hR
    have hndQ := sub_qcla_nodup (A := L.drop sL) (B := R) (Z := O.drop sL)
      hnd hndL.drop hndR hndO.drop
      (fun _ h => List.mem_of_mem_drop h) (fun _ h => h)
      (fun _ h => List.mem_append_left _ (List.mem_of_mem_drop h))
    have hltQ : ∀ w ∈ L.drop sL ++ R ++ O.drop sL ++ anc, w < W := fun w hw => by
      apply hlt; simp only [List.mem_append] at hw ⊢
      rcases hw with (((h1' | h2') | h3') | h4')
      · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop h1'))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2')))
      · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop h3')))
      · exact Or.inr h4'
    refine LayeredCircuit.parTwo_valid (hsuf_valid sL (by omega) (by omega))
      (qclaCircuit_valid (by simp; omega) hR (by simp; omega) hanc hndQ hltQ) ?_
    exact suffix_qcla_disj (by omega) (by omega) hnd (by simp; omega) hR (by simp; omega) hanc
      (fun _ h => h) (fun _ h => List.mem_append_left _ h)
  · simp only [regLen, hL1, hR1, ↓reduceIte] at hL hR
    have hZnd : ((O.drop sL).take n ++ [c]).Nodup :=
      List.nodup_append.mpr ⟨hndO.drop.take, List.nodup_singleton c, fun a ha b hb =>
        hdisjLRO_c a (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take ha)))
          b hb⟩
    have hndQ := sub_qcla_nodup (A := L.drop sL) (B := R.take n) (Z := (O.drop sL).take n ++ [c])
      hnd hndL.drop hndR.take hZnd
      (fun _ h => List.mem_of_mem_drop h) (fun _ h => List.mem_of_mem_take h)
      (fun _ h => by
        rcases List.mem_append.mp h with h1' | h2'
        · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take h1'))
        · exact List.mem_append_right _ h2')
    have hltQ : ∀ w ∈ L.drop sL ++ R.take n ++ ((O.drop sL).take n ++ [c]) ++ anc,
        w < W := fun w hw => by
      apply hlt; simp only [List.mem_append] at hw ⊢
      rcases hw with (((h1' | h2') | (h3' | h4')) | h5')
      · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop h1'))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_of_mem_take h2'))))
      · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h3'))))
      · exact Or.inl (Or.inr h4')
      · exact Or.inr h5'
    refine LayeredCircuit.parTwo_valid (hsuf_valid sL (by omega) (by omega))
      (qclaCircuit_valid (by simp; omega) (by simp; omega) (by simp; omega) hanc hndQ hltQ) ?_
    exact suffix_qcla_disj (by omega) (by omega) hnd (by simp; omega) (by simp; omega)
      (by simp; omega) hanc (fun _ h => List.mem_of_mem_take h) fun _ h => by
        rcases List.mem_append.mp h with h1' | h2'
        · exact List.mem_append_left _ (List.mem_of_mem_take h1')
        · exact List.mem_append_right _ h2'

theorem modifiedAdderStage3_valid {W n sL sR : ℕ} {L R O anc : List ℕ} {c : ℕ}
    (hn : 2 ≤ n) (hsR : 1 ≤ sR) (h1 : sL = 1 → sR = 1) (hsRn : sR ≤ n)
    (hR : R.length = regLen n sR) (hO : O.length = n + sL + sR)
    (hanc : draperAncCount n ≤ anc.length)
    (hnd : (L ++ R ++ O ++ [c] ++ anc).Nodup)
    (hlt : ∀ w ∈ L ++ R ++ O ++ [c] ++ anc, w < W) :
    LayeredCircuit.Valid W (modifiedAdderStage3 n sL sR R O c anc) := by
  have ⟨hndLROc, hndAnc, hdisjLROc_Anc⟩ := List.nodup_append.mp hnd
  have ⟨hndLRO, _, hdisjLRO_c⟩ := List.nodup_append.mp hndLROc
  have ⟨hndLR, hndO, hdisjLR_O⟩ := List.nodup_append.mp hndLRO
  have ⟨_, hndR, _⟩ := List.nodup_append.mp hndLR
  unfold modifiedAdderStage3
  dsimp only
  split_ifs with hL1 hR1
  · have hR1' : sR = 1 := h1 hL1
    subst hL1; subst hR1'
    simp only [regLen, ↓reduceIte] at hR
    have hrR : R.getD (n - 1) 0 ∈ R := by rw [getD_eq R 0 (by omega)]; exact List.getElem_mem _
    have ho0O : O.getD n 0 ∈ O := by rw [getD_eq O 0 (by omega)]; exact List.getElem_mem _
    have ho1O : O.getD (n + 1) 0 ∈ O := by rw [getD_eq O 0 (by omega)]; exact List.getElem_mem _
    have hrc : R.getD (n - 1) 0 ≠ c :=
      hdisjLRO_c _ (List.mem_append_left _ (List.mem_append_right _ hrR)) c
        (List.mem_singleton_self c)
    have hro0 : R.getD (n - 1) 0 ≠ O.getD n 0 :=
      hdisjLR_O _ (List.mem_append_right _ hrR) _ ho0O
    have hro1 : R.getD (n - 1) 0 ≠ O.getD (n + 1) 0 :=
      hdisjLR_O _ (List.mem_append_right _ hrR) _ ho1O
    have hco0 : c ≠ O.getD n 0 :=
      (hdisjLRO_c _ (List.mem_append_right _ ho0O) c (List.mem_singleton_self c)).symm
    have hco1 : c ≠ O.getD (n + 1) 0 :=
      (hdisjLRO_c _ (List.mem_append_right _ ho1O) c (List.mem_singleton_self c)).symm
    rw [LayeredCircuit.valid_iff]
    intro L' hL'
    rw [RevLayer.valid_iff]
    refine ⟨?_, fun w hw => hlt w (modifiedAdderStage3_wires_subset (L := L) hn (by omega)
      (fun _ => rfl) hsRn (by rw [regLen_one]; exact hR) hO hanc w
      (LayeredCircuit.mem_wires_iff.mpr
        ⟨L', (by unfold modifiedAdderStage3; simp only [↓reduceIte]; exact hL'), hw⟩))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl | rfl | rfl | rfl
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_toffoli,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true, not_or]
      exact ⟨⟨hro1.symm, hco1.symm⟩, hrc⟩
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact hro0.symm
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact hco0.symm
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact hrc.symm
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact hco0
  · exact LayeredCircuit.Valid.nil W
  · simp only [regLen, hR1, ↓reduceIte] at hR
    have hanc' : draperAncCount (sR - 1) ≤ anc.length :=
      le_trans (draperAncCount_mono (by omega)) hanc
    have hndRc : (R.drop n ++ [c]).Nodup := List.nodup_append.mpr
      ⟨hndR.drop, List.nodup_singleton c, fun a ha b hb =>
        hdisjLRO_c a (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop ha)))
          b hb⟩
    have hndRcO : (R.drop n ++ [c] ++ O.drop (sL + n)).Nodup := List.nodup_append.mpr
      ⟨hndRc, hndO.drop, fun a ha b hb => by
        rcases List.mem_append.mp ha with hR' | hc'
        · exact hdisjLR_O a (List.mem_append_right _ (List.mem_of_mem_drop hR')) b
            (List.mem_of_mem_drop hb)
        · exact (hdisjLRO_c b (List.mem_append_right _ (List.mem_of_mem_drop hb)) a hc').symm⟩
    have hndCP : (R.drop n ++ [c] ++ O.drop (sL + n) ++ anc).Nodup := List.nodup_append.mpr
      ⟨hndRcO, hndAnc, fun a ha b hb => by
        apply hdisjLROc_Anc a _ b hb
        rcases List.mem_append.mp ha with hRc | hO'
        · rcases List.mem_append.mp hRc with hR' | hc'
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_of_mem_drop hR')))
          · exact List.mem_append_right _ hc'
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop hO'))⟩
    have hltCP : ∀ w ∈ R.drop n ++ [c] ++ O.drop (sL + n) ++ anc, w < W := fun w hw => by
      apply hlt; simp only [List.mem_append] at hw ⊢
      rcases hw with (((h1' | h2') | h3') | h4')
      · exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop h1'))))
      · exact Or.inl (Or.inr h2')
      · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop h3')))
      · exact Or.inr h4'
    exact carryPropCircuit_valid (by simp; omega) (by simp; omega) hanc' hndCP hltCP

theorem modifiedAdderCircuit_valid {W n sL sR : ℕ} {L R O anc : List ℕ} {c : ℕ}
    (hn : 2 ≤ n) (hsL : 1 ≤ sL) (hsR : 1 ≤ sR) (h1 : sL = 1 → sR = 1) (hsRn : sR ≤ n)
    (hL : L.length = regLen n sL) (hR : R.length = regLen n sR) (hO : O.length = n + sL + sR)
    (hanc : draperAncCount n ≤ anc.length)
    (hnd : (L ++ R ++ O ++ [c] ++ anc).Nodup)
    (hlt : ∀ w ∈ L ++ R ++ O ++ [c] ++ anc, w < W) :
    LayeredCircuit.Valid W (modifiedAdderCircuit n sL sR L R O c anc) :=
  LayeredCircuit.Valid.append
    (modifiedAdderStage12_valid hn hsL hsR h1 hL hR hO hanc hnd hlt)
    (modifiedAdderStage3_valid hn hsR h1 hsRn hR hO hanc hnd hlt)

/-! ### Depth, Toffoli-depth, Toffoli-count, and gate-count bounds -/

theorem modifiedAdderStage12_depth_le {n sL sR : ℕ} (hn : 2 ≤ n)
    (L R O : List ℕ) (c : ℕ) (anc : List ℕ) :
    LayeredCircuit.depth (modifiedAdderStage12 n sL sR L R O c anc) ≤
      2 * Nat.log 2 n + 6 := by
  unfold modifiedAdderStage12
  split_ifs
  · rw [LayeredCircuit.depth_parTwo]
    have hq := qclaCircuit_depth_le (m := n - 1) (by omega)
      (L.drop 1) (R.take (n - 1)) ((O.drop 1).take (n - 1) ++ [c]) anc
    have hlog : Nat.log 2 (n - 1) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    have h1 : LayeredCircuit.depth [suffixCopyLayer 1 L O] = 1 := by
      simp [LayeredCircuit.depth_eq_length]
    omega
  · rw [LayeredCircuit.depth_parTwo]
    have hq := qclaCircuit_depth_le (m := n) (by omega) (L.drop sL) R (O.drop sL) anc
    have h1 : LayeredCircuit.depth [suffixCopyLayer sL L O] = 1 := by
      simp [LayeredCircuit.depth_eq_length]
    omega
  · rw [LayeredCircuit.depth_parTwo]
    have hq := qclaCircuit_depth_le (m := n) (by omega)
      (L.drop sL) (R.take n) ((O.drop sL).take n ++ [c]) anc
    have h1 : LayeredCircuit.depth [suffixCopyLayer sL L O] = 1 := by
      simp [LayeredCircuit.depth_eq_length]
    omega

theorem modifiedAdderStage12_hasToffoli_eq_false {n sL sR : ℕ} (hn : 2 ≤ n)
    (L R O : List ℕ) (c : ℕ) (anc : List ℕ)
    {i : ℕ} (hi : i < (modifiedAdderStage12 n sL sR L R O c anc).length)
    (hge : 2 * Nat.log 2 n + 4 ≤ i) :
    RevLayer.hasToffoli (modifiedAdderStage12 n sL sR L R O c anc)[i] = false := by
  have hsuf_false (k : ℕ) : ∀ j (hj : j < [suffixCopyLayer k L O].length),
      2 * Nat.log 2 n + 4 ≤ j → RevLayer.hasToffoli ([suffixCopyLayer k L O])[j] = false := by
    intro j hj hgej; simp only [List.length_cons, List.length_nil] at hj; omega
  unfold modifiedAdderStage12 at hi ⊢
  split_ifs at hi ⊢
  · refine LayeredCircuit.hasToffoli_parTwo_eq_false (hsuf_false 1) ?_ i hi hge
    intro j hj hgej
    have hlog : Nat.log 2 (n - 1) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    exact qclaCircuit_hasToffoli_eq_false (by omega) _ _ _ _ hj (by omega)
  · refine LayeredCircuit.hasToffoli_parTwo_eq_false (hsuf_false sL) ?_ i hi hge
    intro j hj hgej
    exact qclaCircuit_hasToffoli_eq_false (by omega) _ _ _ _ hj hgej
  · refine LayeredCircuit.hasToffoli_parTwo_eq_false (hsuf_false sL) ?_ i hi hge
    intro j hj hgej
    exact qclaCircuit_hasToffoli_eq_false (by omega) _ _ _ _ hj hgej

theorem modifiedAdderStage3_depth_le {n sL sR : ℕ} (hsR : 1 ≤ sR)
    (R O : List ℕ) (c : ℕ) (anc : List ℕ) :
    LayeredCircuit.depth (modifiedAdderStage3 n sL sR R O c anc) ≤
      if sL = 1 then 5 else if sR = 1 then 0 else 2 * Nat.log 2 (sR - 1) + 7 := by
  unfold modifiedAdderStage3
  dsimp only
  split_ifs with hL1 hR1
  · simp [LayeredCircuit.depth_eq_length]
  · simp
  · exact carryPropCircuit_depth_le hsR _ _ _ _

theorem modifiedAdderStage3_hasToffoli_eq_false {n sL sR : ℕ} (hsR : 1 ≤ sR)
    (R O : List ℕ) (c : ℕ) (anc : List ℕ)
    {i : ℕ} (hi : i < (modifiedAdderStage3 n sL sR R O c anc).length)
    (hge : (if sL = 1 then 1 else if sR = 1 then 0 else
      if sR = 2 then 1 else 2 * Nat.log 2 (sR - 1) + 3) ≤ i) :
    RevLayer.hasToffoli (modifiedAdderStage3 n sL sR R O c anc)[i] = false := by
  unfold modifiedAdderStage3 at hi ⊢
  dsimp only at hi ⊢
  split_ifs at hi hge ⊢ with hL1 hR1
  · have hi5 : i < 5 := by simpa using hi
    interval_cases i <;> first | omega | simp [RevLayer.hasToffoli_eq_any]
  · simp at hi
  · refine carryPropCircuit_hasToffoli_eq_false hsR _ _ _ _ hi ?_
    split_ifs at hge ⊢ <;> omega

theorem modifiedAdderCircuit_toffoliCount_le {n sL sR : ℕ} (hn : 2 ≤ n) (hsR : 1 ≤ sR)
    (L R O : List ℕ) (c : ℕ) (anc : List ℕ) :
    LayeredCircuit.toffoliCount (modifiedAdderCircuit n sL sR L R O c anc) ≤
      (5 * n - 3 * Nat.log 2 n - 4) + 4 * sR := by
  have hlog_n : Nat.log 2 n < n :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega))
  have hsuf_tof (k : ℕ) : LayeredCircuit.toffoliCount [suffixCopyLayer k L O] = 0 := by
    rw [LayeredCircuit.toffoliCount_cons, LayeredCircuit.toffoliCount_nil, add_zero]
    exact toffoliCount_eq_zero_of_cnot _ fun g hg => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_cnot _ _
  unfold modifiedAdderCircuit modifiedAdderStage12 modifiedAdderStage3
  dsimp only
  rw [LayeredCircuit.toffoliCount_append]
  split_ifs with hL1 hR1
  · rw [LayeredCircuit.toffoliCount_parTwo, hsuf_tof 1, zero_add]
    have hst3 : LayeredCircuit.toffoliCount
        [ [RevGate.toffoli (R.getD (n - 1) 0) c (O.getD (n + 1) 0)],
          [RevGate.cnot (R.getD (n - 1) 0) (O.getD n 0)],
          [RevGate.cnot c (O.getD n 0)],
          [RevGate.cnot (R.getD (n - 1) 0) c],
          [RevGate.cnot (O.getD n 0) c] ] = 1 := by
      simp [LayeredCircuit.toffoliCount_cons, RevLayer.toffoliCount_cons]
    rw [hst3]
    have hq := qclaCircuit_toffoliCount_le (m := n - 1) (by omega)
      (L.drop 1) (R.take (n - 1)) ((O.drop 1).take (n - 1) ++ [c]) anc
    have hlog_step : Nat.log 2 n ≤ Nat.log 2 (n - 1) + 1 := by
      have hlt : n < 2 ^ (Nat.log 2 (n - 1) + 2) := by
        have := Nat.lt_pow_succ_log_self (b := 2) (by omega) (n - 1)
        rw [pow_succ]; omega
      have := Nat.log_lt_of_lt_pow (b := 2) (by omega) hlt
      omega
    omega
  · rw [LayeredCircuit.toffoliCount_parTwo, hsuf_tof sL, zero_add,
      LayeredCircuit.toffoliCount_nil, add_zero]
    have hq := qclaCircuit_toffoliCount_le (m := n) (by omega) (L.drop sL) R (O.drop sL) anc
    omega
  · rw [LayeredCircuit.toffoliCount_parTwo, hsuf_tof sL, zero_add]
    have hq := qclaCircuit_toffoliCount_le (m := n) (by omega) (L.drop sL) (R.take n)
      ((O.drop sL).take n ++ [c]) anc
    have hcp := carryPropCircuit_toffoliCount_le hsR (R.drop n) c (O.drop (sL + n)) anc
    omega

theorem modifiedAdderCircuit_gateCount_le {n sL sR : ℕ} (hn : 2 ≤ n) (hsL : 1 ≤ sL)
    (hsR : 1 ≤ sR) (L R O : List ℕ) (c : ℕ) (anc : List ℕ) :
    LayeredCircuit.gateCount (modifiedAdderCircuit n sL sR L R O c anc) ≤
      (8 * n - 3 * Nat.log 2 n - 5) + sL + 5 * sR := by
  have hlog_n : Nat.log 2 n < n :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega))
  have hsuf_gc (k : ℕ) : LayeredCircuit.gateCount [suffixCopyLayer k L O] = k := by
    simp [LayeredCircuit.gateCount_cons, suffixCopyLayer]
  unfold modifiedAdderCircuit modifiedAdderStage12 modifiedAdderStage3
  dsimp only
  rw [LayeredCircuit.gateCount_append]
  split_ifs with hL1 hR1
  · subst hL1
    rw [LayeredCircuit.gateCount_parTwo, hsuf_gc 1]
    have hst3 : LayeredCircuit.gateCount
        [ [RevGate.toffoli (R.getD (n - 1) 0) c (O.getD (n + 1) 0)],
          [RevGate.cnot (R.getD (n - 1) 0) (O.getD n 0)],
          [RevGate.cnot c (O.getD n 0)],
          [RevGate.cnot (R.getD (n - 1) 0) c],
          [RevGate.cnot (O.getD n 0) c] ] = 5 := by
      simp [LayeredCircuit.gateCount_cons]
    rw [hst3]
    have hq := qclaCircuit_gateCount_le (m := n - 1) (by omega)
      (L.drop 1) (R.take (n - 1)) ((O.drop 1).take (n - 1) ++ [c]) anc
    have hlog_step : Nat.log 2 n ≤ Nat.log 2 (n - 1) + 1 := by
      have hlt : n < 2 ^ (Nat.log 2 (n - 1) + 2) := by
        have := Nat.lt_pow_succ_log_self (b := 2) (by omega) (n - 1)
        rw [pow_succ]; omega
      have := Nat.log_lt_of_lt_pow (b := 2) (by omega) hlt
      omega
    omega
  · rw [LayeredCircuit.gateCount_parTwo, hsuf_gc sL, LayeredCircuit.gateCount_nil, add_zero]
    have hq := qclaCircuit_gateCount_le (m := n) (by omega) (L.drop sL) R (O.drop sL) anc
    omega
  · rw [LayeredCircuit.gateCount_parTwo, hsuf_gc sL]
    have hq := qclaCircuit_gateCount_le (m := n) (by omega) (L.drop sL) (R.take n)
      ((O.drop sL).take n ++ [c]) anc
    have hcp := carryPropCircuit_gateCount_le hsR (R.drop n) c (O.drop (sL + n)) anc
    omega

/-! ### Functional correctness of `modifiedAdderCircuit` -/

private theorem exec_suffixCopyLayer {W k : ℕ} {L O : List ℕ}
    (hkL : k ≤ L.length) (hkO : k ≤ O.length) (hnd : (L ++ O).Nodup)
    (hlt : ∀ w ∈ L ++ O, w < W) (x : Fin W → Bool)
    (hzeroO : ∀ w ∈ O.take k, readBit x w = false) :
    let y := LayeredCircuit.exec [suffixCopyLayer k L O] x
    readReg y (O.take k) = readReg x (L.take k) ∧
    (∀ w, w ∉ O.take k → readBit y w = readBit x w) := by
  have hLv : RevLayer.Valid W (suffixCopyLayer k L O) := by
    rw [RevLayer.valid_iff]
    refine ⟨nodup_cnot_range hnd hkL hkO, fun w hw => ?_⟩
    rcases List.mem_append.mp (suffixCopyLayer_wires_subset hkL hkO w hw) with hLm | hOm
    · exact hlt w (List.mem_append_left _ (List.mem_of_mem_take hLm))
    · exact hlt w (List.mem_append_right _ (List.mem_of_mem_take hOm))
  refine ⟨?_, ?_⟩
  · have hlt_reg : readReg x (L.take k) < 2 ^ (O.take k).length := by
      have := readReg_lt x (L.take k)
      simpa [List.length_take, Nat.min_eq_left hkL, Nat.min_eq_left hkO] using this
    refine readReg_eq_of_testBit _ (O.take k) (readReg x (L.take k)) hlt_reg fun j hj => ?_
    have hjk : j < k := by simp only [List.length_take, Nat.min_eq_left hkO] at hj; exact hj
    have hg : RevGate.cnot (L.getD j 0) (O.getD j 0) ∈ suffixCopyLayer k L O :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hjk, rfl⟩
    have r := LayeredCircuit.readBit_exec_singleton_of_mem hLv hg x
    simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
      Bool.and_true] at r
    have hOj : (O.take k)[j]'hj = O.getD j 0 := by
      rw [List.getElem_take, getD_eq O 0 (by omega)]
    have hjL : j < (L.take k).length := by simp; omega
    have hLj : (L.take k)[j]'hjL = L.getD j 0 := by
      rw [List.getElem_take, getD_eq L 0 (by omega)]
    rw [hOj, r, hzeroO _ (hOj ▸ List.getElem_mem hj), Bool.false_xor,
      testBit_readReg x (L.take k) j]
    simp only [hjL, ↓reduceDIte, hLj]
  · intro w hw
    refine LayeredCircuit.readBit_exec_singleton_of_forall_ne ?_ x
    intro g hg heq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hilt := List.mem_range.mp hi
    simp only [RevGate.target_cnot] at heq
    have hmem : O.getD i 0 ∈ O.take k := by
      have hiO : i < (O.take k).length := by simp; omega
      have h1 := List.getElem_mem hiO
      rw [getD_eq O 0 (by omega)]
      simpa [List.getElem_take] using h1
    exact hw (heq ▸ hmem)

/-- **Correctness of `modifiedAdderCircuit`**: given left register `L` (`regLen n sL` bits),
right register `R` (`regLen n sR` bits), clean output `O` (`n + sL + sR` bits), clean carry `c`,
and clean `anc` (`≥ draperAncCount n` bits) with
`readReg x L + 2 ^ sL * readReg x R < 2 ^ (n + sL + sR)`, executing `modifiedAdderCircuit` writes
`readReg x L + 2 ^ sL * readReg x R` into `O` and leaves `L`, `R`, `c`, `anc`, and every wire
outside `O` unchanged. -/
theorem modifiedAdderCircuit_exec {W n sL sR : ℕ} {L R O anc : List ℕ} {c : ℕ}
    (hn : 2 ≤ n) (hsL : 1 ≤ sL) (hsR : 1 ≤ sR) (h1 : sL = 1 → sR = 1) (hsRn : sR ≤ n)
    (hL : L.length = regLen n sL) (hR : R.length = regLen n sR) (hO : O.length = n + sL + sR)
    (hanc : draperAncCount n ≤ anc.length)
    (hnd : (L ++ R ++ O ++ [c] ++ anc).Nodup)
    (hlt : ∀ w ∈ L ++ R ++ O ++ [c] ++ anc, w < W)
    (x : Fin W → Bool)
    (hzeroO : ∀ w ∈ O, readBit x w = false)
    (hzeroC : readBit x c = false)
    (hzeroA : ∀ w ∈ anc, readBit x w = false)
    (hltSum : readReg x L + 2 ^ sL * readReg x R < 2 ^ (n + sL + sR)) :
    let y := LayeredCircuit.exec (modifiedAdderCircuit n sL sR L R O c anc) x
    readReg y O = readReg x L + 2 ^ sL * readReg x R ∧
    (∀ w, w ∉ O → readBit y w = readBit x w) := by
  have ⟨hndLROc, hndAnc, hdisjLROc_Anc⟩ := List.nodup_append.mp hnd
  have ⟨hndLRO, _, hdisjLRO_c⟩ := List.nodup_append.mp hndLROc
  have ⟨hndLR, hndO, hdisjLR_O⟩ := List.nodup_append.mp hndLRO
  have ⟨hndL, hndR, _⟩ := List.nodup_append.mp hndLR
  have hndLO : (L ++ O).Nodup := List.nodup_append.mpr ⟨hndL, hndO, fun a ha b hb =>
    hdisjLR_O a (List.mem_append_left _ ha) b hb⟩
  have hltLO : ∀ w ∈ L ++ O, w < W := fun w hw => by
    apply hlt; simp only [List.mem_append] at hw ⊢; tauto
  have hst3_valid := modifiedAdderStage3_valid hn hsR h1 hsRn hR hO hanc hnd hlt
  unfold modifiedAdderCircuit modifiedAdderStage12 modifiedAdderStage3
  dsimp only
  rw [LayeredCircuit.exec_append]
  split_ifs with hL1 hR1
  · -- Case 1: sL = 1, sR = 1 (level 1 of adder tree)
    have hR1' : sR = 1 := h1 hL1
    subst hL1; subst hR1'
    simp only [regLen, ↓reduceIte] at hL hR
    set Omid := (O.drop 1).take (n - 1)
    set Cq := qclaCircuit (n - 1) (L.drop 1) (R.take (n - 1)) (Omid ++ [c]) anc
    have hanc' : draperAncCount (n - 1) ≤ anc.length :=
      le_trans (draperAncCount_mono (by omega)) hanc
    have hdisj_par : ∀ w ∈ LayeredCircuit.wires [suffixCopyLayer 1 L O],
        w ∉ LayeredCircuit.wires Cq :=
      suffix_qcla_disj (by omega) (by omega) hnd (by simp; omega) (by simp; omega)
        (by simp [Omid]; omega) hanc' (fun _ h => List.mem_of_mem_take h) fun _ h => by
          rcases List.mem_append.mp h with h1' | h2'
          · exact List.mem_append_left _ (List.mem_of_mem_take h1')
          · exact List.mem_append_right _ h2'
    rw [LayeredCircuit.exec_parTwo hdisj_par]
    set s1 := LayeredCircuit.exec [suffixCopyLayer 1 L O] x
    obtain ⟨hs1_O0, hs1_out⟩ := exec_suffixCopyLayer (k := 1) (by omega) (by omega) hndLO hltLO x
      (fun w hw => hzeroO w (List.mem_of_mem_take hw))
    have hZnd : (Omid ++ [c]).Nodup := List.nodup_append.mpr
      ⟨hndO.drop.take, List.nodup_singleton c, fun a ha b hb =>
        hdisjLRO_c a (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take ha)))
          b hb⟩
    have hndQ := sub_qcla_nodup (A := L.drop 1) (B := R.take (n - 1))
      (Z := (O.drop 1).take (n - 1) ++ [c]) hnd hndL.drop hndR.take hZnd
      (fun _ h => List.mem_of_mem_drop h) (fun _ h => List.mem_of_mem_take h)
      (fun _ h => by
        rcases List.mem_append.mp h with h1' | h2'
        · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take h1'))
        · exact List.mem_append_right _ h2')
    have hltQ : ∀ w ∈ L.drop 1 ++ R.take (n - 1) ++ (Omid ++ [c]) ++ anc, w < W := fun w hw => by
      apply hlt; simp only [List.mem_append] at hw ⊢
      rcases hw with (((h1' | h2') | (h3' | h4')) | h5')
      · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop h1'))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_of_mem_take h2'))))
      · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h3'))))
      · exact Or.inl (Or.inr h4')
      · exact Or.inr h5'
    have hnotO1_Omidc : ∀ w ∈ Omid ++ [c], w ∉ O.take 1 := fun w hw hO1 => by
      rcases List.mem_append.mp hw with h1' | h2'
      · exact nodup_take_drop_disj hndO 1 w hO1 w (List.mem_of_mem_take h1') rfl
      · exact hdisjLRO_c w (List.mem_append_right _ (List.mem_of_mem_take hO1)) w h2' rfl
    have hnotO1_anc : ∀ w ∈ anc, w ∉ O.take 1 := fun w hw hO1 =>
      hdisjLROc_Anc w (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take hO1)))
        w hw rfl
    set s2 := LayeredCircuit.exec Cq s1
    obtain ⟨hs2_sum, hs2_out⟩ := qclaCircuit_exec (m := n - 1) (by omega)
      (by simp; omega) (by simp; omega) (by simp; omega) hanc' hndQ hltQ s1
      (fun w hw => by
        rw [hs1_out w (hnotO1_Omidc w hw)]
        rcases List.mem_append.mp hw with h1' | h2'
        · exact hzeroO w (List.mem_of_mem_drop (List.mem_of_mem_take h1'))
        · rw [List.mem_singleton.mp h2']; exact hzeroC)
      (fun w hw => by rw [hs1_out w (hnotO1_anc w hw), hzeroA w hw])
    set r := R.getD (n - 1) 0
    set o0 := O.getD n 0
    set o1 := O.getD (n + 1) 0
    have hrR : r ∈ R := by
      simp only [r]; rw [getD_eq R 0 (by omega)]; exact List.getElem_mem _
    have ho0O : o0 ∈ O := by
      simp only [o0]; rw [getD_eq O 0 (by omega)]; exact List.getElem_mem _
    have ho1O : o1 ∈ O := by
      simp only [o1]; rw [getD_eq O 0 (by omega)]; exact List.getElem_mem _
    have hrc : r ≠ c :=
      hdisjLRO_c r (List.mem_append_left _ (List.mem_append_right _ hrR)) c
        (List.mem_singleton_self c)
    have hro0 : r ≠ o0 := hdisjLR_O r (List.mem_append_right _ hrR) o0 ho0O
    have hro1 : r ≠ o1 := hdisjLR_O r (List.mem_append_right _ hrR) o1 ho1O
    have hco0 : c ≠ o0 :=
      (hdisjLRO_c o0 (List.mem_append_right _ ho0O) c (List.mem_singleton_self c)).symm
    have hco1 : c ≠ o1 :=
      (hdisjLRO_c o1 (List.mem_append_right _ ho1O) c (List.mem_singleton_self c)).symm
    have ho0o1 : o0 ≠ o1 := by
      simp only [o0, o1]
      rw [getD_eq O 0 (by omega), getD_eq O 0 (by omega), ne_eq,
        List.Nodup.getElem_inj_iff hndO]
      omega
    have hst3_eq : modifiedAdderStage3 n 1 1 R O c anc =
        [ [RevGate.toffoli r c o1], [RevGate.cnot r o0], [RevGate.cnot c o0],
          [RevGate.cnot r c], [RevGate.cnot o0 c] ] := by simp [modifiedAdderStage3, r, o0, o1]
    have hL0 : RevLayer.Valid W [RevGate.toffoli r c o1] :=
      hst3_valid.mem (by rw [hst3_eq]; simp)
    have hL1' : RevLayer.Valid W [RevGate.cnot r o0] := hst3_valid.mem (by rw [hst3_eq]; simp)
    have hL2 : RevLayer.Valid W [RevGate.cnot c o0] := hst3_valid.mem (by rw [hst3_eq]; simp)
    have hL3 : RevLayer.Valid W [RevGate.cnot r c] := hst3_valid.mem (by rw [hst3_eq]; simp)
    have hL4 : RevLayer.Valid W [RevGate.cnot o0 c] := hst3_valid.mem (by rw [hst3_eq]; simp)
    set t1 := LayeredCircuit.exec [[RevGate.toffoli r c o1]] s2
    set t2 := LayeredCircuit.exec [[RevGate.cnot r o0]] t1
    set t3 := LayeredCircuit.exec [[RevGate.cnot c o0]] t2
    set t4 := LayeredCircuit.exec [[RevGate.cnot r c]] t3
    set t5 := LayeredCircuit.exec [[RevGate.cnot o0 c]] t4
    have ht_eq : LayeredCircuit.exec
        [ [RevGate.toffoli r c o1], [RevGate.cnot r o0], [RevGate.cnot c o0],
          [RevGate.cnot r c], [RevGate.cnot o0 c] ] s2 = t5 := by
      rw [LayeredCircuit.exec_cons [RevGate.toffoli r c o1] _ s2,
        LayeredCircuit.exec_cons [RevGate.cnot r o0] _ t1,
        LayeredCircuit.exec_cons [RevGate.cnot c o0] _ t2,
        LayeredCircuit.exec_cons [RevGate.cnot r c] _ t3]
    rw [ht_eq]
    have hO_split : O = O.take 1 ++ Omid ++ [o0, o1] := by
      have hdrop : O.drop n = [o0, o1] := by
        refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
        have hi2' : i < 2 := by simpa using hi2
        interval_cases i
        · simp only [List.getElem_drop, add_zero, List.getElem_cons_zero, o0]
          exact (getD_eq O 0 (by omega)).symm
        · simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_cons_zero, o1]
          exact (getD_eq O 0 (by omega)).symm
      have h1' : O.drop 1 = Omid ++ O.drop n := by
        rw [show n = 1 + (n - 1) by omega, ← List.drop_drop]
        exact (List.take_append_drop (n - 1) (O.drop 1)).symm
      rw [List.append_assoc, ← hdrop, ← h1', List.take_append_drop]
    have hO_dropn_not : ∀ w ∈ [o0, o1], w ∉ O.take 1 ∧ w ∉ Omid ++ [c] := by
      intro w hw
      have hidx_ge : ∃ k, ∃ (hk : k < O.length), n ≤ k ∧ O[k]'hk = w := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ⟨n, by omega, le_rfl, (getD_eq O 0 (by omega)).symm⟩
        · exact ⟨n + 1, by omega, by omega, (getD_eq O 0 (by omega)).symm⟩
      obtain ⟨k, hkO, hkn, rfl⟩ := hidx_ge
      refine ⟨?_, ?_⟩
      · intro h1'
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp h1'
        simp only [List.length_take, List.getElem_take] at hj hjeq
        have := (List.Nodup.getElem_inj_iff hndO).mp hjeq; omega
      · intro h2'
        rcases List.mem_append.mp h2' with hmid | hc'
        · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmid
          simp only [Omid, List.length_take, List.length_drop, List.getElem_take,
            List.getElem_drop] at hj hjeq
          have := (List.Nodup.getElem_inj_iff hndO).mp hjeq; omega
        · exact hdisjLRO_c _ (List.mem_append_right _ (List.getElem_mem hkO)) _ hc' rfl
    have hs2_o0 : readBit s2 o0 = false := by
      have ⟨h1', h2'⟩ := hO_dropn_not o0 (List.mem_cons_self ..)
      rw [hs2_out o0 h2', hs1_out o0 h1', hzeroO o0 ho0O]
    have hs2_o1 : readBit s2 o1 = false := by
      have ⟨h1', h2'⟩ := hO_dropn_not o1 (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      rw [hs2_out o1 h2', hs1_out o1 h1', hzeroO o1 ho1O]
    have hs2_r : readBit s2 r = readBit x r := by
      have hr_not1 : r ∉ O.take 1 := fun h =>
        hdisjLR_O r (List.mem_append_right _ hrR) r (List.mem_of_mem_take h) rfl
      have hr_not2 : r ∉ Omid ++ [c] := fun h => by
        rcases List.mem_append.mp h with h1' | h2'
        · exact hdisjLR_O r (List.mem_append_right _ hrR) r
            (List.mem_of_mem_drop (List.mem_of_mem_take h1')) rfl
        · exact hrc (List.mem_singleton.mp h2')
      rw [hs2_out r hr_not2, hs1_out r hr_not1]
    have ht_not : ∀ w, w ≠ o1 → w ≠ o0 → w ≠ c → readBit t5 w = readBit s2 w := by
      intro w h1' h2' h3'
      rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using h3'.symm),
        LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using h3'.symm),
        LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using h2'.symm),
        LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using h2'.symm),
        LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using h1'.symm)]
    have ht1_o1 : readBit t1 o1 = (readBit s2 r && readBit s2 c) := by
      have r' := LayeredCircuit.readBit_exec_singleton_of_mem hL0 (List.mem_singleton_self _) s2
      simp only [RevGate.target_toffoli, RevGate.controls_toffoli, List.all_cons, List.all_nil,
        Bool.and_true] at r'
      rw [r', hs2_o1, Bool.false_xor]
    have ht1_ne : ∀ w, w ≠ o1 → readBit t1 w = readBit s2 w := fun w hw =>
      LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hw.symm) s2
    have ht2_o0 : readBit t2 o0 = readBit s2 r := by
      have r' := LayeredCircuit.readBit_exec_singleton_of_mem hL1' (List.mem_singleton_self _) t1
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r'
      rw [r', ht1_ne o0 ho0o1, ht1_ne r hro1, hs2_o0, Bool.false_xor]
    have ht2_ne : ∀ w, w ≠ o0 → readBit t2 w = readBit t1 w := fun w hw =>
      LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hw.symm) t1
    have ht3_o0 : readBit t3 o0 = (readBit s2 r ^^ readBit s2 c) := by
      have r' := LayeredCircuit.readBit_exec_singleton_of_mem hL2 (List.mem_singleton_self _) t2
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r'
      rw [r', ht2_o0, ht2_ne c hco0, ht1_ne c hco1]
    have ht3_ne : ∀ w, w ≠ o0 → readBit t3 w = readBit t2 w := fun w hw =>
      LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hw.symm) t2
    have ht4_c : readBit t4 c = (readBit s2 c ^^ readBit s2 r) := by
      have r' := LayeredCircuit.readBit_exec_singleton_of_mem hL3 (List.mem_singleton_self _) t3
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r'
      rw [r', ht3_ne c hco0, ht2_ne c hco0, ht1_ne c hco1,
        ht3_ne r hro0, ht2_ne r hro0, ht1_ne r hro1]
    have ht4_ne : ∀ w, w ≠ c → readBit t4 w = readBit t3 w := fun w hw =>
      LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hw.symm) t3
    have ht5_c : readBit t5 c = false := by
      have r' := LayeredCircuit.readBit_exec_singleton_of_mem hL4 (List.mem_singleton_self _) t4
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r'
      rw [r', ht4_c, ht4_ne o0 hco0.symm, ht3_o0, Bool.xor_comm (readBit s2 c), Bool.xor_self]
    have ht5_ne : ∀ w, w ≠ c → readBit t5 w = readBit t4 w := fun w hw =>
      LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hw.symm) t4
    have ht5_o0 : readBit t5 o0 = (readBit s2 r ^^ readBit s2 c) := by
      rw [ht5_ne o0 hco0.symm, ht4_ne o0 hco0.symm, ht3_o0]
    have ht5_o1 : readBit t5 o1 = (readBit s2 r && readBit s2 c) := by
      rw [ht5_ne o1 hco1.symm, ht4_ne o1 hco1.symm, ht3_ne o1 ho0o1.symm, ht2_ne o1 ho0o1.symm,
        ht1_o1]
    refine ⟨?_, ?_⟩
    · have hO1_eq : readReg t5 (O.take 1) = readReg x (L.take 1) := by
        rw [← hs1_O0]
        refine readReg_congr fun w hw => ?_
        have hwc : w ≠ c := fun h =>
          hdisjLRO_c w (List.mem_append_right _ (List.mem_of_mem_take hw)) c
            (List.mem_singleton_self c) h
        have hwo0 : w ≠ o0 := fun h => (hO_dropn_not o0 (List.mem_cons_self ..)).1 (h ▸ hw)
        have hwo1 : w ≠ o1 := fun h =>
          (hO_dropn_not o1 (List.mem_cons_of_mem _ (List.mem_singleton_self _))).1 (h ▸ hw)
        have hw_not2 : w ∉ Omid ++ [c] := fun h => by
          rcases List.mem_append.mp h with h1' | h2'
          · exact nodup_take_drop_disj hndO 1 w hw w (List.mem_of_mem_take h1') rfl
          · exact hwc (List.mem_singleton.mp h2')
        rw [ht_not w hwo1 hwo0 hwc, hs2_out w hw_not2]
      have hOmid_eq : readReg t5 Omid = readReg s2 Omid := by
        refine readReg_congr fun w hw => ?_
        have hwc : w ≠ c := fun h =>
          hdisjLRO_c w (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
            c (List.mem_singleton_self c) h
        have hwo0 : w ≠ o0 := fun h =>
          (hO_dropn_not o0 (List.mem_cons_self ..)).2 (List.mem_append_left _ (h ▸ hw))
        have hwo1 : w ≠ o1 := fun h =>
          (hO_dropn_not o1 (List.mem_cons_of_mem _ (List.mem_singleton_self _))).2
            (List.mem_append_left _ (h ▸ hw))
        exact ht_not w hwo1 hwo0 hwc
      have hs1_Ldrop : readReg s1 (L.drop 1) = readReg x (L.drop 1) :=
        readReg_congr fun w hw => hs1_out w (fun h =>
          hdisjLR_O w (List.mem_append_left _ (List.mem_of_mem_drop hw)) w
            (List.mem_of_mem_take h) rfl)
      have hs1_Rtake : readReg s1 (R.take (n - 1)) = readReg x (R.take (n - 1)) :=
        readReg_congr fun w hw => hs1_out w (fun h =>
          hdisjLR_O w (List.mem_append_right _ (List.mem_of_mem_take hw)) w
            (List.mem_of_mem_take h) rfl)
      have hmid_carry : readReg s2 Omid + 2 ^ (n - 1) * (readBit s2 c).toNat =
          readReg x (L.drop 1) + readReg x (R.take (n - 1)) := by
        have hs2_sum' : readReg s2 (Omid ++ [c]) =
            readReg s1 (L.drop 1) + readReg s1 (R.take (n - 1)) := hs2_sum
        rw [← hs1_Ldrop, ← hs1_Rtake, ← hs2_sum', readReg_append]
        have hOmid_len : Omid.length = n - 1 := by simp [Omid]; omega
        rw [hOmid_len, readReg_cons, readReg_nil]
        cases readBit s2 c <;> simp
      have htop_val : readReg t5 [o0, o1] = (readBit x r).toNat + (readBit s2 c).toNat := by
        rw [readReg_cons, readReg_cons, readReg_nil, ht5_o0, ht5_o1, hs2_r]
        cases readBit x r <;> cases readBit s2 c <;> decide
      have hL_split : readReg x L = readReg x (L.take 1) + 2 * readReg x (L.drop 1) := by
        conv_lhs => rw [← List.take_append_drop 1 L]
        rw [readReg_append, List.length_take, hL, Nat.min_eq_left (by omega), pow_one]
      have hR_split :
          readReg x R = readReg x (R.take (n - 1)) + 2 ^ (n - 1) * (readBit x r).toNat := by
        have hReq : R = R.take (n - 1) ++ [r] := by
          have hdropR : R.drop (n - 1) = [r] := by
            refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
            have hi0 : i = 0 := by simp at hi2; omega
            subst hi0
            simp only [List.getElem_drop, add_zero, List.getElem_cons_zero, r]
            exact (getD_eq R 0 (by omega)).symm
          rw [← hdropR, List.take_append_drop]
        conv_lhs => rw [hReq]
        rw [readReg_append, List.length_take, hR, Nat.min_eq_left (by omega),
          readReg_cons, readReg_nil]
        cases readBit x r <;> simp
      conv_lhs => rw [hO_split]
      rw [readReg_append, readReg_append, hO1_eq, hOmid_eq, htop_val,
        List.length_append, List.length_take, hO, Nat.min_eq_left (by omega)]
      have hOmid_len : Omid.length = n - 1 := by simp [Omid]; omega
      rw [hOmid_len, show 1 + (n - 1) = n by omega, hL_split, hR_split, pow_one]
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ', show (n - 1) + 1 = n by omega]
      rw [hpow]
      linarith
    · intro w hwO
      by_cases hwc : w = c
      · subst hwc; rw [ht5_c, hzeroC]
      · have hwo0 : w ≠ o0 := fun h => hwO (h ▸ ho0O)
        have hwo1 : w ≠ o1 := fun h => hwO (h ▸ ho1O)
        have hw_not2 : w ∉ Omid ++ [c] := fun h => by
          rcases List.mem_append.mp h with h1' | h2'
          · exact hwO (List.mem_of_mem_drop (List.mem_of_mem_take h1'))
          · exact hwc (List.mem_singleton.mp h2')
        have hw_not1 : w ∉ O.take 1 := fun h => hwO (List.mem_of_mem_take h)
        rw [ht_not w hwo1 hwo0 hwc, hs2_out w hw_not2, hs1_out w hw_not1]
  · -- Case 2: 2 ≤ sL, sR = 1 (Stage 3 is empty)
    subst hR1
    simp only [regLen, hL1, ↓reduceIte] at hL hR
    rw [LayeredCircuit.exec_nil]
    set Cq := qclaCircuit n (L.drop sL) R (O.drop sL) anc
    have hdisj_par : ∀ w ∈ LayeredCircuit.wires [suffixCopyLayer sL L O],
        w ∉ LayeredCircuit.wires Cq :=
      suffix_qcla_disj (by omega) (by omega) hnd (by simp; omega) hR (by simp; omega) hanc
        (fun _ h => h) (fun _ h => List.mem_append_left _ h)
    rw [LayeredCircuit.exec_parTwo hdisj_par]
    set s1 := LayeredCircuit.exec [suffixCopyLayer sL L O] x
    obtain ⟨hs1_Olo, hs1_out⟩ := exec_suffixCopyLayer (k := sL) (by omega) (by omega) hndLO hltLO x
      (fun w hw => hzeroO w (List.mem_of_mem_take hw))
    have hndQ := sub_qcla_nodup (A := L.drop sL) (B := R) (Z := O.drop sL)
      hnd hndL.drop hndR hndO.drop
      (fun _ h => List.mem_of_mem_drop h) (fun _ h => h)
      (fun _ h => List.mem_append_left _ (List.mem_of_mem_drop h))
    have hltQ : ∀ w ∈ L.drop sL ++ R ++ O.drop sL ++ anc, w < W := fun w hw => by
      apply hlt; simp only [List.mem_append] at hw ⊢
      rcases hw with (((h1' | h2') | h3') | h4')
      · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop h1'))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2')))
      · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop h3')))
      · exact Or.inr h4'
    set s2 := LayeredCircuit.exec Cq s1
    obtain ⟨hs2_sum, hs2_out⟩ := qclaCircuit_exec (m := n) (by omega)
      (by simp; omega) hR (by simp; omega) hanc hndQ hltQ s1
      (fun w hw => by
        rw [hs1_out w (fun h => nodup_take_drop_disj hndO sL w h w hw rfl)]
        exact hzeroO w (List.mem_of_mem_drop hw))
      (fun w hw => by
        rw [hs1_out w (fun h => hdisjLROc_Anc w (List.mem_append_left _
          (List.mem_append_right _ (List.mem_of_mem_take h))) w hw rfl), hzeroA w hw])
    refine ⟨?_, ?_⟩
    · have hOlo_eq : readReg s2 (O.take sL) = readReg x (L.take sL) := by
        rw [← hs1_Olo]
        exact readReg_congr fun w hw =>
          hs2_out w (fun h => nodup_take_drop_disj hndO sL w hw w h rfl)
      have hs1_Lhi : readReg s1 (L.drop sL) = readReg x (L.drop sL) :=
        readReg_congr fun w hw => hs1_out w (fun h =>
          hdisjLR_O w (List.mem_append_left _ (List.mem_of_mem_drop hw)) w
            (List.mem_of_mem_take h) rfl)
      have hs1_R : readReg s1 R = readReg x R :=
        readReg_congr fun w hw => hs1_out w (fun h =>
          hdisjLR_O w (List.mem_append_right _ hw) w (List.mem_of_mem_take h) rfl)
      conv_lhs => rw [← List.take_append_drop sL O]
      rw [readReg_append, hOlo_eq, hs2_sum, hs1_Lhi, hs1_R,
        List.length_take, hO, Nat.min_eq_left (by omega)]
      have hL_split : readReg x L = readReg x (L.take sL) + 2 ^ sL * readReg x (L.drop sL) := by
        conv_lhs => rw [← List.take_append_drop sL L]
        rw [readReg_append, List.length_take, hL, Nat.min_eq_left (by omega)]
      rw [hL_split]; ring
    · intro w hwO
      rw [hs2_out w (fun h => hwO (List.mem_of_mem_drop h)),
        hs1_out w (fun h => hwO (List.mem_of_mem_take h))]
  · -- Case 3: 2 ≤ sL, 2 ≤ sR (full 3-stage modified adder with carryPropCircuit)
    simp only [regLen, hL1, hR1, ↓reduceIte] at hL hR
    set Omid := (O.drop sL).take n
    set Ohi := O.drop (sL + n)
    set Cq := qclaCircuit n (L.drop sL) (R.take n) (Omid ++ [c]) anc
    have hdisj_par : ∀ w ∈ LayeredCircuit.wires [suffixCopyLayer sL L O],
        w ∉ LayeredCircuit.wires Cq :=
      suffix_qcla_disj (by omega) (by omega) hnd (by simp; omega) (by simp; omega)
        (by simp [Omid]; omega) hanc (fun _ h => List.mem_of_mem_take h) fun _ h => by
          rcases List.mem_append.mp h with h1' | h2'
          · exact List.mem_append_left _ (List.mem_of_mem_take h1')
          · exact List.mem_append_right _ h2'
    rw [LayeredCircuit.exec_parTwo hdisj_par]
    set s1 := LayeredCircuit.exec [suffixCopyLayer sL L O] x
    obtain ⟨hs1_Olo, hs1_out⟩ := exec_suffixCopyLayer (k := sL) (by omega) (by omega) hndLO hltLO x
      (fun w hw => hzeroO w (List.mem_of_mem_take hw))
    have hZnd : (Omid ++ [c]).Nodup := List.nodup_append.mpr
      ⟨hndO.drop.take, List.nodup_singleton c, fun a ha b hb =>
        hdisjLRO_c a (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take ha)))
          b hb⟩
    have hndQ := sub_qcla_nodup (A := L.drop sL) (B := R.take n) (Z := Omid ++ [c])
      hnd hndL.drop hndR.take hZnd
      (fun _ h => List.mem_of_mem_drop h) (fun _ h => List.mem_of_mem_take h)
      (fun _ h => by
        rcases List.mem_append.mp h with h1' | h2'
        · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take h1'))
        · exact List.mem_append_right _ h2')
    have hltQ : ∀ w ∈ L.drop sL ++ R.take n ++ (Omid ++ [c]) ++ anc, w < W := fun w hw => by
      apply hlt; simp only [List.mem_append] at hw ⊢
      rcases hw with (((h1' | h2') | (h3' | h4')) | h5')
      · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop h1'))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_of_mem_take h2'))))
      · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h3'))))
      · exact Or.inl (Or.inr h4')
      · exact Or.inr h5'
    have hnotOlo_Omidc : ∀ w ∈ Omid ++ [c], w ∉ O.take sL := fun w hw hOlo => by
      rcases List.mem_append.mp hw with h1' | h2'
      · exact nodup_take_drop_disj hndO sL w hOlo w (List.mem_of_mem_take h1') rfl
      · exact hdisjLRO_c w (List.mem_append_right _ (List.mem_of_mem_take hOlo)) w h2' rfl
    have hnotOlo_anc : ∀ w ∈ anc, w ∉ O.take sL := fun w hw hOlo =>
      hdisjLROc_Anc w (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take hOlo)))
        w hw rfl
    set s2 := LayeredCircuit.exec Cq s1
    obtain ⟨hs2_sum, hs2_out⟩ := qclaCircuit_exec (m := n) (by omega)
      (by simp; omega) (by simp; omega) (by simp [Omid]; omega) hanc hndQ hltQ s1
      (fun w hw => by
        rw [hs1_out w (hnotOlo_Omidc w hw)]
        rcases List.mem_append.mp hw with h1' | h2'
        · exact hzeroO w (List.mem_of_mem_drop (List.mem_of_mem_take h1'))
        · rw [List.mem_singleton.mp h2']; exact hzeroC)
      (fun w hw => by rw [hs1_out w (hnotOlo_anc w hw), hzeroA w hw])
    have hO_split : O = O.take sL ++ Omid ++ Ohi := by
      have h1' : O.drop sL = Omid ++ Ohi := by
        simp only [Omid, Ohi, ← List.drop_drop]
        exact (List.take_append_drop n (O.drop sL)).symm
      rw [List.append_assoc, ← h1', List.take_append_drop]
    have hO_disj_hi : ∀ w ∈ Ohi, w ∉ O.take sL ∧ w ∉ Omid ++ [c] := by
      have hnd3 : (O.take sL ++ Omid ++ Ohi).Nodup := hO_split ▸ hndO
      have ⟨_, _, hd12_3⟩ := List.nodup_append.mp hnd3
      intro w hw
      refine ⟨fun h => hd12_3 w (List.mem_append_left _ h) w hw rfl, fun h => ?_⟩
      rcases List.mem_append.mp h with hmid | hc'
      · exact hd12_3 w (List.mem_append_right _ hmid) w hw rfl
      · exact hdisjLRO_c w (List.mem_append_right _ (List.mem_of_mem_drop hw)) w hc' rfl
    have hanc' : draperAncCount (sR - 1) ≤ anc.length :=
      le_trans (draperAncCount_mono (by omega)) hanc
    have hndRc : (R.drop n ++ [c]).Nodup := List.nodup_append.mpr
      ⟨hndR.drop, List.nodup_singleton c, fun a ha b hb =>
        hdisjLRO_c a (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop ha)))
          b hb⟩
    have hndRcO : (R.drop n ++ [c] ++ Ohi).Nodup := List.nodup_append.mpr
      ⟨hndRc, hndO.drop, fun a ha b hb => by
        rcases List.mem_append.mp ha with hR' | hc'
        · exact hdisjLR_O a (List.mem_append_right _ (List.mem_of_mem_drop hR')) b
            (List.mem_of_mem_drop hb)
        · exact (hdisjLRO_c b (List.mem_append_right _ (List.mem_of_mem_drop hb)) a hc').symm⟩
    have hndCP : (R.drop n ++ [c] ++ Ohi ++ anc).Nodup := List.nodup_append.mpr
      ⟨hndRcO, hndAnc, fun a ha b hb => by
        apply hdisjLROc_Anc a _ b hb
        rcases List.mem_append.mp ha with hRc | hO'
        · rcases List.mem_append.mp hRc with hR' | hc'
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_of_mem_drop hR')))
          · exact List.mem_append_right _ hc'
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop hO'))⟩
    have hltCP : ∀ w ∈ R.drop n ++ [c] ++ Ohi ++ anc, w < W := fun w hw => by
      apply hlt; simp only [List.mem_append] at hw ⊢
      rcases hw with (((h1' | h2') | h3') | h4')
      · exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop h1'))))
      · exact Or.inl (Or.inr h2')
      · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop h3')))
      · exact Or.inr h4'
    have hs1_Lhi : readReg s1 (L.drop sL) = readReg x (L.drop sL) :=
      readReg_congr fun w hw => hs1_out w (fun h =>
        hdisjLR_O w (List.mem_append_left _ (List.mem_of_mem_drop hw)) w
          (List.mem_of_mem_take h) rfl)
    have hs1_Rlo : readReg s1 (R.take n) = readReg x (R.take n) :=
      readReg_congr fun w hw => hs1_out w (fun h =>
        hdisjLR_O w (List.mem_append_right _ (List.mem_of_mem_take hw)) w
          (List.mem_of_mem_take h) rfl)
    have hs2_Rhi : readReg s2 (R.drop n) = readReg x (R.drop n) :=
      readReg_congr fun w hw => by
        have hwR := List.mem_of_mem_drop hw
        have hnot2 : w ∉ Omid ++ [c] := fun h => by
          rcases List.mem_append.mp h with h1' | h2'
          · exact hdisjLR_O w (List.mem_append_right _ hwR) w
              (List.mem_of_mem_drop (List.mem_of_mem_take h1')) rfl
          · exact hdisjLRO_c w (List.mem_append_left _ (List.mem_append_right _ hwR)) w h2' rfl
        have hnot1 : w ∉ O.take sL := fun h =>
          hdisjLR_O w (List.mem_append_right _ hwR) w (List.mem_of_mem_take h) rfl
        rw [hs2_out w hnot2, hs1_out w hnot1]
    have hmid_carry : readReg s2 Omid + 2 ^ n * (readBit s2 c).toNat =
        readReg x (L.drop sL) + readReg x (R.take n) := by
      have hs2_sum' : readReg s2 (Omid ++ [c]) = readReg s1 (L.drop sL) + readReg s1 (R.take n) :=
        hs2_sum
      rw [← hs1_Lhi, ← hs1_Rlo, ← hs2_sum', readReg_append]
      have hOmid_len : Omid.length = n := by simp [Omid]; omega
      rw [hOmid_len, readReg_cons, readReg_nil]
      cases readBit s2 c <;> simp
    have hL_split : readReg x L = readReg x (L.take sL) + 2 ^ sL * readReg x (L.drop sL) := by
      conv_lhs => rw [← List.take_append_drop sL L]
      rw [readReg_append, List.length_take, hL, Nat.min_eq_left (by omega)]
    have hR_split : readReg x R = readReg x (R.take n) + 2 ^ n * readReg x (R.drop n) := by
      conv_lhs => rw [← List.take_append_drop n R]
      rw [readReg_append, List.length_take, hR, Nat.min_eq_left (by omega)]
    have hno_ovf : readReg s2 (R.drop n) + (readBit s2 c).toNat < 2 ^ sR := by
      rw [hs2_Rhi]
      have hfull : readReg x (L.take sL) + 2 ^ sL * readReg s2 Omid +
          2 ^ (sL + n) * (readReg x (R.drop n) + (readBit s2 c).toNat) =
          readReg x L + 2 ^ sL * readReg x R := by
        rw [hL_split, hR_split, pow_add]
        have : 2 ^ sL * (readReg s2 Omid + 2 ^ n * (readBit s2 c).toNat) =
            2 ^ sL * (readReg x (L.drop sL) + readReg x (R.take n)) :=
          congrArg (2 ^ sL * ·) hmid_carry
        linarith
      have hpow : 2 ^ (n + sL + sR) = 2 ^ (sL + n) * 2 ^ sR := by
        rw [← pow_add, show sL + n + sR = n + sL + sR by omega]
      rw [hpow] at hltSum
      by_contra hge
      have hle : 2 ^ sR ≤ readReg x (R.drop n) + (readBit s2 c).toNat := by omega
      have hmul := Nat.mul_le_mul_left (2 ^ (sL + n)) hle
      omega
    set s3 := LayeredCircuit.exec (carryPropCircuit sR (R.drop n) c Ohi anc) s2
    obtain ⟨hs3_Ohi, hs3_c, hs3_out⟩ := carryPropCircuit_exec hsR (by simp; omega)
      (by simp [Ohi]; omega) hanc' hndCP hltCP s2
      (fun w hw => by
        have ⟨h1', h2'⟩ := hO_disj_hi w hw
        rw [hs2_out w h2', hs1_out w h1', hzeroO w (List.mem_of_mem_drop hw)])
      (fun w hw => by
        have hnot2 : w ∉ Omid ++ [c] := fun h => by
          rcases List.mem_append.mp h with h1' | h2'
          · exact hdisjLROc_Anc w (List.mem_append_left _ (List.mem_append_right _
              (List.mem_of_mem_drop (List.mem_of_mem_take h1')))) w hw rfl
          · exact hdisjLROc_Anc w (List.mem_append_right _ h2') w hw rfl
        rw [hs2_out w hnot2, hs1_out w (hnotOlo_anc w hw), hzeroA w hw])
      hno_ovf
    refine ⟨?_, ?_⟩
    · have hOlo_eq : readReg s3 (O.take sL) = readReg x (L.take sL) := by
        rw [← hs1_Olo]
        refine readReg_congr fun w hw => ?_
        have hnot3 : w ∉ c :: Ohi := fun h => by
          rcases List.mem_cons.mp h with rfl | hhi
          · exact hdisjLRO_c w (List.mem_append_right _ (List.mem_of_mem_take hw)) w
              (List.mem_singleton_self _) rfl
          · exact (hO_disj_hi w hhi).1 hw
        have hnot2 : w ∉ Omid ++ [c] := fun h => hnotOlo_Omidc w h hw
        rw [hs3_out w hnot3, hs2_out w hnot2]
      have hOmid_eq : readReg s3 Omid = readReg s2 Omid :=
        readReg_congr fun w hw => hs3_out w fun h => by
          rcases List.mem_cons.mp h with rfl | hhi
          · exact hdisjLRO_c w (List.mem_append_right _ (List.mem_of_mem_drop
              (List.mem_of_mem_take hw))) w (List.mem_singleton_self _) rfl
          · exact (hO_disj_hi w hhi).2 (List.mem_append_left _ hw)
      conv_lhs => rw [hO_split]
      rw [readReg_append, readReg_append, hOlo_eq, hOmid_eq, hs3_Ohi, hs2_Rhi,
        List.length_append, List.length_take, hO, Nat.min_eq_left (by omega)]
      have hOmid_len : Omid.length = n := by simp [Omid]; omega
      rw [hOmid_len, hL_split, hR_split, pow_add]
      have : 2 ^ sL * (readReg s2 Omid + 2 ^ n * (readBit s2 c).toNat) =
          2 ^ sL * (readReg x (L.drop sL) + readReg x (R.take n)) :=
        congrArg (2 ^ sL * ·) hmid_carry
      linarith
    · intro w hwO
      by_cases hwc : w = c
      · subst hwc; rw [hs3_c, hzeroC]
      · have hnot3 : w ∉ c :: Ohi := fun h => by
          rcases List.mem_cons.mp h with rfl | hhi
          · exact hwc rfl
          · exact hwO (List.mem_of_mem_drop hhi)
        have hnot2 : w ∉ Omid ++ [c] := fun h => by
          rcases List.mem_append.mp h with hmid | hc'
          · exact hwO (List.mem_of_mem_drop (List.mem_of_mem_take hmid))
          · exact hwc (List.mem_singleton.mp hc')
        have hnot1 : w ∉ O.take sL := fun h => hwO (List.mem_of_mem_take h)
        rw [hs3_out w hnot3, hs2_out w hnot2, hs1_out w hnot1]

theorem modifiedAdderCircuit_eq (n sL sR : ℕ) (L R O : List ℕ) (c : ℕ) (anc : List ℕ) :
    modifiedAdderCircuit n sL sR L R O c anc =
      modifiedAdderStage12 n sL sR L R O c anc ++ modifiedAdderStage3 n sL sR R O c anc := by
  rfl

/-- On any state `u` when `2 ≤ sL`, `modifiedAdderCircuit` leaves bit `0` of the left input
`L.getD 0 0` unchanged and XORs it into bit `0` of the output `O.getD 0 0`. -/
theorem modifiedAdderCircuit_exec_head {W n sL sR : ℕ} {L R O anc : List ℕ} {c : ℕ}
    (hn : 2 ≤ n) (hsL : 2 ≤ sL) (hsR : 1 ≤ sR) (hsRn : sR ≤ n)
    (hL : L.length = regLen n sL) (hR : R.length = regLen n sR) (hO : O.length = n + sL + sR)
    (hanc : draperAncCount n ≤ anc.length)
    (hnd : (L ++ R ++ O ++ [c] ++ anc).Nodup)
    (hlt : ∀ w ∈ L ++ R ++ O ++ [c] ++ anc, w < W)
    (u : Fin W → Bool) :
    let y := LayeredCircuit.exec (modifiedAdderCircuit n sL sR L R O c anc) u
    readBit y (L.getD 0 0) = readBit u (L.getD 0 0) ∧
    readBit y (O.getD 0 0) = (readBit u (O.getD 0 0) ^^ readBit u (L.getD 0 0)) := by
  have hLlen : L.length = n + sL := by rw [hL, regLen_of_ne_one (by omega)]
  have ⟨hndLROc, _, hdisjLROc_Anc⟩ := List.nodup_append.mp hnd
  have ⟨hndLRO, _, hdisjLRO_c⟩ := List.nodup_append.mp hndLROc
  have ⟨hndLR, hndO, hdisjLR_O⟩ := List.nodup_append.mp hndLRO
  have ⟨hndL, _, hdisjL_R⟩ := List.nodup_append.mp hndLR
  have hndLO : (L ++ O).Nodup := List.nodup_append.mpr ⟨hndL, hndO, fun a ha b hb =>
    hdisjLR_O a (List.mem_append_left _ ha) b hb⟩
  have hL0_take : L.getD 0 0 ∈ L.take sL := by
    have h0 : 0 < (L.take sL).length := by simp; omega
    have hm := List.getElem_mem h0
    rw [getD_eq L 0 (by omega)]
    simpa [List.getElem_take] using hm
  have hO0_take : O.getD 0 0 ∈ O.take sL := by
    have h0 : 0 < (O.take sL).length := by simp; omega
    have hm := List.getElem_mem h0
    rw [getD_eq O 0 (by omega)]
    simpa [List.getElem_take] using hm
  have hL0_mem : L.getD 0 0 ∈ L := List.mem_of_mem_take hL0_take
  have hO0_mem : O.getD 0 0 ∈ O := List.mem_of_mem_take hO0_take
  have hLv : RevLayer.Valid W (suffixCopyLayer sL L O) := by
    rw [RevLayer.valid_iff]
    refine ⟨nodup_cnot_range hndLO (by omega) (by omega), fun w hw => ?_⟩
    rcases List.mem_append.mp (suffixCopyLayer_wires_subset (by omega) (by omega) w hw) with
      hLm | hOm
    · refine hlt w ?_
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_take hLm))))
    · refine hlt w ?_
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_take hOm)))
  have hsuf_L0 : readBit (LayeredCircuit.exec [suffixCopyLayer sL L O] u) (L.getD 0 0) =
      readBit u (L.getD 0 0) := by
    refine LayeredCircuit.readBit_exec_singleton_of_forall_ne (fun g hg heq => ?_) u
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hilt := List.mem_range.mp hi
    simp only [RevGate.target_cnot] at heq
    have hOi : O.getD i 0 ∈ O := by rw [getD_eq O 0 (by omega)]; exact List.getElem_mem _
    exact hdisjLR_O _ (List.mem_append_left _ hL0_mem) _ hOi heq.symm
  have hsuf_O0 : readBit (LayeredCircuit.exec [suffixCopyLayer sL L O] u) (O.getD 0 0) =
      (readBit u (O.getD 0 0) ^^ readBit u (L.getD 0 0)) := by
    have hg0 : RevGate.cnot (L.getD 0 0) (O.getD 0 0) ∈ suffixCopyLayer sL L O :=
      List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
    have hr := LayeredCircuit.readBit_exec_singleton_of_mem hLv hg0 u
    simpa only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
      Bool.and_true] using hr
  have hsL_ne1 : sL ≠ 1 := by omega
  have hL0_in_suf : L.getD 0 0 ∈ LayeredCircuit.wires [suffixCopyLayer sL L O] := by
    refine LayeredCircuit.mem_wires_iff.mpr ⟨suffixCopyLayer sL L O, List.mem_singleton_self _, ?_⟩
    refine RevLayer.mem_wires_iff.mpr ⟨RevGate.cnot (L.getD 0 0) (O.getD 0 0),
      List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩, by simp⟩
  have hO0_in_suf : O.getD 0 0 ∈ LayeredCircuit.wires [suffixCopyLayer sL L O] := by
    refine LayeredCircuit.mem_wires_iff.mpr ⟨suffixCopyLayer sL L O, List.mem_singleton_self _, ?_⟩
    refine RevLayer.mem_wires_iff.mpr ⟨RevGate.cnot (L.getD 0 0) (O.getD 0 0),
      List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩, by simp⟩
  unfold modifiedAdderCircuit modifiedAdderStage12 modifiedAdderStage3
  dsimp only
  simp only [hsL_ne1, ↓reduceIte, LayeredCircuit.exec_append]
  split_ifs with hR1
  · have hRlen : R.length = n := by rw [hR, hR1, regLen_one]
    have hdisj := suffix_qcla_disj (k := sL) (m := n) (L := L) (R := R) (O := O) (anc := anc)
      (B := R) (Z := O.drop sL) (c := c) (by omega) (by omega) hnd
      (by simp; omega) hRlen (by simp; omega) hanc (fun _ h => h)
      (fun w hw => List.mem_append_left _ hw)
    rw [LayeredCircuit.exec_nil, LayeredCircuit.exec_parTwo hdisj]
    exact ⟨by rw [LayeredCircuit.readBit_exec_of_notMem_wires (hdisj _ hL0_in_suf), hsuf_L0],
      by rw [LayeredCircuit.readBit_exec_of_notMem_wires (hdisj _ hO0_in_suf), hsuf_O0]⟩
  · have hRlen : R.length = n + sR := by rw [hR, regLen_of_ne_one hR1]
    have hdisj := suffix_qcla_disj (k := sL) (m := n) (L := L) (R := R) (O := O) (anc := anc)
      (B := R.take n) (Z := (O.drop sL).take n ++ [c]) (c := c) (by omega) (by omega) hnd
      (by simp; omega) (by simp; omega) (by simp; omega) hanc
      (fun _ h => List.mem_of_mem_take h)
      (fun w hw => by
        rcases List.mem_append.mp hw with h1 | h2
        · exact List.mem_append_left _ (List.mem_of_mem_take h1)
        · exact List.mem_append_right _ h2)
    have hcp_not : ∀ w, w ∈ L.take sL ∨ w ∈ O.take sL →
        w ∉ LayeredCircuit.wires (carryPropCircuit sR (R.drop n) c (O.drop (sL + n)) anc) := by
      intro w hw hmem
      have hanc' : draperAncCount (sR - 1) ≤ anc.length :=
        le_trans (draperAncCount_mono (by omega)) hanc
      have hsub := carryPropCircuit_wires_subset (by simp; omega) (by simp; omega) hanc' w hmem
      simp only [List.mem_append, List.mem_singleton] at hsub
      rcases hw with hwL | hwO
      · rcases hsub with (((h1 | rfl) | h3) | h4)
        · exact hdisjL_R _ (List.mem_of_mem_take hwL) _ (List.mem_of_mem_drop h1) rfl
        · exact hdisjLRO_c _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_of_mem_take hwL))) _ (List.mem_singleton_self _) rfl
        · exact hdisjLR_O _ (List.mem_append_left _ (List.mem_of_mem_take hwL)) _
            (List.mem_of_mem_drop h3) rfl
        · exact hdisjLROc_Anc _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_of_mem_take hwL)))) _ h4 rfl
      · rcases hsub with (((h1 | rfl) | h3) | h4)
        · exact hdisjLR_O _ (List.mem_append_right _ (List.mem_of_mem_drop h1)) _
            (List.mem_of_mem_take hwO) rfl
        · exact hdisjLRO_c _ (List.mem_append_right _ (List.mem_of_mem_take hwO)) _
            (List.mem_singleton_self _) rfl
        · have hdrop : w ∈ O.drop sL := by
            rw [← List.drop_drop] at h3
            exact List.mem_of_mem_drop h3
          exact nodup_take_drop_disj hndO sL _ hwO _ hdrop rfl
        · exact hdisjLROc_Anc _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_of_mem_take hwO))) _ h4 rfl
    rw [LayeredCircuit.exec_parTwo hdisj]
    refine ⟨?_, ?_⟩
    · rw [LayeredCircuit.readBit_exec_of_notMem_wires (hcp_not _ (Or.inl hL0_take)),
        LayeredCircuit.readBit_exec_of_notMem_wires (hdisj _ hL0_in_suf), hsuf_L0]
    · rw [LayeredCircuit.readBit_exec_of_notMem_wires (hcp_not _ (Or.inr hO0_take)),
        LayeredCircuit.readBit_exec_of_notMem_wires (hdisj _ hO0_in_suf), hsuf_O0]

end Papers.arxiv_2604_09847
