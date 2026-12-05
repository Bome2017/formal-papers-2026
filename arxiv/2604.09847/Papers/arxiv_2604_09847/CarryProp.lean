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

public import Papers.arxiv_2604_09847.QCLA
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carry-Propagation Adder (`carry_propagation` Stage)

This module formalizes the `carry_propagation` stage (Stage 3 of Section 2.4.1 in Sun and
Borissov, `arXiv:2604.09847`), adding a single carry-in qubit `c` to an `m`-bit register `A`
into a clean `m`-bit output register `Z` using `draperPrefixCircuit (m - 1)` without allocating
zero-padded input registers, and automatically uncomputing `c` back to `false` via two trailing
CNOT gates.

## Main definitions

* `Papers.arxiv_2604_09847.carryPropCircuit`: `m`-bit + `1`-bit carry-propagation adder with
  automatic carry uncomputation.

## Main results

* `Papers.arxiv_2604_09847.carryPropCircuit_wires_subset`,
  `Papers.arxiv_2604_09847.carryPropCircuit_valid`: wire containment and validity.
* `Papers.arxiv_2604_09847.carryPropCircuit_depth_le`,
  `Papers.arxiv_2604_09847.carryPropCircuit_hasToffoli_eq_false`,
  `Papers.arxiv_2604_09847.carryPropCircuit_toffoliCount_le`,
  `Papers.arxiv_2604_09847.carryPropCircuit_gateCount_le`: depth, Toffoli-layer, Toffoli-count,
  and gate-count bounds.
* `Papers.arxiv_2604_09847.carryPropCircuit_exec`: exact arithmetic correctness and automatic
  restoration of `c`, `A`, and `anc`.
-/

public section

namespace Papers.arxiv_2604_09847

open Cslib.Quantum

private theorem getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem nodup_cnot_range {L₁ L₂ : List ℕ} (hnd : (L₁ ++ L₂).Nodup) {k : ℕ}
    (h1 : k ≤ L₁.length) (h2 : k ≤ L₂.length) :
    (RevLayer.wires ((List.range k).map fun i =>
      RevGate.cnot (L₁.getD i 0) (L₂.getD i 0))).Nodup := by
  have hnd1 := (List.nodup_append.mp hnd).1
  have hnd2 := (List.nodup_append.mp hnd).2.1
  have hdisj := (List.nodup_append.mp hnd).2.2
  have hgen : ∀ (xs : List ℕ), xs.Nodup → (∀ i ∈ xs, i < k) →
      (RevLayer.wires (xs.map fun i => RevGate.cnot (L₁.getD i 0) (L₂.getD i 0))).Nodup := by
    intro xs hxs hlt
    induction xs with
    | nil => simp
    | cons i is ih =>
      rw [List.nodup_cons] at hxs
      have hi : i < k := hlt i (List.mem_cons_self ..)
      have his : ∀ j ∈ is, j < k := fun j hj => hlt j (List.mem_cons_of_mem _ hj)
      rw [List.map_cons, RevLayer.wires_cons, List.nodup_append]
      have hL1i : L₁.getD i 0 ∈ L₁ := by rw [getD_eq L₁ 0 (by omega)]; exact List.getElem_mem _
      have hL2i : L₂.getD i 0 ∈ L₂ := by rw [getD_eq L₂ 0 (by omega)]; exact List.getElem_mem _
      refine ⟨?_, ih hxs.2 his, ?_⟩
      · simp only [RevGate.wires_cnot, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_false_eq_true]
        exact (hdisj _ hL1i _ hL2i).symm
      · intro a ha b hb heq
        subst heq
        rw [RevLayer.mem_wires_iff] at hb
        obtain ⟨g, hg, hgw⟩ := hb
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
        have hjlt := his j hj
        have hL1j : L₁.getD j 0 ∈ L₁ := by rw [getD_eq L₁ 0 (by omega)]; exact List.getElem_mem _
        have hL2j : L₂.getD j 0 ∈ L₂ := by rw [getD_eq L₂ 0 (by omega)]; exact List.getElem_mem _
        simp only [RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at ha hgw
        rcases ha with rfl | rfl <;> rcases hgw with h | h
        · rw [getD_eq L₂ 0 (by omega), getD_eq L₂ 0 (by omega),
            List.Nodup.getElem_inj_iff hnd2] at h
          exact hxs.1 (h ▸ hj)
        · exact hdisj _ hL1j _ hL2i h.symm
        · exact hdisj _ hL1i _ hL2j h
        · rw [getD_eq L₁ 0 (by omega), getD_eq L₁ 0 (by omega),
            List.Nodup.getElem_inj_iff hnd1] at h
          exact hxs.1 (h ▸ hj)
  exact hgen _ List.nodup_range fun i hi => List.mem_range.mp hi

theorem toffoliCount_eq_zero_of_cnot (L : RevLayer)
    (h : ∀ g ∈ L, g.isToffoli = false) : RevLayer.toffoliCount L = 0 := by
  induction L with
  | nil => simp
  | cons g gs ih =>
    simp [h g (List.mem_cons_self ..), ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')]

/-- Carry-propagation circuit adding a 1-bit carry wire `c` to an `m`-bit register `A` into a
clean `m`-bit output register `Z` (when `readReg x A + (readBit x c).toNat < 2 ^ m`), using
`draperAncCount (m - 1)` clean ancillas `anc`. Leaves `A` unchanged, restores `anc` to `false`,
and uncomputes `c` back to `false` via two trailing CNOT gates (`A[0] → c` and `Z[0] → c`). -/
def carryPropCircuit (m : ℕ) (A : List ℕ) (c : ℕ) (Z anc : List ℕ) : LayeredCircuit :=
  if m = 0 then []
  else if m = 1 then
    [ [RevGate.cnot (A.getD 0 0) (Z.getD 0 0)],
      [RevGate.cnot c (Z.getD 0 0)],
      [RevGate.cnot (A.getD 0 0) c],
      [RevGate.cnot (Z.getD 0 0) c] ]
  else
    let initTof : RevLayer := [RevGate.toffoli (A.getD 0 0) c (Z.getD 1 0)]
    let fin1 : RevLayer := (List.range m).map fun i =>
      RevGate.cnot (A.getD i 0) (Z.getD i 0)
    let fin2 : RevLayer := [RevGate.cnot c (Z.getD 0 0)]
    let fin3 : RevLayer := [RevGate.cnot (A.getD 0 0) c]
    let fin4 : RevLayer := [RevGate.cnot (Z.getD 0 0) c]
    [initTof] ++ draperPrefixCircuit (m - 1) A Z anc ++ [fin1, fin2, fin3, fin4]

theorem carryPropCircuit_wires_subset {m : ℕ} {A Z anc : List ℕ} {c : ℕ}
    (hA : A.length = m) (hZ : Z.length = m) (hanc : draperAncCount (m - 1) ≤ anc.length) :
    ∀ w ∈ LayeredCircuit.wires (carryPropCircuit m A c Z anc),
      w ∈ A ++ [c] ++ Z ++ anc := by
  intro w hw
  rw [LayeredCircuit.mem_wires_iff] at hw
  obtain ⟨L', hL', hwL⟩ := hw
  unfold carryPropCircuit at hL'
  dsimp only at hL'
  split_ifs at hL' with hm0 hm1
  · simp at hL'
  · subst hm1
    have hA0 : A.getD 0 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
    have hZ0 : Z.getD 0 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
    have hc : c ∈ [c] := List.mem_singleton_self c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl | rfl | rfl <;>
      simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil,
        RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hwL <;>
      rcases hwL with h | h <;> rw [h] <;> simp only [List.mem_append] <;> tauto
  · have hm2 : 2 ≤ m := by omega
    have hA0 : A.getD 0 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
    have hZ0 : Z.getD 0 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
    have hZ1 : Z.getD 1 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
    have hc : c ∈ [c] := List.mem_singleton_self c
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL'
    rcases hL' with (rfl | hd) | (rfl | rfl | rfl | rfl)
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil,
        RevGate.wires_toffoli, List.mem_cons, List.not_mem_nil, or_false] at hwL
      rcases hwL with h | h | h <;> rw [h] <;> simp only [List.mem_append] <;> tauto
    · have hw_draper : w ∈ LayeredCircuit.wires (draperPrefixCircuit (m - 1) A Z anc) :=
        LayeredCircuit.mem_wires_iff.mpr ⟨L', hd, hwL⟩
      have hsub := draperPrefixCircuit_wires_subset (q := m - 1) (P0 := A) (Z := Z) (anc := anc)
        (by omega) (by omega) hanc w hw_draper
      simp only [List.mem_append] at hsub ⊢
      tauto
    · rw [RevLayer.mem_wires_iff] at hwL
      obtain ⟨g, hg, hgw⟩ := hwL
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have hilt := List.mem_range.mp hi
      simp only [RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hgw
      rcases hgw with h | h <;> rw [h]
      · exact List.mem_append_left _ (List.mem_append_right _
          (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _)))
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil,
        RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hwL
      rcases hwL with h | h <;> rw [h] <;> simp only [List.mem_append] <;> tauto
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil,
        RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hwL
      rcases hwL with h | h <;> rw [h] <;> simp only [List.mem_append] <;> tauto
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil,
        RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hwL
      rcases hwL with h | h <;> rw [h] <;> simp only [List.mem_append] <;> tauto

theorem carryPropCircuit_valid {W m : ℕ} {A Z anc : List ℕ} {c : ℕ}
    (hA : A.length = m) (hZ : Z.length = m) (hanc : draperAncCount (m - 1) ≤ anc.length)
    (hnd : (A ++ [c] ++ Z ++ anc).Nodup) (hlt : ∀ w ∈ A ++ [c] ++ Z ++ anc, w < W) :
    LayeredCircuit.Valid W (carryPropCircuit m A c Z anc) := by
  have ⟨hndAcZ, hndAnc, hdisjAcZ_Anc⟩ := List.nodup_append.mp hnd
  have ⟨hndAc, hndZ, hdisjAc_Z⟩ := List.nodup_append.mp hndAcZ
  have ⟨hndA, _, hdisjA_c⟩ := List.nodup_append.mp hndAc
  have hndAZ : (A ++ Z).Nodup := List.nodup_append.mpr ⟨hndA, hndZ, fun a ha z hz =>
    hdisjAc_Z a (List.mem_append_left _ ha) z hz⟩
  have hndAZA : (A ++ Z ++ anc).Nodup := List.nodup_append.mpr ⟨hndAZ, hndAnc, fun w hw a ha =>
    hdisjAcZ_Anc w (by
      rcases List.mem_append.mp hw with hA' | hZ'
      · exact List.mem_append_left _ (List.mem_append_left _ hA')
      · exact List.mem_append_right _ hZ') a ha⟩
  have hltAZA : ∀ w ∈ A ++ Z ++ anc, w < W := fun w hw => by
    apply hlt; simp only [List.mem_append] at hw ⊢; tauto
  rw [LayeredCircuit.valid_iff]
  intro L' hL'
  rw [RevLayer.valid_iff]
  refine ⟨?_, fun w hw => hlt w (carryPropCircuit_wires_subset hA hZ hanc w
    (LayeredCircuit.mem_wires_iff.mpr ⟨L', hL', hw⟩))⟩
  unfold carryPropCircuit at hL'
  dsimp only at hL'
  split_ifs at hL' with hm0 hm1
  · simp at hL'
  · subst hm1
    have hA0 : A.getD 0 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
    have hZ0 : Z.getD 0 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
    have hcA : A.getD 0 0 ≠ c := hdisjA_c _ hA0 c (List.mem_singleton_self c)
    have hcZ : c ≠ Z.getD 0 0 := hdisjAc_Z c (List.mem_append_right _ (List.mem_singleton_self c))
      _ hZ0
    have hAZ : A.getD 0 0 ≠ Z.getD 0 0 := hdisjAc_Z _ (List.mem_append_left _ hA0) _ hZ0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl | rfl | rfl
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact hAZ.symm
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact hcZ.symm
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact hcA.symm
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact hcZ
  · have hm2 : 2 ≤ m := by omega
    have hA0 : A.getD 0 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
    have hZ0 : Z.getD 0 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
    have hZ1 : Z.getD 1 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
    have hcA : A.getD 0 0 ≠ c := hdisjA_c _ hA0 c (List.mem_singleton_self c)
    have hcZ0 : c ≠ Z.getD 0 0 := hdisjAc_Z c
      (List.mem_append_right _ (List.mem_singleton_self c)) _ hZ0
    have hcZ1 : c ≠ Z.getD 1 0 := hdisjAc_Z c
      (List.mem_append_right _ (List.mem_singleton_self c)) _ hZ1
    have hAZ1 : A.getD 0 0 ≠ Z.getD 1 0 := hdisjAc_Z _ (List.mem_append_left _ hA0) _ hZ1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL'
    rcases hL' with (rfl | hd) | (rfl | rfl | rfl | rfl)
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_toffoli,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true, not_or]
      exact ⟨⟨hAZ1.symm, hcZ1.symm⟩, hcA⟩
    · have hdv := draperPrefixCircuit_valid (q := m - 1) (P0 := A) (Z := Z) (anc := anc)
        (by omega) (by omega) hanc hndAZA hltAZA
      exact (hdv.mem hd).wires_nodup
    · exact nodup_cnot_range hndAZ (by omega) (by omega)
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact hcZ0.symm
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact hcA.symm
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact hcZ0

theorem carryPropCircuit_depth_le {m : ℕ} (hm : 1 ≤ m) (A : List ℕ) (c : ℕ) (Z anc : List ℕ) :
    LayeredCircuit.depth (carryPropCircuit m A c Z anc) ≤ 2 * Nat.log 2 (m - 1) + 7 := by
  unfold carryPropCircuit
  split_ifs with h0 h1
  · omega
  · simp [LayeredCircuit.depth_eq_length]
  · simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_cons, LayeredCircuit.depth_nil]
    have hd := draperPrefixCircuit_depth_le (m - 1) A Z anc
    split_ifs at hd <;> omega

/-- All Toffoli layers of `carryPropCircuit m` occur before index
`if m ≤ 1 then 0 else if m = 2 then 1 else 2 * Nat.log 2 (m - 1) + 3`. -/
theorem carryPropCircuit_hasToffoli_eq_false {m : ℕ} (hm : 1 ≤ m) (A : List ℕ) (c : ℕ)
    (Z anc : List ℕ) {i : ℕ} (hi : i < (carryPropCircuit m A c Z anc).length)
    (hge : (if m ≤ 1 then 0 else if m = 2 then 1 else 2 * Nat.log 2 (m - 1) + 3) ≤ i) :
    RevLayer.hasToffoli (carryPropCircuit m A c Z anc)[i] = false := by
  unfold carryPropCircuit at hi ⊢
  dsimp only at hi ⊢
  split_ifs at hi ⊢ with h0 h1
  · omega
  · have hi4 : i < 4 := by simpa using hi
    interval_cases i <;> simp [RevLayer.hasToffoli_eq_any]
  · set pref := [[RevGate.toffoli (A.getD 0 0) c (Z.getD 1 0)]] ++
      draperPrefixCircuit (m - 1) A Z anc
    set fin1 : RevLayer := (List.range m).map fun k => RevGate.cnot (A.getD k 0) (Z.getD k 0)
    set fin2 : RevLayer := [RevGate.cnot c (Z.getD 0 0)]
    set fin3 : RevLayer := [RevGate.cnot (A.getD 0 0) c]
    set fin4 : RevLayer := [RevGate.cnot (Z.getD 0 0) c]
    have hpref_len : pref.length ≤ i := by
      have hd := draperPrefixCircuit_depth_le (m - 1) A Z anc
      rw [LayeredCircuit.depth_eq_length] at hd
      simp only [pref, List.length_append, List.length_cons, List.length_nil]
      split_ifs at hd hge <;> omega
    rw [List.getElem_append_right hpref_len]
    have hj4 : i - pref.length < [fin1, fin2, fin3, fin4].length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hi ⊢; omega
    have hcn1 : RevLayer.hasToffoli fin1 = false :=
      RevLayer.hasToffoli_eq_false_of_forall fun g hg => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_cnot _ _
    have hmem := List.getElem_mem hj4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq | heq | heq <;> rw [heq]
    · exact hcn1
    · simp [fin2, RevLayer.hasToffoli_eq_any]
    · simp [fin3, RevLayer.hasToffoli_eq_any]
    · simp [fin4, RevLayer.hasToffoli_eq_any]

theorem carryPropCircuit_toffoliCount_le {m : ℕ} (hm : 1 ≤ m) (A : List ℕ) (c : ℕ)
    (Z anc : List ℕ) :
    LayeredCircuit.toffoliCount (carryPropCircuit m A c Z anc) ≤ 4 * m := by
  unfold carryPropCircuit
  split_ifs with h0 h1
  · omega
  · simp [RevLayer.toffoliCount_cons]
  · simp only [LayeredCircuit.toffoliCount_append, LayeredCircuit.toffoliCount_cons,
      LayeredCircuit.toffoliCount_nil]
    have hcn1 : RevLayer.toffoliCount ((List.range m).map fun i =>
        RevGate.cnot (A.getD i 0) (Z.getD i 0)) = 0 :=
      toffoliCount_eq_zero_of_cnot _ fun g hg => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_cnot _ _
    have hd := draperPrefixCircuit_toffoliCount_le_four (m - 1) A Z anc
    rw [hcn1]
    simp only [RevLayer.toffoliCount_cons, RevLayer.toffoliCount_nil,
      RevGate.isToffoli_toffoli, RevGate.isToffoli_cnot, ↓reduceIte, Bool.false_eq_true]
    omega

theorem carryPropCircuit_gateCount_le {m : ℕ} (hm : 1 ≤ m) (A : List ℕ) (c : ℕ)
    (Z anc : List ℕ) :
    LayeredCircuit.gateCount (carryPropCircuit m A c Z anc) ≤ 5 * m := by
  unfold carryPropCircuit
  split_ifs with h0 h1
  · omega
  · subst h1; simp [LayeredCircuit.gateCount_cons]
  · simp only [LayeredCircuit.gateCount_append, LayeredCircuit.gateCount_cons,
      LayeredCircuit.gateCount_nil, List.length_cons, List.length_nil, List.length_map,
      List.length_range]
    rw [draperPrefixCircuit_gateCount_eq_toffoliCount]
    by_cases hm2 : m = 2
    · subst hm2
      have hlen := draperPrefixCircuit_depth_le 1 A Z anc
      rw [LayeredCircuit.depth_eq_length] at hlen
      simp only [le_refl, ↓reduceIte] at hlen
      have hnil : draperPrefixCircuit 1 A Z anc = [] :=
        List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      simp only [Nat.reduceSub, hnil, LayeredCircuit.toffoliCount_nil]
      omega
    · have hm3 : 2 ≤ m - 1 := by omega
      have hd := draperPrefixCircuit_toffoliCount_le hm3 A Z anc
      omega

/-- **Correctness of `carryPropCircuit`**: adds the 1-bit carry `c` to `m`-bit register `A` into
clean `m`-bit register `Z` (when `readReg x A + (readBit x c).toNat < 2 ^ m`), restores `c` and
`anc` to `false`, and leaves `A` and all other wires unchanged. -/
theorem carryPropCircuit_exec {W m : ℕ} {A Z anc : List ℕ} {c : ℕ}
    (hm : 1 ≤ m) (hA : A.length = m) (hZ : Z.length = m)
    (hanc : draperAncCount (m - 1) ≤ anc.length)
    (hnd : (A ++ [c] ++ Z ++ anc).Nodup) (hlt : ∀ w ∈ A ++ [c] ++ Z ++ anc, w < W)
    (x : Fin W → Bool)
    (hzeroZ : ∀ z ∈ Z, readBit x z = false)
    (hzeroA : ∀ a ∈ anc, readBit x a = false)
    (hltSum : readReg x A + (readBit x c).toNat < 2 ^ m) :
    let y := LayeredCircuit.exec (carryPropCircuit m A c Z anc) x
    readReg y Z = readReg x A + (readBit x c).toNat ∧
    readBit y c = false ∧
    (∀ w, w ∉ c :: Z → readBit y w = readBit x w) := by
  have ⟨hndAcZ, hndAnc, hdisjAcZ_Anc⟩ := List.nodup_append.mp hnd
  have ⟨hndAc, hndZ, hdisjAc_Z⟩ := List.nodup_append.mp hndAcZ
  have ⟨hndA, _, hdisjA_c⟩ := List.nodup_append.mp hndAc
  have hndAZ : (A ++ Z).Nodup := List.nodup_append.mpr ⟨hndA, hndZ, fun a ha z hz =>
    hdisjAc_Z a (List.mem_append_left _ ha) z hz⟩
  have hndAZA : (A ++ Z ++ anc).Nodup := List.nodup_append.mpr ⟨hndAZ, hndAnc, fun w hw a ha =>
    hdisjAcZ_Anc w (by
      rcases List.mem_append.mp hw with hA' | hZ'
      · exact List.mem_append_left _ (List.mem_append_left _ hA')
      · exact List.mem_append_right _ hZ') a ha⟩
  have hltAZA : ∀ w ∈ A ++ Z ++ anc, w < W := fun w hw => by
    apply hlt; simp only [List.mem_append] at hw ⊢; tauto
  have hvalid := carryPropCircuit_valid hA hZ hanc hnd hlt
  set a := readReg x A
  set cb := readBit x c
  have hA0_mem : A.getD 0 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
  have hZ0_mem : Z.getD 0 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
  have hc_ne_A0 : c ≠ A.getD 0 0 := (hdisjA_c _ hA0_mem c (List.mem_singleton_self c)).symm
  have hc_ne_Z0 : c ≠ Z.getD 0 0 :=
    hdisjAc_Z c (List.mem_append_right _ (List.mem_singleton_self c)) _ hZ0_mem
  have hA0_ne_Z0 : A.getD 0 0 ≠ Z.getD 0 0 :=
    hdisjAc_Z _ (List.mem_append_left _ hA0_mem) _ hZ0_mem
  have ha_bit (i : ℕ) (hi : i < m) : a.testBit i = readBit x (A.getD i 0) := by
    rw [getD_eq A 0 (by omega), testBit_readReg x A i]
    simp [show i < A.length by omega]
  by_cases hm1 : m = 1
  · subst hm1
    have hcp_eq : carryPropCircuit 1 A c Z anc =
        [ [RevGate.cnot (A.getD 0 0) (Z.getD 0 0)],
          [RevGate.cnot c (Z.getD 0 0)],
          [RevGate.cnot (A.getD 0 0) c],
          [RevGate.cnot (Z.getD 0 0) c] ] := by simp [carryPropCircuit]
    have hL0 : RevLayer.Valid W [RevGate.cnot (A.getD 0 0) (Z.getD 0 0)] :=
      hvalid.mem (by rw [hcp_eq]; simp)
    have hL1 : RevLayer.Valid W [RevGate.cnot c (Z.getD 0 0)] :=
      hvalid.mem (by rw [hcp_eq]; simp)
    have hL2 : RevLayer.Valid W [RevGate.cnot (A.getD 0 0) c] :=
      hvalid.mem (by rw [hcp_eq]; simp)
    have hL3 : RevLayer.Valid W [RevGate.cnot (Z.getD 0 0) c] :=
      hvalid.mem (by rw [hcp_eq]; simp)
    set s1 := LayeredCircuit.exec [[RevGate.cnot (A.getD 0 0) (Z.getD 0 0)]] x
    set s2 := LayeredCircuit.exec [[RevGate.cnot c (Z.getD 0 0)]] s1
    set s3 := LayeredCircuit.exec [[RevGate.cnot (A.getD 0 0) c]] s2
    set s4 := LayeredCircuit.exec [[RevGate.cnot (Z.getD 0 0) c]] s3
    have hy_eq : LayeredCircuit.exec (carryPropCircuit 1 A c Z anc) x = s4 := by
      rw [hcp_eq,
        LayeredCircuit.exec_cons [RevGate.cnot (A.getD 0 0) (Z.getD 0 0)] _ x,
        LayeredCircuit.exec_cons [RevGate.cnot c (Z.getD 0 0)] _ s1,
        LayeredCircuit.exec_cons [RevGate.cnot (A.getD 0 0) c] _ s2]
    have hs1_Z0 : readBit s1 (Z.getD 0 0) = readBit x (A.getD 0 0) := by
      have r := LayeredCircuit.readBit_exec_singleton_of_mem hL0 (List.mem_singleton_self _) x
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r
      rw [r, hzeroZ _ hZ0_mem, Bool.false_xor]
    have hs1_c : readBit s1 c = cb :=
      LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hc_ne_Z0.symm) x
    have hs1_A0 : readBit s1 (A.getD 0 0) = readBit x (A.getD 0 0) :=
      LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hA0_ne_Z0.symm) x
    have hs2_Z0 : readBit s2 (Z.getD 0 0) = (readBit x (A.getD 0 0) ^^ cb) := by
      have r := LayeredCircuit.readBit_exec_singleton_of_mem hL1 (List.mem_singleton_self _) s1
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r
      rw [r, hs1_Z0, hs1_c]
    have hs2_c : readBit s2 c = cb := by
      rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hc_ne_Z0.symm), hs1_c]
    have hs2_A0 : readBit s2 (A.getD 0 0) = readBit x (A.getD 0 0) := by
      rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hA0_ne_Z0.symm),
        hs1_A0]
    have hs3_c : readBit s3 c = (cb ^^ readBit x (A.getD 0 0)) := by
      have r := LayeredCircuit.readBit_exec_singleton_of_mem hL2 (List.mem_singleton_self _) s2
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r
      rw [r, hs2_c, hs2_A0]
    have hs3_Z0 : readBit s3 (Z.getD 0 0) = (readBit x (A.getD 0 0) ^^ cb) := by
      rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hc_ne_Z0), hs2_Z0]
    have hs4_Z0 : readBit s4 (Z.getD 0 0) = (readBit x (A.getD 0 0) ^^ cb) := by
      rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hc_ne_Z0), hs3_Z0]
    have hs4_c : readBit s4 c = false := by
      have r := LayeredCircuit.readBit_exec_singleton_of_mem hL3 (List.mem_singleton_self _) s3
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r
      rw [r, hs3_c, hs3_Z0, Bool.xor_comm cb, Bool.xor_self]
    refine ⟨?_, ?_, ?_⟩
    · rw [hy_eq]
      refine readReg_eq_of_testBit s4 Z (a + cb.toNat) (by rw [hZ]; exact hltSum) fun j hj => ?_
      have hj0 : j = 0 := by omega
      subst hj0
      rw [← getD_eq Z 0 hj, hs4_Z0, add_testBit, addCarry_zero, Bool.xor_false,
        ha_bit 0 (by omega)]
      cases cb <;> simp
    · rw [hy_eq]; exact hs4_c
    · intro w hw
      rw [hy_eq]
      have hwc : c ≠ w := fun h => hw (h ▸ List.mem_cons_self ..)
      have hwZ0 : Z.getD 0 0 ≠ w := fun h => hw (List.mem_cons_of_mem _ (h ▸ hZ0_mem))
      rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hwc),
        LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hwc),
        LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hwZ0),
        LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hwZ0)]
  · have hm2 : 2 ≤ m := by omega
    set initTof : RevLayer := [RevGate.toffoli (A.getD 0 0) c (Z.getD 1 0)]
    set fin1 : RevLayer := (List.range m).map fun i => RevGate.cnot (A.getD i 0) (Z.getD i 0)
    set fin2 : RevLayer := [RevGate.cnot c (Z.getD 0 0)]
    set fin3 : RevLayer := [RevGate.cnot (A.getD 0 0) c]
    set fin4 : RevLayer := [RevGate.cnot (Z.getD 0 0) c]
    have hcp_eq : carryPropCircuit m A c Z anc =
        [initTof] ++ draperPrefixCircuit (m - 1) A Z anc ++ [fin1, fin2, fin3, fin4] := by
      simp [carryPropCircuit, show m ≠ 0 by omega, hm1, initTof, fin1, fin2, fin3, fin4]
    have hV_init : RevLayer.Valid W initTof := hvalid.mem (by rw [hcp_eq]; simp)
    have hV_fin1 : RevLayer.Valid W fin1 := hvalid.mem (by rw [hcp_eq]; simp)
    have hV_fin2 : RevLayer.Valid W fin2 := hvalid.mem (by rw [hcp_eq]; simp)
    have hV_fin3 : RevLayer.Valid W fin3 := hvalid.mem (by rw [hcp_eq]; simp)
    have hV_fin4 : RevLayer.Valid W fin4 := hvalid.mem (by rw [hcp_eq]; simp)
    set s1 := LayeredCircuit.exec [initTof] x
    set s2 := LayeredCircuit.exec (draperPrefixCircuit (m - 1) A Z anc) s1
    set s3 := LayeredCircuit.exec [fin1] s2
    set s4 := LayeredCircuit.exec [fin2] s3
    set s5 := LayeredCircuit.exec [fin3] s4
    set s6 := LayeredCircuit.exec [fin4] s5
    have hy_eq : LayeredCircuit.exec (carryPropCircuit m A c Z anc) x = s6 := by
      rw [hcp_eq, LayeredCircuit.exec_append, LayeredCircuit.exec_append,
        LayeredCircuit.exec_cons fin1 [fin2, fin3, fin4] s2,
        LayeredCircuit.exec_cons fin2 [fin3, fin4] s3,
        LayeredCircuit.exec_cons fin3 [fin4] s4]
    have hZ1_mem : Z.getD 1 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
    have hs1_ne : ∀ w, w ≠ Z.getD 1 0 → readBit s1 w = readBit x w := fun w hw =>
      LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa [initTof] using hw.symm) x
    have hs1_Z1 : readBit s1 (Z.getD 1 0) = (a.testBit 0 && cb) := by
      have r := LayeredCircuit.readBit_exec_singleton_of_mem hV_init (List.mem_singleton_self _) x
      simp only [RevGate.target_toffoli, RevGate.controls_toffoli, List.all_cons, List.all_nil,
        Bool.and_true] at r
      rw [r, hzeroZ _ hZ1_mem, Bool.false_xor, ha_bit 0 (by omega)]
    let g0 : ℕ → Bool := fun i => a.testBit i && cb.toNat.testBit i
    let p0 : ℕ → Bool := fun i => a.testBit i
    have hg0_zero : g0 0 = (a.testBit 0 && cb) := by
      simp only [g0]; cases cb <;> simp
    have hg0_pos : ∀ i, 1 ≤ i → g0 i = false := by
      intro i hi
      simp only [g0]
      have hlt2 : cb.toNat < 2 ^ i := by
        have hpow : 2 ≤ 2 ^ i := by
          calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
        have hcb1 : cb.toNat ≤ 1 := by cases cb <;> decide
        omega
      rw [Nat.testBit_lt_two_pow hlt2, Bool.and_false]
    have hexcl : ∀ i, 1 ≤ i → i < m - 1 → g0 i = true → p0 i = false := by
      intro i hi _ hg
      rw [hg0_pos i hi] at hg; cases hg
    have hA_notZ1 : ∀ w ∈ A, w ≠ Z.getD 1 0 := fun w hw =>
      hdisjAc_Z w (List.mem_append_left _ hw) _ hZ1_mem
    have hanc_notZ1 : ∀ w ∈ anc, w ≠ Z.getD 1 0 := fun w hw =>
      (hdisjAcZ_Anc _ (List.mem_append_right _ hZ1_mem) w hw).symm
    obtain ⟨hs2_Z, hs2_anc, hs2_out⟩ := draperPrefixCircuit_exec (q := m - 1) (P0 := A) (Z := Z)
      (anc := anc) (by omega) (by omega) hanc hndAZA hltAZA g0 p0 hexcl s1
      (fun i hi1 him => by
        have hAi : A.getD i 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
        rw [hs1_ne _ (hA_notZ1 _ hAi), ← ha_bit i (by omega)])
      (fun j hj1 hjm => by
        by_cases hj : j = 1
        · subst hj; rw [hs1_Z1]; simp [hg0_zero]
        · have hne : Z.getD j 0 ≠ Z.getD 1 0 := by
            rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), ne_eq,
              List.Nodup.getElem_inj_iff hndZ]
            omega
          rw [hs1_ne _ hne, hzeroZ _ (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _),
            hg0_pos (j - 1) (by omega)])
      (fun w hw => by rw [hs1_ne w (hanc_notZ1 w hw), hzeroA w hw])
    have hc_notZA : c ∉ Z.tail ++ anc := fun h => by
      rcases List.mem_append.mp h with hZ' | hA'
      · exact hdisjAc_Z c (List.mem_append_right _ (List.mem_singleton_self c)) c
          (List.mem_of_mem_tail hZ') rfl
      · exact hdisjAcZ_Anc c
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self c))) c hA' rfl
    have hA_notZA : ∀ w ∈ A, w ∉ Z.tail ++ anc := fun w hw h => by
      rcases List.mem_append.mp h with hZ' | hA'
      · exact hdisjAc_Z w (List.mem_append_left _ hw) w (List.mem_of_mem_tail hZ') rfl
      · exact hdisjAcZ_Anc w (List.mem_append_left _ (List.mem_append_left _ hw)) w hA' rfl
    have hZ0_notZtail : Z.getD 0 0 ∉ Z.tail := by
      cases hZc : Z with
      | nil => simp [hZc] at hZ; omega
      | cons z0 zt =>
        rw [hZc] at hndZ
        simpa [List.nodup_cons] using (List.nodup_cons.mp hndZ).1
    have hZ0_notZA : Z.getD 0 0 ∉ Z.tail ++ anc := fun h => by
      rcases List.mem_append.mp h with hZ' | hA'
      · exact hZ0_notZtail hZ'
      · exact hdisjAcZ_Anc _ (List.mem_append_right _ hZ0_mem) _ hA' rfl
    have hZ0_ne_Z1 : Z.getD 0 0 ≠ Z.getD 1 0 := by
      rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), ne_eq,
        List.Nodup.getElem_inj_iff hndZ]
      omega
    have hs2_Z0 : readBit s2 (Z.getD 0 0) = false := by
      rw [hs2_out _ hZ0_notZA, hs1_ne _ hZ0_ne_Z1, hzeroZ _ hZ0_mem]
    have hs2_c : readBit s2 c = cb := by
      have hc_ne_Z1 : c ≠ Z.getD 1 0 :=
        hdisjAc_Z c (List.mem_append_right _ (List.mem_singleton_self c)) _ hZ1_mem
      rw [hs2_out c hc_notZA, hs1_ne c hc_ne_Z1]
    have hs2_A : ∀ i, i < m → readBit s2 (A.getD i 0) = a.testBit i := fun i hi => by
      have hAi : A.getD i 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
      rw [hs2_out _ (hA_notZA _ hAi), hs1_ne _ (hA_notZ1 _ hAi), ha_bit i hi]
    have hs3_notZ : ∀ w, w ∉ Z → readBit s3 w = readBit s2 w := fun w hw => by
      refine LayeredCircuit.readBit_exec_singleton_of_forall_ne ?_ s2
      intro g hg heq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have hilt := List.mem_range.mp hi
      simp only [RevGate.target_cnot] at heq
      exact hw (heq ▸ by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _)
    have hs3_Z : ∀ j, j < m →
        readBit s3 (Z.getD j 0) =
          if j = 0 then a.testBit 0 else (a.testBit j ^^ addCarry a cb.toNat j) := by
      intro j hj
      have hg : RevGate.cnot (A.getD j 0) (Z.getD j 0) ∈ fin1 :=
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      have r := LayeredCircuit.readBit_exec_singleton_of_mem hV_fin1 hg s2
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r
      rw [r, hs2_A j hj]
      by_cases hj0 : j = 0
      · subst hj0; rw [hs2_Z0, Bool.false_xor]; simp
      · rw [ite_eq_right hj0, hs2_Z j (by omega) (by omega), Bool.xor_comm]
        congr 1
        have hp_eq : ∀ i, 1 ≤ i → p0 i = (a.testBit i ^^ cb.toNat.testBit i) := fun i hi => by
          have hlt2 : cb.toNat < 2 ^ i := by
            have hpow : 2 ≤ 2 ^ i := by
              calc 2 = 2 ^ 1 := by simp
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
            have hcb1 : cb.toNat ≤ 1 := by cases cb <;> decide
            omega
          simp [p0, Nat.testBit_lt_two_pow hlt2]
        exact (addCarry_eq_rangeG a cb.toNat p0 hp_eq j).symm
    have hs3_c : readBit s3 c = cb := by
      rw [hs3_notZ c (fun h => hdisjAc_Z c (List.mem_append_right _ (List.mem_singleton_self c))
        c h rfl), hs2_c]
    have hs3_A0 : readBit s3 (A.getD 0 0) = a.testBit 0 := by
      rw [hs3_notZ _ (fun h => hdisjAc_Z _ (List.mem_append_left _ hA0_mem) _ h rfl),
        hs2_A 0 (by omega)]
    have hs4_Z0 : readBit s4 (Z.getD 0 0) = (a.testBit 0 ^^ cb) := by
      have r := LayeredCircuit.readBit_exec_singleton_of_mem hV_fin2 (List.mem_singleton_self _) s3
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r
      rw [r, hs3_Z 0 (by omega), hs3_c]; simp
    have hs4_ne : ∀ w, w ≠ Z.getD 0 0 → readBit s4 w = readBit s3 w := fun w hw =>
      LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa [fin2] using hw.symm) s3
    have hs5_c : readBit s5 c = (cb ^^ a.testBit 0) := by
      have r := LayeredCircuit.readBit_exec_singleton_of_mem hV_fin3 (List.mem_singleton_self _) s4
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r
      rw [r, hs4_ne c hc_ne_Z0, hs4_ne _ hA0_ne_Z0, hs3_c, hs3_A0]
    have hs5_ne : ∀ w, w ≠ c → readBit s5 w = readBit s4 w := fun w hw =>
      LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa [fin3] using hw.symm) s4
    have hs6_c : readBit s6 c = false := by
      have r := LayeredCircuit.readBit_exec_singleton_of_mem hV_fin4 (List.mem_singleton_self _) s5
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r
      rw [r, hs5_c, hs5_ne _ hc_ne_Z0.symm, hs4_Z0, Bool.xor_comm cb, Bool.xor_self]
    have hs6_ne : ∀ w, w ≠ c → readBit s6 w = readBit s5 w := fun w hw =>
      LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa [fin4] using hw.symm) s5
    refine ⟨?_, ?_, ?_⟩
    · rw [hy_eq]
      refine readReg_eq_of_testBit s6 Z (a + cb.toNat) (by rw [hZ]; exact hltSum) fun j hj => ?_
      have hZj_ne_c : Z.getD j 0 ≠ c :=
        (hdisjAc_Z c (List.mem_append_right _ (List.mem_singleton_self c)) _
          (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _)).symm
      rw [← getD_eq Z 0 hj, hs6_ne _ hZj_ne_c, hs5_ne _ hZj_ne_c, add_testBit]
      by_cases hj0 : j = 0
      · subst hj0
        rw [hs4_Z0, addCarry_zero, Bool.xor_false]
        cases cb <;> simp
      · have hne0 : Z.getD j 0 ≠ Z.getD 0 0 := by
          rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), ne_eq,
            List.Nodup.getElem_inj_iff hndZ]
          omega
        rw [hs4_ne _ hne0, hs3_Z j (by omega), ite_eq_right hj0]
        have hlt2 : cb.toNat < 2 ^ j := by
          have hpow : 2 ≤ 2 ^ j := by
            calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          have hcb1 : cb.toNat ≤ 1 := by cases cb <;> decide
          omega
        rw [Nat.testBit_lt_two_pow hlt2, Bool.xor_false]
    · rw [hy_eq]; exact hs6_c
    · intro w hw
      rw [hy_eq]
      have hwc : w ≠ c := fun h => hw (h ▸ List.mem_cons_self ..)
      have hwZ : w ∉ Z := fun h => hw (List.mem_cons_of_mem _ h)
      have hwZ0 : w ≠ Z.getD 0 0 := fun h => hwZ (h ▸ hZ0_mem)
      have hwZ1 : w ≠ Z.getD 1 0 := fun h => hwZ (h ▸ hZ1_mem)
      rw [hs6_ne w hwc, hs5_ne w hwc, hs4_ne w hwZ0, hs3_notZ w hwZ]
      by_cases hwA : w ∈ anc
      · rw [hs2_anc w hwA, hzeroA w hwA]
      · have hwZA : w ∉ Z.tail ++ anc := fun h => by
          rcases List.mem_append.mp h with hZ' | hA'
          · exact hwZ (List.mem_of_mem_tail hZ')
          · exact hwA hA'
        rw [hs2_out w hwZA, hs1_ne w hwZ1]

end Papers.arxiv_2604_09847
