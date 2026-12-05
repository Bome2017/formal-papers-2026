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


public import Papers.arxiv_2604_09847.PrefixTreeExec
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Draper Out-of-Place Quantum Carry-Lookahead Adder (QCLA)

This module formalizes the logarithmic-depth out-of-place quantum carry-lookahead adder
(Draper et al. 2004, cited in Section 2.4.1 of Sun and Borissov, `arXiv:2604.09847`).

## Main definitions

* `Papers.arxiv_2604_09847.qclaCircuit`: out-of-place `m`-bit Draper QCLA adding `A + B` into
  `(m + 1)`-bit `Z` while preserving `A`, `B` and restoring all ancillas to `0`.

## Main results

* `Papers.arxiv_2604_09847.qclaCircuit_valid`, `Papers.arxiv_2604_09847.qclaCircuit_exec`:
  validity and exact binary-addition correctness of the out-of-place QCLA.
* `Papers.arxiv_2604_09847.qclaCircuit_depth_le`,
  `Papers.arxiv_2604_09847.qclaCircuit_toffoliDepth_le`,
  `Papers.arxiv_2604_09847.qclaCircuit_toffoliCount_le`,
  `Papers.arxiv_2604_09847.qclaCircuit_gateCount_le`: resource bounds matching Section 2.4.1.
* `Papers.arxiv_2604_09847.qclaCircuit_hasToffoli_eq_false`: all Toffoli layers occur before
  index `2 * Nat.log 2 m + 4`, enabling direct parallel Toffoli-depth bounds.
-/

public section

namespace Papers.arxiv_2604_09847

open Cslib.Quantum

private theorem getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Draper Out-of-Place Quantum Carry-Lookahead Adder (`qclaCircuit`) -/

/-- Out-of-place `m`-bit Draper QCLA adding `A` (`m` bits) and `B` (`m` bits) into clean
`(m + 1)`-bit output `Z` using `draperAncCount m ≤ m - 1` clean ancillas `anc`, restoring `A`,
`B`, and `anc` to their initial states. -/
def qclaCircuit (m : ℕ) (A B Z anc : List ℕ) : LayeredCircuit :=
  if m = 0 then []
  else if m = 1 then
    [ [RevGate.toffoli (A.getD 0 0) (B.getD 0 0) (Z.getD 1 0)],
      [RevGate.cnot (A.getD 0 0) (Z.getD 0 0)],
      [RevGate.cnot (B.getD 0 0) (Z.getD 0 0)] ]
  else
    let initTof : RevLayer := (List.range m).map fun i =>
      RevGate.toffoli (A.getD i 0) (B.getD i 0) (Z.getD (i + 1) 0)
    let initCnot : RevLayer := (List.range' 1 (m - 1)).map fun i =>
      RevGate.cnot (A.getD i 0) (B.getD i 0)
    let finCnot1 : RevLayer :=
      RevGate.cnot (A.getD 0 0) (Z.getD 0 0) ::
      (List.range' 1 (m - 1)).map fun i => RevGate.cnot (B.getD i 0) (Z.getD i 0)
    let finCnot2 : RevLayer :=
      RevGate.cnot (B.getD 0 0) (Z.getD 0 0) ::
      (List.range' 1 (m - 1)).map fun i => RevGate.cnot (A.getD i 0) (B.getD i 0)
    [initTof, initCnot] ++ draperPrefixCircuit m B Z anc ++ [finCnot1, finCnot2]

theorem qclaCircuit_wires_subset {m : ℕ} {A B Z anc : List ℕ}
    (hA : A.length = m) (hB : B.length = m) (hZ : Z.length = m + 1)
    (hanc : draperAncCount m ≤ anc.length) :
    ∀ w ∈ LayeredCircuit.wires (qclaCircuit m A B Z anc), w ∈ A ++ B ++ Z ++ anc := by
  intro w hw
  rw [LayeredCircuit.mem_wires_iff] at hw
  obtain ⟨L', hL', hwL⟩ := hw
  unfold qclaCircuit at hL'
  dsimp only at hL'
  split_ifs at hL' with hm0 hm1
  · simp at hL'
  · subst hm1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl | rfl <;>
      simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil,
        RevGate.wires_toffoli, RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hwL
    · rcases hwL with rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_right _
          (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _)))
    · rcases hwL with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_right _
          (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _)))
    · rcases hwL with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_right _
          (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _)))
  · have hm2 : 2 ≤ m := by omega
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL'
    rcases hL' with ((rfl | rfl) | hd) | (rfl | rfl)
    · rw [RevLayer.mem_wires_iff] at hwL
      obtain ⟨g, hg, hgw⟩ := hwL
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have hilt := List.mem_range.mp hi
      simp only [RevGate.wires_toffoli, List.mem_cons, List.not_mem_nil, or_false] at hgw
      rcases hgw with rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_right _
          (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _)))
    · rw [RevLayer.mem_wires_iff] at hwL
      obtain ⟨g, hg, hgw⟩ := hwL
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range'_1] at hi
      simp only [RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hgw
      rcases hgw with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _)))
    · have hsub := draperPrefixCircuit_wires_subset (le_of_eq hB.symm) (le_of_eq hZ.symm) hanc
        w (LayeredCircuit.mem_wires_iff.mpr ⟨L', hd, hwL⟩)
      simp only [List.mem_append] at hsub ⊢
      tauto
    · rw [RevLayer.mem_wires_iff] at hwL
      obtain ⟨g, hg, hgw⟩ := hwL
      rcases List.mem_cons.mp hg with rfl | hg
      · simp only [RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hgw
        rcases hgw with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_right _
            (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _)))
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        rw [List.mem_range'_1] at hi
        simp only [RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hgw
        rcases hgw with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_right _
            (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _)))
    · rw [RevLayer.mem_wires_iff] at hwL
      obtain ⟨g, hg, hgw⟩ := hwL
      rcases List.mem_cons.mp hg with rfl | hg
      · simp only [RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hgw
        rcases hgw with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_right _
            (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _)))
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        rw [List.mem_range'_1] at hi
        simp only [RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at hgw
        rcases hgw with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _)))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _)))

private theorem nodup_cnot_layer {R₁ R₂ : List ℕ} {is : List ℕ}
    (hnd : (R₁ ++ R₂).Nodup) (his : is.Nodup)
    (h1 : ∀ i ∈ is, i < R₁.length) (h2 : ∀ i ∈ is, i < R₂.length) :
    (RevLayer.wires (is.map fun i => RevGate.cnot (R₁.getD i 0) (R₂.getD i 0))).Nodup := by
  have hnd1 := (List.nodup_append.mp hnd).1
  have hnd2 := (List.nodup_append.mp hnd).2.1
  have hdisj := (List.nodup_append.mp hnd).2.2
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.nodup_cons] at his
    have hi1 := h1 i (List.mem_cons_self ..)
    have hi2 := h2 i (List.mem_cons_self ..)
    rw [List.map_cons, RevLayer.wires_cons, List.nodup_append]
    refine ⟨?_, ih his.2 (fun j hj => h1 j (List.mem_cons_of_mem _ hj))
      (fun j hj => h2 j (List.mem_cons_of_mem _ hj)), ?_⟩
    · simp only [RevGate.wires_cnot, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, not_false_eq_true, getD_eq R₁ 0 hi1, getD_eq R₂ 0 hi2]
      exact (hdisj _ (List.getElem_mem hi1) _ (List.getElem_mem hi2)).symm
    · intro a ha b hb hab
      subst hab
      rw [RevLayer.mem_wires_iff] at hb
      obtain ⟨g, hg, hga⟩ := hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have hj1 := h1 j (List.mem_cons_of_mem _ hj)
      have hj2 := h2 j (List.mem_cons_of_mem _ hj)
      simp only [RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false,
        getD_eq R₁ 0 hi1, getD_eq R₂ 0 hi2, getD_eq R₁ 0 hj1, getD_eq R₂ 0 hj2] at ha hga
      rcases ha with rfl | rfl <;> rcases hga with h | h
      · exact his.1 (((List.Nodup.getElem_inj_iff hnd2).mp h) ▸ hj)
      · exact hdisj _ (List.getElem_mem hj1) _ (List.getElem_mem hi2) h.symm
      · exact hdisj _ (List.getElem_mem hi1) _ (List.getElem_mem hj2) h
      · exact his.1 (((List.Nodup.getElem_inj_iff hnd1).mp h) ▸ hj)

/-- Validity of `qclaCircuit` on `W` qubits. -/
theorem qclaCircuit_valid {W m : ℕ} {A B Z anc : List ℕ}
    (hA : A.length = m) (hB : B.length = m) (hZ : Z.length = m + 1)
    (hanc : draperAncCount m ≤ anc.length)
    (hnd : (A ++ B ++ Z ++ anc).Nodup) (hlt : ∀ w ∈ A ++ B ++ Z ++ anc, w < W) :
    LayeredCircuit.Valid W (qclaCircuit m A B Z anc) := by
  have hndAB : (A ++ B).Nodup := ((List.nodup_append.mp ((List.nodup_append.mp hnd).1)).1)
  have hndA := (List.nodup_append.mp hndAB).1
  have hndB := (List.nodup_append.mp hndAB).2.1
  have hdisjAB := (List.nodup_append.mp hndAB).2.2
  have hndABZ := (List.nodup_append.mp hnd).1
  have hndZ := (List.nodup_append.mp hndABZ).2.1
  have hdisjAB_Z := (List.nodup_append.mp hndABZ).2.2
  have hndBZA : (B ++ Z ++ anc).Nodup := by
    have hnd1 : (B ++ Z).Nodup := List.nodup_append.mpr ⟨hndB, hndZ, fun b hb z hz =>
      hdisjAB_Z b (List.mem_append_right _ hb) z hz⟩
    exact List.nodup_append.mpr ⟨hnd1, (List.nodup_append.mp hnd).2.1, fun x hx a ha =>
      (List.nodup_append.mp hnd).2.2 x (by
        rcases List.mem_append.mp hx with hB' | hZ'
        · exact List.mem_append_left _ (List.mem_append_right _ hB')
        · exact List.mem_append_right _ hZ') a ha⟩
  have hltBZA : ∀ w ∈ B ++ Z ++ anc, w < W := fun w hw => by
    apply hlt
    simp only [List.mem_append] at hw ⊢; tauto
  have hlt_all : ∀ L' ∈ qclaCircuit m A B Z anc, ∀ w ∈ RevLayer.wires L', w < W :=
    fun L' hL' w hw => hlt w (qclaCircuit_wires_subset hA hB hZ hanc w
      (LayeredCircuit.mem_wires_iff.mpr ⟨L', hL', hw⟩))
  refine LayeredCircuit.valid_iff.mpr fun L' hL' =>
    RevLayer.valid_iff.mpr ⟨?_, hlt_all L' hL'⟩
  unfold qclaCircuit at hL'
  dsimp only at hL'
  split_ifs at hL' with hm0 hm1
  · simp at hL'
  · subst hm1
    have hA0 : A.getD 0 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
    have hB0 : B.getD 0 0 ∈ B := by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _
    have hZ0 : Z.getD 0 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
    have hZ1 : Z.getD 1 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl | rfl
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_toffoli,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true, not_false_eq_true]
      exact ⟨⟨(hdisjAB_Z _ (List.mem_append_left _ hA0) _ hZ1).symm,
        (hdisjAB_Z _ (List.mem_append_right _ hB0) _ hZ1).symm⟩, hdisjAB _ hA0 _ hB0⟩
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact (hdisjAB_Z _ (List.mem_append_left _ hA0) _ hZ0).symm
    · simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_false_eq_true]
      exact (hdisjAB_Z _ (List.mem_append_right _ hB0) _ hZ0).symm
  · have hm2 : 2 ≤ m := by omega
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL'
    rcases hL' with ((rfl | rfl) | hd) | (rfl | rfl)
    · have hgen : ∀ (is : List ℕ), is.Nodup → (∀ i ∈ is, i < m) →
          (RevLayer.wires (is.map fun i =>
            RevGate.toffoli (A.getD i 0) (B.getD i 0) (Z.getD (i + 1) 0))).Nodup := by
        intro is his hib
        induction is with
        | nil => simp
        | cons i is ih =>
          rw [List.nodup_cons] at his
          have hi := hib i (List.mem_cons_self ..)
          have hAi : A.getD i 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
          have hBi : B.getD i 0 ∈ B := by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _
          have hZi : Z.getD (i + 1) 0 ∈ Z := by
            rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
          rw [List.map_cons, RevLayer.wires_cons, List.nodup_append]
          refine ⟨?_, ih his.2 fun j hj => hib j (List.mem_cons_of_mem _ hj), ?_⟩
          · simp only [RevGate.wires_toffoli, List.nodup_cons, List.mem_cons, List.not_mem_nil,
              or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
            exact ⟨⟨(hdisjAB_Z _ (List.mem_append_left _ hAi) _ hZi).symm,
              (hdisjAB_Z _ (List.mem_append_right _ hBi) _ hZi).symm⟩, hdisjAB _ hAi _ hBi⟩
          · intro a ha b hb hab
            subst hab
            rw [RevLayer.mem_wires_iff] at hb
            obtain ⟨g, hg, hga⟩ := hb
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
            have hjlt := hib j (List.mem_cons_of_mem _ hj)
            have hAj : A.getD j 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
            have hBj : B.getD j 0 ∈ B := by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _
            have hZj : Z.getD (j + 1) 0 ∈ Z := by
              rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
            simp only [RevGate.wires_toffoli, List.mem_cons, List.not_mem_nil, or_false] at ha hga
            rcases ha with rfl | rfl | rfl <;> rcases hga with h | h | h
            · rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega),
                List.Nodup.getElem_inj_iff hndZ] at h
              exact his.1 ((show i = j by omega) ▸ hj)
            · exact hdisjAB_Z _ (List.mem_append_left _ hAj) _ hZi h.symm
            · exact hdisjAB_Z _ (List.mem_append_right _ hBj) _ hZi h.symm
            · exact hdisjAB_Z _ (List.mem_append_left _ hAi) _ hZj h
            · rw [getD_eq A 0 (by omega), getD_eq A 0 (by omega),
                List.Nodup.getElem_inj_iff hndA] at h
              exact his.1 (h ▸ hj)
            · exact hdisjAB _ hAi _ hBj h
            · exact hdisjAB_Z _ (List.mem_append_right _ hBi) _ hZj h
            · exact hdisjAB _ hAj _ hBi h.symm
            · rw [getD_eq B 0 (by omega), getD_eq B 0 (by omega),
                List.Nodup.getElem_inj_iff hndB] at h
              exact his.1 (h ▸ hj)
      exact hgen _ List.nodup_range fun i hi => List.mem_range.mp hi
    · exact nodup_cnot_layer hndAB List.nodup_range'
        (fun i hi => by rw [List.mem_range'_1] at hi; omega)
        (fun i hi => by rw [List.mem_range'_1] at hi; omega)
    · have hdv := draperPrefixCircuit_valid (le_of_eq hB.symm) (le_of_eq hZ.symm)
        hanc hndBZA hltBZA
      exact (hdv.mem hd).wires_nodup
    · have hndBZ : (B ++ Z).Nodup := List.nodup_append.mpr ⟨hndB, hndZ, fun b hb z hz =>
        hdisjAB_Z b (List.mem_append_right _ hb) z hz⟩
      rw [RevLayer.wires_cons, List.nodup_append]
      have hA0 : A.getD 0 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
      have hZ0 : Z.getD 0 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      refine ⟨?_, nodup_cnot_layer hndBZ List.nodup_range'
        (fun i hi => by rw [List.mem_range'_1] at hi; omega)
        (fun i hi => by rw [List.mem_range'_1] at hi; omega), ?_⟩
      · simp only [RevGate.wires_cnot, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_false_eq_true]
        exact (hdisjAB_Z _ (List.mem_append_left _ hA0) _ hZ0).symm
      · intro a ha b hb hab
        subst hab
        rw [RevLayer.mem_wires_iff] at hb
        obtain ⟨g, hg, hga⟩ := hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        rw [List.mem_range'_1] at hi
        have hBi : B.getD i 0 ∈ B := by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _
        have hZi : Z.getD i 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
        simp only [RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at ha hga
        rcases ha with rfl | rfl <;> rcases hga with h | h
        · rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega),
            List.Nodup.getElem_inj_iff hndZ] at h
          omega
        · exact hdisjAB_Z _ (List.mem_append_right _ hBi) _ hZ0 h.symm
        · exact hdisjAB_Z _ (List.mem_append_left _ hA0) _ hZi h
        · exact hdisjAB _ hA0 _ hBi h
    · rw [RevLayer.wires_cons, List.nodup_append]
      have hB0 : B.getD 0 0 ∈ B := by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _
      have hZ0 : Z.getD 0 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      refine ⟨?_, nodup_cnot_layer hndAB List.nodup_range'
        (fun i hi => by rw [List.mem_range'_1] at hi; omega)
        (fun i hi => by rw [List.mem_range'_1] at hi; omega), ?_⟩
      · simp only [RevGate.wires_cnot, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_false_eq_true]
        exact (hdisjAB_Z _ (List.mem_append_right _ hB0) _ hZ0).symm
      · intro a ha b hb hab
        subst hab
        rw [RevLayer.mem_wires_iff] at hb
        obtain ⟨g, hg, hga⟩ := hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        rw [List.mem_range'_1] at hi
        have hAi : A.getD i 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
        have hBi : B.getD i 0 ∈ B := by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _
        simp only [RevGate.wires_cnot, List.mem_cons, List.not_mem_nil, or_false] at ha hga
        rcases ha with rfl | rfl <;> rcases hga with h | h
        · exact hdisjAB_Z _ (List.mem_append_right _ hBi) _ hZ0 h.symm
        · exact hdisjAB_Z _ (List.mem_append_left _ hAi) _ hZ0 h.symm
        · rw [getD_eq B 0 (by omega), getD_eq B 0 (by omega),
            List.Nodup.getElem_inj_iff hndB] at h
          omega
        · exact hdisjAB _ hAi _ hB0 h.symm

/-- Depth bound for `qclaCircuit`: `≤ 2 * Nat.log 2 m + 6` for `m ≥ 1`. -/
theorem qclaCircuit_depth_le {m : ℕ} (hm : 1 ≤ m) (A B Z anc : List ℕ) :
    LayeredCircuit.depth (qclaCircuit m A B Z anc) ≤ 2 * Nat.log 2 m + 6 := by
  unfold qclaCircuit
  split_ifs with h0 h1
  · omega
  · simp [LayeredCircuit.depth_eq_length]
  · simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_cons, LayeredCircuit.depth_nil]
    have hd := draperPrefixCircuit_depth_le m B Z anc
    split_ifs at hd <;> omega

/-- Toffoli-depth bound for `qclaCircuit`: `≤ 2 * Nat.log 2 m + 3` for `m ≥ 1`. -/
theorem qclaCircuit_toffoliDepth_le {m : ℕ} (hm : 1 ≤ m) (A B Z anc : List ℕ) :
    LayeredCircuit.toffoliDepth (qclaCircuit m A B Z anc) ≤ 2 * Nat.log 2 m + 3 := by
  unfold qclaCircuit
  split_ifs with h0 h1
  · omega
  · simp
  · simp only [LayeredCircuit.toffoliDepth_append, LayeredCircuit.toffoliDepth_cons,
      LayeredCircuit.toffoliDepth_nil]
    have hcn1 : RevLayer.hasToffoli ((List.range' 1 (m - 1)).map fun i =>
        RevGate.cnot (A.getD i 0) (B.getD i 0)) = false :=
      RevLayer.hasToffoli_eq_false_of_forall fun g hg => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_cnot _ _
    have hcn2 : RevLayer.hasToffoli (RevGate.cnot (A.getD 0 0) (Z.getD 0 0) ::
        (List.range' 1 (m - 1)).map fun i => RevGate.cnot (B.getD i 0) (Z.getD i 0)) = false :=
      RevLayer.hasToffoli_eq_false_of_forall fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact RevGate.isToffoli_cnot _ _
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_cnot _ _
    have hcn3 : RevLayer.hasToffoli (RevGate.cnot (B.getD 0 0) (Z.getD 0 0) ::
        (List.range' 1 (m - 1)).map fun i => RevGate.cnot (A.getD i 0) (B.getD i 0)) = false :=
      RevLayer.hasToffoli_eq_false_of_forall fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact RevGate.isToffoli_cnot _ _
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_cnot _ _
    have htd : LayeredCircuit.toffoliDepth (draperPrefixCircuit m B Z anc) ≤
        LayeredCircuit.depth (draperPrefixCircuit m B Z anc) :=
      LayeredCircuit.toffoliDepth_le_depth _
    have hd := draperPrefixCircuit_depth_le m B Z anc
    simp only [hcn1, hcn2, hcn3, Bool.false_eq_true, ↓reduceIte]
    split_ifs at hd ⊢ <;> omega

/-- Exact Toffoli-layer mask of `qclaCircuit m` depends ONLY on `m` (independent of wire lists),
so any parallel bank of width-`m` QCLAs has the same Toffoli depth as a single width-`m` QCLA. -/
theorem qclaCircuit_hasToffoli_map (m : ℕ) (A B Z anc A' B' Z' anc' : List ℕ) :
    (qclaCircuit m A B Z anc).map RevLayer.hasToffoli =
      (qclaCircuit m A' B' Z' anc').map RevLayer.hasToffoli := by
  have hd := draperPrefixCircuit_hasToffoli_map m B Z anc B' Z' anc'
  unfold qclaCircuit
  dsimp only
  split_ifs with h0 h1
  · rfl
  · simp [RevLayer.hasToffoli_eq_any]
  · simp only [List.map_append, List.map_cons, List.map_nil, hd]
    have hinitT : RevLayer.hasToffoli ((List.range m).map fun i =>
        RevGate.toffoli (A.getD i 0) (B.getD i 0) (Z.getD (i + 1) 0)) =
        RevLayer.hasToffoli ((List.range m).map fun i =>
          RevGate.toffoli (A'.getD i 0) (B'.getD i 0) (Z'.getD (i + 1) 0)) := by
      simp [RevLayer.hasToffoli_eq_any, Function.comp_def]
    have hinitC : RevLayer.hasToffoli ((List.range' 1 (m - 1)).map fun i =>
        RevGate.cnot (A.getD i 0) (B.getD i 0)) =
        RevLayer.hasToffoli ((List.range' 1 (m - 1)).map fun i =>
          RevGate.cnot (A'.getD i 0) (B'.getD i 0)) := by
      simp [RevLayer.hasToffoli_eq_any, Function.comp_def]
    have hfin1 : RevLayer.hasToffoli (RevGate.cnot (A.getD 0 0) (Z.getD 0 0) ::
        (List.range' 1 (m - 1)).map fun i => RevGate.cnot (B.getD i 0) (Z.getD i 0)) =
        RevLayer.hasToffoli (RevGate.cnot (A'.getD 0 0) (Z'.getD 0 0) ::
          (List.range' 1 (m - 1)).map fun i => RevGate.cnot (B'.getD i 0) (Z'.getD i 0)) := by
      simp [RevLayer.hasToffoli_eq_any, Function.comp_def]
    have hfin2 : RevLayer.hasToffoli (RevGate.cnot (B.getD 0 0) (Z.getD 0 0) ::
        (List.range' 1 (m - 1)).map fun i => RevGate.cnot (A.getD i 0) (B.getD i 0)) =
        RevLayer.hasToffoli (RevGate.cnot (B'.getD 0 0) (Z'.getD 0 0) ::
          (List.range' 1 (m - 1)).map fun i => RevGate.cnot (A'.getD i 0) (B'.getD i 0)) := by
      simp [RevLayer.hasToffoli_eq_any, Function.comp_def]
    rw [hinitT, hinitC, hfin1, hfin2]

/-- Toffoli-count bound for `qclaCircuit`: `≤ 5 * m - 3 * Nat.log 2 m - 4` for all `m ≥ 1`. -/
theorem qclaCircuit_toffoliCount_le {m : ℕ} (hm : 1 ≤ m) (A B Z anc : List ℕ) :
    LayeredCircuit.toffoliCount (qclaCircuit m A B Z anc) ≤
      5 * m - 3 * Nat.log 2 m - 4 := by
  unfold qclaCircuit
  have hm0 : m ≠ 0 := by omega
  by_cases hm1 : m = 1
  · subst hm1
    simp [LayeredCircuit.toffoliCount_cons, RevLayer.toffoliCount_cons]
  · have hm2 : 2 ≤ m := by omega
    simp only [hm0, hm1, ↓reduceIte, LayeredCircuit.toffoliCount_append,
      LayeredCircuit.toffoliCount_cons, LayeredCircuit.toffoliCount_nil]
    have h1 : RevLayer.toffoliCount ((List.range m).map fun i =>
        RevGate.toffoli (A.getD i 0) (B.getD i 0) (Z.getD (i + 1) 0)) = m := by
      have hgen : ∀ (l : List ℕ), RevLayer.toffoliCount (l.map fun i =>
          RevGate.toffoli (A.getD i 0) (B.getD i 0) (Z.getD (i + 1) 0)) = l.length := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, RevLayer.toffoliCount_cons, RevGate.isToffoli_toffoli,
            ↓reduceIte, List.length_cons, ih]
          omega
      simpa using hgen (List.range m)
    have hcnot_zero : ∀ (L' : RevLayer), (∀ g ∈ L', g.isToffoli = false) →
        RevLayer.toffoliCount L' = 0 := by
      intro L' hL'
      induction L' with
      | nil => simp
      | cons g gs ih =>
        simp [hL' g (List.mem_cons_self ..), ih fun g' hg' => hL' g' (List.mem_cons_of_mem _ hg')]
    have h2 : RevLayer.toffoliCount ((List.range' 1 (m - 1)).map fun i =>
        RevGate.cnot (A.getD i 0) (B.getD i 0)) = 0 :=
      hcnot_zero _ fun g hg => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
        exact RevGate.isToffoli_cnot _ _
    have h3 : RevLayer.toffoliCount (RevGate.cnot (A.getD 0 0) (Z.getD 0 0) ::
        (List.range' 1 (m - 1)).map fun i => RevGate.cnot (B.getD i 0) (Z.getD i 0)) = 0 :=
      hcnot_zero _ fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact RevGate.isToffoli_cnot _ _
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_cnot _ _
    have h4 : RevLayer.toffoliCount (RevGate.cnot (B.getD 0 0) (Z.getD 0 0) ::
        (List.range' 1 (m - 1)).map fun i => RevGate.cnot (A.getD i 0) (B.getD i 0)) = 0 :=
      hcnot_zero _ fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact RevGate.isToffoli_cnot _ _
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_cnot _ _
    have hd := draperPrefixCircuit_toffoliCount_le hm2 B Z anc
    have hlog : Nat.log 2 m < m :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega))
    rw [h1, h2, h3, h4]
    omega

/-- Gate-count bound for `qclaCircuit`: `≤ 8 * m - 3 * Nat.log 2 m - 5` for all `m ≥ 1`. -/
theorem qclaCircuit_gateCount_le {m : ℕ} (hm : 1 ≤ m) (A B Z anc : List ℕ) :
    LayeredCircuit.gateCount (qclaCircuit m A B Z anc) ≤
      8 * m - 3 * Nat.log 2 m - 5 := by
  unfold qclaCircuit
  have hm0 : m ≠ 0 := by omega
  by_cases hm1 : m = 1
  · subst hm1
    simp [LayeredCircuit.gateCount_cons]
  · have hm2 : 2 ≤ m := by omega
    simp only [hm0, hm1, ↓reduceIte, LayeredCircuit.gateCount_append,
      LayeredCircuit.gateCount_cons, LayeredCircuit.gateCount_nil, List.length_cons,
      List.length_map, List.length_range, List.length_range']
    rw [draperPrefixCircuit_gateCount_eq_toffoliCount]
    have hd := draperPrefixCircuit_toffoliCount_le hm2 B Z anc
    have hlog : Nat.log 2 m < m :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega))
    omega

theorem qclaCircuit_depth_ge_one {m : ℕ} (hm : 1 ≤ m) (A B Z anc : List ℕ) :
    1 ≤ LayeredCircuit.depth (qclaCircuit m A B Z anc) := by
  unfold qclaCircuit
  split_ifs with h0 h1
  · omega
  · simp [LayeredCircuit.depth_eq_length]
  · simp [LayeredCircuit.depth_eq_length]

/-- **Correctness of `qclaCircuit`**: on `m`-bit registers `A` and `B`, clean `(m + 1)`-bit
output `Z`, and clean `anc`, `qclaCircuit m A B Z anc` writes `readReg x A + readReg x B`
into `Z` while leaving `A`, `B`, `anc`, and every wire outside `Z` unchanged. -/
theorem qclaCircuit_exec {W m : ℕ} {A B Z anc : List ℕ}
    (hm : 1 ≤ m) (hA : A.length = m) (hB : B.length = m) (hZ : Z.length = m + 1)
    (hanc : draperAncCount m ≤ anc.length)
    (hnd : (A ++ B ++ Z ++ anc).Nodup) (hlt : ∀ w ∈ A ++ B ++ Z ++ anc, w < W)
    (x : Fin W → Bool)
    (hzeroZ : ∀ z ∈ Z, readBit x z = false)
    (hzeroA : ∀ a ∈ anc, readBit x a = false) :
    let y := LayeredCircuit.exec (qclaCircuit m A B Z anc) x
    readReg y Z = readReg x A + readReg x B ∧
    (∀ w, w ∉ Z → readBit y w = readBit x w) := by
  have hndAB : (A ++ B).Nodup := (List.nodup_append.mp ((List.nodup_append.mp hnd).1)).1
  have hndA := (List.nodup_append.mp hndAB).1
  have hndB := (List.nodup_append.mp hndAB).2.1
  have hdisjAB := (List.nodup_append.mp hndAB).2.2
  have hndABZ := (List.nodup_append.mp hnd).1
  have hndZ := (List.nodup_append.mp hndABZ).2.1
  have hdisjAB_Z := (List.nodup_append.mp hndABZ).2.2
  have hndBZA : (B ++ Z ++ anc).Nodup := by
    have h1 : (B ++ Z).Nodup := List.nodup_append.mpr ⟨hndB, hndZ, fun b hb z hz =>
      hdisjAB_Z b (List.mem_append_right _ hb) z hz⟩
    exact List.nodup_append.mpr ⟨h1, (List.nodup_append.mp hnd).2.1, fun w hw a ha =>
      (List.nodup_append.mp hnd).2.2 w (by
        rcases List.mem_append.mp hw with hB' | hZ'
        · exact List.mem_append_left _ (List.mem_append_right _ hB')
        · exact List.mem_append_right _ hZ') a ha⟩
  have hltBZA : ∀ w ∈ B ++ Z ++ anc, w < W := fun w hw => by
    apply hlt; simp only [List.mem_append] at hw ⊢; tauto
  have hvalid := qclaCircuit_valid hA hB hZ hanc hnd hlt
  set a := readReg x A
  set b := readReg x B
  have ha_lt : a < 2 ^ m := hA ▸ readReg_lt x A
  have hb_lt : b < 2 ^ m := hB ▸ readReg_lt x B
  have hsum_lt : a + b < 2 ^ Z.length := by rw [hZ, pow_succ]; omega
  have ha_bit (i : ℕ) (hi : i < m) : a.testBit i = readBit x (A.getD i 0) := by
    rw [getD_eq A 0 (by omega), testBit_readReg x A i]
    simp [show i < A.length by omega]
  have hb_bit (i : ℕ) (hi : i < m) : b.testBit i = readBit x (B.getD i 0) := by
    rw [getD_eq B 0 (by omega), testBit_readReg x B i]
    simp [show i < B.length by omega]
  have hsum_bit (j : ℕ) (hj : j < m + 1) :
      (a + b).testBit j =
        if j < m then readBit x (A.getD j 0) ^^ readBit x (B.getD j 0) ^^ addCarry a b j
        else addCarry a b m := by
    rw [add_testBit]
    split_ifs with hjm
    · rw [ha_bit j hjm, hb_bit j hjm]
    · have hjm' : j = m := by omega
      subst hjm'
      rw [Nat.testBit_lt_two_pow ha_lt, Nat.testBit_lt_two_pow hb_lt]
      simp
  by_cases hm1 : m = 1
  · subst hm1
    have hq_eq : qclaCircuit 1 A B Z anc =
        [ [RevGate.toffoli (A.getD 0 0) (B.getD 0 0) (Z.getD 1 0)],
          [RevGate.cnot (A.getD 0 0) (Z.getD 0 0)],
          [RevGate.cnot (B.getD 0 0) (Z.getD 0 0)] ] := by
      simp [qclaCircuit]
    have hL0 : RevLayer.Valid W [RevGate.toffoli (A.getD 0 0) (B.getD 0 0) (Z.getD 1 0)] :=
      hvalid.mem (by rw [hq_eq]; simp)
    have hL1 : RevLayer.Valid W [RevGate.cnot (A.getD 0 0) (Z.getD 0 0)] :=
      hvalid.mem (by rw [hq_eq]; simp)
    have hL2 : RevLayer.Valid W [RevGate.cnot (B.getD 0 0) (Z.getD 0 0)] :=
      hvalid.mem (by rw [hq_eq]; simp)
    have hZ0_ne_Z1 : Z.getD 0 0 ≠ Z.getD 1 0 := by
      rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), ne_eq,
        List.Nodup.getElem_inj_iff hndZ]
      omega
    have hA0_ne_Z : ∀ j < 2, A.getD 0 0 ≠ Z.getD j 0 := fun j hj =>
      hdisjAB_Z _
        (List.mem_append_left _ (by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _))
        _ (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _)
    have hB0_ne_Z : ∀ j < 2, B.getD 0 0 ≠ Z.getD j 0 := fun j hj =>
      hdisjAB_Z _
        (List.mem_append_right _ (by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _))
        _ (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _)
    set s1 := LayeredCircuit.exec [[RevGate.toffoli (A.getD 0 0) (B.getD 0 0) (Z.getD 1 0)]] x
    set s2 := LayeredCircuit.exec [[RevGate.cnot (A.getD 0 0) (Z.getD 0 0)]] s1
    set s3 := LayeredCircuit.exec [[RevGate.cnot (B.getD 0 0) (Z.getD 0 0)]] s2
    have hy_eq : LayeredCircuit.exec (qclaCircuit 1 A B Z anc) x = s3 := by
      rw [hq_eq, LayeredCircuit.exec_cons, LayeredCircuit.exec_cons]
    have hnotZ : ∀ w, w ∉ Z → readBit s3 w = readBit x w := by
      intro w hw
      have hne0 : Z.getD 0 0 ≠ w := fun h =>
        hw (h ▸ by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _)
      have hne1 : Z.getD 1 0 ≠ w := fun h =>
        hw (h ▸ by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _)
      rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hne0),
        LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hne0),
        LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hne1)]
    refine ⟨?_, fun w hw => hy_eq ▸ hnotZ w hw⟩
    rw [hy_eq]
    refine readReg_eq_of_testBit s3 Z (a + b) hsum_lt fun j hj => ?_
    rw [hsum_bit j (by omega), ← getD_eq Z 0 hj]
    have hZ0_0 : readBit x (Z.getD 0 0) = false :=
      hzeroZ _ (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _)
    have hZ1_0 : readBit x (Z.getD 1 0) = false :=
      hzeroZ _ (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _)
    have hj2 : j < 2 := by omega
    interval_cases j
    · simp only [Nat.zero_lt_one, ↓reduceIte, addCarry_zero, Bool.xor_false]
      have r2 := LayeredCircuit.readBit_exec_singleton_of_mem hL2 (List.mem_singleton_self _) s2
      have r1 := LayeredCircuit.readBit_exec_singleton_of_mem hL1 (List.mem_singleton_self _) s1
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at r1 r2
      have hB1 : readBit s2 (B.getD 0 0) = readBit x (B.getD 0 0) := by
        rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne
              (by simpa using (hB0_ne_Z 0 (by omega)).symm),
            LayeredCircuit.readBit_exec_singleton_of_forall_ne
              (by simpa using (hB0_ne_Z 1 (by omega)).symm)]
      have hA1 : readBit s1 (A.getD 0 0) = readBit x (A.getD 0 0) :=
        LayeredCircuit.readBit_exec_singleton_of_forall_ne
          (by simpa using (hA0_ne_Z 1 (by omega)).symm) x
      have hZ01 : readBit s1 (Z.getD 0 0) = false := by
        rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hZ0_ne_Z1.symm),
          hZ0_0]
      rw [r2, r1, hB1, hA1, hZ01, Bool.false_xor]
    · simp only [lt_self_iff_false, ↓reduceIte]
      have hcarry1 : addCarry a b 1 = (readBit x (A.getD 0 0) && readBit x (B.getD 0 0)) := by
        rw [addCarry_succ, addCarry_zero, ha_bit 0 (by omega), hb_bit 0 (by omega)]; simp
      rw [hcarry1]
      rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hZ0_ne_Z1),
        LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hZ0_ne_Z1)]
      have r0 := LayeredCircuit.readBit_exec_singleton_of_mem hL0 (List.mem_singleton_self _) x
      simp only [RevGate.target_toffoli, RevGate.controls_toffoli, List.all_cons, List.all_nil,
        Bool.and_true] at r0
      rw [r0, hZ1_0, Bool.false_xor]
  · have hm2 : 2 ≤ m := by omega
    set initTof : RevLayer := (List.range m).map fun i =>
      RevGate.toffoli (A.getD i 0) (B.getD i 0) (Z.getD (i + 1) 0)
    set initCnot : RevLayer := (List.range' 1 (m - 1)).map fun i =>
      RevGate.cnot (A.getD i 0) (B.getD i 0)
    set finCnot1 : RevLayer :=
      RevGate.cnot (A.getD 0 0) (Z.getD 0 0) ::
      (List.range' 1 (m - 1)).map fun i => RevGate.cnot (B.getD i 0) (Z.getD i 0)
    set finCnot2 : RevLayer :=
      RevGate.cnot (B.getD 0 0) (Z.getD 0 0) ::
      (List.range' 1 (m - 1)).map fun i => RevGate.cnot (A.getD i 0) (B.getD i 0)
    have hq_eq : qclaCircuit m A B Z anc =
        [initTof, initCnot] ++ draperPrefixCircuit m B Z anc ++ [finCnot1, finCnot2] := by
      simp [qclaCircuit, show m ≠ 0 by omega, hm1, initTof, initCnot, finCnot1, finCnot2]
    have hV_initT : RevLayer.Valid W initTof := hvalid.mem (by rw [hq_eq]; simp)
    have hV_initC : RevLayer.Valid W initCnot := hvalid.mem (by rw [hq_eq]; simp)
    have hV_fin1 : RevLayer.Valid W finCnot1 := hvalid.mem (by rw [hq_eq]; simp)
    have hV_fin2 : RevLayer.Valid W finCnot2 := hvalid.mem (by rw [hq_eq]; simp)
    set s1 := LayeredCircuit.exec [initTof] x
    set s2 := LayeredCircuit.exec [initCnot] s1
    set s3 := LayeredCircuit.exec (draperPrefixCircuit m B Z anc) s2
    set s4 := LayeredCircuit.exec [finCnot1] s3
    set s5 := LayeredCircuit.exec [finCnot2] s4
    have hy_eq : LayeredCircuit.exec (qclaCircuit m A B Z anc) x = s5 := by
      rw [hq_eq, LayeredCircuit.exec_append, LayeredCircuit.exec_append,
        LayeredCircuit.exec_cons initTof [initCnot] x,
        LayeredCircuit.exec_cons initCnot [] s1, LayeredCircuit.exec_nil,
        LayeredCircuit.exec_cons finCnot1 [finCnot2] s3,
        LayeredCircuit.exec_cons finCnot2 [] s4, LayeredCircuit.exec_nil]
    -- Layer 1: initTof writes g0 i into Z[i+1], leaves everything outside Z.tail unchanged.
    have hs1_notZ : ∀ w, w ∉ Z.tail → readBit s1 w = readBit x w := fun w hw => by
      refine LayeredCircuit.readBit_exec_singleton_of_forall_ne ?_ x
      intro g hg heq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have hilt := List.mem_range.mp hi
      simp only [RevGate.target_toffoli] at heq
      have hmZ : Z.getD (i + 1) 0 ∈ Z.tail := by
        cases hZc : Z with
        | nil => simp [hZc] at hZ
        | cons z0 zt =>
          rw [getD_eq (z0 :: zt) 0 (by simp [hZc] at hZ; simp only [List.length_cons]; omega)]
          simp only [List.tail_cons]
          exact List.getElem_mem (by simp [hZc] at hZ; omega)
      exact hw (heq ▸ hmZ)
    have hs1_Z : ∀ j, 1 ≤ j → j ≤ m →
        readBit s1 (Z.getD j 0) = (a.testBit (j - 1) && b.testBit (j - 1)) := by
      intro j hj1 hjm
      have hg : RevGate.toffoli (A.getD (j - 1) 0) (B.getD (j - 1) 0) (Z.getD j 0) ∈ initTof := by
        refine List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩
        simp [show j - 1 + 1 = j by omega]
      have hread := LayeredCircuit.readBit_exec_singleton_of_mem hV_initT hg x
      simp only [RevGate.target_toffoli, RevGate.controls_toffoli, List.all_cons, List.all_nil,
        Bool.and_true] at hread
      have hz0 : readBit x (Z.getD j 0) = false :=
        hzeroZ _ (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _)
      rw [hread, hz0, Bool.false_xor, ha_bit _ (by omega), hb_bit _ (by omega)]
    -- Layer 2: initCnot sets B[i] = a_i ^^ b_i for 1 ≤ i < m, leaving outside B.tail unchanged.
    have hs2_notB : ∀ w, w ∉ B.tail → readBit s2 w = readBit s1 w := fun w hw => by
      refine LayeredCircuit.readBit_exec_singleton_of_forall_ne ?_ s1
      intro g hg heq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range'_1] at hi
      simp only [RevGate.target_cnot] at heq
      have hmB : B.getD i 0 ∈ B.tail := by
        cases hBc : B with
        | nil => simp [hBc] at hB; omega
        | cons b0 bt =>
          have hi1 : i = (i - 1) + 1 := by omega
          rw [hi1, getD_eq (b0 :: bt) 0 (by simp [hBc] at hB; simp only [List.length_cons]; omega)]
          simp only [List.tail_cons]
          exact List.getElem_mem (by simp [hBc] at hB; omega)
      exact hw (heq ▸ hmB)
    have hs2_B : ∀ i, 1 ≤ i → i < m →
        readBit s2 (B.getD i 0) = (a.testBit i ^^ b.testBit i) := by
      intro i hi1 him
      have hg : RevGate.cnot (A.getD i 0) (B.getD i 0) ∈ initCnot :=
        List.mem_map.mpr ⟨i, List.mem_range'_1.mpr ⟨hi1, by omega⟩, rfl⟩
      have hread := LayeredCircuit.readBit_exec_singleton_of_mem hV_initC hg s1
      simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
        Bool.and_true] at hread
      have hAnZ : A.getD i 0 ∉ Z.tail := fun h =>
        hdisjAB_Z _
          (List.mem_append_left _ (by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _))
          _ (List.mem_of_mem_tail h) rfl
      have hBnZ : B.getD i 0 ∉ Z.tail := fun h =>
        hdisjAB_Z _
          (List.mem_append_right _ (by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _))
          _ (List.mem_of_mem_tail h) rfl
      rw [hread, hs1_notZ _ hBnZ, hs1_notZ _ hAnZ, ha_bit i him, hb_bit i him, Bool.xor_comm]
    -- Layer 3: draperPrefixCircuit computes rangeG into Z[1..m], restores anc, leaves rest.
    have hZ_notB : ∀ z ∈ Z, z ∉ B.tail := fun z hz hB' =>
      hdisjAB_Z z (List.mem_append_right _ (List.mem_of_mem_tail hB')) z hz rfl
    have hanc_notB : ∀ w ∈ anc, w ∉ B.tail := fun w hw hB' =>
      (List.nodup_append.mp hnd).2.2 w
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_tail hB'))) w hw rfl
    have hanc_notZ : ∀ w ∈ anc, w ∉ Z.tail := fun w hw hZ' =>
      (List.nodup_append.mp hnd).2.2 w (List.mem_append_right _ (List.mem_of_mem_tail hZ')) w hw rfl
    let g0 : ℕ → Bool := fun i => a.testBit i && b.testBit i
    let p0 : ℕ → Bool := fun i => a.testBit i ^^ b.testBit i
    have hexcl : ∀ i, 1 ≤ i → i < m → g0 i = true → p0 i = false := by
      intro i _ _ hg
      simp only [g0, p0] at hg ⊢
      cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
    obtain ⟨hs3_Z, hs3_anc, hs3_out⟩ := draperPrefixCircuit_exec
      (le_of_eq hB.symm) (le_of_eq hZ.symm) hanc hndBZA hltBZA g0 p0 hexcl s2 hs2_B
      (fun j hj1 hjm => by
        have hZmem : Z.getD j 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
        rw [hs2_notB _ (hZ_notB _ hZmem), hs1_Z j hj1 hjm])
      (fun w hw => by
        rw [hs2_notB w (hanc_notB w hw), hs1_notZ w (hanc_notZ w hw), hzeroA w hw])
    have hA_notZA : ∀ w ∈ A, w ∉ Z.tail ++ anc := fun w hw h => by
      rcases List.mem_append.mp h with hZ' | hA'
      · exact hdisjAB_Z w (List.mem_append_left _ hw) w (List.mem_of_mem_tail hZ') rfl
      · exact (List.nodup_append.mp hnd).2.2 w
          (List.mem_append_left _ (List.mem_append_left _ hw)) w hA' rfl
    have hB_notZA : ∀ w ∈ B, w ∉ Z.tail ++ anc := fun w hw h => by
      rcases List.mem_append.mp h with hZ' | hA'
      · exact hdisjAB_Z w (List.mem_append_right _ hw) w (List.mem_of_mem_tail hZ') rfl
      · exact (List.nodup_append.mp hnd).2.2 w
          (List.mem_append_left _ (List.mem_append_right _ hw)) w hA' rfl
    have hA_notB : ∀ w ∈ A, w ∉ B.tail := fun w hw hB' =>
      hdisjAB w hw w (List.mem_of_mem_tail hB') rfl
    have hA_notZ : ∀ w ∈ A, w ∉ Z.tail := fun w hw hZ' =>
      hdisjAB_Z w (List.mem_append_left _ hw) w (List.mem_of_mem_tail hZ') rfl
    have hB0_notBtail : B.getD 0 0 ∉ B.tail := by
      cases hBc : B with
      | nil => simp [hBc] at hB; omega
      | cons b0 bt =>
        rw [hBc] at hndB
        simpa [List.nodup_cons] using (List.nodup_cons.mp hndB).1
    have hZ0_notZtail : Z.getD 0 0 ∉ Z.tail := by
      cases hZc : Z with
      | nil => simp [hZc] at hZ
      | cons z0 zt =>
        rw [hZc] at hndZ
        simpa [List.nodup_cons] using (List.nodup_cons.mp hndZ).1
    have hZ0_notZA : Z.getD 0 0 ∉ Z.tail ++ anc := fun h => by
      rcases List.mem_append.mp h with hZ' | hA'
      · exact hZ0_notZtail hZ'
      · exact (List.nodup_append.mp hnd).2.2 _
          (List.mem_append_right _ (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _))
          _ hA' rfl
    -- Layer 4: finCnot1 updates Z[0] ^= A[0] and Z[i] ^= B[i] (1 ≤ i < m); leaves rest unchanged.
    have hs4_notZ : ∀ w, w ∉ Z → readBit s4 w = readBit s3 w := fun w hw => by
      refine LayeredCircuit.readBit_exec_singleton_of_forall_ne ?_ s3
      intro g hg heq
      rcases List.mem_cons.mp hg with rfl | hg
      · simp only [RevGate.target_cnot] at heq
        exact hw (heq ▸ by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        rw [List.mem_range'_1] at hi
        simp only [RevGate.target_cnot] at heq
        exact hw (heq ▸ by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _)
    -- Layer 5: finCnot2 updates Z[0] ^= B[0] and restores B[i] ^= A[i] (1 ≤ i < m).
    have hs5_notZB : ∀ w, w ∉ Z → w ∉ B.tail → readBit s5 w = readBit s4 w := fun w hwZ hwB => by
      refine LayeredCircuit.readBit_exec_singleton_of_forall_ne ?_ s4
      intro g hg heq
      rcases List.mem_cons.mp hg with rfl | hg
      · simp only [RevGate.target_cnot] at heq
        exact hwZ (heq ▸ by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        rw [List.mem_range'_1] at hi
        simp only [RevGate.target_cnot] at heq
        have hmB : B.getD i 0 ∈ B.tail := by
          cases hBc : B with
          | nil => simp [hBc] at hB; omega
          | cons b0 bt =>
            have hi1 : i = (i - 1) + 1 := by omega
            rw [hi1,
              getD_eq (b0 :: bt) 0 (by simp [hBc] at hB; simp only [List.length_cons]; omega)]
            simp only [List.tail_cons]
            exact List.getElem_mem (by simp [hBc] at hB; omega)
        exact hwB (heq ▸ hmB)
    refine ⟨?_, ?_⟩
    · rw [hy_eq]
      refine readReg_eq_of_testBit s5 Z (a + b) hsum_lt fun j hj => ?_
      rw [hsum_bit j (by omega), ← getD_eq Z 0 hj]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [show 0 < m by omega, ↓reduceIte, addCarry_zero, Bool.xor_false]
        have hg2 : RevGate.cnot (B.getD 0 0) (Z.getD 0 0) ∈ finCnot2 := List.mem_cons_self ..
        have hg1 : RevGate.cnot (A.getD 0 0) (Z.getD 0 0) ∈ finCnot1 := List.mem_cons_self ..
        have r2 := LayeredCircuit.readBit_exec_singleton_of_mem hV_fin2 hg2 s4
        have r1 := LayeredCircuit.readBit_exec_singleton_of_mem hV_fin1 hg1 s3
        simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
          Bool.and_true] at r1 r2
        have hB0_mem : B.getD 0 0 ∈ B := by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _
        have hA0_mem : A.getD 0 0 ∈ A := by rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
        have hB0_notZ : B.getD 0 0 ∉ Z := fun h =>
          hdisjAB_Z _ (List.mem_append_right _ hB0_mem) _ h rfl
        have hA0_notZ : A.getD 0 0 ∉ Z := fun h =>
          hdisjAB_Z _ (List.mem_append_left _ hA0_mem) _ h rfl
        have hB0_s4 : readBit s4 (B.getD 0 0) = readBit x (B.getD 0 0) := by
          rw [hs4_notZ _ hB0_notZ, hs3_out _ (hB_notZA _ hB0_mem), hs2_notB _ hB0_notBtail,
            hs1_notZ _ (fun h => hB0_notZ (List.mem_of_mem_tail h))]
        have hA0_s3 : readBit s3 (A.getD 0 0) = readBit x (A.getD 0 0) := by
          rw [hs3_out _ (hA_notZA _ hA0_mem), hs2_notB _ (hA_notB _ hA0_mem),
            hs1_notZ _ (hA_notZ _ hA0_mem)]
        have hZ0_s3 : readBit s3 (Z.getD 0 0) = false := by
          have hZ0_mem : Z.getD 0 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
          rw [hs3_out _ hZ0_notZA, hs2_notB _ (hZ_notB _ hZ0_mem), hs1_notZ _ hZ0_notZtail,
            hzeroZ _ hZ0_mem]
        rw [r2, r1, hB0_s4, hA0_s3, hZ0_s3, Bool.false_xor]
      · have hj1 : 1 ≤ j := by omega
        have hne_fin2 : ∀ g ∈ finCnot2, g.target ≠ Z.getD j 0 := by
          intro g hg heq
          rcases List.mem_cons.mp hg with rfl | hg
          · simp only [RevGate.target_cnot] at heq
            rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega)] at heq
            have := (List.Nodup.getElem_inj_iff hndZ).mp heq; omega
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
            rw [List.mem_range'_1] at hi
            simp only [RevGate.target_cnot] at heq
            exact hdisjAB_Z _ (List.mem_append_right _
                (by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _))
              _ (by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _) heq
        rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne hne_fin2]
        by_cases hjm : j < m
        · rw [ite_eq_left hjm]
          have hg1 : RevGate.cnot (B.getD j 0) (Z.getD j 0) ∈ finCnot1 :=
            List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨j, List.mem_range'_1.mpr ⟨hj1, by omega⟩, rfl⟩)
          have r1 := LayeredCircuit.readBit_exec_singleton_of_mem hV_fin1 hg1 s3
          simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
            Bool.and_true] at r1
          have hBj_mem : B.getD j 0 ∈ B := by rw [getD_eq B 0 (by omega)]; exact List.getElem_mem _
          have hBj_s3 : readBit s3 (B.getD j 0) = (a.testBit j ^^ b.testBit j) := by
            rw [hs3_out _ (hB_notZA _ hBj_mem), hs2_B j hj1 hjm]
          have hZj_s3 : readBit s3 (Z.getD j 0) = addCarry a b j := by
            rw [hs3_Z j hj1 (by omega), addCarry_eq_rangeG a b p0 (fun _ _ => rfl)]
          rw [r1, hBj_s3, hZj_s3, ha_bit j hjm, hb_bit j hjm, Bool.xor_comm]
        · have hjeq : j = m := by omega
          subst j
          rw [ite_eq_right (lt_irrefl m)]
          have hne_fin1 : ∀ g ∈ finCnot1, g.target ≠ Z.getD m 0 := by
            intro g hg heq
            rcases List.mem_cons.mp hg with rfl | hg
            · simp only [RevGate.target_cnot] at heq
              rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega)] at heq
              have := (List.Nodup.getElem_inj_iff hndZ).mp heq; omega
            · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
              rw [List.mem_range'_1] at hi
              simp only [RevGate.target_cnot] at heq
              rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega)] at heq
              have := (List.Nodup.getElem_inj_iff hndZ).mp heq; omega
          rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne hne_fin1,
            hs3_Z m (by omega) le_rfl, addCarry_eq_rangeG a b p0 (fun _ _ => rfl)]
    · intro w hwZ
      rw [hy_eq]
      by_cases hwB : w ∈ B.tail
      · cases hBc : B with
        | nil => rw [hBc] at hwB; simp at hwB
        | cons b0 bt =>
          rw [hBc] at hB hndB
          rw [hBc, List.tail_cons] at hwB
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hwB
          have hik : k + 1 < m := by simp at hB; omega
          have hgetB : B.getD (k + 1) 0 = bt[k]'hk := by
            rw [hBc, getD_eq (b0 :: bt) 0 (by simp; omega)]; rfl
          have hg2 : RevGate.cnot (A.getD (k + 1) 0) (B.getD (k + 1) 0) ∈ finCnot2 :=
            List.mem_cons_of_mem _ (List.mem_map.mpr
              ⟨k + 1, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)
          have r2 := LayeredCircuit.readBit_exec_singleton_of_mem hV_fin2 hg2 s4
          simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
            Bool.and_true] at r2
          have hB_mem : B.getD (k + 1) 0 ∈ B := by
            rw [hgetB, hBc]; exact List.mem_cons_of_mem _ (List.getElem_mem hk)
          have hA_mem : A.getD (k + 1) 0 ∈ A := by
            rw [getD_eq A 0 (by omega)]; exact List.getElem_mem _
          have hA_notZ' : A.getD (k + 1) 0 ∉ Z := fun h =>
            hdisjAB_Z _ (List.mem_append_left _ hA_mem) _ h rfl
          have hB_s4 :
              readBit s4 (B.getD (k + 1) 0) = (a.testBit (k + 1) ^^ b.testBit (k + 1)) := by
            rw [hs4_notZ _ (hgetB ▸ hwZ), hs3_out _ (hB_notZA _ hB_mem),
              hs2_B (k + 1) (by omega) hik]
          have hA_s4 : readBit s4 (A.getD (k + 1) 0) = a.testBit (k + 1) := by
            rw [hs4_notZ _ hA_notZ', hs3_out _ (hA_notZA _ hA_mem),
              hs2_notB _ (hA_notB _ hA_mem), hs1_notZ _ (hA_notZ _ hA_mem), ha_bit _ hik]
          rw [← hgetB, r2, hB_s4, hA_s4, ← hb_bit (k + 1) hik]
          cases a.testBit (k + 1) <;> cases b.testBit (k + 1) <;> rfl
      · rw [hs5_notZB w hwZ hwB, hs4_notZ w hwZ]
        by_cases hwA : w ∈ anc
        · rw [hs3_anc w hwA, hzeroA w hwA]
        · have hwZA : w ∉ Z.tail ++ anc := fun h => by
            rcases List.mem_append.mp h with hZ' | hA'
            · exact hwZ (List.mem_of_mem_tail hZ')
            · exact hwA hA'
          rw [hs3_out w hwZA, hs2_notB w hwB, hs1_notZ w (fun h => hwZ (List.mem_of_mem_tail h))]

/-! ### Layer-index Toffoli bound for parallel banks -/

/-- All Toffoli layers of `qclaCircuit m` occur at indices `< 2 * Nat.log 2 m + 4`. -/
theorem qclaCircuit_hasToffoli_eq_false {m : ℕ} (hm : 1 ≤ m) (A B Z anc : List ℕ)
    {i : ℕ} (hi : i < (qclaCircuit m A B Z anc).length)
    (hge : 2 * Nat.log 2 m + 4 ≤ i) :
    RevLayer.hasToffoli (qclaCircuit m A B Z anc)[i] = false := by
  unfold qclaCircuit at hi ⊢
  dsimp only at hi ⊢
  split_ifs at hi ⊢ with hm0 hm1
  · omega
  · simp only [List.length_cons, List.length_nil] at hi
    omega
  · set pref := [ (List.range m).map fun k =>
        RevGate.toffoli (A.getD k 0) (B.getD k 0) (Z.getD (k + 1) 0),
      (List.range' 1 (m - 1)).map fun k =>
        RevGate.cnot (A.getD k 0) (B.getD k 0) ] ++ draperPrefixCircuit m B Z anc
    set fin1 : RevLayer := RevGate.cnot (A.getD 0 0) (Z.getD 0 0) ::
      (List.range' 1 (m - 1)).map fun k => RevGate.cnot (B.getD k 0) (Z.getD k 0)
    set fin2 : RevLayer := RevGate.cnot (B.getD 0 0) (Z.getD 0 0) ::
      (List.range' 1 (m - 1)).map fun k => RevGate.cnot (A.getD k 0) (B.getD k 0)
    have hpref_len : pref.length ≤ 2 * Nat.log 2 m + 4 := by
      have hd := draperPrefixCircuit_depth_le m B Z anc
      rw [LayeredCircuit.depth_eq_length] at hd
      simp only [pref, List.length_append, List.length_cons, List.length_nil]
      split_ifs at hd <;> omega
    have hge_pref : pref.length ≤ i := le_trans hpref_len hge
    rw [List.getElem_append_right hge_pref]
    have hj_lt : i - pref.length < [fin1, fin2].length := by
      simp only [List.length_append] at hi; omega
    have hcn1 : RevLayer.hasToffoli fin1 = false :=
      RevLayer.hasToffoli_eq_false_of_forall fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact RevGate.isToffoli_cnot _ _
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_cnot _ _
    have hcn2 : RevLayer.hasToffoli fin2 = false :=
      RevLayer.hasToffoli_eq_false_of_forall fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact RevGate.isToffoli_cnot _ _
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_cnot _ _
    have hmem : [fin1, fin2][i - pref.length]'hj_lt ∈ [fin1, fin2] := List.getElem_mem hj_lt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq <;> rw [heq]
    · exact hcn1
    · exact hcn2

end Papers.arxiv_2604_09847
