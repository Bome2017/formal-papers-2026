module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Motlagh, Matthew Pocrnic, "Halving
   the cost of QROM", arXiv:2605.20334, https://arxiv.org/abs/2605.20334. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20334.QromLayout

/-!
# Bit-Packet QROM Correctness, Restore Operation, and Theorem 1

This module proves functional correctness of the sequential bit-packet QROM circuit constructed
in `QromLayout.lean`, establishing Theorem 1 (`thm:mu_bit_qrom`, Equation (A1) `eq:non_2_cost`,
Appendix A) and the periodic masking and `	extsc{Restore}` operation of Appendix B (`sec:restore`)
of `arXiv:2605.20334`.

## Main definitions

- `Papers.arxiv_2605_20334.effCtrl`: effective control bit (`true` when uncontrolled).
- `Papers.arxiv_2605_20334.ValidQromInput`: precondition on address `< N`, clean output `|0⟩^b`,
  and clean ancillas `|0⟩`.
- `Papers.arxiv_2605_20334.stateAfterPhase`: register state after `s` loading-and-copying
  iterations showing the periodic dirty-qubit mask prior to `	extsc{Restore}`.
- `Papers.arxiv_2605_20334.qromTargetState`: target QROM state restoring address, dirty
  ancillas, and clean ancillas identically while writing `|f(x)⟩` into the output register.

## Main results

- `Papers.arxiv_2605_20334.realizesOn_loadPhases`: exact periodic masking state before
  `	extsc{Restore}`.
- `Papers.arxiv_2605_20334.realizesOn_bitPacketQromCircuit`: exact basis-state realization of
  the full bit-packet QROM circuit.
- `Papers.arxiv_2605_20334.thm_mu_bit_qrom`,
  `Papers.arxiv_2605_20334.thm_mu_bit_qrom_superposition`,
  `Papers.arxiv_2605_20334.thm_mu_bit_qrom_controlled`: Theorem 1 (`thm:mu_bit_qrom`) on
  basis states, arbitrary superpositions, and controlled-`	extsc{Sel}` exact equality.
- `Papers.arxiv_2605_20334.appendixB_five_bit_periodic_mask`: Appendix B `b = 5, μ = 2`
  periodic-masking example.
-/

public section

namespace Papers.arxiv_2605_20334

open Cslib.Quantum

section BitPacketCorrectness

variable {N b μ k_r : ℕ}

/-! ### Functional correctness of `\textsc{Sel}`, `\textsc{Copy}`, and `\textsc{Restore}` -/

/-- The effective control bit of a basis state `x` (`true` when `hasCtrl = false`, and
`x ctrlWire` when `hasCtrl = true`). -/
@[expose] def effCtrl (N b μ k_r : ℕ) : (hasCtrl : Bool) →
    (Fin (QromLayout.width N b μ k_r hasCtrl) → Bool) → Bool
  | false, _ => true
  | true, x => x (QromLayout.ctrlWire N b μ k_r)

theorem effCtrl_false (N b μ k_r : ℕ) (x : Fin (QromLayout.width N b μ k_r false) → Bool) :
    effCtrl N b μ k_r false x = true := rfl

theorem effCtrl_true (N b μ k_r : ℕ) (x : Fin (QromLayout.width N b μ k_r true) → Bool) :
    effCtrl N b μ k_r true x = x (QromLayout.ctrlWire N b μ k_r) := rfl

/-- Register state predicate: valid address `x < N`, all clean ancillas initialized to `false`,
output qubits initialized to `false` (for initial states). -/
@[expose] def ValidQromInput (N b μ k_r : ℕ) (hasCtrl : Bool)
    (x : Fin (QromLayout.width N b μ k_r hasCtrl) → Bool) : Prop :=
  natOfMSB x (QromLayout.fullAddr N b μ k_r hasCtrl) < N ∧
  (∀ t : Fin b, x (QromLayout.outWire N b μ k_r hasCtrl t) = false) ∧
  (∀ a : Fin (cleanAncillaCount N k_r), x (QromLayout.ancWire N b μ k_r hasCtrl a) = false)

/-- Target state after `s` loading-and-copying iterations (before `\textsc{Restore}`):
address, control, and clean ancillas unchanged; output bits `t < s * μ` hold
`(if ctrl then f(x)_t else false) ^^ (if r > 0 then φ_{r, t % μ} else false)` while output bits
`t ≥ s * μ` remain `false`; dirty qubit `(l, j)` holds
`φ_{l, j} ^^ (if ctrl then loadedMask s q l j else false)`. -/
@[expose] def stateAfterPhase (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ) (hasCtrl : Bool) (s : ℕ)
    (x : Fin (QromLayout.width N b μ k_r hasCtrl) → Bool) :
    Fin (QromLayout.width N b μ k_r hasCtrl) → Bool :=
  let q := natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl)
  let r := natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl)
  let en := effCtrl N b μ k_r hasCtrl x
  fun w ↦
    if QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r then
      let t := w.val - QromLayout.outStart N k_r
      if t < s * μ then
        (if en then fBit f (q * 2 ^ k_r + r) t else false) ^^
          (if hr : 1 ≤ r ∧ r < 2 ^ k_r then
            if hj : t % μ < μ then
              x (QromLayout.dirtyWire N b μ k_r hasCtrl r hr.1 hr.2 (t % μ) hj)
            else false
          else false)
      else x w
    else if QromLayout.dirtyStart N b k_r ≤ w.val ∧ w.val < QromLayout.ancStart N b μ k_r then
      if 0 < μ then
        let off := w.val - QromLayout.dirtyStart N b k_r
        x w ^^ (if en then loadedMask f μ k_r s q (off / μ + 1) (off % μ) else false)
      else x w
    else x w

private theorem stateAfterPhase_eq_self_of_not_out_not_dirty (f : Fin N → (Fin b → Bool))
    (hasCtrl : Bool) (s : ℕ) (x : Fin (QromLayout.width N b μ k_r hasCtrl) → Bool)
    (w : Fin (QromLayout.width N b μ k_r hasCtrl))
    (hno : ¬ (QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r))
    (hnd : ¬ (QromLayout.dirtyStart N b k_r ≤ w.val ∧ w.val < QromLayout.ancStart N b μ k_r)) :
    stateAfterPhase f μ k_r hasCtrl s x w = x w := by
  simp only [stateAfterPhase, hno, hnd, ite_false]

/-- Target final state of QROM (`eq:data_load` when `hasCtrl = false`, and singly-controlled
QROM when `hasCtrl = true`): address, dirty ancillas, clean ancillas, and control wire are ALL
restored identically; output register holds `|f(x)⟩` (or `|0⟩` when controlled and control is
`false`). -/
@[expose] def qromTargetState (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ) (hasCtrl : Bool)
    (x : Fin (QromLayout.width N b μ k_r hasCtrl) → Bool) :
    Fin (QromLayout.width N b μ k_r hasCtrl) → Bool :=
  let addr := natOfMSB x (QromLayout.fullAddr N b μ k_r hasCtrl)
  let en := effCtrl N b μ k_r hasCtrl x
  fun w ↦
    if QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r then
      let t := w.val - QromLayout.outStart N k_r
      x w ^^ (if en then fBit f addr t else false)
    else x w

theorem qromTargetState_of_out {N b : ℕ} (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ) (hasCtrl : Bool)
    (x : Fin (QromLayout.width N b μ k_r hasCtrl) → Bool)
    (w : Fin (QromLayout.width N b μ k_r hasCtrl))
    (hO : QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r) :
    qromTargetState f μ k_r hasCtrl x w =
      (x w ^^ (if effCtrl N b μ k_r hasCtrl x then
        fBit f (natOfMSB x (QromLayout.fullAddr N b μ k_r hasCtrl))
          (w.val - QromLayout.outStart N k_r) else false)) := by
  unfold qromTargetState
  simp only [hO, and_self, ↓reduceIte]

theorem qromTargetState_of_not_out {N b : ℕ} (f : Fin N → (Fin b → Bool)) (μ k_r : ℕ)
    (hasCtrl : Bool) (x : Fin (QromLayout.width N b μ k_r hasCtrl) → Bool)
    (w : Fin (QromLayout.width N b μ k_r hasCtrl))
    (hnotO : ¬ (QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r)) :
    qromTargetState f μ k_r hasCtrl x w = x w := by
  unfold qromTargetState
  simp only [hnotO, ite_false]

private theorem mem_selOutTargets_iff (f : Fin N → (Fin b → Bool)) (hasCtrl : Bool) (s q : ℕ)
    (w : Fin (QromLayout.width N b μ k_r hasCtrl)) :
    w ∈ selOutTargets f μ k_r hasCtrl s q ↔
      ∃ _ : QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r,
        let t := w.val - QromLayout.outStart N k_r
        s * μ ≤ t ∧ t < s * μ + packetLen b μ s ∧ fBit f (q * 2 ^ k_r) t = true := by
  rw [selOutTargets_eq_map, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [List.mem_filter] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    refine ⟨?_, ?_⟩
    · simp only [QromLayout.val_outWire, QromLayout.dirtyStart_eq_outStart_add]
      omega
    · simp only [QromLayout.val_outWire, Nat.add_sub_cancel_left]
      exact ⟨ht.2.1.1, ht.2.1.2, ht.2.2⟩
  · rintro ⟨⟨h1, h2⟩, hlo, hhi, hbit⟩
    refine ⟨⟨w.val - QromLayout.outStart N k_r, by
      rw [QromLayout.dirtyStart_eq_outStart_add] at h2; omega⟩, ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨List.mem_finRange _, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hlo, hhi⟩, hbit⟩
    · apply Fin.ext
      simp only [QromLayout.val_outWire]
      omega

/-- Membership characterization for differential dirty-register targets. -/
theorem mem_selDirtyTargets_iff (hasCtrl : Bool)
    (prevMask nextMask : ℕ → ℕ → Bool) (hμ : 0 < μ)
    (w : Fin (QromLayout.width N b μ k_r hasCtrl)) :
    w ∈ selDirtyTargets N b μ k_r hasCtrl prevMask nextMask ↔
      ∃ _ : QromLayout.dirtyStart N b k_r ≤ w.val ∧ w.val < QromLayout.ancStart N b μ k_r,
        let off := w.val - QromLayout.dirtyStart N b k_r
        (prevMask (off / μ + 1) (off % μ) ^^ nextMask (off / μ + 1) (off % μ)) = true := by
  rw [selDirtyTargets_eq_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨l', _, hw⟩
    rw [List.mem_filterMap] at hw
    obtain ⟨j, _, hw⟩ := hw
    split_ifs at hw with hbit
    simp only [Option.some.injEq] at hw
    subst hw
    have hlt : l'.val * μ + j.val < dirtyAncillaCount μ k_r := by
      rw [dirtyAncillaCount_eq_mul]
      have h1 : l'.val + 1 ≤ 2 ^ k_r - 1 := l'.isLt
      have h2 : l'.val * μ + μ = (l'.val + 1) * μ := by ring
      have h3 : (l'.val + 1) * μ ≤ (2 ^ k_r - 1) * μ := Nat.mul_le_mul_right μ h1
      rw [mul_comm μ (2 ^ k_r - 1)]
      have := j.isLt
      omega
    refine ⟨?_, ?_⟩
    · simp only [QromLayout.val_dirtyWire, QromLayout.ancStart_eq_dirtyStart_add]
      have : l'.val + 1 - 1 = l'.val := Nat.add_sub_cancel _ _
      rw [this]
      omega
    · simp only [QromLayout.val_dirtyWire]
      have hoff : QromLayout.dirtyStart N b k_r + (l'.val + 1 - 1) * μ + j.val -
          QromLayout.dirtyStart N b k_r = l'.val * μ + j.val := by
        rw [Nat.add_sub_cancel]; omega
      rw [hoff, Nat.mul_comm l'.val μ, Nat.mul_add_div hμ, Nat.div_eq_of_lt j.isLt, add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      exact hbit
  · rintro ⟨⟨h1, h2⟩, hbit⟩
    set off := w.val - QromLayout.dirtyStart N b k_r
    have hoff_lt : off < dirtyAncillaCount μ k_r := by
      dsimp only [off]
      rw [QromLayout.ancStart_eq_dirtyStart_add] at h2
      omega
    have hdiv_lt : off / μ < 2 ^ k_r - 1 := by
      rw [Nat.div_lt_iff_lt_mul hμ]
      rw [dirtyAncillaCount_eq_mul, mul_comm] at hoff_lt
      exact hoff_lt
    refine ⟨⟨off / μ, hdiv_lt⟩, List.mem_finRange _, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨⟨off % μ, Nat.mod_lt off hμ⟩, List.mem_finRange _, ?_⟩
    simp only [hbit, ↓reduceIte, Option.some.injEq]
    apply Fin.ext
    simp only [QromLayout.val_dirtyWire]
    have hdm := Nat.div_add_mod off μ
    have : off / μ + 1 - 1 = off / μ := Nat.add_sub_cancel _ _
    rw [this, mul_comm (off / μ) μ]
    omega

private theorem nodup_selOutTargets (f : Fin N → (Fin b → Bool)) (hasCtrl : Bool) (s q : ℕ) :
    (selOutTargets f μ k_r hasCtrl s q).Nodup := by
  rw [selOutTargets_eq_map]
  refine List.Nodup.map (fun t₁ t₂ heq ↦ ?_) ((List.nodup_finRange b).filter _)
  have hval := congrArg Fin.val heq
  simp only [QromLayout.val_outWire] at hval
  exact Fin.ext (by omega)

/-- Duplicate-freeness of differential dirty-register targets. -/
theorem nodup_selDirtyTargets (hasCtrl : Bool)
    (prevMask nextMask : ℕ → ℕ → Bool) (hμ : 0 < μ) :
    (selDirtyTargets N b μ k_r hasCtrl prevMask nextMask).Nodup := by
  rw [selDirtyTargets_eq_flatMap, List.nodup_flatMap]
  refine ⟨fun l' _ ↦ ?_, ?_⟩
  · refine List.Nodup.filterMap (fun j₁ j₂ w h1 h2 ↦ ?_) (List.nodup_finRange μ)
    simp only [Option.mem_def] at h1 h2
    split_ifs at h1 h2
    simp only [Option.some.injEq] at h1 h2
    have hval := congrArg Fin.val (h1.trans h2.symm)
    simp only [QromLayout.val_dirtyWire] at hval
    exact Fin.ext (by omega)
  · refine (List.nodup_finRange (2 ^ k_r - 1)).imp_of_mem fun {l₁ l₂} _ _ hne w hw₁ hw₂ ↦ ?_
    rw [List.mem_filterMap] at hw₁ hw₂
    obtain ⟨j₁, _, hw₁⟩ := hw₁
    obtain ⟨j₂, _, hw₂⟩ := hw₂
    split_ifs at hw₁ hw₂
    simp only [Option.some.injEq] at hw₁ hw₂
    have hval := congrArg Fin.val (hw₁.trans hw₂.symm)
    simp only [QromLayout.val_dirtyWire, Nat.add_sub_cancel] at hval
    have h1 : l₁.val * μ + j₁.val = l₂.val * μ + j₂.val := by omega
    have hdiv : (l₁.val * μ + j₁.val) / μ = (l₂.val * μ + j₂.val) / μ := congrArg (· / μ) h1
    rw [Nat.mul_comm l₁.val μ, Nat.mul_comm l₂.val μ, Nat.mul_add_div hμ, Nat.mul_add_div hμ,
      Nat.div_eq_of_lt j₁.isLt, Nat.div_eq_of_lt j₂.isLt, add_zero, add_zero] at hdiv
    exact hne (Fin.ext hdiv)

/-- Realization of `runSel` for any disjoint, duplicate-free CNOT target family. -/
theorem realizesOn_runSel_targets (hasCtrl : Bool) (hN : 2 ^ k_r < N)
    (targets : ℕ → List (Fin (QromLayout.width N b μ k_r hasCtrl)))
    (hnd : ∀ q, (targets q).Nodup)
    (hdisj : ∀ q, ∀ t ∈ targets q, t ∉ QromLayout.selReserved N b μ k_r hasCtrl) :
    RealizesOn (runSel N b μ k_r hasCtrl fun q w ↦ cnotList w (targets q))
      (fun x ↦ (∀ a ∈ QromLayout.cleanAncs N b μ k_r hasCtrl, x a = false) ∧
        (effCtrl N b μ k_r hasCtrl x = true →
          natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl) < numBlocks N k_r))
      (fun _ ↦ 1)
      (fun x i ↦
        if effCtrl N b μ k_r hasCtrl x = true ∧
            i ∈ targets (natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl))
        then !x i else x i) := by
  have hQ2 : 2 ≤ numBlocks N k_r := two_le_numBlocks hN
  have hQpow : numBlocks N k_r ≤ 2 ^ quotientBits N k_r := numBlocks_le_two_pow_quotientBits N k_r
  set R := QromLayout.selReserved N b μ k_r hasCtrl
  have hSpec : UnaryBodySpec R (fun q w ↦ cnotList w (targets q)) (fun _ ↦ True)
      (fun _ _ ↦ 1) (fun q x i ↦ if i ∈ targets q then !x i else x i) 0 (numBlocks N k_r) := {
    inv_congr := fun _ _ _ _ ↦ trivial
    phase_congr := fun _ _ _ _ _ _ ↦ rfl
    act_mem := fun q _ _ x _ i hi ↦ by
      have hni : i ∉ targets q := fun h ↦ hdisj q i h hi
      simp [hni]
    act_congr := fun q _ _ x y hxy i hi ↦ by
      by_cases ht : i ∈ targets q <;> simp [ht, hxy i hi]
    act_inv := fun _ _ _ _ _ ↦ trivial
    realizes := fun q _ _ w hw ↦ by
      have hnw : w ∉ targets q := fun h ↦ hdisj q w h hw
      refine (realizesOn_cnotList w (targets q) hnw (hnd q) (fun _ ↦ True)).congr
        (fun _ _ ↦ by simp) (fun x _ ↦ ?_)
      funext i
      cases hxw : x w <;> by_cases hit : i ∈ targets q <;> simp [hit]
  }
  cases hasCtrl
  · rw [runSel_false]
    have hanc : Nat.clog 2 (numBlocks N k_r) - 1 ≤
        (QromLayout.cleanAncs N b μ k_r false).length := by
      rw [QromLayout.length_cleanAncs, ← quotientBits_eq_clog]
      have := quotientBits_le_cleanAncillaCount N k_r; omega
    have hR : ∀ u ∈ QromLayout.qAddr N b μ k_r false ++ QromLayout.cleanAncs N b μ k_r false,
        u ∈ R := by
      intro u hu
      rw [List.mem_append] at hu
      rw [QromLayout.mem_selReserved_iff]
      rcases hu with hq | ha
      · exact Or.inl (QromLayout.mem_qAddr_val hq)
      · exact Or.inr (QromLayout.mem_cleanAncs_val ha).1
    have hrun := realizesOn_uncontrolledUnaryIter 0 (numBlocks N k_r)
      (QromLayout.qAddr N b μ k_r false) (QromLayout.cleanAncs N b μ k_r false)
      (fun q w ↦ cnotList w (targets q)) (fun _ ↦ True) (fun _ _ ↦ 1)
      (fun q x i ↦ if i ∈ targets q then !x i else x i) (by simpa using hSpec) hQ2
      (by simpa using hQpow) hanc (QromLayout.nodup_qAddr_cleanAncs N b μ k_r false) hR
    refine (hrun.mono fun x hx ↦ ⟨trivial, hx.1, hx.2 rfl⟩).congr (fun _ _ ↦ rfl) (fun x _ ↦ ?_)
    funext i
    simp [effCtrl]
  · rw [runSel_true]
    have hanc : Nat.clog 2 (numBlocks N k_r) ≤ (QromLayout.cleanAncs N b μ k_r true).length := by
      rw [QromLayout.length_cleanAncs, ← quotientBits_eq_clog]
      exact quotientBits_le_cleanAncillaCount N k_r
    have hR : ∀ u ∈ QromLayout.ctrlWire N b μ k_r :: QromLayout.qAddr N b μ k_r true ++
        QromLayout.cleanAncs N b μ k_r true, u ∈ R := by
      intro u hu
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hu
      rw [QromLayout.mem_selReserved_iff]
      rcases hu with rfl | hq | ha
      · exact Or.inr (by simp [QromLayout.val_ctrlWire, QromLayout.baseWidth_eq_ancStart_add])
      · exact Or.inl (QromLayout.mem_qAddr_val hq)
      · exact Or.inr (QromLayout.mem_cleanAncs_val ha).1
    have hrun := realizesOn_controlledUnaryIter 0 (numBlocks N k_r)
      (QromLayout.ctrlWire N b μ k_r) (QromLayout.qAddr N b μ k_r true)
      (QromLayout.cleanAncs N b μ k_r true) (fun q w ↦ cnotList w (targets q))
      (fun _ ↦ True) (fun _ _ ↦ 1) (fun q x i ↦ if i ∈ targets q then !x i else x i)
      (by simpa using hSpec) (by omega) (by simpa using hQpow) hanc
      (QromLayout.nodup_ctrl_qAddr_cleanAncs N b μ k_r) hR
    refine (hrun.mono fun x hx ↦ ⟨trivial, hx.1, hx.2⟩).congr (fun x _ ↦ by simp) (fun x _ ↦ ?_)
    funext i
    simp only [effCtrl, zero_add]
    by_cases hctrl : x (QromLayout.ctrlWire N b μ k_r) = true <;> simp [hctrl]

/-- Realization of a single `copyStep` stage over `r ∈ {1, ..., 2 ^ k_r - 1}`. -/
theorem realizesOn_copyStep (hasCtrl : Bool) (hkr : 1 ≤ k_r) (s : ℕ) :
    RealizesOn (copyStep N b μ k_r hasCtrl s)
      (fun x ↦ ∀ a ∈ (QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1), x a = false)
      (fun _ ↦ 1)
      (fun x w ↦
        let r := natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl)
        if hr : 1 ≤ r ∧ r < 2 ^ k_r then
          if QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r then
            let t := w.val - QromLayout.outStart N k_r
            if ht : s * μ ≤ t ∧ t < s * μ + packetLen b μ s then
              x w ^^ x (QromLayout.dirtyWire N b μ k_r hasCtrl r hr.1 hr.2 (t - s * μ) (by
                have := packetLen_le_left b μ s; omega))
            else x w
          else x w
        else x w) := by
  set R := QromLayout.copyReserved N b μ k_r hasCtrl
  have hanc : (QromLayout.rAddr N b μ k_r hasCtrl).length - 1 ≤
      ((QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1)).length := by
    simp only [QromLayout.length_rAddr, List.length_take, QromLayout.length_cleanAncs]
    have := le_cleanAncillaCount N k_r; omega
  have hR : ∀ u ∈ QromLayout.rAddr N b μ k_r hasCtrl ++
      (QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1), u ∈ R := by
    intro u hu
    rw [List.mem_append] at hu
    rw [QromLayout.mem_copyReserved_iff]
    rcases hu with hr | ha
    · exact Or.inl (QromLayout.mem_rAddr_val hr)
    · exact Or.inr (QromLayout.mem_cleanAncs_take_val ha)
  let act : ℕ → (Fin (QromLayout.width N b μ k_r hasCtrl) → Bool) →
      (Fin (QromLayout.width N b μ k_r hasCtrl) → Bool) := fun r x w ↦
    if hr : 1 ≤ r ∧ r < 2 ^ k_r then
      if QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r then
        let t := w.val - QromLayout.outStart N k_r
        if ht : s * μ ≤ t ∧ t < s * μ + packetLen b μ s then
          x w ^^ x (QromLayout.dirtyWire N b μ k_r hasCtrl r hr.1 hr.2 (t - s * μ) (by
            have := packetLen_le_left b μ s; omega))
        else x w
      else x w
    else x w
  have hSpec : UnaryBodySpec R (copyBody N b μ k_r hasCtrl s) (fun _ ↦ True)
      (fun _ _ ↦ 1) act 1 (2 ^ (QromLayout.rAddr N b μ k_r hasCtrl).length) := {
    inv_congr := fun _ _ _ _ ↦ trivial
    phase_congr := fun _ _ _ _ _ _ ↦ rfl
    act_mem := fun r _ _ x _ i hi ↦ by
      simp only [act]
      split_ifs with hr h1 ht
      · exfalso
        have hval : i = QromLayout.outWire N b μ k_r hasCtrl
            ⟨i.val - QromLayout.outStart N k_r, by
              rw [QromLayout.dirtyStart_eq_outStart_add] at h1; omega⟩ := by
          apply Fin.ext; simp only [QromLayout.val_outWire]; omega
        exact (copyReserved_disjoint_out_dirty hi).1 _ hval
      all_goals rfl
    act_congr := fun r _ _ x y hxy i hi ↦ by
      simp only [act]
      split_ifs with hr h1 ht
      · have hd_notR : QromLayout.dirtyWire N b μ k_r hasCtrl r hr.1 hr.2
            (i.val - QromLayout.outStart N k_r - s * μ)
            (by have := packetLen_le_left b μ s; omega) ∉ R := fun h ↦
          (copyReserved_disjoint_out_dirty h).2 r hr.1 hr.2 _ _ rfl
        rw [hxy i hi, hxy _ hd_notR]
      all_goals exact hxy i hi
    act_inv := fun _ _ _ _ _ ↦ trivial
    realizes := fun r hr1 hr2 w hw ↦ by
      simp only [QromLayout.length_rAddr] at hr2
      rw [copyBody_eq_toffoliList]
      have hvalid : ∀ p ∈ copyPairs N b μ k_r hasCtrl s r, w ≠ p.1 ∧ w ≠ p.2 ∧ p.1 ≠ p.2 := by
        intro p hp
        simp only [copyPairs_of_mem _ _ _ _ _ _ _ hr1 hr2, List.mem_map] at hp
        obtain ⟨j, _, rfl⟩ := hp
        obtain ⟨hwo, hwd⟩ := copyReserved_disjoint_out_dirty hw
        refine ⟨hwd r hr1 hr2 j.val (by have := j.isLt; have := packetLen_le_left b μ s; omega),
          hwo _, fun heq ↦ ?_⟩
        have hval := congrArg Fin.val heq
        simp only [QromLayout.val_dirtyWire, QromLayout.val_outWire,
          QromLayout.dirtyStart_eq_outStart_add] at hval
        have hjlt := j.isLt
        have := packetLen_le_sub b μ s
        omega
      have hnd : ((copyPairs N b μ k_r hasCtrl s r).map Prod.snd).Nodup := by
        simp only [copyPairs_of_mem _ _ _ _ _ _ _ hr1 hr2, List.map_map]
        refine List.Nodup.map (fun j₁ j₂ heq ↦ ?_) (List.nodup_finRange _)
        have hval := congrArg Fin.val heq
        simp only [Function.comp_apply, QromLayout.val_outWire] at hval
        exact Fin.ext (by omega)
      have hdisj : ∀ p ∈ copyPairs N b μ k_r hasCtrl s r,
          ∀ q ∈ copyPairs N b μ k_r hasCtrl s r, p.2 ≠ q.1 := by
        intro p hp q hq heq
        simp only [copyPairs_of_mem _ _ _ _ _ _ _ hr1 hr2, List.mem_map] at hp hq
        obtain ⟨j₁, _, rfl⟩ := hp
        obtain ⟨j₂, _, rfl⟩ := hq
        have hval := congrArg Fin.val heq
        simp only [QromLayout.val_outWire, QromLayout.val_dirtyWire,
          QromLayout.dirtyStart_eq_outStart_add] at hval
        have hj1 := j₁.isLt
        have := packetLen_le_sub b μ s
        omega
      refine (realizesOn_toffoliList w _ hvalid hnd hdisj (fun _ ↦ True)).congr
        (fun _ _ ↦ by simp) (fun x _ ↦ ?_)
      funext i
      by_cases hxw : x w = true
      · simp only [hxw, ite_true, Bool.true_and, act, hr1, hr2, and_self, ↓reduceDIte]
        by_cases h1 : QromLayout.outStart N k_r ≤ i.val ∧ i.val < QromLayout.dirtyStart N b k_r
        · simp only [h1, and_self, ↓reduceIte]
          by_cases ht : s * μ ≤ i.val - QromLayout.outStart N k_r ∧
              i.val - QromLayout.outStart N k_r < s * μ + packetLen b μ s
          · simp only [ht, and_self, ↓reduceDIte]
            set jv := i.val - QromLayout.outStart N k_r - s * μ
            have hjv : jv < packetLen b μ s := by omega
            have hfind : (copyPairs N b μ k_r hasCtrl s r).find? (fun p ↦ decide (p.2 = i)) =
                some (QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 jv (by
                  have := packetLen_le_left b μ s; omega), i) := by
              have hmem : (QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 jv (by
                  have := packetLen_le_left b μ s; omega), i) ∈
                  copyPairs N b μ k_r hasCtrl s r := by
                simp only [copyPairs_of_mem _ _ _ _ _ _ _ hr1 hr2, List.mem_map]
                refine ⟨⟨jv, hjv⟩, List.mem_finRange _, Prod.ext rfl ?_⟩
                apply Fin.ext
                simp only [QromLayout.val_outWire]
                omega
              cases hf : (copyPairs N b μ k_r hasCtrl s r).find? (fun p ↦ decide (p.2 = i)) with
              | none =>
                rw [List.find?_eq_none] at hf
                exact absurd (decide_eq_true rfl) (hf _ hmem)
              | some q =>
                have hq_mem := List.mem_of_find?_eq_some hf
                have hq2 : q.2 = i := by
                  have hdec := List.find?_some hf
                  exact of_decide_eq_true hdec
                simp only [copyPairs_of_mem _ _ _ _ _ _ _ hr1 hr2, List.mem_map] at hq_mem
                obtain ⟨j', _, rfl⟩ := hq_mem
                have hval := congrArg Fin.val hq2
                simp only [QromLayout.val_outWire] at hval
                have hjeq : j'.val = jv := by omega
                congr 1
                refine Prod.ext ?_ hq2
                apply Fin.ext
                simp only [QromLayout.val_dirtyWire, hjeq]
            rw [hfind]
          · simp only [ht, ↓reduceDIte]
            have hnone : (copyPairs N b μ k_r hasCtrl s r).find? (fun p ↦ decide (p.2 = i)) =
                none := by
              rw [List.find?_eq_none]
              intro p hp hdec
              simp only [copyPairs_of_mem _ _ _ _ _ _ _ hr1 hr2, List.mem_map] at hp
              obtain ⟨j, _, rfl⟩ := hp
              have hval := congrArg Fin.val (of_decide_eq_true hdec)
              simp only [QromLayout.val_outWire] at hval
              have := j.isLt
              omega
            rw [hnone]
        · simp only [h1, ↓reduceIte]
          have hnone : (copyPairs N b μ k_r hasCtrl s r).find? (fun p ↦ decide (p.2 = i)) =
              none := by
            rw [List.find?_eq_none]
            intro p hp hdec
            simp only [copyPairs_of_mem _ _ _ _ _ _ _ hr1 hr2, List.mem_map] at hp
            obtain ⟨j, _, rfl⟩ := hp
            have hval := congrArg Fin.val (of_decide_eq_true hdec)
            simp only [QromLayout.val_outWire] at hval
            rw [QromLayout.dirtyStart_eq_outStart_add] at h1
            have hj := j.isLt; have := packetLen_le_sub b μ s
            omega
          rw [hnone]
      · have hxf : x w = false := by cases h : x w <;> simp [h] at hxw ⊢
        simp only [hxf, Bool.false_eq_true, ite_false, Bool.false_and, Bool.xor_false]
        cases (copyPairs N b μ k_r hasCtrl s r).find? (fun p ↦ decide (p.2 = i)) <;> rfl
  }
  have hrun := realizesOn_uncontrolledUnaryIterPos (QromLayout.rAddr N b μ k_r hasCtrl)
    ((QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1))
    (copyBody N b μ k_r hasCtrl s) (fun _ ↦ True) (fun _ _ ↦ 1) act
    hSpec (by simp [hkr]) hanc (QromLayout.nodup_rAddr_copyAncs N b μ k_r hasCtrl) hR
  refine (hrun.mono fun x hx ↦ ⟨trivial, hx⟩).congr (fun x _ ↦ by simp) (fun x _ ↦ ?_)
  funext w
  have hrlt : natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) < 2 ^ k_r := by
    simpa using natOfMSB_lt x (QromLayout.rAddr N b μ k_r hasCtrl)
  by_cases hpos : 0 < natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl)
  · have hr1 : 1 ≤ natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) := by omega
    simp [hpos, act, hrlt, hr1]
  · have hr0 : ¬ (1 ≤ natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) ∧
        natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) < 2 ^ k_r) := by omega
    simp [hpos, hr0]

/-- Correctness of the `⌈b / μ⌉` loading-and-copying phases prior to `\textsc{Restore}`
(Appendix A–B, Eqs. (A2)–(A6) and (B1) of `arXiv:2605.20334`): each output bit `t < b` holds the
periodically masked value `(if en then f(x)_t else false) ^^ (if r > 0 then φ_{r, t % μ} else
false)` and each dirty qubit `(l, j)` holds `φ_{l, j} ^^ (if en then loadedMask ⌈b/μ⌉ q l j else
false)`. -/
theorem realizesOn_loadPhases (f : Fin N → (Fin b → Bool)) (hasCtrl : Bool)
    (hμ : 0 < μ) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    RealizesOn (loadPhasesCircuit f μ k_r hasCtrl)
      (ValidQromInput N b μ k_r hasCtrl) (fun _ ↦ 1)
      (stateAfterPhase f μ k_r hasCtrl (ceilDiv b μ)) := by
  have haux : ∀ m ≤ ceilDiv b μ,
      RealizesOn ((List.range m).flatMap fun s ↦
          runSel N b μ k_r hasCtrl (selBody f μ k_r hasCtrl s) ++
          copyStep N b μ k_r hasCtrl s)
        (ValidQromInput N b μ k_r hasCtrl) (fun _ ↦ 1)
        (stateAfterPhase f μ k_r hasCtrl m) := by
    intro m hm
    induction m with
    | zero =>
      refine (realizesOn_nil (ValidQromInput N b μ k_r hasCtrl)).congr (fun _ _ ↦ rfl)
        (fun x _ ↦ ?_)
      funext w
      simp [stateAfterPhase, loadedMask_zero]
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hPrev := ih (by omega)
      have hSelTargets : ∀ q, (selOutTargets f μ k_r hasCtrl m q ++
          selDirtyTargets N b μ k_r hasCtrl (loadedMask f μ k_r m q)
            (loadedMask f μ k_r (m + 1) q)).Nodup := by
        intro q
        rw [List.nodup_append]
        refine ⟨nodup_selOutTargets f hasCtrl m q, nodup_selDirtyTargets hasCtrl _ _ hμ,
          fun u hu v hv heq ↦ ?_⟩
        obtain ⟨⟨h1, h2⟩, _⟩ := (mem_selOutTargets_iff f hasCtrl m q u).mp hu
        obtain ⟨⟨h3, _⟩, _⟩ := (mem_selDirtyTargets_iff hasCtrl _ _ hμ v).mp hv
        have hval := congrArg Fin.val heq
        omega
      have hSelDisj : ∀ q, ∀ t ∈ selOutTargets f μ k_r hasCtrl m q ++
          selDirtyTargets N b μ k_r hasCtrl (loadedMask f μ k_r m q)
            (loadedMask f μ k_r (m + 1) q), t ∉ QromLayout.selReserved N b μ k_r hasCtrl := by
        intro q t ht hR
        rw [QromLayout.mem_selReserved_iff] at hR
        rw [List.mem_append] at ht
        rcases ht with ho | hd
        · obtain ⟨⟨h1, h2⟩, _⟩ := (mem_selOutTargets_iff f hasCtrl m q t).mp ho
          rw [QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits] at h1
          rw [QromLayout.ancStart_eq_dirtyStart_add] at hR
          omega
        · obtain ⟨⟨h1, h2⟩, _⟩ := (mem_selDirtyTargets_iff hasCtrl _ _ hμ t).mp hd
          rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
            QromLayout.rStart_eq_quotientBits] at h1
          omega
      have hSel := realizesOn_runSel_targets hasCtrl hN _ hSelTargets hSelDisj
      have hCopy := realizesOn_copyStep (N := N) (b := b) (μ := μ) (k_r := k_r) hasCtrl hkr m
      have hPresAddr : ∀ x,
          natOfMSB (stateAfterPhase f μ k_r hasCtrl m x) (QromLayout.qAddr N b μ k_r hasCtrl) =
            natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl) ∧
          natOfMSB (stateAfterPhase f μ k_r hasCtrl m x) (QromLayout.rAddr N b μ k_r hasCtrl) =
            natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) ∧
          effCtrl N b μ k_r hasCtrl (stateAfterPhase f μ k_r hasCtrl m x) =
            effCtrl N b μ k_r hasCtrl x := by
        intro x
        refine ⟨natOfMSB_congr fun u hu ↦ ?_, natOfMSB_congr fun u hu ↦ ?_, ?_⟩
        · have h1 := QromLayout.mem_qAddr_val hu
          exact stateAfterPhase_eq_self_of_not_out_not_dirty f hasCtrl m x u
            (by rw [QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits]; omega)
            (by rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
              QromLayout.rStart_eq_quotientBits]; omega)
        · have h1 := QromLayout.mem_rAddr_val hu
          exact stateAfterPhase_eq_self_of_not_out_not_dirty f hasCtrl m x u
            (by omega) (by rw [QromLayout.dirtyStart_eq_outStart_add]; omega)
        · cases hasCtrl
          · rfl
          · simp only [effCtrl]
            exact stateAfterPhase_eq_self_of_not_out_not_dirty f true m x _
              (by simp only [QromLayout.val_ctrlWire, QromLayout.baseWidth_eq_ancStart_add,
                    QromLayout.ancStart_eq_dirtyStart_add]; omega)
              (by simp only [QromLayout.val_ctrlWire, QromLayout.baseWidth_eq_ancStart_add]; omega)
      have h12 := hPrev.append hSel (fun x hx ↦ by
        obtain ⟨hq_eq, _, hen_eq⟩ := hPresAddr x
        refine ⟨fun a ha ↦ ?_, fun _ ↦ ?_⟩
        · have h1 := QromLayout.mem_cleanAncs_val ha
          rw [stateAfterPhase_eq_self_of_not_out_not_dirty f hasCtrl m x a
            (by rw [QromLayout.ancStart_eq_dirtyStart_add] at h1; omega) (by omega)]
          rw [QromLayout.cleanAncs_eq_ofFn, List.mem_ofFn] at ha
          obtain ⟨i, rfl⟩ := ha
          exact hx.2.2 i
        · rw [hq_eq]
          have hfull := hx.1
          rw [QromLayout.fullAddr_eq_append, natOfMSB_append, QromLayout.length_rAddr] at hfull
          have hdiv : natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl) =
              (natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl) * 2 ^ k_r +
                natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl)) / 2 ^ k_r := by
            have hrlt : natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) < 2 ^ k_r := by
              simpa using natOfMSB_lt x (QromLayout.rAddr N b μ k_r hasCtrl)
            rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrlt, add_zero]
          rw [hdiv]
          exact div_lt_numBlocks hfull)
      have h123 := h12.append hCopy (fun x hx a ha ↦ by
        have h1 := QromLayout.mem_cleanAncs_take_val ha
        have ha_mem : a ∈ QromLayout.cleanAncs N b μ k_r hasCtrl := List.mem_of_mem_take ha
        have h1' := QromLayout.mem_cleanAncs_val ha_mem
        simp only [Function.comp_apply]
        have hnotT : ∀ q', a ∉ selOutTargets f μ k_r hasCtrl m q' ++
            selDirtyTargets N b μ k_r hasCtrl (loadedMask f μ k_r m q')
              (loadedMask f μ k_r (m + 1) q') := fun q' h ↦
          hSelDisj q' a h ((QromLayout.mem_selReserved_iff ..).mpr (Or.inr h1.1))
        simp only [hnotT, and_false, ite_false]
        rw [stateAfterPhase_eq_self_of_not_out_not_dirty f hasCtrl m x a
          (by rw [QromLayout.ancStart_eq_dirtyStart_add] at h1'; omega) (by omega)]
        rw [QromLayout.cleanAncs_eq_ofFn, List.mem_ofFn] at ha_mem
        obtain ⟨i, rfl⟩ := ha_mem
        exact hx.2.2 i)
      rw [← List.append_assoc]
      refine h123.congr (fun _ _ ↦ by simp) (fun x hx ↦ ?_)
      obtain ⟨hq_eq, hr_eq, hen_eq⟩ := hPresAddr x
      set q := natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl)
      set r := natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl)
      set en := effCtrl N b μ k_r hasCtrl x
      set y₁ := stateAfterPhase f μ k_r hasCtrl m x
      set y₂ : Fin (QromLayout.width N b μ k_r hasCtrl) → Bool := fun i ↦
        if effCtrl N b μ k_r hasCtrl y₁ = true ∧
            i ∈ selOutTargets f μ k_r hasCtrl m
                (natOfMSB y₁ (QromLayout.qAddr N b μ k_r hasCtrl)) ++
              selDirtyTargets N b μ k_r hasCtrl
                (loadedMask f μ k_r m (natOfMSB y₁ (QromLayout.qAddr N b μ k_r hasCtrl)))
                (loadedMask f μ k_r (m + 1) (natOfMSB y₁ (QromLayout.qAddr N b μ k_r hasCtrl)))
        then !y₁ i else y₁ i
      have hr2 : natOfMSB y₂ (QromLayout.rAddr N b μ k_r hasCtrl) = r := by
        rw [← hr_eq]
        refine natOfMSB_congr fun u hu ↦ ?_
        have hru := QromLayout.mem_rAddr_val hu
        have hnotT : ∀ q' pM nM, u ∉ selOutTargets f μ k_r hasCtrl m q' ++
            selDirtyTargets N b μ k_r hasCtrl pM nM := by
          intro q' pM nM ht
          rw [List.mem_append] at ht
          rcases ht with ho | hd
          · obtain ⟨⟨h1, _⟩, _⟩ := (mem_selOutTargets_iff f hasCtrl m q' u).mp ho; omega
          · obtain ⟨⟨h1, _⟩, _⟩ := (mem_selDirtyTargets_iff hasCtrl pM nM hμ u).mp hd
            rw [QromLayout.dirtyStart_eq_outStart_add] at h1
            omega
        simp only [y₂, hnotT, and_false, ite_false]
      funext w
      change (let r' := natOfMSB y₂ (QromLayout.rAddr N b μ k_r hasCtrl)
        if hr : 1 ≤ r' ∧ r' < 2 ^ k_r then
          if QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r then
            let t := w.val - QromLayout.outStart N k_r
            if ht : m * μ ≤ t ∧ t < m * μ + packetLen b μ m then
              y₂ w ^^ y₂ (QromLayout.dirtyWire N b μ k_r hasCtrl r' hr.1 hr.2 (t - m * μ) (by
                have := packetLen_le_left b μ m; omega))
            else y₂ w
          else y₂ w
        else y₂ w) = stateAfterPhase f μ k_r hasCtrl (m + 1) x w
      simp only [hr2]
      by_cases hOut : QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r
      · set t := w.val - QromLayout.outStart N k_r
        have ht_lt : t < b := by
          dsimp only [t]
          rw [QromLayout.dirtyStart_eq_outStart_add] at hOut
          omega
        have hxw_false : x w = false := by
          have hw_eq : w = QromLayout.outWire N b μ k_r hasCtrl ⟨t, ht_lt⟩ := by
            apply Fin.ext; simp only [QromLayout.val_outWire]; omega
          rw [hw_eq]; exact hx.2.1 ⟨t, ht_lt⟩
        have hnotDirty : ∀ pM nM, w ∉ selDirtyTargets N b μ k_r hasCtrl pM nM := by
          intro pM nM hd
          obtain ⟨⟨h1, _⟩, _⟩ := (mem_selDirtyTargets_iff hasCtrl pM nM hμ w).mp hd
          omega
        have hmul_succ : (m + 1) * μ = m * μ + μ := by ring
        by_cases ht_prev : t < m * μ
        · have ht_not_cur : ¬ (m * μ ≤ t ∧ t < m * μ + packetLen b μ m) := by omega
          have hnotOut : w ∉ selOutTargets f μ k_r hasCtrl m q := by
            intro ho
            obtain ⟨_, hlo, _⟩ := (mem_selOutTargets_iff f hasCtrl m q w).mp ho
            omega
          have hy2w : y₂ w = y₁ w := by
            simp [y₂, hq_eq, hen_eq, hnotOut, hnotDirty]
          have ht_succ : t < (m + 1) * μ := by omega
          have ht_not_cur' : ¬ (m * μ ≤ w.val - QromLayout.outStart N k_r ∧
              w.val - QromLayout.outStart N k_r < m * μ + packetLen b μ m) := ht_not_cur
          simp only [hOut, and_self, ↓reduceIte, ht_not_cur', ↓reduceDIte, dite_eq_ite, ite_self,
            hy2w, y₁, stateAfterPhase,
            show w.val - QromLayout.outStart N k_r < m * μ from ht_prev,
            show w.val - QromLayout.outStart N k_r < (m + 1) * μ from ht_succ]
        · by_cases ht_cur : t < (m + 1) * μ
          · have hpack : t < m * μ + packetLen b μ m := by
              rw [packetLen_eq_min]; omega
            have hcur : m * μ ≤ t ∧ t < m * μ + packetLen b μ m := ⟨by omega, hpack⟩
            have hy1w : y₁ w = false := by
              simp [y₁, stateAfterPhase, hOut,
                show ¬ (w.val - QromLayout.outStart N k_r < m * μ) from ht_prev, hxw_false]
            have hy2w : y₂ w = (if en = true then fBit f (q * 2 ^ k_r) t else false) := by
              simp only [y₂, hq_eq, hen_eq, List.mem_append, hnotDirty, or_false,
                mem_selOutTargets_iff, hOut,
                show m * μ ≤ w.val - QromLayout.outStart N k_r from hcur.1,
                show w.val - QromLayout.outStart N k_r < m * μ + packetLen b μ m from hcur.2,
                hy1w]
              cases hen : en <;> cases hf : fBit f (q * 2 ^ k_r) t <;> simp
            by_cases hr : 1 ≤ r ∧ r < 2 ^ k_r
            · simp only [hr, and_self, ↓reduceDIte, hOut, ↓reduceIte,
                show m * μ ≤ w.val - QromLayout.outStart N k_r ∧
                  w.val - QromLayout.outStart N k_r < m * μ + packetLen b μ m from hcur,
                hy2w, stateAfterPhase,
                show w.val - QromLayout.outStart N k_r < (m + 1) * μ from ht_cur]
              set j := t - m * μ
              have hj_lt : j < μ := by omega
              have hj_pack : j < packetLen b μ m := by omega
              have hmod : t % μ = j := by
                have ht_eq : t = μ * m + j := by rw [mul_comm]; omega
                rw [ht_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
              set dw := QromLayout.dirtyWire N b μ k_r hasCtrl r hr.1 hr.2 j hj_lt
              have hdw_range : QromLayout.dirtyStart N b k_r ≤ dw.val ∧
                  dw.val < QromLayout.ancStart N b μ k_r := by
                have hlt : (r - 1) * μ + j < dirtyAncillaCount μ k_r := by
                  rw [dirtyAncillaCount_eq_mul]
                  have h1 : r - 1 + 1 ≤ 2 ^ k_r - 1 := by omega
                  have h2 : (r - 1) * μ + μ = (r - 1 + 1) * μ := by ring
                  have h3 : (r - 1 + 1) * μ ≤ (2 ^ k_r - 1) * μ := Nat.mul_le_mul_right μ h1
                  rw [mul_comm μ (2 ^ k_r - 1)]; omega
                simp only [dw, QromLayout.val_dirtyWire, QromLayout.ancStart_eq_dirtyStart_add]
                omega
              have hdw_off : dw.val - QromLayout.dirtyStart N b k_r = (r - 1) * μ + j := by
                simp only [dw, QromLayout.val_dirtyWire]; omega
              have hdw_div : (dw.val - QromLayout.dirtyStart N b k_r) / μ + 1 = r := by
                rw [hdw_off, Nat.mul_comm (r - 1) μ, Nat.mul_add_div hμ, Nat.div_eq_of_lt hj_lt]
                omega
              have hdw_mod : (dw.val - QromLayout.dirtyStart N b k_r) % μ = j := by
                rw [hdw_off, Nat.mul_comm (r - 1) μ, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
              have hdw_notOut : dw ∉ selOutTargets f μ k_r hasCtrl m q := by
                intro ho
                obtain ⟨⟨_, h2⟩, _⟩ := (mem_selOutTargets_iff f hasCtrl m q dw).mp ho
                omega
              have hy1_dw : y₁ dw =
                  (x dw ^^ (if en = true then loadedMask f μ k_r m q r j else false)) := by
                have hnotO : ¬ (QromLayout.outStart N k_r ≤ dw.val ∧
                    dw.val < QromLayout.dirtyStart N b k_r) := by omega
                simp [y₁, stateAfterPhase, hnotO, hdw_range, hμ, hdw_div, hdw_mod, q, en]
              have hy2_dw : y₂ dw =
                  (x dw ^^ (if en = true then cBit f k_r q r t else false)) := by
                simp only [y₂, hq_eq, hen_eq, List.mem_append, hdw_notOut, false_or,
                  mem_selDirtyTargets_iff hasCtrl _ _ hμ, hdw_range, hdw_div, hdw_mod, hy1_dw]
                have hnext : loadedMask f μ k_r (m + 1) q r j = cBit f k_r q r t := by
                  simp only [loadedMask_succ, hj_pack, ↓reduceIte]
                  congr 1; omega
                rw [hnext]
                cases hen : en <;> cases hm1 : loadedMask f μ k_r m q r j <;>
                  cases hc1 : cBit f k_r q r t <;> cases hxd : x dw <;> simp
              rw [hy2_dw]
              have hr' : 1 ≤ natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) ∧
                  natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) < 2 ^ k_r := hr
              have hj_mod_lt : (w.val - QromLayout.outStart N k_r) % μ < μ := Nat.mod_lt t hμ
              simp only [hr', and_self, hj_mod_lt, ↓reduceDIte]
              have hdw_eq : QromLayout.dirtyWire N b μ k_r hasCtrl
                  (natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl)) hr'.1 hr'.2
                  ((w.val - QromLayout.outStart N k_r) % μ) hj_mod_lt = dw := by
                apply Fin.ext; simp [dw, QromLayout.val_dirtyWire, r, ← hmod, t]
              rw [hdw_eq]
              cases hen : en
              · simp [en, hen]
              · simp only [en, hen, ite_true, cBit_eq_xor, q, r, t]
                cases fBit f (natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl) * 2 ^ k_r)
                    (w.val - QromLayout.outStart N k_r) <;>
                  cases fBit f (natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl) * 2 ^ k_r +
                    natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl))
                    (w.val - QromLayout.outStart N k_r) <;>
                  cases x dw <;> rfl
            · have hr0 : r = 0 := by
                have hrlt : r < 2 ^ k_r := by
                  simpa [r] using natOfMSB_lt x (QromLayout.rAddr N b μ k_r hasCtrl)
                omega
              simp only [hr, ↓reduceDIte, hy2w, stateAfterPhase, hOut, and_self, ↓reduceIte,
                show w.val - QromLayout.outStart N k_r < (m + 1) * μ from ht_cur]
              simp only [show natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) = 0 from hr0,
                show ¬ (1 ≤ 0 ∧ 0 < 2 ^ k_r) by omega, ↓reduceDIte, Bool.xor_false, add_zero,
                q, en, t]
          · have ht_not_cur : ¬ (m * μ ≤ t ∧ t < m * μ + packetLen b μ m) := by
              have := packetLen_le_left b μ m; omega
            have hnotOut : w ∉ selOutTargets f μ k_r hasCtrl m q := by
              intro ho
              obtain ⟨_, _, hhi, _⟩ := (mem_selOutTargets_iff f hasCtrl m q w).mp ho
              have := packetLen_le_left b μ m; omega
            have hy2w : y₂ w = y₁ w := by
              simp [y₂, hq_eq, hen_eq, hnotOut, hnotDirty]
            have ht_not_cur' : ¬ (m * μ ≤ w.val - QromLayout.outStart N k_r ∧
                w.val - QromLayout.outStart N k_r < m * μ + packetLen b μ m) := ht_not_cur
            simp only [hOut, and_self, ↓reduceIte, ht_not_cur', ↓reduceDIte, dite_eq_ite, ite_self,
              hy2w, y₁, stateAfterPhase,
              show ¬ (w.val - QromLayout.outStart N k_r < m * μ) from ht_prev,
              show ¬ (w.val - QromLayout.outStart N k_r < (m + 1) * μ) from ht_cur]
      · simp only [hOut, ite_false, dite_eq_ite, ite_self]
        have hnotOut : w ∉ selOutTargets f μ k_r hasCtrl m q := by
          intro ho
          obtain ⟨h1, _⟩ := (mem_selOutTargets_iff f hasCtrl m q w).mp ho
          exact hOut h1
        by_cases hDirty : QromLayout.dirtyStart N b k_r ≤ w.val ∧
            w.val < QromLayout.ancStart N b μ k_r
        · set off := w.val - QromLayout.dirtyStart N b k_r
          dsimp only [y₂]
          rw [hq_eq, hen_eq]
          simp only [List.mem_append, hnotOut, false_or,
            mem_selDirtyTargets_iff hasCtrl _ _ hμ, hDirty,
            y₁, stateAfterPhase, hOut, ↓reduceIte, hμ]
          cases hen : en <;> cases hm1 : loadedMask f μ k_r m q (off / μ + 1) (off % μ) <;>
            cases hm2 : loadedMask f μ k_r (m + 1) q (off / μ + 1) (off % μ) <;>
            cases hxw : x w <;> simp [en, hen]
        · have hnotDirty : ∀ pM nM, w ∉ selDirtyTargets N b μ k_r hasCtrl pM nM := by
            intro pM nM hd
            obtain ⟨h1, _⟩ := (mem_selDirtyTargets_iff hasCtrl pM nM hμ w).mp hd
            exact hDirty h1
          dsimp only [y₂]
          rw [hq_eq, hen_eq]
          simp [y₁, stateAfterPhase, hnotOut, hnotDirty, hOut, hDirty]
  exact haux (ceilDiv b μ) (le_refl _)

private theorem realizesOn_restoreCopy (hasCtrl : Bool) (hμ : 0 < μ) (hkr : 1 ≤ k_r) :
    RealizesOn (restoreCopy N b μ k_r hasCtrl hkr)
      (fun x ↦ ∀ a ∈ QromLayout.cleanAncs N b μ k_r hasCtrl, x a = false)
      (fun _ ↦ 1)
      (fun x w ↦
        let r := natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl)
        if hr : 1 ≤ r ∧ r < 2 ^ k_r then
          if QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r then
            let t := w.val - QromLayout.outStart N k_r
            x w ^^ x (QromLayout.dirtyWire N b μ k_r hasCtrl r hr.1 hr.2 (t % μ) (Nat.mod_lt t hμ))
          else x w
        else x w) := by
  set R := QromLayout.copyReserved N b μ k_r hasCtrl
  set tmp := restoreTmpWire N b μ k_r hasCtrl hkr
  have hanc : (QromLayout.rAddr N b μ k_r hasCtrl).length - 1 ≤
      ((QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1)).length := by
    simp only [QromLayout.length_rAddr, List.length_take, QromLayout.length_cleanAncs]
    have := le_cleanAncillaCount N k_r; omega
  have hR : ∀ u ∈ QromLayout.rAddr N b μ k_r hasCtrl ++
      (QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1), u ∈ R := by
    intro u hu
    rw [List.mem_append] at hu
    rw [QromLayout.mem_copyReserved_iff]
    rcases hu with hr | ha
    · exact Or.inl (QromLayout.mem_rAddr_val hr)
    · exact Or.inr (QromLayout.mem_cleanAncs_take_val ha)
  have htmp_notR : tmp ∉ R := by
    intro h
    rw [QromLayout.mem_copyReserved_iff] at h
    simp only [tmp, val_restoreTmpWire, QromLayout.ancStart_eq_dirtyStart_add,
      QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add] at h
    omega
  let act : ℕ → (Fin (QromLayout.width N b μ k_r hasCtrl) → Bool) →
      (Fin (QromLayout.width N b μ k_r hasCtrl) → Bool) := fun r x w ↦
    if hr : 1 ≤ r ∧ r < 2 ^ k_r then
      if QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r then
        let t := w.val - QromLayout.outStart N k_r
        x w ^^ x (QromLayout.dirtyWire N b μ k_r hasCtrl r hr.1 hr.2 (t % μ) (Nat.mod_lt t hμ))
      else x w
    else x w
  have hSpec : UnaryBodySpec R (restoreCopyBody N b μ k_r hasCtrl hkr)
      (fun x ↦ x tmp = false) (fun _ _ ↦ 1) act 1
      (2 ^ (QromLayout.rAddr N b μ k_r hasCtrl).length) := {
    inv_congr := fun x y hxy hx ↦ by rw [← hxy tmp htmp_notR]; exact hx
    phase_congr := fun _ _ _ _ _ _ ↦ rfl
    act_mem := fun r _ _ x _ i hi ↦ by
      simp only [act]
      split_ifs with hr h1
      · exfalso
        have hval : i = QromLayout.outWire N b μ k_r hasCtrl
            ⟨i.val - QromLayout.outStart N k_r, by
              rw [QromLayout.dirtyStart_eq_outStart_add] at h1; omega⟩ := by
          apply Fin.ext; simp only [QromLayout.val_outWire]; omega
        exact (copyReserved_disjoint_out_dirty hi).1 _ hval
      all_goals rfl
    act_congr := fun r _ _ x y hxy i hi ↦ by
      simp only [act]
      split_ifs with hr h1
      · have hd_notR : QromLayout.dirtyWire N b μ k_r hasCtrl r hr.1 hr.2
            ((i.val - QromLayout.outStart N k_r) % μ) (Nat.mod_lt _ hμ) ∉ R := fun h ↦
          (copyReserved_disjoint_out_dirty h).2 r hr.1 hr.2 _ _ rfl
        rw [hxy i hi, hxy _ hd_notR]
      all_goals exact hxy i hi
    act_inv := fun r _ _ x hx ↦ by
      simp only [act]
      split_ifs with hr h1
      · exfalso
        simp only [tmp, val_restoreTmpWire, QromLayout.ancStart_eq_dirtyStart_add] at h1
        omega
      all_goals exact hx
    realizes := fun r hr1 hr2 w hw ↦ by
      simp only [QromLayout.length_rAddr] at hr2
      rw [restoreCopyBody_of_mem _ _ _ _ _ _ _ hr1 hr2]
      have hloop : ∀ m ≤ min μ b,
          RealizesOn ((List.range m).flatMap fun j ↦
              if hj : j < μ then
                let d := QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 j hj
                if h : w ≠ d ∧ w ≠ tmp ∧ d ≠ tmp then
                  tempAndFanout w d tmp (restoreTargets N b μ k_r hasCtrl j) h.1 h.2.1 h.2.2
                else []
              else [])
            (fun x ↦ x tmp = false) (fun _ ↦ 1)
            (fun x i ↦
              if QromLayout.outStart N k_r ≤ i.val ∧ i.val < QromLayout.dirtyStart N b k_r then
                let t := i.val - QromLayout.outStart N k_r
                if t % μ < m then
                  x i ^^ (x w &&
                    x (QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 (t % μ) (Nat.mod_lt t hμ)))
                else x i
              else x i) := by
        intro m hm
        induction m with
        | zero =>
          refine (realizesOn_nil (fun x ↦ x tmp = false)).congr (fun _ _ ↦ rfl) (fun x _ ↦ ?_)
          funext i; simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          have hj : m < μ := by omega
          simp only [hj, ↓reduceDIte]
          set d := QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 m hj
          have hwd : w ≠ d := (copyReserved_disjoint_out_dirty hw).2 r hr1 hr2 m hj
          have hwt : w ≠ tmp := fun h ↦ htmp_notR (h ▸ hw)
          have hdt : d ≠ tmp := by
            intro heq
            have hval := congrArg Fin.val heq
            simp only [d, QromLayout.val_dirtyWire, tmp, val_restoreTmpWire,
              QromLayout.ancStart_eq_dirtyStart_add] at hval
            have hlt : (r - 1) * μ + m < dirtyAncillaCount μ k_r := by
              rw [dirtyAncillaCount_eq_mul]
              have h1 : r - 1 + 1 ≤ 2 ^ k_r - 1 := by omega
              have h2 : (r - 1) * μ + μ = (r - 1 + 1) * μ := by ring
              have h3 : (r - 1 + 1) * μ ≤ (2 ^ k_r - 1) * μ := Nat.mul_le_mul_right μ h1
              rw [mul_comm μ (2 ^ k_r - 1)]; omega
            omega
          have hite : (if h : w ≠ d ∧ w ≠ tmp ∧ d ≠ tmp then
                tempAndFanout w d tmp (restoreTargets N b μ k_r hasCtrl m) h.1 h.2.1 h.2.2
              else []) =
              tempAndFanout w d tmp (restoreTargets N b μ k_r hasCtrl m) hwd hwt hdt := by
            split_ifs with h
            · rfl
            · exact absurd ⟨hwd, hwt, hdt⟩ h
          rw [hite]
          have hPrev := ih (by omega)
          have hnd_t : (restoreTargets N b μ k_r hasCtrl m).Nodup := by
            rw [restoreTargets_eq_map]
            refine List.Nodup.map (fun t₁ t₂ heq ↦ ?_) ((List.nodup_finRange b).filter _)
            have hval := congrArg Fin.val heq
            simp only [QromLayout.val_outWire] at hval
            exact Fin.ext (by omega)
          have hnot_w : w ∉ restoreTargets N b μ k_r hasCtrl m := by
            rw [restoreTargets_eq_map, List.mem_map]
            rintro ⟨t, _, heq⟩
            exact (copyReserved_disjoint_out_dirty hw).1 t heq.symm
          have hnot_d : d ∉ restoreTargets N b μ k_r hasCtrl m := by
            rw [restoreTargets_eq_map, List.mem_map]
            rintro ⟨t, _, heq⟩
            have hval := congrArg Fin.val heq
            simp only [d, QromLayout.val_outWire, QromLayout.val_dirtyWire,
              QromLayout.dirtyStart_eq_outStart_add] at hval
            omega
          have hnot_tmp : tmp ∉ restoreTargets N b μ k_r hasCtrl m := by
            rw [restoreTargets_eq_map, List.mem_map]
            rintro ⟨t, _, heq⟩
            have hval := congrArg Fin.val heq
            simp only [tmp, val_restoreTmpWire, QromLayout.val_outWire,
              QromLayout.ancStart_eq_dirtyStart_add, QromLayout.dirtyStart_eq_outStart_add] at hval
            omega
          have hStep := realizesOn_tempAndFanout w d tmp (restoreTargets N b μ k_r hasCtrl m)
            hwd hwt hdt hnot_w hnot_d hnot_tmp hnd_t
          have h12 := hPrev.append hStep (fun x hx ↦ by
            have hnotO : ¬ (QromLayout.outStart N k_r ≤ tmp.val ∧
                tmp.val < QromLayout.dirtyStart N b k_r) := by
              simp only [tmp, val_restoreTmpWire, QromLayout.ancStart_eq_dirtyStart_add]
              omega
            simp [hnotO, hx])
          refine h12.congr (fun _ _ ↦ by simp) (fun x _ ↦ ?_)
          funext i
          have hw_notO : ¬ (QromLayout.outStart N k_r ≤ w.val ∧
              w.val < QromLayout.dirtyStart N b k_r) := by
            intro hO
            have hw_eq : w = QromLayout.outWire N b μ k_r hasCtrl
                ⟨w.val - QromLayout.outStart N k_r, by
                  rw [QromLayout.dirtyStart_eq_outStart_add] at hO; omega⟩ := by
              apply Fin.ext; simp only [QromLayout.val_outWire]; omega
            exact (copyReserved_disjoint_out_dirty hw).1 _ hw_eq
          have hd_notO : ¬ (QromLayout.outStart N k_r ≤ d.val ∧
              d.val < QromLayout.dirtyStart N b k_r) := by
            simp only [d, QromLayout.val_dirtyWire]
            omega
          have hmem_t : i ∈ restoreTargets N b μ k_r hasCtrl m ↔
              (QromLayout.outStart N k_r ≤ i.val ∧ i.val < QromLayout.dirtyStart N b k_r) ∧
                (i.val - QromLayout.outStart N k_r) % μ = m := by
            rw [restoreTargets_eq_map, List.mem_map]
            constructor
            · rintro ⟨t, ht, rfl⟩
              rw [List.mem_filter] at ht
              simp only [decide_eq_true_eq] at ht
              refine ⟨?_, ?_⟩
              · simp only [QromLayout.val_outWire, QromLayout.dirtyStart_eq_outStart_add]; omega
              · simp only [QromLayout.val_outWire, Nat.add_sub_cancel_left]; exact ht.2
            · rintro ⟨⟨h1, h2⟩, hmod⟩
              refine ⟨⟨i.val - QromLayout.outStart N k_r, by
                rw [QromLayout.dirtyStart_eq_outStart_add] at h2; omega⟩, ?_, ?_⟩
              · rw [List.mem_filter]
                exact ⟨List.mem_finRange _, decide_eq_true hmod⟩
              · apply Fin.ext; simp only [QromLayout.val_outWire]; omega
          simp only [Function.comp_apply, hw_notO, hd_notO, ↓reduceIte, hmem_t]
          by_cases hO : QromLayout.outStart N k_r ≤ i.val ∧ i.val < QromLayout.dirtyStart N b k_r
          · simp only [hO, and_self, true_and, ↓reduceIte]
            by_cases hlt : (i.val - QromLayout.outStart N k_r) % μ < m
            · have hne : (i.val - QromLayout.outStart N k_r) % μ ≠ m := by omega
              have hlt' : (i.val - QromLayout.outStart N k_r) % μ < m + 1 := by omega
              simp [hlt, hne, hlt']
            · by_cases heq : (i.val - QromLayout.outStart N k_r) % μ = m
              · have hdw_eq : d = QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2
                    ((i.val - QromLayout.outStart N k_r) % μ) (Nat.mod_lt _ hμ) := by
                  apply Fin.ext; simp [d, QromLayout.val_dirtyWire, heq]
                simp [heq, hdw_eq]
              · have hnot' : ¬ (i.val - QromLayout.outStart N k_r) % μ < m + 1 := by omega
                simp [hlt, heq, hnot']
          · simp [hO]
      have heq_list :
          ((List.finRange (min μ b)).flatMap fun j ↦
              let d := QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 j.val (by
                have := j.isLt; omega)
              if h : w ≠ d ∧ w ≠ tmp ∧ d ≠ tmp then
                tempAndFanout w d tmp (restoreTargets N b μ k_r hasCtrl j.val) h.1 h.2.1 h.2.2
              else []) =
          ((List.range (min μ b)).flatMap fun j ↦
              if hj : j < μ then
                let d := QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 j hj
                if h : w ≠ d ∧ w ≠ tmp ∧ d ≠ tmp then
                  tempAndFanout w d tmp (restoreTargets N b μ k_r hasCtrl j) h.1 h.2.1 h.2.2
                else []
              else []) := by
        have hgen : ∀ (k : ℕ) (hk : k ≤ μ),
            ((List.finRange k).flatMap fun j ↦
                let d := QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 j.val (by
                  have := j.isLt; omega)
                if h : w ≠ d ∧ w ≠ tmp ∧ d ≠ tmp then
                  tempAndFanout w d tmp (restoreTargets N b μ k_r hasCtrl j.val) h.1 h.2.1 h.2.2
                else []) =
            ((List.range k).flatMap fun j ↦
                if hj : j < μ then
                  let d := QromLayout.dirtyWire N b μ k_r hasCtrl r hr1 hr2 j hj
                  if h : w ≠ d ∧ w ≠ tmp ∧ d ≠ tmp then
                    tempAndFanout w d tmp (restoreTargets N b μ k_r hasCtrl j) h.1 h.2.1 h.2.2
                  else []
                else []) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
              List.flatMap_singleton, List.range_succ, List.flatMap_append, List.flatMap_singleton]
            congr 1
            · exact ih (by omega)
            · have hkμ : k < μ := by omega
              simp [hkμ]
        exact hgen (min μ b) (Nat.min_le_left μ b)
      rw [heq_list]
      refine (hloop (min μ b) (le_refl _)).congr (fun _ _ ↦ by simp) (fun x _ ↦ ?_)
      funext i
      by_cases hxw : x w = true
      · simp only [hxw, ite_true, Bool.true_and, act, hr1, hr2, and_self, ↓reduceDIte]
        by_cases hO : QromLayout.outStart N k_r ≤ i.val ∧ i.val < QromLayout.dirtyStart N b k_r
        · have ht_lt : i.val - QromLayout.outStart N k_r < b := by
            rw [QromLayout.dirtyStart_eq_outStart_add] at hO; omega
          have hmod_lt : (i.val - QromLayout.outStart N k_r) % μ < min μ b :=
            lt_min (Nat.mod_lt _ hμ) (lt_of_le_of_lt (Nat.mod_le _ μ) ht_lt)
          simp [hO, hmod_lt]
        · simp [hO]
      · have hxf : x w = false := by cases h : x w <;> simp [h] at hxw ⊢
        simp [hxf]
  }
  have hrun := realizesOn_uncontrolledUnaryIterPos (QromLayout.rAddr N b μ k_r hasCtrl)
    ((QromLayout.cleanAncs N b μ k_r hasCtrl).take (k_r - 1))
    (restoreCopyBody N b μ k_r hasCtrl hkr) (fun x ↦ x tmp = false) (fun _ _ ↦ 1) act
    hSpec (by simp [hkr]) hanc (QromLayout.nodup_rAddr_copyAncs N b μ k_r hasCtrl) hR
  refine (hrun.mono fun x hx ↦ ⟨?_, fun a ha ↦ hx a (List.mem_of_mem_take ha)⟩).congr
    (fun x _ ↦ by simp) (fun x _ ↦ ?_)
  · exact hx tmp (by
      rw [QromLayout.cleanAncs_eq_ofFn, List.mem_ofFn]
      exact ⟨⟨k_r - 1, by have := le_cleanAncillaCount N k_r; omega⟩,
        (restoreTmpWire_eq_ancWire ..).symm⟩)
  · funext w
    have hrlt : natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) < 2 ^ k_r := by
      simpa using natOfMSB_lt x (QromLayout.rAddr N b μ k_r hasCtrl)
    by_cases hpos : 0 < natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl)
    · simp [hpos, act, hrlt, Nat.succ_le_of_lt hpos]
    · have hr0 : ¬ (1 ≤ natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) ∧
          natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) < 2 ^ k_r) := by omega
      simp [hpos, hr0]

/-- Correctness of the full sequential bit-packet QROM circuit on all valid basis states
(uncontrolled when `hasCtrl = false`, singly controlled when `hasCtrl = true`). -/
theorem realizesOn_bitPacketQromCircuit (f : Fin N → (Fin b → Bool)) (hasCtrl : Bool)
    (hμ : 0 < μ) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    RealizesOn (bitPacketQromCircuit f μ k_r hasCtrl hkr)
      (ValidQromInput N b μ k_r hasCtrl) (fun _ ↦ 1)
      (qromTargetState f μ k_r hasCtrl) := by
  rw [bitPacketQromCircuit_eq_append, restoreCircuit_eq_append]
  have hLoad := realizesOn_loadPhases f hasCtrl hμ hkr hN
  have hUnloadDisj : ∀ q, ∀ t ∈ selDirtyTargets N b μ k_r hasCtrl
      (loadedMask f μ k_r (ceilDiv b μ) q) (fun _ _ ↦ false),
      t ∉ QromLayout.selReserved N b μ k_r hasCtrl := by
    intro q t ht hR
    obtain ⟨⟨h1, h2⟩, _⟩ := (mem_selDirtyTargets_iff hasCtrl _ _ hμ t).mp ht
    rw [QromLayout.mem_selReserved_iff] at hR
    rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
      QromLayout.rStart_eq_quotientBits] at h1
    omega
  have hUnload := realizesOn_runSel_targets hasCtrl hN
    (fun q ↦ selDirtyTargets N b μ k_r hasCtrl
      (loadedMask f μ k_r (ceilDiv b μ) q) (fun _ _ ↦ false))
    (fun q ↦ nodup_selDirtyTargets hasCtrl _ _ hμ) hUnloadDisj
  have hRestCopy := realizesOn_restoreCopy (N := N) (b := b) (μ := μ) (k_r := k_r) hasCtrl hμ hkr
  have hPresAddr : ∀ x,
      natOfMSB (stateAfterPhase f μ k_r hasCtrl (ceilDiv b μ) x)
        (QromLayout.qAddr N b μ k_r hasCtrl) =
        natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl) ∧
      natOfMSB (stateAfterPhase f μ k_r hasCtrl (ceilDiv b μ) x)
        (QromLayout.rAddr N b μ k_r hasCtrl) =
        natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) ∧
      effCtrl N b μ k_r hasCtrl (stateAfterPhase f μ k_r hasCtrl (ceilDiv b μ) x) =
        effCtrl N b μ k_r hasCtrl x := by
    intro x
    refine ⟨natOfMSB_congr fun u hu ↦ ?_, natOfMSB_congr fun u hu ↦ ?_, ?_⟩
    · have h1 := QromLayout.mem_qAddr_val hu
      exact stateAfterPhase_eq_self_of_not_out_not_dirty f hasCtrl (ceilDiv b μ) x u
        (by rw [QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits]; omega)
        (by rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
          QromLayout.rStart_eq_quotientBits]; omega)
    · have h1 := QromLayout.mem_rAddr_val hu
      exact stateAfterPhase_eq_self_of_not_out_not_dirty f hasCtrl (ceilDiv b μ) x u
        (by omega) (by rw [QromLayout.dirtyStart_eq_outStart_add]; omega)
    · cases hasCtrl
      · rfl
      · simp only [effCtrl]
        exact stateAfterPhase_eq_self_of_not_out_not_dirty f true (ceilDiv b μ) x _
          (by simp only [QromLayout.val_ctrlWire, QromLayout.baseWidth_eq_ancStart_add,
                QromLayout.ancStart_eq_dirtyStart_add]; omega)
          (by simp only [QromLayout.val_ctrlWire, QromLayout.baseWidth_eq_ancStart_add]; omega)
  have h12 := hLoad.append hUnload (fun x hx ↦ by
    obtain ⟨hq_eq, _, _⟩ := hPresAddr x
    refine ⟨fun a ha ↦ ?_, fun _ ↦ ?_⟩
    · have h1 := QromLayout.mem_cleanAncs_val ha
      rw [stateAfterPhase_eq_self_of_not_out_not_dirty f hasCtrl (ceilDiv b μ) x a
        (by rw [QromLayout.ancStart_eq_dirtyStart_add] at h1; omega) (by omega)]
      rw [QromLayout.cleanAncs_eq_ofFn, List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact hx.2.2 i
    · rw [hq_eq]
      have hfull := hx.1
      rw [QromLayout.fullAddr_eq_append, natOfMSB_append, QromLayout.length_rAddr] at hfull
      have hdiv : natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl) =
          (natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl) * 2 ^ k_r +
            natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl)) / 2 ^ k_r := by
        have hrlt : natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) < 2 ^ k_r := by
          simpa using natOfMSB_lt x (QromLayout.rAddr N b μ k_r hasCtrl)
        rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrlt, add_zero]
      rw [hdiv]
      exact div_lt_numBlocks hfull)
  have h123 := h12.append hRestCopy (fun x hx a ha ↦ by
    have h1 := QromLayout.mem_cleanAncs_val ha
    have hnotD : ∀ q', a ∉ selDirtyTargets N b μ k_r hasCtrl
        (loadedMask f μ k_r (ceilDiv b μ) q') (fun _ _ ↦ false) := fun q' h ↦
      hUnloadDisj q' a h ((QromLayout.mem_selReserved_iff ..).mpr (Or.inr h1.1))
    simp only [Function.comp_apply, hnotD, and_false, ite_false]
    rw [stateAfterPhase_eq_self_of_not_out_not_dirty f hasCtrl (ceilDiv b μ) x a
      (by rw [QromLayout.ancStart_eq_dirtyStart_add] at h1; omega) (by omega)]
    rw [QromLayout.cleanAncs_eq_ofFn, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact hx.2.2 i)
  have hAssoc : loadPhasesCircuit f μ k_r hasCtrl ++
      (runSel N b μ k_r hasCtrl (selUnloadBody f μ k_r hasCtrl) ++
        restoreCopy N b μ k_r hasCtrl hkr) =
      loadPhasesCircuit f μ k_r hasCtrl ++
        runSel N b μ k_r hasCtrl (selUnloadBody f μ k_r hasCtrl) ++
        restoreCopy N b μ k_r hasCtrl hkr := (List.append_assoc _ _ _).symm
  rw [hAssoc]
  refine h123.congr (fun _ _ ↦ by simp) (fun x hx ↦ ?_)
  obtain ⟨hq_eq, hr_eq, hen_eq⟩ := hPresAddr x
  set q := natOfMSB x (QromLayout.qAddr N b μ k_r hasCtrl)
  set r := natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl)
  set en := effCtrl N b μ k_r hasCtrl x
  set y₁ := stateAfterPhase f μ k_r hasCtrl (ceilDiv b μ) x
  set y₂ : Fin (QromLayout.width N b μ k_r hasCtrl) → Bool := fun i ↦
    if effCtrl N b μ k_r hasCtrl y₁ = true ∧
        i ∈ selDirtyTargets N b μ k_r hasCtrl
          (loadedMask f μ k_r (ceilDiv b μ) (natOfMSB y₁ (QromLayout.qAddr N b μ k_r hasCtrl)))
          (fun _ _ ↦ false)
    then !y₁ i else y₁ i
  have hr2 : natOfMSB y₂ (QromLayout.rAddr N b μ k_r hasCtrl) = r := by
    rw [← hr_eq]
    refine natOfMSB_congr fun u hu ↦ ?_
    have hru := QromLayout.mem_rAddr_val hu
    have hnotD : ∀ pM nM, u ∉ selDirtyTargets N b μ k_r hasCtrl pM nM := by
      intro pM nM hd
      obtain ⟨⟨h1, _⟩, _⟩ := (mem_selDirtyTargets_iff hasCtrl pM nM hμ u).mp hd
      rw [QromLayout.dirtyStart_eq_outStart_add] at h1
      omega
    simp [y₂, hnotD]
  have hy2_dirty : ∀ w, QromLayout.dirtyStart N b k_r ≤ w.val ∧
      w.val < QromLayout.ancStart N b μ k_r → y₂ w = x w := by
    intro w hD
    dsimp only [y₂]
    rw [hq_eq, hen_eq]
    have hnotO : ¬ (QromLayout.outStart N k_r ≤ w.val ∧
        w.val < QromLayout.dirtyStart N b k_r) := by omega
    simp only [mem_selDirtyTargets_iff hasCtrl _ _ hμ, hD, Bool.xor_false,
      y₁, stateAfterPhase, hnotO, ite_false, ite_true, hμ]
    cases hen : en <;> cases hm : loadedMask f μ k_r (ceilDiv b μ) q
        ((w.val - QromLayout.dirtyStart N b k_r) / μ + 1)
        ((w.val - QromLayout.dirtyStart N b k_r) % μ) <;> cases hxw : x w <;>
      simp [en, hen]
  have hceil_ge : b ≤ ceilDiv b μ * μ := by
    rw [ceilDiv_of_pos hμ]
    have h := Nat.div_add_mod (b + μ - 1) μ
    have hmod := Nat.mod_lt (b + μ - 1) hμ
    rw [mul_comm]; omega
  funext w
  change (let r' := natOfMSB y₂ (QromLayout.rAddr N b μ k_r hasCtrl)
    if hr : 1 ≤ r' ∧ r' < 2 ^ k_r then
      if QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r then
        let t := w.val - QromLayout.outStart N k_r
        y₂ w ^^ y₂ (QromLayout.dirtyWire N b μ k_r hasCtrl r' hr.1 hr.2 (t % μ) (Nat.mod_lt t hμ))
      else y₂ w
    else y₂ w) = qromTargetState f μ k_r hasCtrl x w
  simp only [hr2]
  have haddr : natOfMSB x (QromLayout.fullAddr N b μ k_r hasCtrl) = q * 2 ^ k_r + r := by
    rw [QromLayout.fullAddr_eq_append, natOfMSB_append, QromLayout.length_rAddr]
  by_cases hOut : QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r
  · set t := w.val - QromLayout.outStart N k_r
    have ht_lt : t < b := by
      dsimp only [t]
      rw [QromLayout.dirtyStart_eq_outStart_add] at hOut
      omega
    have ht_ceil : t < ceilDiv b μ * μ := lt_of_lt_of_le ht_lt hceil_ge
    have hxw_false : x w = false := by
      have hw_eq : w = QromLayout.outWire N b μ k_r hasCtrl ⟨t, ht_lt⟩ := by
        apply Fin.ext; simp only [QromLayout.val_outWire]; omega
      rw [hw_eq]; exact hx.2.1 ⟨t, ht_lt⟩
    have hnotD : ∀ pM nM, w ∉ selDirtyTargets N b μ k_r hasCtrl pM nM := by
      intro pM nM hd
      obtain ⟨⟨h1, _⟩, _⟩ := (mem_selDirtyTargets_iff hasCtrl pM nM hμ w).mp hd
      omega
    have hy2w : y₂ w = y₁ w := by simp only [y₂, hnotD, and_false, ite_false]
    by_cases hr : 1 ≤ r ∧ r < 2 ^ k_r
    · set dw := QromLayout.dirtyWire N b μ k_r hasCtrl r hr.1 hr.2 (t % μ) (Nat.mod_lt t hμ)
      have hdw_range : QromLayout.dirtyStart N b k_r ≤ dw.val ∧
          dw.val < QromLayout.ancStart N b μ k_r := by
        have hlt : (r - 1) * μ + t % μ < dirtyAncillaCount μ k_r := by
          rw [dirtyAncillaCount_eq_mul]
          have h1 : r - 1 + 1 ≤ 2 ^ k_r - 1 := by omega
          have h2 : (r - 1) * μ + μ = (r - 1 + 1) * μ := by ring
          have h3 : (r - 1 + 1) * μ ≤ (2 ^ k_r - 1) * μ := Nat.mul_le_mul_right μ h1
          have := Nat.mod_lt t hμ
          rw [mul_comm μ (2 ^ k_r - 1)]; omega
        simp only [dw, QromLayout.val_dirtyWire, QromLayout.ancStart_eq_dirtyStart_add]
        omega
      have hdw_eq := hy2_dirty dw hdw_range
      simp only [hr, and_self, ↓reduceDIte, hOut, ↓reduceIte, hy2w, y₁, stateAfterPhase,
        qromTargetState, haddr, hxw_false, Bool.false_xor]
      simp only [show w.val - QromLayout.outStart N k_r < ceilDiv b μ * μ from ht_ceil,
        ↓reduceIte, show 1 ≤ natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) ∧
          natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) < 2 ^ k_r from hr,
        and_self, show (w.val - QromLayout.outStart N k_r) % μ < μ from Nat.mod_lt t hμ,
        ↓reduceDIte]
      change ((_ ^^ x dw) ^^ y₂ dw) = _
      rw [hdw_eq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have hr0 : r = 0 := by
        have hrlt : r < 2 ^ k_r := by
          simpa [r] using natOfMSB_lt x (QromLayout.rAddr N b μ k_r hasCtrl)
        omega
      simp only [hr, ↓reduceDIte, hy2w, y₁, stateAfterPhase, hOut, and_self, ↓reduceIte,
        qromTargetState, haddr, hxw_false, Bool.false_xor]
      simp only [show w.val - QromLayout.outStart N k_r < ceilDiv b μ * μ from ht_ceil,
        ↓reduceIte, show natOfMSB x (QromLayout.rAddr N b μ k_r hasCtrl) = 0 from hr0,
        show ¬ (1 ≤ 0 ∧ 0 < 2 ^ k_r) by omega, ↓reduceDIte, Bool.xor_false, hr0, add_zero]
      rfl
  · by_cases hDirty : QromLayout.dirtyStart N b k_r ≤ w.val ∧
        w.val < QromLayout.ancStart N b μ k_r
    · simp only [hOut, ite_false, dite_eq_ite, ite_self, hy2_dirty w hDirty, qromTargetState]
    · have hnotD : ∀ pM nM, w ∉ selDirtyTargets N b μ k_r hasCtrl pM nM := by
        intro pM nM hd
        obtain ⟨h1, _⟩ := (mem_selDirtyTargets_iff hasCtrl pM nM hμ w).mp hd
        exact hDirty h1
      simp [y₂, y₁, stateAfterPhase, qromTargetState, hnotD, hOut, hDirty]

/-! ### Theorem 1 (`thm:mu_bit_qrom`, Equation (A1) `eq:non_2_cost`) and Appendix B example -/

/-- **Theorem 1 (`thm:mu_bit_qrom`, `arXiv:2605.20334`, Appendix A, Equation (A1))**:
Given any boolean function `f : Fin N → (Fin b → Bool)`, packet size `μ > 0`, and power-of-two
depth `λ = 2 ^ k_r` satisfying `1 < λ < N`, the circuit `bitPacketQromCircuit f μ k_r false hkr`
performs the coherent QROM table lookup (Equation (1)) on arbitrary superpositions
`∑_{x < N} ψ_x |x⟩|0⟩^b ⊗ |φ_dirty⟩ ⊗ |0⟩_clean`, using:
- at most `(⌈b/μ⌉ + 1)(⌈N/λ⌉ + λ - 3) + (λ - 1)(μ(⌊b/μ⌋ + 1) + b mod μ)` Toffoli gates,
- `μ * (λ - 1)` dirty ancilla qubits (restored identically for every basis state / entangled state),
- `max ⌈log₂(N / λ)⌉ (log₂ λ)` clean ancilla qubits (restored to `|0⟩`), and
- `b` clean output qubits holding `|f(x)⟩`. -/
theorem thm_mu_bit_qrom (f : Fin N → (Fin b → Bool))
    (hμ : 0 < μ) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    let C := bitPacketQromCircuit f μ k_r false hkr
    (toffoliCount C : ℤ) ≤ qromToffoliFormula N b μ (2 ^ k_r) ∧
    QromLayout.width N b μ k_r false =
      Nat.clog 2 N + b + dirtyAncillaCount μ k_r + cleanAncillaCount N k_r ∧
    RealizesOn C (ValidQromInput N b μ k_r false) (fun _ ↦ 1) (qromTargetState f μ k_r false) := by
  refine ⟨toffoliCount_bitPacketQromCircuit_le_formula f false hμ hkr hN, ?_,
    realizesOn_bitPacketQromCircuit f false hμ hkr hN⟩
  rw [QromLayout.width_eq_baseWidth_add, QromLayout.baseWidth_eq_ancStart_add,
    QromLayout.ancStart_eq_dirtyStart_add, QromLayout.dirtyStart_eq_outStart_add,
    QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits,
    ← quotientBits_add_eq_clog hN]
  simp only [Bool.false_eq_true, ite_false, add_zero]

/-- Superposition form of Theorem 1 (Equation (1), `eq:data_load`): for any amplitudes `ψ` over
valid inputs with `|x⟩`, output `|0⟩^b`, arbitrary dirty state `|φ⟩`, and clean ancillas `|0⟩`,
every measurement branch of the bit-packet QROM circuit deterministically outputs the exact
superposition `∑_i ψ_i |x_i⟩|f(x_i)⟩|φ_i⟩|0⟩` scaled by the uniform amplitude `branchScale k`. -/
theorem thm_mu_bit_qrom_superposition (f : Fin N → (Fin b → Bool))
    (hμ : 0 < μ) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N)
    {ι : Type*} (s : Finset ι) (ψ : ι → ℂ)
    (basis : ι → Fin (QromLayout.width N b μ k_r false) → Bool)
    (hvalid : ∀ i ∈ s, ValidQromInput N b μ k_r false (basis i)) :
    let C := bitPacketQromCircuit f μ k_r false hkr
    ∃ k : ℕ, (circuitBranches C).length = 2 ^ k ∧
      ∀ K ∈ circuitBranches C,
        K (∑ i ∈ s, ψ i • ket (basis i)) =
          branchScale k •
            ∑ i ∈ s, ψ i • ket (qromTargetState f μ k_r false (basis i)) := by
  have hR := realizesOn_bitPacketQromCircuit f false hμ hkr hN
  obtain ⟨k, hlen, hsup⟩ := hR.eval_superposition s ψ basis hvalid
  exact ⟨k, hlen, fun K hK ↦ by simpa using hsup K hK⟩

/-- Controlled-`\textsc{Sel}` variant of Theorem 1 (Appendix A, line 308 of `arXiv:2605.20334`):
using controlled unary iteration for `\textsc{Sel}` and uncontrolled unary iteration for
`\textsc{Copy}` and `\textsc{Restore}` achieves **exact equality** with Equation (A1)
(`qromToffoliFormula`) whenever `1 ≤ μ ≤ b` and `1 < 2 ^ k_r < N`. -/
theorem thm_mu_bit_qrom_controlled (f : Fin N → (Fin b → Bool))
    (hμ : 0 < μ) (hμb : μ ≤ b) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    let C := bitPacketQromCircuit f μ k_r true hkr
    (toffoliCount C : ℤ) = qromToffoliFormula N b μ (2 ^ k_r) ∧
    RealizesOn C (ValidQromInput N b μ k_r true) (fun _ ↦ 1) (qromTargetState f μ k_r true) :=
  ⟨toffoliCount_controlled_bitPacketQromCircuit_eq f hμ hμb hkr hN,
    realizesOn_bitPacketQromCircuit f true hμ hkr hN⟩

/-- Appendix B concrete periodic-masking example (`b = 5, μ = 2`, 3 iterations, `main.tex:315-318`):
`loadPhasesCircuit f 2 k_r false` maps any valid input `|x⟩` with `r ≥ 1` to the state whose
output bits `0, 1, 2, 3, 4` hold
`f_{x,0} ⊕ φ_{r,0}, f_{x,1} ⊕ φ_{r,1}, f_{x,2} ⊕ φ_{r,0}, f_{x,3} ⊕ φ_{r,1}, f_{x,4} ⊕ φ_{r,0}`. -/
theorem appendixB_five_bit_periodic_mask (f : Fin N → (Fin 5 → Bool))
    (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    RealizesOn (loadPhasesCircuit f 2 k_r false) (ValidQromInput N 5 2 k_r false) (fun _ ↦ 1)
      (stateAfterPhase f 2 k_r false (ceilDiv 5 2)) ∧
    ∀ (x : Fin (QromLayout.width N 5 2 k_r false) → Bool)
      (hr : 1 ≤ natOfMSB x (QromLayout.rAddr N 5 2 k_r false)),
      let y := stateAfterPhase f 2 k_r false (ceilDiv 5 2) x
      let r := natOfMSB x (QromLayout.rAddr N 5 2 k_r false)
      let addr := natOfMSB x (QromLayout.fullAddr N 5 2 k_r false)
      have hrlt : r < 2 ^ k_r := by
        simpa [r] using natOfMSB_lt x (QromLayout.rAddr N 5 2 k_r false)
      (y (QromLayout.outWire N 5 2 k_r false 0) =
        (fBit f addr 0 ^^ x (QromLayout.dirtyWire N 5 2 k_r false r hr hrlt 0 (by omega)))) ∧
      (y (QromLayout.outWire N 5 2 k_r false 1) =
        (fBit f addr 1 ^^ x (QromLayout.dirtyWire N 5 2 k_r false r hr hrlt 1 (by omega)))) ∧
      (y (QromLayout.outWire N 5 2 k_r false 2) =
        (fBit f addr 2 ^^ x (QromLayout.dirtyWire N 5 2 k_r false r hr hrlt 0 (by omega)))) ∧
      (y (QromLayout.outWire N 5 2 k_r false 3) =
        (fBit f addr 3 ^^ x (QromLayout.dirtyWire N 5 2 k_r false r hr hrlt 1 (by omega)))) ∧
      (y (QromLayout.outWire N 5 2 k_r false 4) =
        (fBit f addr 4 ^^ x (QromLayout.dirtyWire N 5 2 k_r false r hr hrlt 0 (by omega)))) := by
  refine ⟨realizesOn_loadPhases f false (by omega) hkr hN, fun x hr ↦ ?_⟩
  have hceil : ceilDiv 5 2 = 3 := by decide
  have haddr : natOfMSB x (QromLayout.fullAddr N 5 2 k_r false) =
      natOfMSB x (QromLayout.qAddr N 5 2 k_r false) * 2 ^ k_r +
        natOfMSB x (QromLayout.rAddr N 5 2 k_r false) := by
    rw [QromLayout.fullAddr_eq_append, natOfMSB_append, QromLayout.length_rAddr]
  have hrlt : natOfMSB x (QromLayout.rAddr N 5 2 k_r false) < 2 ^ k_r := by
    simpa using natOfMSB_lt x (QromLayout.rAddr N 5 2 k_r false)
  have hbit : ∀ t : Fin 5,
      stateAfterPhase f 2 k_r false (ceilDiv 5 2) x (QromLayout.outWire N 5 2 k_r false t) =
        (fBit f (natOfMSB x (QromLayout.fullAddr N 5 2 k_r false)) t.val ^^
          x (QromLayout.dirtyWire N 5 2 k_r false
            (natOfMSB x (QromLayout.rAddr N 5 2 k_r false)) hr hrlt (t.val % 2)
            (Nat.mod_lt _ (by omega)))) := by
    intro t
    have hO : QromLayout.outStart N k_r ≤ (QromLayout.outWire N 5 2 k_r false t).val ∧
        (QromLayout.outWire N 5 2 k_r false t).val < QromLayout.dirtyStart N 5 k_r := by
      simp only [QromLayout.val_outWire, QromLayout.dirtyStart_eq_outStart_add]; omega
    simp only [stateAfterPhase, hO]
    have hval : (QromLayout.outWire N 5 2 k_r false t).val - QromLayout.outStart N k_r = t.val := by
      simp only [QromLayout.val_outWire, Nat.add_sub_cancel_left]
    have hmod : t.val % 2 < 2 := Nat.mod_lt t.val (by omega)
    simp only [hval, hceil, show t.val < 3 * 2 by omega, ite_true, effCtrl, hr, hrlt, and_self,
      ↓reduceDIte, haddr, hmod]
  refine ⟨hbit 0, hbit 1, hbit 2, hbit 3, hbit 4⟩

end BitPacketCorrectness

end Papers.arxiv_2605_20334
