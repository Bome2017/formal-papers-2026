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

public import Papers.arxiv_2605_20334.SelectCopyPhase

/-!
# Sequential QROMs: Fresh-Output and Cached Constructions (Section II.C)

This module formalizes Section II.C (`main.tex:246-256`) of `arXiv:2605.20334`:
- Uncached `m` sequential `b`-bit QROMs writing into `m` fresh clean output registers
  (Equation (5), `eq:sequential`, `main.tex:255`):
  `(m + 1) * (⌈N / λ⌉ + b * (λ - 1) + λ - 3)` Toffolis using `b * (λ - 1)` dirty ancillas.
- Cached `m` sequential `b`-bit QROMs (Equation (4), `main.tex:251`), caching `|φ_r⟩` once into a
  clean `b`-bit cache register so each of the `m` outputs is immediately clean via `0`-Toffoli CNOT
  fixup: `(m + 1) * ⌈N / λ⌉ + (m + 2) * (b * (λ - 1) + λ - 3)` Toffolis.

## Main definitions

- `Papers.arxiv_2605_20334.packSequential`: packs `m` sequential `b`-bit functions into an
  `(m * b)`-bit lookup table.
- `Papers.arxiv_2605_20334.packWithCache`, `Papers.arxiv_2605_20334.cacheFixupStep`,
  `Papers.arxiv_2605_20334.cachedSequentialQromCircuit`: cached sequential QROM circuit
  (`main.tex:251`).

## Main results

- `Papers.arxiv_2605_20334.sequential_qrom_fresh`: Equation (5) (`eq:sequential`).
- `Papers.arxiv_2605_20334.toffoliCount_cachedSequentialQromCircuit`,
  `Papers.arxiv_2605_20334.cached_sequential_qrom`: exact Toffoli count and correctness of
  cached sequential QROMs (Equation (4), `main.tex:251`).
-/

public section

namespace Papers.arxiv_2605_20334

open Cslib.Quantum

/-! ### Section II.C: Uncached sequential QROMs (Equation (5), `eq:sequential`) -/

/-- Pack `m` sequential `b`-bit boolean functions `fs : Fin m → Fin N → (Fin b → Bool)` into a
single `(m * b)`-bit function so that register `s < m`, bit `j < b` sits at output bit
`s * b + j`. -/
@[expose] def packSequential {N m b : ℕ} (fs : Fin m → Fin N → (Fin b → Bool)) :
    Fin N → (Fin (m * b) → Bool) :=
  fun x t ↦
    if hb : 0 < b then
      fs ⟨t.val / b, (Nat.div_lt_iff_lt_mul hb).mpr t.isLt⟩ x
        ⟨t.val % b, Nat.mod_lt t.val hb⟩
    else false

/-- **Section II.C, Equation (5) (`eq:sequential`, `main.tex:255`)**: Performing `m` sequential
`b`-bit QROMs writing into `m` fresh clean `b`-bit output registers uses `b * (λ - 1)` dirty
ancillas, `max ⌈log₂(N / λ)⌉ (log₂ λ)` clean ancillas, and at most
`(m + 1) * (⌈N / λ⌉ + b * (λ - 1) + λ - 3)` Toffolis (exact equality in controlled-`\textsc{Sel}`
mode for `m ≥ 1`). -/
theorem sequential_qrom_fresh {N m b k_r : ℕ} (fs : Fin m → Fin N → (Fin b → Bool))
    (hasCtrl : Bool) (hm : 1 ≤ m) (hb : 0 < b) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    let C := bitPacketQromCircuit (packSequential fs) b k_r hasCtrl hkr
    (toffoliCount C : ℤ) ≤
      ((m + 1 : ℕ) : ℤ) * ((ceilDiv N (2 ^ k_r) : ℤ) + (b : ℤ) * ((2 ^ k_r : ℕ) - 1) +
        (2 ^ k_r : ℕ) - 3) ∧
    (hasCtrl = true →
      (toffoliCount C : ℤ) =
        ((m + 1 : ℕ) : ℤ) * ((ceilDiv N (2 ^ k_r) : ℤ) + (b : ℤ) * ((2 ^ k_r : ℕ) - 1) +
          (2 ^ k_r : ℕ) - 3)) ∧
    dirtyAncillaCount b k_r = b * (2 ^ k_r - 1) ∧
    RealizesOn C (ValidQromInput N (m * b) b k_r hasCtrl) (fun _ ↦ 1)
      (qromTargetState (packSequential fs) b k_r hasCtrl) := by
  have hceil : ceilDiv (m * b) b = m := by
    rw [ceilDiv_eq_div_of_dvd hb (dvd_mul_left b m), Nat.mul_div_cancel _ hb]
  have hdiv : m * b / b = m := Nat.mul_div_cancel _ hb
  have hmod : m * b % b = 0 := Nat.mul_mod_left m b
  have hform : qromToffoliFormula N (m * b) b (2 ^ k_r) =
      ((m + 1 : ℕ) : ℤ) * ((ceilDiv N (2 ^ k_r) : ℤ) + (b : ℤ) * ((2 ^ k_r : ℕ) - 1) +
        (2 ^ k_r : ℕ) - 3) := by
    rw [qromToffoliFormula_eq_sum, hceil, hdiv, ← Int.natCast_emod, hmod]
    push_cast
    ring
  refine ⟨?_, ?_, rfl, realizesOn_bitPacketQromCircuit _ hasCtrl hb hkr hN⟩
  · rw [← hform]
    exact toffoliCount_bitPacketQromCircuit_le_formula _ hasCtrl hb hkr hN
  · rintro rfl
    rw [← hform]
    have hble : b ≤ m * b := Nat.le_mul_of_pos_left b (by omega)
    exact toffoliCount_controlled_bitPacketQromCircuit_eq _ hb hble hkr hN

/-! ### Section 2.3: Cached sequential QROMs (`main.tex:251`) -/

/-- CNOT fixup from the `b`-bit cache register (output slice `[m * b, (m + 1) * b)`) into output
register `s < m` (output slice `[s * b, (s + 1) * b)`): uses `0` Toffolis. -/
@[expose] def cacheFixupStep (N m b k_r s : ℕ) :
    AdaptiveCircuit (QromLayout.width N ((m + 1) * b) b k_r false) :=
  if hs : s < m then
    (List.finRange b).flatMap fun j ↦
      let cacheW := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨m * b + j.val, by
        have := j.isLt; nlinarith⟩
      let outW := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨s * b + j.val, by
        have := j.isLt; nlinarith⟩
      if hne : cacheW ≠ outW then [AdaptiveOp.cnot cacheW outW hne] else []
  else []

@[simp] private theorem toffoliCount_cacheFixupStep (N m b k_r s : ℕ) :
    toffoliCount (cacheFixupStep N m b k_r s) = 0 := by
  unfold cacheFixupStep
  split_ifs
  · rw [toffoliCount_flatMap]
    simp only [List.sum_eq_zero_iff, List.mem_map]
    rintro _ ⟨j, _, rfl⟩
    split_ifs <;> simp
  · simp

/-- Pack `m` functions `fs` padded with a zero `b`-bit slot at index `m` (used as the clean cache
register in Section 2.3, `main.tex:251`). -/
@[expose] def packWithCache {N m b : ℕ} (fs : Fin m → Fin N → (Fin b → Bool)) :
    Fin N → (Fin ((m + 1) * b) → Bool) :=
  fun x t ↦
    if hlt : t.val < m * b then packSequential fs x ⟨t.val, hlt⟩ else false

/-- Cached `m` sequential QROM circuit (Section 2.3, `main.tex:251`):
1. Caches `|φ_r⟩` once into the clean `b`-bit cache register (`copyStep` at slice `m`),
2. For each `s < m`, runs differential `\textsc{Sel}_s`, `\textsc{Copy}_s`, and `0`-Toffoli CNOT
   fixup from the cache register so output register `s` immediately holds clean `|f_s(x)⟩`,
3. Unloads dirty registers once (`\textsc{Sel}†`),
4. Uncomputes the `b`-bit cache register back to `|0⟩^b` (`copyStep` at slice `m`). -/
@[expose] def cachedSequentialQromCircuit {N m b : ℕ} (fs : Fin m → Fin N → (Fin b → Bool))
    (k_r : ℕ) : AdaptiveCircuit (QromLayout.width N ((m + 1) * b) b k_r false) :=
  copyStep N ((m + 1) * b) b k_r false m ++
  ((List.range m).flatMap fun s ↦
    runSel N ((m + 1) * b) b k_r false (selBody (packWithCache fs) b k_r false s) ++
    copyStep N ((m + 1) * b) b k_r false s ++
    cacheFixupStep N m b k_r s) ++
  runSel N ((m + 1) * b) b k_r false
    (fun q w ↦ cnotList w (selDirtyTargets N ((m + 1) * b) b k_r false
      (loadedMask (packWithCache fs) b k_r m q) (fun _ _ ↦ false))) ++
  copyStep N ((m + 1) * b) b k_r false m

private theorem packetLen_cache_m (m b : ℕ) : packetLen ((m + 1) * b) b m = b := by
  rw [packetLen_eq_min]
  have : (m + 1) * b - m * b = b := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [this, min_self]

private theorem packetLen_cache_s {m b s : ℕ} (hs : s < m) :
    packetLen ((m + 1) * b) b s = b := by
  rw [packetLen_eq_min]
  have h1 : (s + 1) * b ≤ (m + 1) * b := Nat.mul_le_mul_right b (by omega)
  have h2 : s * b + b ≤ (m + 1) * b := by linarith
  exact Nat.min_eq_left (by omega)

/-- Exact Toffoli gate count of `cachedSequentialQromCircuit` and upper bound matching Section 2.3
(`main.tex:251`): `(m + 1) ⌈N / λ⌉ + (m + 2) (b (λ - 1) + λ - 3)`. -/
theorem toffoliCount_cachedSequentialQromCircuit {N m b k_r : ℕ}
    (fs : Fin m → Fin N → (Fin b → Bool))
    (hm : 1 ≤ m) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    toffoliCount (cachedSequentialQromCircuit fs k_r) =
      (m + 1) * (numBlocks N k_r - 2) + (m + 2) * (b * (2 ^ k_r - 1) + (2 ^ k_r - 2)) ∧
    (toffoliCount (cachedSequentialQromCircuit fs k_r) : ℤ) ≤
      ((m + 1 : ℕ) : ℤ) * (ceilDiv N (2 ^ k_r) : ℤ) +
        ((m + 2 : ℕ) : ℤ) * ((b : ℤ) * ((2 ^ k_r : ℕ) - 1) + (2 ^ k_r : ℕ) - 3) := by
  have hcnt : toffoliCount (cachedSequentialQromCircuit fs k_r) =
      (m + 1) * (numBlocks N k_r - 2) + (m + 2) * (b * (2 ^ k_r - 1) + (2 ^ k_r - 2)) := by
    unfold cachedSequentialQromCircuit
    rw [toffoliCount_append, toffoliCount_append, toffoliCount_append, toffoliCount_flatMap,
      toffoliCount_copyStep hkr m, packetLen_cache_m,
      toffoliCount_runSel_zero _ hN (fun q w ↦ toffoliCount_cnotList w _)]
    have hmap : ((List.range m).map fun s ↦
        toffoliCount (runSel N ((m + 1) * b) b k_r false (selBody (packWithCache fs) b k_r false s)
          ++ copyStep N ((m + 1) * b) b k_r false s ++ cacheFixupStep N m b k_r s)) =
        List.replicate m ((numBlocks N k_r - 2) + ((2 ^ k_r - 2) + (2 ^ k_r - 1) * b)) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      rw [toffoliCount_append, toffoliCount_append,
        toffoliCount_runSel_zero (selBody (packWithCache fs) b k_r false i) hN
          (fun q w ↦ by rw [selBody_eq_cnotList]; exact toffoliCount_cnotList w _),
        toffoliCount_copyStep hkr i, toffoliCount_cacheFixupStep,
        packetLen_cache_s (by simpa using hi)]
      simp
    rw [hmap, List.sum_replicate, smul_eq_mul]
    simp only [Bool.false_eq_true, ite_false]
    ring
  refine ⟨hcnt, ?_⟩
  rw [hcnt]
  have hQ2 : 2 ≤ numBlocks N k_r := two_le_numBlocks hN
  have hpow2 : 2 ≤ 2 ^ k_r := Nat.le_self_pow (by omega) 2
  rw [numBlocks_eq_ceilDiv] at hQ2 ⊢
  have hsub1 : ((ceilDiv N (2 ^ k_r) - 2 : ℕ) : ℤ) = (ceilDiv N (2 ^ k_r) : ℤ) - 2 := by omega
  have hsub2 : ((2 ^ k_r - 2 : ℕ) : ℤ) = (2 : ℤ) ^ k_r - 2 := by
    rw [Nat.cast_sub hpow2]; push_cast; rfl
  have hsub3 : ((2 ^ k_r - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k_r - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ k_r)]; push_cast; rfl
  push_cast
  rw [hsub1, hsub2, hsub3]
  have hmZ : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  nlinarith

private theorem realizesOn_cacheFixupStep {N m b k_r s : ℕ} (hs : s < m) :
    RealizesOn (cacheFixupStep N m b k_r s) (fun _ ↦ True) (fun _ ↦ 1)
      (fun x w ↦
        if QromLayout.outStart N k_r ≤ w.val ∧
            w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r
        then
          let t := w.val - QromLayout.outStart N k_r
          if ht : s * b ≤ t ∧ t < (s + 1) * b then
            x w ^^ x (QromLayout.outWire N ((m + 1) * b) b k_r false
              ⟨m * b + (t - s * b), by
                have h1 : (s + 1) * b = s * b + b := by ring
                have h2 : t - s * b < b := by omega
                nlinarith⟩)
          else x w
        else x w) := by
  unfold cacheFixupStep
  simp only [hs, ↓reduceDIte]
  have hsm : (s + 1) * b ≤ m * b := Nat.mul_le_mul_right b (by omega)
  have hsb : (s + 1) * b = s * b + b := by ring
  have hloop : ∀ (len : ℕ) (hlen : len ≤ b),
      RealizesOn ((List.range len).flatMap fun j ↦
          if hj : j < b then
            let cacheW := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨m * b + j, by nlinarith⟩
            let outW := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨s * b + j, by nlinarith⟩
            if hne : cacheW ≠ outW then [AdaptiveOp.cnot cacheW outW hne] else []
          else [])
        (fun _ ↦ True) (fun _ ↦ 1)
        (fun x w ↦
          if QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r
          then
            let t := w.val - QromLayout.outStart N k_r
            if ht : s * b ≤ t ∧ t < s * b + len then
              x w ^^ x (QromLayout.outWire N ((m + 1) * b) b k_r false
                ⟨m * b + (t - s * b), by
                  have h2 : t - s * b < b := by omega
                  nlinarith⟩)
            else x w
          else x w) := by
    intro len hlen
    induction len with
    | zero =>
      refine (realizesOn_nil _).congr (fun _ _ ↦ rfl) (fun x _ ↦ ?_)
      funext w
      simp
    | succ len ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hj : len < b := by omega
      simp only [hj, ↓reduceDIte]
      set cacheW := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨m * b + len, by nlinarith⟩
      set outW := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨s * b + len, by nlinarith⟩
      have hne : cacheW ≠ outW := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [cacheW, outW, QromLayout.val_outWire] at hval
        omega
      have hite : (if hne' : cacheW ≠ outW then [AdaptiveOp.cnot cacheW outW hne'] else []) =
          [.cnot cacheW outW hne] := by
        split_ifs; rfl
      rw [hite]
      have hPrev := ih (by omega)
      have hStep := realizesOn_cnot cacheW outW hne (fun _ ↦ True)
      refine (hPrev.append hStep (fun _ _ ↦ trivial)).congr (fun _ _ ↦ by simp) (fun x _ ↦ ?_)
      funext w
      have hc_not_s : ¬ (s * b ≤ cacheW.val - QromLayout.outStart N k_r ∧
          cacheW.val - QromLayout.outStart N k_r < s * b + len) := by
        simp only [cacheW, QromLayout.val_outWire, Nat.add_sub_cancel_left]; omega
      have ho_not_s : ¬ (s * b ≤ outW.val - QromLayout.outStart N k_r ∧
          outW.val - QromLayout.outStart N k_r < s * b + len) := by
        simp only [outW, QromLayout.val_outWire, Nat.add_sub_cancel_left]; omega
      simp only [Function.comp_apply, Function.update_apply]
      by_cases hwo : w = outW
      · subst hwo
        have hO : QromLayout.outStart N k_r ≤ outW.val ∧
            outW.val < QromLayout.dirtyStart N ((m + 1) * b) k_r := by
          simp only [outW, QromLayout.val_outWire, QromLayout.dirtyStart_eq_outStart_add]
          have hmb : (m + 1) * b = m * b + b := by ring
          omega
        have hSub : outW.val - QromLayout.outStart N k_r = s * b + len := by
          simp only [outW, QromLayout.val_outWire, Nat.add_sub_cancel_left]
        have hIn : s * b ≤ outW.val - QromLayout.outStart N k_r ∧
            outW.val - QromLayout.outStart N k_r < s * b + (len + 1) := by omega
        simp only [↓reduceIte, hO, and_self, ho_not_s, hc_not_s, ↓reduceDIte, ite_self]
        simp only [hIn]
        congr 2
        apply Fin.ext
        simp only [cacheW, QromLayout.val_outWire, hSub, Nat.add_sub_cancel_left]
      · simp only [hwo, ite_false]
        by_cases hO : QromLayout.outStart N k_r ≤ w.val ∧
            w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r
        · simp only [hO, and_self, ↓reduceIte]
          have hne_val : w.val - QromLayout.outStart N k_r ≠ s * b + len := by
            intro heq
            apply hwo
            apply Fin.ext
            simp only [outW, QromLayout.val_outWire]
            omega
          have hiff : (s * b ≤ w.val - QromLayout.outStart N k_r ∧
              w.val - QromLayout.outStart N k_r < s * b + (len + 1)) ↔
              (s * b ≤ w.val - QromLayout.outStart N k_r ∧
                w.val - QromLayout.outStart N k_r < s * b + len) := by omega
          by_cases hIn : s * b ≤ w.val - QromLayout.outStart N k_r ∧
              w.val - QromLayout.outStart N k_r < s * b + len
          · simp only [hIn, hiff.mpr hIn]
          · simp only [hIn, ↓reduceDIte, mt hiff.mp hIn]
        · simp [hO]
  have heq_list :
      ((List.finRange b).flatMap fun j ↦
          let cacheW := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨m * b + j.val, by
            have := j.isLt; nlinarith⟩
          let outW := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨s * b + j.val, by
            have := j.isLt; nlinarith⟩
          if hne : cacheW ≠ outW then [AdaptiveOp.cnot cacheW outW hne] else []) =
      ((List.range b).flatMap fun j ↦
          if hj : j < b then
            let cacheW := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨m * b + j, by nlinarith⟩
            let outW := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨s * b + j, by nlinarith⟩
            if hne : cacheW ≠ outW then [AdaptiveOp.cnot cacheW outW hne] else []
          else []) := by
    have hgen : ∀ (k : ℕ) (hk : k ≤ b),
        ((List.finRange k).flatMap fun j ↦
            let cacheW := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨m * b + j.val, by
              have := j.isLt; nlinarith⟩
            let outW := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨s * b + j.val, by
              have := j.isLt; nlinarith⟩
            if hne : cacheW ≠ outW then [AdaptiveOp.cnot cacheW outW hne] else []) =
        ((List.range k).flatMap fun j ↦
            if hj : j < b then
              let cacheW := QromLayout.outWire N ((m + 1) * b) b k_r false
                ⟨m * b + j, by nlinarith⟩
              let outW := QromLayout.outWire N ((m + 1) * b) b k_r false
                ⟨s * b + j, by nlinarith⟩
              if hne : cacheW ≠ outW then [AdaptiveOp.cnot cacheW outW hne] else []
            else []) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
          List.flatMap_singleton, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        congr 1
        · exact ih (by omega)
        · have hkb : k < b := by omega
          simp [hkb]
    exact hgen b (le_refl b)
  rw [heq_list]
  refine (hloop b (le_refl b)).congr (fun _ _ ↦ rfl) (fun x _ ↦ ?_)
  funext w
  simp only [hsb]

/-- Intermediate register state after `s` iterations of the cached sequential QROM loop. -/
private def cachedSeqState {N m b : ℕ} (fs : Fin m → Fin N → (Fin b → Bool)) (k_r s : ℕ)
    (x : Fin (QromLayout.width N ((m + 1) * b) b k_r false) → Bool) :
    Fin (QromLayout.width N ((m + 1) * b) b k_r false) → Bool :=
  let q := natOfMSB x (QromLayout.qAddr N ((m + 1) * b) b k_r false)
  let r := natOfMSB x (QromLayout.rAddr N ((m + 1) * b) b k_r false)
  fun w ↦
    if h1 : QromLayout.outStart N k_r ≤ w.val ∧
        w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r then
      let t := w.val - QromLayout.outStart N k_r
      if t < s * b then
        fBit (packWithCache fs) (q * 2 ^ k_r + r) t
      else if hmt : m * b ≤ t then
        if hr : 1 ≤ r ∧ r < 2 ^ k_r then
          x (QromLayout.dirtyWire N ((m + 1) * b) b k_r false r hr.1 hr.2 (t - m * b) (by
            have hmb : (m + 1) * b = m * b + b := by ring
            have hlt : t < (m + 1) * b := by
              dsimp only [t]
              rw [QromLayout.dirtyStart_eq_outStart_add] at h1
              omega
            omega))
        else false
      else false
    else if QromLayout.dirtyStart N ((m + 1) * b) k_r ≤ w.val ∧
        w.val < QromLayout.ancStart N ((m + 1) * b) b k_r then
      let off := w.val - QromLayout.dirtyStart N ((m + 1) * b) k_r
      x w ^^ loadedMask (packWithCache fs) b k_r s q (off / b + 1) (off % b)
    else x w

private theorem cachedSeqState_other {N m b k_r s : ℕ} (fs : Fin m → Fin N → (Fin b → Bool))
    (x : Fin (QromLayout.width N ((m + 1) * b) b k_r false) → Bool)
    (w : Fin (QromLayout.width N ((m + 1) * b) b k_r false))
    (hno : ¬ (QromLayout.outStart N k_r ≤ w.val ∧
      w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r))
    (hnd : ¬ (QromLayout.dirtyStart N ((m + 1) * b) k_r ≤ w.val ∧
      w.val < QromLayout.ancStart N ((m + 1) * b) b k_r)) :
    cachedSeqState fs k_r s x w = x w := by
  simp only [cachedSeqState, hno, ↓reduceDIte, hnd, ite_false]

private theorem cachedSeqState_pres_addr {N m b k_r s : ℕ} (fs : Fin m → Fin N → (Fin b → Bool))
    (x : Fin (QromLayout.width N ((m + 1) * b) b k_r false) → Bool) :
    natOfMSB (cachedSeqState fs k_r s x) (QromLayout.qAddr N ((m + 1) * b) b k_r false) =
      natOfMSB x (QromLayout.qAddr N ((m + 1) * b) b k_r false) ∧
    natOfMSB (cachedSeqState fs k_r s x) (QromLayout.rAddr N ((m + 1) * b) b k_r false) =
      natOfMSB x (QromLayout.rAddr N ((m + 1) * b) b k_r false) := by
  refine ⟨natOfMSB_congr fun u hu ↦ ?_, natOfMSB_congr fun u hu ↦ ?_⟩
  · have h1 := QromLayout.mem_qAddr_val hu
    exact cachedSeqState_other fs x u
      (by rw [QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits]; omega)
      (by rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
        QromLayout.rStart_eq_quotientBits]; omega)
  · have h1 := QromLayout.mem_rAddr_val hu
    exact cachedSeqState_other fs x u (by omega)
      (by rw [QromLayout.dirtyStart_eq_outStart_add]; omega)

private theorem realizesOn_cachedSeq_init {N m b k_r : ℕ} (fs : Fin m → Fin N → (Fin b → Bool))
    (hkr : 1 ≤ k_r) :
    RealizesOn (copyStep N ((m + 1) * b) b k_r false m)
      (ValidQromInput N ((m + 1) * b) b k_r false) (fun _ ↦ 1) (cachedSeqState fs k_r 0) := by
  have hC := realizesOn_copyStep (N := N) (b := (m + 1) * b) (μ := b) (k_r := k_r) false hkr m
  refine (hC.mono fun x hx a ha ↦ by
    have ha_mem := List.mem_of_mem_take ha
    rw [QromLayout.cleanAncs_eq_ofFn, List.mem_ofFn] at ha_mem
    obtain ⟨i, rfl⟩ := ha_mem
    exact hx.2.2 i).congr (fun _ _ ↦ rfl) (fun x hx ↦ ?_)
  funext w
  by_cases hO : QromLayout.outStart N k_r ≤ w.val ∧
      w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r
  · set t := w.val - QromLayout.outStart N k_r
    have ht_lt : t < (m + 1) * b := by
      dsimp only [t]
      rw [QromLayout.dirtyStart_eq_outStart_add] at hO
      omega
    have hxw : x w = false := by
      have hw_eq : w = QromLayout.outWire N ((m + 1) * b) b k_r false ⟨t, ht_lt⟩ := by
        apply Fin.ext; simp only [QromLayout.val_outWire]; omega
      rw [hw_eq]; exact hx.2.1 ⟨t, ht_lt⟩
    have hlt_mb : w.val - QromLayout.outStart N k_r < m * b + packetLen ((m + 1) * b) b m := by
      rw [packetLen_cache_m]; linarith
    simp only [cachedSeqState, hO, and_self, ↓reduceDIte, ↓reduceIte, Nat.zero_mul,
      Nat.not_lt_zero, hlt_mb, and_true, hxw, Bool.false_xor]
    by_cases hmb : m * b ≤ w.val - QromLayout.outStart N k_r
    · simp only [hmb, ↓reduceDIte]
    · simp [hmb]
  · simp [cachedSeqState, hO, loadedMask_zero]

private theorem cachedSeq_selTargets_nodup {N m b k_r s : ℕ}
    (fs : Fin m → Fin N → (Fin b → Bool)) (hb : 0 < b) (q : ℕ) :
    (selOutTargets (packWithCache fs) b k_r false s q ++
      selDirtyTargets N ((m + 1) * b) b k_r false
        (loadedMask (packWithCache fs) b k_r s q)
        (loadedMask (packWithCache fs) b k_r (s + 1) q)).Nodup := by
  rw [List.nodup_append]
  refine ⟨?_, nodup_selDirtyTargets false _ _ hb, fun u hu v hv heq ↦ ?_⟩
  · rw [selOutTargets_eq_map]
    refine List.Nodup.map (fun t₁ t₂ heq ↦ ?_) ((List.nodup_finRange _).filter _)
    have hval := congrArg Fin.val heq
    simp only [QromLayout.val_outWire] at hval
    exact Fin.ext (by omega)
  · rw [selOutTargets_eq_map, List.mem_map] at hu
    obtain ⟨t, _, rfl⟩ := hu
    obtain ⟨⟨h1, _⟩, _⟩ := (mem_selDirtyTargets_iff false _ _ hb v).mp hv
    have hval := congrArg Fin.val heq
    simp only [QromLayout.val_outWire, QromLayout.dirtyStart_eq_outStart_add] at hval h1
    omega

private theorem cachedSeq_selTargets_disj {N m b k_r s : ℕ}
    (fs : Fin m → Fin N → (Fin b → Bool)) (hb : 0 < b) (q : ℕ)
    (t : Fin (QromLayout.width N ((m + 1) * b) b k_r false))
    (ht : t ∈ selOutTargets (packWithCache fs) b k_r false s q ++
      selDirtyTargets N ((m + 1) * b) b k_r false
        (loadedMask (packWithCache fs) b k_r s q)
        (loadedMask (packWithCache fs) b k_r (s + 1) q)) :
    t ∉ QromLayout.selReserved N ((m + 1) * b) b k_r false := by
  intro hR
  rw [QromLayout.mem_selReserved_iff] at hR
  rw [List.mem_append] at ht
  rcases ht with ho | hd
  · rw [selOutTargets_eq_map, List.mem_map] at ho
    obtain ⟨u, _, rfl⟩ := ho
    simp only [QromLayout.val_outWire, QromLayout.ancStart_eq_dirtyStart_add,
      QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
      QromLayout.rStart_eq_quotientBits] at hR
    omega
  · obtain ⟨⟨h1, h2⟩, _⟩ := (mem_selDirtyTargets_iff false _ _ hb t).mp hd
    rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
      QromLayout.rStart_eq_quotientBits] at h1
    omega

private theorem mem_cachedSeq_selOutTargets_iff {N m b k_r s : ℕ}
    (fs : Fin m → Fin N → (Fin b → Bool)) (hs : s < m) (q : ℕ)
    (w : Fin (QromLayout.width N ((m + 1) * b) b k_r false)) :
    w ∈ selOutTargets (packWithCache fs) b k_r false s q ↔
      ∃ _ : QromLayout.outStart N k_r ≤ w.val ∧
          w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r,
        let t := w.val - QromLayout.outStart N k_r
        s * b ≤ t ∧ t < (s + 1) * b ∧ fBit (packWithCache fs) (q * 2 ^ k_r) t = true := by
  rw [selOutTargets_eq_map, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [List.mem_filter] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, packetLen_cache_s hs] at ht
    refine ⟨?_, ?_⟩
    · simp only [QromLayout.val_outWire, QromLayout.dirtyStart_eq_outStart_add]; omega
    · simp only [QromLayout.val_outWire, Nat.add_sub_cancel_left]
      exact ⟨ht.2.1.1, by linarith [ht.2.1.2], ht.2.2⟩
  · rintro ⟨⟨h1, h2⟩, hlo, hhi, hbit⟩
    refine ⟨⟨w.val - QromLayout.outStart N k_r, by
      rw [QromLayout.dirtyStart_eq_outStart_add] at h2; omega⟩, ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨List.mem_finRange _, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, packetLen_cache_s hs]
      exact ⟨⟨hlo, by linarith⟩, hbit⟩
    · apply Fin.ext; simp only [QromLayout.val_outWire]; omega

private theorem realizesOn_cachedSeq_step {N m b k_r s : ℕ}
    (fs : Fin m → Fin N → (Fin b → Bool))
    (hs : s < m) (hb : 0 < b) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N)
    {prev : AdaptiveCircuit (QromLayout.width N ((m + 1) * b) b k_r false)}
    (hPrev : RealizesOn prev (ValidQromInput N ((m + 1) * b) b k_r false) (fun _ ↦ 1)
      (cachedSeqState fs k_r s)) :
    RealizesOn (prev ++
      (runSel N ((m + 1) * b) b k_r false (selBody (packWithCache fs) b k_r false s) ++
        copyStep N ((m + 1) * b) b k_r false s ++
        cacheFixupStep N m b k_r s))
      (ValidQromInput N ((m + 1) * b) b k_r false) (fun _ ↦ 1)
      (cachedSeqState fs k_r (s + 1)) := by
  have hSel := realizesOn_runSel_targets false hN
    (fun q ↦ selOutTargets (packWithCache fs) b k_r false s q ++
      selDirtyTargets N ((m + 1) * b) b k_r false
        (loadedMask (packWithCache fs) b k_r s q)
        (loadedMask (packWithCache fs) b k_r (s + 1) q))
    (fun q ↦ cachedSeq_selTargets_nodup (s := s) fs hb q)
    (fun q t ht ↦ cachedSeq_selTargets_disj (s := s) fs hb q t ht)
  have hCopy := realizesOn_copyStep (N := N) (b := (m + 1) * b) (μ := b) (k_r := k_r) false hkr s
  have hFix := realizesOn_cacheFixupStep (N := N) (m := m) (b := b) (k_r := k_r) hs
  have h12 := hPrev.append hSel (fun x hx ↦ by
    obtain ⟨hq_eq, _⟩ := cachedSeqState_pres_addr fs x
    refine ⟨fun a ha ↦ ?_, fun _ ↦ ?_⟩
    · have h1 := QromLayout.mem_cleanAncs_val ha
      rw [cachedSeqState_other fs x a
        (by rw [QromLayout.ancStart_eq_dirtyStart_add] at h1; omega) (by omega)]
      rw [QromLayout.cleanAncs_eq_ofFn, List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact hx.2.2 i
    · rw [hq_eq]
      have hfull := hx.1
      rw [QromLayout.fullAddr_eq_append, natOfMSB_append, QromLayout.length_rAddr] at hfull
      have hdiv : natOfMSB x (QromLayout.qAddr N ((m + 1) * b) b k_r false) =
          (natOfMSB x (QromLayout.qAddr N ((m + 1) * b) b k_r false) * 2 ^ k_r +
            natOfMSB x (QromLayout.rAddr N ((m + 1) * b) b k_r false)) / 2 ^ k_r := by
        have hrlt : natOfMSB x (QromLayout.rAddr N ((m + 1) * b) b k_r false) < 2 ^ k_r := by
          simpa using natOfMSB_lt x (QromLayout.rAddr N ((m + 1) * b) b k_r false)
        rw [Nat.mul_comm (natOfMSB x _) (2 ^ k_r), Nat.mul_add_div (by positivity),
          Nat.div_eq_of_lt hrlt, add_zero]
      rw [hdiv]
      exact div_lt_numBlocks hfull)
  have h123 := h12.append hCopy (fun x hx a ha ↦ by
    have ha_mem := List.mem_of_mem_take ha
    have h1 := QromLayout.mem_cleanAncs_val ha_mem
    have hnotT : ∀ q', a ∉ selOutTargets (packWithCache fs) b k_r false s q' ++
        selDirtyTargets N ((m + 1) * b) b k_r false
          (loadedMask (packWithCache fs) b k_r s q')
          (loadedMask (packWithCache fs) b k_r (s + 1) q') := fun q' h ↦
      cachedSeq_selTargets_disj fs hb q' a h
        ((QromLayout.mem_selReserved_iff ..).mpr (Or.inr h1.1))
    simp only [Function.comp_apply, hnotT, and_false, ite_false]
    rw [cachedSeqState_other fs x a
      (by rw [QromLayout.ancStart_eq_dirtyStart_add] at h1; omega) (by omega)]
    rw [QromLayout.cleanAncs_eq_ofFn, List.mem_ofFn] at ha_mem
    obtain ⟨i, rfl⟩ := ha_mem
    exact hx.2.2 i)
  have h1234 := h123.append hFix (fun _ _ ↦ trivial)
  have hAssoc :
      prev ++ (runSel N ((m + 1) * b) b k_r false (selBody (packWithCache fs) b k_r false s) ++
        copyStep N ((m + 1) * b) b k_r false s ++ cacheFixupStep N m b k_r s) =
      ((prev ++ runSel N ((m + 1) * b) b k_r false (selBody (packWithCache fs) b k_r false s)) ++
        copyStep N ((m + 1) * b) b k_r false s) ++ cacheFixupStep N m b k_r s := by
    simp [List.append_assoc]
  rw [hAssoc]
  refine h1234.congr (fun _ _ ↦ by simp) (fun x _ ↦ ?_)
  obtain ⟨hq_eq, hr_eq⟩ := cachedSeqState_pres_addr fs x
  set q := natOfMSB x (QromLayout.qAddr N ((m + 1) * b) b k_r false)
  set r := natOfMSB x (QromLayout.rAddr N ((m + 1) * b) b k_r false)
  set y₁ := cachedSeqState fs k_r s x
  set y₂ : Fin (QromLayout.width N ((m + 1) * b) b k_r false) → Bool := fun i ↦
    if effCtrl N ((m + 1) * b) b k_r false y₁ = true ∧
        i ∈ selOutTargets (packWithCache fs) b k_r false s
            (natOfMSB y₁ (QromLayout.qAddr N ((m + 1) * b) b k_r false)) ++
          selDirtyTargets N ((m + 1) * b) b k_r false
            (loadedMask (packWithCache fs) b k_r s
              (natOfMSB y₁ (QromLayout.qAddr N ((m + 1) * b) b k_r false)))
            (loadedMask (packWithCache fs) b k_r (s + 1)
              (natOfMSB y₁ (QromLayout.qAddr N ((m + 1) * b) b k_r false)))
    then !y₁ i else y₁ i
  have hr2 : natOfMSB y₂ (QromLayout.rAddr N ((m + 1) * b) b k_r false) = r := by
    rw [← hr_eq]
    refine natOfMSB_congr fun u hu ↦ ?_
    have hru := QromLayout.mem_rAddr_val hu
    have hnotT : ∀ pM nM, u ∉ selOutTargets (packWithCache fs) b k_r false s q ++
        selDirtyTargets N ((m + 1) * b) b k_r false pM nM := by
      intro pM nM ht
      rw [List.mem_append] at ht
      rcases ht with ho | hd
      · obtain ⟨⟨h1, _⟩, _⟩ := (mem_cachedSeq_selOutTargets_iff fs hs q u).mp ho; omega
      · obtain ⟨⟨h1, _⟩, _⟩ := (mem_selDirtyTargets_iff false pM nM hb u).mp hd
        rw [QromLayout.dirtyStart_eq_outStart_add] at h1
        omega
    dsimp only [y₂]
    rw [hq_eq]
    simp only [hnotT, and_false, ite_false]
  set y₃ : Fin (QromLayout.width N ((m + 1) * b) b k_r false) → Bool := fun w ↦
    let r' := natOfMSB y₂ (QromLayout.rAddr N ((m + 1) * b) b k_r false)
    if hr : 1 ≤ r' ∧ r' < 2 ^ k_r then
      if QromLayout.outStart N k_r ≤ w.val ∧
          w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r then
        let t := w.val - QromLayout.outStart N k_r
        if ht : s * b ≤ t ∧ t < s * b + packetLen ((m + 1) * b) b s then
          y₂ w ^^ y₂ (QromLayout.dirtyWire N ((m + 1) * b) b k_r false r' hr.1 hr.2
            (t - s * b) (by have := packetLen_le_left ((m + 1) * b) b s; omega))
        else y₂ w
      else y₂ w
    else y₂ w
  have hsm : (s + 1) * b ≤ m * b := Nat.mul_le_mul_right b (by omega)
  have hsb : (s + 1) * b = s * b + b := by ring
  have hmb : (m + 1) * b = m * b + b := by ring
  funext w
  change (if QromLayout.outStart N k_r ≤ w.val ∧
        w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r then
      let t := w.val - QromLayout.outStart N k_r
      if ht : s * b ≤ t ∧ t < (s + 1) * b then
        y₃ w ^^ y₃ (QromLayout.outWire N ((m + 1) * b) b k_r false
          ⟨m * b + (t - s * b), by
            have : t - s * b < b := by omega
            omega⟩)
      else y₃ w
    else y₃ w) = cachedSeqState fs k_r (s + 1) x w
  by_cases hO : QromLayout.outStart N k_r ≤ w.val ∧
      w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r
  · set t := w.val - QromLayout.outStart N k_r
    have hnotDirty : ∀ pM nM, w ∉ selDirtyTargets N ((m + 1) * b) b k_r false pM nM := by
      intro pM nM hd
      obtain ⟨⟨h1, _⟩, _⟩ := (mem_selDirtyTargets_iff false pM nM hb w).mp hd
      omega
    by_cases ht_cur : s * b ≤ t ∧ t < (s + 1) * b
    · have hpack_cur : s * b ≤ t ∧ t < s * b + packetLen ((m + 1) * b) b s := by
        rw [packetLen_cache_s hs]; omega
      set j := t - s * b
      have hj_lt : j < b := by omega
      set cw := QromLayout.outWire N ((m + 1) * b) b k_r false ⟨m * b + j, by omega⟩
      have hcw_O : QromLayout.outStart N k_r ≤ cw.val ∧
          cw.val < QromLayout.dirtyStart N ((m + 1) * b) k_r := by
        simp only [cw, QromLayout.val_outWire, QromLayout.dirtyStart_eq_outStart_add]; omega
      have hcw_sub : cw.val - QromLayout.outStart N k_r = m * b + j := by
        simp only [cw, QromLayout.val_outWire, Nat.add_sub_cancel_left]
      have hcw_not_cur : ¬ (s * b ≤ cw.val - QromLayout.outStart N k_r ∧
          cw.val - QromLayout.outStart N k_r < s * b + packetLen ((m + 1) * b) b s) := by
        rw [hcw_sub, packetLen_cache_s hs]; omega
      have hcw_notOut : cw ∉ selOutTargets (packWithCache fs) b k_r false s q := by
        intro ho
        obtain ⟨_, _, hhi, _⟩ := (mem_cachedSeq_selOutTargets_iff fs hs q cw).mp ho
        rw [hcw_sub] at hhi; omega
      have hcw_notDirty : ∀ pM nM, cw ∉ selDirtyTargets N ((m + 1) * b) b k_r false pM nM := by
        intro pM nM hd
        obtain ⟨⟨h1, _⟩, _⟩ := (mem_selDirtyTargets_iff false pM nM hb cw).mp hd
        omega
      have hy2_cw : y₂ cw = y₁ cw := by
        dsimp only [y₂]; rw [hq_eq]
        simp only [List.mem_append, hcw_notOut, hcw_notDirty, or_self, and_false, ite_false]
      have hy3_cw : y₃ cw =
          if hr : 1 ≤ r ∧ r < 2 ^ k_r then
            x (QromLayout.dirtyWire N ((m + 1) * b) b k_r false r hr.1 hr.2 j hj_lt)
          else false := by
        simp only [y₃, hr2, hcw_O, and_self, ↓reduceIte, hcw_not_cur, ↓reduceDIte, dite_eq_ite,
          ite_self, hy2_cw, y₁, cachedSeqState]
        simp only [hcw_sub, show ¬ m * b + j < s * b by omega, show m * b ≤ m * b + j by omega,
          ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]
        rfl
      have hy1_w : y₁ w = false := by
        have h1 : ¬ w.val - QromLayout.outStart N k_r < s * b := by omega
        have h2 : ¬ m * b ≤ w.val - QromLayout.outStart N k_r := by omega
        simp only [y₁, cachedSeqState, hO, and_self, ↓reduceDIte, h1, h2, ite_false]
      have hy2_w : y₂ w = fBit (packWithCache fs) (q * 2 ^ k_r) t := by
        dsimp only [y₂]; rw [hq_eq]
        simp only [effCtrl_false, true_and, List.mem_append, hnotDirty, or_false,
          mem_cachedSeq_selOutTargets_iff fs hs, hO,
          show s * b ≤ w.val - QromLayout.outStart N k_r from ht_cur.1,
          show w.val - QromLayout.outStart N k_r < (s + 1) * b from ht_cur.2, hy1_w]
        cases fBit (packWithCache fs) (q * 2 ^ k_r) t <;> simp
      simp only [hO, and_self, ↓reduceIte,
        show s * b ≤ w.val - QromLayout.outStart N k_r ∧
          w.val - QromLayout.outStart N k_r < (s + 1) * b from ht_cur,
        ↓reduceDIte, cachedSeqState]
      change (y₃ w ^^ y₃ cw) = fBit (packWithCache fs) (q * 2 ^ k_r + r) t
      rw [hy3_cw]
      by_cases hr : 1 ≤ r ∧ r < 2 ^ k_r
      · simp only [hr, ↓reduceDIte, y₃, hr2, hO, and_self, ↓reduceIte,
          show s * b ≤ w.val - QromLayout.outStart N k_r ∧
            w.val - QromLayout.outStart N k_r < s * b + packetLen ((m + 1) * b) b s
            from hpack_cur, hy2_w]
        set dw := QromLayout.dirtyWire N ((m + 1) * b) b k_r false r hr.1 hr.2 j hj_lt
        have hdw_range : QromLayout.dirtyStart N ((m + 1) * b) k_r ≤ dw.val ∧
            dw.val < QromLayout.ancStart N ((m + 1) * b) b k_r := by
          have hlt : (r - 1) * b + j < dirtyAncillaCount b k_r := by
            rw [dirtyAncillaCount_eq_mul]
            have h1 : r - 1 + 1 ≤ 2 ^ k_r - 1 := by omega
            have h2 : (r - 1) * b + b = (r - 1 + 1) * b := by ring
            have h3 : (r - 1 + 1) * b ≤ (2 ^ k_r - 1) * b := Nat.mul_le_mul_right b h1
            rw [mul_comm b (2 ^ k_r - 1)]; omega
          simp only [dw, QromLayout.val_dirtyWire, QromLayout.ancStart_eq_dirtyStart_add]
          omega
        have hdw_off : dw.val - QromLayout.dirtyStart N ((m + 1) * b) k_r = (r - 1) * b + j := by
          simp only [dw, QromLayout.val_dirtyWire]; omega
        have hdw_div : (dw.val - QromLayout.dirtyStart N ((m + 1) * b) k_r) / b + 1 = r := by
          rw [hdw_off, Nat.mul_comm (r - 1) b, Nat.mul_add_div hb, Nat.div_eq_of_lt hj_lt]; omega
        have hdw_mod : (dw.val - QromLayout.dirtyStart N ((m + 1) * b) k_r) % b = j := by
          rw [hdw_off, Nat.mul_comm (r - 1) b, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
        have hdw_notOut : dw ∉ selOutTargets (packWithCache fs) b k_r false s q := by
          intro ho; obtain ⟨⟨_, h2⟩, _⟩ := (mem_cachedSeq_selOutTargets_iff fs hs q dw).mp ho; omega
        have hdw_notO : ¬ (QromLayout.outStart N k_r ≤ dw.val ∧
            dw.val < QromLayout.dirtyStart N ((m + 1) * b) k_r) := by omega
        have hy2_dw : y₂ dw = (x dw ^^ cBit (packWithCache fs) k_r q r t) := by
          dsimp only [y₂]; rw [hq_eq]
          simp only [effCtrl_false, true_and, List.mem_append, hdw_notOut, false_or,
            mem_selDirtyTargets_iff false _ _ hb, hdw_range, hdw_div, hdw_mod, y₁,
            cachedSeqState, hdw_notO, ↓reduceDIte, ite_true]
          have hnext : loadedMask (packWithCache fs) b k_r (s + 1) q r j =
              cBit (packWithCache fs) k_r q r t := by
            simp only [loadedMask_succ, packetLen_cache_s hs, hj_lt, ↓reduceIte]
            congr 1; omega
          rw [hnext]
          cases loadedMask (packWithCache fs) b k_r s q r j <;>
            cases cBit (packWithCache fs) k_r q r t <;> cases x dw <;> simp
        rw [hy2_dw, cBit_eq_xor]
        cases fBit (packWithCache fs) (q * 2 ^ k_r) t <;>
          cases fBit (packWithCache fs) (q * 2 ^ k_r + r) t <;> cases x dw <;> rfl
      · have hr0 : r = 0 := by
          have hrlt : r < 2 ^ k_r := by
            simpa [r] using natOfMSB_lt x (QromLayout.rAddr N ((m + 1) * b) b k_r false)
          omega
        simp only [hr, ↓reduceDIte, y₃, hr2, hy2_w, Bool.xor_false]
        rw [hr0, add_zero]
    · have hpack_not : ¬ (s * b ≤ w.val - QromLayout.outStart N k_r ∧
          w.val - QromLayout.outStart N k_r < s * b + packetLen ((m + 1) * b) b s) := by
        rw [packetLen_cache_s hs]; omega
      have hnotOut : w ∉ selOutTargets (packWithCache fs) b k_r false s q := by
        intro ho
        obtain ⟨_, h1, h2, _⟩ := (mem_cachedSeq_selOutTargets_iff fs hs q w).mp ho
        exact ht_cur ⟨h1, h2⟩
      have hlt_iff : w.val - QromLayout.outStart N k_r < (s + 1) * b ↔
          w.val - QromLayout.outStart N k_r < s * b := by omega
      have hy2w : y₂ w = y₁ w := by
        dsimp only [y₂]; rw [hq_eq]
        simp only [List.mem_append, hnotOut, hnotDirty, or_self, and_false, ite_false]
      simp only [hO, and_self, ↓reduceIte,
        show ¬ (s * b ≤ w.val - QromLayout.outStart N k_r ∧
          w.val - QromLayout.outStart N k_r < (s + 1) * b) from ht_cur, ↓reduceDIte]
      simp only [y₃, hr2, hO, and_self, ↓reduceIte, hpack_not, ↓reduceDIte, dite_eq_ite, ite_self,
        hy2w, y₁, cachedSeqState, hlt_iff]
  · simp only [hO, ite_false, y₃, hr2, dite_eq_ite, ite_self]
    have hnotOut : w ∉ selOutTargets (packWithCache fs) b k_r false s q := by
      intro ho; obtain ⟨h1, _⟩ := (mem_cachedSeq_selOutTargets_iff fs hs q w).mp ho; exact hO h1
    by_cases hDirty : QromLayout.dirtyStart N ((m + 1) * b) k_r ≤ w.val ∧
        w.val < QromLayout.ancStart N ((m + 1) * b) b k_r
    · set off := w.val - QromLayout.dirtyStart N ((m + 1) * b) k_r
      dsimp only [y₂]; rw [hq_eq]
      simp only [effCtrl_false, true_and, List.mem_append, hnotOut, false_or,
        mem_selDirtyTargets_iff false _ _ hb, hDirty, y₁, cachedSeqState, hO, ↓reduceDIte,
        ite_true]
      cases loadedMask (packWithCache fs) b k_r s q (off / b + 1) (off % b) <;>
        cases loadedMask (packWithCache fs) b k_r (s + 1) q (off / b + 1) (off % b) <;>
        cases x w <;> simp
    · have hnotDirty : ∀ pM nM, w ∉ selDirtyTargets N ((m + 1) * b) b k_r false pM nM := by
        intro pM nM hd
        obtain ⟨h1, _⟩ := (mem_selDirtyTargets_iff false pM nM hb w).mp hd
        exact hDirty h1
      dsimp only [y₂]; rw [hq_eq]
      simp [y₁, cachedSeqState, hnotOut, hnotDirty, hO, hDirty]

private theorem realizesOn_cachedSeq_loop {N m b k_r : ℕ}
    (fs : Fin m → Fin N → (Fin b → Bool))
    (hb : 0 < b) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    ∀ s ≤ m,
      RealizesOn (copyStep N ((m + 1) * b) b k_r false m ++
        (List.range s).flatMap fun j ↦
          runSel N ((m + 1) * b) b k_r false (selBody (packWithCache fs) b k_r false j) ++
          copyStep N ((m + 1) * b) b k_r false j ++
          cacheFixupStep N m b k_r j)
        (ValidQromInput N ((m + 1) * b) b k_r false) (fun _ ↦ 1) (cachedSeqState fs k_r s) := by
  intro s hs
  induction s with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.append_nil]
    exact realizesOn_cachedSeq_init fs hkr
  | succ s ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
    exact realizesOn_cachedSeq_step fs (by omega) hb hkr hN (ih (by omega))

/-- **Section 2.3 cached sequential QROMs (`main.tex:251`)**:
`cachedSequentialQromCircuit fs k_r` computes all `m` lookup results `fs 0 x, ..., fs (m - 1) x`
into the `m` output registers (fixing up each immediately from the `b`-bit cache register),
restores the `b`-bit cache register to `|0⟩^b`, restores all `b * (λ - 1)` dirty ancillas and
`max ⌈log₂(N / λ)⌉ (log₂ λ)` clean ancillas identically, and uses at most
`(m + 1) ⌈N / λ⌉ + (m + 2) (b (λ - 1) + λ - 3)` Toffoli gates. -/
theorem cached_sequential_qrom {N m b k_r : ℕ} (fs : Fin m → Fin N → (Fin b → Bool))
    (hm : 1 ≤ m) (hb : 0 < b) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    let C := cachedSequentialQromCircuit fs k_r
    (toffoliCount C : ℤ) ≤
      ((m + 1 : ℕ) : ℤ) * (ceilDiv N (2 ^ k_r) : ℤ) +
        ((m + 2 : ℕ) : ℤ) * ((b : ℤ) * ((2 ^ k_r : ℕ) - 1) + (2 ^ k_r : ℕ) - 3) ∧
    RealizesOn C (ValidQromInput N ((m + 1) * b) b k_r false) (fun _ ↦ 1)
      (qromTargetState (packWithCache fs) b k_r false) := by
  refine ⟨(toffoliCount_cachedSequentialQromCircuit fs hm hkr hN).2, ?_⟩
  unfold cachedSequentialQromCircuit
  have hMain := realizesOn_cachedSeq_loop fs hb hkr hN m (le_refl m)
  have hUnloadDisj : ∀ q, ∀ t ∈ selDirtyTargets N ((m + 1) * b) b k_r false
      (loadedMask (packWithCache fs) b k_r m q) (fun _ _ ↦ false),
      t ∉ QromLayout.selReserved N ((m + 1) * b) b k_r false := by
    intro q t ht hR
    obtain ⟨⟨h1, h2⟩, _⟩ := (mem_selDirtyTargets_iff false _ _ hb t).mp ht
    rw [QromLayout.mem_selReserved_iff] at hR
    rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
      QromLayout.rStart_eq_quotientBits] at h1
    omega
  have hUnload := realizesOn_runSel_targets false hN _
    (fun q ↦ nodup_selDirtyTargets false _ _ hb) hUnloadDisj
  have hUncache := realizesOn_copyStep (N := N) (b := (m + 1) * b) (μ := b) (k_r := k_r)
    false hkr m
  have h12 := hMain.append hUnload (fun x hx ↦ by
    obtain ⟨hq_eq, _⟩ := cachedSeqState_pres_addr fs x
    refine ⟨fun a ha ↦ ?_, fun _ ↦ ?_⟩
    · have h1 := QromLayout.mem_cleanAncs_val ha
      rw [cachedSeqState_other fs x a
        (by rw [QromLayout.ancStart_eq_dirtyStart_add] at h1; omega) (by omega)]
      rw [QromLayout.cleanAncs_eq_ofFn, List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact hx.2.2 i
    · rw [hq_eq]
      have hfull := hx.1
      rw [QromLayout.fullAddr_eq_append, natOfMSB_append, QromLayout.length_rAddr] at hfull
      have hdiv : natOfMSB x (QromLayout.qAddr N ((m + 1) * b) b k_r false) =
          (natOfMSB x (QromLayout.qAddr N ((m + 1) * b) b k_r false) * 2 ^ k_r +
            natOfMSB x (QromLayout.rAddr N ((m + 1) * b) b k_r false)) / 2 ^ k_r := by
        have hrlt : natOfMSB x (QromLayout.rAddr N ((m + 1) * b) b k_r false) < 2 ^ k_r := by
          simpa using natOfMSB_lt x (QromLayout.rAddr N ((m + 1) * b) b k_r false)
        rw [Nat.mul_comm (natOfMSB x _) (2 ^ k_r), Nat.mul_add_div (by positivity),
          Nat.div_eq_of_lt hrlt, add_zero]
      rw [hdiv]
      exact div_lt_numBlocks hfull)
  have h123 := h12.append hUncache (fun x hx a ha ↦ by
    have ha_mem := List.mem_of_mem_take ha
    have h1 := QromLayout.mem_cleanAncs_val ha_mem
    have hnotD : ∀ q', a ∉ selDirtyTargets N ((m + 1) * b) b k_r false
        (loadedMask (packWithCache fs) b k_r m q') (fun _ _ ↦ false) := fun q' h ↦
      hUnloadDisj q' a h ((QromLayout.mem_selReserved_iff ..).mpr (Or.inr h1.1))
    simp only [Function.comp_apply, hnotD, and_false, ite_false]
    rw [cachedSeqState_other fs x a
      (by rw [QromLayout.ancStart_eq_dirtyStart_add] at h1; omega) (by omega)]
    rw [QromLayout.cleanAncs_eq_ofFn, List.mem_ofFn] at ha_mem
    obtain ⟨i, rfl⟩ := ha_mem
    exact hx.2.2 i)
  refine h123.congr (fun _ _ ↦ by simp) (fun x hx ↦ ?_)
  obtain ⟨hq_eq, hr_eq⟩ := cachedSeqState_pres_addr fs x
  set q := natOfMSB x (QromLayout.qAddr N ((m + 1) * b) b k_r false)
  set r := natOfMSB x (QromLayout.rAddr N ((m + 1) * b) b k_r false)
  set y₁ := cachedSeqState fs k_r m x
  set y₂ : Fin (QromLayout.width N ((m + 1) * b) b k_r false) → Bool := fun i ↦
    if effCtrl N ((m + 1) * b) b k_r false y₁ = true ∧
        i ∈ selDirtyTargets N ((m + 1) * b) b k_r false
          (loadedMask (packWithCache fs) b k_r m
            (natOfMSB y₁ (QromLayout.qAddr N ((m + 1) * b) b k_r false))) (fun _ _ ↦ false)
    then !y₁ i else y₁ i
  have hr2 : natOfMSB y₂ (QromLayout.rAddr N ((m + 1) * b) b k_r false) = r := by
    rw [← hr_eq]
    refine natOfMSB_congr fun u hu ↦ ?_
    have hru := QromLayout.mem_rAddr_val hu
    have hnotD : ∀ pM nM, u ∉ selDirtyTargets N ((m + 1) * b) b k_r false pM nM := by
      intro pM nM hd
      obtain ⟨⟨h1, _⟩, _⟩ := (mem_selDirtyTargets_iff false pM nM hb u).mp hd
      rw [QromLayout.dirtyStart_eq_outStart_add] at h1
      omega
    simp only [y₂, hnotD, and_false, ite_false]
  have hy2_dirty : ∀ w, QromLayout.dirtyStart N ((m + 1) * b) k_r ≤ w.val ∧
      w.val < QromLayout.ancStart N ((m + 1) * b) b k_r → y₂ w = x w := by
    intro w hD
    have hnotO : ¬ (QromLayout.outStart N k_r ≤ w.val ∧
        w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r) := by omega
    dsimp only [y₂]; rw [hq_eq]
    simp only [effCtrl_false, true_and, mem_selDirtyTargets_iff false _ _ hb, hD,
      Bool.xor_false, y₁, cachedSeqState, hnotO, ↓reduceDIte, ite_true]
    cases loadedMask (packWithCache fs) b k_r m q
        ((w.val - QromLayout.dirtyStart N ((m + 1) * b) k_r) / b + 1)
        ((w.val - QromLayout.dirtyStart N ((m + 1) * b) k_r) % b) <;> cases x w <;> simp
  have haddr : natOfMSB x (QromLayout.fullAddr N ((m + 1) * b) b k_r false) = q * 2 ^ k_r + r := by
    rw [QromLayout.fullAddr_eq_append, natOfMSB_append, QromLayout.length_rAddr]
  funext w
  change (let r' := natOfMSB y₂ (QromLayout.rAddr N ((m + 1) * b) b k_r false)
    if hr : 1 ≤ r' ∧ r' < 2 ^ k_r then
      if QromLayout.outStart N k_r ≤ w.val ∧
          w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r then
        let t := w.val - QromLayout.outStart N k_r
        if ht : m * b ≤ t ∧ t < m * b + packetLen ((m + 1) * b) b m then
          y₂ w ^^ y₂ (QromLayout.dirtyWire N ((m + 1) * b) b k_r false r' hr.1 hr.2 (t - m * b)
            (by have := packetLen_le_left ((m + 1) * b) b m; omega))
        else y₂ w
      else y₂ w
    else y₂ w) = qromTargetState (packWithCache fs) b k_r false x w
  simp only [hr2]
  by_cases hO : QromLayout.outStart N k_r ≤ w.val ∧
      w.val < QromLayout.dirtyStart N ((m + 1) * b) k_r
  · rw [qromTargetState_of_out _ _ _ _ _ _ hO]
    set t := w.val - QromLayout.outStart N k_r
    have ht_lt : t < (m + 1) * b := by
      dsimp only [t]
      rw [QromLayout.dirtyStart_eq_outStart_add] at hO
      omega
    have hxw : x w = false := by
      have hw_eq : w = QromLayout.outWire N ((m + 1) * b) b k_r false ⟨t, ht_lt⟩ := by
        apply Fin.ext; simp only [QromLayout.val_outWire]; omega
      rw [hw_eq]; exact hx.2.1 ⟨t, ht_lt⟩
    have hnotD : ∀ pM nM, w ∉ selDirtyTargets N ((m + 1) * b) b k_r false pM nM := by
      intro pM nM hd
      obtain ⟨⟨h1, _⟩, _⟩ := (mem_selDirtyTargets_iff false pM nM hb w).mp hd
      omega
    have hy2w : y₂ w = y₁ w := by simp only [y₂, hnotD, and_false, ite_false]
    by_cases ht_m : t < m * b
    · have hnot_m : ¬ (m * b ≤ w.val - QromLayout.outStart N k_r ∧
          w.val - QromLayout.outStart N k_r < m * b + packetLen ((m + 1) * b) b m) := by omega
      simp [hO, hnot_m, hy2w, y₁, cachedSeqState,
        show w.val - QromLayout.outStart N k_r < m * b from ht_m, effCtrl_false,
        haddr, hxw, q, r]
    · have hge_m : m * b ≤ t := by omega
      have hlt_m : t < m * b + packetLen ((m + 1) * b) b m := by rw [packetLen_cache_m]; linarith
      have hfb_false : fBit (packWithCache fs) (q * 2 ^ k_r + r)
          (w.val - QromLayout.outStart N k_r) = false := by
        rw [fBit_eq_dite]
        unfold packWithCache
        split_ifs <;> rfl
      by_cases hr : 1 ≤ r ∧ r < 2 ^ k_r
      · set dw := QromLayout.dirtyWire N ((m + 1) * b) b k_r false r hr.1 hr.2 (t - m * b)
          (by
            have : (m + 1) * b = m * b + b := by ring
            omega)
        have hdw_range : QromLayout.dirtyStart N ((m + 1) * b) k_r ≤ dw.val ∧
            dw.val < QromLayout.ancStart N ((m + 1) * b) b k_r := by
          have hlt : (r - 1) * b + (t - m * b) < dirtyAncillaCount b k_r := by
            rw [dirtyAncillaCount_eq_mul]
            have h1 : r - 1 + 1 ≤ 2 ^ k_r - 1 := by omega
            have h2 : (r - 1) * b + b = (r - 1 + 1) * b := by ring
            have h3 : (r - 1 + 1) * b ≤ (2 ^ k_r - 1) * b := Nat.mul_le_mul_right b h1
            have : (m + 1) * b = m * b + b := by ring
            rw [mul_comm b (2 ^ k_r - 1)]; omega
          simp only [dw, QromLayout.val_dirtyWire, QromLayout.ancStart_eq_dirtyStart_add]
          omega
        have hdw_eq := hy2_dirty dw hdw_range
        have hr' : 1 ≤ natOfMSB x (QromLayout.rAddr N ((m + 1) * b) b k_r false) ∧
            natOfMSB x (QromLayout.rAddr N ((m + 1) * b) b k_r false) < 2 ^ k_r := hr
        simp only [hr, hr', and_self, ↓reduceDIte, hO, ↓reduceIte,
          show m * b ≤ w.val - QromLayout.outStart N k_r from hge_m,
          show w.val - QromLayout.outStart N k_r < m * b + packetLen ((m + 1) * b) b m from hlt_m,
          hy2w, y₁, cachedSeqState, show ¬ (w.val - QromLayout.outStart N k_r < m * b) from ht_m,
          effCtrl_false, haddr, hxw, hfb_false]
        change (x dw ^^ y₂ dw) = false
        rw [hdw_eq, Bool.xor_self]
      · have hr' : ¬ (1 ≤ natOfMSB x (QromLayout.rAddr N ((m + 1) * b) b k_r false) ∧
            natOfMSB x (QromLayout.rAddr N ((m + 1) * b) b k_r false) < 2 ^ k_r) := hr
        simp only [hr, hr', ↓reduceDIte, hy2w, y₁, cachedSeqState, hO, and_self, ↓reduceIte,
          show ¬ (w.val - QromLayout.outStart N k_r < m * b) from ht_m,
          show m * b ≤ w.val - QromLayout.outStart N k_r from hge_m,
          effCtrl_false, haddr, hxw, hfb_false]
        rfl
  · rw [qromTargetState_of_not_out _ _ _ _ _ _ hO]
    by_cases hD : QromLayout.dirtyStart N ((m + 1) * b) k_r ≤ w.val ∧
        w.val < QromLayout.ancStart N ((m + 1) * b) b k_r
    · simp only [hO, ite_false, dite_eq_ite, ite_self, hy2_dirty w hD]
    · have hnotD : ∀ pM nM, w ∉ selDirtyTargets N ((m + 1) * b) b k_r false pM nM := by
        intro pM nM hd
        obtain ⟨h1, _⟩ := (mem_selDirtyTargets_iff false pM nM hb w).mp hd
        exact hD h1
      simp [y₂, y₁, cachedSeqState, hnotD, hO, hD]

end Papers.arxiv_2605_20334
