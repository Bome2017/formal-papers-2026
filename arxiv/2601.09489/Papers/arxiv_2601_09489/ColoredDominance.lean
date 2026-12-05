module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09489.ColoredDomStrips
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal 2D Colored Dominance Counting (`StaticCellProbeScheme`)

This module constructs a genuine, instance-independent `StaticCellProbeScheme` for 2D Colored
Dominance Counting (Section 4.4.2, `main.tex:903-920`) unconditionally under standard Lean axioms.

## Main results
- `coloredDom2D_scheme_exists`: there exist universal constants `C_s, C_p : ℕ` such that for all
  `U n N w : ℕ` with `max 2 (Nat.log 2 (N + U + n + 2) + 2) ≤ w`, there is a
  `StaticCellProbeScheme {S : Finset (Fin U × Fin U × Fin n) // S.card ≤ N} (Fin U × Fin U) ℕ`
  with `w`-bit words, space `≤ C_s * (N + U + 1)` words, exact `coloredDomCount` answers, and
  output-sensitive probe complexity `≤ C_p * (Nat.log w (coloredDomCount S.val q + 2) + 1)`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.CellProbe
open scoped BigOperators

/-! ### 1. Small-Word Regime (`2 ≤ w < 12`) -/

/-- Direct `(3 * N + 1)`-word full-scan scheme for small word sizes (`2 ≤ w < 12`, hence
`N < 1024`), supporting any point set with `S.card ≤ N`. -/
private theorem coloredDom2D_smallWord {U n N w : ℕ} (hw2 : 2 ≤ w) (hw12 : w < 12)
    (hlog : Nat.log 2 (N + U + n + 2) + 2 ≤ w) :
    ∃ sch : StaticCellProbeScheme {S : Finset (Fin U × Fin U × Fin n) // S.card ≤ N}
        (Fin U × Fin U) ℕ,
      sch.wordBits = w ∧
      sch.space ≤ 4 * (N + U + 1) ∧
      (∀ q, IsReadOnly (sch.queryTree q)) ∧
      (∀ S q, sch.answer S q = coloredDomCount S.val q) ∧
      (∀ S q, sch.queryProbes S q ≤ 4096 * (Nat.log w (coloredDomCount S.val q + 2) + 1)) := by
  classical
  have hlt_pow : N + U + n + 2 < 2 ^ (w - 1) := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + U + n + 2)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow_le : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hN_lt : N < 1024 := by
    have h1 : 2 ^ (w - 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ 10 = 1024 := by decide
    omega
  have hN_w : N < 2 ^ w := by omega
  have hU_lt : U < 2 ^ w := by omega
  have hn_lt : n < 2 ^ w := by omega
  let lePt : (Fin U × Fin U × Fin n) → (Fin U × Fin U × Fin n) → Prop :=
    fun p q =>
      p.1.val < q.1.val ∨ (p.1.val = q.1.val ∧ (p.2.1.val < q.2.1.val ∨
        (p.2.1.val = q.2.1.val ∧ p.2.2.val ≤ q.2.2.val)))
  have : DecidableRel lePt := fun p q => inferInstanceAs (Decidable (_ ∨ _))
  have : Std.Total lePt := ⟨fun p q => by
    dsimp only [lePt]
    rcases lt_trichotomy p.1.val q.1.val with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy p.2.1.val q.2.1.val with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h, Or.inl h2⟩)
      · rcases le_total p.2.2.val q.2.2.val with h3 | h3
        · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h2, h3⟩⟩)
        · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨h2.symm, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inl h2⟩)
    · exact Or.inr (Or.inl h)⟩
  have : IsTrans (Fin U × Fin U × Fin n) lePt := ⟨fun a b c hab hbc => by
    dsimp only [lePt] at hab hbc ⊢; omega⟩
  have : Std.Antisymm lePt := ⟨fun a b hab hba => by
    dsimp only [lePt] at hab hba
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))⟩
  let preprocess : {S : Finset (Fin U × Fin U × Fin n) // S.card ≤ N} → Mem (3 * N + 1) w :=
    fun S cell =>
      if h0 : cell.val = 0 then ⟨S.val.card, lt_of_le_of_lt S.property hN_w⟩
      else
        let j := (cell.val - 1) / 3
        let r := (cell.val - 1) % 3
        if hj : j < S.val.card then
          let p := (S.val.sort lePt)[j]'(by rw [Finset.length_sort]; exact hj)
          if r = 0 then ⟨p.1.val, p.1.isLt.trans hU_lt⟩
          else if r = 1 then ⟨p.2.1.val, p.2.1.isLt.trans hU_lt⟩
          else ⟨p.2.2.val, p.2.2.isLt.trans hn_lt⟩
        else ⟨0, Nat.two_pow_pos w⟩
  let queryTree : (Fin U × Fin U) → ProbeTree (3 * N + 1) w ℕ := fun q =>
    (readSlice (S := 3 * N + 1) (w := w) 0 (3 * N + 1) (by omega)) >>= fun arr =>
      let k := (arr ⟨0, by omega⟩).val
      pure ((univ.filter fun c : Fin n =>
        ∃ i : Fin N, i.val < k ∧
          (arr ⟨1 + 3 * i.val, by omega⟩).val ≤ q.1.val ∧
          (arr ⟨1 + 3 * i.val + 1, by omega⟩).val ≤ q.2.val ∧
          (arr ⟨1 + 3 * i.val + 2, by omega⟩).val = c.val).card)
  let sch : StaticCellProbeScheme {S : Finset (Fin U × Fin U × Fin n) // S.card ≤ N}
      (Fin U × Fin U) ℕ :=
    ⟨3 * N + 1, w, preprocess, queryTree⟩
  refine ⟨sch, rfl, by dsimp only [sch]; omega,
    fun q => by
      dsimp only [sch, queryTree]
      exact isReadOnly_bind (isReadOnly_readSlice 0 (3 * N + 1) (by omega)) fun _ =>
        isReadOnly_pure _,
    ?_, ?_⟩
  · intro S q
    rw [sch.answer_eq]
    dsimp only [sch, queryTree]
    rw [ProbeTree.eval_bind, (isReadOnly_readSlice 0 (3 * N + 1) (by omega)).nextMem_eq,
      readSlice_eval, ProbeTree.eval_pure]
    refine coloredDomCount_eq_card_filter S.val q _ fun c => ?_
    have hk : (preprocess S ⟨0 + 0, by omega⟩).val = S.val.card := by
      dsimp only [preprocess]; simp
    have harr : ∀ (i : Fin N) (hi : i.val < S.val.card),
        let p := (S.val.sort lePt)[i.val]'(by rw [Finset.length_sort]; exact hi)
        (preprocess S ⟨0 + (1 + 3 * i.val), by omega⟩).val = p.1.val ∧
        (preprocess S ⟨0 + (1 + 3 * i.val + 1), by omega⟩).val = p.2.1.val ∧
        (preprocess S ⟨0 + (1 + 3 * i.val + 2), by omega⟩).val = p.2.2.val := by
      intro i hi p
      dsimp only [preprocess]
      have hne0 : 0 + (1 + 3 * i.val) ≠ 0 := by omega
      have hne1 : 0 + (1 + 3 * i.val + 1) ≠ 0 := by omega
      have hne2 : 0 + (1 + 3 * i.val + 2) ≠ 0 := by omega
      have hd0 : (0 + (1 + 3 * i.val) - 1) / 3 = i.val := by omega
      have hd1 : (0 + (1 + 3 * i.val + 1) - 1) / 3 = i.val := by omega
      have hd2 : (0 + (1 + 3 * i.val + 2) - 1) / 3 = i.val := by omega
      have hm0 : (0 + (1 + 3 * i.val) - 1) % 3 = 0 := by omega
      have hm1 : (0 + (1 + 3 * i.val + 1) - 1) % 3 = 1 := by omega
      have hm2 : (0 + (1 + 3 * i.val + 2) - 1) % 3 = 2 := by omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [hne0, hd0, hi, hm0, ↓reduceDIte, ↓reduceIte]; rfl
      · simp only [hne1, hd1, hi, hm1, Nat.one_ne_zero, ↓reduceDIte, ↓reduceIte]; rfl
      · simp only [hne2, hd2, hi, hm2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceDIte, ↓reduceIte]; rfl
    rw [hk]
    constructor
    · rintro ⟨i, hi, hx, hy, hc⟩
      have ha := harr i hi
      rw [ha.1] at hx; rw [ha.2.1] at hy; rw [ha.2.2] at hc
      exact ⟨(S.val.sort lePt)[i.val]'(by rw [Finset.length_sort]; exact hi),
        (mem_sort lePt).mp (List.getElem_mem _), Fin.le_def.mpr hx, Fin.le_def.mpr hy, Fin.ext hc⟩
    · rintro ⟨p, hp, hx, hy, hc⟩
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ((mem_sort lePt).mpr hp)
      have hjC : j < S.val.card := by rw [Finset.length_sort] at hj; exact hj
      have hjN : j < N := lt_of_lt_of_le hjC S.property
      refine ⟨⟨j, hjN⟩, hjC, ?_, ?_, ?_⟩
      · rw [(harr ⟨j, hjN⟩ hjC).1, hget]; exact Fin.le_def.mp hx
      · rw [(harr ⟨j, hjN⟩ hjC).2.1, hget]; exact Fin.le_def.mp hy
      · rw [(harr ⟨j, hjN⟩ hjC).2.2, hget]; exact congrArg Fin.val hc
  · intro S q
    rw [sch.queryProbes_eq]
    dsimp only [sch, queryTree]
    rw [probes_bind_of_readOnly (isReadOnly_readSlice 0 (3 * N + 1) (by omega)),
      readSlice_probes, ProbeTree.probes_pure]
    have h1 : 3 * N + 1 ≤ 4096 := by omega
    have h2 : 4096 ≤ 4096 * (Nat.log w (coloredDomCount S.val q + 2) + 1) :=
      Nat.le_mul_of_pos_right 4096 (Nat.succ_pos _)
    omega

/-! ### 2. Per-Strip Probe Bound & Main Theorem: Optimal `StaticCellProbeScheme` -/

/-- Per-strip probe upper bound: for `m ≤ 2 * scaleT w j ^ 2`, `stripColoredDomProbes` is at most
`1350 * 2 ^ j`. -/
private theorem stripProbes_le_1350_pow {w B j m : ℕ} (useFusion : Bool) (_hw : 12 ≤ w)
    (hcfg : (useFusion = false ∧ w < 2 ^ 24 ∧ B = 2) ∨
      (useFusion = true ∧ 2 ^ 24 ≤ w ∧ B = 2 ^ (Nat.log 2 w / 4)))
    (hm : m ≤ 2 * scaleT w j ^ 2) :
    stripColoredDomProbes m B 1 useFusion ≤ 1350 * 2 ^ j := by
  have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rcases hcfg with ⟨rfl, hw24, rfl⟩ | ⟨rfl, hw24, rfl⟩
  · rw [stripColoredDomProbes_false]
    have hm_lt : m + 1 < 2 ^ (48 * 2 ^ j + 2) := by
      have hsc : scaleT w j ≤ 2 ^ (24 * 2 ^ j) := by
        rw [scaleT_eq]
        calc w ^ (2 ^ j) ≤ (2 ^ 24) ^ (2 ^ j) := Nat.pow_le_pow_left hw24.le _
          _ = 2 ^ (24 * 2 ^ j) := (pow_mul 2 24 _).symm
      calc m + 1 ≤ 2 * scaleT w j ^ 2 + 1 := by omega
        _ ≤ 2 * (2 ^ (24 * 2 ^ j)) ^ 2 + 1 := by gcongr
        _ = 2 ^ (48 * 2 ^ j + 1) + 1 := by
            rw [← pow_mul, ← pow_succ']
            have : 24 * 2 ^ j * 2 + 1 = 48 * 2 ^ j + 1 := by ring
            rw [this]
        _ < 2 ^ (48 * 2 ^ j + 2) := by
            have hstep : 2 ^ (48 * 2 ^ j + 2) = 2 * 2 ^ (48 * 2 ^ j + 1) :=
              pow_succ' 2 (48 * 2 ^ j + 1)
            have : 1 < 2 ^ (48 * 2 ^ j + 1) := Nat.one_lt_pow (by omega) (by decide)
            omega
    have hlogm : Nat.log 2 m ≤ 48 * 2 ^ j + 1 := by
      have h1 : Nat.log 2 (m + 1) < 48 * 2 ^ j + 2 := Nat.log_lt_of_lt_pow (by omega) hm_lt
      exact (Nat.log_mono_right (Nat.le_add_right m 1)).trans (by omega)
    have hwv : waveletHeight 2 (m + 1) ≤ 48 * 2 ^ j + 2 :=
      waveletHeight_le_of_le_pow hm_lt.le
    omega
  · rw [stripColoredDomProbes_true]
    set L := Nat.log 2 w
    have hL24 : 24 ≤ L := by
      have h1 := Nat.log_mono_right (b := 2) hw24
      rwa [Nat.log_pow (by decide : 1 < 2) 24] at h1
    set Bf := 2 ^ (L / 4)
    have hB64 : 64 ≤ Bf := by
      have : 2 ^ 6 ≤ 2 ^ (L / 4) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hw_lt_B5 : w < Bf ^ 5 := by
      have hw1 : w < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) w
      have h5 : L + 1 ≤ (L / 4) * 5 := by omega
      calc w < 2 ^ (L + 1) := hw1
        _ ≤ 2 ^ ((L / 4) * 5) := Nat.pow_le_pow_right (by decide) h5
        _ = Bf ^ 5 := pow_mul 2 (L / 4) 5
    have hm_strict : m + 1 < Bf ^ (10 * 2 ^ j + 1) := by
      have hsc : scaleT w j ≤ Bf ^ (5 * 2 ^ j) := by
        rw [scaleT_eq]
        calc w ^ (2 ^ j) ≤ (Bf ^ 5) ^ (2 ^ j) := Nat.pow_le_pow_left hw_lt_B5.le _
          _ = Bf ^ (5 * 2 ^ j) := (pow_mul Bf 5 _).symm
      have hpos : 0 < (Bf ^ (5 * 2 ^ j)) ^ 2 := Nat.pow_pos (Nat.pow_pos (by omega))
      calc m + 1 ≤ 3 * scaleT w j ^ 2 := by
            have : 1 ≤ scaleT w j ^ 2 := Nat.pow_pos (Nat.pow_pos (by omega))
            omega
        _ ≤ 3 * (Bf ^ (5 * 2 ^ j)) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hsc 2)
        _ < Bf * (Bf ^ (5 * 2 ^ j)) ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) hpos
        _ = Bf ^ (10 * 2 ^ j + 1) := by
            rw [← pow_mul, ← pow_succ']
            have : 5 * 2 ^ j * 2 + 1 = 10 * 2 ^ j + 1 := by ring
            rw [this]
    have hlogm : Nat.log Bf (m + 1) < 10 * 2 ^ j + 1 :=
      Nat.log_lt_of_lt_pow (by omega) hm_strict
    have hwv : waveletHeight Bf (m + 1) ≤ 10 * 2 ^ j + 1 :=
      waveletHeight_le_of_le_pow hm_strict.le
    omega

/-- **Optimal 2D Colored Dominance Counting (`StaticCellProbeScheme`)**:
there exist universal constants `C_s, C_p : ℕ` such that for all `U n N w : ℕ` with
`max 2 (Nat.log 2 (N + U + n + 2) + 2) ≤ w`, there exists a genuine, instance-independent
`StaticCellProbeScheme` storing any `n`-colored 2D point set `S ⊆ Fin U × Fin U × Fin n` with
`S.card ≤ N` in at most `C_s * (N + U + 1)` words of `w` bits and answering every 2D colored
dominance query `q = (qx, qy)` exactly in at most
`C_p * (Nat.log w (coloredDomCount S.val q + 2) + 1)` cell probes. -/
theorem coloredDom2D_scheme_exists :
    ∃ C_s C_p : ℕ, ∀ (U n N w : ℕ),
      max 2 (Nat.log 2 (N + U + n + 2) + 2) ≤ w →
      ∃ sch : StaticCellProbeScheme {S : Finset (Fin U × Fin U × Fin n) // S.card ≤ N}
          (Fin U × Fin U) ℕ,
        sch.wordBits = w ∧
        sch.space ≤ C_s * (N + U + 1) ∧
        (∀ q, IsReadOnly (sch.queryTree q)) ∧
        (∀ S q, sch.answer S q = coloredDomCount S.val q) ∧
        (∀ S q, sch.queryProbes S q ≤ C_p * (Nat.log w (coloredDomCount S.val q + 2) + 1)) := by
  classical
  refine ⟨1200, 4096, fun U n N w hw_max => ?_⟩
  have hw2 : 2 ≤ w := (le_max_left 2 _).trans hw_max
  have hlog : Nat.log 2 (N + U + n + 2) + 2 ≤ w := (le_max_right 2 _).trans hw_max
  -- Degenerate cases: `N = 0`, `U = 0`, or `n = 0`
  by_cases hN0 : N = 0
  · let sch : StaticCellProbeScheme {S : Finset (Fin U × Fin U × Fin n) // S.card ≤ N}
        (Fin U × Fin U) ℕ :=
      ⟨0, w, fun _ i => Fin.elim0 i, fun _ => pure 0⟩
    refine ⟨sch, rfl, Nat.zero_le _, fun _ => isReadOnly_pure 0, fun S q => ?_, fun S q => ?_⟩
    · rw [sch.answer_eq]; dsimp only [sch]; rw [ProbeTree.eval_pure]
      have hS0 : S.val = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hN0 ▸ S.property))
      rw [hS0, coloredDomCount_empty]
    · rw [sch.queryProbes_eq]; dsimp only [sch]; rw [ProbeTree.probes_pure]; exact Nat.zero_le _
  by_cases hU0 : U = 0
  · subst hU0
    let sch : StaticCellProbeScheme {S : Finset (Fin 0 × Fin 0 × Fin n) // S.card ≤ N}
        (Fin 0 × Fin 0) ℕ :=
      ⟨0, w, fun _ i => Fin.elim0 i, fun q => Fin.elim0 q.1⟩
    exact ⟨sch, rfl, Nat.zero_le _, fun q => Fin.elim0 q.1,
      fun _ q => Fin.elim0 q.1, fun _ q => Fin.elim0 q.1⟩
  by_cases hn0 : n = 0
  · subst hn0
    let sch : StaticCellProbeScheme {S : Finset (Fin U × Fin U × Fin 0) // S.card ≤ N}
        (Fin U × Fin U) ℕ :=
      ⟨0, w, fun _ i => Fin.elim0 i, fun _ => pure 0⟩
    refine ⟨sch, rfl, Nat.zero_le _, fun _ => isReadOnly_pure 0, fun S q => ?_, fun S q => ?_⟩
    · rw [sch.answer_eq]; dsimp only [sch]; rw [ProbeTree.eval_pure, coloredDomCount_zero_colors]
    · rw [sch.queryProbes_eq]; dsimp only [sch]; rw [ProbeTree.probes_pure]; exact Nat.zero_le _
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  have hUpos : 0 < U := Nat.pos_of_ne_zero hU0
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  -- Regime 1: Small word size (`2 ≤ w < 12`)
  by_cases hw12 : w < 12
  · obtain ⟨sch, hwS, hsp, hro, hans, hpr⟩ := coloredDom2D_smallWord hw2 hw12 hlog
    exact ⟨sch, hwS, hsp.trans (Nat.mul_le_mul_right _ (by decide)), hro, hans, hpr⟩
  -- Regime 2 & 3: Multi-scale uniform strips (`12 ≤ w`)
  have hw : 12 ≤ w := not_lt.mp hw12
  have hlt_half : N + U + n + 2 < 2 ^ (w - 1) := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + U + n + 2)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow_le : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hN1_lt : N + 1 < 2 ^ w := by omega
  have hN_lt : N < 2 ^ w := by omega
  have hU_lt : U < 2 ^ w := by omega
  let useFusion : Bool := decide (2 ^ 24 ≤ w)
  let B : ℕ := if useFusion then 2 ^ (Nat.log 2 w / 4) else 2
  have hcfg : (useFusion = false ∧ w < 2 ^ 24 ∧ B = 2) ∨
      (useFusion = true ∧ 2 ^ 24 ≤ w ∧ B = 2 ^ (Nat.log 2 w / 4)) := by
    by_cases hw24 : 2 ^ 24 ≤ w
    · refine Or.inr ⟨?_, hw24, ?_⟩
      · dsimp only [useFusion]; simp only [hw24, decide_true]
      · dsimp only [B, useFusion]; simp only [hw24, decide_true, ↓reduceIte]
    · refine Or.inl ⟨?_, not_le.mp hw24, ?_⟩
      · dsimp only [useFusion]; simp only [hw24, decide_false]
      · dsimp only [B, useFusion]; simp only [hw24, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hB2 : 2 ≤ B := by
    rcases hcfg with ⟨_, _, hB⟩ | ⟨_, hw24, hB⟩
    · rw [hB]
    · rw [hB]; exact (fusion_and_digit_word_fit hw24).1
  have hwB : Nat.log 2 B + 1 ≤ w := by
    rcases hcfg with ⟨_, _, hB⟩ | ⟨_, hw24, hB⟩
    · rw [hB]; exact (digit_word_fit_binary hw).1
    · rw [hB]; exact (fusion_and_digit_word_fit hw24).2.2.1
  have hsumFit : ((B + 1) * digitsPerWord w B + 1) ^ B ≤ 2 ^ w := by
    rcases hcfg with ⟨_, _, hB⟩ | ⟨_, hw24, hB⟩
    · rw [hB]; exact (digit_word_fit_binary hw).2
    · rw [hB]; exact (fusion_and_digit_word_fit hw24).2.2.2.2
  have hfusionFit : useFusion = true → Fintype.card (FusionNodePayload w B) ≤ 2 ^ w := by
    intro huf
    rcases hcfg with ⟨hf, _, _⟩ | ⟨_, hw24, hB⟩
    · simp [hf] at huf
    · rw [hB]; exact (fusion_and_digit_word_fit hw24).2.2.2.1
  obtain ⟨qStripAll, hroStrip, hprStrip, hexStrip⟩ :=
    stripColoredDom_scheme useFusion hB2 hwB hsumFit hfusionFit
  set L := topLevel N w
  set S_tot := 1200 * (N + U + 1)
  have hStot_lt_sq : S_tot < 2 ^ w * 2 ^ w := by
    have h1 : 1200 < 2 ^ w := by
      have : 2 ^ 12 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
      have : 2 ^ 12 = 4096 := by decide
      omega
    have h2 : N + U + 1 < 2 ^ w := by omega
    exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have hhdr_le_Stot : totalHdrEnd U N w ≤ S_tot := by
    have h := multiScale_space_le (n := 1) (U := U) useFusion hw hNpos hN1_lt hcfg
      (fun _ => 0) (fun _ => ⟨0, by decide⟩)
    dsimp only at h
    exact le_trans (Nat.le_add_right _ _) h
  let qStripFix := @qStripAll S_tot
  let qTree : (Fin U × Fin U) → ProbeTree S_tot w ℕ := fun q =>
    (ProbeTree.read ⟨q.1.val, by have := q.1.isLt; omega⟩) >>= fun rxW =>
      multiScaleLoop useFusion hw hNpos hhdr_le_Stot qStripFix rxW.val q.2.val 0 (Nat.zero_le _)
  let lePt : (Fin U × Fin U × Fin n) → (Fin U × Fin U × Fin n) → Prop :=
    fun p q =>
      p.1.val < q.1.val ∨ (p.1.val = q.1.val ∧ (p.2.1.val < q.2.1.val ∨
        (p.2.1.val = q.2.1.val ∧ p.2.2.val ≤ q.2.2.val)))
  have : DecidableRel lePt := fun p q => inferInstanceAs (Decidable (_ ∨ _))
  have : Std.Total lePt := ⟨fun p q => by
    dsimp only [lePt]
    rcases lt_trichotomy p.1.val q.1.val with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy p.2.1.val q.2.1.val with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h, Or.inl h2⟩)
      · rcases le_total p.2.2.val q.2.2.val with h3 | h3
        · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h2, h3⟩⟩)
        · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨h2.symm, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inl h2⟩)
    · exact Or.inr (Or.inl h)⟩
  have : IsTrans (Fin U × Fin U × Fin n) lePt := ⟨fun a b c hab hbc => by
    dsimp only [lePt] at hab hbc ⊢; omega⟩
  have : Std.Antisymm lePt := ⟨fun a b hab hba => by
    dsimp only [lePt] at hab hba
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))⟩
  -- Build memory encoding + proof for every `S` with `S.card ≤ N`
  have henc_ex : ∀ S : {S : Finset (Fin U × Fin U × Fin n) // S.card ≤ N},
      ∃ mem : Mem S_tot w,
        (∀ q, (qTree q).eval mem = coloredDomCount S.val q) ∧
        (∀ q, (qTree q).probes mem ≤ 4096 * (Nat.log w (coloredDomCount S.val q + 2) + 1)) := by
    intro S
    -- Pad `S` to an `N`-element rank-space representation `(ys, cs, xRank)`
    have hrep : ∃ (ys : Fin N → ℕ) (cs : Fin N → Fin n) (xRank : Fin U → ℕ),
        (∀ i, ys i < U) ∧ (∀ qx, xRank qx ≤ N) ∧
        (∀ q : Fin U × Fin U,
          coloredDomCount S.val q = coloredDomRankCount ys cs (xRank q.1) q.2.val) := by
      by_cases hSne : S.val.Nonempty
      · have hmS_pos : 0 < S.val.card := Finset.card_pos.mpr hSne
        let sorted := S.val.sort lePt
        have hlen : sorted.length = S.val.card := Finset.length_sort lePt
        let pts : Fin N → Fin U × Fin U × Fin n := fun i =>
          sorted[min i.val (S.val.card - 1)]'(by omega)
        let xs : Fin N → ℕ := fun i => (pts i).1.val
        let ys : Fin N → ℕ := fun i => (pts i).2.1.val
        let cs : Fin N → Fin n := fun i => (pts i).2.2
        have hxs_mono : Monotone xs := fun i₁ i₂ hle => by
          have hmin : min i₁.val (S.val.card - 1) ≤ min i₂.val (S.val.card - 1) :=
            min_le_min_right _ (Fin.le_def.mp hle)
          rcases eq_or_lt_of_le hmin with heq | hlt
          · exact le_of_eq (by simp only [xs, pts, heq])
          · have hpw : sorted.Pairwise lePt := Finset.pairwise_sort _ _
            have hrel := List.pairwise_iff_getElem.mp hpw (min i₁.val (S.val.card - 1))
              (min i₂.val (S.val.card - 1)) (by omega) (by omega) hlt
            dsimp only [xs, pts, lePt] at hrel ⊢
            omega
        let xRank (qx : Fin U) : ℕ := (univ.filter fun i : Fin N => xs i ≤ qx.val).card
        have hxRank_le : ∀ qx, xRank qx ≤ N := fun qx =>
          (card_filter_le _ _).trans_eq (Fintype.card_fin N)
        have hxRank_iff : ∀ qx (i : Fin N), i.val < xRank qx ↔ xs i ≤ qx.val := fun qx i => by
          dsimp only [xRank]
          constructor
          · intro hlt
            by_contra hnot
            have hsub : (univ.filter fun j : Fin N => xs j ≤ qx.val) ⊆ Finset.Iio i := by
              intro j hj
              have hjx := (mem_filter.mp hj).2
              refine mem_Iio.mpr ?_
              by_contra hge
              have := hxs_mono (not_lt.mp hge)
              omega
            have := (card_le_card hsub).trans_eq (Fin.card_Iio i)
            omega
          · intro hle
            have hsub : Finset.Iic i ⊆ univ.filter fun j : Fin N => xs j ≤ qx.val := fun j hj =>
              mem_filter.mpr ⟨mem_univ j, (hxs_mono (mem_Iic.mp hj)).trans hle⟩
            have := (Fin.card_Iic i).symm.trans_le (card_le_card hsub)
            omega
        refine ⟨ys, cs, xRank, fun i => (pts i).2.1.isLt, hxRank_le, fun q => ?_⟩
        refine coloredDomCount_eq_rankCount_of_iff S.val q ys cs (xRank q.1) q.2.val fun c => ?_
        constructor
        · rintro ⟨p, hp, hx, hy, hc⟩
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ((mem_sort lePt).mpr hp)
          have hjC : j < S.val.card := hlen ▸ hj
          have hjN : j < N := lt_of_lt_of_le hjC S.property
          have hpts : pts ⟨j, hjN⟩ = p := by
            dsimp only [pts]
            have hmin : min j (S.val.card - 1) = j := min_eq_left (by omega)
            simpa only [hmin] using hget
          refine ⟨⟨j, hjN⟩, (hxRank_iff q.1 ⟨j, hjN⟩).mpr ?_, ?_, ?_⟩
          · dsimp only [xs]; rw [hpts]; exact Fin.le_def.mp hx
          · dsimp only [ys]; rw [hpts]; exact Fin.le_def.mp hy
          · dsimp only [cs]; rw [hpts]; exact hc
        · rintro ⟨i, hi, hy, hc⟩
          exact ⟨pts i, (mem_sort lePt).mp (List.getElem_mem _),
            Fin.le_def.mpr ((hxRank_iff q.1 i).mp hi), Fin.le_def.mpr hy, hc⟩
      · have hS0 : S.val = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        refine ⟨fun _ => 0, fun _ => ⟨0, hnpos⟩, fun _ => 0,
          fun _ => hUpos, fun _ => Nat.zero_le N, fun q => ?_⟩
        rw [hS0, coloredDomCount_empty, coloredDomRankCount_zero_x]
    rcases hrep with ⟨ys, cs, xRank, hys_lt_U, hxRank_le, hdom_eq_rank⟩
    have hys_lt_w : ∀ i, ys i < 2 ^ w := fun i => (hys_lt_U i).trans hU_lt
    let Idx := Σ j : Fin (L + 1), Fin (levelStrips N w j.val)
    let sOf (idx : Idx) : ℕ := idx.2.val * scaleT w idx.1.val ^ 2
    let sNextOf (idx : Idx) : ℕ := min N ((idx.2.val + 1) * scaleT w idx.1.val ^ 2)
    let mLOf (idx : Idx) : ℕ :=
      (stripLeftColors ys cs U (scaleT w idx.1.val) (sOf idx)).card
    let d'Of (idx : Idx) : ℕ := sNextOf idx - sOf idx
    let mOf (idx : Idx) : ℕ := mLOf idx + d'Of idx
    have hs_le_N : ∀ idx : Idx, sOf idx + d'Of idx ≤ N := fun idx => by
      have hsub := levelStrips_sub_one_le (N := N) (w := w) (j := idx.1.val) hw
      have hi_le : idx.2.val ≤ N / scaleT w idx.1.val ^ 2 := by have := idx.2.isLt; omega
      have hsi : sOf idx ≤ N :=
        (Nat.mul_le_mul_right _ hi_le).trans (Nat.div_mul_le_self N _)
      have hmin : sNextOf idx ≤ N := min_le_left _ _
      dsimp only [d'Of]; omega
    have hm_le_N : ∀ idx : Idx, mOf idx ≤ N := fun idx => by
      have h1 : mLOf idx ≤ sOf idx := card_stripLeftColors_le_s ys cs U _ _
      have h2 := hs_le_N idx
      dsimp only [mOf]; omega
    have hm_le_2t2 : ∀ idx : Idx, mOf idx ≤ 2 * scaleT w idx.1.val ^ 2 := fun idx => by
      have h1 : mLOf idx ≤ scaleT w idx.1.val := card_stripLeftColors_le_t ys cs U _ _
      have h2 : scaleT w idx.1.val ≤ scaleT w idx.1.val ^ 2 := Nat.le_self_pow (by decide) _
      have h3 : d'Of idx ≤ scaleT w idx.1.val ^ 2 := by
        have ha : sNextOf idx ≤ (idx.2.val + 1) * scaleT w idx.1.val ^ 2 := min_le_right _ _
        have hb : (idx.2.val + 1) * scaleT w idx.1.val ^ 2 = sOf idx + scaleT w idx.1.val ^ 2 := by
          dsimp only [sOf]; ring
        dsimp only [d'Of]; omega
      dsimp only [mOf]; omega
    have hcomp_ex : ∀ idx : Idx,
        ∃ (leftYs : Fin (mLOf idx) → ℕ) (stripYs : Fin (mOf idx) → ℕ)
          (stripCs : Fin (mOf idx) → Fin n),
          (∀ p, leftYs p < stripYCap ys cs U (scaleT w idx.1.val) (sOf idx)) ∧
          (∀ p, stripYs p = if h : p.val < mLOf idx then leftYs ⟨p.val, h⟩
            else ys ⟨sOf idx + (p.val - mLOf idx), by
              have := hs_le_N idx; have := p.isLt; dsimp only [mOf] at this; omega⟩) ∧
          (∀ rx qy, sOf idx ≤ rx → rx ≤ sOf idx + d'Of idx →
            qy < stripYCap ys cs U (scaleT w idx.1.val) (sOf idx) →
            coloredDomRankCount stripYs stripCs (mLOf idx + (rx - sOf idx)) qy =
              coloredDomRankCount ys cs rx qy) := fun idx =>
      strip_compression_exact ys cs (hs_le_N idx)
    choose leftYs stripYs stripCs hleftY_lt hstripY_eq hstrip_exact using hcomp_ex
    have hstrip_enc_ex : ∀ idx : Idx,
        ∃ (k_y : ℕ) (hky : k_y ≤ mOf idx)
          (mem_strip : Mem (stripColoredDomSpace (mOf idx) w B useFusion) w),
          ∀ (stripOff : ℕ) (hst : stripOff + stripColoredDomSpace (mOf idx) w B useFusion ≤ S_tot)
            (totMem : Mem S_tot w) (readY : Fin (mOf idx) → ProbeTree S_tot w ℕ),
            (∀ p, IsReadOnly (readY p)) →
            (∀ p, (readY p).eval totMem = stripYs idx p) →
            (∀ p : Fin (stripColoredDomSpace (mOf idx) w B useFusion),
              totMem ⟨stripOff + p.val, by omega⟩ = mem_strip p) →
            ∀ rx qy, rx ≤ mOf idx → qy < 2 ^ w →
              (qStripFix stripOff (mOf idx) k_y (by have := hm_le_N idx; omega) hky hst
                readY rx qy).eval totMem =
                coloredDomRankCount (stripYs idx) (stripCs idx) rx qy := fun idx => by
      obtain ⟨k_y, hky, mem_strip, hev⟩ :=
        hexStrip (by have := hm_le_N idx; omega) (stripYs idx) (stripCs idx) fun p => by
          rw [hstripY_eq idx p]
          split_ifs with hp
          · exact lt_trans (hleftY_lt idx ⟨p.val, hp⟩)
              (lt_of_le_of_lt (stripYCap_le_U ys cs hys_lt_U) hU_lt)
          · exact hys_lt_w _
      exact ⟨k_y, hky, mem_strip, fun stripOff hst totMem readY hro hevY hmem rx qy hrx hqy =>
        hev stripOff hst totMem readY hro hevY hmem rx qy hrx hqy⟩
    choose kyOf hkyOf memStripOf hstripEval using hstrip_enc_ex
    let Ktot := ∑ j : Fin (L + 1), levelStrips N w j.val
    let idxEquiv : Idx ≃ Fin Ktot :=
      (Fintype.equivFinOfCardEq (by simp [Idx, Ktot, Fintype.card_sigma, Fintype.card_fin]))
    let chunkSz : Fin Ktot → ℕ := fun k =>
      let idx := idxEquiv.symm k
      mLOf idx + stripColoredDomSpace (mOf idx) w B useFusion
    let chunkMem : ∀ k : Fin Ktot, Mem (chunkSz k) w := fun k =>
      let idx := idxEquiv.symm k
      let memL : Mem (mLOf idx) w := fun p =>
        ⟨leftYs idx p, lt_trans (hleftY_lt idx p)
          (lt_of_le_of_lt (stripYCap_le_U ys cs hys_lt_U) hU_lt)⟩
      concatMem memL (memStripOf idx)
    let hdrEnd := totalHdrEnd U N w
    have hsumChunk_eq : (∑ k : Fin Ktot, chunkSz k) =
        ∑ j : Fin (L + 1), ∑ i : Fin (levelStrips N w j.val),
          (mLOf ⟨j, i⟩ + stripColoredDomSpace (mOf ⟨j, i⟩) w B useFusion) := by
      have h1 : (∑ k : Fin Ktot, chunkSz k) = ∑ idx : Idx,
          (mLOf idx + stripColoredDomSpace (mOf idx) w B useFusion) :=
        Fintype.sum_equiv idxEquiv.symm _ _ fun _ => rfl
      rw [h1, Fintype.sum_sigma]
    have htot_le : hdrEnd + ∑ k : Fin Ktot, chunkSz k ≤ S_tot := by
      rw [hsumChunk_eq]
      exact multiScale_space_le useFusion hw hNpos hN1_lt hcfg ys cs
    let flatChunks : Mem (∑ k : Fin Ktot, chunkSz k) w := concatBlocks chunkSz chunkMem
    let leftOffOf (idx : Idx) : ℕ := hdrEnd + blockOffset chunkSz (idxEquiv idx)
    have hleftOff_ok : ∀ idx : Idx,
        leftOffOf idx + (mLOf idx + stripColoredDomSpace (mOf idx) w B useFusion) ≤ S_tot := by
      intro idx
      have h1 := blockOffset_add_le chunkSz (idxEquiv idx)
      have h2 : chunkSz (idxEquiv idx) =
          mLOf idx + stripColoredDomSpace (mOf idx) w B useFusion := by
        dsimp only [chunkSz]; simp
      dsimp only [leftOffOf]; omega
    let hdrSz : Fin (L + 1) → ℕ := levelHdrSz N w
    let hdrBlock (j : Fin (L + 1)) : Mem (hdrSz j) w := fun cell =>
      let i : Fin (levelStrips N w j.val) := ⟨cell.val / 6, Nat.div_lt_of_lt_mul (by
        have hlt : cell.val < 6 * levelStrips N w j.val :=
          Nat.lt_of_lt_of_eq cell.isLt (levelHdrSz_eq N w j)
        omega)⟩
      let idx : Idx := ⟨j, i⟩
      let r := cell.val % 6
      if r = 0 then ⟨stripYCap ys cs U (scaleT w j.val) (sOf idx),
          lt_of_le_of_lt (stripYCap_le_U ys cs hys_lt_U) hU_lt⟩
      else if r = 1 then ⟨mLOf idx, lt_of_le_of_lt
          (by have := hm_le_N idx; dsimp only [mOf] at this; omega) hN_lt⟩
      else if r = 2 then ⟨d'Of idx, lt_of_le_of_lt
          (by have := hm_le_N idx; dsimp only [mOf] at this; omega) hN_lt⟩
      else if r = 3 then ⟨kyOf idx, lt_of_le_of_lt ((hkyOf idx).trans (hm_le_N idx)) hN_lt⟩
      else if r = 4 then ⟨leftOffOf idx / 2 ^ w,
          Nat.div_lt_of_lt_mul (lt_of_le_of_lt (by have := hleftOff_ok idx; omega) hStot_lt_sq)⟩
      else ⟨leftOffOf idx % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩
    let flatHdrs : Mem (∑ j : Fin (L + 1), hdrSz j) w := concatBlocks hdrSz hdrBlock
    have hsumHdr_eq : U + N + ∑ j : Fin (L + 1), hdrSz j = hdrEnd := rfl
    let mem : Mem S_tot w := fun cell =>
      if h1 : cell.val < U then ⟨xRank ⟨cell.val, h1⟩, lt_of_le_of_lt (hxRank_le _) hN_lt⟩
      else if h2 : cell.val < U + N then ⟨ys ⟨cell.val - U, by omega⟩, hys_lt_w _⟩
      else if h3 : cell.val < hdrEnd then flatHdrs ⟨cell.val - (U + N), by omega⟩
      else if h4 : cell.val < hdrEnd + ∑ k : Fin Ktot, chunkSz k then
        flatChunks ⟨cell.val - hdrEnd, by omega⟩
      else ⟨0, Nat.two_pow_pos w⟩
    have hmem_xRank : ∀ qx : Fin U, (mem ⟨qx.val, by have := qx.isLt; omega⟩).val = xRank qx := by
      intro qx; dsimp only [mem]; simp only [qx.isLt, ↓reduceDIte]
    have hmem_ys : ∀ i : Fin N, (mem ⟨U + i.val, by have := i.isLt; omega⟩).val = ys i := by
      intro i; dsimp only [mem]
      have h1 : ¬ U + i.val < U := by omega
      have h2 : U + i.val < U + N := by have := i.isLt; omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg ys (Fin.ext (by dsimp only; omega))
    have hmem_hdr : ∀ (j : Fin (L + 1)) (i : Fin (levelStrips N w j.val)) (r : ℕ) (hr : r < 6),
        let hBase := levelHdrOff U N w j + 6 * i.val
        have hlt : hBase + r < S_tot := by
          have hbo := blockOffset_add_le (levelHdrSz N w) j
          have hhd := hhdr_le_Stot
          dsimp only [hBase]
          rw [levelHdrOff_eq]
          rw [levelHdrSz_eq] at hbo
          rw [totalHdrEnd_eq] at hhd
          have := i.isLt; omega
        mem ⟨hBase + r, hlt⟩ =
          hdrBlock j ⟨6 * i.val + r, by
            dsimp only [hdrSz]; rw [levelHdrSz_eq]; have := i.isLt; omega⟩ := by
      intro j i r hr hBase hlt
      have hbo := blockOffset_add_le (levelHdrSz N w) j
      have h1 : ¬ hBase + r < U := by dsimp only [hBase]; rw [levelHdrOff_eq]; omega
      have h2 : ¬ hBase + r < U + N := by dsimp only [hBase]; rw [levelHdrOff_eq]; omega
      have h3 : hBase + r < hdrEnd := by
        dsimp only [hBase, hdrEnd]
        rw [levelHdrOff_eq, totalHdrEnd_eq]
        rw [levelHdrSz_eq] at hbo
        have := i.isLt; omega
      dsimp only [mem]
      simp only [h1, h2, h3, ↓reduceDIte]
      have hidx : (⟨hBase + r - (U + N), by omega⟩ : Fin (∑ j : Fin (L + 1), hdrSz j)) =
          ⟨blockOffset hdrSz j + (6 * i.val + r), by
            dsimp only [hdrSz, L]
            rw [levelHdrSz_eq] at hbo
            have := i.isLt; omega⟩ :=
        Fin.ext (by dsimp only [hBase, hdrSz]; rw [levelHdrOff_eq]; omega)
      rw [hidx]
      exact concatBlocks_apply hdrSz hdrBlock j ⟨6 * i.val + r, by
        dsimp only [hdrSz]; rw [levelHdrSz_eq]; have := i.isLt; omega⟩
    have hmem_hdr_vals : ∀ (j : Fin (L + 1)) (i : Fin (levelStrips N w j.val)),
        let idx : Idx := ⟨j, i⟩
        let hBase := levelHdrOff U N w j + 6 * i.val
        have hhB : hBase + 6 ≤ S_tot := by
          have hbo := blockOffset_add_le (levelHdrSz N w) j
          have hhd := hhdr_le_Stot
          dsimp only [hBase]
          rw [levelHdrOff_eq]
          rw [levelHdrSz_eq] at hbo
          rw [totalHdrEnd_eq] at hhd
          have := i.isLt; omega
        (mem ⟨hBase, by omega⟩).val = stripYCap ys cs U (scaleT w j.val) (sOf idx) ∧
        (mem ⟨hBase + 1, by omega⟩).val = mLOf idx ∧
        (mem ⟨hBase + 2, by omega⟩).val = d'Of idx ∧
        (mem ⟨hBase + 3, by omega⟩).val = kyOf idx ∧
        (mem ⟨hBase + 4, by omega⟩).val * 2 ^ w + (mem ⟨hBase + 5, by omega⟩).val =
          leftOffOf idx := by
      intro j i idx hBase hhB
      have hread : ∀ r (hr : r < 6), mem ⟨hBase + r, by omega⟩ =
          hdrBlock j ⟨6 * i.val + r, by
            dsimp only [hdrSz]; rw [levelHdrSz_eq]; have := i.isLt; omega⟩ :=
        fun r hr => hmem_hdr j i r hr
      have h0 := congrArg Fin.val (hread 0 (by decide))
      have h1 := congrArg Fin.val (hread 1 (by decide))
      have h2 := congrArg Fin.val (hread 2 (by decide))
      have h3 := congrArg Fin.val (hread 3 (by decide))
      have h4 := congrArg Fin.val (hread 4 (by decide))
      have h5 := congrArg Fin.val (hread 5 (by decide))
      have hdiv : ∀ r < 6, (6 * i.val + r) / 6 = i.val := fun r hr => by omega
      have hmod : ∀ r < 6, (6 * i.val + r) % 6 = r := fun r hr => by omega
      have hidx_eq : ∀ r (hr : r < 6),
          (⟨(6 * i.val + r) / 6, by omega⟩ : Fin (levelStrips N w j.val)) = i :=
        fun r hr => Fin.ext (hdiv r hr)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [Nat.add_zero] using h0.trans (by
          dsimp only [hdrBlock]
          simp only [hmod 0 (by decide), ↓reduceIte, hidx_eq 0 (by decide)]; rfl)
      · exact h1.trans (by
          dsimp only [hdrBlock]
          simp only [hmod 1 (by decide), show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
            hidx_eq 1 (by decide)]; rfl)
      · exact h2.trans (by
          dsimp only [hdrBlock]
          simp only [hmod 2 (by decide), show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ↓reduceIte, hidx_eq 2 (by decide)]; rfl)
      · exact h3.trans (by
          dsimp only [hdrBlock]
          simp only [hmod 3 (by decide), show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hidx_eq 3 (by decide)]; rfl)
      · rw [h4, h5]
        dsimp only [hdrBlock]
        simp only [hmod 4 (by decide), hmod 5 (by decide),
          show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
          show (4 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
          show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
          ↓reduceIte, hidx_eq 4 (by decide), hidx_eq 5 (by decide)]
        have hdm := Nat.div_add_mod (leftOffOf idx) (2 ^ w)
        rw [Nat.mul_comm] at hdm
        exact hdm
    have hmem_chunk : ∀ (idx : Idx)
        (p : Fin (mLOf idx + stripColoredDomSpace (mOf idx) w B useFusion)),
        mem ⟨leftOffOf idx + p.val, by have := hleftOff_ok idx; have := p.isLt; omega⟩ =
          chunkMem (idxEquiv idx) ⟨p.val, by dsimp only [chunkSz]; simp⟩ := by
      intro idx p
      have hbo := blockOffset_add_le chunkSz (idxEquiv idx)
      have hcsz : chunkSz (idxEquiv idx) =
          mLOf idx + stripColoredDomSpace (mOf idx) w B useFusion := by
        dsimp only [chunkSz]; simp
      have h1 : ¬ leftOffOf idx + p.val < U := by
        dsimp only [leftOffOf, hdrEnd]; rw [totalHdrEnd_eq]; omega
      have h2 : ¬ leftOffOf idx + p.val < U + N := by
        dsimp only [leftOffOf, hdrEnd]; rw [totalHdrEnd_eq]; omega
      have h3 : ¬ leftOffOf idx + p.val < hdrEnd := by dsimp only [leftOffOf]; omega
      have h4 : leftOffOf idx + p.val < hdrEnd + ∑ k : Fin Ktot, chunkSz k := by
        dsimp only [leftOffOf]; have := p.isLt; omega
      dsimp only [mem]
      simp only [h1, h2, h3, h4, ↓reduceDIte]
      have hidx : (⟨leftOffOf idx + p.val - hdrEnd, by omega⟩ : Fin (∑ k : Fin Ktot, chunkSz k)) =
          ⟨blockOffset chunkSz (idxEquiv idx) + p.val, by have := p.isLt; omega⟩ :=
        Fin.ext (by dsimp only [leftOffOf]; omega)
      rw [hidx]
      exact concatBlocks_apply chunkSz chunkMem (idxEquiv idx) ⟨p.val, by rw [hcsz]; exact p.isLt⟩
    have hmem_leftY : ∀ (idx : Idx) (p : Fin (mLOf idx)),
        (mem ⟨leftOffOf idx + p.val, by have := hleftOff_ok idx; have := p.isLt; omega⟩).val =
          leftYs idx p := by
      intro idx p
      have h1 := hmem_chunk idx ⟨p.val, by have := p.isLt; omega⟩
      have hleft_aux : ∀ (idx' : Idx) (hEq : idx' = idx),
          (concatMem
            (fun q : Fin (mLOf idx') =>
              (⟨leftYs idx' q, lt_trans (hleftY_lt idx' q)
                (lt_of_le_of_lt (stripYCap_le_U ys cs hys_lt_U) hU_lt)⟩ : Fin (2 ^ w)))
            (memStripOf idx') ⟨p.val, by subst hEq; omega⟩).val = leftYs idx p := by
        rintro idx' rfl
        simpa only [Nat.zero_add] using congrArg Fin.val (concatMem_left _ _ p)
      exact (congrArg Fin.val h1).trans (hleft_aux (idxEquiv.symm (idxEquiv idx))
        (idxEquiv.symm_apply_apply idx))
    have hmem_strip : ∀ (idx : Idx) (p : Fin (stripColoredDomSpace (mOf idx) w B useFusion)),
        mem ⟨leftOffOf idx + mLOf idx + p.val, by have := hleftOff_ok idx; have := p.isLt; omega⟩ =
          memStripOf idx p := by
      intro idx p
      have hidx_eq : (⟨leftOffOf idx + mLOf idx + p.val,
            by have := hleftOff_ok idx; have := p.isLt; omega⟩ : Fin S_tot) =
          ⟨leftOffOf idx + (mLOf idx + p.val),
            by have := hleftOff_ok idx; have := p.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx_eq]
      have h1 := hmem_chunk idx ⟨mLOf idx + p.val, by have := p.isLt; omega⟩
      have hstrip_aux : ∀ (idx' : Idx) (hEq : idx' = idx),
          concatMem
            (fun q : Fin (mLOf idx') =>
              (⟨leftYs idx' q, lt_trans (hleftY_lt idx' q)
                (lt_of_le_of_lt (stripYCap_le_U ys cs hys_lt_U) hU_lt)⟩ : Fin (2 ^ w)))
            (memStripOf idx') ⟨mLOf idx + p.val, by subst hEq; omega⟩ = memStripOf idx p := by
        rintro idx' rfl
        exact concatMem_right _ _ p
      exact h1.trans (hstrip_aux (idxEquiv.symm (idxEquiv idx)) (idxEquiv.symm_apply_apply idx))
    -- Simultaneous exactness & probe-bound induction on `multiScaleLoop`
    have hloop_spec : ∀ q : Fin U × Fin U,
        let rx := xRank q.1
        let ans := coloredDomRankCount ys cs rx q.2.val
        let stripIdx (j : Fin (L + 1)) : Fin (levelStrips N w j.val) :=
          ⟨if rx < N then rx / scaleT w j.val ^ 2 else levelStrips N w j.val - 1, by
            have hKpos : 0 < levelStrips N w j.val := levelStrips_pos hNpos hw
            split_ifs with hrx
            · have hK_ge : N ≤ levelStrips N w j.val * scaleT w j.val ^ 2 := levelStrips_mul_ge hw
              exact Nat.div_lt_of_lt_mul (by
                have : rx < levelStrips N w j.val * scaleT w j.val ^ 2 := lt_of_lt_of_le hrx hK_ge
                linarith [mul_comm (levelStrips N w j.val) (scaleT w j.val ^ 2)])
            · omega⟩
        ∀ (j : ℕ) (hj : j ≤ L),
          (∀ (r : ℕ) (hr : r < j),
            stripYCap ys cs U (scaleT w r)
              (sOf ⟨⟨r, by omega⟩, stripIdx ⟨r, by omega⟩⟩) ≤ q.2.val) →
          (multiScaleLoop useFusion hw hNpos hhdr_le_Stot qStripFix rx q.2.val j
              (by omega)).eval mem = ans ∧
          j + (multiScaleLoop useFusion hw hNpos hhdr_le_Stot qStripFix rx q.2.val j
              (by omega)).probes mem ≤ 4095 * (Nat.log w (ans + 2) + 1) := by
      intro q rx ans stripIdx
      have hrx_le : rx ≤ N := hxRank_le q.1
      have hrx_in_strip : ∀ jFin : Fin (L + 1),
          sOf ⟨jFin, stripIdx jFin⟩ ≤ rx ∧
          rx ≤ sOf ⟨jFin, stripIdx jFin⟩ + d'Of ⟨jFin, stripIdx jFin⟩ := by
        intro jFin
        let W := scaleT w jFin.val ^ 2
        let K := levelStrips N w jFin.val
        have hWpos : 0 < W := Nat.pow_pos (Nat.pow_pos (by omega))
        have hKpos : 0 < K := levelStrips_pos hNpos hw
        dsimp only [sOf, d'Of, sNextOf, stripIdx]
        split_ifs with hrx
        · have hdm := Nat.div_add_mod rx W
          have hml := Nat.mod_lt rx hWpos
          have hcomm : W * (rx / W) = (rx / W) * W := Nat.mul_comm _ _
          have h1 : (rx / W) * W ≤ rx := Nat.div_mul_le_self rx W
          have h2 : rx ≤ (rx / W + 1) * W := by rw [Nat.add_mul, one_mul]; omega
          have hmin : rx ≤ min N ((rx / W + 1) * W) := le_min hrx.le h2
          dsimp only [W] at h1 hmin ⊢
          omega
        · have hrxN : rx = N := by omega
          have hsub : K - 1 ≤ N / W := levelStrips_sub_one_le (N := N) (w := w) (j := jFin.val) hw
          have h1 : (K - 1) * W ≤ N :=
            (Nat.mul_le_mul_right W hsub).trans (Nat.div_mul_le_self N W)
          have hKW : N ≤ K * W := levelStrips_mul_ge hw
          have hK1 : K - 1 + 1 = K := by omega
          change (K - 1) * W ≤ rx ∧ rx ≤ (K - 1) * W + (min N ((K - 1 + 1) * W) - (K - 1) * W)
          rw [hK1, min_eq_left hKW]
          omega
      have hstop : ∀ (j : ℕ) (hj : j ≤ L),
          (∀ (r : ℕ) (hr : r < j),
            stripYCap ys cs U (scaleT w r)
              (sOf ⟨⟨r, by omega⟩, stripIdx ⟨r, by omega⟩⟩) ≤ q.2.val) →
          q.2.val < stripYCap ys cs U (scaleT w j)
            (sOf ⟨⟨j, by omega⟩, stripIdx ⟨j, by omega⟩⟩) →
          (multiScaleLoop useFusion hw hNpos hhdr_le_Stot qStripFix rx q.2.val j
              (by omega)).eval mem = ans ∧
          j + (multiScaleLoop useFusion hw hNpos hhdr_le_Stot qStripFix rx q.2.val j
              (by omega)).probes mem ≤ 4095 * (Nat.log w (ans + 2) + 1) := by
        intro j hj hprev hqy_lt
        let jFin : Fin (L + 1) := ⟨j, by omega⟩
        let idx : Idx := ⟨jFin, stripIdx jFin⟩
        have hhdrV := hmem_hdr_vals jFin (stripIdx jFin)
        have hrx_st := hrx_in_strip jFin
        have hhB : levelHdrOff U N w jFin + 6 * (stripIdx jFin).val + 6 ≤ S_tot := by
          have hbo := blockOffset_add_le (levelHdrSz N w) jFin
          have hhd := hhdr_le_Stot
          rw [levelHdrOff_eq]
          rw [levelHdrSz_eq] at hbo
          rw [totalHdrEnd_eq] at hhd
          have := (stripIdx jFin).isLt; omega
        have hok : mOf idx + 1 < 2 ^ w ∧ kyOf idx ≤ mOf idx ∧ mOf idx ≤ 2 * scaleT w j ^ 2 ∧
            leftOffOf idx + mLOf idx + stripColoredDomSpace (mOf idx) w B useFusion ≤ S_tot ∧
            leftOffOf idx + mLOf idx ≤ S_tot ∧ U + sOf idx + d'Of idx ≤ S_tot :=
          ⟨by have := hm_le_N idx; omega, hkyOf idx, hm_le_2t2 idx,
            by have := hleftOff_ok idx; omega, by have := hleftOff_ok idx; omega,
            by have := hs_le_N idx; omega⟩
        have hstep := multiScaleLoop_step_stop useFusion hw hNpos hhdr_le_Stot qStripFix mem rx
          q.2.val j hj (stripYCap ys cs U (scaleT w j) (sOf idx)) (mLOf idx) (d'Of idx)
          (kyOf idx) (leftOffOf idx) hhB hhdrV.1 hhdrV.2.1 hhdrV.2.2.1 hhdrV.2.2.2.1
          hhdrV.2.2.2.2 hqy_lt hok
        let readY : Fin (mOf idx) → ProbeTree S_tot w ℕ := fun p =>
          if hp : p.val < mLOf idx then
            (ProbeTree.read ⟨leftOffOf idx + p.val, by have := hleftOff_ok idx; omega⟩) >>=
              fun wd => pure wd.val
          else
            (ProbeTree.read ⟨U + sOf idx + (p.val - mLOf idx), by
              have := hs_le_N idx; have := p.isLt; dsimp only [mOf] at this; omega⟩) >>=
              fun wd => pure wd.val
        have hroY : ∀ p, IsReadOnly (readY p) := fun p => by
          dsimp only [readY]; split_ifs <;>
            exact isReadOnly_bind (isReadOnly_read _) fun _ => isReadOnly_pure _
        have hprY : ∀ p, (readY p).probes mem ≤ 1 := fun p => by
          dsimp only [readY]; split_ifs <;> simp
        have hevY : ∀ p, (readY p).eval mem = stripYs idx p := fun p => by
          rw [hstripY_eq idx p]
          dsimp only [readY]
          split_ifs with hp
          · rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read,
              ProbeTree.eval_pure]
            exact hmem_leftY idx ⟨p.val, hp⟩
          · rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read,
              ProbeTree.eval_pure]
            have hidxY : (⟨U + sOf idx + (p.val - mLOf idx), by
                have := hs_le_N idx; have := p.isLt
                dsimp only [mOf] at this; omega⟩ : Fin S_tot) =
                ⟨U + (sOf idx + (p.val - mLOf idx)), by
                  have := hs_le_N idx; have := p.isLt; dsimp only [mOf] at this; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidxY]
            exact hmem_ys ⟨sOf idx + (p.val - mLOf idx), by
              have := hs_le_N idx; have := p.isLt; dsimp only [mOf] at this; omega⟩
        have h2j_bound : j + 6 + 1350 * 2 ^ j ≤ 4095 * (Nat.log w (ans + 2) + 1) := by
          have hj_le_2j : j ≤ 2 ^ j := Nat.lt_two_pow_self.le
          have h1_le_2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          by_cases hj0 : j = 0
          · subst hj0; simp; omega
          · have hprev1 := hprev (j - 1) (by omega)
            have hrx1 := (hrx_in_strip ⟨j - 1, by omega⟩).1
            have hans_gt : scaleT w (j - 1) < ans :=
              stripYCap_above ys cs q.2.isLt hprev1 hrx1
            have hlog_ge : 2 ^ (j - 1) ≤ Nat.log w (ans + 2) := by
              have hle : w ^ (2 ^ (j - 1)) ≤ ans + 2 := by rw [scaleT_eq] at hans_gt; omega
              have h1 := Nat.log_mono_right (b := w) hle
              rwa [Nat.log_pow (by omega : 1 < w)] at h1
            have h2j_eq : 2 ^ j = 2 * 2 ^ (j - 1) := by
              have : j = (j - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ']
            omega
        constructor
        · exact hstep.1.trans ((hstripEval idx (leftOffOf idx + mLOf idx) hok.2.2.2.1 mem readY
            hroY hevY (hmem_strip idx) (mLOf idx + (rx - sOf idx)) q.2.val
            (by dsimp only [mOf, idx] at hrx_st ⊢; omega) (q.2.isLt.trans hU_lt)).trans
            (hstrip_exact idx rx q.2.val hrx_st.1 hrx_st.2 hqy_lt))
        · have hpS := hprStrip (leftOffOf idx + mLOf idx) (mOf idx) (kyOf idx) hok.1 hok.2.1
            hok.2.2.2.1 mem readY (mLOf idx + (rx - sOf idx)) q.2.val hroY hprY
          have hp1350 := stripProbes_le_1350_pow useFusion hw hcfg (hm_le_2t2 idx)
          rw [hstep.2]
          dsimp only [qStripFix, mOf, sOf, readY, idx, jFin, stripIdx] at hpS hp1350 ⊢
          omega
      intro j
      induction hk : L - j generalizing j with
      | zero =>
        intro hj hprev
        have hjEq : j = L := by omega
        have hyCap_U : stripYCap ys cs U (scaleT w j)
            (sOf ⟨⟨j, by omega⟩, stripIdx ⟨j, by omega⟩⟩) = U :=
          stripYCap_eq_U_of_ge ys cs (hjEq ▸ (topLevel_spec hw hN_lt).2.1)
        exact hstop j hj hprev (by rw [hyCap_U]; exact q.2.isLt)
      | succ k ih =>
        intro hj hprev
        let jFin : Fin (L + 1) := ⟨j, by omega⟩
        let idx : Idx := ⟨jFin, stripIdx jFin⟩
        by_cases hqy_lt : q.2.val < stripYCap ys cs U (scaleT w j) (sOf idx)
        · exact hstop j hj hprev hqy_lt
        · have hhdrV := hmem_hdr_vals jFin (stripIdx jFin)
          have hhB : levelHdrOff U N w jFin + 6 * (stripIdx jFin).val + 6 ≤ S_tot := by
            have hbo := blockOffset_add_le (levelHdrSz N w) jFin
            have hhd := hhdr_le_Stot
            rw [levelHdrOff_eq]
            rw [levelHdrSz_eq] at hbo
            rw [totalHdrEnd_eq] at hhd
            have := (stripIdx jFin).isLt; omega
          have hadv := multiScaleLoop_step_advance useFusion hw hNpos hhdr_le_Stot qStripFix mem rx
            q.2.val j hj (stripYCap ys cs U (scaleT w j) (sOf idx)) hhB hhdrV.1 (not_lt.mp hqy_lt)
          have hprev' : ∀ (r : ℕ) (hr : r < j + 1),
              stripYCap ys cs U (scaleT w r)
                (sOf ⟨⟨r, by omega⟩, stripIdx ⟨r, by omega⟩⟩) ≤ q.2.val := by
            intro r hr
            by_cases hlt_r : r < j
            · exact hprev r hlt_r
            · have hrj : r = j := by omega
              subst hrj
              exact not_lt.mp hqy_lt
          have hrec := ih (j + 1) (by omega) (by omega) hprev'
          rw [hadv.1, hadv.2]
          exact ⟨hrec.1, by omega⟩
    refine ⟨mem, fun q => ?_, fun q => ?_⟩
    · dsimp only [qTree]
      rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read, hmem_xRank q.1,
        hdom_eq_rank q]
      exact (hloop_spec q 0 (Nat.zero_le L) (fun r hr => by omega)).1
    · dsimp only [qTree]
      rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read,
        ProbeTree.eval_read, hmem_xRank q.1, hdom_eq_rank q]
      have hpr := (hloop_spec q 0 (Nat.zero_le L) (fun r hr => by omega)).2
      omega
  choose preprocess hpre_eval hpre_probes using henc_ex
  let sch : StaticCellProbeScheme {S : Finset (Fin U × Fin U × Fin n) // S.card ≤ N}
      (Fin U × Fin U) ℕ :=
    ⟨S_tot, w, preprocess, qTree⟩
  exact ⟨sch, rfl, le_rfl,
    fun q => isReadOnly_bind (isReadOnly_read _) fun rxW =>
      isReadOnly_multiScaleLoop useFusion hw hNpos hhdr_le_Stot qStripFix
        (fun stripOff m k_y hm hky hst readY rx qy hro =>
          hroStrip stripOff m k_y hm hky hst readY rx qy hro)
        rxW.val q.2.val 0 (Nat.zero_le _),
    fun S q => (sch.answer_eq S q).symm ▸ hpre_eval S q,
    fun S q => (sch.queryProbes_eq S q).symm ▸ hpre_probes S q⟩

end Papers.arxiv_2601_09489
