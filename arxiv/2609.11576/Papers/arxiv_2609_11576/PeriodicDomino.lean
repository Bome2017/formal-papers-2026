module

public import Papers.arxiv_2609_11576.PeriodicDominoDefs
public import Papers.arxiv_2609_11576.PeriodicDominoFwd

import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Pawlowski, "Medvedev Logic is Not
   Decidable. It is π01 -complete. Who Would Have Guessed?", arXiv:2609.11576 (v1),
   https://arxiv.org/abs/2609.11576v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_11576/README.md.
-/

/-!
# Effective Periodic Domino Theorem (`thm:import`)

Proves the backward direction (`tm0_eval_nil_dom_of_tilesTorus`) and the complete equivalence
(`tm0_eval_nil_dom_iff_tilesTorus`, `\label{thm:import}` of `arXiv:2609.11576v1`) under standard
Lean axioms: a deterministic `Turing.TM0` machine `M` halts on the empty input `[]` if and only
if `tm0EmptyWang M` admits a finite torus tiling.

## Main declarations

- `Papers.arxiv_2609_11576.tm0_eval_nil_dom_of_tilesTorus`: any finite torus tiling of
  `tm0EmptyWang M` witnesses halting of `M` on `[]`.
- `Papers.arxiv_2609_11576.tm0_eval_nil_dom_iff_tilesTorus`: `(TM0.eval M []).Dom ↔
  TilesTorus (tm0EmptyWang M)`.
-/

public section

namespace Papers.arxiv_2609_11576

open SymbolicDynamics.FullShift Turing

/-! ### Backward Direction: Torus Tiling Implies Halting -/

section BackwardDomino

private lemma three_pow_odd_bwd (h : ℕ) : 3 ^ h % 2 = 1 := by
  induction h with
  | zero => decide
  | succ h ih => omega

private lemma half_bound_ge_bwd {t : ℕ} (ht : 1 ≤ t) : t + 2 ≤ (3 ^ (t + 1) - 1) / 2 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht'
    · decide
    · have := ih ht'
      have hp : 3 ^ (t + 1) ≥ 9 := by
        have h2 : 2 ≤ t + 1 := by omega
        calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ (t + 1) := Nat.pow_le_pow_right (by decide) h2
      have hpow : 3 ^ (t + 1 + 1) = 3 * 3 ^ (t + 1) := by ring
      omega

private lemma isInitRow_const {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ} {m n : ℕ}
    {τ : ZMod m × ZMod n → PeriodicDominoTile Γ Λ}
    (hτ : IsTorusTiling (tm0EmptyWang M) τ) (i : ZMod m) (j : ZMod n) :
    (τ (i, j)).isInitRow = (τ (0, j)).isInitRow := by
  have hm : 0 < m := (isTorusTiling_iff.mp hτ).1
  have : NeZero m := ⟨hm.ne'⟩
  have hstep : ∀ x : ZMod m, (τ (x, j)).isInitRow = (τ (x + 1, j)).isInitRow := fun x ↦ by
    have hh := ((isTorusTiling_iff.mp hτ).2.2 x j).1
    rw [mem_tm0EmptyWang_horiz] at hh
    exact (horizRel_props hh).2.2.2.2.1
  have hind : ∀ k : ℕ, (τ ((k : ZMod m), j)).isInitRow = (τ (0, j)).isInitRow := fun k ↦ by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ, ← hstep (k : ZMod m), ih]
  have hi : ((i.val : ℕ) : ZMod m) = i := ZMod.natCast_zmod_val i
  rw [← hi]
  exact hind i.val

private lemma exists_isInitRow {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ} {m n : ℕ}
    {τ : ZMod m × ZMod n → PeriodicDominoTile Γ Λ}
    (hτ : IsTorusTiling (tm0EmptyWang M) τ) :
    ∃ j₀ : ZMod n, (τ (0, j₀)).isInitRow = true := by
  by_contra hno
  push Not at hno
  have hfalse : ∀ i j, (τ (i, j)).isInitRow = false := fun i j ↦ by
    rw [isInitRow_const hτ i j]
    exact Bool.eq_false_iff.mpr (hno j)
  let x : (ℤ × ℤ) → KariTile := fun u ↦ (τ ((u.1 : ZMod m), (u.2 : ZMod n))).kari
  have hx : x ∈ kariSubshift := by
    rw [mem_kariSubshift_iff, isKariTiling_iff]
    rintro ⟨a, b⟩
    have ha : ((a + 1 : ℤ) : ZMod m) = (a : ZMod m) + 1 := by push_cast; rfl
    have hb : ((b + 1 : ℤ) : ZMod n) = (b : ZMod n) + 1 := by push_cast; rfl
    have hcell := (isTorusTiling_iff.mp hτ).2.2 (a : ZMod m) (b : ZMod n)
    have hh := horizRel_props (mem_tm0EmptyWang_horiz M _ _ |>.mp hcell.1)
    have hv := vertRel_step_props (mem_tm0EmptyWang_vert M _ _ |>.mp hcell.2)
      (hfalse (a : ZMod m) ((b : ZMod n) + 1))
    refine ⟨?_, ?_⟩
    · simp only [KariTile.hMatch_iff, x, Prod.fst_add, Prod.snd_add, add_zero, ha]
      exact ⟨hh.2.2.1, hh.2.2.2.1⟩
    · simp only [KariTile.vMatch_iff, x, Prod.fst_add, Prod.snd_add, add_zero, hb]
      exact hv.1
  have hm : 0 < m := (isTorusTiling_iff.mp hτ).1
  have hfix : SymbolicDynamics.FullShift.shift ((m : ℤ), (0 : ℤ)) x = x := by
    funext ⟨a, b⟩
    simp only [SymbolicDynamics.FullShift.shift_apply, x, Prod.fst_add, Prod.snd_add,
      Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_add]
  have h0 := kariSubshift_stronglyAperiodic hx hfix
  have hm0 : (m : ℤ) = 0 := congrArg Prod.fst h0
  omega

private lemma colVal_general_lt {Γ Λ : Type*} {m n : ℕ}
    (τ : ZMod m × ZMod n → PeriodicDominoTile Γ Λ) (i : ZMod m) (j₀ : ZMod n) (k : ℕ) :
    (∑ r ∈ Finset.range k, (τ (i, j₀ + r)).digit.1 * 3 ^ r) < 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hd : (τ (i, j₀ + k)).digit.1 < 3 := (τ (i, j₀ + k)).digit.isLt
    have h1 : (∑ r ∈ Finset.range k, (τ (i, j₀ + r)).digit.1 * 3 ^ r) +
        (τ (i, j₀ + k)).digit.1 * 3 ^ k < 3 ^ k + (τ (i, j₀ + k)).digit.1 * 3 ^ k :=
      Nat.add_lt_add_right ih _
    have h2 : 3 ^ k + (τ (i, j₀ + k)).digit.1 * 3 ^ k ≤ 3 ^ k + 2 * 3 ^ k :=
      Nat.add_le_add_left (Nat.mul_le_mul_right (3 ^ k) (by omega)) _
    have hpow : 3 ^ k + 2 * 3 ^ k = 3 ^ (k + 1) := by ring
    omega

private lemma bwd_block_props {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ} {m n : ℕ}
    {τ : ZMod m × ZMod n → PeriodicDominoTile Γ Λ}
    (hτ : IsTorusTiling (tm0EmptyWang M) τ) {j₀ : ZMod n}
    (hj₀ : (τ (0, j₀)).isInitRow = true)
    {h : ℕ} (hh1 : 1 ≤ h)
    (hh_top : (τ (0, j₀ + h)).isInitRow = true)
    (hh_mid : ∀ r, 0 < r → r < h → (τ (0, j₀ + r)).isInitRow = false) :
    (∀ i : ZMod m, ∀ r < h, (τ (i, j₀ + r)).isLastCol = (τ (i, j₀)).isLastCol) ∧
    (∀ i : ZMod m, ∀ k, 1 ≤ k → k ≤ h →
      (∑ r ∈ Finset.range k, (τ (i, j₀ + r)).digit.1 * 3 ^ r) + 1 =
        (∑ r ∈ Finset.range k, (τ (i + 1, j₀ + r)).digit.1 * 3 ^ r) +
          (τ (i, j₀ + ((k - 1 : ℕ) : ZMod n))).carryOut.toNat * 3 ^ k) ∧
    (∀ i : ZMod m,
      (∑ r ∈ Finset.range h, (τ (i, j₀ + r)).digit.1 * 3 ^ r) + 1 =
        (∑ r ∈ Finset.range h, (τ (i + 1, j₀ + r)).digit.1 * 3 ^ r) +
          (τ (i, j₀)).isLastCol.toNat * 3 ^ h) := by
  have hvalid : ∀ i j, tileValid M (τ (i, j)) = true := fun i j ↦ by
    have hh := (mem_tm0EmptyWang_horiz M _ _).mp ((isTorusTiling_iff.mp hτ).2.2 i j).1
    exact (horizRel_props hh).1
  have hnextd : ∀ i j, (τ (i, j)).nextDigit = (τ (i + 1, j)).digit := fun i j ↦ by
    have hh := (mem_tm0EmptyWang_horiz M _ _).mp ((isTorusTiling_iff.mp hτ).2.2 i j).1
    exact (horizRel_props hh).2.2.2.2.2.1
  have hlast_eq : ∀ i : ZMod m, ∀ r < h, (τ (i, j₀ + r)).isLastCol = (τ (i, j₀)).isLastCol := by
    intro i r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hv := (mem_tm0EmptyWang_vert M _ _).mp ((isTorusTiling_iff.mp hτ).2.2 i (j₀ + r)).2
      have hmid : (τ (i, j₀ + r + 1)).isInitRow = false := by
        have heq : j₀ + (r : ZMod n) + 1 = j₀ + ((r + 1 : ℕ) : ZMod n) := by
          rw [add_assoc, Nat.cast_succ]
        rw [heq, isInitRow_const hτ]
        exact hh_mid (r + 1) (Nat.succ_pos r) hr
      have hvs := vertRel_step_props hv hmid
      rw [Nat.cast_succ, ← add_assoc, ← hvs.2.2.1, ih (Nat.lt_of_succ_lt hr)]
  have hsum : ∀ i : ZMod m, ∀ k, 1 ≤ k → k ≤ h →
      (∑ r ∈ Finset.range k, (τ (i, j₀ + r)).digit.1 * 3 ^ r) + 1 =
        (∑ r ∈ Finset.range k, (τ (i + 1, j₀ + r)).digit.1 * 3 ^ r) +
          (τ (i, j₀ + ((k - 1 : ℕ) : ZMod n))).carryOut.toNat * 3 ^ k := by
    intro i k hk1 hkh
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hi0 : (τ (i, j₀)).isInitRow = true := by rw [isInitRow_const hτ]; exact hj₀
        have hv0 := tileValid_initRow (hvalid i j₀) hi0
        have hd0 := tileValid_digit_law (hvalid i j₀)
        rw [hv0.1, hnextd i j₀] at hd0
        simp only [Bool.toNat_true] at hd0
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.cast_zero, add_zero, pow_zero,
          mul_one, Nat.sub_self, pow_one]
        omega
      · have ih' := ih hkpos (Nat.le_of_succ_le hkh)
        have hmid : (τ (i, j₀ + k)).isInitRow = false := by
          rw [isInitRow_const hτ]; exact hh_mid k hkpos (lt_of_lt_of_le (Nat.lt_succ_self k) hkh)
        have hv := (mem_tm0EmptyWang_vert M _ _).mp
          ((isTorusTiling_iff.mp hτ).2.2 i (j₀ + ((k - 1 : ℕ) : ZMod n))).2
        have hjstep : j₀ + ((k - 1 : ℕ) : ZMod n) + 1 = j₀ + (k : ZMod n) := by
          have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
          calc j₀ + ((k - 1 : ℕ) : ZMod n) + 1
              = j₀ + ((k - 1 + 1 : ℕ) : ZMod n) := by push_cast; ring
            _ = j₀ + (k : ZMod n) := by rw [hsub]
        rw [hjstep] at hv
        have hvs := vertRel_step_props hv hmid
        have hcin_k : (τ (i, j₀ + k)).carryIn = (τ (i, j₀ + ((k - 1 : ℕ) : ZMod n))).carryOut :=
          hvs.2.1
        have hd_eq := tileValid_digit_law (hvalid i (j₀ + k))
        rw [hcin_k, hnextd] at hd_eq
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hksub : k + 1 - 1 = k := rfl
        have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := by ring
        rw [hksub, hpow]
        calc (∑ r ∈ Finset.range k, (τ (i, j₀ + r)).digit.1 * 3 ^ r) +
              (τ (i, j₀ + k)).digit.1 * 3 ^ k + 1
            = ((∑ r ∈ Finset.range k, (τ (i, j₀ + r)).digit.1 * 3 ^ r) + 1) +
                (τ (i, j₀ + k)).digit.1 * 3 ^ k := by ring
          _ = ((∑ r ∈ Finset.range k, (τ (i + 1, j₀ + r)).digit.1 * 3 ^ r) +
                (τ (i, j₀ + ((k - 1 : ℕ) : ZMod n))).carryOut.toNat * 3 ^ k) +
                (τ (i, j₀ + k)).digit.1 * 3 ^ k := by rw [ih']
          _ = (∑ r ∈ Finset.range k, (τ (i + 1, j₀ + r)).digit.1 * 3 ^ r) +
                ((τ (i, j₀ + k)).digit.1 +
                  (τ (i, j₀ + ((k - 1 : ℕ) : ZMod n))).carryOut.toNat) * 3 ^ k := by ring
          _ = (∑ r ∈ Finset.range k, (τ (i + 1, j₀ + r)).digit.1 * 3 ^ r) +
                ((τ (i + 1, j₀ + k)).digit.1 +
                  3 * (τ (i, j₀ + k)).carryOut.toNat) * 3 ^ k := by rw [hd_eq]
          _ = (∑ r ∈ Finset.range k, (τ (i + 1, j₀ + r)).digit.1 * 3 ^ r) +
                (τ (i + 1, j₀ + k)).digit.1 * 3 ^ k +
                (τ (i, j₀ + k)).carryOut.toNat * (3 ^ k * 3) := by ring
  refine ⟨hlast_eq, hsum, fun i ↦ ?_⟩
  have hs := hsum i h hh1 le_rfl
  have hv_top := (mem_tm0EmptyWang_vert M _ _).mp
    ((isTorusTiling_iff.mp hτ).2.2 i (j₀ + ((h - 1 : ℕ) : ZMod n))).2
  have hjstep : j₀ + ((h - 1 : ℕ) : ZMod n) + 1 = j₀ + (h : ZMod n) := by
    have hsub : h - 1 + 1 = h := Nat.sub_add_cancel hh1
    calc j₀ + ((h - 1 : ℕ) : ZMod n) + 1
        = j₀ + ((h - 1 + 1 : ℕ) : ZMod n) := by push_cast; ring
      _ = j₀ + (h : ZMod n) := by rw [hsub]
  have htop_i : (τ (i, j₀ + h)).isInitRow = true := by rw [isInitRow_const hτ]; exact hh_top
  rw [hjstep] at hv_top
  have hvi := vertRel_init_props hv_top htop_i
  rw [hvi.1, hlast_eq i (h - 1) (Nat.sub_lt hh1 Nat.one_pos)] at hs
  exact hs

private lemma bwd_simulate_rows {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ} {m n : ℕ}
    {τ : ZMod m × ZMod n → PeriodicDominoTile Γ Λ}
    (hτ : IsTorusTiling (tm0EmptyWang M) τ) {j₀ : ZMod n}
    (hj₀ : (τ (0, j₀)).isInitRow = true)
    {h : ℕ} (hh1 : 1 ≤ h)
    (hh_mid : ∀ r, 0 < r → r < h → (τ (0, j₀ + r)).isInitRow = false)
    (isBase : ZMod m → Prop) (i_any : ZMod m) (hi_any : isBase i_any)
    (W : ℕ) (hW_ge_h : h ≤ W) (h2W : 2 * W + 1 = 3 ^ h)
    (hisBase_shift : ∀ i : ZMod m, isBase i →
      isBase (i + ((3 ^ h : ℕ) : ZMod m)) ∧ isBase (i - ((3 ^ h : ℕ) : ZMod m)))
    (hprev_iff : ∀ i : ZMod m, ∀ r < h, (τ (i, j₀ + r)).prevIsLastCol = true ↔ isBase i)
    (hisBase_window : ∀ i : ZMod m, isBase i → ∀ d : ℤ, |d| ≤ (W : ℤ) →
      (isBase (i + (d : ZMod m)) ↔ d = 0))
    (hvalid : ∀ i j, tileValid M (τ (i, j)) = true)
    (hcell_nb : ∀ i j, (τ (i, j)).leftCell = (τ (i - 1, j)).centerCell ∧
      (τ (i, j)).rightCell = (τ (i + 1, j)).centerCell) :
    ∀ r < h,
      (∀ s < r, TM0.step M (runCfg M s) = some (runCfg M (s + 1))) ∧
      (∀ i₀ : ZMod m, isBase i₀ → ∀ d : ℤ, |d| ≤ (W : ℤ) →
        (τ (i₀ + (d : ZMod m), j₀ + (r : ZMod n))).centerCell =
          (if d = headPos M r then some (runCfg M r).q else none, tapeSnap M r d)) := by
  intro r hr
  induction r with
  | zero =>
    refine ⟨fun _ hs ↦ absurd hs (Nat.not_lt_zero _), fun i₀ hi₀ d hd ↦ ?_⟩
    have hinit : (τ (i₀ + (d : ZMod m), j₀)).isInitRow = true := by
      rw [isInitRow_const hτ]; exact hj₀
    have hc := (tileValid_initRow (hvalid (i₀ + (d : ZMod m)) j₀) hinit).2
    have hpr : (τ (i₀ + (d : ZMod m), j₀)).prevIsLastCol = true ↔ d = 0 := by
      have h0 := hprev_iff (i₀ + (d : ZMod m)) 0 hh1
      simp only [Nat.cast_zero, add_zero] at h0
      exact h0.trans (hisBase_window i₀ hi₀ d hd)
    have hpr_dec : (τ (i₀ + (d : ZMod m), j₀)).prevIsLastCol = decide (d = 0) :=
      Bool.eq_iff_iff.mpr (hpr.trans decide_eq_true_iff.symm)
    rw [hpr_dec] at hc
    simpa [runCfg_zero, TM0.init, headPos_zero, tapeSnap_zero] using hc
  | succ r ih =>
    obtain ⟨ih_steps, ih_cells⟩ := ih (Nat.lt_of_succ_lt hr)
    have hv_at : ∀ x : ZMod m,
        tmStepCell M (τ (x, j₀ + (r : ZMod n))).leftCell
          (τ (x, j₀ + (r : ZMod n))).centerCell
          (τ (x, j₀ + (r : ZMod n))).rightCell =
          some (τ (x, j₀ + ((r + 1 : ℕ) : ZMod n))).centerCell := fun x ↦ by
      have hv := (mem_tm0EmptyWang_vert M _ _).mp
        ((isTorusTiling_iff.mp hτ).2.2 x (j₀ + (r : ZMod n))).2
      have hinit : (τ (x, j₀ + (r : ZMod n) + 1)).isInitRow = false := by
        rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, isInitRow_const hτ]
        exact hh_mid (r + 1) (Nat.succ_pos r) hr
      have hvs := vertRel_step_props hv hinit
      simpa [add_assoc, Nat.cast_succ] using hvs.2.2.2
    have hp_r : |headPos M r| ≤ (r : ℤ) := headPos_abs_le M r
    have hr2_le_W : (r + 2 : ℤ) ≤ (W : ℤ) := by omega
    have hstep_r : TM0.step M (runCfg M r) = some (runCfg M (r + 1)) := by
      let xh := i_any + (headPos M r : ZMod m)
      have hv_h := hv_at xh
      have hc_h : (τ (xh, j₀ + (r : ZMod n))).centerCell =
          (some (runCfg M r).q, tapeSnap M r (headPos M r)) := by
        simpa [xh] using ih_cells i_any hi_any (headPos M r) (by omega)
      have hnth : tapeSnap M r (headPos M r) = (runCfg M r).Tape.head := by
        have := runCfg_tape_nth M ih_steps le_rfl (headPos M r)
        rw [sub_self, Tape.nth_zero] at this
        exact this.symm
      rw [hc_h, hnth, tmStepCell_def] at hv_h
      dsimp only at hv_h
      rcases hM : M (runCfg M r).q (runCfg M r).Tape.head with - | ⟨q', stmt⟩
      · rw [hM] at hv_h; cases hv_h
      · have hstep' : TM0.step M (runCfg M r) = some ⟨q', match stmt with
            | .move d => (runCfg M r).Tape.move d
            | .write a => (runCfg M r).Tape.write a⟩ := by
          cases stmt <;> simp [TM0.step, hM]
        have hr1 := runCfg_succ_of_step M hstep'
        rw [hr1]
        exact hstep'
    have hlt_r1 : ∀ s < r + 1, TM0.step M (runCfg M s) = some (runCfg M (s + 1)) := by
      intro s hs
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hs' | rfl
      · exact ih_steps s hs'
      · exact hstep_r
    refine ⟨hlt_r1, fun i₀ hi₀ d hd ↦ ?_⟩
    have hv_d := hv_at (i₀ + (d : ZMod m))
    obtain ⟨hl_eq, hr_eq⟩ := hcell_nb (i₀ + (d : ZMod m)) (j₀ + (r : ZMod n))
    rw [hl_eq, hr_eq] at hv_d
    have hM : ∃ q' stmt, M (runCfg M r).q (runCfg M r).Tape.head = some (q', stmt) := by
      rcases h : M (runCfg M r).q (runCfg M r).Tape.head with - | ⟨q', stmt⟩
      · simp [TM0.step, h] at hstep_r
      · exact ⟨q', stmt, rfl⟩
    rcases hM with ⟨q', stmt, hMq⟩
    have hq_succ : (runCfg M (r + 1)).q = q' := by
      simp only [TM0.step, hMq, Option.map_some] at hstep_r
      injection hstep_r with hcfg'
      rw [← hcfg']
    have hsnap_head : tapeSnap M r (headPos M r) = (runCfg M r).Tape.head := by
      have := runCfg_tape_nth M hlt_r1 (Nat.le_succ r) (headPos M r)
      rw [sub_self, Tape.nth_zero] at this
      exact this.symm
    have hcenter_d := ih_cells i₀ hi₀ d hd
    have hleft_d : (τ (i₀ + (d : ZMod m) - 1, j₀ + (r : ZMod n))).centerCell =
        (if d - 1 = headPos M r ∧ d ≠ -(W : ℤ) then some (runCfg M r).q else none,
          if d ≠ -(W : ℤ) then tapeSnap M r (d - 1) else default) := by
      by_cases hnegW : d = -(W : ℤ)
      · let i₁ : ZMod m := i₀ - ((3 ^ h : ℕ) : ZMod m)
        have hi₁ : isBase i₁ := (hisBase_shift i₀ hi₀).2
        have hsubW : i₀ + (d : ZMod m) - 1 = i₁ + ((W : ℤ) : ZMod m) := by
          have h2W' : (3 ^ h : ℤ) = 2 * (W : ℤ) + 1 := by exact_mod_cast h2W.symm
          have hsum : d - 1 = -((3 ^ h : ℕ) : ℤ) + (W : ℤ) := by omega
          have hcast : ((d - 1 : ℤ) : ZMod m) =
              -((3 ^ h : ℕ) : ZMod m) + ((W : ℤ) : ZMod m) := by
            rw [hsum]; push_cast; ring
          calc i₀ + (d : ZMod m) - 1 = i₀ + ((d - 1 : ℤ) : ZMod m) := by push_cast; ring
            _ = i₁ + ((W : ℤ) : ZMod m) := by rw [hcast]; dsimp only [i₁]; ring
        have hW_abs : |(W : ℤ)| ≤ (W : ℤ) := by rw [abs_of_nonneg (Int.natCast_nonneg W)]
        have hW_cell := ih_cells i₁ hi₁ (W : ℤ) hW_abs
        have hneW : (W : ℤ) ≠ headPos M r := by rw [abs_le] at hp_r; omega
        have hdefW : tapeSnap M r (W : ℤ) = default :=
          tapeSnap_eq_default_of_gt M r (by rw [abs_of_nonneg (Int.natCast_nonneg W)]; omega)
        rw [hsubW, hW_cell, ite_eq_right hneW, hdefW, ite_eq_right (fun hc ↦ hc.2 hnegW),
          ite_eq_right (fun hc ↦ hc hnegW)]
      · have hd1 : |d - 1| ≤ (W : ℤ) := by rw [abs_le] at hd ⊢; omega
        have hcast : i₀ + (d : ZMod m) - 1 = i₀ + ((d - 1 : ℤ) : ZMod m) := by push_cast; ring
        have hc_iff : (d - 1 = headPos M r ∧ d ≠ -(W : ℤ)) ↔ d - 1 = headPos M r :=
          and_iff_left hnegW
        rw [hcast, ih_cells i₀ hi₀ (d - 1) hd1, ite_eq_left hnegW, if_congr hc_iff rfl rfl]
    have hright_d : (τ (i₀ + (d : ZMod m) + 1, j₀ + (r : ZMod n))).centerCell =
        (if d + 1 = headPos M r ∧ d ≠ (W : ℤ) then some (runCfg M r).q else none,
          if d ≠ (W : ℤ) then tapeSnap M r (d + 1) else default) := by
      by_cases hposW : d = (W : ℤ)
      · let i₂ : ZMod m := i₀ + ((3 ^ h : ℕ) : ZMod m)
        have hi₂ : isBase i₂ := (hisBase_shift i₀ hi₀).1
        have haddW : i₀ + (d : ZMod m) + 1 = i₂ + ((-(W : ℤ) : ℤ) : ZMod m) := by
          have h2W' : (3 ^ h : ℤ) = 2 * (W : ℤ) + 1 := by exact_mod_cast h2W.symm
          have hsum : d + 1 = ((3 ^ h : ℕ) : ℤ) - (W : ℤ) := by omega
          have hcast : ((d + 1 : ℤ) : ZMod m) =
              ((3 ^ h : ℕ) : ZMod m) + ((-(W : ℤ) : ℤ) : ZMod m) := by
            rw [hsum]; push_cast; ring
          calc i₀ + (d : ZMod m) + 1 = i₀ + ((d + 1 : ℤ) : ZMod m) := by push_cast; ring
            _ = i₂ + ((-(W : ℤ) : ℤ) : ZMod m) := by rw [hcast]; dsimp only [i₂]; ring
        have hW_abs : |-(W : ℤ)| ≤ (W : ℤ) := by
          rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg W)]
        have hW_cell := ih_cells i₂ hi₂ (-(W : ℤ)) hW_abs
        have hneW : -(W : ℤ) ≠ headPos M r := by rw [abs_le] at hp_r; omega
        have hdefW : tapeSnap M r (-(W : ℤ)) = default :=
          tapeSnap_eq_default_of_gt M r
            (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg W)]; omega)
        rw [haddW, hW_cell, ite_eq_right hneW, hdefW, ite_eq_right (fun hc ↦ hc.2 hposW),
          ite_eq_right (fun hc ↦ hc hposW)]
      · have hd1 : |d + 1| ≤ (W : ℤ) := by rw [abs_le] at hd ⊢; omega
        have hcast : i₀ + (d : ZMod m) + 1 = i₀ + ((d + 1 : ℤ) : ZMod m) := by push_cast; ring
        have hc_iff : (d + 1 = headPos M r ∧ d ≠ (W : ℤ)) ↔ d + 1 = headPos M r :=
          and_iff_left hposW
        rw [hcast, ih_cells i₀ hi₀ (d + 1) hd1, ite_eq_left hposW, if_congr hc_iff rfl rfl]
    rw [hleft_d, hcenter_d, hright_d, tmStepCell_def] at hv_d
    apply Option.some.inj
    rw [← hv_d]
    symm
    dsimp only
    rw [abs_le] at hp_r
    by_cases hhit : d = headPos M r
    · rw [ite_eq_left hhit, hhit, hsnap_head]
      dsimp only
      rw [hMq]
      cases stmt with
      | write b =>
        have hpos : headPos M (r + 1) = headPos M r := by rw [headPos_succ, hMq]
        have hts : tapeSnap M (r + 1) (headPos M r) = b := by
          rw [tapeSnap_succ, hMq]
          dsimp only
          rw [ite_eq_left rfl]
        rw [hpos, hts, ite_eq_left rfl, hq_succ]
      | move dir =>
        cases dir
        · have hpos : headPos M (r + 1) = headPos M r - 1 := by rw [headPos_succ, hMq]
          have hts : tapeSnap M (r + 1) (headPos M r) = (runCfg M r).Tape.head := by
            rw [tapeSnap_succ, hMq, hsnap_head]
          have hne : headPos M r ≠ headPos M r - 1 := by omega
          rw [hpos, hts, ite_eq_right hne]
        · have hpos : headPos M (r + 1) = headPos M r + 1 := by rw [headPos_succ, hMq]
          have hts : tapeSnap M (r + 1) (headPos M r) = (runCfg M r).Tape.head := by
            rw [tapeSnap_succ, hMq, hsnap_head]
          have hne : headPos M r ≠ headPos M r + 1 := by omega
          rw [hpos, hts, ite_eq_right hne]
    · rw [ite_eq_right hhit]
      dsimp only
      have hl_cond : (d - 1 = headPos M r ∧ d ≠ -(W : ℤ)) ↔ d = headPos M r + 1 :=
        ⟨fun ⟨h1, _⟩ ↦ by omega, fun h1 ↦ ⟨by omega, by omega⟩⟩
      have hr_cond : (d + 1 = headPos M r ∧ d ≠ (W : ℤ)) ↔ d = headPos M r - 1 :=
        ⟨fun ⟨h1, _⟩ ↦ by omega, fun h1 ↦ ⟨by omega, by omega⟩⟩
      rw [if_congr hl_cond rfl rfl, if_congr hr_cond rfl rfl]
      by_cases hml : d = headPos M r + 1
      · have hmr : ¬ (d = headPos M r - 1) := by omega
        have hdnW : d ≠ -(W : ℤ) := by omega
        have hdm : d - 1 = headPos M r := by omega
        rw [ite_eq_left hml, ite_eq_right hmr, ite_eq_left hdnW, hdm, hsnap_head]
        dsimp only
        rw [hMq]
        cases stmt with
        | write b =>
          have hpos : headPos M (r + 1) = headPos M r := by rw [headPos_succ, hMq]
          have hts : tapeSnap M (r + 1) d = tapeSnap M r d := by
            rw [tapeSnap_succ, hMq]
            dsimp only
            rw [ite_eq_right hhit]
          rw [hpos, hts, ite_eq_right hhit]
        | move dir =>
          cases dir
          · have hpos : headPos M (r + 1) = headPos M r - 1 := by rw [headPos_succ, hMq]
            have hts : tapeSnap M (r + 1) d = tapeSnap M r d := by rw [tapeSnap_succ, hMq]
            rw [hpos, hts, ite_eq_right hmr]
          · have hpos : headPos M (r + 1) = headPos M r + 1 := by rw [headPos_succ, hMq]
            have hts : tapeSnap M (r + 1) d = tapeSnap M r d := by rw [tapeSnap_succ, hMq]
            rw [hpos, hts, ite_eq_left hml, hq_succ]
      · by_cases hmr : d = headPos M r - 1
        · have hdW : d ≠ (W : ℤ) := by omega
          have hdp : d + 1 = headPos M r := by omega
          rw [ite_eq_right hml, ite_eq_left hmr, ite_eq_left hdW, hdp, hsnap_head]
          dsimp only
          rw [hMq]
          cases stmt with
          | write b =>
            have hpos : headPos M (r + 1) = headPos M r := by rw [headPos_succ, hMq]
            have hts : tapeSnap M (r + 1) d = tapeSnap M r d := by
              rw [tapeSnap_succ, hMq]
              dsimp only
              rw [ite_eq_right hhit]
            rw [hpos, hts, ite_eq_right hhit]
          | move dir =>
            cases dir
            · have hpos : headPos M (r + 1) = headPos M r - 1 := by rw [headPos_succ, hMq]
              have hts : tapeSnap M (r + 1) d = tapeSnap M r d := by rw [tapeSnap_succ, hMq]
              rw [hpos, hts, ite_eq_left hmr, hq_succ]
            · have hpos : headPos M (r + 1) = headPos M r + 1 := by rw [headPos_succ, hMq]
              have hts : tapeSnap M (r + 1) d = tapeSnap M r d := by rw [tapeSnap_succ, hMq]
              rw [hpos, hts, ite_eq_right hml]
        · have hts : tapeSnap M (r + 1) d = tapeSnap M r d := by
            rw [tapeSnap_succ, hMq]
            cases stmt with
            | write _ => exact ite_eq_right hhit
            | move _ => rfl
          have hpos_ne : d ≠ headPos M (r + 1) := by
            rw [headPos_succ, hMq]
            cases stmt with
            | write _ => exact hhit
            | move dir => cases dir <;> [exact hmr; exact hml]
          rw [ite_eq_right hml, ite_eq_right hmr, hts, ite_eq_right hpos_ne]

/-- Backward direction of the effective periodic domino theorem (`thm:import`):
any finite torus tiling of `tm0EmptyWang M` witnesses halting of `M` on `[]`. -/
theorem tm0_eval_nil_dom_of_tilesTorus {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ} (hT : TilesTorus (tm0EmptyWang M)) :
    (TM0.eval M []).Dom := by
  classical
  obtain ⟨m, n, τ, hτ⟩ := tilesTorus_iff.mp hT
  have hm : 0 < m := (isTorusTiling_iff.mp hτ).1
  have hn : 0 < n := (isTorusTiling_iff.mp hτ).2.1
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨j₀, hj₀⟩ := exists_isInitRow hτ
  have hex_h : ∃ k : ℕ, 1 ≤ k ∧ (τ (0, j₀ + k)).isInitRow = true :=
    ⟨n, hn, by simpa [ZMod.natCast_self] using hj₀⟩
  let h : ℕ := Nat.find hex_h
  have hh_spec : 1 ≤ h ∧ (τ (0, j₀ + h)).isInitRow = true := Nat.find_spec hex_h
  have hh1 : 1 ≤ h := hh_spec.1
  have hh_top : (τ (0, j₀ + h)).isInitRow = true := hh_spec.2
  have hh_mid : ∀ r, 0 < r → r < h → (τ (0, j₀ + r)).isInitRow = false := fun r hr0 hrh ↦ by
    have hmin := Nat.find_min hex_h hrh
    exact Bool.eq_false_iff.mpr fun ht ↦ hmin ⟨hr0, ht⟩
  obtain ⟨hlast_eq, _, hstep_val⟩ := bwd_block_props hτ hj₀ hh1 hh_top hh_mid
  let colVal : ZMod m → ℕ := fun i ↦ ∑ r ∈ Finset.range h, (τ (i, j₀ + r)).digit.1 * 3 ^ r
  have hcol_lt : ∀ i, colVal i < 3 ^ h := fun i ↦ colVal_general_lt τ i j₀ h
  have hcol_succ : ∀ i : ZMod m, colVal (i + 1) = (colVal i + 1) % 3 ^ h := fun i ↦ by
    have heq : colVal i + 1 = colVal (i + 1) + (τ (i, j₀)).isLastCol.toNat * 3 ^ h := hstep_val i
    have hlt1 := hcol_lt (i + 1)
    cases hlast : (τ (i, j₀)).isLastCol <;> simp only [hlast, Bool.toNat_false,
      Bool.toNat_true, zero_mul, one_mul, add_zero] at heq
    · rw [heq, Nat.mod_eq_of_lt hlt1]
    · rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
  have hcol_add : ∀ (i : ZMod m) (k : ℕ), colVal (i + k) = (colVal i + k) % 3 ^ h := fun i k ↦ by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt (hcol_lt i)]
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, hcol_succ, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        add_assoc]
  have hcol_shift : ∀ i : ZMod m, colVal i = 0 →
      colVal (i + ((3 ^ h : ℕ) : ZMod m)) = 0 ∧
      colVal (i - ((3 ^ h : ℕ) : ZMod m)) = 0 := fun i hi ↦ by
    refine ⟨?_, ?_⟩
    · rw [hcol_add, hi, zero_add, Nat.mod_self]
    · have hc := hcol_add (i - ((3 ^ h : ℕ) : ZMod m)) (3 ^ h)
      rw [sub_add_cancel, hi, Nat.add_mod_right, Nat.mod_eq_of_lt (hcol_lt _)] at hc
      exact hc.symm
  let i₀ : ZMod m := ((3 ^ h - colVal 0 : ℕ) : ZMod m)
  have hi₀ : colVal i₀ = 0 := by
    have h1 := hcol_add 0 (3 ^ h - colVal 0)
    have hlt := hcol_lt 0
    rw [zero_add] at h1
    change colVal i₀ = (colVal 0 + (3 ^ h - colVal 0)) % 3 ^ h at h1
    rw [Nat.add_sub_cancel' hlt.le, Nat.mod_self] at h1
    exact h1
  let W : ℕ := (3 ^ h - 1) / 2
  have h2W : 2 * W + 1 = 3 ^ h := by
    have hpow : 1 ≤ 3 ^ h := Nat.one_le_pow h 3 (by decide)
    have hodd := three_pow_odd_bwd h
    have hdiv := Nat.div_add_mod (3 ^ h - 1) 2
    have hmod : (3 ^ h - 1) % 2 = 0 := by omega
    dsimp only [W]
    omega
  have hW_ge_h : h ≤ W := by
    rcases Nat.eq_zero_or_pos (h - 1) with hz | hpos
    · have hh_eq : h = 1 := by omega
      rw [show W = (3 ^ h - 1) / 2 from rfl, hh_eq]
      decide
    · have hb := half_bound_ge_bwd hpos
      change (h - 1) + 2 ≤ (3 ^ ((h - 1) + 1) - 1) / 2 at hb
      rw [Nat.sub_add_cancel hh1] at hb
      change h - 1 + 2 ≤ W at hb
      omega
  have hcol_zero_of_abs : ∀ i : ZMod m, colVal i = 0 → ∀ d : ℤ, |d| ≤ (W : ℤ) →
      (colVal (i + (d : ZMod m)) = 0 ↔ d = 0) := fun i hi d hd ↦ by
    refine ⟨fun hdz ↦ ?_, fun h0 ↦ by rw [h0]; simpa using hi⟩
    rcases le_or_gt 0 d with hpos | hneg
    · have hdn : d = (d.toNat : ℤ) := by omega
      have hk := hcol_add i d.toNat
      have hd_nat : (d.toNat : ZMod m) = (d : ZMod m) := by rw [hdn]; simp
      rw [hd_nat, hi, zero_add] at hk
      have hd_lt : d.toNat < 3 ^ h := by rw [abs_of_nonneg hpos] at hd; omega
      rw [Nat.mod_eq_of_lt hd_lt] at hk
      omega
    · let k : ℕ := (-d).toNat
      have hk_pos : 1 ≤ k := by omega
      have hk_lt : k < 3 ^ h := by rw [abs_of_neg hneg] at hd; omega
      have hd_cast : (i + (d : ZMod m)) + (k : ZMod m) = i := by
        have hk_int : (d : ℤ) + (k : ℤ) = 0 := by omega
        calc i + (d : ZMod m) + (k : ZMod m) = i + ((d + k : ℤ) : ZMod m) := by push_cast; ring
          _ = i := by rw [hk_int]; simp
      have hc := hcol_add (i + (d : ZMod m)) k
      rw [hd_cast, hdz, hi, zero_add, Nat.mod_eq_of_lt hk_lt] at hc
      omega
  have hprev_iff : ∀ i : ZMod m, ∀ r < h,
      (τ (i, j₀ + r)).prevIsLastCol = true ↔ colVal i = 0 := fun i r hr ↦ by
    have hhoriz := (mem_tm0EmptyWang_horiz M _ _).mp
      ((isTorusTiling_iff.mp hτ).2.2 (i - 1) (j₀ + r)).1
    have hp := horizRel_props hhoriz
    rw [sub_add_cancel] at hp
    rw [← hp.2.2.2.2.2.2.1, hlast_eq (i - 1) r hr]
    have heq : colVal (i - 1) + 1 = colVal i + (τ (i - 1, j₀)).isLastCol.toNat * 3 ^ h := by
      have hs := hstep_val (i - 1)
      rwa [sub_add_cancel] at hs
    have hlt1 := hcol_lt i
    have hlt2 := hcol_lt (i - 1)
    cases hl : (τ (i - 1, j₀)).isLastCol <;> simp [hl] at heq ⊢ <;> omega
  have hvalid : ∀ i j, tileValid M (τ (i, j)) = true := fun i j ↦ by
    have hh := (mem_tm0EmptyWang_horiz M _ _).mp ((isTorusTiling_iff.mp hτ).2.2 i j).1
    exact (horizRel_props hh).1
  have hcell_nb : ∀ i j,
      (τ (i, j)).leftCell = (τ (i - 1, j)).centerCell ∧
      (τ (i, j)).rightCell = (τ (i + 1, j)).centerCell := fun i j ↦ by
    have h1 := horizRel_props ((mem_tm0EmptyWang_horiz M _ _).mp
      ((isTorusTiling_iff.mp hτ).2.2 (i - 1) j).1)
    have h2 := horizRel_props ((mem_tm0EmptyWang_horiz M _ _).mp
      ((isTorusTiling_iff.mp hτ).2.2 i j).1)
    rw [sub_add_cancel] at h1
    exact ⟨h1.2.2.2.2.2.2.2.1.symm, h2.2.2.2.2.2.2.2.2.1⟩
  have htop_row := bwd_simulate_rows hτ hj₀ hh1 hh_mid (fun i ↦ colVal i = 0) i₀ hi₀ W
    hW_ge_h h2W hcol_shift hprev_iff hcol_zero_of_abs hvalid hcell_nb (h - 1)
    (Nat.sub_lt hh1 Nat.one_pos)
  obtain ⟨hlt_last, hcells_last⟩ := htop_row
  have hseen_end :
      (τ (i₀ + ((3 ^ h - 1 : ℕ) : ZMod m), j₀ + ((h - 1 : ℕ) : ZMod n))).seenHaltOut =
        true := by
    have hv := (mem_tm0EmptyWang_vert M _ _).mp ((isTorusTiling_iff.mp hτ).2.2
      (i₀ + ((3 ^ h - 1 : ℕ) : ZMod m)) (j₀ + ((h - 1 : ℕ) : ZMod n))).2
    have hjstep : j₀ + ((h - 1 : ℕ) : ZMod n) + 1 = j₀ + (h : ZMod n) := by
      have hsub : h - 1 + 1 = h := Nat.sub_add_cancel hh1
      calc j₀ + ((h - 1 : ℕ) : ZMod n) + 1
          = j₀ + ((h - 1 + 1 : ℕ) : ZMod n) := by push_cast; ring
        _ = j₀ + (h : ZMod n) := by rw [hsub]
    have hinit : (τ (i₀ + ((3 ^ h - 1 : ℕ) : ZMod m), j₀ + (h : ZMod n))).isInitRow = true := by
      rw [isInitRow_const hτ]; exact hh_top
    rw [hjstep] at hv
    have hvi := vertRel_init_props hv hinit
    have hislast : (τ (i₀ + ((3 ^ h - 1 : ℕ) : ZMod m), j₀ + ((h - 1 : ℕ) : ZMod n))).isLastCol =
        true := by
      rw [hlast_eq _ (h - 1) (Nat.sub_lt hh1 Nat.one_pos)]
      have heq : colVal (i₀ + ((3 ^ h - 1 : ℕ) : ZMod m)) + 1 =
          colVal (i₀ + ((3 ^ h - 1 : ℕ) : ZMod m) + 1) +
          (τ (i₀ + ((3 ^ h - 1 : ℕ) : ZMod m), j₀)).isLastCol.toNat * 3 ^ h :=
        hstep_val (i₀ + ((3 ^ h - 1 : ℕ) : ZMod m))
      have hadd1 : colVal (i₀ + ((3 ^ h - 1 : ℕ) : ZMod m) + 1) = 0 := by
        have h3p : 3 ^ h - 1 + 1 = 3 ^ h := Nat.sub_add_cancel (Nat.one_le_pow h 3 (by decide))
        have hidx : i₀ + ((3 ^ h - 1 : ℕ) : ZMod m) + 1 = i₀ + ((3 ^ h : ℕ) : ZMod m) := by
          calc i₀ + ((3 ^ h - 1 : ℕ) : ZMod m) + 1
              = i₀ + ((3 ^ h - 1 + 1 : ℕ) : ZMod m) := by push_cast; ring
            _ = i₀ + ((3 ^ h : ℕ) : ZMod m) := by rw [h3p]
        rw [hidx]
        exact (hcol_shift i₀ hi₀).1
      rw [hadd1, zero_add] at heq
      have hlt_c := hcol_lt (i₀ + ((3 ^ h - 1 : ℕ) : ZMod m))
      by_contra hnot
      have hlf : (τ (i₀ + ((3 ^ h - 1 : ℕ) : ZMod m), j₀)).isLastCol = false :=
        Bool.eq_false_iff.mpr hnot
      rw [hlf] at heq
      simp only [Bool.toNat_false, zero_mul] at heq
      omega
    rcases hvi.2 with hf | htrue
    · rw [hislast] at hf; cases hf
    · exact htrue
  have hseen_back : ∀ k : ℕ, k < 3 ^ h →
      (τ (i₀ + (k : ZMod m), j₀ + ((h - 1 : ℕ) : ZMod n))).seenHaltOut = true →
      ∃ k' ≤ k, hereHalted M
        (τ (i₀ + (k' : ZMod m), j₀ + ((h - 1 : ℕ) : ZMod n))).centerCell = true := by
    intro k hk hsk
    induction k with
    | zero =>
      have hv0 := tileValid_seenHaltOut (hvalid i₀ (j₀ + ((h - 1 : ℕ) : ZMod n)))
      have hpr0 : (τ (i₀, j₀ + ((h - 1 : ℕ) : ZMod n))).prevIsLastCol = true :=
        (hprev_iff i₀ (h - 1) (Nat.sub_lt hh1 Nat.one_pos)).mpr hi₀
      rw [hpr0, ite_eq_left rfl] at hv0
      rw [Nat.cast_zero, add_zero] at hsk
      rw [hsk] at hv0
      refine ⟨0, le_rfl, ?_⟩
      rw [Nat.cast_zero, add_zero]
      exact hv0.symm
    | succ k ih =>
      have hvk := tileValid_seenHaltOut
        (hvalid (i₀ + ((k + 1 : ℕ) : ZMod m)) (j₀ + ((h - 1 : ℕ) : ZMod n)))
      have hprk : (τ (i₀ + ((k + 1 : ℕ) : ZMod m), j₀ + ((h - 1 : ℕ) : ZMod n))).prevIsLastCol =
          false := by
        apply Bool.eq_false_iff.mpr
        intro htrue
        rw [hprev_iff _ (h - 1) (Nat.sub_lt hh1 Nat.one_pos)] at htrue
        have hc := hcol_add i₀ (k + 1)
        rw [hi₀, zero_add, Nat.mod_eq_of_lt hk] at hc
        change colVal (i₀ + ((k + 1 : ℕ) : ZMod m)) = k + 1 at hc
        omega
      rw [hprk, ite_eq_right (by decide), hsk] at hvk
      have hhoriz_k := (mem_tm0EmptyWang_horiz M _ _).mp ((isTorusTiling_iff.mp hτ).2.2
        (i₀ + (k : ZMod m)) (j₀ + ((h - 1 : ℕ) : ZMod n))).1
      have hsin_eq : (τ (i₀ + (k : ZMod m), j₀ + ((h - 1 : ℕ) : ZMod n))).seenHaltOut =
          (τ (i₀ + ((k + 1 : ℕ) : ZMod m), j₀ + ((h - 1 : ℕ) : ZMod n))).seenHaltIn := by
        simpa [add_assoc, Nat.cast_succ] using (horizRel_props hhoriz_k).2.2.2.2.2.2.2.2.2
      rcases Bool.or_eq_true_iff.mp hvk.symm with hprev | hnow
      · rw [← hsin_eq] at hprev
        obtain ⟨k', hk', hhere⟩ := ih (Nat.lt_of_succ_lt hk) hprev
        exact ⟨k', hk'.trans (Nat.le_succ k), hhere⟩
      · exact ⟨k + 1, le_rfl, hnow⟩
  obtain ⟨k', hk'_le, hhere⟩ :=
    hseen_back (3 ^ h - 1) (Nat.sub_lt (Nat.one_le_pow h 3 (by decide)) Nat.one_pos) hseen_end
  let d : ℤ := if k' ≤ W then (k' : ℤ) else (k' : ℤ) - (3 ^ h : ℤ)
  have hd_abs : |d| ≤ (W : ℤ) := by
    dsimp only [d]; rw [abs_le]
    by_cases hkw : k' ≤ W
    · simp only [hkw, ↓reduceIte]; constructor <;> omega
    · have h3pos : 1 ≤ 3 ^ h := Nat.one_le_pow h 3 (by decide)
      have hk_le_2W : k' ≤ 2 * W := by
        have hk1 : k' + 1 ≤ 3 ^ h := by omega
        rw [← h2W] at hk1
        omega
      have h3h_eq : (3 ^ h : ℤ) = 2 * (W : ℤ) + 1 := by exact_mod_cast h2W.symm
      rw [ite_eq_right hkw, h3h_eq]
      constructor <;> omega
  let i_win : ZMod m := if k' ≤ W then i₀ else i₀ + ((3 ^ h : ℕ) : ZMod m)
  have hi_win : colVal i_win = 0 := by
    dsimp only [i_win]; split_ifs
    · exact hi₀
    · exact (hcol_shift i₀ hi₀).1
  have hwin_eq : i_win + (d : ZMod m) = i₀ + (k' : ZMod m) := by
    dsimp only [i_win, d]; split_ifs
    · simp
    · push_cast; ring
  have hc_k' := hcells_last i_win hi_win d hd_abs
  rw [hwin_eq] at hc_k'
  by_cases hdh : d = headPos M (h - 1)
  · have hc' : (τ (i₀ + (k' : ZMod m), j₀ + ((h - 1 : ℕ) : ZMod n))).centerCell =
        (some (runCfg M (h - 1)).q, (runCfg M (h - 1)).Tape.head) := by
      have hnth : tapeSnap M (h - 1) (headPos M (h - 1)) = (runCfg M (h - 1)).Tape.head := by
        have := runCfg_tape_nth M hlt_last le_rfl (headPos M (h - 1))
        rw [sub_self, Tape.nth_zero] at this
        exact this.symm
      rw [hc_k', ite_eq_left hdh, hdh, hnth]
    rw [hc', hereHalted_def] at hhere
    exact (tm0_eval_nil_dom_iff_exists_haltTime M).mpr
      ⟨h - 1, hlt_last, by simp [TM0.step, Option.isNone_iff_eq_none.mp hhere]⟩
  · rw [hc_k', ite_eq_right hdh, hereHalted_def] at hhere
    dsimp only at hhere
    cases hhere

/-- **Effective Periodic Domino Theorem** (`thm:import`):
for any finite deterministic `TM0` machine `M`, `M` halts on the empty input if and only if
`tm0EmptyWang M` tiles a finite torus. -/
theorem tm0_eval_nil_dom_iff_tilesTorus {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    (TM0.eval M []).Dom ↔ TilesTorus (tm0EmptyWang M) :=
  ⟨tilesTorus_tm0EmptyWang_of_eval_dom M, tm0_eval_nil_dom_of_tilesTorus⟩

end BackwardDomino

end Papers.arxiv_2609_11576
