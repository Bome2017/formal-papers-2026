module

public import Papers.arxiv_2609_11576.PeriodicDominoDefs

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
# Forward Direction of the Effective Periodic Domino Theorem (`thm:import`)

Proves that every deterministic `Turing.TM0` machine halting on the empty tape `[]` induces a
finite torus tiling of `tm0EmptyWang M` (`tilesTorus_tm0EmptyWang_of_eval_dom`), by pairing
horizontal periodicity of bounded prefix rows of `kariWitness` with a base-3 row counter and a
3-cell `TM0` simulation window.

## Main declarations

- `Papers.arxiv_2609_11576.tilesTorus_tm0EmptyWang_of_eval_dom`: halting of `M` on `[]`
  produces a finite torus tiling of `tm0EmptyWang M`.
-/

public section

namespace Papers.arxiv_2609_11576

open SymbolicDynamics.FullShift Turing

/-! ### 1. Periodicity of Bounded Prefix Rows of `kariWitness` -/

section KariPeriodicity

private lemma kariOrbit_mul_three_pow (r : ℕ) :
    ∃ z : ℤ, ((3 ^ r : ℕ) : ℚ) * kariOrbit (r : ℤ) = (z : ℚ) := by
  induction r with
  | zero => exact ⟨1, by simp⟩
  | succ r ih =>
    rcases ih with ⟨z, hz⟩
    have hstep : kariOrbit ((r + 1 : ℕ) : ℤ) = kariStepFwd (kariOrbit (r : ℤ)) := by
      simpa [Nat.cast_add] using kariOrbit_add_one (r : ℤ)
    have hpow : ((3 ^ (r + 1) : ℕ) : ℚ) = 3 * ((3 ^ r : ℕ) : ℚ) := by
      push_cast [pow_succ]; ring
    rw [hstep, kariStepFwd_def, hpow]
    split_ifs
    · refine ⟨6 * z, ?_⟩
      calc (3 * ((3 ^ r : ℕ) : ℚ)) * (2 * kariOrbit (r : ℤ))
          = 6 * (((3 ^ r : ℕ) : ℚ) * kariOrbit (r : ℤ)) := by ring
        _ = ((6 * z : ℤ) : ℚ) := by rw [hz]; push_cast; ring
    · refine ⟨2 * z, ?_⟩
      calc (3 * ((3 ^ r : ℕ) : ℚ)) * ((2 / 3 : ℚ) * kariOrbit (r : ℤ))
          = 2 * (((3 ^ r : ℕ) : ℚ) * kariOrbit (r : ℤ)) := by ring
        _ = ((2 * z : ℤ) : ℚ) := by rw [hz]; push_cast; ring

private lemma kariOrbit_mul_three_pow_le {r h : ℕ} (hr : r ≤ h) :
    ∃ z : ℤ, ((3 ^ h : ℕ) : ℚ) * kariOrbit (r : ℤ) = (z : ℚ) := by
  obtain ⟨z, hz⟩ := kariOrbit_mul_three_pow r
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hpow : ((3 ^ (r + k) : ℕ) : ℚ) = ((3 ^ k : ℕ) : ℚ) * ((3 ^ r : ℕ) : ℚ) := by
    push_cast [pow_add]; ring
  refine ⟨(3 ^ k : ℤ) * z, ?_⟩
  rw [hpow]
  calc (((3 ^ k : ℕ) : ℚ) * ((3 ^ r : ℕ) : ℚ)) * kariOrbit (r : ℤ)
      = ((3 ^ k : ℕ) : ℚ) * (((3 ^ r : ℕ) : ℚ) * kariOrbit (r : ℤ)) := by ring
    _ = (((3 ^ k : ℤ) * z : ℤ) : ℚ) := by rw [hz]; push_cast; ring

private lemma kariBeatty_add_int {q : ℚ} {m : ℕ} {z : ℤ}
    (hm : ((m : ℕ) : ℚ) * q = (z : ℚ)) (i : ℤ) :
    kariBeatty q (i + m) = kariBeatty q i := by
  simp only [kariBeatty_def]
  have h1 : ((i + m : ℤ) : ℚ) * q = (i : ℚ) * q + (z : ℚ) := by
    push_cast; linarith
  have h2 : (((i + m - 1 : ℤ) : ℚ)) * q = ((i - 1 : ℤ) : ℚ) * q + (z : ℚ) := by
    push_cast; linarith
  rw [h1, h2, Int.floor_add_intCast, Int.floor_add_intCast]
  ring

private lemma kariCarryDouble_add_int {q : ℚ} {m : ℕ} {z : ℤ}
    (hm : ((m : ℕ) : ℚ) * q = (z : ℚ)) (i : ℤ) :
    kariCarryDouble q (i + m) = kariCarryDouble q i := by
  simp only [kariCarryDouble_def]
  have h1 : ((i + m : ℤ) : ℚ) * q = (i : ℚ) * q + (z : ℚ) := by
    push_cast; linarith
  have h2 : ((i + m : ℤ) : ℚ) * (2 * q) = (i : ℚ) * (2 * q) + ((2 * z : ℤ) : ℚ) := by
    push_cast; linarith
  rw [h1, h2, Int.floor_add_intCast, Int.floor_add_intCast]
  ring

private lemma kariCarryTwoThirds_add_int {q : ℚ} {m : ℕ} {z z' : ℤ}
    (hm : ((m : ℕ) : ℚ) * q = (z : ℚ))
    (hm' : ((m : ℕ) : ℚ) * ((2 / 3 : ℚ) * q) = (z' : ℚ)) (i : ℤ) :
    kariCarryTwoThirds q (i + m) = kariCarryTwoThirds q i := by
  simp only [kariCarryTwoThirds_def]
  have hz : (3 : ℤ) * z' = 2 * z := by
    have hq : ((3 * z' : ℤ) : ℚ) = ((2 * z : ℤ) : ℚ) := by
      push_cast; linarith
    exact Int.cast_injective hq
  have h1 : ((i + m : ℤ) : ℚ) * q = (i : ℚ) * q + (z : ℚ) := by
    push_cast; linarith
  have h2 : ((i + m : ℤ) : ℚ) * ((2 / 3 : ℚ) * q) =
      (i : ℚ) * ((2 / 3 : ℚ) * q) + (z' : ℚ) := by
    push_cast; linarith
  rw [h1, h2, Int.floor_add_intCast, Int.floor_add_intCast]
  linarith

private lemma kariWitness_add_three_pow {r h : ℕ} (hr : r < h) (i : ℤ) :
    kariWitness (i + (3 ^ h : ℕ), (r : ℤ)) = kariWitness (i, (r : ℤ)) := by
  obtain ⟨z0, hz0⟩ := kariOrbit_mul_three_pow_le hr.le
  obtain ⟨z1, hz1⟩ := kariOrbit_mul_three_pow_le hr
  have h1 : ((r : ℤ) + 1 : ℤ) = ((r + 1 : ℕ) : ℤ) := by omega
  ext
  · simp [kariWitness_isDouble]
  · simp only [kariWitness_top]
    exact kariBeatty_add_int hz0 i
  · simp only [kariWitness_bottom, h1]
    exact kariBeatty_add_int hz1 i
  · simp only [kariWitness_left]
    split_ifs with hlt
    · have hsub : i + (3 ^ h : ℕ) - 1 = (i - 1) + (3 ^ h : ℕ) := by omega
      rw [hsub]
      exact kariCarryDouble_add_int hz0 (i - 1)
    · have hsub : i + (3 ^ h : ℕ) - 1 = (i - 1) + (3 ^ h : ℕ) := by omega
      have h23 : (2 / 3 : ℚ) * kariOrbit (r : ℤ) = kariOrbit ((r + 1 : ℕ) : ℤ) := by
        rw [← h1, kariOrbit_add_one, kariStepFwd_def, ite_eq_right hlt]
      have hz' : ((3 ^ h : ℕ) : ℚ) * ((2 / 3 : ℚ) * kariOrbit (r : ℤ)) = (z1 : ℚ) := by
        rw [h23]; exact hz1
      rw [hsub]
      exact kariCarryTwoThirds_add_int hz0 hz' (i - 1)
  · simp only [kariWitness_right]
    split_ifs with hlt
    · exact kariCarryDouble_add_int hz0 i
    · have h23 : (2 / 3 : ℚ) * kariOrbit (r : ℤ) = kariOrbit ((r + 1 : ℕ) : ℤ) := by
        rw [← h1, kariOrbit_add_one, kariStepFwd_def, ite_eq_right hlt]
      have hz' : ((3 ^ h : ℕ) : ℚ) * ((2 / 3 : ℚ) * kariOrbit (r : ℤ)) = (z1 : ℚ) := by
        rw [h23]; exact hz1
      exact kariCarryTwoThirds_add_int hz0 hz' i

private lemma zmod_add_one_val {m : ℕ} [NeZero m] (hm : 1 < m) (i : ZMod m) :
    (i + 1).val = (i.val + 1) % m := by
  rw [ZMod.val_add, ZMod.val_one'' hm.ne']

private lemma kariWitness_zmod_succ {r h : ℕ} (hr : r < h) (i : ZMod (3 ^ h)) :
    kariWitness (((i + 1).val : ℤ), (r : ℤ)) = kariWitness ((i.val : ℤ) + 1, (r : ℤ)) := by
  have : NeZero (3 ^ h) := ⟨pow_ne_zero h (by decide)⟩
  have h1m : 1 < 3 ^ h := Nat.one_lt_pow (by omega) (by decide)
  have hval : (i + 1).val = (i.val + 1) % 3 ^ h := zmod_add_one_val h1m i
  have hi : i.val < 3 ^ h := ZMod.val_lt i
  rcases (by omega : i.val + 1 < 3 ^ h ∨ i.val + 1 = 3 ^ h) with hlt | hlast
  · have hmod : (i.val + 1) % 3 ^ h = i.val + 1 := Nat.mod_eq_of_lt hlt
    rw [hval, hmod]
    push_cast; rfl
  · have hmod : (i.val + 1) % 3 ^ h = 0 := by rw [hlast, Nat.mod_self]
    rw [hval, hmod, show ((0 : ℕ) : ℤ) = 0 from rfl]
    have hadd : (i.val : ℤ) + 1 = 0 + (3 ^ h : ℕ) := by omega
    rw [hadd]
    exact (kariWitness_add_three_pow hr 0).symm

end KariPeriodicity

/-! ### 2. Forward Direction: Halting Implies Torus Tiling -/

section ForwardDomino

private lemma three_pow_odd (h : ℕ) : 3 ^ h % 2 = 1 := by
  induction h with
  | zero => decide
  | succ h ih => omega

private lemma half_bound_ge {t : ℕ} (ht : 1 ≤ t) : t + 2 ≤ (3 ^ (t + 1) - 1) / 2 := by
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

private lemma digit_carry_law (x r h : ℕ) (hr : r < h) :
    ((x / 3 ^ r) % 3) + (decide (x % 3 ^ r = 3 ^ r - 1)).toNat =
      (((x + 1) % 3 ^ h / 3 ^ r) % 3) +
        3 * (decide (x % 3 ^ (r + 1) = 3 ^ (r + 1) - 1)).toNat := by
  have hrp : 0 < 3 ^ r := pow_pos (by decide) r
  have hr1p : 0 < 3 ^ (r + 1) := pow_pos (by decide) (r + 1)
  have hpow3 : 3 ^ (r + 1) = 3 ^ r * 3 := by ring
  have hdiv : 3 ^ (r + 1) ∣ 3 ^ h := Nat.pow_dvd_pow 3 hr
  have hxmod : ((x + 1) % 3 ^ h) % 3 ^ (r + 1) = (x + 1) % 3 ^ (r + 1) :=
    Nat.mod_mod_of_dvd _ hdiv
  have hd_eq : ∀ y : ℕ, (y / 3 ^ r) % 3 = (y % 3 ^ (r + 1)) / 3 ^ r := fun y ↦ by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [hd_eq x, hd_eq ((x + 1) % 3 ^ h), hxmod]
  set u := x % 3 ^ (r + 1)
  have hu : u < 3 ^ (r + 1) := Nat.mod_lt x hr1p
  have hc_in : x % 3 ^ r = u % 3 ^ r :=
    (Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 3 (Nat.le_succ r))).symm
  have hsucc : (x + 1) % 3 ^ (r + 1) = (u + 1) % 3 ^ (r + 1) :=
    (Nat.mod_add_mod x (3 ^ (r + 1)) 1).symm
  rw [hc_in, hsucc]
  set q := u / 3 ^ r
  set rem := u % 3 ^ r
  have hq_lt : q < 3 := Nat.div_lt_of_lt_mul (by rw [← hpow3]; exact hu)
  have hrem_lt : rem < 3 ^ r := Nat.mod_lt u hrp
  have hu_decomp : u = 3 ^ r * q + rem := (Nat.div_add_mod u (3 ^ r)).symm
  by_cases hcin : rem = 3 ^ r - 1
  · have hcin_t : decide (rem = 3 ^ r - 1) = true := decide_eq_true hcin
    rw [hcin_t]
    have hq012 : q = 0 ∨ q = 1 ∨ q = 2 := by
      match q with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
      | _ + 3 => exact absurd hq_lt (by omega)
    rcases hq012 with hq | hq | hq
    · have hu_val : u = 3 ^ r - 1 := by rw [hu_decomp, hq, hcin, mul_zero, zero_add]
      have hcout_f : decide (u = 3 ^ (r + 1) - 1) = false :=
        decide_eq_false (by rw [hu_val]; omega)
      have hu1_eq : u + 1 = 3 ^ r := by rw [hu_val]; omega
      have hu1 : (u + 1) % 3 ^ (r + 1) = 3 ^ r := by
        rw [hu1_eq, Nat.mod_eq_of_lt (by omega)]
      rw [hcout_f, hu1, Nat.div_self hrp, hq]
      simp
    · have hu_val : u = 2 * 3 ^ r - 1 := by rw [hu_decomp, hq, hcin]; omega
      have hcout_f : decide (u = 3 ^ (r + 1) - 1) = false :=
        decide_eq_false (by rw [hu_val]; omega)
      have hu1_eq : u + 1 = 2 * 3 ^ r := by rw [hu_val]; omega
      have hu1 : (u + 1) % 3 ^ (r + 1) = 2 * 3 ^ r := by
        rw [hu1_eq, Nat.mod_eq_of_lt (by omega)]
      have hdiv2 : 2 * 3 ^ r / 3 ^ r = 2 := Nat.mul_div_left 2 hrp
      rw [hcout_f, hu1, hdiv2, hq]
      simp
    · have hu_val : u = 3 ^ (r + 1) - 1 := by rw [hu_decomp, hq, hcin]; omega
      have hcout_t : decide (u = 3 ^ (r + 1) - 1) = true := decide_eq_true hu_val
      have hu1 : (u + 1) % 3 ^ (r + 1) = 0 := by
        rw [hu_val, Nat.sub_add_cancel hr1p, Nat.mod_self]
      rw [hcout_t, hu1, Nat.zero_div, hq]
      simp
  · have hcin_f : decide (rem = 3 ^ r - 1) = false := decide_eq_false hcin
    have hrem1_lt : rem + 1 < 3 ^ r := Nat.lt_of_le_of_ne hrem_lt (fun h ↦ hcin (by omega))
    have hq_le_two : q ≤ 2 := Nat.le_of_lt_succ hq_lt
    have hq_le : 3 ^ r * q ≤ 2 * 3 ^ r := by
      rw [Nat.mul_comm 2 (3 ^ r)]
      exact Nat.mul_le_mul_left (3 ^ r) hq_le_two
    have hu1_lt : u + 1 < 3 ^ (r + 1) := by
      calc u + 1 = 3 ^ r * q + (rem + 1) := by rw [hu_decomp]; ring
        _ < 2 * 3 ^ r + 3 ^ r := by omega
        _ = 3 ^ (r + 1) := by rw [hpow3]; ring
    have hcout_f : decide (u = 3 ^ (r + 1) - 1) = false :=
      decide_eq_false (fun heq ↦ by have := hu1_lt; rw [heq] at this; omega)
    have hu1_div : (u + 1) / 3 ^ r = q := by
      have hsplit : u + 1 = 3 ^ r * q + (rem + 1) := by rw [hu_decomp]; ring
      rw [hsplit, Nat.mul_add_div hrp, Nat.div_eq_of_lt hrem1_lt, add_zero]
    rw [hcin_f, hcout_f, Nat.mod_eq_of_lt hu1_lt, hu1_div]
    simp

private def fwdCell {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (h r : ℕ) (i : ZMod (3 ^ h)) : Option Λ × Γ :=
  let W : ℕ := (3 ^ h - 1) / 2
  let d : ℤ := if i.val ≤ W then (i.val : ℤ) else (i.val : ℤ) - (3 ^ h : ℤ)
  (if d = headPos M r then some (runCfg M r).q else none, tapeSnap M r d)

private def fwdSeenOut {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (h r k : ℕ) : Bool :=
  let : NeZero (3 ^ h) := ⟨pow_ne_zero h (by decide)⟩
  (List.range (k + 1)).any fun x ↦ hereHalted M (fwdCell M h r (x : ZMod (3 ^ h)))

private def fwdTile {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (h : ℕ) (i : ZMod (3 ^ h)) (j : ZMod h) :
    PeriodicDominoTile Γ Λ :=
  let : NeZero (3 ^ h) := ⟨pow_ne_zero h (by decide)⟩
  let r := j.val
  { kari := kariWitness ((i.val : ℤ), (r : ℤ))
    isInitRow := decide (r = 0)
    digit := ⟨(i.val / 3 ^ r) % 3, Nat.mod_lt _ (by decide)⟩
    nextDigit := ⟨(((i.val + 1) % 3 ^ h) / 3 ^ r) % 3, Nat.mod_lt _ (by decide)⟩
    carryIn := decide (i.val % 3 ^ r = 3 ^ r - 1)
    carryOut := decide (i.val % 3 ^ (r + 1) = 3 ^ (r + 1) - 1)
    isLastCol := decide (i.val = 3 ^ h - 1)
    prevIsLastCol := decide (i.val = 0)
    leftCell := fwdCell M h r (i - 1)
    centerCell := fwdCell M h r i
    rightCell := fwdCell M h r (i + 1)
    seenHaltIn :=
      if i.val = 0 then fwdSeenOut M h r (3 ^ h - 1) else fwdSeenOut M h r (i.val - 1)
    seenHaltOut := fwdSeenOut M h r i.val }

private lemma fwdTile_tileValid {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) {t : ℕ}
    (i : ZMod (3 ^ (t + 1))) (j : ZMod (t + 1)) :
    tileValid M (fwdTile M (t + 1) i j) = true := by
  let h := t + 1
  have : NeZero h := ⟨Nat.succ_ne_zero t⟩
  have : NeZero (3 ^ h) := ⟨pow_ne_zero h (by decide)⟩
  have hj : j.val < h := ZMod.val_lt j
  have hi : i.val < 3 ^ h := ZMod.val_lt i
  have h1 := digit_carry_law i.val j.val h hj
  have h2 : (!decide (j.val = 0) ||
      (decide (i.val % 3 ^ j.val = 3 ^ j.val - 1) &&
        (fwdCell M h j.val i ==
          (if decide (i.val = 0) = true then some default else none, default)))) = true := by
    by_cases hj0 : j.val = 0
    · have hd0 : (if i.val ≤ (3 ^ h - 1) / 2 then (i.val : ℤ)
          else (i.val : ℤ) - (3 ^ h : ℤ)) = 0 ↔ i.val = 0 := by
        by_cases hle : i.val ≤ (3 ^ h - 1) / 2
        · simp only [hle, ↓reduceIte, Int.natCast_eq_zero]
        · have hne0 : i.val ≠ 0 := fun h0 ↦ hle (by rw [h0]; exact Nat.zero_le _)
          have hnesub : (i.val : ℤ) - (3 ^ h : ℤ) ≠ 0 := fun hsub ↦ by
            have heq : i.val = 3 ^ h := by exact_mod_cast sub_eq_zero.mp hsub
            exact hi.ne heq
          rw [ite_eq_right hle]
          exact iff_of_false hnesub hne0
      have hcell : fwdCell M h 0 i =
          (if i.val = 0 then some default else none, default) := by
        dsimp only [fwdCell]
        rw [runCfg_zero, TM0.init, headPos_zero, tapeSnap_zero, if_congr hd0 rfl rfl]
      simp [hj0, hcell, Nat.mod_one]
    · simp [hj0]
  have h3 : fwdSeenOut M h j.val i.val =
      if decide (i.val = 0) then hereHalted M (fwdCell M h j.val i)
      else (if i.val = 0 then fwdSeenOut M h j.val (3 ^ h - 1)
          else fwdSeenOut M h j.val (i.val - 1)) ||
        hereHalted M (fwdCell M h j.val i) := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hcast : ((0 : ℕ) : ZMod (3 ^ h)) = i := by
        simpa [hi0] using ZMod.natCast_zmod_val i
      simp [hi0, fwdSeenOut, hcast]
    · have hi0 : i.val ≠ 0 := hipos.ne'
      have hi1 : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hipos
      have hcast : ((i.val : ℕ) : ZMod (3 ^ h)) = i := ZMod.natCast_zmod_val i
      have hlast : ((i.val - 1 : ℕ) : ZMod (3 ^ h)) + 1 = i := by
        calc ((i.val - 1 : ℕ) : ZMod (3 ^ h)) + 1
            = ((i.val - 1 + 1 : ℕ) : ZMod (3 ^ h)) := by push_cast; rfl
          _ = ((i.val : ℕ) : ZMod (3 ^ h)) := by rw [hi1]
          _ = i := hcast
      simp only [decide_eq_true_eq, hi0, ↓reduceIte, fwdSeenOut]
      conv_lhs => rw [← hi1, List.range_succ, List.any_append]
      simp [hlast]
  rw [tileValid_def]
  simp only [fwdTile, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨h1, by simpa [beq_iff_eq] using h2⟩, h3⟩

private lemma fwdTile_horiz {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) {t : ℕ}
    (i : ZMod (3 ^ (t + 1))) (j : ZMod (t + 1)) :
    horizRel M (fwdTile M (t + 1) i j) (fwdTile M (t + 1) (i + 1) j) = true := by
  let h := t + 1
  have : NeZero h := ⟨Nat.succ_ne_zero t⟩
  have : NeZero (3 ^ h) := ⟨pow_ne_zero h (by decide)⟩
  have hj : j.val < h := ZMod.val_lt j
  have hi : i.val < 3 ^ h := ZMod.val_lt i
  have hm : 1 < 3 ^ h := Nat.one_lt_pow (Nat.succ_ne_zero t) (by decide)
  have hval1 : (i + 1).val = (i.val + 1) % 3 ^ h := zmod_add_one_val hm i
  have hkari := kariWitness_zmod_succ hj i
  have hnextd : (fwdTile M h i j).nextDigit = (fwdTile M h (i + 1) j).digit := by
    ext; simp [fwdTile, hval1]
  have hlast : (fwdTile M h i j).isLastCol = (fwdTile M h (i + 1) j).prevIsLastCol := by
    simp only [fwdTile, hval1, decide_eq_decide]
    rcases (by omega : i.val + 1 < 3 ^ h ∨ i.val + 1 = 3 ^ h) with hlt | heq
    · have : (i.val + 1) % 3 ^ h = i.val + 1 := Nat.mod_eq_of_lt hlt
      omega
    · have : (i.val + 1) % 3 ^ h = 0 := by rw [heq, Nat.mod_self]
      omega
  have hseen : (fwdTile M h i j).seenHaltOut = (fwdTile M h (i + 1) j).seenHaltIn := by
    simp only [fwdTile, hval1]
    rcases (by omega : i.val + 1 < 3 ^ h ∨ i.val + 1 = 3 ^ h) with hlt | heq
    · have hmod : (i.val + 1) % 3 ^ h = i.val + 1 := Nat.mod_eq_of_lt hlt
      rw [hmod]; simp
    · have hmod : (i.val + 1) % 3 ^ h = 0 := by rw [heq, Nat.mod_self]
      have hil : i.val = 3 ^ h - 1 := by omega
      rw [hmod]; simp [hil]
  have hkd : (fwdTile M h i j).kari.isDouble = (fwdTile M h (i + 1) j).kari.isDouble := by
    simp only [fwdTile]
    rw [hkari, kariWitness_isDouble, kariWitness_isDouble]
  have hkr : (fwdTile M h i j).kari.right = (fwdTile M h (i + 1) j).kari.left := by
    simp only [fwdTile]
    rw [hkari, kariWitness_right, kariWitness_left]
    simp only [add_sub_cancel_right]
  rw [horizRel_def]
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨fwdTile_tileValid M i j, fwdTile_tileValid M (i + 1) j⟩, hkd⟩, hkr⟩,
    by simp [fwdTile]⟩, hnextd⟩, hlast⟩, by simp [fwdTile]⟩, by simp [fwdTile]⟩, hseen⟩

private lemma colOffset_succ_of_lt {m : ℕ} (hm : 2 ≤ m) (hodd : m % 2 = 1) (i : ZMod m)
    (hnotW : i.val ≠ (m - 1) / 2) :
    let W := (m - 1) / 2
    let d : ZMod m → ℤ := fun x ↦ if x.val ≤ W then (x.val : ℤ) else (x.val : ℤ) - (m : ℤ)
    d (i + 1) = d i + 1 := by
  have : NeZero m := ⟨by omega⟩
  have hval : (i + 1).val = (i.val + 1) % m := zmod_add_one_val hm i
  have hi : i.val < m := ZMod.val_lt i
  rcases (by omega : i.val + 1 < m ∨ i.val + 1 = m) with hlt | hlast
  · have hm' : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hlt
    dsimp only
    rw [hval, hm']
    split_ifs <;> omega
  · have hm' : (i.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
    dsimp only
    rw [hval, hm']
    split_ifs <;> omega

private lemma tmStepCell_eq_fwd {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) {t r : ℕ} (hrt : r < t)
    (hlt : ∀ s < t, TM0.step M (runCfg M s) = some (runCfg M (s + 1)))
    (i : ZMod (3 ^ (t + 1))) :
    tmStepCell M (fwdCell M (t + 1) r (i - 1)) (fwdCell M (t + 1) r i)
      (fwdCell M (t + 1) r (i + 1)) = some (fwdCell M (t + 1) (r + 1) i) := by
  let h := t + 1
  let m := 3 ^ h
  let W := (m - 1) / 2
  have : NeZero m := ⟨pow_ne_zero h (by decide)⟩
  have hodd : m % 2 = 1 := three_pow_odd h
  have hm2 : 2 ≤ m := by
    have : 1 ≤ h := Nat.succ_pos t
    calc 2 ≤ 3 ^ 1 := by decide
      _ ≤ 3 ^ h := Nat.pow_le_pow_right (by decide) this
  have htpos : 1 ≤ t := by omega
  have hW : t + 2 ≤ W := half_bound_ge htpos
  have hp_r : |headPos M r| ≤ (r : ℤ) := headPos_abs_le M r
  have hp_r1 : |headPos M (r + 1)| ≤ (r + 1 : ℤ) := headPos_abs_le M (r + 1)
  have hstep : TM0.step M (runCfg M r) = some (runCfg M (r + 1)) := hlt r hrt
  have hq : ∃ q' stmt, M (runCfg M r).q (runCfg M r).Tape.head = some (q', stmt) := by
    rcases hM : M (runCfg M r).q (runCfg M r).Tape.head with - | ⟨q', stmt⟩
    · simp [TM0.step, hM] at hstep
    · exact ⟨q', stmt, rfl⟩
  rcases hq with ⟨q', stmt, hM⟩
  have hq_succ : (runCfg M (r + 1)).q = q' := by
    simp only [TM0.step, hM, Option.map_some] at hstep
    injection hstep with hcfg'
    rw [← hcfg']
  let d : ZMod m → ℤ := fun x ↦ if x.val ≤ W then (x.val : ℤ) else (x.val : ℤ) - (m : ℤ)
  have hd_bound : ∀ x : ZMod m, |d x| ≤ (W : ℤ) := fun x ↦ by
    have hx := ZMod.val_lt x
    dsimp only [d]
    rw [abs_le]
    by_cases hxW : x.val ≤ W
    · simp only [hxW, ↓reduceIte]; constructor <;> omega
    · simp only [hxW, ↓reduceIte]; constructor <;> omega
  have hd_sub : i.val ≠ W + 1 → d (i - 1) = d i - 1 := fun hne ↦ by
    have him : (i - 1).val ≠ W := by
      intro heq
      have hval := zmod_add_one_val hm2 (i - 1)
      rw [sub_add_cancel, heq, Nat.mod_eq_of_lt (by omega)] at hval
      exact hne hval
    have hc := colOffset_succ_of_lt hm2 hodd (i - 1) him
    change d ((i - 1) + 1) = d (i - 1) + 1 at hc
    rw [sub_add_cancel] at hc
    omega
  by_cases hiW : i.val = W ∨ i.val = W + 1
  · have hnohead : ∀ x : ZMod m, x = i - 1 ∨ x = i ∨ x = i + 1 →
        (W : ℤ) - 1 ≤ |d x| := fun x hx ↦ by
      rcases hiW with hW0 | hW1
      · have hd_i : d i = (W : ℤ) := by dsimp only [d]; simp [hW0]
        have hd_prev : d (i - 1) = (W : ℤ) - 1 := by
          rw [hd_sub (by omega), hd_i]
        have hd_next : d (i + 1) = -(W : ℤ) := by
          have hval : (i + 1).val = (i.val + 1) % m := zmod_add_one_val hm2 i
          rw [hW0, Nat.mod_eq_of_lt (by omega)] at hval
          dsimp only [d]
          rw [hval, ite_eq_right (by omega)]
          omega
        rcases hx with rfl | rfl | rfl
        · rw [hd_prev, abs_of_nonneg (by omega)]
        · rw [hd_i, abs_of_nonneg (by omega)]; omega
        · rw [hd_next, abs_neg, abs_of_nonneg (by omega)]; omega
      · have hd_i : d i = -(W : ℤ) := by
          dsimp only [d]
          rw [hW1, ite_eq_right (by omega)]
          omega
        have hd_prev : d (i - 1) = (W : ℤ) := by
          let wZ : ZMod m := (W : ZMod m)
          have hwv : wZ.val = W := ZMod.val_natCast_of_lt (by omega)
          have hval : (wZ + 1).val = (W + 1) % m := by
            rw [zmod_add_one_val hm2 wZ, hwv]
          have hi_eq : i = wZ + 1 := by
            apply ZMod.val_injective m
            rw [hval, hW1, Nat.mod_eq_of_lt (by omega)]
          have him : i - 1 = wZ := by rw [hi_eq, add_sub_cancel_right]
          rw [him]
          dsimp only [d]
          simp [hwv]
        have hd_next : d (i + 1) = -(W : ℤ) + 1 := by
          have hc := colOffset_succ_of_lt hm2 hodd i (by omega)
          change d (i + 1) = d i + 1 at hc
          rw [hd_i] at hc
          exact hc
        rcases hx with rfl | rfl | rfl
        · rw [hd_prev, abs_of_nonneg (by omega)]; omega
        · rw [hd_i, abs_neg, abs_of_nonneg (by omega)]; omega
        · rw [hd_next, abs_of_nonpos (by omega)]; omega
    have hclear : ∀ x : ZMod m, x = i - 1 ∨ x = i ∨ x = i + 1 →
        ∀ s ≤ r + 1, fwdCell M h s x = (none, default) := fun x hx s hs ↦ by
      have hdx := hnohead x hx
      have hps := headPos_abs_le M s
      rw [abs_le] at hps
      have hne : d x ≠ headPos M s := by
        rcases abs_cases (d x) with ⟨habs, _⟩ | ⟨habs, _⟩
        · rw [habs] at hdx; omega
        · rw [habs] at hdx; omega
      have hlt_abs : (s : ℤ) < |d x| := by omega
      have hdef : tapeSnap M s (d x) = default := tapeSnap_eq_default_of_gt M s hlt_abs
      dsimp only [fwdCell]
      change (if d x = headPos M s then some (runCfg M s).q else none, tapeSnap M s (d x)) =
        (none, default)
      simp [hne, hdef]
    rw [hclear (i - 1) (Or.inl rfl) r (Nat.le_succ r),
      hclear i (Or.inr (Or.inl rfl)) r (Nat.le_succ r),
      hclear (i + 1) (Or.inr (Or.inr rfl)) r (Nat.le_succ r),
      hclear i (Or.inr (Or.inl rfl)) (r + 1) le_rfl,
      tmStepCell_def]
  · push Not at hiW
    have hd_l : d (i - 1) = d i - 1 := hd_sub hiW.2
    have hd_r : d (i + 1) = d i + 1 := colOffset_succ_of_lt hm2 hodd i hiW.1
    have hsnap_head : tapeSnap M r (headPos M r) = (runCfg M r).Tape.head := by
      have hnth := runCfg_tape_nth M hlt hrt.le (headPos M r)
      rw [sub_self, Tape.nth_zero] at hnth
      exact hnth.symm
    change tmStepCell M (fwdCell M h r (i - 1)) (fwdCell M h r i) (fwdCell M h r (i + 1)) =
      some (fwdCell M h (r + 1) i)
    rw [tmStepCell_def]
    dsimp only [fwdCell]
    change (match (if d i = headPos M r then some (runCfg M r).q else none, tapeSnap M r (d i)).1
      with
      | some q => match M q (tapeSnap M r (d i)) with
        | none => none
        | some (q', .write b) => some (some q', b)
        | some (_, .move _) => some (none, tapeSnap M r (d i))
      | none =>
        let fromLeft := match (if d (i - 1) = headPos M r then some (runCfg M r).q else none) with
          | some q => match M q (tapeSnap M r (d (i - 1))) with
            | some (q', .move .right) => some q'
            | _ => none
          | none => none
        let fromRight := match (if d (i + 1) = headPos M r then some (runCfg M r).q else none) with
          | some q => match M q (tapeSnap M r (d (i + 1))) with
            | some (q', .move .left) => some q'
            | _ => none
          | none => none
        match fromLeft, fromRight with
        | some q', _ => some (some q', tapeSnap M r (d i))
        | none, some q' => some (some q', tapeSnap M r (d i))
        | none, none => some (none, tapeSnap M r (d i))) =
      some (if d i = headPos M (r + 1) then some (runCfg M (r + 1)).q else none,
        tapeSnap M (r + 1) (d i))
    rw [hd_l, hd_r]
    by_cases hhit : d i = headPos M r
    · simp only [hhit, ↓reduceIte, hsnap_head, hM]
      cases stmt with
      | write b =>
        have hpos : headPos M (r + 1) = headPos M r := by rw [headPos_succ, hM]
        have hts : tapeSnap M (r + 1) (headPos M r) = b := by rw [tapeSnap_succ, hM]; simp
        simp [hpos, hq_succ, hts]
      | move dir =>
        cases dir
        · have hpos : headPos M (r + 1) = headPos M r - 1 := by rw [headPos_succ, hM]
          have hts : tapeSnap M (r + 1) (headPos M r) = (runCfg M r).Tape.head := by
            rw [tapeSnap_succ, hM, hsnap_head]
          have hne : headPos M r ≠ headPos M r - 1 := by omega
          simp [hpos, hne, hts]
        · have hpos : headPos M (r + 1) = headPos M r + 1 := by rw [headPos_succ, hM]
          have hts : tapeSnap M (r + 1) (headPos M r) = (runCfg M r).Tape.head := by
            rw [tapeSnap_succ, hM, hsnap_head]
          have hne : headPos M r ≠ headPos M r + 1 := by omega
          simp [hpos, hne, hts]
    · dsimp only
      rw [ite_eq_right hhit]
      dsimp only
      by_cases hml : d i = headPos M r + 1
      · have hml' : d i - 1 = headPos M r := by omega
        have hmr' : ¬ (d i + 1 = headPos M r) := by omega
        simp only [hml', hmr', ↓reduceIte, hsnap_head, hM]
        cases stmt with
        | write b =>
          have hpos : headPos M (r + 1) = headPos M r := by rw [headPos_succ, hM]
          have hts : tapeSnap M (r + 1) (d i) = tapeSnap M r (d i) := by
            rw [tapeSnap_succ, hM]; simp [hhit]
          simp [hpos, hhit, hts]
        | move dir =>
          cases dir
          · have hpos : headPos M (r + 1) = headPos M r - 1 := by rw [headPos_succ, hM]
            have hts : tapeSnap M (r + 1) (d i) = tapeSnap M r (d i) := by
              rw [tapeSnap_succ, hM]
            have hne : d i ≠ headPos M r - 1 := by omega
            simp [hpos, hne, hts]
          · have hpos : headPos M (r + 1) = headPos M r + 1 := by rw [headPos_succ, hM]
            have hts : tapeSnap M (r + 1) (headPos M r + 1) = tapeSnap M r (headPos M r + 1) := by
              rw [tapeSnap_succ, hM]
            simp [hpos, hml, hq_succ, hts]
      · by_cases hmr : d i = headPos M r - 1
        · have hml' : ¬ (d i - 1 = headPos M r) := by omega
          have hmr' : d i + 1 = headPos M r := by omega
          simp only [hml', hmr', ↓reduceIte, hsnap_head, hM]
          cases stmt with
          | write b =>
            have hpos : headPos M (r + 1) = headPos M r := by rw [headPos_succ, hM]
            have hts : tapeSnap M (r + 1) (d i) = tapeSnap M r (d i) := by
              rw [tapeSnap_succ, hM]; simp [hhit]
            simp [hpos, hhit, hts]
          | move dir =>
            cases dir
            · have hpos : headPos M (r + 1) = headPos M r - 1 := by rw [headPos_succ, hM]
              have hts : tapeSnap M (r + 1) (headPos M r - 1) =
                  tapeSnap M r (headPos M r - 1) := by
                rw [tapeSnap_succ, hM]
              simp [hpos, hmr, hq_succ, hts]
            · have hpos : headPos M (r + 1) = headPos M r + 1 := by rw [headPos_succ, hM]
              have hts : tapeSnap M (r + 1) (d i) = tapeSnap M r (d i) := by
                rw [tapeSnap_succ, hM]
              simp [hpos, hml, hts]
        · have hml' : ¬ (d i - 1 = headPos M r) := by omega
          have hmr' : ¬ (d i + 1 = headPos M r) := by omega
          have hts : tapeSnap M (r + 1) (d i) = tapeSnap M r (d i) := by
            rw [tapeSnap_succ, hM]
            cases stmt with
            | write _ => simp [hhit]
            | move _ => rfl
          have hpos_ne : d i ≠ headPos M (r + 1) := by
            rw [headPos_succ, hM]
            cases stmt with
            | write _ => exact hhit
            | move dir => cases dir <;> [exact hmr; exact hml]
          simp [hml', hmr', hts, hpos_ne]

private lemma fwdTile_vert {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) {t : ℕ}
    (hlt : ∀ s < t, TM0.step M (runCfg M s) = some (runCfg M (s + 1)))
    (hnone : TM0.step M (runCfg M t) = none)
    (i : ZMod (3 ^ (t + 1))) (j : ZMod (t + 1)) :
    vertRel M (fwdTile M (t + 1) i j) (fwdTile M (t + 1) i (j + 1)) = true := by
  let h := t + 1
  let m := 3 ^ h
  have : NeZero h := ⟨Nat.succ_ne_zero t⟩
  have : NeZero m := ⟨pow_ne_zero h (by decide)⟩
  have hj : j.val < h := ZMod.val_lt j
  have hi : i.val < m := ZMod.val_lt i
  have hval1 : (j + 1).val = (j.val + 1) % h := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · have hj1_lt : (j + 1).val < 1 := ZMod.val_lt (j + 1)
      have hj0 : j.val = 0 := by omega
      simp [h, hj0, show (j + 1).val = 0 by omega]
    · exact zmod_add_one_val (by omega : 1 < h) j
  rw [vertRel_def]
  simp only [Bool.and_eq_true]
  refine ⟨⟨fwdTile_tileValid M i j, fwdTile_tileValid M i (j + 1)⟩, ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt_j | hlast_j
  · have hj1 : (j + 1).val = j.val + 1 := by
      rw [hval1, Nat.mod_eq_of_lt (by omega)]
    have hinit : (fwdTile M (t + 1) i (j + 1)).isInitRow = false := by
      simp [fwdTile, hj1, h]
    rw [ite_eq_right (by rw [hinit]; decide)]
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp [fwdTile, hj1, kariWitness_bottom, kariWitness_top]
    · simp [fwdTile, hj1]
    · simp [fwdTile]
    · have hstep := tmStepCell_eq_fwd M (show j.val < t by omega) hlt i
      simpa [fwdTile, hj1] using hstep
  · have hj0 : (j + 1).val = 0 := by rw [hval1, hlast_j, Nat.mod_self]
    have hinit : (fwdTile M (t + 1) i (j + 1)).isInitRow = true := by
      simp [fwdTile, hj0, h]
    rw [ite_eq_left hinit]
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · simp only [fwdTile, hlast_j]
      rw [Nat.mod_eq_of_lt (show i.val < 3 ^ (t + 1) from hi)]
    by_cases hil : i.val = m - 1
    · right
      have hp_t : |headPos M t| ≤ (t : ℤ) := headPos_abs_le M t
      rw [abs_le] at hp_t
      have hW_ge : (t : ℤ) ≤ ((m - 1) / 2 : ℤ) := by
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · decide
        · have hb := half_bound_ge htpos
          change t + 2 ≤ (m - 1) / 2 at hb
          omega
      have h2W : 2 * ((m - 1) / 2) + 1 = m := by have := three_pow_odd h; omega
      let x₀ : ℕ := if 0 ≤ headPos M t then (headPos M t).toNat else m - (-headPos M t).toNat
      have hx₀_lt : x₀ < m := by dsimp only [x₀]; split_ifs <;> omega
      have hx₀_le : x₀ ≤ i.val := by rw [hil]; omega
      have hdx₀ : (if (x₀ : ZMod m).val ≤ (m - 1) / 2 then ((x₀ : ZMod m).val : ℤ)
          else ((x₀ : ZMod m).val : ℤ) - (m : ℤ)) = headPos M t := by
        have hxv : (x₀ : ZMod m).val = x₀ := ZMod.val_natCast_of_lt hx₀_lt
        rw [hxv]
        dsimp only [x₀]; split_ifs with h0 hle <;> omega
      have hMnone : M (runCfg M t).q (runCfg M t).Tape.head = none := by
        rcases hM : M (runCfg M t).q (runCfg M t).Tape.head with - | ⟨_, _⟩
        · rfl
        · simp [TM0.step, hM] at hnone
      have hdx₀' : (if (x₀ : ZMod m).val ≤ (3 ^ h - 1) / 2 then ((x₀ : ZMod m).val : ℤ)
          else ((x₀ : ZMod m).val : ℤ) - (3 ^ h : ℤ)) = headPos M t := hdx₀
      have hcell_eq : fwdCell M h t (x₀ : ZMod m) =
          (some (runCfg M t).q, tapeSnap M t (headPos M t)) := by
        dsimp only [fwdCell]
        rw [hdx₀', ite_eq_left rfl]
      have hhere : hereHalted M (fwdCell M h t (x₀ : ZMod m)) = true := by
        rw [hcell_eq, hereHalted_def]
        exact Option.isNone_iff_eq_none.mpr (by
          have hsnap : tapeSnap M t (headPos M t) = (runCfg M t).Tape.head := by
            have := runCfg_tape_nth M hlt le_rfl (headPos M t)
            rw [sub_self, Tape.nth_zero] at this
            exact this.symm
          rw [hsnap, hMnone])
      simp only [fwdTile, hlast_j, fwdSeenOut, List.any_eq_true, List.mem_range]
      exact ⟨x₀, Nat.lt_succ_of_le hx₀_le, hhere⟩
    · left; exact decide_eq_false hil

/-- Forward direction of the effective periodic domino theorem (`thm:import`):
halting of `M` on empty input `[]` produces a finite torus tiling of `tm0EmptyWang M`. -/
theorem tilesTorus_tm0EmptyWang_of_eval_dom {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) (hdom : (TM0.eval M []).Dom) :
    TilesTorus (tm0EmptyWang M) := by
  obtain ⟨t, hlt, hnone⟩ := (tm0_eval_nil_dom_iff_exists_haltTime M).mp hdom
  rw [tilesTorus_iff]
  refine ⟨3 ^ (t + 1), t + 1, fun p ↦ fwdTile M (t + 1) p.1 p.2, ?_⟩
  rw [isTorusTiling_iff]
  refine ⟨pow_pos (by decide) _, Nat.succ_pos _, fun i j ↦ ?_⟩
  dsimp only
  rw [mem_tm0EmptyWang_horiz, mem_tm0EmptyWang_vert]
  exact ⟨fwdTile_horiz M i j, fwdTile_vert M hlt hnone i j⟩

end ForwardDomino

end Papers.arxiv_2609_11576
