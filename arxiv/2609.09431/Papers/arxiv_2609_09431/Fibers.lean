module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Lee Condrey, "Finite Configurations Cannot Generate a Constant Trace in Rule 30",
arXiv:2609.09431, https://arxiv.org/abs/2609.09431. Original paper copyright (c) 2026 David Lee
Condrey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2609_09431.Defs
import Mathlib.Data.Nat.Find

/-!
# The Constant-Trace Fibers of Rule 30

This module classifies the exact preimages of the two constant central traces (`0^ℕ` and `1^ℕ`)
under Wolfram's Rule 30 cellular automaton:

1. **Zero-trace fiber (`thm:fiber`)**: For every prescribed right half `R : ℕ → Bool` with
   `R 0 = false`, there is a unique configuration `x` with `rightCoord x = R` and identically
   `false` central trace. When `∃ j ≥ 1, R j = true` with minimum `m`, the forced left half
   satisfies `L_j = false` for `j < m`, `L_m = true`, and `L_j = (j % 2 = 1)` for `j > m`; when
   `R_j = false` for all `j ≥ 1`, `x = zeroConfig`. Equivalently, in prefix-OR closed form,
   `L_{2k+1} = ⋁_{j=1}^{2k+1} R_j` (`k ≥ 0`) and `L_{2k} = R_{2k} ∧ ¬ ⋁_{j=1}^{2k-1} R_j`
   (`k ≥ 1`).
2. **All-one fiber (`thm:onefiber`)**: For every prescribed right half `R : ℕ → Bool` with
   `R 0 = true`, there is a unique configuration `x` with `rightCoord x = R` and identically
   `true` central trace; its left half is the universal checkerboard
   `L_j = true ↔ j > 0 ∧ Even j`.

## Main declarations

* `Dynamics.Rule30.prefixOr`: finite disjunction `⋁_{j=1}^{n} R j` of positive right coordinates.
* `Dynamics.Rule30.zeroFiberLeft`: the forced left half for a right half `R` in prefix-OR form.
* `Dynamics.Rule30.zeroFiberCompletion`: the unique zero-trace configuration extending a right
  half `R` with `R 0 = false`.
* `Dynamics.Rule30.InZeroClass`: the invariant class `𝒞_m` (`m ≥ 1`) of rows with `x_0 = 0`,
  first positive right-hand one at `m`, and left half matching `\eqref{eq:pattern}`.
* `Dynamics.Rule30.step_inZeroClass_pred`, `Dynamics.Rule30.step_inZeroClass_one`: the class
  invariance `F(𝒞_m) ⊆ 𝒞_{m-1}` (`m > 1`) and `F(𝒞_1) ⊆ 𝒞_1`.
* `Dynamics.Rule30.zero_trace_fiber`: Theorem `\ref{thm:fiber}` — existence, uniqueness, leading-one
  pattern `\eqref{eq:pattern}`, zero right-half case, and prefix-OR formulas
  `\eqref{eq:odd}`–`\eqref{eq:even}`.
* `Dynamics.Rule30.oneFiberLeft`, `Dynamics.Rule30.oneFiberCompletion`: the universal checkerboard
  left half `\eqref{eq:checker}` and its completion for a right half `R`.
* `Dynamics.Rule30.one_trace_fiber`: Theorem `\ref{thm:onefiber}` — existence, uniqueness, and
  universal checkerboard characterization of the all-one fiber.

## Source correspondence

Corresponds to `zero-tail-note.tex`, Section 2:

- Equations `\eqref{eq:updates}`, `\eqref{eq:step}` (lines 223–236):
  `Dynamics.Rule30.step_zero_eq_xor`, `Dynamics.Rule30.step_rightCoord`,
  `Dynamics.Rule30.step_leftCoord`, `Dynamics.Rule30.step_inZeroClass_pred`,
  `Dynamics.Rule30.step_inZeroClass_one`.
- Theorem `\label{thm:fiber}` (equations `\eqref{eq:pattern}`, `\eqref{eq:odd}`, `\eqref{eq:even}`,
  lines 201–249): `Dynamics.Rule30.trace_zeroFiberCompletion`,
  `Dynamics.Rule30.eq_zeroFiberCompletion_of_trace_false`,
  `Dynamics.Rule30.zero_trace_fiber`.
- Theorem `\label{thm:onefiber}` (equation `\eqref{eq:checker}`, lines 254–270):
  `Dynamics.Rule30.trace_oneFiberCompletion`,
  `Dynamics.Rule30.eq_oneFiberCompletion_of_trace_true`,
  `Dynamics.Rule30.one_trace_fiber`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Dynamics.Rule30

/-! ### Coordinate update identities -/

/-- Origin update identity `x'_0 = L_1 ⊕ R_1` when `x_0 = false`. -/
theorem step_zero_eq_xor {x : ℤ → Bool} (h0 : x 0 = false) :
    step x 0 = xor (leftCoord x 1) (rightCoord x 1) := by
  simp [step_apply, leftCoord_apply, rightCoord_apply, h0]

/-- Right-half update identity `R'_j = R_{j-1} ⊕ (R_j ∨ R_{j+1})` for `j ≥ 1`. -/
theorem step_rightCoord (x : ℤ → Bool) {j : ℕ} (hj : 1 ≤ j) :
    rightCoord (step x) j =
      xor (rightCoord x (j - 1)) (rightCoord x j || rightCoord x (j + 1)) := by
  simp only [rightCoord_apply, step_apply]
  have hsub : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := by omega
  have hadd : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by omega
  rw [hsub, hadd]

/-- Left-half update identity `L'_j = L_{j+1} ⊕ (L_j ∨ L_{j-1})` for `j ≥ 1`. -/
theorem step_leftCoord (x : ℤ → Bool) {j : ℕ} (hj : 1 ≤ j) :
    leftCoord (step x) j =
      xor (leftCoord x (j + 1)) (leftCoord x j || leftCoord x (j - 1)) := by
  simp only [leftCoord_apply, step_apply]
  have hsub : -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) := by omega
  have hadd : -(j : ℤ) + 1 = -((j - 1 : ℕ) : ℤ) := by omega
  rw [hsub, hadd]

/-! ### Invariant classes `𝒞_m` for the zero-trace fiber -/

/-- The class `𝒞_m` (`m ≥ 1`) of configurations with `x_0 = false`, first positive right-hand one
at `m`, and forced left half `L_j = false` (`j < m`), `L_m = true`, `L_j = (j % 2 = 1)` (`j > m`).
-/
def InZeroClass (m : ℕ) (x : ℤ → Bool) : Prop :=
  1 ≤ m ∧
    x 0 = false ∧
    (∀ j : ℕ, 1 ≤ j → j < m → rightCoord x j = false) ∧
    rightCoord x m = true ∧
    (∀ j : ℕ, j < m → leftCoord x j = false) ∧
    leftCoord x m = true ∧
    (∀ j : ℕ, m < j → leftCoord x j = decide (j % 2 = 1))

/-- Definitional expansion of `InZeroClass`. -/
theorem inZeroClass_def (m : ℕ) (x : ℤ → Bool) :
    InZeroClass m x ↔
      1 ≤ m ∧
        x 0 = false ∧
        (∀ j : ℕ, 1 ≤ j → j < m → rightCoord x j = false) ∧
        rightCoord x m = true ∧
        (∀ j : ℕ, j < m → leftCoord x j = false) ∧
        leftCoord x m = true ∧
        (∀ j : ℕ, m < j → leftCoord x j = decide (j % 2 = 1)) := Iff.rfl

/-- Characterization of `InZeroClass`. -/
@[simp, grind =]
theorem inZeroClass_iff (m : ℕ) (x : ℤ → Bool) :
    InZeroClass m x ↔
      1 ≤ m ∧
        x 0 = false ∧
        (∀ j : ℕ, 1 ≤ j → j < m → rightCoord x j = false) ∧
        rightCoord x m = true ∧
        (∀ j : ℕ, j < m → leftCoord x j = false) ∧
        leftCoord x m = true ∧
        (∀ j : ℕ, m < j → leftCoord x j = decide (j % 2 = 1)) := Iff.rfl

/-- For `m > 1`, one Rule 30 step maps `𝒞_m` into `𝒞_{m-1}`. -/
theorem step_inZeroClass_pred {m : ℕ} {x : ℤ → Bool} (hm : 1 < m) (hx : InZeroClass m x) :
    InZeroClass (m - 1) (step x) := by
  obtain ⟨_, h0, hRlt, hRm, hLlt, hLm, hLgt⟩ := hx
  have hstep0 : step x 0 = false := by
    rw [step_zero_eq_xor h0, hLlt 1 hm, hRlt 1 le_rfl hm]
    rfl
  refine ⟨by omega, hstep0, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj1 hjm
    rw [step_rightCoord x hj1]
    have hprev : rightCoord x (j - 1) = false := by
      by_cases h1 : j = 1
      · subst h1; exact h0
      · exact hRlt (j - 1) (by omega) (by omega)
    have hcur : rightCoord x j = false := hRlt j hj1 (by omega)
    have hnext : rightCoord x (j + 1) = false := hRlt (j + 1) (by omega) (by omega)
    rw [hprev, hcur, hnext]
    rfl
  · rw [step_rightCoord x (by omega)]
    have hprev : rightCoord x (m - 1 - 1) = false := by
      by_cases hm2 : m = 2
      · subst hm2; exact h0
      · exact hRlt (m - 1 - 1) (by omega) (by omega)
    have hcur : rightCoord x (m - 1) = false := hRlt (m - 1) (by omega) (by omega)
    have hnext : rightCoord x (m - 1 + 1) = true := by
      have heq : m - 1 + 1 = m := by omega
      rw [heq]; exact hRm
    rw [hprev, hcur, hnext]
    rfl
  · intro j hj
    by_cases hj0 : j = 0
    · subst hj0; exact hstep0
    · rw [step_leftCoord x (by omega), hLlt (j + 1) (by omega), hLlt j (by omega),
        hLlt (j - 1) (by omega)]
      rfl
  · rw [step_leftCoord x (by omega)]
    have heq : m - 1 + 1 = m := by omega
    rw [heq, hLm, hLlt (m - 1) (by omega), hLlt (m - 1 - 1) (by omega)]
    rfl
  · intro j hj
    rw [step_leftCoord x (by omega)]
    by_cases hjm : j = m
    · rw [hjm, hLgt (m + 1) (by omega), hLm, hLlt (m - 1) (by omega)]
      have hmod : decide ((m + 1) % 2 = 1) = !decide (m % 2 = 1) := by
        cases h : m % 2 with
        | zero =>
          have : (m + 1) % 2 = 1 := by omega
          simp [this]
        | succ r =>
          have hr : r = 0 := by omega
          subst hr
          have : (m + 1) % 2 = 0 := by omega
          simp [this]
      rw [hmod]
      cases decide (m % 2 = 1) <;> rfl
    · have hgt : m < j := by omega
      have hor : (leftCoord x j || leftCoord x (j - 1)) = true := by
        by_cases hjm1 : j = m + 1
        · rw [hjm1]
          have hsub : m + 1 - 1 = m := by omega
          rw [hsub, hLm, Bool.or_true]
        · rw [hLgt j hgt, hLgt (j - 1) (by omega)]
          cases h : j % 2 with
          | zero =>
            have : (j - 1) % 2 = 1 := by omega
            simp [this]
          | succ r =>
            have hr : r = 0 := by omega
            subst hr
            simp
      rw [hLgt (j + 1) (by omega), hor]
      cases h : j % 2 with
      | zero =>
        have : (j + 1) % 2 = 1 := by omega
        simp [this]
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        have : (j + 1) % 2 = 0 := by omega
        simp [this]

/-- One Rule 30 step preserves `𝒞_1`: `F(𝒞_1) ⊆ 𝒞_1`. -/
theorem step_inZeroClass_one {x : ℤ → Bool} (hx : InZeroClass 1 x) :
    InZeroClass 1 (step x) := by
  obtain ⟨_, h0, _, hR1, hLlt, hL1, hLgt⟩ := hx
  have hstep0 : step x 0 = false := by
    rw [step_zero_eq_xor h0, hL1, hR1]
    rfl
  refine ⟨le_rfl, hstep0, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj1 hjlt
    omega
  · rw [step_rightCoord x le_rfl]
    have h0' : rightCoord x 0 = false := h0
    rw [Nat.sub_self, h0', hR1]
    rfl
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact hstep0
  · rw [step_leftCoord x le_rfl]
    have hL2 : leftCoord x 2 = false := by
      have := hLgt 2 (by omega)
      simpa using this
    have hL0 : leftCoord x 0 = false := hLlt 0 (by omega)
    rw [Nat.sub_self, hL2, hL1, hL0]
    rfl
  · intro j hj
    rw [step_leftCoord x (by omega)]
    have hor : (leftCoord x j || leftCoord x (j - 1)) = true := by
      by_cases hj2 : j = 2
      · rw [hj2]
        have hsub : 2 - 1 = 1 := rfl
        rw [hsub, hL1, Bool.or_true]
      · rw [hLgt j hj, hLgt (j - 1) (by omega)]
        cases h : j % 2 with
        | zero =>
          have : (j - 1) % 2 = 1 := by omega
          simp [this]
        | succ r =>
          have hr : r = 0 := by omega
          subst hr
          simp
    rw [hLgt (j + 1) (by omega), hor]
    cases h : j % 2 with
    | zero =>
      have : (j + 1) % 2 = 1 := by omega
      simp [this]
    | succ r =>
      have hr : r = 0 := by omega
      subst hr
      have : (j + 1) % 2 = 0 := by omega
      simp [this]

/-- Every iterate of a configuration in `𝒞_m` stays in `𝒞_{max (m - t) 1}`. -/
theorem step_iterate_inZeroClass {m : ℕ} {x : ℤ → Bool} (hx : InZeroClass m x) (t : ℕ) :
    InZeroClass (max (m - t) 1) (step^[t] x) := by
  induction t generalizing m x with
  | zero =>
    have hm : max (m - 0) 1 = m := by have := hx.1; omega
    rw [hm]
    exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    by_cases hm : 1 < m
    · have hstep := step_inZeroClass_pred hm hx
      have hsub : max (m - 1 - t) 1 = max (m - (t + 1)) 1 := by omega
      rw [← hsub]
      exact ih hstep
    · have hm1 : m = 1 := by have := hx.1; omega
      subst hm1
      have hstep := step_inZeroClass_one hx
      have hsub : max (1 - t) 1 = max (1 - (t + 1)) 1 := by omega
      rw [← hsub]
      exact ih hstep

/-- Every configuration in `𝒞_m` has identically `false` central trace. -/
theorem trace_eq_false_of_inZeroClass {m : ℕ} {x : ℤ → Bool} (hx : InZeroClass m x) (t : ℕ) :
    trace x t = false :=
  (step_iterate_inZeroClass hx t).2.1

/-! ### Prefix-OR closed form and zero-trace completion -/

/-- The finite prefix disjunction `⋁_{j=1}^{n} R_j` for a right half `R : ℕ → Bool`. -/
def prefixOr (R : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => prefixOr R n || R (n + 1)

/-- Definitional expansion of `prefixOr` at `0`. -/
@[simp, grind =]
theorem prefixOr_zero (R : ℕ → Bool) : prefixOr R 0 = false := rfl

/-- Definitional expansion of `prefixOr` at `n + 1`. -/
@[simp, grind =]
theorem prefixOr_succ (R : ℕ → Bool) (n : ℕ) :
    prefixOr R (n + 1) = (prefixOr R n || R (n + 1)) := rfl

/-- Characterization of `prefixOr R n = true`: some index `1 ≤ j ≤ n` has `R j = true`. -/
@[simp, grind =]
theorem prefixOr_eq_true_iff (R : ℕ → Bool) (n : ℕ) :
    prefixOr R n = true ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ R j = true := by
  induction n with
  | zero =>
    simp only [prefixOr_zero, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj1, hj0, _⟩
    omega
  | succ n ih =>
    rw [prefixOr_succ, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj1, hjn, hRj⟩ | hR)
      · exact ⟨j, hj1, by omega, hRj⟩
      · exact ⟨n + 1, by omega, le_rfl, hR⟩
    · rintro ⟨j, hj1, hjn, hRj⟩
      by_cases hjeq : j = n + 1
      · subst hjeq; exact Or.inr hRj
      · exact Or.inl ⟨j, hj1, by omega, hRj⟩

/-- Characterization of `prefixOr R n = false`: every `1 ≤ j ≤ n` has `R j = false`. -/
@[simp]
theorem prefixOr_eq_false_iff (R : ℕ → Bool) (n : ℕ) :
    prefixOr R n = false ↔ ∀ j : ℕ, 1 ≤ j → j ≤ n → R j = false := by
  rw [Bool.eq_false_iff, ne_eq, prefixOr_eq_true_iff]
  push Not
  constructor
  · intro h j hj1 hjn
    have := h j hj1 hjn
    cases hval : R j <;> simp_all
  · intro h j hj1 hjn
    rw [h j hj1 hjn]
    exact Bool.false_ne_true

/-- The forced zero-trace left half `L_j` (`j : ℕ`) in prefix-OR closed form for a right half `R`:
`L_0 = false`, `L_{2k+1} = ⋁_{j=1}^{2k+1} R_j`, and `L_{2k} = R_{2k} ∧ ¬ ⋁_{j=1}^{2k-1} R_j`
for `k ≥ 1`. -/
def zeroFiberLeft (R : ℕ → Bool) (j : ℕ) : Bool :=
  if j = 0 then false
  else if j % 2 = 1 then prefixOr R j
  else R j && !(prefixOr R (j - 1))

/-- Definitional expansion of `zeroFiberLeft`. -/
theorem zeroFiberLeft_def (R : ℕ → Bool) (j : ℕ) :
    zeroFiberLeft R j =
      if j = 0 then false
      else if j % 2 = 1 then prefixOr R j
      else R j && !(prefixOr R (j - 1)) := rfl

/-- `zeroFiberLeft R 0 = false`. -/
@[simp, grind =]
theorem zeroFiberLeft_zero (R : ℕ → Bool) : zeroFiberLeft R 0 = false := rfl

/-- Odd-depth prefix-OR formula: `L_{2k+1} = ⋁_{j=1}^{2k+1} R_j`. -/
@[simp, grind =]
theorem zeroFiberLeft_odd (R : ℕ → Bool) (k : ℕ) :
    zeroFiberLeft R (2 * k + 1) = prefixOr R (2 * k + 1) := by
  have hne : 2 * k + 1 ≠ 0 := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  rw [zeroFiberLeft_def, ite_eq_right hne, ite_eq_left hmod]

/-- Even-depth prefix-OR formula: `L_{2k} = R_{2k} ∧ ¬ ⋁_{j=1}^{2k-1} R_j` for `k ≥ 1`. -/
@[simp, grind =]
theorem zeroFiberLeft_even (R : ℕ → Bool) {k : ℕ} (hk : 1 ≤ k) :
    zeroFiberLeft R (2 * k) = (R (2 * k) && !(prefixOr R (2 * k - 1))) := by
  have hne : 2 * k ≠ 0 := by omega
  have hmod : (2 * k) % 2 ≠ 1 := by omega
  rw [zeroFiberLeft_def, ite_eq_right hne, ite_eq_right hmod]

/-- The zero-trace completion of a right half `R : ℕ → Bool` on `ℤ → Bool`. -/
def zeroFiberCompletion (R : ℕ → Bool) (i : ℤ) : Bool :=
  if 0 ≤ i then R i.toNat else zeroFiberLeft R (-i).toNat

/-- Definitional expansion of `zeroFiberCompletion`. -/
theorem zeroFiberCompletion_def (R : ℕ → Bool) (i : ℤ) :
    zeroFiberCompletion R i = if 0 ≤ i then R i.toNat else zeroFiberLeft R (-i).toNat := rfl

/-- Evaluation of `zeroFiberCompletion R` at a nonnegative integer `(j : ℤ)`. -/
@[simp, grind =]
theorem zeroFiberCompletion_natCast (R : ℕ → Bool) (j : ℕ) :
    zeroFiberCompletion R (j : ℤ) = R j := by
  simp [zeroFiberCompletion]

/-- The right coordinates of `zeroFiberCompletion R` recover `R`. -/
theorem rightCoord_zeroFiberCompletion (R : ℕ → Bool) (j : ℕ) :
    rightCoord (zeroFiberCompletion R) j = R j :=
  zeroFiberCompletion_natCast R j

/-- The left coordinates of `zeroFiberCompletion R` equal `zeroFiberLeft R` whenever `R 0 = false`.
-/
theorem leftCoord_zeroFiberCompletion {R : ℕ → Bool} (hR0 : R 0 = false) (j : ℕ) :
    leftCoord (zeroFiberCompletion R) j = zeroFiberLeft R j := by
  cases j with
  | zero =>
    simp [leftCoord_apply, zeroFiberCompletion, hR0]
  | succ j =>
    have hneg : ¬ (0 ≤ -((j + 1 : ℕ) : ℤ)) := by omega
    rw [leftCoord_apply, zeroFiberCompletion_def, ite_eq_right hneg]
    have hto : (- -((j + 1 : ℕ) : ℤ)).toNat = j + 1 := by omega
    rw [hto]

/-- When `R_j = false` for all `j ≥ 1` and `R 0 = false`, `zeroFiberCompletion R = zeroConfig`. -/
theorem zeroFiberCompletion_eq_zeroConfig {R : ℕ → Bool} (hR0 : R 0 = false)
    (hpos : ∀ j : ℕ, 1 ≤ j → R j = false) :
    zeroFiberCompletion R = zeroConfig := by
  funext i
  by_cases hi : 0 ≤ i
  · rw [zeroFiberCompletion_def, ite_eq_left hi, zeroConfig_apply]
    by_cases h0 : i.toNat = 0
    · rw [h0]; exact hR0
    · exact hpos i.toNat (by omega)
  · rw [zeroFiberCompletion_def, ite_eq_right hi, zeroConfig_apply, zeroFiberLeft_def]
    have hne : (-i).toNat ≠ 0 := by omega
    rw [ite_eq_right hne]
    split_ifs with hmod
    · rw [prefixOr_eq_false_iff]
      intro j hj1 _
      exact hpos j hj1
    · rw [hpos (-i).toNat (by omega)]
      rfl

/-- When `m ≥ 1` is the least positive index with `R m = true` and `R 0 = false`,
`zeroFiberLeft R` agrees with the alternating-tail pattern and `zeroFiberCompletion R` belongs to
`𝒞_m`. -/
theorem inZeroClass_zeroFiberCompletion {R : ℕ → Bool} (hR0 : R 0 = false) {m : ℕ}
    (hm : 1 ≤ m) (hRlt : ∀ j : ℕ, 1 ≤ j → j < m → R j = false) (hRm : R m = true) :
    InZeroClass m (zeroFiberCompletion R) := by
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [zeroFiberCompletion] using hR0
  · intro j hj1 hjm
    rw [rightCoord_zeroFiberCompletion]
    exact hRlt j hj1 hjm
  · rw [rightCoord_zeroFiberCompletion]
    exact hRm
  · intro j hj
    rw [leftCoord_zeroFiberCompletion hR0]
    by_cases hj0 : j = 0
    · subst hj0; rfl
    · rw [zeroFiberLeft_def, ite_eq_right hj0]
      split_ifs with hmod
      · rw [prefixOr_eq_false_iff]
        intro u hu1 huj
        exact hRlt u hu1 (by omega)
      · rw [hRlt j (by omega) hj]
        rfl
  · rw [leftCoord_zeroFiberCompletion hR0, zeroFiberLeft_def, ite_eq_right (by omega : m ≠ 0)]
    split_ifs with hmod
    · rw [prefixOr_eq_true_iff]
      exact ⟨m, hm, le_rfl, hRm⟩
    · have hpre : prefixOr R (m - 1) = false := by
        rw [prefixOr_eq_false_iff]
        intro u hu1 hum
        exact hRlt u hu1 (by omega)
      rw [hRm, hpre]
      rfl
  · intro j hj
    rw [leftCoord_zeroFiberCompletion hR0, zeroFiberLeft_def, ite_eq_right (by omega : j ≠ 0)]
    split_ifs with hmod
    · have hpre : prefixOr R j = true := by
        rw [prefixOr_eq_true_iff]
        exact ⟨m, hm, by omega, hRm⟩
      simp [hpre, hmod]
    · have hpre : prefixOr R (j - 1) = true := by
        rw [prefixOr_eq_true_iff]
        exact ⟨m, hm, by omega, hRm⟩
      simp [hpre, hmod]

/-- For every right half `R` with `R 0 = false`, `zeroFiberCompletion R` has identically `false`
central trace. -/
theorem trace_zeroFiberCompletion {R : ℕ → Bool} (hR0 : R 0 = false) (t : ℕ) :
    trace (zeroFiberCompletion R) t = false := by
  classical
  by_cases hex : ∃ j : ℕ, 1 ≤ j ∧ R j = true
  · let m := Nat.find hex
    have hm_spec : 1 ≤ m ∧ R m = true := Nat.find_spec hex
    have hm_min : ∀ j : ℕ, 1 ≤ j → j < m → R j = false := by
      intro j hj1 hjm
      by_contra hne
      have htrue : R j = true := by cases h : R j <;> simp_all
      exact Nat.find_min hex hjm ⟨hj1, htrue⟩
    exact trace_eq_false_of_inZeroClass
      (inZeroClass_zeroFiberCompletion hR0 hm_spec.1 hm_min hm_spec.2) t
  · push Not at hex
    have hpos : ∀ j : ℕ, 1 ≤ j → R j = false := by
      intro j hj1
      have hne := hex j hj1
      cases h : R j <;> simp_all
    rw [zeroFiberCompletion_eq_zeroConfig hR0 hpos, trace_zeroConfig]

/-- Any configuration `x` with `rightCoord x = R`, `R 0 = false`, and identically `false` central
trace equals `zeroFiberCompletion R`. -/
theorem eq_zeroFiberCompletion_of_trace_false {x : ℤ → Bool} {R : ℕ → Bool}
    (hR0 : R 0 = false) (hright : rightCoord x = R)
    (htrace : ∀ t : ℕ, trace x t = false) :
    x = zeroFiberCompletion R := by
  apply eq_of_eq_on_nonneg_of_trace_eq
  · intro i hi
    have hcast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
    have hx := congrFun hright i.toNat
    simp only [rightCoord_apply, hcast] at hx
    rw [zeroFiberCompletion_def, ite_eq_left hi, hx]
  · funext t
    rw [htrace t, trace_zeroFiberCompletion hR0 t]

/-- Zero-trace fiber classification: for a prescribed right half `R : ℕ → Bool` with `R 0 = false`,
there exists a unique configuration `x : ℤ → Bool` with `rightCoord x = R` and identically `false`
central trace. Moreover:
1. If the positive half is nonzero with least `m ≥ 1` such that `R m = true`, then `x` satisfies
   `L_j = false` for `j < m`, `L_m = true`, and `L_j = (j % 2 = 1)` for `j > m`.
2. If the positive half is zero, then `x = zeroConfig`.
3. In all cases, `x` satisfies the prefix-OR formulas `L_{2k+1} = ⋁_{j=1}^{2k+1} R_j` (`k ≥ 0`)
   and `L_{2k} = R_{2k} ∧ ¬ ⋁_{j=1}^{2k-1} R_j` (`k ≥ 1`). -/
theorem zero_trace_fiber {R : ℕ → Bool} (hR0 : R 0 = false) :
    (∃! x : ℤ → Bool, rightCoord x = R ∧ ∀ t : ℕ, trace x t = false) ∧
    ∀ x : ℤ → Bool, rightCoord x = R → (∀ t : ℕ, trace x t = false) →
      (∀ m : ℕ, 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → R j = false) → R m = true →
        (∀ j : ℕ, j < m → leftCoord x j = false) ∧
        leftCoord x m = true ∧
        (∀ j : ℕ, m < j → leftCoord x j = decide (j % 2 = 1))) ∧
      ((∀ j : ℕ, 1 ≤ j → R j = false) → x = zeroConfig) ∧
      (∀ k : ℕ, leftCoord x (2 * k + 1) = prefixOr R (2 * k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → leftCoord x (2 * k) = (R (2 * k) && !(prefixOr R (2 * k - 1)))) := by
  refine ⟨⟨zeroFiberCompletion R, ⟨funext (rightCoord_zeroFiberCompletion R),
      trace_zeroFiberCompletion hR0⟩, fun y ⟨hyR, hyTr⟩ ↦
      eq_zeroFiberCompletion_of_trace_false hR0 hyR hyTr⟩, ?_⟩
  intro x hxR hxTr
  have hxEq : x = zeroFiberCompletion R := eq_zeroFiberCompletion_of_trace_false hR0 hxR hxTr
  subst hxEq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm hRlt hRm
    have hC := inZeroClass_zeroFiberCompletion hR0 hm hRlt hRm
    exact ⟨hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2⟩
  · intro hpos
    exact zeroFiberCompletion_eq_zeroConfig hR0 hpos
  · intro k
    rw [leftCoord_zeroFiberCompletion hR0, zeroFiberLeft_odd]
  · intro k hk
    rw [leftCoord_zeroFiberCompletion hR0, zeroFiberLeft_even R hk]

/-! ### All-one fiber and universal checkerboard -/

/-- The universal checkerboard left half: `L_j = true ↔ 0 < j ∧ Even j`. -/
def oneFiberLeft (j : ℕ) : Bool :=
  decide (0 < j ∧ Even j)

/-- Definitional expansion of `oneFiberLeft`. -/
theorem oneFiberLeft_def (j : ℕ) : oneFiberLeft j = decide (0 < j ∧ Even j) := rfl

/-- Characterization of `oneFiberLeft j = true`: `0 < j ∧ Even j`. -/
@[simp, grind =]
theorem oneFiberLeft_eq_true_iff (j : ℕ) : oneFiberLeft j = true ↔ 0 < j ∧ Even j := by
  simp [oneFiberLeft]

/-- `oneFiberLeft 0 = false`. -/
@[simp]
theorem oneFiberLeft_zero : oneFiberLeft 0 = false := rfl

/-- For `j ≥ 1`, `oneFiberLeft j = decide (Even j)`. -/
theorem oneFiberLeft_of_pos {j : ℕ} (hj : 0 < j) : oneFiberLeft j = decide (Even j) := by
  simp [oneFiberLeft, hj]

/-- The all-one completion of a right half `R : ℕ → Bool`: agrees with `R` on `i ≥ 0` and with the
universal checkerboard `oneFiberLeft` on `i < 0`. -/
def oneFiberCompletion (R : ℕ → Bool) (i : ℤ) : Bool :=
  if 0 ≤ i then R i.toNat else oneFiberLeft (-i).toNat

/-- Definitional expansion of `oneFiberCompletion`. -/
theorem oneFiberCompletion_def (R : ℕ → Bool) (i : ℤ) :
    oneFiberCompletion R i = if 0 ≤ i then R i.toNat else oneFiberLeft (-i).toNat := rfl

/-- Evaluation of `oneFiberCompletion R` at a nonnegative integer `(j : ℤ)`. -/
@[simp, grind =]
theorem oneFiberCompletion_natCast (R : ℕ → Bool) (j : ℕ) :
    oneFiberCompletion R (j : ℤ) = R j := by
  simp [oneFiberCompletion]

/-- The right coordinates of `oneFiberCompletion R` recover `R`. -/
theorem rightCoord_oneFiberCompletion (R : ℕ → Bool) (j : ℕ) :
    rightCoord (oneFiberCompletion R) j = R j :=
  oneFiberCompletion_natCast R j

/-- For `j ≥ 1`, the left coordinate `L_j` of `oneFiberCompletion R` is `oneFiberLeft j`. -/
theorem leftCoord_oneFiberCompletion_of_pos (R : ℕ → Bool) {j : ℕ} (hj : 0 < j) :
    leftCoord (oneFiberCompletion R) j = oneFiberLeft j := by
  have hneg : ¬ (0 ≤ -(j : ℤ)) := by omega
  rw [leftCoord_apply, oneFiberCompletion_def, ite_eq_right hneg]
  have hto : (- -(j : ℤ)).toNat = j := by omega
  rw [hto]

/-- One Rule 30 step preserves `x 0 = true` and the universal checkerboard on all negative sites
`i < 0`, regardless of the positive right half. -/
theorem step_preserves_oneFiber {x : ℤ → Bool} (h0 : x 0 = true)
    (hL : ∀ j : ℕ, 1 ≤ j → leftCoord x j = oneFiberLeft j) :
    step x 0 = true ∧ ∀ j : ℕ, 1 ≤ j → leftCoord (step x) j = oneFiberLeft j := by
  constructor
  · have hL1 : x (-1) = false := by
      have := hL 1 le_rfl
      simpa [leftCoord_apply, oneFiberLeft] using this
    simp [step_apply, hL1, h0]
  · intro j hj
    rw [step_leftCoord x hj, hL (j + 1) (by omega), hL j hj]
    have hprev : leftCoord x (j - 1) = decide (Even (j - 1)) := by
      by_cases hj1 : j = 1
      · subst hj1
        simpa [leftCoord_apply] using h0
      · rw [hL (j - 1) (by omega), oneFiberLeft_of_pos (by omega)]
    rw [oneFiberLeft_of_pos (by omega), oneFiberLeft_of_pos (by omega), hprev]
    rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 : ¬ Even (j + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, by omega⟩
      have h2 : Even j := ⟨k, hk⟩
      simp [h1, h2]
    · have h1 : Even (j + 1) := ⟨k + 1, by omega⟩
      have h2 : ¬ Even j := by rw [Nat.not_even_iff_odd]; exact ⟨k, hk⟩
      have h3 : Even (j - 1) := ⟨k, by omega⟩
      simp [h1, h2, h3]

/-- Every iterate of `oneFiberCompletion R` (with `R 0 = true`) preserves `x 0 = true` and the
universal checkerboard left half. -/
theorem step_iterate_oneFiberCompletion {R : ℕ → Bool} (hR0 : R 0 = true) (t : ℕ) :
    (step^[t] (oneFiberCompletion R)) 0 = true ∧
      ∀ j : ℕ, 1 ≤ j → leftCoord (step^[t] (oneFiberCompletion R)) j = oneFiberLeft j := by
  induction t with
  | zero =>
    refine ⟨by simpa [oneFiberCompletion] using hR0, fun j hj ↦ ?_⟩
    exact leftCoord_oneFiberCompletion_of_pos R (by omega)
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact step_preserves_oneFiber ih.1 ih.2

/-- For every right half `R` with `R 0 = true`, `oneFiberCompletion R` has identically `true`
central trace. -/
theorem trace_oneFiberCompletion {R : ℕ → Bool} (hR0 : R 0 = true) (t : ℕ) :
    trace (oneFiberCompletion R) t = true :=
  (step_iterate_oneFiberCompletion hR0 t).1

/-- Any configuration `x` with `rightCoord x = R`, `R 0 = true`, and identically `true` central
trace equals `oneFiberCompletion R`. -/
theorem eq_oneFiberCompletion_of_trace_true {x : ℤ → Bool} {R : ℕ → Bool}
    (hR0 : R 0 = true) (hright : rightCoord x = R)
    (htrace : ∀ t : ℕ, trace x t = true) :
    x = oneFiberCompletion R := by
  apply eq_of_eq_on_nonneg_of_trace_eq
  · intro i hi
    have hcast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
    have hx := congrFun hright i.toNat
    simp only [rightCoord_apply, hcast] at hx
    rw [oneFiberCompletion_def, ite_eq_left hi, hx]
  · funext t
    rw [htrace t, trace_oneFiberCompletion hR0 t]

/-- All-one fiber classification: for a prescribed right half `R : ℕ → Bool` with `R 0 = true`,
there exists a unique configuration `x : ℤ → Bool` with `rightCoord x = R` and identically `true`
central trace; its strict left half (`j ≥ 1`) is the universal checkerboard
`L_j = true ↔ 0 < j ∧ Even j`, independent of the right tail. -/
theorem one_trace_fiber {R : ℕ → Bool} (hR0 : R 0 = true) :
    (∃! x : ℤ → Bool, rightCoord x = R ∧ ∀ t : ℕ, trace x t = true) ∧
    ∀ x : ℤ → Bool, rightCoord x = R → (∀ t : ℕ, trace x t = true) →
      ∀ j : ℕ, 1 ≤ j → (leftCoord x j = true ↔ 0 < j ∧ Even j) := by
  refine ⟨⟨oneFiberCompletion R, ⟨funext (rightCoord_oneFiberCompletion R),
      trace_oneFiberCompletion hR0⟩, fun y ⟨hyR, hyTr⟩ ↦
      eq_oneFiberCompletion_of_trace_true hR0 hyR hyTr⟩, ?_⟩
  intro x hxR hxTr j hj
  have hxEq : x = oneFiberCompletion R := eq_oneFiberCompletion_of_trace_true hR0 hxR hxTr
  subst hxEq
  rw [leftCoord_oneFiberCompletion_of_pos R (by omega), oneFiberLeft_eq_true_iff]

end Dynamics.Rule30
