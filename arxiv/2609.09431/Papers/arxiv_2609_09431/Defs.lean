module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Lee Condrey, "Finite Configurations Cannot Generate a Constant Trace in Rule 30",
arXiv:2609.09431, https://arxiv.org/abs/2609.09431. Original paper copyright (c) 2026 David Lee
Condrey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Dynamics.CellularAutomaton.LeftPermutive

/-!
# Rule 30, Finite Support, and Triangular Uniqueness

This module defines Wolfram's Rule 30 cellular automaton on `ℤ → Bool`, its central temporal trace
`Tr`, the finite-support configuration set `ℱ`, the left/right coordinate indexing `R_j = x j` and
`L_j = x (-j)`, and proves left permutivity, triangular uniqueness (both infinite and finite-prefix
forms), and Rule 90 contrast witnesses.

## Main declarations

* `Dynamics.Rule30.localRule`, `Dynamics.Rule30.step`: the Rule 30 local rule
  `(a, b, c) ↦ xor a (b || c)` and global map `radiusOneCA localRule` on `ℤ → Bool`.
* `Dynamics.Rule30.trace`: the central trace `Tr(x)_t = (step^[t] x) 0` (definitionally
  `centralTrace step x`).
* `Dynamics.Rule30.rightCoord`, `Dynamics.Rule30.leftCoord`: coordinate views `R_j = x j` and
  `L_j = x (-j)` for `j : ℕ`.
* `Dynamics.Rule30.supp`, `Dynamics.Rule30.IsFiniteSupport`, `Dynamics.Rule30.finiteConfigs`:
  support set `{i : ℤ | x i = true}`, finite-support predicate, and the set `ℱ` of finite-support
  configurations.
* `Dynamics.Rule30.isLeftPermutive_localRule`: Rule 30 is left-permutive.
* `Dynamics.Rule30.eq_on_Icc_neg_of_trace_eq_prefix`,
  `Dynamics.Rule30.eq_of_eq_on_nonneg_of_trace_eq`: finite-prefix and full triangular uniqueness
  for Rule 30.
* `Dynamics.Rule30.step_zeroConfig`, `Dynamics.Rule30.trace_zeroConfig`: invariance and zero trace
  of the identically false configuration.
* `Dynamics.Rule30.rule90LocalRule`, `Dynamics.Rule30.rule90Step`: Rule 90 local rule and
  contrast example `δ_{-1} + δ_1` showing zero center trace under Rule 90 versus escape under
  Rule 30.

## Source correspondence

Corresponds to `zero-tail-note.tex`:

- Equation `\eqref{eq:rule30}` (lines 80–86): `Dynamics.Rule30.localRule`,
  `Dynamics.Rule30.step`, `Dynamics.Rule30.isLeftPermutive_localRule`.
- Equation `\eqref{eq:notation}` and `\F` (lines 171–175): `Dynamics.Rule30.trace`,
  `Dynamics.Rule30.rightCoord`, `Dynamics.Rule30.leftCoord`, `Dynamics.Rule30.supp`,
  `Dynamics.Rule30.IsFiniteSupport`, `Dynamics.Rule30.finiteConfigs`.
- Lemma `\label{lem:unique}` (lines 182–193): `Dynamics.Rule30.eq_of_eq_on_nonneg_of_trace_eq`,
  `Dynamics.Rule30.eq_on_Ici_neg_of_trace_eq_prefix`,
  `Dynamics.Rule30.eq_on_Icc_neg_of_trace_eq_prefix`.
- Figure `\label{fig:panels}`(b,c) and Section `\ref{sec:finite}` remark (lines 95–99, 139–147,
  291–295): `Dynamics.Rule30.rule90LocalRule`, `Dynamics.Rule30.rule90Step`,
  `Dynamics.Rule30.isLeftPermutive_rule90LocalRule`,
  `Dynamics.Rule30.rule90_symmetricImpulse_trace_eq_false`,
  `Dynamics.Rule30.rule30_symmetricImpulse_trace_escape`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Dynamics.Rule30

/-! ### Rule 30 local rule, global map, trace, and support -/

/-- The local rule of Wolfram's Rule 30 cellular automaton on `Bool`:
`τ(a, b, c) = a ⊕ (b ∨ c)`. -/
def localRule (a b c : Bool) : Bool :=
  xor a (b || c)

/-- Definitional expansion of `localRule`. -/
theorem localRule_def : localRule = fun a b c ↦ xor a (b || c) := rfl

/-- Evaluation of `localRule`. -/
@[simp, grind =]
theorem localRule_apply (a b c : Bool) : localRule a b c = xor a (b || c) := rfl

/-- Rule 30 is left-permutive: for fixed center `b` and right neighbor `c`, `a ↦ localRule a b c`
is a bijection on `Bool`. -/
theorem isLeftPermutive_localRule : IsLeftPermutive localRule :=
  isLeftPermutive_xor_or

/-- The global Rule 30 cellular automaton map `F : (ℤ → Bool) → (ℤ → Bool)`. -/
def step : (ℤ → Bool) → (ℤ → Bool) :=
  radiusOneCA localRule

/-- Definitional expansion of `step`. -/
theorem step_def : step = radiusOneCA localRule := rfl

/-- Pointwise evaluation of `step` at coordinate `i : ℤ`:
`F(x)_i = x_{i-1} ⊕ (x_i ∨ x_{i+1})`. -/
@[simp, grind =]
theorem step_apply (x : ℤ → Bool) (i : ℤ) :
    step x i = xor (x (i - 1)) (x i || x (i + 1)) := by
  simp only [step, radiusOneCA_apply, localRule_apply]

/-- Rule 30 is continuous on `ℤ → Bool` for the product topology. -/
theorem continuous_step : Continuous step :=
  continuous_radiusOneCA localRule

/-- Translation equivariance of `step` and its iterates. -/
theorem step_iterate_translate (x : ℤ → Bool) (k : ℤ) (t : ℕ) (i : ℤ) :
    (step^[t] (fun j ↦ x (j + k))) i = (step^[t] x) (i + k) :=
  radiusOneCA_iterate_translate localRule x k t i

/-- The central temporal trace `Tr(x)_t = F^t(x)_0`. -/
def trace (x : ℤ → Bool) : ℕ → Bool :=
  centralTrace step x

/-- Definitional expansion of `trace`. -/
theorem trace_def (x : ℤ → Bool) : trace x = centralTrace step x := rfl

/-- Pointwise evaluation of `trace` at time `t : ℕ`. -/
@[simp, grind =]
theorem trace_apply (x : ℤ → Bool) (t : ℕ) : trace x t = (step^[t] x) 0 := rfl

/-- Time-shift identity for `trace`: `trace x (s + t) = trace (step^[t] x) s`. -/
theorem trace_add (x : ℤ → Bool) (s t : ℕ) : trace x (s + t) = trace (step^[t] x) s :=
  centralTrace_add step x s t

/-- Translating a configuration by `k` moves column `k` to the central trace. -/
theorem trace_translate (x : ℤ → Bool) (k : ℤ) (t : ℕ) :
    trace (fun j ↦ x (j + k)) t = (step^[t] x) k := by
  simpa [trace_def, step_def] using centralTrace_radiusOneCA_translate localRule x k t

/-- Right-half coordinate view `R_j(x) = x_j` for `j : ℕ`. -/
def rightCoord (x : ℤ → Bool) (j : ℕ) : Bool := x (j : ℤ)

/-- Definitional expansion of `rightCoord`. -/
theorem rightCoord_def (x : ℤ → Bool) : rightCoord x = fun j : ℕ ↦ x (j : ℤ) := rfl

/-- Pointwise evaluation of `rightCoord`. -/
@[simp, grind =]
theorem rightCoord_apply (x : ℤ → Bool) (j : ℕ) : rightCoord x j = x (j : ℤ) := rfl

/-- Left-half coordinate view `L_j(x) = x_{-j}` for `j : ℕ`. -/
def leftCoord (x : ℤ → Bool) (j : ℕ) : Bool := x (-(j : ℤ))

/-- Definitional expansion of `leftCoord`. -/
theorem leftCoord_def (x : ℤ → Bool) : leftCoord x = fun j : ℕ ↦ x (-(j : ℤ)) := rfl

/-- Pointwise evaluation of `leftCoord`. -/
@[simp, grind =]
theorem leftCoord_apply (x : ℤ → Bool) (j : ℕ) : leftCoord x j = x (-(j : ℤ)) := rfl

/-- The identically zero configuration `0 : ℤ → Bool`. -/
def zeroConfig : ℤ → Bool := fun _ ↦ false

/-- Definitional expansion of `zeroConfig`. -/
theorem zeroConfig_def : zeroConfig = fun _ ↦ false := rfl

/-- Pointwise evaluation of `zeroConfig`. -/
@[simp, grind =]
theorem zeroConfig_apply (i : ℤ) : zeroConfig i = false := rfl

/-- `step` fixes `zeroConfig`. -/
@[simp]
theorem step_zeroConfig : step zeroConfig = zeroConfig := by
  funext i
  simp [step_apply, zeroConfig_apply]

/-- Every iterate of `step` fixes `zeroConfig`. -/
@[simp]
theorem step_iterate_zeroConfig (t : ℕ) : step^[t] zeroConfig = zeroConfig :=
  Function.IsFixedPt.iterate step_zeroConfig t

/-- The central trace of `zeroConfig` is identically `false`. -/
theorem trace_zeroConfig (t : ℕ) : trace zeroConfig t = false := by
  simp [trace_apply]

/-- The support of a binary configuration `x : ℤ → Bool`: `supp(x) = {i ∈ ℤ | x i = true}`. -/
def supp (x : ℤ → Bool) : Set ℤ := {i : ℤ | x i = true}

/-- Definitional expansion of `supp`. -/
theorem supp_def (x : ℤ → Bool) : supp x = {i : ℤ | x i = true} := rfl

/-- Membership characterization for `supp`. -/
@[simp, grind =]
theorem mem_supp_iff (x : ℤ → Bool) (i : ℤ) : i ∈ supp x ↔ x i = true := Iff.rfl

/-- A configuration has empty support iff it is `zeroConfig`. -/
theorem supp_eq_empty_iff (x : ℤ → Bool) : supp x = ∅ ↔ x = zeroConfig := by
  constructor
  · intro h
    funext i
    have hi : i ∉ supp x := by simp [h]
    simp only [mem_supp_iff, Bool.not_eq_true] at hi
    exact hi
  · rintro rfl
    ext i
    simp

/-- A configuration is nonzero iff its support is nonempty. -/
theorem supp_nonempty_iff (x : ℤ → Bool) : (supp x).Nonempty ↔ x ≠ zeroConfig := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, supp_eq_empty_iff]

/-- A binary configuration has finite support if `supp x` is a finite subset of `ℤ`. -/
def IsFiniteSupport (x : ℤ → Bool) : Prop := (supp x).Finite

/-- Definitional expansion of `IsFiniteSupport`. -/
theorem isFiniteSupport_def (x : ℤ → Bool) : IsFiniteSupport x ↔ (supp x).Finite := Iff.rfl

/-- Characterization of `IsFiniteSupport`. -/
@[simp, grind =]
theorem isFiniteSupport_iff (x : ℤ → Bool) : IsFiniteSupport x ↔ (supp x).Finite := Iff.rfl

/-- The set `ℱ` of all finite-support binary configurations on `ℤ`. -/
def finiteConfigs : Set (ℤ → Bool) := {x : ℤ → Bool | IsFiniteSupport x}

/-- Definitional expansion of `finiteConfigs`. -/
theorem finiteConfigs_def : finiteConfigs = {x : ℤ → Bool | IsFiniteSupport x} := rfl

/-- Membership characterization for `finiteConfigs`. -/
@[simp, grind =]
theorem mem_finiteConfigs_iff (x : ℤ → Bool) : x ∈ finiteConfigs ↔ IsFiniteSupport x := Iff.rfl

/-- `zeroConfig` belongs to `finiteConfigs`. -/
theorem isFiniteSupport_zeroConfig : IsFiniteSupport zeroConfig := by
  simp [isFiniteSupport_iff, (supp_eq_empty_iff zeroConfig).mpr rfl]

/-- Translation preserves finite support. -/
theorem isFiniteSupport_translate {x : ℤ → Bool} (hx : IsFiniteSupport x) (k : ℤ) :
    IsFiniteSupport (fun j ↦ x (j + k)) := by
  have hsub : supp (fun j ↦ x (j + k)) = (fun j : ℤ ↦ j + k) ⁻¹' supp x := rfl
  rw [isFiniteSupport_iff, hsub]
  exact hx.preimage (add_left_injective k).injOn

/-- One Rule 30 step maps configurations supported in `s` into configurations supported in the
1-neighborhood of `s`, and hence preserves finite support. -/
theorem isFiniteSupport_step {x : ℤ → Bool} (hx : IsFiniteSupport x) :
    IsFiniteSupport (step x) := by
  rw [isFiniteSupport_iff] at hx ⊢
  have hsub : supp (step x) ⊆
      ((fun j ↦ j + 1) '' supp x) ∪ supp x ∪ ((fun j ↦ j - 1) '' supp x) := by
    intro i hi
    simp only [mem_supp_iff, step_apply] at hi
    by_cases hL : x (i - 1) = true
    · left; left
      exact ⟨i - 1, hL, sub_add_cancel i 1⟩
    · by_cases hC : x i = true
      · left; right
        exact hC
      · by_cases hR : x (i + 1) = true
        · right
          exact ⟨i + 1, hR, add_sub_cancel_right i 1⟩
        · simp only [Bool.not_eq_true] at hL hC hR
          simp [hL, hC, hR] at hi
  exact ((hx.image _).union hx |>.union (hx.image _)).subset hsub

/-- Every iterate of `step` preserves finite support. -/
theorem isFiniteSupport_step_iterate {x : ℤ → Bool} (hx : IsFiniteSupport x) (t : ℕ) :
    IsFiniteSupport (step^[t] x) := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact isFiniteSupport_step ih

/-! ### Triangular uniqueness and light-cone locality for Rule 30 -/

/-- Light-cone locality for Rule 30 central traces: agreement on `[-t, t]` implies equal central
trace at time `t`. -/
theorem trace_eq_of_eq_on_Icc {x y : ℤ → Bool} {t : ℕ}
    (h : ∀ j : ℤ, -(t : ℤ) ≤ j → j ≤ (t : ℤ) → x j = y j) :
    trace x t = trace y t :=
  centralTrace_eq_of_eq_on_Icc localRule h

/-- Finite-prefix triangular uniqueness for Rule 30 (half-line form): if `x` and `y` agree on
`i ≥ 0` and their central traces agree for `0 ≤ t ≤ r`, then `x i = y i` for all `i ≥ -r`. -/
theorem eq_on_Ici_neg_of_trace_eq_prefix {x y : ℤ → Bool} {r : ℕ}
    (hright : ∀ i : ℤ, 0 ≤ i → x i = y i)
    (htrace : ∀ t : ℕ, t ≤ r → trace x t = trace y t) :
    ∀ i : ℤ, -(r : ℤ) ≤ i → x i = y i :=
  eq_on_Ici_neg_of_centralTrace_eq_prefix isLeftPermutive_localRule hright htrace

/-- Finite-prefix triangular uniqueness for Rule 30 on `[-r, -1]`: if `x` and `y` agree on `i ≥ 0`
and their central traces agree for `0 ≤ t ≤ r`, then `x i = y i` for `-r ≤ i ≤ -1`. -/
theorem eq_on_Icc_neg_of_trace_eq_prefix {x y : ℤ → Bool} {r : ℕ}
    (hright : ∀ i : ℤ, 0 ≤ i → x i = y i)
    (htrace : ∀ t : ℕ, t ≤ r → trace x t = trace y t) :
    ∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ -1 → x i = y i :=
  eq_on_Icc_neg_of_centralTrace_eq_prefix isLeftPermutive_localRule hright htrace

/-- Full triangular uniqueness for Rule 30: if `x` and `y` agree at every coordinate `i ≥ 0` and
have the same central trace, then `x = y`. -/
theorem eq_of_eq_on_nonneg_of_trace_eq {x y : ℤ → Bool}
    (hright : ∀ i : ℤ, 0 ≤ i → x i = y i)
    (htrace : trace x = trace y) :
    x = y :=
  eq_of_eq_on_nonneg_of_centralTrace_eq isLeftPermutive_localRule hright htrace

/-! ### Rule 90 contrast: left permutivity alone does not exclude finite zero-trace rows -/

/-- The local rule of Wolfram's Rule 90 cellular automaton: `τ_{90}(a, b, c) = a ⊕ c`. -/
def rule90LocalRule (a _b c : Bool) : Bool := xor a c

/-- Definitional expansion of `rule90LocalRule`. -/
theorem rule90LocalRule_def : rule90LocalRule = fun a _ c ↦ xor a c := rfl

/-- Evaluation of `rule90LocalRule`. -/
@[simp, grind =]
theorem rule90LocalRule_apply (a b c : Bool) : rule90LocalRule a b c = xor a c := rfl

/-- Rule 90 is also left-permutive. -/
theorem isLeftPermutive_rule90LocalRule : IsLeftPermutive rule90LocalRule := by
  intro b c
  constructor
  · intro a₁ a₂ h
    cases a₁ <;> cases a₂ <;> cases c <;> simp_all [rule90LocalRule_apply]
  · intro y
    refine ⟨xor y c, ?_⟩
    cases y <;> cases c <;> rfl

/-- The global Rule 90 cellular automaton map on `ℤ → Bool`. -/
def rule90Step : (ℤ → Bool) → (ℤ → Bool) :=
  radiusOneCA rule90LocalRule

/-- Definitional expansion of `rule90Step`. -/
theorem rule90Step_def : rule90Step = radiusOneCA rule90LocalRule := rfl

/-- Pointwise evaluation of `rule90Step`. -/
@[simp, grind =]
theorem rule90Step_apply (x : ℤ → Bool) (i : ℤ) :
    rule90Step x i = xor (x (i - 1)) (x (i + 1)) := by
  simp only [rule90Step, radiusOneCA_apply, rule90LocalRule_apply]

/-- The symmetric two-impulse finite configuration `x = δ_{-1} + δ_1` with ones at `{-1, 1}`. -/
def symmetricImpulse : ℤ → Bool := fun i ↦ decide (i = -1 ∨ i = 1)

/-- Definitional expansion of `symmetricImpulse`. -/
theorem symmetricImpulse_def : symmetricImpulse = fun i ↦ decide (i = -1 ∨ i = 1) := rfl

/-- Pointwise evaluation of `symmetricImpulse`. -/
@[simp, grind =]
theorem symmetricImpulse_apply (i : ℤ) :
    symmetricImpulse i = decide (i = -1 ∨ i = 1) := rfl

/-- `symmetricImpulse` is a nonzero finite-support configuration. -/
theorem symmetricImpulse_mem_finiteConfigs_and_ne_zero :
    symmetricImpulse ∈ finiteConfigs ∧ symmetricImpulse ≠ zeroConfig := by
  refine ⟨?_, ?_⟩
  · rw [mem_finiteConfigs_iff, isFiniteSupport_iff]
    have hsub : supp symmetricImpulse ⊆ ({(-1 : ℤ), 1} : Set ℤ) := by
      intro i hi
      simpa [mem_supp_iff, symmetricImpulse_apply] using hi
    exact (Set.finite_singleton (-1 : ℤ) |>.union (Set.finite_singleton 1)).subset hsub
  · intro h
    have h1 := congrFun h 1
    simp [symmetricImpulse_apply] at h1

private lemma rule90Step_even_symmetric {x : ℤ → Bool} (hsym : ∀ i : ℤ, x (-i) = x i) :
    ∀ i : ℤ, rule90Step x (-i) = rule90Step x i := by
  intro i
  simp only [rule90Step_apply]
  have h1 : -i - 1 = -(i + 1) := by omega
  have h2 : -i + 1 = -(i - 1) := by omega
  rw [h1, h2, hsym (i + 1), hsym (i - 1), Bool.xor_comm]

private lemma rule90Step_iterate_even_symmetric {x : ℤ → Bool} (hsym : ∀ i : ℤ, x (-i) = x i)
    (t : ℕ) : ∀ i : ℤ, (rule90Step^[t] x) (-i) = (rule90Step^[t] x) i := by
  induction t with
  | zero => exact hsym
  | succ t ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact rule90Step_even_symmetric ih i

/-- Under Rule 90, the nonzero finite configuration `δ_{-1} + δ_1` keeps central trace identically
`false` for all `t : ℕ`. -/
theorem rule90_symmetricImpulse_trace_eq_false (t : ℕ) :
    centralTrace rule90Step symmetricImpulse t = false := by
  have hsym : ∀ i : ℤ, symmetricImpulse (-i) = symmetricImpulse i := by
    intro i
    simp only [symmetricImpulse_apply]
    by_cases h1 : i = -1
    · subst h1; decide
    · by_cases h2 : i = 1
      · subst h2; decide
      · have h3 : -i ≠ -1 := by omega
        have h4 : -i ≠ 1 := by omega
        simp [h1, h2, h3, h4]
  cases t with
  | zero =>
    simp [centralTrace_apply, symmetricImpulse_apply]
  | succ t =>
    rw [centralTrace_apply, Function.iterate_succ_apply', rule90Step_apply]
    have h := rule90Step_iterate_even_symmetric hsym t 1
    have hm1 : (0 : ℤ) - 1 = -1 := by omega
    have hp1 : (0 : ℤ) + 1 = 1 := by omega
    rw [hm1, hp1, h, Bool.xor_self]

/-- Under Rule 30, the same finite configuration `δ_{-1} + δ_1` escapes the zero center at time
`t = 3` (with `Tr_0 = Tr_1 = Tr_2 = false` and `Tr_3 = true`, matching the sharp `w = 1` horizon).
-/
theorem rule30_symmetricImpulse_trace_escape :
    trace symmetricImpulse 0 = false ∧
      trace symmetricImpulse 1 = false ∧
      trace symmetricImpulse 2 = false ∧
      trace symmetricImpulse 3 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · simp [trace_apply, step_apply, symmetricImpulse_apply]
  · simp [trace_apply, Function.iterate_succ_apply', step_apply, symmetricImpulse_apply]
  · simp [trace_apply, Function.iterate_succ_apply', step_apply, symmetricImpulse_apply]

end Dynamics.Rule30
