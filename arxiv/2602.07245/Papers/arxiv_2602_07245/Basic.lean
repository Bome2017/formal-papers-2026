module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Collins, "Computing with
   Continued Logarithms", arXiv:2602.07245, https://arxiv.org/abs/2602.07245. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continued Logarithms and Dynamical System Representations

Formalization of Section 1 of Michael J. Collins, *Computing with Continued Logarithms*
(`arXiv:2602.07245`, 2026):
- Compact continued logarithm terms `k = ⌊log₂ x⌋` and remainders `y = (2⁻ᵏ x - 1)⁻¹` for `x > 1`
  (`eq:CLdefinition`).
- Dynamical system representations `g` on `[1, ∞)` (`eq:dynSys`), the impatient system `g'` on
  `(0, ∞)`, and the natural system `ĝ` on `(0, ∞)`.
- Run-length equivalence between compact integer continued logarithms `[a₀, a₁, …]` and binary
  dynamical system streams over `{0, 1}`.
- Interval enclosure, common-prefix transfer, and convergence of finite continued logarithm
  approximations.
- Worked representations of `19`, `π`, `e`, the golden ratio `φ`, `φ⁻¹`, and `1/19`.

## Source correspondence
- Section 1 (`eq:CLdefinition`, `eq:CLpi`, `eq:CLe`): `clTerm`, `clNext`, `compactCLOrbit`,
  `compactCLTerm`, `evalCompactCL`, `evalCompactCL_nineteen`, `compactCLPrefix_nineteen`,
  `rat_compactCL_terminates`, `pi_compactCLPrefix`, `exp_one_compactCLPrefix`,
  `goldenRatio_dynCLStream`.
- Section 1.1 (`eq:dynSys`): `dynStep`, `dynBit`, `dynOrbit`, `dynCLStream`, `evalDynCL`,
  `compactToDynBits`, `evalDynCL_compactToDynBits`, `evalDynCL_nineteen`,
  `rat_dynOrbit_terminates`.
- Section 1.2: `impatientStep`, `impatientStep_of_pos_lt_one`, `naturalStep`,
  `naturalStep_of_pos_lt_one`, `evalNaturalCompactCL`, `evalSignedCL`,
  `evalSignedCL_zero_impatient`, `evalNaturalCompactCL_inv_nineteen`,
  `inv_goldenRatio_naturalPrefix`, `inv_goldenRatio_naturalCLTerm`.

## Formalization Notes
- Section 1.2 (line 144): `1/19` is printed as `[-5, 0, 0, 1, 3, 1]` (which evaluates to
  `51/1024`); the true natural compact CL is `[-5, 0, 1, 3, 1]`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2602_07245

open Real Filter Topology

/-! ### Compact Continued Logarithms (`eq:CLdefinition`) -/

/-- The leading continued logarithm term `k = ⌊log₂ x⌋` for `x ≥ 1`, defined via binary logarithm
of `⌊x⌋₊` so `2 ^ k ≤ x < 2 ^ (k + 1)`. -/
noncomputable def clTerm (x : ℝ) : ℕ :=
  Nat.log 2 ⌊x⌋₊

/-- Lower bound `2 ^ clTerm x ≤ x` for `x ≥ 1`. -/
theorem two_pow_clTerm_le {x : ℝ} (hx : 1 ≤ x) : (2 : ℝ) ^ clTerm x ≤ x := by
  have hfl : ⌊x⌋₊ ≠ 0 := Nat.ne_of_gt (Nat.floor_pos.mpr hx)
  have hlog : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hfl
  exact le_trans (by exact_mod_cast hlog) (Nat.floor_le (zero_le_one.trans hx))

/-- Strict upper bound `x < 2 ^ (clTerm x + 1)` for all `x : ℝ`. -/
theorem lt_two_pow_clTerm_succ (x : ℝ) : x < (2 : ℝ) ^ (clTerm x + 1) := by
  have hlog : ⌊x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊
  have hfl : x < (⌊x⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one x
  have hcast : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 ⌊x⌋₊ + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlog
  push_cast at hfl hcast
  exact lt_of_lt_of_le hfl hcast

/-- Characterization of `clTerm x` by the dyadic bracket `2 ^ k ≤ x < 2 ^ (k + 1)`. -/
theorem clTerm_eq_iff {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    clTerm x = k ↔ (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1) := by
  constructor
  · rintro rfl
    exact ⟨two_pow_clTerm_le hx, lt_two_pow_clTerm_succ x⟩
  · rintro ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : clTerm x + 1 ≤ k := Nat.succ_le_of_lt hlt
      have h2 : (2 : ℝ) ^ (clTerm x + 1) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) h1
      linarith [lt_two_pow_clTerm_succ x]
    · have h1 : k + 1 ≤ clTerm x := Nat.succ_le_of_lt hgt
      have h2 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ clTerm x :=
        pow_le_pow_right₀ (by norm_num) h1
      linarith [two_pow_clTerm_le hx]

/-- Agreement of `(clTerm x : ℤ)` with `⌊Real.logb 2 x⌋` for `x ≥ 1`. -/
theorem clTerm_eq_floor_logb {x : ℝ} (hx : 1 ≤ x) :
    (clTerm x : ℤ) = ⌊Real.logb 2 x⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlo : (2 : ℝ) ^ clTerm x ≤ x := two_pow_clTerm_le hx
  have hhi : x < (2 : ℝ) ^ (clTerm x + 1) := lt_two_pow_clTerm_succ x
  constructor
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hx0]
    exact_mod_cast hlo
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx0]
    exact_mod_cast hhi

/-- The next continued logarithm remainder `y = (2⁻ᵏ x - 1)⁻¹` in `x = 2ᵏ (1 + 1 / y)`. -/
noncomputable def clNext (x : ℝ) : ℝ :=
  (x / (2 : ℝ) ^ clTerm x - 1)⁻¹

/-- Fundamental recursive decomposition `x = 2ᵏ (1 + 1 / clNext x)` and `1 < clNext x`
whenever `x ≥ 1` is not an exact power `2 ^ clTerm x`. -/
theorem eq_two_pow_mul_one_add_inv_clNext {x : ℝ} (hx : 1 ≤ x)
    (hne : x ≠ (2 : ℝ) ^ clTerm x) :
    x = (2 : ℝ) ^ clTerm x * (1 + (clNext x)⁻¹) ∧ 1 < clNext x := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ clTerm x := by positivity
  have hlo : (2 : ℝ) ^ clTerm x < x := lt_of_le_of_ne (two_pow_clTerm_le hx) hne.symm
  have hhi : x < (2 : ℝ) ^ (clTerm x + 1) := lt_two_pow_clTerm_succ x
  have hdiv_gt : 1 < x / (2 : ℝ) ^ clTerm x := (one_lt_div hpow_pos).mpr hlo
  have hdiv_lt : x / (2 : ℝ) ^ clTerm x < 2 := by
    rw [div_lt_iff₀ hpow_pos]
    simpa [pow_succ'] using hhi
  have hsub_pos : 0 < x / (2 : ℝ) ^ clTerm x - 1 := by linarith
  have hsub_lt : x / (2 : ℝ) ^ clTerm x - 1 < 1 := by linarith
  refine ⟨?_, ?_⟩
  · simp only [clNext, inv_inv]
    field_simp [hpow_pos.ne']
    ring
  · simpa [clNext] using one_lt_inv₀ hsub_pos |>.mpr hsub_lt

/-- Iterated remainder orbit of `x` under `clNext`. -/
noncomputable def compactCLOrbit : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => clNext (compactCLOrbit n x)

/-- The `n`-th compact continued logarithm term `aₙ` of `x`. -/
noncomputable def compactCLTerm (x : ℝ) (n : ℕ) : ℕ :=
  clTerm (compactCLOrbit n x)

/-- The prefix `[a₀, …, aₙ₋₁]` of compact continued logarithm terms of `x`. -/
noncomputable def compactCLPrefix (x : ℝ) (n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n ↦ compactCLTerm x i.val)

/-- Real value of a finite compact continued logarithm `[a₀, …, aₙ]`, with `[]` evaluating to `1`
(the terminating state `y = ∞` in `2ᵏ(1 + 1/∞)`). -/
noncomputable def evalCompactCL : List ℕ → ℝ
  | [] => 1
  | [a] => (2 : ℝ) ^ a
  | a :: b :: rest => (2 : ℝ) ^ a * (1 + (evalCompactCL (b :: rest))⁻¹)

/-! ### Dynamical System Representation (`eq:dynSys`) -/

/-- One step of the continued logarithm dynamical system `g` on `[1, ∞)` (`eq:dynSys`):
`x / 2` if `x ≥ 2`, `(x - 1)⁻¹` if `1 < x < 2`, and `1` (terminated) otherwise. -/
noncomputable def dynStep (x : ℝ) : ℝ :=
  if 2 ≤ x then x / 2 else if 1 < x then (x - 1)⁻¹ else 1

theorem dynStep_def (x : ℝ) :
    dynStep x = if 2 ≤ x then x / 2 else if 1 < x then (x - 1)⁻¹ else 1 := rfl

/-- Output symbol in `Fin 2` emitted at `x`: `1` if `x ≥ 2`, `0` if `1 < x < 2`. -/
noncomputable def dynBit (x : ℝ) : Fin 2 :=
  if 2 ≤ x then 1 else 0

theorem dynBit_def (x : ℝ) : dynBit x = if 2 ≤ x then 1 else 0 := rfl

/-- Orbit `g^[n](x)` under the dynamical system `g`. -/
noncomputable def dynOrbit : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => dynStep (dynOrbit n x)

@[simp] theorem dynOrbit_zero (x : ℝ) : dynOrbit 0 x = x := rfl

@[simp] theorem dynOrbit_succ (n : ℕ) (x : ℝ) : dynOrbit (n + 1) x = dynOrbit n (dynStep x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dynOrbit, ih]; rfl

/-- Binary continued logarithm stream `n ↦ dynBit (g^[n](x))` of `x`. -/
noncomputable def dynCLStream (x : ℝ) (n : ℕ) : Fin 2 :=
  dynBit (dynOrbit n x)

theorem dynCLStream_def (x : ℝ) (n : ℕ) : dynCLStream x n = dynBit (dynOrbit n x) := rfl

/-- Reconstructs a real number in `[1, ∞)` from a finite binary continued logarithm word,
starting at termination `1` (`[] ↦ 1`, `1 :: bs ↦ 2 * evalDynCL bs`,
`0 :: bs ↦ 1 + (evalDynCL bs)⁻¹`). -/
noncomputable def evalDynCL : List (Fin 2) → ℝ
  | [] => 1
  | b :: bs => if b = 1 then 2 * evalDynCL bs else 1 + (evalDynCL bs)⁻¹

/-- Reconstructs `x` from a binary continued logarithm prefix `bs` and an arbitrary tail `t`. -/
noncomputable def evalDynCLWith : List (Fin 2) → ℝ → ℝ
  | [], t => t
  | b :: bs, t => if b = 1 then 2 * evalDynCLWith bs t else 1 + (evalDynCLWith bs t)⁻¹

@[simp] theorem evalDynCLWith_nil (t : ℝ) : evalDynCLWith [] t = t := rfl

@[simp] theorem evalDynCLWith_cons (b : Fin 2) (bs : List (Fin 2)) (t : ℝ) :
    evalDynCLWith (b :: bs) t =
      if b = 1 then 2 * evalDynCLWith bs t else 1 + (evalDynCLWith bs t)⁻¹ := rfl

@[simp]
theorem evalDynCLWith_one (bs : List (Fin 2)) : evalDynCLWith bs 1 = evalDynCL bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [evalDynCLWith, evalDynCL, ih]

/-- Run-length encoding converting a compact integer continued logarithm `[a₀, …, aₙ]` into its
binary dynamical-system representation (`aᵢ` ones followed by `0` before the last term, and `aₙ`
ones at termination). -/
def compactToDynBits : List ℕ → List (Fin 2)
  | [] => []
  | [a] => List.replicate a 1
  | a :: b :: rest => List.replicate a 1 ++ 0 :: compactToDynBits (b :: rest)

private theorem evalDynCLWith_replicate_one (k : ℕ) (t : ℝ) :
    evalDynCLWith (List.replicate k 1) t = (2 : ℝ) ^ k * t := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, ih, pow_succ', mul_assoc]

private theorem evalDynCLWith_append (bs₁ bs₂ : List (Fin 2)) (t : ℝ) :
    evalDynCLWith (bs₁ ++ bs₂) t = evalDynCLWith bs₁ (evalDynCLWith bs₂ t) := by
  induction bs₁ with
  | nil => rfl
  | cons b bs₁ ih => simp [evalDynCLWith, ih]

/-- Exact value equivalence between compact continued logarithms and their binary run-length
dynamical system representations. -/
theorem evalDynCL_compactToDynBits (L : List ℕ) :
    evalDynCL (compactToDynBits L) = evalCompactCL L := by
  rw [← evalDynCLWith_one]
  induction L with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [compactToDynBits, evalCompactCL, evalDynCLWith_replicate_one, mul_one]
    | cons b tail =>
      simp only [compactToDynBits, evalCompactCL, evalDynCLWith_append,
        evalDynCLWith_replicate_one, evalDynCLWith, zero_ne_one, ↓reduceIte]
      rw [ih]

/-- Applying `dynOrbit k` to `(2 : ℝ) ^ k * y` (with `1 ≤ y`) emits `k` ones and lands at `y`. -/
theorem dynOrbit_two_pow_mul {y : ℝ} (hy : 1 ≤ y) (k : ℕ) :
    dynOrbit k ((2 : ℝ) ^ k * y) = y ∧ ∀ i < k, dynCLStream ((2 : ℝ) ^ k * y) i = 1 := by
  induction k with
  | zero => simp [dynOrbit]
  | succ k ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hge2 : 2 ≤ (2 : ℝ) ^ (k + 1) * y := by
      calc (2 : ℝ) = 2 * (1 * 1) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ k * y) := by gcongr
        _ = (2 : ℝ) ^ (k + 1) * y := by ring
    have hstep0 : dynStep ((2 : ℝ) ^ (k + 1) * y) = (2 : ℝ) ^ k * y := by
      simp only [dynStep, hge2, ↓reduceIte]
      ring
    have horb : ∀ m : ℕ, dynOrbit (m + 1) ((2 : ℝ) ^ (k + 1) * y) =
        dynOrbit m ((2 : ℝ) ^ k * y) := by
      intro m
      induction m with
      | zero => simpa [dynOrbit] using hstep0
      | succ m ihm => rw [dynOrbit, ihm]; rfl
    refine ⟨?_, ?_⟩
    · rw [horb k]
      exact ih.1
    · intro i hi
      cases i with
      | zero =>
        simp [dynCLStream, dynOrbit, dynBit, hge2]
      | succ i =>
        simp only [dynCLStream, horb i]
        exact ih.2 i (Nat.lt_of_succ_lt_succ hi)

/-- For `1 < x < 2`, one dynamical step emits `0` and maps `x` to `(x - 1)⁻¹ > 1`. -/
theorem dynStep_of_gt_one_lt_two {x : ℝ} (h1 : 1 < x) (h2 : x < 2) :
    dynBit x = 0 ∧ dynStep x = (x - 1)⁻¹ ∧ 1 < dynStep x := by
  have hnot2 : ¬ (2 ≤ x) := not_le.mpr h2
  have hsub_pos : 0 < x - 1 := by linarith
  have hsub_lt : x - 1 < 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp [dynBit, hnot2]
  · simp [dynStep, hnot2, h1]
  · simp only [dynStep, hnot2, h1, ↓reduceIte]
    exact one_lt_inv₀ hsub_pos |>.mpr hsub_lt

/-- Exact reconstruction of `x` from any prefix of its dynamical system orbit. -/
theorem eq_evalDynCLWith_of_prefix {x : ℝ} (hx : 1 ≤ x) (bs : List (Fin 2))
    (hgt : ∀ i < bs.length, 1 < dynOrbit i x)
    (hbit : ∀ (i : ℕ) (hi : i < bs.length), dynCLStream x i = bs[i]) :
    x = evalDynCLWith bs (dynOrbit bs.length x) ∧ 1 ≤ dynOrbit bs.length x := by
  induction bs generalizing x with
  | nil =>
    simpa [dynOrbit, evalDynCLWith] using hx
  | cons b bs ih =>
    have hx1 : 1 < x := by simpa [dynOrbit] using hgt 0 (by simp)
    have hb0 : dynBit x = b := hbit 0 (by simp)
    have horb_shift : ∀ m : ℕ, dynOrbit (m + 1) x = dynOrbit m (dynStep x) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [dynOrbit, ihm]; rfl
    have hstep_ge : 1 ≤ dynStep x := by
      by_cases h2 : 2 ≤ x
      · simp only [dynStep, h2, ↓reduceIte]
        linarith
      · exact (dynStep_of_gt_one_lt_two hx1 (lt_of_not_ge h2)).2.2.le
    obtain ⟨hrec, htail⟩ := ih (x := dynStep x) hstep_ge
      (fun i hi ↦ by simpa [horb_shift i] using hgt (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi ↦ by
        simpa [dynCLStream, horb_shift i] using hbit (i + 1) (Nat.succ_lt_succ hi))
    have hstep_eq : x = if b = 1 then 2 * dynStep x else 1 + (dynStep x)⁻¹ := by
      by_cases h2 : 2 ≤ x
      · have hb : b = 1 := by simp [← hb0, dynBit, h2]
        simp only [hb, ↓reduceIte, dynStep, h2]
        ring
      · have hb : b = 0 := by simp [← hb0, dynBit, h2]
        simp only [hb, zero_ne_one, ↓reduceIte, dynStep, h2, hx1, inv_inv]
        ring
    refine ⟨?_, by simpa [horb_shift bs.length] using htail⟩
    calc x = if b = 1 then 2 * dynStep x else 1 + (dynStep x)⁻¹ := hstep_eq
      _ = if b = 1 then 2 * evalDynCLWith bs (dynOrbit bs.length (dynStep x))
          else 1 + (evalDynCLWith bs (dynOrbit bs.length (dynStep x)))⁻¹ := by rw [← hrec]
      _ = evalDynCLWith (b :: bs) (dynOrbit (b :: bs).length x) := by
          simp only [List.length_cons, horb_shift bs.length, evalDynCLWith]

/-! ### Prefix Interval Enclosure & Common-Prefix Transfer -/

/-- Number of `0` bits in a binary continued logarithm prefix. -/
def zeroCount (bs : List (Fin 2)) : ℕ :=
  bs.count 0

private lemma evalDynCLWith_pos (bs : List (Fin 2)) {t : ℝ} (ht : 0 < t) :
    0 < evalDynCLWith bs t := by
  induction bs with
  | nil => simpa [evalDynCLWith] using ht
  | cons b bs ih =>
    fin_cases b
    · simp only [evalDynCLWith, Fin.zero_eta, zero_ne_one, ↓reduceIte]; positivity
    · simp only [evalDynCLWith, Fin.mk_one, ↓reduceIte]; positivity

private lemma one_le_evalDynCLWith (bs : List (Fin 2)) {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ evalDynCLWith bs t := by
  induction bs with
  | nil => simpa [evalDynCLWith] using ht
  | cons b bs ih =>
    fin_cases b
    · simp only [evalDynCLWith, Fin.zero_eta, zero_ne_one, ↓reduceIte]
      have hpos : 0 < (evalDynCLWith bs t)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le ih)
      linarith
    · simp only [evalDynCLWith, Fin.mk_one, ↓reduceIte]
      linarith

/-- Alternating monotonicity of `t ↦ evalDynCLWith bs t` on `(0, ∞)` according to the parity of
`zeroCount bs`. -/
theorem evalDynCLWith_mono_parity (bs : List (Fin 2)) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hle : t₁ ≤ t₂) :
    if Even (zeroCount bs) then evalDynCLWith bs t₁ ≤ evalDynCLWith bs t₂
    else evalDynCLWith bs t₂ ≤ evalDynCLWith bs t₁ := by
  induction bs with
  | nil => simp [zeroCount, evalDynCLWith, hle]
  | cons b bs ih =>
    have hpos₁ : 0 < evalDynCLWith bs t₁ := evalDynCLWith_pos bs ht₁
    have hpos₂ : 0 < evalDynCLWith bs t₂ := evalDynCLWith_pos bs ht₂
    fin_cases b
    · have hzc : zeroCount (0 :: bs) = zeroCount bs + 1 := by
        simp [zeroCount, add_comm]
      simp only [Fin.zero_eta, hzc, Nat.even_add_one, evalDynCLWith, zero_ne_one, ↓reduceIte]
      by_cases hev : Even (zeroCount bs)
      · simp only [hev, ↓reduceIte, not_true_eq_false] at ih ⊢
        have hinv : (evalDynCLWith bs t₂)⁻¹ ≤ (evalDynCLWith bs t₁)⁻¹ :=
          inv_anti₀ hpos₁ ih
        linarith
      · simp only [hev, ↓reduceIte, not_false_eq_true] at ih ⊢
        have hinv : (evalDynCLWith bs t₁)⁻¹ ≤ (evalDynCLWith bs t₂)⁻¹ :=
          inv_anti₀ hpos₂ ih
        linarith
    · have hzc : zeroCount (1 :: bs) = zeroCount bs := by
        simp [zeroCount]
      simp only [Fin.mk_one, hzc, evalDynCLWith, ↓reduceIte]
      split_ifs at ih ⊢ <;> linarith

/-- Lipschitz contraction bound for `evalDynCLWith bs` on `[1, ∞)`: each `0` bit shrinks the
interval width by at least a factor of `2` after the initial `1` bits. -/
theorem evalDynCLWith_dist_le (bs : List (Fin 2)) {t₁ t₂ : ℝ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    |evalDynCLWith bs t₁ - evalDynCLWith bs t₂| ≤
      (2 : ℝ) ^ bs.length * ((1 / 2 : ℝ) ^ zeroCount bs) * |t₁ - t₂| := by
  induction bs with
  | nil => simp [zeroCount, evalDynCLWith]
  | cons b bs ih =>
    have hge₁ : 1 ≤ evalDynCLWith bs t₁ := one_le_evalDynCLWith bs ht₁
    have hge₂ : 1 ≤ evalDynCLWith bs t₂ := one_le_evalDynCLWith bs ht₂
    fin_cases b
    · have hzc : zeroCount (0 :: bs) = zeroCount bs + 1 := by
        simp [zeroCount, add_comm]
      have hsub : (1 + (evalDynCLWith bs t₁)⁻¹) - (1 + (evalDynCLWith bs t₂)⁻¹) =
          (evalDynCLWith bs t₂ - evalDynCLWith bs t₁) /
            (evalDynCLWith bs t₁ * evalDynCLWith bs t₂) := by
        field_simp [(zero_lt_one.trans_le hge₁).ne', (zero_lt_one.trans_le hge₂).ne']
        ring
      have hprod : 1 ≤ evalDynCLWith bs t₁ * evalDynCLWith bs t₂ :=
        one_le_mul_of_one_le_of_one_le hge₁ hge₂
      have habs : |(evalDynCLWith bs t₂ - evalDynCLWith bs t₁) /
          (evalDynCLWith bs t₁ * evalDynCLWith bs t₂)| ≤
          |evalDynCLWith bs t₁ - evalDynCLWith bs t₂| := by
        rw [abs_div, abs_of_pos (zero_lt_one.trans_le hprod), abs_sub_comm]
        exact div_le_self (abs_nonneg _) hprod
      simp only [Fin.zero_eta, evalDynCLWith, zero_ne_one, ↓reduceIte, List.length_cons, hzc]
      rw [hsub]
      calc |(evalDynCLWith bs t₂ - evalDynCLWith bs t₁) /
              (evalDynCLWith bs t₁ * evalDynCLWith bs t₂)|
          ≤ |evalDynCLWith bs t₁ - evalDynCLWith bs t₂| := habs
        _ ≤ (2 : ℝ) ^ bs.length * (1 / 2 : ℝ) ^ zeroCount bs * |t₁ - t₂| := ih
        _ = (2 : ℝ) ^ (bs.length + 1) * (1 / 2 : ℝ) ^ (zeroCount bs + 1) * |t₁ - t₂| := by
            rw [pow_succ', pow_succ']
            ring
    · have hzc : zeroCount (1 :: bs) = zeroCount bs := by
        simp [zeroCount]
      simp only [Fin.mk_one, evalDynCLWith, ↓reduceIte, List.length_cons, hzc]
      have h2 : |2 * evalDynCLWith bs t₁ - 2 * evalDynCLWith bs t₂| =
          2 * |evalDynCLWith bs t₁ - evalDynCLWith bs t₂| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h2, pow_succ']
      nlinarith [ih]

/-- Common-prefix transfer: if `L ≤ x ≤ U` and both `L` and `U` follow the binary continued
logarithm prefix `bs` (without terminating before `bs.length`), then `x` has the same binary
continued logarithm prefix `bs`. -/
theorem dynCLStream_eq_of_mem_Icc {L U x : ℝ} (hLU : L ≤ x) (hxU : x ≤ U) (bs : List (Fin 2))
    (hL_gt : ∀ i < bs.length, 1 < dynOrbit i L)
    (hU_gt : ∀ i < bs.length, 1 < dynOrbit i U)
    (hL_bit : ∀ (i : ℕ) (hi : i < bs.length), dynCLStream L i = bs[i])
    (hU_bit : ∀ (i : ℕ) (hi : i < bs.length), dynCLStream U i = bs[i]) :
    ∀ (i : ℕ) (hi : i < bs.length), dynCLStream x i = bs[i] ∧ 1 < dynOrbit i x := by
  induction bs generalizing L U x with
  | nil => intro i hi; simp at hi
  | cons b bs ih =>
    have hL1 : 1 < L := by simpa [dynOrbit] using hL_gt 0 (by simp)
    have hU1 : 1 < U := by simpa [dynOrbit] using hU_gt 0 (by simp)
    have hx1 : 1 < x := lt_of_lt_of_le hL1 hLU
    have hbL : dynBit L = b := hL_bit 0 (by simp)
    have hbU : dynBit U = b := hU_bit 0 (by simp)
    have horb_shift : ∀ (z : ℝ) (m : ℕ), dynOrbit (m + 1) z = dynOrbit m (dynStep z) := by
      intro z m
      induction m with
      | zero => rfl
      | succ m ihm => rw [dynOrbit, ihm]; rfl
    fin_cases b
    · have hL2 : ¬ (2 ≤ L) := by
        by_contra h2; simp [dynBit, h2] at hbL
      have hU2 : ¬ (2 ≤ U) := by
        by_contra h2; simp [dynBit, h2] at hbU
      have hx2 : ¬ (2 ≤ x) := fun h2 ↦ hU2 (le_trans h2 hxU)
      have hstepL : dynStep L = (L - 1)⁻¹ := by simp [dynStep, hL2, hL1]
      have hstepx : dynStep x = (x - 1)⁻¹ := by simp [dynStep, hx2, hx1]
      have hstepU : dynStep U = (U - 1)⁻¹ := by simp [dynStep, hU2, hU1]
      have hinv1 : dynStep U ≤ dynStep x := by
        rw [hstepU, hstepx]
        exact inv_anti₀ (by linarith) (by linarith)
      have hinv2 : dynStep x ≤ dynStep L := by
        rw [hstepx, hstepL]
        exact inv_anti₀ (by linarith) (by linarith)
      have hrec := ih (L := dynStep U) (U := dynStep L) (x := dynStep x) hinv1 hinv2
        (fun i hi ↦ by simpa [horb_shift U i] using hU_gt (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ by simpa [horb_shift L i] using hL_gt (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ by
          simpa [dynCLStream, horb_shift U i] using hU_bit (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ by
          simpa [dynCLStream, horb_shift L i] using hL_bit (i + 1) (Nat.succ_lt_succ hi))
      intro i hi
      cases i with
      | zero =>
        simp [dynCLStream, dynOrbit, dynBit, hx2, hx1]
      | succ i =>
        simpa [dynCLStream, horb_shift x i] using hrec i (Nat.lt_of_succ_lt_succ hi)
    · have hL2 : 2 ≤ L := by
        by_contra h2; simp [dynBit, h2] at hbL
      have hU2 : 2 ≤ U := le_trans hL2 (le_trans hLU hxU)
      have hx2 : 2 ≤ x := le_trans hL2 hLU
      have hstepL : dynStep L = L / 2 := by simp [dynStep, hL2]
      have hstepx : dynStep x = x / 2 := by simp [dynStep, hx2]
      have hstepU : dynStep U = U / 2 := by simp [dynStep, hU2]
      have hrec := ih (L := dynStep L) (U := dynStep U) (x := dynStep x)
        (by rw [hstepL, hstepx]; linarith) (by rw [hstepx, hstepU]; linarith)
        (fun i hi ↦ by simpa [horb_shift L i] using hL_gt (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ by simpa [horb_shift U i] using hU_gt (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ by
          simpa [dynCLStream, horb_shift L i] using hL_bit (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ by
          simpa [dynCLStream, horb_shift U i] using hU_bit (i + 1) (Nat.succ_lt_succ hi))
      intro i hi
      cases i with
      | zero =>
        simp [dynCLStream, dynOrbit, dynBit, hx2, hx1]
      | succ i =>
        simpa [dynCLStream, horb_shift x i] using hrec i (Nat.lt_of_succ_lt_succ hi)

/-! ### Representing `x < 1` and `x ≤ 0` (Section 1.2) -/

/-- The impatient dynamical system `g'` on `(0, ∞)`, emitting `-1` (`x ↦ x⁻¹`) for `0 < x < 1`. -/
noncomputable def impatientStep (x : ℝ) : ℝ :=
  if 2 ≤ x then x / 2 else if 1 < x then (x - 1)⁻¹ else if 0 < x ∧ x < 1 then x⁻¹ else 1

theorem impatientStep_def (x : ℝ) :
    impatientStep x =
      if 2 ≤ x then x / 2 else if 1 < x then (x - 1)⁻¹ else if 0 < x ∧ x < 1 then x⁻¹ else 1 := rfl

/-- The natural dynamical system `ĝ` on `(0, ∞)`, emitting `-1` (`x ↦ 2x`) for `0 < x < 1`. -/
noncomputable def naturalStep (x : ℝ) : ℝ :=
  if 2 ≤ x then x / 2 else if 1 < x then (x - 1)⁻¹ else if 0 < x ∧ x < 1 then 2 * x else 1

/-- Natural compact continued logarithm evaluation supporting negative leading exponents `k ∈ ℤ`
(`x = 2ᵏ (1 + 1 / y)`). -/
noncomputable def evalNaturalCompactCL : List ℤ → ℝ
  | [] => 1
  | [k] => (2 : ℝ) ^ k
  | k :: a :: rest => (2 : ℝ) ^ k * (1 + (evalNaturalCompactCL (a :: rest))⁻¹)

/-- Signed impatient continued logarithm evaluation (`[-1]` for `0`, `[]` for `∞`, leading `-1`
for `(0, 1)`, and leading `-2` for negative reals). -/
noncomputable def evalSignedCL : List ℤ → ℝ
  | [] => 0
  | [-1] => 0
  | -1 :: a :: rest => (evalNaturalCompactCL (a :: rest))⁻¹
  | -2 :: rest => -evalSignedCL rest
  | L => evalNaturalCompactCL L

/-! ### Worked Examples from Section 1 -/

/-- Section 1 example (lines 81–93): `19 = [4, 2, 1, 1]`. -/
theorem evalCompactCL_nineteen : evalCompactCL [4, 2, 1, 1] = 19 := by
  simp only [evalCompactCL]
  norm_num

/-- Section 1.1 example (line 120): binary dynamical CL of `19` is `[1,1,1,1,0,1,1,0,1,0,1]`. -/
theorem evalDynCL_nineteen :
    evalDynCL [1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1] = 19 := by
  rw [← evalCompactCL_nineteen, ← evalDynCL_compactToDynBits]
  rfl

/-- Section 1.2 example (line 144): the natural compact CL of `1/19` is `[-5, 0, 1, 3, 1]`
(compiled line 144 prints `[-5, 0, 0, 1, 3, 1]`, which evaluates to `51/1024`; see
`README.md#formalization-notes`). -/
theorem evalNaturalCompactCL_inv_nineteen :
    evalNaturalCompactCL [-5, 0, 1, 3, 1] = 1 / 19 := by
  simp only [evalNaturalCompactCL, Int.reduceNeg, zpow_neg]
  norm_num

/-- Counterexample for the printed expansion `[-5, 0, 0, 1, 3, 1]` in Section 1.2 (line 144). -/
theorem evalNaturalCompactCL_inv_nineteen_erratum :
    evalNaturalCompactCL [-5, 0, 0, 1, 3, 1] = 51 / 1024 ∧
    evalNaturalCompactCL [-5, 0, 0, 1, 3, 1] ≠ 1 / 19 := by
  simp only [evalNaturalCompactCL, Int.reduceNeg, zpow_neg]
  norm_num

/-- Section 1 example (line 105): the golden ratio `φ = (1 + √5) / 2` has constant binary
continued logarithm `[0, 0, 0, …]`. -/
theorem goldenRatio_dynCLStream (n : ℕ) :
    dynCLStream Real.goldenRatio n = 0 := by
  have hphi_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hphi_lt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hfixed : dynStep Real.goldenRatio = Real.goldenRatio := by
    have hnot2 : ¬ (2 ≤ Real.goldenRatio) := not_le.mpr hphi_lt
    simp only [dynStep, hnot2, hphi_gt, ↓reduceIte]
    have hmul : (Real.goldenRatio - 1) * Real.goldenRatio = 1 := by
      linarith [Real.goldenRatio_sq]
    exact inv_eq_of_mul_eq_one_right hmul
  have horb : ∀ m : ℕ, dynOrbit m Real.goldenRatio = Real.goldenRatio := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => simp [dynOrbit, ihm, hfixed]
  simp [dynCLStream, horb n, dynBit, not_le.mpr hphi_lt]

/-- Section 1.2 example (line 144): `φ⁻¹` starts with `-1` under the natural map `ĝ`, reaching
`2 φ⁻¹ ∈ (1, 2)` whose next remainder is `√5 + 2 ∈ [4, 8)` (`k = 2`) followed by `4(√5 + 2) ∈
[16, 32)` (`k = 4`) periodically. -/
theorem inv_goldenRatio_naturalPrefix :
    naturalStep Real.goldenRatio⁻¹ = 2 * Real.goldenRatio⁻¹ ∧
    clTerm (2 * Real.goldenRatio⁻¹) = 0 ∧
    clTerm (clNext (2 * Real.goldenRatio⁻¹)) = 2 ∧
    clTerm (clNext (clNext (2 * Real.goldenRatio⁻¹))) = 4 := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hphi_lt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hinv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr hphi_pos
  have hinv_lt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hphi_gt
  have hstep : naturalStep Real.goldenRatio⁻¹ = 2 * Real.goldenRatio⁻¹ := by
    simp only [naturalStep, not_le.mpr (lt_trans hinv_lt one_lt_two),
      not_lt.mpr hinv_lt.le, hinv_pos, hinv_lt, and_self, ↓reduceIte]
  have hinv_eq : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    linarith [Real.inv_goldenRatio, Real.goldenRatio_add_goldenConj]
  have hsqrt_gt : 2.23 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.23)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 5 < 2.24 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.24)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2_gt : 1 < 2 * Real.goldenRatio⁻¹ := by
    rw [hinv_eq]; simp only [Real.goldenRatio]; linarith
  have h2_lt : 2 * Real.goldenRatio⁻¹ < 2 := by
    rw [hinv_eq]; simp only [Real.goldenRatio]; linarith
  have hk0 : clTerm (2 * Real.goldenRatio⁻¹) = 0 := by
    rw [clTerm_eq_iff h2_gt.le 0]
    simp only [zero_add, pow_zero, pow_one]
    exact ⟨h2_gt.le, h2_lt⟩
  have hy1 : clNext (2 * Real.goldenRatio⁻¹) = Real.sqrt 5 + 2 := by
    unfold clNext
    rw [hk0, hinv_eq]
    simp only [pow_zero, div_one, Real.goldenRatio]
    have hsqrt : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hden : (1 + Real.sqrt 5) / 2 - 1 - 1 ≠ 0 := by linarith
    rw [inv_eq_iff_eq_inv, inv_eq_of_mul_eq_one_right]
    nlinarith
  have hk1 : clTerm (Real.sqrt 5 + 2) = 2 := by
    rw [clTerm_eq_iff (by linarith) 2]
    norm_num
    constructor <;> linarith
  have hy2 : clNext (Real.sqrt 5 + 2) = 4 * (Real.sqrt 5 + 2) := by
    unfold clNext
    rw [hk1]
    have hsqrt : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [inv_eq_iff_eq_inv, inv_eq_of_mul_eq_one_right]
    nlinarith
  have hk2 : clTerm (4 * (Real.sqrt 5 + 2)) = 4 := by
    rw [clTerm_eq_iff (by linarith) 4]
    norm_num
    constructor <;> linarith
  exact ⟨hstep, hk0, by rwa [hy1], by rwa [hy1, hy2]⟩

private lemma compactCLStep_of_Ioo {x a b : ℝ} {k : ℕ} (ha : (2 : ℝ) ^ k < a)
    (hb : b < (2 : ℝ) ^ (k + 1)) (hxa : a < x) (hxb : x < b) :
    clTerm x = k ∧ (b / (2 : ℝ) ^ k - 1)⁻¹ < clNext x ∧
      clNext x < (a / (2 : ℝ) ^ k - 1)⁻¹ := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlo : (2 : ℝ) ^ k ≤ x := (lt_trans ha hxa).le
  have hhi : x < (2 : ℝ) ^ (k + 1) := lt_trans hxb hb
  have hk : clTerm x = k := (clTerm_eq_iff (le_trans (one_le_pow₀ (by norm_num)) hlo) k).mpr
    ⟨hlo, hhi⟩
  have hda : 0 < a / (2 : ℝ) ^ k - 1 := by
    rw [sub_pos, lt_div_iff₀ hk_pos]
    simpa using ha
  have hdx : 0 < x / (2 : ℝ) ^ k - 1 := by
    have : a / (2 : ℝ) ^ k < x / (2 : ℝ) ^ k := div_lt_div_of_pos_right hxa hk_pos
    linarith
  have hdb : x / (2 : ℝ) ^ k - 1 < b / (2 : ℝ) ^ k - 1 := by
    have : x / (2 : ℝ) ^ k < b / (2 : ℝ) ^ k := div_lt_div_of_pos_right hxb hk_pos
    linarith
  have hdax : a / (2 : ℝ) ^ k - 1 < x / (2 : ℝ) ^ k - 1 := by
    have : a / (2 : ℝ) ^ k < x / (2 : ℝ) ^ k := div_lt_div_of_pos_right hxa hk_pos
    linarith
  refine ⟨hk, ?_, ?_⟩
  · simp only [clNext, hk]
    exact inv_strictAnti₀ hdx hdb
  · simp only [clNext, hk]
    exact inv_strictAnti₀ hda hdax

/-- Section 1 example (`eq:CLpi`): the first seven compact continued logarithm terms of `π`
are `[1, 0, 0, 1, 0, 0, 3]`. -/
theorem pi_compactCLPrefix : compactCLPrefix Real.pi 7 = [1, 0, 0, 1, 0, 0, 3] := by
  have h0lo : (3.141592 : ℝ) < compactCLOrbit 0 Real.pi := Real.pi_gt_d6
  have h0hi : compactCLOrbit 0 Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  obtain ⟨hk0, h1lo, h1hi⟩ := compactCLStep_of_Ioo (k := 1) (by norm_num) (by norm_num) h0lo h0hi
  obtain ⟨hk1, h2lo, h2hi⟩ := compactCLStep_of_Ioo (a := 1.75193) (b := 1.75194) (k := 0)
    (by norm_num) (by norm_num) (lt_trans (by norm_num) h1lo) (lt_trans h1hi (by norm_num))
  obtain ⟨hk2, h3lo, h3hi⟩ := compactCLStep_of_Ioo (a := 1.32989) (b := 1.32992) (k := 0)
    (by norm_num) (by norm_num) (lt_trans (by norm_num) h2lo) (lt_trans h2hi (by norm_num))
  obtain ⟨hk3, h4lo, h4hi⟩ := compactCLStep_of_Ioo (a := 3.0310) (b := 3.0314) (k := 1)
    (by norm_num) (by norm_num) (lt_trans (by norm_num) h3lo) (lt_trans h3hi (by norm_num))
  obtain ⟨hk4, h5lo, h5hi⟩ := compactCLStep_of_Ioo (a := 1.9391) (b := 1.9399) (k := 0)
    (by norm_num) (by norm_num) (lt_trans (by norm_num) h4lo) (lt_trans h4hi (by norm_num))
  obtain ⟨hk5, h6lo, h6hi⟩ := compactCLStep_of_Ioo (a := 1.0639) (b := 1.0649) (k := 0)
    (by norm_num) (by norm_num) (lt_trans (by norm_num) h5lo) (lt_trans h5hi (by norm_num))
  obtain ⟨hk6, _, _⟩ := compactCLStep_of_Ioo (a := 15.4) (b := 15.66) (k := 3)
    (by norm_num) (by norm_num) (lt_trans (by norm_num) h6lo) (lt_trans h6hi (by norm_num))
  simp only [compactCLPrefix, List.ofFn_succ, Fin.val_succ, List.ofFn_zero,
    compactCLTerm, compactCLOrbit] at *
  rw [hk0, hk1, hk2, hk3, hk4, hk5, hk6]

/-- Section 1 example (`eq:CLe`): the first seven compact continued logarithm terms of `e`
are `[1, 1, 1, 1, 0, 2, 2]`. -/
theorem exp_one_compactCLPrefix :
    compactCLPrefix (Real.exp 1) 7 = [1, 1, 1, 1, 0, 2, 2] := by
  have h0lo : (2.7182818283 : ℝ) < compactCLOrbit 0 (Real.exp 1) := Real.exp_one_gt_d9
  have h0hi : compactCLOrbit 0 (Real.exp 1) < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  obtain ⟨hk0, h1lo, h1hi⟩ := compactCLStep_of_Ioo (k := 1) (by norm_num) (by norm_num) h0lo h0hi
  obtain ⟨hk1, h2lo, h2hi⟩ := compactCLStep_of_Ioo (a := 2.78442) (b := 2.78443) (k := 1)
    (by norm_num) (by norm_num) (lt_trans (by norm_num) h1lo) (lt_trans h1hi (by norm_num))
  obtain ⟨hk2, h3lo, h3hi⟩ := compactCLStep_of_Ioo (a := 2.54961) (b := 2.54966) (k := 1)
    (by norm_num) (by norm_num) (lt_trans (by norm_num) h2lo) (lt_trans h2hi (by norm_num))
  obtain ⟨hk3, h4lo, h4hi⟩ := compactCLStep_of_Ioo (a := 3.6385) (b := 3.6390) (k := 1)
    (by norm_num) (by norm_num) (lt_trans (by norm_num) h3lo) (lt_trans h3hi (by norm_num))
  obtain ⟨hk4, h5lo, h5hi⟩ := compactCLStep_of_Ioo (a := 1.2202) (b := 1.2207) (k := 0)
    (by norm_num) (by norm_num) (lt_trans (by norm_num) h4lo) (lt_trans h4hi (by norm_num))
  obtain ⟨hk5, h6lo, h6hi⟩ := compactCLStep_of_Ioo (a := 4.531) (b := 4.542) (k := 2)
    (by norm_num) (by norm_num) (lt_trans (by norm_num) h5lo) (lt_trans h5hi (by norm_num))
  obtain ⟨hk6, _, _⟩ := compactCLStep_of_Ioo (a := 7.38) (b := 7.54) (k := 2)
    (by norm_num) (by norm_num) (lt_trans (by norm_num) h6lo) (lt_trans h6hi (by norm_num))
  simp only [compactCLPrefix, List.ofFn_succ, Fin.val_succ, List.ofFn_zero,
    compactCLTerm, compactCLOrbit] at *
  rw [hk0, hk1, hk2, hk3, hk4, hk5, hk6]

/-! ### Orbit Verification for `19` and Termination on Rationals -/

/-- The compact continued logarithm orbit of `19` produces `[4, 2, 1, 1]` and terminates at
`compactCLOrbit 3 19 = 2`. -/
theorem compactCLPrefix_nineteen :
    compactCLPrefix 19 4 = [4, 2, 1, 1] ∧
    compactCLOrbit 3 19 = (2 : ℝ) ^ clTerm (compactCLOrbit 3 19) := by
  have hk0 : clTerm 19 = 4 := (clTerm_eq_iff (by norm_num) 4).mpr (by norm_num)
  have horb1 : compactCLOrbit 1 19 = 16 / 3 := by
    rw [compactCLOrbit, compactCLOrbit, clNext, hk0]
    norm_num
  have hk1 : clTerm (16 / 3) = 2 := (clTerm_eq_iff (by norm_num) 2).mpr (by norm_num)
  have horb2 : compactCLOrbit 2 19 = 3 := by
    rw [compactCLOrbit, horb1, clNext, hk1]
    norm_num
  have hk2 : clTerm 3 = 1 := (clTerm_eq_iff (by norm_num) 1).mpr (by norm_num)
  have horb3 : compactCLOrbit 3 19 = 2 := by
    rw [compactCLOrbit, horb2, clNext, hk2]
    norm_num
  have hk3 : clTerm 2 = 1 := (clTerm_eq_iff (by norm_num) 1).mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [compactCLPrefix, List.ofFn_succ, Fin.val_zero, Fin.val_succ,
      List.ofFn_zero, compactCLTerm]
    rw [horb1, horb2, horb3]
    simp only [compactCLOrbit, hk0, hk1, hk2, hk3]
  · rw [horb3, hk3]
    norm_num

private lemma compactCLOrbit_succ (m : ℕ) (z : ℝ) :
    compactCLOrbit (m + 1) z = compactCLOrbit m (clNext z) := by
  induction m with
  | zero => rfl
  | succ m ihm => rw [compactCLOrbit, ihm]; rfl

private lemma dynOrbit_add (a b : ℕ) (z : ℝ) :
    dynOrbit (a + b) z = dynOrbit a (dynOrbit b z) := by
  induction a with
  | zero => simp [dynOrbit]
  | succ a iha => rw [Nat.succ_add, dynOrbit, iha]; rfl

private lemma rat_compactCL_terminates_aux :
    ∀ (s p q : ℕ), p + q = s → 0 < q → q ≤ p →
      ∃ n : ℕ, compactCLOrbit n ((p : ℝ) / (q : ℝ)) =
        (2 : ℝ) ^ clTerm (compactCLOrbit n ((p : ℝ) / (q : ℝ))) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro p q hs hq hpq
    set x : ℝ := (p : ℝ) / (q : ℝ)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hx : 1 ≤ x := (one_le_div hq_pos).mpr (Nat.cast_le.mpr hpq)
    by_cases heq : x = (2 : ℝ) ^ clTerm x
    · exact ⟨0, by simpa [compactCLOrbit] using heq⟩
    · set k : ℕ := clTerm x
      have hlo_real : (2 : ℝ) ^ k < x :=
        lt_of_le_of_ne (two_pow_clTerm_le hx) (Ne.symm heq)
      have hhi_real : x < (2 : ℝ) ^ (k + 1) := lt_two_pow_clTerm_succ x
      have hlo_mul : (2 : ℝ) ^ k * (q : ℝ) < (p : ℝ) := (lt_div_iff₀ hq_pos).mp hlo_real
      have hhi_mul : (p : ℝ) < (2 : ℝ) ^ (k + 1) * (q : ℝ) := (div_lt_iff₀ hq_pos).mp hhi_real
      have hlo_nat : 2 ^ k * q < p := by exact_mod_cast hlo_mul
      have hhi_nat : p < 2 ^ (k + 1) * q := by exact_mod_cast hhi_mul
      set p' : ℕ := 2 ^ k * q
      set q' : ℕ := p - 2 ^ k * q
      have hq' : 0 < q' := Nat.sub_pos_of_lt hlo_nat
      have hp'q' : q' ≤ p' := by
        have hpow : 2 ^ (k + 1) * q = p' + p' := by
          simp only [p', pow_succ']; ring
        omega
      have hs' : p' + q' < s := by omega
      have hnext : clNext x = (p' : ℝ) / (q' : ℝ) := by
        have hp'_cast : (p' : ℝ) = (2 : ℝ) ^ k * (q : ℝ) := by
          simp only [p', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hq'_cast : (q' : ℝ) = (p : ℝ) - (2 : ℝ) ^ k * (q : ℝ) := by
          rw [Nat.cast_sub hlo_nat.le, hp'_cast]
        have hpow_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        have hq'_ne : (q' : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq').ne'
        simp only [clNext, x]
        rw [hq'_cast, hp'_cast]
        field_simp [hq_pos.ne', hpow_ne, hq'_ne]
        ring
      obtain ⟨n, hn⟩ := ih (p' + q') hs' p' q' rfl hq' hp'q'
      refine ⟨n + 1, ?_⟩
      rw [compactCLOrbit_succ n x, hnext]
      exact hn

/-- Every rational number `p / q ≥ 1` has a finite compact continued logarithm, reaching an exact
power of `2` in finitely many steps. -/
theorem rat_compactCL_terminates {p q : ℕ} (hq : 0 < q) (hpq : q ≤ p) :
    ∃ n : ℕ, compactCLOrbit n ((p : ℝ) / (q : ℝ)) =
      (2 : ℝ) ^ clTerm (compactCLOrbit n ((p : ℝ) / (q : ℝ))) :=
  rat_compactCL_terminates_aux (p + q) p q rfl hq hpq

private lemma exists_dynOrbit_eq_compactCLOrbit (n : ℕ) :
    ∀ {x : ℝ}, 1 ≤ x →
      (∀ i < n, compactCLOrbit i x ≠ (2 : ℝ) ^ clTerm (compactCLOrbit i x)) →
      ∃ m : ℕ, dynOrbit m x = compactCLOrbit n x := by
  induction n with
  | zero =>
    intro x _ _
    exact ⟨0, rfl⟩
  | succ n ih =>
    intro x hx hne_all
    have hne : x ≠ (2 : ℝ) ^ clTerm x := by
      simpa [compactCLOrbit] using hne_all 0 (Nat.zero_lt_succ n)
    obtain ⟨hdecomp, hnext_gt⟩ := eq_two_pow_mul_one_add_inv_clNext hx hne
    have h1_lt : 1 < 1 + (clNext x)⁻¹ := by
      have : 0 < (clNext x)⁻¹ := inv_pos.mpr (zero_lt_one.trans hnext_gt)
      linarith
    have hlt_2 : 1 + (clNext x)⁻¹ < 2 := by
      have : (clNext x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hnext_gt
      linarith
    obtain ⟨hk_orb, _⟩ := dynOrbit_two_pow_mul h1_lt.le (clTerm x)
    have hstep : dynStep (1 + (clNext x)⁻¹) = clNext x := by
      have hs := (dynStep_of_gt_one_lt_two h1_lt hlt_2).2.1
      rw [hs]
      have hsub : 1 + (clNext x)⁻¹ - 1 = (clNext x)⁻¹ := by ring
      rw [hsub, inv_inv]
    have hne_next : ∀ i < n,
        compactCLOrbit i (clNext x) ≠ (2 : ℝ) ^ clTerm (compactCLOrbit i (clNext x)) := by
      intro i hi
      simpa [compactCLOrbit_succ i x] using hne_all (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨m', hm'⟩ := ih hnext_gt.le hne_next
    refine ⟨m' + (clTerm x + 1), ?_⟩
    rw [dynOrbit_add m' (clTerm x + 1) x, dynOrbit]
    nth_rw 2 [hdecomp]
    rw [hk_orb, hstep, hm', compactCLOrbit_succ n x]

/-- Every rational number `p / q ≥ 1` terminates at `1` under the dynamical system `g`. -/
theorem rat_dynOrbit_terminates {p q : ℕ} (hq : 0 < q) (hpq : q ≤ p) :
    ∃ m : ℕ, dynOrbit m ((p : ℝ) / (q : ℝ)) = 1 := by
  classical
  set x : ℝ := (p : ℝ) / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hx : 1 ≤ x := (one_le_div hq_pos).mpr (Nat.cast_le.mpr hpq)
  let P : ℕ → Prop := fun n ↦ compactCLOrbit n x = (2 : ℝ) ^ clTerm (compactCLOrbit n x)
  have hex : ∃ n, P n := rat_compactCL_terminates hq hpq
  let N := Nat.find hex
  have hN : P N := Nat.find_spec hex
  have hmin : ∀ i < N, ¬ P i := fun i hi ↦ Nat.find_min hex hi
  obtain ⟨m₁, hm₁⟩ := exists_dynOrbit_eq_compactCLOrbit N hx hmin
  set k : ℕ := clTerm (compactCLOrbit N x)
  have hk_orb : dynOrbit k ((2 : ℝ) ^ k) = 1 := by
    simpa [mul_one] using (dynOrbit_two_pow_mul (le_rfl : (1 : ℝ) ≤ 1) k).1
  refine ⟨k + m₁, ?_⟩
  rw [dynOrbit_add k m₁ x, hm₁, hN, hk_orb]

/-! ### Section 1.2 Helpers and Periodic Expansion of `φ⁻¹` -/

/-- On `(0, 1)`, the impatient map `g'` acts as `x ↦ x⁻¹` and lands in `(1, ∞)`. -/
theorem impatientStep_of_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    impatientStep x = x⁻¹ ∧ 1 < impatientStep x := by
  have hnot2 : ¬ (2 ≤ x) := by linarith
  have hnot1 : ¬ (1 < x) := by linarith
  have hstep : impatientStep x = x⁻¹ := by
    simp only [impatientStep, hnot2, hnot1, hx0, hx1, and_self, ↓reduceIte]
  exact ⟨hstep, by rw [hstep]; exact (one_lt_inv₀ hx0).mpr hx1⟩

/-- On `(0, 1)`, the natural map `ĝ` acts as `x ↦ 2 * x`. -/
theorem naturalStep_of_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    naturalStep x = 2 * x := by
  have hnot2 : ¬ (2 ≤ x) := by linarith
  have hnot1 : ¬ (1 < x) := by linarith
  simp only [naturalStep, hnot2, hnot1, hx0, hx1, and_self, ↓reduceIte]

/-- Signed impatient continued logarithm evaluation of `[-1]` is `0`. -/
theorem evalSignedCL_zero_impatient : evalSignedCL [-1] = 0 := rfl

/-- Full infinite periodic natural continued logarithm expansion of `φ⁻¹`: after the initial `-1`
step to `2 φ⁻¹`, the compact terms are `[0, 2, 4, 4, 4, …]`. -/
theorem inv_goldenRatio_naturalCLTerm :
    naturalStep Real.goldenRatio⁻¹ = 2 * Real.goldenRatio⁻¹ ∧
    compactCLTerm (2 * Real.goldenRatio⁻¹) 0 = 0 ∧
    compactCLTerm (2 * Real.goldenRatio⁻¹) 1 = 2 ∧
    ∀ m : ℕ, 2 ≤ m → compactCLTerm (2 * Real.goldenRatio⁻¹) m = 4 := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hinv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr hphi_pos
  have hinv_lt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hphi_gt
  have hstep : naturalStep Real.goldenRatio⁻¹ = 2 * Real.goldenRatio⁻¹ :=
    naturalStep_of_pos_lt_one hinv_pos hinv_lt
  have hinv_eq : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    linarith [Real.inv_goldenRatio, Real.goldenRatio_add_goldenConj]
  have hsqrt_gt : 2.23 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.23)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 5 < 2.24 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.24)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2_gt : 1 < 2 * Real.goldenRatio⁻¹ := by
    rw [hinv_eq]; simp only [Real.goldenRatio]; linarith
  have h2_lt : 2 * Real.goldenRatio⁻¹ < 2 := by
    rw [hinv_eq]; simp only [Real.goldenRatio]; linarith
  have hk0 : clTerm (2 * Real.goldenRatio⁻¹) = 0 := by
    rw [clTerm_eq_iff h2_gt.le 0]
    simp only [zero_add, pow_zero, pow_one]
    exact ⟨h2_gt.le, h2_lt⟩
  have hy1 : clNext (2 * Real.goldenRatio⁻¹) = Real.sqrt 5 + 2 := by
    unfold clNext
    rw [hk0, hinv_eq]
    simp only [pow_zero, div_one, Real.goldenRatio]
    have hsqrt : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [inv_eq_iff_eq_inv, inv_eq_of_mul_eq_one_right]
    nlinarith
  have hk1 : clTerm (Real.sqrt 5 + 2) = 2 := by
    rw [clTerm_eq_iff (by linarith) 2]
    norm_num
    constructor <;> linarith
  have hy2 : clNext (Real.sqrt 5 + 2) = 4 * (Real.sqrt 5 + 2) := by
    unfold clNext
    rw [hk1]
    have hsqrt : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [inv_eq_iff_eq_inv, inv_eq_of_mul_eq_one_right]
    nlinarith
  have hk2 : clTerm (4 * (Real.sqrt 5 + 2)) = 4 := by
    rw [clTerm_eq_iff (by linarith) 4]
    norm_num
    constructor <;> linarith
  have hfix : clNext (4 * (Real.sqrt 5 + 2)) = 4 * (Real.sqrt 5 + 2) := by
    unfold clNext
    rw [hk2]
    have hsqrt : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [inv_eq_iff_eq_inv, inv_eq_of_mul_eq_one_right]
    nlinarith
  have horb2 : compactCLOrbit 2 (2 * Real.goldenRatio⁻¹) = 4 * (Real.sqrt 5 + 2) := by
    simp only [compactCLOrbit, hy1, hy2]
  have horb_ge2 : ∀ d : ℕ, compactCLOrbit (2 + d) (2 * Real.goldenRatio⁻¹) =
      4 * (Real.sqrt 5 + 2) := by
    intro d
    induction d with
    | zero => simpa using horb2
    | succ d ihd =>
      rw [← Nat.add_assoc, compactCLOrbit, ihd, hfix]
  refine ⟨hstep, ?_, ?_, ?_⟩
  · simp only [compactCLTerm, compactCLOrbit, hk0]
  · simp only [compactCLTerm, compactCLOrbit, hy1, hk1]
  · intro m hm
    rw [← Nat.add_sub_of_le hm, compactCLTerm, horb_ge2 (m - 2), hk2]

end Papers.arxiv_2602_07245
