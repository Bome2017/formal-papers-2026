module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.KrylovRecurrences

import Mathlib.Tactic.Positivity

/-!
# Exact Dyadic Scale Invariance of Stored Residual Recurrences

This module proves Proposition `\ref{prop:scale-invariance}` of `arXiv:2609.08066`: in binary
round-to-nearest floating-point arithmetic without underflow or overflow, scaling the initial
residual (and initial CG search direction) by an exact power of two `2 ^ t` leaves every step
coefficient `a_i`, `b_{i+1}` invariant and scales every stored residual and search direction by
exact factor `2 ^ t`, for both Hestenes–Stiefel CG and Algorithm 1 steepest descent.

## Main declarations

- `Papers.«arxiv-2609.08066».HscgStepWithin`, `Papers.«arxiv-2609.08066».SdStepWithin`.
- `Papers.«arxiv-2609.08066».hscg_scale_invariance`,
  `Papers.«arxiv-2609.08066».hscg_scale_invariance_rnBinade`.
- `Papers.«arxiv-2609.08066».sd_scale_invariance`,
  `Papers.«arxiv-2609.08066».sd_scale_invariance_rnBinade`.
- `Papers.«arxiv-2609.08066».scale_invariance_fin_two_witness`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`):
  - Section `\label{sec:cg-residual}`, Proposition `\label{prop:scale-invariance}`:
    `hscg_scale_invariance`, `sd_scale_invariance`, `hscg_scale_invariance_rnBinade`,
    `sd_scale_invariance_rnBinade`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08066

open FloatingPoint

/-! ### Exact dyadic scale invariance of residual recurrences -/

section ScaleInvariance

/-- Predicate that all unrounded scalar operations in the residual and search-direction part of
one Hestenes–Stiefel CG step at `(r, p)` satisfy `P`. -/
def HscgStepWithin (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r p : Fin n → ℝ) : Prop :=
  let q := flMulVecPermOp fl σ A p
  let rr := flDotPermOp fl σ r r
  let qp := flDotPermOp fl σ q p
  let a := hscgAlpha fl σ A r p
  let rNext := flSubAxpyOp fl a r q
  let rrNext := flDotPermOp fl σ rNext rNext
  let b := hscgBeta fl σ A r p
  FlMulVecPermWithin fl P σ A p ∧
    FlDotPermWithin fl P σ r r ∧
    FlDotPermWithin fl P σ q p ∧
    P (rr / qp) ∧
    FlSubAxpyWithin fl P a r q ∧
    FlDotPermWithin fl P σ rNext rNext ∧
    P (rrNext / rr) ∧
    FlAxpyWithin fl P b rNext p

theorem hscgStepWithin_def (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r p : Fin n → ℝ) :
    HscgStepWithin fl P σ A r p =
      (FlMulVecPermWithin fl P σ A p ∧
        FlDotPermWithin fl P σ r r ∧
        FlDotPermWithin fl P σ (flMulVecPermOp fl σ A p) p ∧
        P (flDotPermOp fl σ r r / flDotPermOp fl σ (flMulVecPermOp fl σ A p) p) ∧
        FlSubAxpyWithin fl P (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p) ∧
        FlDotPermWithin fl P σ
          (flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p))
          (flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p)) ∧
        P (flDotPermOp fl σ
            (flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p))
            (flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p)) /
          flDotPermOp fl σ r r) ∧
        FlAxpyWithin fl P (hscgBeta fl σ A r p)
          (flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p)) p) := by rfl

/-- If `P` holds everywhere, `HscgStepWithin fl P σ A r p` holds automatically. -/
theorem hscgStepWithin_of_forall {fl : ℝ → ℝ} {P : ℝ → Prop} (hP : ∀ z, P z) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) (r p : Fin n → ℝ) :
    HscgStepWithin fl P σ A r p :=
  ⟨(flMulVecPermWithin_iff fl P σ A p).mpr fun _ ↦ flDotPermWithin_of_forall hP _ _ _,
    flDotPermWithin_of_forall hP _ _ _,
    flDotPermWithin_of_forall hP _ _ _,
    hP _,
    (flSubAxpyWithin_iff _ _ _ _ _).mpr fun _ ↦ ⟨hP _, hP _⟩,
    flDotPermWithin_of_forall hP _ _ _,
    hP _,
    (flAxpyWithin_iff _ _ _ _ _).mpr fun _ ↦ ⟨hP _, hP _⟩⟩

/-- Predicate that all unrounded scalar operations in the residual update of one Algorithm 1
steepest-descent step at `r` satisfy `P`. -/
def SdStepWithin (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) : Prop :=
  let q := flMulVecPermOp fl σ A r
  let rr := flDotPermOp fl σ r r
  let qr := flDotPermOp fl σ q r
  let a := sdStepCoeff fl σ A r
  FlMulVecPermWithin fl P σ A r ∧
    FlDotPermWithin fl P σ r r ∧
    FlDotPermWithin fl P σ q r ∧
    P (rr / qr) ∧
    FlSubAxpyWithin fl P a r q

theorem sdStepWithin_def (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    SdStepWithin fl P σ A r =
      (FlMulVecPermWithin fl P σ A r ∧
        FlDotPermWithin fl P σ r r ∧
        FlDotPermWithin fl P σ (flMulVecPermOp fl σ A r) r ∧
        P (flDotPermOp fl σ r r / flDotPermOp fl σ (flMulVecPermOp fl σ A r) r) ∧
        FlSubAxpyWithin fl P (sdStepCoeff fl σ A r) r (flMulVecPermOp fl σ A r)) := by rfl

/-- If `P` holds everywhere, `SdStepWithin fl P σ A r` holds automatically. -/
theorem sdStepWithin_of_forall {fl : ℝ → ℝ} {P : ℝ → Prop} (hP : ∀ z, P z) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    SdStepWithin fl P σ A r :=
  ⟨(flMulVecPermWithin_iff fl P σ A r).mpr fun _ ↦ flDotPermWithin_of_forall hP _ _ _,
    flDotPermWithin_of_forall hP _ _ _,
    flDotPermWithin_of_forall hP _ _ _,
    hP _,
    (flSubAxpyWithin_iff _ _ _ _ _).mpr fun _ ↦ ⟨hP _, hP _⟩⟩

private theorem hscgStepRaw_scale_one {fl : ℝ → ℝ} {P : ℝ → Prop} {t : ℤ}
    (hscale1 : ∀ z, P z → P ((2 : ℝ) ^ t * z) → fl ((2 : ℝ) ^ t * z) = (2 : ℝ) ^ t * fl z)
    (hscale2 : ∀ z, P z → P ((2 : ℝ) ^ (t + t) * z) →
      fl ((2 : ℝ) ^ (t + t) * z) = (2 : ℝ) ^ (t + t) * fl z)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (x x' r p : Fin n → ℝ)
    (hW : HscgStepWithin fl P σ A r p)
    (hWt : HscgStepWithin fl P σ A ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • p)) :
    hscgAlpha fl σ A ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • p) = hscgAlpha fl σ A r p ∧
      hscgBeta fl σ A ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • p) = hscgBeta fl σ A r p ∧
      (hscgStepRaw fl σ A x' ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • p)).2.1 =
        (2 : ℝ) ^ t • (hscgStepRaw fl σ A x r p).2.1 ∧
      (hscgStepRaw fl σ A x' ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • p)).2.2 =
        (2 : ℝ) ^ t • (hscgStepRaw fl σ A x r p).2.2 := by
  rcases hW with ⟨hAp, hrr, hqp, _, hrN, hrrN, _, hpN⟩
  rcases hWt with ⟨hApt, hrrt, hqpt, _, hrNt, hrrNt, _, hpNt⟩
  have h2ne : (2 : ℝ) ^ (t + t) ≠ 0 := by positivity
  have hq : flMulVecPermOp fl σ A ((2 : ℝ) ^ t • p) =
      (2 : ℝ) ^ t • flMulVecPermOp fl σ A p :=
    flMulVecPermOp_two_zpow_smul hscale1 σ A hAp hApt
  have hrr_eq : flDotPermOp fl σ ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • r) =
      (2 : ℝ) ^ (t + t) * flDotPermOp fl σ r r :=
    flDotPermOp_two_zpow_smul hscale2 σ hrr hrrt
  have hqp_eq : flDotPermOp fl σ (flMulVecPermOp fl σ A ((2 : ℝ) ^ t • p)) ((2 : ℝ) ^ t • p) =
      (2 : ℝ) ^ (t + t) * flDotPermOp fl σ (flMulVecPermOp fl σ A p) p := by
    rw [hq]
    exact flDotPermOp_two_zpow_smul hscale2 σ hqp (hq ▸ hqpt)
  have ha : hscgAlpha fl σ A ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • p) = hscgAlpha fl σ A r p := by
    rw [hscgAlpha_def, hscgAlpha_def, hrr_eq, hqp_eq, mul_div_mul_left _ _ h2ne]
  have hrNt' : FlSubAxpyWithin fl P (hscgAlpha fl σ A r p) ((2 : ℝ) ^ t • r)
      ((2 : ℝ) ^ t • flMulVecPermOp fl σ A p) := by
    rw [← ha, ← hq]
    exact hrNt
  have hrNext : flSubAxpyOp fl (hscgAlpha fl σ A ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • p))
        ((2 : ℝ) ^ t • r) (flMulVecPermOp fl σ A ((2 : ℝ) ^ t • p)) =
      (2 : ℝ) ^ t • flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p) := by
    rw [ha, hq]
    exact flSubAxpyOp_two_zpow_smul hscale1 _ hrN hrNt'
  have hrrNt' : FlDotPermWithin fl P σ
      ((2 : ℝ) ^ t • flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p))
      ((2 : ℝ) ^ t • flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p)) := by
    rw [← hrNext]
    exact hrrNt
  have hrrNext_eq :
      flDotPermOp fl σ
        (flSubAxpyOp fl (hscgAlpha fl σ A ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • p))
          ((2 : ℝ) ^ t • r) (flMulVecPermOp fl σ A ((2 : ℝ) ^ t • p)))
        (flSubAxpyOp fl (hscgAlpha fl σ A ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • p))
          ((2 : ℝ) ^ t • r) (flMulVecPermOp fl σ A ((2 : ℝ) ^ t • p))) =
      (2 : ℝ) ^ (t + t) *
        flDotPermOp fl σ
          (flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p))
          (flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p)) := by
    rw [hrNext]
    exact flDotPermOp_two_zpow_smul hscale2 σ hrrN hrrNt'
  have hb : hscgBeta fl σ A ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • p) = hscgBeta fl σ A r p := by
    rw [hscgBeta_def, hscgBeta_def, hrrNext_eq, hrr_eq, mul_div_mul_left _ _ h2ne]
  have hpNt' : FlAxpyWithin fl P (hscgBeta fl σ A r p)
      ((2 : ℝ) ^ t • flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p))
      ((2 : ℝ) ^ t • p) := by
    rw [← hb, ← hrNext]
    exact hpNt
  have hpNext :
      flAxpyOp fl (hscgBeta fl σ A ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • p))
        (flSubAxpyOp fl (hscgAlpha fl σ A ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • p))
          ((2 : ℝ) ^ t • r) (flMulVecPermOp fl σ A ((2 : ℝ) ^ t • p)))
        ((2 : ℝ) ^ t • p) =
      (2 : ℝ) ^ t •
        flAxpyOp fl (hscgBeta fl σ A r p)
          (flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p)) p := by
    rw [hb, hrNext]
    exact flAxpyOp_two_zpow_smul hscale1 _ hpN hpNt'
  refine ⟨ha, hb, ?_, ?_⟩
  · simpa only [hscgStepRaw_snd_fst] using hrNext
  · simpa only [hscgStepRaw_snd_snd] using hpNext

/-- **Exact dyadic scale invariance of Hestenes–Stiefel CG** in binary round-to-nearest
arithmetic with finite normal range `[eMin, eMax]`: if two executions with the same matrix `A`
and evaluation order `σ` start from `(x0, r0, p0)` and `(x0', 2 ^ t • r0, 2 ^ t • p0)`, and
all intermediate operations through step `k` in both executions lie in `InNormalRange p eMin eMax`
with nonzero divisors, then at every step `i ≤ k` the stored residuals and search directions
differ by exact factor `2 ^ t`, and at every step `i < k` the scalar coefficients `a_i` and
`b_{i+1}` agree identically. -/
theorem hscg_scale_invariance {p : ℕ} {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (x0 x0' r0 p0 : Fin n → ℝ) (t : ℤ) (k : ℕ)
    (hW : ∀ i < k,
      let s := hscgIterFrom fl σ A x0 r0 p0 i
      let s' := hscgIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i
      s.2.1 ≠ 0 →
        HscgStepWithin fl (InNormalRange p eMin eMax) σ A s.2.1 s.2.2 ∧
        HscgStepWithin fl (InNormalRange p eMin eMax) σ A s'.2.1 s'.2.2 ∧
        flDotPermOp fl σ (flMulVecPermOp fl σ A s.2.2) s.2.2 ≠ 0 ∧
        flDotPermOp fl σ s.2.1 s.2.1 ≠ 0) :
    (∀ i ≤ k,
      (hscgIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i).2.1 =
        (2 : ℝ) ^ t • (hscgIterFrom fl σ A x0 r0 p0 i).2.1 ∧
      (hscgIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i).2.2 =
        (2 : ℝ) ^ t • (hscgIterFrom fl σ A x0 r0 p0 i).2.2) ∧
    (∀ i < k,
      let s := hscgIterFrom fl σ A x0 r0 p0 i
      let s' := hscgIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i
      s.2.1 ≠ 0 →
        hscgAlpha fl σ A s'.2.1 s'.2.2 = hscgAlpha fl σ A s.2.1 s.2.2 ∧
        hscgBeta fl σ A s'.2.1 s'.2.2 = hscgBeta fl σ A s.2.1 s.2.2) := by
  have hsc1 : ∀ z, InNormalRange p eMin eMax z →
      InNormalRange p eMin eMax ((2 : ℝ) ^ t * z) →
      fl ((2 : ℝ) ^ t * z) = (2 : ℝ) ^ t * fl z :=
    fun _ hz hzt ↦ fl_two_zpow_mul_eq hfl t hz hzt
  have hsc2 : ∀ z, InNormalRange p eMin eMax z →
      InNormalRange p eMin eMax ((2 : ℝ) ^ (t + t) * z) →
      fl ((2 : ℝ) ^ (t + t) * z) = (2 : ℝ) ^ (t + t) * fl z :=
    fun _ hz hzt ↦ fl_two_zpow_mul_eq hfl (t + t) hz hzt
  have h2ne : (2 : ℝ) ^ t ≠ 0 := by positivity
  have hstates : ∀ i ≤ k,
      (hscgIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i).2.1 =
        (2 : ℝ) ^ t • (hscgIterFrom fl σ A x0 r0 p0 i).2.1 ∧
      (hscgIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i).2.2 =
        (2 : ℝ) ^ t • (hscgIterFrom fl σ A x0 r0 p0 i).2.2 := by
    intro i hi
    induction i with
    | zero => simp
    | succ m ih =>
      have hm : m < k := Nat.lt_of_succ_le hi
      obtain ⟨hr_m, hp_m⟩ := ih hm.le
      set s := hscgIterFrom fl σ A x0 r0 p0 m
      set s' := hscgIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) m
      rw [hscgIterFrom_succ, hscgIterFrom_succ]
      by_cases hr0 : s.2.1 = 0
      · have hr0' : s'.2.1 = 0 := by rw [hr_m, hr0, smul_zero]
        rw [hr0, hr0', hscgStep_zero_res, hscgStep_zero_res]
        exact ⟨by simp, hp_m⟩
      · have hr0' : s'.2.1 ≠ 0 := by
          rw [hr_m]
          exact fun h ↦ hr0 (smul_right_injective _ h2ne (by simpa using h))
        obtain ⟨hWm, hWmt, -, -⟩ := hW m hm hr0
        rw [hscgStep_of_ne_zero fl σ A _ _ hr0, hscgStep_of_ne_zero fl σ A _ _ hr0']
        have hWmt' : HscgStepWithin fl (InNormalRange p eMin eMax) σ A
            ((2 : ℝ) ^ t • s.2.1) ((2 : ℝ) ^ t • s.2.2) := by
          rw [← hr_m, ← hp_m]
          exact hWmt
        have hstep := hscgStepRaw_scale_one hsc1 hsc2 σ A s.1 s'.1 s.2.1 s.2.2 hWm hWmt'
        rw [hr_m, hp_m]
        exact ⟨hstep.2.2.1, hstep.2.2.2⟩
  refine ⟨hstates, fun i hi hr0 ↦ ?_⟩
  obtain ⟨hr_i, hp_i⟩ := hstates i hi.le
  obtain ⟨hWi, hWit, -, -⟩ := hW i hi hr0
  set s := hscgIterFrom fl σ A x0 r0 p0 i
  set s' := hscgIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i
  have hWit' : HscgStepWithin fl (InNormalRange p eMin eMax) σ A
      ((2 : ℝ) ^ t • s.2.1) ((2 : ℝ) ^ t • s.2.2) := by
    rw [← hr_i, ← hp_i]
    exact hWit
  have hstep := hscgStepRaw_scale_one hsc1 hsc2 σ A s.1 s'.1 s.2.1 s.2.2 hWi hWit'
  rw [hr_i, hp_i]
  exact ⟨hstep.1, hstep.2.1⟩

/-- **Exact dyadic scale invariance of Hestenes–Stiefel CG** in the unbounded-exponent
`rnBinade p` model (range assumptions hold unconditionally). -/
theorem hscg_scale_invariance_rnBinade (p : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x0 x0' r0 p0 : Fin n → ℝ) (t : ℤ) (i : ℕ) :
    (hscgIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i).2.1 =
      (2 : ℝ) ^ t • (hscgIterFrom (rnBinade p) σ A x0 r0 p0 i).2.1 ∧
    (hscgIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i).2.2 =
      (2 : ℝ) ^ t • (hscgIterFrom (rnBinade p) σ A x0 r0 p0 i).2.2 ∧
    hscgAlpha (rnBinade p) σ A
      (hscgIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i).2.1
      (hscgIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i).2.2 =
      hscgAlpha (rnBinade p) σ A
        (hscgIterFrom (rnBinade p) σ A x0 r0 p0 i).2.1
        (hscgIterFrom (rnBinade p) σ A x0 r0 p0 i).2.2 ∧
    hscgBeta (rnBinade p) σ A
      (hscgIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i).2.1
      (hscgIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i).2.2 =
      hscgBeta (rnBinade p) σ A
        (hscgIterFrom (rnBinade p) σ A x0 r0 p0 i).2.1
        (hscgIterFrom (rnBinade p) σ A x0 r0 p0 i).2.2 := by
  have hsc1 : ∀ z, True → True → rnBinade p ((2 : ℝ) ^ t * z) = (2 : ℝ) ^ t * rnBinade p z :=
    fun z _ _ ↦ rnBinade_two_zpow_mul p t z
  have hsc2 : ∀ z, True → True →
      rnBinade p ((2 : ℝ) ^ (t + t) * z) = (2 : ℝ) ^ (t + t) * rnBinade p z :=
    fun z _ _ ↦ rnBinade_two_zpow_mul p (t + t) z
  have h2ne : (2 : ℝ) ^ t ≠ 0 := by positivity
  have hstates : ∀ j,
      (hscgIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) j).2.1 =
        (2 : ℝ) ^ t • (hscgIterFrom (rnBinade p) σ A x0 r0 p0 j).2.1 ∧
      (hscgIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) j).2.2 =
        (2 : ℝ) ^ t • (hscgIterFrom (rnBinade p) σ A x0 r0 p0 j).2.2 := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      obtain ⟨hr_m, hp_m⟩ := ih
      set s := hscgIterFrom (rnBinade p) σ A x0 r0 p0 m
      set s' := hscgIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) m
      rw [hscgIterFrom_succ, hscgIterFrom_succ]
      by_cases hr0 : s.2.1 = 0
      · have hr0' : s'.2.1 = 0 := by rw [hr_m, hr0, smul_zero]
        rw [hr0, hr0', hscgStep_zero_res, hscgStep_zero_res]
        exact ⟨by simp, hp_m⟩
      · have hr0' : s'.2.1 ≠ 0 := by
          rw [hr_m]
          exact fun h ↦ hr0 (smul_right_injective _ h2ne (by simpa using h))
        rw [hscgStep_of_ne_zero _ σ A _ _ hr0, hscgStep_of_ne_zero _ σ A _ _ hr0']
        have hstep := hscgStepRaw_scale_one hsc1 hsc2 σ A s.1 s'.1 s.2.1 s.2.2
          (hscgStepWithin_of_forall (fun _ ↦ trivial) σ A _ _)
          (hscgStepWithin_of_forall (fun _ ↦ trivial) σ A _ _)
        rw [hr_m, hp_m]
        exact ⟨hstep.2.2.1, hstep.2.2.2⟩
  obtain ⟨hr_i, hp_i⟩ := hstates i
  have hstep := hscgStepRaw_scale_one hsc1 hsc2 σ A
    (hscgIterFrom (rnBinade p) σ A x0 r0 p0 i).1
    (hscgIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) ((2 : ℝ) ^ t • p0) i).1
    (hscgIterFrom (rnBinade p) σ A x0 r0 p0 i).2.1
    (hscgIterFrom (rnBinade p) σ A x0 r0 p0 i).2.2
    (hscgStepWithin_of_forall (fun _ ↦ trivial) σ A _ _)
    (hscgStepWithin_of_forall (fun _ ↦ trivial) σ A _ _)
  rw [hr_i, hp_i]
  exact ⟨rfl, rfl, hstep.1, hstep.2.1⟩

private theorem sdStepRaw_scale_one {fl : ℝ → ℝ} {P : ℝ → Prop} {t : ℤ}
    (hscale1 : ∀ z, P z → P ((2 : ℝ) ^ t * z) → fl ((2 : ℝ) ^ t * z) = (2 : ℝ) ^ t * fl z)
    (hscale2 : ∀ z, P z → P ((2 : ℝ) ^ (t + t) * z) →
      fl ((2 : ℝ) ^ (t + t) * z) = (2 : ℝ) ^ (t + t) * fl z)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (x x' r : Fin n → ℝ)
    (hW : SdStepWithin fl P σ A r)
    (hWt : SdStepWithin fl P σ A ((2 : ℝ) ^ t • r)) :
    sdStepCoeff fl σ A ((2 : ℝ) ^ t • r) = sdStepCoeff fl σ A r ∧
      (sdStepRaw fl σ A x' ((2 : ℝ) ^ t • r)).2 = (2 : ℝ) ^ t • (sdStepRaw fl σ A x r).2 := by
  rcases hW with ⟨hAr, hrr, hqr, _, hrN⟩
  rcases hWt with ⟨hArt, hrrt, hqrt, _, hrNt⟩
  have h2ne : (2 : ℝ) ^ (t + t) ≠ 0 := by positivity
  have hq : flMulVecPermOp fl σ A ((2 : ℝ) ^ t • r) =
      (2 : ℝ) ^ t • flMulVecPermOp fl σ A r :=
    flMulVecPermOp_two_zpow_smul hscale1 σ A hAr hArt
  have hrr_eq : flDotPermOp fl σ ((2 : ℝ) ^ t • r) ((2 : ℝ) ^ t • r) =
      (2 : ℝ) ^ (t + t) * flDotPermOp fl σ r r :=
    flDotPermOp_two_zpow_smul hscale2 σ hrr hrrt
  have hqr_eq : flDotPermOp fl σ (flMulVecPermOp fl σ A ((2 : ℝ) ^ t • r)) ((2 : ℝ) ^ t • r) =
      (2 : ℝ) ^ (t + t) * flDotPermOp fl σ (flMulVecPermOp fl σ A r) r := by
    rw [hq]
    exact flDotPermOp_two_zpow_smul hscale2 σ hqr (hq ▸ hqrt)
  have ha : sdStepCoeff fl σ A ((2 : ℝ) ^ t • r) = sdStepCoeff fl σ A r := by
    rw [sdStepCoeff_def, sdStepCoeff_def, hrr_eq, hqr_eq, mul_div_mul_left _ _ h2ne]
  have hrNt' : FlSubAxpyWithin fl P (sdStepCoeff fl σ A r) ((2 : ℝ) ^ t • r)
      ((2 : ℝ) ^ t • flMulVecPermOp fl σ A r) := by
    rw [← ha, ← hq]
    exact hrNt
  have hrNext : flSubAxpyOp fl (sdStepCoeff fl σ A ((2 : ℝ) ^ t • r))
        ((2 : ℝ) ^ t • r) (flMulVecPermOp fl σ A ((2 : ℝ) ^ t • r)) =
      (2 : ℝ) ^ t • flSubAxpyOp fl (sdStepCoeff fl σ A r) r (flMulVecPermOp fl σ A r) := by
    rw [ha, hq]
    exact flSubAxpyOp_two_zpow_smul hscale1 _ hrN hrNt'
  exact ⟨ha, by simpa only [sdStepRaw_snd] using hrNext⟩

/-- **Exact dyadic scale invariance of Algorithm 1 steepest descent** in binary round-to-nearest
arithmetic with finite normal range `[eMin, eMax]`. -/
theorem sd_scale_invariance {p : ℕ} {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (x0 x0' r0 : Fin n → ℝ) (t : ℤ) (k : ℕ)
    (hW : ∀ i < k,
      let s := sdIterFrom fl σ A x0 r0 i
      let s' := sdIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) i
      s.2 ≠ 0 →
        SdStepWithin fl (InNormalRange p eMin eMax) σ A s.2 ∧
        SdStepWithin fl (InNormalRange p eMin eMax) σ A s'.2 ∧
        flDotPermOp fl σ (flMulVecPermOp fl σ A s.2) s.2 ≠ 0) :
    (∀ i ≤ k,
      (sdIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) i).2 =
        (2 : ℝ) ^ t • (sdIterFrom fl σ A x0 r0 i).2) ∧
    (∀ i < k,
      let s := sdIterFrom fl σ A x0 r0 i
      let s' := sdIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) i
      s.2 ≠ 0 → sdStepCoeff fl σ A s'.2 = sdStepCoeff fl σ A s.2) := by
  have hsc1 : ∀ z, InNormalRange p eMin eMax z →
      InNormalRange p eMin eMax ((2 : ℝ) ^ t * z) →
      fl ((2 : ℝ) ^ t * z) = (2 : ℝ) ^ t * fl z :=
    fun _ hz hzt ↦ fl_two_zpow_mul_eq hfl t hz hzt
  have hsc2 : ∀ z, InNormalRange p eMin eMax z →
      InNormalRange p eMin eMax ((2 : ℝ) ^ (t + t) * z) →
      fl ((2 : ℝ) ^ (t + t) * z) = (2 : ℝ) ^ (t + t) * fl z :=
    fun _ hz hzt ↦ fl_two_zpow_mul_eq hfl (t + t) hz hzt
  have h2ne : (2 : ℝ) ^ t ≠ 0 := by positivity
  have hstates : ∀ i ≤ k,
      (sdIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) i).2 =
        (2 : ℝ) ^ t • (sdIterFrom fl σ A x0 r0 i).2 := by
    intro i hi
    induction i with
    | zero => simp
    | succ m ih =>
      have hm : m < k := Nat.lt_of_succ_le hi
      have hr_m := ih hm.le
      set s := sdIterFrom fl σ A x0 r0 m
      set s' := sdIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) m
      rw [sdIterFrom_succ, sdIterFrom_succ]
      by_cases hr0 : s.2 = 0
      · have hr0' : s'.2 = 0 := by rw [hr_m, hr0, smul_zero]
        rw [hr0, hr0', sdStep_zero_res, sdStep_zero_res]
        simp
      · have hr0' : s'.2 ≠ 0 := by
          rw [hr_m]
          exact fun h ↦ hr0 (smul_right_injective _ h2ne (by simpa using h))
        obtain ⟨hWm, hWmt, -⟩ := hW m hm hr0
        rw [sdStep_of_ne_zero fl σ A _ hr0, sdStep_of_ne_zero fl σ A _ hr0']
        have hWmt' : SdStepWithin fl (InNormalRange p eMin eMax) σ A ((2 : ℝ) ^ t • s.2) := by
          rw [← hr_m]
          exact hWmt
        have hstep := sdStepRaw_scale_one hsc1 hsc2 σ A s.1 s'.1 s.2 hWm hWmt'
        rw [hr_m]
        exact hstep.2
  refine ⟨hstates, fun i hi hr0 ↦ ?_⟩
  have hr_i := hstates i hi.le
  obtain ⟨hWi, hWit, -⟩ := hW i hi hr0
  set s := sdIterFrom fl σ A x0 r0 i
  set s' := sdIterFrom fl σ A x0' ((2 : ℝ) ^ t • r0) i
  have hWit' : SdStepWithin fl (InNormalRange p eMin eMax) σ A ((2 : ℝ) ^ t • s.2) := by
    rw [← hr_i]
    exact hWit
  have hstep := sdStepRaw_scale_one hsc1 hsc2 σ A s.1 s'.1 s.2 hWi hWit'
  rw [hr_i]
  exact hstep.1

/-- **Exact dyadic scale invariance of Algorithm 1 steepest descent** in the unbounded-exponent
`rnBinade p` model. -/
theorem sd_scale_invariance_rnBinade (p : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x0 x0' r0 : Fin n → ℝ) (t : ℤ) (i : ℕ) :
    (sdIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) i).2 =
      (2 : ℝ) ^ t • (sdIterFrom (rnBinade p) σ A x0 r0 i).2 ∧
    sdStepCoeff (rnBinade p) σ A (sdIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) i).2 =
      sdStepCoeff (rnBinade p) σ A (sdIterFrom (rnBinade p) σ A x0 r0 i).2 := by
  have hsc1 : ∀ z, True → True → rnBinade p ((2 : ℝ) ^ t * z) = (2 : ℝ) ^ t * rnBinade p z :=
    fun z _ _ ↦ rnBinade_two_zpow_mul p t z
  have hsc2 : ∀ z, True → True →
      rnBinade p ((2 : ℝ) ^ (t + t) * z) = (2 : ℝ) ^ (t + t) * rnBinade p z :=
    fun z _ _ ↦ rnBinade_two_zpow_mul p (t + t) z
  have h2ne : (2 : ℝ) ^ t ≠ 0 := by positivity
  have hstates : ∀ j,
      (sdIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) j).2 =
        (2 : ℝ) ^ t • (sdIterFrom (rnBinade p) σ A x0 r0 j).2 := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      set s := sdIterFrom (rnBinade p) σ A x0 r0 m
      set s' := sdIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) m
      rw [sdIterFrom_succ, sdIterFrom_succ]
      by_cases hr0 : s.2 = 0
      · have hr0' : s'.2 = 0 := by rw [ih, hr0, smul_zero]
        rw [hr0, hr0', sdStep_zero_res, sdStep_zero_res]
        simp
      · have hr0' : s'.2 ≠ 0 := by
          rw [ih]
          exact fun h ↦ hr0 (smul_right_injective _ h2ne (by simpa using h))
        rw [sdStep_of_ne_zero _ σ A _ hr0, sdStep_of_ne_zero _ σ A _ hr0']
        have hstep := sdStepRaw_scale_one hsc1 hsc2 σ A s.1 s'.1 s.2
          (sdStepWithin_of_forall (fun _ ↦ trivial) σ A _)
          (sdStepWithin_of_forall (fun _ ↦ trivial) σ A _)
        rw [ih]
        exact hstep.2
  have hr_i := hstates i
  have hstep := sdStepRaw_scale_one hsc1 hsc2 σ A
    (sdIterFrom (rnBinade p) σ A x0 r0 i).1
    (sdIterFrom (rnBinade p) σ A x0' ((2 : ℝ) ^ t • r0) i).1
    (sdIterFrom (rnBinade p) σ A x0 r0 i).2
    (sdStepWithin_of_forall (fun _ ↦ trivial) σ A _)
    (sdStepWithin_of_forall (fun _ ↦ trivial) σ A _)
  rw [hr_i]
  exact ⟨rfl, hstep.1⟩

/-- Concrete `Fin 2` non-vacuity sanity check instantiating `InNormalRange`, `HscgStepWithin`,
and `hscg_scale_invariance` in IEEE-754 binary64 (`p = 53`, `eMin = -1022`, `eMax = 1023`). -/
theorem scale_invariance_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let r0 : Fin 2 → ℝ := ![1, 2]
    let p0 : Fin 2 → ℝ := ![1, 2]
    let σ := Equiv.refl (Fin 2)
    let fl := rnBinade 53
    InNormalRange 53 (-1022) 1023 (1 : ℝ) ∧
    InNormalRange 53 (-1022) 1023 (2 : ℝ) ∧
    (hscgIterFrom fl σ A 0 ((2 : ℝ) ^ (3 : ℤ) • r0) ((2 : ℝ) ^ (3 : ℤ) • p0) 1).2.1 =
      (2 : ℝ) ^ (3 : ℤ) • (hscgIterFrom fl σ A 0 r0 p0 1).2.1 ∧
    hscgAlpha fl σ A ((2 : ℝ) ^ (3 : ℤ) • r0) ((2 : ℝ) ^ (3 : ℤ) • p0) =
      hscgAlpha fl σ A r0 p0 := by
  dsimp only
  have h1 : InNormalRange 53 (-1022) 1023 (1 : ℝ) := by
    simpa using (isNormalBinaryFloat_zpow_two (p := 53) (by omega)
      (eMin := -1022) (eMax := 1023) (k := 0) (by omega) (by omega)).inNormalRange (by omega)
  have h2 : InNormalRange 53 (-1022) 1023 (2 : ℝ) := by
    simpa using (isNormalBinaryFloat_zpow_two (p := 53) (by omega)
      (eMin := -1022) (eMax := 1023) (k := 1) (by omega) (by omega)).inNormalRange (by omega)
  have h0 := hscg_scale_invariance_rnBinade 53 (Equiv.refl (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    0 0 ![1, 2] ![1, 2] 3 0
  have h1s := hscg_scale_invariance_rnBinade 53 (Equiv.refl (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    0 0 ![1, 2] ![1, 2] 3 1
  exact ⟨h1, h2, h1s.1, by simpa using h0.2.2.1⟩

end ScaleInvariance

end Papers.arxiv_2609_08066
