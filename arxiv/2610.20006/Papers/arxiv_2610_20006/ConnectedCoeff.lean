module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20006.Quantization
public import Papers.arxiv_2610_20006.DDPAction
public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import TauCeti.Analysis.Contour.Residue.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected Interval Coefficients, Log-DDP Shift, and Logarithmic Resolvent

Formalizes the connected interval coefficient $C_I^\pm = \mathsf{K}_I u_a^\pm u_c^\pm$ in
$\log \mathcal{Z}_N^\pm$, the formal log-DDP relation and its first-order single-barrier shift,
and the logarithmic resolvent / Laplace / Bromwich residue bridge from Sections 3.2, 3.3, and 7.5
of Behtash and Kamata (`arXiv:2610.20006v1`).

## Main declarations

* `BarrierInterval.leftWell`, `BarrierInterval.rightWell`, `BarrierInterval.internalWells`:
  outer and internal wells of a consecutive barrier interval $I = [a, b]$.
* `intervalInternalFactor`, `intervalInternalFactor_localOsc`: lateral-independent internal factor
  $\mathsf{K}_I = \prod_{v=a+1}^{c-1} u_v^\pm (1 - u_v^\pm) = \prod A_v / (1 + A_v)^2$.
* `connectedIntervalCoeff`, `intervalMonomial`, `coeff_formalLog_normalizedQuantFunc_interval`,
  `coeff_formalLog_normalizedQuantFunc_triple`: exact formal-logarithm coefficient
  $[\prod_{e \in I} B_e]\log \mathcal{Z}_N = \mathsf{K}_I u_a u_c$ and triple-well corollary.
* `pertU`, `pertZ`, `pertPDDPRatio`, `formalLog_pertZ_minus_eq`,
  `coeff_single_formalLog_pertPDDPRatio`: formal log-DDP relation and single-barrier shift
  $1 - u_e^+ - u_{e+1}^+ = C_{[e]}^- - C_{[e]}^+$.
* `neg_logDeriv_mul`, `laplace_exp_neg_level`, `resolvent_laplace_finite_sum`,
  `resolvent_laplace_tsum`, `bromwich_simpleZero_residue`: logarithmic resolvent normalization,
  Laplace integral representation, and simple-zero Bromwich residue.

## Source correspondence

Corresponds to `arXiv:2610.20006v1`, `ddp_qmi_matching_final_v1.tex`:
- Section 3.2 (`subsec:intervalCoefficient`), Eqs. `eq:tripleConnected`,
  `eq:internalFactorDerivation`, `eq:CIconnected`, `eq:KI`, `eq:spectralTarget`;
- Section 3.3 (`subsec:logResolvent`), Eqs. `eq:normalizationResolvent`, `eq:resolventLaplace`,
  `eq:Bromwich`;
- Section 7.5 (`subsec:nonlinearDDP`), log-DDP relation and single-barrier shift.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_20006

open Finset Filter MeasureTheory
open scoped Topology

/-! ### Part 1: Connected Interval Coefficient (`eq:CIconnected`, `eq:KI`, `eq:spectralTarget`) -/

section ConnectedInterval

/-- Left outer well $a$ of a consecutive barrier interval $I = [a, b]$. -/
def BarrierInterval.leftWell {N : ℕ} (I : BarrierInterval N) : Fin N :=
  ⟨I.left.val, by have := I.left.isLt; omega⟩

/-- Definitional characterization of `BarrierInterval.leftWell`. -/
theorem BarrierInterval.leftWell_def {N : ℕ} (I : BarrierInterval N) :
    I.leftWell = ⟨I.left.val, by have := I.left.isLt; omega⟩ := rfl

/-- Right outer well $c = b + 1$ of a consecutive barrier interval $I = [a, b]$. -/
def BarrierInterval.rightWell {N : ℕ} (I : BarrierInterval N) : Fin N :=
  ⟨I.right.val + 1, by have := I.right.isLt; omega⟩

/-- Definitional characterization of `BarrierInterval.rightWell`. -/
theorem BarrierInterval.rightWell_def {N : ℕ} (I : BarrierInterval N) :
    I.rightWell = ⟨I.right.val + 1, by have := I.right.isLt; omega⟩ := rfl

/-- The set $\{a + 1, \dots, b\}$ of internal wells of a consecutive barrier interval
$I = [a, b]$. -/
def BarrierInterval.internalWells {N : ℕ} (I : BarrierInterval N) : Finset (Fin N) :=
  Finset.univ.filter fun v : Fin N ↦ I.left.val < v.val ∧ v.val ≤ I.right.val

/-- Definitional characterization of `BarrierInterval.internalWells`. -/
theorem BarrierInterval.internalWells_def {N : ℕ} (I : BarrierInterval N) :
    I.internalWells =
      Finset.univ.filter fun v : Fin N ↦ I.left.val < v.val ∧ v.val ≤ I.right.val := rfl

/-- Membership characterization for `BarrierInterval.internalWells`. -/
theorem BarrierInterval.mem_internalWells_iff {N : ℕ} {I : BarrierInterval N} {v : Fin N} :
    v ∈ I.internalWells ↔ I.left.val < v.val ∧ v.val ≤ I.right.val := by
  rw [BarrierInterval.internalWells_def]; simp

/-- Membership characterization for `BarrierInterval.barriers`. -/
theorem BarrierInterval.mem_barriers_iff {N : ℕ} {I : BarrierInterval N} {e : Fin (N - 1)} :
    e ∈ I.barriers ↔ I.left.val ≤ e.val ∧ e.val ≤ I.right.val :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ e))

/-- The internal well factor $\mathsf{K}_I(u) = \prod_{v \in \mathrm{int}(I)} u_v (1 - u_v)$
attached to a consecutive barrier interval $I = [a, b]$ (`eq:KI`). -/
def intervalInternalFactor {N : ℕ} {R : Type*} [CommRing R]
    (u : Fin N → R) (I : BarrierInterval N) : R :=
  ∏ v ∈ I.internalWells, u v * (1 - u v)

/-- Definitional characterization of `intervalInternalFactor`. -/
theorem intervalInternalFactor_def {N : ℕ} {R : Type*} [CommRing R]
    (u : Fin N → R) (I : BarrierInterval N) :
    intervalInternalFactor u I = ∏ v ∈ I.internalWells, u v * (1 - u v) := rfl

/-- On local perturbative oscillations $u_v^\pm$, the internal factor equals
$\prod_{v=a+1}^{c-1} u_v^+ u_v^-$ (`eq:KI`). -/
theorem intervalInternalFactor_localOsc_eq_prod_plus_mul_minus {N : ℕ} {K : Type*} [Field K]
    (σ : Lateral) {A : Fin N → K} (hA : ∀ v : Fin N, 1 + A v ≠ 0) (I : BarrierInterval N) :
    intervalInternalFactor (localOsc σ A) I =
      ∏ v ∈ I.internalWells, localOsc .plus A v * localOsc .minus A v := by
  rw [intervalInternalFactor_def]
  exact Finset.prod_congr rfl fun v _ ↦ localOsc_mul_one_sub σ (hA v)

/-- Lateral independence of the internal factor:
$\mathsf{K}_I(u^\pm) = \prod_{v=a+1}^{c-1} A_v / (1 + A_v)^2$ (`eq:KI`). -/
theorem intervalInternalFactor_localOsc {N : ℕ} {K : Type*} [Field K]
    (σ : Lateral) {A : Fin N → K} (hA : ∀ v : Fin N, 1 + A v ≠ 0) (I : BarrierInterval N) :
    intervalInternalFactor (localOsc σ A) I =
      ∏ v ∈ I.internalWells, A v / (1 + A v) ^ 2 := by
  rw [intervalInternalFactor_localOsc_eq_prod_plus_mul_minus σ hA I]
  exact Finset.prod_congr rfl fun v _ ↦ localOsc_plus_mul_minus (hA v)

/-- Connected interval coefficient $C_I(u) = \mathsf{K}_I(u) u_a u_c$ (`eq:spectralTarget`). -/
def connectedIntervalCoeff {N : ℕ} {R : Type*} [CommRing R]
    (u : Fin N → R) (I : BarrierInterval N) : R :=
  intervalInternalFactor u I * u I.leftWell * u I.rightWell

/-- Definitional characterization of `connectedIntervalCoeff`. -/
theorem connectedIntervalCoeff_def {N : ℕ} {R : Type*} [CommRing R]
    (u : Fin N → R) (I : BarrierInterval N) :
    connectedIntervalCoeff u I = intervalInternalFactor u I * u I.leftWell * u I.rightWell := rfl

/-- The square-free barrier monomial $\prod_{e \in I} B_e$ as a multi-index in
`Fin (N - 1) →₀ ℕ`. -/
noncomputable def intervalMonomial {N : ℕ} (I : BarrierInterval N) : Fin (N - 1) →₀ ℕ :=
  ∑ e ∈ I.barriers, Finsupp.single e 1

/-- Definitional characterization of `intervalMonomial`. -/
theorem intervalMonomial_def {N : ℕ} (I : BarrierInterval N) :
    intervalMonomial I = ∑ e ∈ I.barriers, Finsupp.single e 1 := rfl

/-- Coordinatewise value of `intervalMonomial I`: `1` on barriers in `I` and `0` outside. -/
theorem intervalMonomial_apply {N : ℕ} (I : BarrierInterval N) (e : Fin (N - 1)) :
    intervalMonomial I e = if e ∈ I.barriers then 1 else 0 := by
  rw [intervalMonomial_def, Finsupp.finsetSum_apply]; simp [Finsupp.single_apply]

/-! #### Algebraic power-series helpers -/

section PowerSeriesHelpers

open MvPowerSeries

variable {σ R : Type*}

private theorem coeff_X_mul_single_add [CommSemiring R] (e : σ) (m : σ →₀ ℕ)
    (g : MvPowerSeries σ R) : coeff (Finsupp.single e 1 + m) (X e * g) = coeff m g := by
  rw [X_def, coeff_add_monomial_mul, one_mul]

private theorem coeff_X_pow_mul_eq_zero_of_lt [CommSemiring R] {e : σ} {d : σ →₀ ℕ} {n : ℕ}
    (hn : d e < n) (g : MvPowerSeries σ R) : coeff d (X e ^ n * g) = 0 := by
  rw [X_pow_eq, coeff_monomial_mul, ite_eq_right]
  intro hle; have h := hle e; simp only [Finsupp.single_eq_same] at h; omega

private theorem coeff_single_eq_constantCoeff_pderiv [CommSemiring R] (e : σ)
    (f : MvPowerSeries σ R) : coeff (Finsupp.single e 1) f = constantCoeff (pderiv e f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp

private theorem coeff_single_mul_of_const_one [CommSemiring R] {f g : MvPowerSeries σ R}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (e : σ) :
    coeff (Finsupp.single e 1) (f * g) =
      coeff (Finsupp.single e 1) f + coeff (Finsupp.single e 1) g := by
  simp only [coeff_single_eq_constantCoeff_pderiv, Derivation.leibniz, map_add, smul_eq_mul,
    map_mul, hf, hg, one_mul, add_comm]

private theorem coeff_single_unit_inv [CommRing R] {u : (MvPowerSeries σ R)ˣ}
    (hu : constantCoeff u.val = 1) (e : σ) :
    coeff (Finsupp.single e 1) (u⁻¹).val = -coeff (Finsupp.single e 1) u.val := by
  classical
  have hmul : u.val * (u⁻¹).val = 1 := u.val_inv
  have hinv_c : constantCoeff (u⁻¹).val = 1 := by
    have h := congrArg constantCoeff hmul; rw [map_mul, map_one, hu, one_mul] at h; exact h
  have h := congrArg (coeff (Finsupp.single e 1)) hmul
  rw [coeff_single_mul_of_const_one hu hinv_c, coeff_one,
    ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero)] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem coeff_single_formalLog [CommRing R] [Algebra ℚ R] {f : MvPowerSeries σ R}
    (hf : constantCoeff f = 1) (e : σ) :
    coeff (Finsupp.single e 1) (formalLog f) = coeff (Finsupp.single e 1) f := by
  have h := congrArg constantCoeff (mul_pderiv_formalLog hf e)
  simp only [map_mul, hf, one_mul, ← coeff_single_eq_constantCoeff_pderiv] at h; exact h

private theorem coeff_formalLog_one_add_X_mul_eq_zero [CommRing R] [Algebra ℚ R]
    {e : σ} {d : σ →₀ ℕ} (he : d e = 0) (g : MvPowerSeries σ R) :
    coeff d (formalLog (1 + X e * g)) = 0 := by
  rw [formalLog_def, add_sub_cancel_left,
    PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (by simp))]
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n => rw [mul_pow, coeff_X_pow_mul_eq_zero_of_lt (by omega : d e < n + 1), smul_zero]

private theorem coeff_formalLog_one_add_X_mul_single_add [CommRing R] [Algebra ℚ R]
    {e : σ} {m : σ →₀ ℕ} (hm : m e = 0) (g : MvPowerSeries σ R) :
    coeff (Finsupp.single e 1 + m) (formalLog (1 + X e * g)) = coeff m g := by
  rw [formalLog_def, add_sub_cancel_left,
    PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)),
    finsum_eq_single _ 1]
  · rw [PowerSeries.coeff_one_log, one_smul, pow_one, coeff_X_mul_single_add]
  · intro n hn; cases n with
    | zero => simp
    | succ n =>
      have hde : (Finsupp.single e 1 + m : σ →₀ ℕ) e < n + 1 := by
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hm]; omega
      rw [mul_pow, coeff_X_pow_mul_eq_zero_of_lt hde, smul_zero]

private theorem order_pow_ge_of_constantCoeff_zero [CommRing R]
    {g : MvPowerSeries σ R} (hg : constantCoeff g = 0) (n : ℕ) : (n : ENat) ≤ (g ^ n).order := by
  have h1 : (1 : ENat) ≤ g.order := nat_le_order fun d hd ↦ by
    have hd0 : d = 0 := Finsupp.ext fun i ↦ by
      by_contra hi; simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
      have hle : d i ≤ d.degree :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
      omega
    subst hd0; simpa [coeff_zero_eq_constantCoeff] using hg
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]; exact le_trans (add_le_add ih h1) le_order_mul

private theorem formalLog_prod [CommRing R] [Algebra ℚ R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ R) (hf : ∀ i ∈ s, constantCoeff (f i) = 1) :
    formalLog (∏ i ∈ s, f i) = ∑ i ∈ s, formalLog (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, constantCoeff (f i) = 1 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      formalLog_mul (hf a (Finset.mem_insert_self a s))
        (by rw [map_prod]; exact Finset.prod_eq_one hfs), ih hfs]

end PowerSeriesHelpers

/-! #### Variable-support invariant and prefix ratio recurrence for `Z_k, Z̃_k` -/

section RatioRecurrence

open MvPowerSeries

section OnlyVars

variable {m : ℕ} {R : Type*}

private def OnlyVarsLt [CommSemiring R] (k : ℕ) (f : MvPowerSeries (Fin m) R) : Prop :=
  ∀ d : Fin m →₀ ℕ, (∃ e : Fin m, k ≤ e.val ∧ d e ≠ 0) → coeff d f = 0

private theorem onlyVarsLt_mono [CommSemiring R] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {f : MvPowerSeries (Fin m) R} (hf : OnlyVarsLt k₁ f) : OnlyVarsLt k₂ f :=
  fun d ⟨e, he, hd⟩ ↦ hf d ⟨e, le_trans hk he, hd⟩

private theorem onlyVarsLt_C [CommSemiring R] (k : ℕ) (r : R) :
    OnlyVarsLt k (C r : MvPowerSeries (Fin m) R) := fun _ ⟨_, _, hde⟩ ↦
  coeff_C_of_ne_zero (fun h ↦ hde (by simp [h])) r

private theorem onlyVarsLt_X [CommSemiring R] {k : ℕ} {e : Fin m} (he : e.val < k) :
    OnlyVarsLt k (X e : MvPowerSeries (Fin m) R) := fun d ⟨e', he', hde'⟩ ↦ by
  rw [coeff_X, ite_eq_right]
  intro h; have hval := DFunLike.congr_fun h e'
  rw [Finsupp.single_eq_of_ne (show e' ≠ e from fun heq ↦ by omega)] at hval; exact hde' hval

private theorem onlyVarsLt_add [CommSemiring R] {k : ℕ} {f g : MvPowerSeries (Fin m) R}
    (hf : OnlyVarsLt k f) (hg : OnlyVarsLt k g) : OnlyVarsLt k (f + g) := fun d hd ↦ by
  rw [map_add, hf d hd, hg d hd, add_zero]

private theorem onlyVarsLt_mul [CommSemiring R] {k : ℕ} {f g : MvPowerSeries (Fin m) R}
    (hf : OnlyVarsLt k f) (hg : OnlyVarsLt k g) : OnlyVarsLt k (f * g) := fun d ⟨e, he, hde⟩ ↦ by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1 e + p.2 e = d e := by
    simpa [Finsupp.add_apply] using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) e
  by_cases h1 : p.1 e = 0
  · rw [hg p.2 ⟨e, he, by omega⟩, mul_zero]
  · rw [hf p.1 ⟨e, he, h1⟩, zero_mul]

private theorem onlyVarsLt_pow [CommSemiring R] {k : ℕ} {f : MvPowerSeries (Fin m) R}
    (hf : OnlyVarsLt k f) (n : ℕ) : OnlyVarsLt k (f ^ n) := by
  induction n with
  | zero => simpa using onlyVarsLt_C (m := m) (R := R) k 1
  | succ n ih => rw [pow_succ]; exact onlyVarsLt_mul ih hf

private theorem onlyVarsLt_of_mul_eq_one [CommRing R] {k : ℕ} {f g : MvPowerSeries (Fin m) R}
    (hf : OnlyVarsLt k f) (hfc : constantCoeff f = 1) (hfg : f * g = 1) : OnlyVarsLt k g := by
  suffices ∀ n : ℕ, ∀ d : Fin m →₀ ℕ, d.degree = n →
      (∃ e : Fin m, k ≤ e.val ∧ d e ≠ 0) → coeff d g = 0 from fun d hd ↦ this d.degree d rfl hd
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d hdn ⟨e, he, hde⟩
    have hmul : coeff d (f * g) = 0 := by
      rw [hfg, coeff_one, ite_eq_right (fun h ↦ hde (by simp [h]))]
    rw [coeff_mul, Finset.sum_eq_single (0, d)] at hmul
    · simpa [coeff_zero_eq_constantCoeff, hfc] using hmul
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have hp1_ne : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by simpa [h0] using hp))
      have hdeg1 : 0 < p.1.degree := by
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hp1_ne
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨i, hi, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩
      have hdeg_add : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
      have hsum : p.1 e + p.2 e = d e := by
        simpa [Finsupp.add_apply] using DFunLike.congr_fun hp e
      by_cases h1 : p.1 e = 0
      · rw [ih p.2.degree (by omega) p.2 rfl ⟨e, he, by omega⟩, mul_zero]
      · rw [hf p.1 ⟨e, he, h1⟩, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add d)) h

private theorem onlyVarsLt_formalLog [CommRing R] [Algebra ℚ R] {k : ℕ}
    {f : MvPowerSeries (Fin m) R} (hf : OnlyVarsLt k f) (hfc : constantCoeff f = 1) :
    OnlyVarsLt k (formalLog f) := fun d hd ↦ by
  have hsub : OnlyVarsLt k (f - 1) := fun d' hd' ↦ by
    rw [map_sub, hf d' hd', coeff_one,
      ite_eq_right (fun h0 ↦ let ⟨_, _, h⟩ := hd'; h (by simp [h0])), sub_zero]
  rw [formalLog_def, PowerSeries.coeff_subst
    (PowerSeries.HasSubst.of_constantCoeff_zero (by rw [map_sub, map_one, hfc, sub_self]))]
  exact finsum_eq_zero_of_forall_eq_zero fun n ↦ by rw [onlyVarsLt_pow hsub n d hd, smul_zero]

end OnlyVars

variable {N : ℕ} {R : Type*} [CommRing R]

private noncomputable def prefixZ (u : Fin N → R) (k : ℕ) (hk : k < N) :
    MvPowerSeries (Fin (N - 1)) R :=
  (chainRecPair (fun v ↦ C (u v)) (fun _ ↦ 1) X k hk).1

private noncomputable def prefixZTilde (u : Fin N → R) (k : ℕ) (hk : k < N) :
    MvPowerSeries (Fin (N - 1)) R :=
  (chainRecPair (fun v ↦ C (u v)) (fun _ ↦ 1) X k hk).2

private theorem prefixZ_props (u : Fin N → R) (k : ℕ) (hk : k < N) :
    constantCoeff (prefixZ u k hk) = 1 ∧ constantCoeff (prefixZTilde u k hk) = u ⟨k, hk⟩ ∧
      OnlyVarsLt k (prefixZ u k hk) ∧ OnlyVarsLt k (prefixZTilde u k hk) := by
  induction k with
  | zero =>
    refine ⟨by simp [prefixZ, chainRecPair_zero], by simp [prefixZTilde, chainRecPair_zero],
      by simpa [prefixZ, chainRecPair_zero] using onlyVarsLt_C (m := N - 1) (R := R) 0 1,
      by simpa [prefixZTilde, chainRecPair_zero] using
        onlyVarsLt_C (m := N - 1) (R := R) 0 (u ⟨0, hk⟩)⟩
  | succ k ih =>
    obtain ⟨hcZ, _, hltZ, hltZT⟩ := ih (by omega)
    have hZ : prefixZ u (k + 1) hk = prefixZ u k (by omega) +
        X ⟨k, by omega⟩ * C (u ⟨k + 1, hk⟩) * prefixZTilde u k (by omega) := by
      simp [prefixZ, prefixZTilde, chainRecPair_succ]
    have hZT : prefixZTilde u (k + 1) hk = C (u ⟨k + 1, hk⟩) *
        (prefixZ u k (by omega) + X ⟨k, by omega⟩ * prefixZTilde u k (by omega)) := by
      simp [prefixZ, prefixZTilde, chainRecPair_succ]
    refine ⟨by simp [hZ, hcZ], by simp [hZT, hcZ],
      hZ ▸ onlyVarsLt_add (onlyVarsLt_mono (Nat.le_succ k) hltZ)
        (onlyVarsLt_mul (onlyVarsLt_mul (onlyVarsLt_X (Nat.lt_succ_self k)) (onlyVarsLt_C _ _))
          (onlyVarsLt_mono (Nat.le_succ k) hltZT)),
      hZT ▸ onlyVarsLt_mul (onlyVarsLt_C _ _) (onlyVarsLt_add (onlyVarsLt_mono (Nat.le_succ k) hltZ)
        (onlyVarsLt_mul (onlyVarsLt_X (Nat.lt_succ_self k))
          (onlyVarsLt_mono (Nat.le_succ k) hltZT)))⟩

private noncomputable def prefixZUnit (u : Fin N → R) (k : ℕ) (hk : k < N) :
    (MvPowerSeries (Fin (N - 1)) R)ˣ :=
  (isUnit_iff_constantCoeff.mpr (by rw [(prefixZ_props u k hk).1]; exact isUnit_one)).unit

private theorem prefixZ_mul_inv (u : Fin N → R) (k : ℕ) (hk : k < N) :
    prefixZ u k hk * ((prefixZUnit u k hk)⁻¹).val = 1 := by
  have h : (prefixZUnit u k hk).val = prefixZ u k hk := IsUnit.unit_spec _
  rw [← h]; exact (prefixZUnit u k hk).val_inv

private noncomputable def prefixRatio (u : Fin N → R) (k : ℕ) (hk : k < N) :
    MvPowerSeries (Fin (N - 1)) R :=
  prefixZTilde u k hk * ((prefixZUnit u k hk)⁻¹).val

private noncomputable def stepFactor (u : Fin N → R) (k : ℕ) (hk : k + 1 < N) :
    MvPowerSeries (Fin (N - 1)) R :=
  1 + X ⟨k, by omega⟩ * C (u ⟨k + 1, hk⟩) * prefixRatio u k (by omega)

private theorem constantCoeff_prefixRatio (u : Fin N → R) (k : ℕ) (hk : k < N) :
    constantCoeff (prefixRatio u k hk) = u ⟨k, hk⟩ := by
  have hinv : constantCoeff ((prefixZUnit u k hk)⁻¹).val = 1 := by
    have h := congrArg constantCoeff (prefixZ_mul_inv u k hk)
    rw [map_mul, map_one, (prefixZ_props u k hk).1, one_mul] at h; exact h
  rw [prefixRatio, map_mul, (prefixZ_props u k hk).2.1, hinv, mul_one]

private theorem onlyVarsLt_stepFactor (u : Fin N → R) (k : ℕ) (hk : k + 1 < N) :
    OnlyVarsLt (k + 1) (stepFactor u k hk) := by
  have hinv := onlyVarsLt_of_mul_eq_one (prefixZ_props u k (by omega)).2.2.1
    (prefixZ_props u k (by omega)).1 (prefixZ_mul_inv u k (by omega))
  exact onlyVarsLt_add (by simpa using onlyVarsLt_C (m := N - 1) (R := R) (k + 1) 1)
    (onlyVarsLt_mul (onlyVarsLt_mul (onlyVarsLt_X (Nat.lt_succ_self k)) (onlyVarsLt_C _ _))
      (onlyVarsLt_mono (Nat.le_succ k) (onlyVarsLt_mul (prefixZ_props u k (by omega)).2.2.2 hinv)))

private theorem prefixZ_succ_eq_mul_stepFactor (u : Fin N → R) (k : ℕ) (hk : k + 1 < N) :
    prefixZ u (k + 1) hk = prefixZ u k (by omega) * stepFactor u k hk := by
  have hZ : prefixZ u (k + 1) hk = prefixZ u k (by omega) +
      X ⟨k, by omega⟩ * C (u ⟨k + 1, hk⟩) * prefixZTilde u k (by omega) := by
    simp [prefixZ, prefixZTilde, chainRecPair_succ]
  rw [hZ, stepFactor, prefixRatio]
  linear_combination -(X ⟨k, by omega⟩ * C (u ⟨k + 1, hk⟩) * prefixZTilde u k (by omega)) *
    prefixZ_mul_inv u k (by omega)

private theorem coeff_prefixRatio_succ (u : Fin N → R) (k : ℕ) (hk : k + 1 < N)
    (m : Fin (N - 1) →₀ ℕ) (hm : m ⟨k, by omega⟩ = 0) :
    coeff (Finsupp.single ⟨k, by omega⟩ 1 + m) (prefixRatio u (k + 1) hk) =
      u ⟨k + 1, hk⟩ * (1 - u ⟨k + 1, hk⟩) * coeff m (prefixRatio u k (by omega)) := by
  let xk : MvPowerSeries (Fin (N - 1)) R := X ⟨k, by omega⟩
  let uk1 : MvPowerSeries (Fin (N - 1)) R := C (u ⟨k + 1, hk⟩)
  let hkR : MvPowerSeries (Fin (N - 1)) R := prefixRatio u k (by omega)
  have hstep_mul : stepFactor u k hk * prefixRatio u (k + 1) hk = uk1 * (1 + xk * hkR) := by
    apply (isUnit_iff_constantCoeff.mpr
      (by rw [(prefixZ_props u k (by omega)).1]; exact isUnit_one)).mul_left_cancel
    have hZT : prefixZTilde u (k + 1) hk =
        uk1 * (prefixZ u k (by omega) + xk * prefixZTilde u k (by omega)) := by
      simp [prefixZ, prefixZTilde, chainRecPair_succ, uk1, xk]
    have h1 : prefixZ u k (by omega) * (stepFactor u k hk * prefixRatio u (k + 1) hk) =
        prefixZTilde u (k + 1) hk := by
      rw [← mul_assoc, ← prefixZ_succ_eq_mul_stepFactor, prefixRatio]
      linear_combination prefixZTilde u (k + 1) hk * prefixZ_mul_inv u (k + 1) hk
    rw [h1, hZT]; dsimp only [hkR, prefixRatio]
    linear_combination -(uk1 * xk * prefixZTilde u k (by omega)) * prefixZ_mul_inv u k (by omega)
  have huR : IsUnit (stepFactor u k hk) := isUnit_iff_constantCoeff.mpr (by simp [stepFactor])
  set invR := (huR.unit⁻¹).val
  have hRinv : stepFactor u k hk * invR = 1 := huR.unit.val_inv
  have hinv_sub : invR = 1 - xk * (uk1 * hkR * invR) := by
    have h := hRinv; rw [stepFactor] at h; linear_combination h
  have hdiff : stepFactor u k hk * (prefixRatio u (k + 1) hk - uk1) =
      C (u ⟨k + 1, hk⟩ * (1 - u ⟨k + 1, hk⟩)) * xk * hkR := by
    rw [mul_sub, hstep_mul, stepFactor, map_mul, map_sub, map_one]; ring
  have hrec : prefixRatio u (k + 1) hk = uk1 +
      xk * (C (u ⟨k + 1, hk⟩ * (1 - u ⟨k + 1, hk⟩)) * hkR) -
      xk ^ 2 * (C (u ⟨k + 1, hk⟩ * (1 - u ⟨k + 1, hk⟩)) * hkR * (uk1 * hkR * invR)) := by
    linear_combination invR * hdiff - (prefixRatio u (k + 1) hk - uk1) * hRinv +
      (C (u ⟨k + 1, hk⟩ * (1 - u ⟨k + 1, hk⟩)) * xk * hkR) * hinv_sub
  have hne0 : (Finsupp.single (⟨k, by omega⟩ : Fin (N - 1)) 1 + m) ≠ 0 := fun h0 ↦ by
    have := DFunLike.congr_fun h0 ⟨k, by omega⟩; simp at this
  have hlt2 : (Finsupp.single (⟨k, by omega⟩ : Fin (N - 1)) 1 + m : Fin (N - 1) →₀ ℕ)
      ⟨k, by omega⟩ < 2 := by simp only [Finsupp.add_apply, Finsupp.single_eq_same, hm]; omega
  rw [hrec, map_sub, map_add, coeff_C_of_ne_zero hne0, zero_add,
    coeff_X_mul_single_add, coeff_X_pow_mul_eq_zero_of_lt hlt2, sub_zero, coeff_C_mul]

private theorem formalLog_prefixZ [Algebra ℚ R] (u : Fin N → R) (k : ℕ) (hk : k < N) :
    formalLog (prefixZ u k hk) = ∑ j : Fin k, formalLog (stepFactor u j.val (by omega)) := by
  induction k with
  | zero => simp [prefixZ, chainRecPair_zero]
  | succ k ih =>
    rw [prefixZ_succ_eq_mul_stepFactor,
      formalLog_mul (prefixZ_props u k (by omega)).1 (by simp [stepFactor]),
      ih (by omega), Fin.sum_univ_castSucc]; rfl

private noncomputable def subIntervalMonomial (N a k : ℕ) : Fin (N - 1) →₀ ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin (N - 1) ↦ a ≤ e.val ∧ e.val < k), Finsupp.single e 1

private theorem subIntervalMonomial_apply (N a k : ℕ) (e : Fin (N - 1)) :
    subIntervalMonomial N a k e = if a ≤ e.val ∧ e.val < k then 1 else 0 := by
  rw [subIntervalMonomial, Finsupp.finsetSum_apply]; simp [Finsupp.single_apply]

private theorem subIntervalMonomial_succ {a k : ℕ} (hak : a ≤ k) (hk : k < N - 1) :
    subIntervalMonomial N a (k + 1) = Finsupp.single ⟨k, hk⟩ 1 + subIntervalMonomial N a k := by
  ext e; simp only [Finsupp.add_apply, subIntervalMonomial_apply, Finsupp.single_apply]
  by_cases he : (⟨k, hk⟩ : Fin (N - 1)) = e
  · subst he; simp [hak]
  · have hne : e.val ≠ k := fun h ↦ he (Fin.ext h.symm)
    simp only [he, ↓reduceIte, zero_add]
    congr 1; exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩

private theorem coeff_prefixRatio_subInterval (u : Fin N → R) (a k : ℕ)
    (hak : a ≤ k) (hk : k < N) :
    coeff (subIntervalMonomial N a k) (prefixRatio u k hk) =
      (∏ v ∈ Finset.univ.filter (fun v : Fin N ↦ a < v.val ∧ v.val ≤ k),
        u v * (1 - u v)) * u ⟨a, by omega⟩ := by
  induction k, hak using Nat.le_induction with
  | base =>
    rw [show subIntervalMonomial N a a = 0 by ext e; simp [subIntervalMonomial_apply],
      show Finset.univ.filter (fun v : Fin N ↦ a < v.val ∧ v.val ≤ a) = ∅ by ext v; simp,
      Finset.prod_empty, one_mul, coeff_zero_eq_constantCoeff, constantCoeff_prefixRatio]
  | succ k hak' ih =>
    have hfilt : Finset.univ.filter (fun v : Fin N ↦ a < v.val ∧ v.val ≤ k + 1) =
        insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun v : Fin N ↦ a < v.val ∧ v.val ≤ k)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [subIntervalMonomial_succ hak' (by omega),
      coeff_prefixRatio_succ u k hk _ (by simp [subIntervalMonomial_apply]),
      ih (by omega), hfilt, Finset.prod_insert (by simp)]; ring

end RatioRecurrence

/-- **Connected Interval Coefficient Formula (`eq:CIconnected`, `eq:spectralTarget`)**:
Over any commutative `ℚ`-algebra `R`, the coefficient of the square-free barrier monomial
$\prod_{e \in I} B_e$ in $\log \mathcal{Z}_N(u, B)$ equals
$C_I(u) = \mathsf{K}_I(u) u_a u_c$. -/
theorem coeff_formalLog_normalizedQuantFunc_interval {N : ℕ} {R : Type*}
    [CommRing R] [Algebra ℚ R] (u : Fin N → R) (I : BarrierInterval N) :
    MvPowerSeries.coeff (intervalMonomial I)
      (MvPowerSeries.formalLog
        (normalizedQuantFunc (fun v ↦ MvPowerSeries.C (u v)) MvPowerSeries.X)) =
      connectedIntervalCoeff u I := by
  have hN : 0 < N := by have := I.left.isLt; omega
  rw [← chainRecPair_fst_eq_normalizedQuantFunc hN, show (chainRecPair _ _ _ _ _).1 =
    prefixZ u (N - 1) (by omega) from rfl, formalLog_prefixZ u (N - 1) (by omega), map_sum,
    Finset.sum_eq_single I.right]
  · have hmon : intervalMonomial I =
        Finsupp.single I.right 1 + subIntervalMonomial N I.left.val I.right.val := by
      have heq : intervalMonomial I = subIntervalMonomial N I.left.val (I.right.val + 1) := by
        ext e; simp only [intervalMonomial_apply, BarrierInterval.mem_barriers_iff,
          subIntervalMonomial_apply]
        congr 1; exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
      simpa using heq.trans (subIntervalMonomial_succ I.le I.right.isLt)
    rw [show stepFactor u I.right.val (by have := I.right.isLt; omega) =
        1 + MvPowerSeries.X I.right * (MvPowerSeries.C (u I.rightWell) *
          prefixRatio u I.right.val (by have := I.right.isLt; omega)) by
        rw [stepFactor, BarrierInterval.rightWell_def, mul_assoc],
      hmon, coeff_formalLog_one_add_X_mul_single_add (by simp [subIntervalMonomial_apply]),
      MvPowerSeries.coeff_C_mul,
      coeff_prefixRatio_subInterval u I.left.val I.right.val I.le (by have := I.right.isLt; omega),
      connectedIntervalCoeff_def, intervalInternalFactor_def, BarrierInterval.internalWells_def,
      BarrierInterval.leftWell_def]; ring
  · intro j _ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine onlyVarsLt_formalLog (onlyVarsLt_stepFactor u j.val (by omega))
        (by simp [stepFactor]) (intervalMonomial I) ⟨I.right, by omega, ?_⟩
      simp [intervalMonomial_apply, BarrierInterval.mem_barriers_iff, I.le]
    · rw [show stepFactor u j.val (by omega) = 1 + MvPowerSeries.X j *
          (MvPowerSeries.C (u ⟨j.val + 1, by omega⟩) * prefixRatio u j.val (by omega)) by
          rw [stepFactor, mul_assoc]]
      refine coeff_formalLog_one_add_X_mul_eq_zero ?_ _
      simp only [intervalMonomial_apply, BarrierInterval.mem_barriers_iff]
      exact ite_eq_right (show ¬ (I.left.val ≤ j.val ∧ j.val ≤ I.right.val) by omega)
  · exact fun h ↦ absurd (Finset.mem_univ I.right) h

/-- **Triple-Well Connected Coefficient (`eq:tripleConnected`)**:
$[B_1 B_2] \log \mathcal{Z}_3 = u_1 u_3 u_2 (1 - u_2)$. -/
theorem coeff_formalLog_normalizedQuantFunc_triple {R : Type*} [CommRing R] [Algebra ℚ R]
    (u : Fin 3 → R) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)
      (MvPowerSeries.formalLog
        (normalizedQuantFunc (fun v ↦ MvPowerSeries.C (u v)) MvPowerSeries.X)) =
      u 0 * u 2 * (u 1 * (1 - u 1)) := by
  let I : BarrierInterval 3 := ⟨0, 1, by decide⟩
  have h := coeff_formalLog_normalizedQuantFunc_interval u I
  rw [show intervalMonomial I = Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 by
        ext e; rw [intervalMonomial_apply]; simp only [BarrierInterval.mem_barriers_iff]
        fin_cases e <;> simp [I],
      connectedIntervalCoeff_def, intervalInternalFactor_def,
      show I.internalWells = {1} by
        ext v; fin_cases v <;> simp [I, BarrierInterval.mem_internalWells_iff],
      Finset.prod_singleton, BarrierInterval.leftWell_def, BarrierInterval.rightWell_def] at h
  rw [h]; change u 1 * (1 - u 1) * u 0 * u 2 = u 0 * u 2 * (u 1 * (1 - u 1)); ring

end ConnectedInterval

/-! ### Part 2: Formal Log-DDP Relation and First-Order Shift (Sec. 7.5) -/

section FormalLogDDP

private theorem one_add_pertA_mul_inv {N : ℕ} (v : Fin N) :
    (1 + pertA v) * ((isUnit_one_add_pertA v).unit⁻¹).val = 1 := by
  conv_lhs => arg 1; rw [← (isUnit_one_add_pertA v).unit_spec]
  exact (isUnit_one_add_pertA v).unit.val_inv

/-- Local perturbative oscillation $u_v^\pm$ realized inside `PertCoeffRing N`. -/
noncomputable def pertU {N : ℕ} (σ : Lateral) (v : Fin N) : PertCoeffRing N :=
  (if lateralParityMatch σ v then pertA v else 1) * ((isUnit_one_add_pertA v).unit⁻¹).val

/-- Definitional characterization of `pertU`. -/
theorem pertU_def {N : ℕ} (σ : Lateral) (v : Fin N) :
    pertU σ v = (if lateralParityMatch σ v then pertA v else 1) *
      ((isUnit_one_add_pertA v).unit⁻¹).val := rfl

private theorem pertU_mul_one_add {N : ℕ} (σ : Lateral) (v : Fin N) :
    pertU σ v * (1 + pertA v) = lateralWellFactor σ pertA v := by
  rw [pertU_def, lateralWellFactor_def]
  linear_combination (if lateralParityMatch σ v then pertA v else 1) * one_add_pertA_mul_inv v

/-- Complementary sum rule $u_v^+ + u_v^- = 1$ in `PertCoeffRing N`. -/
theorem pertU_plus_add_minus {N : ℕ} (v : Fin N) : pertU .plus v + pertU .minus v = 1 := by
  apply (isUnit_one_add_pertA v).mul_right_cancel
  rw [add_mul, one_mul, pertU_mul_one_add, pertU_mul_one_add,
    lateralWellFactor_def, lateralWellFactor_def]
  simp only [lateralParityMatch_plus, lateralParityMatch_minus]
  by_cases hv : Odd (v.val + 1)
  · simp only [hv, Nat.not_even_iff_odd.mpr hv, ↓reduceIte]; ring
  · simp only [hv, Nat.not_odd_iff_even.mp hv, ↓reduceIte]

/-- Normalized quantization series $\mathcal{Z}_N^\pm$ over `PertCoeffRing N`. -/
noncomputable def pertZ {N : ℕ} (σ : Lateral) : MvPowerSeries (Fin (N - 1)) (PertCoeffRing N) :=
  normalizedQuantFunc (fun v ↦ MvPowerSeries.C (pertU σ v)) MvPowerSeries.X

/-- Definitional characterization of `pertZ`. -/
theorem pertZ_def {N : ℕ} (σ : Lateral) :
    pertZ (N := N) σ = normalizedQuantFunc (fun v ↦ MvPowerSeries.C (pertU σ v)) MvPowerSeries.X :=
  rfl

/-- The constant coefficient of `pertZ σ` is `1`. -/
@[simp]
theorem constantCoeff_pertZ {N : ℕ} (σ : Lateral) :
    MvPowerSeries.constantCoeff (pertZ (N := N) σ) = 1 := by
  rw [pertZ_def, normalizedQuantFunc_def, map_sum, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS; obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    rw [map_mul, map_prod, Finset.prod_eq_zero he (MvPowerSeries.constantCoeff_X e), zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ ∅) h

/-- The formal DDP perturbative ratio
$P_N(\mathfrak{S}A) / P_N(A) = \prod_{v=1}^N (1 + \mathfrak{S}_0^{\mathrm{DDP}}[A_v])(1 + A_v)^{-1}$
in `MvPowerSeries (Fin (N - 1)) (PertCoeffRing N)`. -/
noncomputable def pertPDDPRatio (N : ℕ) : MvPowerSeries (Fin (N - 1)) (PertCoeffRing N) :=
  ∏ v : Fin N, (1 + ddpActionA pertA v) * MvPowerSeries.C ((isUnit_one_add_pertA v).unit⁻¹).val

/-- Definitional characterization of `pertPDDPRatio`. -/
theorem pertPDDPRatio_def (N : ℕ) :
    pertPDDPRatio N = ∏ v : Fin N,
      (1 + ddpActionA pertA v) * MvPowerSeries.C ((isUnit_one_add_pertA v).unit⁻¹).val := rfl

/-- The constant coefficient of `pertPDDPRatio N` is `1`. -/
@[simp]
theorem constantCoeff_pertPDDPRatio (N : ℕ) :
    MvPowerSeries.constantCoeff (pertPDDPRatio N) = 1 := by
  rw [pertPDDPRatio_def, map_prod]
  exact Finset.prod_eq_one fun v _ ↦ by
    rw [map_mul, map_add, map_one, constantCoeff_ddpActionA, MvPowerSeries.constantCoeff_C]
    exact one_add_pertA_mul_inv v

private theorem ddpCoeffHom_pertA {N : ℕ} (v : Fin N) :
    ddpCoeffHom N (pertA v) = ddpActionA pertA v :=
  (IsLocalization.Away.lift_eq _ _ (MvPolynomial.X v)).trans (MvPolynomial.eval₂Hom_X' _ _ _)

private theorem ddpCoeffHom_algebraMap {N : ℕ} (q : ℚ) :
    ddpCoeffHom N (algebraMap ℚ (PertCoeffRing N) q) =
      MvPowerSeries.C (algebraMap ℚ (PertCoeffRing N) q) := by
  rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin N) ℚ) (PertCoeffRing N),
    MvPolynomial.algebraMap_eq]
  exact (IsLocalization.Away.lift_eq _ _ (MvPolynomial.C q)).trans (MvPolynomial.eval₂Hom_C _ _ q)

private theorem constantCoeff_ddpSeriesHom {N : ℕ}
    (f : MvPowerSeries (Fin (N - 1)) (PertCoeffRing N)) :
    MvPowerSeries.constantCoeff (ddpSeriesHom N f) = MvPowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_ddpSeriesHom]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_ddpCoeffHom]

/-- `ddpSeriesHom N` commutes with `MvPowerSeries.formalLog` on series with constant
coefficient `1`. -/
theorem formalLog_ddpSeriesHom {N : ℕ} {f : MvPowerSeries (Fin (N - 1)) (PertCoeffRing N)}
    (hf : MvPowerSeries.constantCoeff f = 1) :
    ddpSeriesHom N (MvPowerSeries.formalLog f) = MvPowerSeries.formalLog (ddpSeriesHom N f) := by
  open MvPowerSeries in
  let logT (M : ℕ) (g : MvPowerSeries (Fin (N - 1)) (PertCoeffRing N)) :=
    ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n (PowerSeries.log (PertCoeffRing N)) • g ^ n
  have hu0 : constantCoeff (f - 1) = 0 := by rw [map_sub, map_one, hf, sub_self]
  have htrunc : ∀ (g : MvPowerSeries (Fin (N - 1)) (PertCoeffRing N)),
      constantCoeff g = 0 → ∀ (M : ℕ) (m : Fin (N - 1) →₀ ℕ), m.degree ≤ M →
      coeff m (formalLog (1 + g)) = coeff m (logT M g) := fun g hg M m hm ↦ by
    rw [formalLog_def, add_sub_cancel_left,
      PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hg), map_sum]
    simp_rw [map_smul]
    refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
    rw [Function.mem_support] at hn; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    have hlt : (m.degree : ENat) < (g ^ n).order :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) (order_pow_ge_of_constantCoeff_zero hg n)
    exact hn (by rw [coeff_of_lt_order hlt, smul_zero])
  have hmap_trunc : ∀ M, ddpSeriesHom N (logT M (f - 1)) = logT M (ddpSeriesHom N (f - 1)) := by
    intro M; simp only [logT, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [PowerSeries.coeff_log]; split_ifs
    · simp
    · simp only [smul_eq_C_mul]; rw [map_mul, map_pow, ddpSeriesHom_C, ddpCoeffHom_algebraMap]
  ext d; rw [coeff_ddpSeriesHom]
  have hleft : ∀ e ∈ Finset.antidiagonal d,
      coeff e.2 (ddpCoeffHom N (coeff e.1 (formalLog f))) =
        coeff e.2 (ddpCoeffHom N (coeff e.1 (logT d.degree (f - 1)))) := fun e he ↦ by
    have hdeg : e.1.degree ≤ d.degree := by
      have : e.1.degree + e.2.degree = d.degree := by rw [← map_add, Finset.mem_antidiagonal.mp he]
      omega
    have hf' := htrunc (f - 1) hu0 d.degree e.1 hdeg
    rw [add_sub_cancel] at hf'; rw [hf']
  rw [Finset.sum_congr rfl hleft, ← coeff_ddpSeriesHom, hmap_trunc d.degree]
  have hright := htrunc (ddpSeriesHom N (f - 1)) (by rw [constantCoeff_ddpSeriesHom, hu0])
    d.degree d le_rfl
  rw [show 1 + ddpSeriesHom N (f - 1) = ddpSeriesHom N f by rw [map_sub, map_one, add_sub_cancel]]
    at hright
  exact hright.symm

private theorem normalizedQuantFunc_mul_prod {N : ℕ} {R : Type*} [CommSemiring R]
    (σ : Lateral) (A u : Fin N → R) (B : Fin (N - 1) → R)
    (hu : ∀ v, u v * (1 + A v) = lateralWellFactor σ A v) :
    normalizedQuantFunc u B * (∏ v : Fin N, (1 + A v)) = lateralQuantFunc σ A B := by
  rw [normalizedQuantFunc_def, lateralQuantFunc_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsplit : (∏ v : Fin N, (1 + A v)) =
      (∏ v ∈ wellBoundary S, (1 + A v)) * (∏ v ∈ (wellBoundary S)ᶜ, (1 + A v)) := by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit, ← mul_assoc, mul_assoc (∏ e ∈ S, B e), ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun v _ ↦ hu v]

/-- Multiplicative DDP relation between normalized quantization functions:
$\mathfrak{S}_0^{\mathrm{DDP}}[\mathcal{Z}_N^+] \cdot (P_N(\mathfrak{S}A)/P_N(A)) =
\mathcal{Z}_N^-$ for every $N \ge 1$. -/
theorem ddpSeriesHom_pertZ_plus_mul_ratio {N : ℕ} (hN : 0 < N) :
    ddpSeriesHom N (pertZ .plus) * pertPDDPRatio N = pertZ .minus := by
  have hplus_mul : ddpSeriesHom N (pertZ .plus) * (∏ v : Fin N, (1 + ddpActionA pertA v)) =
      lateralQuantFunc .plus (ddpActionA pertA) MvPowerSeries.X := by
    have hddpZ : ddpSeriesHom N (pertZ .plus) =
        normalizedQuantFunc (fun v ↦ ddpCoeffHom N (pertU .plus v)) MvPowerSeries.X := by
      rw [pertZ_def, normalizedQuantFunc_def, normalizedQuantFunc_def, map_sum]
      exact Finset.sum_congr rfl fun S _ ↦ by
        rw [map_mul, map_prod, map_prod]; simp_rw [ddpSeriesHom_X, ddpSeriesHom_C]
    rw [hddpZ]
    refine normalizedQuantFunc_mul_prod .plus (ddpActionA pertA) _ MvPowerSeries.X fun v ↦ ?_
    have h := congrArg (ddpCoeffHom N) (pertU_mul_one_add .plus v)
    rw [map_mul, map_add, map_one, ddpCoeffHom_pertA] at h
    rw [h, lateralWellFactor_def, lateralWellFactor_def]; split_ifs <;> simp [ddpCoeffHom_pertA]
  have hminus_mul : pertZ .minus * (∏ v : Fin N, (1 + MvPowerSeries.C (pertA v))) =
      lateralQuantFunc .minus (fun v ↦ MvPowerSeries.C (pertA v)) MvPowerSeries.X := by
    rw [pertZ_def]
    refine normalizedQuantFunc_mul_prod .minus (fun v ↦ MvPowerSeries.C (pertA v)) _ _ fun v ↦ ?_
    rw [← map_one MvPowerSeries.C, ← map_add, ← map_mul, pertU_mul_one_add,
      lateralWellFactor_def, lateralWellFactor_def]; split_ifs <;> simp
  have hinv_prod : (∏ v : Fin N, (1 + MvPowerSeries.C (σ := Fin (N - 1)) (pertA v))) *
      (∏ v : Fin N, MvPowerSeries.C ((isUnit_one_add_pertA v).unit⁻¹).val) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ by
      rw [← map_one MvPowerSeries.C, ← map_add, ← map_mul, one_add_pertA_mul_inv, map_one]
  rw [pertPDDPRatio_def, Finset.prod_mul_distrib, ← mul_assoc,
    hplus_mul.trans ((ddp_QPlus_eq_QMinus hN pertA).trans hminus_mul.symm),
    mul_assoc, hinv_prod, mul_one]

/-- **Formal Log-DDP Relation** (`subsec:nonlinearDDP`):
For every $N \ge 1$,
$\log \mathcal{Z}_N^-(A, B) = \mathfrak{S}_0^{\mathrm{DDP}}[\log \mathcal{Z}_N^+(A, B)] +
\log(P_N(\mathfrak{S}A) / P_N(A))$. -/
theorem formalLog_pertZ_minus_eq {N : ℕ} (hN : 0 < N) :
    MvPowerSeries.formalLog (pertZ .minus) =
      ddpSeriesHom N (MvPowerSeries.formalLog (pertZ .plus)) +
        MvPowerSeries.formalLog (pertPDDPRatio N) := by
  rw [← ddpSeriesHom_pertZ_plus_mul_ratio hN,
    MvPowerSeries.formalLog_mul (by rw [constantCoeff_ddpSeriesHom, constantCoeff_pertZ])
      (constantCoeff_pertPDDPRatio N),
    formalLog_ddpSeriesHom (constantCoeff_pertZ .plus)]

private theorem coeff_single_ddpUnitFactor {N : ℕ} {R : Type*} [CommRing R]
    (v : Fin N) (e : Fin (N - 1)) :
    MvPowerSeries.coeff (Finsupp.single e 1) (ddpUnitFactor (R := R) v).val =
      (wellParitySign v : R) *
        ((if v.val = e.val + 1 then 1 else 0) + (if v.val = e.val then 1 else 0)) := by
  open MvPowerSeries in
  have h1 : coeff (Finsupp.single e 1) (1 : MvPowerSeries (Fin (N - 1)) R) = 0 := by
    simp [coeff_one, Finsupp.single_ne_zero.mpr one_ne_zero]
  have hbar : ∀ e' : Fin (N - 1),
      coeff (Finsupp.single e 1) (oneAddBarrierUnit (R := R) e').val =
        if e' = e then 1 else 0 := fun e' ↦ by
    simp [oneAddBarrierUnit_val, h1, coeff_index_single_X, eq_comm]
  have hL_c : constantCoeff (leftBarrierUnit (R := R) v).val = 1 := by
    rw [leftBarrierUnit_def]; split_ifs <;> simp
  have hR_c : constantCoeff (rightBarrierUnit (R := R) v).val = 1 := by
    rw [rightBarrierUnit_def]; split_ifs <;> simp
  have hL : coeff (Finsupp.single e 1) (leftBarrierUnit (R := R) v).val =
      if v.val = e.val + 1 then 1 else 0 := by
    rw [leftBarrierUnit_def]; split_ifs with hpos hv hv
    · rw [hbar]; exact ite_eq_left (Fin.ext (by dsimp; omega))
    · rw [hbar]; exact ite_eq_right fun h ↦ hv (by have := congrArg Fin.val h; dsimp at this; omega)
    · omega
    · exact h1
  have hR : coeff (Finsupp.single e 1) (rightBarrierUnit (R := R) v).val =
      if v.val = e.val then 1 else 0 := by
    rw [rightBarrierUnit_def]; split_ifs with hlt hv hv
    · rw [hbar]; exact ite_eq_left (Fin.ext hv)
    · rw [hbar]; exact ite_eq_right fun h ↦ hv (congrArg Fin.val h)
    · have := e.isLt; omega
    · exact h1
  have hLR_c : constantCoeff (leftBarrierUnit (R := R) v * rightBarrierUnit v).val = 1 := by
    rw [Units.val_mul, map_mul, hL_c, hR_c, one_mul]
  have hLR : coeff (Finsupp.single e 1) (leftBarrierUnit (R := R) v * rightBarrierUnit v).val =
      (if v.val = e.val + 1 then 1 else 0) + (if v.val = e.val then 1 else 0) := by
    rw [Units.val_mul, coeff_single_mul_of_const_one hL_c hR_c, hL, hR]
  rw [ddpUnitFactor_def]
  by_cases hv : Odd (v.val + 1)
  · rw [wellParitySign_of_odd hv, zpow_neg_one, coeff_single_unit_inv hLR_c, hLR]; simp
  · rw [wellParitySign_of_even (Nat.not_odd_iff_even.mp hv), zpow_one, hLR]; simp

/-- **First-Order Log-DDP Shift** (`subsec:nonlinearDDP`):
For every barrier $e$, $[B_e]\log(P_N(\mathfrak{S}A)/P_N(A)) = 1 - u_e^+ - u_{e+1}^+$. -/
theorem coeff_single_formalLog_pertPDDPRatio {N : ℕ} (e : Fin (N - 1)) :
    MvPowerSeries.coeff (Finsupp.single e 1) (MvPowerSeries.formalLog (pertPDDPRatio N)) =
      1 - pertU .plus ⟨e.val, by have := e.isLt; omega⟩ -
        pertU .plus ⟨e.val + 1, by have := e.isLt; omega⟩ := by
  open MvPowerSeries in
  let invA (v : Fin N) : PertCoeffRing N := ((isUnit_one_add_pertA v).unit⁻¹).val
  have hconst_v : ∀ v : Fin N, constantCoeff ((1 + ddpActionA pertA v) * C (invA v)) = 1 :=
    fun v ↦ by
      rw [map_mul, map_add, map_one, constantCoeff_ddpActionA, constantCoeff_C]
      exact one_add_pertA_mul_inv v
  rw [pertPDDPRatio_def, formalLog_prod _ _ (fun v _ ↦ hconst_v v), map_sum]
  have hterm : ∀ v : Fin N,
      coeff (Finsupp.single e 1) (formalLog ((1 + ddpActionA pertA v) * C (invA v))) =
      (wellParitySign v : PertCoeffRing N) * (pertA v * invA v) *
        ((if v.val = e.val + 1 then 1 else 0) + (if v.val = e.val then 1 else 0)) := fun v ↦ by
    rw [coeff_single_formalLog (hconst_v v) e, add_mul, one_mul, map_add,
      coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero), zero_add, ddpActionA_def,
      show C (pertA v) * (ddpUnitFactor v).val * C (invA v) =
        C (pertA v * invA v) * (ddpUnitFactor v).val by rw [map_mul]; ring,
      coeff_C_mul, coeff_single_ddpUnitFactor]; ring
  simp_rw [hterm]
  let v₀ : Fin N := ⟨e.val, by have := e.isLt; omega⟩
  let v₁ : Fin N := ⟨e.val + 1, by have := e.isLt; omega⟩
  rw [← Finset.sum_subset (s₁ := {v₀, v₁}) (Finset.subset_univ _) fun v _ hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [show v.val ≠ e.val from fun h ↦ hv.1 (Fin.ext h),
        show v.val ≠ e.val + 1 from fun h ↦ hv.2 (Fin.ext h)],
    Finset.sum_pair (show v₀ ≠ v₁ from fun h ↦ by
      have := congrArg Fin.val h; dsimp [v₀, v₁] at this; omega)]
  have hA_plus : ∀ v : Fin N, (wellParitySign v : PertCoeffRing N) * (pertA v * invA v) =
      if Odd (v.val + 1) then -pertU .plus v else 1 - pertU .plus v := fun v ↦ by
    by_cases hv : Odd (v.val + 1)
    · rw [wellParitySign_of_odd hv, ite_eq_left hv, pertU_def]
      simp [lateralParityMatch_plus, hv, invA]
    · rw [wellParitySign_of_even (Nat.not_odd_iff_even.mp hv), ite_eq_right hv, pertU_def]
      simp only [lateralParityMatch_plus, hv, ↓reduceIte, Int.cast_one, one_mul]
      linear_combination one_add_pertA_mul_inv v
  rw [show (if v₀.val = e.val + 1 then (1 : PertCoeffRing N) else 0) +
      (if v₀.val = e.val then 1 else 0) = 1 by simp [v₀],
    show (if v₁.val = e.val + 1 then (1 : PertCoeffRing N) else 0) +
      (if v₁.val = e.val then 1 else 0) = 1 by simp [v₁],
    mul_one, mul_one, hA_plus v₀, hA_plus v₁]
  by_cases hodd : Odd (e.val + 1)
  · have hnot : ¬ Odd (e.val + 1 + 1) :=
      Nat.not_odd_iff_even.mpr (by rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩)
    simp only [v₀, v₁, hodd, hnot, ↓reduceIte]; ring
  · have hodd1 : Odd (e.val + 1 + 1) := by
      rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    simp only [v₀, v₁, hodd, hodd1, ↓reduceIte]; ring

/-- The single-barrier log-DDP shift equals $u_e^- u_{e+1}^- - u_e^+ u_{e+1}^+$
(`subsec:nonlinearDDP`). -/
theorem coeff_single_formalLog_pertPDDPRatio_eq_diff {N : ℕ} (e : Fin (N - 1)) :
    MvPowerSeries.coeff (Finsupp.single e 1) (MvPowerSeries.formalLog (pertPDDPRatio N)) =
      pertU .minus ⟨e.val, by have := e.isLt; omega⟩ *
        pertU .minus ⟨e.val + 1, by have := e.isLt; omega⟩ -
      pertU .plus ⟨e.val, by have := e.isLt; omega⟩ *
        pertU .plus ⟨e.val + 1, by have := e.isLt; omega⟩ := by
  let v₀ : Fin N := ⟨e.val, by have := e.isLt; omega⟩
  let v₁ : Fin N := ⟨e.val + 1, by have := e.isLt; omega⟩
  rw [coeff_single_formalLog_pertPDDPRatio e]
  linear_combination -(1 - pertU .plus v₁) * pertU_plus_add_minus v₀ -
    pertU .minus v₀ * pertU_plus_add_minus v₁

/-- Identification of the single-barrier log-DDP shift with $C_{[e]}^- - C_{[e]}^+$
(`subsec:nonlinearDDP`). -/
theorem coeff_single_formalLog_pertPDDPRatio_eq_connectedIntervalCoeff_sub {N : ℕ}
    (e : Fin (N - 1)) :
    MvPowerSeries.coeff (Finsupp.single e 1) (MvPowerSeries.formalLog (pertPDDPRatio N)) =
      connectedIntervalCoeff (pertU .minus) ⟨e, e, le_rfl⟩ -
        connectedIntervalCoeff (pertU .plus) ⟨e, e, le_rfl⟩ := by
  rw [coeff_single_formalLog_pertPDDPRatio_eq_diff e]
  simp [connectedIntervalCoeff_def, intervalInternalFactor_def,
    show (⟨e, e, le_rfl⟩ : BarrierInterval N).internalWells = ∅ by
      ext v; simp [BarrierInterval.mem_internalWells_iff],
    BarrierInterval.leftWell_def, BarrierInterval.rightWell_def]

end FormalLogDDP

/-! ### Part 3: Logarithmic Resolvent, Laplace Representation, and Bromwich Residue (Sec. 3.3) -/

section LogarithmicResolvent

/-- Multiplicative normalization invariance of the logarithmic resolvent:
$-\partial_E \log(MD) = -\partial_E \log D - \partial_E \log M$ (`eq:normalizationResolvent`). -/
theorem neg_logDeriv_mul {M D : ℂ → ℂ} {E : ℂ}
    (hM : DifferentiableAt ℂ M E) (hD : DifferentiableAt ℂ D E)
    (hM0 : M E ≠ 0) (hD0 : D E ≠ 0) :
    -(deriv (fun z ↦ M z * D z) E / (M E * D E)) = -(deriv D E / D E) - deriv M E / M E := by
  rw [deriv_fun_mul hM hD]; field_simp [hM0, hD0]; ring

private theorem exp_neg_mul_exp (ε_n : ℝ) (ε : ℂ) (T : ℝ) :
    Complex.exp (-(T : ℂ) * (ε_n : ℂ)) * Complex.exp ((T : ℂ) * ε) =
      Complex.exp ((ε - (ε_n : ℂ)) * (T : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring

private theorem integrableOn_exp_neg_level (ε_n : ℝ) {ε : ℂ} (hε : ε.re < ε_n) :
    IntegrableOn (fun T : ℝ ↦ Complex.exp (-(T : ℂ) * (ε_n : ℂ)) * Complex.exp ((T : ℂ) * ε))
      (Set.Ioi (0 : ℝ)) := by
  simpa only [exp_neg_mul_exp] using integrableOn_exp_mul_complex_Ioi
    (show (ε - (ε_n : ℂ)).re < 0 by simp only [Complex.sub_re, Complex.ofReal_re]; linarith) 0

/-- Single-level Laplace integral
$\int_0^\infty e^{-T \varepsilon_n} e^{T \varepsilon}\, dT = (\varepsilon_n - \varepsilon)^{-1}$
for $\mathrm{Re}\,\varepsilon < \varepsilon_n$ (`eq:resolventLaplace`). -/
theorem laplace_exp_neg_level (ε_n : ℝ) {ε : ℂ} (hε : ε.re < ε_n) :
    (∫ T in Set.Ioi (0 : ℝ),
        Complex.exp (-(T : ℂ) * (ε_n : ℂ)) * Complex.exp ((T : ℂ) * ε)) = ((ε_n : ℂ) - ε)⁻¹ := by
  have hre : (ε - (ε_n : ℂ)).re < 0 := by simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  have hne : ε - (ε_n : ℂ) ≠ 0 := fun h0 ↦ by
    have : (ε - (ε_n : ℂ)).re = 0 := by rw [h0, Complex.zero_re]
    linarith
  simp_rw [exp_neg_mul_exp]; rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hne, show (ε_n : ℂ) - ε ≠ 0 from fun h ↦ hne (by linear_combination -h)]; ring

/-- Finite-sum Laplace representation of the scaled logarithmic resolvent
(`eq:resolventLaplace`). -/
theorem resolvent_laplace_finite_sum {ι : Type*} (s : Finset ι) (levels : ι → ℝ)
    {ε : ℂ} (hε : ∀ i ∈ s, ε.re < levels i) :
    (∫ T in Set.Ioi (0 : ℝ),
        (∑ i ∈ s, Complex.exp (-(T : ℂ) * (levels i : ℂ))) * Complex.exp ((T : ℂ) * ε)) =
      ∑ i ∈ s, ((levels i : ℂ) - ε)⁻¹ := by
  simp_rw [Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum s
    (fun i hi ↦ integrableOn_exp_neg_level (levels i) (hε i hi))]
  exact Finset.sum_congr rfl fun i hi ↦ laplace_exp_neg_level (levels i) (hε i hi)

/-- Infinite-sum (`tsum`) Laplace representation of the scaled logarithmic resolvent
$\int_0^\infty (\sum_n e^{-T \varepsilon_n}) e^{T \varepsilon}\, dT =
\sum_n (\varepsilon_n - \varepsilon)^{-1}$ (`eq:resolventLaplace`). -/
theorem resolvent_laplace_tsum (levels : ℕ → ℝ) {ε : ℂ}
    (hε : ∀ n, ε.re < levels n) (hs : Summable (fun n ↦ (levels n - ε.re)⁻¹)) :
    (∫ T in Set.Ioi (0 : ℝ),
        (∑' n, Complex.exp (-(T : ℂ) * (levels n : ℂ))) * Complex.exp ((T : ℂ) * ε)) =
      ∑' n, ((levels n : ℂ) - ε)⁻¹ := by
  have hsum_T : ∀ T ∈ Set.Ioi (0 : ℝ),
      Summable (fun n ↦ Complex.exp (-(T : ℂ) * (levels n : ℂ))) := fun T hT ↦
    Summable.of_norm_bounded (hs.mul_left (Real.exp (-T * ε.re) * T⁻¹)) fun n ↦ by
      rw [show ‖Complex.exp (-(T : ℂ) * (levels n : ℂ))‖ =
          Real.exp (-T * ε.re) * Real.exp (-(T * (levels n - ε.re))) by
        rw [Complex.norm_exp, ← Real.exp_add]; simp [Complex.mul_re]; ring, mul_assoc, ← mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [Real.exp_neg]
      exact inv_anti₀ (mul_pos (Set.mem_Ioi.mp hT) (sub_pos.mpr (hε n)))
        (le_trans (by linarith) (Real.add_one_le_exp (T * (levels n - ε.re))))
  have hnorm_int : ∀ n,
      (∫ T in Set.Ioi (0 : ℝ),
          ‖Complex.exp (-(T : ℂ) * (levels n : ℂ)) * Complex.exp ((T : ℂ) * ε)‖) =
        (levels n - ε.re)⁻¹ := fun n ↦ by
    have hlt : ε.re - levels n < 0 := by linarith [hε n]
    rw [show (fun T : ℝ ↦ ‖Complex.exp (-(T : ℂ) * (levels n : ℂ)) * Complex.exp ((T : ℂ) * ε)‖) =
        fun T : ℝ ↦ Real.exp ((ε.re - levels n) * T) from funext fun T ↦ by
          rw [exp_neg_mul_exp, Complex.norm_exp]; simp [Complex.mul_re],
      integral_exp_mul_Ioi hlt 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [ne_of_lt hlt, show levels n - ε.re ≠ 0 by linarith [hε n]]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun T hT ↦
      ((hsum_T T hT).tsum_mul_right _).symm,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun n ↦ integrableOn_exp_neg_level (levels n) (hε n)) (by simpa only [hnorm_int] using hs)]
  exact tsum_congr fun n ↦ laplace_exp_neg_level (levels n) (hε n)

/-- **Bromwich Simple-Zero Residue** (`eq:Bromwich`):
At a simple zero $\varepsilon_0$ of an analytic quantization function $D$, the integrand
$e^{-T \varepsilon} \partial_\varepsilon \log D(\varepsilon)$ has residue $e^{-T \varepsilon_0}$. -/
theorem bromwich_simpleZero_residue {D : ℂ → ℂ} {ε₀ T : ℂ}
    (hD : AnalyticAt ℂ D ε₀) (hzero : D ε₀ = 0) (hderiv : deriv D ε₀ ≠ 0) :
    TauCeti.Contour.residue (fun ε ↦ Complex.exp (-T * ε) * (deriv D ε / D ε)) ε₀ =
      Complex.exp (-T * ε₀) := by
  have hD_deriv : AnalyticAt ℂ (deriv D) ε₀ := hD.deriv
  obtain ⟨p, hp⟩ := hD
  have hdslope : AnalyticAt ℂ (dslope D ε₀) ε₀ := ⟨_, hp.dslope_fslope⟩
  have hg : AnalyticAt ℂ (fun ε ↦ Complex.exp (-T * ε) * deriv D ε / dslope D ε₀ ε) ε₀ :=
    ((analyticAt_const.mul analyticAt_id).cexp.mul hD_deriv).div hdslope (by rwa [dslope_same])
  have hg_val : Complex.exp (-T * ε₀) * deriv D ε₀ / dslope D ε₀ ε₀ = Complex.exp (-T * ε₀) := by
    rw [dslope_same]; exact mul_div_cancel_right₀ (Complex.exp (-T * ε₀)) hderiv
  have hfg : (fun ε ↦ Complex.exp (-T * ε) * (deriv D ε / D ε)) =ᶠ[𝓝[≠] ε₀]
      fun ε ↦ (ε - ε₀) ^ (-1 : ℤ) • (Complex.exp (-T * ε) * deriv D ε / dslope D ε₀ ε) :=
    Filter.Eventually.of_forall fun ε ↦ by
      have hD_eq : D ε = (ε - ε₀) * dslope D ε₀ ε := by
        have h := sub_smul_dslope D ε₀ ε; rw [hzero, sub_zero, smul_eq_mul] at h; exact h.symm
      simp only [zpow_neg_one, smul_eq_mul, hD_eq, div_eq_mul_inv, mul_inv]; ring
  rw [TauCeti.Contour.residue_eq_of_order_lt_zero (by decide : (-1 : ℤ) < 0) hg
    (by rw [hg_val]; exact Complex.exp_ne_zero _) hfg]
  simp [mul_div_cancel_right₀ _ hderiv]

end LogarithmicResolvent

end Papers.arxiv_2610_20006
