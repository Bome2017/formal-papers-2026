module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prashant M. Gade and Sachin Bhalekar, "Pantograph Difference Equations: Stability, Multistability,
and Chaos", arXiv:2610.21635, https://arxiv.org/abs/2610.21635. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Pantograph Difference Equations: Delay Functions, Orbits, Equilibria, and Stability

Foundational definitions and API lemmas for discrete-time causal and pantograph delay functions,
delay difference equation orbits, equilibria, and Lyapunov/asymptotic stability predicates.

## Main declarations

- **Causal and pantograph delay functions**:
  - `Dynamics.Pantograph.IsCausalDelay` (`isCausalDelay_def`, `isCausalDelay_iff`,
    `IsCausalDelay.apply_le`, `IsCausalDelay.apply_zero`): causal delay predicate $h(n) \le n$.
  - `Dynamics.Pantograph.propDelay` (`propDelay_def`, `propDelay_apply`, `propDelay_zero`,
    `isCausalDelay_propDelay`, `monotone_propDelay`, `tendsto_propDelay_atTop`): proportional delay
    $n \mapsto \lfloor a n \rfloor$.
  - `Dynamics.Pantograph.natDivDelay` (`natDivDelay_def`, `natDivDelay_apply`, `natDivDelay_zero`,
    `isCausalDelay_natDivDelay`, `monotone_natDivDelay`, `tendsto_natDivDelay_atTop`,
    `propDelay_inv_natCast_eq`): integer-quotient delay $n \mapsto \lfloor n / m \rfloor$.
  - `Dynamics.Pantograph.sublinearPropDelay` (`sublinearPropDelay_def`,
    `sublinearPropDelay_apply`, `sublinearPropDelay_zero`, `sublinearPropDelay_zero_of_pos`,
    `sublinearPropDelay_zero_of_lt_one`, `isCausalDelay_sublinearPropDelay`,
    `monotone_sublinearPropDelay`, `tendsto_sublinearPropDelay_atTop`): sublinear proportional
    delay $n \mapsto \lfloor a n^\alpha \rfloor$.
  - `Dynamics.Pantograph.sqrtDivDelay` (`sqrtDivDelay_def`, `sqrtDivDelay_apply`,
    `sqrtDivDelay_zero`, `isCausalDelay_sqrtDivDelay`, `monotone_sqrtDivDelay`,
    `tendsto_sqrtDivDelay_atTop`, `sublinearPropDelay_inv_natCast_half_eq`): square-root quotient
    delay $n \mapsto \lfloor \sqrt{n} / c \rfloor$.
- **Delay recurrence orbits**:
  - `Dynamics.Pantograph.nonhomogFirstOrderSeq`: nonhomogeneous first-order recurrence
    $x_{n+1} = \lambda x_n + g(n)$.
  - `Dynamics.Pantograph.delayMapSeq`: general causal delay map
    $x_{n+1} = F(x_n) + G(x_{\min(h(n), n)})$.
  - `Dynamics.Pantograph.linearDelaySeq`: linear delay difference equation
    $x_{n+1} = \lambda x_n + \delta x_{\min(h(n), n)}$, homogeneity in $x_0$, and constant orbits
    when $\lambda + \delta = 1$.
  - `Dynamics.Pantograph.coupledDelaySeq`: coupled nonlinear delayed map
    $x_{n+1} = (1 - \varepsilon) f(x_n) + \varepsilon f(x_{\min(h(n), n)})$, undelayed
    ($\varepsilon = 0$) and homogeneous ($\varepsilon = 1$) specializations, and linear
    specialization.
- **Equilibria and stability predicates**:
  - `Dynamics.Pantograph.IsSeqEquilibrium`: constant-orbit equilibria and equilibrium
    characterizations for `linearDelaySeq` and `coupledDelaySeq`.
  - `Dynamics.Pantograph.IsLyapunovStable`, `Dynamics.Pantograph.IsLocallyAttractive`,
    `Dynamics.Pantograph.IsGloballyAttractive`, `Dynamics.Pantograph.IsAsymptoticallyStable`,
    `Dynamics.Pantograph.IsGloballyAsymptoticallyStable`, `Dynamics.Pantograph.IsUnstable`,
    `Dynamics.Pantograph.isUnstable_linearDelaySeq_zero_of_not_bddAbove`: discrete stability and
    instability notions for initial-value-indexed orbits.

## Source correspondence

- `NewPantographRevised2.tex` (`arXiv:2610.21635`):
  - Section 1 (lines 76–81) and Section 2: general delayed maps
    $x_{i+1} = F(x_i) + G(x_{h(i)})$, causal delays $h(n) \le n$, proportional and sublinear
    proportional delays $\lfloor a n \rfloor$ and $\lfloor a n^\alpha \rfloor$, and linear
    recurrence `linearDelaySeq`.
  - Section 2.1 (lines 97–106): nonhomogeneous first-order recurrence `nonhomogFirstOrderSeq`.
  - Section 2.2.1 (line 125): equilibrium characterization for `linearDelaySeq` and stability /
    instability definitions.
  - Section 2.3: coupled nonlinear delayed map `coupledDelaySeq`.
  - Section 3 (`\label{sec3}`, lines 529–569, 610–615): `natDivDelay`, `sqrtDivDelay`,
    undelayed ($\varepsilon = 0$) and homogeneous ($\varepsilon = 1$) specializations, and
    linearization `coupledDelaySeq_mul_eq_linearDelaySeq`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Dynamics.Pantograph

/-! ### 1. Causal and Pantograph Delay Functions -/

section DelayFunctions

/-- A discrete delay function `h : ℕ → ℕ` is **causal** if `h n ≤ n` for every `n : ℕ`. -/
def IsCausalDelay (h : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, h n ≤ n

/-- Definitional equality for `IsCausalDelay`. -/
theorem isCausalDelay_def (h : ℕ → ℕ) :
    IsCausalDelay h = (∀ n : ℕ, h n ≤ n) := by
  rfl

/-- Equivalence characterizing `IsCausalDelay`. -/
@[simp, grind =]
theorem isCausalDelay_iff {h : ℕ → ℕ} :
    IsCausalDelay h ↔ ∀ n : ℕ, h n ≤ n := by
  rfl

/-- A causal delay satisfies `h n ≤ n` at every index `n`. -/
theorem IsCausalDelay.apply_le {h : ℕ → ℕ} (hh : IsCausalDelay h) (n : ℕ) :
    h n ≤ n :=
  hh n

/-- Every causal delay maps `0` to `0`. -/
theorem IsCausalDelay.apply_zero {h : ℕ → ℕ} (hh : IsCausalDelay h) :
    h 0 = 0 :=
  Nat.eq_zero_of_le_zero (hh 0)

/-- The proportional delay function `n ↦ ⌊a * n⌋₊`. -/
noncomputable def propDelay (a : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (a * (n : ℝ))

/-- Definitional equality for `propDelay`. -/
theorem propDelay_def (a : ℝ) :
    propDelay a = fun n : ℕ ↦ Nat.floor (a * (n : ℝ)) := by
  rfl

/-- Evaluation formula for `propDelay`. -/
@[simp, grind =]
theorem propDelay_apply (a : ℝ) (n : ℕ) :
    propDelay a n = Nat.floor (a * (n : ℝ)) := by
  rfl

/-- The proportional delay vanishes at `0`. -/
theorem propDelay_zero (a : ℝ) :
    propDelay a 0 = 0 := by
  simp

/-- For `0 ≤ a ≤ 1`, the proportional delay `propDelay a` is causal. -/
theorem isCausalDelay_propDelay {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsCausalDelay (propDelay a) := by
  intro n
  rw [propDelay_apply]
  have hnonneg : 0 ≤ a * (n : ℝ) := mul_nonneg ha0 (Nat.cast_nonneg n)
  have hle : a * (n : ℝ) ≤ (n : ℝ) := by
    calc
      a * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg n)
      _ = (n : ℝ) := one_mul _
  exact Nat.cast_le.mp ((Nat.floor_le hnonneg).trans hle)

/-- For `0 ≤ a`, the proportional delay `propDelay a` is monotone non-decreasing. -/
theorem monotone_propDelay {a : ℝ} (ha : 0 ≤ a) :
    Monotone (propDelay a) := by
  intro m n hmn
  rw [propDelay_apply, propDelay_apply]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) ha)

/-- For `0 < a`, the proportional delay `propDelay a` tends to `atTop` along `atTop`. -/
theorem tendsto_propDelay_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (propDelay a) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge ((b : ℝ) / a)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [propDelay_apply]
  refine Nat.le_floor ?_
  have hbn : (b : ℝ) / a ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  exact (div_le_iff₀' ha).mp hbn

/-- The integer-quotient delay function `n ↦ n / m`. -/
def natDivDelay (m n : ℕ) : ℕ :=
  n / m

/-- Definitional equality for `natDivDelay`. -/
theorem natDivDelay_def (m : ℕ) :
    natDivDelay m = fun n : ℕ ↦ n / m := by
  rfl

/-- Evaluation formula for `natDivDelay`. -/
@[simp, grind =]
theorem natDivDelay_apply (m n : ℕ) :
    natDivDelay m n = n / m := by
  rfl

/-- The integer-quotient delay vanishes at `0`. -/
theorem natDivDelay_zero (m : ℕ) :
    natDivDelay m 0 = 0 := by
  simp

/-- For every `m : ℕ`, `natDivDelay m` is a causal delay. -/
theorem isCausalDelay_natDivDelay (m : ℕ) :
    IsCausalDelay (natDivDelay m) :=
  fun n ↦ Nat.div_le_self n m

/-- For every `m : ℕ`, `natDivDelay m` is monotone non-decreasing. -/
theorem monotone_natDivDelay (m : ℕ) :
    Monotone (natDivDelay m) :=
  fun _ _ hmn ↦ Nat.div_le_div_right hmn

/-- For `0 < m`, `natDivDelay m` tends to `atTop` along `atTop`. -/
theorem tendsto_natDivDelay_atTop {m : ℕ} (hm : 0 < m) :
    Tendsto (natDivDelay m) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * m, fun n hn ↦ ?_⟩
  rw [natDivDelay_apply]
  exact (Nat.le_div_iff_mul_le hm).mpr hn

/-- For `1 ≤ m`, the proportional delay with ratio `1 / m` agrees with `natDivDelay m`. -/
theorem propDelay_inv_natCast_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    propDelay (1 / (m : ℝ)) n = natDivDelay m n := by
  rw [propDelay_apply, natDivDelay_apply, one_div, inv_mul_eq_div]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnonneg : 0 ≤ (n : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg n) hm_pos.le
  rw [Nat.floor_eq_iff hnonneg]
  constructor
  · rw [le_div_iff₀ hm_pos]
    exact_mod_cast Nat.div_mul_le_self n m
  · rw [div_lt_iff₀ hm_pos]
    have hlt : n < (n / m + 1) * m := by
      have hdiv := Nat.div_add_mod n m
      have hmod : n % m < m := Nat.mod_lt n hm
      nlinarith
    exact_mod_cast hlt

/-- The sublinear proportional delay function `n ↦ ⌊a * n ^ α⌋₊`. -/
noncomputable def sublinearPropDelay (a α : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (a * (n : ℝ) ^ α)

/-- Definitional equality for `sublinearPropDelay`. -/
theorem sublinearPropDelay_def (a α : ℝ) :
    sublinearPropDelay a α = fun n : ℕ ↦ Nat.floor (a * (n : ℝ) ^ α) := by
  rfl

/-- Evaluation formula for `sublinearPropDelay`. -/
@[simp, grind =]
theorem sublinearPropDelay_apply (a α : ℝ) (n : ℕ) :
    sublinearPropDelay a α n = Nat.floor (a * (n : ℝ) ^ α) := by
  rfl

/-- For `0 < α`, the sublinear proportional delay vanishes at `0`. -/
theorem sublinearPropDelay_zero_of_pos (a : ℝ) {α : ℝ} (hα : 0 < α) :
    sublinearPropDelay a α 0 = 0 := by
  simp [Real.zero_rpow hα.ne']

/-- For `0 ≤ a < 1`, the sublinear proportional delay vanishes at `0` for every exponent `α`. -/
theorem sublinearPropDelay_zero_of_lt_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (α : ℝ) :
    sublinearPropDelay a α 0 = 0 := by
  rw [sublinearPropDelay_apply, Nat.cast_zero, Nat.floor_eq_zero]
  calc
    a * (0 : ℝ) ^ α ≤ a * 1 := mul_le_mul_of_nonneg_left (Real.zero_rpow_le_one α) ha0
    _ = a := mul_one a
    _ < 1 := ha1

/-- The sublinear proportional delay vanishes at `0` when either `0 < α` or `0 ≤ a < 1`. -/
theorem sublinearPropDelay_zero {a α : ℝ} (h : 0 < α ∨ (0 ≤ a ∧ a < 1)) :
    sublinearPropDelay a α 0 = 0 := by
  rcases h with hα | ⟨ha0, ha1⟩
  · exact sublinearPropDelay_zero_of_pos a hα
  · exact sublinearPropDelay_zero_of_lt_one ha0 ha1 α

/-- For `0 ≤ a ≤ 1` and `0 < α ≤ 1`, `sublinearPropDelay a α` is a causal delay. -/
theorem isCausalDelay_sublinearPropDelay {a α : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsCausalDelay (sublinearPropDelay a α) := by
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [sublinearPropDelay_zero_of_pos a hα0]
  · rw [sublinearPropDelay_apply]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    have hrpow : (n : ℝ) ^ α ≤ (n : ℝ) := by
      calc
        (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hα1
        _ = (n : ℝ) := Real.rpow_one _
    have hnonneg : 0 ≤ a * (n : ℝ) ^ α :=
      mul_nonneg ha0 (Real.rpow_nonneg (Nat.cast_nonneg n) α)
    have hle : a * (n : ℝ) ^ α ≤ (n : ℝ) := by
      calc
        a * (n : ℝ) ^ α ≤ 1 * (n : ℝ) :=
          mul_le_mul ha1 hrpow (Real.rpow_nonneg (Nat.cast_nonneg n) α) zero_le_one
        _ = (n : ℝ) := one_mul _
    exact Nat.cast_le.mp ((Nat.floor_le hnonneg).trans hle)

/-- For `0 ≤ a` and `0 ≤ α`, `sublinearPropDelay a α` is monotone non-decreasing. -/
theorem monotone_sublinearPropDelay {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α) :
    Monotone (sublinearPropDelay a α) := by
  intro m n hmn
  rw [sublinearPropDelay_apply, sublinearPropDelay_apply]
  refine Nat.floor_mono ?_
  refine mul_le_mul_of_nonneg_left ?_ ha
  exact Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) hα

/-- For `0 < a` and `0 < α`, `sublinearPropDelay a α` tends to `atTop` along `atTop`. -/
theorem tendsto_sublinearPropDelay_atTop {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    Tendsto (sublinearPropDelay a α) atTop atTop := by
  have hreal : Tendsto (fun n : ℕ ↦ a * (n : ℝ) ^ α) atTop atTop :=
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hreal (b : ℝ)
  exact ⟨N, fun n hn ↦ by simpa [sublinearPropDelay_apply] using Nat.le_floor (hN n hn)⟩

/-- The square-root quotient delay function `n ↦ Nat.sqrt n / c`. -/
def sqrtDivDelay (c n : ℕ) : ℕ :=
  Nat.sqrt n / c

/-- Definitional equality for `sqrtDivDelay`. -/
theorem sqrtDivDelay_def (c : ℕ) :
    sqrtDivDelay c = fun n : ℕ ↦ Nat.sqrt n / c := by
  rfl

/-- Evaluation formula for `sqrtDivDelay`. -/
@[simp, grind =]
theorem sqrtDivDelay_apply (c n : ℕ) :
    sqrtDivDelay c n = Nat.sqrt n / c := by
  rfl

/-- The square-root quotient delay vanishes at `0`. -/
theorem sqrtDivDelay_zero (c : ℕ) :
    sqrtDivDelay c 0 = 0 := by
  simp

/-- For every `c : ℕ`, `sqrtDivDelay c` is a causal delay. -/
theorem isCausalDelay_sqrtDivDelay (c : ℕ) :
    IsCausalDelay (sqrtDivDelay c) := by
  intro n
  rw [sqrtDivDelay_apply]
  exact (Nat.div_le_self (Nat.sqrt n) c).trans (Nat.sqrt_le_self n)

/-- For every `c : ℕ`, `sqrtDivDelay c` is monotone non-decreasing. -/
theorem monotone_sqrtDivDelay (c : ℕ) :
    Monotone (sqrtDivDelay c) := by
  intro m n hmn
  rw [sqrtDivDelay_apply, sqrtDivDelay_apply]
  exact Nat.div_le_div_right (Nat.sqrt_le_sqrt hmn)

/-- For `0 < c`, `sqrtDivDelay c` tends to `atTop` along `atTop`. -/
theorem tendsto_sqrtDivDelay_atTop {c : ℕ} (hc : 0 < c) :
    Tendsto (sqrtDivDelay c) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(b * c) * (b * c), fun n hn ↦ ?_⟩
  rw [sqrtDivDelay_apply]
  exact (Nat.le_div_iff_mul_le hc).mpr (Nat.le_sqrt.mpr hn)

/-- For `1 ≤ c`, `sublinearPropDelay (1 / c) (1 / 2)` agrees with `sqrtDivDelay c`. -/
theorem sublinearPropDelay_inv_natCast_half_eq {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    sublinearPropDelay (1 / (c : ℝ)) (1 / 2) n = sqrtDivDelay c n := by
  rw [sublinearPropDelay_apply, sqrtDivDelay_apply, ← Real.sqrt_eq_rpow, one_div, inv_mul_eq_div]
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hnonneg : 0 ≤ Real.sqrt (n : ℝ) / (c : ℝ) :=
    div_nonneg (Real.sqrt_nonneg _) hc_pos.le
  rw [Nat.floor_eq_iff hnonneg]
  set s := Nat.sqrt n
  set q := s / c
  have hs_le : (s : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg s) (Nat.cast_nonneg n)]
    have hsq : s * s ≤ n := Nat.sqrt_le n
    have hsq_r : (s : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsq
    simpa [sq] using hsq_r
  have hlt_s : Real.sqrt (n : ℝ) < ((s + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_lt' (Nat.cast_pos.mpr (Nat.succ_pos s))]
    have hlt_n : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
    have hlt_r : (n : ℝ) < ((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hlt_n
    simpa [sq] using hlt_r
  constructor
  · rw [le_div_iff₀ hc_pos]
    have hq : (q * c : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self s c
    exact hq.trans hs_le
  · rw [div_lt_iff₀ hc_pos]
    have hs1_le : s + 1 ≤ (q + 1) * c := by
      have hdiv : c * q + s % c = s := Nat.div_add_mod s c
      have hmod : s % c < c := Nat.mod_lt s hc
      nlinarith
    have hs1_real : ((s + 1 : ℕ) : ℝ) ≤ ((q : ℝ) + 1) * (c : ℝ) := by
      exact_mod_cast hs1_le
    exact hlt_s.trans_le hs1_real

end DelayFunctions

/-! ### 2. Delay Recurrence Orbits -/

section DelayRecurrenceOrbits

/-- Solution of the nonhomogeneous first-order recurrence `x_{n+1} = lam * x_n + g n` starting at
`x_0 = x0`. -/
def nonhomogFirstOrderSeq (lam : ℝ) (g : ℕ → ℝ) (x0 : ℝ) (n : ℕ) : ℝ :=
  Nat.rec x0 (fun k prev ↦ lam * prev + g k) n

/-- Definitional equality for `nonhomogFirstOrderSeq`. -/
theorem nonhomogFirstOrderSeq_def (lam : ℝ) (g : ℕ → ℝ) (x0 : ℝ) :
    nonhomogFirstOrderSeq lam g x0 = fun n : ℕ ↦ Nat.rec x0 (fun k prev ↦ lam * prev + g k) n := by
  rfl

/-- Initial value of `nonhomogFirstOrderSeq` at `0`. -/
@[simp]
theorem nonhomogFirstOrderSeq_zero (lam : ℝ) (g : ℕ → ℝ) (x0 : ℝ) :
    nonhomogFirstOrderSeq lam g x0 0 = x0 := by
  rfl

/-- One-step recurrence for `nonhomogFirstOrderSeq`. -/
@[simp, grind =]
theorem nonhomogFirstOrderSeq_succ (lam : ℝ) (g : ℕ → ℝ) (x0 : ℝ) (n : ℕ) :
    nonhomogFirstOrderSeq lam g x0 (n + 1) = lam * nonhomogFirstOrderSeq lam g x0 n + g n := by
  rfl

/-- Orbit of the general delayed map `x_{n+1} = F(x_n) + G(x_{min(h n, n)})` starting from `x0`.
The index truncation `min (h n) n` ensures well-founded recursion for arbitrary `h : ℕ → ℕ` and
reduces to `h n` whenever `IsCausalDelay h`. -/
def delayMapSeq (F G : ℝ → ℝ) (h : ℕ → ℕ) (x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | n + 1 =>
    F (delayMapSeq F G h x0 n) + G (delayMapSeq F G h x0 (min (h n) n))
decreasing_by
  · exact Nat.lt_succ_self n
  · exact Nat.lt_succ_of_le (min_le_right _ _)

/-- Initial value of `delayMapSeq` at `0`. -/
@[simp]
theorem delayMapSeq_zero (F G : ℝ → ℝ) (h : ℕ → ℕ) (x0 : ℝ) :
    delayMapSeq F G h x0 0 = x0 := by
  rw [delayMapSeq]

/-- Raw one-step recurrence for `delayMapSeq` with explicit delay clamping `min (h n) n`. -/
theorem delayMapSeq_succ_raw (F G : ℝ → ℝ) (h : ℕ → ℕ) (x0 : ℝ) (n : ℕ) :
    delayMapSeq F G h x0 (n + 1) =
      F (delayMapSeq F G h x0 n) + G (delayMapSeq F G h x0 (min (h n) n)) := by
  rw [delayMapSeq]

/-- One-step recurrence for `delayMapSeq` under a causal delay `h`. -/
@[grind =]
theorem delayMapSeq_succ {F G : ℝ → ℝ} {h : ℕ → ℕ} (hh : IsCausalDelay h) (x0 : ℝ) (n : ℕ) :
    delayMapSeq F G h x0 (n + 1) =
      F (delayMapSeq F G h x0 n) + G (delayMapSeq F G h x0 (h n)) := by
  rw [delayMapSeq_succ_raw, min_eq_left (hh n)]

/-- Orbit of the linear delay difference equation `x_{n+1} = lam * x_n + delta * x_{min(h n, n)}`
starting from `x0`. -/
def linearDelaySeq (lam delta : ℝ) (h : ℕ → ℕ) (x0 : ℝ) : ℕ → ℝ :=
  delayMapSeq (fun x ↦ lam * x) (fun x ↦ delta * x) h x0

/-- Initial value of `linearDelaySeq` at `0`. -/
@[simp]
theorem linearDelaySeq_zero (lam delta : ℝ) (h : ℕ → ℕ) (x0 : ℝ) :
    linearDelaySeq lam delta h x0 0 = x0 :=
  delayMapSeq_zero _ _ h x0

/-- Raw one-step recurrence for `linearDelaySeq` with explicit delay clamping `min (h n) n`. -/
theorem linearDelaySeq_succ_raw (lam delta : ℝ) (h : ℕ → ℕ) (x0 : ℝ) (n : ℕ) :
    linearDelaySeq lam delta h x0 (n + 1) =
      lam * linearDelaySeq lam delta h x0 n +
        delta * linearDelaySeq lam delta h x0 (min (h n) n) :=
  delayMapSeq_succ_raw _ _ h x0 n

/-- One-step recurrence for `linearDelaySeq` under a causal delay `h`. -/
@[grind =]
theorem linearDelaySeq_succ {lam delta : ℝ} {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (x0 : ℝ) (n : ℕ) :
    linearDelaySeq lam delta h x0 (n + 1) =
      lam * linearDelaySeq lam delta h x0 n + delta * linearDelaySeq lam delta h x0 (h n) :=
  delayMapSeq_succ hh x0 n

/-- Identification of `linearDelaySeq` as a specialization of `delayMapSeq`. -/
theorem linearDelaySeq_eq_delayMapSeq (lam delta : ℝ) (h : ℕ → ℕ) (x0 : ℝ) :
    linearDelaySeq lam delta h x0 =
      delayMapSeq (fun x ↦ lam * x) (fun x ↦ delta * x) h x0 := by
  rfl

/-- Under a causal delay `h`, `linearDelaySeq` satisfies the nonhomogeneous first-order recurrence
with forcing `k ↦ delta * linearDelaySeq lam delta h x0 (h k)`. -/
theorem linearDelaySeq_eq_nonhomogFirstOrderSeq (lam delta : ℝ) {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (x0 : ℝ) (n : ℕ) :
    linearDelaySeq lam delta h x0 n =
      nonhomogFirstOrderSeq lam (fun k ↦ delta * linearDelaySeq lam delta h x0 (h k)) x0 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [linearDelaySeq_succ hh, nonhomogFirstOrderSeq_succ, ih]

/-- Linearity of `linearDelaySeq` with respect to scaling the initial value `x0`. -/
theorem linearDelaySeq_smul (lam delta : ℝ) (h : ℕ → ℕ) (c x0 : ℝ) (n : ℕ) :
    linearDelaySeq lam delta h (c * x0) n = c * linearDelaySeq lam delta h x0 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [linearDelaySeq_succ_raw, linearDelaySeq_succ_raw]
      have hk : linearDelaySeq lam delta h (c * x0) k =
          c * linearDelaySeq lam delta h x0 k := ih k (Nat.lt_succ_self k)
      have hm : linearDelaySeq lam delta h (c * x0) (min (h k) k) =
          c * linearDelaySeq lam delta h x0 (min (h k) k) :=
        ih (min (h k) k) (Nat.lt_succ_of_le (min_le_right _ _))
      rw [hk, hm]
      ring

/-- The zero initial value yields the identically zero orbit of `linearDelaySeq`. -/
theorem linearDelaySeq_zero_init (lam delta : ℝ) (h : ℕ → ℕ) (n : ℕ) :
    linearDelaySeq lam delta h 0 n = 0 := by
  simpa using linearDelaySeq_smul lam delta h 0 1 n

private lemma linearDelaySeq_eq_const_of_add_eq_one_raw {lam delta : ℝ} (hsum : lam + delta = 1)
    (h : ℕ → ℕ) (x0 : ℝ) (n : ℕ) :
    linearDelaySeq lam delta h x0 n = x0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [linearDelaySeq_succ_raw, ih k (Nat.lt_succ_self k),
        ih (min (h k) k) (Nat.lt_succ_of_le (min_le_right _ _))]
      calc
        lam * x0 + delta * x0 = (lam + delta) * x0 := by ring
        _ = 1 * x0 := by rw [hsum]
        _ = x0 := one_mul x0

/-- When `lam + delta = 1` and `h` is causal, every orbit of `linearDelaySeq` is constant. -/
theorem linearDelaySeq_eq_const_of_add_eq_one {lam delta : ℝ} (hsum : lam + delta = 1)
    {h : ℕ → ℕ} (hh : IsCausalDelay h) (x0 : ℝ) (n : ℕ) :
    linearDelaySeq lam delta h x0 n = x0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [linearDelaySeq_succ hh, ih k (Nat.lt_succ_self k),
        ih (h k) (Nat.lt_succ_of_le (hh k))]
      calc
        lam * x0 + delta * x0 = (lam + delta) * x0 := by ring
        _ = 1 * x0 := by rw [hsum]
        _ = x0 := one_mul x0

/-- Orbit of the coupled nonlinear delayed map
`x_{n+1} = (1 - ε) * f(x_n) + ε * f(x_{min(h n, n)})` starting from `x0`. -/
def coupledDelaySeq (f : ℝ → ℝ) (ε : ℝ) (h : ℕ → ℕ) (x0 : ℝ) : ℕ → ℝ :=
  delayMapSeq (fun x ↦ (1 - ε) * f x) (fun x ↦ ε * f x) h x0

/-- Initial value of `coupledDelaySeq` at `0`. -/
@[simp]
theorem coupledDelaySeq_zero (f : ℝ → ℝ) (ε : ℝ) (h : ℕ → ℕ) (x0 : ℝ) :
    coupledDelaySeq f ε h x0 0 = x0 :=
  delayMapSeq_zero _ _ h x0

/-- Raw one-step recurrence for `coupledDelaySeq` with explicit delay clamping `min (h n) n`. -/
theorem coupledDelaySeq_succ_raw (f : ℝ → ℝ) (ε : ℝ) (h : ℕ → ℕ) (x0 : ℝ) (n : ℕ) :
    coupledDelaySeq f ε h x0 (n + 1) =
      (1 - ε) * f (coupledDelaySeq f ε h x0 n) +
        ε * f (coupledDelaySeq f ε h x0 (min (h n) n)) :=
  delayMapSeq_succ_raw _ _ h x0 n

/-- One-step recurrence for `coupledDelaySeq` under a causal delay `h`. -/
@[grind =]
theorem coupledDelaySeq_succ {f : ℝ → ℝ} {ε : ℝ} {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (x0 : ℝ) (n : ℕ) :
    coupledDelaySeq f ε h x0 (n + 1) =
      (1 - ε) * f (coupledDelaySeq f ε h x0 n) + ε * f (coupledDelaySeq f ε h x0 (h n)) :=
  delayMapSeq_succ hh x0 n

/-- Identification of `coupledDelaySeq` as a specialization of `delayMapSeq`. -/
theorem coupledDelaySeq_eq_delayMapSeq (f : ℝ → ℝ) (ε : ℝ) (h : ℕ → ℕ) (x0 : ℝ) :
    coupledDelaySeq f ε h x0 =
      delayMapSeq (fun x ↦ (1 - ε) * f x) (fun x ↦ ε * f x) h x0 := by
  rfl

/-- At `ε = 0`, `coupledDelaySeq` recovers the undelayed iterates `f^[n] x0`. -/
theorem coupledDelaySeq_zero_eq_iterate (f : ℝ → ℝ) (h : ℕ → ℕ) (x0 : ℝ) (n : ℕ) :
    coupledDelaySeq f 0 h x0 n = f^[n] x0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [coupledDelaySeq_succ_raw, sub_zero, one_mul, zero_mul, add_zero, ih,
      Function.iterate_succ_apply']

/-- At `ε = 1` under a causal delay `h`, `coupledDelaySeq` satisfies the homogeneous recurrence
`x_{n+1} = f(x_{h n})`. -/
theorem coupledDelaySeq_one_succ {f : ℝ → ℝ} {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (x0 : ℝ) (n : ℕ) :
    coupledDelaySeq f 1 h x0 (n + 1) = f (coupledDelaySeq f 1 h x0 (h n)) := by
  rw [coupledDelaySeq_succ hh, sub_self, zero_mul, zero_add, one_mul]

/-- For the linear map `x ↦ b * x`, `coupledDelaySeq` agrees with `linearDelaySeq` with
coefficients `(1 - ε) * b` and `ε * b`. -/
theorem coupledDelaySeq_mul_eq_linearDelaySeq (b ε : ℝ) (h : ℕ → ℕ) (x0 : ℝ) (n : ℕ) :
    coupledDelaySeq (fun x ↦ b * x) ε h x0 n =
      linearDelaySeq ((1 - ε) * b) (ε * b) h x0 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [coupledDelaySeq_succ_raw, linearDelaySeq_succ_raw,
        ih k (Nat.lt_succ_self k), ih (min (h k) k) (Nat.lt_succ_of_le (min_le_right _ _))]
      ring

end DelayRecurrenceOrbits

/-! ### 3. Equilibria and Stability Predicates -/

section StabilityPredicates

/-- A point `xstar : ℝ` is an **equilibrium** of an initial-value-indexed orbit family
`orbit : ℝ → ℕ → ℝ` if the orbit starting at `xstar` remains equal to `xstar` for all `n`. -/
def IsSeqEquilibrium (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) : Prop :=
  ∀ n : ℕ, orbit xstar n = xstar

/-- Definitional equality for `IsSeqEquilibrium`. -/
theorem isSeqEquilibrium_def (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) :
    IsSeqEquilibrium orbit xstar = (∀ n : ℕ, orbit xstar n = xstar) := by
  rfl

/-- Equivalence characterizing `IsSeqEquilibrium`. -/
@[simp, grind =]
theorem isSeqEquilibrium_iff {orbit : ℝ → ℕ → ℝ} {xstar : ℝ} :
    IsSeqEquilibrium orbit xstar ↔ ∀ n : ℕ, orbit xstar n = xstar := by
  rfl

/-- Zero is always an equilibrium of `linearDelaySeq`. -/
theorem isSeqEquilibrium_linearDelaySeq_zero (lam delta : ℝ) (h : ℕ → ℕ) :
    IsSeqEquilibrium (linearDelaySeq lam delta h) 0 :=
  fun n ↦ linearDelaySeq_zero_init lam delta h n

/-- Under a causal delay `h`, `xstar` is an equilibrium of `linearDelaySeq lam delta h` if and only
if `lam + delta = 1` or `xstar = 0`. -/
theorem isSeqEquilibrium_linearDelaySeq_iff {lam delta : ℝ} {h : ℕ → ℕ} (hh : IsCausalDelay h)
    {xstar : ℝ} :
    IsSeqEquilibrium (linearDelaySeq lam delta h) xstar ↔ lam + delta = 1 ∨ xstar = 0 := by
  constructor
  · intro heq
    have h1 : linearDelaySeq lam delta h xstar 1 = xstar := heq 1
    rw [linearDelaySeq_succ hh, linearDelaySeq_zero, hh.apply_zero, linearDelaySeq_zero] at h1
    by_cases hx : xstar = 0
    · exact Or.inr hx
    · exact Or.inl (mul_right_cancel₀ hx (by linarith))
  · rintro (hsum | rfl)
    · exact fun n ↦ linearDelaySeq_eq_const_of_add_eq_one hsum hh xstar n
    · exact isSeqEquilibrium_linearDelaySeq_zero lam delta h

/-- Every real number is an equilibrium of `linearDelaySeq lam delta h` if and only if
`lam + delta = 1`. -/
theorem forall_isSeqEquilibrium_linearDelaySeq_iff (lam delta : ℝ) (h : ℕ → ℕ) :
    (∀ xstar : ℝ, IsSeqEquilibrium (linearDelaySeq lam delta h) xstar) ↔ lam + delta = 1 := by
  constructor
  · intro hforall
    have h1 : linearDelaySeq lam delta h 1 1 = 1 := hforall 1 1
    rw [linearDelaySeq_succ_raw, linearDelaySeq_zero, min_eq_right (Nat.zero_le _),
      linearDelaySeq_zero] at h1
    linarith
  · intro hsum xstar n
    exact linearDelaySeq_eq_const_of_add_eq_one_raw hsum h xstar n

/-- When `lam + delta ≠ 1`, zero is the unique equilibrium of `linearDelaySeq lam delta h`. -/
theorem isSeqEquilibrium_linearDelaySeq_iff_eq_zero {lam delta : ℝ} (hne : lam + delta ≠ 1)
    (h : ℕ → ℕ) {xstar : ℝ} :
    IsSeqEquilibrium (linearDelaySeq lam delta h) xstar ↔ xstar = 0 := by
  constructor
  · intro heq
    have h1 : linearDelaySeq lam delta h xstar 1 = xstar := heq 1
    rw [linearDelaySeq_succ_raw, linearDelaySeq_zero, min_eq_right (Nat.zero_le _),
      linearDelaySeq_zero] at h1
    by_contra hx
    exact hne (mul_right_cancel₀ hx (by linarith))
  · rintro rfl
    exact isSeqEquilibrium_linearDelaySeq_zero lam delta h

/-- Under a causal delay `h`, `xstar` is an equilibrium of `coupledDelaySeq f ε h` if and only if
`xstar` is a fixed point of `f`. -/
theorem isSeqEquilibrium_coupledDelaySeq_iff_isFixedPt {f : ℝ → ℝ} {ε : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) {xstar : ℝ} :
    IsSeqEquilibrium (coupledDelaySeq f ε h) xstar ↔ Function.IsFixedPt f xstar := by
  constructor
  · intro heq
    have h1 : coupledDelaySeq f ε h xstar 1 = xstar := heq 1
    rw [coupledDelaySeq_succ hh, coupledDelaySeq_zero, hh.apply_zero, coupledDelaySeq_zero] at h1
    change f xstar = xstar
    linarith
  · intro hfix n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp
      | succ k =>
        rw [coupledDelaySeq_succ hh, ih k (Nat.lt_succ_self k),
          ih (h k) (Nat.lt_succ_of_le (hh k)), hfix.eq]
        ring

/-- An equilibrium `xstar` of `orbit : ℝ → ℕ → ℝ` is **Lyapunov stable** if for every `ε > 0`
there exists `η > 0` such that `|x0 - xstar| < η` implies `|orbit x0 n - xstar| < ε` for all
`n : ℕ`. -/
def IsLyapunovStable (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ x0 : ℝ, |x0 - xstar| < η → ∀ n : ℕ, |orbit x0 n - xstar| < ε

/-- Definitional equality for `IsLyapunovStable`. -/
theorem isLyapunovStable_def (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) :
    IsLyapunovStable orbit xstar =
      (∀ ε > 0, ∃ η > 0, ∀ x0 : ℝ, |x0 - xstar| < η → ∀ n : ℕ, |orbit x0 n - xstar| < ε) := by
  rfl

/-- Equivalence characterizing `IsLyapunovStable`. -/
theorem isLyapunovStable_iff {orbit : ℝ → ℕ → ℝ} {xstar : ℝ} :
    IsLyapunovStable orbit xstar ↔
      ∀ ε > 0, ∃ η > 0, ∀ x0 : ℝ, |x0 - xstar| < η → ∀ n : ℕ, |orbit x0 n - xstar| < ε := by
  rfl

/-- An equilibrium `xstar` of `orbit : ℝ → ℕ → ℝ` is **locally attractive** if there exists `η > 0`
such that every orbit starting with `|x0 - xstar| < η` converges to `xstar`. -/
def IsLocallyAttractive (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) : Prop :=
  ∃ η > 0, ∀ x0 : ℝ, |x0 - xstar| < η → Tendsto (orbit x0) atTop (𝓝 xstar)

/-- Definitional equality for `IsLocallyAttractive`. -/
theorem isLocallyAttractive_def (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) :
    IsLocallyAttractive orbit xstar =
      (∃ η > 0, ∀ x0 : ℝ, |x0 - xstar| < η → Tendsto (orbit x0) atTop (𝓝 xstar)) := by
  rfl

/-- Equivalence characterizing `IsLocallyAttractive`. -/
theorem isLocallyAttractive_iff {orbit : ℝ → ℕ → ℝ} {xstar : ℝ} :
    IsLocallyAttractive orbit xstar ↔
      ∃ η > 0, ∀ x0 : ℝ, |x0 - xstar| < η → Tendsto (orbit x0) atTop (𝓝 xstar) := by
  rfl

/-- An equilibrium `xstar` of `orbit : ℝ → ℕ → ℝ` is **globally attractive** if every orbit
converges to `xstar` regardless of initial value `x0 : ℝ`. -/
def IsGloballyAttractive (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) : Prop :=
  ∀ x0 : ℝ, Tendsto (orbit x0) atTop (𝓝 xstar)

/-- Definitional equality for `IsGloballyAttractive`. -/
theorem isGloballyAttractive_def (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) :
    IsGloballyAttractive orbit xstar = (∀ x0 : ℝ, Tendsto (orbit x0) atTop (𝓝 xstar)) := by
  rfl

/-- Equivalence characterizing `IsGloballyAttractive`. -/
theorem isGloballyAttractive_iff {orbit : ℝ → ℕ → ℝ} {xstar : ℝ} :
    IsGloballyAttractive orbit xstar ↔ ∀ x0 : ℝ, Tendsto (orbit x0) atTop (𝓝 xstar) := by
  rfl

/-- Global attractivity implies local attractivity. -/
theorem IsGloballyAttractive.isLocallyAttractive {orbit : ℝ → ℕ → ℝ} {xstar : ℝ}
    (h : IsGloballyAttractive orbit xstar) :
    IsLocallyAttractive orbit xstar :=
  ⟨1, zero_lt_one, fun x0 _ ↦ h x0⟩

/-- An equilibrium `xstar` of `orbit : ℝ → ℕ → ℝ` is **asymptotically stable** if it is both
Lyapunov stable and locally attractive. -/
def IsAsymptoticallyStable (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) : Prop :=
  IsLyapunovStable orbit xstar ∧ IsLocallyAttractive orbit xstar

/-- Definitional equality for `IsAsymptoticallyStable`. -/
theorem isAsymptoticallyStable_def (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) :
    IsAsymptoticallyStable orbit xstar =
      (IsLyapunovStable orbit xstar ∧ IsLocallyAttractive orbit xstar) := by
  rfl

/-- Equivalence characterizing `IsAsymptoticallyStable`. -/
theorem isAsymptoticallyStable_iff {orbit : ℝ → ℕ → ℝ} {xstar : ℝ} :
    IsAsymptoticallyStable orbit xstar ↔
      IsLyapunovStable orbit xstar ∧ IsLocallyAttractive orbit xstar := by
  rfl

/-- Asymptotic stability implies Lyapunov stability. -/
theorem IsAsymptoticallyStable.isLyapunovStable {orbit : ℝ → ℕ → ℝ} {xstar : ℝ}
    (h : IsAsymptoticallyStable orbit xstar) :
    IsLyapunovStable orbit xstar :=
  h.1

/-- Asymptotic stability implies local attractivity. -/
theorem IsAsymptoticallyStable.isLocallyAttractive {orbit : ℝ → ℕ → ℝ} {xstar : ℝ}
    (h : IsAsymptoticallyStable orbit xstar) :
    IsLocallyAttractive orbit xstar :=
  h.2

/-- An equilibrium `xstar` of `orbit : ℝ → ℕ → ℝ` is **globally asymptotically stable** if it is
both Lyapunov stable and globally attractive. -/
def IsGloballyAsymptoticallyStable (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) : Prop :=
  IsLyapunovStable orbit xstar ∧ IsGloballyAttractive orbit xstar

/-- Definitional equality for `IsGloballyAsymptoticallyStable`. -/
theorem isGloballyAsymptoticallyStable_def (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) :
    IsGloballyAsymptoticallyStable orbit xstar =
      (IsLyapunovStable orbit xstar ∧ IsGloballyAttractive orbit xstar) := by
  rfl

/-- Equivalence characterizing `IsGloballyAsymptoticallyStable`. -/
theorem isGloballyAsymptoticallyStable_iff {orbit : ℝ → ℕ → ℝ} {xstar : ℝ} :
    IsGloballyAsymptoticallyStable orbit xstar ↔
      IsLyapunovStable orbit xstar ∧ IsGloballyAttractive orbit xstar := by
  rfl

/-- Global asymptotic stability implies asymptotic stability. -/
theorem IsGloballyAsymptoticallyStable.isAsymptoticallyStable {orbit : ℝ → ℕ → ℝ} {xstar : ℝ}
    (h : IsGloballyAsymptoticallyStable orbit xstar) :
    IsAsymptoticallyStable orbit xstar :=
  ⟨h.1, h.2.isLocallyAttractive⟩

/-- Global asymptotic stability implies Lyapunov stability. -/
theorem IsGloballyAsymptoticallyStable.isLyapunovStable {orbit : ℝ → ℕ → ℝ} {xstar : ℝ}
    (h : IsGloballyAsymptoticallyStable orbit xstar) :
    IsLyapunovStable orbit xstar :=
  h.1

/-- Global asymptotic stability implies global attractivity. -/
theorem IsGloballyAsymptoticallyStable.isGloballyAttractive {orbit : ℝ → ℕ → ℝ} {xstar : ℝ}
    (h : IsGloballyAsymptoticallyStable orbit xstar) :
    IsGloballyAttractive orbit xstar :=
  h.2

/-- An equilibrium `xstar` of `orbit : ℝ → ℕ → ℝ` is **unstable** if it is not Lyapunov
stable. -/
def IsUnstable (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) : Prop :=
  ¬ IsLyapunovStable orbit xstar

/-- Definitional equality for `IsUnstable`. -/
theorem isUnstable_def (orbit : ℝ → ℕ → ℝ) (xstar : ℝ) :
    IsUnstable orbit xstar = ¬ IsLyapunovStable orbit xstar := by
  rfl

/-- Equivalence characterizing `IsUnstable`. -/
theorem isUnstable_iff {orbit : ℝ → ℕ → ℝ} {xstar : ℝ} :
    IsUnstable orbit xstar ↔ ¬ IsLyapunovStable orbit xstar := by
  rfl

/-- Existential characterization of instability via failure of Lyapunov stability. -/
theorem isUnstable_iff_exists {orbit : ℝ → ℕ → ℝ} {xstar : ℝ} :
    IsUnstable orbit xstar ↔
      ∃ ε > 0, ∀ η > 0, ∃ x0 : ℝ, |x0 - xstar| < η ∧ ∃ n : ℕ, ε ≤ |orbit x0 n - xstar| := by
  rw [isUnstable_iff, isLyapunovStable_iff]
  push Not
  rfl

/-- If some orbit of `linearDelaySeq lam delta h` has unbounded magnitude, then the zero
equilibrium is unstable (note that unboundedness automatically entails `x0 ≠ 0`). -/
theorem isUnstable_linearDelaySeq_zero_of_not_bddAbove {lam delta : ℝ} {h : ℕ → ℕ}
    {x0 : ℝ} (hunbdd : ¬ BddAbove (Set.range fun n : ℕ ↦ |linearDelaySeq lam delta h x0 n|)) :
    IsUnstable (linearDelaySeq lam delta h) 0 := by
  have hx0 : x0 ≠ 0 := by
    rintro rfl
    apply hunbdd
    refine ⟨0, ?_⟩
    rintro y ⟨n, rfl⟩
    simp [linearDelaySeq_zero_init]
  intro hstab
  obtain ⟨η, hη, hbound⟩ := hstab 1 zero_lt_one
  set c : ℝ := (η / 2) / |x0|
  have hc_pos : 0 < c := div_pos (half_pos hη) (abs_pos.mpr hx0)
  have hinit : |(c * x0) - 0| < η := by
    rw [sub_zero, abs_mul, abs_of_pos hc_pos, div_mul_cancel₀ _ (abs_ne_zero.mpr hx0)]
    linarith
  apply hunbdd
  refine ⟨c⁻¹, ?_⟩
  rintro y ⟨n, rfl⟩
  have hlt : |linearDelaySeq lam delta h (c * x0) n - 0| < 1 := hbound (c * x0) hinit n
  rw [sub_zero, linearDelaySeq_smul, abs_mul, abs_of_pos hc_pos] at hlt
  rw [inv_eq_one_div, le_div_iff₀' hc_pos]
  exact hlt.le

end StabilityPredicates

end Dynamics.Pantograph
