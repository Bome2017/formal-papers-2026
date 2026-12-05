module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2605_17186.MatrixTelegraphCoeffs
public import Papers.arxiv_2605_17186.MatrixTelegraphMultiplier
public import Papers.arxiv_2605_17186.Models

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Matrix Telegraph Composition-Multiplier Solution and Master-Equation Recovery

Establishes the composition-multiplier PGF solution `telegraphPGFSol`, characteristic uniqueness
`eq_telegraphPGFSol_of_pde`, level-`m` recovery `telegraphRecover`, master-equation theorem
`hasDerivAt_telegraphRecover`, and coordinatewise power-series equivalence
`coeff_telegraphPDE_powerSeries_iff` for `arXiv:2605.17186` (`sec:matrix`, `eq:telegraph_cm`,
`eq:telegraph_master`).
-/

public section

namespace Papers.arxiv_2605_17186

/-! ### 2. Composition-Multiplier Solution, Uniqueness, and Master-Equation Recovery -/

section CompositionMultiplierAndMasterEq

/-- Operator action of `eq:telegraph_master` on `(ι → ℝ) →L[ℝ] (ι → ℝ)` generators. -/
noncomputable def telegraphMasterCLMOp {ι : Type*} (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ)
    (P : ℕ → (ι → ℝ)) (m : ℕ) : ι → ℝ :=
  A (P m) + (if 1 ≤ m then B (P (m - 1)) else 0) +
    mu • (((m + 1 : ℕ) : ℝ) • P (m + 1) - (m : ℝ) • P m)

/-- Definitional expansion of `telegraphMasterCLMOp`. -/
theorem telegraphMasterCLMOp_def {ι : Type*} (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ)
    (P : ℕ → (ι → ℝ)) (m : ℕ) :
    telegraphMasterCLMOp A B mu P m =
      A (P m) + (if 1 ≤ m then B (P (m - 1)) else 0) +
        mu • (((m + 1 : ℕ) : ℝ) • P (m + 1) - (m : ℝ) • P m) := (rfl)

/-- Matrix-generator telegraph master equation RHS (`eq:telegraph_master`) for
`G : TelegraphMatrices ι`. -/
noncomputable def telegraphMasterOp {ι : Type*} [Fintype ι] (G : TelegraphMatrices ι)
    (P : ℕ → (ι → ℝ)) (m : ℕ) : ι → ℝ :=
  G.matA.mulVec (P m) + (if 1 ≤ m then G.matB.mulVec (P (m - 1)) else 0) +
    G.mu • (((m + 1 : ℕ) : ℝ) • P (m + 1) - (m : ℝ) • P m)

/-- Definitional expansion of `telegraphMasterOp`. -/
theorem telegraphMasterOp_def {ι : Type*} [Fintype ι] (G : TelegraphMatrices ι)
    (P : ℕ → (ι → ℝ)) (m : ℕ) :
    telegraphMasterOp G P m =
      G.matA.mulVec (P m) + (if 1 ≤ m then G.matB.mulVec (P (m - 1)) else 0) +
        G.mu • (((m + 1 : ℕ) : ℝ) • P (m + 1) - (m : ℝ) • P m) := (rfl)

/-- Bridge between `telegraphMasterOp` on `TelegraphMatrices` and `telegraphMasterCLMOp`. -/
theorem telegraphMasterOp_eq_clm {ι : Type*} [Fintype ι] (G : TelegraphMatrices ι)
    (P : ℕ → (ι → ℝ)) (m : ℕ) :
    telegraphMasterOp G P m =
      telegraphMasterCLMOp (mulVecCLM G.matA) (mulVecCLM G.matB) G.mu P m := by
  simp only [telegraphMasterOp_def, telegraphMasterCLMOp_def, mulVecCLM_apply]

private lemma cauchyPowCoeff_telegraphPhiCoeff_eq (mu t : ℝ) :
    ∀ j r : ℕ, cauchyPowCoeff (telegraphPhiCoeff mu t) j r =
      if r ≤ j then
        (j.choose r : ℝ) * (1 - Real.exp (-mu * t)) ^ (j - r) * (Real.exp (-mu * t)) ^ r
      else 0 := by
  intro j
  induction j with
  | zero => intro r; rcases r with _ | r <;> simp
  | succ j ih =>
    intro r
    rw [cauchyPowCoeff_succ]
    have hsplit : (∑ k ∈ Finset.range (r + 1),
        cauchyPowCoeff (telegraphPhiCoeff mu t) j k * telegraphPhiCoeff mu t (r - k)) =
        cauchyPowCoeff (telegraphPhiCoeff mu t) j r * (1 - Real.exp (-mu * t)) +
          if 1 ≤ r then
            cauchyPowCoeff (telegraphPhiCoeff mu t) j (r - 1) * Real.exp (-mu * t)
          else 0 := by
      rcases r with _ | r
      · simp [telegraphPhiCoeff_zero]
      · rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hhead : ∀ k ∈ Finset.range r,
            cauchyPowCoeff (telegraphPhiCoeff mu t) j k * telegraphPhiCoeff mu t (r + 1 - k) = 0 :=
          fun k hk ↦ by
            have hk_lt : k < r := Finset.mem_range.mp hk
            rw [telegraphPhiCoeff_of_two_le mu t (by omega), mul_zero]
        rw [Finset.sum_eq_zero hhead, zero_add, Nat.sub_self, Nat.add_sub_cancel_left,
          telegraphPhiCoeff_zero, telegraphPhiCoeff_one]
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
        ring
    rw [hsplit]
    rcases r with _ | r
    · simp [ih 0, ← pow_succ]
    · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih (r + 1), ih r]
      by_cases hrj : r + 1 ≤ j
      · have hrj0 : r ≤ j := by omega
        have hrj1 : r + 1 ≤ j + 1 := by omega
        simp only [hrj, ↓reduceIte, hrj0, hrj1, Nat.choose_succ_succ, Nat.cast_add]
        have hsub : j + 1 - (r + 1) = j - r := by omega
        have hsub0 : j - r = (j - (r + 1)) + 1 := by omega
        rw [hsub, hsub0, pow_succ (1 - Real.exp (-mu * t)) (j - (r + 1)),
          pow_succ (Real.exp (-mu * t)) r]
        ring
      · by_cases hre : r = j
        · subst hre
          simp only [show ¬(r + 1 ≤ r) by omega, ↓reduceIte, le_rfl, Nat.choose_self,
            Nat.sub_self, pow_zero, Nat.cast_one, zero_mul, zero_add, pow_succ]
          ring
        · have hnot0 : ¬(r ≤ j) := by omega
          have hnot1 : ¬(r + 1 ≤ j + 1) := by omega
          simp [hrj, hnot0, hnot1]

private lemma hasDerivAt_cauchyPowCoeff_telegraphPhi (mu : ℝ) (j r : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ cauchyPowCoeff (telegraphPhiCoeff mu s) j r)
      (mu * (((r + 1 : ℕ) : ℝ) * cauchyPowCoeff (telegraphPhiCoeff mu t) j (r + 1) -
        (r : ℝ) * cauchyPowCoeff (telegraphPhiCoeff mu t) j r)) t := by
  have heq : (fun s ↦ cauchyPowCoeff (telegraphPhiCoeff mu s) j r) = fun s ↦
      if r ≤ j then
        (j.choose r : ℝ) * (1 - Real.exp (-mu * s)) ^ (j - r) * (Real.exp (-mu * s)) ^ r
      else 0 := funext fun s ↦ cauchyPowCoeff_telegraphPhiCoeff_eq mu s j r
  rw [heq, cauchyPowCoeff_telegraphPhiCoeff_eq mu t j (r + 1),
    cauchyPowCoeff_telegraphPhiCoeff_eq mu t j r]
  by_cases hrj : r ≤ j
  · simp only [hrj, ↓reduceIte]
    have hu : HasDerivAt (fun s ↦ Real.exp (-mu * s)) (-mu * Real.exp (-mu * t)) t := by
      have h1 : HasDerivAt (fun s ↦ -mu * s) (-mu) t := by
        simpa using (hasDerivAt_id t).const_mul (-mu)
      exact (h1.exp).congr_deriv (by ring)
    have hv : HasDerivAt (fun s ↦ 1 - Real.exp (-mu * s)) (mu * Real.exp (-mu * t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub hu).congr_deriv (by ring)
    have hpow1 : HasDerivAt (fun s ↦ (1 - Real.exp (-mu * s)) ^ (j - r))
        (((j - r : ℕ) : ℝ) * (1 - Real.exp (-mu * t)) ^ (j - r - 1) *
          (mu * Real.exp (-mu * t))) t := hv.pow (j - r)
    have hpow2 : HasDerivAt (fun s ↦ (Real.exp (-mu * s)) ^ r)
        (-mu * (r : ℝ) * (Real.exp (-mu * t)) ^ r) t := by
      refine (hu.pow r).congr_deriv ?_
      rcases r with _ | r
      · simp
      · rw [Nat.add_sub_cancel, pow_succ']; ring
    have hprod : HasDerivAt
        (fun s ↦ (j.choose r : ℝ) * (1 - Real.exp (-mu * s)) ^ (j - r) * (Real.exp (-mu * s)) ^ r)
        ((j.choose r : ℝ) * (((j - r : ℕ) : ℝ) * (1 - Real.exp (-mu * t)) ^ (j - r - 1) *
          (mu * Real.exp (-mu * t)) * (Real.exp (-mu * t)) ^ r +
          (1 - Real.exp (-mu * t)) ^ (j - r) *
            (-mu * (r : ℝ) * (Real.exp (-mu * t)) ^ r))) t := by
      simpa only [mul_assoc] using (hpow1.fun_mul hpow2).const_mul (j.choose r : ℝ)
    refine hprod.congr_deriv ?_
    by_cases hlt : r + 1 ≤ j
    · simp only [hlt, ↓reduceIte]
      have hch : (j.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
          (j.choose r : ℝ) * ((j - r : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq j r
      have hs1 : j - (r + 1) = j - r - 1 := by omega
      have hs2 : j - r = (j - r - 1) + 1 := by omega
      have hpow_sub : (1 - Real.exp (-mu * t)) ^ (j - r) =
          (1 - Real.exp (-mu * t)) ^ (j - r - 1) * (1 - Real.exp (-mu * t)) := by
        rw [hs2, pow_succ, Nat.add_sub_cancel]
      rw [hs1, pow_succ (Real.exp (-mu * t)) r, hpow_sub]
      calc (j.choose r : ℝ) *
            (((j - r : ℕ) : ℝ) * (1 - Real.exp (-mu * t)) ^ (j - r - 1) *
                (mu * Real.exp (-mu * t)) * (Real.exp (-mu * t)) ^ r +
              (1 - Real.exp (-mu * t)) ^ (j - r - 1) * (1 - Real.exp (-mu * t)) *
                (-mu * (r : ℝ) * (Real.exp (-mu * t)) ^ r))
          = mu * (((j.choose r : ℝ) * ((j - r : ℕ) : ℝ)) *
              (1 - Real.exp (-mu * t)) ^ (j - r - 1) *
                ((Real.exp (-mu * t)) ^ r * Real.exp (-mu * t)) -
              (r : ℝ) * ((j.choose r : ℝ) * ((1 - Real.exp (-mu * t)) ^ (j - r - 1) *
                (1 - Real.exp (-mu * t))) * (Real.exp (-mu * t)) ^ r)) := by ring
        _ = mu * (((r + 1 : ℕ) : ℝ) *
              ((j.choose (r + 1) : ℝ) * (1 - Real.exp (-mu * t)) ^ (j - r - 1) *
                ((Real.exp (-mu * t)) ^ r * Real.exp (-mu * t))) -
              (r : ℝ) * ((j.choose r : ℝ) * ((1 - Real.exp (-mu * t)) ^ (j - r - 1) *
                (1 - Real.exp (-mu * t))) * (Real.exp (-mu * t)) ^ r)) := by
            rw [← hch]; ring
    · have heqj : r = j := by omega
      subst heqj
      simp [show ¬(r + 1 ≤ r) by omega]; ring
  · have hnot : ¬(r + 1 ≤ j) := by omega
    simp only [hrj, hnot, ↓reduceIte, mul_zero, sub_zero]
    exact hasDerivAt_const t 0

/-- Thinned initial-condition vector at level `r` and time `t` for support cap `M₀`. -/
noncomputable def telegraphInitEvol {ι : Type*} (mu : ℝ) (M₀ : ℕ) (P₀ : ℕ → (ι → ℝ)) (t : ℝ)
    (r : ℕ) : ι → ℝ :=
  ∑ j ∈ Finset.range (M₀ + 1), cauchyPowCoeff (telegraphPhiCoeff mu t) j r • P₀ j

/-- Definitional expansion of `telegraphInitEvol`. -/
theorem telegraphInitEvol_def {ι : Type*} (mu : ℝ) (M₀ : ℕ) (P₀ : ℕ → (ι → ℝ)) (t : ℝ)
    (r : ℕ) :
    telegraphInitEvol mu M₀ P₀ t r =
      ∑ j ∈ Finset.range (M₀ + 1), cauchyPowCoeff (telegraphPhiCoeff mu t) j r • P₀ j := (rfl)

/-- At `t = 0`, `telegraphInitEvol` reproduces `P₀` on `0..M₀` and `0` above. -/
@[simp, grind =]
theorem telegraphInitEvol_zero_time {ι : Type*} (mu : ℝ) (M₀ : ℕ) (P₀ : ℕ → (ι → ℝ)) (r : ℕ) :
    telegraphInitEvol mu M₀ P₀ 0 r = if r ≤ M₀ then P₀ r else 0 := by
  rw [telegraphInitEvol_def]
  have hterm : ∀ j, cauchyPowCoeff (telegraphPhiCoeff mu 0) j r = if j = r then 1 else 0 := by
    intro j
    rw [cauchyPowCoeff_telegraphPhiCoeff_eq]
    by_cases hrj : r ≤ j
    · simp only [hrj, ↓reduceIte, mul_zero, Real.exp_zero, sub_self]
      rcases eq_or_ne j r with rfl | hne
      · simp
      · have hpos : 0 < j - r := by omega
        simp [zero_pow hpos.ne', show j ≠ r from hne]
    · have hne : j ≠ r := by omega
      simp [hrj, hne]
  simp_rw [hterm, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- `telegraphInitEvol mu M₀ P₀ t r = 0` for `M₀ < r`. -/
@[simp, grind =]
theorem telegraphInitEvol_of_gt {ι : Type*} (mu : ℝ) {M₀ : ℕ} (P₀ : ℕ → (ι → ℝ)) (t : ℝ) {r : ℕ}
    (hr : M₀ < r) : telegraphInitEvol mu M₀ P₀ t r = 0 := by
  rw [telegraphInitEvol_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j ≤ M₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [cauchyPowCoeff_telegraphPhiCoeff_eq, ite_eq_right_iff.mpr (by omega), zero_smul]

/-- Time derivative of `telegraphInitEvol`: pure-degradation ODE. -/
theorem hasDerivAt_telegraphInitEvol {ι : Type*} (mu : ℝ) (M₀ : ℕ)
    (P₀ : ℕ → (ι → ℝ)) (r : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ telegraphInitEvol mu M₀ P₀ s r)
      (mu • (((r + 1 : ℕ) : ℝ) • telegraphInitEvol mu M₀ P₀ t (r + 1) -
        (r : ℝ) • telegraphInitEvol mu M₀ P₀ t r)) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hs := HasDerivAt.fun_sum (u := Finset.range (M₀ + 1)) fun j _ ↦
    (hasDerivAt_cauchyPowCoeff_telegraphPhi mu j r t).mul_const (P₀ j i)
  have heq : (fun s ↦ telegraphInitEvol mu M₀ P₀ s r i) = fun y ↦
      ∑ j ∈ Finset.range (M₀ + 1), cauchyPowCoeff (telegraphPhiCoeff mu y) j r * P₀ j i :=
    funext fun y ↦ by simp [telegraphInitEvol_def]
  rw [heq]
  refine hs.congr_deriv ?_
  simp only [telegraphInitEvol_def, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

variable {ι : Type*} [Fintype ι]

/-- Composition-multiplier solution `Z(t, z) = K_t(z) Z_0(Φ_t(z))` (`eq:telegraph_cm`). -/
noncomputable def telegraphPGFSol (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ)
    (Z₀ : ℝ → (ι → ℝ)) (t z : ℝ) : ι → ℝ :=
  telegraphMatK A B mu t z (Z₀ (telegraphPhi mu t z))

/-- Definitional expansion of `telegraphPGFSol`. -/
theorem telegraphPGFSol_def (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (Z₀ : ℝ → (ι → ℝ))
    (t z : ℝ) :
    telegraphPGFSol A B mu Z₀ t z = telegraphMatK A B mu t z (Z₀ (telegraphPhi mu t z)) := (rfl)

/-- Initial condition `Z(0, z) = Z_0(z)`. -/
@[simp, grind =]
theorem telegraphPGFSol_zero (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (Z₀ : ℝ → (ι → ℝ))
    (z : ℝ) : telegraphPGFSol A B mu Z₀ 0 z = Z₀ z := by
  simp [telegraphPGFSol_def]

/-- **Matrix PGF PDE** (`eq:telegraph_pgf`): for differentiable `Z₀`, `telegraphPGFSol` solves
`∂_t Z = (A + z B) Z + μ (1 - z) ∂_z Z`. -/
theorem telegraphPGFSol_pde (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) {Z₀ : ℝ → (ι → ℝ)}
    (hZ : Differentiable ℝ Z₀) (t z : ℝ) :
    HasDerivAt (fun s ↦ telegraphPGFSol A B mu Z₀ s z)
      ((A + z • B) (telegraphPGFSol A B mu Z₀ t z) +
        (mu * (1 - z)) • deriv (fun w ↦ telegraphPGFSol A B mu Z₀ t w) z) t := by
  have hKt := telegraphMatK_pde A B mu t z
  have hKz : HasDerivAt (fun w ↦ telegraphMatK A B mu t w)
      (deriv (fun w ↦ telegraphMatK A B mu t w) z) z :=
    (differentiable_telegraphMatK_space A B mu t z).hasDerivAt
  have hZt : HasDerivAt (fun s ↦ Z₀ (telegraphPhi mu s z))
      ((mu * (1 - telegraphPhi mu t z)) • deriv Z₀ (telegraphPhi mu t z)) t :=
    (hZ (telegraphPhi mu t z)).hasDerivAt.scomp t (hasDerivAt_telegraphPhi_time mu t z)
  have hZz : HasDerivAt (fun w ↦ Z₀ (telegraphPhi mu t w))
      (Real.exp (-mu * t) • deriv Z₀ (telegraphPhi mu t z)) z :=
    (hZ (telegraphPhi mu t z)).hasDerivAt.scomp z (hasDerivAt_telegraphPhi_space mu t z)
  have hZder : deriv (fun w ↦ telegraphPGFSol A B mu Z₀ t w) z =
      (deriv (fun w ↦ telegraphMatK A B mu t w) z) (Z₀ (telegraphPhi mu t z)) +
        telegraphMatK A B mu t z (Real.exp (-mu * t) • deriv Z₀ (telegraphPhi mu t z)) :=
    (hKz.clm_apply hZz).deriv
  refine (hKt.clm_apply hZt).congr_deriv ?_
  rw [hZder, telegraphPGFSol_def, telegraphPhi_def]
  simp only [add_apply, smul_apply, mul_apply_eq_comp, map_smul, smul_add, smul_smul]
  have hsc : mu * (1 - (1 - (1 - z) * Real.exp (-mu * t))) =
      mu * (1 - z) * Real.exp (-mu * t) := by ring
  rw [hsc]; abel

/-- **Uniqueness along characteristics** for `eq:telegraph_pgf`: any jointly differentiable
solution `W` with `W 0 = Z₀` coincides identically with `telegraphPGFSol`. -/
theorem eq_telegraphPGFSol_of_pde (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) {Z₀ : ℝ → (ι → ℝ)}
    {W : ℝ → ℝ → (ι → ℝ)} (hWdiff : Differentiable ℝ (Function.uncurry W))
    (hW0 : ∀ z, W 0 z = Z₀ z)
    (hWpde : ∀ t z, HasDerivAt (fun s ↦ W s z)
      ((A + z • B) (W t z) + (mu * (1 - z)) • deriv (fun w ↦ W t w) z) t)
    (t z : ℝ) :
    W t z = telegraphPGFSol A B mu Z₀ t z := by
  let h : ℝ → (ι → ℝ) := fun s ↦ telegraphMatK A B mu s z (W (t - s) (telegraphPhi mu s z))
  have hh : ∀ s, HasDerivAt h 0 s := by
    intro s
    set τ := t - s
    set w := telegraphPhi mu s z
    have hF := (hWdiff (τ, w)).hasFDerivAt
    have hdτ : deriv (fun u ↦ W u w) τ = fderiv ℝ (Function.uncurry W) (τ, w) (1, 0) := by
      convert (hF.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ w))).deriv; rfl
    have hdw : deriv (fun v ↦ W τ v) w = fderiv ℝ (Function.uncurry W) (τ, w) (0, 1) := by
      convert (hF.comp_hasDerivAt w ((hasDerivAt_const w τ).prodMk (hasDerivAt_id w))).deriv; rfl
    have hpair : HasDerivAt (fun u ↦ (t - u, telegraphPhi mu u z)) (-1, mu * (1 - w)) s := by
      simpa using ((hasDerivAt_id' s).const_sub t).prodMk (hasDerivAt_telegraphPhi_time mu s z)
    have hWcomp : HasDerivAt (fun u ↦ W (t - u) (telegraphPhi mu u z))
        (-((A + w • B) (W τ w) + (mu * (1 - w)) • deriv (fun v ↦ W τ v) w) +
          (mu * (1 - w)) • deriv (fun v ↦ W τ v) w) s := by
      refine (hF.comp_hasDerivAt s hpair).congr_deriv ?_
      have hvec : ((-1 : ℝ), mu * (1 - w)) = (-1 : ℝ) • (1, 0) + (mu * (1 - w)) • (0, 1) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul, ← hdτ, ← hdw, (hWpde τ w).deriv, neg_one_smul]
    have hWcomp' : HasDerivAt (fun u ↦ W (t - u) (telegraphPhi mu u z))
        (-telegraphGenCLM A B mu s z (W τ w)) s := by
      refine hWcomp.congr_deriv ?_
      rw [telegraphGenCLM_def]; abel
    refine ((hasDerivAt_telegraphMatK_time A B mu s z).clm_apply hWcomp').congr_deriv ?_
    simp [τ, w, mul_apply_eq_comp, map_neg]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hh s).differentiableAt)
    (fun s ↦ (hh s).deriv) 0 t
  simpa [h, telegraphPGFSol_def, hW0] using hconst

/-- Recovered level-`m` state vector `P_m(t) = [z^m] (K_t(z) Z_0(Φ_t(z)))` (`eq:telegraph_cm`)
for initial distribution `P₀` supported on `{0, ..., M₀}`. -/
noncomputable def telegraphRecover (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (M₀ : ℕ)
    (P₀ : ℕ → (ι → ℝ)) (t : ℝ) (m : ℕ) : ι → ℝ :=
  ∑ k ∈ Finset.range (m + 1), telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - k))

/-- Definitional expansion of `telegraphRecover`. -/
theorem telegraphRecover_def (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (M₀ : ℕ)
    (P₀ : ℕ → (ι → ℝ)) (t : ℝ) (m : ℕ) :
    telegraphRecover A B mu M₀ P₀ t m =
      ∑ k ∈ Finset.range (m + 1),
        telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - k)) := (rfl)

/-- Initial condition `telegraphRecover ... 0 m = if m ≤ M₀ then P₀ m else 0`. -/
@[simp, grind =]
theorem telegraphRecover_zero (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (M₀ : ℕ)
    (P₀ : ℕ → (ι → ℝ)) (m : ℕ) :
    telegraphRecover A B mu M₀ P₀ 0 m = if m ≤ M₀ then P₀ m else 0 := by
  rw [telegraphRecover_def]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      telegraphMatKCoeff A B mu k 0 (telegraphInitEvol mu M₀ P₀ 0 (m - k)) =
        if k = 0 then telegraphInitEvol mu M₀ P₀ 0 m else 0 := fun k _ ↦ by
    rcases k with _ | k <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

private lemma clm_tsum_apply_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → E →L[ℝ] F} (hf : Summable f) (v : E) : (∑' k, f k) v = ∑' k, f k v :=
  ((ContinuousLinearMap.apply ℝ F v).hasSum hf.hasSum).tsum_eq.symm

/-- Power-series identity `Z(t, z) = ∑' m, z^m • P_m(t)` linking `telegraphPGFSol` and
`telegraphRecover`. -/
theorem telegraphPGFSol_eq_tsum_telegraphRecover (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (M₀ : ℕ)
    (P₀ : ℕ → (ι → ℝ)) (t z : ℝ) :
    telegraphPGFSol A B mu (fun w ↦ ∑ j ∈ Finset.range (M₀ + 1), w ^ j • P₀ j) t z =
      ∑' m, z ^ m • telegraphRecover A B mu M₀ P₀ t m := by
  have hZ₀ : (∑ j ∈ Finset.range (M₀ + 1), (telegraphPhi mu t z) ^ j • P₀ j) =
      ∑ r ∈ Finset.range (M₀ + 1), z ^ r • telegraphInitEvol mu M₀ P₀ t r := by
    have hpow : ∀ j ∈ Finset.range (M₀ + 1),
        (telegraphPhi mu t z) ^ j =
          ∑ r ∈ Finset.range (M₀ + 1), z ^ r * cauchyPowCoeff (telegraphPhiCoeff mu t) j r := by
      intro j hj
      have hj_le : j ≤ M₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [telegraphPhi_eq_linear, add_comm (1 - Real.exp (-mu * t)), add_pow,
        ← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ M₀ + 1))]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [cauchyPowCoeff_telegraphPhiCoeff_eq, ite_eq_left_iff.mpr (by omega)]
        ring
      · intro r _ hrn
        have hgt : j < r := Nat.le_of_not_lt (by simpa using hrn)
        rw [cauchyPowCoeff_telegraphPhiCoeff_eq, ite_eq_right_iff.mpr (by omega), mul_zero]
    have hsum_pow : (∑ j ∈ Finset.range (M₀ + 1), (telegraphPhi mu t z) ^ j • P₀ j) =
        ∑ j ∈ Finset.range (M₀ + 1),
          (∑ r ∈ Finset.range (M₀ + 1), z ^ r * cauchyPowCoeff (telegraphPhiCoeff mu t) j r) •
            P₀ j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hpow j hj]
    rw [hsum_pow]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [telegraphInitEvol_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
  rw [telegraphPGFSol_def, hZ₀, map_sum]
  simp_rw [map_smul, telegraphMatK_eq_tsum]
  have hsum_apply : ∀ (v : ι → ℝ),
      Summable fun k ↦ (z ^ k • telegraphMatKCoeff A B mu k t) v := fun v ↦
    ((summable_zpow_smul_telegraphMatKCoeff A B mu t z).norm.mul_right ‖v‖).of_norm_bounded
      fun k ↦ by
        rw [smul_apply, norm_smul, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  have hcol : ∀ r ∈ Finset.range (M₀ + 1),
      Summable fun m ↦ if r ≤ m then
        z ^ m • telegraphMatKCoeff A B mu (m - r) t (telegraphInitEvol mu M₀ P₀ t r)
      else 0 := by
    intro r _
    rw [← summable_nat_add_iff r]
    have hbase := (hsum_apply (telegraphInitEvol mu M₀ P₀ t r)).const_smul (z ^ r)
    refine hbase.congr fun k ↦ ?_
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, smul_apply,
      smul_smul, pow_add, mul_comm (z ^ r)]
  have hrec : ∀ m, z ^ m • telegraphRecover A B mu M₀ P₀ t m =
      ∑ r ∈ Finset.range (M₀ + 1), if r ≤ m then
        z ^ m • telegraphMatKCoeff A B mu (m - r) t (telegraphInitEvol mu M₀ P₀ t r)
      else 0 := by
    intro m
    rw [telegraphRecover_def, Finset.smul_sum]
    have hflip : (∑ k ∈ Finset.range (m + 1),
        z ^ m • telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - k))) =
        ∑ r ∈ Finset.range (m + 1),
          z ^ m • telegraphMatKCoeff A B mu (m - r) t (telegraphInitEvol mu M₀ P₀ t r) := by
      refine Finset.sum_bij' (fun k _ ↦ m - k) (fun r _ ↦ m - r) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
      · intro k hk; rw [Finset.mem_range] at hk; omega
      · intro r hr; rw [Finset.mem_range] at hr; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [show m - (m - k) = k by omega]
    rw [hflip]
    have hm_split : (∑ r ∈ Finset.range (m + 1),
        z ^ m • telegraphMatKCoeff A B mu (m - r) t (telegraphInitEvol mu M₀ P₀ t r)) =
        ∑ r ∈ Finset.range (max m M₀ + 1), if r ≤ m then
          z ^ m • telegraphMatKCoeff A B mu (m - r) t (telegraphInitEvol mu M₀ P₀ t r)
        else 0 := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ max m M₀ + 1))]
      · exact Finset.sum_congr rfl fun r hr ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)]
      · intro r _ hrn; simp [show ¬(r ≤ m) by simpa using hrn]
    rw [hm_split]
    symm
    rw [← Finset.sum_subset (Finset.range_mono (by omega : M₀ + 1 ≤ max m M₀ + 1))]
    intro r _ hrn
    have hgt : M₀ < r := by simpa using hrn
    simp [telegraphInitEvol_of_gt mu P₀ t hgt]
  simp_rw [hrec]
  rw [Summable.tsum_finsetSum hcol]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hs := hcol r hr
  have hts : (∑' m, if r ≤ m then
      z ^ m • telegraphMatKCoeff A B mu (m - r) t (telegraphInitEvol mu M₀ P₀ t r) else 0) =
      ∑' k, z ^ (k + r) • telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t r) := by
    rw [← hs.sum_add_tsum_nat_add r]
    have hz : ∑ i ∈ Finset.range r, (if r ≤ i then
        z ^ i • telegraphMatKCoeff A B mu (i - r) t (telegraphInitEvol mu M₀ P₀ t r) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [show ¬(r ≤ i) by have := Finset.mem_range.mp hi; omega]
    rw [hz, zero_add]
    exact tsum_congr fun k ↦ by simp [add_comm]
  rw [hts, clm_tsum_apply_eq (summable_zpow_smul_telegraphMatKCoeff A B mu t z)]
  have hsmul : (∑' k, z ^ (k + r) •
      telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t r)) =
      z ^ r • ∑' k, (z ^ k • telegraphMatKCoeff A B mu k t) (telegraphInitEvol mu M₀ P₀ t r) := by
    rw [← (hsum_apply (telegraphInitEvol mu M₀ P₀ t r)).tsum_const_smul (z ^ r)]
    exact tsum_congr fun k ↦ by rw [smul_apply, smul_smul, pow_add, mul_comm]
  rw [hsmul, ← clm_tsum_apply_eq (summable_zpow_smul_telegraphMatKCoeff A B mu t z)]

/-- **Master-equation theorem** (`eq:telegraph_master`): the recovered coefficients
`P_m(t) = telegraphRecover A B mu M₀ P₀ t m` solve the telegraph master equation identically
for all `m : ℕ` and `t : ℝ`. -/
theorem hasDerivAt_telegraphRecover (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (M₀ : ℕ)
    (P₀ : ℕ → (ι → ℝ)) (t : ℝ) (m : ℕ) :
    HasDerivAt (fun s ↦ telegraphRecover A B mu M₀ P₀ s m)
      (telegraphMasterCLMOp A B mu (telegraphRecover A B mu M₀ P₀ t) m) t := by
  have hd : ∀ k ∈ Finset.range (m + 1),
      HasDerivAt (fun s ↦ telegraphMatKCoeff A B mu k s (telegraphInitEvol mu M₀ P₀ s (m - k)))
        ((A * telegraphMatKCoeff A B mu k t +
          (if 1 ≤ k then B * telegraphMatKCoeff A B mu (k - 1) t else 0) +
          mu • (((k + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (k + 1) t -
            (k : ℝ) • telegraphMatKCoeff A B mu k t)) (telegraphInitEvol mu M₀ P₀ t (m - k)) +
          telegraphMatKCoeff A B mu k t (mu • (((m - k + 1 : ℕ) : ℝ) •
            telegraphInitEvol mu M₀ P₀ t (m - k + 1) -
            ((m - k : ℕ) : ℝ) • telegraphInitEvol mu M₀ P₀ t (m - k)))) t := fun k _ ↦
    (hasDerivAt_telegraphMatKCoeff_pde A B mu k t).clm_apply
      (hasDerivAt_telegraphInitEvol mu M₀ P₀ (m - k) t)
  refine (HasDerivAt.fun_sum hd).congr_deriv ?_
  rw [telegraphMasterCLMOp_def, telegraphRecover_def, telegraphRecover_def]
  have hA : (∑ k ∈ Finset.range (m + 1),
      (A * telegraphMatKCoeff A B mu k t) (telegraphInitEvol mu M₀ P₀ t (m - k))) =
      A (∑ k ∈ Finset.range (m + 1),
        telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - k))) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hB : (∑ k ∈ Finset.range (m + 1),
      (if 1 ≤ k then B * telegraphMatKCoeff A B mu (k - 1) t else 0)
        (telegraphInitEvol mu M₀ P₀ t (m - k))) =
      if 1 ≤ m then
        B (∑ k ∈ Finset.range (m - 1 + 1),
          telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - 1 - k)))
      else 0 := by
    rcases m with _ | m
    · simp
    · rw [Finset.sum_range_succ', map_sum]
      simp only [Nat.sub_zero, show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_apply,
        add_zero, Nat.le_add_left, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [show m + 1 - (k + 1) = m - k by omega]; rfl
  have hK1 : (∑ k ∈ Finset.range (m + 1),
      ((k + 1 : ℕ) : ℝ) •
        telegraphMatKCoeff A B mu (k + 1) t (telegraphInitEvol mu M₀ P₀ t (m - k))) =
      ∑ j ∈ Finset.range (m + 2),
        (j : ℝ) • telegraphMatKCoeff A B mu j t (telegraphInitEvol mu M₀ P₀ t (m + 1 - j)) := by
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [show m + 1 - (k + 1) = m - k by omega]
  have hK2 : (∑ k ∈ Finset.range (m + 1),
      ((m - k + 1 : ℕ) : ℝ) •
        telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - k + 1))) =
      ∑ j ∈ Finset.range (m + 2),
        ((m + 1 - j : ℕ) : ℝ) •
          telegraphMatKCoeff A B mu j t (telegraphInitEvol mu M₀ P₀ t (m + 1 - j)) := by
    have h2 : (∑ j ∈ Finset.range (m + 2),
        ((m + 1 - j : ℕ) : ℝ) •
          telegraphMatKCoeff A B mu j t (telegraphInitEvol mu M₀ P₀ t (m + 1 - j))) =
        (∑ k ∈ Finset.range (m + 1),
          ((m + 1 - k : ℕ) : ℝ) •
            telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m + 1 - k))) +
          ((m + 1 - (m + 1) : ℕ) : ℝ) •
            telegraphMatKCoeff A B mu (m + 1) t (telegraphInitEvol mu M₀ P₀ t (m + 1 - (m + 1))) :=
      Finset.sum_range_succ _ (m + 1)
    rw [h2, Nat.sub_self, Nat.cast_zero, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show m - k + 1 = m + 1 - k by omega]
  have hcomb : (∑ j ∈ Finset.range (m + 2),
      (j : ℝ) • telegraphMatKCoeff A B mu j t (telegraphInitEvol mu M₀ P₀ t (m + 1 - j))) +
      (∑ j ∈ Finset.range (m + 2),
        ((m + 1 - j : ℕ) : ℝ) •
          telegraphMatKCoeff A B mu j t (telegraphInitEvol mu M₀ P₀ t (m + 1 - j))) =
      ((m + 1 : ℕ) : ℝ) • ∑ j ∈ Finset.range (m + 2),
        telegraphMatKCoeff A B mu j t (telegraphInitEvol mu M₀ P₀ t (m + 1 - j)) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← add_smul]
    congr 1
    exact_mod_cast show j + (m + 1 - j) = m + 1 by omega
  have hm_sum : (∑ k ∈ Finset.range (m + 1),
      (k : ℝ) • telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - k))) +
      (∑ k ∈ Finset.range (m + 1),
        ((m - k : ℕ) : ℝ) •
          telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - k))) =
      (m : ℝ) • ∑ k ∈ Finset.range (m + 1),
        telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - k)) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← add_smul]
    congr 1
    exact_mod_cast show k + (m - k) = m by omega
  have hmu_eq : mu • ((∑ k ∈ Finset.range (m + 1),
        ((k + 1 : ℕ) : ℝ) •
          telegraphMatKCoeff A B mu (k + 1) t (telegraphInitEvol mu M₀ P₀ t (m - k))) -
      (∑ k ∈ Finset.range (m + 1),
        (k : ℝ) • telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - k)))) +
      mu • ((∑ k ∈ Finset.range (m + 1),
        ((m - k + 1 : ℕ) : ℝ) •
          telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - k + 1))) -
      (∑ k ∈ Finset.range (m + 1),
        ((m - k : ℕ) : ℝ) •
          telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - k)))) =
      mu • (((m + 1 : ℕ) : ℝ) •
        (∑ k ∈ Finset.range (m + 1 + 1),
          telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m + 1 - k))) -
        (m : ℝ) •
          (∑ k ∈ Finset.range (m + 1),
            telegraphMatKCoeff A B mu k t (telegraphInitEvol mu M₀ P₀ t (m - k)))) := by
    rw [← smul_add]
    congr 1
    rw [hK1, hK2]
    have halg : ∀ (a b c d : ι → ℝ), (a - b) + (c - d) = (a + c) - (b + d) := fun _ _ _ _ ↦ by abel
    rw [halg, hcomb, hm_sum]
  simp only [add_apply, smul_apply, sub_apply, map_smul, map_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [hA, hB, add_assoc, hmu_eq, telegraphRecover_def]

/-- Coordinatewise `PowerSeries` equivalence between `telegraphMasterOp` and the matrix PGF PDE
`∂_t Z = (A + z B) Z + μ (1 - z) ∂_z Z`. -/
theorem coeff_telegraphPDE_powerSeries_iff (G : TelegraphMatrices ι) (P : ℝ → ℕ → (ι → ℝ))
    (t : ℝ) (m : ℕ) (i : ι) :
    HasDerivAt (fun s ↦ P s m i) (telegraphMasterOp G (P t) m i) t ↔
      HasDerivAt (fun s ↦ PowerSeries.coeff m (PowerSeries.mk fun n ↦ P s n i))
        ((∑ j : ι, PowerSeries.coeff m
            ((PowerSeries.C (G.matA i j) + PowerSeries.X * PowerSeries.C (G.matB i j)) *
              PowerSeries.mk fun n ↦ P t n j)) +
          PowerSeries.coeff m
            (PowerSeries.C G.mu * (1 - PowerSeries.X) *
              PowerSeries.derivative (PowerSeries.mk fun n ↦ P t n i))) t := by
  simp only [PowerSeries.coeff_mk, sub_mul, one_mul, mul_assoc]
  rw [telegraphMasterOp_def]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hAB : (∑ j : ι, PowerSeries.coeff m
      ((PowerSeries.C (G.matA i j) + PowerSeries.X * PowerSeries.C (G.matB i j)) *
        PowerSeries.mk fun n ↦ P t n j)) =
      (∑ j : ι, G.matA i j * P t m j) +
        if 1 ≤ m then ∑ j : ι, G.matB i j * P t (m - 1) j else 0 := by
    simp only [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_assoc]
    rcases m with _ | m
    · simp
    · simp [Finset.sum_add_distrib]
  rw [hAB, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
  rcases m with _ | m
  · rw [PowerSeries.coeff_zero_X_mul]
    simp only [Nat.cast_zero, Pi.zero_apply, add_zero, zero_mul, sub_zero, show ¬(1 ≤ 0) by omega,
      ↓reduceIte, Matrix.mulVec_apply_eq_sum]
    ring_nf
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Matrix.mulVec_apply_eq_sum]
    have heq : (∑ j : ι, G.matA i j * P t (m + 1) j) + ∑ j : ι, G.matB i j * P t m j +
        G.mu * (((m + 1 + 1 : ℕ) : ℝ) * P t (m + 1 + 1) i - ((m + 1 : ℕ) : ℝ) * P t (m + 1) i) =
        (∑ j : ι, G.matA i j * P t (m + 1) j) + (∑ x : ι, G.matB i x * P t m x) +
          G.mu * (P t (m + 1 + 1) i * (((m + 1 : ℕ) : ℝ) + 1) -
            P t (m + 1) i * ((m : ℝ) + 1)) := by
      push_cast; ring
    rw [heq]

end CompositionMultiplierAndMasterEq

end Papers.arxiv_2605_17186

end
