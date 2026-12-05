/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Critical coupling thresholds for tilted Kuramoto-Vicsek models with
   a confining potential", arXiv:2603.18185 (v1), https://arxiv.org/abs/2603.18185. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_18185.LinearisedPerturbation
public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Papers.arxiv_2603_18185.StationaryExpansion
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Sobolev.Circle.Derivative
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
import TauCeti.Analysis.Sobolev.Circle.Rotation

/-!
# Analytic Eigenvalue Branch Continuation Around `(L_0, λ_0, e_1)`

Construction, joint complex analyticity, local uniqueness, symmetries, and exact Taylor jets
(`λ'(0) = 0`, `φ'(0) = φ_1`, `(1/2) λ''(0) = λ_2`) of the simple eigenvalue branch
`(λ(h, γ), φ(h, γ))` of `homogLinearisedOp` bifurcating from `(homogL0, λ_0 = μ_1, e_1)` for
Bertoli, Goddard, and Pavliotis (`arXiv:2603.18185v1`, Section 4.2, `subsec:linearisation-h`,
lines 666–725, and Remark `rem:general-kappa`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.18185».orthogModeOne`: closed hyperplane
  `{φ : CircleSobolev s ℂ // φ.coeff 1 = 0}`.
* `Papers.«arxiv-2603.18185».eigenvalueBranchℂ`, `eigenvecBranchℂ`,
  `eigenvalueBranchℂ_analyticAt`, `eigenvecBranchℂ_analyticAt`, `homogLinearisedOp_eigenpair`:
  complex-analytic continuation of the `n = +1` simple eigenpair `(λ(h, γ), φ(h, γ))` near
  `(0, γ₀)`.
* `Papers.«arxiv-2603.18185».eigenvalueBranchℂ_unique`: local uniqueness of `μ` near `λ_0` for
  which `L_{h, γ} - μ J` has a nontrivial kernel in `CircleSobolev 2 ℂ`.
* `Papers.«arxiv-2603.18185».eigenvalueBranchℂ_zero_h`, `eigenvalueBranchℂ_neg_h`,
  `homogLinearisedOp_conj_eigenpair`: unperturbed value `λ(0, γ) = μ_1`, evenness
  `λ(-h, γ) = λ(h, γ)`, and conjugate `n = -1` eigenpair `(star λ(h, γ), conjSobolev 2 (φ(h, γ)))`
  for real `(h, γ)`.
* `Papers.«arxiv-2603.18185».hasDerivAt_eigenvalueBranchℂ_h_zero`,
  `hasDerivAt_eigenvecBranchℂ_h_zero`, `iteratedDeriv_two_eigenvalueBranchℂ_h_zero`: exact Kato
  derivatives `λ'(0) = 0`, `φ'(0) = φ_1`, and `(1/2) λ''(0) = λ_2`.

## Source correspondence

* `main_draft.tex` (lines 627–725), `arXiv:2603.18185v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter TauCeti
open scoped Topology

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosEigBranch : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Closed mode-1 complement `orthogModeOne` and Fréchet invertibility at `(0, γ₀)` -/

/-- Closed hyperplane `{φ : CircleSobolev s ℂ // φ.coeff 1 = 0}` orthogonal to `e_1`. -/
def orthogModeOne (s : ℝ) : Submodule ℂ (CircleSobolev s ℂ) :=
  LinearMap.ker (CircleSobolev.coeffCLM 1 : CircleSobolev s ℂ →L[ℂ] ℂ).toLinearMap

theorem orthogModeOne_def (s : ℝ) :
    orthogModeOne s =
      LinearMap.ker (CircleSobolev.coeffCLM 1 : CircleSobolev s ℂ →L[ℂ] ℂ).toLinearMap := by
  rfl

@[simp]
theorem mem_orthogModeOne {s : ℝ} {φ : CircleSobolev s ℂ} :
    φ ∈ orthogModeOne s ↔ φ.coeff 1 = 0 := by
  simp [orthogModeOne_def, LinearMap.mem_ker]

private theorem isClosed_orthogModeOne (s : ℝ) :
    IsClosed (orthogModeOne s : Set (CircleSobolev s ℂ)) := by
  rw [orthogModeOne_def]
  exact (CircleSobolev.coeffCLM 1 : CircleSobolev s ℂ →L[ℂ] ℂ).isClosed_ker

local instance instCompleteSpaceOrthogModeOne (s : ℝ) : CompleteSpace (orthogModeOne s) :=
  (isClosed_orthogModeOne s).completeSpace_coe

/-- Weight-ratio bound `weight 2 n ≤ C * ‖μ_n - λ_0‖` for all `n ≠ 1` when `F ≠ 0, Γ ≠ 0`. -/
private theorem exists_resolvent_weight_bound {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, n ≠ 1 →
      CircleSobolev.weight 2 n ≤
        C * ‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀‖ := by
  let lam0 : ℂ := lambda0Perturb F Γ κ γ₀
  have hden_ne : ∀ n : ℤ, n ≠ 1 → homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lam0 ≠ 0 := fun n hn ↦
    sub_ne_zero.mpr (homogL0Eigenvalue_ne_lambda0Perturb hF Γ κ γ₀ hn)
  have hGpos : 0 < |Γ| := abs_pos.mpr hΓ
  let M : ℝ := 4 * (‖lam0‖ + |F| + 1) / |Γ| + 4
  have hM_ge4 : 4 ≤ M := by
    have hnonneg : 0 ≤ 4 * (‖lam0‖ + |F| + 1) / |Γ| := by positivity
    dsimp only [M]
    linarith
  have htail : ∀ n : ℤ, M ≤ |(n : ℝ)| →
      CircleSobolev.weight 2 n ≤
        (8 / |Γ|) * ‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lam0‖ := fun n hbig ↦ by
    have hn_ge2 : (2 : ℝ) ≤ |(n : ℝ)| := le_trans (by linarith) hbig
    have hn0 : n ≠ 0 := by
      intro h0; subst h0
      simp only [Int.cast_zero, abs_zero] at hn_ge2
      linarith
    have hn1 : n ≠ 1 := by
      intro h1; subst h1
      simp only [Int.cast_one, abs_one] at hn_ge2
      linarith
    have hnn1 : n ≠ -1 := by
      intro h1; subst h1
      simp only [Int.cast_neg, Int.cast_one, abs_neg, abs_one] at hn_ge2
      linarith
    have hquad : 2 * (‖lam0‖ + |F| * |(n : ℝ)|) ≤ |Γ| * (n : ℝ) ^ 2 := by
      have hM' : 4 * (‖lam0‖ + |F| + 1) ≤ |Γ| * |(n : ℝ)| := by
        rw [mul_comm |Γ|]
        exact (div_le_iff₀ hGpos).mp (le_trans (by dsimp only [M]; linarith) hbig)
      have h1 : 2 * ‖lam0‖ ≤ (|Γ| * |(n : ℝ)|) * |(n : ℝ)| / 2 := by
        have h1_le : (1 : ℝ) ≤ |(n : ℝ)| := by linarith
        have h4 : 4 * ‖lam0‖ ≤ |Γ| * |(n : ℝ)| := by linarith [abs_nonneg F]
        have hmul : |Γ| * |(n : ℝ)| ≤ (|Γ| * |(n : ℝ)|) * |(n : ℝ)| :=
          le_mul_of_one_le_right (by positivity) h1_le
        linarith
      have h2 : 2 * |F| * |(n : ℝ)| ≤ (|Γ| * |(n : ℝ)|) * |(n : ℝ)| / 2 := by
        have : 4 * |F| ≤ |Γ| * |(n : ℝ)| := by linarith [norm_nonneg lam0]
        nlinarith [abs_nonneg (n : ℝ)]
      nlinarith [sq_abs (n : ℝ)]
    have hlow : |Γ| * (n : ℝ) ^ 2 / 2 ≤ ‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lam0‖ := by
      rw [homogL0Eigenvalue_of_ne F Γ κ (γ₀ : ℂ) hn0 hn1 hnn1]
      have h1 : (-(n : ℂ) ^ 2 * (Γ : ℂ) - Complex.I * (n : ℂ) * (F : ℂ) - lam0) =
          -(n : ℂ) ^ 2 * (Γ : ℂ) - (Complex.I * (n : ℂ) * (F : ℂ) + lam0) := by ring
      rw [h1]
      have hrev := norm_sub_norm_le (-(n : ℂ) ^ 2 * (Γ : ℂ)) (Complex.I * (n : ℂ) * (F : ℂ) + lam0)
      have hn1norm : ‖(-(n : ℂ) ^ 2 * (Γ : ℂ))‖ = |Γ| * (n : ℝ) ^ 2 := by
        rw [norm_mul, norm_neg, norm_pow, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, mul_comm]
      have hn2norm : ‖Complex.I * (n : ℂ) * (F : ℂ) + lam0‖ ≤ |F| * |(n : ℝ)| + ‖lam0‖ := by
        calc ‖Complex.I * (n : ℂ) * (F : ℂ) + lam0‖
            ≤ ‖Complex.I * (n : ℂ) * (F : ℂ)‖ + ‖lam0‖ := norm_add_le _ _
          _ = |F| * |(n : ℝ)| + ‖lam0‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
              Complex.norm_real, Real.norm_eq_abs, mul_comm]
      linarith
    have hw : CircleSobolev.weight 2 n ≤ 4 * (n : ℝ) ^ 2 := by
      rw [CircleSobolev.weight_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hn1_le : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      nlinarith [sq_abs (n : ℝ)]
    calc CircleSobolev.weight 2 n
        ≤ 4 * (n : ℝ) ^ 2 := hw
      _ = (8 / |Γ|) * (|Γ| * (n : ℝ) ^ 2 / 2) := by
          field_simp [hGpos.ne']
          ring
      _ ≤ (8 / |Γ|) * ‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lam0‖ := by gcongr
  let N : ℕ := Nat.ceil M
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let fR : ℤ → ℝ := fun k ↦
    if k = 1 then 1 else CircleSobolev.weight 2 k / ‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) k - lam0‖
  let R : ℝ := S.sup' ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ fR
  refine ⟨max (8 / |Γ|) R, lt_max_of_lt_left (by positivity), fun n hn ↦ ?_⟩
  by_cases hmem : n ∈ S
  · have hle : fR n ≤ R := Finset.le_sup' fR hmem
    simp only [fR, hn, ↓reduceIte] at hle
    have hnp : 0 < ‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lam0‖ := norm_pos_iff.mpr (hden_ne n hn)
    exact ((div_le_iff₀ hnp).mp hle).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnp.le)
  · have hgt : (N : ℝ) < |(n : ℝ)| := by
      have hnot : ¬ (-(N : ℤ) ≤ n ∧ n ≤ (N : ℤ)) := by simpa [S, Finset.mem_Icc] using hmem
      have hNlt : (N : ℤ) < |n| := by
        rcases le_or_gt 0 n with hn_nn | hn_neg
        · rw [abs_of_nonneg hn_nn]; omega
        · rw [abs_of_neg hn_neg]; omega
      exact_mod_cast hNlt
    have hbig : M ≤ |(n : ℝ)| := le_trans (Nat.le_ceil M) hgt.le
    exact (htail n hbig).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- Bounded resolvent multiplier `R_0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 2 ℂ` inverting
`L_0 - λ_0 J` on `orthogModeOne` (with `(R_0 ψ).coeff 1 = 0`). -/
private def mode1Resolvent {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 2 ℂ :=
  let bound := exists_resolvent_weight_bound hF hΓ κ γ₀
  let C : ℝ := bound.choose
  let hC0 : 0 < C := bound.choose_spec.1
  let hC : ∀ n : ℤ, n ≠ 1 →
      CircleSobolev.weight 2 n ≤
        C * ‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀‖ :=
    bound.choose_spec.2
  let mult : ℤ → ℂ := fun n ↦
    if n = 1 then 0 else (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀)⁻¹
  let mkVec : CircleSobolev 0 ℂ → CircleSobolev 2 ℂ := fun ψ ↦
    CircleSobolev.ofℓ2 (s := 2)
      ⟨fun n ↦ CircleSobolev.weight 2 n • (mult n * ψ.coeff n),
        CircleSobolev.memℓp_of_forall_le (a := ψ) (C := C) fun n ↦ by
          rw [CircleSobolev.weight_zero_left, one_mul]
          rcases eq_or_ne n 1 with rfl | hn1
          · simp only [mult, ↓reduceIte, zero_mul, norm_zero, mul_zero]
            exact mul_nonneg hC0.le (norm_nonneg _)
          · simp only [mult, hn1, ↓reduceIte, norm_mul, norm_inv]
            have hdn : 0 < ‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀‖ :=
              norm_pos_iff.mpr (sub_ne_zero.mpr (homogL0Eigenvalue_ne_lambda0Perturb hF Γ κ γ₀ hn1))
            have hle := (div_le_iff₀ hdn).mpr (hC n hn1)
            calc CircleSobolev.weight 2 n *
                  (‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀‖⁻¹ * ‖ψ.coeff n‖)
                = (CircleSobolev.weight 2 n /
                    ‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀‖) *
                    ‖ψ.coeff n‖ := by ring
              _ ≤ C * ‖ψ.coeff n‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)⟩
  have hcoeff : ∀ (ψ : CircleSobolev 0 ℂ) (n : ℤ), (mkVec ψ).coeff n = mult n * ψ.coeff n := by
    intro ψ n
    dsimp only [mkVec]
    rw [CircleSobolev.coeff_ofℓ2]
    change (CircleSobolev.weight (-2) n : ℂ) * ((CircleSobolev.weight 2 n : ℂ) * _) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (CircleSobolev.weight (-2) n),
      CircleSobolev.weight_mul_weight_neg, Complex.ofReal_one, one_mul]
  let Llin : CircleSobolev 0 ℂ →ₗ[ℂ] CircleSobolev 2 ℂ :=
    { toFun := mkVec
      map_add' := fun ψ₁ ψ₂ ↦ CircleSobolev.coeff_injective (funext fun n ↦ by
        simp only [CircleSobolev.coeff_add, Pi.add_apply, hcoeff, mul_add])
      map_smul' := fun c ψ ↦ CircleSobolev.coeff_injective (funext fun n ↦ by
        simp only [CircleSobolev.coeff_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, hcoeff]
        ring) }
  Llin.mkContinuous C fun ψ ↦ by
    refine CircleSobolev.norm_le_of_forall_le (a := ψ) (b := Llin ψ) (C := C) fun n ↦ ?_
    change CircleSobolev.weight 2 n * ‖(mkVec ψ).coeff n‖ ≤
      C * (CircleSobolev.weight 0 n * ‖ψ.coeff n‖)
    rw [hcoeff, CircleSobolev.weight_zero_left, one_mul]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp only [mult, ↓reduceIte, zero_mul, norm_zero, mul_zero]
      exact mul_nonneg hC0.le (norm_nonneg _)
    · simp only [mult, hn1, ↓reduceIte, norm_mul, norm_inv]
      have hdn : 0 < ‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (homogL0Eigenvalue_ne_lambda0Perturb hF Γ κ γ₀ hn1))
      have hle := (div_le_iff₀ hdn).mpr (hC n hn1)
      calc CircleSobolev.weight 2 n *
            (‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀‖⁻¹ * ‖ψ.coeff n‖)
          = (CircleSobolev.weight 2 n /
              ‖homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀‖) * ‖ψ.coeff n‖ := by
            ring
        _ ≤ C * ‖ψ.coeff n‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private theorem coeff_mode1Resolvent {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (ψ : CircleSobolev 0 ℂ) (n : ℤ) :
    (mode1Resolvent hF hΓ κ γ₀ ψ).coeff n =
      if n = 1 then 0
      else (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀)⁻¹ * ψ.coeff n := by
  dsimp only [mode1Resolvent]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, CircleSobolev.coeff_ofℓ2]
  change (CircleSobolev.weight (-2) n : ℂ) * ((CircleSobolev.weight 2 n : ℂ) * _) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (CircleSobolev.weight (-2) n),
    CircleSobolev.weight_mul_weight_neg, Complex.ofReal_one, one_mul]
  by_cases hn1 : n = 1 <;> simp [hn1]

/-- Unperturbed linearised operator `(δμ, δw) ↦ (L_0 - λ_0 J) δw - δμ e_1` as a bounded linear
map from `ℂ × orthogModeOne 2` to `CircleSobolev 0 ℂ`. -/
private def unperturbedJacLin (F Γ κ γ₀ : ℝ) :
    (ℂ × orthogModeOne 2) →L[ℂ] CircleSobolev 0 ℂ :=
  (((homogL0 F Γ κ (γ₀ : ℂ) -
        lambda0Perturb F Γ κ γ₀ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)).comp
      (orthogModeOne 2).subtypeL).comp
    (ContinuousLinearMap.snd ℂ ℂ (orthogModeOne 2))) -
  ((CircleSobolev.single (s := (0 : ℝ)) 1).comp
    (ContinuousLinearMap.fst ℂ ℂ (orthogModeOne 2)))

private theorem unperturbedJacLin_apply (F Γ κ γ₀ : ℝ) (z : ℂ × orthogModeOne 2) :
    unperturbedJacLin F Γ κ γ₀ z =
      (homogL0 F Γ κ (γ₀ : ℂ) (z.2 : CircleSobolev 2 ℂ) -
        lambda0Perturb F Γ κ γ₀ •
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (z.2 : CircleSobolev 2 ℂ)) -
      CircleSobolev.single 1 z.1 := by
  rfl

/-- Bounded explicit inverse of `unperturbedJacLin`, sending `ψ ∈ H⁰` to
`(-ψ.coeff 1, R_0 ψ) ∈ ℂ × orthogModeOne 2`. -/
private def unperturbedJacInv {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    CircleSobolev 0 ℂ →L[ℂ] (ℂ × orthogModeOne 2) :=
  (-CircleSobolev.coeffCLM 1).prod
    ((mode1Resolvent hF hΓ κ γ₀).codRestrict (orthogModeOne 2) fun ψ ↦ by
      simp [coeff_mode1Resolvent])

private theorem unperturbedJacLin_isInvertible {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    (unperturbedJacLin F Γ κ γ₀).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := unperturbedJacInv hF hΓ κ γ₀) ?_ ?_
  · ext1 ψ
    refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, unperturbedJacLin_apply, ContinuousLinearMap.coe_id',
      id_eq]
    dsimp only [unperturbedJacInv]
    rw [ContinuousLinearMap.prod_apply, neg_apply, ContinuousLinearMap.coe_codRestrict_apply,
      CircleSobolev.coeffCLM_apply, CircleSobolev.coeff_sub, CircleSobolev.coeff_sub,
      CircleSobolev.coeff_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      coeff_homogL0, CircleSobolev.coeff_inclusion, coeff_mode1Resolvent,
      CircleSobolev.coeff_single, Pi.single_apply]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · have hne : homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀ ≠ 0 :=
        sub_ne_zero.mpr (homogL0Eigenvalue_ne_lambda0Perturb hF Γ κ γ₀ hn1)
      simp only [hn1, ↓reduceIte, sub_zero]
      calc homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n *
              ((homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀)⁻¹ * ψ.coeff n) -
            lambda0Perturb F Γ κ γ₀ *
              ((homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀)⁻¹ * ψ.coeff n)
          = (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀) *
              (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀)⁻¹ * ψ.coeff n := by
            ring
        _ = ψ.coeff n := by rw [mul_inv_cancel₀ hne, one_mul]
  · refine ContinuousLinearMap.ext fun z ↦ ?_
    rcases z with ⟨μ, w⟩
    have hw1 : (w : CircleSobolev 2 ℂ).coeff 1 = 0 := mem_orthogModeOne.mp w.2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq]
    apply Prod.ext
    · dsimp only [unperturbedJacInv]
      rw [ContinuousLinearMap.prod_apply, neg_apply, CircleSobolev.coeffCLM_apply,
        unperturbedJacLin_apply, CircleSobolev.coeff_sub, CircleSobolev.coeff_sub,
        CircleSobolev.coeff_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        coeff_homogL0, CircleSobolev.coeff_inclusion, hw1, mul_zero,
        CircleSobolev.coeff_single, Pi.single_eq_same]
      ring
    · apply Subtype.ext
      refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
      dsimp only [unperturbedJacInv]
      rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_codRestrict_apply,
        coeff_mode1Resolvent, unperturbedJacLin_apply, CircleSobolev.coeff_sub,
        CircleSobolev.coeff_sub, CircleSobolev.coeff_smul, Pi.sub_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, coeff_homogL0, CircleSobolev.coeff_inclusion,
        CircleSobolev.coeff_single, Pi.single_apply]
      rcases eq_or_ne n 1 with rfl | hn1
      · simp [hw1]
      · have hne : homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀ ≠ 0 :=
          sub_ne_zero.mpr (homogL0Eigenvalue_ne_lambda0Perturb hF Γ κ γ₀ hn1)
        simp only [hn1, ↓reduceIte, sub_zero]
        calc (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀)⁻¹ *
              (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n * (w : CircleSobolev 2 ℂ).coeff n -
                lambda0Perturb F Γ κ γ₀ * (w : CircleSobolev 2 ℂ).coeff n)
            = (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀)⁻¹ *
                (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀) *
                (w : CircleSobolev 2 ℂ).coeff n := by ring
          _ = (w : CircleSobolev 2 ℂ).coeff n := by rw [inv_mul_cancel₀ hne, one_mul]

/-- Nonlinear eigenpair residual map
`((h, γ), (μ, w)) ↦ (L_{h, γ} - μ J)(e_1 + w)` on `(ℂ × ℂ) × (ℂ × orthogModeOne 2) → H⁰`. -/
private def eigenpairResidual (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    (ℂ × ℂ) × (ℂ × orthogModeOne 2) → CircleSobolev 0 ℂ :=
  fun v ↦
    homogLinearisedOp F hF hΓ κ γ₀ v.1
      (CircleSobolev.single 1 1 + (v.2.2 : CircleSobolev 2 ℂ)) -
      v.2.1 • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (CircleSobolev.single 1 1 + (v.2.2 : CircleSobolev 2 ℂ))

private theorem eigenpairResidual_base (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    eigenpairResidual F hF hΓ κ γ₀ ((0, (γ₀ : ℂ)), (lambda0Perturb F Γ κ γ₀, 0)) = 0 := by
  dsimp only [eigenpairResidual]
  have hL0 : homogLinearisedOp F hF hΓ κ γ₀ (0, (γ₀ : ℂ)) = homogL0 F Γ κ (γ₀ : ℂ) :=
    (homogLinearisedOp_zero_h hF hΓ κ γ₀).self_of_nhds
  rw [hL0]
  refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
  simp only [Submodule.coe_zero, add_zero, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff_homogL0, CircleSobolev.coeff_inclusion,
    CircleSobolev.coeff_single, Pi.single_apply, CircleSobolev.coeff_zero, Pi.zero_apply]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [↓reduceIte, mul_one]
    rw [homogL0Eigenvalue_one, lambda0Perturb_def, branchAlphaGen_def]
    push_cast; ring
  · simp [hn1]

private theorem analyticAt_eigenpairResidual {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    AnalyticAt ℂ (eigenpairResidual F hF hΓ κ γ₀)
      ((0, (γ₀ : ℂ)), (lambda0Perturb F Γ κ γ₀, 0)) := by
  let V := (ℂ × ℂ) × (ℂ × orthogModeOne 2)
  let u₀ : V := ((0, (γ₀ : ℂ)), (lambda0Perturb F Γ κ γ₀, 0))
  let evalBilin : (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) →L[ℂ]
      CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    ContinuousLinearMap.id ℂ (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ)
  have hOp : AnalyticAt ℂ (fun v : V ↦ homogLinearisedOp F hF hΓ κ γ₀ v.1) u₀ :=
    (analyticAt_homogLinearisedOp hF hΓ κ γ₀).comp_of_eq
      ((ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × orthogModeOne 2)).analyticAt u₀) rfl
  have hVec : AnalyticAt ℂ (fun v : V ↦
      CircleSobolev.single (s := 2) 1 (1 : ℂ) + (v.2.2 : CircleSobolev 2 ℂ)) u₀ :=
    (analyticAt_const (v := CircleSobolev.single (s := 2) 1 (1 : ℂ))).add
      (((orthogModeOne 2).subtypeL.comp
        ((ContinuousLinearMap.snd ℂ ℂ (orthogModeOne 2)).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × orthogModeOne 2)))).analyticAt u₀)
  have h1 : AnalyticAt ℂ (fun v : V ↦
      homogLinearisedOp F hF hΓ κ γ₀ v.1
        (CircleSobolev.single 1 1 + (v.2.2 : CircleSobolev 2 ℂ))) u₀ :=
    (evalBilin.analyticAt_bilinear _).comp (hOp.prod hVec)
  have hμ : AnalyticAt ℂ (fun v : V ↦ v.2.1) u₀ :=
    ((ContinuousLinearMap.fst ℂ ℂ (orthogModeOne 2)).comp
      (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × orthogModeOne 2))).analyticAt u₀
  have hJVec : AnalyticAt ℂ (fun v : V ↦
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (CircleSobolev.single 1 1 + (v.2.2 : CircleSobolev 2 ℂ))) u₀ :=
    ((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)).analyticAt _).comp hVec
  exact h1.sub (hμ.smul hJVec)

private theorem hasStrictFDerivAt_eigenpairResidual {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    HasStrictFDerivAt (eigenpairResidual F hF hΓ κ γ₀)
      (fderiv ℂ (eigenpairResidual F hF hΓ κ γ₀)
        ((0, (γ₀ : ℂ)), (lambda0Perturb F Γ κ γ₀, 0)))
      ((0, (γ₀ : ℂ)), (lambda0Perturb F Γ κ γ₀, 0)) :=
  (analyticAt_eigenpairResidual hF hΓ κ γ₀).hasStrictFDerivAt

private theorem partialDeriv_eigenpairResidual_eq {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    fderiv ℂ (eigenpairResidual F hF hΓ κ γ₀)
        ((0, (γ₀ : ℂ)), (lambda0Perturb F Γ κ γ₀, 0)) ∘L
      ContinuousLinearMap.inr ℂ (ℂ × ℂ) (ℂ × orthogModeOne 2) =
      unperturbedJacLin F Γ κ γ₀ := by
  let V := (ℂ × ℂ) × (ℂ × orthogModeOne 2)
  let u₀ : V := ((0, (γ₀ : ℂ)), (lambda0Perturb F Γ κ γ₀, 0))
  let lam0 : ℂ := lambda0Perturb F Γ κ γ₀
  have hL0 : homogLinearisedOp F hF hΓ κ γ₀ (0, (γ₀ : ℂ)) = homogL0 F Γ κ (γ₀ : ℂ) :=
    (homogLinearisedOp_zero_h hF hΓ κ γ₀).self_of_nhds
  let g : (ℂ × orthogModeOne 2) → CircleSobolev 0 ℂ :=
    fun z ↦ eigenpairResidual F hF hΓ κ γ₀ ((0, (γ₀ : ℂ)), z)
  have hg1 : HasFDerivAt g
      (fderiv ℂ (eigenpairResidual F hF hΓ κ γ₀) u₀ ∘L
        ContinuousLinearMap.inr ℂ (ℂ × ℂ) (ℂ × orthogModeOne 2)) (lam0, 0) :=
    (analyticAt_eigenpairResidual hF hΓ κ γ₀).differentiableAt.hasFDerivAt.comp (lam0, 0)
      (hasFDerivAt_prodMk_right (0, (γ₀ : ℂ)) (lam0, 0))
  have hg2 : HasFDerivAt g (unperturbedJacLin F Γ κ γ₀) (lam0, 0) := by
    let incl : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
    let wMap : (ℂ × orthogModeOne 2) →L[ℂ] CircleSobolev 2 ℂ :=
      (orthogModeOne 2).subtypeL.comp (ContinuousLinearMap.snd ℂ ℂ (orthogModeOne 2))
    let vec : (ℂ × orthogModeOne 2) → CircleSobolev 2 ℂ :=
      fun z ↦ CircleSobolev.single 1 1 + wMap z
    have hvec : HasFDerivAt vec wMap (lam0, 0) :=
      (hasFDerivAt_const (CircleSobolev.single (s := 2) 1 (1 : ℂ)) _).add wMap.hasFDerivAt
      |>.congr_fderiv (by simp)
    have hL : HasFDerivAt (fun z ↦ homogL0 F Γ κ (γ₀ : ℂ) (vec z))
        ((homogL0 F Γ κ (γ₀ : ℂ)).comp wMap) (lam0, 0) :=
      (homogL0 F Γ κ (γ₀ : ℂ)).hasFDerivAt.comp (lam0, 0) hvec
    have hJ : HasFDerivAt (fun z ↦ incl (vec z)) (incl.comp wMap) (lam0, 0) :=
      incl.hasFDerivAt.comp (lam0, 0) hvec
    have hfst : HasFDerivAt (fun z : ℂ × orthogModeOne 2 ↦ z.1)
        (ContinuousLinearMap.fst ℂ ℂ (orthogModeOne 2)) (lam0, 0) :=
      (ContinuousLinearMap.fst ℂ ℂ (orthogModeOne 2)).hasFDerivAt
    have hsm : HasFDerivAt (fun z : ℂ × orthogModeOne 2 ↦ z.1 • incl (vec z))
        (lam0 • (incl.comp wMap) +
          (ContinuousLinearMap.fst ℂ ℂ (orthogModeOne 2)).smulRight
            (incl (vec (lam0, 0)))) (lam0, 0) :=
      hfst.smul hJ
    have hg_eq : g = fun z ↦ homogL0 F Γ κ (γ₀ : ℂ) (vec z) - z.1 • incl (vec z) := by
      funext z
      dsimp only [g, eigenpairResidual, vec, wMap, incl]
      rw [hL0, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      rfl
    have hvec0 : incl (vec (lam0, 0)) = CircleSobolev.single (s := 0) 1 1 := by
      simp [vec, wMap, incl]
    rw [hg_eq]
    refine (hL.sub hsm).congr_fderiv (ContinuousLinearMap.ext fun ⟨δμ, δw⟩ ↦ ?_)
    simp only [unperturbedJacLin_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, Submodule.subtypeL_apply, hvec0, wMap, incl,
      lam0]
    have hfst_val : ContinuousLinearMap.fst ℂ ℂ (orthogModeOne 2) (δμ, δw) = δμ := rfl
    have hsnd_val : ContinuousLinearMap.snd ℂ ℂ (orthogModeOne 2) (δμ, δw) = δw := rfl
    have hsing : δμ • CircleSobolev.single (s := (0 : ℝ)) 1 (1 : ℂ) =
        CircleSobolev.single (s := (0 : ℝ)) 1 δμ := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hfst_val, hsnd_val, hsing]
    abel
  exact hg1.unique hg2

private theorem partialDeriv_eigenpairResidual_isInvertible {F : ℝ} (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    (fderiv ℂ (eigenpairResidual F hF hΓ κ γ₀)
        ((0, (γ₀ : ℂ)), (lambda0Perturb F Γ κ γ₀, 0)) ∘L
      ContinuousLinearMap.inr ℂ (ℂ × ℂ) (ℂ × orthogModeOne 2)).IsInvertible := by
  rw [partialDeriv_eigenpairResidual_eq hF hΓ κ γ₀]
  exact unperturbedJacLin_isInvertible hF hΓ κ γ₀

/-! ### Part 2: Analytic simple eigenvalue & eigenvector branch `(λ(h, γ), φ(h, γ))` -/

/-- Jointly complex-analytic continuation `(h, γ) ↦ (λ(h, γ), φ_⊥(h, γ))` solving
`(L_{h, γ} - λ(h, γ) J)(e_1 + φ_⊥(h, γ)) = 0` near `(0, γ₀)`. -/
private def eigPairBranchℂ {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ℂ × ℂ → ℂ × orthogModeOne 2 :=
  HasStrictFDerivAt.implicitFunctionOfProdDomain
    (hasStrictFDerivAt_eigenpairResidual hF hΓ κ γ₀)
    (partialDeriv_eigenpairResidual_isInvertible hF hΓ κ γ₀)

/-- Simple eigenvalue branch `λ(h, γ)` bifurcating from `λ_0 = α_0 - i F` at `(0, γ₀)`. -/
def eigenvalueBranchℂ {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) (p : ℂ × ℂ) : ℂ :=
  (eigPairBranchℂ hF hΓ κ γ₀ p).1

/-- Orthogonal eigenvector correction `φ_⊥(h, γ) ∈ orthogModeOne 2` along the branch. -/
def eigenvecPerpBranchℂ {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) : orthogModeOne 2 :=
  (eigPairBranchℂ hF hΓ κ γ₀ p).2

/-- Normalized eigenvector branch `φ(h, γ) = e_1 + φ_⊥(h, γ) ∈ CircleSobolev 2 ℂ` (with
`φ.coeff 1 = 1` identically). -/
def eigenvecBranchℂ {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) : CircleSobolev 2 ℂ :=
  CircleSobolev.single 1 1 + (eigenvecPerpBranchℂ hF hΓ κ γ₀ p : CircleSobolev 2 ℂ)

@[simp]
theorem coeff_one_eigenvecBranchℂ {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) :
    (eigenvecBranchℂ hF hΓ κ γ₀ p).coeff 1 = 1 := by
  have h1 : ((eigenvecPerpBranchℂ hF hΓ κ γ₀ p : CircleSobolev 2 ℂ).coeff 1) = 0 :=
    mem_orthogModeOne.mp (eigenvecPerpBranchℂ hF hΓ κ γ₀ p).2
  rw [eigenvecBranchℂ, CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_single,
    Pi.single_eq_same, h1, add_zero]

private theorem eigPairBranchℂ_analyticAt {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    AnalyticAt ℂ (eigPairBranchℂ hF hΓ κ γ₀) (0, (γ₀ : ℂ)) :=
  HasStrictFDerivAt.analyticAt_implicitFunctionOfProdDomain
    (hasStrictFDerivAt_eigenpairResidual hF hΓ κ γ₀)
    (partialDeriv_eigenpairResidual_isInvertible hF hΓ κ γ₀)
    (analyticAt_eigenpairResidual hF hΓ κ γ₀)

/-- Joint complex analyticity of the eigenvalue branch `(h, γ) ↦ λ(h, γ)` at `(0, γ₀)`. -/
theorem eigenvalueBranchℂ_analyticAt {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    AnalyticAt ℂ (eigenvalueBranchℂ hF hΓ κ γ₀) (0, (γ₀ : ℂ)) :=
  (ContinuousLinearMap.fst ℂ ℂ (orthogModeOne 2)).analyticAt _ |>.comp
    (eigPairBranchℂ_analyticAt hF hΓ κ γ₀)

/-- Joint complex analyticity of the eigenvector branch `(h, γ) ↦ φ(h, γ)` at `(0, γ₀)`. -/
theorem eigenvecBranchℂ_analyticAt {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    AnalyticAt ℂ (eigenvecBranchℂ hF hΓ κ γ₀) (0, (γ₀ : ℂ)) :=
  (analyticAt_const (v := CircleSobolev.single (s := 2) 1 (1 : ℂ))).add
    (((orthogModeOne 2).subtypeL.comp
      (ContinuousLinearMap.snd ℂ ℂ (orthogModeOne 2))).analyticAt _ |>.comp
        (eigPairBranchℂ_analyticAt hF hΓ κ γ₀))

theorem eigenvalueBranchℂ_base {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    eigenvalueBranchℂ hF hΓ κ γ₀ (0, (γ₀ : ℂ)) = lambda0Perturb F Γ κ γ₀ := by
  have hbase : eigPairBranchℂ hF hΓ κ γ₀ (0, (γ₀ : ℂ)) = (lambda0Perturb F Γ κ γ₀, 0) :=
    eq_of_tendsto_nhds (HasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
      (hasStrictFDerivAt_eigenpairResidual hF hΓ κ γ₀)
      (partialDeriv_eigenpairResidual_isInvertible hF hΓ κ γ₀))
  exact congrArg Prod.fst hbase

theorem eigenvecBranchℂ_base {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    eigenvecBranchℂ hF hΓ κ γ₀ (0, (γ₀ : ℂ)) = CircleSobolev.single 1 1 := by
  have hbase : eigPairBranchℂ hF hΓ κ γ₀ (0, (γ₀ : ℂ)) = (lambda0Perturb F Γ κ γ₀, 0) :=
    eq_of_tendsto_nhds (HasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
      (hasStrictFDerivAt_eigenpairResidual hF hΓ κ γ₀)
      (partialDeriv_eigenpairResidual_isInvertible hF hΓ κ γ₀))
  rw [eigenvecBranchℂ, eigenvecPerpBranchℂ, hbase]
  simp

/-- Eigenpair equation `L_{h, γ} φ(h, γ) = λ(h, γ) • J φ(h, γ)` for `(h, γ)` near `(0, γ₀)`. -/
theorem homogLinearisedOp_eigenpair {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)),
      homogLinearisedOp F hF hΓ κ γ₀ p (eigenvecBranchℂ hF hΓ κ γ₀ p) =
        eigenvalueBranchℂ hF hΓ κ γ₀ p •
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (eigenvecBranchℂ hF hΓ κ γ₀ p) := by
  have hev := HasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
    (hasStrictFDerivAt_eigenpairResidual hF hΓ κ γ₀)
    (partialDeriv_eigenpairResidual_isInvertible hF hΓ κ γ₀)
  rw [eigenpairResidual_base] at hev
  filter_upwards [hev] with p hp
  exact sub_eq_zero.mp hp

private theorem eigPairBranchℂ_eventually_eq_iff {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ v : (ℂ × ℂ) × (ℂ × orthogModeOne 2) in
      𝓝 ((0, (γ₀ : ℂ)), (lambda0Perturb F Γ κ γ₀, 0)),
      eigenpairResidual F hF hΓ κ γ₀ v = 0 ↔ eigPairBranchℂ hF hΓ κ γ₀ v.1 = v.2 := by
  have hev := HasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain
    (hasStrictFDerivAt_eigenpairResidual hF hΓ κ γ₀)
    (partialDeriv_eigenpairResidual_isInvertible hF hΓ κ γ₀)
  rw [eigenpairResidual_base] at hev
  exact hev

/-- Local uniqueness on normalized eigenpairs: near `p = (0, γ₀)`, `μ = λ_0`, and `φ = e_1` with
`φ.coeff 1 = 1`, any eigenpair `(μ, φ)` of `L_p` must satisfy `μ = λ(p)` and `φ = φ(p)`. -/
theorem eigPairBranchℂ_unique_normalized {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∃ δ > 0, ∀ {p : ℂ × ℂ} {μ : ℂ} {φ : CircleSobolev 2 ℂ},
      dist p (0, (γ₀ : ℂ)) < δ →
      dist μ (lambda0Perturb F Γ κ γ₀) < δ →
      dist φ (CircleSobolev.single 1 1) < δ →
      φ.coeff 1 = 1 →
      homogLinearisedOp F hF hΓ κ γ₀ p φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ →
      μ = eigenvalueBranchℂ hF hΓ κ γ₀ p ∧ φ = eigenvecBranchℂ hF hΓ κ γ₀ p := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp (eigPairBranchℂ_eventually_eq_iff hF hΓ κ γ₀)
  refine ⟨δ, hδ, ?_⟩
  intro p μ φ hp hμ hφ hcoeff1 heig
  let w : orthogModeOne 2 :=
    ⟨φ - CircleSobolev.single 1 1, by
      rw [mem_orthogModeOne, CircleSobolev.coeff_sub, Pi.sub_apply, hcoeff1,
        CircleSobolev.coeff_single, Pi.single_eq_same, sub_self]⟩
  have hw_dist : dist w (0 : orthogModeOne 2) < δ := by
    change dist (φ - CircleSobolev.single 1 1) 0 < δ
    simpa [dist_eq_norm] using hφ
  have hdist : dist (p, (μ, w)) ((0, (γ₀ : ℂ)), (lambda0Perturb F Γ κ γ₀, (0 : orthogModeOne 2))) <
      δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt hp (max_lt hμ hw_dist)
  have hres0 : eigenpairResidual F hF hΓ κ γ₀ (p, (μ, w)) = 0 := by
    dsimp only [eigenpairResidual, w]
    have hsum : CircleSobolev.single (s := 2) 1 (1 : ℂ) + (φ - CircleSobolev.single 1 1) = φ := by
      abel
    rw [hsum, heig, sub_self]
  have heq := (hball hdist).mp hres0
  have hfst := congrArg Prod.fst heq
  have hsnd := congrArg (fun z : ℂ × orthogModeOne 2 ↦ (z.2 : CircleSobolev 2 ℂ)) heq
  refine ⟨hfst.symm, ?_⟩
  rw [eigenvecBranchℂ, eigenvecPerpBranchℂ, hsnd]
  dsimp only [w]
  abel

/-- Invertibility of `(L_p - μ J)|_{orthogModeOne 2}` into `orthogModeOne 0` at
`((0, γ₀), λ_0)`. -/
private def baseCompressedOp (F Γ κ γ₀ : ℝ) :
    orthogModeOne 2 →L[ℂ] orthogModeOne 0 :=
  ((homogL0 F Γ κ (γ₀ : ℂ) -
        lambda0Perturb F Γ κ γ₀ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)).comp
      (orthogModeOne 2).subtypeL).codRestrict (orthogModeOne 0) fun w ↦ by
    rw [mem_orthogModeOne, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      sub_apply, smul_apply, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff_homogL0, CircleSobolev.coeff_inclusion,
      mem_orthogModeOne.mp w.2, mul_zero]
    ring

private theorem baseCompressedOp_isInvertible {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    (baseCompressedOp F Γ κ γ₀).IsInvertible := by
  let inv : orthogModeOne 0 →L[ℂ] orthogModeOne 2 :=
    ((mode1Resolvent hF hΓ κ γ₀).comp (orthogModeOne 0).subtypeL).codRestrict
      (orthogModeOne 2) fun ψ ↦ by
        rw [mem_orthogModeOne, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
          coeff_mode1Resolvent]
        simp
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := inv) ?_ ?_
  · ext1 ψ
    apply Subtype.ext
    refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq]
    dsimp only [baseCompressedOp, inv]
    rw [ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, coeff_homogL0, CircleSobolev.coeff_inclusion,
      coeff_mode1Resolvent]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [mem_orthogModeOne.mp ψ.2]
    · have hne : homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀ ≠ 0 :=
        sub_ne_zero.mpr (homogL0Eigenvalue_ne_lambda0Perturb hF Γ κ γ₀ hn1)
      simp only [hn1, ↓reduceIte]
      calc homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n *
              ((homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀)⁻¹ *
                (ψ : CircleSobolev 0 ℂ).coeff n) -
            lambda0Perturb F Γ κ γ₀ *
              ((homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀)⁻¹ *
                (ψ : CircleSobolev 0 ℂ).coeff n)
          = (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀) *
              (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀)⁻¹ *
              (ψ : CircleSobolev 0 ℂ).coeff n := by ring
        _ = (ψ : CircleSobolev 0 ℂ).coeff n := by rw [mul_inv_cancel₀ hne, one_mul]
  · ext1 w
    apply Subtype.ext
    refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq]
    dsimp only [baseCompressedOp, inv]
    rw [ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, ContinuousLinearMap.coe_codRestrict_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, FunLike.coe_sub,
      FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, coeff_mode1Resolvent,
      CircleSobolev.coeff_sub, CircleSobolev.coeff_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, coeff_homogL0, CircleSobolev.coeff_inclusion]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [mem_orthogModeOne.mp w.2]
    · have hne : homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀ ≠ 0 :=
        sub_ne_zero.mpr (homogL0Eigenvalue_ne_lambda0Perturb hF Γ κ γ₀ hn1)
      simp only [hn1, ↓reduceIte]
      calc (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀)⁻¹ *
            (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n * (w : CircleSobolev 2 ℂ).coeff n -
              lambda0Perturb F Γ κ γ₀ * (w : CircleSobolev 2 ℂ).coeff n)
          = (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀)⁻¹ *
              (homogL0Eigenvalue F Γ κ (γ₀ : ℂ) n - lambda0Perturb F Γ κ γ₀) *
              (w : CircleSobolev 2 ℂ).coeff n := by ring
        _ = (w : CircleSobolev 2 ℂ).coeff n := by rw [inv_mul_cancel₀ hne, one_mul]

/-- Local spectral uniqueness (Kato simplicity of the `n = +1` eigenvalue): near `(p, μ) =
((0, γ₀), λ_0)`, if `L_p φ = μ J φ` for any nonzero `φ ∈ CircleSobolev 2 ℂ`, then `φ.coeff 1 ≠ 0`
and `μ = eigenvalueBranchℂ F hF hΓ κ γ₀ p` (and `φ = (φ.coeff 1) • eigenvecBranchℂ ... p`). -/
theorem eigenvalueBranchℂ_unique {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∃ δ > 0, ∀ {p : ℂ × ℂ} {μ : ℂ} {φ : CircleSobolev 2 ℂ},
      dist p (0, (γ₀ : ℂ)) < δ →
      dist μ (lambda0Perturb F Γ κ γ₀) < δ →
      φ ≠ 0 →
      homogLinearisedOp F hF hΓ κ γ₀ p φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ →
      μ = eigenvalueBranchℂ hF hΓ κ γ₀ p ∧
        φ = φ.coeff 1 • eigenvecBranchℂ hF hΓ κ γ₀ p := by
  let P₁ : CircleSobolev 0 ℂ →L[ℂ] orthogModeOne 0 :=
    (ContinuousLinearMap.id ℂ (CircleSobolev 0 ℂ) -
      (CircleSobolev.single (s := 0) 1).comp (CircleSobolev.coeffCLM 1)).codRestrict
        (orthogModeOne 0) fun ψ ↦ by
      rw [mem_orthogModeOne, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, CircleSobolev.coeffCLM_apply, CircleSobolev.coeff_sub,
        Pi.sub_apply, CircleSobolev.coeff_single, Pi.single_eq_same, sub_self]
  let A : (ℂ × ℂ) × ℂ → (orthogModeOne 2 →L[ℂ] orthogModeOne 0) := fun q ↦
    P₁.comp ((homogLinearisedOp F hF hΓ κ γ₀ q.1 -
      q.2 • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)).comp (orthogModeOne 2).subtypeL)
  let q₀ : (ℂ × ℂ) × ℂ := ((0, (γ₀ : ℂ)), lambda0Perturb F Γ κ γ₀)
  have hA0 : A q₀ = baseCompressedOp F Γ κ γ₀ := by
    ext1 w
    apply Subtype.ext
    have hL0 : homogLinearisedOp F hF hΓ κ γ₀ (0, (γ₀ : ℂ)) = homogL0 F Γ κ (γ₀ : ℂ) :=
      (homogLinearisedOp_zero_h hF hΓ κ γ₀).self_of_nhds
    dsimp only [A, P₁, q₀, baseCompressedOp]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_codRestrict_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, CircleSobolev.coeffCLM_apply, sub_apply, smul_apply, hL0]
    have hc1 : (homogL0 F Γ κ (γ₀ : ℂ) (w : CircleSobolev 2 ℂ) -
        lambda0Perturb F Γ κ γ₀ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (w : CircleSobolev 2 ℂ)).coeff 1 = 0 := by
      have hw1 : (w : CircleSobolev 2 ℂ).coeff 1 = 0 := mem_orthogModeOne.mp w.2
      simp [CircleSobolev.coeff_sub, CircleSobolev.coeff_smul, coeff_homogL0,
        CircleSobolev.coeff_inclusion, hw1]
    rw [hc1, map_zero, sub_zero, sub_apply, smul_apply]
  have hA_cont : ContinuousAt A q₀ := by
    let postP₁ : (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) →L[ℂ]
        (orthogModeOne 2 →L[ℂ] orthogModeOne 0) :=
      ((ContinuousLinearMap.compL ℂ (orthogModeOne 2) (CircleSobolev 0 ℂ)
        (orthogModeOne 0)) P₁).comp
        ((ContinuousLinearMap.compL ℂ (orthogModeOne 2) (CircleSobolev 2 ℂ)
          (CircleSobolev 0 ℂ)).flip (orthogModeOne 2).subtypeL)
    have hfst : Tendsto (fun q : (ℂ × ℂ) × ℂ ↦ q.1) (𝓝 q₀) (𝓝 (0, (γ₀ : ℂ))) :=
      (continuousAt_fst : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦ q.1) q₀).tendsto
    have hsnd : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦ q.2) q₀ := continuousAt_snd
    have hOp_cont : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦
        homogLinearisedOp F hF hΓ κ γ₀ q.1 -
          q.2 • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)) q₀ :=
      ((analyticAt_homogLinearisedOp hF hΓ κ γ₀).continuousAt.tendsto.comp hfst).sub
        (hsnd.smul continuousAt_const)
    exact postP₁.continuous.continuousAt.comp hOp_cont
  obtain ⟨B, hB⟩ := baseCompressedOp_isInvertible hF hΓ κ γ₀
  let Binv : orthogModeOne 0 →L[ℂ] orthogModeOne 2 := B.symm
  have hcomp_cont : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦ Binv.comp (A q)) q₀ :=
    ((ContinuousLinearMap.compL ℂ (orthogModeOne 2) (orthogModeOne 0)
      (orthogModeOne 2)) Binv).continuous.continuousAt.comp hA_cont
  have hcomp0 : Binv.comp (A q₀) = 1 := by
    rw [hA0, ← hB]
    ext1 w
    simp [Binv]
  have hunit : ∀ᶠ q in 𝓝 q₀, IsUnit (Binv.comp (A q)) := by
    have hmem : {u : orthogModeOne 2 →L[ℂ] orthogModeOne 2 | IsUnit u} ∈
        𝓝 (1 : orthogModeOne 2 →L[ℂ] orthogModeOne 2) :=
      Units.isOpen.mem_nhds isUnit_one
    rw [← hcomp0] at hmem
    exact hcomp_cont.preimage_mem_nhds hmem
  let rhs : (ℂ × ℂ) × ℂ → orthogModeOne 0 := fun q ↦
    -P₁ (homogLinearisedOp F hF hΓ κ γ₀ q.1 (CircleSobolev.single 1 1) -
      q.2 • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (CircleSobolev.single 1 1))
  have hrhs0 : rhs q₀ = 0 := by
    apply Subtype.ext
    have hL0 : homogLinearisedOp F hF hΓ κ γ₀ (0, (γ₀ : ℂ)) = homogL0 F Γ κ (γ₀ : ℂ) :=
      (homogLinearisedOp_zero_h hF hΓ κ γ₀).self_of_nhds
    dsimp only [rhs, P₁, q₀]
    rw [Submodule.coe_neg, Submodule.coe_zero, ContinuousLinearMap.coe_codRestrict_apply,
      neg_eq_zero, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      CircleSobolev.coeffCLM_apply, hL0]
    refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
    simp only [CircleSobolev.coeff_sub, CircleSobolev.coeff_smul, CircleSobolev.coeff_single,
      CircleSobolev.coeff_inclusion, CircleSobolev.coeff_zero, coeff_homogL0, Pi.sub_apply,
      Pi.smul_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp only [↓reduceIte, mul_one]
      rw [homogL0Eigenvalue_one, lambda0Perturb_def, branchAlphaGen_def]
      push_cast; ring
    · simp [hn1]
  have hrhs_cont : ContinuousAt rhs q₀ := by
    have hfst : Tendsto (fun q : (ℂ × ℂ) × ℂ ↦ q.1) (𝓝 q₀) (𝓝 (0, (γ₀ : ℂ))) :=
      (continuousAt_fst : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦ q.1) q₀).tendsto
    have hsnd : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦ q.2) q₀ := continuousAt_snd
    have hOp_cont : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦
        homogLinearisedOp F hF hΓ κ γ₀ q.1 (CircleSobolev.single (s := 2) 1 (1 : ℂ)) -
          q.2 • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (CircleSobolev.single (s := 2) 1 (1 : ℂ))) q₀ := by
      have h1 : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦
          homogLinearisedOp F hF hΓ κ γ₀ q.1 (CircleSobolev.single (s := 2) 1 (1 : ℂ))) q₀ :=
        ((ContinuousLinearMap.apply ℂ (CircleSobolev 0 ℂ)
          (CircleSobolev.single (s := 2) 1 (1 : ℂ))).continuous.continuousAt.tendsto.comp
            ((analyticAt_homogLinearisedOp hF hΓ κ γ₀).continuousAt.tendsto.comp hfst))
      have h2 : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦
          q.2 • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (CircleSobolev.single (s := 2) 1 (1 : ℂ))) q₀ :=
        hsnd.smul continuousAt_const
      exact h1.sub h2
    exact (-P₁).continuous.continuousAt.comp hOp_cont
  have hinv_cont : ContinuousAt
      (fun q : (ℂ × ℂ) × ℂ ↦ (Ring.inverse (Binv.comp (A q))).comp Binv) q₀ := by
    have hrinv : ContinuousAt (Ring.inverse : (orthogModeOne 2 →L[ℂ] orthogModeOne 2) → _)
        (Binv.comp (A q₀)) := by
      rw [hcomp0]
      exact NormedRing.inverse_continuousAt (1 : (orthogModeOne 2 →L[ℂ] orthogModeOne 2)ˣ)
    have hcomp_inv : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦ Ring.inverse (Binv.comp (A q))) q₀ :=
      ContinuousAt.comp (g := Ring.inverse) (f := fun q : (ℂ × ℂ) × ℂ ↦ Binv.comp (A q))
        hrinv hcomp_cont
    exact ((ContinuousLinearMap.compL ℂ (orthogModeOne 0) (orthogModeOne 2)
      (orthogModeOne 2)).flip Binv).continuous.continuousAt.comp hcomp_inv
  have hsol_tend : Tendsto (fun q : (ℂ × ℂ) × ℂ ↦
      ((Ring.inverse (Binv.comp (A q))).comp Binv) (rhs q)) (𝓝 q₀) (𝓝 0) := by
    have ht : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦
        ((Ring.inverse (Binv.comp (A q))).comp Binv) (rhs q)) q₀ :=
      hinv_cont.clm_apply hrhs_cont
    simpa [hrhs0, map_zero] using ht.tendsto
  obtain ⟨δ₀, hδ₀, hnorm⟩ := eigPairBranchℂ_unique_normalized hF hΓ κ γ₀
  have hball_w : ∀ᶠ q in 𝓝 q₀,
      ‖((Ring.inverse (Binv.comp (A q))).comp Binv) (rhs q)‖ < δ₀ := by
    filter_upwards [hsol_tend.eventually (Metric.ball_mem_nhds (0 : orthogModeOne 2) hδ₀)] with q hq
    simpa [Metric.mem_ball, dist_zero_right] using hq
  obtain ⟨δ₁, hδ₁, hfilt⟩ := Metric.eventually_nhds_iff.mp (hunit.and hball_w)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  intro p μ φ hp hμ hφ heig
  have hqdist : dist (p, μ) q₀ < δ₁ := by
    rw [Prod.dist_eq]
    exact max_lt (hp.trans_le (min_le_right _ _)) (hμ.trans_le (min_le_right _ _))
  obtain ⟨hqunit, hqbound⟩ := hfilt hqdist
  have hc1_ne : φ.coeff 1 ≠ 0 := by
    intro hc1
    let wφ : orthogModeOne 2 := ⟨φ, mem_orthogModeOne.mpr hc1⟩
    have hAw : A (p, μ) wφ = 0 := by
      apply Subtype.ext
      dsimp only [A]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, sub_apply, smul_apply]
      change P₁ (homogLinearisedOp F hF hΓ κ γ₀ p φ -
          μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ) = (0 : orthogModeOne 0).1
      rw [heig, sub_self, map_zero, Submodule.coe_zero]
    have hcompw : Binv.comp (A (p, μ)) wφ = 0 := by
      simp [ContinuousLinearMap.comp_apply, hAw]
    have hw0 : wφ = 0 :=
      (ContinuousLinearMap.isUnit_iff_bijective.mp hqunit).1 (by simpa using hcompw)
    exact hφ (congrArg Subtype.val hw0)
  let c : ℂ := φ.coeff 1
  let ψ : CircleSobolev 2 ℂ := c⁻¹ • φ
  have hψc1 : ψ.coeff 1 = 1 := by
    simp only [ψ, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, c]
    exact inv_mul_cancel₀ hc1_ne
  have hψeig : homogLinearisedOp F hF hΓ κ γ₀ p ψ =
      μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ψ := by
    simp only [ψ, map_smul, heig, smul_comm c⁻¹ μ]
  let w : orthogModeOne 2 := ⟨ψ - CircleSobolev.single 1 1, by
    rw [mem_orthogModeOne, CircleSobolev.coeff_sub, Pi.sub_apply, hψc1, CircleSobolev.coeff_single,
      Pi.single_eq_same, sub_self]⟩
  have hAw_rhs : A (p, μ) w = rhs (p, μ) := by
    apply Subtype.ext
    dsimp only [A, rhs, w]
    have hres : homogLinearisedOp F hF hΓ κ γ₀ p ψ -
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ψ = 0 := sub_eq_zero.mpr hψeig
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, sub_apply, smul_apply]
    have hsub_eq : homogLinearisedOp F hF hΓ κ γ₀ p (ψ - CircleSobolev.single 1 1) -
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (ψ - CircleSobolev.single 1 1) =
        -(homogLinearisedOp F hF hΓ κ γ₀ p (CircleSobolev.single 1 1) -
          μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (CircleSobolev.single 1 1)) := by
      rw [map_sub, map_sub, smul_sub]
      calc (homogLinearisedOp F hF hΓ κ γ₀ p ψ -
              homogLinearisedOp F hF hΓ κ γ₀ p (CircleSobolev.single 1 1)) -
            (μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ψ -
              μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
                (CircleSobolev.single 1 1))
          = (homogLinearisedOp F hF hΓ κ γ₀ p ψ -
              μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ψ) -
            (homogLinearisedOp F hF hΓ κ γ₀ p (CircleSobolev.single 1 1) -
              μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
                (CircleSobolev.single 1 1)) := by
            abel
        _ = -(homogLinearisedOp F hF hΓ κ γ₀ p (CircleSobolev.single 1 1) -
              μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
                (CircleSobolev.single 1 1)) := by
            rw [hres, zero_sub]
    rw [hsub_eq, map_neg, Submodule.coe_neg]
  have hw_sol : w = ((Ring.inverse (Binv.comp (A (p, μ)))).comp Binv) (rhs (p, μ)) := by
    rw [← hAw_rhs, ContinuousLinearMap.comp_apply]
    change w = Ring.inverse (Binv.comp (A (p, μ))) ((Binv.comp (A (p, μ))) w)
    obtain ⟨u, hu⟩ := hqunit
    rw [← hu, Ring.inverse_unit]
    have hmul : (u⁻¹ : (orthogModeOne 2 →L[ℂ] orthogModeOne 2)ˣ).1
        ((u : (orthogModeOne 2 →L[ℂ] orthogModeOne 2)ˣ).1 w) = w := by
      have h1 : (u⁻¹ * u : (orthogModeOne 2 →L[ℂ] orthogModeOne 2)ˣ) = 1 := inv_mul_cancel u
      have h2 := congrArg (fun x : (orthogModeOne 2 →L[ℂ] orthogModeOne 2)ˣ ↦ x.1 w) h1
      simpa only [Units.val_mul, mul_apply_eq_comp, Units.val_one, one_apply_eq_self] using h2
    exact hmul.symm
  have hdist_ψ : dist ψ (CircleSobolev.single 1 1) < δ₀ := by
    have hnrm : ‖ψ - CircleSobolev.single 1 1‖ = ‖w‖ := rfl
    rw [dist_eq_norm, hnrm, hw_sol]
    exact hqbound
  have ⟨hμeq, hψeq⟩ := hnorm (hp.trans_le (min_le_left _ _)) (hμ.trans_le (min_le_left _ _))
    hdist_ψ hψc1 hψeig
  refine ⟨hμeq, ?_⟩
  rw [← hψeq]
  change φ = c • (c⁻¹ • φ)
  rw [smul_smul, mul_inv_cancel₀ hc1_ne, one_smul]

/-! ### Part 3: Unperturbed value, `h ↦ -h` evenness, and complex conjugation symmetry -/

/-- For `h = 0` and `γ` near `γ₀`, `λ(0, γ) = μ₁ = (γ κ / 2 - Γ) - i F` and `φ(0, γ) = e₁`. -/
theorem eigenvalueBranchℂ_zero_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℂ in 𝓝 (γ₀ : ℂ),
      eigenvalueBranchℂ hF hΓ κ γ₀ (0, γ) = homogL0Eigenvalue F Γ κ γ 1 ∧
      eigenvecBranchℂ hF hΓ κ γ₀ (0, γ) = CircleSobolev.single 1 1 := by
  obtain ⟨δ, hδ, huniq⟩ := eigPairBranchℂ_unique_normalized hF hΓ κ γ₀
  have hL0 := homogLinearisedOp_zero_h hF hΓ κ γ₀
  have hcont : ContinuousAt (fun γ : ℂ ↦ homogL0Eigenvalue F Γ κ γ 1) (γ₀ : ℂ) := by
    simp only [homogL0Eigenvalue_one]
    fun_prop
  have hball_μ : ∀ᶠ γ : ℂ in 𝓝 (γ₀ : ℂ),
      dist (homogL0Eigenvalue F Γ κ γ 1) (lambda0Perturb F Γ κ γ₀) < δ :=
    ((homogL0Eigenvalue_one_ofReal F Γ κ γ₀ ▸ hcont.tendsto).eventually
      (Metric.ball_mem_nhds (lambda0Perturb F Γ κ γ₀) hδ))
  have hball_γ : ∀ᶠ γ : ℂ in 𝓝 (γ₀ : ℂ), dist ((0 : ℂ), γ) (0, (γ₀ : ℂ)) < δ := by
    have hc : ContinuousAt (fun γ : ℂ ↦ ((0 : ℂ), γ)) (γ₀ : ℂ) :=
      continuousAt_const.prodMk continuousAt_id
    exact hc.tendsto.eventually (Metric.ball_mem_nhds (0, (γ₀ : ℂ)) hδ)
  filter_upwards [hL0, hball_μ, hball_γ] with γ hLγ hμd hγd
  have heig : homogLinearisedOp F hF hΓ κ γ₀ (0, γ) (CircleSobolev.single 1 1) =
      homogL0Eigenvalue F Γ κ γ 1 •
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (CircleSobolev.single 1 1) := by
    rw [hLγ, homogL0_single, mul_one, CircleSobolev.inclusion_single]
    refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
    simp only [CircleSobolev.coeff_single, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · simp [hn1]
  have ⟨h1, h2⟩ := huniq hγd hμd (by simpa using hδ)
    (by simp [CircleSobolev.coeff_single]) heig
  exact ⟨h1.symm, h2.symm⟩

/-- Reflection symmetry `h ↦ -h` near `(0, γ₀)`:
`λ(-h, γ) = λ(h, γ)` and `φ(-h, γ) = -R_π(φ(h, γ))`. -/
theorem eigenvalueBranchℂ_neg_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)),
      eigenvalueBranchℂ hF hΓ κ γ₀ (-p.1, p.2) = eigenvalueBranchℂ hF hΓ κ γ₀ p ∧
      eigenvecBranchℂ hF hΓ κ γ₀ (-p.1, p.2) =
        -(CircleSobolev.rotate (π : AddCircle (2 * π)) (eigenvecBranchℂ hF hΓ κ γ₀ p)) := by
  obtain ⟨δ, hδ, huniq⟩ := eigPairBranchℂ_unique_normalized hF hΓ κ γ₀
  have hp_neg : Tendsto (fun p : ℂ × ℂ ↦ (-p.1, p.2)) (𝓝 (0, (γ₀ : ℂ))) (𝓝 (0, (γ₀ : ℂ))) := by
    have hc : ContinuousAt (fun p : ℂ × ℂ ↦ (-p.1, p.2)) (0, (γ₀ : ℂ)) :=
      continuousAt_fst.neg.prodMk continuousAt_snd
    simpa using hc.tendsto
  have hLam_cont := (eigenvalueBranchℂ_analyticAt hF hΓ κ γ₀).continuousAt
  have hφ_cont := (eigenvecBranchℂ_analyticAt hF hΓ κ γ₀).continuousAt
  have hrot_cont : ContinuousAt (fun p : ℂ × ℂ ↦
      -(CircleSobolev.rotate (π : AddCircle (2 * π)) (eigenvecBranchℂ hF hΓ κ γ₀ p)))
      (0, (γ₀ : ℂ)) :=
    ((CircleSobolev.rotate (π : AddCircle (2 * π))).continuous.neg.continuousAt).comp hφ_cont
  have hf1 : fourier (T := 2 * π) 1 (π : AddCircle (2 * π)) = -1 := by
    rw [fourier_coe_apply]
    simp only [Int.cast_one]
    have hmul : 2 * (π : ℂ) * Complex.I * 1 * (π : ℂ) / ((2 * π : ℝ) : ℂ) =
        (π : ℂ) * Complex.I := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    rw [show (2 * ↑π * Complex.I * 1 * ↑π / ↑(2 * π) : ℂ) = (π : ℂ) * Complex.I from hmul,
      Complex.exp_pi_mul_I]
  have hrot0 : -(CircleSobolev.rotate (π : AddCircle (2 * π))
      (eigenvecBranchℂ hF hΓ κ γ₀ (0, (γ₀ : ℂ)))) = CircleSobolev.single 1 1 := by
    rw [eigenvecBranchℂ_base, CircleSobolev.rotate_single, smul_eq_mul, mul_one, hf1, ← map_neg]
    congr 1
    simp
  have hball_p : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, (γ₀ : ℂ)), dist (-p.1, p.2) (0, (γ₀ : ℂ)) < δ :=
    hp_neg.eventually (Metric.ball_mem_nhds (0, (γ₀ : ℂ)) hδ)
  have hball_lam : ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)),
      dist (eigenvalueBranchℂ hF hΓ κ γ₀ p) (lambda0Perturb F Γ κ γ₀) < δ :=
    (eigenvalueBranchℂ_base hF hΓ κ γ₀ ▸ hLam_cont.tendsto).eventually
      (Metric.ball_mem_nhds _ hδ)
  have hball_φ : ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)),
      dist (-(CircleSobolev.rotate (π : AddCircle (2 * π)) (eigenvecBranchℂ hF hΓ κ γ₀ p)))
        (CircleSobolev.single 1 1) < δ :=
    (hrot0 ▸ hrot_cont.tendsto).eventually (Metric.ball_mem_nhds _ hδ)
  filter_upwards [homogLinearisedOp_neg_h hF hΓ κ γ₀, homogLinearisedOp_eigenpair hF hΓ κ γ₀,
    hball_p, hball_lam, hball_φ] with p hsym heig hp_d hLam_d hφ_d
  let Rπ : CircleSobolev 2 ℂ ≃ₗᵢ[ℂ] CircleSobolev 2 ℂ :=
    CircleSobolev.rotate (π : AddCircle (2 * π))
  let ψ : CircleSobolev 2 ℂ := -(Rπ (eigenvecBranchℂ hF hΓ κ γ₀ p))
  have hψc1 : ψ.coeff 1 = 1 := by
    simp only [ψ, Rπ, CircleSobolev.coeff_neg, Pi.neg_apply, CircleSobolev.coeff_rotate,
      smul_eq_mul, coeff_one_eigenvecBranchℂ, mul_one, hf1, neg_neg]
  have hψeig : homogLinearisedOp F hF hΓ κ γ₀ (-p.1, p.2) ψ =
      eigenvalueBranchℂ hF hΓ κ γ₀ p •
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ψ := by
    have hcomp := congrArg (fun T : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ ↦ T ψ) hsym
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hcomp
    have hR2 : CircleSobolev.rotate (π : AddCircle (2 * π)) ψ =
        -(eigenvecBranchℂ hF hΓ κ γ₀ p) := by
      dsimp only [ψ, Rπ]
      rw [map_neg, ← CircleSobolev.rotate_add,
        show (π : AddCircle (2 * π)) + (π : AddCircle (2 * π)) = 0 by
          rw [← QuotientAddGroup.mk_add, show π + π = 2 * π by ring, AddCircle.coe_period],
        CircleSobolev.rotate_zero]
    rw [hcomp, hR2, map_neg, heig, map_neg, map_neg, CircleSobolev.inclusion_rotate,
      map_smul, smul_neg]
  have ⟨h1, h2⟩ := huniq hp_d hLam_d hφ_d hψc1 hψeig
  exact ⟨h1.symm, h2.symm⟩

/-- For real `(h, γ)` near `(0, γ₀)`, complex conjugation produces the `n = -1` conjugate eigenpair
`(star (λ(h, γ)), conjSobolev 2 (φ(h, γ)))` of `homogLinearisedOp`. -/
theorem homogLinearisedOp_conj_eigenpair {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0, γ₀),
      homogLinearisedOp F hF hΓ κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))
          (conjSobolev 2 (eigenvecBranchℂ hF hΓ κ γ₀ ((q.1 : ℂ), (q.2 : ℂ)))) =
        star (eigenvalueBranchℂ hF hΓ κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) •
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (conjSobolev 2 (eigenvecBranchℂ hF hΓ κ γ₀ ((q.1 : ℂ), (q.2 : ℂ)))) := by
  have hmap : Tendsto (fun q : ℝ × ℝ ↦ ((q.1 : ℂ), (q.2 : ℂ))) (𝓝 (0, γ₀))
      (𝓝 (0, (γ₀ : ℂ))) := by
    have hc : Continuous (fun q : ℝ × ℝ ↦ ((q.1 : ℂ), (q.2 : ℂ))) :=
      (Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd)
    have hpt : (((0 : ℝ) : ℂ), (γ₀ : ℂ)) = (0, (γ₀ : ℂ)) := by simp
    exact hpt ▸ hc.continuousAt.tendsto
  filter_upwards [homogLinearisedOp_ofReal_conjSobolev_eigenpair hF hΓ κ γ₀,
    hmap.eventually (homogLinearisedOp_eigenpair hF hΓ κ γ₀)] with q hconj heig
  exact hconj _ _ heig

/-! ### Part 4: Exact Kato Taylor jets `λ'(0) = 0`, `φ'(0) = φ₁`, and `(1/2) λ''(0) = λ₂` -/

/-- Exact first `h`-derivative of the eigenvalue branch at `h = 0`:
`deriv (fun h ↦ λ(h, γ)) 0 = 0` for real `γ` near `γ₀` (`lem:lambda1-vanishes`). -/
theorem hasDerivAt_eigenvalueBranchℂ_h_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      HasDerivAt (fun h : ℂ ↦ eigenvalueBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ))) 0 0 := by
  have hmap : Tendsto (fun γ : ℝ ↦ ((0 : ℂ), (γ : ℂ))) (𝓝 γ₀) (𝓝 (0, (γ₀ : ℂ))) :=
    (Continuous.prodMk continuous_const Complex.continuous_ofReal).continuousAt.tendsto
  filter_upwards [hmap.eventually (eigenvalueBranchℂ_analyticAt hF hΓ κ γ₀).eventually_analyticAt,
    hmap.eventually (eigenvalueBranchℂ_neg_h hF hΓ κ γ₀).eventually_nhds] with γ hanγ hevenγ
  let g : ℂ → ℂ := fun h ↦ eigenvalueBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ))
  have hg_an : AnalyticAt ℂ g 0 :=
    hanγ.comp_of_eq (analyticAt_id.prod (analyticAt_const (v := (γ : ℂ)))) rfl
  have hg_even : ∀ᶠ h : ℂ in 𝓝 0, g (-h) = g h := by
    filter_upwards [((continuousAt_id.prodMk continuousAt_const).tendsto).eventually hevenγ]
      with h hh
    exact hh.1
  have hd_pos : HasDerivAt g (deriv g 0) 0 := hg_an.differentiableAt.hasDerivAt
  have hd_neg : HasDerivAt (fun h : ℂ ↦ g (-h)) (-deriv g 0) 0 := by
    have hd0 : HasDerivAt g (deriv g 0) (-(0 : ℂ)) := by simpa using hd_pos
    exact (HasDerivAt.scomp (0 : ℂ) hd0 (hasDerivAt_neg (0 : ℂ))).congr_deriv (by simp)
  have h2 : deriv g 0 = -deriv g 0 :=
    (hd_pos.congr_of_eventuallyEq hg_even).unique hd_neg
  have h0 : deriv g 0 = 0 := by
    have : 2 * deriv g 0 = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  rwa [h0] at hd_pos

/-- Differentiating the eigenpair equation at `h = 0` yields the first-order eigenvector
derivative `deriv (fun h ↦ φ(h, γ)) 0 = phi1Perturb F Γ κ γ` for real `γ` near `γ₀`. -/
theorem hasDerivAt_eigenvecBranchℂ_h_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      HasDerivAt (fun h : ℂ ↦ eigenvecBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ)))
        (phi1Perturb F Γ κ γ) 0 := by
  have hmap : Tendsto (fun γ : ℝ ↦ ((0 : ℂ), (γ : ℂ))) (𝓝 γ₀) (𝓝 (0, (γ₀ : ℂ))) :=
    (Continuous.prodMk continuous_const Complex.continuous_ofReal).continuousAt.tendsto
  have hmap_c : Tendsto (fun γ : ℝ ↦ (γ : ℂ)) (𝓝 γ₀) (𝓝 (γ₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto
  filter_upwards [hmap.eventually (eigenvecBranchℂ_analyticAt hF hΓ κ γ₀).eventually_analyticAt,
    hmap.eventually (homogLinearisedOp_eigenpair hF hΓ κ γ₀).eventually_nhds,
    hmap_c.eventually (eigenvalueBranchℂ_zero_h hF hΓ κ γ₀),
    hmap_c.eventually (homogLinearisedOp_zero_h hF hΓ κ γ₀),
    hasDerivAt_homogLinearisedOp_h hF hΓ κ γ₀,
    hasDerivAt_eigenvalueBranchℂ_h_zero hF hΓ κ γ₀]
    with γ hφ_an heig_ev hpair0 hL0_ev hL_der hLam_der
  rcases hpair0 with ⟨hLam0, hφ0⟩
  let L : ℂ → (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) :=
    fun h ↦ homogLinearisedOp F hF hΓ κ γ₀ (h, (γ : ℂ))
  let φ : ℂ → CircleSobolev 2 ℂ := fun h ↦ eigenvecBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ))
  let lamFn : ℂ → ℂ := fun h ↦ eigenvalueBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ))
  have hφ_an0 : AnalyticAt ℂ φ 0 :=
    hφ_an.comp_of_eq (analyticAt_id.prod (analyticAt_const (v := (γ : ℂ)))) rfl
  let η : CircleSobolev 2 ℂ := deriv φ 0
  have hφ_der : HasDerivAt φ η 0 := hφ_an0.differentiableAt.hasDerivAt
  have hlhs_der : HasDerivAt (fun h ↦ L h (φ h)) (homogL1 F Γ κ γ (φ 0) + L 0 η) 0 :=
    hL_der.clm_apply hφ_der
  have hrhs_der : HasDerivAt
      (fun h ↦ lamFn h • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (φ h))
      ((0 : ℂ) • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (φ 0) +
        lamFn 0 • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) η) 0 :=
    (hLam_der.smul
      ((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)).hasFDerivAt.comp_hasDerivAt
        0 hφ_der)).congr_deriv (by rw [add_comm]; rfl)
  have heq_ev : (fun h ↦ L h (φ h)) =ᶠ[𝓝 0]
      (fun h ↦ lamFn h • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (φ h)) := by
    have hc : ContinuousAt (fun h : ℂ ↦ (h, (γ : ℂ))) 0 := continuousAt_id.prodMk continuousAt_const
    exact hc.tendsto.eventually heig_ev
  have hder_eq := hlhs_der.unique (hrhs_der.congr_of_eventuallyEq heq_ev)
  dsimp only [L, φ, lamFn] at hder_eq
  rw [hφ0, hL0_ev, hLam0, zero_smul, zero_add, homogL0Eigenvalue_one_ofReal] at hder_eq
  have hsub_eq : homogL0 F Γ κ (γ : ℂ) η -
      lambda0Perturb F Γ κ γ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) η =
      -homogL1 F Γ κ γ (CircleSobolev.single 1 1) := by
    have hadd : homogL0 F Γ κ (γ : ℂ) η -
        lambda0Perturb F Γ κ γ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) η +
        homogL1 F Γ κ γ (CircleSobolev.single 1 1) = 0 := by
      rw [sub_eq_add_neg, add_right_comm, add_comm (homogL0 F Γ κ (γ : ℂ) η), hder_eq,
        add_neg_cancel]
    exact eq_neg_of_add_eq_zero_left hadd
  have hηc1 : η.coeff 1 = 0 := by
    let fc1 : CircleSobolev 2 ℂ →L[ℂ] ℂ := CircleSobolev.coeffCLM 1
    have hd1 : HasDerivAt (fun h ↦ fc1 (φ h)) (fc1 η) 0 := fc1.hasFDerivAt.comp_hasDerivAt 0 hφ_der
    have hd2 : HasDerivAt (fun h ↦ fc1 (φ h)) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun h ↦ by simp [fc1, φ])
    simpa [fc1] using hd1.unique hd2
  have hη_eq : η = phi1Perturb F Γ κ γ :=
    eq_phi1Perturb_of_first_order_eq hF Γ κ γ hηc1 hsub_eq
  exact hη_eq ▸ hφ_der

/-- Second `h`-derivative of the eigenvalue branch at `h = 0`:
`(1 / 2) * iteratedDeriv 2 (fun h ↦ λ(h, γ)) 0 = lambda2Perturb F Γ κ γ` for real `γ` near `γ₀`
(`eq:lambda2-general`, `eq:lambda2-formula`). -/
theorem iteratedDeriv_two_eigenvalueBranchℂ_h_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      (1 / 2 : ℂ) * iteratedDeriv 2 (fun h : ℂ ↦ eigenvalueBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ))) 0 =
        lambda2Perturb F Γ κ γ := by
  have hmap : Tendsto (fun γ : ℝ ↦ ((0 : ℂ), (γ : ℂ))) (𝓝 γ₀) (𝓝 (0, (γ₀ : ℂ))) :=
    (Continuous.prodMk continuous_const Complex.continuous_ofReal).continuousAt.tendsto
  have hmap_c : Tendsto (fun γ : ℝ ↦ (γ : ℂ)) (𝓝 γ₀) (𝓝 (γ₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto
  filter_upwards [hmap.eventually (analyticAt_homogLinearisedOp hF hΓ κ γ₀).eventually_analyticAt,
    hmap.eventually (eigenvalueBranchℂ_analyticAt hF hΓ κ γ₀).eventually_analyticAt,
    hmap.eventually (eigenvecBranchℂ_analyticAt hF hΓ κ γ₀).eventually_analyticAt,
    hmap.eventually (homogLinearisedOp_eigenpair hF hΓ κ γ₀).eventually_nhds,
    hmap_c.eventually (eigenvalueBranchℂ_zero_h hF hΓ κ γ₀),
    hmap_c.eventually (homogLinearisedOp_zero_h hF hΓ κ γ₀),
    hasDerivAt_homogLinearisedOp_h hF hΓ κ γ₀,
    hasDerivAt_eigenvecBranchℂ_h_zero hF hΓ κ γ₀,
    coeff_one_deriv2_homogLinearisedOp_single_one hF hΓ κ γ₀]
    with γ hL_an hLam_an hφ_an heig_ev hpair0 hL0_ev hL_der hφ_der hc1_d2
  rcases hpair0 with ⟨_, hφ0⟩
  let L : ℂ → (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) :=
    fun h ↦ homogLinearisedOp F hF hΓ κ γ₀ (h, (γ : ℂ))
  let φ : ℂ → CircleSobolev 2 ℂ := fun h ↦ eigenvecBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ))
  let lamFn : ℂ → ℂ := fun h ↦ eigenvalueBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ))
  let ev1 : CircleSobolev 0 ℂ →L[ℂ] ℂ := CircleSobolev.coeffCLM 1
  have hL_an0 : AnalyticAt ℂ L 0 :=
    hL_an.comp_of_eq (analyticAt_id.prod (analyticAt_const (v := (γ : ℂ)))) rfl
  have hφ_an0 : AnalyticAt ℂ φ 0 :=
    hφ_an.comp_of_eq (analyticAt_id.prod (analyticAt_const (v := (γ : ℂ)))) rfl
  have heq_lam : lamFn =ᶠ[𝓝 0] fun h ↦ ev1 (L h (φ h)) := by
    have hm : Tendsto (fun h : ℂ ↦ (h, (γ : ℂ))) (𝓝 0) (𝓝 (0, (γ : ℂ))) :=
      (continuousAt_id.prodMk continuousAt_const : ContinuousAt
        (fun h : ℂ ↦ (h, (γ : ℂ))) 0).tendsto
    filter_upwards [hm.eventually heig_ev] with h hh
    dsimp only [ev1, lamFn, L, φ]
    change eigenvalueBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ)) =
      (CircleSobolev.coeffCLM 1) ((homogLinearisedOp F hF hΓ κ γ₀ (h, (γ : ℂ)))
        (eigenvecBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ))))
    rw [CircleSobolev.coeffCLM_apply]
    have hhs : (homogLinearisedOp F hF hΓ κ γ₀ (h, (γ : ℂ)))
        (eigenvecBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ))) =
        eigenvalueBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ)) •
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (eigenvecBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ))) := hh
    rw [hhs, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, CircleSobolev.coeff_inclusion,
      coeff_one_eigenvecBranchℂ, mul_one]
  have h1_ev : ∀ᶠ h in 𝓝 0, HasDerivAt (fun z ↦ ev1 (L z (φ z)))
      (ev1 (deriv L h (φ h) + L h (deriv φ h))) h := by
    filter_upwards [hL_an0.eventually_analyticAt, hφ_an0.eventually_analyticAt] with h hLh hφh
    have hd : HasDerivAt (fun z ↦ L z (φ z)) (deriv L h (φ h) + L h (deriv φ h)) h :=
      hLh.differentiableAt.hasDerivAt.clm_apply hφh.differentiableAt.hasDerivAt
    exact ev1.hasFDerivAt.comp_hasDerivAt h hd
  have hderiv_ev : deriv (fun z ↦ ev1 (L z (φ z))) =ᶠ[𝓝 0]
      (fun h ↦ ev1 (deriv L h (φ h)) + ev1 (L h (deriv φ h))) := by
    filter_upwards [h1_ev] with h hh
    rw [hh.deriv, map_add]
  have hd_term1 : HasDerivAt (fun h ↦ ev1 (deriv L h (φ h)))
      (ev1 (deriv (deriv L) 0 (φ 0) + deriv L 0 (deriv φ 0))) 0 :=
    ev1.hasFDerivAt.comp_hasDerivAt 0
      (hL_an0.deriv.differentiableAt.hasDerivAt.clm_apply hφ_an0.differentiableAt.hasDerivAt)
  have hd_term2 : HasDerivAt (fun h ↦ ev1 (L h (deriv φ h)))
      (ev1 (deriv L 0 (deriv φ 0) + L 0 (deriv (deriv φ) 0))) 0 :=
    ev1.hasFDerivAt.comp_hasDerivAt 0
      (hL_an0.differentiableAt.hasDerivAt.clm_apply hφ_an0.deriv.differentiableAt.hasDerivAt)
  have hd2_ev : HasDerivAt (deriv (fun z ↦ ev1 (L z (φ z))))
      (ev1 (deriv (deriv L) 0 (φ 0) + deriv L 0 (deriv φ 0)) +
        ev1 (deriv L 0 (deriv φ 0) + L 0 (deriv (deriv φ) 0))) 0 :=
    (hd_term1.add hd_term2).congr_of_eventuallyEq hderiv_ev
  have hid2 : iteratedDeriv 2 lamFn 0 =
      ev1 (deriv (deriv L) 0 (φ 0) + deriv L 0 (deriv φ 0)) +
        ev1 (deriv L 0 (deriv φ 0) + L 0 (deriv (deriv φ) 0)) := by
    have heq2 : iteratedDeriv 2 lamFn 0 = iteratedDeriv 2 (fun h ↦ ev1 (L h (φ h))) 0 :=
      (heq_lam.iteratedDeriv 2).self_of_nhds
    rw [heq2, iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Function.iterate_one,
      hd2_ev.deriv]
  have hterm_d2L : ev1 (deriv (deriv L) 0 (φ 0)) = 0 := by
    dsimp only [ev1, φ]
    rw [CircleSobolev.coeffCLM_apply, hφ0]
    exact hc1_d2
  have hφ2c1 : (deriv (deriv φ) 0).coeff 1 = 0 := by
    let fc1 : CircleSobolev 2 ℂ →L[ℂ] ℂ := CircleSobolev.coeffCLM 1
    have hd_ev : ∀ᶠ h in 𝓝 0, fc1 (deriv φ h) = 0 := by
      filter_upwards [hφ_an0.eventually_analyticAt] with h hφh
      have hda : HasDerivAt (fun z ↦ fc1 (φ z)) (fc1 (deriv φ h)) h :=
        fc1.hasFDerivAt.comp_hasDerivAt h hφh.differentiableAt.hasDerivAt
      have hdb : HasDerivAt (fun z ↦ fc1 (φ z)) 0 h :=
        (hasDerivAt_const h (1 : ℂ)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp [fc1, φ])
      exact hda.unique hdb
    have hd2_a : HasDerivAt (fun h ↦ fc1 (deriv φ h)) (fc1 (deriv (deriv φ) 0)) 0 :=
      fc1.hasFDerivAt.comp_hasDerivAt 0 hφ_an0.deriv.differentiableAt.hasDerivAt
    have hd2_b : HasDerivAt (fun h ↦ fc1 (deriv φ h)) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hd_ev
    simpa [fc1] using hd2_a.unique hd2_b
  have hterm_L0 : ev1 (L 0 (deriv (deriv φ) 0)) = 0 := by
    dsimp only [ev1, L]
    rw [CircleSobolev.coeffCLM_apply, hL0_ev, coeff_homogL0, hφ2c1, mul_zero]
  have hterm_L1φ1 : ev1 (deriv L 0 (deriv φ 0)) = lambda2Perturb F Γ κ γ := by
    dsimp only [ev1]
    rw [CircleSobolev.coeffCLM_apply, hL_der.deriv, hφ_der.deriv, lambda2Perturb_def]
  rw [hid2, map_add, map_add, hterm_d2L, hterm_L0, zero_add, add_zero, hterm_L1φ1]
  ring

end Papers.arxiv_2603_18185
