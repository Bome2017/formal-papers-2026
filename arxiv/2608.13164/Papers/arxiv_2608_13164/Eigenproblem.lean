module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2608_13164.Operators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# MCV Eigenvalue-Eigenfunction Problem and Spectral Parameterization

This module formalizes the right and adjoint spatial eigenvalue-eigenfunction problems of Mátyás
Szücs and Tamás Fülöp, *Exact analytical solution for the non-selfadjoint problem of
Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer boundary condition*
(`arXiv:2608.13164v1`, Subsections II.A, II.B, II.E, and Appendix A opening), verified under
standard Lean axioms:

* Componentwise first-order ODE reduction of `IsRightEigenpair`, exclusion of `μ = 0`, and the
  second-order reduced flux ODE on `[0, 1]` without extra regularity assumptions.
* Complete characterization of the special eigenvalue `μ = -1 / \hat{τ}` (`\hat{τ} Bi = 1`) and
  its one-dimensional eigenspace spanned by `specialRightEigenfn`.
* The root half-plane convention `InRootHalfPlane`, the transcendental root equation
  `transcendentalEq`, the eigenvalue map `eigenvalueOfRoot`, and the right and left eigenfunctions
  `rightEigenfn`, `unnormalizedLeftEigenfn`, and `leftEigenfn`.
* Complete ODE uniqueness and spectral classification of right and adjoint eigenpairs with
  one-dimensional eigenspaces, nondegeneracy on `InRootHalfPlane`, the `ν → 0` singular limit,
  the `ω = 2 ν` reparameterization `omegaTranscendental`, and the algebraic root-simplicity
  identity linking `leftNormDenom` to `deriv (omegaTranscendental Bi (epsParam τHat Bi)) (2 * ν)`.
-/

public section

namespace Papers.arxiv_2608_13164

open Filter Set
open scoped Topology

/-! ### Internal calculus and eigenpair congruence helpers -/

private theorem hasDerivAt_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x :=
  (((hasDerivAt_id x).ofReal_comp).const_mul c).congr_deriv (mul_one c)

private theorem hasDerivAt_cos_mul_ofReal (ν : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.cos (ν * y)) (-Complex.sin (ν * x) * ν) x :=
  (((hasDerivAt_id (x : ℂ)).const_mul ν).congr_deriv (mul_one ν)).ccos.comp_ofReal

private theorem hasDerivAt_sin_mul_ofReal (ν : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.sin (ν * y)) (Complex.cos (ν * x) * ν) x :=
  (((hasDerivAt_id (x : ℂ)).const_mul ν).congr_deriv (mul_one ν)).csin.comp_ofReal

private theorem hasDerivAt_exp_mul_ofReal (s : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (s * y)) (Complex.exp (s * x) * s) x :=
  (((hasDerivAt_id (x : ℂ)).const_mul s).congr_deriv (mul_one s)).cexp.comp_ofReal

private theorem eq_const_of_derivWithin_Icc_eq_zero {f : ℝ → ℂ}
    (hf : DifferentiableOn ℝ f (Icc 0 1))
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin f (Icc 0 1) x = 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f x = f 0 :=
  constant_of_derivWithin_zero hf (fun y hy ↦ hd y ⟨hy.1, hy.2.le⟩) x hx

private theorem isRightEigenpair_congr {τHat Bi : ℝ} {μ : ℂ} {Ψ₁ Ψ₂ : ℝ → ℂ × ℂ}
    (h : EqOn Ψ₁ Ψ₂ (Icc 0 1)) :
    IsRightEigenpair τHat Bi μ Ψ₁ ↔ IsRightEigenpair τHat Bi μ Ψ₂ := by
  have haux : ∀ {Φ₁ Φ₂ : ℝ → ℂ × ℂ}, EqOn Φ₁ Φ₂ (Icc 0 1) →
      IsRightEigenpair τHat Bi μ Φ₁ → IsRightEigenpair τHat Bi μ Φ₂ := by
    intro Φ₁ Φ₂ heq hΦ
    rw [isRightEigenpair_iff, diffOnUnitInterval_iff, rightBC_iff] at hΦ ⊢
    rcases hΦ with ⟨⟨hd1, hd2⟩, ⟨hbc0, hbc1⟩, ⟨x₀, hx₀, hne⟩, heig⟩
    have heq1 : EqOn (fun y ↦ (Φ₂ y).1) (fun y ↦ (Φ₁ y).1) (Icc 0 1) :=
      fun y hy ↦ congrArg Prod.fst (heq hy).symm
    have heq2 : EqOn (fun y ↦ (Φ₂ y).2) (fun y ↦ (Φ₁ y).2) (Icc 0 1) :=
      fun y hy ↦ congrArg Prod.snd (heq hy).symm
    refine ⟨⟨hd1.congr heq1, hd2.congr heq2⟩,
      ⟨by rw [congrArg Prod.snd (heq ⟨le_rfl, zero_le_one⟩).symm, hbc0],
       by rw [congrArg Prod.snd (heq ⟨zero_le_one, le_rfl⟩).symm,
              congrArg Prod.fst (heq ⟨zero_le_one, le_rfl⟩).symm, hbc1]⟩,
      ⟨x₀, hx₀, by rwa [← heq hx₀]⟩, fun x hx ↦ ?_⟩
    have hd1x := derivWithin_congr heq1 (heq1 hx)
    have hd2x := derivWithin_congr heq2 (heq2 hx)
    have h1 := congrArg Prod.fst (heig x hx)
    have h2 := congrArg Prod.snd (heig x hx)
    simp only [mcvOp_fst, mcvOp_snd, Prod.smul_fst, Prod.smul_snd] at h1 h2
    ext
    · simp only [mcvOp_fst, Prod.smul_fst, hd2x, ← heq hx, h1]
    · simp only [mcvOp_snd, Prod.smul_snd, hd1x, ← heq hx, h2]
  exact ⟨haux h, haux h.symm⟩

private theorem isRightEigenpair_smul {τHat Bi : ℝ} {μ c : ℂ} {Ψ : ℝ → ℂ × ℂ}
    (hc : c ≠ 0) (h : IsRightEigenpair τHat Bi μ Ψ) :
    IsRightEigenpair τHat Bi μ (fun x ↦ c • Ψ x) := by
  rw [isRightEigenpair_iff, diffOnUnitInterval_iff, rightBC_iff] at h ⊢
  rcases h with ⟨⟨hd1, hd2⟩, ⟨hbc0, hbc1⟩, ⟨x₀, hx₀, hne⟩, heig⟩
  refine ⟨⟨hd1.const_mul c, hd2.const_mul c⟩, ⟨by simp [hbc0], ?_⟩,
    ⟨x₀, hx₀, smul_ne_zero hc hne⟩, fun x hx ↦ ?_⟩
  · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, hbc1]; ring
  · have hu := uniqueDiffOn_Icc zero_lt_one x hx
    have hd1c := (((hd1 x hx).hasDerivWithinAt.const_mul c)).derivWithin hu
    have hd2c := (((hd2 x hx).hasDerivWithinAt.const_mul c)).derivWithin hu
    have h1 := congrArg Prod.fst (heig x hx)
    have h2 := congrArg Prod.snd (heig x hx)
    simp only [mcvOp_fst, mcvOp_snd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    ext
    · simp only [mcvOp_fst, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, hd2c]
      linear_combination c * h1
    · simp only [mcvOp_snd, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, hd1c]
      linear_combination c * h2

/-! ### Componentwise ODE system, exclusion of zero, and reduced second-order ODE -/

/-- Componentwise first-order spatial ODEs `(Ψ^χ)' = -μ Ψ^ϑ` and
`(Ψ^ϑ)' = -(1 + \hat{τ} μ) Ψ^χ` for a right eigenpair on `[0, 1]`. -/
theorem rightEigenpair_componentwise {τHat Bi : ℝ} {μ : ℂ} {Ψ : ℝ → ℂ × ℂ}
    (hτ : τHat ≠ 0) (h : IsRightEigenpair τHat Bi μ Ψ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1) x = -μ * (Ψ x).1 ∧
    derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x = -(1 + (τHat : ℂ) * μ) * (Ψ x).2 := by
  rw [isRightEigenpair_iff] at h
  have heq := h.2.2.2 x hx
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  simp only [mcvOp_fst, mcvOp_snd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  have hτc : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  refine ⟨by linear_combination -h1, ?_⟩
  have h2' : -(1 / (τHat : ℂ)) * (derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x +
      (1 + (τHat : ℂ) * μ) * (Ψ x).2) = 0 := by field_simp at h2 ⊢; linear_combination h2
  have hsum := (mul_eq_zero.mp h2').resolve_left (neg_ne_zero.mpr (one_div_ne_zero hτc))
  linear_combination hsum

/-- Zero is never a right eigenvalue of the MCV operator when `\hat{τ} ≠ 0` and `Bi ≠ 0`. -/
theorem rightEigenpair_mu_ne_zero {τHat Bi : ℝ} {Ψ : ℝ → ℂ × ℂ}
    (hτ : τHat ≠ 0) (hBi : Bi ≠ 0) : ¬ IsRightEigenpair τHat Bi 0 Ψ := by
  intro h
  have hcomp := fun {x} hx ↦ rightEigenpair_componentwise hτ h (x := x) hx
  rw [isRightEigenpair_iff, diffOnUnitInterval_iff, rightBC_iff] at h
  rcases h with ⟨⟨hd1_diff, hd2_diff⟩, ⟨hbc0, hbc1⟩, ⟨x₀, hx₀, hne⟩, -⟩
  have hd2 : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1) x = 0 :=
    fun x hx ↦ by simpa using (hcomp hx).1
  have hΨ2 : ∀ x ∈ Icc (0 : ℝ) 1, (Ψ x).2 = 0 :=
    fun x hx ↦ (eq_const_of_derivWithin_Icc_eq_zero hd2_diff hd2 hx).trans hbc0
  have hd1 : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x = 0 :=
    fun x hx ↦ by rw [(hcomp hx).2, hΨ2 x hx, mul_zero]
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [hΨ2 1 h1mem] at hbc1
  have hΨ1_1 : (Ψ 1).1 = 0 :=
    (mul_eq_zero.mp hbc1.symm).resolve_left (Complex.ofReal_ne_zero.mpr hBi)
  have hΨ1_0 : (Ψ 0).1 = 0 :=
    (eq_const_of_derivWithin_Icc_eq_zero hd1_diff hd1 h1mem).symm.trans hΨ1_1
  exact hne (Prod.ext ((eq_const_of_derivWithin_Icc_eq_zero hd1_diff hd1 hx₀).trans hΨ1_0)
    (hΨ2 x₀ hx₀))

/-- Second-order reduced spatial ODE `(Ψ^χ)'' = μ (1 + \hat{τ} μ) Ψ^χ` on `[0, 1]`, together with
automatic differentiability of `(Ψ^χ)'` on `[0, 1]`. -/
theorem rightEigenpair_reduced_ode {τHat Bi : ℝ} {μ : ℂ} {Ψ : ℝ → ℂ × ℂ}
    (hτ : τHat ≠ 0) (h : IsRightEigenpair τHat Bi μ Ψ) :
    DifferentiableOn ℝ (derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1)) (Icc 0 1) ∧
    ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1)) (Icc 0 1) x =
        μ * (1 + (τHat : ℂ) * μ) * (Ψ x).2 := by
  have heq : EqOn (derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1)) (fun y ↦ -μ * (Ψ y).1) (Icc 0 1) :=
    fun y hy ↦ (rightEigenpair_componentwise hτ h hy).1
  have hd1 : DifferentiableOn ℝ (fun y ↦ (Ψ y).1) (Icc 0 1) := by
    rw [isRightEigenpair_iff, diffOnUnitInterval_iff] at h; exact h.1.1
  refine ⟨(hd1.const_mul (-μ)).congr heq, fun x hx ↦ ?_⟩
  rw [derivWithin_congr heq (heq hx),
    (((hd1 x hx).hasDerivWithinAt.const_mul (-μ))).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx),
    (rightEigenpair_componentwise hτ h hx).2]
  ring

/-! ### Special eigenvalue `μ = -1 / τHat` (`τHat * Bi = 1`) -/

/-- Special affine right eigenfunction `(1, x / \hat{τ})` at `μ = -1 / \hat{τ}` when
`\hat{τ} Bi = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def specialRightEigenfn (τHat : ℝ) (x : ℝ) : ℂ × ℂ :=
  (1, (x : ℂ) / (τHat : ℂ))

/-- First component of `specialRightEigenfn`. -/
@[simp]
theorem specialRightEigenfn_fst (τHat : ℝ) (x : ℝ) : (specialRightEigenfn τHat x).1 = 1 := by
  rfl

/-- Second component of `specialRightEigenfn`. -/
@[simp]
theorem specialRightEigenfn_snd (τHat : ℝ) (x : ℝ) :
    (specialRightEigenfn τHat x).2 = (x : ℂ) / (τHat : ℂ) := by
  rfl

private theorem isRightEigenpair_specialRightEigenfn {τHat Bi : ℝ} (hτ : 0 < τHat)
    (hcrit : τHat * Bi = 1) :
    IsRightEigenpair τHat Bi (-1 / (τHat : ℂ)) (specialRightEigenfn τHat) := by
  have hτc : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hcritc : (τHat : ℂ) * (Bi : ℂ) = 1 := by exact_mod_cast hcrit
  rw [isRightEigenpair_iff, diffOnUnitInterval_iff, rightBC_iff]
  refine ⟨⟨differentiableOn_const 1,
    (Complex.ofRealCLM.differentiable.differentiableOn).div_const (τHat : ℂ)⟩,
    ⟨by simp, ?_⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)⟩,
    fun x hx ↦ ?_⟩
  · simp only [specialRightEigenfn_snd, specialRightEigenfn_fst, Complex.ofReal_one, mul_one]
    field_simp; linear_combination -hcritc
  · have hu := uniqueDiffOn_Icc zero_lt_one x hx
    have hd1 : derivWithin (fun _ : ℝ ↦ (1 : ℂ)) (Icc 0 1) x = 0 :=
      (hasDerivWithinAt_const x (Icc 0 1) (1 : ℂ)).derivWithin hu
    have hd2 : derivWithin (fun y : ℝ ↦ (y : ℂ) / (τHat : ℂ)) (Icc 0 1) x = 1 / (τHat : ℂ) :=
      (((hasDerivAt_id x).ofReal_comp.div_const (τHat : ℂ)).hasDerivWithinAt).derivWithin hu
    ext <;> simp only [mcvOp_fst, mcvOp_snd, specialRightEigenfn_fst, specialRightEigenfn_snd,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hd1, hd2] <;> ring

/-- Complete characterization of right eigenfunctions at the special eigenvalue `μ = -1 / \hat{τ}`:
solutions exist only when `\hat{τ} Bi = 1`, spanning `specialRightEigenfn τHat`. -/
theorem isRightEigenpair_neg_inv_tauHat_iff {τHat Bi : ℝ} (hτ : 0 < τHat)
    {Ψ : ℝ → ℂ × ℂ} :
    IsRightEigenpair τHat Bi (-1 / (τHat : ℂ)) Ψ ↔
      τHat * Bi = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ Icc 0 1, Ψ x = c • specialRightEigenfn τHat x := by
  have hτc : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  constructor
  · intro h
    have hcomp := fun {x} hx ↦ rightEigenpair_componentwise hτ.ne' h (x := x) hx
    rw [isRightEigenpair_iff, diffOnUnitInterval_iff, rightBC_iff] at h
    rcases h with ⟨⟨hd1_diff, hd2_diff⟩, ⟨hbc0, hbc1⟩, ⟨x₀, hx₀, hne⟩, -⟩
    have hcoeff : 1 + (τHat : ℂ) * (-1 / (τHat : ℂ)) = 0 := by field_simp; ring
    have hd1 : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x = 0 :=
      fun x hx ↦ by rw [(hcomp hx).2, hcoeff, neg_zero, zero_mul]
    set c : ℂ := (Ψ 0).1
    have hΨ1 : ∀ x ∈ Icc (0 : ℝ) 1, (Ψ x).1 = c :=
      fun x hx ↦ eq_const_of_derivWithin_Icc_eq_zero hd1_diff hd1 hx
    have hd_diff : DifferentiableOn ℝ
        (fun y : ℝ ↦ (Ψ y).2 - c * ((y : ℂ) / (τHat : ℂ))) (Icc 0 1) :=
      hd2_diff.sub (((Complex.ofRealCLM.differentiable.differentiableOn).div_const
        (τHat : ℂ)).const_mul c)
    have hd_zero : ∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin (fun y : ℝ ↦ (Ψ y).2 - c * ((y : ℂ) / (τHat : ℂ))) (Icc 0 1) x = 0 :=
      fun x hx ↦ ((((hd2_diff x hx).hasDerivWithinAt.sub
        ((((hasDerivAt_id x).ofReal_comp.div_const (τHat : ℂ)).const_mul c).hasDerivWithinAt))
        |>.congr_deriv (by dsimp; rw [(hcomp hx).1, hΨ1 x hx]; ring)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx))
    have hΨ2 : ∀ x ∈ Icc (0 : ℝ) 1, (Ψ x).2 = c * ((x : ℂ) / (τHat : ℂ)) := fun x hx ↦ by
      have h0 := eq_const_of_derivWithin_Icc_eq_zero hd_diff hd_zero hx
      rw [hbc0, Complex.ofReal_zero, zero_div, mul_zero, sub_zero] at h0
      exact sub_eq_zero.mp h0
    have hform : ∀ x ∈ Icc (0 : ℝ) 1, Ψ x = c • specialRightEigenfn τHat x :=
      fun x hx ↦ Prod.ext (by simp [hΨ1 x hx]) (by simp [hΨ2 x hx])
    have hc : c ≠ 0 := fun hc0 ↦ hne (by rw [hform x₀ hx₀, hc0, zero_smul])
    rw [hΨ1 1 ⟨zero_le_one, le_rfl⟩, hΨ2 1 ⟨zero_le_one, le_rfl⟩] at hbc1
    have hcritc : (τHat : ℂ) * (Bi : ℂ) = 1 := by
      have hbi : (1 : ℂ) / (τHat : ℂ) = (Bi : ℂ) :=
        mul_left_cancel₀ hc (by simpa [mul_comm] using hbc1)
      field_simp at hbi; linear_combination -hbi
    exact ⟨by exact_mod_cast hcritc, c, hc, hform⟩
  · rintro ⟨hcrit, c, hc, hform⟩
    exact (isRightEigenpair_congr hform).mpr
      (isRightEigenpair_smul hc (isRightEigenpair_specialRightEigenfn hτ hcrit))

/-- Existence criterion for the special eigenvalue `μ = -1 / \hat{τ}`: a nontrivial right
eigenfunction exists if and only if `\hat{τ} Bi = 1`. -/
theorem exists_isRightEigenpair_neg_inv_tauHat_iff {τHat Bi : ℝ} (hτ : 0 < τHat) :
    (∃ Ψ, IsRightEigenpair τHat Bi (-1 / (τHat : ℂ)) Ψ) ↔ τHat * Bi = 1 :=
  ⟨fun ⟨_, hΨ⟩ ↦ ((isRightEigenpair_neg_inv_tauHat_iff hτ).mp hΨ).1,
   fun hcrit ↦ ⟨specialRightEigenfn τHat, isRightEigenpair_specialRightEigenfn hτ hcrit⟩⟩

/-! ### Root half-plane convention, transcendental equation, and eigenfunctions -/

/-- Canonical root half-plane convention `\mathrm{Re}\,\nu > 0` or
`(\mathrm{Re}\,\nu = 0 \land \mathrm{Im}\,\nu > 0)`. -/
@[nolint defsWithUnderscore]
def InRootHalfPlane (ν : ℂ) : Prop :=
  0 < ν.re ∨ (ν.re = 0 ∧ 0 < ν.im)

/-- Unfolding equivalence for `InRootHalfPlane`. -/
@[simp]
theorem inRootHalfPlane_iff (ν : ℂ) :
    InRootHalfPlane ν ↔ 0 < ν.re ∨ (ν.re = 0 ∧ 0 < ν.im) := by
  rfl

/-- Every root in `InRootHalfPlane` is nonzero. -/
theorem InRootHalfPlane.ne_zero {ν : ℂ} (h : InRootHalfPlane ν) : ν ≠ 0 := by
  rintro rfl; simp at h

/-- Every nonzero `w : ℂ` admits a unique `ν` in `InRootHalfPlane` satisfying `-ν ^ 2 = w`. -/
theorem existsUnique_inRootHalfPlane_neg_sq {w : ℂ} (hw : w ≠ 0) :
    ∃! ν : ℂ, InRootHalfPlane ν ∧ -ν ^ 2 = w := by
  set z : ℂ := -w
  have hz : z ≠ 0 := neg_ne_zero.mpr hw
  set a : ℝ := z.re
  set b : ℝ := z.im
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle; apply hz; apply Complex.ext <;> simp <;> nlinarith [sq_nonneg a, sq_nonneg b]
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hab
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
  have hexists : ∃ ν : ℂ, InRootHalfPlane ν ∧ -ν ^ 2 = w := by
    by_cases hneg : b = 0 ∧ a < 0
    · refine ⟨Complex.I * (Real.sqrt (-a) : ℂ),
        Or.inr (by simp [Real.sqrt_pos.mpr (neg_pos.mpr hneg.2)]), ?_⟩
      have hsq : ((Real.sqrt (-a) : ℂ)) ^ 2 = ((-a : ℝ) : ℂ) := by
        norm_cast; exact Real.sq_sqrt (neg_nonneg.mpr hneg.2.le)
      have hz_eq : z = (a : ℂ) := Complex.ext (by simp [a]) (by simp [b, hneg.1])
      have hνsq : (Complex.I * (Real.sqrt (-a) : ℂ)) ^ 2 = z := by
        rw [mul_pow, Complex.I_sq, hsq, hz_eq]; push_cast; ring
      rw [hνsq]; simp [z]
    · have hra_pos : 0 < r + a := by
        by_contra hle
        exact hneg ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
      set x : ℝ := Real.sqrt ((r + a) / 2)
      have hx_pos : 0 < x := Real.sqrt_pos.mpr (half_pos hra_pos)
      have hx_sq : x ^ 2 = (r + a) / 2 := Real.sq_sqrt (half_pos hra_pos).le
      set y : ℝ := b / (2 * x)
      refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, Or.inl (by simp [hx_pos]), ?_⟩
      have hy_sq : y ^ 2 = (r - a) / 2 := by
        have hx_ne : x ≠ 0 := hx_pos.ne'
        have hb_sq : b ^ 2 = (r - a) * (r + a) := by linear_combination -hr_sq
        dsimp [y]; field_simp
        linear_combination hb_sq - 2 * (r - a) * hx_sq
      have hνsq : ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 = z := by
        apply Complex.ext
        · have hre : (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2).re = x ^ 2 - y ^ 2 := by
            simp [sq]
          rw [hre, hx_sq, hy_sq]; change (r + a) / 2 - (r - a) / 2 = a; ring
        · have him : (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2).im = 2 * x * y := by
            simp [sq]; ring
          rw [him]; dsimp [y]; have hx_ne : x ≠ 0 := hx_pos.ne'
          change 2 * x * (b / (2 * x)) = b; field_simp
      rw [hνsq]; simp [z]
  rcases hexists with ⟨ν, hν⟩
  refine ⟨ν, hν, fun ν' hν' ↦ ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination hν.2 - hν'.2 : ν' ^ 2 = ν ^ 2) with
    rfl | rfl
  · rfl
  · exfalso
    rcases hν with ⟨h1, -⟩
    rcases hν' with ⟨h2, -⟩
    simp only [inRootHalfPlane_iff, Complex.neg_re, Complex.neg_im] at h1 h2
    rcases h1 with hr1 | ⟨hr1, hi1⟩ <;> rcases h2 with hr2 | ⟨hr2, hi2⟩ <;> linarith

/-- Transcendental root function
`-(\sin^2 \nu + \hat{\tau} \mathrm{Bi}^2 \cos^2 \nu)\nu + \mathrm{Bi} \sin \nu \cos \nu`. -/
@[nolint defsWithUnderscore]
noncomputable def transcendentalEq (τHat Bi : ℝ) (ν : ℂ) : ℂ :=
  -(Complex.sin ν ^ 2 + (τHat : ℂ) * (Bi : ℂ) ^ 2 * Complex.cos ν ^ 2) * ν +
    (Bi : ℂ) * Complex.sin ν * Complex.cos ν

/-- Evaluation formula for `transcendentalEq`. -/
@[simp]
theorem transcendentalEq_apply (τHat Bi : ℝ) (ν : ℂ) :
    transcendentalEq τHat Bi ν =
      -(Complex.sin ν ^ 2 + (τHat : ℂ) * (Bi : ℂ) ^ 2 * Complex.cos ν ^ 2) * ν +
        (Bi : ℂ) * Complex.sin ν * Complex.cos ν := by
  rfl

/-- Any nonzero root of `transcendentalEq τHat Bi ν = 0` satisfies `Complex.cos ν ≠ 0`. -/
theorem cos_ne_zero_of_transcendentalEq {τHat Bi : ℝ} {ν : ℂ}
    (hν : ν ≠ 0) (htr : transcendentalEq τHat Bi ν = 0) : Complex.cos ν ≠ 0 := by
  intro hcos
  have hsin_sq : Complex.sin ν ^ 2 = 1 := by
    have h := Complex.sin_sq_add_cos_sq ν; rw [hcos] at h; linear_combination h
  rw [transcendentalEq_apply, hcos, hsin_sq] at htr
  exact hν (by linear_combination -htr)

/-- Any nonzero root of `transcendentalEq τHat Bi ν = 0` for `\hat{τ} > 0` and `Bi > 0` satisfies
`Complex.sin ν ≠ 0`. -/
theorem sin_ne_zero_of_transcendentalEq {τHat Bi : ℝ} {ν : ℂ}
    (hτ : 0 < τHat) (hBi : 0 < Bi) (hν : ν ≠ 0) (htr : transcendentalEq τHat Bi ν = 0) :
    Complex.sin ν ≠ 0 := by
  intro hsin
  have hcos_sq : Complex.cos ν ^ 2 = 1 := by
    have h := Complex.sin_sq_add_cos_sq ν; rw [hsin] at h; linear_combination h
  rw [transcendentalEq_apply, hsin, hcos_sq] at htr
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne')
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hBi.ne'))) hν (by linear_combination -htr)

/-- Odd symmetry of `transcendentalEq` under `ν ↦ -ν`. -/
theorem transcendentalEq_neg (τHat Bi : ℝ) (ν : ℂ) :
    transcendentalEq τHat Bi (-ν) = -transcendentalEq τHat Bi ν := by
  simp only [transcendentalEq_apply, Complex.sin_neg, Complex.cos_neg]; ring

/-- Complex conjugation equivariance of `transcendentalEq`. -/
theorem transcendentalEq_star (τHat Bi : ℝ) (ν : ℂ) :
    transcendentalEq τHat Bi (star ν) = star (transcendentalEq τHat Bi ν) := by
  simp [transcendentalEq_apply, RCLike.star_def, Complex.sin_conj, Complex.cos_conj]

/-- Eigenvalue map `μ(ν) = -Bi ν / \tan ν` assigning an MCV eigenvalue to a root `ν`. -/
@[nolint defsWithUnderscore]
noncomputable def eigenvalueOfRoot (Bi : ℝ) (ν : ℂ) : ℂ :=
  -(Bi : ℂ) * ν / Complex.tan ν

/-- Evaluation formula for `eigenvalueOfRoot`. -/
@[simp]
theorem eigenvalueOfRoot_apply (Bi : ℝ) (ν : ℂ) :
    eigenvalueOfRoot Bi ν = -(Bi : ℂ) * ν / Complex.tan ν := by
  rfl

/-- Even symmetry `eigenvalueOfRoot Bi (-ν) = eigenvalueOfRoot Bi ν`. -/
theorem eigenvalueOfRoot_neg (Bi : ℝ) (ν : ℂ) :
    eigenvalueOfRoot Bi (-ν) = eigenvalueOfRoot Bi ν := by
  simp only [eigenvalueOfRoot_apply, Complex.tan_neg]; ring

/-- Complex conjugation equivariance of `eigenvalueOfRoot`. -/
theorem eigenvalueOfRoot_star (Bi : ℝ) (ν : ℂ) :
    eigenvalueOfRoot Bi (star ν) = star (eigenvalueOfRoot Bi ν) := by
  simp [eigenvalueOfRoot_apply, RCLike.star_def, Complex.tan_conj]

/-- Real roots `ν` (`\mathrm{Im}\,\nu = 0`) yield real eigenvalues `μ`. -/
theorem eigenvalueOfRoot_im_eq_zero_of_im_eq_zero {Bi : ℝ} {ν : ℂ} (h : ν.im = 0) :
    (eigenvalueOfRoot Bi ν).im = 0 := by
  have hconj : star ν = ν := by rw [RCLike.star_def]; exact Complex.conj_eq_iff_im.mpr h
  have hmu : star (eigenvalueOfRoot Bi ν) = eigenvalueOfRoot Bi ν := by
    rw [← eigenvalueOfRoot_star, hconj]
  rw [RCLike.star_def] at hmu
  exact Complex.conj_eq_iff_im.mp hmu

/-- Purely imaginary roots `ν` (`\mathrm{Re}\,\nu = 0`) also yield real eigenvalues `μ`. -/
theorem eigenvalueOfRoot_im_eq_zero_of_re_eq_zero {Bi : ℝ} {ν : ℂ} (h : ν.re = 0) :
    (eigenvalueOfRoot Bi ν).im = 0 := by
  have hconj : star ν = -ν := Complex.ext (by simp [h]) (by simp)
  have hmu : star (eigenvalueOfRoot Bi ν) = eigenvalueOfRoot Bi ν := by
    rw [← eigenvalueOfRoot_star, hconj, eigenvalueOfRoot_neg]
  rw [RCLike.star_def] at hmu
  exact Complex.conj_eq_iff_im.mp hmu

/-- Equivalence between `-ν^2 = μ(ν)(1 + \hat{τ} μ(ν))` and `transcendentalEq τHat Bi ν = 0` for
nonzero `ν` with `Complex.sin ν ≠ 0`. -/
theorem neg_sq_eq_eigenvalueOfRoot_quad_iff {τHat Bi : ℝ} {ν : ℂ}
    (hν : ν ≠ 0) (hsin : Complex.sin ν ≠ 0) :
    -ν ^ 2 = eigenvalueOfRoot Bi ν * (1 + (τHat : ℂ) * eigenvalueOfRoot Bi ν) ↔
      transcendentalEq τHat Bi ν = 0 := by
  have hid : Complex.sin ν ^ 2 *
      (-ν ^ 2 - eigenvalueOfRoot Bi ν * (1 + (τHat : ℂ) * eigenvalueOfRoot Bi ν)) =
      ν * transcendentalEq τHat Bi ν := by
    simp only [eigenvalueOfRoot_apply, transcendentalEq_apply, Complex.tan_eq_sin_div_cos,
      div_div_eq_mul_div]
    field_simp; ring
  refine ⟨fun h ↦ ?_, fun htr ↦ ?_⟩
  · rw [sub_eq_zero.mpr h, mul_zero] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left hν
  · rw [htr, mul_zero] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left (pow_ne_zero 2 hsin))

/-- Normalized right eigenfunction `((\tan \nu / \mathrm{Bi}) \cos(\nu x), \sin(\nu x))` with flux
amplitude `N^{(s,χ)} = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def rightEigenfn (Bi : ℝ) (ν : ℂ) (x : ℝ) : ℂ × ℂ :=
  (Complex.tan ν / (Bi : ℂ) * Complex.cos (ν * x), Complex.sin (ν * x))

/-- First component of `rightEigenfn`. -/
@[simp]
theorem rightEigenfn_fst (Bi : ℝ) (ν : ℂ) (x : ℝ) :
    (rightEigenfn Bi ν x).1 = Complex.tan ν / (Bi : ℂ) * Complex.cos (ν * x) := by
  rfl

/-- Second component of `rightEigenfn`. -/
@[simp]
theorem rightEigenfn_snd (Bi : ℝ) (ν : ℂ) (x : ℝ) :
    (rightEigenfn Bi ν x).2 = Complex.sin (ν * x) := by
  rfl

/-- Oddness `rightEigenfn Bi (-ν) x = (-1) • rightEigenfn Bi ν x`. -/
theorem rightEigenfn_neg (Bi : ℝ) (ν : ℂ) (x : ℝ) :
    rightEigenfn Bi (-ν) x = (-1 : ℂ) • rightEigenfn Bi ν x := by
  ext <;> simp [Complex.tan_neg, neg_div]

/-- Unnormalized left (adjoint) eigenfunction
`(-(\tan \tilde{\nu} / \mathrm{Bi}) \cos(\tilde{\nu} x), \sin(\tilde{\nu} x))`. -/
@[nolint defsWithUnderscore]
noncomputable def unnormalizedLeftEigenfn (Bi : ℝ) (νtilde : ℂ) (x : ℝ) : ℂ × ℂ :=
  (-Complex.tan νtilde / (Bi : ℂ) * Complex.cos (νtilde * x), Complex.sin (νtilde * x))

/-- First component of `unnormalizedLeftEigenfn`. -/
@[simp]
theorem unnormalizedLeftEigenfn_fst (Bi : ℝ) (νtilde : ℂ) (x : ℝ) :
    (unnormalizedLeftEigenfn Bi νtilde x).1 =
      -Complex.tan νtilde / (Bi : ℂ) * Complex.cos (νtilde * x) := by
  rfl

/-- Second component of `unnormalizedLeftEigenfn`. -/
@[simp]
theorem unnormalizedLeftEigenfn_snd (Bi : ℝ) (νtilde : ℂ) (x : ℝ) :
    (unnormalizedLeftEigenfn Bi νtilde x).2 = Complex.sin (νtilde * x) := by
  rfl

/-- Exact intertwining `unnormalizedLeftEigenfn Bi νtilde = parityFlip (rightEigenfn Bi νtilde)`. -/
theorem unnormalizedLeftEigenfn_eq_parityFlip (Bi : ℝ) (νtilde : ℂ) :
    unnormalizedLeftEigenfn Bi νtilde = parityFlip (rightEigenfn Bi νtilde) := by
  ext x <;> simp [neg_div, neg_mul]

/-- Denominator `(\tan^2 \tilde{\nu} - \hat{\tau} \mathrm{Bi}^2) +
(\tan^2 \tilde{\nu} + \hat{\tau} \mathrm{Bi}^2) \sin(2\tilde{\nu}) / (2\tilde{\nu})` of the
biorthonormal left-eigenfunction normalization factor. -/
@[nolint defsWithUnderscore]
noncomputable def leftNormDenom (τHat Bi : ℝ) (νtilde : ℂ) : ℂ :=
  (Complex.tan νtilde ^ 2 - (τHat : ℂ) * (Bi : ℂ) ^ 2) +
    (Complex.tan νtilde ^ 2 + (τHat : ℂ) * (Bi : ℂ) ^ 2) *
      (Complex.sin (2 * νtilde) / (2 * νtilde))

/-- Explicit formula for `leftNormDenom`. -/
theorem leftNormDenom_def (τHat Bi : ℝ) (νtilde : ℂ) :
    leftNormDenom τHat Bi νtilde =
      (Complex.tan νtilde ^ 2 - (τHat : ℂ) * (Bi : ℂ) ^ 2) +
        (Complex.tan νtilde ^ 2 + (τHat : ℂ) * (Bi : ℂ) ^ 2) *
          (Complex.sin (2 * νtilde) / (2 * νtilde)) := by
  rfl

/-- Complex conjugation equivariance of `leftNormDenom`. -/
theorem leftNormDenom_star (τHat Bi : ℝ) (νtilde : ℂ) :
    leftNormDenom τHat Bi (star νtilde) = star (leftNormDenom τHat Bi νtilde) := by
  rw [leftNormDenom_def, leftNormDenom_def]
  simp only [RCLike.star_def, Complex.tan_conj, map_add, map_sub, map_mul, map_pow, map_div₀,
    map_ofNat, Complex.conj_ofReal, ← Complex.sin_conj]

/-- Left-eigenfunction biorthonormalization factor `\tilde{N}^{(s,χ)} = -2 Bi^2 / leftNormDenom`. -/
@[nolint defsWithUnderscore]
noncomputable def leftNormFactor (τHat Bi : ℝ) (νtilde : ℂ) : ℂ :=
  -(2 * (Bi : ℂ) ^ 2) / leftNormDenom τHat Bi νtilde

/-- Explicit formula for `leftNormFactor`. -/
theorem leftNormFactor_def (τHat Bi : ℝ) (νtilde : ℂ) :
    leftNormFactor τHat Bi νtilde = -(2 * (Bi : ℂ) ^ 2) / leftNormDenom τHat Bi νtilde := by
  rfl

/-- Complex conjugation equivariance of `leftNormFactor`. -/
theorem leftNormFactor_star (τHat Bi : ℝ) (νtilde : ℂ) :
    leftNormFactor τHat Bi (star νtilde) = star (leftNormFactor τHat Bi νtilde) := by
  rw [leftNormFactor_def, leftNormFactor_def, leftNormDenom_star]
  simp [RCLike.star_def]

/-- Characterization of nonvanishing of `leftNormFactor` when `Bi ≠ 0`. -/
theorem leftNormFactor_ne_zero_iff {τHat Bi : ℝ} (hBi : Bi ≠ 0) (νtilde : ℂ) :
    leftNormFactor τHat Bi νtilde ≠ 0 ↔ leftNormDenom τHat Bi νtilde ≠ 0 := by
  rw [leftNormFactor_def, div_ne_zero_iff]
  exact and_iff_right
    (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hBi))))

/-- Normalized left (adjoint) eigenfunction
`\tilde{Ψ}_{\tilde{\nu}}(x) = \tilde{N}^{(s,χ)} \cdot unnormalizedLeftEigenfn Bi \tilde{\nu} x`. -/
@[nolint defsWithUnderscore]
noncomputable def leftEigenfn (τHat Bi : ℝ) (νtilde : ℂ) (x : ℝ) : ℂ × ℂ :=
  leftNormFactor τHat Bi νtilde • unnormalizedLeftEigenfn Bi νtilde x

/-- Scalar-multiple representation of `leftEigenfn`. -/
theorem leftEigenfn_apply (τHat Bi : ℝ) (νtilde : ℂ) (x : ℝ) :
    leftEigenfn τHat Bi νtilde x =
      leftNormFactor τHat Bi νtilde • unnormalizedLeftEigenfn Bi νtilde x := by
  rfl

/-- First component of `leftEigenfn`. -/
@[simp]
theorem leftEigenfn_fst (τHat Bi : ℝ) (νtilde : ℂ) (x : ℝ) :
    (leftEigenfn τHat Bi νtilde x).1 =
      leftNormFactor τHat Bi νtilde *
        (-Complex.tan νtilde / (Bi : ℂ) * Complex.cos (νtilde * x)) := by
  rfl

/-- Second component of `leftEigenfn`. -/
@[simp]
theorem leftEigenfn_snd (τHat Bi : ℝ) (νtilde : ℂ) (x : ℝ) :
    (leftEigenfn τHat Bi νtilde x).2 =
      leftNormFactor τHat Bi νtilde * Complex.sin (νtilde * x) := by
  rfl

/-! ### Complete spectral characterization, 1D eigenspaces, and `ν → 0` limit -/

/-- Every nonzero root `ν` of `transcendentalEq τHat Bi ν = 0` generates a right eigenpair
`(eigenvalueOfRoot Bi ν, rightEigenfn Bi ν)`. -/
theorem isRightEigenpair_rightEigenfn {τHat Bi : ℝ} {ν : ℂ}
    (hτ : 0 < τHat) (hBi : 0 < Bi) (hν : ν ≠ 0) (htr : transcendentalEq τHat Bi ν = 0) :
    IsRightEigenpair τHat Bi (eigenvalueOfRoot Bi ν) (rightEigenfn Bi ν) := by
  have hcos : Complex.cos ν ≠ 0 := cos_ne_zero_of_transcendentalEq hν htr
  have hsin : Complex.sin ν ≠ 0 := sin_ne_zero_of_transcendentalEq hτ hBi hν htr
  have htan : Complex.tan ν ≠ 0 := by rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hsin hcos
  have hτc : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hBic : (Bi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBi.ne'
  have hdisp := (neg_sq_eq_eigenvalueOfRoot_quad_iff hν hsin).mpr htr
  rw [isRightEigenpair_iff, diffOnUnitInterval_iff, rightBC_iff]
  refine ⟨⟨(fun x _ ↦ (hasDerivAt_cos_mul_ofReal ν x).differentiableAt.differentiableWithinAt
    |>.const_mul _), fun x _ ↦
      (hasDerivAt_sin_mul_ofReal ν x).differentiableAt.differentiableWithinAt⟩,
    ⟨by simp, ?_⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, fun h0 ↦ hsin (by simpa using congrArg Prod.snd h0)⟩,
    fun x hx ↦ ?_⟩
  · simp only [rightEigenfn_snd, rightEigenfn_fst, Complex.ofReal_one, mul_one,
      Complex.tan_eq_sin_div_cos]
    field_simp
  · have hu := uniqueDiffOn_Icc zero_lt_one x hx
    have hdc := (((hasDerivAt_cos_mul_ofReal ν x).hasDerivWithinAt).const_mul
      (Complex.tan ν / (Bi : ℂ))).derivWithin hu
    have hds := (hasDerivAt_sin_mul_ofReal ν x).hasDerivWithinAt.derivWithin hu
    ext
    · simp only [mcvOp_fst, rightEigenfn_snd, Prod.smul_fst, rightEigenfn_fst, smul_eq_mul,
        eigenvalueOfRoot_apply, hds]
      field_simp
    · simp only [mcvOp_snd, rightEigenfn_fst, rightEigenfn_snd, Prod.smul_snd, smul_eq_mul, hdc]
      have hmu_ne : eigenvalueOfRoot Bi ν ≠ 0 :=
        div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hBic) hν) htan
      have htan_eq : Complex.tan ν * ν =
          (Bi : ℂ) * (1 + (τHat : ℂ) * eigenvalueOfRoot Bi ν) := by
        have h1 : Complex.tan ν / (Bi : ℂ) * ν = 1 + (τHat : ℂ) * eigenvalueOfRoot Bi ν := by
          rw [← mul_div_cancel_left₀ (1 + (τHat : ℂ) * eigenvalueOfRoot Bi ν) hmu_ne, ← hdisp]
          simp only [eigenvalueOfRoot_apply]; field_simp
        field_simp at h1; linear_combination h1
      have hquad : -(1 / (τHat : ℂ)) * (Complex.tan ν / (Bi : ℂ) * (-ν)) - 1 / (τHat : ℂ) =
          eigenvalueOfRoot Bi ν := by
        rw [show Complex.tan ν / (Bi : ℂ) * (-ν) = -(Complex.tan ν * ν) / (Bi : ℂ) by ring,
          htan_eq]
        field_simp; ring
      linear_combination Complex.sin (ν * x) * hquad

/-- Every nonzero root `νtilde` of `transcendentalEq τHat Bi νtilde = 0` generates an unnormalized
adjoint eigenpair `(eigenvalueOfRoot Bi νtilde, unnormalizedLeftEigenfn Bi νtilde)`. -/
theorem isAdjointEigenpair_unnormalizedLeftEigenfn {τHat Bi : ℝ} {νtilde : ℂ}
    (hτ : 0 < τHat) (hBi : 0 < Bi) (hν : νtilde ≠ 0)
    (htr : transcendentalEq τHat Bi νtilde = 0) :
    IsAdjointEigenpair τHat Bi (eigenvalueOfRoot Bi νtilde)
      (unnormalizedLeftEigenfn Bi νtilde) := by
  rw [unnormalizedLeftEigenfn_eq_parityFlip, isAdjointEigenpair_iff_rightEigenpair_parityFlip,
    parityFlip_parityFlip]
  exact isRightEigenpair_rightEigenfn hτ hBi hν htr

/-- Every nonzero root `νtilde` of `transcendentalEq τHat Bi νtilde = 0` with
`leftNormDenom τHat Bi νtilde ≠ 0` generates a normalized adjoint eigenpair
`(eigenvalueOfRoot Bi νtilde, leftEigenfn τHat Bi νtilde)`. -/
theorem isAdjointEigenpair_leftEigenfn {τHat Bi : ℝ} {νtilde : ℂ}
    (hτ : 0 < τHat) (hBi : 0 < Bi) (hν : νtilde ≠ 0)
    (htr : transcendentalEq τHat Bi νtilde = 0) (hden : leftNormDenom τHat Bi νtilde ≠ 0) :
    IsAdjointEigenpair τHat Bi (eigenvalueOfRoot Bi νtilde) (leftEigenfn τHat Bi νtilde) := by
  rw [isAdjointEigenpair_iff_rightEigenpair_parityFlip]
  have hflip : parityFlip (leftEigenfn τHat Bi νtilde) =
      fun x ↦ leftNormFactor τHat Bi νtilde • rightEigenfn Bi νtilde x := by
    ext x
    · simp only [parityFlip_fst, leftEigenfn_fst, Prod.smul_fst, rightEigenfn_fst, smul_eq_mul]
      ring
    · simp
  rw [hflip]
  exact isRightEigenpair_smul ((leftNormFactor_ne_zero_iff hBi.ne' νtilde).mpr hden)
    (isRightEigenpair_rightEigenfn hτ hBi hν htr)

private theorem exp_linear_comb_const_of_rightEigenpair {τHat Bi : ℝ} {μ s : ℂ}
    {Ψ : ℝ → ℂ × ℂ} (hτ : τHat ≠ 0) (h : IsRightEigenpair τHat Bi μ Ψ)
    (hs : s ^ 2 = μ * (1 + (τHat : ℂ) * μ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Complex.exp (s * x) * (s * (Ψ x).2 + μ * (Ψ x).1) = μ * (Ψ 0).1 := by
  have hcomp := fun {y} hy ↦ rightEigenpair_componentwise hτ h (x := y) hy
  rw [isRightEigenpair_iff, diffOnUnitInterval_iff, rightBC_iff] at h
  rcases h with ⟨⟨hd1, hd2⟩, ⟨hbc0, -⟩, -⟩
  let g : ℝ → ℂ := fun y ↦ Complex.exp (s * y) * (s * (Ψ y).2 + μ * (Ψ y).1)
  have hdiff : DifferentiableOn ℝ g (Icc 0 1) := fun y hy ↦
    ((hasDerivAt_exp_mul_ofReal s y).hasDerivWithinAt.mul
      (((hd2 y hy).hasDerivWithinAt.const_mul s).add
        ((hd1 y hy).hasDerivWithinAt.const_mul μ))).differentiableWithinAt
  have hderiv : ∀ y ∈ Icc (0 : ℝ) 1, derivWithin g (Icc 0 1) y = 0 := fun y hy ↦
    ((((hasDerivAt_exp_mul_ofReal s y).hasDerivWithinAt).mul
      (((hd2 y hy).hasDerivWithinAt.const_mul s).add
        ((hd1 y hy).hasDerivWithinAt.const_mul μ))
      |>.congr_deriv (by
        dsimp; rw [(hcomp hy).1, (hcomp hy).2]
        linear_combination Complex.exp (s * y) * (Ψ y).2 * hs)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one y hy))
  have h0 := eq_const_of_derivWithin_Icc_eq_zero hdiff hderiv hx
  dsimp [g] at h0
  rw [h0, hbc0]; simp

/-- Complete generic right eigenpair characterization (`μ ≠ 0` and `1 + \hat{τ} μ ≠ 0`): every
generic right eigenpair arises from a root `ν` in `InRootHalfPlane` of `transcendentalEq τHat Bi`,
with eigenvalue `μ = eigenvalueOfRoot Bi ν` and eigenspace spanned by `rightEigenfn Bi ν`. -/
theorem isRightEigenpair_generic_iff {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {μ : ℂ} (hμ0 : μ ≠ 0) (hμ1 : 1 + (τHat : ℂ) * μ ≠ 0) {Ψ : ℝ → ℂ × ℂ} :
    IsRightEigenpair τHat Bi μ Ψ ↔
      ∃ ν : ℂ, InRootHalfPlane ν ∧ transcendentalEq τHat Bi ν = 0 ∧
        μ = eigenvalueOfRoot Bi ν ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ Icc 0 1, Ψ x = c • rightEigenfn Bi ν x := by
  constructor
  · intro h
    obtain ⟨ν, ⟨hν_hp, hν_sq⟩, -⟩ :=
      existsUnique_inRootHalfPlane_neg_sq (mul_ne_zero hμ0 hμ1)
    have hν0 : ν ≠ 0 := hν_hp.ne_zero
    have hs_pos : (Complex.I * ν) ^ 2 = μ * (1 + (τHat : ℂ) * μ) := by
      rw [mul_pow, Complex.I_sq, ← hν_sq]; ring
    have hs_neg : (-Complex.I * ν) ^ 2 = μ * (1 + (τHat : ℂ) * μ) := by
      rw [mul_pow, neg_sq, Complex.I_sq, ← hν_sq]; ring
    have hplus : ∀ x ∈ Icc (0 : ℝ) 1,
        Complex.I * ν * (Ψ x).2 + μ * (Ψ x).1 =
          μ * (Ψ 0).1 * Complex.exp (-Complex.I * ν * x) := fun x hx ↦ by
      have hp := exp_linear_comb_const_of_rightEigenpair hτ.ne' h hs_pos hx
      calc Complex.I * ν * (Ψ x).2 + μ * (Ψ x).1
          = Complex.exp (-(Complex.I * ν * x)) *
              (Complex.exp (Complex.I * ν * x) * (Complex.I * ν * (Ψ x).2 + μ * (Ψ x).1)) := by
            rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        _ = μ * (Ψ 0).1 * Complex.exp (-Complex.I * ν * x) := by rw [hp]; ring_nf
    have hminus : ∀ x ∈ Icc (0 : ℝ) 1,
        -Complex.I * ν * (Ψ x).2 + μ * (Ψ x).1 =
          μ * (Ψ 0).1 * Complex.exp (Complex.I * ν * x) := fun x hx ↦ by
      have hm := exp_linear_comb_const_of_rightEigenpair hτ.ne' h hs_neg hx
      have hm' : Complex.exp (-(Complex.I * ν * x)) *
          (-Complex.I * ν * (Ψ x).2 + μ * (Ψ x).1) = μ * (Ψ 0).1 := by simpa [neg_mul] using hm
      calc -Complex.I * ν * (Ψ x).2 + μ * (Ψ x).1
          = Complex.exp (Complex.I * ν * x) *
              (Complex.exp (-(Complex.I * ν * x)) * (-Complex.I * ν * (Ψ x).2 + μ * (Ψ x).1)) := by
            rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
        _ = μ * (Ψ 0).1 * Complex.exp (Complex.I * ν * x) := by rw [hm']; ring
    set c : ℂ := -(μ / ν) * (Ψ 0).1
    have hΨ0_eq : (Ψ 0).1 = -(ν / μ) * c := by dsimp [c]; field_simp
    have hΨ1_eq : ∀ x ∈ Icc (0 : ℝ) 1, (Ψ x).1 = -(ν / μ) * c * Complex.cos (ν * x) := by
      intro x hx
      have he1 : -(ν * (x : ℂ)) * Complex.I = -Complex.I * ν * x := by ring
      have he2 : ν * (x : ℂ) * Complex.I = Complex.I * ν * x := by ring
      have hsum : 2 * μ * (Ψ x).1 = 2 * μ * ((Ψ 0).1 * Complex.cos (ν * x)) := by
        rw [Complex.cos, he1, he2]; linear_combination hplus x hx + hminus x hx
      rw [mul_left_cancel₀ (mul_ne_zero two_ne_zero hμ0) hsum, hΨ0_eq]
    have hΨ2_eq : ∀ x ∈ Icc (0 : ℝ) 1, (Ψ x).2 = c * Complex.sin (ν * x) := by
      intro x hx
      have he1 : -(ν * (x : ℂ)) * Complex.I = -Complex.I * ν * x := by ring
      have he2 : ν * (x : ℂ) * Complex.I = Complex.I * ν * x := by ring
      have hdiff : 2 * Complex.I * ν * (Ψ x).2 = 2 * Complex.I * ν * (c * Complex.sin (ν * x)) := by
        rw [Complex.sin, he1, he2]; dsimp [c]
        calc 2 * Complex.I * ν * (Ψ x).2
            = (Complex.I * ν * (Ψ x).2 + μ * (Ψ x).1) -
                (-Complex.I * ν * (Ψ x).2 + μ * (Ψ x).1) := by ring
          _ = μ * (Ψ 0).1 * Complex.exp (-Complex.I * ν * x) -
                μ * (Ψ 0).1 * Complex.exp (Complex.I * ν * x) := by rw [hplus x hx, hminus x hx]
          _ = (-Complex.I ^ 2) * (μ * (Ψ 0).1 *
                (Complex.exp (-Complex.I * ν * x) - Complex.exp (Complex.I * ν * x))) := by
              rw [Complex.I_sq]; ring
          _ = 2 * Complex.I * ν * (-(μ / ν) * (Ψ 0).1 *
                ((Complex.exp (-Complex.I * ν * x) - Complex.exp (Complex.I * ν * x)) *
                  Complex.I / 2)) := by field_simp
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hν0) hdiff
    rw [isRightEigenpair_iff, rightBC_iff] at h
    rcases h with ⟨-, ⟨-, hbc1⟩, ⟨x₀, hx₀, hne⟩, -⟩
    have hc_ne : c ≠ 0 := fun hc0 ↦ hne (Prod.ext (by simp [hΨ1_eq x₀ hx₀, hc0])
      (by simp [hΨ2_eq x₀ hx₀, hc0]))
    rw [hΨ1_eq 1 ⟨zero_le_one, le_rfl⟩, hΨ2_eq 1 ⟨zero_le_one, le_rfl⟩] at hbc1
    simp only [Complex.ofReal_one, mul_one] at hbc1
    have hftn : μ * Complex.sin ν = -(Bi : ℂ) * ν * Complex.cos ν := by
      have hc1 : Complex.sin ν = (Bi : ℂ) * (-(ν / μ) * Complex.cos ν) :=
        mul_left_cancel₀ hc_ne (by linear_combination hbc1)
      field_simp at hc1; linear_combination hc1
    have hBic : (Bi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBi.ne'
    have hcos_ne : Complex.cos ν ≠ 0 := fun hcos0 ↦ by
      rw [hcos0, mul_zero] at hftn
      have h1 := Complex.sin_sq_add_cos_sq ν
      rw [(mul_eq_zero.mp hftn).resolve_left hμ0, hcos0] at h1; norm_num at h1
    have hsin_ne : Complex.sin ν ≠ 0 := fun hsin0 ↦ by
      rw [hsin0, mul_zero] at hftn
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hBic) hν0) hcos_ne hftn.symm
    have hμ_eq : μ = eigenvalueOfRoot Bi ν := by
      rw [eigenvalueOfRoot_apply, Complex.tan_eq_sin_div_cos, div_div_eq_mul_div]
      field_simp; linear_combination hftn
    have htr : transcendentalEq τHat Bi ν = 0 := by
      rw [← neg_sq_eq_eigenvalueOfRoot_quad_iff hν0 hsin_ne, ← hμ_eq]; exact hν_sq
    have htan_ne : Complex.tan ν ≠ 0 := by
      rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hsin_ne hcos_ne
    have hratio : -(ν / μ) = Complex.tan ν / (Bi : ℂ) := by
      rw [hμ_eq, eigenvalueOfRoot_apply]; field_simp
    refine ⟨ν, hν_hp, htr, hμ_eq, c, hc_ne, fun x hx ↦ Prod.ext ?_ (by simp [hΨ2_eq x hx])⟩
    simp only [Prod.smul_fst, rightEigenfn_fst, smul_eq_mul, hΨ1_eq x hx, hratio]; ring
  · rintro ⟨ν, hν_hp, htr, rfl, c, hc, hform⟩
    exact (isRightEigenpair_congr hform).mpr
      (isRightEigenpair_smul hc (isRightEigenpair_rightEigenfn hτ hBi hν_hp.ne_zero htr))

/-- Complete classification of ALL right eigenpairs for `\hat{τ} > 0` and `Bi > 0` into either the
special affine mode at `μ = -1 / \hat{τ}` (when `\hat{τ} Bi = 1`) or a generic trigonometric mode
indexed by a root `ν` in `InRootHalfPlane` of `transcendentalEq τHat Bi ν = 0`. -/
theorem isRightEigenpair_iff_classification {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {μ : ℂ} {Ψ : ℝ → ℂ × ℂ} :
    IsRightEigenpair τHat Bi μ Ψ ↔
      (μ = -1 / (τHat : ℂ) ∧ τHat * Bi = 1 ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ Icc 0 1, Ψ x = c • specialRightEigenfn τHat x) ∨
      (∃ ν : ℂ, InRootHalfPlane ν ∧ transcendentalEq τHat Bi ν = 0 ∧
        μ = eigenvalueOfRoot Bi ν ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ Icc 0 1, Ψ x = c • rightEigenfn Bi ν x) := by
  have hτc : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  constructor
  · intro h
    have hμ0 : μ ≠ 0 := fun h0 ↦ rightEigenpair_mu_ne_zero hτ.ne' hBi.ne' (h0 ▸ h)
    by_cases hμ1 : 1 + (τHat : ℂ) * μ = 0
    · left
      have hμ_spec : μ = -1 / (τHat : ℂ) := by field_simp; linear_combination hμ1
      subst hμ_spec
      exact ⟨rfl, (isRightEigenpair_neg_inv_tauHat_iff hτ).mp h⟩
    · exact Or.inr ((isRightEigenpair_generic_iff hτ hBi hμ0 hμ1).mp h)
  · rintro (⟨rfl, hcrit, c, hc, hform⟩ | ⟨ν, hν_hp, htr, rfl, c, hc, hform⟩)
    · exact (isRightEigenpair_neg_inv_tauHat_iff hτ).mpr ⟨hcrit, c, hc, hform⟩
    · exact (isRightEigenpair_congr hform).mpr
        (isRightEigenpair_smul hc (isRightEigenpair_rightEigenfn hτ hBi hν_hp.ne_zero htr))

/-- Complete classification of ALL adjoint (left) eigenpairs for `\hat{τ} > 0` and `Bi > 0` via
`parityFlip`. -/
theorem isAdjointEigenpair_iff_classification {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {μtilde : ℂ} {Ψtilde : ℝ → ℂ × ℂ} :
    IsAdjointEigenpair τHat Bi μtilde Ψtilde ↔
      (μtilde = -1 / (τHat : ℂ) ∧ τHat * Bi = 1 ∧
        ∃ c : ℂ, c ≠ 0 ∧
          ∀ x ∈ Icc 0 1, Ψtilde x = c • parityFlip (specialRightEigenfn τHat) x) ∨
      (∃ νtilde : ℂ, InRootHalfPlane νtilde ∧ transcendentalEq τHat Bi νtilde = 0 ∧
        μtilde = eigenvalueOfRoot Bi νtilde ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ Icc 0 1, Ψtilde x = c • unnormalizedLeftEigenfn Bi νtilde x) := by
  rw [isAdjointEigenpair_iff_rightEigenpair_parityFlip, isRightEigenpair_iff_classification hτ hBi]
  have hflip_eq : ∀ (Φ : ℝ → ℂ × ℂ) (c : ℂ),
      (∀ x ∈ Icc (0 : ℝ) 1, parityFlip Ψtilde x = c • Φ x) ↔
        (∀ x ∈ Icc (0 : ℝ) 1, Ψtilde x = c • parityFlip Φ x) := fun Φ c ↦ by
    constructor <;> intro h x hx <;> specialize h x hx <;> ext
    · have h1 := congrArg Prod.fst h
      simp only [parityFlip_fst, Prod.smul_fst, smul_eq_mul] at h1 ⊢; linear_combination -h1
    · simpa using congrArg Prod.snd h
    · have h1 := congrArg Prod.fst h
      simp only [parityFlip_fst, Prod.smul_fst, smul_eq_mul] at h1 ⊢; linear_combination -h1
    · simpa using congrArg Prod.snd h
  simp only [unnormalizedLeftEigenfn_eq_parityFlip, hflip_eq]

/-- Injectivity (spectral nondegeneracy) of `eigenvalueOfRoot Bi` on roots in `InRootHalfPlane` of
`transcendentalEq τHat Bi`. -/
theorem eigenvalueOfRoot_injOn_roots {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {ν₁ ν₂ : ℂ} (h₁ : InRootHalfPlane ν₁) (h₂ : InRootHalfPlane ν₂)
    (htr₁ : transcendentalEq τHat Bi ν₁ = 0) (htr₂ : transcendentalEq τHat Bi ν₂ = 0)
    (heq : eigenvalueOfRoot Bi ν₁ = eigenvalueOfRoot Bi ν₂) : ν₁ = ν₂ := by
  have hsq₁ := (neg_sq_eq_eigenvalueOfRoot_quad_iff h₁.ne_zero
    (sin_ne_zero_of_transcendentalEq hτ hBi h₁.ne_zero htr₁)).mpr htr₁
  have hsq₂ : -ν₂ ^ 2 = eigenvalueOfRoot Bi ν₁ * (1 + (τHat : ℂ) * eigenvalueOfRoot Bi ν₁) := by
    rw [heq]
    exact (neg_sq_eq_eigenvalueOfRoot_quad_iff h₂.ne_zero
      (sin_ne_zero_of_transcendentalEq hτ hBi h₂.ne_zero htr₂)).mpr htr₂
  have hw : eigenvalueOfRoot Bi ν₁ * (1 + (τHat : ℂ) * eigenvalueOfRoot Bi ν₁) ≠ 0 := by
    rw [← hsq₁]; exact neg_ne_zero.mpr (pow_ne_zero 2 h₁.ne_zero)
  obtain ⟨_, _, huniq⟩ := existsUnique_inRootHalfPlane_neg_sq hw
  exact (huniq ν₁ ⟨h₁, hsq₁⟩).trans (huniq ν₂ ⟨h₂, hsq₂⟩).symm

/-- Every right eigenvalue `μ` of `mcvOp τHat` (`\hat{τ} > 0, Bi > 0`) has a strictly
one-dimensional eigenspace on `[0, 1]`. -/
theorem isRightEigenpair_collinear {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {μ : ℂ} {Ψ₁ Ψ₂ : ℝ → ℂ × ℂ}
    (h₁ : IsRightEigenpair τHat Bi μ Ψ₁) (h₂ : IsRightEigenpair τHat Bi μ Ψ₂) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ Icc 0 1, Ψ₂ x = c • Ψ₁ x := by
  have h_not_both : ∀ {ν : ℂ}, InRootHalfPlane ν → transcendentalEq τHat Bi ν = 0 →
      eigenvalueOfRoot Bi ν ≠ -1 / (τHat : ℂ) := fun hν htr hcontra ↦ by
    have hsq := (neg_sq_eq_eigenvalueOfRoot_quad_iff hν.ne_zero
      (sin_ne_zero_of_transcendentalEq hτ hBi hν.ne_zero htr)).mpr htr
    have hτc : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    rw [hcontra] at hsq
    have hzero : (-1 / (τHat : ℂ)) * (1 + (τHat : ℂ) * (-1 / (τHat : ℂ))) = 0 := by
      field_simp; ring
    exact pow_ne_zero 2 hν.ne_zero (neg_eq_zero.mp (hsq.trans hzero))
  rcases (isRightEigenpair_iff_classification hτ hBi).mp h₁ with
      ⟨hμ, _, c₁, hc₁, hf₁⟩ | ⟨ν₁, hp₁, htr₁, hμ₁, c₁, hc₁, hf₁⟩ <;>
    rcases (isRightEigenpair_iff_classification hτ hBi).mp h₂ with
      ⟨hμ', _, c₂, hc₂, hf₂⟩ | ⟨ν₂, hp₂, htr₂, hμ₂, c₂, hc₂, hf₂⟩
  · exact ⟨c₂ / c₁, div_ne_zero hc₂ hc₁, fun x hx ↦ by
      rw [hf₂ x hx, hf₁ x hx, smul_smul, div_mul_cancel₀ _ hc₁]⟩
  · exact False.elim (h_not_both hp₂ htr₂ (hμ₂.symm.trans hμ))
  · exact False.elim (h_not_both hp₁ htr₁ (hμ₁.symm.trans hμ'))
  · have hν_eq := eigenvalueOfRoot_injOn_roots hτ hBi hp₁ hp₂ htr₁ htr₂ (hμ₁.symm.trans hμ₂)
    subst hν_eq
    exact ⟨c₂ / c₁, div_ne_zero hc₂ hc₁, fun x hx ↦ by
      rw [hf₂ x hx, hf₁ x hx, smul_smul, div_mul_cancel₀ _ hc₁]⟩

/-- Singular limit `eigenvalueOfRoot Bi ν → -Bi` as `ν → 0` (`ν ≠ 0`). -/
theorem tendsto_eigenvalueOfRoot_zero (Bi : ℝ) :
    Tendsto (fun ν : ℂ ↦ eigenvalueOfRoot Bi ν) (𝓝[≠] 0) (𝓝 (-(Bi : ℂ))) := by
  have hd_tan : HasDerivAt Complex.tan 1 0 :=
    (Complex.hasDerivAt_tan (by simp : Complex.cos 0 ≠ 0)).congr_deriv (by simp)
  have hslope : Tendsto (fun ν : ℂ ↦ Complex.tan ν / ν) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd_tan).congr (fun ν ↦ by simp [div_eq_inv_mul])
  have hinv : Tendsto (fun ν : ℂ ↦ ν / Complex.tan ν) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hslope.inv₀ one_ne_zero
  have hmul := hinv.const_mul (-(Bi : ℂ))
  rw [mul_one] at hmul
  exact hmul.congr (fun ν ↦ by simp only [eigenvalueOfRoot_apply]; ring)

/-- Singular limit `(Bi / \tan ν) • rightEigenfn Bi ν x → specialRightEigenfn τHat x` as `ν → 0`
(`ν ≠ 0`) when `\hat{τ} > 0` and `\hat{τ} Bi = 1`. -/
theorem tendsto_rescaled_rightEigenfn_zero {τHat Bi : ℝ} (hτ : 0 < τHat)
    (hcrit : τHat * Bi = 1) (x : ℝ) :
    Tendsto (fun ν : ℂ ↦ ((Bi : ℂ) / Complex.tan ν) • rightEigenfn Bi ν x)
      (𝓝[≠] 0) (𝓝 (specialRightEigenfn τHat x)) := by
  have hBic : (Bi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fun h0 ↦ by simp [h0] at hcrit)
  have hBi_eq : (Bi : ℂ) = 1 / (τHat : ℂ) := by
    have hτc : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    have hcritc : (τHat : ℂ) * (Bi : ℂ) = 1 := by exact_mod_cast hcrit
    field_simp; linear_combination hcritc
  have hd_tan : HasDerivAt Complex.tan 1 0 :=
    (Complex.hasDerivAt_tan (by simp : Complex.cos 0 ≠ 0)).congr_deriv (by simp)
  have hslope_tan : Tendsto (fun ν : ℂ ↦ Complex.tan ν / ν) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd_tan).congr (fun ν ↦ by simp [div_eq_inv_mul])
  have hinv_tan : Tendsto (fun ν : ℂ ↦ ν / Complex.tan ν) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hslope_tan.inv₀ one_ne_zero
  have hev_tan_ne : ∀ᶠ ν : ℂ in 𝓝[≠] 0, Complex.tan ν ≠ 0 := by
    filter_upwards [hslope_tan.eventually_ne one_ne_zero] with ν hne htan0
    exact hne (by simp [htan0])
  have h1 : Tendsto (fun ν : ℂ ↦ (((Bi : ℂ) / Complex.tan ν) • rightEigenfn Bi ν x).1)
      (𝓝[≠] 0) (𝓝 (specialRightEigenfn τHat x).1) := by
    have hcos : Tendsto (fun ν : ℂ ↦ Complex.cos (ν * x)) (𝓝[≠] 0) (𝓝 1) := by
      have hcont : Continuous (fun ν : ℂ ↦ Complex.cos (ν * x)) := by fun_prop
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine hcos.congr' ?_
    filter_upwards [hev_tan_ne] with ν htan
    simp only [Prod.smul_fst, rightEigenfn_fst, smul_eq_mul]; field_simp
  have h2 : Tendsto (fun ν : ℂ ↦ (((Bi : ℂ) / Complex.tan ν) • rightEigenfn Bi ν x).2)
      (𝓝[≠] 0) (𝓝 (specialRightEigenfn τHat x).2) := by
    have hd_sinx : HasDerivAt (fun ν : ℂ ↦ Complex.sin (ν * x)) (x : ℂ) 0 :=
      (((hasDerivAt_id (0 : ℂ)).mul_const (x : ℂ)).csin).congr_deriv (by simp)
    have hslope_sin : Tendsto (fun ν : ℂ ↦ Complex.sin (ν * x) / ν) (𝓝[≠] 0) (𝓝 (x : ℂ)) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hd_sinx).congr (fun ν ↦ by simp [div_eq_inv_mul])
    have hprod := (hinv_tan.const_mul (Bi : ℂ)).mul hslope_sin
    have hlim : (Bi : ℂ) * 1 * (x : ℂ) = (specialRightEigenfn τHat x).2 := by
      rw [specialRightEigenfn_snd, hBi_eq]; ring
    rw [← hlim]
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ν hν
    have hν0 : ν ≠ 0 := hν
    simp only [Prod.smul_snd, rightEigenfn_snd, smul_eq_mul]
    by_cases htan : Complex.tan ν = 0 <;> [simp [htan]; field_simp]
  exact h1.prodMk_nhds h2

/-! ### Appendix A `ω = 2 ν` reparameterization and root-simplicity identity -/

/-- Dimensionless spectral contrast parameter
`ε = (1 - \hat{τ} Bi^2) / (1 + \hat{τ} Bi^2) ∈ (-1, 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def epsParam (τHat Bi : ℝ) : ℝ :=
  (1 - τHat * Bi ^ 2) / (1 + τHat * Bi ^ 2)

/-- Evaluation formula for `epsParam`. -/
@[simp]
theorem epsParam_apply (τHat Bi : ℝ) :
    epsParam τHat Bi = (1 - τHat * Bi ^ 2) / (1 + τHat * Bi ^ 2) := by
  rfl

/-- Strict bounds `-1 < epsParam τHat Bi < 1` for `\hat{τ} > 0` and `Bi > 0`. -/
theorem epsParam_bounds {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi) :
    -1 < epsParam τHat Bi ∧ epsParam τHat Bi < 1 := by
  have hden : 0 < 1 + τHat * Bi ^ 2 := by linarith [mul_pos hτ (sq_pos_of_pos hBi)]
  rw [epsParam_apply, lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor <;> linarith [mul_pos hτ (sq_pos_of_pos hBi)]

/-- Equivalence `epsParam τHat Bi = (1 - Bi) / (1 + Bi) ↔ τHat * Bi = 1` for `\hat{τ} ≥ 0` and
`Bi > 0`. -/
theorem epsParam_eq_iff_tauHat_mul_bi_eq_one {τHat Bi : ℝ} (hτ : 0 ≤ τHat) (hBi : 0 < Bi) :
    epsParam τHat Bi = (1 - Bi) / (1 + Bi) ↔ τHat * Bi = 1 := by
  rw [epsParam_apply, div_eq_div_iff (by nlinarith [sq_nonneg Bi]) (by linarith)]
  exact ⟨fun h ↦ mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℝ) hBi.ne')
    (by linear_combination -h), fun h ↦ by linear_combination -2 * Bi * h⟩

/-- Transformed transcendental root function
`f(ω) = (1 - ε \cos ω) - Bi (1 + ε) (\sin ω / ω)` with `ω = 2 ν`. -/
@[nolint defsWithUnderscore]
noncomputable def omegaTranscendental (Bi ε : ℝ) (ω : ℂ) : ℂ :=
  (1 - (ε : ℂ) * Complex.cos ω) - (Bi : ℂ) * (1 + (ε : ℂ)) * (Complex.sin ω / ω)

/-- Evaluation formula for `omegaTranscendental`. -/
@[simp]
theorem omegaTranscendental_apply (Bi ε : ℝ) (ω : ℂ) :
    omegaTranscendental Bi ε ω =
      (1 - (ε : ℂ) * Complex.cos ω) - (Bi : ℂ) * (1 + (ε : ℂ)) * (Complex.sin ω / ω) := by
  rfl

/-- Unapplied function definition of `omegaTranscendental`. -/
theorem omegaTranscendental_def (Bi ε : ℝ) :
    omegaTranscendental Bi ε = fun ω ↦
      (1 - (ε : ℂ) * Complex.cos ω) - (Bi : ℂ) * (1 + (ε : ℂ)) * (Complex.sin ω / ω) := by
  rfl

/-- Exact algebraic relation between `omegaTranscendental Bi (epsParam τHat Bi) (2 * ν)` and
`transcendentalEq τHat Bi ν` for `\hat{τ} ≥ 0` and `ν ≠ 0`. -/
theorem omegaTranscendental_two_mul {τHat Bi : ℝ} (hτ : 0 ≤ τHat) {ν : ℂ} (hν : ν ≠ 0) :
    omegaTranscendental Bi (epsParam τHat Bi) (2 * ν) =
      -(2 / ((1 + (τHat : ℂ) * (Bi : ℂ) ^ 2) * ν)) * transcendentalEq τHat Bi ν := by
  have hden_r : 1 + τHat * Bi ^ 2 ≠ 0 := by nlinarith [sq_nonneg Bi]
  have hden_c : (1 : ℂ) + (τHat : ℂ) * (Bi : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_r
  have hsin2 : Complex.sin ν ^ 2 = 1 - Complex.cos ν ^ 2 := by
    linear_combination Complex.sin_sq_add_cos_sq ν
  simp only [omegaTranscendental_apply, epsParam_apply, transcendentalEq_apply,
    Complex.cos_two_mul', Complex.sin_two_mul, hsin2]
  push_cast; field_simp; ring

/-- Root equivalence `omegaTranscendental Bi (epsParam τHat Bi) (2 * ν) = 0 ↔
transcendentalEq τHat Bi ν = 0` for `\hat{τ} ≥ 0` and `ν ≠ 0`. -/
theorem omegaTranscendental_two_mul_eq_zero_iff {τHat Bi : ℝ} (hτ : 0 ≤ τHat) {ν : ℂ}
    (hν : ν ≠ 0) :
    omegaTranscendental Bi (epsParam τHat Bi) (2 * ν) = 0 ↔
      transcendentalEq τHat Bi ν = 0 := by
  have hden_r : 1 + τHat * Bi ^ 2 ≠ 0 := by nlinarith [sq_nonneg Bi]
  have hden_c : (1 : ℂ) + (τHat : ℂ) * (Bi : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_r
  rw [omegaTranscendental_two_mul hτ hν, mul_eq_zero]
  exact or_iff_right (neg_ne_zero.mpr (div_ne_zero two_ne_zero (mul_ne_zero hden_c hν)))

/-- Complex derivative of `omegaTranscendental Bi ε` at any nonzero `ω`. -/
theorem hasDerivAt_omegaTranscendental (Bi ε : ℝ) {ω : ℂ} (hω : ω ≠ 0) :
    HasDerivAt (omegaTranscendental Bi ε)
      ((ε : ℂ) * Complex.sin ω -
        (Bi : ℂ) * (1 + (ε : ℂ)) * ((ω * Complex.cos ω - Complex.sin ω) / ω ^ 2)) ω := by
  rw [omegaTranscendental_def]
  have hd1 : HasDerivAt (fun z : ℂ ↦ 1 - (ε : ℂ) * Complex.cos z)
      ((ε : ℂ) * Complex.sin ω) ω :=
    (((Complex.hasDerivAt_cos ω).const_mul (ε : ℂ)).const_sub 1).congr_deriv (by ring)
  have hd_sinc : HasDerivAt (fun z : ℂ ↦ Complex.sin z / z)
      ((ω * Complex.cos ω - Complex.sin ω) / ω ^ 2) ω :=
    ((Complex.hasDerivAt_sin ω).div (hasDerivAt_id ω) hω).congr_deriv (by simp [mul_comm])
  exact hd1.sub (hd_sinc.const_mul ((Bi : ℂ) * (1 + (ε : ℂ))))

/-- Formula for `deriv (omegaTranscendental Bi ε) ω` at any nonzero `ω`. -/
theorem deriv_omegaTranscendental (Bi ε : ℝ) {ω : ℂ} (hω : ω ≠ 0) :
    deriv (omegaTranscendental Bi ε) ω =
      (ε : ℂ) * Complex.sin ω -
        (Bi : ℂ) * (1 + (ε : ℂ)) * ((ω * Complex.cos ω - Complex.sin ω) / ω ^ 2) :=
  (hasDerivAt_omegaTranscendental Bi ε hω).deriv

/-- Exact algebraic simplicity identity connecting `leftNormDenom τHat Bi ν` at any nonzero root `ν`
of `transcendentalEq τHat Bi` to `deriv (omegaTranscendental Bi (epsParam τHat Bi)) (2 * ν)`. -/
theorem cos_sq_mul_leftNormDenom_eq {τHat Bi : ℝ} {ν : ℂ}
    (hτ : 0 ≤ τHat) (hν : ν ≠ 0) (htr : transcendentalEq τHat Bi ν = 0) :
    Complex.cos ν ^ 2 * leftNormDenom τHat Bi ν =
      ((1 + (τHat : ℂ) * (Bi : ℂ) ^ 2) / 2) * Complex.sin (2 * ν) *
        deriv (omegaTranscendental Bi (epsParam τHat Bi)) (2 * ν) := by
  have hcos : Complex.cos ν ≠ 0 := cos_ne_zero_of_transcendentalEq hν htr
  have h2ν : 2 * ν ≠ 0 := mul_ne_zero two_ne_zero hν
  have hden_r : 1 + τHat * Bi ^ 2 ≠ 0 := by nlinarith [sq_nonneg Bi]
  have hden_c : (1 : ℂ) + (τHat : ℂ) * (Bi : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_r
  set T : ℂ := (τHat : ℂ) * (Bi : ℂ) ^ 2
  have heps : (epsParam τHat Bi : ℂ) = (1 - T) / (1 + T) := by
    simp only [epsParam_apply]; push_cast; rfl
  have hbsc : (Bi : ℂ) * (2 * Complex.sin ν * Complex.cos ν) =
      2 * (Complex.sin ν ^ 2 + T * Complex.cos ν ^ 2) * ν := by
    rw [transcendentalEq_apply] at htr; dsimp [T]; linear_combination 2 * htr
  rw [deriv_omegaTranscendental Bi (epsParam τHat Bi) h2ν, leftNormDenom_def, heps]
  change Complex.cos ν ^ 2 * ((Complex.tan ν ^ 2 - T) +
      (Complex.tan ν ^ 2 + T) * (Complex.sin (2 * ν) / (2 * ν))) =
    ((1 + T) / 2) * Complex.sin (2 * ν) *
      ((1 - T) / (1 + T) * Complex.sin (2 * ν) -
        (Bi : ℂ) * (1 + (1 - T) / (1 + T)) *
          ((2 * ν * Complex.cos (2 * ν) - Complex.sin (2 * ν)) / (2 * ν) ^ 2))
  have hrhs : ((1 + T) / 2) * Complex.sin (2 * ν) *
      ((1 - T) / (1 + T) * Complex.sin (2 * ν) -
        (Bi : ℂ) * (1 + (1 - T) / (1 + T)) *
          ((2 * ν * Complex.cos (2 * ν) - Complex.sin (2 * ν)) / (2 * ν) ^ 2)) =
    ((1 - T) / 2) * Complex.sin (2 * ν) ^ 2 -
      ((Bi : ℂ) * Complex.sin (2 * ν)) *
        ((2 * ν * Complex.cos (2 * ν) - Complex.sin (2 * ν)) / (2 * ν) ^ 2) := by
    field_simp; ring
  rw [hrhs, Complex.sin_two_mul, hbsc, Complex.cos_two_mul', Complex.tan_eq_sin_div_cos]
  field_simp
  linear_combination -ν * (Complex.sin ν ^ 2 - T * Complex.cos ν ^ 2) *
    (Complex.sin_sq_add_cos_sq ν)

/-- Nonvanishing of the adjoint normalization denominator `leftNormDenom τHat Bi (star ν)` at a
nonzero root `ν` of `transcendentalEq τHat Bi` (`\hat{τ} > 0, Bi > 0`) is equivalent to simplicity
of the root `2 * ν` of `omegaTranscendental Bi (epsParam τHat Bi)`. -/
theorem leftNormDenom_star_ne_zero_iff {τHat Bi : ℝ} {ν : ℂ}
    (hτ : 0 < τHat) (hBi : 0 < Bi) (hν : ν ≠ 0) (htr : transcendentalEq τHat Bi ν = 0) :
    leftNormDenom τHat Bi (star ν) ≠ 0 ↔
      deriv (omegaTranscendental Bi (epsParam τHat Bi)) (2 * ν) ≠ 0 := by
  rw [leftNormDenom_star, star_ne_zero]
  have hcos : Complex.cos ν ≠ 0 := cos_ne_zero_of_transcendentalEq hν htr
  have hsin : Complex.sin ν ≠ 0 := sin_ne_zero_of_transcendentalEq hτ hBi hν htr
  have hsin2 : Complex.sin (2 * ν) ≠ 0 := by
    rw [Complex.sin_two_mul]; exact mul_ne_zero (mul_ne_zero two_ne_zero hsin) hcos
  have hden_r : 1 + τHat * Bi ^ 2 ≠ 0 := by nlinarith [sq_nonneg Bi]
  have hden_c : (1 : ℂ) + (τHat : ℂ) * (Bi : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_r
  have hfac : ((1 + (τHat : ℂ) * (Bi : ℂ) ^ 2) / 2) * Complex.sin (2 * ν) ≠ 0 :=
    mul_ne_zero (div_ne_zero hden_c two_ne_zero) hsin2
  have hid := cos_sq_mul_leftNormDenom_eq hτ.le hν htr
  exact ⟨fun hden hd0 ↦ mul_ne_zero (pow_ne_zero 2 hcos) hden
      (by rw [hd0, mul_zero] at hid; exact hid),
    fun hd hden0 ↦ mul_ne_zero hfac hd (by rw [hden0, mul_zero] at hid; exact hid.symm)⟩

end Papers.arxiv_2608_13164

end
