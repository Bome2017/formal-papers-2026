module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
public import TauCeti.NumberTheory.ModularForms.Fricke.Normalized

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Data.Nat.Prime.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Foundations for the Level-Two K3 Packet

Level-two modular functions and forms on `Γ₀(2)` for `arXiv:2607.19427v1`, bundled
`ModularForm Γ₀2 k` objects, the `Γ₀(2)` Sturm bound, analytic `q`-expansions and `ℤ⟦q⟧` lifts,
and the formal operators `D = q d/dq` and `U₂` (source Eqs. `\label{eq:def-t-J}`,
`\label{eq:def-C4}`, `\label{eq:def-C6a}`, `\label{eq:def-C6b}`, `\label{eq:tHJ}`, and Section 2).
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Function Matrix.SpecialLinearGroup ModularForm Topology
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.sigma CongruenceSubgroup Manifold MatrixGroups ModularForm
open scoped Pointwise Real

public section

/-! ### 1. Core Level-Two Functions and Normalized Fricke Slash -/

/-- The congruence subgroup `Γ₀(2)` embedded in `GL(2, ℝ)` via `mapGL ℝ`. -/
abbrev Γ₀2 : Subgroup (GL (Fin 2) ℝ) := (CongruenceSubgroup.Gamma0 2).map (mapGL ℝ)
/-- Multiplication by `2` on the upper half-plane, `τ ↦ 2τ`, via `TauCeti.scaleGL 2`. -/
@[expose] noncomputable def scaleTwo (τ : ℍ) : ℍ := TauCeti.scaleGL 2 • τ
@[simp] theorem coe_scaleTwo (τ : ℍ) : (scaleTwo τ : ℂ) = 2 * (τ : ℂ) := by simp [scaleTwo]
@[simp] theorem im_scaleTwo (τ : ℍ) : (scaleTwo τ).im = 2 * τ.im := by
  change ((scaleTwo τ : ℂ)).im = 2 * τ.im; rw [coe_scaleTwo]; simp
theorem mdifferentiable_scaleTwo : MDiff scaleTwo :=
  mdifferentiable_smul (TauCeti.val_det_scaleGL_pos (d := 2))

/-- The `Γ₀(2)` Hauptmodul `t(τ) = (η(2τ) / η(τ)) ^ 24`. -/
@[expose] noncomputable def tFun (τ : ℍ) : ℂ :=
  (ModularForm.eta (2 * (τ : ℂ)) / ModularForm.eta (τ : ℂ)) ^ 24
/-- The weight-two `Γ₀(2)` Eisenstein series `J(τ) = 2 E₂(2τ) - E₂(τ)`. -/
@[expose] noncomputable def JFun (τ : ℍ) : ℂ :=
  2 * EisensteinSeries.E2 (scaleTwo τ) - EisensteinSeries.E2 τ
/-- The level-two eta quotient `H(τ) = η(τ) ^ 4 / η(2τ) ^ 2`. -/
@[expose] noncomputable def HFun (τ : ℍ) : ℂ :=
  ModularForm.eta (τ : ℂ) ^ 4 / ModularForm.eta (2 * (τ : ℂ)) ^ 2
/-- The rescaled Hauptmodul `u(τ) = 64 t(τ)`. -/
@[expose] noncomputable def uFun (τ : ℍ) : ℂ := 64 * tFun τ
/-- The weight-six `Γ₀(2)` form `T(τ) = H(τ) ^ 4 * J(τ)`. -/
@[expose] noncomputable def TcalFun (τ : ℍ) : ℂ := HFun τ ^ 4 * JFun τ
/-- The weight-four meromorphic form `C₄ = (t / (3 (1 + 64 t))) (4 J² - E₄)`. -/
@[expose] noncomputable def C4Fun (τ : ℍ) : ℂ :=
  tFun τ / (3 * (1 + 64 * tFun τ)) * (4 * JFun τ ^ 2 - E₄ τ)
/-- The weight-six meromorphic form
`C₆ₐ = (t (5 + 1408 t + 20480 t²) / (9 (1 - 64 t)³)) (8 J³ + E₆)`. -/
@[expose] noncomputable def C6aFun (τ : ℍ) : ℂ :=
  tFun τ * (5 + 1408 * tFun τ + 20480 * tFun τ ^ 2) / (9 * (1 - 64 * tFun τ) ^ 3) *
    (8 * JFun τ ^ 3 + E₆ τ)
/-- The weight-six meromorphic form `C₆_b = (t (1 - 64 t) / (9 (1 + 64 t)²)) (8 J³ + E₆)`. -/
@[expose] noncomputable def C6bFun (τ : ℍ) : ℂ :=
  tFun τ * (1 - 64 * tFun τ) / (9 * (1 + 64 * tFun τ) ^ 2) * (8 * JFun τ ^ 3 + E₆ τ)
/-- Determinant-normalized weight-`k` Fricke slash `(f |_k W₂)(τ) = (√2)^k (2τ)^(-k) f(-1/(2τ))`. -/
@[expose] noncomputable def frickeSlash (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ) ^ k * (2 * (τ : ℂ)) ^ (-k) * f (TauCeti.frickeGL ℝ 2 • τ)

theorem scaleTwo_def (τ : ℍ) : scaleTwo τ = TauCeti.scaleGL 2 • τ := rfl
theorem tFun_def (τ : ℍ) :
    tFun τ = (ModularForm.eta (2 * (τ : ℂ)) / ModularForm.eta (τ : ℂ)) ^ 24 := rfl
theorem JFun_def (τ : ℍ) : JFun τ = 2 * EisensteinSeries.E2 (scaleTwo τ) - EisensteinSeries.E2 τ :=
  rfl
theorem HFun_def (τ : ℍ) :
    HFun τ = ModularForm.eta (τ : ℂ) ^ 4 / ModularForm.eta (2 * (τ : ℂ)) ^ 2 := rfl
theorem uFun_def (τ : ℍ) : uFun τ = 64 * tFun τ := rfl
theorem TcalFun_def (τ : ℍ) : TcalFun τ = HFun τ ^ 4 * JFun τ := rfl
theorem C4Fun_def (τ : ℍ) :
    C4Fun τ = tFun τ / (3 * (1 + 64 * tFun τ)) * (4 * JFun τ ^ 2 - E₄ τ) := rfl
theorem C6aFun_def (τ : ℍ) :
    C6aFun τ = tFun τ * (5 + 1408 * tFun τ + 20480 * tFun τ ^ 2) / (9 * (1 - 64 * tFun τ) ^ 3) *
      (8 * JFun τ ^ 3 + E₆ τ) := rfl
theorem C6bFun_def (τ : ℍ) :
    C6bFun τ = tFun τ * (1 - 64 * tFun τ) / (9 * (1 + 64 * tFun τ) ^ 2) *
      (8 * JFun τ ^ 3 + E₆ τ) := rfl
theorem frickeSlash_def (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    frickeSlash k f τ =
      ((Real.sqrt 2 : ℝ) : ℂ) ^ k * (2 * (τ : ℂ)) ^ (-k) * f (TauCeti.frickeGL ℝ 2 • τ) := rfl

theorem coe_frickeGL_two_smul (τ : ℍ) :
    ((TauCeti.frickeGL ℝ 2 • τ : ℍ) : ℂ) = -1 / (2 * (τ : ℂ)) := by
  rw [coe_smul_of_det_pos (TauCeti.val_det_frickeGL_pos (K := ℝ) (N := 2))]
  simp [num, denom, TauCeti.coe_frickeGL]

private lemma ofReal_sqrt_two_zpow_two : (((Real.sqrt 2 : ℝ) : ℂ) ^ (2 : ℤ)) = 2 := by
  rw [zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- `frickeSlash` agrees with `TauCeti.atkinLehnerNormalizer 2 k • (f ∣[k] frickeGL ℝ 2)`. -/
theorem frickeSlash_eq_atkinLehnerNormalizer_smul_slash (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    frickeSlash k f τ = (TauCeti.atkinLehnerNormalizer 2 k • (f ∣[k] TauCeti.frickeGL ℝ 2)) τ := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  rw [Pi.smul_apply, smul_eq_mul, slash_apply,
    σ_eq_refl_of_det_pos (TauCeti.val_det_frickeGL_pos (K := ℝ) (N := 2)),
    ContinuousAlgEquiv.refl_apply, TauCeti.val_det_frickeGL, TauCeti.atkinLehnerNormalizer_def,
    frickeSlash, show denom (TauCeti.frickeGL ℝ 2) τ = 2 * (τ : ℂ) by
      simp [denom, TauCeti.coe_frickeGL]]
  simp only [Nat.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.ofReal_ofNat]
  rw [← ofReal_sqrt_two_zpow_two, ← zpow_mul, ← mul_assoc,
    mul_comm (((Real.sqrt 2 : ℝ) : ℂ) ^ (2 - k)), mul_assoc (f _), ← zpow_add₀ hs2,
    show 2 * (k - 1) + (2 - k) = k by ring]; ring

theorem frickeSlash_even (m : ℤ) (f : ℍ → ℂ) (τ : ℍ) : frickeSlash (2 * m) f τ =
    (2 : ℂ) ^ m * (2 * (τ : ℂ)) ^ (-(2 * m)) * f (TauCeti.frickeGL ℝ 2 • τ) := by
  rw [frickeSlash, zpow_mul, ofReal_sqrt_two_zpow_two]

theorem frickeSlash_eq_normalizedFrickeOperator (k : ℤ)
    (f : ModularForm ((CongruenceSubgroup.Gamma1 2).map (mapGL ℝ)) k) (τ : ℍ) :
    frickeSlash k f τ = TauCeti.normalizedFrickeOperator (N := 2) k f τ := by
  rw [frickeSlash_eq_atkinLehnerNormalizer_smul_slash]
  exact congrFun (TauCeti.coe_normalizedFrickeOperator (N := 2) k f).symm τ

/-! ### 2. Nonvanishing, Euler Products, Holomorphicity, and Periodicity -/

theorem eta_ne_zero (τ : ℍ) : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.2
theorem eta_two_mul_ne_zero (τ : ℍ) : ModularForm.eta (2 * (τ : ℂ)) ≠ 0 := by
  rw [← coe_scaleTwo]; exact eta_ne_zero (scaleTwo τ)
theorem tFun_ne_zero (τ : ℍ) : tFun τ ≠ 0 :=
  pow_ne_zero 24 (div_ne_zero (eta_two_mul_ne_zero τ) (eta_ne_zero τ))
theorem HFun_ne_zero (τ : ℍ) : HFun τ ≠ 0 :=
  div_ne_zero (pow_ne_zero 4 (eta_ne_zero τ)) (pow_ne_zero 2 (eta_two_mul_ne_zero τ))

/-- Euler product formula `t(τ) = q ∏_{n ≥ 1} (1 + qⁿ)²⁴`, with `q = e^{2π i τ}`. -/
theorem tFun_eq_qParam_mul_tprod (τ : ℍ) : tFun τ =
    Periodic.qParam 1 (τ : ℂ) * (∏' n : ℕ, (1 + Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ 24 := by
  rw [tFun, TauCeti.ModularForm.eta_two_mul τ.im_pos,
    show Complex.exp (2 * Real.pi * I * (τ : ℂ)) = Periodic.qParam 1 (τ : ℂ) by
      simp [Periodic.qParam],
    mul_div_right_comm, mul_div_cancel_right₀ _ (eta_ne_zero τ), mul_pow,
    show Complex.exp (Real.pi * I * (τ : ℂ) / 12) ^ 24 = Periodic.qParam 1 (τ : ℂ) by
      rw [← Complex.exp_nat_mul, Periodic.qParam]; congr 1; push_cast; ring]

/-- Euler product formula `H(τ) = (∏_{n ≥ 1} (1 - qⁿ))² / (∏_{n ≥ 1} (1 + qⁿ))²`. -/
theorem HFun_eq_tprod (τ : ℍ) : HFun τ = (∏' n : ℕ, (1 - Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ 2 /
    (∏' n : ℕ, (1 + Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ 2 := by
  rw [HFun, TauCeti.ModularForm.eta_two_mul τ.im_pos, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    show Complex.exp (2 * Real.pi * I * (τ : ℂ) / 24) = Complex.exp (Real.pi * I * (τ : ℂ) / 12) by
      congr 1; ring,
    show Complex.exp (2 * Real.pi * I * (τ : ℂ)) = Periodic.qParam 1 (τ : ℂ) by
      simp [Periodic.qParam]]
  field_simp [Complex.exp_ne_zero _,
    TauCeti.tprod_one_sub_pow_ne_zero (Periodic.norm_qParam_lt_one one_pos τ.im_pos)]

private lemma mdifferentiable_eta_coe : MDiff (fun τ : ℍ ↦ ModularForm.eta (τ : ℂ)) :=
  mdifferentiable_iff.mpr (DifferentiableOn.congr (fun _ hz ↦
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt)
    fun _ hz ↦ by simp [ofComplex_apply_of_im_pos hz])
private lemma mdifferentiable_eta_two_mul : MDiff (fun τ : ℍ ↦ ModularForm.eta (2 * (τ : ℂ))) := by
  simpa [comp_def] using mdifferentiable_eta_coe.comp mdifferentiable_scaleTwo
theorem mdifferentiable_tFun : MDiff tFun :=
  (mdifferentiable_eta_two_mul.div mdifferentiable_eta_coe eta_ne_zero).pow 24
theorem mdifferentiable_HFun : MDiff HFun :=
  (mdifferentiable_eta_coe.pow 4).div (mdifferentiable_eta_two_mul.pow 2)
    fun τ ↦ pow_ne_zero 2 (eta_two_mul_ne_zero τ)
theorem mdifferentiable_JFun : MDiff JFun :=
  (mdifferentiable_const.mul (E2_mdifferentiable.comp mdifferentiable_scaleTwo)).sub
    E2_mdifferentiable
theorem mdifferentiable_uFun : MDiff uFun := mdifferentiable_const.mul mdifferentiable_tFun
theorem mdifferentiable_TcalFun : MDiff TcalFun :=
  (mdifferentiable_HFun.pow 4).mul mdifferentiable_JFun

private lemma qParam_one_vadd_one (τ : ℍ) :
    Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = Periodic.qParam 1 (τ : ℂ) := by
  rw [coe_vadd, Complex.ofReal_one, Periodic.qParam, Periodic.qParam, Complex.ofReal_one,
    div_one, div_one, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
theorem periodic_tFun : Periodic (tFun ∘ ofComplex) 1 := periodic_comp_ofComplex fun τ ↦ by
  rw [tFun_eq_qParam_mul_tprod, tFun_eq_qParam_mul_tprod, qParam_one_vadd_one]
theorem periodic_HFun : Periodic (HFun ∘ ofComplex) 1 := periodic_comp_ofComplex fun τ ↦ by
  rw [HFun_eq_tprod, HFun_eq_tprod, qParam_one_vadd_one]
theorem periodic_uFun : Periodic (uFun ∘ ofComplex) 1 := fun z ↦ congrArg (64 * ·) (periodic_tFun z)

/-! ### 3. Generators of `Γ₀(2)`, Bundled Modular Forms, and the Sturm Bound -/

/-- The lower-triangular generator `V = !![1, 0; 2, 1] ∈ Γ₀(2)`. -/
@[expose] def matV : SL(2, ℤ) :=
  ⟨Matrix.of ![![1, 0], ![2, 1]], by norm_num [Matrix.det_fin_two]⟩
theorem coe_matV : (matV : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] := rfl
theorem matV_mem_Gamma0_two : matV ∈ CongruenceSubgroup.Gamma0 2 := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; simp [matV]

private lemma coe_matV_zpow_pm {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ((matV ^ s : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2 * s, 1] := by
  rcases hs with rfl | rfl
  · simp [coe_matV]
  · rw [zpow_neg_one]; simp [coe_inv, coe_matV, Matrix.adjugate_fin_two]

private lemma coe_S_inv :
    ((ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] := by
  simp [coe_inv, ModularGroup.coe_S, Matrix.adjugate_fin_two]

private lemma Gamma0_two_mem_closure_aux :
    ∀ n : ℕ, ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 2 →
      (γ 1 0).natAbs + (γ 1 1).natAbs = n →
      γ ∈ Subgroup.closure ({ModularGroup.T, matV, (-1 : SL(2, ℤ))} : Set SL(2, ℤ)) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro γ hγ hn
    set K := Subgroup.closure ({ModularGroup.T, matV, (-1 : SL(2, ℤ))} : Set SL(2, ℤ))
    have hT : ModularGroup.T ∈ K := Subgroup.subset_closure (by simp)
    have hV : matV ∈ K := Subgroup.subset_closure (by simp)
    have hNeg : (-1 : SL(2, ℤ)) ∈ K := Subgroup.subset_closure (by simp)
    have hdet := fin_two_mul_sub_mul_eq_one γ
    obtain ⟨k, hk⟩ := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ; push_cast at hk
    by_cases hc0 : γ 1 0 = 0
    · rw [hc0, mul_zero, sub_zero] at hdet
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
      · exact (show γ = ModularGroup.T ^ (γ 0 1) by ext i j; fin_cases i <;> fin_cases j <;>
          simp [ModularGroup.coe_T_zpow, h00, h11, hc0]) ▸ zpow_mem hT _
      · exact (show γ = (-1 : SL(2, ℤ)) * ModularGroup.T ^ (-(γ 0 1)) by ext i j; fin_cases i <;>
          fin_cases j <;> simp [ModularGroup.coe_T_zpow, h00, hc0, h11]) ▸
          mul_mem hNeg (zpow_mem hT _)
    · have hd_odd : ¬ (2 : ℤ) ∣ γ 1 1 := fun ⟨m, hm⟩ ↦ by
        have h21 : (2 : ℤ) ∣ 1 := ⟨γ 0 0 * m - γ 0 1 * k, by rw [hk, hm] at hdet; linarith⟩
        omega
      have hne_abs : (γ 1 0).natAbs ≠ (γ 1 1).natAbs := fun heq ↦ by
        rcases Int.natAbs_eq_natAbs_iff.mp heq.symm with h | h <;>
          [exact hd_odd ⟨k, by omega⟩; exact hd_odd ⟨-k, by omega⟩]
      let s : ℤ := if (0 < γ 1 0 ∧ 0 < γ 1 1) ∨ (γ 1 0 < 0 ∧ γ 1 1 < 0) then -1 else 1
      have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
      rcases lt_or_gt_of_ne hne_abs with hlt | hgt
      · let γ' := γ * ModularGroup.T ^ s
        have hrow : γ' 1 0 = γ 1 0 ∧ γ' 1 1 = γ 1 1 + s * γ 1 0 :=
          ⟨by simp [γ', Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
              Matrix.mul_apply, Fin.sum_univ_two],
           by simp [γ', Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
              Matrix.mul_apply, Fin.sum_univ_two]; ring⟩
        simpa [γ', mul_assoc, ← zpow_add] using mul_mem (ih _
          (by rw [hrow.1, hrow.2]; dsimp [s]; split_ifs <;> omega) γ'
          (CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr ⟨k, by rw [hrow.1, hk]; norm_cast⟩) rfl)
          (zpow_mem hT (-s))
      · let γ' := γ * matV ^ s
        have hrow : γ' 1 0 = γ 1 0 + 2 * s * γ 1 1 ∧ γ' 1 1 = γ 1 1 :=
          ⟨by simp [γ', Matrix.SpecialLinearGroup.coe_mul, coe_matV_zpow_pm hs,
              Matrix.mul_apply, Fin.sum_univ_two]; ring,
           by simp [γ', Matrix.SpecialLinearGroup.coe_mul, coe_matV_zpow_pm hs,
              Matrix.mul_apply, Fin.sum_univ_two]⟩
        simpa [γ', mul_assoc, ← zpow_add] using mul_mem (ih _
          (by rw [hrow.1, hrow.2]; dsimp [s]; split_ifs <;> omega) γ'
          (CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr
            ⟨k + s * γ 1 1, by rw [hrow.1, hk]; push_cast; ring⟩) rfl) (zpow_mem hV (-s))

/-- `Γ₀(2)` is generated by `T = !![1, 1; 0, 1]`, `V = !![1, 0; 2, 1]`, and `-I`. -/
theorem Gamma0_two_eq_closure : CongruenceSubgroup.Gamma0 2 =
    Subgroup.closure ({ModularGroup.T, matV, (-1 : SL(2, ℤ))} : Set SL(2, ℤ)) := by
  refine le_antisymm (fun γ hγ ↦ Gamma0_two_mem_closure_aux _ γ hγ rfl) ?_
  rw [Subgroup.closure_le]; rintro x (rfl | rfl | rfl)
  · change ModularGroup.T ∈ CongruenceSubgroup.Gamma0 2
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; simp [ModularGroup.T]
  · exact matV_mem_Gamma0_two
  · simp [CongruenceSubgroup.Gamma0_mem]

/-- Weight-`k` slash invariance (even `k`) under `T` and `matV` gives `Γ₀(2)`-invariance. -/
theorem slash_invariant_Gamma0_two_of_T_V {k : ℤ} (hk : Even k) {f : ℍ → ℂ}
    (hT : f ∣[k] ModularGroup.T = f) (hV : f ∣[k] matV = f) : ∀ g ∈ Γ₀2, f ∣[k] g = f := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← SL_slash]
  rw [Gamma0_two_eq_closure] at hγ
  refine Subgroup.closure_induction (p := fun g _ ↦ f ∣[k] g = f) ?_ (SlashAction.slash_one k f)
    (fun _ _ _ _ hx hy ↦ by rw [SlashAction.slash_mul, hx, hy])
    (fun x _ hx ↦ by calc f ∣[k] x⁻¹ = (f ∣[k] x) ∣[k] x⁻¹ := by rw [hx]
      _ = f := by rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]) hγ
  rintro x (rfl | rfl | rfl)
  · exact hT
  · exact hV
  · rw [SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      show mapGL ℝ (-1 : SL(2, ℤ)) = (-1 : GL (Fin 2) ℝ) by
        ext i j; fin_cases i <;> fin_cases j <;> simp, slash_neg_one, hk.neg_one_zpow, one_mul]

/-- A `Γ₀(2)`-invariant function bounded at `∞` and at `0` (via `S`) is bounded at every cusp. -/
theorem bdd_at_cusps_Gamma0_two_of_infty_S {k : ℤ} {f : ℍ → ℂ}
    (hslash : ∀ g ∈ Γ₀2, f ∣[k] g = f) (hinf : IsBoundedAtImInfty f)
    (hS : IsBoundedAtImInfty (f ∣[k] ModularGroup.S)) :
    ∀ {c : OnePoint ℝ}, IsCusp c Γ₀2 → c.IsBoundedAt f k := by
  intro c hc; rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]; intro γ _
  by_cases h2 : (2 : ℤ) ∣ γ 1 0
  · rw [SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      hslash _ (Subgroup.mem_map_of_mem _ (CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr h2))]
    exact hinf
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, (2 : ℤ) ∣ (γ * ModularGroup.T ^ (-j) * ModularGroup.S⁻¹) 1 0 := by
      by_cases hd : (2 : ℤ) ∣ γ 1 1
      · exact ⟨0, by rw [neg_zero, zpow_zero, mul_one, Matrix.SpecialLinearGroup.coe_mul,
          coe_S_inv]; simpa [Matrix.mul_apply, Fin.sum_univ_two] using hd.neg_right⟩
      · refine ⟨1, ?_⟩
        rw [show (γ * ModularGroup.T ^ (-1 : ℤ) * ModularGroup.S⁻¹) 1 0 = γ 1 0 - γ 1 1 by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
            ModularGroup.coe_T_zpow, coe_S_inv]
          simp [Matrix.mul_apply, Fin.sum_univ_two]; ring]
        omega
    let δ : SL(2, ℤ) := γ * ModularGroup.T ^ (-j) * ModularGroup.S⁻¹
    rw [show γ = δ * ModularGroup.S * ModularGroup.T ^ j by simp [δ, mul_assoc],
      SlashAction.slash_mul, SlashAction.slash_mul, SL_slash,
      Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, SL_slash (γ := δ),
      Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      hslash _ (Subgroup.mem_map_of_mem _ (CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr hj))]
    exact hS.slash k (by simp [TauCeti.ModularGroup.mapGL_T_zpow_eq_upperRightHom,
      Matrix.GeneralLinearGroup.upperRightHom_apply])

/-- The weight-two modular form `J(τ) = 2 E₂(2τ) - E₂(τ)` bundled in `ModularForm Γ₀2 2`. -/
@[expose] noncomputable def JMod : ModularForm Γ₀2 2 := -TauCeti.EisensteinSeries.correctedE2 2
@[simp] theorem JMod_apply (τ : ℍ) : JMod τ = JFun τ := by
  rw [JMod, neg_apply, TauCeti.EisensteinSeries.correctedE2_apply, JFun, scaleTwo]; push_cast; ring

private lemma one_mem_strictPeriods_SL : (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
  Subgroup.mem_strictPeriods_iff.mpr ⟨ModularGroup.T, by
    simpa using TauCeti.ModularGroup.mapGL_T_pow_eq_upperRightHom (S := ℝ) 1⟩

theorem periodic_JFun : Periodic (JFun ∘ ofComplex) 1 := by
  rw [show JFun = ⇑JMod from funext fun τ ↦ (JMod_apply τ).symm]
  exact SlashInvariantFormClass.periodic_comp_ofComplex JMod
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
theorem periodic_TcalFun : Periodic (TcalFun ∘ ofComplex) 1 := fun z ↦ by
  have hH := periodic_HFun z; have hJ := periodic_JFun z
  simp only [comp_apply, TcalFun] at hH hJ ⊢; rw [hH, hJ]
theorem periodic_C4Fun : Periodic (C4Fun ∘ ofComplex) 1 := fun z ↦ by
  have ht := periodic_tFun z; have hJ := periodic_JFun z
  have hE := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL z
  simp only [comp_apply, Complex.ofReal_one, C4Fun] at ht hJ hE ⊢; rw [ht, hJ, hE]
theorem periodic_C6aFun : Periodic (C6aFun ∘ ofComplex) 1 := fun z ↦ by
  have ht := periodic_tFun z; have hJ := periodic_JFun z
  have hE := SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL z
  simp only [comp_apply, Complex.ofReal_one, C6aFun] at ht hJ hE ⊢; rw [ht, hJ, hE]
theorem periodic_C6bFun : Periodic (C6bFun ∘ ofComplex) 1 := fun z ↦ by
  have ht := periodic_tFun z; have hJ := periodic_JFun z
  have hE := SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL z
  simp only [comp_apply, Complex.ofReal_one, C6bFun] at ht hJ hE ⊢; rw [ht, hJ, hE]

private lemma eta_add_int (n : ℤ) (z : ℂ) : ModularForm.eta (z + (n : ℂ)) =
    Complex.exp (2 * Real.pi * I * (n : ℂ) / 24) * ModularForm.eta z := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    show Complex.exp (2 * Real.pi * I * (z + (n : ℂ))) = Complex.exp (2 * Real.pi * I * z) by
      rw [mul_add, Complex.exp_add, show 2 * Real.pi * I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * I)
        by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one], ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

private lemma eta_neg_one_div_pow_eight {z : ℂ} (hz : 0 < z.im) :
    ModularForm.eta (-1 / z) ^ 8 = z ^ 4 * ModularForm.eta z ^ 8 := by
  rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, TauCeti.ModularForm.eta_neg_one_div_sq hz]
  calc (-I * z * ModularForm.eta z ^ 2) ^ 4 = (I ^ 2) ^ 2 * z ^ 4 * ModularForm.eta z ^ 8 := by ring
    _ = z ^ 4 * ModularForm.eta z ^ 8 := by rw [Complex.I_sq]; norm_num

/-- The `S`-transformation of `H(τ) ^ 4`: `(H⁴ ∣[4] S)(τ) = 16 η(τ)¹⁶ / η(τ / 2)⁸`. -/
theorem HFun_pow_four_slash_S (τ : ℍ) : ((fun z : ℍ ↦ HFun z ^ 4) ∣[(4 : ℤ)] ModularGroup.S) τ =
    16 * ModularForm.eta (τ : ℂ) ^ 16 / ModularForm.eta ((τ : ℂ) / 2) ^ 8 := by
  have hhalf : 0 < ((τ : ℂ) / 2).im := by simpa [Complex.div_ofNat_im] using half_pos τ.im_pos
  have hScoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [modular_S_smul]; simp [neg_div, one_div]
  rw [SL_slash_apply, ModularGroup.denom_S]; simp only [HFun, hScoe, div_pow, ← pow_mul]
  norm_num only
  rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mul, eta_neg_one_div_pow_eight τ.im_pos,
    show 2 * (-1 / (τ : ℂ)) = -1 / ((τ : ℂ) / 2) by field_simp [τ.ne_zero],
    eta_neg_one_div_pow_eight hhalf, zpow_neg, zpow_ofNat]
  field_simp [τ.ne_zero, ModularForm.eta_ne_zero hhalf]; ring

private lemma HFun_pow_four_slash_Gamma0_two :
    ∀ g ∈ Γ₀2, (fun τ : ℍ ↦ HFun τ ^ 4) ∣[(4 : ℤ)] g = fun τ ↦ HFun τ ^ 4 := by
  refine slash_invariant_Gamma0_two_of_T_V (k := 4) ⟨2, rfl⟩ (funext fun τ ↦ by
    rw [show ModularGroup.T = ModularGroup.T ^ (1 : ℤ) by simp,
      TauCeti.ModularForm.slash_T_zpow_apply]
    simp only [Int.cast_one, HFun_eq_tprod, qParam_one_vadd_one]) ?_
  have hVeq : matV = ModularGroup.S * ModularGroup.T ^ (-2 : ℤ) * ModularGroup.S⁻¹ := by
    apply Matrix.SpecialLinearGroup.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
      ModularGroup.coe_T_zpow, coe_S_inv, coe_matV]
    intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hST : ((fun z : ℍ ↦ HFun z ^ 4) ∣[(4 : ℤ)] ModularGroup.S) ∣[(4 : ℤ)]
      (ModularGroup.T ^ (-2 : ℤ)) = (fun z : ℍ ↦ HFun z ^ 4) ∣[(4 : ℤ)] ModularGroup.S := by
    ext τ; rw [TauCeti.ModularForm.slash_T_zpow_apply, HFun_pow_four_slash_S, HFun_pow_four_slash_S,
      show ((((-2 : ℤ) : ℝ) +ᵥ τ : ℍ) : ℂ) / 2 = (τ : ℂ) / 2 + ((-1 : ℤ) : ℂ) by
        rw [coe_vadd]; push_cast; ring,
      show ((((-2 : ℤ) : ℝ) +ᵥ τ : ℍ) : ℂ) = (τ : ℂ) + ((-2 : ℤ) : ℂ) by
        rw [coe_vadd]; push_cast; ring, eta_add_int (-2), eta_add_int (-1), mul_pow, mul_pow,
      show Complex.exp (2 * Real.pi * I * ((-2 : ℤ) : ℂ) / 24) ^ 16 =
          Complex.exp (2 * Real.pi * I * ((-1 : ℤ) : ℂ) / 24) ^ 8 by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
          ← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub,
          show (16 : ℕ) * (2 * Real.pi * I * ((-2 : ℤ) : ℂ) / 24) - (8 : ℕ) *
            (2 * Real.pi * I * ((-1 : ℤ) : ℂ) / 24) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * I) by
              push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]]
    field_simp [pow_ne_zero 8 (Complex.exp_ne_zero _)]
  rw [hVeq, SlashAction.slash_mul, SlashAction.slash_mul, hST, ← SlashAction.slash_mul,
    mul_inv_cancel, SlashAction.slash_one]

private noncomputable def qPochFun (w q : ℂ) : ℂ := ∏' k : ℕ, (1 - q ^ (k + 1) * w)
private lemma tendsto_qPochFun_qParam (w : ℂ) :
    Tendsto (fun τ : ℍ ↦ qPochFun w (Periodic.qParam 1 (τ : ℂ))) atImInfty (𝓝 1) :=
  TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ : ℍ ↦ w) (qParam_tendsto_atImInfty one_pos)
    (by simpa using (qParam_tendsto_atImInfty one_pos).mul_const w)

private lemma HFun_pow_four_bdd_at_cusps :
    ∀ {c : OnePoint ℝ}, IsCusp c Γ₀2 → c.IsBoundedAt (fun τ : ℍ ↦ HFun τ ^ 4) 4 := by
  refine bdd_at_cusps_Gamma0_two_of_infty_S HFun_pow_four_slash_Gamma0_two ?_ ?_
  · have hH : Tendsto HFun atImInfty (𝓝 1) := by
      simpa only [one_pow, div_one] using (((tendsto_qPochFun_qParam 1).pow 2).div
        ((tendsto_qPochFun_qParam (-1)).pow 2) (by norm_num)).congr fun τ ↦ by
        simp [HFun_eq_tprod, qPochFun, sub_neg_eq_add]
    exact (by simpa using hH.pow 4 : Tendsto (fun τ : ℍ ↦ HFun τ ^ 4) atImInfty (𝓝 1)).isBigO_one ℝ
  · have hS_eq : ∀ τ : ℍ, ((fun z : ℍ ↦ HFun z ^ 4) ∣[(4 : ℤ)] ModularGroup.S) τ =
        16 * Periodic.qParam 2 (τ : ℂ) * qPochFun 1 (Periodic.qParam 1 (τ : ℂ)) ^ 8 /
          (∏' n : ℕ, (1 - Periodic.qParam 2 (τ : ℂ) ^ (2 * n + 1))) ^ 8 := fun τ ↦ by
      rw [HFun_pow_four_slash_S, TauCeti.ModularForm.eta_div_two τ.im_pos,
        TauCeti.ModularForm.eta_eq_exp_mul_tprod,
        show Complex.exp (Real.pi * I * (τ : ℂ)) = Periodic.qParam 2 (τ : ℂ) by
          simp only [Periodic.qParam, ofReal_ofNat]; congr 1; ring,
        show Complex.exp (2 * Real.pi * I * (τ : ℂ)) = Periodic.qParam 1 (τ : ℂ) by
          simp [Periodic.qParam]]
      simp only [qPochFun, mul_one, mul_pow]
      field_simp [Complex.exp_ne_zero _,
        TauCeti.tprod_one_sub_pow_ne_zero (Periodic.norm_qParam_lt_one one_pos τ.im_pos)]
      rw [show Complex.exp (2 * Real.pi * I * (τ : ℂ) / 24) ^ 8 =
          Periodic.qParam 2 (τ : ℂ) * Complex.exp (-(Real.pi * I * (τ : ℂ) / 24)) ^ 8 by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Periodic.qParam, ← Complex.exp_add]
        congr 1; push_cast; ring]; ring
    have hdiv : Tendsto (fun τ : ℍ ↦ 16 * Periodic.qParam 2 (τ : ℂ) *
        qPochFun 1 (Periodic.qParam 1 (τ : ℂ)) ^ 8 /
        (∏' n : ℕ, (1 - Periodic.qParam 2 (τ : ℂ) ^ (2 * n + 1))) ^ 8) atImInfty (𝓝 0) := by
      simpa [Pi.div_def] using (((tendsto_const_nhds.mul (qParam_tendsto_atImInfty two_pos)).mul
        ((tendsto_qPochFun_qParam 1).pow 8)).div
        (((TauCeti.hasDerivAt_tprod_one_sub_pow_odd (𝕜 := ℂ)).continuousAt.tendsto.comp
          (qParam_tendsto_atImInfty two_pos)).pow 8) (by norm_num))
    exact (hdiv.congr fun τ ↦ (hS_eq τ).symm).isBigO_one ℝ

/-- The weight-four modular form `H(τ) ^ 4 = η(τ) ^ 16 / η(2τ) ^ 8` on `Γ₀(2)`. -/
noncomputable def H4Mod : ModularForm Γ₀2 4 where
  toFun τ := HFun τ ^ 4
  slash_action_eq' := HFun_pow_four_slash_Gamma0_two
  holo' := mdifferentiable_HFun.pow 4
  bdd_at_cusps' hc := HFun_pow_four_bdd_at_cusps hc
@[simp] theorem H4Mod_apply (τ : ℍ) : H4Mod τ = HFun τ ^ 4 := by rfl

/-- The Fricke matrix `W₂` normalizes `Γ₀(2)` in `GL(2, ℝ)`. -/
theorem Gamma0_two_inv_conjAct_frickeGL_eq :
    ConjAct.toConjAct (TauCeti.frickeGL ℝ 2)⁻¹ • Γ₀2 = Γ₀2 := by
  ext y; simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, map_inv, inv_inv, Subgroup.mem_map]
  refine ⟨fun ⟨γ, hγ, hγy⟩ ↦ ⟨TauCeti.frickeConjSL ⟨γ, hγ⟩,
      TauCeti.frickeConjSL_mem_Gamma0 ⟨γ, hγ⟩, ?_⟩,
    fun ⟨γ, hγ, hγy⟩ ↦ ⟨TauCeti.frickeConjSL ⟨γ, hγ⟩,
      TauCeti.frickeConjSL_mem_Gamma0 ⟨γ, hγ⟩, by
        rw [← hγy, TauCeti.frickeGL_mul_mapGL ℝ ⟨γ, hγ⟩]; group⟩⟩
  have h := TauCeti.mapGL_mul_frickeGL ℝ ⟨γ, hγ⟩; rw [hγy] at h
  exact (mul_left_cancel (a := TauCeti.frickeGL ℝ 2) (by rw [← h]; group)).symm

/-- The weight-four modular form `H(τ) ^ 4 * t(τ) = η(2τ) ^ 16 / η(τ) ^ 8` on `Γ₀(2)`. -/
noncomputable def H4tMod : ModularForm Γ₀2 4 := (128 : ℂ)⁻¹ • mcast rfl
  (translate H4Mod (TauCeti.frickeGL ℝ 2)) Gamma0_two_inv_conjAct_frickeGL_eq.symm

@[simp] theorem H4tMod_apply (τ : ℍ) : H4tMod τ = HFun τ ^ 4 * tFun τ := by
  have h2τ : 0 < (2 * (τ : ℂ)).im := by rw [← coe_scaleTwo]; exact (scaleTwo τ).im_pos
  rw [H4tMod, smul_apply, smul_eq_mul, mcast_apply rfl _ Gamma0_two_inv_conjAct_frickeGL_eq.symm τ,
    congrFun (coe_translate H4Mod (TauCeti.frickeGL ℝ 2)) τ, slash_apply,
    σ_eq_refl_of_det_pos (TauCeti.val_det_frickeGL_pos (K := ℝ) (N := 2)),
    ContinuousAlgEquiv.refl_apply, TauCeti.val_det_frickeGL,
    show denom (TauCeti.frickeGL ℝ 2) τ = 2 * (τ : ℂ) by simp [denom, TauCeti.coe_frickeGL],
    H4Mod_apply]
  simp only [HFun, tFun, coe_frickeGL_two_smul, Nat.cast_ofNat,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.ofReal_ofNat, div_pow, ← pow_mul]
  norm_num only
  rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mul, eta_neg_one_div_pow_eight h2τ,
    show 2 * (-1 / (2 * (τ : ℂ))) = -1 / (τ : ℂ) by field_simp [τ.ne_zero],
    eta_neg_one_div_pow_eight τ.im_pos, zpow_neg, zpow_ofNat]
  field_simp [τ.ne_zero, eta_ne_zero τ, eta_two_mul_ne_zero τ]; ring

/-- The weight-six modular form `T(τ) = H(τ) ^ 4 * J(τ)` on `Γ₀(2)`. -/
noncomputable def TcalMod : ModularForm Γ₀2 6 := mcast (by decide) (H4Mod.mul JMod)
@[simp] theorem TcalMod_apply (τ : ℍ) : TcalMod τ = TcalFun τ := by
  change H4Mod τ * JMod τ = TcalFun τ; simp [TcalFun]

theorem Gamma0_two_le_SL : Γ₀2 ≤ 𝒮ℒ := by
  simpa [MonoidHom.range_eq_map] using
    Subgroup.map_mono (f := mapGL ℝ) (le_top (a := CongruenceSubgroup.Gamma0 2))
/-- The weight-four level-one Eisenstein series `E₄` restricted to `Γ₀(2)`. -/
@[expose] noncomputable def E4Level2 : ModularForm Γ₀2 4 := restrict Gamma0_two_le_SL E₄
@[simp] theorem E4Level2_apply (τ : ℍ) : E4Level2 τ = E₄ τ := rfl
/-- The weight-six level-one Eisenstein series `E₆` restricted to `Γ₀(2)`. -/
@[expose] noncomputable def E6Level2 : ModularForm Γ₀2 6 := restrict Gamma0_two_le_SL E₆
@[simp] theorem E6Level2_apply (τ : ℍ) : E6Level2 τ = E₆ τ := rfl

/-- **Sturm bound for `Γ₀(2)`**: two weight-`k` modular forms on `Γ₀(2)` whose `q`-expansions at
`∞` agree through index `(3 * k).toNat / 12` are equal. -/
theorem sturm_bound_Gamma0_two {k : ℤ} {f g : ModularForm Γ₀2 k}
    (h : ∀ i ≤ (3 * k).toNat / 12, (qExpansion 1 f).coeff i = (qExpansion 1 g).coeff i) :
    f = g := by
  have hidx : Nat.card (𝒮ℒ ⧸ Γ₀2.subgroupOf 𝒮ℒ) = 3 := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex, MonoidHom.range_eq_map (mapGL ℝ),
      ← Subgroup.relIndex_comap, Subgroup.comap_map_eq_self_of_injective mapGL_injective,
      Subgroup.relIndex_top_right, CongruenceSubgroup.Gamma0_prime_index 2 Nat.prime_two]
  refine eq_of_sturm_bound f g fun i hi ↦ ?_
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 2]
  rw [hidx, mul_comm] at hi; exact h i (by simpa using hi)

/-! ### 4. Analytic `q`-Expansions, Integral Power Series, and Initial Coefficients -/

private lemma analyticAt_qPochFun (w : ℂ) : AnalyticAt ℂ (qPochFun w) 0 :=
  (TauCeti.differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball differentiableOn_id
    (fun _ hq ↦ by simpa [Metric.mem_ball, dist_zero_right] using hq)
    (differentiableOn_const w)).analyticAt (Metric.ball_mem_nhds 0 one_pos)

private lemma cuspFunction_eqOn_ball_of_eq {f : ℍ → ℂ} {g : ℂ → ℂ} (hg : ContinuousAt g 0)
    (heq : ∀ τ : ℍ, f τ = g (Periodic.qParam 1 (τ : ℂ))) :
    Set.EqOn (cuspFunction 1 f) g (Metric.ball 0 1) := by
  have hne : ∀ {q : ℂ}, q ∈ Metric.ball (0 : ℂ) 1 → q ≠ 0 → cuspFunction 1 f q = g q :=
    fun {q} hq hq0 ↦ by
      have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos (mem_ball_zero_iff.mp hq) hq0
      rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, ofComplex_apply_of_im_pos him,
        heq ⟨_, him⟩, Periodic.qParam_right_inv one_ne_zero hq0]
  intro q hq; rcases eq_or_ne q 0 with rfl | hq0
  · refine (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
      ?_ hg).self_of_nhds
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)]
      with w hw hwn; exact hne hwn (Set.mem_compl_singleton_iff.mp hw)
  · exact hne hq hq0

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {U : Set ℂ} (hU : IsOpen U) (n : ℕ) :
    ∀ {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}, TendstoLocallyUniformlyOn F f atTop U →
      (∀ k, DifferentiableOn ℂ (F k) U) →
      TendstoLocallyUniformlyOn (fun k ↦ iteratedDeriv n (F k)) (iteratedDeriv n f) atTop U := by
  induction n with
  | zero => intro _ _ hf _; simpa [iteratedDeriv_zero] using hf
  | succ n ih =>
    intro F f hf hF
    simpa [iteratedDeriv_succ'] using
      ih (hf.deriv (Eventually.of_forall hF) hU) fun k ↦ (hF k).deriv hU

/-- Formal `ℤ`-power-series `∏_{k ≥ 1} (1 - w qᵏ)` constructed via stabilizing finite products. -/
@[expose] noncomputable def qPochSeries (w : ℤ) : PowerSeries ℤ := PowerSeries.mk fun n ↦
  (∏ i ∈ Finset.range n, (1 - Polynomial.C w * Polynomial.X ^ (i + 1))).coeff n
@[simp] theorem coeff_qPochSeries (w : ℤ) (n : ℕ) : (qPochSeries w).coeff n =
    (∏ i ∈ Finset.range n, (1 - Polynomial.C w * Polynomial.X ^ (i + 1))).coeff n := by
  rw [qPochSeries, PowerSeries.coeff_mk]

private lemma cuspFunction_qPochFun_eventuallyEq (w : ℂ) :
    cuspFunction 1 (fun τ : ℍ ↦ qPochFun w (Periodic.qParam 1 (τ : ℂ))) =ᶠ[𝓝 0] qPochFun w :=
  eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos)
    (cuspFunction_eqOn_ball_of_eq (analyticAt_qPochFun w).continuousAt fun _ ↦ rfl)
private lemma analyticAt_cuspFunction_qPochFun (w : ℂ) :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ qPochFun w (Periodic.qParam 1 (τ : ℂ)))) 0 :=
  (analyticAt_qPochFun w).congr (cuspFunction_qPochFun_eventuallyEq w).symm

private lemma qExpansion_qPochFun_eq_map (w : ℤ) :
    qExpansion 1 (fun τ : ℍ ↦ qPochFun (w : ℂ) (Periodic.qParam 1 (τ : ℂ))) =
      (qPochSeries w).map (Int.castRingHom ℂ) := by
  let P : ℕ → Polynomial ℤ := fun N ↦
    ∏ i ∈ Finset.range N, (1 - Polynomial.C w * Polynomial.X ^ (i + 1))
  have hstab : ∀ n N, n ≤ N → (P N).coeff n = (P n).coeff n := fun n N h ↦ by
    induction N, h using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have h0 : (P m * (Polynomial.C w * Polynomial.X ^ (m + 1))).coeff n = 0 := by
        rw [mul_left_comm, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow',
          ite_eq_right (by omega), mul_zero]
      rw [show P (m + 1) = P m * (1 - Polynomial.C w * Polynomial.X ^ (m + 1)) by
        simp [P, Finset.prod_range_succ], mul_sub, mul_one, Polynomial.coeff_sub, h0, sub_zero, ih]
  have hpeval : ∀ N (q : ℂ), ((P N).map (Int.castRingHom ℂ)).eval q =
      ∏ i ∈ Finset.range N, (1 - q ^ (i + 1) * (w : ℂ)) := fun N q ↦ by
    rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_one,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, eq_intCast, mul_comm]
  have hlu : TendstoLocallyUniformlyOn (fun N q ↦ ((P N).map (Int.castRingHom ℂ)).eval q)
      (qPochFun (w : ℂ)) atTop (Metric.ball 0 1) := fun u hu x hx ↦ by
    obtain ⟨t, ht, h⟩ := TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul Metric.isOpen_ball
      continuousOn_id (fun _ hq ↦ by simpa [Metric.mem_ball, dist_zero_right] using hq)
      (continuousOn_const (c := (w : ℂ))) u hu x hx
    exact ⟨t, ht, (tendsto_finset_range.eventually h).mono fun N hN y hy ↦ by
      simpa [qPochFun, hpeval N y] using hN y hy⟩
  ext n; rw [qExpansion_coeff, (cuspFunction_qPochFun_eventuallyEq (w : ℂ)).iteratedDeriv_eq,
    PowerSeries.coeff_map, coeff_qPochSeries]
  have hlim := (tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball n hlu
    fun k ↦ ((P k).map (Int.castRingHom ℂ)).differentiable.differentiableOn).tendsto_at
    (Metric.mem_ball_self one_pos)
  have hconst : Tendsto (fun N ↦ iteratedDeriv n (((P N).map (Int.castRingHom ℂ)).eval) 0) atTop
      (𝓝 ((n.factorial : ℂ) * ((P n).coeff n : ℂ))) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun N hN ↦ by
      dsimp only; rw [Polynomial.iteratedDeriv_eval_zero, Polynomial.coeff_map, hstab n N hN,
        eq_intCast]⟩)
  rw [tendsto_nhds_unique hlim hconst,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]; rfl

/-- `qPochSeries w` has constant coefficient `1` and is a unit in `PowerSeries ℤ`. -/
theorem isUnit_qPochSeries (w : ℤ) : IsUnit (qPochSeries w) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_qPochSeries]; simp

theorem cuspFunction_tFun_eqOn : Set.EqOn (cuspFunction 1 tFun)
    (fun q ↦ q * (∏' n : ℕ, (1 + q ^ (n + 1))) ^ 24) (Metric.ball 0 1) :=
  cuspFunction_eqOn_ball_of_eq (by
    rw [show (fun q : ℂ ↦ q * (∏' n : ℕ, (1 + q ^ (n + 1))) ^ 24) = fun q ↦ q * qPochFun (-1) q ^ 24
      from funext fun q ↦ by simp [qPochFun, sub_neg_eq_add]]
    exact continuousAt_id.mul ((analyticAt_qPochFun (-1)).continuousAt.pow 24))
    tFun_eq_qParam_mul_tprod
theorem analyticAt_cuspFunction_tFun : AnalyticAt ℂ (cuspFunction 1 tFun) 0 :=
  (analyticAt_id.mul ((analyticAt_qPochFun (-1)).pow 24)).congr
    (eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun _ hq ↦ by
      simpa [qPochFun, sub_neg_eq_add] using (cuspFunction_tFun_eqOn hq).symm)
theorem cuspFunction_HFun_eqOn : Set.EqOn (cuspFunction 1 HFun)
    (fun q ↦ (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 / (∏' n : ℕ, (1 + q ^ (n + 1))) ^ 2)
    (Metric.ball 0 1) :=
  cuspFunction_eqOn_ball_of_eq (by
    rw [show (fun q : ℂ ↦ (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 /
        (∏' n : ℕ, (1 + q ^ (n + 1))) ^ 2) = fun q ↦ qPochFun 1 q ^ 2 / qPochFun (-1) q ^ 2
      from funext fun q ↦ by simp [qPochFun, sub_neg_eq_add]]
    exact ((analyticAt_qPochFun 1).continuousAt.pow 2).div
      ((analyticAt_qPochFun (-1)).continuousAt.pow 2) (by simp [qPochFun])) HFun_eq_tprod
theorem analyticAt_cuspFunction_HFun : AnalyticAt ℂ (cuspFunction 1 HFun) 0 :=
  (((analyticAt_qPochFun 1).pow 2).div
    ((analyticAt_qPochFun (-1)).pow 2) (by simp [qPochFun])).congr
    (eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun _ hq ↦ by
      simpa [qPochFun, sub_neg_eq_add] using (cuspFunction_HFun_eqOn hq).symm)

/-- Integral formal power series for `t(q) = q ∏_{n ≥ 1} (1 + qⁿ)²⁴ ∈ ℤ⟦q⟧`. -/
@[expose] noncomputable def tSeriesInt : PowerSeries ℤ := PowerSeries.X * qPochSeries (-1) ^ 24
/-- Integral formal power series for `H(q) = (∏ (1 - qⁿ))² / (∏ (1 + qⁿ))² ∈ ℤ⟦q⟧`. -/
@[expose] noncomputable def HSeriesInt : PowerSeries ℤ :=
  qPochSeries 1 ^ 2 * ((((isUnit_qPochSeries (-1)).unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) ^ 2
/-- Integral formal power series for `J(q) = 1 + 24 ∑ (σ₁(n) - 2 [2∣n] σ₁(n/2)) qⁿ ∈ ℤ⟦q⟧`. -/
@[expose] noncomputable def JSeriesInt : PowerSeries ℤ := PowerSeries.mk fun n ↦
  if n = 0 then 1 else 24 * ((σ 1 n : ℤ) - if 2 ∣ n then 2 * (σ 1 (n / 2) : ℤ) else 0)
/-- Integral formal power series for `u(q) = 64 t(q) ∈ ℤ⟦q⟧`. -/
@[expose] noncomputable def uSeriesInt : PowerSeries ℤ := 64 * tSeriesInt
/-- Integral formal power series for `T(q) = H(q)⁴ J(q) ∈ ℤ⟦q⟧`. -/
@[expose] noncomputable def TcalSeriesInt : PowerSeries ℤ := HSeriesInt ^ 4 * JSeriesInt

theorem tSeriesInt_def : tSeriesInt = PowerSeries.X * qPochSeries (-1) ^ 24 := rfl
theorem HSeriesInt_def : HSeriesInt = qPochSeries 1 ^ 2 *
    ((((isUnit_qPochSeries (-1)).unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) ^ 2 := rfl
theorem JSeriesInt_def : JSeriesInt = PowerSeries.mk fun n ↦
    if n = 0 then 1 else 24 * ((σ 1 n : ℤ) - if 2 ∣ n then 2 * (σ 1 (n / 2) : ℤ) else 0) := rfl
theorem uSeriesInt_def : uSeriesInt = 64 * tSeriesInt := rfl
theorem TcalSeriesInt_def : TcalSeriesInt = HSeriesInt ^ 4 * JSeriesInt := rfl

@[simp] theorem coeff_JSeriesInt (n : ℕ) : JSeriesInt.coeff n =
    if n = 0 then 1 else 24 * ((σ 1 n : ℤ) - if 2 ∣ n then 2 * (σ 1 (n / 2) : ℤ) else 0) := by
  rw [JSeriesInt, PowerSeries.coeff_mk]
@[simp] theorem coeff_zero_tSeriesInt : tSeriesInt.coeff 0 = 0 := by simp [tSeriesInt]
@[simp] theorem constantCoeff_tSeriesInt : PowerSeries.constantCoeff tSeriesInt = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_tSeriesInt]
@[simp] theorem coeff_zero_uSeriesInt : uSeriesInt.coeff 0 = 0 := by simp [uSeriesInt, tSeriesInt]
@[simp] theorem constantCoeff_uSeriesInt : PowerSeries.constantCoeff uSeriesInt = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_uSeriesInt]

private lemma analyticAt_cuspFunction_qPochFun_pow (w : ℂ) (k : ℕ) :
    AnalyticAt ℂ (cuspFunction 1 ((fun τ : ℍ ↦ qPochFun w (Periodic.qParam 1 (τ : ℂ))) ^ k)) 0 := by
  rw [TauCeti.UpperHalfPlane.cuspFunction_pow (analyticAt_cuspFunction_qPochFun w).continuousAt k]
  exact (analyticAt_cuspFunction_qPochFun w).pow k
private lemma qExpansion_qPochFun_pow (w : ℤ) (k : ℕ) :
    qExpansion 1 ((fun τ : ℍ ↦ qPochFun (w : ℂ) (Periodic.qParam 1 (τ : ℂ))) ^ k) =
      (qPochSeries w ^ k).map (Int.castRingHom ℂ) := by
  rw [TauCeti.UpperHalfPlane.qExpansion_pow (analyticAt_cuspFunction_qPochFun w) k,
    qExpansion_qPochFun_eq_map, map_pow]

theorem qExpansion_tFun_eq_map : qExpansion 1 tFun = tSeriesInt.map (Int.castRingHom ℂ) := by
  rw [show tFun = (fun τ : ℍ ↦ Periodic.qParam 1 (τ : ℂ)) *
        (fun τ : ℍ ↦ qPochFun ((-1 : ℤ) : ℂ) (Periodic.qParam 1 (τ : ℂ))) ^ 24 from
      funext fun τ ↦ by simpa [qPochFun, sub_neg_eq_add] using tFun_eq_qParam_mul_tprod τ,
    qExpansion_mul (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1)
      (analyticAt_cuspFunction_qPochFun_pow _ 24),
    TauCeti.UpperHalfPlane.qExpansion_qParam one_pos, qExpansion_qPochFun_pow]
  simp [tSeriesInt, map_mul, PowerSeries.map_X]

theorem qExpansion_HFun_eq_map : qExpansion 1 HFun = HSeriesInt.map (Int.castRingHom ℂ) := by
  have hmul : qExpansion 1 HFun * (qPochSeries (-1) ^ 2).map (Int.castRingHom ℂ) =
      (qPochSeries 1 ^ 2).map (Int.castRingHom ℂ) := by
    rw [← qExpansion_qPochFun_pow (-1) 2, ← qExpansion_qPochFun_pow 1 2,
      ← qExpansion_mul analyticAt_cuspFunction_HFun (analyticAt_cuspFunction_qPochFun_pow _ 2)]
    congr 1; ext τ
    have hne : ∏' n : ℕ, (1 + Periodic.qParam 1 (τ : ℂ) ^ (n + 1)) ≠ 0 :=
      left_ne_zero_of_mul_eq_one (TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd
        (Periodic.norm_qParam_lt_one one_pos τ.im_pos))
    simp only [Pi.mul_apply, Pi.pow_apply, HFun_eq_tprod, qPochFun, Int.cast_neg, Int.cast_one,
      mul_one, mul_neg, sub_neg_eq_add]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hne)
  let u : PowerSeries ℤ := ((isUnit_qPochSeries (-1)).unit⁻¹ : (PowerSeries ℤ)ˣ)
  have hu :
      (qPochSeries (-1) ^ 2).map (Int.castRingHom ℂ) * (u ^ 2).map (Int.castRingHom ℂ) = 1 := by
    rw [← map_mul, ← mul_pow, (isUnit_qPochSeries (-1)).mul_val_inv, one_pow, map_one]
  calc qExpansion 1 HFun
      = qExpansion 1 HFun *
          ((qPochSeries (-1) ^ 2).map (Int.castRingHom ℂ) * (u ^ 2).map (Int.castRingHom ℂ)) := by
        rw [hu, mul_one]
    _ = HSeriesInt.map (Int.castRingHom ℂ) := by
        rw [← mul_assoc, hmul]; simp [HSeriesInt, u, map_mul]

/-- Exact `q`-expansion coefficient formula for `JMod`. -/
theorem qExpansion_coeff_JMod (n : ℕ) : (qExpansion 1 JMod).coeff n =
    if n = 0 then 1 else 24 * ((σ 1 n : ℂ) - if 2 ∣ n then 2 * (σ 1 (n / 2) : ℂ) else 0) := by
  rw [JMod, FunLike.coe_neg,
    ModularForm.qExpansion_neg one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2), map_neg,
    TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2 2 n]; split_ifs <;> ring

theorem qExpansion_JMod_eq_map : qExpansion 1 JMod = JSeriesInt.map (Int.castRingHom ℂ) := by
  ext n; rw [qExpansion_coeff_JMod, PowerSeries.coeff_map, JSeriesInt, PowerSeries.coeff_mk]
  split_ifs <;> simp
theorem qExpansion_uFun_eq_map : qExpansion 1 uFun = uSeriesInt.map (Int.castRingHom ℂ) := by
  rw [show uFun = (64 : ℂ) • tFun from funext fun τ ↦ by simp [uFun],
    qExpansion_smul analyticAt_cuspFunction_tFun, qExpansion_tFun_eq_map, uSeriesInt, map_mul,
    map_ofNat]; ext n; simp
theorem qExpansion_H4Mod_eq : qExpansion 1 H4Mod = qExpansion 1 HFun ^ 4 :=
  TauCeti.UpperHalfPlane.qExpansion_pow analyticAt_cuspFunction_HFun 4
theorem qExpansion_H4tMod_eq : qExpansion 1 H4tMod = qExpansion 1 H4Mod * qExpansion 1 tFun := by
  rw [show (⇑H4tMod : ℍ → ℂ) = ⇑H4Mod * tFun from funext fun τ ↦ by simp,
    qExpansion_mul (ModularFormClass.analyticAt_cuspFunction_zero H4Mod one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2)) analyticAt_cuspFunction_tFun]
theorem qExpansion_TcalMod_eq_map :
    qExpansion 1 TcalMod = TcalSeriesInt.map (Int.castRingHom ℂ) := by
  rw [TcalMod, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
    qExpansion_H4Mod_eq, qExpansion_HFun_eq_map, qExpansion_JMod_eq_map, TcalSeriesInt]
  simp [map_mul, map_pow]
theorem qExpansion_E4Level2 : qExpansion 1 E4Level2 = qExpansion 1 E₄ := rfl
theorem qExpansion_E6Level2 : qExpansion 1 E6Level2 = qExpansion 1 E₆ := rfl

theorem qExpansion_JMod_coeff_zero : (qExpansion 1 JMod).coeff 0 = 1 := by
  simp [qExpansion_coeff_JMod]
theorem qExpansion_JMod_coeff_one : (qExpansion 1 JMod).coeff 1 = 24 := by
  norm_num [qExpansion_coeff_JMod, ArithmeticFunction.sigma_apply]
theorem qExpansion_JMod_coeff_two : (qExpansion 1 JMod).coeff 2 = 24 := by
  norm_num [qExpansion_coeff_JMod, ArithmeticFunction.sigma_apply, Nat.prime_two.divisors]
theorem qExpansion_JMod_coeff_three : (qExpansion 1 JMod).coeff 3 = 96 := by
  norm_num [qExpansion_coeff_JMod, ArithmeticFunction.sigma_apply, Nat.prime_three.divisors]

private lemma coeff_mul_le_three {R : Type*} [CommRing R] (f g : PowerSeries R) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 ∧
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 ∧
    (f * g).coeff 2 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 ∧
    (f * g).coeff 3 = f.coeff 0 * g.coeff 3 + f.coeff 1 * g.coeff 2 +
      f.coeff 2 * g.coeff 1 + f.coeff 3 * g.coeff 0 :=
  ⟨by simp [PowerSeries.coeff_mul], by simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ],
   by simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]; ring,
   by simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]; ring⟩

private lemma coeff_sq_le_three {R : Type*} [CommRing R] {f : PowerSeries R} {a b c d : R}
    (h0 : f.coeff 0 = a) (h1 : f.coeff 1 = b) (h2 : f.coeff 2 = c) (h3 : f.coeff 3 = d) :
    (f ^ 2).coeff 0 = a * a ∧ (f ^ 2).coeff 1 = 2 * a * b ∧
    (f ^ 2).coeff 2 = 2 * a * c + b * b ∧ (f ^ 2).coeff 3 = 2 * a * d + 2 * b * c := by
  have h := coeff_mul_le_three f f; rw [← sq, h0, h1, h2, h3] at h
  exact ⟨h.1, by linear_combination h.2.1, by linear_combination h.2.2.1,
    by linear_combination h.2.2.2⟩

private lemma coeff_qPochSeries_pm : ((qPochSeries (-1)).coeff 0 = 1 ∧
    (qPochSeries (-1)).coeff 1 = 1 ∧ (qPochSeries (-1)).coeff 2 = 1 ∧
    (qPochSeries (-1)).coeff 3 = 2) ∧ ((qPochSeries 1).coeff 0 = 1 ∧
    (qPochSeries 1).coeff 1 = -1 ∧ (qPochSeries 1).coeff 2 = -1) := by
  refine ⟨⟨by simp, ?_, ?_, ?_⟩, ⟨by simp, ?_, ?_⟩⟩ <;>
    simp [Finset.prod_range_succ, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]

private lemma tFun_coeffs : (qExpansion 1 tFun).coeff 0 = 0 ∧ (qExpansion 1 tFun).coeff 1 = 1 ∧
    (qExpansion 1 tFun).coeff 2 = 24 ∧ (qExpansion 1 tFun).coeff 3 = 300 ∧
    (qExpansion 1 tFun).coeff 4 = 2624 := by
  obtain ⟨⟨p0, p1, p2, p3⟩, -⟩ := coeff_qPochSeries_pm
  have h2 := coeff_sq_le_three p0 p1 p2 p3
  have h4 := coeff_sq_le_three h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
  have h8 := coeff_sq_le_three h4.1 h4.2.1 h4.2.2.1 h4.2.2.2
  have h16 := coeff_sq_le_three h8.1 h8.2.1 h8.2.2.1 h8.2.2.2
  rw [← pow_mul] at h4 h8 h16; rw [← pow_mul] at h8 h16; rw [← pow_mul] at h16
  have h24 := coeff_mul_le_three (qPochSeries (-1) ^ 16) (qPochSeries (-1) ^ 8)
  rw [← pow_add, h16.1, h16.2.1, h16.2.2.1, h16.2.2.2, h8.1, h8.2.1, h8.2.2.1, h8.2.2.2] at h24
  simp only [qExpansion_tFun_eq_map, PowerSeries.coeff_map, tSeriesInt,
    PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul,
    h24.1, h24.2.1, h24.2.2.1, h24.2.2.2]; norm_num

theorem qExpansion_tFun_coeff_zero : (qExpansion 1 tFun).coeff 0 = 0 := tFun_coeffs.1
theorem qExpansion_tFun_coeff_one : (qExpansion 1 tFun).coeff 1 = 1 := tFun_coeffs.2.1
theorem qExpansion_tFun_coeff_two : (qExpansion 1 tFun).coeff 2 = 24 := tFun_coeffs.2.2.1
theorem qExpansion_tFun_coeff_three : (qExpansion 1 tFun).coeff 3 = 300 := tFun_coeffs.2.2.2.1
theorem qExpansion_tFun_coeff_four : (qExpansion 1 tFun).coeff 4 = 2624 := tFun_coeffs.2.2.2.2

private lemma HFun_coeffs : (qExpansion 1 HFun).coeff 0 = 1 ∧ (qExpansion 1 HFun).coeff 1 = -4 ∧
    (qExpansion 1 HFun).coeff 2 = 4 := by
  obtain ⟨⟨p0, p1, p2, p3⟩, ⟨m0, m1, m2⟩⟩ := coeff_qPochSeries_pm
  have hrel : HSeriesInt * qPochSeries (-1) ^ 2 = qPochSeries 1 ^ 2 := by
    rw [HSeriesInt, mul_assoc, ← mul_pow, (isUnit_qPochSeries (-1)).val_inv_mul, one_pow, mul_one]
  have hP2 := coeff_sq_le_three p0 p1 p2 p3
  have hM2 := coeff_sq_le_three m0 m1 m2 (rfl : (qPochSeries 1).coeff 3 = _)
  have hC := coeff_mul_le_three HSeriesInt (qPochSeries (-1) ^ 2)
  rw [hrel, hP2.1, hP2.2.1, hP2.2.2.1, hM2.1, hM2.2.1, hM2.2.2.1] at hC
  have hZ : HSeriesInt.coeff 0 = 1 ∧ HSeriesInt.coeff 1 = -4 ∧ HSeriesInt.coeff 2 = 4 := by omega
  simp [qExpansion_HFun_eq_map, hZ.1, hZ.2.1, hZ.2.2]

theorem qExpansion_HFun_coeff_zero : (qExpansion 1 HFun).coeff 0 = 1 := HFun_coeffs.1
theorem qExpansion_HFun_coeff_one : (qExpansion 1 HFun).coeff 1 = -4 := HFun_coeffs.2.1
theorem qExpansion_HFun_coeff_two : (qExpansion 1 HFun).coeff 2 = 4 := HFun_coeffs.2.2

private lemma H4Mod_coeffs : (qExpansion 1 H4Mod).coeff 0 = 1 ∧
    (qExpansion 1 H4Mod).coeff 1 = -16 ∧ (qExpansion 1 H4Mod).coeff 2 = 112 := by
  have h2 := coeff_sq_le_three HFun_coeffs.1 HFun_coeffs.2.1 HFun_coeffs.2.2
    (rfl : (qExpansion 1 HFun).coeff 3 = _)
  have h4 := coeff_sq_le_three h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
  rw [← pow_mul, ← qExpansion_H4Mod_eq] at h4
  exact ⟨by rw [h4.1]; norm_num, by rw [h4.2.1]; norm_num, by rw [h4.2.2.1]; norm_num⟩

theorem qExpansion_H4Mod_coeff_zero : (qExpansion 1 H4Mod).coeff 0 = 1 := H4Mod_coeffs.1
theorem qExpansion_H4Mod_coeff_one : (qExpansion 1 H4Mod).coeff 1 = -16 := H4Mod_coeffs.2.1
theorem qExpansion_H4Mod_coeff_two : (qExpansion 1 H4Mod).coeff 2 = 112 := H4Mod_coeffs.2.2

private lemma H4tMod_coeffs : (qExpansion 1 H4tMod).coeff 0 = 0 ∧
    (qExpansion 1 H4tMod).coeff 1 = 1 ∧ (qExpansion 1 H4tMod).coeff 2 = 8 := by
  have h := coeff_mul_le_three (qExpansion 1 H4Mod) (qExpansion 1 tFun)
  rw [← qExpansion_H4tMod_eq, H4Mod_coeffs.1, H4Mod_coeffs.2.1, tFun_coeffs.1, tFun_coeffs.2.1,
    tFun_coeffs.2.2.1] at h
  exact ⟨by rw [h.1]; norm_num, by rw [h.2.1]; norm_num, by rw [h.2.2.1]; norm_num⟩

theorem qExpansion_H4tMod_coeff_zero : (qExpansion 1 H4tMod).coeff 0 = 0 := H4tMod_coeffs.1
theorem qExpansion_H4tMod_coeff_one : (qExpansion 1 H4tMod).coeff 1 = 1 := H4tMod_coeffs.2.1
theorem qExpansion_H4tMod_coeff_two : (qExpansion 1 H4tMod).coeff 2 = 8 := H4tMod_coeffs.2.2

private lemma cuspFunction_tFun_zero : cuspFunction 1 tFun 0 = 0 := by
  simpa using cuspFunction_tFun_eqOn (Metric.mem_ball_self one_pos)
private lemma analyticAt_cuspFunction_JFun : AnalyticAt ℂ (cuspFunction 1 JFun) 0 := by
  rw [show JFun = ⇑JMod from funext fun τ ↦ (JMod_apply τ).symm]
  exact ModularFormClass.analyticAt_cuspFunction_zero JMod one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
private lemma analyticAt_cuspFunction_comp {f E : ℍ → ℂ} {g : ℂ → ℂ → ℂ → ℂ}
    (hg : AnalyticAt ℂ
      (fun q ↦ g (cuspFunction 1 tFun q) (cuspFunction 1 JFun q) (cuspFunction 1 E q)) 0)
    (hf : ∀ τ : ℍ, f τ = g (tFun τ) (JFun τ) (E τ)) : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  hg.congr (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
    (eventually_nhdsWithin_of_forall fun q hq ↦ by
      simp only [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (Set.mem_compl_singleton_iff.mp hq),
        hf]) hg.continuousAt).symm

/-- The cusp function of `C4Fun` is analytic at `q = 0`. -/
theorem analyticAt_cuspFunction_C4Fun : AnalyticAt ℂ (cuspFunction 1 C4Fun) 0 := by
  have hE := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have ht := analyticAt_cuspFunction_tFun; have hJ := analyticAt_cuspFunction_JFun
  exact analyticAt_cuspFunction_comp (g := fun t J e ↦ t / (3 * (1 + 64 * t)) * (4 * J ^ 2 - e))
    (by fun_prop (disch := simp [cuspFunction_tFun_zero])) fun _ ↦ rfl

/-- The cusp function of `C6aFun` is analytic at `q = 0`. -/
theorem analyticAt_cuspFunction_C6aFun : AnalyticAt ℂ (cuspFunction 1 C6aFun) 0 := by
  have hE := ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have ht := analyticAt_cuspFunction_tFun; have hJ := analyticAt_cuspFunction_JFun
  exact analyticAt_cuspFunction_comp
    (g := fun t J e ↦ t * (5 + 1408 * t + 20480 * t ^ 2) / (9 * (1 - 64 * t) ^ 3) *
      (8 * J ^ 3 + e))
    (by fun_prop (disch := simp [cuspFunction_tFun_zero])) fun _ ↦ rfl

/-- The cusp function of `C6bFun` is analytic at `q = 0`. -/
theorem analyticAt_cuspFunction_C6bFun : AnalyticAt ℂ (cuspFunction 1 C6bFun) 0 := by
  have hE := ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have ht := analyticAt_cuspFunction_tFun; have hJ := analyticAt_cuspFunction_JFun
  exact analyticAt_cuspFunction_comp
    (g := fun t J e ↦ t * (1 - 64 * t) / (9 * (1 + 64 * t) ^ 2) * (8 * J ^ 3 + e))
    (by fun_prop (disch := simp [cuspFunction_tFun_zero])) fun _ ↦ rfl

/-- The `n`-th analytic `q`-expansion coefficient `c₄(n)` of `C₄` at `∞`. -/
@[expose] noncomputable def c4Coeff (n : ℕ) : ℂ := (qExpansion 1 C4Fun).coeff n
/-- The `n`-th analytic `q`-expansion coefficient `c₆ₐ(n)` of `C₆ₐ` at `∞`. -/
@[expose] noncomputable def c6aCoeff (n : ℕ) : ℂ := (qExpansion 1 C6aFun).coeff n
/-- The `n`-th analytic `q`-expansion coefficient `c₆_b(n)` of `C₆_b` at `∞`. -/
@[expose] noncomputable def c6bCoeff (n : ℕ) : ℂ := (qExpansion 1 C6bFun).coeff n

theorem c4Coeff_def (n : ℕ) : c4Coeff n = (qExpansion 1 C4Fun).coeff n := rfl
theorem c6aCoeff_def (n : ℕ) : c6aCoeff n = (qExpansion 1 C6aFun).coeff n := rfl
theorem c6bCoeff_def (n : ℕ) : c6bCoeff n = (qExpansion 1 C6bFun).coeff n := rfl

/-! ### 5. Formal Power Series Operators `D = q d/dq` and `U₂` -/

/-- The Euler differential operator `D = q d/dq` on `PowerSeries R`: `[qⁿ](D f) = n [qⁿ] f`. -/
@[expose] noncomputable def DSeries {R : Type*} [CommSemiring R] (f : PowerSeries R) :
    PowerSeries R := PowerSeries.mk fun n ↦ (n : R) * PowerSeries.coeff n f
/-- The `U₂` operator on `PowerSeries R`, extracting even coefficients: `[qⁿ](U₂ f) = [q²ⁿ] f`. -/
@[expose] noncomputable def U2Series {R : Type*} [CommSemiring R] (f : PowerSeries R) :
    PowerSeries R := PowerSeries.mk fun n ↦ PowerSeries.coeff (2 * n) f

section SeriesSemiring
variable {R S : Type*} [CommSemiring R] [CommSemiring S]

@[simp] theorem coeff_DSeries (f : PowerSeries R) (n : ℕ) :
    (DSeries f).coeff n = (n : R) * f.coeff n := by rw [DSeries, PowerSeries.coeff_mk]
@[simp] theorem DSeries_zero : DSeries (0 : PowerSeries R) = 0 := by ext n; simp
@[simp] theorem DSeries_one : DSeries (1 : PowerSeries R) = 0 := by
  ext n; rcases n with _ | n <;> simp [PowerSeries.coeff_one]
@[simp] theorem DSeries_C (c : R) : DSeries (PowerSeries.C c) = 0 := by
  ext n; rcases n with _ | n <;> simp [PowerSeries.coeff_C]
@[simp] theorem DSeries_X : DSeries (PowerSeries.X : PowerSeries R) = PowerSeries.X := by
  ext n; rw [coeff_DSeries, PowerSeries.coeff_X]; split_ifs with h <;> simp [h]
@[simp] theorem DSeries_add (f g : PowerSeries R) : DSeries (f + g) = DSeries f + DSeries g := by
  ext n; simp [mul_add]
@[simp] theorem DSeries_smul (c : R) (f : PowerSeries R) : DSeries (c • f) = c • DSeries f := by
  ext n; simp [mul_left_comm]
theorem DSeries_mul (f g : PowerSeries R) : DSeries (f * g) = DSeries f * g + f * DSeries g := by
  ext n; simp only [coeff_DSeries, map_add, PowerSeries.coeff_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [← Finset.mem_antidiagonal.mp hp, Nat.cast_add]; ring
theorem DSeries_pow (f : PowerSeries R) (n : ℕ) :
    DSeries (f ^ n) = (n : R) • (f ^ (n - 1) * DSeries f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [pow_succ, DSeries_mul, ih, Nat.add_sub_cancel, Nat.add_sub_cancel,
        PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, pow_succ f n]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
theorem DSeries_map (φ : R →+* S) (f : PowerSeries R) :
    DSeries (f.map φ) = (DSeries f).map φ := by ext n; simp

@[simp] theorem coeff_U2Series (f : PowerSeries R) (n : ℕ) :
    (U2Series f).coeff n = f.coeff (2 * n) := by rw [U2Series, PowerSeries.coeff_mk]
@[simp] theorem U2Series_zero : U2Series (0 : PowerSeries R) = 0 := by ext n; simp
@[simp] theorem U2Series_add (f g : PowerSeries R) :
    U2Series (f + g) = U2Series f + U2Series g := by ext n; simp
@[simp] theorem U2Series_smul (c : R) (f : PowerSeries R) :
    U2Series (c • f) = c • U2Series f := by ext n; simp
theorem coeff_iterate_U2Series (f : PowerSeries R) (r m : ℕ) :
    (U2Series^[r] f).coeff m = f.coeff (2 ^ r * m) := by
  induction r generalizing m with
  | zero => simp
  | succ r ih => rw [iterate_succ_apply', coeff_U2Series, ih,
      show 2 ^ r * (2 * m) = 2 ^ (r + 1) * m by ring]
theorem U2Series_map (φ : R →+* S) (f : PowerSeries R) :
    U2Series (f.map φ) = (U2Series f).map φ := by ext n; simp
end SeriesSemiring

section SeriesRing
variable {R : Type*} [CommRing R]

@[simp] theorem DSeries_neg (f : PowerSeries R) : DSeries (-f) = -DSeries f := by ext n; simp
@[simp] theorem DSeries_sub (f g : PowerSeries R) : DSeries (f - g) = DSeries f - DSeries g := by
  ext n; simp [mul_sub]
@[simp] theorem U2Series_neg (f : PowerSeries R) : U2Series (-f) = -U2Series f := by ext n; simp
@[simp] theorem U2Series_sub (f g : PowerSeries R) :
    U2Series (f - g) = U2Series f - U2Series g := by ext n; simp

/-- Projection formula for `U₂`: `U₂(f(q²) * g(q)) = f(q) * U₂(g(q))`. -/
theorem U2Series_expand_two_mul (f g : PowerSeries R) :
    U2Series (PowerSeries.expand 2 two_ne_zero f * g) = f * U2Series g := by
  ext n
  rw [coeff_U2Series, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (PowerSeries.expand 2 two_ne_zero f).coeff i * g.coeff j),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f.coeff i * (U2Series g).coeff j),
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * n + 1)) (fun i ↦ 2 ∣ i)]
  have hodd : ∑ i ∈ (Finset.range (2 * n + 1)).filter (fun i ↦ ¬ 2 ∣ i),
      (PowerSeries.expand 2 two_ne_zero f).coeff i * g.coeff (2 * n - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero f (Finset.mem_filter.mp hi).2, zero_mul]
  rw [hodd, add_zero]
  refine (Finset.sum_nbij' (fun k ↦ 2 * k) (fun k ↦ k / 2)
    (fun k hk ↦ by rw [Finset.mem_filter, Finset.mem_range]; rw [Finset.mem_range] at hk; omega)
    (fun k hk ↦ by rw [Finset.mem_range]; rw [Finset.mem_filter, Finset.mem_range] at hk; omega)
    (fun _ _ ↦ by omega) (fun k hk ↦ by rw [Finset.mem_filter] at hk; omega)
    (fun k _ ↦ by rw [PowerSeries.coeff_expand_mul 2 two_ne_zero f k, coeff_U2Series,
      show 2 * n - 2 * k = 2 * (n - k) by omega])).symm
end SeriesRing

end

end Papers.arxiv_2607_19427
