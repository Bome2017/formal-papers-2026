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

public import Papers.arxiv_2607_19427.Dictionary

import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Degree-Two Modular Equations and Branch Identities

Formalization of the degree-two modular equations and algebraic/differential branch identities from
Section 7 of Alex Shvets, *Integral magneticity of the level-two K3 packet: CM theta lifts and a
2-isogeny trace contraction* (`arXiv:2607.19427v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.19427».halfUpper`, `halfShiftUpper`, `s0Fun`, `s1Fun`, `y0Fun`, `y1Fun`,
  `J0Fun`, `J1Fun`, `Tcal0Fun`, `Tcal1Fun`: degree-two branches of `t`, `y = 8 t`, `J`, and `T` on
  `ℍ`.
* `Papers.«arxiv-2607.19427».s0Fun_mul_s1Fun`, `s0Fun_add_s1Fun`, `y0Fun_add_y1Fun`,
  `y0Fun_mul_y1Fun`, `s0SeriesInt_add_s1SeriesInt`, `s0SeriesInt_mul_s1SeriesInt`,
  `y0SeriesInt_add_y1SeriesInt`, `y0SeriesInt_mul_y1SeriesInt`: degree-two modular equations on `ℍ`
  and in `ℤ⟦x⟧`.
* `Papers.«arxiv-2607.19427».J0_mul_branch_eq`, `J1_mul_branch_eq`, `J0_branch_eq`,
  `J1_branch_eq`, `J0_cube_branch_eq`, `J1_cube_branch_eq`, `Tcal0_branch_eq`, `Tcal1_branch_eq`:
  algebraic and differential branch identities in `ℤ⟦x⟧`.
* `Papers.«arxiv-2607.19427».J0Fun_div_JFun`, `J1Fun_div_JFun`, `J0Fun_div_JFun_cube`,
  `J1Fun_div_JFun_cube`, `Tcal0Fun_div_TcalFun`, `Tcal1Fun_div_TcalFun`: guarded analytic branch
  ratios on `ℍ`.

## Source correspondence

* Degree-two modular equation (`\label{eq:modular-equation}`, `\label{eq:y-equation}`):
  `halfUpper`, `halfShiftUpper`, `s0Fun`, `s1Fun`, `y0Fun`, `y1Fun`, `s0Fun_mul_s1Fun`,
  `s0Fun_add_s1Fun`, `y0Fun_add_y1Fun`, `y0Fun_mul_y1Fun`, `s0SeriesInt`, `s1SeriesInt`,
  `y0SeriesInt`, `y1SeriesInt`, `t2SeriesInt`, `u2SeriesInt`, `s0SeriesInt_add_s1SeriesInt`,
  `s0SeriesInt_mul_s1SeriesInt`, `y0SeriesInt_add_y1SeriesInt`, `y0SeriesInt_mul_y1SeriesInt`.
* Branch identities (`\label{eq:Jbranch}`, `\label{eq:Jcube}`, `\label{eq:Tbranch}`):
  `J0_mul_branch_eq`, `J1_mul_branch_eq`, `J0_branch_eq`, `J1_branch_eq`, `J0Fun_div_JFun`,
  `J1Fun_div_JFun`, `J0_cube_branch_eq`, `J1_cube_branch_eq`, `J0Fun_div_JFun_cube`,
  `J1Fun_div_JFun_cube`, `Tcal0_branch_eq`, `Tcal1_branch_eq`, `Tcal0Fun_div_TcalFun`,
  `Tcal1Fun_div_TcalFun`.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Function Matrix.SpecialLinearGroup ModularForm Topology
open UpperHalfPlane hiding I
open scoped CongruenceSubgroup Manifold MatrixGroups ModularForm Pointwise Real

public section

/-! ### 1. Degree-Two Modular Equation: Analytic and Formal -/

/-- The upper half-plane map `τ ↦ τ / 2`. -/
noncomputable def halfUpper (τ : ℍ) : ℍ :=
  ⟨(τ : ℂ) / 2, by simpa [Complex.div_ofNat_im] using half_pos τ.im_pos⟩
/-- The shifted upper half-plane map `τ ↦ (τ + 1) / 2`. -/
noncomputable def halfShiftUpper (τ : ℍ) : ℍ :=
  ⟨((τ : ℂ) + 1) / 2, by simpa [Complex.div_ofNat_im] using half_pos τ.im_pos⟩

@[simp] theorem coe_halfUpper (τ : ℍ) : (halfUpper τ : ℂ) = (τ : ℂ) / 2 := by rw [halfUpper]
@[simp] theorem coe_halfShiftUpper (τ : ℍ) : (halfShiftUpper τ : ℂ) = ((τ : ℂ) + 1) / 2 := by
  rw [halfShiftUpper]

/-- The first degree-two branch `s₀(τ) = t(τ / 2)`. -/
noncomputable def s0Fun (τ : ℍ) : ℂ := tFun (halfUpper τ)
/-- The second degree-two branch `s₁(τ) = t((τ + 1) / 2)`. -/
noncomputable def s1Fun (τ : ℍ) : ℂ := tFun (halfShiftUpper τ)
/-- The rescaled first branch `y₀(τ) = 8 s₀(τ)`. -/
noncomputable def y0Fun (τ : ℍ) : ℂ := 8 * s0Fun τ
/-- The rescaled second branch `y₁(τ) = 8 s₁(τ)`. -/
noncomputable def y1Fun (τ : ℍ) : ℂ := 8 * s1Fun τ
/-- The first degree-two branch `J₀(τ) = J(τ / 2)`. -/
noncomputable def J0Fun (τ : ℍ) : ℂ := JFun (halfUpper τ)
/-- The second degree-two branch `J₁(τ) = J((τ + 1) / 2)`. -/
noncomputable def J1Fun (τ : ℍ) : ℂ := JFun (halfShiftUpper τ)
/-- The first degree-two branch `T₀(τ) = T(τ / 2)`. -/
noncomputable def Tcal0Fun (τ : ℍ) : ℂ := TcalFun (halfUpper τ)
/-- The second degree-two branch `T₁(τ) = T((τ + 1) / 2)`. -/
noncomputable def Tcal1Fun (τ : ℍ) : ℂ := TcalFun (halfShiftUpper τ)

@[simp] theorem s0Fun_apply (τ : ℍ) : s0Fun τ = tFun (halfUpper τ) := by rw [s0Fun]
@[simp] theorem s1Fun_apply (τ : ℍ) : s1Fun τ = tFun (halfShiftUpper τ) := by rw [s1Fun]
@[simp] theorem y0Fun_apply (τ : ℍ) : y0Fun τ = 8 * s0Fun τ := by rw [y0Fun]
@[simp] theorem y1Fun_apply (τ : ℍ) : y1Fun τ = 8 * s1Fun τ := by rw [y1Fun]
@[simp] theorem J0Fun_apply (τ : ℍ) : J0Fun τ = JFun (halfUpper τ) := by rw [J0Fun]
@[simp] theorem J1Fun_apply (τ : ℍ) : J1Fun τ = JFun (halfShiftUpper τ) := by rw [J1Fun]
@[simp] theorem Tcal0Fun_apply (τ : ℍ) : Tcal0Fun τ = TcalFun (halfUpper τ) := by
  rw [Tcal0Fun]
@[simp] theorem Tcal1Fun_apply (τ : ℍ) : Tcal1Fun τ = TcalFun (halfShiftUpper τ) := by
  rw [Tcal1Fun]

theorem s0Fun_ne_zero (τ : ℍ) : s0Fun τ ≠ 0 := tFun_ne_zero (halfUpper τ)
theorem s1Fun_ne_zero (τ : ℍ) : s1Fun τ ≠ 0 := tFun_ne_zero (halfShiftUpper τ)
theorem y0Fun_ne_zero (τ : ℍ) : y0Fun τ ≠ 0 := mul_ne_zero (by norm_num) (s0Fun_ne_zero τ)
theorem y1Fun_ne_zero (τ : ℍ) : y1Fun τ ≠ 0 := mul_ne_zero (by norm_num) (s1Fun_ne_zero τ)

private lemma halfUpper_eq_smul (τ : ℍ) :
    halfUpper τ = Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), 0; 0, 2]
      (by norm_num [Matrix.det_fin_two]) • τ := UpperHalfPlane.ext <| by
  rw [coe_smul_of_det_pos (by simp [Matrix.det_fin_two])]
  simp [num, denom, div_eq_inv_mul, mul_comm]
private lemma halfShiftUpper_eq_smul (τ : ℍ) :
    halfShiftUpper τ = Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), 1; 0, 2]
      (by norm_num [Matrix.det_fin_two]) • τ := UpperHalfPlane.ext <| by
  rw [coe_smul_of_det_pos (by simp [Matrix.det_fin_two])]; simp [num, denom, div_eq_inv_mul]
private lemma mdifferentiable_halfUpper : MDiff halfUpper :=
  (show halfUpper = _ from funext halfUpper_eq_smul) ▸
    mdifferentiable_smul (by simp [Matrix.det_fin_two])
private lemma mdifferentiable_halfShiftUpper : MDiff halfShiftUpper :=
  (show halfShiftUpper = _ from funext halfShiftUpper_eq_smul) ▸
    mdifferentiable_smul (by simp [Matrix.det_fin_two])
private lemma qParam_one_halfUpper (τ : ℍ) :
    Periodic.qParam 1 (halfUpper τ : ℂ) = Periodic.qParam 2 (τ : ℂ) := by
  simp [Periodic.qParam, coe_halfUpper]; congr 1; ring
private lemma qParam_one_halfShiftUpper (τ : ℍ) :
    Periodic.qParam 1 (halfShiftUpper τ : ℂ) = -Periodic.qParam 2 (τ : ℂ) := by
  rw [Periodic.qParam, coe_halfShiftUpper, Periodic.qParam]
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat, div_one]
  rw [show 2 * Real.pi * I * (((τ : ℂ) + 1) / 2) = 2 * Real.pi * I * (τ : ℂ) / 2 + Real.pi * I
    by ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
private lemma qParam_two_sq (z : ℂ) : Periodic.qParam 2 z ^ 2 = Periodic.qParam 1 z := by
  rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_nat_mul]
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat, div_one, Nat.cast_ofNat]; congr 1; ring

/-- Product part of the degree-two modular equation: `s₀(τ) s₁(τ) = -t(τ)`. -/
theorem s0Fun_mul_s1Fun (τ : ℍ) : s0Fun τ * s1Fun τ = -tFun τ := by
  set x : ℂ := Periodic.qParam 2 (τ : ℂ)
  have hx : ‖x‖ < 1 := Periodic.norm_qParam_lt_one two_pos τ.im_pos
  have hxneg : ‖-x‖ < 1 := by simpa using hx
  have hxsq : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  set A := ∏' n : ℕ, (1 + x ^ (n + 1)); set B := ∏' n : ℕ, (1 + (-x) ^ (n + 1))
  set C := ∏' n : ℕ, (1 + (x ^ 2) ^ (n + 1)); set D1 := ∏' n : ℕ, (1 - x ^ (2 * n + 1))
  set D2 := ∏' n : ℕ, (1 + x ^ (2 * n + 1)); set D3 := ∏' n : ℕ, (1 - (x ^ 2) ^ (2 * n + 1))
  have hB : B * D2 = 1 := by
    have hb := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hxneg
    have hD2 : (∏' n : ℕ, (1 - (-x) ^ (2 * n + 1))) = D2 := tprod_congr fun n ↦ by
      rw [(Nat.odd_iff.mpr (by omega) : Odd (2 * n + 1)).neg_pow, sub_neg_eq_add]
    rwa [hD2] at hb
  have hABC : A * B = C := mul_right_cancel₀ (TauCeti.tprod_one_sub_pow_odd_ne_zero hxsq) <| by
    calc (A * B) * D3 = (A * D1) * (B * D2) := by
          dsimp only [D1, D2, D3]
          rw [← TauCeti.tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hx]; ring
      _ = C * D3 := by rw [TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hx, hB,
          TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hxsq, mul_one]
  rw [s0Fun_apply, s1Fun_apply, tFun_eq_qParam_mul_tprod, tFun_eq_qParam_mul_tprod,
    tFun_eq_qParam_mul_tprod, qParam_one_halfUpper, qParam_one_halfShiftUpper, ← qParam_two_sq]
  calc (x * A ^ 24) * ((-x) * B ^ 24) = -(x ^ 2 * (A * B) ^ 24) := by ring
    _ = -(x ^ 2 * C ^ 24) := by rw [hABC]

private lemma tFun_slash_Gamma0_two (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 2)
    (τ : ℍ) : tFun (γ • τ) = tFun τ := by
  have hg : mapGL ℝ γ ∈ Γ₀2 := Subgroup.mem_map_of_mem _ hγ
  have h1 := congrFun (H4Mod.slash_action_eq' (mapGL ℝ γ) hg) τ
  have h2 := congrFun (H4tMod.slash_action_eq' (mapGL ℝ γ) hg) τ
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← SL_slash, SL_slash_apply] at h1 h2
  simp only [ModularForm.toFun_eq_coe, H4Mod_apply] at h1
  simp only [ModularForm.toFun_eq_coe, H4tMod_apply] at h2
  exact mul_left_cancel₀ (pow_ne_zero 4 (HFun_ne_zero τ)) <| by
    linear_combination h2 - tFun (γ • τ) * h1

private def sl2z (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨Matrix.of ![![a, b], ![c, d]], by simpa [Matrix.det_fin_two] using h⟩

private lemma sl_smul_coe (γ : SL(2, ℤ)) (τ : ℍ) : ((γ • τ : ℍ) : ℂ) =
    ((γ 0 0 : ℤ) * (τ : ℂ) + (γ 0 1 : ℤ)) / ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) := by
  change ((mapGL ℝ γ • τ : ℍ) : ℂ) = _; rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

private lemma sl2z_smul_coe (a b c d : ℤ) (h : a * d - b * c = 1) (τ : ℍ) :
    ((sl2z a b c d h • τ : ℍ) : ℂ) =
      ((a : ℂ) * (τ : ℂ) + b) / ((c : ℂ) * (τ : ℂ) + d) := by
  rw [sl_smul_coe]; simp [sl2z]

private lemma im_two_add_one_ne_zero (τ : ℍ) : 2 * (τ : ℂ) + 1 ≠ 0 := fun h ↦ by
  have h1 := congrArg Complex.im h; simp at h1; linarith [τ.im_pos]
private lemma s0Fun_T_smul (τ : ℍ) : s0Fun (ModularGroup.T • τ) = s1Fun τ := by
  rw [s0Fun_apply, s1Fun_apply, show halfUpper (ModularGroup.T • τ) = halfShiftUpper τ from
    UpperHalfPlane.ext <| by
      rw [coe_halfUpper, modular_T_smul, coe_vadd, coe_halfShiftUpper]; push_cast; ring]
private lemma s1Fun_T_smul (τ : ℍ) : s1Fun (ModularGroup.T • τ) = s0Fun τ := by
  rw [s1Fun_apply, s0Fun_apply, show halfShiftUpper (ModularGroup.T • τ) =
    ModularGroup.T • halfUpper τ from UpperHalfPlane.ext <| by
      rw [coe_halfShiftUpper, modular_T_smul, modular_T_smul, coe_vadd, coe_vadd, coe_halfUpper]
      push_cast; ring]
  exact tFun_slash_Gamma0_two ModularGroup.T (by
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; simp [ModularGroup.T]) _
private lemma matV_half_coe (τ : ℍ) :
    ((matV • τ : ℍ) : ℂ) = (τ : ℂ) / (2 * (τ : ℂ) + 1) := by
  rw [sl_smul_coe]; simp [coe_matV]
private lemma s0Fun_matV_smul (τ : ℍ) : s0Fun (matV • τ) = s0Fun τ := by
  have hd1 := im_two_add_one_ne_zero τ
  have h : halfUpper (matV • τ) = sl2z 1 0 4 1 rfl • halfUpper τ := UpperHalfPlane.ext <| by
    rw [coe_halfUpper, matV_half_coe, sl2z_smul_coe, coe_halfUpper, div_div]
    push_cast
    rw [div_eq_div_iff (mul_ne_zero hd1 two_ne_zero) (by convert hd1 using 1; ring)]
    ring
  rw [s0Fun_apply, h, tFun_slash_Gamma0_two _ (by
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; simp [sl2z]), s0Fun_apply]
private lemma s1Fun_matV_smul (τ : ℍ) : s1Fun (matV • τ) = s1Fun τ := by
  have hd1 := im_two_add_one_ne_zero τ
  have h : halfShiftUpper (matV • τ) = sl2z 3 (-1) 4 (-1) rfl • halfShiftUpper τ :=
    UpperHalfPlane.ext <| by
      rw [coe_halfShiftUpper, matV_half_coe, sl2z_smul_coe, coe_halfShiftUpper,
        div_add_one hd1, div_div]
      push_cast
      rw [div_eq_div_iff (mul_ne_zero hd1 two_ne_zero) (by convert hd1 using 1; ring)]
      ring
  rw [s1Fun_apply, h, tFun_slash_Gamma0_two _ (by
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; simp [sl2z]), s1Fun_apply]
private lemma HFun_pow_eight_slash_Gamma0_two (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 2) (τ : ℍ) :
    HFun (γ • τ) ^ 8 * denom γ τ ^ (-8 : ℤ) = HFun τ ^ 8 := by
  have h1 := congrFun (H4Mod.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) τ
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← SL_slash, SL_slash_apply] at h1
  simp only [ModularForm.toFun_eq_coe, H4Mod_apply] at h1
  have hsq := congrArg (· ^ 2) h1
  rw [mul_pow, ← pow_mul, ← zpow_natCast _ 2, ← zpow_mul, show 4 * 2 = 8 by norm_num,
    show (-4 : ℤ) * (2 : ℕ) = -8 by norm_num] at hsq
  simpa only [show (4 : ℂ) = 4 from rfl] using hsq.trans (by ring)

private noncomputable def traceSumFun (τ : ℍ) : ℂ := HFun τ ^ 8 * (s0Fun τ + s1Fun τ)
private lemma traceSumFun_slash_Gamma0_two :
    ∀ g ∈ Γ₀2, traceSumFun ∣[(8 : ℤ)] g = traceSumFun := by
  refine slash_invariant_Gamma0_two_of_T_V (k := 8) ⟨4, rfl⟩ ?_ ?_ <;>
    (ext τ; rw [SL_slash_apply]; simp only [traceSumFun])
  · rw [s0Fun_T_smul, s1Fun_T_smul, add_comm (s1Fun τ), mul_right_comm,
      HFun_pow_eight_slash_Gamma0_two ModularGroup.T (by
        rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; simp [ModularGroup.T])]
  · rw [s0Fun_matV_smul, s1Fun_matV_smul, mul_right_comm,
      HFun_pow_eight_slash_Gamma0_two matV matV_mem_Gamma0_two]
private lemma tendsto_atImInfty_of_qExpansion {f : ℍ → ℂ}
    (hper : Periodic (f ∘ ofComplex) 1) (han : AnalyticAt ℂ (cuspFunction 1 f) 0) {c : ℂ}
    (hc0 : (qExpansion 1 f).coeff 0 = c) : Tendsto f atImInfty (𝓝 c) := by
  have ht := han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
  rw [show cuspFunction 1 f 0 = c by simpa [UpperHalfPlane.qExpansion_coeff] using hc0] at ht
  exact ht.congr fun τ ↦ by simpa [comp_apply] using eq_cuspFunction τ one_ne_zero hper
private lemma traceSumFun_slash_S_eq (τ : ℍ) :
    (traceSumFun ∣[(8 : ℤ)] ModularGroup.S) τ = 256 * HFun (halfUpper τ) ^ 8 *
      ((2 : ℂ) ^ (-12 : ℤ) * (s0Fun τ ^ 2 / tFun τ) + s0Fun τ ^ 2 * s1Fun τ) := by
  have hs0S : s0Fun (ModularGroup.S • τ) = (2 : ℂ) ^ (-12 : ℤ) * (tFun τ)⁻¹ := by
    have hf := frickeSlash_zero_tFun τ
    rw [frickeSlash_def, zpow_zero, neg_zero, zpow_zero, one_mul, one_mul] at hf
    rwa [s0Fun_apply, show halfUpper (ModularGroup.S • τ) = TauCeti.frickeGL ℝ 2 • τ from
      UpperHalfPlane.ext <| by rw [coe_halfUpper, modular_S_smul, coe_frickeGL_two_smul]; ring]
  have hs1S : s1Fun (ModularGroup.S • τ) = s1Fun τ := by
    have hsmul : sl2z (-1) 1 (-2) 1 rfl • halfShiftUpper (ModularGroup.S • τ) =
        halfShiftUpper τ := UpperHalfPlane.ext <| by
      rw [sl2z_smul_coe, coe_halfShiftUpper, modular_S_smul, coe_halfShiftUpper]
      have hd3 : ((-2 : ℤ) : ℂ) * (((-(τ : ℂ))⁻¹ + 1) / 2) + (1 : ℤ) ≠ 0 := fun h ↦ by
        have h1 := congrArg Complex.im h
        simp [Complex.div_ofNat_im, τ.ne_zero] at h1; linarith [τ.im_pos]
      field_simp [τ.ne_zero, mul_ne_zero two_ne_zero τ.ne_zero, hd3]; push_cast; ring
    rw [s1Fun_apply, s1Fun_apply, ← hsmul,
      tFun_slash_Gamma0_two _ (by rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; simp [sl2z])]
  have hH4S := HFun_pow_four_slash_S τ; rw [SL_slash_apply, ModularGroup.denom_S] at hH4S
  have hH4_alt : 16 * ModularForm.eta (τ : ℂ) ^ 16 / ModularForm.eta ((τ : ℂ) / 2) ^ 8 =
      16 * s0Fun τ * HFun (halfUpper τ) ^ 4 := by
    rw [s0Fun_apply, tFun_def, HFun_def, coe_halfUpper, show 2 * ((τ : ℂ) / 2) = (τ : ℂ) by ring]
    field_simp [eta_ne_zero τ, eta_ne_zero (halfUpper τ)]
  have hsq := congrArg (· ^ 2) (hH4S.trans hH4_alt)
  rw [mul_pow, ← pow_mul, ← zpow_natCast _ 2, ← zpow_mul, show 4 * 2 = 8 by norm_num,
    show (-4 : ℤ) * (2 : ℕ) = -8 by norm_num] at hsq
  rw [SL_slash_apply, ModularGroup.denom_S]; simp only [traceSumFun]
  rw [mul_right_comm, hsq, hs0S, hs1S, div_eq_mul_inv]; ring
private lemma tendsto_s0_sq_div_tFun :
    Tendsto (fun τ : ℍ ↦ s0Fun τ ^ 2 / tFun τ) atImInfty (𝓝 1) := by
  have hq := qParam_tendsto_atImInfty two_pos
  have hP1 : Tendsto (fun τ : ℍ ↦ ∏' n : ℕ, (1 + Periodic.qParam 2 (τ : ℂ) ^ (n + 1)))
      atImInfty (𝓝 1) := by
    simpa [sub_neg_eq_add] using TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ : ℍ ↦ (-1 : ℂ))
      hq (by simpa using hq.mul_const (-1 : ℂ))
  have hP2 : Tendsto (fun τ : ℍ ↦ ∏' n : ℕ, (1 + (Periodic.qParam 2 (τ : ℂ) ^ 2) ^ (n + 1)))
      atImInfty (𝓝 1) := by
    simpa [sub_neg_eq_add] using TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ : ℍ ↦ (-1 : ℂ))
      (by simpa using hq.pow 2) (by simpa using (hq.pow 2).mul_const (-1 : ℂ))
  refine ((hP1.pow 48).div (hP2.pow 24) (by norm_num)).congr'
    (Eventually.of_forall fun τ ↦ ?_) |>.trans
    (le_of_eq <| congrArg 𝓝 (by norm_num : ((1 : ℂ) ^ 48 / (1 : ℂ) ^ 24 : ℂ) = 1))
  have hxne : Periodic.qParam 2 (τ : ℂ) ≠ 0 := by simp [Periodic.qParam, Complex.exp_ne_zero]
  dsimp only [Pi.div_def]
  rw [s0Fun_apply, tFun_eq_qParam_mul_tprod, tFun_eq_qParam_mul_tprod, qParam_one_halfUpper,
    ← qParam_two_sq, mul_pow, ← pow_mul]; field_simp [hxne]
private noncomputable def traceSumMod : ModularForm Γ₀2 8 where
  toFun := traceSumFun
  slash_action_eq' := traceSumFun_slash_Gamma0_two
  holo' := (mdifferentiable_HFun.pow 8).mul
    ((mdifferentiable_tFun.comp mdifferentiable_halfUpper).add
      (mdifferentiable_tFun.comp mdifferentiable_halfShiftUpper))
  bdd_at_cusps' {c} hc := by
    have ht0 : Tendsto halfUpper atImInfty atImInfty :=
      (show halfUpper = _ from funext halfUpper_eq_smul) ▸
        UpperHalfPlane.tendsto_smul_atImInfty (by simp)
    have ht1 : Tendsto halfShiftUpper atImInfty atImInfty :=
      (show halfShiftUpper = _ from funext halfShiftUpper_eq_smul) ▸
        UpperHalfPlane.tendsto_smul_atImInfty (by simp)
    have htLim := tendsto_atImInfty_of_qExpansion periodic_tFun analyticAt_cuspFunction_tFun
      qExpansion_tFun_coeff_zero
    have hHLim := tendsto_atImInfty_of_qExpansion periodic_HFun analyticAt_cuspFunction_HFun
      qExpansion_HFun_coeff_zero
    have hs0 := htLim.comp ht0; have hs1 := htLim.comp ht1
    refine bdd_at_cusps_Gamma0_two_of_infty_S traceSumFun_slash_Gamma0_two ?_ ?_ hc
    · exact ((by simpa using (hHLim.pow 8).mul (hs0.add hs1) :
        Tendsto (fun τ : ℍ ↦ HFun τ ^ 8 * (s0Fun τ + s1Fun τ)) atImInfty (𝓝 0)).congr
        fun τ ↦ by simp [traceSumFun]).isBigO_one ℝ
    · exact (((tendsto_const_nhds.mul ((hHLim.comp ht0).pow 8)).mul
        ((tendsto_const_nhds.mul tendsto_s0_sq_div_tFun).add ((hs0.pow 2).mul hs1))).congr
        fun τ ↦ (traceSumFun_slash_S_eq τ).symm).isBigO_one ℝ
private noncomputable def traceSumRHS : ModularForm Γ₀2 8 :=
  (48 : ℂ) • ModularForm.mcast (by decide : (4 + 4 : ℤ) = 8) (H4Mod.mul H4tMod) +
    (4096 : ℂ) • ModularForm.mcast (by decide : (4 + 4 : ℤ) = 8) (H4tMod.mul H4tMod)
private lemma periodic_two_comp {f : ℍ → ℂ} {g : ℍ → ℍ} (hf : Periodic (f ∘ ofComplex) 1)
    (hg : ∀ z : ℂ, 0 < z.im → 0 < (z + 2).im →
      g (ofComplex (z + 2)) = (1 : ℝ) +ᵥ g (ofComplex z)) :
    Periodic ((fun τ ↦ f (g τ)) ∘ ofComplex) 2 := fun z ↦ by
  by_cases hz : 0 < z.im
  · have hv : (1 : ℝ) +ᵥ g (ofComplex z) = ofComplex ((g (ofComplex z) : ℂ) + 1) := by
      have hp : 0 < ((g (ofComplex z) : ℂ) + 1).im := by
        simpa [Complex.add_im] using (g (ofComplex z)).im_pos
      exact UpperHalfPlane.ext <| by
        rw [coe_vadd, Complex.ofReal_one, ofComplex_apply_of_im_pos hp]; dsimp; ring
    simp only [comp_apply, hg z hz (by simpa using hz), hv]
    simpa [comp_apply] using hf (g (ofComplex z) : ℂ)
  · simp only [comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp (by simpa using hz : ¬ 0 < (z + 2).im))]
private lemma cuspFunction_two_eventuallyEq_comp {f : ℍ → ℂ} {hφ : ℍ → ℍ} {φ : ℂ → ℂ}
    (hfper : Periodic (f ∘ ofComplex) 1) (hfan : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hφc : ContinuousAt φ 0) (hφ0 : φ 0 = 0)
    (hq : ∀ τ : ℍ, Periodic.qParam 1 (hφ τ : ℂ) = φ (Periodic.qParam 2 (τ : ℂ))) :
    cuspFunction 2 (fun τ ↦ f (hφ τ)) =ᶠ[𝓝 0] fun x ↦ cuspFunction 1 f (φ x) := by
  refine TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt ?_
    (hfan.continuousAt.comp_of_eq hφc hφ0)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq0 hqb
  have hqnz : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq0
  have him := Periodic.im_invQParam_pos_of_norm_lt_one two_pos (mem_ball_zero_iff.mp hqb) hqnz
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hqnz, ofComplex_apply_of_im_pos him,
    ← eq_cuspFunction (hφ ⟨_, him⟩) one_ne_zero hfper, hq,
    Periodic.qParam_right_inv two_ne_zero hqnz]
private lemma qExpansion_two_eq_expand {f : ℍ → ℂ} (hfper : Periodic (f ∘ ofComplex) 1)
    (hfan : AnalyticAt ℂ (cuspFunction 1 f) 0) : AnalyticAt ℂ (cuspFunction 2 f) 0 ∧
      qExpansion 2 f = PowerSeries.expand 2 two_ne_zero (qExpansion 1 f) := by
  have hev := cuspFunction_two_eventuallyEq_comp (hφ := id) (φ := fun x ↦ x ^ 2)
    hfper hfan (continuousAt_id.pow 2) (by norm_num) (fun τ ↦ (qParam_two_sq (τ : ℂ)).symm)
  have han2 : AnalyticAt ℂ (cuspFunction 2 f) 0 :=
    (hfan.comp_of_eq (analyticAt_id.pow 2) (by norm_num)).congr hev.symm
  have hps := TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction hfan
  have hps2 : HasFPowerSeriesAt (cuspFunction 2 f) (FormalMultilinearSeries.ofScalars ℂ
      fun n ↦ if 2 ∣ n then (qExpansion 1 f).coeff (n / 2) else 0) 0 := by
    rw [hasFPowerSeriesAt_iff] at hps ⊢
    have hpow : Tendsto (fun x : ℂ ↦ x ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).continuousAt (x := (0 : ℂ))).tendsto
    filter_upwards [hev, hpow.eventually (by simpa [zero_add] using hps)] with x hx1 hx2
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars]
    change HasSum _ (cuspFunction 2 (fun τ ↦ f (id τ)) x); rw [hx1]
    rw [← (Function.Injective.hasSum_iff (mul_right_injective₀ two_ne_zero) fun m hm ↦ by
      have hnd : ¬ 2 ∣ m := fun ⟨k, hk⟩ ↦ (Set.mem_range.not.mp hm) ⟨k, hk.symm⟩; simp [hnd])]
    exact (by simpa [pow_mul] using hx2 : HasSum (fun n : ℕ ↦ x ^ (2 * n) *
      (qExpansion 1 f).coeff n) (cuspFunction 1 f (x ^ 2))).congr_fun fun n ↦ by
      simp [comp_apply, dvd_mul_right, Nat.mul_div_cancel_left _ two_pos]
  refine ⟨han2, ?_⟩
  ext n; have hn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n)
    ((TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction han2).eq_formalMultilinearSeries hps2)
  simpa [FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_expand] using hn

/-- Substitution of `-X` extracts the `n`-th coefficient scaled by `(-1)ⁿ`. -/
theorem coeff_subst_neg_X {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f.subst (-PowerSeries.X) : PowerSeries R) = (-1 : R) ^ n * f.coeff n := by
  rw [show (-PowerSeries.X : PowerSeries R) = (-1 : R) • PowerSeries.X by simp,
    ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_rescale]
/-- Ring-homomorphism map commutes with substitution of `-X`. -/
theorem map_subst_neg_X {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : PowerSeries R) : (PowerSeries.map φ f).subst (-PowerSeries.X) =
      PowerSeries.map φ (f.subst (-PowerSeries.X)) := by ext n; simp [coeff_subst_neg_X]

private def HasQ2 (f : ℍ → ℂ) (P : PowerSeries ℤ) : Prop := MDiff f ∧
  Periodic (f ∘ ofComplex) 2 ∧ AnalyticAt ℂ (cuspFunction 2 f) 0 ∧
    qExpansion 2 f = PowerSeries.map (Int.castRingHom ℂ) P
private lemma hasQ2_const (c : ℤ) : HasQ2 (fun _ : ℍ ↦ (c : ℂ)) (PowerSeries.C c) :=
  ⟨mdifferentiable_const, fun _ ↦ rfl,
    by rw [TauCeti.UpperHalfPlane.cuspFunction_const]; exact analyticAt_const,
    by ext n; rw [UpperHalfPlane.qExpansion_coeff, TauCeti.UpperHalfPlane.cuspFunction_const,
         PowerSeries.coeff_map, PowerSeries.coeff_C]; rcases n with _ | n <;>
         simp [iteratedDeriv_succ']⟩
private lemma hasQ2_add {f g : ℍ → ℂ} {P Q : PowerSeries ℤ} (hf : HasQ2 f P) (hg : HasQ2 g Q) :
    HasQ2 (f + g) (P + Q) :=
  ⟨hf.1.add hg.1, fun z ↦ by simpa [comp_apply] using congrArg₂ (· + ·) (hf.2.1 z) (hg.2.1 z),
    (UpperHalfPlane.cuspFunction_add hf.2.2.1.continuousAt hg.2.2.1.continuousAt).symm ▸
      hf.2.2.1.add hg.2.2.1, by rw [qExpansion_add hf.2.2.1 hg.2.2.1, hf.2.2.2, hg.2.2.2, map_add]⟩
private lemma hasQ2_sub {f g : ℍ → ℂ} {P Q : PowerSeries ℤ} (hf : HasQ2 f P) (hg : HasQ2 g Q) :
    HasQ2 (f - g) (P - Q) :=
  ⟨hf.1.sub hg.1, fun z ↦ by simpa [comp_apply] using congrArg₂ (· - ·) (hf.2.1 z) (hg.2.1 z),
    (UpperHalfPlane.cuspFunction_sub hf.2.2.1.continuousAt hg.2.2.1.continuousAt).symm ▸
      hf.2.2.1.sub hg.2.2.1, by rw [qExpansion_sub hf.2.2.1 hg.2.2.1, hf.2.2.2, hg.2.2.2, map_sub]⟩
private lemma hasQ2_mul {f g : ℍ → ℂ} {P Q : PowerSeries ℤ} (hf : HasQ2 f P) (hg : HasQ2 g Q) :
    HasQ2 (f * g) (P * Q) :=
  ⟨hf.1.mul hg.1, fun z ↦ by simpa [comp_apply] using congrArg₂ (· * ·) (hf.2.1 z) (hg.2.1 z),
    (UpperHalfPlane.cuspFunction_mul hf.2.2.1.continuousAt hg.2.2.1.continuousAt).symm ▸
      hf.2.2.1.mul hg.2.2.1, by rw [qExpansion_mul hf.2.2.1 hg.2.2.1, hf.2.2.2, hg.2.2.2, map_mul]⟩
private lemma hasQ2_pow {f : ℍ → ℂ} {P : PowerSeries ℤ} (hf : HasQ2 f P) (k : ℕ) :
    HasQ2 (f ^ k) (P ^ k) :=
  ⟨hf.1.pow k, fun z ↦ by simpa [comp_apply] using congrArg (· ^ k) (hf.2.1 z),
    (TauCeti.UpperHalfPlane.cuspFunction_pow hf.2.2.1.continuousAt k).symm ▸ hf.2.2.1.pow k,
    by rw [TauCeti.UpperHalfPlane.qExpansion_pow hf.2.2.1 k, hf.2.2.2, map_pow]⟩
private lemma hasQ2_intMul {c : ℤ} {f : ℍ → ℂ} {P : PowerSeries ℤ} (hf : HasQ2 f P) :
    HasQ2 (fun τ ↦ (c : ℂ) * f τ) ((c : PowerSeries ℤ) * P) := by
  simpa [Pi.mul_def, map_intCast] using hasQ2_mul (hasQ2_const c) hf
private lemma hasQ2_branches {f : ℍ → ℂ} {P : PowerSeries ℤ} (hfhol : MDiff f)
    (hfper : Periodic (f ∘ ofComplex) 1) (hfan : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hfq : qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) P) :
    HasQ2 (fun τ ↦ f (halfUpper τ)) P ∧ HasQ2 (fun τ ↦ f (halfShiftUpper τ))
      (P.subst (-PowerSeries.X)) ∧ HasQ2 f (PowerSeries.expand 2 two_ne_zero P) := by
  have hev0 := cuspFunction_two_eventuallyEq_comp (hφ := halfUpper) (φ := id)
    hfper hfan continuousAt_id rfl qParam_one_halfUpper
  have hev1 := cuspFunction_two_eventuallyEq_comp (hφ := halfShiftUpper) (φ := Neg.neg)
    hfper hfan continuousAt_neg neg_zero qParam_one_halfShiftUpper
  have hq0 : qExpansion 2 (fun τ ↦ f (halfUpper τ)) = PowerSeries.map (Int.castRingHom ℂ) P := by
    rw [← hfq]; ext n; rw [UpperHalfPlane.qExpansion_coeff, UpperHalfPlane.qExpansion_coeff,
      hev0.iteratedDeriv_eq]; rfl
  have hq1 : qExpansion 2 (fun τ ↦ f (halfShiftUpper τ)) =
      PowerSeries.map (Int.castRingHom ℂ) (P.subst (-PowerSeries.X)) := by
    ext n; rw [UpperHalfPlane.qExpansion_coeff, hev1.iteratedDeriv_eq, iteratedDeriv_comp_neg,
      neg_zero, smul_eq_mul, PowerSeries.coeff_map, coeff_subst_neg_X]
    have hc := congrArg (PowerSeries.coeff n) hfq
    rw [UpperHalfPlane.qExpansion_coeff, PowerSeries.coeff_map] at hc
    simp only [map_mul, map_pow, map_neg, map_one, ← hc]; ring
  obtain ⟨han2, hq2⟩ := qExpansion_two_eq_expand hfper hfan
  rw [hfq, ← PowerSeries.map_expand] at hq2
  exact ⟨⟨hfhol.comp mdifferentiable_halfUpper,
      periodic_two_comp (g := halfUpper) hfper fun z hz hz2 ↦ UpperHalfPlane.ext <| by
        rw [coe_halfUpper, coe_vadd, coe_halfUpper, ofComplex_apply_of_im_pos hz,
          ofComplex_apply_of_im_pos hz2]; push_cast; ring, hfan.congr hev0.symm, hq0⟩,
    ⟨hfhol.comp mdifferentiable_halfShiftUpper,
      periodic_two_comp (g := halfShiftUpper) hfper fun z hz hz2 ↦ UpperHalfPlane.ext <| by
        rw [coe_halfShiftUpper, coe_vadd, coe_halfShiftUpper, ofComplex_apply_of_im_pos hz,
          ofComplex_apply_of_im_pos hz2]; push_cast; ring,
      (hfan.comp_of_eq analyticAt_id.neg neg_zero).congr hev1.symm, hq1⟩,
    ⟨hfhol, fun z ↦ by simpa only [comp_apply, show z + (2 : ℂ) = z + 1 + 1 by ring] using
      (hfper (z + 1)).trans (hfper z), han2, hq2⟩⟩
private lemma eq_of_hasQ2 {f g : ℍ → ℂ} {P Q : PowerSeries ℤ} (hf : HasQ2 f P) (hg : HasQ2 g Q)
    (hPQ : P = Q) : ∀ τ : ℍ, f τ = g τ := by
  have hq : qExpansion 2 f = qExpansion 2 g := by rw [hf.2.2.2, hg.2.2.2, hPQ]
  have hpf := TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction hf.2.2.1
  have hpg := TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction hg.2.2.1
  rw [hasFPowerSeriesAt_iff] at hpf hpg
  have hcf : cuspFunction 2 f =ᶠ[𝓝 0] cuspFunction 2 g := by
    filter_upwards [hpf, hpg] with x hxf hxg
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, hq] at hxf hxg
    exact hxf.tsum_eq.symm.trans hxg.tsum_eq
  obtain ⟨A, hA⟩ := (atImInfty_mem {τ : ℍ | f τ = g τ}).mp <| by
    filter_upwards [(qParam_tendsto_atImInfty two_pos).eventually hcf] with τ hτ
    exact (eq_cuspFunction τ two_ne_zero hf.2.1).symm.trans
      (hτ.trans (eq_cuspFunction τ two_ne_zero hg.2.1))
  let z₀ : ℂ := ((max A 1 + 1 : ℝ) : ℂ) * I
  have hz₀ : z₀ ∈ upperHalfPlaneSet := by
    change 0 < z₀.im; simp [z₀]; linarith [le_max_right A 1]
  have hloc : f ∘ ofComplex =ᶠ[𝓝 z₀] g ∘ ofComplex := by
    refine eventuallyEq_of_mem
      (Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 2)) fun w hw ↦ ?_
    have hdist := lt_of_le_of_lt (Complex.abs_im_le_norm (w - z₀))
      (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw)
    rw [Complex.sub_im, (by simp [z₀] : z₀.im = max A 1 + 1), abs_lt] at hdist
    have hwpos : 0 < w.im := by linarith [le_max_right A 1]
    simp only [comp_apply, ofComplex_apply_of_im_pos hwpos]
    exact hA ⟨w, hwpos⟩ (show A ≤ (⟨w, hwpos⟩ : ℍ).im by simp; linarith [le_max_left A 1])
  have heqOn := ((UpperHalfPlane.mdifferentiable_iff.mp hf.1).analyticOnNhd
    isOpen_upperHalfPlaneSet).eqOn_of_preconnected_of_eventuallyEq
    ((UpperHalfPlane.mdifferentiable_iff.mp hg.1).analyticOnNhd isOpen_upperHalfPlaneSet)
    (Complex.isConnected_of_upperHalfPlane (Set.Subset.refl _)
      fun _ hz ↦ le_of_lt (Set.mem_ofPred_eq.mp hz)).isPreconnected hz₀ hloc
  intro τ; simpa [comp_apply, ofComplex_apply] using heqOn τ.im_pos
private lemma tFun_hasQ2_branches :
    HasQ2 (fun τ ↦ tFun (halfUpper τ)) tSeriesInt ∧
      HasQ2 (fun τ ↦ tFun (halfShiftUpper τ)) (tSeriesInt.subst (-PowerSeries.X)) ∧
      HasQ2 tFun (PowerSeries.expand 2 two_ne_zero tSeriesInt) :=
  hasQ2_branches mdifferentiable_tFun periodic_tFun analyticAt_cuspFunction_tFun
    qExpansion_tFun_eq_map
private lemma qExpansion_two_Gamma0_two_8 (F : ModularForm Γ₀2 8) :
    qExpansion 2 F = PowerSeries.expand 2 two_ne_zero (qExpansion 1 F) :=
  (qExpansion_two_eq_expand
    (SlashInvariantFormClass.periodic_comp_ofComplex F
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2))
    (ModularFormClass.analyticAt_cuspFunction_zero F one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2))).2
private lemma GMod_coeffs_vanish :
    ∀ i ≤ 2, (qExpansion 1 traceSumMod).coeff i = (qExpansion 1 traceSumRHS).coeff i := by
  have ht := tFun_hasQ2_branches
  have hH := hasQ2_branches mdifferentiable_HFun periodic_HFun analyticAt_cuspFunction_HFun
    qExpansion_HFun_eq_map
  have hL2 := (hasQ2_mul (hasQ2_pow hH.2.2 8) (hasQ2_add ht.1 ht.2.1)).2.2.2
  have hR2 := (hasQ2_mul (hasQ2_pow hH.2.2 8) (hasQ2_add (hasQ2_intMul (c := 48) ht.2.2)
    (hasQ2_intMul (c := 4096) (hasQ2_pow ht.2.2 2)))).2.2.2
  rw [show (HFun ^ 8 * ((fun τ ↦ tFun (halfUpper τ)) + fun τ ↦ tFun (halfShiftUpper τ))) =
      ⇑traceSumMod from rfl] at hL2
  rw [show (HFun ^ 8 * ((fun τ ↦ ((48 : ℤ) : ℂ) * tFun τ) +
      fun τ ↦ ((4096 : ℤ) : ℂ) * (tFun ^ 2) τ)) = ⇑traceSumRHS from funext fun τ ↦ by
    change (HFun τ ^ 8) * (((48 : ℤ) : ℂ) * tFun τ + ((4096 : ℤ) : ℂ) * (tFun τ ^ 2)) =
      (48 : ℂ) * (H4Mod τ * H4tMod τ) + (4096 : ℂ) * (H4tMod τ * H4tMod τ)
    simp only [H4Mod_apply, H4tMod_apply, Int.cast_ofNat]; ring] at hR2
  have htc : tSeriesInt.coeff 0 = 0 ∧ tSeriesInt.coeff 1 = 1 ∧ tSeriesInt.coeff 2 = 24 ∧
      tSeriesInt.coeff 3 = 300 ∧ tSeriesInt.coeff 4 = 2624 := by
    have h0 := qExpansion_tFun_coeff_zero; have h1 := qExpansion_tFun_coeff_one
    have h2 := qExpansion_tFun_coeff_two; have h3 := qExpansion_tFun_coeff_three
    have h4 := qExpansion_tFun_coeff_four
    simp only [qExpansion_tFun_eq_map, PowerSeries.coeff_map, eq_intCast] at h0 h1 h2 h3 h4
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2,
      by exact_mod_cast h3, by exact_mod_cast h4⟩
  have hPQ : ∀ k ≤ 4, (tSeriesInt + tSeriesInt.subst (-PowerSeries.X)).coeff k =
      (((48 : ℤ) : PowerSeries ℤ) * PowerSeries.expand 2 two_ne_zero tSeriesInt +
        ((4096 : ℤ) : PowerSeries ℤ) *
          (PowerSeries.expand 2 two_ne_zero tSeriesInt) ^ 2).coeff k := fun k hk ↦ by
    have hsq : ∀ m ≤ 4, (PowerSeries.expand 2 two_ne_zero tSeriesInt ^ 2).coeff m =
        if m = 4 then 1 else 0 := fun m hm ↦ by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (PowerSeries.expand 2 two_ne_zero tSeriesInt).coeff a *
          (PowerSeries.expand 2 two_ne_zero tSeriesInt).coeff b)]
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl|rfl|rfl|rfl|rfl <;>
        simp [Finset.sum_range_succ, PowerSeries.coeff_expand, htc.1, htc.2.1, htc.2.2.1]
    simp only [Int.cast_ofNat, map_add, coeff_subst_neg_X, PowerSeries.coeff_ofNat_mul, hsq k hk,
      PowerSeries.coeff_expand]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl|rfl|rfl|rfl|rfl <;>
      simp [htc.1, htc.2.1, htc.2.2.1, htc.2.2.2.1, htc.2.2.2.2]
  intro i hi
  have hcM := congrArg (PowerSeries.coeff (2 * i))
    ((qExpansion_two_Gamma0_two_8 traceSumMod).symm.trans hL2)
  have hcR := congrArg (PowerSeries.coeff (2 * i))
    ((qExpansion_two_Gamma0_two_8 traceSumRHS).symm.trans hR2)
  rw [PowerSeries.coeff_expand_mul] at hcM hcR; rw [hcM, hcR, PowerSeries.coeff_map,
    PowerSeries.coeff_map]; congr 1; simp only [PowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun p hp ↦
    by rw [hPQ p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)]

/-- Sum part of the degree-two modular equation: `s₀(τ) + s₁(τ) = 48 t(τ) + 4096 t(τ)²`. -/
theorem s0Fun_add_s1Fun (τ : ℍ) : s0Fun τ + s1Fun τ = 48 * tFun τ + 4096 * tFun τ ^ 2 := by
  have hτ := congrArg (fun f : ModularForm Γ₀2 8 ↦ f τ) (sturm_bound_Gamma0_two GMod_coeffs_vanish)
  change traceSumFun τ = 48 * (H4Mod τ * H4tMod τ) + 4096 * (H4tMod τ * H4tMod τ) at hτ
  simp only [traceSumFun, H4Mod_apply, H4tMod_apply] at hτ
  exact mul_left_cancel₀ (pow_ne_zero 8 (HFun_ne_zero τ)) (by linear_combination hτ)

theorem y0Fun_add_y1Fun (τ : ℍ) : y0Fun τ + y1Fun τ = 6 * uFun τ + 8 * uFun τ ^ 2 := by
  rw [y0Fun_apply, y1Fun_apply, uFun_def]; linear_combination 8 * s0Fun_add_s1Fun τ
theorem y0Fun_mul_y1Fun (τ : ℍ) : y0Fun τ * y1Fun τ = -uFun τ := by
  rw [y0Fun_apply, y1Fun_apply, uFun_def]; linear_combination 64 * s0Fun_mul_s1Fun τ
theorem y0Fun_sq_eq (τ : ℍ) :
    y0Fun τ ^ 2 - (6 * uFun τ + 8 * uFun τ ^ 2) * y0Fun τ - uFun τ = 0 := by
  linear_combination y0Fun τ * y0Fun_add_y1Fun τ - y0Fun_mul_y1Fun τ
theorem y1Fun_sq_eq (τ : ℍ) :
    y1Fun τ ^ 2 - (6 * uFun τ + 8 * uFun τ ^ 2) * y1Fun τ - uFun τ = 0 := by
  linear_combination y1Fun τ * y0Fun_add_y1Fun τ - y0Fun_mul_y1Fun τ

/-! #### Formal `x = q^{1/2}` Series Counterparts -/

/-- Formal `x`-series for the first branch `s₀(x) = t(x) ∈ ℤ⟦x⟧`. -/
noncomputable def s0SeriesInt : PowerSeries ℤ := tSeriesInt
/-- Formal `x`-series for the second branch `s₁(x) = t(-x) ∈ ℤ⟦x⟧`. -/
noncomputable def s1SeriesInt : PowerSeries ℤ := tSeriesInt.subst (-PowerSeries.X)
/-- Formal `x`-series for the rescaled first branch `y₀(x) = 8 s₀(x) ∈ ℤ⟦x⟧`. -/
noncomputable def y0SeriesInt : PowerSeries ℤ := 8 * s0SeriesInt
/-- Formal `x`-series for the rescaled second branch `y₁(x) = 8 s₁(x) ∈ ℤ⟦x⟧`. -/
noncomputable def y1SeriesInt : PowerSeries ℤ := 8 * s1SeriesInt
/-- Formal `x`-series `t₂(x) = t(x²) ∈ ℤ⟦x⟧`. -/
noncomputable def t2SeriesInt : PowerSeries ℤ := PowerSeries.expand 2 two_ne_zero tSeriesInt
/-- Formal `x`-series `u₂(x) = u(x²) ∈ ℤ⟦x⟧`. -/
noncomputable def u2SeriesInt : PowerSeries ℤ := PowerSeries.expand 2 two_ne_zero uSeriesInt

theorem s0SeriesInt_def : s0SeriesInt = tSeriesInt := by rw [s0SeriesInt]
theorem s1SeriesInt_def : s1SeriesInt = tSeriesInt.subst (-PowerSeries.X) := by rw [s1SeriesInt]
theorem y0SeriesInt_def : y0SeriesInt = 8 * s0SeriesInt := by rw [y0SeriesInt]
theorem y1SeriesInt_def : y1SeriesInt = 8 * s1SeriesInt := by rw [y1SeriesInt]
theorem t2SeriesInt_def : t2SeriesInt = PowerSeries.expand 2 two_ne_zero tSeriesInt := by
  rw [t2SeriesInt]
theorem u2SeriesInt_def : u2SeriesInt = PowerSeries.expand 2 two_ne_zero uSeriesInt := by
  rw [u2SeriesInt]

private lemma u2SeriesInt_eq : u2SeriesInt = 64 * t2SeriesInt := by
  rw [u2SeriesInt_def, uSeriesInt_def, t2SeriesInt_def, map_mul, map_ofNat]
private lemma intSeries_eq_of_map_complex {A B : PowerSeries ℤ}
    (h : PowerSeries.map (Int.castRingHom ℂ) A = PowerSeries.map (Int.castRingHom ℂ) B) :
    A = B := by ext n; simpa [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) h

/-- Formal sum identity `s₀ + s₁ = 48 t₂ + 4096 t₂²` in `ℤ⟦x⟧`. -/
theorem s0SeriesInt_add_s1SeriesInt :
    s0SeriesInt + s1SeriesInt = 48 * t2SeriesInt + 4096 * t2SeriesInt ^ 2 := by
  have ht := tFun_hasQ2_branches
  have h1 := (hasQ2_add ht.1 ht.2.1).2.2.2
  have h2 := (hasQ2_add (hasQ2_intMul (c := 48) ht.2.2)
    (hasQ2_intMul (c := 4096) (hasQ2_pow ht.2.2 2))).2.2.2
  rw [show (fun τ ↦ tFun (halfUpper τ)) + (fun τ ↦ tFun (halfShiftUpper τ)) =
      (fun τ ↦ ((48 : ℤ) : ℂ) * tFun τ) + fun τ ↦ ((4096 : ℤ) : ℂ) * (tFun ^ 2) τ from
    funext fun τ ↦ by simpa [s0Fun_apply, s1Fun_apply] using s0Fun_add_s1Fun τ] at h1
  refine intSeries_eq_of_map_complex ?_
  simpa [s0SeriesInt_def, s1SeriesInt_def, t2SeriesInt_def, map_add, map_mul, map_pow]
    using h1.symm.trans h2

/-- Formal product identity `s₀ s₁ = -t₂` in `ℤ⟦x⟧`. -/
theorem s0SeriesInt_mul_s1SeriesInt : s0SeriesInt * s1SeriesInt = -t2SeriesInt := by
  have ht := tFun_hasQ2_branches
  have h1 := (hasQ2_mul ht.1 ht.2.1).2.2.2
  have h2 := (hasQ2_intMul (c := -1) ht.2.2).2.2.2
  rw [show (fun τ ↦ tFun (halfUpper τ)) * (fun τ ↦ tFun (halfShiftUpper τ)) =
      fun τ ↦ ((-1 : ℤ) : ℂ) * tFun τ from
    funext fun τ ↦ by simpa [s0Fun_apply, s1Fun_apply] using s0Fun_mul_s1Fun τ] at h1
  refine intSeries_eq_of_map_complex ?_
  simpa [s0SeriesInt_def, s1SeriesInt_def, t2SeriesInt_def, map_mul, map_neg]
    using h1.symm.trans h2

theorem y0SeriesInt_add_y1SeriesInt :
    y0SeriesInt + y1SeriesInt = 6 * u2SeriesInt + 8 * u2SeriesInt ^ 2 := by
  rw [y0SeriesInt_def, y1SeriesInt_def, u2SeriesInt_eq]
  linear_combination 8 * s0SeriesInt_add_s1SeriesInt
theorem y0SeriesInt_mul_y1SeriesInt : y0SeriesInt * y1SeriesInt = -u2SeriesInt := by
  rw [y0SeriesInt_def, y1SeriesInt_def, u2SeriesInt_eq]
  linear_combination 64 * s0SeriesInt_mul_s1SeriesInt
theorem y0SeriesInt_sq_eq :
    y0SeriesInt ^ 2 - (6 * u2SeriesInt + 8 * u2SeriesInt ^ 2) * y0SeriesInt - u2SeriesInt = 0 := by
  linear_combination y0SeriesInt * y0SeriesInt_add_y1SeriesInt - y0SeriesInt_mul_y1SeriesInt
theorem y1SeriesInt_sq_eq :
    y1SeriesInt ^ 2 - (6 * u2SeriesInt + 8 * u2SeriesInt ^ 2) * y1SeriesInt - u2SeriesInt = 0 := by
  linear_combination y1SeriesInt * y0SeriesInt_add_y1SeriesInt - y0SeriesInt_mul_y1SeriesInt

/-! ### 2. Algebraic and Differential Branch Identities -/

/-- Formal `x`-series for the first branch `J₀(x) = J(x) ∈ ℤ⟦x⟧`. -/
noncomputable def J0SeriesInt : PowerSeries ℤ := JSeriesInt
/-- Formal `x`-series for the second branch `J₁(x) = J(-x) ∈ ℤ⟦x⟧`. -/
noncomputable def J1SeriesInt : PowerSeries ℤ := JSeriesInt.subst (-PowerSeries.X)
/-- Formal `x`-series `J₂(x) = J(x²) ∈ ℤ⟦x⟧`. -/
noncomputable def J2SeriesInt : PowerSeries ℤ := PowerSeries.expand 2 two_ne_zero JSeriesInt
/-- Formal `x`-series for the first branch `T₀(x) = T(x) ∈ ℤ⟦x⟧`. -/
noncomputable def Tcal0SeriesInt : PowerSeries ℤ := TcalSeriesInt
/-- Formal `x`-series for the second branch `T₁(x) = T(-x) ∈ ℤ⟦x⟧`. -/
noncomputable def Tcal1SeriesInt : PowerSeries ℤ := TcalSeriesInt.subst (-PowerSeries.X)
/-- Formal `x`-series `T₂(x) = T(x²) ∈ ℤ⟦x⟧`. -/
noncomputable def Tcal2SeriesInt : PowerSeries ℤ := PowerSeries.expand 2 two_ne_zero TcalSeriesInt

theorem J0SeriesInt_def : J0SeriesInt = JSeriesInt := by rw [J0SeriesInt]
theorem J1SeriesInt_def : J1SeriesInt = JSeriesInt.subst (-PowerSeries.X) := by rw [J1SeriesInt]
theorem J2SeriesInt_def : J2SeriesInt = PowerSeries.expand 2 two_ne_zero JSeriesInt := by
  rw [J2SeriesInt]
theorem Tcal0SeriesInt_def : Tcal0SeriesInt = TcalSeriesInt := by rw [Tcal0SeriesInt]
theorem Tcal1SeriesInt_def : Tcal1SeriesInt = TcalSeriesInt.subst (-PowerSeries.X) := by
  rw [Tcal1SeriesInt]
theorem Tcal2SeriesInt_def : Tcal2SeriesInt = PowerSeries.expand 2 two_ne_zero TcalSeriesInt := by
  rw [Tcal2SeriesInt]

private lemma hasSubst_neg_X {R : Type*} [CommRing R] :
    PowerSeries.HasSubst (-PowerSeries.X : PowerSeries R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
private lemma DSeries_subst_neg_X {R : Type*} [CommRing R] (f : PowerSeries R) :
    DSeries (f.subst (-PowerSeries.X) : PowerSeries R) = (DSeries f).subst (-PowerSeries.X) := by
  ext n; simp [coeff_subst_neg_X]; ring
private lemma DSeries_expand_two {R : Type*} [CommRing R] (f : PowerSeries R) :
    DSeries (PowerSeries.expand 2 two_ne_zero f) =
      2 * PowerSeries.expand 2 two_ne_zero (DSeries f) := by
  ext n; rw [coeff_DSeries, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_expand,
    PowerSeries.coeff_expand]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h; rw [Nat.mul_div_cancel_left _ two_pos, coeff_DSeries]; push_cast; ring
  · simp
private lemma DSeries_uSeriesInt : DSeries uSeriesInt = uSeriesInt * JSeriesInt := by
  rw [uSeriesInt_def, show (64 : PowerSeries ℤ) = PowerSeries.C 64 from
    (map_ofNat PowerSeries.C 64).symm, DSeries_mul, DSeries_C, zero_mul, zero_add,
    DSeries_tSeriesInt, mul_assoc]
private lemma DSeries_y0SeriesInt : DSeries y0SeriesInt = y0SeriesInt * J0SeriesInt := by
  rw [y0SeriesInt_def, s0SeriesInt_def, J0SeriesInt_def, show (8 : PowerSeries ℤ) =
    PowerSeries.C 8 from (map_ofNat PowerSeries.C 8).symm, DSeries_mul, DSeries_C, zero_mul,
    zero_add, DSeries_tSeriesInt, mul_assoc]
private lemma DSeries_y1SeriesInt : DSeries y1SeriesInt = y1SeriesInt * J1SeriesInt := by
  rw [y1SeriesInt_def, s1SeriesInt_def, J1SeriesInt_def, show (8 : PowerSeries ℤ) =
    PowerSeries.C 8 from (map_ofNat PowerSeries.C 8).symm, DSeries_mul, DSeries_C, zero_mul,
    zero_add, DSeries_subst_neg_X, DSeries_tSeriesInt, PowerSeries.subst_mul hasSubst_neg_X,
    mul_assoc]
private lemma DSeries_u2SeriesInt : DSeries u2SeriesInt = 2 * u2SeriesInt * J2SeriesInt := by
  rw [u2SeriesInt_def, J2SeriesInt_def, DSeries_expand_two, DSeries_uSeriesInt, map_mul, mul_assoc]
private lemma J_branch_of_sq_eq {y Jy : PowerSeries ℤ}
    (hsq : y ^ 2 - (6 * u2SeriesInt + 8 * u2SeriesInt ^ 2) * y - u2SeriesInt = 0)
    (hDy : DSeries y = y * Jy) :
    Jy * (y * (2 * y - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2)) =
      J2SeriesInt * (2 * u2SeriesInt * ((6 + 16 * u2SeriesInt) * y + 1)) := by
  have hD := congrArg DSeries hsq
  rw [DSeries_zero, DSeries_sub, DSeries_sub, DSeries_pow y 2, DSeries_mul, DSeries_add,
    DSeries_mul, show (6 : PowerSeries ℤ) = PowerSeries.C 6 from (map_ofNat PowerSeries.C 6).symm,
    DSeries_C, zero_mul, zero_add, DSeries_mul, show (8 : PowerSeries ℤ) = PowerSeries.C 8 from
      (map_ofNat PowerSeries.C 8).symm, DSeries_C, zero_mul, zero_add, DSeries_pow u2SeriesInt 2]
    at hD
  simp only [Nat.cast_ofNat, PowerSeries.smul_eq_C_mul, map_ofNat] at hD
  rw [hDy, DSeries_u2SeriesInt] at hD; linear_combination hD
/-- Cleared differential branch identity (`i = 0`) in `ℤ⟦x⟧`. -/
theorem J0_mul_branch_eq :
    J0SeriesInt * (y0SeriesInt * (2 * y0SeriesInt - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2)) =
      J2SeriesInt * (2 * u2SeriesInt * ((6 + 16 * u2SeriesInt) * y0SeriesInt + 1)) :=
  J_branch_of_sq_eq y0SeriesInt_sq_eq DSeries_y0SeriesInt
/-- Cleared differential branch identity (`i = 1`) in `ℤ⟦x⟧`. -/
theorem J1_mul_branch_eq :
    J1SeriesInt * (y1SeriesInt * (2 * y1SeriesInt - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2)) =
      J2SeriesInt * (2 * u2SeriesInt * ((6 + 16 * u2SeriesInt) * y1SeriesInt + 1)) :=
  J_branch_of_sq_eq y1SeriesInt_sq_eq DSeries_y1SeriesInt
private lemma tSeriesInt_coeff_one : tSeriesInt.coeff 1 = 1 := by
  have ht := qExpansion_tFun_coeff_one; rw [qExpansion_tFun_eq_map, PowerSeries.coeff_map] at ht
  simpa using ht
private lemma y0SeriesInt_coeff_one_ne_zero : y0SeriesInt.coeff 1 ≠ 0 := by
  simp [y0SeriesInt_def, s0SeriesInt_def, PowerSeries.coeff_ofNat_mul, tSeriesInt_coeff_one]
private lemma y1SeriesInt_coeff_one_ne_zero : y1SeriesInt.coeff 1 ≠ 0 := by
  simp [y1SeriesInt_def, s1SeriesInt_def, PowerSeries.coeff_ofNat_mul, coeff_subst_neg_X,
    tSeriesInt_coeff_one]
private lemma J_branch_cancel {y y' Jy : PowerSeries ℤ} (hy1 : y.coeff 1 ≠ 0)
    (hmul : Jy * (y * (2 * y - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2)) =
      J2SeriesInt * (2 * u2SeriesInt * ((6 + 16 * u2SeriesInt) * y + 1)))
    (hprod : y * y' = -u2SeriesInt) :
    Jy * (2 * y - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2) =
      -2 * J2SeriesInt * y' * ((6 + 16 * u2SeriesInt) * y + 1) :=
  mul_left_cancel₀ (a := y) (fun h ↦ hy1 (by rw [h, map_zero])) <| by
    linear_combination hmul + (2 * J2SeriesInt * ((6 + 16 * u2SeriesInt) * y + 1)) * hprod
/-- Canceled differential branch identity (`i = 0`) in `ℤ⟦x⟧`. -/
theorem J0_branch_eq : J0SeriesInt * (2 * y0SeriesInt - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2) =
    -2 * J2SeriesInt * y1SeriesInt * ((6 + 16 * u2SeriesInt) * y0SeriesInt + 1) :=
  J_branch_cancel y0SeriesInt_coeff_one_ne_zero J0_mul_branch_eq y0SeriesInt_mul_y1SeriesInt
/-- Canceled differential branch identity (`i = 1`) in `ℤ⟦x⟧`. -/
theorem J1_branch_eq : J1SeriesInt * (2 * y1SeriesInt - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2) =
    -2 * J2SeriesInt * y0SeriesInt * ((6 + 16 * u2SeriesInt) * y1SeriesInt + 1) :=
  J_branch_cancel y1SeriesInt_coeff_one_ne_zero J1_mul_branch_eq
    (mul_comm y1SeriesInt _ ▸ y0SeriesInt_mul_y1SeriesInt)
private lemma J_cube_poly_alg {R : Type*} [CommRing R] (y₀ y₁ u : R)
    (hsum : y₀ + y₁ = 6 * u + 8 * u ^ 2) (hprod : y₀ * y₁ = -u) :
    (1 + u) ^ 2 * (2 * u * ((6 + 16 * u) * y₀ + 1)) ^ 3 =
      (y₀ * (2 * y₀ - 6 * u - 8 * u ^ 2)) ^ 3 * (1 - y₁) * (1 + 8 * y₀) := by
  have hy1 : y₁ = 6 * u + 8 * u ^ 2 - y₀ := by linear_combination hsum
  have hq : y₀ ^ 2 - (6 * u + 8 * u ^ 2) * y₀ - u = 0 := by linear_combination y₀ * hsum - hprod
  rw [hy1]; linear_combination
    (-64 * y₀ ^ 6 + (768 * u ^ 2 + 576 * u - 72) * y₀ ^ 5 +
      (-3072 * u ^ 4 - 4608 * u ^ 3 - 1376 * u ^ 2 + 200 * u - 8) * y₀ ^ 4 +
      (4096 * u ^ 6 + 9216 * u ^ 5 + 5504 * u ^ 4 - 128 * u ^ 3 - 568 * u ^ 2 - 48 * u) *
        y₀ ^ 3 +
      (-3584 * u ^ 6 - 9088 * u ^ 5 - 7712 * u ^ 4 - 2504 * u ^ 3 - 304 * u ^ 2 - 8 * u) *
        y₀ ^ 2 +
      (-320 * u ^ 5 - 736 * u ^ 4 - 512 * u ^ 3 - 96 * u ^ 2) * y₀ +
      (-8 * u ^ 4 - 16 * u ^ 3 - 8 * u ^ 2)) * hq
private lemma J_cube_branch_of_mul {y y' Jy : PowerSeries ℤ} (hy0 : y.coeff 0 = 0)
    (hy1 : y.coeff 1 ≠ 0) (hsum : y + y' = 6 * u2SeriesInt + 8 * u2SeriesInt ^ 2)
    (hprod : y * y' = -u2SeriesInt)
    (hmul : Jy * (y * (2 * y - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2)) =
      J2SeriesInt * (2 * u2SeriesInt * ((6 + 16 * u2SeriesInt) * y + 1))) :
    (1 + u2SeriesInt) ^ 2 * Jy ^ 3 = J2SeriesInt ^ 3 * (1 - y') * (1 + 8 * y) := by
  have hu20 : u2SeriesInt.coeff 0 = 0 := by simp [u2SeriesInt_def, PowerSeries.coeff_expand]
  have hu21 : u2SeriesInt.coeff 1 = 0 := by
    simp [u2SeriesInt_def, PowerSeries.coeff_expand_of_not_dvd]
  have hu2sq : (u2SeriesInt ^ 2).coeff 1 = 0 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ u2SeriesInt.coeff a * u2SeriesInt.coeff b)]
    simp [Finset.sum_range_succ, hu20]
  have hne : y * (2 * y - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2) ≠ 0 := fun h ↦ by
    have h2 := congrArg (PowerSeries.coeff 2) h
    have hc0 : (2 * y - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2).coeff 0 = 0 := by
      rw [map_sub, map_sub, PowerSeries.coeff_ofNat_mul,
        PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul, sq, PowerSeries.coeff_mul,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hy0, hu20]
      norm_num
    have hc1 : (2 * y - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2).coeff 1 = 2 * y.coeff 1 := by
      rw [map_sub, map_sub, PowerSeries.coeff_ofNat_mul,
        PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul, hu21, hu2sq]
      ring
    rw [PowerSeries.coeff_mul] at h2
    have h2' := (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ y.coeff a * (2 * y - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2).coeff b) 2).symm.trans
      h2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceSubDiff] at h2'
    rw [hy0, hc0, hc1] at h2'
    simp only [zero_mul, mul_zero, zero_add, add_zero, map_zero] at h2'
    exact hy1 ((mul_eq_zero.mp h2').resolve_right (mul_ne_zero two_ne_zero hy1))
  have h3 := congrArg (· ^ 3) hmul; rw [mul_pow, mul_pow] at h3
  apply mul_right_cancel₀ (pow_ne_zero 3 hne)
  linear_combination (norm := ring) congrArg ((1 + u2SeriesInt) ^ 2 * ·) h3 +
    J2SeriesInt ^ 3 * J_cube_poly_alg y y' u2SeriesInt hsum hprod
/-- Cleared cubed branch identity (`i = 0`) in `ℤ⟦x⟧`. -/
theorem J0_cube_branch_eq : (1 + u2SeriesInt) ^ 2 * J0SeriesInt ^ 3 =
    J2SeriesInt ^ 3 * (1 - y1SeriesInt) * (1 + 8 * y0SeriesInt) :=
  J_cube_branch_of_mul (by simp [y0SeriesInt_def, s0SeriesInt_def]) y0SeriesInt_coeff_one_ne_zero
    y0SeriesInt_add_y1SeriesInt y0SeriesInt_mul_y1SeriesInt J0_mul_branch_eq
/-- Cleared cubed branch identity (`i = 1`) in `ℤ⟦x⟧`. -/
theorem J1_cube_branch_eq : (1 + u2SeriesInt) ^ 2 * J1SeriesInt ^ 3 =
    J2SeriesInt ^ 3 * (1 - y0SeriesInt) * (1 + 8 * y1SeriesInt) :=
  J_cube_branch_of_mul (by simp [y1SeriesInt_def, s1SeriesInt_def, coeff_subst_neg_X])
    y1SeriesInt_coeff_one_ne_zero (add_comm y1SeriesInt _ ▸ y0SeriesInt_add_y1SeriesInt)
    (mul_comm y1SeriesInt _ ▸ y0SeriesInt_mul_y1SeriesInt) J1_mul_branch_eq
private lemma TcalSeriesInt_mul_one_add_u : TcalSeriesInt * (1 + uSeriesInt) = JSeriesInt ^ 3 := by
  rw [TcalSeriesInt_def, uSeriesInt_def]
  calc HSeriesInt ^ 4 * JSeriesInt * (1 + 64 * tSeriesInt)
      = (HSeriesInt ^ 4 * (1 + 64 * tSeriesInt)) * JSeriesInt := by ring
    _ = JSeriesInt ^ 3 := by rw [← JSeriesInt_sq]; ring
private lemma Tcal2_mul_one_add_u2 : Tcal2SeriesInt * (1 + u2SeriesInt) = J2SeriesInt ^ 3 := by
  simpa [Tcal2SeriesInt_def, u2SeriesInt_def, J2SeriesInt_def] using
    congrArg (PowerSeries.expand 2 two_ne_zero) TcalSeriesInt_mul_one_add_u
private lemma Tcal_branch_of_cube {y y' Jy Ty : PowerSeries ℤ} (hy0 : y.coeff 0 = 0)
    (hTy : Ty * (1 + 8 * y) = Jy ^ 3)
    (hcube : (1 + u2SeriesInt) ^ 2 * Jy ^ 3 = J2SeriesInt ^ 3 * (1 - y') * (1 + 8 * y)) :
    (1 + u2SeriesInt) * Ty = Tcal2SeriesInt * (1 - y') := by
  rw [← hTy, ← Tcal2_mul_one_add_u2] at hcube
  exact mul_right_cancel₀ (fun h ↦ by
    have hc := congrArg (PowerSeries.coeff 0) h
    simp [PowerSeries.coeff_mul, u2SeriesInt_def, PowerSeries.coeff_expand, hy0] at hc :
      (1 + u2SeriesInt) * (1 + 8 * y) ≠ 0) (by linear_combination hcube)
/-- Cleared `T`-branch identity (`i = 0`) in `ℤ⟦x⟧`. -/
theorem Tcal0_branch_eq :
    (1 + u2SeriesInt) * Tcal0SeriesInt = Tcal2SeriesInt * (1 - y1SeriesInt) :=
  Tcal_branch_of_cube (by simp [y0SeriesInt_def, s0SeriesInt_def]) (by
    rw [Tcal0SeriesInt_def, J0SeriesInt_def, y0SeriesInt_def, s0SeriesInt_def, ← mul_assoc,
      show (8 : PowerSeries ℤ) * 8 = 64 by norm_num, ← uSeriesInt_def]
    exact TcalSeriesInt_mul_one_add_u) J0_cube_branch_eq
/-- Cleared `T`-branch identity (`i = 1`) in `ℤ⟦x⟧`. -/
theorem Tcal1_branch_eq :
    (1 + u2SeriesInt) * Tcal1SeriesInt = Tcal2SeriesInt * (1 - y0SeriesInt) :=
  Tcal_branch_of_cube (by simp [y1SeriesInt_def, s1SeriesInt_def, coeff_subst_neg_X]) (by
    have hs := congrArg (PowerSeries.substAlgHom (hasSubst_neg_X (R := ℤ)))
      TcalSeriesInt_mul_one_add_u
    simp only [map_mul, map_add, map_one, map_pow, PowerSeries.coe_substAlgHom] at hs
    have hu : uSeriesInt.subst (-PowerSeries.X) = 8 * y1SeriesInt := by
      rw [y1SeriesInt_def, s1SeriesInt_def, uSeriesInt_def, show (64 : PowerSeries ℤ) =
          PowerSeries.C 64 from (map_ofNat PowerSeries.C 64).symm,
        PowerSeries.subst_mul hasSubst_neg_X, PowerSeries.subst_C]; simp only [map_ofNat]; ring
    rwa [hu] at hs) J1_cube_branch_eq

/-! #### Lifting Branch Identities to the Upper Half-Plane -/

private lemma hasQ2_data : HasQ2 uFun u2SeriesInt ∧ HasQ2 y0Fun y0SeriesInt ∧
    HasQ2 y1Fun y1SeriesInt ∧ HasQ2 J0Fun J0SeriesInt ∧ HasQ2 J1Fun J1SeriesInt ∧
    HasQ2 JFun J2SeriesInt ∧ HasQ2 Tcal0Fun Tcal0SeriesInt ∧ HasQ2 Tcal1Fun Tcal1SeriesInt ∧
    HasQ2 TcalFun Tcal2SeriesInt := by
  have hu_an : AnalyticAt ℂ (cuspFunction 1 uFun) 0 := by
    rw [show uFun = (64 : ℂ) • tFun from funext fun τ ↦ by simp [uFun_def],
      UpperHalfPlane.cuspFunction_smul analyticAt_cuspFunction_tFun.continuousAt]
    exact analyticAt_const.mul analyticAt_cuspFunction_tFun
  have hJ_eq : JFun = ⇑JMod := funext fun τ ↦ (JMod_apply τ).symm
  have hT_eq : TcalFun = ⇑TcalMod := funext fun τ ↦ (TcalMod_apply τ).symm
  have ht := tFun_hasQ2_branches
  have hJ := hasQ2_branches mdifferentiable_JFun periodic_JFun
    (hJ_eq ▸ ModularFormClass.analyticAt_cuspFunction_zero JMod one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2)) (hJ_eq ▸ qExpansion_JMod_eq_map)
  have hT := hasQ2_branches mdifferentiable_TcalFun periodic_TcalFun
    (hT_eq ▸ ModularFormClass.analyticAt_cuspFunction_zero TcalMod one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2)) (hT_eq ▸ qExpansion_TcalMod_eq_map)
  have hy0_eq : (fun τ ↦ ((8 : ℤ) : ℂ) * tFun (halfUpper τ)) = y0Fun :=
    funext fun τ ↦ by rw [y0Fun_apply, s0Fun_apply]; norm_num
  have hy1_eq : (fun τ ↦ ((8 : ℤ) : ℂ) * tFun (halfShiftUpper τ)) = y1Fun :=
    funext fun τ ↦ by rw [y1Fun_apply, s1Fun_apply]; norm_num
  have hy0S : ((8 : ℤ) : PowerSeries ℤ) * tSeriesInt = y0SeriesInt := by
    rw [y0SeriesInt_def, s0SeriesInt_def]; norm_num
  have hy1S : ((8 : ℤ) : PowerSeries ℤ) * tSeriesInt.subst (-PowerSeries.X) = y1SeriesInt := by
    rw [y1SeriesInt_def, s1SeriesInt_def]; norm_num
  exact ⟨(hasQ2_branches mdifferentiable_uFun periodic_uFun hu_an qExpansion_uFun_eq_map).2.2,
    hy0_eq ▸ hy0S ▸ hasQ2_intMul (c := 8) ht.1,
    hy1_eq ▸ hy1S ▸ hasQ2_intMul (c := 8) ht.2.1,
    hJ.1, hJ.2.1, hJ.2.2, hT.1, hT.2.1, hT.2.2⟩
private lemma lift_J_mul {yf Jf : ℍ → ℂ} {yS JS : PowerSeries ℤ}
    (hy : HasQ2 yf yS) (hJ : HasQ2 Jf JS) (hu : HasQ2 uFun u2SeriesInt)
    (hJ2 : HasQ2 JFun J2SeriesInt)
    (hS : JS * (yS * (2 * yS - 6 * u2SeriesInt - 8 * u2SeriesInt ^ 2)) =
      J2SeriesInt * (2 * u2SeriesInt * ((6 + 16 * u2SeriesInt) * yS + 1))) (τ : ℍ) :
    Jf τ * (yf τ * (2 * yf τ - 6 * uFun τ - 8 * uFun τ ^ 2)) =
      JFun τ * (2 * uFun τ * ((6 + 16 * uFun τ) * yf τ + 1)) := by
  simpa using eq_of_hasQ2 (hasQ2_mul hJ (hasQ2_mul hy (hasQ2_sub (hasQ2_sub
    (hasQ2_intMul (c := 2) hy) (hasQ2_intMul (c := 6) hu))
    (hasQ2_intMul (c := 8) (hasQ2_pow hu 2))))) (hasQ2_mul hJ2 (hasQ2_mul (hasQ2_intMul (c := 2) hu)
      (hasQ2_add (hasQ2_mul (hasQ2_add (hasQ2_const 6) (hasQ2_intMul (c := 16) hu)) hy)
        (hasQ2_const 1)))) hS τ
private lemma lift_J_cube {yf y'f Jf : ℍ → ℂ} {yS y'S JS : PowerSeries ℤ}
    (hy : HasQ2 yf yS) (hy' : HasQ2 y'f y'S) (hJ : HasQ2 Jf JS)
    (hu : HasQ2 uFun u2SeriesInt) (hJ2 : HasQ2 JFun J2SeriesInt)
    (hS : (1 + u2SeriesInt) ^ 2 * JS ^ 3 = J2SeriesInt ^ 3 * (1 - y'S) * (1 + 8 * yS)) (τ : ℍ) :
    (1 + uFun τ) ^ 2 * Jf τ ^ 3 = JFun τ ^ 3 * (1 - y'f τ) * (1 + 8 * yf τ) := by
  simpa using eq_of_hasQ2 (hasQ2_mul (hasQ2_pow (hasQ2_add (hasQ2_const 1) hu) 2)
    (hasQ2_pow hJ 3)) (hasQ2_mul (hasQ2_mul (hasQ2_pow hJ2 3) (hasQ2_sub (hasQ2_const 1) hy'))
      (hasQ2_add (hasQ2_const 1) (hasQ2_intMul (c := 8) hy))) hS τ
private lemma lift_Tcal_branch {y'f Tf : ℍ → ℂ} {y'S TS : PowerSeries ℤ}
    (hy' : HasQ2 y'f y'S) (hT : HasQ2 Tf TS) (hu : HasQ2 uFun u2SeriesInt)
    (hT2 : HasQ2 TcalFun Tcal2SeriesInt)
    (hS : (1 + u2SeriesInt) * TS = Tcal2SeriesInt * (1 - y'S)) (τ : ℍ) :
    (1 + uFun τ) * Tf τ = TcalFun τ * (1 - y'f τ) := by
  simpa using eq_of_hasQ2 (hasQ2_mul (hasQ2_add (hasQ2_const 1) hu) hT)
    (hasQ2_mul hT2 (hasQ2_sub (hasQ2_const 1) hy')) hS τ

/-- Cleared differential branch identity (`i = 0`) on `ℍ`. -/
theorem J0Fun_mul_branch_eq (τ : ℍ) :
    J0Fun τ * (y0Fun τ * (2 * y0Fun τ - 6 * uFun τ - 8 * uFun τ ^ 2)) =
      JFun τ * (2 * uFun τ * ((6 + 16 * uFun τ) * y0Fun τ + 1)) :=
  have ⟨hu, hy0, _, hJ0, _, hJ2, _⟩ := hasQ2_data
  lift_J_mul hy0 hJ0 hu hJ2 J0_mul_branch_eq τ
/-- Cleared differential branch identity (`i = 1`) on `ℍ`. -/
theorem J1Fun_mul_branch_eq (τ : ℍ) :
    J1Fun τ * (y1Fun τ * (2 * y1Fun τ - 6 * uFun τ - 8 * uFun τ ^ 2)) =
      JFun τ * (2 * uFun τ * ((6 + 16 * uFun τ) * y1Fun τ + 1)) :=
  have ⟨hu, _, hy1, _, hJ1, hJ2, _⟩ := hasQ2_data
  lift_J_mul hy1 hJ1 hu hJ2 J1_mul_branch_eq τ
/-- Guarded analytic `J`-branch ratio (`i = 0`) on `ℍ`. -/
theorem J0Fun_div_JFun {τ : ℍ} (hJ : JFun τ ≠ 0)
    (hden : 2 * y0Fun τ - 6 * uFun τ - 8 * uFun τ ^ 2 ≠ 0) :
    J0Fun τ / JFun τ = 2 * uFun τ * ((6 + 16 * uFun τ) * y0Fun τ + 1) /
      (y0Fun τ * (2 * y0Fun τ - 6 * uFun τ - 8 * uFun τ ^ 2)) := by
  rw [div_eq_div_iff hJ (mul_ne_zero (y0Fun_ne_zero τ) hden)]
  linear_combination J0Fun_mul_branch_eq τ
/-- Guarded analytic `J`-branch ratio (`i = 1`) on `ℍ`. -/
theorem J1Fun_div_JFun {τ : ℍ} (hJ : JFun τ ≠ 0)
    (hden : 2 * y1Fun τ - 6 * uFun τ - 8 * uFun τ ^ 2 ≠ 0) :
    J1Fun τ / JFun τ = 2 * uFun τ * ((6 + 16 * uFun τ) * y1Fun τ + 1) /
      (y1Fun τ * (2 * y1Fun τ - 6 * uFun τ - 8 * uFun τ ^ 2)) := by
  rw [div_eq_div_iff hJ (mul_ne_zero (y1Fun_ne_zero τ) hden)]
  linear_combination J1Fun_mul_branch_eq τ
/-- Cleared cubed branch identity (`i = 0`) on `ℍ`. -/
theorem J0Fun_cube_eq (τ : ℍ) :
    (1 + uFun τ) ^ 2 * J0Fun τ ^ 3 = JFun τ ^ 3 * (1 - y1Fun τ) * (1 + 8 * y0Fun τ) :=
  have ⟨hu, hy0, hy1, hJ0, _, hJ2, _⟩ := hasQ2_data
  lift_J_cube hy0 hy1 hJ0 hu hJ2 J0_cube_branch_eq τ
/-- Cleared cubed branch identity (`i = 1`) on `ℍ`. -/
theorem J1Fun_cube_eq (τ : ℍ) :
    (1 + uFun τ) ^ 2 * J1Fun τ ^ 3 = JFun τ ^ 3 * (1 - y0Fun τ) * (1 + 8 * y1Fun τ) :=
  have ⟨hu, hy0, hy1, _, hJ1, hJ2, _⟩ := hasQ2_data
  lift_J_cube hy1 hy0 hJ1 hu hJ2 J1_cube_branch_eq τ
/-- Guarded analytic cubed `J`-branch ratio (`i = 0`) on `ℍ`. -/
theorem J0Fun_div_JFun_cube {τ : ℍ} (hJ : JFun τ ≠ 0) (hu : 1 + uFun τ ≠ 0) :
    (J0Fun τ / JFun τ) ^ 3 = (1 - y1Fun τ) * (1 + 8 * y0Fun τ) / (1 + uFun τ) ^ 2 := by
  rw [div_pow, div_eq_div_iff (pow_ne_zero 3 hJ) (pow_ne_zero 2 hu)]
  linear_combination J0Fun_cube_eq τ
/-- Guarded analytic cubed `J`-branch ratio (`i = 1`) on `ℍ`. -/
theorem J1Fun_div_JFun_cube {τ : ℍ} (hJ : JFun τ ≠ 0) (hu : 1 + uFun τ ≠ 0) :
    (J1Fun τ / JFun τ) ^ 3 = (1 - y0Fun τ) * (1 + 8 * y1Fun τ) / (1 + uFun τ) ^ 2 := by
  rw [div_pow, div_eq_div_iff (pow_ne_zero 3 hJ) (pow_ne_zero 2 hu)]
  linear_combination J1Fun_cube_eq τ
/-- Cleared `T`-branch identity (`i = 0`) on `ℍ`. -/
theorem Tcal0Fun_branch_eq (τ : ℍ) : (1 + uFun τ) * Tcal0Fun τ = TcalFun τ * (1 - y1Fun τ) :=
  have ⟨hu, _, hy1, _, _, _, hT0, _, hT2⟩ := hasQ2_data
  lift_Tcal_branch hy1 hT0 hu hT2 Tcal0_branch_eq τ
/-- Cleared `T`-branch identity (`i = 1`) on `ℍ`. -/
theorem Tcal1Fun_branch_eq (τ : ℍ) : (1 + uFun τ) * Tcal1Fun τ = TcalFun τ * (1 - y0Fun τ) :=
  have ⟨hu, hy0, _, _, _, _, _, hT1, hT2⟩ := hasQ2_data
  lift_Tcal_branch hy0 hT1 hu hT2 Tcal1_branch_eq τ
/-- Guarded analytic `T`-branch ratio (`i = 0`) on `ℍ`. -/
theorem Tcal0Fun_div_TcalFun {τ : ℍ} (hT : TcalFun τ ≠ 0) (hu : 1 + uFun τ ≠ 0) :
    Tcal0Fun τ / TcalFun τ = (1 - y1Fun τ) / (1 + uFun τ) := by
  rw [div_eq_div_iff hT hu]; linear_combination Tcal0Fun_branch_eq τ
/-- Guarded analytic `T`-branch ratio (`i = 1`) on `ℍ`. -/
theorem Tcal1Fun_div_TcalFun {τ : ℍ} (hT : TcalFun τ ≠ 0) (hu : 1 + uFun τ ≠ 0) :
    Tcal1Fun τ / TcalFun τ = (1 - y0Fun τ) / (1 + uFun τ) := by
  rw [div_eq_div_iff hT hu]; linear_combination Tcal1Fun_branch_eq τ

end

end Papers.arxiv_2607_19427
