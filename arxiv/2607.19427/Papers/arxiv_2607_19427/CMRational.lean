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

public import Papers.arxiv_2607_19427.CMLipschitz
public import Papers.arxiv_2607_19427.Dictionary

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Modular, Fricke, and Local Residue Reduction of Canonical Level-Two CM Forms

Formalization of the CM-point evaluations (`u(α₈) = 1`, `J(α₄) = 0`, `u(α₄) = -1`), cleared
holomorphic modular forms `M8Mod : ModularForm Γ₀2 18` and `M4Mod : ModularForm Γ₀2 14`,
unitriangular Sturm-bound rational decompositions, and local triple-pole residue equation
`2 a + b = -32` for `arXiv:2607.19427v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.19427».uFun_smul_Gamma0_two`, `uFun_alpha8`, `JFun_alpha4`, `uFun_alpha4`:
  `Γ₀(2)`-invariance of `u` and CM-point evaluations at `α₈ = i / √2` and `α₄ = (-1 + i) / 2`.
* `Papers.«arxiv-2607.19427».M8Mod`, `Papers.«arxiv-2607.19427».M4Mod`: holomorphic
  cleared-denominator modular forms `(H⁴(1 - u))³ F_{-8, 0}` and `J⁴ F_{-4, 2}` on `Γ₀(2)`.
* `Papers.«arxiv-2607.19427».F8Form_eq_rational_shape`,
  `Papers.«arxiv-2607.19427».F4Form_eq_rational_shape`: rational-shape identities away from poles.
* `Papers.«arxiv-2607.19427».F8Form_eq_neg_sixtyFour_C6aFun_of_first_coeff`,
  `Papers.«arxiv-2607.19427».F4Form_eq_F4Coeff_one_mul_C6bFun`: conditional identification of
  `F_{-8, 0}` with `-64 C₆ₐ` and exact identification `F_{-4, 2} = c_{F_{-4, 2}}(1) C₆_b`.

## Source correspondence

* Section 5, Theorem 5.3 (`\label{thm:CM-identification}`, `\label{eq:R-functional}`,
  `\label{eq:R8-shape}`, `\label{eq:R4-shape}`, `\label{eq:F8-local}`, `\label{eq:R8-local}`):
  `fricke_div_TcalFun`, `M8Mod`, `M4Mod`, `F8Form_eq_rational_shape`, `F4Form_eq_rational_shape`,
  `M8Mod_alpha8`, `M8Mod_local_residue_eq`, `F8Form_eq_neg_sixtyFour_C6aFun_of_first_coeff`,
  `F8Coeff_eq_neg_sixtyFour_c6aCoeff_of_first_coeff`, `F4Form_eq_F4Coeff_one_mul_C6bFun`,
  `F4Coeff_eq_F4Coeff_one_mul_c6bCoeff`.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Function Matrix.SpecialLinearGroup ModularForm Topology
open UpperHalfPlane hiding I
open scoped CongruenceSubgroup Manifold MatrixGroups ModularForm Real

public section

/-! ### 1. CM Point Evaluations and Pole-Locus Characterizations -/

/-- The Hauptmodul `t` is `Γ₀(2)`-invariant on `ℍ`. -/
theorem tFun_smul_Gamma0_two {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 2) (τ : ℍ) :
    tFun (γ • τ) = tFun τ := by
  have hg : mapGL ℝ γ ∈ Γ₀2 := Subgroup.mem_map_of_mem _ hγ
  have h1 := SlashInvariantFormClass.slash_action_eq H4Mod (mapGL ℝ γ) hg
  have h2 := SlashInvariantFormClass.slash_action_eq H4tMod (mapGL ℝ γ) hg
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← SL_slash] at h1 h2
  have h1τ := congrFun h1 τ
  have h2τ := congrFun h2 τ
  rw [SL_slash_apply, H4Mod_apply, H4Mod_apply] at h1τ
  rw [SL_slash_apply, H4tMod_apply, H4tMod_apply] at h2τ
  have hH0 : HFun τ ^ 4 ≠ 0 := pow_ne_zero 4 (HFun_ne_zero τ)
  have hprod : HFun (γ • τ) ^ 4 * denom γ τ ^ (-4 : ℤ) * tFun (γ • τ) = HFun τ ^ 4 * tFun τ := by
    linear_combination h2τ
  rw [h1τ] at hprod
  exact mul_left_cancel₀ hH0 hprod

/-- The rescaled Hauptmodul `u = 64 t` is `Γ₀(2)`-invariant on `ℍ`. -/
theorem uFun_smul_Gamma0_two {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 2) (τ : ℍ) :
    uFun (γ • τ) = uFun τ := by
  simp only [uFun_def, tFun_smul_Gamma0_two hγ τ]

private lemma re_tFun_alpha8_pos : 0 < (tFun alpha8).re := by
  let r : ℝ := Real.exp (-2 * Real.pi / Real.sqrt 2)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hs2)
  have hr_norm : ‖r‖ < 1 := by simpa [r, Real.norm_of_nonneg hr_pos.le] using hr_lt
  have hq : Periodic.qParam 1 (alpha8 : ℂ) = (r : ℂ) := by
    rw [Periodic.qParam, Complex.ofReal_one, div_one, coe_alpha8]
    have hs2c : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2.ne'
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I / (Real.sqrt 2 : ℝ)) =
        ((-2 * Real.pi / Real.sqrt 2 : ℝ) : ℂ) := by
      push_cast
      field_simp [hs2c]
      rw [Complex.I_sq]
    rw [hexp, Complex.ofReal_exp]
  have hprod : Multipliable (fun n : ℕ ↦ (1 : ℝ) + r ^ (n + 1)) :=
    TauCeti.multipliable_one_add_pow hr_norm
  have hle : (1 : ℝ) ≤ ∏' n : ℕ, ((1 : ℝ) + r ^ (n + 1)) := by
    simpa using hprod.prod_le_tprod_of_nonneg (s := ∅) (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun n _ ↦ by linarith [pow_nonneg hr_pos.le (n + 1)])
  have htprod : ∏' n : ℕ, (1 + (r : ℂ) ^ (n + 1)) =
      ((∏' n : ℕ, ((1 : ℝ) + r ^ (n + 1)) : ℝ) : ℂ) :=
    ((hprod.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun fun n ↦ by
      simp).tprod_eq
  rw [tFun_eq_qParam_mul_tprod, hq, htprod, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_pos hr_pos (pow_pos (by linarith) 24)

/-- Evaluation `u(α₈) = 1` at `α₈ = i / √2`. -/
theorem uFun_alpha8 : uFun alpha8 = 1 := by
  have hu_inv : uFun alpha8 = (uFun alpha8)⁻¹ := by
    simpa [frickeGL_two_smul_alpha8] using uFun_fricke alpha8
  have hu0 : uFun alpha8 ≠ 0 := by
    rw [uFun_def]
    exact mul_ne_zero (by norm_num) (tFun_ne_zero alpha8)
  have hsq : uFun alpha8 ^ 2 = 1 := by
    calc uFun alpha8 ^ 2 = uFun alpha8 * uFun alpha8 := sq _
      _ = uFun alpha8 * (uFun alpha8)⁻¹ := by rw [← hu_inv]
      _ = 1 := mul_inv_cancel₀ hu0
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact h
  · exfalso
    have hre : 0 < (uFun alpha8).re := by
      rw [uFun_def, show (64 : ℂ) = ((64 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      exact mul_pos (by norm_num) re_tFun_alpha8_pos
    rw [h] at hre
    norm_num at hre

/-- Pole-locus characterization for `F_{-8, 0}`: if `u(τ) ≠ 1`, then `τ` lies outside the
`Γ₀(2)`-orbit of `α₈`. -/
theorem uFun_ne_one_notMem_orbit {τ : ℍ} (hτ : uFun τ ≠ 1) :
    τ ∉ {γ • alpha8 | γ ∈ CongruenceSubgroup.Gamma0 2} := by
  rintro ⟨γ, hγ, rfl⟩
  apply hτ
  rw [uFun_smul_Gamma0_two hγ, uFun_alpha8]

theorem quadEvalComplex_ne_zero_of_uFun_ne_one {τ : ℍ} (hτ : uFun τ ≠ 1)
    {Q : TauCeti.BinaryQuadraticForm ℤ} (hQ : Q ∈ QcalLevel2 (-8) 0) :
    quadEvalComplex Q (τ : ℂ) ≠ 0 := by
  intro h0
  exact uFun_ne_one_notMem_orbit hτ
    ((exists_mem_QcalLevel2_neg_eight_zero_eval_eq_zero_iff τ).mp ⟨Q, hQ, h0⟩)

theorem JFun_alpha8_sq : JFun alpha8 ^ 2 = 2 * HFun alpha8 ^ 4 := by
  have h := JFun_sq alpha8
  rw [← uFun_def, uFun_alpha8] at h
  linear_combination h

theorem JFun_alpha8_ne_zero : JFun alpha8 ≠ 0 := by
  intro h0
  have h := JFun_alpha8_sq
  rw [h0, zero_pow (by decide)] at h
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 4 (HFun_ne_zero alpha8))) h.symm

theorem TcalFun_alpha8_eq : TcalFun alpha8 = JFun alpha8 ^ 3 / 2 := by
  have h := JFun_alpha8_sq
  rw [TcalFun_def]
  calc HFun alpha8 ^ 4 * JFun alpha8
      = (2 * HFun alpha8 ^ 4) * JFun alpha8 / 2 := by ring
    _ = JFun alpha8 ^ 3 / 2 := by rw [← h]; ring

/-- The order-two elliptic generator `!![-1, -1; 2, 1] ∈ Γ₀(2)` stabilizing `α₄ = (-1 + i) / 2`. -/
@[expose] def matEll4 : SL(2, ℤ) :=
  ⟨Matrix.of ![![-1, -1], ![2, 1]], by norm_num [Matrix.det_fin_two]⟩

theorem coe_matEll4 : (matEll4 : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -1; 2, 1] := rfl

theorem matEll4_mem_Gamma0_two : matEll4 ∈ CongruenceSubgroup.Gamma0 2 := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  simp [matEll4]

theorem matEll4_smul_alpha4 : matEll4 • alpha4 = alpha4 := by
  apply UpperHalfPlane.ext
  rw [specialLinearGroup_apply]
  have hnum : ((matEll4 0 0 : ℂ) * (alpha4 : ℂ) + (matEll4 0 1 : ℂ)) =
      (-1 - Complex.I) / 2 := by
    simp [coe_matEll4, coe_alpha4]; ring
  have hden : ((matEll4 1 0 : ℂ) * (alpha4 : ℂ) + (matEll4 1 1 : ℂ)) = Complex.I := by
    simp [coe_matEll4, coe_alpha4]; ring
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at hnum hden ⊢
  rw [hnum, hden, coe_alpha4]
  field_simp [Complex.I_ne_zero]
  ring_nf; rw [Complex.I_sq]; ring

theorem denom_matEll4_alpha4 : denom matEll4 alpha4 = Complex.I := by
  simp [denom, coe_matEll4, coe_alpha4]; ring

/-- Evaluation `J(α₄) = 0` at the order-two elliptic point `α₄ = (-1 + i) / 2`. -/
theorem JFun_alpha4 : JFun alpha4 = 0 := by
  have hg : mapGL ℝ matEll4 ∈ Γ₀2 := Subgroup.mem_map_of_mem _ matEll4_mem_Gamma0_two
  have h := SlashInvariantFormClass.slash_action_eq JMod (mapGL ℝ matEll4) hg
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← SL_slash] at h
  have hτ := congrFun h alpha4
  rw [SL_slash_apply, matEll4_smul_alpha4, denom_matEll4_alpha4, JMod_apply,
    show Complex.I ^ (-2 : ℤ) = -1 by rw [zpow_neg, zpow_ofNat, Complex.I_sq]; norm_num] at hτ
  linear_combination -hτ / 2

/-- Evaluation `u(α₄) = -1` at `α₄ = (-1 + i) / 2`. -/
theorem uFun_alpha4 : uFun alpha4 = -1 := by
  have h := JFun_sq alpha4
  rw [JFun_alpha4, zero_pow (by decide), ← uFun_def] at h
  have h1 : 1 + uFun alpha4 = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 (HFun_ne_zero alpha4))
  linear_combination h1

/-- Pole-locus characterization for `F_{-4, 2}`: if `u(τ) ≠ -1`, then `τ` lies outside the
`Γ₀(2)`-orbit of `α₄`. -/
theorem uFun_ne_neg_one_notMem_orbit {τ : ℍ} (hτ : uFun τ ≠ -1) :
    τ ∉ {γ • alpha4 | γ ∈ CongruenceSubgroup.Gamma0 2} := by
  rintro ⟨γ, hγ, rfl⟩
  apply hτ
  rw [uFun_smul_Gamma0_two hγ, uFun_alpha4]

theorem quadEvalComplex_ne_zero_of_uFun_ne_neg_one {τ : ℍ} (hτ : uFun τ ≠ -1)
    {Q : TauCeti.BinaryQuadraticForm ℤ} (hQ : Q ∈ QcalLevel2 (-4) 2) :
    quadEvalComplex Q (τ : ℂ) ≠ 0 := by
  intro h0
  exact uFun_ne_neg_one_notMem_orbit hτ
    ((exists_mem_QcalLevel2_neg_four_two_eval_eq_zero_iff τ).mp ⟨Q, hQ, h0⟩)

/-- Vanishing `F_{-8, 0}(α₄) = 0` at the elliptic point `α₄`. -/
theorem F8Form_alpha4 : F8Form alpha4 = 0 := by
  have hg : mapGL ℝ matEll4 ∈ Γ₀2 := Subgroup.mem_map_of_mem _ matEll4_mem_Gamma0_two
  have h := slash_F8Form hg
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← SL_slash] at h
  have hτ := congrFun h alpha4
  rw [SL_slash_apply, matEll4_smul_alpha4, denom_matEll4_alpha4,
    show Complex.I ^ (-6 : ℤ) = -1 by
      rw [zpow_neg, show (6 : ℤ) = (2 : ℤ) * 3 by decide, zpow_mul, zpow_ofNat, zpow_ofNat,
        Complex.I_sq]
      norm_num] at hτ
  linear_combination -hτ / 2

theorem TcalFun_alpha4 : TcalFun alpha4 = 0 := by
  simp [TcalFun_def, JFun_alpha4]

/-! ### 2. Weight-Four Building Blocks and Holomorphic Cleared-Denominator Forms -/

/-- Weight-four `Γ₀(2)` modular form `H⁴ (1 - u) = H⁴ - 64 H⁴ t`. -/
noncomputable def H4SubUMod : ModularForm Γ₀2 4 := H4Mod - (64 : ℂ) • H4tMod
/-- Weight-four `Γ₀(2)` modular form `H⁴ (1 + u) = H⁴ + 64 H⁴ t = J²`. -/
noncomputable def H4AddUMod : ModularForm Γ₀2 4 := H4Mod + (64 : ℂ) • H4tMod

@[simp] theorem H4SubUMod_apply (τ : ℍ) : H4SubUMod τ = HFun τ ^ 4 * (1 - uFun τ) := by
  simp only [H4SubUMod, sub_apply, smul_apply, smul_eq_mul, H4Mod_apply, H4tMod_apply, uFun_def]
  ring

@[simp] theorem H4AddUMod_apply (τ : ℍ) : H4AddUMod τ = HFun τ ^ 4 * (1 + uFun τ) := by
  simp only [H4AddUMod, add_apply, smul_apply, smul_eq_mul, H4Mod_apply, H4tMod_apply, uFun_def]
  ring

theorem H4AddUMod_apply_eq_JFun_sq (τ : ℍ) : H4AddUMod τ = JFun τ ^ 2 := by
  rw [H4AddUMod_apply, uFun_def, JFun_sq]

private lemma frickeSlash_mul (k₁ k₂ : ℤ) (f g : ℍ → ℂ) (τ : ℍ) :
    frickeSlash (k₁ + k₂) (fun z ↦ f z * g z) τ = frickeSlash k₁ f τ * frickeSlash k₂ g τ := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  have h2τ : 2 * (τ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero τ.ne_zero
  simp only [frickeSlash_def, zpow_add₀ hs2, neg_add, zpow_add₀ h2τ]
  ring

private lemma frickeSlash_add (k : ℤ) (f g : ℍ → ℂ) :
    frickeSlash k (fun z ↦ f z + g z) = frickeSlash k f + frickeSlash k g := by
  ext τ; simp only [frickeSlash_def, Pi.add_apply]; ring

private lemma frickeSlash_sub (k : ℤ) (f g : ℍ → ℂ) :
    frickeSlash k (fun z ↦ f z - g z) = frickeSlash k f - frickeSlash k g := by
  ext τ; simp only [frickeSlash_def, Pi.sub_apply]; ring

private lemma frickeSlash_smul (k : ℤ) (c : ℂ) (f : ℍ → ℂ) :
    frickeSlash k (fun z ↦ c * f z) = fun τ ↦ c * frickeSlash k f τ := by
  ext τ; simp only [frickeSlash_def]; ring

private lemma frickeSlash_pow (k : ℤ) (n : ℕ) (f : ℍ → ℂ) (τ : ℍ) :
    frickeSlash (n * k) (fun z ↦ f z ^ n) τ = (frickeSlash k f τ) ^ n := by
  induction n with
  | zero => simp [frickeSlash_def]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (n * k : ℤ) k]
    simp only [pow_succ', frickeSlash_mul, ih]

theorem frickeSlash_four_H4Mod : frickeSlash 4 ⇑H4Mod = (64 : ℂ) • ⇑H4tMod := by
  ext τ
  rw [show (⇑H4Mod : ℍ → ℂ) = fun z ↦ HFun z ^ 4 from funext H4Mod_apply,
    frickeSlash_four_H4Fun, Pi.smul_apply, smul_eq_mul, H4tMod_apply, uFun_def]
  ring

theorem frickeSlash_four_H4tMod : frickeSlash 4 ⇑H4tMod = (64 : ℂ)⁻¹ • ⇑H4Mod := by
  ext τ
  have h : (⇑H4tMod : ℍ → ℂ) = fun z ↦ HFun z ^ 4 * tFun z := funext H4tMod_apply
  rw [h]
  change frickeSlash (4 + 0) (fun z ↦ HFun z ^ 4 * tFun z) τ = (64 : ℂ)⁻¹ * H4Mod τ
  rw [frickeSlash_mul, frickeSlash_four_H4Fun, frickeSlash_zero_tFun, uFun_def, H4Mod_apply]
  have ht0 : tFun τ ≠ 0 := tFun_ne_zero τ
  rw [show (2 : ℂ) ^ (-12 : ℤ) = (4096 : ℂ)⁻¹ by norm_num [zpow_neg]]
  field_simp [ht0]
  ring

theorem frickeSlash_four_H4SubUMod : frickeSlash 4 ⇑H4SubUMod = -⇑H4SubUMod := by
  ext τ
  have h : (⇑H4SubUMod : ℍ → ℂ) = fun z ↦ H4Mod z - 64 * H4tMod z := by
    ext z; simp [H4SubUMod]
  rw [h, frickeSlash_sub, frickeSlash_smul, Pi.sub_apply, congrFun frickeSlash_four_H4Mod τ,
    congrFun frickeSlash_four_H4tMod τ]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, H4Mod_apply, H4tMod_apply]
  ring

theorem frickeSlash_four_H4AddUMod : frickeSlash 4 ⇑H4AddUMod = ⇑H4AddUMod := by
  ext τ
  have h : (⇑H4AddUMod : ℍ → ℂ) = fun z ↦ H4Mod z + 64 * H4tMod z := by
    ext z; simp [H4AddUMod]
  rw [h, frickeSlash_add, frickeSlash_smul, Pi.add_apply, congrFun frickeSlash_four_H4Mod τ,
    congrFun frickeSlash_four_H4tMod τ]
  simp only [Pi.smul_apply, smul_eq_mul, H4Mod_apply, H4tMod_apply]
  ring

private lemma slash_S_eq_frickeSlash {k : ℤ} (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] ModularGroup.S) τ =
      ((Real.sqrt 2 : ℝ) : ℂ) ^ (-k) * frickeSlash k f ((TauCeti.scaleGL 2)⁻¹ • τ) := by
  let τ' : ℍ := (TauCeti.scaleGL 2)⁻¹ • τ
  have hτ' : 2 * (τ' : ℂ) = (τ : ℂ) := by
    dsimp [τ']; rw [TauCeti.coe_inv_scaleGL_smul]; norm_num; ring
  have hW : TauCeti.frickeGL ℝ 2 • τ' = ModularGroup.S • τ := by
    apply UpperHalfPlane.ext
    rw [coe_frickeGL_two_smul, hτ', modular_S_smul]
    simp [neg_div, one_div]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  have h1 : ((Real.sqrt 2 : ℝ) : ℂ) ^ (-k) * ((Real.sqrt 2 : ℝ) : ℂ) ^ k = 1 := by
    rw [← zpow_add₀ hs2, neg_add_cancel, zpow_zero]
  rw [SL_slash_apply, ModularGroup.denom_S, frickeSlash_def, hτ', hW]
  linear_combination -f (ModularGroup.S • τ) * (τ : ℂ) ^ (-k) * h1

private lemma tendsto_zero_mul_of_bdd {f g : ℍ → ℂ} (hf : IsBoundedAtImInfty f)
    (hg : Tendsto g atImInfty (𝓝 0)) : Tendsto (fun τ ↦ f τ * g τ) atImInfty (𝓝 0) := by
  obtain ⟨M, A, hMA⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hf
  have hM0 : 0 ≤ max M 1 := le_max_of_le_right zero_le_one
  rw [Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  filter_upwards [(UpperHalfPlane.atImInfty_mem {τ : ℍ | A ≤ τ.im}).mpr ⟨A, fun _ h ↦ h⟩,
    hg (ε / (max M 1)) (div_pos hε (by positivity))] with τ hτA hτg
  rw [dist_zero_right] at hτg ⊢
  calc ‖f τ * g τ‖ = ‖f τ‖ * ‖g τ‖ := norm_mul _ _
    _ ≤ max M 1 * ‖g τ‖ := by gcongr; exact (hMA τ hτA).trans (le_max_left _ _)
    _ < max M 1 * (ε / max M 1) := mul_lt_mul_of_pos_left hτg (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

private lemma isBoundedAtImInfty_S_of_fricke_tendsto_zero {k : ℤ} {f : ℍ → ℂ} {c : ℂ}
    (hfr : frickeSlash k f = fun τ ↦ c * f τ) (hinf : Tendsto f atImInfty (𝓝 0)) :
    IsBoundedAtImInfty (f ∣[k] ModularGroup.S) := by
  have hhalf : Tendsto (fun τ : ℍ ↦ (TauCeti.scaleGL 2)⁻¹ • τ) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    refine Filter.tendsto_atTop.mpr fun A ↦ ?_
    filter_upwards [(UpperHalfPlane.atImInfty_mem {τ : ℍ | 2 * A ≤ τ.im}).mpr
      ⟨2 * A, fun _ h ↦ h⟩] with τ hτ
    have hτ' : 2 * A ≤ (τ : ℂ).im := hτ
    change A ≤ (((TauCeti.scaleGL 2)⁻¹ • τ : ℍ) : ℂ).im
    rw [TauCeti.coe_inv_scaleGL_smul]
    simp only [Nat.cast_ofNat, Complex.div_ofNat_im]
    linarith
  have hS : Tendsto (f ∣[k] ModularGroup.S) atImInfty (𝓝 0) := by
    have ht : Tendsto (fun τ ↦ (((Real.sqrt 2 : ℝ) : ℂ) ^ (-k) * c) *
        f ((TauCeti.scaleGL 2)⁻¹ • τ)) atImInfty (𝓝 0) := by
      simpa using (hinf.comp hhalf).const_mul (((Real.sqrt 2 : ℝ) : ℂ) ^ (-k) * c)
    refine ht.congr fun τ ↦ ?_
    rw [slash_S_eq_frickeSlash, hfr]; ring
  exact hS.isBigO_one ℝ

private lemma eventually_ne_zero_nhdsNE_of_analytic {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet) {w₀ : ℍ}
    (hw₀ : φ (w₀ : ℂ) ≠ 0) (z₀ : ℂ) (hz₀ : 0 < z₀.im) : ∀ᶠ z in 𝓝[≠] z₀, φ z ≠ 0 := by
  have hU_open : IsOpen UpperHalfPlane.upperHalfPlaneSet := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hU_conv : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := by
    intro x hx y hy a b ha0 hb0 hab
    change 0 < x.im at hx; change 0 < y.im at hy
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha0 with rfl | ha
    · have hb : b = 1 := by linarith
      subst hb; simpa using hy
    · have : 0 < a * x.im := mul_pos ha hx
      have : 0 ≤ b * y.im := mul_nonneg hb0 hy.le
      linarith
  have hU_an : AnalyticOnNhd ℂ φ UpperHalfPlane.upperHalfPlaneSet := hφ.analyticOnNhd hU_open
  rcases (hU_an z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, φ z = 0 :=
      (hzero.filter_mono nhdsWithin_le_nhds).frequently
    have hEq := hU_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conv.isPreconnected
      hz₀ hfreq
    exact hw₀ (hEq w₀.im_pos)
  · exact hne

private lemma tendsto_sl2_mobius_nhdsNE (δ : SL(2, ℤ)) (τ : ℍ) :
    Tendsto (fun z : ℂ ↦ ((δ • ofComplex z : ℍ) : ℂ))
      (𝓝[≠] (τ : ℂ)) (𝓝[≠] ((δ • τ : ℍ) : ℂ)) := by
  let mob : ℂ → ℂ := fun z ↦
    ((δ 0 0 : ℂ) * z + (δ 0 1 : ℂ)) / ((δ 1 0 : ℂ) * z + (δ 1 1 : ℂ))
  have hden : (δ 1 0 : ℂ) * (τ : ℂ) + (δ 1 1 : ℂ) ≠ 0 := by
    simpa [denom] using denom_ne_zero δ τ
  have hcont : ContinuousAt mob (τ : ℂ) :=
    ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hden
  have hval : mob (τ : ℂ) = ((δ • τ : ℍ) : ℂ) := by
    rw [specialLinearGroup_apply]
    simp [mob, algebraMap_int_eq, eq_intCast]
  have hev : (fun z : ℂ ↦ ((δ • ofComplex z : ℍ) : ℂ)) =ᶠ[𝓝 (τ : ℂ)] mob := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have hof : ofComplex z = ⟨z, hz⟩ := ofComplex_apply_of_im_pos hz
    rw [hof, specialLinearGroup_apply]
    simp [mob, algebraMap_int_eq, eq_intCast]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
    simpa [hval] using (hcont.tendsto.congr' hev.symm).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)]
    with z hz hzim
  intro heq
  have hinj := UpperHalfPlane.coe_injective heq
  have hsmul : ofComplex z = τ := (MulAction.injective δ) hinj
  apply Set.mem_compl_singleton_iff.mp hz
  simpa [ofComplex_apply_of_im_pos hzim] using congrArg UpperHalfPlane.coe hsmul

private lemma tendsto_fricke_mobius_nhdsNE (τ : ℍ) :
    Tendsto (fun z : ℂ ↦ ((TauCeti.frickeGL ℝ 2 • ofComplex z : ℍ) : ℂ))
      (𝓝[≠] (τ : ℂ)) (𝓝[≠] ((TauCeti.frickeGL ℝ 2 • τ : ℍ) : ℂ)) := by
  let mob : ℂ → ℂ := fun z ↦ -1 / (2 * z)
  have hcont : ContinuousAt mob (τ : ℂ) :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero two_ne_zero τ.ne_zero)
  have hval : mob (τ : ℂ) = ((TauCeti.frickeGL ℝ 2 • τ : ℍ) : ℂ) := by
    rw [coe_frickeGL_two_smul]
  have hev :
      (fun z : ℂ ↦ ((TauCeti.frickeGL ℝ 2 • ofComplex z : ℍ) : ℂ)) =ᶠ[𝓝 (τ : ℂ)] mob := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    rw [coe_frickeGL_two_smul, ofComplex_apply_of_im_pos hz]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
    simpa [hval] using (hcont.tendsto.congr' hev.symm).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)]
    with z hz hzim
  intro heq
  have hsmul := (MulAction.injective (TauCeti.frickeGL ℝ 2)) (UpperHalfPlane.coe_injective heq)
  apply Set.mem_compl_singleton_iff.mp hz
  simpa [ofComplex_apply_of_im_pos hzim] using congrArg UpperHalfPlane.coe hsmul

private lemma not_mem_orbit_alpha8_of_one_lt_im {τ : ℍ} (hτ : 1 < τ.im) :
    τ ∉ {γ • alpha8 | γ ∈ CongruenceSubgroup.Gamma0 2} := by
  intro hmem
  obtain ⟨Q, hQ, h0⟩ := (exists_mem_QcalLevel2_neg_eight_zero_eval_eq_zero_iff τ).mpr hmem
  obtain ⟨ha_pos, hdisc_eq, ha_dvd, _⟩ := mem_QcalLevel2.mp hQ
  have ha2 : (2 : ℝ) ≤ Q.a := by
    obtain ⟨k, hk⟩ := ha_dvd
    have hk1 : 1 ≤ k := by omega
    exact_mod_cast (by omega : 2 ≤ Q.a)
  have hdisc : (Q.b : ℝ) ^ 2 - 4 * (Q.a : ℝ) * (Q.c : ℝ) = -8 := by
    exact_mod_cast (by simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim] using hdisc_eq)
  have hsq : (2 * (Q.a : ℂ) * (τ : ℂ) + (Q.b : ℂ)) ^ 2 = (-8 : ℂ) := by
    rw [quadEvalComplex_def] at h0
    have hd : (Q.b : ℂ) ^ 2 - 4 * (Q.a : ℂ) * (Q.c : ℂ) = (-8 : ℂ) := by exact_mod_cast hdisc
    linear_combination 4 * (Q.a : ℂ) * h0 + hd
  let x : ℝ := 2 * (Q.a : ℝ) * τ.re + (Q.b : ℝ)
  let y : ℝ := 2 * (Q.a : ℝ) * τ.im
  have hxy : 2 * (Q.a : ℂ) * (τ : ℂ) + (Q.b : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by
    have hτc : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hτc]
    dsimp only [x, y]
    push_cast
    ring
  rw [hxy, show (-8 : ℂ) = ((-8 : ℝ) : ℂ) by norm_num] at hsq
  have h1 := congrArg Complex.re hsq
  have h2 := congrArg Complex.im hsq
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
  have hre : x ^ 2 - y ^ 2 = -8 := by linarith
  have him : 2 * x * y = 0 := by linarith
  have hy_pos : 0 < y := by
    have ha0 : (0 : ℝ) < Q.a := by linarith
    dsimp [y]
    positivity
  have hx0 : x = 0 := by
    have h1 := (mul_eq_zero.mp him).resolve_right hy_pos.ne'
    exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
  have hy2 : y ^ 2 = 8 := by rw [hx0, zero_pow (by decide)] at hre; linarith
  have hge : 16 * τ.im ^ 2 ≤ y ^ 2 := by
    have : 4 * τ.im ≤ y := by dsimp [y]; nlinarith [τ.im_pos]
    nlinarith [sq_nonneg (4 * τ.im)]
  have : 1 < τ.im ^ 2 := by nlinarith
  linarith

private lemma mul_pow_slash_Gamma0 {A : ModularForm Γ₀2 4} {F : ℍ → ℂ}
    (hF : ∀ {g : GL (Fin 2) ℝ}, g ∈ Γ₀2 → F ∣[(6 : ℤ)] g = F) (n : ℕ) {k : ℤ}
    (hk : k = 4 * (n : ℤ) + 6) {g : GL (Fin 2) ℝ} (hg : g ∈ Γ₀2) :
    (fun τ : ℍ ↦ A τ ^ n * F τ) ∣[k] g = fun τ ↦ A τ ^ n * F τ := by
  subst hk
  obtain ⟨γ, hγ, rfl⟩ := hg
  have hA := SlashInvariantFormClass.slash_action_eq A (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)
  have hF' := hF (Subgroup.mem_map_of_mem _ hγ)
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← SL_slash] at hA hF' ⊢
  ext τ
  have hAτ := congrFun hA τ; have hFτ := congrFun hF' τ
  rw [SL_slash_apply] at hAτ hFτ ⊢
  have hpow : denom γ τ ^ (-(4 * (n : ℤ) + 6)) =
      (denom γ τ ^ (-4 : ℤ)) ^ n * denom γ τ ^ (-6 : ℤ) := by
    rw [← zpow_natCast _ n, ← zpow_mul, ← zpow_add₀ (denom_ne_zero γ τ)]; ring_nf
  rw [hpow]
  calc A (γ • τ) ^ n * F (γ • τ) * ((denom γ τ ^ (-4 : ℤ)) ^ n * denom γ τ ^ (-6 : ℤ))
      = (A (γ • τ) * denom γ τ ^ (-4 : ℤ)) ^ n * (F (γ • τ) * denom γ τ ^ (-6 : ℤ)) := by ring
    _ = A τ ^ n * F τ := by rw [hAτ, hFτ]

private lemma tendsto_slash_orbit_nhdsNE {f : ℍ → ℂ} {k : ℤ} {α : ℍ} {L : ℂ}
    (hf : ∀ {g : GL (Fin 2) ℝ}, g ∈ Γ₀2 → f ∣[k] g = f)
    (hL : Tendsto (f ∘ ofComplex) (𝓝[≠] (α : ℂ)) (𝓝 L)) (γ : CongruenceSubgroup.Gamma0 2) :
    Tendsto (f ∘ ofComplex) (𝓝[≠] ((γ.1 • α : ℍ) : ℂ)) (𝓝 (denom γ.1 α ^ k * L)) := by
  have hmob := tendsto_sl2_mobius_nhdsNE γ.1⁻¹ (γ.1 • α)
  rw [inv_smul_smul] at hmob
  have hmob_val : ((γ.1⁻¹ • ofComplex ((γ.1 • α : ℍ) : ℂ) : ℍ) : ℂ) = (α : ℂ) := by
    rw [ofComplex_apply, inv_smul_smul]
  have hmob_cont : ContinuousAt (fun z : ℂ ↦ ((γ.1⁻¹ • ofComplex z : ℍ) : ℂ))
      ((γ.1 • α : ℍ) : ℂ) := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hmob_val]
    exact hmob.mono_right nhdsWithin_le_nhds
  have hden0 : (γ.1 1 0 : ℂ) * (α : ℂ) + (γ.1 1 1 : ℂ) ≠ 0 := by
    simpa [denom] using denom_ne_zero γ.1 α
  let dmob : ℂ → ℂ := fun w ↦ ((γ.1 1 0 : ℂ) * w + (γ.1 1 1 : ℂ)) ^ k
  have hden_cont : ContinuousAt
      (fun z : ℂ ↦ denom γ.1 ((γ.1⁻¹ • ofComplex z : ℍ) : ℂ) ^ k) ((γ.1 • α : ℍ) : ℂ) := by
    have hdc : ContinuousAt (dmob ∘ fun z : ℂ ↦ ((γ.1⁻¹ • ofComplex z : ℍ) : ℂ))
        ((γ.1 • α : ℍ) : ℂ) :=
      (((continuousAt_const.mul continuousAt_id).add continuousAt_const).zpow₀ k
        (.inl hden0)).comp_of_eq hmob_cont hmob_val
    refine hdc.congr ?_
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (γ.1 • α).im_pos] with z _
    simp [dmob, denom]
  have hden_lim : Tendsto (fun z : ℂ ↦ denom γ.1 ((γ.1⁻¹ • ofComplex z : ℍ) : ℂ) ^ k)
      (𝓝[≠] ((γ.1 • α : ℍ) : ℂ)) (𝓝 (denom γ.1 α ^ k)) := by
    have ht : Tendsto (fun z : ℂ ↦ denom γ.1 ((γ.1⁻¹ • ofComplex z : ℍ) : ℂ) ^ k)
        (𝓝[≠] ((γ.1 • α : ℍ) : ℂ))
        (𝓝 (denom γ.1 ((γ.1⁻¹ • ofComplex ((γ.1 • α : ℍ) : ℂ) : ℍ) : ℂ) ^ k)) :=
      hden_cont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hmob_val] at ht
  refine (hden_lim.mul (hL.comp hmob)).congr' ?_
  filter_upwards [nhdsWithin_le_nhds
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (γ.1 • α).im_pos)] with z _
  have hslash := congrFun (hf (Subgroup.mem_map_of_mem _ γ.2)) (γ.1⁻¹ • ofComplex z)
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← SL_slash, SL_slash_apply,
    smul_inv_smul] at hslash
  have hden_ne : denom γ.1 ((γ.1⁻¹ • ofComplex z : ℍ) : ℂ) ≠ 0 := denom_ne_zero γ.1 _
  dsimp only [Pi.mul_apply, Function.comp_apply]
  rw [ofComplex_apply]
  calc denom γ.1 ((γ.1⁻¹ • ofComplex z : ℍ) : ℂ) ^ k * f (γ.1⁻¹ • ofComplex z)
      = (f (ofComplex z) * denom γ.1 ((γ.1⁻¹ • ofComplex z : ℍ) : ℂ) ^ (-k)) *
          denom γ.1 ((γ.1⁻¹ • ofComplex z : ℍ) : ℂ) ^ k := by rw [← hslash, mul_comm]
    _ = f (ofComplex z) := by
        rw [mul_assoc, ← zpow_add₀ hden_ne, neg_add_cancel, zpow_zero, mul_one]

private lemma differentiableAt_pow_mul_ofComplex {A : ModularForm Γ₀2 4} {F : ℍ → ℂ} (n : ℕ)
    {τ : ℍ} (hF : DifferentiableAt ℂ (F ∘ ofComplex) (τ : ℂ)) :
    DifferentiableAt ℂ ((fun w ↦ A w ^ n * F w) ∘ ofComplex) (τ : ℂ) :=
  (((UpperHalfPlane.mdifferentiableAt_iff.mp (A.holo' τ)).pow n).mul hF).congr_of_eventuallyEq
    (eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
      fun _ _ ↦ rfl)

private lemma mdifferentiable_of_isolated_sing {g : ℍ → ℂ} {φ : ℂ → ℂ} {w₀ : ℍ}
    (hφ : DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet) (hw₀ : φ (w₀ : ℂ) ≠ 0)
    (hdiff : ∀ z : ℂ, 0 < z.im → φ z ≠ 0 → DifferentiableAt ℂ (g ∘ ofComplex) z)
    (hcont : ∀ τ : ℍ, ContinuousAt (g ∘ ofComplex) (τ : ℂ)) : MDiff g := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z₀ hz₀
  have hev := eventually_ne_zero_nhdsNE_of_analytic hφ hw₀ z₀ hz₀
  obtain ⟨U, hU_sub, hU_open, hUz₀⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz₀)
      (eventually_nhdsWithin_iff.mp hev))
  have hdiff_on : DifferentiableOn ℂ (g ∘ ofComplex) (U \ {z₀}) :=
    fun z hz ↦ (hdiff z (hU_sub hz.1).1 ((hU_sub hz.1).2 hz.2)).differentiableWithinAt
  exact (((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (hU_open.mem_nhds hUz₀)).mp ⟨hdiff_on, hcont ⟨z₀, hz₀⟩⟩).differentiableAt
      (hU_open.mem_nhds hUz₀)).differentiableWithinAt

private noncomputable def rawM8 (τ : ℍ) : ℂ := H4SubUMod τ ^ 3 * F8Form τ
private noncomputable def G8C (z : ℂ) : ℂ := rawM8 (ofComplex z)
private noncomputable def holoM8 (τ : ℍ) : ℂ := limUnder (𝓝[≠] (τ : ℂ)) G8C

private lemma rawM8_slash_Gamma0_two {g : GL (Fin 2) ℝ} (hg : g ∈ Γ₀2) :
    rawM8 ∣[(18 : ℤ)] g = rawM8 :=
  mul_pow_slash_Gamma0 (fun hg' ↦ slash_F8Form hg') 3 (by decide) hg

private lemma frickeSlash_rawM8 : frickeSlash 18 rawM8 = -rawM8 := by
  ext τ
  rw [show rawM8 = fun z ↦ H4SubUMod z ^ 3 * F8Form z from rfl,
    show (18 : ℤ) = (3 : ℕ) * (4 : ℤ) + 6 by decide, frickeSlash_mul, frickeSlash_pow,
    congrFun frickeSlash_four_H4SubUMod τ, congrFun frickeSlash_F8Form τ]
  simp only [Pi.neg_apply]; ring

/-- Local triple-pole product limit `(H⁴(1 - u))³ F_{-8, 0} → -16 H(α₈)¹² J(α₈)³` at `α₈`. -/
theorem tendsto_H4SubUMod_cube_mul_F8Form_alpha8 :
    Tendsto (fun z : ℂ ↦ (H4SubUMod (ofComplex z)) ^ 3 * F8Form (ofComplex z))
      (𝓝[≠] (alpha8 : ℂ)) (𝓝 (-16 * HFun alpha8 ^ 12 * JFun alpha8 ^ 3)) := by
  let φ : ℂ → ℂ := fun z ↦ 1 - uFun (ofComplex z)
  have hα : ofComplex (alpha8 : ℂ) = alpha8 := ofComplex_apply alpha8
  have hU_open : IsOpen UpperHalfPlane.upperHalfPlaneSet := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have ht_diff : DifferentiableOn ℂ (tFun ∘ ofComplex) UpperHalfPlane.upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_tFun
  have hφ_diff : DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet :=
    (differentiableOn_const 1).sub (ht_diff.const_mul 64)
  have hd_t : HasDerivAt (tFun ∘ ofComplex)
      (2 * Real.pi * Complex.I * (tFun alpha8 * JFun alpha8)) (alpha8 : ℂ) := by
    have ht_at : DifferentiableAt ℂ (tFun ∘ ofComplex) (alpha8 : ℂ) :=
      UpperHalfPlane.mdifferentiableAt_iff.mp (mdifferentiable_tFun alpha8)
    have hnd := congrFun normalizedDeriv_tFun alpha8
    rw [Derivative.normalizedDerivOfComplex] at hnd
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact (show deriv (tFun ∘ ofComplex) (alpha8 : ℂ) =
      2 * Real.pi * Complex.I * (tFun alpha8 * JFun alpha8) by rw [← hnd]; field_simp [h2pi]) ▸
      ht_at.hasDerivAt
  have hd_φ : HasDerivAt φ (-2 * Real.pi * Complex.I * JFun alpha8) (alpha8 : ℂ) := by
    refine ((hasDerivAt_const (alpha8 : ℂ) (1 : ℂ)).sub (hd_t.const_mul 64)).congr_deriv ?_
    have hu : 64 * tFun alpha8 = 1 := by rw [← uFun_def, uFun_alpha8]
    calc 0 - 64 * (2 * ↑Real.pi * Complex.I * (tFun alpha8 * JFun alpha8))
        = -2 * ↑Real.pi * Complex.I * ((64 * tFun alpha8) * JFun alpha8) := by ring
      _ = -2 * ↑Real.pi * Complex.I * JFun alpha8 := by rw [hu, one_mul]
  have hdsl_cont : ContinuousAt (dslope φ (alpha8 : ℂ)) (alpha8 : ℂ) :=
    ((((Complex.differentiableOn_dslope (hU_open.mem_nhds alpha8.im_pos)).mpr hφ_diff)
      (alpha8 : ℂ) alpha8.im_pos).differentiableAt (hU_open.mem_nhds alpha8.im_pos)).continuousAt
  have hdsl_val : dslope φ (alpha8 : ℂ) (alpha8 : ℂ) = -2 * Real.pi * Complex.I * JFun alpha8 := by
    rw [dslope_same, hd_φ.deriv]
  have hH_cont : ContinuousAt (fun z : ℂ ↦ HFun (ofComplex z) ^ 12) (alpha8 : ℂ) :=
    ((UpperHalfPlane.mdifferentiableAt_iff.mp (mdifferentiable_HFun alpha8)).continuousAt).pow 12
  have hlim_H : Tendsto (fun z : ℂ ↦ HFun (ofComplex z) ^ 12) (𝓝[≠] (alpha8 : ℂ))
      (𝓝 (HFun alpha8 ^ 12)) := by
    have ht : Tendsto (fun z : ℂ ↦ HFun (ofComplex z) ^ 12) (𝓝[≠] (alpha8 : ℂ))
        (𝓝 (HFun (ofComplex (alpha8 : ℂ)) ^ 12)) :=
      hH_cont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hα] at ht
  have hlim_dsl : Tendsto (fun z : ℂ ↦ (dslope φ (alpha8 : ℂ) z) ^ 3) (𝓝[≠] (alpha8 : ℂ))
      (𝓝 ((-2 * Real.pi * Complex.I * JFun alpha8) ^ 3)) := by
    have ht : Tendsto (fun z : ℂ ↦ (dslope φ (alpha8 : ℂ) z) ^ 3) (𝓝[≠] (alpha8 : ℂ))
        (𝓝 ((dslope φ (alpha8 : ℂ) (alpha8 : ℂ)) ^ 3)) :=
      (hdsl_cont.pow 3).tendsto.mono_left nhdsWithin_le_nhds
    rwa [hdsl_val] at ht
  have hprod := (hlim_H.mul hlim_dsl).mul tendsto_sub_alpha8_cube_mul_F8Form
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : HFun alpha8 ^ 12 * (-2 * (Real.pi : ℂ) * Complex.I * JFun alpha8) ^ 3 *
      (2 * Complex.I / (Real.pi : ℂ) ^ 3) = -16 * HFun alpha8 ^ 12 * JFun alpha8 ^ 3 := by
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    field_simp [hpi]; ring_nf; rw [hI4]; ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  have hzd : (z - (alpha8 : ℂ)) * dslope φ (alpha8 : ℂ) z = φ z :=
    sub_smul_dslope_of_zero (by dsimp only [φ]; rw [hα, uFun_alpha8, sub_self]) z
  rw [H4SubUMod_apply]
  change _ = (HFun (ofComplex z) ^ 4 * (1 - uFun (ofComplex z))) ^ 3 * F8Form (ofComplex z)
  rw [show 1 - uFun (ofComplex z) = φ z from rfl, ← hzd]; ring

private lemma exists_tendsto_G8C (τ : ℍ) : ∃ L : ℂ, Tendsto G8C (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  by_cases hτ : τ ∈ {γ • alpha8 | γ ∈ CongruenceSubgroup.Gamma0 2}
  · obtain ⟨γ, hγ, rfl⟩ := hτ
    exact ⟨denom γ alpha8 ^ (18 : ℤ) * (-16 * HFun alpha8 ^ 12 * JFun alpha8 ^ 3),
      tendsto_slash_orbit_nhdsNE (fun hg ↦ rawM8_slash_Gamma0_two hg)
        tendsto_H4SubUMod_cube_mul_F8Form_alpha8 ⟨γ, hγ⟩⟩
  · refine ⟨rawM8 τ, ?_⟩
    have hG_diff : DifferentiableAt ℂ G8C (τ : ℂ) :=
      differentiableAt_pow_mul_ofComplex 3 (differentiableAt_F8Form hτ)
    simpa [G8C, ofComplex_apply] using hG_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_G8C_nhdsNE (τ : ℍ) : Tendsto G8C (𝓝[≠] (τ : ℂ)) (𝓝 (holoM8 τ)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_G8C τ; rwa [← hL.limUnder_eq] at hL

private lemma holoM8_eq_rawM8_of_not_mem {τ : ℍ}
    (hnot : τ ∉ {γ • alpha8 | γ ∈ CongruenceSubgroup.Gamma0 2}) : holoM8 τ = rawM8 τ := by
  have hG_diff : DifferentiableAt ℂ G8C (τ : ℂ) :=
    differentiableAt_pow_mul_ofComplex 3 (differentiableAt_F8Form hnot)
  have ht : Tendsto G8C (𝓝[≠] (τ : ℂ)) (𝓝 (rawM8 τ)) := by
    simpa [G8C, ofComplex_apply] using hG_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.limUnder_eq

private lemma holoM8_eq_rawM8_of_uFun_ne_one {τ : ℍ} (hτ : uFun τ ≠ 1) : holoM8 τ = rawM8 τ :=
  holoM8_eq_rawM8_of_not_mem (uFun_ne_one_notMem_orbit hτ)

private lemma mdifferentiable_holoM8 : MDiff holoM8 := by
  let φ : ℂ → ℂ := fun z ↦ 1 - uFun (ofComplex z)
  have hφ_diff : DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet :=
    (differentiableOn_const 1).sub (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_uFun)
  have hφ_ne : φ (alpha4 : ℂ) ≠ 0 := by dsimp [φ]; rw [ofComplex_apply, uFun_alpha4]; norm_num
  have hdiff : ∀ z : ℂ, 0 < z.im → φ z ≠ 0 → DifferentiableAt ℂ (holoM8 ∘ ofComplex) z := by
    intro z hzim hφz
    have hG : DifferentiableAt ℂ G8C z := by
      have hu : uFun (ofComplex z) ≠ 1 := fun heq ↦ hφz (by simp [φ, heq])
      have hd := differentiableAt_pow_mul_ofComplex (A := H4SubUMod) (F := F8Form) 3
        (differentiableAt_F8Form (uFun_ne_one_notMem_orbit hu))
      rwa [ofComplex_apply_of_im_pos hzim] at hd
    have hU : {w : ℂ | 0 < w.im} ∩ {w : ℂ | φ w ≠ 0} ∈ 𝓝 z :=
      (hφ_diff.continuousOn.isOpen_inter_preimage UpperHalfPlane.isOpen_upperHalfPlaneSet
        isClosed_singleton.isOpen_compl).mem_nhds ⟨hzim, hφz⟩
    exact hG.congr_of_eventuallyEq (eventually_of_mem hU fun w hw ↦
      holoM8_eq_rawM8_of_uFun_ne_one fun heq ↦ hw.2 (by simp [φ, heq]))
  have hcont : ∀ τ : ℍ, ContinuousAt (holoM8 ∘ ofComplex) (τ : ℂ) := fun τ ↦ by
    rw [← continuousWithinAt_compl_self]
    have hev : (holoM8 ∘ ofComplex) =ᶠ[𝓝[≠] (τ : ℂ)] G8C := by
      filter_upwards
        [nhdsWithin_le_nhds (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos),
         eventually_ne_zero_nhdsNE_of_analytic hφ_diff hφ_ne (τ : ℂ) τ.im_pos] with z _ hφz
      exact holoM8_eq_rawM8_of_uFun_ne_one fun heq ↦ hφz (by simp [φ, heq])
    simpa [ContinuousWithinAt, ofComplex_apply] using (tendsto_G8C_nhdsNE τ).congr' hev.symm
  exact mdifferentiable_of_isolated_sing hφ_diff hφ_ne hdiff hcont

private lemma slash_holoM8 {g : GL (Fin 2) ℝ} (hg : g ∈ Γ₀2) : holoM8 ∣[(18 : ℤ)] g = holoM8 := by
  obtain ⟨γ, hγ, rfl⟩ := hg
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← SL_slash]
  ext τ; rw [SL_slash_apply]
  have hden0 : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by simpa [denom] using denom_ne_zero γ τ
  have hden_cont : ContinuousAt (fun z : ℂ ↦ denom γ (ofComplex z) ^ (-18 : ℤ)) (τ : ℂ) :=
    (((continuousAt_const.mul continuousAt_id).add continuousAt_const).zpow₀ (-18)
      (.inl hden0)).congr (eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        τ.im_pos) fun z hz ↦ by simp [denom, ofComplex_apply_of_im_pos hz])
  have h1 := ((tendsto_G8C_nhdsNE (γ • τ)).comp (tendsto_sl2_mobius_nhdsNE γ τ)).mul
    (by simpa [ofComplex_apply] using hden_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun z : ℂ ↦ G8C ((γ • ofComplex z : ℍ) : ℂ) *
      denom γ (ofComplex z) ^ (-18 : ℤ)) (𝓝[≠] (τ : ℂ)) (𝓝 (holoM8 τ)) := by
    refine (tendsto_G8C_nhdsNE τ).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)] with z _
    have hslash := congrFun (rawM8_slash_Gamma0_two (Subgroup.mem_map_of_mem _ hγ)) (ofComplex z)
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← SL_slash, SL_slash_apply] at hslash
    dsimp only [G8C]; rw [ofComplex_apply]; exact hslash.symm
  exact tendsto_nhds_unique h1 h2

private lemma frickeSlash_holoM8 : frickeSlash 18 holoM8 = -holoM8 := by
  ext τ; rw [frickeSlash_def, Pi.neg_apply]
  have hpre : ContinuousAt (fun z : ℂ ↦ ((Real.sqrt 2 : ℝ) : ℂ) ^ (18 : ℤ) * (2 * z) ^ (-18 : ℤ))
      (τ : ℂ) :=
    continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).zpow₀ (-18)
      (.inl (mul_ne_zero two_ne_zero τ.ne_zero)))
  have h1 := (hpre.tendsto.mono_left nhdsWithin_le_nhds).mul
    ((tendsto_G8C_nhdsNE (TauCeti.frickeGL ℝ 2 • τ)).comp (tendsto_fricke_mobius_nhdsNE τ))
  have h2 : Tendsto (fun z : ℂ ↦ ((Real.sqrt 2 : ℝ) : ℂ) ^ (18 : ℤ) * (2 * z) ^ (-18 : ℤ) *
      G8C ((TauCeti.frickeGL ℝ 2 • ofComplex z : ℍ) : ℂ)) (𝓝[≠] (τ : ℂ)) (𝓝 (-holoM8 τ)) := by
    refine (tendsto_G8C_nhdsNE τ).neg.congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)] with z hz
    have hfr := congrFun frickeSlash_rawM8 (ofComplex z)
    rw [frickeSlash_def, Pi.neg_apply, show ((ofComplex z : ℍ) : ℂ) = z from
      congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos hz)] at hfr
    dsimp only [G8C]; rw [ofComplex_apply]; exact hfr.symm
  exact tendsto_nhds_unique h1 h2

private lemma holoM8_eq_rawM8_of_one_lt_im {τ : ℍ} (hτ : 1 < τ.im) : holoM8 τ = rawM8 τ :=
  holoM8_eq_rawM8_of_not_mem (not_mem_orbit_alpha8_of_one_lt_im hτ)

private lemma tendsto_holoM8_atImInfty : Tendsto holoM8 atImInfty (𝓝 0) := by
  have hraw : Tendsto rawM8 atImInfty (𝓝 0) :=
    tendsto_zero_mul_of_bdd (ModularFormClass.bdd_at_infty (H4SubUMod.pow 3))
      tendsto_F8Form_atImInfty
  refine hraw.congr' ?_
  filter_upwards [(UpperHalfPlane.atImInfty_mem {τ : ℍ | 2 ≤ τ.im}).mpr ⟨2, fun _ h ↦ h⟩] with τ hτ
  exact (holoM8_eq_rawM8_of_one_lt_im (by change 2 ≤ τ.im at hτ; linarith)).symm

/-- Weight-18 holomorphic modular form `M₈(τ) = (H(τ)⁴ (1 - u(τ)))³ F_{-8, 0}(τ)` on `Γ₀(2)`. -/
noncomputable def M8Mod : ModularForm Γ₀2 18 where
  toFun := holoM8
  slash_action_eq' _ hg := slash_holoM8 hg
  holo' := mdifferentiable_holoM8
  bdd_at_cusps' := bdd_at_cusps_Gamma0_two_of_infty_S (fun _ hg ↦ slash_holoM8 hg)
    (tendsto_holoM8_atImInfty.isBigO_one ℝ)
    (isBoundedAtImInfty_S_of_fricke_tendsto_zero (c := -1)
      (by ext τ; simp [congrFun frickeSlash_holoM8 τ]) tendsto_holoM8_atImInfty)

theorem M8Mod_apply_of_uFun_ne_one {τ : ℍ} (hτ : uFun τ ≠ 1) :
    M8Mod τ = (HFun τ ^ 4 * (1 - uFun τ)) ^ 3 * F8Form τ := by
  change holoM8 τ = _; rw [holoM8_eq_rawM8_of_uFun_ne_one hτ, rawM8, H4SubUMod_apply]

theorem M8Mod_alpha8 : M8Mod alpha8 = -16 * HFun alpha8 ^ 12 * JFun alpha8 ^ 3 :=
  (tendsto_H4SubUMod_cube_mul_F8Form_alpha8.congr fun _ ↦ rfl).limUnder_eq

theorem frickeSlash_eighteen_M8Mod : frickeSlash 18 ⇑M8Mod = -⇑M8Mod := frickeSlash_holoM8

theorem qExpansion_M8Mod_eq :
    qExpansion 1 M8Mod = (qExpansion 1 H4SubUMod) ^ 3 * qExpansion 1 F8Form := by
  have hP3 : AnalyticAt ℂ (cuspFunction 1 (H4SubUMod.pow 3)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (H4SubUMod.pow 3) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
  have hmul : qExpansion 1 M8Mod = qExpansion 1 (⇑(H4SubUMod.pow 3) * F8Form) := by
    refine TauCeti.UpperHalfPlane.qExpansion_congr ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi)))] with q hq hqb
    have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
    have hnorm : ‖q‖ < Real.exp (-2 * Real.pi) := by
      simpa [Metric.mem_ball, dist_zero_right] using hqb
    have hlog : Real.log ‖q‖ < -2 * Real.pi := by
      have h1 := Real.log_lt_log (norm_pos_iff.mpr hq0) hnorm
      rwa [Real.log_exp] at h1
    have him : 1 < (Periodic.invQParam 1 q).im := by
      rw [Periodic.im_invQParam, show -1 / (2 * Real.pi) * Real.log ‖q‖ =
        -(Real.log ‖q‖) / (2 * Real.pi) by ring, lt_div_iff₀ (by positivity)]
      linarith
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0,
      TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, Pi.mul_apply]
    change holoM8 (ofComplex (Periodic.invQParam 1 q)) =
      (H4SubUMod (ofComplex (Periodic.invQParam 1 q))) ^ 3 *
        F8Form (ofComplex (Periodic.invQParam 1 q))
    rw [holoM8_eq_rawM8_of_one_lt_im (by simpa [ofComplex_apply_of_im_pos (zero_lt_one.trans him)]
      using him)]; rfl
  rw [hmul, qExpansion_mul hP3 analyticAt_cuspFunction_F8Form,
    ModularForm.qExpansion_pow one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2)]

theorem qExpansion_M8Mod_coeff_zero : (qExpansion 1 M8Mod).coeff 0 = 0 := by
  rw [qExpansion_M8Mod_eq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, qExpansion_F8Form_coeff_zero, mul_zero]

private lemma qExpansion_H4SubUMod_coeff_zero : (qExpansion 1 H4SubUMod).coeff 0 = 1 := by
  rw [H4SubUMod, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2) H4Mod ((64 : ℂ) • H4tMod),
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2) (64 : ℂ) H4tMod,
    map_sub, PowerSeries.coeff_smul, smul_eq_mul, qExpansion_H4Mod_coeff_zero,
    qExpansion_H4tMod_coeff_zero]
  norm_num

private lemma qExpansion_H4AddUMod_coeff_zero : (qExpansion 1 H4AddUMod).coeff 0 = 1 := by
  rw [H4AddUMod, FunLike.coe_add, ModularForm.qExpansion_add one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2) H4Mod ((64 : ℂ) • H4tMod),
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2) (64 : ℂ) H4tMod,
    map_add, PowerSeries.coeff_smul, smul_eq_mul, qExpansion_H4Mod_coeff_zero,
    qExpansion_H4tMod_coeff_zero]
  norm_num

theorem qExpansion_M8Mod_coeff_one : (qExpansion 1 M8Mod).coeff 1 = F8Coeff 1 := by
  have hH30 : ((qExpansion 1 H4SubUMod) ^ 3).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, qExpansion_H4SubUMod_coeff_zero, one_pow]
  rw [qExpansion_M8Mod_eq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ ((qExpansion 1 H4SubUMod) ^ 3).coeff i * (qExpansion 1 F8Form).coeff j),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [hH30, qExpansion_F8Form_coeff_zero, qExpansion_F8Form_coeff 1]

private noncomputable def rawM4 (τ : ℍ) : ℂ := H4AddUMod τ ^ 2 * F4Form τ

private lemma rawM4_slash_Gamma0_two {g : GL (Fin 2) ℝ} (hg : g ∈ Γ₀2) :
    rawM4 ∣[(14 : ℤ)] g = rawM4 :=
  mul_pow_slash_Gamma0 (fun hg' ↦ slash_F4Form hg') 2 (by decide) hg

private lemma frickeSlash_rawM4 : frickeSlash 14 rawM4 = rawM4 := by
  ext τ
  rw [show rawM4 = fun z ↦ H4AddUMod z ^ 2 * F4Form z from rfl,
    show (14 : ℤ) = (2 : ℕ) * (4 : ℤ) + 6 by decide, frickeSlash_mul, frickeSlash_pow,
    congrFun frickeSlash_four_H4AddUMod τ, congrFun frickeSlash_F4Form τ]

private lemma rawM4_alpha4 : (rawM4 ∘ ofComplex) (alpha4 : ℂ) = 0 := by
  change H4AddUMod (ofComplex (alpha4 : ℂ)) ^ 2 * F4Form (ofComplex (alpha4 : ℂ)) = 0
  rw [ofComplex_apply, H4AddUMod_apply_eq_JFun_sq, JFun_alpha4]; norm_num

private lemma continuousAt_rawM4_alpha4 : ContinuousAt (rawM4 ∘ ofComplex) (alpha4 : ℂ) := by
  let φ : ℂ → ℂ := fun z ↦ JFun (ofComplex z)
  have hU_open : IsOpen UpperHalfPlane.upperHalfPlaneSet := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hdsl_cont : ContinuousAt (dslope φ (alpha4 : ℂ)) (alpha4 : ℂ) :=
    ((((Complex.differentiableOn_dslope (hU_open.mem_nhds alpha4.im_pos)).mpr
      (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_JFun))
        (alpha4 : ℂ) alpha4.im_pos).differentiableAt (hU_open.mem_nhds alpha4.im_pos)).continuousAt
  have hlim : Tendsto (fun z : ℂ ↦ (dslope φ (alpha4 : ℂ) z) ^ 4 *
      ((z - (alpha4 : ℂ)) ^ 4 * F4Form (ofComplex z))) (𝓝 (alpha4 : ℂ)) (𝓝 0) := by
    simpa using (hdsl_cont.pow 4).tendsto.mul tendsto_sub_alpha4_pow_four_mul_F4Form
  have hα : ofComplex (alpha4 : ℂ) = alpha4 := ofComplex_apply alpha4
  rw [ContinuousAt, rawM4_alpha4]
  refine hlim.congr fun z ↦ ?_
  have hzd : (z - (alpha4 : ℂ)) * dslope φ (alpha4 : ℂ) z = φ z :=
    sub_smul_dslope_of_zero (by dsimp [φ]; rw [hα, JFun_alpha4]) z
  change (dslope φ (alpha4 : ℂ) z) ^ 4 * ((z - (alpha4 : ℂ)) ^ 4 * F4Form (ofComplex z)) =
    H4AddUMod (ofComplex z) ^ 2 * F4Form (ofComplex z)
  rw [H4AddUMod_apply_eq_JFun_sq, show JFun (ofComplex z) = φ z from rfl, ← hzd]; ring

private lemma continuousAt_rawM4 (τ : ℍ) : ContinuousAt (rawM4 ∘ ofComplex) (τ : ℂ) := by
  by_cases hτ : τ ∈ {γ • alpha4 | γ ∈ CongruenceSubgroup.Gamma0 2}
  · obtain ⟨γ, hγ, rfl⟩ := hτ
    have ht := tendsto_slash_orbit_nhdsNE (fun hg ↦ rawM4_slash_Gamma0_two hg)
      (continuousAt_rawM4_alpha4.tendsto.mono_left nhdsWithin_le_nhds) ⟨γ, hγ⟩
    have h0_raw : (rawM4 ∘ ofComplex) (alpha4 : ℂ) = 0 := rawM4_alpha4
    rw [h0_raw, mul_zero] at ht
    have hval : (rawM4 ∘ ofComplex) ((γ • alpha4 : ℍ) : ℂ) = 0 := by
      change H4AddUMod (ofComplex ((γ • alpha4 : ℍ) : ℂ)) ^ 2 * _ = 0
      have hA := SlashInvariantFormClass.slash_action_eq H4AddUMod (mapGL ℝ γ)
        (Subgroup.mem_map_of_mem _ hγ)
      rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← SL_slash] at hA
      have hA4 := congrFun hA alpha4
      have hA_0 : H4AddUMod alpha4 = 0 := by rw [H4AddUMod_apply_eq_JFun_sq, JFun_alpha4]; norm_num
      rw [SL_slash_apply, hA_0] at hA4
      have h0 : H4AddUMod (γ • alpha4) = 0 := by
        calc H4AddUMod (γ • alpha4)
            = (H4AddUMod (γ • alpha4) * denom γ alpha4 ^ (-4 : ℤ)) *
                denom γ alpha4 ^ (4 : ℤ) := by
              rw [mul_assoc, ← zpow_add₀ (denom_ne_zero γ alpha4), neg_add_cancel,
                zpow_zero, mul_one]
          _ = 0 := by rw [hA4, zero_mul]
      rw [ofComplex_apply, h0]; norm_num
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hval]
    exact ht
  · exact (differentiableAt_pow_mul_ofComplex 2 (differentiableAt_F4Form hτ)).continuousAt

private lemma mdifferentiable_rawM4 : MDiff rawM4 := by
  let φ : ℂ → ℂ := fun z ↦ 1 + uFun (ofComplex z)
  have hφ_diff : DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet :=
    (differentiableOn_const 1).add (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_uFun)
  have hφ_ne : φ (alpha8 : ℂ) ≠ 0 := by dsimp [φ]; rw [ofComplex_apply, uFun_alpha8]; norm_num
  have hdiff : ∀ z : ℂ, 0 < z.im → φ z ≠ 0 → DifferentiableAt ℂ (rawM4 ∘ ofComplex) z := by
    intro z hzim hφz
    have hu : uFun (ofComplex z) ≠ -1 := fun heq ↦ hφz (by simp [φ, heq])
    have hd := differentiableAt_pow_mul_ofComplex (A := H4AddUMod) (F := F4Form) 2
      (differentiableAt_F4Form (uFun_ne_neg_one_notMem_orbit hu))
    rwa [ofComplex_apply_of_im_pos hzim] at hd
  exact mdifferentiable_of_isolated_sing hφ_diff hφ_ne hdiff continuousAt_rawM4

private lemma tendsto_rawM4_atImInfty : Tendsto rawM4 atImInfty (𝓝 0) :=
  tendsto_zero_mul_of_bdd (ModularFormClass.bdd_at_infty (H4AddUMod.pow 2)) tendsto_F4Form_atImInfty

/-- Weight-14 holomorphic modular form `M₄(τ) = (H(τ)⁴ (1 + u(τ)))² F_{-4, 2}(τ)` on `Γ₀(2)`. -/
noncomputable def M4Mod : ModularForm Γ₀2 14 where
  toFun := rawM4
  slash_action_eq' _ hg := rawM4_slash_Gamma0_two hg
  holo' := mdifferentiable_rawM4
  bdd_at_cusps' := bdd_at_cusps_Gamma0_two_of_infty_S (fun _ hg ↦ rawM4_slash_Gamma0_two hg)
    (tendsto_rawM4_atImInfty.isBigO_one ℝ)
    (isBoundedAtImInfty_S_of_fricke_tendsto_zero (c := 1)
      (by ext τ; simp [congrFun frickeSlash_rawM4 τ]) tendsto_rawM4_atImInfty)

theorem M4Mod_apply (τ : ℍ) : M4Mod τ = (HFun τ ^ 4 * (1 + uFun τ)) ^ 2 * F4Form τ := by
  change rawM4 τ = _; rw [rawM4, H4AddUMod_apply]

theorem M4Mod_apply_eq_JFun (τ : ℍ) : M4Mod τ = JFun τ ^ 4 * F4Form τ := by
  rw [M4Mod_apply, uFun_def, ← JFun_sq]; ring

theorem frickeSlash_fourteen_M4Mod : frickeSlash 14 ⇑M4Mod = ⇑M4Mod := frickeSlash_rawM4

theorem qExpansion_M4Mod_eq :
    qExpansion 1 M4Mod = (qExpansion 1 H4AddUMod) ^ 2 * qExpansion 1 F4Form := by
  have hP2 : AnalyticAt ℂ (cuspFunction 1 (H4AddUMod.pow 2)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (H4AddUMod.pow 2) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
  rw [show (⇑M4Mod : ℍ → ℂ) = ⇑(H4AddUMod.pow 2) * F4Form from
      funext fun τ ↦ by change rawM4 τ = H4AddUMod τ ^ 2 * F4Form τ; rfl,
    qExpansion_mul hP2 analyticAt_cuspFunction_F4Form,
    ModularForm.qExpansion_pow one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2)]

theorem qExpansion_M4Mod_coeff_zero : (qExpansion 1 M4Mod).coeff 0 = 0 := by
  rw [qExpansion_M4Mod_eq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, qExpansion_F4Form_coeff_zero, mul_zero]

theorem qExpansion_M4Mod_coeff_one : (qExpansion 1 M4Mod).coeff 1 = F4Coeff 1 := by
  have hH20 : ((qExpansion 1 H4AddUMod) ^ 2).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, qExpansion_H4AddUMod_coeff_zero, one_pow]
  rw [qExpansion_M4Mod_eq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ ((qExpansion 1 H4AddUMod) ^ 2).coeff i * (qExpansion 1 F4Form).coeff j),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [hH20, qExpansion_F4Form_coeff_zero, qExpansion_F4Form_coeff 1]

/-! ### 3. Unitriangular Sturm-Bound Decomposition and Local Residue Equation -/

/-- Functional equation `(F / T)(W₂ • τ) = -u(τ)⁻¹ (F / T)(τ)` for Fricke-invariant weight-6
forms `F`. -/
theorem fricke_div_TcalFun {F : ℍ → ℂ} (hF : frickeSlash 6 F = F) {τ : ℍ} (hT : TcalFun τ ≠ 0) :
    F (TauCeti.frickeGL ℝ 2 • τ) / TcalFun (TauCeti.frickeGL ℝ 2 • τ) =
      -(uFun τ)⁻¹ * (F τ / TcalFun τ) := by
  have hFτ := congrFun hF τ; have hTτ := frickeSlash_six_TcalFun τ
  rw [frickeSlash_def] at hFτ hTτ
  have hu : uFun τ ≠ 0 := by rw [uFun_def]; exact mul_ne_zero (by norm_num) (tFun_ne_zero τ)
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  have hc : ((Real.sqrt 2 : ℝ) : ℂ) ^ (6 : ℤ) * (2 * (τ : ℂ)) ^ (-6 : ℤ) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero 6 hs2) (zpow_ne_zero (-6) (mul_ne_zero two_ne_zero τ.ne_zero))
  have hTW' : TcalFun (TauCeti.frickeGL ℝ 2 • τ) =
      (-uFun τ * TcalFun τ) / (((Real.sqrt 2 : ℝ) : ℂ) ^ (6 : ℤ) * (2 * (τ : ℂ)) ^ (-6 : ℤ)) :=
    (eq_div_iff hc).mpr (by linear_combination hTτ)
  rw [← hFτ, hTW']; field_simp [hc, hu, hT]

private lemma coeff_pow_eq_zero_of_lt {P : PowerSeries ℂ} (h0 : P.coeff 0 = 0) :
    ∀ k j : ℕ, j < k → (P ^ k).coeff j = 0 := by
  intro k; induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    rw [pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l ↦ (P ^ k).coeff i * P.coeff l)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) with rfl | _
    · rw [Nat.sub_self, h0, mul_zero]
    · rw [ih i (by omega), zero_mul]

private lemma coeff_pow_self {P : PowerSeries ℂ} (h0 : P.coeff 0 = 0) (c : ℂ) (h1 : P.coeff 1 = c) :
    ∀ k : ℕ, (P ^ k).coeff k = c ^ k := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i l ↦ (P ^ k).coeff i * P.coeff l),
      Finset.sum_range_succ, Nat.sub_self, h0, mul_zero, add_zero, Finset.sum_range_succ,
      Nat.add_sub_cancel_left, ih, h1, pow_succ,
      Finset.sum_eq_zero fun i hi ↦ by
        rw [coeff_pow_eq_zero_of_lt h0 k i (Finset.mem_range.mp hi), zero_mul],
      zero_add]

private lemma coeff_mul_pow_eq_zero_of_lt (Q : PowerSeries ℂ) {P : PowerSeries ℂ}
    (hP0 : P.coeff 0 = 0) {k j : ℕ} (hj : j < k) : (Q * P ^ k).coeff j = 0 := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l ↦ Q.coeff i * (P ^ k).coeff l)]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [coeff_pow_eq_zero_of_lt hP0 k (j - i) (by omega), mul_zero]

private lemma coeff_mul_pow_self {Q P : PowerSeries ℂ} (hQ0 : Q.coeff 0 = 1) (hP0 : P.coeff 0 = 0)
    {c : ℂ} (hP1 : P.coeff 1 = c) (k : ℕ) : (Q * P ^ k).coeff k = c ^ k := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i l ↦ Q.coeff i * (P ^ k).coeff l),
    Finset.sum_range_succ', Finset.sum_eq_zero fun i hi ↦ by
      rw [coeff_pow_eq_zero_of_lt hP0 k (k - (i + 1)) (by have := Finset.mem_range.mp hi; omega),
        mul_zero],
    zero_add, Nat.sub_zero, hQ0, one_mul, coeff_pow_self hP0 c hP1 k]

private noncomputable def UBasisMod (m k : ℕ) : ModularForm Γ₀2 (2 + 4 * (m : ℤ)) :=
  if hk : k ≤ m then ModularForm.mcast (by zify [hk]; ring)
    (JMod.mul ((H4Mod.pow (m - k)).mul (((64 : ℂ) • H4tMod).pow k))) else 0

private lemma UBasisMod_eq_of_le {m k : ℕ} (hk : k ≤ m) :
    UBasisMod m k = ModularForm.mcast (by zify [hk]; ring)
      (JMod.mul ((H4Mod.pow (m - k)).mul (((64 : ℂ) • H4tMod).pow k))) := by
  dsimp only [UBasisMod]
  split_ifs
  rfl

private lemma UBasisMod_apply {m k : ℕ} (hk : k ≤ m) (τ : ℍ) :
    UBasisMod m k τ = JFun τ * (HFun τ ^ 4) ^ m * uFun τ ^ k := by
  rw [UBasisMod_eq_of_le hk, ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply,
    ModularForm.coe_mul, Pi.mul_apply, ModularForm.coe_pow, ModularForm.coe_pow, Pi.pow_apply,
    Pi.pow_apply, smul_apply, smul_eq_mul, JMod_apply, H4Mod_apply, H4tMod_apply]
  have hpow : (HFun τ ^ 4) ^ (m - k) * (64 * (HFun τ ^ 4 * tFun τ)) ^ k =
      (HFun τ ^ 4) ^ m * uFun τ ^ k := by
    rw [show (64 : ℂ) * (HFun τ ^ 4 * tFun τ) = HFun τ ^ 4 * uFun τ by rw [uFun_def]; ring,
      mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  rw [mul_assoc, hpow, ← mul_assoc]

private lemma frickeSlash_congr_weight {k₁ k₂ : ℤ} (hk : k₁ = k₂) (f : ℍ → ℂ) :
    frickeSlash k₁ f = frickeSlash k₂ f := by subst hk; rfl

private lemma frickeSlash_UBasisMod {m k : ℕ} (hk : k ≤ m) :
    frickeSlash (2 + 4 * (m : ℤ)) ⇑(UBasisMod m k) = -⇑(UBasisMod m (m - k)) := by
  ext τ
  have hcoe : ∀ j ≤ m, ⇑(UBasisMod m j) =
      fun z ↦ JMod z * (H4Mod z ^ (m - j) * ((64 : ℂ) • H4tMod) z ^ j) := fun j hj ↦ by
    ext z; rw [UBasisMod_eq_of_le hj, ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply,
      ModularForm.coe_mul, Pi.mul_apply, ModularForm.coe_pow, ModularForm.coe_pow, Pi.pow_apply,
      Pi.pow_apply]
  have hfH : frickeSlash 4 (fun z ↦ ((64 : ℂ) • H4tMod) z) = ⇑H4Mod := by
    change frickeSlash 4 (fun z ↦ 64 * H4tMod z) = ⇑H4Mod
    rw [frickeSlash_smul, frickeSlash_four_H4tMod]
    ext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hcoe k hk, frickeSlash_congr_weight (show (2 + 4 * (m : ℤ) : ℤ) =
      2 + (((m - k : ℕ) : ℤ) * 4 + ((k : ℕ) : ℤ) * 4) by zify [hk]; ring),
    frickeSlash_mul, frickeSlash_mul, frickeSlash_pow, frickeSlash_pow,
    show (⇑JMod : ℍ → ℂ) = JFun from funext JMod_apply, frickeSlash_two_JFun,
    congrFun frickeSlash_four_H4Mod τ, congrFun hfH τ, Pi.neg_apply,
    congrFun (hcoe (m - k) (Nat.sub_le m k)) τ, Nat.sub_sub_self hk, JMod_apply]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

private lemma qExpansion_UBasisMod_coeffs {m k : ℕ} (hk : k ≤ m) :
    (∀ j < k, (qExpansion 1 (UBasisMod m k)).coeff j = 0) ∧
      (qExpansion 1 (UBasisMod m k)).coeff k = (64 : ℂ) ^ k := by
  have h64 : qExpansion 1 ⇑((64 : ℂ) • H4tMod) = (64 : ℂ) • qExpansion 1 H4tMod := by
    rw [FunLike.coe_smul]
    exact ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2) _ H4tMod
  have hq : qExpansion 1 (UBasisMod m k) =
      (qExpansion 1 JMod * (qExpansion 1 H4Mod) ^ (m - k)) *
        ((64 : ℂ) • qExpansion 1 H4tMod) ^ k := by
    rw [UBasisMod_eq_of_le hk, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
      ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
      ModularForm.qExpansion_pow one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
      ModularForm.qExpansion_pow one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
      h64, mul_assoc]
  have hQ0 : (qExpansion 1 JMod * (qExpansion 1 H4Mod) ^ (m - k)).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      qExpansion_JMod_coeff_zero, qExpansion_H4Mod_coeff_zero, one_pow, mul_one]
  have hP0 : ((64 : ℂ) • qExpansion 1 H4tMod).coeff 0 = 0 := by
    rw [PowerSeries.coeff_smul, smul_eq_mul, qExpansion_H4tMod_coeff_zero, mul_zero]
  have hP1 : ((64 : ℂ) • qExpansion 1 H4tMod).coeff 1 = 64 := by
    rw [PowerSeries.coeff_smul, smul_eq_mul, qExpansion_H4tMod_coeff_one, mul_one]
  rw [hq]
  exact ⟨fun j hj ↦ coeff_mul_pow_eq_zero_of_lt _ hP0 hj, coeff_mul_pow_self hQ0 hP0 hP1 k⟩

private lemma qExpansion_add_Gamma0 {k : ℤ} (f g : ModularForm Γ₀2 k) :
    qExpansion 1 ⇑(f + g) = qExpansion 1 f + qExpansion 1 g := by
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2) f g]

private lemma qExpansion_sub_Gamma0 {k : ℤ} (f g : ModularForm Γ₀2 k) :
    qExpansion 1 ⇑(f - g) = qExpansion 1 f - qExpansion 1 g := by
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2) f g]

private lemma qExpansion_smul_Gamma0 {k : ℤ} (c : ℂ) (f : ModularForm Γ₀2 k) :
    qExpansion 1 ⇑(c • f) = c • qExpansion 1 f := by
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2) c f]

private lemma qExpansion_neg_Gamma0 {k : ℤ} (f : ModularForm Γ₀2 k) :
    qExpansion 1 ⇑(-f) = -qExpansion 1 f := by
  rw [FunLike.coe_neg, ModularForm.qExpansion_neg one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2) f]

private lemma exists_UBasisMod_span_aux (m : ℕ) : ∀ d k : ℕ, k + d = m + 1 →
    ∀ r : ModularForm Γ₀2 (2 + 4 * (m : ℤ)), (∀ j < k, (qExpansion 1 r).coeff j = 0) →
    ∃ c : ℕ → ℂ, r = ∑ j ∈ Finset.Ico k (m + 1), c j • UBasisMod m j := by
  intro d; induction d with
  | zero =>
    intro k hk r hr
    refine ⟨0, sturm_bound_Gamma0_two fun i hi ↦ ?_⟩
    have hst : (3 * (2 + 4 * (m : ℤ))).toNat / 12 = m := by
      have hpos : 0 ≤ 3 * (2 + 4 * (m : ℤ)) := by positivity
      have hto : ((3 * (2 + 4 * (m : ℤ))).toNat : ℤ) = 6 + 12 * (m : ℤ) := by
        rw [Int.toNat_of_nonneg hpos]; ring
      omega
    rw [hst] at hi
    rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, FunLike.coe_zero,
      UpperHalfPlane.qExpansion_zero, map_zero, hr i (by omega)]
  | succ d ih =>
    intro k hk r hr
    have hkm : k ≤ m := by omega
    set a : ℂ := (qExpansion 1 r).coeff k / 64 ^ k
    let r' : ModularForm Γ₀2 (2 + 4 * (m : ℤ)) := r - a • UBasisMod m k
    have hr' : ∀ j < k + 1, (qExpansion 1 r').coeff j = 0 := fun j hj ↦ by
      rw [show (⇑r' : ℍ → ℂ) = ⇑(r - a • UBasisMod m k) from rfl, qExpansion_sub_Gamma0,
        qExpansion_smul_Gamma0, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · rw [(qExpansion_UBasisMod_coeffs hkm).1 j hlt, hr j hlt, mul_zero, sub_zero]
      · have h64 : (64 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
        rw [(qExpansion_UBasisMod_coeffs hkm).2, div_mul_cancel₀ _ h64, sub_self]
    obtain ⟨c, hc⟩ := ih (k + 1) (by omega) r' hr'
    refine ⟨fun j ↦ if j = k then a else c j, ?_⟩
    have hsum : ∑ j ∈ Finset.Ico k (m + 1), (if j = k then a else c j) • UBasisMod m j =
        a • UBasisMod m k + ∑ j ∈ Finset.Ico (k + 1) (m + 1), c j • UBasisMod m j := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < m + 1),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_Ico] at hj; omega]
    rw [hsum, ← hc]; simp [r']

private lemma exists_UBasisMod_span {m : ℕ} (F : ModularForm Γ₀2 (2 + 4 * (m : ℤ)))
    (h0 : (qExpansion 1 F).coeff 0 = 0) :
    ∃ c : ℕ → ℂ, F = ∑ j ∈ Finset.Ico 1 (m + 1), c j • UBasisMod m j :=
  exists_UBasisMod_span_aux m m 1 (by omega) F fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    exact h0

private lemma M4Mod_decomp :
    M4Mod = (F4Coeff 1 / 64) • ModularForm.mcast (by decide : (2 + 4 * (3 : ℕ) : ℤ) = 14)
        (UBasisMod 3 1) -
      (F4Coeff 1 / 64) • ModularForm.mcast (by decide : (2 + 4 * (3 : ℕ) : ℤ) = 14)
        (UBasisMod 3 2) := by
  let M4' : ModularForm Γ₀2 (2 + 4 * (3 : ℕ)) := ModularForm.mcast (by decide) M4Mod
  obtain ⟨c, hc⟩ := exists_UBasisMod_span M4' (by
    rw [ModularForm.qExpansion_mcast, qExpansion_M4Mod_coeff_zero])
  have hsum3 : ∑ j ∈ Finset.Ico 1 (3 + 1), c j • UBasisMod 3 j =
      c 1 • UBasisMod 3 1 + c 2 • UBasisMod 3 2 + c 3 • UBasisMod 3 3 := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by decide : 1 < 4),
      Finset.sum_eq_sum_Ico_succ_bot (by decide : 2 < 4),
      Finset.sum_eq_sum_Ico_succ_bot (by decide : 3 < 4),
      Finset.Ico_self, Finset.sum_empty, add_zero, add_assoc]
  rw [hsum3] at hc
  have hu0 := qExpansion_UBasisMod_coeffs (m := 3) (k := 0) (by decide)
  have hu1 := qExpansion_UBasisMod_coeffs (m := 3) (k := 1) (by decide)
  have hu2 := qExpansion_UBasisMod_coeffs (m := 3) (k := 2) (by decide)
  have hu3 := qExpansion_UBasisMod_coeffs (m := 3) (k := 3) (by decide)
  have hqM1 := congrArg (fun f : ModularForm Γ₀2 (2 + 4 * (3 : ℕ)) ↦ (qExpansion 1 f).coeff 1) hc
  rw [ModularForm.qExpansion_mcast, qExpansion_M4Mod_coeff_one] at hqM1
  simp only [qExpansion_add_Gamma0, qExpansion_smul_Gamma0, map_add, PowerSeries.coeff_smul,
    smul_eq_mul, hu1.2, hu2.1 1 (by decide), hu3.1 1 (by decide)] at hqM1
  have hc1 : c 1 = F4Coeff 1 / 64 := by linear_combination -hqM1 / 64
  have hfr_M' : frickeSlash (2 + 4 * (3 : ℕ)) ⇑M4' = ⇑M4' := by
    simpa [M4'] using frickeSlash_fourteen_M4Mod
  have hfr : c 1 • UBasisMod 3 1 + c 2 • UBasisMod 3 2 + c 3 • UBasisMod 3 3 =
      -(c 1 • UBasisMod 3 2 + c 2 • UBasisMod 3 1 + c 3 • UBasisMod 3 0) := by
    apply DFunLike.coe_injective
    have hcoe : (⇑M4' : ℍ → ℂ) =
        fun τ ↦ c 1 * UBasisMod 3 1 τ + c 2 * UBasisMod 3 2 τ + c 3 * UBasisMod 3 3 τ := by
      ext τ; rw [hc]; simp
    calc ⇑(c 1 • UBasisMod 3 1 + c 2 • UBasisMod 3 2 + c 3 • UBasisMod 3 3)
        = ⇑M4' := congrArg DFunLike.coe hc.symm
      _ = frickeSlash (2 + 4 * (3 : ℕ)) ⇑M4' := hfr_M'.symm
      _ = -⇑(c 1 • UBasisMod 3 2 + c 2 • UBasisMod 3 1 + c 3 • UBasisMod 3 0) := by
          rw [hcoe, frickeSlash_add, frickeSlash_add, frickeSlash_smul, frickeSlash_smul,
            frickeSlash_smul]
          ext τ
          simp only [Pi.add_apply, Pi.neg_apply, add_apply, smul_apply, smul_eq_mul,
            congrFun (frickeSlash_UBasisMod (m := 3) (k := 1) (by decide)) τ,
            congrFun (frickeSlash_UBasisMod (m := 3) (k := 2) (by decide)) τ,
            congrFun (frickeSlash_UBasisMod (m := 3) (k := 3) (by decide)) τ]
          ring
  have hq0 := congrArg (fun f : ModularForm Γ₀2 (2 + 4 * (3 : ℕ)) ↦ (qExpansion 1 f).coeff 0) hfr
  simp only [qExpansion_neg_Gamma0, qExpansion_add_Gamma0, qExpansion_smul_Gamma0, map_neg, map_add,
    PowerSeries.coeff_smul, smul_eq_mul, hu0.2, hu1.1 0 (by decide), hu2.1 0 (by decide),
    hu3.1 0 (by decide), pow_zero] at hq0
  have hc3 : c 3 = 0 := by linear_combination hq0
  rw [hc3, zero_smul, add_zero] at hfr hc
  have hq1 := congrArg (fun f : ModularForm Γ₀2 (2 + 4 * (3 : ℕ)) ↦ (qExpansion 1 f).coeff 1) hfr
  simp only [qExpansion_neg_Gamma0, qExpansion_add_Gamma0, qExpansion_smul_Gamma0, map_neg, map_add,
    PowerSeries.coeff_smul, smul_eq_mul, hu1.2, hu2.1 1 (by decide), pow_one] at hq1
  have hc2 : c 2 = -c 1 := by linear_combination hq1 / 64
  ext τ
  have hτ := congrFun (congrArg DFunLike.coe hc) τ
  rw [hc2, hc1] at hτ
  simp only [M4', ModularForm.mcast_apply, sub_apply, add_apply, smul_apply, smul_eq_mul] at hτ ⊢
  linear_combination hτ

theorem M4Mod_eq (τ : ℍ) :
    M4Mod τ = (F4Coeff 1 / 64) * TcalFun τ * uFun τ * (1 - uFun τ) * HFun τ ^ 8 := by
  have h := congrFun (congrArg DFunLike.coe M4Mod_decomp) τ
  simp only [sub_apply, smul_apply, smul_eq_mul, ModularForm.mcast_apply,
    UBasisMod_apply (m := 3) (k := 1) (by decide),
    UBasisMod_apply (m := 3) (k := 2) (by decide)] at h
  rw [h, TcalFun_def]; ring

theorem F4Form_eq_rational_shape {τ : ℍ} (hτ : uFun τ ≠ -1) :
    F4Form τ = (F4Coeff 1 / 64) * TcalFun τ * uFun τ * (1 - uFun τ) / (1 + uFun τ) ^ 2 := by
  have h := M4Mod_eq τ; rw [M4Mod_apply] at h
  have hu : (1 + uFun τ) ^ 2 ≠ 0 := pow_ne_zero 2 (fun h0 ↦ hτ (by linear_combination h0))
  rw [eq_div_iff hu]
  exact mul_left_cancel₀ (pow_ne_zero 8 (HFun_ne_zero τ)) (by linear_combination h)

/-- Weight-four rational identification `F_{-4, 2}(τ) = c_{F_{-4, 2}}(1) C₆_b(τ)` away from
poles `u(τ) = -1`. -/
theorem F4Form_eq_F4Coeff_one_mul_C6bFun {τ : ℍ} (hτ : uFun τ ≠ -1) :
    F4Form τ = F4Coeff 1 * C6bFun τ := by
  rw [F4Form_eq_rational_shape hτ, C6bFun_eq_collapse, uFun_def]; ring

theorem M8Mod_sturm_shape : ∃ b : ℂ, ∀ τ : ℍ,
    M8Mod τ = TcalFun τ * uFun τ *
      (F8Coeff 1 / 64 + b * uFun τ + (F8Coeff 1 / 64) * uFun τ ^ 2) * HFun τ ^ 12 := by
  let M8' : ModularForm Γ₀2 (2 + 4 * (4 : ℕ)) := ModularForm.mcast (by decide) M8Mod
  obtain ⟨c, hc⟩ := exists_UBasisMod_span M8' (by
    rw [ModularForm.qExpansion_mcast, qExpansion_M8Mod_coeff_zero])
  have hsum4 : ∑ j ∈ Finset.Ico 1 (4 + 1), c j • UBasisMod 4 j =
      c 1 • UBasisMod 4 1 + c 2 • UBasisMod 4 2 +
        c 3 • UBasisMod 4 3 + c 4 • UBasisMod 4 4 := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by decide : 1 < 5),
      Finset.sum_eq_sum_Ico_succ_bot (by decide : 2 < 5),
      Finset.sum_eq_sum_Ico_succ_bot (by decide : 3 < 5),
      Finset.sum_eq_sum_Ico_succ_bot (by decide : 4 < 5),
      Finset.Ico_self, Finset.sum_empty, add_zero]; ac_rfl
  rw [hsum4] at hc
  have hu0 := qExpansion_UBasisMod_coeffs (m := 4) (k := 0) (by decide)
  have hu1 := qExpansion_UBasisMod_coeffs (m := 4) (k := 1) (by decide)
  have hu2 := qExpansion_UBasisMod_coeffs (m := 4) (k := 2) (by decide)
  have hu3 := qExpansion_UBasisMod_coeffs (m := 4) (k := 3) (by decide)
  have hu4 := qExpansion_UBasisMod_coeffs (m := 4) (k := 4) (by decide)
  have hqM1 := congrArg (fun f : ModularForm Γ₀2 (2 + 4 * (4 : ℕ)) ↦ (qExpansion 1 f).coeff 1) hc
  rw [ModularForm.qExpansion_mcast, qExpansion_M8Mod_coeff_one] at hqM1
  simp only [qExpansion_add_Gamma0, qExpansion_smul_Gamma0, map_add, PowerSeries.coeff_smul,
    smul_eq_mul, hu1.2, hu2.1 1 (by decide), hu3.1 1 (by decide), hu4.1 1 (by decide)] at hqM1
  have hc1 : c 1 = F8Coeff 1 / 64 := by linear_combination -hqM1 / 64
  have hfr_M' : frickeSlash (2 + 4 * (4 : ℕ)) ⇑M8' = -⇑M8' := by
    simpa [M8'] using frickeSlash_eighteen_M8Mod
  have hfr : c 1 • UBasisMod 4 1 + c 2 • UBasisMod 4 2 +
      c 3 • UBasisMod 4 3 + c 4 • UBasisMod 4 4 =
      c 1 • UBasisMod 4 3 + c 2 • UBasisMod 4 2 +
        c 3 • UBasisMod 4 1 + c 4 • UBasisMod 4 0 := by
    apply DFunLike.coe_injective; apply neg_injective
    have hcoe : (⇑M8' : ℍ → ℂ) = fun τ ↦ c 1 * UBasisMod 4 1 τ + c 2 * UBasisMod 4 2 τ +
        c 3 * UBasisMod 4 3 τ + c 4 * UBasisMod 4 4 τ := by
      ext τ; rw [hc]; simp
    calc -⇑(c 1 • UBasisMod 4 1 + c 2 • UBasisMod 4 2 +
          c 3 • UBasisMod 4 3 + c 4 • UBasisMod 4 4)
        = -⇑M8' := congrArg (fun f : ℍ → ℂ ↦ -f) (congrArg DFunLike.coe hc.symm)
      _ = frickeSlash (2 + 4 * (4 : ℕ)) ⇑M8' := hfr_M'.symm
      _ = -⇑(c 1 • UBasisMod 4 3 + c 2 • UBasisMod 4 2 +
          c 3 • UBasisMod 4 1 + c 4 • UBasisMod 4 0) := by
          rw [hcoe, frickeSlash_add, frickeSlash_add, frickeSlash_add, frickeSlash_smul,
            frickeSlash_smul, frickeSlash_smul, frickeSlash_smul]
          ext τ
          simp only [Pi.add_apply, Pi.neg_apply, add_apply, smul_apply, smul_eq_mul,
            congrFun (frickeSlash_UBasisMod (m := 4) (k := 1) (by decide)) τ,
            congrFun (frickeSlash_UBasisMod (m := 4) (k := 2) (by decide)) τ,
            congrFun (frickeSlash_UBasisMod (m := 4) (k := 3) (by decide)) τ,
            congrFun (frickeSlash_UBasisMod (m := 4) (k := 4) (by decide)) τ]
          ring
  have hq0 := congrArg (fun f : ModularForm Γ₀2 (2 + 4 * (4 : ℕ)) ↦ (qExpansion 1 f).coeff 0) hfr
  simp only [qExpansion_add_Gamma0, qExpansion_smul_Gamma0, map_add, PowerSeries.coeff_smul,
    smul_eq_mul, hu0.2, hu1.1 0 (by decide), hu2.1 0 (by decide), hu3.1 0 (by decide),
    hu4.1 0 (by decide), pow_zero] at hq0
  have hc4 : c 4 = 0 := by linear_combination -hq0
  rw [hc4, zero_smul, add_zero] at hfr hc
  have hq1 := congrArg (fun f : ModularForm Γ₀2 (2 + 4 * (4 : ℕ)) ↦ (qExpansion 1 f).coeff 1) hfr
  simp only [qExpansion_add_Gamma0, qExpansion_smul_Gamma0, map_add, PowerSeries.coeff_smul,
    smul_eq_mul, hu1.2, hu2.1 1 (by decide), hu3.1 1 (by decide), pow_one] at hq1
  have hc3 : c 3 = c 1 := by linear_combination -hq1 / 64
  refine ⟨c 2, fun τ ↦ ?_⟩
  have hτ := congrFun (congrArg DFunLike.coe hc) τ
  rw [hc3, hc1] at hτ
  simp only [M8', ModularForm.mcast_apply, add_apply, smul_apply, smul_eq_mul,
    UBasisMod_apply (m := 4) (k := 1) (by decide),
    UBasisMod_apply (m := 4) (k := 2) (by decide),
    UBasisMod_apply (m := 4) (k := 3) (by decide)] at hτ
  rw [hτ, TcalFun_def]; ring

/-- Local triple-pole residue constraint `2 a + b = -32` at `α₈ = i / √2`. -/
theorem M8Mod_local_residue_eq {b : ℂ} (hb : ∀ τ : ℍ,
    M8Mod τ = TcalFun τ * uFun τ *
      (F8Coeff 1 / 64 + b * uFun τ + (F8Coeff 1 / 64) * uFun τ ^ 2) * HFun τ ^ 12) :
    2 * (F8Coeff 1 / 64) + b = -32 := by
  have h := (M8Mod_alpha8.symm).trans (hb alpha8)
  rw [uFun_alpha8, TcalFun_alpha8_eq] at h
  have h' : (HFun alpha8 ^ 12 * JFun alpha8 ^ 3) * (-16 : ℂ) =
      (HFun alpha8 ^ 12 * JFun alpha8 ^ 3) * ((2 * (F8Coeff 1 / 64) + b) / 2) := by
    linear_combination h
  have h2 := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 12 (HFun_ne_zero alpha8))
    (pow_ne_zero 3 JFun_alpha8_ne_zero)) h'
  linear_combination -2 * h2

theorem M8Mod_eq (τ : ℍ) :
    M8Mod τ = TcalFun τ * uFun τ *
      (F8Coeff 1 / 64 + (-32 - F8Coeff 1 / 32) * uFun τ + (F8Coeff 1 / 64) * uFun τ ^ 2) *
      HFun τ ^ 12 := by
  obtain ⟨b, hb⟩ := M8Mod_sturm_shape
  have hb_eq : b = -32 - F8Coeff 1 / 32 := by linear_combination M8Mod_local_residue_eq hb
  rw [hb τ, hb_eq]

theorem F8Form_eq_rational_shape {τ : ℍ} (hτ : uFun τ ≠ 1) :
    F8Form τ = TcalFun τ * uFun τ *
      (F8Coeff 1 / 64 + (-32 - F8Coeff 1 / 32) * uFun τ + (F8Coeff 1 / 64) * uFun τ ^ 2) /
      (1 - uFun τ) ^ 3 := by
  have h := M8Mod_eq τ; rw [M8Mod_apply_of_uFun_ne_one hτ] at h
  have hu : (1 - uFun τ) ^ 3 ≠ 0 := pow_ne_zero 3 (fun h0 ↦ hτ (by linear_combination -h0))
  rw [eq_div_iff hu]
  exact mul_left_cancel₀ (pow_ne_zero 12 (HFun_ne_zero τ)) (by linear_combination h)

/-- Conditional identification `F_{-8, 0}(τ) = -64 C₆ₐ(τ)` away from poles `u(τ) = 1`, once
`c_{F_{-8, 0}}(1) = -320`. -/
theorem F8Form_eq_neg_sixtyFour_C6aFun_of_first_coeff (h1 : F8Coeff 1 = -320) {τ : ℍ}
    (hτ : uFun τ ≠ 1) : F8Form τ = -64 * C6aFun τ := by
  rw [F8Form_eq_rational_shape hτ, C6aFun_eq_collapse, h1, uFun_def]; ring

private lemma eventually_uFun_invQParam_norm_lt_half :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖uFun (ofComplex (Periodic.invQParam 1 q))‖ < 1 / 2 := by
  have hu_an : AnalyticAt ℂ (cuspFunction 1 uFun) 0 := by
    have hsm : uFun = (64 : ℂ) • tFun := funext fun τ ↦ by simp [uFun_def]
    rw [hsm, UpperHalfPlane.cuspFunction_smul analyticAt_cuspFunction_tFun.continuousAt]
    exact analyticAt_const.mul analyticAt_cuspFunction_tFun
  have hu0 : cuspFunction 1 uFun 0 = 0 := by
    have h0 := congrArg (PowerSeries.coeff 0) qExpansion_uFun_eq_map
    rw [UpperHalfPlane.qExpansion_coeff, PowerSeries.coeff_map] at h0
    simpa [-PowerSeries.coeff_zero_eq_constantCoeff] using h0
  have hev : ∀ᶠ q in 𝓝 (0 : ℂ), ‖cuspFunction 1 uFun q‖ < 1 / 2 := by
    have ht : Tendsto (cuspFunction 1 uFun) (𝓝 0) (𝓝 0) := by
      simpa [hu0] using hu_an.continuousAt.tendsto
    simpa [Metric.mem_ball, dist_zero_right] using
      ht.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with q hq hqn
  rwa [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (Set.mem_compl_singleton_iff.mp hq)] at hqn

theorem F8Coeff_eq_neg_sixtyFour_c6aCoeff_of_first_coeff (h1 : F8Coeff 1 = -320) {n : ℕ}
    (_hn : 1 ≤ n) : F8Coeff n = -64 * c6aCoeff n := by
  have hq : qExpansion 1 F8Form = (-64 : ℂ) • qExpansion 1 C6aFun := by
    rw [← qExpansion_smul analyticAt_cuspFunction_C6aFun (-64 : ℂ)]
    refine TauCeti.UpperHalfPlane.qExpansion_congr ?_
    filter_upwards [self_mem_nhdsWithin, eventually_uFun_invQParam_norm_lt_half] with q hq hlt
    have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
    have hu1 : uFun (ofComplex (Periodic.invQParam 1 q)) ≠ 1 := fun heq ↦ by
      rw [heq, norm_one] at hlt; norm_num at hlt
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0,
      TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, Pi.smul_apply, smul_eq_mul]
    exact F8Form_eq_neg_sixtyFour_C6aFun_of_first_coeff h1 hu1
  have hn := congrArg (PowerSeries.coeff n) hq
  rw [PowerSeries.coeff_smul, smul_eq_mul, qExpansion_F8Form_coeff, ← c6aCoeff_def] at hn
  exact hn

theorem F4Coeff_eq_F4Coeff_one_mul_c6bCoeff {n : ℕ} (_hn : 1 ≤ n) :
    F4Coeff n = F4Coeff 1 * c6bCoeff n := by
  have hq : qExpansion 1 F4Form = F4Coeff 1 • qExpansion 1 C6bFun := by
    rw [← qExpansion_smul analyticAt_cuspFunction_C6bFun (F4Coeff 1)]
    refine TauCeti.UpperHalfPlane.qExpansion_congr ?_
    filter_upwards [self_mem_nhdsWithin, eventually_uFun_invQParam_norm_lt_half] with q hq hlt
    have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
    have hu1 : uFun (ofComplex (Periodic.invQParam 1 q)) ≠ -1 := fun heq ↦ by
      rw [heq, norm_neg, norm_one] at hlt; norm_num at hlt
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0,
      TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, Pi.smul_apply, smul_eq_mul]
    exact F4Form_eq_F4Coeff_one_mul_C6bFun hu1
  have hn := congrArg (PowerSeries.coeff n) hq
  rw [PowerSeries.coeff_smul, smul_eq_mul, qExpansion_F4Form_coeff, ← c6bCoeff_def] at hn
  exact hn

end

end Papers.arxiv_2607_19427


