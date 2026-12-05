module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, "A Modular Form Proof of
   the Irrationality of $ζ\left(3\right)$", arXiv:2607.17123, https://arxiv.org/abs/2607.17123.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Papers.arxiv_2607_17123.EichlerFricke
public import Papers.arxiv_2607_17123.ModularFunctions
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Basic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Independence

import PaperLib.NumberTheory.LSeries.Classical
import PaperLib.NumberTheory.ModularForms.QuasiModular
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.LevelRaise
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Apéry's Modular Forms $F$, $E$, $f$, and $H$ on $\Gamma_0(6)$

This module formalizes the explicit weight-$4$ modular form $F$, weight-$2$ modular form $E$,
Eichler integral $f$, and Fricke-invariant function $H$ appearing in Section 5 of Pang Ern Thang's
*A Modular Form Proof of the Irrationality of $\zeta(3)$*.

## Source correspondence

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 5, Proof of Apéry's theorem (lines 715–738):
  - `aperyF`, `forty_smul_aperyF`, `aperyF_apply`, `aperyFCoeff`, `qExpansion_aperyF_coeff`,
    `aperyF_eq_fourierSeriesF`, `fourierSeriesF_aperyFCoeff_summable`, `aperyF_fricke6`.
  - `aperyE`, `twentyFour_smul_aperyE`, `aperyE_apply`, `aperyECoeff`, `aperyESeriesZ`,
    `qExpansion_aperyE_eq`, `aperyE_fricke6`, `aperyE_ne_zero`, `aperyE_conj_neg`,
    `aperyE_periodic`.
  - `aperyLFactor`, `eichlerL_aperyF_eq`, `eichlerL_aperyF_three`, `eichlerL_aperyF_two`.
  - `aperyEichlerF`, `aperyH`, `aperyEichlerF_eq_eichlerSeries`, `aperyEichlerF_eq_tsum`,
    `eichler_fricke_aperyEichlerF`, `aperyH_fricke6`, `aperyEichlerF_periodic`, `aperyH_periodic`,
    `aperyEichlerF_mdifferentiable`, `aperyH_mdifferentiable`,
    `iterate_normalizedDeriv_aperyEichlerF`, `aperyH_conj_neg`,
    `aperyF_slash_cuspHalfSL_tendsto_const`.

## Formalization notes

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2 (line 719): the paper asserts that $F$ belongs
  to $S_4(\Gamma_1(6))$. Under standard Lean axioms only, we compute all four cusp constant terms
  of `aperyF` on $\Gamma_0(6)$ (`constantTermAt_one_aperyF = 0`, `constantTermAt_S_aperyF = 0`,
  `constantTermAt_cuspHalfSL_aperyF = -2 / 3`, `constantTermAt_cuspThirdSL_aperyF = 3 / 2`) and
  disprove cuspidality on both $\Gamma_0(6)$ (`aperyF_not_mem_cuspFormSubmodule_Gamma0`) and
  $\Gamma_1(6)$ (`aperyFGamma1_not_cuspForm`). Vanishing at $\infty$ and $0$ suffices for the
  entire continuation and Fricke relation of $L(F, s)$ and $f(\tau)$.
-/

public noncomputable section

open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup OnePoint
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.sigma ConjAct Derivative Manifold MatrixGroups ModularForm
open scoped Pointwise Real Topology

namespace Papers.arxiv_2607_17123

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun n := n - 1
  left_inv n := Nat.add_sub_cancel n 1
  right_inv n := PNat.eq (Nat.sub_add_cancel n.pos)

private lemma natEquivPNat_coe (n : ℕ) : (natEquivPNat n : ℕ) = n + 1 := (rfl)

private lemma im_neg_conj_pos (τ : ℍ) : 0 < (-starRingEnd ℂ (τ : ℂ)).im := by
  simpa using τ.im_pos

private lemma coe_ofComplex_neg_conj (τ : ℍ) :
    (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ)) : ℂ) = -starRingEnd ℂ (τ : ℂ) := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_neg_conj_pos τ), UpperHalfPlane.coe_mk]

private lemma qParam_one_neg_conj (τ : ℍ) :
    Function.Periodic.qParam 1 (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ))) =
      starRingEnd ℂ (Function.Periodic.qParam 1 τ) := by
  simp only [Function.Periodic.qParam, coe_ofComplex_neg_conj, Complex.ofReal_one, div_one]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-! ### 1. The Weight-$4$ Modular Form $F$ on $\Gamma_0(6)$ -/

private lemma le_conjAct_scaleGL_gamma0_1 {d : ℕ} [NeZero d] (hd : d * 1 ∣ 6) :
    ((Gamma0 6).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • ((Gamma0 1).map (mapGL ℝ)) :=
  TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd hd

private def E₄At1 : ModularForm ((Gamma0 1).map (mapGL ℝ)) 4 :=
  ModularForm.E₄.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma0 1))

private lemma coe_E₄At1 : ⇑E₄At1 = ⇑ModularForm.E₄ := (rfl)

/-- The weight-$4$ modular form $F$ on $\Gamma_0(6)$ defined by
$40 F(\tau) = E_4(\tau) - 36 E_4(6\tau) - 28 E_4(2\tau) + 63 E_4(3\tau)$. -/
def aperyF : ModularForm ((Gamma0 6).map (mapGL ℝ)) 4 :=
  (1 / 40 : ℂ) •
    (TauCeti.ModularForm.levelRaise 1 (le_conjAct_scaleGL_gamma0_1 ⟨6, rfl⟩) E₄At1 -
      (36 : ℂ) •
        TauCeti.ModularForm.levelRaise 6 (le_conjAct_scaleGL_gamma0_1 ⟨1, rfl⟩) E₄At1 -
      (28 : ℂ) •
        TauCeti.ModularForm.levelRaise 2 (le_conjAct_scaleGL_gamma0_1 ⟨3, rfl⟩) E₄At1 +
      (63 : ℂ) •
        TauCeti.ModularForm.levelRaise 3 (le_conjAct_scaleGL_gamma0_1 ⟨2, rfl⟩) E₄At1)

/-- Explicit relation for `40 • aperyF` in terms of `TauCeti.ModularForm.levelRaise`. -/
theorem forty_smul_aperyF :
    (40 : ℂ) • aperyF =
      TauCeti.ModularForm.levelRaise 1
          (TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd (M := 1) (d := 1) (N := 6) ⟨6, rfl⟩)
          (ModularForm.E₄.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma0 1))) -
        (36 : ℂ) •
          TauCeti.ModularForm.levelRaise 6
            (TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd (M := 1) (d := 6) (N := 6) ⟨1, rfl⟩)
            (ModularForm.E₄.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma0 1))) -
        (28 : ℂ) •
          TauCeti.ModularForm.levelRaise 2
            (TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd (M := 1) (d := 2) (N := 6) ⟨3, rfl⟩)
            (ModularForm.E₄.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma0 1))) +
        (63 : ℂ) •
          TauCeti.ModularForm.levelRaise 3
            (TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd (M := 1) (d := 3) (N := 6) ⟨2, rfl⟩)
            (ModularForm.E₄.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma0 1))) := by
  dsimp only [aperyF, E₄At1]
  rw [smul_smul, show (40 : ℂ) * (1 / 40 : ℂ) = 1 by norm_num, one_smul]

/-- Pointwise evaluation formula for `aperyF`. -/
theorem aperyF_apply (τ : ℍ) :
    aperyF τ =
      (1 / 40 : ℂ) *
        (ModularForm.E₄ τ - 36 * ModularForm.E₄ (TauCeti.scaleGL 6 • τ) -
          28 * ModularForm.E₄ (TauCeti.scaleGL 2 • τ) +
          63 * ModularForm.E₄ (TauCeti.scaleGL 3 • τ)) := by
  dsimp only [aperyF]
  simp only [FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul, TauCeti.ModularForm.levelRaise_apply,
    TauCeti.scaleGL_one, one_smul, coe_E₄At1]

/-- Integer `q`-expansion coefficients `a_n` of `aperyF`. -/
def aperyFCoeff (n : ℕ) : ℤ :=
  if n = 0 then 0
  else
    6 *
      ((σ 3 n : ℤ) - (if 6 ∣ n then 36 * (σ 3 (n / 6) : ℤ) else 0) -
        (if 2 ∣ n then 28 * (σ 3 (n / 2) : ℤ) else 0) +
        (if 3 ∣ n then 63 * (σ 3 (n / 3) : ℤ) else 0))

theorem aperyFCoeff_def :
    aperyFCoeff = fun n : ℕ ↦
      if n = 0 then 0
      else
        6 *
          ((σ 3 n : ℤ) - (if 6 ∣ n then 36 * (σ 3 (n / 6) : ℤ) else 0) -
            (if 2 ∣ n then 28 * (σ 3 (n / 2) : ℤ) else 0) +
            (if 3 ∣ n then 63 * (σ 3 (n / 3) : ℤ) else 0)) := (rfl)

@[simp]
theorem aperyFCoeff_zero : aperyFCoeff 0 = 0 := by simp [aperyFCoeff]

@[simp]
theorem aperyFCoeff_one : aperyFCoeff 1 = 6 := by decide

private lemma qExpansion_E₄At1_coeff (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 E₄At1).coeff n =
      if n = 0 then 1 else 240 * (σ 3 n : ℂ) := by
  have hcoe : (UpperHalfPlane.qExpansion 1 E₄At1) = UpperHalfPlane.qExpansion 1 ModularForm.E₄ :=
    rfl
  rw [hcoe]
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [ModularForm.E₄] using
      EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by decide) (by decide)
  · simp [hn, TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero hn]

private lemma qExpansion_E₄_levelRaise_coeff (d : ℕ) [NeZero d]
    (h : ((Gamma0 6).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • ((Gamma0 1).map (mapGL ℝ))) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (TauCeti.ModularForm.levelRaise d h E₄At1)).coeff n =
      if d ∣ n then (if n = 0 then 1 else 240 * (σ 3 (n / d) : ℂ)) else 0 := by
  rw [TauCeti.ModularForm.qExpansion_levelRaise_coeff
    (TauCeti.one_mem_strictPeriods_Gamma0_map 1)]
  by_cases hdn : d ∣ n
  · simp only [hdn, ↓reduceIte, qExpansion_E₄At1_coeff]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hnd : n / d ≠ 0 := by
        intro h0
        exact hn (by simpa [h0] using (Nat.div_mul_cancel hdn).symm)
      simp [hn, hnd]
  · simp [hdn]

/-- The `n`-th `q`-expansion coefficient of `aperyF` is `(aperyFCoeff n : ℂ)`. -/
@[simp]
theorem qExpansion_aperyF_coeff (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 aperyF).coeff n = (aperyFCoeff n : ℂ) := by
  have hq : ∀ x : ModularForm ((Gamma0 6).map (mapGL ℝ)) 4,
      UpperHalfPlane.qExpansion 1 x = ModularForm.qExpansionAt 1 x := fun x ↦ by
    rw [ModularForm.qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0 6]
  have hexp : UpperHalfPlane.qExpansion 1 aperyF =
      (1 / 40 : ℂ) •
        (UpperHalfPlane.qExpansion 1
            (TauCeti.ModularForm.levelRaise 1 (le_conjAct_scaleGL_gamma0_1 ⟨6, rfl⟩) E₄At1) -
          (36 : ℂ) • UpperHalfPlane.qExpansion 1
            (TauCeti.ModularForm.levelRaise 6 (le_conjAct_scaleGL_gamma0_1 ⟨1, rfl⟩) E₄At1) -
          (28 : ℂ) • UpperHalfPlane.qExpansion 1
            (TauCeti.ModularForm.levelRaise 2 (le_conjAct_scaleGL_gamma0_1 ⟨3, rfl⟩) E₄At1) +
          (63 : ℂ) • UpperHalfPlane.qExpansion 1
            (TauCeti.ModularForm.levelRaise 3 (le_conjAct_scaleGL_gamma0_1 ⟨2, rfl⟩) E₄At1)) := by
    rw [hq]
    dsimp only [aperyF]
    rw [_root_.map_smul, map_add, map_sub, map_sub, _root_.map_smul, _root_.map_smul,
      _root_.map_smul, ← hq, ← hq, ← hq, ← hq]
  rw [hexp]
  simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
    qExpansion_E₄_levelRaise_coeff]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [aperyFCoeff]
    norm_num
  · simp only [one_dvd, ↓reduceIte, Nat.div_one, hn, aperyFCoeff]
    push_cast
    split_ifs <;> ring

theorem qExpansion_aperyF_coeff_zero : (UpperHalfPlane.qExpansion 1 aperyF).coeff 0 = 0 := by
  simp

theorem qExpansion_aperyF_coeff_one : (UpperHalfPlane.qExpansion 1 aperyF).coeff 1 = 6 := by
  simp

/-- `aperyF` equals the `fourierSeriesF` of its integer `q`-expansion coefficients `aperyFCoeff`. -/
theorem aperyF_eq_fourierSeriesF (τ : ℍ) :
    aperyF τ = fourierSeriesF (fun n ↦ (aperyFCoeff n : ℂ)) τ := by
  have hsum := ModularForm.hasSum_qExpansion aperyF one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 6) τ
  have hsum1 : HasSum
      (fun m : ℕ ↦ (aperyFCoeff (m + 1) : ℂ) * Function.Periodic.qParam 1 τ ^ (m + 1))
      (aperyF τ) := by
    have h' := (hasSum_nat_add_iff' 1).mpr hsum
    simpa [qExpansion_aperyF_coeff, aperyFCoeff_zero] using h'
  have hpnat : HasSum
      (fun n : ℕ+ ↦ (aperyFCoeff n : ℂ) * Function.Periodic.qParam 1 τ ^ (n : ℕ))
      (aperyF τ) :=
    natEquivPNat.hasSum_iff.mp hsum1
  rw [fourierSeriesF_apply, hpnat.tsum_eq]

/-- The `q`-series of `aperyF` converges on the open unit disk `‖q‖ < 1`. -/
theorem fourierSeriesF_aperyFCoeff_summable :
    ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ+ ↦ (aperyFCoeff n : ℂ) * q ^ (n : ℕ)) := by
  intro q hq
  have h1 : (1 : ℝ) ∈ ((Gamma0 6).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma0_map 6
  have hs := (UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex aperyF h1)
    (ModularFormClass.holo aperyF) (ModularFormClass.bdd_at_infty aperyF) hq).summable
  have hs' : Summable (fun m : ℕ ↦ (aperyFCoeff m : ℂ) * q ^ m) := by
    refine hs.congr fun m ↦ ?_
    simp [qExpansion_aperyF_coeff, smul_eq_mul]
  exact hs'.comp_injective PNat.coe_injective

private lemma E₄_S_smul (w : ℍ) :
    ModularForm.E₄ (ModularGroup.S • w) = (w : ℂ) ^ 4 * ModularForm.E₄ w := by
  have hslash := congrFun (SlashInvariantFormClass.slash_action_eq ModularForm.E₄
    (mapGL ℝ ModularGroup.S) ⟨ModularGroup.S, rfl⟩) w
  have hgl : mapGL ℝ ModularGroup.S = (ModularGroup.S : GL (Fin 2) ℝ) :=
    Units.ext (Matrix.ext fun i j ↦ by simp)
  rw [hgl, ← ModularForm.SL_slash, ModularForm.SL_slash_apply] at hslash
  have hden : UpperHalfPlane.denom ModularGroup.S w = (w : ℂ) := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  rw [hden] at hslash
  have hz := congrArg (· * (w : ℂ) ^ (4 : ℤ)) hslash
  have hpow : (w : ℂ) ^ (-4 : ℤ) * (w : ℂ) ^ (4 : ℤ) = 1 := by
    rw [← zpow_add₀ w.ne_zero, neg_add_cancel, zpow_zero]
  rw [mul_assoc, hpow, mul_one, mul_comm] at hz
  simpa using hz

private lemma coe_S_smul (w : ℍ) : ((ModularGroup.S • w : ℍ) : ℂ) = -1 / (w : ℂ) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp [ModularGroup.coe_S]

private lemma scaleGL_smul_fricke6 (d : ℕ) [NeZero d] (q : ℕ) [NeZero q] (hdq : d * q = 6)
    (τ : ℍ) :
    TauCeti.scaleGL d • fricke6 τ = ModularGroup.S • (TauCeti.scaleGL q • τ) := by
  apply UpperHalfPlane.ext
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h6 : (d : ℂ) * (q : ℂ) = 6 := by exact_mod_cast hdq
  rw [TauCeti.coe_scaleGL_smul, coe_fricke6, coe_S_smul, TauCeti.coe_scaleGL_smul]
  field_simp [hd, hq, τ.ne_zero]
  rw [← h6]

private lemma fricke6_eq_S_smul_scaleGL6 (τ : ℍ) :
    fricke6 τ = ModularGroup.S • (TauCeti.scaleGL 6 • τ) := by
  simpa using scaleGL_smul_fricke6 1 6 (by decide) τ

/-- Fricke transformation law `aperyF (-1 / (6 * τ)) = -36 * τ ^ 4 * aperyF τ`. -/
theorem aperyF_fricke6 (τ : ℍ) :
    aperyF (fricke6 τ) = -36 * (τ : ℂ) ^ 4 * aperyF τ := by
  rw [aperyF_apply, aperyF_apply]
  nth_rw 1 [fricke6_eq_S_smul_scaleGL6 τ]
  rw [scaleGL_smul_fricke6 6 1 (by decide) τ,
    scaleGL_smul_fricke6 2 3 (by decide) τ,
    scaleGL_smul_fricke6 3 2 (by decide) τ,
    E₄_S_smul, E₄_S_smul, E₄_S_smul, E₄_S_smul]
  simp only [TauCeti.coe_scaleGL_smul, TauCeti.scaleGL_one, one_smul]
  ring

/-! ### 2. Non-Cuspidality of $F$ (`main__2_.tex:719`) -/

private lemma constantTermAt_E₄At1 (δ : SL(2, ℤ)) : ModularForm.constantTermAt δ E₄At1 = 1 := by
  have hmem : mapGL ℝ δ ∈ (Gamma0 1).map (mapGL ℝ) := by
    refine Subgroup.mem_map_of_mem _ ?_
    rw [CongruenceSubgroup.Gamma0_one_top]
    trivial
  have hm := ModularForm.constantTermAt_mul_left hmem 1 E₄At1
  rw [mul_one] at hm
  rw [hm, ModularForm.constantTermAt_eq_coeff_zero_qExpansionAt, ModularForm.qExpansionAt_one,
    CongruenceSubgroup.strictWidthInfty_Gamma0 1, qExpansion_E₄At1_coeff]
  simp

private lemma constantTermAt_E₄_levelRaise (d : ℕ) [NeZero d] (hd : d * 1 ∣ 6) (γ : SL(2, ℤ)) :
    ModularForm.constantTermAt γ
        (TauCeti.ModularForm.levelRaise d (le_conjAct_scaleGL_gamma0_1 hd) E₄At1) =
      ((Int.gcd (γ 1 0) d : ℂ) / d) ^ 4 := by
  obtain ⟨δ, _, _, hct⟩ := ModularForm.exists_constantTermAt_levelRaise E₄At1
    (le_conjAct_scaleGL_gamma0_1 hd) γ
  rw [hct, constantTermAt_E₄At1 δ, mul_one]
  norm_cast

private lemma constantTermAt_aperyF_formula (γ : SL(2, ℤ)) :
    ModularForm.constantTermAt γ aperyF =
      (1 / 40 : ℂ) *
        (((Int.gcd (γ 1 0) 1 : ℂ) / 1) ^ 4 -
          36 * ((Int.gcd (γ 1 0) 6 : ℂ) / 6) ^ 4 -
          28 * ((Int.gcd (γ 1 0) 2 : ℂ) / 2) ^ 4 +
          63 * ((Int.gcd (γ 1 0) 3 : ℂ) / 3) ^ 4) := by
  dsimp only [aperyF]
  rw [_root_.map_smul, map_add, map_sub, map_sub, _root_.map_smul, _root_.map_smul,
    _root_.map_smul,
    constantTermAt_E₄_levelRaise 1 ⟨6, rfl⟩ γ,
    constantTermAt_E₄_levelRaise 6 ⟨1, rfl⟩ γ,
    constantTermAt_E₄_levelRaise 2 ⟨3, rfl⟩ γ,
    constantTermAt_E₄_levelRaise 3 ⟨2, rfl⟩ γ]
  simp only [smul_eq_mul]
  norm_num

/-- Constant term of `aperyF` at the cusp `∞` (`1`) is `0`. -/
theorem constantTermAt_one_aperyF : ModularForm.constantTermAt 1 aperyF = 0 := by
  rw [constantTermAt_aperyF_formula]
  have h10 : ((1 : SL(2, ℤ)) 1 0 : ℤ) = 0 := by simp
  rw [h10]
  norm_num

/-- Constant term of `aperyF` at the cusp `0` (`ModularGroup.S`) is `0`. -/
theorem constantTermAt_S_aperyF : ModularForm.constantTermAt ModularGroup.S aperyF = 0 := by
  rw [constantTermAt_aperyF_formula]
  have hS : (ModularGroup.S 1 0 : ℤ) = 1 := by simp [ModularGroup.coe_S]
  rw [hS]
  norm_num

/-- Constant term of `aperyF` at the cusp `1/2` (`cuspHalfSL`) is `-2 / 3`. -/
theorem constantTermAt_cuspHalfSL_aperyF :
    ModularForm.constantTermAt cuspHalfSL aperyF = -2 / 3 := by
  rw [constantTermAt_aperyF_formula]
  have hH : (cuspHalfSL 1 0 : ℤ) = 2 := by simp
  rw [hH]
  norm_num

/-- Constant term of `aperyF` at the cusp `1/3` (`cuspThirdSL`) is `3 / 2`. -/
theorem constantTermAt_cuspThirdSL_aperyF :
    ModularForm.constantTermAt cuspThirdSL aperyF = 3 / 2 := by
  rw [constantTermAt_aperyF_formula]
  have hT : (cuspThirdSL 1 0 : ℤ) = 3 := by simp
  rw [hT]
  norm_num

/-- At `main__2_.tex:719`, `aperyF` is NOT a cusp form for `Γ₀(6)`. -/
theorem aperyF_not_mem_cuspFormSubmodule_Gamma0 :
    aperyF ∉ ModularForm.cuspFormSubmodule ((Gamma0 6).map (mapGL ℝ)) 4 := by
  rw [ModularForm.mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
  intro h
  have h0 := h cuspHalfSL
  rw [constantTermAt_cuspHalfSL_aperyF] at h0
  norm_num at h0

/-- Restriction of `aperyF` to a modular form of weight `4` for `Γ₁(6)`. -/
def aperyFGamma1 : ModularForm ((Gamma1 6).map (mapGL ℝ)) 4 :=
  aperyF.restrict (CongruenceSubgroup.Gamma1_map_le_Gamma0_map 6)

/-- At `main__2_.tex:719`, `aperyFGamma1` is NOT a cusp form for
`Γ₁(6)` (since its constant term at the cusp `1/2` is `-2 / 3 ≠ 0`). -/
theorem aperyFGamma1_not_cuspForm :
    ¬ ∃ G : CuspForm ((Gamma1 6).map (mapGL ℝ)) 4, ⇑G = ⇑aperyFGamma1 := by
  rintro ⟨G, hG⟩
  have hlimF : Tendsto (⇑aperyF ∣[(4 : ℤ)] mapGL ℝ cuspHalfSL) atImInfty (𝓝 (-2 / 3 : ℂ)) := by
    have ht := ModularForm.tendsto_translate_constantTermAt cuspHalfSL aperyF
    rwa [constantTermAt_cuspHalfSL_aperyF, ModularForm.coe_translate] at ht
  have hc : IsCusp (mapGL ℝ cuspHalfSL • OnePoint.infty) ((Gamma1 6).map (mapGL ℝ)) := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
    exact ⟨cuspHalfSL, rfl⟩
  have hzero : UpperHalfPlane.IsZeroAtImInfty (⇑G ∣[(4 : ℤ)] mapGL ℝ cuspHalfSL) :=
    G.zero_at_cusps' hc (mapGL ℝ cuspHalfSL) rfl
  have hlimG : Tendsto (⇑G ∣[(4 : ℤ)] mapGL ℝ cuspHalfSL) atImInfty (𝓝 (0 : ℂ)) := hzero
  have heq : (⇑G ∣[(4 : ℤ)] mapGL ℝ cuspHalfSL) = (⇑aperyF ∣[(4 : ℤ)] mapGL ℝ cuspHalfSL) := by
    rw [hG]
    rfl
  rw [heq] at hlimG
  have hnum := tendsto_nhds_unique hlimF hlimG
  norm_num at hnum

/-! ### 3. The Weight-$2$ Modular Form $E$ on $\Gamma_0(6)$ -/

private lemma two_lt_six_prop : 1 < 6 ∧ 6 ∣ 6 := ⟨by decide, dvd_refl 6⟩
private lemma two_dvd_six_prop : 1 < 2 ∧ 2 ∣ 6 := ⟨by decide, by decide⟩
private lemma three_dvd_six_prop : 1 < 3 ∧ 3 ∣ 6 := ⟨by decide, by decide⟩

/-- The weight-$2$ modular form $E$ on $\Gamma_0(6)$ defined by
$24 E(\tau) = -5 E_2(\tau) + 30 E_2(6\tau) + 2 E_2(2\tau) - 3 E_2(3\tau)$. -/
def aperyE : ModularForm ((Gamma0 6).map (mapGL ℝ)) 2 :=
  (1 / 24 : ℂ) •
    ((-5 : ℂ) • TauCeti.EisensteinSeries.correctedE2AtLevel 6 ⟨6, two_lt_six_prop⟩ -
      TauCeti.EisensteinSeries.correctedE2AtLevel 6 ⟨2, two_dvd_six_prop⟩ +
      TauCeti.EisensteinSeries.correctedE2AtLevel 6 ⟨3, three_dvd_six_prop⟩)

/-- Explicit relation for `24 • aperyE` in terms of
`TauCeti.EisensteinSeries.correctedE2AtLevel`. -/
theorem twentyFour_smul_aperyE :
    (24 : ℂ) • aperyE =
      (-5 : ℂ) • TauCeti.EisensteinSeries.correctedE2AtLevel 6 ⟨6, ⟨by decide, dvd_refl 6⟩⟩ -
        TauCeti.EisensteinSeries.correctedE2AtLevel 6 ⟨2, ⟨by decide, by decide⟩⟩ +
        TauCeti.EisensteinSeries.correctedE2AtLevel 6 ⟨3, ⟨by decide, by decide⟩⟩ := by
  dsimp only [aperyE]
  rw [smul_smul, show (24 : ℂ) * (1 / 24 : ℂ) = 1 by norm_num, one_smul]

/-- Pointwise evaluation formula for `aperyE` in terms of `EisensteinSeries.E2`. -/
theorem aperyE_apply (τ : ℍ) :
    aperyE τ =
      (1 / 24 : ℂ) *
        (-5 * EisensteinSeries.E2 τ + 30 * EisensteinSeries.E2 (TauCeti.scaleGL 6 • τ) +
          2 * EisensteinSeries.E2 (TauCeti.scaleGL 2 • τ) -
          3 * EisensteinSeries.E2 (TauCeti.scaleGL 3 • τ)) := by
  dsimp only [aperyE]
  simp only [FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul, TauCeti.EisensteinSeries.correctedE2AtLevel_apply,
    TauCeti.EisensteinSeries.correctedE2_apply]
  push_cast
  ring

/-- Integer `q`-expansion coefficients `b_n` of `aperyE`. -/
def aperyECoeff (n : ℕ) : ℤ :=
  if n = 0 then 1
  else
    5 * (σ 1 n : ℤ) - (if 6 ∣ n then 30 * (σ 1 (n / 6) : ℤ) else 0) -
      (if 2 ∣ n then 2 * (σ 1 (n / 2) : ℤ) else 0) +
      (if 3 ∣ n then 3 * (σ 1 (n / 3) : ℤ) else 0)

theorem aperyECoeff_def :
    aperyECoeff = fun n : ℕ ↦
      if n = 0 then 1
      else
        5 * (σ 1 n : ℤ) - (if 6 ∣ n then 30 * (σ 1 (n / 6) : ℤ) else 0) -
          (if 2 ∣ n then 2 * (σ 1 (n / 2) : ℤ) else 0) +
          (if 3 ∣ n then 3 * (σ 1 (n / 3) : ℤ) else 0) := (rfl)

@[simp]
theorem aperyECoeff_zero : aperyECoeff 0 = 1 := by simp [aperyECoeff]

@[simp]
theorem aperyECoeff_one : aperyECoeff 1 = 5 := by decide

/-- Integral `q`-series `aperyESeriesZ : PowerSeries ℤ` of `aperyE`. -/
def aperyESeriesZ : PowerSeries ℤ := PowerSeries.mk aperyECoeff

theorem aperyESeriesZ_def : aperyESeriesZ = PowerSeries.mk aperyECoeff := (rfl)

private lemma qExpansion_aperyE_coeff (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 aperyE).coeff n = (aperyECoeff n : ℂ) := by
  have hq : ∀ x : ModularForm ((Gamma0 6).map (mapGL ℝ)) 2,
      UpperHalfPlane.qExpansion 1 x = ModularForm.qExpansionAt 1 x := fun x ↦ by
    rw [ModularForm.qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0 6]
  have hexp : UpperHalfPlane.qExpansion 1 aperyE =
      (1 / 24 : ℂ) •
        ((-5 : ℂ) • UpperHalfPlane.qExpansion 1
            (TauCeti.EisensteinSeries.correctedE2AtLevel 6 ⟨6, two_lt_six_prop⟩) -
          UpperHalfPlane.qExpansion 1
            (TauCeti.EisensteinSeries.correctedE2AtLevel 6 ⟨2, two_dvd_six_prop⟩) +
          UpperHalfPlane.qExpansion 1
            (TauCeti.EisensteinSeries.correctedE2AtLevel 6 ⟨3, three_dvd_six_prop⟩)) := by
    rw [hq]
    dsimp only [aperyE]
    rw [_root_.map_smul, map_add, map_sub, _root_.map_smul, ← hq, ← hq, ← hq]
  rw [hexp]
  simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
    TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2AtLevel]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [aperyECoeff]
    norm_num
  · simp only [hn, ↓reduceIte, aperyECoeff]
    push_cast
    split_ifs <;> ring

/-- The `q`-expansion of `aperyE` equals the base-changed integral power series `aperyESeriesZ`. -/
theorem qExpansion_aperyE_eq :
    UpperHalfPlane.qExpansion 1 aperyE = aperyESeriesZ.map (Int.castRingHom ℂ) := by
  ext n
  rw [qExpansion_aperyE_coeff, PowerSeries.coeff_map, aperyESeriesZ_def, PowerSeries.coeff_mk]
  simp

private lemma E2_S_smul (w : ℍ) :
    EisensteinSeries.E2 (ModularGroup.S • w) =
      (w : ℂ) ^ 2 * EisensteinSeries.E2 w + 12 * (2 * Real.pi * Complex.I)⁻¹ * (w : ℂ) := by
  have h := congrFun (ModularForm.E2_slash_eq_add_twelve_smul_slAutomorphicDefect ModularGroup.S) w
  rw [ModularForm.SL_slash_apply] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ModularForm.slAutomorphicDefect_apply] at h
  have hden : UpperHalfPlane.denom ModularGroup.S w = (w : ℂ) := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  have hS10 : (ModularGroup.S 1 0 : ℂ) = 1 := by simp [ModularGroup.coe_S]
  rw [hden, hS10] at h
  have hz := congrArg (· * (w : ℂ) ^ (2 : ℤ)) h
  have hpow : (w : ℂ) ^ (-2 : ℤ) * (w : ℂ) ^ (2 : ℤ) = 1 := by
    rw [← zpow_add₀ w.ne_zero, neg_add_cancel, zpow_zero]
  have hw0 : (w : ℂ) ≠ 0 := w.ne_zero
  rw [mul_assoc, hpow, mul_one] at hz
  rw [hz]
  simp only [zpow_two]
  field_simp [hw0]

/-- Fricke transformation law `aperyE (-1 / (6 * τ)) = -6 * τ ^ 2 * aperyE τ`. -/
theorem aperyE_fricke6 (τ : ℍ) :
    aperyE (fricke6 τ) = -6 * (τ : ℂ) ^ 2 * aperyE τ := by
  rw [aperyE_apply, aperyE_apply]
  nth_rw 1 [fricke6_eq_S_smul_scaleGL6 τ]
  rw [scaleGL_smul_fricke6 6 1 (by decide) τ,
    scaleGL_smul_fricke6 2 3 (by decide) τ,
    scaleGL_smul_fricke6 3 2 (by decide) τ,
    E2_S_smul, E2_S_smul, E2_S_smul, E2_S_smul]
  simp only [TauCeti.coe_scaleGL_smul, TauCeti.scaleGL_one, one_smul]
  ring

/-- `aperyE` is nonzero (its constant term at `∞` is `1`). -/
theorem aperyE_ne_zero : aperyE ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : ModularForm ((Gamma0 6).map (mapGL ℝ)) 2 ↦
    (UpperHalfPlane.qExpansion 1 f).coeff 0) h0
  rw [qExpansion_aperyE_coeff, aperyECoeff_zero, Int.cast_one] at hc
  simp [UpperHalfPlane.qExpansion_zero] at hc

/-- Reflection conjugation symmetry `aperyE (-conj τ) = conj (aperyE τ)`. -/
theorem aperyE_conj_neg (τ : ℍ) :
    aperyE (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ))) = starRingEnd ℂ (aperyE τ) := by
  have h1 : (1 : ℝ) ∈ ((Gamma0 6).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma0_map 6
  have hs1 := ModularForm.hasSum_qExpansion aperyE one_pos h1 τ
  have hs_conj : HasSum
      (fun m : ℕ ↦ (aperyECoeff m : ℂ) *
        Function.Periodic.qParam 1 (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ))) ^ m)
      (starRingEnd ℂ (aperyE τ)) := by
    have hmap := hs1.map (starRingEnd ℂ) Complex.continuous_conj
    refine hmap.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, qExpansion_aperyE_coeff, map_mul, map_pow, map_intCast,
      qParam_one_neg_conj]
  have hs2 := ModularForm.hasSum_qExpansion aperyE one_pos h1
    (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ)))
  have hs2' : HasSum
      (fun m : ℕ ↦ (aperyECoeff m : ℂ) *
        Function.Periodic.qParam 1 (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ))) ^ m)
      (aperyE (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ)))) := by
    refine hs2.congr_fun fun m ↦ ?_
    rw [qExpansion_aperyE_coeff]
  exact hs2'.unique hs_conj

/-- `1`-periodicity of `aperyE ∘ UpperHalfPlane.ofComplex`. -/
theorem aperyE_periodic : Function.Periodic (aperyE ∘ UpperHalfPlane.ofComplex) 1 :=
  SlashInvariantFormClass.periodic_comp_ofComplex aperyE
    (TauCeti.one_mem_strictPeriods_Gamma0_map 6)

/-! ### 4. The L-Function $L(F, s)$ of $F$ -/

/-- The Euler-shift prefactor `6 * (1 - 6^(2-s) - 7 * 2^(2-s) + 7 * 3^(2-s))` of `L(F, s)`. -/
def aperyLFactor (s : ℂ) : ℂ :=
  6 * (1 - (6 : ℂ) ^ (2 - s) - 7 * (2 : ℂ) ^ (2 - s) + 7 * (3 : ℂ) ^ (2 - s))

theorem aperyLFactor_def :
    aperyLFactor = fun s : ℂ ↦
      6 * (1 - (6 : ℂ) ^ (2 - s) - 7 * (2 : ℂ) ^ (2 - s) + 7 * (3 : ℂ) ^ (2 - s)) := (rfl)

private lemma sigma_div_le {k d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) :
    σ k (n / d) ≤ σ k n := by
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
  exact Finset.sum_le_sum_of_subset
    (Nat.divisors_subset_of_dvd hn (Nat.div_dvd_of_dvd hd))

private lemma norm_aperyFCoeff_le {n : ℕ} (hn : n ≠ 0) :
    ‖(aperyFCoeff n : ℂ)‖ ≤ 768 * (σ 3 n : ℝ) := by
  rw [Complex.norm_intCast, aperyFCoeff, ite_eq_right hn]
  have h1 : |(σ 3 n : ℝ)| = (σ 3 n : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  have h6 : |(if 6 ∣ n then 36 * (σ 3 (n / 6) : ℝ) else 0)| ≤ 36 * (σ 3 n : ℝ) := by
    split_ifs with h
    · rw [abs_of_nonneg (by positivity)]
      gcongr
      exact sigma_div_le h hn
    · norm_num
  have h2 : |(if 2 ∣ n then 28 * (σ 3 (n / 2) : ℝ) else 0)| ≤ 28 * (σ 3 n : ℝ) := by
    split_ifs with h
    · rw [abs_of_nonneg (by positivity)]
      gcongr
      exact sigma_div_le h hn
    · norm_num
  have h3 : |(if 3 ∣ n then 63 * (σ 3 (n / 3) : ℝ) else 0)| ≤ 63 * (σ 3 n : ℝ) := by
    split_ifs with h
    · rw [abs_of_nonneg (by positivity)]
      gcongr
      exact sigma_div_le h hn
    · norm_num
  push_cast
  rw [abs_mul, show |(6 : ℝ)| = 6 by norm_num]
  have t1 := abs_add_le
    ((σ 3 n : ℝ) - (if 6 ∣ n then 36 * (σ 3 (n / 6) : ℝ) else 0) -
      (if 2 ∣ n then 28 * (σ 3 (n / 2) : ℝ) else 0))
    (if 3 ∣ n then 63 * (σ 3 (n / 3) : ℝ) else 0)
  have t2 := abs_add_le
    ((σ 3 n : ℝ) - (if 6 ∣ n then 36 * (σ 3 (n / 6) : ℝ) else 0))
    (-(if 2 ∣ n then 28 * (σ 3 (n / 2) : ℝ) else 0))
  have t3 := abs_add_le (σ 3 n : ℝ) (-(if 6 ∣ n then 36 * (σ 3 (n / 6) : ℝ) else 0))
  rw [abs_neg] at t2 t3
  rw [← sub_eq_add_neg] at t2 t3
  linarith

private lemma summable_norm_aperyFCoeff_div {s : ℂ} (hs : 4 < s.re) :
    Summable (fun n : ℕ+ ↦ ‖(aperyFCoeff n : ℂ)‖ / (n : ℝ) ^ s.re) := by
  have hsig : LSeriesSummable (fun n ↦ (σ 3 n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_sigma_iff.mpr (by norm_num; exact hs)
  have hnorm : Summable (fun n : ℕ+ ↦ (σ 3 n : ℝ) / (n : ℝ) ^ s.re) := by
    refine (hsig.norm.comp_injective PNat.coe_injective).congr fun n ↦ ?_
    rw [Function.comp_apply, LSeries.norm_term_eq, ite_eq_right n.ne_zero, Complex.norm_natCast]
  refine (hnorm.mul_left 768).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  calc
    ‖(aperyFCoeff n : ℂ)‖ / (n : ℝ) ^ s.re
        ≤ (768 * (σ 3 n : ℝ)) / (n : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right (norm_aperyFCoeff_le n.ne_zero) (by positivity)
    _ = 768 * ((σ 3 n : ℝ) / (n : ℝ) ^ s.re) := by rw [mul_div_assoc']

private lemma hasSum_LSeries_sigma_dvd {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : 4 < s.re) :
    HasSum (LSeries.term (fun n ↦ if d ∣ n then (σ 3 (n / d) : ℂ) else 0) s)
      ((d : ℂ) ^ (-s) * (riemannZeta s * riemannZeta (s - 3))) := by
  have hsig_sum : LSeriesSummable (fun n ↦ (σ 3 n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_sigma_iff.mpr (by norm_num; exact hs)
  have hsig_val : LSeries (fun n ↦ (σ 3 n : ℂ)) s = riemannZeta s * riemannZeta (s - 3) := by
    simpa using ArithmeticFunction.LSeries_sigma (k := 3) (s := s) (by norm_num; exact hs)
  have hbase : HasSum (fun m : ℕ ↦ (d : ℂ) ^ (-s) * LSeries.term (fun n ↦ (σ 3 n : ℂ)) s m)
      ((d : ℂ) ^ (-s) * (riemannZeta s * riemannZeta (s - 3))) := by
    rw [← hsig_val]
    exact hsig_sum.hasSum.mul_left _
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ hd.ne') ?_).mp ?_
  · intro n hn
    have hnd : ¬ d ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hnd
    · simp [LSeries.term_of_ne_zero hn0, hnd]
  · refine hbase.congr_fun fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hdm : d * m ≠ 0 := mul_ne_zero hd.ne' hm
      rw [Function.comp_apply, LSeries.term_of_ne_zero hdm, LSeries.term_of_ne_zero hm]
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ hd, Nat.cast_mul]
      have hmul : ((d : ℂ) * (m : ℂ)) ^ s = (d : ℂ) ^ s * (m : ℂ) ^ s := by
        have := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg m) (r := s)
        simpa only [Complex.ofReal_natCast] using this
      rw [hmul, div_eq_mul_inv, div_eq_mul_inv, Complex.cpow_neg]
      ring

private lemma eichlerL_aperyF_eq_of_four_lt_re {s : ℂ} (hs : 4 < s.re) :
    eichlerL (fun n ↦ (aperyFCoeff n : ℂ)) 6 s =
      aperyLFactor s * riemannZeta s * riemannZeta (s - 3) := by
  have hL := eichlerL_eq_LSeries (a := fun n ↦ (aperyFCoeff n : ℂ)) (N := 6) (s := s)
    (by decide) fourierSeriesF_aperyFCoeff_summable (summable_norm_aperyFCoeff_div hs) (by linarith)
  rw [hL]
  have h1 := (hasSum_LSeries_sigma_dvd (d := 1) one_pos hs).mul_left (6 : ℂ)
  have h6 := (hasSum_LSeries_sigma_dvd (d := 6) (by decide) hs).mul_left (216 : ℂ)
  have h2 := (hasSum_LSeries_sigma_dvd (d := 2) (by decide) hs).mul_left (168 : ℂ)
  have h3 := (hasSum_LSeries_sigma_dvd (d := 3) (by decide) hs).mul_left (378 : ℂ)
  have htot := ((h1.sub h6).sub h2).add h3
  have hterm : (fun n ↦ 6 * LSeries.term (fun n ↦ if 1 ∣ n then (σ 3 (n / 1) : ℂ) else 0) s n -
      216 * LSeries.term (fun n ↦ if 6 ∣ n then (σ 3 (n / 6) : ℂ) else 0) s n -
      168 * LSeries.term (fun n ↦ if 2 ∣ n then (σ 3 (n / 2) : ℂ) else 0) s n +
      378 * LSeries.term (fun n ↦ if 3 ∣ n then (σ 3 (n / 3) : ℂ) else 0) s n) =
      LSeries.term (fun n ↦ (aperyFCoeff n : ℂ)) s := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, aperyFCoeff, ite_eq_right hn, one_dvd, ↓reduceIte,
        Nat.div_one]
      push_cast
      split_ifs <;> ring
  rw [hterm] at htot
  rw [LSeries, htot.tsum_eq]
  have hpow : ∀ x : ℂ, x ≠ 0 → x ^ (2 - s) = x ^ 2 * x ^ (-s) := fun x hx ↦ by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hx, Complex.cpow_ofNat]
  rw [aperyLFactor, hpow 6 (by norm_num), hpow 2 (by norm_num), hpow 3 (by norm_num)]
  norm_num
  ring

private lemma aperyF_frickeInv_six (τ : ℍ) :
    fourierSeriesF (fun n ↦ (aperyFCoeff n : ℂ)) (frickeInv 6 τ) =
      (-1 : ℂ) * (-Complex.I * (τ : ℂ) * Real.sqrt 6) ^ 4 *
        fourierSeriesF (fun n ↦ (aperyFCoeff n : ℂ)) τ := by
  have hfr : frickeInv 6 τ = fricke6 τ := by
    ext
    rw [coe_frickeInv (by decide), coe_fricke6]
    norm_num
  have hcoeff : (-1 : ℂ) * (-Complex.I * (τ : ℂ) * Real.sqrt 6) ^ 4 = -36 * (τ : ℂ) ^ 4 := by
    have hsq : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    calc
      (-1 : ℂ) * (-Complex.I * (τ : ℂ) * Real.sqrt 6) ^ 4
          = (-1 : ℂ) * ((-Complex.I) ^ 4 * (τ : ℂ) ^ 4 * ((Real.sqrt 6 : ℂ) ^ 2) ^ 2) := by ring
      _ = (-1 : ℂ) * (1 * (τ : ℂ) ^ 4 * 6 ^ 2) := by
            rw [hsq, show (-Complex.I) ^ 4 = (1 : ℂ) by
              calc (-Complex.I) ^ 4 = (Complex.I * Complex.I) ^ 2 := by ring
                _ = (-1) ^ 2 := by rw [Complex.I_mul_I]
                _ = 1 := by norm_num]
      _ = -36 * (τ : ℂ) ^ 4 := by ring
  rw [← aperyF_eq_fourierSeriesF, ← aperyF_eq_fourierSeriesF, hfr, hcoeff, aperyF_fricke6]

/-- Exact formula for `eichlerL` of `aperyF` away from `s = 1, 4`:
`L(F, s) = 6 * (1 - 6^(2-s) - 7 * 2^(2-s) + 7 * 3^(2-s)) * ζ(s) * ζ(s - 3)`. -/
theorem eichlerL_aperyF_eq {s : ℂ} (hs1 : s ≠ 1) (hs4 : s ≠ 4) :
    eichlerL (fun n ↦ (aperyFCoeff n : ℂ)) 6 s =
      aperyLFactor s * riemannZeta s * riemannZeta (s - 3) := by
  let U : Set ℂ := ({1, 4} : Set ℂ)ᶜ
  have hU_fin : ({1, 4} : Set ℂ).Finite := by simp
  have hU_open : IsOpen U := hU_fin.isClosed.isOpen_compl
  have hU_pre : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) hU_fin.countable).isPreconnected
  have hL_diff : Differentiable ℂ (fun z ↦ eichlerL (fun n ↦ (aperyFCoeff n : ℂ)) 6 z) :=
    differentiable_eichlerL (by decide) (by decide) (Or.inr rfl)
      fourierSeriesF_aperyFCoeff_summable aperyF_frickeInv_six
  have hL_ana : AnalyticOnNhd ℂ (fun z ↦ eichlerL (fun n ↦ (aperyFCoeff n : ℂ)) 6 z) U :=
    hL_diff.differentiableOn.analyticOnNhd hU_open
  have hFac_diff : Differentiable ℂ aperyLFactor := by
    have h6 : Differentiable ℂ (fun z : ℂ ↦ (6 : ℂ) ^ (2 - z)) :=
      (differentiable_const (2 : ℂ) |>.sub differentiable_id).const_cpow (Or.inl (by norm_num))
    have h2 : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (2 - z)) :=
      (differentiable_const (2 : ℂ) |>.sub differentiable_id).const_cpow (Or.inl (by norm_num))
    have h3 : Differentiable ℂ (fun z : ℂ ↦ (3 : ℂ) ^ (2 - z)) :=
      (differentiable_const (2 : ℂ) |>.sub differentiable_id).const_cpow (Or.inl (by norm_num))
    exact ((((differentiable_const (1 : ℂ)).sub h6).sub (h2.const_mul 7)).add
      (h3.const_mul 7)).const_mul 6
  have hR_diff : DifferentiableOn ℂ
      (fun z ↦ aperyLFactor z * riemannZeta z * riemannZeta (z - 3)) U := by
    intro z hz
    have hz1 : z ≠ 1 := fun h ↦ hz (by simp [h])
    have hz4 : z ≠ 4 := fun h ↦ hz (by simp [h])
    have hz3 : z - 3 ≠ 1 := fun h ↦ hz4 (by linear_combination h)
    have hζ1 : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hz1
    have hζ2 : DifferentiableAt ℂ (fun w ↦ riemannZeta (w - 3)) z :=
      (differentiableAt_riemannZeta hz3).comp z (differentiableAt_id.sub (differentiableAt_const 3))
    exact (((hFac_diff z).mul hζ1).mul hζ2).differentiableWithinAt
  have hR_ana : AnalyticOnNhd ℂ
      (fun z ↦ aperyLFactor z * riemannZeta z * riemannZeta (z - 3)) U :=
    hR_diff.analyticOnNhd hU_open
  have h5U : (5 : ℂ) ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by norm_num, by norm_num⟩
  have hev : (fun z ↦ eichlerL (fun n ↦ (aperyFCoeff n : ℂ)) 6 z) =ᶠ[𝓝 (5 : ℂ)]
      (fun z ↦ aperyLFactor z * riemannZeta z * riemannZeta (z - 3)) := by
    have hmem : {z : ℂ | 4 < z.re} ∈ 𝓝 (5 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with z hz
    exact eichlerL_aperyF_eq_of_four_lt_re hz
  have hsU : s ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hs1, hs4⟩
  exact hL_ana.eqOn_of_preconnected_of_eventuallyEq hR_ana hU_pre h5U hev hsU

/-- Evaluation at `s = 3`: `L(F, 3) = ζ(3)`. -/
theorem eichlerL_aperyF_three :
    eichlerL (fun n ↦ (aperyFCoeff n : ℂ)) 6 3 = riemannZeta 3 := by
  rw [eichlerL_aperyF_eq (by norm_num) (by norm_num)]
  have hfac : aperyLFactor 3 = -2 := by
    rw [aperyLFactor, show (2 : ℂ) - 3 = -1 by norm_num,
      Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.cpow_neg_one]
    norm_num
  rw [hfac, show (3 : ℂ) - 3 = 0 by norm_num, riemannZeta_zero]
  ring

/-- Evaluation at `s = 2`: `L(F, 2) = 0`. -/
theorem eichlerL_aperyF_two :
    eichlerL (fun n ↦ (aperyFCoeff n : ℂ)) 6 2 = 0 := by
  rw [eichlerL_aperyF_eq (by norm_num) (by norm_num)]
  have hfac : aperyLFactor 2 = 0 := by
    simp [aperyLFactor]
  rw [hfac, zero_mul, zero_mul]

/-! ### 5. The Eichler Integral $f$ and Fricke-Invariant Function $H$ -/

/-- The $3$-fold Eichler integral `f = TauCeti.eichlerIntegral 1 3 aperyF` of `aperyF`. -/
def aperyEichlerF (τ : ℍ) : ℂ := TauCeti.eichlerIntegral 1 3 aperyF τ

theorem aperyEichlerF_def : aperyEichlerF = TauCeti.eichlerIntegral 1 3 aperyF := (rfl)

/-- The Fricke-invariant function `H(τ) = E(τ) (f(τ) - ζ(3))`. -/
def aperyH (τ : ℍ) : ℂ := aperyE τ * (aperyEichlerF τ - riemannZeta 3)

theorem aperyH_def :
    aperyH = fun τ : ℍ ↦ aperyE τ * (aperyEichlerF τ - riemannZeta 3) := (rfl)

/-- `aperyEichlerF` equals the Eichler series `eichlerSeries (fun n ↦ aperyFCoeff n) 4`. -/
theorem aperyEichlerF_eq_eichlerSeries (τ : ℍ) :
    aperyEichlerF τ = eichlerSeries (fun n ↦ (aperyFCoeff n : ℂ)) 4 τ := by
  have h1 : (1 : ℝ) ∈ ((Gamma0 6).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma0_map 6
  have hs := TauCeti.hasSum_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex aperyF h1)
    (ModularFormClass.holo aperyF) (ModularFormClass.bdd_at_infty aperyF) 3 τ
  have hs1 : HasSum
      (fun m : ℕ ↦ ((aperyFCoeff (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ 3) *
        Function.Periodic.qParam 1 τ ^ (m + 1))
      (aperyEichlerF τ) := by
    have h' := (hasSum_nat_add_iff' 1).mpr hs
    simp only [Nat.cast_zero, div_zero, zero_pow (by decide : 3 ≠ 0), zero_mul,
      Finset.sum_range_one, sub_zero] at h'
    refine h'.congr_fun fun m ↦ ?_
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [qExpansion_aperyF_coeff, Complex.ofReal_one]
    push_cast
    field_simp [hm]
  have hpnat : HasSum
      (fun n : ℕ+ ↦ ((aperyFCoeff n : ℂ) / (n : ℂ) ^ (4 - 1)) *
        Function.Periodic.qParam 1 τ ^ (n : ℕ))
      (aperyEichlerF τ) :=
    natEquivPNat.hasSum_iff.mp hs1
  rw [eichlerSeries_apply, hpnat.tsum_eq]

/-- Explicit `tsum` expansion of `aperyEichlerF`. -/
theorem aperyEichlerF_eq_tsum (τ : ℍ) :
    aperyEichlerF τ =
      ∑' n : ℕ+, ((aperyFCoeff n : ℂ) / (n : ℂ) ^ 3) * Function.Periodic.qParam 1 τ ^ (n : ℕ) := by
  simpa using aperyEichlerF_eq_eichlerSeries τ

/-- Fricke transformation law for the Eichler integral `aperyEichlerF`:
`6 τ^2 (f(-1/(6τ)) - ζ(3)) = ζ(3) - f(τ)`. -/
theorem eichler_fricke_aperyEichlerF (τ : ℍ) :
    6 * (τ : ℂ) ^ 2 * (aperyEichlerF (fricke6 τ) - riemannZeta 3) =
      riemannZeta 3 - aperyEichlerF τ := by
  have hrel := eichlerFricke_relation (k := 4) (N := 6) (ε := -1)
    (by decide) (by decide) (Or.inr rfl)
    fourierSeriesF_aperyFCoeff_summable aperyF_frickeInv_six τ
  have hH_τ : eichlerH (fun n ↦ (aperyFCoeff n : ℂ)) 4 6 τ =
      aperyEichlerF τ - riemannZeta 3 := by
    rw [eichlerH_apply, aperyEichlerF_eq_eichlerSeries]
    simp only [show (4 - 1) / 2 = 1 by decide, Finset.sum_range_one, Nat.cast_zero, sub_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    rw [show ((4 : ℕ) : ℂ) - 1 = 3 by norm_num, eichlerL_aperyF_three]
  have hfr : frickeInv 6 τ = fricke6 τ := by
    ext
    rw [coe_frickeInv (by decide), coe_fricke6]
    norm_num
  have hH_fr : eichlerH (fun n ↦ (aperyFCoeff n : ℂ)) 4 6 (frickeInv 6 τ) =
      aperyEichlerF (fricke6 τ) - riemannZeta 3 := by
    rw [hfr, eichlerH_apply, aperyEichlerF_eq_eichlerSeries]
    simp only [show (4 - 1) / 2 = 1 by decide, Finset.sum_range_one, Nat.cast_zero, sub_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    rw [show ((4 : ℕ) : ℂ) - 1 = 3 by norm_num, eichlerL_aperyF_three]
  have hD_τ : eichlerD (fun n ↦ (aperyFCoeff n : ℂ)) 4 6 τ = 0 := by
    rw [eichlerD_of_even (by decide : Even 4)]
    rw [show ((4 : ℕ) : ℂ) / 2 = 2 by norm_num, eichlerL_aperyF_two]
    simp
  have hfac :
      (-1 : ℂ) ^ (4 - 1) * (-1 : ℂ) *
          (-Complex.I * (τ : ℂ) * Real.sqrt (6 : ℕ)) ^ (((4 : ℕ) : ℤ) - 2) =
        -6 * (τ : ℂ) ^ 2 := by
    have hsq : (Real.sqrt (6 : ℕ) : ℂ) ^ 2 = 6 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hpow2 : (((4 : ℕ) : ℤ) - 2) = (2 : ℕ) := by decide
    have hsign : (-1 : ℂ) ^ (4 - 1) * (-1 : ℂ) = 1 := by norm_num
    rw [hpow2, zpow_natCast, hsign, one_mul]
    calc
      (-Complex.I * (τ : ℂ) * Real.sqrt (6 : ℕ)) ^ 2
          = Complex.I ^ 2 * (τ : ℂ) ^ 2 * (Real.sqrt (6 : ℕ) : ℂ) ^ 2 := by ring
      _ = (-1 : ℂ) * (τ : ℂ) ^ 2 * 6 := by rw [Complex.I_sq, hsq]
      _ = -6 * (τ : ℂ) ^ 2 := by ring
  rw [hH_τ, hH_fr, hD_τ, sub_zero, hfac] at hrel
  linear_combination hrel

/-- `aperyH` is invariant under the level-$6$ Fricke involution `fricke6`. -/
theorem aperyH_fricke6 (τ : ℍ) : aperyH (fricke6 τ) = aperyH τ := by
  rw [aperyH, aperyE_fricke6, aperyH]
  calc
    -6 * (τ : ℂ) ^ 2 * aperyE τ * (aperyEichlerF (fricke6 τ) - riemannZeta 3)
        = -(aperyE τ) * (6 * (τ : ℂ) ^ 2 * (aperyEichlerF (fricke6 τ) - riemannZeta 3)) := by ring
    _ = -(aperyE τ) * (riemannZeta 3 - aperyEichlerF τ) := by rw [eichler_fricke_aperyEichlerF]
    _ = aperyE τ * (aperyEichlerF τ - riemannZeta 3) := by ring

/-- `1`-periodicity of `aperyEichlerF ∘ UpperHalfPlane.ofComplex`. -/
theorem aperyEichlerF_periodic :
    Function.Periodic (aperyEichlerF ∘ UpperHalfPlane.ofComplex) 1 :=
  TauCeti.periodic_eichlerIntegral_comp_ofComplex 3

/-- `1`-periodicity of `aperyH ∘ UpperHalfPlane.ofComplex`. -/
theorem aperyH_periodic : Function.Periodic (aperyH ∘ UpperHalfPlane.ofComplex) 1 := by
  intro x
  simp only [Function.comp_apply, aperyH]
  have hE := aperyE_periodic x
  have hf := aperyEichlerF_periodic x
  simp only [Function.comp_apply] at hE hf
  rw [hE, hf]

/-- `aperyEichlerF` is holomorphic on `ℍ`. -/
theorem aperyEichlerF_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) aperyEichlerF :=
  TauCeti.mdifferentiable_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex aperyF
      (TauCeti.one_mem_strictPeriods_Gamma0_map 6))
    (ModularFormClass.holo aperyF) (ModularFormClass.bdd_at_infty aperyF) 3

/-- `aperyH` is holomorphic on `ℍ`. -/
theorem aperyH_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) aperyH :=
  (ModularFormClass.holo aperyE).mul (aperyEichlerF_mdifferentiable.sub mdifferentiable_const)

/-- `D^[3] aperyEichlerF = ⇑aperyF`, i.e., `f'''(τ) = (2πi)^3 F(τ)`. -/
theorem iterate_normalizedDeriv_aperyEichlerF : D^[3] aperyEichlerF = ⇑aperyF := by
  have h1 : (1 : ℝ) ∈ ((Gamma0 6).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma0_map 6
  have hit := TauCeti.iterate_normalizedDerivOfComplex_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex aperyF h1)
    (ModularFormClass.holo aperyF) (ModularFormClass.bdd_at_infty aperyF) 2
  change D^[3] aperyEichlerF = fun τ ↦ aperyF τ - (UpperHalfPlane.qExpansion 1 aperyF).coeff 0
    at hit
  rw [hit, qExpansion_aperyF_coeff_zero]
  ext τ
  simp

private lemma conj_riemannZeta_three : starRingEnd ℂ (riemannZeta 3) = riemannZeta 3 := by
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 3)]
  have hs : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ (3 : ℕ)) := by
    have hr := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)
    exact (hr.hasSum.map Complex.ofRealHom Complex.continuous_ofReal).summable.congr fun n ↦ by
      simp
  have hmap := hs.hasSum.map (starRingEnd ℂ) Complex.continuous_conj
  have hcongr : HasSum (fun n : ℕ ↦ 1 / (n : ℂ) ^ (3 : ℕ))
      (starRingEnd ℂ (∑' n : ℕ, 1 / (n : ℂ) ^ 3)) := by
    refine hmap.congr_fun fun n ↦ ?_
    simp
  exact hcongr.unique hs.hasSum

/-- Reflection conjugation symmetry `aperyH (-conj τ) = conj (aperyH τ)`. -/
theorem aperyH_conj_neg (τ : ℍ) :
    aperyH (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ))) = starRingEnd ℂ (aperyH τ) := by
  have h1 : (1 : ℝ) ∈ ((Gamma0 6).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma0_map 6
  have hf_conj :
      aperyEichlerF (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ))) =
        starRingEnd ℂ (aperyEichlerF τ) := by
    have hs1 := TauCeti.hasSum_eichlerIntegral one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex aperyF h1)
      (ModularFormClass.holo aperyF) (ModularFormClass.bdd_at_infty aperyF) 3 τ
    have hmap := hs1.map (starRingEnd ℂ) Complex.continuous_conj
    have hs_conj : HasSum
        (fun m : ℕ ↦ ((1 : ℂ) / m) ^ 3 * (aperyFCoeff m : ℂ) *
          Function.Periodic.qParam 1 (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ))) ^ m)
        (starRingEnd ℂ (aperyEichlerF τ)) := by
      refine hmap.congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, Complex.ofReal_one, qExpansion_aperyF_coeff, map_mul,
        map_pow, map_div₀, map_one, map_natCast, map_intCast, qParam_one_neg_conj]
    have hs2 := TauCeti.hasSum_eichlerIntegral one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex aperyF h1)
      (ModularFormClass.holo aperyF) (ModularFormClass.bdd_at_infty aperyF) 3
      (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ)))
    have hs2' : HasSum
        (fun m : ℕ ↦ ((1 : ℂ) / m) ^ 3 * (aperyFCoeff m : ℂ) *
          Function.Periodic.qParam 1 (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ))) ^ m)
        (aperyEichlerF (UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ)))) := by
      refine hs2.congr_fun fun m ↦ ?_
      simp only [Complex.ofReal_one, qExpansion_aperyF_coeff]
    exact hs2'.unique hs_conj
  simp only [aperyH, map_mul, map_sub, aperyE_conj_neg, hf_conj, conj_riemannZeta_three]

/-- At the cusp `1/2` (`cuspHalfSL`), `aperyF ∣[4] cuspHalfSL` tends to `-2 / 3` at `i∞`. -/
theorem aperyF_slash_cuspHalfSL_tendsto_const :
    Tendsto (⇑aperyF ∣[(4 : ℤ)] cuspHalfSL) atImInfty (𝓝 (-2 / 3 : ℂ)) := by
  have ht := ModularForm.tendsto_translate_constantTermAt cuspHalfSL aperyF
  have hgl : mapGL ℝ cuspHalfSL = (cuspHalfSL : GL (Fin 2) ℝ) :=
    Units.ext (Matrix.ext fun i j ↦ by simp)
  rwa [constantTermAt_cuspHalfSL_aperyF, ModularForm.coe_translate, hgl,
    ← ModularForm.SL_slash] at ht

/-- Width-`3` periodicity of `(⇑aperyF ∣[(4 : ℤ)] cuspHalfSL) ∘ UpperHalfPlane.ofComplex`. -/
theorem aperyF_slash_cuspHalfSL_periodic_three :
    Function.Periodic ((⇑aperyF ∣[(4 : ℤ)] cuspHalfSL) ∘ UpperHalfPlane.ofComplex) 3 := by
  have hmem : cuspHalfSL * ModularGroup.T ^ (3 : ℤ) * cuspHalfSL⁻¹ ∈ Gamma0 6 :=
    conj_T_zpow_mem_Gamma0_six_half
  have hgl : mapGL ℝ (cuspHalfSL * ModularGroup.T ^ (3 : ℤ) * cuspHalfSL⁻¹) ∈
      (Gamma0 6).map (mapGL ℝ) := Subgroup.mem_map_of_mem _ hmem
  have hslash := SlashInvariantFormClass.slash_action_eq aperyF _ hgl
  have hgl_eq : ∀ γ : SL(2, ℤ), (γ : GL (Fin 2) ℝ) = mapGL ℝ γ := fun γ ↦
    Units.ext (Matrix.ext fun i j ↦ by simp)
  have hT3 : (⇑aperyF ∣[(4 : ℤ)] cuspHalfSL) ∣[(4 : ℤ)] (ModularGroup.T ^ (3 : ℤ) : SL(2, ℤ)) =
      ⇑aperyF ∣[(4 : ℤ)] cuspHalfSL := by
    have hassoc : cuspHalfSL * ModularGroup.T ^ (3 : ℤ) =
        (cuspHalfSL * ModularGroup.T ^ (3 : ℤ) * cuspHalfSL⁻¹) * cuspHalfSL := by group
    rw [ModularForm.SL_slash, ModularForm.SL_slash, ← SlashAction.slash_mul,
      hgl_eq, hgl_eq, ← map_mul, hassoc, map_mul,
      SlashAction.slash_mul, hslash]
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have hτ := congrFun hT3 τ
  rwa [TauCeti.ModularForm.slash_T_zpow_apply, Int.cast_ofNat] at hτ

/-- The width-`3` cusp function of `aperyF ∣[4] cuspHalfSL` is analytic at `0`. -/
theorem aperyF_slash_cuspHalfSL_analyticAt_cuspFunction_zero :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 3 (⇑aperyF ∣[(4 : ℤ)] cuspHalfSL)) 0 := by
  refine UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num)
    aperyF_slash_cuspHalfSL_periodic_three ?_ ?_
  · rw [ModularForm.SL_slash]
    exact (ModularFormClass.holo aperyF).slash 4 _
  · rw [ModularForm.SL_slash]
    exact ModularFormClass.bdd_at_infty_slash aperyF cuspHalfSL

end Papers.arxiv_2607_17123
