module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.BicomplexAlgebra
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Bicomplex Gamma Function, Stirling Asymptotics, and Hyperbolic M-Test

Formalizes the bicomplex division, exponential, and Gamma function $\Gamma_b(W)$ from Section 3
of `arXiv:2602.23764v1` under standard Lean axioms: Euler–Weierstrass product convergence away
from non-positive integer idempotent poles, complex Stirling asymptotics (Lemma 1), componentwise
`HasSum`/`Summable` criteria, and the hyperbolic Weierstrass M-test for uniform convergence.

## Source correspondence
- `main.tex`: Section 3 (`\label{eq:g}`, Lemma 1
  `\label{asygamma}`, lines 386–430).

## Formalization Notes
None.
-/

public section

open Complex Real Filter Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2602_23764

/-! ### Bicomplex Division, Exponential, and Gamma Function -/

/-- Componentwise idempotent division in $\mathbb{BC}$. -/
noncomputable def bicomplexDiv (X Y : Bicomplex) : Bicomplex :=
  ofIdem (bicomplexProj 0 X / bicomplexProj 0 Y) (bicomplexProj 1 X / bicomplexProj 1 Y)
/-- Bicomplex exponential $\exp_b(W) = e^{w_1} e_1 + e^{w_2} e_2$. -/
noncomputable def bicomplexExp (W : Bicomplex) : Bicomplex :=
  ofIdem (Complex.exp (bicomplexProj 0 W)) (Complex.exp (bicomplexProj 1 W))
/-- Bicomplex Gamma function $\Gamma_b(W) = \Gamma(w_1) e_1 + \Gamma(w_2) e_2$. -/
noncomputable def bicomplexGamma (W : Bicomplex) : Bicomplex :=
  ofIdem (Complex.Gamma (bicomplexProj 0 W)) (Complex.Gamma (bicomplexProj 1 W))
/-- Non-pole condition ensuring neither idempotent component of $W$ lies in $-\mathbb{N}$. -/
def BicomplexGammaNonPole (W : Bicomplex) : Prop :=
  ∀ (p : Fin 2) (m : ℕ), bicomplexProj p W ≠ -(m : ℂ)
theorem bicomplexDiv_def (X Y : Bicomplex) :
    bicomplexDiv X Y =
      ofIdem (bicomplexProj 0 X / bicomplexProj 0 Y) (bicomplexProj 1 X / bicomplexProj 1 Y) := by
  rfl
theorem bicomplexExp_def (W : Bicomplex) :
    bicomplexExp W =
      ofIdem (Complex.exp (bicomplexProj 0 W)) (Complex.exp (bicomplexProj 1 W)) := by
  rfl
theorem bicomplexGamma_def (W : Bicomplex) :
    bicomplexGamma W =
      ofIdem (Complex.Gamma (bicomplexProj 0 W)) (Complex.Gamma (bicomplexProj 1 W)) := by
  rfl
@[simp] theorem bicomplexGammaNonPole_iff (W : Bicomplex) :
    BicomplexGammaNonPole W ↔ ∀ (p : Fin 2) (m : ℕ), bicomplexProj p W ≠ -(m : ℂ) := by
  rfl
theorem BicomplexGammaNonPole.ne_neg_nat {W : Bicomplex} (h : BicomplexGammaNonPole W)
    (p : Fin 2) (m : ℕ) : bicomplexProj p W ≠ -(m : ℂ) :=
  (bicomplexGammaNonPole_iff W).mp h p m
@[simp] theorem bicomplexProj_div (p : Fin 2) (X Y : Bicomplex) :
    bicomplexProj p (bicomplexDiv X Y) = bicomplexProj p X / bicomplexProj p Y := by
  fin_cases p <;> simp [bicomplexDiv_def]
@[simp] theorem bicomplexProj_exp (p : Fin 2) (W : Bicomplex) :
    bicomplexProj p (bicomplexExp W) = Complex.exp (bicomplexProj p W) := by
  fin_cases p <;> simp [bicomplexExp_def]
@[simp] theorem bicomplexProj_gamma (p : Fin 2) (W : Bicomplex) :
    bicomplexProj p (bicomplexGamma W) = Complex.Gamma (bicomplexProj p W) := by
  fin_cases p <;> simp [bicomplexGamma_def]
/-- Whenever `IsUnit Y`, `bicomplexDiv X Y` equals genuine ring division `X * Ring.inverse Y`. -/
theorem bicomplexDiv_eq_mul_ringInverse {X Y : Bicomplex} (hY : IsUnit Y) :
    bicomplexDiv X Y = X * Ring.inverse Y := by
  have hne := (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 Y).mp hY
  rw [Multicomplex.ringInverse_eq_sum_canonIdem 1 hne]
  apply bicomplex_ext <;> simp [Fin.sum_univ_two, Multicomplex.projℂ_canonIdem, div_eq_mul_inv]
/-- `bicomplexExp W` is always a unit in `Bicomplex`. -/
theorem isUnit_bicomplexExp (W : Bicomplex) : IsUnit (bicomplexExp W) := by
  rw [Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1]; intro p
  change bicomplexProj p (bicomplexExp W) ≠ 0
  rw [bicomplexProj_exp]; exact Complex.exp_ne_zero _
/-- Unit criterion and complex-pair pole relation for `bicomplexGamma W`. -/
theorem isUnit_bicomplexGamma_iff (W : Bicomplex) :
    (IsUnit (bicomplexGamma W) ↔ BicomplexGammaNonPole W) ∧
      (∀ p q : ℕ, (bicomplexProj 0 W = -(p : ℂ) ∧ bicomplexProj 1 W = -(q : ℂ)) ↔
        (bicomplexComplexRe W = -(((p : ℂ) + (q : ℂ)) / 2) ∧
          bicomplexComplexIm W = Complex.I * (((q : ℂ) - (p : ℂ)) / 2))) := by
  refine ⟨?_, fun p q ↦ ?_⟩
  · rw [Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1]
    change (∀ p : Fin 2, bicomplexProj p (bicomplexGamma W) ≠ 0) ↔
      ∀ (p : Fin 2) (m : ℕ), bicomplexProj p W ≠ -(m : ℂ)
    simp only [bicomplexProj_gamma, ne_eq, Complex.Gamma_eq_zero_iff, not_exists]
  · rw [bicomplexProj_zero_eq_complexRe_sub, bicomplexProj_one_eq_complexRe_add]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination (h0 + h1) / 2, ?_⟩, fun ⟨hc, hd⟩ ↦ ?_⟩
    · exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) Complex.I_ne_zero)
        (by linear_combination h0 - h1 + (((q : ℂ) - (p : ℂ)) * hI))
    · rw [hc, hd]; exact ⟨by linear_combination -(((q : ℂ) - (p : ℂ)) / 2) * hI,
        by linear_combination (((q : ℂ) - (p : ℂ)) / 2) * hI⟩
/-- Functional equation $\Gamma_b(W + 1) = W \Gamma_b(W)$ for invertible $W \in \mathbb{BC}$. -/
theorem bicomplexGamma_add_one {W : Bicomplex} (hW : IsUnit W) :
    bicomplexGamma (W + 1) = W * bicomplexGamma W := by
  have hne := (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 W).mp hW
  exact bicomplex_ext (by simp [Complex.Gamma_add_one _ (hne 0)])
    (by simp [Complex.Gamma_add_one _ (hne 1)])
/-- `N`-th partial Euler–Weierstrass product for $\Gamma_b(W)$. -/
noncomputable def bicomplexGammaEulerSeq (W : Bicomplex) (N : ℕ) : Bicomplex :=
  bicomplexDiv 1 (W * bicomplexExp (Real.eulerMascheroniConstant • W)) *
    ∏ n ∈ Finset.range N, (bicomplexDiv (((n + 1 : ℕ) : ℂ) • 1)
      ((((n + 1 : ℕ) : ℂ) • 1) + W) * bicomplexExp ((((n + 1 : ℕ) : ℂ)⁻¹) • W))
theorem bicomplexGammaEulerSeq_def (W : Bicomplex) (N : ℕ) :
    bicomplexGammaEulerSeq W N =
      bicomplexDiv 1 (W * bicomplexExp (Real.eulerMascheroniConstant • W)) *
        ∏ n ∈ Finset.range N, (bicomplexDiv (((n + 1 : ℕ) : ℂ) • 1)
          ((((n + 1 : ℕ) : ℂ) • 1) + W) * bicomplexExp ((((n + 1 : ℕ) : ℂ)⁻¹) • W)) := by
  rfl
private lemma sum_inv_succ_eq_harmonic_complex (N : ℕ) :
    (∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℂ)⁻¹)) = ((harmonic N : ℚ) : ℂ) := by
  induction N with
  | zero => simp [harmonic_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
private lemma tendsto_complex_gammaEulerSeq {w : ℂ} (hw : ∀ m : ℕ, w ≠ -(m : ℂ)) :
    Tendsto (fun N : ℕ ↦
      (1 / (w * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * w))) *
        ∏ n ∈ Finset.range N, ((((n + 1 : ℕ) : ℂ) / ((((n + 1 : ℕ) : ℂ) + w))) *
          Complex.exp ((((n + 1 : ℕ) : ℂ)⁻¹) * w))) atTop (𝓝 (Complex.Gamma w)) := by
  have hw0 : w ≠ 0 := by simpa using hw 0
  have hlim_sub : Tendsto (fun N : ℕ ↦
      (harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant) atTop (𝓝 0) := by
    rw [← sub_self Real.eulerMascheroniConstant]
    exact Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant
  have hlim_exp : Tendsto (fun N : ℕ ↦ Complex.exp (w *
      ((((harmonic N : ℝ) - Real.log N -
        Real.eulerMascheroniConstant) : ℝ) : ℂ))) atTop (𝓝 1) := by
    rw [← Complex.exp_zero]; exact (Complex.continuous_exp.tendsto 0).comp
      (by simpa using ((Complex.continuous_ofReal.tendsto 0).comp hlim_sub).const_mul w)
  rw [← mul_one (Complex.Gamma w)]
  refine ((Complex.GammaSeq_tendsto_Gamma w).mul hlim_exp).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← Complex.exp_sum,
    show (∑ x ∈ Finset.range N, (((x + 1 : ℕ) : ℂ)⁻¹) * w) = w * ((harmonic N : ℝ) : ℂ) by
      rw [← Finset.sum_mul, sum_inv_succ_eq_harmonic_complex, ← Complex.ofReal_ratCast,
        mul_comm],
    show (∏ x ∈ Finset.range N, ((x + 1 : ℕ) : ℂ)) = (N.factorial : ℂ) by
      exact_mod_cast Finset.prod_range_add_one_eq_factorial N,
    Complex.GammaSeq, Complex.cpow_def_of_ne_zero hN_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hN_pos.le, mul_comm (Real.log N : ℂ) w,
    show (∏ j ∈ Finset.range (N + 1), (w + (j : ℂ))) =
        w * (∏ x ∈ Finset.range N, (((x + 1 : ℕ) : ℂ) + w)) by
      rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
      exact congrArg (w * ·) (Finset.prod_congr rfl fun x _ ↦ by push_cast; ring),
    show Complex.exp (w * (((harmonic N : ℝ) - Real.log N -
        Real.eulerMascheroniConstant : ℝ) : ℂ)) =
      Complex.exp (w * ((harmonic N : ℝ) : ℂ)) / (Complex.exp (w * (Real.log N : ℂ)) *
        Complex.exp ((Real.eulerMascheroniConstant : ℂ) * w)) by
      rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1; push_cast; ring]
  have hprod_ne : (∏ x ∈ Finset.range N, (((x + 1 : ℕ) : ℂ) + w)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ heq0 ↦ hw (x + 1) (by linear_combination heq0)
  field_simp [hw0, Complex.exp_ne_zero (w * (Real.log N : ℂ)), Complex.exp_ne_zero
    ((Real.eulerMascheroniConstant : ℂ) * w), hprod_ne]
private lemma bicomplexProj_gammaEulerSeq (p : Fin 2) (W : Bicomplex) (N : ℕ) :
    bicomplexProj p (bicomplexGammaEulerSeq W N) =
      (1 / (bicomplexProj p W * Complex.exp
        ((Real.eulerMascheroniConstant : ℂ) * bicomplexProj p W))) *
        ∏ n ∈ Finset.range N, ((((n + 1 : ℕ) : ℂ) / ((((n + 1 : ℕ) : ℂ) + bicomplexProj p W))) *
          Complex.exp ((((n + 1 : ℕ) : ℂ)⁻¹) * bicomplexProj p W)) := by
  rw [bicomplexGammaEulerSeq_def, map_mul, bicomplexProj_div, map_one, map_mul,
    bicomplexProj_exp, AlgHom.map_smul_of_tower, Complex.real_smul, map_prod]
  congr 1; refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [map_mul, bicomplexProj_div, map_smul, map_one, smul_eq_mul, mul_one, map_add, map_smul,
    map_one, smul_eq_mul, mul_one, bicomplexProj_exp, map_smul, smul_eq_mul]
/-- Convergence of the Euler–Weierstrass product to $\Gamma_b(W)$ away from poles. -/
theorem tendsto_bicomplexGammaEulerSeq {W : Bicomplex} (hW : BicomplexGammaNonPole W) :
    IsUnit (W * bicomplexExp (Real.eulerMascheroniConstant • W)) ∧
      (∀ n : ℕ, IsUnit ((((n + 1 : ℕ) : ℂ) • (1 : Bicomplex)) + W)) ∧
      Tendsto (bicomplexGammaEulerSeq W) atTop (𝓝 (bicomplexGamma W)) := by
  have hdenN (n : ℕ) : IsUnit ((((n + 1 : ℕ) : ℂ) • (1 : Bicomplex)) + W) :=
    (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 _).mpr fun p heq ↦ by
      change bicomplexProj p ((((n + 1 : ℕ) : ℂ) • 1) + W) = 0 at heq
      rw [map_add, map_smul, map_one, smul_eq_mul, mul_one] at heq
      exact hW.ne_neg_nat p (n + 1) (by linear_combination heq)
  refine ⟨((Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 W).mpr fun p ↦
    by simpa using hW.ne_neg_nat p 0).mul (isUnit_bicomplexExp _), hdenN, ?_⟩
  rw [bicomplexGamma_def]
  have hp (p : Fin 2) := (tendsto_complex_gammaEulerSeq (hW.ne_neg_nat p)).congr fun N ↦
    (bicomplexProj_gammaEulerSeq p W N).symm
  exact ((continuous_ofIdem.tendsto _).comp ((hp 0).prodMk_nhds (hp 1))).congr fun N ↦
    ofIdem_bicomplexProj (bicomplexGammaEulerSeq W N)

/-! ### Complex Stirling Asymptotics and Hyperbolic M-Test -/

/-- Complex Stirling asymptotic $\Gamma(w) / (\sqrt{2\pi}\, w^{w-1/2} e^{-w}) - 1 = O(1/|w|)$. -/
theorem isBigO_gamma_div_stirling_sub_one {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    (fun w : ℂ ↦ Complex.Gamma w /
        (((Real.sqrt (2 * Real.pi)) : ℂ) * w ^ (w - 1 / 2) * Complex.exp (-w)) - 1)
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | |w.arg| ≤ Real.pi - δ}] (fun w : ℂ ↦ ‖w‖⁻¹) := by
  have hcos : 0 < (1 - Real.cos δ) ^ 3 := by
    have hlt : Real.cos δ < 1 := by
      rw [← Real.cos_zero]; exact Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl,
        Real.pi_pos.le⟩) (Set.mem_Icc.mpr ⟨hδ.le, hδπ.le⟩) hδ
    positivity
  set C : ℝ := 2 / (1 - Real.cos δ) ^ 3
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_; rw [Filter.eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (max 1 C)] with w hw harg
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one ((le_max_left 1 C).trans hw)
  have hwC : C ≤ ‖w‖ := (le_max_right 1 C).trans hw
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hslit : w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; by_contra hnot; push Not at hnot
    have hre_lt : w.re < 0 := lt_of_le_of_ne hnot.1 fun heq ↦ hw_ne (Complex.ext heq hnot.2)
    rw [Complex.arg_eq_pi_iff.mpr ⟨hre_lt, hnot.2⟩, abs_of_pos Real.pi_pos] at harg; linarith
  set S : ℂ := (w - 1 / 2) * Complex.log w - w + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)
  have hexpS : Complex.exp S =
      ((Real.sqrt (2 * Real.pi)) : ℂ) * w ^ (w - 1 / 2) * Complex.exp (-w) := by
    rw [show ((Real.sqrt (2 * Real.pi)) : ℂ) =
        Complex.exp (((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) by
      rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]; ring_nf,
      Complex.cpow_def_of_ne_zero hw_ne, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp [S]; ring
  rw [← TauCeti.exp_logGamma hslit, ← hexpS, ← Complex.exp_sub]
  have hdiff_le : ‖TauCeti.logGamma w - S‖ ≤ C / ‖w‖ := by
    simpa [S, C, div_div] using TauCeti.norm_logGamma_sub_stirling_le hδ hδπ harg hw_ne
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), mul_assoc, ← div_eq_mul_inv]
  exact (Complex.norm_exp_sub_one_le (hdiff_le.trans ((div_le_one hw_pos).mpr hwC))).trans
    (by gcongr)
/-- Continuous `ℂ`-linear projection onto idempotent component `p`. -/
noncomputable def bicomplexProjCLM (p : Fin 2) : Bicomplex →L[ℂ] ℂ :=
  { (bicomplexProj p).toLinearMap with cont := continuous_bicomplexProj p }
/-- Continuous `ℂ`-linear idempotent reconstruction `(z₁, z₂) ↦ z₁ e₁ + z₂ e₂`. -/
noncomputable def ofIdemCLM : (ℂ × ℂ) →L[ℂ] Bicomplex :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight bicomplexE1 +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight bicomplexE2
@[simp] theorem bicomplexProjCLM_apply (p : Fin 2) (Z : Bicomplex) :
    bicomplexProjCLM p Z = bicomplexProj p Z := by rfl
@[simp] theorem ofIdemCLM_apply (z : ℂ × ℂ) : ofIdemCLM z = ofIdem z.1 z.2 := by
  rw [ofIdemCLM]
  exact (ofIdem_def z.1 z.2).symm
/-- Componentwise `HasSum` criterion in `Bicomplex`. -/
theorem hasSum_bicomplex_iff {F : ℕ → Bicomplex} {S : Bicomplex} :
    HasSum F S ↔ HasSum (fun k ↦ bicomplexProj 0 (F k)) (bicomplexProj 0 S) ∧
      HasSum (fun k ↦ bicomplexProj 1 (F k)) (bicomplexProj 1 S) := by
  refine ⟨fun h ↦ ⟨(bicomplexProjCLM 0).hasSum h, (bicomplexProjCLM 1).hasSum h⟩,
    fun ⟨h0, h1⟩ ↦ ?_⟩
  simpa only [ofIdemCLM_apply, ofIdem_bicomplexProj] using ofIdemCLM.hasSum (h0.prodMk h1)
/-- Componentwise `Summable` criterion in `Bicomplex`. -/
theorem summable_bicomplex_iff {F : ℕ → Bicomplex} :
    Summable F ↔ Summable (fun k ↦ bicomplexProj 0 (F k)) ∧
      Summable (fun k ↦ bicomplexProj 1 (F k)) := by
  refine ⟨fun ⟨S, hS⟩ ↦ by rw [hasSum_bicomplex_iff] at hS; exact ⟨⟨_, hS.1⟩, ⟨_, hS.2⟩⟩,
    fun ⟨⟨s₀, hs₀⟩, ⟨s₁, hs₁⟩⟩ ↦ ⟨ofIdem s₀ s₁, ?_⟩⟩
  rw [hasSum_bicomplex_iff]; simpa using And.intro hs₀ hs₁
/-- Absolute hyperbolic convergence of $\sum_{k=0}^\infty F_k$ via $|F_k|_h$. -/
def HyperbolicAbsConvergent (F : ℕ → Bicomplex) : Prop :=
  ∀ p : Fin 2, Summable fun k : ℕ ↦ hyperbolicProj p (hyperbolicNorm (F k))
@[simp] theorem hyperbolicAbsConvergent_def_iff (F : ℕ → Bicomplex) :
    HyperbolicAbsConvergent F ↔
      ∀ p : Fin 2, Summable fun k : ℕ ↦ hyperbolicProj p (hyperbolicNorm (F k)) := by
  rfl
/-- Equivalence of `HyperbolicAbsConvergent` with component and Euclidean norm summability. -/
theorem hyperbolicAbsConvergent_iff (F : ℕ → Bicomplex) :
    (HyperbolicAbsConvergent F ↔
        Summable (fun k ↦ ‖bicomplexProj 0 (F k)‖) ∧
          Summable (fun k ↦ ‖bicomplexProj 1 (F k)‖)) ∧
      (HyperbolicAbsConvergent F ↔ Summable fun k ↦ ‖F k‖) ∧
      (HyperbolicAbsConvergent F → Summable F) := by
  have hcomp : HyperbolicAbsConvergent F ↔ Summable (fun k ↦ ‖bicomplexProj 0 (F k)‖) ∧
      Summable (fun k ↦ ‖bicomplexProj 1 (F k)‖) := by
    rw [hyperbolicAbsConvergent_def_iff, Fin.forall_fin_two]
    simp [Multicomplex.projPerplex_mplexNorm]
  have heucl : HyperbolicAbsConvergent F ↔ Summable fun k ↦ ‖F k‖ := by
    rw [hcomp]; refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun hF ↦ ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (h0.add h1)
      have hsq : ‖F k‖ ^ 2 ≤ (‖bicomplexProj 0 (F k)‖ + ‖bicomplexProj 1 (F k)‖) ^ 2 := by
        rw [(bicomplex_norm_sq_eq (F k)).1]
        nlinarith [norm_nonneg (bicomplexProj 0 (F k)), norm_nonneg (bicomplexProj 1 (F k))]
      exact le_of_sq_le_sq hsq (by positivity)
    · have hle : ∀ (p : Fin 2) (k : ℕ), ‖bicomplexProj p (F k)‖ ≤ Real.sqrt 2 * ‖F k‖ :=
        fun p k ↦ le_of_sq_le_sq (by
          rw [mul_pow, Real.sq_sqrt zero_le_two, (bicomplex_norm_sq_eq (F k)).1]
          fin_cases p <;>
            · simp only [Fin.zero_eta, Fin.mk_one]
              nlinarith [sq_nonneg ‖bicomplexProj 0 (F k)‖,
                sq_nonneg ‖bicomplexProj 1 (F k)‖]) (by positivity)
      exact ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle 0) (hF.mul_left _),
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle 1) (hF.mul_left _)⟩
  exact ⟨hcomp, heucl, fun h ↦ (heucl.mp h).of_norm⟩
/-- Uniform absolute hyperbolic convergence on $S$ via a summable majorant in $\mathbb{D}^+$. -/
def HyperbolicUniformAbsConvergentOn (F : Bicomplex → ℕ → Bicomplex) (S : Set Bicomplex) : Prop :=
  ∃ M : ℕ → Hyperbolic, (∀ k, 0 ≤ M k) ∧
    (∀ p : Fin 2, Summable fun k ↦ hyperbolicProj p (M k)) ∧
    ∀ Z ∈ S, ∀ k : ℕ, hyperbolicNorm (F Z k) ≤ M k
theorem hyperbolicUniformAbsConvergentOn_iff (F : Bicomplex → ℕ → Bicomplex)
    (S : Set Bicomplex) :
    HyperbolicUniformAbsConvergentOn F S ↔
      ∃ M : ℕ → Hyperbolic, (∀ k, 0 ≤ M k) ∧
        (∀ p : Fin 2, Summable fun k ↦ hyperbolicProj p (M k)) ∧
        ∀ Z ∈ S, ∀ k : ℕ, hyperbolicNorm (F Z k) ≤ M k := by
  rfl
/-- Hyperbolic Weierstrass M-test yielding pointwise absolute and uniform convergence on `S`. -/
theorem tendstoUniformlyOn_of_hyperbolicUniformAbsConvergentOn {F : Bicomplex → ℕ → Bicomplex}
    {S : Set Bicomplex} (h : HyperbolicUniformAbsConvergentOn F S) :
    (∀ Z ∈ S, HyperbolicAbsConvergent (F Z)) ∧
      TendstoUniformlyOn (fun N : ℕ ↦ fun Z : Bicomplex ↦ ∑ k ∈ Finset.range N, F Z k)
        (fun Z : Bicomplex ↦ ∑' k : ℕ, F Z k) atTop S := by
  obtain ⟨M, _, hMsum, hMle⟩ := (hyperbolicUniformAbsConvergentOn_iff F S).mp h
  refine ⟨fun Z hZ p ↦ Summable.of_nonneg_of_le
    (fun k ↦ by rw [Multicomplex.projPerplex_mplexNorm]; positivity)
    (fun k ↦ (Multicomplex.le_iff_forall_projPerplex_le.mp (hMle Z hZ k)) p) (hMsum p), ?_⟩
  set u : ℕ → ℝ := fun k ↦ hyperbolicProj 0 (M k) + hyperbolicProj 1 (M k)
  have hbound : ∀ k : ℕ, ∀ Z ∈ S, ‖F Z k‖ ≤ u k := fun k Z hZ ↦ by
    have hp (p : Fin 2) : ‖bicomplexProj p (F Z k)‖ ≤ hyperbolicProj p (M k) := by
      simpa [Multicomplex.projPerplex_mplexNorm] using
        (Multicomplex.le_iff_forall_projPerplex_le.mp (hMle Z hZ k)) p
    refine le_of_sq_le_sq ?_ (add_nonneg ((norm_nonneg _).trans (hp 0))
      ((norm_nonneg _).trans (hp 1)))
    rw [(bicomplex_norm_sq_eq (F Z k)).1]; dsimp [u]
    nlinarith [hp 0, hp 1, norm_nonneg (bicomplexProj 0 (F Z k)),
      norm_nonneg (bicomplexProj 1 (F Z k))]
  have htsum := tendstoUniformlyOn_tsum ((hMsum 0).add (hMsum 1)) (f := fun k Z ↦ F Z k) hbound
  rw [Metric.tendstoUniformlyOn_iff] at htsum ⊢
  exact fun ε hε ↦ tendsto_finset_range.eventually (htsum ε hε)

end Papers.arxiv_2602_23764
