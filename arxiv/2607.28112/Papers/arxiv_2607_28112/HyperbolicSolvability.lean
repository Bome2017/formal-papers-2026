module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.HyperbolicAdmissible
public import Papers.arxiv_2607_28112.HyperbolicFourierSlice
public import Papers.arxiv_2607_28112.HyperbolicODE
public import Papers.arxiv_2607_28112.KomatsuPaleyWiener
public import Papers.arxiv_2607_28112.PDOGrowthRelations

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Hyperbolic Local Solvability (`Theorem \ref{Thm12igeneral}`)

Formalizes Section 4.3 main solvability theorem
`Theorem \ref{Thm12igeneral}` for both the Roumieu case (`\eqref{Thm12igeneralequ}`) and the
Beurling case (`\eqref{Thm12igeneralequbeur}`) via the partial inverse Fourier representation
`solU` and Komatsu's Paley–Wiener estimates, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2607_28112.solU`, `solU_def`, `solU_zero_zero_eq_invFourier1D`,
  `hasFDerivAt_solU`, `contDiff_solU`, `partialDerivVec_solU_zero_one`, `eval_hyperbolicPDO_solU`.
- `Papers.arxiv_2607_28112.thm12igeneral_roumieu`,
  `Papers.arxiv_2607_28112.thm12igeneral_beurling`: `Theorem \ref{Thm12igeneral}` `(a)` and
  `(b)` yielding both `{M, L}`- and `(M, L)`-local solvability of `hyperbolicPDO U a b p q k` at
  `(0, 0)` and global spatial `ℬ_{L, h}(ℝ)` estimates uniform in `t ∈ ℝ` (requiring log-convexity
  and non-quasianalyticity on `M` and `L` as in `Definition \ref{locsovdef}`, while dropping
  unused normalization on `M, N, N^1, L` and unused log-convexity on `N, N^1`).

## Source correspondence & errata

- `Convolvedweights.tex`: Section 4.3
  (`Theorem \ref{Thm12igeneral}`, `\eqref{Oliaroequ24}`, `\eqref{mainthmfinalequ}`,
  `\eqref{Thm12igeneralequ}`, `\eqref{Thm12igeneralequbeur}`).
- Errata: None.
-/

public section

namespace Papers.arxiv_2607_28112

open Complex Filter Finset MeasureTheory MultiIndex Real Set TopologicalSpace
open scoped ContDiff Distributions Topology

noncomputable section HyperbolicSolvabilityImpl

/-! ### Part 1: Inverse Partial Fourier Solution `solU` and PDE Identity -/

/-- Partial inverse Fourier integral representation `solU` of `∂_t^j D_x^n u(t, x)`
(`\eqref{Oliaroequ24}`). -/
noncomputable def solU (a b : ℝ) (p q k : ℕ) (T : ℝ) (f : (Fin 2 → ℝ) → ℂ) (j n : ℕ)
    (v : Fin 2 → ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ ξ : ℝ, (Complex.I * (ξ : ℂ)) ^ n *
    Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) * iteratedDeriv j (uHat a b p q k T f ξ) (v 0)

theorem solU_def (a b : ℝ) (p q k : ℕ) (T : ℝ) (f : (Fin 2 → ℝ) → ℂ) (j n : ℕ)
    (v : Fin 2 → ℝ) :
    solU a b p q k T f j n v =
      (2 * Real.pi)⁻¹ • ∫ ξ : ℝ, (Complex.I * (ξ : ℂ)) ^ n *
        Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
          iteratedDeriv j (uHat a b p q k T f ξ) (v 0) := by rfl

/-- At `(j, n) = (0, 0)`, `solU` coincides with the 1D inverse Fourier transform in `x`. -/
theorem solU_zero_zero_eq_invFourier1D (a b : ℝ) (p q k : ℕ) (T : ℝ) (f : (Fin 2 → ℝ) → ℂ)
    (v : Fin 2 → ℝ) :
    solU a b p q k T f 0 0 v = invFourier1D (fun ξ ↦ uHat a b p q k T f ξ (v 0)) (v 1) := by
  simp only [solU_def, invFourier1D_def, pow_zero, one_mul, iteratedDeriv_zero]

/-- Complex-valued coordinate projection `(Fin 2 → ℝ) →L[ℝ] ℂ` for component `i`. -/
noncomputable def coordProjC (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)

theorem coordProjC_def (i : Fin 2) :
    coordProjC i =
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) := by
  rfl

@[simp, grind =] theorem coordProjC_apply (i : Fin 2) (w : Fin 2 → ℝ) :
    coordProjC i w = (w i : ℂ) := by rfl

private lemma norm_coordProjC_le (i : Fin 2) : ‖coordProjC i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simpa [coordProjC, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm w i

private lemma integrable_of_poly_decay {j m : ℕ} {g : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hg_cont : Continuous g) (hbd : ∀ ξ : ℝ, (1 + |ξ|) ^ (m + 2) * ‖g ξ‖ ≤ B) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ m * ‖g ξ‖) volume := by
  refine (integrable_inv_one_add_sq.const_mul (2 * B)).mono'
    ((by fun_prop : Continuous fun ξ : ℝ ↦ |ξ| ^ m).mul hg_cont.norm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have h1ξ : 0 < 1 + |ξ| := by positivity
  have hsq : 0 < 1 + ξ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _))]
  have hpow : |ξ| ^ m ≤ (1 + |ξ|) ^ m :=
    pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) m
  have hm : |ξ| ^ m * ‖g ξ‖ * (1 + |ξ|) ^ 2 ≤ B := by
    calc |ξ| ^ m * ‖g ξ‖ * (1 + |ξ|) ^ 2
        ≤ (1 + |ξ|) ^ m * ‖g ξ‖ * (1 + |ξ|) ^ 2 := by gcongr
      _ = (1 + |ξ|) ^ (m + 2) * ‖g ξ‖ := by rw [pow_add]; ring
      _ ≤ B := hbd ξ
  have hm2 : |ξ| ^ m * ‖g ξ‖ ≤ B * ((1 + |ξ|) ^ 2)⁻¹ := by
    rwa [← div_eq_mul_inv, le_div_iff₀ (pow_pos h1ξ 2)]
  have hinv : ((1 + |ξ|) ^ 2)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
    calc ((1 + |ξ|) ^ 2)⁻¹ = 2 * (2 * (1 + |ξ|) ^ 2)⁻¹ := by field_simp
      _ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by gcongr; nlinarith [sq_abs ξ, abs_nonneg ξ]
  have _ := j
  exact hm2.trans (by
    calc B * ((1 + |ξ|) ^ 2)⁻¹ ≤ B * (2 * (1 + ξ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv hB
      _ = 2 * B * (1 + ξ ^ 2)⁻¹ := by ring)

/-- Total `ℝ`-Fréchet differentiability of `solU ... j n` in `(t, x)`. -/
theorem hasFDerivAt_solU {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (a b : ℝ) (p q k : ℕ) {N : ℕ → ℝ} (hNw : IsWeightSeq1D N) {c₁ C₀ : ℝ} (hc₁ : 0 < c₁)
    (hu_exp : ∀ ξ t : ℝ, ‖uHat a b p q k T f ξ t‖ ≤ C₀ * Real.exp (-assocFun1D N (c₁ * |ξ|)))
    (j n : ℕ) (v₀ : Fin 2 → ℝ) :
    HasFDerivAt (solU a b p q k T f j n)
      ((solU a b p q k T f (j + 1) n v₀) • coordProjC 0 +
        (solU a b p q k T f j (n + 1) v₀) • coordProjC 1) v₀ := by
  let F : (Fin 2 → ℝ) → ℝ → ℂ := fun v ξ ↦
    (Complex.I * (ξ : ℂ)) ^ n * Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
      iteratedDeriv j (uHat a b p q k T f ξ) (v 0)
  let c1 : (Fin 2 → ℝ) → ℝ → ℂ := fun v ξ ↦
    (Complex.I * (ξ : ℂ)) ^ n * Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
      iteratedDeriv (j + 1) (uHat a b p q k T f ξ) (v 0)
  let c2 : (Fin 2 → ℝ) → ℝ → ℂ := fun v ξ ↦
    (Complex.I * (ξ : ℂ)) ^ (n + 1) * Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
      iteratedDeriv j (uHat a b p q k T f ξ) (v 0)
  let F' : (Fin 2 → ℝ) → ℝ → ((Fin 2 → ℝ) →L[ℝ] ℂ) := fun v ξ ↦
    (c1 v ξ) • coordProjC 0 + (c2 v ξ) • coordProjC 1
  have hcont_c (r m : ℕ) (t : ℝ) : Continuous fun ξ : ℝ ↦
      (Complex.I * (ξ : ℂ)) ^ m * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
        iteratedDeriv r (uHat a b p q k T f ξ) t := by
    have h1 : Continuous fun ξ : ℝ ↦ iteratedDeriv r (uHat a b p q k T f ξ) t :=
      (continuous_iteratedDeriv_uHat hbox hf_cd hsupp a b p q k r).comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ t))
    exact (by fun_prop : Continuous fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) ^ m *
      Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))).mul h1
  have hcont_u (r : ℕ) (t : ℝ) : Continuous fun ξ : ℝ ↦
      iteratedDeriv r (uHat a b p q k T f ξ) t :=
    (continuous_iteratedDeriv_uHat hbox hf_cd hsupp a b p q k r).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ t))
  have hF_meas (v : Fin 2 → ℝ) : AEStronglyMeasurable (F v) volume := by
    have hc : Continuous fun ξ : ℝ ↦ F v ξ :=
      (by fun_prop : Continuous fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) ^ n *
        Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ))).mul (hcont_u j (v 0))
    exact hc.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' v₀) volume := by
    have hc1 : Continuous fun ξ : ℝ ↦ c1 v₀ ξ :=
      (by fun_prop : Continuous fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) ^ n *
        Complex.exp (Complex.I * (ξ : ℂ) * (v₀ 1 : ℂ))).mul (hcont_u (j + 1) (v₀ 0))
    have hc2 : Continuous fun ξ : ℝ ↦ c2 v₀ ξ :=
      (by fun_prop : Continuous fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) ^ (n + 1) *
        Complex.exp (Complex.I * (ξ : ℂ) * (v₀ 1 : ℂ))).mul (hcont_u j (v₀ 0))
    exact ((hc1.smul continuous_const).add (hc2.smul continuous_const)).aestronglyMeasurable
  let T₀ : ℝ := |v₀ 0| + 1
  obtain ⟨B₁, hB₁, hbd₁⟩ := uHat_poly_decay hbox hf_cd hsupp a b p q k hNw hc₁ hu_exp T₀ (j + 1)
    (n + 2)
  obtain ⟨B₂, hB₂, hbd₂⟩ := uHat_poly_decay hbox hf_cd hsupp a b p q k hNw hc₁ hu_exp T₀ j (n + 3)
  obtain ⟨B₀, hB₀, hbd₀⟩ := uHat_poly_decay hbox hf_cd hsupp a b p q k hNw hc₁ hu_exp T₀ j (n + 2)
  have hv_mem : ∀ v ∈ Metric.ball v₀ 1, v 0 ∈ Icc (-T₀) T₀ := fun v hv ↦ by
    have hdiff : |v 0 - v₀ 0| ≤ ‖v - v₀‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - v₀) 0
    have hlt : |v 0 - v₀ 0| < 1 := hdiff.trans_lt (Metric.mem_ball.mp hv)
    have h1 : |v 0| ≤ T₀ := by
      calc |v 0| = |(v 0 - v₀ 0) + v₀ 0| := by ring_nf
        _ ≤ |v 0 - v₀ 0| + |v₀ 0| := abs_add_le _ _
        _ ≤ 1 + |v₀ 0| := add_le_add hlt.le le_rfl
        _ = T₀ := by ring
    exact abs_le.mp h1
  have hv₀_mem : v₀ 0 ∈ Icc (-T₀) T₀ := hv_mem v₀ (Metric.mem_ball_self one_pos)
  have hnorm_cexp (m : ℕ) (x : ℝ) (ξ : ℝ) :
      ‖(Complex.I * (ξ : ℂ)) ^ m * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = |ξ| ^ m := by
    have hre : (Complex.I * (ξ : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have hF_int : Integrable (F v₀) volume := by
    have hint0 := integrable_of_poly_decay (j := j) hB₀ (hcont_u j (v₀ 0))
      (fun ξ ↦ hbd₀ ξ (v₀ 0) hv₀_mem)
    refine hint0.mono' (hF_meas v₀) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F]; rw [norm_mul, hnorm_cexp n (v₀ 1) ξ]
  let bound : ℝ → ℝ := fun ξ ↦ 2 * (B₁ + B₂) * (1 + ξ ^ 2)⁻¹
  have hbound_int : Integrable bound volume := integrable_inv_one_add_sq.const_mul _
  have hbound : ∀ᵐ ξ ∂volume, ∀ v ∈ Metric.ball v₀ 1, ‖F' v ξ‖ ≤ bound ξ :=
    Filter.Eventually.of_forall fun ξ v hv ↦ by
      have hv0 := hv_mem v hv
      have hn1 : ‖(c1 v ξ) • coordProjC 0‖ ≤ 2 * B₁ * (1 + ξ ^ 2)⁻¹ := by
        refine (ContinuousLinearMap.opNorm_smul_le (c1 v ξ) (coordProjC 0)).trans ?_
        have hce : ‖c1 v ξ‖ = |ξ| ^ n * ‖iteratedDeriv (j + 1) (uHat a b p q k T f ξ) (v 0)‖ := by
          dsimp only [c1]; rw [norm_mul, hnorm_cexp n (v 1) ξ]
        have h1ξ : 0 < 1 + |ξ| := by positivity
        have hpow : |ξ| ^ n ≤ (1 + |ξ|) ^ n :=
          pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) n
        have hstep : |ξ| ^ n * ‖iteratedDeriv (j + 1) (uHat a b p q k T f ξ) (v 0)‖ *
            (1 + |ξ|) ^ 2 ≤ B₁ := by
          calc |ξ| ^ n * ‖iteratedDeriv (j + 1) (uHat a b p q k T f ξ) (v 0)‖ * (1 + |ξ|) ^ 2
              ≤ (1 + |ξ|) ^ n * ‖iteratedDeriv (j + 1) (uHat a b p q k T f ξ) (v 0)‖ *
                  (1 + |ξ|) ^ 2 := by gcongr
            _ = (1 + |ξ|) ^ (n + 2) *
                  ‖iteratedDeriv (j + 1) (uHat a b p q k T f ξ) (v 0)‖ := by rw [pow_add]; ring
            _ ≤ B₁ := hbd₁ ξ (v 0) hv0
        have hdiv : |ξ| ^ n * ‖iteratedDeriv (j + 1) (uHat a b p q k T f ξ) (v 0)‖ ≤
            B₁ * ((1 + |ξ|) ^ 2)⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀ (pow_pos h1ξ 2)]
        have hinv : ((1 + |ξ|) ^ 2)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
          have hsq : 0 < 1 + ξ ^ 2 := by positivity
          calc ((1 + |ξ|) ^ 2)⁻¹ = 2 * (2 * (1 + |ξ|) ^ 2)⁻¹ := by field_simp
            _ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
                gcongr; nlinarith [sq_abs ξ, abs_nonneg ξ]
        calc ‖c1 v ξ‖ * ‖coordProjC 0‖
            = |ξ| ^ n * ‖iteratedDeriv (j + 1) (uHat a b p q k T f ξ) (v 0)‖ * ‖coordProjC 0‖ := by
              rw [hce]
          _ ≤ |ξ| ^ n * ‖iteratedDeriv (j + 1) (uHat a b p q k T f ξ) (v 0)‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_coordProjC_le 0) (by positivity)
          _ = |ξ| ^ n * ‖iteratedDeriv (j + 1) (uHat a b p q k T f ξ) (v 0)‖ := mul_one _
          _ ≤ B₁ * ((1 + |ξ|) ^ 2)⁻¹ := hdiv
          _ ≤ B₁ * (2 * (1 + ξ ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hB₁
          _ = 2 * B₁ * (1 + ξ ^ 2)⁻¹ := by ring
      have hn2 : ‖(c2 v ξ) • coordProjC 1‖ ≤ 2 * B₂ * (1 + ξ ^ 2)⁻¹ := by
        refine (ContinuousLinearMap.opNorm_smul_le (c2 v ξ) (coordProjC 1)).trans ?_
        have hce : ‖c2 v ξ‖ = |ξ| ^ (n + 1) * ‖iteratedDeriv j (uHat a b p q k T f ξ) (v 0)‖ := by
          dsimp only [c2]; rw [norm_mul, hnorm_cexp (n + 1) (v 1) ξ]
        have h1ξ : 0 < 1 + |ξ| := by positivity
        have hpow : |ξ| ^ (n + 1) ≤ (1 + |ξ|) ^ (n + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) (n + 1)
        have hstep : |ξ| ^ (n + 1) * ‖iteratedDeriv j (uHat a b p q k T f ξ) (v 0)‖ *
            (1 + |ξ|) ^ 2 ≤ B₂ := by
          calc |ξ| ^ (n + 1) * ‖iteratedDeriv j (uHat a b p q k T f ξ) (v 0)‖ * (1 + |ξ|) ^ 2
              ≤ (1 + |ξ|) ^ (n + 1) * ‖iteratedDeriv j (uHat a b p q k T f ξ) (v 0)‖ *
                  (1 + |ξ|) ^ 2 := by gcongr
            _ = (1 + |ξ|) ^ (n + 3) * ‖iteratedDeriv j (uHat a b p q k T f ξ) (v 0)‖ := by
                rw [pow_add]; ring
            _ ≤ B₂ := hbd₂ ξ (v 0) hv0
        have hdiv : |ξ| ^ (n + 1) * ‖iteratedDeriv j (uHat a b p q k T f ξ) (v 0)‖ ≤
            B₂ * ((1 + |ξ|) ^ 2)⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀ (pow_pos h1ξ 2)]
        have hinv : ((1 + |ξ|) ^ 2)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
          have hsq : 0 < 1 + ξ ^ 2 := by positivity
          calc ((1 + |ξ|) ^ 2)⁻¹ = 2 * (2 * (1 + |ξ|) ^ 2)⁻¹ := by field_simp
            _ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
                gcongr; nlinarith [sq_abs ξ, abs_nonneg ξ]
        calc ‖c2 v ξ‖ * ‖coordProjC 1‖
            = |ξ| ^ (n + 1) * ‖iteratedDeriv j (uHat a b p q k T f ξ) (v 0)‖ * ‖coordProjC 1‖ := by
              rw [hce]
          _ ≤ |ξ| ^ (n + 1) * ‖iteratedDeriv j (uHat a b p q k T f ξ) (v 0)‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_coordProjC_le 1) (by positivity)
          _ = |ξ| ^ (n + 1) * ‖iteratedDeriv j (uHat a b p q k T f ξ) (v 0)‖ := mul_one _
          _ ≤ B₂ * ((1 + |ξ|) ^ 2)⁻¹ := hdiv
          _ ≤ B₂ * (2 * (1 + ξ ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hB₂
          _ = 2 * B₂ * (1 + ξ ^ 2)⁻¹ := by ring
      exact (norm_add_le _ _).trans ((add_le_add hn1 hn2).trans_eq (by dsimp only [bound]; ring))
  have hdiff : ∀ᵐ ξ ∂volume, ∀ v ∈ Metric.ball v₀ 1,
      HasFDerivAt (fun w ↦ F w ξ) (F' v ξ) v :=
    Filter.Eventually.of_forall fun ξ v _ ↦ by
      have hg1 : HasFDerivAt
          (fun w : Fin 2 → ℝ ↦
            (Complex.I * (ξ : ℂ)) ^ n * Complex.exp (Complex.I * (ξ : ℂ) * (w 1 : ℂ)))
          (((Complex.I * (ξ : ℂ)) ^ (n + 1) * Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ))) •
            coordProjC 1) v := by
        have hlin : HasFDerivAt (fun w : Fin 2 → ℝ ↦ Complex.I * (ξ : ℂ) * (w 1 : ℂ))
            ((Complex.I * (ξ : ℂ)) • coordProjC 1) v := by
          refine ((coordProjC 1).hasFDerivAt (x := v) |>.const_mul
            (Complex.I * (ξ : ℂ))).congr_fderiv ?_
          exact ContinuousLinearMap.ext fun w ↦ by simp [coordProjC, smul_apply]
        have hexp := ((Complex.hasDerivAt_exp _).comp_hasFDerivAt v hlin).const_mul
          ((Complex.I * (ξ : ℂ)) ^ n)
        refine hexp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp only [smul_apply, smul_eq_mul, pow_succ']
        ring
      have hg2 : HasFDerivAt
          (fun w : Fin 2 → ℝ ↦ iteratedDeriv j (uHat a b p q k T f ξ) (w 0))
          ((iteratedDeriv (j + 1) (uHat a b p q k T f ξ) (v 0)) • coordProjC 0) v := by
        have hu_cd := contDiff_uHat hbox hf_cd hsupp a b p q k ξ
        have hu_d : HasDerivAt (iteratedDeriv j (uHat a b p q k T f ξ))
            (iteratedDeriv (j + 1) (uHat a b p q k T f ξ) (v 0)) (v 0) := by
          rw [iteratedDeriv_succ]
          exact (hu_cd.differentiable_iteratedDeriv j
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))).differentiableAt.hasDerivAt
        have hcomp := hu_d.hasFDerivAt.comp v
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
        refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp [coordProjC, smul_apply, Complex.real_smul]
        ring
      convert hg1.mul hg2 using 1
      refine ContinuousLinearMap.ext fun w ↦ ?_
      dsimp only [F', c1, c2]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
  have hder := (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds v₀ one_pos)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound hbound_int hdiff).const_smul
    (2 * Real.pi)⁻¹
  have hF'_int : Integrable (F' v₀) volume :=
    hbound_int.mono' hF'_meas (hbound.mono fun ξ hξ ↦ hξ v₀ (Metric.mem_ball_self one_pos))
  have hc1_int : Integrable (c1 v₀) volume := by
    have hint1 := integrable_of_poly_decay (j := j + 1) hB₁ (hcont_u (j + 1) (v₀ 0))
      (fun ξ ↦ hbd₁ ξ (v₀ 0) hv₀_mem)
    refine hint1.mono' (((by fun_prop : Continuous fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) ^ n *
      Complex.exp (Complex.I * (ξ : ℂ) * (v₀ 1 : ℂ))).mul
      (hcont_u (j + 1) (v₀ 0))).aestronglyMeasurable) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [c1]; rw [norm_mul, hnorm_cexp n (v₀ 1) ξ]
  have hc2_int : Integrable (c2 v₀) volume := by
    have hint2 := integrable_of_poly_decay (j := j) hB₂ (hcont_u j (v₀ 0))
      (fun ξ ↦ hbd₂ ξ (v₀ 0) hv₀_mem)
    refine hint2.mono' (((by fun_prop : Continuous fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) ^ (n + 1) *
      Complex.exp (Complex.I * (ξ : ℂ) * (v₀ 1 : ℂ))).mul
      (hcont_u j (v₀ 0))).aestronglyMeasurable) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [c2]; rw [norm_mul, hnorm_cexp (n + 1) (v₀ 1) ξ]
  refine hder.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [smul_apply, ContinuousLinearMap.integral_apply hF'_int]
  have hF'w : (fun ξ : ℝ ↦ F' v₀ ξ w) =
      fun ξ ↦ ((c1 v₀ ξ) * ((w 0 : ℝ) : ℂ)) + ((c2 v₀ ξ) * ((w 1 : ℝ) : ℂ)) := funext fun ξ ↦ by
    simp [F', coordProjC, smul_eq_mul]
  rw [hF'w, integral_add (hc1_int.mul_const _) (hc2_int.mul_const _),
    integral_mul_const, integral_mul_const]
  simp only [solU_def, add_apply, smul_apply, coordProjC, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, real_smul]
  ring

/-- `C^∞` smoothness of `solU a b p q k T f j n` on `ℝ^2`. -/
theorem contDiff_solU {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (a b : ℝ) (p q k : ℕ) {N : ℕ → ℝ} (hNw : IsWeightSeq1D N) {c₁ C₀ : ℝ} (hc₁ : 0 < c₁)
    (hu_exp : ∀ ξ t : ℝ, ‖uHat a b p q k T f ξ t‖ ≤ C₀ * Real.exp (-assocFun1D N (c₁ * |ξ|)))
    (j n : ℕ) : ContDiff ℝ ∞ (solU a b p q k T f j n) := by
  let toLin (L : (Fin 2 → ℝ) →L[ℝ] ℂ) : ℂ →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ z • L
        map_add' := fun z w ↦ by ext v; simp [add_mul]
        map_smul' := fun r z ↦ by ext v; simp [mul_assoc] }
  refine contDiff_infty.mpr fun m ↦ ?_
  induction m generalizing j n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun v ↦
      (hasFDerivAt_solU hbox hf_cd hsupp a b p q k hNw hc₁ hu_exp j n v).continuousAt)
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun v ↦ (hasFDerivAt_solU hbox hf_cd hsupp a b p q k hNw hc₁ hu_exp j n
      v).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    have hfd : fderiv ℝ (solU a b p q k T f j n) =
        fun v ↦ toLin (coordProjC 0) (solU a b p q k T f (j + 1) n v) +
          toLin (coordProjC 1) (solU a b p q k T f j (n + 1) v) :=
      funext fun v ↦ (hasFDerivAt_solU hbox hf_cd hsupp a b p q k hNw hc₁ hu_exp j n v).fderiv
    rw [hfd]
    exact ((toLin (coordProjC 0)).contDiff.comp (ih (j + 1) n)).add
      ((toLin (coordProjC 1)).contDiff.comp (ih j (n + 1)))

/-- Spatial and time partial derivatives of `solU ... 0 0` recover `solU ... 1 0` and
`solU ... 0 m`. -/
theorem partialDerivVec_solU_zero_one {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (a b : ℝ) (p q k : ℕ) {N : ℕ → ℝ} (hNw : IsWeightSeq1D N) {c₁ C₀ : ℝ} (hc₁ : 0 < c₁)
    (hu_exp : ∀ ξ t : ℝ, ‖uHat a b p q k T f ξ t‖ ≤ C₀ * Real.exp (-assocFun1D N (c₁ * |ξ|))) :
    (∀ v : Fin 2 → ℝ, partialDerivVec ℝ (Pi.single 0 1) (solU a b p q k T f 0 0) v =
      solU a b p q k T f 1 0 v) ∧
    (∀ (m : ℕ) (v : Fin 2 → ℝ), partialDerivVec ℝ (Pi.single 1 m) (solU a b p q k T f 0 0) v =
      solU a b p q k T f 0 m v) := by
  have hfd_apply (j n : ℕ) (v w : Fin 2 → ℝ) :
      fderiv ℝ (solU a b p q k T f j n) v w =
        ((w 0 : ℝ) : ℂ) * solU a b p q k T f (j + 1) n v +
          ((w 1 : ℝ) : ℂ) * solU a b p q k T f j (n + 1) v := by
    rw [(hasFDerivAt_solU hbox hf_cd hsupp a b p q k hNw hc₁ hu_exp j n v).fderiv]
    simp [coordProjC, smul_eq_mul]; ring
  have hcd00 := contDiff_solU hbox hf_cd hsupp a b p q k hNw hc₁ hu_exp 0 0
  refine ⟨fun v ↦ ?_, fun m ↦ ?_⟩
  · have hpd := partialDerivVec_single_add 0 (0 : MultiIndex 2)
      (hcd00.contDiffAt.of_le (by simp)) (x := v)
    rw [add_zero] at hpd
    have hpd0 : partialDerivVec ℝ (0 : MultiIndex 2) (solU a b p q k T f 0 0) =
        solU a b p q k T f 0 0 := funext (partialDerivVec_zero _)
    rw [hpd, hpd0, hfd_apply 0 0 v (Pi.single 0 1)]
    simp
  · induction m with
    | zero => intro v; simp [partialDerivVec_zero]
    | succ m ih =>
      intro v
      have heq : partialDerivVec ℝ (Pi.single 1 m) (solU a b p q k T f 0 0) =
          solU a b p q k T f 0 m := funext ih
      have hpd := partialDerivVec_single_add 1 (Pi.single 1 m)
        (hcd00.contDiffAt.of_le (by simp)) (x := v)
      rw [← Pi.single_add, add_comm 1 m] at hpd
      rw [hpd, heq, hfd_apply 0 m v (Pi.single 1 1)]
      simp

/-- Pointwise PDE identity `(hyperbolicPDO U a b p q k).eval (solU ... 0 0) v = f v` for `v ∈ U`. -/
theorem eval_hyperbolicPDO_solU {U : Opens (Fin 2 → ℝ)} {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (a b : ℝ) (p q k : ℕ) {N : ℕ → ℝ} (hNw : IsWeightSeq1D N) {c₁ C₀ : ℝ} (hc₁ : 0 < c₁)
    (hu_exp : ∀ ξ t : ℝ, ‖uHat a b p q k T f ξ t‖ ≤ C₀ * Real.exp (-assocFun1D N (c₁ * |ξ|)))
    {v : Fin 2 → ℝ} (hv : v ∈ U) :
    (hyperbolicPDO U a b p q k).eval (solU a b p q k T f 0 0) v = f v := by
  obtain ⟨ht, hx⟩ := partialDerivVec_solU_zero_one hbox hf_cd hsupp a b p q k hNw hc₁ hu_exp
  rw [eval_hyperbolicPDO_eq a b p q k _ hv, ht v, hx (2 * k) v, hx k v]
  let T₀ : ℝ := |v 0| + 1
  have hv₀ : v 0 ∈ Icc (-T₀) T₀ := abs_le.mp (by linarith [le_abs_self (v 0)])
  have hint_sol (j m : ℕ) : Integrable (fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) ^ m *
      Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
        iteratedDeriv j (uHat a b p q k T f ξ) (v 0)) volume := by
    obtain ⟨B, hB, hbd⟩ := uHat_poly_decay hbox hf_cd hsupp a b p q k hNw hc₁ hu_exp T₀ j (m + 2)
    have hcont : Continuous fun ξ : ℝ ↦ iteratedDeriv j (uHat a b p q k T f ξ) (v 0) :=
      (continuous_iteratedDeriv_uHat hbox hf_cd hsupp a b p q k j).comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ v 0))
    refine (integrable_of_poly_decay (j := j) hB hcont fun ξ ↦ hbd ξ (v 0) hv₀).mono'
      ((by fun_prop : Continuous fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) ^ m *
        Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ))).mul hcont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hre : (Complex.I * (ξ : ℂ) * (v 1 : ℂ)).re = 0 := by simp
    rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp, hre, Real.exp_zero, mul_one]
  simp only [solU_def, real_smul]
  let ca : ℂ := ((a * (v 0) ^ p : ℝ) : ℂ) * (-Complex.I) ^ (2 * k)
  let cb : ℂ := ((b * (v 0) ^ q : ℝ) : ℂ) * (-Complex.I) ^ k
  have hcomb :
      (2 * Real.pi : ℂ)⁻¹ * (∫ ξ : ℝ, (Complex.I * (ξ : ℂ)) ^ 0 *
        Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
          iteratedDeriv 1 (uHat a b p q k T f ξ) (v 0)) +
      ca * ((2 * Real.pi : ℂ)⁻¹ * (∫ ξ : ℝ, (Complex.I * (ξ : ℂ)) ^ (2 * k) *
        Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
          iteratedDeriv 0 (uHat a b p q k T f ξ) (v 0))) -
      cb * ((2 * Real.pi : ℂ)⁻¹ * (∫ ξ : ℝ, (Complex.I * (ξ : ℂ)) ^ k *
        Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
          iteratedDeriv 0 (uHat a b p q k T f ξ) (v 0))) =
      (2 * Real.pi : ℂ)⁻¹ * (∫ ξ : ℝ,
        Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) * fHat f ξ (v 0)) := by
    have ha_int : Integrable (fun ξ : ℝ ↦ ca * ((Complex.I * (ξ : ℂ)) ^ (2 * k) *
        Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
          iteratedDeriv 0 (uHat a b p q k T f ξ) (v 0))) volume :=
      (hint_sol 0 (2 * k)).const_mul ca
    have hb_int : Integrable (fun ξ : ℝ ↦ cb * ((Complex.I * (ξ : ℂ)) ^ k *
        Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
          iteratedDeriv 0 (uHat a b p q k T f ξ) (v 0))) volume :=
      (hint_sol 0 k).const_mul cb
    rw [mul_left_comm ca, mul_left_comm cb, ← mul_add, ← mul_sub]
    congr 1
    have hadd_int : Integrable (fun ξ : ℝ ↦
        (Complex.I * (ξ : ℂ)) ^ 0 * Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
          iteratedDeriv 1 (uHat a b p q k T f ξ) (v 0) +
        ca * ((Complex.I * (ξ : ℂ)) ^ (2 * k) * Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
          iteratedDeriv 0 (uHat a b p q k T f ξ) (v 0))) volume :=
      (hint_sol 1 0).add ha_int
    rw [← integral_const_mul ca, ← integral_const_mul cb,
      ← integral_add (hint_sol 1 0) ha_int, ← integral_sub hadd_int hb_int]
    congr 1 with ξ
    have hder : iteratedDeriv 1 (uHat a b p q k T f ξ) (v 0) =
        -(phasePoly a b p q k ξ (v 0) : ℂ) * uHat a b p q k T f ξ (v 0) + fHat f ξ (v 0) := by
      rw [iteratedDeriv_one]
      exact (hasDerivAt_uHat hbox hf_cd hsupp a b p q k ξ (v 0)).deriv
    have hI2k : (-Complex.I) ^ (2 * k) * (Complex.I * (ξ : ℂ)) ^ (2 * k) = (ξ : ℂ) ^ (2 * k) := by
      rw [← mul_pow, show (-Complex.I) * (Complex.I * (ξ : ℂ)) = (ξ : ℂ) by
        calc (-Complex.I) * (Complex.I * (ξ : ℂ)) = (-Complex.I * Complex.I) * (ξ : ℂ) := by ring
          _ = 1 * (ξ : ℂ) := by rw [neg_mul, Complex.I_mul_I, neg_neg]
          _ = (ξ : ℂ) := one_mul _]
    have hIk : (-Complex.I) ^ k * (Complex.I * (ξ : ℂ)) ^ k = (ξ : ℂ) ^ k := by
      rw [← mul_pow, show (-Complex.I) * (Complex.I * (ξ : ℂ)) = (ξ : ℂ) by
        calc (-Complex.I) * (Complex.I * (ξ : ℂ)) = (-Complex.I * Complex.I) * (ξ : ℂ) := by ring
          _ = 1 * (ξ : ℂ) := by rw [neg_mul, Complex.I_mul_I, neg_neg]
          _ = (ξ : ℂ) := one_mul _]
    rw [pow_zero, one_mul, iteratedDeriv_zero, hder, phasePoly_apply]
    dsimp only [ca, cb]
    push_cast
    have hI2k' :
        (a : ℂ) * (v 0 : ℂ) ^ p * (-Complex.I) ^ (2 * k) *
            ((Complex.I * (ξ : ℂ)) ^ (2 * k) * Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
              uHat a b p q k T f ξ (v 0)) =
          (a : ℂ) * (v 0 : ℂ) ^ p * (ξ : ℂ) ^ (2 * k) *
            Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) * uHat a b p q k T f ξ (v 0) := by
      calc _ = (a : ℂ) * (v 0 : ℂ) ^ p *
            ((-Complex.I) ^ (2 * k) * (Complex.I * (ξ : ℂ)) ^ (2 * k)) *
            Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) * uHat a b p q k T f ξ (v 0) := by ring
        _ = _ := by rw [hI2k]
    have hIk' :
        (b : ℂ) * (v 0 : ℂ) ^ q * (-Complex.I) ^ k *
            ((Complex.I * (ξ : ℂ)) ^ k * Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) *
              uHat a b p q k T f ξ (v 0)) =
          (b : ℂ) * (v 0 : ℂ) ^ q * (ξ : ℂ) ^ k *
            Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) * uHat a b p q k T f ξ (v 0) := by
      calc _ = (b : ℂ) * (v 0 : ℂ) ^ q *
            ((-Complex.I) ^ k * (Complex.I * (ξ : ℂ)) ^ k) *
            Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) * uHat a b p q k T f ξ (v 0) := by ring
        _ = _ := by rw [hIk]
    rw [hI2k', hIk']
    ring
  have hinv_eq : (2 * Real.pi : ℂ)⁻¹ *
      (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (v 1 : ℂ)) * fHat f ξ (v 0)) =
      invFourier1D (fun ξ ↦ fourierLaplace1D (fun x ↦ f ![v 0, x]) (ξ : ℂ)) (v 1) := by
    simp only [invFourier1D_def, fHat_def, real_smul]; push_cast; rfl
  have hcs : HasCompactSupport (fun x : ℝ ↦ f ![v 0, x]) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) fun x hx ↦ by
      by_contra hnx
      have hge : T ≤ |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnx
        rcases hnx with h | h <;> linarith [neg_abs_le x, le_abs_self x]
      exact hx (hsupp (vec2_notMem_of_abs_ge hbox (Or.inr hge)))
  have hinv := congrFun (invFourier1D_fourierLaplace1D_eq (contDiff_slice_one hf_cd (v 0)) hcs)
    (v 1)
  have hveq : (![v 0, v 1] : Fin 2 → ℝ) = v := by ext i; fin_cases i <;> rfl
  dsimp only [ca, cb] at hcomb
  push_cast at hcomb ⊢
  rw [hcomb, hinv_eq, hinv, hveq]

/-! ### Part 2: `Theorem \ref{Thm12igeneral}` (Roumieu and Beurling) -/

private lemma norm_fHat_le_of_bound {M : ℕ → ℝ} (hMw : IsWeightSeq1D M)
    {K : Compacts (Fin 2 → ℝ)} {T h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (hbd : ∀ (α : MultiIndex 2) (v : Fin 2 → ℝ),
      ‖partialDerivVec ℝ α f v‖ ≤ C * seqWeight M h α.degree)
    (ξ t' : ℝ) :
    ‖fHat f ξ t'‖ ≤
      (M 0 * (MeasureTheory.volume (Icc (-T) T)).toReal * C) *
        Real.exp (-assocFun1D M (h⁻¹ * |ξ|)) := by
  have hpw := norm_fourierLaplace1D_ofReal_le hMw hh ⟨Icc (-T) T, isCompact_Icc⟩
    (contDiff_slice_one hf_cd t')
    (fun x hx ↦ by
      have hge : T ≤ |x| := by
        rw [Set.mem_compl_iff, Compacts.coe_mk, Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h' | h' <;> linarith [neg_abs_le x, le_abs_self x]
      exact hsupp (vec2_notMem_of_abs_ge hbox (Or.inr hge)))
    hC (fun m x _ ↦ by
      rw [iteratedDeriv_slice_one hf_cd m t' x]
      simpa only [MultiIndex.degree_single] using hbd (Pi.single 1 m) ![t', x]) ξ
  simpa only [fHat_def, Compacts.coe_mk, inv_mul_eq_div] using hpw

private lemma gevrey_phase_absorb {C₁ s : ℝ} (hC₁ : 0 < C₁) (hs : 1 < s) :
    ∃ a ≥ (1 : ℝ), ∀ ξ : ℝ,
      C₁ * |ξ| ^ ((1 : ℝ) / s) ≤ assocFun1D (gevreySeq s) (a * |ξ|) + 1 := by
  have hs0 : 0 < s := by linarith
  have hwfe := (weightFunEquiv_iff.mp (weightFunEquiv_assocFun1D_gevreySeq hs0)).1
  have hgs_w : IsWeightSeq1D (gevreySeq s) := (isLCSeq_iff.mp (isLCSeq_gevreySeq hs0)).2.2
  have hmono : MonotoneOn (gevreyWeightFun s) (Ici 0) := fun x hx y hy hxy ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · rw [gevreyWeightFun_of_nonpos le_rfl]
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy_pos
      · simp
      · rw [gevreyWeightFun_of_pos hy_pos]; positivity
    · rw [gevreyWeightFun_of_pos hx_pos, gevreyWeightFun_of_pos (lt_of_lt_of_le hx_pos hxy)]
      exact Real.rpow_le_rpow hx_pos.le hxy (by positivity)
  obtain ⟨A, hA, hbd⟩ := (weightFunLe_iff_forall_nonneg
    (fun _ _ ↦ assocFun1D_nonneg _ _) (assocFun1D_tendsto_atTop hgs_w) hmono).mp hwfe
  have hAp : 0 < A := by linarith
  let a : ℝ := max 1 ((C₁ * A) ^ s)
  refine ⟨a, le_max_left _ _, fun ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    rw [abs_zero, Real.zero_rpow (by positivity), mul_zero, mul_zero, assocFun1D_zero]
    norm_num
  · have hξp : 0 < |ξ| := abs_pos.mpr hξ
    have h1 : C₁ * |ξ| ^ ((1 : ℝ) / s) = A⁻¹ * ((C₁ * A) ^ s * |ξ|) ^ ((1 : ℝ) / s) := by
      rw [Real.mul_rpow (by positivity) hξp.le, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hs0.ne', Real.rpow_one]
      field_simp [hAp.ne']
    have h2 : ((C₁ * A) ^ s * |ξ|) ^ ((1 : ℝ) / s) ≤ (a * |ξ|) ^ ((1 : ℝ) / s) :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (le_max_right _ _) hξp.le)
        (by positivity)
    have h3 := hbd (a * |ξ|) (by positivity)
    rw [gevreyWeightFun_of_pos (mul_pos (by linarith [le_max_left 1 ((C₁ * A) ^ s)]) hξp)] at h3
    have hdiv := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hAp).le
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hAp.ne', one_mul] at hdiv
    exact (h1.trans_le (mul_le_mul_of_nonneg_left h2 (by positivity))).trans hdiv

private lemma exp_assocFun1D_sub_le_of_h {N N1 L : ℕ → ℝ} (hN : IsWeightSeq1D N)
    (hN1 : IsPosSeq1D N1) (hL : IsPosSeq1D L) (hdc1 : HasMixedDerivClosed1D N N1)
    (hdc2 : HasMixedDerivClosed1D N1 L) {h : ℝ} (hh : 0 < h) :
    ∃ c₁ ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∀ ξ : ℝ,
      Real.exp (assocFun1D L (|ξ| / h) - assocFun1D N (c₁ * |ξ|)) ≤ C * (1 + ξ ^ 2)⁻¹ := by
  have hLw := isWeightSeq1D_of_hasMixedDerivClosed1D
    (isWeightSeq1D_of_hasMixedDerivClosed1D hN hN1 hdc1) hL hdc2
  obtain ⟨D₁, hD₁, D₂, _, h2⟩ := assocFun1D_add_two_mul_log_le_of_two_dc hN hN1 hL hdc1 hdc2
  let c₁ : ℝ := max 1 (D₁ / h)
  have hc₁ : 1 ≤ c₁ := le_max_left _ _
  let C : ℝ := max (2 * Real.exp (assocFun1D L (1 / h))) (2 * Real.exp D₂ * h ^ 2)
  refine ⟨c₁, hc₁, C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun ξ ↦ ?_⟩
  by_cases hξ : |ξ| ≤ 1
  · have hωL : assocFun1D L (|ξ| / h) ≤ assocFun1D L (1 / h) :=
      assocFun1D_monoOn_Ici hLw (div_nonneg (abs_nonneg ξ) hh.le)
        (div_nonneg zero_le_one hh.le) (div_le_div_of_nonneg_right hξ hh.le)
    have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
    have hsq : (1 : ℝ) ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith
    calc Real.exp (assocFun1D L (|ξ| / h) - assocFun1D N (c₁ * |ξ|))
        ≤ Real.exp (assocFun1D L (1 / h)) :=
          Real.exp_le_exp.mpr (by linarith [assocFun1D_nonneg N (c₁ * |ξ|)])
      _ ≤ Real.exp (assocFun1D L (1 / h)) * (2 * (1 + ξ ^ 2)⁻¹) :=
          le_mul_of_one_le_right (Real.exp_pos _).le hsq
      _ = (2 * Real.exp (assocFun1D L (1 / h))) * (1 + ξ ^ 2)⁻¹ := by ring
      _ ≤ C * (1 + ξ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (by positivity))
  · push Not at hξ
    have htpos : 0 < |ξ| / h := div_pos (lt_trans zero_lt_one hξ) hh
    have hbound := h2 (|ξ| / h) htpos
    have hNmono : assocFun1D N (D₁ * (|ξ| / h)) ≤ assocFun1D N (c₁ * |ξ|) := by
      refine assocFun1D_monoOn_Ici hN (mul_nonneg (by linarith) htpos.le)
        (mul_nonneg (by linarith) (abs_nonneg _)) ?_
      rw [show D₁ * (|ξ| / h) = (D₁ / h) * |ξ| by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg ξ)
    have hexp : Real.exp (assocFun1D L (|ξ| / h) - assocFun1D N (c₁ * |ξ|)) ≤
        Real.exp D₂ * h ^ 2 * (ξ ^ 2)⁻¹ := by
      refine (Real.exp_le_exp.mpr (show assocFun1D L (|ξ| / h) - assocFun1D N (c₁ * |ξ|) ≤
        D₂ - 2 * Real.log (|ξ| / h) by linarith)).trans_eq ?_
      rw [Real.exp_sub, show (2 : ℝ) * Real.log (|ξ| / h) = Real.log ((|ξ| / h) ^ 2) by
        rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos htpos 2), div_pow, sq_abs,
        div_eq_mul_inv, inv_div, div_eq_mul_inv]
      ring
    have hsq : (ξ ^ 2)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
      have hξ2 : 1 < ξ ^ 2 := by nlinarith [sq_abs ξ]
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 + ξ ^ 2)
        (by linarith : 1 + ξ ^ 2 ≤ 2 * ξ ^ 2)
      calc (ξ ^ 2)⁻¹ = 2 * (2 * ξ ^ 2)⁻¹ := by field_simp [show ξ ^ 2 ≠ 0 by linarith]
        _ ≤ 2 * (1 + ξ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv zero_le_two
    calc Real.exp (assocFun1D L (|ξ| / h) - assocFun1D N (c₁ * |ξ|))
        ≤ Real.exp D₂ * h ^ 2 * (ξ ^ 2)⁻¹ := hexp
      _ ≤ Real.exp D₂ * h ^ 2 * (2 * (1 + ξ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 * Real.exp D₂ * h ^ 2) * (1 + ξ ^ 2)⁻¹ := by ring
      _ ≤ C * (1 + ξ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (by positivity))

/-- `Theorem \ref{Thm12igeneral}` `(a)` (Roumieu case): `{M, L}`-local solvability of
`P(t, ∂_t, D_x) = ∂_t + a t^p D_x^{2k} - b t^q D_x^k` at `(0, 0)`, together with a global
`ℬ_{L, h}(ℝ)` spatial slice estimate uniform in `t ∈ ℝ` (requiring log-convexity and
non-quasianalyticity on `M` and `L` as in `Definition \ref{locsovdef}`, while dropping unused
normalization on `M, N, N^1, L` and unused log-convexity on `N, N^1`). -/
theorem thm12igeneral_roumieu {U : Opens (Fin 2 → ℝ)} (hU0 : (0 : Fin 2 → ℝ) ∈ U)
    {M N N1 L : ℕ → ℝ} (hM_lc : IsLogConvex1D M) (hMw : IsWeightSeq1D M)
    (hMnq : IsNonQuasianalytic1D M) (hNw : IsWeightSeq1D N) (hN1p : IsPosSeq1D N1)
    (hL_lc : IsLogConvex1D L) (hLp : IsPosSeq1D L) (hLnq : IsNonQuasianalytic1D L)
    (hdc1 : HasMixedDerivClosed1D N N1) (hdc2 : HasMixedDerivClosed1D N1 L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q k : ℕ} (hp : Even p) (hpq : 2 * q + 1 < p)
    (hk : 1 ≤ k) (hfrac : ((p : ℝ) - 2 * q - 1) / ((p : ℝ) - q) < (1 : ℝ) / (k : ℝ))
    (hg : PDOGrowthRoumieu1D M N (gevreySeq (((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))))) :
    IsLocallySolvableRoumieu U 0 M L (hyperbolicPDO U a b p q k) ∧
      ∀ f : UltraTestSeqRoumieu U M, ∃ u₀ : (Fin 2 → ℝ) → ℂ,
        ContDiff ℝ ∞ u₀ ∧ (∀ v ∈ U, (hyperbolicPDO U a b p q k).eval u₀ v = f.val v) ∧
          ∃ h > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) (t x : ℝ),
            ‖iteratedDeriv m (fun y ↦ u₀ ![t, y]) x‖ ≤ C * seqWeight L h m := by
  let s : ℝ := ((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))
  obtain ⟨hs, C₁, hC₁, hphase⟩ := oliaroPopivanov_lemma2_1 ha hb hp hpq hk hfrac
  have hgs_w : IsWeightSeq1D (gevreySeq s) :=
    (isLCSeq_iff.mp (isLCSeq_gevreySeq (by linarith))).2.2
  have hassoc := pdoGrowthRoumieu1D_implies_assoc hMw hNw hgs_w hg
  obtain ⟨a_pdo, ha_pdo, hgev⟩ := gevrey_phase_absorb hC₁ hs
  have hLw : IsWeightSeq1D L :=
    isWeightSeq1D_of_hasMixedDerivClosed1D (isWeightSeq1D_of_hasMixedDerivClosed1D hNw hN1p hdc1)
      hLp hdc2
  have hmain : ∀ f : UltraTestSeqRoumieu U M, ∃ u₀ : (Fin 2 → ℝ) → ℂ,
      ContDiff ℝ ∞ u₀ ∧ (∀ v ∈ U, (hyperbolicPDO U a b p q k).eval u₀ v = f.val v) ∧
        ∃ h > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) (t x : ℝ),
          ‖iteratedDeriv m (fun y ↦ u₀ ![t, y]) x‖ ≤ C * seqWeight L h m := by
    intro f
    obtain ⟨K, h_f, hh_f, C_f, hC_f, hsupp, hbd_f⟩ :=
      exists_bound_of_mem_ultraTestSeqRoumieu (isWeightSeq1D_iff.mp hMw).1 f
    obtain ⟨T, hT, hbox⟩ := exists_box_bound_of_compact K
    let D : ℝ := M 0 * (MeasureTheory.volume (Icc (-T) T)).toReal * C_f
    have hD : 0 ≤ D :=
      mul_nonneg (mul_nonneg (isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hMw).1 0).le
        ENNReal.toReal_nonneg) hC_f
    obtain ⟨c₁, hc₁, B_pdo, _, hpdo_bd⟩ :=
      pdoAssocRoumieu1D_iff.mp hassoc a_pdo ha_pdo h_f⁻¹ (inv_pos.mpr hh_f)
    have hfhat (ξ t' : ℝ) :
        ‖fHat f.val ξ t'‖ ≤ D * Real.exp (-assocFun1D M (h_f⁻¹ * |ξ|)) :=
      norm_fHat_le_of_bound hMw hh_f hC_f hbox f.val.contDiff hsupp hbd_f ξ t'
    have hpdo_ξ (ξ : ℝ) : assocFun1D N (c₁ * |ξ|) + C₁ * |ξ| ^ ((1 : ℝ) / s) ≤
        assocFun1D M (h_f⁻¹ * |ξ|) + (B_pdo + 1) := by
      have h1 := hpdo_bd |ξ| (abs_nonneg ξ)
      have h2 : C₁ * |ξ| ^ ((1 : ℝ) / s) ≤
          assocFun1D (gevreySeq s) (a_pdo * |ξ|) + 1 := hgev ξ
      linarith
    have hu_exp := norm_uHat_exp_decay_of_bound hT.le hbox f.val.contDiff hsupp a b p q k hD
      hphase hfhat hpdo_ξ
    let u₀ : (Fin 2 → ℝ) → ℂ := solU a b p q k T f.val 0 0
    have hu₀_cd : ContDiff ℝ ∞ u₀ :=
      contDiff_solU hbox f.val.contDiff hsupp a b p q k hNw hc₁ hu_exp 0 0
    have hu₀_sol : ∀ v ∈ U, (hyperbolicPDO U a b p q k).eval u₀ v = f.val v :=
      fun _ hv ↦ eval_hyperbolicPDO_solU hbox f.val.contDiff hsupp a b p q k hNw hc₁ hu_exp hv
    obtain ⟨h, hh, C_dec, hC_dec, hdec⟩ :=
      exp_assocFun1D_sub_le_inv_one_add_sq hNw hN1p hLp hdc1 hdc2 hc₁
    let C_u : ℝ := 2 * T * D * Real.exp (B_pdo + 1)
    have hC_u : 0 ≤ C_u := by positivity
    let C_sl : ℝ := (2 * Real.pi)⁻¹ * (L 0)⁻¹ * ((C_u * C_dec) * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹)
    have hL0p : 0 < L 0 := isPosSeq1D_iff.mp hLp 0
    have hInt_pi : 0 ≤ ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹ :=
      integral_nonneg fun _ ↦ inv_nonneg.mpr (by positivity)
    refine ⟨u₀, hu₀_cd, hu₀_sol, h, hh, C_sl, by positivity, fun m t x ↦ ?_⟩
    have hint_t : Integrable
        (fun ξ : ℝ ↦ Real.exp (assocFun1D L (|ξ| / h)) * ‖uHat a b p q k T f.val ξ t‖)
        volume := by
      have hcont_u : Continuous fun ξ : ℝ ↦ uHat a b p q k T f.val ξ t := by
        simpa only [Function.comp_def, id_eq, iteratedDeriv_zero] using
          (continuous_iteratedDeriv_uHat hbox f.val.contDiff hsupp a b p q k 0).comp
            (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ t))
      have hcont_w : Continuous fun ξ : ℝ ↦ Real.exp (assocFun1D L (|ξ| / h)) :=
        Real.continuous_exp.comp ((assocFun1D_continuousOn_Ici hLw).comp_continuous
          (continuous_abs.div_const h) fun ξ ↦ div_nonneg (abs_nonneg ξ) hh.le)
      refine (integrable_inv_one_add_sq.const_mul (C_u * C_dec)).mono'
        (hcont_w.mul hcont_u.norm).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      have h1 := mul_le_mul_of_nonneg_left (hu_exp ξ t) (Real.exp_pos (assocFun1D L (|ξ| / h))).le
      have h2 := mul_le_mul_of_nonneg_left (hdec ξ) hC_u
      rw [← mul_assoc, mul_comm (Real.exp (assocFun1D L (|ξ| / h))) C_u, mul_assoc,
        ← Real.exp_add, ← sub_eq_add_neg] at h1
      exact h1.trans (h2.trans_eq (by ring))
    have hslice_eq : (fun y : ℝ ↦ u₀ ![t, y]) =
        invFourier1D (fun ξ ↦ uHat a b p q k T f.val ξ t) := funext fun y ↦ by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        solU_zero_zero_eq_invFourier1D a b p q k T f.val ![t, y]
    have hbd_m := norm_iteratedDeriv_invFourier1D_le hLw hh hint_t m x
    rw [← hslice_eq] at hbd_m
    have hint_le : ∫ ξ : ℝ, Real.exp (assocFun1D L (|ξ| / h)) * ‖uHat a b p q k T f.val ξ t‖ ≤
        (C_u * C_dec) * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹ := by
      rw [← integral_const_mul (C_u * C_dec)]
      refine integral_mono hint_t (integrable_inv_one_add_sq.const_mul _) fun ξ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hu_exp ξ t) (Real.exp_pos (assocFun1D L (|ξ| / h))).le
      have h2 := mul_le_mul_of_nonneg_left (hdec ξ) hC_u
      rw [← mul_assoc, mul_comm (Real.exp (assocFun1D L (|ξ| / h))) C_u, mul_assoc,
        ← Real.exp_add, ← sub_eq_add_neg] at h1
      exact h1.trans (h2.trans_eq (by ring))
    exact hbd_m.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hint_le (by positivity))
      (by rw [seqWeight_apply]; exact mul_nonneg (pow_nonneg hh.le m) (isPosSeq1D_iff.mp hLp m).le))
  refine ⟨isLocallySolvableRoumieu_iff.mpr ⟨hM_lc, hMw, hMnq, hL_lc, hLw, hLnq,
      coeffsInRoumieu_hyperbolicPDO U a b p q k (isWeightSeq1D_iff.mp hMw).1,
      U, le_rfl, hU0, hyperbolicPDO_roumieu_admissible a b p q k hL_lc hLw hLnq, fun f ↦ ?_⟩,
    hmain⟩
  obtain ⟨u₀, hu₀_cd, hu₀_sol, _⟩ := hmain f
  refine ⟨UltraDistributionSeqRoumieu.ofFun u₀, fun ψ φ hφ ↦ ?_⟩
  rw [UltraDistributionSeqRoumieu.ofContDiff_apply hu₀_cd φ, hφ]
  exact integral_restrict_eval_mul_eq le_rfl (hyperbolicPDO U a b p q k) hu₀_cd hu₀_sol ψ.val

/-- `Theorem \ref{Thm12igeneral}` `(b)` (Beurling case): `(M, L)`-local solvability of
`P(t, ∂_t, D_x) = ∂_t + a t^p D_x^{2k} - b t^q D_x^k` at `(0, 0)`, together with a global
`ℬ_{L, h}(ℝ)` spatial slice estimate for every `h > 0` uniform in `t ∈ ℝ` (requiring log-convexity
and non-quasianalyticity on `M` and `L` as in `Definition \ref{locsovdef}`, while dropping unused
normalization on `M, N, N^1, L` and unused log-convexity on `N, N^1`). -/
theorem thm12igeneral_beurling {U : Opens (Fin 2 → ℝ)} (hU0 : (0 : Fin 2 → ℝ) ∈ U)
    {M N N1 L : ℕ → ℝ} (hM_lc : IsLogConvex1D M) (hMw : IsWeightSeq1D M)
    (hMnq : IsNonQuasianalytic1D M) (hNw : IsWeightSeq1D N) (hN1p : IsPosSeq1D N1)
    (hL_lc : IsLogConvex1D L) (hLp : IsPosSeq1D L) (hLnq : IsNonQuasianalytic1D L)
    (hdc1 : HasMixedDerivClosed1D N N1) (hdc2 : HasMixedDerivClosed1D N1 L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q k : ℕ} (hp : Even p) (hpq : 2 * q + 1 < p)
    (hk : 1 ≤ k) (hfrac : ((p : ℝ) - 2 * q - 1) / ((p : ℝ) - q) < (1 : ℝ) / (k : ℝ))
    (hg : PDOGrowthBeurling1D M N (gevreySeq (((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))))) :
    IsLocallySolvableBeurling U 0 M L (hyperbolicPDO U a b p q k) ∧
      ∀ f : UltraTestSeqBeurling U M, ∃ u₀ : (Fin 2 → ℝ) → ℂ,
        ContDiff ℝ ∞ u₀ ∧ (∀ v ∈ U, (hyperbolicPDO U a b p q k).eval u₀ v = f.val v) ∧
          ∀ h > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) (t x : ℝ),
            ‖iteratedDeriv m (fun y ↦ u₀ ![t, y]) x‖ ≤ C * seqWeight L h m := by
  let s : ℝ := ((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))
  obtain ⟨hs, C₁, hC₁, hphase⟩ := oliaroPopivanov_lemma2_1 ha hb hp hpq hk hfrac
  have hgs_w : IsWeightSeq1D (gevreySeq s) :=
    (isLCSeq_iff.mp (isLCSeq_gevreySeq (by linarith))).2.2
  have hassoc := pdoGrowthBeurling1D_implies_assoc hMw hNw hgs_w hg
  obtain ⟨a_pdo, ha_pdo, hgev⟩ := gevrey_phase_absorb hC₁ hs
  have hLw : IsWeightSeq1D L :=
    isWeightSeq1D_of_hasMixedDerivClosed1D (isWeightSeq1D_of_hasMixedDerivClosed1D hNw hN1p hdc1)
      hLp hdc2
  have hmain : ∀ f : UltraTestSeqBeurling U M, ∃ u₀ : (Fin 2 → ℝ) → ℂ,
      ContDiff ℝ ∞ u₀ ∧ (∀ v ∈ U, (hyperbolicPDO U a b p q k).eval u₀ v = f.val v) ∧
        ∀ h > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) (t x : ℝ),
          ‖iteratedDeriv m (fun y ↦ u₀ ![t, y]) x‖ ≤ C * seqWeight L h m := by
    intro f
    obtain ⟨K, hsupp, hbd_all⟩ :=
      exists_bound_of_mem_ultraTestSeqBeurling (isWeightSeq1D_iff.mp hMw).1 f
    obtain ⟨T, hT, hbox⟩ := exists_box_bound_of_compact K
    have hu_exp_of_ge : ∀ b₁ ≥ (1 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∀ ξ t : ℝ,
        ‖uHat a b p q k T f.val ξ t‖ ≤ C₀ * Real.exp (-assocFun1D N (b₁ * |ξ|)) :=
      fun b₁ hb₁ ↦ by
        obtain ⟨c, hc, B_pdo, _, hpdo_bd⟩ := pdoAssocBeurling1D_iff.mp hassoc a_pdo ha_pdo b₁ hb₁
        have hc_pos : 0 < c := by linarith
        obtain ⟨C_f, hC_f, hbd_f⟩ := hbd_all c⁻¹ (inv_pos.mpr hc_pos)
        let D : ℝ := M 0 * (MeasureTheory.volume (Icc (-T) T)).toReal * C_f
        have hD : 0 ≤ D :=
          mul_nonneg (mul_nonneg (isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hMw).1 0).le
            ENNReal.toReal_nonneg) hC_f
        have hfhat (ξ t' : ℝ) :
            ‖fHat f.val ξ t'‖ ≤ D * Real.exp (-assocFun1D M (c * |ξ|)) := by
          simpa only [inv_inv] using
            norm_fHat_le_of_bound hMw (inv_pos.mpr hc_pos) hC_f hbox f.val.contDiff hsupp
              hbd_f ξ t'
        have hpdo_ξ (ξ : ℝ) : assocFun1D N (b₁ * |ξ|) + C₁ * |ξ| ^ ((1 : ℝ) / s) ≤
            assocFun1D M (c * |ξ|) + (B_pdo + 1) := by
          have h1 := hpdo_bd |ξ| (abs_nonneg ξ)
          have h2 : C₁ * |ξ| ^ ((1 : ℝ) / s) ≤
              assocFun1D (gevreySeq s) (a_pdo * |ξ|) + 1 := hgev ξ
          linarith
        exact ⟨2 * T * D * Real.exp (B_pdo + 1), by positivity,
          norm_uHat_exp_decay_of_bound hT.le hbox f.val.contDiff hsupp a b p q k hD
            hphase hfhat hpdo_ξ⟩
    obtain ⟨C₀, _, hu_exp₀⟩ := hu_exp_of_ge 1 le_rfl
    let u₀ : (Fin 2 → ℝ) → ℂ := solU a b p q k T f.val 0 0
    have hu₀_cd : ContDiff ℝ ∞ u₀ :=
      contDiff_solU hbox f.val.contDiff hsupp a b p q k hNw zero_lt_one hu_exp₀ 0 0
    have hu₀_sol : ∀ v ∈ U, (hyperbolicPDO U a b p q k).eval u₀ v = f.val v :=
      fun _ hv ↦
        eval_hyperbolicPDO_solU hbox f.val.contDiff hsupp a b p q k hNw zero_lt_one hu_exp₀ hv
    refine ⟨u₀, hu₀_cd, hu₀_sol, fun h hh ↦ ?_⟩
    obtain ⟨c₁, hc₁, C_dec, hC_dec, hdec⟩ :=
      exp_assocFun1D_sub_le_of_h hNw hN1p hLp hdc1 hdc2 hh
    obtain ⟨C_u, hC_u, hu_exp⟩ := hu_exp_of_ge c₁ hc₁
    let C_sl : ℝ := (2 * Real.pi)⁻¹ * (L 0)⁻¹ * ((C_u * C_dec) * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹)
    have hL0p : 0 < L 0 := isPosSeq1D_iff.mp hLp 0
    have hInt_pi : 0 ≤ ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹ :=
      integral_nonneg fun _ ↦ inv_nonneg.mpr (by positivity)
    refine ⟨C_sl, by positivity, fun m t x ↦ ?_⟩
    have hint_t : Integrable
        (fun ξ : ℝ ↦ Real.exp (assocFun1D L (|ξ| / h)) * ‖uHat a b p q k T f.val ξ t‖)
        volume := by
      have hcont_u : Continuous fun ξ : ℝ ↦ uHat a b p q k T f.val ξ t := by
        simpa only [Function.comp_def, id_eq, iteratedDeriv_zero] using
          (continuous_iteratedDeriv_uHat hbox f.val.contDiff hsupp a b p q k 0).comp
            (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ t))
      have hcont_w : Continuous fun ξ : ℝ ↦ Real.exp (assocFun1D L (|ξ| / h)) :=
        Real.continuous_exp.comp ((assocFun1D_continuousOn_Ici hLw).comp_continuous
          (continuous_abs.div_const h) fun ξ ↦ div_nonneg (abs_nonneg ξ) hh.le)
      refine (integrable_inv_one_add_sq.const_mul (C_u * C_dec)).mono'
        (hcont_w.mul hcont_u.norm).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      have h1 := mul_le_mul_of_nonneg_left (hu_exp ξ t) (Real.exp_pos (assocFun1D L (|ξ| / h))).le
      have h2 := mul_le_mul_of_nonneg_left (hdec ξ) hC_u
      rw [← mul_assoc, mul_comm (Real.exp (assocFun1D L (|ξ| / h))) C_u, mul_assoc,
        ← Real.exp_add, ← sub_eq_add_neg] at h1
      exact h1.trans (h2.trans_eq (by ring))
    have hslice_eq : (fun y : ℝ ↦ u₀ ![t, y]) =
        invFourier1D (fun ξ ↦ uHat a b p q k T f.val ξ t) := funext fun y ↦ by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        solU_zero_zero_eq_invFourier1D a b p q k T f.val ![t, y]
    have hbd_m := norm_iteratedDeriv_invFourier1D_le hLw hh hint_t m x
    rw [← hslice_eq] at hbd_m
    have hint_le : ∫ ξ : ℝ, Real.exp (assocFun1D L (|ξ| / h)) * ‖uHat a b p q k T f.val ξ t‖ ≤
        (C_u * C_dec) * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹ := by
      rw [← integral_const_mul (C_u * C_dec)]
      refine integral_mono hint_t (integrable_inv_one_add_sq.const_mul _) fun ξ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hu_exp ξ t) (Real.exp_pos (assocFun1D L (|ξ| / h))).le
      have h2 := mul_le_mul_of_nonneg_left (hdec ξ) hC_u
      rw [← mul_assoc, mul_comm (Real.exp (assocFun1D L (|ξ| / h))) C_u, mul_assoc,
        ← Real.exp_add, ← sub_eq_add_neg] at h1
      exact h1.trans (h2.trans_eq (by ring))
    exact hbd_m.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hint_le (by positivity))
      (by rw [seqWeight_apply]; exact mul_nonneg (pow_nonneg hh.le m) (isPosSeq1D_iff.mp hLp m).le))
  refine ⟨isLocallySolvableBeurling_iff.mpr ⟨hM_lc, hMw, hMnq, hL_lc, hLw, hLnq,
      coeffsInBeurling_hyperbolicPDO U a b p q k (isWeightSeq1D_iff.mp hMw).1,
      U, le_rfl, hU0, hyperbolicPDO_beurling_admissible a b p q k hL_lc hLw hLnq, fun f ↦ ?_⟩,
    hmain⟩
  obtain ⟨u₀, hu₀_cd, hu₀_sol, _⟩ := hmain f
  refine ⟨UltraDistributionSeqBeurling.ofFun u₀, fun ψ φ hφ ↦ ?_⟩
  rw [UltraDistributionSeqBeurling.ofContDiff_apply hu₀_cd φ, hφ]
  exact integral_restrict_eval_mul_eq le_rfl (hyperbolicPDO U a b p q k) hu₀_cd hu₀_sol ψ.val

end HyperbolicSolvabilityImpl

end Papers.arxiv_2607_28112
