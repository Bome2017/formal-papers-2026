module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Solvability of a class of integro-differential equations with Laplace and bi-Laplace
   operators", arXiv:2603.07804, https://arxiv.org/abs/2603.07804v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_07804/README.md.
-/

public import Papers.arxiv_2603_07804.PerturbedExistence
public import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Continuity of the Resulting Solution with Respect to the Nonlinearity (`Theorem 1.5`)

This module formalizes Section 3 (`Theorem 1.5`) of Vitali Vougalter and Vitaly
Volpert, *"Solvability of a class of integro-differential equations with Laplace and bi-Laplace
operators"* (`arXiv:2603.07804v1`), along with filter continuity in $C^2(I)$, a constructive
intended-domain witness in $H^4(\mathbb{R}^5)$, and an $H^4(\mathbb{R}^5)$ spatial counterexample
to the intermediate inequality at lines 701–708 of `valnbi.tex`, all proved under standard Lean
axioms.

## Main declarations

* `continuityLipschitzConst`: the explicit prefactor
  $\frac{\varepsilon}{1 - \varepsilon\sigma}(\|u_0\|_{H^4} + 1)^2
    \bigl[\frac{\|\mathcal{K}\|_{L^1}^2(\|u_0\|_{H^4} + 1)^{8/d - 2}|S^d|^{4/d}}{16^{4/d}(2\pi)^4}
      \frac{d}{d - 4} + \frac{\|\mathcal{K}\|_{L^2}^2}{4}\bigr]^{1/2}$ in `(\ref{cont})`.
* `norm_auxMap_sub_fun_le_of_mem_sobolevBall`: the perturbation bound
  $\|t_{g_1} v - t_{g_2} v\|_{H^4(\mathbb{R}^d)} \le
    \varepsilon(\|u_0\|_{H^4} + 1)^2 \sqrt{\text{bracket}} \|g_1 - g_2\|_{C^2(I)}$
  (`valnbi.tex:831-976`).
* `theorem_1_5_resultingSol_continuity`: `Theorem 1.5` (`valnbi.tex:442-465`, `792-989`).
* `tendsto_resultingSol_of_tendsto_c2IntervalNorm`: convergence in $H^4(\mathbb{R}^d)$ as
  $\|g_n - g_0\|_{C^2(I)} \to 0$.
* `intendedDomain_witness_d5`: constructive verification that all assumptions of `Theorem 1.3` and
  `Theorem 1.5` hold jointly on a non-degenerate $H^4(\mathbb{R}^5)$ instance.
* `erratum_H4_lines_701_708_counterexample`: genuine $H^4(\mathbb{R}^5)$ spatial counterexample to
  the intermediate inequality at `valnbi.tex:701-708`.
-/

public section
noncomputable section

namespace Papers.arxiv_2603_07804

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal FourierTransform InnerProductSpace Convolution Topology

/-! ### 1. Operator perturbation bound `\|t_{g_1} v - t_{g_2} v\|_{H^4}` and `Theorem 1.5` -/

section TheoremOneFive

/-- Explicit Lipschitz constant in `(\ref{cont})` (`valnbi.tex:455-463`, `980-986`):
$\frac{\varepsilon}{1 - \varepsilon \sigma} (\|u_0\|_{H^4} + 1)^2
  \left[\frac{\|\mathcal{K}\|_{L^1}^2 (\|u_0\|_{H^4} + 1)^{\frac{8}{d} - 2} |S^d|^{\frac{4}{d}}}
    {16^{\frac{4}{d}} (2\pi)^4} \frac{d}{d - 4} +
    \frac{\|\mathcal{K}\|_{L^2}^2}{4}\right]^{\frac{1}{2}}$. -/
@[expose]
def continuityLipschitzConst (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : SobolevH4 d) (M ε : ℝ) : ℝ :=
  (ε / (1 - ε * contractionSigma d K u₀ M)) * (‖u₀‖ + 1) ^ 2 *
    Real.sqrt (selfMapBracket d K u₀)

private lemma integral_sq_add_le_of_mem_sobolevBall {d : ℕ}
    (u₀ : SobolevH4 d) {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH4 d} (hv : v ∈ sobolevBall d ρ) :
    ∫ y : EuclideanSpace ℝ (Fin d), (u₀.toLp y + v.toLp y) ^ 2 ≤ (‖u₀‖ + 1) ^ 2 := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u₀.toLp y + v.toLp y
  have hw_l2_le : Real.sqrt (∫ y, w y ^ 2) ≤ ‖u₀‖ + 1 := by
    have hw_toLp : ‖(u₀ + v).toLp‖ = Real.sqrt (∫ y, w y ^ 2) := by
      have hsq : ‖(u₀ + v).toLp‖ ^ 2 = ∫ y, w y ^ 2 := by
        have hre : ‖(u₀ + v).toLp‖ ^ 2 = ⟪(u₀ + v).toLp, (u₀ + v).toLp⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
        rw [hre, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u₀.toLp v.toLp] with y hy
        rw [SobolevH4.toLp_add, hy, Pi.add_apply, real_inner_self_eq_norm_sq,
          Real.norm_eq_abs, sq_abs]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hv_le : ‖v‖ ≤ ρ := mem_sobolevBall_iff.mp hv
    have htri : ‖u₀ + v‖ ≤ ‖u₀‖ + ‖v‖ := norm_add_le u₀ v
    have htoLp : ‖(u₀ + v).toLp‖ ≤ ‖u₀ + v‖ := (u₀ + v).norm_toLp_le
    linarith
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw_l2_le 2
  rwa [Real.sq_sqrt (integral_nonneg fun y ↦ sq_nonneg (w y))] at h

/-- Perturbation estimate (`valnbi.tex:831-976`) for $\gamma - u_{p,2} = t_{g_1} v - t_{g_2} v$
when $v \in B_\rho$. -/
theorem norm_auxMap_sub_fun_le_of_mem_sobolevBall {d : ℕ} (hd : 5 ≤ d) (hd_upper : d ≤ 7)
    {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume)
    (u₀ : SobolevH4 d) {ρ M : ℝ} (hρ : ρ ≤ 1)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsAdmissibleNonlinearity (nonlinearityInterval d u₀) M g₁)
    (hg₂ : IsAdmissibleNonlinearity (nonlinearityInterval d u₀) M g₂)
    {ε : ℝ} (hε : 0 ≤ ε) {v : SobolevH4 d} (hv : v ∈ sobolevBall d ρ) :
    ‖auxMap hd hK₁ hK₂ u₀ g₁ ε v - auxMap hd hK₁ hK₂ u₀ g₂ ε v‖ ≤
      ε * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) *
        c2IntervalNorm (nonlinearityInterval d u₀) (g₁ - g₂) := by
  have hu1_pos : 0 < ‖u₀‖ + 1 := by linarith [norm_nonneg u₀]
  have hS_pos : 0 < unitSphereMeasure d := unitSphereMeasure_pos (by omega)
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u₀.toLp y + v.toLp y
  let dG : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ g₁ (w y) - g₂ (w y)
  have hw_mem : MemLp w 2 volume :=
    (Lp.memLp u₀.toLp).add (Lp.memLp v.toLp)
  have hw_int : ∀ᵐ y, w y ∈ Set.Icc (-nonlinearityRadius d u₀) (nonlinearityRadius d u₀) :=
    ae_mem_nonlinearityInterval_of_mem_sobolevBall hd_upper u₀ hρ hv
  have hw_sq_le : ∫ y, w y ^ 2 ≤ (‖u₀‖ + 1) ^ 2 :=
    integral_sq_add_le_of_mem_sobolevBall u₀ hρ hv
  have hg₁_c2 := hg₁.2.1
  have hg₁0 := hg₁.2.2.1
  have hdg₁0 := hg₁.2.2.2.1
  have hg₂_c2 := hg₂.2.1
  have hg₂0 := hg₂.2.2.1
  have hdg₂0 := hg₂.2.2.2.1
  have hR_pos : 0 < nonlinearityRadius d u₀ := by
    rw [nonlinearityRadius_def]
    have hce_pos : 0 < sobolevEmbeddingConst d := sobolevEmbeddingConst_pos hd_upper
    nlinarith [norm_nonneg u₀]
  obtain ⟨hdG₂, hdG₁, hdG₂_est, hdG₁_est⟩ :=
    nemytskii_sub_fun_bounds hR_pos hg₁_c2 hg₂_c2 hg₁0 hg₂0 hdg₁0 hdg₂0 hw_mem hw_int
  set Cg : ℝ := c2IntervalNorm (nonlinearityInterval d u₀) (g₁ - g₂)
  have hCg_nonneg : 0 ≤ Cg := c2IntervalNorm_nonneg (nonlinearityInterval d u₀) (g₁ - g₂)
  obtain ⟨hG₁_1, haux1⟩ :=
    auxMap_eq_convResolvent_of_mem_sobolevBall hd hd_upper hK₁ hK₂ u₀ hρ hg₁ ε hv
  obtain ⟨hG₂_1, haux2⟩ :=
    auxMap_eq_convResolvent_of_mem_sobolevBall hd hd_upper hK₁ hK₂ u₀ hρ hg₂ ε hv
  have hdiff_eq :
      auxMap hd hK₁ hK₂ u₀ g₁ ε v - auxMap hd hK₁ hK₂ u₀ g₂ ε v =
        convResolvent hd hK₁ hK₂ hdG₁ ε := by
    rw [haux1, haux2]
    refine convResolvent_unique hd hK₁ hK₂ hdG₁ ε ?_
    rw [map_sub, negLaplacianAddBiharmonicCLM_convResolvent,
      negLaplacianAddBiharmonicCLM_convResolvent]
    apply Lp.ext_iff.mpr
    have hrhs_sub :
        (fun x ↦ convRhs K (fun y ↦ g₁ (u₀.toLp y + v.toLp y)) ε x -
          convRhs K (fun y ↦ g₂ (u₀.toLp y + v.toLp y)) ε x) =ᵐ[volume]
          convRhs K dG ε :=
      (convRhs_sub_right hK₁ hG₁_1 hG₂_1 ε).symm
    filter_upwards [Lp.coeFn_sub
        ((memLp_convRhs_two hK₁ hK₂ hG₁_1 ε).toLp _)
        ((memLp_convRhs_two hK₁ hK₂ hG₂_1 ε).toLp _),
      (memLp_convRhs_two hK₁ hK₂ hG₁_1 ε).coeFn_toLp,
      (memLp_convRhs_two hK₁ hK₂ hG₂_1 ε).coeFn_toLp,
      (memLp_convRhs_two hK₁ hK₂ hdG₁ ε).coeFn_toLp,
      hrhs_sub] with x h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h5, ← h4]
  rcases eq_or_lt_of_le hCg_nonneg with hCg_zero | hCg_pos
  · have hdG_int_zero : ∫ y, |dG y| = 0 := by
      have h1 : ∫ y, |dG y| ≤ 0 := by
        calc ∫ y, |dG y|
            ≤ (1 / 2 : ℝ) * Cg * ∫ y, w y ^ 2 := hdG₁_est
          _ = 0 := by rw [← hCg_zero]; ring
      exact le_antisymm h1 (integral_nonneg fun _ ↦ abs_nonneg _)
    have hdG_ae_zero : dG =ᵐ[volume] 0 := by
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hdG₁.abs).mp hdG_int_zero
      filter_upwards [hae] with y hy
      exact abs_eq_zero.mp hy
    have hconv_zero : convRhs K dG ε =ᵐ[volume] 0 := by
      refine .of_forall fun x ↦ ?_
      rw [convRhs_congr_right K hdG_ae_zero ε, convRhs_def, MeasureTheory.convolution_zero,
        Pi.zero_apply, mul_zero]
    have hres_zero : convResolvent hd hK₁ hK₂ hdG₁ ε = 0 := by
      refine (convResolvent_unique hd hK₁ hK₂ hdG₁ ε ?_).symm
      rw [map_zero]
      apply Lp.ext_iff.mpr
      filter_upwards [(memLp_convRhs_two hK₁ hK₂ hdG₁ ε).coeFn_toLp, hconv_zero,
        Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
    rw [hdiff_eq, hres_zero, norm_zero, ← hCg_zero, mul_zero]
  · set A : ℝ := (1 / 2 : ℝ) * Cg * (‖u₀‖ + 1) ^ 2
    set B : ℝ := Cg * (‖u₀‖ + 1)
    have hA_pos : 0 < A := by positivity
    have hB_pos : 0 < B := by positivity
    have hdG_A : ∫ y, |dG y| ≤ A := by
      calc ∫ y, |dG y|
          ≤ (1 / 2 : ℝ) * Cg * ∫ y, w y ^ 2 := hdG₁_est
        _ ≤ (1 / 2 : ℝ) * Cg * (‖u₀‖ + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hw_sq_le (by positivity)
        _ = A := rfl
    have hdG_B : ∫ y, dG y ^ 2 ≤ B ^ 2 := by
      calc ∫ y, dG y ^ 2
          ≤ Cg ^ 2 * ∫ y, w y ^ 2 := hdG₂_est
        _ ≤ Cg ^ 2 * (‖u₀‖ + 1) ^ 2 := mul_le_mul_of_nonneg_left hw_sq_le (sq_nonneg Cg)
        _ = B ^ 2 := by dsimp only [B]; ring
    have hAB : A / B = (1 / 2 : ℝ) * (‖u₀‖ + 1) := by
      dsimp only [A, B]
      field_simp [hCg_pos.ne', hu1_pos.ne']
    have hl2 := norm_convResolvent_toLp_sq_le hd hK₁ hK₂ hdG₁ hdG₂ hε hA_pos hB_pos hdG_A hdG_B
    have hbi := norm_convResolvent_biharmonicL2_sq_le hd hK₁ hK₂ hdG₁ ε
    have hdG_A_sq : (∫ y, |dG y|) ^ 2 ≤ A ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
        abs_of_nonneg hA_pos.le]; exact hdG_A)
    have hl2_simp : ‖(convResolvent hd hK₁ hK₂ hdG₁ ε).toLp‖ ^ 2 ≤
        ε ^ 2 * Cg ^ 2 * (‖u₀‖ + 1) ^ 4 *
          ((∫ x, |K x|) ^ 2 * (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ) /
              ((2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4)) *
            (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ))) := by
      refine hl2.trans_eq ?_
      rw [hAB, mul_assoc (ε ^ 2 * (∫ x, |K x|) ^ 2 * B ^ 2),
        rpow_selfMap_algebra hd hS_pos hu1_pos]
      dsimp only [B]
      ring
    have hbi_simp : ‖(convResolvent hd hK₁ hK₂ hdG₁ ε).biharmonicL2‖ ^ 2 ≤
        ε ^ 2 * Cg ^ 2 * (‖u₀‖ + 1) ^ 4 * ((∫ x, K x ^ 2) / 4) := by
      calc ‖(convResolvent hd hK₁ hK₂ hdG₁ ε).biharmonicL2‖ ^ 2
          ≤ ε ^ 2 * (∫ y, |dG y|) ^ 2 * ∫ x, K x ^ 2 := hbi
        _ ≤ ε ^ 2 * A ^ 2 * ∫ x, K x ^ 2 := by gcongr
        _ = ε ^ 2 * Cg ^ 2 * (‖u₀‖ + 1) ^ 4 * ((∫ x, K x ^ 2) / 4) := by
            dsimp only [A]
            ring
    have hb_nonneg : 0 ≤ selfMapBracket d K u₀ := by
      rw [selfMapBracket_def]
      have hu1_nonneg : 0 ≤ ‖u₀‖ + 1 := hu1_pos.le
      have hS16_nonneg : 0 ≤ unitSphereMeasure d / 16 := by positivity
      have hrpow1 : 0 ≤ (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) := Real.rpow_nonneg hu1_nonneg _
      have hrpow2 : 0 ≤ (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ)) :=
        Real.rpow_nonneg hS16_nonneg _
      have hden : 0 < (2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4) := by
        have hd4 : 0 < (d : ℝ) - 4 := by
          have : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
          linarith
        positivity
      exact add_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hrpow1) (Nat.cast_nonneg d))
          hden.le) hrpow2)
        (div_nonneg (integral_nonneg fun x ↦ sq_nonneg (K x)) (by norm_num))
    have hsq : ‖auxMap hd hK₁ hK₂ u₀ g₁ ε v - auxMap hd hK₁ hK₂ u₀ g₂ ε v‖ ^ 2 ≤
        (ε * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) * Cg) ^ 2 := by
      rw [hdiff_eq, SobolevH4.norm_sq_eq]
      calc ‖(convResolvent hd hK₁ hK₂ hdG₁ ε).toLp‖ ^ 2 +
            ‖(convResolvent hd hK₁ hK₂ hdG₁ ε).biharmonicL2‖ ^ 2
          ≤ ε ^ 2 * Cg ^ 2 * (‖u₀‖ + 1) ^ 4 *
                ((∫ x, |K x|) ^ 2 * (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ) /
                    ((2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4)) *
                  (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ))) +
              ε ^ 2 * Cg ^ 2 * (‖u₀‖ + 1) ^ 4 * ((∫ x, K x ^ 2) / 4) :=
            add_le_add hl2_simp hbi_simp
        _ = ε ^ 2 * Cg ^ 2 * (‖u₀‖ + 1) ^ 4 * selfMapBracket d K u₀ := by
            rw [selfMapBracket_def]
            ring
        _ = (ε * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) * Cg) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hb_nonneg]
            ring
    calc ‖auxMap hd hK₁ hK₂ u₀ g₁ ε v - auxMap hd hK₁ hK₂ u₀ g₂ ε v‖
        = Real.sqrt (‖auxMap hd hK₁ hK₂ u₀ g₁ ε v - auxMap hd hK₁ hK₂ u₀ g₂ ε v‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((ε * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) * Cg) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = ε * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) * Cg :=
          Real.sqrt_sq (by positivity)

/-- `Theorem 1.5` (`valnbi.tex:442-465`, `792-989`):
for $j = 1, 2$, under the assumptions of `Theorem 1.3`, the resulting stationary solutions
$u_j = u_0 + u_{p,j}$ satisfy
$$\|u_1 - u_2\|_{H^4(\mathbb{R}^d)} \le
  \frac{\varepsilon}{1 - \varepsilon\sigma}(\|u_0\|_{H^4(\mathbb{R}^d)} + 1)^2
  \left[\frac{\|\mathcal{K}\|_{L^1(\mathbb{R}^d)}^2(\|u_0\|_{H^4(\mathbb{R}^d)} + 1)^{\frac{8}{d}-2}
    |S^d|^{\frac{4}{d}}}{16^{\frac{4}{d}}(2\pi)^4}\frac{d}{d-4} +
    \frac{\|\mathcal{K}\|_{L^2(\mathbb{R}^d)}^2}{4}\right]^{\frac{1}{2}}
  \|g_1 - g_2\|_{C^2(I)}.$$ -/
theorem theorem_1_5_resultingSol_continuity {d : ℕ}
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (h11 : IsAdmissibleSourceAndKernel d f K)
    {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g₁)
    (hg₂ : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g₂)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ epsMax d K
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ) :
    let u₀ := unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source
    ‖resultingSol h11 hρ_pos hρ_le hg₁ hε_pos hε_le -
        resultingSol h11 hρ_pos hρ_le hg₂ hε_pos hε_le‖ ≤
      continuityLipschitzConst d K u₀ M ε *
        c2IntervalNorm (nonlinearityInterval d u₀) (g₁ - g₂) := by
  dsimp only
  rw [resultingSol_def, resultingSol_def]
  let u₀ := unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source
  let up₁ := perturbedSol h11 hρ_pos hρ_le hg₁ hε_pos hε_le
  let up₂ := perturbedSol h11 hρ_pos hρ_le hg₂ hε_pos hε_le
  have hsub_eq : (u₀ + up₁) - (u₀ + up₂) = up₁ - up₂ := by abel
  rw [hsub_eq]
  have hfix₁ : auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₁ ε up₁ = up₁ :=
    auxMap_perturbedSol h11 hρ_pos hρ_le hg₁ hε_pos hε_le
  have hfix₂ : auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₂ ε up₂ = up₂ :=
    auxMap_perturbedSol h11 hρ_pos hρ_le hg₂ hε_pos hε_le
  have htri : ‖up₁ - up₂‖ ≤
      ‖auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₁ ε up₁ -
          auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₁ ε up₂‖ +
        ‖auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₁ ε up₂ -
          auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₂ ε up₂‖ := by
    calc ‖up₁ - up₂‖
        = ‖(auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₁ ε up₁ -
              auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₁ ε up₂) +
            (auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₁ ε up₂ -
              auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₂ ε up₂)‖ := by
          rw [hfix₁, hfix₂, sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have hcontr :
      ‖auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₁ ε up₁ -
          auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₁ ε up₂‖ ≤
        ε * contractionSigma d K u₀ M * ‖up₁ - up₂‖ :=
    norm_auxMap_sub_le_of_mem_sobolevBall h11.five_le_dim h11.dim_le_seven
      h11.integrable_kernel h11.memLp_kernel u₀ hρ_le hg₁ hε_pos.le
      (perturbedSol_mem_sobolevBall h11 hρ_pos hρ_le hg₁ hε_pos hε_le)
      (perturbedSol_mem_sobolevBall h11 hρ_pos hρ_le hg₂ hε_pos hε_le)
  have hpert_g :
      ‖auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₁ ε up₂ -
          auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g₂ ε up₂‖ ≤
        ε * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) *
          c2IntervalNorm (nonlinearityInterval d u₀) (g₁ - g₂) :=
    norm_auxMap_sub_fun_le_of_mem_sobolevBall h11.five_le_dim h11.dim_le_seven
      h11.integrable_kernel h11.memLp_kernel u₀ hρ_le hg₁ hg₂ hε_pos.le
      (perturbedSol_mem_sobolevBall h11 hρ_pos hρ_le hg₂ hε_pos hε_le)
  have hsig_lt : ε * contractionSigma d K u₀ M < 1 :=
    eps_mul_contractionSigma_lt_one h11.five_le_dim h11.integrable_kernel h11.memLp_kernel
      h11.kernel_nontrivial u₀ hg₁.1 hρ_pos hρ_le hε_pos.le hε_le
  have h1_sub_pos : 0 < 1 - ε * contractionSigma d K u₀ M := by linarith
  have hmul : (1 - ε * contractionSigma d K u₀ M) * ‖up₁ - up₂‖ ≤
      ε * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) *
        c2IntervalNorm (nonlinearityInterval d u₀) (g₁ - g₂) := by
    linarith [show (1 - ε * contractionSigma d K u₀ M) * ‖up₁ - up₂‖ =
      ‖up₁ - up₂‖ - ε * contractionSigma d K u₀ M * ‖up₁ - up₂‖ by ring]
  have hdiv : ‖up₁ - up₂‖ ≤
      (ε * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) *
        c2IntervalNorm (nonlinearityInterval d u₀) (g₁ - g₂)) /
        (1 - ε * contractionSigma d K u₀ M) :=
    (le_div_iff₀' h1_sub_pos).mpr hmul
  refine hdiv.trans_eq ?_
  dsimp only [continuityLipschitzConst]
  ring

/-- Filter continuity corollary of `Theorem 1.5`: as $\|g_n - g_0\|_{C^2(I)} \to 0$ along any
filter `l` among admissible nonlinearities bounded by `M`, the resulting stationary solutions
$u_n = u_0 + u_{p,n}$ converge to $u = u_0 + u_p$ in $H^4(\mathbb{R}^d)$. -/
theorem tendsto_resultingSol_of_tendsto_c2IntervalNorm {d : ℕ} {ι : Type*}
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (h11 : IsAdmissibleSourceAndKernel d f K)
    {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ι → ℝ → ℝ} {g₀ : ℝ → ℝ}
    (hg : ∀ n, IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M (g n))
    (hg₀ : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g₀)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ epsMax d K
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ)
    {l : Filter ι}
    (hlim : Tendsto
      (fun n ↦ c2IntervalNorm
        (nonlinearityInterval d
          (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) (g n - g₀))
      l (𝓝 0)) :
    Tendsto
      (fun n ↦ resultingSol h11 hρ_pos hρ_le (hg n) hε_pos hε_le)
      l (𝓝 (resultingSol h11 hρ_pos hρ_le hg₀ hε_pos hε_le)) := by
  let u₀ := unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source
  let L : ℝ := continuityLipschitzConst d K u₀ M ε
  have hmul_lim :
      Tendsto (fun n ↦ L * c2IntervalNorm (nonlinearityInterval d u₀) (g n - g₀)) l (𝓝 0) := by
    simpa [mul_zero] using hlim.const_mul L
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_lim
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun n ↦ ?_)
  exact theorem_1_5_resultingSol_continuity h11 hρ_pos hρ_le (hg n) hg₀ hε_pos hε_le

end TheoremOneFive

/-! ### 2. Constructive intended-domain witness and spatial $H^4(\mathbb{R}^5)$ erratum check -/

section NonVacuityAndErratum

private lemma exp_neg_norm_integrable_and_memLp (d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖)) volume ∧
      MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖)) 2 volume ∧
      ¬ ((fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖)) =ᵐ[volume] 0) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖)) volume := by
    simpa [one_mul] using
      (TauCeti.integrable_exp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d)) volume
        (by norm_num : (0 : ℝ) < 1))
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖)) := by
    fun_prop
  have hmem2 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖)) 2 volume := by
    refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr ?_
    refine hint.mono' (hcont.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast (Real.exp (-‖x‖)) 2,
      ← Real.exp_mul]
    have hle : (-‖x‖) * (2 : ℝ) ≤ -‖x‖ := by linarith [norm_nonneg x]
    exact Real.exp_le_exp.mpr hle
  have hne : ¬ ((fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖)) =ᵐ[volume] 0) := by
    intro hae
    have heq := (hcont.ae_eq_iff_eq volume continuous_const).mp hae
    have h0 : Real.exp (-‖(0 : EuclideanSpace ℝ (Fin d))‖) = 0 := congrFun heq 0
    simp at h0
  exact ⟨hint, hmem2, hne⟩

private lemma quad_admissible_on_interval {R M : ℝ} (hR_pos : 0 < R)
    (hM : 2 + 2 * R + R ^ 2 ≤ M) {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1) :
    IsAdmissibleNonlinearity (Set.Icc (-R) R) M (fun z : ℝ ↦ c * z ^ 2) := by
  set g : ℝ → ℝ := fun z ↦ c * z ^ 2
  have hg_c2 : ContDiff ℝ 2 g := by dsimp only [g]; fun_prop
  have hd1 : deriv g = fun z ↦ 2 * c * z := by
    ext z
    have h : HasDerivAt g (2 * c * z) z := by
      convert (hasDerivAt_pow 2 z).const_mul c using 1
      ring
    exact h.deriv
  have hd2 : deriv (deriv g) = fun _ ↦ 2 * c := by
    rw [hd1]
    ext z
    have h : HasDerivAt (fun t : ℝ ↦ 2 * c * t) (2 * c) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * c)
    exact h.deriv
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
  have hsup0 : supNormOn (Set.Icc (-R) R) g ≤ R ^ 2 := by
    refine csSup_le ⟨|g 0|, 0, hzero_mem, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have habs : |z| ≤ R := abs_le.mpr hz
    dsimp only [g]
    rw [abs_mul, abs_of_pos hc_pos, abs_pow]
    calc c * |z| ^ 2
        ≤ 1 * |z| ^ 2 := mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
      _ = |z| ^ 2 := one_mul _
      _ ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg z) habs 2
  have hsup1 : supNormOn (Set.Icc (-R) R) (deriv g) ≤ 2 * R := by
    refine csSup_le ⟨|deriv g 0|, 0, hzero_mem, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have habs : |z| ≤ R := abs_le.mpr hz
    dsimp only
    rw [hd1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc_pos]
    nlinarith [abs_nonneg z]
  have hsup2 : supNormOn (Set.Icc (-R) R) (deriv (deriv g)) ≤ 2 := by
    refine csSup_le ⟨|deriv (deriv g) 0|, 0, hzero_mem, rfl⟩ ?_
    rintro _ ⟨z, _, rfl⟩
    dsimp only
    rw [hd2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc_pos]
    linarith
  have hnorm : c2IntervalNorm (Set.Icc (-R) R) g ≤ M := by
    rw [c2IntervalNorm_Icc_eq_global hR_pos hg_c2]
    linarith
  have hM_pos : 0 < M := by nlinarith
  refine ⟨hM_pos, hg_c2.contDiffOn, by simp [g], ?_, hnorm, ⟨R, ⟨by linarith, le_rfl⟩, ?_⟩⟩
  · rw [hd1]
    simp
  · dsimp only [g]
    positivity

/-- Constructive intended-domain non-vacuity witness in $H^4(\mathbb{R}^5)$:
all hypotheses of `Theorem 1.3` and `Theorem 1.5` hold simultaneously on a concrete radial
exponential source/kernel $f(x) = \mathcal{K}(x) = e^{-\|x\|}$ with quadratic nonlinearities
$g_1(z) = \frac{1}{2} z^2$ and $g_2(z) = z^2$, producing two nontrivial distinct stationary
solutions $u_1 \ne u_2$ in $H^4(\mathbb{R}^5)$. -/
theorem intendedDomain_witness_d5 :
    ∃ (f K : EuclideanSpace ℝ (Fin 5) → ℝ)
      (g₁ g₂ : ℝ → ℝ) (ρ M ε : ℝ)
      (h11 : IsAdmissibleSourceAndKernel 5 f K)
      (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
      (hg₁ : IsAdmissibleNonlinearity
        (nonlinearityInterval 5
          (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g₁)
      (hg₂ : IsAdmissibleNonlinearity
        (nonlinearityInterval 5
          (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g₂)
      (hε_pos : 0 < ε)
      (hε_le : ε ≤ epsMax 5 K
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ),
      resultingSol h11 hρ_pos hρ_le hg₁ hε_pos hε_le ≠ 0 ∧
      resultingSol h11 hρ_pos hρ_le hg₂ hε_pos hε_le ≠ 0 ∧
      resultingSol h11 hρ_pos hρ_le hg₁ hε_pos hε_le ≠
        resultingSol h11 hρ_pos hρ_le hg₂ hε_pos hε_le := by
  let f : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ Real.exp (-‖x‖)
  obtain ⟨hf₁, hf₂, hf_ne⟩ := exp_neg_norm_integrable_and_memLp 5
  let h11 : IsAdmissibleSourceAndKernel 5 f f :=
    { five_le_dim := le_rfl
      dim_le_seven := by norm_num
      integrable_source := hf₁
      memLp_source := hf₂
      source_nontrivial := hf_ne
      integrable_kernel := hf₁
      memLp_kernel := hf₂
      kernel_nontrivial := hf_ne }
  let u₀ := unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source
  let R : ℝ := nonlinearityRadius 5 u₀
  have hR_pos : 0 < R := by
    dsimp only [R]
    rw [nonlinearityRadius_def]
    have hce_pos : 0 < sobolevEmbeddingConst 5 := sobolevEmbeddingConst_pos (by norm_num)
    nlinarith [norm_nonneg u₀]
  let M : ℝ := 2 + 2 * R + R ^ 2
  let g₁ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
  let g₂ : ℝ → ℝ := fun z ↦ 1 * z ^ 2
  have hg₁ : IsAdmissibleNonlinearity (nonlinearityInterval 5 u₀) M g₁ :=
    quad_admissible_on_interval hR_pos le_rfl (by norm_num) (by norm_num)
  have hg₂ : IsAdmissibleNonlinearity (nonlinearityInterval 5 u₀) M g₂ :=
    quad_admissible_on_interval hR_pos le_rfl (by norm_num) (by norm_num)
  have heps_max_pos : 0 < epsMax 5 f u₀ M 1 :=
    epsMax_pos (by norm_num) hf₁ hf₂ hf_ne u₀ hg₁.1 (by norm_num)
  let ε : ℝ := epsMax 5 f u₀ M 1 / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ epsMax 5 f u₀ M 1 := by dsimp only [ε]; linarith
  refine ⟨f, f, g₁, g₂, 1, M, ε, h11, by norm_num, le_rfl, hg₁, hg₂, hε_pos, hε_le,
    resultingSol_ne_zero h11 (by norm_num) le_rfl hg₁ hε_pos hε_le,
    resultingSol_ne_zero h11 (by norm_num) le_rfl hg₂ hε_pos hε_le, ?_⟩
  intro heq
  rw [resultingSol_def, resultingSol_def] at heq
  have hup_eq :
      perturbedSol h11 (by norm_num) le_rfl hg₁ hε_pos hε_le =
        perturbedSol h11 (by norm_num) le_rfl hg₂ hε_pos hε_le :=
    add_left_cancel heq
  set up := perturbedSol h11 (by norm_num) le_rfl hg₁ hε_pos hε_le
  have hfix₁ : auxMap (by norm_num) hf₁ hf₂ u₀ g₁ ε up = up :=
    auxMap_perturbedSol h11 (by norm_num) le_rfl hg₁ hε_pos hε_le
  have hfix₂ : auxMap (by norm_num) hf₁ hf₂ u₀ g₂ ε up = up := by
    rw [hup_eq]
    exact auxMap_perturbedSol h11 (by norm_num) le_rfl hg₂ hε_pos hε_le
  have hup_mem := perturbedSol_mem_sobolevBall h11 (by norm_num) le_rfl hg₁ hε_pos hε_le
  obtain ⟨hG₁, haux₁⟩ :=
    auxMap_eq_convResolvent_of_mem_sobolevBall (by norm_num) (by norm_num) hf₁ hf₂ u₀ le_rfl
      hg₁ ε hup_mem
  obtain ⟨hG₂, haux₂⟩ :=
    auxMap_eq_convResolvent_of_mem_sobolevBall (by norm_num) (by norm_num) hf₁ hf₂ u₀ le_rfl
      hg₂ ε hup_mem
  have hres_eq : convResolvent (by norm_num) hf₁ hf₂ hG₁ ε =
      convResolvent (by norm_num) hf₁ hf₂ hG₂ ε := by
    rw [← haux₁, hfix₁, ← haux₂, hfix₂]
  have hrhs_ae :
      convRhs f (fun y ↦ g₁ (u₀.toLp y + up.toLp y)) ε =ᵐ[volume]
        convRhs f (fun y ↦ g₂ (u₀.toLp y + up.toLp y)) ε := by
    have hlin := congrArg (negLaplacianAddBiharmonicCLM 5) hres_eq
    rw [negLaplacianAddBiharmonicCLM_convResolvent,
      negLaplacianAddBiharmonicCLM_convResolvent] at hlin
    filter_upwards [(memLp_convRhs_two hf₁ hf₂ hG₁ ε).coeFn_toLp,
      (memLp_convRhs_two hf₁ hf₂ hG₂ ε).coeFn_toLp, Lp.ext_iff.mp hlin] with x hx1 hx2 hx3
    rw [← hx1, hx3, hx2]
  have hG₂_eq : (fun y ↦ g₂ (u₀.toLp y + up.toLp y)) =
      fun y ↦ 2 * g₁ (u₀.toLp y + up.toLp y) := by
    ext y
    dsimp only [g₁, g₂]
    ring
  have hconv_double :
      convRhs f (fun y ↦ g₂ (u₀.toLp y + up.toLp y)) ε =
        fun x ↦ 2 * convRhs f (fun y ↦ g₁ (u₀.toLp y + up.toLp y)) ε x := by
    ext x
    rw [hG₂_eq, convRhs_def, convRhs_def, convolution_def, convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    have hmul : (fun y ↦ f y * (2 * g₁ (u₀.toLp (x - y) + up.toLp (x - y)))) =
        fun y ↦ 2 * (f y * g₁ (u₀.toLp (x - y) + up.toLp (x - y))) := by
      ext y; ring
    rw [hmul, integral_const_mul]
    ring
  have hrhs₁_zero : convRhs f (fun y ↦ g₁ (u₀.toLp y + up.toLp y)) ε =ᵐ[volume] 0 := by
    filter_upwards [hrhs_ae] with x hx
    rw [hconv_double] at hx
    dsimp only [Pi.zero_apply]
    linarith
  have hup_zero : up = 0 := by
    rw [← hfix₁, haux₁]
    refine (convResolvent_unique (by norm_num) hf₁ hf₂ hG₁ ε ?_).symm
    rw [map_zero]
    apply Lp.ext_iff.mpr
    filter_upwards [(memLp_convRhs_two hf₁ hf₂ hG₁ ε).coeFn_toLp, hrhs₁_zero,
      Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 5)))] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hconv_u0_zero :
      MeasureTheory.convolution f (fun y ↦ g₁ (u₀.toLp y)) (ContinuousLinearMap.mul ℝ ℝ) volume
        =ᵐ[volume] 0 := by
    have harg : (fun y ↦ g₁ (u₀.toLp y + up.toLp y)) =ᵐ[volume]
        fun y ↦ g₁ (u₀.toLp y) := by
      rw [hup_zero, SobolevH4.toLp_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 5)))] with y hy
      rw [hy, Pi.zero_apply, add_zero]
    have hcongr := convRhs_congr_right f harg ε
    filter_upwards [hrhs₁_zero] with x hx
    rw [congrFun hcongr x, convRhs_def] at hx
    dsimp only [Pi.zero_apply] at hx ⊢
    exact (mul_eq_zero.mp hx).resolve_left hε_pos.ne'
  have hG_u0_int : Integrable (fun y ↦ g₁ (u₀.toLp y)) volume := by
    have h1 : Integrable (fun y ↦ g₁ (u₀.toLp y + up.toLp y)) volume := hG₁
    refine h1.congr ?_
    rw [hup_zero, SobolevH4.toLp_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 5)))] with y hy
    rw [hy, Pi.zero_apply, add_zero]
  have hfourier_zero := fourierStdReal_convolution hf₁ hG_u0_int 0
  have hconv_f_zero :
      fourierStdReal
        (MeasureTheory.convolution f (fun y ↦ g₁ (u₀.toLp y)) (ContinuousLinearMap.mul ℝ ℝ) volume)
        0 = 0 := by
    rw [fourierStdReal_apply]
    have hint0 : ∫ x, Complex.exp (-(⟪x, (0 : EuclideanSpace ℝ (Fin 5))⟫_ℝ : ℂ) * Complex.I) *
        ((MeasureTheory.convolution f (fun y ↦ g₁ (u₀.toLp y))
          (ContinuousLinearMap.mul ℝ ℝ) volume x : ℝ) : ℂ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hconv_u0_zero] with x hx
      rw [hx]
      simp
    rw [hint0, mul_zero]
  rw [hconv_f_zero] at hfourier_zero
  have hf_int_pos : 0 < ∫ x, f x := by
    have hnonneg : 0 ≤ ∫ x, f x := integral_nonneg fun x ↦ Real.exp_nonneg _
    refine lt_of_le_of_ne hnonneg (fun heq0 ↦ hf_ne ?_)
    exact (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.exp_nonneg _) hf₁).mp heq0.symm
  have hf0_ne : fourierStdReal f 0 ≠ 0 := by
    rw [fourierStdReal_apply]
    simp only [inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
      one_mul]
    have hpi_ne : (((2 * Real.pi) ^ (-(5 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hint_c : (∫ x, (f x : ℂ)) = ((∫ x, f x : ℝ) : ℂ) := integral_complex_ofReal
    rw [hint_c]
    exact mul_ne_zero hpi_ne (Complex.ofReal_ne_zero.mpr hf_int_pos.ne')
  have hpi_pow_ne : (((2 * Real.pi) ^ ((5 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hG0_zero : fourierStdReal (fun y ↦ g₁ (u₀.toLp y)) 0 = 0 :=
    (mul_eq_zero.mp hfourier_zero.symm).resolve_left (mul_ne_zero hpi_pow_ne hf0_ne)
  rw [fourierStdReal_apply] at hG0_zero
  simp only [inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
    one_mul] at hG0_zero
  have hpi_neg_ne : (((2 * Real.pi) ^ (-(5 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hintG_c : (∫ y, ((g₁ (u₀.toLp y) : ℝ) : ℂ)) = ((∫ y, g₁ (u₀.toLp y) : ℝ) : ℂ) :=
    integral_complex_ofReal
  rw [hintG_c] at hG0_zero
  have hintG_zero : ∫ y, g₁ (u₀.toLp y) = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hG0_zero).resolve_left hpi_neg_ne)
  have hG_ae_zero : (fun y ↦ g₁ (u₀.toLp y)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ by dsimp only [g₁]; positivity) hG_u0_int).mp
      hintG_zero
  have hu0_zero : u₀ = 0 := by
    apply SobolevH4.ext_toLp
    apply Lp.ext_iff.mpr
    filter_upwards [hG_ae_zero,
      Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 5)))] with y hy1 hy2
    dsimp only [g₁, Pi.zero_apply] at hy1
    have hsq0 : (u₀.toLp y) ^ 2 = 0 := by linarith
    rw [SobolevH4.toLp_zero, hy2, Pi.zero_apply, sq_eq_zero_iff.mp hsq0]
  exact unperturbedSol_ne_zero (by norm_num) hf₁ hf₂ hf_ne hu0_zero

/-- Genuine $H^4(\mathbb{R}^5)$ spatial counterexample to the intermediate pointwise and integral
inequalities at `valnbi.tex:701-708`: under all standing hypotheses of `Theorem 1.3`
(`IsAdmissibleSourceAndKernel 5 f K` with $f(x) = \mathcal{K}(x) = c e^{-\|x\|}$ normalized so
$\|u_0\|_{H^4(\mathbb{R}^5)} = 1/4$ and $u_0 \ne 0$, together with `IsAdmissibleNonlinearity` for
$g(z) = z^3$ on $I = [-R, R]$ where $R = c_e \|u_0\|_{H^4} + c_e$ and
$M = 6R + 3R^2 + R^3 + 1$), taking $v_1 = u_0 \in B_1$ and $v_2 = -3 u_0 \in B_1$ gives
$2 u_0 + v_1 + v_2 = 0$, so both the printed pointwise upper bound
$\frac{M}{2}|(v_1(x) - v_2(x))(2u_0(x) + v_1(x) + v_2(x))|$ (`valnbi.tex:701-702`) and the
printed $L^2$-norm Cauchy–Schwarz upper bound
$\frac{M}{2}\|v_1 - v_2\|_{L^2(\mathbb{R}^5)}\|2u_0 + v_1 + v_2\|_{L^2(\mathbb{R}^5)}$
(`valnbi.tex:706-708`) vanish, whereas
$\int_{\mathbb{R}^5} |g(u_0(x) + v_1(x)) - g(u_0(x) + v_2(x))|\,\mathrm{d}x =
  16 \int_{\mathbb{R}^5} |u_0(x)|^3\,\mathrm{d}x > 0$. -/
theorem erratum_H4_lines_701_708_counterexample :
    ∃ (f K : EuclideanSpace ℝ (Fin 5) → ℝ)
      (h11 : IsAdmissibleSourceAndKernel 5 f K)
      (v₁ v₂ : SobolevH4 5) (g : ℝ → ℝ) (M : ℝ),
      let u₀ := unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source
      u₀ ≠ 0 ∧
      IsAdmissibleNonlinearity (nonlinearityInterval 5 u₀) M g ∧
      v₁ ∈ sobolevBall 5 1 ∧
      v₂ ∈ sobolevBall 5 1 ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin 5) ∂volume,
        (M / 2) * |(v₁.toLp x - v₂.toLp x) *
          (2 * u₀.toLp x + v₁.toLp x + v₂.toLp x)| = 0) ∧
      (∫ x : EuclideanSpace ℝ (Fin 5),
        (M / 2) * |(v₁.toLp x - v₂.toLp x) *
          (2 * u₀.toLp x + v₁.toLp x + v₂.toLp x)|) = 0 ∧
      (M / 2) * ‖v₁.toLp - v₂.toLp‖ * ‖(2 : ℝ) • u₀.toLp + v₁.toLp + v₂.toLp‖ = 0 ∧
      0 < ∫ x : EuclideanSpace ℝ (Fin 5),
        |g (u₀.toLp x + v₁.toLp x) - g (u₀.toLp x + v₂.toLp x)| := by
  let f₀ : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ Real.exp (-‖x‖)
  obtain ⟨hf₀_1, hf₀_2, hf₀_ne⟩ := exp_neg_norm_integrable_and_memLp 5
  let u₀_base : SobolevH4 5 := unperturbedSol (by norm_num) hf₀_1 hf₀_2
  have hu₀_base_ne : u₀_base ≠ 0 := unperturbedSol_ne_zero (by norm_num) hf₀_1 hf₀_2 hf₀_ne
  have hu₀_base_pos : 0 < ‖u₀_base‖ := norm_pos_iff.mpr hu₀_base_ne
  let c : ℝ := 1 / (4 * ‖u₀_base‖)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let f : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ c * f₀ x
  have hf₁ : Integrable f volume := hf₀_1.const_mul c
  have hf₂ : MemLp f 2 volume := hf₀_2.const_mul c
  have hf_ne : ¬ (f =ᵐ[volume] 0) := by
    intro hae
    apply hf₀_ne
    filter_upwards [hae] with x hx
    dsimp only [f, Pi.zero_apply] at hx ⊢
    exact (mul_eq_zero.mp hx).resolve_left hc_pos.ne'
  let h11 : IsAdmissibleSourceAndKernel 5 f f :=
    { five_le_dim := le_rfl
      dim_le_seven := by norm_num
      integrable_source := hf₁
      memLp_source := hf₂
      source_nontrivial := hf_ne
      integrable_kernel := hf₁
      memLp_kernel := hf₂
      kernel_nontrivial := hf_ne }
  let u₀ : SobolevH4 5 := unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source
  have htoLp_smul : c • hf₀_2.toLp f₀ = hf₂.toLp f := by
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_smul c (hf₀_2.toLp f₀), hf₀_2.coeFn_toLp, hf₂.coeFn_toLp]
      with x hx1 hx2 hx3
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, hx3]
  have hu₀_eq : u₀ = c • u₀_base := by
    apply negLaplacianAddBiharmonicCLM_injective 5
    rw [negLaplacianAddBiharmonicCLM_unperturbedSol, map_smul,
      negLaplacianAddBiharmonicCLM_unperturbedSol, htoLp_smul]
  have hu₀_norm : ‖u₀‖ = 1 / 4 := by
    rw [hu₀_eq, norm_smul, Real.norm_of_nonneg hc_pos.le]
    dsimp only [c]
    calc (1 / (4 * ‖u₀_base‖)) * ‖u₀_base‖
        = (1 / 4) * (‖u₀_base‖ / ‖u₀_base‖) := by ring
      _ = (1 / 4) * 1 := by rw [div_self hu₀_base_pos.ne']
      _ = 1 / 4 := mul_one _
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu₀_norm
    norm_num at hu₀_norm
  let v₁ : SobolevH4 5 := u₀
  let v₂ : SobolevH4 5 := (-3 : ℝ) • u₀
  have hv₁_ball : v₁ ∈ sobolevBall 5 1 := by
    rw [mem_sobolevBall_iff]
    dsimp only [v₁]
    linarith [hu₀_norm]
  have hv₂_ball : v₂ ∈ sobolevBall 5 1 := by
    rw [mem_sobolevBall_iff]
    dsimp only [v₂]
    rw [norm_smul, Real.norm_of_nonpos (by norm_num : (-3 : ℝ) ≤ 0), hu₀_norm]
    norm_num
  let g : ℝ → ℝ := fun z ↦ z ^ 3
  let R : ℝ := nonlinearityRadius 5 u₀
  have hR_pos : 0 < R := by
    dsimp only [R]
    rw [nonlinearityRadius_def]
    have hce_pos : 0 < sobolevEmbeddingConst 5 := sobolevEmbeddingConst_pos (by norm_num)
    nlinarith [norm_nonneg u₀]
  let M : ℝ := 6 * R + 3 * R ^ 2 + R ^ 3 + 1
  have hg_c2 : ContDiff ℝ 2 g := by dsimp only [g]; fun_prop
  have hd1 : deriv g = fun z ↦ 3 * z ^ 2 := by
    ext z
    have h : HasDerivAt g (3 * z ^ 2) z := by convert hasDerivAt_pow 3 z using 1
    exact h.deriv
  have hd2 : deriv (deriv g) = fun z ↦ 6 * z := by
    rw [hd1]
    ext z
    have h : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * z) z := by
      convert (hasDerivAt_pow 2 z).const_mul 3 using 1; ring
    exact h.deriv
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
  have hsup0 : supNormOn (Set.Icc (-R) R) g ≤ R ^ 3 := by
    refine csSup_le ⟨|g 0|, 0, hzero_mem, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only [g]
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) 3
  have hsup1 : supNormOn (Set.Icc (-R) R) (deriv g) ≤ 3 * R ^ 2 := by
    refine csSup_le ⟨|deriv g 0|, 0, hzero_mem, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hd1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) 2)
      (by norm_num)
  have hsup2 : supNormOn (Set.Icc (-R) R) (deriv (deriv g)) ≤ 6 * R := by
    refine csSup_le ⟨|deriv (deriv g) 0|, 0, hzero_mem, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hd2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith [abs_le.mpr hz]
  have hadm : IsAdmissibleNonlinearity (nonlinearityInterval 5 u₀) M g := by
    have hnorm : c2IntervalNorm (nonlinearityInterval 5 u₀) g ≤ M := by
      change c2IntervalNorm (Set.Icc (-R) R) g ≤ M
      rw [c2IntervalNorm_Icc_eq_global hR_pos hg_c2]
      dsimp only [M]
      linarith
    refine ⟨by dsimp only [M]; positivity, hg_c2.contDiffOn, by simp [g], ?_, hnorm,
      ⟨R, ⟨by linarith, le_rfl⟩, ?_⟩⟩
    · rw [hd1]; simp
    · dsimp only [g]; positivity
  have hv₂_ae : (v₂.toLp : EuclideanSpace ℝ (Fin 5) → ℝ) =ᵐ[volume]
      fun x ↦ -3 * u₀.toLp x := by
    filter_upwards [Lp.coeFn_smul (-3 : ℝ) u₀.toLp] with x hx
    dsimp only [v₂]
    rw [SobolevH4.toLp_smul, hx, Pi.smul_apply, smul_eq_mul]
  have hpt_ae_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin 5) ∂volume,
      (M / 2) * |(v₁.toLp x - v₂.toLp x) *
        (2 * u₀.toLp x + v₁.toLp x + v₂.toLp x)| = 0 := by
    filter_upwards [hv₂_ae] with x hx
    have hv₁' : v₁.toLp x = u₀.toLp x := rfl
    have hfac : 2 * u₀.toLp x + v₁.toLp x + v₂.toLp x = 0 := by
      rw [hv₁', hx]
      ring
    rw [hfac, mul_zero, abs_zero, mul_zero]
  have hl2_sum_zero : (2 : ℝ) • u₀.toLp + v₁.toLp + v₂.toLp = 0 := by
    dsimp only [v₁, v₂]
    rw [SobolevH4.toLp_smul]
    calc (2 : ℝ) • u₀.toLp + u₀.toLp + (-3 : ℝ) • u₀.toLp
        = (2 + 1 + -3 : ℝ) • u₀.toLp := by simp only [add_smul, one_smul]
      _ = (0 : ℝ) • u₀.toLp := by norm_num
      _ = 0 := zero_smul ℝ _
  have hu₀_toLp_ne : ¬ (u₀.toLp =ᵐ[volume] 0) := by
    intro hae
    apply hu₀_ne
    apply SobolevH4.ext_toLp
    rw [SobolevH4.toLp_zero]
    exact Lp.ext_iff.mpr (hae.trans (Lp.coeFn_zero ℝ 2 _).symm)
  have hcub_int : Integrable (fun x : EuclideanSpace ℝ (Fin 5) ↦ |u₀.toLp x| ^ 3) volume := by
    have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin 5) ↦ |u₀.toLp x| ^ 2) volume := by
      simpa [Real.norm_eq_abs] using (Lp.memLp u₀.toLp).norm.integrable_sq
    let B : ℝ := sobolevEmbeddingConst 5 * ‖u₀‖
    have hB_nonneg : 0 ≤ B :=
      mul_nonneg (sobolevEmbeddingConst_pos (by norm_num)).le (norm_nonneg u₀)
    refine (hsq_int.const_mul B).mono'
      (((Lp.memLp u₀.toLp).norm.aestronglyMeasurable).pow 3) ?_
    filter_upwards [sobolev_embedding_ae_norm_le (by norm_num : 5 ≤ 7) u₀] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    calc |u₀.toLp x| ^ 3
        = |u₀.toLp x| * |u₀.toLp x| ^ 2 := by ring
      _ ≤ B * |u₀.toLp x| ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hcub_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 5), |u₀.toLp x| ^ 3 := by
    have hnonneg : 0 ≤ ∫ x, |u₀.toLp x| ^ 3 :=
      integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
    refine lt_of_le_of_ne hnonneg (fun heq0 ↦ hu₀_toLp_ne ?_)
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun _ ↦ pow_nonneg (abs_nonneg _) 3) hcub_int).mp heq0.symm
    filter_upwards [hae] with x hx
    exact abs_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hx)
  refine ⟨f, f, h11, v₁, v₂, g, M, hu₀_ne, hadm, hv₁_ball, hv₂_ball, hpt_ae_zero,
    integral_eq_zero_of_ae hpt_ae_zero, ?_, ?_⟩
  · rw [hl2_sum_zero, norm_zero, mul_zero]
  · have hrew : (fun x : EuclideanSpace ℝ (Fin 5) ↦
          |g (u₀.toLp x + v₁.toLp x) - g (u₀.toLp x + v₂.toLp x)|) =ᵐ[volume]
        fun x ↦ 16 * |u₀.toLp x| ^ 3 := by
      filter_upwards [hv₂_ae] with x hx
      have hv₁' : v₁.toLp x = u₀.toLp x := rfl
      rw [hv₁', hx]
      dsimp only [g]
      have hsub : (u₀.toLp x + u₀.toLp x) ^ 3 - (u₀.toLp x + -3 * u₀.toLp x) ^ 3 =
          16 * (u₀.toLp x) ^ 3 := by ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_pow]
    rw [integral_congr_ae hrew, integral_const_mul]
    linarith

end NonVacuityAndErratum

end Papers.arxiv_2603_07804
