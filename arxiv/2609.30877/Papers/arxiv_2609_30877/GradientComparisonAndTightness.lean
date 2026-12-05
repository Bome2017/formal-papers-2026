module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, "Tight Stochastic
   Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax Optimization",
   arXiv:2609.30877, https://arxiv.org/abs/2609.30877. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30877.ProblemClass
public import Papers.arxiv_2609_30877.OracleModel
public import Papers.arxiv_2609_30877.DualChainInstance
public import Papers.arxiv_2609_30877.StochLowerBound
public import Papers.arxiv_2609_30877.DetChainInstance
public import Papers.arxiv_2609_30877.DetLowerBound
public import Papers.arxiv_2609_30877.SapdPlusAlg
public import Papers.arxiv_2609_30877.SapdPlusUpperBound

/-!
# Gradient Comparison, Tight Stochastic Complexity of SAPD+,
and Controlled-Cross-Derivative Tightness

This module formalizes Section 3, Section 5
(`\label{sec:sapd-proof}`: `\label{lem:comparison}` and `\label{thm:sapd-tight}`), and Appendix E
(`\label{app:gradient-tight}`: `\label{cor:gradient-tight}` and the primal-gap vs. primal-dual
gap separation) of Qihao Zhou, *"Tight Stochastic Condition-Number Dependence in
Nonconvex-Strongly-Concave Minimax Optimization"* (`arXiv:2609.30877`).

## Main Results

- `combined_worstCaseGradComplexity_lower_bound`:
  combining the deterministic lower bound (`DetLowerBound.lean`) and the stochastic dual-chain
  lower bound (`StochLowerBound.lean`) yields
  `Ω(L Δ (√κ / ε² + κ σ² / ε⁴))` over `InClassF L μ Δ`.
- `lipschitz_dualMaximizer_of_norm_crossSecondDeriv_le`,
  `lipschitz_gradient_primalFun_of_norm_crossSecondDeriv_le`,
  `norm_gradient_primalFun_le_mul_moreauEnvPhi`, and
  `norm_gradient_primalFun_le_two_mul_moreauEnvPhi`: `(b / μ)`-Lipschitz continuity of `y^*(x)`,
  `(L + b² / μ)`-smoothness of `Φ`, and `‖∇Φ(x)‖ ≤ 2 ‖∇Φ_{1/(2L)}(x)‖` when `b ≤ √(μ L)`.
- `sapd_tight_complexity`: tight two-sided oracle complexity
  `𝔑_env(ℳ(L, μ, G), σ, ε) = Θ(κ L G σ² / ε⁴)` in the regime `κ ≥ C`, `ε² ≤ L G / (440 C)`,
  `σ ≥ ε`.
- `gradient_tight_inClassC`: tight
  two-sided primal-gradient complexity `Θ(κ L G σ² / ε⁴)` over `𝒞(L, μ, G)`, attained by SAPD+
  run at accuracy `ε / 2`, together with `primalGap_zero_pdGap_eq_separation` showing that `Δ`
  cannot replace `G` in the SAPD+ bound.
-/

@[expose] public section

open scoped InnerProductSpace Gradient
open MeasureTheory

noncomputable section

namespace Papers.arxiv_2609_30877

/-! ### 1. Combined Deterministic and Stochastic Lower Bound -/

section CombinedLowerBound

/-- **Combined worst-case primal-gradient lower bound**: under `0 < L`, `0 < μ`, `0 < Δ`, `0 <
ε`, `0 ≤ σ`, `370 ≤ L / μ`, and
`ε ^ 2 ≤ L * Δ / (96 * 370)`, combining the deterministic tridiagonal lower bound
(`det_worstCaseGradComplexity_lower_bound`) with the stochastic dual-chain lower bound
(`worstCaseGradComplexity_inClassF_lower_bound`) via `max a b ≥ (a + b) / 2` gives
`⌊(1 / 2) * (c_det * √(L / μ) * L * Δ / ε² + c_lower * (L * Δ / ε² + (L / μ) * L * Δ * σ² / ε⁴))⌋
  < worstCaseGradComplexity (InClassF L μ Δ) σ ε`. -/
theorem combined_worstCaseGradComplexity_lower_bound {L μ Δ ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hκ : C_const ≤ L / μ) (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) :
    (Nat.floor ((1 / 2) *
        (c_det * Real.sqrt (L / μ) * L * Δ / ε ^ 2 +
          c_lower * (L * Δ / ε ^ 2 + (L / μ) * L * Δ * σ ^ 2 / ε ^ 4))) : ℕ∞) <
      worstCaseGradComplexity (InClassF L μ Δ) σ ε := by
  have hκ370 : (370 : ℝ) ≤ L / μ := hκ
  have hreg370 : ε ^ 2 ≤ L * Δ / (96 * 370) := hε_dom
  have hdet := det_worstCaseGradComplexity_lower_bound hL hμ hΔ hε hκ370 hreg370 σ
  have hstoch := worstCaseGradComplexity_inClassF_lower_bound hL hμ hΔ hε hσ hκ hε_dom
  cases hC : worstCaseGradComplexity (InClassF L μ Δ) σ ε with
  | top => exact WithTop.coe_lt_top _
  | coe n =>
    rw [hC] at hdet hstoch
    norm_cast at hdet hstoch ⊢
    have ha : c_det * Real.sqrt (L / μ) * L * Δ / ε ^ 2 < (n : ℝ) := Nat.lt_of_floor_lt hdet
    have hb : c_lower * (L * Δ / ε ^ 2 + (L / μ) * L * Δ * σ ^ 2 / ε ^ 4) < (n : ℝ) :=
      Nat.lt_of_floor_lt hstoch
    have hnn : 0 ≤ (1 / 2 : ℝ) *
        (c_det * Real.sqrt (L / μ) * L * Δ / ε ^ 2 +
          c_lower * (L * Δ / ε ^ 2 + (L / μ) * L * Δ * σ ^ 2 / ε ^ 4)) := by
      have hc1 : 0 < c_det := by rw [c_det_def]; positivity
      have hc2 : 0 < c_lower := c_lower_pos
      positivity
    exact (Nat.floor_lt hnn).mpr (by linarith)

end CombinedLowerBound

/-! ### 2. Gradient Comparison at the Same Point -/

section GradientComparison

private lemma inner_gradY_sub_nonpos_of_isMaxOn {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin dy))} {L : ℝ}
    (hY : Convex ℝ Y) (hsmooth : IsJointlySmoothOn f Y L)
    {x : EuclideanSpace ℝ (Fin dx)} {y y' : EuclideanSpace ℝ (Fin dy)}
    (hy : y ∈ Y) (hy' : y' ∈ Y) (hmax : IsMaxOn (f x) Y y) :
    ⟪gradY f x y, y' - y⟫_ℝ ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦ f x (y + t • (y' - y))
  have hpath : HasFDerivAt (fun t : ℝ ↦ y + t • (y' - y))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (y' - y)) 0 := by
    simpa using ((hasFDerivAt_id (0 : ℝ)).smul_const (y' - y)).const_add y
  have h0 : y + (0 : ℝ) • (y' - y) = y := by simp
  have hgrad : HasFDerivAt (f x)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dy)) (gradY f x y))
      (y + (0 : ℝ) • (y' - y)) := by
    rw [h0]
    exact (hasGradientAt_gradY_of_isJointlySmoothOn hsmooth x hy).hasFDerivAt
  have hg_fderiv := hgrad.comp (0 : ℝ) hpath
  have hg_deriv : HasDerivAt g ⟪gradY f x y, y' - y⟫_ℝ 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hg_fderiv.congr_fderiv ?_
    ext; simp [InnerProductSpace.toDual_apply_apply]
  refine le_of_tendsto hg_deriv.tendsto_slope_zero_right
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)) fun t ht ↦ ?_)
  have hmem : y + t • (y' - y) ∈ Y := by
    have hcomb : y + t • (y' - y) = (1 - t) • y + t • y' := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hY hy hy' (by linarith [ht.2]) ht.1.le (by ring)
  have hle : g t ≤ g 0 := by
    change f x (y + t • (y' - y)) ≤ f x (y + (0 : ℝ) • (y' - y))
    simpa using hmax hmem
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr hle)

/-- Under `InClassM L μ G P` and `‖crossSecondDeriv P.f x y‖ ≤ b` (`0 ≤ b`), the unique dual
maximizer `y^*(x) = dualMaximizer P.f P.Y x` is `(b / μ)`-Lipschitz on `ℝ^{dx}`. -/
theorem lipschitz_dualMaximizer_of_norm_crossSecondDeriv_le {dx dy : ℕ}
    {P : MinimaxProblem dx dy} {L μ G b : ℝ}
    (hM : InClassM L μ G P) (hb0 : 0 ≤ b)
    (hb : ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y, ‖crossSecondDeriv P.f x y‖ ≤ b)
    (x x' : EuclideanSpace ℝ (Fin dx)) :
    ‖dualMaximizer P.f P.Y x - dualMaximizer P.f P.Y x'‖ ≤ (b / μ) * ‖x - x'‖ := by
  obtain ⟨hμ, _, hdom, hsmooth, hconc, _, hc2, _, _⟩ := show InClassM L μ G P from hM
  set y := dualMaximizer P.f P.Y x
  set y' := dualMaximizer P.f P.Y x'
  have hy : y ∈ P.Y := dualMaximizer_mem hdom hsmooth hconc x
  have hy' : y' ∈ P.Y := dualMaximizer_mem hdom hsmooth hconc x'
  have hopt1 : ⟪gradY P.f x y, y' - y⟫_ℝ ≤ 0 :=
    inner_gradY_sub_nonpos_of_isMaxOn hdom.convex hsmooth hy hy'
      (isMaxOn_dualMaximizer hdom hsmooth hconc x)
  have hopt2 : ⟪gradY P.f x' y', y - y'⟫_ℝ ≤ 0 :=
    inner_gradY_sub_nonpos_of_isMaxOn hdom.convex hsmooth hy' hy
      (isMaxOn_dualMaximizer hdom hsmooth hconc x')
  have hsc1 : P.f x y ≤ P.f x y' + ⟪gradY P.f x y', y - y'⟫_ℝ - (μ / 2) * ‖y - y'‖ ^ 2 :=
    le_add_inner_gradY_sub_half_norm_sq hsmooth hconc x hy hy'
  have hsc2 : P.f x y' ≤ P.f x y + ⟪gradY P.f x y, y' - y⟫_ℝ - (μ / 2) * ‖y - y'‖ ^ 2 := by
    rw [← norm_sub_rev y' y]
    exact le_add_inner_gradY_sub_half_norm_sq hsmooth hconc x hy' hy
  have hnn : 0 ≤ (μ / 2) * ‖y - y'‖ ^ 2 := mul_nonneg (half_pos hμ).le (sq_nonneg _)
  have hstrong : μ * ‖y - y'‖ ^ 2 ≤ ⟪gradY P.f x y' - gradY P.f x' y', y - y'⟫_ℝ := by
    rw [inner_sub_left]
    linarith [hsc1, hsc2, hopt1, hopt2, hnn]
  have hlip_y : ‖gradY P.f x y' - gradY P.f x' y'‖ ≤ b * ‖x - x'‖ :=
    norm_gradY_sub_le_of_norm_crossSecondDeriv_le hc2 hb0 hb x x' hy'
  have hcs : ⟪gradY P.f x y' - gradY P.f x' y', y - y'⟫_ℝ ≤ b * ‖x - x'‖ * ‖y - y'‖ := by
    calc ⟪gradY P.f x y' - gradY P.f x' y', y - y'⟫_ℝ
        ≤ ‖gradY P.f x y' - gradY P.f x' y'‖ * ‖y - y'‖ := real_inner_le_norm _ _
      _ ≤ (b * ‖x - x'‖) * ‖y - y'‖ :=
          mul_le_mul_of_nonneg_right hlip_y (norm_nonneg _)
      _ = b * ‖x - x'‖ * ‖y - y'‖ := by ring
  have hquad : (μ * ‖y - y'‖) * ‖y - y'‖ ≤ (b * ‖x - x'‖) * ‖y - y'‖ := by
    calc (μ * ‖y - y'‖) * ‖y - y'‖ = μ * ‖y - y'‖ ^ 2 := by ring
      _ ≤ b * ‖x - x'‖ * ‖y - y'‖ := hstrong.trans hcs
  have hmul_le : μ * ‖y - y'‖ ≤ b * ‖x - x'‖ := by
    by_cases h0 : ‖y - y'‖ = 0
    · rw [h0, mul_zero]; positivity
    · exact le_of_mul_le_mul_right hquad (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  rw [div_mul_eq_mul_div, le_div_iff₀' hμ]
  exact hmul_le

/-- Under `InClassM L μ G P` and `‖crossSecondDeriv P.f x y‖ ≤ b` (`0 ≤ b`), the primal gradient
`∇ (primalFun P.f P.Y)` is `(L + b ^ 2 / μ)`-Lipschitz on `ℝ^{dx}`. -/
theorem lipschitz_gradient_primalFun_of_norm_crossSecondDeriv_le {dx dy : ℕ}
    {P : MinimaxProblem dx dy} {L μ G b : ℝ}
    (hM : InClassM L μ G P) (hb0 : 0 ≤ b)
    (hb : ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y, ‖crossSecondDeriv P.f x y‖ ≤ b)
    (x x' : EuclideanSpace ℝ (Fin dx)) :
    ‖∇ (primalFun P.f P.Y) x - ∇ (primalFun P.f P.Y) x'‖ ≤
      (L + b ^ 2 / μ) * ‖x - x'‖ := by
  obtain ⟨_, _, hdom, hsmooth, hconc, _, hc2, _, _⟩ := show InClassM L μ G P from hM
  rw [gradient_primalFun hdom hsmooth hconc x, gradient_primalFun hdom hsmooth hconc x']
  set y := dualMaximizer P.f P.Y x
  set y' := dualMaximizer P.f P.Y x'
  have hy : y ∈ P.Y := dualMaximizer_mem hdom hsmooth hconc x
  have hy' : y' ∈ P.Y := dualMaximizer_mem hdom hsmooth hconc x'
  have hdecomp : gradX P.f x y - gradX P.f x' y' =
      (gradX P.f x y - gradX P.f x' y) + (gradX P.f x' y - gradX P.f x' y') := by abel
  have h1 : ‖gradX P.f x y - gradX P.f x' y‖ ≤ L * ‖x - x'‖ :=
    norm_gradX_sub_le_of_isJointlySmoothOn hsmooth x x' hy
  have h2 : ‖gradX P.f x' y - gradX P.f x' y'‖ ≤ b * ‖y - y'‖ :=
    norm_gradX_sub_le_of_norm_crossSecondDeriv_le hdom.convex hc2 hb x' hy hy'
  have h3 : ‖y - y'‖ ≤ (b / μ) * ‖x - x'‖ :=
    lipschitz_dualMaximizer_of_norm_crossSecondDeriv_le hM hb0 hb x x'
  calc ‖gradX P.f x y - gradX P.f x' y'‖
      ≤ ‖gradX P.f x y - gradX P.f x' y‖ + ‖gradX P.f x' y - gradX P.f x' y'‖ := by
          rw [hdecomp]; exact norm_add_le _ _
    _ ≤ L * ‖x - x'‖ + b * ((b / μ) * ‖x - x'‖) :=
          add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left h3 hb0))
    _ = (L + b ^ 2 / μ) * ‖x - x'‖ := by ring

/-- **General gradient comparison at the same point**: for `P ∈ InClassM L μ G`, `0 ≤ b`, and
`‖crossSecondDeriv P.f x y‖ ≤ b`, at `η = 1 / (2 * L)` every `x : ℝ^{dx}` satisfies
`‖∇Φ(x)‖ ≤ (1 + (1 / (2 * L)) * (L + b ^ 2 / μ)) * ‖∇Φ_{1/(2L)}(x)‖`. -/
theorem norm_gradient_primalFun_le_mul_moreauEnvPhi {dx dy : ℕ}
    {P : MinimaxProblem dx dy} {L μ G b : ℝ}
    (hM : InClassM L μ G P) (hb0 : 0 ≤ b)
    (hb : ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y, ‖crossSecondDeriv P.f x y‖ ≤ b)
    (x : EuclideanSpace ℝ (Fin dx)) :
    ‖∇ (primalFun P.f P.Y) x‖ ≤
      (1 + (1 / (2 * L)) * (L + b ^ 2 / μ)) * ‖∇ (moreauEnvPhi P L) x‖ := by
  obtain ⟨hμ, hμL, hdom, hsmooth, hconc, _, _, _, _⟩ := show InClassM L μ G P from hM
  have hL : 0 < L := hμ.trans_le hμL
  set z := proxPhi P L x
  have hprox_grad : ∇ (primalFun P.f P.Y) z = ∇ (moreauEnvPhi P L) x :=
    gradient_primalFun_proxPhi hL hdom hsmooth hconc x
  have hdiff_grad : ∇ (moreauEnvPhi P L) x = (2 * L) • (x - z) :=
    gradient_moreauEnvPhi hL hdom hsmooth hconc x
  have hxz : ‖x - z‖ = (1 / (2 * L)) * ‖∇ (moreauEnvPhi P L) x‖ := by
    rw [hdiff_grad, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hdecomp : ∇ (primalFun P.f P.Y) x =
      ∇ (primalFun P.f P.Y) z + (∇ (primalFun P.f P.Y) x - ∇ (primalFun P.f P.Y) z) := by abel
  have hlip := lipschitz_gradient_primalFun_of_norm_crossSecondDeriv_le hM hb0 hb x z
  calc ‖∇ (primalFun P.f P.Y) x‖
      ≤ ‖∇ (primalFun P.f P.Y) z‖ + ‖∇ (primalFun P.f P.Y) x - ∇ (primalFun P.f P.Y) z‖ := by
          conv_lhs => rw [hdecomp]
          exact norm_add_le _ _
    _ = ‖∇ (moreauEnvPhi P L) x‖ + ‖∇ (primalFun P.f P.Y) x - ∇ (primalFun P.f P.Y) z‖ := by
          rw [hprox_grad]
    _ ≤ ‖∇ (moreauEnvPhi P L) x‖ + (L + b ^ 2 / μ) * ‖x - z‖ :=
          add_le_add le_rfl hlip
    _ = (1 + (1 / (2 * L)) * (L + b ^ 2 / μ)) * ‖∇ (moreauEnvPhi P L) x‖ := by
          rw [hxz]; ring

/-- **Controlled cross-derivative gradient comparison**: when `b ≤ √(μ L)`, every `x : ℝ^{dx}`
satisfies
`‖∇Φ(x)‖ ≤ 2 * ‖∇Φ_{1/(2L)}(x)‖`. -/
theorem norm_gradient_primalFun_le_two_mul_moreauEnvPhi {dx dy : ℕ}
    {P : MinimaxProblem dx dy} {L μ G b : ℝ}
    (hM : InClassM L μ G P) (hb0 : 0 ≤ b) (hb_le : b ≤ Real.sqrt (μ * L))
    (hb : ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y, ‖crossSecondDeriv P.f x y‖ ≤ b)
    (x : EuclideanSpace ℝ (Fin dx)) :
    ‖∇ (primalFun P.f P.Y) x‖ ≤ 2 * ‖∇ (moreauEnvPhi P L) x‖ := by
  obtain ⟨hμ, hμL, _, _, _, _, _, _, _⟩ := show InClassM L μ G P from hM
  have hL : 0 < L := hμ.trans_le hμL
  have hbsq : b ^ 2 ≤ μ * L := by
    calc b ^ 2 ≤ Real.sqrt (μ * L) ^ 2 := pow_le_pow_left₀ hb0 hb_le 2
      _ = μ * L := Real.sq_sqrt (by positivity)
  have hdiv : b ^ 2 / μ ≤ L := (div_le_iff₀' hμ).mpr hbsq
  have hfac : 1 + (1 / (2 * L)) * (L + b ^ 2 / μ) ≤ 2 := by
    have h1 : 1 / (2 * L) * (L + b ^ 2 / μ) ≤ 1 / (2 * L) * (L + L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 1 / (2 * L) * (L + L) = 1 := by field_simp; norm_num
    linarith
  exact (norm_gradient_primalFun_le_mul_moreauEnvPhi hM hb0 hb x).trans
    (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))

/-- On `InClassC L μ G`, `‖∇Φ(x)‖ ≤ 2 * ‖∇Φ_{1/(2L)}(x)‖` holds for every `x : ℝ^{dx}`. -/
theorem norm_gradient_primalFun_le_two_mul_moreauEnvPhi_of_inClassC {dx dy : ℕ}
    {P : MinimaxProblem dx dy} {L μ G : ℝ}
    (hC : InClassC L μ G P) (x : EuclideanSpace ℝ (Fin dx)) :
    ‖∇ (primalFun P.f P.Y) x‖ ≤ 2 * ‖∇ (moreauEnvPhi P L) x‖ :=
  norm_gradient_primalFun_le_two_mul_moreauEnvPhi hC.inClassM
    (Real.sqrt_nonneg _) le_rfl hC.2 x

end GradientComparison

/-! ### 3. Tight Stochastic Complexity of SAPD+ and Controlled-Cross-Derivative Tightness -/

section Tightness

/-- Explicit lower-bound prefactor `c_tight_lower = c_lower / (16 * 1.14)`. -/
def c_tight_lower : ℝ := c_lower / (16 * 1.14)

/-- Definitional unfolding of `c_tight_lower`. -/
theorem c_tight_lower_def : c_tight_lower = c_lower / (16 * 1.14) := rfl

/-- Positivity of `c_tight_lower`. -/
theorem c_tight_lower_pos : 0 < c_tight_lower := by
  rw [c_tight_lower_def]; have := c_lower_pos; positivity

/-- Explicit upper-bound prefactor `c_tight_upper = 2 * sapdComplexityConst`. -/
def c_tight_upper : ℝ := 2 * sapdComplexityConst

/-- Definitional unfolding of `c_tight_upper`. -/
theorem c_tight_upper_def : c_tight_upper = 2 * sapdComplexityConst := rfl

/-- Explicit upper-bound prefactor `c_grad_tight_upper = 32 * sapdComplexityConst`. -/
def c_grad_tight_upper : ℝ := 32 * sapdComplexityConst

/-- Definitional unfolding of `c_grad_tight_upper`. -/
theorem c_grad_tight_upper_def : c_grad_tight_upper = 32 * sapdComplexityConst := rfl

private lemma expectedGradNorm_le_two_mul_expectedEnvGradNorm_of_inClassC {dx dy N : ℕ}
    {P : MinimaxProblem dx dy} {L μ G σ : ℝ} (hC : InClassC L μ G P)
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) :
    expectedGradNorm O A ≤ ENNReal.ofReal 2 * expectedEnvGradNorm L O A := by
  rw [expectedGradNorm_def, expectedEnvGradNorm_def, ← lintegral_const_mul']
  · refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal
      (norm_gradient_primalFun_le_two_mul_moreauEnvPhi_of_inClassC hC (trajOutput O A ω))
  · exact ENNReal.ofReal_ne_top

private lemma tight_regime_lower_params {L μ G ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hG : 0 < G) (hε : 0 < ε)
    (hκ : C_const ≤ L / μ) (hreg : ε ^ 2 ≤ L * G / (440 * C_const)) :
    0 < G / 1.14 ∧ 0 < 2 * ε ∧ (2 * ε) ^ 2 ≤ L * (G / 1.14) / (96 * C_const) ∧
      InClassC L μ G (hardProblem L μ (G / 1.14) (2 * ε)) := by
  have hΔ' : 0 < G / 1.14 := by positivity
  have hε' : 0 < 2 * ε := by positivity
  have hC_pos : 0 < C_const := C_const_pos
  have hreg' : (2 * ε) ^ 2 ≤ L * (G / 1.14) / (96 * C_const) := by
    have h4 : (2 * ε) ^ 2 ≤ L * G / (110 * C_const) := by
      have : 4 * (L * G / (440 * C_const)) = L * G / (110 * C_const) := by field_simp; ring
      nlinarith
    have hdiv : L * G / (110 * C_const) ≤ L * (G / 1.14) / (96 * C_const) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hLG : 0 < L * G * C_const := by positivity
      have h1 : L * G * (96 * C_const) = 96 * (L * G * C_const) := by ring
      have h2 : L * (G / 1.14) * (110 * C_const) = (110 / 1.14) * (L * G * C_const) := by ring
      linarith
    exact h4.trans hdiv
  have hinst : InClassC L μ G (hardProblem L μ (G / 1.14) (2 * ε)) := by
    have hraw := hardProblem_inClassC hL hμ hΔ' hε' hκ hreg'
    have hG_eq : 1.14 * (G / 1.14) = G := by ring
    rwa [hG_eq] at hraw
  exact ⟨hΔ', hε', hreg', hinst⟩

/-- **Moreau-envelope lower bound on the hard instance**: under
`\eqref{eq:tight-regime}`, on `P = hardProblem L μ (G / 1.14) (2 * ε) ∈ InClassC L μ G` and
`O = hardOracle L μ (G / 1.14) (2 * ε) σ`, every zero-respecting algorithm with
`N ≤ ⌊c_tight_lower * ((L / μ) * L * G * σ ^ 2 / ε ^ 4)⌋` calls satisfies
`𝔼[‖∇Φ_{1/(2L)}(x̂^N)‖] > ε`. -/
theorem env_grad_lower_bound {L μ G ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hG : 0 < G) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hκ : C_const ≤ L / μ) (hreg : ε ^ 2 ≤ L * G / (440 * C_const)) {N : ℕ}
    (hN : N ≤ Nat.floor (c_tight_lower * ((L / μ) * L * G * σ ^ 2 / ε ^ 4)))
    (A : ZeroRespectingAlg (T_inst L (G / 1.14) (2 * ε))
      (2 * (T_inst L (G / 1.14) (2 * ε) - 1)) N
      (hardProblem L μ (G / 1.14) (2 * ε)).Y) :
    ENNReal.ofReal ε <
      expectedEnvGradNorm L (hardOracle L μ (G / 1.14) (2 * ε) σ) A := by
  obtain ⟨hΔ', hε', hreg', hinst⟩ := tight_regime_lower_params hL hμ hG hε hκ hreg
  have hN' : N ≤ Nat.floor (c_lower *
      (L * (G / 1.14) / (2 * ε) ^ 2 +
        (L / μ) * L * (G / 1.14) * σ ^ 2 / (2 * ε) ^ 4)) := by
    refine hN.trans (Nat.floor_mono ?_)
    have heq : c_tight_lower * ((L / μ) * L * G * σ ^ 2 / ε ^ 4) =
        c_lower * ((L / μ) * L * (G / 1.14) * σ ^ 2 / (2 * ε) ^ 4) := by
      rw [c_tight_lower_def]; field_simp; ring
    have hnonneg : 0 ≤ c_lower * (L * (G / 1.14) / (2 * ε) ^ 2) := by
      have := c_lower_pos; positivity
    linarith [show c_lower * (L * (G / 1.14) / (2 * ε) ^ 2 +
        (L / μ) * L * (G / 1.14) * σ ^ 2 / (2 * ε) ^ 4) =
      c_lower * (L * (G / 1.14) / (2 * ε) ^ 2) +
        c_lower * ((L / μ) * L * (G / 1.14) * σ ^ 2 / (2 * ε) ^ 4) by ring]
  have hgrad := primal_grad_lower_bound hL hμ hΔ' hε' hσ hκ hreg' hN' A
  have hcomp := expectedGradNorm_le_two_mul_expectedEnvGradNorm_of_inClassC
    hinst (hardOracle L μ (G / 1.14) (2 * ε) σ) A
  have h2eps : ENNReal.ofReal (2 * ε) = ENNReal.ofReal 2 * ENNReal.ofReal ε :=
    ENNReal.ofReal_mul (by norm_num)
  rw [h2eps] at hgrad
  by_contra hle; push Not at hle
  have hmul : ENNReal.ofReal 2 * expectedEnvGradNorm L (hardOracle L μ (G / 1.14) (2 * ε) σ) A ≤
      ENNReal.ofReal 2 * ENNReal.ofReal ε :=
    mul_le_mul_of_nonneg_left hle zero_le
  exact not_lt.mpr (hcomp.trans hmul) hgrad

/-- Worst-case Moreau-envelope complexity lower bound over `InClassC L μ G` and `InClassM L μ G`. -/
theorem worstCaseEnvComplexity_inClassM_lower_bound {L μ G ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hG : 0 < G) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hκ : C_const ≤ L / μ) (hreg : ε ^ 2 ≤ L * G / (440 * C_const)) :
    (Nat.floor (c_tight_lower * ((L / μ) * L * G * σ ^ 2 / ε ^ 4)) : ℕ∞) <
      worstCaseEnvComplexity (InClassM L μ G) L σ ε := by
  obtain ⟨_, _, _, hinst⟩ := tight_regime_lower_params hL hμ hG hε hκ hreg
  exact lt_worstCaseEnvComplexity_of_hard_instance hinst.inClassM
    (hardOracle L μ (G / 1.14) (2 * ε) σ)
    fun _ hN A ↦ env_grad_lower_bound hL hμ hG hε hσ hκ hreg hN A

/-- **Tight stochastic complexity of SAPD+**: under `C ≤ L / μ`, `ε ^ 2 ≤ L * G / (440 * C)`,
and `ε ≤ σ`,
`𝔑_env(ℳ(L, μ, G), σ, ε) = Θ(κ L G σ² / ε⁴)` with explicit numerical constants `c_tight_lower`
and `c_tight_upper`. -/
theorem sapd_tight_complexity {L μ G ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hG : 0 < G) (hε : 0 < ε)
    (hκ : C_const ≤ L / μ) (hreg : ε ^ 2 ≤ L * G / (440 * C_const)) (hσ_ge : ε ≤ σ) :
    (Nat.floor (c_tight_lower * ((L / μ) * L * G * σ ^ 2 / ε ^ 4)) : ℕ∞) <
        worstCaseEnvComplexity (InClassM L μ G) L σ ε ∧
      worstCaseEnvComplexity (InClassM L μ G) L σ ε ≤
        (Nat.ceil (c_tight_upper * ((L / μ) * L * G * σ ^ 2 / ε ^ 4)) : ℕ∞) := by
  have hσ : 0 ≤ σ := hε.le.trans hσ_ge
  have hC_ge1 : (1 : ℝ) ≤ C_const := by change (1 : ℝ) ≤ 370; norm_num
  have hμL : μ ≤ L := by have := (le_div_iff₀ hμ).mp hκ; nlinarith
  refine ⟨worstCaseEnvComplexity_inClassM_lower_bound hL hμ hG hε hσ hκ hreg, ?_⟩
  have hup := worstCaseEnvComplexity_inClassM_le (L := L) (μ := μ) hG.le hσ hε
  have hbud := sapdPlusCallBudget_le (G := G) (σ := σ) (ε := ε) hμ hμL hG.le hε
  have hratio_ge1 : 1 ≤ σ ^ 2 / ε ^ 2 :=
    (one_le_div (sq_pos_of_pos hε)).mpr (pow_le_pow_left₀ hε.le hσ_ge 2)
  have hmax : max 1 (σ ^ 2 / ε ^ 2) = σ ^ 2 / ε ^ 2 := max_eq_right hratio_ge1
  have hLG_ge1 : 1 ≤ L * G / ε ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hε)]
    have hreg_mul : ε ^ 2 * (440 * C_const) ≤ L * G :=
      (le_div_iff₀ (by positivity)).mp hreg
    nlinarith [sq_pos_of_pos hε]
  have hbud_le : (sapdPlusCallBudget L μ G σ ε : ℝ) ≤
      c_tight_upper * ((L / μ) * L * G * σ ^ 2 / ε ^ 4) := by
    rw [hmax] at hbud
    have h1 : sapdComplexityConst * (L / μ) * (σ ^ 2 / ε ^ 2) * (1 + L * G / ε ^ 2) ≤
        sapdComplexityConst * (L / μ) * (σ ^ 2 / ε ^ 2) * (2 * (L * G / ε ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by have := sapdComplexityConst_pos; positivity)
    have h2 : sapdComplexityConst * (L / μ) * (σ ^ 2 / ε ^ 2) * (2 * (L * G / ε ^ 2)) =
        c_tight_upper * ((L / μ) * L * G * σ ^ 2 / ε ^ 4) := by
      rw [c_tight_upper_def]; field_simp
    linarith
  have hceil_le : sapdPlusCallBudget L μ G σ ε ≤
      Nat.ceil (c_tight_upper * ((L / μ) * L * G * σ ^ 2 / ε ^ 4)) := by
    calc sapdPlusCallBudget L μ G σ ε
        = Nat.ceil (sapdPlusCallBudget L μ G σ ε : ℝ) := (Nat.ceil_natCast _).symm
      _ ≤ Nat.ceil (c_tight_upper * ((L / μ) * L * G * σ ^ 2 / ε ^ 4)) :=
          Nat.ceil_mono hbud_le
  exact hup.trans (ENat.natCast_le_natCast.mpr hceil_le)

/-- **Primal-gradient tightness under controlled cross derivatives**: over `𝒞(L, μ, G)` under
`\eqref{eq:tight-regime}`, the worst-case
primal-gradient complexity of zero-respecting algorithms satisfies
`Θ(κ L G σ² / ε⁴)`, attained by SAPD+ run to Moreau-envelope accuracy `ε / 2`. -/
theorem gradient_tight_inClassC {L μ G ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hG : 0 < G) (hε : 0 < ε)
    (hκ : C_const ≤ L / μ) (hreg : ε ^ 2 ≤ L * G / (440 * C_const)) (hσ_ge : ε ≤ σ) :
    (Nat.floor (c_tight_lower * ((L / μ) * L * G * σ ^ 2 / ε ^ 4)) : ℕ∞) <
        worstCaseGradComplexity (InClassC L μ G) σ ε ∧
      worstCaseGradComplexity (InClassC L μ G) σ ε ≤
        (Nat.ceil (c_grad_tight_upper * ((L / μ) * L * G * σ ^ 2 / ε ^ 4)) : ℕ∞) := by
  have hσ : 0 ≤ σ := hε.le.trans hσ_ge
  have hC_ge1 : (1 : ℝ) ≤ C_const := by change (1 : ℝ) ≤ 370; norm_num
  have hμL : μ ≤ L := by have := (le_div_iff₀ hμ).mp hκ; nlinarith
  obtain ⟨hΔ', hε', hreg', hinst⟩ := tight_regime_lower_params hL hμ hG hε hκ hreg
  refine ⟨?_, ?_⟩
  · refine lt_worstCaseGradComplexity_of_hard_instance hinst
      (hardOracle L μ (G / 1.14) (2 * ε) σ) fun N hN A ↦ ?_
    have hN' : N ≤ Nat.floor (c_lower *
        (L * (G / 1.14) / (2 * ε) ^ 2 +
          (L / μ) * L * (G / 1.14) * σ ^ 2 / (2 * ε) ^ 4)) := by
      refine hN.trans (Nat.floor_mono ?_)
      have heq : c_tight_lower * ((L / μ) * L * G * σ ^ 2 / ε ^ 4) =
          c_lower * ((L / μ) * L * (G / 1.14) * σ ^ 2 / (2 * ε) ^ 4) := by
        rw [c_tight_lower_def]; field_simp; ring
      have hnonneg : 0 ≤ c_lower * (L * (G / 1.14) / (2 * ε) ^ 2) := by
        have := c_lower_pos; positivity
      linarith [show c_lower * (L * (G / 1.14) / (2 * ε) ^ 2 +
          (L / μ) * L * (G / 1.14) * σ ^ 2 / (2 * ε) ^ 4) =
        c_lower * (L * (G / 1.14) / (2 * ε) ^ 2) +
          c_lower * ((L / μ) * L * (G / 1.14) * σ ^ 2 / (2 * ε) ^ 4) by ring]
    have hgrad := primal_grad_lower_bound hL hμ hΔ' hε' hσ hκ hreg' hN' A
    exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)) hgrad
  · set N_half := sapdPlusCallBudget L μ G σ (ε / 2)
    have hach : IsAchievableGradBudget (InClassC L μ G) σ ε N_half := by
      intro dx dy Y ⟨f₀, hf₀⟩
      have hbox : IsBoundedBox Y := hf₀.1.2.2.2.2.2.1
      refine ⟨sapdPlusAlg N_half hbox L μ G σ (ε / 2), fun f hf O ↦ ?_⟩
      have henv := sapdPlusAlg_expectedEnvGradNorm_le hf.inClassM hG.le hσ (half_pos hε) O
      have hcomp := expectedGradNorm_le_two_mul_expectedEnvGradNorm_of_inClassC hf O
        (sapdPlusAlg N_half hbox L μ G σ (ε / 2))
      have h2half : ENNReal.ofReal 2 * ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
      exact hcomp.trans ((mul_le_mul_of_nonneg_left henv zero_le).trans_eq h2half)
    have hup := worstCaseGradComplexity_le_of_achievable hach
    have hbud := sapdPlusCallBudget_le (G := G) (σ := σ) (ε := ε / 2) hμ hμL hG.le (half_pos hε)
    have hratio_ge1 : 1 ≤ σ ^ 2 / (ε / 2) ^ 2 := by
      rw [one_le_div (sq_pos_of_pos (half_pos hε))]
      nlinarith
    have hmax : max 1 (σ ^ 2 / (ε / 2) ^ 2) = σ ^ 2 / (ε / 2) ^ 2 := max_eq_right hratio_ge1
    have hLG_ge1 : 1 ≤ L * G / (ε / 2) ^ 2 := by
      rw [one_le_div (sq_pos_of_pos (half_pos hε))]
      have hreg_mul : ε ^ 2 * (440 * C_const) ≤ L * G :=
        (le_div_iff₀ (by positivity)).mp hreg
      nlinarith [sq_pos_of_pos hε]
    have hbud_le : (N_half : ℝ) ≤ c_grad_tight_upper * ((L / μ) * L * G * σ ^ 2 / ε ^ 4) := by
      dsimp only [N_half]; rw [hmax] at hbud
      have h1 : sapdComplexityConst * (L / μ) * (σ ^ 2 / (ε / 2) ^ 2) *
          (1 + L * G / (ε / 2) ^ 2) ≤
          sapdComplexityConst * (L / μ) * (σ ^ 2 / (ε / 2) ^ 2) *
            (2 * (L * G / (ε / 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by have := sapdComplexityConst_pos; positivity)
      have h2 : sapdComplexityConst * (L / μ) * (σ ^ 2 / (ε / 2) ^ 2) *
          (2 * (L * G / (ε / 2) ^ 2)) =
          c_grad_tight_upper * ((L / μ) * L * G * σ ^ 2 / ε ^ 4) := by
        rw [c_grad_tight_upper_def]; field_simp; ring
      linarith
    have hceil_le : N_half ≤ Nat.ceil (c_grad_tight_upper * ((L / μ) * L * G * σ ^ 2 / ε ^ 4)) := by
      calc N_half = Nat.ceil (N_half : ℝ) := (Nat.ceil_natCast _).symm
        _ ≤ Nat.ceil (c_grad_tight_upper * ((L / μ) * L * G * σ ^ 2 / ε ^ 4)) :=
            Nat.ceil_mono hbud_le
    exact hup.trans (ENat.natCast_le_natCast.mpr hceil_le)

/-- **Primal-gap vs. primal-dual gap separation**: for any
`0 < μ ≤ L` and `0 < b`, there exists a problem `P ∈ InClassF L μ 0` with a bounded dual box
(`f(x, y) = (L / 2) ‖x‖² + b y₀ - (μ / 2) ‖y‖²` on `Y = [-b / μ, b / μ]`) whose initial primal gap
is `0` (`HasPrimalGapBound P.f P.Y 0`), yet whose initial primal-dual gap is
`pdGap P.f P.Y = b ^ 2 / (2 * μ)`. Thus `Δ` cannot substitute for `G` in the SAPD+ complexity
guarantee. -/
theorem primalGap_zero_pdGap_eq_separation {L μ b : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hb : 0 < b) :
    ∃ P : MinimaxProblem 1 1,
      IsBoundedBox P.Y ∧
      InClassF L μ 0 P ∧
      pdGap P.f P.Y = b ^ 2 / (2 * μ) :=
  exists_inClassF_zero_gap_pdGap_eq hμ hμL hb

end Tightness

end Papers.arxiv_2609_30877

end
