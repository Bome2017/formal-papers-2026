module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04688.StateSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Time Equicontinuity, Spatial Differentiability $\partial_s X = a$, and Arc-Length Formula

$1/2$-Hölder time equicontinuity of $(X, a)$ (Theorem `prop:H3`(ii) Step 3), the Carathéodory
proof of $\partial_s X(t, s) = a(t, s)$ on $[0, 1]$ (Proposition `prop:interface_ode`), the
Carathéodory arc-length identity (`eq:length`), and sharp spatial Lipschitz bounds on $X$ and $a$
including the exact `eq:Map` constant $M_a'$.

## Main declarations

* `Papers.arxiv_2605_04688.norm_statePos_sub_time_le`,
  `Papers.arxiv_2605_04688.norm_stateTan_sub_time_le`: $1/2$-Hölder time equicontinuity.
* `Papers.arxiv_2605_04688.hasDerivWithinAt_statePos_space`,
  `Papers.arxiv_2605_04688.hasDerivAt_statePos_space`,
  `Papers.arxiv_2605_04688.statePos_eVariationOn_eq`: Carathéodory Proposition
  `prop:interface_ode` and arc-length identity (`eq:length`).
* `Papers.arxiv_2605_04688.norm_statePos_sub_space_le`,
  `Papers.arxiv_2605_04688.tangentDerivBound`,
  `Papers.arxiv_2605_04688.norm_stateTan_sub_space_le`: sharp spatial Lipschitz bounds for
  $X$ and $a$ (exact `eq:Map` constant $M_a'$ without requiring convexity of $\Omega$).
* `Papers.arxiv_2605_04688.continuousOn_statePos`,
  `Papers.arxiv_2605_04688.continuousOn_stateTan`: joint continuity on $[0, T] \times [0, 1]$.

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 2:
    `hasDerivWithinAt_statePos_space`, `statePos_eVariationOn_eq`.
  - Section 3.1 (Theorem 3.3 (`prop:H3`)(i) Step 3, Theorem 3.3 (`prop:H3`)(ii) Step 3):
    `norm_statePos_sub_time_le`, `norm_stateTan_sub_time_le`,
    `norm_statePos_sub_space_le`, `norm_stateTan_sub_space_le`, `continuousOn_statePos`,
    `continuousOn_stateTan`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

section TimeAndSpaceRegularity

private lemma tangentBoundU_nonneg {Ω : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsW2InfCurve Ω γ₀) (u : ControlSpace N T) :
    0 ≤ tangentBoundU Ω h γ₀ u := by
  rw [tangentBoundU_def]
  exact mul_nonneg hγ.exists_deriv_lipschitz.2.2.1 (Real.exp_nonneg _)

/-- Time $1/2$-Hölder bound on position (Theorem `prop:H3`(ii), Step 3):
$|X(t, s) - X(t', s)| \le \sqrt{N}\,B^{(1)}\,\|u\|_{L^2}\,\sqrt{|t - t'|}$. -/
theorem norm_statePos_sub_time_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t t' s : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    ‖statePos hΩ hb hT u γ₀ t s - statePos hΩ hb hT u γ₀ t' s‖ ≤
      Real.sqrt N * basisConst Ω h 1 * ‖u‖ * Real.sqrt |t - t'| := by
  have hle : ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      ‖statePos hΩ hb hT u γ₀ b s - statePos hΩ hb hT u γ₀ a s‖ ≤
        Real.sqrt N * basisConst Ω h 1 * ‖u‖ * Real.sqrt (b - a) := by
    intro a b ha hb_mem hab
    have hf := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.2
    have hint_all : IntegrableOn
        (fun τ ↦ ∑ k : Fin N, u τ k • streamVelocity (h k) (statePos hΩ hb hT u γ₀ τ s))
        (Icc 0 T) := by
      refine (hf.integrableOn_comp (continuousOn_statePos_time hΩ hb hT u γ₀ s)).congr_fun ?_
        measurableSet_Icc
      intro τ hτ
      exact extVelocityField_eq_on_closure hΩ hb u τ (statePos_mem_closure hΩ hb hT u hγ hτ hs)
    have hdiff : statePos hΩ hb hT u γ₀ b s - statePos hΩ hb hT u γ₀ a s =
        ∫ τ in a..b, ∑ k : Fin N, u τ k • streamVelocity (h k) (statePos hΩ hb hT u γ₀ τ s) := by
      rw [statePos_eq_add_intervalIntegral hΩ hb hT u hγ hb_mem hs,
        statePos_eq_add_intervalIntegral hΩ hb hT u hγ ha hs, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hb_mem.1).mpr
            (hint_all.mono_set (Icc_subset_Icc_right hb_mem.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
            (hint_all.mono_set (Icc_subset_Icc_right ha.2)))]
    rw [hdiff]
    have hbd_int :
        IntervalIntegrable (fun τ ↦ Real.sqrt N * basisConst Ω h 1 * ‖u τ‖) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (((integrableOn_norm_control u).mono_set (Icc_subset_Icc ha.1 hb_mem.2)).const_mul _)
    have hpt : ∀ τ ∈ Ioc a b,
        ‖∑ k : Fin N, u τ k • streamVelocity (h k) (statePos hΩ hb hT u γ₀ τ s)‖ ≤
          Real.sqrt N * basisConst Ω h 1 * ‖u τ‖ := by
      intro τ hτ
      have hτT : τ ∈ Icc 0 T := ⟨ha.1.trans hτ.1.le, hτ.2.trans hb_mem.2⟩
      have hx_cl := statePos_mem_closure hΩ hb hT u hγ hτT hs
      have hb' := isStreamBasis_def Ω W h ▸ hb
      have hvel_eq : ∑ k : Fin N, u τ k • streamVelocity (h k) (statePos hΩ hb hT u γ₀ τ s) =
          symplecticJ (gradient (fun y ↦ ∑ k : Fin N, u τ k * h k y)
            (statePos hΩ hb hT u γ₀ τ s)) := by
        have hfd : HasFDerivAt (fun y ↦ ∑ k : Fin N, u τ k * h k y)
            (InnerProductSpace.toDual ℝ _
              (∑ k : Fin N, u τ k • gradient (h k) (statePos hΩ hb hT u γ₀ τ s)))
            (statePos hΩ hb hT u γ₀ τ s) := by
          rw [map_sum]
          refine HasFDerivAt.fun_sum fun k _ ↦ ?_
          rw [map_smul]
          exact (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hx_cl))).differentiableAt
            (by simp)).hasGradientAt.hasFDerivAt.const_mul (u τ k)
        have hgrad : gradient (fun y ↦ ∑ k : Fin N, u τ k * h k y)
            (statePos hΩ hb hT u γ₀ τ s) =
            ∑ k : Fin N, u τ k • gradient (h k) (statePos hΩ hb hT u γ₀ τ s) := by
          simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient
        rw [hgrad, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [streamVelocity_def, map_smul]
      rw [hvel_eq, norm_symplecticJ]
      exact norm_gradient_streamFun_le hΩ hb (u τ) hx_cl
    calc ‖∫ τ in a..b, ∑ k : Fin N, u τ k • streamVelocity (h k) (statePos hΩ hb hT u γ₀ τ s)‖
      _ ≤ ∫ τ in a..b, Real.sqrt N * basisConst Ω h 1 * ‖u τ‖ :=
          intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hpt) hbd_int
      _ = Real.sqrt N * basisConst Ω h 1 * ∫ τ in a..b, ‖u τ‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ Real.sqrt N * basisConst Ω h 1 * (Real.sqrt (b - a) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_control_le_sub ha.1 hab hb_mem.2 u)
            (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 1))
      _ = Real.sqrt N * basisConst Ω h 1 * ‖u‖ * Real.sqrt (b - a) := by ring
  rcases le_total t' t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hle t' t ht' ht h
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hle t t' ht ht' h

/-- Time $1/2$-Hölder bound on tangent (Theorem `prop:H3`(ii), Step 3):
$|a(t, s) - a(t', s)| \le \sqrt{N}\,B^{(2)}\,M_a(u)\,\|u\|_{L^2}\,\sqrt{|t - t'|}$. -/
theorem norm_stateTan_sub_time_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t t' s : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    ‖stateTan hΩ hb hT u γ₀ t s - stateTan hΩ hb hT u γ₀ t' s‖ ≤
      Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u * ‖u‖ * Real.sqrt |t - t'| := by
  have hle : ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      ‖stateTan hΩ hb hT u γ₀ b s - stateTan hΩ hb hT u γ₀ a s‖ ≤
        Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u * ‖u‖ * Real.sqrt (b - a) := by
    intro a b ha hb_mem hab
    have hf := isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u γ₀ s
    have hint_all : IntegrableOn
        (fun τ ↦ velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s))
        (Icc 0 T) := by
      refine (hf.integrableOn_comp (continuousOn_stateTan_time hΩ hb hT u γ₀ s)).congr_fun ?_
        measurableSet_Icc
      intro τ hτ
      dsimp only
      rw [add_zero, velJacobian_extBasis_eq_on_closure hΩ hb (u τ)
        (statePos_mem_closure hΩ hb hT u hγ hτ hs)]
    have hdiff : stateTan hΩ hb hT u γ₀ b s - stateTan hΩ hb hT u γ₀ a s =
        ∫ τ in a..b,
          velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s) := by
      rw [stateTan_eq_add_intervalIntegral hΩ hb hT u hγ hb_mem hs,
        stateTan_eq_add_intervalIntegral hΩ hb hT u hγ ha hs, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hb_mem.1).mpr
            (hint_all.mono_set (Icc_subset_Icc_right hb_mem.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
            (hint_all.mono_set (Icc_subset_Icc_right ha.2)))]
    rw [hdiff]
    let C := Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u
    have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
      (tangentBoundU_nonneg hγ u)
    have hbd_int : IntervalIntegrable (fun τ ↦ C * ‖u τ‖) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (((integrableOn_norm_control u).mono_set (Icc_subset_Icc ha.1 hb_mem.2)).const_mul C)
    have hpt : ∀ τ ∈ Ioc a b,
        ‖velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s)‖ ≤
          C * ‖u τ‖ := by
      intro τ hτ
      have hτT : τ ∈ Icc 0 T := ⟨ha.1.trans hτ.1.le, hτ.2.trans hb_mem.2⟩
      calc ‖velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s)‖
        _ ≤ ‖velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)‖ * ‖stateTan hΩ hb hT u γ₀ τ s‖ :=
            (velJacobian h (u τ) _).le_opNorm _
        _ ≤ (Real.sqrt N * basisConst Ω h 2 * ‖u τ‖) * tangentBoundU Ω h γ₀ u :=
            mul_le_mul (norm_velJacobian_le hΩ hb (u τ) (statePos_mem_closure hΩ hb hT u hγ hτT hs))
              (norm_stateTan_le hΩ hb hT u hγ hτT hs) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
                (norm_nonneg _))
        _ = C * ‖u τ‖ := by dsimp only [C]; ring
    calc ‖∫ τ in a..b,
            velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s)‖
      _ ≤ ∫ τ in a..b, C * ‖u τ‖ :=
          intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hpt) hbd_int
      _ = C * ∫ τ in a..b, ‖u τ‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ C * (Real.sqrt (b - a) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_control_le_sub ha.1 hab hb_mem.2 u) hC_nn
      _ = C * ‖u‖ * Real.sqrt (b - a) := by ring
  rcases le_total t' t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hle t' t ht' ht h
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hle t t' ht ht' h

/-- **Carathéodory Proposition `prop:interface_ode`** ($\partial_s X(t, s) = a(t, s)$): for every
$u \in L^2(0, T; \mathbb{R}^N)$, $t \in [0, T]$, and $s \in [0, 1]$, the interface curve
$\sigma \mapsto X(t, \sigma)$ has derivative $a(t, s)$ within $[0, 1]$. -/
theorem hasDerivWithinAt_statePos_space {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    HasDerivWithinAt (fun σ ↦ statePos hΩ hb hT u γ₀ t σ) (stateTan hΩ hb hT u γ₀ t s)
      (Icc 0 1) s := by
  have hγ_lip := hγ.exists_deriv_lipschitz
  have hf_v := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.2
  let Cv := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose
  have hCv_nn : 0 ≤ Cv := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.1
  obtain ⟨C₂, hC₂_nn, hC₂_le⟩ := exists_extVelocityField_taylor_bound hΩ hb
  let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := statePos hΩ hb hT u γ₀
  let a : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := stateTan hΩ hb hT u γ₀
  have hX_cont : ∀ σ : ℝ, ContinuousOn (fun r ↦ X r σ) (Icc 0 T) := fun σ ↦
    continuousOn_statePos_time hΩ hb hT u γ₀ σ
  have ha_cont : ∀ σ : ℝ, ContinuousOn (fun r ↦ a r σ) (Icc 0 T) := fun σ ↦
    continuousOn_stateTan_time hΩ hb hT u γ₀ σ
  have hX_zero : ∀ σ : ℝ, X 0 σ = γ₀ σ := fun σ ↦ statePos_zero hΩ hb hT u γ₀ σ
  have hX_int : ∀ σ : ℝ, ∀ r ∈ Icc 0 T,
      X r σ = γ₀ σ + ∫ τ in (0 : ℝ)..r, extVelocityField hΩ hb u τ (X τ σ) := fun σ r hr ↦ by
    dsimp only [X]; simp only [statePos_def]
    exact hamiltonianFlow_eq_add_intervalIntegral_ext hΩ hb hT u (γ₀ σ) hr
  have hγ_pos_lip : ∀ σ₁ ∈ Icc (0 : ℝ) 1, ∀ σ₂ ∈ Icc (0 : ℝ) 1,
      ‖γ₀ σ₁ - γ₀ σ₂‖ ≤ curveDerivNorm γ₀ * |σ₁ - σ₂| := by
    intro σ₁ hσ₁ σ₂ hσ₂
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun σ hσ ↦ hγ_lip.2.1 σ hσ) (fun σ hσ ↦ hγ_lip.2.2.2.1 σ hσ) (convex_Icc 0 1) hσ₂ hσ₁
    simpa only [Real.norm_eq_abs] using hmvt
  let Kx : ℝ := curveDerivNorm γ₀ * Real.exp (Cv * ∫ τ in (0 : ℝ)..T, ‖u τ‖)
  have hX_lip : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc 0 T, ‖X τ σ - X τ s‖ ≤ Kx * |σ - s| := by
    intro σ hσ τ hτ
    have hbd := ODE.norm_sub_le_of_eq_add_intervalIntegral hf_v (hX_cont σ) (hX_cont s)
      (hf_v.integrableOn_comp (hX_cont s))
      (fun r hr ↦ by rw [hX_zero σ]; exact hX_int σ r hr)
      (fun r hr ↦ by rw [hX_zero s]; exact hX_int s r hr)
      τ hτ
    simp only [hX_zero σ, hX_zero s, sub_self, norm_zero,
      intervalIntegral.integral_zero, add_zero] at hbd
    have hint_le : ∫ r in (0 : ℝ)..τ, Cv * ‖u r‖ ≤ Cv * ∫ r in (0 : ℝ)..T, ‖u r‖ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_norm_control u)))
        hCv_nn
    calc ‖X τ σ - X τ s‖
      _ ≤ ‖γ₀ σ - γ₀ s‖ * Real.exp (∫ r in (0 : ℝ)..τ, Cv * ‖u r‖) := hbd
      _ ≤ (curveDerivNorm γ₀ * |σ - s|) * Real.exp (Cv * ∫ r in (0 : ℝ)..T, ‖u r‖) :=
          mul_le_mul (hγ_pos_lip σ hσ s hs) (Real.exp_le_exp.mpr hint_le) (Real.exp_nonneg _)
            (mul_nonneg hγ_lip.2.2.1 (abs_nonneg _))
      _ = Kx * |σ - s| := by dsimp only [Kx]; ring
  let kA : ℝ → ℝ := fun τ ↦ Real.sqrt N * basisConst Ω h 2 * ‖u τ‖
  have hkA_int : IntegrableOn kA (Icc 0 T) := (integrableOn_norm_control u).const_mul _
  have hkA_nn : ∀ᵐ τ ∂volume.restrict (Icc 0 T), 0 ≤ kA τ :=
    Eventually.of_forall fun τ ↦ mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) (norm_nonneg _)
  let E : ℝ := Real.exp (Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖)
  have hW_bound : ∀ σ ∈ Icc (0 : ℝ) 1, σ ≠ s →
      ‖(σ - s)⁻¹ • (X t σ - X t s) - a t s‖ ≤
        (‖(σ - s)⁻¹ • (γ₀ σ - γ₀ s) - curveDeriv γ₀ s‖ +
          C₂ * Kx ^ 2 * (∫ τ in (0 : ℝ)..T, ‖u τ‖) * |σ - s|) * E := by
    intro σ hσ hne
    let W : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ (σ - s)⁻¹ • (X r σ - X r s) - a r s
    have hW_cont : ContinuousOn (fun r ↦ ‖W r‖) (Icc 0 T) :=
      ((((hX_cont σ).sub (hX_cont s)).const_smul (σ - s)⁻¹).sub (ha_cont s)).norm
    let C0 : ℝ := ‖(σ - s)⁻¹ • (γ₀ σ - γ₀ s) - curveDeriv γ₀ s‖ +
      C₂ * Kx ^ 2 * (∫ τ in (0 : ℝ)..T, ‖u τ‖) * |σ - s|
    have hgr : ∀ r ∈ Icc 0 T, ‖W r‖ ≤ C0 + ∫ τ in (0 : ℝ)..r, kA τ * ‖W τ‖ := by
      intro r hr
      have hint_σ := hf_v.integrableOn_comp (continuousOn_statePos_time hΩ hb hT u γ₀ σ)
      have hint_s := hf_v.integrableOn_comp (continuousOn_statePos_time hΩ hb hT u γ₀ s)
      have hint_a := (isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u γ₀ s).integrableOn_comp
        (continuousOn_stateTan_time hΩ hb hT u γ₀ s)
      have hsub_r : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
      have hi_σ := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hint_σ.mono_set hsub_r)
      have hi_s := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hint_s.mono_set hsub_r)
      have hi_a : IntervalIntegrable
          (fun τ ↦ velJacobian (extBasis hΩ hb) (u τ) (X τ s) (a τ s)) volume 0 r := by
        simpa only [add_zero] using
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hint_a.mono_set hsub_r)
      have hW_int_eq : W r = W 0 + ∫ τ in (0 : ℝ)..r,
          ((σ - s)⁻¹ • (extVelocityField hΩ hb u τ (X τ σ) - extVelocityField hΩ hb u τ (X τ s)) -
            velJacobian (extBasis hΩ hb) (u τ) (X τ s) (a τ s)) := by
        have hW0_eq : W 0 = (σ - s)⁻¹ • (γ₀ σ - γ₀ s) - curveDeriv γ₀ s := by
          dsimp only [W, X, a]; rw [statePos_zero, statePos_zero, stateTan_zero]
        have ha_eq : a r s = curveDeriv γ₀ s +
            ∫ τ in (0 : ℝ)..r, velJacobian (extBasis hΩ hb) (u τ) (X τ s) (a τ s) :=
          stateTan_eq_add_intervalIntegral_ext hΩ hb hT u γ₀ s hr
        rw [hW0_eq]
        dsimp only [W]
        have hi_smul : IntervalIntegrable
            (fun τ ↦ (σ - s)⁻¹ •
              (extVelocityField hΩ hb u τ (X τ σ) - extVelocityField hΩ hb u τ (X τ s)))
            volume 0 r := (hi_σ.sub hi_s).smul (σ - s)⁻¹
        rw [hX_int σ r hr, hX_int s r hr, ha_eq,
          intervalIntegral.integral_sub hi_smul hi_a,
          intervalIntegral.integral_smul, intervalIntegral.integral_sub hi_σ hi_s]
        simp only [smul_add, smul_sub]
        abel
      have hkaW_int : IntegrableOn (fun τ ↦ kA τ * ‖W τ‖) (Icc 0 T) := by
        obtain ⟨MW, hMW⟩ := isCompact_Icc.bddAbove_image hW_cont
        refine Integrable.mono' (hkA_int.const_mul (max MW 0))
          (hkA_int.aestronglyMeasurable.mul (hW_cont.aestronglyMeasurable measurableSet_Icc)) ?_
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun τ hτ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
            (norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hMW ⟨τ, hτ, rfl⟩).trans (le_max_left _ _))
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) (norm_nonneg _))
      have hrem_int : IntervalIntegrable
          (fun τ ↦ C₂ * Kx ^ 2 * |σ - s| * ‖u τ‖) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (((integrableOn_norm_control u).mono_set hsub_r).const_mul _)
      have hkaW_i : IntervalIntegrable (fun τ ↦ kA τ * ‖W τ‖) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hkaW_int.mono_set hsub_r)
      have hpt : ∀ τ ∈ Ioc 0 r,
          ‖(σ - s)⁻¹ • (extVelocityField hΩ hb u τ (X τ σ) - extVelocityField hΩ hb u τ (X τ s)) -
            velJacobian (extBasis hΩ hb) (u τ) (X τ s) (a τ s)‖ ≤
            kA τ * ‖W τ‖ + C₂ * Kx ^ 2 * |σ - s| * ‖u τ‖ := by
        intro τ hτ
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans hr.2⟩
        let A := velJacobian (extBasis hΩ hb) (u τ) (X τ s)
        have hsplit : (σ - s)⁻¹ • (extVelocityField hΩ hb u τ (X τ σ) -
            extVelocityField hΩ hb u τ (X τ s)) - A (a τ s) =
            A (W τ) + (σ - s)⁻¹ • (extVelocityField hΩ hb u τ (X τ σ) -
              extVelocityField hΩ hb u τ (X τ s) - A (X τ σ - X τ s)) := by
          simp only [W, map_sub, map_smul, smul_sub]; abel
        rw [hsplit]
        have hA_le : ‖A (W τ)‖ ≤ kA τ * ‖W τ‖ := by
          refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          dsimp only [A, X]
          rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ)
            (statePos_mem_closure hΩ hb hT u hγ hτT hs)]
          exact norm_velJacobian_le hΩ hb (u τ) (statePos_mem_closure hΩ hb hT u hγ hτT hs)
        have hR_le : ‖(σ - s)⁻¹ • (extVelocityField hΩ hb u τ (X τ σ) -
            extVelocityField hΩ hb u τ (X τ s) - A (X τ σ - X τ s))‖ ≤
            C₂ * Kx ^ 2 * |σ - s| * ‖u τ‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          have htay := hC₂_le u τ (X τ s) (X τ σ)
          have hdx := hX_lip σ hσ τ hτT
          have hsq : ‖X τ σ - X τ s‖ ^ 2 ≤ (Kx * |σ - s|) ^ 2 := by
            nlinarith [norm_nonneg (X τ σ - X τ s)]
          have hpos : 0 < |σ - s| := abs_pos.mpr (sub_ne_zero.mpr hne)
          calc |σ - s|⁻¹ * ‖extVelocityField hΩ hb u τ (X τ σ) -
                  extVelocityField hΩ hb u τ (X τ s) - A (X τ σ - X τ s)‖
            _ ≤ |σ - s|⁻¹ * (C₂ * ‖u τ‖ * (Kx * |σ - s|) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (htay.trans (mul_le_mul_of_nonneg_left hsq (mul_nonneg hC₂_nn (norm_nonneg _))))
                  (inv_nonneg.mpr (abs_nonneg _))
            _ = C₂ * Kx ^ 2 * |σ - s| * ‖u τ‖ := by field_simp [hpos.ne']
        exact (norm_add_le _ _).trans (add_le_add hA_le hR_le)
      have hrem_mono : ∫ τ in (0 : ℝ)..r, ‖u τ‖ ≤ ∫ τ in (0 : ℝ)..T, ‖u τ‖ :=
        intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_norm_control u))
      calc ‖W r‖
        _ ≤ ‖W 0‖ + ‖∫ τ in (0 : ℝ)..r,
              ((σ - s)⁻¹ • (extVelocityField hΩ hb u τ (X τ σ) -
                extVelocityField hΩ hb u τ (X τ s)) -
                velJacobian (extBasis hΩ hb) (u τ) (X τ s) (a τ s))‖ := by
            rw [hW_int_eq]; exact norm_add_le _ _
        _ ≤ ‖W 0‖ + ∫ τ in (0 : ℝ)..r, (kA τ * ‖W τ‖ + C₂ * Kx ^ 2 * |σ - s| * ‖u τ‖) := by
            gcongr
            exact intervalIntegral.norm_integral_le_of_norm_le hr.1 (Eventually.of_forall hpt)
              (hkaW_i.add hrem_int)
        _ = ‖W 0‖ + (∫ τ in (0 : ℝ)..r, kA τ * ‖W τ‖) +
              (C₂ * Kx ^ 2 * |σ - s|) * (∫ τ in (0 : ℝ)..r, ‖u τ‖) := by
            rw [intervalIntegral.integral_add hkaW_i hrem_int, intervalIntegral.integral_const_mul]
            ring
        _ ≤ C0 + ∫ τ in (0 : ℝ)..r, kA τ * ‖W τ‖ := by
            have hW0 : ‖W 0‖ = ‖(σ - s)⁻¹ • (γ₀ σ - γ₀ s) - curveDeriv γ₀ s‖ := by
              dsimp only [W, X, a]; rw [statePos_zero, statePos_zero, stateTan_zero]
            have hmul : (C₂ * Kx ^ 2 * |σ - s|) * (∫ τ in (0 : ℝ)..r, ‖u τ‖) ≤
                C₂ * Kx ^ 2 * (∫ τ in (0 : ℝ)..T, ‖u τ‖) * |σ - s| := by
              have h1 := mul_le_mul_of_nonneg_left hrem_mono
                (mul_nonneg (mul_nonneg hC₂_nn (sq_nonneg Kx)) (abs_nonneg (σ - s)))
              linarith
            dsimp only [C0]; linarith
    have hgr_res :=
      ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hW_cont hkA_int hkA_nn hgr t ht
    have hint_le : ∫ τ in (0 : ℝ)..t, kA τ ≤
        Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_norm_control u)))
        (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
    have hC0_nn : 0 ≤ C0 := add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hC₂_nn (sq_nonneg Kx))
        (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)) (abs_nonneg _))
    exact hgr_res.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) hC0_nn)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hγ_slope : Tendsto (fun σ ↦ (σ - s)⁻¹ • (γ₀ σ - γ₀ s)) (𝓝[Icc 0 1 \ {s}] s)
      (𝓝 (curveDeriv γ₀ s)) := by
    have hfun : (fun σ ↦ (σ - s)⁻¹ • (γ₀ σ - γ₀ s)) = slope γ₀ s :=
      funext fun σ ↦ (slope_def_module γ₀ s σ).symm
    rw [hfun]
    exact hasDerivWithinAt_iff_tendsto_slope.mp (hγ_lip.2.1 s hs)
  have hzero_lim : Tendsto
      (fun σ ↦ (‖(σ - s)⁻¹ • (γ₀ σ - γ₀ s) - curveDeriv γ₀ s‖ +
        C₂ * Kx ^ 2 * (∫ τ in (0 : ℝ)..T, ‖u τ‖) * |σ - s|) * E)
      (𝓝[Icc 0 1 \ {s}] s) (𝓝 0) := by
    have h1 : Tendsto (fun σ ↦ ‖(σ - s)⁻¹ • (γ₀ σ - γ₀ s) - curveDeriv γ₀ s‖)
        (𝓝[Icc 0 1 \ {s}] s) (𝓝 0) := by
      simpa using (hγ_slope.sub (tendsto_const_nhds (x := curveDeriv γ₀ s))).norm
    have h2 : Tendsto (fun σ ↦ |σ - s|) (𝓝[Icc 0 1 \ {s}] s) (𝓝 0) := by
      have hid : Tendsto (fun σ : ℝ ↦ σ) (𝓝[Icc 0 1 \ {s}] s) (𝓝 s) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (hid.sub (tendsto_const_nhds (x := s))).abs
    simpa using (h1.add (tendsto_const_nhds.mul h2)).mul tendsto_const_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hzero_lim
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [norm_norm, slope_def_module]
  exact hW_bound σ hσ.1 hσ.2

/-- Interior spatial differentiability $\partial_s X(t, s) = a(t, s)$ for $s \in (0, 1)$. -/
theorem hasDerivAt_statePos_space {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Ioo 0 1) :
    HasDerivAt (fun σ ↦ statePos hΩ hb hT u γ₀ t σ) (stateTan hΩ hb hT u γ₀ t s) s :=
  (hasDerivWithinAt_statePos_space hΩ hb hT u hγ ht (Ioo_subset_Icc_self hs)).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)

/-- **Sharp spatial Lipschitz bound on position** (Theorem `prop:H3`(ii), Step 3):
$|X(t, s_1) - X(t, s_2)| \le M_a(u)\,|s_1 - s_2|$. -/
theorem norm_statePos_sub_space_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s₁ s₂ : ℝ} (ht : t ∈ Icc 0 T) (hs₁ : s₁ ∈ Icc 0 1) (hs₂ : s₂ ∈ Icc 0 1) :
    ‖statePos hΩ hb hT u γ₀ t s₁ - statePos hΩ hb hT u γ₀ t s₂‖ ≤
      tangentBoundU Ω h γ₀ u * |s₁ - s₂| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ hasDerivWithinAt_statePos_space hΩ hb hT u hγ ht hs)
    (fun s hs ↦ norm_stateTan_le hΩ hb hT u hγ ht hs) (convex_Icc 0 1) hs₂ hs₁
  simpa only [Real.norm_eq_abs] using hmvt

/-- **Carathéodory arc-length formula** (`eq:length` of Proposition `prop:interface_ode`): for
every $u \in L^2(0, T; \mathbb{R}^N)$ and $t \in [0, T]$, the total variation of the advected
interface $s \mapsto X(t, s)$ on $[0, 1]$ equals $\int_0^1 |a(t, s)|\,ds$. -/
theorem statePos_eVariationOn_eq {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (eVariationOn (fun s ↦ statePos hΩ hb hT u γ₀ t s) (Icc 0 1)).toReal =
      ∫ s in (0 : ℝ)..1, ‖stateTan hΩ hb hT u γ₀ t s‖ := by
  have hMa_nn : 0 ≤ tangentBoundU Ω h γ₀ u := tangentBoundU_nonneg hγ u
  have hlip : LipschitzOnWith (Real.toNNReal (tangentBoundU Ω h γ₀ u))
      (fun s ↦ statePos hΩ hb hT u γ₀ t s) (Icc 0 1) := by
    intro s₁ hs₁ s₂ hs₂
    rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ hMa_nn, ← ENNReal.ofReal_mul hMa_nn]
    exact ENNReal.ofReal_le_ofReal (norm_statePos_sub_space_le hΩ hb hT u hγ ht hs₁ hs₂)
  have hac : AbsolutelyContinuousOnInterval (fun s ↦ statePos hΩ hb hT u γ₀ t s) 0 1 := by
    rw [← uIcc_of_le zero_le_one] at hlip
    exact hlip.absolutelyContinuousOnInterval
  refine interface_length_eq_eVariationOn hac ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
  have hne1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [hne0, hne1] with s hs0 hs1 hs
  exact hasDerivAt_statePos_space hΩ hb hT u hγ ht
    ⟨lt_of_le_of_ne hs.1 hs0.symm, lt_of_le_of_ne hs.2 hs1⟩

/-- Sharp $u$-dependent spatial Lipschitz bound on $a$ (matching `eq:Map` with $\int_0^T |u|$). -/
@[nolint defsWithUnderscore]
noncomputable def tangentDerivBoundU (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (u : ControlSpace N T) : ℝ :=
  (curveSecondDerivNorm γ₀ +
    Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u ^ 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖) *
    Real.exp (Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖)

/-- Uniform admissible spatial Lipschitz bound on $a$ (`eq:Map`):
$M_a' = \bigl(\|\gamma_0''\|_{L^\infty} + \sqrt{N}\,B^{(3)}\,M_a^2\,\sqrt{T}\,R_u\bigr)\,
\exp(\sqrt{N}\,B^{(2)}\,\sqrt{T}\,R_u)$. -/
@[nolint defsWithUnderscore]
noncomputable def tangentDerivBound (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (T R_u : ℝ) : ℝ :=
  (curveSecondDerivNorm γ₀ +
    Real.sqrt N * basisConst Ω h 3 * tangentBound Ω h γ₀ T R_u ^ 2 * Real.sqrt T * R_u) *
    Real.exp (Real.sqrt N * basisConst Ω h 2 * Real.sqrt T * R_u)

/-- **Sharp spatial Lipschitz bound on tangent** (Theorem `prop:H3`(ii), Step 3, `eq:Map`):
$|a(t, s_1) - a(t, s_2)| \le M_a'(u)\,|s_1 - s_2|$ on $[0, T] \times [0, 1]$, proved without
convexity of $\Omega$ by applying the mean value inequality along $\sigma \mapsto
(J\nabla_x^2 \psi)(\tau, X(\tau, \sigma))$. -/
theorem norm_stateTan_sub_space_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s₁ s₂ : ℝ} (ht : t ∈ Icc 0 T) (hs₁ : s₁ ∈ Icc 0 1) (hs₂ : s₂ ∈ Icc 0 1) :
    ‖stateTan hΩ hb hT u γ₀ t s₁ - stateTan hΩ hb hT u γ₀ t s₂‖ ≤
      tangentDerivBoundU Ω h γ₀ u * |s₁ - s₂| := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  let Ma := tangentBoundU Ω h γ₀ u
  have hMa_nn : 0 ≤ Ma := tangentBoundU_nonneg hγ u
  have hA_diff : ∀ τ ∈ Icc 0 T,
      ‖velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₁) -
        velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₂)‖ ≤
        Real.sqrt N * basisConst Ω h 3 * Ma * ‖u τ‖ * |s₁ - s₂| := by
    intro τ hτ
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun σ ↦ velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ σ)
    have hΦ_deriv : ∀ σ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt Φ
          (fderiv ℝ (velJacobian h (u τ)) (statePos hΩ hb hT u γ₀ τ σ)
            (stateTan hΩ hb hT u γ₀ τ σ)) (Icc 0 1) σ := by
      intro σ hσ
      have hx_cl := statePos_mem_closure hΩ hb hT u hγ hτ hσ
      have hv_diff : DifferentiableAt ℝ (velJacobian h (u τ)) (statePos hΩ hb hT u γ₀ τ σ) := by
        have hv_eq : velJacobian h (u τ) =
            fun y ↦ ∑ k : Fin N, u τ k • (symplecticJ.comp (fderiv ℝ (gradient (h k)) y)) :=
          funext fun y ↦ velJacobian_def h (u τ) y
        rw [hv_eq]
        refine DifferentiableAt.fun_sum fun k _ ↦ (differentiableAt_const (u τ k)).smul ?_
        have hg_smooth : ContDiffAt ℝ 2 (gradient (h k)) (statePos hΩ hb hT u γ₀ τ σ) :=
          ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.contDiffAt).comp _
            (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hx_cl))).fderiv_right (m := 2)
              (by simp))
        have hcompL_diff : DifferentiableAt ℝ
            (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
              symplecticJ.comp L)
            (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ τ σ)) :=
          (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)) symplecticJ).differentiableAt
        exact hcompL_diff.comp _
          ((hg_smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      exact HasFDerivAt.comp_hasDerivWithinAt σ hv_diff.hasFDerivAt
        (hasDerivWithinAt_statePos_space hΩ hb hT u hγ hτ hσ)
    have hΦ_bound : ∀ σ ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (velJacobian h (u τ)) (statePos hΩ hb hT u γ₀ τ σ)
          (stateTan hΩ hb hT u γ₀ τ σ)‖ ≤
          Real.sqrt N * basisConst Ω h 3 * Ma * ‖u τ‖ := by
      intro σ hσ
      have hx_cl := statePos_mem_closure hΩ hb hT u hγ hτ hσ
      calc ‖fderiv ℝ (velJacobian h (u τ)) (statePos hΩ hb hT u γ₀ τ σ)
              (stateTan hΩ hb hT u γ₀ τ σ)‖
        _ ≤ ‖fderiv ℝ (velJacobian h (u τ)) (statePos hΩ hb hT u γ₀ τ σ)‖ *
              ‖stateTan hΩ hb hT u γ₀ τ σ‖ := (fderiv ℝ _ _).le_opNorm _
        _ ≤ (Real.sqrt N * basisConst Ω h 3 * ‖u τ‖) * Ma :=
            mul_le_mul (norm_fderiv_velJacobian_le hΩ hb (u τ) hx_cl)
              (norm_stateTan_le hΩ hb hT u hγ hτ hσ) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 3))
                (norm_nonneg _))
        _ = Real.sqrt N * basisConst Ω h 3 * Ma * ‖u τ‖ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hΦ_deriv hΦ_bound
      (convex_Icc 0 1) hs₂ hs₁
    simpa only [Φ, Real.norm_eq_abs] using hmvt
  let kA : ℝ → ℝ := fun τ ↦ Real.sqrt N * basisConst Ω h 2 * ‖u τ‖
  have hkA_int : IntegrableOn kA (Icc 0 T) := (integrableOn_norm_control u).const_mul _
  have hkA_nn : ∀ᵐ τ ∂volume.restrict (Icc 0 T), 0 ≤ kA τ :=
    Eventually.of_forall fun τ ↦ mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) (norm_nonneg _)
  let D : ℝ → ℝ := fun r ↦ ‖stateTan hΩ hb hT u γ₀ r s₁ - stateTan hΩ hb hT u γ₀ r s₂‖
  have hD_cont : ContinuousOn D (Icc 0 T) :=
    ((continuousOn_stateTan_time hΩ hb hT u γ₀ s₁).sub
      (continuousOn_stateTan_time hΩ hb hT u γ₀ s₂)).norm
  let C0 : ℝ := (curveSecondDerivNorm γ₀ +
    Real.sqrt N * basisConst Ω h 3 * Ma ^ 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖) * |s₁ - s₂|
  have hgr : ∀ r ∈ Icc 0 T, D r ≤ C0 + ∫ τ in (0 : ℝ)..r, kA τ * D τ := by
    intro r hr
    have hf₁ := isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u γ₀ s₁
    have hf₂ := isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u γ₀ s₂
    have hsub_r : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
    have hi₁ : IntervalIntegrable
        (fun τ ↦ velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₁)
          (stateTan hΩ hb hT u γ₀ τ s₁)) volume 0 r := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr ?_
      refine ((hf₁.integrableOn_comp (continuousOn_stateTan_time hΩ hb hT u γ₀ s₁)).mono_set
        hsub_r).congr_fun ?_ measurableSet_Icc
      intro τ hτ; dsimp only
      rw [add_zero, velJacobian_extBasis_eq_on_closure hΩ hb (u τ)
        (statePos_mem_closure hΩ hb hT u hγ (hsub_r hτ) hs₁)]
    have hi₂ : IntervalIntegrable
        (fun τ ↦ velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₂)
          (stateTan hΩ hb hT u γ₀ τ s₂)) volume 0 r := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr ?_
      refine ((hf₂.integrableOn_comp (continuousOn_stateTan_time hΩ hb hT u γ₀ s₂)).mono_set
        hsub_r).congr_fun ?_ measurableSet_Icc
      intro τ hτ; dsimp only
      rw [add_zero, velJacobian_extBasis_eq_on_closure hΩ hb (u τ)
        (statePos_mem_closure hΩ hb hT u hγ (hsub_r hτ) hs₂)]
    have hkD_int : IntegrableOn (fun τ ↦ kA τ * D τ) (Icc 0 T) := by
      obtain ⟨MD, hMD⟩ := isCompact_Icc.bddAbove_image hD_cont
      refine Integrable.mono' (hkA_int.const_mul (max MD 0))
        (hkA_int.aestronglyMeasurable.mul (hD_cont.aestronglyMeasurable measurableSet_Icc)) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun τ hτ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
          (norm_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hMD ⟨τ, hτ, rfl⟩).trans (le_max_left _ _))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) (norm_nonneg _))
    have hkD_i : IntervalIntegrable (fun τ ↦ kA τ * D τ) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hkD_int.mono_set hsub_r)
    have hrem_i : IntervalIntegrable
        (fun τ ↦ Real.sqrt N * basisConst Ω h 3 * Ma ^ 2 * |s₁ - s₂| * ‖u τ‖) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((integrableOn_norm_control u).mono_set hsub_r).const_mul _)
    have hdiff_eq : stateTan hΩ hb hT u γ₀ r s₁ - stateTan hΩ hb hT u γ₀ r s₂ =
        (curveDeriv γ₀ s₁ - curveDeriv γ₀ s₂) + ∫ τ in (0 : ℝ)..r,
          (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₁) (stateTan hΩ hb hT u γ₀ τ s₁) -
            velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₂) (stateTan hΩ hb hT u γ₀ τ s₂)) := by
      rw [stateTan_eq_add_intervalIntegral hΩ hb hT u hγ hr hs₁,
        stateTan_eq_add_intervalIntegral hΩ hb hT u hγ hr hs₂,
        intervalIntegral.integral_sub hi₁ hi₂]
      abel
    have hpt : ∀ τ ∈ Ioc 0 r,
        ‖velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₁) (stateTan hΩ hb hT u γ₀ τ s₁) -
          velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₂) (stateTan hΩ hb hT u γ₀ τ s₂)‖ ≤
          kA τ * D τ + Real.sqrt N * basisConst Ω h 3 * Ma ^ 2 * |s₁ - s₂| * ‖u τ‖ := by
      intro τ hτ
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans hr.2⟩
      have hsplit :
          velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₁) (stateTan hΩ hb hT u γ₀ τ s₁) -
          velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₂) (stateTan hΩ hb hT u γ₀ τ s₂) =
          velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₁)
            (stateTan hΩ hb hT u γ₀ τ s₁ - stateTan hΩ hb hT u γ₀ τ s₂) +
          (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₁) -
            velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₂))
            (stateTan hΩ hb hT u γ₀ τ s₂) := by
        rw [map_sub, sub_apply]; abel
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((velJacobian h (u τ) _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right
            (norm_velJacobian_le hΩ hb (u τ) (statePos_mem_closure hΩ hb hT u hγ hτT hs₁))
            (norm_nonneg _))
      · calc ‖(velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₁) -
                velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₂))
                (stateTan hΩ hb hT u γ₀ τ s₂)‖
          _ ≤ ‖velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₁) -
                velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₂)‖ *
                ‖stateTan hΩ hb hT u γ₀ τ s₂‖ := (ContinuousLinearMap.le_opNorm _ _)
          _ ≤ (Real.sqrt N * basisConst Ω h 3 * Ma * ‖u τ‖ * |s₁ - s₂|) * Ma :=
              mul_le_mul (hA_diff τ hτT) (norm_stateTan_le hΩ hb hT u hγ hτT hs₂) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
                  (basisConst_nonneg Ω h 3)) hMa_nn) (norm_nonneg _)) (abs_nonneg _))
          _ = Real.sqrt N * basisConst Ω h 3 * Ma ^ 2 * |s₁ - s₂| * ‖u τ‖ := by ring
    have hrem_mono : ∫ τ in (0 : ℝ)..r, ‖u τ‖ ≤ ∫ τ in (0 : ℝ)..T, ‖u τ‖ :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_norm_control u))
    calc D r
      _ ≤ ‖curveDeriv γ₀ s₁ - curveDeriv γ₀ s₂‖ +
            ‖∫ τ in (0 : ℝ)..r,
              (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₁) (stateTan hΩ hb hT u γ₀ τ s₁) -
                velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s₂)
                  (stateTan hΩ hb hT u γ₀ τ s₂))‖ := by
          dsimp only [D]; rw [hdiff_eq]; exact norm_add_le _ _
      _ ≤ curveSecondDerivNorm γ₀ * |s₁ - s₂| + ∫ τ in (0 : ℝ)..r,
              (kA τ * D τ + Real.sqrt N * basisConst Ω h 3 * Ma ^ 2 * |s₁ - s₂| * ‖u τ‖) :=
          add_le_add (norm_curveDeriv_sub_le hγ hs₁ hs₂)
            (intervalIntegral.norm_integral_le_of_norm_le hr.1 (Eventually.of_forall hpt)
              (hkD_i.add hrem_i))
      _ = curveSecondDerivNorm γ₀ * |s₁ - s₂| + (∫ τ in (0 : ℝ)..r, kA τ * D τ) +
            (Real.sqrt N * basisConst Ω h 3 * Ma ^ 2 * |s₁ - s₂|) * (∫ τ in (0 : ℝ)..r, ‖u τ‖) := by
          rw [intervalIntegral.integral_add hkD_i hrem_i, intervalIntegral.integral_const_mul]
          ring
      _ ≤ C0 + ∫ τ in (0 : ℝ)..r, kA τ * D τ := by
          have hmul : (Real.sqrt N * basisConst Ω h 3 * Ma ^ 2 * |s₁ - s₂|) *
              (∫ τ in (0 : ℝ)..r, ‖u τ‖) ≤
              (Real.sqrt N * basisConst Ω h 3 * Ma ^ 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖) * |s₁ - s₂| := by
            have h1 := mul_le_mul_of_nonneg_left hrem_mono
              (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (N : ℝ))
                (basisConst_nonneg Ω h 3)) (sq_nonneg Ma)) (abs_nonneg (s₁ - s₂)))
            linarith
          dsimp only [C0]; linarith
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hD_cont hkA_int hkA_nn hgr t ht
  have hint_le :
      ∫ τ in (0 : ℝ)..t, kA τ ≤ Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖ := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_norm_control u)))
      (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
  have hC0_nn : 0 ≤ C0 := mul_nonneg (add_nonneg (curveSecondDerivNorm_nonneg γ₀)
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 3))
      (sq_nonneg Ma)) (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _))) (abs_nonneg _)
  have hfinal := hres.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) hC0_nn)
  dsimp only [D, C0, tangentDerivBoundU, Ma] at hfinal ⊢
  linarith

/-- Uniform admissible spatial Lipschitz bound on $a$ (`eq:Map`): for
$u \in \mathcal{U}_{\mathrm{ad}}^{R_u}$, $|a(t, s_1) - a(t, s_2)| \le M_a' |s_1 - s_2|$. -/
theorem norm_stateTan_sub_space_le_of_admissible {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T R_u : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {u : ControlSpace N T} (hu : u ∈ admissibleControls N T R_u) (hγ : IsW2InfCurve Ω γ₀)
    {t s₁ s₂ : ℝ} (ht : t ∈ Icc 0 T) (hs₁ : s₁ ∈ Icc 0 1) (hs₂ : s₂ ∈ Icc 0 1) :
    ‖stateTan hΩ hb hT u γ₀ t s₁ - stateTan hΩ hb hT u γ₀ t s₂‖ ≤
      tangentDerivBound Ω h γ₀ T R_u * |s₁ - s₂| := by
  have h1 := norm_stateTan_sub_space_le hΩ hb hT u hγ ht hs₁ hs₂
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hcs : ∫ τ in (0 : ℝ)..T, ‖u τ‖ ≤ Real.sqrt T * R_u :=
    (integral_norm_control_le hT u).trans
      (mul_le_mul_of_nonneg_left (mem_admissibleControls_iff.mp hu) (Real.sqrt_nonneg _))
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..T, ‖u τ‖ :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
  have hRu_nn : 0 ≤ Real.sqrt T * R_u := hint_nn.trans hcs
  have hMa_le : tangentBoundU Ω h γ₀ u ≤ tangentBound Ω h γ₀ T R_u := by
    rw [tangentBoundU_def, tangentBound_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hγ.exists_deriv_lipschitz.2.2.1
    calc Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖
      _ ≤ Real.sqrt N * basisConst Ω h 2 * (Real.sqrt T * R_u) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
      _ = Real.sqrt N * basisConst Ω h 2 * Real.sqrt T * R_u := by ring
  have hMa_nn : 0 ≤ tangentBoundU Ω h γ₀ u := tangentBoundU_nonneg hγ u
  have hMa_sq : tangentBoundU Ω h γ₀ u ^ 2 ≤ tangentBound Ω h γ₀ T R_u ^ 2 := by
    nlinarith
  have hexp : Real.exp (Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖) ≤
      Real.exp (Real.sqrt N * basisConst Ω h 2 * Real.sqrt T * R_u) := by
    refine Real.exp_le_exp.mpr ?_
    calc Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖
      _ ≤ Real.sqrt N * basisConst Ω h 2 * (Real.sqrt T * R_u) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
      _ = Real.sqrt N * basisConst Ω h 2 * Real.sqrt T * R_u := by ring
  have hB3_nn : 0 ≤ Real.sqrt N * basisConst Ω h 3 :=
    mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 3)
  have hpref : curveSecondDerivNorm γ₀ +
      Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u ^ 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖ ≤
      curveSecondDerivNorm γ₀ +
      Real.sqrt N * basisConst Ω h 3 * tangentBound Ω h γ₀ T R_u ^ 2 * Real.sqrt T * R_u := by
    have hprod : tangentBoundU Ω h γ₀ u ^ 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖ ≤
        tangentBound Ω h γ₀ T R_u ^ 2 * (Real.sqrt T * R_u) :=
      mul_le_mul hMa_sq hcs hint_nn (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hprod hB3_nn
    linarith
  have hterm_nn : 0 ≤ Real.sqrt N * basisConst Ω h 3 * tangentBound Ω h γ₀ T R_u ^ 2 *
      Real.sqrt T * R_u := by
    rw [mul_assoc (Real.sqrt N * basisConst Ω h 3 * tangentBound Ω h γ₀ T R_u ^ 2)]
    exact mul_nonneg (mul_nonneg hB3_nn (sq_nonneg _)) hRu_nn
  dsimp only [tangentDerivBoundU, tangentDerivBound]
  exact mul_le_mul hpref hexp (Real.exp_nonneg _)
    (add_nonneg (curveSecondDerivNorm_nonneg γ₀) hterm_nn)

private lemma continuousOn_of_time_holder_space_lip {T : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {At As : ℝ}
    (hAt : 0 ≤ At) (hAs : 0 ≤ As)
    (htime : ∀ {t t' s}, t ∈ Icc 0 T → t' ∈ Icc 0 T → s ∈ Icc 0 1 →
      ‖f t s - f t' s‖ ≤ At * Real.sqrt |t - t'|)
    (hspace : ∀ {t s₁ s₂}, t ∈ Icc 0 T → s₁ ∈ Icc 0 1 → s₂ ∈ Icc 0 1 →
      ‖f t s₁ - f t s₂‖ ≤ As * |s₁ - s₂|) :
    ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 T ×ˢ Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t, s⟩ ⟨ht, hs⟩ ε hε
  let Ct := At + 1
  let Cs := As + 1
  have hCt_pos : 0 < Ct := by dsimp only [Ct]; linarith
  have hCs_pos : 0 < Cs := by dsimp only [Cs]; linarith
  let δ := min ((ε / (2 * Ct)) ^ 2) (ε / (2 * Cs))
  have hδ_pos : 0 < δ :=
    lt_min (sq_pos_of_pos (div_pos hε (by positivity))) (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨t', s'⟩ ⟨ht', hs'⟩ hdist
  have hdt : |t' - t| < δ := by
    simpa [Real.dist_eq] using (le_max_left (dist t' t) (dist s' s)).trans_lt hdist
  have hds : |s' - s| < δ := by
    simpa [Real.dist_eq] using (le_max_right (dist t' t) (dist s' s)).trans_lt hdist
  have ht_lt : ‖f t' s' - f t s'‖ < ε / 2 := by
    have hsq : Real.sqrt |t' - t| < ε / (2 * Ct) := by
      rw [Real.sqrt_lt' (div_pos hε (by positivity))]
      exact hdt.trans_le (min_le_left _ _)
    calc ‖f t' s' - f t s'‖
      _ ≤ At * Real.sqrt |t' - t| := htime ht' ht hs'
      _ ≤ Ct * Real.sqrt |t' - t| :=
          mul_le_mul_of_nonneg_right (by dsimp only [Ct]; linarith) (Real.sqrt_nonneg _)
      _ < Ct * (ε / (2 * Ct)) := mul_lt_mul_of_pos_left hsq hCt_pos
      _ = ε / 2 := by field_simp [hCt_pos.ne']
  have hs_lt : ‖f t s' - f t s‖ < ε / 2 := by
    have h2 : |s' - s| < ε / (2 * Cs) := hds.trans_le (min_le_right _ _)
    calc ‖f t s' - f t s‖
      _ ≤ As * |s' - s| := hspace ht hs' hs
      _ ≤ Cs * |s' - s| := mul_le_mul_of_nonneg_right (by dsimp only [Cs]; linarith) (abs_nonneg _)
      _ < Cs * (ε / (2 * Cs)) := mul_lt_mul_of_pos_left h2 hCs_pos
      _ = ε / 2 := by field_simp [hCs_pos.ne']
  rw [dist_eq_norm]
  calc ‖f t' s' - f t s‖
    _ = ‖(f t' s' - f t s') + (f t s' - f t s)‖ := by congr 1; abel
    _ ≤ ‖f t' s' - f t s'‖ + ‖f t s' - f t s‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add ht_lt hs_lt
    _ = ε := add_halves ε

/-- Joint continuity of the position state $(t, s) \mapsto X(t, s)$ on $[0, T] \times [0, 1]$. -/
theorem continuousOn_statePos {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ statePos hΩ hb hT u γ₀ p.1 p.2) (Icc 0 T ×ˢ Icc 0 1) :=
  continuousOn_of_time_holder_space_lip
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 1)) (norm_nonneg _))
    (tangentBoundU_nonneg hγ u)
    (fun ht ht' hs ↦ norm_statePos_sub_time_le hΩ hb hT u hγ ht ht' hs)
    (fun ht hs₁ hs₂ ↦ norm_statePos_sub_space_le hΩ hb hT u hγ ht hs₁ hs₂)

/-- Joint continuity of the tangent state $(t, s) \mapsto a(t, s)$ on $[0, T] \times [0, 1]$. -/
theorem continuousOn_stateTan {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ stateTan hΩ hb hT u γ₀ p.1 p.2) (Icc 0 T ×ˢ Icc 0 1) :=
  continuousOn_of_time_holder_space_lip
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
      (tangentBoundU_nonneg hγ u)) (norm_nonneg _))
    (mul_nonneg (add_nonneg (curveSecondDerivNorm_nonneg γ₀)
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 3))
        (sq_nonneg _)) (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)))
      (Real.exp_nonneg _))
    (fun ht ht' hs ↦ norm_stateTan_sub_time_le hΩ hb hT u hγ ht ht' hs)
    (fun ht hs₁ hs₂ ↦ norm_stateTan_sub_space_le hΩ hb hT u hγ ht hs₁ hs₂)

end TimeAndSpaceRegularity

end Papers.arxiv_2605_04688
