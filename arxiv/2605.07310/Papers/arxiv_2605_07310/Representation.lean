module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Cui Ren, Takiko Sasaki,
   Hiroyuki Takamura, "Lifespan estimate for one dimensional wave equation with semilinear terms
   of spatial derivative", arXiv:2605.07310, https://arxiv.org/abs/2605.07310. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07310.Defs
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# d'Alembert Representation, Finite Speed of Propagation, and Proposition 5.1

Integral representation, characteristic differentiation, finite speed of propagation, and
Proposition 5.1 for the 1D semilinear wave Cauchy problem
$$u_{tt} - u_{xx} = \frac{|u_x|^p}{\langle x \rangle^a} \quad \text{in } \mathbb{R} \times (0, T).$$

## Main declarations

- `freeWave1D_eq_zero_of_abs_gt`, `freeWave1D_x_eq_zero_of_abs_gt`: finite propagation speed for
  $u^0$ and $u^0_x$.
- `hasDerivAt_duhamelWave1D_space`, `hasDerivWithinAt_duhamelWave1D_time`,
  `hasDerivAt_duhamelWave1D_time`: Leibniz derivatives of $L_a(v)$.
- `isClassicalSolution_eq_dAlembert`, `isClassicalSolution_deriv_x_eq`,
  `isClassicalSolution_deriv_t_eq`: d'Alembert–Duhamel integral representation and first
  derivatives.
- `char_integral_eq_zero_of_abs_gt`, `char_integral_eq_zero_of_abs_ge`,
  `isClassicalSolution_deriv_x_eq_zero_of_abs_ge`, `isClassicalSolution_eq_zero_of_abs_gt`,
  `isClassicalSolution_eq_zero_of_abs_ge`: finite speed of propagation.
- `prop_system`: Proposition 5.1, recovering a classical $C^2$ solution
  $u(x,t) = \int_{-\infty}^x w(y,t)\,dy$ from a $C^1$ solution $w$ of the $u_x$-closed equation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_07310

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Private calculus, weight, and characteristic-integral helpers -/

private lemma contDiff_japaneseWeight (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (japaneseWeight a) := by
  rw [show japaneseWeight a = fun y : ℝ ↦ (1 + y ^ 2) ^ (a / 2) from
    funext fun y ↦ japaneseWeight_def a y]
  exact (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun y ↦ by positivity

private lemma continuous_japaneseWeight (a : ℝ) : Continuous (japaneseWeight a) :=
  (contDiff_japaneseWeight a (n := 0)).continuous

private lemma intervalIntegral_eq_zero_of_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ uIcc a b, f x = 0) : ∫ x in a..b, f x = 0 := by
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

private lemma integral_congr_Ioo {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Ioo 0 t, f s = g s) : ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp [measure_singleton]
  filter_upwards [hne] with s hst hs
  rw [uIoc_of_le ht] at hs
  exact h s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩

private lemma eq_zero_of_continuous_of_gt {φ : ℝ → ℝ} {R x : ℝ}
    (hφ : Continuous φ) (hgt : ∀ y, R < |y| → φ y = 0) (hx : R ≤ |x|) : φ x = 0 := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact hgt x hlt
  · set σ : ℝ := if 0 ≤ x then 1 else -1
    have hseq : Tendsto (fun n : ℕ ↦ x + σ * (1 / ((n : ℝ) + 1))) atTop (𝓝 x) := by
      have hz : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := x)).add (hz.const_mul σ)
    refine tendsto_nhds_unique ((hφ.continuousAt.tendsto.comp hseq).congr fun n ↦ hgt _ ?_)
      tendsto_const_nhds
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hx0 : 0 ≤ x
    · simp only [σ, hx0, ite_true, one_mul]
      rw [abs_of_nonneg (by linarith), heq, abs_of_nonneg hx0]; linarith
    · simp only [σ, hx0, ite_false, neg_one_mul]; push Not at hx0
      rw [abs_of_neg (by linarith), heq, abs_of_neg hx0]; linarith

private lemma continuousOn_integral_zero_one {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {F : X → ℝ → ℝ} {s : Set X} (hs : IsCompact s)
    (hF : ContinuousOn (Function.uncurry F) (s ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ θ in (0 : ℝ)..1, F x θ) s := by
  by_cases hne : s.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    obtain ⟨p₀, _, hp₀⟩ := (hs.prod isCompact_Icc).exists_isMaxOn
      ⟨(x₀, 0), hx₀, left_mem_Icc.mpr zero_le_one⟩ (continuous_norm.comp_continuousOn hF)
    rw [show (fun x ↦ ∫ θ in (0 : ℝ)..1, F x θ) = fun x ↦ ∫ θ in Ioc (0 : ℝ) 1, F x θ from
      funext fun x ↦ intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ ‖Function.uncurry F p₀‖)
      (fun x hx ↦ ((hF.comp (continuousOn_const.prodMk continuousOn_id)
        fun θ hθ ↦ ⟨hx, hθ⟩).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      (fun x hx ↦ (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦
        isMaxOn_iff.mp hp₀ (x, θ) ⟨hx, Ioc_subset_Icc_self hθ⟩)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦
        hF.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, Ioc_subset_Icc_self hθ⟩)
  · rw [not_nonempty_iff_eq_empty.mp hne]; exact continuousOn_empty _

private lemma continuousOn_moving_integral {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {H : ℝ → ℝ → ℝ} {a b c : X → ℝ} {s : Set X} {t : Set ℝ}
    (hs : IsCompact s) (hH : ContinuousOn (Function.uncurry H) (univ ×ˢ t))
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s)
    (hct : MapsTo c s t) :
    ContinuousOn (fun x ↦ ∫ z in (a x)..(b x), H z (c x)) s := by
  have ha1 : ContinuousOn (fun q : X × ℝ ↦ a q.1) (s ×ˢ Icc (0 : ℝ) 1) :=
    ha.comp continuousOn_fst fun _ h ↦ h.1
  have hb1 : ContinuousOn (fun q : X × ℝ ↦ b q.1) (s ×ˢ Icc (0 : ℝ) 1) :=
    hb.comp continuousOn_fst fun _ h ↦ h.1
  have hc1 : ContinuousOn (fun q : X × ℝ ↦ c q.1) (s ×ˢ Icc (0 : ℝ) 1) :=
    hc.comp continuousOn_fst fun _ h ↦ h.1
  have hG : ContinuousOn (Function.uncurry fun x : X ↦ fun θ : ℝ ↦
      H ((b x - a x) * θ + a x) (c x)) (s ×ˢ Icc (0 : ℝ) 1) :=
    hH.comp ((((hb1.sub ha1).mul continuousOn_snd).add ha1).prodMk hc1)
      fun q hq ↦ ⟨mem_univ _, hct hq.1⟩
  refine ((hb.sub ha).mul (continuousOn_integral_zero_one hs hG)).congr fun x _ ↦ ?_
  simpa [smul_eq_mul, sub_add_cancel] using (intervalIntegral.smul_integral_comp_mul_add
    (f := fun z ↦ H z (c x)) (a := 0) (b := 1) (b x - a x) (a x)).symm

private lemma hasDerivAt_endpoints {f a b : ℝ → ℝ} {a' b' t : ℝ}
    (hf : Continuous f) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun r ↦ ∫ z in (a r)..(b r), f z) (f (b t) * b' - f (a t) * a') t := by
  rw [show (fun r ↦ ∫ z in (a r)..(b r), f z) =
      fun r ↦ (∫ z in (0 : ℝ)..(b r), f z) - ∫ z in (0 : ℝ)..(a r), f z from
    funext fun r ↦ eq_sub_of_add_eq' (integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _))]
  exact ((hf.integral_hasStrictDerivAt 0 (b t)).hasDerivAt.comp t hb).fun_sub
    ((hf.integral_hasStrictDerivAt 0 (a t)).hasDerivAt.comp t ha)

private lemma hasFDerivWithinAt_of_partials {F Fx Ft : ℝ × ℝ → ℝ} {s : Set ℝ} {p : ℝ × ℝ}
    (hFx_deriv : ∀ q ∈ univ ×ˢ s, HasDerivAt (fun y ↦ F (y, q.2)) (Fx q) q.1)
    (hFt_deriv : HasDerivWithinAt (fun τ ↦ F (p.1, τ)) (Ft p) s p.2)
    (hFx_cont : ContinuousWithinAt Fx (univ ×ˢ s) p) :
    HasFDerivWithinAt F
      (Fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (univ ×ˢ s) p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp hFx_cont (ε / 2) (half_pos hε)
  have hnear : ∀ᶠ q in 𝓝[univ ×ˢ s] p, dist q p < δ :=
    tendsto_id.mono_left nhdsWithin_le_nhds |>.eventually (Metric.ball_mem_nhds p hδ)
  have ht_prod : ∀ᶠ q : ℝ × ℝ in 𝓝[univ ×ˢ s] p,
      ‖F (p.1, q.2) - F p - (q.2 - p.2) * Ft p‖ ≤ (ε / 2) * ‖q.2 - p.2‖ :=
    (continuousAt_snd.continuousWithinAt.tendsto_nhdsWithin (s := univ ×ˢ s) (t := s)
      (fun _ hq ↦ hq.2)).eventually
      ((Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hFt_deriv)
        (half_pos hε)).mono fun τ hτ ↦ by simpa [smul_eq_mul] using hτ)
  filter_upwards [eventually_mem_nhdsWithin, hnear, ht_prod] with q hq hq_dist hqt
  have h1 : ‖F q - F (p.1, q.2) - (q.1 - p.1) * Fx p‖ ≤ (ε / 2) * ‖q.1 - p.1‖ := by
    let g : ℝ → ℝ := fun y ↦ F (y, q.2) - y * Fx p
    have hg_d : ∀ y ∈ uIcc p.1 q.1, HasDerivWithinAt g (Fx (y, q.2) - Fx p) (uIcc p.1 q.1) y :=
      fun y _ ↦ ((hFx_deriv (y, q.2) ⟨mem_univ y, hq.2⟩).sub
        (by simpa using (hasDerivAt_id y).mul_const (Fx p))).hasDerivWithinAt
    have hg_bd : ∀ y ∈ uIcc p.1 q.1, ‖Fx (y, q.2) - Fx p‖ ≤ ε / 2 := fun y hy ↦ by
      rw [← dist_eq_norm]
      have hdist : dist (y, q.2) p < δ := by
        rw [Prod.dist_eq] at hq_dist ⊢
        refine max_lt ?_ (lt_of_le_of_lt (le_max_right _ _) hq_dist)
        rw [Real.dist_eq]
        exact (abs_sub_left_of_mem_uIcc hy).trans_lt
          (Real.dist_eq q.1 p.1 ▸ lt_of_le_of_lt (le_max_left _ _) hq_dist)
      exact (hδ_cont (x := (y, q.2)) ⟨mem_univ y, hq.2⟩ hdist).le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_d hg_bd
      (convex_uIcc p.1 q.1) left_mem_uIcc right_mem_uIcc
    have hgeq : g q.1 - g p.1 = F q - F (p.1, q.2) - (q.1 - p.1) * Fx p := by simp only [g]; ring
    rwa [hgeq] at hmvt
  have hsplit : F q - F p -
      (Fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p) =
      (F q - F (p.1, q.2) - (q.1 - p.1) * Fx p) + (F (p.1, q.2) - F p - (q.2 - p.2) * Ft p) := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
  rw [hsplit]
  have hle1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := norm_fst_le (q - p)
  have hle2 : ‖q.2 - p.2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
  nlinarith [norm_add_le (F q - F (p.1, q.2) - (q.1 - p.1) * Fx p)
    (F (p.1, q.2) - F p - (q.2 - p.2) * Ft p)]

private lemma contDiffOn_succ_of_partials {F Fx Ft : ℝ × ℝ → ℝ} {s : Set ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s)
    (hFx_deriv : ∀ p ∈ univ ×ˢ s, HasDerivAt (fun y ↦ F (y, p.2)) (Fx p) p.1)
    (hFt_deriv : ∀ p ∈ univ ×ˢ s, HasDerivWithinAt (fun τ ↦ F (p.1, τ)) (Ft p) s p.2)
    (hFx : ContDiffOn ℝ n Fx (univ ×ˢ s)) (hFt : ContDiffOn ℝ n Ft (univ ×ˢ s)) :
    ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) F (univ ×ˢ s) := by
  have hS : UniqueDiffOn ℝ (univ ×ˢ s) := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod hs
  rw [contDiffOn_succ_iff_fderivWithin hS]
  have hfd : ∀ p ∈ univ ×ˢ s, HasFDerivWithinAt F
      (Fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (univ ×ˢ s) p := fun p hp ↦
    hasFDerivWithinAt_of_partials hFx_deriv (hFt_deriv p hp) (hFx.continuousOn p hp)
  refine ⟨fun p hp ↦ (hfd p hp).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  have hc1 : ContDiffOn ℝ n (fun _ : ℝ × ℝ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ) (univ ×ˢ s) :=
    contDiffOn_const
  have hc2 : ContDiffOn ℝ n (fun _ : ℝ × ℝ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ) (univ ×ˢ s) :=
    contDiffOn_const
  exact ((hFx.smul hc1).add (hFt.smul hc2)).congr fun p hp ↦ (hfd p hp).fderivWithin (hS p hp)

private lemma hasDerivAt_freeWave1D_t_time {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (x t : ℝ) :
    HasDerivAt (fun s ↦ freeWave1D_t f g x s) (freeWave1D_tt f g x t) t := by
  have hf' := hf.differentiable_deriv_two
  have hg' := hg.differentiable one_ne_zero
  rw [show (fun s ↦ freeWave1D_t f g x s) = fun s ↦
      (deriv f (x + s) - deriv f (x - s) + g (x + s) + g (x - s)) / 2 from
    funext fun s ↦ freeWave1D_t_def f g x s, freeWave1D_tt_def]
  exact ((((((hf' _).hasDerivAt.comp_const_add x t).fun_sub
    ((hf' _).hasDerivAt.comp_const_sub x t)).fun_add
    ((hg' _).hasDerivAt.comp_const_add x t)).fun_add
    ((hg' _).hasDerivAt.comp_const_sub x t)).div_const 2).congr_deriv (by ring)

private lemma hasDerivAt_freeWave1D_x_space {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (x t : ℝ) :
    HasDerivAt (fun y ↦ freeWave1D_x f g y t) (freeWave1D_xx f g x t) x := by
  have hf' := hf.differentiable_deriv_two
  have hg' := hg.differentiable one_ne_zero
  rw [show (fun y ↦ freeWave1D_x f g y t) = fun y ↦
      (deriv f (y + t) + deriv f (y - t) + g (y + t) - g (y - t)) / 2 from
    funext fun y ↦ freeWave1D_x_def f g y t, freeWave1D_xx_def, freeWave1D_tt_def]
  exact ((((((hf' _).hasDerivAt.comp_add_const x t).fun_add
    ((hf' _).hasDerivAt.comp_sub_const x t)).fun_add
    ((hg' _).hasDerivAt.comp_add_const x t)).fun_sub
    ((hg' _).hasDerivAt.comp_sub_const x t)).div_const 2).congr_deriv (by ring)

private lemma abs_gt_add_sub {R x t : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|) :
    R < |x + t| ∧ R < |x - t| := by
  refine ⟨?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub x (-t)
    rw [sub_neg_eq_add, abs_neg, abs_of_nonneg ht] at this; linarith
  · have := abs_sub_abs_le_abs_sub x t; rw [abs_of_nonneg ht] at this; linarith

/-- The free wave solution $u^0(x,t)$ vanishes outside the forward light cone $|x| \le t + R$. -/
theorem freeWave1D_eq_zero_of_abs_gt {f g : ℝ → ℝ} {R x t : ℝ}
    (hfg : HasCompactInitialData f g R) (ht : 0 ≤ t) (hx : t + R < |x|) :
    freeWave1D f g x t = 0 := by
  obtain ⟨hplus, hminus⟩ := abs_gt_add_sub ht hx
  have hint : ∫ y in (x - t)..(x + t), g y = 0 := by
    refine intervalIntegral_eq_zero_of_eq_zero fun y hy ↦ hfg.g_eq_zero_of_abs_gt ?_
    rw [uIcc_of_le (by linarith)] at hy
    have hxy : |x - y| ≤ t := abs_sub_le_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith [abs_sub_abs_le_abs_sub x y]
  rw [freeWave1D_eq, hfg.f_eq_zero_of_abs_gt hplus, hfg.f_eq_zero_of_abs_gt hminus, hint]; ring

/-- The spatial derivative $u^0_x(x,t)$ of the free wave solution vanishes outside
$|x| \le t + R$. -/
theorem freeWave1D_x_eq_zero_of_abs_gt {f g : ℝ → ℝ} {R x t : ℝ}
    (hfg : HasCompactInitialData f g R) (ht : 0 ≤ t) (hx : t + R < |x|) :
    freeWave1D_x f g x t = 0 := by
  obtain ⟨hplus, hminus⟩ := abs_gt_add_sub ht hx
  rw [freeWave1D_x_def, hfg.deriv_f_eq_zero_of_abs_gt hplus, hfg.deriv_f_eq_zero_of_abs_gt hminus,
    hfg.g_eq_zero_of_abs_gt hplus, hfg.g_eq_zero_of_abs_gt hminus]
  ring

private noncomputable def charInt (σ : ℝ) (K : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, K (x + σ * (t - s)) s

private lemma duhamelWave1DDeriv_eq_charInt (a : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelWave1DDeriv a v x t =
      (charInt 1 (fun y s ↦ v y s * japaneseWeight (-a) y) x t +
        charInt (-1) (fun y s ↦ v y s * japaneseWeight (-a) y) x t) / 2 := by
  simp only [duhamelWave1DDeriv_def, charInt,
    show ∀ s, x + (1 : ℝ) * (t - s) = x + t - s by intro s; ring,
    show ∀ s, x + (-1 : ℝ) * (t - s) = x - t + s by intro s; ring]; ring

private lemma duhamelWave1DConjDeriv_eq_charInt (a : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelWave1DConjDeriv a v x t =
      (charInt 1 (fun y s ↦ v y s * japaneseWeight (-a) y) x t -
        charInt (-1) (fun y s ↦ v y s * japaneseWeight (-a) y) x t) / 2 := by
  simp only [duhamelWave1DConjDeriv_def, charInt,
    show ∀ s, x + (1 : ℝ) * (t - s) = x + t - s by intro s; ring,
    show ∀ s, x + (-1 : ℝ) * (t - s) = x - t + s by intro s; ring]; ring

private lemma continuousOn_charInt {σ T : ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (univ ×ˢ Icc 0 T)) :
    ContinuousOn (Function.uncurry (charInt σ K)) (univ ×ˢ Icc 0 T) := by
  rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
  set B : Set (ℝ × ℝ) := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc 0 T
  have hF : ContinuousOn (Function.uncurry fun p : ℝ × ℝ ↦ fun θ : ℝ ↦
      K (p.1 + σ * (p.2 - p.2 * θ)) (p.2 * θ)) (B ×ˢ Icc (0 : ℝ) 1) :=
    hK.comp (Continuous.continuousOn (f := fun q : (ℝ × ℝ) × ℝ ↦
        (q.1.1 + σ * (q.1.2 - q.1.2 * q.2), q.1.2 * q.2)) (by fun_prop))
      fun q hq ↦ ⟨mem_univ _, mul_nonneg hq.1.2.1 hq.2.1,
        (mul_le_of_le_one_right hq.1.2.1 hq.2.2).trans hq.1.2.2⟩
  have hcont := continuousOn_snd.mul
    (continuousOn_integral_zero_one (isCompact_Icc.prod isCompact_Icc) hF)
  have heq : EqOn (Function.uncurry (charInt σ K))
      (fun p : ℝ × ℝ ↦ p.2 * ∫ θ in (0 : ℝ)..1, K (p.1 + σ * (p.2 - p.2 * θ)) (p.2 * θ)) B :=
    fun ⟨x, t⟩ _ ↦ by
      simpa [charInt, smul_eq_mul] using (intervalIntegral.smul_integral_comp_mul_left
        (f := fun s ↦ K (x + σ * (t - s)) s) (a := 0) (b := 1) t).symm
  have hB_mem : B ∈ 𝓝[univ ×ˢ Icc 0 T] (x₀, t₀) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mem_prod (Icc_mem_nhds (by linarith) (by linarith)) self_mem_nhdsWithin
  exact ((hcont.congr heq) (x₀, t₀) ⟨⟨by linarith, by linarith⟩, ht₀⟩).mono_of_mem_nhdsWithin hB_mem

private lemma hasDerivAt_charInt_space {σ T : ℝ} {K Kx : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (univ ×ˢ Icc 0 T))
    (hKx : ContinuousOn (Function.uncurry Kx) (univ ×ˢ Icc 0 T))
    (hderiv : ∀ y, ∀ s ∈ Icc 0 T, HasDerivAt (fun z ↦ K z s) (Kx y s) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun y ↦ charInt σ K y t) (charInt σ Kx x t) x := by
  have hF : ContinuousOn (Function.uncurry fun s y ↦ K (y + σ * (t - s)) s)
      (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
    hK.comp (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (p.2 + σ * (t - p.1), p.1))
      (by fun_prop)) fun p hp ↦ ⟨mem_univ _, hp.1⟩
  have hFy : ContinuousOn (Function.uncurry fun s y ↦ Kx (y + σ * (t - s)) s)
      (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
    hKx.comp (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (p.2 + σ * (t - p.1), p.1))
      (by fun_prop)) fun p hp ↦ ⟨mem_univ _, hp.1⟩
  simpa [charInt] using intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (s := fun _ ↦ t) (s' := 0) (A := 0) (B := T) (δ := 1) (a := 0) (t₀ := x) one_pos hF hFy
    (fun s hs y _ ↦ by simpa using (hderiv (y + σ * (t - s)) s hs).comp_add_const y (σ * (t - s)))
    ⟨le_rfl, ht.1.trans ht.2⟩ (Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const x t)

private lemma hasDerivWithinAt_charInt_time {σ T : ℝ} {K Kx : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (univ ×ˢ Icc 0 T))
    (hKx : ContinuousOn (Function.uncurry Kx) (univ ×ˢ Icc 0 T))
    (hderiv : ∀ y, ∀ s ∈ Icc 0 T, HasDerivAt (fun z ↦ K z s) (Kx y s) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ charInt σ K x τ) (K x t + σ * charInt σ Kx x t) (Icc 0 T) t := by
  have hF : ContinuousOn (Function.uncurry fun s τ ↦ K (x + σ * (τ - s)) s)
      (Icc 0 T ×ˢ Icc 0 T) :=
    hK.comp (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (x + σ * (p.2 - p.1), p.1))
      (by fun_prop)) fun p hp ↦ ⟨mem_univ _, hp.1⟩
  have hFt : ContinuousOn (Function.uncurry fun s τ ↦ σ * Kx (x + σ * (τ - s)) s)
      (Icc 0 T ×ˢ Icc 0 T) :=
    continuousOn_const.mul
      (hKx.comp (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (x + σ * (p.2 - p.1), p.1))
        (by fun_prop)) fun p hp ↦ ⟨mem_univ _, hp.1⟩)
  have hd : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ K (x + σ * (r - s)) s) (σ * Kx (x + σ * (τ - s)) s)
        (Icc 0 T) τ := fun s hs τ _ ↦ by
    have hlin : HasDerivAt (fun r ↦ x + σ * (r - s)) σ τ := by
      simpa using (((hasDerivAt_id τ).sub_const s).const_mul σ).const_add x
    have hc := ((hderiv (x + σ * (τ - s)) s hs).comp τ hlin).congr_deriv (mul_comm _ _)
    exact hc.hasDerivWithinAt
  refine (intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn hF hFt hd
    ⟨le_rfl, ht.1.trans ht.2⟩ ht eventually_mem_nhdsWithin
    (hasDerivWithinAt_id t (Icc 0 T))).congr_deriv ?_
  simp only [charInt, sub_self, mul_zero, add_zero, mul_one, intervalIntegral.integral_const_mul]

private lemma contDiffOn_one_charInt {σ T : ℝ} {K Kx : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hK : ContinuousOn (Function.uncurry K) (univ ×ˢ Icc 0 T))
    (hKx : ContinuousOn (Function.uncurry Kx) (univ ×ˢ Icc 0 T))
    (hderiv : ∀ y, ∀ s ∈ Icc 0 T, HasDerivAt (fun z ↦ K z s) (Kx y s) y) :
    ContDiffOn ℝ 1 (Function.uncurry (charInt σ K)) (univ ×ˢ Icc 0 T) := by
  simpa using contDiffOn_succ_of_partials (n := 0) (uniqueDiffOn_Icc hT)
    (F := Function.uncurry (charInt σ K)) (Fx := Function.uncurry (charInt σ Kx))
    (Ft := fun p ↦ K p.1 p.2 + σ * charInt σ Kx p.1 p.2)
    (fun p hp ↦ hasDerivAt_charInt_space hK hKx hderiv p.1 hp.2)
    (fun p hp ↦ hasDerivWithinAt_charInt_time hK hKx hderiv p.1 hp.2)
    (contDiffOn_zero.mpr (continuousOn_charInt hKx))
    (contDiffOn_zero.mpr (hK.add (continuousOn_const.mul (continuousOn_charInt hKx))))

/-! ### Leibniz differentiation of `duhamelWave1D` -/

/-- Spatial derivative of the 1D Duhamel operator $L_a(v)(x,t)$:
$\partial_x L_a(v)(x,t) = \overline{L_a'}(v)(x,t)$. -/
theorem hasDerivAt_duhamelWave1D_space {a t : ℝ} {v : ℝ → ℝ → ℝ} (ht : 0 ≤ t)
    (hv : ContinuousOn (Function.uncurry v) (univ ×ˢ Icc 0 t)) (x : ℝ) :
    HasDerivAt (fun y ↦ duhamelWave1D a v y t) (duhamelWave1DConjDeriv a v x t) x := by
  set H : ℝ → ℝ → ℝ := fun z s ↦ v z s * japaneseWeight (-a) z
  have hH : ContinuousOn (Function.uncurry H) (univ ×ˢ Icc 0 t) :=
    hv.mul ((continuous_japaneseWeight (-a)).comp continuous_fst).continuousOn
  have hF : ContinuousOn (Function.uncurry fun s y ↦ ∫ z in (y - t + s)..(y + t - s), H z s)
      (Icc 0 t ×ˢ Icc (x - 1) (x + 1)) :=
    continuousOn_moving_integral (isCompact_Icc.prod isCompact_Icc) hH
      (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ p.2 - t + p.1) (by fun_prop))
      (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ p.2 + t - p.1) (by fun_prop))
      continuousOn_fst (fun (_ : ℝ × ℝ) (hp : _ ∈ Icc 0 t ×ˢ Icc (x - 1) (x + 1)) ↦ hp.1)
  have hFy : ContinuousOn (Function.uncurry fun s y ↦ H (y + t - s) s - H (y - t + s) s)
      (Icc 0 t ×ˢ Icc (x - 1) (x + 1)) :=
    (hH.comp (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (p.2 + t - p.1, p.1)) (by fun_prop))
      fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 t ×ˢ Icc (x - 1) (x + 1)) ↦ ⟨mem_univ _, hp.1⟩).sub
    (hH.comp (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (p.2 - t + p.1, p.1)) (by fun_prop))
      fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 t ×ˢ Icc (x - 1) (x + 1)) ↦ ⟨mem_univ _, hp.1⟩)
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (s := fun _ ↦ t) (s' := 0) (A := 0) (B := t) (δ := 1) (a := 0) (t₀ := x) one_pos hF hFy
    (fun s hs y _ ↦ by
      simpa using hasDerivAt_endpoints
        (continuousOn_univ.mp (intervalIntegral.continuousOn_slice_left hH hs))
        (((hasDerivAt_id y).sub_const t).add_const s)
        (((hasDerivAt_id y).add_const t).sub_const s))
    ⟨le_rfl, ht⟩ (Eventually.of_forall fun _ ↦ ⟨ht, le_rfl⟩) (hasDerivAt_const x t)
  rw [show (fun y ↦ duhamelWave1D a v y t) =
      fun y ↦ (∫ s in (0 : ℝ)..t, ∫ z in (y - t + s)..(y + t - s), H z s) / 2 from
    funext fun y ↦ duhamelWave1D_def a v y t, duhamelWave1DConjDeriv_def]
  have hint1 : IntervalIntegrable (fun s ↦ H (x + t - s) s) volume 0 t :=
    ((hH.comp (Continuous.continuousOn (f := fun s ↦ (x + t - s, s)) (by fun_prop))
      fun s hs ↦ ⟨mem_univ _, hs⟩).mono (by rw [uIcc_of_le ht])).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ H (x - t + s) s) volume 0 t :=
    ((hH.comp (Continuous.continuousOn (f := fun s ↦ (x - t + s, s)) (by fun_prop))
      fun s hs ↦ ⟨mem_univ _, hs⟩).mono (by rw [uIcc_of_le ht])).intervalIntegrable
  refine (hleib.div_const 2).congr_deriv ?_
  rw [mul_zero, zero_add, integral_sub hint1 hint2]; ring

/-- Relative temporal derivative of the 1D Duhamel operator $L_a(v)(x,t)$ within $[0, T]$:
$\partial_t L_a(v)(x,t) = L_a'(v)(x,t)$. -/
theorem hasDerivWithinAt_duhamelWave1D_time {a T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (univ ×ˢ Icc 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ duhamelWave1D a v x s) (duhamelWave1DDeriv a v x t) (Icc 0 T) t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  set H : ℝ → ℝ → ℝ := fun z s ↦ v z s * japaneseWeight (-a) z
  have hH : ContinuousOn (Function.uncurry H) (univ ×ˢ Icc 0 T) :=
    hv.mul ((continuous_japaneseWeight (-a)).comp continuous_fst).continuousOn
  have hF : ContinuousOn (Function.uncurry fun s τ ↦ ∫ z in (x - τ + s)..(x + τ - s), H z s)
      (Icc 0 T ×ˢ Icc 0 T) :=
    continuousOn_moving_integral (isCompact_Icc.prod isCompact_Icc) hH
      (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ x - p.2 + p.1) (by fun_prop))
      (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ x + p.2 - p.1) (by fun_prop))
      continuousOn_fst (fun (_ : ℝ × ℝ) (hp : _ ∈ Icc 0 T ×ˢ Icc 0 T) ↦ hp.1)
  have hFt : ContinuousOn (Function.uncurry fun s τ ↦ H (x + τ - s) s + H (x - τ + s) s)
      (Icc 0 T ×ˢ Icc 0 T) :=
    (hH.comp (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (x + p.2 - p.1, p.1)) (by fun_prop))
      fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 T ×ˢ Icc 0 T) ↦ ⟨mem_univ _, hp.1⟩).add
    (hH.comp (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (x - p.2 + p.1, p.1)) (by fun_prop))
      fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 T ×ˢ Icc 0 T) ↦ ⟨mem_univ _, hp.1⟩)
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn hF hFt
    (fun s hs τ _ ↦ ((hasDerivAt_endpoints
      (continuousOn_univ.mp (intervalIntegral.continuousOn_slice_left hH hs))
      (((hasDerivAt_id τ).const_sub x).add_const s)
      (((hasDerivAt_id τ).const_add x).sub_const s)).congr_deriv
        (by simp only [id_eq]; ring)).hasDerivWithinAt)
    ⟨le_rfl, hT⟩ ht eventually_mem_nhdsWithin (hasDerivWithinAt_id t (Icc 0 T))
  rw [show (fun τ ↦ duhamelWave1D a v x τ) =
      fun τ ↦ (∫ s in (0 : ℝ)..τ, ∫ z in (x - τ + s)..(x + τ - s), H z s) / 2 from
    funext fun τ ↦ duhamelWave1D_def a v x τ, duhamelWave1DDeriv_def]
  have hint1 : IntervalIntegrable (fun s ↦ H (x + t - s) s) volume 0 t :=
    ((hH.comp (Continuous.continuousOn (f := fun s ↦ (x + t - s, s)) (by fun_prop))
      fun s hs ↦ ⟨mem_univ _, hs⟩).mono (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ H (x - t + s) s) volume 0 t :=
    ((hH.comp (Continuous.continuousOn (f := fun s ↦ (x - t + s, s)) (by fun_prop))
      fun s hs ↦ ⟨mem_univ _, hs⟩).mono (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht)).intervalIntegrable
  refine (hleib.div_const 2).congr_deriv ?_
  rw [show x - t + t = x by ring, show x + t - t = x by ring, integral_same, zero_mul, zero_add,
    integral_add hint1 hint2]; ring

/-- Two-sided temporal derivative of the 1D Duhamel operator $L_a(v)(x,t)$ for $t \in (0, T)$:
$\partial_t L_a(v)(x,t) = L_a'(v)(x,t)$. -/
theorem hasDerivAt_duhamelWave1D_time {a T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (univ ×ˢ Ico 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ duhamelWave1D a v x s) (duhamelWave1DDeriv a v x t) t := by
  set T₀ : ℝ := (t + T) / 2
  have hsub : Icc 0 T₀ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, by dsimp [T₀] at hs; linarith [ht.2, hs.2]⟩
  exact (hasDerivWithinAt_duhamelWave1D_time (a := a)
    (hv.mono (prod_mono Subset.rfl hsub)) x ⟨ht.1.le, by dsimp [T₀]; linarith [ht.2]⟩).hasDerivAt
    (Icc_mem_nhds ht.1 (by dsimp [T₀]; linarith [ht.2]))

/-! ### d'Alembert representation and first derivatives of classical solutions -/

private lemma hasDerivAt_slice_x {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {s : Set ℝ} {y t : ℝ}
    (hF : HasFDerivWithinAt F L (univ ×ˢ s) (y, t)) (ht : t ∈ s) :
    HasDerivAt (fun z ↦ F (z, t)) (L (1, 0)) y := by
  have hg : HasDerivWithinAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) univ y :=
    (TauCeti.hasDerivAt_prodMk_left y t).hasDerivWithinAt
  have hm : MapsTo (fun z : ℝ ↦ (z, t)) univ (univ ×ˢ s) := fun z _ ↦ ⟨mem_univ z, ht⟩
  exact hasDerivWithinAt_univ.mp (hF.comp_hasDerivWithinAt y hg hm)

private lemma classicalSolution_deriv_props {p a ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution p a ε T f g u) (hT : 0 < T) :
    let S : Set (ℝ × ℝ) := univ ×ˢ Ico 0 T
    let D₁ := fderivWithin ℝ (Function.uncurry u) S
    let D₂ := fderivWithin ℝ D₁ S
    ContinuousOn D₁ S ∧ ContinuousOn D₂ S ∧
    (∀ y, ∀ s ∈ Ico 0 T,
      HasDerivAt (fun z ↦ u z s) (D₁ (y, s) (1, 0)) y ∧
      deriv (fun z ↦ u z s) y = D₁ (y, s) (1, 0)) ∧
    (∀ y, D₁ (y, 0) (0, 1) = ε * g y) ∧
    (∀ y, ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun r ↦ D₁ (y, r) (0, 1)) (D₂ (y, s) (0, 1) (0, 1)) s ∧
      HasDerivAt (fun z ↦ D₁ (z, s) (1, 0)) (D₂ (y, s) (1, 0) (1, 0)) y ∧
      D₂ (y, s) (0, 1) (0, 1) - D₂ (y, s) (1, 0) (1, 0) =
        |deriv (fun z ↦ u z s) y| ^ p * japaneseWeight (-a) y) := by
  intro S D₁ D₂
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)
  have hD₁_c1 : ContDiffOn ℝ 1 D₁ S := hu.contDiffOn_u.fderivWithin hS (by norm_num)
  have hU_fd : ∀ q ∈ S, HasFDerivWithinAt (Function.uncurry u) (D₁ q) S q := fun q hq ↦
    (hu.contDiffOn_u.differentiableOn (by norm_num) q hq).hasFDerivWithinAt
  have hD₁_fd : ∀ q ∈ S, HasFDerivWithinAt D₁ (D₂ q) S q := fun q hq ↦
    (hD₁_c1.differentiableOn one_ne_zero q hq).hasFDerivWithinAt
  have hux : ∀ y, ∀ s ∈ Ico 0 T,
      HasDerivAt (fun z ↦ u z s) (D₁ (y, s) (1, 0)) y ∧
      deriv (fun z ↦ u z s) y = D₁ (y, s) (1, 0) := fun y s hs ↦ by
    have hda := hasDerivAt_slice_x (hU_fd (y, s) ⟨mem_univ y, hs⟩) hs; exact ⟨hda, hda.deriv⟩
  have hut0 : ∀ y, D₁ (y, 0) (0, 1) = ε * g y := fun y ↦ by
    have h1 : HasDerivWithinAt (fun r ↦ u y r) (D₁ (y, 0) (0, 1)) (Ico 0 T) 0 :=
      (hU_fd (y, 0) ⟨mem_univ y, ⟨le_rfl, hT⟩⟩).comp_hasDerivWithinAt 0
        ((TauCeti.hasDerivAt_prodMk_right y 0).hasDerivWithinAt (s := Ico 0 T))
        fun r hr ↦ ⟨mem_univ y, hr⟩
    have huniq := uniqueDiffOn_Ico 0 T 0 ⟨le_rfl, hT⟩
    rw [← h1.derivWithin huniq, ((hu.init_ut y).mono Ico_subset_Ici_self).derivWithin huniq]
  refine ⟨hD₁_c1.continuousOn, hD₁_c1.continuousOn_fderivWithin hS le_rfl, hux, hut0,
    fun y s hs ↦ ?_⟩
  have hS_nhds : ∀ r ∈ Ioo 0 T, S ∈ 𝓝 (y, r) := fun r hr ↦
    Filter.mem_of_superset (isOpen_univ.prod isOpen_Ioo |>.mem_nhds ⟨mem_univ y, hr⟩)
      (prod_mono Subset.rfl Ioo_subset_Ico_self)
  have hD₁_da := (hD₁_fd (y, s) ⟨mem_univ y, Ioo_subset_Ico_self hs⟩).hasFDerivAt (hS_nhds s hs)
  have hut_s : ∀ r ∈ Ioo 0 T, HasDerivAt (fun τ ↦ u y τ) (D₁ (y, r) (0, 1)) r := fun r hr ↦
    ((hU_fd (y, r) ⟨mem_univ y, Ioo_subset_Ico_self hr⟩).hasFDerivAt
      (hS_nhds r hr)).comp_hasDerivAt r (TauCeti.hasDerivAt_prodMk_right y r)
  have hutt_da : HasDerivAt (fun r ↦ D₁ (y, r) (0, 1)) (D₂ (y, s) (0, 1) (0, 1)) s :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt s
      (hD₁_da.comp_hasDerivAt s (TauCeti.hasDerivAt_prodMk_right y s))
  have huxx_da : HasDerivAt (fun z ↦ D₁ (z, s) (1, 0)) (D₂ (y, s) (1, 0) (1, 0)) y :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt y
      (hD₁_da.comp_hasDerivAt y (TauCeti.hasDerivAt_prodMk_left y s))
  have hutt_eq : D₂ (y, s) (0, 1) (0, 1) = deriv (fun r ↦ deriv (fun τ ↦ u y τ) r) s := by
    have hev : (fun r ↦ deriv (fun τ ↦ u y τ) r) =ᶠ[𝓝 s] fun r ↦ D₁ (y, r) (0, 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr; exact (hut_s r hr).deriv
    rw [hev.deriv_eq, hutt_da.deriv]
  have huxx_eq : D₂ (y, s) (1, 0) (1, 0) = deriv (fun z ↦ deriv (fun w ↦ u w s) z) y := by
    rw [show (fun z ↦ deriv (fun w ↦ u w s) z) = fun z ↦ D₁ (z, s) (1, 0) from
      funext fun z ↦ (hux z s (Ioo_subset_Ico_self hs)).2, huxx_da.deriv]
  exact ⟨hutt_da, huxx_da, by rw [hutt_eq, huxx_eq]; exact hu.pde y s hs⟩

/-- d'Alembert–Duhamel integral representation: every classical $C^2$
solution of $u_{tt} - u_{xx} = |u_x|^p \langle x \rangle^{-a}$ on $\mathbb{R} \times [0, T)$
satisfies $u(x, t) = \varepsilon u^0(x, t) + L_a(|u_x|^p)(x, t)$. -/
theorem isClassicalSolution_eq_dAlembert {p a ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution p a ε T f g u) (x : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    u x t = ε * freeWave1D f g x t +
      duhamelWave1D a (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hu.init_u]
  set S : Set (ℝ × ℝ) := univ ×ˢ Ico 0 T
  set D₁ := fderivWithin ℝ (Function.uncurry u) S
  set D₂ := fderivWithin ℝ D₁ S
  obtain ⟨hD₁_cont, hD₂_cont, _, hut0, hinner⟩ :=
    classicalSolution_deriv_props hu (ht_pos.trans ht.2)
  set ut : ℝ → ℝ → ℝ := fun y s ↦ D₁ (y, s) (0, 1)
  set utt : ℝ → ℝ → ℝ := fun y s ↦ D₂ (y, s) (0, 1) (0, 1)
  set uxx : ℝ → ℝ → ℝ := fun y s ↦ D₂ (y, s) (1, 0) (1, 0)
  have hut_cont : ContinuousOn (Function.uncurry ut) S := hD₁_cont.clm_apply continuousOn_const
  have hutt_cont : ContinuousOn (Function.uncurry utt) S :=
    (hD₂_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  have huxx_cont : ContinuousOn (Function.uncurry uxx) S :=
    (hD₂_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  set Φ : ℝ → ℝ := fun s ↦
    (u (x + t - s) s + u (x - t + s) s) / 2 + (∫ y in (x - t + s)..(x + t - s), ut y s) / 2
  set Ψ : ℝ → ℝ := fun s ↦ (∫ y in (x - t + s)..(x + t - s), (utt y s - uxx y s)) / 2
  have hIcc_sub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hΦ_cont : ContinuousOn Φ (Icc 0 t) :=
    (((hu.contDiffOn_u.continuousOn.comp
      (Continuous.continuousOn (f := fun s ↦ (x + t - s, s)) (by fun_prop))
      fun s hs ↦ ⟨mem_univ _, hIcc_sub hs⟩).add
      (hu.contDiffOn_u.continuousOn.comp
      (Continuous.continuousOn (f := fun s ↦ (x - t + s, s)) (by fun_prop))
      fun s hs ↦ ⟨mem_univ _, hIcc_sub hs⟩)).div_const 2).add
      ((continuousOn_moving_integral isCompact_Icc hut_cont
        (Continuous.continuousOn (f := fun s ↦ x - t + s) (by fun_prop))
        (Continuous.continuousOn (f := fun s ↦ x + t - s) (by fun_prop))
        continuousOn_id hIcc_sub).div_const 2)
  have hΨ_cont : ContinuousOn Ψ (Icc 0 t) :=
    (continuousOn_moving_integral (H := fun y s ↦ utt y s - uxx y s) isCompact_Icc
      (show ContinuousOn (Function.uncurry fun y s ↦ utt y s - uxx y s) S from
        hutt_cont.sub huxx_cont)
      (Continuous.continuousOn (f := fun s ↦ x - t + s) (by fun_prop))
      (Continuous.continuousOn (f := fun s ↦ x + t - s) (by fun_prop))
      continuousOn_id hIcc_sub).div_const 2
  have hΦ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt Φ (Ψ s) s := fun s hs ↦ by
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hU_da : ∀ y : ℝ, HasFDerivAt (Function.uncurry u) (D₁ (y, s)) (y, s) := fun y ↦
      (hu.contDiffOn_u.differentiableOn (by norm_num) (y, s)
        ⟨mem_univ y, Ioo_subset_Ico_self hsT⟩).hasFDerivWithinAt.hasFDerivAt
        (Filter.mem_of_superset (isOpen_univ.prod isOpen_Ioo |>.mem_nhds ⟨mem_univ y, hsT⟩)
          (prod_mono Subset.rfl Ioo_subset_Ico_self))
    have h1 : HasDerivAt (fun r ↦ u (x + t - r) r)
        (-D₁ (x + t - s, s) (1, 0) + ut (x + t - s) s) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ (x + t - r, r)) ((-1 : ℝ), (1 : ℝ)) s :=
        ((hasDerivAt_id s).const_sub (x + t)).prodMk (hasDerivAt_id s)
      refine ((hU_da (x + t - s)).comp_hasDerivAt (f := fun r : ℝ ↦ (x + t - r, r)) s
        hlin).congr_deriv ?_
      rw [show ((-1 : ℝ), (1 : ℝ)) = (-1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by
        ext <;> simp, map_add, map_smul]; simp [ut]
    have h2 : HasDerivAt (fun r ↦ u (x - t + r) r)
        (D₁ (x - t + s, s) (1, 0) + ut (x - t + s) s) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ (x - t + r, r)) ((1 : ℝ), (1 : ℝ)) s :=
        ((hasDerivAt_id s).const_add (x - t)).prodMk (hasDerivAt_id s)
      refine ((hU_da (x - t + s)).comp_hasDerivAt (f := fun r : ℝ ↦ (x - t + r, r)) s
        hlin).congr_deriv ?_
      rw [show ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add]
    set δ : ℝ := min s (t - s) / 2
    have hδ_sub : Icc (s - δ) (s + δ) ⊆ Ioo 0 T := fun r hr ↦ by
      have h1' : δ ≤ s / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have h2' : δ ≤ (t - s) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2, ht.2]⟩
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (F := ut) (Ft := utt) (r := fun r ↦ x - t + r) (s := fun r ↦ x + t - r)
      (A := x - t) (B := x + t) (δ := δ) (t₀ := s)
      (by dsimp [δ]; linarith [lt_min hs.1 (sub_pos.mpr hs.2)])
      (hut_cont.mono (prod_mono (subset_univ _) (hδ_sub.trans Ioo_subset_Ico_self)))
      (hutt_cont.mono (prod_mono (subset_univ _) (hδ_sub.trans Ioo_subset_Ico_self)))
      (fun y _ r hr ↦ (hinner y r (hδ_sub hr)).1)
      (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
        ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
        ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      ((hasDerivAt_id s).const_add (x - t)) ((hasDerivAt_id s).const_sub (x + t))
    have hftc_x : ∫ y in (x - t + s)..(x + t - s), uxx y s =
        D₁ (x + t - s, s) (1, 0) - D₁ (x - t + s, s) (1, 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ (hinner y s hsT).2.1)
        ((intervalIntegral.continuousOn_slice_left huxx_cont (Ioo_subset_Ico_self hsT)).mono
          (subset_univ _)).intervalIntegrable
    refine (((h1.fun_add h2).div_const 2).fun_add (hleib.div_const 2)).congr_deriv ?_
    dsimp only [Ψ]
    rw [integral_sub
      ((intervalIntegral.continuousOn_slice_left hutt_cont (Ioo_subset_Ico_self hsT)).mono
        (subset_univ _)).intervalIntegrable
      ((intervalIntegral.continuousOn_slice_left huxx_cont (Ioo_subset_Ico_self hsT)).mono
        (subset_univ _)).intervalIntegrable, hftc_x]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hΦ_cont hΦ_deriv
    ((hΨ_cont.mono (by rw [uIcc_of_le ht_pos.le])).intervalIntegrable)
  have hΦ0 : Φ 0 = ε * freeWave1D f g x t := by
    simp only [Φ, ut, D₁, S, sub_zero, add_zero, hu.init_u, hut0, freeWave1D_eq]
    rw [intervalIntegral.integral_const_mul]; ring
  have hΨ_eq : ∫ s in (0 : ℝ)..t, Ψ s =
      duhamelWave1D a (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x t := by
    rw [duhamelWave1D_def, ← intervalIntegral.integral_div]
    refine integral_congr_Ioo ht_pos.le fun s hs ↦ ?_
    dsimp only [Ψ]; congr 1
    exact intervalIntegral.integral_congr fun y _ ↦ (hinner y s ⟨hs.1, hs.2.trans ht.2⟩).2.2
  linarith [hFTC, show Φ t = u x t by simp [Φ], hΦ0, hΨ_eq]

private lemma classicalSolution_source_reg {p a ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution p a ε T f g u) (hT : 0 < T) :
    (∃ v' : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry v') (univ ×ˢ Ico 0 T) ∧
      (∀ y, ∀ s ∈ Ioo 0 T, v' y s * japaneseWeight (-a) y =
        |deriv (fun z ↦ u z s) y| ^ p * japaneseWeight (-a) y) ∧
      (∀ y, ∀ s ∈ Ico 0 T, u y s = ε * freeWave1D f g y s + duhamelWave1D a v' y s)) ∧
    (ε ≠ 0 → Differentiable ℝ f ∧ Continuous g) := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Ico 0 T
  set D₁ := fderivWithin ℝ (Function.uncurry u) S
  set D₂ := fderivWithin ℝ D₁ S
  obtain ⟨hD₁_cont, hD₂_cont, hux, hut0, hinner⟩ := classicalSolution_deriv_props hu hT
  set v' : ℝ → ℝ → ℝ :=
    fun y s ↦ (D₂ (y, s) (0, 1) (0, 1) - D₂ (y, s) (1, 0) (1, 0)) * japaneseWeight a y
  have hv'_eq : ∀ y, ∀ s ∈ Ioo 0 T, v' y s * japaneseWeight (-a) y =
      |deriv (fun z ↦ u z s) y| ^ p * japaneseWeight (-a) y := fun y s hs ↦ by
    dsimp only [v']
    conv_lhs => rw [mul_assoc, japaneseWeight_neg_exp,
      mul_inv_cancel₀ (japaneseWeight_pos a y).ne', mul_one]
    exact (hinner y s hs).2.2
  refine ⟨⟨v', (((hD₂_cont.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((hD₂_cont.clm_apply continuousOn_const).clm_apply continuousOn_const)).mul
      ((continuous_japaneseWeight a).comp continuous_fst).continuousOn, hv'_eq, fun y s hs ↦ ?_⟩,
    fun hε ↦ ⟨fun y ↦ ?_, ?_⟩⟩
  · rw [isClassicalSolution_eq_dAlembert hu y hs, duhamelWave1D_def, duhamelWave1D_def]
    congr 2
    exact integral_congr_Ioo hs.1 fun r hr ↦
      intervalIntegral.integral_congr fun z _ ↦ (hv'_eq z r ⟨hr.1, hr.2.trans hs.2⟩).symm
  · rw [show f = fun z ↦ ε⁻¹ * u z 0 from funext fun z ↦ by rw [hu.init_u, inv_mul_cancel_left₀ hε]]
    exact ((hux y 0 ⟨le_rfl, hT⟩).1.const_mul ε⁻¹).differentiableAt
  · rw [show g = fun z ↦ ε⁻¹ * D₁ (z, 0) (0, 1) from
      funext fun z ↦ by rw [hut0, inv_mul_cancel_left₀ hε]]
    exact continuous_const.mul (continuousOn_univ.mp
      ((hD₁_cont.clm_apply continuousOn_const).comp
        (continuousOn_id.prodMk continuousOn_const) fun z _ ↦ ⟨mem_univ z, ⟨le_rfl, hT⟩⟩))

/-- Spatial derivative representation: every classical $C^2$
solution satisfies $u_x(x, t) = \varepsilon u^0_x(x, t) + \overline{L_a'}(|u_x|^p)(x, t)$. -/
theorem isClassicalSolution_deriv_x_eq {p a ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution p a ε T f g u) (x : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    deriv (fun y ↦ u y t) x = ε * freeWave1D_x f g x t +
      duhamelWave1DConjDeriv a (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x t := by
  obtain ⟨⟨v', hv'_cont, hv'_eq, hrep⟩, hfg_reg⟩ :=
    classicalSolution_source_reg hu (lt_of_le_of_lt ht.1 ht.2)
  have hconj : duhamelWave1DConjDeriv a v' x t =
      duhamelWave1DConjDeriv a (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x t := by
    rw [duhamelWave1DConjDeriv_def, duhamelWave1DConjDeriv_def]
    congr 1 <;> [congr 1; congr 1] <;>
      exact integral_congr_Ioo ht.1 fun s hs ↦ hv'_eq _ s ⟨hs.1, hs.2.trans ht.2⟩
  have hd_duh := hasDerivAt_duhamelWave1D_space (a := a) ht.1
    (hv'_cont.mono (prod_mono Subset.rfl fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)) x
  rw [show (fun y ↦ u y t) = fun y ↦ ε * freeWave1D f g y t + duhamelWave1D a v' y t from
    funext fun y ↦ hrep y t ht, ← hconj]
  by_cases hε : ε = 0
  · subst hε; simpa using hd_duh.deriv
  · obtain ⟨hf_diff, hg_cont⟩ := hfg_reg hε
    exact (((hasDerivAt_freeWave1D_space hf_diff hg_cont x t).const_mul ε).fun_add hd_duh).deriv

/-- Temporal derivative representation: every classical $C^2$
solution satisfies $u_t(x, t) = \varepsilon u^0_t(x, t) + L_a'(|u_x|^p)(x, t)$ on $(0, T)$. -/
theorem isClassicalSolution_deriv_t_eq {p a ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution p a ε T f g u) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (fun s ↦ u x s) t = ε * freeWave1D_t f g x t +
      duhamelWave1DDeriv a (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x t := by
  obtain ⟨⟨v', hv'_cont, hv'_eq, hrep⟩, hfg_reg⟩ :=
    classicalSolution_source_reg hu (ht.1.trans ht.2)
  have hev : (fun s ↦ u x s) =ᶠ[𝓝 t] fun s ↦ ε * freeWave1D f g x s + duhamelWave1D a v' x s :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hrep x s (Ioo_subset_Ico_self hs)
  have hder : duhamelWave1DDeriv a v' x t =
      duhamelWave1DDeriv a (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x t := by
    rw [duhamelWave1DDeriv_def, duhamelWave1DDeriv_def]
    congr 1 <;> [congr 1; congr 1] <;>
      exact integral_congr_Ioo ht.1.le fun s hs ↦ hv'_eq _ s ⟨hs.1, hs.2.trans ht.2⟩
  have hd_duh := hasDerivAt_duhamelWave1D_time (a := a) hv'_cont x ht
  rw [hev.deriv_eq, ← hder]
  by_cases hε : ε = 0
  · subst hε; simpa using hd_duh.deriv
  · obtain ⟨hf_diff, hg_cont⟩ := hfg_reg hε
    exact (((hasDerivAt_freeWave1D_time hf_diff hg_cont x t).const_mul ε).fun_add hd_duh).deriv

/-! ### Finite speed of propagation -/

private lemma duhamelWave1D_abs_rpow_eq_zero_of_abs_gt {p a R x t : ℝ} {w : ℝ → ℝ → ℝ}
    (hp : 0 < p) (ht : 0 ≤ t) (hx : t + R < |x|)
    (hsupp : ∀ y, ∀ s ∈ Icc 0 t, s + R ≤ |y| → w y s = 0) :
    duhamelWave1D a (fun y s ↦ |w y s| ^ p) x t = 0 := by
  rw [duhamelWave1D_def]
  have hint : ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s),
      |w y s| ^ p * japaneseWeight (-a) y = 0 := by
    refine intervalIntegral_eq_zero_of_eq_zero fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    refine intervalIntegral_eq_zero_of_eq_zero fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith [hs.2])] at hy
    have hxy : |x - y| ≤ t - s := abs_sub_le_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hsupp y s hs (by linarith [abs_sub_abs_le_abs_sub x y]), abs_zero,
      Real.zero_rpow hp.ne', zero_mul]
  rw [hint, zero_div]

/-- Finite speed of propagation for the $u_x$-closed characteristic integral equation: if $w$ is
continuous on $\mathbb{R} \times [0, T]$ and satisfies
$w = \varepsilon u^0_x + \overline{L_a'}(|w|^p)$, then $w(x,t) = 0$ for $|x| > t + R$. -/
theorem char_integral_eq_zero_of_abs_gt {p a ε R T : ℝ} {f g : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hfg : HasCompactInitialData f g R)
    (hw_cont : ContinuousOn (Function.uncurry w) (univ ×ˢ Icc 0 T))
    (hw_eq : ∀ x, ∀ t ∈ Icc 0 T, w x t = ε * freeWave1D_x f g x t +
      duhamelWave1DConjDeriv a (fun y s ↦ |w y s| ^ p) x t)
    {x t : ℝ} (ht : t ∈ Icc 0 T) (hx : t + R < |x|) : w x t = 0 := by
  set K : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ∈ Icc 0 t ∧ |q.1 - x| ≤ t - q.2}
  have hrect : IsCompact (Icc (x - t) (x + t) ×ˢ Icc 0 t) := isCompact_Icc.prod isCompact_Icc
  have hK_comp : IsCompact K := hrect.of_isClosed_subset
    ((isClosed_Icc.preimage continuous_snd).inter
      (isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_const))
        (continuous_const.sub continuous_snd)))
    fun q hq ↦ by
      have hq2 := abs_le.mp (hq.2.trans (by linarith [hq.1.1] : t - q.2 ≤ t))
      exact ⟨⟨by linarith, by linarith⟩, hq.1⟩
  have hxt_K : (x, t) ∈ K := ⟨⟨ht.1, le_rfl⟩, by simp⟩
  have hK_sub : K ⊆ univ ×ˢ Icc 0 T := fun q hq ↦ ⟨mem_univ _, hq.1.1, hq.1.2.trans ht.2⟩
  obtain ⟨p₁, _, hp₁⟩ := hK_comp.exists_isMaxOn ⟨(x, t), hxt_K⟩
    (continuous_abs.comp_continuousOn (hw_cont.mono hK_sub))
  obtain ⟨p₂, _, hp₂⟩ := hK_comp.exists_isMaxOn ⟨(x, t), hxt_K⟩
    (((continuous_japaneseWeight (-a)).comp continuous_fst).continuousOn)
  set M : ℝ := |w p₁.1 p₁.2|
  set C : ℝ := japaneseWeight (-a) p₂.1
  set L : ℝ := C * M ^ (p - 1)
  have hL_nn : 0 ≤ L := mul_nonneg (japaneseWeight_nonneg _ _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hK_pow : ∀ q ∈ K, |w q.1 q.2| ^ p * japaneseWeight (-a) q.1 ≤ L * |w q.1 q.2| := by
    intro q hq
    have hw_le : |w q.1 q.2| ≤ M := isMaxOn_iff.mp hp₁ q hq
    have hC_le : japaneseWeight (-a) q.1 ≤ C := isMaxOn_iff.mp hp₂ q hq
    have hpow : |w q.1 q.2| ^ p ≤ M ^ (p - 1) * |w q.1 q.2| := by
      have h1 : |w q.1 q.2| ^ (p - 1 + 1) = |w q.1 q.2| ^ (p - 1) * |w q.1 q.2| :=
        Real.rpow_add_one' (abs_nonneg _) (by linarith)
      conv_lhs => rw [show p = p - 1 + 1 by ring, h1]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) hw_le (by linarith)) (abs_nonneg _)
    calc |w q.1 q.2| ^ p * japaneseWeight (-a) q.1
      _ ≤ (M ^ (p - 1) * |w q.1 q.2|) * C := mul_le_mul hpow hC_le (japaneseWeight_nonneg _ _)
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
      _ = L * |w q.1 q.2| := by dsimp [L]; ring
  have hind : ∀ n : ℕ, ∀ q ∈ K, |w q.1 q.2| ≤ M * ((L * q.2) ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro q hq; have h0 : |w q.1 q.2| ≤ M := isMaxOn_iff.mp hp₁ q hq; simpa using h0
    | succ n ih =>
      intro q hq
      have hqT : q.2 ∈ Icc 0 T := ⟨hq.1.1, hq.1.2.trans ht.2⟩
      have hfree : freeWave1D_x f g q.1 q.2 = 0 := freeWave1D_x_eq_zero_of_abs_gt hfg hq.1.1
        (by linarith [abs_sub_abs_le_abs_sub x q.1, abs_sub_comm x q.1, hq.2])
      rw [hw_eq q.1 q.2 hqT, hfree, mul_zero, zero_add, duhamelWave1DConjDeriv_eq_charInt]
      have hbd : ∀ σ : ℝ, |σ| = 1 →
          |charInt σ (fun y s ↦ |w y s| ^ p * japaneseWeight (-a) y) q.1 q.2| ≤
            M * ((L * q.2) ^ (n + 1) / ((n + 1).factorial : ℝ)) := fun σ hσ ↦ by
        have hmem : ∀ r ∈ Icc 0 q.2, (q.1 + σ * (q.2 - r), r) ∈ K := fun r hr ↦ by
          refine ⟨⟨hr.1, hr.2.trans hq.1.2⟩, ?_⟩
          have htri := abs_add_le (q.1 - x) (σ * (q.2 - r))
          rw [abs_mul, hσ, one_mul, abs_of_nonneg (sub_nonneg.mpr hr.2)] at htri
          rw [show q.1 + σ * (q.2 - r) - x = (q.1 - x) + σ * (q.2 - r) by ring]; linarith [hq.2]
        have hcont : ContinuousOn (fun r ↦ |w (q.1 + σ * (q.2 - r)) r| ^ p *
            japaneseWeight (-a) (q.1 + σ * (q.2 - r))) (Icc 0 q.2) :=
          ((hw_cont.comp (Continuous.continuousOn (f := fun r ↦ (q.1 + σ * (q.2 - r), r))
            (by fun_prop)) fun (r : ℝ) (hr : r ∈ Icc 0 q.2) ↦
              ⟨mem_univ _, hr.1, hr.2.trans hqT.2⟩).abs.rpow_const
            fun _ _ ↦ Or.inr (by linarith)).mul ((continuous_japaneseWeight (-a)).comp
            (show Continuous fun r ↦ q.1 + σ * (q.2 - r) by fun_prop)).continuousOn
        dsimp only [charInt]
        rw [abs_of_nonneg (integral_nonneg hq.1.1 fun r _ ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (japaneseWeight_nonneg _ _))]
        refine (integral_mono_on hq.1.1
          ((hcont.mono (by rw [uIcc_of_le hq.1.1])).intervalIntegrable)
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 q.2) fun r hr ↦
            (hK_pow _ (hmem r hr)).trans
              (mul_le_mul_of_nonneg_left (ih _ (hmem r hr)) hL_nn)).trans_eq ?_
        have hfun : (fun r : ℝ ↦ L * (M * ((L * r) ^ n / (n.factorial : ℝ)))) =
            fun r ↦ (M * L ^ (n + 1) / (n.factorial : ℝ)) * r ^ n := by
          ext r; rw [mul_pow]; ring
        have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [hfun, intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp [hfac, hn1]; rw [mul_pow]; ring
      have htri := abs_sub
        (charInt 1 (fun y s ↦ |w y s| ^ p * japaneseWeight (-a) y) q.1 q.2)
        (charInt (-1) (fun y s ↦ |w y s| ^ p * japaneseWeight (-a) y) q.1 q.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hbd 1 (by simp), hbd (-1) (by simp)]
  have htend : Tendsto (fun n : ℕ ↦ M * ((L * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial (L * t)).tendsto_atTop_zero.const_mul M
  exact abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hind n (x, t) hxt_K) (abs_nonneg _))

/-- Closed-cone finite speed of propagation for the $u_x$-closed integral equation:
$w(x,t) = 0$ for $|x| \ge t + R$. -/
theorem char_integral_eq_zero_of_abs_ge {p a ε R T : ℝ} {f g : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hfg : HasCompactInitialData f g R)
    (hw_cont : ContinuousOn (Function.uncurry w) (univ ×ˢ Icc 0 T))
    (hw_eq : ∀ x, ∀ t ∈ Icc 0 T, w x t = ε * freeWave1D_x f g x t +
      duhamelWave1DConjDeriv a (fun y s ↦ |w y s| ^ p) x t)
    {x t : ℝ} (ht : t ∈ Icc 0 T) (hx : t + R ≤ |x|) : w x t = 0 :=
  eq_zero_of_continuous_of_gt (φ := fun y ↦ w y t)
    (continuousOn_univ.mp (intervalIntegral.continuousOn_slice_left hw_cont ht))
    (fun y hy ↦ char_integral_eq_zero_of_abs_gt hp hfg hw_cont hw_eq (x := y) ht hy) hx

/-- Finite speed of propagation for the spatial derivative $u_x$ of a classical solution:
$u_x(x, t) = 0$ whenever $|x| \ge t + R$. -/
theorem isClassicalSolution_deriv_x_eq_zero_of_abs_ge {p a ε R T : ℝ} {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hfg : HasCompactInitialData f g R)
    (hu : IsClassicalSolution p a ε T f g u)
    {x t : ℝ} (ht : t ∈ Ico 0 T) (hx : t + R ≤ |x|) :
    deriv (fun y ↦ u y t) x = 0 := by
  obtain ⟨hD₁_cont, _, hux, _, _⟩ := classicalSolution_deriv_props hu (lt_of_le_of_lt ht.1 ht.2)
  have hsub : (univ : Set ℝ) ×ˢ Icc 0 t ⊆ univ ×ˢ Ico 0 T :=
    prod_mono Subset.rfl fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hw_cont : ContinuousOn (Function.uncurry fun y s ↦ deriv (fun z ↦ u z s) y)
      (univ ×ˢ Icc 0 t) :=
    ((hD₁_cont.clm_apply continuousOn_const).mono hsub).congr fun q hq ↦
      (hux q.1 q.2 (hsub hq).2).2
  exact char_integral_eq_zero_of_abs_ge hp hfg hw_cont
    (fun y s hs ↦ isClassicalSolution_deriv_x_eq hu y ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
    ⟨ht.1, le_rfl⟩ hx

/-- Finite speed of propagation: a classical $C^2$ solution with compactly
supported data vanishes whenever $|x| > t + R$. -/
theorem isClassicalSolution_eq_zero_of_abs_gt {p a ε R T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hfg : HasCompactInitialData f g R)
    (hu : IsClassicalSolution p a ε T f g u)
    {x t : ℝ} (ht : t ∈ Ico 0 T) (hx : t + R < |x|) : u x t = 0 := by
  rw [isClassicalSolution_eq_dAlembert hu x ht, freeWave1D_eq_zero_of_abs_gt hfg ht.1 hx,
    mul_zero, zero_add]
  exact duhamelWave1D_abs_rpow_eq_zero_of_abs_gt (by linarith) ht.1 hx fun y s hs hy ↦
    isClassicalSolution_deriv_x_eq_zero_of_abs_ge hp hfg hu ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩ hy

/-- Closed-cone finite speed of propagation: $u(x, t) = 0$ for
$|x| \ge t + R$. -/
theorem isClassicalSolution_eq_zero_of_abs_ge {p a ε R T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hfg : HasCompactInitialData f g R)
    (hu : IsClassicalSolution p a ε T f g u)
    {x t : ℝ} (ht : t ∈ Ico 0 T) (hx : t + R ≤ |x|) : u x t = 0 :=
  eq_zero_of_continuous_of_gt (φ := fun y ↦ u y t)
    (continuousOn_univ.mp
      (intervalIntegral.continuousOn_slice_left hu.contDiffOn_u.continuousOn ht))
    (fun y hy ↦ isClassicalSolution_eq_zero_of_abs_gt hp hfg hu (x := y) ht hy) hx

/-! ### Proposition 5.1 -/

/-- Proposition 5.1: if $w \in C^1(\mathbb{R} \times [0, T])$ solves the
$u_x$-closed characteristic integral equation $w = \varepsilon u^0_x + \overline{L_a'}(|w|^p)$,
then $u(x, t) := \int_{-\infty}^x w(y, t)\,dy$ is a classical $C^2$ solution of the Cauchy problem
with $u_x = w$ and $u = \varepsilon u^0 + L_a(|w|^p)$ on $\mathbb{R} \times [0, T]$. -/
theorem prop_system {p a ε R T : ℝ} {f g : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hfg : HasCompactInitialData f g R)
    (hw_c1 : ContDiffOn ℝ 1 (Function.uncurry w) (univ ×ˢ Icc 0 T))
    (hw_eq : ∀ x, ∀ t ∈ Icc 0 T, w x t = ε * freeWave1D_x f g x t +
      duhamelWave1DConjDeriv a (fun y s ↦ |w y s| ^ p) x t) :
    let u : ℝ → ℝ → ℝ := fun x t ↦ ∫ y in Iic x, w y t
    IsClassicalSolution p a ε T f g u ∧
      (∀ x, ∀ t ∈ Icc 0 T, deriv (fun y ↦ u y t) x = w x t) ∧
      (∀ x, ∀ t ∈ Icc 0 T, u x t = ε * freeWave1D f g x t +
        duhamelWave1D a (fun y s ↦ |w y s| ^ p) x t) := by
  dsimp only
  set u : ℝ → ℝ → ℝ := fun x t ↦ ∫ y in Iic x, w y t
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
  set v : ℝ → ℝ → ℝ := fun y s ↦ |w y s| ^ p
  set H : ℝ → ℝ → ℝ := fun y s ↦ v y s * japaneseWeight (-a) y
  set v_rep : ℝ → ℝ → ℝ := fun x t ↦ ε * freeWave1D f g x t + duhamelWave1D a v x t
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hrpow : ContDiff ℝ 1 (fun z : ℝ ↦ |z| ^ p) := by
    simpa only [Real.norm_eq_abs] using contDiff_norm_rpow (E := ℝ) hp
  have hv_c1 : ContDiffOn ℝ 1 (Function.uncurry v) S := hrpow.comp_contDiffOn hw_c1
  have hH_c1 : ContDiffOn ℝ 1 (Function.uncurry H) S :=
    hv_c1.mul ((contDiff_japaneseWeight (-a) (n := 1)).comp contDiff_fst).contDiffOn
  set Hx : ℝ → ℝ → ℝ := fun y s ↦ fderivWithin ℝ (Function.uncurry H) S (y, s) (1, 0)
  have hHx_cont : ContinuousOn (Function.uncurry Hx) S :=
    (hH_c1.continuousOn_fderivWithin hS le_rfl).clm_apply continuousOn_const
  have hH_dx : ∀ y, ∀ s ∈ Icc 0 T, HasDerivAt (fun z ↦ H z s) (Hx y s) y := fun y s hs ↦
    hasDerivAt_slice_x
      (hH_c1.differentiableOn one_ne_zero (y, s) ⟨mem_univ y, hs⟩).hasFDerivWithinAt hs
  have hw_supp : ∀ y, ∀ t ∈ Icc 0 T, t + R ≤ |y| → w y t = 0 := fun _ _ ht hy ↦
    char_integral_eq_zero_of_abs_ge hp hfg hw_c1.continuousOn hw_eq ht hy
  have hv_rep_supp : ∀ y, ∀ t ∈ Icc 0 T, t + R < |y| → v_rep y t = 0 := fun y t ht hy ↦ by
    dsimp only [v_rep]; rw [freeWave1D_eq_zero_of_abs_gt hfg ht.1 hy, mul_zero, zero_add]
    exact duhamelWave1D_abs_rpow_eq_zero_of_abs_gt (by linarith) ht.1 hy fun z s hs hz ↦
      hw_supp z s ⟨hs.1, hs.2.trans ht.2⟩ hz
  have hf_diff : Differentiable ℝ f := hfg.contDiff_f.differentiable (by norm_num)
  have hg_cont : Continuous g := hfg.contDiff_g.continuous
  have hv_rep_dx : ∀ y, ∀ t ∈ Icc 0 T, HasDerivAt (fun z ↦ v_rep z t) (w y t) y := fun y t ht ↦ by
    rw [hw_eq y t ht]
    exact ((hasDerivAt_freeWave1D_space hf_diff hg_cont y t).const_mul ε).fun_add
      (hasDerivAt_duhamelWave1D_space ht.1
        (hv_c1.continuousOn.mono (prod_mono Subset.rfl fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)) y)
  have hu_eq : ∀ x, ∀ t ∈ Icc 0 T, u x t = v_rep x t := fun x t ht ↦ by
    set L₀ : ℝ := -(t + R + 1)
    have hgt_L₀ : ∀ y ≤ L₀, t + R < |y| := fun y hy ↦ by
      rw [abs_of_neg (by dsimp [L₀] at hy; linarith [ht.1, hfg.one_le_R])]
      dsimp [L₀] at hy; linarith
    have hw_left : ∀ y ∈ Iic L₀, w y t = 0 := fun y hy ↦ hw_supp y t ht (hgt_L₀ y hy).le
    by_cases hx : x ≤ L₀
    · rw [show u x t = 0 from setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
        hw_left y (le_trans hy hx), hv_rep_supp x t ht (hgt_L₀ x hx)]
    · push Not at hx
      have hw_slice : Continuous (fun y ↦ w y t) :=
        continuousOn_univ.mp (intervalIntegral.continuousOn_slice_left hw_c1.continuousOn ht)
      have hint_left : IntegrableOn (fun y ↦ w y t) (Iic L₀) volume :=
        (integrableOn_zero (μ := volume) (s := Iic L₀)).congr_fun
          (fun y hy ↦ (hw_left y hy).symm) measurableSet_Iic
      have hu_int : u x t = ∫ y in L₀..x, w y t := by
        dsimp only [u]
        rw [(Iic_union_Ioc_eq_Iic hx.le).symm,
          setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint_left
            (hw_slice.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
          setIntegral_eq_zero_of_forall_eq_zero hw_left, zero_add,
          intervalIntegral.integral_of_le hx.le]
      rw [hu_int, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hv_rep_dx y t ht) (hw_slice.intervalIntegrable L₀ x),
        hv_rep_supp L₀ t ht (hgt_L₀ L₀ le_rfl), sub_zero]
  have hu_dx : ∀ x, ∀ t ∈ Icc 0 T, deriv (fun y ↦ u y t) x = w x t := fun x t ht ↦ by
    rw [show (fun y ↦ u y t) = fun y ↦ v_rep y t from funext fun y ↦ hu_eq y t ht]
    exact (hv_rep_dx x t ht).deriv
  have hduhamel_c2 : ContDiffOn ℝ 2 (Function.uncurry (duhamelWave1D a v)) S := by
    have hI1 := contDiffOn_one_charInt (σ := 1) hT hH_c1.continuousOn hHx_cont hH_dx
    have hI2 := contDiffOn_one_charInt (σ := -1) hT hH_c1.continuousOn hHx_cont hH_dx
    simpa [one_add_one_eq_two] using contDiffOn_succ_of_partials (n := 1) (uniqueDiffOn_Icc hT)
      (F := Function.uncurry (duhamelWave1D a v))
      (Fx := Function.uncurry (duhamelWave1DConjDeriv a v))
      (Ft := Function.uncurry (duhamelWave1DDeriv a v))
      (fun p hp ↦ hasDerivAt_duhamelWave1D_space hp.2.1
        (hv_c1.continuousOn.mono (prod_mono Subset.rfl fun s hs ↦ ⟨hs.1, hs.2.trans hp.2.2⟩)) p.1)
      (fun p hp ↦ hasDerivWithinAt_duhamelWave1D_time hv_c1.continuousOn p.1 hp.2)
      (((hI1.sub hI2).div_const 2).congr fun p _ ↦ duhamelWave1DConjDeriv_eq_charInt a v p.1 p.2)
      (((hI1.add hI2).div_const 2).congr fun p _ ↦ duhamelWave1DDeriv_eq_charInt a v p.1 p.2)
  have hu_c2 : ContDiffOn ℝ 2 (Function.uncurry u) (univ ×ˢ Ico 0 T) :=
    (((contDiff_const.mul (contDiff_freeWave1D hfg.contDiff_f hfg.contDiff_g)).contDiffOn.add
      hduhamel_c2).congr fun p hp ↦ hu_eq p.1 p.2 hp.2).mono
      (prod_mono Subset.rfl Ico_subset_Icc_self)
  have hu_init : ∀ x, u x 0 = ε * f x := fun x ↦ by rw [hu_eq x 0 ⟨le_rfl, hT.le⟩]; simp [v_rep]
  have hu_init_ut : ∀ x, HasDerivWithinAt (fun s ↦ u x s) (ε * g x) (Ici 0) 0 := fun x ↦ by
    have h1 : HasDerivWithinAt (fun s ↦ v_rep x s) (ε * g x) (Icc 0 T) 0 :=
      ((((hasDerivAt_freeWave1D_time hf_diff hg_cont x 0).const_mul ε).hasDerivWithinAt
        (s := Icc 0 T)).fun_add
        (hasDerivWithinAt_duhamelWave1D_time (a := a) hv_c1.continuousOn x
          ⟨le_rfl, hT.le⟩)).congr_deriv
        (by simp only [freeWave1D_t_def, duhamelWave1DDeriv_zero, add_zero, sub_zero]; ring)
    have hmem : Icc 0 T ∈ 𝓝[Ici 0] 0 := by
      rw [mem_nhdsWithin]; exact ⟨Iio T, isOpen_Iio, hT, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
    exact (h1.congr (fun s hs ↦ hu_eq x s hs) (hu_eq x 0 ⟨le_rfl, hT.le⟩)).mono_of_mem_nhdsWithin
      hmem
  have hu_pde : ∀ x : ℝ, ∀ t ∈ Ioo 0 T,
      deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
        deriv (fun y ↦ deriv (fun z ↦ u z t) y) x =
        |deriv (fun y ↦ u y t) x| ^ p * japaneseWeight (-a) x := fun x t ht ↦ by
    have htIcc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hut_ev : (fun s ↦ deriv (fun r ↦ u x r) s) =ᶠ[𝓝 t]
        fun s ↦ ε * freeWave1D_t f g x s + (charInt 1 H x s + charInt (-1) H x s) / 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hev_r : (fun r ↦ u x r) =ᶠ[𝓝 s] fun r ↦ v_rep x r :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦
          hu_eq x r (Ioo_subset_Icc_self hr)
      rw [hev_r.deriv_eq, (((hasDerivAt_freeWave1D_time hf_diff hg_cont x s).const_mul ε).fun_add
        ((hasDerivWithinAt_duhamelWave1D_time hv_c1.continuousOn x
          (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))).deriv,
        duhamelWave1DDeriv_eq_charInt]
    have hutt : deriv (fun s ↦ deriv (fun r ↦ u x r) s) t =
        ε * freeWave1D_tt f g x t + H x t + (charInt 1 Hx x t - charInt (-1) Hx x t) / 2 := by
      have hI1 := (hasDerivWithinAt_charInt_time (σ := 1) hH_c1.continuousOn hHx_cont hH_dx
        x htIcc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hI2 := (hasDerivWithinAt_charInt_time (σ := -1) hH_c1.continuousOn hHx_cont hH_dx
        x htIcc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      rw [hut_ev.deriv_eq,
        (((hasDerivAt_freeWave1D_t_time hfg.contDiff_f hfg.contDiff_g x t).const_mul ε).fun_add
          ((hI1.fun_add hI2).div_const 2)).deriv]; ring
    have huxx : deriv (fun y ↦ deriv (fun z ↦ u z t) y) x =
        ε * freeWave1D_xx f g x t + (charInt 1 Hx x t - charInt (-1) Hx x t) / 2 := by
      rw [show (fun y ↦ deriv (fun z ↦ u z t) y) = fun y ↦ ε * freeWave1D_x f g y t +
          (charInt 1 H y t - charInt (-1) H y t) / 2 from
        funext fun y ↦ by rw [hu_dx y t htIcc, hw_eq y t htIcc, duhamelWave1DConjDeriv_eq_charInt]]
      exact (((hasDerivAt_freeWave1D_x_space hfg.contDiff_f hfg.contDiff_g x t).const_mul
        ε).fun_add (((hasDerivAt_charInt_space (σ := 1) hH_c1.continuousOn hHx_cont hH_dx x
        htIcc).fun_sub (hasDerivAt_charInt_space (σ := -1) hH_c1.continuousOn hHx_cont hH_dx x
        htIcc)).div_const 2)).deriv
    rw [hutt, huxx, freeWave1D_xx_def, hu_dx x t htIcc]; dsimp only [H, v]; ring
  exact ⟨⟨hu_c2, hu_pde, hu_init, hu_init_ut⟩, hu_dx, hu_eq⟩

end Papers.arxiv_2605_07310
