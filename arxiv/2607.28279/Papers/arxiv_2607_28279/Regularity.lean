module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ge Chen, Yong Liu, Juncheng Wei, Wen
   Yang, "On Sirakov's equal-frequency uniqueness conjecture", arXiv:2607.28279,
   https://arxiv.org/abs/2607.28279. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.28279/README.md.
-/

public import Papers.arxiv_2607_28279.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import PaperLib.Analysis.SemilinearEllipticSplitting.KwongSobolevTools
import TauCeti.Analysis.InnerProductSpace.Laplacian.ExponentialDecay
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative

/-!
# Elliptic Regularity, Strict Positivity, and Exponential Decay

De Giorgi--Schauder $C^2$ regularity, higher-order $C^\infty$ bootstrap, strong minimum principle
positivity, and exponential decay at infinity for nonnegative $H^1(\mathbb{R}^N)$ weak solutions
($N \in \{2, 3\}$) of the equal-frequency coupled cubic nonlinear Schrödinger system
`IsWeakCubicSystemSol` and its common-potential normalisation
`IsWeakCommonPotSol`.

## Main declarations

* `exists_classical_pos_smooth_of_isWeakCubicSystemSol`: every pair of nonzero
  a.e.-nonnegative weak solutions $(u, v) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$
  ($N \in \{2, 3\}$) agrees almost everywhere with its smooth ($C^\infty$) globally positive
  precise representatives solving the system classically with exponential decay at infinity.
* `exists_classical_pos_smooth_of_isWeakCommonPotSol`: the corresponding $C^\infty$,
  positivity, classical PDE, and exponential decay statement for weak solutions $(y_1, y_2)$ of the
  normalised common-potential system in the weak-coupling regime $0 < \beta < \min\{\mu_1, \mu_2\}$.

## Source correspondence

From `Weak-coupling_uniqueness-revised5.tex` (`arXiv:2607.28279`):

* Remark after `\label{theorem1-1}` (lines 164–168): every positive solution in
  $H^1_{\mathrm{rad}}(\mathbb{R}^N) \times H^1_{\mathrm{rad}}(\mathbb{R}^N)$ (and more generally in
  $H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$) consists of $C^\infty$ positive classical
  solutions.
* `\label{lemma3-2}` (elliptic regularity, positivity, and vanishing at infinity used in lines
  404–418): smooth positive classical representatives and decay to $0$ for
  `IsWeakCommonPotSol`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_28279

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H¹(" Ω ")" => W1p volume Ω 2
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Sobolev $L^6 \to L^2$ cubic forcing estimates -/

section CubicForcing

private lemma memLp_six_of_mem_H1 {N : ℕ} (hN : N = 2 ∨ N = 3) (u : H¹(⊤Ω[N])) :
    MemLp (W1p.value u : ℝ^[N] → ℝ) (ENNReal.ofReal 6) volume ∧
      Integrable (fun x : ℝ^[N] ↦ |W1p.value u x| ^ (6 : ℝ)) volume := by
  have hqstar : 3 ≤ N → (6 : ℝ) ≤ sobolevCriticalExp N := fun h3 ↦ by
    have hN3 : N = 3 := by omega
    subst hN3; rw [sobolevCriticalExp_def]; norm_num
  obtain ⟨_, _, hC⟩ := kwong_memLp_of_le_sobolevCritical (by omega) (q := 6) (by norm_num) hqstar
  have hu := hC (ofW1pTop u)
  rw [ofW1pTop_coe] at hu
  exact ⟨hu.1, hu.2.1⟩

private lemma integrable_mul_sq_sq_of_mem_H1 {N : ℕ} (hN : N = 2 ∨ N = 3)
    (a b : H¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦ (W1p.value a x * W1p.value b x ^ 2) ^ 2) volume := by
  have ha6 := (memLp_six_of_mem_H1 hN a).2
  have hb6 := (memLp_six_of_mem_H1 hN b).2
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ^[N] ↦ (W1p.value a x * W1p.value b x ^ 2) ^ 2) volume := by
    have hLa : AEStronglyMeasurable (W1p.value a : ℝ^[N] → ℝ) volume :=
      (Lp.aestronglyMeasurable (W1p.value a)).mono_measure
        (by rw [Opens.coe_top, Measure.restrict_univ])
    have hLb : AEStronglyMeasurable (W1p.value b : ℝ^[N] → ℝ) volume :=
      (Lp.aestronglyMeasurable (W1p.value b)).mono_measure
        (by rw [Opens.coe_top, Measure.restrict_univ])
    exact ((hLa.mul (hLb.pow 2)).pow 2)
  refine (ha6.add hb6).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  set r : ℝ := W1p.value a x
  set s : ℝ := W1p.value b x
  have hpow6 : ∀ t : ℝ, t ^ 6 = |t| ^ (6 : ℝ) := fun t ↦ by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show |t| ^ 6 = (|t| ^ 2) ^ 3 by ring, sq_abs]; ring
  change (r * s ^ 2) ^ 2 ≤ |r| ^ (6 : ℝ) + |s| ^ (6 : ℝ)
  rw [← hpow6 r, ← hpow6 s]
  rcases le_total |r| |s| with hle | hle
  · have h1 : r ^ 2 ≤ s ^ 2 := by rw [← sq_abs r, ← sq_abs s]; gcongr
    have h2 : (r * s ^ 2) ^ 2 = r ^ 2 * s ^ 4 := by ring
    have h3 : r ^ 2 * s ^ 4 ≤ s ^ 2 * s ^ 4 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith [show s ^ 2 * s ^ 4 = s ^ 6 by ring, show (0 : ℝ) ≤ r ^ 6 by positivity]
  · have h1 : s ^ 2 ≤ r ^ 2 := by rw [← sq_abs r, ← sq_abs s]; gcongr
    have h1' : s ^ 4 ≤ r ^ 4 := by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, show r ^ 4 = (r ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg s) h1 2
    have h2 : (r * s ^ 2) ^ 2 = r ^ 2 * s ^ 4 := by ring
    have h3 : r ^ 2 * s ^ 4 ≤ r ^ 2 * r ^ 4 :=
      mul_le_mul_of_nonneg_left h1' (sq_nonneg r)
    linarith [show r ^ 2 * r ^ 4 = r ^ 6 by ring, show (0 : ℝ) ≤ s ^ 6 by positivity]

private lemma memLp_two_mul_sq_of_mem_H1 {N : ℕ} (hN : N = 2 ∨ N = 3)
    (a b : H¹(⊤Ω[N])) :
    MemLp (fun x : ℝ^[N] ↦ W1p.value a x * W1p.value b x ^ 2) 2 volume := by
  have hLa : AEStronglyMeasurable (W1p.value a : ℝ^[N] → ℝ) volume :=
    (Lp.aestronglyMeasurable (W1p.value a)).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])
  have hLb : AEStronglyMeasurable (W1p.value b : ℝ^[N] → ℝ) volume :=
    (Lp.aestronglyMeasurable (W1p.value b)).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])
  refine (memLp_two_iff_integrable_sq (hLa.mul (hLb.pow 2))).2 ?_
  exact integrable_mul_sq_sq_of_mem_H1 hN a b

private lemma memLp_two_cubic_rhs {N : ℕ} (hN : N = 2 ∨ N = 3) (μ β : ℝ)
    (a b : H¹(⊤Ω[N])) :
    MemLp (fun x : ℝ^[N] ↦ μ * W1p.value a x ^ 3 + β * W1p.value a x * W1p.value b x ^ 2 -
      W1p.value a x) 2 volume := by
  have ha1 : MemLp (W1p.value a : ℝ^[N] → ℝ) 2 volume :=
    (Lp.memLp (W1p.value a)).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])
  have ha3 : MemLp (fun x : ℝ^[N] ↦ W1p.value a x ^ 3) 2 volume :=
    (memLp_two_mul_sq_of_mem_H1 hN a a).ae_eq (Eventually.of_forall fun x ↦ by ring)
  have hab : MemLp (fun x : ℝ^[N] ↦ W1p.value a x * W1p.value b x ^ 2) 2 volume :=
    memLp_two_mul_sq_of_mem_H1 hN a b
  exact (((ha3.const_mul μ).add (hab.const_mul β)).sub ha1).ae_eq
    (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply, Pi.add_apply]; ring)

end CubicForcing

/-! ### Decay at infinity, Lipschitz/Hölder bounds, and $C^2$ regularity -/

section DeGiorgiSchauder

private lemma tail_integral_tendsto_zero {N : ℕ} {h : ℝ^[N] → ℝ} (hh : Integrable h volume) :
    Tendsto (fun k : ℕ ↦ ∫ x in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, h x) atTop (𝓝 0) := by
  have heq : (fun k : ℕ ↦ ∫ x in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, h x) =
      fun k : ℕ ↦ ∫ x : ℝ^[N], (ball (0 : ℝ^[N]) (k : ℝ))ᶜ.indicator h x :=
    funext fun k ↦ (integral_indicator isOpen_ball.isClosed_compl.measurableSet).symm
  rw [heq]
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun (k : ℕ) (x : ℝ^[N]) ↦ (ball (0 : ℝ^[N]) (k : ℝ))ᶜ.indicator h x)
    (f := fun _ : ℝ^[N] ↦ (0 : ℝ))
    (fun x ↦ ‖h x‖)
    (fun k ↦ hh.aestronglyMeasurable.indicator isOpen_ball.isClosed_compl.measurableSet)
    hh.norm
    (fun k ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (ball (0 : ℝ^[N]) (k : ℝ))ᶜ
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx])
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨Nat.floor ‖x‖ + 1, fun k hk ↦ by
        have hmem : x ∈ ball (0 : ℝ^[N]) (k : ℝ) := by
          rw [mem_ball_zero_iff]
          have h1 : ‖x‖ < (Nat.floor ‖x‖ + 1 : ℝ) := Nat.lt_floor_add_one ‖x‖
          have h2 : (Nat.floor ‖x‖ + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) h).symm⟩))
  simpa only [integral_zero] using hlim

private lemma le_of_ae_le_ball {N : ℕ} {g : ℝ^[N] → ℝ} (hg : Continuous g) {x₀ : ℝ^[N]}
    {R B : ℝ} (hR : 0 < R) (hae : ∀ᵐ x ∂volume.restrict (ball x₀ R), |g x| ≤ B) :
    |g x₀| ≤ B := by
  by_contra hlt; push Not at hlt
  have hopen : IsOpen {x : ℝ^[N] | x ∈ ball x₀ R ∧ B < |g x|} :=
    isOpen_ball.inter (isOpen_lt continuous_const hg.abs)
  have hne : {x : ℝ^[N] | x ∈ ball x₀ R ∧ B < |g x|}.Nonempty := ⟨x₀, mem_ball_self hR, hlt⟩
  have hpos : 0 < volume {x : ℝ^[N] | x ∈ ball x₀ R ∧ B < |g x|} := hopen.measure_pos volume hne
  have hsub : {x : ℝ^[N] | x ∈ ball x₀ R ∧ B < |g x|} ⊆
      {x : ℝ^[N] | B < |g x|} ∩ ball x₀ R := fun _ hx ↦ ⟨hx.2, hx.1⟩
  have hle : volume {x : ℝ^[N] | x ∈ ball x₀ R ∧ B < |g x|} ≤ 0 := by
    calc volume {x : ℝ^[N] | x ∈ ball x₀ R ∧ B < |g x|}
        ≤ volume ({x : ℝ^[N] | B < |g x|} ∩ ball x₀ R) := measure_mono hsub
      _ = 0 := by
          rw [← Measure.restrict_apply (isOpen_lt continuous_const hg.abs).measurableSet]
          have h0 : (volume.restrict (ball x₀ R)) {x : ℝ^[N] | ¬ |g x| ≤ B} = 0 := ae_iff.mp hae
          simpa only [not_le] using h0
  exact hpos.not_ge hle

private lemma bdd_of_continuous_tendsto_cocompact {N : ℕ} {g : ℝ^[N] → ℝ}
    (hg_cont : Continuous g) (hg_lim : Tendsto g (cocompact ℝ^[N]) (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ^[N], |g x| ≤ M := by
  have hev := (cobounded_eq_cocompact (α := ℝ^[N]) ▸ hg_lim).eventually
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  obtain ⟨R1, -, hR1⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  obtain ⟨xK, _, hxK⟩ := (isCompact_closedBall (0 : ℝ^[N]) (max R1 1)).exists_isMaxOn
    (nonempty_closedBall.mpr (by positivity)) hg_cont.abs.continuousOn
  refine ⟨max |g xK| 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ max R1 1
  · exact (hxK (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
  · push Not at hx
    have h1 : |g x| < 1 := by
      have := hR1 (show R1 ≤ ‖x‖ from le_of_lt (lt_of_le_of_lt (le_max_left R1 1) hx))
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using this
    exact h1.le.trans (le_max_right _ _)

private lemma tendsto_zero_of_local_L2_bound {N : ℕ} {g uval fu : ℝ^[N] → ℝ}
    {D c1 c2 : ℝ} (hDpos : 0 < D) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hu2_int : Integrable (fun x : ℝ^[N] ↦ uval x ^ 2) volume)
    (hfu2_int : Integrable (fun x : ℝ^[N] ↦ fu x ^ 2) volume)
    (hfu_2 : MemLp fu 2 volume)
    (hpt_bd : ∀ x₀ : ℝ^[N], |g x₀| ≤ D * (c1 * √(∫ y in ball x₀ 2, uval y ^ 2) +
      c2 * (eLpNorm fu 2 (volume.restrict (ball x₀ 2))).toReal)) :
    Tendsto g (cocompact ℝ^[N]) (𝓝 0) := by
  rw [← cobounded_eq_cocompact, Metric.tendsto_nhds]
  intro ε hε
  rw [hasBasis_cobounded_norm.eventually_iff]
  have hlim1 : Tendsto (fun k : ℕ ↦
      √(∫ x in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, uval x ^ 2)) atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ fun k : ℕ ↦
      ∫ x in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, uval x ^ 2) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tail_integral_tendsto_zero hu2_int)
  have hlim2 : Tendsto (fun k : ℕ ↦
      √(∫ x in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, fu x ^ 2)) atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ fun k : ℕ ↦
      ∫ x in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, fu x ^ 2) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tail_integral_tendsto_zero hfu2_int)
  have hlim : Tendsto (fun k : ℕ ↦
      D * (c1 * √(∫ x in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, uval x ^ 2) +
        c2 * √(∫ x in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, fu x ^ 2))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hlim1.const_mul c1).add (hlim2.const_mul c2)).const_mul D
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  refine ⟨(k : ℝ) + 2, trivial, fun x₀ hx₀ ↦ ?_⟩
  change (k : ℝ) + 2 ≤ ‖x₀‖ at hx₀
  rw [Real.dist_eq, sub_zero]
  have hsub_ball : ball x₀ 2 ⊆ (ball (0 : ℝ^[N]) (k : ℝ))ᶜ := fun y hy ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    rw [mem_ball, dist_eq_norm] at hy
    have htri : ‖x₀‖ - ‖y‖ ≤ ‖y - x₀‖ := by
      have := norm_sub_norm_le x₀ y; rwa [norm_sub_rev] at this
    linarith
  have hI1 : √(∫ y in ball x₀ 2, uval y ^ 2) ≤
      √(∫ y in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, uval y ^ 2) :=
    Real.sqrt_le_sqrt (setIntegral_mono_set hu2_int.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_ball))
  have hI2 : (eLpNorm fu 2 (volume.restrict (ball x₀ 2))).toReal ≤
      √(∫ y in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, fu y ^ 2) := by
    have hmono := eLpNorm_mono_measure (f := fu) (p := (2 : ℝ≥0∞))
      (Measure.restrict_mono hsub_ball (le_refl volume))
    have hfu_compl : MemLp fu 2 (volume.restrict (ball (0 : ℝ^[N]) (k : ℝ))ᶜ) :=
      hfu_2.restrict _
    have hto : (eLpNorm fu 2 (volume.restrict (ball x₀ 2))).toReal ≤
        (eLpNorm fu 2 (volume.restrict (ball (0 : ℝ^[N]) (k : ℝ))ᶜ)).toReal :=
      ENNReal.toReal_mono hfu_compl.eLpNorm_lt_top.ne hmono
    refine hto.trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hfu_compl.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
      Real.sqrt_eq_rpow]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hfu2_int.integrableOn.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun y ↦ by
      have hsq : ENNReal.ofReal (fu y ^ 2) = ‖fu y‖ₑ ^ (2 : ℝ) := by
        rw [← ofReal_norm, Real.norm_eq_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      exact hsq.symm
  calc |g x₀| ≤ D * (c1 * √(∫ y in ball x₀ 2, uval y ^ 2) +
        c2 * (eLpNorm fu 2 (volume.restrict (ball x₀ 2))).toReal) := hpt_bd x₀
    _ ≤ D * (c1 * √(∫ y in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, uval y ^ 2) +
        c2 * √(∫ y in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, fu y ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hI1 hc1)
        (mul_le_mul_of_nonneg_left hI2 hc2)) hDpos.le
    _ < ε := hk

private lemma degiorgi_holder_and_decay_two {n : ℕ} (hn : n + 1 = 2 ∨ n + 1 = 3)
    {u : H¹(⊤Ω[n + 1])} {fu : ℝ^[n + 1] → ℝ}
    (hfu_2 : MemLp fu 2 (volume.restrict ⊤Ω[n + 1]))
    (hweak_fu : ∀ v : H₀¹(⊤Ω[n + 1]),
      PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 u
        (v : H¹(⊤Ω[n + 1])) =
        ∫ x in ⊤Ω[n + 1], fu x * W1p.value (v : H¹(⊤Ω[n + 1])) x) :
    ∃ (Cα α : ℝ≥0), 0 < α ∧ α ≤ 1 ∧
      HolderWith Cα α
        (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u))
        (cocompact ℝ^[n + 1]) (𝓝 0) := by
  let g : ℝ^[n + 1] → ℝ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
  have hug : (W1p.value u : ℝ^[n + 1] → ℝ) =ᵐ[volume] g :=
    (W1p.ae_eq_preciseRepresentative u).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  have hr1 : (1 : ℝ≥0) < (2 : ℝ≥0) := one_lt_two
  have hrn : (Fintype.card (Fin (n + 1)) : ℝ) < 2 * ((2 : ℝ≥0) : ℝ) := by
    simp only [Fintype.card_fin, NNReal.coe_ofNat]
    have hle : ((n + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : n + 1 ≤ 3)
    linarith
  have hdg_ex := PDE.exists_holderOnWith_preciseRepresentative_of_memLp
    (ι := Fin (n + 1)) (mu := (volume : Measure ℝ^[n + 1])) (lam := 1) (Lam := 1) hr1 hrn
  let α : ℝ≥0 := hdg_ex.choose
  let Cdg : ℝ := hdg_ex.choose_spec.choose
  have hαpos : 0 < α := hdg_ex.choose_spec.choose_spec.1
  have hα1 : α ≤ 1 := hdg_ex.choose_spec.choose_spec.2.1
  have hHolderUniv := hdg_ex.choose_spec.choose_spec.2.2.2 (Omega := ⊤Ω[n + 1]) (K := Set.univ)
    (R := 1) (PDE.uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const hfu_2 hweak_fu
    zero_lt_one (by simp)
  let Cα : ℝ≥0 := (Cdg * (1 : ℝ) ^ (-(α : ℝ)) *
    ((1 : ℝ) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
        √(∫ y in ⊤Ω[n + 1], W1p.value u y ^ 2) +
      (1 : ℝ) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / ((2 : ℝ≥0) : ℝ)) *
        (eLpNorm fu 2 (volume.restrict ⊤Ω[n + 1])).toReal / 1)).toNNReal
  have hg_holder : HolderWith Cα α g := fun x y ↦ hHolderUniv x (mem_univ x) y (mem_univ y)
  have hg_cont : Continuous g := hg_holder.continuous hαpos
  obtain ⟨D, hDpos, hD⟩ := PDE.exists_ae_abs_value_le_mul_add_of_memLp (ι := Fin (n + 1))
    (mu := (volume : Measure ℝ^[n + 1])) (lam := 1) (Lam := 1) hr1 hrn
  have hpt_bd : ∀ x₀ : ℝ^[n + 1], |g x₀| ≤
      D * ((2 : ℝ) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
          √(∫ x in ball x₀ 2, W1p.value u x ^ 2) +
        (2 : ℝ) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / ((2 : ℝ≥0) : ℝ)) *
          (eLpNorm fu 2 (volume.restrict (ball x₀ 2))).toReal / 1) := fun x₀ ↦ by
    have hae := hD (Omega := ⊤Ω[n + 1]) (x₀ := x₀) (R := 2)
      (PDE.uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const
      (hfu_2.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl))
      hweak_fu zero_lt_two (subset_univ _)
    have hae_g : ∀ᵐ x ∂volume.restrict (ball x₀ (2 / 2)), |g x| ≤
        D * ((2 : ℝ) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
            √(∫ y in ball x₀ 2, W1p.value u y ^ 2) +
          (2 : ℝ) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / ((2 : ℝ≥0) : ℝ)) *
            (eLpNorm fu 2 (volume.restrict (ball x₀ 2))).toReal / 1) := by
      filter_upwards [hae, ae_restrict_of_ae hug] with x hx hgx; rwa [← hgx]
    exact le_of_ae_le_ball hg_cont (by norm_num) hae_g
  have hfu_vol : MemLp fu 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hfu_2
  have hu2_int : Integrable (fun x : ℝ^[n + 1] ↦ W1p.value u x ^ 2) volume :=
    (Lp.memLp (W1p.value u)).integrable_sq.mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])
  exact ⟨Cα, α, hαpos, hα1, hg_holder, tendsto_zero_of_local_L2_bound (g := g)
    (c1 := (2 : ℝ) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2))
    (c2 := (2 : ℝ) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / ((2 : ℝ≥0) : ℝ)))
    hDpos (by positivity) (by positivity) hu2_int hfu_vol.integrable_sq hfu_vol
    fun x₀ ↦ by simpa only [div_one] using hpt_bd x₀⟩

private lemma holderWith_shrink_exp {n : ℕ} {Cα α β : ℝ≥0} {g : ℝ^[n + 1] → ℝ}
    (hαpos : 0 < α) (hβpos : 0 < β) (hβα : β ≤ α) (hg_holder : HolderWith Cα α g)
    (x : ℝ^[n + 1]) :
    HolderOnWith ((Cα : ℝ) * (2 : ℝ) ^ ((α : ℝ) - (β : ℝ))).toNNReal β g (ball x 1) := by
  refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
  have hdist_le2 : dist y z ≤ 2 := by
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist y x + dist z x := by rw [dist_comm x z]
      _ ≤ 1 + 1 := add_le_add (le_of_lt hy) (le_of_lt hz)
      _ = 2 := by norm_num
  have hdg : dist (g y) (g z) ≤ (Cα : ℝ) * dist y z ^ (α : ℝ) :=
    (hg_holder.holderOnWith Set.univ).dist_le (mem_univ y) (mem_univ z)
  have hαβ : 0 ≤ (α : ℝ) - (β : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hβα)
  have hrpow : dist y z ^ (α : ℝ) ≤ (2 : ℝ) ^ ((α : ℝ) - (β : ℝ)) * dist y z ^ (β : ℝ) := by
    by_cases h0 : dist y z = 0
    · rw [h0, Real.zero_rpow (NNReal.coe_pos.mpr hαpos).ne',
        Real.zero_rpow (NNReal.coe_pos.mpr hβpos).ne', mul_zero]
    · have hdpos : 0 < dist y z := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      conv_lhs =>
        rw [show (α : ℝ) = ((α : ℝ) - (β : ℝ)) + (β : ℝ) by ring, Real.rpow_add hdpos]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow dist_nonneg hdist_le2 hαβ) (by positivity)
  rw [Real.coe_toNNReal _ (by positivity)]
  calc dist (g y) (g z) ≤ (Cα : ℝ) * dist y z ^ (α : ℝ) := hdg
    _ ≤ (Cα : ℝ) * ((2 : ℝ) ^ ((α : ℝ) - (β : ℝ)) * dist y z ^ (β : ℝ)) := by gcongr
    _ = (Cα : ℝ) * (2 : ℝ) ^ ((α : ℝ) - (β : ℝ)) * dist y z ^ (β : ℝ) := by ring

private lemma cubic_rhs_holderOnWith {n : ℕ} {M₁ M₂ μ cbeta : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {C₁ C₂ β : ℝ≥0} {g₁ g₂ : ℝ^[n + 1] → ℝ} {S : Set ℝ^[n + 1]}
    (hg₁_bdd : ∀ x, |g₁ x| ≤ M₁) (hg₂_bdd : ∀ x, |g₂ x| ≤ M₂)
    (hg₁_hol : HolderOnWith C₁ β g₁ S) (hg₂_hol : HolderOnWith C₂ β g₂ S) :
    ∃ K : ℝ≥0, HolderOnWith K β
      (fun x ↦ μ * g₁ x ^ 3 + cbeta * g₁ x * g₂ x ^ 2 - g₁ x) S := by
  let L₁ : ℝ := |μ| * (3 * M₁ ^ 2) + |cbeta| * M₂ ^ 2 + 1
  let L₂ : ℝ := |cbeta| * M₁ * (2 * M₂)
  refine ⟨(L₁ * (C₁ : ℝ) + L₂ * (C₂ : ℝ)).toNNReal, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  have h1 : |g₁ y| ≤ M₁ := hg₁_bdd y
  have h2 : |g₁ z| ≤ M₁ := hg₁_bdd z
  have h3 : |g₂ y| ≤ M₂ := hg₂_bdd y
  have h4 : |g₂ z| ≤ M₂ := hg₂_bdd z
  have hcube : |g₁ y ^ 3 - g₁ z ^ 3| ≤ 3 * M₁ ^ 2 * |g₁ y - g₁ z| := by
    rw [show g₁ y ^ 3 - g₁ z ^ 3 = (g₁ y - g₁ z) * (g₁ y ^ 2 + g₁ y * g₁ z + g₁ z ^ 2) by ring,
      abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |g₁ y ^ 2 + g₁ y * g₁ z + g₁ z ^ 2|
        ≤ |g₁ y ^ 2 + g₁ y * g₁ z| + |g₁ z ^ 2| := abs_add_le _ _
      _ ≤ (|g₁ y ^ 2| + |g₁ y * g₁ z|) + |g₁ z ^ 2| := by gcongr; exact abs_add_le _ _
      _ = |g₁ y| ^ 2 + |g₁ y| * |g₁ z| + |g₁ z| ^ 2 := by
          rw [abs_sq, abs_sq, abs_mul, sq_abs (g₁ y), sq_abs (g₁ z)]
      _ ≤ M₁ ^ 2 + M₁ * M₁ + M₁ ^ 2 := by gcongr
      _ = 3 * M₁ ^ 2 := by ring
  have hmix : |g₁ y * g₂ y ^ 2 - g₁ z * g₂ z ^ 2| ≤
      M₂ ^ 2 * |g₁ y - g₁ z| + M₁ * (2 * M₂) * |g₂ y - g₂ z| := by
    rw [show g₁ y * g₂ y ^ 2 - g₁ z * g₂ z ^ 2 =
        (g₁ y - g₁ z) * g₂ y ^ 2 + g₁ z * (g₂ y + g₂ z) * (g₂ y - g₂ z) by ring]
    calc |(g₁ y - g₁ z) * g₂ y ^ 2 + g₁ z * (g₂ y + g₂ z) * (g₂ y - g₂ z)|
        ≤ |(g₁ y - g₁ z) * g₂ y ^ 2| + |g₁ z * (g₂ y + g₂ z) * (g₂ y - g₂ z)| := abs_add_le _ _
      _ = |g₂ y| ^ 2 * |g₁ y - g₁ z| + |g₁ z| * |g₂ y + g₂ z| * |g₂ y - g₂ z| := by
          rw [abs_mul, abs_mul, abs_mul, abs_sq, ← sq_abs]; ring
      _ ≤ M₂ ^ 2 * |g₁ y - g₁ z| + M₁ * (|g₂ y| + |g₂ z|) * |g₂ y - g₂ z| := by
          gcongr; exact abs_add_le _ _
      _ ≤ M₂ ^ 2 * |g₁ y - g₁ z| + M₁ * (2 * M₂) * |g₂ y - g₂ z| := by
          gcongr; linarith
  have hdiff : |(μ * g₁ y ^ 3 + cbeta * g₁ y * g₂ y ^ 2 - g₁ y) -
      (μ * g₁ z ^ 3 + cbeta * g₁ z * g₂ z ^ 2 - g₁ z)| ≤
      L₁ * |g₁ y - g₁ z| + L₂ * |g₂ y - g₂ z| := by
    rw [show (μ * g₁ y ^ 3 + cbeta * g₁ y * g₂ y ^ 2 - g₁ y) -
        (μ * g₁ z ^ 3 + cbeta * g₁ z * g₂ z ^ 2 - g₁ z) =
        μ * (g₁ y ^ 3 - g₁ z ^ 3) + cbeta * (g₁ y * g₂ y ^ 2 - g₁ z * g₂ z ^ 2) -
          (g₁ y - g₁ z) by ring]
    calc |μ * (g₁ y ^ 3 - g₁ z ^ 3) + cbeta * (g₁ y * g₂ y ^ 2 - g₁ z * g₂ z ^ 2) -
          (g₁ y - g₁ z)|
        ≤ |μ * (g₁ y ^ 3 - g₁ z ^ 3) + cbeta * (g₁ y * g₂ y ^ 2 - g₁ z * g₂ z ^ 2)| +
          |g₁ y - g₁ z| := abs_sub _ _
      _ ≤ |μ * (g₁ y ^ 3 - g₁ z ^ 3)| + |cbeta * (g₁ y * g₂ y ^ 2 - g₁ z * g₂ z ^ 2)| +
          |g₁ y - g₁ z| := by gcongr; exact abs_add_le _ _
      _ = |μ| * |g₁ y ^ 3 - g₁ z ^ 3| + |cbeta| * |g₁ y * g₂ y ^ 2 - g₁ z * g₂ z ^ 2| +
          |g₁ y - g₁ z| := by rw [abs_mul, abs_mul]
      _ ≤ |μ| * (3 * M₁ ^ 2 * |g₁ y - g₁ z|) +
          |cbeta| * (M₂ ^ 2 * |g₁ y - g₁ z| + M₁ * (2 * M₂) * |g₂ y - g₂ z|) +
          |g₁ y - g₁ z| := by gcongr
      _ = L₁ * |g₁ y - g₁ z| + L₂ * |g₂ y - g₂ z| := by dsimp only [L₁, L₂]; ring
  have hd1 := hg₁_hol.dist_le hy hz
  have hd2 := hg₂_hol.dist_le hy hz
  rw [Real.dist_eq] at hd1 hd2 ⊢
  rw [Real.coe_toNNReal _ (by dsimp only [L₁, L₂]; positivity)]
  calc |(μ * g₁ y ^ 3 + cbeta * g₁ y * g₂ y ^ 2 - g₁ y) -
        (μ * g₁ z ^ 3 + cbeta * g₁ z * g₂ z ^ 2 - g₁ z)|
      ≤ L₁ * |g₁ y - g₁ z| + L₂ * |g₂ y - g₂ z| := hdiff
    _ ≤ L₁ * ((C₁ : ℝ) * dist y z ^ (β : ℝ)) + L₂ * ((C₂ : ℝ) * dist y z ^ (β : ℝ)) := by
        have hL₁ : 0 ≤ L₁ := by dsimp only [L₁]; positivity
        have hL₂ : 0 ≤ L₂ := by dsimp only [L₂]; positivity
        gcongr
    _ = (L₁ * (C₁ : ℝ) + L₂ * (C₂ : ℝ)) * dist y z ^ (β : ℝ) := by ring

end DeGiorgiSchauder

/-! ### Higher-order $C^\infty$ elliptic bootstrap -/

section SmoothBootstrap

private lemma holderOnWith_of_contDiffOn_one {n : ℕ} {f : ℝ^[n + 1] → ℝ}
    {U : Opens ℝ^[n + 1]} (hf : ContDiffOn ℝ 1 f U) {x : ℝ^[n + 1]} (hx : x ∈ U) :
    ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) f T := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx)
  have hfc : ContinuousOn (fderiv ℝ f) (closedBall x r) :=
    (hf.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).mono hrU
  obtain ⟨L, hL⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hfc
  let K0 : ℝ≥0 := (max L 0).toNNReal
  have hlip : LipschitzOnWith K0 f (ball x r) := by
    refine (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ ((hf.differentiableOn one_ne_zero) y
        (hrU (ball_subset_closedBall hy))).differentiableAt
        (U.isOpen.mem_nhds (hrU (ball_subset_closedBall hy))))
      fun y hy ↦ ?_
    change ‖fderiv ℝ f y‖ ≤ (K0 : ℝ)
    rw [Real.coe_toNNReal _ (le_max_right L 0)]
    exact (hL y (ball_subset_closedBall hy)).trans (le_max_left _ _)
  let K : ℝ≥0 := ((K0 : ℝ) * (2 * max r 1) ^ (1 / 2 : ℝ)).toNNReal
  refine ⟨ball x r, ball_mem_nhds x hr, K, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  have hdist_le : dist y z ≤ 2 * max r 1 := by
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist y x + dist z x := by rw [dist_comm x z]
      _ ≤ r + r := add_le_add (le_of_lt hy) (le_of_lt hz)
      _ ≤ 2 * max r 1 := by linarith [le_max_left r 1]
  have hdist_lip : dist (f y) (f z) ≤ (K0 : ℝ) * dist y z := by
    simpa only [Real.dist_eq, edist_dist] using hlip.dist_le_mul y hy z hz
  have hsqrt : dist y z ≤ (2 * max r 1) ^ (1 / 2 : ℝ) * dist y z ^ ((1 / 2 : ℝ≥0) : ℝ) := by
    by_cases h0 : dist y z = 0
    · rw [h0, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.zero_rpow (by norm_num),
        mul_zero]
    · have hdpos : 0 < dist y z := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      have hpow : dist y z = dist y z ^ (1 / 2 : ℝ) * dist y z ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hdpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      have hle : dist y z ^ (1 / 2 : ℝ) ≤ (2 * max r 1) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hdist_le (by norm_num)
      have hcast : (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) := by push_cast; norm_num
      calc dist y z = dist y z ^ (1 / 2 : ℝ) * dist y z ^ (1 / 2 : ℝ) := hpow
        _ ≤ (2 * max r 1) ^ (1 / 2 : ℝ) * dist y z ^ ((1 / 2 : ℝ≥0) : ℝ) := by
            rw [← hcast]; exact mul_le_mul_of_nonneg_right hle (by positivity)
  rw [Real.coe_toNNReal _ (by positivity)]
  calc dist (f y) (f z) ≤ (K0 : ℝ) * dist y z := hdist_lip
    _ ≤ (K0 : ℝ) * ((2 * max r 1) ^ (1 / 2 : ℝ) * dist y z ^ ((1 / 2 : ℝ≥0) : ℝ)) := by gcongr
    _ = ((K0 : ℝ) * (2 * max r 1) ^ (1 / 2 : ℝ)) * dist y z ^ ((1 / 2 : ℝ≥0) : ℝ) := by ring

private lemma inner_gradient_apply_eq_fderiv {n : ℕ} {f : ℝ^[n + 1] → ℝ}
    {U : Opens ℝ^[n + 1]} (hf : ContDiffOn ℝ 1 f U) {x : ℝ^[n + 1]} (hx : x ∈ U)
    (e : ℝ^[n + 1]) :
    innerSL ℝ (∇ f x) e = fderiv ℝ f x e := by
  have hdiff : DifferentiableAt ℝ f x :=
    (hf.differentiableOn one_ne_zero x hx).differentiableAt (U.isOpen.mem_nhds hx)
  rw [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply]

private lemma hasWeakLineDerivOn_fderiv_of_contDiffOn {n : ℕ} {f : ℝ^[n + 1] → ℝ}
    {U B : Opens ℝ^[n + 1]} (hU : ContDiffOn ℝ 1 f U) (hB : IsCompact (closure (B : Set ℝ^[n + 1])))
    (hBU : closure (B : Set ℝ^[n + 1]) ⊆ U) (e : ℝ^[n + 1]) :
    ∃ (uB : H¹(B)) (dB : Lp ℝ 2 (volume.restrict (B : Set ℝ^[n + 1]))),
      (W1p.value uB : ℝ^[n + 1] → ℝ) =ᵐ[volume.restrict (B : Set ℝ^[n + 1])] f ∧
      (dB : ℝ^[n + 1] → ℝ) =ᵐ[volume.restrict (B : Set ℝ^[n + 1])]
        (fun x ↦ fderiv ℝ f x e) ∧
      HasWeakLineDerivOn volume B (W1p.value uB) dB e := by
  obtain ⟨uB, huB, hgB⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (p := 2) U.isOpen hU hB subset_closure hBU
  have hdc : ContinuousOn (fun x ↦ fderiv ℝ f x e) (closure (B : Set ℝ^[n + 1])) :=
    ((hU.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).clm_apply continuousOn_const).mono hBU
  have hd_mem : MemLp (fun x ↦ fderiv ℝ f x e) 2 (volume.restrict (B : Set ℝ^[n + 1])) :=
    hdc.memLp_restrict_of_subset_isCompact hB B.isOpen.measurableSet subset_closure 2
  let dB := hd_mem.toLp (fun x ↦ fderiv ℝ f x e)
  have hdB : (dB : ℝ^[n + 1] → ℝ) =ᵐ[volume.restrict (B : Set ℝ^[n + 1])]
      fun x ↦ fderiv ℝ f x e := hd_mem.coeFn_toLp
  have hline := (W1p.hasWeakFDerivOn uB).hasWeakLineDerivOn e
  have hcongr : (fun x ↦ innerSL ℝ (W1p.gradient uB x) e)
      =ᵐ[volume.restrict (B : Set ℝ^[n + 1])] dB := by
    filter_upwards [ae_restrict_mem B.isOpen.measurableSet, hgB, hdB] with x hxB hgx hdx
    have hxU : x ∈ (U : Set ℝ^[n + 1]) := hBU (subset_closure hxB)
    rw [hgx, hdx]
    exact inner_gradient_apply_eq_fderiv hU hxU e
  exact ⟨uB, dB, huB, hdB, hline.congr_ae_deriv hcongr⟩

private lemma fderiv_eq_sum_basis_dual {n : ℕ} {g : ℝ^[n + 1] → ℝ} (x : ℝ^[n + 1]) :
    fderiv ℝ g x = ∑ i : Fin (n + 1),
      fderiv ℝ g x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) •
        InnerProductSpace.toDual ℝ ℝ^[n + 1] (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  ext v
  simp only [sum_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  have hv : v = ∑ i : Fin (n + 1), ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma contDiffOn_add_two_of_laplacian_eq {n : ℕ} (k : ℕ) :
    ∀ (U : Opens ℝ^[n + 1]) (g f : ℝ^[n + 1] → ℝ),
      ContDiffOn ℝ 2 g U → ContDiffOn ℝ ((k : ℕ∞) + 1) f U →
      (∀ x ∈ U, -Δ g x = f x) → ContDiffOn ℝ ((k : ℕ∞) + 2) g U := by
  induction k with
  | zero =>
    intro U g _ hg _ _
    simpa using hg
  | succ k ih =>
    intro U g f hg hf hpde
    rw [U.isOpen.contDiffOn_iff]
    intro x₀ hx₀
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx₀)
    let B : Opens ℝ^[n + 1] := ⟨ball x₀ r, isOpen_ball⟩
    have hB : IsCompact (closure (B : Set ℝ^[n + 1])) :=
      (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
    have hBU : closure (B : Set ℝ^[n + 1]) ⊆ U := closure_ball_subset_closedBall.trans hrU
    have hB_le : B ≤ U := subset_closure.trans hBU
    have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1 + 1))
    have hg1 : ContDiffOn ℝ 1 g U := hg.of_le one_le_two
    let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    have hderiv_cd : ∀ i : Fin (n + 1),
        ContDiffOn ℝ ((k : ℕ∞) + 2) (fun x ↦ fderiv ℝ g x (b i)) B := fun i ↦ by
      let e := b i
      let d : ℝ^[n + 1] → ℝ := fun x ↦ fderiv ℝ g x e
      let df : ℝ^[n + 1] → ℝ := fun x ↦ fderiv ℝ f x e
      have hd1 : ContDiffOn ℝ 1 d U :=
        (hg.fderiv_of_isOpen U.isOpen (by norm_num)).clm_apply contDiffOn_const
      have hdf : ContDiffOn ℝ ((k : ℕ∞) + 1) df U :=
        (hf.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const
      obtain ⟨uB, -, huB, -, hline_u⟩ := hasWeakLineDerivOn_fderiv_of_contDiffOn hg1 hB hBU e
      obtain ⟨dB, -, hdB, -, hline_d⟩ := hasWeakLineDerivOn_fderiv_of_contDiffOn hd1 hB hBU e
      obtain ⟨fB, dfB, hfB, hdfB, hline_f⟩ :=
        hasWeakLineDerivOn_fderiv_of_contDiffOn hf1 hB hBU e
      have hline_ud : HasWeakLineDerivOn volume B (W1p.value uB) (W1p.value dB) e := by
        obtain ⟨uB', gB', huB', hgB', hline'⟩ :=
          hasWeakLineDerivOn_fderiv_of_contDiffOn hg1 hB hBU e
        have heq_u : uB = uB' := W1p.ext_value (Lp.ext (huB.trans huB'.symm))
        subst heq_u
        exact hline'.congr_ae_deriv (hgB'.trans hdB.symm)
      have hΔg_mem : MemLp (Δ g) 2 (volume.restrict (B : Set ℝ^[n + 1])) := by
        have hΔc : ContinuousOn (Δ g) (closure (B : Set ℝ^[n + 1])) :=
          (hg.continuousOn_laplacian U.isOpen).mono hBU
        exact hΔc.memLp_restrict_of_subset_isCompact hB B.isOpen.measurableSet subset_closure 2
      have huB_weak : ∀ v : H₀¹(B),
          PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 uB
            (v : H¹(B)) =
            ∫ x in B, W1p.value fB x * W1p.value (v : H¹(B)) x := fun v ↦ by
        rw [PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul (hg.mono hB_le)
          huB hΔg_mem v]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem B.isOpen.measurableSet, hfB] with x hxB hfx
        rw [hfx, hpde x (hB_le hxB)]
      have hdB_weak : ∀ v : H₀¹(B),
          PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 dB
            (v : H¹(B)) =
            ∫ x in B, df x * W1p.value (v : H¹(B)) x := fun v ↦ by
        rw [PDE.energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn huB_weak hline_ud hline_f v]
        refine integral_congr_ae ?_
        filter_upwards [hdfB] with x hdx
        rw [hdx]
      have hdf_mem : MemLp df 2 (volume.restrict (B : Set ℝ^[n + 1])) :=
        ((hdf.continuousOn.mono hBU).memLp_restrict_of_subset_isCompact hB B.isOpen.measurableSet
          subset_closure 2)
      have hdf_loc : ∀ x ∈ B, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) df T :=
        fun x hx ↦ holderOnWith_of_contDiffOn_one (hdf.of_le (by simp)) (hB_le hx)
      have hschauder := PDE.contDiffOn_preciseRepresentative_and_neg_laplacian_eq
        (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1)
        hdf_mem hdB_weak le_rfl hdf_loc
      have heq_d : EqOn (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value dB)) d B :=
        TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn B.isOpen
          (W1p.hasWeakFDerivOn dB).locallyIntegrableOn hdB (hd1.continuousOn.mono hB_le)
      have hd_cd2 : ContDiffOn ℝ 2 d B := hschauder.1.congr fun _ hx ↦ (heq_d hx).symm
      have hd_pde : ∀ x ∈ B, -Δ d x = df x := fun x hx ↦ by
        have hloc := (laplacian_congr_nhds
          (Filter.eventually_of_mem (B.isOpen.mem_nhds hx) heq_d)).self_of_nhds
        rw [← hloc]
        exact hschauder.2 x hx
      exact ih B d df hd_cd2 (hdf.mono hB_le) hd_pde
    have hfd_cd : ContDiffOn ℝ ((k : ℕ∞) + 2) (fderiv ℝ g) B := by
      have hsum : ContDiffOn ℝ ((k : ℕ∞) + 2)
          (fun x ↦ ∑ i : Fin (n + 1),
            fderiv ℝ g x (b i) • InnerProductSpace.toDual ℝ ℝ^[n + 1] (b i)) B :=
        ContDiffOn.sum fun i _ ↦ (hderiv_cd i).smul contDiffOn_const
      exact hsum.congr fun x _ ↦ fderiv_eq_sum_basis_dual x
    have hg_cdB : ContDiffOn ℝ (((k : ℕ∞) + 2) + 1) g B := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen B.isOpen]
      refine ⟨(hg1.differentiableOn one_ne_zero).mono hB_le, by simp, hfd_cd⟩
    have hg_at : ContDiffAt ℝ (((k : ℕ∞) + 2) + 1) g x₀ :=
      hg_cdB.contDiffAt (B.isOpen.mem_nhds (mem_ball_self hr))
    have hcast : (((k : ℕ∞) + 2 : WithTop ℕ∞) + 1) = (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 2 := by
      push_cast; ring
    exact hcast ▸ hg_at

private lemma coupled_cubic_smooth_bootstrap {n : ℕ} (μ₁ μ₂ cbeta : ℝ)
    {g₁ g₂ : ℝ^[n + 1] → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hpde₁ : ∀ x : ℝ^[n + 1], -Δ g₁ x + g₁ x = μ₁ * g₁ x ^ 3 + cbeta * g₁ x * g₂ x ^ 2)
    (hpde₂ : ∀ x : ℝ^[n + 1], -Δ g₂ x + g₂ x = μ₂ * g₂ x ^ 3 + cbeta * g₁ x ^ 2 * g₂ x) :
    ContDiff ℝ ∞ g₁ ∧ ContDiff ℝ ∞ g₂ := by
  have hm : ∀ m : ℕ, ContDiff ℝ ((m : ℕ∞) + 2) g₁ ∧ ContDiff ℝ ((m : ℕ∞) + 2) g₂ := by
    intro m
    induction m with
    | zero => simpa using ⟨hg₁, hg₂⟩
    | succ m ih =>
      let f₁ : ℝ^[n + 1] → ℝ := fun x ↦ μ₁ * g₁ x ^ 3 + cbeta * g₁ x * g₂ x ^ 2 - g₁ x
      let f₂ : ℝ^[n + 1] → ℝ := fun x ↦ μ₂ * g₂ x ^ 3 + cbeta * g₁ x ^ 2 * g₂ x - g₂ x
      have hf₁ : ContDiff ℝ ((m : ℕ∞) + 2) f₁ :=
        (((contDiff_const.mul (ih.1.pow 3)).add
          ((contDiff_const.mul ih.1).mul (ih.2.pow 2))).sub ih.1)
      have hf₂ : ContDiff ℝ ((m : ℕ∞) + 2) f₂ :=
        (((contDiff_const.mul (ih.2.pow 3)).add
          ((contDiff_const.mul (ih.1.pow 2)).mul ih.2)).sub ih.2)
      have hcast_f : (((m : ℕ∞) + 2 : WithTop ℕ∞)) = (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 := by
        push_cast; ring
      have hg₁' := contDiffOn_add_two_of_laplacian_eq (m + 1) ⊤Ω[n + 1] g₁ f₁
        hg₁.contDiffOn (hcast_f ▸ hf₁.contDiffOn)
        fun x _ ↦ by dsimp only [f₁]; linarith [hpde₁ x]
      have hg₂' := contDiffOn_add_two_of_laplacian_eq (m + 1) ⊤Ω[n + 1] g₂ f₂
        hg₂.contDiffOn (hcast_f ▸ hf₂.contDiffOn)
        fun x _ ↦ by dsimp only [f₂]; linarith [hpde₂ x]
      rw [Opens.coe_top, contDiffOn_univ] at hg₁' hg₂'
      exact ⟨hg₁', hg₂'⟩
  rw [contDiff_infty, contDiff_infty]
  exact ⟨fun m ↦ (hm m).1.of_le le_self_add, fun m ↦ (hm m).2.of_le le_self_add⟩

end SmoothBootstrap

/-! ### Strong minimum principle positivity and exponential decay -/

section PositivityAndDecay

private lemma pos_and_exp_of_nonneg_pde {n : ℕ} (μ cbeta : ℝ)
    {u : H¹(⊤Ω[n + 1])} {g₁ g₂ : ℝ^[n + 1] → ℝ} (hu_ne : u ≠ 0)
    (hu_nn : ∀ᵐ x : ℝ^[n + 1], 0 ≤ W1p.value u x)
    (hug₁ : (W1p.value u : ℝ^[n + 1] → ℝ) =ᵐ[volume] g₁)
    (hg₁_cd : ContDiff ℝ 2 g₁) (hg₂_cont : Continuous g₂)
    (hpde₁ : ∀ x : ℝ^[n + 1], -Δ g₁ x + g₁ x = μ * g₁ x ^ 3 + cbeta * g₁ x * g₂ x ^ 2)
    (hg₁_lim : Tendsto g₁ (cocompact ℝ^[n + 1]) (𝓝 0))
    (hg₂_lim : Tendsto g₂ (cocompact ℝ^[n + 1]) (𝓝 0)) :
    (∀ x : ℝ^[n + 1], 0 < g₁ x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ^[n + 1], g₁ x ≤ C * Real.exp (-(1 / 2) * ‖x‖) := by
  have hg₁_nn : ∀ x : ℝ^[n + 1], 0 ≤ g₁ x := fun x ↦ by
    by_contra hlt; push Not at hlt
    have hpos : 0 < volume {y : ℝ^[n + 1] | g₁ y < 0} :=
      (isOpen_lt hg₁_cd.continuous continuous_const).measure_pos volume ⟨x, hlt⟩
    have hae_g : ∀ᵐ y : ℝ^[n + 1], 0 ≤ g₁ y := by
      filter_upwards [hu_nn, hug₁] with y hy hgy; rwa [← hgy]
    have hzero : volume {y : ℝ^[n + 1] | g₁ y < 0} = 0 := by
      simpa only [not_le] using (ae_iff.mp hae_g)
    exact hpos.ne' hzero
  have hg₁_pos : ∀ x : ℝ^[n + 1], 0 < g₁ x := fun a ↦ by
    rcases eq_or_lt_of_le (hg₁_nn a) with ha0 | hpos
    · exfalso
      let c : ℝ^[n + 1] → ℝ := fun x ↦ max (1 - μ * g₁ x ^ 2 - cbeta * g₂ x ^ 2) 0
      have hc_cont : Continuous c :=
        ((continuous_const.sub (continuous_const.mul (hg₁_cd.continuous.pow 2))).sub
          (continuous_const.mul (hg₂_cont.pow 2))).max continuous_const
      have hconst := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
        (u := g₁) (b := fun _ ↦ (0 : ℝ^[n + 1])) (c := c)
        isOpen_univ (mem_univ a) isPreconnected_univ (fun x _ ↦ hg₁_cd.contDiffAt)
        (fun _ _ ↦ le_max_right _ _)
        (fun x _ ↦ hc_cont.continuousAt.isBoundedUnder_le)
        (fun _ _ ↦ isBoundedUnder_const)
        (fun x _ ↦ by
          simp only [map_zero, add_zero]
          have hlap : Δ g₁ x = (1 - μ * g₁ x ^ 2 - cbeta * g₂ x ^ 2) * g₁ x := by
            linarith [hpde₁ x]
          rw [hlap]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hg₁_nn x))
        ha0.symm.le (fun x _ ↦ ha0 ▸ hg₁_nn x)
      have hval0 : W1p.value u = 0 := by
        apply Lp.ext
        have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[n + 1] : Set ℝ^[n + 1]))
        have hu0 : (W1p.value u : ℝ^[n + 1] → ℝ) =ᵐ[volume.restrict (⊤Ω[n + 1] : Set ℝ^[n + 1])]
            0 := by
          refine ae_restrict_of_ae ?_
          filter_upwards [hug₁] with x hgx
          rw [hgx, Pi.zero_apply]
          simpa only [Function.const_apply, ← ha0] using hconst (mem_univ x)
        exact hu0.trans hz.symm
      exact hu_ne (W1p.ext_value (hval0.trans W1p.value_zero.symm))
    · exact hpos
  obtain ⟨M, _, hg₁_bdd⟩ := bdd_of_continuous_tendsto_cocompact hg₁_cd.continuous hg₁_lim
  have hpot_lim : Tendsto (fun x : ℝ^[n + 1] ↦ μ * g₁ x ^ 2 + cbeta * g₂ x ^ 2)
      (cocompact ℝ^[n + 1]) (𝓝 0) := by
    simpa only [pow_two, mul_zero, add_zero] using
      ((hg₁_lim.pow 2).const_mul μ).add ((hg₂_lim.pow 2).const_mul cbeta)
  have hev := (cobounded_eq_cocompact (α := ℝ^[n + 1]) ▸ hpot_lim).eventually
    (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 3 / 4 by norm_num))
  obtain ⟨R0, -, hR0⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  let R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  let C : ℝ := max M 1 * Real.exp (R / 2)
  refine ⟨hg₁_pos, C, by positivity, fun x ↦ ?_⟩
  by_cases hx : R ≤ ‖x‖
  · have hdec := le_mul_exp_of_mul_le_laplacian (u := g₁)
      (V := fun y ↦ 1 - μ * g₁ y ^ 2 - cbeta * g₂ y ^ 2) (R := R) (c := 1 / 2) (M := max M 1)
      hRpos (by norm_num) (by positivity) hg₁_cd.continuous.continuousOn
      (fun y _ ↦ hg₁_cd.contDiffAt)
      (fun y hy ↦ by
        have hlt : |μ * g₁ y ^ 2 + cbeta * g₂ y ^ 2| < 3 / 4 := by
          have := hR0 (show R0 ≤ ‖y‖ from le_of_lt (lt_of_le_of_lt (le_max_left R0 1) hy))
          simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using this
        have hle := (abs_lt.mp hlt).2
        linarith)
      (fun y _ ↦ by linarith [hpde₁ y])
      (fun y _ ↦ (le_abs_self (g₁ y)).trans ((hg₁_bdd y).trans (le_max_left M 1)))
      hg₁_lim hx
    refine hdec.trans_eq ?_; dsimp only [C]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · push Not at hx
    have h1 : g₁ x ≤ max M 1 := (le_abs_self (g₁ x)).trans ((hg₁_bdd x).trans (le_max_left M 1))
    have h2 : (1 : ℝ) ≤ Real.exp (R / 2) * Real.exp (-(1 / 2) * ‖x‖) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc g₁ x ≤ max M 1 * 1 := by linarith
      _ ≤ max M 1 * (Real.exp (R / 2) * Real.exp (-(1 / 2) * ‖x‖)) := by gcongr
      _ = C * Real.exp (-(1 / 2) * ‖x‖) := by dsimp only [C]; ring

end PositivityAndDecay

/-! ### Public regularity, positivity, and decay theorems -/

section PublicAPI

private lemma memLp_restrict_top {N : ℕ} {f : ℝ^[N] → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) : MemLp f p (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using hf

private lemma ae_eq_restrict_top {N : ℕ} {f g : ℝ^[N] → ℝ} (h : f =ᵐ[volume] g) :
    f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g :=
  h.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))

private lemma c2_and_pde_of_weak_cubic_succ {n : ℕ} (hn : n + 1 = 2 ∨ n + 1 = 3)
    (μ₁ μ₂ β : ℝ) {u v : H¹(⊤Ω[n + 1])}
    (hsol : IsWeakCubicSystemSol μ₁ μ₂ β u v) :
    let g₁ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
    let g₂ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v)
    ContDiff ℝ 2 g₁ ∧ ContDiff ℝ 2 g₂ ∧
      ((W1p.value u : ℝ^[n + 1] → ℝ) =ᵐ[volume] g₁) ∧
      ((W1p.value v : ℝ^[n + 1] → ℝ) =ᵐ[volume] g₂) ∧
      (∀ x : ℝ^[n + 1], -Δ g₁ x + g₁ x = μ₁ * g₁ x ^ 3 + β * g₁ x * g₂ x ^ 2) ∧
      (∀ x : ℝ^[n + 1], -Δ g₂ x + g₂ x = μ₂ * g₂ x ^ 3 + β * g₁ x ^ 2 * g₂ x) ∧
      Tendsto g₁ (cocompact ℝ^[n + 1]) (𝓝 0) ∧
      Tendsto g₂ (cocompact ℝ^[n + 1]) (𝓝 0) := by
  dsimp only
  let g₁ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
  let g₂ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v)
  have hug₁ : (W1p.value u : ℝ^[n + 1] → ℝ) =ᵐ[volume] g₁ :=
    (W1p.ae_eq_preciseRepresentative u).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  have hug₂ : (W1p.value v : ℝ^[n + 1] → ℝ) =ᵐ[volume] g₂ :=
    (W1p.ae_eq_preciseRepresentative v).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  let fu₁ : ℝ^[n + 1] → ℝ := fun x ↦
    μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2 - W1p.value u x
  let fu₂ : ℝ^[n + 1] → ℝ := fun x ↦
    μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x - W1p.value v x
  let fg₁ : ℝ^[n + 1] → ℝ := fun x ↦ μ₁ * g₁ x ^ 3 + β * g₁ x * g₂ x ^ 2 - g₁ x
  let fg₂ : ℝ^[n + 1] → ℝ := fun x ↦ μ₂ * g₂ x ^ 3 + β * g₁ x ^ 2 * g₂ x - g₂ x
  have hfu₁_mem : MemLp fu₁ 2 (volume.restrict ⊤Ω[n + 1]) :=
    memLp_restrict_top (memLp_two_cubic_rhs hn μ₁ β u v)
  have hfu₂_mem : MemLp fu₂ 2 (volume.restrict ⊤Ω[n + 1]) :=
    memLp_restrict_top
      ((memLp_two_cubic_rhs hn μ₂ β v u).ae_eq (Eventually.of_forall fun _ ↦ by ring))
  have hfg₁_ae : fu₁ =ᵐ[volume] fg₁ :=
    hug₁.mp (hug₂.mono fun _ h2 h1 ↦ by dsimp only [fu₁, fg₁]; rw [h1, h2])
  have hfg₂_ae : fu₂ =ᵐ[volume] fg₂ :=
    hug₁.mp (hug₂.mono fun _ h2 h1 ↦ by dsimp only [fu₂, fg₂]; rw [h1, h2])
  have hfg₁_mem : MemLp fg₁ 2 (volume.restrict ⊤Ω[n + 1]) :=
    hfu₁_mem.ae_eq (ae_eq_restrict_top hfg₁_ae)
  have hfg₂_mem : MemLp fg₂ 2 (volume.restrict ⊤Ω[n + 1]) :=
    hfu₂_mem.ae_eq (ae_eq_restrict_top hfg₂_ae)
  have hweak_u : ∀ φ : H₀¹(⊤Ω[n + 1]),
      PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 u
        (φ : H¹(⊤Ω[n + 1])) =
        ∫ x in ⊤Ω[n + 1], fu₁ x * W1p.value (φ : H¹(⊤Ω[n + 1])) x :=
    fun φ ↦ (hsol.energyFormH1_eq φ).1
  have hweak_v : ∀ φ : H₀¹(⊤Ω[n + 1]),
      PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 v
        (φ : H¹(⊤Ω[n + 1])) =
        ∫ x in ⊤Ω[n + 1], fu₂ x * W1p.value (φ : H¹(⊤Ω[n + 1])) x :=
    fun φ ↦ (hsol.energyFormH1_eq φ).2
  have hweak_fg₁ : ∀ φ : H₀¹(⊤Ω[n + 1]),
      PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 u
        (φ : H¹(⊤Ω[n + 1])) =
        ∫ x in ⊤Ω[n + 1], fg₁ x * W1p.value (φ : H¹(⊤Ω[n + 1])) x := fun φ ↦
    (hweak_u φ).trans (integral_congr_ae ((ae_eq_restrict_top hfg₁_ae).mono fun _ hx ↦ by
      dsimp only; rw [hx]))
  have hweak_fg₂ : ∀ φ : H₀¹(⊤Ω[n + 1]),
      PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 v
        (φ : H¹(⊤Ω[n + 1])) =
        ∫ x in ⊤Ω[n + 1], fg₂ x * W1p.value (φ : H¹(⊤Ω[n + 1])) x := fun φ ↦
    (hweak_v φ).trans (integral_congr_ae ((ae_eq_restrict_top hfg₂_ae).mono fun _ hx ↦ by
      dsimp only; rw [hx]))
  obtain ⟨C₁, α₁, hα₁_pos, hα₁_le, hg₁_hol, hg₁_lim⟩ :=
    degiorgi_holder_and_decay_two hn (u := u) (fu := fu₁) hfu₁_mem hweak_u
  obtain ⟨C₂, α₂, hα₂_pos, hα₂_le, hg₂_hol, hg₂_lim⟩ :=
    degiorgi_holder_and_decay_two hn (u := v) (fu := fu₂) hfu₂_mem hweak_v
  have hg₁_cont : Continuous g₁ := hg₁_hol.continuous hα₁_pos
  have hg₂_cont : Continuous g₂ := hg₂_hol.continuous hα₂_pos
  obtain ⟨M₁, hM₁, hg₁_bdd⟩ := bdd_of_continuous_tendsto_cocompact hg₁_cont hg₁_lim
  obtain ⟨M₂, hM₂, hg₂_bdd⟩ := bdd_of_continuous_tendsto_cocompact hg₂_cont hg₂_lim
  let γ : ℝ≥0 := min α₁ α₂ / 2
  have hγ_pos : 0 < γ := half_pos (lt_min hα₁_pos hα₂_pos)
  have hγ_lt1 : γ < 1 :=
    (half_lt_self (lt_min hα₁_pos hα₂_pos)).trans_le ((min_le_left _ _).trans hα₁_le)
  have hγ_le₁ : γ ≤ α₁ :=
    (half_lt_self (lt_min hα₁_pos hα₂_pos)).le.trans (min_le_left _ _)
  have hγ_le₂ : γ ≤ α₂ :=
    (half_lt_self (lt_min hα₁_pos hα₂_pos)).le.trans (min_le_right _ _)
  have hfg₁_loc : ∀ x ∈ (⊤Ω[n + 1] : Set ℝ^[n + 1]),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K γ fg₁ T := fun x _ ↦ by
    obtain ⟨K, hK⟩ := cubic_rhs_holderOnWith hM₁ hM₂ hg₁_bdd hg₂_bdd
      (holderWith_shrink_exp hα₁_pos hγ_pos hγ_le₁ hg₁_hol x)
      (holderWith_shrink_exp hα₂_pos hγ_pos hγ_le₂ hg₂_hol x)
    exact ⟨ball x 1, ball_mem_nhds x zero_lt_one, K, hK⟩
  have hfg₂_loc : ∀ x ∈ (⊤Ω[n + 1] : Set ℝ^[n + 1]),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K γ fg₂ T := fun x _ ↦ by
    obtain ⟨K, hK⟩ := cubic_rhs_holderOnWith (μ := μ₂) (cbeta := β) hM₂ hM₁ hg₂_bdd hg₁_bdd
      (holderWith_shrink_exp hα₂_pos hγ_pos hγ_le₂ hg₂_hol x)
      (holderWith_shrink_exp hα₁_pos hγ_pos hγ_le₁ hg₁_hol x)
    have hfg₂_eq : fg₂ = fun z ↦ μ₂ * g₂ z ^ 3 + β * g₂ z * g₁ z ^ 2 - g₂ z :=
      funext fun z ↦ by dsimp only [fg₂]; ring
    exact ⟨ball x 1, ball_mem_nhds x zero_lt_one, K, hfg₂_eq ▸ hK⟩
  have hs₁ := PDE.contDiffOn_preciseRepresentative_and_neg_laplacian_eq hγ_pos hγ_lt1
    hfg₁_mem hweak_fg₁ le_rfl hfg₁_loc
  have hs₂ := PDE.contDiffOn_preciseRepresentative_and_neg_laplacian_eq hγ_pos hγ_lt1
    hfg₂_mem hweak_fg₂ le_rfl hfg₂_loc
  have hg₁_cd2 : ContDiff ℝ 2 g₁ :=
    contDiffOn_univ.mp (Opens.coe_top (α := ℝ^[n + 1]) ▸ hs₁.1)
  have hg₂_cd2 : ContDiff ℝ 2 g₂ :=
    contDiffOn_univ.mp (Opens.coe_top (α := ℝ^[n + 1]) ▸ hs₂.1)
  have hpde₁ : ∀ x : ℝ^[n + 1], -Δ g₁ x + g₁ x = μ₁ * g₁ x ^ 3 + β * g₁ x * g₂ x ^ 2 :=
    fun x ↦ by have h := hs₁.2 x (mem_univ x); dsimp only [fg₁] at h; linarith
  have hpde₂ : ∀ x : ℝ^[n + 1], -Δ g₂ x + g₂ x = μ₂ * g₂ x ^ 3 + β * g₁ x ^ 2 * g₂ x :=
    fun x ↦ by have h := hs₂.2 x (mem_univ x); dsimp only [fg₂] at h; linarith
  exact ⟨hg₁_cd2, hg₂_cd2, hug₁, hug₂, hpde₁, hpde₂, hg₁_lim, hg₂_lim⟩

private lemma exists_classical_pos_smooth_succ {n : ℕ} (hn : n + 1 = 2 ∨ n + 1 = 3)
    (μ₁ μ₂ β : ℝ) {u v : H¹(⊤Ω[n + 1])}
    (hsol : IsWeakCubicSystemSol μ₁ μ₂ β u v)
    (hu_ne : u ≠ 0) (hv_ne : v ≠ 0)
    (hu_nn : ∀ᵐ x : ℝ^[n + 1], 0 ≤ W1p.value u x)
    (hv_nn : ∀ᵐ x : ℝ^[n + 1], 0 ≤ W1p.value v x) :
    ContDiff ℝ ∞ (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)) ∧
      ContDiff ℝ ∞ (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v)) ∧
      ((W1p.value u : ℝ^[n + 1] → ℝ) =ᵐ[volume]
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)) ∧
      ((W1p.value v : ℝ^[n + 1] → ℝ) =ᵐ[volume]
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v)) ∧
      (∀ x : ℝ^[n + 1],
        0 < TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x ∧
        0 < TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v) x) ∧
      (∀ x : ℝ^[n + 1],
        -Δ (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)) x +
          TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x =
        μ₁ * TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x ^ 3 +
          β * TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x *
            TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v) x ^ 2) ∧
      (∀ x : ℝ^[n + 1],
        -Δ (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v)) x +
          TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v) x =
        μ₂ * TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v) x ^ 3 +
          β * TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x ^ 2 *
            TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v) x) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u))
        (cocompact ℝ^[n + 1]) (𝓝 0) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v))
        (cocompact ℝ^[n + 1]) (𝓝 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ^[n + 1],
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x ≤
          C * Real.exp (-(1 / 2) * ‖x‖) ∧
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v) x ≤
          C * Real.exp (-(1 / 2) * ‖x‖) := by
  obtain ⟨hg₁_cd2, hg₂_cd2, hug₁, hug₂, hpde₁, hpde₂, hg₁_lim, hg₂_lim⟩ :=
    c2_and_pde_of_weak_cubic_succ hn μ₁ μ₂ β hsol
  obtain ⟨hg₁_inf, hg₂_inf⟩ :=
    coupled_cubic_smooth_bootstrap μ₁ μ₂ β hg₁_cd2 hg₂_cd2 hpde₁ hpde₂
  obtain ⟨hg₁_pos, C₁_exp, hC₁_pos, hexp₁⟩ :=
    pos_and_exp_of_nonneg_pde μ₁ β hu_ne hu_nn hug₁ hg₁_cd2 hg₂_cd2.continuous
      hpde₁ hg₁_lim hg₂_lim
  obtain ⟨hg₂_pos, C₂_exp, hC₂_pos, hexp₂⟩ :=
    pos_and_exp_of_nonneg_pde μ₂ β hv_ne hv_nn hug₂ hg₂_cd2 hg₁_cd2.continuous
      (fun x ↦ by linear_combination (norm := ring) hpde₂ x) hg₂_lim hg₁_lim
  refine ⟨hg₁_inf, hg₂_inf, hug₁, hug₂, fun x ↦ ⟨hg₁_pos x, hg₂_pos x⟩,
    hpde₁, hpde₂, hg₁_lim, hg₂_lim, max C₁_exp C₂_exp, lt_max_of_lt_left hC₁_pos, fun x ↦ ⟨?_, ?_⟩⟩
  · exact (hexp₁ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact (hexp₂ x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **Elliptic regularity, strict positivity, and exponential decay for the coupled cubic system**:
every nonzero a.e.-nonnegative $H^1(\mathbb{R}^N)$ weak solution $(u, v)$ ($N \in \{2, 3\}$) of
`IsWeakCubicSystemSol` agrees almost everywhere with its precise representatives, which
are smooth ($C^\infty$), globally strictly positive, solve the system classically everywhere on
$\mathbb{R}^N$, tend to $0$ at infinity, and decay exponentially at rate $e^{-\|x\|/2}$. -/
theorem exists_classical_pos_smooth_of_isWeakCubicSystemSol
    {N : ℕ} (hN : N = 2 ∨ N = 3) (μ₁ μ₂ β : ℝ) {u v : H¹(⊤Ω[N])}
    (hsol : IsWeakCubicSystemSol μ₁ μ₂ β u v)
    (hu_ne : u ≠ 0) (hv_ne : v ≠ 0)
    (hu_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value u x)
    (hv_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value v x) :
    let g₁ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
    let g₂ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v)
    ContDiff ℝ ∞ g₁ ∧ ContDiff ℝ ∞ g₂ ∧
      ((W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] g₁) ∧
      ((W1p.value v : ℝ^[N] → ℝ) =ᵐ[volume] g₂) ∧
      (∀ x : ℝ^[N], 0 < g₁ x ∧ 0 < g₂ x) ∧
      (∀ x : ℝ^[N], -Δ g₁ x + g₁ x = μ₁ * g₁ x ^ 3 + β * g₁ x * g₂ x ^ 2) ∧
      (∀ x : ℝ^[N], -Δ g₂ x + g₂ x = μ₂ * g₂ x ^ 3 + β * g₁ x ^ 2 * g₂ x) ∧
      Tendsto g₁ (cocompact ℝ^[N]) (𝓝 0) ∧
      Tendsto g₂ (cocompact ℝ^[N]) (𝓝 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ^[N],
        g₁ x ≤ C * Real.exp (-(1 / 2) * ‖x‖) ∧
        g₂ x ≤ C * Real.exp (-(1 / 2) * ‖x‖) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact exists_classical_pos_smooth_succ hN μ₁ μ₂ β hsol hu_ne hv_ne hu_nn hv_nn

/-- **Elliptic regularity, strict positivity, and exponential decay for the common-potential
normalised system**: every pair of nonzero a.e.-nonnegative weak solutions $(y_1, y_2)$
($N \in \{2, 3\}$, $0 < \beta < \min\{\mu_1, \mu_2\}$) of `IsWeakCommonPotSol` agrees
almost everywhere with its smooth ($C^\infty$) globally positive precise representatives solving
$-\Delta y_i + (1 - \varepsilon(\theta_1 y_1^2 + \theta_2 y_2^2)) y_i = \delta y_i^3$ classically
on $\mathbb{R}^N$, tending to $0$ at infinity, and decaying exponentially at rate $e^{-\|x\|/2}$.
-/
theorem exists_classical_pos_smooth_of_isWeakCommonPotSol
    {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ} (hβ : 0 < β) (hmin : β < min μ₁ μ₂)
    {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_ne : y₁ ≠ 0) (hy₂_ne : y₂ ≠ 0)
    (hy₁_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value y₁ x)
    (hy₂_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value y₂ x) :
    let g₁ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₁)
    let g₂ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₂)
    let δ := normDelta μ₁ μ₂ β
    let ε := normEps μ₁ μ₂ β
    let θ₁ := normTheta₁ μ₁ μ₂ β
    let θ₂ := normTheta₂ μ₁ μ₂ β
    ContDiff ℝ ∞ g₁ ∧ ContDiff ℝ ∞ g₂ ∧
      ((W1p.value y₁ : ℝ^[N] → ℝ) =ᵐ[volume] g₁) ∧
      ((W1p.value y₂ : ℝ^[N] → ℝ) =ᵐ[volume] g₂) ∧
      (∀ x : ℝ^[N], 0 < g₁ x ∧ 0 < g₂ x) ∧
      (∀ x : ℝ^[N], -Δ g₁ x + (1 - ε * (θ₁ * g₁ x ^ 2 + θ₂ * g₂ x ^ 2)) * g₁ x = δ * g₁ x ^ 3) ∧
      (∀ x : ℝ^[N], -Δ g₂ x + (1 - ε * (θ₁ * g₁ x ^ 2 + θ₂ * g₂ x ^ 2)) * g₂ x = δ * g₂ x ^ 3) ∧
      Tendsto g₁ (cocompact ℝ^[N]) (𝓝 0) ∧
      Tendsto g₂ (cocompact ℝ^[N]) (𝓝 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ^[N],
        g₁ x ≤ C * Real.exp (-(1 / 2) * ‖x‖) ∧
        g₂ x ≤ C * Real.exp (-(1 / 2) * ‖x‖) := by
  dsimp only
  set lam₁ := normScale₁ μ₁ μ₂ β
  set lam₂ := normScale₂ μ₁ μ₂ β
  have hlam₁ : 0 < lam₁ := normScale₁_pos hβ hmin
  have hlam₂ : 0 < lam₂ := normScale₂_pos hβ hmin
  obtain ⟨_, _, _, _, _, _, _, _, hεθ₁, hεθ₂, hδ₁, hδ₂⟩ := lemma3_1_params hβ hmin
  let u : H¹(⊤Ω[N]) := lam₁ • y₁
  let v : H¹(⊤Ω[N]) := lam₂ • y₂
  have hu_inv : lam₁⁻¹ • u = y₁ := by simp only [u, smul_smul, inv_mul_cancel₀ hlam₁.ne', one_smul]
  have hv_inv : lam₂⁻¹ • v = y₂ := by simp only [v, smul_smul, inv_mul_cancel₀ hlam₂.ne', one_smul]
  have hsol_uv : IsWeakCubicSystemSol μ₁ μ₂ β u v :=
    (lemma3_1 hN hβ hmin).mpr (by simpa only [← hu_inv, ← hv_inv] using hsol)
  have hu_ne : u ≠ 0 :=
    fun h0 ↦ hy₁_ne (by simpa only [hu_inv, smul_zero] using congrArg (lam₁⁻¹ • ·) h0)
  have hv_ne : v ≠ 0 :=
    fun h0 ↦ hy₂_ne (by simpa only [hv_inv, smul_zero] using congrArg (lam₂⁻¹ • ·) h0)
  have hu_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value u x := by
    have hsm : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ lam₁ * W1p.value y₁ x := by
      filter_upwards [(W1p.value_smul_ae lam₁ y₁).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))] with x hx
      simpa only [u, Pi.smul_apply, smul_eq_mul] using hx
    filter_upwards [hsm, hy₁_nn] with x hx hy
    rw [hx]; exact mul_nonneg hlam₁.le hy
  have hv_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value v x := by
    have hsm : (W1p.value v : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ lam₂ * W1p.value y₂ x := by
      filter_upwards [(W1p.value_smul_ae lam₂ y₂).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))] with x hx
      simpa only [v, Pi.smul_apply, smul_eq_mul] using hx
    filter_upwards [hsm, hy₂_nn] with x hx hy
    rw [hx]; exact mul_nonneg hlam₂.le hy
  obtain ⟨hG₁_inf, hG₂_inf, huG₁, huG₂, hG_pos, hpde₁, hpde₂, hG₁_lim, hG₂_lim,
      C, hC, hexp⟩ :=
    exists_classical_pos_smooth_of_isWeakCubicSystemSol hN μ₁ μ₂ β hsol_uv
      hu_ne hv_ne hu_nn hv_nn
  let G₁ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
  let G₂ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v)
  let g₁ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₁)
  let g₂ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₂)
  have hg₁_eq : ∀ x : ℝ^[N], g₁ x = lam₁⁻¹ * G₁ x := fun x ↦ by
    have hae : (W1p.value y₁ : ℝ^[N] → ℝ) =ᵐ[volume] fun z ↦ lam₁⁻¹ * G₁ z := by
      have hsm : (W1p.value (lam₁⁻¹ • u) : ℝ^[N] → ℝ) =ᵐ[volume]
          fun z ↦ lam₁⁻¹ * W1p.value u z := by
        filter_upwards [(W1p.value_smul_ae lam₁⁻¹ u).filter_mono
          (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))] with z hz
        simpa only [Pi.smul_apply, smul_eq_mul] using hz
      filter_upwards [hsm, huG₁] with z hz1 hz2
      rw [← hu_inv, hz1, hz2]
    have hrep := TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_univ
      ((W1p.hasWeakFDerivOn y₁).locallyIntegrableOn.mono_set le_rfl)
      (hae.filter_mono (ae_mono (by rw [Measure.restrict_univ])))
      (continuous_const.mul hG₁_inf.continuous).continuousOn
    exact hrep (mem_univ x)
  have hg₂_eq : ∀ x : ℝ^[N], g₂ x = lam₂⁻¹ * G₂ x := fun x ↦ by
    have hae : (W1p.value y₂ : ℝ^[N] → ℝ) =ᵐ[volume] fun z ↦ lam₂⁻¹ * G₂ z := by
      have hsm : (W1p.value (lam₂⁻¹ • v) : ℝ^[N] → ℝ) =ᵐ[volume]
          fun z ↦ lam₂⁻¹ * W1p.value v z := by
        filter_upwards [(W1p.value_smul_ae lam₂⁻¹ v).filter_mono
          (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))] with z hz
        simpa only [Pi.smul_apply, smul_eq_mul] using hz
      filter_upwards [hsm, huG₂] with z hz1 hz2
      rw [← hv_inv, hz1, hz2]
    have hrep := TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_univ
      ((W1p.hasWeakFDerivOn y₂).locallyIntegrableOn.mono_set le_rfl)
      (hae.filter_mono (ae_mono (by rw [Measure.restrict_univ])))
      (continuous_const.mul hG₂_inf.continuous).continuousOn
    exact hrep (mem_univ x)
  have hg₁_fun : g₁ = fun x ↦ lam₁⁻¹ * G₁ x := funext hg₁_eq
  have hg₂_fun : g₂ = fun x ↦ lam₂⁻¹ * G₂ x := funext hg₂_eq
  have hg₁_cd2 : ContDiff ℝ 2 g₁ := by
    rw [hg₁_fun]; exact (contDiff_const.mul hG₁_inf).of_le (by norm_num)
  have hg₂_cd2 : ContDiff ℝ 2 g₂ := by
    rw [hg₂_fun]; exact (contDiff_const.mul hG₂_inf).of_le (by norm_num)
  have hG₁_eq : G₁ = lam₁ • g₁ := funext fun z ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hg₁_eq, ← mul_assoc, mul_inv_cancel₀ hlam₁.ne', one_mul]
  have hG₂_eq : G₂ = lam₂ • g₂ := funext fun z ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hg₂_eq, ← mul_assoc, mul_inv_cancel₀ hlam₂.ne', one_mul]
  refine ⟨?_, ?_, ?_, ?_, fun x ↦ ⟨?_, ?_⟩, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_,
      max lam₁⁻¹ lam₂⁻¹ * C, by positivity, fun x ↦ ⟨?_, ?_⟩⟩
  · change ContDiff ℝ ∞ g₁; rw [hg₁_fun]; exact contDiff_const.mul hG₁_inf
  · change ContDiff ℝ ∞ g₂; rw [hg₂_fun]; exact contDiff_const.mul hG₂_inf
  · exact (W1p.ae_eq_preciseRepresentative y₁).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  · exact (W1p.ae_eq_preciseRepresentative y₂).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  · change 0 < g₁ x; rw [hg₁_eq]; exact mul_pos (inv_pos.mpr hlam₁) (hG_pos x).1
  · change 0 < g₂ x; rw [hg₂_eq]; exact mul_pos (inv_pos.mpr hlam₂) (hG_pos x).2
  · have hp : -Δ G₁ x + G₁ x = μ₁ * G₁ x ^ 3 + β * G₁ x * G₂ x ^ 2 := hpde₁ x
    rw [hG₁_eq, hG₂_eq, laplacian_smul lam₁ hg₁_cd2.contDiffAt] at hp
    simp only [Pi.smul_apply, smul_eq_mul] at hp
    have hp' : lam₁ * (-Δ g₁ x + g₁ x) = lam₁ * ((normDelta μ₁ μ₂ β * g₁ x ^ 3) +
        normEps μ₁ μ₂ β * (normTheta₁ μ₁ μ₂ β * g₁ x ^ 2 + normTheta₂ μ₁ μ₂ β * g₂ x ^ 2) *
          g₁ x) := by
      calc lam₁ * (-Δ g₁ x + g₁ x) = -(lam₁ * Δ g₁ x) + lam₁ * g₁ x := by ring
        _ = μ₁ * (lam₁ * g₁ x) ^ 3 + β * (lam₁ * g₁ x) * (lam₂ * g₂ x) ^ 2 := hp
        _ = lam₁ * ((μ₁ * lam₁ ^ 2) * g₁ x ^ 3 + (β * lam₂ ^ 2) * g₁ x * g₂ x ^ 2) := by ring
        _ = lam₁ * ((normDelta μ₁ μ₂ β + normEps μ₁ μ₂ β * normTheta₁ μ₁ μ₂ β) * g₁ x ^ 3 +
              (normEps μ₁ μ₂ β * normTheta₂ μ₁ μ₂ β) * g₁ x * g₂ x ^ 2) := by rw [hδ₁, hεθ₂]
        _ = _ := by ring
    change -Δ g₁ x + (1 - normEps μ₁ μ₂ β *
        (normTheta₁ μ₁ μ₂ β * g₁ x ^ 2 + normTheta₂ μ₁ μ₂ β * g₂ x ^ 2)) * g₁ x =
      normDelta μ₁ μ₂ β * g₁ x ^ 3
    linarith [mul_left_cancel₀ hlam₁.ne' hp']
  · have hp : -Δ G₂ x + G₂ x = μ₂ * G₂ x ^ 3 + β * G₁ x ^ 2 * G₂ x := hpde₂ x
    rw [hG₁_eq, hG₂_eq, laplacian_smul lam₂ hg₂_cd2.contDiffAt] at hp
    simp only [Pi.smul_apply, smul_eq_mul] at hp
    have hp' : lam₂ * (-Δ g₂ x + g₂ x) = lam₂ * ((normDelta μ₁ μ₂ β * g₂ x ^ 3) +
        normEps μ₁ μ₂ β * (normTheta₁ μ₁ μ₂ β * g₁ x ^ 2 + normTheta₂ μ₁ μ₂ β * g₂ x ^ 2) *
          g₂ x) := by
      calc lam₂ * (-Δ g₂ x + g₂ x) = -(lam₂ * Δ g₂ x) + lam₂ * g₂ x := by ring
        _ = μ₂ * (lam₂ * g₂ x) ^ 3 + β * (lam₁ * g₁ x) ^ 2 * (lam₂ * g₂ x) := hp
        _ = lam₂ * ((μ₂ * lam₂ ^ 2) * g₂ x ^ 3 + (β * lam₁ ^ 2) * g₁ x ^ 2 * g₂ x) := by ring
        _ = lam₂ * ((normDelta μ₁ μ₂ β + normEps μ₁ μ₂ β * normTheta₂ μ₁ μ₂ β) * g₂ x ^ 3 +
              (normEps μ₁ μ₂ β * normTheta₁ μ₁ μ₂ β) * g₁ x ^ 2 * g₂ x) := by rw [hδ₂, hεθ₁]
        _ = _ := by ring
    change -Δ g₂ x + (1 - normEps μ₁ μ₂ β *
        (normTheta₁ μ₁ μ₂ β * g₁ x ^ 2 + normTheta₂ μ₁ μ₂ β * g₂ x ^ 2)) * g₂ x =
      normDelta μ₁ μ₂ β * g₂ x ^ 3
    linarith [mul_left_cancel₀ hlam₂.ne' hp']
  · change Tendsto g₁ (cocompact ℝ^[N]) (𝓝 0)
    rw [hg₁_fun]; simpa only [mul_zero] using hG₁_lim.const_mul lam₁⁻¹
  · change Tendsto g₂ (cocompact ℝ^[N]) (𝓝 0)
    rw [hg₂_fun]; simpa only [mul_zero] using hG₂_lim.const_mul lam₂⁻¹
  · change g₁ x ≤ max lam₁⁻¹ lam₂⁻¹ * C * Real.exp (-(1 / 2) * ‖x‖)
    rw [hg₁_eq]
    calc lam₁⁻¹ * G₁ x ≤ lam₁⁻¹ * (C * Real.exp (-(1 / 2) * ‖x‖)) := by
          exact mul_le_mul_of_nonneg_left (hexp x).1 (inv_pos.mpr hlam₁).le
      _ = (lam₁⁻¹ * C) * Real.exp (-(1 / 2) * ‖x‖) := by ring
      _ ≤ (max lam₁⁻¹ lam₂⁻¹ * C) * Real.exp (-(1 / 2) * ‖x‖) := by
          gcongr; exact le_max_left _ _
  · change g₂ x ≤ max lam₁⁻¹ lam₂⁻¹ * C * Real.exp (-(1 / 2) * ‖x‖)
    rw [hg₂_eq]
    calc lam₂⁻¹ * G₂ x ≤ lam₂⁻¹ * (C * Real.exp (-(1 / 2) * ‖x‖)) := by
          exact mul_le_mul_of_nonneg_left (hexp x).2 (inv_pos.mpr hlam₂).le
      _ = (lam₂⁻¹ * C) * Real.exp (-(1 / 2) * ‖x‖) := by ring
      _ ≤ (max lam₁⁻¹ lam₂⁻¹ * C) * Real.exp (-(1 / 2) * ‖x‖) := by
          gcongr; exact le_max_right _ _

end PublicAPI

end Papers.arxiv_2607_28279
