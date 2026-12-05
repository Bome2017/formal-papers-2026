module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Soumyabrata Saha, Kapil
   Sharma, Jitendra Kethepalli, Benjamin Guiselin, Jacopo De Nardis, Tridib Sadhu, "An exactly
   solvable macroscopic fluctuation theory of single-file diffusion", arXiv:2607.14073 (v1),
   https://arxiv.org/abs/2607.14073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14073.LargeDeviationAsymptotics
public import PaperLib.Analysis.FunctionSpace.QuadraticNFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quenched Saddle-Point SCGFs, $|\lambda|^{3/2}$ Scaling, and Cubic Far Tails

Unique critical points and exact evaluations of the quenched minimax SCGFs in the uniform-density
regime $\bar{r}_- = \bar{r}_+$, two-sided $|\lambda|^{3/2}$ scaling bounds for the quenched tracer,
local-height, and integrated-current SCGFs at both uniform and general step densities, and
Legendre-transform cubic far-tail asymptotics for the annealed and quenched integrated-current and
local-height LDFs and the quenched tracer LDF (`arXiv:2607.14073v1`, `letter.tex`, lines 116--118,
242).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14073

open MeasureTheory Set Filter Topology Real PaperLib.Analysis.FunctionSpace
open scoped Interval

/-! ## Quenched Saddles & $|\lambda|^{3/2}$ Scaling (Uniform & General Step Density) -/

private lemma one_le_two_mul_sqrt_pi : (1 : ℝ) ≤ 2 * √π := by
  have h1 : (1 : ℝ) ≤ √π := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  linarith

private lemma isMin_of_hasDerivAt_strictMono {f g : ℝ → ℝ} {b₀ : ℝ}
    (hd : ∀ b, HasDerivAt f (g b) b) (hmono : StrictMono g) (h0 : g b₀ = 0) (b : ℝ) :
    f b₀ ≤ f b := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  rcases le_total b₀ b with hle | hle
  · exact monotoneOn_of_deriv_nonneg (convex_Ici b₀) hcont.continuousOn
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hd x).deriv, ← h0]; exact hmono.monotone (interior_subset hx))
      le_rfl hle hle
  · exact antitoneOn_of_deriv_nonpos (convex_Iic b₀) hcont.continuousOn
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hd x).deriv, ← h0]; exact hmono.monotone (interior_subset hx))
      hle le_rfl hle

private lemma chiQuenched_uniform_zero_nonneg {r : ℝ} (hr : 0 ≤ r) (B : ℝ) :
    0 ≤ chiQuenched r r 0 B := by
  rw [chiQuenched_def, neg_zero, ← mul_add,
    ← integral_add (integrableOn_chiQuenchedIntegrand B 0)
      (integrableOn_chiQuenchedIntegrand (-B) 0)]
  refine mul_nonneg hr (setIntegral_nonneg measurableSet_Ioi fun u _ ↦ ?_)
  rw [chiQuenchedIntegrand_def, chiQuenchedIntegrand_def,
    ← Real.log_mul (one_add_exp_sub_one_mul_erfcHalf_pos B u).ne'
      (one_add_exp_sub_one_mul_erfcHalf_pos (-B) u).ne']
  have h2 : Real.exp B * Real.exp (-B) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp : 2 ≤ Real.exp B + Real.exp (-B) := by
    nlinarith [sq_nonneg (Real.exp B - 1), Real.exp_pos B]
  have hprod : (1 + (Real.exp B - 1) * erfcHalf u) * (1 + (Real.exp (-B) - 1) * erfcHalf u) =
      1 + (Real.exp B + Real.exp (-B) - 2) * (erfcHalf u * (1 - erfcHalf u)) := by
    linear_combination (erfcHalf u) ^ 2 * h2
  rw [hprod]
  exact Real.log_nonneg (by
    nlinarith [mul_nonneg (erfcHalf_nonneg u) (sub_nonneg.mpr (erfcHalf_le_one u))])

private lemma chiQuenchedIntegrand_neg_neg (β u : ℝ) :
    chiQuenchedIntegrand (-β) (-u) = -β + chiQuenchedIntegrand β u := by
  rw [chiQuenchedIntegrand_def, chiQuenchedIntegrand_def, erfcHalf_neg]
  have hprod : 1 + (Real.exp (-β) - 1) * (1 - erfcHalf u) =
      Real.exp (-β) * (1 + (Real.exp β - 1) * erfcHalf u) := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos β).ne']; ring
  rw [hprod, Real.log_mul (Real.exp_pos _).ne' (one_add_exp_sub_one_mul_erfcHalf_pos β u).ne',
    Real.log_exp]

private lemma integral_chiQuenchedIntegrand_ge_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) (β : ℝ) :
    -(2 / √π) ≤ ∫ u in Ioi ξ, chiQuenchedIntegrand β u := by
  rcases le_or_gt 0 β with hβ | hβ
  · have h0 : 0 ≤ ∫ u in Ioi ξ, chiQuenchedIntegrand β u :=
      setIntegral_nonneg measurableSet_Ioi fun u _ ↦ chiQuenchedIntegrand_nonneg hβ u
    linarith [show (0 : ℝ) < 2 / √π by positivity]
  · have hmono : ∫ u in Ioi ξ, -chiQuenchedIntegrand β u ≤
        ∫ u in Ioi (0 : ℝ), -chiQuenchedIntegrand β u :=
      setIntegral_mono_set (integrableOn_chiQuenchedIntegrand β 0).neg
        (Eventually.of_forall fun u ↦ neg_nonneg.mpr (chiQuenchedIntegrand_nonpos hβ.le u))
        (ae_of_all _ fun _ hx ↦ Ioi_subset_Ioi hξ hx)
    rw [integral_neg, integral_neg] at hmono
    linarith [neg_two_div_sqrt_pi_le_integral_chiQuenchedIntegrand β]

private lemma integral_chiQuenchedIntegrand_ge_universal (ξ β : ℝ) :
    -(2 / √π) - |ξ| * ((|ξ| + 1) ^ 2 / 4 + Real.log (2 * √π)) ≤
      ∫ u in Ioi ξ, chiQuenchedIntegrand β u := by
  have hC_nn : 0 ≤ |ξ| * ((|ξ| + 1) ^ 2 / 4 + Real.log (2 * √π)) :=
    mul_nonneg (abs_nonneg ξ) (add_nonneg (by positivity) (Real.log_nonneg one_le_two_mul_sqrt_pi))
  rcases le_or_gt 0 ξ with hξ | hξ
  · linarith [integral_chiQuenchedIntegrand_ge_of_nonneg hξ β]
  · have hsplit : ∫ u in Ioi ξ, chiQuenchedIntegrand β u =
        (∫ u in Ioc ξ 0, chiQuenchedIntegrand β u) + ∫ u in Ioi 0, chiQuenchedIntegrand β u := by
      rw [← Ioc_union_Ioi_eq_Ioi hξ.le]
      exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_chiQuenchedIntegrand β ξ).mono_set Ioc_subset_Ioi_self)
        (integrableOn_chiQuenchedIntegrand β 0)
    have hIoc : -(|ξ| * ((|ξ| + 1) ^ 2 / 4 + Real.log (2 * √π))) ≤
        ∫ u in Ioc ξ 0, chiQuenchedIntegrand β u := by
      have hmono := setIntegral_mono_on
        (continuous_const.integrableOn_Ioc :
          IntegrableOn (fun _ : ℝ ↦ -((|ξ| + 1) ^ 2 / 4 + Real.log (2 * √π))) (Ioc ξ 0))
        ((integrableOn_chiQuenchedIntegrand β ξ).mono_set Ioc_subset_Ioi_self)
        measurableSet_Ioc fun u hu ↦ by
          rw [chiQuenchedIntegrand_def]
          have h1 : erfcHalf (-u) ≤ 1 + (Real.exp β - 1) * erfcHalf u := by
            rw [erfcHalf_neg]; nlinarith [Real.exp_pos β, erfcHalf_nonneg u]
          have h2 : (1 / (2 * √π)) * Real.exp (-(|ξ| + 1) ^ 2 / 4) ≤ erfcHalf (-u) :=
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              have : -u ≤ |ξ| := by rw [abs_of_neg hξ]; linarith [hu.1]
              nlinarith [hu.2])) (by positivity)).trans
              (erfcHalf_ge_interval_lower (by linarith [hu.2]))
          have h3 := Real.log_le_log (by positivity) (h2.trans h1)
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', one_div, Real.log_inv,
            Real.log_exp] at h3; linarith
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hξ.le, abs_of_neg hξ] at hmono
      rw [abs_of_neg hξ]; linarith
    linarith [neg_two_div_sqrt_pi_le_integral_chiQuenchedIntegrand β]

private lemma integral_chiQuenchedIntegrand_ge_rpow {ξ β : ℝ} (hβ : 16 ≤ β) (hξ : 2 * ξ ≤ √β) :
    (1 / 8 : ℝ) * β ^ (3 / 2 : ℝ) ≤ ∫ u in Ioi ξ, chiQuenchedIntegrand β u := by
  have hβ0 : 0 ≤ β := by linarith
  let a₀ : ℝ := max 0 ξ
  have ha_le : a₀ ≤ √β / 2 := max_le (by positivity) (by linarith)
  have hsub_set : Ioo a₀ (√β) ⊆ Ioi ξ := fun _ hu ↦ lt_of_le_of_lt (le_max_right 0 ξ) hu.1
  have hsub : ∫ u in Ioo a₀ (√β), chiQuenchedIntegrand β u ≤
      ∫ u in Ioi ξ, chiQuenchedIntegrand β u :=
    setIntegral_mono_set (integrableOn_chiQuenchedIntegrand β ξ)
      (Eventually.of_forall (chiQuenchedIntegrand_nonneg hβ0))
      (ae_of_all _ fun _ hu ↦ hsub_set hu)
  have hlow := setIntegral_mono_on (integrableOn_const (hs := by simp))
    ((integrableOn_chiQuenchedIntegrand β ξ).mono_set hsub_set) measurableSet_Ioo fun u hu ↦
      div_four_le_chiQuenchedIntegrand hβ ((le_max_left 0 ξ).trans hu.1.le) hu.2.le
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [Real.sqrt_nonneg β])]
    at hlow
  rw [← mul_sqrt_eq_rpow hβ0]; nlinarith [Real.sqrt_nonneg β]

private lemma chiQuenched_ge_universal {rMinus rPlus : ℝ} (hm : 0 ≤ rMinus) (hp : 0 ≤ rPlus)
    (ξ β : ℝ) :
    -(rMinus + rPlus) * (2 / √π + |ξ| * ((|ξ| + 1) ^ 2 / 4 + Real.log (2 * √π))) ≤
      chiQuenched rMinus rPlus ξ β := by
  rw [chiQuenched_def]
  have h1 := mul_le_mul_of_nonneg_left (integral_chiQuenchedIntegrand_ge_universal ξ β) hm
  have h2 := mul_le_mul_of_nonneg_left (integral_chiQuenchedIntegrand_ge_universal (-ξ) (-β)) hp
  rw [abs_neg] at h2; linarith

private lemma chiQuenched_ge_rpow_of_large {rMinus rPlus ξ β : ℝ} (hm : 0 ≤ rMinus)
    (hp : 0 ≤ rPlus) (hβ : 16 ≤ β) (hξ : 2 * ξ ≤ √β) :
    (rMinus / 8) * β ^ (3 / 2 : ℝ) -
      (rMinus + rPlus) * (2 / √π + |ξ| * ((|ξ| + 1) ^ 2 / 4 + Real.log (2 * √π))) ≤
      chiQuenched rMinus rPlus ξ β := by
  rw [chiQuenched_def]
  have h1 := mul_le_mul_of_nonneg_left (integral_chiQuenchedIntegrand_ge_rpow hβ hξ) hm
  have h2 := mul_le_mul_of_nonneg_left (integral_chiQuenchedIntegrand_ge_universal (-ξ) (-β)) hp
  rw [abs_neg] at h2
  have hnn : 0 ≤ 2 / √π + |ξ| * ((|ξ| + 1) ^ 2 / 4 + Real.log (2 * √π)) :=
    add_nonneg (by positivity)
      (mul_nonneg (abs_nonneg _)
        (add_nonneg (by positivity) (Real.log_nonneg one_le_two_mul_sqrt_pi)))
  nlinarith

private lemma bddBelow_localHeightTrial_chiQuenched {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ lam ξ : ℝ) :
    BddBelow (Set.range fun B : ℝ ↦ localHeightTrial (chiQuenched rMinus rPlus) a ζ lam ξ B) := by
  let C : ℝ := (rMinus + rPlus) * (2 / √π + |ξ| * ((|ξ| + 1) ^ 2 / 4 + Real.log (2 * √π)))
  let M : ℝ := max 16 (max (4 * ξ ^ 2) ((8 * |ξ - ζ| / (a * min rMinus rPlus)) ^ 2))
  refine ⟨-(|ξ - ζ| / a) * (|lam| + M) - C, ?_⟩
  rintro _ ⟨B, rfl⟩; dsimp only; rw [localHeightTrial_def]
  set β := lam - a * B
  have hB : (ξ - ζ) * B = ((ξ - ζ) / a) * (lam - β) := by dsimp [β]; field_simp [ha.ne']; ring
  have hlam_bd : -(|ξ - ζ| / a * |lam|) ≤ ((ξ - ζ) / a) * lam := by
    have h := neg_abs_le (((ξ - ζ) / a) * lam); rwa [abs_mul, abs_div, abs_of_pos ha] at h
  have hM0 : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  rw [hB]
  by_cases hmid : |β| ≤ M
  · have hβ_bd : -(|ξ - ζ| / a * M) ≤ -(((ξ - ζ) / a) * β) := by
      have h := neg_abs_le (-(((ξ - ζ) / a) * β))
      rw [abs_neg, abs_mul, abs_div, abs_of_pos ha] at h
      have h2 := mul_le_mul_of_nonneg_left hmid (div_nonneg (abs_nonneg (ξ - ζ)) ha.le); linarith
    have hch := chiQuenched_ge_universal hm.le hp.le ξ β
    dsimp [C]
    linarith [show ((ξ - ζ) / a) * (lam - β) = ((ξ - ζ) / a) * lam - ((ξ - ζ) / a) * β by ring,
      show -(|ξ - ζ| / a) * (|lam| + M) = -(|ξ - ζ| / a * |lam|) - (|ξ - ζ| / a * M) by ring]
  · push Not at hmid
    have hch_abs : (|ξ - ζ| / a) * |β| - C ≤ chiQuenched rMinus rPlus ξ β := by
      have hside' : ∀ {r₁ r₂ x t : ℝ}, 0 < r₁ → 0 < r₂ → r₁ + r₂ = rMinus + rPlus →
          min rMinus rPlus ≤ r₁ → |x| = |ξ| → M < t →
          (|ξ - ζ| / a) * t - C ≤ chiQuenched r₁ r₂ x t := by
        intro r₁ r₂ x t hr₁ hr₂ hsum hmin hx ht
        have ht16 : 16 ≤ t := (le_max_left _ _).trans ht.le
        have hξb : 2 * x ≤ √t := by
          have h1 : 4 * ξ ^ 2 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht.le
          have h2 : 2 * |ξ| ≤ √t := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |ξ|)]
            exact Real.sqrt_le_sqrt (by rw [mul_pow, sq_abs]; linarith)
          linarith [le_abs_self x]
        have hrat : 8 * |ξ - ζ| / (a * r₁) ≤ √t := by
          have h1 : (8 * |ξ - ζ| / (a * min rMinus rPlus)) ^ 2 ≤ t :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans ht.le
          have h2 : 8 * |ξ - ζ| / (a * min rMinus rPlus) ≤ √t := by
            rw [← Real.sqrt_sq (div_nonneg (by positivity) (mul_pos ha (lt_min hm hp)).le)]
            exact Real.sqrt_le_sqrt h1
          exact (div_le_div_of_nonneg_left (by positivity) (mul_pos ha (lt_min hm hp))
            (mul_le_mul_of_nonneg_left hmin ha.le)).trans h2
        have h2 : |ξ - ζ| / a ≤ (r₁ / 8) * √t := by
          rw [div_le_iff₀ (mul_pos ha hr₁)] at hrat; rw [div_le_iff₀ ha]; linarith
        have hkill : (|ξ - ζ| / a) * t ≤ (r₁ / 8) * t ^ (3 / 2 : ℝ) := by
          rw [← mul_sqrt_eq_rpow (by linarith : 0 ≤ t)]
          nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ t)]
        have hch := chiQuenched_ge_rpow_of_large hr₁.le hr₂.le ht16 hξb
        rw [hx, hsum] at hch; dsimp [C]; linarith
      rcases le_or_gt 0 β with hβ0 | hβ0
      · rw [abs_of_nonneg hβ0] at hmid ⊢
        exact hside' hm hp rfl (min_le_left _ _) rfl hmid
      · rw [abs_of_neg hβ0] at hmid ⊢
        rw [← chiQuenched_swap_neg]
        exact hside' hp hm (add_comm _ _) (min_le_right _ _) (abs_neg _) hmid
    have hlin : -(|ξ - ζ| / a * |β|) ≤ -(((ξ - ζ) / a) * β) := by
      have h := neg_abs_le (-(((ξ -
        ζ) / a) * β)); rwa [abs_neg, abs_mul, abs_div, abs_of_pos ha] at h
    have hM_nn : 0 ≤ (|ξ - ζ| / a) * M := mul_nonneg (div_nonneg (abs_nonneg _) ha.le) hM0
    linarith [show ((ξ - ζ) / a) * (lam - β) = ((ξ - ζ) / a) * lam - ((ξ - ζ) / a) * β by ring,
      show -(|ξ - ζ| / a) * (|lam| + M) = -(|ξ - ζ| / a * |lam|) - (|ξ - ζ| / a * M) by ring]

private def chiQuenchedDerivB0 (r B : ℝ) : ℝ :=
  r * Real.exp B * (∫ u in Ioi (0 : ℝ), erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u)) -
    r * Real.exp (-B) *
      (∫ u in Ioi (0 : ℝ), erfcHalf u / (1 + (Real.exp (-B) - 1) * erfcHalf u))

private lemma hasDerivAt_chiQuenched_uniform_zero (r B : ℝ) :
    HasDerivAt (chiQuenched r r 0) (chiQuenchedDerivB0 r B) B := by
  simpa only [neg_zero, chiQuenchedDerivB0] using hasDerivAt_chiQuenched_B r r 0 B

private lemma strictMono_chiQuenchedDerivB0 {r : ℝ} (hr : 0 < r) :
    StrictMono (chiQuenchedDerivB0 r) := fun b₁ b₂ hlt ↦ by
  simpa only [neg_zero, chiQuenchedDerivB0] using
    strictMono_chiQuenched_deriv_B hr.le hr.le (Or.inl hr) 0 hlt

private lemma hasDerivAt_tracerTrial_quenched_uniform_B (r lam ξ B : ℝ) :
    HasDerivAt (fun b ↦ tracerTrial (chiQuenched r r) lam ξ b)
      (-r * ξ + chiQuenchedDerivB0 r B) B := by
  have h1 : HasDerivAt (fun b ↦ (lam - r * b) * ξ + chiQuenched r r 0 b)
      (-r * ξ + chiQuenchedDerivB0 r B) B :=
    (((((hasDerivAt_id B).const_mul r).const_sub lam).mul_const ξ).add
      (hasDerivAt_chiQuenched_uniform_zero r B)).congr_deriv (by ring)
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ by
    dsimp only; rw [tracerTrial_def, chiQuenched_uniform_eq]; ring)

private lemma hasDerivAt_localHeightTrial_quenched_uniform_B (a r ζ lam ξ B : ℝ) :
    HasDerivAt (fun b ↦ localHeightTrial (chiQuenched r r) a ζ lam ξ b)
      ((1 + a * r) * ξ - ζ - a * chiQuenchedDerivB0 r (lam - a * B)) B := by
  have harg : HasDerivAt (fun b ↦ lam - a * b) (-a) B :=
    (((hasDerivAt_id B).const_mul a).const_sub lam).congr_deriv (by ring)
  have h1 : HasDerivAt (fun b ↦ ((1 + a * r) * b - r * lam) * ξ - ζ * b +
      chiQuenched r r 0 (lam - a * b))
      ((1 + a * r) * ξ - ζ - a * chiQuenchedDerivB0 r (lam - a * B)) B :=
    ((((((hasDerivAt_id B).const_mul (1 + a * r)).sub_const (r * lam)).mul_const ξ).sub
      ((hasDerivAt_id B).const_mul ζ)).add
      ((hasDerivAt_chiQuenched_uniform_zero r (lam - a * B)).comp B harg)).congr_deriv (by ring)
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ by
    dsimp only; rw [localHeightTrial_def, chiQuenched_uniform_eq]; ring)

/-- Unique saddle point of the uniform-density quenched tracer trial functional (`letter.tex`,
Eq. (2a)). -/
theorem existsUnique_isCriticalPoint2_tracerTrial_quenched_uniform {r : ℝ} (hr : 0 < r)
    (lam : ℝ) :
    ∃! p : ℝ × ℝ,
      IsCriticalPoint2 (tracerTrial (chiQuenched r r) lam) p.1 p.2 ∧
        p.2 = lam / r ∧
          tracerTrial (chiQuenched r r) lam p.1 p.2 = chiQuenched r r 0 (lam / r) := by
  let ξs := chiQuenchedDerivB0 r (lam / r) / r
  have hfn : ∀ ξ B, tracerTrial (chiQuenched r r) lam ξ B =
      (lam - r * B) * ξ + chiQuenched r r 0 B := fun ξ B ↦ by
    rw [tracerTrial_def, chiQuenched_uniform_eq]; ring
  have hdξ : ∀ ξ B, HasDerivAt (fun x ↦ tracerTrial (chiQuenched r r) lam x B) (lam - r * B) ξ :=
    fun ξ B ↦ by
      have h1 : HasDerivAt (fun x ↦ (lam - r * B) * x + chiQuenched r r 0 B) (lam - r * B) ξ := by
        simpa using ((hasDerivAt_id ξ).const_mul (lam - r * B)).add_const (chiQuenched r r 0 B)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hfn x B)
  refine ⟨(ξs, lam / r), ⟨(isCriticalPoint2_iff _ _ _).mpr
    ⟨(hdξ ξs (lam / r)).congr_deriv (by field_simp [hr.ne']; ring),
     (hasDerivAt_tracerTrial_quenched_uniform_B r lam ξs (lam / r)).congr_deriv
       (by dsimp [ξs]; field_simp [hr.ne']; ring)⟩,
    rfl, by rw [hfn]; field_simp [hr.ne']; ring⟩, ?_⟩
  rintro ⟨ξ, B⟩ ⟨hc, _, _⟩; rw [isCriticalPoint2_iff] at hc
  have hB : B = lam / r := by
    have := hc.1.unique (hdξ ξ B); rw [eq_div_iff hr.ne']; linarith
  subst hB
  have hξ : ξ = ξs := by
    have := hc.2.unique (hasDerivAt_tracerTrial_quenched_uniform_B r lam ξ (lam / r))
    dsimp [ξs]; rw [eq_div_iff hr.ne']; linarith
  exact Prod.ext hξ rfl

/-- Exact evaluation of `muQuenchedTracer` at uniform density (`r > 0`). -/
theorem muQuenchedTracer_uniform {r : ℝ} (hr : 0 < r) (lam : ℝ) :
    muQuenchedTracer r r lam = chiQuenched r r 0 (lam / r) := by
  rw [muQuenchedTracer_def]
  have hval : ∀ ξ, tracerTrial (chiQuenched r r) lam ξ (lam / r) = chiQuenched r r 0 (lam / r) :=
    fun ξ ↦ by rw [tracerTrial_def, chiQuenched_uniform_eq]; field_simp [hr.ne']; ring
  let ξs := chiQuenchedDerivB0 r (lam / r) / r
  have hleast : IsLeast (Set.range fun B ↦ tracerTrial (chiQuenched r r) lam ξs B)
      (chiQuenched r r 0 (lam / r)) := by
    refine ⟨⟨lam / r, hval ξs⟩, ?_⟩; rintro _ ⟨B, rfl⟩
    have hmin := isMin_of_hasDerivAt_strictMono
      (f := fun b ↦ tracerTrial (chiQuenched r r) lam ξs b)
      (g := fun b ↦ -r * ξs + chiQuenchedDerivB0 r b) (b₀ := lam / r)
      (fun b ↦ hasDerivAt_tracerTrial_quenched_uniform_B r lam ξs b)
      (fun _ _ hlt ↦ by linarith [strictMono_chiQuenchedDerivB0 hr hlt])
      (by dsimp [ξs]; field_simp [hr.ne']; ring) B
    rwa [hval ξs] at hmin
  have hupp : ∀ ξ, sInf (Set.range fun B ↦ tracerTrial (chiQuenched r r) lam ξ B) ≤
      chiQuenched r r 0 (lam / r) := fun ξ ↦ by
    by_cases hbdd : BddBelow (Set.range fun B ↦ tracerTrial (chiQuenched r r) lam ξ B)
    · exact (csInf_le hbdd ⟨lam / r, rfl⟩).trans_eq (hval ξ)
    · rw [Real.sInf_of_not_bddBelow hbdd]; exact chiQuenched_uniform_zero_nonneg hr.le _
  exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨ξ, rfl⟩; exact hupp ξ))
    (le_csSup ⟨_, by rintro _ ⟨ξ, rfl⟩; exact hupp ξ⟩ ⟨ξs, hleast.csInf_eq⟩)

/-- Unique saddle point of the uniform-density quenched local-height trial functional (`0 ≤ a`,
`0 < r`, `letter.tex`, Eq. (E.2)). -/
theorem existsUnique_isCriticalPoint2_localHeightTrial_quenched_uniform {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 < r) (ζ lam : ℝ) :
    ∃! p : ℝ × ℝ,
      IsCriticalPoint2 (localHeightTrial (chiQuenched r r) a ζ lam) p.1 p.2 ∧
        p.2 = r * lam / (1 + a * r) ∧
        localHeightTrial (chiQuenched r r) a ζ lam p.1 p.2 =
          -(r * ζ / (1 + a * r)) * lam + chiQuenched r r 0 (lam / (1 + a * r)) := by
  have hden : 0 < 1 + a * r := by nlinarith
  have hfn : ∀ ξ B, localHeightTrial (chiQuenched r r) a ζ lam ξ B =
      ((1 + a * r) * B - r * lam) * ξ - ζ * B + chiQuenched r r 0 (lam - a * B) := fun ξ B ↦ by
    rw [localHeightTrial_def, chiQuenched_uniform_eq]; ring
  let Bs := r * lam / (1 + a * r); let βs := lam / (1 + a * r)
  have harg : lam - a * Bs = βs := by dsimp [Bs, βs]; field_simp [hden.ne']; ring
  let ξs := (ζ + a * chiQuenchedDerivB0 r βs) / (1 + a * r)
  have hdξ : ∀ ξ B, HasDerivAt (fun x ↦ localHeightTrial (chiQuenched r r) a ζ lam x B)
      ((1 + a * r) * B - r * lam) ξ := fun ξ B ↦ by
    have h1 : HasDerivAt (fun x ↦ ((1 + a * r) * B - r * lam) * x - ζ * B +
        chiQuenched r r 0 (lam - a * B)) ((1 + a * r) * B - r * lam) ξ := by
      simpa using (((hasDerivAt_id ξ).const_mul ((1 + a * r) * B - r * lam)).sub_const
        (ζ * B)).add_const (chiQuenched r r 0 (lam - a * B))
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hfn x B)
  refine ⟨(ξs, Bs), ⟨(isCriticalPoint2_iff _ _ _).mpr
    ⟨(hdξ ξs Bs).congr_deriv (by dsimp [Bs]; field_simp [hden.ne']; ring),
     (hasDerivAt_localHeightTrial_quenched_uniform_B a r ζ lam ξs Bs).congr_deriv
       (by rw [harg]; dsimp [ξs]; field_simp [hden.ne']; ring)⟩,
    rfl, by rw [hfn, harg]; dsimp [Bs]; field_simp [hden.ne']; ring⟩, ?_⟩
  rintro ⟨ξ, B⟩ ⟨hc, _, _⟩; rw [isCriticalPoint2_iff] at hc
  have hB : B = Bs := by
    have := hc.1.unique (hdξ ξ B); dsimp [Bs]; rw [eq_div_iff hden.ne']; linarith
  subst hB
  have hξ : ξ = ξs := by
    have := hc.2.unique (hasDerivAt_localHeightTrial_quenched_uniform_B a r ζ lam ξ Bs)
    rw [harg] at this; dsimp [ξs]; rw [eq_div_iff hden.ne']; linarith
  exact Prod.ext hξ rfl

/-- Exact evaluation of `muQuenchedLocalHeight` at uniform density (`0 < a`, `0 < r`). -/
theorem muQuenchedLocalHeight_uniform {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (ζ lam : ℝ) :
    muQuenchedLocalHeight a r r ζ lam =
      -(r * ζ / (1 + a * r)) * lam + chiQuenched r r 0 (lam / (1 + a * r)) := by
  rw [muQuenchedLocalHeight_def]
  have hden : 0 < 1 + a * r := by nlinarith
  let Bs := r * lam / (1 + a * r); let βs := lam / (1 + a * r)
  have harg : lam - a * Bs = βs := by dsimp [Bs, βs]; field_simp [hden.ne']; ring
  let ξs := (ζ + a * chiQuenchedDerivB0 r βs) / (1 + a * r)
  let V := -(r * ζ / (1 + a * r)) * lam + chiQuenched r r 0 βs
  have hval_all : ∀ ξ, localHeightTrial (chiQuenched r r) a ζ lam ξ Bs = V := fun ξ ↦ by
    rw [localHeightTrial_def, chiQuenched_uniform_eq, harg]; dsimp [Bs, βs, V]
    field_simp [hden.ne']; ring
  have hleast : IsLeast (Set.range fun B ↦ localHeightTrial (chiQuenched r r) a ζ lam ξs B) V := by
    refine ⟨⟨Bs, hval_all ξs⟩, ?_⟩; rintro _ ⟨B, rfl⟩
    have hmin := isMin_of_hasDerivAt_strictMono
      (f := fun b ↦ localHeightTrial (chiQuenched r r) a ζ lam ξs b)
      (g := fun b ↦ (1 + a * r) * ξs - ζ - a * chiQuenchedDerivB0 r (lam - a * b)) (b₀ := Bs)
      (fun b ↦ hasDerivAt_localHeightTrial_quenched_uniform_B a r ζ lam ξs b)
      (fun b₁ b₂ hlt ↦ by
        have hm := strictMono_chiQuenchedDerivB0 hr (show lam - a * b₂ < lam - a * b₁ by nlinarith)
        nlinarith)
      (by rw [harg]; dsimp [ξs]; field_simp [hden.ne']; ring) B
    rwa [hval_all ξs] at hmin
  have hupp : ∀ ξ, sInf (Set.range fun B ↦ localHeightTrial (chiQuenched r r) a ζ lam ξ B) ≤ V :=
    fun ξ ↦ (csInf_le (bddBelow_localHeightTrial_chiQuenched ha hr hr ζ lam ξ) ⟨Bs, rfl⟩).trans_eq
      (hval_all ξ)
  exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨ξ, rfl⟩; exact hupp ξ))
    (le_csSup ⟨V, by rintro _ ⟨ξ, rfl⟩; exact hupp ξ⟩ ⟨ξs, hleast.csInf_eq⟩)

/-- Exact evaluation of `muQuenchedCurrent` at uniform density (`0 ≤ a`, `0 < r`). -/
theorem muQuenchedCurrent_uniform {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (lam : ℝ) :
    muQuenchedCurrent a r r lam = chiQuenched r r 0 (lam / (1 + a * r)) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [muQuenchedCurrent_eq_sSup_sInf]; simp only [zero_mul, add_zero, div_one]
    have hfn : ∀ ξ B, currentTrial (chiQuenched r r) 0 lam ξ B =
        (B - r * lam) * ξ + chiQuenched r r 0 lam := fun ξ B ↦ by
      rw [currentTrial_def, zero_mul, sub_zero, chiQuenched_uniform_eq]; ring
    have h0 : ∀ ξ : ℝ, sInf (Set.range fun B ↦ currentTrial (chiQuenched r r) 0 lam ξ B) =
        if ξ = 0 then chiQuenched r r 0 lam else 0 := fun ξ ↦ by
      split_ifs with hξ
      · subst hξ; simp_rw [hfn, mul_zero, zero_add]; simp [Set.range_const]
      · exact Real.sInf_of_not_bddBelow fun ⟨M, hM⟩ ↦ by
          have h1 := hM ⟨r * lam + (M - 1 - chiQuenched r r 0 lam) / ξ, rfl⟩
          dsimp at h1; rw [hfn, add_sub_cancel_left, div_mul_cancel₀ _ hξ] at h1; linarith
    simp_rw [h0]
    have hupp : ∀ ξ : ℝ, (if ξ = 0 then chiQuenched r r 0 lam else 0) ≤ chiQuenched r r 0 lam :=
      fun ξ ↦ by
        split_ifs
        · exact le_rfl
        · exact chiQuenched_uniform_zero_nonneg hr.le _
    exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨ξ, rfl⟩; exact hupp ξ))
      (le_csSup ⟨_, by rintro _ ⟨ξ, rfl⟩; exact hupp ξ⟩ ⟨(0 : ℝ), by simp⟩)
  · rw [muQuenchedCurrent_def, muQuenchedLocalHeight_uniform ha_pos hr 0 lam]; ring

private lemma chiQuenched_le_upper_nonneg {rMinus rPlus ξ β : ℝ} (hm : 0 ≤ rMinus)
    (hp : 0 ≤ rPlus) (hξ : 0 ≤ ξ) (hβ : 0 ≤ β) :
    chiQuenched rMinus rPlus ξ β ≤
      -rPlus * ξ * β + (rMinus + rPlus) * ∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand β u := by
  rw [chiQuenched_def]
  have h1 : ∫ u in Ioi ξ, chiQuenchedIntegrand β u ≤ ∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand β u :=
    setIntegral_mono_set (integrableOn_chiQuenchedIntegrand β 0)
      (Eventually.of_forall (chiQuenchedIntegrand_nonneg hβ))
      (ae_of_all _ fun _ hx ↦ Ioi_subset_Ioi hξ hx)
  have hsplit : ∫ u in Ioi (-ξ), chiQuenchedIntegrand (-β) u =
      (∫ u in Ioc (-ξ) 0, chiQuenchedIntegrand (-β) u) +
        ∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand (-β) u := by
    rw [← Ioc_union_Ioi_eq_Ioi (by linarith : -ξ ≤ 0)]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_chiQuenchedIntegrand (-β) (-ξ)).mono_set Ioc_subset_Ioi_self)
      (integrableOn_chiQuenchedIntegrand (-β) 0)
  have hneg_np : ∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand (-β) u ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioi fun u _ ↦ chiQuenchedIntegrand_nonpos (by linarith) u
  have hIoc : ∫ u in Ioc (-ξ) 0, chiQuenchedIntegrand (-β) u ≤
      -ξ * β + ∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand β u := by
    have hch : ∫ u in Ioc (-ξ) 0, chiQuenchedIntegrand (-β) u =
        ∫ v in Ioc 0 ξ, (-β + chiQuenchedIntegrand β v) := by
      rw [← intervalIntegral.integral_of_le (by linarith : -ξ ≤ 0),
        ← intervalIntegral.integral_of_le hξ]
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ξ)
        (fun u ↦ chiQuenchedIntegrand (-β) u)
      simp only [neg_zero] at hneg
      rw [← hneg]; exact intervalIntegral.integral_congr fun v _ ↦ chiQuenchedIntegrand_neg_neg β v
    rw [hch, integral_add continuous_const.integrableOn_Ioc
      ((integrableOn_chiQuenchedIntegrand β 0).mono_set Ioc_subset_Ioi_self),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hξ]
    have hsub : ∫ v in Ioc 0 ξ, chiQuenchedIntegrand β v ≤
        ∫ v in Ioi (0 : ℝ), chiQuenchedIntegrand β v :=
      setIntegral_mono_set (integrableOn_chiQuenchedIntegrand β 0)
        (Eventually.of_forall (chiQuenchedIntegrand_nonneg hβ))
        (ae_of_all _ fun _ hx ↦ Ioc_subset_Ioi_self hx)
    linarith
  have hm1 := mul_le_mul_of_nonneg_left h1 hm
  have hp1 := mul_le_mul_of_nonneg_left (by linarith : ∫ u in Ioi (-ξ),
    chiQuenchedIntegrand (-β) u ≤
    -ξ * β + ∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand β u) hp
  linarith

private lemma chiQuenched_le_upper_nonpos {rMinus rPlus ξ β : ℝ} (hm : 0 ≤ rMinus)
    (hp : 0 ≤ rPlus) (hξ : ξ ≤ 0) (hβ : 0 ≤ β) :
    chiQuenched rMinus rPlus ξ β ≤
      -rMinus * ξ * β + rMinus * ∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand β u := by
  rw [chiQuenched_def]
  have hneg_np : ∫ u in Ioi (-ξ), chiQuenchedIntegrand (-β) u ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioi fun u _ ↦ chiQuenchedIntegrand_nonpos (by linarith) u
  have hsplit : ∫ u in Ioi ξ, chiQuenchedIntegrand β u =
      (∫ u in Ioc ξ 0, chiQuenchedIntegrand β u) +
        ∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand β u := by
    rw [← Ioc_union_Ioi_eq_Ioi hξ]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_chiQuenchedIntegrand β ξ).mono_set Ioc_subset_Ioi_self)
      (integrableOn_chiQuenchedIntegrand β 0)
  have hIoc : ∫ u in Ioc ξ 0, chiQuenchedIntegrand β u ≤ -ξ * β := by
    have hmono := setIntegral_mono_on
      ((integrableOn_chiQuenchedIntegrand β ξ).mono_set Ioc_subset_Ioi_self)
      (continuous_const.integrableOn_Ioc : IntegrableOn (fun _ : ℝ ↦ β) (Ioc ξ 0))
      measurableSet_Ioc fun u _ ↦ by
        rw [chiQuenchedIntegrand_def]
        exact (Real.log_le_log (one_add_exp_sub_one_mul_erfcHalf_pos β u) (by
          linarith [mul_le_of_le_one_right (sub_nonneg.mpr (Real.one_le_exp hβ))
            (erfcHalf_le_one u)])).trans (Real.log_exp β).le
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hξ] at hmono; linarith
  have hm1 := mul_le_mul_of_nonneg_left (by linarith : ∫ u in Ioi ξ, chiQuenchedIntegrand β u ≤
    -ξ * β + ∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand β u) hm
  linarith [mul_nonpos_of_nonneg_of_nonpos hp hneg_np]

private lemma rpow_div_le_max_mul {d d₁ d₂ lam : ℝ} (hd : 0 < d)
    (hlam : 0 ≤ lam) (hle : 1 / d ≤ max (1 / d₁) (1 / d₂)) :
    (lam / d) ^ (3 / 2 : ℝ) ≤ max (1 / d₁) (1 / d₂) ^ (3 / 2 : ℝ) * lam ^ (3 / 2 : ℝ) := by
  rw [show lam / d = (1 / d) * lam by ring, Real.mul_rpow (by positivity) hlam]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hle (by norm_num))
    (Real.rpow_nonneg hlam _)

private lemma quenched_rpow_lower_core {rMinus rPlus c ε : ℝ} (hm : 0 < rMinus) (hp : 0 < rPlus)
    (hc : 0 < c) (hε : 0 < ε) (hquad : rPlus * ε ^ 2 ≤ 2 * c) :
    ∃ lam₀ : ℝ, 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      (c * ε / 4) * lam ^ (3 / 2 : ℝ) ≤
        c * (lam * (ε * √lam)) - (rMinus + rPlus) * (2 / √π) -
          rPlus * (ε * √lam) * ((ε * √lam + 1) ^ 2 / 4 + Real.log (2 * √π)) := by
  let K₀ : ℝ := (rMinus + rPlus) * (2 / √π) + rPlus * (1 / 4 + Real.log (2 * √π)) * ε
  let K₁ : ℝ := rPlus * (1 / 2) * ε ^ 2
  have hK0 : 0 ≤ K₀ := add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg hp.le (add_nonneg (by norm_num)
      (Real.log_nonneg one_le_two_mul_sqrt_pi))) hε.le)
  have hK1 : 0 ≤ K₁ := by dsimp [K₁]; positivity
  refine ⟨max 1 ((4 * (K₀ + K₁) / (c * ε) + 1) ^ 2), le_max_left _ _, fun lam hlam ↦ ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam_pos : 0 < lam := by linarith
  set ξ := ε * √lam
  have hsqrt1 : 1 ≤ √lam := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam1
  have hsqrt_big : 4 * (K₀ + K₁) / (c * ε) ≤ √lam := by
    have h1 : (4 * (K₀ + K₁) / (c * ε) + 1) ^ 2 ≤ lam := (le_max_right _ _).trans hlam
    have h2 : 4 * (K₀ + K₁) / (c * ε) + 1 ≤ √lam := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * (K₀ + K₁) / (c * ε) + 1)]
      exact Real.sqrt_le_sqrt h1
    linarith
  have hcub : rPlus * ξ ^ 3 / 4 ≤ (c * ε / 2) * (lam * √lam) := by
    have h1 : rPlus * ξ ^ 3 / 4 = (rPlus * ε ^ 2 / 4) * (ε * (lam * √lam)) := by
      dsimp [ξ]; rw [show (ε * √lam) ^ 3 = ε ^ 3 * ((√lam) ^ 2 * √lam) by ring,
        Real.sq_sqrt hlam_pos.le]; ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_right hquad
      (mul_nonneg hε.le (by positivity : 0 ≤ lam * √lam))
    linarith
  have hrem : (rMinus + rPlus) * (2 / √π) + rPlus * ξ * (ξ / 2 + 1 / 4 + Real.log (2 * √π)) ≤
      (c * ε / 4) * (lam * √lam) := by
    have h1 : (rMinus + rPlus) * (2 / √π) + rPlus * ξ * (ξ / 2 + 1 / 4 + Real.log (2 * √π)) =
        (rMinus + rPlus) * (2 / √π) + rPlus * (1 / 4 + Real.log (2 * √π)) * ε * √lam +
          K₁ * lam := by
      dsimp [ξ, K₁]; linear_combination (rPlus * ε ^ 2 / 2) * Real.sq_sqrt hlam_pos.le
    have h2 : (rMinus + rPlus) * (2 / √π) +
        rPlus * (1 / 4 + Real.log (2 * √π)) * ε * √lam ≤ K₀ * lam := by
      dsimp [K₀]
      have hrl : √lam ≤ lam := by nlinarith [Real.sq_sqrt hlam_pos.le]
      have hpos : 0 ≤ rPlus * (1 / 4 + Real.log (2 * √π)) * ε :=
        mul_nonneg (mul_nonneg hp.le (add_nonneg (by norm_num)
          (Real.log_nonneg one_le_two_mul_sqrt_pi))) hε.le
      nlinarith [show (0 : ℝ) < (rMinus + rPlus) * (2 / √π) by positivity]
    have h3 : (K₀ + K₁) * lam ≤ (c * ε / 4) * (lam * √lam) := by
      have h4 : 4 * (K₀ + K₁) ≤ √lam * (c * ε) := (div_le_iff₀ (mul_pos hc hε)).mp hsqrt_big
      have h5 := mul_le_mul_of_nonneg_right h4 hlam_pos.le
      linarith
    linarith
  rw [← mul_sqrt_eq_rpow hlam_pos.le]
  linarith [show c * (lam * ξ) = (c * ε) * (lam * √lam) by dsimp [ξ]; ring,
    show rPlus * ξ * ((ξ + 1) ^ 2 / 4 + Real.log (2 * √π)) =
      rPlus * ξ ^ 3 / 4 + rPlus * ξ * (ξ / 2 + 1 / 4 + Real.log (2 * √π)) by ring]

/-- Two-sided $\lambda^{3/2}$ scaling for `muQuenchedTracer` at general step density
(`rMinus > 0`, `rPlus > 0`, `letter.tex`, line 117). -/
theorem muQuenchedTracer_two_sided_rpow_atTop {rMinus rPlus : ℝ} (hm : 0 < rMinus)
    (hp : 0 < rPlus) :
    ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      c₁ * lam ^ (3 / 2 : ℝ) ≤ muQuenchedTracer rMinus rPlus lam ∧
        muQuenchedTracer rMinus rPlus lam ≤ c₂ * lam ^ (3 / 2 : ℝ) := by
  obtain ⟨_, α₂, _, hα₂, hbounds⟩ := chiQuenchedIntegrand_integral_bounds
  let ε : ℝ := 1 / √(rPlus + 1)
  have hε : 0 < ε := by positivity
  have hquad : rPlus * ε ^ 2 ≤ 2 * (1 : ℝ) := by
    dsimp [ε]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith), mul_one_div]
    have h1 : rPlus / (rPlus + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  obtain ⟨lam₁, hlam₁, hcore⟩ := quenched_rpow_lower_core hm hp zero_lt_one hε hquad
  let c₂ : ℝ := (rMinus + rPlus) * α₂ * max (1 / rMinus) (1 / rPlus) ^ (3 / 2 : ℝ)
  refine ⟨1 * ε / 4, c₂, max lam₁ (2 * max rMinus rPlus), by positivity, by positivity,
    hlam₁.trans (le_max_left _ _), fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := by linarith [hlam₁.trans ((le_max_left _ _).trans hlam)]
  have hlam_rm : 2 ≤ lam / rMinus := (le_div_iff₀ hm).mpr
    (by linarith [(le_max_right _ _).trans hlam, le_max_left rMinus rPlus])
  have hlam_rp : 2 ≤ lam / rPlus := (le_div_iff₀ hp).mpr
    (by linarith [(le_max_right _ _).trans hlam, le_max_right rMinus rPlus])
  have hupp : ∀ ξ, sInf (Set.range fun B ↦ tracerTrial (chiQuenched rMinus rPlus) lam ξ B) ≤
      c₂ * lam ^ (3 / 2 : ℝ) := fun ξ ↦ by
    have hbdd : BddBelow (Set.range fun B ↦ tracerTrial (chiQuenched rMinus rPlus) lam ξ B) :=
      ⟨ξ * lam - (rMinus + rPlus) * (2 / √π + |ξ| * ((|ξ| + 1) ^ 2 / 4 + Real.log (2 * √π))),
        by rintro _ ⟨B, rfl⟩; dsimp only; rw [tracerTrial_def]
           linarith [chiQuenched_ge_universal hm.le hp.le ξ B]⟩
    rcases le_or_gt 0 ξ with hξ | hξ
    · refine (csInf_le hbdd ⟨lam / rPlus, rfl⟩).trans ?_
      dsimp only; rw [tracerTrial_def]
      have h1 := chiQuenched_le_upper_nonneg hm.le hp.le hξ (div_nonneg hlam_pos.le hp.le)
      have h2 := (hbounds (lam / rPlus) hlam_rp).2.trans (mul_le_mul_of_nonneg_left
        (rpow_div_le_max_mul hp hlam_pos.le (le_max_right (1 / rMinus) (1 / rPlus))) hα₂.le)
      have h3 : -rPlus * ξ * (lam / rPlus) = -(ξ * lam) := by field_simp [hp.ne']
      have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ rMinus + rPlus)
      dsimp [c₂]; linarith [show (rMinus + rPlus) * (α₂ * (max (1 / rMinus) (1 / rPlus) ^
        (3 / 2 : ℝ) * lam ^ (3 / 2 : ℝ))) = (rMinus + rPlus) * α₂ *
        max (1 / rMinus) (1 / rPlus) ^ (3 / 2 : ℝ) * lam ^ (3 / 2 : ℝ) by ring]
    · refine (csInf_le hbdd ⟨lam / rMinus, rfl⟩).trans ?_
      dsimp only; rw [tracerTrial_def]
      have h1 := chiQuenched_le_upper_nonpos hm.le hp.le hξ.le (div_nonneg hlam_pos.le hm.le)
      have h2 := (hbounds (lam / rMinus) hlam_rm).2.trans (mul_le_mul_of_nonneg_left
        (rpow_div_le_max_mul hm hlam_pos.le (le_max_left (1 / rMinus) (1 / rPlus))) hα₂.le)
      have h3 : -rMinus * ξ * (lam / rMinus) = -(ξ * lam) := by field_simp [hm.ne']
      have h4 := mul_le_mul_of_nonneg_left h2 hm.le
      have h5 : rMinus * (α₂ * (max (1 / rMinus) (1 / rPlus) ^ (3 / 2 : ℝ) * lam ^ (3 / 2 : ℝ))) ≤
          c₂ * lam ^ (3 / 2 : ℝ) := by
        dsimp [c₂]
        have hnn : 0 ≤ α₂ * max (1 / rMinus) (1 / rPlus) ^ (3 / 2 : ℝ) * lam ^ (3 / 2 : ℝ) :=
          mul_nonneg (mul_nonneg hα₂.le (Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg hlam_pos.le _)
        linarith [mul_le_mul_of_nonneg_right (by linarith : rMinus ≤ rMinus + rPlus) hnn]
      linarith
  rw [muQuenchedTracer_def]; constructor
  · set ξ := ε * √lam
    have hlow : ∀ B, (1 * ε / 4) * lam ^ (3 / 2 : ℝ) ≤
        tracerTrial (chiQuenched rMinus rPlus) lam ξ B := fun B ↦ by
      rw [tracerTrial_def, chiQuenched_def]
      have h1 := integral_chiQuenchedIntegrand_ge_of_nonneg (by positivity : 0 ≤ ξ) B
      have h2 := integral_chiQuenchedIntegrand_ge_universal (-ξ) (-B)
      rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ ξ)] at h2
      have h3 := hcore lam ((le_max_left _ _).trans hlam)
      nlinarith [mul_le_mul_of_nonneg_left h1 hm.le, mul_le_mul_of_nonneg_left h2 hp.le]
    exact (le_csInf (Set.range_nonempty _) (by rintro _ ⟨B, rfl⟩; exact hlow B)).trans
      (le_csSup ⟨_, by rintro _ ⟨x, rfl⟩; exact hupp x⟩ ⟨ξ, rfl⟩)
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hupp x)

/-- Two-sided $|\lambda|^{3/2}$ scaling for `muQuenchedTracer` as $\lambda \to -\infty$. -/
theorem muQuenchedTracer_two_sided_rpow_atBot {rMinus rPlus : ℝ} (hm : 0 < rMinus)
    (hp : 0 < rPlus) :
    ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ lam₀ ≤ -1 ∧ ∀ lam : ℝ, lam ≤ lam₀ →
      c₁ * |lam| ^ (3 / 2 : ℝ) ≤ muQuenchedTracer rMinus rPlus lam ∧
        muQuenchedTracer rMinus rPlus lam ≤ c₂ * |lam| ^ (3 / 2 : ℝ) :=
  two_sided_rpow_atBot_of_swap (fun lam ↦ (muQuenchedTracer_swap_neg rMinus rPlus lam).symm)
    (muQuenchedTracer_two_sided_rpow_atTop hp hm)

private lemma muQuenchedLocalHeight_upper_rpow {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ : ℝ) :
    ∃ c₂ lam₀ : ℝ, 0 < c₂ ∧ 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      ∀ ξ : ℝ, sInf (Set.range fun B ↦ localHeightTrial (chiQuenched rMinus rPlus) a ζ lam ξ B) ≤
        c₂ * lam ^ (3 / 2 : ℝ) := by
  obtain ⟨_, α₂, _, hα₂, hbounds⟩ := chiQuenchedIntegrand_integral_bounds
  let d₁ : ℝ := 1 + a * rMinus; let d₂ : ℝ := 1 + a * rPlus
  have hd₁ : 0 < d₁ := by dsimp [d₁]; positivity
  have hd₂ : 0 < d₂ := by dsimp [d₂]; positivity
  let c₂ : ℝ := (rMinus + rPlus) * α₂ * max (1 / d₁) (1 / d₂) ^ (3 / 2 : ℝ) +
    |ζ| * max (rMinus / d₁) (rPlus / d₂)
  refine ⟨c₂, max 1 (2 * max d₁ d₂), by positivity, le_max_left _ _, fun lam hlam ξ ↦ ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam_pos : 0 < lam := by linarith
  have hlam_d1 : 2 ≤ lam / d₁ := (le_div_iff₀ hd₁).mpr
    (by linarith [(le_max_right _ _).trans hlam, le_max_left d₁ d₂])
  have hlam_d2 : 2 ≤ lam / d₂ := (le_div_iff₀ hd₂).mpr
    (by linarith [(le_max_right _ _).trans hlam, le_max_right d₁ d₂])
  have hbdd := bddBelow_localHeightTrial_chiQuenched ha hm hp ζ lam ξ
  have hlam_le : lam ≤ lam ^ (3 / 2 : ℝ) := by
    rw [← mul_sqrt_eq_rpow hlam_pos.le]
    nlinarith [show 1 ≤ √lam by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam1]
  rcases le_or_gt 0 ξ with hξ | hξ
  · refine (csInf_le hbdd ⟨rPlus * lam / d₂, rfl⟩).trans ?_
    dsimp only; rw [localHeightTrial_def, show lam - a * (rPlus * lam / d₂) = lam / d₂ by
      dsimp [d₂]; field_simp [hd₂.ne']; ring]
    have h1 := chiQuenched_le_upper_nonneg hm.le hp.le hξ (div_nonneg hlam_pos.le hd₂.le)
    have h2 := (hbounds (lam / d₂) hlam_d2).2.trans (mul_le_mul_of_nonneg_left
      (rpow_div_le_max_mul hd₂ hlam_pos.le (le_max_right (1 / d₁) (1 / d₂))) hα₂.le)
    have h3 : (ξ - ζ) * (rPlus * lam / d₂) - rPlus * ξ * (lam / d₂) =
        -(ζ * (rPlus / d₂)) * lam := by field_simp [hd₂.ne']; ring
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ rMinus + rPlus)
    have h5 : -(ζ * (rPlus / d₂)) * lam ≤
        |ζ| * max (rMinus / d₁) (rPlus / d₂) * lam ^ (3 / 2 : ℝ) := by
      have hz : -(ζ * (rPlus / d₂)) ≤ |ζ| * max (rMinus / d₁) (rPlus / d₂) :=
        (neg_le_abs _).trans (by
          rw [abs_mul, abs_of_pos (div_pos hp hd₂)]; gcongr; exact le_max_right _ _)
      exact (mul_le_mul_of_nonneg_right hz hlam_pos.le).trans
        (mul_le_mul_of_nonneg_left hlam_le (by positivity))
    dsimp [c₂]; linarith [show (rMinus + rPlus) * (α₂ * (max (1 / d₁) (1 / d₂) ^ (3 / 2 : ℝ) *
      lam ^ (3 / 2 : ℝ))) = (rMinus + rPlus) * α₂ * max (1 / d₁) (1 / d₂) ^ (3 / 2 : ℝ) *
      lam ^ (3 / 2 : ℝ) by ring]
  · refine (csInf_le hbdd ⟨rMinus * lam / d₁, rfl⟩).trans ?_
    dsimp only; rw [localHeightTrial_def, show lam - a * (rMinus * lam / d₁) = lam / d₁ by
      dsimp [d₁]; field_simp [hd₁.ne']; ring]
    have h1 := chiQuenched_le_upper_nonpos hm.le hp.le hξ.le (div_nonneg hlam_pos.le hd₁.le)
    have h2 := (hbounds (lam / d₁) hlam_d1).2.trans (mul_le_mul_of_nonneg_left
      (rpow_div_le_max_mul hd₁ hlam_pos.le (le_max_left (1 / d₁) (1 / d₂))) hα₂.le)
    have h3 : (ξ - ζ) * (rMinus * lam / d₁) - rMinus * ξ * (lam / d₁) =
        -(ζ * (rMinus / d₁)) * lam := by field_simp [hd₁.ne']; ring
    have h4 := mul_le_mul_of_nonneg_left h2 hm.le
    have h5 : -(ζ * (rMinus / d₁)) * lam ≤
        |ζ| * max (rMinus / d₁) (rPlus / d₂) * lam ^ (3 / 2 : ℝ) := by
      have hz : -(ζ * (rMinus / d₁)) ≤ |ζ| * max (rMinus / d₁) (rPlus / d₂) :=
        (neg_le_abs _).trans (by
          rw [abs_mul, abs_of_pos (div_pos hm hd₁)]; gcongr; exact le_max_left _ _)
      exact (mul_le_mul_of_nonneg_right hz hlam_pos.le).trans
        (mul_le_mul_of_nonneg_left hlam_le (by positivity))
    have h6 : rMinus * (α₂ * (max (1 / d₁) (1 / d₂) ^ (3 / 2 : ℝ) * lam ^ (3 / 2 : ℝ))) ≤
        (rMinus + rPlus) * α₂ * max (1 / d₁) (1 / d₂) ^ (3 / 2 : ℝ) * lam ^ (3 / 2 : ℝ) := by
      have hnn : 0 ≤ α₂ * max (1 / d₁) (1 / d₂) ^ (3 / 2 : ℝ) * lam ^ (3 / 2 : ℝ) :=
        mul_nonneg (mul_nonneg hα₂.le (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg hlam_pos.le _)
      linarith [mul_le_mul_of_nonneg_right (by linarith : rMinus ≤ rMinus + rPlus) hnn]
    dsimp [c₂]; linarith

private lemma muQuenchedLocalHeight_lower_rpow {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ : ℝ) :
    ∃ c₁ lam₀ : ℝ, 0 < c₁ ∧ 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      ∃ ξ : ℝ, ∀ B : ℝ,
        c₁ * lam ^ (3 / 2 : ℝ) ≤ localHeightTrial (chiQuenched rMinus rPlus) a ζ lam ξ B := by
  let ε : ℝ := min (1 / (2 * √2)) (min (1 / √(2 * a * rPlus + 1)) (a * rMinus / (16 * √2)))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hquad : rPlus * ε ^ 2 ≤ 2 * (1 / (4 * a)) := by
    have h1 : ε ≤ 1 / √(2 * a * rPlus + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε ^ 2 ≤ 1 / (2 * a * rPlus + 1) := by
      have := pow_le_pow_left₀ hε.le h1 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at this
    have h3 : rPlus * (1 / (2 * a * rPlus + 1)) ≤ 1 / (2 * a) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h4 := mul_le_mul_of_nonneg_left h2 hp.le
    linarith [show 2 * (1 / (4 * a)) = 1 / (2 * a) by ring]
  obtain ⟨lam₁, hlam₁, hcore⟩ :=
    quenched_rpow_lower_core hm hp (by positivity : (0 : ℝ) < 1 / (4 * a)) hε hquad
  refine ⟨(1 / (4 * a)) * ε / 4, max (max 32 lam₁) ((2 * |ζ| / ε + 1) ^ 2), by positivity,
    (by norm_num : (1 : ℝ) ≤ 32).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun lam hlam ↦ ?_⟩
  have hlam32 : 32 ≤ lam := (le_max_left _ _).trans ((le_max_left _ _).trans hlam)
  set ξ := ε * √lam
  have hξ0 : 0 ≤ ξ := by positivity
  have hζ_le : 2 * |ζ| ≤ ξ := by
    have h1 : (2 * |ζ| / ε + 1) ^ 2 ≤ lam := (le_max_right _ _).trans hlam
    have h2 : 2 * |ζ| / ε + 1 ≤ √lam := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |ζ| / ε + 1)]; exact Real.sqrt_le_sqrt h1
    have h3 := (div_le_iff₀ hε).mp (by linarith : 2 * |ζ| / ε ≤ √lam); dsimp [ξ]; linarith
  have hd_low : ξ / 2 ≤ ξ - ζ := by linarith [le_abs_self ζ]
  have hd_upp : ξ - ζ ≤ 2 * ξ := by linarith [neg_le_abs ζ]
  refine ⟨ξ, fun B ↦ ?_⟩
  rw [localHeightTrial_def]
  set β := lam - a * B
  rw [show (ξ - ζ) * B = ((ξ - ζ) / a) * (lam - β) by dsimp [β]; field_simp [ha.ne']; ring]
  have hbase : ((ξ - ζ) / a) * (lam / 2) - (rMinus + rPlus) * (2 / √π) -
      rPlus * ξ * ((ξ + 1) ^ 2 / 4 + Real.log (2 * √π)) ≤
      ((ξ - ζ) / a) * (lam - β) + chiQuenched rMinus rPlus ξ β := by
    have h2 := integral_chiQuenchedIntegrand_ge_universal (-ξ) (-β)
    rw [abs_neg, abs_of_nonneg hξ0] at h2
    rcases le_or_gt β (lam / 2) with hβ | hβ
    · rw [chiQuenched_def]
      have h1 := integral_chiQuenchedIntegrand_ge_of_nonneg hξ0 β
      have hlin := mul_le_mul_of_nonneg_left (by linarith : lam / 2 ≤ lam - β)
        (div_nonneg (by linarith : 0 ≤ ξ - ζ) ha.le)
      nlinarith [mul_le_mul_of_nonneg_left h1 hm.le, mul_le_mul_of_nonneg_left h2 hp.le]
    · have hβ16 : 16 ≤ β := by linarith
      have hsqrt_rel : √lam ≤ √2 * √β := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
      have h2ξ : 2 * ξ ≤ √β := by
        have hε1 : ε ≤ 1 / (2 * √2) := min_le_left _ _
        have h1 := mul_le_mul_of_nonneg_right hε1 (Real.sqrt_nonneg lam)
        have h2 := mul_le_mul_of_nonneg_left hsqrt_rel (by positivity : 0 ≤ 2 * (1 / (2 * √2)))
        have h3 : 2 * (1 / (2 * √2)) * (√2 * √β) = √β := by
          field_simp [(by positivity : (0 : ℝ) < √2).ne']
        dsimp [ξ]; linarith
      have h1 := integral_chiQuenchedIntegrand_ge_rpow hβ16 h2ξ
      have hkill : ((ξ - ζ) / a) * β ≤ (rMinus / 8) * β ^ (3 / 2 : ℝ) := by
        have hε3 : ε ≤ a * rMinus / (16 * √2) := (min_le_right _ _).trans (min_le_right _ _)
        have h4 : 2 * ε * √2 / a ≤ rMinus / 8 := by
          rw [div_le_iff₀ ha]
          have h5 := mul_le_mul_of_nonneg_right hε3 (by positivity : 0 ≤ 2 * √2)
          have h6 : a * rMinus / (16 * √2) * (2 * √2) = rMinus / 8 * a := by
            field_simp [(by positivity : (0 : ℝ) < √2).ne']; ring
          linarith
        have h3 : (ξ - ζ) / a ≤ (rMinus / 8) * √β := by
          have h5 : (ξ - ζ) / a ≤ (2 * ε * √2 / a) * √β := by
            rw [div_le_iff₀ ha]; dsimp [ξ]
            have h6 : (2 * ε * √2 / a) * √β * a = 2 * ε * (√2 * √β) := by
              field_simp [ha.ne']
            have h7 := mul_le_mul_of_nonneg_left hsqrt_rel (by positivity : 0 ≤ 2 * ε)
            linarith
          exact h5.trans (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg β))
        rw [← mul_sqrt_eq_rpow (by linarith : 0 ≤ β)]
        nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ β)]
      rw [chiQuenched_def]
      have hlin : ((ξ - ζ) / a) * (lam / 2) ≤ ((ξ - ζ) / a) * lam := by
        nlinarith [div_nonneg (by linarith : 0 ≤ ξ - ζ) ha.le]
      nlinarith [mul_le_mul_of_nonneg_left h1 hm.le, mul_le_mul_of_nonneg_left h2 hp.le,
        show ((ξ - ζ) / a) * (lam - β) = ((ξ - ζ) / a) * lam - ((ξ - ζ) / a) * β by ring,
        show (0 : ℝ) < rMinus * (2 / √π) by positivity]
  have hlead : (1 / (4 * a)) * (lam * ξ) ≤ ((ξ - ζ) / a) * (lam / 2) := by
    have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd_low ha.le)
      (by linarith : 0 ≤ lam / 2)
    linarith [show (ξ / 2 / a) * (lam / 2) = (1 / (4 * a)) * (lam * ξ) by ring]
  linarith [hcore lam ((le_max_right _ _).trans ((le_max_left _ _).trans hlam))]

/-- Two-sided $\lambda^{3/2}$ scaling for `muQuenchedLocalHeight` at general step density
(`a > 0`, `rMinus > 0`, `rPlus > 0`, `letter.tex`, lines 117, 242). -/
theorem muQuenchedLocalHeight_two_sided_rpow_atTop {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ : ℝ) :
    ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      c₁ * lam ^ (3 / 2 : ℝ) ≤ muQuenchedLocalHeight a rMinus rPlus ζ lam ∧
        muQuenchedLocalHeight a rMinus rPlus ζ lam ≤ c₂ * lam ^ (3 / 2 : ℝ) := by
  obtain ⟨c₂, lam₂, hc₂, hlam₂, hupp⟩ := muQuenchedLocalHeight_upper_rpow ha hm hp ζ
  obtain ⟨c₁, lam₁, hc₁, hlam₁, hlow⟩ := muQuenchedLocalHeight_lower_rpow ha hm hp ζ
  refine ⟨c₁, c₂, max lam₁ lam₂, hc₁, hc₂, hlam₁.trans (le_max_left _ _), fun lam hlam ↦ ?_⟩
  have hu := hupp lam ((le_max_right _ _).trans hlam)
  obtain ⟨ξ, hl⟩ := hlow lam ((le_max_left _ _).trans hlam)
  rw [muQuenchedLocalHeight_def]
  exact ⟨(le_csInf (Set.range_nonempty _) (by rintro _ ⟨B, rfl⟩; exact hl B)).trans
    (le_csSup ⟨_, by rintro _ ⟨x, rfl⟩; exact hu x⟩ ⟨ξ, rfl⟩),
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hu x)⟩

/-- Two-sided $|\lambda|^{3/2}$ scaling for `muQuenchedLocalHeight` as $\lambda \to -\infty$. -/
theorem muQuenchedLocalHeight_two_sided_rpow_atBot {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ : ℝ) :
    ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ lam₀ ≤ -1 ∧ ∀ lam : ℝ, lam ≤ lam₀ →
      c₁ * |lam| ^ (3 / 2 : ℝ) ≤ muQuenchedLocalHeight a rMinus rPlus ζ lam ∧
        muQuenchedLocalHeight a rMinus rPlus ζ lam ≤ c₂ * |lam| ^ (3 / 2 : ℝ) :=
  two_sided_rpow_atBot_of_swap
    (fun lam ↦ (muQuenchedLocalHeight_swap_neg a rMinus rPlus ζ lam).symm)
    (muQuenchedLocalHeight_two_sided_rpow_atTop ha hp hm (-ζ))

/-- Two-sided $\lambda^{3/2}$ scaling for `muQuenchedCurrent` at general step density
(`a > 0`, `rMinus > 0`, `rPlus > 0`, `letter.tex`, line 117). -/
theorem muQuenchedCurrent_two_sided_rpow_atTop {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) :
    ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      c₁ * lam ^ (3 / 2 : ℝ) ≤ muQuenchedCurrent a rMinus rPlus lam ∧
        muQuenchedCurrent a rMinus rPlus lam ≤ c₂ * lam ^ (3 / 2 : ℝ) := by
  simpa only [muQuenchedCurrent_def] using muQuenchedLocalHeight_two_sided_rpow_atTop ha hm hp 0

/-- Two-sided $|\lambda|^{3/2}$ scaling for `muQuenchedCurrent` as $\lambda \to -\infty$. -/
theorem muQuenchedCurrent_two_sided_rpow_atBot {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) :
    ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ lam₀ ≤ -1 ∧ ∀ lam : ℝ, lam ≤ lam₀ →
      c₁ * |lam| ^ (3 / 2 : ℝ) ≤ muQuenchedCurrent a rMinus rPlus lam ∧
        muQuenchedCurrent a rMinus rPlus lam ≤ c₂ * |lam| ^ (3 / 2 : ℝ) := by
  simpa only [muQuenchedCurrent_def] using muQuenchedLocalHeight_two_sided_rpow_atBot ha hm hp 0


/-! ## Legendre-Transform Cubic Far-Tail Asymptotics -/

private lemma mul_sub_rpow_le_cube {c o lam : ℝ} (hc : 0 < c) (ho : 0 ≤ o) (hlam : 0 ≤ lam) :
    lam * o - c * lam ^ (3 / 2 : ℝ) ≤ (4 / (27 * c ^ 2)) * o ^ 3 := by
  set t := √lam
  have ht : 0 ≤ t := Real.sqrt_nonneg lam
  have ht2 : t ^ 2 = lam := Real.sq_sqrt hlam
  have ht3 : t ^ 3 = lam ^ (3 / 2 : ℝ) := by rw [pow_succ, ht2, ← mul_sqrt_eq_rpow hlam]
  have hfac : c * t ^ 3 - o * t ^ 2 + (4 / (27 * c ^ 2)) * o ^ 3 =
      c * (t - 2 * o / (3 * c)) ^ 2 * (t + o / (3 * c)) := by
    field_simp [hc.ne']; ring
  have hnn : 0 ≤ c * (t - 2 * o / (3 * c)) ^ 2 * (t + o / (3 * c)) := by positivity
  rw [← ht3, ← ht2]; linarith

private lemma mul_sub_rpow_eq_cube_at_opt {c o : ℝ} (hc : 0 < c) (ho : 0 ≤ o) :
    (2 * o / (3 * c)) ^ 2 * o - c * ((2 * o / (3 * c)) ^ 2) ^ (3 / 2 : ℝ) =
      (4 / (27 * c ^ 2)) * o ^ 3 := by
  set t := 2 * o / (3 * c)
  have ht : 0 ≤ t := by positivity
  have hrpow : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := by
    rw [← mul_sqrt_eq_rpow (sq_nonneg t), Real.sqrt_sq ht]; ring
  rw [hrpow]; dsimp [t]; field_simp [hc.ne']; ring

private lemma bddAbove_and_realConvexConjugate_le_cube {μ : ℝ → ℝ} {M c₁ lam₀ o : ℝ} (hM : 0 ≤ M)
    (hlow : ∀ lam : ℝ, -M ≤ μ lam) (hc₁ : 0 < c₁) (hlam₀ : 0 ≤ lam₀)
    (hge : ∀ lam : ℝ, lam₀ ≤ lam → c₁ * lam ^ (3 / 2 : ℝ) ≤ μ lam) (ho : 0 ≤ o) :
    BddAbove (Set.range fun lam : ℝ ↦ lam * o - μ lam) ∧
      realConvexConjugate μ o ≤ (4 / (27 * c₁ ^ 2)) * o ^ 3 + lam₀ * o + M := by
  have hpt : ∀ lam : ℝ, lam * o - μ lam ≤ (4 / (27 * c₁ ^ 2)) * o ^ 3 + lam₀ * o + M := fun lam ↦ by
    have hcub_nn : 0 ≤ (4 / (27 * c₁ ^ 2)) * o ^ 3 := by positivity
    have hlin_nn : 0 ≤ lam₀ * o := mul_nonneg hlam₀ ho
    rcases le_or_gt lam 0 with hlam0 | hlam0
    · linarith [mul_nonpos_of_nonpos_of_nonneg hlam0 ho, hlow lam]
    · rcases lt_or_ge lam lam₀ with hlam_lt | hlam_ge
      · linarith [mul_le_mul_of_nonneg_right hlam_lt.le ho, hlow lam]
      · linarith [hge lam hlam_ge, mul_sub_rpow_le_cube hc₁ ho hlam0.le]
  refine ⟨⟨_, by rintro _ ⟨lam, rfl⟩; exact hpt lam⟩, ?_⟩
  rw [realConvexConjugate_apply]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨lam, rfl⟩; exact hpt lam)

private lemma cube_le_realConvexConjugate {μ : ℝ → ℝ} {c₂ lam₀ o : ℝ} (hc₂ : 0 < c₂)
    (hlam₀ : 0 ≤ lam₀) (hle : ∀ lam : ℝ, lam₀ ≤ lam → μ lam ≤ c₂ * lam ^ (3 / 2 : ℝ))
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * o - μ lam))
    (ho : (3 * c₂ / 2) * √lam₀ ≤ o) :
    (4 / (27 * c₂ ^ 2)) * o ^ 3 ≤ realConvexConjugate μ o := by
  have ho0 : 0 ≤ o := le_trans (by positivity) ho
  let lam : ℝ := (2 * o / (3 * c₂)) ^ 2
  have hlam_ge : lam₀ ≤ lam := by
    have h1 : √lam₀ ≤ 2 * o / (3 * c₂) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg lam₀) h1 2
    rwa [Real.sq_sqrt hlam₀] at h2
  calc (4 / (27 * c₂ ^ 2)) * o ^ 3
      = lam * o - c₂ * lam ^ (3 / 2 : ℝ) := (mul_sub_rpow_eq_cube_at_opt hc₂ ho0).symm
    _ ≤ lam * o - μ lam := by linarith [hle lam hlam_ge]
    _ ≤ realConvexConjugate μ o := mul_sub_le_realConvexConjugate hbdd lam

private lemma le_sSup_of_mem_of_nonpos {S : Set ℝ} {m y : ℝ} (hy : y ∈ S) (hmy : m ≤ y)
    (hm0 : m ≤ 0) : m ≤ sSup S := by
  by_cases hbdd : BddAbove S
  · exact hmy.trans (le_csSup hbdd hy)
  · rw [Real.sSup_of_not_bddAbove hbdd]; exact hm0

/-- Negation symmetry of the real convex conjugate. -/
theorem realConvexConjugate_swap_neg {μ₁ μ₂ : ℝ → ℝ} (hfg : ∀ lam : ℝ, μ₁ lam = μ₂ (-lam))
    (o : ℝ) : realConvexConjugate μ₁ o = realConvexConjugate μ₂ (-o) := by
  rw [realConvexConjugate_apply, realConvexConjugate_apply]
  congr 1; ext y; simp only [Set.mem_range]; constructor
  · rintro ⟨lam, rfl⟩; exact ⟨-lam, by rw [hfg lam]; ring⟩
  · rintro ⟨lam, rfl⟩; exact ⟨-lam, by rw [hfg (-lam), neg_neg]; ring⟩

/-- Two-sided cubic right-tail bounds for `realConvexConjugate μ` from two-sided $\lambda^{3/2}$
bounds on $\mu$ and a global lower bound. -/
theorem realConvexConjugate_cubic_two_sided_atTop {μ : ℝ → ℝ} {M c₁ c₂ lam₀ : ℝ} (hM : 0 ≤ M)
    (hlow : ∀ lam : ℝ, -M ≤ μ lam) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlam₀ : 1 ≤ lam₀)
    (hscale : ∀ lam : ℝ, lam₀ ≤ lam →
      c₁ * lam ^ (3 / 2 : ℝ) ≤ μ lam ∧ μ lam ≤ c₂ * lam ^ (3 / 2 : ℝ)) :
    ∃ d₁ d₂ o₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ 1 ≤ o₀ ∧ ∀ o : ℝ, o₀ ≤ o →
      d₁ * o ^ 3 ≤ realConvexConjugate μ o ∧ realConvexConjugate μ o ≤ d₂ * o ^ 3 := by
  refine ⟨4 / (27 * c₂ ^ 2), 4 / (27 * c₁ ^ 2) + 1,
    max (max 1 ((3 * c₂ / 2) * √lam₀)) (lam₀ + M + 1), by positivity, by positivity,
    (le_max_left _ _).trans (le_max_left _ _), fun o ho ↦ ?_⟩
  have ho1 : 1 ≤ o := ((le_max_left _ _).trans (le_max_left _ _)).trans ho
  have ho_opt : (3 * c₂ / 2) * √lam₀ ≤ o := ((le_max_right _ _).trans (le_max_left _ _)).trans ho
  have ho_rem : lam₀ + M + 1 ≤ o := (le_max_right _ _).trans ho
  obtain ⟨hbdd, hupp⟩ := bddAbove_and_realConvexConjugate_le_cube hM hlow hc₁
    (by linarith : 0 ≤ lam₀) (fun lam hlam ↦ (hscale lam hlam).1) (by linarith : 0 ≤ o)
  refine ⟨cube_le_realConvexConjugate hc₂ (by linarith : 0 ≤ lam₀)
    (fun lam hlam ↦ (hscale lam hlam).2) hbdd ho_opt, ?_⟩
  have hrem : lam₀ * o + M ≤ o ^ 3 := by
    have h1 : lam₀ * o + M ≤ (lam₀ + M) * o := by nlinarith
    have h2 : (lam₀ + M) * o ≤ o ^ 2 := by nlinarith
    have h3 : o ^ 2 ≤ o ^ 3 := by nlinarith [sq_nonneg o]
    linarith
  linarith

/-- Exact cubic right-tail limit for `realConvexConjugate μ` when
$\mu(\lambda) / \lambda^{3/2} \to L > 0$ as $\lambda \to +\infty$. -/
theorem realConvexConjugate_cubic_tendsto_atTop {μ : ℝ → ℝ} {M L : ℝ} (hM : 0 ≤ M)
    (hlow : ∀ lam : ℝ, -M ≤ μ lam) (hL : 0 < L)
    (ht : Tendsto (fun lam : ℝ ↦ μ lam / lam ^ (3 / 2 : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun o : ℝ ↦ realConvexConjugate μ o / o ^ 3) atTop (𝓝 (4 / (27 * L ^ 2))) := by
  have hcont : ContinuousAt (fun c : ℝ ↦ 4 / (27 * c ^ 2)) L :=
    continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) (by positivity)
  rw [tendsto_order]; constructor
  · intro a ha
    have hε : 0 < 4 / (27 * L ^ 2) - a := sub_pos.mpr ha
    obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp hcont (4 / (27 * L ^ 2) - a) hε
    let c₂ : ℝ := L + δ / 2
    have hc₂_gt : L < c₂ := by dsimp [c₂]; linarith
    have hc₂_pos : 0 < c₂ := hL.trans hc₂_gt
    have ha_lt : a < 4 / (27 * c₂ ^ 2) := by
      have hdist : dist c₂ L < δ := by
        rw [Real.dist_eq, show c₂ - L = δ / 2 by dsimp [c₂]; ring, abs_of_pos (by linarith)]
        linarith
      have hmap := hδ_map hdist
      rw [Real.dist_eq, abs_lt] at hmap; linarith
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((tendsto_order.mp ht).1 (L / 2) (by linarith))
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 c₂ hc₂_gt)
    let lam₀ : ℝ := max 1 (max M₁ M₂)
    have hlam₀_ge1 : 1 ≤ lam₀ := le_max_left _ _
    have hge : ∀ lam : ℝ, lam₀ ≤ lam → (L / 2) * lam ^ (3 / 2 : ℝ) ≤ μ lam := fun lam hlam ↦ by
      have hpos : 0 < lam ^ (3 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hlam₀_ge1.trans hlam)) _
      exact (le_div_iff₀ hpos).mp
        (hM₁ lam (((le_max_left _ _).trans (le_max_right _ _)).trans hlam)).le
    have hle : ∀ lam : ℝ, lam₀ ≤ lam → μ lam ≤ c₂ * lam ^ (3 / 2 : ℝ) := fun lam hlam ↦ by
      have hpos : 0 < lam ^ (3 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hlam₀_ge1.trans hlam)) _
      exact (div_le_iff₀ hpos).mp
        (hM₂ lam (((le_max_right _ _).trans (le_max_right _ _)).trans hlam)).le
    filter_upwards [eventually_ge_atTop (max 1 ((3 * c₂ / 2) * √lam₀))] with o ho
    have ho_pos : 0 < o := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ho)
    have hbdd := (bddAbove_and_realConvexConjugate_le_cube hM hlow (by linarith : 0 < L / 2)
      (by linarith : 0 ≤ lam₀) hge ho_pos.le).1
    have hlow_conj := cube_le_realConvexConjugate hc₂_pos (by linarith : 0 ≤ lam₀) hle hbdd
      ((le_max_right _ _).trans ho)
    exact lt_of_lt_of_le ha_lt ((le_div_iff₀ (pow_pos ho_pos 3)).mpr hlow_conj)
  · intro b hb
    have hε : 0 < (b - 4 / (27 * L ^ 2)) / 2 := by linarith
    obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp hcont ((b - 4 / (27 * L ^ 2)) / 2) hε
    let c₁ : ℝ := L - min (L / 2) (δ / 2)
    have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith [min_le_left (L / 2) (δ / 2)]
    have hc₁_lt : c₁ < L := by
      dsimp [c₁]; linarith [lt_min (by linarith : 0 < L / 2) (by linarith : 0 < δ / 2)]
    have hb_gt : 4 / (27 * c₁ ^ 2) < b := by
      have hdist : dist c₁ L < δ := by
        rw [Real.dist_eq, show c₁ - L = -min (L / 2) (δ / 2) by dsimp [c₁]; ring, abs_neg,
          abs_of_pos (lt_min (by linarith) (by linarith))]
        linarith [min_le_right (L / 2) (δ / 2)]
      have hmap := hδ_map hdist
      rw [Real.dist_eq, abs_lt] at hmap; linarith
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((tendsto_order.mp ht).1 c₁ hc₁_lt)
    let lam₀ : ℝ := max 1 M₁
    have hlam₀_ge1 : 1 ≤ lam₀ := le_max_left _ _
    have hge : ∀ lam : ℝ, lam₀ ≤ lam → c₁ * lam ^ (3 / 2 : ℝ) ≤ μ lam := fun lam hlam ↦ by
      have hpos : 0 < lam ^ (3 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hlam₀_ge1.trans hlam)) _
      exact (le_div_iff₀ hpos).mp (hM₁ lam ((le_max_right _ _).trans hlam)).le
    let η : ℝ := b - 4 / (27 * c₁ ^ 2)
    have hη : 0 < η := sub_pos.mpr hb_gt
    filter_upwards [eventually_ge_atTop (max 1 ((lam₀ + M) / η + 1))] with o ho
    have ho1 : 1 ≤ o := (le_max_left _ _).trans ho
    have ho_pos : 0 < o := by linarith
    have hupp := (bddAbove_and_realConvexConjugate_le_cube hM hlow hc₁_pos
      (by linarith : 0 ≤ lam₀) hge ho_pos.le).2
    have hrem : lam₀ * o + M < η * o ^ 3 := by
      have h1 : lam₀ + M < η * o := by
        have := (div_lt_iff₀ hη).mp (by linarith [(le_max_right _ _).trans ho] : (lam₀ + M) / η < o)
        linarith
      have h2 : (lam₀ + M) * o < η * o ^ 2 := by
        have := mul_lt_mul_of_pos_right h1 ho_pos; linarith [show η * o * o = η * o ^ 2 by ring]
      have h3 : lam₀ * o + M ≤ (lam₀ + M) * o := by nlinarith
      have h4 : η * o ^ 2 ≤ η * o ^ 3 :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg o] : o ^ 2 ≤ o ^ 3) hη.le
      linarith
    rw [div_lt_iff₀ (pow_pos ho_pos 3)]
    dsimp [η] at hrem; linarith

/-- Transfer of two-sided cubic far-tail bounds for `realConvexConjugate` from $+\infty$ to
$-\infty$ via negation symmetry. -/
theorem realConvexConjugate_cubic_two_sided_atBot {μ₁ μ₂ : ℝ → ℝ}
    (hfg : ∀ lam : ℝ, μ₁ lam = μ₂ (-lam))
    (h₂ : ∃ d₁ d₂ o₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ 1 ≤ o₀ ∧ ∀ o : ℝ, o₀ ≤ o →
      d₁ * o ^ 3 ≤ realConvexConjugate μ₂ o ∧ realConvexConjugate μ₂ o ≤ d₂ * o ^ 3) :
    ∃ d₁ d₂ o₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ o₀ ≤ -1 ∧ ∀ o : ℝ, o ≤ o₀ →
      d₁ * |o| ^ 3 ≤ realConvexConjugate μ₁ o ∧ realConvexConjugate μ₁ o ≤ d₂ * |o| ^ 3 := by
  obtain ⟨d₁, d₂, o₀, hd₁, hd₂, h1, h⟩ := h₂
  refine ⟨d₁, d₂, -o₀, hd₁, hd₂, by linarith, fun o ho ↦ ?_⟩
  rw [realConvexConjugate_swap_neg hfg o, abs_of_nonpos (by linarith)]
  exact h (-o) (by linarith)

/-- Transfer of cubic far-tail limits for `realConvexConjugate` from $+\infty$ to $-\infty$ via
negation symmetry. -/
theorem realConvexConjugate_cubic_tendsto_atBot {μ₁ μ₂ : ℝ → ℝ} {L : ℝ}
    (hfg : ∀ lam : ℝ, μ₁ lam = μ₂ (-lam))
    (ht : Tendsto (fun o : ℝ ↦ realConvexConjugate μ₂ o / o ^ 3) atTop (𝓝 L)) :
    Tendsto (fun o : ℝ ↦ realConvexConjugate μ₁ o / |o| ^ 3) atBot (𝓝 L) := by
  refine (ht.comp tendsto_neg_atBot_atTop).congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with o ho
  dsimp only [Function.comp_apply]
  rw [realConvexConjugate_swap_neg hfg o, abs_of_nonpos ho]

/-- Global lower bound for `muAnnealedLocalHeight` uniform in $\lambda \in \mathbb{R}$. -/
theorem muAnnealedLocalHeight_ge_neg {rMinus rPlus : ℝ} (hm : 0 ≤ rMinus) (hp : 0 ≤ rPlus)
    (a ζ lam : ℝ) :
    -(rMinus * erfcHalfTail ζ + rPlus * erfcHalfTail (-ζ)) ≤
      muAnnealedLocalHeight a rMinus rPlus ζ lam := by
  rw [muAnnealedLocalHeight_def]
  have hM_nn : 0 ≤ rMinus * erfcHalfTail ζ + rPlus * erfcHalfTail (-ζ) :=
    add_nonneg (mul_nonneg hm (erfcHalfTail_pos ζ).le) (mul_nonneg hp (erfcHalfTail_pos (-ζ)).le)
  have hinf : -(rMinus * erfcHalfTail ζ + rPlus * erfcHalfTail (-ζ)) ≤
      sInf (Set.range fun B : ℝ ↦
        localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ζ B) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨B, rfl⟩; dsimp only
    rw [localHeightTrial_def, sub_self, zero_mul, zero_add, chiAnnealed_def]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (lam - a * B)] :
        (-1 : ℝ) ≤ Real.exp (lam - a * B) - 1) hm) (erfcHalfTail_pos ζ).le
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(lam - a * B))] :
        (-1 : ℝ) ≤ Real.exp (-(lam - a * B)) - 1) hp) (erfcHalfTail_pos (-ζ)).le
    linarith
  exact le_sSup_of_mem_of_nonpos ⟨ζ, rfl⟩ hinf (by linarith)

/-- Global lower bound for `muQuenchedLocalHeight` uniform in $\lambda \in \mathbb{R}$. -/
theorem muQuenchedLocalHeight_ge_neg {rMinus rPlus : ℝ} (hm : 0 ≤ rMinus) (hp : 0 ≤ rPlus)
    (a ζ lam : ℝ) :
    -((rMinus + rPlus) * (2 / √π + |ζ| * ((|ζ| + 1) ^ 2 / 4 + Real.log (2 * √π)))) ≤
      muQuenchedLocalHeight a rMinus rPlus ζ lam := by
  rw [muQuenchedLocalHeight_def]
  have hM_nn : 0 ≤ (rMinus + rPlus) *
      (2 / √π + |ζ| * ((|ζ| + 1) ^ 2 / 4 + Real.log (2 * √π))) :=
    mul_nonneg (add_nonneg hm hp) (add_nonneg (by positivity)
      (mul_nonneg (abs_nonneg ζ)
        (add_nonneg (by positivity) (Real.log_nonneg one_le_two_mul_sqrt_pi))))
  have hinf : -((rMinus + rPlus) * (2 / √π + |ζ| * ((|ζ| + 1) ^ 2 / 4 + Real.log (2 * √π)))) ≤
      sInf (Set.range fun B : ℝ ↦
        localHeightTrial (chiQuenched rMinus rPlus) a ζ lam ζ B) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨B, rfl⟩; dsimp only
    rw [localHeightTrial_def, sub_self, zero_mul, zero_add]
    linarith [chiQuenched_ge_universal hm hp ζ (lam - a * B)]
  exact le_sSup_of_mem_of_nonpos ⟨ζ, rfl⟩ hinf (by linarith)

/-- Global lower bound for `muQuenchedTracer` uniform in $\lambda \in \mathbb{R}$. -/
theorem muQuenchedTracer_ge_neg {rMinus rPlus : ℝ} (hm : 0 ≤ rMinus) (hp : 0 ≤ rPlus)
    (lam : ℝ) :
    -((rMinus + rPlus) * (2 / √π)) ≤ muQuenchedTracer rMinus rPlus lam := by
  rw [muQuenchedTracer_def]
  have hM_nn : 0 ≤ (rMinus + rPlus) * (2 / √π) := mul_nonneg (add_nonneg hm hp) (by positivity)
  have hinf : -((rMinus + rPlus) * (2 / √π)) ≤
      sInf (Set.range fun B : ℝ ↦ tracerTrial (chiQuenched rMinus rPlus) lam 0 B) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨B, rfl⟩; dsimp only
    rw [tracerTrial_def, zero_mul, zero_add]
    have h := chiQuenched_ge_universal hm hp 0 B
    rw [abs_zero, zero_mul, add_zero] at h; linarith
  exact le_sSup_of_mem_of_nonpos ⟨0, rfl⟩ hinf (by linarith)

/-- Exact cubic right-tail limit of the annealed local-height LDF (`letter.tex`, lines 117--118):
$\phi_{\mathcal{A}}^{\mathrm{lh}}(\kappa) / \kappa^3 \to a^2 / 4$ as $\kappa \to +\infty$. -/
theorem tendsto_localHeightAnnealedLDF_div_cube_atTop {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ : ℝ) :
    Tendsto (fun κ : ℝ ↦
        realConvexConjugate (muAnnealedLocalHeight a rMinus rPlus ζ) κ / κ ^ 3)
      atTop (𝓝 (a ^ 2 / 4)) := by
  have hM_nn : 0 ≤ rMinus * erfcHalfTail ζ + rPlus * erfcHalfTail (-ζ) :=
    add_nonneg (mul_nonneg hm.le (erfcHalfTail_pos ζ).le)
      (mul_nonneg hp.le (erfcHalfTail_pos (-ζ)).le)
  have hconst : 4 / (27 * (4 / (3 * √3 * a)) ^ 2) = a ^ 2 / 4 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp [ha.ne']; ring
  simpa only [hconst] using realConvexConjugate_cubic_tendsto_atTop hM_nn
    (muAnnealedLocalHeight_ge_neg hm.le hp.le a ζ) (by positivity)
    (tendsto_muAnnealedLocalHeight_div_rpow_atTop ha hm hp ζ)

/-- Exact cubic left-tail limit of the annealed local-height LDF (`letter.tex`, lines 117--118):
$\phi_{\mathcal{A}}^{\mathrm{lh}}(\kappa) / |\kappa|^3 \to a^2 / 4$ as $\kappa \to -\infty$. -/
theorem tendsto_localHeightAnnealedLDF_div_cube_atBot {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ : ℝ) :
    Tendsto (fun κ : ℝ ↦
        realConvexConjugate (muAnnealedLocalHeight a rMinus rPlus ζ) κ / |κ| ^ 3)
      atBot (𝓝 (a ^ 2 / 4)) :=
  realConvexConjugate_cubic_tendsto_atBot
    (fun lam ↦ (muAnnealedLocalHeight_swap_neg a rMinus rPlus ζ lam).symm)
    (tendsto_localHeightAnnealedLDF_div_cube_atTop ha hp hm (-ζ))

/-- Exact cubic right-tail limit of the annealed integrated-current LDF (`letter.tex`,
lines 117--118): $\phi_{\mathcal{A}}^{\mathrm{ic}}(j) / j^3 \to a^2 / 4$ as $j \to +\infty$. -/
theorem tendsto_currentAnnealedLDF_div_cube_atTop {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) :
    Tendsto (fun j : ℝ ↦ realConvexConjugate (muAnnealedCurrent a rMinus rPlus) j / j ^ 3)
      atTop (𝓝 (a ^ 2 / 4)) := by
  have hfn : muAnnealedCurrent a rMinus rPlus = muAnnealedLocalHeight a rMinus rPlus 0 :=
    funext fun lam ↦ muAnnealedCurrent_def a rMinus rPlus lam
  simpa only [hfn] using tendsto_localHeightAnnealedLDF_div_cube_atTop ha hm hp 0

/-- Exact cubic left-tail limit of the annealed integrated-current LDF (`letter.tex`,
lines 117--118): $\phi_{\mathcal{A}}^{\mathrm{ic}}(j) / |j|^3 \to a^2 / 4$ as $j \to -\infty$. -/
theorem tendsto_currentAnnealedLDF_div_cube_atBot {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) :
    Tendsto (fun j : ℝ ↦ realConvexConjugate (muAnnealedCurrent a rMinus rPlus) j / |j| ^ 3)
      atBot (𝓝 (a ^ 2 / 4)) := by
  have hfn : muAnnealedCurrent a rMinus rPlus = muAnnealedLocalHeight a rMinus rPlus 0 :=
    funext fun lam ↦ muAnnealedCurrent_def a rMinus rPlus lam
  simpa only [hfn] using tendsto_localHeightAnnealedLDF_div_cube_atBot ha hm hp 0

/-- Two-sided cubic right-tail bounds for the annealed integrated-current LDF (`letter.tex`,
lines 117--118). -/
theorem currentAnnealedLDF_two_sided_cube_atTop {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) :
    ∃ d₁ d₂ j₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ 1 ≤ j₀ ∧ ∀ j : ℝ, j₀ ≤ j →
      d₁ * j ^ 3 ≤ realConvexConjugate (muAnnealedCurrent a rMinus rPlus) j ∧
        realConvexConjugate (muAnnealedCurrent a rMinus rPlus) j ≤ d₂ * j ^ 3 := by
  obtain ⟨c₁, c₂, lam₀, hc₁, hc₂, hlam₀, hscale⟩ := muAnnealedCurrent_two_sided_rpow_atTop ha hm hp
  have hM_nn : 0 ≤ rMinus * erfcHalfTail 0 + rPlus * erfcHalfTail (-0) :=
    add_nonneg (mul_nonneg hm.le (erfcHalfTail_pos 0).le)
      (mul_nonneg hp.le (erfcHalfTail_pos (-0)).le)
  exact realConvexConjugate_cubic_two_sided_atTop hM_nn
    (fun lam ↦ by
      rw [muAnnealedCurrent_def]; exact muAnnealedLocalHeight_ge_neg hm.le hp.le a 0 lam)
    hc₁ hc₂ hlam₀ hscale

/-- Two-sided cubic left-tail bounds for the annealed integrated-current LDF (`letter.tex`,
lines 117--118). -/
theorem currentAnnealedLDF_two_sided_cube_atBot {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) :
    ∃ d₁ d₂ j₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ j₀ ≤ -1 ∧ ∀ j : ℝ, j ≤ j₀ →
      d₁ * |j| ^ 3 ≤ realConvexConjugate (muAnnealedCurrent a rMinus rPlus) j ∧
        realConvexConjugate (muAnnealedCurrent a rMinus rPlus) j ≤ d₂ * |j| ^ 3 :=
  realConvexConjugate_cubic_two_sided_atBot
    (fun lam ↦ by
      rw [muAnnealedCurrent_def, muAnnealedCurrent_def]
      simpa only [neg_zero] using (muAnnealedLocalHeight_swap_neg a rMinus rPlus 0 lam).symm)
    (currentAnnealedLDF_two_sided_cube_atTop ha hp hm)

/-- Two-sided cubic right-tail bounds for the quenched local-height LDF (`letter.tex`,
lines 117--118). -/
theorem localHeightQuenchedLDF_two_sided_cube_atTop {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ : ℝ) :
    ∃ d₁ d₂ κ₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ 1 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      d₁ * κ ^ 3 ≤ realConvexConjugate (muQuenchedLocalHeight a rMinus rPlus ζ) κ ∧
        realConvexConjugate (muQuenchedLocalHeight a rMinus rPlus ζ) κ ≤ d₂ * κ ^ 3 := by
  obtain ⟨c₁, c₂, lam₀, hc₁, hc₂, hlam₀, hscale⟩ :=
    muQuenchedLocalHeight_two_sided_rpow_atTop ha hm hp ζ
  have hM_nn : 0 ≤ (rMinus + rPlus) *
      (2 / √π + |ζ| * ((|ζ| + 1) ^ 2 / 4 + Real.log (2 * √π))) :=
    mul_nonneg (add_nonneg hm.le hp.le) (add_nonneg (by positivity)
      (mul_nonneg (abs_nonneg ζ)
        (add_nonneg (by positivity) (Real.log_nonneg one_le_two_mul_sqrt_pi))))
  exact realConvexConjugate_cubic_two_sided_atTop hM_nn
    (muQuenchedLocalHeight_ge_neg hm.le hp.le a ζ) hc₁ hc₂ hlam₀ hscale

/-- Two-sided cubic left-tail bounds for the quenched local-height LDF (`letter.tex`,
lines 117--118). -/
theorem localHeightQuenchedLDF_two_sided_cube_atBot {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ : ℝ) :
    ∃ d₁ d₂ κ₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ κ₀ ≤ -1 ∧ ∀ κ : ℝ, κ ≤ κ₀ →
      d₁ * |κ| ^ 3 ≤ realConvexConjugate (muQuenchedLocalHeight a rMinus rPlus ζ) κ ∧
        realConvexConjugate (muQuenchedLocalHeight a rMinus rPlus ζ) κ ≤ d₂ * |κ| ^ 3 :=
  realConvexConjugate_cubic_two_sided_atBot
    (fun lam ↦ (muQuenchedLocalHeight_swap_neg a rMinus rPlus ζ lam).symm)
    (localHeightQuenchedLDF_two_sided_cube_atTop ha hp hm (-ζ))

/-- Two-sided cubic right-tail bounds for the quenched integrated-current LDF (`letter.tex`,
lines 117--118). -/
theorem currentQuenchedLDF_two_sided_cube_atTop {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) :
    ∃ d₁ d₂ j₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ 1 ≤ j₀ ∧ ∀ j : ℝ, j₀ ≤ j →
      d₁ * j ^ 3 ≤ realConvexConjugate (muQuenchedCurrent a rMinus rPlus) j ∧
        realConvexConjugate (muQuenchedCurrent a rMinus rPlus) j ≤ d₂ * j ^ 3 := by
  have hfn : muQuenchedCurrent a rMinus rPlus = muQuenchedLocalHeight a rMinus rPlus 0 :=
    funext fun lam ↦ muQuenchedCurrent_def a rMinus rPlus lam
  simpa only [hfn] using localHeightQuenchedLDF_two_sided_cube_atTop ha hm hp 0

/-- Two-sided cubic left-tail bounds for the quenched integrated-current LDF (`letter.tex`,
lines 117--118). -/
theorem currentQuenchedLDF_two_sided_cube_atBot {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) :
    ∃ d₁ d₂ j₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ j₀ ≤ -1 ∧ ∀ j : ℝ, j ≤ j₀ →
      d₁ * |j| ^ 3 ≤ realConvexConjugate (muQuenchedCurrent a rMinus rPlus) j ∧
        realConvexConjugate (muQuenchedCurrent a rMinus rPlus) j ≤ d₂ * |j| ^ 3 := by
  have hfn : muQuenchedCurrent a rMinus rPlus = muQuenchedLocalHeight a rMinus rPlus 0 :=
    funext fun lam ↦ muQuenchedCurrent_def a rMinus rPlus lam
  simpa only [hfn] using localHeightQuenchedLDF_two_sided_cube_atBot ha hm hp 0

/-- Two-sided cubic right-tail bounds for the quenched tracer LDF (`letter.tex`,
lines 117--118). -/
theorem tracerQuenchedLDF_two_sided_cube_atTop {rMinus rPlus : ℝ} (hm : 0 < rMinus)
    (hp : 0 < rPlus) :
    ∃ d₁ d₂ ξ₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ 1 ≤ ξ₀ ∧ ∀ ξ : ℝ, ξ₀ ≤ ξ →
      d₁ * ξ ^ 3 ≤ realConvexConjugate (muQuenchedTracer rMinus rPlus) ξ ∧
        realConvexConjugate (muQuenchedTracer rMinus rPlus) ξ ≤ d₂ * ξ ^ 3 := by
  obtain ⟨c₁, c₂, lam₀, hc₁, hc₂, hlam₀, hscale⟩ := muQuenchedTracer_two_sided_rpow_atTop hm hp
  exact realConvexConjugate_cubic_two_sided_atTop
    (mul_nonneg (add_nonneg hm.le hp.le) (by positivity))
    (muQuenchedTracer_ge_neg hm.le hp.le) hc₁ hc₂ hlam₀ hscale

/-- Two-sided cubic left-tail bounds for the quenched tracer LDF (`letter.tex`,
lines 117--118). -/
theorem tracerQuenchedLDF_two_sided_cube_atBot {rMinus rPlus : ℝ} (hm : 0 < rMinus)
    (hp : 0 < rPlus) :
    ∃ d₁ d₂ ξ₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ξ₀ ≤ -1 ∧ ∀ ξ : ℝ, ξ ≤ ξ₀ →
      d₁ * |ξ| ^ 3 ≤ realConvexConjugate (muQuenchedTracer rMinus rPlus) ξ ∧
        realConvexConjugate (muQuenchedTracer rMinus rPlus) ξ ≤ d₂ * |ξ| ^ 3 :=
  realConvexConjugate_cubic_two_sided_atBot
    (fun lam ↦ (muQuenchedTracer_swap_neg rMinus rPlus lam).symm)
    (tracerQuenchedLDF_two_sided_cube_atTop hp hm)

/-- Non-degenerate domain witness verifying concrete physical parameters for the uniform quenched
saddle points and zero-field evaluations (`letter.tex`, lines 116--117, 242). -/
theorem quenchedAsymptotics_domain_witness :
    (∃ ξ B : ℝ,
        IsCriticalPoint2 (localHeightTrial (chiQuenched (1 / 3) (1 / 3)) 1 0 2) ξ B ∧
          B = 1 / 2 ∧
          localHeightTrial (chiQuenched (1 / 3) (1 / 3)) 1 0 2 ξ B =
            muQuenchedCurrent 1 (1 / 3) (1 / 3) 2) ∧
      muQuenchedCurrent 1 (1 / 3) (1 / 3) 0 = 0 ∧
      muQuenchedTracer (1 / 3) (1 / 3) 0 = 0 := by
  obtain ⟨⟨ξ, B⟩, ⟨hcp, hB, hval⟩, _⟩ :=
    existsUnique_isCriticalPoint2_localHeightTrial_quenched_uniform
      (a := 1) (r := 1 / 3) (by norm_num) (by norm_num) 0 2
  refine ⟨⟨ξ, B, hcp, by norm_num at hB; exact hB, ?_⟩, ?_, ?_⟩
  · rw [hval, muQuenchedCurrent_uniform (by norm_num) (by norm_num)]; ring
  · rw [muQuenchedCurrent_uniform (by norm_num) (by norm_num), zero_div, chiQuenched_zero_B]
  · rw [muQuenchedTracer_uniform (by norm_num), zero_div, chiQuenched_zero_B]

end Papers.arxiv_2607_14073
