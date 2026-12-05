module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20961.FourierCLT
public import Papers.arxiv_2609_20961.MeanRange

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Curvature Limit and Mean-Interval Log-Concavity on Finite Forests

Formalization of the standardized lattice Fourier inversion identity and the discrete curvature
limit on finite forests over `fugacityInterval`, together with strict log-concavity across all
integer indices in the mean range $[\mu_F(1/4), \mu_F(12)]$:

1. `lattice_fourier_inversion_second_diff`: expresses $\sigma^3 (2 p_k - p_{k - 1} - p_{k + 1})$
   at $\mu = k \in \mathbb{Z}$ as the standardized Fourier integral over
   $[-\pi \sigma, \pi \sigma]$.
2. `exists_curvature_limit`: uniform convergence of $\sigma^3 (2 p_k - p_{k - 1} - p_{k + 1})$ to
   $(2 \pi)^{-1/2}$ as $n \to \infty$, uniformly over all forests and all $\lambda \in [1/4, 12]$
   with $\mu_F(\lambda) = k \in \mathbb{Z}$.
3. `exists_mean_interval_logConcave`: strict log-concavity
   $i_k(F)^2 > i_{k - 1}(F) i_{k + 1}(F)$ for all large forests and all integers $k$ between
   $\mu_F(1/4)$ and $\mu_F(12)$.

## Main declarations

- `Papers.arxiv_2609_20961.lattice_fourier_inversion_second_diff`
- `Papers.arxiv_2609_20961.exists_curvature_limit`
- `Papers.arxiv_2609_20961.exists_mean_interval_logConcave`

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 6.2
  (Proposition , Equations  and
  ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Standardized Lattice Fourier Inversion -/

/-- Standardized lattice Fourier inversion identity for the discrete second difference
$\sigma^3 (2 p_k - p_{k - 1} - p_{k + 1})$ when the mean equals an integer $k$. -/
theorem lattice_fourier_inversion_second_diff {V : Type*} [Fintype V] [Nonempty V]
    (F : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) (k : ℤ) (hk : hardCoreMean F lam = (k : ℝ)) :
    ((Real.sqrt (hardCoreVar F lam) ^ 3 *
        (2 * (hardCoreSizeLaw F lam).real {(k : ℝ)} -
          (hardCoreSizeLaw F lam).real {((k - 1 : ℤ) : ℝ)} -
          (hardCoreSizeLaw F lam).real {((k + 1 : ℤ) : ℝ)}) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-Real.pi * Real.sqrt (hardCoreVar F lam))..
            (Real.pi * Real.sqrt (hardCoreVar F lam)),
          ((2 * Real.sqrt (hardCoreVar F lam) ^ 2 *
            (1 - Real.cos (t / Real.sqrt (hardCoreVar F lam))) : ℝ) : ℂ) *
            charFun (standardizedSizeLaw F lam) t := by
  let σ : ℝ := Real.sqrt (hardCoreVar F lam)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (hardCoreVar_pos F hlam)
  have hinv := lattice_fourier_inversion_unscaled F hlam.le k hσ
  have hmul := congrArg (fun z : ℂ ↦ ((σ ^ 3 : ℝ) : ℂ) * z) hinv
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hscalar :
      ((σ ^ 3 : ℝ) : ℂ) * ((2 * Real.pi * σ : ℝ) : ℂ)⁻¹ =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((σ ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp [hσ_ne, hpi_ne]
  have hint_eq :
      ((σ ^ 2 : ℝ) : ℂ) *
          ∫ t in (-Real.pi * σ)..(Real.pi * σ),
            ((2 * (1 - Real.cos (t / σ)) : ℝ) : ℂ) *
              Complex.exp (-(((k : ℂ) * (t : ℂ) / (σ : ℂ)) * Complex.I)) *
              charFun (hardCoreSizeLaw F lam) (t / σ) =
        ∫ t in (-Real.pi * σ)..(Real.pi * σ),
          ((2 * σ ^ 2 * (1 - Real.cos (t / σ)) : ℝ) : ℂ) *
            charFun (standardizedSizeLaw F lam) t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [charFun_standardizedSizeLaw_eq F hlam t, hk]
    dsimp [σ]
    push_cast
    ring_nf
  calc
    ((σ ^ 3 *
        (2 * (hardCoreSizeLaw F lam).real {(k : ℝ)} -
          (hardCoreSizeLaw F lam).real {((k - 1 : ℤ) : ℝ)} -
          (hardCoreSizeLaw F lam).real {((k + 1 : ℤ) : ℝ)}) : ℝ) : ℂ)
      = ((σ ^ 3 : ℝ) : ℂ) *
          ((2 * (hardCoreSizeLaw F lam).real {(k : ℝ)} -
            (hardCoreSizeLaw F lam).real {((k - 1 : ℤ) : ℝ)} -
            (hardCoreSizeLaw F lam).real {((k + 1 : ℤ) : ℝ)} : ℝ) : ℂ) := by
          push_cast; rfl
    _ = ((σ ^ 3 : ℝ) : ℂ) *
          (((2 * Real.pi * σ : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.pi * σ)..(Real.pi * σ),
              ((2 * (1 - Real.cos (t / σ)) : ℝ) : ℂ) *
                Complex.exp (-(((k : ℂ) * (t : ℂ) / (σ : ℂ)) * Complex.I)) *
                charFun (hardCoreSizeLaw F lam) (t / σ)) := hmul
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (((σ ^ 2 : ℝ) : ℂ) *
            ∫ t in (-Real.pi * σ)..(Real.pi * σ),
              ((2 * (1 - Real.cos (t / σ)) : ℝ) : ℂ) *
                Complex.exp (-(((k : ℂ) * (t : ℂ) / (σ : ℂ)) * Complex.I)) *
                charFun (hardCoreSizeLaw F lam) (t / σ)) := by
          rw [← mul_assoc, hscalar, mul_assoc]
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-Real.pi * σ)..(Real.pi * σ),
            ((2 * σ ^ 2 * (1 - Real.cos (t / σ)) : ℝ) : ℂ) *
              charFun (standardizedSizeLaw F lam) t := by
          rw [hint_eq]

/-! ### 2. Gaussian Truncation and Tail Bounds -/

section AnalyticBounds

private lemma continuous_charFun_standardizedSizeLaw {V : Type*} [Fintype V] [Nonempty V]
    (F : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun t : ℝ ↦ charFun (standardizedSizeLaw F lam) t) := by
  have hfn :
      (fun t : ℝ ↦ charFun (standardizedSizeLaw F lam) t) =
        fun t : ℝ ↦
          Complex.exp (-(((t : ℂ) * (hardCoreMean F lam : ℂ) /
            (Real.sqrt (hardCoreVar F lam) : ℂ)) * Complex.I)) *
          ∑ J ∈ F.indepFinsets,
            ((lam ^ J.card / partitionFun F lam : ℝ) : ℂ) *
              Complex.exp ((J.card : ℝ) * (t / Real.sqrt (hardCoreVar F lam)) * Complex.I) := by
    ext t
    rw [charFun_standardizedSizeLaw_eq F hlam t, charFun_hardCoreSizeLaw F hlam.le]
    push_cast
    rfl
  rw [hfn]
  fun_prop

private lemma integrable_sq_mul_exp_neg_half_sq :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 2 / 2))) := by
  have hcont : Continuous (fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 2 / 2))) := by fun_prop
  have hdom : Integrable (fun t : ℝ ↦ 4 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul 4
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  have hnonneg : 0 ≤ t ^ 2 * Real.exp (-(t ^ 2 / 2)) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hexp_le : t ^ 2 ≤ 4 * Real.exp (t ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (t ^ 2 / 4)]
  calc
    t ^ 2 * Real.exp (-(t ^ 2 / 2)) ≤ (4 * Real.exp (t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
    _ = 4 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private lemma tendsto_integral_sq_mul_exp_neg_half_sq :
    Filter.Tendsto
      (fun T : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ t in (-T)..T, t ^ 2 * Real.exp (-(t ^ 2 / 2)))
      Filter.atTop (nhds ((Real.sqrt (2 * Real.pi))⁻¹)) := by
  have hbase := MeasureTheory.intervalIntegral_tendsto_integral
    integrable_sq_mul_exp_neg_half_sq Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hmul := hbase.const_mul (2 * Real.pi)⁻¹
  have hlim : (2 * Real.pi)⁻¹ * ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2 / 2)) =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [integral_sq_mul_exp_neg_half_sq]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    calc
      (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi) =
          (Real.sqrt (2 * Real.pi) ^ 2)⁻¹ * Real.sqrt (2 * Real.pi) := by rw [hsq]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := by field_simp [hsqrt_pos.ne']
  rwa [hlim] at hmul

private lemma sq_mul_exp_neg_le_inv_sq {c' : ℝ} (hc' : 0 < c') {t : ℝ} (ht : t ≠ 0) :
    t ^ 2 * Real.exp (-c' * t ^ 2) ≤ (4 / c' ^ 2) * (t ^ 2)⁻¹ := by
  let x : ℝ := c' * t ^ 2 / 2
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx_exp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hx_sq : x ^ 2 ≤ Real.exp (c' * t ^ 2) := by
    have h1 : x ^ 2 ≤ (1 + x) ^ 2 :=
      pow_le_pow_left₀ hx0 (by linarith) 2
    have h2 : (1 + x) ^ 2 ≤ (Real.exp x) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hx_exp 2
    have h3 : (Real.exp x) ^ 2 = Real.exp (c' * t ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      dsimp [x]
      ring
    exact h1.trans (h2.trans_eq h3)
  have hmul : x ^ 2 * Real.exp (-c' * t ^ 2) ≤ 1 := by
    calc
      x ^ 2 * Real.exp (-c' * t ^ 2) ≤ Real.exp (c' * t ^ 2) * Real.exp (-c' * t ^ 2) :=
        mul_le_mul_of_nonneg_right hx_sq (Real.exp_pos _).le
      _ = 1 := by
        rw [← Real.exp_add, show c' * t ^ 2 + -c' * t ^ 2 = c' * t ^ 2 + -(c' * t ^ 2) by ring,
          add_neg_cancel, Real.exp_zero]
  have hcoef : 0 < (4 / c' ^ 2) * (t ^ 2)⁻¹ := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmul hcoef.le
  have hlhs : (4 / c' ^ 2) * (t ^ 2)⁻¹ * (x ^ 2 * Real.exp (-c' * t ^ 2)) =
      t ^ 2 * Real.exp (-c' * t ^ 2) := by
    dsimp [x]
    field_simp [hc'.ne', ht]
    norm_num
  rwa [hlhs, mul_one] at hscaled

private lemma integral_tail_sq_mul_exp_neg_le {c' T B : ℝ} (hc' : 0 < c') (hT : 0 < T)
    (hTB : T ≤ B) :
    ∫ t in T..B, t ^ 2 * Real.exp (-c' * t ^ 2) ≤ 4 / (c' ^ 2 * T) := by
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-c' * t ^ 2)) volume T B :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-c' * t ^ 2)).intervalIntegrable T B
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ (4 / c' ^ 2) * (t ^ 2)⁻¹) (Set.Icc T B) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
    exact pow_ne_zero 2 (by linarith [ht.1])
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (4 / c' ^ 2) * (t ^ 2)⁻¹) volume T B :=
    hcont_rhs.intervalIntegrable_of_Icc hTB
  have hmono :
      ∫ t in T..B, t ^ 2 * Real.exp (-c' * t ^ 2) ≤
        ∫ t in T..B, (4 / c' ^ 2) * (t ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on hTB hint_lhs hint_rhs fun t ht ↦ ?_
    exact sq_mul_exp_neg_le_inv_sq hc' (by linarith [ht.1])
  have hderiv : ∀ t ∈ Set.uIcc T B,
      HasDerivAt (fun s : ℝ ↦ -(4 / c' ^ 2) * s⁻¹) ((4 / c' ^ 2) * (t ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hTB] at ht
    have ht_ne : t ≠ 0 := by linarith [ht.1]
    have hd := (hasDerivAt_inv ht_ne).const_mul (-(4 / c' ^ 2))
    convert hd using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs
  have hB : 0 < B := lt_of_lt_of_le hT hTB
  calc
    ∫ t in T..B, t ^ 2 * Real.exp (-c' * t ^ 2) ≤
        ∫ t in T..B, (4 / c' ^ 2) * (t ^ 2)⁻¹ := hmono
    _ = -(4 / c' ^ 2) * B⁻¹ - (-(4 / c' ^ 2) * T⁻¹) := hftc
    _ ≤ (4 / c' ^ 2) * T⁻¹ := by
        have hposB : 0 ≤ (4 / c' ^ 2) * B⁻¹ := by positivity
        linarith
    _ = 4 / (c' ^ 2 * T) := by ring

private lemma integral_neg_tail_sq_mul_exp_neg_le {c' T B : ℝ} (hc' : 0 < c') (hT : 0 < T)
    (hTB : T ≤ B) :
    ∫ t in (-B)..(-T), t ^ 2 * Real.exp (-c' * t ^ 2) ≤ 4 / (c' ^ 2 * T) := by
  have heq :
      ∫ t in (-B)..(-T), t ^ 2 * Real.exp (-c' * t ^ 2) =
        ∫ t in T..B, t ^ 2 * Real.exp (-c' * t ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ t ^ 2 * Real.exp (-c' * t ^ 2)) (a := T) (b := B)
    simpa [neg_sq] using hcomp.symm
  rw [heq]
  exact integral_tail_sq_mul_exp_neg_le hc' hT hTB

end AnalyticBounds

/-! ### 3. Curvature Limit and Mean-Interval Log-Concavity -/

/-- Uniform discrete curvature limit (`eq:curvature-limit`): as $n \to \infty$,
$\sigma^3 (2 p_k - p_{k - 1} - p_{k + 1}) \to (2 \pi)^{-1/2}$ uniformly over all finite forests on
$n$ vertices and all $\lambda \in [1/4, 12]$ whose mean $\mu_F(\lambda) = k$ is an integer. -/
theorem exists_curvature_limit :
    ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {V : Type*} [Fintype V], N₀ ≤ Fintype.card V →
      ∀ (F : SimpleGraph V), F.IsAcyclic → ∀ lam ∈ fugacityInterval, ∀ k : ℤ,
        hardCoreMean F lam = (k : ℝ) →
        |Real.sqrt (hardCoreVar F lam) ^ 3 *
            (2 * (hardCoreSizeLaw F lam).real {(k : ℝ)} -
              (hardCoreSizeLaw F lam).real {((k - 1 : ℤ) : ℝ)} -
              (hardCoreSizeLaw F lam).real {((k + 1 : ℤ) : ℝ)}) -
          (Real.sqrt (2 * Real.pi))⁻¹| < ε := by
  intro ε hε
  obtain ⟨c', hc', hgauss_bd⟩ := exists_standardized_charFun_gaussian_bound
  obtain ⟨c, C, hc, _, hlinvar⟩ := exists_linear_variance_bounds
  let T₀ : ℝ := max 1 (17 / (Real.pi * c' ^ 2 * ε))
  have htend_ev : ∀ᶠ T in Filter.atTop,
      |((2 * Real.pi)⁻¹ * ∫ t in (-T)..T, t ^ 2 * Real.exp (-(t ^ 2 / 2))) -
        (Real.sqrt (2 * Real.pi))⁻¹| < ε / 4 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using
      tendsto_integral_sq_mul_exp_neg_half_sq.eventually
        (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4))
  obtain ⟨T, hT_lim, hT_ge⟩ := (htend_ev.and (Filter.eventually_ge_atTop T₀)).exists
  have hT_one : 1 ≤ T := (le_max_left 1 _).trans hT_ge
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_one
  have hT_tail_arg : 17 / (Real.pi * c' ^ 2 * ε) ≤ T := (le_max_right 1 _).trans hT_ge
  have htail_eps : (2 * Real.pi)⁻¹ * (2 * (4 / (c' ^ 2 * T))) < ε / 4 := by
    have hden_pos : 0 < Real.pi * c' ^ 2 * ε := by positivity
    have hmul : 17 ≤ Real.pi * c' ^ 2 * ε * T := by
      rwa [div_le_iff₀' hden_pos] at hT_tail_arg
    have hprod_pos : 0 < Real.pi * c' ^ 2 * T := by positivity
    have hcalc : (2 * Real.pi)⁻¹ * (2 * (4 / (c' ^ 2 * T))) = 4 / (Real.pi * c' ^ 2 * T) := by
      field_simp [Real.pi_ne_zero, hc'.ne', hT_pos.ne']
    rw [hcalc, div_lt_div_iff₀ hprod_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  let η : ℝ := ε * Real.pi / (4 * T ^ 3)
  have hη : 0 < η := by positivity
  have hη_eps : (2 * Real.pi)⁻¹ * (2 * T) * (T ^ 2 * η) = ε / 4 := by
    dsimp [η]
    field_simp [Real.pi_ne_zero, hT_pos.ne']
  obtain ⟨N₁, hN₁, hclt⟩ := exists_uniform_compact_charFun_convergence T hT_pos η hη
  obtain ⟨M, hM⟩ := exists_nat_gt (max ((T / Real.pi) ^ 2 / c) (T ^ 5 / (3 * Real.pi * c * ε)))
  refine ⟨max N₁ M, le_trans hN₁ (le_max_left N₁ M), fun {V} _ hN F hF lam hlam k hk ↦ ?_⟩
  have hN₁_le : N₁ ≤ Fintype.card V := le_trans (le_max_left N₁ M) hN
  have hM_le : (M : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast le_trans (le_max_right N₁ M) hN
  have hcard_pos : 0 < Fintype.card V := lt_of_lt_of_le (by omega) hN₁_le
  have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  have hlam_pos : 0 < lam := pos_of_mem_fugacityInterval hlam
  let σ : ℝ := Real.sqrt (hardCoreVar F lam)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (hardCoreVar_pos F hlam_pos)
  have hσ_sq : σ ^ 2 = hardCoreVar F lam := Real.sq_sqrt (hardCoreVar_nonneg F hlam_pos.le)
  have hvar_lb : c * (Fintype.card V : ℝ) ≤ σ ^ 2 := by
    rw [hσ_sq]
    exact (hlinvar F hF lam hlam).1
  have hT_le_piσ : T ≤ Real.pi * σ := by
    have hM_gt₁ : (T / Real.pi) ^ 2 / c < (Fintype.card V : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hM) hM_le
    have hsq_le : (T / Real.pi) ^ 2 ≤ σ ^ 2 := by
      have hmul : (T / Real.pi) ^ 2 < c * (Fintype.card V : ℝ) := by
        rwa [div_lt_iff₀' hc] at hM_gt₁
      linarith
    have hdiv_le : T / Real.pi ≤ σ := by
      rw [← Real.sqrt_sq (div_pos hT_pos Real.pi_pos).le, ← Real.sqrt_sq hσ_pos.le]
      exact Real.sqrt_le_sqrt hsq_le
    rw [div_le_iff₀ Real.pi_pos] at hdiv_le
    linarith
  have hmid_σ_eps : (2 * Real.pi)⁻¹ * (2 * T) * (T ^ 4 / (12 * σ ^ 2)) < ε / 4 := by
    have hM_gt₂ : T ^ 5 / (3 * Real.pi * c * ε) < (Fintype.card V : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hM) hM_le
    have hden_pos : 0 < 3 * Real.pi * c * ε := by positivity
    have hmul : T ^ 5 < 3 * Real.pi * c * ε * (Fintype.card V : ℝ) := by
      rw [div_lt_iff₀ hden_pos] at hM_gt₂
      linarith
    have hmul_σ : T ^ 5 < 3 * Real.pi * ε * σ ^ 2 := by
      have hsc : 3 * Real.pi * ε * (c * (Fintype.card V : ℝ)) ≤ 3 * Real.pi * ε * σ ^ 2 :=
        mul_le_mul_of_nonneg_left hvar_lb (by positivity)
      linarith
    have hcalc : (2 * Real.pi)⁻¹ * (2 * T) * (T ^ 4 / (12 * σ ^ 2)) =
        T ^ 5 / (12 * Real.pi * σ ^ 2) := by
      field_simp [Real.pi_ne_zero, hσ_pos.ne']
    rw [hcalc, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith
  let g_lat : ℝ → ℂ := fun t ↦
    ((2 * σ ^ 2 * (1 - Real.cos (t / σ)) : ℝ) : ℂ) * charFun (standardizedSizeLaw F lam) t
  let g_lim : ℝ → ℝ := fun t ↦ t ^ 2 * Real.exp (-(t ^ 2 / 2))
  let lhs : ℝ := σ ^ 3 * (2 * (hardCoreSizeLaw F lam).real {(k : ℝ)} -
    (hardCoreSizeLaw F lam).real {((k - 1 : ℤ) : ℝ)} -
    (hardCoreSizeLaw F lam).real {((k + 1 : ℤ) : ℝ)})
  have hinv := lattice_fourier_inversion_second_diff F hlam_pos k hk
  have hc_cf : Continuous (fun t : ℝ ↦ charFun (standardizedSizeLaw F lam) t) :=
    continuous_charFun_standardizedSizeLaw F hlam_pos
  have hc_glat : Continuous g_lat := by
    dsimp [g_lat]
    fun_prop
  have hB : T ≤ Real.pi * σ := hT_le_piσ
  have hsplit_int :
      ∫ t in (-Real.pi * σ)..(Real.pi * σ), g_lat t =
        (∫ t in (-Real.pi * σ)..(-T), g_lat t) +
          ((∫ t in (-T)..T, g_lat t) + ∫ t in T..(Real.pi * σ), g_lat t) := by
    have hi₁ : IntervalIntegrable g_lat volume (-Real.pi * σ) (-T) :=
      hc_glat.intervalIntegrable _ _
    have hi₂ : IntervalIntegrable g_lat volume (-T) T := hc_glat.intervalIntegrable _ _
    have hi₃ : IntervalIntegrable g_lat volume T (Real.pi * σ) :=
      hc_glat.intervalIntegrable _ _
    have h12 := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hi₁.trans hi₂) hi₃
    rw [← h12, add_assoc] at h123
    exact h123.symm
  have htail_pos :
      ‖∫ t in T..(Real.pi * σ), g_lat t‖ ≤ 4 / (c' ^ 2 * T) := by
    have hint_norm :
        ‖∫ t in T..(Real.pi * σ), g_lat t‖ ≤ ∫ t in T..(Real.pi * σ), ‖g_lat t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hB
    have hmono :
        ∫ t in T..(Real.pi * σ), ‖g_lat t‖ ≤
          ∫ t in T..(Real.pi * σ), t ^ 2 * Real.exp (-c' * t ^ 2) := by
      refine intervalIntegral.integral_mono_on hB (hc_glat.norm.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-c' * t ^ 2)).intervalIntegrable
          _ _)
        fun t ht ↦ ?_
      have ht_abs : |t| ≤ Real.pi * σ := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hkern := two_mul_sq_one_sub_cos_bounds hσ_pos t
      have hcf := hgauss_bd F hF lam hlam t ht_abs
      dsimp [g_lat]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hkern.1]
      exact mul_le_mul hkern.2.1 hcf (norm_nonneg _) (sq_nonneg t)
    exact hint_norm.trans (hmono.trans (integral_tail_sq_mul_exp_neg_le hc' hT_pos hB))
  have htail_neg :
      ‖∫ t in (-Real.pi * σ)..(-T), g_lat t‖ ≤ 4 / (c' ^ 2 * T) := by
    have hle_neg : -Real.pi * σ ≤ -T := by linarith
    have hint_norm :
        ‖∫ t in (-Real.pi * σ)..(-T), g_lat t‖ ≤
          ∫ t in (-Real.pi * σ)..(-T), ‖g_lat t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hle_neg
    have hmono :
        ∫ t in (-Real.pi * σ)..(-T), ‖g_lat t‖ ≤
          ∫ t in (-Real.pi * σ)..(-T), t ^ 2 * Real.exp (-c' * t ^ 2) := by
      refine intervalIntegral.integral_mono_on hle_neg (hc_glat.norm.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-c' * t ^ 2)).intervalIntegrable
          _ _)
        fun t ht ↦ ?_
      have ht_abs : |t| ≤ Real.pi * σ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hkern := two_mul_sq_one_sub_cos_bounds hσ_pos t
      have hcf := hgauss_bd F hF lam hlam t ht_abs
      dsimp [g_lat]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hkern.1]
      exact mul_le_mul hkern.2.1 hcf (norm_nonneg _) (sq_nonneg t)
    have htail := integral_neg_tail_sq_mul_exp_neg_le hc' hT_pos hB
    rw [show -(Real.pi * σ) = -Real.pi * σ by ring] at htail
    exact hint_norm.trans (hmono.trans htail)
  have hmid_bound :
      ‖(∫ t in (-T)..T, g_lat t) - ((∫ t in (-T)..T, g_lim t : ℝ) : ℂ)‖ ≤
        (2 * T) * (T ^ 4 / (12 * σ ^ 2) + T ^ 2 * η) := by
    have hsub :
        (∫ t in (-T)..T, g_lat t) - ((∫ t in (-T)..T, g_lim t : ℝ) : ℂ) =
          ∫ t in (-T)..T, (g_lat t - (g_lim t : ℂ)) := by
      rw [← intervalIntegral.integral_ofReal]
      exact (intervalIntegral.integral_sub (hc_glat.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ ↦ (g_lim t : ℂ)).intervalIntegrable _ _)).symm
    rw [hsub]
    have hle_T : -T ≤ T := by linarith
    have hint_norm :
        ‖∫ t in (-T)..T, (g_lat t - (g_lim t : ℂ))‖ ≤
          ∫ t in (-T)..T, ‖g_lat t - (g_lim t : ℂ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hle_T
    have hc_diff : Continuous fun t : ℝ ↦ ‖g_lat t - (g_lim t : ℂ)‖ := by
      refine Continuous.norm ?_
      exact hc_glat.sub (by fun_prop : Continuous fun t : ℝ ↦ (g_lim t : ℂ))
    have hmono :
        ∫ t in (-T)..T, ‖g_lat t - (g_lim t : ℂ)‖ ≤
          ∫ _ in (-T)..T, (T ^ 4 / (12 * σ ^ 2) + T ^ 2 * η) := by
      refine intervalIntegral.integral_mono_on hle_T (hc_diff.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht ↦ ?_
      let kσ : ℝ := 2 * σ ^ 2 * (1 - Real.cos (t / σ))
      let χ : ℂ := charFun (standardizedSizeLaw F lam) t
      let g₀ : ℂ := Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))
      have hdecomp : g_lat t - (g_lim t : ℂ) =
          ((kσ - t ^ 2 : ℝ) : ℂ) * χ + ((t ^ 2 : ℝ) : ℂ) * (χ - g₀) := by
        dsimp [g_lat, g_lim, kσ, χ, g₀]
        rw [Complex.ofReal_mul (t ^ 2) (Real.exp _), Complex.ofReal_exp, Complex.ofReal_neg,
          Complex.ofReal_sub]
        ring
      have hkern := (two_mul_sq_one_sub_cos_bounds hσ_pos t).2.2
      have ht_abs : |t| ≤ T := abs_le.mpr ht
      have ht2 : t ^ 2 ≤ T ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
      have ht4 : t ^ 4 ≤ T ^ 4 := by
        nlinarith [sq_nonneg t, sq_nonneg T]
      have hχ1 : ‖χ‖ ≤ 1 := MeasureTheory.norm_charFun_le_one t
      have hclt_t := hclt hN₁_le F hF lam hlam t ht
      have hterm1 : ‖((kσ - t ^ 2 : ℝ) : ℂ) * χ‖ ≤ T ^ 4 / (12 * σ ^ 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc
          |kσ - t ^ 2| * ‖χ‖ ≤ (t ^ 4 / (12 * σ ^ 2)) * 1 :=
            mul_le_mul hkern hχ1 (norm_nonneg _) (by positivity)
          _ ≤ T ^ 4 / (12 * σ ^ 2) := by
            rw [mul_one]
            exact div_le_div_of_nonneg_right ht4 (by positivity)
      have hterm2 : ‖((t ^ 2 : ℝ) : ℂ) * (χ - g₀)‖ ≤ T ^ 2 * η := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
        exact mul_le_mul ht2 hclt_t.le (norm_nonneg _) (sq_nonneg T)
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hconst :
        ∫ _ in (-T)..T, (T ^ 4 / (12 * σ ^ 2) + T ^ 2 * η) =
          (2 * T) * (T ^ 4 / (12 * σ ^ 2) + T ^ 2 * η) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    exact hint_norm.trans (hmono.trans_eq hconst)
  have htrunc_norm :
      ‖((lhs : ℝ) : ℂ) -
          (((2 * Real.pi)⁻¹ * ∫ t in (-T)..T, g_lim t : ℝ) : ℂ)‖ <
        3 * (ε / 4) := by
    have hdiff_eq :
        ((lhs : ℝ) : ℂ) -
            (((2 * Real.pi)⁻¹ * ∫ t in (-T)..T, g_lim t : ℝ) : ℂ) =
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-Real.pi * σ)..(-T), g_lat t) +
              ((∫ t in (-T)..T, g_lat t) - ((∫ t in (-T)..T, g_lim t : ℝ) : ℂ)) +
              (∫ t in T..(Real.pi * σ), g_lat t)) := by
      dsimp [lhs]
      rw [hinv, hsplit_int]
      push_cast
      ring
    rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have htri :
        ‖(∫ t in (-Real.pi * σ)..(-T), g_lat t) +
            ((∫ t in (-T)..T, g_lat t) - ((∫ t in (-T)..T, g_lim t : ℝ) : ℂ)) +
            (∫ t in T..(Real.pi * σ), g_lat t)‖ ≤
          4 / (c' ^ 2 * T) + (2 * T) * (T ^ 4 / (12 * σ ^ 2) + T ^ 2 * η) +
            4 / (c' ^ 2 * T) := by
      have h1 := norm_add_le
        ((∫ t in (-Real.pi * σ)..(-T), g_lat t) +
          ((∫ t in (-T)..T, g_lat t) - ((∫ t in (-T)..T, g_lim t : ℝ) : ℂ)))
        (∫ t in T..(Real.pi * σ), g_lat t)
      have h2 := norm_add_le
        (∫ t in (-Real.pi * σ)..(-T), g_lat t)
        ((∫ t in (-T)..T, g_lat t) - ((∫ t in (-T)..T, g_lim t : ℝ) : ℂ))
      linarith
    have hscaled :
        (2 * Real.pi)⁻¹ *
            ‖(∫ t in (-Real.pi * σ)..(-T), g_lat t) +
              ((∫ t in (-T)..T, g_lat t) - ((∫ t in (-T)..T, g_lim t : ℝ) : ℂ)) +
              (∫ t in T..(Real.pi * σ), g_lat t)‖ ≤
          (2 * Real.pi)⁻¹ * (2 * (4 / (c' ^ 2 * T))) +
            (2 * Real.pi)⁻¹ * (2 * T) * (T ^ 4 / (12 * σ ^ 2)) +
            (2 * Real.pi)⁻¹ * (2 * T) * (T ^ 2 * η) := by
      have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
      linarith
    linarith
  have hnorm_eq :
      |lhs - (Real.sqrt (2 * Real.pi))⁻¹| =
        ‖((lhs : ℝ) : ℂ) - (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hlim_norm :
      ‖(((2 * Real.pi)⁻¹ * ∫ t in (-T)..T, g_lim t : ℝ) : ℂ) -
          (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)‖ < ε / 4 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [g_lim]
    exact hT_lim
  have hfinal := (norm_sub_le_norm_sub_add_norm_sub ((lhs : ℝ) : ℂ)
    (((2 * Real.pi)⁻¹ * ∫ t in (-T)..T, g_lim t : ℝ) : ℂ)
    (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)).trans_lt (add_lt_add htrunc_norm hlim_norm)
  rw [← hnorm_eq] at hfinal
  dsimp [lhs] at hfinal
  linarith

/-- Strict log-concavity (`eq:mean-lc`) for all sufficiently large forests and every integer $k$ in
the mean range $[\mu_F(1/4), \mu_F(12)]$. -/
theorem exists_mean_interval_logConcave :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {V : Type*} [Fintype V], N₀ ≤ Fintype.card V →
      ∀ (F : SimpleGraph V), F.IsAcyclic → ∀ k : ℕ,
        hardCoreMean F (1 / 4) ≤ (k : ℝ) → (k : ℝ) ≤ hardCoreMean F 12 →
        F.indepSetCount k ^ 2 > F.indepSetCount (k - 1) * F.indepSetCount (k + 1) := by
  have hε : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨N₀, hN₀, hcurv⟩ := exists_curvature_limit _ hε
  refine ⟨N₀, hN₀, fun {V} _ hN F hF k hk_lo hk_hi ↦ ?_⟩
  have hcard_pos : 0 < Fintype.card V := lt_of_lt_of_le (by omega) hN
  have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  have hk_pos : 0 < k := by
    have hk_r : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (hardCoreMean_pos F (by norm_num)) hk_lo
    exact Nat.cast_pos.mp hk_r
  have hk_ge_one : 1 ≤ k := hk_pos
  have hcont : ContinuousOn (hardCoreMean F) (Set.Icc (1 / 4 : ℝ) 12) :=
    (continuousOn_hardCoreMean F).mono fun x hx ↦
      Set.mem_Ici.mpr (by linarith [(Set.mem_Icc.mp hx).1])
  have hiv := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 12) hcont ⟨hk_lo, hk_hi⟩
  obtain ⟨lam, hlam_icc, hμ⟩ := hiv
  have hlam : lam ∈ fugacityInterval := by rwa [fugacityInterval_def]
  have hlam_pos : 0 < lam := pos_of_mem_fugacityInterval hlam
  have hσ_pos : 0 < Real.sqrt (hardCoreVar F lam) := Real.sqrt_pos.mpr (hardCoreVar_pos F hlam_pos)
  have hbound := hcurv hN F hF lam hlam (k : ℤ) (by simpa using hμ)
  rw [Int.cast_natCast] at hbound
  have hdiff_pos :
      0 < Real.sqrt (hardCoreVar F lam) ^ 3 *
        (2 * (hardCoreSizeLaw F lam).real {(k : ℝ)} -
          (hardCoreSizeLaw F lam).real {(((k : ℤ) - 1 : ℤ) : ℝ)} -
          (hardCoreSizeLaw F lam).real {(((k : ℤ) + 1 : ℤ) : ℝ)}) := by
    linarith [(abs_lt.mp hbound).1]
  have h2diff :
      0 < 2 * (hardCoreSizeLaw F lam).real {(k : ℝ)} -
        (hardCoreSizeLaw F lam).real {(((k : ℤ) - 1 : ℤ) : ℝ)} -
        (hardCoreSizeLaw F lam).real {(((k : ℤ) + 1 : ℤ) : ℝ)} :=
    pos_of_mul_pos_right hdiff_pos (pow_pos hσ_pos 3).le
  have hkm_cast : (((k : ℤ) - 1 : ℤ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by
    have h : ((k : ℤ) - 1 : ℤ) = ((k - 1 : ℕ) : ℤ) := by omega
    exact_mod_cast h
  have hkp_cast : (((k : ℤ) + 1 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    push_cast; rfl
  let pk : ℝ := (hardCoreSizeLaw F lam).real {(k : ℝ)}
  let pkm : ℝ := (hardCoreSizeLaw F lam).real {((k - 1 : ℕ) : ℝ)}
  let pkp : ℝ := (hardCoreSizeLaw F lam).real {((k + 1 : ℕ) : ℝ)}
  have hsum_lt : pkm + pkp < 2 * pk := by
    dsimp [pk, pkm, pkp]
    rw [← hkm_cast, ← hkp_cast]
    linarith
  have hpkm_nn : 0 ≤ pkm := measureReal_nonneg
  have hpkp_nn : 0 ≤ pkp := measureReal_nonneg
  have hp_lc : pkm * pkp < pk ^ 2 := by
    have hprod_pos : 0 < (2 * pk - (pkm + pkp)) * (2 * pk + (pkm + pkp)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (pkm - pkp)]
  have hZ_pos : 0 < partitionFun F lam := partitionFun_pos F hlam_pos.le
  have hpk_eq : pk = (F.indepSetCount k : ℝ) * lam ^ k / partitionFun F lam :=
    measureReal_hardCoreSizeLaw_singleton_nat F hlam_pos.le k
  have hpkm_eq : pkm = (F.indepSetCount (k - 1) : ℝ) * lam ^ (k - 1) / partitionFun F lam :=
    measureReal_hardCoreSizeLaw_singleton_nat F hlam_pos.le (k - 1)
  have hpkp_eq : pkp = (F.indepSetCount (k + 1) : ℝ) * lam ^ (k + 1) / partitionFun F lam :=
    measureReal_hardCoreSizeLaw_singleton_nat F hlam_pos.le (k + 1)
  have hpow_eq : lam ^ (k - 1) * lam ^ (k + 1) = (lam ^ k) ^ 2 := by
    rw [← pow_add, show (k - 1) + (k + 1) = 2 * k by omega, pow_mul']
  have hfac_pos : 0 < (lam ^ k) ^ 2 / partitionFun F lam ^ 2 := by positivity
  have hlt_real :
      ((F.indepSetCount (k - 1) : ℝ) * (F.indepSetCount (k + 1) : ℝ)) *
          ((lam ^ k) ^ 2 / partitionFun F lam ^ 2) <
        (F.indepSetCount k : ℝ) ^ 2 * ((lam ^ k) ^ 2 / partitionFun F lam ^ 2) := by
    have hlhs : pkm * pkp =
        ((F.indepSetCount (k - 1) : ℝ) * (F.indepSetCount (k + 1) : ℝ)) *
          ((lam ^ k) ^ 2 / partitionFun F lam ^ 2) := by
      rw [hpkm_eq, hpkp_eq]
      calc
        ((F.indepSetCount (k - 1) : ℝ) * lam ^ (k - 1) / partitionFun F lam) *
            ((F.indepSetCount (k + 1) : ℝ) * lam ^ (k + 1) / partitionFun F lam)
          = ((F.indepSetCount (k - 1) : ℝ) * (F.indepSetCount (k + 1) : ℝ)) *
              (lam ^ (k - 1) * lam ^ (k + 1) / partitionFun F lam ^ 2) := by ring
        _ = _ := by rw [hpow_eq]
    have hrhs : pk ^ 2 =
        (F.indepSetCount k : ℝ) ^ 2 * ((lam ^ k) ^ 2 / partitionFun F lam ^ 2) := by
      rw [hpk_eq]; ring
    linarith
  have hlt_count_real :
      (F.indepSetCount (k - 1) : ℝ) * (F.indepSetCount (k + 1) : ℝ) <
        (F.indepSetCount k : ℝ) ^ 2 :=
    lt_of_mul_lt_mul_right hlt_real hfac_pos.le
  exact_mod_cast hlt_count_real

end Papers.arxiv_2609_20961
