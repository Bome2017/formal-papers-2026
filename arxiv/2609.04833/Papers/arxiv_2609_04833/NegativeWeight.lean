module
/- Source paper attribution (adapted work):
Authors: Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
Title: Norm of the generalized Hilbert operator on weighted Bergman spaces.
Source: arXiv:2609.04833v1, https://arxiv.org/abs/2609.04833v1.
Copyright (c) 2026 Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed WITHOUT WARRANTY OF ANY KIND (CC BY 4.0 Section 5).
Modifications: Adapted and formalized in Lean 4 by Formal Papers; no endorsement by the original
authors is implied. -/

public import Papers.arxiv_2609_04833.SliceGeometry
public import Papers.arxiv_2609_04833.LowerBound
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanComposition

import PaperLib.Analysis.Complex.DiskSpace.AffineComposition
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Operator-Norm Bounds and Exact Norms for $\mathcal{H}_b$ on $A_\alpha^p$ ($-1 < \alpha < 0$)

Establishes conformal affine slice pullback identities on $D_s$, all five operator-norm upper-bound
regimes for $\mathcal{H}_b$ (`genHilbertCLM`) on $A_\alpha^p(\mathbb{D})$ when $-1 < \alpha < 0$,
and the exact operator norm when $p \ge 2(\alpha + 2)$.

## Main declarations
* `Papers.«arxiv-2609.04833».integral_sliceImage_norm_rpow_eq`, `integral_sliceImage_norm_rpow_le`:
  conformal affine pullback identity and composition-operator bound on $D_s = D(c_s, \rho_s)$.
* `Papers.«arxiv-2609.04833».norm_genHilbertCLM_le_of_neg_alpha_two_mul_le`,
  `norm_genHilbertCLM_le_of_neg_alpha_two_mul_add_three_le`,
  `norm_genHilbertCLM_le_of_neg_alpha_add_two_lt`,
  `norm_genHilbertCLM_le_neg_alpha_sum_add_rem_sharp`,
  `norm_genHilbertCLM_le_neg_alpha_sum_add_rem`,
  `norm_genHilbertCLM_le_neg_alpha_sum_add_backwardShift`: upper-bound regimes (i)--(iv).
* `Papers.«arxiv-2609.04833».norm_genHilbertCLM_eq_beta_of_neg_alpha_two_mul_le`:
  exact norm $B(\frac{\alpha + 2}{p}, b + 1 - \frac{\alpha + 2}{p})$ when $2(\alpha + 2) \le p$.

## Source correspondence
Formalizes Section 4, lines 1509--1764 (Theorem 4.1 `\label{thm7}` cases (i)--(iv),
`\label{eq2020}`, `\label{eq-4.3}`, `\label{eqta2}`, `\label{eqtsp}`, `\label{eqtsmz}`,
`\label{eqi3}`, `\label{eqi4}`, `\label{eqtsap}`, `\label{eqtspp}`, and Corollary 4.1
`\label{cor4.1}`) of
`GeneralizedhilbertOperators+20260802.tex`
(`arXiv:2609.04833`, staged `2026-09-04` source).
-/

@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2609_04833

/-! ### 1. Elementary Power, Integral, and Backward-Shift Helpers -/

private lemma add_rpow_le_two_rpow_mul_add_neg {x y γ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hγ : 0 ≤ γ) :
    (x + y) ^ γ ≤ 2 ^ γ * (x ^ γ + y ^ γ) :=
  (Real.rpow_le_rpow (add_nonneg hx hy) (by linarith [le_max_left x y, le_max_right x y]) hγ).trans
    ((Real.mul_rpow zero_le_two (hx.trans (le_max_left x y))).le.trans (mul_le_mul_of_nonneg_left
      (by rcases le_total x y with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg hx γ]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg hy γ]) (Real.rpow_nonneg zero_le_two _)))

private lemma two_rpow_mul_bracket_rpow {p a u e₁ e₂ d : ℝ} (hu : 0 ≤ u) (hd : 0 < d) :
    2 ^ (a / p) * (u * 2 ^ e₁ / d + 2 ^ e₂) ^ (1 / p) =
      (u * 2 ^ (a + e₁) / d + 2 ^ (a + e₂)) ^ (1 / p) := by
  rw [show (2 : ℝ) ^ (a / p) = (2 ^ a) ^ (1 / p) by rw [← Real.rpow_mul zero_le_two, mul_one_div],
    ← Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (by positivity)]
  congr 1; rw [mul_add, mul_div_assoc', ← mul_assoc, mul_comm (2 ^ a) u, mul_assoc u,
    ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]

private lemma integral_Ioo_betaKernel_eq_nw {b p α : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) : ∫ s in Ioo (0 : ℝ) 1, betaKernel b p α s =
      ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_betaKernel_zero_one hα hp hbp]

private lemma integrableOn_Ioo_rpow_sub_one_nw {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun s : ℝ ↦ s ^ (u - 1) * (1 - s) ^ (v - 1)) (Ioo (0 : ℝ) 1) volume ∧
      ∫ s in Ioo (0 : ℝ) 1, s ^ (u - 1) * (1 - s) ^ (v - 1) = ProbabilityTheory.beta u v :=
  ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hu hv ⟨le_rfl, zero_le_one⟩
        ⟨zero_le_one, le_rfl⟩),
    by rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        TauCeti.integral_rpow_mul_one_sub_rpow hu hv]⟩

private lemma opNorm_genHilbertCLM_le_of_slice_kernel {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (K : ℝ → ℝ) {M : ℝ}
    (hK_int : IntegrableOn K (Ioo (0 : ℝ) 1) volume) (hK_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ K s)
    (hslice : ∀ (f : DiskWeightedBergmanSpace p α) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1),
      weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ≤ K s * weightedBergmanNorm p α f)
    (hM : ∫ s in Ioo (0 : ℝ) 1, K s = M) : ‖genHilbertCLM b p α hp hbp‖ ≤ M :=
  (opNorm_le_iff_weightedBergmanNorm (genHilbertCLM b p α hp hbp)
    (hM ▸ setIntegral_nonneg measurableSet_Ioo hK_nn)).mpr fun f ↦
    (weightedBergmanNorm_genHilbertCLM_le_integral_of_bound hp hbp f (hK_int.mul_const _)
      fun s hs ↦ hslice f hs).trans_eq (by rw [integral_mul_const, hM])

private lemma opNorm_genHilbertCLM_le_beta_add_beta {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (hv : 0 < v)
    (hslice : ∀ (f : DiskWeightedBergmanSpace p α) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1),
      weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ≤
        (betaKernel b p α s + c * (s ^ (u - 1) * (1 - s) ^ (v - 1))) * weightedBergmanNorm p α f) :
    ‖genHilbertCLM b p α hp hbp‖ ≤ ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) +
        c * ProbabilityTheory.beta u v := by
  have hp0 := zero_lt_one.trans hp; obtain ⟨h2i, h2e⟩ := integrableOn_Ioo_rpow_sub_one_nw hu hv
  have h1 := integrableOn_Ioo_betaKernel (b := b) Fact.out hp0 hbp
  exact opNorm_genHilbertCLM_le_of_slice_kernel hp hbp
    (fun s ↦ betaKernel b p α s + c * (s ^ (u - 1) * (1 - s) ^ (v - 1))) (h1.add (h2i.const_mul c))
    (fun s hs ↦ add_nonneg (betaKernel_nonneg b p α hs.1.le hs.2.le) (mul_nonneg hc (mul_nonneg
      (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)))) hslice
    (by rw [integral_add h1 (h2i.const_mul c), integral_const_mul,
      integral_Ioo_betaKernel_eq_nw Fact.out hp0 hbp, h2e])

private lemma weightedBergmanNorm_iterate_backwardShift_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (m : ℕ) (f : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α ((DiskWeightedBergmanSpace.backwardShift p α)^[m] f) ≤
      ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ m * weightedBergmanNorm p α f := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact (weightedBergmanNorm_map_le _ _).trans
      ((mul_le_mul_of_nonneg_left ih (norm_nonneg _)).trans_eq (by ring))

private lemma integral_ball_half_norm_rpow {γ : ℝ} (hγ : -2 < γ) :
    Integrable ((ball (0 : ℂ) (1 / 2) \ {0}).indicator fun w : ℂ ↦ ‖w‖ ^ γ) diskAreaMeasure ∧
      ∫ w, (ball (0 : ℂ) (1 / 2) \ {0}).indicator (fun w : ℂ ↦ ‖w‖ ^ γ) w ∂diskAreaMeasure =
        2 ^ (-γ - 1) / (γ + 2) := by
  let S : Set ℂ := ball (0 : ℂ) (1 / 2) \ {0}; let φ : ℂ → ℝ := S.indicator fun w ↦ ‖w‖ ^ γ
  have hφ_nn : ∀ w, 0 ≤ φ w := Set.indicator_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hφ_meas : Measurable φ := (continuous_norm.measurable.pow_const γ).indicator
    (isOpen_ball.measurableSet.diff (measurableSet_singleton 0))
  have hr_int : IntegrableOn (fun r : ℝ ↦ 2 * r ^ (γ + 1)) (Ioo (0 : ℝ) (1 / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < γ + 1)).const_mul 2)
  have hlint : ∫⁻ z, ENNReal.ofReal (φ z) ∂diskAreaMeasure =
      ENNReal.ofReal (2 ^ (-γ - 1) / (γ + 2)) := by
    rw [lintegral_diskAreaMeasure_eq_polar _ hφ_meas.ennreal_ofReal,
      setLIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ by
        have hn : ∀ θ, ‖circleMap 0 r θ‖ = r := fun _ ↦ by rw [norm_circleMap_zero, abs_of_pos hr.1]
        by_cases hr2 : r < 1 / 2
        · rw [indicator_of_mem (⟨hr.1, hr2⟩ : r ∈ Ioo (0 : ℝ) (1 / 2))]
          simp_rw [show ∀ θ, ENNReal.ofReal (φ (circleMap 0 r θ)) = ENNReal.ofReal (r ^ γ) from
            fun θ ↦ by dsimp [φ]; rw [indicator_of_mem (⟨by rw [mem_ball_zero_iff, hn]; exact hr2,
              fun h0 ↦ hr.1.ne' (by rw [← hn θ, mem_singleton_iff.mp h0, norm_zero])⟩ : _ ∈ S), hn],
            setLIntegral_const, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
            ← mul_assoc, ← ENNReal.ofReal_mul hr.1.le, ← ENNReal.ofReal_mul Real.pi_pos.le,
            ← ENNReal.ofReal_mul (mul_nonneg hr.1.le (Real.rpow_nonneg hr.1.le _)),
            show r ^ (γ + 1) = r ^ γ * r by rw [Real.rpow_add_one hr.1.ne']]; congr 1; ring
        · rw [indicator_of_notMem fun (h : r ∈ Ioo (0 : ℝ) (1 / 2)) ↦ hr2 h.2, mul_zero]
          simp_rw [show ∀ θ, ENNReal.ofReal (φ (circleMap 0 r θ)) = 0 from fun θ ↦ by
            dsimp [φ]; rw [indicator_of_notMem fun (hm : circleMap 0 r θ ∈ S) ↦
              hr2 (by simpa [mem_ball_zero_iff, hn θ] using hm.1), ENNReal.ofReal_zero],
            lintegral_zero, mul_zero] : ∀ r ∈ Ioo (0 : ℝ) 1,
          ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (φ (circleMap 0 r θ)) =
            ENNReal.ofReal Real.pi * (Ioo (0 : ℝ) (1 / 2)).indicator
              (fun r ↦ ENNReal.ofReal (2 * r ^ (γ + 1))) r),
      lintegral_const_mul' (ENNReal.ofReal Real.pi) _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le, inv_mul_cancel₀ Real.pi_pos.ne',
      ENNReal.ofReal_one, one_mul, setLIntegral_indicator measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right (by norm_num)),
      ← ofReal_integral_eq_lintegral_ofReal hr_int ((ae_restrict_mem measurableSet_Ioo).mono
        fun r hr ↦ mul_nonneg zero_le_two (Real.rpow_nonneg hr.1.le _)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      show γ + 1 + 1 = γ + 2 by ring, Real.zero_rpow (by linarith), sub_zero, one_div,
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, ← mul_div_assoc, mul_comm (2 : ℝ),
      ← Real.rpow_add_one two_ne_zero, show -(γ + 2) + 1 = -γ - 1 by ring]
  exact ⟨⟨hφ_meas.aestronglyMeasurable, by
      rw [HasFiniteIntegral, show ∫⁻ w, ‖φ w‖ₑ ∂diskAreaMeasure = ∫⁻ w, ENNReal.ofReal (φ w)
        ∂diskAreaMeasure from lintegral_congr fun w ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (hφ_nn w)], hlint]; exact ENNReal.ofReal_lt_top⟩,
    by rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hφ_nn)
        hφ_meas.aestronglyMeasurable, hlint,
        ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith))]⟩

private lemma opNorm_genHilbertCLM_le_taylorSum_add {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hb : 0 < b) (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (remK : ℝ → ℝ) {R_val : ℝ}
    (hrem_int : IntegrableOn remK (Ioo (0 : ℝ) 1) volume)
    (hrem_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ remK s) (hrem_eq : ∫ s in Ioo (0 : ℝ) 1, remK s = R_val)
    (hrem_le : ∀ (f : DiskWeightedBergmanSpace p α) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1),
      weightedBergmanNorm p α (genHilbertSliceCLM b p α hs (mulMonomial p α ⌈b⌉₊
        ((DiskWeightedBergmanSpace.backwardShift p α)^[⌈b⌉₊] f))) ≤
        remK s * weightedBergmanNorm p α f) :
    ‖genHilbertCLM b p α hp hbp‖ ≤ (∑ n ∈ Finset.range ⌈b⌉₊,
      ((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) ^ (-(1 / p)) *
        ∫ s in (0 : ℝ)..1, s ^ n * (1 - s) ^ b * ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2)
          (p * ((n : ℝ) + 1) / 2) (α + 2) ((1 - s) ^ 2) ^ (1 / p)) + R_val := by
  let m : ℕ := ⌈b⌉₊; have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  let tK : ℕ → ℝ → ℝ := fun n s ↦
    ((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) ^ (-(1 / p)) *
      ((1 - s) ^ b * s ^ n * ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2)
        (p * ((n : ℝ) + 1) / 2) (α + 2) ((1 - s) ^ 2) ^ (1 / p))
  have ht : ∀ n, IntegrableOn (tK n) (Ioo (0 : ℝ) 1) volume := fun n ↦
    (integrableOn_monomial_hypergeometric_Ioo (p := p) (α := α) (by linarith) n).const_mul _
  have hsum_int : IntegrableOn (fun s ↦ ∑ n ∈ Finset.range m, tK n s) (Ioo (0 : ℝ) 1) volume :=
    integrable_finsetSum _ fun n _ ↦ ht n
  refine opNorm_genHilbertCLM_le_of_slice_kernel hp hbp
    (fun s ↦ (∑ n ∈ Finset.range m, tK n s) + remK s) (hsum_int.add hrem_int)
    (fun s hs ↦ add_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg (Real.rpow_nonneg (mul_pos hα1
      (ProbabilityTheory.beta_pos (by positivity : 0 < (n : ℝ) * p / 2 + 1) hα1)).le _)
      (weightedBergmanNorm_sliceCLM_monomial_eq (p := p) (α := α) b hs n ▸
        weightedBergmanNorm_nonneg _)) (hrem_nn s hs)) (fun f {s} hs ↦ ?_) ?_
  · have hsum_le : ∑ n ∈ Finset.range m, ‖DiskWeightedBergmanSpace.taylorCoeffCLM p α n f‖ *
        weightedBergmanNorm p α (genHilbertSliceCLM b p α hs
          (DiskWeightedBergmanSpace.monomial p α n)) ≤
        (∑ n ∈ Finset.range m, tK n s) * weightedBergmanNorm p α f := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun n _ ↦ weightedBergmanNorm_sliceCLM_taylor_term_le b hs f n
    exact (weightedBergmanNorm_sliceCLM_le_sum_add_mulMonomial b hs f m).trans
      ((add_le_add hsum_le (hrem_le f hs)).trans_eq (by ring))
  · rw [integral_add hsum_int hrem_int, hrem_eq, integral_finsetSum _ fun n _ ↦ ht n]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp [tK]
    rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    exact congrArg _ (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring)

/-! ### 2. Conformal Affine Slice Pullback and Composition-Operator Bounds -/

private abbrev sliceAffineMap (s : ℝ) (w : ℂ) : ℂ :=
  (sliceImageRadius s : ℂ) * w + (sliceImageCenter s : ℂ)
private abbrev sliceWeight (s : ℝ) (w : ℂ) : ℝ :=
  (sliceImageRadius s ^ 2 - ‖w - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s
private lemma sliceAffine_norm_add {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ‖(sliceImageRadius s : ℂ)‖ + ‖(sliceImageCenter s : ℂ)‖ = 1 := by
  rw [Complex.norm_of_nonneg (sliceImageRadius_pos hs).le,
    Complex.norm_of_nonneg (sliceImageCenter_pos hs).le, sliceImageRadius_add_sliceImageCenter hs]
private lemma differentiableOn_sliceAffine (s : ℝ) :
    DifferentiableOn ℂ (sliceAffineMap s) (ball (0 : ℂ) 1) :=
  ((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _)
private lemma mapsTo_ball_sliceAffine {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    MapsTo (sliceAffineMap s) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  DiskWeightedBergmanSpace.mapsTo_ball_affine (sliceAffine_norm_add hs).le
    (Complex.ofReal_ne_zero.mpr (sliceImageRadius_pos hs).ne')
private def sliceCompOp (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α :=
  DiskWeightedBergmanSpace.compOp p α (differentiableOn_sliceAffine s) (mapsTo_ball_sliceAffine hs)

private lemma sliceCompOp_norm_rpow_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)] {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (g : DiskWeightedBergmanSpace p α) : sliceImageRadius s ^ (α + 2) *
      weightedBergmanNorm p α (sliceCompOp p α hs g) ^ p ≤ weightedBergmanNorm p α g ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out; have hρ := sliceImageRadius_pos hs
  have hnorm : ‖sliceCompOp p α hs‖ = sliceImageRadius s ^ (-((α + 2) / p)) := by
    unfold sliceCompOp; rw [DiskWeightedBergmanSpace.norm_compOp_affine_of_add_eq_one p α
      (sliceAffine_norm_add hs) (Complex.ofReal_ne_zero.mpr hρ.ne') (differentiableOn_sliceAffine s)
      (mapsTo_ball_sliceAffine hs), Complex.norm_of_nonneg hρ.le]
  have h2 := (Real.rpow_le_rpow (weightedBergmanNorm_nonneg _) ((weightedBergmanNorm_map_le
    (sliceCompOp p α hs) g).trans_eq (by rw [hnorm])) hp0.le).trans_eq (by
      rw [Real.mul_rpow (Real.rpow_nonneg hρ.le _) (weightedBergmanNorm_nonneg g),
        ← Real.rpow_mul hρ.le, neg_mul, div_mul_cancel₀ _ hp0.ne'])
  exact (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hρ.le _)).trans_eq
    (by rw [← mul_assoc, ← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, one_mul])

private lemma sliceImage_pullback_iff {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)] {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (g : DiskWeightedBergmanSpace p α) (e : ℝ) :
    (IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ e * ‖g w‖ ^ p * sliceWeight s w ^ α)
      (ball (sliceImageCenter s : ℂ) (sliceImageRadius s)) diskAreaMeasure ↔
      Integrable (fun z : ℂ ↦ ‖sliceAffineMap s z‖ ^ e * ‖sliceCompOp p α hs g z‖ ^ p *
        (1 - ‖z‖ ^ 2) ^ α) diskAreaMeasure) ∧
    ∫ w in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
        ‖w‖ ^ e * ‖g w‖ ^ p * sliceWeight s w ^ α ∂diskAreaMeasure = sliceImageRadius s ^ (α + 2) *
      ∫ z : ℂ, ‖sliceAffineMap s z‖ ^ e * ‖sliceCompOp p α hs g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α
        ∂diskAreaMeasure := by
  have hρ := sliceImageRadius_pos hs; have hρc := Complex.ofReal_ne_zero.mpr hρ.ne'
  let φ := sliceAffineMap s
  have hbij : BijOn φ (ball (0 : ℂ) 1) (ball (sliceImageCenter s : ℂ) (sliceImageRadius s)) :=
    ⟨fun w hw ↦ by
      rw [mem_ball, dist_eq_norm, show φ w - (sliceImageCenter s : ℂ) = (sliceImageRadius s : ℂ) * w
        by dsimp [φ, sliceAffineMap]; ring, norm_mul, Complex.norm_of_nonneg hρ.le]
      nlinarith [mem_ball_zero_iff.mp hw],
    fun _ _ _ _ heq ↦ mul_left_cancel₀ hρc (add_right_cancel heq),
    fun z hz ↦ ⟨(z - (sliceImageCenter s : ℂ)) / (sliceImageRadius s : ℂ), by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hρ.le, div_lt_one hρ]
      simpa [mem_ball, dist_eq_norm] using hz,
      by dsimp [φ, sliceAffineMap]; rw [mul_div_cancel₀ _ hρc, sub_add_cancel]⟩⟩
  have hsub : ball (sliceImageCenter s : ℂ) (sliceImageRadius s) ⊆ ball (0 : ℂ) 1 :=
    fun _ hz ↦ mem_ball_zero_of_mem_sliceImage hs hz
  have hderiv : ∀ z, HasDerivAt φ (sliceImageRadius s : ℂ) z := fun z ↦
    (((hasDerivAt_id z).const_mul _).add_const _).congr_deriv (mul_one _)
  have hφ_at : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ φ z := fun z _ ↦ (hderiv z).differentiableAt
  let F : ℂ → ℝ := fun z ↦ ‖φ z‖ ^ e * ‖sliceCompOp p α hs g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv φ z‖ ^ 2 • (‖φ z‖ ^ e * ‖g (φ z)‖ ^ p *
      sliceWeight s (φ z) ^ α) = sliceImageRadius s ^ (α + 2) * F z := fun z hz ↦ by
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    rw [smul_eq_mul, (hderiv z).deriv, Complex.norm_of_nonneg hρ.le,
      show sliceWeight s (φ z) = sliceImageRadius s * (1 - ‖z‖ ^ 2) by
        dsimp [sliceWeight, φ, sliceAffineMap]
        rw [add_sub_cancel_right, norm_mul, Complex.norm_of_nonneg hρ.le]; field_simp [hρ.ne'],
      Real.mul_rpow hρ.le h1z.le, ← show sliceCompOp p α hs g z = g (φ z) from
        DiskWeightedBergmanSpace.compOp_apply_of_mem p α (differentiableOn_sliceAffine s)
          (mapsTo_ball_sliceAffine hs) g hz,
      ← show sliceImageRadius s ^ 2 * sliceImageRadius s ^ α = sliceImageRadius s ^ (α + 2) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hρ]; push_cast; rw [add_comm]]
    dsimp [F]; ring
  refine ⟨?_, ?_⟩
  · rw [integrable_diskAreaMeasure_iff, IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
      Measure.restrict_restrict isOpen_ball.measurableSet, inter_eq_left.mpr hsub,
      integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
        ENNReal.ofReal_ne_top]
    change IntegrableOn _ _ volume ↔ IntegrableOn F (ball (0 : ℂ) 1) volume
    rw [← hbij.image_eq, TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hφ_at
        isOpen_ball.measurableSet hbij.injOn, integrableOn_congr_fun hpt isOpen_ball.measurableSet]
    exact ⟨fun h ↦ IntegrableOn.congr_fun (Integrable.const_mul h (sliceImageRadius s ^ (-(α + 2))))
        (fun _ _ ↦ by rw [← mul_assoc, ← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero, one_mul])
        isOpen_ball.measurableSet, fun h ↦ Integrable.const_mul h (sliceImageRadius s ^ (α + 2))⟩
  · rw [setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet, inter_eq_left.mpr hsub,
      smul_eq_mul, ← hbij.image_eq, TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hφ_at
        isOpen_ball.measurableSet hbij.injOn, setIntegral_congr_fun isOpen_ball.measurableSet hpt,
      integral_const_mul, mul_left_comm Real.pi⁻¹ (sliceImageRadius s ^ (α + 2)),
      ← smul_eq_mul Real.pi⁻¹, ← integral_diskAreaMeasure_eq]

/-- **Conformal pullback identity on a horocycle disc $D_s$**: for `-1 < α`, `1 ≤ p`, `s ∈ (0, 1)`,
pulling back along $\varphi_s(w) = \rho_s w + c_s$ relates the $D_s$ integral to $C_\varphi g$. -/
theorem integral_sliceImage_norm_rpow_eq {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)] {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (g : DiskWeightedBergmanSpace p α)
    (hφ : DifferentiableOn ℂ (fun w : ℂ ↦ (sliceImageRadius s : ℂ) * w +
      (sliceImageCenter s : ℂ)) (ball (0 : ℂ) 1))
    (hmaps : MapsTo (fun w : ℂ ↦ (sliceImageRadius s : ℂ) * w +
      (sliceImageCenter s : ℂ)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IntegrableOn (fun z : ℂ ↦ ‖g z‖ ^ p *
        ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s) ^ α)
      (ball (sliceImageCenter s : ℂ) (sliceImageRadius s)) diskAreaMeasure ∧
    ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s), ‖g z‖ ^ p *
        ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s) ^ α
        ∂diskAreaMeasure = sliceImageRadius s ^ (α + 2) * (α + 1)⁻¹ *
      weightedBergmanNorm p α (DiskWeightedBergmanSpace.compOp p α hφ hmaps g) ^ p := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  obtain ⟨hiff, heq⟩ := sliceImage_pullback_iff hs g 0; simp only [Real.rpow_zero, one_mul] at *
  refine ⟨hiff.mpr ((integrable_weightedDiskAreaMeasure_iff.mp
    (sliceCompOp p α hs g).integrable_norm_rpow).congr (ae_mem_ball_diskAreaMeasure.mono
      fun _ _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm])), ?_⟩
  rw [heq, ← DiskWeightedBergmanSpace.norm_rpow_eq_integral_diskAreaMeasure,
    weightedBergmanNorm_rpow_eq_integral, ← DiskWeightedBergmanSpace.norm_rpow_eq_integral,
    show sliceCompOp p α hs g = DiskWeightedBergmanSpace.compOp p α hφ hmaps g from rfl]
  field_simp [hα1.ne']

/-- **Composition-operator pullback inequality on $D_s$**: for `-1 < α`, `1 ≤ p`, `s ∈ (0, 1)`,
bounds `(α + 1)` times the slice-weighted integral on $D_s$ by `weightedBergmanNorm p α g ^ p`. -/
theorem integral_sliceImage_norm_rpow_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)] {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (g : DiskWeightedBergmanSpace p α) :
    (α + 1) * ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s), ‖g z‖ ^ p *
        ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) / sliceImageRadius s) ^ α
        ∂diskAreaMeasure ≤ weightedBergmanNorm p α g ^ p := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  rw [(integral_sliceImage_norm_rpow_eq hs g (differentiableOn_sliceAffine s)
    (mapsTo_ball_sliceAffine hs)).2]
  exact (sliceCompOp_norm_rpow_le hs g).trans_eq'
    (by dsimp only [sliceCompOp]; field_simp [hα1.ne'])

private lemma sliceCLM_mulMonomial_norm_le_of_norm_rpow_le {b p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hp0 : 0 < p) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (m : ℕ)
    (g : DiskWeightedBergmanSpace p α) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ z ∈ ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
      ‖z‖ ^ (((m : ℝ) + 1) * p - 4 - 2 * α) ≤ C) :
    weightedBergmanNorm p α (genHilbertSliceCLM b p α hs (mulMonomial p α m g)) ≤
      betaKernel b p α s * C ^ (1 / p) * weightedBergmanNorm p α g := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hint0 := (integral_sliceImage_norm_rpow_eq hs g (differentiableOn_sliceAffine s)
    (mapsTo_ball_sliceAffine hs)).1
  have hint_le := (setIntegral_mono_on (integrableOn_sliceImage_mulMonomial hs m g)
    (hint0.const_mul C) isOpen_ball.measurableSet fun z hz ↦ by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hbd z hz) (mul_nonneg (Real.rpow_nonneg
        (norm_nonneg _) _) (Real.rpow_nonneg (sliceImage_sq_diff_div_pos hs hz).le _))).trans_eq
    (integral_const_mul _ _)
  have hDs := ((mul_le_mul_of_nonneg_left hint_le hα1.le).trans_eq (mul_left_comm _ _ _)).trans
    (mul_le_mul_of_nonneg_left (integral_sliceImage_norm_rpow_le hs g) hC)
  have hβ_nn := betaKernel_nonneg b p α hs.1.le hs.2.le
  refine (Real.rpow_le_rpow_iff (weightedBergmanNorm_nonneg _) (mul_nonneg (mul_nonneg hβ_nn
    (Real.rpow_nonneg hC _)) (weightedBergmanNorm_nonneg g)) hp0).mp ?_
  rw [weightedBergmanNorm_rpow_sliceCLM_mulMonomial_eq b hs m g, div_eq_mul_inv,
    inv_s_one_sub_eq_betaKernel_rpow hs hp0, Real.mul_rpow (mul_nonneg hβ_nn
      (Real.rpow_nonneg hC _)) (weightedBergmanNorm_nonneg g), Real.mul_rpow hβ_nn
      (Real.rpow_nonneg hC _), ← Real.rpow_mul hC, one_div_mul_cancel hp0.ne', Real.rpow_one,
    mul_comm (α + 1), mul_assoc]
  exact (mul_le_mul_of_nonneg_left hDs (Real.rpow_nonneg hβ_nn p)).trans_eq (by ring)

private lemma sliceCLM_norm_le_betaKernel_mul_of_norm_rpow_le {b p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hp0 : 0 < p) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (f : DiskWeightedBergmanSpace p α) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ z ∈ ball (sliceImageCenter s : ℂ) (sliceImageRadius s), ‖z‖ ^ (p - 4 - 2 * α) ≤ C) :
    weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ≤
      betaKernel b p α s * C ^ (1 / p) * weightedBergmanNorm p α f := by
  have h0 : mulMonomial p α 0 f = f := by
    simpa using (eq_sum_taylorCoeffCLM_add_mulMonomial f 0).symm
  simpa only [h0, Nat.cast_zero, zero_add, one_mul] using
    sliceCLM_mulMonomial_norm_le_of_norm_rpow_le (b := b) hp0 hs 0 f hC (by simpa using hbd)

/-! ### 3. Upper-Bound Regimes (i)--(iv) for $-1 < \alpha < 0$ -/

/-- **Upper bound in regime (i) for $-1 < \alpha < 0$**: for `-1 < α`, `1 < p`,
`α + 2 < p * (b + 1)`, and `2 * (α + 2) ≤ p`,
`‖genHilbertCLM b p α hp hbp‖ ≤ ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p)`. -/
theorem norm_genHilbertCLM_le_of_neg_alpha_two_mul_le {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (hpα : 2 * (α + 2) ≤ p) :
    ‖genHilbertCLM b p α hp hbp‖ ≤ ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  have hp0 := zero_lt_one.trans hp
  refine opNorm_genHilbertCLM_le_of_slice_kernel hp hbp (betaKernel b p α)
    (integrableOn_Ioo_betaKernel Fact.out hp0 hbp)
    (fun s hs ↦ betaKernel_nonneg b p α hs.1.le hs.2.le) (fun f {s} hs ↦ ?_)
    (integral_Ioo_betaKernel_eq_nw Fact.out hp0 hbp)
  have h1 := sliceCLM_norm_le_betaKernel_mul_of_norm_rpow_le (b := b) hp0 hs f zero_le_one
    fun z hz ↦ Real.rpow_le_one ((div_pos hs.1 (by linarith [hs.2])).trans
      (div_two_sub_lt_norm_of_mem_sliceImage hs hz)).le
      (mem_ball_zero_iff.mp (mem_ball_zero_of_mem_sliceImage hs hz)).le (by linarith [hpα])
  rwa [Real.one_rpow, mul_one] at h1

/-- **Upper bound in regime (ii) for $-1 < \alpha < 0$**: for `-1 < α`, `1 < p`,
`α + 2 < p * (b + 1)`, and `2 * α + 3 ≤ p` (in particular `2 * α + 3 ≤ p < 2 * (α + 2)`), bounds
`‖genHilbertCLM b p α hp hbp‖` by `B((α + 2) / p, b + 1 - (α + 2) / p) + 2 ^ (1 / p) * B(...)`. -/
theorem norm_genHilbertCLM_le_of_neg_alpha_two_mul_add_three_le {b p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (hp_lo : 2 * α + 3 ≤ p) :
    ‖genHilbertCLM b p α hp hbp‖ ≤ ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) +
        2 ^ (1 / p) * ProbabilityTheory.beta ((α + 1) / p) (b + 1 - (α + 1) / p) := by
  have hp0 := zero_lt_one.trans hp; have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  refine opNorm_genHilbertCLM_le_beta_add_beta hp hbp (Real.rpow_nonneg zero_le_two _)
    (div_pos hα1 hp0) (by rw [sub_pos, div_lt_iff₀ hp0]; linarith) fun f {s} hs ↦ ?_
  have hs0 := hs.1; have h1s := sub_pos.mpr hs.2; have h2s : 0 < 2 - s := by linarith [hs.2]
  have hbd := sliceCLM_norm_le_betaKernel_mul_of_norm_rpow_le (b := b) hp0 hs f
    (by positivity : 0 ≤ 1 + 2 * (1 - s) / s) fun z hz ↦ by
      have hlo := div_two_sub_lt_norm_of_mem_sliceImage hs hz
      refine ((Real.rpow_le_rpow_of_exponent_ge ((div_pos hs0 h2s).trans hlo)
        (mem_ball_zero_iff.mp (mem_ball_zero_of_mem_sliceImage hs hz)).le
        (by linarith : (-1 : ℝ) ≤ p - 4 - 2 * α)).trans (Real.rpow_le_rpow_of_nonpos
        (div_pos hs0 h2s) hlo.le (by norm_num))).trans_eq ?_
      rw [Real.rpow_neg_one, inv_div]; field_simp [hs0.ne']; ring
  have hpow := (Real.rpow_add_le_add_rpow zero_le_one (by positivity : 0 ≤ 2 * (1 - s) / s)
    (one_div_pos.mpr hp0).le ((div_le_one hp0).mpr hp.le)).trans_eq (by rw [Real.one_rpow])
  refine (hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
    (betaKernel_nonneg b p α hs0.le hs.2.le)) (weightedBergmanNorm_nonneg f))).trans_eq ?_
  rw [mul_add, mul_one, betaKernel_def, Real.div_rpow (mul_nonneg zero_le_two h1s.le) hs0.le,
    Real.mul_rpow zero_le_two h1s.le, div_eq_mul_inv (2 ^ (1 / p) * _), ← Real.rpow_neg hs0.le,
    show s ^ ((α + 2) / p - 1) * (1 - s) ^ (b - (α + 2) / p) *
        (2 ^ (1 / p) * (1 - s) ^ (1 / p) * s ^ (-(1 / p))) =
      2 ^ (1 / p) * ((s ^ ((α + 2) / p - 1) * s ^ (-(1 / p))) *
        ((1 - s) ^ (b - (α + 2) / p) * (1 - s) ^ (1 / p))) by ring, ← Real.rpow_add hs0,
    ← Real.rpow_add h1s, show (α + 2) / p - 1 + -(1 / p) = (α + 1) / p - 1 by ring,
    show b - (α + 2) / p + 1 / p = b + 1 - (α + 1) / p - 1 by ring]

/-- **Upper bound in regime (iii) for $-1 < \alpha < 0$**: for `-1 < α`, `1 < p`,
`α + 2 < p * (b + 1)`, `α + 2 < p`, and `p < 2 * α + 3`, bounds `‖genHilbertCLM b p α hp hbp‖` by
`B((α + 2) / p, b + 1 - (α + 2) / p) + 2 ^ (2 * (α + 2) / p - 1) * B(...)`. -/
theorem norm_genHilbertCLM_le_of_neg_alpha_add_two_lt {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (hp_lo : α + 2 < p) (hp_hi : p < 2 * α + 3) :
    ‖genHilbertCLM b p α hp hbp‖ ≤ ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) +
        2 ^ (2 * (α + 2) / p - 1) * ProbabilityTheory.beta (1 - (α + 2) / p) (b + (α + 2) / p) := by
  have hp0 := zero_lt_one.trans hp; have hα' : -1 < α := Fact.out
  refine opNorm_genHilbertCLM_le_beta_add_beta hp hbp (Real.rpow_nonneg zero_le_two _)
    (by rw [sub_pos, div_lt_one hp0]; exact hp_lo) (pos_of_mul_pos_right (by
      rw [show p * (b + (α + 2) / p) = p * (b + 1) - p + (α + 2) by field_simp [hp0.ne']; ring]
      linarith) hp0.le) fun f {s} hs ↦ ?_
  have hs0 := hs.1; have h1s := sub_pos.mpr hs.2; have h2s : 0 < 2 - s := by linarith [hs.2]
  have hbd := sliceCLM_norm_le_betaKernel_mul_of_norm_rpow_le (b := b) hp0 hs f
    (Real.rpow_nonneg (div_nonneg h2s.le hs0.le) (2 * α + 4 - p)) fun z hz ↦
      (Real.rpow_le_rpow_of_nonpos (div_pos hs0 h2s) (div_two_sub_lt_norm_of_mem_sliceImage hs
        hz).le (by linarith [hp_hi, hα'])).trans_eq (by rw [← inv_div, Real.inv_rpow
          (div_nonneg h2s.le hs0.le), ← Real.rpow_neg (div_nonneg h2s.le hs0.le),
          show -(p - 4 - 2 * α) = 2 * α + 4 - p by ring])
  let β : ℝ := 2 * (α + 2) / p - 1; have h2s_le : (2 - s) ^ β ≤ s ^ β + 2 ^ β * (1 - s) ^ β := by
    rw [show 2 - s = s + 2 * (1 - s) by ring]
    exact (Real.rpow_add_le_add_rpow hs0.le (by positivity)
      (by dsimp [β]; rw [sub_nonneg, one_le_div hp0]; linarith [hp_hi])
      (by dsimp [β]; rw [sub_le_iff_le_add, div_le_iff₀ hp0]; linarith)).trans_eq
      (by rw [Real.mul_rpow zero_le_two h1s.le])
  refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (weightedBergmanNorm_nonneg f))
  have hpow : betaKernel b p α s * (((2 - s) / s) ^ (2 * α + 4 - p)) ^ (1 / p) =
      s ^ (-((α + 2) / p)) * (1 - s) ^ (b - (α + 2) / p) * (2 - s) ^ β := by
    rw [← Real.rpow_mul (div_nonneg h2s.le hs0.le), Real.div_rpow h2s.le hs0.le,
      div_eq_mul_inv (b := s ^ _), ← Real.rpow_neg hs0.le, betaKernel_def,
      show s ^ ((α + 2) / p - 1) * (1 - s) ^ (b - (α + 2) / p) *
          ((2 - s) ^ ((2 * α + 4 - p) * (1 / p)) * s ^ (-((2 * α + 4 - p) * (1 / p)))) =
        (s ^ ((α + 2) / p - 1) * s ^ (-((2 * α + 4 - p) * (1 / p)))) *
          (1 - s) ^ (b - (α + 2) / p) * (2 - s) ^ ((2 * α + 4 - p) * (1 / p)) by ring,
      ← Real.rpow_add hs0, show (α + 2) / p - 1 + -((2 * α + 4 - p) * (1 / p)) = -((α + 2) / p) by
        field_simp [hp0.ne']; ring,
      show (2 * α + 4 - p) * (1 / p) = β by dsimp [β]; field_simp [hp0.ne']; ring]
  refine hpow.trans_le ((mul_le_mul_of_nonneg_left h2s_le (mul_nonneg (Real.rpow_nonneg hs0.le _)
    (Real.rpow_nonneg h1s.le _))).trans_eq ?_)
  rw [show s ^ (-((α + 2) / p)) * (1 - s) ^ (b - (α + 2) / p) * (s ^ β + 2 ^ β * (1 - s) ^ β) =
      (s ^ (-((α + 2) / p)) * s ^ β) * (1 - s) ^ (b - (α + 2) / p) +
        2 ^ β * (s ^ (-((α + 2) / p)) * ((1 - s) ^ (b - (α + 2) / p) * (1 - s) ^ β)) by ring,
    ← Real.rpow_add hs0, ← Real.rpow_add h1s, betaKernel_def,
    show -((α + 2) / p) + β = (α + 2) / p - 1 by dsimp [β]; ring,
    show -((α + 2) / p) = 1 - (α + 2) / p - 1 by ring,
    show b - (α + 2) / p + β = b + (α + 2) / p - 1 by dsimp [β]; ring]

private lemma weightedBergmanNorm_sliceCLM_mulMonomial_le_of_lt_thresh (b : ℝ) {p α : ℝ}
    [Fact (1 ≤ p)] [Fact (-1 < α)] (hα : α < 0) (hp : 1 < p) (hbp : α + 2 < p * (b + 1))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (m : ℕ) (hbm : b ≤ (m : ℝ))
    (hp_lt : p < (2 * α + 4) / ((m : ℝ) + 1)) (g : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α (genHilbertSliceCLM b p α hs (mulMonomial p α m g)) ≤
      (s ^ (m - (α + 2) / p) * (1 - s) ^ (b - (α + 2) / p) *
          (2 - s) ^ ((2 * α + 4) / p - ((m : ℝ) + 1))) *
        ((α + 1) * 2 ^ (2 * α + 7 - ((m : ℝ) + 1) * p) / (9 * (((m : ℝ) + 1) * p - 2 * α - 2)) +
          2 ^ (2 * α + 4 - ((m : ℝ) + 1) * p)) ^ (1 / p) * weightedBergmanNorm p α g := by
  have hp0 := zero_lt_one.trans hp; have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hs0 := hs.1; have h1s := sub_pos.mpr hs.2; have h2s : 0 < 2 - s := by linarith [hs.2]
  have hmp_lt : ((m : ℝ) + 1) * p < 2 * α + 4 := by
    rw [mul_comm]; exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hp_lt
  let γ : ℝ := ((m : ℝ) + 1) * p - 4 - 2 * α; have hγ_neg : γ < 0 := by dsimp [γ]; linarith
  have hγ_gt : -2 < γ := by
    have : α + 2 < ((m : ℝ) + 1) * p := hbp.trans_le (by nlinarith [hp0.le, hbm])
    dsimp [γ]; linarith [hα]
  obtain ⟨hφ_int, hφ_eq⟩ := integral_ball_half_norm_rpow hγ_gt
  obtain ⟨hiff, hcov_eq⟩ := sliceImage_pullback_iff hs g γ
  let h := sliceCompOp p α hs g; let S : Set ℂ := ball (0 : ℂ) (1 / 2) \ {0}
  let M₂ : ℝ := 2 ^ (2 * α + 4 - ((m : ℝ) + 1) * p)
  have hh_int : Integrable (fun z : ℂ ↦ ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) diskAreaMeasure :=
    (integrable_weightedDiskAreaMeasure_iff.mp h.integrable_norm_rpow).congr
      (ae_mem_ball_diskAreaMeasure.mono fun _ _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  let dom : ℂ → ℝ := fun z ↦ (16 / 9 * weightedBergmanNorm p α h ^ p) *
    S.indicator (fun w : ℂ ↦ ‖w‖ ^ γ) z + M₂ * (‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α)
  have hF_le_dom : ∫ z : ℂ, ‖sliceAffineMap s z‖ ^ γ * ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α
        ∂diskAreaMeasure ≤ ((2 - s) / s) ^ (2 * α + 4 - ((m : ℝ) + 1) * p) *
      ∫ z, dom z ∂diskAreaMeasure := by
    rw [← integral_const_mul]; refine integral_mono_ae
      (hiff.mp (integrableOn_sliceImage_mulMonomial hs m g))
      (((hφ_int.const_mul _).add (hh_int.const_mul _)).const_mul _)
      ((ae_mem_ball_diskAreaMeasure.and (show ∀ᵐ z ∂diskAreaMeasure, z ≠ (0 : ℂ) from
        ae_iff.mpr <| by simp [diskAreaMeasure_def])).mono fun z ⟨hzB, hz0⟩ ↦ ?_)
    have hz1 := mem_ball_zero_iff.mp hzB; have hzn := norm_pos_iff.mpr hz0
    have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
    have hφ_ge : s / (2 - s) * ‖z‖ ≤ ‖sliceAffineMap s z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(((1 - s : ℝ) : ℂ) * z))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_of_nonneg h1s.le,
        add_comm] at htri
      rw [show sliceAffineMap s z = (((1 - s : ℝ) : ℂ) * z + 1) / ((2 - s : ℝ) : ℂ) by
          dsimp [sliceAffineMap]; rw [sliceImageRadius_def, sliceImageCenter_def]; push_cast; ring,
        norm_div, Complex.norm_of_nonneg h2s.le, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) h2s.le
    have hφ_pow : ‖sliceAffineMap s z‖ ^ γ ≤
        ((2 - s) / s) ^ (2 * α + 4 - ((m : ℝ) + 1) * p) * ‖z‖ ^ γ :=
      ((Real.rpow_le_rpow_of_nonpos (mul_pos (div_pos hs0 h2s) hzn) hφ_ge hγ_neg.le).trans_eq
        (Real.mul_rpow (div_nonneg hs0.le h2s.le) hzn.le)).trans_eq (by
          rw [← inv_div, Real.inv_rpow (div_nonneg h2s.le hs0.le),
            ← Real.rpow_neg (div_nonneg h2s.le hs0.le),
            show -γ = 2 * α + 4 - ((m : ℝ) + 1) * p by dsimp [γ]; ring])
    have hnn := mul_nonneg (Real.rpow_nonneg (norm_nonneg (h z)) p) (Real.rpow_nonneg h1z2.le α)
    have hzdom : ‖z‖ ^ γ * (‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) ≤ dom z := by
      dsimp only [dom]; rcases lt_or_ge ‖z‖ (1 / 2) with hz_half | hz_half
      · rw [indicator_of_mem (⟨mem_ball_zero_iff.mpr hz_half, hz0⟩ : z ∈ S)]
        have hev := h.norm_eval_le hzB
        rw [mul_right_comm, ← weightedBergmanNorm_def, mul_comm (weightedBergmanNorm p α h)] at hev
        have hev_p := (Real.rpow_le_rpow (norm_nonneg _) hev hp0.le).trans_eq (by
          rw [Real.mul_rpow (Real.rpow_nonneg h1z2.le _) (weightedBergmanNorm_nonneg h),
            ← Real.rpow_mul h1z2.le, neg_mul, div_mul_cancel₀ _ hp0.ne'])
        have h16_9 : (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) ≤ 16 / 9 :=
          (Real.rpow_le_rpow_of_nonpos (x := 3 / 4) (by norm_num) (by nlinarith)
            (by norm_num)).trans_eq (by
              rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num)
        have hhz := ((mul_le_mul_of_nonneg_right hev_p (Real.rpow_nonneg h1z2.le α)).trans_eq (by
          rw [mul_right_comm, ← Real.rpow_add h1z2, show -(α + 2) + α = (-2 : ℝ) by ring])).trans
          (mul_le_mul_of_nonneg_right h16_9 (Real.rpow_nonneg (weightedBergmanNorm_nonneg h) p))
        linarith [mul_le_mul_of_nonneg_left hhz (Real.rpow_nonneg hzn.le γ), mul_nonneg
          (Real.rpow_nonneg zero_le_two (2 * α + 4 - ((m : ℝ) + 1) * p)) hnn]
      · rw [indicator_of_notMem fun hzS : z ∈ S ↦
          not_lt.mpr hz_half (mem_ball_zero_iff.mp hzS.1), mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_nonpos (by norm_num) hz_half
          hγ_neg.le).trans_eq (by rw [one_div, Real.inv_rpow zero_le_two,
            ← Real.rpow_neg zero_le_two, show -γ = 2 * α + 4 - ((m : ℝ) + 1) * p by
              dsimp [γ]; ring])) hnn
    dsimp only; rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hφ_pow hnn).trans
      ((mul_le_mul_of_nonneg_left hzdom (by positivity)).trans_eq' (by ring))
  have hdom_eval : ∫ z, dom z ∂diskAreaMeasure =
      (2 ^ (2 * α + 7 - ((m : ℝ) + 1) * p) / (9 * (((m : ℝ) + 1) * p - 2 * α - 2)) +
        M₂ * (α + 1)⁻¹) * weightedBergmanNorm p α h ^ p := by
    dsimp only [dom]; rw [integral_add (hφ_int.const_mul _) (hh_int.const_mul _),
      integral_const_mul, integral_const_mul, hφ_eq,
      ← DiskWeightedBergmanSpace.norm_rpow_eq_integral_diskAreaMeasure,
      show ‖h‖ ^ p = (α + 1)⁻¹ * weightedBergmanNorm p α h ^ p by
        rw [weightedBergmanNorm_rpow_eq_integral, ← DiskWeightedBergmanSpace.norm_rpow_eq_integral,
          inv_mul_cancel_left₀ hα1.ne']]
    have h16 : (16 : ℝ) / 9 * (2 ^ (-γ - 1) / (γ + 2)) =
        2 ^ (2 * α + 7 - ((m : ℝ) + 1) * p) / (9 * (((m : ℝ) + 1) * p - 2 * α - 2)) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, div_mul_div_comm, ← Real.rpow_add two_pos,
        show 4 + (-γ - 1) = 2 * α + 7 - ((m : ℝ) + 1) * p by dsimp [γ]; ring,
        show γ + 2 = ((m : ℝ) + 1) * p - 2 * α - 2 by dsimp [γ]; ring]
    linear_combination weightedBergmanNorm p α h ^ p * h16
  let C₀ : ℝ := (α + 1) * 2 ^ (2 * α + 7 - ((m : ℝ) + 1) * p) /
    (9 * (((m : ℝ) + 1) * p - 2 * α - 2)) + 2 ^ (2 * α + 4 - ((m : ℝ) + 1) * p)
  have hC₀_nn : 0 ≤ C₀ := by
    have : 0 < ((m : ℝ) + 1) * p - 2 * α - 2 := by dsimp [γ] at hγ_gt; linarith
    dsimp [C₀]; positivity
  let W₀ : ℝ := s ^ (m - (α + 2) / p) * (1 - s) ^ (b - (α + 2) / p) *
    (2 - s) ^ ((2 * α + 4) / p - ((m : ℝ) + 1)); have hW₀_nn : 0 ≤ W₀ := by positivity
  refine (Real.rpow_le_rpow_iff (weightedBergmanNorm_nonneg _) (mul_nonneg (mul_nonneg hW₀_nn
    (Real.rpow_nonneg hC₀_nn _)) (weightedBergmanNorm_nonneg g)) hp0).mp ?_
  have hW₀_p : W₀ ^ p = (s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α))⁻¹ *
      ((2 - s) / s) ^ (2 * α + 4 - ((m : ℝ) + 1) * p) := by
    dsimp [W₀]; rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hs0.le _)
      (Real.rpow_nonneg h1s.le _)) (Real.rpow_nonneg h2s.le _), Real.mul_rpow
      (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg h1s.le _), ← Real.rpow_mul hs0.le,
      ← Real.rpow_mul h1s.le, ← Real.rpow_mul h2s.le, mul_inv, ← Real.rpow_neg hs0.le,
      ← Real.rpow_neg h1s.le, Real.div_rpow h2s.le hs0.le, div_eq_mul_inv (b := s ^ _),
      ← Real.rpow_neg hs0.le, show (m - (α + 2) / p) * p =
        -(p - 2 - α) + -(2 * α + 4 - ((m : ℝ) + 1) * p) by field_simp [hp0.ne']; ring,
      show (b - (α + 2) / p) * p = -(2 - p * b + α) by field_simp [hp0.ne']; ring,
      show ((2 * α + 4) / p - ((m : ℝ) + 1)) * p = 2 * α + 4 - ((m : ℝ) + 1) * p by
        field_simp [hp0.ne'], Real.rpow_add hs0]; ring
  rw [weightedBergmanNorm_rpow_sliceCLM_mulMonomial_eq b hs m g, hcov_eq,
    Real.mul_rpow (mul_nonneg hW₀_nn (Real.rpow_nonneg hC₀_nn _)) (weightedBergmanNorm_nonneg g),
    Real.mul_rpow hW₀_nn (Real.rpow_nonneg hC₀_nn _), ← Real.rpow_mul hC₀_nn,
    one_div_mul_cancel hp0.ne', Real.rpow_one, hW₀_p]
  refine ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF_le_dom
    (Real.rpow_nonneg (sliceImageRadius_pos hs).le _)) (by positivity)).trans_eq ?_).trans
    (mul_le_mul_of_nonneg_left (sliceCompOp_norm_rpow_le hs g) (mul_nonneg (by positivity) hC₀_nn))
  rw [hdom_eval]; dsimp only [C₀, M₂, h]; field_simp [hα1.ne']

/-- **Upper bound in regime (iv), first subcase (sharp remainder bound)**: for `-1 < α < 0`,
`0 < b`, `1 < p ≤ α + 2`, `α + 2 < p * (b + 1)`, and `p < (2 * α + 4) / (⌈b⌉₊ + 1)`, bounds
`‖genHilbertCLM b p α hp hbp‖` with `9 * (((⌈b⌉₊ : ℝ) + 1) * p - 2 * α - 2)` in both remainders. -/
theorem norm_genHilbertCLM_le_neg_alpha_sum_add_rem_sharp {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : α < 0) (hb : 0 < b) (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (hp_le : p ≤ α + 2)
    (hp_lt : p < (2 * α + 4) / ((⌈b⌉₊ : ℝ) + 1)) :
    ‖genHilbertCLM b p α hp hbp‖ ≤ (∑ n ∈ Finset.range ⌈b⌉₊,
        ((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) ^ (-(1 / p)) *
          ∫ s in (0 : ℝ)..1, s ^ n * (1 - s) ^ b * ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2)
            (p * ((n : ℝ) + 1) / 2) (α + 2) ((1 - s) ^ 2) ^ (1 / p)) +
      ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) * ((α + 1) *
        2 ^ (4 * α + 11 - 2 * ((⌈b⌉₊ : ℝ) + 1) * p) / (9 * (((⌈b⌉₊ : ℝ) + 1) * p - 2 * α - 2)) +
          2 ^ (4 * α + 8 - 2 * ((⌈b⌉₊ : ℝ) + 1) * p)) ^ (1 / p) *
        ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ ⌈b⌉₊ +
      ProbabilityTheory.beta ((⌈b⌉₊ : ℝ) + 1 - (α + 2) / p) (b + (α + 2) / p - (⌈b⌉₊ : ℝ)) *
        ((α + 1) * 2 ^ (6 * α + 15 - 3 * ((⌈b⌉₊ : ℝ) + 1) * p) /
          (9 * (((⌈b⌉₊ : ℝ) + 1) * p - 2 * α - 2)) + 2 ^ (6 * α + 12 - 3 * ((⌈b⌉₊ : ℝ) + 1) * p)) ^
        (1 / p) * ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ ⌈b⌉₊ := by
  have hp0 := zero_lt_one.trans hp; have hα' : -1 < α := Fact.out
  let m : ℕ := ⌈b⌉₊; have hbm : b ≤ (m : ℝ) := Nat.le_ceil b; have hα1 : 0 < α + 1 := by linarith
  have hu_pos : 0 < (m : ℝ) + 1 - (α + 2) / p := by
    rw [sub_pos, div_lt_iff₀ hp0]; nlinarith [hbp, hbm, hp0]
  have hv_pos : 0 < b + (α + 2) / p - (m : ℝ) := by
    have := (one_le_div hp0).mpr hp_le; linarith [Nat.ceil_lt_add_one hb.le]
  let D : ℝ := 9 * (((m : ℝ) + 1) * p - 2 * α - 2); have hD_pos : 0 < D := by
    have : α + 2 < ((m : ℝ) + 1) * p := hbp.trans_le (by nlinarith [hp0.le, hbm])
    dsimp [D]; linarith
  let C₁ : ℝ := (α + 1) * 2 ^ (4 * α + 11 - 2 * ((m : ℝ) + 1) * p) / D +
    2 ^ (4 * α + 8 - 2 * ((m : ℝ) + 1) * p)
  let C₂ : ℝ := (α + 1) * 2 ^ (6 * α + 15 - 3 * ((m : ℝ) + 1) * p) / D +
    2 ^ (6 * α + 12 - 3 * ((m : ℝ) + 1) * p)
  let R₁ : ℝ := C₁ ^ (1 / p) * ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ m
  let R₂ : ℝ := C₂ ^ (1 / p) * ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ m
  let remK : ℝ → ℝ := fun s ↦ betaKernel b p α s * R₁ +
    s ^ (((m : ℝ) + 1 - (α + 2) / p) - 1) * (1 - s) ^ ((b + (α + 2) / p - (m : ℝ)) - 1) * R₂
  obtain ⟨hI₂0, hI₂e⟩ := integrableOn_Ioo_rpow_sub_one_nw hu_pos hv_pos
  have hI₁ := (integrableOn_Ioo_betaKernel hα' hp0 hbp).mul_const R₁; have hI₂ := hI₂0.mul_const R₂
  have hrem_eq : ∫ s in Ioo (0 : ℝ) 1, remK s =
      ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) * R₁ +
        ProbabilityTheory.beta ((m : ℝ) + 1 - (α + 2) / p) (b + (α + 2) / p - (m : ℝ)) * R₂ := by
    dsimp only [remK]; rw [integral_add hI₁ hI₂, integral_mul_const, integral_mul_const,
      integral_Ioo_betaKernel_eq_nw hα' hp0 hbp, hI₂e]
  refine (opNorm_genHilbertCLM_le_taylorSum_add hb hp hbp remK (hI₁.add hI₂)
    (fun s hs ↦ add_nonneg (mul_nonneg (betaKernel_nonneg b p α hs.1.le hs.2.le)
      (by dsimp [R₁, C₁]; positivity)) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _)
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)) (by dsimp [R₂, C₂]; positivity))) hrem_eq
    fun f {s} hs ↦ ?_).trans_eq (by dsimp only [R₁, R₂, C₁, C₂, D, m]; ring)
  have hs0 := hs.1; have h1s := sub_pos.mpr hs.2; have h2s : 0 < 2 - s := by linarith [hs.2]
  let C₀ : ℝ := (α + 1) * 2 ^ (2 * α + 7 - ((m : ℝ) + 1) * p) / D +
    2 ^ (2 * α + 4 - ((m : ℝ) + 1) * p); have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let δ : ℝ := (2 * α + 4) / p - ((m : ℝ) + 1); have hδ_pos : 0 < δ := by
    dsimp [δ]; rw [sub_pos, lt_div_iff₀ hp0, mul_comm,
      ← lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]; exact hp_lt
  have h2s_sub : (2 - s) ^ δ ≤ 2 ^ δ * s ^ δ + 2 ^ (2 * δ) * (1 - s) ^ δ := by
    rw [show 2 - s = s + 2 * (1 - s) by ring]
    exact (add_rpow_le_two_rpow_mul_add_neg hs0.le (by positivity) hδ_pos.le).trans_eq (by
      rw [Real.mul_rpow zero_le_two h1s.le, mul_add, ← mul_assoc (2 ^ δ) (2 ^ δ),
        ← Real.rpow_add two_pos, ← two_mul])
  have h2C₁ : 2 ^ δ * C₀ ^ (1 / p) = C₁ ^ (1 / p) := by
    rw [show δ = (2 * α + 4 - ((m : ℝ) + 1) * p) / p by dsimp [δ]; field_simp [hp0.ne']]
    refine (two_rpow_mul_bracket_rpow (d := D) hα1.le hD_pos).trans ?_; dsimp [C₁]
    rw [show 2 * α + 4 - ((m : ℝ) + 1) * p + (2 * α + 7 - ((m : ℝ) + 1) * p) =
        4 * α + 11 - 2 * ((m : ℝ) + 1) * p by ring,
      show 2 * α + 4 - ((m : ℝ) + 1) * p + (2 * α + 4 - ((m : ℝ) + 1) * p) =
        4 * α + 8 - 2 * ((m : ℝ) + 1) * p by ring]
  have h2C₂ : 2 ^ (2 * δ) * C₀ ^ (1 / p) = C₂ ^ (1 / p) := by
    rw [show 2 * δ = (4 * α + 8 - 2 * ((m : ℝ) + 1) * p) / p by
      dsimp [δ]; field_simp [hp0.ne']; ring]
    refine (two_rpow_mul_bracket_rpow (d := D) hα1.le hD_pos).trans ?_; dsimp [C₂]
    rw [show 4 * α + 8 - 2 * ((m : ℝ) + 1) * p + (2 * α + 7 - ((m : ℝ) + 1) * p) =
        6 * α + 15 - 3 * ((m : ℝ) + 1) * p by ring,
      show 4 * α + 8 - 2 * ((m : ℝ) + 1) * p + (2 * α + 4 - ((m : ℝ) + 1) * p) =
        6 * α + 12 - 3 * ((m : ℝ) + 1) * p by ring]
  have hker_le : s ^ (m - (α + 2) / p) * (1 - s) ^ (b - (α + 2) / p) * (2 - s) ^ δ *
        C₀ ^ (1 / p) ≤ betaKernel b p α s * C₁ ^ (1 / p) +
      s ^ (((m : ℝ) + 1 - (α + 2) / p) - 1) * (1 - s) ^ ((b + (α + 2) / p - (m : ℝ)) - 1) *
        C₂ ^ (1 / p) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2s_sub (by positivity))
      (Real.rpow_nonneg hC₀_nn _)).trans_eq ?_
    rw [show s ^ (m - (α + 2) / p) * (1 - s) ^ (b - (α + 2) / p) *
          (2 ^ δ * s ^ δ + 2 ^ (2 * δ) * (1 - s) ^ δ) * C₀ ^ (1 / p) =
        (s ^ (m - (α + 2) / p) * s ^ δ) * (1 - s) ^ (b - (α + 2) / p) * (2 ^ δ * C₀ ^ (1 / p)) +
          s ^ (m - (α + 2) / p) * ((1 - s) ^ (b - (α + 2) / p) * (1 - s) ^ δ) *
          (2 ^ (2 * δ) * C₀ ^ (1 / p)) by ring,
      ← Real.rpow_add hs0, ← Real.rpow_add h1s, h2C₁, h2C₂, betaKernel_def,
      show (m : ℝ) - (α + 2) / p + δ = (α + 2) / p - 1 by dsimp [δ]; ring,
      show (m : ℝ) - (α + 2) / p = (m : ℝ) + 1 - (α + 2) / p - 1 by ring,
      show b - (α + 2) / p + δ = b + (α + 2) / p - (m : ℝ) - 1 by dsimp [δ]; ring]
  have h2 : weightedBergmanNorm p α (genHilbertSliceCLM b p α hs (mulMonomial p α m
        ((DiskWeightedBergmanSpace.backwardShift p α)^[m] f))) ≤
      s ^ (m - (α + 2) / p) * (1 - s) ^ (b - (α + 2) / p) * (2 - s) ^ δ * C₀ ^ (1 / p) *
        ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ m * weightedBergmanNorm p α f :=
    ((weightedBergmanNorm_sliceCLM_mulMonomial_le_of_lt_thresh b hα hp hbp hs m hbm hp_lt
      ((DiskWeightedBergmanSpace.backwardShift p α)^[m] f)).trans
      (mul_le_mul_of_nonneg_left (weightedBergmanNorm_iterate_backwardShift_le m f)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hC₀_nn _)))).trans_eq
      (by dsimp [C₀, D, δ]; ring)
  exact (h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hker_le
    (pow_nonneg (norm_nonneg _) m)) (weightedBergmanNorm_nonneg f))).trans_eq
    (by dsimp [remK, R₁, R₂]; ring)

/-- **Upper bound in regime (iv), first subcase (relaxed third-term denominator)**: for
`-1 < α < 0`, `0 < b`, `1 < p ≤ α + 2`, `α + 2 < p * (b + 1)`, and `p < (2 * α + 4) / (⌈b⌉₊ + 1)`,
follows from `norm_genHilbertCLM_le_neg_alpha_sum_add_rem_sharp` via `⌈b⌉₊ + 1 ≤ (⌈b⌉₊ + 1) * p`. -/
theorem norm_genHilbertCLM_le_neg_alpha_sum_add_rem {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : α < 0) (hb : 0 < b) (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (hp_le : p ≤ α + 2)
    (hp_lt : p < (2 * α + 4) / ((⌈b⌉₊ : ℝ) + 1)) :
    ‖genHilbertCLM b p α hp hbp‖ ≤ (∑ n ∈ Finset.range ⌈b⌉₊,
        ((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) ^ (-(1 / p)) *
          ∫ s in (0 : ℝ)..1, s ^ n * (1 - s) ^ b * ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2)
            (p * ((n : ℝ) + 1) / 2) (α + 2) ((1 - s) ^ 2) ^ (1 / p)) +
      ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) * ((α + 1) *
        2 ^ (4 * α + 11 - 2 * ((⌈b⌉₊ : ℝ) + 1) * p) / (9 * (((⌈b⌉₊ : ℝ) + 1) * p - 2 * α - 2)) +
          2 ^ (4 * α + 8 - 2 * ((⌈b⌉₊ : ℝ) + 1) * p)) ^ (1 / p) *
        ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ ⌈b⌉₊ +
      ProbabilityTheory.beta ((⌈b⌉₊ : ℝ) + 1 - (α + 2) / p) (b + (α + 2) / p - (⌈b⌉₊ : ℝ)) *
        ((α + 1) * 2 ^ (6 * α + 15 - 3 * ((⌈b⌉₊ : ℝ) + 1) * p) /
          (9 * ((⌈b⌉₊ : ℝ) + 1 - 2 * α - 2)) + 2 ^ (6 * α + 12 - 3 * ((⌈b⌉₊ : ℝ) + 1) * p)) ^
        (1 / p) * ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ ⌈b⌉₊ := by
  have hp0 := zero_lt_one.trans hp; have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hm1 : (1 : ℝ) ≤ (⌈b⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hb
  have hd_lo : 0 < 9 * ((⌈b⌉₊ : ℝ) + 1 - 2 * α - 2) := by linarith
  have hd_le : 9 * ((⌈b⌉₊ : ℝ) + 1 - 2 * α - 2) ≤
    9 * (((⌈b⌉₊ : ℝ) + 1) * p - 2 * α - 2) := by nlinarith
  have hnum_nn : 0 ≤ (α + 1) * 2 ^ (6 * α + 15 - 3 * ((⌈b⌉₊ : ℝ) + 1) * p) := by positivity
  have hbr_le := Real.rpow_le_rpow (add_nonneg (div_nonneg hnum_nn (hd_lo.trans_le hd_le).le)
    (Real.rpow_nonneg zero_le_two _)) (add_le_add (div_le_div_of_nonneg_left hnum_nn hd_lo hd_le)
      (le_rfl : (2 : ℝ) ^ (6 * α + 12 - 3 * ((⌈b⌉₊ : ℝ) + 1) * p) ≤ _)) (one_div_pos.mpr hp0).le
  have hbeta_nn : 0 ≤ ProbabilityTheory.beta ((⌈b⌉₊ : ℝ) + 1 - (α + 2) / p)
      (b + (α + 2) / p - (⌈b⌉₊ : ℝ)) :=
    (ProbabilityTheory.beta_pos (by rw [sub_pos, div_lt_iff₀ hp0]; nlinarith [Nat.le_ceil b])
      (by have := (one_le_div hp0).mpr hp_le; linarith [Nat.ceil_lt_add_one hb.le])).le
  exact (norm_genHilbertCLM_le_neg_alpha_sum_add_rem_sharp hα hb hp hbp hp_le hp_lt).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr_le hbeta_nn)
      (pow_nonneg (norm_nonneg _) _)) _)

/-- **Upper bound in regime (iv), second subcase**: for `-1 < α`, `0 < b`, `1 < p`,
`α + 2 < p * (b + 1)`, and `(2 * α + 4) / (⌈b⌉₊ + 1) ≤ p`, bounds `‖genHilbertCLM b p α hp hbp‖`
by the `⌈b⌉₊`-term hypergeometric Taylor sum plus
`B((α + 2) / p, b + 1 - (α + 2) / p) * ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ ⌈b⌉₊`. -/
theorem norm_genHilbertCLM_le_neg_alpha_sum_add_backwardShift {b p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hb : 0 < b) (hp : 1 < p) (hbp : α + 2 < p * (b + 1))
    (hp_ge : (2 * α + 4) / ((⌈b⌉₊ : ℝ) + 1) ≤ p) :
    ‖genHilbertCLM b p α hp hbp‖ ≤ (∑ n ∈ Finset.range ⌈b⌉₊,
        ((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) ^ (-(1 / p)) *
          ∫ s in (0 : ℝ)..1, s ^ n * (1 - s) ^ b * ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2)
            (p * ((n : ℝ) + 1) / 2) (α + 2) ((1 - s) ^ 2) ^ (1 / p)) +
      ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) *
        ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ ⌈b⌉₊ := by
  have hp0 := zero_lt_one.trans hp; have hα' : -1 < α := Fact.out
  let m : ℕ := ⌈b⌉₊; let R : ℝ := ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ m
  have hm_exp_nn : 0 ≤ ((m : ℝ) + 1) * p - 4 - 2 * α := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hp_ge; nlinarith
  refine opNorm_genHilbertCLM_le_taylorSum_add hb hp hbp (fun s ↦ betaKernel b p α s * R)
    ((integrableOn_Ioo_betaKernel hα' hp0 hbp).mul_const R)
    (fun s hs ↦ mul_nonneg (betaKernel_nonneg b p α hs.1.le hs.2.le) (pow_nonneg (norm_nonneg _) _))
    (by rw [integral_mul_const, integral_Ioo_betaKernel_eq_nw hα' hp0 hbp]) fun f {s} hs ↦ ?_
  have h1 := sliceCLM_mulMonomial_norm_le_of_norm_rpow_le (b := b) hp0 hs m
    ((DiskWeightedBergmanSpace.backwardShift p α)^[m] f) zero_le_one fun w hw ↦ Real.rpow_le_one
      ((div_pos hs.1 (by linarith [hs.2])).trans (div_two_sub_lt_norm_of_mem_sliceImage hs hw)).le
      (mem_ball_zero_iff.mp (mem_ball_zero_of_mem_sliceImage hs hw)).le hm_exp_nn
  rw [Real.one_rpow, mul_one] at h1
  exact (h1.trans (mul_le_mul_of_nonneg_left (weightedBergmanNorm_iterate_backwardShift_le m f)
    (betaKernel_nonneg b p α hs.1.le hs.2.le))).trans_eq (by dsimp [R]; ring)

/-! ### 4. Exact Operator Norm for $-1 < \alpha < 0$ and $2(\alpha + 2) \le p$ -/

/-- **Exact operator norm for $2(\alpha + 2) \le p$**: for `-1 < α` (in particular `-1 < α < 0`),
`0 ≤ b`, `1 < p`, and `2 * (α + 2) ≤ p`,
`‖genHilbertCLM b p α hp _‖ = ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p)`. -/
theorem norm_genHilbertCLM_eq_beta_of_neg_alpha_two_mul_le {b p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hb : 0 ≤ b) (hp : 1 < p) (hpα : 2 * (α + 2) ≤ p) :
    ‖genHilbertCLM b p α hp (by
      have : -1 < α := Fact.out
      have : 0 < α + 2 := by linarith
      exact lt_of_lt_of_le (by linarith) (hpα.trans (by nlinarith)))‖ =
      ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) :=
  le_antisymm (norm_genHilbertCLM_le_of_neg_alpha_two_mul_le hp _ hpα)
    (beta_le_norm_genHilbertCLM b p α hb hp _)

end Papers.arxiv_2609_04833
end
