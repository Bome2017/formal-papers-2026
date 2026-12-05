module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raúl Fierro, Gastón Vergara-Hermosilla,
   "Remarks on a Liouville-type theorem by Chae and Wolf for stationary Navier-Stokes
   equations", arXiv:2609.06013v1, https://arxiv.org/abs/2609.06013. Original paper copyright
   (c) 2026 Raúl Fierro, Gaston Vergara-Hermosilla, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.StationaryNavierStokes
public import Papers.arxiv_2609_06013.AnnulusDecay
public import Papers.arxiv_2609_06013.SolenoidalCutoff

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Weak Energy Identities and Shell $L^2$–$L^3$ Estimates

This module establishes the foundational Hilbert–Schmidt, shell $L^2$–$L^3$ Jensen, and weak
integration-by-parts identities underlying the local Caccioppoli energy inequality
`\eqref{estimate.base}` in Section 3 of Fierro and Vergara-Hermosilla (`arXiv:2609.06013v1`):

1. The Hilbert–Schmidt matrix inner product `hsInner` on $\mathcal{L}(\mathbb{R}^3, \mathbb{R}^3)$
   satisfying $\|A\|_{\mathrm{op}}^2 \le \langle A, A \rangle_{\mathrm{HS}}$ and
   $|\langle A, B \rangle_{\mathrm{HS}}| \le 9 \|A\|_{\mathrm{op}} \|B\|_{\mathrm{op}}$,
   together with $L^2$ Cauchy–Schwarz `abs_integral_mul_le_sqrt` and $(3, 3/2)$ Young inequality
   `young_cube_three_halves`.
2. Jensen's $L^2$–$L^3$ shell inequality on $A_R$ and the resulting $I_1(v, R) + I_2(v, R)$
   remainder bounds for $R^{-2} \int_{A_R} \|v\|^2\,dx$ and
   $R^{-1} (\int_{A_R} \|v\|^2\,dx)^{1/2}$ when $R \ge 1$.
3. Weak integration by parts identifying the cutoff viscous cross-term
   $\int \langle D v, D\zeta_R \otimes v \rangle_{\mathrm{HS}}\,dx =
   -\frac{1}{2} \int \Delta\zeta_R \|v\|^2\,dx$.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_06013.hsInner`, `Papers.arxiv_2609_06013.norm_sq_le_hsInner_self`,
  `Papers.arxiv_2609_06013.abs_hsInner_le`: Hilbert–Schmidt pairing and operator-norm bounds.
* `Papers.arxiv_2609_06013.abs_integral_mul_le_sqrt`,
  `Papers.arxiv_2609_06013.young_cube_three_halves`: $L^2$ Cauchy–Schwarz and $(3, 3/2)$ Young
  inequalities.
* `Papers.arxiv_2609_06013.annulusAR_integral_norm_sq_le`,
  `Papers.arxiv_2609_06013.rpow_neg_two_mul_annulusAR_sq_le`,
  `Papers.arxiv_2609_06013.rpow_neg_one_mul_sqrt_annulusAR_sq_le`: shell $L^2$–$L^3$ Jensen
  estimate and remainder bounds by $I_1$ and $I_2$.
* `Papers.arxiv_2609_06013.integral_hsInner_fderiv_smulRight_radialCutoff`: weak integration by
  parts for the cutoff Laplacian term.

## Source correspondence

* `v1.tex` (`arXiv:2609.06013v1`), Section 3 (lines 535–550):
  weak energy integration-by-parts identity and $L^2$–$L^3$ shell remainder bounds for
  `\eqref{estimate.base}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06013

open ContinuousLinearMap InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal

/-! ### 1. Hilbert–Schmidt Pairing, Cauchy–Schwarz, and Young Helpers -/

/-- Hilbert–Schmidt Frobenius inner product $\sum_{i,j=0}^2 (A e_j)_i (B e_j)_i$ on
$\mathcal{L}(\mathbb{R}^3, \mathbb{R}^3)$. -/
def hsInner (A B : Vec3 →L[ℝ] Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (A (EuclideanSpace.single j 1) i) * (B (EuclideanSpace.single j 1) i)

/-- Pointwise evaluation formula for `hsInner`. -/
theorem hsInner_apply (A B : Vec3 →L[ℝ] Vec3) :
    hsInner A B = ∑ i : Fin 3, ∑ j : Fin 3,
      (A (EuclideanSpace.single j 1) i) * (B (EuclideanSpace.single j 1) i) := by
  rfl

/-- Nonnegativity of `hsInner A A`. -/
theorem hsInner_self_nonneg (A : Vec3 →L[ℝ] Vec3) : 0 ≤ hsInner A A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Right-linearity under addition for `hsInner`. -/
theorem hsInner_add_right (A B₁ B₂ : Vec3 →L[ℝ] Vec3) :
    hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by
  simp only [hsInner, add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right-linearity under subtraction for `hsInner`. -/
theorem hsInner_sub_right (A B₁ B₂ : Vec3 →L[ℝ] Vec3) :
    hsInner A (B₁ - B₂) = hsInner A B₁ - hsInner A B₂ := by
  simp only [hsInner, sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Right-linearity under scalar multiplication for `hsInner`. -/
theorem hsInner_smul_right (c : ℝ) (A B : Vec3 →L[ℝ] Vec3) :
    hsInner A (c • B) = c * hsInner A B := by
  simp only [hsInner, smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- Evaluation of `hsInner A (L.smulRight w)`. -/
theorem hsInner_smulRight (A : Vec3 →L[ℝ] Vec3) (L : Vec3 →L[ℝ] ℝ) (w : Vec3) :
    hsInner A (L.smulRight w) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        A (EuclideanSpace.single j 1) i * (L (EuclideanSpace.single j 1) * w i) := by
  simp only [hsInner, smulRight_apply, PiLp.smul_apply, smul_eq_mul]

/-- Operator-norm domination $\|A\|^2 \le \langle A, A \rangle_{\mathrm{HS}}$. -/
theorem norm_sq_le_hsInner_self (A : Vec3 →L[ℝ] Vec3) :
    ‖A‖ ^ 2 ≤ hsInner A A := by
  have hle : ‖A‖ ≤ Real.sqrt (hsInner A A) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg (A w)), ← Real.sqrt_sq (norm_nonneg w),
      ← Real.sqrt_mul (hsInner_self_nonneg A)]
    refine Real.sqrt_le_sqrt ?_
    have hw_rep : w = ∑ j : Fin 3, (w j) • EuclideanSpace.single j (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w).symm
    have hcoord : ∀ i : Fin 3, ‖A w i‖ ^ 2 ≤
        (∑ j : Fin 3, A (EuclideanSpace.single j 1) i * A (EuclideanSpace.single j 1) i) *
          ‖w‖ ^ 2 := by
      intro i
      have hi : A w i = ∑ j : Fin 3, A (EuclideanSpace.single j 1) i * w j := by
        conv_lhs => rw [hw_rep, map_sum]
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
      rw [Real.norm_eq_abs, sq_abs, hi]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
        (fun j ↦ A (EuclideanSpace.single j 1) i) (fun j ↦ w j)
      simpa only [← sq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hcs
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 3, ‖A w i‖ ^ 2
        ≤ ∑ i : Fin 3,
            (∑ j : Fin 3, A (EuclideanSpace.single j 1) i * A (EuclideanSpace.single j 1) i) *
              ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = hsInner A A * ‖w‖ ^ 2 := by rw [← Finset.sum_mul]; rfl
  simpa only [Real.sq_sqrt (hsInner_self_nonneg A)] using
    pow_le_pow_left₀ (norm_nonneg A) hle 2

/-- Hilbert–Schmidt upper bound $|\langle A, B \rangle_{\mathrm{HS}}| \le 9 \|A\| \|B\|$. -/
theorem abs_hsInner_le (A B : Vec3 →L[ℝ] Vec3) :
    |hsInner A B| ≤ 9 * ‖A‖ * ‖B‖ := by
  have he_norm : ∀ j : Fin 3, ‖(EuclideanSpace.single j (1 : ℝ) : Vec3)‖ = 1 := fun j ↦ by simp
  have hterm : ∀ i j : Fin 3,
      |A (EuclideanSpace.single j 1) i * B (EuclideanSpace.single j 1) i| ≤ ‖A‖ * ‖B‖ := by
    intro i j
    have ha : |A (EuclideanSpace.single j 1) i| ≤ ‖A‖ := by
      calc |A (EuclideanSpace.single j 1) i|
          = ‖A (EuclideanSpace.single j 1) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖A (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ i
        _ ≤ ‖A‖ * ‖(EuclideanSpace.single j (1 : ℝ) : Vec3)‖ := A.le_opNorm _
        _ = ‖A‖ := by rw [he_norm j, mul_one]
    have hb : |B (EuclideanSpace.single j 1) i| ≤ ‖B‖ := by
      calc |B (EuclideanSpace.single j 1) i|
          = ‖B (EuclideanSpace.single j 1) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖B (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ i
        _ ≤ ‖B‖ * ‖(EuclideanSpace.single j (1 : ℝ) : Vec3)‖ := B.le_opNorm _
        _ = ‖B‖ := by rw [he_norm j, mul_one]
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg A)
  calc |hsInner A B|
      ≤ ∑ i : Fin 3, |∑ j : Fin 3, A (EuclideanSpace.single j 1) i *
          B (EuclideanSpace.single j 1) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |A (EuclideanSpace.single j 1) i *
          B (EuclideanSpace.single j 1) i| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖A‖ * ‖B‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = 9 * ‖A‖ * ‖B‖ := by simp; ring

/-- $L^2$ Cauchy–Schwarz inequality $|\int f g\,d\mu| \le \|f\|_{L^2(\mu)} \|g\|_{L^2(\mu)}$. -/
theorem abs_integral_mul_le_sqrt {μ : Measure Vec3} {f g : Vec3 → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf hg
  have hf_nn : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : |∫ x, f x * g x ∂μ| ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
    simpa only [sq_abs] using hcs
  rw [← Real.sqrt_mul hf_nn]
  exact Real.le_sqrt_of_sq_le hsq

/-- Young's inequality $a b \le a^3 / 3 + (2 / 3) b^{3/2}$ for $a, b \ge 0$. -/
theorem young_cube_three_halves {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ a ^ 3 / 3 + (2 / 3 : ℝ) * b ^ (3 / 2 : ℝ) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (pow_nonneg ha 3) (Real.rpow_nonneg hb (3 / 2))
    (by norm_num)
  have h1 : (a ^ 3) ^ (1 / 3 : ℝ) = a := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul ha]; norm_num
  have h2 : (b ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = b := by
    rw [← Real.rpow_mul hb]; norm_num
  rw [h1, h2] at h
  linarith

/-! ### 2. Shell $L^2$–$L^3$ Jensen Inequality and Remainder Bounds -/

private lemma rpow_le_one_add {u p : ℝ} (hu : 0 ≤ u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    u ^ p ≤ 1 + u := by
  rcases le_or_gt u 1 with hu1 | hu1
  · linarith [Real.rpow_le_one hu hu1 hp0]
  · calc u ^ p ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hp1
      _ = u := Real.rpow_one u
      _ ≤ 1 + u := le_add_of_nonneg_left zero_le_one

private lemma integral_fin3_sum {f : Fin 3 → Vec3 → ℝ}
    (hf : ∀ i, Integrable (f i) volume) :
    ∫ x, (∑ i : Fin 3, f i x) = ∑ i : Fin 3, ∫ x, f i x := by
  have h01 : Integrable (fun x ↦ f 0 x + f 1 x) volume :=
    (show (fun x ↦ f 0 x + f 1 x) = f 0 + f 1 by ext x; simp) ▸ (hf 0).add (hf 1)
  simp only [Fin.sum_univ_three]
  rw [integral_add h01 (hf 2), integral_add (hf 0) (hf 1)]

/-- Jensen $L^2$–$L^3$ bound on dyadic spherical shells: for $v \in \dot{H}^1(\mathbb{R}^3;
\mathbb{R}^3)$ and $R > 0$,
$\int_{A_R} \|v\|^2\,dx \le \mathrm{vol}(A_R)^{1/3} \left(\int_{A_R} \|v\|^3\,dx\right)^{2/3}$. -/
theorem annulusAR_integral_norm_sq_le {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) {R : ℝ} (hR : 0 < R) :
    ∫ x in annulusAR R, ‖v x‖ ^ 2 ≤
      (volume.real (annulusAR R)) ^ (1 / 3 : ℝ) *
        (∫ x in annulusAR R, ‖v x‖ ^ 3) ^ (2 / 3 : ℝ) := by
  let A := annulusAR R
  have hA_pos : 0 < volume.real A := volume_real_annulusAR_pos hR
  have hA0 : volume A ≠ 0 := volume_annulusAR_ne_zero hR
  have hA_top : volume A ≠ ⊤ := volume_annulusAR_ne_top R
  have hmem2 : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) A volume :=
    ((hv.locallyIntegrable_norm_pow (by norm_num) (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) R)).mono_set
      ((annulusAR_subset_ball R).trans Metric.ball_subset_closedBall)
  have hmem3 : IntegrableOn (fun x ↦ ‖v x‖ ^ 3) A volume :=
    ((hv.locallyIntegrable_norm_pow (by norm_num) (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) R)).mono_set
      ((annulusAR_subset_ball R).trans Metric.ball_subset_closedBall)
  have hpt_eq : ∀ x : Vec3, (‖v x‖ ^ 2) ^ (3 / 2 : ℝ) = ‖v x‖ ^ 3 := fun x ↦ by
    rw [← Real.rpow_natCast ‖v x‖ 2, ← Real.rpow_mul (norm_nonneg (v x))]
    have h23 : ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h23, Real.rpow_natCast]
  have hcomp_eq : ((fun u : ℝ ↦ u ^ (3 / 2 : ℝ)) ∘ fun x : Vec3 ↦ ‖v x‖ ^ 2) =
      fun x : Vec3 ↦ ‖v x‖ ^ 3 := funext hpt_eq
  have hjensen : (⨍ x in A, ‖v x‖ ^ 2) ^ (3 / 2 : ℝ) ≤ ⨍ x in A, ‖v x‖ ^ 3 := by
    have h := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).map_set_average_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)) isClosed_Ici hA0 hA_top
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg (‖v x‖)) hmem2 (hcomp_eq ▸ hmem3)
    simpa only [hpt_eq] using h
  have havg2_nn : 0 ≤ ⨍ x in A, ‖v x‖ ^ 2 := by
    rw [MeasureTheory.setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hA_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have havg_le : (⨍ x in A, ‖v x‖ ^ 2) ≤ (⨍ x in A, ‖v x‖ ^ 3) ^ (2 / 3 : ℝ) := by
    calc ⨍ x in A, ‖v x‖ ^ 2
        = ((⨍ x in A, ‖v x‖ ^ 2) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_mul havg2_nn]; norm_num
      _ ≤ (⨍ x in A, ‖v x‖ ^ 3) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg havg2_nn _) hjensen (by norm_num)
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, smul_eq_mul, smul_eq_mul] at havg_le
  have hint3_nn : 0 ≤ ∫ x in A, ‖v x‖ ^ 3 :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
  have hmul := mul_le_mul_of_nonneg_left havg_le hA_pos.le
  have hlhs : volume.real A * ((volume.real A)⁻¹ * ∫ x in A, ‖v x‖ ^ 2) =
      ∫ x in A, ‖v x‖ ^ 2 := by field_simp [hA_pos.ne']
  have hrhs : volume.real A * ((volume.real A)⁻¹ * ∫ x in A, ‖v x‖ ^ 3) ^ (2 / 3 : ℝ) =
      (volume.real A) ^ (1 / 3 : ℝ) * (∫ x in A, ‖v x‖ ^ 3) ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hA_pos.le) hint3_nn, Real.inv_rpow hA_pos.le, ← mul_assoc]
    congr 1
    rw [← Real.rpow_neg hA_pos.le, ← Real.rpow_one_add' hA_pos.le (by norm_num)]
    ring_nf
  rwa [hlhs, hrhs] at hmul

/-- Control of $(R^2)^{-1} \int_{A_R} \|v\|^2\,dx$ by $I_1(v, R) + I_2(v, R)$ for $R \ge 1$. -/
theorem rpow_neg_two_mul_annulusAR_sq_le {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) {R : ℝ} (hR : 1 ≤ R) :
    (R ^ 2)⁻¹ * ∫ x in annulusAR R, ‖v x‖ ^ 2 ≤
      annulusAvgConst ^ (-(1 / 3 : ℝ)) * (termI1 v R + termI2 v R) := by
  have hR_pos : 0 < R := by linarith
  have hC_pos : 0 < annulusAvgConst := annulusAvgConst_pos
  have hvol : (volume.real (annulusAR R)) ^ (1 / 3 : ℝ) =
      annulusAvgConst ^ (-(1 / 3 : ℝ)) * R := by
    rw [volume_real_annulusAR hR_pos,
      Real.mul_rpow (inv_nonneg.mpr hC_pos.le) (pow_nonneg hR_pos.le 3),
      Real.inv_rpow hC_pos.le, ← Real.rpow_neg hC_pos.le, ← Real.rpow_natCast R 3,
      ← Real.rpow_mul hR_pos.le]
    have h3 : ((3 : ℕ) : ℝ) * (1 / 3) = 1 := by norm_num
    rw [h3, Real.rpow_one]
  have hint3_nn : 0 ≤ ∫ x in annulusAR R, ‖v x‖ ^ 3 :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
  have hI1_nn : 0 ≤ termI1 v R := termI1_nonneg v hR_pos.le
  have hpow_term : (R ^ 2)⁻¹ * R * (∫ x in annulusAR R, ‖v x‖ ^ 3) ^ (2 / 3 : ℝ) =
      R ^ (-(1 / 3 : ℝ)) * (termI1 v R) ^ (2 / 3 : ℝ) := by
    rw [termI1_apply, Real.mul_rpow (inv_nonneg.mpr hR_pos.le) hint3_nn,
      Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le]
    have hR2 : (R ^ 2)⁻¹ * R = R ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]; field_simp [hR_pos.ne']
    rw [hR2, ← mul_assoc, ← Real.rpow_add hR_pos]
    congr 2; ring
  have hrpow_le : (termI1 v R) ^ (2 / 3 : ℝ) ≤ 1 + termI1 v R :=
    rpow_le_one_add hI1_nn (by norm_num) (by norm_num)
  have hR_le_sixth : R ^ (-(1 / 3 : ℝ)) ≤ R ^ (-(1 / 6 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hR_le_one : R ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hR (by norm_num : -(1 / 3 : ℝ) ≤ 0)
  have hR_le_I2 : R ^ (-(1 / 3 : ℝ)) ≤ termI2 v R := by
    refine hR_le_sixth.trans ?_
    rw [termI2_apply]
    exact le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg hR_pos.le _)
        (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3))
  calc (R ^ 2)⁻¹ * ∫ x in annulusAR R, ‖v x‖ ^ 2
      ≤ (R ^ 2)⁻¹ * ((volume.real (annulusAR R)) ^ (1 / 3 : ℝ) *
          (∫ x in annulusAR R, ‖v x‖ ^ 3) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (annulusAR_integral_norm_sq_le hv hR_pos) (by positivity)
    _ = annulusAvgConst ^ (-(1 / 3 : ℝ)) *
          ((R ^ 2)⁻¹ * R * (∫ x in annulusAR R, ‖v x‖ ^ 3) ^ (2 / 3 : ℝ)) := by rw [hvol]; ring
    _ = annulusAvgConst ^ (-(1 / 3 : ℝ)) * (R ^ (-(1 / 3 : ℝ)) * (termI1 v R) ^ (2 / 3 : ℝ)) := by
        rw [hpow_term]
    _ ≤ annulusAvgConst ^ (-(1 / 3 : ℝ)) * (R ^ (-(1 / 3 : ℝ)) * (1 + termI1 v R)) := by
        gcongr
    _ = annulusAvgConst ^ (-(1 / 3 : ℝ)) *
          (R ^ (-(1 / 3 : ℝ)) + R ^ (-(1 / 3 : ℝ)) * termI1 v R) := by ring
    _ ≤ annulusAvgConst ^ (-(1 / 3 : ℝ)) * (termI2 v R + 1 * termI1 v R) := by gcongr
    _ = annulusAvgConst ^ (-(1 / 3 : ℝ)) * (termI1 v R + termI2 v R) := by ring

/-- Control of $R^{-1} (\int_{A_R} \|v\|^2\,dx)^{1/2}$ by $I_2(v, R)$ for $R \ge 1$. -/
theorem rpow_neg_one_mul_sqrt_annulusAR_sq_le {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) {R : ℝ} (hR : 1 ≤ R) :
    R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖v x‖ ^ 2) ≤
      annulusAvgConst ^ (-(1 / 6 : ℝ)) * termI2 v R := by
  have hR_pos : 0 < R := by linarith
  have hC_pos : 0 < annulusAvgConst := annulusAvgConst_pos
  have hint3_nn : 0 ≤ ∫ x in annulusAR R, ‖v x‖ ^ 3 :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
  have hI1_nn : 0 ≤ termI1 v R := termI1_nonneg v hR_pos.le
  have hvol_sqrt : Real.sqrt ((volume.real (annulusAR R)) ^ (1 / 3 : ℝ)) =
      annulusAvgConst ^ (-(1 / 6 : ℝ)) * R ^ (1 / 2 : ℝ) := by
    rw [volume_real_annulusAR hR_pos,
      Real.mul_rpow (inv_nonneg.mpr hC_pos.le) (pow_nonneg hR_pos.le 3),
      Real.inv_rpow hC_pos.le, ← Real.rpow_neg hC_pos.le, ← Real.rpow_natCast R 3,
      ← Real.rpow_mul hR_pos.le, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
      Real.sqrt_mul (Real.rpow_nonneg hC_pos.le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hC_pos.le]
    norm_num
  have hpow_sqrt : Real.sqrt ((∫ x in annulusAR R, ‖v x‖ ^ 3) ^ (2 / 3 : ℝ)) =
      (∫ x in annulusAR R, ‖v x‖ ^ 3) ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hint3_nn]; norm_num
  have hR_split : R⁻¹ * R ^ (1 / 2 : ℝ) * (∫ x in annulusAR R, ‖v x‖ ^ 3) ^ (1 / 3 : ℝ) =
      R ^ (-(1 / 6 : ℝ)) * (termI1 v R) ^ (1 / 3 : ℝ) := by
    have hRpow : R⁻¹ * R ^ (1 / 2 : ℝ) = R ^ (-(1 / 6 : ℝ)) * R ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one R, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
      congr 1; norm_num
    rw [termI1_apply, Real.mul_rpow (inv_nonneg.mpr hR_pos.le) hint3_nn,
      Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le, hRpow, mul_assoc]
  have hrpow_le : (termI1 v R) ^ (1 / 3 : ℝ) ≤ 1 + termI1 v R :=
    rpow_le_one_add hI1_nn (by norm_num) (by norm_num)
  have hR_prod : R ^ (-(1 / 6 : ℝ)) * R⁻¹ = R ^ (-(7 / 6 : ℝ)) := by
    rw [← Real.rpow_neg_one R, ← Real.rpow_add hR_pos]; congr 1; ring
  have hsub_ball : annulusAR R ⊆ Metric.ball (0 : Vec3) (2 * R) :=
    (annulusAR_subset_ball R).trans (Metric.ball_subset_ball (by linarith))
  have hint_ball_mem : IntegrableOn (fun x ↦ ‖v x‖ ^ 3) (Metric.ball (0 : Vec3) (2 * R)) volume :=
    ((hv.locallyIntegrable_norm_pow (by norm_num) (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) (2 * R))).mono_set Metric.ball_subset_closedBall
  have hset_mono : ∫ x in annulusAR R, ‖v x‖ ^ 3 ≤
      ∫ x in Metric.ball (0 : Vec3) (2 * R), ‖v x‖ ^ 3 :=
    setIntegral_mono_set hint_ball_mem
      (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3)
      hsub_ball.eventuallySubset
  calc R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖v x‖ ^ 2)
      ≤ R⁻¹ * Real.sqrt ((volume.real (annulusAR R)) ^ (1 / 3 : ℝ) *
          (∫ x in annulusAR R, ‖v x‖ ^ 3) ^ (2 / 3 : ℝ)) := by
        gcongr; exact annulusAR_integral_norm_sq_le hv hR_pos
    _ = annulusAvgConst ^ (-(1 / 6 : ℝ)) *
          (R⁻¹ * R ^ (1 / 2 : ℝ) * (∫ x in annulusAR R, ‖v x‖ ^ 3) ^ (1 / 3 : ℝ)) := by
        rw [Real.sqrt_mul (Real.rpow_nonneg measureReal_nonneg _), hvol_sqrt, hpow_sqrt]; ring
    _ = annulusAvgConst ^ (-(1 / 6 : ℝ)) * (R ^ (-(1 / 6 : ℝ)) * (termI1 v R) ^ (1 / 3 : ℝ)) := by
        rw [hR_split]
    _ ≤ annulusAvgConst ^ (-(1 / 6 : ℝ)) * (R ^ (-(1 / 6 : ℝ)) * (1 + termI1 v R)) := by gcongr
    _ = annulusAvgConst ^ (-(1 / 6 : ℝ)) *
          (R ^ (-(1 / 6 : ℝ)) + R ^ (-(7 / 6 : ℝ)) * ∫ x in annulusAR R, ‖v x‖ ^ 3) := by
        rw [termI1_apply, mul_add, mul_one, ← mul_assoc, hR_prod]
    _ ≤ annulusAvgConst ^ (-(1 / 6 : ℝ)) * termI2 v R := by rw [termI2_apply]; gcongr

/-! ### 3. Weak Integration by Parts for the Cutoff Laplacian Term -/

private lemma holder_ennreal_six_two :
    (6 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ ≤ 1 ∧ (2 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ ≤ 1 ∧
      (6 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
  have h6 : (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) := rfl
  have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := rfl
  have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h6, h2, h1, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num)]
  simp only [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast; norm_num

/-- Weak integration by parts for the cutoff gradient cross-term:
$\int_{\mathbb{R}^3} \langle D v, D\zeta_R \otimes v \rangle_{\mathrm{HS}}\,dx =
-\frac{1}{2} \int_{\mathbb{R}^3} \Delta\zeta_R \|v\|^2\,dx$. -/
theorem integral_hsInner_fderiv_smulRight_radialCutoff
    {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) {R : ℝ} (hR : 0 < R) :
    ∫ x, hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (v x)) =
      -(1 / 2 : ℝ) * ∫ x, Δ (radialCutoff R) x * ‖v x‖ ^ 2 := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  have hv_lp : MemLp v 6 volume := hv.memLp_six
  have hDv_lp : MemLp Dv 2 volume := hv.memLp_weakFDeriv hDv
  let B₁ : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ := innerSL ℝ
  have hψ_weak := hDv.bilin_of_memLp B₁ (p := 6) (p' := 2) (q := 6) (q' := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    holder_ennreal_six_two.1 holder_ennreal_six_two.2.1 holder_ennreal_six_two.2.2 hDv
    (fun K _ _ ↦ hv_lp.restrict K) (fun K _ _ ↦ hDv_lp.restrict K)
    (fun K _ _ ↦ hv_lp.restrict K) (fun K _ _ ↦ hDv_lp.restrict K)
  let e : Fin 3 → Vec3 := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let η : Fin 3 → 𝓓((⊤ : Opens Vec3), ℝ) := fun j ↦
    ⟨fun x ↦ fderiv ℝ (radialCutoff R) x (e j),
      ((contDiff_radialCutoff hR).fderiv_right (by simp)).clm_apply contDiff_const,
      ((hasCompactSupport_radialCutoff hR).fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : Vec3 →L[ℝ] ℝ ↦ L (e j)) (by simp),
      subset_univ _⟩
  have hibp_j : ∀ j : Fin 3,
      ∫ x, lineDeriv ℝ (η j : Vec3 → ℝ) x (e j) * ‖v x‖ ^ 2 =
        -∫ x, (η j : Vec3 → ℝ) x * (2 * ⟪Dv x (e j), v x⟫_ℝ) := by
    intro j
    have hibp :=
      (hψ_weak.hasWeakLineDerivOn (e j)).integral_lineDeriv_smul_eq_neg_integral_smul (η j)
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).symm.trans (hibp.trans ?_)
    · change lineDeriv ℝ (η j : Vec3 → ℝ) x (e j) * (innerSL ℝ (v x) (v x)) =
        lineDeriv ℝ (η j : Vec3 → ℝ) x (e j) * ‖v x‖ ^ 2
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    · congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change (η j : Vec3 → ℝ) x *
          (innerSL ℝ (Dv x (e j)) (v x) + innerSL ℝ (v x) (Dv x (e j))) =
        (η j : Vec3 → ℝ) x * (2 * ⟪Dv x (e j), v x⟫_ℝ)
      rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm (v x)]; ring
  have h_lap_pt : ∀ x : Vec3,
      ∑ j : Fin 3, lineDeriv ℝ (η j : Vec3 → ℝ) x (e j) = Δ (radialCutoff R) x := by
    intro x
    have hD_diff : DifferentiableAt ℝ (fderiv ℝ (radialCutoff R)) x :=
      ((contDiff_radialCutoff hR).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hD_diff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hb : EuclideanSpace.basisFun (Fin 3) ℝ j = e j := by
      simp [e, EuclideanSpace.basisFun_apply]
    rw [hb]
    have hdη : DifferentiableAt ℝ (η j : Vec3 → ℝ) x := (η j).contDiff.differentiable (by simp) x
    exact (hdη.hasFDerivAt.hasLineDerivAt (e j)).lineDeriv
  have h_rhs_pt : ∀ x : Vec3,
      ∑ j : Fin 3, (η j : Vec3 → ℝ) x * (2 * ⟪Dv x (e j), v x⟫_ℝ) =
        2 * hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (v x)) := by
    intro x
    rw [hsInner_smulRight]
    have hswap : ∑ i : Fin 3, ∑ j : Fin 3,
        Dv x (EuclideanSpace.single j 1) i *
          (fderiv ℝ (radialCutoff R) x (EuclideanSpace.single j 1) * v x i) =
        ∑ j : Fin 3, ∑ i : Fin 3, Dv x (e j) i * ((η j : Vec3 → ℝ) x * v x i) :=
      Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hint_lhs_j : ∀ j : Fin 3,
      Integrable (fun x ↦ lineDeriv ℝ (η j : Vec3 → ℝ) x (e j) * ‖v x‖ ^ 2) volume := by
    intro j
    have heq : (fun x ↦ lineDeriv ℝ (η j : Vec3 → ℝ) x (e j)) =
        fun x ↦ fderiv ℝ (η j : Vec3 → ℝ) x (e j) := funext fun x ↦
      ((η j).contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (e j) |>.lineDeriv
    have hcont : Continuous (fun x ↦ lineDeriv ℝ (η j : Vec3 → ℝ) x (e j)) := by
      rw [heq]; exact ((η j).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsupp : HasCompactSupport (fun x ↦ lineDeriv ℝ (η j : Vec3 → ℝ) x (e j)) :=
      heq ▸ ((η j).hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : Vec3 →L[ℝ] ℝ ↦ L (e j)) (by simp)
    obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hsupp
    have hv2_loc : IntegrableOn (fun x ↦ ‖v x‖ ^ 2)
        (tsupport (fun x ↦ lineDeriv ℝ (η j : Vec3 → ℝ) x (e j))) volume :=
      (hv.locallyIntegrable_norm_pow (by norm_num) (by norm_num)).integrableOn_isCompact
        hsupp.isCompact
    refine ((hv2_loc.integrable_indicator hsupp.isClosed.measurableSet).const_mul (max M 0)).mono'
      (hcont.aestronglyMeasurable.mul (hv.memLp_six.aestronglyMeasurable.norm.pow 2))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport (fun y ↦ lineDeriv ℝ (η j : Vec3 → ℝ) y (e j))
    · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Set.indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (sq_nonneg _)
    · have h0 : lineDeriv ℝ (η j : Vec3 → ℝ) x (e j) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y ↦ lineDeriv ℝ (η j : Vec3 → ℝ) y (e j)) hx
      rw [h0, zero_mul, norm_zero]
      exact mul_nonneg (le_max_right M 0) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
  have hint_rhs_j : ∀ j : Fin 3,
      Integrable (fun x ↦ (η j : Vec3 → ℝ) x * (2 * ⟪Dv x (e j), v x⟫_ℝ)) volume := by
    intro j
    let K := tsupport (η j : Vec3 → ℝ)
    have hK_cp : IsCompact K := (η j).hasCompactSupport.isCompact
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK_cp.measure_lt_top]⟩
    have hv2 : MemLp v 2 (volume.restrict K) := by
      simpa using
        hv.memLp_restrict_of_measure_lt_top hK_cp.measure_lt_top (by norm_num : (2 : ℝ) ≤ 6)
    have hDv2 : MemLp Dv 2 (volume.restrict K) := hDv_lp.restrict K
    have hprod : Integrable (fun x ↦ ‖Dv x‖ * ‖v x‖) (volume.restrict K) :=
      hDv2.norm.integrable_mul hv2.norm
    obtain ⟨M, hM⟩ := (η j).continuous.bounded_above_of_compact_support (η j).hasCompactSupport
    have honK : IntegrableOn (fun x ↦ (η j : Vec3 → ℝ) x * (2 * ⟪Dv x (e j), v x⟫_ℝ)) K volume := by
      refine (hprod.const_mul (2 * max M 0)).mono' ?_ ?_
      · exact (η j).continuous.aestronglyMeasurable.restrict.mul
          ((((ContinuousLinearMap.apply ℝ Vec3 (e j)).continuous.comp_aestronglyMeasurable
            hDv2.aestronglyMeasurable).inner hv2.aestronglyMeasurable).const_mul 2)
      · filter_upwards with x
        have he1 : ‖e j‖ = 1 := by simp [e]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc |(η j : Vec3 → ℝ) x| * (2 * |⟪Dv x (e j), v x⟫_ℝ|)
            ≤ max M 0 * (2 * (‖Dv x (e j)‖ * ‖v x‖)) := by
              gcongr
              · exact (hM x).trans (le_max_left _ _)
              · exact abs_real_inner_le_norm _ _
          _ ≤ max M 0 * (2 * ((‖Dv x‖ * ‖e j‖) * ‖v x‖)) := by
              gcongr; exact (Dv x).le_opNorm (e j)
          _ = 2 * max M 0 * (‖Dv x‖ * ‖v x‖) := by rw [he1]; ring
    refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp honK
    by_contra hxK
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK])
  have hsum_eq : ∑ j : Fin 3, ∫ x, lineDeriv ℝ (η j : Vec3 → ℝ) x (e j) * ‖v x‖ ^ 2 =
      -∑ j : Fin 3, ∫ x, (η j : Vec3 → ℝ) x * (2 * ⟪Dv x (e j), v x⟫_ℝ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hibp_j j
  rw [← integral_fin3_sum hint_lhs_j, ← integral_fin3_sum hint_rhs_j] at hsum_eq
  have hlhs_congr : ∫ x, (∑ j : Fin 3, lineDeriv ℝ (η j : Vec3 → ℝ) x (e j) * ‖v x‖ ^ 2) =
      ∫ x, Δ (radialCutoff R) x * ‖v x‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [← Finset.sum_mul, h_lap_pt x])
  have hrhs_congr : ∫ x, (∑ j : Fin 3, (η j : Vec3 → ℝ) x * (2 * ⟪Dv x (e j), v x⟫_ℝ)) =
      2 * ∫ x, hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (v x)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ h_rhs_pt x)
  rw [hlhs_congr, hrhs_congr] at hsum_eq
  linarith

end Papers.arxiv_2609_06013
