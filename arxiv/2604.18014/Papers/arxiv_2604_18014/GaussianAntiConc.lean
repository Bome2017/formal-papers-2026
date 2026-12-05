module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Feng, Yongzhen Xu, Lvzhou Li, Gongde
   Guo, Song Lin, "Exponential quantum space advantage for Shannon entropy estimation in data
   streams", arXiv:2604.18014, https://arxiv.org/abs/2604.18014. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import CslibFrontier.Foundations.Probability.Gaussian.ConvexCap
import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Tail Bounds and Sherstov's Rectangle Anti-Concentration (`arXiv:2604.18014`)

This module proves unconditional Gaussian concentration and anti-concentration results on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms, providing the analytic engine for the
unconditional `Ω(m)` Gap Hamming Distance communication lower bound (Chakrabarti–Regev 2012,
Sherstov 2012) cited in Section 4.2 and Supplemental Note 4 of `arXiv:2604.18014`:

## Main results

- `stdGaussian_proj_norm_sq_le`: chi-squared lower tail for projection onto a subspace `Vᗮ` of
  dimension at least `n / 2`.
- `stdGaussian_norm_sq_ge` / `stdGaussian_norm_sq_le`: upper and lower norm-squared tails for
  standard Gaussian vectors.
- `stdGaussian_slab_le`: Gaussian measure bound for a slab `{y | ∀ i, |⟪x i, y⟫| ≤ τ}` via
  Gram–Schmidt triangularization and `Measure.addHaar_preimage_linearMap`.
- `sherstov_gaussian_rect_anticonc`: Sherstov's Gaussian rectangle anti-concentration theorem:
  for `n ≥ 100` and measurable `A, B ⊆ ℝⁿ` with `γ(A), γ(B) ≥ exp (-n / 20)`,
  `(γ × γ){(x, y) ∈ A × B | |⟪x, y⟫| ≥ √n / 16} ≥ (1 / 100) * γ(A) * γ(B)`.
-/

public section

namespace Papers.arxiv_2604_18014

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace NNReal ENNReal

/-! ### Chi-squared MGF and Gaussian projection/norm tails -/

private theorem stdGaussian_lintegral_exp_proj_norm_sq {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {c : ℝ} (hc : c < 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * ‖Vᗮ.starProjection x‖ ^ 2))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal ((Real.sqrt (1 - 2 * c))⁻¹ ^ Module.finrank ℝ Vᗮ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let d := Module.finrank ℝ Vᗮ
  let b : OrthonormalBasis (Fin d) ℝ Vᗮ := stdOrthonormalBasis ℝ Vᗮ
  let u : Fin d → E := fun i => (b i : E)
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i => b.orthonormal.1 i
  have hu_orth : Pairwise fun i j => ⟪u i, u j⟫_ℝ = 0 := fun i j hij => b.orthonormal.2 hij
  have hproj_sq : ∀ x : E, ‖Vᗮ.starProjection x‖ ^ 2 = ∑ i : Fin d, ⟪u i, x⟫_ℝ ^ 2 := by
    intro x
    let p : Vᗮ := Vᗮ.orthogonalProjectionOnto x
    have hp_norm : ‖Vᗮ.starProjection x‖ = ‖p‖ := rfl
    rw [hp_norm, ← b.repr.norm_map p, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, b.repr_apply_apply p i]
    have hinner : ⟪b i, p⟫_ℝ = ⟪u i, x⟫_ℝ := by
      change ⟪(b i : E), Vᗮ.starProjection x⟫_ℝ = ⟪(b i : E), x⟫_ℝ
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (b i).property]
    rw [hinner]
  let T : E → (Fin d → ℝ) := fun x i => ⟪u i, x⟫_ℝ
  have hT_meas : Measurable T := measurable_pi_iff.mpr fun i => by fun_prop
  have hmap : (stdGaussian E).map T = Measure.pi fun _ : Fin d => gaussianReal 0 1 :=
    stdGaussian_map_inner_pi hu_norm hu_orth
  have hf_meas : Measurable (fun z : Fin d → ℝ => ENNReal.ofReal (Real.exp (c * ∑ i, z i ^ 2))) :=
    by fun_prop
  have hchg :
      ∫⁻ x, ENNReal.ofReal (Real.exp (c * ‖Vᗮ.starProjection x‖ ^ 2)) ∂(stdGaussian E) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * ∑ i, z i ^ 2))
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
    rw [← hmap, lintegral_map hf_meas hT_meas]
    congr 1 with x
    simp only [T, hproj_sq]
  rw [hchg]
  have hprod_eq :
      (fun z : Fin d → ℝ => ENNReal.ofReal (Real.exp (c * ∑ i, z i ^ 2))) =
      (fun z : Fin d → ℝ => ∏ i : Fin d, ENNReal.ofReal (Real.exp (c * z i ^ 2))) := by
    funext z
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  rw [hprod_eq, lintegral_fintype_prod_eq_prod
    (f := fun (_ : Fin d) (t : ℝ) => ENNReal.ofReal (Real.exp (c * t ^ 2)))
    (fun _ => by fun_prop)]
  have h1d :
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (c * t ^ 2)) ∂(gaussianReal 0 1) =
        ENNReal.ofReal (Real.sqrt (1 - 2 * c))⁻¹ := by
    have hc1 : c * (1 : ℝ≥0) < 1 / 2 := by simpa using hc
    have hint : Integrable (fun t : ℝ => Real.exp (c * t ^ 2)) (gaussianReal 0 1) :=
      integrable_exp_mul_sq_gaussianReal hc1
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
      integral_exp_mul_sq_gaussianReal hc1]
    simp
  simp only [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- Chi-squared lower tail on an orthogonal complement `Vᗮ` of dimension `≥ n / 2`:
for `n ≥ 100`, `γ{x | ‖P_{Vᗮ} x‖² ≤ n / 16} ≤ exp (-n / 4)`. -/
theorem stdGaussian_proj_norm_sq_le {n : ℕ} (hn : 100 ≤ n)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hd : n / 2 ≤ Module.finrank ℝ Vᗮ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16} ≤
      Real.exp (-(n : ℝ) / 4) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  let d := Module.finrank ℝ Vᗮ
  have hmgf := stdGaussian_lintegral_exp_proj_norm_sq V (c := -2) (by norm_num)
  have hmarkov :
      ENNReal.ofReal (Real.exp (-(n : ℝ) / 8)) *
          γ {x | ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16} ≤
        ENNReal.ofReal ((Real.sqrt 5)⁻¹ ^ d) := by
    have hsub :
        {x : E | ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16} ⊆
        {x : E | ENNReal.ofReal (Real.exp (-(n : ℝ) / 8)) ≤
          ENNReal.ofReal (Real.exp ((-2 : ℝ) * ‖Vᗮ.starProjection x‖ ^ 2))} := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      linarith [show ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16 from hx]
    calc ENNReal.ofReal (Real.exp (-(n : ℝ) / 8)) *
            γ {x | ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16}
        ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) / 8)) *
            γ {x | ENNReal.ofReal (Real.exp (-(n : ℝ) / 8)) ≤
              ENNReal.ofReal (Real.exp ((-2 : ℝ) * ‖Vᗮ.starProjection x‖ ^ 2))} := by
          gcongr
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((-2 : ℝ) * ‖Vᗮ.starProjection x‖ ^ 2)) ∂γ :=
          mul_meas_ge_le_lintegral₀ (by fun_prop) _
      _ = ENNReal.ofReal ((Real.sqrt 5)⁻¹ ^ d) := by
          rw [hmgf]; congr 3; norm_num
  have hreal :
      Real.exp (-(n : ℝ) / 8) * γ.real {x | ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16} ≤
        (Real.sqrt 5)⁻¹ ^ d := by
    have hne : ENNReal.ofReal ((Real.sqrt 5)⁻¹ ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h1 := ENNReal.toReal_mono hne hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hle_div :
      γ.real {x | ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16} ≤
        Real.exp ((n : ℝ) / 8) * (Real.sqrt 5)⁻¹ ^ (n / 2) := by
    have hpow : (Real.sqrt 5)⁻¹ ^ d ≤ (Real.sqrt 5)⁻¹ ^ (n / 2) := by
      refine pow_le_pow_of_le_one (by positivity) ?_ hd
      rw [inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
    have h2 :
        γ.real {x | ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16} ≤
          (Real.sqrt 5)⁻¹ ^ d / Real.exp (-(n : ℝ) / 8) :=
      (le_div_iff₀' (Real.exp_pos _)).mpr hreal
    have hrhs_eq :
        (Real.sqrt 5)⁻¹ ^ d / Real.exp (-(n : ℝ) / 8) =
          Real.exp ((n : ℝ) / 8) * (Real.sqrt 5)⁻¹ ^ d := by
      rw [div_eq_mul_inv, ← Real.exp_neg, show -(-(n : ℝ) / 8) = (n : ℝ) / 8 by ring, mul_comm]
    rw [hrhs_eq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
  refine hle_div.trans ?_
  -- Prove `exp (n / 8) * (√5)⁻¹ ^ (n / 2) ≤ exp (-n / 4)`, i.e. `exp (3n / 8) ≤ √5 ^ (n / 2)`.
  set k : ℕ := n / 2
  have hk50 : 50 ≤ k := by omega
  have hn_le : (n : ℝ) ≤ 2 * (k : ℝ) + 1 := by
    have : n ≤ 2 * k + 1 := by omega
    exact_mod_cast this
  have hsq : Real.exp (3 * (n : ℝ) / 4) ≤ (5 : ℝ) ^ k := by
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he3 : Real.exp 3 < (4.5 : ℝ) ^ 2 := by
      have : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
    have he32 : Real.exp (3 / 2 : ℝ) ≤ 4.5 := by
      have h2 : (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (3 / 2)]
    have he34 : Real.exp (3 / 4 : ℝ) ≤ 3 := by
      calc Real.exp (3 / 4 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ 3 := by linarith
    have hrat : (4.5 : ℝ) ^ k * 3 ≤ (5 : ℝ) ^ k := by
      have hpow9 : (9 / 10 : ℝ) ^ k ≤ (9 / 10 : ℝ) ^ 11 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h11 : (9 / 10 : ℝ) ^ 11 * 3 ≤ 1 := by norm_num
      have h5pos : (0 : ℝ) < (5 : ℝ) ^ k := by positivity
      calc (4.5 : ℝ) ^ k * 3 = (5 : ℝ) ^ k * ((9 / 10 : ℝ) ^ k * 3) := by
            rw [show (4.5 : ℝ) = 5 * (9 / 10) by norm_num, mul_pow]; ring
        _ ≤ (5 : ℝ) ^ k * 1 := by nlinarith
        _ = (5 : ℝ) ^ k := mul_one _
    calc Real.exp (3 * (n : ℝ) / 4)
        ≤ Real.exp ((k : ℝ) * (3 / 2) + 3 / 4) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (3 / 2 : ℝ) ^ k * Real.exp (3 / 4 : ℝ) := by
          rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ (4.5 : ℝ) ^ k * 3 :=
          mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le he32 k) he34 (Real.exp_pos _).le
            (by positivity)
      _ ≤ (5 : ℝ) ^ k := hrat
  have hroot : Real.exp (3 * (n : ℝ) / 8) ≤ (Real.sqrt 5) ^ k := by
    have h1 : (Real.exp (3 * (n : ℝ) / 8)) ^ 2 = Real.exp (3 * (n : ℝ) / 4) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have h2 : ((Real.sqrt 5) ^ k) ^ 2 = (5 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.exp_pos (3 * (n : ℝ) / 8), pow_nonneg (Real.sqrt_nonneg 5) k]
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos (Real.sqrt_pos.mpr (by norm_num)) k)]
  calc Real.exp ((n : ℝ) / 8) = Real.exp (-(n : ℝ) / 4) * Real.exp (3 * (n : ℝ) / 8) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(n : ℝ) / 4) * (Real.sqrt 5) ^ k :=
        mul_le_mul_of_nonneg_left hroot (Real.exp_pos _).le

/-- Upper norm-squared tail for standard Gaussian vectors: `γ{x | 4n ≤ ‖x‖²} ≤ (3 / 5) ^ n`. -/
theorem stdGaussian_norm_sq_ge (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | 4 * (n : ℝ) ≤ ‖x‖ ^ 2} ≤
      (3 / 5 : ℝ) ^ n := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  have hbot : (⊥ : Submodule ℝ E)ᗮ = ⊤ := Submodule.bot_orthogonal_eq_top
  have hfin : Module.finrank ℝ (⊥ : Submodule ℝ E)ᗮ = n := by
    rw [hbot, finrank_top, finrank_euclideanSpace_fin]
  have hproj : ∀ x : E, (⊥ : Submodule ℝ E)ᗮ.starProjection x = x := fun x =>
    Submodule.starProjection_eq_self_iff.mpr (by rw [hbot]; trivial)
  have hmgf := stdGaussian_lintegral_exp_proj_norm_sq (⊥ : Submodule ℝ E) (c := 1 / 4)
    (by norm_num)
  simp only [hproj] at hmgf
  rw [hfin] at hmgf
  have hmarkov :
      ENNReal.ofReal (Real.exp (n : ℝ)) * γ {x | 4 * (n : ℝ) ≤ ‖x‖ ^ 2} ≤
        ENNReal.ofReal ((Real.sqrt (1 / 2))⁻¹ ^ n) := by
    have hsub :
        {x : E | 4 * (n : ℝ) ≤ ‖x‖ ^ 2} ⊆
        {x : E | ENNReal.ofReal (Real.exp (n : ℝ)) ≤
          ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2))} := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      linarith [show 4 * (n : ℝ) ≤ ‖x‖ ^ 2 from hx]
    calc ENNReal.ofReal (Real.exp (n : ℝ)) * γ {x | 4 * (n : ℝ) ≤ ‖x‖ ^ 2}
        ≤ ENNReal.ofReal (Real.exp (n : ℝ)) *
            γ {x | ENNReal.ofReal (Real.exp (n : ℝ)) ≤
              ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2))} := by
          gcongr
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2)) ∂γ :=
          mul_meas_ge_le_lintegral₀ (by fun_prop) _
      _ = ENNReal.ofReal ((Real.sqrt (1 / 2))⁻¹ ^ n) := by
          rw [hmgf]; congr 3; norm_num
  have hreal :
      Real.exp (n : ℝ) * γ.real {x | 4 * (n : ℝ) ≤ ‖x‖ ^ 2} ≤ (Real.sqrt (1 / 2))⁻¹ ^ n := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hdiv :
      γ.real {x | 4 * (n : ℝ) ≤ ‖x‖ ^ 2} ≤ ((Real.sqrt (1 / 2))⁻¹ / Real.exp 1) ^ n := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
    exact (le_div_iff₀' (Real.exp_pos _)).mpr hreal
  refine hdiv.trans (pow_le_pow_left₀ (by positivity) ?_ n)
  have hsqrt : (Real.sqrt (1 / 2 : ℝ))⁻¹ = Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv]
  rw [hsqrt, div_le_iff₀ (Real.exp_pos 1)]
  have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- Lower norm-squared tail for standard Gaussian vectors: `γ{x | ‖x‖² ≤ n / 4} ≤ (4 / 5) ^ n`. -/
theorem stdGaussian_norm_sq_le (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ‖x‖ ^ 2 ≤ (n : ℝ) / 4} ≤
      (4 / 5 : ℝ) ^ n := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  have hbot : (⊥ : Submodule ℝ E)ᗮ = ⊤ := Submodule.bot_orthogonal_eq_top
  have hfin : Module.finrank ℝ (⊥ : Submodule ℝ E)ᗮ = n := by
    rw [hbot, finrank_top, finrank_euclideanSpace_fin]
  have hproj : ∀ x : E, (⊥ : Submodule ℝ E)ᗮ.starProjection x = x := fun x =>
    Submodule.starProjection_eq_self_iff.mpr (by rw [hbot]; trivial)
  have hmgf := stdGaussian_lintegral_exp_proj_norm_sq (⊥ : Submodule ℝ E) (c := -1) (by norm_num)
  simp only [hproj] at hmgf
  rw [hfin] at hmgf
  have hmarkov :
      ENNReal.ofReal (Real.exp (-(n : ℝ) / 4)) * γ {x | ‖x‖ ^ 2 ≤ (n : ℝ) / 4} ≤
        ENNReal.ofReal ((Real.sqrt 3)⁻¹ ^ n) := by
    have hsub :
        {x : E | ‖x‖ ^ 2 ≤ (n : ℝ) / 4} ⊆
        {x : E | ENNReal.ofReal (Real.exp (-(n : ℝ) / 4)) ≤
          ENNReal.ofReal (Real.exp ((-1 : ℝ) * ‖x‖ ^ 2))} := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      linarith [show ‖x‖ ^ 2 ≤ (n : ℝ) / 4 from hx]
    calc ENNReal.ofReal (Real.exp (-(n : ℝ) / 4)) * γ {x | ‖x‖ ^ 2 ≤ (n : ℝ) / 4}
        ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) / 4)) *
            γ {x | ENNReal.ofReal (Real.exp (-(n : ℝ) / 4)) ≤
              ENNReal.ofReal (Real.exp ((-1 : ℝ) * ‖x‖ ^ 2))} := by
          gcongr
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((-1 : ℝ) * ‖x‖ ^ 2)) ∂γ :=
          mul_meas_ge_le_lintegral₀ (by fun_prop) _
      _ = ENNReal.ofReal ((Real.sqrt 3)⁻¹ ^ n) := by
          rw [hmgf]; congr 3; norm_num
  have hreal :
      Real.exp (-(n : ℝ) / 4) * γ.real {x | ‖x‖ ^ 2 ≤ (n : ℝ) / 4} ≤ (Real.sqrt 3)⁻¹ ^ n := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hdiv :
      γ.real {x | ‖x‖ ^ 2 ≤ (n : ℝ) / 4} ≤ (Real.exp (1 / 4 : ℝ) / Real.sqrt 3) ^ n := by
    have h2 := (le_div_iff₀' (Real.exp_pos (-(n : ℝ) / 4))).mpr hreal
    have hrhs_eq :
        (Real.sqrt 3)⁻¹ ^ n / Real.exp (-(n : ℝ) / 4) =
          (Real.exp (1 / 4 : ℝ) / Real.sqrt 3) ^ n := by
      rw [div_eq_mul_inv, ← Real.exp_neg, show -(-(n : ℝ) / 4) = (n : ℝ) * (1 / 4) by ring,
        Real.exp_nat_mul, ← mul_pow, mul_comm, ← div_eq_mul_inv]
    rwa [hrhs_eq] at h2
  refine hdiv.trans (pow_le_pow_left₀ (by positivity) ?_ n)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hrhs4 : ((4 / 5 : ℝ) * Real.sqrt 3) ^ 4 = 2304 / 625 := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc ((4 / 5 : ℝ) * Real.sqrt 3) ^ 4 = (4 / 5 : ℝ) ^ 4 * ((Real.sqrt 3) ^ 2) ^ 2 := by ring
      _ = 2304 / 625 := by rw [hsq3]; norm_num
  have hlt4 : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ ((4 / 5 : ℝ) * Real.sqrt 3) ^ 4 := by
    rw [hpow4, hrhs4]; linarith
  by_contra hgt
  push Not at hgt
  have hgt4 : ((4 / 5 : ℝ) * Real.sqrt 3) ^ 4 < (Real.exp (1 / 4 : ℝ)) ^ 4 :=
    pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
  linarith

/-! ### Gaussian slab bound via Gram–Schmidt triangularization -/

private theorem pi_gaussianReal_le_smul_volume (d : ℕ) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1) S ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d) * volume S := by
  have hpi_eq :
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) =
        (volume : Measure (Fin d → ℝ)).withDensity
          (fun z => ∏ i : Fin d, gaussianPDF 0 1 (z i)) := by
    refine Measure.pi_eq (μ := fun _ : Fin d => gaussianReal 0 1) fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind :
        (Set.univ.pi s).indicator (fun z : Fin d → ℝ => ∏ i, gaussianPDF 0 1 (z i)) =
          fun z => ∏ i, (s i).indicator (gaussianPDF 0 1) (z i) := by
      funext z
      by_cases hz : z ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hz]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
      · rw [Set.indicator_of_notMem hz]
        simp only [Set.mem_univ_pi, not_forall] at hz
        rcases hz with ⟨i₀, hi₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
    rw [hind]
    have hvol_pi :
        (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ : Fin d => (volume : Measure ℝ) :=
      rfl
    rw [hvol_pi, lintegral_fintype_prod_eq_prod (fun i =>
      (measurable_gaussianPDF 0 1).indicator (hs i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i),
      ← gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [hpi_eq, withDensity_apply _ hS]
  have hbound : ∀ z : Fin d → ℝ,
      ∏ i : Fin d, gaussianPDF 0 1 (z i) ≤
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d) := by
    intro z
    calc ∏ i : Fin d, gaussianPDF 0 1 (z i)
        ≤ ∏ _i : Fin d, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
          refine Finset.prod_le_prod fun i _ => ?_
          rw [gaussianPDF]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa using gaussianPDFReal_le 0 1 (z i)
      _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc ∫⁻ z in S, ∏ i, gaussianPDF 0 1 (z i) ∂volume
      ≤ ∫⁻ _ in S, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d) ∂volume :=
        setLIntegral_mono' hS fun z _ => hbound z
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d) * volume S := by
        rw [setLIntegral_const]

/-- **Gaussian slab bound**: given `x : Fin d → EuclideanSpace ℝ (Fin n)` whose Gram–Schmidt
orthogonal components all have norm at least `ρ > 0`, the standard Gaussian measure of the slab
`{y | ∀ i, |⟪x i, y⟫| ≤ τ}` (for `τ ≥ 0`) is at most `(√(2 / π) * τ / ρ) ^ d`. -/
theorem stdGaussian_slab_le {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin n))
    {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hgs : ∀ i : Fin d, ρ ≤ ‖gramSchmidt ℝ x i‖) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {y | ∀ i : Fin d, |⟪x i, y⟫_ℝ| ≤ τ} ≤
      (Real.sqrt (2 / Real.pi) * τ / ρ) ^ d := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  let u : Fin d → E := gramSchmidtNormed ℝ x
  have hgs_ne : ∀ i : Fin d, gramSchmidt ℝ x i ≠ 0 := fun i =>
    norm_pos_iff.mp (lt_of_lt_of_le hρ (hgs i))
  have hu_ne : ∀ i : Fin d, u i ≠ 0 := fun i => by
    simp only [u, gramSchmidtNormed]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hgs_ne i))) (hgs_ne i)
  have hu_norm : ∀ i : Fin d, ‖u i‖ = 1 := fun i =>
    gramSchmidtNormed_unit_length' (hu_ne i)
  have hu_orth : Pairwise fun i j => ⟪u i, u j⟫_ℝ = 0 := by
    intro i j hij
    simp only [u, gramSchmidtNormed, inner_smul_left, inner_smul_right,
      gramSchmidt_orthogonal ℝ x hij, mul_zero]
  let L : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => ⟪u j, x i⟫_ℝ
  have hL_lower : L.IsLowerTriangular := by
    intro i j hij
    change ⟪u j, x i⟫_ℝ = 0
    have hx_mem : x i ∈ Submodule.span ℝ (x '' Set.Iio j) :=
      Submodule.subset_span ⟨i, hij, rfl⟩
    have hperp : gramSchmidt ℝ x j ∈ (Submodule.span ℝ (x '' Set.Iio j))ᗮ :=
      gramSchmidt_mem_orthogonal_span_Iio ℝ x j
    have h0 : ⟪gramSchmidt ℝ x j, x i⟫_ℝ = 0 :=
      real_inner_comm (x i) _ ▸ (Submodule.mem_orthogonal _ _).mp hperp (x i) hx_mem
    simp only [u, gramSchmidtNormed, inner_smul_left, h0, mul_zero]
  have hL_diag : ∀ i : Fin d, L i i = ‖gramSchmidt ℝ x i‖ := by
    intro i
    change ⟪u i, x i⟫_ℝ = ‖gramSchmidt ℝ x i‖
    have hsub_mem : gramSchmidt ℝ x i - x i ∈ Submodule.span ℝ (x '' Set.Iio i) :=
      gramSchmidt_sub_mem_span_Iio ℝ x i
    have hperp : gramSchmidt ℝ x i ∈ (Submodule.span ℝ (x '' Set.Iio i))ᗮ :=
      gramSchmidt_mem_orthogonal_span_Iio ℝ x i
    have h0 : ⟪gramSchmidt ℝ x i, gramSchmidt ℝ x i - x i⟫_ℝ = 0 :=
      real_inner_comm (gramSchmidt ℝ x i - x i) (gramSchmidt ℝ x i) ▸
        (Submodule.mem_orthogonal _ _).mp hperp _ hsub_mem
    have heq : ⟪gramSchmidt ℝ x i, x i⟫_ℝ = ‖gramSchmidt ℝ x i‖ ^ 2 := by
      rw [inner_sub_right, sub_eq_zero] at h0
      rw [← h0, real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖gramSchmidt ℝ x i‖ := lt_of_lt_of_le hρ (hgs i)
    simp only [u, gramSchmidtNormed, inner_smul_left, RCLike.conj_to_real,
      RCLike.ofReal_real_eq_id, id_eq, heq, sq]
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hL_det : L.det = ∏ i : Fin d, ‖gramSchmidt ℝ x i‖ := by
    rw [Matrix.det_of_isLowerTriangular L hL_lower]
    exact Finset.prod_congr rfl fun i _ => hL_diag i
  have hL_det_ge : ρ ^ d ≤ L.det := by
    calc ρ ^ d = ∏ _i : Fin d, ρ := by simp
      _ ≤ ∏ i : Fin d, ‖gramSchmidt ℝ x i‖ :=
          Finset.prod_le_prod₀ (fun _ _ => hρ.le) (fun i _ => hgs i)
      _ = L.det := hL_det.symm
  have hL_det_pos : 0 < L.det := lt_of_lt_of_le (pow_pos hρ d) hL_det_ge
  have hx_expand : ∀ i : Fin d, x i = ∑ j : Fin d, L i j • u j := by
    intro i
    have hx_mem : x i ∈ Submodule.span ℝ (Set.range u) := by
      rw [span_gramSchmidtNormed_range, span_gramSchmidt]
      exact Submodule.subset_span ⟨i, rfl⟩
    let S := Submodule.span ℝ (Set.range u)
    have horth : Orthonormal ℝ u := ⟨hu_norm, hu_orth⟩
    have hli : LinearIndependent ℝ u := horth.linearIndependent
    have hrepr : ∀ v ∈ S, v = ∑ j : Fin d, ⟪u j, v⟫_ℝ • u j := by
      intro v hv
      refine Submodule.span_induction (p := fun w _ => w = ∑ j : Fin d, ⟪u j, w⟫_ℝ • u j)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨k, rfl⟩
        rw [Finset.sum_eq_single k]
        · rw [real_inner_self_eq_norm_sq, hu_norm k, one_pow, one_smul]
        · intro j _ hjk; rw [hu_orth hjk, zero_smul]
        · intro h; exact absurd (Finset.mem_univ k) h
      · simp
      · intro a b _ _ ha hb
        conv_lhs => rw [ha, hb]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [inner_add_right, add_smul]
      · intro r a _ ha
        conv_lhs => rw [ha]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, smul_smul]
    exact hrepr (x i) hx_mem
  have hinner_eq : ∀ (y : E) (i : Fin d), ⟪x i, y⟫_ℝ = (L.mulVec fun j => ⟪u j, y⟫_ℝ) i := by
    intro y i
    conv_lhs => rw [hx_expand i]
    rw [sum_inner]
    simp only [Matrix.mulVec, dotProduct, real_inner_smul_left]
  let T : E → (Fin d → ℝ) := fun y j => ⟪u j, y⟫_ℝ
  have hT_meas : Measurable T := measurable_pi_iff.mpr fun j => by fun_prop
  let box : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d => Set.Icc (-τ) τ
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' L
  have hf_meas : Measurable f := f.continuous_of_finiteDimensional.measurable
  have hpre : {y : E | ∀ i : Fin d, |⟪x i, y⟫_ℝ| ≤ τ} = T ⁻¹' (f ⁻¹' box) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, box, Set.mem_univ_pi, Set.mem_Icc,
      abs_le, f, Matrix.toLin'_apply, T, ← hinner_eq]
  rw [hpre, Measure.real]
  have hmap_apply :
      γ (T ⁻¹' (f ⁻¹' box)) = (Measure.pi fun _ : Fin d => gaussianReal 0 1) (f ⁻¹' box) := by
    rw [← stdGaussian_map_inner_pi hu_norm hu_orth,
      Measure.map_apply hT_meas (hbox_meas.preimage hf_meas)]
  rw [hmap_apply]
  have hpi_le := pi_gaussianReal_le_smul_volume d (hbox_meas.preimage hf_meas)
  have hf_det : LinearMap.det f = L.det := LinearMap.det_toLin' L
  have hvol_pre :
      volume (f ⁻¹' box) = ENNReal.ofReal (L.det)⁻¹ * volume box := by
    rw [Measure.addHaar_preimage_linearMap volume (by rw [hf_det]; exact hL_det_pos.ne') box,
      hf_det, abs_of_pos (inv_pos.mpr hL_det_pos)]
  have hvol_box : volume box = ENNReal.ofReal ((2 * τ) ^ d) := by
    rw [volume_pi_pi]
    have h1 : volume (Set.Icc (-τ) τ) = ENNReal.ofReal (2 * τ) := by
      rw [Real.volume_Icc]; ring_nf
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1, ENNReal.ofReal_pow (by linarith)]
  have hle_enn :
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) (f ⁻¹' box) ≤
        ENNReal.ofReal ((Real.sqrt (2 / Real.pi) * τ / ρ) ^ d) := by
    calc (Measure.pi fun _ : Fin d => gaussianReal 0 1) (f ⁻¹' box)
        ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d) * volume (f ⁻¹' box) := hpi_le
      _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d) *
            (ENNReal.ofReal (L.det)⁻¹ * ENNReal.ofReal ((2 * τ) ^ d)) := by
          rw [hvol_pre, hvol_box]
      _ = ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹ ^ d * (2 * τ) ^ d) / L.det) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((Real.sqrt (2 / Real.pi) * τ / ρ) ^ d) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hconst : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * τ) = Real.sqrt (2 / Real.pi) * τ := by
            have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
            have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
            field_simp [hs2, hspi]
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          rw [← mul_pow, hconst, div_pow]
          exact div_le_div_of_nonneg_left (by positivity) (pow_pos hρ d) hL_det_ge
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_ofReal (by positivity)] at hto
  exact hto

/-! ### Sherstov's Gaussian rectangle anti-concentration theorem -/

private theorem measurable_gramSchmidt {n k : ℕ} (i : Fin k) :
    Measurable fun X : Fin k → EuclideanSpace ℝ (Fin n) => gramSchmidt ℝ X i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have heq :
        (fun X : Fin k → EuclideanSpace ℝ (Fin n) => gramSchmidt ℝ X i) =
        fun X => X i - ∑ j ∈ Finset.Iio i,
          (⟪gramSchmidt ℝ X j, X i⟫_ℝ / ‖gramSchmidt ℝ X j‖ ^ 2) • gramSchmidt ℝ X j := by
      funext X
      have h := gramSchmidt_def'' ℝ X i
      rw [eq_sub_iff_add_eq]
      exact h.symm
    rw [heq]
    refine (measurable_pi_apply i).sub ?_
    refine Finset.measurable_sum _ fun j hj => ?_
    have hj_lt : j < i := Finset.mem_Iio.mp hj
    have hm_j : Measurable fun X : Fin k → EuclideanSpace ℝ (Fin n) => gramSchmidt ℝ X j :=
      ih j hj_lt
    exact (((continuous_inner.measurable.comp (hm_j.prodMk (measurable_pi_apply i))).div
      (hm_j.norm.pow_const 2)).smul hm_j)

private theorem choose_mul_fifth_pow_lt {n : ℕ} (hn : 100 ≤ n) :
    let k := n / 2
    let t := k / 12
    let d := k - t
    ((k.choose t : ℝ) * (1 / 5 : ℝ) ^ d) < (1 / 2 : ℝ) * Real.exp (-(n : ℝ) / 20) := by
  intro k t d
  have hk50 : 50 ≤ k := by omega
  have htd : t + d = k := by omega
  have hchoose : (k.choose t : ℝ) ≤ (12 : ℝ) ^ t * (12 / 11 : ℝ) ^ d := by
    have hbin :
        (k.choose t : ℝ) * (1 / 12 : ℝ) ^ t * (11 / 12 : ℝ) ^ d ≤
          ((1 / 12 : ℝ) + 11 / 12) ^ k := by
      rw [add_pow]
      have hmem : t ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hterm := Finset.single_le_sum
        (f := fun j => (1 / 12 : ℝ) ^ j * (11 / 12 : ℝ) ^ (k - j) * (k.choose j : ℝ))
        (fun j _ => by positivity) hmem
      have hkd : k - t = d := rfl
      rw [hkd] at hterm
      linarith
    have h1 : ((1 / 12 : ℝ) + 11 / 12) ^ k = 1 := by norm_num
    rw [h1] at hbin
    have hpos : (0 : ℝ) < (1 / 12 : ℝ) ^ t * (11 / 12 : ℝ) ^ d := by positivity
    calc (k.choose t : ℝ)
        = (k.choose t : ℝ) * ((1 / 12 : ℝ) ^ t * (11 / 12 : ℝ) ^ d) *
            ((12 : ℝ) ^ t * (12 / 11 : ℝ) ^ d) := by
          have h12 : (1 / 12 : ℝ) ^ t * (12 : ℝ) ^ t = 1 := by
            rw [← mul_pow]; norm_num
          have h11 : (11 / 12 : ℝ) ^ d * (12 / 11 : ℝ) ^ d = 1 := by
            rw [← mul_pow]; norm_num
          calc (k.choose t : ℝ) = (k.choose t : ℝ) * 1 * 1 := by ring
            _ = (k.choose t : ℝ) * ((1 / 12 : ℝ) ^ t * (12 : ℝ) ^ t) *
                  ((11 / 12 : ℝ) ^ d * (12 / 11 : ℝ) ^ d) := by rw [h12, h11]
            _ = _ := by ring
      _ ≤ 1 * ((12 : ℝ) ^ t * (12 / 11 : ℝ) ^ d) := by
          gcongr; linarith
      _ = (12 : ℝ) ^ t * (12 / 11 : ℝ) ^ d := one_mul _
  have hprod_le : (k.choose t : ℝ) * (1 / 5 : ℝ) ^ d ≤ (12 : ℝ) ^ k / (55 : ℝ) ^ d := by
    calc (k.choose t : ℝ) * (1 / 5 : ℝ) ^ d
        ≤ ((12 : ℝ) ^ t * (12 / 11 : ℝ) ^ d) * (1 / 5 : ℝ) ^ d := by gcongr
      _ = (12 : ℝ) ^ t * (12 : ℝ) ^ d / (55 : ℝ) ^ d := by
          rw [div_pow, div_pow, one_pow]
          have : (55 : ℝ) ^ d = (11 : ℝ) ^ d * (5 : ℝ) ^ d := by
            rw [← mul_pow]; norm_num
          rw [this]; ring
      _ = (12 : ℝ) ^ k / (55 : ℝ) ^ d := by rw [← pow_add, htd]
  -- Compare 12th powers: `(12^k / 55^d)^12 ≤ (12^12 / 55^11)^k < ((1/2) * exp(-n/20))^12`.
  have h12 :
      ((12 : ℝ) ^ k / (55 : ℝ) ^ d) ^ 12 < ((1 / 2 : ℝ) * Real.exp (-(n : ℝ) / 20)) ^ 12 := by
    have h12d : 11 * k ≤ d * 12 := by omega
    have hpow_lhs : ((12 : ℝ) ^ k / (55 : ℝ) ^ d) ^ 12 ≤ ((12 : ℝ) ^ 12 / (55 : ℝ) ^ 11) ^ k := by
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k 12]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact pow_le_pow_right₀ (by norm_num) h12d
    have hbase_le : (12 : ℝ) ^ 12 / (55 : ℝ) ^ 11 ≤ 1 / (32768 : ℝ) := by norm_num
    have hlhs_le : ((12 : ℝ) ^ 12 / (55 : ℝ) ^ 11) ^ k ≤ (1 / 32768 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hbase_le k
    have hn_le : (n : ℝ) ≤ 2 * (k : ℝ) + 1 := by
      have : n ≤ 2 * k + 1 := by omega
      exact_mod_cast this
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp65 : Real.exp (6 / 5 : ℝ) ≤ 4 := by
      have h5 : (Real.exp (6 / 5 : ℝ)) ^ 5 = Real.exp 1 ^ 6 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have h6 : Real.exp 1 ^ 6 < (4 : ℝ) ^ 5 := by
        have h2 : Real.exp 1 ^ 2 < 2.72 ^ 2 := by nlinarith [Real.exp_pos 1]
        have h3 : Real.exp 1 ^ 3 < 2.72 ^ 3 := by nlinarith [Real.exp_pos 1]
        nlinarith [pow_nonneg (Real.exp_pos 1).le 3]
      by_contra hgt
      push Not at hgt
      have hgt5 : (4 : ℝ) ^ 5 < (Real.exp (6 / 5 : ℝ)) ^ 5 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    have hexp35 : Real.exp (3 / 5 : ℝ) ≤ 2 := by
      have h2 : (Real.exp (3 / 5 : ℝ)) ^ 2 = Real.exp (6 / 5 : ℝ) := by
        rw [← Real.exp_nat_mul]; ring_nf
      nlinarith [Real.exp_pos (3 / 5)]
    have hrhs_ge :
        (1 / 8192 : ℝ) * (1 / 4 : ℝ) ^ k ≤ ((1 / 2 : ℝ) * Real.exp (-(n : ℝ) / 20)) ^ 12 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have harg : -((k : ℝ) * (6 / 5) + 3 / 5) ≤ (12 : ℕ) * (-(n : ℝ) / 20) := by
        push_cast; linarith
      have hexp_lb : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k ≤ Real.exp ((12 : ℕ) * (-(n : ℝ) / 20)) := by
        calc (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k
            = (2 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ k := by norm_num
          _ ≤ (Real.exp (3 / 5 : ℝ))⁻¹ * (Real.exp (6 / 5 : ℝ))⁻¹ ^ k := by
              gcongr
          _ = Real.exp (-(3 / 5 : ℝ)) * Real.exp (-((k : ℝ) * (6 / 5))) := by
              rw [Real.exp_neg, Real.exp_neg, inv_pow, ← Real.exp_nat_mul]
          _ = Real.exp (-((k : ℝ) * (6 / 5) + 3 / 5)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((12 : ℕ) * (-(n : ℝ) / 20)) := Real.exp_le_exp.mpr harg
      calc (1 / 8192 : ℝ) * (1 / 4 : ℝ) ^ k
          = (1 / 2 : ℝ) ^ 12 * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) := by ring
        _ ≤ (1 / 2 : ℝ) ^ 12 * Real.exp ((12 : ℕ) * (-(n : ℝ) / 20)) := by gcongr
    have hstrict : (1 / 32768 : ℝ) ^ k < (1 / 8192 : ℝ) * (1 / 4 : ℝ) ^ k := by
      have hk1 : 1 ≤ k := by omega
      have hfactor : (1 / 8192 : ℝ) ^ k ≤ (1 / 8192 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
      have hstrict' : (1 / 8192 : ℝ) ^ k < (1 / 8192 : ℝ) := by
        have hk2 : 2 ≤ k := by omega
        calc (1 / 8192 : ℝ) ^ k ≤ (1 / 8192 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
          _ < 1 / 8192 := by norm_num
      calc (1 / 32768 : ℝ) ^ k
          = (1 / 8192 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := by
            rw [← mul_pow]; norm_num
        _ < (1 / 8192 : ℝ) * (1 / 4 : ℝ) ^ k :=
            mul_lt_mul_of_pos_right hstrict' (by positivity)
    linarith
  have hlt_root : (12 : ℝ) ^ k / (55 : ℝ) ^ d < (1 / 2 : ℝ) * Real.exp (-(n : ℝ) / 20) := by
    by_contra hge
    push Not at hge
    have hge12 := pow_le_pow_left₀ (by positivity) hge 12
    linarith
  exact lt_of_le_of_lt hprod_le hlt_root

private theorem sherstov_badProj_bound {n : ℕ} (hn : 100 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA_lb : Real.exp (-(n : ℝ) / 20) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (i : Fin (n / 2)) :
    let E := EuclideanSpace ℝ (Fin n)
    let γ : Measure E := stdGaussian E
    let μA : Measure E := (γ A)⁻¹ • γ.restrict A
    let πA : Measure (Fin (n / 2) → E) := Measure.pi fun _ => μA
    πA.real {X | ‖gramSchmidt ℝ X i‖ ^ 2 ≤ (n : ℝ) / 16} ≤ Real.exp (-(n : ℝ) / 5) := by
  intro E γ μA πA
  let k : ℕ := n / 2
  have hk_pos : 0 < k := by omega
  have hA_pos : 0 < γ.real A := lt_of_lt_of_le (Real.exp_pos _) hA_lb
  have hγA_ne0 : γ A ≠ 0 := by intro h0; simp [Measure.real, h0] at hA_pos
  have hγA_top : γ A ≠ ⊤ := measure_ne_top γ A
  have : IsProbabilityMeasure μA := ⟨by
    simp only [μA, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hγA_ne0 hγA_top⟩
  have : IsProbabilityMeasure πA := inferInstance
  have hk_eq : k = (k - 1) + 1 := by omega
  let eFin : Fin k ≃ Fin ((k - 1) + 1) := finCongr hk_eq
  let i' : Fin ((k - 1) + 1) := eFin i
  let φ : (Fin k → E) ≃ᵐ E × (Fin (k - 1) → E) :=
    (MeasurableEquiv.piCongrLeft (fun _ => E) eFin).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ => E) i')
  let νRest : Measure (Fin (k - 1) → E) := Measure.pi fun _ : Fin (k - 1) => μA
  have : IsProbabilityMeasure νRest := inferInstance
  have hmp : MeasurePreserving φ πA (μA.prod νRest) := by
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => E) eFin) πA
        (Measure.pi fun _ : Fin ((k - 1) + 1) => μA) :=
      measurePreserving_piCongrLeft (fun _ : Fin ((k - 1) + 1) => μA) eFin
    have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin ((k - 1) + 1) => μA) i'
    exact h2.comp h1
  let badP : Set (Fin k → E) := {X | ‖gramSchmidt ℝ X i‖ ^ 2 ≤ (n : ℝ) / 16}
  have hbadP_meas : MeasurableSet badP :=
    measurableSet_le ((measurable_gramSchmidt i).norm.pow_const 2) measurable_const
  let S' : Set (E × (Fin (k - 1) → E)) := φ.symm ⁻¹' badP
  have hS'_meas : MeasurableSet S' := hbadP_meas.preimage φ.symm.measurable
  have hmeas_eq : πA badP = (μA.prod νRest) S' := by
    rw [← hmp.map_eq, Measure.map_apply φ.measurable hS'_meas]
    congr 1; ext X; simp [S']
  have hfiber : ∀ Y : Fin (k - 1) → E,
      μA {x : E | (x, Y) ∈ S'} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) / 5)) := by
    intro Y
    let X0 : Fin k → E := φ.symm (0, Y)
    let V : Submodule ℝ E := Submodule.span ℝ (X0 '' Set.Iio i)
    have hV_dim : Module.finrank ℝ V ≤ k - 1 := by
      have hset : X0 '' Set.Iio i = ↑((Finset.Iio i).image X0) := by
        ext v; simp
      have h1 : Module.finrank ℝ V ≤ ((Finset.Iio i).image X0).card := by
        rw [show V = Submodule.span ℝ (↑((Finset.Iio i).image X0) : Set E) by simp only [V, hset]]
        exact (finrank_span_le_card _).trans (by simp)
      calc Module.finrank ℝ V ≤ ((Finset.Iio i).image X0).card := h1
        _ ≤ (Finset.Iio i).card := Finset.card_image_le
        _ = i.val := Fin.card_Iio i
        _ ≤ k - 1 := by omega
    have hVperp_dim : n / 2 ≤ Module.finrank ℝ Vᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal V
      rw [finrank_euclideanSpace_fin] at hsum
      omega
    have hsub_fiber :
        {x : E | (x, Y) ∈ S'} ⊆ {x : E | ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16} := by
      intro x hx
      let X : Fin k → E := φ.symm (x, Y)
      have hXi : X i = x := by
        have h1 := congrArg Prod.fst (φ.apply_symm_apply (x, Y))
        change ((MeasurableEquiv.piCongrLeft (fun _ => E) eFin) X) (eFin i) = x at h1
        rwa [MeasurableEquiv.piCongrLeft_apply_apply] at h1
      have hXlt : ∀ j < i, X j = X0 j := by
        intro j hj
        have hj_ne : eFin j ≠ i' := fun h => (ne_of_lt hj) (eFin.injective h)
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj_ne
        have hφX := congrArg (fun p => p.2 r) (φ.apply_symm_apply (x, Y))
        have hφ0 := congrArg (fun p => p.2 r) (φ.apply_symm_apply (0, Y))
        have hval : ∀ Z : Fin k → E, (φ Z).2 r = Z j := fun Z => by
          change ((MeasurableEquiv.piCongrLeft (fun _ => E) eFin) Z) (i'.succAbove r) = Z j
          rw [hr, MeasurableEquiv.piCongrLeft_apply_apply]
        rw [hval X] at hφX
        rw [hval X0] at hφ0
        exact hφX.trans hφ0.symm
      have hspan_eq : Submodule.span ℝ (X '' Set.Iio i) = V := by
        congr 1; ext v
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (hXlt j hj).symm⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, hXlt j hj⟩
      have hgs_eq : gramSchmidt ℝ X i = Vᗮ.starProjection x := by
        have hmem_perp : gramSchmidt ℝ X i ∈ Vᗮ := by
          rw [← hspan_eq]; exact gramSchmidt_mem_orthogonal_span_Iio ℝ X i
        have hsub_V : gramSchmidt ℝ X i - x ∈ V := by
          rw [← hspan_eq, ← hXi]; exact gramSchmidt_sub_mem_span_Iio ℝ X i
        have h1 := congrArg Vᗮ.starProjection (sub_add_cancel (gramSchmidt ℝ X i) x)
        rw [map_add, Submodule.starProjection_orthogonal_apply_eq_zero hsub_V, zero_add,
          Submodule.starProjection_eq_self_iff.mpr hmem_perp] at h1
        exact h1.symm
      have hx' : ‖gramSchmidt ℝ X i‖ ^ 2 ≤ (n : ℝ) / 16 := hx
      rwa [hgs_eq] at hx'
    have hμA_le :
        μA {x : E | ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16} ≤
          ENNReal.ofReal (Real.exp (-(n : ℝ) / 5)) := by
      calc μA {x : E | ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16}
          = (γ A)⁻¹ * γ ({x : E | ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16} ∩ A) := by
            dsimp only [μA]
            rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hA]
        _ ≤ (γ A)⁻¹ * γ {x : E | ‖Vᗮ.starProjection x‖ ^ 2 ≤ (n : ℝ) / 16} := by
            gcongr; exact Set.inter_subset_left
        _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) / 20)) *
              ENNReal.ofReal (Real.exp (-(n : ℝ) / 4)) := by
            refine mul_le_mul' ?_ ?_
            · have hrealA : (γ A).toReal = γ.real A := rfl
              rw [← ENNReal.ofReal_toReal hγA_top, hrealA, ← ENNReal.ofReal_inv_of_pos hA_pos]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [show Real.exp ((n : ℝ) / 20) = (Real.exp (-(n : ℝ) / 20))⁻¹ by
                rw [← Real.exp_neg]; congr 1; ring]
              exact (inv_le_inv₀ hA_pos (Real.exp_pos _)).mpr hA_lb
            · rw [← ENNReal.ofReal_toReal (measure_ne_top γ _)]
              exact ENNReal.ofReal_le_ofReal (stdGaussian_proj_norm_sq_le hn V hVperp_dim)
        _ = ENNReal.ofReal (Real.exp (-(n : ℝ) / 5)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; ring
    exact (measure_mono hsub_fiber).trans hμA_le
  have hprod_le : (μA.prod νRest) S' ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) / 5)) := by
    rw [Measure.prod_apply_symm hS'_meas]
    calc ∫⁻ Y, μA ((fun x => (x, Y)) ⁻¹' S') ∂νRest
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-(n : ℝ) / 5)) ∂νRest :=
          lintegral_mono fun Y => hfiber Y
      _ = ENNReal.ofReal (Real.exp (-(n : ℝ) / 5)) := by
          rw [lintegral_const, measure_univ, mul_one]
  rw [Measure.real, hmeas_eq]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto

private theorem sherstov_slab_cover_bound {n : ℕ} (hn : 100 ≤ n)
    (X : Fin (n / 2) → EuclideanSpace ℝ (Fin n))
    (hX_gs : ∀ i : Fin (n / 2), Real.sqrt n / 4 < ‖gramSchmidt ℝ X i‖)
    (B' : Set (EuclideanSpace ℝ (Fin n)))
    (hB'_card : ∀ y ∈ B',
      (Finset.univ.filter fun i : Fin (n / 2) => Real.sqrt n / 16 ≤ |⟪X i, y⟫_ℝ|).card ≤
        (n / 2) / 12) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real B' < (1 / 2 : ℝ) * Real.exp (-(n : ℝ) / 20) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let γ : Measure E := stdGaussian E
  let k : ℕ := n / 2
  let t : ℕ := k / 12
  let d : ℕ := k - t
  let slab : Finset (Fin k) → Set E := fun S =>
    {y | ∀ i ∈ S, |⟪X i, y⟫_ℝ| ≤ Real.sqrt n / 16}
  have hB'_sub : B' ⊆ ⋃ S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin k)), slab S := by
    intro y hy
    let goodIdx : Finset (Fin k) := Finset.univ.filter fun i => |⟪X i, y⟫_ℝ| < Real.sqrt n / 16
    have hbad_le := hB'_card y hy
    have hgood_ge : d ≤ goodIdx.card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (fun i => Real.sqrt n / 16 ≤ |⟪X i, y⟫_ℝ|)
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      have hEq : (Finset.univ.filter fun i => ¬ (Real.sqrt n / 16 ≤ |⟪X i, y⟫_ℝ|)) = goodIdx := by
        ext i; simp [goodIdx, not_le]
      rw [hEq] at hsum
      dsimp only [k, t, d] at *
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hgood_ge
    refine Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩, ?_⟩
    intro i hi
    exact le_of_lt (Finset.mem_filter.mp (hS_sub hi)).2
  have hslab_le : ∀ S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin k)),
      γ.real (slab S) ≤ (1 / 5 : ℝ) ^ d := by
    intro S hS
    have hS_card : S.card = d := (Finset.mem_powersetCard.mp hS).2
    let e : Fin d ↪o Fin k := S.orderEmbOfFin hS_card
    let x' : Fin d → E := fun a => X (e a)
    have hgs' : ∀ a : Fin d, Real.sqrt n / 4 ≤ ‖gramSchmidt ℝ x' a‖ := by
      intro a
      let W1 : Submodule ℝ E := Submodule.span ℝ (x' '' Set.Iio a)
      let W2 : Submodule ℝ E := Submodule.span ℝ (X '' Set.Iio (e a))
      have hW_le : W1 ≤ W2 := by
        refine Submodule.span_mono ?_
        rintro _ ⟨b, hb, rfl⟩
        exact ⟨e b, e.strictMono hb, rfl⟩
      have hgs1_eq : gramSchmidt ℝ x' a = W1ᗮ.starProjection (X (e a)) := by
        have hp : gramSchmidt ℝ x' a ∈ W1ᗮ := gramSchmidt_mem_orthogonal_span_Iio ℝ x' a
        have hs : gramSchmidt ℝ x' a - X (e a) ∈ W1 := gramSchmidt_sub_mem_span_Iio ℝ x' a
        have h1 := congrArg W1ᗮ.starProjection (sub_add_cancel (gramSchmidt ℝ x' a) (X (e a)))
        rw [map_add, Submodule.starProjection_orthogonal_apply_eq_zero hs, zero_add,
          Submodule.starProjection_eq_self_iff.mpr hp] at h1
        exact h1.symm
      have hgs2_eq : gramSchmidt ℝ X (e a) = W2ᗮ.starProjection (X (e a)) := by
        have hp : gramSchmidt ℝ X (e a) ∈ W2ᗮ := gramSchmidt_mem_orthogonal_span_Iio ℝ X (e a)
        have hs : gramSchmidt ℝ X (e a) - X (e a) ∈ W2 := gramSchmidt_sub_mem_span_Iio ℝ X (e a)
        have h1 := congrArg W2ᗮ.starProjection
          (sub_add_cancel (gramSchmidt ℝ X (e a)) (X (e a)))
        rw [map_add, Submodule.starProjection_orthogonal_apply_eq_zero hs, zero_add,
          Submodule.starProjection_eq_self_iff.mpr hp] at h1
        exact h1.symm
      have hnorm_le : ‖W2ᗮ.starProjection (X (e a))‖ ≤ ‖W1ᗮ.starProjection (X (e a))‖ := by
        have hcomp : W2ᗮ.starProjection (W1ᗮ.starProjection (X (e a))) =
            W2ᗮ.starProjection (X (e a)) := by
          have hsub_W1 : X (e a) - W1ᗮ.starProjection (X (e a)) ∈ W1 := by
            rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
            exact Submodule.starProjection_apply_mem W1 _
          have h0 : W2ᗮ.starProjection (X (e a) - W1ᗮ.starProjection (X (e a))) = 0 :=
            Submodule.starProjection_orthogonal_apply_eq_zero (hW_le hsub_W1)
          rw [map_sub, sub_eq_zero] at h0
          exact h0.symm
        calc ‖W2ᗮ.starProjection (X (e a))‖
            = ‖W2ᗮ.starProjection (W1ᗮ.starProjection (X (e a)))‖ := by rw [hcomp]
          _ ≤ ‖W1ᗮ.starProjection (X (e a))‖ := Submodule.norm_starProjection_apply_le _ _
      rw [hgs1_eq]
      exact (le_of_lt (hX_gs (e a))).trans (by rw [hgs2_eq]; exact hnorm_le)
    have hslab_eq : slab S = {y : E | ∀ a : Fin d, |⟪x' a, y⟫_ℝ| ≤ Real.sqrt n / 16} := by
      ext y
      simp only [slab, Set.mem_ofPred_eq, x']
      constructor
      · intro h a; exact h (e a) (Finset.orderEmbOfFin_mem S hS_card a)
      · intro h i hi
        have hmem : i ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin S hS_card]; exact hi
        rcases hmem with ⟨a, rfl⟩
        exact h a
    rw [hslab_eq]
    have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have h1 := stdGaussian_slab_le x' (ρ := Real.sqrt n / 4) (τ := Real.sqrt n / 16)
      (by positivity) (by positivity) hgs'
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ d)
    have hsimp :
        Real.sqrt (2 / Real.pi) * (Real.sqrt n / 16) / (Real.sqrt n / 4) =
          Real.sqrt (2 / Real.pi) / 4 := by
      field_simp [hn_pos.ne']
      ring
    rw [hsimp]
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hsq_le : (Real.sqrt (2 / Real.pi) / 4) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by norm_num : (0 : ℝ) < 4 ^ 2)]
      rw [div_le_iff₀ Real.pi_pos]
      linarith
    nlinarith [Real.sqrt_nonneg (2 / Real.pi)]
  have hB'_ub : γ.real B' ≤ (k.choose t : ℝ) * (1 / 5 : ℝ) ^ d := by
    let P : Finset (Finset (Fin k)) := Finset.powersetCard d Finset.univ
    have h1 : γ B' ≤ ∑ S ∈ P, γ (slab S) :=
      (measure_mono hB'_sub).trans (measure_biUnion_finset_le P slab)
    have hto := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun S _ =>
      measure_lt_top γ _).ne h1
    rw [ENNReal.toReal_sum (fun S _ => measure_ne_top γ _)] at hto
    have hcardP : P.card = k.choose t := by
      simp only [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_symm (by omega : t ≤ k)
    calc γ.real B' ≤ ∑ S ∈ P, γ.real (slab S) := hto
      _ ≤ ∑ _S ∈ P, (1 / 5 : ℝ) ^ d := Finset.sum_le_sum fun S hS => hslab_le S hS
      _ = (k.choose t : ℝ) * (1 / 5 : ℝ) ^ d := by simp [hcardP]
  exact lt_of_le_of_lt hB'_ub (choose_mul_fifth_pow_lt hn)

private theorem sherstov_exists_good_tuple {n : ℕ} (hn : 100 ≤ n)
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA_lb : Real.exp (-(n : ℝ) / 20) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hB_lb : Real.exp (-(n : ℝ) / 20) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real B)
    (hlt_ac :
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))).real
        {p | p.1 ∈ A ∧ p.2 ∈ B ∧ Real.sqrt n / 16 ≤ |⟪p.1, p.2⟫_ℝ|} <
      (1 / 100 : ℝ) * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A *
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real B) :
    let E := EuclideanSpace ℝ (Fin n)
    let γ : Measure E := stdGaussian E
    let μB : Measure E := (γ B)⁻¹ • γ.restrict B
    let badPair : Set (E × E) := {p | Real.sqrt n / 16 ≤ |⟪p.1, p.2⟫_ℝ|}
    ∃ X : Fin (n / 2) → E,
      (∀ i : Fin (n / 2), Real.sqrt n / 4 < ‖gramSchmidt ℝ X i‖) ∧
      ∫ y, (∑ i : Fin (n / 2), badPair.indicator (fun _ => (1 : ℝ)) (X i, y)) ∂μB <
        ((n / 2 : ℕ) : ℝ) / 25 := by
  classical
  intro E γ μB badPair
  let k : ℕ := n / 2
  have hk_pos : 0 < k := by omega
  have hA_pos : 0 < γ.real A := lt_of_lt_of_le (Real.exp_pos _) hA_lb
  have hB_pos : 0 < γ.real B := lt_of_lt_of_le (Real.exp_pos _) hB_lb
  have hγA_ne0 : γ A ≠ 0 := by intro h0; simp [Measure.real, h0] at hA_pos
  have hγB_ne0 : γ B ≠ 0 := by intro h0; simp [Measure.real, h0] at hB_pos
  have hγA_top : γ A ≠ ⊤ := measure_ne_top γ A
  have hγB_top : γ B ≠ ⊤ := measure_ne_top γ B
  let μA : Measure E := (γ A)⁻¹ • γ.restrict A
  have : IsProbabilityMeasure μA := ⟨by
    simp only [μA, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hγA_ne0 hγA_top⟩
  have : IsProbabilityMeasure μB := ⟨by
    simp only [μB, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hγB_ne0 hγB_top⟩
  let πA : Measure (Fin k → E) := Measure.pi fun _ : Fin k => μA
  have : IsProbabilityMeasure πA := inferInstance
  let badProj : Fin k → Set (Fin k → E) := fun i =>
    {X | ‖gramSchmidt ℝ X i‖ ^ 2 ≤ (n : ℝ) / 16}
  let badProjUnion : Set (Fin k → E) := ⋃ i : Fin k, badProj i
  have hbadProjUnion_le : πA.real badProjUnion < 1 / 4 := by
    have hsum : πA.real badProjUnion ≤ (k : ℝ) * Real.exp (-(n : ℝ) / 5) := by
      have hu : πA badProjUnion ≤ ∑ i : Fin k, πA (badProj i) := measure_iUnion_fintype_le πA _
      have hto := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun i _ =>
        measure_lt_top πA _).ne hu
      rw [ENNReal.toReal_sum (fun i _ => measure_ne_top πA _)] at hto
      calc πA.real badProjUnion ≤ ∑ i : Fin k, πA.real (badProj i) := hto
        _ ≤ ∑ _i : Fin k, Real.exp (-(n : ℝ) / 5) :=
            Finset.sum_le_sum fun i _ => sherstov_badProj_bound hn hA hA_lb i
        _ = (k : ℝ) * Real.exp (-(n : ℝ) / 5) := by simp
    have hexp_lb : ((n : ℝ) / 15) ^ 3 ≤ Real.exp ((n : ℝ) / 5) := by
      have h1 : (n : ℝ) / 15 ≤ Real.exp ((n : ℝ) / 15) := by
        linarith [Real.add_one_le_exp ((n : ℝ) / 15)]
      calc ((n : ℝ) / 15) ^ 3 ≤ (Real.exp ((n : ℝ) / 15)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1 3
        _ = Real.exp ((n : ℝ) / 5) := by rw [← Real.exp_nat_mul]; ring_nf
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * k ≤ n := by omega
      have : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (10000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn3 : 2 * (n : ℝ) < ((n : ℝ) / 15) ^ 3 := by nlinarith
    have hstrict : (k : ℝ) * Real.exp (-(n : ℝ) / 5) < 1 / 4 := by
      rw [show -(n : ℝ) / 5 = -((n : ℝ) / 5) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_lt_iff₀ (Real.exp_pos _)]
      nlinarith
    exact lt_of_le_of_lt hsum hstrict
  have hbadPair_meas : MeasurableSet badPair :=
    measurableSet_le measurable_const
      ((continuous_abs.comp (continuous_inner (𝕜 := ℝ))).measurable)
  let badInd : E → E → ℝ := fun x y => badPair.indicator (fun _ => (1 : ℝ)) (x, y)
  let f : (Fin k → E) → ℝ := fun X => ∫ y, (∑ i : Fin k, badInd (X i) y) ∂μB
  have hf_nonneg : ∀ X, 0 ≤ f X := fun X =>
    integral_nonneg fun y => Finset.sum_nonneg fun i _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hbadInd_meas : Measurable (fun p : E × E => badInd p.1 p.2) :=
    measurable_const.indicator hbadPair_meas
  have hbadInd_le1 : ∀ x y, ‖badInd x y‖ ≤ 1 := fun x y => by
    simp only [badInd, Set.indicator]
    split_ifs <;> norm_num
  have hcoord_int : ∀ i : Fin k,
      ∫ X, (∫ y, badInd (X i) y ∂μB) ∂πA = (μA.prod μB).real badPair := by
    intro i
    have hprod_int : Integrable (fun p : E × E => badInd p.1 p.2) (μA.prod μB) :=
      Integrable.of_bound hbadInd_meas.aestronglyMeasurable 1
        (ae_of_all _ fun p => hbadInd_le1 p.1 p.2)
    have hinner_meas : Measurable fun x : E => ∫ y, badInd x y ∂μB :=
      hbadInd_meas.stronglyMeasurable.integral_prod_right.measurable
    have hmp_eval := measurePreserving_eval (fun _ : Fin k => μA) i
    calc ∫ X, (∫ y, badInd (X i) y ∂μB) ∂πA
        = ∫ x, (∫ y, badInd x y ∂μB) ∂μA := by
          rw [← hmp_eval.map_eq, integral_map hmp_eval.measurable.aemeasurable
            hinner_meas.aestronglyMeasurable]
      _ = ∫ p, badInd p.1 p.2 ∂(μA.prod μB) := (integral_prod _ hprod_int).symm
      _ = (μA.prod μB).real badPair := by
          simp only [badInd, Prod.mk.eta]
          exact integral_indicator_one hbadPair_meas
  have hf_eq : f = fun X => ∑ i : Fin k, ∫ y, badInd (X i) y ∂μB := by
    funext X
    refine integral_finsetSum _ fun i _ => ?_
    exact Integrable.of_bound
      ((hbadInd_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
      (ae_of_all _ fun y => hbadInd_le1 (X i) y)
  have hf_term_int : ∀ i : Fin k, Integrable (fun X : Fin k → E => ∫ y, badInd (X i) y ∂μB) πA := by
    intro i
    have hm : Measurable fun X : Fin k → E => ∫ y, badInd (X i) y ∂μB :=
      (hbadInd_meas.stronglyMeasurable.integral_prod_right.measurable).comp
        (measurable_pi_apply i)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
    calc ∫ y, badInd (X i) y ∂μB ≤ ∫ _y, (1 : ℝ) ∂μB := by
          refine integral_mono_of_nonneg (ae_of_all _ fun y =>
            Set.indicator_nonneg (fun _ _ => zero_le_one) _) (integrable_const 1)
            (ae_of_all _ fun y => ?_)
          simp only [badInd, Set.indicator]; split_ifs <;> norm_num
      _ = 1 := by simp
  have hf_int_eq : ∫ X, f X ∂πA = (k : ℝ) * (μA.prod μB).real badPair := by
    rw [hf_eq, integral_finsetSum _ fun i _ => hf_term_int i]
    simp only [hcoord_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hμAB_pair : (μA.prod μB).real badPair < 1 / 100 := by
    have hprod_eq : μA.prod μB = (γ A * γ B)⁻¹ • (γ.prod γ).restrict (A ×ˢ B) := by
      dsimp only [μA, μB]
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        ENNReal.mul_inv (Or.inl hγA_ne0) (Or.inl hγA_top), mul_comm (γ A)⁻¹ (γ B)⁻¹,
        Measure.prod_restrict]
    have hset : badPair ∩ A ×ˢ B =
        {p | p.1 ∈ A ∧ p.2 ∈ B ∧ Real.sqrt n / 16 ≤ |⟪p.1, p.2⟫_ℝ|} := by
      ext ⟨x, y⟩
      simp only [badPair, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod]
      tauto
    have hreal_eq :
        (μA.prod μB).real badPair =
          (γ.real A * γ.real B)⁻¹ *
            (γ.prod γ).real {p | p.1 ∈ A ∧ p.2 ∈ B ∧ Real.sqrt n / 16 ≤ |⟪p.1, p.2⟫_ℝ|} := by
      rw [Measure.real, hprod_eq, smul_apply, smul_eq_mul,
        Measure.restrict_apply' (hA.prod hB), hset, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_mul]
      rfl
    rw [hreal_eq, inv_mul_lt_iff₀ (mul_pos hA_pos hB_pos)]
    linarith
  have hf_int_lt : ∫ X, f X ∂πA < (k : ℝ) / 100 := by
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    rw [hf_int_eq]; nlinarith
  have hf_int : Integrable f πA := by
    rw [hf_eq]; exact integrable_finsetSum _ fun i _ => hf_term_int i
  have hbadCnt_lt : πA.real {X | (k : ℝ) / 25 ≤ f X} < 1 / 4 := by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf_nonneg) hf_int ((k : ℝ) / 25)
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    nlinarith
  have hexists_X : ∃ X : Fin k → E, X ∉ badProjUnion ∧ f X < (k : ℝ) / 25 := by
    by_contra hnone
    push Not at hnone
    have huniv : (Set.univ : Set (Fin k → E)) ⊆ badProjUnion ∪ {X | (k : ℝ) / 25 ≤ f X} := by
      intro X _
      by_cases h1 : X ∈ badProjUnion
      · exact Or.inl h1
      · exact Or.inr (hnone X h1)
    have h1 : (1 : ℝ) ≤ πA.real badProjUnion + πA.real {X | (k : ℝ) / 25 ≤ f X} := by
      calc (1 : ℝ) = πA.real Set.univ := by simp
        _ ≤ πA.real (badProjUnion ∪ {X | (k : ℝ) / 25 ≤ f X}) :=
            measureReal_mono huniv (measure_ne_top πA _)
        _ ≤ πA.real badProjUnion + πA.real {X | (k : ℝ) / 25 ≤ f X} :=
            measureReal_union_le _ _
    linarith
  rcases hexists_X with ⟨X, hX_proj, hX_f⟩
  refine ⟨X, ?_, hX_f⟩
  intro i
  have hnot : ¬ (‖gramSchmidt ℝ X i‖ ^ 2 ≤ (n : ℝ) / 16) :=
    fun h => hX_proj (Set.mem_iUnion.mpr ⟨i, h⟩)
  push Not at hnot
  have hsq : (Real.sqrt n / 4) ^ 2 = (n : ℝ) / 16 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num
  nlinarith [norm_nonneg (gramSchmidt ℝ X i), Real.sqrt_nonneg n]

/-- **Sherstov's Gaussian rectangle anti-concentration theorem**: for `n ≥ 100` and measurable sets
`A, B ⊆ EuclideanSpace ℝ (Fin n)` with `γ(A), γ(B) ≥ exp (-n / 20)`, at least a `1 / 100` fraction
of pairs `(x, y) ∈ A × B` under `γ × γ` satisfy `|⟪x, y⟫| ≥ √n / 16`. -/
theorem sherstov_gaussian_rect_anticonc {n : ℕ} (hn : 100 ≤ n)
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA_lb : Real.exp (-(n : ℝ) / 20) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hB_lb : Real.exp (-(n : ℝ) / 20) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real B) :
    (1 / 100 : ℝ) * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A *
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real B ≤
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))).real
        {p | p.1 ∈ A ∧ p.2 ∈ B ∧ Real.sqrt n / 16 ≤ |⟪p.1, p.2⟫_ℝ|} := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let γ : Measure E := stdGaussian E
  let k : ℕ := n / 2
  have hB_pos : 0 < γ.real B := lt_of_lt_of_le (Real.exp_pos _) hB_lb
  have hγB_ne0 : γ B ≠ 0 := by intro h0; simp [Measure.real, h0] at hB_pos
  have hγB_top : γ B ≠ ⊤ := measure_ne_top γ B
  let μB : Measure E := (γ B)⁻¹ • γ.restrict B
  have : IsProbabilityMeasure μB := ⟨by
    simp only [μB, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hγB_ne0 hγB_top⟩
  have hrel_gen : ∀ T : Set E, γ.real (B ∩ T) = γ.real B * μB.real T := by
    intro T
    dsimp only [μB]
    rw [Measure.real, Measure.real, Measure.real, smul_apply, smul_eq_mul,
      Measure.restrict_apply' hB, ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm]
    have hB_toReal_ne : (γ B).toReal ≠ 0 := hB_pos.ne'
    field_simp [hB_toReal_ne]
  by_contra hlt_ac
  push Not at hlt_ac
  obtain ⟨X, hX_gs, hX_f⟩ := sherstov_exists_good_tuple hn hA hB hA_lb hB_lb hlt_ac
  let badPair : Set (E × E) := {p | Real.sqrt n / 16 ≤ |⟪p.1, p.2⟫_ℝ|}
  let badInd : E → E → ℝ := fun x y => badPair.indicator (fun _ => (1 : ℝ)) (x, y)
  have hbad_y_meas : ∀ x : E, Measurable (fun y : E => badInd x y) := by
    intro x
    have heq : (fun y : E => badInd x y) =
        {y : E | Real.sqrt n / 16 ≤ |⟪x, y⟫_ℝ|}.indicator (fun _ => (1 : ℝ)) := by
      funext y; simp [badInd, badPair, Set.indicator]
    rw [heq]
    exact measurable_const.indicator (measurableSet_le measurable_const (by fun_prop))
  have hbadInd_le1 : ∀ x y, ‖badInd x y‖ ≤ 1 := fun x y => by
    simp only [badInd, Set.indicator]
    split_ifs <;> norm_num
  let t : ℕ := k / 12
  let g : E → ℝ := fun y => ∑ i : Fin k, badInd (X i) y
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y =>
    Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hg_meas : Measurable g :=
    Finset.measurable_sum (Finset.univ : Finset (Fin k)) fun i _ => hbad_y_meas (X i)
  have hg_int : Integrable g μB := by
    refine integrable_finsetSum (Finset.univ : Finset (Fin k)) fun i _ => ?_
    exact Integrable.of_bound (hbad_y_meas (X i)).aestronglyMeasurable
      1 (ae_of_all _ fun y => hbadInd_le1 (X i) y)
  have hmarkov_B : μB.real {y | ((t + 1 : ℕ) : ℝ) ≤ g y} < 1 / 2 := by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hg_nonneg) hg_int ((t + 1 : ℕ) : ℝ)
    have ht_gt : (k : ℝ) / 12 < ((t + 1 : ℕ) : ℝ) := by
      have : k < 12 * (t + 1) := by omega
      have : (k : ℝ) < 12 * ((t + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hfx : ∫ y, g y ∂μB < (k : ℝ) / 25 := hX_f
    nlinarith [measureReal_nonneg (μ := μB) (s := {y | ((t + 1 : ℕ) : ℝ) ≤ g y})]
  let B' : Set E := B ∩ {y | g y < ((t + 1 : ℕ) : ℝ)}
  have hB'_lb : (1 / 2 : ℝ) * Real.exp (-(n : ℝ) / 20) ≤ γ.real B' := by
    have hμB_compl : 1 / 2 < μB.real {y | g y < ((t + 1 : ℕ) : ℝ)} := by
      have hcompl : {y | g y < ((t + 1 : ℕ) : ℝ)} = {y | ((t + 1 : ℕ) : ℝ) ≤ g y}ᶜ := by
        ext y; simp [not_le]
      have hmeas_ge : MeasurableSet {y | ((t + 1 : ℕ) : ℝ) ≤ g y} :=
        measurableSet_le measurable_const hg_meas
      rw [hcompl, measureReal_compl hmeas_ge]
      have huniv : μB.real Set.univ = 1 := by simp [Measure.real]
      linarith
    have hrel : γ.real B' = γ.real B * μB.real {y | g y < ((t + 1 : ℕ) : ℝ)} :=
      hrel_gen {y | g y < ((t + 1 : ℕ) : ℝ)}
    rw [hrel]
    nlinarith [Real.exp_pos (-(n : ℝ) / 20)]
  have hB'_card : ∀ y ∈ B',
      (Finset.univ.filter fun i : Fin k => Real.sqrt n / 16 ≤ |⟪X i, y⟫_ℝ|).card ≤ t := by
    intro y hy
    have hg_card :
        g y = ((Finset.univ.filter fun i : Fin k => Real.sqrt n / 16 ≤ |⟪X i, y⟫_ℝ|).card : ℝ) := by
      simp only [g, badInd, badPair, Set.indicator, Set.mem_ofPred_eq, Finset.sum_boole]
    have hlt_r : ((Finset.univ.filter fun i : Fin k =>
        Real.sqrt n / 16 ≤ |⟪X i, y⟫_ℝ|).card : ℝ) < ((t + 1 : ℕ) : ℝ) := by
      rw [← hg_card]; exact hy.2
    have hlt_n : (Finset.univ.filter fun i : Fin k =>
        Real.sqrt n / 16 ≤ |⟪X i, y⟫_ℝ|).card < t + 1 := by
      exact_mod_cast hlt_r
    exact Nat.lt_succ_iff.mp hlt_n
  have hB'_ub := sherstov_slab_cover_bound hn X hX_gs B' (fun y hy => by
    convert hB'_card y hy)
  linarith

end Papers.arxiv_2604_18014
