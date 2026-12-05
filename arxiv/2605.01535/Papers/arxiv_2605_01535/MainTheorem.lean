module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Hencl, Yi Ru-Ya Zhang, "Bounded
   continuous weak quasiregular mappings that fail to be quasiregular", arXiv:2605.01535 (v1),
   https://arxiv.org/abs/2605.01535, DOI: https://doi.org/10.1090/proc/17827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01535.IteratedSobolev

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Main Counterexample: Bounded Continuous Weakly Quasiregular Maps Failing Quasiregularity

This module formalizes Theorem 1.2 (`\label{main thm}`) and the refutation of the weak $L^{nK}$
Iwaniec–Martin conjecture (`\eqref{weak IM}`) from Stanislav Hencl and Yi Ru-Ya Zhang, *Bounded
Continuous weak quasiregular mappings that fail to be quasiregular* (`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`, lines 245–263 and 366–467):

1. **Failure of critical $W^{1,n}_{\mathrm{loc}}$ regularity**
   (`Papers.«arxiv-2605.01535».not_memW1pLoc_critical_iteratedLimit`):
   although the iterated radial-inversion limit $F$ has nonpositive weak Jacobian determinant
   $\det DF \le 0$ almost everywhere on $\Omega$, on the outer annulus of any packing ball $B_{0,0}$
   it coincides with a radial inversion mapping $\Phi$ of degree $+1$ on concentric spheres
   $S(c_{0,0}, R) \subset B_{0,0} \setminus \overline{B}(c_{0,0}, a r_{0,0})$. Applying the ball
   Gauss–Green cofactor pullback identity (`Sobolev.setIntegral_sphere_adjugate_eq_ball_det`) to
   interior mollifications $F_\delta$ yields
   $$n \int_{B(c_{0,0}, R)} \det DF_\delta\,dx
     = \int_{S(c_{0,0}, R)} \langle (\mathrm{adj} DF_\delta)(F_\delta - c_{0,0}),
       R^{-1}(y - c_{0,0}) \rangle\,d\mathcal{H}^{n-1}(y) > 0$$
   in the limit $\delta \to 0^+$, contradicting $\int_{B(c_{0,0}, R)} \det DF\,dx \le 0$ if
   $F \in W^{1,n}_{\mathrm{loc}}(\Omega; E)$.
2. **Main theorem** (`Papers.«arxiv-2605.01535».theorem_main`, Theorem 1.2):
   for every $n \ge 3$, every nonempty bounded open set $\Omega \subset E$, every $K \ge 1$, and
   every $p \in (1, \frac{nK}{K+1})$, there exists a weakly $K$-quasiregular mapping
   $f \in W^{1,p}(\Omega; E) \cap C(\Omega; E) \cap L^\infty(\Omega; E)$ which is not
   quasiregular ($f \notin W^{1,n}_{\mathrm{loc}}(\Omega; E)$, hence not $K'$-quasiregular for any
   $K'$).
3. **Disproof of the $L^{nK}_{\mathrm{loc}}$ Iwaniec–Martin conjecture**
   (`Papers.«arxiv-2605.01535».not_iwaniecMartinWeakLpConjecture`, eq. (1.1)).

## Main declarations

* `Papers.«arxiv-2605.01535».not_memW1pLoc_critical_iteratedLimit`.
* `Papers.«arxiv-2605.01535».theorem_main`.
* `Papers.«arxiv-2605.01535».not_iwaniecMartinWeakLpConjecture`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 245–248 (`\eqref{weak IM}`): `not_iwaniecMartinWeakLpConjecture`.
  * Lines 258–263 (`\begin{thm}\label{main thm}`): `theorem_main`.
  * Lines 442–443: `not_memW1pLoc_critical_iteratedLimit`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped Convolution ENNReal InnerProductSpace Matrix.Norms.Operator MeasureTheory NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section DeterminantAndDegreeObstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Local Lipschitz bound for the determinant on continuous linear endomorphisms:
`|L₁.det - L₂.det| ≤ n * (‖L₁‖ + ‖L₂‖)^(n - 1) * ‖L₁ - L₂‖`. -/
private lemma abs_det_sub_det_le (L₁ L₂ : E →L[ℝ] E) :
    |L₁.det - L₂.det| ≤
      (finrank ℝ E : ℝ) ^ 2 * (‖L₁‖ + ‖L₂‖) ^ (finrank ℝ E - 1) * ‖L₁ - L₂‖ := by
  cases hn : finrank ℝ E with
  | zero =>
    have : Subsingleton E := finrank_zero_iff.1 hn
    have hL : L₁ = L₂ := ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ _
    simp [hL]
  | succ m =>
    rw [Nat.add_sub_cancel m 1]
    let b : OrthonormalBasis (Fin (m + 1)) ℝ E :=
      (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
    let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      LinearMap.toMatrix b.toBasis b.toBasis (L₁ : E →ₗ[ℝ] E)
    let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      LinearMap.toMatrix b.toBasis b.toBasis (L₂ : E →ₗ[ℝ] E)
    have hdet₁ : L₁.det = M₁.det := by
      change LinearMap.det L₁.toLinearMap = M₁.det
      rw [← LinearMap.det_toMatrix b.toBasis]
    have hdet₂ : L₂.det = M₂.det := by
      change LinearMap.det L₂.toLinearMap = M₂.det
      rw [← LinearMap.det_toMatrix b.toBasis]
    let φ : ℝ → ℝ := fun t ↦ ((1 - t) • M₂ + t • M₁).det
    have hφ0 : φ 0 = L₂.det := by simp [φ, hdet₂]
    have hφ1 : φ 1 = L₁.det := by simp [φ, hdet₁]
    have hhasDeriv : ∀ t : ℝ, HasDerivAt φ
        (Matrix.trace (((1 - t) • M₂ + t • M₁).adjugate * (M₁ - M₂))) t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ (1 - s) • M₂ + s • M₁) (M₁ - M₂) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • M₂) ((-1 : ℝ) • M₂) t :=
          ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const M₂
        have h2 : HasDerivAt (fun s : ℝ ↦ s • M₁) ((1 : ℝ) • M₁) t :=
          (hasDerivAt_id t).smul_const M₁
        have h12 := h1.add h2
        have heq_f : (fun s : ℝ ↦ (1 - s) • M₂ + s • M₁) =
            (fun s : ℝ ↦ (1 - s) • M₂) + (fun s : ℝ ↦ s • M₁) := rfl
        have heq_d : (-1 : ℝ) • M₂ + (1 : ℝ) • M₁ = M₁ - M₂ := by
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
          ring
        rwa [heq_f, ← heq_d]
      have hcomp := (Matrix.differentiable_det ((1 - t) • M₂ + t • M₁)).hasFDerivAt.comp_hasDerivAt
        t hline
      exact hcomp.congr_deriv (Matrix.fderiv_det_apply_adjugate _ _)
    have hderiv_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖Matrix.trace (((1 - t) • M₂ + t • M₁).adjugate * (M₁ - M₂))‖ ≤
          ((m + 1 : ℕ) : ℝ) ^ 2 * (‖L₁‖ + ‖L₂‖) ^ m * ‖L₁ - L₂‖ := fun t ht ↦ by
      let At : E →L[ℝ] E := (1 - t) • L₂ + t • L₁
      have hAt_mat : (1 - t) • M₂ + t • M₁ =
          LinearMap.toMatrix b.toBasis b.toBasis (At : E →ₗ[ℝ] E) := by
        ext i j
        simp [M₁, M₂, At, LinearMap.toMatrix_apply, b.repr_apply_apply]
      have hM_diff : M₁ - M₂ =
          LinearMap.toMatrix b.toBasis b.toBasis ((L₁ - L₂ : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
        ext i j
        simp [M₁, M₂, LinearMap.toMatrix_apply, b.repr_apply_apply]
      have hadj_mat : ((1 - t) • M₂ + t • M₁).adjugate =
          LinearMap.toMatrix b.toBasis b.toBasis (At.adjugate : E →ₗ[ℝ] E) := by
        rw [hAt_mat, ← ContinuousLinearMap.toMatrix_adjugate b.toBasis At]
      have htr_eq : Matrix.trace (((1 - t) • M₂ + t • M₁).adjugate * (M₁ - M₂)) =
          ∑ i : Fin (m + 1), ⟪b i, (At.adjugate.comp (L₁ - L₂)) (b i)⟫_ℝ := by
        rw [hadj_mat, hM_diff, ← LinearMap.toMatrix_mul, Matrix.trace]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
        exact b.repr_apply_apply ((At.adjugate.comp (L₁ - L₂)) (b i)) i
      have hAt_norm : ‖At‖ ≤ ‖L₁‖ + ‖L₂‖ := by
        calc ‖At‖ ≤ ‖(1 - t) • L₂‖ + ‖t • L₁‖ := norm_add_le _ _
          _ = (1 - t) * ‖L₂‖ + t * ‖L₁‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
                Real.norm_of_nonneg ht.1]
          _ ≤ 1 * ‖L₂‖ + 1 * ‖L₁‖ := add_le_add
              (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
          _ = ‖L₁‖ + ‖L₂‖ := by ring
      have hadj_norm : ‖At.adjugate‖ ≤ ((m + 1 : ℕ) : ℝ) * (‖L₁‖ + ‖L₂‖) ^ m := by
        have h1 := ContinuousLinearMap.opNorm_adjugate_le At
        rw [hn, Nat.add_sub_cancel m 1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hAt_norm m) (Nat.cast_nonneg _))
      rw [htr_eq, Real.norm_eq_abs]
      calc |∑ i : Fin (m + 1), ⟪b i, (At.adjugate.comp (L₁ - L₂)) (b i)⟫_ℝ|
          ≤ ∑ i : Fin (m + 1), |⟪b i, (At.adjugate.comp (L₁ - L₂)) (b i)⟫_ℝ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (m + 1), ((m + 1 : ℕ) : ℝ) * (‖L₁‖ + ‖L₂‖) ^ m * ‖L₁ - L₂‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc |⟪b i, (At.adjugate.comp (L₁ - L₂)) (b i)⟫_ℝ|
                ≤ ‖b i‖ * ‖(At.adjugate.comp (L₁ - L₂)) (b i)‖ := abs_real_inner_le_norm _ _
              _ = ‖At.adjugate ((L₁ - L₂) (b i))‖ := by simp [b.norm_eq_one]
              _ ≤ ‖At.adjugate‖ * ‖(L₁ - L₂) (b i)‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖At.adjugate‖ * (‖L₁ - L₂‖ * ‖b i‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ ((m + 1 : ℕ) : ℝ) * (‖L₁‖ + ‖L₂‖) ^ m * ‖L₁ - L₂‖ := by
                  rw [b.norm_eq_one, mul_one]
                  exact mul_le_mul_of_nonneg_right hadj_norm (norm_nonneg _)
        _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (‖L₁‖ + ‖L₂‖) ^ m * ‖L₁ - L₂‖ := by simp; ring
    have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hhasDeriv t).hasDerivWithinAt) hderiv_bd (convex_Icc 0 1)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    simpa [Real.norm_eq_abs, hφ1, hφ0] using hmean

omit [MeasurableSpace E] [BorelSpace E] in
/-- Action of the adjugate of `radialInversionDeriv c₀ r₀ 1 α y` on the radial vector `y - c₀`
for `y ∈ sphere c₀ R`: `(DΦ(y)).adjugate (y - c₀) = ((r₀ / R)^α)^(n - 1) • (y - c₀)`. -/
private lemma radialInversionDeriv_adjugate_radial (hn : 1 ≤ finrank ℝ E)
    (c₀ : E) {r₀ R α : ℝ} (hr₀ : 0 < r₀) (hR : 0 < R) (hα : 1 < α)
    {y : E} (hy : y ∈ sphere c₀ R) :
    (radialInversionDeriv c₀ r₀ 1 α y).adjugate (y - c₀) =
      (((r₀ / R) ^ α) ^ (finrank ℝ E - 1)) • (y - c₀) := by
  have hnorm_y : ‖y - c₀‖ = R := by simpa [dist_eq_norm] using hy
  have hy_ne : y ≠ c₀ := by
    intro hceq; rw [hceq, sub_self, norm_zero] at hnorm_y; linarith
  set lam : ℝ := (r₀ / R) ^ α
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (div_pos hr₀ hR) _
  have hDF_rad : radialInversionDeriv c₀ r₀ 1 α y (y - c₀) = (lam * (1 - α)) • (y - c₀) := by
    rw [radialInversionDeriv_self_sub c₀ r₀ 1 α hy_ne, hnorm_y, one_mul]
  have hdet_eq : (radialInversionDeriv c₀ r₀ 1 α y).det = (1 - α) * lam ^ finrank ℝ E := by
    rw [det_radialInversionDeriv hn c₀ r₀ 1 α hy_ne]
    simp [hnorm_y, lam]
  have hadj_mul : ((1 - α) * lam) • ((radialInversionDeriv c₀ r₀ 1 α y).adjugate (y - c₀)) =
      ((1 - α) * lam) • (lam ^ (finrank ℝ E - 1) • (y - c₀)) := by
    calc ((1 - α) * lam) • ((radialInversionDeriv c₀ r₀ 1 α y).adjugate (y - c₀))
        = (radialInversionDeriv c₀ r₀ 1 α y).adjugate ((lam * (1 - α)) • (y - c₀)) := by
            rw [map_smul]; congr 1; ring
      _ = ((radialInversionDeriv c₀ r₀ 1 α y).adjugate.comp
            (radialInversionDeriv c₀ r₀ 1 α y)) (y - c₀) := by
            rw [← hDF_rad]; rfl
      _ = (radialInversionDeriv c₀ r₀ 1 α y).det • (y - c₀) := by
            rw [ContinuousLinearMap.adjugate_comp_self]; rfl
      _ = ((1 - α) * lam ^ finrank ℝ E) • (y - c₀) := by rw [hdet_eq]
      _ = ((1 - α) * lam) • (lam ^ (finrank ℝ E - 1) • (y - c₀)) := by
            rw [← mul_smul, mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  have hne : (1 - α) * lam ≠ 0 := mul_ne_zero (by linarith) hlam_pos.ne'
  exact smul_right_injective E hne hadj_mul

/-- Strict positivity of the sphere Gauss–Green flux of the radial inversion mapping `Φ` on
`sphere c₀ R`. -/
private lemma setIntegral_sphere_radialInversion_adjugate_pos (hn : 2 ≤ finrank ℝ E)
    (c₀ : E) {r₀ R α : ℝ} (hr₀ : 0 < r₀) (hR : 0 < R) (hα : 1 < α) :
    0 < ∫ y in sphere c₀ R,
      ⟪(fderiv ℝ (radialInversion c₀ r₀ c₀ 1 α) y).adjugate
          (radialInversion c₀ r₀ c₀ 1 α y - c₀),
        R⁻¹ • (y - c₀)⟫_ℝ ∂μHE[finrank ℝ E - 1] := by
  have hdim_pos : 0 < finrank ℝ E := Nat.lt_of_lt_of_le (by decide) hn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  set lam : ℝ := (r₀ / R) ^ α
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (div_pos hr₀ hR) _
  have hcongr : EqOn
      (fun y ↦ ⟪(fderiv ℝ (radialInversion c₀ r₀ c₀ 1 α) y).adjugate
          (radialInversion c₀ r₀ c₀ 1 α y - c₀), R⁻¹ • (y - c₀)⟫_ℝ)
      (fun _ ↦ lam ^ finrank ℝ E * R) (sphere c₀ R) := by
    intro y hy
    have hnorm_y : ‖y - c₀‖ = R := by simpa [dist_eq_norm] using hy
    have hy_ne : y ≠ c₀ := by
      intro hceq; rw [hceq, sub_self, norm_zero] at hnorm_y; linarith
    have hΦy : radialInversion c₀ r₀ c₀ 1 α y - c₀ = lam • (y - c₀) := by
      rw [radialInversion_def, add_sub_cancel_left, hnorm_y, one_mul]
    have hDFy : fderiv ℝ (radialInversion c₀ r₀ c₀ 1 α) y =
        radialInversionDeriv c₀ r₀ 1 α y :=
      (hasFDerivAt_radialInversion hr₀ c₀ 1 α hy_ne).fderiv
    dsimp only
    rw [hΦy, hDFy, map_smul,
      radialInversionDeriv_adjugate_radial (by omega) c₀ hr₀ hR hα hy,
      ← mul_smul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ finrank ℝ E),
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm_y]
    have hR0 : R ≠ 0 := hR.ne'
    field_simp [hR0]
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet hcongr, setIntegral_const]
  have hsph_pos : 0 < μHE[finrank ℝ E - 1].real (sphere c₀ R) := by
    rw [Measure.real, TauCeti.euclideanHausdorffMeasure_sphere c₀ hR,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le]
    have hω_pos : 0 < volume.real (ball (0 : E) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne'
        measure_ball_lt_top.ne
    have hn_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.2 hdim_pos
    exact mul_pos (mul_pos hn_pos hω_pos) (pow_pos hR _)
  exact smul_pos hsph_pos (mul_pos (pow_pos hlam_pos _) hR)

/-- Uniform convergence on `sphere c₀ R` of normalized-bump averages against a continuous map on
`ball c₀ (R + ε) \ closedBall c₀ (R - ε)`. -/
private lemma tendstoUniformlyOn_normedBump_sphere {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (c₀ : E) {R ε : ℝ} (hε : 0 < ε)
    {G : E → Y} (hG_cont : ContinuousOn G (ball c₀ (R + ε) \ closedBall c₀ (R - ε)))
    {φ : ℕ → ContDiffBump (0 : E)} (hφ_out : ∀ m, (φ m).rOut < ε / 2)
    (hφ_lim : Tendsto (fun m ↦ (φ m).rOut) atTop (𝓝 0))
    {Gm : ℕ → E → Y}
    (hGm_eq : ∀ m, ∀ y ∈ sphere c₀ R,
      Gm m y = ∫ t, (φ m).normed volume t • G (y - t)) :
    TendstoUniformlyOn Gm G atTop (sphere c₀ R) := by
  let U_ann : Set E := ball c₀ (R + ε) \ closedBall c₀ (R - ε)
  have hU_open : IsOpen U_ann := isOpen_ball.sdiff isClosed_closedBall
  let K : Set E := closedBall c₀ (R + ε / 2) \ ball c₀ (R - ε / 2)
  have hK_comp : IsCompact K := (isCompact_closedBall c₀ (R + ε / 2)).diff isOpen_ball
  have hK_sub : K ⊆ U_ann := by
    intro z hz
    have hz1 : ‖z - c₀‖ ≤ R + ε / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz.1
    have hz2 : R - ε / 2 ≤ ‖z - c₀‖ := by
      simpa [mem_ball, dist_eq_norm, not_lt] using hz.2
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]; linarith
    · rw [mem_closedBall, dist_eq_norm, not_le]; linarith
  have hG_uc : UniformContinuousOn G K :=
    hK_comp.uniformContinuousOn_of_continuous (hG_cont.mono hK_sub)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨δ', hδ', hδ'_uc⟩ := Metric.uniformContinuousOn_iff.1 hG_uc (η / 2) (half_pos hη)
  filter_upwards [hφ_lim.eventually (gt_mem_nhds hδ')] with m hm y hy
  have hy_norm : ‖y - c₀‖ = R := by simpa [dist_eq_norm] using hy
  have hyK : y ∈ K := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, hy_norm]; linarith
    · rw [mem_ball, dist_eq_norm, hy_norm, not_lt]; linarith
  have hsub_K : ∀ t ∈ closedBall (0 : E) (φ m).rOut, y - t ∈ K := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm, sub_zero] at ht
    have h1 : ‖(y - t) - c₀‖ ≤ R + (φ m).rOut := by
      calc ‖(y - t) - c₀‖ = ‖(y - c₀) - t‖ := by congr 1; abel
        _ ≤ ‖y - c₀‖ + ‖t‖ := norm_sub_le _ _
        _ ≤ R + (φ m).rOut := add_le_add hy_norm.le ht
    have h2 : R - (φ m).rOut ≤ ‖(y - t) - c₀‖ := by
      have htri : ‖y - c₀‖ ≤ ‖(y - t) - c₀‖ + ‖t‖ := by
        calc ‖y - c₀‖ = ‖((y - t) - c₀) + t‖ := by congr 1; abel
          _ ≤ ‖(y - t) - c₀‖ + ‖t‖ := norm_add_le _ _
      linarith
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]; linarith [hφ_out m]
    · rw [mem_ball, dist_eq_norm, not_lt]; linarith [hφ_out m]
  have hsupp_zero : ∀ t ∉ closedBall (0 : E) (φ m).rOut,
      (φ m).normed volume t • (G (y - t) - G y) = 0 := by
    intro t ht
    have hnot_tsupp : t ∉ tsupport ((φ m).normed volume) := by
      rwa [(φ m).tsupport_normed_eq]
    rw [image_eq_zero_of_notMem_tsupport hnot_tsupp, zero_smul]
  have hcont_left : Continuous (fun t ↦ (φ m).normed volume t • G (y - t)) := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    by_cases ht : t ∈ closedBall (0 : E) (φ m).rOut
    · have hyt : y - t ∈ U_ann := hK_sub (hsub_K t ht)
      exact ((φ m).contDiff_normed (n := 1)).continuous.continuousAt.smul
        ((hG_cont.continuousAt (hU_open.mem_nhds hyt)).comp
          (continuous_const.sub continuous_id).continuousAt)
    · have hev0 : (fun s ↦ (φ m).normed volume s • G (y - s)) =ᶠ[𝓝 t] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds ht] with s hs
        have hnot_tsupp : s ∉ tsupport ((φ m).normed volume) := by
          rwa [(φ m).tsupport_normed_eq]
        simp [image_eq_zero_of_notMem_tsupport hnot_tsupp]
      exact continuousAt_const.congr hev0.symm
  have hsupp_left : HasCompactSupport (fun t ↦ (φ m).normed volume t • G (y - t)) :=
    (φ m).hasCompactSupport_normed.smul_right
  have hint_const : (∫ s : E, (φ m).normed volume s • G y) = G y := by
    rw [integral_smul_const, (φ m).integral_normed, one_smul]
  have hint_diff : Gm m y - G y =
      ∫ t, (φ m).normed volume t • (G (y - t) - G y) := by
    rw [hGm_eq m y hy]
    nth_rw 1 [← hint_const]
    rw [← integral_sub
      (hcont_left.integrable_of_hasCompactSupport hsupp_left)
      (((φ m).integrable_normed).smul_const (G y))]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp [smul_sub]
  rw [dist_eq_norm, norm_sub_rev, hint_diff]
  have hpt_bd : ∀ t : E,
      ‖(φ m).normed volume t • (G (y - t) - G y)‖ ≤ (φ m).normed volume t * (η / 2) := by
    intro t
    by_cases ht : t ∈ closedBall (0 : E) (φ m).rOut
    · rw [norm_smul, Real.norm_of_nonneg ((φ m).nonneg_normed t)]
      have hdist : dist (y - t) y < δ' := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        rw [mem_closedBall, dist_eq_norm, sub_zero] at ht
        exact ht.trans_lt hm
      exact mul_le_mul_of_nonneg_left
        (dist_eq_norm (G (y - t)) (G y) ▸ (hδ'_uc (y - t) (hsub_K t ht) y hyK hdist).le)
        ((φ m).nonneg_normed t)
    · rw [hsupp_zero t ht, norm_zero]
      exact mul_nonneg ((φ m).nonneg_normed t) (half_pos hη).le
  have hint_norm_diff : Integrable (fun t ↦ ‖(φ m).normed volume t • (G (y - t) - G y)‖) := by
    have h_int : Integrable (fun t ↦ (φ m).normed volume t • G (y - t) -
        (φ m).normed volume t • G y) :=
      (hcont_left.integrable_of_hasCompactSupport hsupp_left).sub
        (((φ m).integrable_normed).smul_const (G y))
    refine h_int.norm.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [← smul_sub]
  calc ‖∫ t, (φ m).normed volume t • (G (y - t) - G y)‖
      ≤ ∫ t, ‖(φ m).normed volume t • (G (y - t) - G y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (φ m).normed volume t * (η / 2) :=
        integral_mono hint_norm_diff (((φ m).integrable_normed).mul_const _) hpt_bd
    _ = (∫ t, (φ m).normed volume t) * (η / 2) := integral_mul_const _ _
    _ = η / 2 := by rw [(φ m).integral_normed, one_mul]
    _ < η := half_lt_self hη

/-- Convergence of `∫ x in ball c₀ R, (DFm m x).det` to `∫ x in ball c₀ R, (DF x).det` as
`m → ∞` for mollified matrix-valued maps `DFm m = (φ m).normed volume ⋆ DF_ext` where
`DF_ext = (ball c₀ (R + ε)).indicator DF` and `DF ∈ L^n(ball c₀ (R + ε))`. -/
private lemma tendsto_setIntegral_det_mollify (hn : 2 ≤ finrank ℝ E)
    (c₀ : E) {R ε : ℝ} (hε : 0 < ε)
    {DF : E → E →L[ℝ] E}
    (hDF_Lp : MemLp DF (ENNReal.ofReal (finrank ℝ E : ℝ)) (volume.restrict (ball c₀ (R + ε))))
    {φ : ℕ → ContDiffBump (0 : E)}
    (hφ_lim : Tendsto (fun m ↦ (φ m).rOut) atTop (𝓝 0))
    {DFm : ℕ → E → E →L[ℝ] E}
    (hDFm_cont : ∀ m : ℕ, Continuous (DFm m))
    (hDFm_eq : ∀ m : ℕ, DFm m =
      (φ m).normed volume ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E), volume]
        ((ball c₀ (R + ε)).indicator DF)) :
    Tendsto (fun m ↦ ∫ x in ball c₀ R, (DFm m x).det)
      atTop (𝓝 (∫ x in ball c₀ R, (DF x).det)) := by
  have hdim_pos : 0 < finrank ℝ E := Nat.lt_of_lt_of_le (by decide) hn
  set n : ℕ := finrank ℝ E
  set pn : ℝ≥0∞ := ENNReal.ofReal (n : ℝ)
  have hpn_eq : pn = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
  have hpn1 : 1 ≤ pn := by
    rw [hpn_eq]; exact_mod_cast (by omega : 1 ≤ n)
  have : Fact (1 ≤ pn) := ⟨hpn1⟩
  have hpntop : pn ≠ ∞ := ENNReal.ofReal_ne_top
  have hpn0 : pn ≠ 0 := by
    rw [hpn_eq]; exact Nat.cast_ne_zero.2 hdim_pos.ne'
  let DF_ext : E → E →L[ℝ] E := (ball c₀ (R + ε)).indicator DF
  have hDF_ext_Lp : MemLp DF_ext pn volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hDF_Lp
  have hsub_ball : ball c₀ R ⊆ ball c₀ (R + ε) := ball_subset_ball (by linarith)
  have hDF_ball_meas : AEStronglyMeasurable DF (volume.restrict (ball c₀ R)) :=
    hDF_Lp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub_ball le_rfl)
  have hDF_det_int : IntegrableOn (fun x ↦ (DF x).det) (ball c₀ R) := by
    have hdom : ∀ x ∈ ball c₀ R, ‖(DF x).det‖ ≤ ‖DF x‖ ^ n := fun x _ ↦ by
      rw [Real.norm_eq_abs]; exact ContinuousLinearMap.abs_det_le_opNorm_pow (DF x)
    have hpow_int : IntegrableOn (fun x ↦ ‖DF x‖ ^ n) (ball c₀ R) := by
      have hLp_ball : MemLp DF pn (volume.restrict (ball c₀ R)) :=
        hDF_Lp.mono_measure (Measure.restrict_mono hsub_ball le_rfl)
      rw [hpn_eq] at hLp_ball
      exact hLp_ball.integrable_norm_pow (by omega)
    refine hpow_int.mono'
      ((ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp_aestronglyMeasurable
        hDF_ball_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hdom x hx
  have hDFm_det_int : ∀ m : ℕ, IntegrableOn (fun x ↦ (DFm m x).det) (ball c₀ R) := fun m ↦
    (((ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp
      (hDFm_cont m)).continuousOn.integrableOn_compact (isCompact_closedBall c₀ R)).mono_set
      ball_subset_closedBall
  have hsub_lim : Tendsto
      (fun m ↦ ∫⁻ x in ball c₀ R, ‖(DFm m x).det - (DF x).det‖ₑ) atTop (𝓝 0) := by
    let q_r : ℝ := (n : ℝ) / ((n - 1 : ℕ) : ℝ)
    let p_r : ℝ := (n : ℝ)
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hdim_pos
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hconj : q_r.HolderConjugate p_r := by
      refine Real.holderConjugate_iff.2 ⟨?_, ?_⟩
      · dsimp [q_r]; rw [one_lt_div hn1, hsub1]; linarith
      · dsimp [q_r, p_r]; rw [hsub1]
        field_simp [hn0.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]; ring
    have hdiff_Lp_lim : Tendsto
        (fun m ↦ eLpNorm (fun x ↦ DFm m x - DF x) pn (volume.restrict (ball c₀ R)))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (TauCeti.tendsto_eLpNorm_normed_convolution_sub hpntop hφ_lim hDF_ext_Lp)
        (fun _ ↦ bot_le) fun m ↦ ?_
      have hcongr : (fun x ↦ DFm m x - DF x) =ᵐ[volume.restrict (ball c₀ R)]
          (((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] DF_ext) - DF_ext) := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        simp [hDFm_eq m, DF_ext, indicator_of_mem (hsub_ball hx)]
      rw [eLpNorm_congr_ae hcongr]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    let M_norm : ℝ≥0∞ := 2 * eLpNorm DF_ext pn volume
    have hM_ne_top : M_norm ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top hDF_ext_Lp.eLpNorm_lt_top.ne
    let C : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) ^ 2) * M_norm ^ (n - 1)
    have hC_top : C ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hM_ne_top)
    have hC_bd : ∀ m : ℕ,
        ∫⁻ x in ball c₀ R, ‖(DFm m x).det - (DF x).det‖ₑ ≤
          C * eLpNorm (fun x ↦ DFm m x - DF x) pn (volume.restrict (ball c₀ R)) := by
      intro m
      have hpt : ∀ x ∈ ball c₀ R,
          ‖(DFm m x).det - (DF x).det‖ₑ ≤
            ENNReal.ofReal ((n : ℝ) ^ 2) *
              (‖(‖DFm m x‖ + ‖DF x‖) ^ (n - 1)‖ₑ * ‖DFm m x - DF x‖ₑ) := by
        intro x _
        rw [← ofReal_norm, Real.norm_eq_abs]
        calc ENNReal.ofReal |(DFm m x).det - (DF x).det|
            ≤ ENNReal.ofReal (((n : ℝ) ^ 2) * (‖DFm m x‖ + ‖DF x‖) ^ (n - 1) *
                ‖DFm m x - DF x‖) :=
              ENNReal.ofReal_le_ofReal (abs_det_sub_det_le (DFm m x) (DF x))
          _ = ENNReal.ofReal ((n : ℝ) ^ 2) *
                (‖(‖DFm m x‖ + ‖DF x‖) ^ (n - 1)‖ₑ * ‖DFm m x - DF x‖ₑ) := by
              rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _)
                    (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)),
                ENNReal.ofReal_mul (sq_nonneg _), mul_assoc,
                ← ofReal_norm ((‖DFm m x‖ + ‖DF x‖) ^ (n - 1)),
                Real.norm_of_nonneg (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _),
                ofReal_norm]
      have hsum_Lp : eLpNorm (fun x ↦ ‖DFm m x‖ + ‖DF x‖) pn (volume.restrict (ball c₀ R)) ≤
          M_norm := by
        have h1 : eLpNorm (fun x ↦ ‖DFm m x‖) pn (volume.restrict (ball c₀ R)) ≤
            eLpNorm DF_ext pn volume := by
          rw [eLpNorm_norm (hf := (hDFm_cont m).aestronglyMeasurable), hDFm_eq m]
          exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
            (TauCeti.eLpNorm_normed_convolution_le hpntop (φ m) hDF_ext_Lp)
        have h2 : eLpNorm (fun x ↦ ‖DF x‖) pn (volume.restrict (ball c₀ R)) ≤
            eLpNorm DF_ext pn volume := by
          rw [eLpNorm_norm (hf := hDF_ball_meas)]
          have hcongr2 : DF =ᵐ[volume.restrict (ball c₀ R)] DF_ext := by
            filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
            simp [DF_ext, indicator_of_mem (hsub_ball hx)]
          rw [eLpNorm_congr_ae hcongr2]
          exact eLpNorm_mono_measure _ Measure.restrict_le_self
        calc eLpNorm (fun x ↦ ‖DFm m x‖ + ‖DF x‖) pn (volume.restrict (ball c₀ R))
            ≤ eLpNorm (fun x ↦ ‖DFm m x‖) pn (volume.restrict (ball c₀ R)) +
                eLpNorm (fun x ↦ ‖DF x‖) pn (volume.restrict (ball c₀ R)) :=
              eLpNorm_add_le hpn1
          _ ≤ eLpNorm DF_ext pn volume + eLpNorm DF_ext pn volume := add_le_add h1 h2
          _ = M_norm := by dsimp [M_norm]; ring
      have hmeas_s : AEStronglyMeasurable (fun x ↦ ‖DFm m x‖ + ‖DF x‖)
          (volume.restrict (ball c₀ R)) :=
        (hDFm_cont m).norm.aestronglyMeasurable.add hDF_ball_meas.norm
      have hmeas_a : AEMeasurable (fun x ↦ ‖(‖DFm m x‖ + ‖DF x‖) ^ (n - 1)‖ₑ)
          (volume.restrict (ball c₀ R)) :=
        (hmeas_s.pow (n - 1)).eNorm
      have hmeas_b : AEMeasurable (fun x ↦ ‖DFm m x - DF x‖ₑ)
          (volume.restrict (ball c₀ R)) :=
        ((hDFm_cont m).aestronglyMeasurable.sub hDF_ball_meas).eNorm
      have hpn_toR : pn.toReal = p_r := ENNReal.toReal_ofReal hn0.le
      have hfac1 :
          (∫⁻ x in ball c₀ R, ‖(‖DFm m x‖ + ‖DF x‖) ^ (n - 1)‖ₑ ^ q_r) ^ (1 / q_r) ≤
            M_norm ^ (n - 1) := by
        have htoR : ((n - 1 : ℕ) : ℝ) * q_r = pn.toReal := by
          rw [hpn_toR]
          dsimp [q_r, p_r]
          field_simp [hn1.ne']
        have hlint_eq :
            (∫⁻ x in ball c₀ R, ‖(‖DFm m x‖ + ‖DF x‖) ^ (n - 1)‖ₑ ^ q_r) =
              ∫⁻ x in ball c₀ R, ‖‖DFm m x‖ + ‖DF x‖‖ₑ ^ pn.toReal := by
          refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
          rw [← ofReal_norm,
            Real.norm_of_nonneg (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _),
            ENNReal.ofReal_pow (add_nonneg (norm_nonneg _) (norm_nonneg _)),
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, htoR, ← ofReal_norm,
            Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        have h1_div : (1 : ℝ) / q_r = ((n - 1 : ℕ) : ℝ) * (1 / pn.toReal) := by
          rw [hpn_toR]
          dsimp [q_r, p_r]
          field_simp [hn0.ne', hn1.ne']
        rw [hlint_eq, h1_div, ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          mul_comm ((n - 1 : ℕ) : ℝ), ENNReal.rpow_mul, ENNReal.rpow_natCast,
          ← eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun x ↦ ‖DFm m x‖ + ‖DF x‖)
            hpn0 hpntop hmeas_s]
        exact (pow_le_pow_left' hsum_Lp (n - 1)).trans_eq (ENNReal.rpow_natCast M_norm (n - 1)).symm
      have hfac2 :
          (∫⁻ x in ball c₀ R, ‖DFm m x - DF x‖ₑ ^ p_r) ^ (1 / p_r) =
            eLpNorm (fun x ↦ DFm m x - DF x) pn (volume.restrict (ball c₀ R)) := by
        rw [← hpn_toR, ← eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun x ↦ DFm m x - DF x)
          hpn0 hpntop ((hDFm_cont m).aestronglyMeasurable.sub hDF_ball_meas)]
      calc ∫⁻ x in ball c₀ R, ‖(DFm m x).det - (DF x).det‖ₑ
          ≤ ∫⁻ x in ball c₀ R, ENNReal.ofReal ((n : ℝ) ^ 2) *
              (‖(‖DFm m x‖ + ‖DF x‖) ^ (n - 1)‖ₑ * ‖DFm m x - DF x‖ₑ) :=
            setLIntegral_mono' measurableSet_ball hpt
        _ = ENNReal.ofReal ((n : ℝ) ^ 2) * ∫⁻ x in ball c₀ R,
              ‖(‖DFm m x‖ + ‖DF x‖) ^ (n - 1)‖ₑ * ‖DFm m x - DF x‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2) *
              ((∫⁻ x in ball c₀ R, ‖(‖DFm m x‖ + ‖DF x‖) ^ (n - 1)‖ₑ ^ q_r) ^ (1 / q_r) *
                (∫⁻ x in ball c₀ R, ‖DFm m x - DF x‖ₑ ^ p_r) ^ (1 / p_r)) :=
            mul_le_mul_right
              (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball c₀ R)) hconj
                hmeas_a hmeas_b) _
        _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2) *
              (M_norm ^ (n - 1) *
                eLpNorm (fun x ↦ DFm m x - DF x) pn (volume.restrict (ball c₀ R))) := by
            rw [hfac2]
            exact mul_le_mul_right (mul_le_mul_left hfac1 _) _
        _ = C * eLpNorm (fun x ↦ DFm m x - DF x) pn (volume.restrict (ball c₀ R)) := by
            dsimp [C]; ring
    have hC_lim : Tendsto
        (fun m ↦ C * eLpNorm (fun x ↦ DFm m x - DF x) pn (volume.restrict (ball c₀ R)))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hdiff_Lp_lim (Or.inr hC_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC_lim
      (fun _ ↦ bot_le) hC_bd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_le : ∀ m : ℕ,
      ‖(∫ x in ball c₀ R, (DFm m x).det) - ∫ x in ball c₀ R, (DF x).det‖ ≤
        (∫⁻ x in ball c₀ R, ‖(DFm m x).det - (DF x).det‖ₑ).toReal := by
    intro m
    rw [← integral_sub (hDFm_det_int m) hDF_det_int]
    have h1 := norm_integral_le_integral_norm (μ := volume.restrict (ball c₀ R))
      (fun x ↦ (DFm m x).det - (DF x).det)
    rw [integral_norm_eq_lintegral_eNorm (f := fun x ↦ (DFm m x).det - (DF x).det)
      ((hDFm_det_int m).sub hDF_det_int).aestronglyMeasurable] at h1
    exact h1
  have htoReal_lim : Tendsto
      (fun m ↦ (∫⁻ x in ball c₀ R, ‖(DFm m x).det - (DF x).det‖ₑ).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsub_lim
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le htoReal_lim

/-- **Obstruction to critical $W^{1,n}_{\mathrm{loc}}$ regularity** (`arXiv:2605.01535`,
lines 442–443): any function `f : E → E` agreeing with `iteratedPointwiseLimit c r a α` on the
outer annulus `ball (c 0 0) (r 0 0) \ closedBall (c 0 0) (a * r 0 0)` and having weak derivative
`iteratedDerivField c r a α` a.e. on `Ω` cannot belong to `W^{1, n}_loc(Ω; E)` where
`n = finrank ℝ E ≥ 2` and `1 < α`. -/
theorem not_memW1pLoc_critical_iteratedLimit (hn : 2 ≤ finrank ℝ E)
    {Ω : Opens E} {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hU0 : U 0 = (Ω : Set E))
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    {α : ℝ} (hα : 1 < α)
    {f : E → E}
    (hf_ann : EqOn f (iteratedPointwiseLimit c r a α)
      (ball (c 0 0) (r 0 0) \ closedBall (c 0 0) (a * r 0 0)))
    (hfD : weakFDeriv Ω f =ᵐ[volume.restrict (Ω : Set E)] iteratedDerivField c r a α) :
    ¬ MemW1pLoc volume Ω (ENNReal.ofReal (finrank ℝ E : ℝ)) f := by
  intro hfW
  have hdim_pos : 0 < finrank ℝ E := Nat.lt_of_lt_of_le (by decide) hn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  set n : ℕ := finrank ℝ E
  set pn : ℝ≥0∞ := ENNReal.ofReal (n : ℝ)
  have hpn_eq : pn = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
  have hpn1 : 1 ≤ pn := by
    rw [hpn_eq]; exact_mod_cast (by omega : 1 ≤ n)
  have hpntop : pn ≠ ∞ := ENNReal.ofReal_ne_top
  set c₀ : E := c 0 0
  set r₀ : ℝ := r 0 0
  have hr₀ : 0 < r₀ := (hpack 0).radius_pos 0
  have hB0_sub : ball c₀ r₀ ⊆ (Ω : Set E) := hU0 ▸ (hpack 0).ball_subset 0
  set R : ℝ := (1 + a) / 2 * r₀
  set ε : ℝ := (1 - a) / 4 * r₀
  have hR : 0 < R := mul_pos (by linarith) hr₀
  have hε : 0 < ε := mul_pos (by linarith) hr₀
  have haR_lt : a * r₀ < R - ε := by
    dsimp [R, ε]; nlinarith
  have hRε_lt : R + ε < r₀ := by
    dsimp [R, ε]; nlinarith
  let B' : Opens E := ⟨ball c₀ (R + ε), isOpen_ball⟩
  have hB'_cl : closure (B' : Set E) ⊆ (Ω : Set E) := by
    calc closure (ball c₀ (R + ε)) ⊆ closedBall c₀ (R + ε) := closure_ball_subset_closedBall
      _ ⊆ ball c₀ r₀ := closedBall_subset_ball hRε_lt
      _ ⊆ (Ω : Set E) := hB0_sub
  have hB'_comp : IsCompact (closure (B' : Set E)) :=
    (isCompact_closedBall c₀ (R + ε)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hfW_B' : MemW1p pn B' f :=
    memW1pLoc_memW1p_of_closure_subset hfW hB'_comp hB'_cl
  set DF : E → E →L[ℝ] E := weakFDeriv Ω f
  have hDF_wd : HasWeakFDerivOn volume B' f DF :=
    (memW1pLoc_hasWeakFDerivOn_weakFDeriv hfW).mono (subset_closure.trans hB'_cl)
  have hDF_Lp : MemLp DF pn (volume.restrict (B' : Set E)) :=
    (memW1pLoc_memLp_weakFDeriv_on_compact hfW hB'_cl hB'_comp).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  let f_ext : E → E := (B' : Set E).indicator f
  let DF_ext : E → E →L[ℝ] E := (B' : Set E).indicator DF
  have hf_ext_Lp : MemLp f_ext pn volume :=
    (memLp_indicator_iff_restrict B'.isOpen.measurableSet.nullMeasurableSet).2 hfW_B'.memLp
  have hDF_ext_Lp : MemLp DF_ext pn volume :=
    (memLp_indicator_iff_restrict B'.isOpen.measurableSet.nullMeasurableSet).2 hDF_Lp
  let ρ : ℕ → ℝ := fun m ↦ ε / (2 * ((m : ℝ) + 2))
  have hρ_pos : ∀ m : ℕ, 0 < ρ m := fun m ↦ div_pos hε (by positivity)
  have hρ_lt : ∀ m : ℕ, ρ m < ε / 2 := fun m ↦ by
    dsimp [ρ]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  let φ : ℕ → ContDiffBump (0 : E) := fun m ↦
    { rIn := ρ m / 2
      rOut := ρ m
      rIn_pos := half_pos (hρ_pos m)
      rIn_lt_rOut := half_lt_self (hρ_pos m) }
  have hφ_lim : Tendsto (fun m ↦ (φ m).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop zero_lt_two
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  let Fm : ℕ → E → E := fun m ↦
    f_ext ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip, volume]
      (φ m).normed volume
  let DFm : ℕ → E → E →L[ℝ] E := fun m ↦
    DF_ext ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E).flip, volume] (φ m).normed volume
  have hFm_flip : ∀ m : ℕ, Fm m =
      (φ m).normed volume ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] E →L[ℝ] E), volume] f_ext := fun m ↦
    (convolution_flip (f := f_ext) (g := (φ m).normed volume) (μ := volume)
      (L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip)).symm
  have hDFm_flip : ∀ m : ℕ, DFm m =
      (φ m).normed volume ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E), volume] DF_ext := fun m ↦
    (convolution_flip (f := DF_ext) (g := (φ m).normed volume) (μ := volume)
      (L := (ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E).flip)).symm
  have hFm_cd : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (Fm m) := fun m ↦
    ((φ m).hasCompactSupport_normed).contDiff_convolution_right
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip)
      (hf_ext_Lp.locallyIntegrable hpn1) ((φ m).contDiff_normed (μ := volume) (n := ⊤))
  have hDFm_eq : ∀ m : ℕ, ∀ x ∈ closedBall c₀ R, fderiv ℝ (Fm m) x = DFm m x := by
    intro m x hx
    refine hDF_wd.fderiv_indicator_convolution_normed hfW_B'.memLp hDF_Lp hpn1 hpn1 (φ m) x ?_
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hx hz
    change z ∈ ball c₀ (R + ε)
    rw [mem_ball, dist_eq_norm]
    calc ‖z - c₀‖ ≤ ‖z - x‖ + ‖x - c₀‖ := norm_sub_le_norm_sub_add_norm_sub z x c₀
      _ ≤ ρ m + R := add_le_add hz hx
      _ < R + ε := by linarith [hρ_lt m]
  set Φ : E → E := radialInversion c₀ r₀ c₀ 1 α
  let U_ann : Set E := ball c₀ (R + ε) \ closedBall c₀ (R - ε)
  have hU_open : IsOpen U_ann := isOpen_ball.sdiff isClosed_closedBall
  have hf_eq_Φ : ∀ z ∈ U_ann, f z = Φ z := by
    intro z hz
    have hz_ann : z ∈ ball c₀ r₀ \ closedBall c₀ (a * r₀) :=
      ⟨ball_subset_ball hRε_lt.le hz.1, fun hcl ↦ hz.2 (closedBall_subset_closedBall haR_lt.le hcl)⟩
    rw [hf_ann hz_ann,
      iteratedPointwiseLimit_eq_radialInversion_of_mem_annulus ha1 hUsucc hpack α hz_ann]
    simp [Φ, c₀, r₀]
  have hU_ne : ∀ z ∈ U_ann, z ≠ c₀ := by
    intro z hz hceq
    have hnot := hz.2
    rw [mem_closedBall, dist_eq_norm, hceq, sub_self, norm_zero, not_le] at hnot
    linarith [mul_pos ha hr₀]
  have hΦ_diff : ∀ z ∈ U_ann, DifferentiableAt ℝ Φ z := fun z hz ↦
    (hasFDerivAt_radialInversion hr₀ c₀ 1 α (hU_ne z hz)).differentiableAt
  have hΦ_cont : ContinuousOn Φ U_ann := fun z hz ↦
    (hΦ_diff z hz).continuousAt.continuousWithinAt
  have hDF_Φ_cont : ContinuousOn (fderiv ℝ Φ) U_ann := by
    have h1 : ContinuousOn (fun z : E ↦ 1 * (r₀ / ‖z - c₀‖) ^ α) U_ann :=
      continuousOn_const.mul
        ((continuousOn_const.div (continuous_id.sub continuous_const).norm.continuousOn
          fun z hz ↦ norm_ne_zero_iff.2 (sub_ne_zero.2 (hU_ne z hz))).rpow_const
          fun z hz ↦ Or.inl (div_ne_zero hr₀.ne'
            (norm_ne_zero_iff.2 (sub_ne_zero.2 (hU_ne z hz)))))
    have h2 : ContinuousOn (fun z : E ↦ α / ‖z - c₀‖ ^ 2) U_ann :=
      continuousOn_const.div ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
        fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hU_ne z hz)))
    have h3 : Continuous (fun z : E ↦ (innerSL ℝ (z - c₀)).smulRight (z - c₀)) :=
      (ContinuousLinearMap.smulRightL ℝ E E).isBoundedBilinearMap.continuous.comp
        (((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).prodMk
          (continuous_id.sub continuous_const))
    have hrad_c : ContinuousOn (radialInversionDeriv c₀ r₀ 1 α) U_ann :=
      h1.smul (continuousOn_const.sub (h2.smul h3.continuousOn))
    exact hrad_c.congr fun z hz ↦ (hasFDerivAt_radialInversion hr₀ c₀ 1 α (hU_ne z hz)).fderiv
  have hDF_ae_Φ : DF =ᵐ[volume.restrict U_ann] fderiv ℝ Φ := by
    have hwd_Φ : HasWeakFDerivOn volume (⟨U_ann, hU_open⟩ : Opens E) f (fderiv ℝ Φ) :=
      (hasWeakFDerivOn_of_differentiableOn (hDF_Φ_cont.locallyIntegrableOn hU_open.measurableSet)
        hΦ_diff).congr_ae
          ((ae_restrict_mem hU_open.measurableSet).mono fun w hw ↦ (hf_eq_Φ w hw).symm)
    have hwd_f : HasWeakFDerivOn volume (⟨U_ann, hU_open⟩ : Opens E) f DF :=
      (memW1pLoc_hasWeakFDerivOn_weakFDeriv hfW).mono
        (fun w hw ↦ hB0_sub (ball_subset_ball hRε_lt.le hw.1))
    exact hwd_f.ae_eq hwd_Φ
  have hFm_unif : TendstoUniformlyOn Fm Φ atTop (sphere c₀ R) := by
    refine tendstoUniformlyOn_normedBump_sphere c₀ hε hΦ_cont hρ_lt hφ_lim ?_
    intro m y hy
    have hy_norm : ‖y - c₀‖ = R := by simpa [dist_eq_norm] using hy
    rw [hFm_flip m]
    change ∫ t, (φ m).normed volume t • f_ext (y - t) =
      ∫ t, (φ m).normed volume t • Φ (y - t)
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ closedBall (0 : E) (φ m).rOut
    · rw [mem_closedBall, dist_eq_norm, sub_zero] at ht
      have hsub_ann : y - t ∈ U_ann := by
        have h1 : ‖(y - t) - c₀‖ ≤ R + ρ m := by
          calc ‖(y - t) - c₀‖ = ‖(y - c₀) - t‖ := by congr 1; abel
            _ ≤ ‖y - c₀‖ + ‖t‖ := norm_sub_le _ _
            _ ≤ R + ρ m := add_le_add hy_norm.le ht
        have h2 : R - ρ m ≤ ‖(y - t) - c₀‖ := by
          have htri : ‖y - c₀‖ ≤ ‖(y - t) - c₀‖ + ‖t‖ := by
            calc ‖y - c₀‖ = ‖((y - t) - c₀) + t‖ := by congr 1; abel
              _ ≤ ‖(y - t) - c₀‖ + ‖t‖ := norm_add_le _ _
          linarith
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]; linarith [hρ_lt m]
        · rw [mem_closedBall, dist_eq_norm, not_le]; linarith [hρ_lt m]
      have hyt_B' : y - t ∈ (B' : Set E) := hsub_ann.1
      simp [f_ext, indicator_of_mem hyt_B', hf_eq_Φ (y - t) hsub_ann]
    · have hnot_tsupp : t ∉ tsupport ((φ m).normed volume) := by
        rwa [(φ m).tsupport_normed_eq]
      simp [image_eq_zero_of_notMem_tsupport hnot_tsupp]
  have hDF_ae_all : ∀ᵐ z ∂volume, z ∈ U_ann → DF z = fderiv ℝ Φ z :=
    (ae_restrict_iff' hU_open.measurableSet).1 hDF_ae_Φ
  have hDFm_unif : TendstoUniformlyOn DFm (fderiv ℝ Φ) atTop (sphere c₀ R) := by
    refine tendstoUniformlyOn_normedBump_sphere c₀ hε hDF_Φ_cont hρ_lt hφ_lim ?_
    intro m y hy
    have hy_norm : ‖y - c₀‖ = R := by simpa [dist_eq_norm] using hy
    rw [hDFm_flip m]
    change ∫ t, (φ m).normed volume t • DF_ext (y - t) =
      ∫ t, (φ m).normed volume t • fderiv ℝ Φ (y - t)
    have hDF_ae_t : ∀ᵐ t ∂volume, y - t ∈ U_ann → DF (y - t) = fderiv ℝ Φ (y - t) :=
      (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae hDF_ae_all
    refine integral_congr_ae ?_
    filter_upwards [hDF_ae_t] with t ht
    by_cases htcl : t ∈ closedBall (0 : E) (φ m).rOut
    · rw [mem_closedBall, dist_eq_norm, sub_zero] at htcl
      have hsub_ann : y - t ∈ U_ann := by
        have h1 : ‖(y - t) - c₀‖ ≤ R + ρ m := by
          calc ‖(y - t) - c₀‖ = ‖(y - c₀) - t‖ := by congr 1; abel
            _ ≤ ‖y - c₀‖ + ‖t‖ := norm_sub_le _ _
            _ ≤ R + ρ m := add_le_add hy_norm.le htcl
        have h2 : R - ρ m ≤ ‖(y - t) - c₀‖ := by
          have htri : ‖y - c₀‖ ≤ ‖(y - t) - c₀‖ + ‖t‖ := by
            calc ‖y - c₀‖ = ‖((y - t) - c₀) + t‖ := by congr 1; abel
              _ ≤ ‖(y - t) - c₀‖ + ‖t‖ := norm_add_le _ _
          linarith
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]; linarith [hρ_lt m]
        · rw [mem_closedBall, dist_eq_norm, not_le]; linarith [hρ_lt m]
      simp [DF_ext, indicator_of_mem (show y - t ∈ (B' : Set E) from hsub_ann.1), ht hsub_ann]
    · have hnot_tsupp : t ∉ tsupport ((φ m).normed volume) := by
        rwa [(φ m).tsupport_normed_eq]
      simp [image_eq_zero_of_notMem_tsupport hnot_tsupp]
  let g : E → E := fun y ↦ y - c₀
  have hg_cd : ContDiff ℝ 1 g := contDiff_id.sub contDiff_const
  have hg_trace : ∀ x : E, LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E) = (n : ℝ) := by
    intro x
    have hfd : fderiv ℝ g x = ContinuousLinearMap.id ℝ E := by
      simpa [g] using ((hasFDerivAt_id x).sub_const c₀).fderiv
    rw [hfd]
    change LinearMap.trace ℝ E LinearMap.id = (n : ℝ)
    simp [LinearMap.trace_id, n]
  have hGG_m : ∀ m : ℕ,
      ∫ y in sphere c₀ R,
          ⟪(DFm m y).adjugate (Fm m y - c₀), R⁻¹ • (y - c₀)⟫_ℝ ∂μHE[finrank ℝ E - 1] =
        (n : ℝ) * ∫ x in ball c₀ R, (DFm m x).det := by
    intro m
    have hform := Sobolev.setIntegral_sphere_adjugate_eq_ball_det (by omega : 1 ≤ finrank ℝ E)
      c₀ hR isOpen_univ (subset_univ _) ((hFm_cd m).of_le (by simp)).contDiffOn hg_cd
    have hLHS_congr :
        (∫ y in sphere c₀ R,
          ⟪(fderiv ℝ (Fm m) y).adjugate (g (Fm m y)), R⁻¹ • (y - c₀)⟫_ℝ ∂μHE[finrank ℝ E - 1]) =
        ∫ y in sphere c₀ R,
          ⟪(DFm m y).adjugate (Fm m y - c₀), R⁻¹ • (y - c₀)⟫_ℝ ∂μHE[finrank ℝ E - 1] := by
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
      rw [hDFm_eq m y (sphere_subset_closedBall hy)]
    have hRHS_congr :
        (∫ x in ball c₀ R,
          LinearMap.trace ℝ E (fderiv ℝ g (Fm m x) : E →ₗ[ℝ] E) * (fderiv ℝ (Fm m) x).det) =
        (n : ℝ) * ∫ x in ball c₀ R, (DFm m x).det := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      rw [hg_trace (Fm m x), hDFm_eq m x (ball_subset_closedBall hx)]
    rw [← hLHS_congr, hform, hRHS_congr]
  let I_sph : ℝ := ∫ y in sphere c₀ R,
    ⟪(fderiv ℝ Φ y).adjugate (Φ y - c₀), R⁻¹ • (y - c₀)⟫_ℝ ∂μHE[finrank ℝ E - 1]
  have hI_sph_pos : 0 < I_sph :=
    setIntegral_sphere_radialInversion_adjugate_pos hn c₀ hr₀ hR hα
  have hLHS_lim : Tendsto
      (fun m ↦ ∫ y in sphere c₀ R,
        ⟪(DFm m y).adjugate (Fm m y - c₀), R⁻¹ • (y - c₀)⟫_ℝ ∂μHE[finrank ℝ E - 1])
      atTop (𝓝 I_sph) := by
    let ψ : (E × (E →L[ℝ] E)) × E → ℝ := fun p ↦
      ⟪p.1.2.adjugate (p.1.1 - c₀), R⁻¹ • (p.2 - c₀)⟫_ℝ
    have hψ_cont : Continuous ψ :=
      ((ContinuousLinearMap.continuous_adjugate.comp (continuous_snd.comp continuous_fst)).clm_apply
        ((continuous_fst.comp continuous_fst).sub continuous_const)).inner
        (continuous_const.smul (continuous_snd.sub continuous_const))
    have hK_sph : IsCompact (sphere c₀ R) := isCompact_sphere c₀ R
    have hU_sph : sphere c₀ R ⊆ U_ann := by
      intro y hy
      have hy_norm : ‖y - c₀‖ = R := by simpa [dist_eq_norm] using hy
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, hy_norm]; linarith
      · rw [mem_closedBall, dist_eq_norm, hy_norm, not_le]; linarith
    have hΦ_sph_c : ContinuousOn Φ (sphere c₀ R) := hΦ_cont.mono hU_sph
    have hDF_sph_c : ContinuousOn (fderiv ℝ Φ) (sphere c₀ R) := hDF_Φ_cont.mono hU_sph
    obtain ⟨M₁, hM₁⟩ := hK_sph.exists_bound_of_continuousOn hΦ_sph_c
    obtain ⟨M₂, hM₂⟩ := hK_sph.exists_bound_of_continuousOn hDF_sph_c
    let S : Set ((E × (E →L[ℝ] E)) × E) :=
      (closedBall (0 : E) (max M₁ 0 + 1) ×ˢ closedBall (0 : E →L[ℝ] E) (max M₂ 0 + 1)) ×ˢ
        sphere c₀ R
    have hS_comp : IsCompact S :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod hK_sph
    have hS_uc : UniformContinuousOn ψ S :=
      hS_comp.uniformContinuousOn_of_continuous hψ_cont.continuousOn
    have hm_sph_fin : μHE[finrank ℝ E - 1] (sphere c₀ R) ≠ ∞ := by
      rw [TauCeti.euclideanHausdorffMeasure_sphere c₀ hR]
      exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)
        (by simp)).ne
    have hpair_unif : TendstoUniformlyOn
        (fun m y ↦ ((Fm m y, DFm m y), y)) (fun y ↦ ((Φ y, fderiv ℝ Φ y), y))
        atTop (sphere c₀ R) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro δ₀ hδ₀
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hFm_unif δ₀ hδ₀,
        Metric.tendstoUniformlyOn_iff.1 hDFm_unif δ₀ hδ₀] with m hm1 hm2 y hy
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa using hδ₀⟩
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hm1 y hy, hm2 y hy⟩
    have hunif_ψ : TendstoUniformlyOn
        (fun m y ↦ ⟪(DFm m y).adjugate (Fm m y - c₀), R⁻¹ • (y - c₀)⟫_ℝ)
        (fun y ↦ ⟪(fderiv ℝ Φ y).adjugate (Φ y - c₀), R⁻¹ • (y - c₀)⟫_ℝ)
        atTop (sphere c₀ R) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro η hη
      obtain ⟨δ₀, hδ₀, hδ₀_uc⟩ := Metric.uniformContinuousOn_iff.1 hS_uc η hη
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hFm_unif 1 one_pos,
        Metric.tendstoUniformlyOn_iff.1 hDFm_unif 1 one_pos,
        Metric.tendstoUniformlyOn_iff.1 hpair_unif δ₀ hδ₀] with m hm1 hm2 hmp y hy
      have hvS : ((Φ y, fderiv ℝ Φ y), y) ∈ S :=
        ⟨⟨mem_closedBall_zero_iff.2 ((hM₁ y hy).trans (by linarith [le_max_left M₁ 0])),
          mem_closedBall_zero_iff.2 ((hM₂ y hy).trans (by linarith [le_max_left M₂ 0]))⟩, hy⟩
      have huS : ((Fm m y, DFm m y), y) ∈ S := by
        refine ⟨⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩, hy⟩
        · have h1 : ‖Φ y‖ ≤ max M₁ 0 := (hM₁ y hy).trans (le_max_left M₁ 0)
          have hd1 : ‖Fm m y - Φ y‖ < 1 := by
            rw [← dist_eq_norm, dist_comm]; exact hm1 y hy
          linarith [norm_sub_norm_le (Fm m y) (Φ y)]
        · have h2 : ‖fderiv ℝ Φ y‖ ≤ max M₂ 0 := (hM₂ y hy).trans (le_max_left M₂ 0)
          have hd2 : ‖DFm m y - fderiv ℝ Φ y‖ < 1 := by
            rw [← dist_eq_norm, dist_comm]; exact hm2 y hy
          linarith [norm_sub_norm_le (DFm m y) (fderiv ℝ Φ y)]
      exact hδ₀_uc _ hvS _ huS (hmp y hy)
    refine tendsto_integral_of_L1 _
      ((hψ_cont.comp_continuousOn
        ((hΦ_sph_c.prodMk hDF_sph_c).prodMk continuousOn_id)).aestronglyMeasurable
        isClosed_sphere.measurableSet)
      (Eventually.of_forall fun m ↦ ?_)
      (TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub hunif_ψ hm_sph_fin)
    have hcont_m : ContinuousOn
        (fun y ↦ ⟪(DFm m y).adjugate (Fm m y - c₀), R⁻¹ • (y - c₀)⟫_ℝ) (sphere c₀ R) :=
      hψ_cont.comp_continuousOn
        ((((hFm_cd m).continuous.continuousOn).prodMk
          (((hFm_cd m).continuous_fderiv (by simp)).continuousOn.congr fun y hy ↦
            (hDFm_eq m y (sphere_subset_closedBall hy)).symm)).prodMk continuousOn_id)
    obtain ⟨Mm, hMm⟩ := hK_sph.exists_bound_of_continuousOn hcont_m.norm
    have : IsFiniteMeasure (μHE[finrank ℝ E - 1].restrict (sphere c₀ R)) :=
      ⟨by simpa using hm_sph_fin.lt_top⟩
    exact (memLp_top_of_bound (hcont_m.aestronglyMeasurable isClosed_sphere.measurableSet) Mm
      ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy ↦ by
        simpa using hMm y hy)).integrable le_top
  have hDFm_cont : ∀ m : ℕ, Continuous (DFm m) := fun m ↦
    ((φ m).hasCompactSupport_normed).contDiff_convolution_right
      ((ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E).flip)
      (hDF_ext_Lp.locallyIntegrable hpn1) ((φ m).contDiff_normed (μ := volume) (n := 1))
      |>.continuous
  have hdet_lim : Tendsto (fun m ↦ ∫ x in ball c₀ R, (DFm m x).det)
      atTop (𝓝 (∫ x in ball c₀ R, (DF x).det)) :=
    tendsto_setIntegral_det_mollify hn c₀ hε hDF_Lp hφ_lim hDFm_cont hDFm_flip
  have hRHS_lim : Tendsto (fun m ↦ (n : ℝ) * ∫ x in ball c₀ R, (DFm m x).det)
      atTop (𝓝 ((n : ℝ) * ∫ x in ball c₀ R, (DF x).det)) :=
    hdet_lim.const_mul (n : ℝ)
  have heq_lim : I_sph = (n : ℝ) * ∫ x in ball c₀ R, (DF x).det :=
    tendsto_nhds_unique (hLHS_lim.congr hGG_m) hRHS_lim
  have hdet_nonpos : (∫ x in ball c₀ R, (DF x).det) ≤ 0 := by
    have hae_nonpos : ∀ᵐ x ∂volume.restrict (ball c₀ R), (DF x).det ≤ 0 := by
      have hDF_ball : DF =ᵐ[volume.restrict (ball c₀ R)] iteratedDerivField c r a α :=
        ae_mono (Measure.restrict_mono ((ball_subset_ball (by linarith)).trans hB0_sub) le_rfl) hfD
      filter_upwards [hDF_ball] with x hfd
      rw [hfd]
      by_cases h : ∃ p : ℕ × ℕ,
          x ∈ ball (c p.1 p.2) (r p.1 p.2) \ closedBall (c p.1 p.2) (a * r p.1 p.2)
      · rcases h with ⟨p', hxp'⟩
        rw [iteratedDerivField_eq_radialInversionDeriv_of_mem_annulus ha1 hUsucc hpack α hxp']
        have hx_ne : x ≠ c p'.1 p'.2 := by
          intro hceq
          have hnot : ¬‖x - c p'.1 p'.2‖ ≤ a * r p'.1 p'.2 := by
            rw [← dist_eq_norm, ← mem_closedBall]
            exact hxp'.2
          rw [hceq, sub_self, norm_zero] at hnot
          exact hnot (mul_nonneg ha.le ((hpack p'.1).radius_pos p'.2).le)
        rw [det_radialInversionDeriv (by omega) (c p'.1 p'.2) (r p'.1 p'.2)
          (a ^ (-(p'.1 : ℝ) * α)) α hx_ne]
        have h1 : 0 ≤ α - 1 := by linarith
        have h2 : 0 ≤ (a ^ (-(p'.1 : ℝ) * α) * (r p'.1 p'.2 / ‖x - c p'.1 p'.2‖) ^ α) ^
            finrank ℝ E :=
          pow_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _)
            (Real.rpow_nonneg (div_nonneg ((hpack p'.1).radius_pos p'.2).le (norm_nonneg _)) _)) _
        nlinarith [mul_nonneg h1 h2]
      · have hzero : iteratedDerivField c r a α x = 0 := dite_eq_right h
        rw [hzero]
        have h0 : |(0 : E →L[ℝ] E).det| ≤ ‖(0 : E →L[ℝ] E)‖ ^ n :=
          ContinuousLinearMap.abs_det_le_opNorm_pow 0
        rw [norm_zero, zero_pow hdim_pos.ne'] at h0
        exact (le_abs_self _).trans h0
    exact integral_nonpos_of_ae hae_nonpos
  have hRHS_nonpos : (n : ℝ) * ∫ x in ball c₀ R, (DF x).det ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hdet_nonpos
  linarith

end DeterminantAndDegreeObstruction

section MainTheoremSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Main counterexample (`arXiv:2605.01535`, `\label{main thm}`):** for every dimension `n ≥ 3`,
every nonempty bounded open set `Ω ⊆ E`, every `K ≥ 1`, and every exponent `p ∈ (1, nK/(K + 1))`,
there exists a weakly `K`-quasiregular mapping
`f ∈ W^{1, p}(Ω; E) ∩ C(Ω; E) ∩ L^∞(Ω; E)` which fails to be quasiregular
(`¬ MemW1pLoc volume Ω n f` and `∀ K', ¬ IsQuasiregular K' Ω f`). -/
theorem theorem_main (hn : 3 ≤ finrank ℝ E) {Ω : Opens E}
    (hΩne : (Ω : Set E).Nonempty) (hΩbdd : Bornology.IsBounded (Ω : Set E))
    {K : ℝ} (hK : 1 ≤ K) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_lt : p < ENNReal.ofReal ((finrank ℝ E : ℝ) * K / (K + 1))) :
    ∃ f : E → E,
      MemW1p p Ω f ∧
        ContinuousOn f (Ω : Set E) ∧
        Bornology.IsBounded (f '' (Ω : Set E)) ∧
        IsWeaklyQuasiregular K Ω f ∧
        ¬ MemW1pLoc volume Ω (ENNReal.ofReal (finrank ℝ E : ℝ)) f ∧
        ∀ K' : ℝ, ¬ IsQuasiregular K' Ω f := by
  have hdim_pos : 0 < finrank ℝ E := Nat.lt_of_lt_of_le (by decide) hn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  have hΩfin : volume (Ω : Set E) ≠ ⊤ := hΩbdd.measure_lt_top.ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hptop : p ≠ ∞ := (lt_of_lt_of_le hp_lt le_top).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hp_lt_real : p.toReal < (finrank ℝ E : ℝ) * K / (K + 1) := by
    have hKpos : 0 < K := zero_lt_one.trans_le hK
    have hnonneg : 0 ≤ (finrank ℝ E : ℝ) * K / (K + 1) := by positivity
    simpa [ENNReal.toReal_ofReal hnonneg] using
      (ENNReal.toReal_lt_toReal hptop ENNReal.ofReal_ne_top).2 hp_lt
  set a : ℝ := 1 / 2
  have ha : 0 < a := by norm_num
  have ha1 : a < 1 := by norm_num
  set α : ℝ := 1 + 1 / K
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hα : 1 < α := by dsimp [α]; linarith [div_pos one_pos hKpos]
  have hK_dil : max 1 (α - 1) / min 1 (α - 1) ≤ K := by
    have hα1 : α - 1 = 1 / K := by dsimp [α]; ring
    have hle1 : 1 / K ≤ 1 := div_le_one_of_le₀ hK hKpos.le
    rw [hα1, max_eq_left hle1, min_eq_right hle1, one_div_one_div]
  have hcrit : p.toReal * α < (finrank ℝ E : ℝ) := by
    have h1 : p.toReal * (K + 1) < (finrank ℝ E : ℝ) * K :=
      (lt_div_iff₀ (by linarith)).1 hp_lt_real
    have hα_eq : α = (K + 1) / K := by dsimp [α]; field_simp [hKpos.ne']
    rw [hα_eq, ← mul_div_assoc, div_lt_iff₀ hKpos]
    exact h1
  let δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k * a ^ (((k + 1 : ℕ) : ℝ) * α)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦
    mul_pos (pow_pos (by norm_num) k) (Real.rpow_pos_of_pos ha _)
  have hδ_nonneg : ∀ k : ℕ, 0 ≤ δ k := fun k ↦ (hδ_pos k).le
  -- Construct the inductive exact ball packing sequence `(U, c, r)` with `r k j ≤ δ k`.
  let hex0 := MeasureTheory.exists_isExactBallPacking_of_isOpen Ω.isOpen hΩne (hδ_pos 0)
  let c₀ : ℕ → E := Classical.choose hex0
  let r₀ : ℕ → ℝ := Classical.choose (Classical.choose_spec hex0)
  have hspec0 := Classical.choose_spec (Classical.choose_spec hex0)
  let step : ∀ k : ℕ, Σ' (Uk : Set E) (ck : ℕ → E) (rk : ℕ → ℝ),
      IsExactBallPacking Uk ck rk ∧ ∀ j, rk j ≤ δ k :=
    Nat.rec
      ⟨(Ω : Set E), c₀, r₀, hspec0.1, hspec0.2.1⟩
      (fun k ih ↦
        let Uk1 : Set E := ⋃ j, ball (ih.2.1 j) (a * ih.2.2.1 j)
        have hUk1_open : IsOpen Uk1 := isOpen_iUnion fun _ ↦ isOpen_ball
        have hUk1_ne : Uk1.Nonempty :=
          ⟨ih.2.1 0, mem_iUnion.2 ⟨0, mem_ball_self (mul_pos ha (ih.2.2.2.1.radius_pos 0))⟩⟩
        let hexk1 :=
          MeasureTheory.exists_isExactBallPacking_of_isOpen hUk1_open hUk1_ne (hδ_pos (k + 1))
        let ck1 : ℕ → E := Classical.choose hexk1
        let rk1 : ℕ → ℝ := Classical.choose (Classical.choose_spec hexk1)
        have hspeck1 := Classical.choose_spec (Classical.choose_spec hexk1)
        ⟨Uk1, ck1, rk1, hspeck1.1, hspeck1.2.1⟩)
  let U : ℕ → Set E := fun k ↦ (step k).1
  let c : ℕ → ℕ → E := fun k ↦ (step k).2.1
  let r : ℕ → ℕ → ℝ := fun k ↦ (step k).2.2.1
  have hU0 : U 0 = (Ω : Set E) := rfl
  have hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j) := fun _ ↦ rfl
  have hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k) := fun k ↦ (step k).2.2.2.1
  have hr_le : ∀ k j, r k j ≤ δ k := fun k j ↦ (step k).2.2.2.2 j
  have hsum_unif : Summable (fun k : ℕ ↦ a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k) := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hgeom.congr fun k ↦ ?_
    dsimp [δ]
    rw [← mul_assoc, mul_comm (a ^ (-((k + 1 : ℕ) : ℝ) * α)) ((1 / 2 : ℝ) ^ k), mul_assoc,
      ← Real.rpow_add ha, neg_mul, neg_add_cancel, Real.rpow_zero, mul_one]
  have hsum_Lp : Summable (fun k : ℕ ↦
      a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k * (a ^ (k * finrank ℝ E)) ^ (1 / p.toReal)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum_unif
    have hpow_le_one : (a ^ (k * finrank ℝ E)) ^ (1 / p.toReal) ≤ 1 :=
      Real.rpow_le_one (pow_nonneg ha.le _) (pow_le_one₀ ha.le ha1.le) (one_div_nonneg.2 hp_pos.le)
    calc a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k * (a ^ (k * finrank ℝ E)) ^ (1 / p.toReal)
        ≤ a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k * 1 :=
          mul_le_mul_of_nonneg_left hpow_le_one (by positivity)
      _ = a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k := mul_one _
  let f : E → E := iteratedUniformLimit c r a α
  obtain ⟨hunif_f, hf_cont, hdisp_f⟩ :=
    tendstoUniformly_iteratedApprox ha ha1 hUsucc hpack hα.le hδ_nonneg hr_le hsum_unif
  have hf_bdd_Ω : Bornology.IsBounded (f '' (Ω : Set E)) := by
    obtain ⟨R₀, hR₀⟩ := hΩbdd.subset_closedBall (0 : E)
    let C_disp : ℝ := ∑' k : ℕ, (2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k)
    refine isBounded_iff_forall_norm_le.2 ⟨C_disp + R₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ R₀ := by simpa using hR₀ hx
    calc ‖f x‖ ≤ ‖x‖ + ‖f x - x‖ := norm_le_insert' _ _
      _ ≤ R₀ + C_disp := add_le_add hx_norm (hdisp_f x)
      _ = C_disp + R₀ := add_comm _ _
  have hf_eq_ann : EqOn f (iteratedPointwiseLimit c r a α)
      (ball (c 0 0) (r 0 0) \ closedBall (c 0 0) (a * r 0 0)) := fun x hx ↦
    iteratedUniformLimit_eq_iteratedPointwiseLimit_on_annulus ha1 hUsucc hpack α hunif_f hx
  have hf_ae_lim : f =ᵐ[volume.restrict (Ω : Set E)] iteratedPointwiseLimit c r a α := by
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet]
    have hsub_null : {x | ¬ f x = iteratedPointwiseLimit c r a α x} ∩ (Ω : Set E) ⊆
        (Ω : Set E) \ ⋃ k, ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) := by
      rintro x ⟨hneq, hxΩ⟩
      refine ⟨hxΩ, fun hmem ↦ hneq ?_⟩
      rcases mem_iUnion.1 hmem with ⟨k, hxk⟩
      rcases mem_iUnion.1 hxk with ⟨j, hxj⟩
      exact iteratedUniformLimit_eq_iteratedPointwiseLimit_on_annulus ha1 hUsucc hpack α
        hunif_f hxj
    exact measure_mono_null hsub_null
      (volume_diff_iUnion_iteratedPacking_annuli_eq_zero hΩfin ha ha1 hU0 hUsucc hpack)
  obtain ⟨hlim_W1p, hlim_fderiv⟩ := memW1p_iteratedPointwiseLimit (by omega) hΩbdd ha ha1
    hU0 hUsucc hpack hα.le hδ_nonneg hr_le hp1.le hptop hcrit hsum_Lp
  have hf_W1p : MemW1p p Ω f := hlim_W1p.congr_ae hf_ae_lim.symm
  have hf_fderiv : weakFDeriv Ω f =ᵐ[volume.restrict (Ω : Set E)] iteratedDerivField c r a α := by
    have hwd : HasWeakFDerivOn volume Ω f (weakFDeriv Ω (iteratedPointwiseLimit c r a α)) :=
      hlim_W1p.hasWeakFDerivOn_weakFDeriv.congr_ae hf_ae_lim.symm
    exact (ae_eq_weakFDeriv_of_hasWeakFDerivOn hwd).symm.trans hlim_fderiv
  have hf_wqr : IsWeaklyQuasiregular K Ω f :=
    isWeaklyQuasiregular_of_weakFDeriv_ae_eq_iteratedDerivField (by omega) hΩfin ha ha1
      hU0 hUsucc hpack hK hα hK_dil (hf_W1p.memW1pLoc.mono_exponent hp1.le) hf_fderiv
  have hf_not_w1n : ¬ MemW1pLoc volume Ω (ENNReal.ofReal (finrank ℝ E : ℝ)) f :=
    not_memW1pLoc_critical_iteratedLimit (by omega) ha ha1 hU0 hUsucc hpack hα hf_eq_ann
      hf_fderiv
  have hf_not_qr : ∀ K' : ℝ, ¬ IsQuasiregular K' Ω f := fun _ hqr ↦
    hf_not_w1n hqr.memW1pLoc
  exact ⟨f, hf_W1p, hf_cont.continuousOn, hf_bdd_Ω, hf_wqr, hf_not_w1n, hf_not_qr⟩

/-- **Refutation of the weak $L^{nK}_{\mathrm{loc}}$ Iwaniec–Martin conjecture**
(`arXiv:2605.01535`, eq. (1.1) / `\eqref{weak IM}`): in dimension `n = 3` on the unit ball
`B(0, 1)` with `K = 2`, `theorem_main` produces a bounded continuous weakly `2`-quasiregular
mapping (hence in `L^{3 · 2}_loc`) that is not `2`-quasiregular. -/
theorem not_iwaniecMartinWeakLpConjecture : ¬ IwaniecMartinWeakLpConjecture := by
  intro hconj
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hfin3 : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let Ω : Opens E3 := ⟨ball (0 : E3) 1, isOpen_ball⟩
  have hΩne : (Ω : Set E3).Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have hΩbdd : Bornology.IsBounded (Ω : Set E3) := isBounded_ball
  let p : ℝ≥0∞ := ENNReal.ofReal (3 / 2 : ℝ)
  have hp1 : 1 < p := by
    dsimp [p]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
  have hp_lt : p < ENNReal.ofReal ((finrank ℝ E3 : ℝ) * 2 / (2 + 1)) := by
    rw [hfin3]
    dsimp [p]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
  obtain ⟨f, hf_W1p, -, hf_bdd, hf_wqr, -, hf_not_qr⟩ :=
    theorem_main (by omega) hΩne hΩbdd (by norm_num : (1 : ℝ) ≤ 2) hp1 hp_lt
  have hf_Lp_loc : ∀ K₀ : Set E3, K₀ ⊆ (Ω : Set E3) → IsCompact K₀ →
      MemLp f (ENNReal.ofReal ((3 : ℝ) * 2)) (volume.restrict K₀) := by
    intro K₀ hK₀Ω hK₀
    obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.1 hf_bdd
    have : IsFiniteMeasure (volume.restrict K₀) := ⟨by simpa using hK₀.measure_lt_top⟩
    refine MemLp.of_bound
      (hf_W1p.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hK₀Ω le_rfl))
      M₀ ?_
    filter_upwards [ae_restrict_mem hK₀.isClosed.measurableSet] with x hx
    exact hM₀ (f x) ⟨x, hK₀Ω hx, rfl⟩
  exact hf_not_qr 2 (hconj 3 (by decide) 2 (by norm_num) Ω f hf_Lp_loc hf_wqr)

end MainTheoremSection

end Papers.arxiv_2605_01535

