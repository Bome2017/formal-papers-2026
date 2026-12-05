module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Cristofaro-Gardiner, "The symplectic
   Hadamard question", arXiv:2607.12940, https://arxiv.org/abs/2607.12940. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Symplectic.Manifold.Darboux

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare

/-!
# Local Euclidean cutoff, Poincaré primitive, and radial coercivity helpers

This auxiliary module provides self-contained Euclidean calculus and standard-symplectic estimates
on `V = EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` used in the proof of Proposition 2.2.1
(`prop:weinstein`) in `Papers.arxiv_2607_12940.Weinstein`:

1. The smooth Euclidean squared norm `euclNormSq z = ‖z.1‖² + ‖z.2‖²` (avoiding the non-smooth
   `Prod` max-norm), its convexity, compactness of closed balls, and differential bound.
2. A smooth logarithmic radial cutoff `χ : V → ℝ` transitioning from `1` on `{N₂ ≤ a²}` to `0` on
   `{N₂ ≥ b²}` with derivative bound `|dχ_z(w)| ≤ (M_ρ / log(b / a)) * √N₂(w) / √N₂(z)`.
3. A smooth Poincaré primitive `h` on `{N₂ < R²}` with `h 0 = 0` and quadratic bound
   `|h z| ≤ C_h * N₂(z)` on `{N₂ ≤ (R / 2)²}` for any closed 1-form vanishing at `0`.
4. Radial coercivity and gradient bounds for `F(z) = ‖G z‖²` when `G 0 = 0` and `dG_0` is a
   continuous linear isomorphism.
5. An `L²`-norm bound for vectors via pairing with `stdSymplecticForm`, and the zero-dimensional
   symplectomorphism edge case (`n = 0`).

## Main declarations

* `Papers.arxiv_2607_12940.euclNormSq`: smooth Euclidean squared norm on `ℝⁿ × ℝⁿ`.
* `Papers.arxiv_2607_12940.exists_smooth_log_radial_cutoff`: logarithmic radial cutoff with
  quantitative gradient bound.
* `Papers.arxiv_2607_12940.exists_poincare_primitive_with_quad_bound`: Poincaré primitive with
  quadratic vanishing bound at `0`.
* `Papers.arxiv_2607_12940.exists_radial_coercivity_for_norm_sq_comp`: local radial coercivity
  and differential upper bound for `‖G z‖²`.
* `Papers.arxiv_2607_12940.sqrt_euclNormSq_le_of_stdSymplecticForm_eq`: Euclidean norm bound via
  the standard symplectic pairing.
* `Papers.arxiv_2607_12940.exists_symplectomorphism_of_finrank_eq_zero`: zero-dimensional
  symplectomorphism edge case.

## Source correspondence

* Technical analytic support for Section 2.2.1 (L585–605 of `hadamard_arxiv.tex`), Proposition
  `prop:weinstein`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Real Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2607_12940

/-! ### Smooth Euclidean squared norm on `ℝⁿ × ℝⁿ` -/

/-- Smooth Euclidean squared norm `N₂(z) = ‖z.1‖² + ‖z.2‖²` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` (avoiding the non-smooth `Prod` max-norm). -/
def euclNormSq {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

/-- `euclNormSq` is everywhere nonnegative. -/
theorem euclNormSq_nonneg {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    0 ≤ euclNormSq z := by
  unfold euclNormSq
  positivity

/-- `euclNormSq` vanishes at `0`. -/
@[simp]
theorem euclNormSq_zero {n : ℕ} :
    euclNormSq (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [euclNormSq]

/-- `euclNormSq z = 0` if and only if `z = 0`. -/
theorem euclNormSq_eq_zero_iff {n : ℕ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    euclNormSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold euclNormSq at h
    have h1 : ‖z.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    have h2 : ‖z.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
      (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
  · rintro rfl
    exact euclNormSq_zero

/-- `euclNormSq z > 0` if and only if `z ≠ 0`. -/
theorem euclNormSq_pos_iff {n : ℕ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    0 < euclNormSq z ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ h0
    exact hne (euclNormSq_eq_zero_iff.mpr h0).symm
  · intro hz
    exact ⟨euclNormSq_nonneg z, fun h0 ↦ hz (euclNormSq_eq_zero_iff.mp h0.symm)⟩

/-- Scaling homogeneity of `euclNormSq`: `N₂(c • z) = c² * N₂(z)`. -/
theorem euclNormSq_smul {n : ℕ} (c : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    euclNormSq (c • z) = c ^ 2 * euclNormSq z := by
  simp only [euclNormSq, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

/-- The product max-norm is bounded by `√(euclNormSq z)`. -/
theorem norm_le_sqrt_euclNormSq {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ≤ √(euclNormSq z) := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [← Real.sqrt_sq (norm_nonneg z.1)]
    exact Real.sqrt_le_sqrt (by unfold euclNormSq; linarith [sq_nonneg ‖z.2‖])
  · rw [← Real.sqrt_sq (norm_nonneg z.2)]
    exact Real.sqrt_le_sqrt (by unfold euclNormSq; linarith [sq_nonneg ‖z.1‖])

/-- `euclNormSq z` is bounded by twice the squared product max-norm. -/
theorem euclNormSq_le_two_mul_norm_sq {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    euclNormSq z ≤ 2 * ‖z‖ ^ 2 := by
  have h1 : ‖z.1‖ ≤ ‖z‖ := le_max_left ‖z.1‖ ‖z.2‖
  have h2 : ‖z.2‖ ≤ ‖z‖ := le_max_right ‖z.1‖ ‖z.2‖
  have h1' : ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg z.1]) h1
  have h2' : ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg z.2]) h2
  unfold euclNormSq
  linarith

/-- `euclNormSq` is `C^∞`. -/
theorem contDiff_euclNormSq {n : ℕ} :
    ContDiff ℝ ∞ (euclNormSq (n := n)) :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).add ((contDiff_norm_sq ℝ).comp contDiff_snd)

/-- `euclNormSq` is continuous. -/
theorem continuous_euclNormSq {n : ℕ} :
    Continuous (euclNormSq (n := n)) :=
  contDiff_euclNormSq.continuous

/-- Open Euclidean ball `{z | euclNormSq z < r ^ 2}` is open. -/
theorem isOpen_euclBall {n : ℕ} (r : ℝ) :
    IsOpen {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | euclNormSq z < r ^ 2} :=
  isOpen_lt continuous_euclNormSq continuous_const

/-- Closed Euclidean ball `{z | euclNormSq z ≤ r ^ 2}` is compact. -/
theorem isCompact_euclClosedBall {n : ℕ} (r : ℝ) :
    IsCompact {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | euclNormSq z ≤ r ^ 2} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_euclNormSq continuous_const) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨|r|, fun z hz ↦ ?_⟩
  calc ‖z‖ ≤ √(euclNormSq z) := norm_le_sqrt_euclNormSq z
    _ ≤ √(r ^ 2) := Real.sqrt_le_sqrt hz
    _ = |r| := Real.sqrt_sq_eq_abs r

/-- Open Euclidean ball `{z | euclNormSq z < r ^ 2}` is convex. -/
theorem convex_euclBall {n : ℕ} (r : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | euclNormSq z < r ^ 2} := by
  intro x hx y hy u v hu hv huv
  simp only [mem_ofPred_eq] at hx hy ⊢
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    simpa [hv1] using hy
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have hu1 : u = 1 := by linarith
    simpa [hu1] using hx
  have hsq_conv : ∀ a b : EuclideanSpace ℝ (Fin n),
      ‖u • a + v • b‖ ^ 2 ≤ u * ‖a‖ ^ 2 + v * ‖b‖ ^ 2 := fun a b ↦ by
    have htri : ‖u • a + v • b‖ ≤ u * ‖a‖ + v * ‖b‖ := by
      calc ‖u • a + v • b‖ ≤ ‖u • a‖ + ‖v • b‖ := norm_add_le _ _
        _ = u * ‖a‖ + v * ‖b‖ := by
            simp [norm_smul, Real.norm_eq_abs, abs_of_pos hu_pos, abs_of_pos hv_pos]
    have hnn1 : 0 ≤ u * ‖a‖ + v * ‖b‖ := by positivity
    have hsq1 : ‖u • a + v • b‖ ^ 2 ≤ (u * ‖a‖ + v * ‖b‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (u • a + v • b)]) htri
    have hcs : (u * ‖a‖ + v * ‖b‖) ^ 2 ≤ (u + v) * (u * ‖a‖ ^ 2 + v * ‖b‖ ^ 2) := by
      have hdiff : (u + v) * (u * ‖a‖ ^ 2 + v * ‖b‖ ^ 2) - (u * ‖a‖ + v * ‖b‖) ^ 2 =
          u * v * (‖a‖ - ‖b‖) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (‖a‖ - ‖b‖))]
    rw [huv, one_mul] at hcs
    exact hsq1.trans hcs
  have h1 := hsq_conv x.1 y.1
  have h2 := hsq_conv x.2 y.2
  calc euclNormSq (u • x + v • y)
      = ‖u • x.1 + v • y.1‖ ^ 2 + ‖u • x.2 + v • y.2‖ ^ 2 := rfl
    _ ≤ u * euclNormSq x + v * euclNormSq y := by unfold euclNormSq; linarith
    _ < u * r ^ 2 + v * r ^ 2 := by nlinarith
    _ = r ^ 2 := by nlinarith

/-- Fréchet derivative formula for `euclNormSq`. -/
private theorem fderiv_euclNormSq_apply {n : ℕ}
    (z w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ euclNormSq z w = 2 * (⟪z.1, w.1⟫_ℝ + ⟪z.2, w.2⟫_ℝ) := by
  have heq : (euclNormSq (n := n)) = fun y ↦ ⟪y.1, y.1⟫_ℝ + ⟪y.2, y.2⟫_ℝ := by
    funext y
    rw [euclNormSq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪y.1, y.1⟫_ℝ) z :=
    differentiableAt_fst.inner ℝ differentiableAt_fst
  have hd2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪y.2, y.2⟫_ℝ) z :=
    differentiableAt_snd.inner ℝ differentiableAt_snd
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪y.1, y.1⟫_ℝ) z w = 2 * ⟪z.1, w.1⟫_ℝ := by
    rw [fderiv_inner_apply (𝕜 := ℝ) differentiableAt_fst differentiableAt_fst w, fderiv_fst,
      ContinuousLinearMap.coe_fst', real_inner_comm w.1 z.1]
    ring
  have hf2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪y.2, y.2⟫_ℝ) z w = 2 * ⟪z.2, w.2⟫_ℝ := by
    rw [fderiv_inner_apply (𝕜 := ℝ) differentiableAt_snd differentiableAt_snd w, fderiv_snd,
      ContinuousLinearMap.coe_snd', real_inner_comm w.2 z.2]
    ring
  have hadd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪y.1, y.1⟫_ℝ + ⟪y.2, y.2⟫_ℝ) z =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ⟪y.1, y.1⟫_ℝ) z +
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ⟪y.2, y.2⟫_ℝ) z :=
    (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
  rw [heq, hadd, add_apply, hf1, hf2]
  ring

/-- Cauchy–Schwarz bound for the differential of `euclNormSq`. -/
private theorem abs_fderiv_euclNormSq_le {n : ℕ}
    (z w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    |fderiv ℝ euclNormSq z w| ≤ 2 * √(euclNormSq z) * √(euclNormSq w) := by
  rw [fderiv_euclNormSq_apply]
  have hcs1 : |⟪z.1, w.1⟫_ℝ| ≤ ‖z.1‖ * ‖w.1‖ := abs_real_inner_le_norm z.1 w.1
  have hcs2 : |⟪z.2, w.2⟫_ℝ| ≤ ‖z.2‖ * ‖w.2‖ := abs_real_inner_le_norm z.2 w.2
  have hsum : |⟪z.1, w.1⟫_ℝ + ⟪z.2, w.2⟫_ℝ| ≤ ‖z.1‖ * ‖w.1‖ + ‖z.2‖ * ‖w.2‖ :=
    (abs_add_le _ _).trans (add_le_add hcs1 hcs2)
  have hsq : (‖z.1‖ * ‖w.1‖ + ‖z.2‖ * ‖w.2‖) ^ 2 ≤ euclNormSq z * euclNormSq w := by
    unfold euclNormSq
    nlinarith [sq_nonneg (‖z.1‖ * ‖w.2‖ - ‖z.2‖ * ‖w.1‖)]
  have hle : ‖z.1‖ * ‖w.1‖ + ‖z.2‖ * ‖w.2‖ ≤ √(euclNormSq z) * √(euclNormSq w) := by
    rw [← Real.sqrt_mul (euclNormSq_nonneg z),
      ← Real.sqrt_sq (by positivity : 0 ≤ ‖z.1‖ * ‖w.1‖ + ‖z.2‖ * ‖w.2‖)]
    exact Real.sqrt_le_sqrt hsq
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-! ### Smooth logarithmic radial cutoff -/

/-- Uniform global derivative bound `M_ρ ≥ 0` on `ℝ` for `ρ(s) = 1 - Real.smoothTransition s`. -/
theorem exists_deriv_bound_one_sub_smoothTransition :
    ∃ M_ρ : ℝ, 0 ≤ M_ρ ∧ ∀ s : ℝ, |deriv (fun t ↦ 1 - Real.smoothTransition t) s| ≤ M_ρ := by
  let ρ : ℝ → ℝ := fun t ↦ 1 - Real.smoothTransition t
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub Real.smoothTransition.contDiff
  have hcont : Continuous (deriv ρ) := (contDiff_infty_iff_deriv.mp hρ).2.continuous
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv ρ) (s := Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun s ↦ ?_⟩
  by_cases hs0 : s < 0
  · have hev : ρ =ᶠ[𝓝 s] fun _ ↦ 1 := by
      filter_upwards [gt_mem_nhds hs0] with t ht
      simp [ρ, Real.smoothTransition.zero_of_nonpos ht.le]
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right M₀ 0
  by_cases hs1 : 1 < s
  · have hev : ρ =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [lt_mem_nhds hs1] with t ht
      simp [ρ, Real.smoothTransition.one_of_one_le ht.le]
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right M₀ 0
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hs0, not_lt.mp hs1⟩
  exact (Real.norm_eq_abs _ ▸ hM₀ s hsIcc).trans (le_max_left M₀ 0)

/-- Smooth logarithmic radial cutoff `χ : V → ℝ` on `{a² ≤ N₂ ≤ b²}` (`0 < a < b`) with
`0 ≤ χ ≤ 1`, `χ = 1` on `{N₂ ≤ a²}`, `χ = 0` on `{N₂ ≥ b²}`, `tsupport χ ⊆ {N₂ ≤ b²}`, and
quantitative derivative bound
`|fderiv ℝ χ z w| ≤ (M_ρ / log (b / a)) * √(N₂ w) / √(N₂ z)` for all `z ≠ 0`. -/
theorem exists_smooth_log_radial_cutoff {n : ℕ} {a b M_ρ : ℝ}
    (ha : 0 < a) (hab : a < b) (hM_ρ : 0 ≤ M_ρ)
    (hderiv_ρ : ∀ s : ℝ, |deriv (fun t ↦ 1 - Real.smoothTransition t) s| ≤ M_ρ) :
    ∃ χ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z, euclNormSq z ≤ a ^ 2 → χ z = 1) ∧
      (∀ z, b ^ 2 ≤ euclNormSq z → χ z = 0) ∧
      tsupport χ ⊆ {z | euclNormSq z ≤ b ^ 2} ∧
      ∀ z w, z ≠ 0 →
        |fderiv ℝ χ z w| ≤ (M_ρ / Real.log (b / a)) * √(euclNormSq w) / √(euclNormSq z) := by
  let ρ : ℝ → ℝ := fun t ↦ 1 - Real.smoothTransition t
  have hρ_smooth : ContDiff ℝ ∞ ρ := contDiff_const.sub Real.smoothTransition.contDiff
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb : 0 < b := ha.trans hab
  have hlog_sub : Real.log (b ^ 2) - Real.log (a ^ 2) = 2 * Real.log (b / a) := by
    rw [Real.log_pow, Real.log_pow, Real.log_div hb.ne' ha.ne']
    ring
  have hlog_ba_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hdenom_pos : 0 < Real.log (b ^ 2) - Real.log (a ^ 2) := by linarith
  let τ : ℝ → ℝ := fun u ↦ (Real.log u - Real.log (a ^ 2)) / (Real.log (b ^ 2) - Real.log (a ^ 2))
  let χ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ if z = 0 then 1 else ρ (τ (euclNormSq z))
  have hχ_one : ∀ z, euclNormSq z ≤ a ^ 2 → χ z = 1 := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [χ, hz0]
    · have hpos : 0 < euclNormSq z := euclNormSq_pos_iff.mpr hz0
      have hτ_le : τ (euclNormSq z) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.log_le_log hpos hz)) hdenom_pos.le
      simp [χ, hz0, ρ, Real.smoothTransition.zero_of_nonpos hτ_le]
  have hχ_zero : ∀ z, b ^ 2 ≤ euclNormSq z → χ z = 0 := by
    intro z hz
    have hpos : 0 < euclNormSq z := lt_of_lt_of_le (by positivity) hz
    have hz0 : z ≠ 0 := euclNormSq_pos_iff.mp hpos
    have hτ_ge : 1 ≤ τ (euclNormSq z) := by
      rw [le_div_iff₀ hdenom_pos, one_mul]
      linarith [Real.log_le_log (by positivity : 0 < b ^ 2) hz]
    simp [χ, hz0, ρ, Real.smoothTransition.one_of_one_le hτ_ge]
  have hχ_smooth : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    by_cases hz₀ : z₀ = 0
    · subst hz₀
      have hmem : {z | euclNormSq z < a ^ 2} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n) × _) :=
        (isOpen_euclBall a).mem_nhds (by simp [ha2])
      refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hmem] with z hz
      exact hχ_one z hz.le
    · have hpos₀ : 0 < euclNormSq z₀ := euclNormSq_pos_iff.mpr hz₀
      have hev : χ =ᶠ[𝓝 z₀] fun z ↦ ρ (τ (euclNormSq z)) := by
        filter_upwards [isOpen_ne.mem_nhds hz₀] with z hz
        simp [χ, hz]
      have hτ_smooth : ContDiffAt ℝ ∞ (fun z ↦ τ (euclNormSq z)) z₀ := by
        dsimp only [τ]
        exact ((contDiff_euclNormSq.contDiffAt.log hpos₀.ne').sub contDiffAt_const).div_const _
      exact (hρ_smooth.contDiffAt.comp z₀ hτ_smooth).congr_of_eventuallyEq hev
  have hχ_bounds : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := by
    intro z
    by_cases hz0 : z = 0
    · simp [χ, hz0]
    · simp only [χ, hz0, ↓reduceIte, ρ]
      exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
        sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hsupp : tsupport χ ⊆ {z | euclNormSq z ≤ b ^ 2} := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_le continuous_euclNormSq continuous_const)
    by_contra hnb
    exact hz (hχ_zero z (le_of_not_ge hnb))
  refine ⟨χ, hχ_smooth, hχ_bounds, hχ_one, hχ_zero, hsupp, fun z w hz0 ↦ ?_⟩
  have hpos : 0 < euclNormSq z := euclNormSq_pos_iff.mpr hz0
  have hev : χ =ᶠ[𝓝 z] fun y ↦ (ρ ∘ τ) (euclNormSq y) := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with y hy
    simp [χ, hy]
  have hτ_deriv : HasDerivAt τ
      ((euclNormSq z)⁻¹ / (Real.log (b ^ 2) - Real.log (a ^ 2))) (euclNormSq z) := by
    dsimp only [τ]
    exact ((Real.hasDerivAt_log hpos.ne').sub_const (Real.log (a ^ 2))).div_const _
  have hρ_deriv : HasDerivAt ρ (deriv ρ (τ (euclNormSq z))) (τ (euclNormSq z)) :=
    (hρ_smooth.differentiable (by simp) _).hasDerivAt
  have hchain1 : HasDerivAt (ρ ∘ τ)
      (deriv ρ (τ (euclNormSq z)) * ((euclNormSq z)⁻¹ / (Real.log (b ^ 2) - Real.log (a ^ 2))))
      (euclNormSq z) :=
    hρ_deriv.comp (euclNormSq z) hτ_deriv
  have hN_diff : DifferentiableAt ℝ euclNormSq z :=
    contDiff_euclNormSq.differentiable (by simp) z
  have hchain2 : HasFDerivAt (fun y ↦ (ρ ∘ τ) (euclNormSq y))
      ((deriv ρ (τ (euclNormSq z)) *
        ((euclNormSq z)⁻¹ / (Real.log (b ^ 2) - Real.log (a ^ 2)))) •
        fderiv ℝ euclNormSq z) z :=
    hchain1.comp_hasFDerivAt z hN_diff.hasFDerivAt
  have hfderiv_χ : fderiv ℝ χ z w =
      (deriv ρ (τ (euclNormSq z)) *
        ((euclNormSq z)⁻¹ / (Real.log (b ^ 2) - Real.log (a ^ 2)))) *
      fderiv ℝ euclNormSq z w := by
    rw [hev.fderiv_eq, hchain2.fderiv, smul_apply, smul_eq_mul]
  rw [hfderiv_χ, hlog_sub, abs_mul, abs_mul]
  have hpos_sqrt : 0 < √(euclNormSq z) := Real.sqrt_pos.mpr hpos
  have habs_inv : |(euclNormSq z)⁻¹ / (2 * Real.log (b / a))| =
      (2 * Real.log (b / a) * euclNormSq z)⁻¹ := by
    rw [abs_of_pos (div_pos (inv_pos.mpr hpos) (by positivity)), inv_div_comm]
    ring
  rw [habs_inv]
  calc |deriv ρ (τ (euclNormSq z))| * (2 * Real.log (b / a) * euclNormSq z)⁻¹ *
        |fderiv ℝ euclNormSq z w|
      ≤ M_ρ * (2 * Real.log (b / a) * euclNormSq z)⁻¹ *
          (2 * √(euclNormSq z) * √(euclNormSq w)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (hderiv_ρ _) (by positivity))
          (abs_fderiv_euclNormSq_le z w) (abs_nonneg _) ?_
        positivity
    _ = (M_ρ / Real.log (b / a)) * √(euclNormSq w) / √(euclNormSq z) := by
        set s := √(euclNormSq z)
        have hs_sq : euclNormSq z = s * s := (Real.mul_self_sqrt hpos.le).symm
        have hne1 : Real.log (b / a) ≠ 0 := hlog_ba_pos.ne'
        have hne2 : s ≠ 0 := hpos_sqrt.ne'
        rw [hs_sq]
        field_simp

/-! ### Zero-dimensional edge case (`n = 0`) -/

/-- Zero-dimensional case: on a simply connected manifold with `Module.finrank ℝ E = 0`, any
smooth two-form `Ω` is globally symplectomorphic to `(ℝ⁰ × ℝ⁰, ω_std)`. -/
theorem exists_symplectomorphism_of_finrank_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M] [IsManifold I ∞ M]
    (Ω : SmoothTwoForm I M) (p : M) (h0 : Module.finrank ℝ E = 0) :
    ∃ Φ : M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0))⟯
        (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)),
      SmoothForm.mpullback Φ Φ.contMDiff
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 0))).constSmooth = Ω := by
  let V₀ := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)
  have hE : Subsingleton E := (Module.finrank_eq_zero_iff_of_free ℝ E).mp h0
  have hH : Subsingleton H := I.injective.subsingleton
  have hM_open : ∀ x : M, IsOpen ({x} : Set M) := by
    intro x
    have hsingleton : ({x} : Set M) = (chartAt H x).source := by
      ext y
      simp only [mem_singleton_iff]
      refine ⟨fun hy ↦ hy ▸ mem_chart_source H x, fun hy ↦ ?_⟩
      have heq : chartAt H x y = chartAt H x x := Subsingleton.elim _ _
      exact (chartAt H x).injOn hy (mem_chart_source H x) heq
    rw [hsingleton]
    exact (chartAt H x).open_source
  have hclopen : IsClopen ({p} : Set M) := ⟨isClosed_singleton, hM_open p⟩
  have huniv : ({p} : Set M) = univ :=
    (isClopen_iff.mp hclopen).resolve_left (singleton_nonempty p).ne_empty
  have hM : Subsingleton M :=
    ⟨fun x y ↦ by
      have hx : x = p := mem_singleton_iff.mp (huniv.symm ▸ mem_univ x)
      have hy : y = p := mem_singleton_iff.mp (huniv.symm ▸ mem_univ y)
      exact hx.trans hy.symm⟩
  let e : M ≃ V₀ :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ p
      left_inv := fun x ↦ Subsingleton.elim p x
      right_inv := fun z ↦ Subsingleton.elim 0 z }
  let Φ : M ≃ₘ⟮I, 𝓘(ℝ, V₀)⟯ V₀ :=
    { toEquiv := e
      contMDiff_toFun := contMDiff_const
      contMDiff_invFun := contMDiff_const }
  refine ⟨Φ, ?_⟩
  rw [SmoothBundleForm.ext_eval₂_iff]
  intro x v w
  have : Subsingleton (TangentSpace I x) := hE
  rw [Subsingleton.elim v 0, SmoothBundleForm.eval₂_zero_left, SmoothBundleForm.eval₂_zero_left]

/-! ### Local Poincaré primitive and Cartan–Hadamard coercivity bounds -/

/-- On a convex open ball `{N₂ < R²}`, a smooth closed 1-form `η` vanishing at `0` admits a `C^∞`
scalar primitive `h : V → ℝ` on `{N₂ < R²}` with `h 0 = 0`, `fderiv ℝ h z v = η z ![v]` on
`{N₂ < R²}`, and quadratic bound `|h z| ≤ C_h * euclNormSq z` on `{N₂ ≤ (R / 2)²}`. -/
theorem exists_poincare_primitive_with_quad_bound {n : ℕ} {R : ℝ} (hR : 0 < R)
    (η : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin 1]→L[ℝ] ℝ)
    (hη_smooth : ContDiffOn ℝ ∞ η {z | euclNormSq z < R ^ 2})
    (hη_closed : ∀ z ∈ {w | euclNormSq w < R ^ 2}, extDeriv η z = 0)
    (hη_zero : η 0 = 0) :
    ∃ (h : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) (C_h : ℝ),
      0 ≤ C_h ∧
      ContDiffOn ℝ ∞ h {z | euclNormSq z < R ^ 2} ∧
      h 0 = 0 ∧
      (∀ z ∈ {w | euclNormSq w < R ^ 2}, ∀ v, fderiv ℝ h z v = η z ![v]) ∧
      ∀ z, euclNormSq z ≤ (R / 2) ^ 2 → |h z| ≤ C_h * euclNormSq z := by
  let V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let B_R : Set V := {z | euclNormSq z < R ^ 2}
  have hB_open : IsOpen B_R := isOpen_euclBall R
  have hB_conv : Convex ℝ B_R := convex_euclBall R
  have h0_mem : (0 : V) ∈ B_R := by simp [B_R, sq_pos_of_pos hR]
  obtain ⟨α, hα_smooth, hα0, hdα⟩ :=
    (hB_conv.starConvex h0_mem).exists_contDiffOn_forall_extDeriv_eq hB_open (r := ⊤) le_top
      hη_smooth hη_closed
  let h : V → ℝ := fun z ↦ α z 0
  have hh_smooth : ContDiffOn ℝ ∞ h B_R :=
    (ContinuousAlternatingMap.apply ℝ V ℝ (0 : Fin 0 → V)).contDiff.comp_contDiffOn hα_smooth
  have hh0 : h 0 = 0 := by simp [h, hα0]
  have hα_eq_const : α = fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (h z) := by
    funext z
    ext v
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv, ContinuousAlternatingMap.constOfIsEmpty_apply]
  have hfderiv_h : ∀ z ∈ B_R, ∀ v : V, fderiv ℝ h z v = η z ![v] := by
    intro z hz v
    have hd := hdα z hz
    rw [hα_eq_const, extDeriv_constOfIsEmpty] at hd
    have hv := congrFun (congrArg DFunLike.coe hd) ![v]
    simpa only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero] using hv
  let e1 : (V [⋀^Fin 1]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).symm
  let D : V → V →L[ℝ] ℝ := fun z ↦ e1 (η z)
  have hfderiv_eq : ∀ z ∈ B_R, fderiv ℝ h z = D z := by
    intro z hz
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := hfderiv_h z hz v
    rw [hv]
    dsimp only [D, e1]
    rw [ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply,
      ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  have hD_smooth : ContDiffOn ℝ ∞ D B_R := e1.contDiff.comp_contDiffOn hη_smooth
  have hD0 : D 0 = 0 := by rw [show D 0 = e1 (η 0) from rfl, hη_zero, map_zero]
  let K_half : Set V := {z | euclNormSq z ≤ (R / 2) ^ 2}
  have hK_sub : K_half ⊆ B_R := fun z hz ↦ by
    change euclNormSq z < R ^ 2
    have hz' : euclNormSq z ≤ (R / 2) ^ 2 := hz
    nlinarith [sq_pos_of_pos hR]
  have hK_compact : IsCompact K_half := isCompact_euclClosedBall (R / 2)
  have hD_deriv_cont : ContinuousOn (fderiv ℝ D) K_half := by
    have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ D B_R) B_R :=
      hD_smooth.fderivWithin hB_open.uniqueDiffOn (by simp)
    refine (h1.continuousOn.mono hK_sub).congr fun z hz ↦ ?_
    exact (fderivWithin_of_isOpen hB_open (hK_sub hz)).symm
  obtain ⟨M_D, hM_D⟩ := hK_compact.exists_bound_of_continuousOn hD_deriv_cont
  let M₁ : ℝ := max M_D 0
  have hM₁_nonneg : 0 ≤ M₁ := le_max_right M_D 0
  refine ⟨h, M₁, hM₁_nonneg, hh_smooth, hh0, hfderiv_h, fun z hz ↦ ?_⟩
  have hseg_K : segment ℝ (0 : V) z ⊆ K_half := by
    rintro w ⟨u, v, hu, hv, huv, rfl⟩
    simp only [smul_zero, zero_add]
    change euclNormSq (v • z) ≤ (R / 2) ^ 2
    rw [euclNormSq_smul]
    have hv2 : v ^ 2 ≤ 1 := by nlinarith
    calc v ^ 2 * euclNormSq z ≤ 1 * (R / 2) ^ 2 :=
        mul_le_mul hv2 hz (euclNormSq_nonneg z) zero_le_one
      _ = (R / 2) ^ 2 := one_mul _
  have hD_bound : ∀ w ∈ segment ℝ (0 : V) z, ‖fderiv ℝ h w‖ ≤ M₁ * ‖z‖ := by
    intro w hw
    have hwK : w ∈ K_half := hseg_K hw
    have hwB : w ∈ B_R := hK_sub hwK
    rw [hfderiv_eq w hwB]
    have hseg_w : segment ℝ (0 : V) w ⊆ K_half := by
      rintro y ⟨u', v', hu', hv', huv', rfl⟩
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hw
      simp only [smul_zero, zero_add, smul_smul]
      refine hseg_K ⟨1 - v' * v, v' * v, ?_, mul_nonneg hv' hv, by ring, by simp⟩
      have : v' * v ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith) hv zero_le_one
      linarith
    have hdiff_D : ∀ y ∈ segment ℝ (0 : V) w, DifferentiableAt ℝ D y := fun y hy ↦
      (hD_smooth.differentiableOn (by simp) y (hK_sub (hseg_w hy))).differentiableAt
        (hB_open.mem_nhds (hK_sub (hseg_w hy)))
    have hderiv_D : ∀ y ∈ segment ℝ (0 : V) w, ‖fderiv ℝ D y‖ ≤ M₁ := fun y hy ↦
      (hM_D y (hseg_w hy)).trans (le_max_left M_D 0)
    have hmvt_D := (convex_segment (0 : V) w).norm_image_sub_le_of_norm_fderiv_le
      hdiff_D hderiv_D (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w)
    rw [hD0, sub_zero, sub_zero] at hmvt_D
    have hnorm_wz : ‖w‖ ≤ ‖z‖ := by
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hw
      simp only [smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hv]
      exact mul_le_of_le_one_left (norm_nonneg z) (by linarith)
    exact hmvt_D.trans (mul_le_mul_of_nonneg_left hnorm_wz hM₁_nonneg)
  have hdiff_h : ∀ w ∈ segment ℝ (0 : V) z, DifferentiableAt ℝ h w := fun w hw ↦
    (hh_smooth.differentiableOn (by simp) w (hK_sub (hseg_K hw))).differentiableAt
      (hB_open.mem_nhds (hK_sub (hseg_K hw)))
  have hmvt_h := (convex_segment (0 : V) z).norm_image_sub_le_of_norm_fderiv_le
    hdiff_h hD_bound (left_mem_segment ℝ 0 z) (right_mem_segment ℝ 0 z)
  rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt_h
  have hnorm_sq : ‖z‖ * ‖z‖ ≤ euclNormSq z := by
    have hle := norm_le_sqrt_euclNormSq z
    calc ‖z‖ * ‖z‖ ≤ √(euclNormSq z) * √(euclNormSq z) :=
        mul_le_mul hle hle (norm_nonneg z) (Real.sqrt_nonneg _)
      _ = euclNormSq z := Real.mul_self_sqrt (euclNormSq_nonneg z)
  calc |h z| ≤ (M₁ * ‖z‖) * ‖z‖ := hmvt_h
    _ = M₁ * (‖z‖ * ‖z‖) := by ring
    _ ≤ M₁ * euclNormSq z := mul_le_mul_of_nonneg_left hnorm_sq hM₁_nonneg

/-- Linear-isomorphism bounds: for any continuous linear equivalence `L : V ≃L[ℝ] W` from
`V = ℝⁿ × ℝⁿ` to a normed space `W`, there exist `c_L > 0` and `C_L > 0` such that
`c_L * euclNormSq z ≤ ‖L z‖ ^ 2 ≤ C_L * euclNormSq z` for all `z : V`. -/
private theorem exists_euclNormSq_bounds_of_continuousLinearEquiv {n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] W) :
    ∃ c_L C_L : ℝ, 0 < c_L ∧ 0 < C_L ∧
      ∀ z, c_L * euclNormSq z ≤ ‖L z‖ ^ 2 ∧ ‖L z‖ ^ 2 ≤ C_L * euclNormSq z := by
  let V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let c₀ : ℝ := (2 * (‖(L.symm : W →L[ℝ] V)‖ + 1) ^ 2)⁻¹
  let C₀ : ℝ := (‖(L : V →L[ℝ] W)‖ + 1) ^ 2
  refine ⟨c₀, C₀, by positivity, by positivity, fun z ↦ ⟨?_, ?_⟩⟩
  · have hsymm : ‖z‖ ≤ (‖(L.symm : W →L[ℝ] V)‖ + 1) * ‖L z‖ := by
      calc ‖z‖ = ‖L.symm (L z)‖ := by rw [L.symm_apply_apply]
        _ ≤ ‖(L.symm : W →L[ℝ] V)‖ * ‖L z‖ := L.symm.toContinuousLinearMap.le_opNorm (L z)
        _ ≤ (‖(L.symm : W →L[ℝ] V)‖ + 1) * ‖L z‖ := by nlinarith [norm_nonneg (L z)]
    have hsq : euclNormSq z ≤ 2 * (‖(L.symm : W →L[ℝ] V)‖ + 1) ^ 2 * ‖L z‖ ^ 2 := by
      calc euclNormSq z ≤ 2 * ‖z‖ ^ 2 := euclNormSq_le_two_mul_norm_sq z
        _ ≤ 2 * ((‖(L.symm : W →L[ℝ] V)‖ + 1) * ‖L z‖) ^ 2 := by gcongr
        _ = 2 * (‖(L.symm : W →L[ℝ] V)‖ + 1) ^ 2 * ‖L z‖ ^ 2 := by ring
    dsimp only [c₀]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  · have hfwd : ‖L z‖ ≤ (‖(L : V →L[ℝ] W)‖ + 1) * √(euclNormSq z) := by
      calc ‖L z‖ ≤ ‖(L : V →L[ℝ] W)‖ * ‖z‖ := L.toContinuousLinearMap.le_opNorm z
        _ ≤ (‖(L : V →L[ℝ] W)‖ + 1) * ‖z‖ := by nlinarith [norm_nonneg z]
        _ ≤ (‖(L : V →L[ℝ] W)‖ + 1) * √(euclNormSq z) :=
          mul_le_mul_of_nonneg_left (norm_le_sqrt_euclNormSq z) (by positivity)
    calc ‖L z‖ ^ 2 ≤ ((‖(L : V →L[ℝ] W)‖ + 1) * √(euclNormSq z)) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (L z)]) hfwd
      _ = C₀ * euclNormSq z := by
        rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg z)]

/-- For a `C^∞` map `G : V → W` into a real inner product space with `G 0 = 0` on `{N₂ < R²}` whose
derivative at `0` is a continuous linear equivalence `L : V ≃L[ℝ] W`, setting `F(z) = ‖G z‖ ^ 2`,
there exist `0 < b ≤ R / 2`, `c₀ > 0`, and `C_F > 0` such that on `{N₂ ≤ b²}`:
1. `c₀ * euclNormSq z ≤ ‖G z‖ ^ 2`,
2. `c₀ * euclNormSq z ≤ fderiv ℝ F z ((1 / 2 : ℝ) • z)`,
3. `|fderiv ℝ F z w| ≤ C_F * √(euclNormSq z) * √(euclNormSq w)` for all `w : V`. -/
theorem exists_radial_coercivity_for_norm_sq_comp {n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {R : ℝ} (hR : 0 < R)
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → W}
    (hG : ContDiffOn ℝ ∞ G {z | euclNormSq z < R ^ 2})
    (hG0 : G 0 = 0)
    (L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] W)
    (hL : fderiv ℝ G 0 = L.toContinuousLinearMap) :
    ∃ (b c₀ C_F : ℝ), 0 < b ∧ b ≤ R / 2 ∧ 0 < c₀ ∧ 0 < C_F ∧
      (∀ z, euclNormSq z ≤ b ^ 2 → c₀ * euclNormSq z ≤ ‖G z‖ ^ 2) ∧
      (∀ z, euclNormSq z ≤ b ^ 2 →
        c₀ * euclNormSq z ≤ fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) z ((1 / 2 : ℝ) • z)) ∧
      ∀ z, euclNormSq z ≤ b ^ 2 → ∀ w,
        |fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) z w| ≤ C_F * √(euclNormSq z) * √(euclNormSq w) := by
  let V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let B_R : Set V := {z | euclNormSq z < R ^ 2}
  have hB_open : IsOpen B_R := isOpen_euclBall R
  obtain ⟨c_L, C_L, hc_L, hC_L, hL_bounds⟩ := exists_euclNormSq_bounds_of_continuousLinearEquiv L
  let ε : ℝ := min (min (√c_L / 4) (c_L / (8 * (√C_L + 1)))) 1
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) zero_lt_one
  have hε_le_one : ε ≤ 1 := min_le_right _ _
  have hε_le_sqrt : ε ≤ √c_L / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_frac : ε ≤ c_L / (8 * (√C_L + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have h0_mem : (0 : V) ∈ B_R := by simp [B_R, sq_pos_of_pos hR]
  have hfderiv_cont : ContinuousAt (fderiv ℝ G) 0 :=
    (hG.contDiffAt (hB_open.mem_nhds h0_mem)).continuousAt_fderiv (by simp)
  have hev : ∀ᶠ z in 𝓝 (0 : V), ‖fderiv ℝ G z - L.toContinuousLinearMap‖ < ε := by
    have hcont_norm : ContinuousAt (fun z ↦ ‖fderiv ℝ G z - L.toContinuousLinearMap‖) 0 :=
      (hfderiv_cont.sub continuousAt_const).norm
    have hlim : Tendsto (fun z ↦ ‖fderiv ℝ G z - L.toContinuousLinearMap‖) (𝓝 0) (𝓝 0) := by
      simpa [hL] using hcont_norm.tendsto
    exact hlim.eventually (Iio_mem_nhds hε)
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hev
  let b : ℝ := min (R / 2) (r₁ / 2)
  have hb_pos : 0 < b := lt_min (by positivity) (by positivity)
  have hb_le : b ≤ R / 2 := min_le_left _ _
  have hsub_BR : {z : V | euclNormSq z ≤ b ^ 2} ⊆ B_R := fun z hz ↦ by
    change euclNormSq z < R ^ 2
    have hz' : euclNormSq z ≤ b ^ 2 := hz
    have hbR : b ^ 2 ≤ (R / 2) ^ 2 := sq_le_sq' (by linarith) hb_le
    nlinarith [sq_pos_of_pos hR]
  have hdiff_near : ∀ z, euclNormSq z ≤ b ^ 2 →
      ‖fderiv ℝ G z - L.toContinuousLinearMap‖ ≤ ε := by
    intro z hz
    have hnorm_z : ‖z‖ < r₁ := by
      calc ‖z‖ ≤ √(euclNormSq z) := norm_le_sqrt_euclNormSq z
        _ ≤ √(b ^ 2) := Real.sqrt_le_sqrt hz
        _ = b := Real.sqrt_sq hb_pos.le
        _ ≤ r₁ / 2 := min_le_right _ _
        _ < r₁ := by linarith
    exact (hr₁_ball (by simpa [mem_ball_zero_iff] using hnorm_z)).le
  have hG_approx : ∀ z, euclNormSq z ≤ b ^ 2 → ‖G z - L z‖ ≤ ε * √(euclNormSq z) := by
    intro z hz
    have hseg : segment ℝ (0 : V) z ⊆ {w : V | euclNormSq w ≤ b ^ 2} := by
      rintro w ⟨u, v, hu, hv, huv, rfl⟩
      simp only [smul_zero, zero_add]
      change euclNormSq (v • z) ≤ b ^ 2
      rw [euclNormSq_smul]
      have hv2 : v ^ 2 ≤ 1 := by nlinarith
      calc v ^ 2 * euclNormSq z ≤ 1 * b ^ 2 :=
          mul_le_mul hv2 hz (euclNormSq_nonneg z) zero_le_one
        _ = b ^ 2 := one_mul _
    have hdiff_GL : ∀ w ∈ segment ℝ (0 : V) z, DifferentiableAt ℝ (fun y ↦ G y - L y) w := by
      intro w hw
      have hwB : w ∈ B_R := hsub_BR (hseg hw)
      exact ((hG.differentiableOn (by simp) w hwB).differentiableAt (hB_open.mem_nhds hwB)).sub
        L.toContinuousLinearMap.differentiableAt
    have hbound_GL : ∀ w ∈ segment ℝ (0 : V) z, ‖fderiv ℝ (fun y ↦ G y - L y) w‖ ≤ ε := by
      intro w hw
      have hwB : w ∈ B_R := hsub_BR (hseg hw)
      have hGd : DifferentiableAt ℝ G w :=
        (hG.differentiableOn (by simp) w hwB).differentiableAt (hB_open.mem_nhds hwB)
      have hfsub : fderiv ℝ (fun y ↦ G y - L y) w = fderiv ℝ G w - L.toContinuousLinearMap :=
        (hGd.hasFDerivAt.sub L.toContinuousLinearMap.hasFDerivAt).fderiv
      rw [hfsub]
      exact hdiff_near w (hseg hw)
    have hmvt := (convex_segment (0 : V) z).norm_image_sub_le_of_norm_fderiv_le
      hdiff_GL hbound_GL (left_mem_segment ℝ 0 z) (right_mem_segment ℝ 0 z)
    simp only [hG0, map_zero, sub_zero] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (norm_le_sqrt_euclNormSq z) hε.le)
  have hfderiv_F : ∀ z ∈ B_R, ∀ w : V,
      fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) z w = 2 * ⟪G z, fderiv ℝ G z w⟫_ℝ := by
    intro z hz w
    have hGd : DifferentiableAt ℝ G z :=
      (hG.differentiableOn (by simp) z hz).differentiableAt (hB_open.mem_nhds hz)
    have heq : (fun y ↦ ‖G y‖ ^ 2) = fun y ↦ ⟪G y, G y⟫_ℝ := by
      funext y
      exact (real_inner_self_eq_norm_sq (G y)).symm
    rw [heq, fderiv_inner_apply (𝕜 := ℝ) hGd hGd w, real_inner_comm (fderiv ℝ G z w) (G z)]
    ring
  let c₀ : ℝ := c_L / 4
  let C_F : ℝ := 2 * (√C_L + ε + 1) ^ 2
  refine ⟨b, c₀, C_F, hb_pos, hb_le, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro z hz
    have hLz : √c_L * √(euclNormSq z) ≤ ‖L z‖ := by
      rw [← Real.sqrt_mul hc_L.le, ← Real.sqrt_sq (norm_nonneg (L z))]
      exact Real.sqrt_le_sqrt (hL_bounds z).1
    have herr : ‖G z - L z‖ ≤ (√c_L / 4) * √(euclNormSq z) :=
      (hG_approx z hz).trans (mul_le_mul_of_nonneg_right hε_le_sqrt (Real.sqrt_nonneg _))
    have hGz : (√c_L / 2) * √(euclNormSq z) ≤ ‖G z‖ := by
      have htri : ‖L z‖ ≤ ‖G z‖ + ‖L z - G z‖ := norm_le_insert' (L z) (G z)
      rw [norm_sub_rev] at htri
      have hnn1 : 0 ≤ √c_L * √(euclNormSq z) := by positivity
      linarith
    have hnn2 : 0 ≤ (√c_L / 2) * √(euclNormSq z) := by positivity
    calc c₀ * euclNormSq z = ((√c_L / 2) * √(euclNormSq z)) ^ 2 := by
          dsimp only [c₀]
          rw [mul_pow, div_pow, Real.sq_sqrt hc_L.le, Real.sq_sqrt (euclNormSq_nonneg z)]
          ring
      _ ≤ ‖G z‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (G z)]) hGz
  · intro z hz
    rw [hfderiv_F z (hsub_BR hz), map_smul, inner_smul_right]
    have h1 : 2 * ((1 / 2 : ℝ) * ⟪G z, fderiv ℝ G z z⟫_ℝ) = ⟪G z, fderiv ℝ G z z⟫_ℝ := by ring
    rw [h1]
    set u := G z - L z
    set v := (fderiv ℝ G z - L.toContinuousLinearMap) z
    have hGu : G z = L z + u := by simp [u]
    have hfv : fderiv ℝ G z z = L z + v := by simp [v]
    have hexp : ⟪G z, fderiv ℝ G z z⟫_ℝ =
        ‖L z‖ ^ 2 + ⟪L z, v⟫_ℝ + ⟪u, L z⟫_ℝ + ⟪u, v⟫_ℝ := by
      rw [hGu, hfv, inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
      ring
    have hu_le : ‖u‖ ≤ ε * √(euclNormSq z) := hG_approx z hz
    have hv_le : ‖v‖ ≤ ε * √(euclNormSq z) := by
      calc ‖v‖ ≤ ‖fderiv ℝ G z - L.toContinuousLinearMap‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ z
        _ ≤ ε * √(euclNormSq z) :=
          mul_le_mul (hdiff_near z hz) (norm_le_sqrt_euclNormSq z) (norm_nonneg z) hε.le
    have hLz_le : ‖L z‖ ≤ √C_L * √(euclNormSq z) := by
      rw [← Real.sqrt_mul hC_L.le, ← Real.sqrt_sq (norm_nonneg (L z))]
      exact Real.sqrt_le_sqrt (hL_bounds z).2
    have hcs1 : |⟪L z, v⟫_ℝ| ≤ √C_L * ε * euclNormSq z := by
      calc |⟪L z, v⟫_ℝ| ≤ ‖L z‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ (√C_L * √(euclNormSq z)) * (ε * √(euclNormSq z)) :=
          mul_le_mul hLz_le hv_le (norm_nonneg _) (by positivity)
        _ = √C_L * ε * (√(euclNormSq z) * √(euclNormSq z)) := by ring
        _ = √C_L * ε * euclNormSq z := by rw [Real.mul_self_sqrt (euclNormSq_nonneg z)]
    have hcs2 : |⟪u, L z⟫_ℝ| ≤ √C_L * ε * euclNormSq z := by
      calc |⟪u, L z⟫_ℝ| ≤ ‖u‖ * ‖L z‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε * √(euclNormSq z)) * (√C_L * √(euclNormSq z)) :=
          mul_le_mul hu_le hLz_le (norm_nonneg _) (by positivity)
        _ = √C_L * ε * (√(euclNormSq z) * √(euclNormSq z)) := by ring
        _ = √C_L * ε * euclNormSq z := by rw [Real.mul_self_sqrt (euclNormSq_nonneg z)]
    have hNz_nn : 0 ≤ euclNormSq z := euclNormSq_nonneg z
    have hcs3 : |⟪u, v⟫_ℝ| ≤ ε * euclNormSq z := by
      calc |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε * √(euclNormSq z)) * (ε * √(euclNormSq z)) :=
          mul_le_mul hu_le hv_le (norm_nonneg _) (by positivity)
        _ = ε * ε * euclNormSq z := by
          rw [show (ε * √(euclNormSq z)) * (ε * √(euclNormSq z)) =
            ε * ε * (√(euclNormSq z) * √(euclNormSq z)) by ring,
            Real.mul_self_sqrt hNz_nn]
        _ ≤ ε * 1 * euclNormSq z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_le_one hε.le) hNz_nn
        _ = ε * euclNormSq z := by ring
    have herr_sum : (2 * √C_L + 1) * ε ≤ c_L / 4 := by
      have hpos_den : 0 < 8 * (√C_L + 1) := by positivity
      have h1' : (2 * √C_L + 1) * ε ≤ (2 * √C_L + 1) * (c_L / (8 * (√C_L + 1))) :=
        mul_le_mul_of_nonneg_left hε_le_frac (by positivity)
      have h2' : (2 * √C_L + 1) * (c_L / (8 * (√C_L + 1))) ≤ c_L / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ hpos_den (by norm_num)]
        nlinarith [Real.sqrt_nonneg C_L, hc_L]
      exact h1'.trans h2'
    have herr_prod : (2 * √C_L + 1) * ε * euclNormSq z ≤ (c_L / 4) * euclNormSq z :=
      mul_le_mul_of_nonneg_right herr_sum hNz_nn
    have hlow_L : c_L * euclNormSq z ≤ ‖L z‖ ^ 2 := (hL_bounds z).1
    have hneg1 := neg_abs_le ⟪L z, v⟫_ℝ
    have hneg2 := neg_abs_le ⟪u, L z⟫_ℝ
    have hneg3 := neg_abs_le ⟪u, v⟫_ℝ
    have hsum_abs : |⟪L z, v⟫_ℝ| + |⟪u, L z⟫_ℝ| + |⟪u, v⟫_ℝ| ≤ (c_L / 4) * euclNormSq z := by
      have hring : √C_L * ε * euclNormSq z + √C_L * ε * euclNormSq z + ε * euclNormSq z =
          (2 * √C_L + 1) * ε * euclNormSq z := by ring
      linarith
    dsimp only [c₀]
    nlinarith [hc_L, hNz_nn]
  · intro z hz w
    rw [hfderiv_F z (hsub_BR hz), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hGz_le : ‖G z‖ ≤ (√C_L + ε + 1) * √(euclNormSq z) := by
      have hLz_le : ‖L z‖ ≤ √C_L * √(euclNormSq z) := by
        rw [← Real.sqrt_mul hC_L.le, ← Real.sqrt_sq (norm_nonneg (L z))]
        exact Real.sqrt_le_sqrt (hL_bounds z).2
      have htri : ‖G z‖ ≤ ‖L z‖ + ‖G z - L z‖ := norm_le_insert' (G z) (L z)
      have herr := hG_approx z hz
      nlinarith [Real.sqrt_nonneg (euclNormSq z)]
    have hfw_le : ‖fderiv ℝ G z w‖ ≤ (√C_L + ε + 1) * √(euclNormSq w) := by
      have hLw_le : ‖L w‖ ≤ √C_L * √(euclNormSq w) := by
        rw [← Real.sqrt_mul hC_L.le, ← Real.sqrt_sq (norm_nonneg (L w))]
        exact Real.sqrt_le_sqrt (hL_bounds w).2
      have hsub_eq : fderiv ℝ G z w = L w + (fderiv ℝ G z - L.toContinuousLinearMap) w := by simp
      have hdiff_w : ‖(fderiv ℝ G z - L.toContinuousLinearMap) w‖ ≤ ε * √(euclNormSq w) := by
        calc ‖(fderiv ℝ G z - L.toContinuousLinearMap) w‖
            ≤ ‖fderiv ℝ G z - L.toContinuousLinearMap‖ * ‖w‖ :=
              ContinuousLinearMap.le_opNorm _ w
          _ ≤ ε * √(euclNormSq w) :=
            mul_le_mul (hdiff_near z hz) (norm_le_sqrt_euclNormSq w) (norm_nonneg w) hε.le
      calc ‖fderiv ℝ G z w‖ ≤ ‖L w‖ + ‖(fderiv ℝ G z - L.toContinuousLinearMap) w‖ := by
            rw [hsub_eq]; exact norm_add_le _ _
        _ ≤ (√C_L + ε + 1) * √(euclNormSq w) := by nlinarith [Real.sqrt_nonneg (euclNormSq w)]
    calc 2 * |⟪G z, fderiv ℝ G z w⟫_ℝ|
        ≤ 2 * (‖G z‖ * ‖fderiv ℝ G z w‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * (((√C_L + ε + 1) * √(euclNormSq z)) * ((√C_L + ε + 1) * √(euclNormSq w))) := by
          gcongr
      _ = C_F * √(euclNormSq z) * √(euclNormSq w) := by
          dsimp only [C_F]
          ring

/-! ### Standard symplectic flat map norm bound on `ℝⁿ × ℝⁿ` -/

/-- Cauchy–Schwarz upper bound for `stdSymplecticForm` with respect to `euclNormSq`:
`|ω₀(u, v)| ≤ √(euclNormSq u) * √(euclNormSq v)`. -/
theorem abs_stdSymplecticForm_le_sqrt_euclNormSq {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    |stdSymplecticForm u v| ≤ √(euclNormSq u) * √(euclNormSq v) := by
  have h1 := abs_real_inner_le_norm u.1 v.2
  have h2 := abs_real_inner_le_norm u.2 v.1
  have hval : stdSymplecticForm u v = ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ := stdSymplecticForm_apply u v
  have hsub : |⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ| ≤ ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖ :=
    (abs_sub _ _).trans (add_le_add h1 h2)
  have hcs : (‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖) ^ 2 ≤ euclNormSq u * euclNormSq v := by
    unfold euclNormSq
    nlinarith [sq_nonneg (‖u.1‖ * ‖v.1‖ - ‖u.2‖ * ‖v.2‖)]
  have hsqrt : ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖ ≤ √(euclNormSq u) * √(euclNormSq v) := by
    rw [← Real.sqrt_mul (euclNormSq_nonneg u),
      ← Real.sqrt_sq (by positivity : 0 ≤ ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖)]
    exact Real.sqrt_le_sqrt hcs
  exact (hval ▸ hsub).trans hsqrt

/-- For the standard symplectic form `ω₀` on `V = ℝⁿ × ℝⁿ`, if `|ω₀(u, v)| ≤ M * √(euclNormSq v)`
for all `v : V`, then `√(euclNormSq u) ≤ M`. -/
theorem sqrt_euclNormSq_le_of_stdSymplecticForm_eq {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      |stdSymplecticForm u v| ≤ M * √(euclNormSq v)) :
    √(euclNormSq u) ≤ M := by
  by_cases hu : u = 0
  · subst hu
    simpa using hM
  · have hpos : 0 < euclNormSq u := euclNormSq_pos_iff.mpr hu
    have hpos_sqrt : 0 < √(euclNormSq u) := Real.sqrt_pos.mpr hpos
    let v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := (-u.2, u.1)
    have hv_norm : euclNormSq v = euclNormSq u := by
      simp [v, euclNormSq, add_comm]
    have hval : stdSymplecticForm u v = euclNormSq u := by
      simp [v, stdSymplecticForm_apply, euclNormSq]
    have hbd := h v
    rw [hval, hv_norm, abs_of_pos hpos] at hbd
    have hsq : √(euclNormSq u) * √(euclNormSq u) ≤ √(euclNormSq u) * M := by
      rw [Real.mul_self_sqrt hpos.le, mul_comm]
      exact hbd
    exact le_of_mul_le_mul_left hsq hpos_sqrt

end Papers.arxiv_2607_12940
