module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, "Characterizations of
   extremal hyperbolic rates via Herglotz measures and Koenigs linearization", arXiv:2608.18781,
   https://arxiv.org/abs/2608.18781. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicModels
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Korányi Boundary Asymptotics and Valiron Linearization on the Unit Ball

Formalization of Section 4.1 of Rahim Kargar, *Characterizations of
Extremal Hyperbolic Rates via Herglotz Measures and Koenigs Linearization* (`arXiv:2608.18781`),
together with the curvature-`-1` unit-ball hyperbolic metric, proved
under standard Lean axioms.

## Source correspondence

- `Kargar_Extremal_Rate_arXiv.tex`:
  - Section 2: `ballHyperbolicDist`, `sinh_half_ballHyperbolicDist`,
    `ballHyperbolicDist_finOne_eq_two_mul_hyperbolicDist`.
  - Section 4.1: `inner_eq_sum_mul_conj`,
    `norm_one_sub_inner_comm`, `koranyiRegion`, `one_sub_norm_le_norm_one_sub_inner`,
    `norm_one_sub_inner_pos`, `koranyiRegion_nonempty`, `neBot_nhdsWithin_koranyiRegion`.
  - `\label{lem:ball_asymp}`:
    `ballHyperbolicDist_sub_log_one_sub_inner_bounded`,
    `ballHyperbolicDist_sub_log_one_sub_inner_eventually`,
    `ballHyperbolicDist_sub_log_one_sub_inner_isBigO`.
  - `\label{thm:ball}`: `ball_nofix_of_tendsto_sphere`, `valiron_extremal_hyperbolic_rate`, and
    the non-degenerate `n = 2` biholomorphic witness `ballAutomorphFinTwo`, `valironFinTwo`,
    `witness_valiron_fin_two`.
-/

@[expose] public section

namespace Papers.arxiv_2608_18781

open Filter Metric Set TopologicalSpace
open scoped ComplexConjugate InnerProductSpace Topology

/-! ### Korányi regions and curvature-`-1` unit-ball hyperbolic metric -/

section BallMetricAndKoranyi

/-- In `EuclideanSpace ℂ (Fin n)`, `⟪τ, z⟫_ℂ` equals $\sum_j z_j \overline{\tau_j}$. -/
theorem inner_eq_sum_mul_conj {n : ℕ} (τ z : EuclideanSpace ℂ (Fin n)) :
    ⟪τ, z⟫_ℂ = ∑ j, z j * starRingEnd ℂ (τ j) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- Symmetry of the boundary distance term `‖1 - ⟪τ, z⟫_ℂ‖ = ‖1 - ⟪z, τ⟫_ℂ‖`. -/
theorem norm_one_sub_inner_comm {n : ℕ} (τ z : EuclideanSpace ℂ (Fin n)) :
    ‖1 - ⟪τ, z⟫_ℂ‖ = ‖1 - ⟪z, τ⟫_ℂ‖ := by
  rw [← Complex.norm_conj, map_sub, map_one, inner_conj_symm]

/-- Curvature-`-1` hyperbolic distance $\rho_{\mathbb{B}^n}(z, w)$ on `EuclideanSpace ℂ (Fin n)`:
$2\,\mathrm{arsinh}\bigl(\|z - w\| / \sqrt{(1 - \|z\|^2)(1 - \|w\|^2)}\bigr)$. -/
noncomputable def ballHyperbolicDist {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) : ℝ :=
  2 * Real.arsinh (dist z w / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)))
/-- Definitional formula for `ballHyperbolicDist`. -/
lemma ballHyperbolicDist_def {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    ballHyperbolicDist z w =
      2 * Real.arsinh (dist z w / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))) := rfl

/-- On `ball 0 1`, `ballHyperbolicDist` equals twice the `Metric.PoincareBall` distance. -/
theorem ballHyperbolicDist_eq_two_mul_poincareBall_dist {n : ℕ}
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1) :
    ballHyperbolicDist z w =
      2 * dist (Metric.PoincareBall.ofBall ⟨z, hz⟩) (Metric.PoincareBall.ofBall ⟨w, hw⟩) := by
  simp [ballHyperbolicDist_def, Metric.PoincareBall.dist_eq]

/-- In dimension $n = 1$, `ballHyperbolicDist` agrees with twice `TauCeti.hyperbolicDist`. -/
theorem ballHyperbolicDist_finOne_eq_two_mul_hyperbolicDist
    {z w : EuclideanSpace ℂ (Fin 1)} (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1) :
    ballHyperbolicDist z w = 2 * TauCeti.hyperbolicDist (z 0) (w 0) := by
  have hnorm : ∀ u : EuclideanSpace ℂ (Fin 1), ‖u‖ = ‖u 0‖ := fun u ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  have hdist : dist z w = dist (z 0) (w 0) := by
    rw [dist_eq_norm, dist_eq_norm, hnorm (z - w), PiLp.sub_apply]
  rw [ballHyperbolicDist_def, hdist, hnorm z, hnorm w,
    Metric.hyperbolicDist_eq_arsinh (hnorm z ▸ mem_ball_zero_iff.mp hz)
      (hnorm w ▸ mem_ball_zero_iff.mp hw)]

/-- Hyperbolic sine identity $\sinh(\rho_{\mathbb{B}^n}(z, w) / 2) =
\|z - w\| / \sqrt{(1 - \|z\|^2)(1 - \|w\|^2)}$. -/
theorem sinh_half_ballHyperbolicDist {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    Real.sinh (ballHyperbolicDist z w / 2) =
      dist z w / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) := by
  rw [ballHyperbolicDist_def, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

/-- The ball hyperbolic distance from a point to itself vanishes. -/
@[simp] theorem ballHyperbolicDist_self {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    ballHyperbolicDist z z = 0 := by simp [ballHyperbolicDist_def]
/-- Symmetry of `ballHyperbolicDist`. -/
theorem ballHyperbolicDist_comm {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    ballHyperbolicDist z w = ballHyperbolicDist w z := by
  simp only [ballHyperbolicDist_def, dist_comm, mul_comm (1 - ‖z‖ ^ 2) (1 - ‖w‖ ^ 2)]
/-- Nonnegativity of `ballHyperbolicDist`. -/
theorem ballHyperbolicDist_nonneg {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    0 ≤ ballHyperbolicDist z w :=
  mul_nonneg zero_le_two (Real.arsinh_nonneg_iff.mpr (by positivity))

/-- Triangle inequality for `ballHyperbolicDist` on `ball 0 1`. -/
theorem ballHyperbolicDist_triangle {n : ℕ} {z w u : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1) (hu : u ∈ ball 0 1) :
    ballHyperbolicDist z u ≤ ballHyperbolicDist z w + ballHyperbolicDist w u := by
  rw [ballHyperbolicDist_eq_two_mul_poincareBall_dist hz hu,
    ballHyperbolicDist_eq_two_mul_poincareBall_dist hz hw,
    ballHyperbolicDist_eq_two_mul_poincareBall_dist hw hu]
  linarith [dist_triangle (Metric.PoincareBall.ofBall ⟨z, hz⟩)
    (Metric.PoincareBall.ofBall ⟨w, hw⟩) (Metric.PoincareBall.ofBall ⟨u, hu⟩)]

/-- Closed-form hyperbolic distance from the origin on `ball 0 1`:
$\rho_{\mathbb{B}^n}(z, 0) = \log\frac{1}{1 - \|z\|^2} + 2\log(1 + \|z\|)$. -/
theorem ballHyperbolicDist_zero_right {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball 0 1) :
    ballHyperbolicDist z 0 = Real.log (1 / (1 - ‖z‖ ^ 2)) + 2 * Real.log (1 + ‖z‖) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hrad : 1 + (‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2)) ^ 2 = (1 / Real.sqrt (1 - ‖z‖ ^ 2)) ^ 2 := by
    rw [div_pow, one_div, inv_pow, Real.sq_sqrt h1z.le]; field_simp [h1z.ne']; ring
  have har : Real.arsinh (‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2)) =
      Real.log ((1 + ‖z‖) / Real.sqrt (1 - ‖z‖ ^ 2)) := by
    rw [Real.arsinh, hrad, Real.sqrt_sq (by positivity), ← add_div, add_comm ‖z‖ 1]
  rw [ballHyperbolicDist_def, dist_zero_right, norm_zero, zero_pow two_ne_zero, sub_zero, mul_one,
    har, show 2 * Real.log ((1 + ‖z‖) / Real.sqrt (1 - ‖z‖ ^ 2)) =
      Real.log (((1 + ‖z‖) / Real.sqrt (1 - ‖z‖ ^ 2)) ^ 2) by rw [Real.log_pow]; ring,
    div_pow, Real.sq_sqrt h1z.le,
    show (1 + ‖z‖) ^ 2 / (1 - ‖z‖ ^ 2) = (1 / (1 - ‖z‖ ^ 2)) * (1 + ‖z‖) ^ 2 by ring,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring

/-- Korányi region $K(\tau, M) = \{z \in \mathbb{B}^n : \|1 - \langle z, \tau\rangle\| <
M (1 - \|z\|)\}$ at $\tau$ with aperture $M$. -/
def koranyiRegion {n : ℕ} (τ : EuclideanSpace ℂ (Fin n)) (M : ℝ) :
    Set (EuclideanSpace ℂ (Fin n)) := {z ∈ ball 0 1 | ‖1 - ⟪τ, z⟫_ℂ‖ < M * (1 - ‖z‖)}
/-- Set-builder formula for `koranyiRegion`. -/
lemma koranyiRegion_def {n : ℕ} (τ : EuclideanSpace ℂ (Fin n)) (M : ℝ) :
    koranyiRegion τ M = {z ∈ ball 0 1 | ‖1 - ⟪τ, z⟫_ℂ‖ < M * (1 - ‖z‖)} := rfl
/-- Membership characterization for `koranyiRegion`. -/
@[simp, grind =] lemma mem_koranyiRegion_iff {n : ℕ} {τ z : EuclideanSpace ℂ (Fin n)} {M : ℝ} :
    z ∈ koranyiRegion τ M ↔ z ∈ ball 0 1 ∧ ‖1 - ⟪τ, z⟫_ℂ‖ < M * (1 - ‖z‖) := Iff.rfl
/-- Every Korányi region lies inside the open unit ball. -/
theorem koranyiRegion_subset_ball {n : ℕ} (τ : EuclideanSpace ℂ (Fin n)) (M : ℝ) :
    koranyiRegion τ M ⊆ ball 0 1 := fun _ hz ↦ hz.1

/-- For $\tau \in \partial \mathbb{B}^n$ and any $z$,
$1 - \|z\| \le \|1 - \langle z, \tau\rangle\|$. -/
theorem one_sub_norm_le_norm_one_sub_inner {n : ℕ} {τ : EuclideanSpace ℂ (Fin n)}
    (hτ : τ ∈ sphere 0 1) (z : EuclideanSpace ℂ (Fin n)) : 1 - ‖z‖ ≤ ‖1 - ⟪τ, z⟫_ℂ‖ := by
  have hcs : ‖⟪τ, z⟫_ℂ‖ ≤ ‖z‖ := by
    simpa [mem_sphere_zero_iff_norm.mp hτ] using norm_inner_le_norm τ z
  have htri := norm_add_le (1 - ⟪τ, z⟫_ℂ) ⟪τ, z⟫_ℂ
  rw [sub_add_cancel, norm_one] at htri; linarith

/-- On `ball 0 1`, $\|1 - \langle z, \tau\rangle\| > 0$ for $\tau \in \partial \mathbb{B}^n$. -/
theorem norm_one_sub_inner_pos {n : ℕ} {τ z : EuclideanSpace ℂ (Fin n)}
    (hτ : τ ∈ sphere 0 1) (hz : z ∈ ball 0 1) : 0 < ‖1 - ⟪τ, z⟫_ℂ‖ := by
  linarith [mem_ball_zero_iff.mp hz, one_sub_norm_le_norm_one_sub_inner hτ z]

/-- Radial points $r \cdot \tau$ with $0 \le r < 1$ lie in $K(\tau, M)$ for $M > 1$. -/
theorem real_smul_mem_koranyiRegion {n : ℕ} {τ : EuclideanSpace ℂ (Fin n)}
    (hτ : τ ∈ sphere 0 1) {M r : ℝ} (hM : 1 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r • τ ∈ koranyiRegion τ M := by
  have hτ_norm : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  have hinner : ⟪τ, r • τ⟫_ℂ = (r : ℂ) := by
    rw [← algebraMap_smul ℂ r τ, inner_smul_right, inner_self_eq_norm_sq_to_K, hτ_norm]; simp
  rw [mem_koranyiRegion_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0, hτ_norm,
    mul_one, hinner, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  exact ⟨hr1, by nlinarith⟩

/-- Every Korányi region $K(\tau, M)$ with $\tau \in \partial \mathbb{B}^n$ and $M > 1$ is
nonempty. -/
theorem koranyiRegion_nonempty {n : ℕ} {τ : EuclideanSpace ℂ (Fin n)}
    (hτ : τ ∈ sphere 0 1) {M : ℝ} (hM : 1 < M) : (koranyiRegion τ M).Nonempty :=
  ⟨0 • τ, real_smul_mem_koranyiRegion hτ hM le_rfl zero_lt_one⟩

/-- The Korányi approach filter $\mathcal{N}_{K(\tau, M)}(\tau)$ is nontrivial whenever
$\tau \in \partial \mathbb{B}^n$ and $M > 1$. -/
theorem neBot_nhdsWithin_koranyiRegion {n : ℕ} {τ : EuclideanSpace ℂ (Fin n)}
    (hτ : τ ∈ sphere 0 1) {M : ℝ} (hM : 1 < M) : (𝓝[koranyiRegion τ M] τ).NeBot := by
  have hcont : Tendsto (fun r : ℝ ↦ r • τ) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) • τ)) :=
    ((continuous_id.smul continuous_const).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  rw [one_smul] at hcont; refine (tendsto_nhdsWithin_iff.mpr ⟨hcont, ?_⟩).neBot
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  exact real_smul_mem_koranyiRegion hτ hM hr.1 hr.2

end BallMetricAndKoranyi

/-! ### Boundary asymptotic of the unit-ball hyperbolic metric -/

section BallAsymptotic

private lemma norm_inner_sq_le_norm_sq {n : ℕ} {τ : EuclideanSpace ℂ (Fin n)}
    (hτ : τ ∈ sphere 0 1) (z : EuclideanSpace ℂ (Fin n)) : ‖⟪τ, z⟫_ℂ‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have hτ_norm : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  let c : ℂ := ⟪τ, z⟫_ℂ; let v := z - c • τ
  have horth : ⟪c • τ, v⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hτ_norm]
    simp [c]
  have hpyth : ‖z‖ ^ 2 = ‖c • τ‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [show z = c • τ + v by simp [v]]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • τ) v horth
  rw [norm_smul, hτ_norm, mul_one] at hpyth; linarith [sq_nonneg ‖v‖]

/-- Uniform comparison between $\rho_{\mathbb{B}^n}(z, w)$ and $\log\frac{1}{1 - \|z\|^2}$
on `ball 0 1`, with explicit constant $\rho_{\mathbb{B}^n}(0, w) + \log 4$. -/
theorem ballHyperbolicDist_sub_log_one_sub_norm_sq_le {n : ℕ}
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1) :
    |ballHyperbolicDist z w - Real.log (1 / (1 - ‖z‖ ^ 2))| ≤
      ballHyperbolicDist 0 w + Real.log 4 := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have htri1 := ballHyperbolicDist_triangle hz (mem_ball_self zero_lt_one) hw
  have htri2 := ballHyperbolicDist_triangle hz hw (mem_ball_self zero_lt_one)
  rw [ballHyperbolicDist_comm w 0] at htri2
  have hlog4 : 0 ≤ 2 * Real.log (1 + ‖z‖) ∧ 2 * Real.log (1 + ‖z‖) ≤ Real.log 4 := by
    refine ⟨mul_nonneg zero_le_two (Real.log_nonneg (by linarith [norm_nonneg z])), ?_⟩
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) zero_le_two
  have hdiff_w : |ballHyperbolicDist z w - ballHyperbolicDist z 0| ≤ ballHyperbolicDist 0 w :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hdiff_0 : |ballHyperbolicDist z 0 - Real.log (1 / (1 - ‖z‖ ^ 2))| ≤ Real.log 4 := by
    rw [ballHyperbolicDist_zero_right hz, add_sub_cancel_left, abs_of_nonneg hlog4.1]
    exact hlog4.2
  exact (abs_sub_le _ _ _).trans (add_le_add hdiff_w hdiff_0)

/-- Inside $K(\tau, M)$ ($M > 1$), $M^{-1} \|1 - \langle z, \tau\rangle\| \le 1 - \|z\|^2 \le
2 \|1 - \langle z, \tau\rangle\|$. -/
theorem one_sub_norm_sq_comparable_of_mem_koranyiRegion {n : ℕ}
    {τ z : EuclideanSpace ℂ (Fin n)} (hτ : τ ∈ sphere 0 1) {M : ℝ} (hM : 1 < M)
    (hz : z ∈ koranyiRegion τ M) :
    M⁻¹ * ‖1 - ⟪τ, z⟫_ℂ‖ ≤ 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 ≤ 2 * ‖1 - ⟪τ, z⟫_ℂ‖ := by
  rw [mem_koranyiRegion_iff, mem_ball_zero_iff] at hz; obtain ⟨hz_lt, hkor⟩ := hz
  have hM_pos : 0 < M := lt_trans zero_lt_one hM
  have hlo : M⁻¹ * ‖1 - ⟪τ, z⟫_ℂ‖ ≤ 1 - ‖z‖ ^ 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ hM_pos, mul_comm (1 - ‖z‖ ^ 2) M]
    exact (hkor.trans_le (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg z]) hM_pos.le)).le
  have hinner_le : ‖⟪τ, z⟫_ℂ‖ ≤ 1 := by
    have hcs : ‖⟪τ, z⟫_ℂ‖ ≤ ‖τ‖ * ‖z‖ := norm_inner_le_norm τ z
    rw [mem_sphere_zero_iff_norm.mp hτ, one_mul] at hcs; linarith
  have h1_sub : 1 - ‖⟪τ, z⟫_ℂ‖ ≤ ‖1 - ⟪τ, z⟫_ℂ‖ := by
    have := norm_add_le (1 - ⟪τ, z⟫_ℂ) ⟪τ, z⟫_ℂ; rw [sub_add_cancel, norm_one] at this; linarith
  refine ⟨hlo, ?_⟩
  calc 1 - ‖z‖ ^ 2 ≤ 1 - ‖⟪τ, z⟫_ℂ‖ ^ 2 := by linarith [norm_inner_sq_le_norm_sq hτ z]
    _ = (1 - ‖⟪τ, z⟫_ℂ‖) * (1 + ‖⟪τ, z⟫_ℂ‖) := by ring
    _ ≤ ‖1 - ⟪τ, z⟫_ℂ‖ * 2 :=
        mul_le_mul h1_sub (by linarith) (add_nonneg zero_le_one (norm_nonneg _)) (norm_nonneg _)
    _ = 2 * ‖1 - ⟪τ, z⟫_ℂ‖ := by ring

/-- **Unit-ball hyperbolic boundary asymptotic**: for $\tau \in \partial\mathbb{B}^n$,
$w \in \mathbb{B}^n$, and $M > 1$, there exists $C > 0$ such that
$|\rho_{\mathbb{B}^n}(z, w) - \log(1 / \|1 - \langle z, \tau\rangle\|)| \le C$
for all $z \in K(\tau, M)$. -/
theorem ballHyperbolicDist_sub_log_one_sub_inner_bounded {n : ℕ}
    {τ w : EuclideanSpace ℂ (Fin n)} (hτ : τ ∈ sphere 0 1) (hw : w ∈ ball 0 1)
    {M : ℝ} (hM : 1 < M) :
    ∃ C > 0, ∀ z ∈ koranyiRegion τ M,
      |ballHyperbolicDist z w - Real.log (1 / ‖1 - ⟪τ, z⟫_ℂ‖)| ≤ C := by
  let C := ballHyperbolicDist 0 w + Real.log 4 + Real.log (max 2 M)
  have hM_pos := lt_trans zero_lt_one hM
  have hC_pos : 0 < C := by
    have := ballHyperbolicDist_nonneg 0 w
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    have := Real.log_pos (lt_max_of_lt_left one_lt_two : 1 < max 2 M); dsimp [C]; linarith
  refine ⟨C, hC_pos, fun z hz ↦ ?_⟩
  have hz_ball := koranyiRegion_subset_ball τ M hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by
    have := mem_ball_zero_iff.mp hz_ball; nlinarith [norm_nonneg z]
  have hd_pos := norm_one_sub_inner_pos hτ hz_ball
  obtain ⟨hlo, hhi⟩ := one_sub_norm_sq_comparable_of_mem_koranyiRegion hτ hM hz
  have hratio_ge : (max 2 M)⁻¹ ≤ ‖1 - ⟪τ, z⟫_ℂ‖ / (1 - ‖z‖ ^ 2) :=
    (inv_anti₀ zero_lt_two (le_max_left 2 M)).trans
      (by rw [inv_eq_one_div, div_le_div_iff₀ zero_lt_two h1z_pos]; linarith)
  have hratio_le : ‖1 - ⟪τ, z⟫_ℂ‖ / (1 - ‖z‖ ^ 2) ≤ max 2 M := by
    refine le_trans ?_ (le_max_right 2 M); rw [div_le_iff₀ h1z_pos]
    have h1 := mul_le_mul_of_nonneg_left hlo hM_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at h1
  have hlog_comp : |Real.log (1 / (1 - ‖z‖ ^ 2)) - Real.log (1 / ‖1 - ⟪τ, z⟫_ℂ‖)| ≤
      Real.log (max 2 M) := by
    rw [show Real.log (1 / (1 - ‖z‖ ^ 2)) - Real.log (1 / ‖1 - ⟪τ, z⟫_ℂ‖) =
      Real.log (‖1 - ⟪τ, z⟫_ℂ‖ / (1 - ‖z‖ ^ 2)) by
        rw [one_div, one_div, Real.log_inv, Real.log_inv,
          Real.log_div hd_pos.ne' h1z_pos.ne']; ring, abs_le]
    exact ⟨by rw [← Real.log_inv]; exact Real.log_le_log (by positivity) hratio_ge,
      Real.log_le_log (div_pos hd_pos h1z_pos) hratio_le⟩
  exact (abs_sub_le _ _ _).trans
    (add_le_add (ballHyperbolicDist_sub_log_one_sub_norm_sq_le hz_ball hw) hlog_comp)

/-- Filter-neighborhood form of `ballHyperbolicDist_sub_log_one_sub_inner_bounded`. -/
theorem ballHyperbolicDist_sub_log_one_sub_inner_eventually {n : ℕ}
    {τ w : EuclideanSpace ℂ (Fin n)} (hτ : τ ∈ sphere 0 1) (hw : w ∈ ball 0 1)
    {M : ℝ} (hM : 1 < M) :
    ∃ C > 0, ∀ᶠ z in 𝓝[koranyiRegion τ M] τ,
      |ballHyperbolicDist z w - Real.log (1 / ‖1 - ⟪τ, z⟫_ℂ‖)| ≤ C :=
  let ⟨C, hC, hbound⟩ := ballHyperbolicDist_sub_log_one_sub_inner_bounded hτ hw hM
  ⟨C, hC, eventually_nhdsWithin_of_forall hbound⟩

/-- Big-$O$ form of the unit-ball hyperbolic boundary asymptotic inside $K(\tau, M)$. -/
theorem ballHyperbolicDist_sub_log_one_sub_inner_isBigO {n : ℕ}
    {τ w : EuclideanSpace ℂ (Fin n)} (hτ : τ ∈ sphere 0 1) (hw : w ∈ ball 0 1)
    {M : ℝ} (hM : 1 < M) :
    (fun z ↦ ballHyperbolicDist z w - Real.log (1 / ‖1 - ⟪τ, z⟫_ℂ‖))
      =O[𝓝[koranyiRegion τ M] τ] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C, _, hbound⟩ := ballHyperbolicDist_sub_log_one_sub_inner_eventually hτ hw hM
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hbound] with z hz; simpa only [Real.norm_eq_abs, abs_one, mul_one] using hz

end BallAsymptotic

/-! ### Valiron linearizer extremal-rate criterion -/

section ValironTheorem

/-- Extend a tail bound on $|\rho_{\mathbb{B}^n}(z_k, w) - k \log(1/\alpha)|$ for $k \ge N_0$
to a uniform bound for all $k \in \mathbb{N}$ by absorbing the finite prefix. -/
theorem ballHyperbolicDist_prefix_bound {n : ℕ}
    (z_seq : ℕ → EuclideanSpace ℂ (Fin n)) (w : EuclideanSpace ℂ (Fin n)) (α : ℝ)
    (N₀ : ℕ) (C₀ : ℝ)
    (htail : ∀ k : ℕ, N₀ ≤ k →
      |ballHyperbolicDist (z_seq k) w - k * Real.log (1 / α)| ≤ C₀) :
    ∃ C : ℝ, ∀ k : ℕ, |ballHyperbolicDist (z_seq k) w - k * Real.log (1 / α)| ≤ C := by
  let P := ∑ k ∈ Finset.range N₀, |ballHyperbolicDist (z_seq k) w - k * Real.log (1 / α)|
  refine ⟨max C₀ P, fun k ↦ ?_⟩
  by_cases hk : N₀ ≤ k
  · exact (htail k hk).trans (le_max_left C₀ P)
  · exact (Finset.single_le_sum (f := fun j ↦ |ballHyperbolicDist (z_seq j) w - j *
      Real.log (1 / α)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hk))).trans (le_max_right C₀ P)

/-- If every forward orbit of $g$ in $\mathbb{B}^n$ converges to a boundary point
$\tau \in \partial\mathbb{B}^n$, then $g$ has no fixed points in $\mathbb{B}^n$. -/
theorem ball_nofix_of_tendsto_sphere {n : ℕ}
    {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {τ : EuclideanSpace ℂ (Fin n)} (hτ : τ ∈ sphere 0 1)
    (htend : ∀ z₀ ∈ ball 0 1, Tendsto (fun k ↦ g^[k] z₀) atTop (𝓝 τ)) :
    ∀ z ∈ ball 0 1, g z ≠ z := fun z hz hfix ↦ by
  have hconst : Tendsto (fun k : ℕ ↦ g^[k] z) atTop (𝓝 z) :=
    tendsto_const_nhds.congr fun k ↦ (Function.IsFixedPt.iterate hfix k).symm
  have hzt : z = τ := tendsto_nhds_unique hconst (htend z hz)
  have hlt := mem_ball_zero_iff.mp hz; rw [hzt, mem_sphere_zero_iff_norm.mp hτ] at hlt
  exact lt_irrefl 1 hlt

/-- **Extremal hyperbolic rate on $\mathbb{B}^n$ via Valiron linearization**:
if $g : \mathbb{B}^n \to \mathbb{B}^n$ has forward orbits converging non-tangentially to
$\tau \in \partial\mathbb{B}^n$ and admits a Valiron linearizer $h : \mathbb{B}^n \to \mathbb{H}$
with $h \circ g = \alpha^{-1} h$ ($\alpha \in (0, 1)$) and
$|h(z)| \asymp \|1 - \langle z, \tau\rangle\|^{-1}$ in every Korányi region, then
$\rho_{\mathbb{B}^n}(g^{\circ k}(z_0), w) = k \log(1/\alpha) + O(1)$ for all
$z_0, w \in \mathbb{B}^n$. -/
theorem valiron_extremal_hyperbolic_rate {n : ℕ}
    {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hg_maps : MapsTo g (ball 0 1) (ball 0 1))
    {τ : EuclideanSpace ℂ (Fin n)} (hτ : τ ∈ sphere 0 1)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (ha : ∀ z₀ ∈ ball 0 1, Tendsto (fun k ↦ g^[k] z₀) atTop (𝓝 τ) ∧
      ∃ M > 1, ∀ᶠ k in atTop, g^[k] z₀ ∈ koranyiRegion τ M)
    (hb : ∃ h : EuclideanSpace ℂ (Fin n) → ℂ,
      MapsTo h (ball 0 1) {w : ℂ | 0 < w.im} ∧
      (∀ z ∈ ball 0 1, h (g z) = (α⁻¹ : ℂ) * h z) ∧
      (∀ M > 1, ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ z in 𝓝[koranyiRegion τ M] τ,
        c₁ / ‖1 - ⟪τ, z⟫_ℂ‖ ≤ ‖h z‖ ∧ ‖h z‖ ≤ c₂ / ‖1 - ⟪τ, z⟫_ℂ‖)) :
    ∀ z₀ ∈ ball 0 1, ∀ w ∈ ball 0 1,
      ∃ C : ℝ, ∀ k : ℕ, |ballHyperbolicDist (g^[k] z₀) w - k * Real.log (1 / α)| ≤ C := by
  obtain ⟨h, hh_maps, hh_eq, hh_asymp⟩ := hb; intro z₀ hz₀ w hw; have hα_pos := hα.1
  have horb_mem : ∀ k : ℕ, g^[k] z₀ ∈ ball 0 1 := fun k ↦ by
    induction k with
    | zero => exact hz₀
    | succ k ih => simpa only [Function.iterate_succ_apply'] using hg_maps ih
  have hh_z₀_pos : 0 < ‖h z₀‖ :=
    norm_pos_iff.mpr fun h0 ↦ by have := hh_maps hz₀; simp [h0] at this
  have hlog_h : ∀ k : ℕ, Real.log ‖h (g^[k] z₀)‖ = k * Real.log (1 / α) + Real.log ‖h z₀‖ := by
    intro k; have hh_iter : h (g^[k] z₀) = ((α⁻¹ : ℝ) : ℂ) ^ k * h z₀ := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', hh_eq _ (horb_mem k), ih,
          Complex.ofReal_inv, pow_succ', mul_assoc]
    rw [hh_iter, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le),
      Real.log_mul (pow_pos (inv_pos.mpr hα_pos) k).ne' hh_z₀_pos.ne', Real.log_pow, one_div]
  obtain ⟨htend, M, hM, hkor_ev⟩ := ha z₀ hz₀; obtain ⟨c₁, hc₁, c₂, hc₂, hh_ev⟩ := hh_asymp M hM
  obtain ⟨C_ball, _, hball_bound⟩ := ballHyperbolicDist_sub_log_one_sub_inner_bounded hτ hw hM
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hkor_ev.and ((tendsto_nhdsWithin_iff.mpr ⟨htend, hkor_ev⟩).eventually hh_ev))
  let C_h := max |Real.log c₁| |Real.log c₂|
  refine ballHyperbolicDist_prefix_bound (fun k ↦ g^[k] z₀) w α N₀
    (C_ball + C_h + |Real.log ‖h z₀‖|) fun k hk ↦ ?_
  obtain ⟨hk_kor, hk_lo, hk_hi⟩ := hN₀ k hk; have hd_pos := norm_one_sub_inner_pos hτ (horb_mem k)
  have hh_k_pos : 0 < ‖h (g^[k] z₀)‖ := lt_of_lt_of_le (div_pos hc₁ hd_pos) hk_lo
  have hlog_comp : |Real.log ‖h (g^[k] z₀)‖ - Real.log (1 / ‖1 - ⟪τ, g^[k] z₀⟫_ℂ‖)| ≤ C_h := by
    have hlo : Real.log c₁ ≤ Real.log ‖h (g^[k] z₀)‖ - Real.log (1 / ‖1 - ⟪τ, g^[k] z₀⟫_ℂ‖) := by
      have h1 := Real.log_le_log (div_pos hc₁ hd_pos) hk_lo
      rw [Real.log_div hc₁.ne' hd_pos.ne'] at h1; rw [one_div, Real.log_inv]; linarith
    have hhi : Real.log ‖h (g^[k] z₀)‖ - Real.log (1 / ‖1 - ⟪τ, g^[k] z₀⟫_ℂ‖) ≤ Real.log c₂ := by
      have h1 := Real.log_le_log hh_k_pos hk_hi
      rw [Real.log_div hc₂.ne' hd_pos.ne'] at h1; rw [one_div, Real.log_inv]; linarith
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le (Real.log c₁), le_max_left |Real.log c₁| |Real.log c₂|],
        by linarith [le_abs_self (Real.log c₂), le_max_right |Real.log c₁| |Real.log c₂|]⟩
  have htri1 := abs_sub_le (ballHyperbolicDist (g^[k] z₀) w)
    (Real.log (1 / ‖1 - ⟪τ, g^[k] z₀⟫_ℂ‖)) (k * Real.log (1 / α))
  have htri2 := abs_sub_le (Real.log (1 / ‖1 - ⟪τ, g^[k] z₀⟫_ℂ‖))
    (Real.log ‖h (g^[k] z₀)‖) (k * Real.log (1 / α))
  rw [abs_sub_comm (Real.log (1 / ‖1 - ⟪τ, g^[k] z₀⟫_ℂ‖)) (Real.log ‖h (g^[k] z₀)‖)] at htri2
  have h3 : |Real.log ‖h (g^[k] z₀)‖ - k * Real.log (1 / α)| = |Real.log ‖h z₀‖| := by
    rw [hlog_h k]; ring_nf
  linarith [hball_bound (g^[k] z₀) hk_kor]

end ValironTheorem

/-! ### Non-degenerate $n = 2$ biholomorphic automorphism and Valiron witness -/

section WitnessFinTwo

/-- Denominator $(1 - r) u + (1 + r)$ of `ballAutomorphFinTwo`. -/
noncomputable def ballAutomorphFinTwoDenom (r : ℝ) (u : ℂ) : ℂ :=
  ((1 - r : ℝ) : ℂ) * u + ((1 + r : ℝ) : ℂ)
/-- Definitional formula for `ballAutomorphFinTwoDenom`. -/
lemma ballAutomorphFinTwoDenom_def (r : ℝ) (u : ℂ) :
    ballAutomorphFinTwoDenom r u = ((1 - r : ℝ) : ℂ) * u + ((1 + r : ℝ) : ℂ) := rfl

/-- One-parameter biholomorphic automorphism $g_r$ of $\mathbb{B}^2$ fixing $\tau = (1, 0)$ with
boundary dilation parameter $r$. -/
noncomputable def ballAutomorphFinTwo (r : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  !₂[(((1 + r : ℝ) : ℂ) * z 0 + ((1 - r : ℝ) : ℂ)) / ballAutomorphFinTwoDenom r (z 0),
    ((2 * Real.sqrt r : ℝ) : ℂ) * z 1 / ballAutomorphFinTwoDenom r (z 0)]
/-- Definitional formula for `ballAutomorphFinTwo`. -/
lemma ballAutomorphFinTwo_def (r : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    ballAutomorphFinTwo r z =
      !₂[(((1 + r : ℝ) : ℂ) * z 0 + ((1 - r : ℝ) : ℂ)) / ballAutomorphFinTwoDenom r (z 0),
        ((2 * Real.sqrt r : ℝ) : ℂ) * z 1 / ballAutomorphFinTwoDenom r (z 0)] := rfl
/-- First coordinate of `ballAutomorphFinTwo`. -/
lemma ballAutomorphFinTwo_apply0 (r : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    ballAutomorphFinTwo r z 0 =
      (((1 + r : ℝ) : ℂ) * z 0 + ((1 - r : ℝ) : ℂ)) / ballAutomorphFinTwoDenom r (z 0) := rfl
/-- Second coordinate of `ballAutomorphFinTwo`. -/
lemma ballAutomorphFinTwo_apply1 (r : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    ballAutomorphFinTwo r z 1 =
      ((2 * Real.sqrt r : ℝ) : ℂ) * z 1 / ballAutomorphFinTwoDenom r (z 0) := rfl

/-- Lower, upper, and nonvanishing bounds for `ballAutomorphFinTwoDenom` on the unit disk. -/
theorem ballAutomorphFinTwo_denom_bounds {r : ℝ} {u : ℂ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : ‖u‖ < 1) :
    1 - ‖u‖ ≤ ‖ballAutomorphFinTwoDenom r u‖ ∧ 2 * r ≤ ‖ballAutomorphFinTwoDenom r u‖ ∧
      ‖ballAutomorphFinTwoDenom r u‖ ≤ (1 - r) * ‖u‖ + (1 + r) ∧
      ballAutomorphFinTwoDenom r u ≠ 0 := by
  have h1mr : 0 ≤ 1 - r := by linarith
  have h1pr : 0 ≤ 1 + r := by linarith
  have hlo : (1 + r) - (1 - r) * ‖u‖ ≤ ‖ballAutomorphFinTwoDenom r u‖ := by
    have htri := norm_sub_le (ballAutomorphFinTwoDenom r u) (((1 - r : ℝ) : ℂ) * u)
    rw [show ballAutomorphFinTwoDenom r u - ((1 - r : ℝ) : ℂ) * u = ((1 + r : ℝ) : ℂ) by
        rw [ballAutomorphFinTwoDenom_def]; ring,
      Complex.norm_real, Real.norm_of_nonneg h1pr, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h1mr] at htri; linarith
  have hhi : ‖ballAutomorphFinTwoDenom r u‖ ≤ (1 - r) * ‖u‖ + (1 + r) :=
    (norm_add_le _ _).trans_eq (by rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h1mr, Complex.norm_real, Real.norm_of_nonneg h1pr])
  exact ⟨by nlinarith [norm_nonneg u], by nlinarith, hhi,
    norm_pos_iff.mp (by nlinarith [norm_nonneg u])⟩

/-- Nonvanishing of `ballAutomorphFinTwoDenom r (z 0)` on $\mathbb{B}^2$ for $r \in [0, 1]$. -/
theorem ballAutomorphFinTwo_denom_ne_zero {r : ℝ} {z : EuclideanSpace ℂ (Fin 2)}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz : z ∈ ball 0 1) : ballAutomorphFinTwoDenom r (z 0) ≠ 0 :=
  (ballAutomorphFinTwo_denom_bounds hr0 hr1
    ((PiLp.norm_apply_le z 0).trans_lt (mem_ball_zero_iff.mp hz))).2.2.2

/-- Exact norm-deficit identity for `ballAutomorphFinTwo`. -/
theorem ballAutomorphFinTwo_one_sub_norm_sq {r : ℝ} {z : EuclideanSpace ℂ (Fin 2)}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz : z ∈ ball 0 1) :
    1 - ‖ballAutomorphFinTwo r z‖ ^ 2 =
      4 * r * (1 - ‖z‖ ^ 2) / ‖ballAutomorphFinTwoDenom r (z 0)‖ ^ 2 := by
  set D := ballAutomorphFinTwoDenom r (z 0)
  have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr (ballAutomorphFinTwo_denom_ne_zero hr0 hr1 hz)
  have hsq_z : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hsq_g : ‖ballAutomorphFinTwo r z‖ ^ 2 =
      ‖(((1 + r : ℝ) : ℂ) * z 0 + ((1 - r : ℝ) : ℂ))‖ ^ 2 / ‖D‖ ^ 2 +
      ‖((2 * Real.sqrt r : ℝ) : ℂ) * z 1‖ ^ 2 / ‖D‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ballAutomorphFinTwo_apply0,
      ballAutomorphFinTwo_apply1, norm_div, div_pow, norm_div, div_pow]
  have hdiff : ‖D‖ ^ 2 - ‖((1 + r : ℝ) : ℂ) * z 0 + ((1 - r : ℝ) : ℂ)‖ ^ 2 =
      4 * r * (1 - ‖z 0‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [D, ballAutomorphFinTwoDenom_def, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hnorm1 : ‖((2 * Real.sqrt r : ℝ) : ℂ) * z 1‖ ^ 2 = 4 * r * ‖z 1‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt hr0]; ring
  rw [hsq_g, hsq_z]; field_simp [hD_pos.ne']; linarith

/-- For $r \in (0, 1]$, `ballAutomorphFinTwo r` maps the open unit ball into itself. -/
theorem ballAutomorphFinTwo_mapsTo {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    MapsTo (ballAutomorphFinTwo r) (ball 0 1) (ball 0 1) := fun z hz ↦ by
  have hD_pos := norm_pos_iff.mpr (ballAutomorphFinTwo_denom_ne_zero hr0.le hr1 hz)
  have hz_lt := mem_ball_zero_iff.mp hz
  have hdef : 0 < 1 - ‖ballAutomorphFinTwo r z‖ ^ 2 := by
    rw [ballAutomorphFinTwo_one_sub_norm_sq hr0.le hr1 hz]
    exact div_pos (mul_pos (by linarith) (by nlinarith [norm_nonneg z])) (sq_pos_of_pos hD_pos)
  rw [mem_ball_zero_iff]; nlinarith [norm_nonneg (ballAutomorphFinTwo r z)]

/-- Identity for $1 - (g_r(z))_0$ on $\mathbb{B}^2$. -/
theorem ballAutomorphFinTwo_one_sub_apply0 {r : ℝ} {z : EuclideanSpace ℂ (Fin 2)}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz : z ∈ ball 0 1) :
    1 - (ballAutomorphFinTwo r z) 0 =
      ((2 * r : ℝ) : ℂ) * (1 - z 0) / ballAutomorphFinTwoDenom r (z 0) := by
  rw [ballAutomorphFinTwo_apply0, one_sub_div (ballAutomorphFinTwo_denom_ne_zero hr0 hr1 hz)]
  congr 1; rw [ballAutomorphFinTwoDenom_def]; push_cast; ring

/-- Identity for $1 + (g_r(z))_0$ on $\mathbb{B}^2$. -/
theorem ballAutomorphFinTwo_one_add_apply0 {r : ℝ} {z : EuclideanSpace ℂ (Fin 2)}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz : z ∈ ball 0 1) :
    1 + (ballAutomorphFinTwo r z) 0 = (2 : ℂ) * (1 + z 0) / ballAutomorphFinTwoDenom r (z 0) := by
  rw [ballAutomorphFinTwo_apply0, one_add_div (ballAutomorphFinTwo_denom_ne_zero hr0 hr1 hz)]
  congr 1; rw [ballAutomorphFinTwoDenom_def]; push_cast; ring

/-- Semigroup composition law $g_{r_1} \circ g_{r_2} = g_{r_1 r_2}$ on $\mathbb{B}^2$. -/
theorem ballAutomorphFinTwo_comp {r₁ r₂ : ℝ} {z : EuclideanSpace ℂ (Fin 2)}
    (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1) (hz : z ∈ ball 0 1) :
    ballAutomorphFinTwo r₁ (ballAutomorphFinTwo r₂ z) = ballAutomorphFinTwo (r₁ * r₂) z := by
  have hD2 := ballAutomorphFinTwo_denom_ne_zero hr₂0 hr₂1 hz
  have hD1 : ballAutomorphFinTwoDenom r₁ ((ballAutomorphFinTwo r₂ z) 0) =
      2 * ballAutomorphFinTwoDenom (r₁ * r₂) (z 0) / ballAutomorphFinTwoDenom r₂ (z 0) := by
    rw [ballAutomorphFinTwo_apply0, ballAutomorphFinTwoDenom_def, mul_div_assoc',
      div_add' _ _ _ hD2]
    congr 1; simp only [ballAutomorphFinTwoDenom_def]; push_cast; ring
  ext i; fin_cases i
  · change ballAutomorphFinTwo r₁ (ballAutomorphFinTwo r₂ z) 0 = _
    rw [ballAutomorphFinTwo_apply0, hD1, ballAutomorphFinTwo_apply0, mul_div_assoc',
      div_add' _ _ _ hD2, div_div_div_cancel_right₀ hD2,
      show ((1 + r₁ : ℝ) : ℂ) * (((1 + r₂ : ℝ) : ℂ) * z 0 + ((1 - r₂ : ℝ) : ℂ)) +
        ((1 - r₁ : ℝ) : ℂ) * ballAutomorphFinTwoDenom r₂ (z 0) =
        2 * (((1 + r₁ * r₂ : ℝ) : ℂ) * z 0 + ((1 - r₁ * r₂ : ℝ) : ℂ)) by
          rw [ballAutomorphFinTwoDenom_def]; push_cast; ring,
      mul_div_mul_left _ _ two_ne_zero]; rfl
  · change ballAutomorphFinTwo r₁ (ballAutomorphFinTwo r₂ z) 1 = _
    rw [ballAutomorphFinTwo_apply1, hD1, ballAutomorphFinTwo_apply1, mul_div_assoc',
      div_div_div_cancel_right₀ hD2,
      show ((2 * Real.sqrt r₁ : ℝ) : ℂ) * (((2 * Real.sqrt r₂ : ℝ) : ℂ) * z 1) =
        2 * (((2 * Real.sqrt (r₁ * r₂) : ℝ) : ℂ) * z 1) by
          rw [Real.sqrt_mul hr₁0]; push_cast; ring, mul_div_mul_left _ _ two_ne_zero]; rfl

/-- Closed-form iterates $g_\alpha^{\circ k}(z) = g_{\alpha^k}(z)$ on $\mathbb{B}^2$. -/
theorem ballAutomorphFinTwo_iterate {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ ball 0 1) (k : ℕ) :
    (ballAutomorphFinTwo α)^[k] z = ballAutomorphFinTwo (α ^ k) z := by
  induction k with
  | zero => ext i; fin_cases i <;>
      [simp [ballAutomorphFinTwo_def, ballAutomorphFinTwoDenom_def];
        (simp [ballAutomorphFinTwo_def, ballAutomorphFinTwoDenom_def]; ring)]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    exact ballAutomorphFinTwo_comp hα.1.le (pow_nonneg hα.1.le k) (pow_le_one₀ hα.1.le hα.2.le) hz

/-- Explicit inverse identity $-g_\alpha(-g_\alpha(z)) = z$ on $\mathbb{B}^2$. -/
theorem ballAutomorphFinTwo_inv {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ ball 0 1) :
    -ballAutomorphFinTwo α (-ballAutomorphFinTwo α z) = z := by
  obtain ⟨hα0, hα1⟩ := hα; have hD := ballAutomorphFinTwo_denom_ne_zero hα0.le hα1.le hz
  have h4α : ((4 * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hD' : ballAutomorphFinTwoDenom α ((-ballAutomorphFinTwo α z) 0) =
      ((4 * α : ℝ) : ℂ) / ballAutomorphFinTwoDenom α (z 0) := by
    rw [PiLp.neg_apply, ballAutomorphFinTwo_apply0, ballAutomorphFinTwoDenom_def, mul_neg,
      ← neg_mul, mul_div_assoc', div_add' _ _ _ hD]
    congr 1; rw [ballAutomorphFinTwoDenom_def]; push_cast; ring
  ext i; fin_cases i
  · change (-ballAutomorphFinTwo α (-ballAutomorphFinTwo α z)) 0 = z 0
    rw [PiLp.neg_apply, ballAutomorphFinTwo_apply0, hD', PiLp.neg_apply,
      ballAutomorphFinTwo_apply0, mul_neg, ← neg_mul, mul_div_assoc', div_add' _ _ _ hD,
      div_div_div_cancel_right₀ hD, ← neg_div,
      show -(-((1 + α : ℝ) : ℂ) * (((1 + α : ℝ) : ℂ) * z 0 + ((1 - α : ℝ) : ℂ)) +
        ((1 - α : ℝ) : ℂ) * ballAutomorphFinTwoDenom α (z 0)) = ((4 * α : ℝ) : ℂ) * z 0 by
          rw [ballAutomorphFinTwoDenom_def]; push_cast; ring, mul_div_cancel_left₀ _ h4α]
  · change (-ballAutomorphFinTwo α (-ballAutomorphFinTwo α z)) 1 = z 1
    rw [PiLp.neg_apply, ballAutomorphFinTwo_apply1, hD', PiLp.neg_apply,
      ballAutomorphFinTwo_apply1, mul_neg, neg_div, neg_neg, mul_div_assoc',
      div_div_div_cancel_right₀ hD,
      show ((2 * Real.sqrt α : ℝ) : ℂ) * (((2 * Real.sqrt α : ℝ) : ℂ) * z 1) =
        ((4 * α : ℝ) : ℂ) * z 1 by
          have : (2 * Real.sqrt α) * (2 * Real.sqrt α) = 4 * α := by
            nlinarith [Real.mul_self_sqrt hα0.le]
          rw [← mul_assoc, ← Complex.ofReal_mul, this], mul_div_cancel_left₀ _ h4α]

/-- Complex differentiability of `ballAutomorphFinTwo r` on $\mathbb{B}^2$. -/
theorem ballAutomorphFinTwo_differentiableOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    DifferentiableOn ℂ (ballAutomorphFinTwo r) (ball 0 1) := fun z hz ↦ by
  have hD := ballAutomorphFinTwo_denom_ne_zero hr0 hr1 hz
  have hc0 := (PiLp.hasFDerivAt_apply (𝕜 := ℂ) 2 z 0).differentiableAt
  have hc1 := (PiLp.hasFDerivAt_apply (𝕜 := ℂ) 2 z 1).differentiableAt
  have hinv : DifferentiableAt ℂ (fun x : EuclideanSpace ℂ (Fin 2) ↦
      (ballAutomorphFinTwoDenom r (x 0))⁻¹) z :=
    ((hc0.const_mul _).add (differentiableAt_const _)).inv hD
  refine ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm.differentiableAt.comp z
    (differentiableAt_pi.mpr fun i ↦ ?_)).differentiableWithinAt
  fin_cases i
  · exact (((hc0.const_mul _).add (differentiableAt_const _)).mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  · exact ((hc1.const_mul _).mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)

/-- Continuity of `ballAutomorphFinTwo r` on $\mathbb{B}^2$. -/
theorem ballAutomorphFinTwo_continuousOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ContinuousOn (ballAutomorphFinTwo r) (ball 0 1) :=
  (ballAutomorphFinTwo_differentiableOn hr0 hr1).continuousOn

/-- Every forward orbit of `ballAutomorphFinTwo α` ($\alpha \in (0, 1)$) converges to
$\tau = (1, 0)$ within a fixed Korányi region. -/
theorem ballAutomorphFinTwo_koranyi_orbit {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∀ z₀ ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
      Tendsto (fun k ↦ (ballAutomorphFinTwo α)^[k] z₀) atTop (𝓝 !₂[1, 0]) ∧
      ∃ M > 1, ∀ᶠ k in atTop, (ballAutomorphFinTwo α)^[k] z₀ ∈ koranyiRegion !₂[1, 0] M := by
  obtain ⟨hα0, hα1⟩ := hα; intro z₀ hz₀
  have hz0_lt : ‖z₀ 0‖ < 1 := (PiLp.norm_apply_le z₀ 0).trans_lt (mem_ball_zero_iff.mp hz₀)
  have hz0_ne : z₀ 0 + 1 ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one] at hz0_lt; exact lt_irrefl 1 hz0_lt
  have hcont_at : ContinuousAt (fun r : ℝ ↦ ballAutomorphFinTwo r z₀) 0 := by
    refine (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm.continuousAt.comp
      (continuousAt_pi.mpr fun i ↦ ?_)
    have hcR := Complex.continuous_ofReal
    have hcD : Continuous fun r : ℝ ↦ ballAutomorphFinTwoDenom r (z₀ 0) :=
      ((hcR.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (hcR.comp (continuous_const.add continuous_id))
    have hD0 : ballAutomorphFinTwoDenom 0 (z₀ 0) ≠ 0 := by
      simpa [ballAutomorphFinTwoDenom_def] using hz0_ne
    fin_cases i
    · exact (((hcR.comp (continuous_const.add continuous_id)).mul continuous_const).add
        (hcR.comp (continuous_const.sub continuous_id))).continuousAt.div hcD.continuousAt hD0
    · exact ((hcR.comp (continuous_const.mul Real.continuous_sqrt)).mul
        continuous_const).continuousAt.div hcD.continuousAt hD0
  have h0_eq : ballAutomorphFinTwo 0 z₀ = !₂[1, 0] := by
    ext i; fin_cases i <;>
      [simp [ballAutomorphFinTwo_apply0, ballAutomorphFinTwoDenom_def, div_self hz0_ne];
        simp [ballAutomorphFinTwo_apply1]]
  have htend : Tendsto (fun k ↦ (ballAutomorphFinTwo α)^[k] z₀) atTop (𝓝 !₂[1, 0]) :=
    ((h0_eq ▸ hcont_at.tendsto).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1)).congr fun k ↦
        (ballAutomorphFinTwo_iterate ⟨hα0, hα1⟩ hz₀ k).symm
  let M : ℝ := 2 * ‖1 - z₀ 0‖ / (1 - ‖z₀‖ ^ 2) + 2
  have hz_def_pos : 0 < 1 - ‖z₀‖ ^ 2 := by
    have := mem_ball_zero_iff.mp hz₀; nlinarith [norm_nonneg z₀]
  have hM : 1 < M := by
    dsimp [M]; linarith [show 0 ≤ 2 * ‖1 - z₀ 0‖ / (1 - ‖z₀‖ ^ 2) by positivity]
  refine ⟨htend, M, hM, Filter.Eventually.of_forall fun k ↦ ?_⟩
  rw [ballAutomorphFinTwo_iterate ⟨hα0, hα1⟩ hz₀ k]
  have hrk0 := pow_pos hα0 k; have hrk1 : α ^ k ≤ 1 := pow_le_one₀ hα0.le hα1.le
  set g_k := ballAutomorphFinTwo (α ^ k) z₀; set D := ballAutomorphFinTwoDenom (α ^ k) (z₀ 0)
  have hmem_k : g_k ∈ ball 0 1 := ballAutomorphFinTwo_mapsTo hrk0 hrk1 hz₀
  have hinner : ⟪(!₂[(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2)), g_k⟫_ℂ = g_k 0 := by
    rw [inner_eq_sum_mul_conj, Fin.sum_univ_two]; simp
  rw [mem_koranyiRegion_iff]; refine ⟨hmem_k, ?_⟩
  rw [hinner, ballAutomorphFinTwo_one_sub_apply0 hrk0.le hrk1 hz₀, norm_div, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbnds := ballAutomorphFinTwo_denom_bounds hrk0.le hrk1 hz0_lt
  have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr hbnds.2.2.2
  have hD_le2 : ‖D‖ ≤ 2 := by nlinarith
  have h1mg_pos : 0 < 1 - ‖g_k‖ := by linarith [mem_ball_zero_iff.mp hmem_k]
  have h1mg_ge : 2 * α ^ k * (1 - ‖z₀‖ ^ 2) / ‖D‖ ^ 2 ≤ 1 - ‖g_k‖ := by
    have hfac : 1 - ‖g_k‖ ^ 2 ≤ 2 * (1 - ‖g_k‖) := by
      have : 1 + ‖g_k‖ ≤ 2 := by linarith [mem_ball_zero_iff.mp hmem_k]
      rw [show 1 - ‖g_k‖ ^ 2 = (1 - ‖g_k‖) * (1 + ‖g_k‖) by ring]; nlinarith
    linarith [ballAutomorphFinTwo_one_sub_norm_sq hrk0.le hrk1 hz₀,
      show 4 * α ^ k * (1 - ‖z₀‖ ^ 2) / ‖D‖ ^ 2 =
        2 * (2 * α ^ k * (1 - ‖z₀‖ ^ 2) / ‖D‖ ^ 2) by ring]
  have hdiv_le : 2 * α ^ k * ‖1 - z₀ 0‖ / ‖D‖ ≤ 4 * α ^ k * ‖1 - z₀ 0‖ / ‖D‖ ^ 2 := by
    rw [div_le_div_iff₀ hD_pos (sq_pos_of_pos hD_pos)]
    nlinarith [show 0 ≤ 2 * α ^ k * ‖1 - z₀ 0‖ * ‖D‖ by positivity]
  have hM_mul : (2 * ‖1 - z₀ 0‖ / (1 - ‖z₀‖ ^ 2)) * (2 * α ^ k * (1 - ‖z₀‖ ^ 2) / ‖D‖ ^ 2) =
      4 * α ^ k * ‖1 - z₀ 0‖ / ‖D‖ ^ 2 := by field_simp [hz_def_pos.ne', hD_pos.ne']; ring
  exact (hdiv_le.trans (hM_mul.symm ▸ mul_le_mul_of_nonneg_left h1mg_ge (by positivity))).trans_lt
    (by dsimp [M]; nlinarith)

/-- `ballAutomorphFinTwo α` ($\alpha \in (0, 1)$) has no fixed points in $\mathbb{B}^2$. -/
theorem ballAutomorphFinTwo_nofix {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1, ballAutomorphFinTwo α z ≠ z := by
  have hτ : (!₂[(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2)) ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  exact ball_nofix_of_tendsto_sphere hτ fun z₀ hz₀ ↦
    (ballAutomorphFinTwo_koranyi_orbit hα z₀ hz₀).1

/-- Valiron linearizer $h(z) = i (1 + z_0) / (1 - z_0)$ on `ball 0 1` in
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def valironFinTwo (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  Complex.I * (1 + z 0) / (1 - z 0)
/-- Definitional formula for `valironFinTwo`. -/
lemma valironFinTwo_def (z : EuclideanSpace ℂ (Fin 2)) :
    valironFinTwo z = Complex.I * (1 + z 0) / (1 - z 0) := rfl

/-- `valironFinTwo` is holomorphic on $\mathbb{B}^2$, maps into the upper half-plane,
linearizes `ballAutomorphFinTwo α` with multiplier $\alpha^{-1}$, and satisfies the non-degenerate
Korányi asymptotic at $\tau = (1, 0)$. -/
theorem valironFinTwo_properties {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    DifferentiableOn ℂ valironFinTwo (ball 0 1) ∧
      MapsTo valironFinTwo (ball 0 1) {w : ℂ | 0 < w.im} ∧
      (∀ z ∈ ball 0 1, valironFinTwo (ballAutomorphFinTwo α z) = (α⁻¹ : ℂ) * valironFinTwo z) ∧
      (∀ M > 1, ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ z in 𝓝[koranyiRegion !₂[1, 0] M] !₂[1, 0],
        c₁ / ‖1 - ⟪(!₂[1, 0] : EuclideanSpace ℂ (Fin 2)), z⟫_ℂ‖ ≤ ‖valironFinTwo z‖ ∧
        ‖valironFinTwo z‖ ≤ c₂ / ‖1 - ⟪(!₂[1, 0] : EuclideanSpace ℂ (Fin 2)), z⟫_ℂ‖) := by
  obtain ⟨hα0, hα1⟩ := hα
  have h1mz_ne : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1, 1 - z 0 ≠ 0 := fun z hz h0 ↦ by
    have hz0 : ‖z 0‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt (mem_ball_zero_iff.mp hz)
    rw [← sub_eq_zero.mp h0, norm_one] at hz0; exact lt_irrefl 1 hz0
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_,
    fun M _ ↦ ⟨1, zero_lt_one, 2, zero_lt_two, ?_⟩⟩
  · have hc0 := (PiLp.hasFDerivAt_apply (𝕜 := ℂ) 2 z 0).differentiableAt
    rw [show valironFinTwo = fun x ↦ (Complex.I * (1 + x 0)) * (1 - x 0)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]
    exact ((((differentiableAt_const _).add hc0).const_mul Complex.I).mul
      (((differentiableAt_const _).sub hc0).inv (h1mz_ne z hz))).differentiableWithinAt
  · have hz0 : ‖z 0‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt (mem_ball_zero_iff.mp hz)
    rw [Set.mem_ofPred_eq, valironFinTwo_def, Complex.div_im, ← sub_div,
      show (Complex.I * (1 + z 0)).im * (1 - z 0).re -
        (Complex.I * (1 + z 0)).re * (1 - z 0).im = 1 - Complex.normSq (z 0) by
        rw [Complex.normSq_apply]; simp only [Complex.mul_im, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]; ring]
    exact div_pos (by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z 0)])
      (Complex.normSq_pos.mpr (h1mz_ne z hz))
  · have hD := ballAutomorphFinTwo_denom_ne_zero hα0.le hα1.le hz; have h1mz := h1mz_ne z hz
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    rw [valironFinTwo_def, valironFinTwo_def, ballAutomorphFinTwo_one_add_apply0 hα0.le hα1.le hz,
      ballAutomorphFinTwo_one_sub_apply0 hα0.le hα1.le hz]
    push_cast; field_simp [hD, h1mz, hα_ne]
  · filter_upwards [nhdsWithin_le_nhds
        (ball_mem_nhds (!₂[(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2)) zero_lt_one),
      (self_mem_nhdsWithin : koranyiRegion !₂[1, 0] M ∈ _)] with z hz_τ hz_kor
    have hz0_lt : ‖z 0‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt (mem_ball_zero_iff.mp hz_kor.1)
    have hz_sub_lt : ‖z 0 - 1‖ < 1 :=
      (PiLp.norm_apply_le (z - !₂[(1 : ℂ), 0]) 0).trans_lt (mem_ball_iff_norm.mp hz_τ)
    have h1pz_lo : 1 ≤ ‖1 + z 0‖ := by
      have := norm_sub_le (1 + z 0) (z 0 - 1)
      rw [show (1 + z 0) - (z 0 - 1) = (2 : ℂ) by ring, (by norm_num : ‖(2 : ℂ)‖ = 2)] at this
      linarith
    have h1pz_hi : ‖1 + z 0‖ ≤ 2 := (norm_add_le (1 : ℂ) (z 0)).trans (by simp; linarith)
    have hinner : ⟪(!₂[(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2)), z⟫_ℂ = z 0 := by
      rw [inner_eq_sum_mul_conj, Fin.sum_univ_two]; simp
    rw [hinner, valironFinTwo_def, norm_div, norm_mul, Complex.norm_I, one_mul]
    have hd_pos : 0 < ‖1 - z 0‖ := norm_pos_iff.mpr (h1mz_ne z hz_kor.1)
    exact ⟨div_le_div_of_nonneg_right h1pz_lo hd_pos.le,
      div_le_div_of_nonneg_right h1pz_hi hd_pos.le⟩

/-- **Intended-domain witness on $\mathbb{B}^2$**: for every $\alpha \in (0, 1)$, the
biholomorphic automorphism `ballAutomorphFinTwo α` with Denjoy–Wolff point $\tau = (1, 0)$ and
holomorphic Valiron linearizer `valironFinTwo` satisfies every hypothesis and conclusion of
`valiron_extremal_hyperbolic_rate`. -/
theorem witness_valiron_fin_two {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let τ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
    let g := ballAutomorphFinTwo α
    let h := valironFinTwo
    τ ∈ sphere 0 1 ∧ DifferentiableOn ℂ g (ball 0 1) ∧ MapsTo g (ball 0 1) (ball 0 1) ∧
      (∀ z ∈ ball 0 1, g z ≠ z) ∧
      (∀ z₀ ∈ ball 0 1, Tendsto (fun k ↦ g^[k] z₀) atTop (𝓝 τ) ∧
        ∃ M > 1, ∀ᶠ k in atTop, g^[k] z₀ ∈ koranyiRegion τ M) ∧
      (DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) {w : ℂ | 0 < w.im} ∧
        (∀ z ∈ ball 0 1, h (g z) = (α⁻¹ : ℂ) * h z) ∧
        (∀ M > 1, ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ z in 𝓝[koranyiRegion τ M] τ,
          c₁ / ‖1 - ⟪τ, z⟫_ℂ‖ ≤ ‖h z‖ ∧ ‖h z‖ ≤ c₂ / ‖1 - ⟪τ, z⟫_ℂ‖)) ∧
      (∀ z₀ ∈ ball 0 1, ∀ w ∈ ball 0 1,
        ∃ C : ℝ, ∀ k : ℕ, |ballHyperbolicDist (g^[k] z₀) w - k * Real.log (1 / α)| ≤ C) := by
  have hτ : (!₂[(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2)) ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hmaps := ballAutomorphFinTwo_mapsTo hα.1 hα.2.le
  have horb := ballAutomorphFinTwo_koranyi_orbit hα
  have hval := valironFinTwo_properties hα
  exact ⟨hτ, ballAutomorphFinTwo_differentiableOn hα.1.le hα.2.le, hmaps,
    ballAutomorphFinTwo_nofix hα, horb, hval,
    valiron_extremal_hyperbolic_rate hmaps hτ hα horb ⟨valironFinTwo, hval.2⟩⟩

end WitnessFinTwo

end Papers.arxiv_2608_18781
