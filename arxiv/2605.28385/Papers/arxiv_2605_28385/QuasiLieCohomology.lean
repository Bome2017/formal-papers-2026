module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, Nejib Brahmia, Tarek
   Fajraoui, Fehmi Mabrouk, "Operator-Norm Transfer and Cohomological Rigidity for Quaternionic
   Quasi-Lie Structures with Application to Sliding Mode $\beta$-Exponential Stability",
   arXiv:2605.28385, https://arxiv.org/abs/2605.28385. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.BilinearMap
public import Papers.arxiv_2605_28385.OperatorTransfer

/-!
# Quaternionic Quasi-Lie Brackets and Chevalley--Eilenberg Cochains

This module formalizes Section 2.3 of Athmouni, Brahmia, Fajraoui, and Mabrouk
(`arXiv:2605.28385`) under standard Lean axioms, together with counterexamples and sharp
repairs for the cohomological rigidity and residual-bound statements:

- The Jacobiator `jacobiator`, time-dependent quasi-Lie brackets `IsQuasiLieBracket`,
  time-independent quasi-Lie brackets `IsTimeIndepQuasiLieBracket` with global bilinear extension
  `bilinear_bound_global` and bracket-squared bound, and the admissible radii `epsStar` and
  `epsStarAnti`.
- The Chevalley--Eilenberg differentials `ceDiff₁`, `ceDiff₂`, and general `ceDiff` on
  continuous alternating cochains, together with the operator-norm bridge
  `localizedCochainNorm_eq_opNorm` (`localizedCochainNorm ε ω = ‖ω‖` for `ε > 0`), the exact
  coboundary identity `ceDiff₂ L ((1 / 2 : ℝ) • L) = jacobiator L`, and the curvature identity
  `ceDiff₂_ceDiff₁`.
- Explicit counterexamples and sharp repairs for `d² = 0`
  (`exists_quasiLieBracket_ceDiff₂_ceDiff₁_ne_zero` and `ceDiff₂_ceDiff₁_eq_zero_iff`), the conic
  subspace (`conicSubspace_eq_zero`), bilinear rigidity bounds
  (`not_exists_bilinear_rigidity_operatorNorm` and `not_exists_bilinear_rigidity_pointwise`), and
  the coboundary bound (`not_forall_localizedCochainNorm_ceDiff₂_le_three_mul` and
  `localizedCochainNorm_ceDiff₂_le`), plus the structural residual decomposition and perturbed
  rigidity near an exact Lie bracket (`rigidity_near_lie_bracket`).
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2605_28385

section QuasiLieBrackets

variable {ι : Type*}

/-- A binary map $L : \mathbb{H}^n \times \mathbb{H}^n \to \mathbb{H}^n$ is
$\mathbb{R}$-bilinear if it is $\mathbb{R}$-linear in each argument separately. -/
structure IsRBilinear (L : QuatVec ι → QuatVec ι → QuatVec ι) : Prop where
  add_left : ∀ x₁ x₂ y, L (x₁ + x₂) y = L x₁ y + L x₂ y
  smul_left : ∀ (c : ℝ) x y, L (c • x) y = c • L x y
  add_right : ∀ x y₁ y₂, L x (y₁ + y₂) = L x y₁ + L x y₂
  smul_right : ∀ (c : ℝ) x y, L x (c • y) = c • L x y

namespace IsRBilinear

theorem zero_left {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L) (y : QuatVec ι) :
    L 0 y = 0 := by simpa using hL.smul_left 0 0 y

theorem zero_right {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L) (x : QuatVec ι) :
    L x 0 = 0 := by simpa using hL.smul_right 0 x 0

theorem neg_left {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L) (x y : QuatVec ι) :
    L (-x) y = -L x y := by simpa using hL.smul_left (-1) x y

theorem neg_right {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L) (x y : QuatVec ι) :
    L x (-y) = -L x y := by simpa using hL.smul_right (-1) x y

theorem sub_left {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    (x₁ x₂ y : QuatVec ι) : L (x₁ - x₂) y = L x₁ y - L x₂ y := by
  rw [sub_eq_add_neg, hL.add_left, hL.neg_left, ← sub_eq_add_neg]

theorem sub_right {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    (x y₁ y₂ : QuatVec ι) : L x (y₁ - y₂) = L x y₁ - L x y₂ := by
  rw [sub_eq_add_neg, hL.add_right, hL.neg_right, ← sub_eq_add_neg]

theorem add {L₁ L₂ : QuatVec ι → QuatVec ι → QuatVec ι} (h₁ : IsRBilinear L₁)
    (h₂ : IsRBilinear L₂) : IsRBilinear (fun x y ↦ L₁ x y + L₂ x y) :=
  ⟨fun x₁ x₂ y ↦ by simp only [h₁.add_left, h₂.add_left]; abel,
   fun c x y ↦ by simp only [h₁.smul_left, h₂.smul_left, smul_add],
   fun x y₁ y₂ ↦ by simp only [h₁.add_right, h₂.add_right]; abel,
   fun c x y ↦ by simp only [h₁.smul_right, h₂.smul_right, smul_add]⟩

theorem sub {L₁ L₂ : QuatVec ι → QuatVec ι → QuatVec ι} (h₁ : IsRBilinear L₁)
    (h₂ : IsRBilinear L₂) : IsRBilinear (fun x y ↦ L₁ x y - L₂ x y) :=
  ⟨fun x₁ x₂ y ↦ by simp only [h₁.add_left, h₂.add_left]; abel,
   fun c x y ↦ by simp only [h₁.smul_left, h₂.smul_left, smul_sub],
   fun x y₁ y₂ ↦ by simp only [h₁.add_right, h₂.add_right]; abel,
   fun c x y ↦ by simp only [h₁.smul_right, h₂.smul_right, smul_sub]⟩

theorem smul {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L) (r : ℝ) :
    IsRBilinear (fun x y ↦ r • L x y) :=
  ⟨fun x₁ x₂ y ↦ by simp only [hL.add_left, smul_add],
   fun c x y ↦ by simp only [hL.smul_left, smul_comm c r],
   fun x y₁ y₂ ↦ by simp only [hL.add_right, smul_add],
   fun c x y ↦ by simp only [hL.smul_right, smul_comm c r]⟩

/-- Promote a bounded $\mathbb{R}$-bilinear map on $\mathbb{H}^n$ to a continuous bilinear
operator. -/
noncomputable def toContinuousBilinearMap [Fintype ι]
    {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    {A : ℝ} (hbound : ∀ x y, ‖L x y‖ ≤ A * ‖x‖ * ‖y‖) :
    QuatVec ι →L[ℝ] QuatVec ι →L[ℝ] QuatVec ι :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ L hL.add_left hL.smul_left hL.add_right hL.smul_right) A hbound

@[simp]
theorem toContinuousBilinearMap_apply [Fintype ι]
    {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    {A : ℝ} (hbound : ∀ x y, ‖L x y‖ ≤ A * ‖x‖ * ‖y‖) (x y : QuatVec ι) :
    hL.toContinuousBilinearMap hbound x y = L x y := rfl

end IsRBilinear

/-- Skew-symmetric binary maps vanish on the diagonal: $L(x, x) = 0$. -/
theorem skew_apply_self_eq_zero {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hskew : ∀ x y, L y x = -L x y) (x : QuatVec ι) : L x x = 0 := by
  have h2 : (2 : ℝ) • L x x = 0 := by
    rw [two_smul]; nth_rw 2 [hskew x x]; exact add_neg_cancel (L x x)
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The Jacobiator $\mathcal{J}(x, y, z) := L(x, L(y, z)) + L(y, L(z, x)) + L(z, L(x, y))$
associated to a bracket $L : \mathbb{H}^n \times \mathbb{H}^n \to \mathbb{H}^n$. -/
def jacobiator (L : QuatVec ι → QuatVec ι → QuatVec ι) (x y z : QuatVec ι) : QuatVec ι :=
  L x (L y z) + L y (L z x) + L z (L x y)

theorem jacobiator_def (L : QuatVec ι → QuatVec ι → QuatVec ι) (x y z : QuatVec ι) :
    jacobiator L x y z = L x (L y z) + L y (L z x) + L z (L x y) := rfl

@[simp]
theorem jacobiator_apply (L : QuatVec ι → QuatVec ι → QuatVec ι) (x y z : QuatVec ι) :
    jacobiator L x y z = L x (L y z) + L y (L z x) + L z (L x y) := rfl

theorem jacobiator_cycle (L : QuatVec ι → QuatVec ι → QuatVec ι) (x y z : QuatVec ι) :
    jacobiator L x y z = jacobiator L y z x := by simp only [jacobiator_apply]; abel

theorem jacobiator_cycle₂ (L : QuatVec ι → QuatVec ι → QuatVec ι) (x y z : QuatVec ι) :
    jacobiator L x y z = jacobiator L z x y := by rw [jacobiator_cycle, jacobiator_cycle]

theorem jacobiator_add_left {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    (x₁ x₂ y z : QuatVec ι) :
    jacobiator L (x₁ + x₂) y z = jacobiator L x₁ y z + jacobiator L x₂ y z := by
  simp only [jacobiator_apply, hL.add_left, hL.add_right]; abel

theorem jacobiator_add_mid {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    (x y₁ y₂ z : QuatVec ι) :
    jacobiator L x (y₁ + y₂) z = jacobiator L x y₁ z + jacobiator L x y₂ z := by
  rw [jacobiator_cycle L x (y₁ + y₂) z, jacobiator_add_left hL,
    ← jacobiator_cycle L x y₁ z, ← jacobiator_cycle L x y₂ z]

theorem jacobiator_add_right {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    (x y z₁ z₂ : QuatVec ι) :
    jacobiator L x y (z₁ + z₂) = jacobiator L x y z₁ + jacobiator L x y z₂ := by
  rw [jacobiator_cycle₂ L x y (z₁ + z₂), jacobiator_add_left hL,
    ← jacobiator_cycle₂ L x y z₁, ← jacobiator_cycle₂ L x y z₂]

theorem jacobiator_smul_left {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    (c : ℝ) (x y z : QuatVec ι) : jacobiator L (c • x) y z = c • jacobiator L x y z := by
  simp only [jacobiator_apply, hL.smul_left, hL.smul_right, smul_add]

theorem jacobiator_smul_mid {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    (c : ℝ) (x y z : QuatVec ι) : jacobiator L x (c • y) z = c • jacobiator L x y z := by
  rw [jacobiator_cycle L x (c • y) z, jacobiator_smul_left hL, ← jacobiator_cycle L x y z]

theorem jacobiator_smul_right {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    (c : ℝ) (x y z : QuatVec ι) : jacobiator L x y (c • z) = c • jacobiator L x y z := by
  rw [jacobiator_cycle₂ L x y (c • z), jacobiator_smul_left hL, ← jacobiator_cycle₂ L x y z]

theorem jacobiator_zero_left {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    (y z : QuatVec ι) : jacobiator L 0 y z = 0 := by simpa using jacobiator_smul_left hL 0 0 y z

theorem jacobiator_zero_mid {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    (x z : QuatVec ι) : jacobiator L x 0 z = 0 := by simpa using jacobiator_smul_mid hL 0 x 0 z

theorem jacobiator_zero_right {L : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L)
    (x y : QuatVec ι) : jacobiator L x y 0 = 0 := by simpa using jacobiator_smul_right hL 0 x y 0

theorem jacobiator_swap_left {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hskew : ∀ a b, L b a = -L a b) (x y z : QuatVec ι) :
    jacobiator L y x z = -jacobiator L x y z := by
  simp only [jacobiator_apply]
  rw [hskew x z, hskew y z, hskew y x, hL.neg_right, hL.neg_right, hL.neg_right]; abel

theorem jacobiator_swap_right {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hskew : ∀ a b, L b a = -L a b) (x y z : QuatVec ι) :
    jacobiator L x z y = -jacobiator L x y z := by
  rw [jacobiator_cycle L x z y, jacobiator_swap_left hL hskew y z x, ← jacobiator_cycle L x y z]

theorem jacobiator_self_left {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hskew : ∀ a b, L b a = -L a b) (x z : QuatVec ι) :
    jacobiator L x x z = 0 := by
  simp only [jacobiator_apply, skew_apply_self_eq_zero hskew x, hL.zero_right]
  rw [hskew z x, hL.neg_right]; abel

theorem jacobiator_self_mid {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hskew : ∀ a b, L b a = -L a b) (x z : QuatVec ι) :
    jacobiator L x z x = 0 := by rw [jacobiator_cycle₂ L x z x, jacobiator_self_left hL hskew x z]

theorem jacobiator_self_right {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hskew : ∀ a b, L b a = -L a b) (x z : QuatVec ι) :
    jacobiator L x z z = 0 := by rw [jacobiator_cycle L x z z, jacobiator_self_left hL hskew z x]

/-- A time-dependent family $L : \mathbb{H}^n \times \mathbb{H}^n \times [0, \infty) \to
\mathbb{H}^n$ is a quasi-Lie bracket with Jacobiator constant $C_2 > 0$ if for every
$t \ge 0$, $L(\cdot, \cdot, t)$ is $\mathbb{R}$-bilinear and skew-symmetric, and its
Jacobiator satisfies $\|\mathcal{J}(x, y, z, t)\| \le 6 C_2 \|x\| \|y\| \|z\|$ uniformly
in $t \ge 0$. -/
structure IsQuasiLieBracket [Fintype ι]
    (L : QuatVec ι → QuatVec ι → ℝ → QuatVec ι) (C₂ : ℝ) : Prop where
  C₂_pos : 0 < C₂
  bilinear : ∀ t ≥ 0, IsRBilinear (fun x y ↦ L x y t)
  skew : ∀ t ≥ 0, ∀ x y, L y x t = -L x y t
  jacobiator_bound : ∀ t ≥ 0, ∀ x y z,
    ‖jacobiator (fun a b ↦ L a b t) x y z‖ ≤ 6 * C₂ * ‖x‖ * ‖y‖ * ‖z‖

theorem IsQuasiLieBracket.apply_self_eq_zero [Fintype ι]
    {L : QuatVec ι → QuatVec ι → ℝ → QuatVec ι} {C₂ : ℝ}
    (hL : IsQuasiLieBracket L C₂) {t : ℝ} (ht : 0 ≤ t) (x : QuatVec ι) : L x x t = 0 :=
  skew_apply_self_eq_zero (hL.skew t ht) x

/-- Any $\mathbb{R}$-bilinear map $L : \mathbb{H}^n \times \mathbb{H}^n \to \mathbb{H}^n$
satisfying $\|L(x, y)\| \le A \|x\| \|y\|$ on $B(0, \varepsilon_0)$ ($\varepsilon_0 > 0$)
satisfies the same bound globally on $\mathbb{H}^n \times \mathbb{H}^n$. -/
theorem bilinear_bound_global [Fintype ι] {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) {A ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hbound : ∀ x ∈ Metric.ball (0 : QuatVec ι) ε₀,
      ∀ y ∈ Metric.ball (0 : QuatVec ι) ε₀, ‖L x y‖ ≤ A * ‖x‖ * ‖y‖)
    (x y : QuatVec ι) : ‖L x y‖ ≤ A * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · subst hx; simp [hL.zero_left]
  by_cases hy : y = 0
  · subst hy; simp [hL.zero_right]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set r₁ : ℝ := (ε₀ / 2) / ‖x‖
  set r₂ : ℝ := (ε₀ / 2) / ‖y‖
  have hr₁_pos : 0 < r₁ := div_pos (half_pos hε₀) hx_pos
  have hr₂_pos : 0 < r₂ := div_pos (half_pos hε₀) hy_pos
  have hx_ball : r₁ • x ∈ Metric.ball (0 : QuatVec ι) ε₀ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr₁_pos.le,
      div_mul_cancel₀ _ hx_pos.ne']
    exact half_lt_self hε₀
  have hy_ball : r₂ • y ∈ Metric.ball (0 : QuatVec ι) ε₀ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr₂_pos.le,
      div_mul_cancel₀ _ hy_pos.ne']
    exact half_lt_self hε₀
  have hscaled := hbound (r₁ • x) hx_ball (r₂ • y) hy_ball
  simp only [hL.smul_left, hL.smul_right, norm_smul,
    Real.norm_of_nonneg hr₁_pos.le, Real.norm_of_nonneg hr₂_pos.le] at hscaled
  exact le_of_mul_le_mul_left (by calc
    (r₁ * r₂) * ‖L x y‖ = r₁ * (r₂ * ‖L x y‖) := by ring
    _ ≤ A * (r₁ * ‖x‖) * (r₂ * ‖y‖) := hscaled
    _ = (r₁ * r₂) * (A * ‖x‖ * ‖y‖) := by ring) (mul_pos hr₁_pos hr₂_pos)

/-- A time-independent quasi-Lie bracket $L : \mathbb{H}^n \times \mathbb{H}^n \to \mathbb{H}^n$
with quantitative defect constants $(A, C_1, C_2, \varepsilon_0)$: $\mathbb{R}$-bilinearity,
bilinear bound $A$ on $B(0, \varepsilon_0)$, cubic antisymmetry defect $C_1$, and Jacobiator
constant $C_2$. -/
structure IsTimeIndepQuasiLieBracket [Fintype ι]
    (L : QuatVec ι → QuatVec ι → QuatVec ι) (A C₁ C₂ ε₀ : ℝ) : Prop where
  bilinear : IsRBilinear L
  ε₀_pos : 0 < ε₀
  A_nonneg : 0 ≤ A
  C₁_nonneg : 0 ≤ C₁
  C₂_nonneg : 0 ≤ C₂
  bilinear_bound : ∀ x ∈ Metric.ball (0 : QuatVec ι) ε₀,
    ∀ y ∈ Metric.ball (0 : QuatVec ι) ε₀, ‖L x y‖ ≤ A * ‖x‖ * ‖y‖
  antisymm_defect : ∀ x y : QuatVec ι,
    ‖L x y + L y x‖ ≤ C₁ * ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖)
  jacobiator_bound : ∀ x y z : QuatVec ι,
    ‖jacobiator L x y z‖ ≤ 6 * C₂ * ‖x‖ * ‖y‖ * ‖z‖

theorem IsTimeIndepQuasiLieBracket.bilinear_bound_all [Fintype ι]
    {L : QuatVec ι → QuatVec ι → QuatVec ι} {A C₁ C₂ ε₀ : ℝ}
    (hL : IsTimeIndepQuasiLieBracket L A C₁ C₂ ε₀) (x y : QuatVec ι) :
    ‖L x y‖ ≤ A * ‖x‖ * ‖y‖ :=
  bilinear_bound_global hL.bilinear hL.ε₀_pos hL.bilinear_bound x y

/-- When $L$ is exactly antisymmetric ($L(y, x) = -L(x, y)$), $C_1 = 0$ is a valid cubic
antisymmetry defect constant. -/
theorem isTimeIndepQuasiLieBracket_zero_of_skew [Fintype ι]
    {L : QuatVec ι → QuatVec ι → QuatVec ι} {A C₁ C₂ ε₀ : ℝ}
    (hL : IsTimeIndepQuasiLieBracket L A C₁ C₂ ε₀) (hskew : ∀ x y, L y x = -L x y) :
    IsTimeIndepQuasiLieBracket L A 0 C₂ ε₀ where
  bilinear := hL.bilinear
  ε₀_pos := hL.ε₀_pos
  A_nonneg := hL.A_nonneg
  C₁_nonneg := le_rfl
  C₂_nonneg := hL.C₂_nonneg
  bilinear_bound := hL.bilinear_bound
  antisymm_defect := fun x y ↦ by simp [hskew x y]
  jacobiator_bound := hL.jacobiator_bound

/-- Bracket-squared bound $\|L(x, L(y, z))\| \le A^2 \|x\| \|y\| \|z\|$. -/
theorem IsTimeIndepQuasiLieBracket.bracket_sq_bound [Fintype ι]
    {L : QuatVec ι → QuatVec ι → QuatVec ι} {A C₁ C₂ ε₀ : ℝ}
    (hL : IsTimeIndepQuasiLieBracket L A C₁ C₂ ε₀) (x y z : QuatVec ι) :
    ‖L x (L y z)‖ ≤ A ^ 2 * ‖x‖ * ‖y‖ * ‖z‖ :=
  (hL.bilinear_bound_all x (L y z)).trans ((mul_le_mul_of_nonneg_left
    (hL.bilinear_bound_all y z) (mul_nonneg hL.A_nonneg (norm_nonneg x))).trans_eq (by ring))

/-- Admissible rigidity radius $\varepsilon^*$: combines $1/(16A)$, $\sqrt{1/(16C_1)}$ (when
$C_1 > 0$), $1/(4C_2)$ (when $C_2 > 0$), and $\varepsilon_0$, avoiding division-by-zero
degeneracies when a defect constant vanishes. -/
noncomputable def epsStar (A C₁ C₂ ε₀ : ℝ) : ℝ :=
  let bA := if 0 < A then min (1 / (16 * A)) ε₀ else ε₀
  let bC₁ := if 0 < C₁ then min (Real.sqrt (1 / (16 * C₁))) bA else bA
  if 0 < C₂ then min (1 / (4 * C₂)) bC₁ else bC₁

theorem epsStar_def (A C₁ C₂ ε₀ : ℝ) :
    epsStar A C₁ C₂ ε₀ =
      (let bA := if 0 < A then min (1 / (16 * A)) ε₀ else ε₀
       let bC₁ := if 0 < C₁ then min (Real.sqrt (1 / (16 * C₁))) bA else bA
       if 0 < C₂ then min (1 / (4 * C₂)) bC₁ else bC₁) := rfl

/-- Simplified admissible radius $\varepsilon^*_{\mathrm{anti}} := \min\{1/(8A), 1/(4C_2),
\varepsilon_0\}$ in the exactly antisymmetric ($C_1 = 0$) regime. -/
noncomputable def epsStarAnti (A C₂ ε₀ : ℝ) : ℝ :=
  min (1 / (8 * A)) (min (1 / (4 * C₂)) ε₀)

theorem epsStarAnti_def (A C₂ ε₀ : ℝ) :
    epsStarAnti A C₂ ε₀ = min (1 / (8 * A)) (min (1 / (4 * C₂)) ε₀) := rfl

theorem epsStar_pos {A C₁ C₂ ε₀ : ℝ} (hε₀ : 0 < ε₀) : 0 < epsStar A C₁ C₂ ε₀ := by
  dsimp only [epsStar]; split_ifs <;> positivity

theorem epsStarAnti_pos {A C₂ ε₀ : ℝ} (hA : 0 < A) (hC₂ : 0 < C₂) (hε₀ : 0 < ε₀) :
    0 < epsStarAnti A C₂ ε₀ := lt_min (by positivity) (lt_min (by positivity) hε₀)

theorem epsStar_eq_min {A C₁ C₂ ε₀ : ℝ} (hA : 0 < A) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    epsStar A C₁ C₂ ε₀ =
      min (1 / (4 * C₂)) (min (Real.sqrt (1 / (16 * C₁))) (min (1 / (16 * A)) ε₀)) := by
  simp [epsStar, hA, hC₁, hC₂]

theorem epsStar_zero_C₁ {A C₂ ε₀ : ℝ} (hA : 0 < A) (hC₂ : 0 < C₂) :
    epsStar A 0 C₂ ε₀ = min (1 / (4 * C₂)) (min (1 / (16 * A)) ε₀) := by
  simp [epsStar, hA, hC₂]

theorem epsStar_le_epsStarAnti {A C₁ C₂ ε₀ : ℝ} (hA : 0 < A) (hC₂ : 0 < C₂) :
    epsStar A C₁ C₂ ε₀ ≤ epsStarAnti A C₂ ε₀ := by
  have h16_8 : (1 : ℝ) / (16 * A) ≤ 1 / (8 * A) := by gcongr; linarith
  by_cases hC₁ : 0 < C₁
  · simp only [epsStar, epsStarAnti, hA, hC₁, hC₂, ↓reduceIte]
    refine le_min ?_ (le_min (min_le_left _ _) ?_)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_left _ _) h16_8))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  · simp only [epsStar, epsStarAnti, hA, hC₁, hC₂, ↓reduceIte]
    exact le_min (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h16_8))
      (le_min (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))

end QuasiLieBrackets

section ChevalleyEilenberg

variable {ι : Type*}

/-- Chevalley--Eilenberg coboundary $(d\omega)(x, y) := L(x, \omega(y)) - L(y, \omega(x)) -
\omega(L(x, y))$ on $1$-cochains $\omega : \mathbb{H}^n \to \mathbb{H}^n$. -/
def ceDiff₁ (L : QuatVec ι → QuatVec ι → QuatVec ι) (ω : QuatVec ι → QuatVec ι)
    (x y : QuatVec ι) : QuatVec ι := L x (ω y) - L y (ω x) - ω (L x y)

theorem ceDiff₁_def (L : QuatVec ι → QuatVec ι → QuatVec ι) (ω : QuatVec ι → QuatVec ι)
    (x y : QuatVec ι) : ceDiff₁ L ω x y = L x (ω y) - L y (ω x) - ω (L x y) := rfl

@[simp]
theorem ceDiff₁_apply (L : QuatVec ι → QuatVec ι → QuatVec ι) (ω : QuatVec ι → QuatVec ι)
    (x y : QuatVec ι) : ceDiff₁ L ω x y = L x (ω y) - L y (ω x) - ω (L x y) := rfl

theorem ceDiff₁_skew {L : QuatVec ι → QuatVec ι → QuatVec ι} (ω : QuatVec ι → QuatVec ι)
    (hω : ∀ a, ω (-a) = -ω a) (hskew : ∀ a b, L b a = -L a b) (x y : QuatVec ι) :
    ceDiff₁ L ω y x = -ceDiff₁ L ω x y := by simp only [ceDiff₁_apply, hskew y x, hω]; abel

theorem ceDiff₁_self {L : QuatVec ι → QuatVec ι → QuatVec ι} (ω : QuatVec ι → QuatVec ι)
    (hω : ω 0 = 0) (hskew : ∀ a b, L b a = -L a b) (x : QuatVec ι) :
    ceDiff₁ L ω x x = 0 := by simp [ceDiff₁_apply, skew_apply_self_eq_zero hskew x, hω]

/-- Chevalley--Eilenberg coboundary $(d\omega)(x, y, z)$ on $2$-cochains
$\omega : \mathbb{H}^n \times \mathbb{H}^n \to \mathbb{H}^n$. -/
def ceDiff₂ (L : QuatVec ι → QuatVec ι → QuatVec ι)
    (ω : QuatVec ι → QuatVec ι → QuatVec ι) (x y z : QuatVec ι) : QuatVec ι :=
  L x (ω y z) - L y (ω x z) + L z (ω x y) - ω (L x y) z + ω (L x z) y - ω (L y z) x

theorem ceDiff₂_def (L : QuatVec ι → QuatVec ι → QuatVec ι)
    (ω : QuatVec ι → QuatVec ι → QuatVec ι) (x y z : QuatVec ι) :
    ceDiff₂ L ω x y z =
      L x (ω y z) - L y (ω x z) + L z (ω x y) - ω (L x y) z + ω (L x z) y - ω (L y z) x := rfl

@[simp]
theorem ceDiff₂_apply (L : QuatVec ι → QuatVec ι → QuatVec ι)
    (ω : QuatVec ι → QuatVec ι → QuatVec ι) (x y z : QuatVec ι) :
    ceDiff₂ L ω x y z =
      L x (ω y z) - L y (ω x z) + L z (ω x y) - ω (L x y) z + ω (L x z) y - ω (L y z) x := rfl

theorem ceDiff₂_swap_left {L ω : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hω : IsRBilinear ω)
    (hL_skew : ∀ a b, L b a = -L a b) (hω_skew : ∀ a b, ω b a = -ω a b)
    (x y z : QuatVec ι) : ceDiff₂ L ω y x z = -ceDiff₂ L ω x y z := by
  simp only [ceDiff₂_apply]
  rw [hω_skew y x, hL.neg_right, hL_skew y x, hω.neg_left,
    hL_skew z y, hω.neg_left, hL_skew z x, hω.neg_left]
  abel

theorem ceDiff₂_swap_right {L ω : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hω : IsRBilinear ω)
    (hL_skew : ∀ a b, L b a = -L a b) (hω_skew : ∀ a b, ω b a = -ω a b)
    (x y z : QuatVec ι) : ceDiff₂ L ω x z y = -ceDiff₂ L ω x y z := by
  simp only [ceDiff₂_apply]; rw [hω_skew z y, hL.neg_right, hL_skew z y, hω.neg_left]; abel

/-- Unbundled Chevalley--Eilenberg differential $(d\omega)(x_0, \ldots, x_k)$ for a
$k$-cochain $\omega : (\mathrm{Fin}\, k \to \mathbb{H}^n) \to \mathbb{H}^n$. -/
def ceDiffFun : ∀ {k : ℕ}, (QuatVec ι → QuatVec ι → QuatVec ι) →
    ((Fin k → QuatVec ι) → QuatVec ι) → (Fin (k + 1) → QuatVec ι) → QuatVec ι
  | 0, L, ω, x => L (x 0) (ω (Fin.removeNth 0 x))
  | n + 1, L, ω, x =>
    (∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) • L (x i) (ω (i.removeNth x))) -
      ∑ i : Fin (n + 1), ∑ j ≥ i,
        (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) •
          ω (Matrix.vecCons (L (x i.castSucc) (x j.succ))
            (j.removeNth (i.castSucc.removeNth x)))

/-- Continuous linear map $x \mapsto L(x, \omega(\cdot))$ used in the first sum of `ceDiff`. -/
noncomputable def cePostcomp [Fintype ι] {k : ℕ}
    (L : QuatVec ι →L[ℝ] QuatVec ι →L[ℝ] QuatVec ι)
    (ω : QuatVec ι [⋀^Fin k]→L[ℝ] QuatVec ι) :
    QuatVec ι →L[ℝ] (QuatVec ι [⋀^Fin k]→L[ℝ] QuatVec ι) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (L x).compContinuousAlternatingMap ω
      map_add' := fun x y ↦ by ext v : 1; simp
      map_smul' := fun c x ↦ by ext v : 1; simp }
    (‖L‖ * ‖ω‖) fun x ↦ by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      exact ((L x).le_opNorm (ω v)).trans ((mul_le_mul (L.le_opNorm x) (ω.le_opNorm v)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))

@[simp]
theorem cePostcomp_apply [Fintype ι] {k : ℕ}
    (L : QuatVec ι →L[ℝ] QuatVec ι →L[ℝ] QuatVec ι)
    (ω : QuatVec ι [⋀^Fin k]→L[ℝ] QuatVec ι) (x : QuatVec ι) :
    cePostcomp L ω x = (L x).compContinuousAlternatingMap ω := rfl

/-- Continuous bilinear map $(x, y) \mapsto -\tfrac{1}{2} \omega(L(x, y), \cdot)$ used in the
bracket contraction sum of `ceDiff`. -/
noncomputable def ceBracketCurry [Fintype ι] {n : ℕ}
    (L : QuatVec ι →L[ℝ] QuatVec ι →L[ℝ] QuatVec ι)
    (ω : QuatVec ι [⋀^Fin (n + 1)]→L[ℝ] QuatVec ι) :
    QuatVec ι →L[ℝ] QuatVec ι →L[ℝ] (QuatVec ι [⋀^Fin n]→L[ℝ] QuatVec ι) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y ↦ (-(1 / 2 : ℝ)) • ω.curryLeft (L x y))
      (fun x₁ x₂ y ↦ by ext v : 1; simp [smul_add])
      (fun c x y ↦ by
        ext v : 1
        simp only [ContinuousAlternatingMap.smul_apply, smul_apply, map_smul]; rw [smul_comm])
      (fun x y₁ y₂ ↦ by ext v : 1; simp [smul_add])
      (fun c x y ↦ by
        ext v : 1
        simp only [ContinuousAlternatingMap.smul_apply, map_smul]; rw [smul_comm]))
    ((1 / 2 : ℝ) * ‖ω‖ * ‖L‖) fun x y ↦ by
      rw [LinearMap.mk₂_apply, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      have h1 := ω.curryLeft.le_opNorm (L x y)
      rw [ContinuousAlternatingMap.norm_curryLeft] at h1
      exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
        (L.le_opNorm₂ x y) (norm_nonneg ω))) (by positivity)).trans_eq (by ring)

@[simp]
theorem ceBracketCurry_apply [Fintype ι] {n : ℕ}
    (L : QuatVec ι →L[ℝ] QuatVec ι →L[ℝ] QuatVec ι)
    (ω : QuatVec ι [⋀^Fin (n + 1)]→L[ℝ] QuatVec ι) (x y : QuatVec ι) :
    ceBracketCurry L ω x y = (-(1 / 2 : ℝ)) • ω.curryLeft (L x y) := rfl

/-- General Chevalley--Eilenberg coboundary operator
$d : C^k_\varepsilon \to C^{k+1}_\varepsilon$ on continuous alternating cochains
`QuatVec ι [⋀^Fin k]→L[ℝ] QuatVec ι`. -/
noncomputable def ceDiff [Fintype ι] :
    ∀ {k : ℕ}, (QuatVec ι →L[ℝ] QuatVec ι →L[ℝ] QuatVec ι) →
      (QuatVec ι [⋀^Fin k]→L[ℝ] QuatVec ι) → (QuatVec ι [⋀^Fin (k + 1)]→L[ℝ] QuatVec ι)
  | 0, L, ω => ContinuousAlternatingMap.alternatizeUncurryFin (cePostcomp L ω)
  | _ + 1, L, ω =>
    ContinuousAlternatingMap.alternatizeUncurryFin (cePostcomp L ω) +
      ContinuousAlternatingMap.alternatizeUncurryFin
        (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (QuatVec ι) (QuatVec ι) ∘L
          ceBracketCurry L ω)

theorem ceDiff_apply [Fintype ι] {k : ℕ}
    (L : QuatVec ι →L[ℝ] QuatVec ι →L[ℝ] QuatVec ι) (hskew : ∀ x y, L y x = -L x y)
    (ω : QuatVec ι [⋀^Fin k]→L[ℝ] QuatVec ι) (v : Fin (k + 1) → QuatVec ι) :
    ceDiff L ω v = ceDiffFun (fun a b ↦ L a b) ω v := by
  cases k with
  | zero => simp [ceDiff, ceDiffFun, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | succ n =>
    dsimp only [ceDiff]
    rw [ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply]
    simp only [ceDiffFun, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    have hz : ∀ (z : ℤ) (q : QuatVec ι), z • q = (z : ℝ) • q :=
      fun z q ↦ (Int.cast_smul_eq_zsmul ℝ z q).symm
    simp_rw [hz, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [sub_eq_add_neg]; congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← neg_smul]
    simp only [ceBracketCurry_apply]
    rw [← ContinuousAlternatingMap.curryLeft_apply_apply,
      hskew (v j.succ) (v i.castSucc), map_neg]
    simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply]
    module

theorem ceDiff_one_apply [Fintype ι]
    (L : QuatVec ι →L[ℝ] QuatVec ι →L[ℝ] QuatVec ι) (hskew : ∀ x y, L y x = -L x y)
    (ω : QuatVec ι [⋀^Fin 1]→L[ℝ] QuatVec ι) (x y : QuatVec ι) :
    ceDiff L ω ![x, y] = ceDiff₁ (fun a b ↦ L a b) (fun a ↦ ω ![a]) x y := by
  rw [ceDiff_apply L hskew ω ![x, y]]
  dsimp only [ceDiffFun, ceDiff₁_apply]
  have hIci : Finset.Ici (0 : Fin 1) = {0} := by ext a; fin_cases a; rfl
  have h0 : (Fin.removeNth 0 ![x, y] : Fin 1 → QuatVec ι) = ![y] := by ext i : 1; fin_cases i; rfl
  have h1 : (Fin.removeNth 1 ![x, y] : Fin 1 → QuatVec ι) = ![x] := by ext i : 1; fin_cases i; rfl
  have h2 : Matrix.vecCons (L x y) (Fin.removeNth 0 ![y]) = ![L x y] := by
    ext i : 1; fin_cases i; rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_one, hIci, Finset.sum_singleton]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one, add_zero, one_smul,
    neg_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.castSucc_zero,
    show (0 : Fin 1).succ = 1 from rfl]
  rw [h0, h1, h2]; abel

private theorem sum_fin2_Ici {M : Type*} [AddCommMonoid M] (f : Fin 2 → Fin 2 → M) :
    (∑ i : Fin 2, ∑ j ≥ i, f i j) = f 0 0 + f 0 1 + f 1 1 := by
  have h0 : Finset.Ici (0 : Fin 2) = {0, 1} := by ext x; fin_cases x <;> simp
  have h1 : Finset.Ici (1 : Fin 2) = {1} := by ext x; fin_cases x <;> simp
  rw [Fin.sum_univ_two, h0, h1, Finset.sum_pair (by decide), Finset.sum_singleton, add_assoc]

theorem ceDiff_two_apply [Fintype ι]
    (L : QuatVec ι →L[ℝ] QuatVec ι →L[ℝ] QuatVec ι) (hskew : ∀ x y, L y x = -L x y)
    (ω : QuatVec ι [⋀^Fin 2]→L[ℝ] QuatVec ι) (x y z : QuatVec ι) :
    ceDiff L ω ![x, y, z] = ceDiff₂ (fun a b ↦ L a b) (fun a b ↦ ω ![a, b]) x y z := by
  rw [ceDiff_apply L hskew ω ![x, y, z]]
  dsimp only [ceDiffFun, ceDiff₂_apply]
  have r0 : (Fin.removeNth 0 ![x, y, z] : Fin 2 → QuatVec ι) = ![y, z] := by
    ext i : 1; fin_cases i <;> rfl
  have r1 : (Fin.removeNth 1 ![x, y, z] : Fin 2 → QuatVec ι) = ![x, z] := by
    ext i : 1; fin_cases i <;> rfl
  have r2 : (Fin.removeNth 2 ![x, y, z] : Fin 2 → QuatVec ι) = ![x, y] := by
    ext i : 1; fin_cases i <;> rfl
  have r00 : Matrix.vecCons (L x y) (Fin.removeNth 0 ![y, z]) = ![L x y, z] := by
    ext i : 1; fin_cases i <;> rfl
  have r01 : Matrix.vecCons (L x z) (Fin.removeNth 1 ![y, z]) = ![L x z, y] := by
    ext i : 1; fin_cases i <;> rfl
  have r11 : Matrix.vecCons (L y z) (Fin.removeNth 1 ![x, z]) = ![L y z, x] := by
    ext i : 1; fin_cases i <;> rfl
  rw [Fin.sum_univ_three, sum_fin2_Ici]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, add_zero,
    zero_add, show (1 : ℕ) + 1 = 2 from rfl, even_two, Even.neg_pow, one_pow, one_smul, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, show (![x, y, z] : Fin 3 → QuatVec ι) 2 = z from rfl,
    Fin.castSucc_zero, Fin.castSucc_one, show (0 : Fin 2).succ = 1 from rfl,
    show (1 : Fin 2).succ = 2 from rfl]
  rw [r0, r1, r2, r00, r01, r11]; abel

end ChevalleyEilenberg

section LocalizedNormBridge

variable {ι : Type*}

private theorem exists_unit_quatVec [Fintype ι] [Nonempty ι] : ∃ u : QuatVec ι, ‖u‖ = 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨WithLp.toLp 2 (Pi.single i₀ (1 : ℍ)), ?_⟩
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ i : ι, ‖(Pi.single i₀ (1 : ℍ) : ι → ℍ) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro hi; exact (hi (Finset.mem_univ i₀)).elim
  simpa using hsum

private theorem half_div_norm_smul_mem_ball [Fintype ι] {ε : ℝ} (hε : 0 < ε)
    {w : QuatVec ι} (hw : w ≠ 0) :
    ((ε / 2) / ‖w‖) • w ∈ Metric.ball (0 : QuatVec ι) ε ∧
      ((ε / 2) / ‖w‖) • w ≠ 0 ∧ ‖((ε / 2) / ‖w‖) • w‖ = ε / 2 := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hc_pos : 0 < (ε / 2) / ‖w‖ := div_pos (half_pos hε) hw_pos
  have hnorm : ‖((ε / 2) / ‖w‖) • w‖ = ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hw_pos.ne']
  exact ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact half_lt_self hε,
    fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith, hnorm⟩

private theorem localizedCochainSet_nonempty {k : ℕ} [Fintype ι] [Nonempty ι]
    {ε : ℝ} (hε : 0 < ε) (ω : (Fin k → QuatVec ι) → QuatVec ι) :
    {r : ℝ | ∃ x : Fin k → QuatVec ι,
      (∀ i, x i ∈ Metric.ball 0 ε ∧ x i ≠ 0) ∧ r = ‖ω x‖ / ∏ i, ‖x i‖}.Nonempty := by
  obtain ⟨u, hu⟩ := exists_unit_quatVec (ι := ι)
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  obtain ⟨hv_mem, hv_ne, _⟩ := half_div_norm_smul_mem_ball hε hu_ne
  set v : QuatVec ι := ((ε / 2) / ‖u‖) • u
  exact ⟨‖ω (fun _ ↦ v)‖ / ∏ _ : Fin k, ‖v‖, fun _ ↦ v, fun _ ↦ ⟨hv_mem, hv_ne⟩, rfl⟩

theorem localizedCochainNorm_nonneg {k : ℕ} [Fintype ι] [Nonempty ι]
    {ε : ℝ} (hε : 0 < ε) (ω : (Fin k → QuatVec ι) → QuatVec ι) :
    0 ≤ localizedCochainNorm ε ω := by
  rw [localizedCochainNorm_def]; obtain ⟨_, x, hx, rfl⟩ := localizedCochainSet_nonempty hε ω
  by_cases hbdd : BddAbove {r : ℝ | ∃ x : Fin k → QuatVec ι,
      (∀ i, x i ∈ Metric.ball 0 ε ∧ x i ≠ 0) ∧ r = ‖ω x‖ / ∏ i, ‖x i‖}
  · exact le_trans (by positivity) (le_csSup hbdd ⟨x, hx, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

theorem localizedCochainNorm_le_of_bound {k : ℕ} [Fintype ι] [Nonempty ι]
    {ε C : ℝ} (hε : 0 < ε) (ω : (Fin k → QuatVec ι) → QuatVec ι)
    (hbound : ∀ x : Fin k → QuatVec ι,
      (∀ i, x i ∈ Metric.ball 0 ε ∧ x i ≠ 0) → ‖ω x‖ ≤ C * ∏ i, ‖x i‖) :
    localizedCochainNorm ε ω ≤ C := by
  rw [localizedCochainNorm_def]; refine csSup_le (localizedCochainSet_nonempty hε ω) ?_
  rintro r ⟨x, hx, rfl⟩
  exact (div_le_iff₀ (Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hx i).2)).mpr (hbound x hx)

/-- For any $\varepsilon > 0$ and nonempty finite index type $\iota$, the localized cochain norm
$\|\omega\|_\varepsilon$ on $B(0, \varepsilon)^k$ coincides with the operator norm $\|\omega\|$
for every continuous alternating $k$-cochain $\omega$. -/
theorem localizedCochainNorm_eq_opNorm {k : ℕ} [Fintype ι] [Nonempty ι]
    {ε : ℝ} (hε : 0 < ε) (ω : QuatVec ι [⋀^Fin k]→L[ℝ] QuatVec ι) :
    localizedCochainNorm ε ω = ‖ω‖ := by
  refine le_antisymm (localizedCochainNorm_le_of_bound hε ω fun x _ ↦ ω.le_opNorm x) ?_
  refine ContinuousAlternatingMap.opNorm_le_bound ω (localizedCochainNorm_nonneg hε ω) fun m ↦ ?_
  by_cases hm : ∃ i : Fin k, m i = 0
  · obtain ⟨i, hi⟩ := hm; rw [ω.map_coord_zero i hi, norm_zero]
    exact mul_nonneg (localizedCochainNorm_nonneg hε ω)
      (Finset.prod_nonneg fun j _ ↦ norm_nonneg (m j))
  · push Not at hm
    set c : Fin k → ℝ := fun i ↦ (ε / 2) / ‖m i‖
    have hc_pos : ∀ i, 0 < c i := fun i ↦ div_pos (half_pos hε) (norm_pos_iff.mpr (hm i))
    set x : Fin k → QuatVec ι := fun i ↦ c i • m i
    have hx : ∀ i, x i ∈ Metric.ball (0 : QuatVec ι) ε ∧ x i ≠ 0 := fun i ↦
      ⟨(half_div_norm_smul_mem_ball hε (hm i)).1, (half_div_norm_smul_mem_ball hε (hm i)).2.1⟩
    have hbdd : BddAbove {r : ℝ | ∃ y : Fin k → QuatVec ι,
        (∀ i, y i ∈ Metric.ball 0 ε ∧ y i ≠ 0) ∧ r = ‖ω y‖ / ∏ i, ‖y i‖} :=
      ⟨‖ω‖, fun r ⟨y, _, hr⟩ ↦ hr ▸ ω.ratio_le_opNorm y⟩
    have hmem : ‖ω x‖ / ∏ i, ‖x i‖ ≤ localizedCochainNorm ε ω :=
      localizedCochainNorm_def ε ω ▸ le_csSup hbdd ⟨x, hx, rfl⟩
    have hle := (div_le_iff₀ (Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hx i).2)).mp hmem
    have hωx : ω x = (∏ i, c i) • ω m := ω.toContinuousMultilinearMap.map_smul_univ c m
    have hprodc_pos : 0 < ∏ i : Fin k, c i := Finset.prod_pos fun i _ ↦ hc_pos i
    rw [hωx, norm_smul, Real.norm_of_nonneg hprodc_pos.le] at hle
    have hprodx_eq : ∏ i : Fin k, ‖x i‖ = (∏ i, c i) * ∏ i, ‖m i‖ := by
      simp_rw [x, norm_smul, Real.norm_of_nonneg (hc_pos _).le, Finset.prod_mul_distrib]
    rw [hprodx_eq] at hle
    exact le_of_mul_le_mul_left (hle.trans_eq (by ring)) hprodc_pos

theorem norm_bilinear_le_localizedCochainNorm [Fintype ι]
    {Ω : QuatVec ι → QuatVec ι → QuatVec ι} (hΩ : IsRBilinear Ω) {ε : ℝ} (hε : 0 < ε)
    (hbdd : BddAbove {r : ℝ | ∃ v : Fin 2 → QuatVec ι,
      (∀ i, v i ∈ Metric.ball 0 ε ∧ v i ≠ 0) ∧ r = ‖Ω (v 0) (v 1)‖ / ∏ i, ‖v i‖})
    (x y : QuatVec ι) :
    ‖Ω x y‖ ≤ localizedCochainNorm ε (fun v : Fin 2 → QuatVec ι ↦ Ω (v 0) (v 1)) * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · subst hx; simp [hΩ.zero_left]
  by_cases hy : y = 0
  · subst hy; simp [hΩ.zero_right]
  have hc₁ : 0 < (ε / 2) / ‖x‖ := div_pos (half_pos hε) (norm_pos_iff.mpr hx)
  have hc₂ : 0 < (ε / 2) / ‖y‖ := div_pos (half_pos hε) (norm_pos_iff.mpr hy)
  set c₁ : ℝ := (ε / 2) / ‖x‖
  set c₂ : ℝ := (ε / 2) / ‖y‖
  set v : Fin 2 → QuatVec ι := ![c₁ • x, c₂ • y]
  have hv : ∀ i : Fin 2, v i ∈ Metric.ball (0 : QuatVec ι) ε ∧ v i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact ⟨(half_div_norm_smul_mem_ball hε hx).1, (half_div_norm_smul_mem_ball hε hx).2.1⟩
    · exact ⟨(half_div_norm_smul_mem_ball hε hy).1, (half_div_norm_smul_mem_ball hε hy).2.1⟩
  have hmem : ‖Ω (v 0) (v 1)‖ / ∏ i, ‖v i‖ ≤
      localizedCochainNorm ε (fun w : Fin 2 → QuatVec ι ↦ Ω (w 0) (w 1)) :=
    localizedCochainNorm_def ε (fun w : Fin 2 → QuatVec ι ↦ Ω (w 0) (w 1)) ▸
      le_csSup hbdd ⟨v, hv, rfl⟩
  have hle := (div_le_iff₀ (Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hv i).2)).mp hmem
  have hv0 : v 0 = c₁ • x := rfl
  have hv1 : v 1 = c₂ • y := rfl
  rw [hv0, hv1, hΩ.smul_left, hΩ.smul_right, norm_smul, norm_smul, Real.norm_of_nonneg hc₁.le,
    Real.norm_of_nonneg hc₂.le, Fin.prod_univ_two, hv0, hv1, norm_smul, norm_smul,
    Real.norm_of_nonneg hc₁.le, Real.norm_of_nonneg hc₂.le] at hle
  exact le_of_mul_le_mul_left ((hle.trans_eq' (by ring)).trans_eq (by ring)) (mul_pos hc₁ hc₂)

theorem localizedCochainNorm_bilinear_le_of_bound [Fintype ι] [Nonempty ι]
    {Ω : QuatVec ι → QuatVec ι → QuatVec ι} {ε C : ℝ} (hε : 0 < ε)
    (hbound : ∀ x ∈ Metric.ball (0 : QuatVec ι) ε,
      ∀ y ∈ Metric.ball (0 : QuatVec ι) ε, ‖Ω x y‖ ≤ C * ‖x‖ * ‖y‖) :
    localizedCochainNorm ε (fun v : Fin 2 → QuatVec ι ↦ Ω (v 0) (v 1)) ≤ C := by
  refine localizedCochainNorm_le_of_bound hε _ fun v hv ↦ ?_
  rw [Fin.prod_univ_two, ← mul_assoc]; exact hbound (v 0) (hv 0).1 (v 1) (hv 1).1

end LocalizedNormBridge

section CoboundaryAndCurvature

variable {ι : Type*}

/-- Exact coboundary identity for the bracket itself:
`ceDiff₂ L L x y z = (2 : ℝ) • jacobiator L x y z`. -/
theorem ceDiff₂_self_eq_two_smul_jacobiator {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hskew : ∀ a b, L b a = -L a b) (x y z : QuatVec ι) :
    ceDiff₂ L L x y z = (2 : ℝ) • jacobiator L x y z := by
  simp only [ceDiff₂_apply, jacobiator_apply, two_smul]
  have h1 : L y (L x z) = -L y (L z x) := by conv_lhs => rw [hskew z x, hL.neg_right]
  have h2 : L (L x y) z = -L z (L x y) := hskew z (L x y)
  have h3 : L (L x z) y = L y (L z x) := by
    rw [hskew y (L x z)]; conv_lhs => rw [hskew z x, hL.neg_right, neg_neg]
  have h4 : L (L y z) x = -L x (L y z) := hskew x (L y z)
  rw [h1, h2, h3, h4]; abel

/-- Sharp coboundary representation of the Jacobiator:
`ceDiff₂ L ((1 / 2 : ℝ) • L) x y z = jacobiator L x y z`. -/
theorem ceDiff₂_half_self_eq_jacobiator {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hskew : ∀ a b, L b a = -L a b) (x y z : QuatVec ι) :
    ceDiff₂ L (fun a b ↦ (1 / 2 : ℝ) • L a b) x y z = jacobiator L x y z := by
  have h : ceDiff₂ L (fun a b ↦ (1 / 2 : ℝ) • L a b) x y z = (1 / 2 : ℝ) • ceDiff₂ L L x y z := by
    simp only [ceDiff₂_apply, hL.smul_right]; module
  rw [h, ceDiff₂_self_eq_two_smul_jacobiator hL hskew, smul_smul]; norm_num

/-- Exact curvature identity for $d^2 = d \circ d$ on $1$-cochains:
`(d² ω)(x, y, z) = J(ω x, y, z) + J(x, ω y, z) + J(x, y, ω z) - ω(J(x, y, z))`. -/
theorem ceDiff₂_ceDiff₁ {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hskew : ∀ a b, L b a = -L a b)
    (ω : QuatVec ι →ₗ[ℝ] QuatVec ι) (x y z : QuatVec ι) :
    ceDiff₂ L (ceDiff₁ L ω) x y z =
      jacobiator L (ω x) y z + jacobiator L x (ω y) z +
        jacobiator L x y (ω z) - ω (jacobiator L x y z) := by
  simp only [ceDiff₂_apply, ceDiff₁_apply, jacobiator_apply]
  rw [hL.sub_right, hL.sub_right, hL.sub_right, hL.sub_right, hL.sub_right, hL.sub_right,
    ω.map_add, ω.map_add]
  have flipR : ∀ a b c, L a (L c b) = -L a (L b c) := fun a b c ↦ by rw [hskew b c, hL.neg_right]
  rw [hskew (ω z) (L x y), hskew (ω y) (L x z), hskew (ω x) (L y z), hskew z (L x y),
    hskew y (L x z), hskew x (L y z), flipR y (ω z) x, flipR x (ω y) z, flipR z (ω x) y,
    flipR (ω y) x z, flipR y x z]
  simp only [map_neg]; abel

/-- Specialization of `ceDiff₂_ceDiff₁` to $\omega = \mathrm{id}$:
`ceDiff₂ L (ceDiff₁ L id) x y z = (2 : ℝ) • jacobiator L x y z`. -/
theorem ceDiff₂_ceDiff₁_id {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hskew : ∀ a b, L b a = -L a b) (x y z : QuatVec ι) :
    ceDiff₂ L (ceDiff₁ L id) x y z = (2 : ℝ) • jacobiator L x y z := by
  have h := ceDiff₂_ceDiff₁ hL hskew LinearMap.id x y z
  change ceDiff₂ L (ceDiff₁ L id) x y z =
    jacobiator L x y z + jacobiator L x y z + jacobiator L x y z - jacobiator L x y z at h
  rw [h, two_smul]; abel

/-- Sharp characterization of $d^2 = 0$: for any $\mathbb{R}$-bilinear skew-symmetric bracket
$L$, $d^2 \omega = 0$ for all linear $1$-cochains $\omega$ if and only if $L$ satisfies the
Jacobi identity identically (`jacobiator L = 0`). -/
theorem ceDiff₂_ceDiff₁_eq_zero_iff {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hskew : ∀ a b, L b a = -L a b) :
    (∀ (ω : QuatVec ι →ₗ[ℝ] QuatVec ι) (x y z : QuatVec ι),
      ceDiff₂ L (ceDiff₁ L ω) x y z = 0) ↔ jacobiator L = 0 := by
  constructor
  · intro h; ext x y z : 3
    have hid := h LinearMap.id x y z
    change ceDiff₂ L (ceDiff₁ L id) x y z = 0 at hid
    rw [ceDiff₂_ceDiff₁_id hL hskew] at hid
    exact (smul_eq_zero.mp hid).resolve_left two_ne_zero
  · intro hjac ω x y z; rw [ceDiff₂_ceDiff₁ hL hskew ω x y z, hjac]; simp

/-- Perturbation expansion of the Jacobiator for skew-symmetric $\mathbb{R}$-bilinear brackets:
$\mathcal{J}_{L_0 + \Omega}(x, y, z) = \mathcal{J}_{L_0}(x, y, z) +
(d_{L_0}\Omega)(x, y, z) + \mathcal{J}_\Omega(x, y, z)$. -/
theorem jacobiator_add_of_skew {L₀ Ω : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL₀ : IsRBilinear L₀) (hΩ : IsRBilinear Ω)
    (hL₀_skew : ∀ a b, L₀ b a = -L₀ a b) (hΩ_skew : ∀ a b, Ω b a = -Ω a b)
    (x y z : QuatVec ι) :
    jacobiator (fun a b ↦ L₀ a b + Ω a b) x y z =
      jacobiator L₀ x y z + ceDiff₂ L₀ Ω x y z + jacobiator Ω x y z := by
  simp only [jacobiator_apply, ceDiff₂_apply, hL₀.add_right, hΩ.add_right]
  have h1 : Ω x (L₀ y z) = -Ω (L₀ y z) x := hΩ_skew (L₀ y z) x
  have h2 : Ω y (L₀ z x) = Ω (L₀ x z) y := by
    rw [hΩ_skew (L₀ z x) y]; conv_lhs => rw [hL₀_skew x z, hΩ.neg_left, neg_neg]
  have h3 : Ω z (L₀ x y) = -Ω (L₀ x y) z := hΩ_skew (L₀ x y) z
  have h4 : L₀ y (Ω z x) = -L₀ y (Ω x z) := by conv_lhs => rw [hΩ_skew x z, hL₀.neg_right]
  rw [h1, h2, h3, h4]; abel

end CoboundaryAndCurvature

section TestBracketAndCounterexamples

open scoped RealInnerProductSpace

variable {ι : Type*}

/-- Explicit quaternionic test bracket on $\mathbb{H}^1$:
$L_{\mathrm{test}}(x, y) := \tfrac{1}{10}(\bar{x}_0 y_0 - \bar{y}_0 x_0)$. -/
noncomputable def testBracket (x y : QuatVec (Fin 1)) : QuatVec (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (1 / 10 : ℝ) • (star (x 0) * y 0 - star (y 0) * x 0)

theorem testBracket_def (x y : QuatVec (Fin 1)) :
    testBracket x y =
      WithLp.toLp 2 fun _ ↦ (1 / 10 : ℝ) • (star (x 0) * y 0 - star (y 0) * x 0) := rfl

@[simp]
theorem testBracket_apply (x y : QuatVec (Fin 1)) :
    testBracket x y 0 = (1 / 10 : ℝ) • (star (x 0) * y 0 - star (y 0) * x 0) := rfl

private theorem norm_quatVec_finOne (x : QuatVec (Fin 1)) :
    ‖x‖ = ‖x 0‖ := by rw [PiLp.norm_eq_of_L2]; simp

private def unitQuatVec (q : ℍ) : QuatVec (Fin 1) := WithLp.toLp 2 fun _ ↦ q

@[simp]
private theorem unitQuatVec_apply (q : ℍ) : unitQuatVec q 0 = q := rfl

private theorem norm_unitQuatVec (q : ℍ) :
    ‖unitQuatVec q‖ = ‖q‖ := by rw [norm_quatVec_finOne, unitQuatVec_apply]

private def quatI : ℍ := ⟨0, 1, 0, 0⟩
private def quatJ : ℍ := ⟨0, 0, 1, 0⟩
private def quatK : ℍ := ⟨0, 0, 0, 1⟩

private theorem norm_quat_unit {q : ℍ} (hq : q.normSq = 1) : ‖q‖ = 1 := by
  have hsq : ‖q‖ ^ 2 = 1 := by rw [sq, ← Quaternion.normSq_eq_norm_mul_self, hq]
  nlinarith [norm_nonneg q]

private theorem norm_quatI : ‖quatI‖ = 1 := norm_quat_unit (by simp [quatI, Quaternion.normSq_def'])
private theorem norm_quatJ : ‖quatJ‖ = 1 := norm_quat_unit (by simp [quatJ, Quaternion.normSq_def'])
private theorem norm_quatK : ‖quatK‖ = 1 := norm_quat_unit (by simp [quatK, Quaternion.normSq_def'])

private theorem norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)

private theorem scaled_mem_ball_of_le [Fintype ι] (ε t : ℝ) (ht : 0 < t)
    (w : QuatVec ι) (hle : t ≤ ε / (2 * (‖w‖ + 1))) :
    t • w ∈ Metric.ball (0 : QuatVec ι) ε := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
  have hε : 0 < ε := by
    by_contra hle0; push Not at hle0
    exact absurd (hle.trans (div_nonpos_of_nonpos_of_nonneg hle0 (by positivity))) ht.not_ge
  have h1 := mul_le_mul_of_nonneg_right hle (norm_nonneg w)
  have h2 : ε / (2 * (‖w‖ + 1)) * ‖w‖ ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  linarith

theorem testBracket_bilinear : IsRBilinear testBracket :=
  ⟨fun x₁ x₂ y ↦ by ext i : 1; fin_cases i; ext <;> simp [testBracket] <;> ring,
   fun c x y ↦ by ext i : 1; fin_cases i; ext <;> simp [testBracket] <;> ring,
   fun x y₁ y₂ ↦ by ext i : 1; fin_cases i; ext <;> simp [testBracket] <;> ring,
   fun c x y ↦ by ext i : 1; fin_cases i; ext <;> simp [testBracket] <;> ring⟩

theorem testBracket_skew (x y : QuatVec (Fin 1)) : testBracket y x = -testBracket x y := by
  ext i : 1; fin_cases i; ext <;> simp [testBracket] <;> ring

theorem testBracket_homog (t : ℝ) (x y : QuatVec (Fin 1)) :
    testBracket (t • x) (t • y) = t ^ 2 • testBracket x y := by
  rw [testBracket_bilinear.smul_left, testBracket_bilinear.smul_right, smul_smul, sq]

theorem testBracket_bilinear_bound (x y : QuatVec (Fin 1)) :
    ‖testBracket x y‖ ≤ (1 / 5 : ℝ) * ‖x‖ * ‖y‖ := by
  rw [norm_quatVec_finOne (testBracket x y), testBracket_apply,
    norm_quatVec_finOne x, norm_quatVec_finOne y, norm_smul, Real.norm_of_nonneg (by positivity)]
  have htri := norm_sub_le (star (x 0) * y 0) (star (y 0) * x 0)
  rw [norm_mul, norm_mul, Quaternion.norm_star, Quaternion.norm_star] at htri; linarith

private def rawQuatBracket (a b : ℍ) : ℍ := star a * b - star b * a

private def rawQuatJac (a b c : ℍ) : ℍ :=
  rawQuatBracket a (rawQuatBracket b c) + rawQuatBracket b (rawQuatBracket c a) +
    rawQuatBracket c (rawQuatBracket a b)

private theorem rawQuatJac_add_mid (a b₁ b₂ c : ℍ) :
    rawQuatJac a (b₁ + b₂) c = rawQuatJac a b₁ c + rawQuatJac a b₂ c := by
  ext <;> simp [rawQuatJac, rawQuatBracket] <;> ring

private theorem rawQuatJac_smul_mid (r : ℝ) (a b c : ℍ) :
    rawQuatJac a (r • b) c = r • rawQuatJac a b c := by
  ext <;> simp [rawQuatJac, rawQuatBracket] <;> ring

private theorem rawQuatJac_add_right (a b c₁ c₂ : ℍ) :
    rawQuatJac a b (c₁ + c₂) = rawQuatJac a b c₁ + rawQuatJac a b c₂ := by
  ext <;> simp [rawQuatJac, rawQuatBracket] <;> ring

private theorem rawQuatJac_smul_right (r : ℝ) (a b c : ℍ) :
    rawQuatJac a b (r • c) = r • rawQuatJac a b c := by
  ext <;> simp [rawQuatJac, rawQuatBracket] <;> ring

private theorem rawQuatJac_self_left (a c : ℍ) :
    rawQuatJac a a c = 0 := by ext <;> simp [rawQuatJac, rawQuatBracket] <;> ring

private theorem rawQuatJac_self_right (a c : ℍ) :
    rawQuatJac a c c = 0 := by ext <;> simp [rawQuatJac, rawQuatBracket] <;> ring

private theorem rawQuatJac_self_mid (a c : ℍ) :
    rawQuatJac a c a = 0 := by ext <;> simp [rawQuatJac, rawQuatBracket] <;> ring

private theorem rawQuatJac_normSq_of_orthog (a b c : ℍ)
    (hab : a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK = 0)
    (hbc : b.re * c.re + b.imI * c.imI + b.imJ * c.imJ + b.imK * c.imK = 0)
    (hca : c.re * a.re + c.imI * a.imI + c.imJ * a.imJ + c.imK * a.imK = 0) :
    (rawQuatJac a b c).normSq ≤ 16 * a.normSq * b.normSq * c.normSq := by
  let d : ℍ → ℍ → ℝ := fun u v ↦ u.re * v.re + u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK
  let M₀ : ℝ := a.imI * (b.imJ * c.imK - b.imK * c.imJ) +
    b.imI * (c.imJ * a.imK - c.imK * a.imJ) + c.imI * (a.imJ * b.imK - a.imK * b.imJ)
  let M₁ : ℝ := a.re * (b.imJ * c.imK - b.imK * c.imJ) +
    b.re * (c.imJ * a.imK - c.imK * a.imJ) + c.re * (a.imJ * b.imK - a.imK * b.imJ)
  let M₂ : ℝ := a.re * (b.imK * c.imI - b.imI * c.imK) +
    b.re * (c.imK * a.imI - c.imI * a.imK) + c.re * (a.imK * b.imI - a.imI * b.imK)
  let M₃ : ℝ := a.re * (b.imI * c.imJ - b.imJ * c.imI) +
    b.re * (c.imI * a.imJ - c.imJ * a.imI) + c.re * (a.imI * b.imJ - a.imJ * b.imI)
  have hjac : (rawQuatJac a b c).normSq = 16 * (M₁ ^ 2 + M₂ ^ 2 + M₃ ^ 2) := by
    simp [rawQuatJac, rawQuatBracket, Quaternion.normSq_def', M₁, M₂, M₃]; ring
  have hpoly : M₀ ^ 2 + M₁ ^ 2 + M₂ ^ 2 + M₃ ^ 2 =
      a.normSq * b.normSq * c.normSq + 2 * d a b * d b c * d c a -
        a.normSq * d b c ^ 2 - b.normSq * d c a ^ 2 - c.normSq * d a b ^ 2 := by
    simp [Quaternion.normSq_def', d, M₀, M₁, M₂, M₃]; ring
  rw [show d a b = 0 from hab, show d b c = 0 from hbc, show d c a = 0 from hca] at hpoly
  nlinarith [sq_nonneg M₀]

private theorem norm_sub_proj_le (u v : ℍ) (hu : u ≠ 0) :
    ‖v - (⟪u, v⟫ / ‖u‖ ^ 2) • u‖ ≤ ‖v‖ := by
  have hu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hsq : ‖v - (⟪u, v⟫ / ‖u‖ ^ 2) • u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hcomm : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm _ _
    rw [norm_sub_sq_real, inner_smul_right, hcomm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hmul : (⟪u, v⟫ / ‖u‖ ^ 2) ^ 2 * ‖u‖ ^ 2 = (⟪u, v⟫ / ‖u‖ ^ 2) * ⟪u, v⟫ := by field_simp
    nlinarith [sq_nonneg (⟪u, v⟫ / ‖u‖ ^ 2), hu_sq]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg v)).2

private theorem norm_rawQuatJac_le (a b c : ℍ) : ‖rawQuatJac a b c‖ ≤ 4 * ‖a‖ * ‖b‖ * ‖c‖ := by
  by_cases ha : a = 0
  · subst ha; have h0 : rawQuatJac 0 b c = 0 := by ext <;> simp [rawQuatJac, rawQuatBracket]
    rw [h0, norm_zero]; positivity
  have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  set c₁ : ℝ := ⟪a, b⟫ / ‖a‖ ^ 2
  set b' : ℍ := b - c₁ • a
  have hb'_jac : rawQuatJac a b' c = rawQuatJac a b c := by
    rw [show b' = b + (-c₁) • a by simp [b', sub_eq_add_neg, neg_smul],
      rawQuatJac_add_mid, rawQuatJac_smul_mid, rawQuatJac_self_left, smul_zero, add_zero]
  have hab' : ⟪a, b'⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_mul_norm, ← sq,
      div_mul_cancel₀ _ ha_sq.ne', sub_self]
  have hb'_norm : ‖b'‖ ≤ ‖b‖ := norm_sub_proj_le a b ha
  by_cases hb' : b' = 0
  · rw [← hb'_jac, hb']
    have h0 : rawQuatJac a 0 c = 0 := by ext <;> simp [rawQuatJac, rawQuatBracket]
    rw [h0, norm_zero]; positivity
  have hb'_sq : 0 < ‖b'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb')
  set c₂ : ℝ := ⟪a, c⟫ / ‖a‖ ^ 2
  set c₃ : ℝ := ⟪b', c⟫ / ‖b'‖ ^ 2
  set c' : ℍ := c - c₂ • a - c₃ • b'
  have hc'_jac : rawQuatJac a b' c' = rawQuatJac a b c := by
    rw [show c' = (c + (-c₂) • a) + (-c₃) • b' by simp [c', sub_eq_add_neg, neg_smul],
      rawQuatJac_add_right, rawQuatJac_smul_right, rawQuatJac_self_right, smul_zero, add_zero,
      rawQuatJac_add_right, rawQuatJac_smul_right, rawQuatJac_self_mid, smul_zero, add_zero,
      hb'_jac]
  have hac' : ⟪a, c'⟫ = 0 := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hab',
      mul_zero, sub_zero, real_inner_self_eq_norm_mul_norm, ← sq,
      div_mul_cancel₀ _ ha_sq.ne', sub_self]
  have hba' : ⟪b', a⟫ = 0 := (real_inner_comm _ _).trans hab'
  have hbc' : ⟪b', c'⟫ = 0 := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hba',
      mul_zero, sub_zero, real_inner_self_eq_norm_mul_norm, ← sq,
      div_mul_cancel₀ _ hb'_sq.ne', sub_self]
  have hc'_norm : ‖c'‖ ≤ ‖c‖ := by
    have hproj : c₃ = ⟪b', c - c₂ • a⟫ / ‖b'‖ ^ 2 := by
      rw [inner_sub_right, inner_smul_right, hba', mul_zero, sub_zero]
    have h2 : ‖c'‖ ≤ ‖c - c₂ • a‖ := by
      dsimp only [c']; rw [hproj]; exact norm_sub_proj_le b' (c - c₂ • a) hb'
    exact h2.trans (norm_sub_proj_le a c ha)
  have hdot : ∀ u v : ℍ, ⟪u, v⟫ = 0 →
      u.re * v.re + u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK = 0 := fun u v huv ↦ by
    rw [Quaternion.inner_def] at huv; simp at huv; linarith
  have horth := rawQuatJac_normSq_of_orthog a b' c'
    (hdot a b' hab') (hdot b' c' hbc') (hdot c' a ((real_inner_comm _ _).trans hac'))
  rw [hc'_jac] at horth
  have hnorm_sq : ∀ q : ℍ, ‖q‖ ^ 2 = q.normSq := fun q ↦ by
    rw [sq, Quaternion.normSq_eq_norm_mul_self]
  have hsq' : ‖rawQuatJac a b c‖ ^ 2 ≤ (4 * ‖a‖ * ‖b'‖ * ‖c'‖) ^ 2 := by
    rw [hnorm_sq, show (4 * ‖a‖ * ‖b'‖ * ‖c'‖) ^ 2 = 16 * ‖a‖ ^ 2 * ‖b'‖ ^ 2 * ‖c'‖ ^ 2 by ring,
      hnorm_sq, hnorm_sq, hnorm_sq]
    exact horth
  exact ((abs_le_of_sq_le_sq' hsq' (by positivity)).2).trans (by gcongr)

theorem testBracket_jacobiator_bound (x y z : QuatVec (Fin 1)) :
    ‖jacobiator testBracket x y z‖ ≤ 6 * (1 / 150 : ℝ) * ‖x‖ * ‖y‖ * ‖z‖ := by
  have h0 : jacobiator testBracket x y z 0 = (1 / 100 : ℝ) • rawQuatJac (x 0) (y 0) (z 0) := by
    ext <;> simp [jacobiator_apply, testBracket_apply, rawQuatJac, rawQuatBracket] <;> ring
  rw [norm_quatVec_finOne (jacobiator testBracket x y z), h0,
    norm_quatVec_finOne x, norm_quatVec_finOne y, norm_quatVec_finOne z,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have hraw := norm_rawQuatJac_le (x 0) (y 0) (z 0); linarith

/-- The test bracket $L_{\mathrm{test}}$ on $\mathbb{H}^1$ satisfies
`IsTimeIndepQuasiLieBracket` with $(A, C_1, C_2, \varepsilon_0) = (1/5, 0, 1/150, 1/2)$. -/
theorem testBracket_isTimeIndepQuasiLieBracket :
    IsTimeIndepQuasiLieBracket testBracket (1 / 5) 0 (1 / 150) (1 / 2) :=
  ⟨testBracket_bilinear, by norm_num, by norm_num, le_rfl, by norm_num,
   fun x _ y _ ↦ testBracket_bilinear_bound x y,
   fun x y ↦ by simp [testBracket_skew x y], testBracket_jacobiator_bound⟩

theorem testBracket_isQuasiLieBracket :
    IsQuasiLieBracket (fun x y _ ↦ testBracket x y) (1 / 150) :=
  ⟨by norm_num, fun _ _ ↦ testBracket_bilinear, fun _ _ ↦ testBracket_skew,
   fun _ _ ↦ testBracket_jacobiator_bound⟩

private theorem testBracket_jacobiator_witness :
    jacobiator testBracket (unitQuatVec 1) (unitQuatVec quatI) (unitQuatVec quatJ) =
      unitQuatVec ((1 / 25 : ℝ) • quatK) := by
  ext idx : 1; fin_cases idx
  simp only [jacobiator_apply, PiLp.add_apply, quatI, quatJ, quatK]; ext <;> norm_num

/-- Counterexample disproving $d^2 = 0$ in the Chevalley--Eilenberg complex of a quasi-Lie
bracket without the Jacobi identity: `testBracket` is $\mathbb{R}$-bilinear, exact
antisymmetric ($C_1 = 0$), and homogeneous of degree $2$, yet `ceDiff₂ L (ceDiff₁ L id) ≠ 0`. -/
theorem exists_quasiLieBracket_ceDiff₂_ceDiff₁_ne_zero :
    ∃ (L : QuatVec (Fin 1) → QuatVec (Fin 1) → QuatVec (Fin 1)),
      IsTimeIndepQuasiLieBracket L (1 / 5) 0 (1 / 150) (1 / 2) ∧
      (∀ x y, L y x = -L x y) ∧
      (∀ (t : ℝ) x y, L (t • x) (t • y) = t ^ 2 • L x y) ∧
      ceDiff₂ L (ceDiff₁ L id) ≠ 0 := by
  refine ⟨testBracket, testBracket_isTimeIndepQuasiLieBracket,
    testBracket_skew, testBracket_homog, fun h0 ↦ ?_⟩
  have heval : ceDiff₂ testBracket (ceDiff₁ testBracket id)
      (unitQuatVec 1) (unitQuatVec quatI) (unitQuatVec quatJ) = 0 := by rw [h0]; rfl
  rw [ceDiff₂_ceDiff₁_id testBracket_bilinear testBracket_skew,
    testBracket_jacobiator_witness] at heval
  have hcoord : ((2 : ℝ) • unitQuatVec ((1 / 25 : ℝ) • quatK)) 0 = 0 := by rw [heval]; rfl
  simp only [PiLp.smul_apply, unitQuatVec_apply] at hcoord
  have hk : (2 : ℝ) * ((1 / 25 : ℝ) * 1) = 0 := congr_arg (fun q : ℍ ↦ q.imK) hcoord
  norm_num at hk

/-- Vanishing of the conic subspace $F$ (`rem:cohom_hyp`): any $3$-cochain $\Phi$ that is
$\mathbb{R}$-linear in its third argument and satisfies $\Phi(x, y, z) = \Phi(x, y, x + y)$
vanishes identically. (Sharp repair: `jacobiator L` is nevertheless an exact $2$-coboundary via
`ceDiff₂_half_self_eq_jacobiator`.) -/
theorem conicSubspace_eq_zero (Φ : QuatVec ι → QuatVec ι → QuatVec ι → QuatVec ι)
    (hsmul : ∀ (c : ℝ) x y z, Φ x y (c • z) = c • Φ x y z)
    (hcone : ∀ x y z, Φ x y z = Φ x y (x + y)) (x y z : QuatVec ι) : Φ x y z = 0 := by
  rw [hcone x y z, ← hcone x y 0]; simpa using hsmul 0 x y 0

theorem conicSubspace_eq_zero_on_ball [Fintype ι] {ε : ℝ} (hε : 0 < ε)
    (Φ : QuatVec ι → QuatVec ι → QuatVec ι → QuatVec ι)
    (hsmul : ∀ (c : ℝ) x y z, Φ x y (c • z) = c • Φ x y z)
    (hcone : ∀ x ∈ Metric.ball (0 : QuatVec ι) ε,
      ∀ y ∈ Metric.ball (0 : QuatVec ι) ε,
      ∀ z ∈ Metric.ball (0 : QuatVec ι) ε, Φ x y z = Φ x y (x + y))
    {x y z : QuatVec ι} (hx : x ∈ Metric.ball (0 : QuatVec ι) ε)
    (hy : y ∈ Metric.ball (0 : QuatVec ι) ε) (hz : z ∈ Metric.ball (0 : QuatVec ι) ε) :
    Φ x y z = 0 := by
  rw [hcone x hx y hy z hz, ← hcone x hx y hy 0 (by simpa using hε)]
  simpa using hsmul 0 x y 0

private theorem exists_bound_of_isRBilinear_finOne
    {Ω : QuatVec (Fin 1) → QuatVec (Fin 1) → QuatVec (Fin 1)} (hΩ : IsRBilinear Ω) :
    ∃ C : ℝ, ∀ x y : QuatVec (Fin 1), ‖Ω x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  let e : Fin 4 → QuatVec (Fin 1) :=
    ![unitQuatVec 1, unitQuatVec quatI, unitQuatVec quatJ, unitQuatVec quatK]
  let coeff : QuatVec (Fin 1) → Fin 4 → ℝ := fun x a ↦
    match a with | 0 => (x 0).re | 1 => (x 0).imI | 2 => (x 0).imJ | 3 => (x 0).imK
  have hdecomp : ∀ x : QuatVec (Fin 1), x = ∑ a : Fin 4, coeff x a • e a := fun x ↦ by
    ext idx : 1; fin_cases idx
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, e, coeff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ext <;> simp [quatI, quatJ, quatK]
  have hcoeff_le : ∀ (x : QuatVec (Fin 1)) (a : Fin 4), |coeff x a| ≤ ‖x‖ := fun x a ↦ by
    have hsq : coeff x a ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_quatVec_finOne x, sq (‖x 0‖), ← Quaternion.normSq_eq_norm_mul_self,
        Quaternion.normSq_def']
      fin_cases a <;> nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).imI,
        sq_nonneg (x 0).imJ, sq_nonneg (x 0).imK]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg x))
  refine ⟨∑ a : Fin 4, ∑ b : Fin 4, ‖Ω (e a) (e b)‖, fun x y ↦ ?_⟩
  have hΩxy : Ω x y = ∑ a : Fin 4, ∑ b : Fin 4, (coeff x a * coeff y b) • Ω (e a) (e b) := by
    conv_lhs => rw [hdecomp x, hdecomp y]
    simp only [Fin.sum_univ_four, hΩ.add_left, hΩ.add_right, hΩ.smul_left, hΩ.smul_right,
      smul_smul, mul_comm]
  rw [hΩxy]
  calc
    ‖∑ a : Fin 4, ∑ b : Fin 4, (coeff x a * coeff y b) • Ω (e a) (e b)‖
      ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖(coeff x a * coeff y b) • Ω (e a) (e b)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
    _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖Ω (e a) (e b)‖ * (‖x‖ * ‖y‖) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul (hcoeff_le x a) (hcoeff_le y b)
          (abs_nonneg _) (norm_nonneg x)) (norm_nonneg _)).trans_eq (by ring)
    _ = (∑ a : Fin 4, ∑ b : Fin 4, ‖Ω (e a) (e b)‖) * ‖x‖ * ‖y‖ := by
        simp_rw [← Finset.sum_mul]; rw [mul_assoc]

private theorem trilinear_zero_of_ball [Fintype ι]
    {T : QuatVec ι → QuatVec ι → QuatVec ι → QuatVec ι}
    (h1 : ∀ (c : ℝ) x y z, T (c • x) y z = c • T x y z)
    (h2 : ∀ (c : ℝ) x y z, T x (c • y) z = c • T x y z)
    (h3 : ∀ (c : ℝ) x y z, T x y (c • z) = c • T x y z)
    {ε : ℝ} (hε : 0 < ε)
    (hball : ∀ x ∈ Metric.ball (0 : QuatVec ι) ε,
      ∀ y ∈ Metric.ball (0 : QuatVec ι) ε,
      ∀ z ∈ Metric.ball (0 : QuatVec ι) ε, T x y z = 0)
    (x y z : QuatVec ι) : T x y z = 0 := by
  set r₁ : ℝ := ε / (2 * (‖x‖ + 1))
  set r₂ : ℝ := ε / (2 * (‖y‖ + 1))
  set r₃ : ℝ := ε / (2 * (‖z‖ + 1))
  have hr₁ : 0 < r₁ := div_pos hε (by positivity)
  have hr₂ : 0 < r₂ := div_pos hε (by positivity)
  have hr₃ : 0 < r₃ := div_pos hε (by positivity)
  have hscaled := hball (r₁ • x) (scaled_mem_ball_of_le ε r₁ hr₁ x le_rfl)
    (r₂ • y) (scaled_mem_ball_of_le ε r₂ hr₂ y le_rfl)
    (r₃ • z) (scaled_mem_ball_of_le ε r₃ hr₃ z le_rfl)
  rw [h1, h2, h3, smul_smul, smul_smul, smul_eq_zero] at hscaled
  exact hscaled.resolve_left (mul_ne_zero (mul_ne_zero hr₁.ne' hr₂.ne') hr₃.ne')

private theorem norm_comp_bilinear_left_le [Fintype ι]
    (F G : QuatVec ι → QuatVec ι → QuatVec ι) (a b : ℝ) (ha : 0 ≤ a)
    (hF : ∀ u v, ‖F u v‖ ≤ a * ‖u‖ * ‖v‖) (hG : ∀ u v, ‖G u v‖ ≤ b * ‖u‖ * ‖v‖)
    (x y z : QuatVec ι) : ‖F x (G y z)‖ ≤ a * b * ‖x‖ * ‖y‖ * ‖z‖ :=
  (hF x (G y z)).trans ((mul_le_mul_of_nonneg_left (hG y z)
    (mul_nonneg ha (norm_nonneg x))).trans_eq (by ring))

private theorem norm_comp_bilinear_right_le [Fintype ι]
    (F G : QuatVec ι → QuatVec ι → QuatVec ι) (a b : ℝ) (ha : 0 ≤ a)
    (hF : ∀ u v, ‖F u v‖ ≤ a * ‖u‖ * ‖v‖) (hG : ∀ u v, ‖G u v‖ ≤ b * ‖u‖ * ‖v‖)
    (x y z : QuatVec ι) : ‖F (G x y) z‖ ≤ a * b * ‖x‖ * ‖y‖ * ‖z‖ :=
  (hF (G x y) z).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hG x y) ha) (norm_nonneg z)).trans_eq (by ring))

/-- Counterexample disproving `thm:rigidity` (operator-norm form) on $\mathbb{H}^1$ for
`testBracket`: no $\mathbb{R}$-bilinear map $\Omega$ satisfies both
`localizedCochainNorm ε Ω ≤ 4 * (1 / 150) * ε` (for any $0 < \varepsilon \le 1/2$) and
`jacobiator (testBracket - Ω) x y z = 0` on $B(0, \varepsilon)$. -/
theorem not_exists_bilinear_rigidity_operatorNorm :
    ¬ ∃ (Ω : QuatVec (Fin 1) → QuatVec (Fin 1) → QuatVec (Fin 1)),
      IsRBilinear Ω ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
        localizedCochainNorm ε (fun x : Fin 2 → QuatVec (Fin 1) ↦ Ω (x 0) (x 1)) ≤
          4 * (1 / 150) * ε ∧
        ∀ x ∈ Metric.ball (0 : QuatVec (Fin 1)) ε,
          ∀ y ∈ Metric.ball (0 : QuatVec (Fin 1)) ε,
          ∀ z ∈ Metric.ball (0 : QuatVec (Fin 1)) ε,
            jacobiator (fun a b ↦ testBracket a b - Ω a b) x y z = 0 := by
  rintro ⟨Ω, hΩ, ε, hε_pos, hε_le, hnorm, hjac⟩
  obtain ⟨C, hC⟩ := exists_bound_of_isRBilinear_finOne hΩ
  have hbdd : BddAbove {r : ℝ | ∃ v : Fin 2 → QuatVec (Fin 1),
      (∀ i, v i ∈ Metric.ball 0 ε ∧ v i ≠ 0) ∧ r = ‖Ω (v 0) (v 1)‖ / ∏ i, ‖v i‖} := by
    refine ⟨C, ?_⟩; rintro r ⟨v, hv, rfl⟩
    rw [div_le_iff₀ (Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hv i).2), Fin.prod_univ_two]
    exact (hC (v 0) (v 1)).trans_eq (by ring)
  have hΩ_bound : ∀ x y : QuatVec (Fin 1), ‖Ω x y‖ ≤ (1 / 75 : ℝ) * ‖x‖ * ‖y‖ := fun x y ↦ by
    have h1 := norm_bilinear_le_localizedCochainNorm hΩ hε_pos hbdd x y
    have h2 : localizedCochainNorm ε (fun v : Fin 2 → QuatVec (Fin 1) ↦ Ω (v 0) (v 1)) ≤
        1 / 75 := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg x)) (norm_nonneg y))
  set B : QuatVec (Fin 1) → QuatVec (Fin 1) → QuatVec (Fin 1) := fun a b ↦ testBracket a b - Ω a b
  have hB : IsRBilinear B := testBracket_bilinear.sub hΩ
  have hjac_all := trilinear_zero_of_ball (jacobiator_smul_left hB) (jacobiator_smul_mid hB)
    (jacobiator_smul_right hB) hε_pos hjac
  set x₁ : QuatVec (Fin 1) := unitQuatVec 1
  set y₁ : QuatVec (Fin 1) := unitQuatVec quatI
  set z₁ : QuatVec (Fin 1) := unitQuatVec quatJ
  have hx₁ : ‖x₁‖ = 1 := by simp [x₁, norm_unitQuatVec]
  have hy₁ : ‖y₁‖ = 1 := by simp [y₁, norm_unitQuatVec, norm_quatI]
  have hz₁ : ‖z₁‖ = 1 := by simp [z₁, norm_unitQuatVec, norm_quatJ]
  let term : QuatVec (Fin 1) → QuatVec (Fin 1) → QuatVec (Fin 1) → QuatVec (Fin 1) :=
    fun u v w ↦ testBracket u (Ω v w) + Ω u (testBracket v w) - Ω u (Ω v w)
  have hexpand : jacobiator testBracket x₁ y₁ z₁ =
      term x₁ y₁ z₁ + term y₁ z₁ x₁ + term z₁ x₁ y₁ := by
    have h0 := hjac_all x₁ y₁ z₁
    dsimp only [B, term] at h0 ⊢
    simp only [jacobiator_apply, testBracket_bilinear.sub_right, hΩ.sub_right] at h0 ⊢
    rw [← sub_eq_zero, ← h0]; abel
  have hcross : ∀ u v w : QuatVec (Fin 1), ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 →
      ‖term u v w‖ ≤ (1 / 5 : ℝ) * (1 / 75) + (1 / 75) * (1 / 5) + (1 / 75) * (1 / 75) := by
    intro u v w hu hv hw
    have h1 := norm_comp_bilinear_left_le testBracket Ω (1 / 5) (1 / 75) (by positivity)
      testBracket_bilinear_bound hΩ_bound u v w
    have h2 := norm_comp_bilinear_left_le Ω testBracket (1 / 75) (1 / 5) (by positivity)
      hΩ_bound testBracket_bilinear_bound u v w
    have h3 := norm_comp_bilinear_left_le Ω Ω (1 / 75) (1 / 75) (by positivity)
      hΩ_bound hΩ_bound u v w
    rw [hu, hv, hw, mul_one, mul_one, mul_one] at h1 h2 h3
    have htri := (norm_sub_le (testBracket u (Ω v w) + Ω u (testBracket v w))
      (Ω u (Ω v w))).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hrhs_le : ‖jacobiator testBracket x₁ y₁ z₁‖ ≤ 93 / 5625 := by
    rw [hexpand]
    have t1 := hcross x₁ y₁ z₁ hx₁ hy₁ hz₁
    have t2 := hcross y₁ z₁ x₁ hy₁ hz₁ hx₁
    have t3 := hcross z₁ x₁ y₁ hz₁ hx₁ hy₁
    have htri := norm_add3_le (term x₁ y₁ z₁) (term y₁ z₁ x₁) (term z₁ x₁ y₁)
    linarith
  have hlhs_eq : ‖jacobiator testBracket x₁ y₁ z₁‖ = 1 / 25 := by
    rw [testBracket_jacobiator_witness, norm_unitQuatVec, norm_smul,
      Real.norm_of_nonneg (by positivity), norm_quatK, mul_one]
  linarith

/-- Counterexample disproving the pointwise cubic bound of `thm:rigidity`: any
$\mathbb{R}$-bilinear $\Omega$ satisfying $\|\Omega(x, y)\| \le 2 C_2 \|x\| \|y\| (\|x\| + \|y\|)$
and $\mathcal{J}_{L - \Omega} = 0$ on $B(0, \varepsilon)$ ($\varepsilon > 0$) must vanish
identically, forcing $\mathcal{J}_L = 0$. -/
theorem not_exists_bilinear_rigidity_pointwise [Fintype ι]
    {L Ω : QuatVec ι → QuatVec ι → QuatVec ι} (hL : IsRBilinear L) (hΩ : IsRBilinear Ω)
    {C₂ ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ x ∈ Metric.ball (0 : QuatVec ι) ε,
      ∀ y ∈ Metric.ball (0 : QuatVec ι) ε,
        ‖Ω x y‖ ≤ 2 * C₂ * ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖))
    (hjac : ∀ x ∈ Metric.ball (0 : QuatVec ι) ε,
      ∀ y ∈ Metric.ball (0 : QuatVec ι) ε,
      ∀ z ∈ Metric.ball (0 : QuatVec ι) ε,
        jacobiator (fun a b ↦ L a b - Ω a b) x y z = 0) :
    Ω = 0 ∧ jacobiator L = 0 := by
  have hΩ_zero : Ω = 0 := by
    ext x y : 2; by_contra hne
    have hpos : 0 < ‖Ω x y‖ := norm_pos_iff.mpr hne
    set K : ℝ := 2 * |C₂| * ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖) + 1
    have hK_pos : 0 < K := by positivity
    set t : ℝ := min (ε / (2 * (‖x‖ + ‖y‖ + 1))) (‖Ω x y‖ / (2 * K))
    have ht_pos : 0 < t := lt_min (div_pos hε (by positivity)) (div_pos hpos (by positivity))
    have htx := scaled_mem_ball_of_le ε t ht_pos x <|
      (min_le_left _ _).trans (div_le_div_of_nonneg_left hε.le (by positivity)
        (by linarith [norm_nonneg y]))
    have hty := scaled_mem_ball_of_le ε t ht_pos y <|
      (min_le_left _ _).trans (div_le_div_of_nonneg_left hε.le (by positivity)
        (by linarith [norm_nonneg x]))
    have hb := hbound (t • x) htx (t • y) hty
    simp only [hΩ.smul_left, hΩ.smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hb
    have hC₂ : 2 * C₂ * (t * ‖x‖) * (t * ‖y‖) * (t * ‖x‖ + t * ‖y‖) ≤
        t ^ 3 * (2 * |C₂| * ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖)) := by
      have hnonneg : 0 ≤ 2 * (t * ‖x‖) * (t * ‖y‖) * (t * ‖x‖ + t * ‖y‖) := by positivity
      exact (mul_le_mul_of_nonneg_right (le_abs_self C₂) hnonneg).trans_eq' (by ring) |>.trans_eq
        (by ring)
    have ht3 : t ^ 3 * (2 * |C₂| * ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖)) ≤ t ^ 3 * K :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ht_pos.le 3)
    have hsq : t ^ 2 * ‖Ω x y‖ ≤ t ^ 2 * (t * K) :=
      (hb.trans (hC₂.trans ht3)).trans_eq' (by ring) |>.trans_eq (by ring)
    have hle_tK := le_of_mul_le_mul_left hsq (sq_pos_of_pos ht_pos)
    have htK : t * K ≤ ‖Ω x y‖ / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hK_pos.le).trans_eq (by field_simp)
    linarith
  refine ⟨hΩ_zero, ?_⟩
  rw [hΩ_zero] at hjac; simp only [Pi.zero_apply, sub_zero] at hjac
  ext x y z : 3
  exact trilinear_zero_of_ball (jacobiator_smul_left hL) (jacobiator_smul_mid hL)
    (jacobiator_smul_right hL) hε hjac x y z

private def exBracket (x y : QuatVec (Fin 1)) : QuatVec (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ star (x 0) * y 0 - star (y 0) * x 0

private theorem exBracket_bilinear : IsRBilinear exBracket :=
  ⟨fun x₁ x₂ y ↦ by ext i : 1; fin_cases i; ext <;> simp [exBracket] <;> ring,
   fun c x y ↦ by ext i : 1; fin_cases i; ext <;> simp [exBracket] <;> ring,
   fun x y₁ y₂ ↦ by ext i : 1; fin_cases i; ext <;> simp [exBracket] <;> ring,
   fun c x y ↦ by ext i : 1; fin_cases i; ext <;> simp [exBracket] <;> ring⟩

private theorem exBracket_skew (x y : QuatVec (Fin 1)) :
    exBracket y x = -exBracket x y := by ext i : 1; fin_cases i; ext <;> simp [exBracket]

/-- Counterexample disproving the naive coboundary bound $\|d\omega_0\|_\varepsilon \le
3\|\omega_0\|_\varepsilon$ in `rem:Cnc_decomposition` (taking $\omega_0 = L$). -/
theorem not_forall_localizedCochainNorm_ceDiff₂_le_three_mul :
    ¬ ∀ (L ω₀ : QuatVec (Fin 1) → QuatVec (Fin 1) → QuatVec (Fin 1)) (ε : ℝ),
      IsRBilinear L → (∀ x y, L y x = -L x y) →
      IsRBilinear ω₀ → (∀ x y, ω₀ y x = -ω₀ x y) →
      0 < ε →
      localizedCochainNorm ε
        (fun x : Fin 3 → QuatVec (Fin 1) ↦ ceDiff₂ L ω₀ (x 0) (x 1) (x 2)) ≤
        3 * localizedCochainNorm ε
          (fun x : Fin 2 → QuatVec (Fin 1) ↦ ω₀ (x 0) (x 1)) := by
  intro h
  have hspec := h exBracket exBracket 1 exBracket_bilinear exBracket_skew
    exBracket_bilinear exBracket_skew zero_lt_one
  have hex_bound : ∀ x y : QuatVec (Fin 1), ‖exBracket x y‖ ≤ 2 * ‖x‖ * ‖y‖ := fun x y ↦ by
    rw [norm_quatVec_finOne (exBracket x y), norm_quatVec_finOne x, norm_quatVec_finOne y]
    change ‖star (x 0) * y 0 - star (y 0) * x 0‖ ≤ 2 * ‖x 0‖ * ‖y 0‖
    have htri := norm_sub_le (star (x 0) * y 0) (star (y 0) * x 0)
    rw [norm_mul, norm_mul, Quaternion.norm_star, Quaternion.norm_star] at htri; linarith
  have hω₀_le := localizedCochainNorm_bilinear_le_of_bound zero_lt_one fun x _ y _ ↦ hex_bound x y
  have hce_bdd : BddAbove {r : ℝ | ∃ v : Fin 3 → QuatVec (Fin 1),
      (∀ i, v i ∈ Metric.ball 0 1 ∧ v i ≠ 0) ∧
        r = ‖ceDiff₂ exBracket exBracket (v 0) (v 1) (v 2)‖ / ∏ i, ‖v i‖} := by
    refine ⟨24, ?_⟩; rintro r ⟨v, hv, rfl⟩
    rw [div_le_iff₀ (Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hv i).2), Fin.prod_univ_three,
      ceDiff₂_self_eq_two_smul_jacobiator exBracket_bilinear exBracket_skew,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hjac_norm : ‖jacobiator exBracket (v 0) (v 1) (v 2)‖ ≤ 4 * ‖v 0‖ * ‖v 1‖ * ‖v 2‖ := by
      have h0 : jacobiator exBracket (v 0) (v 1) (v 2) =
          unitQuatVec (rawQuatJac ((v 0).ofLp 0) ((v 1).ofLp 0) ((v 2).ofLp 0)) := by
        ext idx : 1; fin_cases idx; rfl
      rw [h0, norm_unitQuatVec]
      refine (norm_rawQuatJac_le ((v 0).ofLp 0) ((v 1).ofLp 0) ((v 2).ofLp 0)).trans_eq ?_
      rw [norm_quatVec_finOne (v 0), norm_quatVec_finOne (v 1), norm_quatVec_finOne (v 2)]
    have hpos : 0 ≤ ‖v 0‖ * ‖v 1‖ * ‖v 2‖ := by positivity
    linarith
  set v : Fin 3 → QuatVec (Fin 1) :=
    ![(1 / 2 : ℝ) • unitQuatVec 1, (1 / 2 : ℝ) • unitQuatVec quatI,
      (1 / 2 : ℝ) • unitQuatVec quatJ]
  have hnorm_half : ∀ q : ℍ, ‖q‖ = 1 → ‖(1 / 2 : ℝ) • unitQuatVec q‖ = 1 / 2 := fun q hq ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_unitQuatVec, hq, mul_one]
  have hv_mem : ∀ i : Fin 3, v i ∈ Metric.ball (0 : QuatVec (Fin 1)) 1 ∧ v i ≠ 0 := fun i ↦ by
    have hi : ‖v i‖ = 1 / 2 := by
      fin_cases i
      · exact hnorm_half 1 (by simp)
      · exact hnorm_half quatI norm_quatI
      · exact hnorm_half quatJ norm_quatJ
    exact ⟨by rw [Metric.mem_ball, dist_zero_right, hi]; norm_num,
      fun h0 ↦ by rw [h0, norm_zero] at hi; norm_num at hi⟩
  have hce_ge : 8 ≤ localizedCochainNorm 1
      (fun x : Fin 3 → QuatVec (Fin 1) ↦ ceDiff₂ exBracket exBracket (x 0) (x 1) (x 2)) := by
    rw [localizedCochainNorm_def]; refine le_trans ?_ (le_csSup hce_bdd ⟨v, hv_mem, rfl⟩)
    have hval : ceDiff₂ exBracket exBracket (v 0) (v 1) (v 2) = unitQuatVec quatK := by
      rw [ceDiff₂_self_eq_two_smul_jacobiator exBracket_bilinear exBracket_skew]
      ext idx : 1; fin_cases idx
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.smul_apply,
        jacobiator_apply, PiLp.add_apply, exBracket, unitQuatVec_apply, quatI, quatJ, quatK]
      ext <;> norm_num
    have hprod_eq : ∏ i : Fin 3, ‖v i‖ = 1 / 8 := by
      rw [Fin.prod_univ_three]
      change ‖(1 / 2 : ℝ) • unitQuatVec 1‖ * ‖(1 / 2 : ℝ) • unitQuatVec quatI‖ *
        ‖(1 / 2 : ℝ) • unitQuatVec quatJ‖ = 1 / 8
      rw [hnorm_half 1 (by simp), hnorm_half quatI norm_quatI, hnorm_half quatJ norm_quatJ]
      norm_num
    rw [hval, norm_unitQuatVec, norm_quatK, hprod_eq]; norm_num
  linarith

/-- Sharp triangle-inequality bound for the Chevalley--Eilenberg $2$-coboundary:
`‖ceDiff₂ L ω₀ x y z‖ ≤ 6 * A * M * ‖x‖ * ‖y‖ * ‖z‖`. -/
theorem ceDiff₂_norm_le [Fintype ι]
    {L ω₀ : QuatVec ι → QuatVec ι → QuatVec ι} {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hL : ∀ x y, ‖L x y‖ ≤ A * ‖x‖ * ‖y‖) (hω : ∀ x y, ‖ω₀ x y‖ ≤ M * ‖x‖ * ‖y‖)
    (x y z : QuatVec ι) : ‖ceDiff₂ L ω₀ x y z‖ ≤ 6 * A * M * ‖x‖ * ‖y‖ * ‖z‖ := by
  rw [ceDiff₂_apply]
  have t1 := norm_comp_bilinear_left_le L ω₀ A M hA hL hω x y z
  have t2 := norm_comp_bilinear_left_le L ω₀ A M hA hL hω y x z
  have t3 := norm_comp_bilinear_left_le L ω₀ A M hA hL hω z x y
  have t4 := norm_comp_bilinear_right_le ω₀ L M A hM hω hL x y z
  have t5 := norm_comp_bilinear_right_le ω₀ L M A hM hω hL x z y
  have t6 := norm_comp_bilinear_right_le ω₀ L M A hM hω hL y z x
  have a5 := norm_sub_le (L x (ω₀ y z)) (L y (ω₀ x z))
  have a4 := (norm_add_le (L x (ω₀ y z) - L y (ω₀ x z)) (L z (ω₀ x y))).trans (add_le_add a5 le_rfl)
  have a3 := (norm_sub_le _ (ω₀ (L x y) z)).trans (add_le_add a4 le_rfl)
  have a2 := (norm_add_le _ (ω₀ (L x z) y)).trans (add_le_add a3 le_rfl)
  have a1 := (norm_sub_le _ (ω₀ (L y z) x)).trans (add_le_add a2 le_rfl)
  linarith

/-- Sharp localized cochain norm bound for the Chevalley--Eilenberg $2$-coboundary:
$\|d\omega_0\|_\varepsilon \le 6 A M$ when $\|L\|_\varepsilon \le A$ and
$\|\omega_0\|_\varepsilon \le M$. -/
theorem localizedCochainNorm_ceDiff₂_le [Fintype ι] [Nonempty ι]
    {L ω₀ : QuatVec ι → QuatVec ι → QuatVec ι} {A M ε : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A) (hM : 0 ≤ M) (hL_bilin : IsRBilinear L)
    (hL : ∀ x ∈ Metric.ball (0 : QuatVec ι) ε,
      ∀ y ∈ Metric.ball (0 : QuatVec ι) ε, ‖L x y‖ ≤ A * ‖x‖ * ‖y‖)
    (hω_bilin : IsRBilinear ω₀)
    (hω : localizedCochainNorm ε (fun x : Fin 2 → QuatVec ι ↦ ω₀ (x 0) (x 1)) ≤ M)
    (hω_bdd : BddAbove {r : ℝ | ∃ v : Fin 2 → QuatVec ι,
      (∀ i, v i ∈ Metric.ball 0 ε ∧ v i ≠ 0) ∧ r = ‖ω₀ (v 0) (v 1)‖ / ∏ i, ‖v i‖}) :
    localizedCochainNorm ε
      (fun x : Fin 3 → QuatVec ι ↦ ceDiff₂ L ω₀ (x 0) (x 1) (x 2)) ≤ 6 * A * M := by
  have hL_all := bilinear_bound_global hL_bilin hε hL
  have hω_all : ∀ x y, ‖ω₀ x y‖ ≤ M * ‖x‖ * ‖y‖ := fun x y ↦
    (norm_bilinear_le_localizedCochainNorm hω_bilin hε hω_bdd x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hω (norm_nonneg x)) (norm_nonneg y))
  refine localizedCochainNorm_le_of_bound hε _ fun v _ ↦ ?_
  rw [Fin.prod_univ_three, ← mul_assoc, ← mul_assoc]
  exact ceDiff₂_norm_le hA hM hL_all hω_all (v 0) (v 1) (v 2)

/-- Exact cancellation of the non-commutative residual when $\omega_0 = \tfrac{1}{2} L$. -/
theorem jacobiator_sub_ceDiff₂_half_eq_zero {L : QuatVec ι → QuatVec ι → QuatVec ι}
    (hL : IsRBilinear L) (hskew : ∀ a b, L b a = -L a b) (x y z : QuatVec ι) :
    jacobiator L x y z - ceDiff₂ L (fun a b ↦ (1 / 2 : ℝ) • L a b) x y z = 0 := by
  rw [ceDiff₂_half_self_eq_jacobiator hL hskew, sub_self]

end TestBracketAndCounterexamples

section ResidualAndPerturbedRigidity

variable {ι : Type*}

/-- Non-commutative residual $R_0(x, y, z) := \mathcal{J}(x, y, z) - (d\omega_0)(x, y, z)$. -/
def noncommResidual (L ω₀ : QuatVec ι → QuatVec ι → QuatVec ι) (x y z : QuatVec ι) : QuatVec ι :=
  jacobiator L x y z - ceDiff₂ L ω₀ x y z

theorem noncommResidual_def (L ω₀ : QuatVec ι → QuatVec ι → QuatVec ι) (x y z : QuatVec ι) :
    noncommResidual L ω₀ x y z = jacobiator L x y z - ceDiff₂ L ω₀ x y z := rfl

@[simp]
theorem noncommResidual_apply (L ω₀ : QuatVec ι → QuatVec ι → QuatVec ι) (x y z : QuatVec ι) :
    noncommResidual L ω₀ x y z = jacobiator L x y z - ceDiff₂ L ω₀ x y z := rfl

/-- Structural non-commutative residual constant $C_{\mathrm{nc}} := 12 C_2$. -/
def noncommResidualConst (C₂ : ℝ) : ℝ := 12 * C₂

theorem noncommResidualConst_def (C₂ : ℝ) : noncommResidualConst C₂ = 12 * C₂ := rfl

/-- Structural bound on the non-commutative residual $R_0 = \mathcal{J} - d\omega_0$ when
$d\omega_0 = P_{\mathrm{cone}}(\psi)$ for a nonexpansive projection $P_{\mathrm{cone}}$:
$\|R_0(x, y, z)\| \le 12 C_2 \|x\| \|y\| \|z\|$. -/
theorem noncommResidual_bound_of_coneProj [Fintype ι]
    {L ω₀ : QuatVec ι → QuatVec ι → QuatVec ι} {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hjac : ∀ x y z, ‖jacobiator L x y z‖ ≤ 6 * C₂ * ‖x‖ * ‖y‖ * ‖z‖)
    (P_cone : (QuatVec ι [⋀^Fin 3]→L[ℝ] QuatVec ι) → (QuatVec ι [⋀^Fin 3]→L[ℝ] QuatVec ι))
    (hP : ∀ φ, ‖P_cone φ‖ ≤ ‖φ‖) (ψ : QuatVec ι [⋀^Fin 3]→L[ℝ] QuatVec ι)
    (hψ : ∀ x y z, ψ ![x, y, z] = jacobiator L x y z)
    (hdω₀ : ∀ x y z, ceDiff₂ L ω₀ x y z = P_cone ψ ![x, y, z]) (x y z : QuatVec ι) :
    ‖noncommResidual L ω₀ x y z‖ ≤ noncommResidualConst C₂ * ‖x‖ * ‖y‖ * ‖z‖ := by
  have hψ_norm : ‖ψ‖ ≤ 6 * C₂ := by
    refine ContinuousAlternatingMap.opNorm_le_bound ψ (by positivity) fun v ↦ ?_
    have hv : v = ![v 0, v 1, v 2] := by ext i : 1; fin_cases i <;> rfl
    rw [hv, hψ, Fin.prod_univ_three]; simpa [mul_assoc] using hjac (v 0) (v 1) (v 2)
  have hdω₀_norm : ‖ceDiff₂ L ω₀ x y z‖ ≤ 6 * C₂ * ‖x‖ * ‖y‖ * ‖z‖ := by
    rw [hdω₀]; have h1 := (P_cone ψ).le_opNorm ![x, y, z]
    have hprod : ∏ i : Fin 3, ‖![x, y, z] i‖ = ‖x‖ * ‖y‖ * ‖z‖ := by
      rw [Fin.prod_univ_three]; simp [mul_assoc]
    rw [hprod] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_right ((hP ψ).trans hψ_norm) (by positivity))).trans_eq
      (by ring)
  rw [noncommResidual_apply, noncommResidualConst_def]
  have htri := norm_sub_le (jacobiator L x y z) (ceDiff₂ L ω₀ x y z)
  have hJ := hjac x y z; linarith

/-- Pointwise contraction version of the structural residual bound for $R_0 = \mathcal{J} -
d\omega_0$ when $d\omega_0 = P_{\mathrm{cone}}(\psi)$ and $\|P_{\mathrm{cone}}(\psi)(v)\| \le
\|\psi(v)\|$. -/
theorem noncommResidual_bound_of_coneProj_fun [Fintype ι]
    {L ω₀ : QuatVec ι → QuatVec ι → QuatVec ι} {C₂ : ℝ}
    (hjac : ∀ x y z, ‖jacobiator L x y z‖ ≤ 6 * C₂ * ‖x‖ * ‖y‖ * ‖z‖)
    (P_cone : ((Fin 3 → QuatVec ι) → QuatVec ι) → ((Fin 3 → QuatVec ι) → QuatVec ι))
    (hP : ∀ φ v, ‖P_cone φ v‖ ≤ ‖φ v‖)
    (hdω₀ : ∀ x y z,
      ceDiff₂ L ω₀ x y z = P_cone (fun v ↦ jacobiator L (v 0) (v 1) (v 2)) ![x, y, z])
    (x y z : QuatVec ι) :
    ‖noncommResidual L ω₀ x y z‖ ≤ noncommResidualConst C₂ * ‖x‖ * ‖y‖ * ‖z‖ := by
  rw [noncommResidual_apply, noncommResidualConst_def]
  have hd : ‖ceDiff₂ L ω₀ x y z‖ ≤ 6 * C₂ * ‖x‖ * ‖y‖ * ‖z‖ :=
    hdω₀ x y z ▸ (hP _ ![x, y, z]).trans (by simpa using hjac x y z)
  have htri := norm_sub_le (jacobiator L x y z) (ceDiff₂ L ω₀ x y z)
  have hJ := hjac x y z; linarith

/-- Bookkeeping triangle-inequality residual bound:
$\|R_0(x, y, z)\| \le (6 A M + 6 C_2) \|x\| \|y\| \|z\|$. -/
theorem noncommResidual_bound_triangle [Fintype ι]
    {L ω₀ : QuatVec ι → QuatVec ι → QuatVec ι} {A M C₂ : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hL : ∀ x y, ‖L x y‖ ≤ A * ‖x‖ * ‖y‖) (hω : ∀ x y, ‖ω₀ x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hjac : ∀ x y z, ‖jacobiator L x y z‖ ≤ 6 * C₂ * ‖x‖ * ‖y‖ * ‖z‖) (x y z : QuatVec ι) :
    ‖noncommResidual L ω₀ x y z‖ ≤ (6 * A * M + 6 * C₂) * ‖x‖ * ‖y‖ * ‖z‖ := by
  rw [noncommResidual_apply]
  have htri := norm_sub_le (jacobiator L x y z) (ceDiff₂ L ω₀ x y z)
  have hJ := hjac x y z; have hce := ceDiff₂_norm_le hA hM hL hω x y z; linarith

/-- Perturbed rigidity near an exact Lie bracket: if $L$ is $\delta$-close on $B(0, \varepsilon)$
to an exact skew-symmetric Lie bracket $L_0$ ($\mathcal{J}_{L_0} = 0$, $\|L_0(x, y)\| \le
A_0 \|x\| \|y\|$), then $\Omega := L - L_0$ is a skew-symmetric $\mathbb{R}$-bilinear
correction with $\|\Omega(x, y)\| \le \delta \|x\| \|y\|$, $\mathcal{J}_{L - \Omega} = 0$, and
$L$ is a quasi-Lie bracket with Jacobiator constant $A_0 \delta + \delta^2 / 2$. -/
theorem rigidity_near_lie_bracket [Fintype ι]
    {L L₀ : QuatVec ι → QuatVec ι → QuatVec ι} {A₀ δ ε : ℝ}
    (hε : 0 < ε) (hA₀ : 0 ≤ A₀) (hδ : 0 ≤ δ)
    (hL : IsRBilinear L) (hL_skew : ∀ x y, L y x = -L x y)
    (hL₀ : IsRBilinear L₀) (hL₀_skew : ∀ x y, L₀ y x = -L₀ x y)
    (hL₀_lie : jacobiator L₀ = 0) (hL₀_bound : ∀ x y, ‖L₀ x y‖ ≤ A₀ * ‖x‖ * ‖y‖)
    (hclose : ∀ x ∈ Metric.ball (0 : QuatVec ι) ε,
      ∀ y ∈ Metric.ball (0 : QuatVec ι) ε, ‖L x y - L₀ x y‖ ≤ δ * ‖x‖ * ‖y‖) :
    let Ω : QuatVec ι → QuatVec ι → QuatVec ι := fun x y ↦ L x y - L₀ x y
    IsRBilinear Ω ∧ (∀ x y, Ω y x = -Ω x y) ∧ (∀ x y, ‖Ω x y‖ ≤ δ * ‖x‖ * ‖y‖) ∧
    (∀ x y z, jacobiator (fun a b ↦ L a b - Ω a b) x y z = 0) ∧
    (∀ x y z, ‖jacobiator L x y z‖ ≤ 6 * (A₀ * δ + δ ^ 2 / 2) * ‖x‖ * ‖y‖ * ‖z‖) := by
  intro Ω
  have hΩ_bilin : IsRBilinear Ω := hL.sub hL₀
  have hΩ_skew : ∀ x y, Ω y x = -Ω x y := fun x y ↦ by
    simp only [Ω, hL_skew x y, hL₀_skew x y]; abel
  have hΩ_bound := bilinear_bound_global hΩ_bilin hε hclose
  refine ⟨hΩ_bilin, hΩ_skew, hΩ_bound,
    fun x y z ↦ by rw [show (fun a b ↦ L a b - Ω a b) = L₀ by ext a b : 2; simp [Ω], hL₀_lie]; rfl,
    fun x y z ↦ ?_⟩
  have hL_eq : L = fun a b ↦ L₀ a b + Ω a b := by ext a b : 2; simp [Ω]
  have hjac_exp : jacobiator L x y z = ceDiff₂ L₀ Ω x y z + jacobiator Ω x y z := by
    have h := jacobiator_add_of_skew hL₀ hΩ_bilin hL₀_skew hΩ_skew x y z
    rw [hL₀_lie, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, zero_add] at h
    have hL_jac : jacobiator L x y z = jacobiator (fun a b ↦ L₀ a b + Ω a b) x y z := by rw [hL_eq]
    exact hL_jac.trans h
  have hce := ceDiff₂_norm_le hA₀ hδ hL₀_bound hΩ_bound x y z
  have hjΩ : ‖jacobiator Ω x y z‖ ≤ 3 * δ ^ 2 * ‖x‖ * ‖y‖ * ‖z‖ := by
    rw [jacobiator_apply]
    have t1 := norm_comp_bilinear_left_le Ω Ω δ δ hδ hΩ_bound hΩ_bound x y z
    have t2 := norm_comp_bilinear_left_le Ω Ω δ δ hδ hΩ_bound hΩ_bound y z x
    have t3 := norm_comp_bilinear_left_le Ω Ω δ δ hδ hΩ_bound hΩ_bound z x y
    have htri := norm_add3_le (Ω x (Ω y z)) (Ω y (Ω z x)) (Ω z (Ω x y)); linarith
  rw [hjac_exp]; have htri := norm_add_le (ceDiff₂ L₀ Ω x y z) (jacobiator Ω x y z); linarith

end ResidualAndPerturbedRigidity
end Papers.arxiv_2605_28385
