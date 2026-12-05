module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Laura Zinnel,
   "A Primal-Dual Level Set Method for Computing Geodesic Distances",
   arXiv:2601.23244 (v1), https://arxiv.org/abs/2601.23244.
   Original paper copyright (c) 2026 Hailiang Liu, Laura Zinnel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23244.VariationalOptimality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Equilibrium Curves, Geodesic Approximation, and Lemma 5 Counterexample & Planar Repair

Formalization of Section 3.1 (equilibrium characterization) and Section 3.2 (Lemmas 4 and 5) of
Liu and Zinnel (`arXiv:2601.23244v1`): characterization of steady-state PDHG equilibria,
asymptotic geodesic approximation as $\varepsilon \to 0$ (both globally and along
$\mathcal{N}_{>}(0)$), variational energy identities along tangent perturbations, the Case-2
refutation of global energy minimality in Lemma 5 on the quadratic unit sphere, joint standing
hypothesis non-vacuity, and the sharp planar/affine energy minimization repair.

## Main declarations and source correspondence

- Section 3.1, `\label{eq:equil}` (`ll. 441–448`):
  `Papers.arxiv_2601_23244.isPdhgEquilibrium_iff_multiplier_eq`,
  `Papers.arxiv_2601_23244.isPdhgEquilibrium_zero_iff_isOptimalityPair`.
- Section 3.2, `\label{lem:approx_geo}` (Lemma 4, `ll. 453–475`):
  `Papers.arxiv_2601_23244.equilibrium_phi_eq`,
  `Papers.arxiv_2601_23244.equilibrium_curveAccel_eq`,
  `Papers.arxiv_2601_23244.equilibrium_inner_gradient_curveVel_eq`,
  `Papers.arxiv_2601_23244.equilibrium_inner_curveAccel_curveVel_eq`,
  `Papers.arxiv_2601_23244.tendsto_equilibrium_approx_geodesic`,
  `Papers.arxiv_2601_23244.tendsto_equilibrium_approx_geodesic_nhdsWithin`,
  `Papers.arxiv_2601_23244.tendsto_equilibrium_approx_geodesic_horizontal_plane`.
- Section 3.2, `\label{lem:min_geo}` (Lemma 5, `ll. 479–532`):
  `Papers.arxiv_2601_23244.inner_gradient_eq_zero_of_const_constraint_perturbation`,
  `Papers.arxiv_2601_23244.equilibrium_perturbed_energy_eq`,
  `Papers.arxiv_2601_23244.equilibrium_first_and_second_variation_perturbed_energy`,
  `Papers.arxiv_2601_23244.equilibrium_minimizes_perturbed_energy`,
  `Papers.arxiv_2601_23244.lemma5_nonminimal_equilibrium_counterexample`,
  `Papers.arxiv_2601_23244.lemma5_standing_hypotheses_nonvacuous`,
  `Papers.arxiv_2601_23244.equilibrium_minimizes_planar_energy`.

## Formalization Notes

- Section 3.2, Lemma 5 (`ll. 479–532`, `arXiv:2601.23244v1`): the proof establishes only that
  $\delta = 0$ is a critical point with non-negative second variation along additive perturbations
  $\gamma^*(t) + \delta a(t)$ satisfying $\varphi(\gamma^*(t) + \delta a(t)) =
  \varepsilon\lambda^*(t)$,
  which does not imply global minimality of $\int_0^1 \|\dot{\gamma}(t)\|^2\,dt$ over all
  curves sharing endpoints and satisfying $\varphi(\gamma(t)) = \varepsilon\lambda^*(t)$. On
  $\varphi(x) = \frac{1}{2}(\|x\|^2 - 1)$, for every $0 \le \varepsilon < 2 / (9\pi^2)$ and
  $\alpha \in \mathbb{R}$, the $3\pi/2$ great-circle arc $\gamma^*$ is an equilibrium with
  constant multiplier $\lambda^* = -9\pi^2/4$ while the $\pi/2$ great-circle arc $\eta$ satisfies
  the same endpoints and constraint with strictly smaller kinetic energy
  (`Papers.arxiv_2601_23244.lemma5_nonminimal_equilibrium_counterexample`). Global minimality
  holds when $\varphi$ is affine (`Papers.arxiv_2601_23244.equilibrium_minimizes_planar_energy`).
-/

public section

namespace Papers.arxiv_2601_23244

open EuclideanGeometry Filter MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Equilibrium characterizations and Lemma 4 geodesic approximation -/

/-- `IsPdhgEquilibrium φ ε α p q lam γ` is equivalent to fixed endpoints, regularity
$\lambda \in C^0([0, 1])$, $\gamma \in C^2([0, 1])$, $\varphi(\gamma(t)) = \varepsilon\lambda(t)$,
and $\ddot{\gamma}(t) = \lambda(t)\nabla\varphi(\gamma(t))$ on $[0, 1]$. -/
theorem isPdhgEquilibrium_iff_multiplier_eq {φ : ℝ³ → ℝ} {ε α : ℝ}
    {p q : ℝ³} {lam : ℝ → ℝ} {γ : ℝ → ℝ³} :
    IsPdhgEquilibrium φ ε α p q lam γ ↔
      γ 0 = p ∧ γ 1 = q ∧ ContinuousOn lam (Set.Icc 0 1) ∧ ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          φ (γ t) = ε * lam t ∧ curveAccel γ t = lam t • gradient φ (γ t) := by
  rw [isPdhgEquilibrium_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    have hphi : φ (γ t) = ε * lam t := by linarith
    have hcoeff : (1 - α * ε) * lam t + α * φ (γ t) = lam t := by rw [hphi]; ring
    rw [hcoeff, sub_eq_zero] at h2
    exact ⟨hphi, h2⟩
  · rintro ⟨hphi, hacc⟩
    refine ⟨by linarith, ?_⟩
    have hcoeff : (1 - α * ε) * lam t + α * φ (γ t) = lam t := by rw [hphi]; ring
    rw [hcoeff, hacc, sub_self]

/-- At $\varepsilon = 0$, an equilibrium pair $(\lambda^*, \gamma^*)$ is characterized by
`ContinuousOn lam (Set.Icc 0 1)` together with `IsOptimalityPair φ p q lam γ`. -/
theorem isPdhgEquilibrium_zero_iff_isOptimalityPair (φ : ℝ³ → ℝ) (α : ℝ) (p q : ℝ³)
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    IsPdhgEquilibrium φ 0 α p q lam γ ↔
      ContinuousOn lam (Set.Icc 0 1) ∧ IsOptimalityPair φ p q lam γ := by
  rw [isPdhgEquilibrium_iff_multiplier_eq, isOptimalityPair_iff, mem_admissiblePaths_iff]
  constructor
  · rintro ⟨hp, hq, hlam, hC2, heq⟩
    refine ⟨hlam, ⟨hC2.of_le one_le_two, hp, hq, fun t ht ↦ ?_⟩, hC2, fun t ht ↦ ?_⟩
    · simpa using (heq t ht).1
    · rw [(heq t ht).2, neg_add_cancel]
  · rintro ⟨hlam, ⟨_, hp, hq, h0⟩, hC2, hopt⟩
    refine ⟨hp, hq, hlam, hC2, fun t ht ↦ ?_⟩
    simpa [h0 t ht] using neg_add_eq_zero.mp (hopt t ht)

/-- At any equilibrium $(\lambda^*, \gamma^*)$, $\varphi(\gamma^*(t)) = \varepsilon\lambda^*(t)$
for every $t \in [0, 1]$. -/
theorem equilibrium_phi_eq {φ : ℝ³ → ℝ} {ε α : ℝ} {p q : ℝ³} {lam : ℝ → ℝ} {γ : ℝ → ℝ³}
    (heq : IsPdhgEquilibrium φ ε α p q lam γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    φ (γ t) = ε * lam t :=
  (isPdhgEquilibrium_iff_multiplier_eq.mp heq).2.2.2.2 t ht |>.1

/-- At any equilibrium $(\lambda^*, \gamma^*)$,
$\ddot{\gamma}^*(t) = \lambda^*(t)\nabla\varphi(\gamma^*(t))$ for every $t \in [0, 1]$. -/
theorem equilibrium_curveAccel_eq {φ : ℝ³ → ℝ} {ε α : ℝ} {p q : ℝ³} {lam : ℝ → ℝ} {γ : ℝ → ℝ³}
    (heq : IsPdhgEquilibrium φ ε α p q lam γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveAccel γ t = lam t • gradient φ (γ t) :=
  (isPdhgEquilibrium_iff_multiplier_eq.mp heq).2.2.2.2 t ht |>.2

/-- Tangential velocity identity along an equilibrium curve (Lemma 4): if $\varphi$ is
differentiable at $\gamma^*(t)$ and $\lambda^*$ is differentiable within $[0, 1]$ at $t$, then
$\langle \nabla\varphi(\gamma^*(t)), \dot{\gamma}^*(t)\rangle = \varepsilon \dot{\lambda}^*(t)$. -/
theorem equilibrium_inner_gradient_curveVel_eq {φ : ℝ³ → ℝ} {ε α : ℝ} {p q : ℝ³}
    {lam : ℝ → ℝ} {γ : ℝ → ℝ³} (heq : IsPdhgEquilibrium φ ε α p q lam γ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hφ : DifferentiableAt ℝ φ (γ t))
    (hlam : DifferentiableWithinAt ℝ lam (Set.Icc 0 1) t) :
    ⟪gradient φ (γ t), curveVel γ t⟫_ℝ = ε * derivWithin lam (Set.Icc 0 1) t := by
  have hud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  have hγ_C2 := (isPdhgEquilibrium_iff.mp heq).2.2.2.1
  have hγ_diff : DifferentiableWithinAt ℝ γ (Set.Icc 0 1) t :=
    (hγ_C2 t ht).differentiableWithinAt (by norm_num)
  have hcomp : HasDerivWithinAt (φ ∘ γ)
      ⟪gradient φ (γ t), curveVel γ t⟫_ℝ (Set.Icc 0 1) t := by
    simpa only [InnerProductSpace.toDual_apply_apply, curveVel_def] using
      hφ.hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t hγ_diff.hasDerivWithinAt
  have hrhs : HasDerivWithinAt (fun s ↦ ε * lam s)
      (ε * derivWithin lam (Set.Icc 0 1) t) (Set.Icc 0 1) t :=
    hlam.hasDerivWithinAt.const_mul ε
  have hcongr : HasDerivWithinAt (φ ∘ γ)
      (ε * derivWithin lam (Set.Icc 0 1) t) (Set.Icc 0 1) t :=
    hrhs.congr (fun s hs ↦ equilibrium_phi_eq heq hs) (equilibrium_phi_eq heq ht)
  exact (hcomp.derivWithin hud).symm.trans (hcongr.derivWithin hud)

/-- Normal-acceleration orthogonality defect along an equilibrium curve (Lemma 4):
$\langle \ddot{\gamma}^*(t), \dot{\gamma}^*(t)\rangle
= \varepsilon \lambda^*(t) \dot{\lambda}^*(t)$. -/
theorem equilibrium_inner_curveAccel_curveVel_eq {φ : ℝ³ → ℝ} {ε α : ℝ} {p q : ℝ³}
    {lam : ℝ → ℝ} {γ : ℝ → ℝ³} (heq : IsPdhgEquilibrium φ ε α p q lam γ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hφ : DifferentiableAt ℝ φ (γ t))
    (hlam : DifferentiableWithinAt ℝ lam (Set.Icc 0 1) t) :
    ⟪curveAccel γ t, curveVel γ t⟫_ℝ = ε * lam t * derivWithin lam (Set.Icc 0 1) t := by
  rw [equilibrium_curveAccel_eq heq ht, real_inner_smul_left,
    equilibrium_inner_gradient_curveVel_eq heq ht hφ hlam]
  ring

/-- Quantitative and asymptotic geodesic approximation as $\varepsilon \to 0$ (Lemma 4): along any
family $(\lambda^*_\varepsilon, \gamma^*_\varepsilon)$ of equilibrium solutions whose multipliers
and their derivatives are uniformly bounded by $M \ge 0$ on $[0, 1]$, both
$\varphi(\gamma^*_\varepsilon(t)) \to 0$ and
$\langle \ddot{\gamma}^*_\varepsilon(t), \dot{\gamma}^*_\varepsilon(t)\rangle \to 0$ as
$\varepsilon \to 0$. -/
theorem tendsto_equilibrium_approx_geodesic {φ : ℝ³ → ℝ} {p q : ℝ³} {α : ℝ → ℝ}
    {lam : ℝ → ℝ → ℝ} {γ : ℝ → ℝ → ℝ³} {M : ℝ} (hM : 0 ≤ M)
    (heq : ∀ ε : ℝ, IsPdhgEquilibrium φ ε (α ε) p q (lam ε) (γ ε))
    (hφ : ∀ ε : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ (γ ε t))
    (hlam_diff : ∀ ε : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (lam ε) (Set.Icc 0 1) t)
    (hlam_bdd : ∀ ε : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |lam ε t| ≤ M)
    (hdlam_bdd : ∀ ε : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin (lam ε) (Set.Icc 0 1) t| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun ε ↦ φ (γ ε t)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ ⟪curveAccel (γ ε) t, curveVel (γ ε) t⟫_ℝ) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ ↦ |ε| * M) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).mul tendsto_const_nhds
  have h2 : Tendsto (fun ε : ℝ ↦ |ε| * M ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).mul tendsto_const_nhds
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun ε ↦ ?_) h1),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun ε ↦ ?_) h2)⟩
  · rw [Real.norm_eq_abs, equilibrium_phi_eq (heq ε) ht, abs_mul]
    exact mul_le_mul_of_nonneg_left (hlam_bdd ε t ht) (abs_nonneg ε)
  · rw [Real.norm_eq_abs, equilibrium_inner_curveAccel_curveVel_eq (heq ε) ht (hφ ε t ht)
      (hlam_diff ε t ht), abs_mul, abs_mul, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hlam_bdd ε t ht) (hdlam_bdd ε t ht) (abs_nonneg _) hM) (abs_nonneg ε)

/-- Localized right-neighborhood refinement of Lemma 4: requiring equilibrium, differentiability,
and uniform multiplier/derivative bounds at a single point $t \in [0, 1]$ eventually as
$\varepsilon \to 0^+$ yields $\varphi(\gamma^*_\varepsilon(t)) \to 0$ and
$\langle \ddot{\gamma}^*_\varepsilon(t), \dot{\gamma}^*_\varepsilon(t)\rangle \to 0$ along
$\mathcal{N}_{>}(0)$. -/
theorem tendsto_equilibrium_approx_geodesic_nhdsWithin {φ : ℝ³ → ℝ} {p q : ℝ³} {α : ℝ → ℝ}
    {lam : ℝ → ℝ → ℝ} {γ : ℝ → ℝ → ℝ³} {M : ℝ} (hM : 0 ≤ M)
    (heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPdhgEquilibrium φ ε (α ε) p q (lam ε) (γ ε))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hφ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ φ (γ ε t))
    (hlam_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableWithinAt ℝ (lam ε) (Set.Icc 0 1) t)
    (hlam_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |lam ε t| ≤ M)
    (hdlam_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |derivWithin (lam ε) (Set.Icc 0 1) t| ≤ M) :
    Tendsto (fun ε ↦ φ (γ ε t)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ ⟪curveAccel (γ ε) t, curveVel (γ ε) t⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ ↦ |ε| * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul
      tendsto_const_nhds
  have h2 : Tendsto (fun ε : ℝ ↦ |ε| * M ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul
      tendsto_const_nhds
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1),
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2)⟩
  · filter_upwards [heq, hlam_bdd] with ε hε_eq hε_bdd
    rw [Real.norm_eq_abs, equilibrium_phi_eq hε_eq ht, abs_mul]
    exact mul_le_mul_of_nonneg_left hε_bdd (abs_nonneg ε)
  · filter_upwards [heq, hφ, hlam_diff, hlam_bdd, hdlam_bdd] with
      ε hε_eq hε_φ hε_diff hε_bdd hε_dbdd
    rw [Real.norm_eq_abs, equilibrium_inner_curveAccel_curveVel_eq hε_eq ht hε_φ hε_diff,
      abs_mul, abs_mul, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hε_bdd hε_dbdd (abs_nonneg _) hM) (abs_nonneg ε)

/-- Non-vacuity witness for `tendsto_equilibrium_approx_geodesic_nhdsWithin` on the horizontal
plane $\varphi(x) = \langle e_2, x\rangle$ connecting $p = e_0$ to $q = e_1$ along the
straight-line geodesic $\gamma^*(t) = (1 - t)e_0 + t e_1$ with $\lambda^*(t) = 0$ and
$\alpha(\varepsilon) = 3 / (4\varepsilon)$. -/
theorem tendsto_equilibrium_approx_geodesic_horizontal_plane :
    let φ : ℝ³ → ℝ := fun x ↦ ⟪stdBasisVec 2, x⟫_ℝ
    let p : ℝ³ := stdBasisVec 0
    let q : ℝ³ := stdBasisVec 1
    let α : ℝ → ℝ := fun ε ↦ 3 / (4 * ε)
    let lam : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let γ : ℝ → ℝ → ℝ³ := fun _ t ↦ lineInitCurve p q t
    ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ ε > 0, IsPdhgEquilibrium φ ε (α ε) p q (lam ε) (γ ε)) ∧
      Tendsto (fun ε ↦ φ (γ ε t)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ ⟪curveAccel (γ ε) t, curveVel (γ ε) t⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
  intro φ p q α lam γ t ht
  have hγ_C2 : ContDiff ℝ 2 (lineInitCurve p q) := by
    rw [lineInitCurve_def]
    exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  have hacc0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, curveAccel (lineInitCurve p q) s = 0 := fun s hs ↦ by
    rw [curveAccel_eq_deriv_deriv_of_contDiff hs hγ_C2]
    have hvel : deriv (lineInitCurve p q) = fun _ ↦ q - p := funext fun u ↦ by
      have hd : HasDerivAt (lineInitCurve p q) (q - p) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) • p) ((-1 : ℝ) • p) u := by
          simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).smul_const p
        have h2 : HasDerivAt (fun x : ℝ ↦ x • q) ((1 : ℝ) • q) u := by
          simpa using (hasDerivAt_id' u).smul_const q
        exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
      exact hd.deriv
    rw [hvel, deriv_const]
  have heq_all : ∀ ε : ℝ, IsPdhgEquilibrium φ ε (α ε) p q (lam ε) (γ ε) := fun ε ↦ by
    refine isPdhgEquilibrium_iff_multiplier_eq.mpr
      ⟨lineInitCurve_zero p q, lineInitCurve_one p q, continuousOn_const, hγ_C2.contDiffOn,
        fun s hs ↦ ?_⟩
    have hphi : φ (lineInitCurve p q s) = 0 := by
      dsimp only [φ, p, q]
      rw [lineInitCurve_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_stdBasisVec, inner_stdBasisVec]
      norm_num
    dsimp only [lam, γ]
    simp only [mul_zero, zero_smul]
    exact ⟨hphi, hacc0 s hs⟩
  have hconv := tendsto_equilibrium_approx_geodesic_nhdsWithin (M := 0) le_rfl
    (Eventually.of_forall heq_all) ht
    (Eventually.of_forall fun _ ↦ (innerSL ℝ (stdBasisVec 2 : ℝ³)).differentiableAt)
    (Eventually.of_forall fun _ ↦ differentiableWithinAt_const _)
    (Eventually.of_forall fun _ ↦ by simp [lam])
    (Eventually.of_forall fun _ ↦ by simp [lam])
  exact ⟨fun ε _ ↦ heq_all ε, hconv⟩

/-! ### Variational energy identities, Lemma 5 counterexample, and planar repair -/

/-- Differentiating a level-set-preserving perturbation $\varphi(\gamma^*(t) + \delta a(t)) = c$
for $\delta \in (-\delta_0, \delta_0)$ ($\delta_0 > 0$) at $\delta = 0$ yields orthogonality
$\langle \nabla\varphi(\gamma^*(t)), a(t)\rangle = 0$ (Lemma 5). -/
theorem inner_gradient_eq_zero_of_const_constraint_perturbation {φ : ℝ³ → ℝ} {x v : ℝ³} {c δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hφ : DifferentiableAt ℝ φ x)
    (hconst : ∀ δ ∈ Set.Ioo (-δ₀) δ₀, φ (x + δ • v) = c) :
    ⟪gradient φ x, v⟫_ℝ = 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ₀) δ₀ := ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩
  have hline : HasDerivAt (fun δ : ℝ ↦ x + δ • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hφ0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ ℝ³ (gradient φ x)) (x + (0 : ℝ) • v) := by
    simpa using hφ.hasGradientAt.hasFDerivAt
  have hcomp : HasDerivAt (fun δ : ℝ ↦ φ (x + δ • v)) ⟪gradient φ x, v⟫_ℝ 0 := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hφ0.comp_hasDerivAt 0 hline
  have hev : (fun δ : ℝ ↦ φ (x + δ • v)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ c := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with δ hδ using hconst δ hδ
  exact hcomp.unique ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq hev)

/-- Exact quadratic energy identity along any fixed-endpoint tangent perturbation
$a \in C^1([0, 1]; \mathbb{R}^3)$ ($a(0) = a(1) = 0$,
$\langle \nabla\varphi(\gamma^*(t)), a(t)\rangle = 0$) of an equilibrium curve
$(\lambda^*, \gamma^*)$ (Lemma 5):
$\int_0^1 \|\dot{\gamma}^*(t) + \delta\dot{a}(t)\|^2\,dt
= \int_0^1 \|\dot{\gamma}^*(t)\|^2\,dt + \delta^2 \int_0^1 \|\dot{a}(t)\|^2\,dt$. -/
theorem equilibrium_perturbed_energy_eq {φ : ℝ³ → ℝ} {ε α : ℝ} {p q : ℝ³}
    {lam : ℝ → ℝ} {γ a : ℝ → ℝ³} (heq : IsPdhgEquilibrium φ ε α p q lam γ)
    (ha_C1 : ContDiffOn ℝ 1 a (Set.Icc 0 1)) (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (htan : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪gradient φ (γ t), a t⟫_ℝ = 0) (δ : ℝ) :
    ∫ t in (0 : ℝ)..1, ‖curveVel (fun s ↦ γ s + δ • a s) t‖ ^ 2 =
      (∫ t in (0 : ℝ)..1, ‖curveVel γ t‖ ^ 2) + δ ^ 2 * ∫ t in (0 : ℝ)..1, ‖curveVel a t‖ ^ 2 := by
  have hγ_C2 : ContDiffOn ℝ 2 γ (Set.Icc 0 1) := (isPdhgEquilibrium_iff.mp heq).2.2.2.1
  have hγ_C1 : ContDiffOn ℝ 1 γ (Set.Icc 0 1) := hγ_C2.of_le one_le_two
  have hv_int : IntervalIntegrable (fun t ↦ ‖curveVel γ t‖ ^ 2) volume 0 1 :=
    (((continuousOn_curveVel hγ_C1).norm).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hvw_int : IntervalIntegrable (fun t ↦ ⟪curveVel γ t, curveVel a t⟫_ℝ) volume 0 1 :=
    ((continuousOn_curveVel hγ_C1).inner (𝕜 := ℝ)
      (continuousOn_curveVel ha_C1)).intervalIntegrable_of_Icc zero_le_one
  have hw_int : IntervalIntegrable (fun t ↦ ‖curveVel a t‖ ^ 2) volume 0 1 :=
    (((continuousOn_curveVel ha_C1).norm).pow 2).intervalIntegrable_of_Icc zero_le_one
  have horth_acc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪curveAccel γ t, a t⟫_ℝ = 0 := fun t ht ↦ by
    rw [equilibrium_curveAccel_eq heq ht, real_inner_smul_left, htan t ht, mul_zero]
  have hcross : ∫ t in (0 : ℝ)..1, ⟪curveVel γ t, curveVel a t⟫_ℝ = 0 := by
    rw [integral_inner_curveVel_eq_sub hγ_C2 ha_C1, ha0, ha1, inner_zero_right, inner_zero_right,
      sub_self, zero_sub, neg_eq_zero]
    simpa using (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (by rw [uIcc_of_le zero_le_one]; exact fun t ht ↦ horth_acc t ht))
  have hcongr : ∫ t in (0 : ℝ)..1, ‖curveVel (fun s ↦ γ s + δ • a s) t‖ ^ 2 =
      ∫ t in (0 : ℝ)..1, ((‖curveVel γ t‖ ^ 2 + (2 * δ) * ⟪curveVel γ t, curveVel a t⟫_ℝ) +
        δ ^ 2 * ‖curveVel a t‖ ^ 2) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le zero_le_one]; intro t ht
    have hvel : curveVel (fun s ↦ γ s + δ • a s) t = curveVel γ t + δ • curveVel a t := by
      rw [curveVel_add ((hγ_C1 t ht).differentiableWithinAt one_ne_zero)
        (((ha_C1.const_smul δ) t ht).differentiableWithinAt one_ne_zero),
        curveVel_smul δ ((ha_C1 t ht).differentiableWithinAt one_ne_zero)]
    dsimp only
    rw [hvel, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hcongr, intervalIntegral.integral_add (hv_int.add (hvw_int.const_mul _)) (hw_int.const_mul _),
    intervalIntegral.integral_add hv_int (hvw_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcross]
  ring

/-- First and second variation of the perturbed energy functional
$J(\delta) = \int_0^1 \|\dot{\gamma}^*(t) + \delta\dot{a}(t)\|^2\,dt$ along a fixed-endpoint
tangent perturbation of an equilibrium curve $(\lambda^*, \gamma^*)$ (Lemma 5):
$J'(0) = 0$ and $J''(\delta) = 2\int_0^1 \|\dot{a}(t)\|^2\,dt \ge 0$. -/
theorem equilibrium_first_and_second_variation_perturbed_energy {φ : ℝ³ → ℝ} {ε α : ℝ}
    {p q : ℝ³} {lam : ℝ → ℝ} {γ a : ℝ → ℝ³} (heq : IsPdhgEquilibrium φ ε α p q lam γ)
    (ha_C1 : ContDiffOn ℝ 1 a (Set.Icc 0 1)) (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (htan : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪gradient φ (γ t), a t⟫_ℝ = 0) :
    HasDerivAt (fun δ : ℝ ↦ ∫ t in (0 : ℝ)..1, ‖curveVel (fun s ↦ γ s + δ • a s) t‖ ^ 2) 0 0 ∧
      ∀ δ : ℝ, HasDerivAt
        (fun u : ℝ ↦ 2 * u * ∫ t in (0 : ℝ)..1, ‖curveVel a t‖ ^ 2)
        (2 * ∫ t in (0 : ℝ)..1, ‖curveVel a t‖ ^ 2) δ ∧
        0 ≤ 2 * ∫ t in (0 : ℝ)..1, ‖curveVel a t‖ ^ 2 := by
  simp_rw [equilibrium_perturbed_energy_eq heq ha_C1 ha0 ha1 htan]
  set E₀ := ∫ t in (0 : ℝ)..1, ‖curveVel γ t‖ ^ 2
  set Ea := ∫ t in (0 : ℝ)..1, ‖curveVel a t‖ ^ 2
  refine ⟨?_, fun δ ↦ ⟨?_, ?_⟩⟩
  · have hsq0 : HasDerivAt (fun u : ℝ ↦ u ^ 2) 0 (0 : ℝ) := by
      convert (hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ)) using 1
      · ext u; simp [sq]
      · ring
    exact ((hsq0.mul_const Ea).const_add E₀).congr_deriv (by ring)
  · simpa using ((hasDerivAt_id' δ).const_mul 2).mul_const Ea
  · exact mul_nonneg zero_le_two
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)

/-- Variational minimality along constraint-preserving perturbations (Lemma 5): if
$(\lambda^*, \gamma^*)$ is an equilibrium solution and $a \in C^1([0, 1]; \mathbb{R}^3)$ satisfies
$a(0) = a(1) = 0$ and $\varphi(\gamma^*(t) + \delta a(t)) = \varepsilon\lambda^*(t)$ for
$\delta \in (-\delta_0, \delta_0)$ ($\delta_0 > 0$), then $\delta = 0$ globally minimizes
$\delta \mapsto \int_0^1 \|\dot{\gamma}^*(t) + \delta\dot{a}(t)\|^2\,dt$ over $\mathbb{R}$. -/
theorem equilibrium_minimizes_perturbed_energy {φ : ℝ³ → ℝ} {ε α δ₀ : ℝ} {p q : ℝ³}
    {lam : ℝ → ℝ} {γ a : ℝ → ℝ³} (heq : IsPdhgEquilibrium φ ε α p q lam γ)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ (γ t))
    (ha_C1 : ContDiffOn ℝ 1 a (Set.Icc 0 1)) (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (hδ₀ : 0 < δ₀)
    (hconst : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (-δ₀) δ₀,
      φ (γ t + δ • a t) = ε * lam t) (δ : ℝ) :
    ∫ t in (0 : ℝ)..1, ‖curveVel γ t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖curveVel (fun s ↦ γ s + δ • a s) t‖ ^ 2 := by
  have htan : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪gradient φ (γ t), a t⟫_ℝ = 0 := fun t ht ↦
    inner_gradient_eq_zero_of_const_constraint_perturbation hδ₀ (hφ t ht) (hconst t ht)
  rw [equilibrium_perturbed_energy_eq heq ha_C1 ha0 ha1 htan δ]
  have hnn : 0 ≤ δ ^ 2 * ∫ t in (0 : ℝ)..1, ‖curveVel a t‖ ^ 2 :=
    mul_nonneg (sq_nonneg δ) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  linarith

private lemma gradient_halfNormSqSubOne_eq (x : ℝ³) :
    gradient (fun y : ℝ³ ↦ (1 / 2 : ℝ) * (‖y‖ ^ 2 - 1)) x = x := by
  have hfd : HasFDerivAt (fun y : ℝ³ ↦ (1 / 2 : ℝ) * (‖y‖ ^ 2 - 1))
      (InnerProductSpace.toDual ℝ ℝ³ x) x := by
    have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1 : ℝ)).const_mul
      (1 / 2 : ℝ)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma norm_sq_smul_e0_add_smul_e1 (a b : ℝ) :
    ‖a • (stdBasisVec 0 : ℝ³) + b • stdBasisVec 1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_stdBasisVec, norm_stdBasisVec,
    real_inner_smul_left, real_inner_smul_right, inner_stdBasisVec]
  norm_num

private lemma norm_planarGreatCircle (θ t : ℝ) : ‖planarGreatCircle θ t‖ = 1 := by
  have hsq : ‖planarGreatCircle θ t‖ ^ 2 = 1 := by
    rw [planarGreatCircle_apply, norm_sq_smul_e0_add_smul_e1, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (planarGreatCircle θ t)]

private lemma contDiff_planarGreatCircle (θ : ℝ) : ContDiff ℝ ⊤ (planarGreatCircle θ) := by
  rw [planarGreatCircle_def]
  exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)

private lemma hasDerivAt_planarGreatCircle (θ t : ℝ) :
    HasDerivAt (planarGreatCircle θ)
      ((-θ * Real.sin (θ * t)) • stdBasisVec 0 + (θ * Real.cos (θ * t)) • stdBasisVec 1) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ θ * s) θ t := by simpa using (hasDerivAt_id' t).const_mul θ
  have hcos := ((Real.hasDerivAt_cos (θ * t)).comp t hmul).congr_deriv
    (show -Real.sin (θ * t) * θ = -θ * Real.sin (θ * t) by ring)
  have hsin := ((Real.hasDerivAt_sin (θ * t)).comp t hmul).congr_deriv
    (show Real.cos (θ * t) * θ = θ * Real.cos (θ * t) by ring)
  exact (hcos.smul_const (stdBasisVec 0)).add (hsin.smul_const (stdBasisVec 1))

private lemma norm_curveVel_planarGreatCircle {θ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖curveVel (planarGreatCircle θ) t‖ = |θ| := by
  have hvel : curveVel (planarGreatCircle θ) t =
      (-θ * Real.sin (θ * t)) • stdBasisVec 0 + (θ * Real.cos (θ * t)) • stdBasisVec 1 := by
    rw [curveVel_eq_deriv_of_differentiableAt ht
      (hasDerivAt_planarGreatCircle θ t).differentiableAt, (hasDerivAt_planarGreatCircle θ t).deriv]
  have hsq : ‖curveVel (planarGreatCircle θ) t‖ ^ 2 = θ ^ 2 := by
    rw [hvel, norm_sq_smul_e0_add_smul_e1]
    linear_combination θ ^ 2 * Real.sin_sq_add_cos_sq (θ * t)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hsq

private lemma curveAccel_planarGreatCircle {θ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveAccel (planarGreatCircle θ) t = -(θ ^ 2) • planarGreatCircle θ t := by
  rw [curveAccel_eq_deriv_deriv_of_contDiff ht ((contDiff_planarGreatCircle θ).of_le le_top),
    show deriv (planarGreatCircle θ) = fun s ↦
      (-θ * Real.sin (θ * s)) • (stdBasisVec 0 : ℝ³) +
        (θ * Real.cos (θ * s)) • stdBasisVec 1 from
      funext fun s ↦ (hasDerivAt_planarGreatCircle θ s).deriv]
  have hmul : HasDerivAt (fun s : ℝ ↦ θ * s) θ t := by simpa using (hasDerivAt_id' t).const_mul θ
  have h1 := (((Real.hasDerivAt_sin (θ * t)).comp t hmul).const_mul (-θ)).congr_deriv
    (show -θ * (Real.cos (θ * t) * θ) = -(θ ^ 2) * Real.cos (θ * t) by ring)
  have h2 := (((Real.hasDerivAt_cos (θ * t)).comp t hmul).const_mul θ).congr_deriv
    (show θ * (-Real.sin (θ * t) * θ) = -(θ ^ 2) * Real.sin (θ * t) by ring)
  have hd : HasDerivAt (fun s ↦ (-θ * Real.sin (θ * s)) • (stdBasisVec 0 : ℝ³) +
      (θ * Real.cos (θ * s)) • stdBasisVec 1)
      ((-(θ ^ 2) * Real.cos (θ * t)) • stdBasisVec 0 +
        (-(θ ^ 2) * Real.sin (θ * t)) • stdBasisVec 1) t :=
    (h1.smul_const (stdBasisVec 0)).add (h2.smul_const (stdBasisVec 1))
  rw [hd.deriv, planarGreatCircle_apply, smul_add, smul_smul, smul_smul]

private lemma isLevelSetTubeRegular_halfNormSqSubOne_quarter :
    IsLevelSetTubeRegular (fun x : ℝ³ ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)) (1 / 4) (1 / 2) := by
  let φ : ℝ³ → ℝ := fun x ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)
  have hC2 : ContDiff ℝ 2 φ :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)
  refine isLevelSetTubeRegular_iff.mpr ⟨by norm_num, by norm_num, hC2.contDiffOn, fun x hx ↦ ?_⟩
  have htube : |(1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)| ≤ 1 / 4 := mem_closedTube_iff.mp hx
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htube
  have htube_le : |‖x‖ ^ 2 - 1| ≤ 1 / 2 := by linarith
  rw [abs_le] at htube_le
  have hnorm_sq : 1 / 2 ≤ ‖x‖ ^ 2 := by linarith [htube_le.1]
  refine ⟨by rw [show gradient φ x = x from gradient_halfNormSqSubOne_eq x]; exact hnorm_sq, ?_⟩
  rw [← norm_fderiv_gradient_eq_norm_toEuclideanCLM_euclideanHessian hC2.contDiffAt,
    show gradient φ = id from funext gradient_halfNormSqSubOne_eq, fderiv_id]
  have hid_le : ‖ContinuousLinearMap.id ℝ ℝ³‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  nlinarith

/-- **Case-2 Refutation of Lemma 5 (`arXiv:2601.23244v1`, Section 3.2, `ll. 479–532`).**

On Remark 6's quadratic sphere $\varphi(x) = \frac{1}{2}(\|x\|^2 - 1)$, for every
$0 \le \varepsilon < 2 / (9\pi^2)$ and $\alpha \in \mathbb{R}$, with
$R = \sqrt{1 - \frac{9\pi^2}{2}\varepsilon} > 0$, $p = R e_0$, $q = R e_1$,
$\lambda^*(t) = -9\pi^2 / 4$, the $3\pi/2$ great-circle arc
$\gamma^*(t) = R\,\mathrm{planarGreatCircle}(-3\pi / 2)(t)$ is an equilibrium solution
(`IsPdhgEquilibrium φ ε α p q lam* γ*`), yet the $\pi/2$ great-circle arc
$\eta(t) = R\,\mathrm{planarGreatCircle}(\pi / 2)(t)$ is a smooth $C^2([0, 1])$ curve sharing
endpoints $p, q$ and satisfying the exact constraint $\varphi(\eta(t)) = \varepsilon\lambda^*(t)$
for all $t \in [0, 1]$ with strictly smaller kinetic energy
$\int_0^1 \|\dot{\eta}(t)\|^2\,dt < \int_0^1 \|\dot{\gamma}^*(t)\|^2\,dt$. -/
theorem lemma5_nonminimal_equilibrium_counterexample :
    let φ : ℝ³ → ℝ := fun x ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)
    ∀ (ε α : ℝ), 0 ≤ ε → ε < 2 / (9 * Real.pi ^ 2) →
      let R := Real.sqrt (1 - (9 * Real.pi ^ 2 / 2) * ε)
      let p : ℝ³ := R • stdBasisVec 0
      let q : ℝ³ := R • stdBasisVec 1
      let lamStar : ℝ → ℝ := fun _ ↦ -(9 * Real.pi ^ 2 / 4)
      let γStar : ℝ → ℝ³ := fun t ↦ R • planarGreatCircle (-(3 * Real.pi / 2)) t
      let η : ℝ → ℝ³ := fun t ↦ R • planarGreatCircle (Real.pi / 2) t
      0 < R ∧
        IsPdhgEquilibrium φ ε α p q lamStar γStar ∧
        (ContDiffOn ℝ 2 η (Set.Icc 0 1) ∧ η 0 = p ∧ η 1 = q ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (η t) = ε * lamStar t) ∧
        (∫ t in (0 : ℝ)..1, ‖curveVel η t‖ ^ 2) <
          ∫ t in (0 : ℝ)..1, ‖curveVel γStar t‖ ^ 2 ∧
        ¬ (∀ ξ : ℝ → ℝ³, ContDiffOn ℝ 1 ξ (Set.Icc 0 1) → ξ 0 = p → ξ 1 = q →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, φ (ξ t) = ε * lamStar t) →
          ∫ t in (0 : ℝ)..1, ‖curveVel γStar t‖ ^ 2 ≤
            ∫ t in (0 : ℝ)..1, ‖curveVel ξ t‖ ^ 2) := by
  intro φ ε α _ hε_lt R p q lamStar γStar η
  have hpi2_pos : 0 < 9 * Real.pi ^ 2 := by positivity
  have hrad_pos : 0 < 1 - (9 * Real.pi ^ 2 / 2) * ε := by
    have hmul : (9 * Real.pi ^ 2 / 2) * ε < 1 := by
      calc (9 * Real.pi ^ 2 / 2) * ε
          < (9 * Real.pi ^ 2 / 2) * (2 / (9 * Real.pi ^ 2)) :=
            mul_lt_mul_of_pos_left hε_lt (by positivity)
        _ = 1 := by field_simp [hpi2_pos.ne']
    linarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hR_sq : R ^ 2 = 1 - (9 * Real.pi ^ 2 / 2) * ε := Real.sq_sqrt hrad_pos.le
  have hphi_circle : ∀ θ t : ℝ, φ (R • planarGreatCircle θ t) = ε * lamStar t := fun θ t ↦ by
    dsimp only [φ, lamStar]
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, norm_planarGreatCircle, mul_one, hR_sq]
    ring
  have hγ_C2 : ContDiff ℝ 2 γStar :=
    (contDiff_const (c := R)).smul ((contDiff_planarGreatCircle (-(3 * Real.pi / 2))).of_le le_top)
  have hη_C2 : ContDiff ℝ 2 η :=
    (contDiff_const (c := R)).smul ((contDiff_planarGreatCircle (Real.pi / 2)).of_le le_top)
  have hγ0 : γStar 0 = p := by simp [γStar, p, planarGreatCircle_apply]
  have hγ1 : γStar 1 = q := by
    dsimp only [γStar, q]
    rw [planarGreatCircle_apply, show -(3 * Real.pi / 2) * 1 = Real.pi / 2 - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_smul, one_smul, zero_add]
  have hη0 : η 0 = p := by simp [η, p, planarGreatCircle_apply]
  have hη1 : η 1 = q := by simp [η, q, planarGreatCircle_apply]
  have heq : IsPdhgEquilibrium φ ε α p q lamStar γStar := by
    refine isPdhgEquilibrium_iff_multiplier_eq.mpr
      ⟨hγ0, hγ1, continuousOn_const, hγ_C2.contDiffOn, fun t ht ↦ ⟨hphi_circle _ t, ?_⟩⟩
    have hacc : curveAccel γStar t =
        R • curveAccel (planarGreatCircle (-(3 * Real.pi / 2))) t :=
      curveAccel_smul R ht ((contDiff_planarGreatCircle _).of_le le_top).contDiffOn
    rw [hacc, curveAccel_planarGreatCircle ht, gradient_halfNormSqSubOne_eq]
    dsimp only [γStar, lamStar]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have henergy_eq : ∀ θ : ℝ,
      ∫ t in (0 : ℝ)..1, ‖curveVel (fun s ↦ R • planarGreatCircle θ s) t‖ ^ 2 =
        R ^ 2 * θ ^ 2 := fun θ ↦ by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ‖curveVel (fun s ↦ R • planarGreatCircle θ s) t‖ ^ 2 = R ^ 2 * θ ^ 2 := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      have hvel : curveVel (fun s ↦ R • planarGreatCircle θ s) t =
          R • curveVel (planarGreatCircle θ) t :=
        curveVel_smul R (hasDerivAt_planarGreatCircle θ t).differentiableAt.differentiableWithinAt
      rw [hvel, norm_smul, Real.norm_of_nonneg hR_pos.le, norm_curveVel_planarGreatCircle ht,
        mul_pow, sq_abs]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      one_smul]
  have hlt : (∫ t in (0 : ℝ)..1, ‖curveVel η t‖ ^ 2) <
      ∫ t in (0 : ℝ)..1, ‖curveVel γStar t‖ ^ 2 := by
    dsimp only [η, γStar]
    rw [henergy_eq (Real.pi / 2), henergy_eq (-(3 * Real.pi / 2))]
    have hR_sq_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
    have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith
  have hnot_min : ¬ (∀ ξ : ℝ → ℝ³, ContDiffOn ℝ 1 ξ (Set.Icc 0 1) → ξ 0 = p → ξ 1 = q →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, φ (ξ t) = ε * lamStar t) →
      ∫ t in (0 : ℝ)..1, ‖curveVel γStar t‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..1, ‖curveVel ξ t‖ ^ 2) := fun hmin ↦
    not_lt_of_ge (hmin η (hη_C2.contDiffOn.of_le one_le_two) hη0 hη1 fun t _ ↦ hphi_circle _ t)
      hlt
  exact ⟨hR_pos, heq, ⟨hη_C2.contDiffOn, hη0, hη1, fun t _ ↦ hphi_circle _ t⟩, hlt, hnot_min⟩

/-- Unconditional joint standing-hypothesis non-vacuity witness for Lemma 5 at
$\varepsilon = 1/1000$, $\alpha = 3/4$, and tube parameters $(a, \nu) = (1/4, 1/2)$ on
$\varphi(x) = \frac{1}{2}(\|x\|^2 - 1)$. -/
theorem lemma5_standing_hypotheses_nonvacuous :
    let φ : ℝ³ → ℝ := fun x ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)
    let ε : ℝ := 1 / 1000
    let α : ℝ := 3 / 4
    let R := Real.sqrt (1 - (9 * Real.pi ^ 2 / 2) * ε)
    let p : ℝ³ := R • stdBasisVec 0
    let q : ℝ³ := R • stdBasisVec 1
    let lamStar : ℝ → ℝ := fun _ ↦ -(9 * Real.pi ^ 2 / 4)
    let γStar : ℝ → ℝ³ := fun t ↦ R • planarGreatCircle (-(3 * Real.pi / 2)) t
    let η : ℝ → ℝ³ := fun t ↦ R • planarGreatCircle (Real.pi / 2) t
    0 < R ∧
      IsLevelSetTubeRegular φ (1 / 4) (1 / 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γStar t ∈ closedTube φ (1 / 4)) ∧
      IsPdhgEquilibrium φ ε α p q lamStar γStar ∧
      (ContDiffOn ℝ 2 η (Set.Icc 0 1) ∧ η 0 = p ∧ η 1 = q ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (η t) = ε * lamStar t) ∧
      (∫ t in (0 : ℝ)..1, ‖curveVel η t‖ ^ 2) <
        ∫ t in (0 : ℝ)..1, ‖curveVel γStar t‖ ^ 2 := by
  intro φ ε α R p q lamStar γStar η
  have hpi4 := Real.pi_lt_four
  have hpi_sq : 9 * Real.pi ^ 2 < 144 := by nlinarith [Real.pi_pos]
  have hε_lt : ε < 2 / (9 * Real.pi ^ 2) := by
    rw [lt_div_iff₀ (by positivity : 0 < 9 * Real.pi ^ 2)]
    dsimp only [ε]
    linarith
  obtain ⟨hR, heq, hη, hlt, _⟩ :=
    lemma5_nonminimal_equilibrium_counterexample ε α (by norm_num) hε_lt
  refine ⟨hR, isLevelSetTubeRegular_halfNormSqSubOne_quarter, fun t ht ↦ ?_, heq, hη, hlt⟩
  dsimp only [φ, γStar]
  rw [mem_closedTube_iff, equilibrium_phi_eq heq ht]
  dsimp only [ε, lamStar]
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos (by positivity)]
  linarith

/-- Sharp affine/planar repair of Lemma 5: when $\varphi(x) = \langle a_0, x\rangle + b_0$ is
affine on $\mathbb{R}^3$, every PDHG equilibrium $(\lambda^*, \gamma^*)$ globally minimizes
$\int_0^1 \|\dot{\eta}(t)\|^2\,dt$ over all $C^1([0, 1]; \mathbb{R}^3)$ curves $\eta$ sharing
endpoints $p, q$ and satisfying $\varphi(\eta(t)) = \varepsilon\lambda^*(t)$ on $[0, 1]$. -/
theorem equilibrium_minimizes_planar_energy (a₀ : ℝ³) (b₀ : ℝ)
    {ε α : ℝ} {p q : ℝ³} {lam : ℝ → ℝ} {γ : ℝ → ℝ³}
    (heq : IsPdhgEquilibrium (fun x : ℝ³ ↦ ⟪a₀, x⟫_ℝ + b₀) ε α p q lam γ)
    {η : ℝ → ℝ³} (hη_C1 : ContDiffOn ℝ 1 η (Set.Icc 0 1))
    (hη0 : η 0 = p) (hη1 : η 1 = q)
    (hcon : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun x : ℝ³ ↦ ⟪a₀, x⟫_ℝ + b₀) (η t) = ε * lam t) :
    ∫ t in (0 : ℝ)..1, ‖curveVel γ t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖curveVel η t‖ ^ 2 := by
  let φ : ℝ³ → ℝ := fun x ↦ ⟪a₀, x⟫_ℝ + b₀
  have hgrad : ∀ x : ℝ³, gradient φ x = a₀ := fun x ↦ by
    have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ ℝ³ a₀) x := by
      refine ((innerSL ℝ a₀).hasFDerivAt.add_const b₀).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  obtain ⟨hγ0, hγ1, _, hγ_C2, _⟩ := isPdhgEquilibrium_iff_multiplier_eq.mp heq
  let a : ℝ → ℝ³ := fun t ↦ η t - γ t
  have ha_C1 : ContDiffOn ℝ 1 a (Set.Icc 0 1) := hη_C1.sub (hγ_C2.of_le one_le_two)
  have ha0 : a 0 = 0 := by simp [a, hη0, hγ0]
  have ha1 : a 1 = 0 := by simp [a, hη1, hγ1]
  have htan : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪gradient φ (γ t), a t⟫_ℝ = 0 := fun t ht ↦ by
    rw [hgrad (γ t), inner_sub_right]
    have h1 := hcon t ht
    have h2 := equilibrium_phi_eq heq ht
    dsimp only [φ] at h1 h2
    linarith
  have heq_en := equilibrium_perturbed_energy_eq heq ha_C1 ha0 ha1 htan 1
  have hη_eq : (fun s ↦ γ s + (1 : ℝ) • a s) = η := funext fun s ↦ by simp [a]
  rw [hη_eq] at heq_en
  have hnn : 0 ≤ (1 : ℝ) ^ 2 * ∫ t in (0 : ℝ)..1, ‖curveVel a t‖ ^ 2 :=
    mul_nonneg (sq_nonneg 1) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  linarith

end Papers.arxiv_2601_23244
