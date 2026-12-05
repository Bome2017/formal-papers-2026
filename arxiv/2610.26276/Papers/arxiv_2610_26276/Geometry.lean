module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, Tapio Helin, Sean Holman,
   Shubham R. Jathar, Jesse Railo, "Singular Stability Estimates for Passive Gamma Emission
   Tomography of Spent Nuclear Fuel", arXiv:2610.26276, https://arxiv.org/abs/2610.26276.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.RealPlanar
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Measurement Geometry, Directions, and Rod Tangencies

Formalizes the planar disk-rod geometry $\mathcal{G}$, angular parametrizations on
$(\mathbb{R}/2\pi\mathbb{Z})^2$, tangential projections, inward-pointing property, simple
tangencies, singular side sign, and uniform tangency-length bounds from Section 2 of
`arXiv:2610.26276` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26276.RodGeometry`
- `Papers.arxiv_2610_26276.dirVec`, `Papers.arxiv_2610_26276.perpVec`
- `Papers.arxiv_2610_26276.RodGeometry.tangencySet`
- `Papers.arxiv_2610_26276.RodGeometry.simpleTangencySet`
- `Papers.arxiv_2610_26276.RodGeometry.singSide`
- `Papers.arxiv_2610_26276.RodGeometry.Lmin`, `Papers.arxiv_2610_26276.RodGeometry.Lmax`

## Source correspondence

- `Article.tex:291-334` (`\label{sec:prelim}`, `\eqref{eq:domain}`, `\eqref{eq:t_n_def}`,
  `\eqref{eq:tangency_manifold}`): `RodGeometry`, `omegaBall`, `rodBall`, `tProjReal`, `nProjReal`,
  `tangencySet`, `tangencyPoint`.
- `Article.tex:387-417` (`\label{def:simple_tangency}`, `\eqref{eq:L_bounds}`):
  `simpleTangencySet`, `Lmin`, `Lmax`, `Lmin_le_tProjReal`, `tProjReal_le_Lmax`.
- `Article.tex:437-449` (`\eqref{eq:sing_side}`): `singSide`, `circleSingSide`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26276

open InnerProductSpace MeasureTheory Real

section Geometry

/-- Planar fuel-assembly geometry $\mathcal{G} = (r_{\mathrm{out}}, r, \{c_q\}_{q=1}^K)$
with $K \ge 2$ pairwise disjoint closed disks in $B(0, r_{\mathrm{out}})$. -/
structure RodGeometry where
  /-- Outer detector-ring radius $r_{\mathrm{out}} > 0$. -/
  rOut : ℝ
  /-- Common rod radius $r > 0$. -/
  r : ℝ
  /-- Number of rods $K \ge 2$. -/
  K : ℕ
  /-- Rod center coordinates $c_q \in \mathbb{R}^2$. -/
  centers : Fin K → EuclideanSpace ℝ (Fin 2)
  /-- Positivity of the outer radius. -/
  rOut_pos : 0 < rOut
  /-- Positivity of the common rod radius. -/
  r_pos : 0 < r
  /-- At least two rods are present. -/
  two_le_K : 2 ≤ K
  /-- Each closed rod disk lies strictly inside $\Omega = B(0, r_{\mathrm{out}})$. -/
  centers_in_ball : ∀ q : Fin K, ‖centers q‖ + r < rOut
  /-- Distinct closed rod disks are pairwise disjoint. -/
  centers_pairwise_disjoint : ∀ p q : Fin K, p ≠ q → 2 * r < ‖centers p - centers q‖

namespace RodGeometry
variable (G : RodGeometry)
/-- Positivity of the rod count $K$. -/
theorem K_pos : 0 < G.K := lt_of_lt_of_le (by norm_num) G.two_le_K
/-- `NeZero G.K` from $2 \le G.K$. -/
theorem neZero_K : NeZero G.K := ⟨G.K_pos.ne'⟩
/-- Nonemptiness of `Fin G.K`. -/
theorem nonempty_fin_K : Nonempty (Fin G.K) := ⟨⟨0, G.K_pos⟩⟩
/-- Outer open domain $\Omega = B(0, r_{\mathrm{out}}) \subset \mathbb{R}^2$. -/
noncomputable def omegaBall : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 G.rOut
/-- Unfolding of `RodGeometry.omegaBall`. -/
theorem omegaBall_def : G.omegaBall = Metric.ball 0 G.rOut := by rfl
/-- Membership characterization for `RodGeometry.omegaBall`. -/
@[simp, grind =] theorem mem_omegaBall_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ G.omegaBall ↔ ‖x‖ < G.rOut := by simp [omegaBall_def]
/-- Open rod disk $B_q = B(c_q, r)$. -/
noncomputable def rodBall (q : Fin G.K) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (G.centers q) G.r
/-- Function-level unfolding of `RodGeometry.rodBall`. -/
theorem rodBall_def : G.rodBall = fun q ↦ Metric.ball (G.centers q) G.r := by rfl
/-- Membership characterization for `RodGeometry.rodBall`. -/
@[simp, grind =] theorem mem_rodBall_iff (q : Fin G.K) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ G.rodBall q ↔ ‖x - G.centers q‖ < G.r := by simp [rodBall_def, dist_eq_norm]
/-- Closed rod disk $\overline{B_q} = \overline{B(c_q, r)}$. -/
noncomputable def rodClosedBall (q : Fin G.K) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (G.centers q) G.r
/-- Function-level unfolding of `RodGeometry.rodClosedBall`. -/
theorem rodClosedBall_def :
    G.rodClosedBall = fun q ↦ Metric.closedBall (G.centers q) G.r := by rfl
/-- Membership characterization for `RodGeometry.rodClosedBall`. -/
@[simp, grind =] theorem mem_rodClosedBall_iff (q : Fin G.K) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ G.rodClosedBall q ↔ ‖x - G.centers q‖ ≤ G.r := by simp [rodClosedBall_def, dist_eq_norm]
/-- Moderator region $\Omega_0 = \Omega \setminus \bigcup_{q=1}^K \overline{B_q}$. -/
noncomputable def moderatorRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  G.omegaBall \ ⋃ q, G.rodClosedBall q
/-- Unfolding of `RodGeometry.moderatorRegion`. -/
theorem moderatorRegion_def : G.moderatorRegion = G.omegaBall \ ⋃ q, G.rodClosedBall q := by rfl
/-- Membership characterization for `RodGeometry.moderatorRegion`. -/
@[simp, grind =] theorem mem_moderatorRegion_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ G.moderatorRegion ↔ x ∈ G.omegaBall ∧ ∀ q : Fin G.K, x ∉ G.rodClosedBall q := by
  simp only [moderatorRegion_def, Set.mem_sdiff, Set.mem_iUnion, not_exists]
end RodGeometry

/-- Containment $\overline{B(c, r)} \subset B(0, r_{\mathrm{out}})$ iff
$\|c\| + r < r_{\mathrm{out}}$ for $r \ge 0$. -/
theorem rodClosedBall_subset_iff {c : EuclideanSpace ℝ (Fin 2)} {r rOut : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall c r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) rOut ↔ ‖c‖ + r < rOut := by
  refine ⟨fun hsub ↦ ?_, fun hlt x hx ↦ ?_⟩
  · by_cases hc : c = 0
    · subst hc; have hnr : ‖r • (unitCircleMap 0).1‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
          mem_sphere_zero_iff_norm.mp (unitCircleMap 0).2, mul_one]
      have hx' := hsub (Metric.mem_closedBall.mpr (by rw [dist_zero_right, hnr]))
      rw [Metric.mem_ball, dist_zero_right, hnr] at hx'; simpa using hx'
    · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
      let x := (1 + r / ‖c‖) • c
      have hx' := hsub (Metric.mem_closedBall.mpr (show dist x c ≤ r by
        rw [dist_eq_norm, show x - c = (r / ‖c‖) • c by dsimp [x]; module, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hcn.le), div_mul_cancel₀ _ hcn.ne']))
      rw [Metric.mem_ball, dist_zero_right, show ‖x‖ = ‖c‖ + r by
        dsimp [x]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul, one_mul,
          div_mul_cancel₀ _ hcn.ne']] at hx'; exact hx'
  · rw [Metric.mem_closedBall, dist_eq_norm] at hx; rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (by simpa using norm_add_le (x - c) c) (by linarith)

/-- Disjointness of two closed disks of radius $r \ge 0$ iff $2r < \|c_1 - c_2\|$. -/
theorem disjoint_rodClosedBall_iff {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    Disjoint (Metric.closedBall c₁ r) (Metric.closedBall c₂ r) ↔ 2 * r < ‖c₁ - c₂‖ := by
  refine ⟨fun hdisj ↦ ?_, fun hlt ↦
      Metric.closedBall_disjoint_closedBall (by rw [dist_eq_norm]; linarith)⟩
  by_contra hle; push Not at hle
  by_cases hdist : ‖c₁ - c₂‖ ≤ r
  · exact (Set.disjoint_left.mp hdisj (Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm, norm_sub_rev]; exact hdist))) (Metric.mem_closedBall_self hr)
  · push Not at hdist; have hdpos : 0 < ‖c₁ - c₂‖ := lt_of_le_of_lt hr hdist
    let x := c₁ + (r / ‖c₁ - c₂‖) • (c₂ - c₁)
    refine (Set.disjoint_left.mp hdisj (Metric.mem_closedBall.mpr (show dist x c₁ ≤ r by
      rw [dist_eq_norm, show x - c₁ = (r / ‖c₁ - c₂‖) • (c₂ - c₁) by dsimp [x]; module, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hdpos.le), norm_sub_rev c₂ c₁,
        div_mul_cancel₀ _ hdpos.ne']))) ?_
    have hc : 0 ≤ 1 - r / ‖c₁ - c₂‖ := sub_nonneg.mpr ((div_le_one hdpos).mpr hdist.le)
    rw [Metric.mem_closedBall, dist_eq_norm, show x - c₂ = (1 - r / ‖c₁ - c₂‖) • (c₁ - c₂) by
      dsimp [x]; module, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, sub_mul, one_mul,
      div_mul_cancel₀ _ hdpos.ne']; linarith

namespace RodGeometry
variable (G : RodGeometry)
/-- Each closed rod disk $\overline{B_q}$ is contained in $\Omega$. -/
theorem rodClosedBall_subset_omegaBall (q : Fin G.K) : G.rodClosedBall q ⊆ G.omegaBall := by
  rw [rodClosedBall_def, omegaBall_def, rodClosedBall_subset_iff G.r_pos.le]
  exact G.centers_in_ball q
/-- Any point of a closed rod disk lies in $\Omega$. -/
theorem mem_omegaBall_of_mem_rodClosedBall (q : Fin G.K) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ G.rodClosedBall q) : x ∈ G.omegaBall := G.rodClosedBall_subset_omegaBall q hx
/-- Open rod disks are contained in closed rod disks. -/
theorem rodBall_subset_rodClosedBall (q : Fin G.K) : G.rodBall q ⊆ G.rodClosedBall q := by
  rw [rodBall_def, rodClosedBall_def]; exact Metric.ball_subset_closedBall
/-- Distinct closed rod disks are disjoint. -/
theorem disjoint_rodClosedBall {p q : Fin G.K} (hpq : p ≠ q) :
    Disjoint (G.rodClosedBall p) (G.rodClosedBall q) := by
  rw [rodClosedBall_def, disjoint_rodClosedBall_iff G.r_pos.le]
  exact G.centers_pairwise_disjoint p q hpq
/-- Each open rod disk has strictly positive Lebesgue volume. -/
theorem volume_rodBall_pos (q : Fin G.K) : 0 < volume (G.rodBall q) := by
  rw [rodBall_def]; exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr G.r_pos)
/-- Measurability of $\Omega$. -/
theorem measurableSet_omegaBall : MeasurableSet G.omegaBall := by
  rw [omegaBall_def]; exact measurableSet_ball
/-- Measurability of $B_q$. -/
theorem measurableSet_rodBall (q : Fin G.K) : MeasurableSet (G.rodBall q) := by
  rw [rodBall_def]; exact measurableSet_ball
/-- Measurability of $\overline{B_q}$. -/
theorem measurableSet_rodClosedBall (q : Fin G.K) : MeasurableSet (G.rodClosedBall q) := by
  rw [rodClosedBall_def]; exact measurableSet_closedBall
/-- Measurability of $\Omega_0$. -/
theorem measurableSet_moderatorRegion : MeasurableSet G.moderatorRegion := by
  rw [moderatorRegion_def]; exact G.measurableSet_omegaBall.diff
    (MeasurableSet.iUnion fun q ↦ G.measurableSet_rodClosedBall q)
end RodGeometry
end Geometry

section DirectionsAndLines

/-- Unit direction vector $\theta(\omega) = (\cos\omega, \sin\omega) \in \mathbb{S}^1$. -/
noncomputable def dirVec (ω : ℝ) : EuclideanSpace ℝ (Fin 2) := (unitCircleMap ω).1
/-- Pointwise evaluation of `dirVec`. -/
theorem dirVec_apply (ω : ℝ) : dirVec ω = (unitCircleMap ω).1 := by rfl
/-- Zeroth coordinate $\cos\omega$ of `dirVec`. -/
@[simp, grind =] theorem dirVec_ofLp_zero (ω : ℝ) : (dirVec ω).ofLp 0 = Real.cos ω := by
  rw [dirVec_apply, unitCircleMap_ofLp_zero]
/-- First coordinate $\sin\omega$ of `dirVec`. -/
@[simp, grind =] theorem dirVec_ofLp_one (ω : ℝ) : (dirVec ω).ofLp 1 = Real.sin ω := by
  rw [dirVec_apply, unitCircleMap_ofLp_one]
/-- Counterclockwise unit normal $\theta^\perp(\omega) = (-\sin\omega, \cos\omega)$. -/
noncomputable def perpVec (ω : ℝ) : EuclideanSpace ℝ (Fin 2) := perpUnit2 (dirVec ω)
/-- Pointwise evaluation of `perpVec`. -/
theorem perpVec_apply (ω : ℝ) : perpVec ω = perpUnit2 (dirVec ω) := by rfl
/-- Zeroth coordinate $-\sin\omega$ of `perpVec`. -/
@[simp, grind =] theorem perpVec_ofLp_zero (ω : ℝ) : (perpVec ω).ofLp 0 = -Real.sin ω := by
  rw [perpVec_apply, perpUnit2_ofLp_zero, dirVec_ofLp_one]
/-- First coordinate $\cos\omega$ of `perpVec`. -/
@[simp, grind =] theorem perpVec_ofLp_one (ω : ℝ) : (perpVec ω).ofLp 1 = Real.cos ω := by
  rw [perpVec_apply, perpUnit2_ofLp_one, dirVec_ofLp_zero]
/-- Periodicity $\theta(\omega + 2\pi) = \theta(\omega)$. -/
theorem dirVec_add_two_pi (ω : ℝ) : dirVec (ω + 2 * Real.pi) = dirVec ω := by
  rw [dirVec_apply, dirVec_apply, unitCircleMap_add_two_pi]
/-- Periodicity $\theta^\perp(\omega + 2\pi) = \theta^\perp(\omega)$. -/
theorem perpVec_add_two_pi (ω : ℝ) : perpVec (ω + 2 * Real.pi) = perpVec ω := by
  rw [perpVec_apply, perpVec_apply, dirVec_add_two_pi]
/-- Quarter-turn identity $\theta(\omega + \pi/2) = \theta^\perp(\omega)$. -/
theorem dirVec_add_pi_div_two (ω : ℝ) : dirVec (ω + Real.pi / 2) = perpVec ω := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
/-- Quarter-turn identity $\theta^\perp(\omega + \pi/2) = -\theta(\omega)$. -/
theorem perpVec_add_pi_div_two (ω : ℝ) : perpVec (ω + Real.pi / 2) = -dirVec ω := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
/-- Unit-norm property $\|\theta(\omega)\| = 1$. -/
@[simp, grind =] theorem norm_dirVec (ω : ℝ) : ‖dirVec ω‖ = 1 := by
  rw [dirVec_apply, mem_sphere_zero_iff_norm.mp (unitCircleMap ω).2]
/-- Unit-norm property $\|\theta^\perp(\omega)\| = 1$. -/
@[simp, grind =] theorem norm_perpVec (ω : ℝ) : ‖perpVec ω‖ = 1 := by
  rw [perpVec_apply, norm_perpUnit2, norm_dirVec]
/-- Orthogonality $\langle \theta(\omega), \theta^\perp(\omega) \rangle = 0$. -/
@[simp, grind =] theorem inner_dirVec_perpVec (ω : ℝ) : ⟪dirVec ω, perpVec ω⟫_ℝ = 0 := by
  rw [perpVec_apply, inner_perpUnit2_right]
/-- Orthogonality $\langle \theta^\perp(\omega), \theta(\omega) \rangle = 0$. -/
@[simp, grind =] theorem inner_perpVec_dirVec (ω : ℝ) : ⟪perpVec ω, dirVec ω⟫_ℝ = 0 := by
  rw [perpVec_apply, inner_perpUnit2_left]

private lemma inner_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private noncomputable def e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable def e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
private lemma dirVec_eq_basis (ω : ℝ) : dirVec ω = Real.cos ω • e₀ + Real.sin ω • e₁ := by
  ext i; fin_cases i <;> simp [e₀, e₁]
private lemma perpVec_eq_basis (ω : ℝ) : perpVec ω = (-Real.sin ω) • e₀ + Real.cos ω • e₁ := by
  ext i; fin_cases i <;> simp [e₀, e₁]

/-- Orthonormal frame expansion in $\{\theta(\omega), \theta^\perp(\omega)\}$. -/
theorem eq_inner_dirVec_smul_add_inner_perpVec_smul (ω : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪dirVec ω, v⟫_ℝ • dirVec ω + ⟪perpVec ω, v⟫_ℝ • perpVec ω := by
  ext i; have hsc := Real.cos_sq_add_sin_sq ω; fin_cases i
  · change v.ofLp 0 = _; simp [inner_two]; linear_combination -v.ofLp 0 * hsc
  · change v.ofLp 1 = _; simp [inner_two]; linear_combination -v.ofLp 1 * hsc
/-- Parseval identity in $\{\theta(\omega), \theta^\perp(\omega)\}$. -/
theorem inner_dirVec_sq_add_inner_perpVec_sq (ω : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪dirVec ω, v⟫_ℝ ^ 2 + ⟪perpVec ω, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  have hsc := Real.cos_sq_add_sin_sq ω; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, inner_two, dirVec_ofLp_zero, dirVec_ofLp_one,
    perpVec_ofLp_zero, perpVec_ofLp_one]
  linear_combination (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) * hsc
/-- Derivative $\partial_\omega \theta(\omega) = \theta^\perp(\omega)$. -/
theorem hasDerivAt_dirVec (ω : ℝ) : HasDerivAt dirVec (perpVec ω) ω := by
  rw [funext dirVec_eq_basis, perpVec_eq_basis]
  exact ((Real.hasDerivAt_cos ω).smul_const e₀).add ((Real.hasDerivAt_sin ω).smul_const e₁)
/-- Derivative $\partial_\omega \theta^\perp(\omega) = -\theta(\omega)$. -/
theorem hasDerivAt_perpVec (ω : ℝ) : HasDerivAt perpVec (-dirVec ω) ω := by
  have hd : (-Real.cos ω) • e₀ + (-Real.sin ω) • e₁ = -dirVec ω := by
    rw [dirVec_eq_basis, neg_add, neg_smul, neg_smul]
  rw [funext perpVec_eq_basis, ← hd]
  exact ((Real.hasDerivAt_sin ω).neg.smul_const e₀).add ((Real.hasDerivAt_cos ω).smul_const e₁)
/-- Real analyticity of $\omega \mapsto \theta(\omega)$. -/
theorem analyticAt_dirVec (ω : ℝ) : AnalyticAt ℝ dirVec ω := by
  rw [funext dirVec_eq_basis]
  exact (Real.analyticAt_cos.smul analyticAt_const).add
    (Real.analyticAt_sin.smul analyticAt_const)
/-- Real analyticity of $\omega \mapsto \theta^\perp(\omega)$. -/
theorem analyticAt_perpVec (ω : ℝ) : AnalyticAt ℝ perpVec ω := by
  rw [funext perpVec_eq_basis]
  exact (Real.analyticAt_sin.fun_neg.smul analyticAt_const).add
    (Real.analyticAt_cos.smul analyticAt_const)
/-- Smoothness ($C^n$) of $\omega \mapsto \theta(\omega)$. -/
theorem contDiff_dirVec {n : WithTop ℕ∞} : ContDiff ℝ n dirVec :=
  contDiff_iff_contDiffAt.mpr fun ω ↦ (analyticAt_dirVec ω).contDiffAt.of_le le_top
/-- Smoothness ($C^n$) of $\omega \mapsto \theta^\perp(\omega)$. -/
theorem contDiff_perpVec {n : WithTop ℕ∞} : ContDiff ℝ n perpVec :=
  contDiff_iff_contDiffAt.mpr fun ω ↦ (analyticAt_perpVec ω).contDiffAt.of_le le_top
/-- Directed line $L(x, \theta) = \{x + t\theta : t \in \mathbb{R}\}$. -/
def directedLine (x θ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∃ t : ℝ, y = x + t • θ}
/-- Unfolding of `directedLine`. -/
theorem directedLine_def (x θ : EuclideanSpace ℝ (Fin 2)) :
    directedLine x θ = {y | ∃ t : ℝ, y = x + t • θ} := by rfl
/-- Membership characterization for `directedLine`. -/
@[simp, grind =] theorem mem_directedLine_iff (x θ y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ directedLine x θ ↔ ∃ t : ℝ, y = x + t • θ := by rw [directedLine_def, Set.mem_ofPred_eq]

namespace RodGeometry
variable (G : RodGeometry)
/-- Outer boundary parametrization $x(\psi) = r_{\mathrm{out}} (\cos\psi, \sin\psi)$. -/
noncomputable def outerPt (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) := G.rOut • dirVec ψ
/-- Pointwise evaluation of `RodGeometry.outerPt`. -/
theorem outerPt_apply (ψ : ℝ) : G.outerPt ψ = G.rOut • dirVec ψ := by rfl
/-- Norm $\|x(\psi)\| = r_{\mathrm{out}}$. -/
@[simp, grind =] theorem norm_outerPt (ψ : ℝ) : ‖G.outerPt ψ‖ = G.rOut := by
  rw [outerPt_apply, norm_smul, Real.norm_of_nonneg G.rOut_pos.le, norm_dirVec, mul_one]
/-- Every $x(\psi)$ lies on $\partial\Omega = \mathrm{frontier}(\Omega)$. -/
theorem outerPt_mem_frontier_omegaBall (ψ : ℝ) : G.outerPt ψ ∈ frontier G.omegaBall := by
  rw [omegaBall_def, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) G.rOut_pos.ne',
    Metric.mem_sphere, dist_zero_right, G.norm_outerPt]
/-- Periodicity $x(\psi + 2\pi) = x(\psi)$. -/
theorem outerPt_add_two_pi (ψ : ℝ) : G.outerPt (ψ + 2 * Real.pi) = G.outerPt ψ := by
  rw [outerPt_apply, outerPt_apply, dirVec_add_two_pi]
/-- Boundary-anchored directed line $L(\psi, \omega) := L(x(\psi), \theta(\omega))$. -/
noncomputable def boundaryLine (ψ ω : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  directedLine (G.outerPt ψ) (dirVec ω)
/-- Function-level unfolding of `RodGeometry.boundaryLine`. -/
theorem boundaryLine_def :
    G.boundaryLine = fun ψ ω ↦ directedLine (G.outerPt ψ) (dirVec ω) := by rfl
/-- Membership characterization for `RodGeometry.boundaryLine`. -/
@[simp, grind =] theorem mem_boundaryLine_iff (ψ ω : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ G.boundaryLine ψ ω ↔ ∃ t : ℝ, y = G.outerPt ψ + t • dirVec ω := by
  rw [boundaryLine_def]; exact mem_directedLine_iff _ _ _
/-- Parallel projection $t_p(\psi,\omega) = \langle \theta(\omega), c_p - x(\psi) \rangle$. -/
noncomputable def tProjReal (p : Fin G.K) (ψ ω : ℝ) : ℝ :=
  ⟪dirVec ω, G.centers p - G.outerPt ψ⟫_ℝ
/-- Pointwise evaluation of `RodGeometry.tProjReal`. -/
theorem tProjReal_apply (p : Fin G.K) (ψ ω : ℝ) :
    G.tProjReal p ψ ω = ⟪dirVec ω, G.centers p - G.outerPt ψ⟫_ℝ := by rfl
/-- Normal projection $n_p(\psi,\omega) = \langle \theta^\perp(\omega), c_p - x(\psi) \rangle$. -/
noncomputable def nProjReal (p : Fin G.K) (ψ ω : ℝ) : ℝ :=
  ⟪perpVec ω, G.centers p - G.outerPt ψ⟫_ℝ
/-- Pointwise evaluation of `RodGeometry.nProjReal`. -/
theorem nProjReal_apply (p : Fin G.K) (ψ ω : ℝ) :
    G.nProjReal p ψ ω = ⟪perpVec ω, G.centers p - G.outerPt ψ⟫_ℝ := by rfl
/-- Tangency function $G_p(\psi,\omega) = n_p(\psi,\omega)^2 - r^2$. -/
noncomputable def gFunReal (p : Fin G.K) (ψ ω : ℝ) : ℝ := G.nProjReal p ψ ω ^ 2 - G.r ^ 2
/-- Pointwise evaluation of `RodGeometry.gFunReal`. -/
theorem gFunReal_apply (p : Fin G.K) (ψ ω : ℝ) :
    G.gFunReal p ψ ω = G.nProjReal p ψ ω ^ 2 - G.r ^ 2 := by rfl
/-- Orthonormal expansion $c_p - x(\psi) = t_p\theta(\omega) + n_p\theta^\perp(\omega)$. -/
theorem centers_sub_outerPt_eq (p : Fin G.K) (ψ ω : ℝ) :
    G.centers p - G.outerPt ψ = G.tProjReal p ψ ω • dirVec ω + G.nProjReal p ψ ω • perpVec ω := by
  rw [tProjReal_apply, nProjReal_apply]; exact eq_inner_dirVec_smul_add_inner_perpVec_smul ω _
/-- Pythagoras identity $t_p(\psi,\omega)^2 + n_p(\psi,\omega)^2 = \|c_p - x(\psi)\|^2$. -/
theorem sq_tProjReal_add_sq_nProjReal (p : Fin G.K) (ψ ω : ℝ) :
    G.tProjReal p ψ ω ^ 2 + G.nProjReal p ψ ω ^ 2 = ‖G.centers p - G.outerPt ψ‖ ^ 2 := by
  rw [tProjReal_apply, nProjReal_apply]; exact inner_dirVec_sq_add_inner_perpVec_sq ω _
/-- Squared distance along $L(\psi,\omega)$ to the rod center $c_p$. -/
theorem norm_sq_outerPt_add_smul_sub_center (p : Fin G.K) (ψ ω t : ℝ) :
    ‖G.outerPt ψ + t • dirVec ω - G.centers p‖ ^ 2 =
      (t - G.tProjReal p ψ ω) ^ 2 + G.nProjReal p ψ ω ^ 2 := by
  have hdiff : G.outerPt ψ + t • dirVec ω - G.centers p =
      (t - G.tProjReal p ψ ω) • dirVec ω + (-G.nProjReal p ψ ω) • perpVec ω := by
    rw [show G.outerPt ψ + t • dirVec ω - G.centers p = t • dirVec ω - (G.centers p - G.outerPt ψ)
      by abel, G.centers_sub_outerPt_eq p ψ ω, sub_smul, neg_smul]; abel
  rw [hdiff, norm_add_sq_real]
  simp only [norm_smul, norm_dirVec, norm_perpVec, mul_one, Real.norm_eq_abs, sq_abs, neg_sq,
    inner_smul_left, inner_smul_right, inner_dirVec_perpVec, mul_zero, add_zero]
private lemma norm_proj_pt (p : Fin G.K) (ψ ω : ℝ) :
    ‖G.outerPt ψ + G.tProjReal p ψ ω • dirVec ω - G.centers p‖ = |G.nProjReal p ψ ω| := by
  have hsq := G.norm_sq_outerPt_add_smul_sub_center p ψ ω (G.tProjReal p ψ ω)
  rw [sub_self, zero_pow two_ne_zero, zero_add, ← sq_abs (G.nProjReal p ψ ω)] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

/-- Derivative $\partial_\omega t_p(\psi,\omega) = n_p(\psi,\omega)$. -/
theorem hasDerivAt_tProjReal_omega (p : Fin G.K) (ψ ω : ℝ) :
    HasDerivAt (fun ω' ↦ G.tProjReal p ψ ω') (G.nProjReal p ψ ω) ω := by
  simpa [tProjReal_apply, nProjReal_apply] using
    (hasDerivAt_dirVec ω).inner ℝ (hasDerivAt_const ω (G.centers p - G.outerPt ψ))
/-- Derivative $\partial_\omega n_p(\psi,\omega) = -t_p(\psi,\omega)$. -/
theorem hasDerivAt_nProjReal_omega (p : Fin G.K) (ψ ω : ℝ) :
    HasDerivAt (fun ω' ↦ G.nProjReal p ψ ω') (-G.tProjReal p ψ ω) ω := by
  simpa [nProjReal_apply, tProjReal_apply, inner_neg_left] using
    (hasDerivAt_perpVec ω).inner ℝ (hasDerivAt_const ω (G.centers p - G.outerPt ψ))
/-- Derivative $\partial_\omega G_p(\psi,\omega) = -2 n_p(\psi,\omega) t_p(\psi,\omega)$. -/
theorem hasDerivAt_gFunReal_omega (p : Fin G.K) (ψ ω : ℝ) :
    HasDerivAt (fun ω' ↦ G.gFunReal p ψ ω') (-2 * G.nProjReal p ψ ω * G.tProjReal p ψ ω) ω := by
  have hpow : (2 : ℕ) * G.nProjReal p ψ ω ^ (2 - 1) * -G.tProjReal p ψ ω =
      -2 * G.nProjReal p ψ ω * G.tProjReal p ψ ω := by ring
  simpa [gFunReal_apply, hpow] using
    ((G.hasDerivAt_nProjReal_omega p ψ ω).pow 2).sub_const (G.r ^ 2)
/-- Real analyticity of $\omega \mapsto n_p(\psi,\omega)$. -/
theorem analyticAt_nProjReal_omega (p : Fin G.K) (ψ ω : ℝ) :
    AnalyticAt ℝ (fun ω' ↦ G.nProjReal p ψ ω') ω := by
  let v := G.centers p - G.outerPt ψ
  rw [show (fun ω' ↦ G.nProjReal p ψ ω') =
      fun ω' ↦ (-Real.sin ω') * v.ofLp 0 + Real.cos ω' * v.ofLp 1 from by
    ext ω'; rw [nProjReal_apply, inner_two, perpVec_ofLp_zero, perpVec_ofLp_one]]
  exact (Real.analyticAt_sin.fun_neg.mul analyticAt_const).add
    (Real.analyticAt_cos.mul analyticAt_const)
/-- Real analyticity of $\omega \mapsto G_p(\psi,\omega)$. -/
theorem analyticAt_gFunReal_omega (p : Fin G.K) (ψ ω : ℝ) :
    AnalyticAt ℝ (fun ω' ↦ G.gFunReal p ψ ω') ω :=
  ((G.analyticAt_nProjReal_omega p ψ ω).pow 2).sub analyticAt_const
/-- Line $L(\psi,\omega)$ intersects $B_p$ iff $|n_p(\psi,\omega)| < r$. -/
theorem boundaryLine_inter_rodBall_nonempty_iff (p : Fin G.K) (ψ ω : ℝ) :
    (G.boundaryLine ψ ω ∩ G.rodBall p).Nonempty ↔ |G.nProjReal p ψ ω| < G.r := by
  refine ⟨fun ⟨y, hyL, hy⟩ ↦ ?_, fun hn ↦ ⟨G.outerPt ψ + G.tProjReal p ψ ω • dirVec ω,
      ⟨G.tProjReal p ψ ω, rfl⟩, by rw [G.mem_rodBall_iff, G.norm_proj_pt]; exact hn⟩⟩
  rw [G.mem_boundaryLine_iff] at hyL; obtain ⟨t, rfl⟩ := hyL; rw [G.mem_rodBall_iff] at hy
  have hsq := G.norm_sq_outerPt_add_smul_sub_center p ψ ω t
  have hlt := pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
  exact (sq_lt_sq₀ (abs_nonneg _) G.r_pos.le).mp
    (by rw [sq_abs]; nlinarith [sq_nonneg (t - G.tProjReal p ψ ω)])
/-- Line $L(\psi,\omega)$ misses $\overline{B_p}$ iff $|n_p(\psi,\omega)| > r$. -/
theorem boundaryLine_disjoint_rodClosedBall_iff (p : Fin G.K) (ψ ω : ℝ) :
    Disjoint (G.boundaryLine ψ ω) (G.rodClosedBall p) ↔ G.r < |G.nProjReal p ψ ω| := by
  refine ⟨fun hdisj ↦ by_contra fun hle ↦ ?_, fun hgt ↦ Set.disjoint_left.mpr fun y hyL hy ↦ ?_⟩
  · exact (Set.disjoint_left.mp hdisj ⟨G.tProjReal p ψ ω, rfl⟩)
      (by rw [G.mem_rodClosedBall_iff, G.norm_proj_pt]; exact not_lt.mp hle)
  · rw [G.mem_boundaryLine_iff] at hyL; obtain ⟨t, rfl⟩ := hyL; rw [G.mem_rodClosedBall_iff] at hy
    have hsq := G.norm_sq_outerPt_add_smul_sub_center p ψ ω t
    have hnsq := (sq_lt_sq₀ G.r_pos.le (abs_nonneg (G.nProjReal p ψ ω))).mpr hgt
    rw [sq_abs] at hnsq; have hle := pow_le_pow_left₀ (norm_nonneg _) hy 2
    nlinarith [sq_nonneg (t - G.tProjReal p ψ ω)]
/-- $G_p(\psi,\omega) < 0$ iff $|n_p(\psi,\omega)| < r$. -/
theorem gFunReal_lt_zero_iff (p : Fin G.K) (ψ ω : ℝ) :
    G.gFunReal p ψ ω < 0 ↔ |G.nProjReal p ψ ω| < G.r := by
  rw [gFunReal_apply, sub_neg, ← sq_abs (G.nProjReal p ψ ω)]
  exact sq_lt_sq₀ (abs_nonneg _) G.r_pos.le
/-- $G_p(\psi,\omega) > 0$ iff $r < |n_p(\psi,\omega)|$. -/
theorem gFunReal_pos_iff (p : Fin G.K) (ψ ω : ℝ) :
    0 < G.gFunReal p ψ ω ↔ G.r < |G.nProjReal p ψ ω| := by
  rw [gFunReal_apply, sub_pos, ← sq_abs (G.nProjReal p ψ ω)]
  exact sq_lt_sq₀ G.r_pos.le (abs_nonneg _)
/-- Line $L(\psi,\omega)$ is tangent to $\partial B_p$ iff $|n_p(\psi,\omega)| = r$. -/
theorem boundaryLine_tangent_iff (p : Fin G.K) (ψ ω : ℝ) :
    (∃! y, y ∈ G.boundaryLine ψ ω ∩ Metric.sphere (G.centers p) G.r) ↔
      |G.nProjReal p ψ ω| = G.r := by
  constructor
  · rintro ⟨y, ⟨hyL, hy⟩, huniq⟩; rw [G.mem_boundaryLine_iff] at hyL; obtain ⟨t₀, rfl⟩ := hyL
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    have hsq₀ := G.norm_sq_outerPt_add_smul_sub_center p ψ ω t₀; rw [hy] at hsq₀
    have habs : |G.nProjReal p ψ ω| ≤ G.r := (sq_le_sq₀ (abs_nonneg _) G.r_pos.le).mp
      (by rw [sq_abs]; nlinarith [sq_nonneg (t₀ - G.tProjReal p ψ ω)])
    by_contra hne
    have hnsq : G.nProjReal p ψ ω ^ 2 < G.r ^ 2 := by
      rw [← sq_abs]; exact (sq_lt_sq₀ (abs_nonneg _) G.r_pos.le).mpr (lt_of_le_of_ne habs hne)
    let s := Real.sqrt (G.r ^ 2 - G.nProjReal p ψ ω ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hnsq)
    have hs2 : s ^ 2 = G.r ^ 2 - G.nProjReal p ψ ω ^ 2 := Real.sq_sqrt (sub_pos.mpr hnsq).le
    let f (ε : ℝ) := G.outerPt ψ + (G.tProjReal p ψ ω + ε * s) • dirVec ω
    have hmem (ε : ℝ) (hε : ε ^ 2 = 1) :
        f ε ∈ G.boundaryLine ψ ω ∩ Metric.sphere (G.centers p) G.r :=
      ⟨⟨G.tProjReal p ψ ω + ε * s, rfl⟩, by
        rw [Metric.mem_sphere, dist_eq_norm]; refine (sq_eq_sq₀ (norm_nonneg _) G.r_pos.le).mp ?_
        dsimp [f]; rw [G.norm_sq_outerPt_add_smul_sub_center]
        linear_combination s ^ 2 * hε + hs2⟩
    have heq := (huniq (f 1) (hmem 1 (by norm_num))).trans
      (huniq (f (-1)) (hmem (-1) (by norm_num))).symm
    have hnorm := congrArg norm (show (2 * s) • dirVec ω = 0 by
      rw [← show f 1 - f (-1) = (2 * s) • dirVec ω by dsimp [f]; module, heq, sub_self])
    rw [norm_smul, norm_dirVec, mul_one, norm_zero, Real.norm_eq_abs, abs_of_pos (by linarith)]
      at hnorm; linarith
  · intro heq; have hnsq : G.nProjReal p ψ ω ^ 2 = G.r ^ 2 := by rw [← sq_abs, heq]
    refine ⟨G.outerPt ψ + G.tProjReal p ψ ω • dirVec ω, ⟨⟨G.tProjReal p ψ ω, rfl⟩, by
      rw [Metric.mem_sphere, dist_eq_norm, G.norm_proj_pt]; exact heq⟩, ?_⟩
    rintro y ⟨hyL, hy⟩; rw [G.mem_boundaryLine_iff] at hyL; obtain ⟨t, rfl⟩ := hyL
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    have hsq := G.norm_sq_outerPt_add_smul_sub_center p ψ ω t; rw [hy, hnsq] at hsq
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (t - G.tProjReal p ψ ω) ^ 2 = 0))]
end RodGeometry
end DirectionsAndLines

section CircleAndTangency

private lemma periodic_lift_wd {α : Type*} {f : ℝ → α}
    (hf : Function.Periodic f (2 * Real.pi)) {a b : ℝ}
    (hab : QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi)) a b) : f a = f b := by
  rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hab
  obtain ⟨k, hk⟩ := hab; rw [show b = a + k • (2 * Real.pi) by rw [hk]; abel, hf.zsmul]
private lemma torus_exists_rep (τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    ∃ ψ ω : ℝ, τ = ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) := by
  rcases τ with ⟨ψc, ωc⟩; obtain ⟨ψ, rfl⟩ := Quotient.exists_rep ψc
  obtain ⟨ω, rfl⟩ := Quotient.exists_rep ωc; exact ⟨ψ, ω, rfl⟩

/-- Direction vector $\theta(\omega)$ lifted to $\mathbb{R}/2\pi\mathbb{Z}$. -/
noncomputable def circleDir : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 2) :=
  Quotient.lift dirVec (fun _ _ h ↦ periodic_lift_wd dirVec_add_two_pi h)
/-- Evaluation of `circleDir` on real representatives. -/
@[simp, grind =] theorem circleDir_coe (ω : ℝ) :
    circleDir (ω : AddCircle (2 * Real.pi)) = dirVec ω := by rfl
/-- Normal vector $\theta^\perp(\omega)$ lifted to $\mathbb{R}/2\pi\mathbb{Z}$. -/
noncomputable def circlePerp : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 2) :=
  Quotient.lift perpVec (fun _ _ h ↦ periodic_lift_wd perpVec_add_two_pi h)
/-- Evaluation of `circlePerp` on real representatives. -/
@[simp, grind =] theorem circlePerp_coe (ω : ℝ) :
    circlePerp (ω : AddCircle (2 * Real.pi)) = perpVec ω := by rfl

namespace RodGeometry
variable (G : RodGeometry)
/-- Outer boundary point $x(\psi)$ lifted to $\mathbb{R}/2\pi\mathbb{Z}$. -/
noncomputable def circleOuterPt : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 2) :=
  Quotient.lift G.outerPt (fun _ _ h ↦ periodic_lift_wd G.outerPt_add_two_pi h)
/-- Evaluation of `RodGeometry.circleOuterPt` on real representatives. -/
@[simp, grind =] theorem circleOuterPt_coe (ψ : ℝ) :
    G.circleOuterPt (ψ : AddCircle (2 * Real.pi)) = G.outerPt ψ := by rfl
/-- Parallel projection $t_p$ on $(\mathbb{R}/2\pi\mathbb{Z})^2$. -/
noncomputable def tProj (p : Fin G.K) (ψ ω : AddCircle (2 * Real.pi)) : ℝ :=
  ⟪circleDir ω, G.centers p - G.circleOuterPt ψ⟫_ℝ
/-- Pointwise evaluation of `RodGeometry.tProj`. -/
theorem tProj_apply (p : Fin G.K) (ψ ω : AddCircle (2 * Real.pi)) :
    G.tProj p ψ ω = ⟪circleDir ω, G.centers p - G.circleOuterPt ψ⟫_ℝ := by rfl
/-- Evaluation of `RodGeometry.tProj` on real representatives. -/
@[simp, grind =] theorem tProj_coe (p : Fin G.K) (ψ ω : ℝ) :
    G.tProj p (ψ : AddCircle (2 * Real.pi)) (ω : AddCircle (2 * Real.pi)) =
      G.tProjReal p ψ ω := by rw [tProj_apply, circleDir_coe, circleOuterPt_coe, tProjReal_apply]
/-- Normal projection $n_p$ on $(\mathbb{R}/2\pi\mathbb{Z})^2$. -/
noncomputable def nProj (p : Fin G.K) (ψ ω : AddCircle (2 * Real.pi)) : ℝ :=
  ⟪circlePerp ω, G.centers p - G.circleOuterPt ψ⟫_ℝ
/-- Pointwise evaluation of `RodGeometry.nProj`. -/
theorem nProj_apply (p : Fin G.K) (ψ ω : AddCircle (2 * Real.pi)) :
    G.nProj p ψ ω = ⟪circlePerp ω, G.centers p - G.circleOuterPt ψ⟫_ℝ := by rfl
/-- Evaluation of `RodGeometry.nProj` on real representatives. -/
@[simp, grind =] theorem nProj_coe (p : Fin G.K) (ψ ω : ℝ) :
    G.nProj p (ψ : AddCircle (2 * Real.pi)) (ω : AddCircle (2 * Real.pi)) =
      G.nProjReal p ψ ω := by rw [nProj_apply, circlePerp_coe, circleOuterPt_coe, nProjReal_apply]
/-- Tangency function $G_p = n_p^2 - r^2$ on $(\mathbb{R}/2\pi\mathbb{Z})^2$. -/
noncomputable def gFun (p : Fin G.K) (ψ ω : AddCircle (2 * Real.pi)) : ℝ :=
  G.nProj p ψ ω ^ 2 - G.r ^ 2
/-- Pointwise evaluation of `RodGeometry.gFun`. -/
theorem gFun_apply (p : Fin G.K) (ψ ω : AddCircle (2 * Real.pi)) :
    G.gFun p ψ ω = G.nProj p ψ ω ^ 2 - G.r ^ 2 := by rfl
/-- Evaluation of `RodGeometry.gFun` on real representatives. -/
@[simp, grind =] theorem gFun_coe (p : Fin G.K) (ψ ω : ℝ) :
    G.gFun p (ψ : AddCircle (2 * Real.pi)) (ω : AddCircle (2 * Real.pi)) = G.gFunReal p ψ ω := by
  rw [gFun_apply, nProj_coe, gFunReal_apply]
/-- Tangency set $\mathcal{T}_p = \{(\psi,\omega) : |n_p| = r,\, t_p > 0\}$. -/
noncomputable def tangencySet (p : Fin G.K) :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  {τ | |G.nProj p τ.1 τ.2| = G.r ∧ 0 < G.tProj p τ.1 τ.2}
/-- Function-level unfolding of `RodGeometry.tangencySet`. -/
theorem tangencySet_def :
    G.tangencySet = fun p ↦ {τ | |G.nProj p τ.1 τ.2| = G.r ∧ 0 < G.tProj p τ.1 τ.2} := by rfl
/-- Membership characterization for `RodGeometry.tangencySet`. -/
@[simp, grind =] theorem mem_tangencySet_iff (p : Fin G.K)
    (τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    τ ∈ G.tangencySet p ↔ |G.nProj p τ.1 τ.2| = G.r ∧ 0 < G.tProj p τ.1 τ.2 := by
  rw [tangencySet_def]; rfl
/-- Membership characterization for `RodGeometry.tangencySet` on real representatives. -/
theorem coe_mem_tangencySet_iff (p : Fin G.K) (ψ ω : ℝ) :
    ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∈ G.tangencySet p ↔
      |G.nProjReal p ψ ω| = G.r ∧ 0 < G.tProjReal p ψ ω := by
  simp only [mem_tangencySet_iff, nProj_coe, tProj_coe]
/-- Equivalence $\mathcal{T}_p = \{G_p = 0\} \cap \{t_p > 0\}$. -/
theorem tangencySet_eq_gFun_inter (p : Fin G.K) :
    G.tangencySet p = {τ | G.gFun p τ.1 τ.2 = 0 ∧ 0 < G.tProj p τ.1 τ.2} := by
  ext τ; simp only [Set.mem_ofPred_eq, mem_tangencySet_iff, gFun_apply, sub_eq_zero]
  exact and_congr_left fun _ ↦ ⟨fun h ↦ by rw [← sq_abs (G.nProj p τ.1 τ.2), h],
    fun h ↦ (sq_eq_sq₀ (abs_nonneg _) G.r_pos.le).mp (by simpa [sq_abs] using h)⟩
/-- Tangency point $y_\tau = x(\psi) + t_p(\psi,\omega)\theta(\omega)$ for real angles. -/
noncomputable def tangencyPoint (p : Fin G.K) (ψ ω : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  G.outerPt ψ + G.tProjReal p ψ ω • dirVec ω
/-- Pointwise evaluation of `RodGeometry.tangencyPoint`. -/
theorem tangencyPoint_apply (p : Fin G.K) (ψ ω : ℝ) :
    G.tangencyPoint p ψ ω = G.outerPt ψ + G.tProjReal p ψ ω • dirVec ω := by rfl
/-- Periodicity of $y_\tau$ in $\psi$. -/
theorem tangencyPoint_add_two_pi_left (p : Fin G.K) (ψ ω : ℝ) :
    G.tangencyPoint p (ψ + 2 * Real.pi) ω = G.tangencyPoint p ψ ω := by
  rw [tangencyPoint_apply, tangencyPoint_apply, tProjReal_apply, tProjReal_apply,
    G.outerPt_add_two_pi]
/-- Periodicity of $y_\tau$ in $\omega$. -/
theorem tangencyPoint_add_two_pi_right (p : Fin G.K) (ψ ω : ℝ) :
    G.tangencyPoint p ψ (ω + 2 * Real.pi) = G.tangencyPoint p ψ ω := by
  rw [tangencyPoint_apply, tangencyPoint_apply, tProjReal_apply, tProjReal_apply,
    dirVec_add_two_pi]
/-- Tangency point $y_\tau$ on $(\mathbb{R}/2\pi\mathbb{Z})^2$. -/
noncomputable def circleTangencyPoint (p : Fin G.K)
    (ψ ω : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2) :=
  G.circleOuterPt ψ + G.tProj p ψ ω • circleDir ω
/-- Unfolding of `RodGeometry.circleTangencyPoint`. -/
theorem circleTangencyPoint_def (p : Fin G.K) :
    G.circleTangencyPoint p = fun ψ ω ↦ G.circleOuterPt ψ + G.tProj p ψ ω • circleDir ω := by rfl
/-- Evaluation of `RodGeometry.circleTangencyPoint` on real representatives. -/
@[simp, grind =] theorem circleTangencyPoint_coe (p : Fin G.K) (ψ ω : ℝ) :
    G.circleTangencyPoint p (ψ : AddCircle (2 * Real.pi)) (ω : AddCircle (2 * Real.pi)) =
      G.tangencyPoint p ψ ω := by
  rw [circleTangencyPoint_def]; simp [tangencyPoint_apply]
/-- Distance $\|y_\tau - x(\psi)\| = t_p(\psi,\omega)$ whenever $t_p(\psi,\omega) \ge 0$. -/
theorem norm_tangencyPoint_sub_outerPt (p : Fin G.K) {ψ ω : ℝ} (ht : 0 ≤ G.tProjReal p ψ ω) :
    ‖G.tangencyPoint p ψ ω - G.outerPt ψ‖ = G.tProjReal p ψ ω := by
  rw [tangencyPoint_apply, add_sub_cancel_left, norm_smul, norm_dirVec, mul_one,
    Real.norm_eq_abs, abs_of_nonneg ht]
/-- Difference $c_p - y_\tau = n_p(\psi,\omega)\theta^\perp(\omega)$. -/
theorem centers_sub_tangencyPoint_eq_nProjReal (p : Fin G.K) (ψ ω : ℝ) :
    G.centers p - G.tangencyPoint p ψ ω = G.nProjReal p ψ ω • perpVec ω := by
  rw [tangencyPoint_apply, show G.centers p - (G.outerPt ψ + G.tProjReal p ψ ω • dirVec ω) =
    (G.centers p - G.outerPt ψ) - G.tProjReal p ψ ω • dirVec ω by abel,
    G.centers_sub_outerPt_eq p ψ ω]; abel
/-- Distance $\|y_\tau - c_p\| = |n_p(\psi,\omega)|$. -/
theorem norm_tangencyPoint_sub_center (p : Fin G.K) (ψ ω : ℝ) :
    ‖G.tangencyPoint p ψ ω - G.centers p‖ = |G.nProjReal p ψ ω| := by
  rw [norm_sub_rev, G.centers_sub_tangencyPoint_eq_nProjReal, norm_smul, norm_perpVec, mul_one,
    Real.norm_eq_abs]
/-- Whenever $|n_p(\psi,\omega)| = r$, $y_\tau \in \partial B_p$. -/
theorem tangencyPoint_mem_sphere (p : Fin G.K) {ψ ω : ℝ} (hn : |G.nProjReal p ψ ω| = G.r) :
    G.tangencyPoint p ψ ω ∈ Metric.sphere (G.centers p) G.r := by
  rw [Metric.mem_sphere, dist_eq_norm, G.norm_tangencyPoint_sub_center, hn]
/-- Whenever $|n_p(\psi,\omega)| = r$, $y_\tau \in \Omega$. -/
theorem tangencyPoint_mem_omegaBall (p : Fin G.K) {ψ ω : ℝ} (hn : |G.nProjReal p ψ ω| = G.r) :
    G.tangencyPoint p ψ ω ∈ G.omegaBall :=
  G.mem_omegaBall_of_mem_rodClosedBall p
    (by rw [G.mem_rodClosedBall_iff, G.norm_tangencyPoint_sub_center, hn])

private lemma norm_sq_outerPt_add_smul (ψ ω t : ℝ) :
    ‖G.outerPt ψ + t • dirVec ω‖ ^ 2 =
      G.rOut ^ 2 + 2 * t * ⟪G.outerPt ψ, dirVec ω⟫_ℝ + t ^ 2 := by
  rw [norm_add_sq_real, G.norm_outerPt, norm_smul, norm_dirVec, mul_one, Real.norm_eq_abs, sq_abs,
    inner_smul_right]; ring
/-- Inward-pointing lemma: at $(\psi,\omega) \in \mathcal{T}_p$,
$\langle x(\psi), \theta(\omega) \rangle < 0$. -/
theorem inner_outerPt_dirVec_neg_of_tangency (p : Fin G.K) {ψ ω : ℝ}
    (hn : |G.nProjReal p ψ ω| = G.r) (ht : 0 < G.tProjReal p ψ ω) :
    ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0 := by
  have hy := G.tangencyPoint_mem_omegaBall p hn; rw [G.mem_omegaBall_iff] at hy
  have hsq := pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
  rw [tangencyPoint_apply, G.norm_sq_outerPt_add_smul] at hsq; nlinarith [sq_pos_of_pos ht]
/-- If $\langle x(\psi), \theta(\omega) \rangle < 0$ and
$x(\psi) + t\theta(\omega) \in \Omega$, then $t > 0$. -/
theorem pos_of_inner_outerPt_dirVec_neg_of_mem_omegaBall {ψ ω t : ℝ}
    (hin : ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0)
    (hmem : G.outerPt ψ + t • dirVec ω ∈ G.omegaBall) : 0 < t := by
  rw [G.mem_omegaBall_iff] at hmem
  have hsq := pow_lt_pow_left₀ hmem (norm_nonneg _) two_ne_zero
  rw [G.norm_sq_outerPt_add_smul] at hsq; by_contra hle; push Not at hle
  have hlin : 0 ≤ 2 * t * ⟪G.outerPt ψ, dirVec ω⟫_ℝ :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hin.le
  nlinarith [sq_nonneg t]
/-- If $(\psi,\omega) \in \mathcal{T}_p$ and $|n_q(\psi,\omega)| = r$,
then $t_q(\psi,\omega) > 0$. -/
theorem tProjReal_pos_of_abs_nProjReal_eq_of_tangency (p q : Fin G.K) {ψ ω : ℝ}
    (hp : ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∈ G.tangencySet p)
    (hq : |G.nProjReal q ψ ω| = G.r) : 0 < G.tProjReal q ψ ω := by
  rw [G.coe_mem_tangencySet_iff] at hp
  exact G.pos_of_inner_outerPt_dirVec_neg_of_mem_omegaBall
    (G.inner_outerPt_dirVec_neg_of_tangency p hp.1 hp.2) (G.tangencyPoint_mem_omegaBall q hq)
/-- If $\tau \in \mathcal{T}_p$ and $|n_q(\tau)| = r$, then $\tau \in \mathcal{T}_q$. -/
theorem mem_tangencySet_of_abs_nProj_eq (p q : Fin G.K)
    {τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)}
    (hp : τ ∈ G.tangencySet p) (hq : |G.nProj q τ.1 τ.2| = G.r) : τ ∈ G.tangencySet q := by
  obtain ⟨ψ, ω, rfl⟩ := torus_exists_rep τ
  rw [G.nProj_coe] at hq; rw [G.coe_mem_tangencySet_iff]
  exact ⟨hq, G.tProjReal_pos_of_abs_nProjReal_eq_of_tangency p q hp hq⟩

/-- Simple tangency set $\mathcal{S}_m$ of pairs tangent only to $\partial B_m$. -/
noncomputable def simpleTangencySet (m : Fin G.K) :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  G.tangencySet m \ ⋃ q : {q : Fin G.K // q ≠ m}, G.tangencySet q
/-- Function-level unfolding of `RodGeometry.simpleTangencySet`. -/
theorem simpleTangencySet_def : G.simpleTangencySet =
    fun m ↦ G.tangencySet m \ ⋃ q : {q : Fin G.K // q ≠ m}, G.tangencySet q := by rfl
/-- Membership characterization for `RodGeometry.simpleTangencySet`. -/
@[simp, grind =] theorem mem_simpleTangencySet_iff (m : Fin G.K)
    (τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    τ ∈ G.simpleTangencySet m ↔
      τ ∈ G.tangencySet m ∧ ∀ q : Fin G.K, q ≠ m → τ ∉ G.tangencySet q := by
  simp only [simpleTangencySet_def, Set.mem_sdiff, Set.mem_iUnion, Subtype.exists, not_exists]
/-- Every simple tangency is a tangency: $\mathcal{S}_m \subseteq \mathcal{T}_m$. -/
theorem simpleTangencySet_subset_tangencySet (m : Fin G.K) :
    G.simpleTangencySet m ⊆ G.tangencySet m := by
  rw [simpleTangencySet_def]; exact Set.sdiff_subset
/-- Simple tangency iff not tangent to $\partial B_q$ for any $q \ne m$. -/
theorem coe_mem_simpleTangencySet_iff_not_tangent (m : Fin G.K) (ψ ω : ℝ) :
    ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∈ G.simpleTangencySet m ↔
      ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∈ G.tangencySet m ∧
        ∀ q : Fin G.K, q ≠ m → |G.nProjReal q ψ ω| ≠ G.r := by
  rw [G.mem_simpleTangencySet_iff]; refine and_congr_right fun hm ↦ forall₂_congr fun q _ ↦ ?_
  exact ⟨fun hnot hn ↦ hnot (G.mem_tangencySet_of_abs_nProj_eq m q hm (by simpa using hn)),
    fun hne hq ↦ hne (G.coe_mem_tangencySet_iff q ψ ω |>.mp hq).1⟩
/-- Singular side sign $\epsilon_\tau \in \{+1, -1\}$ ($+1$ if $n_m \ge 0$, $-1$ if $n_m < 0$). -/
noncomputable def singSide (m : Fin G.K) (ψ ω : ℝ) : ℝ := if 0 ≤ G.nProjReal m ψ ω then 1 else -1
/-- Pointwise evaluation of `RodGeometry.singSide`. -/
theorem singSide_apply (m : Fin G.K) (ψ ω : ℝ) :
    G.singSide m ψ ω = if 0 ≤ G.nProjReal m ψ ω then 1 else -1 := by rfl
/-- $\epsilon_\tau \in \{1, -1\}$. -/
theorem singSide_mem_pair (m : Fin G.K) (ψ ω : ℝ) :
    G.singSide m ψ ω ∈ ({1, -1} : Set ℝ) := by rw [singSide_apply]; split_ifs <;> simp
/-- $\epsilon_\tau^2 = 1$. -/
@[simp, grind =] theorem singSide_sq (m : Fin G.K) (ψ ω : ℝ) :
    G.singSide m ψ ω ^ 2 = 1 := by rw [singSide_apply]; split_ifs <;> norm_num
/-- $\epsilon_\tau \ne 0$. -/
theorem singSide_ne_zero (m : Fin G.K) (ψ ω : ℝ) : G.singSide m ψ ω ≠ 0 :=
  fun h ↦ one_ne_zero ((G.singSide_sq m ψ ω).symm.trans (by rw [h]; norm_num))
/-- Torus lift of `singSide`. -/
noncomputable def circleSingSide (m : Fin G.K) (ψ ω : AddCircle (2 * Real.pi)) : ℝ :=
  if 0 ≤ G.nProj m ψ ω then 1 else -1
/-- Unfolding of `RodGeometry.circleSingSide`. -/
theorem circleSingSide_def (m : Fin G.K) :
    G.circleSingSide m = fun ψ ω ↦ if 0 ≤ G.nProj m ψ ω then 1 else -1 := by rfl
/-- Evaluation of `RodGeometry.circleSingSide` on real representatives. -/
@[simp, grind =] theorem circleSingSide_coe (m : Fin G.K) (ψ ω : ℝ) :
    G.circleSingSide m (ψ : AddCircle (2 * Real.pi)) (ω : AddCircle (2 * Real.pi)) =
      G.singSide m ψ ω := by rw [circleSingSide_def]; simp only [nProj_coe, singSide_apply]
/-- At any tangency ($|n_m| = r$), $n_m(\psi,\omega) = \epsilon_\tau r$. -/
theorem nProjReal_eq_singSide_mul_r (m : Fin G.K) {ψ ω : ℝ}
    (hn : |G.nProjReal m ψ ω| = G.r) : G.nProjReal m ψ ω = G.singSide m ψ ω * G.r := by
  rw [singSide_apply]; split_ifs with hnonneg
  · rw [one_mul, ← hn, abs_of_nonneg hnonneg]
  · push Not at hnonneg; rw [neg_one_mul, ← hn, abs_of_neg hnonneg, neg_neg]
/-- Agreement of `singSide` with `Real.sign (nProjReal ...)` at any tangency. -/
theorem singSide_eq_real_sign_of_abs_eq (m : Fin G.K) {ψ ω : ℝ} (hn : |G.nProjReal m ψ ω| = G.r) :
    G.singSide m ψ ω = Real.sign (G.nProjReal m ψ ω) := by
  have hne : G.nProjReal m ψ ω ≠ 0 := fun hz ↦ G.r_pos.ne (by rw [hz, abs_zero] at hn; exact hn)
  rw [singSide_apply]; split_ifs with hnonneg
  · exact (Real.sign_of_pos (lt_of_le_of_ne hnonneg hne.symm)).symm
  · push Not at hnonneg; exact (Real.sign_of_neg hnonneg).symm
/-- Identity $c_m - y_\tau = \epsilon_\tau r \theta^\perp(\omega)$ at a tangency. -/
theorem centers_sub_tangencyPoint_eq (m : Fin G.K) {ψ ω : ℝ} (hn : |G.nProjReal m ψ ω| = G.r) :
    G.centers m - G.tangencyPoint m ψ ω = (G.singSide m ψ ω * G.r) • perpVec ω := by
  rw [G.centers_sub_tangencyPoint_eq_nProjReal, G.nProjReal_eq_singSide_mul_r m hn]
/-- Absolute value $|\partial_\omega G_p(\psi,\omega)| = 2 r\, t_p(\psi,\omega)$ on
$\mathcal{T}_p$. -/
theorem abs_deriv_gFunReal_eq (p : Fin G.K) {ψ ω : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∈ G.tangencySet p) :
    |-2 * G.nProjReal p ψ ω * G.tProjReal p ψ ω| = 2 * G.r * G.tProjReal p ψ ω := by
  rw [G.coe_mem_tangencySet_iff] at hτ
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), hτ.1, abs_of_pos hτ.2]
/-- Strict nonvanishing $|\partial_\omega G_p(\psi,\omega)| > 0$ on $\mathcal{T}_p$. -/
theorem abs_deriv_gFunReal_pos (p : Fin G.K) {ψ ω : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∈ G.tangencySet p) :
    0 < |-2 * G.nProjReal p ψ ω * G.tProjReal p ψ ω| := by
  rw [G.abs_deriv_gFunReal_eq p hτ]; rw [G.coe_mem_tangencySet_iff] at hτ
  exact mul_pos (mul_pos (by norm_num) G.r_pos) hτ.2

/-- Minimum rod-to-boundary distance $L_{\min} = \min_q (r_{\mathrm{out}} - \|c_q\| - r)$. -/
noncomputable def Lmin : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr G.nonempty_fin_K)
    fun q ↦ G.rOut - ‖G.centers q‖ - G.r
/-- Unfolding of `RodGeometry.Lmin`. -/
theorem Lmin_def :
    G.Lmin = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr G.nonempty_fin_K)
      fun q ↦ G.rOut - ‖G.centers q‖ - G.r := by rfl
/-- Maximum chord length $L_{\max} = 2 r_{\mathrm{out}}$. -/
def Lmax : ℝ := 2 * G.rOut
/-- Unfolding of `RodGeometry.Lmax`. -/
theorem Lmax_def : G.Lmax = 2 * G.rOut := by rfl
/-- Strict positivity $0 < L_{\min}$. -/
theorem Lmin_pos : 0 < G.Lmin := by
  rw [Lmin_def, Finset.lt_inf'_iff]; intro q _; linarith [G.centers_in_ball q]
/-- Ordering $L_{\min} \le L_{\max}$. -/
theorem Lmin_le_Lmax : G.Lmin ≤ G.Lmax := by
  obtain ⟨q⟩ := G.nonempty_fin_K
  have h1 := Finset.inf'_le (fun p ↦ G.rOut - ‖G.centers p‖ - G.r) (Finset.mem_univ q)
  rw [Lmin_def, Lmax_def]; linarith [norm_nonneg (G.centers q), G.r_pos, G.rOut_pos]
/-- Lower bound $L_{\min} \le t_m(\psi,\omega)$ for any tangency in $\mathcal{T}_m$. -/
theorem Lmin_le_tProjReal (m : Fin G.K) {ψ ω : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∈ G.tangencySet m) :
    G.Lmin ≤ G.tProjReal m ψ ω := by
  rw [G.coe_mem_tangencySet_iff] at hτ
  have hmin : G.Lmin ≤ G.rOut - ‖G.centers m‖ - G.r :=
    Finset.inf'_le (fun q ↦ G.rOut - ‖G.centers q‖ - G.r) (Finset.mem_univ m)
  have h1 : ‖G.outerPt ψ‖ ≤ ‖G.outerPt ψ - G.tangencyPoint m ψ ω‖ +
      ‖G.tangencyPoint m ψ ω - G.centers m‖ + ‖G.centers m‖ := by
    have ha := norm_add_le (G.outerPt ψ - G.centers m) (G.centers m)
    have hb := norm_add_le (G.outerPt ψ - G.tangencyPoint m ψ ω)
      (G.tangencyPoint m ψ ω - G.centers m)
    rw [sub_add_cancel] at ha; rw [sub_add_sub_cancel] at hb; linarith
  rw [G.norm_outerPt, norm_sub_rev (G.outerPt ψ), G.norm_tangencyPoint_sub_outerPt m hτ.2.le,
    G.norm_tangencyPoint_sub_center, hτ.1] at h1; linarith
/-- Upper bound $t_m(\psi,\omega) \le L_{\max}$ for any tangency in $\mathcal{T}_m$. -/
theorem tProjReal_le_Lmax (m : Fin G.K) {ψ ω : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∈ G.tangencySet m) :
    G.tProjReal m ψ ω ≤ G.Lmax := by
  rw [G.coe_mem_tangencySet_iff] at hτ
  have hy := G.tangencyPoint_mem_omegaBall m hτ.1; rw [G.mem_omegaBall_iff] at hy
  calc G.tProjReal m ψ ω = ‖G.tangencyPoint m ψ ω - G.outerPt ψ‖ :=
        (G.norm_tangencyPoint_sub_outerPt m hτ.2.le).symm
    _ ≤ ‖G.tangencyPoint m ψ ω‖ + ‖G.outerPt ψ‖ := norm_sub_le _ _
    _ ≤ G.rOut + G.rOut := add_le_add hy.le (G.norm_outerPt ψ).le
    _ = G.Lmax := by rw [Lmax_def]; ring
/-- Torus version of the tangency-length lower bound: $L_{\min} \le t_m(\tau)$. -/
theorem Lmin_le_tProj (m : Fin G.K)
    {τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)} (hτ : τ ∈ G.tangencySet m) :
    G.Lmin ≤ G.tProj m τ.1 τ.2 := by
  obtain ⟨ψ, ω, rfl⟩ := torus_exists_rep τ; simpa [tProj_coe] using G.Lmin_le_tProjReal m hτ
/-- Torus version of the tangency-length upper bound: $t_m(\tau) \le L_{\max}$. -/
theorem tProj_le_Lmax (m : Fin G.K)
    {τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)} (hτ : τ ∈ G.tangencySet m) :
    G.tProj m τ.1 τ.2 ≤ G.Lmax := by
  obtain ⟨ψ, ω, rfl⟩ := torus_exists_rep τ; simpa [tProj_coe] using G.tProjReal_le_Lmax m hτ
end RodGeometry
end CircleAndTangency

section NonVacuity
/-- Concrete non-degenerate `RodGeometry` witness ($r_{\mathrm{out}} = 10, r = 1, K = 2$). -/
noncomputable def sampleRodGeometry : RodGeometry :=
  { rOut := 10, r := 1, K := 2, centers := ![(-2 : ℝ) • dirVec 0, (2 : ℝ) • dirVec 0]
    rOut_pos := by norm_num, r_pos := by norm_num, two_le_K := le_rfl
    centers_in_ball := fun q ↦ by
      fin_cases q <;> (dsimp; rw [norm_smul, norm_dirVec, Real.norm_eq_abs]; norm_num)
    centers_pairwise_disjoint := fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;> try exact (hpq rfl).elim
      all_goals dsimp; rw [← sub_smul, norm_smul, norm_dirVec, Real.norm_eq_abs]; norm_num }

/-- First rod index $0 \in \mathrm{Fin}\,2$ of `sampleRodGeometry`. -/
def sampleRod₀ : Fin sampleRodGeometry.K := ⟨0, by decide⟩

/-- Second rod index $1 \in \mathrm{Fin}\,2$ of `sampleRodGeometry`. -/
def sampleRod₁ : Fin sampleRodGeometry.K := ⟨1, by decide⟩

@[simp, grind =] theorem sampleRod₀_val : sampleRod₀.val = 0 := by rfl
@[simp, grind =] theorem sampleRod₁_val : sampleRod₁.val = 1 := by rfl

/-- Two-rod case analysis on `Fin sampleRodGeometry.K`. -/
theorem sampleRod_cases {P : Fin sampleRodGeometry.K → Prop}
    (h0 : P sampleRod₀) (h1 : P sampleRod₁) (q : Fin sampleRodGeometry.K) : P q := by
  fin_cases q
  · exact h0
  · exact h1

@[simp, grind =] theorem sampleRodGeometry_K : sampleRodGeometry.K = 2 := by rfl
@[simp, grind =] theorem sampleRodGeometry_r : sampleRodGeometry.r = 1 := by rfl
@[simp, grind =] theorem sampleRodGeometry_rOut : sampleRodGeometry.rOut = 10 := by rfl

@[simp, grind =]
theorem sampleRodGeometry_centers_zero :
    sampleRodGeometry.centers sampleRod₀ = (-2 : ℝ) • dirVec 0 := by rfl

@[simp, grind =]
theorem sampleRodGeometry_centers_one :
    sampleRodGeometry.centers sampleRod₁ = (2 : ℝ) • dirVec 0 := by rfl

end NonVacuity

end Papers.arxiv_2610_26276
