module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.Uniqueness

/-!
# Main Theorems: Pure-Swirl Loss of Boundedness and Exact Mixed-Norm Ranges

Assembly of the main theorem (`thm:main`) and scaling-line / prescribed-integrability corollary
(`cor:curve`) of Beirão da Veiga and Yang (`arXiv:2608.11553`), combining the self-similar
annular pure-swirl construction, two-sided temporal blow-up asymptotics, exact mixed-norm
classifications for both $f$ and $v$, strong $L^2(D)$ terminal trace, energy equality, and
Leray--Hopf uniqueness.

## Main declarations

* `MainConstructionConclusion`: bundled properties of the constructed forced Navier--Stokes and
  Stokes solution $(v, P)$ on $D \times [0, T)$ and its unique Leray--Hopf extension on $[0, T]$.
* `main_theorem`: Main Theorem (`thm:main`, `\eqref{eq:pq-condition}`--
  `\eqref{eq:velocity-endpoints-intro}`).
* `corollary_curve`: Corollary (`cor:curve`), covering $q = 1$ for every $p \ge 1$, the
  subcritical curve $2/q + 3/p = 7/2$ for $1 \le p \le 2$ (including $(p, q) = (2, 1)$), and
  prescribed $v \in L^\sigma(0, T; L^m(D))$ with
  $\lim_{t \uparrow T} \|v(t)\|_{L^\infty(D)} = \infty$.

## Source correspondence (`main.tex`)

* Section 1, Theorem `\label{thm:main}` (`\eqref{eq:pq-condition}`--
  `\eqref{eq:velocity-endpoints-intro}`): `main_theorem`.
* Section 1, Corollary `\label{cor:curve}`: `corollary_curve`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

/-- Bundled conclusion of Theorem `thm:main` for exponents $(p, q)$ on $(0, T)$ realized by
the self-similar annular pure-swirl solution $(v, P)$ with parameter $\alpha \in (0, 1)$ and its
continuous $L^2(D)$ extension $v_{\mathrm{ext}}$ on $[0, T]$. -/
def MainConstructionConclusion (T p q α : ℝ) (f v : Spacetime3 → Vec3)
    (P_press : Spacetime3 → ℝ) (v₀ : Vec3 → Vec3) (v_ext : Spacetime3 → Vec3)
    (v_L2 : ℝ → CylL2) (v_V : ℝ → CylV) : Prop :=
  max 0 (3 - 2 / p - 2 / q) < α ∧ α < 1 ∧
  MeasureTheory.MemMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal q)
    cylDomainMeas (timeIntervalMeas T) ∧
  ContDiff ℝ ∞ v₀ ∧
  (∀ x : Vec3, v (x, 0) = v₀ x) ∧
  IsClassicalNSOnCylinder (Ico 0 T) f v P_press ∧
  IsClassicalStokesOnCylinder (Ico 0 T) f v (fun _ ↦ 0) ∧
  MeasureTheory.MemMixedLp v (ENNReal.ofReal 2) ∞ cylDomainMeas (timeIntervalMeas T) ∧
  AEStronglyMeasurable v_V (timeIntervalMeas T) ∧
  Integrable (fun t ↦ ‖v_V t‖ ^ 2) (timeIntervalMeas T) ∧
  (∀ᵐ t ∂timeIntervalMeas T,
    ((h1ToL2 (v_V t)).1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ v (x, t)) ∧
  Tendsto (fun t ↦ eLpNorm (fun x ↦ v (x, t)) ∞ cylDomainMeas) (𝓝[<] T) (𝓝 ∞) ∧
  MeasureTheory.MemMixedLp f (ENNReal.ofReal 2) (ENNReal.ofReal 1)
    cylDomainMeas (timeIntervalMeas T) ∧
  (∀ x : Vec3, ∀ t < T, v_ext (x, t) = v (x, t)) ∧
  ContinuousOn v_L2 (Icc 0 T) ∧
  (∀ t ∈ Icc 0 T, (v_L2 t : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ v_ext (x, t)) ∧
  IsLerayHopfSolution T v₀ f v_ext ∧
  (∀ t ∈ Icc 0 T,
    (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖v_ext (x, t)‖ ^ 2) +
      (∫ s in Ioo 0 t, cylH1GradSq (v_V s).1) =
    (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖v₀ x‖ ^ 2) +
      (∫ s in Ioo 0 t, ∫ x in cylinderSet, ⟪f (x, s), v_ext (x, s)⟫_ℝ)) ∧
  (∀ u : Spacetime3 → Vec3, IsLerayHopfSolution T v₀ f u →
    (∀ t ∈ Icc 0 T, (fun x ↦ u (x, t)) =ᵐ[cylDomainMeas] fun x ↦ v_ext (x, t)) ∧
    (u =ᵐ[cylDomainMeas.prod (timeIntervalMeas T)] v_ext)) ∧
  (∀ m : ℝ, 1 ≤ m → ∃ c C tₘ : ℝ, 0 < c ∧ 0 < C ∧ tₘ < T ∧ 0 ≤ tₘ ∧ ∀ t ∈ Ioo tₘ T,
    c * (T - t) ^ (-(3 - α) / 2 + 1 / m) ≤
      (eLpNorm (fun x ↦ f (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ∧
    (eLpNorm (fun x ↦ f (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ≤
      C * (T - t) ^ (-(3 - α) / 2 + 1 / m)) ∧
  (∃ c C t₀ : ℝ, 0 < c ∧ 0 < C ∧ t₀ < T ∧ 0 ≤ t₀ ∧ ∀ t ∈ Ioo t₀ T,
    c * (T - t) ^ (-(1 - α) / 2) ≤
      (eLpNorm (fun x ↦ v (x, t)) ∞ cylDomainMeas).toReal ∧
    (eLpNorm (fun x ↦ v (x, t)) ∞ cylDomainMeas).toReal ≤
      C * (T - t) ^ (-(1 - α) / 2)) ∧
  (∃ c C t₀ : ℝ, 0 < c ∧ 0 < C ∧ t₀ < T ∧ 0 ≤ t₀ ∧ ∀ t ∈ Ioo t₀ T,
    c * (T - t) ^ (α - 1) ≤
      (∫ x in cylinderSet, velGradNormSq (velGradOfField (fun y ↦ v (y, t)) x)) ∧
    (∫ x in cylinderSet, velGradNormSq (velGradOfField (fun y ↦ v (y, t)) x)) ≤
      C * (T - t) ^ (α - 1)) ∧
  (∀ m σ : ℝ, 1 ≤ m → 1 ≤ σ →
    (MeasureTheory.MemMixedLp v (ENNReal.ofReal m) (ENNReal.ofReal σ)
        cylDomainMeas (timeIntervalMeas T) ↔
      α > 1 - 2 / m - 2 / σ)) ∧
  (∀ m : ℝ, 1 ≤ m →
    (MeasureTheory.MemMixedLp v (ENNReal.ofReal m) ∞ cylDomainMeas (timeIntervalMeas T) ↔
      α > 1 - 2 / m)) ∧
  (∀ σ : ℝ, 1 ≤ σ →
    (MeasureTheory.MemMixedLp v ∞ (ENNReal.ofReal σ) cylDomainMeas (timeIntervalMeas T) ↔
      α > 1 - 2 / σ))

private lemma main_construction_of_alpha {T p q α : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hα_low : max 0 (3 - 2 / p - 2 / q) < α) (hα1 : α < 1) :
    ∃ (f v : Spacetime3 → Vec3) (P_press : Spacetime3 → ℝ) (v₀ : Vec3 → Vec3)
      (v_ext : Spacetime3 → Vec3) (v_L2 : ℝ → CylL2) (v_V : ℝ → CylV),
      MainConstructionConclusion T p q α f v P_press v₀ v_ext v_L2 v_V := by
  have hα0 : 0 < α := lt_of_le_of_lt (le_max_left _ _) hα_low
  have hα_pq : 3 - 2 / p - 2 / q < α := lt_of_le_of_lt (le_max_right _ _) hα_low
  let P : AnnularBump := AnnularBump.canonical T hT
  have hPT : P.T = T := rfl
  let v_L2 : ℝ → CylL2 := fun t ↦ if ht : t ≤ P.T then swirlVelExtL2 P hα0 hα1 ht else 0
  refine ⟨swirlForce P α, swirlVel P α, swirlPress P α, swirlVel0 P α, swirlVelExt P α,
    v_L2, swirlVelExtV P α, hα_low, hα1, ?_, contDiff_swirlVel0 P α, fun _ ↦ rfl, ?_, ?_, ?_,
    swirlVelExtV_aestronglyMeasurable P α, swirlVelExtV_integrable_norm_sq P hα0 hα1, ?_,
    tendsto_eLpNorm_top_swirlVel_atTop P hα0 hα1,
    force_memMixedLp_one_two P hα0 hα1,
    fun _ _ ht ↦ swirlVelExt_of_lt ht, ?_, ?_,
    swirlVelExt_isLerayHopfSolution P hα0 hα1,
    fun t ht ↦ swirlVelExt_energy_equality P hα0 hα1 ht.1 ht.2,
    fun _ hu ↦ swirlVelExt_unique_lerayHopf P hα0 hα1 hu,
    fun m hm ↦ force_eLpNorm_rate P hα0 hα1 hm,
    velocity_eLpNorm_top_rate P hα0 hα1,
    enstrophy_rate P hα0 hα1,
    fun m σ hm hσ ↦ velocity_memMixedLp_iff P hα0 hα1 hm hσ,
    fun m hm ↦ velocity_memMixedLp_top_left_iff P hα0 hα1 hm,
    fun σ hσ ↦ velocity_memMixedLp_top_right_iff P hα0 hα1 hσ⟩
  · exact (force_memMixedLp_iff P hα0 hα1 hq hp).mpr hα_pq
  · exact (swirl_isClassicalNS_and_Stokes (P := P) (α := α)).1
  · exact (swirl_isClassicalNS_and_Stokes (P := P) (α := α)).2
  · exact (velocity_memMixedLp_top_left_iff P hα0 hα1 (m := 2) (by norm_num)).mpr
      (by norm_num; linarith)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    filter_upwards [swirlVelExtV_coeFn_ae P α ht.1.le ht.2] with x hx
    rw [hx, swirlVelExt_of_lt ht.2]
  · refine (swirlVelExtL2_continuousOn P hα0 hα1).congr fun t ht ↦ ?_
    dsimp only [v_L2]
  · intro t ht
    simp only [v_L2, show t ≤ P.T from ht.2, ↓reduceDIte]
    exact swirlVelExtL2_coeFn_ae P hα0 hα1 ht.2

/-- Main Theorem (`thm:main`, `\eqref{eq:pq-condition}`--`\eqref{eq:velocity-endpoints-intro}`):
for every $T > 0$ and every $1 \le p, q < \infty$ with $1/p + 1/q > 1$, there exist
$\alpha \in (\max\{0, 3 - 2/p - 2/q\}, 1)$, a pure-swirl force
$f \in L^q(0, T; L^p(D)) \cap L^1(0, T; L^2(D))$, and a classical solution $(v, P)$ of the
incompressible Navier--Stokes and Stokes equations on $D \times [0, T)$ with smooth initial datum
that belongs to $L^\infty(0, T; L^2(D)) \cap L^2(0, T; H^1(D))$, blows up in $L^\infty(D)$ as
$t \uparrow T$, extends to the unique Leray--Hopf weak solution in $C([0, T]; L^2(D))$
satisfying the energy equality on $[0, T]$, and obeys the exact two-sided temporal asymptotics
and mixed-norm classifications. -/
theorem main_theorem {T p q : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 / p + 1 / q > 1) :
    ∃ (f v : Spacetime3 → Vec3) (P_press : Spacetime3 → ℝ) (v₀ : Vec3 → Vec3)
      (v_ext : Spacetime3 → Vec3) (v_L2 : ℝ → CylL2) (v_V : ℝ → CylV) (α : ℝ),
      MainConstructionConclusion T p q α f v P_press v₀ v_ext v_L2 v_V := by
  have h2pq : 2 / p + 2 / q > 2 := by
    linarith [show 2 / p = 2 * (1 / p) by ring, show 2 / q = 2 * (1 / q) by ring]
  have hlt1 : max 0 (3 - 2 / p - 2 / q) < 1 := max_lt zero_lt_one (by linarith)
  let α : ℝ := (max 0 (3 - 2 / p - 2 / q) + 1) / 2
  have hα_low : max 0 (3 - 2 / p - 2 / q) < α := by dsimp only [α]; linarith
  have hα_lt1 : α < 1 := by dsimp only [α]; linarith
  obtain ⟨f, v, P_press, v₀, v_ext, v_L2, v_V, hconc⟩ :=
    main_construction_of_alpha hT hp hq hα_low hα_lt1
  exact ⟨f, v, P_press, v₀, v_ext, v_L2, v_V, α, hconc⟩

/-- Corollary (`cor:curve`):
1. For every finite $p \ge 1$, one may take $q = 1$; in particular, at $p = 2$ the construction
   reaches $f \in L^1(0, T; L^2(D))$.
2. For every $1 \le p \le 2$, setting $q = \frac{4p}{7p - 6}$ satisfies $q \ge 1$,
   $\frac{2}{q} + \frac{3}{p} = \frac{7}{2}$, and $\frac{1}{p} + \frac{1}{q} > 1$, so the
   conclusion of `main_theorem` holds (including $(p, q) = (2, 1)$).
3. For any prescribed finite $1 \le m, \sigma < \infty$, one may additionally arrange
   $v \in L^\sigma(0, T; L^m(D))$ while $\lim_{t \uparrow T} \|v(t)\|_{L^\infty(D)} = \infty$. -/
theorem corollary_curve {T : ℝ} (hT : 0 < T) :
    (∀ p : ℝ, 1 ≤ p →
      ∃ (f v : Spacetime3 → Vec3) (P_press : Spacetime3 → ℝ) (v₀ : Vec3 → Vec3)
        (v_ext : Spacetime3 → Vec3) (v_L2 : ℝ → CylL2) (v_V : ℝ → CylV) (α : ℝ),
        MainConstructionConclusion T p 1 α f v P_press v₀ v_ext v_L2 v_V) ∧
    (∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      let q : ℝ := 4 * p / (7 * p - 6)
      1 ≤ q ∧ 2 / q + 3 / p = 7 / 2 ∧
      ∃ (f v : Spacetime3 → Vec3) (P_press : Spacetime3 → ℝ) (v₀ : Vec3 → Vec3)
        (v_ext : Spacetime3 → Vec3) (v_L2 : ℝ → CylL2) (v_V : ℝ → CylV) (α : ℝ),
        MainConstructionConclusion T p q α f v P_press v₀ v_ext v_L2 v_V) ∧
    (∀ p q m σ : ℝ, 1 ≤ p → 1 ≤ q → 1 / p + 1 / q > 1 → 1 ≤ m → 1 ≤ σ →
      ∃ (f v : Spacetime3 → Vec3) (P_press : Spacetime3 → ℝ) (v₀ : Vec3 → Vec3)
        (v_ext : Spacetime3 → Vec3) (v_L2 : ℝ → CylL2) (v_V : ℝ → CylV) (α : ℝ),
        MainConstructionConclusion T p q α f v P_press v₀ v_ext v_L2 v_V ∧
        MeasureTheory.MemMixedLp v (ENNReal.ofReal m) (ENNReal.ofReal σ)
          cylDomainMeas (timeIntervalMeas T) ∧
        Tendsto (fun t ↦ eLpNorm (fun x ↦ v (x, t)) ∞ cylDomainMeas) (𝓝[<] T) (𝓝 ∞)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hp_pos : 0 < p := by linarith
    have hpq : 1 / p + 1 / (1 : ℝ) > 1 := by
      rw [div_one]
      linarith [show (0 : ℝ) < 1 / p by positivity]
    exact main_theorem hT hp le_rfl hpq
  · intro p hp1 hp2
    dsimp only
    have hp_pos : 0 < p := by linarith
    have hden_pos : 0 < 7 * p - 6 := by linarith
    have hq_ge1 : 1 ≤ 4 * p / (7 * p - 6) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have hline : 2 / (4 * p / (7 * p - 6)) + 3 / p = 7 / 2 := by
      field_simp [hp_pos.ne', hden_pos.ne']
      ring
    have hpq : 1 / p + 1 / (4 * p / (7 * p - 6)) > 1 := by
      have h1 : 1 / (4 * p / (7 * p - 6)) = (7 * p - 6) / (4 * p) := one_div_div _ _
      rw [h1]
      have h2 : 1 / p + (7 * p - 6) / (4 * p) - 1 = (3 * p - 2) / (4 * p) := by
        field_simp [hp_pos.ne']
        ring
      have h3 : 0 < (3 * p - 2) / (4 * p) := div_pos (by linarith) (by positivity)
      linarith
    exact ⟨hq_ge1, hline, main_theorem hT hp1 hq_ge1 hpq⟩
  · intro p q m σ hp hq hpq hm hσ
    have hm_pos : 0 < m := by linarith
    have hσ_pos : 0 < σ := by linarith
    have h2pq : 2 / p + 2 / q > 2 := by
      linarith [show 2 / p = 2 * (1 / p) by ring, show 2 / q = 2 * (1 / q) by ring]
    have hlt1 : max 0 (max (3 - 2 / p - 2 / q) (1 - 2 / m - 2 / σ)) < 1 := by
      refine max_lt zero_lt_one (max_lt (by linarith) ?_)
      have h2m : 0 < 2 / m := by positivity
      have h2σ : 0 < 2 / σ := by positivity
      linarith
    let α : ℝ := (max 0 (max (3 - 2 / p - 2 / q) (1 - 2 / m - 2 / σ)) + 1) / 2
    have hα_gt : max 0 (max (3 - 2 / p - 2 / q) (1 - 2 / m - 2 / σ)) < α := by
      dsimp [α]; linarith
    have hα_lt1 : α < 1 := by dsimp [α]; linarith
    have hα_low1 : max 0 (3 - 2 / p - 2 / q) < α :=
      lt_of_le_of_lt (max_le_max_left 0 (le_max_left _ _)) hα_gt
    have hα_low2 : 1 - 2 / m - 2 / σ < α :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hα_gt
    obtain ⟨f, v, P_press, v₀, v_ext, v_L2, v_V, hconc⟩ :=
      main_construction_of_alpha hT hp hq hα_low1 hα_lt1
    have hvm : MeasureTheory.MemMixedLp v (ENNReal.ofReal m) (ENNReal.ofReal σ)
        cylDomainMeas (timeIntervalMeas T) :=
      (hconc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m σ hm hσ).mpr hα_low2
    have hblow : Tendsto (fun t ↦ eLpNorm (fun x ↦ v (x, t)) ∞ cylDomainMeas) (𝓝[<] T) (𝓝 ∞) :=
      hconc.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨f, v, P_press, v₀, v_ext, v_L2, v_V, α, hconc, hvm, hblow⟩

end Papers.arxiv_2608_11553
