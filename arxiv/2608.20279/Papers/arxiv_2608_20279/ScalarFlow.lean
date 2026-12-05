module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Power, "Robustness of random-walk
   Metropolis for steep potentials", arXiv:2608.20279, https://arxiv.org/abs/2608.20279v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curvature-Force Profiles and Scalar Comparison Flow

Formalization of Section 2.3 and Lemma 3 of Section 2.4 of Sam Power, *Robustness of
random-walk Metropolis for steep potentials* (`arXiv:2608.20279`):

- Curvature-force profiles `IsCurvatureProfile`, $G$-smoothness `IsCurvatureForceSmooth`,
  affine $(L_0, L_1)$-smoothness `IsL0L1Smooth`, and Pareto-frontier concave profiles
  `paretoProfile`.
- The $\varepsilon$-regularized maximal scalar comparison flow `comparisonFlow` solving
  $\partial_r \Gamma(r, s) = G(\Gamma(r, s))$ with $\Gamma(0, s) = s$, including maximality,
  monotonicity, and the semigroup identity.
- Gradient comparison along line segments (`norm_gradient_add_le_comparisonFlow`).

## Main declarations

- `Papers.arxiv_2608_20279.IsCurvatureProfile`,
  `Papers.arxiv_2608_20279.IsCurvatureForceSmooth`,
  `Papers.arxiv_2608_20279.IsL0L1Smooth`,
  `Papers.arxiv_2608_20279.paretoProfile`.
- `Papers.arxiv_2608_20279.comparisonFlow`,
  `Papers.arxiv_2608_20279.comparisonFlow_zero`,
  `Papers.arxiv_2608_20279.hasDerivAt_comparisonFlow`,
  `Papers.arxiv_2608_20279.comparisonFlow_add`,
  `Papers.arxiv_2608_20279.le_comparisonFlow_of_subsol`.
- `Papers.arxiv_2608_20279.norm_gradient_add_le_comparisonFlow`.

## Source correspondence

- `steep_rwm_arxiv.tex`:
  - `\label{def:curvature-growth}`: `IsCurvatureProfile`, `IsCurvatureForceSmooth`.
  - `\label{def:L0L1}`: `IsL0L1Smooth`, `isL0L1Smooth_iff_isCurvatureForceSmooth`,
    `paretoProfile`.
  - `\label{lem:gradient-comparison}`: `comparisonFlow`,
    `norm_gradient_add_le_comparisonFlow`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology intervalIntegral

namespace Papers.arxiv_2608_20279

/-! ### Curvature-force profiles and smoothness definitions -/

/-- A function $G : \mathbb{R} \to \mathbb{R}$ is a *curvature-force profile* if it is continuous,
nondecreasing, and nonnegative on $[0, \infty)$, and admits an affine upper envelope on
$[0, \infty)$ so that the scalar comparison flow is globally defined. -/
def IsCurvatureProfile (G : ℝ → ℝ) : Prop :=
  ContinuousOn G (Ici 0) ∧ MonotoneOn G (Ici 0) ∧ (∀ s, 0 ≤ s → 0 ≤ G s) ∧
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s, 0 ≤ s → G s ≤ A + B * s

/-- Definitional unfolding of `IsCurvatureProfile`. -/
theorem isCurvatureProfile_def (G : ℝ → ℝ) :
    IsCurvatureProfile G =
      (ContinuousOn G (Ici 0) ∧ MonotoneOn G (Ici 0) ∧ (∀ s, 0 ≤ s → 0 ≤ G s) ∧
        ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s, 0 ≤ s → G s ≤ A + B * s) := rfl

/-- Unfolding equivalence for `IsCurvatureProfile`. -/
@[simp, grind =]
theorem isCurvatureProfile_iff (G : ℝ → ℝ) :
    IsCurvatureProfile G ↔
      ContinuousOn G (Ici 0) ∧ MonotoneOn G (Ici 0) ∧ (∀ s, 0 ≤ s → 0 ≤ G s) ∧
        ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s, 0 ≤ s → G s ≤ A + B * s := Iff.rfl

theorem IsCurvatureProfile.continuousOn {G : ℝ → ℝ} (hG : IsCurvatureProfile G) :
    ContinuousOn G (Ici 0) := hG.1

theorem IsCurvatureProfile.monotoneOn {G : ℝ → ℝ} (hG : IsCurvatureProfile G) :
    MonotoneOn G (Ici 0) := hG.2.1

theorem IsCurvatureProfile.nonneg {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ G s := hG.2.2.1 s hs

theorem IsCurvatureProfile.exists_affine_majorant {G : ℝ → ℝ} (hG : IsCurvatureProfile G) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s, 0 ≤ s → G s ≤ A + B * s := hG.2.2.2

/-- Any constant profile $G(s) = L$ with $L \ge 0$ is a curvature-force profile. -/
theorem isCurvatureProfile_const {L : ℝ} (hL : 0 ≤ L) : IsCurvatureProfile (fun _ ↦ L) :=
  ⟨continuousOn_const, monotoneOn_const, fun _ _ ↦ hL,
    ⟨L, 0, hL, le_rfl, fun _ _ ↦ by linarith⟩⟩

/-- Any affine profile $G(s) = L_0 + L_1 s$ with $L_0, L_1 \ge 0$ is a curvature-force profile. -/
theorem isCurvatureProfile_affine {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    IsCurvatureProfile (fun s ↦ L₀ + L₁ * s) :=
  ⟨(continuous_const.add (continuous_const.mul continuous_id)).continuousOn,
    fun _ _ _ _ hab ↦ by linarith [mul_le_mul_of_nonneg_left hab hL₁],
    fun _ hs ↦ add_nonneg hL₀ (mul_nonneg hL₁ hs),
    ⟨L₀, L₁, hL₀, hL₁, fun _ _ ↦ le_rfl⟩⟩

/-- Every concave, continuous, nondecreasing, nonnegative function on $[0, \infty)$ is a
curvature-force profile (via its supporting affine bound at $s = 1$). -/
theorem isCurvatureProfile_of_concaveOn {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0))
    (hmono : MonotoneOn G (Ici 0)) (hnonneg : ∀ s, 0 ≤ s → 0 ≤ G s)
    (hconc : ConcaveOn ℝ (Ici 0) G) : IsCurvatureProfile G := by
  refine ⟨hcont, hmono, hnonneg, G 1, G 1, hnonneg 1 zero_le_one, hnonneg 1 zero_le_one,
    fun s hs ↦ ?_⟩
  rcases le_total s 1 with hs1 | hs1
  · have hle : G s ≤ G 1 := hmono hs zero_le_one hs1
    linarith [mul_nonneg (hnonneg 1 zero_le_one) hs]
  · have hspos : 0 < s := zero_lt_one.trans_le hs1
    have hsum : (1 - 1 / s) + (1 / s) = 1 := by ring
    have h1 : (1 : ℝ) = (1 - 1 / s) • (0 : ℝ) + (1 / s) • s := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [hspos.ne']
    have hsec := hconc.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs
      (sub_nonneg.mpr ((div_le_one hspos).mpr hs1)) (by positivity) hsum
    rw [← h1] at hsec
    simp only [smul_eq_mul] at hsec
    have h0term : 0 ≤ (1 - 1 / s) * G 0 :=
      mul_nonneg (sub_nonneg.mpr ((div_le_one hspos).mpr hs1)) (hnonneg 0 le_rfl)
    have hmul : s * ((1 / s) * G s) ≤ s * G 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hs
    rw [show s * ((1 / s) * G s) = G s by field_simp [hspos.ne']] at hmul
    nlinarith [hnonneg 1 zero_le_one]

/-- A $C^2$ potential $U : E \to \mathbb{R}$ on a real Hilbert space is *$G$-smooth* if
$\|\nabla^2 U(x)\|_{\mathrm{op}} \le G(\|\nabla U(x)\|)$ for every $x \in E$. -/
def IsCurvatureForceSmooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (G : ℝ → ℝ) (U : E → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ∀ x : E, ‖fderiv ℝ (gradient U) x‖ ≤ G ‖gradient U x‖

/-- Definitional unfolding of `IsCurvatureForceSmooth`. -/
theorem isCurvatureForceSmooth_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (G : ℝ → ℝ) (U : E → ℝ) :
    IsCurvatureForceSmooth G U =
      (ContDiff ℝ 2 U ∧ ∀ x : E, ‖fderiv ℝ (gradient U) x‖ ≤ G ‖gradient U x‖) := rfl

/-- Unfolding equivalence for `IsCurvatureForceSmooth`. -/
@[simp, grind =]
theorem isCurvatureForceSmooth_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (G : ℝ → ℝ) (U : E → ℝ) :
    IsCurvatureForceSmooth G U ↔
      ContDiff ℝ 2 U ∧ ∀ x : E, ‖fderiv ℝ (gradient U) x‖ ≤ G ‖gradient U x‖ := Iff.rfl

/-- A $C^2$ potential $U : E \to \mathbb{R}$ is *$(L_0, L_1)$-smooth* if
$\|\nabla^2 U(x)\|_{\mathrm{op}} \le L_0 + L_1 \|\nabla U(x)\|$ for every $x \in E$. -/
def IsL0L1Smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L₀ L₁ : ℝ) (U : E → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ∀ x : E, ‖fderiv ℝ (gradient U) x‖ ≤ L₀ + L₁ * ‖gradient U x‖

/-- Unfolding equivalence for `IsL0L1Smooth`. -/
@[simp, grind =]
theorem isL0L1Smooth_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L₀ L₁ : ℝ) (U : E → ℝ) :
    IsL0L1Smooth L₀ L₁ U ↔
      ContDiff ℝ 2 U ∧ ∀ x : E, ‖fderiv ℝ (gradient U) x‖ ≤ L₀ + L₁ * ‖gradient U x‖ := Iff.rfl

/-- $(L_0, L_1)$-smoothness is equivalent to $G$-smoothness with $G(s) = L_0 + L_1 s$. -/
theorem isL0L1Smooth_iff_isCurvatureForceSmooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L₀ L₁ : ℝ) (U : E → ℝ) :
    IsL0L1Smooth L₀ L₁ U ↔ IsCurvatureForceSmooth (fun s ↦ L₀ + L₁ * s) U := Iff.rfl

/-- The Pareto-frontier curvature-force profile associated with a family $\Lambda$ of $(L_0, L_1)$
pairs: $G_\Lambda(r) = \inf \{ L_0 + L_1 r : (L_0, L_1) \in \Lambda \}$. -/
def paretoProfile (Λ : Set (ℝ × ℝ)) (r : ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ ↦ p.1 + p.2 * r) '' Λ)

/-- Definitional unfolding of `paretoProfile`. -/
theorem paretoProfile_def (Λ : Set (ℝ × ℝ)) (r : ℝ) :
    paretoProfile Λ r = sInf ((fun p : ℝ × ℝ ↦ p.1 + p.2 * r) '' Λ) := rfl

/-- If $U$ is $(L_0, L_1)$-smooth for every $(L_0, L_1) \in \Lambda$ with
$\Lambda \subseteq [0, \infty)^2$ nonempty, then $U$ is $G_\Lambda$-smooth and $G_\Lambda$ is
concave on $[0, \infty)$. -/
theorem isCurvatureForceSmooth_paretoProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : E → ℝ} {Λ : Set (ℝ × ℝ)}
    (hne : Λ.Nonempty) (hnonneg : ∀ p ∈ Λ, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hΛ : ∀ p ∈ Λ, IsL0L1Smooth p.1 p.2 U) :
    IsCurvatureForceSmooth (paretoProfile Λ) U ∧ ConcaveOn ℝ (Ici 0) (paretoProfile Λ) := by
  obtain ⟨p₀, hp₀⟩ := hne
  have hbdd : ∀ r ≥ 0, BddBelow ((fun p : ℝ × ℝ ↦ p.1 + p.2 * r) '' Λ) := fun r hr ↦ by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact add_nonneg (hnonneg p hp).1 (mul_nonneg (hnonneg p hp).2 hr)
  refine ⟨⟨(hΛ p₀ hp₀).1, fun x ↦ le_csInf ⟨p₀.1 + p₀.2 * ‖gradient U x‖, p₀, hp₀, rfl⟩ ?_⟩,
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hΛ p hp).2 x
  · have hcomb : a * paretoProfile Λ x + b * paretoProfile Λ y ≤
        paretoProfile Λ (a * x + b * y) := by
      refine le_csInf ⟨p₀.1 + p₀.2 * (a * x + b * y), p₀, hp₀, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      have hxle : paretoProfile Λ x ≤ p.1 + p.2 * x :=
        csInf_le (hbdd x hx) ⟨p, hp, rfl⟩
      have hyle : paretoProfile Λ y ≤ p.1 + p.2 * y :=
        csInf_le (hbdd y hy) ⟨p, hp, rfl⟩
      calc a * paretoProfile Λ x + b * paretoProfile Λ y
          ≤ a * (p.1 + p.2 * x) + b * (p.1 + p.2 * y) :=
            add_le_add (mul_le_mul_of_nonneg_left hxle ha) (mul_le_mul_of_nonneg_left hyle hb)
        _ = (a + b) * p.1 + p.2 * (a * x + b * y) := by ring
        _ = p.1 + p.2 * (a * x + b * y) := by rw [hab, one_mul]
    simpa only [smul_eq_mul] using hcomb

/-- Helper lemma: if $U$ is $C^2$ on a real Hilbert space $E$, then $\nabla U$ is $C^1$ and hence
differentiable everywhere with continuous Fréchet derivative. -/
theorem contDiff_one_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : E → ℝ} (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 1 (gradient U) := by
  have heq : gradient U = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ U := by
    funext x; rfl
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ E).symm.contDiff).comp (hU.fderiv_right le_rfl)

/-! ### Epsilon-regularized maximal scalar comparison flow -/

section ComparisonFlow

/-- Continuous extension of $G$ from $[0, \infty)$ to $\mathbb{R}$ by $u \mapsto G(\max(u, 0))$. -/
def profileExt (G : ℝ → ℝ) (u : ℝ) : ℝ := G (max u 0)

theorem profileExt_def (G : ℝ → ℝ) (u : ℝ) : profileExt G u = G (max u 0) := rfl

theorem profileExt_eq_of_nonneg (G : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    profileExt G u = G u := by
  simp [profileExt, max_eq_left hu]

theorem continuous_profileExt {G : ℝ → ℝ} (hG : IsCurvatureProfile G) :
    Continuous (profileExt G) :=
  hG.continuousOn.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0

theorem profileExt_nonneg {G : ℝ → ℝ} (hG : IsCurvatureProfile G) (u : ℝ) :
    0 ≤ profileExt G u :=
  hG.nonneg (le_max_right u 0)

/-- Integrated travel time $\Psi_{G,\varepsilon}(s, y) = \int_s^y (G_{\mathrm{ext}}(u) +
\varepsilon)^{-1}\,du$ for the strictly positive regularized profile $G_{\mathrm{ext}} +
\varepsilon$. -/
def regFlowTime (G : ℝ → ℝ) (ε s y : ℝ) : ℝ :=
  ∫ u in s..y, (profileExt G u + ε)⁻¹

theorem regFlowTime_def (G : ℝ → ℝ) (ε s y : ℝ) :
    regFlowTime G ε s y = ∫ u in s..y, (profileExt G u + ε)⁻¹ := rfl

theorem continuous_inv_profileExt_add {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε : ℝ}
    (hε : 0 < ε) : Continuous (fun u : ℝ ↦ (profileExt G u + ε)⁻¹) :=
  ((continuous_profileExt hG).add continuous_const).inv₀ fun u ↦ by
    simp only [Pi.add_apply]; have := profileExt_nonneg hG u; linarith

theorem regFlowTime_hasDerivAt {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε : ℝ}
    (hε : 0 < ε) (s y : ℝ) :
    HasDerivAt (regFlowTime G ε s) (profileExt G y + ε)⁻¹ y :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_inv_profileExt_add hG hε).intervalIntegrable s y)
    ((continuous_inv_profileExt_add hG hε).stronglyMeasurableAtFilter _ _)
    ((continuous_inv_profileExt_add hG hε).continuousAt)

theorem regFlowTime_strictMono {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε : ℝ}
    (hε : 0 < ε) (s : ℝ) : StrictMono (regFlowTime G ε s) :=
  strictMono_of_deriv_pos fun y ↦ by
    rw [(regFlowTime_hasDerivAt hG hε s y).deriv]
    exact inv_pos.mpr (by have := profileExt_nonneg hG y; linarith)

theorem regFlowTime_self (G : ℝ → ℝ) (ε s : ℝ) : regFlowTime G ε s s = 0 :=
  intervalIntegral.integral_same

private lemma regFlowTime_tendsto_atTop {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε : ℝ}
    (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (regFlowTime G ε s) atTop atTop := by
  obtain ⟨A, B, _, _, hAB⟩ := hG.exists_affine_majorant
  let M : ℝ := max (A + ε) B
  have hM : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlow : ∀ y ≥ s, M⁻¹ * Real.log ((1 + y) / (1 + s)) ≤ regFlowTime G ε s y := fun y hy ↦ by
    have hlog : ∫ u in s..y, (1 + u)⁻¹ = Real.log ((1 + y) / (1 + s)) := by
      have hderiv : ∀ u ∈ uIcc s y, HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 + u)⁻¹ u :=
        fun u hu ↦ by
        rw [uIcc_of_le hy] at hu
        have hpos : 0 < 1 + u := by linarith [hu.1]
        simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).log hpos.ne'
      have hint : IntervalIntegrable (fun u : ℝ ↦ (1 + u)⁻¹) volume s y :=
        ((continuous_const.add continuous_id).continuousOn.inv₀ fun u hu ↦ by
          simp only [Pi.add_apply, id_eq]
          rw [uIcc_of_le hy] at hu
          linarith [hu.1]).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        Real.log_div (by linarith) (by linarith)]
    rw [← hlog, ← intervalIntegral.integral_const_mul, regFlowTime]
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ M⁻¹ * (1 + u)⁻¹) volume s y :=
      (((continuous_const.add continuous_id).continuousOn.inv₀ fun u hu ↦ by
        simp only [Pi.add_apply, id_eq]; rw [uIcc_of_le hy] at hu; linarith [hu.1]).const_mul
        M⁻¹).intervalIntegrable
    refine intervalIntegral.integral_mono_on hy hint1
      ((continuous_inv_profileExt_add hG hε).intervalIntegrable s y) fun u hu ↦ ?_
    have hu0 : 0 ≤ u := hs.trans hu.1
    rw [profileExt_eq_of_nonneg G hu0]
    have h1 : G u + ε ≤ (1 + u) * M := by
      have hA_le : A + ε ≤ M := le_max_left _ _
      have hB_le : B ≤ M := le_max_right _ _
      nlinarith [hAB u hu0]
    have hpos1 : 0 < G u + ε := by linarith [hG.nonneg hu0]
    rw [← mul_inv_rev]
    exact inv_anti₀ hpos1 h1
  refine tendsto_atTop_mono' atTop (eventually_ge_atTop s |>.mono fun y hy ↦ hlow y hy) ?_
  have hdiv : Tendsto (fun y : ℝ ↦ (1 + y) / (1 + s)) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by linarith) (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  exact Tendsto.const_mul_atTop (inv_pos.mpr hM) (Real.tendsto_log_atTop.comp hdiv)

private lemma existsUnique_regFlow {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε : ℝ}
    (hε : 0 < ε) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ∃! y : ℝ, s ≤ y ∧ regFlowTime G ε s y = r := by
  have hcont : Continuous (regFlowTime G ε s) :=
    Differentiable.continuous fun y ↦ (regFlowTime_hasDerivAt hG hε s y).differentiableAt
  obtain ⟨Y, hY⟩ := (tendsto_atTop.mp (regFlowTime_tendsto_atTop hG hε hs) r).exists_forall_of_atTop
  have hY' : s ≤ max s Y ∧ r ≤ regFlowTime G ε s (max s Y) :=
    ⟨le_max_left s Y, hY (max s Y) (le_max_right s Y)⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hY'.1 hcont.continuousOn
    ⟨by rw [regFlowTime_self]; exact hr, hY'.2⟩
  exact ⟨y, ⟨hy_mem.1, hy_eq⟩, fun y' ⟨_, hy'_eq⟩ ↦
    (regFlowTime_strictMono hG hε s).injective (hy'_eq.trans hy_eq.symm)⟩

/-- Regularized comparison flow $\Gamma_{G,\varepsilon}(r, s)$ for $r, s \ge 0$ and
$\varepsilon > 0$, defined as the supremum of $y \ge s$ with
$\int_s^y (G_{\mathrm{ext}}(u) + \varepsilon)^{-1}\,du \le r$. -/
def regFlow (G : ℝ → ℝ) (ε r s : ℝ) : ℝ :=
  sSup {y : ℝ | s ≤ y ∧ regFlowTime G ε s y ≤ r}

theorem regFlow_spec {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε : ℝ}
    (hε : 0 < ε) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    s ≤ regFlow G ε r s ∧ regFlowTime G ε s (regFlow G ε r s) = r := by
  obtain ⟨y₀, ⟨hy₀_s, hy₀_eq⟩, _⟩ := existsUnique_regFlow hG hε hs hr
  have hmono := regFlowTime_strictMono hG hε s
  have heq_set : {y : ℝ | s ≤ y ∧ regFlowTime G ε s y ≤ r} = Icc s y₀ := by
    ext y
    simp only [mem_ofPred_eq, mem_Icc]
    refine ⟨fun ⟨hys, hyr⟩ ↦ ⟨hys, ?_⟩, fun ⟨hys, hyy₀⟩ ↦ ⟨hys, ?_⟩⟩
    · by_contra hgt; push Not at hgt
      linarith [hmono hgt]
    · rw [← hy₀_eq]; exact hmono.monotone hyy₀
  rw [regFlow, heq_set, csSup_Icc hy₀_s]
  exact ⟨hy₀_s, hy₀_eq⟩

theorem regFlow_zero {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε : ℝ}
    (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) : regFlow G ε 0 s = s := by
  obtain ⟨_, hy_eq⟩ := regFlow_spec hG hε hs le_rfl
  exact (regFlowTime_strictMono hG hε s).injective (hy_eq.trans (regFlowTime_self G ε s).symm)

theorem regFlow_mono_left {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε : ℝ}
    (hε : 0 < ε) {s r₁ r₂ : ℝ} (hs : 0 ≤ s) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    regFlow G ε r₁ s ≤ regFlow G ε r₂ s := by
  obtain ⟨_, h1⟩ := regFlow_spec hG hε hs hr₁
  obtain ⟨_, h2⟩ := regFlow_spec hG hε hs (hr₁.trans hr)
  by_contra hgt; push Not at hgt
  linarith [(regFlowTime_strictMono hG hε s) hgt]

private lemma regFlow_mono_right {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε : ℝ}
    (hε : 0 < ε) {s₁ s₂ r : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hr : 0 ≤ r) :
    regFlow G ε r s₁ ≤ regFlow G ε r s₂ := by
  set y₂ := regFlow G ε r s₂
  have hy₂_s₂ : s₂ ≤ y₂ := (regFlow_spec hG hε (hs₁.trans hs) hr).1
  have hy₂_eq : regFlowTime G ε s₂ y₂ = r := (regFlow_spec hG hε (hs₁.trans hs) hr).2
  have hint : IntervalIntegrable (fun u ↦ (profileExt G u + ε)⁻¹) volume s₁ y₂ :=
    (continuous_inv_profileExt_add hG hε).intervalIntegrable s₁ y₂
  have hsub1 : uIcc s₁ s₂ ⊆ uIcc s₁ y₂ := by
    rw [uIcc_of_le hs, uIcc_of_le (hs.trans hy₂_s₂)]
    exact Icc_subset_Icc_right hy₂_s₂
  have hsub2 : uIcc s₂ y₂ ⊆ uIcc s₁ y₂ := by
    rw [uIcc_of_le hy₂_s₂, uIcc_of_le (hs.trans hy₂_s₂)]
    exact Icc_subset_Icc_left hs
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hsub1) (hint.mono_set hsub2)
  have hnonneg : 0 ≤ regFlowTime G ε s₁ s₂ :=
    intervalIntegral.integral_nonneg (μ := volume) hs fun u _ ↦
      inv_nonneg.mpr (by have := profileExt_nonneg hG u; linarith)
  have hge_r : r ≤ regFlowTime G ε s₁ y₂ := by
    have : regFlowTime G ε s₁ s₂ + regFlowTime G ε s₂ y₂ = regFlowTime G ε s₁ y₂ := hsplit
    dsimp only [regFlowTime] at *
    rw [← this, hy₂_eq]
    exact le_add_of_nonneg_left hnonneg
  have h1_eq : regFlowTime G ε s₁ (regFlow G ε r s₁) = r := (regFlow_spec hG hε hs₁ hr).2
  by_contra hgt; push Not at hgt
  have hlt := (regFlowTime_strictMono hG hε s₁) hgt
  dsimp only [regFlowTime] at *
  linarith

private lemma regFlow_anti_eps {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    regFlow G ε₁ r s ≤ regFlow G ε₂ r s := by
  set y₁ := regFlow G ε₁ r s
  have hy₁_s : s ≤ y₁ := (regFlow_spec hG hε₁ hs hr).1
  have hy₁_eq : regFlowTime G ε₁ s y₁ = r := (regFlow_spec hG hε₁ hs hr).2
  have hε₂ : 0 < ε₂ := hε₁.trans_le hε
  have hle : regFlowTime G ε₂ s y₁ ≤ r := by
    rw [← hy₁_eq]
    refine intervalIntegral.integral_mono_on hy₁_s
      ((continuous_inv_profileExt_add hG hε₂).intervalIntegrable s y₁)
      ((continuous_inv_profileExt_add hG hε₁).intervalIntegrable s y₁) fun u _ ↦ ?_
    have : 0 ≤ profileExt G u := profileExt_nonneg hG u
    exact inv_anti₀ (by linarith) (by linarith)
  have h2_eq : regFlowTime G ε₂ s (regFlow G ε₂ r s) = r := (regFlow_spec hG hε₂ hs hr).2
  by_contra hgt; push Not at hgt
  have hlt := (regFlowTime_strictMono hG hε₂ s) hgt
  dsimp only [regFlowTime] at *
  linarith

private lemma regFlow_increment_bounds {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε : ℝ}
    (hε : 0 < ε) {s t₁ t₂ : ℝ} (hs : 0 ≤ s) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    (G (regFlow G ε t₁ s) + ε) * (t₂ - t₁) ≤ regFlow G ε t₂ s - regFlow G ε t₁ s ∧
      regFlow G ε t₂ s - regFlow G ε t₁ s ≤ (G (regFlow G ε t₂ s) + ε) * (t₂ - t₁) := by
  set y₁ := regFlow G ε t₁ s
  set y₂ := regFlow G ε t₂ s
  have hy₁_s : s ≤ y₁ := (regFlow_spec hG hε hs ht₁).1
  have hy₁_0 : 0 ≤ y₁ := hs.trans hy₁_s
  have hy₁₂ : y₁ ≤ y₂ := regFlow_mono_left hG hε hs ht₁ ht
  have hy₂_0 : 0 ≤ y₂ := hy₁_0.trans hy₁₂
  have hint : IntervalIntegrable (fun u ↦ (profileExt G u + ε)⁻¹) volume s y₂ :=
    (continuous_inv_profileExt_add hG hε).intervalIntegrable s y₂
  have hsub1 : uIcc s y₁ ⊆ uIcc s y₂ := by
    rw [uIcc_of_le hy₁_s, uIcc_of_le (hy₁_s.trans hy₁₂)]
    exact Icc_subset_Icc_right hy₁₂
  have hsub2 : uIcc y₁ y₂ ⊆ uIcc s y₂ := by
    rw [uIcc_of_le hy₁₂, uIcc_of_le (hy₁_s.trans hy₁₂)]
    exact Icc_subset_Icc_left hy₁_s
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hsub1) (hint.mono_set hsub2)
  have hdiff_t : t₂ - t₁ = ∫ u in y₁..y₂, (profileExt G u + ε)⁻¹ := by
    have h1 : regFlowTime G ε s y₁ = t₁ := (regFlow_spec hG hε hs ht₁).2
    have h2 : regFlowTime G ε s y₂ = t₂ := (regFlow_spec hG hε hs (ht₁.trans ht)).2
    have : regFlowTime G ε s y₁ + regFlowTime G ε y₁ y₂ = regFlowTime G ε s y₂ := hsplit
    dsimp only [regFlowTime] at *
    linarith
  have hpos1 : 0 < G y₁ + ε := by linarith [hG.nonneg hy₁_0]
  have hpos2 : 0 < G y₂ + ε := by linarith [hG.nonneg hy₂_0]
  have hlow_int : (y₂ - y₁) * (G y₂ + ε)⁻¹ ≤ ∫ u in y₁..y₂, (profileExt G u + ε)⁻¹ := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hy₁₂ intervalIntegrable_const
      ((continuous_inv_profileExt_add hG hε).intervalIntegrable y₁ y₂) fun u hu ↦ ?_
    have hu0 : 0 ≤ u := hy₁_0.trans hu.1
    rw [profileExt_eq_of_nonneg G hu0]
    have hGu : G u ≤ G y₂ := hG.monotoneOn hu0 hy₂_0 hu.2
    exact inv_anti₀ (by linarith [hG.nonneg hu0]) (by linarith)
  have hhi_int : (∫ u in y₁..y₂, (profileExt G u + ε)⁻¹) ≤ (y₂ - y₁) * (G y₁ + ε)⁻¹ := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hy₁₂
      ((continuous_inv_profileExt_add hG hε).intervalIntegrable y₁ y₂) intervalIntegrable_const
      fun u hu ↦ ?_
    have hu0 : 0 ≤ u := hy₁_0.trans hu.1
    rw [profileExt_eq_of_nonneg G hu0]
    have hGu : G y₁ ≤ G u := hG.monotoneOn hy₁_0 hu0 hu.1
    exact inv_anti₀ hpos1 (by linarith)
  rw [← hdiff_t] at hlow_int hhi_int
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hhi_int hpos1.le
    rw [show (G y₁ + ε) * ((y₂ - y₁) * (G y₁ + ε)⁻¹) = y₂ - y₁ by field_simp [hpos1.ne']] at this
    exact this
  · have := mul_le_mul_of_nonneg_left hlow_int hpos2.le
    rw [show (G y₂ + ε) * ((y₂ - y₁) * (G y₂ + ε)⁻¹) = y₂ - y₁ by field_simp [hpos2.ne']] at this
    exact this

private lemma regFlow_continuousOn {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε : ℝ}
    (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun t ↦ regFlow G ε t s) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro r hr δ hδ
  have hr0 : 0 ≤ r := hr
  set M := G (regFlow G ε (r + 1) s) + ε
  have hM : 0 < M := by
    have : 0 ≤ regFlow G ε (r + 1) s := hs.trans (regFlow_spec hG hε hs (by linarith)).1
    linarith [hG.nonneg this]
  refine ⟨min 1 (δ / (2 * M)), lt_min zero_lt_one (by positivity), fun t ht htr ↦ ?_⟩
  have ht0 : 0 ≤ t := ht
  rw [Real.dist_eq] at htr ⊢
  rcases le_total t r with hle | hge
  · have hb := regFlow_increment_bounds hG hε hs ht0 hle
    have hM_ge : G (regFlow G ε r s) + ε ≤ M := by
      have hm := hG.monotoneOn (hs.trans (regFlow_spec hG hε hs hr0).1)
        (hs.trans (regFlow_spec hG hε hs (by linarith : 0 ≤ r + 1)).1)
        (regFlow_mono_left hG hε hs hr0 (by linarith : r ≤ r + 1))
      dsimp only [M]; linarith
    have hdiff_nonneg : 0 ≤ regFlow G ε r s - regFlow G ε t s :=
      sub_nonneg.mpr (regFlow_mono_left hG hε hs ht0 hle)
    rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
    have htr' : r - t < δ / (2 * M) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at htr
      exact htr.trans_le (min_le_right _ _)
    calc regFlow G ε r s - regFlow G ε t s
        ≤ (G (regFlow G ε r s) + ε) * (r - t) := hb.2
      _ ≤ M * (r - t) := mul_le_mul_of_nonneg_right hM_ge (sub_nonneg.mpr hle)
      _ ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left htr'.le hM.le
      _ = δ / 2 := by field_simp [hM.ne']
      _ < δ := half_lt_self hδ
  · have hb := regFlow_increment_bounds hG hε hs hr0 hge
    have hM_ge : G (regFlow G ε t s) + ε ≤ M := by
      have htr1 : t ≤ r + 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hge)] at htr
        linarith [htr.trans_le (min_le_left _ _)]
      have hm := hG.monotoneOn (hs.trans (regFlow_spec hG hε hs ht0).1)
        (hs.trans (regFlow_spec hG hε hs (by linarith : 0 ≤ r + 1)).1)
        (regFlow_mono_left hG hε hs ht0 htr1)
      dsimp only [M]; linarith
    have hdiff_nonneg : 0 ≤ regFlow G ε t s - regFlow G ε r s :=
      sub_nonneg.mpr (regFlow_mono_left hG hε hs hr0 hge)
    rw [abs_of_nonneg hdiff_nonneg]
    have htr' : t - r < δ / (2 * M) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hge)] at htr
      exact htr.trans_le (min_le_right _ _)
    calc regFlow G ε t s - regFlow G ε r s
        ≤ (G (regFlow G ε t s) + ε) * (t - r) := hb.2
      _ ≤ M * (t - r) := mul_le_mul_of_nonneg_right hM_ge (sub_nonneg.mpr hge)
      _ ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left htr'.le hM.le
      _ = δ / 2 := by field_simp [hM.ne']
      _ < δ := half_lt_self hδ

private lemma regFlow_hasDerivAt {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {ε : ℝ}
    (hε : 0 < ε) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    HasDerivAt (fun t ↦ regFlow G ε t s) (G (regFlow G ε r s) + ε) r := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont_G : ContinuousAt (fun t ↦ G (regFlow G ε t s) + ε) r := by
    have hcont_ext : Continuous (fun t ↦ profileExt G (regFlow G ε (max t 0) s) + ε) :=
      ((continuous_profileExt hG).comp
        (regFlow_continuousOn hG hε hs |>.comp_continuous (continuous_id.max continuous_const)
          fun t ↦ le_max_right t 0)).add continuous_const
    refine hcont_ext.continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have ht0 : 0 ≤ t := ht.le
    have hy0 : 0 ≤ regFlow G ε t s := hs.trans (regFlow_spec hG hε hs ht0).1
    simp [max_eq_left ht0, profileExt_eq_of_nonneg G hy0]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η₁, hη₁, hG_near⟩ := Metric.continuousAt_iff.mp hcont_G (δ / 2) (half_pos hδ)
  have hηr : 0 < min η₁ r := lt_min hη₁ hr
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds r hηr)] with t hne ht_ball
  have ht_dist : |t - r| < min η₁ r := by simpa [Real.dist_eq] using ht_ball
  have ht_pos : 0 < t := by linarith [(abs_lt.mp (ht_dist.trans_le (min_le_right _ _))).1]
  have hGt : |G (regFlow G ε t s) + ε - (G (regFlow G ε r s) + ε)| < δ / 2 := by
    simpa [Real.dist_eq] using hG_near (by
      simpa [Real.dist_eq] using ht_dist.trans_le (min_le_left _ _))
  rw [slope_def_field, Real.dist_eq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb := regFlow_increment_bounds hG hε hs ht_pos.le hlt.le
    have hsub_neg : t - r < 0 := sub_neg.mpr hlt
    have hquo_lo : G (regFlow G ε t s) + ε ≤ (regFlow G ε t s - regFlow G ε r s) / (t - r) := by
      rw [le_div_iff_of_neg hsub_neg]
      have : (G (regFlow G ε t s) + ε) * (r - t) ≤
          regFlow G ε r s - regFlow G ε t s := hb.1
      linarith
    have hquo_hi : (regFlow G ε t s - regFlow G ε r s) / (t - r) ≤ G (regFlow G ε r s) + ε := by
      rw [div_le_iff_of_neg hsub_neg]
      have : regFlow G ε r s - regFlow G ε t s ≤
          (G (regFlow G ε r s) + ε) * (r - t) := hb.2
      linarith
    rw [abs_lt]
    refine ⟨by linarith [(abs_lt.mp hGt).1], by linarith⟩
  · have hb := regFlow_increment_bounds hG hε hs hr.le hgt.le
    have hsub_pos : 0 < t - r := sub_pos.mpr hgt
    have hquo_lo : G (regFlow G ε r s) + ε ≤ (regFlow G ε t s - regFlow G ε r s) / (t - r) := by
      rw [le_div_iff₀ hsub_pos]; exact hb.1
    have hquo_hi : (regFlow G ε t s - regFlow G ε r s) / (t - r) ≤ G (regFlow G ε t s) + ε := by
      rw [div_le_iff₀ hsub_pos]; exact hb.2
    rw [abs_lt]
    refine ⟨by linarith, by linarith [(abs_lt.mp hGt).2]⟩

/-- The maximal scalar comparison flow $\Gamma_G(r, s)$ solving
$\partial_r \Gamma_G(r, s) = G(\Gamma_G(r, s))$ with $\Gamma_G(0, s) = s$, defined as the limit
$\inf_{\varepsilon > 0} \Gamma_{G,\varepsilon}(r, s)$ of the strictly positive regularized flows. -/
def comparisonFlow (G : ℝ → ℝ) (r s : ℝ) : ℝ :=
  sInf ((fun ε : ℝ ↦ regFlow G ε r s) '' Ioi 0)

/-- Definitional unfolding of `comparisonFlow`. -/
theorem comparisonFlow_def (G : ℝ → ℝ) (r s : ℝ) :
    comparisonFlow G r s = sInf ((fun ε : ℝ ↦ regFlow G ε r s) '' Ioi 0) := rfl

theorem comparisonFlow_bddBelow {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    BddBelow ((fun ε : ℝ ↦ regFlow G ε r s) '' Ioi 0) := by
  refine ⟨s, ?_⟩
  rintro _ ⟨ε, (hε : 0 < ε), rfl⟩
  exact (regFlow_spec hG hε hs hr).1

/-- At $r = 0$, the comparison flow evaluates to $s$. -/
@[grind =]
theorem comparisonFlow_zero {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {s : ℝ} (hs : 0 ≤ s) :
    comparisonFlow G 0 s = s := by
  have heq : (fun ε : ℝ ↦ regFlow G ε 0 s) '' Ioi 0 = {s} := by
    ext y
    simp only [mem_image, mem_Ioi, mem_singleton_iff]
    refine ⟨?_, fun hy ↦ ⟨1, zero_lt_one, by rw [hy]; exact regFlow_zero hG zero_lt_one hs⟩⟩
    rintro ⟨ε, hε, rfl⟩
    exact regFlow_zero hG hε hs
  rw [comparisonFlow, heq, csInf_singleton]

/-- For $r, s \ge 0$, $\Gamma_G(r, s) \ge s$ (and in particular $\Gamma_G(r, s) \ge 0$). -/
theorem self_le_comparisonFlow {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    s ≤ comparisonFlow G r s := by
  refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨ε, (hε : 0 < ε), rfl⟩
  exact (regFlow_spec hG hε hs hr).1

/-- Nonnegativity of `comparisonFlow` on $[0, \infty)^2$. -/
theorem comparisonFlow_nonneg {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ comparisonFlow G r s :=
  hs.trans (self_le_comparisonFlow hG hr hs)

/-- Joint monotonicity of $\Gamma_G(r, s)$ in $(r, s)$ on $[0, \infty)^2$. -/
theorem comparisonFlow_mono {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {r₁ r₂ s₁ s₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    comparisonFlow G r₁ s₁ ≤ comparisonFlow G r₂ s₂ := by
  refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨ε, (hε : 0 < ε), rfl⟩
  exact (csInf_le (comparisonFlow_bddBelow hG hr₁ hs₁) ⟨ε, hε, rfl⟩).trans
    ((regFlow_mono_left hG hε hs₁ hr₁ hr).trans (regFlow_mono_right hG hε hs₁ hs (hr₁.trans hr)))

/-- Monotonicity of $\Gamma_G(r, s)$ with respect to the curvature-force profile $G$. -/
theorem comparisonFlow_mono_profile {G₁ G₂ : ℝ → ℝ} (hG₁ : IsCurvatureProfile G₁)
    (hG₂ : IsCurvatureProfile G₂) (hG : ∀ u, 0 ≤ u → G₁ u ≤ G₂ u) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    comparisonFlow G₁ r s ≤ comparisonFlow G₂ r s := by
  refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨ε, (hε : 0 < ε), rfl⟩
  have h1_le_2 : regFlow G₁ (ε / 2) r s ≤ regFlow G₂ ε r s := by
    set y₁ := regFlow G₁ (ε / 2) r s
    have hy₁_s : s ≤ y₁ := (regFlow_spec hG₁ (half_pos hε) hs hr).1
    have hy₁_eq : regFlowTime G₁ (ε / 2) s y₁ = r := (regFlow_spec hG₁ (half_pos hε) hs hr).2
    have htime : regFlowTime G₂ ε s y₁ ≤ r := by
      rw [← hy₁_eq]
      refine intervalIntegral.integral_mono_on hy₁_s
        ((continuous_inv_profileExt_add hG₂ hε).intervalIntegrable s y₁)
        ((continuous_inv_profileExt_add hG₁ (half_pos hε)).intervalIntegrable s y₁) fun u hu ↦ ?_
      have hu0 : 0 ≤ u := hs.trans hu.1
      rw [profileExt_eq_of_nonneg G₁ hu0, profileExt_eq_of_nonneg G₂ hu0]
      have hGu : G₁ u ≤ G₂ u := hG u hu0
      have hG10 : 0 ≤ G₁ u := hG₁.nonneg hu0
      exact inv_anti₀ (by linarith) (by linarith)
    have hy₂_eq : regFlowTime G₂ ε s (regFlow G₂ ε r s) = r := (regFlow_spec hG₂ hε hs hr).2
    by_contra hgt; push Not at hgt
    linarith [(regFlowTime_strictMono hG₂ hε s) hgt]
  exact (csInf_le (comparisonFlow_bddBelow hG₁ hr hs) ⟨ε / 2, half_pos hε, rfl⟩).trans h1_le_2

/-- Two-sided finite-difference bounds for $\Gamma_G(\cdot, s)$ on $[0, \infty)$. -/
theorem comparisonFlow_increment_bounds {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {s t₁ t₂ : ℝ}
    (hs : 0 ≤ s) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    G (comparisonFlow G t₁ s) * (t₂ - t₁) ≤ comparisonFlow G t₂ s - comparisonFlow G t₁ s ∧
      comparisonFlow G t₂ s - comparisonFlow G t₁ s ≤ G (comparisonFlow G t₂ s) * (t₂ - t₁) := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht
  have hy₁_0 : 0 ≤ comparisonFlow G t₁ s := comparisonFlow_nonneg hG ht₁ hs
  have hy₂_0 : 0 ≤ comparisonFlow G t₂ s := comparisonFlow_nonneg hG ht₂ hs
  refine ⟨?_, ?_⟩
  · have hsub : comparisonFlow G t₁ s + G (comparisonFlow G t₁ s) * (t₂ - t₁) ≤
        comparisonFlow G t₂ s := by
      refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
      rintro _ ⟨ε, (hε : 0 < ε), rfl⟩
      have hb := regFlow_increment_bounds hG hε hs ht₁ ht
      have hy₁_le : comparisonFlow G t₁ s ≤ regFlow G ε t₁ s :=
        csInf_le (comparisonFlow_bddBelow hG ht₁ hs) ⟨ε, hε, rfl⟩
      have hm := hG.monotoneOn hy₁_0 (hy₁_0.trans hy₁_le) hy₁_le
      have hG_le : G (comparisonFlow G t₁ s) ≤ G (regFlow G ε t₁ s) + ε := by linarith
      nlinarith
    linarith
  · rcases eq_or_lt_of_le ht with rfl | hlt
    · simp
    have hdt : 0 < t₂ - t₁ := sub_pos.mpr hlt
    by_contra hgt; push Not at hgt
    set δ := (comparisonFlow G t₂ s - comparisonFlow G t₁ s -
      G (comparisonFlow G t₂ s) * (t₂ - t₁)) / (2 * (t₂ - t₁))
    have hδ : 0 < δ := by positivity
    have hex₁ : ∃ ε₁ > 0, regFlow G ε₁ t₁ s < comparisonFlow G t₁ s + δ * (t₂ - t₁) / 2 := by
      have hlt₁ : comparisonFlow G t₁ s < comparisonFlow G t₁ s + δ * (t₂ - t₁) / 2 := by
        linarith [mul_pos hδ hdt]
      obtain ⟨_, ⟨ε₁, hε₁, rfl⟩, hmem⟩ :=
        exists_lt_of_csInf_lt ((nonempty_Ioi (a := (0 : ℝ))).image _) hlt₁
      exact ⟨ε₁, hε₁, hmem⟩
    have hcont_G : ContinuousWithinAt G (Ici 0) (comparisonFlow G t₂ s) :=
      hG.continuousOn _ hy₂_0
    obtain ⟨η, hη, hG_ball⟩ := Metric.continuousWithinAt_iff.mp hcont_G (δ / 2) (half_pos hδ)
    have hex₂ : ∃ ε₂ > 0, regFlow G ε₂ t₂ s < comparisonFlow G t₂ s + η := by
      obtain ⟨_, ⟨ε₂, hε₂, rfl⟩, hmem⟩ :=
        exists_lt_of_csInf_lt ((nonempty_Ioi (a := (0 : ℝ))).image _) (lt_add_of_pos_right _ hη)
      exact ⟨ε₂, hε₂, hmem⟩
    obtain ⟨ε₁, hε₁, h1⟩ := hex₁
    obtain ⟨ε₂, hε₂, h2⟩ := hex₂
    let ε := min (min ε₁ ε₂) (δ / 2)
    have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (half_pos hδ)
    have h1' : regFlow G ε t₁ s < comparisonFlow G t₁ s + δ * (t₂ - t₁) / 2 :=
      (regFlow_anti_eps hG hε ((min_le_left _ _).trans (min_le_left _ _)) hs ht₁).trans_lt h1
    have h2' : regFlow G ε t₂ s < comparisonFlow G t₂ s + η :=
      (regFlow_anti_eps hG hε ((min_le_left _ _).trans (min_le_right _ _)) hs ht₂).trans_lt h2
    have h2_ge : comparisonFlow G t₂ s ≤ regFlow G ε t₂ s :=
      csInf_le (comparisonFlow_bddBelow hG ht₂ hs) ⟨ε, hε, rfl⟩
    have hdist2 : dist (regFlow G ε t₂ s) (comparisonFlow G t₂ s) < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h2_ge)]; linarith
    have hG_near : G (regFlow G ε t₂ s) < G (comparisonFlow G t₂ s) + δ / 2 := by
      have hb := hG_ball (hy₂_0.trans h2_ge) hdist2
      rw [Real.dist_eq] at hb
      linarith [(abs_lt.mp hb).2]
    have hε_le : ε ≤ δ / 2 := min_le_right _ _
    have hb := regFlow_increment_bounds hG hε hs ht₁ ht
    have h2_le_expand : regFlow G ε t₂ s ≤
        regFlow G ε t₁ s + (G (regFlow G ε t₂ s) + ε) * (t₂ - t₁) := by linarith [hb.2]
    have hG_eps_lt : G (regFlow G ε t₂ s) + ε < G (comparisonFlow G t₂ s) + δ := by linarith
    have hprod_lt : (G (regFlow G ε t₂ s) + ε) * (t₂ - t₁) <
        (G (comparisonFlow G t₂ s) + δ) * (t₂ - t₁) :=
      mul_lt_mul_of_pos_right hG_eps_lt hdt
    have hfinal : regFlow G ε t₂ s < comparisonFlow G t₂ s := by
      have hδ_eq : δ * (2 * (t₂ - t₁)) = comparisonFlow G t₂ s - comparisonFlow G t₁ s -
          G (comparisonFlow G t₂ s) * (t₂ - t₁) := div_mul_cancel₀ _ (by linarith)
      linarith
    linarith

/-- Continuity of $r \mapsto \Gamma_G(r, s)$ on $[0, \infty)$. -/
theorem continuousOn_comparisonFlow {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun r ↦ comparisonFlow G r s) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro r hr δ hδ
  have hr0 : 0 ≤ r := hr
  set M := G (comparisonFlow G (r + 1) s) + 1
  have hM : 0 < M := by
    have h0 := hG.nonneg (comparisonFlow_nonneg hG (by linarith : 0 ≤ r + 1) hs)
    dsimp only [M]; linarith
  refine ⟨min 1 (δ / (2 * M)), lt_min zero_lt_one (by positivity), fun t ht htr ↦ ?_⟩
  have ht0 : 0 ≤ t := ht
  rw [Real.dist_eq] at htr ⊢
  rcases le_total t r with hle | hge
  · have hb := comparisonFlow_increment_bounds hG hs ht0 hle
    have hM_ge : G (comparisonFlow G r s) ≤ M := by
      have hm := hG.monotoneOn (comparisonFlow_nonneg hG hr0 hs)
        (comparisonFlow_nonneg hG (by linarith : 0 ≤ r + 1) hs)
        (comparisonFlow_mono hG hr0 (by linarith : r ≤ r + 1) hs le_rfl)
      dsimp only [M]; linarith
    have hdiff_nonneg : 0 ≤ comparisonFlow G r s - comparisonFlow G t s :=
      sub_nonneg.mpr (comparisonFlow_mono hG ht0 hle hs le_rfl)
    rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
    have htr' : r - t < δ / (2 * M) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at htr
      exact htr.trans_le (min_le_right _ _)
    calc comparisonFlow G r s - comparisonFlow G t s
        ≤ G (comparisonFlow G r s) * (r - t) := hb.2
      _ ≤ M * (r - t) := mul_le_mul_of_nonneg_right hM_ge (sub_nonneg.mpr hle)
      _ ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left htr'.le hM.le
      _ = δ / 2 := by field_simp [hM.ne']
      _ < δ := half_lt_self hδ
  · have hb := comparisonFlow_increment_bounds hG hs hr0 hge
    have hM_ge : G (comparisonFlow G t s) ≤ M := by
      have htr1 : t ≤ r + 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hge)] at htr
        linarith [htr.trans_le (min_le_left _ _)]
      have hm := hG.monotoneOn (comparisonFlow_nonneg hG ht0 hs)
        (comparisonFlow_nonneg hG (by linarith : 0 ≤ r + 1) hs)
        (comparisonFlow_mono hG ht0 htr1 hs le_rfl)
      dsimp only [M]; linarith
    have hdiff_nonneg : 0 ≤ comparisonFlow G t s - comparisonFlow G r s :=
      sub_nonneg.mpr (comparisonFlow_mono hG hr0 hge hs le_rfl)
    rw [abs_of_nonneg hdiff_nonneg]
    have htr' : t - r < δ / (2 * M) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hge)] at htr
      exact htr.trans_le (min_le_right _ _)
    calc comparisonFlow G t s - comparisonFlow G r s
        ≤ G (comparisonFlow G t s) * (t - r) := hb.2
      _ ≤ M * (t - r) := mul_le_mul_of_nonneg_right hM_ge (sub_nonneg.mpr hge)
      _ ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left htr'.le hM.le
      _ = δ / 2 := by field_simp [hM.ne']
      _ < δ := half_lt_self hδ

/-- For $r > 0$ and $s \ge 0$, $t \mapsto \Gamma_G(t, s)$ is differentiable at $r$ with
$\frac{\partial}{\partial r} \Gamma_G(r, s) = G(\Gamma_G(r, s))$. -/
theorem hasDerivAt_comparisonFlow {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) :
    HasDerivAt (fun t ↦ comparisonFlow G t s) (G (comparisonFlow G r s)) r := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont_G : ContinuousAt (fun t ↦ G (comparisonFlow G t s)) r := by
    have hcont_ext : Continuous (fun t ↦ profileExt G (comparisonFlow G (max t 0) s)) :=
      (continuous_profileExt hG).comp
        ((continuousOn_comparisonFlow hG hs).comp_continuous (continuous_id.max continuous_const)
          fun t ↦ le_max_right t 0)
    refine hcont_ext.continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have ht0 : 0 ≤ t := ht.le
    simp [max_eq_left ht0, profileExt_eq_of_nonneg G (comparisonFlow_nonneg hG ht0 hs)]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η₁, hη₁, hG_near⟩ := Metric.continuousAt_iff.mp hcont_G (δ / 2) (half_pos hδ)
  have hηr : 0 < min η₁ r := lt_min hη₁ hr
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds r hηr)] with t hne ht_ball
  have ht_dist : |t - r| < min η₁ r := by simpa [Real.dist_eq] using ht_ball
  have ht_pos : 0 < t := by linarith [(abs_lt.mp (ht_dist.trans_le (min_le_right _ _))).1]
  have hGt : |G (comparisonFlow G t s) - G (comparisonFlow G r s)| < δ / 2 := by
    simpa [Real.dist_eq] using hG_near (by
      simpa [Real.dist_eq] using ht_dist.trans_le (min_le_left _ _))
  rw [slope_def_field, Real.dist_eq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb := comparisonFlow_increment_bounds hG hs ht_pos.le hlt.le
    have hsub_neg : t - r < 0 := sub_neg.mpr hlt
    have hquo_lo : G (comparisonFlow G t s) ≤
        (comparisonFlow G t s - comparisonFlow G r s) / (t - r) := by
      rw [le_div_iff_of_neg hsub_neg]
      have : G (comparisonFlow G t s) * (r - t) ≤
          comparisonFlow G r s - comparisonFlow G t s := hb.1
      linarith
    have hquo_hi : (comparisonFlow G t s - comparisonFlow G r s) / (t - r) ≤
        G (comparisonFlow G r s) := by
      rw [div_le_iff_of_neg hsub_neg]
      have : comparisonFlow G r s - comparisonFlow G t s ≤
          G (comparisonFlow G r s) * (r - t) := hb.2
      linarith
    rw [abs_lt]
    refine ⟨by linarith [(abs_lt.mp hGt).1], by linarith⟩
  · have hb := comparisonFlow_increment_bounds hG hs hr.le hgt.le
    have hsub_pos : 0 < t - r := sub_pos.mpr hgt
    have hquo_lo : G (comparisonFlow G r s) ≤
        (comparisonFlow G t s - comparisonFlow G r s) / (t - r) := by
      rw [le_div_iff₀ hsub_pos]; exact hb.1
    have hquo_hi : (comparisonFlow G t s - comparisonFlow G r s) / (t - r) ≤
        G (comparisonFlow G t s) := by
      rw [div_le_iff₀ hsub_pos]; exact hb.2
    rw [abs_lt]
    refine ⟨by linarith, by linarith [(abs_lt.mp hGt).2]⟩

/-- Subsolution comparison principle: if $y : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, R]$,
nonnegative on $[0, R]$, satisfies $y(0) \le s$, and satisfies $y'(t) \le G(y(t))$ on $(0, R)$,
then $y(r) \le \Gamma_G(r, s)$ for all $r \in [0, R]$. -/
theorem le_comparisonFlow_of_subsol {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {R s : ℝ}
    (hs : 0 ≤ s) {y y' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 R))
    (hy_nonneg : ∀ t ∈ Icc 0 R, 0 ≤ y t)
    (hy0 : y 0 ≤ s)
    (hy_deriv : ∀ t ∈ Ioo 0 R, HasDerivAt y (y' t) t)
    (hy_ineq : ∀ t ∈ Ioo 0 R, y' t ≤ G (y t)) :
    ∀ r ∈ Icc 0 R, y r ≤ comparisonFlow G r s := by
  intro r hr
  refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨ε, (hε : 0 < ε), rfl⟩
  let γ : ℝ → ℝ := fun t ↦ regFlow G ε t s
  have hγ_cont : ContinuousOn γ (Icc 0 R) :=
    (regFlow_continuousOn hG hε hs).mono Icc_subset_Ici_self
  let S := {t ∈ Icc 0 r | ∀ u ∈ Icc 0 t, y u ≤ γ u}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hr.1⟩, fun u hu ↦ by
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    rw [hu0]; dsimp only [γ]; rw [regFlow_zero hG hε hs]; exact hy0⟩
  have hS_closed : IsClosed S := by
    rw [isClosed_iff_nhds]
    intro t ht
    have ht_mem : t ∈ Icc (0 : ℝ) r := (isClosed_iff_nhds.mp isClosed_Icc) t fun U hU ↦
      let ⟨w, hwU, hwS⟩ := ht U hU; ⟨w, hwU, hwS.1⟩
    refine ⟨ht_mem, fun u hu ↦ ?_⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · by_contra hgt; push Not at hgt
      have hopen : {w : ℝ | γ w < y w} ∈ 𝓝[Icc 0 R] u :=
        (hγ_cont u ⟨ht_mem.1, ht_mem.2.trans hr.2⟩).tendsto.prodMk_nhds
          (hy_cont u ⟨ht_mem.1, ht_mem.2.trans hr.2⟩).tendsto
          (isOpen_lt continuous_fst continuous_snd |>.mem_nhds hgt)
      obtain ⟨U, hU_open, huU, hsub⟩ := mem_nhdsWithin.mp hopen
      obtain ⟨w, hwU, hwS⟩ := ht U (hU_open.mem_nhds huU)
      have hlt_w : γ w < y w := hsub ⟨hwU, ⟨hwS.1.1, hwS.1.2.trans hr.2⟩⟩
      linarith [hwS.2 w ⟨hwS.1.1, le_rfl⟩]
    · obtain ⟨w, hw_gt, hwS⟩ := ht (Ioi u) (Ioi_mem_nhds hlt)
      exact hwS.2 u ⟨hu.1, (Set.mem_Ioi.mp hw_gt).le⟩
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ ⟨r, fun _ ht ↦ ht.1.2⟩
  suffices h_eq : t₀ = r from ht₀_mem.2 r ⟨hr.1, h_eq ▸ le_rfl⟩
  by_contra hne
  have ht₀_lt_r : t₀ < r := lt_of_le_of_ne ht₀_mem.1.2 hne
  have hyt₀_le : y t₀ ≤ γ t₀ := ht₀_mem.2 t₀ ⟨ht₀_mem.1.1, le_rfl⟩
  have hcont_gap : ContinuousWithinAt (fun t ↦ (G (γ t) + ε) - profileExt G (y t))
      (Icc 0 R) t₀ := by
    have hc1 : ContinuousWithinAt (fun t ↦ G (γ t) + ε) (Icc 0 R) t₀ := by
      have : ContinuousOn (fun t ↦ profileExt G (γ t) + ε) (Icc 0 R) :=
        ((continuous_profileExt hG).comp_continuousOn hγ_cont).add continuousOn_const
      refine (this t₀ ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans hr.2⟩).congr (fun t ht ↦ ?_) ?_
      · rw [profileExt_eq_of_nonneg G (hs.trans (regFlow_spec hG hε hs ht.1).1)]
      · rw [profileExt_eq_of_nonneg G (hs.trans (regFlow_spec hG hε hs ht₀_mem.1.1).1)]
    have hc2 : ContinuousWithinAt (fun t ↦ profileExt G (y t)) (Icc 0 R) t₀ :=
      ((continuous_profileExt hG).comp_continuousOn hy_cont) t₀
        ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans hr.2⟩
    exact hc1.sub hc2
  have hgap_pos : 0 < (G (γ t₀) + ε) - profileExt G (y t₀) := by
    have hyt₀_0 : 0 ≤ y t₀ := hy_nonneg t₀ ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans hr.2⟩
    have hγt₀_0 : 0 ≤ γ t₀ := hs.trans (regFlow_spec hG hε hs ht₀_mem.1.1).1
    rw [profileExt_eq_of_nonneg G hyt₀_0]
    have hm := hG.monotoneOn hyt₀_0 hγt₀_0 hyt₀_le
    linarith
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hcont_gap
    (((G (γ t₀) + ε) - profileExt G (y t₀)) / 2) (half_pos hgap_pos)
  set t₁ := min r (t₀ + δ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt_r (by linarith)
  have ht₁_le_R : t₁ ≤ R := (min_le_left _ _).trans hr.2
  have hmono_diff : MonotoneOn (fun t ↦ γ t - y t) (Icc t₀ t₁) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
      (hγ_cont.sub hy_cont |>.mono (Icc_subset_Icc ht₀_mem.1.1 ht₁_le_R))
    · intro t ht
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := ht₀_mem.1.1.trans_lt ht.1
      have htR : t ∈ Ioo 0 R := ⟨ht_pos, ht.2.trans_le ht₁_le_R⟩
      exact ((regFlow_hasDerivAt hG hε hs ht_pos).sub (hy_deriv t htR)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := ht₀_mem.1.1.trans_lt ht.1
      have htR : t ∈ Ioo 0 R := ⟨ht_pos, ht.2.trans_le ht₁_le_R⟩
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        have : t < t₀ + δ / 2 := ht.2.trans_le (min_le_right _ _)
        linarith
      have hnb := hnear ⟨ht_pos.le, htR.2.le⟩ hdist
      rw [Real.dist_eq, profileExt_eq_of_nonneg G (hy_nonneg t ⟨ht_pos.le, htR.2.le⟩)] at hnb
      have hgap_t : 0 < (G (γ t) + ε) - G (y t) := by linarith [(abs_lt.mp hnb).1]
      linarith [hy_ineq t htR]
  have ht₁_in_S : t₁ ∈ S := by
    refine ⟨⟨ht₀_mem.1.1.trans ht₀_lt_t₁.le, min_le_left _ _⟩, fun u hu ↦ ?_⟩
    rcases le_or_gt u t₀ with hut₀ | hut₀
    · exact ht₀_mem.2 u ⟨hu.1, hut₀⟩
    · have hdiff := hmono_diff ⟨le_rfl, ht₀_lt_t₁.le⟩ ⟨hut₀.le, hu.2⟩ hut₀.le
      linarith
  have : t₁ ≤ t₀ := le_csSup ⟨r, fun _ ht ↦ ht.1.2⟩ ht₁_in_S
  linarith

/-- Semigroup identity for the maximal scalar comparison flow:
$\Gamma_G(r + t, s) = \Gamma_G(r, \Gamma_G(t, s))$ for all $r, t, s \ge 0$. -/
theorem comparisonFlow_add {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {r t s : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    comparisonFlow G (r + t) s = comparisonFlow G r (comparisonFlow G t s) := by
  have hts0 : 0 ≤ comparisonFlow G t s := comparisonFlow_nonneg hG ht hs
  apply le_antisymm
  · refine le_comparisonFlow_of_subsol hG hts0
      (y := fun u ↦ comparisonFlow G (u + t) s)
      (y' := fun u ↦ G (comparisonFlow G (u + t) s))
      ((continuousOn_comparisonFlow hG hs).comp (continuous_id.add continuous_const).continuousOn
        fun u hu ↦ add_nonneg hu.1 ht)
      (fun u hu ↦ comparisonFlow_nonneg hG (add_nonneg hu.1 ht) hs)
      (by simp)
      (fun u hu ↦ by
        have hut : 0 < u + t := add_pos_of_pos_of_nonneg hu.1 ht
        have hd := (hasDerivAt_comparisonFlow hG hs hut).comp u ((hasDerivAt_id u).add_const t)
        simpa [Function.comp_def, mul_one] using hd)
      (fun _ _ ↦ le_rfl)
      r ⟨hr, le_rfl⟩
  · let y : ℝ → ℝ := fun u ↦
      if u ≤ t then comparisonFlow G u s else comparisonFlow G (u - t) (comparisonFlow G t s)
    have hy_cont : ContinuousOn y (Icc 0 (r + t)) := by
      have h1 : ContinuousOn y (Icc 0 t) :=
        (continuousOn_comparisonFlow hG hs).mono Icc_subset_Ici_self |>.congr
          fun u hu ↦ by simp [y, (Set.mem_Icc.mp hu).2]
      have h2 : ContinuousOn y (Icc t (r + t)) :=
        ((continuousOn_comparisonFlow hG hts0).comp (s := Icc t (r + t)) (t := Ici 0)
          (continuous_sub_right t).continuousOn
          fun u hu ↦ sub_nonneg.mpr (Set.mem_Icc.mp hu).1).congr fun u hu ↦ by
            rcases eq_or_lt_of_le (Set.mem_Icc.mp hu).1 with rfl | hlt
            · simp [y, comparisonFlow_zero hG hts0]
            · simp [y, not_le.mpr hlt]
      have hunion : Icc (0 : ℝ) (r + t) ⊆ Icc 0 t ∪ Icc t (r + t) := fun u hu ↦ by
        rcases le_or_gt u t with hut | hut
        · exact Or.inl ⟨hu.1, hut⟩
        · exact Or.inr ⟨hut.le, hu.2⟩
      exact (h1.union_of_isClosed (s := Icc 0 t) (t := Icc t (r + t)) h2
        isClosed_Icc isClosed_Icc).mono hunion
    have hy_res : y (r + t) = comparisonFlow G r (comparisonFlow G t s) := by
      dsimp only [y]
      by_cases hr0 : r = 0
      · subst hr0; simp [comparisonFlow_zero hG hts0]
      · have hnot : ¬ r + t ≤ t := by linarith [lt_of_le_of_ne hr (Ne.symm hr0)]
        simp [hnot]
    rw [← hy_res]
    refine le_comparisonFlow_of_subsol hG hs
      (y' := fun u ↦ G (y u)) hy_cont
      (fun u hu ↦ by
        dsimp only [y]; split_ifs with hut
        · exact comparisonFlow_nonneg hG hu.1 hs
        · exact comparisonFlow_nonneg hG (sub_nonneg.mpr (not_le.mp hut).le) hts0)
      (by dsimp only [y]; simp [ht, comparisonFlow_zero hG hs])
      (fun u hu ↦ ?_) (fun _ _ ↦ le_rfl) (r + t) ⟨by linarith, le_rfl⟩
    rcases lt_trichotomy u t with hlt | heq_t | hgt
    · have hev : y =ᶠ[𝓝 u] fun v ↦ comparisonFlow G v s :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun v hv ↦ by simp [y, hv.le]
      rw [show G (y u) = G (comparisonFlow G u s) by simp [y, hlt.le]]
      exact (hasDerivAt_comparisonFlow hG hs hu.1).congr_of_eventuallyEq hev
    · subst heq_t
      have hright : HasDerivWithinAt y (G (comparisonFlow G u s)) (Ici u) u := by
        rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
        intro δ hδ
        have hcont_G : ContinuousWithinAt
            (fun v ↦ G (comparisonFlow G (v - u) (comparisonFlow G u s))) (Ici u) u := by
          have hc : ContinuousOn
              (fun v ↦ profileExt G (comparisonFlow G (v - u) (comparisonFlow G u s))) (Ici u) :=
            (continuous_profileExt hG).comp_continuousOn
              ((continuousOn_comparisonFlow hG hts0).comp (continuous_sub_right u).continuousOn
                fun v hv ↦ sub_nonneg.mpr hv)
          refine (hc u le_rfl).congr (fun v hv ↦ ?_) ?_
          · exact (profileExt_eq_of_nonneg G
              (comparisonFlow_nonneg hG (sub_nonneg.mpr hv) hts0)).symm
          · rw [sub_self, comparisonFlow_zero hG hts0, profileExt_eq_of_nonneg G hts0]
        obtain ⟨η, hη, hnear⟩ := Metric.continuousWithinAt_iff.mp hcont_G (δ / 2) (half_pos hδ)
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds u hη] with v hv_ball hv_mem
        have hv_gt : u < v := lt_of_le_of_ne hv_mem.1 (Ne.symm hv_mem.2)
        have hnot_v : ¬ v ≤ u := not_le.mpr hv_gt
        have hyt : y u = comparisonFlow G u s := by simp [y]
        have hyv : y v = comparisonFlow G (v - u) (comparisonFlow G u s) := by simp [y, hnot_v]
        have hb := comparisonFlow_increment_bounds hG hts0 le_rfl (sub_nonneg.mpr hv_gt.le)
        rw [comparisonFlow_zero hG hts0, sub_zero] at hb
        have hsub_pos : 0 < v - u := sub_pos.mpr hv_gt
        have hlo : G (comparisonFlow G u s) ≤ (y v - y u) / (v - u) := by
          rw [hyv, hyt, le_div_iff₀ hsub_pos]; exact hb.1
        have hhi : (y v - y u) / (v - u) ≤ G (comparisonFlow G (v - u) (comparisonFlow G u s)) := by
          rw [hyv, hyt, div_le_iff₀ hsub_pos]; exact hb.2
        have hnb := hnear hv_gt.le hv_ball
        rw [sub_self, comparisonFlow_zero hG hts0, Real.dist_eq] at hnb
        rw [slope_def_field, Real.dist_eq, abs_lt]
        refine ⟨by linarith, by linarith [(abs_lt.mp hnb).2]⟩
      have hleft : HasDerivWithinAt y (G (comparisonFlow G u s)) (Iic u) u := by
        refine ((hasDerivAt_comparisonFlow hG hs hu.1).hasDerivWithinAt).congr (fun v hv ↦ ?_) ?_
        · have hv' : v ≤ u := hv; simp [y, hv']
        · simp [y]
      rw [show G (y u) = G (comparisonFlow G u s) by simp [y]]
      exact hasDerivWithinAt_univ.mp ((Set.Iic_union_Ici (a := u)) ▸ (hleft.union hright))
    · have hev : y =ᶠ[𝓝 u] fun v ↦ comparisonFlow G (v - t) (comparisonFlow G t s) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun v hv ↦ by simp [y, not_le.mpr hv]
      rw [show G (y u) = G (comparisonFlow G (u - t) (comparisonFlow G t s)) by
        simp [y, not_le.mpr hgt]]
      have hd : HasDerivAt (fun v ↦ comparisonFlow G (v - t) (comparisonFlow G t s))
          (G (comparisonFlow G (u - t) (comparisonFlow G t s))) u := by
        have hd0 := (hasDerivAt_comparisonFlow hG hts0 (sub_pos.mpr hgt)).comp u
          ((hasDerivAt_id u).sub_const t)
        simpa [Function.comp_def, mul_one] using hd0
      exact hd.congr_of_eventuallyEq hev

/-! ### Gradient comparison along line segments -/

/-- **Gradient comparison**: if $U$ is $G$-smooth on a real
Hilbert space $E$ with curvature-force profile $G$, then for every $x, h \in E$,
$$\|\nabla U(x + h)\| \le \Gamma_G(\|h\|, \|\nabla U(x)\|).$$ -/
theorem norm_gradient_add_le_comparisonFlow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {G : ℝ → ℝ} (hG : IsCurvatureProfile G)
    {U : E → ℝ} (hU : IsCurvatureForceSmooth G U) (x h : E) :
    ‖gradient U (x + h)‖ ≤ comparisonFlow G ‖h‖ ‖gradient U x‖ := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [comparisonFlow_zero hG (norm_nonneg _)]
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hgrad_diff : Differentiable ℝ (gradient U) :=
    (contDiff_one_gradient hU.1).differentiable one_ne_zero
  let g : ℝ → E := fun t ↦ gradient U (x + t • h)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((fderiv ℝ (gradient U) (x + t • h)) h) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    exact (hgrad_diff (x + t • h)).hasFDerivAt.comp_hasDerivAt t hline
  have hg_cont : Continuous g := Differentiable.continuous fun t ↦ (hg_deriv t).differentiableAt
  let q : ℝ → ℝ := fun t ↦ ‖g t‖
  have hq_cont : Continuous q := hg_cont.norm
  refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨ε, (hε : 0 < ε), rfl⟩
  let γ : ℝ → ℝ := fun t ↦ regFlow G ε (t * ‖h‖) ‖gradient U x‖
  have hγ_cont : ContinuousOn γ (Icc 0 1) :=
    (regFlow_continuousOn hG hε (norm_nonneg _)).comp
      (continuous_id.mul continuous_const).continuousOn
      fun t ht ↦ mul_nonneg ht.1 hh_pos.le
  let S := {t ∈ Icc (0 : ℝ) 1 | ∀ u ∈ Icc (0 : ℝ) t, q u ≤ γ u}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun u hu ↦ by
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    rw [hu0]; dsimp only [q, g, γ]; simp [regFlow_zero hG hε (norm_nonneg _)]⟩
  have hS_closed : IsClosed S := by
    rw [isClosed_iff_nhds]
    intro t ht
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := (isClosed_iff_nhds.mp isClosed_Icc) t fun U hU ↦
      let ⟨w, hwU, hwS⟩ := ht U hU; ⟨w, hwU, hwS.1⟩
    refine ⟨ht_mem, fun u hu ↦ ?_⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · by_contra hgt; push Not at hgt
      have hopen : {w : ℝ | γ w < q w} ∈ 𝓝[Icc 0 1] u :=
        (hγ_cont u ht_mem).tendsto.prodMk_nhds hq_cont.continuousWithinAt.tendsto
          (isOpen_lt continuous_fst continuous_snd |>.mem_nhds hgt)
      obtain ⟨U, hU_open, huU, hsub⟩ := mem_nhdsWithin.mp hopen
      obtain ⟨w, hwU, hwS⟩ := ht U (hU_open.mem_nhds huU)
      have hlt_w : γ w < q w := hsub ⟨hwU, hwS.1⟩
      linarith [hwS.2 w ⟨hwS.1.1, le_rfl⟩]
    · obtain ⟨w, hw_gt, hwS⟩ := ht (Ioi u) (Ioi_mem_nhds hlt)
      exact hwS.2 u ⟨hu.1, (Set.mem_Ioi.mp hw_gt).le⟩
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ ⟨1, fun _ ht ↦ ht.1.2⟩
  suffices h_eq : t₀ = 1 by
    have h1 := ht₀_mem.2 1 ⟨zero_le_one, h_eq ▸ le_rfl⟩
    dsimp only [q, g, γ] at h1
    simpa using h1
  by_contra hne
  have ht₀_lt_1 : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 hne
  have hqt₀_le : q t₀ ≤ γ t₀ := ht₀_mem.2 t₀ ⟨ht₀_mem.1.1, le_rfl⟩
  have hcont_q : ContinuousWithinAt (fun t ↦ ‖h‖ * profileExt G (q t)) (Icc 0 1) t₀ :=
    (continuous_const.mul ((continuous_profileExt hG).comp hq_cont)).continuousWithinAt
  have hgap_pos : 0 < ‖h‖ * (G (γ t₀) + ε) - ‖h‖ * profileExt G (q t₀) := by
    have hγt₀_0 : 0 ≤ γ t₀ :=
      (norm_nonneg _).trans
        (regFlow_spec hG hε (norm_nonneg _) (mul_nonneg ht₀_mem.1.1 hh_pos.le)).1
    rw [profileExt_eq_of_nonneg G (norm_nonneg _)]
    have hmonoG := hG.monotoneOn (norm_nonneg _) hγt₀_0 hqt₀_le
    nlinarith [mul_pos hh_pos hε]
  set gap := ‖h‖ * (G (γ t₀) + ε) - ‖h‖ * profileExt G (q t₀)
  obtain ⟨δ₂, hδ₂, hnear₂⟩ := Metric.continuousWithinAt_iff.mp hcont_q (gap / 3) (by positivity)
  set t₁ := min 1 (t₀ + δ₂ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt_1 (by linarith)
  have ht₁_in_S : t₁ ∈ S := by
    refine ⟨⟨ht₀_mem.1.1.trans ht₀_lt_t₁.le, min_le_left _ _⟩, fun u hu ↦ ?_⟩
    rcases le_or_gt u t₀ with hut₀ | hut₀
    · exact ht₀_mem.2 u ⟨hu.1, hut₀⟩
    · have hsub_q : q u - q t₀ ≤ ‖g u - g t₀‖ := norm_sub_norm_le (g u) (g t₀)
      have hmvt : ‖g u - g t₀‖ ≤ (‖h‖ * (G (γ t₀) + ε)) * (u - t₀) := by
        have hraw := (convex_Icc t₀ u).norm_image_sub_le_of_norm_hasDerivWithin_le
          (C := ‖h‖ * (G (γ t₀) + ε))
          (fun v _ ↦ (hg_deriv v).hasDerivWithinAt) (fun v hv ↦ ?_)
          ⟨le_rfl, hut₀.le⟩ ⟨hut₀.le, le_rfl⟩
        · rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hut₀.le)] at hraw
        · have hv_mem : v ∈ Icc (0 : ℝ) 1 :=
            ⟨ht₀_mem.1.1.trans hv.1, hv.2.trans (hu.2.trans (min_le_left _ _))⟩
          have hdist : dist v t₀ < δ₂ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
            have : v ≤ t₀ + δ₂ / 2 := hv.2.trans (hu.2.trans (min_le_right _ _))
            linarith
          have hnb := hnear₂ hv_mem hdist
          rw [Real.dist_eq, profileExt_eq_of_nonneg G (norm_nonneg _)] at hnb
          have hGv_lt : ‖h‖ * G (q v) ≤ ‖h‖ * (G (γ t₀) + ε) := by
            linarith [(abs_lt.mp hnb).2]
          calc ‖(fderiv ℝ (gradient U) (x + v • h)) h‖
              ≤ ‖fderiv ℝ (gradient U) (x + v • h)‖ * ‖h‖ :=
                ContinuousLinearMap.le_opNorm _ h
            _ ≤ G (q v) * ‖h‖ := mul_le_mul_of_nonneg_right (hU.2 (x + v • h)) hh_pos.le
            _ = ‖h‖ * G (q v) := mul_comm _ _
            _ ≤ ‖h‖ * (G (γ t₀) + ε) := hGv_lt
      have hb_γ := regFlow_increment_bounds hG hε (norm_nonneg (gradient U x))
        (mul_nonneg ht₀_mem.1.1 hh_pos.le) (mul_le_mul_of_nonneg_right hut₀.le hh_pos.le)
      have hγ_step : (‖h‖ * (G (γ t₀) + ε)) * (u - t₀) ≤ γ u - γ t₀ := by
        dsimp only [γ] at hb_γ ⊢
        have heq : (G (regFlow G ε (t₀ * ‖h‖) ‖gradient U x‖) + ε) * (u * ‖h‖ - t₀ * ‖h‖) =
            (‖h‖ * (G (regFlow G ε (t₀ * ‖h‖) ‖gradient U x‖) + ε)) * (u - t₀) := by ring
        linarith [hb_γ.1]
      linarith
  have : t₁ ≤ t₀ := le_csSup ⟨1, fun _ ht ↦ ht.1.2⟩ ht₁_in_S
  linarith

end ComparisonFlow

end Papers.arxiv_2608_20279

end
