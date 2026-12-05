module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "Singularities of the
   Wigner Caustic and the Centre Symmetry Set of Frontal Curves in the Euclidean Plane",
   arXiv:2609.14653, https://arxiv.org/abs/2609.14653. Original paper copyright (c) 2026
   Michał Zwierzyński, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.BorelLemma
public import PaperLib.Geometry.WaveFront.CuspNormalForm
public import Papers.arxiv_2609_14653.Defs
public import Papers.arxiv_2609_14653.LegendreCuspCriteria

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Constructions

/-!
# Non-Front Parallel Pairs, 5/2-Cusp Resonances, and 5/3-Cusp Transfer

Formalization of Section 6 ("Parallel pairs containing a non-front singularity") of
`arXiv:2609.14653` for parallel pairs whose first branch has a non-front singularity while the
second branch is angularly regular:
1. Master Wigner caustic, chord derivative, chord-family envelope, CSS velocity, and projective CSS
   formulas (`\label{prop:degenerate-master}`, eqs. (26)–(30)).
2. Dichotomy and opposite Wigner / CSS resonances for a `5/2`-cusp source, smooth regular CSS
   extension away from CSS resonance, projective degeneration to `[Δ_γ(0) : 0]` at CSS resonance,
   and bias–resonance relation.
3. Transfer of a `5/3`-cusp to a `5/2`-cusp or `5/3`-cusp on the Wigner caustic and regular CSS
   branch passing through `γ_+(0)` (`\label{thm:five-three-transfer}`, eq. (33)).
4. Concrete smooth planar parallel-pair witnesses realizing every regime, proved under standard
   Lean axioms.

## Main declarations
- `HasNonFrontPairAt.wigner_hasLegendreDataAt`, `HasNonFrontPairAt.wigner_isCoorientedFrontalAt`,
  `HasNonFrontPairAt.eventually_deriv_nonFrontChord`, `nonFront_chordFamily_eq_nonFrontCSS`,
  `HasNonFrontPairAt.nonFront_chordFamily_critical_iff`,
  `HasNonFrontPairAt.deriv_nonFrontCSS_of_denom_ne_zero`,
  `HasNonFrontPairAt.deriv_nonFrontCSS`, `HasNonFrontPairAt.deriv_extended_nonFrontCSS`,
  `nonFrontProjCSSVec_ne_zero_of_denom_ne_zero`, `nonFrontProjCSS_eq_affineToRP2`:
  Proposition 6.1.
- `HasNonFrontPairAt.five_two_wigner_nonresonant`, `HasNonFrontPairAt.five_two_wigner_resonant`,
  `HasNonFrontPairAt.five_two_css_extension`, `HasNonFrontPairAt.five_two_css_projective_limit`,
  `wignerResonantRadius`, `cssResonantRadius`, `cssResonantRadius_eq_neg_wignerResonantRadius`,
  `sub_mul_iteratedDeriv_two_eq_zero_iff`, `add_mul_iteratedDeriv_two_eq_zero_iff`:
  Theorem 6.2 and eq. (32).
- `abs_resonantRadius_eq_three_div_abs_bias`, `HasNonFrontPairAt.five_two_zero_bias`:
  Remark 6.3.
- `HasNonFrontPairAt.five_three_transfer_regular`,
  `HasNonFrontPairAt.five_three_transfer_singular`: Theorem 6.4.
- `exists_nonFront_five_two_witnesses`, `exists_nonFront_five_three_witnesses`:
  concrete non-vacuity witnesses.

## Source correspondence
- `Z_WC_CSS_for_frontals.tex` (`arXiv:2609.14653`, Section 6):
  `\label{prop:degenerate-master}`, and `\label{thm:five-three-transfer}`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_14653

open Filter Topology
open scoped ContDiff LinearAlgebra.Projectivization

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Smoothness and Jet Helpers for Non-Front Pairs -/

private lemma contDiffAt_of_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ∀ᶠ t in 𝓝 x, ContDiffAt ℝ k f t :=
  (hf.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).eventually (by simp)

private lemma eventually_differentiableAt_of_contDiffAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
  (contDiffAt_of_infty hf 1).mono fun _ ht ↦ ht.differentiableAt (by simp)

private lemma contDiffAt_deriv_of_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x :=
  hf.derivWithin (by simp)

private lemma contDiffAt_nonFrontEta {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm) :
    ContDiffAt ℝ ∞ (nonFrontEta θ ρm) 0 := by
  rw [hasNonFrontPairAt_iff, hasLegendreDataAt_iff] at hpair
  rcases hpair with ⟨⟨_, _, hθ, _⟩, _, hρm, _⟩
  rw [nonFrontEta_def]
  exact (hρm.comp 0 hθ).mul (contDiffAt_deriv_of_infty hθ)

private lemma contDiffAt_nonFrontChord {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm) :
    ContDiffAt ℝ ∞ (nonFrontChord γp γm θ) 0 := by
  rw [hasNonFrontPairAt_iff, hasLegendreDataAt_iff] at hpair
  rcases hpair with ⟨⟨hγp, _, hθ, _⟩, hγm, _, _⟩
  rw [nonFrontChord_def]
  exact hγp.sub (hγm.comp 0 hθ)

private lemma eventually_deriv_gamma_minus_comp {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm) :
    ∀ᶠ t in 𝓝 0, deriv (fun s ↦ γm (θ s)) t = (-nonFrontEta θ ρm t) • unitTangent (θ t) := by
  rw [hasNonFrontPairAt_iff, hasLegendreDataAt_iff] at hpair
  rcases hpair with ⟨⟨_, _, hθ, _⟩, hγm, _, hdγm⟩
  have hγm_ev : ∀ᶠ t in 𝓝 0, deriv γm (θ t) = -ρm (θ t) • unitTangent (θ t) :=
    hθ.continuousAt.tendsto.eventually hdγm
  have hγm_diff : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ γm (θ t) :=
    hθ.continuousAt.tendsto.eventually (eventually_differentiableAt_of_contDiffAt hγm)
  filter_upwards [hγm_ev, hγm_diff, eventually_differentiableAt_of_contDiffAt hθ] with
    t hmt hdm hdθ
  have hc : HasDerivAt (fun s ↦ γm (θ s)) (deriv θ t • deriv γm (θ t)) t :=
    hdm.hasDerivAt.scomp t hdθ.hasDerivAt
  rw [hc.deriv, hmt, smul_smul, nonFrontEta_apply, mul_neg, mul_comm]

private lemma contDiffAt_det2_nonFront {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm) :
    ContDiffAt ℝ ∞ (fun t ↦ det2 (nonFrontChord γp γm θ t) (unitTangent (θ t))) 0 := by
  have hΔ := contDiffAt_nonFrontChord hpair
  rw [hasNonFrontPairAt_iff, hasLegendreDataAt_iff] at hpair
  have hθ := hpair.1.2.2.1
  have he : ContDiffAt ℝ ∞ (fun t ↦ unitTangent (θ t)) 0 :=
    contDiff_unitTangent.contDiffAt.comp 0 hθ
  have hcoord : ∀ {f : ℝ → ℝ²}, ContDiffAt ℝ ∞ f 0 → ∀ i : Fin 2,
      ContDiffAt ℝ ∞ (fun t ↦ f t i) 0 :=
    fun {f} hf i ↦ (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hf
  have h : (fun t ↦ det2 (nonFrontChord γp γm θ t) (unitTangent (θ t))) =
      fun t ↦ nonFrontChord γp γm θ t 0 * unitTangent (θ t) 1 -
        nonFrontChord γp γm θ t 1 * unitTangent (θ t) 0 := by
    funext t; exact det2_apply _ _
  rw [h]
  exact ((hcoord hΔ 0).mul (hcoord he 1)).sub ((hcoord hΔ 1).mul (hcoord he 0))

private lemma nonFrontEta_jets_of_deriv_eq_zero {θ ρm : ℝ → ℝ}
    (hθ : ContDiffAt ℝ ∞ θ 0) (hρm : ContDiffAt ℝ ∞ ρm (θ 0)) (hdθ0 : deriv θ 0 = 0) :
    nonFrontEta θ ρm 0 = 0 ∧
      deriv (nonFrontEta θ ρm) 0 = ρm (θ 0) * iteratedDeriv 2 θ 0 ∧
      iteratedDeriv 2 (nonFrontEta θ ρm) 0 = ρm (θ 0) * iteratedDeriv 3 θ 0 := by
  let r : ℝ → ℝ := fun t ↦ ρm (θ t)
  have hr : ContDiffAt ℝ ∞ r 0 := hρm.comp 0 hθ
  have hdr : ContDiffAt ℝ ∞ (deriv r) 0 := contDiffAt_deriv_of_infty hr
  have hdθ : ContDiffAt ℝ ∞ (deriv θ) 0 := contDiffAt_deriv_of_infty hθ
  have hd2θ_eq : iteratedDeriv 2 θ = deriv (deriv θ) := by
    funext s; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd2θ : ContDiffAt ℝ ∞ (iteratedDeriv 2 θ) 0 := by
    rw [hd2θ_eq]; exact contDiffAt_deriv_of_infty hdθ
  have hdr0 : deriv r 0 = 0 := by
    have hcomp : HasDerivAt r (deriv ρm (θ 0) * deriv θ 0) 0 :=
      (hρm.differentiableAt (by simp)).hasDerivAt.comp 0
        (hθ.differentiableAt (by simp)).hasDerivAt
    rw [hcomp.deriv, hdθ0, mul_zero]
  have hη_deriv_ev : deriv (nonFrontEta θ ρm) =ᶠ[𝓝 0]
      fun t ↦ deriv r t * deriv θ t + r t * iteratedDeriv 2 θ t := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt hr,
      eventually_differentiableAt_of_contDiffAt hdθ] with t hrt hdθt
    have h1 : HasDerivAt r (deriv r t) t := hrt.hasDerivAt
    have h2 : HasDerivAt (deriv θ) (iteratedDeriv 2 θ t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hdθt.hasDerivAt
    rw [nonFrontEta_def]
    exact (h1.fun_mul h2).deriv
  have hη0 : nonFrontEta θ ρm 0 = 0 := by simp [nonFrontEta_apply, hdθ0]
  have hη1 : deriv (nonFrontEta θ ρm) 0 = ρm (θ 0) * iteratedDeriv 2 θ 0 := by
    rw [hη_deriv_ev.self_of_nhds]
    dsimp only
    rw [hdr0, hdθ0, zero_mul, zero_add]
  have hη2 : iteratedDeriv 2 (nonFrontEta θ ρm) 0 = ρm (θ 0) * iteratedDeriv 3 θ 0 := by
    have hdr_da : HasDerivAt (deriv r) (deriv (deriv r) 0) 0 :=
      (hdr.differentiableAt (by simp)).hasDerivAt
    have hdθ_da : HasDerivAt (deriv θ) (iteratedDeriv 2 θ 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hdθ.differentiableAt (by simp)).hasDerivAt
    have hr_da : HasDerivAt r (deriv r 0) 0 := (hr.differentiableAt (by simp)).hasDerivAt
    have hd2θ_da : HasDerivAt (iteratedDeriv 2 θ) (iteratedDeriv 3 θ 0) 0 := by
      rw [iteratedDeriv_succ (n := 2)]
      exact (hd2θ.differentiableAt (by simp)).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one, hη_deriv_ev.deriv_eq,
      ((hdr_da.fun_mul hdθ_da).fun_add (hr_da.fun_mul hd2θ_da)).deriv,
      hdθ0, hdr0]
    simp [r]
  exact ⟨hη0, hη1, hη2⟩

private lemma nonFrontWignerSpeed_jets_of_vanish {ℓ θ ρm : ℝ → ℝ}
    (hℓ : ContDiffAt ℝ ∞ ℓ 0) (hθ : ContDiffAt ℝ ∞ θ 0) (hρm : ContDiffAt ℝ ∞ ρm (θ 0))
    (hℓ0 : ℓ 0 = 0) (hdθ0 : deriv θ 0 = 0) :
    nonFrontWignerSpeed ℓ θ ρm 0 = 0 ∧
      deriv (nonFrontWignerSpeed ℓ θ ρm) 0 =
        ((1 : ℝ) / 2) * (deriv ℓ 0 - ρm (θ 0) * iteratedDeriv 2 θ 0) ∧
      iteratedDeriv 2 (nonFrontWignerSpeed ℓ θ ρm) 0 =
        ((1 : ℝ) / 2) * (iteratedDeriv 2 ℓ 0 - ρm (θ 0) * iteratedDeriv 3 θ 0) := by
  obtain ⟨hη0, hη1, hη2⟩ := nonFrontEta_jets_of_deriv_eq_zero hθ hρm hdθ0
  have hη : ContDiffAt ℝ ∞ (nonFrontEta θ ρm) 0 := by
    rw [nonFrontEta_def]
    exact (hρm.comp 0 hθ).mul (contDiffAt_deriv_of_infty hθ)
  have hℓW0 : nonFrontWignerSpeed ℓ θ ρm 0 = 0 := by
    rw [nonFrontWignerSpeed_apply, hℓ0, hdθ0]; ring
  have hℓW1 : deriv (nonFrontWignerSpeed ℓ θ ρm) 0 =
      ((1 : ℝ) / 2) * (deriv ℓ 0 - ρm (θ 0) * iteratedDeriv 2 θ 0) := by
    have hd : HasDerivAt (fun t ↦ ((1 : ℝ) / 2) * (ℓ t - nonFrontEta θ ρm t))
        (((1 : ℝ) / 2) * (deriv ℓ 0 - deriv (nonFrontEta θ ρm) 0)) 0 :=
      ((hℓ.differentiableAt (by simp)).hasDerivAt.fun_sub
        (hη.differentiableAt (by simp)).hasDerivAt).const_mul ((1 : ℝ) / 2)
    have hfun : nonFrontWignerSpeed ℓ θ ρm = fun t ↦ ((1 : ℝ) / 2) * (ℓ t - nonFrontEta θ ρm t) :=
      funext fun t ↦ by simp [nonFrontWignerSpeed_apply, nonFrontEta_apply]
    rw [hfun, hd.deriv, hη1]
  have hℓW2 : iteratedDeriv 2 (nonFrontWignerSpeed ℓ θ ρm) 0 =
      ((1 : ℝ) / 2) * (iteratedDeriv 2 ℓ 0 - ρm (θ 0) * iteratedDeriv 3 θ 0) := by
    have hfun : nonFrontWignerSpeed ℓ θ ρm = ((1 : ℝ) / 2) • (ℓ - nonFrontEta θ ρm) := by
      funext t; simp [nonFrontWignerSpeed_apply, nonFrontEta_apply]
    rw [hfun, iteratedDeriv_const_smul_field,
      iteratedDeriv_sub (hℓ.of_le (by simp)) (hη.of_le (by simp)), hη2, smul_eq_mul]
  exact ⟨hℓW0, hℓW1, hℓW2⟩

/-! ### Proposition 6.1: Master Equations for Non-Front Parallel Pairs -/

/-- **Proposition 6.1** (Wigner caustic Legendre data,
eq. (27)): for a non-front parallel pair, the Wigner caustic `E_{1/2}` has Legendre data
`(ℓ_{E_{1/2}}, θ)` at `0`. -/
theorem HasNonFrontPairAt.wigner_hasLegendreDataAt
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm) :
    HasLegendreDataAt (nonFrontWigner γp γm θ) (nonFrontWignerSpeed ℓ θ ρm) θ 0 := by
  have hm := eventually_deriv_gamma_minus_comp hpair
  rw [hasNonFrontPairAt_iff, hasLegendreDataAt_iff] at hpair
  rcases hpair with ⟨⟨hγp, hℓ, hθ, hp⟩, hγm, hρm, _⟩
  rw [hasLegendreDataAt_iff]
  have hγmc : ContDiffAt ℝ ∞ (fun t ↦ γm (θ t)) 0 := hγm.comp 0 hθ
  have hw_cd : ContDiffAt ℝ ∞ (nonFrontWigner γp γm θ) 0 := by
    rw [nonFrontWigner_def]
    exact (hγp.add hγmc).const_smul ((1 : ℝ) / 2)
  have hℓw_cd : ContDiffAt ℝ ∞ (nonFrontWignerSpeed ℓ θ ρm) 0 := by
    rw [nonFrontWignerSpeed_def]
    exact (hℓ.sub ((hρm.comp 0 hθ).mul (contDiffAt_deriv_of_infty hθ))).const_smul ((1 : ℝ) / 2)
  refine ⟨hw_cd, hℓw_cd, hθ, ?_⟩
  filter_upwards [hp, hm, eventually_differentiableAt_of_contDiffAt hγp,
    eventually_differentiableAt_of_contDiffAt hγmc] with t hpt hmt hdp hdm
  have hd : HasDerivAt (nonFrontWigner γp γm θ)
      (((1 : ℝ) / 2) • (deriv γp t + deriv (fun s ↦ γm (θ s)) t)) t := by
    rw [nonFrontWigner_def]
    exact (hdp.hasDerivAt.fun_add hdm.hasDerivAt).const_smul ((1 : ℝ) / 2)
  rw [hd.deriv, hpt, hmt]
  ext i
  simp only [nonFrontWignerSpeed_apply, nonFrontEta_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- The Wigner caustic of a non-front parallel pair is a cooriented frontal with unit normal
`unitNormal ∘ θ` at `0`. -/
theorem HasNonFrontPairAt.wigner_isCoorientedFrontalAt
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm) :
    IsCoorientedFrontalAt (nonFrontWigner γp γm θ) (unitNormal ∘ θ) 0 :=
  hpair.wigner_hasLegendreDataAt.isCoorientedFrontalAt

/-- **Proposition 6.1** (chord velocity): near `0`,
`Δ_γ'(t) = (ℓ(t) + η(t)) e(θ(t))`. -/
theorem HasNonFrontPairAt.eventually_deriv_nonFrontChord
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm) :
    ∀ᶠ t in 𝓝 0,
      deriv (nonFrontChord γp γm θ) t = (ℓ t + nonFrontEta θ ρm t) • unitTangent (θ t) := by
  have hm := eventually_deriv_gamma_minus_comp hpair
  rw [hasNonFrontPairAt_iff, hasLegendreDataAt_iff] at hpair
  rcases hpair with ⟨⟨hγp, _, hθ, hp⟩, hγm, _, _⟩
  have hγmc : ContDiffAt ℝ ∞ (fun t ↦ γm (θ t)) 0 := hγm.comp 0 hθ
  filter_upwards [hp, hm, eventually_differentiableAt_of_contDiffAt hγp,
    eventually_differentiableAt_of_contDiffAt hγmc] with t hpt hmt hdp hdm
  have hd : HasDerivAt (nonFrontChord γp γm θ)
      (deriv γp t - deriv (fun s ↦ γm (θ s)) t) t := by
    rw [nonFrontChord_def]
    exact hdp.hasDerivAt.fun_sub hdm.hasDerivAt
  rw [hd.deriv, hpt, hmt]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Evaluating the chord family `L(t, λ) = γ_-(θ(t)) + λ Δ_γ(t)` at `λ = nonFrontLambda ℓ θ ρm t`
recovers `nonFrontCSS γp γm ℓ θ ρm t`. -/
theorem nonFront_chordFamily_eq_nonFrontCSS (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ) (t : ℝ) :
    chordFamily γp (γm ∘ θ) (t, nonFrontLambda ℓ θ ρm t) = nonFrontCSS γp γm ℓ θ ρm t := by
  rw [chordFamily_apply, nonFrontCSS_apply, chordVec_apply, nonFrontChord_apply]; rfl

/-- **Proposition 6.1** (envelope condition, eq. (28)):
under chord transversality `det(Δ_γ(0), e(θ(0))) ≠ 0`, near `0` wherever `ℓ(t) + η(t) ≠ 0`, a
parameter `λ` is critical for `L(t, λ) = γ_-(θ(t)) + λ Δ_γ(t)` iff
`λ = Λ(t) = η(t) / (ℓ(t) + η(t))`. -/
theorem HasNonFrontPairAt.nonFront_chordFamily_critical_iff
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm)
    (hdet : det2 (nonFrontChord γp γm θ 0) (unitTangent (θ 0)) ≠ 0) :
    ∀ᶠ t in 𝓝 0, ℓ t + nonFrontEta θ ρm t ≠ 0 → ∀ lam : ℝ,
      det2 (deriv (fun s ↦ chordFamily γp (γm ∘ θ) (s, lam)) t)
        (deriv (fun l ↦ chordFamily γp (γm ∘ θ) (t, l)) lam) = 0 ↔
          lam = nonFrontLambda ℓ θ ρm t := by
  have hm := eventually_deriv_gamma_minus_comp hpair
  have hΔ := hpair.eventually_deriv_nonFrontChord
  have hΔ_cd := contDiffAt_nonFrontChord hpair
  have hdet_cd := contDiffAt_det2_nonFront hpair
  rw [hasNonFrontPairAt_iff, hasLegendreDataAt_iff] at hpair
  rcases hpair with ⟨⟨_, _, hθ, _⟩, hγm, _, _⟩
  have hγmc : ContDiffAt ℝ ∞ (fun t ↦ γm (θ t)) 0 := hγm.comp 0 hθ
  filter_upwards [hm, hΔ, eventually_differentiableAt_of_contDiffAt hγmc,
    eventually_differentiableAt_of_contDiffAt hΔ_cd,
    hdet_cd.continuousAt.eventually_ne hdet] with t hmt hΔt hdm hdΔ hdt hne lam
  have hd_fst : deriv (fun s ↦ chordFamily γp (γm ∘ θ) (s, lam)) t =
      (lam * (ℓ t + nonFrontEta θ ρm t) - nonFrontEta θ ρm t) • unitTangent (θ t) := by
    have hd : HasDerivAt (fun s ↦ chordFamily γp (γm ∘ θ) (s, lam))
        (deriv (fun s ↦ γm (θ s)) t + lam • deriv (nonFrontChord γp γm θ) t) t := by
      have hfn : (fun s ↦ chordFamily γp (γm ∘ θ) (s, lam)) =
          fun s ↦ γm (θ s) + lam • nonFrontChord γp γm θ s := by
        funext s; rw [chordFamily_apply, chordVec_apply, nonFrontChord_apply]; rfl
      rw [hfn]
      exact hdm.hasDerivAt.fun_add (hdΔ.hasDerivAt.const_smul lam)
    rw [hd.deriv, hmt, hΔt]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hd_snd : deriv (fun l ↦ chordFamily γp (γm ∘ θ) (t, l)) lam = nonFrontChord γp γm θ t := by
    have hd : HasDerivAt (fun l ↦ chordFamily γp (γm ∘ θ) (t, l))
        (nonFrontChord γp γm θ t) lam := by
      simpa [chordFamily_def, nonFrontChord_def] using
        ((hasDerivAt_id lam).smul_const (nonFrontChord γp γm θ t)).const_add (γm (θ t))
    exact hd.deriv
  rw [hd_fst, hd_snd, det2_smul_left, det2_antisymm (unitTangent (θ t)), mul_neg, neg_eq_zero,
    mul_eq_zero, or_iff_left hdt, sub_eq_zero, nonFrontLambda_apply, eq_div_iff hne]

/-- **Proposition 6.1** (CSS velocity, pointwise where denominator is nonzero): near `0`,
wherever `ℓ(t) + η(t) ≠ 0`, `S'(t) = Λ'(t) Δ_γ(t)`. -/
theorem HasNonFrontPairAt.deriv_nonFrontCSS_of_denom_ne_zero
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm) :
    ∀ᶠ t in 𝓝 0, ℓ t + nonFrontEta θ ρm t ≠ 0 →
      deriv (nonFrontCSS γp γm ℓ θ ρm) t =
        deriv (nonFrontLambda ℓ θ ρm) t • nonFrontChord γp γm θ t := by
  have hm := eventually_deriv_gamma_minus_comp hpair
  have hΔ := hpair.eventually_deriv_nonFrontChord
  have hΔ_cd := contDiffAt_nonFrontChord hpair
  have hη_cd := contDiffAt_nonFrontEta hpair
  rw [hasNonFrontPairAt_iff, hasLegendreDataAt_iff] at hpair
  rcases hpair with ⟨⟨_, hℓ, hθ, _⟩, hγm, _, _⟩
  have hγmc : ContDiffAt ℝ ∞ (fun t ↦ γm (θ t)) 0 := hγm.comp 0 hθ
  filter_upwards [hm, hΔ, eventually_differentiableAt_of_contDiffAt hγmc,
    eventually_differentiableAt_of_contDiffAt hΔ_cd, eventually_differentiableAt_of_contDiffAt hℓ,
    eventually_differentiableAt_of_contDiffAt hη_cd] with
    t hmt hΔt hdm hdΔ hdℓ hdη hne
  have hdΛ : DifferentiableAt ℝ (nonFrontLambda ℓ θ ρm) t := by
    rw [nonFrontLambda_def]
    exact hdη.div (hdℓ.add hdη) hne
  have hdS : HasDerivAt (nonFrontCSS γp γm ℓ θ ρm)
      (deriv (fun s ↦ γm (θ s)) t +
        (nonFrontLambda ℓ θ ρm t • deriv (nonFrontChord γp γm θ) t +
          deriv (nonFrontLambda ℓ θ ρm) t • nonFrontChord γp γm θ t)) t := by
    rw [nonFrontCSS_def]
    exact hdm.hasDerivAt.fun_add (hdΛ.hasDerivAt.fun_smul hdΔ.hasDerivAt)
  rw [hdS.deriv, hmt, hΔt, smul_smul, nonFrontLambda_apply, div_mul_cancel₀ _ hne]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Proposition 6.1** (CSS velocity at a non-degenerate base point): when `ℓ(0) + η(0) ≠ 0`,
`S` is smooth at `0` and satisfies `S'(t) = Λ'(t) Δ_γ(t)` near `0`. -/
theorem HasNonFrontPairAt.deriv_nonFrontCSS
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm)
    (hdenom : ℓ 0 + nonFrontEta θ ρm 0 ≠ 0) :
    ContDiffAt ℝ ∞ (nonFrontCSS γp γm ℓ θ ρm) 0 ∧
      ∀ᶠ t in 𝓝 0,
        deriv (nonFrontCSS γp γm ℓ θ ρm) t =
          deriv (nonFrontLambda ℓ θ ρm) t • nonFrontChord γp γm θ t := by
  have hΔ_cd := contDiffAt_nonFrontChord hpair
  have hη_cd := contDiffAt_nonFrontEta hpair
  have hΛ_cd : ContDiffAt ℝ ∞ (nonFrontLambda ℓ θ ρm) 0 := by
    have hℓ := (hasLegendreDataAt_iff.mp (hasNonFrontPairAt_iff.mp hpair).1).2.1
    rw [nonFrontLambda_def]
    exact hη_cd.div (hℓ.add hη_cd) hdenom
  have hγmc : ContDiffAt ℝ ∞ (fun t ↦ γm (θ t)) 0 := by
    have hp := hasNonFrontPairAt_iff.mp hpair
    exact hp.2.1.comp 0 (hasLegendreDataAt_iff.mp hp.1).2.2.1
  have hS_cd : ContDiffAt ℝ ∞ (nonFrontCSS γp γm ℓ θ ρm) 0 := by
    rw [nonFrontCSS_def]; exact hγmc.add (hΛ_cd.smul hΔ_cd)
  have hℓ := (hasLegendreDataAt_iff.mp (hasNonFrontPairAt_iff.mp hpair).1).2.1
  have hne_ev : ∀ᶠ t in 𝓝 0, ℓ t + nonFrontEta θ ρm t ≠ 0 :=
    (hℓ.add hη_cd).continuousAt.eventually_ne hdenom
  refine ⟨hS_cd, ?_⟩
  filter_upwards [hpair.deriv_nonFrontCSS_of_denom_ne_zero, hne_ev] with t ht hnet
  exact ht hnet

/-- **Proposition 6.1** (CSS velocity for any smooth extension `Λ̃`): if `Λ̃` is smooth at `0` and
satisfies `Λ̃(t) (ℓ(t) + η(t)) = η(t)` near `0`, then `S̃(t) = γ_-(θ(t)) + Λ̃(t) Δ_γ(t)` is smooth
at `0`, agrees with `nonFrontCSS` wherever `ℓ(t) + η(t) ≠ 0`, and satisfies
`S̃'(t) = Λ̃'(t) Δ_γ(t)` near `0`. -/
theorem HasNonFrontPairAt.deriv_extended_nonFrontCSS
    {γp γm : ℝ → ℝ²} {ℓ θ ρm Λext : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm)
    (hΛext : ContDiffAt ℝ ∞ Λext 0)
    (hΛext_mul : ∀ᶠ t in 𝓝 0, Λext t * (ℓ t + nonFrontEta θ ρm t) = nonFrontEta θ ρm t) :
    let Sext := fun t ↦ γm (θ t) + Λext t • nonFrontChord γp γm θ t;
    ContDiffAt ℝ ∞ Sext 0 ∧
      (∀ᶠ t in 𝓝 0, ℓ t + nonFrontEta θ ρm t ≠ 0 → Sext t = nonFrontCSS γp γm ℓ θ ρm t) ∧
      (∀ᶠ t in 𝓝 0, deriv Sext t = deriv Λext t • nonFrontChord γp γm θ t) := by
  intro Sext
  have hm := eventually_deriv_gamma_minus_comp hpair
  have hΔ := hpair.eventually_deriv_nonFrontChord
  have hΔ_cd := contDiffAt_nonFrontChord hpair
  rw [hasNonFrontPairAt_iff, hasLegendreDataAt_iff] at hpair
  rcases hpair with ⟨⟨_, _, hθ, _⟩, hγm, _, _⟩
  have hγmc : ContDiffAt ℝ ∞ (fun t ↦ γm (θ t)) 0 := hγm.comp 0 hθ
  have hSext_cd : ContDiffAt ℝ ∞ Sext 0 := hγmc.add (hΛext.smul hΔ_cd)
  have heq : ∀ᶠ t in 𝓝 0,
      ℓ t + nonFrontEta θ ρm t ≠ 0 → Sext t = nonFrontCSS γp γm ℓ θ ρm t := by
    filter_upwards [hΛext_mul] with t hmt hne
    have hΛeq : Λext t = nonFrontLambda ℓ θ ρm t := by
      rw [nonFrontLambda_apply]; exact eq_div_of_mul_eq hne hmt
    simp only [Sext, nonFrontCSS_apply, hΛeq]
  have hderiv : ∀ᶠ t in 𝓝 0, deriv Sext t = deriv Λext t • nonFrontChord γp γm θ t := by
    filter_upwards [hm, hΔ, hΛext_mul, eventually_differentiableAt_of_contDiffAt hγmc,
      eventually_differentiableAt_of_contDiffAt hΔ_cd,
      eventually_differentiableAt_of_contDiffAt hΛext] with t hmt hΔt hmult hdm hdΔ hdΛext
    have hdS : HasDerivAt Sext
        (deriv (fun s ↦ γm (θ s)) t +
          (Λext t • deriv (nonFrontChord γp γm θ) t +
            deriv Λext t • nonFrontChord γp γm θ t)) t :=
      hdm.hasDerivAt.fun_add (hdΛext.hasDerivAt.fun_smul hdΔ.hasDerivAt)
    rw [hdS.deriv, hmt, hΔt, smul_smul, hmult]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact ⟨hSext_cd, heq, hderiv⟩

/-- Wherever `ℓ(t) + η(t) ≠ 0`, the homogeneous coordinate vector `nonFrontProjCSSVec` is
nonzero. -/
theorem nonFrontProjCSSVec_ne_zero_of_denom_ne_zero (γp γm : ℝ → ℝ²) {ℓ θ ρm : ℝ → ℝ} {t : ℝ}
    (hne : ℓ t + nonFrontEta θ ρm t ≠ 0) :
    nonFrontProjCSSVec γp γm ℓ θ ρm t ≠ 0 := by
  rw [nonFrontProjCSSVec_apply]
  exact projPoint_ne_zero_of_ne_zero _ hne

/-- **Proposition 6.1** (projective extension agreement):
wherever `ℓ(t) + η(t) ≠ 0`, `nonFrontProjCSSVec` projects to `affineToRP2 (nonFrontCSS ... t)`. -/
theorem nonFrontProjCSS_eq_affineToRP2 {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ} {t : ℝ}
    (hne : ℓ t + nonFrontEta θ ρm t ≠ 0)
    (h : nonFrontProjCSSVec γp γm ℓ θ ρm t ≠ 0) :
    Projectivization.mk ℝ (nonFrontProjCSSVec γp γm ℓ θ ρm t) h =
      affineToRP2 (nonFrontCSS γp γm ℓ θ ρm t) := by
  simp_rw [nonFrontProjCSSVec_apply]
  rw [mk_projPoint_eq_affineToRP2 hne, affineToRP2_inj]
  ext i
  simp only [nonFrontCSS_apply, nonFrontLambda_apply, nonFrontChord_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hne]
  ring

/-! ### Hadamard Factorization Helpers for Theorems 6.2 and 6.4 -/

private lemma exists_nonFront_hadamard_factors {ℓ θ ρm : ℝ → ℝ}
    (hℓ : ContDiffAt ℝ ∞ ℓ 0) (hθ : ContDiffAt ℝ ∞ θ 0) (hρm : ContDiffAt ℝ ∞ ρm (θ 0))
    (hℓ0 : ℓ 0 = 0) (hdθ0 : deriv θ 0 = 0) :
    ∃ (ℓb ηb : ℝ → ℝ),
      ContDiffAt ℝ ∞ ℓb 0 ∧ ContDiffAt ℝ ∞ ηb 0 ∧
      (∀ᶠ t in 𝓝 0, ℓ t = t * ℓb t) ∧
      (∀ᶠ t in 𝓝 0, nonFrontEta θ ρm t = t * ηb t) ∧
      ℓb 0 = deriv ℓ 0 ∧
      deriv ℓb 0 = ((1 : ℝ) / 2) * iteratedDeriv 2 ℓ 0 ∧
      ηb 0 = ρm (θ 0) * iteratedDeriv 2 θ 0 ∧
      deriv ηb 0 = ((1 : ℝ) / 2) * (ρm (θ 0) * iteratedDeriv 3 θ 0) := by
  have hη_cd : ContDiffAt ℝ ∞ (nonFrontEta θ ρm) 0 := by
    rw [nonFrontEta_def]
    exact (hρm.comp 0 hθ).mul (contDiffAt_deriv_of_infty hθ)
  obtain ⟨hη0, hη1, hη2⟩ := nonFrontEta_jets_of_deriv_eq_zero hθ hρm hdθ0
  obtain ⟨ℓb, hℓb_cd, hℓb_eq, hℓb0, hdℓb0⟩ :=
    ContDiff.exists_contDiffAt_eq_pow_mul_real (m := 1) hℓ fun k hk ↦ by
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      simpa [iteratedDeriv_zero] using hℓ0
  obtain ⟨ηb, hηb_cd, hηb_eq, hηb0, hdηb0⟩ :=
    ContDiff.exists_contDiffAt_eq_pow_mul_real (m := 1) hη_cd fun k hk ↦ by
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      simpa [iteratedDeriv_zero] using hη0
  refine ⟨ℓb, ηb, hℓb_cd, hηb_cd, by simpa using hℓb_eq, by simpa using hηb_eq, ?_, ?_, ?_, ?_⟩
  · simpa [iteratedDeriv_one] using hℓb0
  · norm_num at hdℓb0; exact hdℓb0
  · rw [hηb0, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one, hη1]
  · norm_num at hdηb0; rw [hdηb0, hη2]

private lemma nonFront_css_extension_of_factors {ℓ θ ρm ℓb ηb : ℝ → ℝ}
    (hℓb_cd : ContDiffAt ℝ ∞ ℓb 0) (hηb_cd : ContDiffAt ℝ ∞ ηb 0)
    (hℓ_eq : ∀ᶠ t in 𝓝 0, ℓ t = t * ℓb t)
    (hη_eq : ∀ᶠ t in 𝓝 0, nonFrontEta θ ρm t = t * ηb t)
    (hsum_b : ℓb 0 + ηb 0 ≠ 0) :
    let Λext : ℝ → ℝ := fun t ↦ ηb t / (ℓb t + ηb t);
    ContDiffAt ℝ ∞ Λext 0 ∧
      (∀ᶠ t in 𝓝[≠] 0, Λext t = nonFrontLambda ℓ θ ρm t) ∧
      (∀ᶠ t in 𝓝 0, Λext t * (ℓ t + nonFrontEta θ ρm t) = nonFrontEta θ ρm t) ∧
      Λext 0 = ηb 0 / (ℓb 0 + ηb 0) ∧
      deriv Λext 0 = (deriv ηb 0 * ℓb 0 - ηb 0 * deriv ℓb 0) / (ℓb 0 + ηb 0) ^ 2 := by
  intro Λext
  have hΛext_cd : ContDiffAt ℝ ∞ Λext 0 := hηb_cd.div (hℓb_cd.add hηb_cd) hsum_b
  have hsum_ev : ∀ᶠ t in 𝓝 0, ℓb t + ηb t ≠ 0 :=
    (hℓb_cd.add hηb_cd).continuousAt.eventually_ne hsum_b
  have hΛext_punc : ∀ᶠ t in 𝓝[≠] 0, Λext t = nonFrontLambda ℓ θ ρm t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hℓ_eq,
      nhdsWithin_le_nhds hη_eq] with t ht0 hℓt hηt
    rw [nonFrontLambda_apply, hℓt, hηt, ← mul_add, mul_div_mul_left _ _ ht0]
  have hΛext_mul : ∀ᶠ t in 𝓝 0, Λext t * (ℓ t + nonFrontEta θ ρm t) = nonFrontEta θ ρm t := by
    filter_upwards [hℓ_eq, hη_eq, hsum_ev] with t hℓt hηt hbt
    dsimp only [Λext]
    rw [hℓt, hηt, ← mul_add]
    field_simp [hbt]
  have hdΛext0 : deriv Λext 0 = (deriv ηb 0 * ℓb 0 - ηb 0 * deriv ℓb 0) / (ℓb 0 + ηb 0) ^ 2 := by
    have hdℓb := (hℓb_cd.differentiableAt (by simp)).hasDerivAt
    have hdηb := (hηb_cd.differentiableAt (by simp)).hasDerivAt
    have hd := hdηb.div (hdℓb.fun_add hdηb) hsum_b
    change deriv (ηb / fun t ↦ ℓb t + ηb t) 0 = _
    rw [hd.deriv]
    ring
  exact ⟨hΛext_cd, hΛext_punc, hΛext_mul, rfl, hdΛext0⟩

/-! ### Theorem 6.2: 5/2-Cusp Resonances and Opposite Resonant Radii -/

/-- **Theorem 6.2(i)** (non-resonant Wigner caustic):
if `γ_+` is a `5/2`-cusp at `0` and `ℓ'(0) - ρ_-(θ(0)) θ''(0) ≠ 0`, then `E_{1/2}` is a `5/2`-cusp
at `0`. -/
theorem HasNonFrontPairAt.five_two_wigner_nonresonant
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm)
    (h52 : WaveFront.IsCusp52At γp 0)
    (hdiff : deriv ℓ 0 - ρm (θ 0) * iteratedDeriv 2 θ 0 ≠ 0) :
    WaveFront.IsCusp52At (nonFrontWigner γp γm θ) 0 := by
  have hp := hasNonFrontPairAt_iff.mp hpair
  have hleg := hp.1
  obtain ⟨hℓ0, hdθ0, _, hinv⟩ := hleg.isCusp52At_iff.mp h52
  have hℓ := (hasLegendreDataAt_iff.mp hleg).2.1
  have hθ := (hasLegendreDataAt_iff.mp hleg).2.2.1
  obtain ⟨hℓW0, hℓW1, hℓW2⟩ := nonFrontWignerSpeed_jets_of_vanish hℓ hθ hp.2.2.1 hℓ0 hdθ0
  rw [hpair.wigner_hasLegendreDataAt.isCusp52At_iff]
  refine ⟨hℓW0, hdθ0, ?_, ?_⟩
  · rw [hℓW1]; exact mul_ne_zero (by norm_num) hdiff
  · rw [hℓW1, hℓW2]
    have heq : ((1 : ℝ) / 2) * (deriv ℓ 0 - ρm (θ 0) * iteratedDeriv 2 θ 0) *
          iteratedDeriv 3 θ 0 -
        ((1 : ℝ) / 2) * (iteratedDeriv 2 ℓ 0 - ρm (θ 0) * iteratedDeriv 3 θ 0) *
          iteratedDeriv 2 θ 0 =
        ((1 : ℝ) / 2) *
          (deriv ℓ 0 * iteratedDeriv 3 θ 0 - iteratedDeriv 2 ℓ 0 * iteratedDeriv 2 θ 0) := by
      ring
    rw [heq]
    exact mul_ne_zero (by norm_num) hinv

/-- **Theorem 6.2(i)** (resonant Wigner caustic):
if `γ_+` is a `5/2`-cusp at `0` and `ℓ'(0) - ρ_-(θ(0)) θ''(0) = 0`, then `E_{1/2}` is a `5/3`-cusp
at `0`. -/
theorem HasNonFrontPairAt.five_two_wigner_resonant
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm)
    (h52 : WaveFront.IsCusp52At γp 0)
    (hres : deriv ℓ 0 - ρm (θ 0) * iteratedDeriv 2 θ 0 = 0) :
    WaveFront.IsCusp53At (nonFrontWigner γp γm θ) 0 := by
  have hp := hasNonFrontPairAt_iff.mp hpair
  have hleg := hp.1
  obtain ⟨hℓ0, hdθ0, hdℓ0, hinv⟩ := hleg.isCusp52At_iff.mp h52
  have hℓ := (hasLegendreDataAt_iff.mp hleg).2.1
  have hθ := (hasLegendreDataAt_iff.mp hleg).2.2.1
  obtain ⟨hℓW0, hℓW1, hℓW2⟩ := nonFrontWignerSpeed_jets_of_vanish hℓ hθ hp.2.2.1 hℓ0 hdθ0
  have hℓW1_zero : deriv (nonFrontWignerSpeed ℓ θ ρm) 0 = 0 := by rw [hℓW1, hres, mul_zero]
  have hθ2_ne : iteratedDeriv 2 θ 0 ≠ 0 := by
    intro h2; apply hdℓ0; rw [h2, mul_zero, sub_zero] at hres; exact hres
  have hinvW :
      ((1 : ℝ) / 2) * (deriv ℓ 0 - ρm (θ 0) * iteratedDeriv 2 θ 0) * iteratedDeriv 3 θ 0 -
        iteratedDeriv 2 (nonFrontWignerSpeed ℓ θ ρm) 0 * iteratedDeriv 2 θ 0 =
        ((1 : ℝ) / 2) *
          (deriv ℓ 0 * iteratedDeriv 3 θ 0 - iteratedDeriv 2 ℓ 0 * iteratedDeriv 2 θ 0) := by
    rw [hℓW2]; ring
  rw [hres, mul_zero, zero_mul, zero_sub] at hinvW
  have hmul_ne : iteratedDeriv 2 (nonFrontWignerSpeed ℓ θ ρm) 0 * iteratedDeriv 2 θ 0 ≠ 0 := by
    intro hm
    apply mul_ne_zero (by norm_num : ((1 : ℝ) / 2) ≠ 0) hinv
    rw [← hinvW, hm, neg_zero]
  rw [hpair.wigner_hasLegendreDataAt.isCusp53At_iff]
  exact ⟨hℓW0, hℓW1_zero, hdθ0, hmul_ne⟩

/-- **Theorem 6.2(ii)** (smooth regular CSS extension,
eq. (31)): when `γ_+` is a `5/2`-cusp at `0`, `Δ_γ(0) ≠ 0`, `ρ_{-,0} ≠ 0`, and
`ℓ'(0) + ρ_{-,0} θ''(0) ≠ 0`, the CSS extends smoothly across `0` and is regular there. -/
theorem HasNonFrontPairAt.five_two_css_extension
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm)
    (h52 : WaveFront.IsCusp52At γp 0)
    (hchord : nonFrontChord γp γm θ 0 ≠ 0)
    (hρm0 : ρm (θ 0) ≠ 0)
    (hsum : deriv ℓ 0 + ρm (θ 0) * iteratedDeriv 2 θ 0 ≠ 0) :
    ∃ Λext : ℝ → ℝ,
      ContDiffAt ℝ ∞ Λext 0 ∧
      (∀ᶠ t in 𝓝[≠] 0, Λext t = nonFrontLambda ℓ θ ρm t) ∧
      Λext 0 = ρm (θ 0) * iteratedDeriv 2 θ 0 / (deriv ℓ 0 + ρm (θ 0) * iteratedDeriv 2 θ 0) ∧
      deriv Λext 0 =
        ρm (θ 0) *
            (deriv ℓ 0 * iteratedDeriv 3 θ 0 - iteratedDeriv 2 ℓ 0 * iteratedDeriv 2 θ 0) /
          (2 * (deriv ℓ 0 + ρm (θ 0) * iteratedDeriv 2 θ 0) ^ 2) ∧
      deriv Λext 0 ≠ 0 ∧
      let Sext := fun t ↦ γm (θ t) + Λext t • nonFrontChord γp γm θ t;
      WaveFront.IsRegularCurveAt Sext 0 ∧
        (∀ᶠ t in 𝓝[≠] 0, Sext t = nonFrontCSS γp γm ℓ θ ρm t) ∧
        deriv Sext 0 = deriv Λext 0 • nonFrontChord γp γm θ 0 := by
  have hp := hasNonFrontPairAt_iff.mp hpair
  have hleg := hp.1
  obtain ⟨hℓ0, hdθ0, _, hinv⟩ := hleg.isCusp52At_iff.mp h52
  have hℓ := (hasLegendreDataAt_iff.mp hleg).2.1
  have hθ := (hasLegendreDataAt_iff.mp hleg).2.2.1
  obtain ⟨ℓb, ηb, hℓb_cd, hηb_cd, hℓ_eq, hη_eq, hℓb0, hdℓb0, hηb0, hdηb0⟩ :=
    exists_nonFront_hadamard_factors hℓ hθ hp.2.2.1 hℓ0 hdθ0
  have hsum_b : ℓb 0 + ηb 0 ≠ 0 := by simpa [hℓb0, hηb0] using hsum
  obtain ⟨hΛext_cd, hΛext_punc, hΛext_mul, _, hdΛext0⟩ :=
    nonFront_css_extension_of_factors hℓb_cd hηb_cd hℓ_eq hη_eq hsum_b
  let Λext : ℝ → ℝ := fun t ↦ ηb t / (ℓb t + ηb t)
  let Sext : ℝ → ℝ² := fun t ↦ γm (θ t) + Λext t • nonFrontChord γp γm θ t
  have hΛext0_val : Λext 0 =
      ρm (θ 0) * iteratedDeriv 2 θ 0 / (deriv ℓ 0 + ρm (θ 0) * iteratedDeriv 2 θ 0) := by
    dsimp only [Λext]
    rw [hℓb0, hηb0]
  have hdΛext0_val : deriv Λext 0 =
      ρm (θ 0) *
          (deriv ℓ 0 * iteratedDeriv 3 θ 0 - iteratedDeriv 2 ℓ 0 * iteratedDeriv 2 θ 0) /
        (2 * (deriv ℓ 0 + ρm (θ 0) * iteratedDeriv 2 θ 0) ^ 2) := by
    dsimp only [Λext]
    rw [hdΛext0, hℓb0, hdℓb0, hηb0, hdηb0]
    field_simp
  have hdΛext0_ne : deriv Λext 0 ≠ 0 := by
    rw [hdΛext0_val]
    exact div_ne_zero (mul_ne_zero hρm0 hinv) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsum))
  obtain ⟨hSext_cd, _, hSext_deriv⟩ := hpair.deriv_extended_nonFrontCSS hΛext_cd hΛext_mul
  have hSext_d0 : deriv Sext 0 = deriv Λext 0 • nonFrontChord γp γm θ 0 := hSext_deriv.self_of_nhds
  have hSext_reg : WaveFront.IsRegularCurveAt Sext 0 :=
    WaveFront.isRegularCurveAt_iff Sext 0 |>.mpr
      ⟨hSext_cd, by rw [hSext_d0]; exact smul_ne_zero hdΛext0_ne hchord⟩
  have hSext_punc : ∀ᶠ t in 𝓝[≠] 0, Sext t = nonFrontCSS γp γm ℓ θ ρm t := by
    filter_upwards [hΛext_punc] with t ht
    dsimp only [Sext, Λext]
    rw [nonFrontCSS_apply, ht]
  exact ⟨Λext, hΛext_cd, hΛext_punc, hΛext0_val, hdΛext0_val, hdΛext0_ne,
    hSext_reg, hSext_punc, hSext_d0⟩

/-- **Theorem 6.2(iii)** (projective degeneration at CSS resonance): when `γ_+` is a `5/2`-cusp
at `0`, `Δ_γ(0) ≠ 0`, `ρ_{-,0} ≠ 0`,
and `ℓ'(0) + ρ_{-,0} θ''(0) = 0`, dividing `nonFrontProjCSSVec` by `t` extends smoothly across `0`
and limits to `[Δ_γ(0) : 0]` in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem HasNonFrontPairAt.five_two_css_projective_limit
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm)
    (h52 : WaveFront.IsCusp52At γp 0)
    (hchord : nonFrontChord γp γm θ 0 ≠ 0)
    (hρm0 : ρm (θ 0) ≠ 0)
    (hres : deriv ℓ 0 + ρm (θ 0) * iteratedDeriv 2 θ 0 = 0) :
    ∃ (Ŝ : ℝ → Fin 3 → ℝ) (hŜ_ne : ∀ t, Ŝ t ≠ 0),
      ContDiffAt ℝ ∞ Ŝ 0 ∧
      ContinuousAt (fun t ↦ Projectivization.mk ℝ (Ŝ t) (hŜ_ne t)) 0 ∧
      (∀ᶠ t in 𝓝[≠] 0, nonFrontProjCSSVec γp γm ℓ θ ρm t = t • Ŝ t) ∧
      Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) = infToRP2 (nonFrontChord γp γm θ 0) hchord ∧
      Tendsto (fun t ↦ Projectivization.mk ℝ (Ŝ t) (hŜ_ne t)) (𝓝 0)
        (𝓝 (infToRP2 (nonFrontChord γp γm θ 0) hchord)) := by
  classical
  have hp := hasNonFrontPairAt_iff.mp hpair
  have hleg := hp.1
  obtain ⟨hℓ0, hdθ0, hdℓ0, _⟩ := hleg.isCusp52At_iff.mp h52
  rcases hasLegendreDataAt_iff.mp hleg with ⟨hγp, hℓ, hθ, _⟩
  have hγmc : ContDiffAt ℝ ∞ (fun t ↦ γm (θ t)) 0 := hp.2.1.comp 0 hθ
  obtain ⟨ℓb, ηb, hℓb_cd, hηb_cd, hℓ_eq, hη_eq, hℓb0, _, hηb0, _⟩ :=
    exists_nonFront_hadamard_factors hℓ hθ hp.2.2.1 hℓ0 hdθ0
  let Φ : ℝ → Fin 3 → ℝ := fun t ↦ projPoint (ηb t • γp t + ℓb t • γm (θ t)) (ℓb t + ηb t)
  have hθ2_ne : iteratedDeriv 2 θ 0 ≠ 0 := by
    intro h2; apply hdℓ0; rw [h2, mul_zero, add_zero] at hres; exact hres
  have hcoeff_ne : ρm (θ 0) * iteratedDeriv 2 θ 0 ≠ 0 := mul_ne_zero hρm0 hθ2_ne
  have hℓb0_eq : ℓb 0 = -(ρm (θ 0) * iteratedDeriv 2 θ 0) := by
    rw [hℓb0]; linarith [hres]
  have hΦ0_vec : ηb 0 • γp 0 + ℓb 0 • γm (θ 0) =
      (ρm (θ 0) * iteratedDeriv 2 θ 0) • nonFrontChord γp γm θ 0 := by
    rw [hηb0, hℓb0_eq, nonFrontChord_apply, neg_smul, smul_sub]
    abel
  have hΦ0_eq : Φ 0 =
      projPoint ((ρm (θ 0) * iteratedDeriv 2 θ 0) • nonFrontChord γp γm θ 0) 0 := by
    dsimp only [Φ]
    rw [hΦ0_vec, hℓb0, hηb0, hres]
  have hΦ0_ne : Φ 0 ≠ 0 := by
    rw [hΦ0_eq]
    exact projPoint_ne_zero_of_vec_ne_zero (smul_ne_zero hcoeff_ne hchord) 0
  have hΦ_cd : ContDiffAt ℝ ∞ Φ 0 := by
    rw [contDiffAt_pi]
    have hv : ContDiffAt ℝ ∞ (fun t ↦ ηb t • γp t + ℓb t • γm (θ t)) 0 :=
      (hηb_cd.smul hγp).add (hℓb_cd.smul hγmc)
    have h0 : ContDiffAt ℝ ∞ (fun t ↦ Φ t 0) 0 := by
      have hfn : (fun t ↦ Φ t 0) = fun t ↦ (ηb t • γp t + ℓb t • γm (θ t)) 0 :=
        funext fun t ↦ by simp [Φ, projPoint_zero]
      rw [hfn]
      exact (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hv
    have h1 : ContDiffAt ℝ ∞ (fun t ↦ Φ t 1) 0 := by
      have hfn : (fun t ↦ Φ t 1) = fun t ↦ (ηb t • γp t + ℓb t • γm (θ t)) 1 :=
        funext fun t ↦ by simp [Φ, projPoint_one]
      rw [hfn]
      exact (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hv
    have h2 : ContDiffAt ℝ ∞ (fun t ↦ Φ t 2) 0 := by
      have hfn : (fun t ↦ Φ t 2) = fun t ↦ ℓb t + ηb t :=
        funext fun t ↦ by simp [Φ, projPoint_two]
      rw [hfn]
      exact hℓb_cd.add hηb_cd
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  let Ŝ : ℝ → Fin 3 → ℝ := fun t ↦ if Φ t = 0 then Φ 0 else Φ t
  have hŜ_ne : ∀ t, Ŝ t ≠ 0 := fun t ↦ by
    dsimp only [Ŝ]; split_ifs with h0 <;> [exact hΦ0_ne; exact h0]
  have hΦ_ev_ne : ∀ᶠ t in 𝓝 0, Φ t ≠ 0 := hΦ_cd.continuousAt.eventually_ne hΦ0_ne
  have hŜ_eq : Ŝ =ᶠ[𝓝 0] Φ := by
    filter_upwards [hΦ_ev_ne] with t ht
    exact ite_eq_right_iff.mpr fun h ↦ absurd h ht
  have hŜ_cd : ContDiffAt ℝ ∞ Ŝ 0 := hΦ_cd.congr_of_eventuallyEq hŜ_eq
  have hŜ0 : Ŝ 0 = Φ 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hΦ0_ne
  have hsub_cont : ContinuousAt (fun t : ℝ ↦ (⟨Ŝ t, hŜ_ne t⟩ : {v : Fin 3 → ℝ // v ≠ 0})) 0 := by
    rw [(Topology.IsInducing.subtypeVal (t := {v : Fin 3 → ℝ | v ≠ 0})).continuousAt_iff]
    exact hŜ_cd.continuousAt
  have hproj_cont : ContinuousAt (fun t ↦ Projectivization.mk ℝ (Ŝ t) (hŜ_ne t)) 0 := by
    have hcomp :=
      (Projectivization.continuous_mk' (K := ℝ) (V := Fin 3 → ℝ)).continuousAt.comp hsub_cont
    have hfun :
        (Projectivization.mk' ℝ ∘ fun t : ℝ ↦ (⟨Ŝ t, hŜ_ne t⟩ : {v : Fin 3 → ℝ // v ≠ 0})) =
          fun t ↦ Projectivization.mk ℝ (Ŝ t) (hŜ_ne t) :=
      funext fun t ↦ Projectivization.mk'_eq_mk (K := ℝ) ⟨Ŝ t, hŜ_ne t⟩
    rwa [hfun] at hcomp
  have hpunc : ∀ᶠ t in 𝓝[≠] 0, nonFrontProjCSSVec γp γm ℓ θ ρm t = t • Ŝ t := by
    filter_upwards [nhdsWithin_le_nhds hℓ_eq, nhdsWithin_le_nhds hη_eq,
      nhdsWithin_le_nhds hΦ_ev_ne] with t hℓt hηt hΦt
    have hŜt : Ŝ t = Φ t := ite_eq_right_iff.mpr fun h ↦ absurd h hΦt
    rw [hŜt, nonFrontProjCSSVec_apply]
    dsimp only [Φ]
    rw [projPoint_smul, smul_add, smul_smul, smul_smul, ← hηt, ← hℓt, mul_add, ← hℓt, ← hηt]
  have hval : Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) =
      infToRP2 (nonFrontChord γp γm θ 0) hchord := by
    have hmk : Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) =
        infToRP2 ((ρm (θ 0) * iteratedDeriv 2 θ 0) • nonFrontChord γp γm θ 0)
          (smul_ne_zero hcoeff_ne hchord) := by
      rw [infToRP2_def, Projectivization.mk_eq_mk_iff']
      exact ⟨1, by rw [one_smul, hŜ0, hΦ0_eq]⟩
    rw [hmk, infToRP2_eq_iff]
    exact ⟨ρm (θ 0) * iteratedDeriv 2 θ 0, hcoeff_ne, rfl⟩
  refine ⟨Ŝ, hŜ_ne, hŜ_cd, hproj_cont, hpunc, hval, ?_⟩
  simpa [hval] using hproj_cont.tendsto

/-- Wigner-resonant signed radius `ρ_{-,0}^{E_{1/2}} = ℓ'(0) / θ''(0)` (eq. (32)). -/
noncomputable def wignerResonantRadius (ℓ θ : ℝ → ℝ) : ℝ := deriv ℓ 0 / iteratedDeriv 2 θ 0

theorem wignerResonantRadius_def (ℓ θ : ℝ → ℝ) :
    wignerResonantRadius ℓ θ = deriv ℓ 0 / iteratedDeriv 2 θ 0 := by rfl

/-- CSS-resonant signed radius `ρ_{-,0}^{CSS} = -ℓ'(0) / θ''(0)` (eq. (32)). -/
noncomputable def cssResonantRadius (ℓ θ : ℝ → ℝ) : ℝ := -(deriv ℓ 0 / iteratedDeriv 2 θ 0)

theorem cssResonantRadius_def (ℓ θ : ℝ → ℝ) :
    cssResonantRadius ℓ θ = -(deriv ℓ 0 / iteratedDeriv 2 θ 0) := by rfl

/-- Opposite-radius identity `ρ_{-,0}^{CSS} = -ρ_{-,0}^{E_{1/2}}` (eq. (32)). -/
theorem cssResonantRadius_eq_neg_wignerResonantRadius (ℓ θ : ℝ → ℝ) :
    cssResonantRadius ℓ θ = -wignerResonantRadius ℓ θ := by rfl

/-- Characterization of the Wigner-resonant signed radius when `θ''(0) ≠ 0`. -/
theorem sub_mul_iteratedDeriv_two_eq_zero_iff {ℓ θ : ℝ → ℝ} {ρ₀ : ℝ}
    (hθ2 : iteratedDeriv 2 θ 0 ≠ 0) :
    deriv ℓ 0 - ρ₀ * iteratedDeriv 2 θ 0 = 0 ↔ ρ₀ = wignerResonantRadius ℓ θ := by
  rw [wignerResonantRadius_def, sub_eq_zero, eq_comm, eq_div_iff hθ2]

/-- Characterization of the CSS-resonant signed radius when `θ''(0) ≠ 0`. -/
theorem add_mul_iteratedDeriv_two_eq_zero_iff {ℓ θ : ℝ → ℝ} {ρ₀ : ℝ}
    (hθ2 : iteratedDeriv 2 θ 0 ≠ 0) :
    deriv ℓ 0 + ρ₀ * iteratedDeriv 2 θ 0 = 0 ↔ ρ₀ = cssResonantRadius ℓ θ := by
  rw [cssResonantRadius_def]
  constructor <;> intro h
  · rw [← neg_div, eq_div_iff hθ2]; linarith
  · rw [h, neg_mul, div_mul_cancel₀ _ hθ2, add_neg_cancel]

/-! ### Remark 6.3: Bias and Resonant Radii -/

/-- **Remark 6.3**: when `ℓ'(0) ≠ 0` and the `5/2`-cusp bias
`b_{γ_+} = 3 θ''(0) / |ℓ'(0)|` is nonzero, both resonant radii satisfy
`|ρ_{-,0}^{E_{1/2}}| = |ρ_{-,0}^{CSS}| = 3 / |b_{γ_+}|`. -/
theorem abs_resonantRadius_eq_three_div_abs_bias {ℓ θ : ℝ → ℝ}
    (hdℓ0 : deriv ℓ 0 ≠ 0) (hbias : cusp52Bias ℓ θ ≠ 0) :
    |wignerResonantRadius ℓ θ| = 3 / |cusp52Bias ℓ θ| ∧
      |cssResonantRadius ℓ θ| = 3 / |cusp52Bias ℓ θ| := by
  have hθ2 : iteratedDeriv 2 θ 0 ≠ 0 := by
    rw [cusp52Bias_def] at hbias
    intro h0; apply hbias; simp [h0]
  have hw : |wignerResonantRadius ℓ θ| = 3 / |cusp52Bias ℓ θ| := by
    rw [wignerResonantRadius_def, cusp52Bias_def, abs_div, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_abs]
    have h1 : |deriv ℓ 0| ≠ 0 := abs_ne_zero.mpr hdℓ0
    have h2 : |iteratedDeriv 2 θ 0| ≠ 0 := abs_ne_zero.mpr hθ2
    field_simp
  refine ⟨hw, ?_⟩
  rw [cssResonantRadius_eq_neg_wignerResonantRadius, abs_neg, hw]

/-- **Remark 6.3** (zero-bias `5/2`-cusp): when `b_{γ_+} = 0`,
neither finite resonance occurs — for every `ρ_{-,0} ≠ 0`, `E_{1/2}` is a `5/2`-cusp and the CSS
branch extends smoothly and regularly across `0` with `Λ(0) = 0`. -/
theorem HasNonFrontPairAt.five_two_zero_bias
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm)
    (h52 : WaveFront.IsCusp52At γp 0)
    (hchord : nonFrontChord γp γm θ 0 ≠ 0)
    (hbias : cusp52Bias ℓ θ = 0)
    (hρm0 : ρm (θ 0) ≠ 0) :
    WaveFront.IsCusp52At (nonFrontWigner γp γm θ) 0 ∧
      ∃ Λext : ℝ → ℝ,
        ContDiffAt ℝ ∞ Λext 0 ∧
        (∀ᶠ t in 𝓝[≠] 0, Λext t = nonFrontLambda ℓ θ ρm t) ∧
        Λext 0 = 0 ∧
        deriv Λext 0 = ρm (θ 0) * iteratedDeriv 3 θ 0 / (2 * deriv ℓ 0) ∧
        deriv Λext 0 ≠ 0 ∧
        let Sext := fun t ↦ γm (θ t) + Λext t • nonFrontChord γp γm θ t;
        WaveFront.IsRegularCurveAt Sext 0 ∧
          (∀ᶠ t in 𝓝[≠] 0, Sext t = nonFrontCSS γp γm ℓ θ ρm t) ∧
          deriv Sext 0 = deriv Λext 0 • nonFrontChord γp γm θ 0 := by
  have hleg := (hasNonFrontPairAt_iff.mp hpair).1
  obtain ⟨_, _, hdℓ0, _⟩ := hleg.isCusp52At_iff.mp h52
  have hθ2 : iteratedDeriv 2 θ 0 = 0 := by
    rw [cusp52Bias_def, div_eq_zero_iff] at hbias
    rcases hbias with h3 | habs
    · exact ((mul_eq_zero.mp h3).resolve_left (by norm_num))
    · exact absurd (abs_eq_zero.mp habs) hdℓ0
  have hdiff : deriv ℓ 0 - ρm (θ 0) * iteratedDeriv 2 θ 0 ≠ 0 := by
    rw [hθ2, mul_zero, sub_zero]; exact hdℓ0
  have hsum : deriv ℓ 0 + ρm (θ 0) * iteratedDeriv 2 θ 0 ≠ 0 := by
    rw [hθ2, mul_zero, add_zero]; exact hdℓ0
  refine ⟨hpair.five_two_wigner_nonresonant h52 hdiff, ?_⟩
  obtain ⟨Λext, hΛext_cd, hΛext_punc, hΛext0, hdΛext0, hdΛext0_ne, hSext_reg, hSext_punc,
      hSext_d0⟩ :=
    hpair.five_two_css_extension h52 hchord hρm0 hsum
  have hΛext0' : Λext 0 = 0 := by rw [hΛext0, hθ2, mul_zero, zero_div]
  have hdΛext0' : deriv Λext 0 = ρm (θ 0) * iteratedDeriv 3 θ 0 / (2 * deriv ℓ 0) := by
    rw [hdΛext0, hθ2]
    simp only [mul_zero, add_zero, sub_zero]
    field_simp [hdℓ0]
  exact ⟨Λext, hΛext_cd, hΛext_punc, hΛext0', hdΛext0', hdΛext0_ne, hSext_reg, hSext_punc,
    hSext_d0⟩

/-! ### Theorem 6.4: 5/3-Cusp Transfer -/

/-- **Theorem 6.4(i)** (`\label{thm:five-three-transfer}`, eq. (33)): if `γ_+` is a `5/3`-cusp at
`0`, `Δ_γ(0) ≠ 0`, and `ρ_{-,0} ≠ 0`, then `E_{1/2}` is a `5/2`-cusp at `0` and the CSS extends
smoothly across `0`, passes through `γ_+(0)`, and is regular there. -/
theorem HasNonFrontPairAt.five_three_transfer_regular
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm)
    (h53 : WaveFront.IsCusp53At γp 0)
    (hchord : nonFrontChord γp γm θ 0 ≠ 0)
    (hρm0 : ρm (θ 0) ≠ 0) :
    WaveFront.IsCusp52At (nonFrontWigner γp γm θ) 0 ∧
      ∃ Λext : ℝ → ℝ,
        ContDiffAt ℝ ∞ Λext 0 ∧
        (∀ᶠ t in 𝓝[≠] 0, Λext t = nonFrontLambda ℓ θ ρm t) ∧
        Λext 0 = 1 ∧
        deriv Λext 0 = -iteratedDeriv 2 ℓ 0 / (2 * ρm (θ 0) * iteratedDeriv 2 θ 0) ∧
        deriv Λext 0 ≠ 0 ∧
        let Sext := fun t ↦ γm (θ t) + Λext t • nonFrontChord γp γm θ t;
        WaveFront.IsRegularCurveAt Sext 0 ∧
          Sext 0 = γp 0 ∧
          (∀ᶠ t in 𝓝[≠] 0, Sext t = nonFrontCSS γp γm ℓ θ ρm t) ∧
          deriv Sext 0 = deriv Λext 0 • nonFrontChord γp γm θ 0 := by
  have hp := hasNonFrontPairAt_iff.mp hpair
  have hleg := hp.1
  obtain ⟨hℓ0, hdℓ0, hdθ0, hmul⟩ := hleg.isCusp53At_iff.mp h53
  obtain ⟨hℓ2_ne, hθ2_ne⟩ := mul_ne_zero_iff.mp hmul
  have hℓ := (hasLegendreDataAt_iff.mp hleg).2.1
  have hθ := (hasLegendreDataAt_iff.mp hleg).2.2.1
  obtain ⟨hℓW0, hℓW1, hℓW2⟩ := nonFrontWignerSpeed_jets_of_vanish hℓ hθ hp.2.2.1 hℓ0 hdθ0
  have hw52 : WaveFront.IsCusp52At (nonFrontWigner γp γm θ) 0 := by
    rw [hpair.wigner_hasLegendreDataAt.isCusp52At_iff]
    refine ⟨hℓW0, hdθ0, ?_, ?_⟩
    · rw [hℓW1, hdℓ0, zero_sub]
      exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (mul_ne_zero hρm0 hθ2_ne))
    · rw [hℓW1, hℓW2, hdℓ0]
      have heq : ((1 : ℝ) / 2) * (0 - ρm (θ 0) * iteratedDeriv 2 θ 0) * iteratedDeriv 3 θ 0 -
            ((1 : ℝ) / 2) * (iteratedDeriv 2 ℓ 0 - ρm (θ 0) * iteratedDeriv 3 θ 0) *
              iteratedDeriv 2 θ 0 =
          -((1 : ℝ) / 2) * (iteratedDeriv 2 ℓ 0 * iteratedDeriv 2 θ 0) := by
        ring
      rw [heq]
      exact mul_ne_zero (by norm_num) hmul
  obtain ⟨ℓb, ηb, hℓb_cd, hηb_cd, hℓ_eq, hη_eq, hℓb0, hdℓb0, hηb0, _⟩ :=
    exists_nonFront_hadamard_factors hℓ hθ hp.2.2.1 hℓ0 hdθ0
  have hℓb0_zero : ℓb 0 = 0 := by rw [hℓb0, hdℓ0]
  have hηb0_ne : ηb 0 ≠ 0 := by rw [hηb0]; exact mul_ne_zero hρm0 hθ2_ne
  have hsum_b : ℓb 0 + ηb 0 ≠ 0 := by rw [hℓb0_zero, zero_add]; exact hηb0_ne
  obtain ⟨hΛext_cd, hΛext_punc, hΛext_mul, _, hdΛext0⟩ :=
    nonFront_css_extension_of_factors hℓb_cd hηb_cd hℓ_eq hη_eq hsum_b
  let Λext : ℝ → ℝ := fun t ↦ ηb t / (ℓb t + ηb t)
  let Sext : ℝ → ℝ² := fun t ↦ γm (θ t) + Λext t • nonFrontChord γp γm θ t
  have hΛext0_val : Λext 0 = 1 := by
    dsimp only [Λext]
    rw [hℓb0_zero, zero_add, div_self hηb0_ne]
  have hdΛext0_val :
      deriv Λext 0 = -iteratedDeriv 2 ℓ 0 / (2 * ρm (θ 0) * iteratedDeriv 2 θ 0) := by
    dsimp only [Λext]
    rw [hdΛext0, hℓb0_zero, zero_add, mul_zero, zero_sub, hdℓb0, hηb0]
    field_simp [hρm0, hθ2_ne]
  have hdΛext0_ne : deriv Λext 0 ≠ 0 := by
    rw [hdΛext0_val]
    exact div_ne_zero (neg_ne_zero.mpr hℓ2_ne)
      (mul_ne_zero (mul_ne_zero (by norm_num) hρm0) hθ2_ne)
  obtain ⟨hSext_cd, _, hSext_deriv⟩ := hpair.deriv_extended_nonFrontCSS hΛext_cd hΛext_mul
  have hSext0 : Sext 0 = γp 0 := by
    dsimp only [Sext]
    rw [hΛext0_val, one_smul, nonFrontChord_apply, add_sub_cancel]
  have hSext_d0 : deriv Sext 0 = deriv Λext 0 • nonFrontChord γp γm θ 0 := hSext_deriv.self_of_nhds
  have hSext_reg : WaveFront.IsRegularCurveAt Sext 0 :=
    WaveFront.isRegularCurveAt_iff Sext 0 |>.mpr
      ⟨hSext_cd, by rw [hSext_d0]; exact smul_ne_zero hdΛext0_ne hchord⟩
  have hSext_punc : ∀ᶠ t in 𝓝[≠] 0, Sext t = nonFrontCSS γp γm ℓ θ ρm t := by
    filter_upwards [hΛext_punc] with t ht
    dsimp only [Sext, Λext]
    rw [nonFrontCSS_apply, ht]
  exact ⟨hw52, Λext, hΛext_cd, hΛext_punc, hΛext0_val, hdΛext0_val, hdΛext0_ne,
    hSext_reg, hSext0, hSext_punc, hSext_d0⟩

/-- **Theorem 6.4(ii)**: if `γ_+` is a `5/3`-cusp at `0` and
`ρ_{-,0} = 0`, then `E_{1/2}` is again a `5/3`-cusp at `0`. -/
theorem HasNonFrontPairAt.five_three_transfer_singular
    {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ}
    (hpair : HasNonFrontPairAt γp γm ℓ θ ρm)
    (h53 : WaveFront.IsCusp53At γp 0)
    (hρm0 : ρm (θ 0) = 0) :
    WaveFront.IsCusp53At (nonFrontWigner γp γm θ) 0 := by
  have hp := hasNonFrontPairAt_iff.mp hpair
  have hleg := hp.1
  obtain ⟨hℓ0, hdℓ0, hdθ0, hmul⟩ := hleg.isCusp53At_iff.mp h53
  have hℓ := (hasLegendreDataAt_iff.mp hleg).2.1
  have hθ := (hasLegendreDataAt_iff.mp hleg).2.2.1
  obtain ⟨hℓW0, hℓW1, hℓW2⟩ := nonFrontWignerSpeed_jets_of_vanish hℓ hθ hp.2.2.1 hℓ0 hdθ0
  rw [hpair.wigner_hasLegendreDataAt.isCusp53At_iff]
  refine ⟨hℓW0, ?_, hdθ0, ?_⟩
  · rw [hℓW1, hdℓ0, hρm0, zero_mul, sub_zero, mul_zero]
  · rw [hℓW2, hρm0, zero_mul, sub_zero, mul_assoc]
    exact mul_ne_zero (by norm_num) hmul

/-! ### Non-Vacuity Concrete Curve Witnesses -/

private noncomputable def frenetCurve (f g θ : ℝ → ℝ) (t : ℝ) : ℝ² :=
  f t • unitTangent (θ t) + g t • unitNormal (θ t)

private lemma contDiff_frenetCurve {f g θ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (frenetCurve f g θ) :=
  (hf.smul (contDiff_unitTangent.comp hθ)).add (hg.smul (contDiff_unitNormal.comp hθ))

private lemma hasLegendreDataAt_frenetCurve {f g θ ℓ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hθ : ContDiff ℝ ∞ θ) (hℓ : ContDiff ℝ ∞ ℓ)
    (horth : ∀ t, deriv g t + f t * deriv θ t = 0)
    (hspd : ∀ t, deriv f t - g t * deriv θ t = ℓ t) :
    HasLegendreDataAt (frenetCurve f g θ) ℓ θ 0 := by
  rw [hasLegendreDataAt_iff]
  refine ⟨(contDiff_frenetCurve hf hg hθ).contDiffAt, hℓ.contDiffAt, hθ.contDiffAt,
    Eventually.of_forall fun t ↦ ?_⟩
  have hft : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp)).differentiableAt.hasDerivAt
  have hgt : HasDerivAt g (deriv g t) t := (hg.differentiable (by simp)).differentiableAt.hasDerivAt
  have hθt := (hθ.differentiable (by simp)).differentiableAt (x := t)
  have ht := hft.fun_smul (hasDerivAt_unitTangent_comp hθt)
  have hn := hgt.fun_smul (hasDerivAt_unitNormal_comp hθt)
  have hfn : frenetCurve f g θ = fun s ↦ f s • unitTangent (θ s) + g s • unitNormal (θ s) := rfl
  rw [hfn]
  rw [(ht.fun_add hn).deriv, smul_smul, smul_smul, ← hspd t]
  have h0 : deriv g t = -(f t * deriv θ t) := eq_neg_of_add_eq_zero_left (horth t)
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0]
  ring

private noncomputable def circleMinusBranch (c u : ℝ) : ℝ² :=
  c • unitNormal u - WithLp.toLp 2 ![(0 : ℝ), c + 1]

private lemma hasNonFrontPairAt_circleMinusBranch {γp : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} (c : ℝ)
    (hleg : HasLegendreDataAt γp ℓ θ 0) :
    HasNonFrontPairAt γp (circleMinusBranch c) ℓ θ (fun _ ↦ c) := by
  rw [hasNonFrontPairAt_iff]
  refine ⟨hleg, ?_, contDiffAt_const, Eventually.of_forall fun u ↦ ?_⟩
  · exact ((contDiff_unitNormal.const_smul c).sub contDiff_const).contDiffAt
  · have hd : HasDerivAt (circleMinusBranch c) (-c • unitTangent u) u := by
      have hfn : circleMinusBranch c =
          fun v ↦ c • unitNormal v - WithLp.toLp 2 ![(0 : ℝ), c + 1] := rfl
      rw [hfn, neg_smul, ← smul_neg]
      exact ((hasDerivAt_unitNormal u).const_smul c).sub_const _
    exact hd.deriv

private lemma chord_circleMinusBranch {γp : ℝ → ℝ²} {θ : ℝ → ℝ} (c : ℝ)
    (hγp0 : γp 0 = 0) (hθ0 : θ 0 = 0) :
    nonFrontChord γp (circleMinusBranch c) θ 0 = WithLp.toLp 2 ![(0 : ℝ), 1] ∧
      nonFrontChord γp (circleMinusBranch c) θ 0 ≠ 0 ∧
      det2 (nonFrontChord γp (circleMinusBranch c) θ 0) (unitTangent (θ 0)) ≠ 0 := by
  have hc : nonFrontChord γp (circleMinusBranch c) θ 0 = WithLp.toLp 2 ![(0 : ℝ), 1] := by
    rw [nonFrontChord_apply, hγp0, hθ0]
    ext i; fin_cases i <;> simp [circleMinusBranch]
  refine ⟨hc, ?_, ?_⟩
  · intro h0
    have h1 : (nonFrontChord γp (circleMinusBranch c) θ 0) 1 = (0 : ℝ²) 1 :=
      congrArg (fun v : ℝ² ↦ v 1) h0
    rw [hc] at h1
    simp at h1
  · rw [hc, hθ0]; simp [det2_apply]

private lemma fiveTwoBiasExample_hasLegendreDataAt :
    let θ : ℝ → ℝ := fun t ↦ t ^ 2
    let ℓ : ℝ → ℝ := fun t ↦ t + (1 / 2) * t ^ 2 + (1 / 2) * t ^ 5 + (2 / 15) * t ^ 6
    let γp := frenetCurve (fun t ↦ (1 / 2) * t ^ 2 + (1 / 6) * t ^ 3)
      (fun t ↦ -(1 / 4) * t ^ 4 - (1 / 15) * t ^ 5) θ
    HasLegendreDataAt γp ℓ θ 0 ∧ WaveFront.IsCusp52At γp 0 ∧
      γp 0 = 0 ∧ deriv ℓ 0 = 1 ∧ iteratedDeriv 2 θ 0 = 2 := by
  let f : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 2 + (1 / 6) * t ^ 3
  let g : ℝ → ℝ := fun t ↦ -(1 / 4) * t ^ 4 - (1 / 15) * t ^ 5
  let θ : ℝ → ℝ := fun t ↦ t ^ 2
  let ℓ : ℝ → ℝ := fun t ↦ t + (1 / 2) * t ^ 2 + (1 / 2) * t ^ 5 + (2 / 15) * t ^ 6
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hg : ContDiff ℝ ∞ g := by fun_prop
  have hθ : ContDiff ℝ ∞ θ := by fun_prop
  have hℓ : ContDiff ℝ ∞ ℓ := by fun_prop
  have hd_f (t : ℝ) : deriv f t = t + (1 / 2) * t ^ 2 := by
    have hd : HasDerivAt f (t + (1 / 2) * t ^ 2) t := by
      have h1 := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).fun_add
        ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))
      convert h1 using 1; ring
    exact hd.deriv
  have hd_g (t : ℝ) : deriv g t = -t ^ 3 - (1 / 3) * t ^ 4 := by
    have hd : HasDerivAt g (-t ^ 3 - (1 / 3) * t ^ 4) t := by
      have h1 := ((hasDerivAt_pow 4 t).const_mul (-(1 / 4 : ℝ))).fun_sub
        ((hasDerivAt_pow 5 t).const_mul (1 / 15 : ℝ))
      convert h1 using 1; ring
    exact hd.deriv
  have hd_θ (t : ℝ) : deriv θ t = 2 * t := by simp [θ]
  have hleg := hasLegendreDataAt_frenetCurve hf hg hθ hℓ
    (fun t ↦ by rw [hd_g, hd_θ]; dsimp only [f]; ring)
    (fun t ↦ by rw [hd_f, hd_θ]; dsimp only [g, ℓ]; ring)
  have hℓ0 : ℓ 0 = 0 := by simp [ℓ]
  have hdℓ : deriv ℓ = fun t ↦ 1 + t + (5 / 2) * t ^ 4 + (4 / 5) * t ^ 5 := by
    funext t
    have hd : HasDerivAt ℓ (1 + t + (5 / 2) * t ^ 4 + (4 / 5) * t ^ 5) t := by
      have h1 := (((hasDerivAt_id' t).fun_add ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).fun_add
        ((hasDerivAt_pow 5 t).const_mul (1 / 2 : ℝ))).fun_add
        ((hasDerivAt_pow 6 t).const_mul (2 / 15 : ℝ))
      convert h1 using 1; ring
    exact hd.deriv
  have hdℓ0 : deriv ℓ 0 = 1 := by simp [hdℓ]
  have hddℓ0 : iteratedDeriv 2 ℓ 0 = 1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdℓ]
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + t + (5 / 2) * t ^ 4 + (4 / 5) * t ^ 5) 1 0 := by
      simpa using (((hasDerivAt_const 0 (1 : ℝ)).fun_add (hasDerivAt_id 0)).fun_add
        ((hasDerivAt_pow 4 (0 : ℝ)).const_mul (5 / 2 : ℝ))).fun_add
        ((hasDerivAt_pow 5 (0 : ℝ)).const_mul (4 / 5 : ℝ))
    exact hd.deriv
  have hdθ_fun : deriv θ = fun t ↦ 2 * t := funext hd_θ
  have hdθ0 : deriv θ 0 = 0 := by simp [hd_θ]
  have hddθ : iteratedDeriv 2 θ = fun _ ↦ (2 : ℝ) := by
    funext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdθ_fun]
    simp
  have hddθ0 : iteratedDeriv 2 θ 0 = 2 := by simp [hddθ]
  have hdddθ0 : iteratedDeriv 3 θ 0 = 0 := by
    rw [iteratedDeriv_succ (n := 2), hddθ]; simp
  have h52 : WaveFront.IsCusp52At (frenetCurve f g θ) 0 := by
    rw [hleg.isCusp52At_iff]
    refine ⟨hℓ0, hdθ0, by rw [hdℓ0]; norm_num, ?_⟩
    rw [hdℓ0, hdddθ0, hddℓ0, hddθ0]; norm_num
  have h0 : frenetCurve f g θ 0 = 0 := by simp [frenetCurve, f, g]
  exact ⟨hleg, h52, h0, hdℓ0, hddθ0⟩

/-- Concrete non-vacuity witnesses realizing all four `5/2`-cusp regimes in Theorem 6.2 and
Remark 6.3: non-resonant, Wigner-resonant (`5/3` Wigner caustic), CSS-resonant (limit at infinity
in the chord direction), and zero-bias. -/
theorem exists_nonFront_five_two_witnesses :
    (∃ (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ),
      HasNonFrontPairAt γp γm ℓ θ ρm ∧ WaveFront.IsCusp52At γp 0 ∧
      nonFrontChord γp γm θ 0 ≠ 0 ∧ det2 (nonFrontChord γp γm θ 0) (unitTangent (θ 0)) ≠ 0 ∧
      ρm (θ 0) ≠ 0 ∧ deriv ℓ 0 - ρm (θ 0) * iteratedDeriv 2 θ 0 ≠ 0 ∧
      deriv ℓ 0 + ρm (θ 0) * iteratedDeriv 2 θ 0 ≠ 0 ∧ cusp52Bias ℓ θ ≠ 0) ∧
    (∃ (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ),
      HasNonFrontPairAt γp γm ℓ θ ρm ∧ WaveFront.IsCusp52At γp 0 ∧
      nonFrontChord γp γm θ 0 ≠ 0 ∧ det2 (nonFrontChord γp γm θ 0) (unitTangent (θ 0)) ≠ 0 ∧
      ρm (θ 0) = wignerResonantRadius ℓ θ ∧ deriv ℓ 0 - ρm (θ 0) * iteratedDeriv 2 θ 0 = 0) ∧
    (∃ (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ),
      HasNonFrontPairAt γp γm ℓ θ ρm ∧ WaveFront.IsCusp52At γp 0 ∧
      nonFrontChord γp γm θ 0 ≠ 0 ∧ det2 (nonFrontChord γp γm θ 0) (unitTangent (θ 0)) ≠ 0 ∧
      ρm (θ 0) ≠ 0 ∧ ρm (θ 0) = cssResonantRadius ℓ θ ∧
      deriv ℓ 0 + ρm (θ 0) * iteratedDeriv 2 θ 0 = 0) ∧
    (∃ (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ),
      HasNonFrontPairAt γp γm ℓ θ ρm ∧ WaveFront.IsCusp52At γp 0 ∧
      nonFrontChord γp γm θ 0 ≠ 0 ∧ det2 (nonFrontChord γp γm θ 0) (unitTangent (θ 0)) ≠ 0 ∧
      ρm (θ 0) ≠ 0 ∧ cusp52Bias ℓ θ = 0) := by
  obtain ⟨hleg, h52, hγp0, hdℓ0, hddθ0⟩ := fiveTwoBiasExample_hasLegendreDataAt
  have hbias_ne : cusp52Bias
      (fun t ↦ t + (1 / 2) * t ^ 2 + (1 / 2) * t ^ 5 + (2 / 15) * t ^ 6)
      (fun t ↦ t ^ 2) ≠ 0 := by
    rw [cusp52Bias_def, hdℓ0, hddθ0]; norm_num
  have hc1 := chord_circleMinusBranch (θ := fun t ↦ t ^ 2) 1 hγp0 (by simp)
  have hch := chord_circleMinusBranch (θ := fun t ↦ t ^ 2) (1 / 2) hγp0 (by simp)
  have hcm := chord_circleMinusBranch (θ := fun t ↦ t ^ 2) (-(1 / 2)) hγp0 (by simp)
  refine ⟨⟨_, circleMinusBranch 1, _, _, fun _ ↦ 1,
    hasNonFrontPairAt_circleMinusBranch 1 hleg, h52, hc1.2.1, hc1.2.2, one_ne_zero,
    by rw [hdℓ0, hddθ0]; norm_num, by rw [hdℓ0, hddθ0]; norm_num, hbias_ne⟩,
    ⟨_, circleMinusBranch (1 / 2), _, _, fun _ ↦ 1 / 2,
      hasNonFrontPairAt_circleMinusBranch (1 / 2) hleg, h52, hch.2.1, hch.2.2,
      by rw [wignerResonantRadius_def, hdℓ0, hddθ0],
      by rw [hdℓ0, hddθ0]; norm_num⟩,
    ⟨_, circleMinusBranch (-(1 / 2)), _, _, fun _ ↦ -(1 / 2),
      hasNonFrontPairAt_circleMinusBranch (-(1 / 2)) hleg, h52, hcm.2.1, hcm.2.2,
      by norm_num, by rw [cssResonantRadius_def, hdℓ0, hddθ0],
      by rw [hdℓ0, hddθ0]; norm_num⟩, ?_⟩
  let f : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 2
  let g : ℝ → ℝ := fun t ↦ -(3 / 10) * t ^ 5
  let θ : ℝ → ℝ := fun t ↦ t ^ 3
  let ℓ : ℝ → ℝ := fun t ↦ t + (9 / 10) * t ^ 7
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hg : ContDiff ℝ ∞ g := by fun_prop
  have hθ : ContDiff ℝ ∞ θ := by fun_prop
  have hℓ : ContDiff ℝ ∞ ℓ := by fun_prop
  have hd_f (t : ℝ) : deriv f t = t := by simp [f]
  have hd_g (t : ℝ) : deriv g t = -(3 / 2) * t ^ 4 := by
    have hd : HasDerivAt g (-(3 / 2) * t ^ 4) t := by
      convert (hasDerivAt_pow 5 t).const_mul (-(3 / 10 : ℝ)) using 1; ring
    exact hd.deriv
  have hd_θ (t : ℝ) : deriv θ t = 3 * t ^ 2 := by simp [θ]
  have hleg0 := hasLegendreDataAt_frenetCurve hf hg hθ hℓ
    (fun t ↦ by rw [hd_g, hd_θ]; dsimp only [f]; ring)
    (fun t ↦ by rw [hd_f, hd_θ]; dsimp only [g, ℓ]; ring)
  have hdℓ : deriv ℓ = fun t ↦ 1 + (63 / 10) * t ^ 6 := by
    funext t
    have hd : HasDerivAt ℓ (1 + (63 / 10) * t ^ 6) t := by
      convert (hasDerivAt_id' t).fun_add ((hasDerivAt_pow 7 t).const_mul (9 / 10 : ℝ)) using 1
      ring
    exact hd.deriv
  have hdℓ0' : deriv ℓ 0 = 1 := by simp [hdℓ]
  have hdθ' : deriv θ = fun t ↦ 3 * t ^ 2 := funext hd_θ
  have hdθ0' : deriv θ 0 = 0 := by simp [hd_θ]
  have hddθ : iteratedDeriv 2 θ = fun t ↦ 6 * t := by
    funext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdθ']
    simp; ring
  have hddθ0' : iteratedDeriv 2 θ 0 = 0 := by simp [hddθ]
  have hdddθ0' : iteratedDeriv 3 θ 0 = 6 := by
    rw [iteratedDeriv_succ (n := 2), hddθ]
    simp
  have h52' : WaveFront.IsCusp52At (frenetCurve f g θ) 0 := by
    rw [hleg0.isCusp52At_iff]
    refine ⟨by simp [ℓ], hdθ0', by rw [hdℓ0']; norm_num, ?_⟩
    rw [hdℓ0', hdddθ0', hddθ0']; norm_num
  have hc0 := chord_circleMinusBranch (γp := frenetCurve f g θ) (θ := θ) 1
    (by simp [frenetCurve, f, g]) (by simp [θ])
  exact ⟨_, circleMinusBranch 1, ℓ, θ, fun _ ↦ 1, hasNonFrontPairAt_circleMinusBranch 1 hleg0,
    h52', hc0.2.1, hc0.2.2, one_ne_zero, by rw [cusp52Bias_def, hddθ0']; simp⟩

/-- Concrete non-vacuity witnesses realizing both regimes of Theorem 6.4 for a `5/3`-cusp:
regular (`ρ_{-,0} ≠ 0`, `5/2`-cusp Wigner caustic and regular CSS) and singular (`ρ_{-,0} = 0`,
`5/3`-cusp Wigner caustic). -/
theorem exists_nonFront_five_three_witnesses :
    (∃ (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ),
      HasNonFrontPairAt γp γm ℓ θ ρm ∧ WaveFront.IsCusp53At γp 0 ∧
      nonFrontChord γp γm θ 0 ≠ 0 ∧ det2 (nonFrontChord γp γm θ 0) (unitTangent (θ 0)) ≠ 0 ∧
      ρm (θ 0) ≠ 0) ∧
    (∃ (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ),
      HasNonFrontPairAt γp γm ℓ θ ρm ∧ WaveFront.IsCusp53At γp 0 ∧
      nonFrontChord γp γm θ 0 ≠ 0 ∧ det2 (nonFrontChord γp γm θ 0) (unitTangent (θ 0)) ≠ 0 ∧
      ρm (θ 0) = 0) := by
  let f : ℝ → ℝ := fun t ↦ (1 / 6) * t ^ 3
  let g : ℝ → ℝ := fun t ↦ -(1 / 15) * t ^ 5
  let θ : ℝ → ℝ := fun t ↦ t ^ 2
  let ℓ : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 2 + (2 / 15) * t ^ 6
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hg : ContDiff ℝ ∞ g := by fun_prop
  have hθ : ContDiff ℝ ∞ θ := by fun_prop
  have hℓ : ContDiff ℝ ∞ ℓ := by fun_prop
  have hd_f (t : ℝ) : deriv f t = (1 / 2) * t ^ 2 := by
    have hd : HasDerivAt f ((1 / 2) * t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ) using 1; ring
    exact hd.deriv
  have hd_g (t : ℝ) : deriv g t = -(1 / 3) * t ^ 4 := by
    have hd : HasDerivAt g (-(1 / 3) * t ^ 4) t := by
      convert (hasDerivAt_pow 5 t).const_mul (-(1 / 15 : ℝ)) using 1; ring
    exact hd.deriv
  have hd_θ (t : ℝ) : deriv θ t = 2 * t := by simp [θ]
  have hleg := hasLegendreDataAt_frenetCurve hf hg hθ hℓ
    (fun t ↦ by rw [hd_g, hd_θ]; dsimp only [f]; ring)
    (fun t ↦ by rw [hd_f, hd_θ]; dsimp only [g, ℓ]; ring)
  have hdℓ : deriv ℓ = fun t ↦ t + (4 / 5) * t ^ 5 := by
    funext t
    have hd : HasDerivAt ℓ (t + (4 / 5) * t ^ 5) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).fun_add
        ((hasDerivAt_pow 6 t).const_mul (2 / 15 : ℝ)) using 1
      ring
    exact hd.deriv
  have hddℓ0 : iteratedDeriv 2 ℓ 0 = 1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdℓ]
    simpa using ((hasDerivAt_id (0 : ℝ)).fun_add
      ((hasDerivAt_pow 5 (0 : ℝ)).const_mul (4 / 5 : ℝ))).deriv
  have hdθ' : deriv θ = fun t ↦ 2 * t := funext hd_θ
  have hddθ0 : iteratedDeriv 2 θ 0 = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdθ']
    simp
  have h53 : WaveFront.IsCusp53At (frenetCurve f g θ) 0 := by
    rw [hleg.isCusp53At_iff]
    refine ⟨by simp [ℓ], by simp [hdℓ], by simp [hd_θ], ?_⟩
    rw [hddℓ0, hddθ0]; norm_num
  have h0 : frenetCurve f g θ 0 = 0 := by simp [frenetCurve, f, g]
  have hc1 := chord_circleMinusBranch (θ := θ) 1 h0 (by simp [θ])
  have hc0 := chord_circleMinusBranch (θ := θ) 0 h0 (by simp [θ])
  exact ⟨⟨_, circleMinusBranch 1, ℓ, θ, fun _ ↦ 1, hasNonFrontPairAt_circleMinusBranch 1 hleg,
      h53, hc1.2.1, hc1.2.2, one_ne_zero⟩,
    ⟨_, circleMinusBranch 0, ℓ, θ, fun _ ↦ 0, hasNonFrontPairAt_circleMinusBranch 0 hleg,
      h53, hc0.2.1, hc0.2.2, rfl⟩⟩

end Papers.arxiv_2609_14653
