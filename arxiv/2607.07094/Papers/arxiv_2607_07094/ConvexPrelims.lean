module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomei Sun, Anqiang Zhu, "A note on the
   first variation of the total mass", arXiv:2607.07094, https://arxiv.org/abs/2607.07094.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07094.Defs

import PaperLib.Optimization.FirstOrder.BregmanMirror.RelativeSmooth
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Convex Analysis and $L_p$ Asplund Regularity Preliminaries

Formalization of the Section 2 convex-analytic, Legendre-duality, and $L_p$ Asplund regularity
lemmas from Sun and Zhu's note on the first variation of log-concave total mass:
linear lower growth and conjugate properness, $L_p$ radial path
properties and dual representation, monotonicity of $\varphi_t$ and $f_t = e^{-\varphi_t}$,
Legendre-type duality, closure of
$\mathscr{L}_0'$ under conjugation, regularity of $\varphi_t$, and the radial lower bound for
admissible $p$-perturbations
(`\eqref{eq:convexlowbd}`). Proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- `A_note_on_first_variation_of_logconcave_mass.tex`
  (`arXiv:2607.07094`): Section 2 (`\label{lem:monotone}`, `\eqref{eq:convexlowbd}`).

## Formalization Notes

- In Lemma 2.6, the source states that for any $u \in \mathscr{L}$,
  its conjugate $u^*$ is proper and bounded below everywhere on $\mathbb{R}^n$. In extended-real
  convex analysis, properness means $u^*(y) > -\infty$ everywhere (`≠ ⊥`) and $\mathrm{dom}(u^*)
  \neq \emptyset$; uniform lower boundedness $\inf_{y \in \mathbb{R}^n} u^*(y) > -\infty$ holds
  whenever $0 \in \mathrm{dom}(u)$ (in particular for all $u \in \mathscr{L}_0$), whereas for
  $u = \iota_{\{x_0\}} \in \mathscr{L}$ with $x_0 \neq 0$ one has $u^*(y) = \langle x_0, y \rangle$.
  Both statements are formalized faithfully below.
-/

public section

open Filter MeasureTheory Metric Set Topology
open PaperLib
open Optimization (legendreConj)
open TauCeti (fenchelConjugate)
open VariationalAnalysis (InGamma0 IsCoercive IsLegendre IsSupercoercive)
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2607_07094

/-! ### Private Helpers -/
section PrivateHelpers
private lemma innerₗ_flip_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (innerₗ E).flip = innerₗ E := by
  ext x y; simp [innerₗ_apply_apply]

private lemma innerₗ_surjective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ℓ : E →L[ℝ] ℝ) : ∃ y : E, ∀ x : E, innerₗ E x y = ℓ x := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, fun x ↦ ?_⟩
  rw [innerₗ_apply_apply, real_inner_comm]
  exact congrArg (fun f : StrongDual ℝ E ↦ f x) ((InnerProductSpace.toDual ℝ E).apply_symm_apply ℓ)

private lemma fenchelConjugate_biconjugate_eq_of_inGamma0 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal} (hf : InGamma0 f) :
    fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) f) = f := by
  simpa [innerₗ_flip_eq] using TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := innerₗ E)
    innerₗ_surjective hf.convex_epigraph hf.lowerSemicontinuous hf.ne_bot

private lemma bddBelow_on_closedBall_of_inClassC_aux :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n → ∀ {u : E → EReal}, InClassC u → ∀ R : ℝ,
        ∃ m : ℝ, ∀ x ∈ Metric.closedBall (0 : E) R, (m : EReal) ≤ u x
  | 0, E, _, _, _, hfin, u, hu, _ => by
    have : Subsingleton E := Module.finrank_zero_iff.mp hfin
    obtain ⟨x₀, hx₀⟩ := hu.2.2
    exact ⟨(u x₀).toReal, fun x _ ↦ by
      rw [Subsingleton.elim x x₀, EReal.coe_toReal hx₀ (hu.2.1 x₀)]⟩
  | n + 1, E, _, _, _, hfin, u, hu, R => by
    set D : Set E := {x : E | u x ≠ ⊤}
    have hD_conv : Convex ℝ D := TauCeti.convex_setOf_ne_top hu.1
    obtain ⟨x₀, hx₀⟩ := hu.2.2
    by_cases hint : (interior D).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hint
      obtain ⟨r, hr_pos, hball_sub⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz₀)
      obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn
        ((TauCeti.convexOn_toReal hu.1 hu.2.1).continuousOn_interior.mono hball_sub)
      set L : ℝ := max R 0 + ‖z₀‖ + 1
      have hL_pos : 0 < L := by have := le_max_right R 0; have := norm_nonneg z₀; linarith
      set θ : ℝ := r / L; have hθ_pos : 0 < θ := div_pos hr_pos hL_pos
      set a : ℝ := θ / (1 + θ); set b : ℝ := 1 / (1 + θ)
      have ha_pos : 0 < a := div_pos hθ_pos (by linarith)
      have hb_pos : 0 < b := one_div_pos.mpr (by linarith)
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp; ring
      have hM_bound : ∀ z ∈ Metric.closedBall z₀ r, (u z).toReal ≤ M :=
        fun z hz ↦ (abs_le.mp (Real.norm_eq_abs _ ▸ hM z hz)).2
      refine ⟨((u z₀).toReal - b * M) / a, fun x hx ↦ ?_⟩
      rcases eq_or_ne (u x) ⊤ with htop | hx_ne_top
      · rw [htop]; exact le_top
      · set z : E := z₀ - θ • (x - z₀)
        have hz_ball : z ∈ Metric.closedBall z₀ r := by
          rw [Metric.mem_closedBall, dist_eq_norm,
            show z - z₀ = (-θ) • (x - z₀) by simp [z, neg_smul],
            norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr hθ_pos.le), neg_neg]
          have hxR : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hx).trans (le_max_left R 0)
          have hxz : ‖x - z₀‖ ≤ L := by have := norm_sub_le x z₀; dsimp only [L]; linarith
          calc θ * ‖x - z₀‖ ≤ θ * L := mul_le_mul_of_nonneg_left hxz hθ_pos.le
            _ = r := div_mul_cancel₀ r hL_pos.ne'
        have hz_ne_top : u z ≠ ⊤ := interior_subset (hball_sub hz_ball)
        have hcomb : a • x + b • z = z₀ := by
          dsimp only [a, b, z]; have h1 : (1 + θ) ≠ 0 := by linarith
          have hcoeff : 1 / (1 + θ) + θ / (1 + θ) = 1 := by field_simp
          calc (θ / (1 + θ)) • x + (1 / (1 + θ)) • (z₀ - θ • (x - z₀))
              = (1 / (1 + θ) + θ / (1 + θ)) • z₀ := by module
            _ = z₀ := by rw [hcoeff, one_smul]
        have hconv_pt := (TauCeti.convexOn_toReal hu.1 hu.2.1).2 hx_ne_top hz_ne_top
          ha_pos.le hb_pos.le hab
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv_pt
        rw [← EReal.coe_toReal hx_ne_top (hu.2.1 x), EReal.coe_le_coe_iff, div_le_iff₀ ha_pos]
        have := hM_bound z hz_ball; nlinarith
    · have hnot_top : affineSpan ℝ D ≠ ⊤ := fun htop ↦
        hint (hD_conv.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
      set A : AffineSubspace ℝ E := affineSpan ℝ D
      have hx₀_mem_A : x₀ ∈ A := subset_affineSpan ℝ D hx₀
      have hdir_ne_top : A.direction ≠ ⊤ := fun htop ↦
        hnot_top ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x₀, hx₀_mem_A⟩).mp htop)
      have hdir_lt : Module.finrank ℝ A.direction < n + 1 :=
        hfin ▸ Submodule.finrank_lt hdir_ne_top
      set u' : A.direction → EReal := fun v ↦ u (x₀ + (v : E))
      have hu'_epi : Convex ℝ {p : A.direction × ℝ | u' p.1 ≤ p.2} := by
        intro p₁ hp₁ p₂ hp₂ a b ha hb hab
        have hcomb := hu.1 (hp₁ : (x₀ + (p₁.1 : E), p₁.2) ∈ _)
          (hp₂ : (x₀ + (p₂.1 : E), p₂.2) ∈ _) ha hb hab
        have heq : a • (x₀ + (p₁.1 : E)) + b • (x₀ + (p₂.1 : E)) =
            x₀ + ((a • p₁.1 + b • p₂.1 : A.direction) : E) := by
          calc a • (x₀ + (p₁.1 : E)) + b • (x₀ + (p₂.1 : E))
              = (a + b) • x₀ + (a • (p₁.1 : E) + b • (p₂.1 : E)) := by module
            _ = x₀ + ((a • p₁.1 + b • p₂.1 : A.direction) : E) := by rw [hab, one_smul]; rfl
        have hcomb' : u (a • (x₀ + (p₁.1 : E)) + b • (x₀ + (p₂.1 : E))) ≤
            ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) := by simpa [smul_eq_mul] using hcomb
        change u (x₀ + ((a • p₁.1 + b • p₂.1 : A.direction) : E)) ≤
          ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
        rwa [← heq]
      obtain ⟨m, hm⟩ := bddBelow_on_closedBall_of_inClassC_aux (Module.finrank ℝ A.direction) rfl
        ⟨hu'_epi, fun v ↦ hu.2.1 _, ⟨0, by simpa [u'] using hx₀⟩⟩ (max R 0 + ‖x₀‖)
      refine ⟨m, fun x hx ↦ ?_⟩
      rcases eq_or_ne (u x) ⊤ with htop | hx_ne_top
      · rw [htop]; exact le_top
      · set v : A.direction := ⟨x - x₀,
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hx_ne_top) hx₀_mem_A⟩
        have hv_ball : v ∈ Metric.closedBall (0 : A.direction) (max R 0 + ‖x₀‖) := by
          rw [mem_closedBall_zero_iff]; change ‖x - x₀‖ ≤ max R 0 + ‖x₀‖
          have hxR : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hx).trans (le_max_left R 0)
          linarith [norm_sub_le x x₀]
        have hv := hm v hv_ball
        dsimp only [u'] at hv; rwa [add_sub_cancel x₀ x] at hv
termination_by n => n
decreasing_by exact hdir_lt

private lemma exists_linear_growth_of_inClassL {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {u : E → EReal} (hu : InClassL u) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∀ x : E, ((a * ‖x‖ + b : ℝ) : EReal) ≤ u x := by
  obtain ⟨x₀, hx₀⟩ := hu.1.2.2; set c₀ : ℝ := (u x₀).toReal
  obtain ⟨R₀, hR₀⟩ := (VariationalAnalysis.isCoercive_iff_forall_exists.mp hu.2) (c₀ + 1)
  set R : ℝ := max R₀ (‖x₀‖ + 1)
  have hx₀_lt_R : ‖x₀‖ < R := lt_of_lt_of_le (lt_add_one ‖x₀‖) (le_max_right R₀ (‖x₀‖ + 1))
  obtain ⟨m₀, hm₀⟩ := bddBelow_on_closedBall_of_inClassC_aux (Module.finrank ℝ E) rfl hu.1 R
  set a : ℝ := 1 / (R + ‖x₀‖); have ha_pos : 0 < a := by positivity
  set b : ℝ := min (m₀ - a * R) c₀
  refine ⟨a, ha_pos, b, fun x ↦ ?_⟩
  rcases eq_or_ne (u x) ⊤ with htop | hx_ne_top
  · rw [htop]; exact le_top
  · by_cases hxR : ‖x‖ ≤ R
    · have hmx := hm₀ x (mem_closedBall_zero_iff.mpr hxR)
      rw [← EReal.coe_toReal hx_ne_top (hu.1.2.1 x), EReal.coe_le_coe_iff] at hmx ⊢
      linarith [min_le_left (m₀ - a * R) c₀, mul_le_mul_of_nonneg_left hxR ha_pos.le]
    · push Not at hxR
      have hcont : ContinuousOn (fun t : ℝ ↦ ‖(1 - t) • x₀ + t • x‖) (Set.Icc 0 1) :=
        Continuous.continuousOn (by fun_prop)
      obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc zero_le_one hcont
        ⟨by simpa using hx₀_lt_R.le, by simpa using hxR.le⟩
      have ht_pos : 0 < t := ht_mem.1.lt_of_ne' fun h0 ↦ by simp [h0] at ht_eq; linarith
      set z : E := (1 - t) • x₀ + t • x
      have hz_norm : ‖z‖ = R := ht_eq
      have hz_ge : ((c₀ + 1 : ℝ) : EReal) ≤ u z :=
        hR₀ z (hz_norm.symm ▸ le_max_left R₀ (‖x₀‖ + 1))
      have hconv_epi : u z ≤ (((1 - t) * c₀ + t * (u x).toReal : ℝ) : EReal) :=
        hu.1.1 (x := (x₀, c₀)) (y := (x, (u x).toReal))
          (by simp [c₀, EReal.coe_toReal hx₀ (hu.1.2.1 x₀)])
          (by simp [EReal.coe_toReal hx_ne_top (hu.1.2.1 x)])
          (sub_nonneg.mpr ht_mem.2) ht_mem.1 (sub_add_cancel 1 t)
      have hz_ne_top : u z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv_epi
      have hconv' : (u z).toReal ≤ (1 - t) * c₀ + t * (u x).toReal := by
        rwa [← EReal.coe_toReal hz_ne_top (hu.1.2.1 z), EReal.coe_le_coe_iff] at hconv_epi
      rw [← EReal.coe_toReal hz_ne_top (hu.1.2.1 z), EReal.coe_le_coe_iff] at hz_ge
      have htx_le : ‖x‖ * t ≤ R + ‖x₀‖ := by
        have htri : ‖t • x‖ ≤ ‖z‖ + ‖(1 - t) • x₀‖ := by
          simpa [z] using norm_add_le z (-((1 - t) • x₀))
        rw [hz_norm, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_mem.2),
          Real.norm_of_nonneg ht_pos.le] at htri
        nlinarith [norm_nonneg x₀, mul_comm t ‖x‖]
      have ha_bound : a * ‖x‖ ≤ 1 / t := by
        dsimp only [a]; rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) ht_pos,
          one_mul]; exact htx_le
      rw [← EReal.coe_toReal hx_ne_top (hu.1.2.1 x), EReal.coe_le_coe_iff]
      have hdiv_le : 1 / t ≤ (u x).toReal - c₀ := (div_le_iff₀ ht_pos).mpr (by linarith)
      linarith [min_le_right (m₀ - a * R) c₀]

private lemma unit_sphere_quad_form_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : E →L[ℝ] E) (hP : ∀ v : E, v ≠ 0 → 0 < ⟪P v, v⟫_ℝ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ v : E, μ₀ * ‖v‖ ^ 2 ≤ ⟪v, P v⟫_ℝ := by
  by_cases hnt : Nontrivial E
  · obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one)
      (Continuous.inner (𝕜 := ℝ) continuous_id P.continuous).continuousOn
    refine ⟨⟪v₀, P v₀⟫_ℝ,
      by rw [real_inner_comm]; exact hP v₀ (fun h0 ↦ by simp [h0] at hv₀_mem), fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set w : E := ‖v‖⁻¹ • v
      have hw_mem : w ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
          inv_mul_cancel₀ hvn.ne']
      have hscale : ⟪v, P v⟫_ℝ = ‖v‖ ^ 2 * ⟪w, P w⟫_ℝ := by
        conv_lhs => rw [show v = ‖v‖ • w by simp [w, smul_smul, mul_inv_cancel₀ hvn.ne']]
        simp only [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hscale, mul_comm _ (‖v‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hv₀_min hw_mem) (sq_nonneg _)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, zero_lt_one, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩

private lemma hasDerivAt_second_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {y w : E} (hf : ContDiffAt ℝ 2 f y) :
    ∃ f₁ : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r ↦ f (y + r • w)) (f₁ s) s) ∧
      HasDerivAt f₁ (⟪TauCeti.hessianOperator f y w, w⟫_ℝ) 0 := by
  let γ : ℝ → E := fun s ↦ y + s • w
  have hγ : ∀ s : ℝ, HasDerivAt γ w s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).smul_const w).const_add y
  have hf_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (γ s) :=
    ((hγ 0).continuousAt).eventually (by simpa [γ] using hf.eventually (by decide))
  refine ⟨fun s ↦ ⟪gradient f (γ s), w⟫_ℝ, ?_, ?_⟩
  · filter_upwards [hf_ev] with s hs
    have hcomp := (hs.differentiableAt (by decide)).hasGradientAt.hasFDerivAt.comp_hasDerivAt s
      (hγ s)
    rw [InnerProductSpace.toDual_apply_apply] at hcomp; exact hcomp
  · have hgrad_deriv : HasDerivAt (fun s ↦ gradient f (γ s))
        (TauCeti.hessianOperator f y w) 0 := by
      have h1 := ((by simp [γ] : γ 0 = y).symm ▸ hf).hasDerivAt_gradient_comp (hγ 0)
      simpa [γ] using h1
    simpa using hgrad_deriv.inner ℝ (hasDerivAt_const 0 w)

private lemma inGamma0_coe_of_differentiable_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} (hdiff : ∀ x : E, DifferentiableAt ℝ φ x)
    (hconv : ConvexOn ℝ Set.univ φ) : InGamma0 (fun x : E ↦ (φ x : EReal)) := by
  refine ⟨⟨fun x ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    (EReal.continuous_coe_iff.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (hdiff x).continuousAt)).lowerSemicontinuous, ?_⟩
  rw [show {p : E × ℝ | ((φ p.1 : EReal) ≤ p.2)} =
      {p : E × ℝ | p.1 ∈ Set.univ ∧ φ p.1 ≤ p.2} by ext p; simp [EReal.coe_le_coe_iff]]
  exact hconv.convex_epigraph

private lemma subdifferential_coe_eq_singleton_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (hdiff : ∀ x : E, DifferentiableAt ℝ φ x) (x : E) :
    TauCeti.subdifferential (innerₗ E) (fun z : E ↦ (φ z : EReal)) x = {gradient φ x} := by
  have hepi : Convex ℝ {p : E × ℝ | ((φ p.1 : EReal) ≤ p.2)} := by
    rw [show {p : E × ℝ | ((φ p.1 : EReal) ≤ p.2)} =
        {p : E × ℝ | p.1 ∈ Set.univ ∧ φ p.1 ≤ p.2} by ext p; simp [EReal.coe_le_coe_iff]]
    exact hconv.convex_epigraph
  ext g; rw [mem_singleton_iff]
  exact ⟨fun hg ↦ (TauCeti.gradient_toReal_eq_of_mem_subdifferential hg
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) (hdiff x)).symm,
    fun hg ↦ hg ▸ TauCeti.gradient_toReal_mem_subdifferential hepi (fun _ ↦ EReal.coe_ne_bot _)
      (EReal.coe_ne_top _) (hdiff x)⟩

end PrivateHelpers

/-! ### 1. Linear Lower Growth in $\mathscr{L}$ -/

section LinearLowerBound

/-- **Lemma 2.6**: Every $u \in \mathscr{L}$ admits a global linear
lower bound $u(x) \ge a \|x\| + b$ with $a > 0$, and its Fenchel conjugate $u^*$ is proper
($u^*(y) \neq \bot$ everywhere and $u^*(y) \neq \top$ on a neighborhood of $0$). -/
theorem exists_linear_lower_bound_of_inClassL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u : E → EReal} (hu : InClassL u) :
    (∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∀ x : E, ((a * ‖x‖ + b : ℝ) : EReal) ≤ u x) ∧
      (∀ y : E, fenchelConjugate (innerₗ E) u y ≠ ⊥) ∧
      (∃ y : E, fenchelConjugate (innerₗ E) u y ≠ ⊤) := by
  obtain ⟨a, ha, b, hab⟩ := exists_linear_growth_of_inClassL hu
  obtain ⟨x₀, hx₀⟩ := hu.1.2.2
  refine ⟨⟨a, ha, b, hab⟩, fun y ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ E) hx₀ y, ⟨0, ?_⟩⟩
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (-b))
    (TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_)
  rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub]
  have h1 := hab x
  rcases eq_or_ne (u x) ⊤ with htop | hfin
  · rw [htop]; simp
  · rw [← EReal.coe_toReal hfin (hu.1.2.1 x), EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_toReal hfin (hu.1.2.1 x), ← EReal.coe_neg, EReal.coe_le_coe_iff]
    linarith [mul_nonneg ha.le (norm_nonneg x)]

/-- Whenever $u \in \mathscr{L}$ is finite at $0$, its Fenchel conjugate $u^*$ is uniformly
bounded below everywhere on $E$. -/
theorem exists_bddBelow_fenchelConjugate_of_inClassL_of_apply_zero_ne_top {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E → EReal} (hu : InClassL u)
    (hu0 : u 0 ≠ ⊤) : ∃ m : ℝ, ∀ y : E, (m : EReal) ≤ fenchelConjugate (innerₗ E) u y := by
  refine ⟨-(u 0).toReal, fun y ↦ ?_⟩
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) u 0 y
  rwa [innerₗ_apply_apply, inner_zero_left, EReal.coe_zero, zero_sub,
    ← EReal.coe_toReal hu0 (hu.1.2.1 0), ← EReal.coe_neg] at hsub

/-- For every $u \in \mathscr{L}_0$, its Fenchel conjugate $u^*$ is uniformly bounded below
everywhere on $E$. -/
theorem exists_bddBelow_fenchelConjugate_of_inClassL0 {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E → EReal} (hu : InClassL0 u) :
    ∃ m : ℝ, ∀ y : E, (m : EReal) ≤ fenchelConjugate (innerₗ E) u y :=
  exists_bddBelow_fenchelConjugate_of_inClassL_of_apply_zero_ne_top
    hu.inClassL (by simp [hu.apply_zero])

end LinearLowerBound

/-! ### 2. Basic Properties of Conjugates in $\mathscr{L}_0'$ and the $L_p$ Radial Path -/

section LpRadialProperties

/-- For $\varphi \in \mathscr{L}_0'$, $\nabla \varphi(0) = 0$. -/
theorem gradient_toReal_zero_of_inClassL0Prime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → EReal} (hφ : InClassL0Prime φ) :
    gradient (fun x ↦ (φ x).toReal) 0 = 0 := by
  have hmin : IsLocalMin (fun x ↦ (φ x).toReal) 0 := Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [show (φ 0).toReal = 0 by simp [hφ.inClassL0.apply_zero]]
    exact EReal.toReal_nonneg (hφ.inClassL0.nonneg x)
  rw [gradient, hmin.hasFDerivAt_eq_zero
    (hφ.contDiff_one.differentiable one_ne_zero 0).hasFDerivAt, map_zero]

/-- For $\varphi \in \mathscr{L}_0'$, $\{x \in E \mid \varphi(x) = 0\} = \{0\}$. -/
theorem setOf_eq_zero_of_inClassL0Prime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → EReal} (hφ : InClassL0Prime φ) :
    {x : E | φ x = 0} = {0} := by
  ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h0 ↦ h0 ▸ hφ.inClassL0.apply_zero⟩
  by_contra hne
  have hstrict := hφ.strictConvexOn.2 (mem_univ (0 : E)) (mem_univ x) (Ne.symm hne)
    (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
  dsimp only at hstrict
  rw [show (φ 0).toReal = 0 by simp [hφ.inClassL0.apply_zero],
    show (φ x).toReal = 0 by simp [hx]] at hstrict
  simp only [smul_eq_mul] at hstrict
  linarith [EReal.toReal_nonneg (hφ.inClassL0.nonneg ((1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • x))]

/-- For $\varphi \in \mathscr{L}_0'$, $\varphi^*(y) \ge 0$ for all $y \in E$. -/
theorem legendreConj_nonneg_of_inClassL0Prime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → EReal}
    (hφ : InClassL0Prime φ) (y : E) : 0 ≤ legendreConj φ y := by
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) φ 0 y
  rwa [innerₗ_apply_apply, inner_zero_left, EReal.coe_zero, zero_sub, hφ.inClassL0.apply_zero,
    neg_zero, Optimization.fenchelConjugate_eq_coe_legendreConj hφ.inClassL0.inGamma0
      hφ.isSupercoercive y, EReal.coe_nonneg] at hsub

/-- For $\varphi \in \mathscr{L}_0'$, $\varphi^*(0) = 0$. -/
theorem legendreConj_zero_of_inClassL0Prime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → EReal} (hφ : InClassL0Prime φ) :
    legendreConj φ 0 = 0 := by
  refine le_antisymm ?_ (legendreConj_nonneg_of_inClassL0Prime hφ 0)
  have hle : fenchelConjugate (innerₗ E) φ 0 ≤ 0 := by
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub,
      ← EReal.coe_toReal (hφ.ne_top x) (hφ.ne_bot x), ← EReal.coe_neg, EReal.coe_nonpos]
    exact neg_nonpos.mpr (EReal.toReal_nonneg (hφ.inClassL0.nonneg x))
  rwa [Optimization.fenchelConjugate_eq_coe_legendreConj hφ.inClassL0.inGamma0
    hφ.isSupercoercive 0, EReal.coe_nonpos] at hle

/-- For $\varphi \in \mathscr{L}_0'$, $\varphi^*(y) > 0$ for all $y \neq 0$. -/
theorem legendreConj_pos_of_inClassL0Prime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → EReal}
    (hφ : InClassL0Prime φ) {y : E} (hy : y ≠ 0) : 0 < legendreConj φ y := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set e : E := ‖y‖⁻¹ • y
  have hey : ⟪e, y⟫_ℝ = ‖y‖ := by
    simp only [e, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hyn.ne']
  have hgrad0 : HasFDerivAt (fun x ↦ (φ x).toReal) (0 : E →L[ℝ] ℝ) ((0 : ℝ) • e) := by
    have hd := (hφ.contDiff_one.differentiable one_ne_zero 0).hasGradientAt.hasFDerivAt
    rw [gradient_toReal_zero_of_inClassL0Prime hφ, map_zero] at hd; simpa using hd
  have hline : HasDerivAt (fun s : ℝ ↦ (φ (s • e)).toReal) 0 0 := by
    have hse : HasDerivAt (fun s : ℝ ↦ s • e) e 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const e
    have hcomp := (hgrad0.comp (0 : ℝ) hse.hasFDerivAt).hasDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.zero_comp, zero_apply] using hcomp
  have hlim : Tendsto (fun s : ℝ ↦ (φ (s • e)).toReal / s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hline).mono_left
      (nhdsWithin_mono 0 fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦ (Set.mem_Ioi.mp hs).ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (_ : 0 < s)
    simp [slope, hφ.inClassL0.apply_zero, div_eq_inv_mul]
  obtain ⟨s, hs_lt, hs_pos⟩ :=
    ((hlim.eventually (gt_mem_nhds (half_pos hyn))).and self_mem_nhdsWithin).exists
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) φ (s • e) y
  rw [innerₗ_apply_apply, real_inner_smul_left, hey,
    ← EReal.coe_toReal (hφ.ne_top (s • e)) (hφ.ne_bot (s • e)),
    Optimization.fenchelConjugate_eq_coe_legendreConj hφ.inClassL0.inGamma0
      hφ.isSupercoercive y, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
  have hφs : (φ (s • e)).toReal < (‖y‖ / 2) * s := (div_lt_iff₀ hs_pos).mp hs_lt
  nlinarith

/-- For $\varphi \in \mathscr{L}_0'$, the Fenchel conjugate $\varphi^*$ is supercoercive. -/
theorem isSupercoercive_fenchelConjugate_of_inClassL0Prime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → EReal} (hφ : InClassL0Prime φ) :
    IsSupercoercive (fenchelConjugate (innerₗ E) φ) :=
  (hφ.inClassL0.inGamma0.fenchelConjugate.isSupercoercive_iff_fenchelConjugate_ne_top).mpr fun x ↦
    (fenchelConjugate_biconjugate_eq_of_inGamma0 hφ.inClassL0.inGamma0).symm ▸ hφ.ne_top x

/-- Nonnegativity of $h_t(y) = ((\varphi^*(y))^p + t(\psi^*(y))^p)^{1/p}$ for $t \ge 0$. -/
theorem lpRadialPath_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ)
    {p t : ℝ} (ht : 0 ≤ t) (y : E) : 0 ≤ lpRadialPath p φ ψ t y := by
  rw [lpRadialPath_apply]
  exact Real.rpow_nonneg
    (add_nonneg (Real.rpow_nonneg (legendreConj_nonneg_of_inClassL0Prime hφ y) p)
      (mul_nonneg ht (Real.rpow_nonneg (legendreConj_nonneg_of_inClassL0Prime hψ y) p))) _

/-- Vanishing at the origin: $h_t(0) = 0$. -/
theorem lpRadialPath_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ)
    {p : ℝ} (hp : 1 < p) (t : ℝ) : lpRadialPath p φ ψ t 0 = 0 := by
  rw [lpRadialPath_apply, legendreConj_zero_of_inClassL0Prime hφ,
    legendreConj_zero_of_inClassL0Prime hψ, Real.zero_rpow (by linarith), mul_zero, add_zero,
    Real.zero_rpow (one_div_ne_zero (by linarith))]

/-- Strict positivity away from the origin: $h_t(y) > 0$ for all $y \neq 0$ and $t \ge 0$. -/
theorem lpRadialPath_pos_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ)
    {p t : ℝ} (ht : 0 ≤ t) {y : E} (hy : y ≠ 0) : 0 < lpRadialPath p φ ψ t y := by
  rw [lpRadialPath_apply]
  exact Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos (legendreConj_pos_of_inClassL0Prime hφ hy) p)
    (mul_nonneg ht (Real.rpow_nonneg (legendreConj_nonneg_of_inClassL0Prime hψ y) p))) _

private lemma convexOn_legendreConj_of_inClassL0Prime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → EReal} (hφ : InClassL0Prime φ) :
    ConvexOn ℝ Set.univ (legendreConj φ) := by
  have h1 := TauCeti.convexOn_toReal (TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) φ)
    hφ.inClassL0.inGamma0.fenchelConjugate.ne_bot
  rw [show (fun y ↦ (fenchelConjugate (innerₗ E) φ y).toReal) = legendreConj φ from
    funext fun y ↦ Optimization.legendreConj_def φ y] at h1
  have hdom := hφ.inClassL0.inGamma0.fenchelConjugate_ne_top_of_isSupercoercive hφ.isSupercoercive
  exact ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ h1.2 (hdom x) (hdom y) ha hb hab⟩

/-- Convexity of $h_t(y) = ((\varphi^*(y))^p + t(\psi^*(y))^p)^{1/p}$ on $E$ for $p > 1$, $t \ge 0$,
proved via Minkowski's $L_p$ inequality (`Real.Lp_add_le_of_nonneg`). -/
theorem convexOn_lpRadialPath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ)
    {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) : ConvexOn ℝ Set.univ (lpRadialPath p φ ψ t) := by
  have hp0 : 0 < p := by linarith
  have h1p0 : 0 < 1 / p := one_div_pos.mpr hp0
  have hφ_nn := legendreConj_nonneg_of_inClassL0Prime hφ
  have hψ_nn := legendreConj_nonneg_of_inClassL0Prime hψ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set c : ℝ := t ^ (1 / p)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg ht _
  have hcp : c ^ p = t := by dsimp only [c]; rw [one_div]; exact Real.rpow_inv_rpow ht hp0.ne'
  let vec : ℝ → E → Fin 2 → ℝ := fun r z ↦ ![r * legendreConj φ z, r * (c * legendreConj ψ z)]
  set u : Fin 2 → ℝ := vec a x; set v : Fin 2 → ℝ := vec b y
  have hvec_nn : ∀ r z, 0 ≤ r → ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ vec r z i :=
    fun r z hr i _ ↦ by
      fin_cases i <;>
        [exact mul_nonneg hr (hφ_nn z); exact mul_nonneg hr (mul_nonneg hc_nn (hψ_nn z))]
  have hφ_comb : legendreConj φ (a • x + b • y) ≤ u 0 + v 0 := by
    simpa [u, v, vec, smul_eq_mul] using
      (convexOn_legendreConj_of_inClassL0Prime hφ).2 (mem_univ x) (mem_univ y) ha hb hab
  have hψ_comb : c * legendreConj ψ (a • x + b • y) ≤ u 1 + v 1 := by
    have h1 := (convexOn_legendreConj_of_inClassL0Prime hψ).2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h1
    calc c * legendreConj ψ (a • x + b • y) ≤ c * (a * legendreConj ψ x + b * legendreConj ψ y) :=
          mul_le_mul_of_nonneg_left h1 hc_nn
      _ = u 1 + v 1 := by simp [u, v, vec]; ring
  have hsum_le : (legendreConj φ (a • x + b • y)) ^ p +
      t * (legendreConj ψ (a • x + b • y)) ^ p ≤ ∑ i : Fin 2, (u i + v i) ^ p := by
    rw [Fin.sum_univ_two, ← hcp, ← Real.mul_rpow hc_nn (hψ_nn _)]
    exact add_le_add (Real.rpow_le_rpow (hφ_nn _) hφ_comb hp0.le)
      (Real.rpow_le_rpow (mul_nonneg hc_nn (hψ_nn _)) hψ_comb hp0.le)
  have hscale_sum : ∀ r z, 0 ≤ r → (∑ i : Fin 2, vec r z i ^ p) ^ (1 / p) =
      r * lpRadialPath p φ ψ t z := fun r z hr ↦ by
    rw [Fin.sum_univ_two, lpRadialPath_apply]
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.mul_rpow hr (hφ_nn z), Real.mul_rpow hr (mul_nonneg hc_nn (hψ_nn z)),
      Real.mul_rpow hc_nn (hψ_nn z), hcp, ← mul_add, Real.mul_rpow (Real.rpow_nonneg hr p)
        (add_nonneg (Real.rpow_nonneg (hφ_nn z) p) (mul_nonneg ht (Real.rpow_nonneg (hψ_nn z) p)))]
    congr 1; rw [one_div]; exact Real.rpow_rpow_inv hr hp0.ne'
  rw [smul_eq_mul, smul_eq_mul, ← hscale_sum a x ha, ← hscale_sum b y hb, lpRadialPath_apply]
  exact (Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (hφ_nn _) p)
    (mul_nonneg ht (Real.rpow_nonneg (hψ_nn _) p))) hsum_le h1p0.le).trans
    (Real.Lp_add_le_of_nonneg (s := Finset.univ) hp.le (hvec_nn a x ha) (hvec_nn b y hb))

private lemma legendreConj_le_lpRadialPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) (y : E) :
    legendreConj φ y ≤ lpRadialPath p φ ψ t y := by
  have hp0 : 0 < p := by linarith
  have hnn := legendreConj_nonneg_of_inClassL0Prime hφ y
  rw [lpRadialPath_apply]
  calc legendreConj φ y = ((legendreConj φ y) ^ p) ^ (1 / p) := by
        rw [one_div]; exact (Real.rpow_rpow_inv hnn hp0.ne').symm
    _ ≤ ((legendreConj φ y) ^ p + t * (legendreConj ψ y) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hnn p)
          (le_add_of_nonneg_right (mul_nonneg ht (Real.rpow_nonneg
            (legendreConj_nonneg_of_inClassL0Prime hψ y) p))) (one_div_pos.mpr hp0).le

/-- Supercoercivity of $y \mapsto (h_t(y) : \overline{\mathbb{R}})$ for $p > 1$, $t \ge 0$. -/
theorem isSupercoercive_lpRadialPath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ)
    {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    IsSupercoercive (fun y : E ↦ (lpRadialPath p φ ψ t y : EReal)) := by
  rw [VariationalAnalysis.isSupercoercive_iff]; intro M
  obtain ⟨R, hR⟩ := (VariationalAnalysis.isSupercoercive_iff.mp
    (isSupercoercive_fenchelConjugate_of_inClassL0Prime hφ)) M
  refine ⟨R, fun y hy ↦ ?_⟩
  have h1 := hR y hy
  rw [Optimization.fenchelConjugate_eq_coe_legendreConj hφ.inClassL0.inGamma0
    hφ.isSupercoercive y, EReal.coe_le_coe_iff] at h1
  rw [EReal.coe_le_coe_iff]
  exact h1.trans (legendreConj_le_lpRadialPath hφ hψ hp ht y)

end LpRadialProperties

/-! ### 3. Legendre-Type Duality -/

section LegendreDuality

private lemma isLegendre_coe_of_isLegendrePair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hdiff : ∀ x : E, DifferentiableAt ℝ φ x) (hconv : ConvexOn ℝ Set.univ φ)
    (hpair : IsLegendrePair Set.univ φ) :
    VariationalAnalysis.IsLegendre (fun x : E ↦ (φ x : EReal)) := by
  have hΦ := inGamma0_coe_of_differentiable_convexOn hdiff hconv
  refine ⟨?_, ?_⟩
  · rw [hΦ.isEssentiallySmooth_iff_isAtMostSingleValued_subdifferential]
    intro x y₁ hy₁ y₂ hy₂
    have hsub := subdifferential_coe_eq_singleton_gradient hconv hdiff x
    rw [hsub, mem_singleton_iff] at hy₁ hy₂; exact hy₁.trans hy₂.symm
  · rw [hΦ.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential,
      hΦ.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn]
    refine fun s hs _ ↦ ⟨hs, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simpa using hpair.2.2.2.2.1.2 (mem_univ x) (mem_univ y) hxy ha hb hab

/-- **Lemma 2.2 (`\label{lem:legendredual}`, Part I)**: For $C^1$ convex $\phi : E \to \mathbb{R}$,
$(E, \phi)$ is a Legendre-type pair if and only if its extended-real lift is Legendre in the
sense of variational analysis. -/
theorem isLegendrePair_univ_iff_isLegendre {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hconv : ConvexOn ℝ Set.univ φ) :
    IsLegendrePair Set.univ φ ↔ VariationalAnalysis.IsLegendre (fun x : E ↦ (φ x : EReal)) := by
  have hdiff : ∀ x : E, DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero
  have hΦ := inGamma0_coe_of_differentiable_convexOn hdiff hconv
  refine ⟨isLegendre_coe_of_isLegendrePair hdiff hconv, fun hleg ↦ ?_⟩
  have hstrict_all := (hΦ.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn.mp
    (hΦ.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential.mp
      hleg.isEssentiallyStrictlyConvex)) Set.univ convex_univ fun x _ ↦ by
        rw [MonotoneOperator.mem_effectiveDomain_iff,
          subdifferential_coe_eq_singleton_gradient hconv hdiff x]
        exact singleton_nonempty _
  exact ⟨convex_univ, isOpen_univ, Set.univ_nonempty, fun x _ ↦ hdiff x,
    by simpa using hstrict_all, fun _ _ x₀ hx₀ _ ↦ by rw [frontier_univ] at hx₀; exact hx₀.elim⟩

/-- **Lemma 2.2 (`\label{lem:legendredual}`, Part II)**: Suppose $\phi \in C^1(E)$ is convex with
full conjugate domain $\mathrm{dom}(\phi^*) = E$. Then $(E, \phi)$ is of Legendre type iff
$(E, \phi^*)$ is of Legendre type, in which case $\nabla\phi$ and $\nabla\phi^*$ are mutually
inverse continuous bijections on $E$. -/
theorem isLegendrePair_legendreConj_of_isLegendrePair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hconv : ConvexOn ℝ Set.univ φ)
    (hdom : ∀ y : E, fenchelConjugate (innerₗ E) (fun x : E ↦ (φ x : EReal)) y ≠ ⊤) :
    (IsLegendrePair Set.univ φ ↔
      IsLegendrePair Set.univ (legendreConj (fun x : E ↦ (φ x : EReal)))) ∧
    (IsLegendrePair Set.univ φ →
      Continuous (gradient φ) ∧
      Continuous (gradient (legendreConj (fun x : E ↦ (φ x : EReal)))) ∧
      (∀ x : E, gradient (legendreConj (fun z : E ↦ (φ z : EReal))) (gradient φ x) = x) ∧
      (∀ y : E, gradient φ (gradient (legendreConj (fun z : E ↦ (φ z : EReal))) y) = y)) := by
  let Φ : E → EReal := fun x ↦ (φ x : EReal)
  have hdiff : ∀ x : E, DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero
  have hΦ : InGamma0 Φ := inGamma0_coe_of_differentiable_convexOn hdiff hconv
  have hsup : IsSupercoercive Φ := hΦ.isSupercoercive_iff_fenchelConjugate_ne_top.mpr hdom
  have hconj_coe : (fun y : E ↦ (legendreConj Φ y : EReal)) = fenchelConjugate (innerₗ E) Φ :=
    funext fun y ↦ (Optimization.fenchelConjugate_eq_coe_legendreConj hΦ hsup y).symm
  have hconv_conj : ConvexOn ℝ Set.univ (legendreConj Φ) := by
    have h1 := TauCeti.convexOn_toReal (TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) Φ)
      hΦ.fenchelConjugate.ne_bot
    rw [show (fun y ↦ (fenchelConjugate (innerₗ E) Φ y).toReal) = legendreConj Φ from
      funext fun y ↦ Optimization.legendreConj_def Φ y] at h1
    exact ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ h1.2 (hdom x) (hdom y) ha hb hab⟩
  have hiff : IsLegendrePair Set.univ φ ↔ IsLegendrePair Set.univ (legendreConj Φ) := by
    constructor
    · intro hpair
      have hleg : IsLegendre Φ := (isLegendrePair_univ_iff_isLegendre hφ hconv).mp hpair
      refine (isLegendrePair_univ_iff_isLegendre
        (Optimization.contDiff_one_legendreConj_of_isLegendre hΦ hleg hsup) hconv_conj).mpr ?_
      rw [hconj_coe]; exact hΦ.isLegendre_fenchelConjugate_iff.mpr hleg
    · intro hpair_conj
      have hleg_conj : IsLegendre (fenchelConjugate (innerₗ E) Φ) := by
        rw [← hconj_coe]
        exact isLegendre_coe_of_isLegendrePair
          (fun y ↦ hpair_conj.2.2.2.1 y (mem_univ y)) hconv_conj hpair_conj
      exact (isLegendrePair_univ_iff_isLegendre hφ hconv).mpr
        (hΦ.isLegendre_fenchelConjugate_iff.mp hleg_conj)
  refine ⟨hiff, fun hpair ↦ ?_⟩
  have hleg : IsLegendre Φ := (isLegendrePair_univ_iff_isLegendre hφ hconv).mp hpair
  have hdom_univ : {z : E | Φ z ≠ ⊤} = Set.univ := eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
  refine ⟨?_, Optimization.continuous_gradient_legendreConj_of_isLegendre hΦ hleg hsup,
    fun x ↦ ?_, fun y ↦ by
      simpa [Φ] using Optimization.gradient_comp_gradient_legendreConj hΦ hleg hsup y⟩
  · have hcont := Optimization.continuousOn_gradient_toReal_of_isLegendre hΦ hleg
    rwa [show (fun z : E ↦ (Φ z).toReal) = φ from funext fun _ ↦ rfl,
      hdom_univ, interior_univ, continuousOn_univ] at hcont
  · have hx_int : x ∈ interior {z : E | Φ z ≠ ⊤} := by
      rw [hdom_univ, interior_univ]; exact mem_univ x
    simpa [Φ] using Optimization.gradient_legendreConj_comp_gradient hΦ hleg hsup hx_int

/-- Every potential $\varphi \in \mathscr{L}_0'$ is of Legendre type
(`VariationalAnalysis.IsLegendre`). -/
theorem isLegendre_of_inClassL0Prime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → EReal}
    (hφ : InClassL0Prime φ) : VariationalAnalysis.IsLegendre φ := by
  rw [← (funext fun x ↦ EReal.coe_toReal (hφ.ne_top x) (hφ.ne_bot x) :
    (fun x : E ↦ ((φ x).toReal : EReal)) = φ)]
  exact (isLegendrePair_univ_iff_isLegendre hφ.contDiff_one hφ.strictConvexOn.convexOn).mp
    ⟨convex_univ, isOpen_univ, Set.univ_nonempty,
      fun x _ ↦ hφ.contDiff_one.differentiable one_ne_zero x, hφ.strictConvexOn,
      fun _ _ x₀ hx₀ _ ↦ by rw [frontier_univ] at hx₀; exact hx₀.elim⟩

end LegendreDuality

/-! ### 4. Dual Representation and Monotonicity of the $L_p$ Asplund Path
-/

section LpAsplundPathProperties

private lemma fenchelConjugate_lpScale_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ψ : E → EReal} (hψ : InClassL0Prime ψ) {p t : ℝ}
    (hp : 1 < p) (ht : 0 ≤ t) (y : E) :
    fenchelConjugate (innerₗ E) (lpScale p ψ t) y =
      ((t ^ (1 / p) * legendreConj ψ y : ℝ) : EReal) := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow (one_div_ne_zero hp0.ne'), zero_mul, EReal.coe_zero]
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_) ?_
    · by_cases hx : x = 0 <;> simp [hx]
    · simpa using TauCeti.sub_le_fenchelConjugate (innerₗ E) (lpScale p ψ 0) 0 y
  · set α : ℝ := t ^ (1 / p)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos ht_pos _
    have hpow_neg : t ^ (-(1 / p)) = α⁻¹ := Real.rpow_neg ht_pos.le (1 / p)
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
      rw [lpScale_apply_of_pos p ψ ht_pos x, innerₗ_apply_apply, hpow_neg]
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) ψ (α⁻¹ • x) y
      rw [innerₗ_apply_apply, real_inner_smul_left,
        ← EReal.coe_toReal (hψ.ne_top _) (hψ.ne_bot _),
        Optimization.fenchelConjugate_eq_coe_legendreConj hψ.inClassL0.inGamma0
          hψ.isSupercoercive y, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
      rw [← EReal.coe_toReal (hψ.ne_top _) (hψ.ne_bot _), ← EReal.coe_mul, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have hmul := mul_le_mul_of_nonneg_left hsub hα_pos.le
      have hα_cancel : α * (α⁻¹ * ⟪x, y⟫_ℝ) = ⟪x, y⟫_ℝ := by
        rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
      nlinarith
    · set x₀ : E := gradient (legendreConj ψ) y
      have hleg_ψ := isLegendre_of_inClassL0Prime hψ
      have hx₀_eq : ⟪x₀, y⟫_ℝ - (ψ x₀).toReal = legendreConj ψ y := by
        have hx₀_int : x₀ ∈ interior {z : E | ψ z ≠ ⊤} := by
          rw [eq_univ_of_forall (s := {z : E | ψ z ≠ ⊤}) hψ.ne_top, interior_univ]
          exact mem_univ x₀
        have hfy := Optimization.toReal_add_legendreConj_gradient_eq hψ.inClassL0.inGamma0 hleg_ψ
          hx₀_int
        have hg : gradient (fun z ↦ (ψ z).toReal) x₀ = y :=
          Optimization.gradient_comp_gradient_legendreConj hψ.inClassL0.inGamma0 hleg_ψ
            hψ.isSupercoercive y
        rw [hg, real_inner_comm] at hfy; linarith
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (lpScale p ψ t) (α • x₀) y
      rw [lpScale_apply_of_pos p ψ ht_pos (α • x₀), innerₗ_apply_apply,
        real_inner_smul_left, hpow_neg,
        show α⁻¹ • (α • x₀) = x₀ by rw [smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul],
        ← EReal.coe_toReal (hψ.ne_top x₀) (hψ.ne_bot x₀), ← EReal.coe_mul,
        ← EReal.coe_sub] at hsub
      rwa [show α * ⟪x₀, y⟫_ℝ - α * (ψ x₀).toReal = α * legendreConj ψ y by
        rw [← hx₀_eq]; ring] at hsub

/-- Representation of the $L_p$ Asplund perturbation path as the Fenchel conjugate of the real
$L_p$ radial path: $\varphi_t = h_t^*$ for all $t \ge 0$. -/
theorem lpAsplundPath_eq_fenchelConjugate_lpRadialPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    lpAsplundPath p φ ψ t =
      fenchelConjugate (innerₗ E) (fun y ↦ (lpRadialPath p φ ψ t y : EReal)) := by
  have hp0 : 0 < p := by linarith
  have htp : (t ^ (1 / p)) ^ p = t := by rw [one_div]; exact Real.rpow_inv_rpow ht hp0.ne'
  rw [lpAsplundPath_def, lpAsplundSum_def]; congr 1; funext y
  have hfc := fenchelConjugate_lpScale_eq hψ hp ht y
  rw [lpRadialSum_apply p
      (hφ.inClassL0.inGamma0.fenchelConjugate_ne_top_of_isSupercoercive hφ.isSupercoercive y)
      (hfc ▸ EReal.coe_ne_top _),
    lpRadialPath_apply, show legendreConj (lpScale p ψ t) y = t ^ (1 / p) * legendreConj ψ y by
      rw [Optimization.legendreConj_def, hfc, EReal.toReal_coe],
    Real.mul_rpow (Real.rpow_nonneg ht _) (legendreConj_nonneg_of_inClassL0Prime hψ y), htp]

private lemma coe_lpRadialPath_zero_eq_fenchelConjugate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → EReal} (hφ : InClassL0Prime φ)
    (ψ : E → EReal) {p : ℝ} (hp : 1 < p) :
    (fun y : E ↦ (lpRadialPath p φ ψ 0 y : EReal)) = fenchelConjugate (innerₗ E) φ := by
  have hp0 : 0 < p := by linarith
  funext y
  rw [lpRadialPath_apply, zero_mul, add_zero, one_div,
    Real.rpow_rpow_inv (legendreConj_nonneg_of_inClassL0Prime hφ y) hp0.ne',
    Optimization.fenchelConjugate_eq_coe_legendreConj hφ.inClassL0.inGamma0 hφ.isSupercoercive y]

/-- At $t = 0$, the $L_p$ Asplund perturbation path recovers $\varphi$: $\varphi_0 = \varphi$. -/
theorem lpAsplundPath_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ)
    {p : ℝ} (hp : 1 < p) : lpAsplundPath p φ ψ 0 = φ := by
  rw [lpAsplundPath_eq_fenchelConjugate_lpRadialPath hφ hψ hp le_rfl,
    coe_lpRadialPath_zero_eq_fenchelConjugate hφ ψ hp,
    fenchelConjugate_biconjugate_eq_of_inGamma0 hφ.inClassL0.inGamma0]

/-- Antitonicity of $t \mapsto \varphi_t(x)$ for all $0 \le s \le t$. -/
theorem lpAsplundPath_antitone_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ)
    {p s t : ℝ} (hp : 1 < p) (hs : 0 ≤ s) (hst : s ≤ t) (x : E) :
    lpAsplundPath p φ ψ t x ≤ lpAsplundPath p φ ψ s x := by
  have hp0 : 0 < p := by linarith
  rw [lpAsplundPath_eq_fenchelConjugate_lpRadialPath hφ hψ hp (hs.trans hst),
    lpAsplundPath_eq_fenchelConjugate_lpRadialPath hφ hψ hp hs]
  refine TauCeti.fenchelConjugate_antitone (innerₗ E) (fun y ↦ ?_) x
  rw [EReal.coe_le_coe_iff, lpRadialPath_apply, lpRadialPath_apply]
  have hφp := Real.rpow_nonneg (legendreConj_nonneg_of_inClassL0Prime hφ y) p
  have hψp := Real.rpow_nonneg (legendreConj_nonneg_of_inClassL0Prime hψ y) p
  exact Real.rpow_le_rpow (add_nonneg hφp (mul_nonneg hs hψp))
    (add_le_add_right (mul_le_mul_of_nonneg_right hst hψp) _) (one_div_pos.mpr hp0).le

/-- **Lemma 2.1 (`\label{lem:monotone}`, potential inequalities)**: For $p > 1$ and
$0 < s < t \le 1$, $\varphi_1(x) \le \varphi_t(x) \le \varphi_s(x) \le \varphi(x)$ for all
$x \in E$. -/
theorem lpAsplundPath_antitone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ)
    {p s t : ℝ} (hp : 1 < p) (hs : 0 < s) (hst : s < t) (ht1 : t ≤ 1) (x : E) :
    lpAsplundPath p φ ψ 1 x ≤ lpAsplundPath p φ ψ t x ∧
      lpAsplundPath p φ ψ t x ≤ lpAsplundPath p φ ψ s x ∧
      lpAsplundPath p φ ψ s x ≤ φ x := by
  refine ⟨lpAsplundPath_antitone_of_le hφ hψ hp (hs.trans hst).le ht1 x,
    lpAsplundPath_antitone_of_le hφ hψ hp hs.le hst.le x, ?_⟩
  calc lpAsplundPath p φ ψ s x ≤ lpAsplundPath p φ ψ 0 x :=
        lpAsplundPath_antitone_of_le hφ hψ hp le_rfl hs.le x
    _ = φ x := by rw [lpAsplundPath_zero hφ hψ hp]

private lemma logConcaveOfPotential_antitone_of_le {E : Type*} {φ₁ φ₂ : E → EReal} {x : E}
    (h12 : φ₁ x ≤ φ₂ x) (hbot : φ₁ x ≠ ⊥) :
    logConcaveOfPotential φ₂ x ≤ logConcaveOfPotential φ₁ x := by
  rcases eq_or_ne (φ₂ x) ⊤ with h2top | h2fin
  · rw [logConcaveOfPotential_apply_of_eq_top h2top]; exact bot_le
  · have h1fin : φ₁ x ≠ ⊤ := ne_top_of_le_ne_top h2fin h12
    have h2bot : φ₂ x ≠ ⊥ := ne_bot_of_gt
      ((EReal.bot_lt_coe (φ₁ x).toReal).trans_le ((EReal.coe_toReal h1fin hbot).symm ▸ h12))
    rw [logConcaveOfPotential_apply_of_ne_top h2fin, logConcaveOfPotential_apply_of_ne_top h1fin,
      ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _), Real.exp_le_exp, neg_le_neg_iff]
    rwa [← EReal.coe_toReal h1fin hbot, ← EReal.coe_toReal h2fin h2bot, EReal.coe_le_coe_iff] at h12

/-- **Lemma 2.1 (`\label{lem:monotone}`, density inequalities)**: For $p > 1$ and
$0 < s < t \le 1$, $f(x) \le f_s(x) \le f_t(x) \le f_1(x)$ for all $x \in E$. -/
theorem logConcaveOfPotential_lpAsplundPath_monotone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p s t : ℝ} (hp : 1 < p)
    (hs : 0 < s) (hst : s < t) (ht1 : t ≤ 1) (x : E) :
    logConcaveOfPotential φ x ≤ logConcaveOfPotential (lpAsplundPath p φ ψ s) x ∧
      logConcaveOfPotential (lpAsplundPath p φ ψ s) x ≤
        logConcaveOfPotential (lpAsplundPath p φ ψ t) x ∧
      logConcaveOfPotential (lpAsplundPath p φ ψ t) x ≤
        logConcaveOfPotential (lpAsplundPath p φ ψ 1) x := by
  have hne_bot : ∀ r : ℝ, 0 ≤ r → lpAsplundPath p φ ψ r x ≠ ⊥ := fun r hr ↦ by
    rw [lpAsplundPath_eq_fenchelConjugate_lpRadialPath hφ hψ hp hr]
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top _) x
  obtain ⟨h1t, hts, hs0⟩ := lpAsplundPath_antitone hφ hψ hp hs hst ht1 x
  exact ⟨logConcaveOfPotential_antitone_of_le hs0 (hne_bot s hs.le),
    logConcaveOfPotential_antitone_of_le hts (hne_bot t (hs.trans hst).le),
    logConcaveOfPotential_antitone_of_le h1t (hne_bot 1 zero_le_one)⟩

end LpAsplundPathProperties

/-! ### 5. Regularity of the Legendre Conjugate in $\mathscr{L}_0'$ -/

section RegularityConjugate

private lemma legendreConj_c2_and_invHessian_offZero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → EReal}
    (hφ : InClassL0Prime φ) {y₀ : E} (hy₀ : y₀ ≠ 0) :
    ContDiffAt ℝ 2 (legendreConj φ) y₀ ∧
      (fderiv ℝ (fun z ↦ gradient (fun w ↦ (φ w).toReal) z) (gradient (legendreConj φ) y₀)).comp
        (fderiv ℝ (gradient (legendreConj φ)) y₀) = ContinuousLinearMap.id ℝ E := by
  have hleg : IsLegendre φ := isLegendre_of_inClassL0Prime hφ
  set x₀ : E := gradient (legendreConj φ) y₀
  have hg : gradient (fun z ↦ (φ z).toReal) x₀ = y₀ :=
    Optimization.gradient_comp_gradient_legendreConj hφ.inClassL0.inGamma0 hleg
      hφ.isSupercoercive y₀
  have hx₀ : x₀ ≠ 0 := fun hx0 ↦
    hy₀ (by rw [← hg, hx0, gradient_toReal_zero_of_inClassL0Prime hφ])
  obtain ⟨μ₀, hμ₀_pos, hμ₀⟩ := unit_sphere_quad_form_pos
    (TauCeti.hessianOperator (fun w ↦ (φ w).toReal) x₀)
    (hφ.hasSmoothPosDefHessianOffZero.2 x₀ hx₀)
  obtain ⟨V₀, hV₀_open, hy₀_mem, hV₀_c2, _, _, hcomp_R⟩ :=
    Optimization.exists_nhds_contDiffAt_fderiv_gradient_legendreConj hφ.inClassL0.inGamma0 hleg
      hφ.isSupercoercive
      (by rw [eq_univ_of_forall (s := {z : E | φ z ≠ ⊤}) hφ.ne_top, interior_univ]
          exact mem_univ x₀)
      ((hφ.hasSmoothPosDefHessianOffZero.1 x₀ hx₀).contDiffAt
        (isOpen_compl_singleton.mem_nhds hx₀))
      ⟨μ₀, hμ₀_pos, fun v ↦ by rw [TauCeti.fderiv_gradient]; exact hμ₀ v⟩
  rw [hg] at hy₀_mem hcomp_R
  exact ⟨(hV₀_c2 y₀ hy₀_mem).contDiffAt (hV₀_open.mem_nhds hy₀_mem), hcomp_R⟩

/-- **Lemma 2.3 (`\label{lem:regconj}`, Part I)**: If $\varphi \in \mathscr{L}_0'$, then its
Legendre–Fenchel conjugate $\varphi^*$ also belongs to $\mathscr{L}_0'$. -/
theorem inClassL0Prime_fenchelConjugate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → EReal}
    (hφ : InClassL0Prime φ) : InClassL0Prime (fenchelConjugate (innerₗ E) φ) := by
  have hleg : IsLegendre φ := isLegendre_of_inClassL0Prime hφ
  have hsup_conj : IsSupercoercive (fenchelConjugate (innerₗ E) φ) :=
    isSupercoercive_fenchelConjugate_of_inClassL0Prime hφ
  have htoReal : (fun y : E ↦ (fenchelConjugate (innerₗ E) φ y).toReal) = legendreConj φ :=
    funext fun y ↦ Optimization.legendreConj_def φ y
  have hc1_conj : ContDiff ℝ 1 (legendreConj φ) :=
    Optimization.contDiff_one_legendreConj_of_isLegendre
      hφ.inClassL0.inGamma0 hleg hφ.isSupercoercive
  have hstrict_conj : StrictConvexOn ℝ Set.univ (legendreConj φ) :=
    ((isLegendrePair_univ_iff_isLegendre hc1_conj (convexOn_legendreConj_of_inClassL0Prime hφ)).mpr
      (Optimization.isLegendre_coe_legendreConj hφ.inClassL0.inGamma0 hleg
        hφ.isSupercoercive)).2.2.2.2.1
  have hL0_conj : InClassL0 (fenchelConjugate (innerₗ E) φ) := by
    refine ⟨hφ.inClassL0.inGamma0.fenchelConjugate, hsup_conj.isCoercive, fun y ↦ ?_, ?_⟩
    · rw [Optimization.fenchelConjugate_eq_coe_legendreConj hφ.inClassL0.inGamma0
        hφ.isSupercoercive y, EReal.coe_nonneg]
      exact legendreConj_nonneg_of_inClassL0Prime hφ y
    · rw [Optimization.fenchelConjugate_eq_coe_legendreConj hφ.inClassL0.inGamma0
        hφ.isSupercoercive 0, legendreConj_zero_of_inClassL0Prime hφ, EReal.coe_zero]
  have hhess_conj : HasSmoothPosDefHessianOffZero (legendreConj φ) := by
    refine ⟨fun y₀ hy₀ ↦ (legendreConj_c2_and_invHessian_offZero hφ hy₀).1.contDiffWithinAt,
      fun y₀ hy₀ v hv ↦ ?_⟩
    set x₀ : E := gradient (legendreConj φ) y₀
    have hg : gradient (fun z ↦ (φ z).toReal) x₀ = y₀ :=
      Optimization.gradient_comp_gradient_legendreConj hφ.inClassL0.inGamma0 hleg
        hφ.isSupercoercive y₀
    have hx₀ : x₀ ≠ 0 := fun hx0 ↦
      hy₀ (by rw [← hg, hx0, gradient_toReal_zero_of_inClassL0Prime hφ])
    set P₀ : E →L[ℝ] E := TauCeti.hessianOperator (fun u ↦ (φ u).toReal) x₀
    set Q₀ : E →L[ℝ] E := TauCeti.hessianOperator (legendreConj φ) y₀
    have hPQ : P₀.comp Q₀ = ContinuousLinearMap.id ℝ E := by
      simpa [P₀, Q₀, TauCeti.fderiv_gradient] using
        (legendreConj_c2_and_invHessian_offZero hφ hy₀).2
    have hv_eq : P₀ (Q₀ v) = v := by simpa using DFunLike.congr_fun hPQ v
    have hw_ne : Q₀ v ≠ 0 := fun hw0 ↦ hv (by rw [← hv_eq, hw0, map_zero])
    have hpos_w : 0 < ⟪P₀ (Q₀ v), Q₀ v⟫_ℝ := hφ.hasSmoothPosDefHessianOffZero.2 x₀ hx₀ (Q₀ v) hw_ne
    rwa [hv_eq, real_inner_comm] at hpos_w
  refine ⟨hL0_conj,
    fun y ↦ hφ.inClassL0.inGamma0.fenchelConjugate_ne_top_of_isSupercoercive hφ.isSupercoercive y,
    ?_, ?_, ?_, hsup_conj⟩
  · rw [htoReal]; exact hc1_conj
  · rw [htoReal]; exact hhess_conj
  · rw [htoReal]; exact hstrict_conj

/-- **Lemma 2.3 (`\label{lem:regconj}`, Part II)**: For $\varphi \in \mathscr{L}_0'$,
$\nabla \varphi^*(0) = 0$. -/
theorem gradient_legendreConj_zero_of_inClassL0Prime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → EReal}
    (hφ : InClassL0Prime φ) : gradient (legendreConj φ) 0 = 0 := by
  have h1 := gradient_toReal_zero_of_inClassL0Prime (inClassL0Prime_fenchelConjugate hφ)
  rwa [show (fun y : E ↦ (fenchelConjugate (innerₗ E) φ y).toReal) = legendreConj φ from
    funext fun y ↦ Optimization.legendreConj_def φ y] at h1

/-- **Lemma 2.3 (`\label{lem:regconj}`, Part III)**: For $\varphi \in \mathscr{L}_0'$,
$\{y \in E \mid \varphi^*(y) = 0\} = \{0\}$. -/
theorem setOf_legendreConj_eq_zero_of_inClassL0Prime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → EReal}
    (hφ : InClassL0Prime φ) : {y : E | legendreConj φ y = 0} = {0} := by
  ext y; simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun h0 ↦ h0 ▸ legendreConj_zero_of_inClassL0Prime hφ⟩
  by_contra hne; exact (legendreConj_pos_of_inClassL0Prime hφ hne).ne' hy

end RegularityConjugate

/-! ### 6. Regularity and Legendre-Type Duality of $\varphi_t$ -/

section LpAsplundPathRegularity

private lemma contDiffAt_two_lpRadialPath_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t : ℝ} (ht : 0 < t)
    {y : E} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (lpRadialPath p φ ψ t) y := by
  have hu_c2 : ContDiffAt ℝ 2 (legendreConj φ) y :=
    ((inClassL0Prime_fenchelConjugate hφ).hasSmoothPosDefHessianOffZero.1 y hy).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)
  have hv_c2 : ContDiffAt ℝ 2 (legendreConj ψ) y :=
    ((inClassL0Prime_fenchelConjugate hψ).hasSmoothPosDefHessianOffZero.1 y hy).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)
  have huy_pos : 0 < legendreConj φ y := legendreConj_pos_of_inClassL0Prime hφ hy
  have hvy_pos : 0 < legendreConj ψ y := legendreConj_pos_of_inClassL0Prime hψ hy
  have hg_c2 : ContDiffAt ℝ 2
      (fun z ↦ (legendreConj φ z) ^ p + t * (legendreConj ψ z) ^ p) y :=
    ((Real.contDiffAt_rpow_const_of_ne huy_pos.ne').comp y hu_c2).add
      (contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hvy_pos.ne').comp y hv_c2))
  have hgy_pos : 0 < (legendreConj φ y) ^ p + t * (legendreConj ψ y) ^ p :=
    add_pos (Real.rpow_pos_of_pos huy_pos p) (mul_pos ht (Real.rpow_pos_of_pos hvy_pos p))
  rw [show lpRadialPath p φ ψ t = (fun r : ℝ ↦ r ^ (1 / p)) ∘
      fun z ↦ (legendreConj φ z) ^ p + t * (legendreConj ψ z) ^ p from
    funext fun z ↦ lpRadialPath_apply p φ ψ t z]
  exact (Real.contDiffAt_rpow_const_of_ne hgy_pos.ne').comp y hg_c2

private lemma contDiff_one_lpRadialPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    ContDiff ℝ 1 (lpRadialPath p φ ψ t) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have h1p0 : 0 < 1 / p := one_div_pos.mpr hp0
  have hu_nn := legendreConj_nonneg_of_inClassL0Prime hφ
  have hv_nn := legendreConj_nonneg_of_inClassL0Prime hψ
  set u : E → ℝ := legendreConj φ; set v : E → ℝ := legendreConj ψ
  set h : E → ℝ := lpRadialPath p φ ψ t
  have hu_c1 : ContDiff ℝ 1 u := (inClassL0Prime_fenchelConjugate hφ).contDiff_one
  have hv_c1 : ContDiff ℝ 1 v := (inClassL0Prime_fenchelConjugate hψ).contDiff_one
  have hu_grad0 : fderiv ℝ u 0 = 0 := by
    have hd := (hu_c1.differentiable one_ne_zero 0).hasGradientAt.hasFDerivAt.fderiv
    rw [gradient_legendreConj_zero_of_inClassL0Prime hφ, map_zero] at hd; exact hd
  have hv_grad0 : fderiv ℝ v 0 = 0 := by
    have hd := (hv_c1.differentiable one_ne_zero 0).hasGradientAt.hasFDerivAt.fderiv
    rw [gradient_legendreConj_zero_of_inClassL0Prime hψ, map_zero] at hd; exact hd
  have hfderiv_off0 : ∀ y : E, y ≠ 0 →
      HasFDerivAt h (((u y / h y) ^ (p - 1)) • fderiv ℝ u y +
        (t * (v y / h y) ^ (p - 1)) • fderiv ℝ v y) y := fun y hy ↦ by
    have huy_pos : 0 < u y := legendreConj_pos_of_inClassL0Prime hφ hy
    have hvy_pos : 0 < v y := legendreConj_pos_of_inClassL0Prime hψ hy
    have hhy_pos : 0 < h y := lpRadialPath_pos_of_ne_zero hφ hψ ht.le hy
    have hup : HasFDerivAt (fun z ↦ u z ^ p) ((p * u y ^ (p - 1)) • fderiv ℝ u y) y :=
      (Real.hasDerivAt_rpow_const (Or.inl huy_pos.ne')).comp_hasFDerivAt y
        (hu_c1.differentiable one_ne_zero y).hasFDerivAt
    have hvp : HasFDerivAt (fun z ↦ t * v z ^ p) ((t * (p * v y ^ (p - 1))) • fderiv ℝ v y) y := by
      have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hvy_pos.ne')).comp_hasFDerivAt y
        (hv_c1.differentiable one_ne_zero y).hasFDerivAt
      simpa [smul_smul] using h1.const_mul t
    set g : E → ℝ := fun z ↦ u z ^ p + t * v z ^ p
    have hgy_pos : 0 < g y := add_pos (Real.rpow_pos_of_pos huy_pos p)
      (mul_pos ht (Real.rpow_pos_of_pos hvy_pos p))
    have hh_deriv : HasFDerivAt h (((1 / p) * g y ^ (1 / p - 1)) •
        ((p * u y ^ (p - 1)) • fderiv ℝ u y + (t * (p * v y ^ (p - 1))) • fderiv ℝ v y)) y :=
      (Real.hasDerivAt_rpow_const (Or.inl hgy_pos.ne')).comp_hasFDerivAt y (hup.add hvp)
    have hgy_eq : g y = h y ^ p := by
      dsimp only [h, g]; rw [lpRadialPath_apply, one_div]
      exact (Real.rpow_inv_rpow hgy_pos.le hp0.ne').symm
    have hpow_id : ∀ w : ℝ, 0 ≤ w →
        (1 / p) * g y ^ (1 / p - 1) * (p * w ^ (p - 1)) = (w / h y) ^ (p - 1) := fun w hw ↦ by
      rw [hgy_eq, ← Real.rpow_mul hhy_pos.le,
        show p * (1 / p - 1) = -(p - 1) by field_simp [hp0.ne']; ring,
        Real.rpow_neg hhy_pos.le, Real.div_rpow hw hhy_pos.le, div_eq_mul_inv]
      calc (1 / p) * (h y ^ (p - 1))⁻¹ * (p * w ^ (p - 1))
          = ((1 / p) * p) * (w ^ (p - 1) * (h y ^ (p - 1))⁻¹) := by ring
        _ = w ^ (p - 1) * (h y ^ (p - 1))⁻¹ := by rw [one_div_mul_cancel hp0.ne', one_mul]
    have hpow_rel2 : (1 / p) * g y ^ (1 / p - 1) * (t * (p * v y ^ (p - 1))) =
        t * (v y / h y) ^ (p - 1) := by
      calc (1 / p) * g y ^ (1 / p - 1) * (t * (p * v y ^ (p - 1)))
          = t * ((1 / p) * g y ^ (1 / p - 1) * (p * v y ^ (p - 1))) := by ring
        _ = t * (v y / h y) ^ (p - 1) := by rw [hpow_id (v y) hvy_pos.le]
    rwa [smul_add, smul_smul, smul_smul, hpow_id (u y) huy_pos.le, hpow_rel2] at hh_deriv
  have hfderiv0 : HasFDerivAt h (0 : E →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    set K : ℝ := (1 + t) ^ (1 / p)
    have hK_pos : 0 < K := Real.rpow_pos_of_pos (by linarith) _
    set c' : ℝ := c / K; have hc'_pos : 0 < c' := div_pos hc hK_pos
    have hu_o := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp
      (hu_grad0 ▸ (hu_c1.differentiable one_ne_zero 0).hasFDerivAt)) hc'_pos
    have hv_o := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp
      (hv_grad0 ▸ (hv_c1.differentiable one_ne_zero 0).hasFDerivAt)) hc'_pos
    filter_upwards [hu_o, hv_o] with y huy hvy
    have hh0 : h 0 = 0 := lpRadialPath_zero hφ hψ hp t
    have hu0 : u 0 = 0 := legendreConj_zero_of_inClassL0Prime hφ
    have hv0 : v 0 = 0 := legendreConj_zero_of_inClassL0Prime hψ
    rw [zero_add, hh0, sub_zero, zero_apply, sub_zero,
      Real.norm_of_nonneg (lpRadialPath_nonneg hφ hψ ht.le y)]
    rw [zero_add, hu0, sub_zero, zero_apply, sub_zero, Real.norm_of_nonneg (hu_nn y)] at huy
    rw [zero_add, hv0, sub_zero, zero_apply, sub_zero, Real.norm_of_nonneg (hv_nn y)] at hvy
    have hsum : u y ^ p + t * v y ^ p ≤ (1 + t) * (c' * ‖y‖) ^ p := by
      have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hv_nn y) hvy hp0.le) ht.le
      linarith [Real.rpow_le_rpow (hu_nn y) huy hp0.le]
    have hle : h y ≤ ((1 + t) * (c' * ‖y‖) ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (hu_nn y) p)
        (mul_nonneg ht.le (Real.rpow_nonneg (hv_nn y) p))) hsum h1p0.le
    rw [Real.mul_rpow (by linarith : (0 : ℝ) ≤ 1 + t)
      (Real.rpow_nonneg (mul_nonneg hc'_pos.le (norm_nonneg y)) p), one_div,
      Real.rpow_rpow_inv (mul_nonneg hc'_pos.le (norm_nonneg y)) hp0.ne'] at hle
    have hle' : h y ≤ K * (c' * ‖y‖) := by dsimp only [K]; rwa [one_div]
    calc h y ≤ K * (c' * ‖y‖) := hle'
      _ = (K * c') * ‖y‖ := by ring
      _ = c * ‖y‖ := by rw [mul_div_cancel₀ c hK_pos.ne']
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ ?_, continuous_iff_continuousAt.mpr fun y ↦ ?_⟩
  · by_cases hy : y = 0
    · subst hy; exact hfderiv0.differentiableAt
    · exact (hfderiv_off0 y hy).differentiableAt
  · by_cases hy : y = 0
    · subst hy
      have hf0 : fderiv ℝ h 0 = 0 := hfderiv0.fderiv
      rw [Metric.continuousAt_iff]; intro ε hε
      have hK_pos : 0 < t ^ (1 / p) := Real.rpow_pos_of_pos ht _
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
        (hu_c1.continuous_fderiv one_ne_zero).continuousAt (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
        (hv_c1.continuous_fderiv one_ne_zero).continuousAt
        ((ε / 2) / t ^ (1 / p)) (div_pos (half_pos hε) hK_pos)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz ↦ ?_⟩
      by_cases hz0 : z = 0
      · subst hz0; simpa using hε
      · rw [hf0, (hfderiv_off0 z hz0).fderiv, dist_zero_right]
        have hhz_pos : 0 < h z := lpRadialPath_pos_of_ne_zero hφ hψ ht.le hz0
        have hu_le_h : u z ≤ h z := legendreConj_le_lpRadialPath hφ hψ hp ht.le z
        have hv_le_h : t ^ (1 / p) * v z ≤ h z := by
          dsimp only [v, h]; rw [lpRadialPath_apply]
          have h2 := Real.rpow_le_rpow (mul_nonneg ht.le (Real.rpow_nonneg (hv_nn z) p))
            (le_add_of_nonneg_left (Real.rpow_nonneg (hu_nn z) p)) h1p0.le
          rw [Real.mul_rpow ht.le (Real.rpow_nonneg (hv_nn z) p), one_div,
            Real.rpow_rpow_inv (hv_nn z) hp0.ne'] at h2
          rwa [← one_div] at h2
        have hc1_bound : (u z / h z) ^ (p - 1) ≤ 1 :=
          Real.rpow_le_one (div_nonneg (hu_nn z) hhz_pos.le) ((div_le_one hhz_pos).mpr hu_le_h) hp1
        have hc2_bound : t * (v z / h z) ^ (p - 1) ≤ t ^ (1 / p) := by
          have hv_div : v z / h z ≤ t ^ (-(1 / p)) := by
            rw [div_le_iff₀ hhz_pos, Real.rpow_neg ht.le]
            calc v z = (t ^ (1 / p))⁻¹ * (t ^ (1 / p) * v z) := by
                  rw [inv_mul_cancel_left₀ hK_pos.ne']
              _ ≤ (t ^ (1 / p))⁻¹ * h z :=
                  mul_le_mul_of_nonneg_left hv_le_h (inv_nonneg.mpr hK_pos.le)
          have hpow := Real.rpow_le_rpow (div_nonneg (hv_nn z) hhz_pos.le) hv_div hp1
          rw [← Real.rpow_mul ht.le] at hpow
          calc t * (v z / h z) ^ (p - 1) ≤ t ^ (1 : ℝ) * t ^ (-(1 / p) * (p - 1)) := by
                rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hpow ht.le
            _ = t ^ (1 + -(1 / p) * (p - 1)) := (Real.rpow_add ht _ _).symm
            _ = t ^ (1 / p) := by congr 1; field_simp [hp0.ne']; ring
        have htri : ‖((u z / h z) ^ (p - 1)) • fderiv ℝ u z +
            (t * (v z / h z) ^ (p - 1)) • fderiv ℝ v z‖ ≤
            ‖fderiv ℝ u z‖ + t ^ (1 / p) * ‖fderiv ℝ v z‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul,
              Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (hu_nn z) hhz_pos.le) _)]
            exact mul_le_of_le_one_left (norm_nonneg _) hc1_bound
          · rw [norm_smul, Real.norm_of_nonneg
              (mul_nonneg ht.le (Real.rpow_nonneg (div_nonneg (hv_nn z) hhz_pos.le) _))]
            exact mul_le_mul_of_nonneg_right hc2_bound (norm_nonneg _)
        have hdu : ‖fderiv ℝ u z‖ < ε / 2 := by
          simpa [hu_grad0, dist_zero_right] using hδ₁ (lt_of_lt_of_le hz (min_le_left δ₁ δ₂))
        have hdv : t ^ (1 / p) * ‖fderiv ℝ v z‖ < ε / 2 := by
          have h1 := hδ₂ (lt_of_lt_of_le hz (min_le_right δ₁ δ₂))
          rw [hv_grad0, dist_zero_right, lt_div_iff₀ hK_pos] at h1; linarith
        linarith
    · exact (contDiffAt_two_lpRadialPath_of_ne_zero hφ hψ ht hy).continuousAt_fderiv (by decide)

private lemma hasSmoothPosDefHessianOffZero_lpRadialPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    HasSmoothPosDefHessianOffZero (lpRadialPath p φ ψ t) := by
  have hp0 : 0 < p := by linarith
  set u : E → ℝ := legendreConj φ; set v : E → ℝ := legendreConj ψ
  set h : E → ℝ := lpRadialPath p φ ψ t
  have hu_reg := (inClassL0Prime_fenchelConjugate hφ).hasSmoothPosDefHessianOffZero
  have hv_reg := (inClassL0Prime_fenchelConjugate hψ).hasSmoothPosDefHessianOffZero
  refine ⟨fun y hy ↦ (contDiffAt_two_lpRadialPath_of_ne_zero hφ hψ ht hy).contDiffWithinAt, ?_⟩
  intro y hy w hw
  have hu_c2 := (hu_reg.1 y hy).contDiffAt (isOpen_compl_singleton.mem_nhds hy)
  have hv_c2 := (hv_reg.1 y hy).contDiffAt (isOpen_compl_singleton.mem_nhds hy)
  have hh_c2 := contDiffAt_two_lpRadialPath_of_ne_zero (p := p) hφ hψ ht hy
  have huy_pos : 0 < u y := legendreConj_pos_of_inClassL0Prime hφ hy
  have hvy_pos : 0 < v y := legendreConj_pos_of_inClassL0Prime hψ hy
  have hhy_pos : 0 < h y := lpRadialPath_pos_of_ne_zero hφ hψ ht.le hy
  obtain ⟨α₁, hα₁_ev, hα₁_d⟩ := hasDerivAt_second_line (w := w) hu_c2
  obtain ⟨β₀₁, hβ₀₁_ev, hβ₀₁_d⟩ := hasDerivAt_second_line (w := w) hv_c2
  obtain ⟨h₁, hh₁_ev, hh₁_d⟩ := hasDerivAt_second_line (w := w) hh_c2
  let α : ℝ → ℝ := fun s ↦ u (y + s • w); let β : ℝ → ℝ := fun s ↦ t ^ (1 / p) * v (y + s • w)
  let β₁ : ℝ → ℝ := fun s ↦ t ^ (1 / p) * β₀₁ s; let H : ℝ → ℝ := fun s ↦ h (y + s • w)
  have hK_pos : 0 < t ^ (1 / p) := Real.rpow_pos_of_pos ht _
  have hα0_pos : 0 < α 0 := by simpa [α] using huy_pos
  have hβ0_pos : 0 < β 0 := mul_pos hK_pos (by simpa [β] using hvy_pos)
  have hH0_pos : 0 < H 0 := by simpa [H] using hhy_pos
  have hH_eq : ∀ s : ℝ, H s = (α s ^ p + β s ^ p) ^ (1 / p) := fun s ↦ by
    dsimp only [H, h, α, β, u, v]
    rw [lpRadialPath_apply, Real.mul_rpow hK_pos.le
      (legendreConj_nonneg_of_inClassL0Prime hψ _), one_div, Real.rpow_inv_rpow ht.le hp0.ne']
  let H₁ : ℝ → ℝ := fun s ↦ H s ^ (1 - p) * (α s ^ (p - 1) * α₁ s + β s ^ (p - 1) * β₁ s)
  have hh₁_eq : h₁ =ᶠ[𝓝 (0 : ℝ)] H₁ := by
    filter_upwards [hh₁_ev, hα₁_ev, hβ₀₁_ev,
      (hα₁_ev.self_of_nhds).continuousAt.eventually (lt_mem_nhds hα0_pos),
      (continuousAt_const.mul (hβ₀₁_ev.self_of_nhds).continuousAt).eventually
        (lt_mem_nhds hβ0_pos),
      (hh₁_ev.self_of_nhds).continuousAt.eventually (lt_mem_nhds hH0_pos)] with
      s hs_h hs_α hs_β hs_αp hs_βp hs_Hp
    have hs_α' : HasDerivAt α (α₁ s) s := by
      simpa [α, u, Optimization.legendreConj_def] using hs_α
    have hβ_d : HasDerivAt β (β₁ s) s := by
      simpa [β, β₁, v, Optimization.legendreConj_def] using hs_β.const_mul (t ^ (1 / p))
    have hα_pos : 0 < α s := by simpa [α, u, Optimization.legendreConj_def] using hs_αp
    have hβ_pos : 0 < β s := by simpa [β, v, Optimization.legendreConj_def] using hs_βp
    have hg_pos : 0 < α s ^ p + β s ^ p :=
      add_pos (Real.rpow_pos_of_pos hα_pos p) (Real.rpow_pos_of_pos hβ_pos p)
    have hg_d : HasDerivAt (fun r ↦ α r ^ p + β r ^ p)
        (p * α s ^ (p - 1) * α₁ s + p * β s ^ (p - 1) * β₁ s) s := by
      convert ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hα_pos.ne')).comp s hs_α').add
        ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hβ_pos.ne')).comp s hβ_d) using 1
      funext r; rfl
    have hH_d : HasDerivAt H ((1 / p) * (α s ^ p + β s ^ p) ^ (1 / p - 1) *
        (p * α s ^ (p - 1) * α₁ s + p * β s ^ (p - 1) * β₁ s)) s := by
      have hcomp := (Real.hasDerivAt_rpow_const (p := 1 / p) (Or.inl hg_pos.ne')).comp s hg_d
      rwa [show ((fun r : ℝ ↦ r ^ (1 / p)) ∘ fun r ↦ α r ^ p + β r ^ p) = H by
        funext r; exact (hH_eq r).symm] at hcomp
    have hg_eq : α s ^ p + β s ^ p = H s ^ p := by
      rw [hH_eq s, one_div]; exact (Real.rpow_inv_rpow hg_pos.le hp0.ne').symm
    have hcoeff : (1 / p) * (α s ^ p + β s ^ p) ^ (1 / p - 1) *
        (p * α s ^ (p - 1) * α₁ s + p * β s ^ (p - 1) * β₁ s) = H₁ s := by
      dsimp only [H₁]
      rw [hg_eq, ← Real.rpow_mul hs_Hp.le, show p * (1 / p - 1) = 1 - p by field_simp [hp0.ne'],
        show (1 / p) * H s ^ (1 - p) * (p * α s ^ (p - 1) * α₁ s + p * β s ^ (p - 1) * β₁ s) =
          ((1 / p) * p) * (H s ^ (1 - p) * (α s ^ (p - 1) * α₁ s + β s ^ (p - 1) * β₁ s)) by ring,
        one_div_mul_cancel hp0.ne', one_mul]
    rw [hcoeff] at hH_d; exact hs_h.unique hH_d
  have hH₁_d : HasDerivAt H₁ ⟪TauCeti.hessianOperator h y w, w⟫_ℝ 0 :=
    hh₁_d.congr_of_eventuallyEq hh₁_eq.symm
  have hH_d0 : HasDerivAt H (H₁ 0) 0 := by rw [← hh₁_eq.self_of_nhds]; exact hh₁_ev.self_of_nhds
  have hα_d0 : HasDerivAt α (α₁ 0) 0 := by
    simpa [α, u, Optimization.legendreConj_def] using hα₁_ev.self_of_nhds
  have hβ_d0 : HasDerivAt β (β₁ 0) 0 := by
    simpa [β, β₁, v, Optimization.legendreConj_def] using
      hβ₀₁_ev.self_of_nhds.const_mul (t ^ (1 / p))
  have hβ₁_d0 : HasDerivAt β₁ (t ^ (1 / p) * ⟪TauCeti.hessianOperator v y w, w⟫_ℝ) 0 := by
    rw [show v = fun x ↦ (fenchelConjugate (innerₗ E) ψ x).toReal from
      funext (Optimization.legendreConj_def ψ)]
    exact hβ₀₁_d.const_mul (t ^ (1 / p))
  have hterm1 : HasDerivAt (fun s ↦ H s ^ (1 - p)) ((1 - p) * H 0 ^ (1 - p - 1) * H₁ 0) 0 :=
    (Real.hasDerivAt_rpow_const (Or.inl hH0_pos.ne')).comp 0 hH_d0
  have hterm2a : HasDerivAt (fun s ↦ α s ^ (p - 1) * α₁ s)
      (((p - 1) * α 0 ^ (p - 1 - 1) * α₁ 0) * α₁ 0 +
        α 0 ^ (p - 1) * ⟪TauCeti.hessianOperator u y w, w⟫_ℝ) 0 :=
    ((Real.hasDerivAt_rpow_const (Or.inl hα0_pos.ne')).comp 0 hα_d0).mul hα₁_d
  have hterm2b : HasDerivAt (fun s ↦ β s ^ (p - 1) * β₁ s)
      (((p - 1) * β 0 ^ (p - 1 - 1) * β₁ 0) * β₁ 0 +
        β 0 ^ (p - 1) * (t ^ (1 / p) * ⟪TauCeti.hessianOperator v y w, w⟫_ℝ)) 0 :=
    ((Real.hasDerivAt_rpow_const (Or.inl hβ0_pos.ne')).comp 0 hβ_d0).mul hβ₁_d0
  have hhess_eq := hH₁_d.unique (hterm1.mul (hterm2a.add hterm2b))
  set a₀ : ℝ := α 0; set b₀ : ℝ := β 0; set h₀ : ℝ := H 0
  set a₁ : ℝ := α₁ 0; set b₁ : ℝ := β₁ 0
  set a₂ : ℝ := ⟪TauCeti.hessianOperator u y w, w⟫_ℝ
  set b₂ : ℝ := t ^ (1 / p) * ⟪TauCeti.hessianOperator v y w, w⟫_ℝ
  have ha₂_pos : 0 < a₂ := hu_reg.2 y hy w hw
  have hb₂_pos : 0 < b₂ := mul_pos hK_pos (hv_reg.2 y hy w hw)
  have hh₀_p : h₀ ^ p = a₀ ^ p + b₀ ^ p := by
    dsimp only [h₀, a₀, b₀]; rw [hH_eq 0, one_div]
    exact Real.rpow_inv_rpow
      (add_nonneg (Real.rpow_nonneg hα0_pos.le p) (Real.rpow_nonneg hβ0_pos.le p)) hp0.ne'
  have hh₀_rel1 : h₀ ^ (2 * p - 1) * h₀ ^ (1 - p) = h₀ ^ p := by
    rw [← Real.rpow_add hH0_pos]; congr 1; ring
  have hh₀_rel2 : h₀ ^ (2 * p - 1) * (h₀ ^ (1 - p - 1) * h₀ ^ (1 - p)) = 1 := by
    rw [← Real.rpow_add hH0_pos, ← Real.rpow_add hH0_pos,
      show 2 * p - 1 + (1 - p - 1 + (1 - p)) = 0 by ring, Real.rpow_zero]
  have hpow_rel : ∀ z : ℝ, 0 < z →
      z ^ p = z ^ 2 * z ^ (p - 2) ∧ z ^ (p - 1) = z * z ^ (p - 2) ∧
        z ^ (p - 1 - 1) = z ^ (p - 2) := fun z hz ↦
    ⟨by rw [← Real.rpow_natCast z 2, ← Real.rpow_add hz]; congr 1; norm_num,
     by rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hz, Real.rpow_one],
     by congr 1; ring⟩
  obtain ⟨ha₀_p, ha₀_p1, ha₀_p2⟩ := hpow_rel a₀ hα0_pos
  obtain ⟨hb₀_p, hb₀_p1, hb₀_p2⟩ := hpow_rel b₀ hβ0_pos
  set A : ℝ := a₀ ^ (p - 2); set B : ℝ := b₀ ^ (p - 2)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hα0_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hβ0_pos _
  have hquad : h₀ ^ (2 * p - 1) * ⟪TauCeti.hessianOperator h y w, w⟫_ℝ =
      (a₀ ^ 2 * A + b₀ ^ 2 * B) * (a₀ * A * a₂ + b₀ * B * b₂) +
        (p - 1) * (A * B * (b₀ * a₁ - a₀ * b₁) ^ 2) := by
    rw [hhess_eq]; dsimp only [H₁]
    have h1 : h₀ ^ (2 * p - 1) *
        ((1 - p) * h₀ ^ (1 - p - 1) * (h₀ ^ (1 - p) * (a₀ ^ (p - 1) * a₁ + b₀ ^ (p - 1) * b₁)) *
          (a₀ ^ (p - 1) * a₁ + b₀ ^ (p - 1) * b₁) +
          h₀ ^ (1 - p) * (((p - 1) * a₀ ^ (p - 1 - 1) * a₁) * a₁ + a₀ ^ (p - 1) * a₂ +
            (((p - 1) * b₀ ^ (p - 1 - 1) * b₁) * b₁ + b₀ ^ (p - 1) * b₂))) =
        (1 - p) * (h₀ ^ (2 * p - 1) * (h₀ ^ (1 - p - 1) * h₀ ^ (1 - p))) *
          (a₀ ^ (p - 1) * a₁ + b₀ ^ (p - 1) * b₁) ^ 2 +
        (h₀ ^ (2 * p - 1) * h₀ ^ (1 - p)) *
          (((p - 1) * a₀ ^ (p - 1 - 1) * a₁) * a₁ + a₀ ^ (p - 1) * a₂ +
            (((p - 1) * b₀ ^ (p - 1 - 1) * b₁) * b₁ + b₀ ^ (p - 1) * b₂)) := by ring
    rw [h1, hh₀_rel1, hh₀_rel2, hh₀_p, ha₀_p, hb₀_p, ha₀_p1, hb₀_p1, ha₀_p2, hb₀_p2]
    dsimp only [A, B]; ring
  have hp1 : 0 ≤ p - 1 := by linarith
  have hpos_rhs : 0 < (a₀ ^ 2 * A + b₀ ^ 2 * B) * (a₀ * A * a₂ + b₀ * B * b₂) +
      (p - 1) * (A * B * (b₀ * a₁ - a₀ * b₁) ^ 2) := by positivity
  rw [← hquad] at hpos_rhs
  exact pos_of_mul_pos_right hpos_rhs (Real.rpow_pos_of_pos hH0_pos _).le

private lemma strictConvexOn_lpRadialPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    StrictConvexOn ℝ Set.univ (lpRadialPath p φ ψ t) := by
  set h : E → ℝ := lpRadialPath p φ ψ t
  have hconv := convexOn_lpRadialPath hφ hψ hp ht.le
  have hc1 := contDiff_one_lpRadialPath hφ hψ hp ht
  have hreg := hasSmoothPosDefHessianOffZero_lpRadialPath hφ hψ hp ht
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  let γ : ℝ → E := fun s ↦ (1 - s) • x + s • y; let q : ℝ → ℝ := fun s ↦ h (γ s)
  have hq_cont : Continuous q := hc1.continuous.comp
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hq_conv : ∀ u v α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 →
      q (α * u + β * v) ≤ α * q u + β * q v := fun u v α β hα hβ hαβ ↦ by
    have hγ_comb : γ (α * u + β * v) = α • γ u + β • γ v := by
      dsimp only [γ]; rw [show 1 - (α * u + β * v) = α * (1 - u) + β * (1 - v) by linarith]; module
    simpa [q, h, hγ_comb, smul_eq_mul] using hconv.2 (mem_univ (γ u)) (mem_univ (γ v)) hα hβ hαβ
  have hγ_inj : Function.Injective γ := fun s₁ s₂ heq ↦ by
    have hsub : (s₁ - s₂) • (y - x) = 0 := by
      have h1 : γ s₁ - γ s₂ = 0 := sub_eq_zero.mpr heq
      rwa [show γ s₁ - γ s₂ = (s₁ - s₂) • (y - x) by dsimp only [γ]; module] at h1
    rcases smul_eq_zero.mp hsub with hs0 | hyx0
    · exact sub_eq_zero.mp hs0
    · exact absurd (sub_eq_zero.mp hyx0) hxy.symm
  have hq_strict_seg : ∀ u v : ℝ, u < v → (∀ s ∈ Set.Ioo u v, γ s ≠ 0) →
      StrictConvexOn ℝ (Set.Icc u v) q := fun u v huv hne0 ↦ by
    refine strictConvexOn_of_deriv2_pos (convex_Icc u v) hq_cont.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hγs_ne : γ s ≠ 0 := hne0 s hs
    obtain ⟨f₁, hf₁_ev, hf₁_d⟩ := hasDerivAt_second_line (w := y - x)
      ((hreg.1 (γ s) hγs_ne).contDiffAt (isOpen_compl_singleton.mem_nhds hγs_ne))
    have hshift : ∀ r : ℝ, q (s + r) = h (γ s + r • (y - x)) := fun r ↦ by
      dsimp only [q, γ]; congr 1; module
    have hderiv_ev : ∀ᶠ r in 𝓝 s, deriv q r = f₁ (r - s) := by
      have h_sub : Tendsto (fun r : ℝ ↦ r - s) (𝓝 s) (𝓝 0) := by
        simpa only [id_eq, sub_self] using
          (tendsto_id : Tendsto id (𝓝 s) (𝓝 s)).sub (tendsto_const_nhds (x := s))
      filter_upwards [h_sub.eventually hf₁_ev] with r hr
      have hd_shift : HasDerivAt (fun τ ↦ q (s + τ)) (f₁ (r - s)) (r - s) := by
        simpa only [hshift] using hr
      have hd_r : HasDerivAt q (f₁ (r - s)) r := by
        have hcomp := hd_shift.comp r ((hasDerivAt_id r).sub_const s)
        rw [show ((fun τ ↦ q (s + τ)) ∘ fun x ↦ id x - s) = q by funext x; simp] at hcomp
        simpa using hcomp
      exact hd_r.deriv
    have hderiv2 : HasDerivAt (deriv q) (⟪TauCeti.hessianOperator h (γ s) (y - x), y - x⟫_ℝ) s := by
      have hg : HasDerivAt (fun r : ℝ ↦ r - s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
      have hf₁_d' : HasDerivAt f₁
          (⟪TauCeti.hessianOperator h (γ s) (y - x), y - x⟫_ℝ) (s - s) :=
        (sub_self s).symm ▸ hf₁_d
      simpa [Function.comp_def] using
        (hf₁_d'.comp (h := fun r : ℝ ↦ r - s) s hg).congr_of_eventuallyEq hderiv_ev
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hderiv2.deriv]
    exact hreg.2 (γ s) hγs_ne (y - x) (sub_ne_zero.mpr hxy.symm)
  have ha_eq : a = 1 - b := by linarith
  simp only [smul_eq_mul]
  rw [show h (a • x + b • y) = q b by simp [q, γ, ha_eq],
    show a * h x + b * h y = (1 - b) * q 0 + b * q 1 by simp [q, γ, ha_eq]]
  by_cases hex0 : ∃ s₀ ∈ Set.Ioo (0 : ℝ) 1, γ s₀ = 0
  · obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hex0
    have hstrict_L := hq_strict_seg 0 s₀ hs₀_mem.1 fun s hs h0 ↦
      ne_of_lt hs.2 (hγ_inj (h0.trans hs₀_eq.symm))
    have hstrict_R := hq_strict_seg s₀ 1 hs₀_mem.2 fun s hs h0 ↦
      ne_of_gt hs.1 (hγ_inj (h0.trans hs₀_eq.symm))
    have hqs₀_le : q s₀ ≤ (1 - s₀) * q 0 + s₀ * q 1 := by
      simpa using hq_conv 0 1 (1 - s₀) s₀ (sub_nonneg.mpr hs₀_mem.2.le) hs₀_mem.1.le
        (sub_add_cancel 1 s₀)
    rcases lt_trichotomy b s₀ with hbs | rfl | hsb
    · set θ : ℝ := b / s₀
      have hθ_pos : 0 < θ := div_pos hb hs₀_mem.1
      have h1θ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hs₀_mem.1).mpr hbs)
      have hb_comb : (1 - θ) * (0 : ℝ) + θ * s₀ = b := by
        dsimp only [θ]; field_simp [hs₀_mem.1.ne']; ring
      have h1 := hstrict_L.2 ⟨le_rfl, hs₀_mem.1.le⟩ ⟨hs₀_mem.1.le, le_rfl⟩ hs₀_mem.1.ne
        h1θ_pos hθ_pos (sub_add_cancel 1 θ)
      simp only [smul_eq_mul] at h1; rw [hb_comb] at h1
      have hθs₀ : θ * s₀ = b := div_mul_cancel₀ b hs₀_mem.1.ne'
      have hmul := mul_le_mul_of_nonneg_left hqs₀_le hθ_pos.le
      rw [show θ * ((1 - s₀) * q 0 + s₀ * q 1) = (θ - θ * s₀) * q 0 + (θ * s₀) * q 1 by ring,
        hθs₀] at hmul
      linarith
    · have hqs₀_zero : q b = 0 := by simpa [q] using (hs₀_eq ▸ lpRadialPath_zero hφ hψ hp t)
      have hq0_eq : q 0 = h x := by simp [q, γ]
      have hq1_eq : q 1 = h y := by simp [q, γ]
      have hq0_nn : 0 ≤ q 0 := hq0_eq ▸ lpRadialPath_nonneg hφ hψ ht.le x
      have hq1_nn : 0 ≤ q 1 := hq1_eq ▸ lpRadialPath_nonneg hφ hψ ht.le y
      by_cases hx0 : x = 0
      · have hqy_pos : 0 < q 1 := hq1_eq ▸
          lpRadialPath_pos_of_ne_zero hφ hψ ht.le (fun hy0 ↦ hxy (hx0.trans hy0.symm))
        nlinarith
      · have hqx_pos : 0 < q 0 := hq0_eq ▸ lpRadialPath_pos_of_ne_zero hφ hψ ht.le hx0
        nlinarith
    · set θ : ℝ := (b - s₀) / (1 - s₀)
      have h1s₀_pos : 0 < 1 - s₀ := sub_pos.mpr hs₀_mem.2
      have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hsb) h1s₀_pos
      have h1θ_pos : 0 < 1 - θ := sub_pos.mpr (by rw [div_lt_one h1s₀_pos]; linarith)
      have hb_comb : (1 - θ) * s₀ + θ * (1 : ℝ) = b := by
        dsimp only [θ]; field_simp [h1s₀_pos.ne']; ring
      have h1 := hstrict_R.2 ⟨le_rfl, hs₀_mem.2.le⟩ ⟨hs₀_mem.2.le, le_rfl⟩
        (ne_of_lt hs₀_mem.2) h1θ_pos hθ_pos (sub_add_cancel 1 θ)
      simp only [smul_eq_mul] at h1; rw [hb_comb] at h1
      have h1θ_eq : 1 - θ = (1 - b) / (1 - s₀) := by
        dsimp only [θ]; field_simp [h1s₀_pos.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left hqs₀_le h1θ_pos.le
      have hc1 : (1 - θ) * (1 - s₀) = 1 - b := by
        rw [h1θ_eq]; exact div_mul_cancel₀ (1 - b) h1s₀_pos.ne'
      have hexp : (1 - θ) * ((1 - s₀) * q 0 + s₀ * q 1) + θ * q 1 = (1 - b) * q 0 + b * q 1 := by
        calc (1 - θ) * ((1 - s₀) * q 0 + s₀ * q 1) + θ * q 1
            = ((1 - θ) * (1 - s₀)) * q 0 + ((1 - θ) * s₀ + θ) * q 1 := by ring
          _ = (1 - b) * q 0 + b * q 1 := by rw [hc1, show (1 - θ) * s₀ + θ = b by linarith]
      linarith
  · push Not at hex0
    have h1 := (hq_strict_seg 0 1 zero_lt_one hex0).2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_ne_one (show 0 < 1 - b by linarith) hb (sub_add_cancel 1 b)
    simpa [smul_eq_mul] using h1

/-- For $\varphi, \psi \in \mathscr{L}_0'$, $p > 1$, and $t > 0$, the extended-real $L_p$ radial
path $y \mapsto (h_t(y) : \overline{\mathbb{R}})$ belongs to $\mathscr{L}_0'$. -/
theorem inClassL0Prime_coe_lpRadialPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    InClassL0Prime (fun y : E ↦ (lpRadialPath p φ ψ t y : EReal)) := by
  have hc1 := contDiff_one_lpRadialPath hφ hψ hp ht
  have hsup := isSupercoercive_lpRadialPath hφ hψ hp ht.le
  have hL0 : InClassL0 (fun y : E ↦ (lpRadialPath p φ ψ t y : EReal)) :=
    ⟨inGamma0_coe_of_differentiable_convexOn (hc1.differentiable one_ne_zero)
      (convexOn_lpRadialPath hφ hψ hp ht.le), hsup.isCoercive,
      fun y ↦ EReal.coe_nonneg.mpr (lpRadialPath_nonneg hφ hψ ht.le y),
      by dsimp only; rw [lpRadialPath_zero hφ hψ hp t, EReal.coe_zero]⟩
  have htoReal : (fun y : E ↦ ((lpRadialPath p φ ψ t y : EReal)).toReal) = lpRadialPath p φ ψ t :=
    funext fun _ ↦ EReal.toReal_coe _
  refine ⟨hL0, fun _ ↦ EReal.coe_ne_top _, ?_, ?_, ?_, hsup⟩
  · rw [htoReal]; exact hc1
  · rw [htoReal]; exact hasSmoothPosDefHessianOffZero_lpRadialPath hφ hψ hp ht
  · rw [htoReal]; exact strictConvexOn_lpRadialPath hφ hψ hp ht

/-- **Lemma 2.4 (`\label{lem:phitleg}`, Part I)**: For $\varphi, \psi \in \mathscr{L}_0'$,
$p > 1$, and $t > 0$, the $L_p$ Asplund perturbation path
$\varphi_t = \varphi \Box_p (\psi \cdot_p t)$ belongs to $\mathscr{L}_0'$. -/
theorem inClassL0Prime_lpAsplundPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    InClassL0Prime (lpAsplundPath p φ ψ t) := by
  rw [lpAsplundPath_eq_fenchelConjugate_lpRadialPath hφ hψ hp ht.le]
  exact inClassL0Prime_fenchelConjugate (inClassL0Prime_coe_lpRadialPath hφ hψ hp ht)

/-- Dual identity $\varphi_t^* = h_t$ for all $t \ge 0$. -/
theorem legendreConj_lpAsplundPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    legendreConj (lpAsplundPath p φ ψ t) = lpRadialPath p φ ψ t := by
  have hGamma0 : InGamma0 (fun y : E ↦ (lpRadialPath p φ ψ t y : EReal)) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [coe_lpRadialPath_zero_eq_fenchelConjugate hφ ψ hp]
      exact hφ.inClassL0.inGamma0.fenchelConjugate
    · exact (inClassL0Prime_coe_lpRadialPath hφ hψ hp ht_pos).inClassL0.inGamma0
  funext y
  rw [Optimization.legendreConj_def, lpAsplundPath_eq_fenchelConjugate_lpRadialPath hφ hψ hp ht,
    fenchelConjugate_biconjugate_eq_of_inGamma0 hGamma0, EReal.toReal_coe]

/-- **Lemma 2.4 (`\label{lem:phitleg}`, Part II)**: For $\varphi, \psi \in \mathscr{L}_0'$,
$p > 1$, and $t > 0$, both $(E, \varphi_t)$ and $(E, \varphi_t^*)$ are Legendre-type convex
pairs. -/
theorem isLegendrePair_lpAsplundPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    IsLegendrePair Set.univ (fun x : E ↦ (lpAsplundPath p φ ψ t x).toReal) ∧
      IsLegendrePair Set.univ (legendreConj (lpAsplundPath p φ ψ t)) := by
  have hφt := inClassL0Prime_lpAsplundPath hφ hψ hp ht
  have hφt_star := inClassL0Prime_fenchelConjugate hφt
  have mkPair : ∀ {u : E → EReal}, InClassL0Prime u →
      IsLegendrePair Set.univ (fun x : E ↦ (u x).toReal) := fun hu ↦
    ⟨convex_univ, isOpen_univ, Set.univ_nonempty,
      fun x _ ↦ hu.contDiff_one.differentiable one_ne_zero x, hu.strictConvexOn,
      fun _ _ x₀ hx₀ _ ↦ by rw [frontier_univ] at hx₀; exact hx₀.elim⟩
  refine ⟨mkPair hφt, ?_⟩
  rw [show legendreConj (lpAsplundPath p φ ψ t) =
      fun y : E ↦ (fenchelConjugate (innerₗ E) (lpAsplundPath p φ ψ t) y).toReal from
    funext fun y ↦ Optimization.legendreConj_def _ y]
  exact mkPair hφt_star

end LpAsplundPathRegularity

/-! ### 7. Admissible Perturbation Lower Bound -/

section AdmissibleBound

private lemma tendsto_legendreConj_rpow_smul_neg_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → EReal}
    (hφ : InClassL0Prime φ) {p : ℝ} (hp : 1 < p) (y : E) :
    Tendsto (fun t : ℝ ↦ (legendreConj φ (t • (-y))) ^ p / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hp0 : 0 < p := by linarith
  have hu_c1 : ContDiff ℝ 1 (legendreConj φ) := (inClassL0Prime_fenchelConjugate hφ).contDiff_one
  have hu0_grad : fderiv ℝ (legendreConj φ) 0 = 0 := by
    have hd := (hu_c1.differentiable one_ne_zero 0).hasGradientAt.hasFDerivAt.fderiv
    rw [gradient_legendreConj_zero_of_inClassL0Prime hφ, map_zero] at hd; exact hd
  have hu_line : Tendsto (fun t : ℝ ↦ legendreConj φ (t • (-y)) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hd0 : HasFDerivAt (legendreConj φ) (0 : E →L[ℝ] ℝ) ((0 : ℝ) • (-y)) := by
      rw [zero_smul, ← hu0_grad]; exact (hu_c1.differentiable one_ne_zero 0).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ legendreConj φ (t • (-y))) 0 0 := by
      have hcomp := (hd0.comp (0 : ℝ)
        (by simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (-y) :
          HasDerivAt (fun t : ℝ ↦ t • (-y)) (-y) 0).hasFDerivAt).hasDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.zero_comp, zero_apply] using hcomp
    refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦ (Set.mem_Ioi.mp hs).ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    simp only [slope, sub_zero, vsub_eq_sub, zero_smul, legendreConj_zero_of_inClassL0Prime hφ,
      smul_eq_mul, div_eq_inv_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_line ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg (Real.rpow_nonneg (legendreConj_nonneg_of_inClassL0Prime hφ _) p) ht.le
  · filter_upwards [self_mem_nhdsWithin, hu_line.eventually (gt_mem_nhds zero_lt_one),
      Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t (ht : 0 < t) hlt ht1
    refine div_le_div_of_nonneg_right ?_ ht.le
    by_cases hu0 : legendreConj φ (t • (-y)) = 0
    · rw [hu0, Real.zero_rpow hp0.ne']
    · have hu_pos : 0 < legendreConj φ (t • (-y)) :=
        lt_of_le_of_ne (legendreConj_nonneg_of_inClassL0Prime hφ _) (Ne.symm hu0)
      calc (legendreConj φ (t • (-y))) ^ p ≤ (legendreConj φ (t • (-y))) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hu_pos
              ((((div_lt_iff₀ ht).mp hlt).le.trans_eq (one_mul t)).trans ht1.2.le) hp.le
        _ = legendreConj φ (t • (-y)) := Real.rpow_one _

/-- **Equation (2.5)**: If $\varphi, \psi \in \mathscr{L}_0'$ and
$g = e^{-\psi}$ is an admissible $p$-perturbation of $f = e^{-\varphi}$ ($p > 1$), then there
exists $c > 0$ such that $(\varphi^*(y))^p \ge c(\psi^*(y))^p$ for all $y \in E$. -/
theorem exists_pos_mul_rpow_le_of_isAdmissiblePerturbation {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ)
    {p : ℝ} (hp : 1 < p) (hadm : IsAdmissiblePerturbation p φ ψ) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : E, c * (legendreConj ψ y) ^ p ≤ (legendreConj φ y) ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨_, _, c, hc, hconv⟩ := hadm
  refine ⟨c, hc, fun y ↦ ?_⟩
  let G : E → ℝ := fun z ↦ (legendreConj φ z) ^ p - c * (legendreConj ψ z) ^ p
  have hG0 : G 0 = 0 := by
    simp [G, legendreConj_zero_of_inClassL0Prime hφ, legendreConj_zero_of_inClassL0Prime hψ,
      Real.zero_rpow hp0.ne']
  have hG_lim : Tendsto (fun t : ℝ ↦ G (t • (-y)) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [show (fun t : ℝ ↦ G (t • (-y)) / t) =
        fun t : ℝ ↦ (legendreConj φ (t • (-y))) ^ p / t -
          c * ((legendreConj ψ (t • (-y))) ^ p / t) by funext t; dsimp only [G]; ring]
    simpa using (tendsto_legendreConj_rpow_smul_neg_div hφ hp y).sub
      ((tendsto_legendreConj_rpow_smul_neg_div hψ hp y).const_mul c)
  have hGy_nonneg : 0 ≤ G y := by
    have hneg := hG_lim.neg; rw [neg_zero] at hneg
    refine le_of_tendsto hneg ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    set a : ℝ := t / (1 + t); set b : ℝ := 1 / (1 + t)
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp; ring
    have hcomb : a • y + b • (t • (-y)) = 0 := by
      rw [show a • y + b • (t • (-y)) = (a - b * t) • y by dsimp only [a, b]; module,
        show a - b * t = 0 by dsimp only [a, b]; field_simp; ring, zero_smul]
    have hpt := hconv.2 (mem_univ y) (mem_univ (t • (-y)))
      (div_pos ht (by linarith)).le (one_div_pos.mpr (by linarith)).le hab
    change G (a • y + b • (t • (-y))) ≤ a * G y + b * G (t • (-y)) at hpt
    rw [hcomb, hG0] at hpt
    have hmul : 0 ≤ t * G y + G (t • (-y)) := by
      have h2 := mul_le_mul_of_nonneg_left hpt (by positivity : 0 ≤ 1 + t)
      have h3 : (1 + t) * (a * G y + b * G (t • (-y))) = t * G y + G (t • (-y)) := by
        dsimp only [a, b]; field_simp
      linarith
    rw [neg_le, le_div_iff₀ ht]; linarith
  dsimp only [G] at hGy_nonneg; linarith
end AdmissibleBound
end Papers.arxiv_2607_07094
