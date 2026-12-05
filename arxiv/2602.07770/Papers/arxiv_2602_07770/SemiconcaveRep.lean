module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.Defs
public import Papers.arxiv_2602_07770.GradientConvergence

import PaperLib.Analysis.Convex.SemiconvexGradientBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Semiconcave Representation and Discrete Approximation

Formalization of Section 2 representation theory for Lipschitz semiconcave functions (Theorem
2.1) and countable discrete approximation (Proposition 2.1) from
*Structure Preserving Approximation of Semiconcave Functions* (`arXiv:2602.07770v2`) in Lean
with standard Lean axioms, building on `Papers.«arxiv-2602.07770».GradientConvergence`.

## Main declarations

* `Papers.«arxiv-2602.07770».uncountable_closure_of_isPaperDomain`,
  `Papers.«arxiv-2602.07770».exists_c2_family_of_isSemiConcaveOn`,
  `Papers.«arxiv-2602.07770».isSemiConcaveOn_of_c2_family`,
  `Papers.«arxiv-2602.07770».semiConcave_representation_iff`:
  equivalence between Lipschitz semiconcavity and bounded `C²` infima (`Theorem 2.1`).
* `Papers.«arxiv-2602.07770».discrete_semiconcave_representation_of_family`,
  `Papers.«arxiv-2602.07770».discrete_semiconcave_representation`,
  `Papers.«arxiv-2602.07770».not_differentiableOn_canonical_discrete_approx_zero`,
  `Papers.«arxiv-2602.07770».exists_canonical_discrete_approx_zero_not_differentiableOn`:
  countable discrete representation (`Proposition 2.1`) and `C¹(K)` counterexample for `v = 0`.

## Source correspondence

* Theorem 2.1 (`theo:SemiConcaveRepresentation`, lines 288–326 of
  `main.tex`, `arXiv:2602.07770v2`):
  `uncountable_closure_of_isPaperDomain`, `exists_c2_family_of_isSemiConcaveOn`,
  `isSemiConcaveOn_of_c2_family`, `semiConcave_representation_iff`.
* Proposition 2.1 (`prop:discreteRep`, lines 331–374; `(2.3)`/`eq:kk3` at line 336 and proof
  line 361; `(2.5)`/`eq:kk333` at line 344 and proof lines 365, 373):
  `discrete_semiconcave_representation_of_family`, `discrete_semiconcave_representation`,
  `not_differentiableOn_canonical_discrete_approx_zero`,
  `exists_canonical_discrete_approx_zero_not_differentiableOn`.

## Formalization notes

* Equation `eq:kk3` (`prop:discreteRep`, line 336 of `main.tex`, `arXiv:2602.07770v2`) writes
  `‖∇ v_n - ∇ v‖_{W^{1,p}(Ω)}` where the gradient `L^p(Ω)` norm (or `‖v_n - v‖_{W^{1,p}(Ω)}`)
  is meant (proof line 361).
* Equation `eq:kk333` (`prop:discreteRep`, lines 344–346 and 373; cf. `W^{1,∞}(K)` at proof line
  365) claims `v_n → v` in `C¹(K)` whenever `D^+ v(x)` is a singleton on `K`, whereas canonical
  `C²` minima `v_n` need not be differentiable on `K`
  (`not_differentiableOn_canonical_discrete_approx_zero`,
  `exists_canonical_discrete_approx_zero_not_differentiableOn`); the repaired statement holds in
  `W^{1,∞}(K)` and uniformly over differentiability points.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Representation theorem -/

section Representation

/-- When `0 < d`, the closure of any admissible domain in `ℝ^d` is uncountable. -/
theorem uncountable_closure_of_isPaperDomain {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) :
    Uncountable (closure Ω) := by
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ.isOpen x₀ hx₀
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let injMap : ℝ → closure Ω := fun t ↦
    ⟨x₀ + ((r / 2) * (t / (1 + |t|))) • e, subset_closure (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        he, mul_one, abs_mul, abs_of_pos (half_pos hr)]
      have hdiv : |t / (1 + |t|)| < 1 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |t|), div_lt_one (by positivity)]
        linarith
      nlinarith))⟩
  refine Function.Injective.uncountable (α := ℝ) (f := injMap) fun t₁ t₂ h ↦ ?_
  have h1 := congrArg (fun z ↦ ⟪e, z.1 - x₀⟫_ℝ) h
  simp only [injMap, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
    one_pow, mul_one] at h1
  have hfrac : t₁ / (1 + |t₁|) = t₂ / (1 + |t₂|) := mul_left_cancel₀ (half_pos hr).ne' h1
  have hd1 : 0 < 1 + |t₁| := by positivity
  have hd2 : 0 < 1 + |t₂| := by positivity
  have hcross : t₁ * (1 + |t₂|) = t₂ * (1 + |t₁|) := (div_eq_div_iff hd1.ne' hd2.ne').1 hfrac
  by_cases ht1 : 0 ≤ t₁
  · have ht2 : 0 ≤ t₂ := by
      by_contra hlt; push Not at hlt
      nlinarith [mul_nonneg ht1 hd2.le, mul_neg_of_neg_of_pos hlt hd1]
    rw [abs_of_nonneg ht1, abs_of_nonneg ht2] at hcross; linarith
  · push Not at ht1
    have ht2 : t₂ < 0 := by
      by_contra hle; push Not at hle
      nlinarith [mul_neg_of_neg_of_pos ht1 hd2, mul_nonneg hle hd1.le]
    rw [abs_of_neg ht1, abs_of_neg ht2] at hcross; linarith

private def quadRep {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y p : EuclideanSpace ℝ (Fin d)) (C : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v y + ⟪p, x - y⟫_ℝ + (C / 2) * ‖x - y‖ ^ 2

private lemma contDiff_quadRep {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y p : EuclideanSpace ℝ (Fin d)) (C : ℝ) :
    ContDiff ℝ ⊤ (quadRep v y p C) :=
  (contDiff_const.add ((innerSL ℝ p).contDiff.comp (contDiff_id.sub contDiff_const))).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))

private lemma fderiv_quadRep {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y p x : EuclideanSpace ℝ (Fin d)) (C : ℝ) :
    fderiv ℝ (quadRep v y p C) x = innerSL ℝ (p + C • (x - y)) := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - y)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const y
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ v y + ⟪p, z - y⟫_ℝ)
      (innerSL ℝ p) x := by simpa using ((innerSL ℝ p).hasFDerivAt.comp x hsub).const_add (v y)
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (C / 2) * ‖z - y‖ ^ 2)
      (innerSL ℝ (C • (x - y))) x :=
    ((((hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt).comp x hsub).const_mul
      (C / 2)).congr_fderiv (by
        ext w
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        ring)
  exact ((h1.add h2).congr_fderiv (by ext w; simp [map_add])).fderiv

private lemma iteratedFDeriv_two_quadRep {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y p x : EuclideanSpace ℝ (Fin d)) (C : ℝ) (m : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 (quadRep v y p C) x m = C * ⟪m 0, m 1⟫_ℝ := by
  rw [iteratedFDeriv_two_apply]
  have hfd : fderiv ℝ (quadRep v y p C) = fun z ↦ innerSL ℝ (p + C • (z - y)) :=
    funext fun z ↦ fderiv_quadRep v y p z C
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ p + C • (z - y))
      (C • ContinuousLinearMap.id ℝ _) x := by
    simpa using (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul C).const_add p
  have hlin : HasFDerivAt (fun z ↦ innerSL ℝ (p + C • (z - y)))
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).comp (C • ContinuousLinearMap.id ℝ _)) x :=
    (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin d)))).comp x h1
  rw [hfd, hlin.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, real_inner_smul_left]

private lemma norm_iteratedFDeriv_two_quadRep_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y p x : EuclideanSpace ℝ (Fin d)) {C : ℝ} (hC : 0 ≤ C) :
    ‖iteratedFDeriv ℝ 2 (quadRep v y p C) x‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound (f := iteratedFDeriv ℝ 2 (quadRep v y p C) x)
    hC fun m ↦ ?_
  rw [iteratedFDeriv_two_quadRep, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC,
    show ∏ i : Fin 2, ‖m i‖ = ‖m 0‖ * ‖m 1‖ by simp [Fin.prod_univ_two]]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hC

/-- **Representation theorem (forward direction)**: every continuous, Lipschitz, `C`-semiconcave
function on an admissible domain `Ω` is the pointwise infimum on `closure Ω` of a family of
`C²(closure Ω)` functions indexed by `closure Ω`, uniformly bounded in `C¹(closure Ω)` and with
Hessian norms uniformly bounded by `C`. -/
theorem exists_c2_family_of_isSemiConcaveOn {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hC : 0 ≤ C) (hv_cont : ContinuousOn v (closure Ω))
    (hv_lip : LipschitzOnWith L v Ω) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) :
    ∃ φ : ↥(closure Ω) → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) ∧
      (∃ M : ℝ, ∀ i, ∀ x ∈ closure Ω,
        |φ i x| ≤ M ∧ ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ M) ∧
      (∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x‖ ≤ C) ∧
      (∀ x ∈ closure Ω, BddBelow (Set.range fun i ↦ φ i x) ∧ v x = ⨅ i, φ i x) := by
  have hpar := exists_paraboloid_bound_closure_of_isSemiConcaveOn hΩ.isOpen hv_cont hv_lip hv_sc
  choose p hp_norm hp_le using fun y : ↥(closure Ω) ↦ hpar y.1 y.2
  let φ : ↥(closure Ω) → EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ quadRep v y.1 (p y) C
  obtain ⟨Mv, hMv⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hv_cont
  obtain ⟨R, hR⟩ := hΩ.isCompact_closure.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let diamBound : ℝ := 2 * R
  let M : ℝ := max (|Mv| + (L : ℝ) * diamBound + (C / 2) * diamBound ^ 2)
    ((L : ℝ) + C * diamBound)
  have hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ diamBound := fun x hx y hy ↦ by
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ R + R := add_le_add hxR hyR
      _ = diamBound := by ring
  refine ⟨φ, fun i ↦ ((contDiff_quadRep v i.1 (p i) C).of_le le_top).contDiffOn,
      ⟨M, fun i x hx ↦ ⟨?_, ?_⟩⟩, fun i x hx ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hxy := hdiam x hx i.1 i.2
    have h1 : |v i.1| ≤ |Mv| := (hMv i.1 i.2).trans (le_abs_self Mv)
    have h2 : |⟪p i, x - i.1⟫_ℝ| ≤ (L : ℝ) * diamBound :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hp_norm i) hxy (norm_nonneg _) L.2)
    have h3 : |(C / 2) * ‖x - i.1‖ ^ 2| ≤ (C / 2) * diamBound ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]; gcongr
    have h123 : |φ i x| ≤ |v i.1| + |⟪p i, x - i.1⟫_ℝ| + |(C / 2) * ‖x - i.1‖ ^ 2| :=
      calc |φ i x| ≤ |v i.1 + ⟪p i, x - i.1⟫_ℝ| + |(C / 2) * ‖x - i.1‖ ^ 2| := abs_add_le _ _
        _ ≤ |v i.1| + |⟪p i, x - i.1⟫_ℝ| + |(C / 2) * ‖x - i.1‖ ^ 2| := by
            gcongr; exact abs_add_le _ _
    linarith [le_max_left (|Mv| + (L : ℝ) * diamBound + (C / 2) * diamBound ^ 2)
      ((L : ℝ) + C * diamBound)]
  · rw [((contDiff_quadRep v i.1 (p i) C).differentiable (by simp)
      x).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hΩ.uniqueDiffOn_closure x hx), fderiv_quadRep]
    have hinner_norm : ‖innerSL ℝ (p i + C • (x - i.1))‖ ≤ ‖p i + C • (x - i.1)‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
        rw [innerSL_apply_apply, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ w
    have hxy := hdiam x hx i.1 i.2
    calc ‖innerSL ℝ (p i + C • (x - i.1))‖ ≤ ‖p i‖ + ‖C • (x - i.1)‖ :=
          hinner_norm.trans (norm_add_le _ _)
      _ = ‖p i‖ + C * ‖x - i.1‖ := by rw [norm_smul, Real.norm_of_nonneg hC]
      _ ≤ (L : ℝ) + C * diamBound := by gcongr; exact hp_norm i
      _ ≤ M := le_max_right _ _
  · rw [iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure
      ((contDiff_quadRep v i.1 (p i) C).of_le le_top).contDiffAt hx]
    exact norm_iteratedFDeriv_two_quadRep_le v i.1 (p i) x hC
  · exact ⟨v x, by rintro _ ⟨i, rfl⟩; exact hp_le i x hx⟩
  · have : Nonempty ↥(closure Ω) := ⟨⟨x, hx⟩⟩
    exact le_antisymm (le_ciInf fun i ↦ hp_le i x hx)
      ((ciInf_le ⟨v x, by rintro _ ⟨i, rfl⟩; exact hp_le i x hx⟩ ⟨x, hx⟩).trans_eq
        (by simp [φ, quadRep]))

/-- Pointwise supremum of a family of convex functions is convex when bounded above pointwise. -/
private lemma convexOn_iSup {E I : Type*} [AddCommMonoid E] [Module ℝ E] [Nonempty I]
    {s : Set E} {g : I → E → ℝ} (hg : ∀ i, ConvexOn ℝ s (g i))
    (hbdd : ∀ x ∈ s, BddAbove (Set.range fun i ↦ g i x)) :
    ConvexOn ℝ s (fun x ↦ ⨆ i, g i x) :=
  ⟨(hg (Classical.arbitrary I)).1, fun x hx y hy a b ha hb hab ↦ ciSup_le fun i ↦
    ((hg i).2 hx hy ha hb hab).trans (by
      gcongr; exacts [le_ciSup (hbdd x hx) i, le_ciSup (hbdd y hy) i])⟩

/-- **Representation theorem (backward direction)**: if `v` is the pointwise infimum on
`closure Ω` of a family of `C²(closure Ω)` functions with uniformly bounded first derivatives on
`closure Ω` and Hessians bounded by `C`, then `v` is continuous and Lipschitz on `closure Ω` and
`C`-semiconcave on `Ω`. -/
theorem isSemiConcaveOn_of_c2_family {d : ℕ} {C : ℝ} {L : ℝ≥0} {I : Type*} [Nonempty I]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω)
    (hφ_c2 : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω))
    (hφ_lip : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L)
    (hφ_hess : ∀ i, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 (φ i) x‖ ≤ C)
    (hφ_bdd : ∀ x ∈ closure Ω, BddBelow (Set.range fun i ↦ φ i x))
    (hv_eq : ∀ x ∈ closure Ω, v x = ⨅ i, φ i x) :
    ContinuousOn v (closure Ω) ∧ LipschitzOnWith L v (closure Ω) ∧
      TauCeti.IsSemiConcaveOn C Ω v := by
  have hlip_i : ∀ i, LipschitzOnWith L (φ i) (closure Ω) := fun i ↦
    hΩ.convex_closure.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx ↦ ((hφ_c2 i).differentiableOn (by norm_num) x hx).hasFDerivWithinAt)
      (fun x hx ↦ by
        change (‖fderivWithin ℝ (φ i) (closure Ω) x‖₊ : ℝ) ≤ L; simpa using hφ_lip i x hx)
  have hv_lip : LipschitzOnWith L v (closure Ω) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hxy : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, v a - v b ≤ L * ‖a - b‖ := fun a ha b hb ↦ by
      rw [hv_eq a ha, hv_eq b hb]
      have h2 : (⨅ j, φ j a) - L * ‖a - b‖ ≤ ⨅ i, φ i b := le_ciInf fun i ↦ by
        have hli := (hlip_i i).dist_le_mul a ha b hb
        rw [Real.dist_eq, dist_eq_norm] at hli
        linarith [ciInf_le (hφ_bdd a ha) i, (le_abs_self _).trans hli]
      linarith
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    exact ⟨by have := hxy y hy x hx; rw [norm_sub_rev] at this; linarith, hxy x hx y hy⟩
  have hsc_i : ∀ i, TauCeti.IsSemiConcaveOn C Ω (φ i) := fun i ↦ by
    have hneg : TauCeti.IsSemiConvexOn C Ω (-φ i) := by
      refine TauCeti.isSemiConvexOn_of_fderiv_two_ge hΩ.convex hΩ.isOpen
        ((hφ_c2 i).neg.mono subset_closure) fun x hx w ↦ ?_
      have hfd1 : fderiv ℝ (-φ i) =ᶠ[𝓝 x] -fderiv ℝ (φ i) :=
        eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun _ _ ↦ fderiv_neg
      rw [hfd1.fderiv_eq, fderiv_neg, neg_apply, neg_apply]
      have happ : fderiv ℝ (fderiv ℝ (φ i)) x w w = iteratedFDeriv ℝ 2 (φ i) x ![w, w] := by
        rw [iteratedFDeriv_two_apply]; rfl
      have hnorm : ‖iteratedFDeriv ℝ 2 (φ i) x ![w, w]‖ ≤ C * ‖w‖ ^ 2 := by
        calc ‖iteratedFDeriv ℝ 2 (φ i) x ![w, w]‖
            ≤ ‖iteratedFDeriv ℝ 2 (φ i) x‖ * ∏ j : Fin 2, ‖(![w, w] : Fin 2 → _) j‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ C * (‖w‖ * ‖w‖) := by
              simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]
              exact mul_le_mul_of_nonneg_right (hφ_hess i x hx)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = C * ‖w‖ ^ 2 := by ring
      linarith [(abs_le.1 (Real.norm_eq_abs _ ▸ happ ▸ hnorm)).2]
    simpa using hneg.neg
  have hbdd_sup : ∀ x ∈ Ω, BddAbove (Set.range fun i ↦ (C / 2) * ‖x‖ ^ 2 - φ i x) :=
    fun x hx ↦ let ⟨m, hm⟩ := hφ_bdd x (subset_closure hx)
      ⟨(C / 2) * ‖x‖ ^ 2 - m, by rintro _ ⟨i, rfl⟩; linarith [hm ⟨i, rfl⟩]⟩
  have hsup_eq : ∀ x ∈ Ω, (C / 2) * ‖x‖ ^ 2 - v x = ⨆ i, ((C / 2) * ‖x‖ ^ 2 - φ i x) :=
    fun x hx ↦ by
      rw [hv_eq x (subset_closure hx)]
      refine le_antisymm ?_ (ciSup_le fun i ↦ sub_le_sub_left
        (ciInf_le (hφ_bdd x (subset_closure hx)) i) _)
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      exact le_ciInf fun i ↦ by
        rw [sub_le_iff_le_add', ← sub_le_iff_le_add]; exact le_ciSup (hbdd_sup x hx) i
  rw [TauCeti.isSemiConcaveOn_iff_convexOn hΩ.isOpen hΩ.convex]
  exact ⟨hv_lip.continuousOn, hv_lip,
    (convexOn_iSup (fun i ↦ (hsc_i i).convexOn_half_mul_norm_sq_sub hΩ.convex) hbdd_sup).congr
      fun x hx ↦ (hsup_eq x hx).symm⟩

/-- **Semiconcave representation equivalence**: a function `v` on `closure Ω` is continuous,
Lipschitz, and `C`-semiconcave on `Ω` if and only if it is the pointwise infimum of a uniformly
`C¹`-bounded family of `C²(closure Ω)` functions with Hessians bounded by `C`. -/
theorem semiConcave_representation_iff {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hC : 0 < C) :
    (ContinuousOn v (closure Ω) ∧ (∃ L : ℝ≥0, LipschitzOnWith L v (closure Ω)) ∧
        TauCeti.IsSemiConcaveOn C Ω v) ↔
      ∃ (I : Type) (_ : Nonempty I) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ),
        (0 < d → Uncountable I) ∧
        (∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) ∧
        (∃ M : ℝ, ∀ i, ∀ x ∈ closure Ω,
          |φ i x| ≤ M ∧ ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ M) ∧
        (∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x‖ ≤ C) ∧
        (∀ x ∈ closure Ω, BddBelow (Set.range fun i ↦ φ i x) ∧ v x = ⨅ i, φ i x) := by
  constructor
  · rintro ⟨hv_cont, ⟨L, hv_lip⟩, hv_sc⟩
    obtain ⟨φ, hc2, hM, hhess, hinf⟩ :=
      exists_c2_family_of_isSemiConcaveOn hΩ hC.le hv_cont (hv_lip.mono subset_closure) hv_sc
    have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
    exact ⟨↥(closure Ω), inferInstance, φ, fun hd ↦ uncountable_closure_of_isPaperDomain hd hΩ,
      hc2, hM, hhess, hinf⟩
  · rintro ⟨I, hI, φ, _, hc2, ⟨M, hM⟩, hhess, hinf⟩
    have hM_nonneg : 0 ≤ M :=
      (abs_nonneg _).trans (hM (Classical.arbitrary I) _ hΩ.closure_nonempty.some_mem).1
    have hhess' : ∀ i, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 (φ i) x‖ ≤ C := fun i x hx ↦ by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure
        ((hc2 i).contDiffAt (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure))
        (subset_closure hx)]
      exact hhess i x (subset_closure hx)
    obtain ⟨hv_cont, hv_lip, hv_sc⟩ := isSemiConcaveOn_of_c2_family (L := M.toNNReal) hΩ hc2
      (fun i x hx ↦ (hM i x hx).2.trans (by simp [Real.coe_toNNReal _ hM_nonneg]))
      hhess' (fun x hx ↦ (hinf x hx).1) (fun x hx ↦ (hinf x hx).2)
    exact ⟨hv_cont, ⟨M.toNNReal, hv_lip⟩, hv_sc⟩

end Representation

/-! ### Discrete countable representation and C¹(K) counterexample -/

section DiscreteRep

/-- Countable subfamily selection from any representation family of
`semiConcave_representation_iff`: given `(I, φ)`, there exists `idx : ℕ → I` whose finite minima
`vn n = minEnvelope (φ ∘ idx ∘ Fin.val)` converge in `C(closure Ω)`, `∇` a.e. on `Ω`, `L^p(Ω)`
and `W^{1,p}(Ω)` (`1 ≤ p < ⊤`), and `W^{1,∞}(K)` on singleton-`D^+ v` compacta. -/
theorem discrete_semiconcave_representation_of_family {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {I : Type} [Nonempty I]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hv_lip : LipschitzOnWith L v (closure Ω))
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    (hφ_c2 : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω))
    (hφ_c1 : ∃ M : ℝ, ∀ i, ∀ x ∈ closure Ω,
      |φ i x| ≤ M ∧ ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ M)
    (hφ_hess : ∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x‖ ≤ C)
    (hφ_inf : ∀ x ∈ closure Ω, BddBelow (Set.range fun i ↦ φ i x) ∧ v x = ⨅ i, φ i x) :
    ∃ (idx : ℕ → I) (L' : ℝ≥0),
      let vn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun n x ↦ minEnvelope (fun j : Fin (n + 1) ↦ φ (idx j.1)) x
      (∀ n, ContinuousOn (vn n) (closure Ω) ∧ LipschitzOnWith L' (vn n) (closure Ω) ∧
        TauCeti.IsSemiConcaveOn C Ω (vn n)) ∧
      TendstoUniformlyOn vn v atTop (closure Ω) ∧
      (∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ ∇ (vn n) x) atTop (𝓝 (∇ v x))) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
        Tendsto (fun n ↦ eLpNorm (fun x ↦ ∇ (vn n) x - ∇ v x) p (volume.restrict Ω))
          atTop (𝓝 0)) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
        ∀ (Vn : ℕ → TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p)
          (V : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p),
          (∀ n, TauCeti.W1p.value (Vn n) =ᵐ[volume.restrict Ω] vn n) →
          TauCeti.W1p.value V =ᵐ[volume.restrict Ω] v →
          Tendsto Vn atTop (𝓝 V)) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ Ω →
        (∀ x ∈ K, ∃! p, p ∈ upperDiff v x) →
        Tendsto (fun n ↦ eLpNorm (fun x ↦ ∇ (vn n) x - ∇ v x) ⊤ (volume.restrict K))
          atTop (𝓝 0) ∧
        TendstoUniformlyOn (fun n ↦ ∇ (vn n)) (∇ v) atTop
          (K ∩ {x | ∀ n, DifferentiableAt ℝ (vn n) x})) := by
  classical
  obtain ⟨M, hM⟩ := hφ_c1
  have hM_nonneg : 0 ≤ M :=
    (abs_nonneg _).trans (hM (Classical.arbitrary I) _ hΩ.closure_nonempty.some_mem).1
  let L' : ℝ≥0 := M.toNNReal
  choose F hF_cov using fun m : ℕ ↦ hΩ.isCompact_closure.elim_finite_subcover
    (fun y : ↥(closure Ω) ↦ ball y.1 (1 / ((m : ℝ) + 1))) (fun _ ↦ isOpen_ball)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (by positivity)⟩
  have hj_ex : ∀ (m : ℕ) (y : ↥(closure Ω)), ∃ i : I, φ i y.1 < v y.1 + 1 / ((m : ℝ) + 1) :=
    fun m y ↦ by
      rw [(hφ_inf y.1 y.2).2]
      exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose j hj_lt using hj_ex
  let S : ℕ → Finset I := fun m ↦ (F m).image (j m)
  let T : Set I := ⋃ m : ℕ, (S m : Set I)
  have : Countable T := (Set.countable_iUnion fun m ↦ (S m).finite_toSet.countable).to_subtype
  have : Nonempty T := by
    obtain ⟨y, hyF, _⟩ := mem_iUnion₂.1 (hF_cov 0 hΩ.closure_nonempty.some_mem)
    exact ⟨⟨j 0 y, mem_iUnion.2 ⟨0, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hyF)⟩⟩⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat T
  let idx : ℕ → I := fun k ↦ (g k).1
  have hidx_cov : ∀ m : ℕ, ∃ N : ℕ, ∀ i ∈ S m, ∃ k ≤ N, idx k = i := fun m ↦ by
    have h1 : ∀ i ∈ S m, ∃ k : ℕ, idx k = i := fun i hi ↦ by
      obtain ⟨k, hk⟩ := hg ⟨i, mem_iUnion.2 ⟨m, Finset.mem_coe.2 hi⟩⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    choose kfn hkfn using fun i : {i // i ∈ S m} ↦ h1 i.1 i.2
    exact ⟨(S m).attach.sup kfn, fun i hi ↦
      ⟨kfn ⟨i, hi⟩, Finset.le_sup (Finset.mem_attach _ _), hkfn ⟨i, hi⟩⟩⟩
  let vn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n x ↦ minEnvelope (fun j : Fin (n + 1) ↦ φ (idx j.1)) x
  have hvn_reg : ∀ n, ContinuousOn (vn n) (closure Ω) ∧ LipschitzOnWith L' (vn n) (closure Ω) ∧
      TauCeti.IsSemiConcaveOn C Ω (vn n) := fun n ↦
    isSemiConcaveOn_of_c2_family (I := Fin (n + 1)) hΩ (fun r ↦ hφ_c2 (idx r.1))
      (fun r x hx ↦ (hM (idx r.1) x hx).2.trans (by simp [L', Real.coe_toNNReal _ hM_nonneg]))
      (fun r x hx ↦ by
        rw [← iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure
          ((hφ_c2 (idx r.1)).contDiffAt (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure))
          (subset_closure hx)]
        exact hφ_hess (idx r.1) x (subset_closure hx))
      (fun _ _ ↦ (Set.finite_range _).bddBelow)
      (fun _ _ ↦ le_antisymm (le_ciInf fun r ↦ minEnvelope_le _ _ _)
        (le_minEnvelope (Nat.succ_pos n) fun r ↦ ciInf_le (Set.finite_range _).bddBelow r))
  have hφ_lip : ∀ i, LipschitzOnWith L' (φ i) (closure Ω) := fun i ↦
    hΩ.convex_closure.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx ↦ ((hφ_c2 i).differentiableOn (by norm_num) x hx).hasFDerivWithinAt)
      (fun x hx ↦ by
        change (‖fderivWithin ℝ (φ i) (closure Ω) x‖₊ : ℝ) ≤ (L' : ℝ)
        simpa [L', Real.coe_toNNReal _ hM_nonneg] using (hM i x hx).2)
  have hunif : TendstoUniformlyOn vn v atTop (closure Ω) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / (M + L + 2) by positivity)
    obtain ⟨N, hN⟩ := hidx_cov m
    refine eventually_atTop.2 ⟨N, fun n hn x hx ↦ ?_⟩
    obtain ⟨y, hyF, hy_ball⟩ := mem_iUnion₂.1 (hF_cov m hx)
    obtain ⟨k, hkN, hki⟩ := hN (j m y) (Finset.mem_image_of_mem _ hyF)
    have hv_le : v x ≤ vn n x := le_minEnvelope (Nat.succ_pos n) fun r ↦ by
      rw [(hφ_inf x hx).2]; exact ciInf_le (hφ_inf x hx).1 (idx r.1)
    have hvn_le : vn n x ≤ φ (j m y) x := by
      have hm_le := minEnvelope_le (fun r : Fin (n + 1) ↦ φ (idx r.1)) x
        ⟨k, Nat.lt_succ_of_le (hkN.trans hn)⟩
      simpa [vn, hki] using hm_le
    have h1 : φ (j m y) x - φ (j m y) y.1 ≤ M * (1 / ((m : ℝ) + 1)) := by
      have hd := (hφ_lip (j m y)).dist_le_mul x hx y.1 y.2; rw [Real.dist_eq] at hd
      calc φ (j m y) x - φ (j m y) y.1 ≤ L' * dist x y.1 := (le_abs_self _).trans hd
        _ ≤ M * (1 / ((m : ℝ) + 1)) := by
            simp only [L', Real.coe_toNNReal _ hM_nonneg]
            exact mul_le_mul_of_nonneg_left (le_of_lt hy_ball) hM_nonneg
    have h2 : v y.1 - v x ≤ L * (1 / ((m : ℝ) + 1)) := by
      have hd := hv_lip.dist_le_mul y.1 y.2 x hx; rw [Real.dist_eq, dist_comm] at hd
      exact ((le_abs_self _).trans hd).trans (mul_le_mul_of_nonneg_left (le_of_lt hy_ball) L.2)
    have h3 : φ (j m y) y.1 - v y.1 < 1 / ((m : ℝ) + 1) := sub_lt_iff_lt_add'.2 (hj_lt m y)
    have hlt_eps : (M + L + 1) * (1 / ((m : ℝ) + 1)) < ε := by
      calc (M + L + 1) * (1 / ((m : ℝ) + 1)) < (M + L + 2) * (1 / ((m : ℝ) + 1)) := by
            gcongr; linarith
        _ < (M + L + 2) * (ε / (M + L + 2)) := mul_lt_mul_of_pos_left hm (by positivity)
        _ = ε := by field_simp
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hv_le)]; linarith
  have hunif_Ω : TendstoUniformlyOn vn v atTop Ω := hunif.mono subset_closure
  refine ⟨idx, L', hvn_reg, hunif,
    ae_tendsto_gradient_of_tendstoUniformlyOn_isSemiConcaveOn hΩ.isOpen hv_sc
      (fun n ↦ (hvn_reg n).2.2) hunif_Ω,
    fun p hp1 hp_top ↦ tendsto_eLpNorm_gradient_of_tendstoUniformlyOn_isSemiConcaveOn hΩ hp1 hp_top
      hv_sc (fun n ↦ (hvn_reg n).2.2) (fun n ↦ (hvn_reg n).2.1.mono subset_closure) hunif_Ω,
    fun p _ hp_top Vn V hVn hV ↦ tendsto_w1p_of_tendstoUniformlyOn_isSemiConcaveOn hΩ hp_top
      hv_sc (fun n ↦ (hvn_reg n).2.2) (fun n ↦ (hvn_reg n).2.1.mono subset_closure) hunif_Ω hVn hV,
    fun K hK hKΩ huniq ↦ ⟨tendsto_eLpNorm_top_gradient_of_singleton_upperDiff hΩ hK hKΩ hv_sc
      (fun n ↦ (hvn_reg n).2.2) (fun n ↦ (hvn_reg n).2.1.mono subset_closure) hunif_Ω huniq,
      tendstoUniformlyOn_gradient_of_singleton_upperDiff hΩ hK hKΩ hv_sc
      (fun n ↦ (hvn_reg n).2.2) (fun n ↦ (hvn_reg n).2.1.mono subset_closure) hunif_Ω huniq⟩⟩

/-- **Countable discrete representation**: any continuous, Lipschitz, `C`-semiconcave function on
an admissible domain `Ω` admits a countable `C²(closure Ω)` sequence `(φtilde k)` with uniform
`C¹(closure Ω)` and Hessian bounds whose finite minima satisfy
`discrete_semiconcave_representation_of_family`. -/
theorem discrete_semiconcave_representation {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hC : 0 < C) (hv_cont : ContinuousOn v (closure Ω))
    (hv_lip : LipschitzOnWith L v (closure Ω)) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) :
    ∃ (φtilde : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (L' : ℝ≥0),
      (∀ k, ContDiffOn ℝ 2 (φtilde k) (closure Ω)) ∧
      (∀ k, ∀ x ∈ closure Ω,
        |φtilde k x| ≤ M ∧ ‖fderivWithin ℝ (φtilde k) (closure Ω) x‖ ≤ M) ∧
      (∀ k, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φtilde k) (closure Ω) x‖ ≤ C) ∧
      let vn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun n x ↦ minEnvelope (fun j : Fin (n + 1) ↦ φtilde j.1) x
      (∀ n, ContinuousOn (vn n) (closure Ω) ∧ LipschitzOnWith L' (vn n) (closure Ω) ∧
        TauCeti.IsSemiConcaveOn C Ω (vn n)) ∧
      TendstoUniformlyOn vn v atTop (closure Ω) ∧
      (∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ ∇ (vn n) x) atTop (𝓝 (∇ v x))) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
        Tendsto (fun n ↦ eLpNorm (fun x ↦ ∇ (vn n) x - ∇ v x) p (volume.restrict Ω))
          atTop (𝓝 0)) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
        ∀ (Vn : ℕ → TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p)
          (V : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p),
          (∀ n, TauCeti.W1p.value (Vn n) =ᵐ[volume.restrict Ω] vn n) →
          TauCeti.W1p.value V =ᵐ[volume.restrict Ω] v →
          Tendsto Vn atTop (𝓝 V)) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ Ω →
        (∀ x ∈ K, ∃! p, p ∈ upperDiff v x) →
        Tendsto (fun n ↦ eLpNorm (fun x ↦ ∇ (vn n) x - ∇ v x) ⊤ (volume.restrict K))
          atTop (𝓝 0) ∧
        TendstoUniformlyOn (fun n ↦ ∇ (vn n)) (∇ v) atTop
          (K ∩ {x | ∀ n, DifferentiableAt ℝ (vn n) x})) := by
  obtain ⟨φ, hc2, ⟨M, hM⟩, hhess, hinf⟩ :=
    exists_c2_family_of_isSemiConcaveOn hΩ hC.le hv_cont (hv_lip.mono subset_closure) hv_sc
  have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
  obtain ⟨idx, L', hrest⟩ :=
    discrete_semiconcave_representation_of_family hΩ hv_lip hv_sc hc2 ⟨M, hM⟩ hhess hinf
  exact ⟨fun k ↦ φ (idx k), M, L', fun k ↦ hc2 (idx k), fun k ↦ hM (idx k), fun k ↦ hhess (idx k),
    hrest⟩

/-- **Counterexample to `C¹(K)` differentiability**: on `Ω = (-1, 1) ⊂ ℝ` and
`K = [-1/2, 1/2] ⊂ Ω`, any canonical quadratic approximations
`vn n x = min_{j ≤ n} (1 / 2) * ‖x - ys j‖ ^ 2` converging uniformly to `0` on `closure Ω` fail to
be differentiable on `K` for all large `n`. -/
theorem not_differentiableOn_canonical_discrete_approx_zero
    {ys : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hunif : TendstoUniformlyOn
      (fun n x ↦ minEnvelope (fun j : Fin (n + 1) ↦ fun z ↦ (1 / 2 : ℝ) * ‖z - ys j‖ ^ 2) x)
      (fun _ ↦ (0 : ℝ)) atTop
      (closure {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (-1 : ℝ) 1})) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-1 : ℝ) 1}
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
    IsPaperDomain Ω ∧ IsCompact K ∧ K ⊆ Ω ∧
      (∀ x ∈ K, ∃! p, p ∈ upperDiff (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x) ∧
      ∀ᶠ n in atTop, ¬ DifferentiableOn ℝ (fun x ↦
        minEnvelope (fun j : Fin (n + 1) ↦ fun z ↦ (1 / 2 : ℝ) * ‖z - ys j‖ ^ 2) x) K := by
  intro Ω K
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : e 0 = 1 := by simp [e, EuclideanSpace.single]
  have hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 = (z 0) ^ 2 := fun z ↦ by
    simp [EuclideanSpace.norm_sq_eq]
  have hnorm_abs : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := fun z ↦ by
    have := congrArg Real.sqrt (hnorm_eq z)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at this
  have hΩ : IsPaperDomain Ω := isPaperDomain_Ioo (by norm_num : (-1 : ℝ) < 1)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)) fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm_abs, abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have huniq : ∀ x ∈ K, ∃! p, p ∈ upperDiff (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x :=
    fun x _ ↦ ⟨0, hasGradientAt_mem_upperDiff (hasGradientAt_const _ _), fun q hq ↦ by
      by_contra hq0
      have hq_pos : 0 < ‖q‖ := norm_pos_iff.2 hq0
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hq (‖q‖ / 2) (half_pos hq_pos))
      set t : ℝ := (r / 2) / ‖q‖
      have ht_pos : 0 < t := by positivity
      set y : EuclideanSpace ℝ (Fin 1) := x - t • q
      have hyn : ‖y - x‖ = r / 2 := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact div_mul_cancel₀ _ hq_pos.ne'
      have hy_ne : y ≠ x := fun h ↦ by rw [h, sub_self, norm_zero] at hyn; linarith
      have hup := hball ⟨by rw [Metric.mem_ball, dist_eq_norm, hyn]; exact half_lt_self hr, hy_ne⟩
      have hyn' : ‖y - x‖ = t * ‖q‖ := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hin : ⟪q, y - x⟫_ℝ = -(t * ‖q‖ ^ 2) := by
        simp only [y, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
      simp only [Set.mem_ofPred_eq, sub_zero, zero_sub, hin, hyn', neg_neg] at hup
      have hle : ‖q‖ ^ 2 ≤ ‖q‖ / 2 * ‖q‖ := le_of_mul_le_mul_right (by linarith) ht_pos
      nlinarith⟩
  refine ⟨hΩ, hK_compact, fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, huniq, ?_⟩
  let vn : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun n x ↦ minEnvelope (fun j : Fin (n + 1) ↦ fun z ↦ (1 / 2 : ℝ) * ‖z - ys j‖ ^ 2) x
  have h1_mem : (-1 / 4 : ℝ) • e ∈ closure Ω := subset_closure (by
    simp only [Ω, Set.mem_ofPred_eq, mem_Ioo, PiLp.smul_apply, smul_eq_mul, he0, mul_one]; norm_num)
  have h2_mem : (1 / 4 : ℝ) • e ∈ closure Ω := subset_closure (by
    simp only [Ω, Set.mem_ofPred_eq, mem_Ioo, PiLp.smul_apply, smul_eq_mul, he0, mul_one]; norm_num)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (1 / 128 : ℝ) (by norm_num)] with n hn
  have hmin_ex : ∀ x : EuclideanSpace ℝ (Fin 1), ∃ j : Fin (n + 1),
      vn n x = (1 / 2 : ℝ) * ‖x - ys j‖ ^ 2 := fun x ↦ by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.2 ⟨(0 : Fin (n + 1))⟩)
      (fun j : Fin (n + 1) ↦ (1 / 2 : ℝ) * ‖x - ys j‖ ^ 2)
    exact ⟨j, by dsimp [vn]; rw [minEnvelope_eq_inf' (Nat.succ_pos n), hj]⟩
  have hquad_bd : ∀ c y : ℝ, (1 / 2 : ℝ) * (c - y) ^ 2 < 1 / 128 →
      c - 1 / 8 < y ∧ y < c + 1 / 8 := fun c y h ↦ by
    have habs : |c - y| < 1 / 8 := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    rw [abs_lt] at habs; constructor <;> linarith
  obtain ⟨j₁, hj₁⟩ := hmin_ex ((-1 / 4 : ℝ) • e)
  obtain ⟨j₂, hj₂⟩ := hmin_ex ((1 / 4 : ℝ) • e)
  have hy₁_bd : -3 / 8 < ys j₁ 0 ∧ ys j₁ 0 < -1 / 8 := by
    have := hn _ h1_mem; rw [Real.dist_eq, zero_sub, abs_neg] at this
    have h1 : vn n ((-1 / 4 : ℝ) • e) < 1 / 128 := (le_abs_self _).trans_lt this
    rw [hj₁, hnorm_eq] at h1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_one] at h1
    have hb := hquad_bd (-1 / 4) (ys j₁ 0) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hy₂_bd : 1 / 8 < ys j₂ 0 ∧ ys j₂ 0 < 3 / 8 := by
    have := hn _ h2_mem; rw [Real.dist_eq, zero_sub, abs_neg] at this
    have h2 : vn n ((1 / 4 : ℝ) • e) < 1 / 128 := (le_abs_self _).trans_lt this
    rw [hj₂, hnorm_eq] at h2
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_one] at h2
    have hb := hquad_bd (1 / 4) (ys j₂ 0) (by linarith)
    exact ⟨by linarith, by linarith⟩
  let S : Finset ℝ := Finset.univ.image (fun j : Fin (n + 1) ↦ ys j 0)
  let Spos : Finset ℝ := S.filter (0 < ·)
  have hSpos_ne : Spos.Nonempty :=
    ⟨ys j₂ 0, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by linarith⟩⟩
  obtain ⟨b, hb_mem, hb_pos, hb_le⟩ :
      ∃ b ∈ S, 0 < b ∧ b ≤ ys j₂ 0 := by
    have hm := Finset.mem_filter.1 (Spos.min'_mem hSpos_ne)
    exact ⟨Spos.min' hSpos_ne, hm.1, hm.2, Spos.min'_le _ (Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by linarith⟩)⟩
  let Slt : Finset ℝ := S.filter (· < b)
  have hSlt_ne : Slt.Nonempty :=
    ⟨ys j₁ 0, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by linarith⟩⟩
  obtain ⟨a, ha_mem, ha_lt, ha_ge, hno_mid⟩ :
      ∃ a ∈ S, a < b ∧ ys j₁ 0 ≤ a ∧ (∀ c ∈ S, c ≤ a ∨ b ≤ c) := by
    have hm := Finset.mem_filter.1 (Slt.max'_mem hSlt_ne)
    refine ⟨Slt.max' hSlt_ne, hm.1, hm.2,
      Slt.le_max' _ (Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by linarith⟩),
      fun c hc ↦ if hcb : c < b
        then Or.inl (Slt.le_max' c (Finset.mem_filter.2 ⟨hc, hcb⟩))
        else Or.inr (le_of_not_gt hcb)⟩
  obtain ⟨ja, -, hja⟩ := Finset.mem_image.1 ha_mem
  obtain ⟨jb, -, hjb⟩ := Finset.mem_image.1 hb_mem
  obtain ⟨m₀, hm₀_eq⟩ : ∃ m₀ : ℝ, m₀ = (a + b) / 2 := ⟨(a + b) / 2, rfl⟩
  have hball_sub : ball (m₀ • e) (1 / 8) ⊆ K := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm, hnorm_abs] at hz
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_one] at hz
    rw [abs_lt] at hz
    exact ⟨by linarith [hy₁_bd.1, hy₂_bd.2, hz.1], by linarith [hy₁_bd.1, hy₂_bd.2, hz.2]⟩
  have hvn_eval : ∀ (c : ℝ) (jc : Fin (n + 1)), ys jc 0 = c → ∀ t : ℝ,
      (∀ j : Fin (n + 1), (t - c) ^ 2 ≤ (t - ys j 0) ^ 2) →
      vn n (t • e) = (1 / 2 : ℝ) * (t - c) ^ 2 := fun c jc hjc t hsq ↦ by
    refine le_antisymm ?_ (le_minEnvelope (Nat.succ_pos n) fun j ↦ ?_)
    · have hm := minEnvelope_le (fun j : Fin (n + 1) ↦ fun z ↦ (1 / 2 : ℝ) * ‖z - ys j‖ ^ 2)
        (t • e) jc
      simpa [vn, hnorm_eq, he0, hjc] using hm
    · rw [hnorm_eq]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_one]
      exact mul_le_mul_of_nonneg_left (hsq j) (by norm_num)
  have hleft_eq : ∀ t ∈ Ioc a m₀, vn n (t • e) = (1 / 2 : ℝ) * (t - a) ^ 2 := fun t ht ↦
    hvn_eval a ja hja t fun j ↦ by
      rcases hno_mid (ys j 0) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) with hle | hge
      · nlinarith [ht.1]
      · nlinarith [ht.1, ht.2]
  have hright_eq : ∀ t ∈ Ico m₀ b, vn n (t • e) = (1 / 2 : ℝ) * (t - b) ^ 2 := fun t ht ↦
    hvn_eval b jb hjb t fun j ↦ by
      rcases hno_mid (ys j 0) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) with hle | hge
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.2]
  intro hdiff_on
  have hdiff_at := hdiff_on.differentiableAt (mem_of_superset (Metric.ball_mem_nhds _
    (by norm_num)) hball_sub)
  have hf_deriv : HasDerivAt (fun t : ℝ ↦ vn n (t • e)) (fderiv ℝ (vn n) (m₀ • e) e) m₀ := by
    simpa [Function.comp_def] using hdiff_at.hasFDerivAt.comp_hasDerivAt m₀
      (by simpa using (hasDerivAt_id m₀).smul_const e)
  have hquad_deriv : ∀ c : ℝ,
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - c) ^ 2) (m₀ - c) m₀ := fun c ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - c) 1 m₀ := by simpa using (hasDerivAt_id m₀).sub_const c
    have hpow := (hsub.pow 2).const_mul (1 / 2 : ℝ)
    simpa [show (1 / 2 : ℝ) * ((2 : ℕ) * (m₀ - c) ^ 1 * 1) = m₀ - c by ring] using hpow
  have hD_left : fderiv ℝ (vn n) (m₀ • e) e = m₀ - a := by
    have h1 := hf_deriv.hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhdsLT (by linarith : a < m₀)) fun t ht ↦
        (hleft_eq t ⟨ht.1, ht.2.le⟩).symm)
      (hleft_eq m₀ ⟨by linarith, le_rfl⟩).symm
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffWithinAt_Iio m₀).eq h1 (hquad_deriv a).hasDerivWithinAt)
  have hD_right : fderiv ℝ (vn n) (m₀ • e) e = m₀ - b := by
    have h1 := hf_deriv.hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhdsGT (by linarith : m₀ < b)) fun t ht ↦
        (hright_eq t ⟨ht.1.le, ht.2⟩).symm)
      (hright_eq m₀ ⟨le_rfl, by linarith⟩).symm
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffWithinAt_Ioi m₀).eq h1 (hquad_deriv b).hasDerivWithinAt)
  exact ha_lt.ne (by
    calc a = m₀ - (m₀ - a) := by ring
      _ = m₀ - (m₀ - b) := by rw [hD_left.symm.trans hD_right]
      _ = b := by ring)

/-- Explicit dense-sequence realization of `not_differentiableOn_canonical_discrete_approx_zero`
with centers inside `closure (-1, 1)`. -/
theorem exists_canonical_discrete_approx_zero_not_differentiableOn :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-1 : ℝ) 1}
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
    ∃ ys : ℕ → EuclideanSpace ℝ (Fin 1), (∀ k, ys k ∈ closure Ω) ∧
      IsPaperDomain Ω ∧ IsCompact K ∧ K ⊆ Ω ∧
      (∀ x ∈ K, ∃! p, p ∈ upperDiff (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x) ∧
      TendstoUniformlyOn
        (fun n x ↦ minEnvelope (fun j : Fin (n + 1) ↦ fun z ↦ (1 / 2 : ℝ) * ‖z - ys j‖ ^ 2) x)
        (fun _ ↦ (0 : ℝ)) atTop (closure Ω) ∧
      ∀ᶠ n in atTop, ¬ DifferentiableOn ℝ (fun x ↦
        minEnvelope (fun j : Fin (n + 1) ↦ fun z ↦ (1 / 2 : ℝ) * ‖z - ys j‖ ^ 2) x) K := by
  intro Ω K
  have hΩ : IsPaperDomain Ω := isPaperDomain_Ioo (by norm_num : (-1 : ℝ) < 1)
  let φ : ↥(closure Ω) → EuclideanSpace ℝ (Fin 1) → ℝ := fun y x ↦ (1 / 2 : ℝ) * ‖x - y.1‖ ^ 2
  have hc2 : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω) := fun i ↦
    ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).of_le
      le_top).contDiffOn
  obtain ⟨R, hR⟩ := hΩ.isCompact_closure.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
  have hM : ∃ M : ℝ, ∀ i, ∀ x ∈ closure Ω,
      |φ i x| ≤ M ∧ ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ M := by
    refine ⟨max ((1 / 2 : ℝ) * (2 * R) ^ 2) (2 * R), fun i x hx ↦ ⟨?_, ?_⟩⟩
    · have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      have hyR : ‖i.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR i.2
      have hxy : ‖x - i.1‖ ≤ 2 * R := (norm_sub_le x i.1).trans (by linarith)
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (sq_le_sq.2 (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by linarith [norm_nonneg x, hxR])]
        exact hxy)) (by norm_num)).trans (le_max_left _ _)
    · have hd : HasFDerivAt (φ i) (innerSL ℝ (x - i.1)) x := by
        simpa [φ] using (((hasStrictFDerivAt_norm_sq (x - i.1)).hasFDerivAt.comp x
          ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const i.1)).const_mul (1 / 2 : ℝ)).congr_fderiv
            (by ext w; simp [innerSL_apply_apply])
      rw [hd.hasFDerivWithinAt.fderivWithin (hΩ.uniqueDiffOn_closure x hx)]
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      have hyR : ‖i.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR i.2
      exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
        rw [innerSL_apply_apply, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ w).trans
        (((norm_sub_le x i.1).trans (by linarith)).trans (le_max_right _ _))
  have hhess : ∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x‖ ≤ 1 :=
    fun i x hx ↦ by
      have heq : φ i = quadRep (fun _ ↦ 0) i.1 0 1 := funext fun z ↦ by simp [φ, quadRep]
      rw [heq, iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure
        ((contDiff_quadRep _ i.1 0 1).of_le le_top).contDiffAt hx]
      exact norm_iteratedFDeriv_two_quadRep_le _ i.1 0 x zero_le_one
  have hinf : ∀ x ∈ closure Ω, BddBelow (Set.range fun i ↦ φ i x) ∧ (0 : ℝ) = ⨅ i, φ i x :=
    fun x hx ↦ by
      have : Nonempty ↥(closure Ω) := ⟨⟨x, hx⟩⟩
      exact ⟨⟨0, by rintro _ ⟨i, rfl⟩; positivity⟩,
        le_antisymm (le_ciInf fun i ↦ by positivity)
          ((ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; positivity⟩ ⟨x, hx⟩).trans_eq (by simp [φ]))⟩
  have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
  obtain ⟨idx, _, _, hunif, _⟩ := discrete_semiconcave_representation_of_family (C := 1) (L := 0)
    hΩ (LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp)
    (fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩) hc2 hM hhess hinf
  have hunif' : TendstoUniformlyOn (fun n x ↦
      minEnvelope (fun j : Fin (n + 1) ↦ fun z ↦ (1 / 2 : ℝ) * ‖z - (idx j.1).1‖ ^ 2) x)
      (fun _ ↦ (0 : ℝ)) atTop (closure Ω) := hunif
  have hnd := not_differentiableOn_canonical_discrete_approx_zero (ys := fun k ↦ (idx k).1) hunif'
  exact ⟨fun k ↦ (idx k).1, fun k ↦ (idx k).2, hnd.1, hnd.2.1, hnd.2.2.1, hnd.2.2.2.1, hunif',
    hnd.2.2.2.2⟩

end DiscreteRep

end Papers.arxiv_2602_07770

