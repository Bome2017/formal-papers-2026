module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyadip Sarkar, "Structured Proper Loss
   Geometries for Multiclass Classification: Theory and Controlled Empirical Evaluation",
   arXiv:2606.29471 (v1), https://arxiv.org/abs/2606.29471v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.BregmanMirror.RelativeSmooth
import PaperLib.Probability.PopoviciuVariance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Strong

/-!
# Structured Proper Loss Geometries: Preliminaries and Bregman Regret

This module formalizes the foundational probability-simplex, Bregman scoring-rule, and softmax
Jacobian framework of `arXiv:2606.29471v1` ("Structured Proper Loss Geometries for Multiclass
Classification: Theory and Controlled Empirical Evaluation", Section 3.1 and Appendices A.1–A.2).

## Main declarations

- `Papers.arxiv_2606_29471.probSimplex`, `Papers.arxiv_2606_29471.uniformDist`,
  `Papers.arxiv_2606_29471.convex_probSimplex`,
  `Papers.arxiv_2606_29471.isCompact_probSimplex`,
  `Papers.arxiv_2606_29471.norm_sub_le_sqrt_two_of_mem_probSimplex`: standard `(K - 1)`-simplex
  in Euclidean space `EuclideanSpace ℝ (Fin K)`, convexity, compactness, and the Euclidean chord
  bound `‖p - q‖ ≤ √2`.
- `Papers.arxiv_2606_29471.bregmanScore`, `Papers.arxiv_2606_29471.conditionalRisk`,
  `Papers.arxiv_2606_29471.IsProperScore`,
  `Papers.arxiv_2606_29471.IsStrictlyProperScore`: negatively oriented categorical Bregman
  score `ℓ_F(p, y) = D_F(e_y, p)`, conditional risk `R_F(η, p)`, propriety, and strict propriety.
- `Papers.arxiv_2606_29471.conditionalRisk_sub_self_eq_bregmanDivergence`,
  `Papers.arxiv_2606_29471.isStrictlyProperScore_of_strictConvexOn`,
  `Papers.arxiv_2606_29471.bregmanDivergence_sandwich_of_strongConvexOn_of_lipschitz`,
  `Papers.arxiv_2606_29471.bregmanDivergence_sandwich_of_hessian_bounds`: Bregman conditional
  regret identity `R_F(η, p) - R_F(η, η) = D_F(η, p)`, strict propriety from strict convexity,
  and two-sided quadratic regret bounds under strong convexity and smoothness.
- `Papers.arxiv_2606_29471.hasGradientAt_bregmanScore`,
  `Papers.arxiv_2606_29471.norm_gradient_bregmanScore_le`: probability-space gradient formula
  `∇_p ℓ_F(p, y) = H_F(p)(p - e_y)` and Euclidean norm bound `‖∇_p ℓ_F(p, y)‖ ≤ M √2`.
- `Papers.arxiv_2606_29471.softmaxVec`, `Papers.arxiv_2606_29471.softmaxJacobian`,
  `Papers.arxiv_2606_29471.hasFDerivAt_softmaxVec`,
  `Papers.arxiv_2606_29471.inner_softmaxJacobian_self_le`,
  `Papers.arxiv_2606_29471.norm_softmaxJacobian_le`,
  `Papers.arxiv_2606_29471.norm_gradient_bregmanScore_softmax_div_le`: softmax Jacobian
  `Diag(p) - p pᵀ`, Popoviciu variance operator-norm bound `‖J_softmax(p)‖ ≤ 1 / 2`, and
  temperature-scaled logit gradient bound `‖∇_z ℓ_F(softmax(z / T), y)‖ ≤ M / (√2 T)`.

## Source correspondence

- `manuscript_body.tex` (Section 3.1):
  - `\label{eq:bregman}`, `\label{eq:score}`: `bregmanScore`.
  - `\label{lem:regret}`, `\label{eq:bregman-quadratic}`:
    `conditionalRisk_sub_self_eq_bregmanDivergence`, `isStrictlyProperScore_of_strictConvexOn`,
    `bregmanDivergence_sandwich_of_strongConvexOn_of_lipschitz`,
    `bregmanDivergence_sandwich_of_hessian_bounds`.
  - `\label{eq:prob-gradient}`: `hasGradientAt_bregmanScore`, `norm_gradient_bregmanScore_le`.
  - `\label{eq:logit-gradient}`: `norm_gradient_bregmanScore_softmax_div_le`.
- `appendix.tex` (Appendices A.1–A.2):
  - Proof of Bregman conditional regret and softmax Jacobian Popoviciu variance bound.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2606_29471

/-! ### Probability simplex and Euclidean chord bounds -/

/-- The standard probability simplex `Δ^{K - 1}` in `EuclideanSpace ℝ (Fin K)`, consisting of
vectors with nonnegative coordinates summing to `1`. -/
def probSimplex (K : ℕ) : Set (EuclideanSpace ℝ (Fin K)) :=
  {p | (∀ i : Fin K, 0 ≤ p i) ∧ ∑ i : Fin K, p i = 1}

/-- Membership characterization for `probSimplex`. -/
@[simp, grind =]
theorem mem_probSimplex_iff {K : ℕ} {p : EuclideanSpace ℝ (Fin K)} :
    p ∈ probSimplex K ↔ (∀ i : Fin K, 0 ≤ p i) ∧ ∑ i : Fin K, p i = 1 :=
  Iff.rfl

/-- Every coordinate of a vector in `probSimplex K` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_probSimplex {K : ℕ} {p : EuclideanSpace ℝ (Fin K)}
    (hp : p ∈ probSimplex K) (i : Fin K) :
    p i ∈ Icc (0 : ℝ) 1 :=
  ⟨hp.1 i, hp.2 ▸ Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)⟩

/-- `probSimplex K` is a convex subset of `EuclideanSpace ℝ (Fin K)`. -/
theorem convex_probSimplex (K : ℕ) : Convex ℝ (probSimplex K) := by
  refine fun p hp q hq a b ha hb hab ↦ ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.2, hq.2]
    linarith

/-- `probSimplex K` is closed in `EuclideanSpace ℝ (Fin K)`. -/
theorem isClosed_probSimplex (K : ℕ) : IsClosed (probSimplex K) := by
  have heq : probSimplex K =
      (⋂ i : Fin K, {p : EuclideanSpace ℝ (Fin K) | 0 ≤ p i}) ∩
        {p : EuclideanSpace ℝ (Fin K) | ∑ i : Fin K, p i = 1} := by
    ext p
    simp [mem_probSimplex_iff]
  have hsum_cont : Continuous (fun p : EuclideanSpace ℝ (Fin K) ↦ ∑ i : Fin K, p i) := by
    induction (Finset.univ : Finset (Fin K)) using Finset.induction with
    | empty => simp [continuous_const]
    | insert i s hi ih =>
      have hfun : (fun p : EuclideanSpace ℝ (Fin K) ↦ ∑ x ∈ insert i s, p x) =
          (fun p ↦ p i) + (fun p ↦ ∑ x ∈ s, p x) := by
        ext p
        simp [Finset.sum_insert hi]
      rw [hfun]
      exact (PiLp.continuous_apply 2 _ i).add ih
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) (isClosed_eq hsum_cont continuous_const)
  exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

/-- `probSimplex K` is compact in `EuclideanSpace ℝ (Fin K)`. -/
theorem isCompact_probSimplex (K : ℕ) : IsCompact (probSimplex K) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin K)) 1).of_isClosed_subset
    (isClosed_probSimplex K) fun p hp ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖p‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin K, ‖p i‖ ^ 2 = ∑ i : Fin K, p i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : Fin K, p i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcc := mem_Icc_of_mem_probSimplex hp i
        nlinarith [hcc.1, hcc.2]
      _ = 1 := hp.2
  nlinarith [norm_nonneg p]

/-- Every standard basis vector `EuclideanSpace.single y (1 : ℝ)` belongs to `probSimplex K`. -/
theorem single_mem_probSimplex {K : ℕ} (y : Fin K) :
    EuclideanSpace.single y (1 : ℝ) ∈ probSimplex K := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [PiLp.single_apply]
    split_ifs <;> norm_num
  · simp [PiLp.single_apply]

/-- The uniform probability distribution `u = K⁻¹ • 1` on `Fin K`. -/
noncomputable def uniformDist (K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun _ : Fin K ↦ (K : ℝ)⁻¹)

/-- Coordinate evaluation of `uniformDist`. -/
@[simp, grind =]
theorem uniformDist_apply (K : ℕ) (i : Fin K) : uniformDist K i = (K : ℝ)⁻¹ :=
  rfl

/-- For `K ≥ 1` (`[NeZero K]`), `uniformDist K` belongs to `probSimplex K`. -/
theorem uniformDist_mem_probSimplex (K : ℕ) [NeZero K] : uniformDist K ∈ probSimplex K := by
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg K), ?_⟩
  simp only [uniformDist_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne K))

/-- For `K ≥ 1` (`[NeZero K]`), `probSimplex K` is nonempty. -/
theorem nonempty_probSimplex (K : ℕ) [NeZero K] : (probSimplex K).Nonempty :=
  ⟨uniformDist K, uniformDist_mem_probSimplex K⟩

/-- Squared Euclidean distance between any two distributions in `probSimplex K` is at most `2`. -/
theorem norm_sub_sq_le_two_of_mem_probSimplex {K : ℕ} {p q : EuclideanSpace ℝ (Fin K)}
    (hp : p ∈ probSimplex K) (hq : q ∈ probSimplex K) :
    ‖p - q‖ ^ 2 ≤ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    ∑ i : Fin K, ‖(p - q) i‖ ^ 2 = ∑ i : Fin K, (p i - q i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ i : Fin K, (p i + q i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hp_i := mem_Icc_of_mem_probSimplex hp i
      have hq_i := mem_Icc_of_mem_probSimplex hq i
      nlinarith [hp_i.1, hp_i.2, hq_i.1, hq_i.2]
    _ = ∑ i : Fin K, p i + ∑ i : Fin K, q i := Finset.sum_add_distrib
    _ = 2 := by rw [hp.2, hq.2]; norm_num

/-- Euclidean distance between any two distributions in `probSimplex K` is at most `√2`. -/
theorem norm_sub_le_sqrt_two_of_mem_probSimplex {K : ℕ} {p q : EuclideanSpace ℝ (Fin K)}
    (hp : p ∈ probSimplex K) (hq : q ∈ probSimplex K) :
    ‖p - q‖ ≤ Real.sqrt 2 :=
  Real.le_sqrt_of_sq_le (norm_sub_sq_le_two_of_mem_probSimplex hp hq)

/-- For any `p ∈ probSimplex K` and class index `y : Fin K`, `‖p - e_y‖ ≤ √2`. -/
theorem norm_sub_single_le_sqrt_two {K : ℕ} {p : EuclideanSpace ℝ (Fin K)}
    (hp : p ∈ probSimplex K) (y : Fin K) :
    ‖p - EuclideanSpace.single y (1 : ℝ)‖ ≤ Real.sqrt 2 :=
  norm_sub_le_sqrt_two_of_mem_probSimplex hp (single_mem_probSimplex y)

/-! ### Categorical Bregman scores, conditional risk, and strict propriety -/

/-- The negatively oriented categorical Bregman score `ℓ_F(p, y) = D_F(e_y, p)` associated with a
generator `F : EuclideanSpace ℝ (Fin K) → ℝ`, predicted distribution `p`, and outcome `y`. -/
noncomputable def bregmanScore {K : ℕ} (F : EuclideanSpace ℝ (Fin K) → ℝ)
    (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) : ℝ :=
  bregmanDivergence F (EuclideanSpace.single y (1 : ℝ)) p

/-- Definitional unfolding of `bregmanScore`. -/
theorem bregmanScore_def {K : ℕ} (F : EuclideanSpace ℝ (Fin K) → ℝ)
    (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    bregmanScore F p y = bregmanDivergence F (EuclideanSpace.single y (1 : ℝ)) p :=
  rfl

/-- Gradient representation of `bregmanScore` when `F` is Fréchet differentiable at `p`. -/
theorem bregmanScore_eq_sub_inner_gradient {K : ℕ} {F : EuclideanSpace ℝ (Fin K) → ℝ}
    {p : EuclideanSpace ℝ (Fin K)} (hF : DifferentiableAt ℝ F p) (y : Fin K) :
    bregmanScore F p y =
      F (EuclideanSpace.single y (1 : ℝ)) - F p -
        ⟪gradient F p, EuclideanSpace.single y (1 : ℝ) - p⟫_ℝ := by
  rw [bregmanScore_def, hF.hasGradientAt.hasFDerivAt.bregmanDivergence_eq,
    InnerProductSpace.toDual_apply_apply]

/-- Expected (conditional) risk `R_F(η, p) = ∑ y, η y * ℓ_F(p, y)` of reported distribution `p`
under true conditional class distribution `η`. -/
noncomputable def conditionalRisk {K : ℕ} (F : EuclideanSpace ℝ (Fin K) → ℝ)
    (η p : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∑ y : Fin K, η y * bregmanScore F p y

/-- Definitional unfolding of `conditionalRisk`. -/
theorem conditionalRisk_def {K : ℕ} (F : EuclideanSpace ℝ (Fin K) → ℝ)
    (η p : EuclideanSpace ℝ (Fin K)) :
    conditionalRisk F η p = ∑ y : Fin K, η y * bregmanScore F p y :=
  rfl

/-- A negatively oriented multiclass scoring rule `ℓ : EuclideanSpace ℝ (Fin K) → Fin K → ℝ` is
proper on `probSimplex K` if truthful reporting `p = η` minimizes expected score under every
`η ∈ probSimplex K`. -/
def IsProperScore (K : ℕ) (ℓ : EuclideanSpace ℝ (Fin K) → Fin K → ℝ) : Prop :=
  ∀ ⦃η⦄, η ∈ probSimplex K → ∀ ⦃p⦄, p ∈ probSimplex K →
    ∑ y : Fin K, η y * ℓ η y ≤ ∑ y : Fin K, η y * ℓ p y

/-- Definitional unfolding of `IsProperScore`. -/
theorem isProperScore_def (K : ℕ) (ℓ : EuclideanSpace ℝ (Fin K) → Fin K → ℝ) :
    IsProperScore K ℓ ↔
      ∀ ⦃η⦄, η ∈ probSimplex K → ∀ ⦃p⦄, p ∈ probSimplex K →
        ∑ y : Fin K, η y * ℓ η y ≤ ∑ y : Fin K, η y * ℓ p y :=
  Iff.rfl

/-- A negatively oriented multiclass scoring rule `ℓ : EuclideanSpace ℝ (Fin K) → Fin K → ℝ` is
strictly proper on `probSimplex K` if truthful reporting `p = η` is the unique minimizer of
expected score under every `η ∈ probSimplex K`. -/
def IsStrictlyProperScore (K : ℕ) (ℓ : EuclideanSpace ℝ (Fin K) → Fin K → ℝ) : Prop :=
  ∀ ⦃η⦄, η ∈ probSimplex K → ∀ ⦃p⦄, p ∈ probSimplex K → p ≠ η →
    ∑ y : Fin K, η y * ℓ η y < ∑ y : Fin K, η y * ℓ p y

/-- Definitional unfolding of `IsStrictlyProperScore`. -/
theorem isStrictlyProperScore_def (K : ℕ) (ℓ : EuclideanSpace ℝ (Fin K) → Fin K → ℝ) :
    IsStrictlyProperScore K ℓ ↔
      ∀ ⦃η⦄, η ∈ probSimplex K → ∀ ⦃p⦄, p ∈ probSimplex K → p ≠ η →
        ∑ y : Fin K, η y * ℓ η y < ∑ y : Fin K, η y * ℓ p y :=
  Iff.rfl

/-- Any strictly proper scoring rule is proper. -/
theorem IsStrictlyProperScore.isProperScore {K : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin K) → Fin K → ℝ} (h : IsStrictlyProperScore K ℓ) :
    IsProperScore K ℓ := by
  intro η hη p hp
  by_cases hpe : p = η
  · subst hpe
    exact le_rfl
  · exact (h hη hp hpe).le

private lemma sum_smul_single_eq {K : ℕ} (η : EuclideanSpace ℝ (Fin K)) :
    ∑ y : Fin K, η y • EuclideanSpace.single y (1 : ℝ) = η := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Bregman conditional regret identity**: for `η ∈ probSimplex K` and any generator `F` Fréchet
differentiable at `p` and `η`, `R_F(η, p) - R_F(η, η) = D_F(η, p)`. -/
theorem conditionalRisk_sub_self_eq_bregmanDivergence {K : ℕ}
    {F : EuclideanSpace ℝ (Fin K) → ℝ} {η p : EuclideanSpace ℝ (Fin K)}
    (hη : η ∈ probSimplex K) (hp_diff : DifferentiableAt ℝ F p)
    (hη_diff : DifferentiableAt ℝ F η) :
    conditionalRisk F η p - conditionalRisk F η η = bregmanDivergence F η p := by
  have hscore : ∀ q : EuclideanSpace ℝ (Fin K), DifferentiableAt ℝ F q →
      conditionalRisk F η q =
        (∑ y : Fin K, η y * F (EuclideanSpace.single y (1 : ℝ))) - F q -
          fderiv ℝ F q (η - q) := by
    intro q hq
    rw [conditionalRisk_def]
    have hterm : ∀ y : Fin K, η y * bregmanScore F q y =
        η y * F (EuclideanSpace.single y (1 : ℝ)) - η y * F q -
          fderiv ℝ F q (η y • EuclideanSpace.single y (1 : ℝ) - η y • q) := by
      intro y
      rw [bregmanScore_def, hq.hasFDerivAt.bregmanDivergence_eq, map_sub, map_sub, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hη.2, one_mul, ← map_sum,
      Finset.sum_sub_distrib, ← Finset.sum_smul, sum_smul_single_eq, hη.2, one_smul]
  rw [hscore p hp_diff, hscore η hη_diff, sub_self, map_zero, sub_zero,
    hp_diff.hasFDerivAt.bregmanDivergence_eq]
  ring

/-- If `F` is differentiable and strictly convex on a set `U` containing `probSimplex K`, then the
associated categorical Bregman score `bregmanScore F` is strictly proper on `probSimplex K`. -/
theorem isStrictlyProperScore_of_strictConvexOn {K : ℕ} {U : Set (EuclideanSpace ℝ (Fin K))}
    {F : EuclideanSpace ℝ (Fin K) → ℝ} (hsub : probSimplex K ⊆ U)
    (hconv : StrictConvexOn ℝ U F) (hdiff : ∀ x ∈ U, DifferentiableAt ℝ F x) :
    IsStrictlyProperScore K (bregmanScore F) := by
  have hconv_simp : StrictConvexOn ℝ (probSimplex K) F :=
    hconv.subset hsub (convex_probSimplex K)
  have htan := (strictConvexOn_iff_tangent_lt_of_hasFDerivWithinAt (convex_probSimplex K)
    fun x hx ↦ (hdiff x (hsub hx)).hasFDerivAt.hasFDerivWithinAt).mp hconv_simp
  intro η hη p hp hpe
  change conditionalRisk F η η < conditionalRisk F η p
  have hreg := conditionalRisk_sub_self_eq_bregmanDivergence hη
    (hdiff p (hsub hp)) (hdiff η (hsub hη))
  have hbreg_pos : 0 < bregmanDivergence F η p := by
    rw [(hdiff p (hsub hp)).hasFDerivAt.bregmanDivergence_eq]
    linarith [htan η hη p hp hpe.symm]
  linarith

/-- Two-sided quadratic Bregman divergence sandwich on `probSimplex K` for an `m`-strongly convex
and `M`-gradient-Lipschitz generator `F` on a convex set `U ⊇ probSimplex K`. -/
theorem bregmanDivergence_sandwich_of_strongConvexOn_of_lipschitz {K : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin K))} {F : EuclideanSpace ℝ (Fin K) → ℝ} {m M : ℝ}
    (hsub : probSimplex K ⊆ U) (hstrong : StrongConvexOn U m F)
    (hdiff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hlip : ∀ u ∈ U, ∀ v ∈ U, ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ M * ‖u - v‖)
    {η p : EuclideanSpace ℝ (Fin K)} (hη : η ∈ probSimplex K) (hp : p ∈ probSimplex K) :
    m / 2 * ‖η - p‖ ^ 2 ≤ bregmanDivergence F η p ∧
      bregmanDivergence F η p ≤ M / 2 * ‖η - p‖ ^ 2 := by
  have hp_diff : DifferentiableAt ℝ F p := hdiff p (hsub hp)
  refine ⟨?_, ?_⟩
  · have hlow := hstrong.add_add_le_of_hasFDerivWithinAt (hsub hp) (hsub hη)
      hp_diff.hasFDerivAt.hasFDerivWithinAt
    rw [hp_diff.hasFDerivAt.bregmanDivergence_eq]
    linarith
  · have hupp := le_add_fderiv_add_div_two (convex_probSimplex K)
      (fun x hx ↦ (hdiff x (hsub hx)).hasFDerivAt.hasFDerivWithinAt)
      (fun u hu v hv ↦ hlip u (hsub hu) v (hsub hv)) hη hp
    rw [hp_diff.hasFDerivAt.bregmanDivergence_eq]
    linarith

/-- Two-sided quadratic Bregman divergence sandwich on `probSimplex K` for a `C²` generator `F`
whose Hessian satisfies `m I ≤ H_F(z) ≤ M I` across an open convex set `U ⊇ probSimplex K`. -/
theorem bregmanDivergence_sandwich_of_hessian_bounds {K : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin K))} {F : EuclideanSpace ℝ (Fin K) → ℝ} {m M : ℝ}
    (hU : IsOpen U) (hU_conv : Convex ℝ U) (hsub : probSimplex K ⊆ U)
    (hF : ContDiffOn ℝ 2 F U)
    (hlow : ∀ z ∈ U, ∀ v : EuclideanSpace ℝ (Fin K),
      m * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient F) z v⟫_ℝ)
    (hupp : ∀ z ∈ U, ∀ v : EuclideanSpace ℝ (Fin K),
      ⟪v, fderiv ℝ (gradient F) z v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    {η p : EuclideanSpace ℝ (Fin K)} (hη : η ∈ probSimplex K) (hp : p ∈ probSimplex K) :
    m / 2 * ‖η - p‖ ^ 2 ≤ bregmanDivergence F η p ∧
      bregmanDivergence F η p ≤ M / 2 * ‖η - p‖ ^ 2 :=
  ⟨PaperLib.Optimization.half_mul_norm_sq_le_bregmanDivergence_of_le_hessian hU hU_conv hF hlow
    (hsub hη) (hsub hp),
   PaperLib.Optimization.bregmanDivergence_le_half_mul_norm_sq_of_hessian_le hU hU_conv hF hupp
    (hsub hη) (hsub hp)⟩

/-! ### Probability-space gradient and Softmax Jacobian bounds -/

private lemma opNorm_le_of_symmetric_quad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric) {M : ℝ}
    (hM : 0 ≤ M) (hquad : ∀ v : E, |⟪v, T v⟫_ℝ| ≤ M * ‖v‖ ^ 2) :
    ‖T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound T hM fun v ↦ ?_
  by_cases hTv : T v = 0
  · rw [hTv, norm_zero]
    positivity
  · by_cases hv : v = 0
    · simp [hv]
    · set w : E := (‖v‖ / ‖T v‖) • T v
      have hw_norm : ‖w‖ = ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hTv)]
      have hpol : 4 * ⟪w, T v⟫_ℝ = ⟪v + w, T (v + w)⟫_ℝ - ⟪v - w, T (v - w)⟫_ℝ := by
        have hsym : ⟪v, T w⟫_ℝ = ⟪w, T v⟫_ℝ := (hT v w).symm.trans (real_inner_comm _ _)
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        linarith
      have hpar : ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real]
        ring
      have h1 := (abs_le.mp (hquad (v + w))).2
      have h2 := (abs_le.mp (hquad (v - w))).1
      have h4 : 4 * ⟪w, T v⟫_ℝ ≤ 4 * (M * ‖v‖ ^ 2) := by
        rw [hpol]
        have hsum : M * ‖v + w‖ ^ 2 + M * ‖v - w‖ ^ 2 = 4 * (M * ‖v‖ ^ 2) := by
          rw [← mul_add, hpar, hw_norm]
          ring
        linarith
      have hinner_w : ⟪w, T v⟫_ℝ = ‖v‖ * ‖T v‖ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq]
        field_simp [norm_ne_zero_iff.mpr hTv]
      rw [hinner_w] at h4
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      nlinarith

/-- **Probability-space gradient of a Bregman divergence in its second argument**: for any fixed
target `q` and any `C²` generator `F` near `p`, `∇_p D_F(q, p) = H_F(p)(p - q)`, where
`H_F(p) = fderiv ℝ (gradient F) p`. -/
theorem hasGradientAt_bregmanDivergence_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {p : E} (hF : ContDiffAt ℝ 2 F p)
    (q : E) :
    HasGradientAt (fun r ↦ bregmanDivergence F q r)
      (fderiv ℝ (gradient F) p (p - q)) p := by
  have hdiff_F : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ F y :=
    (hF.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by decide)
  have hdiff_g : DifferentiableAt ℝ (gradient F) p :=
    (hF.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hH_symm : ((fderiv ℝ (gradient F) p : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient hdiff_F hdiff_g.hasFDerivAt
  have heq : (fun r ↦ bregmanDivergence F q r) =ᶠ[𝓝 p]
      fun r ↦ F q - F r - ⟪gradient F r, q - r⟫_ℝ := by
    filter_upwards [hdiff_F] with r hr
    rw [hr.hasGradientAt.hasFDerivAt.bregmanDivergence_eq, InnerProductSpace.toDual_apply_apply]
  have hderiv : HasFDerivAt (fun r ↦ F q - F r - ⟪gradient F r, q - r⟫_ℝ)
      (innerSL ℝ (fderiv ℝ (gradient F) p (p - q))) p := by
    have hF_at := hdiff_F.self_of_nhds.hasGradientAt.hasFDerivAt
    have h1 := hdiff_g.hasFDerivAt.inner ℝ ((hasFDerivAt_const q p).sub (hasFDerivAt_id p))
    have hsub := ((hasFDerivAt_const (F q) p).sub hF_at).sub h1
    refine hsub.congr_fderiv ?_
    ext h
    have hsym : ⟪q - p, fderiv ℝ (gradient F) p h⟫_ℝ = ⟪fderiv ℝ (gradient F) p (q - p), h⟫_ℝ :=
      (hH_symm (q - p) h).symm
    rw [sub_apply, sub_apply, zero_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, sub_apply, zero_apply,
      ContinuousLinearMap.id_apply]
    dsimp only
    rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, inner_sub_right,
      inner_zero_right, Pi.sub_apply, id_eq, real_inner_comm (q - p) _, hsym,
      show p - q = -(q - p) by abel, map_neg, inner_neg_left]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : innerSL ℝ (fderiv ℝ (gradient F) p (p - q)) =
      InnerProductSpace.toDual ℝ E (fderiv ℝ (gradient F) p (p - q)) := rfl
  rw [← hdual]
  exact hderiv.congr_of_eventuallyEq heq

/-- **Probability-space gradient of a categorical Bregman score**: for any `C²` generator `F` near
`p` and label `y : Fin K`, `∇_p ℓ_F(p, y) = H_F(p)(p - e_y)`. -/
theorem hasGradientAt_bregmanScore {K : ℕ} {F : EuclideanSpace ℝ (Fin K) → ℝ}
    {p : EuclideanSpace ℝ (Fin K)} (hF : ContDiffAt ℝ 2 F p) (y : Fin K) :
    HasGradientAt (fun q ↦ bregmanScore F q y)
      (fderiv ℝ (gradient F) p (p - EuclideanSpace.single y (1 : ℝ))) p :=
  hasGradientAt_bregmanDivergence_right hF (EuclideanSpace.single y (1 : ℝ))

/-- Operator norm bound `‖H_F(p)‖ ≤ M` for the Hessian of a `C²` convex potential satisfying
`⟪v, H_F(p) v⟫ ≤ M ‖v‖²`. -/
theorem opNorm_hessian_le_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : Set E} {F : E → ℝ} {p : E} {M : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hconv : ConvexOn ℝ U F) (hF : ContDiffAt ℝ 2 F p)
    (hM_nn : 0 ≤ M) (hupp : ∀ v : E, ⟪v, fderiv ℝ (gradient F) p v⟫_ℝ ≤ M * ‖v‖ ^ 2) :
    ‖fderiv ℝ (gradient F) p‖ ≤ M := by
  have hdiff_F : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ F y :=
    (hF.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by decide)
  have hdiff_g : DifferentiableAt ℝ (gradient F) p :=
    (hF.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hH_symm : ((fderiv ℝ (gradient F) p : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient hdiff_F hdiff_g.hasFDerivAt
  have hH_pos : (fderiv ℝ (gradient F) p : E →ₗ[ℝ] E).IsPositive :=
    hconv.isPositive_of_hasFDerivAt_gradient (hU.mem_nhds hp) hdiff_F hdiff_g.hasFDerivAt
  refine opNorm_le_of_symmetric_quad hH_symm hM_nn fun v ↦ abs_le.mpr ⟨?_, hupp v⟩
  have hv_nn : 0 ≤ ⟪v, fderiv ℝ (gradient F) p v⟫_ℝ := by
    rw [real_inner_comm]
    exact hH_pos.inner_nonneg_left v
  nlinarith [sq_nonneg ‖v‖]

/-- **Probability-space gradient norm bound**: if `F` is convex on an open neighborhood `U` of
`p ∈ probSimplex K`, `C²` at `p`, and `⟪v, H_F(p) v⟫ ≤ M ‖v‖²`, then
`‖∇_p ℓ_F(p, y)‖ ≤ M √2`. -/
theorem norm_gradient_bregmanScore_le {K : ℕ} {U : Set (EuclideanSpace ℝ (Fin K))}
    {F : EuclideanSpace ℝ (Fin K) → ℝ} {p : EuclideanSpace ℝ (Fin K)} {M : ℝ}
    (hU : IsOpen U) (hpU : p ∈ U) (hp : p ∈ probSimplex K)
    (hconv : ConvexOn ℝ U F) (hF : ContDiffAt ℝ 2 F p) (hM_nn : 0 ≤ M)
    (hupp : ∀ v : EuclideanSpace ℝ (Fin K),
      ⟪v, fderiv ℝ (gradient F) p v⟫_ℝ ≤ M * ‖v‖ ^ 2) (y : Fin K) :
    ‖gradient (fun q ↦ bregmanScore F q y) p‖ ≤ M * Real.sqrt 2 := by
  rw [(hasGradientAt_bregmanScore hF y).gradient]
  have hop : ‖fderiv ℝ (gradient F) p‖ ≤ M :=
    opNorm_hessian_le_of_convexOn hU hpU hconv hF hM_nn hupp
  have hchord : ‖p - EuclideanSpace.single y (1 : ℝ)‖ ≤ Real.sqrt 2 :=
    norm_sub_single_le_sqrt_two hp y
  calc
    ‖fderiv ℝ (gradient F) p (p - EuclideanSpace.single y (1 : ℝ))‖
      ≤ ‖fderiv ℝ (gradient F) p‖ * ‖p - EuclideanSpace.single y (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * Real.sqrt 2 := mul_le_mul hop hchord (norm_nonneg _) hM_nn

/-- The softmax map `z ↦ softmax(z)` on `EuclideanSpace ℝ (Fin K)`. -/
noncomputable def softmaxVec {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (Finset.univ.softmax z)

/-- Coordinate formula for `softmaxVec`. -/
@[simp, grind =]
theorem softmaxVec_apply {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    softmaxVec z i = Real.exp (z i) / ∑ j : Fin K, Real.exp (z j) :=
  rfl

/-- For `K ≥ 1` (`[NeZero K]`), `softmaxVec z` belongs to `probSimplex K`. -/
theorem softmaxVec_mem_probSimplex {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) :
    softmaxVec z ∈ probSimplex K :=
  ⟨fun i ↦ Finset.univ.softmax_nonneg z i, Finset.sum_softmax Finset.univ_nonempty z⟩

/-- The softmax Jacobian operator `J_softmax(p) = Diag(p) - p pᵀ` acting on
`EuclideanSpace ℝ (Fin K)` by `(J_softmax(p) v)_i = p_i (v_i - ∑_j p_j v_j)`. -/
noncomputable def softmaxJacobian {K : ℕ} (p : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ p i * (v i - ∑ j : Fin K, p j * v j)
      map_add' := fun u v ↦ by
        ext i
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : ∑ j : Fin K, p j * (c * v j) = c * ∑ j : Fin K, p j * v j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum]
        ring }

/-- Coordinate evaluation of `softmaxJacobian`. -/
@[simp, grind =]
theorem softmaxJacobian_apply {K : ℕ} (p v : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    softmaxJacobian p v i = p i * (v i - ∑ j : Fin K, p j * v j) :=
  rfl

/-- `softmaxJacobian p` is a self-adjoint (symmetric) linear operator on
`EuclideanSpace ℝ (Fin K)`. -/
theorem isSymmetric_softmaxJacobian {K : ℕ} (p : EuclideanSpace ℝ (Fin K)) :
    (softmaxJacobian p : EuclideanSpace ℝ (Fin K) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin K)).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, softmaxJacobian_apply]
  have h1 : ∑ i : Fin K, v i * (p i * (u i - ∑ j : Fin K, p j * u j)) =
      (∑ i : Fin K, p i * u i * v i) -
        (∑ j : Fin K, p j * u j) * (∑ i : Fin K, p i * v i) := by
    have hterm : ∀ i : Fin K, v i * (p i * (u i - ∑ j : Fin K, p j * u j)) =
        p i * u i * v i - (∑ j : Fin K, p j * u j) * (p i * v i) := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : ∑ i : Fin K, (p i * (v i - ∑ j : Fin K, p j * v j)) * u i =
      (∑ i : Fin K, p i * u i * v i) -
        (∑ i : Fin K, p i * u i) * (∑ j : Fin K, p j * v j) := by
    have hterm : ∀ i : Fin K, (p i * (v i - ∑ j : Fin K, p j * v j)) * u i =
        p i * u i * v i - (p i * u i) * (∑ j : Fin K, p j * v j) := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [h1, h2]

/-- Fréchet derivative of `softmaxVec` at any logit vector `z : EuclideanSpace ℝ (Fin K)`
(`K ≥ 1`): `HasFDerivAt softmaxVec (softmaxJacobian (softmaxVec z)) z`. -/
theorem hasFDerivAt_softmaxVec {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt softmaxVec (softmaxJacobian (softmaxVec z)) z := by
  set Z : ℝ := ∑ j : Fin K, Real.exp (z j)
  have hZ_pos : 0 < Z := Finset.sum_exp_pos Finset.univ_nonempty z
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hZ_deriv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin K) ↦ ∑ j : Fin K, Real.exp (x j))
      (∑ j : Fin K, Real.exp (z j) • EuclideanSpace.proj j) z :=
    HasFDerivAt.fun_sum fun j _ ↦ (EuclideanSpace.proj j).hasFDerivAt.exp
  have hinv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin K) ↦ (∑ j : Fin K, Real.exp (x j))⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ Z⁻¹ Z⁻¹).comp
        (∑ j : Fin K, Real.exp (z j) • EuclideanSpace.proj j)) z :=
    (hasFDerivAt_inv' hZ_ne).comp z hZ_deriv
  have hcoord : ∀ i : Fin K,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin K) ↦ softmaxVec x i)
        ((EuclideanSpace.proj i).comp (softmaxJacobian (softmaxVec z))) z := by
    intro i
    have hnum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin K) ↦ Real.exp (x i))
        (Real.exp (z i) • EuclideanSpace.proj i) z :=
      (EuclideanSpace.proj i).hasFDerivAt.exp
    have hmul := hnum.mul hinv
    convert hmul using 1
    · ext x
      simp [softmaxVec_apply, div_eq_mul_inv]
    · ext v
      simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, softmaxJacobian_apply,
        softmaxVec_apply, add_apply, smul_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
        sum_apply, smul_eq_mul]
      have hsum_sm : ∑ j : Fin K, (Real.exp (z j) / Z) * v j =
          (∑ j : Fin K, Real.exp (z j) * v j) / Z := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ ↦ (mul_div_right_comm _ _ _).symm
      rw [hsum_sm]
      field_simp [hZ_ne]
      ring
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin K) ↦ Finset.univ.softmax x)
      (ContinuousLinearMap.pi fun i ↦
        (EuclideanSpace.proj i).comp (softmaxJacobian (softmaxVec z))) z :=
    hasFDerivAt_pi.mpr hcoord
  have heq_equiv :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ ℝ)).symm.toContinuousLinearMap
      |>.hasFDerivAt).comp z hpi
  exact heq_equiv.congr_fderiv (by ext v i; simp)

/-- **Variance representation of the softmax Jacobian quadratic form**: for any `p` with
`∑ i, p i = 1` and any `v : EuclideanSpace ℝ (Fin K)`,
`⟪v, softmaxJacobian p v⟫ = ∑ i, p i * (v i - ∑ j, p j * v j) ^ 2`. -/
theorem inner_softmaxJacobian_self_eq_variance {K : ℕ} {p : EuclideanSpace ℝ (Fin K)}
    (hp_sum : ∑ i : Fin K, p i = 1) (v : EuclideanSpace ℝ (Fin K)) :
    ⟪v, softmaxJacobian p v⟫_ℝ =
      ∑ i : Fin K, p i * (v i - ∑ j : Fin K, p j * v j) ^ 2 := by
  set μ : ℝ := ∑ j : Fin K, p j * v j
  have hvar : ∑ i : Fin K, p i * (v i - μ) ^ 2 = (∑ i : Fin K, p i * v i ^ 2) - μ ^ 2 := by
    have hterm : ∀ i : Fin K, p i * (v i - μ) ^ 2 = p i * v i ^ 2 - 2 * μ * (p i * v i) +
        μ ^ 2 * p i := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
    change (∑ i : Fin K, p i * v i ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = _
    ring
  rw [hvar, PiLp.inner_apply]
  have hterm : ∀ i : Fin K, ⟪v i, softmaxJacobian p v i⟫_ℝ = p i * v i ^ 2 - μ * (p i * v i) := by
    intro i
    rw [RCLike.inner_apply, RCLike.conj_to_real, softmaxJacobian_apply]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (∑ i : Fin K, p i * v i ^ 2) - μ * μ = _
  ring

/-- **Popoviciu variance bound for the softmax Jacobian quadratic form**: for any `p ∈ probSimplex`
and `v : EuclideanSpace ℝ (Fin K)`, `0 ≤ ⟪v, softmaxJacobian p v⟫ ≤ (1 / 2) * ‖v‖ ^ 2`. -/
theorem inner_softmaxJacobian_self_le {K : ℕ} {p : EuclideanSpace ℝ (Fin K)}
    (hp : p ∈ probSimplex K) (v : EuclideanSpace ℝ (Fin K)) :
    0 ≤ ⟪v, softmaxJacobian p v⟫_ℝ ∧ ⟪v, softmaxJacobian p v⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  rw [inner_softmaxJacobian_self_eq_variance hp.2 v]
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i) (sq_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
    set a : ℝ := Finset.univ.inf' hne v
    set b : ℝ := Finset.univ.sup' hne v
    have hpop : ∑ i : Fin K, p i * (v i - ∑ j : Fin K, p j * v j) ^ 2 ≤ ((b - a) / 2) ^ 2 :=
      ProbabilityTheory.finset_variance_le_sq_of_bounded (fun i _ ↦ hp.1 i) hp.2
        (fun i hi ↦ ⟨Finset.inf'_le v hi, Finset.le_sup' v hi⟩)
    obtain ⟨ia, _, hia⟩ := Finset.exists_mem_eq_inf' hne v
    obtain ⟨ib, _, hib⟩ := Finset.exists_mem_eq_sup' hne v
    have hba : b - a = v ib - v ia := by rw [← hia, ← hib]
    have hrange_sq : (b - a) ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
      rw [hba, PiLp.norm_sq_eq_of_L2]
      have hsq : ∀ i : Fin K, ‖v i‖ ^ 2 = v i ^ 2 := fun i ↦ by
        rw [Real.norm_eq_abs, sq_abs]
      simp_rw [hsq]
      by_cases hab : ia = ib
      · rw [hab, sub_self, zero_pow two_ne_zero]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))
      · have hpair_le : v ib ^ 2 + v ia ^ 2 ≤ ∑ i : Fin K, v i ^ 2 := by
          have hsub : ({ib, ia} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun i _ _ ↦ sq_nonneg (v i))
          rwa [Finset.sum_pair (Ne.symm hab)] at hsum
        nlinarith [sq_nonneg (v ib + v ia)]
    linarith

/-- **Operator norm bound for the softmax Jacobian**: for any `p ∈ probSimplex K`,
`‖softmaxJacobian p‖ ≤ 1 / 2`. -/
theorem norm_softmaxJacobian_le {K : ℕ} {p : EuclideanSpace ℝ (Fin K)}
    (hp : p ∈ probSimplex K) :
    ‖softmaxJacobian p‖ ≤ 1 / 2 := by
  refine opNorm_le_of_symmetric_quad (isSymmetric_softmaxJacobian p) (by norm_num) fun v ↦ ?_
  obtain ⟨hnn, hle⟩ := inner_softmaxJacobian_self_le hp v
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖v‖], hle⟩

/-- **Operator norm bound at `softmaxVec z`**: for `K ≥ 1` (`[NeZero K]`) and any logit vector
`z : EuclideanSpace ℝ (Fin K)`, `‖softmaxJacobian (softmaxVec z)‖ ≤ 1 / 2`. -/
theorem norm_softmaxJacobian_softmaxVec_le {K : ℕ} [NeZero K]
    (z : EuclideanSpace ℝ (Fin K)) :
    ‖softmaxJacobian (softmaxVec z)‖ ≤ 1 / 2 :=
  norm_softmaxJacobian_le (softmaxVec_mem_probSimplex z)

/-- **Logit-space gradient formula for temperature-scaled softmax**: for `K ≥ 1` (`[NeZero K]`),
temperature `T : ℝ`, logit vector `z`, and `F` which is `C²` at `p = softmaxVec (T⁻¹ • z)`,
`∇_z (ℓ_F(softmax(z / T), y)) = T⁻¹ • J_softmax(p) (H_F(p)(p - e_y))`. -/
theorem hasGradientAt_bregmanScore_softmax_div {K : ℕ} [NeZero K]
    {F : EuclideanSpace ℝ (Fin K) → ℝ} (T : ℝ)
    (z : EuclideanSpace ℝ (Fin K)) (hF : ContDiffAt ℝ 2 F (softmaxVec (T⁻¹ • z))) (y : Fin K) :
    HasGradientAt (fun w ↦ bregmanScore F (softmaxVec (T⁻¹ • w)) y)
      (T⁻¹ • softmaxJacobian (softmaxVec (T⁻¹ • z))
        (fderiv ℝ (gradient F) (softmaxVec (T⁻¹ • z))
          (softmaxVec (T⁻¹ • z) - EuclideanSpace.single y (1 : ℝ)))) z := by
  set p := softmaxVec (T⁻¹ • z)
  have hscale : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin K) ↦ T⁻¹ • w)
      (T⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))) z :=
    (hasFDerivAt_id z).const_smul T⁻¹
  have hsm : HasFDerivAt (fun w ↦ softmaxVec (T⁻¹ • w))
      ((softmaxJacobian p).comp (T⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)))) z :=
    (hasFDerivAt_softmaxVec (T⁻¹ • z)).comp z hscale
  have hcomp := (hasGradientAt_bregmanScore hF y).hasFDerivAt.comp z hsm
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  have hsym :
      ⟪fderiv ℝ (gradient F) p (p - EuclideanSpace.single y (1 : ℝ)), softmaxJacobian p v⟫_ℝ =
        ⟪softmaxJacobian p (fderiv ℝ (gradient F) p (p - EuclideanSpace.single y (1 : ℝ))), v⟫_ℝ :=
    ((isSymmetric_softmaxJacobian p) _ v).symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, hsym]

/-- **Temperature-scaled logit gradient norm bound**: for `K ≥ 1` (`[NeZero K]`), temperature
`0 < T`, logit vector `z`, and `F` convex on an open neighborhood `U` of `p = softmaxVec (T⁻¹ • z)`,
`C²` at `p`, and satisfying `⟪v, H_F(p) v⟫ ≤ M ‖v‖²` (`0 ≤ M`),
`‖∇_z ℓ_F(softmax(z / T), y)‖ ≤ M / (√2 * T)`. -/
theorem norm_gradient_bregmanScore_softmax_div_le {K : ℕ} [NeZero K]
    {U : Set (EuclideanSpace ℝ (Fin K))} {F : EuclideanSpace ℝ (Fin K) → ℝ}
    {T M : ℝ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin K))
    (hU : IsOpen U) (hpU : softmaxVec (T⁻¹ • z) ∈ U) (hconv : ConvexOn ℝ U F)
    (hF : ContDiffAt ℝ 2 F (softmaxVec (T⁻¹ • z))) (hM_nn : 0 ≤ M)
    (hupp : ∀ v : EuclideanSpace ℝ (Fin K),
      ⟪v, fderiv ℝ (gradient F) (softmaxVec (T⁻¹ • z)) v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (y : Fin K) :
    ‖gradient (fun w ↦ bregmanScore F (softmaxVec (T⁻¹ • w)) y) z‖ ≤
      M / (Real.sqrt 2 * T) := by
  set p := softmaxVec (T⁻¹ • z)
  rw [(hasGradientAt_bregmanScore_softmax_div T z hF y).gradient]
  have hJ : ‖softmaxJacobian p‖ ≤ 1 / 2 := norm_softmaxJacobian_softmaxVec_le (T⁻¹ • z)
  have hH : ‖fderiv ℝ (gradient F) p‖ ≤ M :=
    opNorm_hessian_le_of_convexOn hU hpU hconv hF hM_nn hupp
  have hchord : ‖p - EuclideanSpace.single y (1 : ℝ)‖ ≤ Real.sqrt 2 :=
    norm_sub_single_le_sqrt_two (softmaxVec_mem_probSimplex (T⁻¹ • z)) y
  have hnorm_bound :
      ‖T⁻¹ • softmaxJacobian p (fderiv ℝ (gradient F) p (p - EuclideanSpace.single y (1 : ℝ)))‖ ≤
        T⁻¹ * ((1 / 2 : ℝ) * (M * Real.sqrt 2)) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
    calc
      ‖softmaxJacobian p (fderiv ℝ (gradient F) p (p - EuclideanSpace.single y (1 : ℝ)))‖
        ≤ ‖softmaxJacobian p‖ *
            ‖fderiv ℝ (gradient F) p (p - EuclideanSpace.single y (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 / 2 : ℝ) * (M * Real.sqrt 2) := by
          refine mul_le_mul hJ ?_ (norm_nonneg _) (by norm_num)
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hH hchord (norm_nonneg _) hM_nn)
  refine hnorm_bound.trans_eq ?_
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hT.ne', hsqrt2]
  nlinarith [hsq2]

end Papers.arxiv_2606_29471
