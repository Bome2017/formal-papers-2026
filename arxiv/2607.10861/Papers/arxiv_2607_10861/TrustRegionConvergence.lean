module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Luhao Xue, Xiaoming Yuan, and
   Hangrui Yue, "Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical
   Foundations", arXiv:2607.10861, https://arxiv.org/abs/2607.10861. Original paper copyright
   (c) 2026 Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_10861.LineSearch
public import Papers.arxiv_2607_10861.TrustRegionCG
public import Papers.arxiv_2607_10861.UniformRegularity
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Global Convergence of the Riemannian Trust-Region Method

Section 8.2 (`subsec:tr-convergence`, lines 3088--3137 of
`Part_I_Final.tex`) of Song, Xue, Yuan, and Yue (*Optimization
on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical Foundations*, `arXiv:2607.10861`):
uniform pullback objective and step ratio, model-accuracy bound `(8.19)`, trust-region iterate
sequence for Algorithm 3 (`alg:trust-region`), sublevel invariance and objective monotonicity,
global first-order liminf convergence (Theorem 8.1), and constructive existence using
`projCGSteihaug`.

## Main declarations

- `Papers.arxiv_2607_10861.uniformPullbackObj`
- `Papers.arxiv_2607_10861.uniformTrStepRatio`
- `Papers.arxiv_2607_10861.uniformTrStepRatio_eventuallyEq_trStepRatio`
- `Papers.arxiv_2607_10861.uniformTrModel_sub_pullback_le`
- `Papers.arxiv_2607_10861.exists_uniformTrModel_sub_pullback_le`
- `Papers.arxiv_2607_10861.IsTrustRegionSequence`
- `Papers.arxiv_2607_10861.iterate_mem_feasibleSublevel_tr`
- `Papers.arxiv_2607_10861.frequently_riemannianGrad_norm_lt`
- `Papers.arxiv_2607_10861.liminf_riemannianGrad_norm_eq_zero`
- `Papers.arxiv_2607_10861.exists_projCG_trustRegion_sequence`

## Source correspondence

- Sublevel set `X = {x ∈ M^B | J^B(x) ≤ J^B(x^0)}` and boundedness: `feasibleSublevel`,
  `isBounded_feasibleSublevel`.
- Model-accuracy bound `(8.19)` (`eqn:mk-Jk`) via Theorems 5.4 and 5.5:
  `uniformTrModel_sub_pullback_le`, `exists_uniformTrModel_sub_pullback_le`.
- Algorithm 3 (`alg:trust-region`) iterates and monotonicity: `uniformPullbackObj`,
  `uniformTrStepRatio`, `IsTrustRegionSequence`, `iterate_mem_feasibleSublevel_tr`.
- Theorem 8.1 (`liminf_{k → ∞} ‖grad J^B(x^k)‖ = 0`): `frequently_riemannianGrad_norm_lt`,
  `liminf_riemannianGrad_norm_eq_zero`.
- Algorithm 3 instantiated with Algorithm 5 (`Remark 8.5` + Theorem 8.1):
  `exists_projCG_trustRegion_sequence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open Filter Topology
open scoped InnerProductSpace

section UniformPullbackAndModelAccuracy

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Lifted pullback objective `J_x^B(v) = J(R_x^B(v))` using the uniform local retraction on `S`. -/
noncomputable def uniformPullbackObj (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (S : Set E) (x v : E) : ℝ :=
  J.val (uniformRetract R P B S x v)

/-- Defining formula for `uniformPullbackObj`. -/
theorem uniformPullbackObj_def (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (S : Set E) (x v : E) :
    uniformPullbackObj J R P B S x v = J.val (uniformRetract R P B S x v) :=
  rfl

/-- At `v = 0` and `x ∈ S`, `uniformPullbackObj J R P B S x 0 = J.val x`. -/
theorem uniformPullbackObj_zero (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {S : Set E} (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S)
    (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    (hR : IsRetractionUniformlyBounded R) {x : E} (hx : x ∈ S) :
    uniformPullbackObj J R P B S x 0 = J.val x := by
  obtain ⟨_, _, _, _, hspec⟩ := uniformRetract_spec R P B hSf hSb hCoer hP hR
  rw [uniformPullbackObj_def, (hspec x hx).2.2.2.1]

/-- Trust-region agreement ratio `ρ_k` `(8.4)` evaluated via the uniform retraction on `S`. -/
noncomputable def uniformTrStepRatio (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (S : Set E) (x : E) (p : feasibleTangent M B x) : ℝ :=
  (J.val x - uniformPullbackObj J R P B S x (p : E)) /
    (trModel J R P B x 0 - trModel J R P B x p)

/-- Defining formula for `uniformTrStepRatio`. -/
theorem uniformTrStepRatio_def (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (S : Set E) (x : E) (p : feasibleTangent M B x) :
    uniformTrStepRatio J R P B S x p =
      (J.val x - uniformPullbackObj J R P B S x (p : E)) /
        (trModel J R P B x 0 - trModel J R P B x p) :=
  rfl

/-- Guard lemma: `uniformTrStepRatio` evaluates to `0` at `p = 0`. -/
@[simp]
theorem uniformTrStepRatio_zero (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (S : Set E) (x : E) :
    uniformTrStepRatio J R P B S x 0 = 0 := by
  simp [uniformTrStepRatio_def]

/-- Near `0 : feasibleTangent M B x`, `uniformTrStepRatio` agrees eventually with `trStepRatio`. -/
theorem uniformTrStepRatio_eventuallyEq_trStepRatio (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {S : Set E} (hSf : S ⊆ feasibleSet M B)
    (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) {x : E}
    (hx : x ∈ S) :
    (fun p : feasibleTangent M B x ↦ uniformTrStepRatio J R P B S x p) =ᶠ[𝓝 0]
      fun p : feasibleTangent M B x ↦ trStepRatio J R P B x p := by
  have hxF := hSf hx
  have hL := hCoer.isCouplingInvertible x hxF
  filter_upwards [uniformRetract_eventuallyEq_feasibleRetract R P B hSf hSb hCoer hP hR hx] with
    p hp
  rw [uniformTrStepRatio_def, trStepRatio_def, pullbackObj_zero J R P B hxF hL,
    uniformPullbackObj_def, pullbackObj_def, hp]

private theorem isRetractionSecondOrderBounded_of {M : EmbeddedHilbertSubmanifold E}
    {R : GlobalRetraction M} (hR : IsRetractionUniformlyBounded R) :
    IsRetractionSecondOrderBounded R := by
  rw [isRetractionSecondOrderBounded_def]
  intro S hSM hSb
  obtain ⟨σ, hσ, _, _, K₂, hK₂, hbd⟩ := (isRetractionUniformlyBounded_iff R).mp hR S hSM hSb
  rw [isBounded_iff_forall_norm_le]
  refine ⟨K₂, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (R.norm_tangentSecondOrderOp_le_iff (hSM hx) hK₂.le).mpr
    (hbd x hx 0 (Submodule.zero_mem _) (by simpa only [norm_zero] using hσ.le)).2

/-- Model-accuracy estimate `(8.19)`: if `J_x^B` is radially Lipschitz-`C^1` on `S` with
constants `β_RL, Δ_RL` and `‖Hess J_x^B(0)‖ ≤ β_H`, then for all `x ∈ S` and
`p : feasibleTangent M B x` with `‖p‖ ≤ Δ_RL`,
`|m_k(p) - J_x^B(p)| ≤ ((β_H + β_RL) / 2) * ‖p‖^2 ≤ max β_H β_RL * ‖p‖^2`. -/
theorem uniformTrModel_sub_pullback_le {J : CoerciveObjective E} {M : EmbeddedHilbertSubmanifold E}
    {R : GlobalRetraction M} {P : SubmanifoldProjection M} {B : AffineConstraint E Y} {S : Set E}
    {β_RL Δ_RL β_H : ℝ} (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S)
    (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    (hR : IsRetractionUniformlyBounded R) (hRL : IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL)
    {x : E} (hx : x ∈ S) (hH : ‖pullbackHessOp J R P B x‖ ≤ β_H)
    (p : feasibleTangent M B x) (hp : ‖p‖ ≤ Δ_RL) :
    |trModel J R P B x p - uniformPullbackObj J R P B S x (p : E)| ≤
      ((β_H + β_RL) / 2) * ‖p‖ ^ 2 ∧
    |trModel J R P B x p - uniformPullbackObj J R P B S x (p : E)| ≤
      max β_H β_RL * ‖p‖ ^ 2 := by
  have h1 : |⟪pullbackHessOp J R P B x p, p⟫_ℝ| ≤ β_H * ‖p‖ ^ 2 := by
    calc |⟪pullbackHessOp J R P B x p, p⟫_ℝ|
      _ ≤ ‖pullbackHessOp J R P B x p‖ * ‖p‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖pullbackHessOp J R P B x‖ * ‖p‖) * ‖p‖ :=
          mul_le_mul_of_nonneg_right ((pullbackHessOp J R P B x).le_opNorm p) (norm_nonneg p)
      _ ≤ (β_H * ‖p‖) * ‖p‖ := by gcongr
      _ = β_H * ‖p‖ ^ 2 := by ring
  have h2 : |J.val (uniformRetract R P B S x (p : E)) - J.val x -
      ⟪riemannianGrad J M B x, (p : E)⟫_ℝ| ≤ (β_RL / 2) * ‖p‖ ^ 2 :=
    hRL.pullback_sub_le hSf hSb hCoer hP hR hx p.2 hp
  have hdiff : trModel J R P B x p - uniformPullbackObj J R P B S x (p : E) =
      (1 / 2 : ℝ) * ⟪pullbackHessOp J R P B x p, p⟫_ℝ -
        (J.val (uniformRetract R P B S x (p : E)) - J.val x -
          ⟪riemannianGrad J M B x, (p : E)⟫_ℝ) := by
    rw [trModel_def, uniformPullbackObj_def]; ring
  have hhalf : |trModel J R P B x p - uniformPullbackObj J R P B S x (p : E)| ≤
      ((β_H + β_RL) / 2) * ‖p‖ ^ 2 := by
    rw [hdiff]
    calc |(1 / 2 : ℝ) * ⟪pullbackHessOp J R P B x p, p⟫_ℝ -
            (J.val (uniformRetract R P B S x (p : E)) - J.val x -
              ⟪riemannianGrad J M B x, (p : E)⟫_ℝ)|
      _ ≤ |(1 / 2 : ℝ) * ⟪pullbackHessOp J R P B x p, p⟫_ℝ| +
            |J.val (uniformRetract R P B S x (p : E)) - J.val x -
              ⟪riemannianGrad J M B x, (p : E)⟫_ℝ| := abs_sub _ _
      _ = (1 / 2 : ℝ) * |⟪pullbackHessOp J R P B x p, p⟫_ℝ| +
            |J.val (uniformRetract R P B S x (p : E)) - J.val x -
              ⟪riemannianGrad J M B x, (p : E)⟫_ℝ| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) * (β_H * ‖p‖ ^ 2) + (β_RL / 2) * ‖p‖ ^ 2 := add_le_add (by gcongr) h2
      _ = ((β_H + β_RL) / 2) * ‖p‖ ^ 2 := by ring
  refine ⟨hhalf, hhalf.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖p‖))⟩
  linarith [le_max_left β_H β_RL, le_max_right β_H β_RL]

/-- Combined uniform model-accuracy bound on any bounded feasible subset `S ⊆ feasibleSet M B`. -/
theorem exists_uniformTrModel_sub_pullback_le (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {S : Set E} (hSf : S ⊆ feasibleSet M B)
    (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) :
    ∃ β_RL > 0, ∃ Δ_RL > 0, ∃ β_H > 0,
      Δ_RL < uniformRetractRadius R P B S ∧
      IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL ∧
      (∀ x ∈ S, ‖pullbackHessOp J R P B x‖ ≤ β_H) ∧
      ∀ x ∈ S, ∀ p : feasibleTangent M B x, ‖p‖ ≤ Δ_RL →
        |trModel J R P B x p - uniformPullbackObj J R P B S x (p : E)| ≤
          ((β_H + β_RL) / 2) * ‖p‖ ^ 2 ∧
        |trModel J R P B x p - uniformPullbackObj J R P B S x (p : E)| ≤
          max β_H β_RL * ‖p‖ ^ 2 := by
  obtain ⟨β_RL, hβRL, hRL⟩ := exists_isRadiallyLipschitzC1 J R P B hSf hSb hCoer hP hR
  obtain ⟨_, _, β_H, hβH, hbd⟩ := exists_uniform_grad_hess_opNorm_bounds J R P B hSf hSb hCoer hP
    (isRetractionSecondOrderBounded_of hR)
  exact ⟨β_RL, hβRL, uniformRetractRadius R P B S / 2, hRL.2.1, β_H, hβH, hRL.2.2.1, hRL,
    fun x hx ↦ (hbd x hx).2, fun x hx p hp ↦ uniformTrModel_sub_pullback_le hSf hSb hCoer hP hR
      hRL hx (hbd x hx).2 p hp⟩

end UniformPullbackAndModelAccuracy

section TrustRegionSequenceAndConvergence

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Sequence of iterates, trust-region radii, and tangent steps generated by the Riemannian
trust-region method (`alg:trust-region`) with Cauchy decrease constant `c₁ > 0` and acceptance
threshold `rTilde ∈ [0, 1/4)`. -/
def IsTrustRegionSequence (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x₀ : E) (Δ_RL Δbar Δ₀ rTilde c₁ : ℝ) (x : ℕ → E) (Δ : ℕ → ℝ)
    (p : ∀ k : ℕ, feasibleTangent M B (x k)) : Prop :=
  x₀ ∈ feasibleSet M B ∧ 0 < Δ_RL ∧ Δbar ∈ Set.Ioc 0 Δ_RL ∧ Δ₀ ∈ Set.Ioc 0 Δbar ∧
    rTilde ∈ Set.Ico 0 (1 / 4 : ℝ) ∧ 0 < c₁ ∧ x 0 = x₀ ∧ Δ 0 = Δ₀ ∧
    ∀ k : ℕ,
      IsCauchyDecrease J R P B (x k) (Δ k) c₁ (p k) ∧
      x (k + 1) = trNextPoint (x k)
        (uniformRetract R P B (feasibleSublevel J M B x₀) (x k) (p k : E))
        (uniformTrStepRatio J R P B (feasibleSublevel J M B x₀) (x k) (p k)) rTilde ∧
      Δ (k + 1) = trNextRadius (Δ k) Δbar
        (uniformTrStepRatio J R P B (feasibleSublevel J M B x₀) (x k) (p k)) ‖p k‖

/-- Defining formula for `IsTrustRegionSequence`. -/
theorem isTrustRegionSequence_def (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x₀ : E) (Δ_RL Δbar Δ₀ rTilde c₁ : ℝ) (x : ℕ → E) (Δ : ℕ → ℝ)
    (p : ∀ k : ℕ, feasibleTangent M B (x k)) :
    IsTrustRegionSequence J R P B x₀ Δ_RL Δbar Δ₀ rTilde c₁ x Δ p ↔
      x₀ ∈ feasibleSet M B ∧ 0 < Δ_RL ∧ Δbar ∈ Set.Ioc 0 Δ_RL ∧ Δ₀ ∈ Set.Ioc 0 Δbar ∧
        rTilde ∈ Set.Ico 0 (1 / 4 : ℝ) ∧ 0 < c₁ ∧ x 0 = x₀ ∧ Δ 0 = Δ₀ ∧
        ∀ k : ℕ,
          IsCauchyDecrease J R P B (x k) (Δ k) c₁ (p k) ∧
          x (k + 1) = trNextPoint (x k)
            (uniformRetract R P B (feasibleSublevel J M B x₀) (x k) (p k : E))
            (uniformTrStepRatio J R P B (feasibleSublevel J M B x₀) (x k) (p k)) rTilde ∧
          Δ (k + 1) = trNextRadius (Δ k) Δbar
            (uniformTrStepRatio J R P B (feasibleSublevel J M B x₀) (x k) (p k)) ‖p k‖ :=
  Iff.rfl

private theorem trNextRadius_quarter_le {Δ Δbar ρ pNorm : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ Δbar) :
    (1 / 4 : ℝ) * Δ ≤ trNextRadius Δ Δbar ρ pNorm := by
  rw [trNextRadius_def]
  split_ifs
  · exact le_rfl
  · exact le_min (by linarith) (by linarith)
  · linarith

private theorem le_trNextRadius_of_quarter_le {Δ Δbar ρ pNorm : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ Δbar) (hρ : 1 / 4 ≤ ρ) :
    Δ ≤ trNextRadius Δ Δbar ρ pNorm := by
  rw [trNextRadius_def]
  split_ifs with hlt
  · exact absurd hρ (not_le.mpr hlt)
  · exact le_min (by linarith) hΔ
  · exact le_rfl

private theorem trModel_sub_nonneg_of_isCauchyDecrease {J : CoerciveObjective E}
    {M : EmbeddedHilbertSubmanifold E} {R : GlobalRetraction M} {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} {x : E} {Δ c₁ : ℝ} {p : feasibleTangent M B x}
    (hCD : IsCauchyDecrease J R P B x Δ c₁ p) (hΔ : 0 ≤ Δ) (hc₁ : 0 ≤ c₁) :
    0 ≤ trModel J R P B x 0 - trModel J R P B x p := by
  have hcb : 0 ≤ cauchyRadiusBound Δ ‖riemannianGrad J M B x‖ ‖pullbackHessOp J R P B x‖ :=
    cauchyRadiusBound_nonneg hΔ (norm_nonneg _) (norm_nonneg _)
  exact (mul_nonneg (mul_nonneg hc₁ (norm_nonneg _)) hcb).trans
    ((isCauchyDecrease_iff J R P B x Δ c₁ p).mp hCD).2

private theorem trStep_accept_decrease {J : CoerciveObjective E}
    {M : EmbeddedHilbertSubmanifold E} {R : GlobalRetraction M} {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} {S : Set E} {x : E} {Δ rTilde c₁ : ℝ}
    {p : feasibleTangent M B x} (hCD : IsCauchyDecrease J R P B x Δ c₁ p)
    (hΔ : 0 ≤ Δ) (hc₁ : 0 ≤ c₁) (hr : 0 ≤ rTilde) :
    let xPlus := uniformRetract R P B S x (p : E)
    let ρ := uniformTrStepRatio J R P B S x p
    (rTilde < ρ → J.val xPlus < J.val x) ∧ J.val (trNextPoint x xPlus ρ rTilde) ≤ J.val x := by
  intro xPlus ρ
  have hm_nn := trModel_sub_nonneg_of_isCauchyDecrease hCD hΔ hc₁
  have hdec : rTilde < ρ → J.val xPlus < J.val x := fun hacc ↦ by
    have hρ_pos : 0 < ρ := hr.trans_lt hacc
    have hm_ne : trModel J R P B x 0 - trModel J R P B x p ≠ 0 := fun hm0 ↦ by
      have h0 : ρ = 0 := by rw [show ρ = uniformTrStepRatio J R P B S x p from rfl,
        uniformTrStepRatio_def, hm0, div_zero]
      linarith
    have hm_pos : 0 < trModel J R P B x 0 - trModel J R P B x p :=
      lt_of_le_of_ne hm_nn (Ne.symm hm_ne)
    rw [show ρ = (J.val x - J.val xPlus) / (trModel J R P B x 0 - trModel J R P B x p) from
      uniformTrStepRatio_def J R P B S x p] at hρ_pos
    have hnum_pos : 0 < J.val x - J.val xPlus := (div_pos_iff_of_pos_right hm_pos).mp hρ_pos
    linarith
  refine ⟨hdec, ?_⟩
  rw [trNextPoint_def]
  split_ifs with hacc
  · exact (hdec hacc).le
  · exact le_rfl

/-- All iterates of a trust-region sequence remain in `feasibleSublevel J M B x₀`, with radii
in `(0, Δbar]` and nonincreasing objective values. -/
theorem iterate_mem_feasibleSublevel_tr {J : CoerciveObjective E}
    {M : EmbeddedHilbertSubmanifold E} {R : GlobalRetraction M} {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} {x₀ : E} {Δ_RL Δbar Δ₀ rTilde c₁ β_RL : ℝ} {x : ℕ → E}
    {Δ : ℕ → ℝ} {p : ∀ k : ℕ, feasibleTangent M B (x k)} (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL)
    (hTR : IsTrustRegionSequence J R P B x₀ Δ_RL Δbar Δ₀ rTilde c₁ x Δ p) (k : ℕ) :
    0 < Δ k ∧ Δ k ≤ Δbar ∧ x k ∈ feasibleSublevel J M B x₀ ∧ J.val (x (k + 1)) ≤ J.val (x k) := by
  let S := feasibleSublevel J M B x₀
  obtain ⟨_, _, _, _, hspec⟩ := uniformRetract_spec R P B
    (feasibleSublevel_subset_feasibleSet J M B x₀) (isBounded_feasibleSublevel J M B x₀) hCoer hP hR
  obtain ⟨hx₀, _, hΔbar, hΔ₀, hrTilde, hc₁, hx0, hΔ0, hstep⟩ :=
    (isTrustRegionSequence_def J R P B x₀ Δ_RL Δbar Δ₀ rTilde c₁ x Δ p).mp hTR
  have hΔ_bd : ∀ n : ℕ, 0 < Δ n ∧ Δ n ≤ Δbar := fun n ↦ by
    induction n with
    | zero => exact ⟨hΔ0 ▸ hΔ₀.1, hΔ0 ▸ hΔ₀.2⟩
    | succ n ih =>
      rw [(hstep n).2.2]
      exact ⟨trNextRadius_pos ih.1 hΔbar.1, trNextRadius_le ih.1.le ih.2⟩
  have hnext : ∀ n : ℕ, x n ∈ S → x (n + 1) ∈ S ∧ J.val (x (n + 1)) ≤ J.val (x n) := fun n hxn ↦ by
    obtain ⟨hCD, hx_eq, _⟩ := hstep n
    have hΔn := hΔ_bd n
    have hp_rad : ‖(p n : E)‖ < uniformRetractRadius R P B S :=
      ((isCauchyDecrease_iff J R P B (x n) (Δ n) c₁ (p n)).mp hCD).1.trans_lt
        ((hΔn.2.trans hΔbar.2).trans_lt hRL.2.2.1)
    have hxPlus_feas : uniformRetract R P B S (x n) (p n : E) ∈ feasibleSet M B :=
      ((hspec (x n) hxn).2.2.2.2.1 (p n : E) (p n).2 hp_rad).2.2.2.1
    have hdec := trStep_accept_decrease (S := S) hCD hΔn.1.le hc₁.le hrTilde.1
    have hJ_le : J.val (x (n + 1)) ≤ J.val (x n) := by rw [hx_eq]; exact hdec.2
    refine ⟨?_, hJ_le⟩
    rw [mem_feasibleSublevel_iff]
    refine ⟨?_, hJ_le.trans hxn.2⟩
    rw [hx_eq, trNextPoint_def]
    split_ifs
    · exact mem_feasibleSet_iff.mp hxPlus_feas
    · exact mem_feasibleSet_iff.mp (feasibleSublevel_subset_feasibleSet J M B x₀ hxn)
  have hx_mem : ∀ n : ℕ, x n ∈ S := fun n ↦ by
    induction n with
    | zero => rw [hx0]; exact self_mem_feasibleSublevel hx₀
    | succ n ih => exact (hnext n ih).1
  exact ⟨(hΔ_bd k).1, (hΔ_bd k).2, hx_mem k, (hnext k (hx_mem k)).2⟩

private theorem tr_step_accurate_of_le_thresh {J : CoerciveObjective E}
    {M : EmbeddedHilbertSubmanifold E} {R : GlobalRetraction M} {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} {S : Set E} {x : E} {Δ Δbar c₁ β_H β_RL Δ_RL ε : ℝ}
    {p : feasibleTangent M B x} (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S)
    (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    (hR : IsRetractionUniformlyBounded R) (hRL : IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL)
    (hx : x ∈ S) (hH : ‖pullbackHessOp J R P B x‖ ≤ β_H) (hβH : 0 < β_H) (hε : 0 < ε)
    (hg : ε ≤ ‖riemannianGrad J M B x‖) (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ Δbar) (hΔbar : Δbar ≤ Δ_RL)
    (hc₁ : 0 < c₁) (hCD : IsCauchyDecrease J R P B x Δ c₁ p)
    (hle : Δ ≤ min (ε / β_H) ((c₁ * ε) / (8 * max β_H β_RL))) :
    let ρ := uniformTrStepRatio J R P B S x p
    3 / 4 < ρ ∧ 1 / 4 ≤ ρ ∧ Δ ≤ trNextRadius Δ Δbar ρ ‖p‖ := by
  set ϱ := max β_H β_RL
  have hϱ_pos : 0 < ϱ := lt_of_lt_of_le hβH (le_max_left _ _)
  have hΔ_eps : Δ ≤ ‖riemannianGrad J M B x‖ / β_H :=
    (hle.trans (min_le_left _ _)).trans (div_le_div_of_nonneg_right hg hβH.le)
  have hmin : min Δ (‖riemannianGrad J M B x‖ / β_H) = Δ := min_eq_left hΔ_eps
  have hm_lb : c₁ * ε * Δ ≤ trModel J R P B x 0 - trModel J R P B x p := by
    have h1 := cauchy_decrease_min_of_bound hCD hc₁.le hH
    rw [hmin] at h1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hc₁.le) hΔ_pos.le).trans h1
  set D := trModel J R P B x 0 - trModel J R P B x p
  have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos (mul_pos hc₁ hε) hΔ_pos) hm_lb
  have hp_le : ‖p‖ ≤ Δ := ((isCauchyDecrease_iff J R P B x Δ c₁ p).mp hCD).1
  have hacc := (uniformTrModel_sub_pullback_le hSf hSb hCoer hP hR hRL hx hH p
    (hp_le.trans (hΔ_le.trans hΔbar))).2
  have hacc_Δ : |trModel J R P B x p - uniformPullbackObj J R P B S x (p : E)| ≤ ϱ * Δ ^ 2 :=
    hacc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg p) hp_le 2) hϱ_pos.le)
  have hρ_sub : uniformTrStepRatio J R P B S x p - 1 =
      (trModel J R P B x p - uniformPullbackObj J R P B S x (p : E)) / D := by
    rw [uniformTrStepRatio_def]
    have hD_eq : D = J.val x - trModel J R P B x p := by rw [← trModel_zero J R P B x]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    change (J.val x - uniformPullbackObj J R P B S x (p : E)) / D - 1 = _
    rw [div_sub_one hD_ne, hD_eq]; ring
  have h_abs : |uniformTrStepRatio J R P B S x p - 1| ≤ 1 / 8 := by
    rw [hρ_sub, abs_div, abs_of_pos hD_pos]
    calc |trModel J R P B x p - uniformPullbackObj J R P B S x (p : E)| / D
      _ ≤ (ϱ * Δ ^ 2) / (c₁ * ε * Δ) :=
          div_le_div₀ (by positivity) hacc_Δ (mul_pos (mul_pos hc₁ hε) hΔ_pos) hm_lb
      _ = (ϱ * Δ) / (c₁ * ε) := by
          have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'; field_simp
      _ ≤ (ϱ * ((c₁ * ε) / (8 * ϱ))) / (c₁ * ε) := by
          gcongr; exact hle.trans (min_le_right _ _)
      _ = 1 / 8 := by
          have hϱ_ne : ϱ ≠ 0 := hϱ_pos.ne'
          have hcε_ne : c₁ * ε ≠ 0 := (mul_pos hc₁ hε).ne'
          field_simp
  have h34 : 3 / 4 < uniformTrStepRatio J R P B S x p := by linarith [(abs_le.mp h_abs).1]
  have h14 : 1 / 4 ≤ uniformTrStepRatio J R P B S x p := by linarith
  exact ⟨h34, h14, le_trNextRadius_of_quarter_le hΔ_pos.le hΔ_le h14⟩

/-- Theorem 8.1 (frequent-small-gradient form): along any trust-region sequence generated by
Algorithm 3 (`alg:trust-region`), for every `ε > 0` and `N : ℕ`, there exists `k ≥ N` with
`‖riemannianGrad J M B (x k)‖ < ε`. -/
theorem frequently_riemannianGrad_norm_lt {J : CoerciveObjective E}
    {M : EmbeddedHilbertSubmanifold E} {R : GlobalRetraction M} {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} {x₀ : E} {Δ_RL Δbar Δ₀ rTilde c₁ β_RL : ℝ} {x : ℕ → E}
    {Δ : ℕ → ℝ} {p : ∀ k : ℕ, feasibleTangent M B (x k)} (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL)
    (hTR : IsTrustRegionSequence J R P B x₀ Δ_RL Δbar Δ₀ rTilde c₁ x Δ p) :
    ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, ‖riemannianGrad J M B (x k)‖ < ε := by
  by_contra! hnot
  rcases hnot with ⟨ε, hε, K, hK⟩
  let S := feasibleSublevel J M B x₀
  have hSf := feasibleSublevel_subset_feasibleSet J M B x₀
  have hSb := isBounded_feasibleSublevel J M B x₀
  obtain ⟨_, _, β_H, hβH, hbd⟩ := exists_uniform_grad_hess_opNorm_bounds J R P B hSf hSb hCoer hP
    (isRetractionSecondOrderBounded_of hR)
  obtain ⟨_, _, hΔbar, _, hrTilde, hc₁, _, _, hstep⟩ :=
    (isTrustRegionSequence_def J R P B x₀ Δ_RL Δbar Δ₀ rTilde c₁ x Δ p).mp hTR
  have hiter : ∀ k : ℕ, 0 < Δ k ∧ Δ k ≤ Δbar ∧ x k ∈ S ∧ J.val (x (k + 1)) ≤ J.val (x k) :=
    iterate_mem_feasibleSublevel_tr hCoer hP hR hRL hTR
  set ϱ := max β_H β_RL
  have hϱ_pos : 0 < ϱ := lt_of_lt_of_le hβH (le_max_left _ _)
  let Δ_thresh := min (ε / β_H) ((c₁ * ε) / (8 * ϱ))
  have hthresh_pos : 0 < Δ_thresh := lt_min (div_pos hε hβH) (by positivity)
  let Δ_min := min (Δ K) (Δ_thresh / 4)
  have hΔ_min_pos : 0 < Δ_min := lt_min (hiter K).1 (by positivity)
  have hΔ_min_le : ∀ m : ℕ, Δ_min ≤ Δ (K + m) := fun m ↦ by
    induction m with
    | zero => exact min_le_left _ _
    | succ m ih =>
      rw [show K + (m + 1) = (K + m) + 1 by omega]
      have hkm := hiter (K + m)
      by_cases hle : Δ (K + m) ≤ Δ_thresh
      · have hacc := tr_step_accurate_of_le_thresh hSf hSb hCoer hP hR hRL hkm.2.2.1
          (hbd (x (K + m)) hkm.2.2.1).2 hβH hε (hK (K + m) (by omega)) hkm.1 hkm.2.1 hΔbar.2
          hc₁ (hstep (K + m)).1 hle
        rw [(hstep (K + m)).2.2]
        exact ih.trans hacc.2.2
      · have hgt : Δ_thresh < Δ (K + m) := lt_of_not_ge hle
        rw [(hstep (K + m)).2.2]
        exact (min_le_right _ _).trans
          ((by linarith : Δ_thresh / 4 ≤ (1 / 4 : ℝ) * Δ (K + m)).trans
            (trNextRadius_quarter_le hkm.1.le hkm.2.1))
  have hΔ_ge : ∀ k ≥ K, Δ_min ≤ Δ k := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hΔ_min_le m
  obtain ⟨J_low, hJ_low⟩ := J.bddBelow
  have hsum : Summable (fun k : ℕ ↦ J.val (x k) - J.val (x (k + 1))) := by
    refine summable_of_sum_range_le (c := J.val (x 0) - J_low)
      (fun k ↦ sub_nonneg.mpr (hiter k).2.2.2) fun N ↦ ?_
    calc ∑ k ∈ Finset.range N, (J.val (x k) - J.val (x (k + 1)))
      _ = J.val (x 0) - J.val (x N) := Finset.sum_range_sub' (fun k ↦ J.val (x k)) N
      _ ≤ J.val (x 0) - J_low := sub_le_sub_left (hJ_low (Set.mem_range_self (x N))) _
  let η₀ := c₁ * ε * min Δ_min (ε / β_H)
  have hη₀_pos : 0 < η₀ := mul_pos (mul_pos hc₁ hε) (lt_min hΔ_min_pos (div_pos hε hβH))
  have hdec_of_rho : ∀ k ≥ K, 1 / 4 ≤ uniformTrStepRatio J R P B S (x k) (p k) →
      (1 / 4 : ℝ) * η₀ ≤ J.val (x k) - J.val (x (k + 1)) := fun k hk hρ ↦ by
    have hk_it := hiter k
    have hx_next : x (k + 1) = uniformRetract R P B S (x k) (p k : E) := by
      rw [(hstep k).2.1, trNextPoint_def]
      split_ifs with hlt
      · rfl
      · exact absurd (hrTilde.2.trans_le hρ) hlt
    have hD_lb : η₀ ≤ trModel J R P B (x k) 0 - trModel J R P B (x k) (p k) := by
      have h1 := cauchy_decrease_min_of_bound (hstep k).1 hc₁.le (hbd (x k) hk_it.2.2.1).2
      have hmin : min Δ_min (ε / β_H) ≤ min (Δ k) (‖riemannianGrad J M B (x k)‖ / β_H) :=
        min_le_min (hΔ_ge k hk) (div_le_div_of_nonneg_right (hK k hk) hβH.le)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hK k hk) hc₁.le) hmin (by positivity)
        (by positivity)).trans h1
    have hD_pos : 0 < trModel J R P B (x k) 0 - trModel J R P B (x k) (p k) :=
      hη₀_pos.trans_le hD_lb
    have hρ' := hρ
    rw [uniformTrStepRatio_def, uniformPullbackObj_def, ← hx_next] at hρ'
    have hnum := (le_div_iff₀ hD_pos).mp hρ'
    linarith [mul_le_mul_of_nonneg_left hD_lb (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero ((1 / 4 : ℝ) * η₀)
    (by positivity)
  let K₁ := max K N₁
  have hρ_lt : ∀ k ≥ K₁, uniformTrStepRatio J R P B S (x k) (p k) < 1 / 4 := fun k hk ↦ by
    by_contra! hge
    have h1 := hdec_of_rho k ((le_max_left K N₁).trans hk) hge
    have h2 := hN₁ k ((le_max_right K N₁).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hiter k).2.2.2)] at h2
    linarith
  have hΔ_shrink : ∀ m : ℕ, Δ (K₁ + m) = (1 / 4 : ℝ) ^ m * Δ K₁ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show K₁ + (m + 1) = (K₁ + m) + 1 by omega, (hstep (K₁ + m)).2.2, trNextRadius_def]
      split_ifs with hlt <;> first
        | (rw [ih, pow_succ']; ring1)
        | exact absurd (hρ_lt (K₁ + m) (by omega)) hlt
  have htend0 : Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m * Δ K₁) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul tendsto_const_nhds
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htend0 Δ_min hΔ_min_pos)
  specialize hm m le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) m)
    (hiter K₁).1.le), ← hΔ_shrink m] at hm
  linarith [hΔ_ge (K₁ + m) ((le_max_left K N₁).trans (by omega))]

/-- Theorem 8.1 (`subsec:tr-convergence`): along any trust-region sequence generated by
Algorithm 3 (`alg:trust-region`), `Filter.liminf (fun k ↦ ‖grad J^B(x^k)‖) atTop = 0`. -/
theorem liminf_riemannianGrad_norm_eq_zero {J : CoerciveObjective E}
    {M : EmbeddedHilbertSubmanifold E} {R : GlobalRetraction M} {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} {x₀ : E} {Δ_RL Δbar Δ₀ rTilde c₁ β_RL : ℝ} {x : ℕ → E}
    {Δ : ℕ → ℝ} {p : ∀ k : ℕ, feasibleTangent M B (x k)} (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL)
    (hTR : IsTrustRegionSequence J R P B x₀ Δ_RL Δbar Δ₀ rTilde c₁ x Δ p) :
    Filter.liminf (fun k : ℕ ↦ ‖riemannianGrad J M B (x k)‖) Filter.atTop = 0 := by
  have hfreq := frequently_riemannianGrad_norm_lt hCoer hP hR hRL hTR
  let u : ℕ → ℝ := fun k ↦ ‖riemannianGrad J M B (x k)‖
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.isBoundedUnder_of ⟨0, fun k ↦ norm_nonneg _⟩
  have hfreq_le : ∀ ε > 0, ∃ᶠ k in Filter.atTop, u k ≤ ε := fun ε hε ↦
    Filter.frequently_atTop.mpr fun N ↦ let ⟨k, hk, hlt⟩ := hfreq ε hε N; ⟨k, hk, hlt.le⟩
  have hcobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.IsCoboundedUnder.of_frequently_le (hfreq_le 1 one_pos)
  refine le_antisymm ?_
    (Filter.le_liminf_of_le hcobdd_ge (Eventually.of_forall fun k ↦ norm_nonneg _))
  by_contra! hpos
  have hle := Filter.liminf_le_of_frequently_le (hfreq_le (Filter.liminf u Filter.atTop / 2)
    (half_pos hpos)) hbdd_ge
  linarith

/-- Constructive existence and global first-order convergence of a Riemannian trust-region sequence
using `projCGSteihaug` (Algorithm 5) at every outer iteration (`c₁ = 1 / (2 * K_B^2)`). -/
theorem exists_projCG_trustRegion_sequence {J : CoerciveObjective E}
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    (hR : IsRetractionUniformlyBounded R) {x₀ : E} (hx₀ : x₀ ∈ feasibleSet M B)
    {β_RL Δ_RL Δbar Δ₀ rTilde : ℝ}
    (hRL : IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL)
    (hΔbar : Δbar ∈ Set.Ioc 0 Δ_RL) (hΔ₀ : Δ₀ ∈ Set.Ioc 0 Δbar)
    (hrTilde : rTilde ∈ Set.Ico 0 (1 / 4 : ℝ)) (tol₂ : ℝ) {N_max : ℕ} (hN : 1 ≤ N_max) :
    ∃ K_B ≥ 1, ∃ x : ℕ → E, ∃ Δ : ℕ → ℝ, ∃ p : ∀ k : ℕ, feasibleTangent M B (x k),
      IsTrustRegionSequence J R P B x₀ Δ_RL Δbar Δ₀ rTilde (1 / (2 * K_B ^ 2)) x Δ p ∧
      (∀ k : ℕ, 0 < Δ k ∧ Δ k ≤ Δbar ∧ x k ∈ feasibleSublevel J M B x₀) ∧
      (∀ k : ℕ, ∀ (hxM : x k ∈ M.carrier) (hL : (couplingOp P B (x k)).IsInvertible),
        p k = projCGSteihaug J R P B hxM hL (Δ k) tol₂ N_max) ∧
      Filter.liminf (fun k : ℕ ↦ ‖riemannianGrad J M B (x k)‖) Filter.atTop = 0 := by
  let S := feasibleSublevel J M B x₀
  have hSf := feasibleSublevel_subset_feasibleSet J M B x₀
  have hSb := isBounded_feasibleSublevel J M B x₀
  obtain ⟨_, _, _, _, hspec⟩ := uniformRetract_spec R P B hSf hSb hCoer hP hR
  obtain ⟨K_B, hKB_pos, hKB_one, hKB_bd⟩ := exists_opNorm_feasibleProj_le hCoer hP hSf hSb
  have hc₁_pos : 0 < (1 : ℝ) / (2 * K_B ^ 2) := by positivity
  let State := { q : E × ℝ // q.1 ∈ S ∧ 0 < q.2 ∧ q.2 ≤ Δbar }
  let stepP : ∀ q : State, feasibleTangent M B q.1.1 := fun q ↦
    let hqF := hSf q.2.1
    projCGSteihaug J R P B (mem_feasibleSet_iff.mp hqF).1 (hCoer.isCouplingInvertible _ hqF)
      q.1.2 tol₂ N_max
  have hCD_state : ∀ q : State,
      IsCauchyDecrease J R P B q.1.1 q.1.2 (1 / (2 * K_B ^ 2)) (stepP q) := fun q ↦ by
    have hqF := hSf q.2.1
    exact projCGSteihaug_isCauchyDecrease J R P B hqF (hCoer.isCouplingInvertible _ hqF) hKB_one
      (hKB_bd q.1.1 q.2.1) q.2.2.1 tol₂ hN
  let stepState : State → State := fun q ↦
    let xPlus := uniformRetract R P B S q.1.1 (stepP q : E)
    let ρ := uniformTrStepRatio J R P B S q.1.1 (stepP q)
    let hCD := hCD_state q
    have hp_rad : ‖(stepP q : E)‖ < uniformRetractRadius R P B S :=
      ((isCauchyDecrease_iff J R P B q.1.1 q.1.2 (1 / (2 * K_B ^ 2)) (stepP q)).mp hCD).1.trans_lt
        ((q.2.2.2.trans hΔbar.2).trans_lt hRL.2.2.1)
    have hxPlus_feas : xPlus ∈ feasibleSet M B :=
      ((hspec q.1.1 q.2.1).2.2.2.2.1 (stepP q : E) (stepP q).2 hp_rad).2.2.2.1
    have hdec := trStep_accept_decrease (S := S) hCD q.2.2.1.le hc₁_pos.le hrTilde.1
    have hxNext_mem : trNextPoint q.1.1 xPlus ρ rTilde ∈ S := by
      rw [mem_feasibleSublevel_iff]
      refine ⟨?_, hdec.2.trans q.2.1.2⟩
      rw [trNextPoint_def]
      split_ifs
      · exact mem_feasibleSet_iff.mp hxPlus_feas
      · exact mem_feasibleSet_iff.mp (hSf q.2.1)
    ⟨(trNextPoint q.1.1 xPlus ρ rTilde, trNextRadius q.1.2 Δbar ρ ‖stepP q‖),
      hxNext_mem, trNextRadius_pos q.2.2.1 hΔbar.1, trNextRadius_le q.2.2.1.le q.2.2.2⟩
  let s₀ : State := ⟨(x₀, Δ₀), self_mem_feasibleSublevel hx₀, hΔ₀.1, hΔ₀.2⟩
  let seq : ℕ → State := Nat.rec s₀ fun _ s ↦ stepState s
  let x : ℕ → E := fun k ↦ (seq k).1.1
  let Δ : ℕ → ℝ := fun k ↦ (seq k).1.2
  let p : ∀ k : ℕ, feasibleTangent M B (x k) := fun k ↦ stepP (seq k)
  have hTR : IsTrustRegionSequence J R P B x₀ Δ_RL Δbar Δ₀ rTilde (1 / (2 * K_B ^ 2)) x Δ p :=
    ⟨hx₀, hRL.2.1, hΔbar, hΔ₀, hrTilde, hc₁_pos, rfl, rfl,
      fun k ↦ ⟨hCD_state (seq k), rfl, rfl⟩⟩
  refine ⟨K_B, hKB_one, x, Δ, p, hTR, fun k ↦ ⟨(seq k).2.2.1, (seq k).2.2.2, (seq k).2.1⟩,
    fun k _ _ ↦ rfl, liminf_riemannianGrad_norm_eq_zero hCoer hP hR hRL hTR⟩

end TrustRegionSequenceAndConvergence

end Papers.arxiv_2607_10861
