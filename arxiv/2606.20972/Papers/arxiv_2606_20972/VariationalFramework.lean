module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanakorn Udomworarat, Ignacio Brevis,
   Kristoffer G. van der Zee, Sergio Rojas, "Neural network approximation in discrete dual norms
   with adaptive test spaces", arXiv:2606.20972, https://arxiv.org/abs/2606.20972. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Abstract Variational Framework and Continuous Riesz Representative

This module formalizes the abstract Hilbert-space variational setting for robust variational
physics-informed neural networks (RVPINNs):

1. Boundedness, inf-sup stability, and adjoint injectivity of a continuous bilinear form
   `b : U →L[ℝ] V →L[ℝ] ℝ` on real Hilbert spaces `U` and `V`, together with the nonzero-supremum
   characterization of dual norms and the inf-sup condition.
2. Well-posedness of the continuous variational problem `∀ v : V, b u v = l v` via the
   Banach-Necas-Babuska isomorphism `ContinuousLinearMap.necasBabuskaEquiv`, and proof of the
   adjoint inf-sup condition with the same stability constant `α > 0`.
3. Definition and properties of the variational residual `r(w, ·) = l - b(w, ·)` and its
   continuous Riesz representative `ϕ(w) ∈ V`, culminating in the two-sided robust error
   estimation inequality `μ⁻¹ ‖ϕ(w)‖ ≤ ‖u - w‖ ≤ α⁻¹ ‖ϕ(w)‖`.
4. A concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` verifying joint
   satisfiability of all abstract hypotheses.

## Main declarations

* `Papers.arxiv_2606_20972.IsBoundedBilinWith`: upper bound `b w v ≤ μ * ‖w‖ * ‖v‖` with `0 < μ`.
* `Papers.arxiv_2606_20972.dualNorm_eq_sSup_ne_zero`,
  `Papers.arxiv_2606_20972.satisfiesInfSupWith_iff_sSup_ne_zero`: supremum formulations of dual
  norms and the trial inf-sup condition.
* `Papers.arxiv_2606_20972.exactSolution`: unique variational solution via `necasBabuskaEquiv`.
* `Papers.arxiv_2606_20972.adjoint_satisfiesInfSupWith`: adjoint inf-sup condition with
  constant `α`.
* `Papers.arxiv_2606_20972.residual`, `Papers.arxiv_2606_20972.rieszRep`: variational residual
  and its continuous Riesz representative in `V`.
* `Papers.arxiv_2606_20972.robust_error_bounds`: two-sided robust error estimate
  `(1 / μ) * ‖rieszRep b l w‖ ≤ ‖exactSolution b hα hnd l - w‖` and
  `‖exactSolution b hα hnd l - w‖ ≤ (1 / α) * ‖rieszRep b l w‖`.

## Source correspondence

Corresponds to `ex_article.tex`, Section 3.1:
* `\eqref{eq:weakPDE}`: `exactSolution`, `apply_exactSolution`, `eq_exactSolution`.
* `\eqref{eq:bound_cont}`: `IsBoundedBilinWith`.
* `\eqref{eq:inf_sup_cont}`: `ContinuousLinearMap.SatisfiesInfSupWith`,
  `satisfiesInfSupWith_iff_sSup_ne_zero`.
* `\eqref{eq:A_prime_kernel}`: `ContinuousLinearMap.IsAdjointNondegenerate`.
* `\eqref{eq:inf_sup_cont_dual}`: `adjoint_satisfiesInfSupWith`.
* `\eqref{eq:dual_norm_continuous}`, `\eqref{eq:Riesz}`: `dualNorm_eq_sSup_ne_zero`,
  `residual`, `rieszRep`, `inner_rieszRep_eq_residual`, `norm_rieszRep_eq_norm_residual`.
* `\eqref{eq:robust estimation}`: `robust_error_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2606_20972

section Seminormed

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Boundedness of a continuous bilinear form `b : U →L[ℝ] V →L[ℝ] ℝ` with explicit positive
constant `μ > 0`: `b w v ≤ μ * ‖w‖ * ‖v‖` for all `w : U` and `v : V`. -/
def IsBoundedBilinWith (b : U →L[ℝ] V →L[ℝ] ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ (w : U) (v : V), b w v ≤ μ * ‖w‖ * ‖v‖

/-- Definitional unfolding of `IsBoundedBilinWith`. -/
lemma isBoundedBilinWith_def (b : U →L[ℝ] V →L[ℝ] ℝ) (μ : ℝ) :
    IsBoundedBilinWith b μ = (0 < μ ∧ ∀ (w : U) (v : V), b w v ≤ μ * ‖w‖ * ‖v‖) := by rfl

/-- Equivalence characterization of `IsBoundedBilinWith`. -/
@[simp, grind =]
lemma isBoundedBilinWith_iff {b : U →L[ℝ] V →L[ℝ] ℝ} {μ : ℝ} :
    IsBoundedBilinWith b μ ↔ 0 < μ ∧ ∀ (w : U) (v : V), b w v ≤ μ * ‖w‖ * ‖v‖ := by rfl

/-- Positivity of the boundedness constant in `IsBoundedBilinWith`. -/
lemma IsBoundedBilinWith.pos {b : U →L[ℝ] V →L[ℝ] ℝ} {μ : ℝ}
    (hb : IsBoundedBilinWith b μ) : 0 < μ := hb.1

/-- Pointwise upper bound from `IsBoundedBilinWith`. -/
lemma IsBoundedBilinWith.le {b : U →L[ℝ] V →L[ℝ] ℝ} {μ : ℝ}
    (hb : IsBoundedBilinWith b μ) (w : U) (v : V) : b w v ≤ μ * ‖w‖ * ‖v‖ := hb.2 w v

/-- Symmetric absolute-value bound `|b w v| ≤ μ * ‖w‖ * ‖v‖` deduced by bilinearity. -/
theorem IsBoundedBilinWith.abs_le {b : U →L[ℝ] V →L[ℝ] ℝ} {μ : ℝ}
    (hb : IsBoundedBilinWith b μ) (w : U) (v : V) : |b w v| ≤ μ * ‖w‖ * ‖v‖ := by
  rw [_root_.abs_le]
  refine ⟨?_, hb.2 w v⟩
  have hneg := hb.2 w (-v)
  rw [map_neg, norm_neg] at hneg
  linarith

/-- Operator-norm bound `‖b w‖ ≤ μ * ‖w‖` for every `w : U`. -/
theorem IsBoundedBilinWith.norm_apply_le {b : U →L[ℝ] V →L[ℝ] ℝ} {μ : ℝ}
    (hb : IsBoundedBilinWith b μ) (w : U) : ‖b w‖ ≤ μ * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hb.pos.le (norm_nonneg w)) fun v ↦ ?_
  rw [Real.norm_eq_abs]
  exact hb.abs_le w v

/-- Any continuous bilinear form `b` satisfies `IsBoundedBilinWith b (max ‖b‖ 1)`. -/
theorem isBoundedBilinWith_max_opNorm_one (b : U →L[ℝ] V →L[ℝ] ℝ) :
    IsBoundedBilinWith b (max ‖b‖ 1) := by
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun w v ↦ ?_⟩
  calc b w v ≤ |b w v| := le_abs_self _
    _ ≤ ‖b‖ * ‖w‖ * ‖v‖ := b.le_opNorm₂ w v
    _ ≤ max ‖b‖ 1 * ‖w‖ * ‖v‖ := by
        gcongr
        exact le_max_left _ _

/-- Variational residual `r(w, ·) = l - b(w, ·) ∈ StrongDual ℝ V` at a trial element `w : U`. -/
def residual (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (w : U) : StrongDual ℝ V :=
  l - b w

/-- Definitional unfolding of `residual`. -/
lemma residual_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (w : U) :
    residual b l w = l - b w := by rfl

/-- Pointwise evaluation of `residual b l w` at a test vector `v : V`. -/
@[simp, grind =]
lemma residual_apply (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (w : U) (v : V) :
    residual b l w v = l v - b w v := by rfl

/-- Difference of residuals at two trial states `w₁, w₂ : U`. -/
theorem residual_sub_residual (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (w₁ w₂ : U) :
    residual b l w₁ - residual b l w₂ = b (w₂ - w₁) := by
  ext v
  simp [residual_apply, map_sub]

end Seminormed

section NormedTest

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma bddAbove_quotient_ne_zero (f : StrongDual ℝ V) :
    BddAbove ((fun v : {v : V // v ≠ 0} ↦ f v.1 / ‖v.1‖) '' Set.univ) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  rw [div_le_iff₀ (norm_pos_iff.mpr v.2)]
  exact (le_abs_self _).trans (f.le_opNorm v.1)

/-- For a continuous linear functional `f : StrongDual ℝ V` on a normed space `V`, its dual norm
equals the supremum of `f v / ‖v‖` over all nonzero `v : V`. -/
theorem dualNorm_eq_sSup_ne_zero (f : StrongDual ℝ V) :
    ‖f‖ = sSup ((fun v : {v : V // v ≠ 0} ↦ f v.1 / ‖v.1‖) '' Set.univ) := by
  by_cases hV : Nontrivial V
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hne : ((fun v : {v : V // v ≠ 0} ↦ f v.1 / ‖v.1‖) '' Set.univ).Nonempty :=
      ⟨f v₀ / ‖v₀‖, ⟨v₀, hv₀⟩, Set.mem_univ _, rfl⟩
    have hbdd := bddAbove_quotient_ne_zero f
    have hsSup_nonneg : 0 ≤ sSup ((fun v : {v : V // v ≠ 0} ↦ f v.1 / ‖v.1‖) '' Set.univ) := by
      have hpos := le_csSup hbdd ⟨⟨v₀, hv₀⟩, Set.mem_univ _, rfl⟩
      have hneg := le_csSup hbdd ⟨⟨-v₀, neg_ne_zero.mpr hv₀⟩, Set.mem_univ _, rfl⟩
      simp only [map_neg, norm_neg, neg_div] at hneg
      linarith
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound f hsSup_nonneg fun v ↦ ?_
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · rw [Real.norm_eq_abs, _root_.abs_le]
        refine ⟨?_, ?_⟩
        · have hneg := le_csSup hbdd ⟨⟨-v, neg_ne_zero.mpr hv⟩, Set.mem_univ _, rfl⟩
          simp only [map_neg, norm_neg, neg_div] at hneg
          have hneg' : -f v / ‖v‖ ≤
              sSup ((fun v : {v : V // v ≠ 0} ↦ f v.1 / ‖v.1‖) '' Set.univ) := by
            linarith [neg_div ‖v‖ (f v)]
          have hmul := (div_le_iff₀ (norm_pos_iff.mpr hv)).mp hneg'
          linarith
        · have hpos := le_csSup hbdd ⟨⟨v, hv⟩, Set.mem_univ _, rfl⟩
          exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mp hpos
    · refine csSup_le hne ?_
      rintro _ ⟨v, -, rfl⟩
      rw [div_le_iff₀ (norm_pos_iff.mpr v.2)]
      exact (le_abs_self _).trans (f.le_opNorm v.1)
  · rw [not_nontrivial_iff_subsingleton] at hV
    have hf0 : f = 0 := by ext v; simp [Subsingleton.elim v 0]
    have hempty : IsEmpty {v : V // v ≠ 0} := ⟨fun v ↦ v.2 (Subsingleton.elim v.1 0)⟩
    simp [hf0, Set.image_univ, Set.range_eq_empty]

/-- Equivalence between `b.SatisfiesInfSupWith α` and the nonzero-supremum inf-sup condition
`∀ w : U, α * ‖w‖ ≤ sSup { b w v / ‖v‖ | v ≠ 0 }`. -/
theorem satisfiesInfSupWith_iff_sSup_ne_zero {b : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ} :
    b.SatisfiesInfSupWith α ↔
      0 < α ∧ ∀ w : U,
        α * ‖w‖ ≤
          sSup ((fun v : {v : V // v ≠ 0} ↦ b w v.1 / ‖v.1‖) '' Set.univ) := by
  simp_rw [ContinuousLinearMap.satisfiesInfSupWith_iff, dualNorm_eq_sSup_ne_zero]

end NormedTest

section RieszSection

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Continuous Riesz representative `ϕ(w) ∈ V` of the variational residual `residual b l w`,
defined via the Riesz-Frechet isomorphism `(InnerProductSpace.toDual ℝ V).symm`. -/
def rieszRep (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (w : U) : V :=
  (InnerProductSpace.toDual ℝ V).symm (residual b l w)

/-- Definitional unfolding of `rieszRep`. -/
lemma rieszRep_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (w : U) :
    rieszRep b l w = (InnerProductSpace.toDual ℝ V).symm (residual b l w) := by rfl

/-- Riesz representation identity `⟪rieszRep b l w, v⟫_ℝ = residual b l w v` for all `v : V`. -/
@[simp, grind =]
theorem inner_rieszRep_eq_residual (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (w : U) (v : V) :
    ⟪rieszRep b l w, v⟫_ℝ = residual b l w v :=
  InnerProductSpace.toDual_symm_apply

/-- Norm identity `‖rieszRep b l w‖ = ‖residual b l w‖`. -/
theorem norm_rieszRep_eq_norm_residual (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (w : U) :
    ‖rieszRep b l w‖ = ‖residual b l w‖ :=
  (InnerProductSpace.toDual ℝ V).symm.norm_map (residual b l w)

/-- Uniqueness of the continuous Riesz representative: any `z : V` satisfying
`∀ v : V, ⟪z, v⟫_ℝ = residual b l w v` equals `rieszRep b l w`. -/
theorem eq_rieszRep (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (w : U) {z : V}
    (hz : ∀ v : V, ⟪z, v⟫_ℝ = residual b l w v) :
    z = rieszRep b l w := by
  apply (InnerProductSpace.toDual ℝ V).injective
  ext v
  calc ((InnerProductSpace.toDual ℝ V) z) v = ⟪z, v⟫_ℝ := rfl
    _ = residual b l w v := hz v
    _ = ((InnerProductSpace.toDual ℝ V) (rieszRep b l w)) v := by
        rw [rieszRep_def, LinearIsometryEquiv.apply_symm_apply]

/-- Difference of continuous Riesz representatives satisfies
`‖rieszRep b l w₁ - rieszRep b l w₂‖ = ‖b (w₂ - w₁)‖`. -/
theorem norm_rieszRep_sub_eq (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (w₁ w₂ : U) :
    ‖rieszRep b l w₁ - rieszRep b l w₂‖ = ‖b (w₂ - w₁)‖ := by
  rw [rieszRep_def, rieszRep_def, ← map_sub, LinearIsometryEquiv.norm_map,
    residual_sub_residual]

/-- Lipschitz continuity of the continuous Riesz representative map:
`‖rieszRep b l w₁ - rieszRep b l w₂‖ ≤ μ * ‖w₁ - w₂‖`. -/
theorem norm_rieszRep_sub_le {b : U →L[ℝ] V →L[ℝ] ℝ} {μ : ℝ}
    (hb : IsBoundedBilinWith b μ) (l : StrongDual ℝ V) (w₁ w₂ : U) :
    ‖rieszRep b l w₁ - rieszRep b l w₂‖ ≤ μ * ‖w₁ - w₂‖ := by
  rw [norm_rieszRep_sub_eq, norm_sub_rev w₁ w₂]
  exact hb.norm_apply_le (w₂ - w₁)

end RieszSection

section HilbertFramework

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Unique exact solution `u ∈ U` to the variational problem `∀ v : V, b u v = l v` under trial
inf-sup stability (`b.SatisfiesInfSupWith α`) and adjoint nondegeneracy
(`b.IsAdjointNondegenerate`), obtained via `ContinuousLinearMap.necasBabuskaEquiv`. -/
def exactSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {α : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) : U :=
  (b.necasBabuskaEquiv hα hnd).symm l

/-- Definitional unfolding of `exactSolution`. -/
lemma exactSolution_def (b : U →L[ℝ] V →L[ℝ] ℝ) {α : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    exactSolution b hα hnd l = (b.necasBabuskaEquiv hα hnd).symm l := by rfl

/-- The exact solution satisfies `b (exactSolution b hα hnd l) v = l v` for every `v : V`. -/
@[simp, grind =]
theorem apply_exactSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {α : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) (v : V) :
    b (exactSolution b hα hnd l) v = l v :=
  b.apply_necasBabuskaEquiv_symm hα hnd l v

/-- Uniqueness of the exact variational solution: any `u : U` satisfying `∀ v : V, b u v = l v`
equals `exactSolution b hα hnd l`. -/
theorem eq_exactSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {α : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : ∀ v : V, b u v = l v) :
    u = exactSolution b hα hnd l :=
  b.eq_necasBabuskaEquiv_symm hα hnd hu

/-- Residual identity in terms of the exact solution `u`: `residual b l w v = b (u - w) v`. -/
theorem residual_eq_bilin_sub (b : U →L[ℝ] V →L[ℝ] ℝ) {α : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) (w : U) :
    residual b l w = b (exactSolution b hα hnd l - w) := by
  ext v
  simp [residual_apply, map_sub]

/-- Adjoint inf-sup stability: if `b` satisfies the trial inf-sup condition with constant `α > 0`
and is adjoint-nondegenerate, then the transposed form `b.flip` satisfies the inf-sup condition
with the same constant `α`. -/
theorem adjoint_satisfiesInfSupWith (b : U →L[ℝ] V →L[ℝ] ℝ) {α : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate) :
    b.flip.SatisfiesInfSupWith α := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hα.pos, fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · let y : StrongDual ℝ V := InnerProductSpace.toDual ℝ V v
    let u : U := exactSolution b hα hnd y
    have hy_norm : ‖y‖ = ‖v‖ := (InnerProductSpace.toDual ℝ V).norm_map v
    have hbuv : b u v = ‖v‖ ^ 2 := by
      calc b u v = y v := apply_exactSolution b hα hnd y v
        _ = ⟪v, v⟫_ℝ := rfl
        _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, map_zero, zero_apply] at hbuv
      have hv0 : ‖v‖ = 0 := sq_eq_zero_iff.mp hbuv.symm
      exact hv (norm_eq_zero.mp hv0)
    have hu_le : ‖u‖ ≤ ‖v‖ / α := by
      dsimp only [u]
      rw [exactSolution_def]
      simpa only [hy_norm] using b.norm_necasBabuskaEquiv_symm_apply_le hα hnd y
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hα0 : 0 ≤ α := hα.pos.le
    have h1 : α * ‖v‖ * ‖u‖ ≤ ‖v‖ ^ 2 := by
      calc α * ‖v‖ * ‖u‖ = ‖v‖ * (α * ‖u‖) := by ring
        _ ≤ ‖v‖ * (α * (‖v‖ / α)) := by gcongr
        _ = ‖v‖ ^ 2 := by field_simp [hα.pos.ne']
    have h2 : ‖v‖ ^ 2 ≤ ‖b.flip v‖ * ‖u‖ := by
      calc ‖v‖ ^ 2 = b u v := hbuv.symm
        _ = b.flip v u := rfl
        _ ≤ |b.flip v u| := le_abs_self _
        _ ≤ ‖b.flip v‖ * ‖u‖ := (b.flip v).le_opNorm u
    exact le_of_mul_le_mul_right (h1.trans h2) hu_pos

/-- Robust error estimation: under boundedness (`μ > 0`), inf-sup stability (`α > 0`), and
adjoint nondegeneracy, the continuous Riesz representative norm controls the true error from
both sides:
`(1 / μ) * ‖rieszRep b l w‖ ≤ ‖exactSolution b hα hnd l - w‖ ≤ (1 / α) * ‖rieszRep b l w‖`. -/
theorem robust_error_bounds {b : U →L[ℝ] V →L[ℝ] ℝ} {μ α : ℝ}
    (hb : IsBoundedBilinWith b μ) (hα : b.SatisfiesInfSupWith α)
    (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) (w : U) :
    (1 / μ) * ‖rieszRep b l w‖ ≤ ‖exactSolution b hα hnd l - w‖ ∧
      ‖exactSolution b hα hnd l - w‖ ≤ (1 / α) * ‖rieszRep b l w‖ := by
  have hnorm : ‖rieszRep b l w‖ = ‖b (exactSolution b hα hnd l - w)‖ := by
    rw [norm_rieszRep_eq_norm_residual, residual_eq_bilin_sub b hα hnd l w]
  refine ⟨?_, ?_⟩
  · rw [one_div, inv_mul_le_iff₀ hb.pos, hnorm]
    exact hb.norm_apply_le (exactSolution b hα hnd l - w)
  · rw [one_div, le_inv_mul_iff₀ hα.pos, hnorm]
    exact hα.mul_norm_le (exactSolution b hα hnd l - w)

end HilbertFramework

section Witness

/-- Concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` verifying joint satisfiability
of boundedness, inf-sup stability, adjoint nondegeneracy, and non-trivial exact solution for
the inner-product bilinear form `innerSL ℝ` (`μ = 1`, `α = 1`). -/
theorem exists_nondegenerate_variational_witness :
    ∃ (b : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (l : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (hα : b.SatisfiesInfSupWith 1) (hnd : b.IsAdjointNondegenerate),
      IsBoundedBilinWith b 1 ∧ exactSolution b hα hnd l ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let b : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let l : StrongDual ℝ E := InnerProductSpace.toDual ℝ E (EuclideanSpace.single 0 1)
  have hα : b.SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun u ↦ ?_⟩
    rw [one_mul]
    have hdu : b u = InnerProductSpace.toDual ℝ E u := rfl
    rw [hdu, (InnerProductSpace.toDual ℝ E).norm_map u]
  have hnd : b.IsAdjointNondegenerate := by
    rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
    intro v hv
    have hvv : ⟪v, v⟫_ℝ = 0 := hv v
    exact inner_self_eq_zero.mp hvv
  refine ⟨b, l, hα, hnd, ?_, ?_⟩
  · refine ⟨zero_lt_one, fun x y ↦ ?_⟩
    rw [one_mul]
    exact real_inner_le_norm x y
  · intro heq
    have h0 := apply_exactSolution b hα hnd l (EuclideanSpace.single 0 1)
    rw [heq, map_zero, zero_apply] at h0
    have hsingle : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := inner_self_eq_zero.mp h0.symm
    have h01 := congr_arg (fun x : E ↦ x 0) hsingle
    simp at h01

end Witness

end Papers.arxiv_2606_20972
