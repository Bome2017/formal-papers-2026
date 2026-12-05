module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, "Existence of stable
   Lur'e systems for which the O'Shea-Zames-Falb stability test fails", arXiv:2607.23599,
   https://arxiv.org/abs/2607.23599. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23599/README.md.
-/

public import Papers.arxiv_2607_23599.Signals
public import Papers.arxiv_2607_23599.FiniteHorizon

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Contracting

/-!
# O'Shea–Zames–Falb Stability Test

This module proves the infinite-horizon O'Shea–Zames–Falb (OZF) stability criterion for
discrete-time scalar Lur'e feedback interconnections with monotone and finite-slope nonlinearities
$\boldsymbol{\Delta}_1(0, \kappa)$ (`0 < \kappa \leq \infty`).

## Main declarations

* `Papers.arxiv_2607_23599.inner_truncL2_op_nonneg_of_isDoublyHyperdominantOp`,
  `Papers.arxiv_2607_23599.inner_op_nonneg_of_isDoublyHyperdominantOp`,
  `Papers.arxiv_2607_23599.inner_op_self_nonneg_of_isDoublyHyperdominantOp`,
  `Papers.arxiv_2607_23599.ozfQuadForm_nonneg_of_staticRel`: infinite-horizon positivity of
  doubly hyperdominant operators on similarly ordered unbiased $\ell^2$ pairs and graph points of
  $\boldsymbol{\Delta}_1(0, \kappa)$.
* `Papers.arxiv_2607_23599.scaleRel`, `Papers.arxiv_2607_23599.inSlopeClass_scaleRel`,
  `Papers.arxiv_2607_23599.ozfGainConst`, `Papers.arxiv_2607_23599.apriori_l2_bound_of_ozf`:
  scaled relations, a priori $\ell^2$ gain constant, and $\ell^2$ solution bounds.
* `Papers.arxiv_2607_23599.l2_solution_homotopy_of_ozf`: finite-step homotopy showing extended
  Lur'e solutions on $\ell^2$ inputs belong to $\ell^2$ when the scaled loops are well-posed.
* `Papers.arxiv_2607_23599.ozf_stability_test`,
  `Papers.arxiv_2607_23599.ozf_stability_test_of_adjoint`: sufficiency of the infinite-horizon
  OZF test for robust $\ell^2$-gain stability (both finite slope and $\kappa = \infty$).
* `Papers.arxiv_2607_23599.isRobustlyStable_halfRightShift_one`: concrete non-vacuity check on
  `(1 / 2 : ℝ) • rightShiftSystem` at $\kappa = 1$, $M = I$, and $\varepsilon = 1$.

## Source correspondence

* Section 2.2 (OZF stability test) of
  `counterexample.tex` (`arXiv:2607.23599`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Topology InnerProductSpace ENNReal Matrix

namespace Papers.arxiv_2607_23599

/-! ### Section 1: Infinite-horizon OZF positivity -/

section OZFPositivity

/-- Finite-horizon positivity of a doubly hyperdominant operator on similarly ordered and unbiased
signal pairs: `0 ≤ ⟪truncL2 T x, M (truncL2 T y)⟫_ℝ`. -/
theorem inner_truncL2_op_nonneg_of_isDoublyHyperdominantOp
    {M : L2 →L[ℝ] L2} (hM : IsDoublyHyperdominantOp M) (T : ℕ) (x y : Seq)
    (hso : ∀ i j, 0 ≤ (x i - x j) * (y i - y j)) (hunb : ∀ i, 0 ≤ x i * y i) :
    0 ≤ ⟪truncL2 T x, M (truncL2 T y)⟫_ℝ := by
  let A : Matrix (Fin T) (Fin T) ℝ := Matrix.of fun i j ↦ opEntry M i.val j.val
  have hA : IsDoublyHyperdominant A := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [A, Matrix.of_apply]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ opEntry M i.val j) T]
      exact hM.row_sum_range_nonneg i.isLt
    · simp only [A, Matrix.of_apply]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ opEntry M i j.val) T]
      exact hM.col_sum_range_nonneg j.isLt
    · exact hM.offDiag_nonpos (Fin.val_ne_of_ne hij)
  let x' : Fin T → ℝ := fun j ↦ y j.val
  let y' : Fin T → ℝ := fun i ↦ x i.val
  have hmem_cone : Sum.elim x' y' ∈ simOrderedCone T := by
    rw [sum_elim_mem_simOrderedCone_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [x', y']
      rw [mul_comm]
      exact hso i.val j.val
    · dsimp only [x', y']
      rw [mul_comm]
      exact hunb i.val
  have hmult : offDiagBlock A ∈ fullBlockMultCone T :=
    ozfMultCone_subset_fullBlockMultCone T ((offDiagBlock_mem_ozfMultCone_iff).mpr hA)
  have hquad : 0 ≤ Sum.elim x' y' ⬝ᵥ (offDiagBlock A *ᵥ Sum.elim x' y') := hmult.2 _ hmem_cone
  rw [dotProduct_offDiagBlock_mulVec] at hquad
  have hdot : y' ⬝ᵥ (A *ᵥ x') = ⟪truncL2 T x, M (truncL2 T y)⟫_ℝ := by
    rw [inner_truncL2_op_eq_sum]
    simp only [dotProduct, Matrix.mulVec, A, Matrix.of_apply, x', y']
    have hrhs : (∑ i : Fin T, x i.val * ∑ j : Fin T, opEntry M i.val j.val * y j.val) =
        ∑ i : Fin T, ∑ j : Fin T, x i.val * opEntry M i.val j.val * y j.val := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrhs]
    have houter : (∑ i : Fin T, ∑ j : Fin T, x i.val * opEntry M i.val j.val * y j.val) =
        ∑ i : Fin T, ∑ j ∈ Finset.range T, x i.val * opEntry M i.val j * y j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Fin.sum_univ_eq_sum_range (fun j ↦ x i.val * opEntry M i.val j * y j) T
    rw [houter]
    exact Fin.sum_univ_eq_sum_range
      (fun i ↦ ∑ j ∈ Finset.range T, x i * opEntry M i j * y j) T
  linarith

/-- Infinite-horizon positivity of a doubly hyperdominant operator on similarly ordered and
unbiased $\ell^2$ signals: `0 ≤ ⟪M x, y⟫_ℝ`. -/
theorem inner_op_nonneg_of_isDoublyHyperdominantOp
    {M : L2 →L[ℝ] L2} (hM : IsDoublyHyperdominantOp M) (x y : L2)
    (hso : ∀ i j, 0 ≤ (x i - x j) * (y i - y j)) (hunb : ∀ i, 0 ≤ x i * y i) :
    0 ≤ ⟪M x, y⟫_ℝ := by
  have hx : Tendsto (fun T ↦ truncL2 T ⇑x) atTop (𝓝 x) := tendsto_truncL2 x
  have hy : Tendsto (fun T ↦ ContinuousLinearMap.adjoint M (truncL2 T ⇑y)) atTop
      (𝓝 (ContinuousLinearMap.adjoint M y)) :=
    ((ContinuousLinearMap.adjoint M).continuous.tendsto y).comp (tendsto_truncL2 y)
  have hlim : Tendsto (fun T ↦ ⟪truncL2 T ⇑x, ContinuousLinearMap.adjoint M (truncL2 T ⇑y)⟫_ℝ)
      atTop (𝓝 ⟪x, ContinuousLinearMap.adjoint M y⟫_ℝ) :=
    hx.inner hy
  have hnonneg : ∀ T : ℕ, 0 ≤ ⟪truncL2 T ⇑x, ContinuousLinearMap.adjoint M (truncL2 T ⇑y)⟫_ℝ :=
    fun T ↦ inner_truncL2_op_nonneg_of_isDoublyHyperdominantOp hM.adjoint T ⇑x ⇑y hso hunb
  have hadj : 0 ≤ ⟪x, ContinuousLinearMap.adjoint M y⟫_ℝ :=
    ge_of_tendsto hlim (Eventually.of_forall hnonneg)
  rwa [← ContinuousLinearMap.adjoint_inner_right M x y]

/-- Every doubly hyperdominant operator on $\ell^2(\mathbb{N})$ is positive semidefinite in the
sense that `0 ≤ ⟪M x, x⟫_ℝ` for all `x : L2`. -/
theorem inner_op_self_nonneg_of_isDoublyHyperdominantOp
    {M : L2 →L[ℝ] L2} (hM : IsDoublyHyperdominantOp M) (x : L2) :
    0 ≤ ⟪M x, x⟫_ℝ :=
  inner_op_nonneg_of_isDoublyHyperdominantOp hM x x
    (fun i j ↦ by rw [← sq]; exact sq_nonneg _)
    (fun i ↦ by rw [← sq]; exact sq_nonneg _)

/-- Positivity of the O'Shea–Zames–Falb quadratic form on static graph pairs `(x, y)` of a
nonlinearity `φ` in `InSlopeClass κ φ` when `M` is doubly hyperdominant. -/
theorem ozfQuadForm_nonneg_of_staticRel {κ : WithTop ℝ} (hκ : 0 < κ)
    {M : L2 →L[ℝ] L2} (hM : IsDoublyHyperdominantOp M)
    {φ : ℝ → Set ℝ} (hφ : InSlopeClass κ φ) {x y : L2} (hxy : staticRel φ ⇑x ⇑y) :
    0 ≤ ozfQuadForm κ M x y := by
  cases κ with
  | top =>
    rw [ozfQuadForm_top]
    have hnonneg : 0 ≤ ⟪M x, y⟫_ℝ :=
      inner_op_nonneg_of_isDoublyHyperdominantOp hM x y
        (fun i j ↦ hφ.isMonotoneRel (x i) (x j) (y i) (y j) (hxy i) (hxy j))
        (fun i ↦ hφ.nonneg_mul (hxy i))
    linarith
  | coe k =>
    have hk : 0 < k := WithTop.coe_pos.mp hκ
    rw [ozfQuadForm_coe_eq_top hk, ozfQuadForm_top]
    have hsr : IsSlopeRestricted k φ := (inSlopeClass_coe_iff.mp hφ).2.2.2
    have hiff := (isSlopeRestricted_iff_sub_inv_mul hk).mp hsr
    let z : L2 := x - (1 / k) • y
    have hnonneg : 0 ≤ ⟪M z, y⟫_ℝ := by
      refine inner_op_nonneg_of_isDoublyHyperdominantOp hM z y ?_ ?_
      · intro i j
        have h1 := hiff (x i) (x j) (y i) (y j) (hxy i) (hxy j)
        have hcoord : (z i - z j) * (y i - y j) =
            ((x i - x j) - (1 / k) * (y i - y j)) * (y i - y j) := by
          simp only [z, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        linarith
      · intro i
        have h1 := hiff (x i) 0 (y i) 0 (hxy i) hφ.zero_mem
        have hcoord : z i * y i = ((x i - 0) - (1 / k) * (y i - 0)) * (y i - 0) := by
          simp only [z, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        linarith
    linarith

end OZFPositivity

/-! ### Section 2: Scaled relations and a priori `ℓ²` gain bound -/

section ScaledRelations

/-- Scaling the outputs of a set-valued relation `φ` by a scalar `τ`:
`scaleRel τ φ x = (τ * ·) '' φ x`. -/
def scaleRel (τ : ℝ) (φ : ℝ → Set ℝ) (x : ℝ) : Set ℝ :=
  (τ * ·) '' φ x

/-- Definitional unfolding of `scaleRel`. -/
lemma scaleRel_def (τ : ℝ) (φ : ℝ → Set ℝ) (x : ℝ) :
    scaleRel τ φ x = (τ * ·) '' φ x := rfl

/-- Membership characterization for `scaleRel`. -/
@[simp, grind =]
lemma mem_scaleRel_iff {τ : ℝ} {φ : ℝ → Set ℝ} {x y : ℝ} :
    y ∈ scaleRel τ φ x ↔ ∃ z ∈ φ x, τ * z = y := Iff.rfl

@[simp]
lemma scaleRel_one (φ : ℝ → Set ℝ) : scaleRel 1 φ = φ := by
  ext x y; simp

lemma staticRel_scaleRel_one_iff {φ : ℝ → Set ℝ} {x y : Seq} :
    staticRel (scaleRel 1 φ) x y ↔ staticRel φ x y := by
  simp

/-- Scaling a relation in `InSlopeClass κ φ` by `τ ∈ [0, 1]` remains in `InSlopeClass κ`. -/
theorem inSlopeClass_scaleRel {κ : WithTop ℝ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {φ : ℝ → Set ℝ} (hφ : InSlopeClass κ φ) : InSlopeClass κ (scaleRel τ φ) := by
  have htot : IsTotalRel (scaleRel τ φ) := fun x ↦ by
    obtain ⟨z, hz⟩ := hφ.isTotalRel x
    exact ⟨τ * z, z, hz, rfl⟩
  have hzero : (0 : ℝ) ∈ scaleRel τ φ 0 := ⟨0, hφ.zero_mem, mul_zero τ⟩
  cases κ with
  | top =>
    refine inSlopeClass_top_iff.mpr ⟨htot, hzero, ?_⟩
    rintro x₁ x₂ y₁ y₂ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    have hm := hφ.isMonotoneRel x₁ x₂ z₁ z₂ hz₁ hz₂
    have heq : (x₁ - x₂) * (τ * z₁ - τ * z₂) = τ * ((x₁ - x₂) * (z₁ - z₂)) := by ring
    rw [heq]
    exact mul_nonneg hτ0 hm
  | coe k =>
    have hφ' := inSlopeClass_coe_iff.mp hφ
    refine inSlopeClass_coe_iff.mpr ⟨htot, hzero, hφ'.2.2.1, ?_⟩
    rintro x₁ x₂ y₁ y₂ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    have hsr := hφ'.2.2.2 x₁ x₂ z₁ z₂ hz₁ hz₂
    have heq1 : (x₁ - x₂) * (τ * z₁ - τ * z₂) = τ * ((x₁ - x₂) * (z₁ - z₂)) := by ring
    have hm : 0 ≤ (x₁ - x₂) * (τ * z₁ - τ * z₂) := by
      rw [heq1]; exact mul_nonneg hτ0 hsr.1
    refine ⟨hm, ?_⟩
    have h1 : (τ * z₁ - τ * z₂) ^ 2 = τ ^ 2 * (z₁ - z₂) ^ 2 := by ring
    have h2 : τ ^ 2 * (z₁ - z₂) ^ 2 ≤ τ ^ 2 * (k * (x₁ - x₂) * (z₁ - z₂)) :=
      mul_le_mul_of_nonneg_left hsr.2 (sq_nonneg τ)
    have h3 : τ ^ 2 * (k * (x₁ - x₂) * (z₁ - z₂)) = τ * (k * (x₁ - x₂) * (τ * z₁ - τ * z₂)) := by
      ring
    have hnn : 0 ≤ k * (x₁ - x₂) * (τ * z₁ - τ * z₂) := by
      have hk_eq : k * (x₁ - x₂) * (τ * z₁ - τ * z₂) = k * ((x₁ - x₂) * (τ * z₁ - τ * z₂)) := by
        ring
      rw [hk_eq]
      exact mul_nonneg hφ'.2.2.1.le hm
    have h4 : τ * (k * (x₁ - x₂) * (τ * z₁ - τ * z₂)) ≤
        1 * (k * (x₁ - x₂) * (τ * z₁ - τ * z₂)) :=
      mul_le_mul_of_nonneg_right hτ1 hnn
    linarith

/-- A priori $\ell^2$ gain constant (always `≥ 1`) produced from an OZF multiplier certificate
`(G, M, k, ε)`. -/
noncomputable def ozfGainConst (G : CausalL2System) (M : L2 →L[ℝ] L2) (k ε : ℝ) : ℝ :=
  max 1 ((‖G.op‖ + 1) * (2 * ‖M‖ * (‖G.op‖ + 1) / ε + 1) + 1 / max k 1)

lemma one_le_ozfGainConst (G : CausalL2System) (M : L2 →L[ℝ] L2) (k ε : ℝ) :
    1 ≤ ozfGainConst G M k ε :=
  le_max_left _ _

lemma ozfGainConst_pos (G : CausalL2System) (M : L2 →L[ℝ] L2) (k ε : ℝ) :
    0 < ozfGainConst G M k ε :=
  lt_of_lt_of_le zero_lt_one (one_le_ozfGainConst G M k ε)

private lemma inner_prod_le_ozfGainConst {G : CausalL2System} {M : L2 →L[ℝ] L2} {k ε : ℝ} :
    (‖G.op‖ + 1) * (2 * ‖M‖ * (‖G.op‖ + 1) / ε + 1) ≤ ozfGainConst G M k ε := by
  have hk_nn : 0 ≤ 1 / max k 1 := by positivity
  refine le_trans ?_ (le_max_right _ _)
  linarith

/-- A priori $\ell^2$ norm bound for $\ell^2$-valued solutions of a Lur'e loop satisfying a strict
finite-slope OZF quadratic inequality. -/
theorem apriori_l2_bound_of_ozf {G : CausalL2System} {M : L2 →L[ℝ] L2} {k ε : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hM : IsDoublyHyperdominantOp M)
    (hlmi : ∀ v : L2, ozfQuadForm (k : WithTop ℝ) M (G.op v) v ≤ -ε * ‖v‖ ^ 2)
    {φ : ℝ → Set ℝ} (hφ : InSlopeClass (k : WithTop ℝ) φ)
    {u₁ u₂ e₁ e₂ : L2} (hsol : LureSolution G φ ⇑u₁ ⇑u₂ ⇑e₁ ⇑e₂) :
    ‖e₁‖ ≤ ozfGainConst G M k ε * (‖u₁‖ + ‖u₂‖) ∧
      ‖e₂‖ ≤ ozfGainConst G M k ε * (‖u₁‖ + ‖u₂‖) := by
  have he₂_eq : e₂ = G.op e₁ + u₂ := by
    ext t
    rw [lp.coeFn_add, Pi.add_apply, ← G.ext_eq_op_of_l2 e₁ t]
    exact congrFun hsol.1 t
  let v : L2 := e₁ - u₁
  let w : L2 := G.op u₁ + u₂
  have he₂_vw : e₂ = G.op v + w := by
    have hv_eq : G.op v = G.op e₁ - G.op u₁ := map_sub G.op e₁ u₁
    rw [he₂_eq, hv_eq]
    dsimp only [w]
    abel
  have hrel : staticRel φ ⇑e₂ ⇑v := by
    intro t
    have ht := hsol.2 t
    simpa [v] using ht
  have hpos := ozfQuadForm_nonneg_of_staticRel (WithTop.coe_pos.mpr hk) hM hφ hrel
  have hexpand : ozfQuadForm (k : WithTop ℝ) M e₂ v =
      ozfQuadForm (k : WithTop ℝ) M (G.op v) v + 2 * ⟪M w, v⟫_ℝ := by
    rw [he₂_vw, ozfQuadForm_coe, ozfQuadForm_coe, map_add, inner_add_left]
    ring
  rw [hexpand] at hpos
  have hlmi_v := hlmi v
  have hinner_cs : ⟪M w, v⟫_ℝ ≤ ‖M‖ * ‖w‖ * ‖v‖ := by
    calc
      ⟪M w, v⟫_ℝ ≤ |⟪M w, v⟫_ℝ| := le_abs_self _
      _ ≤ ‖M w‖ * ‖v‖ := abs_real_inner_le_norm (M w) v
      _ ≤ (‖M‖ * ‖w‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (M.le_opNorm w) (norm_nonneg v)
      _ = ‖M‖ * ‖w‖ * ‖v‖ := by ring
  have hsq_le : ε * ‖v‖ ^ 2 ≤ 2 * ‖M‖ * ‖w‖ * ‖v‖ := by linarith
  have hεv : ε * ‖v‖ ≤ 2 * ‖M‖ * ‖w‖ := by
    by_cases hv : ‖v‖ = 0
    · rw [hv, mul_zero]
      exact mul_nonneg (mul_nonneg zero_le_two (norm_nonneg M)) (norm_nonneg w)
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      have hmul : (ε * ‖v‖) * ‖v‖ ≤ (2 * ‖M‖ * ‖w‖) * ‖v‖ := by
        calc
          (ε * ‖v‖) * ‖v‖ = ε * ‖v‖ ^ 2 := by ring
          _ ≤ 2 * ‖M‖ * ‖w‖ * ‖v‖ := hsq_le
      exact le_of_mul_le_mul_right hmul hv_pos
  have hv_le_w : ‖v‖ ≤ (2 * ‖M‖ / ε) * ‖w‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith
  have hw_le : ‖w‖ ≤ (‖G.op‖ + 1) * (‖u₁‖ + ‖u₂‖) := by
    have h1 : ‖w‖ ≤ ‖G.op‖ * ‖u₁‖ + ‖u₂‖ :=
      (norm_add_le (G.op u₁) u₂).trans (add_le_add (G.op.le_opNorm u₁) le_rfl)
    have h2 : ‖G.op‖ * ‖u₁‖ + ‖u₂‖ ≤ (‖G.op‖ + 1) * (‖u₁‖ + ‖u₂‖) := by
      nlinarith [norm_nonneg G.op, norm_nonneg u₁, norm_nonneg u₂]
    exact h1.trans h2
  have hv_le_u : ‖v‖ ≤ (2 * ‖M‖ * (‖G.op‖ + 1) / ε) * (‖u₁‖ + ‖u₂‖) := by
    have hnonneg : 0 ≤ 2 * ‖M‖ / ε := by positivity
    calc
      ‖v‖ ≤ (2 * ‖M‖ / ε) * ‖w‖ := hv_le_w
      _ ≤ (2 * ‖M‖ / ε) * ((‖G.op‖ + 1) * (‖u₁‖ + ‖u₂‖)) :=
        mul_le_mul_of_nonneg_left hw_le hnonneg
      _ = (2 * ‖M‖ * (‖G.op‖ + 1) / ε) * (‖u₁‖ + ‖u₂‖) := by ring
  let A : ℝ := 2 * ‖M‖ * (‖G.op‖ + 1) / ε + 1
  have hA_ge_one : 1 ≤ A := by
    have hnonneg : 0 ≤ 2 * ‖M‖ * (‖G.op‖ + 1) / ε := by positivity
    dsimp only [A]; linarith
  have hu_nn : 0 ≤ ‖u₁‖ + ‖u₂‖ := add_nonneg (norm_nonneg u₁) (norm_nonneg u₂)
  have he₁_A : ‖e₁‖ ≤ A * (‖u₁‖ + ‖u₂‖) := by
    have he₁_tri : ‖e₁‖ ≤ ‖v‖ + ‖u₁‖ := by
      have heq : e₁ = v + u₁ := by dsimp only [v]; abel
      rw [heq]; exact norm_add_le v u₁
    calc
      ‖e₁‖ ≤ ‖v‖ + ‖u₁‖ := he₁_tri
      _ ≤ (2 * ‖M‖ * (‖G.op‖ + 1) / ε) * (‖u₁‖ + ‖u₂‖) + (‖u₁‖ + ‖u₂‖) := by
        linarith [norm_nonneg u₂]
      _ = A * (‖u₁‖ + ‖u₂‖) := by dsimp only [A]; ring
  have he₂_A : ‖e₂‖ ≤ (‖G.op‖ + 1) * A * (‖u₁‖ + ‖u₂‖) := by
    have he₂_tri : ‖e₂‖ ≤ ‖G.op‖ * ‖e₁‖ + ‖u₂‖ := by
      rw [he₂_eq]
      exact (norm_add_le (G.op e₁) u₂).trans (add_le_add (G.op.le_opNorm e₁) le_rfl)
    calc
      ‖e₂‖ ≤ ‖G.op‖ * ‖e₁‖ + ‖u₂‖ := he₂_tri
      _ ≤ ‖G.op‖ * (A * (‖u₁‖ + ‖u₂‖)) + 1 * (‖u₁‖ + ‖u₂‖) := by
        have h1 : ‖G.op‖ * ‖e₁‖ ≤ ‖G.op‖ * (A * (‖u₁‖ + ‖u₂‖)) :=
          mul_le_mul_of_nonneg_left he₁_A (norm_nonneg G.op)
        linarith [norm_nonneg u₁]
      _ ≤ ‖G.op‖ * (A * (‖u₁‖ + ‖u₂‖)) + A * (‖u₁‖ + ‖u₂‖) := by
        gcongr
      _ = (‖G.op‖ + 1) * A * (‖u₁‖ + ‖u₂‖) := by ring
  have hC : (‖G.op‖ + 1) * A ≤ ozfGainConst G M k ε := inner_prod_le_ozfGainConst
  have hA_le_C : A ≤ ozfGainConst G M k ε := by
    calc
      A = 1 * A := (one_mul A).symm
      _ ≤ (‖G.op‖ + 1) * A :=
        mul_le_mul_of_nonneg_right (by linarith [norm_nonneg G.op]) (by linarith)
      _ ≤ ozfGainConst G M k ε := hC
  exact ⟨he₁_A.trans (mul_le_mul_of_nonneg_right hA_le_C hu_nn),
    he₂_A.trans (mul_le_mul_of_nonneg_right hC hu_nn)⟩

end ScaledRelations

/-! ### Section 3: Unified finite-slope homotopy -/

section FiniteSlopeHomotopy

private lemma memℓp_of_norm_truncL2_le {x : Seq} {B : ℝ}
    (h : ∀ K : ℕ, ‖truncL2 K x‖ ≤ B) : Memℓp x 2 := by
  refine memℓp_gen ?_
  have hnn : ∀ t : ℕ, 0 ≤ ‖x t‖ ^ (2 : ℝ≥0∞).toReal := fun t ↦ by positivity
  refine summable_of_sum_range_le hnn (c := B ^ 2) fun K ↦ ?_
  have hsq : ∑ t ∈ Finset.range K, ‖x t‖ ^ (2 : ℝ≥0∞).toReal = ‖truncL2 K x‖ ^ 2 := by
    rw [norm_sq_truncL2]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq]
  exact pow_le_pow_left₀ (norm_nonneg _) (h K) 2

private lemma norm_truncL2_comp_le {K : ℕ} {c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k)
    {f : ℝ → ℝ} (hf : ∀ z, |f z| ≤ k * |z|) (x : Seq) :
    ‖truncL2 K (fun t ↦ c * f (x t))‖ ≤ c * k * ‖truncL2 K x‖ := by
  have hsq : ‖truncL2 K (fun t ↦ c * f (x t))‖ ^ 2 ≤ (c * k * ‖truncL2 K x‖) ^ 2 := by
    rw [norm_sq_truncL2, mul_pow, norm_sq_truncL2, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hft : (f (x t)) ^ 2 ≤ (k * |x t|) ^ 2 := by
      rw [← sq_abs (f (x t))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf (x t)) 2
    calc
      (c * f (x t)) ^ 2 = c ^ 2 * (f (x t)) ^ 2 := by ring
      _ ≤ c ^ 2 * (k * |x t|) ^ 2 := mul_le_mul_of_nonneg_left hft (sq_nonneg c)
      _ = (c * k) ^ 2 * (x t) ^ 2 := by rw [mul_pow, sq_abs]; ring
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (mul_nonneg hc hk) (norm_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

private lemma memℓp_add_scale_comp {u : L2} {τ k : ℝ}
    {f : ℝ → ℝ} (hf : ∀ z, |f z| ≤ k * |z|) {e₁ e₂ : Seq} (he₂ : Memℓp e₂ 2)
    (he₁ : ∀ t, e₁ t = u t + τ * f (e₂ t)) : Memℓp e₁ 2 := by
  have he₂_sum : Summable (fun t : ℕ ↦ ‖e₂ t‖ ^ (2 : ℝ≥0∞).toReal) :=
    he₂.summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hcomp : Memℓp (fun t ↦ τ * f (e₂ t)) 2 := by
    refine memℓp_gen ?_
    refine Summable.of_nonneg_of_le (fun t ↦ by positivity) (fun t ↦ ?_)
      (he₂_sum.mul_left ((τ * k) ^ 2))
    have h1 : ‖τ * f (e₂ t)‖ ^ (2 : ℝ≥0∞).toReal = (τ * f (e₂ t)) ^ 2 := by
      rw [Real.norm_eq_abs, ENNReal.toReal_ofNat]
      norm_cast
      exact sq_abs _
    have h2 : (τ * k) ^ 2 * ‖e₂ t‖ ^ (2 : ℝ≥0∞).toReal = (τ * k) ^ 2 * (e₂ t) ^ 2 := by
      simp [Real.norm_eq_abs]
    rw [h1, h2]
    have hft : (f (e₂ t)) ^ 2 ≤ (k * |e₂ t|) ^ 2 := by
      rw [← sq_abs (f (e₂ t))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf (e₂ t)) 2
    calc
      (τ * f (e₂ t)) ^ 2 = τ ^ 2 * (f (e₂ t)) ^ 2 := by ring
      _ ≤ τ ^ 2 * (k * |e₂ t|) ^ 2 := mul_le_mul_of_nonneg_left hft (sq_nonneg τ)
      _ = (τ * k) ^ 2 * (e₂ t) ^ 2 := by rw [mul_pow, sq_abs]; ring
  have heq : e₁ = ⇑u + fun t ↦ τ * f (e₂ t) := by ext t; exact he₁ t
  rw [heq]
  exact (lp.memℓp u).add hcomp

/-- Finite-step homotopy showing that if every scaled loop `(G, scaleRel τ φ)` for `0 ≤ τ < 1`
is well-posed and `G` satisfies the strict OZF inequality at slope `k`, then any extended Lur'e
solution `(e₁, e₂)` on `ℓ²` inputs `(u₁, u₂)` lies in `ℓ²` and satisfies the a priori bound
`ozfGainConst G M k ε * (‖u₁‖ + ‖u₂‖)`. -/
theorem l2_solution_homotopy_of_ozf {G : CausalL2System} {M : L2 →L[ℝ] L2} {k ε : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hM : IsDoublyHyperdominantOp M)
    (hlmi : ∀ v : L2, ozfQuadForm (k : WithTop ℝ) M (G.op v) v ≤ -ε * ‖v‖ ^ 2)
    {φ : ℝ → Set ℝ} (hφ : InSlopeClass (k : WithTop ℝ) φ)
    (hwp : ∀ τ : ℝ, 0 ≤ τ → τ < 1 → IsWellPosedFor G (scaleRel τ φ))
    {u₁ u₂ : L2} {e₁ e₂ : Seq} (hsol : LureSolution G φ ⇑u₁ ⇑u₂ e₁ e₂) :
    ∃ e₁L e₂L : L2, ⇑e₁L = e₁ ∧ ⇑e₂L = e₂ ∧
      ‖e₁L‖ ≤ ozfGainConst G M k ε * (‖u₁‖ + ‖u₂‖) ∧
      ‖e₂L‖ ≤ ozfGainConst G M k ε * (‖u₁‖ + ‖u₂‖) := by
  classical
  have hφ' := inSlopeClass_coe_iff.mp hφ
  let f : ℝ → ℝ := fun x ↦ Classical.choose (hφ'.1 x)
  have hf_mem : ∀ x, f x ∈ φ x := fun x ↦ Classical.choose_spec (hφ'.1 x)
  have hf_iff : ∀ x y, y ∈ φ x ↔ y = f x := fun x y ↦
    ⟨fun hy ↦ hφ'.2.2.2.unique hy (hf_mem x), fun hy ↦ hy ▸ hf_mem x⟩
  have hf_zero : f 0 = 0 := (hf_iff 0 0).mp hφ'.2.1 |>.symm
  have hf_lip : ∀ z, |f z| ≤ k * |z| := fun z ↦ by
    have h := hφ'.2.2.2.abs_sub_le hk.le (hf_mem z) (hf_mem 0)
    simpa [hf_zero] using h
  let C : ℝ := ozfGainConst G M k ε
  have hC_pos : 0 < C := ozfGainConst_pos G M k ε
  let δ : ℝ := 1 / (2 * C * k)
  have hδ_pos : 0 < δ := by positivity
  have hstep : ∀ n : ℕ, ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → τ ≤ (n : ℝ) * δ →
      ∀ u₁' u₂' : L2, ∀ e₁' e₂' : Seq,
      LureSolution G (scaleRel τ φ) ⇑u₁' ⇑u₂' e₁' e₂' →
      Memℓp e₁' 2 ∧ Memℓp e₂' 2 := by
    intro n
    induction n with
    | zero =>
      intro τ hτ0 _ hτle u₁' u₂' e₁' e₂' hs
      have hτ_eq : τ = 0 := le_antisymm (by simpa using hτle) hτ0
      subst hτ_eq
      have he₁' : e₁' = ⇑u₁' := by
        ext t
        rcases hs.2 t with ⟨z, _, hz⟩
        simp only [zero_mul, Pi.sub_apply] at hz
        linarith
      have he₂' : e₂' = ⇑(G.op u₁' + u₂') := by
        ext t
        have hs1 := congrFun hs.1 t
        rw [he₁', Pi.add_apply, G.ext_eq_op_of_l2 u₁' t] at hs1
        simpa [lp.coeFn_add] using hs1
      rw [he₁', he₂']
      exact ⟨lp.memℓp u₁', lp.memℓp (G.op u₁' + u₂')⟩
    | succ n ih =>
      intro τ hτ0 hτ1 hτle u₁' u₂' e₁' e₂' hs
      by_cases hprev : τ ≤ (n : ℝ) * δ
      · exact ih τ hτ0 hτ1 hprev u₁' u₂' e₁' e₂' hs
      · push Not at hprev
        let τ₀ : ℝ := (n : ℝ) * δ
        let δ' : ℝ := τ - τ₀
        have hτ₀0 : 0 ≤ τ₀ := mul_nonneg (Nat.cast_nonneg n) hδ_pos.le
        have hτ₀1 : τ₀ < 1 := lt_of_lt_of_le hprev hτ1
        have hδ'0 : 0 ≤ δ' := sub_nonneg.mpr hprev.le
        have hδ'le : δ' ≤ δ := by
          have hcast : ((n + 1 : ℕ) : ℝ) * δ = τ₀ + δ := by push_cast; ring
          linarith
        have hwp₀ : IsWellPosedFor G (scaleRel τ₀ φ) := hwp τ₀ hτ₀0 hτ₀1
        have he₁_eq : ∀ t, e₁' t = u₁' t + τ * f (e₂' t) := fun t ↦ by
          rcases hs.2 t with ⟨z, hz, htz⟩
          rw [(hf_iff (e₂' t) z).mp hz] at htz
          dsimp only at htz
          simp only [Pi.sub_apply] at htz
          linarith
        have htrunc_bound : ∀ K : ℕ, ‖truncL2 K e₂'‖ ≤ 2 * C * (‖u₁'‖ + ‖u₂'‖) := by
          intro K
          let u₁K : L2 := u₁' + truncL2 K (fun t ↦ δ' * f (e₂' t))
          obtain ⟨e₁K, e₂K, hsK⟩ := hwp₀.exists_solution ⇑u₁K ⇑u₂'
          obtain ⟨hmem1K, hmem2K⟩ := ih τ₀ hτ₀0 hτ₀1.le le_rfl u₁K u₂' e₁K e₂K hsK
          let e₁KL : L2 := ⟨e₁K, hmem1K⟩
          let e₂KL : L2 := ⟨e₂K, hmem2K⟩
          have hboundK : ‖e₂KL‖ ≤ C * (‖u₁K‖ + ‖u₂'‖) :=
            (apriori_l2_bound_of_ozf hk hε hM hlmi
              (inSlopeClass_scaleRel hτ₀0 hτ₀1.le hφ) (e₁ := e₁KL) (e₂ := e₂KL) hsK).2
          let u₁'' : Seq := fun t ↦ if t < K then ⇑u₁K t else e₁' t - τ₀ * f (e₂' t)
          have hs'' : LureSolution G (scaleRel τ₀ φ) u₁'' ⇑u₂' e₁' e₂' := by
            refine ⟨hs.1, fun t ↦ ?_⟩
            by_cases ht : t < K
            · have hu1K : ⇑u₁K t = u₁' t + δ' * f (e₂' t) := by
                simp [u₁K, ht]
              refine ⟨f (e₂' t), hf_mem (e₂' t), ?_⟩
              simp only [u₁'', ht, ↓reduceIte, hu1K, Pi.sub_apply]
              rw [he₁_eq t]
              dsimp only [δ']
              ring
            · refine ⟨f (e₂' t), hf_mem (e₂' t), ?_⟩
              simp only [u₁'', ht, ↓reduceIte, Pi.sub_apply]
              ring
          have hcausal : (∀ t < K, e₁K t = e₁' t) ∧ (∀ t < K, e₂K t = e₂' t) :=
            hwp₀.causal_solution (T := K) (fun t ht ↦ by simp [u₁'', ht]) (fun _ _ ↦ rfl)
              hsK hs''
          have htrunc_eq : truncL2 K e₂' = truncL2 K ⇑e₂KL :=
            truncL2_eq_of_forall_lt fun t ht ↦ (hcausal.2 t ht).symm
          have hle1 : ‖truncL2 K e₂'‖ ≤ C * (‖u₁K‖ + ‖u₂'‖) := by
            rw [htrunc_eq]
            exact (norm_truncL2_le_norm K e₂KL).trans hboundK
          have hu₁K_le : ‖u₁K‖ ≤ ‖u₁'‖ + δ * k * ‖truncL2 K e₂'‖ := by
            have h1 : ‖u₁K‖ ≤ ‖u₁'‖ + ‖truncL2 K (fun t ↦ δ' * f (e₂' t))‖ :=
              norm_add_le _ _
            have h2 : ‖truncL2 K (fun t ↦ δ' * f (e₂' t))‖ ≤ δ' * k * ‖truncL2 K e₂'‖ :=
              norm_truncL2_comp_le hδ'0 hk.le hf_lip e₂'
            have h3 : δ' * k * ‖truncL2 K e₂'‖ ≤ δ * k * ‖truncL2 K e₂'‖ := by
              gcongr
            linarith
          have hCkδ : C * (δ * k) = 1 / 2 := by
            have hk_ne : k ≠ 0 := hk.ne'
            have hC_ne : C ≠ 0 := hC_pos.ne'
            dsimp only [δ]
            field_simp [hk_ne, hC_ne]
          have hle2 : ‖truncL2 K e₂'‖ ≤ C * (‖u₁'‖ + ‖u₂'‖) + (1 / 2) * ‖truncL2 K e₂'‖ := by
            calc
              ‖truncL2 K e₂'‖ ≤ C * (‖u₁K‖ + ‖u₂'‖) := hle1
              _ ≤ C * (‖u₁'‖ + δ * k * ‖truncL2 K e₂'‖ + ‖u₂'‖) := by gcongr
              _ = C * (‖u₁'‖ + ‖u₂'‖) + C * (δ * k) * ‖truncL2 K e₂'‖ := by ring
              _ = C * (‖u₁'‖ + ‖u₂'‖) + (1 / 2) * ‖truncL2 K e₂'‖ := by rw [hCkδ]
          linarith
        have hmem2 : Memℓp e₂' 2 := memℓp_of_norm_truncL2_le htrunc_bound
        have hmem1 : Memℓp e₁' 2 := memℓp_add_scale_comp hf_lip hmem2 he₁_eq
        exact ⟨hmem1, hmem2⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / δ)
  have h1_le : (1 : ℝ) ≤ (N : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hN
  have hsol1 : LureSolution G (scaleRel 1 φ) ⇑u₁ ⇑u₂ e₁ e₂ := by
    rwa [scaleRel_one]
  obtain ⟨hmem1, hmem2⟩ := hstep N 1 zero_le_one le_rfl h1_le u₁ u₂ e₁ e₂ hsol1
  let e₁L : L2 := ⟨e₁, hmem1⟩
  let e₂L : L2 := ⟨e₂, hmem2⟩
  have hbound := apriori_l2_bound_of_ozf hk hε hM hlmi hφ (u₁ := u₁) (u₂ := u₂)
    (e₁ := e₁L) (e₂ := e₂L) hsol
  exact ⟨e₁L, e₂L, rfl, rfl, hbound.1, hbound.2⟩

end FiniteSlopeHomotopy

/-! ### Section 4: The O'Shea–Zames–Falb stability test -/

section OZFStabilityTest

private noncomputable def mcShaneMinty (φ : ℝ → Set ℝ) (p : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ z' y' : ℝ, y' ∈ φ (z' - y') ∧ r = y' + max 0 (p - z')}

private lemma minty_sub_ineq {φ : ℝ → Set ℝ} (hφ : IsMonotoneRel φ)
    {z₁ y₁ z₂ y₂ : ℝ} (h1 : y₁ ∈ φ (z₁ - y₁)) (h2 : y₂ ∈ φ (z₂ - y₂)) :
    y₁ ≤ y₂ + max 0 (z₁ - z₂) := by
  have hm := hφ (z₁ - y₁) (z₂ - y₂) y₁ y₂ h1 h2
  rcases le_or_gt y₁ y₂ with hle | hlt
  · linarith [le_max_left (0 : ℝ) (z₁ - z₂)]
  · have hpos : 0 < y₁ - y₂ := sub_pos.mpr hlt
    have hdiff : 0 ≤ (z₁ - y₁) - (z₂ - y₂) :=
      nonneg_of_mul_nonneg_left hm hpos
    have hsub : y₁ - y₂ ≤ z₁ - z₂ := by linarith
    linarith [le_max_right (0 : ℝ) (z₁ - z₂)]

private lemma mcShaneMinty_set_nonempty {φ : ℝ → Set ℝ} (h0 : (0 : ℝ) ∈ φ 0) (p : ℝ) :
    {r : ℝ | ∃ z' y' : ℝ, y' ∈ φ (z' - y') ∧ r = y' + max 0 (p - z')}.Nonempty :=
  ⟨max 0 p, 0, 0, by simpa using h0, by simp⟩

private lemma mcShaneMinty_set_bddBelow {φ : ℝ → Set ℝ} (hφ : InSlopeClass ⊤ φ) (p : ℝ) :
    BddBelow {r : ℝ | ∃ z' y' : ℝ, y' ∈ φ (z' - y') ∧ r = y' + max 0 (p - z')} := by
  refine ⟨-max 0 (-p), ?_⟩
  rintro r ⟨z', y', hy', rfl⟩
  have h0 : (0 : ℝ) ≤ y' + max 0 (0 - z') :=
    minty_sub_ineq hφ.isMonotoneRel (by simpa using hφ.zero_mem) hy'
  have htri : max 0 (0 - z') ≤ max 0 (-p) + max 0 (p - z') :=
    max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (by linarith [le_max_right (0 : ℝ) (-p), le_max_right (0 : ℝ) (p - z')])
  linarith

private lemma mcShaneMinty_zero {φ : ℝ → Set ℝ} (hφ : InSlopeClass ⊤ φ) :
    mcShaneMinty φ 0 = 0 := by
  apply le_antisymm
  · refine csInf_le (mcShaneMinty_set_bddBelow hφ 0) ?_
    exact ⟨0, 0, by simpa using hφ.zero_mem, by simp⟩
  · refine le_csInf (mcShaneMinty_set_nonempty hφ.zero_mem 0) ?_
    rintro r ⟨z', y', hy', rfl⟩
    have h0 : (0 : ℝ) ≤ y' + max 0 (0 - z') :=
      minty_sub_ineq hφ.isMonotoneRel (z₁ := 0) (y₁ := 0) (by simpa using hφ.zero_mem) hy'
    simpa using h0

private lemma mcShaneMinty_mono {φ : ℝ → Set ℝ} (hφ : InSlopeClass ⊤ φ) :
    Monotone (mcShaneMinty φ) := by
  intro p₁ p₂ hp
  refine le_csInf (mcShaneMinty_set_nonempty hφ.zero_mem p₂) ?_
  rintro r ⟨z', y', hy', rfl⟩
  have hle : mcShaneMinty φ p₁ ≤ y' + max 0 (p₁ - z') :=
    csInf_le (mcShaneMinty_set_bddBelow hφ p₁) ⟨z', y', hy', rfl⟩
  have hmax : max 0 (p₁ - z') ≤ max 0 (p₂ - z') :=
    max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right (0 : ℝ) (p₂ - z')))
  linarith

private lemma mcShaneMinty_sub_le {φ : ℝ → Set ℝ} (hφ : InSlopeClass ⊤ φ) {p₁ p₂ : ℝ}
    (hp : p₁ ≤ p₂) : mcShaneMinty φ p₂ - mcShaneMinty φ p₁ ≤ p₂ - p₁ := by
  have hle : mcShaneMinty φ p₂ - (p₂ - p₁) ≤ mcShaneMinty φ p₁ := by
    refine le_csInf (mcShaneMinty_set_nonempty hφ.zero_mem p₁) ?_
    rintro r ⟨z', y', hy', rfl⟩
    have h2 : mcShaneMinty φ p₂ ≤ y' + max 0 (p₂ - z') :=
      csInf_le (mcShaneMinty_set_bddBelow hφ p₂) ⟨z', y', hy', rfl⟩
    have hmax : max 0 (p₂ - z') ≤ max 0 (p₁ - z') + (p₂ - p₁) :=
      max_le (add_nonneg (le_max_left _ _) (sub_nonneg.mpr hp))
        (by linarith [le_max_right (0 : ℝ) (p₁ - z')])
    linarith
  linarith

private lemma mcShaneMinty_abs_sub_le {φ : ℝ → Set ℝ} (hφ : InSlopeClass ⊤ φ) (p₁ p₂ : ℝ) :
    |mcShaneMinty φ p₁ - mcShaneMinty φ p₂| ≤ |p₁ - p₂| := by
  rcases le_total p₁ p₂ with hp | hp
  · have hm : mcShaneMinty φ p₁ ≤ mcShaneMinty φ p₂ := mcShaneMinty_mono hφ hp
    have hs : mcShaneMinty φ p₂ - mcShaneMinty φ p₁ ≤ p₂ - p₁ := mcShaneMinty_sub_le hφ hp
    rw [abs_sub_comm p₁ p₂, abs_sub_comm (mcShaneMinty φ p₁) (mcShaneMinty φ p₂),
      abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hp)]
    exact hs
  · have hm : mcShaneMinty φ p₂ ≤ mcShaneMinty φ p₁ := mcShaneMinty_mono hφ hp
    have hs : mcShaneMinty φ p₁ - mcShaneMinty φ p₂ ≤ p₁ - p₂ := mcShaneMinty_sub_le hφ hp
    rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hp)]
    exact hs

private lemma mcShaneMinty_inSlopeClass_one {φ : ℝ → Set ℝ} (hφ : InSlopeClass ⊤ φ) :
    InSlopeClass (1 : WithTop ℝ) (fun p ↦ {mcShaneMinty φ p}) := by
  refine inSlopeClass_coe_iff.mpr ⟨fun p ↦ ⟨mcShaneMinty φ p, rfl⟩, ?_, zero_lt_one, ?_⟩
  · exact (mcShaneMinty_zero hφ).symm
  · rintro p₁ p₂ _ _ rfl rfl
    rcases le_total p₁ p₂ with hp | hp
    · have hm := sub_nonneg.mpr (mcShaneMinty_mono hφ hp)
      have hs := mcShaneMinty_sub_le hφ hp
      have heq1 : (p₁ - p₂) * (mcShaneMinty φ p₁ - mcShaneMinty φ p₂) =
          (p₂ - p₁) * (mcShaneMinty φ p₂ - mcShaneMinty φ p₁) := by ring
      rw [heq1]
      refine ⟨mul_nonneg (sub_nonneg.mpr hp) hm, ?_⟩
      nlinarith
    · have hm := sub_nonneg.mpr (mcShaneMinty_mono hφ hp)
      have hs := mcShaneMinty_sub_le hφ hp
      refine ⟨mul_nonneg (sub_nonneg.mpr hp) hm, ?_⟩
      nlinarith

private lemma mcShaneMinty_eq_of_mem {φ : ℝ → Set ℝ} (hφ : InSlopeClass ⊤ φ) {z y : ℝ}
    (hy : y ∈ φ (z - y)) : mcShaneMinty φ z = y := by
  apply le_antisymm
  · refine csInf_le (mcShaneMinty_set_bddBelow hφ z) ?_
    exact ⟨z, y, hy, by simp⟩
  · refine le_csInf (mcShaneMinty_set_nonempty hφ.zero_mem z) ?_
    rintro r ⟨z', y', hy', rfl⟩
    exact minty_sub_ineq hφ.isMonotoneRel hy hy'

private lemma contractingWith_mcShaneMinty {φ : ℝ → Set ℝ} (hφ : InSlopeClass ⊤ φ)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (w : ℝ) :
    ContractingWith ⟨τ, hτ0⟩ (fun y ↦ τ * mcShaneMinty φ (w + y)) := by
  refine ⟨Subtype.mk_lt_mk.mpr hτ1, lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hτ0]
  have hlip := mcShaneMinty_abs_sub_le hφ (w + y₁) (w + y₂)
  have heq : (w + y₁) - (w + y₂) = y₁ - y₂ := by ring
  rw [heq] at hlip
  exact mul_le_mul_of_nonneg_left hlip hτ0

private lemma isWellPosedFor_add_one_scaleRel_mcShaneMinty
    (G : CausalL2System) (hwp : ∀ φ, InSlopeClass ⊤ φ → IsWellPosedFor G φ)
    {φ : ℝ → Set ℝ} (hφ : InSlopeClass ⊤ φ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    IsWellPosedFor (G + 1) (scaleRel τ (fun p ↦ {mcShaneMinty φ p})) := by
  let fbar : ℝ → ℝ := mcShaneMinty φ
  let ψ : ℝ → Set ℝ := fun p ↦ {fbar p}
  have hC : ∀ w : ℝ, ContractingWith ⟨τ, hτ0⟩ (fun y ↦ τ * fbar (w + y)) :=
    fun w ↦ contractingWith_mcShaneMinty hφ hτ0 hτ1 w
  let g : ℝ → ℝ := fun w ↦ ContractingWith.fixedPoint _ (hC w)
  have hg_eq : ∀ w : ℝ, g w = τ * fbar (w + g w) := fun w ↦
    (hC w).fixedPoint_isFixedPt.eq.symm
  have hg_uniq : ∀ w y : ℝ, y = τ * fbar (w + y) → y = g w := fun w y hy ↦
    (hC w).fixedPoint_unique hy.symm
  have hg_zero : g 0 = 0 := by
    have h0 : (0 : ℝ) = τ * fbar (0 + 0) := by
      simp [fbar, mcShaneMinty_zero hφ]
    exact (hg_uniq 0 0 h0).symm
  have hg_mono : Monotone g := by
    intro w₁ w₂ hw
    by_contra hlt
    push Not at hlt
    have hdiff_pos : 0 < g w₁ - g w₂ := sub_pos.mpr hlt
    rcases le_or_gt (w₁ + g w₁) (w₂ + g w₂) with hle | hgt
    · have hf : fbar (w₁ + g w₁) ≤ fbar (w₂ + g w₂) := mcShaneMinty_mono hφ hle
      have hge : g w₁ ≤ g w₂ := by
        calc
          g w₁ = τ * fbar (w₁ + g w₁) := hg_eq w₁
          _ ≤ τ * fbar (w₂ + g w₂) := mul_le_mul_of_nonneg_left hf hτ0
          _ = g w₂ := (hg_eq w₂).symm
      linarith
    · have hf : fbar (w₁ + g w₁) - fbar (w₂ + g w₂) ≤ (w₁ + g w₁) - (w₂ + g w₂) :=
        mcShaneMinty_sub_le hφ hgt.le
      have h1 : g w₁ - g w₂ = τ * (fbar (w₁ + g w₁) - fbar (w₂ + g w₂)) := by
        calc
          g w₁ - g w₂ = τ * fbar (w₁ + g w₁) - τ * fbar (w₂ + g w₂) := by
            conv_lhs => rw [hg_eq w₁, hg_eq w₂]
          _ = τ * (fbar (w₁ + g w₁) - fbar (w₂ + g w₂)) := by ring
      have h2 : fbar (w₁ + g w₁) - fbar (w₂ + g w₂) ≤ g w₁ - g w₂ := by linarith
      have h3 : g w₁ - g w₂ ≤ τ * (g w₁ - g w₂) := by
        calc
          g w₁ - g w₂ = τ * (fbar (w₁ + g w₁) - fbar (w₂ + g w₂)) := h1
          _ ≤ τ * (g w₁ - g w₂) := mul_le_mul_of_nonneg_left h2 hτ0
      have h4 : τ * (g w₁ - g w₂) < 1 * (g w₁ - g w₂) :=
        mul_lt_mul_of_pos_right hτ1 hdiff_pos
      linarith
  let φ_τ : ℝ → Set ℝ := fun w ↦ {g w}
  have hφ_τ : InSlopeClass ⊤ φ_τ := by
    refine inSlopeClass_top_iff.mpr ⟨fun w ↦ ⟨g w, rfl⟩, hg_zero.symm, ?_⟩
    rintro w₁ w₂ _ _ rfl rfl
    rcases le_total w₁ w₂ with hw | hw
    · have heq : (w₁ - w₂) * (g w₁ - g w₂) = (w₂ - w₁) * (g w₂ - g w₁) := by ring
      rw [heq]
      exact mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr (hg_mono hw))
    · exact mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr (hg_mono hw))
  have hwp_τ : IsWellPosedFor G φ_τ := hwp φ_τ hφ_τ
  have hrel_equiv : ∀ v₁ v₂ e₁ e₂ : Seq,
      LureSolution (G + 1) (scaleRel τ ψ) v₁ v₂ e₁ e₂ ↔
        LureSolution G φ_τ v₁ (v₁ + v₂) e₁ (e₂ - (e₁ - v₁)) := by
    intro v₁ v₂ e₁ e₂
    constructor
    · rintro ⟨he₂, hstat⟩
      refine ⟨?_, fun t ↦ ?_⟩
      · ext t
        have hs := congrFun he₂ t
        simp only [CausalL2System.add_ext, CausalL2System.one_ext, Pi.add_apply, Pi.sub_apply]
          at hs ⊢
        linarith
      · rcases hstat t with ⟨z, hz, htz⟩
        have hz' : z = fbar (e₂ t) := by simpa [ψ] using hz
        subst hz'
        change (e₁ - v₁) t = g ((e₂ - (e₁ - v₁)) t)
        simp only [Pi.sub_apply]
        exact hg_uniq (e₂ t - (e₁ t - v₁ t)) (e₁ t - v₁ t) (by
          have heq : (e₂ t - (e₁ t - v₁ t)) + (e₁ t - v₁ t) = e₂ t := by ring
          rw [heq]; exact htz.symm)
    · rintro ⟨hw, hstat⟩
      refine ⟨?_, fun t ↦ ?_⟩
      · ext t
        have hs := congrFun hw t
        simp only [CausalL2System.add_ext, CausalL2System.one_ext, Pi.add_apply, Pi.sub_apply]
          at hs ⊢
        linarith
      · have hgt : e₁ t - v₁ t = g (e₂ t - (e₁ t - v₁ t)) := by
          simpa [φ_τ, Pi.sub_apply] using hstat t
        refine ⟨fbar (e₂ t), rfl, ?_⟩
        change τ * fbar (e₂ t) = e₁ t - v₁ t
        let wt : ℝ := e₂ t - (e₁ t - v₁ t)
        have heq : e₂ t = wt + g wt := by dsimp only [wt]; linarith [hgt]
        calc
          τ * fbar (e₂ t) = τ * fbar (wt + g wt) := by rw [heq]
          _ = g wt := (hg_eq wt).symm
          _ = e₁ t - v₁ t := hgt.symm
  refine ⟨fun v₁ v₂ ↦ ?_, fun T v₁ v₂ v₁' v₂' e₁ e₂ e₁' e₂' hv₁ hv₂ hs hs' ↦ ?_⟩
  · obtain ⟨⟨e₁, w⟩, hsol_w, huniq_w⟩ := hwp_τ.1 v₁ (v₁ + v₂)
    let e₂ := w + (e₁ - v₁)
    have hsub : e₂ - (e₁ - v₁) = w := by ext t; simp [e₂]
    refine ⟨(e₁, e₂), (hrel_equiv v₁ v₂ e₁ e₂).mpr (hsub ▸ hsol_w), ?_⟩
    rintro ⟨e₁', e₂'⟩ hsol'
    have hsol_w' := (hrel_equiv v₁ v₂ e₁' e₂').mp hsol'
    have heq := huniq_w (e₁', e₂' - (e₁' - v₁)) hsol_w'
    have he₁_eq : e₁' = e₁ := congrArg Prod.fst heq
    have hw_eq : e₂' - (e₁' - v₁) = w := congrArg Prod.snd heq
    have he₂_eq : e₂' = e₂ := by
      ext t
      have ht := congrFun hw_eq t
      have ht1 := congrFun he₁_eq t
      simp only [Pi.sub_apply] at ht
      simp only [e₂, Pi.add_apply, Pi.sub_apply]
      linarith
    exact Prod.ext he₁_eq he₂_eq
  · have hvw : ∀ t < T, (v₁ + v₂) t = (v₁' + v₂') t := fun t ht ↦ by
      simp only [Pi.add_apply]; rw [hv₁ t ht, hv₂ t ht]
    have hc := hwp_τ.causal_solution hv₁ hvw
      ((hrel_equiv v₁ v₂ e₁ e₂).mp hs) ((hrel_equiv v₁' v₂' e₁' e₂').mp hs')
    refine ⟨hc.1, fun t ht ↦ ?_⟩
    have ht1 := hc.1 t ht
    have ht2 := hc.2 t ht
    have htv1 := hv₁ t ht
    simp only [Pi.sub_apply] at ht2
    linarith

/-- The infinite-horizon O'Shea–Zames–Falb stability test: if `(G, φ)` is well-posed for every
`φ` in `InSlopeClass κ` (`0 < κ`), and there exist `M ∈ ℋ_∞` and `ε > 0` satisfying the strict
OZF quadratic inequality `ozfQuadForm κ M (G.op v) v ≤ -ε * ‖v‖ ^ 2` for all `v : L2`, then
`G` is robustly $\ell^2$-gain stable against `{φ | InSlopeClass κ φ}`. -/
theorem ozf_stability_test {κ : WithTop ℝ} (hκ : 0 < κ) (G : CausalL2System)
    (hwp : ∀ φ, InSlopeClass κ φ → IsWellPosedFor G φ)
    {M : L2 →L[ℝ] L2} (hM : IsDoublyHyperdominantOp M)
    {ε : ℝ} (hε : 0 < ε)
    (hlmi : ∀ v : L2, ozfQuadForm κ M (G.op v) v ≤ -ε * ‖v‖ ^ 2) :
    IsRobustlyStable G {φ | InSlopeClass κ φ} := by
  have hgain_of_sqrt : ∀ (γ : ℝ), 0 ≤ γ →
      (∀ φ ∈ {φ | InSlopeClass κ φ}, ∀ (u₁ u₂ : L2) (e₁ e₂ : Seq),
        LureSolution G φ ⇑u₁ ⇑u₂ e₁ e₂ →
          ∃ e₁L e₂L : L2, ⇑e₁L = e₁ ∧ ⇑e₂L = e₂ ∧
            ‖e₁L‖ ≤ γ * (‖u₁‖ + ‖u₂‖) ∧ ‖e₂L‖ ≤ γ * (‖u₁‖ + ‖u₂‖)) →
      IsRobustlyStable G {φ | InSlopeClass κ φ} := by
    intro γ hγ hL2
    refine ⟨hwp, 4 * γ, by linarith, 0, le_rfl, ?_⟩
    intro φ hφ u₁ u₂ e₁ e₂ hsol T
    let u₁T : L2 := truncL2 T u₁
    let u₂T : L2 := truncL2 T u₂
    obtain ⟨e₁', e₂', hsol'⟩ := (hwp φ hφ).exists_solution ⇑u₁T ⇑u₂T
    have hc := (hwp φ hφ).causal_solution (T := T)
      (fun t ht ↦ by simp [u₁T, ht]) (fun t ht ↦ by simp [u₂T, ht]) hsol hsol'
    obtain ⟨e₁L, e₂L, he₁L, he₂L, hbe₁, hbe₂⟩ := hL2 φ hφ u₁T u₂T e₁' e₂' hsol'
    have ht1 : truncL2 T e₁ = truncL2 T ⇑e₁L :=
      truncL2_eq_of_forall_lt fun t ht ↦ by rw [hc.1 t ht, he₁L]
    have ht2 : truncL2 T e₂ = truncL2 T ⇑e₂L :=
      truncL2_eq_of_forall_lt fun t ht ↦ by rw [hc.2 t ht, he₂L]
    have hnorm_sum : √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤
        ‖truncL2 T e₁‖ + ‖truncL2 T e₂‖ := by
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
      nlinarith [norm_nonneg (truncL2 T e₁), norm_nonneg (truncL2 T e₂)]
    have hle1 : ‖truncL2 T e₁‖ ≤ ‖e₁L‖ := by rw [ht1]; exact norm_truncL2_le_norm T e₁L
    have hle2 : ‖truncL2 T e₂‖ ≤ ‖e₂L‖ := by rw [ht2]; exact norm_truncL2_le_norm T e₂L
    have hu1 : ‖u₁T‖ ≤ √(‖u₁T‖ ^ 2 + ‖u₂T‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hu2 : ‖u₂T‖ ≤ √(‖u₁T‖ ^ 2 + ‖u₂T‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have hsqrt_u : ‖u₁T‖ + ‖u₂T‖ ≤ 2 * √(‖u₁T‖ ^ 2 + ‖u₂T‖ ^ 2) := by linarith
    have he_bound : ‖truncL2 T e₁‖ + ‖truncL2 T e₂‖ ≤ 2 * γ * (‖u₁T‖ + ‖u₂T‖) := by
      linarith
    have hfin : √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤
        4 * γ * √(‖u₁T‖ ^ 2 + ‖u₂T‖ ^ 2) := by
      calc
        √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤ ‖truncL2 T e₁‖ + ‖truncL2 T e₂‖ :=
          hnorm_sum
        _ ≤ 2 * γ * (‖u₁T‖ + ‖u₂T‖) := he_bound
        _ ≤ 2 * γ * (2 * √(‖u₁T‖ ^ 2 + ‖u₂T‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_u (by linarith)
        _ = 4 * γ * √(‖u₁T‖ ^ 2 + ‖u₂T‖ ^ 2) := by ring
    simpa [u₁T, u₂T] using hfin
  cases κ with
  | coe k =>
    have hk : 0 < k := WithTop.coe_pos.mp hκ
    refine hgain_of_sqrt (ozfGainConst G M k ε) (ozfGainConst_pos G M k ε).le ?_
    intro φ hφ u₁ u₂ e₁ e₂ hsol
    exact l2_solution_homotopy_of_ozf hk hε hM hlmi hφ
      (fun τ hτ0 hτ1 ↦ hwp (scaleRel τ φ) (inSlopeClass_scaleRel hτ0 hτ1.le hφ)) hsol
  | top =>
    let C₁ : ℝ := ozfGainConst (G + 1) M 1 ε
    have hC₁_pos : 0 < C₁ := ozfGainConst_pos (G + 1) M 1 ε
    refine hgain_of_sqrt (4 * C₁ + 1) (by linarith) ?_
    intro φ hφ u₁ u₂ e₁ e₂ hsol
    let fbar : ℝ → ℝ := mcShaneMinty φ
    let ψ : ℝ → Set ℝ := fun p ↦ {fbar p}
    have hψ : InSlopeClass (1 : WithTop ℝ) ψ := mcShaneMinty_inSlopeClass_one hφ
    have hlmi₁ : ∀ v : L2, ozfQuadForm (1 : WithTop ℝ) M ((G + 1).op v) v ≤ -ε * ‖v‖ ^ 2 := by
      intro v
      have heq : ozfQuadForm (1 : WithTop ℝ) M ((G + 1).op v) v =
          ozfQuadForm ⊤ M (G.op v) v := by
        rw [← WithTop.coe_one, ozfQuadForm_coe, ozfQuadForm_top, CausalL2System.op_add,
          CausalL2System.op_one, add_apply, ContinuousLinearMap.id_apply,
          map_add, inner_add_left]
        ring
      rw [heq]
      exact hlmi v
    have hsol₁ : LureSolution (G + 1) ψ ⇑u₁ ⇑(u₂ - u₁) e₁ (e₂ + (e₁ - ⇑u₁)) := by
      refine ⟨?_, fun t ↦ ?_⟩
      · ext t
        have hs := congrFun hsol.1 t
        simp only [CausalL2System.add_ext, CausalL2System.one_ext, lp.coeFn_sub, Pi.add_apply,
          Pi.sub_apply] at hs ⊢
        linarith
      · have hmem : e₁ t - u₁ t ∈ φ ((e₂ t + (e₁ t - u₁ t)) - (e₁ t - u₁ t)) := by
          simpa using hsol.2 t
        exact (mcShaneMinty_eq_of_mem hφ hmem).symm
    have hwp₁ : ∀ τ : ℝ, 0 ≤ τ → τ < 1 → IsWellPosedFor (G + 1) (scaleRel τ ψ) :=
      fun τ hτ0 hτ1 ↦ isWellPosedFor_add_one_scaleRel_mcShaneMinty G hwp hφ hτ0 hτ1
    obtain ⟨e₁L, e₂'L, he₁L, he₂'L, hbe₁, hbe₂'⟩ :=
      l2_solution_homotopy_of_ozf zero_lt_one hε hM hlmi₁ hψ hwp₁ hsol₁
    let e₂L : L2 := e₂'L - (e₁L - u₁)
    have he₂L : ⇑e₂L = e₂ := by
      ext t
      have ht1 := congrFun he₁L t
      have ht2 := congrFun he₂'L t
      simp only [e₂L, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply] at ht1 ht2 ⊢
      linarith [ht1, ht2]
    have hu_diff : ‖u₁‖ + ‖u₂ - u₁‖ ≤ 2 * (‖u₁‖ + ‖u₂‖) := by
      have htri : ‖u₂ - u₁‖ ≤ ‖u₂‖ + ‖u₁‖ := norm_sub_le u₂ u₁
      linarith [norm_nonneg u₁, norm_nonneg u₂]
    have hbe₁_u : ‖e₁L‖ ≤ (4 * C₁ + 1) * (‖u₁‖ + ‖u₂‖) := by
      have hu_nn : 0 ≤ ‖u₁‖ + ‖u₂‖ := add_nonneg (norm_nonneg u₁) (norm_nonneg u₂)
      calc
        ‖e₁L‖ ≤ C₁ * (‖u₁‖ + ‖u₂ - u₁‖) := hbe₁
        _ ≤ C₁ * (2 * (‖u₁‖ + ‖u₂‖)) := mul_le_mul_of_nonneg_left hu_diff hC₁_pos.le
        _ = (2 * C₁) * (‖u₁‖ + ‖u₂‖) := by ring
        _ ≤ (4 * C₁ + 1) * (‖u₁‖ + ‖u₂‖) := by nlinarith
    have hbe₂_u : ‖e₂L‖ ≤ (4 * C₁ + 1) * (‖u₁‖ + ‖u₂‖) := by
      have htri : ‖e₂L‖ ≤ ‖e₂'L‖ + ‖e₁L‖ + ‖u₁‖ := by
        have h1 : ‖e₂'L - (e₁L - u₁)‖ ≤ ‖e₂'L‖ + ‖e₁L - u₁‖ := norm_sub_le _ _
        have h2 : ‖e₁L - u₁‖ ≤ ‖e₁L‖ + ‖u₁‖ := norm_sub_le _ _
        dsimp only [e₂L]; linarith
      have hbe₂'_u : ‖e₂'L‖ ≤ 2 * C₁ * (‖u₁‖ + ‖u₂‖) := by
        calc
          ‖e₂'L‖ ≤ C₁ * (‖u₁‖ + ‖u₂ - u₁‖) := hbe₂'
          _ ≤ C₁ * (2 * (‖u₁‖ + ‖u₂‖)) := mul_le_mul_of_nonneg_left hu_diff hC₁_pos.le
          _ = 2 * C₁ * (‖u₁‖ + ‖u₂‖) := by ring
      calc
        ‖e₂L‖ ≤ ‖e₂'L‖ + ‖e₁L‖ + ‖u₁‖ := htri
        _ ≤ 2 * C₁ * (‖u₁‖ + ‖u₂‖) + (2 * C₁) * (‖u₁‖ + ‖u₂‖) + (‖u₁‖ + ‖u₂‖) := by
          have hbe₁_2 : ‖e₁L‖ ≤ 2 * C₁ * (‖u₁‖ + ‖u₂‖) := by
            calc
              ‖e₁L‖ ≤ C₁ * (‖u₁‖ + ‖u₂ - u₁‖) := hbe₁
              _ ≤ C₁ * (2 * (‖u₁‖ + ‖u₂‖)) := mul_le_mul_of_nonneg_left hu_diff hC₁_pos.le
              _ = 2 * C₁ * (‖u₁‖ + ‖u₂‖) := by ring
          linarith [norm_nonneg u₂]
        _ = (4 * C₁ + 1) * (‖u₁‖ + ‖u₂‖) := by ring
    exact ⟨e₁L, e₂L, he₁L, he₂L, hbe₁_u, hbe₂_u⟩

/-- Equivalent symmetric-block-multiplier formulation of `ozf_stability_test` written in terms of
`M` and its Hilbert-space adjoint `M^*`. -/
theorem ozf_stability_test_of_adjoint {κ : WithTop ℝ} (hκ : 0 < κ) (G : CausalL2System)
    (hwp : ∀ φ, InSlopeClass κ φ → IsWellPosedFor G φ)
    {M : L2 →L[ℝ] L2} (hM : IsDoublyHyperdominantOp M)
    {ε : ℝ} (hε : 0 < ε)
    (hlmi : ∀ v : L2,
      (⟪G.op v, ContinuousLinearMap.adjoint M v⟫_ℝ + ⟪v, M (G.op v)⟫_ℝ) -
        (match κ with
        | ⊤ => 0
        | (k : ℝ) => (1 / k) * (⟪v, M v⟫_ℝ + ⟪v, ContinuousLinearMap.adjoint M v⟫_ℝ)) ≤
          -ε * ‖v‖ ^ 2) :
    IsRobustlyStable G {φ | InSlopeClass κ φ} := by
  refine ozf_stability_test hκ G hwp hM hε ?_
  intro v
  cases κ with
  | top =>
    rw [ozfQuadForm_top, ← inner_adjoint_add_inner]
    simpa using hlmi v
  | coe k =>
    rw [ozfQuadForm_eq_adjoint]
    exact hlmi v

/-- Concrete non-degenerate instantiation check: `(1 / 2 : ℝ) • rightShiftSystem` satisfies all
hypotheses of `ozf_stability_test` at `κ = 1`, `M = ContinuousLinearMap.id ℝ L2`, and `ε = 1`, and
is therefore robustly $\ell^2$-gain stable against `InSlopeClass (1 : WithTop ℝ)`. -/
theorem isRobustlyStable_halfRightShift_one :
    IsRobustlyStable ((1 / 2 : ℝ) • rightShiftSystem) {φ | InSlopeClass (1 : WithTop ℝ) φ} := by
  classical
  let G : CausalL2System := (1 / 2 : ℝ) • rightShiftSystem
  have hwp : ∀ φ, InSlopeClass (1 : WithTop ℝ) φ → IsWellPosedFor G φ := by
    intro φ hφ
    have hφ' := inSlopeClass_coe_iff.mp hφ
    let f : ℝ → ℝ := fun x ↦ Classical.choose (hφ'.1 x)
    have hf_mem : ∀ x, f x ∈ φ x := fun x ↦ Classical.choose_spec (hφ'.1 x)
    have hf_uniq : ∀ x y, y ∈ φ x → y = f x := fun x y hy ↦
      hφ'.2.2.2.unique hy (hf_mem x)
    have hG_zero : ∀ e : Seq, G.ext e 0 = 0 := fun e ↦ by
      simp [G, CausalL2System.ext_apply, rightShiftSystem_op_apply]
    have hG_succ : ∀ e : Seq, ∀ t : ℕ, G.ext e (t + 1) = (1 / 2 : ℝ) * e t := fun e t ↦ by
      simp [G, CausalL2System.ext_apply, rightShiftSystem_op_apply]
    have hsol_rec : ∀ (u₁ u₂ e₁ e₂ : Seq), LureSolution G φ u₁ u₂ e₁ e₂ →
        e₂ 0 = u₂ 0 ∧ (∀ t : ℕ, e₂ (t + 1) = (1 / 2 : ℝ) * e₁ t + u₂ (t + 1)) ∧
        (∀ t : ℕ, e₁ t = u₁ t + f (e₂ t)) := by
      intro u₁ u₂ e₁ e₂ hs
      refine ⟨?_, fun t ↦ ?_, fun t ↦ ?_⟩
      · have h0 := congrFun hs.1 0
        rw [Pi.add_apply, hG_zero] at h0
        linarith
      · have ht := congrFun hs.1 (t + 1)
        rw [Pi.add_apply, hG_succ] at ht
        exact ht
      · have ht := hf_uniq (e₂ t) (e₁ t - u₁ t) (hs.2 t)
        linarith
    have hagree : ∀ (T : ℕ) (u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' : Seq),
        (∀ t < T, u₁ t = u₁' t) → (∀ t < T, u₂ t = u₂' t) →
        LureSolution G φ u₁ u₂ e₁ e₂ → LureSolution G φ u₁' u₂' e₁' e₂' →
        (∀ t < T, e₁ t = e₁' t) ∧ (∀ t < T, e₂ t = e₂' t) := by
      intro T u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' hu₁ hu₂ hs hs'
      obtain ⟨h0, hsucc, he1⟩ := hsol_rec u₁ u₂ e₁ e₂ hs
      obtain ⟨h0', hsucc', he1'⟩ := hsol_rec u₁' u₂' e₁' e₂' hs'
      have hind : ∀ t, t < T → e₁ t = e₁' t ∧ e₂ t = e₂' t := by
        intro t
        induction t with
        | zero =>
          intro ht
          have he2_0 : e₂ 0 = e₂' 0 := by rw [h0, h0', hu₂ 0 ht]
          have he1_0 : e₁ 0 = e₁' 0 := by rw [he1 0, he1' 0, hu₁ 0 ht, he2_0]
          exact ⟨he1_0, he2_0⟩
        | succ t ih =>
          intro ht
          obtain ⟨ih1, _⟩ := ih (Nat.lt_of_succ_lt ht)
          have he2_s : e₂ (t + 1) = e₂' (t + 1) := by
            rw [hsucc t, hsucc' t, ih1, hu₂ (t + 1) ht]
          have he1_s : e₁ (t + 1) = e₁' (t + 1) := by
            rw [he1 (t + 1), he1' (t + 1), hu₁ (t + 1) ht, he2_s]
          exact ⟨he1_s, he2_s⟩
      exact ⟨fun t ht ↦ (hind t ht).1, fun t ht ↦ (hind t ht).2⟩
    refine ⟨fun u₁ u₂ ↦ ?_, hagree⟩
    let pair : ℕ → ℝ × ℝ := Nat.rec
      (u₁ 0 + f (u₂ 0), u₂ 0)
      (fun t prev ↦ let y := (1 / 2 : ℝ) * prev.1 + u₂ (t + 1); (u₁ (t + 1) + f y, y))
    let e₁ : Seq := fun t ↦ (pair t).1
    let e₂ : Seq := fun t ↦ (pair t).2
    have hpair0 : e₁ 0 = u₁ 0 + f (u₂ 0) ∧ e₂ 0 = u₂ 0 := ⟨rfl, rfl⟩
    have hpair_succ : ∀ k : ℕ, e₂ (k + 1) = (1 / 2 : ℝ) * e₁ k + u₂ (k + 1) ∧
        e₁ (k + 1) = u₁ (k + 1) + f (e₂ (k + 1)) := fun _ ↦ ⟨rfl, rfl⟩
    have hsol : LureSolution G φ u₁ u₂ e₁ e₂ := by
      refine ⟨?_, fun t ↦ ?_⟩
      · ext t
        cases t with
        | zero =>
          rw [Pi.add_apply, hG_zero, zero_add, hpair0.2]
        | succ k =>
          rw [Pi.add_apply, hG_succ, (hpair_succ k).1]
      · cases t with
        | zero =>
          have hdiff : (e₁ - u₁) 0 = f (e₂ 0) := by
            rw [Pi.sub_apply, hpair0.1, hpair0.2]; ring
          rw [hdiff]
          exact hf_mem (e₂ 0)
        | succ k =>
          have hdiff : (e₁ - u₁) (k + 1) = f (e₂ (k + 1)) := by
            rw [Pi.sub_apply, (hpair_succ k).2]; ring
          rw [hdiff]
          exact hf_mem (e₂ (k + 1))
    refine ⟨(e₁, e₂), hsol, ?_⟩
    rintro ⟨e₁', e₂'⟩ hsol'
    have hall : ∀ T : ℕ, (∀ t < T, e₁' t = e₁ t) ∧ (∀ t < T, e₂' t = e₂ t) :=
      fun T ↦ hagree T u₁ u₂ u₁ u₂ e₁' e₂' e₁ e₂ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsol' hsol
    exact Prod.ext (funext fun t ↦ (hall (t + 1)).1 t (Nat.lt_succ_self t))
      (funext fun t ↦ (hall (t + 1)).2 t (Nat.lt_succ_self t))
  have hlmi : ∀ v : L2,
      ozfQuadForm (1 : WithTop ℝ) (ContinuousLinearMap.id ℝ L2) (G.op v) v ≤ -1 * ‖v‖ ^ 2 := by
    intro v
    have hnorm_shift : ‖rightShiftSystem.op v‖ ≤ ‖v‖ := by
      refine lp.norm_le_of_tsum_le (by simp) (norm_nonneg v) ?_
      rw [lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v]
      let g : ℕ → ℝ := fun t ↦ ‖rightShiftSystem.op v t‖ ^ (2 : ℝ≥0∞).toReal
      have hg_sum : Summable g :=
        (lp.memℓp (rightShiftSystem.op v)).summable (by simp)
      have hg_tsum : (∑' t : ℕ, g t) = ∑' t : ℕ, ‖v t‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [hg_sum.tsum_eq_zero_add]
        simp [g, rightShiftSystem_op_apply]
      exact hg_tsum.le
    have hcs : ⟪rightShiftSystem.op v, v⟫_ℝ ≤ ‖v‖ ^ 2 := by
      calc
        ⟪rightShiftSystem.op v, v⟫_ℝ ≤ |⟪rightShiftSystem.op v, v⟫_ℝ| := le_abs_self _
        _ ≤ ‖rightShiftSystem.op v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_shift (norm_nonneg v)
        _ = ‖v‖ ^ 2 := (sq ‖v‖).symm
    rw [← WithTop.coe_one, ozfQuadForm_coe, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    simp only [G, CausalL2System.op_smul, smul_apply, real_inner_smul_left]
    linarith
  exact ozf_stability_test (WithTop.coe_pos.mpr zero_lt_one) G hwp
    isDoublyHyperdominantOp_id zero_lt_one hlmi

end OZFStabilityTest

end Papers.arxiv_2607_23599
