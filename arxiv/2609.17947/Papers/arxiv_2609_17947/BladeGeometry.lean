module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Loe, Longxiu Huang, Deanna Needell,
   "A Geometric View of Adaptive Cross Approximation via Exterior Algebra", arXiv:2609.17947,
   https://arxiv.org/abs/2609.17947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2609_17947.WeightedExterior

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Geometry of Residual Blades, Tail Spectral Bounds, and Idealized Random Blades

This module develops the leading-coordinate projection bounds, tail singular-value estimates,
exact row and column annihilation criteria, a worked Hadamard example, and second-moment
identities for independent Gaussian exterior blades.

## Main declarations

- `leadProj`: linear projection from `Fin r → ℝ` onto the first `M` coordinates (`M ≤ r`).
- `plucker_eq_zero_of_not_linearIndependent_leadProj`: vanishing of Plücker coordinates and
  exterior basis coefficients supported in the first `M` coordinates under projected linear
  dependence.
- `extSingVal`: zero-based extended singular values `σ_0, σ_1, …` padded by `0` past rank `r`.
- `abs_weightedBladeInner_le_sqrt_mul` and `abs_weightedBladeInner_le_sqrt_mul_lt`: tail
  singular-value bound `|⟨u_I ∧ u_ℓ, v_J ∧ v_p⟩_σ| ≤ √(σ_{M₁} σ_{M₂})` under projected
  linear dependence.
- `norm_curResidual_le_div_abs_det` and `norm_curResidual_le_div_abs_det_lt`: entrywise max-norm
  bound `‖E‖_max ≤ σ_k / |det A(I, J)|` for a nonsingular `k × k` pivot block.
- `curResidual_apply_eq_zero_of_leadProj_mem_span` and
  `curResidual_apply_eq_zero_of_right_leadProj_mem_span`: exact row and column annihilation when
  `σ_M = 0` and the projected unselected vector lies in the span of the projected pivot vectors.
- `hadamardFourQ`, `hadamardFourSigma`, `hadamardFourA`: explicit `4 × 4` orthogonal Hadamard
  example illustrating exact row and column annihilation beyond the selected pivot.
- `randomBlade`, `integral_weightedBladeInner_sq`, `integral_weightedBladeNormSq_eq`,
  `exists_independent_gaussian_blades`: second-moment identities and canonical `Measure.pi`
  witness for independent standard Gaussian blades.

## Source correspondence

Formalizes the leading-coordinate exterior dependence lemma, the idealized random-blade second
moments, the projected-dependence blade inner-product bound, the max-norm residual estimate, the
exact annihilation corollary, and the worked Hadamard example under standard Lean axioms.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_17947

open scoped BigOperators ExteriorAlgebra Matrix Matrix.Norms.Elementwise RealInnerProductSpace
open MeasureTheory ProbabilityTheory

public section

section LeadingProjection

/-- Linear projection from `Fin r → ℝ` onto its first `M` coordinates (`M ≤ r`). -/
@[expose] def leadProj (M r : ℕ) (hM : M ≤ r) : (Fin r → ℝ) →ₗ[ℝ] (Fin M → ℝ) where
  toFun x q := x (Fin.castLE hM q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem leadProj_def (M r : ℕ) (hM : M ≤ r) :
    leadProj M r hM =
      { toFun := fun x q ↦ x (Fin.castLE hM q)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp]
theorem leadProj_apply (M r : ℕ) (hM : M ≤ r) (x : Fin r → ℝ) (q : Fin M) :
    leadProj M r hM x q = x (Fin.castLE hM q) := rfl

/-- If the projections of `x_0, …, x_{s-1} ∈ ℝ^r` onto the first `M` coordinates are linearly
dependent, then every Plücker coordinate `det X(K, :)` supported in `{0, …, M - 1}` vanishes. -/
theorem plucker_eq_zero_of_not_linearIndependent_leadProj {r s M : ℕ} (hM : M ≤ r)
    (x : Fin s → Fin r → ℝ)
    (hdep : ¬ LinearIndependent ℝ (fun a ↦ leadProj M r hM (x a)))
    (K : Set.powersetCard (Fin r) s) (hK : ∀ q ∈ K.1, q.1 < M) :
    TauCeti.plucker x K = 0 := by
  let e : Fin s ↪o Fin r := Set.powersetCard.ofFinEmbEquiv.symm K
  have heq : (Finset.univ.map e.toEmbedding) = K.1 :=
    congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply K)
  have he_lt : ∀ j : Fin s, (e j).1 < M := fun j ↦
    hK (e j) (heq ▸ Finset.mem_map_of_mem e.toEmbedding (Finset.mem_univ j))
  let f : Fin s → Fin M := fun j ↦ ⟨(e j).1, he_lt j⟩
  let π : (Fin M → ℝ) →ₗ[ℝ] (Fin s → ℝ) :=
    { toFun := fun y j ↦ y (f j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let B : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j ↦ x i (e j)
  have hB_row : (fun i ↦ B i) = π ∘ (fun a ↦ leadProj M r hM (x a)) := by
    ext i j
    simp [B, π, leadProj_apply, f]
  have hB_dep : ¬ LinearIndependent ℝ (fun i ↦ B i) := by
    intro hli
    rw [hB_row] at hli
    exact hdep (hli.of_comp π)
  rw [TauCeti.plucker_apply]
  exact Matrix.det_eq_zero_of_not_linearIndependent_rows hB_dep

/-- Equivalently, every exterior basis coordinate of `x_0 ∧ ⋯ ∧ x_{s-1}` supported in the first
`M` directions vanishes when the leading `M`-coordinate projections are linearly dependent. -/
theorem repr_ιMulti_eq_zero_of_not_linearIndependent_leadProj {r s M : ℕ} (hM : M ≤ r)
    (x : Fin s → Fin r → ℝ)
    (hdep : ¬ LinearIndependent ℝ (fun a ↦ leadProj M r hM (x a)))
    (K : Set.powersetCard (Fin r) s) (hK : ∀ q ∈ K.1, q.1 < M) :
    (stdExteriorBasis r s).repr (_root_.exteriorPower.ιMulti ℝ s x) K = 0 := by
  rw [stdExteriorBasis_def, ← TauCeti.plucker_eq_repr_ιMulti x K]
  exact plucker_eq_zero_of_not_linearIndependent_leadProj hM x hdep K hK

/-- When the leading `M`-coordinate projections of `x_0, …, x_{s-1}` are linearly dependent,
the squared weighted blade norm restricts to `s`-subsets meeting `{M, …, r - 1}`. -/
theorem weightedBladeNormSq_ιMulti_eq_sum_filter_not {r s M : ℕ} (σ : Fin r → ℝ)
    (hM : M ≤ r) (x : Fin s → Fin r → ℝ)
    (hdep : ¬ LinearIndependent ℝ (fun a ↦ leadProj M r hM (x a))) :
    weightedBladeNormSq σ s (_root_.exteriorPower.ιMulti ℝ s x) =
      ∑ K : Set.powersetCard (Fin r) s with ¬ (∀ q ∈ K.1, q.1 < M),
        (∏ q ∈ K.1, σ q) * TauCeti.plucker x K ^ 2 := by
  rw [weightedBladeNormSq_ιMulti_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  by_cases hK : ∀ q ∈ K.1, q.1 < M
  · rw [plucker_eq_zero_of_not_linearIndependent_leadProj hM x hdep K hK]
    simp
  · simp [hK]

end LeadingProjection

section SpectralBounds

/-- Zero-based extended singular values `σ_q` for `q < r`, padded by `0` for `q ≥ r`. -/
@[expose] def extSingVal {r : ℕ} (σ : Fin r → ℝ) (q : ℕ) : ℝ :=
  if h : q < r then σ ⟨q, h⟩ else 0

theorem extSingVal_def {r : ℕ} (σ : Fin r → ℝ) (q : ℕ) :
    extSingVal σ q = if h : q < r then σ ⟨q, h⟩ else 0 := rfl

@[simp]
theorem extSingVal_lt {r : ℕ} (σ : Fin r → ℝ) {q : ℕ} (hq : q < r) :
    extSingVal σ q = σ ⟨q, hq⟩ := by
  rw [extSingVal_def]
  split_ifs
  rfl

@[simp]
theorem extSingVal_ge {r : ℕ} (σ : Fin r → ℝ) {q : ℕ} (hq : r ≤ q) :
    extSingVal σ q = 0 := by
  rw [extSingVal_def]
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr hq)
  · rfl

theorem extSingVal_fin {r : ℕ} (σ : Fin r → ℝ) (q : Fin r) :
    extSingVal σ q.1 = σ q :=
  extSingVal_lt σ q.2

theorem extSingVal_nonneg {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) (q : ℕ) :
    0 ≤ extSingVal σ q := by
  rw [extSingVal_def]
  split_ifs with hq
  · exact hσ ⟨q, hq⟩
  · exact le_rfl

theorem extSingVal_anti {r : ℕ} {σ : Fin r → ℝ} (hσ_nonneg : ∀ q, 0 ≤ σ q)
    (hσ_anti : Antitone σ) : Antitone (extSingVal σ) := by
  intro a b hab
  by_cases hb : b < r
  · have ha : a < r := lt_of_le_of_lt hab hb
    rw [extSingVal_lt σ hb, extSingVal_lt σ ha]
    exact hσ_anti (Fin.mk_le_mk.mpr hab)
  · rw [extSingVal_ge σ (not_lt.mp hb)]
    exact extSingVal_nonneg hσ_nonneg a

private lemma not_linearIndependent_snoc_of_mem_span {V : Type*} [AddCommGroup V]
    [Module ℝ V] {k : ℕ} (f : Fin k → V) {w : V}
    (hw : w ∈ Submodule.span ℝ (Set.range f)) :
    ¬ LinearIndependent ℝ (Fin.snoc (α := fun _ ↦ V) f w) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hw
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨Fin.snoc (α := fun _ ↦ ℝ) c (-1), ?_, Fin.last k, ?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul, hc, add_neg_cancel]
  · simp

private lemma leadProj_snoc {M r k : ℕ} (hM : M ≤ r) (f : Fin k → Fin r → ℝ) (w : Fin r → ℝ) :
    (fun a ↦ leadProj M r hM (Fin.snoc (α := fun _ ↦ Fin r → ℝ) f w a)) =
      Fin.snoc (α := fun _ ↦ Fin M → ℝ) (fun a ↦ leadProj M r hM (f a)) (leadProj M r hM w) := by
  ext a
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp

private lemma not_linearIndependent_leadProj_of_lt {r s M : ℕ} (hM : M ≤ r) (hMs : M < s)
    (x : Fin s → Fin r → ℝ) :
    ¬ LinearIndependent ℝ (fun a ↦ leadProj M r hM (x a)) := by
  intro hli
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_pi] at hcard
  omega

private lemma weightedBladeNormSq_ιMulti_snoc_le_extSingVal {r k M : ℕ}
    {σ : Fin r → ℝ} (hσ_nonneg : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ)
    (hσ_le : ∀ q, σ q ≤ 1) (hM : M ≤ r) (x : Fin (k + 1) → Fin r → ℝ)
    (hx_norm : ∀ a, ∑ q : Fin r, x a q ^ 2 ≤ 1)
    (hdep : ¬ LinearIndependent ℝ (fun a ↦ leadProj M r hM (x a))) :
    weightedBladeNormSq σ (k + 1) (_root_.exteriorPower.ιMulti ℝ (k + 1) x) ≤
      extSingVal σ M := by
  rw [weightedBladeNormSq_ιMulti_eq_sum]
  have hterm : ∀ K : Set.powersetCard (Fin r) (k + 1),
      (∏ q ∈ K.1, σ q) * TauCeti.plucker x K ^ 2 ≤
        extSingVal σ M * TauCeti.plucker x K ^ 2 := by
    intro K
    by_cases hK : ∀ q ∈ K.1, q.1 < M
    · rw [plucker_eq_zero_of_not_linearIndependent_leadProj hM x hdep K hK]
      simp
    · push Not at hK
      obtain ⟨q₀, hq₀_mem, hq₀_ge⟩ := hK
      have hMr : M < r := lt_of_le_of_lt hq₀_ge q₀.2
      have hprod_le : ∏ q ∈ K.1, σ q ≤ extSingVal σ M := by
        rw [← Finset.mul_prod_erase K.1 σ hq₀_mem, extSingVal_lt σ hMr]
        have h_erase_le : ∏ q ∈ K.1.erase q₀, σ q ≤ 1 :=
          Finset.prod_le_one₀ (fun q _ ↦ hσ_nonneg q) (fun q _ ↦ hσ_le q)
        calc
          σ q₀ * ∏ q ∈ K.1.erase q₀, σ q ≤ σ q₀ * 1 :=
            mul_le_mul_of_nonneg_left h_erase_le (hσ_nonneg q₀)
          _ = σ q₀ := mul_one _
          _ ≤ σ ⟨M, hMr⟩ := hσ_anti (Fin.mk_le_mk.mpr hq₀_ge)
      exact mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
  calc
    ∑ K : Set.powersetCard (Fin r) (k + 1), (∏ q ∈ K.1, σ q) * TauCeti.plucker x K ^ 2
        ≤ ∑ K : Set.powersetCard (Fin r) (k + 1),
            extSingVal σ M * TauCeti.plucker x K ^ 2 :=
          Finset.sum_le_sum fun K _ ↦ hterm K
    _ = extSingVal σ M * ∑ K : Set.powersetCard (Fin r) (k + 1), TauCeti.plucker x K ^ 2 := by
          rw [← Finset.mul_sum]
    _ ≤ extSingVal σ M * ∏ a : Fin (k + 1), ∑ q : Fin r, x a q ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_plucker_sq_le_prod x) (extSingVal_nonneg hσ_nonneg M)
    _ ≤ extSingVal σ M * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (extSingVal_nonneg hσ_nonneg M)
          exact Finset.prod_le_one₀
            (fun a _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _)
            (fun a _ ↦ hx_norm a)
    _ = extSingVal σ M := mul_one _

private lemma abs_weightedBladeInner_le_sqrt_mul_of_not_linearIndependent
    {n m r k M₁ M₂ : ℕ} {σ : Fin r → ℝ}
    (hσ_nonneg : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ) (hσ_le : ∀ q, σ q ≤ 1)
    {u : Fin n → Fin r → ℝ} {v : Fin m → Fin r → ℝ}
    {I : Fin k → Fin n} {J : Fin k → Fin m} {ℓ : Fin n} {p : Fin m}
    (huℓ : ∑ q, u ℓ q ^ 2 ≤ 1) (huI : ∀ a, ∑ q, u (I a) q ^ 2 ≤ 1)
    (hvp : ∑ q, v p q ^ 2 ≤ 1) (hvJ : ∀ b, ∑ q, v (J b) q ^ 2 ≤ 1)
    (hM₁ : M₁ ≤ r) (hM₂ : M₂ ≤ r)
    (hdep₁ : ¬ LinearIndependent ℝ
      (fun a ↦ leadProj M₁ r hM₁ (Fin.snoc (α := fun _ ↦ Fin r → ℝ) (u ∘ I) (u ℓ) a)))
    (hdep₂ : ¬ LinearIndependent ℝ
      (fun b ↦ leadProj M₂ r hM₂ (Fin.snoc (α := fun _ ↦ Fin r → ℝ) (v ∘ J) (v p) b))) :
    |weightedBladeInner σ (k + 1)
        (_root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (u ∘ I) (u ℓ)))
        (_root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (v ∘ J) (v p)))| ≤
      Real.sqrt (extSingVal σ M₁ * extSingVal σ M₂) := by
  let x : Fin (k + 1) → Fin r → ℝ := Fin.snoc (u ∘ I) (u ℓ)
  let y : Fin (k + 1) → Fin r → ℝ := Fin.snoc (v ∘ J) (v p)
  have hx_norm : ∀ a, ∑ q : Fin r, x a q ^ 2 ≤ 1 := by
    intro a
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · simp [x, huℓ]
    · simp [x, huI i]
  have hy_norm : ∀ b, ∑ q : Fin r, y b q ^ 2 ≤ 1 := by
    intro b
    refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · simp [y, hvp]
    · simp [y, hvJ j]
  have hnx : weightedBladeNorm σ (k + 1) (_root_.exteriorPower.ιMulti ℝ (k + 1) x) ≤
      Real.sqrt (extSingVal σ M₁) :=
    Real.sqrt_le_sqrt
      (weightedBladeNormSq_ιMulti_snoc_le_extSingVal hσ_nonneg hσ_anti hσ_le hM₁ x hx_norm hdep₁)
  have hny : weightedBladeNorm σ (k + 1) (_root_.exteriorPower.ιMulti ℝ (k + 1) y) ≤
      Real.sqrt (extSingVal σ M₂) :=
    Real.sqrt_le_sqrt
      (weightedBladeNormSq_ιMulti_snoc_le_extSingVal hσ_nonneg hσ_anti hσ_le hM₂ y hy_norm hdep₂)
  have hcs := abs_weightedBladeInner_le hσ_nonneg (k + 1)
    (_root_.exteriorPower.ιMulti ℝ (k + 1) x) (_root_.exteriorPower.ιMulti ℝ (k + 1) y)
  calc
    |weightedBladeInner σ (k + 1)
        (_root_.exteriorPower.ιMulti ℝ (k + 1) x)
        (_root_.exteriorPower.ιMulti ℝ (k + 1) y)|
        ≤ weightedBladeNorm σ (k + 1) (_root_.exteriorPower.ιMulti ℝ (k + 1) x) *
            weightedBladeNorm σ (k + 1) (_root_.exteriorPower.ιMulti ℝ (k + 1) y) := hcs
    _ ≤ Real.sqrt (extSingVal σ M₁) * Real.sqrt (extSingVal σ M₂) :=
          mul_le_mul hnx hny (weightedBladeNorm_nonneg _ _ _)
            (Real.sqrt_nonneg _)
    _ = Real.sqrt (extSingVal σ M₁ * extSingVal σ M₂) :=
          (Real.sqrt_mul (extSingVal_nonneg hσ_nonneg M₁) _).symm

/-- Projected-dependence bound for the weighted inner product of `(k + 1)`-blades: when the
leading `M₁` coordinates of `u_ℓ` lie in the span of the leading `M₁` coordinates of
`u_{i_0}, …, u_{i_{k-1}}` and similarly for `v_p` in `M₂` coordinates,
`|⟨u_I ∧ u_ℓ, v_J ∧ v_p⟩_σ| ≤ √(extSingVal σ M₁ * extSingVal σ M₂)`. -/
theorem abs_weightedBladeInner_le_sqrt_mul {n m r k M₁ M₂ : ℕ} {σ : Fin r → ℝ}
    (hσ_nonneg : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ) (hσ_le : ∀ q, σ q ≤ 1)
    {u : Fin n → Fin r → ℝ} {v : Fin m → Fin r → ℝ}
    {I : Fin k → Fin n} {J : Fin k → Fin m} {ℓ : Fin n} {p : Fin m}
    (huℓ : ∑ q, u ℓ q ^ 2 ≤ 1) (huI : ∀ a, ∑ q, u (I a) q ^ 2 ≤ 1)
    (hvp : ∑ q, v p q ^ 2 ≤ 1) (hvJ : ∀ b, ∑ q, v (J b) q ^ 2 ≤ 1)
    (hM₁ : M₁ ≤ r) (hM₂ : M₂ ≤ r)
    (hspan₁ : leadProj M₁ r hM₁ (u ℓ) ∈
      Submodule.span ℝ (Set.range (fun a ↦ leadProj M₁ r hM₁ (u (I a)))))
    (hspan₂ : leadProj M₂ r hM₂ (v p) ∈
      Submodule.span ℝ (Set.range (fun b ↦ leadProj M₂ r hM₂ (v (J b))))) :
    |weightedBladeInner σ (k + 1)
        (_root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (u ∘ I) (u ℓ)))
        (_root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (v ∘ J) (v p)))| ≤
      Real.sqrt (extSingVal σ M₁ * extSingVal σ M₂) := by
  have hdep₁ : ¬ LinearIndependent ℝ
      (fun a ↦ leadProj M₁ r hM₁ (Fin.snoc (α := fun _ ↦ Fin r → ℝ) (u ∘ I) (u ℓ) a)) := by
    rw [leadProj_snoc]
    exact not_linearIndependent_snoc_of_mem_span _ hspan₁
  have hdep₂ : ¬ LinearIndependent ℝ
      (fun b ↦ leadProj M₂ r hM₂ (Fin.snoc (α := fun _ ↦ Fin r → ℝ) (v ∘ J) (v p) b)) := by
    rw [leadProj_snoc]
    exact not_linearIndependent_snoc_of_mem_span _ hspan₂
  exact abs_weightedBladeInner_le_sqrt_mul_of_not_linearIndependent
    hσ_nonneg hσ_anti hσ_le huℓ huI hvp hvJ hM₁ hM₂ hdep₁ hdep₂

/-- Variant of `abs_weightedBladeInner_le_sqrt_mul` normalized by `σ_0 = 1`. -/
theorem abs_weightedBladeInner_le_sqrt_mul_of_first_eq_one {n m r k M₁ M₂ : ℕ} {σ : Fin r → ℝ}
    (hr : 0 < r) (hσ_nonneg : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ)
    (hσ0 : σ ⟨0, hr⟩ = 1)
    {u : Fin n → Fin r → ℝ} {v : Fin m → Fin r → ℝ}
    {I : Fin k → Fin n} {J : Fin k → Fin m} {ℓ : Fin n} {p : Fin m}
    (huℓ : ∑ q, u ℓ q ^ 2 ≤ 1) (huI : ∀ a, ∑ q, u (I a) q ^ 2 ≤ 1)
    (hvp : ∑ q, v p q ^ 2 ≤ 1) (hvJ : ∀ b, ∑ q, v (J b) q ^ 2 ≤ 1)
    (hM₁ : M₁ ≤ r) (hM₂ : M₂ ≤ r)
    (hspan₁ : leadProj M₁ r hM₁ (u ℓ) ∈
      Submodule.span ℝ (Set.range (fun a ↦ leadProj M₁ r hM₁ (u (I a)))))
    (hspan₂ : leadProj M₂ r hM₂ (v p) ∈
      Submodule.span ℝ (Set.range (fun b ↦ leadProj M₂ r hM₂ (v (J b))))) :
    |weightedBladeInner σ (k + 1)
        (_root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (u ∘ I) (u ℓ)))
        (_root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (v ∘ J) (v p)))| ≤
      Real.sqrt (extSingVal σ M₁ * extSingVal σ M₂) := by
  have hσ_le : ∀ q : Fin r, σ q ≤ 1 := fun q ↦
    (hσ_anti (Fin.mk_le_mk.mpr (Nat.zero_le q.1))).trans_eq hσ0
  exact abs_weightedBladeInner_le_sqrt_mul hσ_nonneg hσ_anti hσ_le huℓ huI hvp hvJ
    hM₁ hM₂ hspan₁ hspan₂

/-- Specialization of `abs_weightedBladeInner_le_sqrt_mul` when `M₁ < r` and `M₂ < r`. -/
theorem abs_weightedBladeInner_le_sqrt_mul_lt {n m r k M₁ M₂ : ℕ} {σ : Fin r → ℝ}
    (hσ_nonneg : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ) (hσ_le : ∀ q, σ q ≤ 1)
    {u : Fin n → Fin r → ℝ} {v : Fin m → Fin r → ℝ}
    {I : Fin k → Fin n} {J : Fin k → Fin m} {ℓ : Fin n} {p : Fin m}
    (huℓ : ∑ q, u ℓ q ^ 2 ≤ 1) (huI : ∀ a, ∑ q, u (I a) q ^ 2 ≤ 1)
    (hvp : ∑ q, v p q ^ 2 ≤ 1) (hvJ : ∀ b, ∑ q, v (J b) q ^ 2 ≤ 1)
    (hM₁ : M₁ < r) (hM₂ : M₂ < r)
    (hspan₁ : leadProj M₁ r hM₁.le (u ℓ) ∈
      Submodule.span ℝ (Set.range (fun a ↦ leadProj M₁ r hM₁.le (u (I a)))))
    (hspan₂ : leadProj M₂ r hM₂.le (v p) ∈
      Submodule.span ℝ (Set.range (fun b ↦ leadProj M₂ r hM₂.le (v (J b))))) :
    |weightedBladeInner σ (k + 1)
        (_root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (u ∘ I) (u ℓ)))
        (_root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (v ∘ J) (v p)))| ≤
      Real.sqrt (σ ⟨M₁, hM₁⟩ * σ ⟨M₂, hM₂⟩) := by
  have h := abs_weightedBladeInner_le_sqrt_mul hσ_nonneg hσ_anti hσ_le huℓ huI hvp hvJ
    hM₁.le hM₂.le hspan₁ hspan₂
  simpa [extSingVal_lt σ hM₁, extSingVal_lt σ hM₂] using h

/-- If a `k × k` submatrix of `A_{ij} = ⟨u_i, v_j⟩_σ` is nonsingular (`u_i, v_j ∈ ℝ^r`), then
`k ≤ r`. -/
theorem card_le_of_isUnit_submatrix_weightedInner {n m r k : ℕ}
    (σ : Fin r → ℝ) (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det) :
    k ≤ r := by
  by_contra hk
  have hrk : r < k := lt_of_not_ge hk
  have hdep : ¬ LinearIndependent ℝ (fun a ↦ u (I a)) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_pi] at hcard
    omega
  obtain ⟨g, hg_sum, a₀, ha₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hvec : Matrix.vecMul g (A.submatrix I J) = 0 := by
    ext b
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, hA, Pi.zero_apply]
    have hlin : (∑ a : Fin k, g a * weightedInner σ (u (I a)) (v (J b))) =
        weightedInner σ (∑ a : Fin k, g a • u (I a)) (v (J b)) := by
      rw [weightedInner_def]
      simp_rw [weightedInner_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hlin, hg_sum, weightedInner_zero_left]
  have hdet0 : (A.submatrix I J).det = 0 :=
    Matrix.exists_vecMul_eq_zero_iff.mp ⟨g, fun h ↦ ha₀ (congrFun h a₀), hvec⟩
  exact hS.ne_zero hdet0

/-- Entrywise max-norm bound for the CUR residual: if `S = A(I, J)` is a nonsingular `k × k`
pivot block of `A_{ij} = ⟨u_i, v_j⟩_σ` with `‖u_i‖_2, ‖v_j‖_2 ≤ 1` and `0 ≤ σ_q ≤ 1`
nonincreasing, then `‖A - A(:, J) S⁻¹ A(I, :)‖_max ≤ extSingVal σ k / |det S|`. -/
theorem norm_curResidual_le_div_abs_det {n m r k : ℕ}
    (σ : Fin r → ℝ) (hσ_nonneg : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ)
    (hσ_le : ∀ q, σ q ≤ 1)
    (u : Fin n → Fin r → ℝ) (hu : ∀ i, ∑ q, u i q ^ 2 ≤ 1)
    (v : Fin m → Fin r → ℝ) (hv : ∀ j, ∑ q, v j q ^ 2 ≤ 1)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det) :
    ‖curResidual A I J‖ ≤ extSingVal σ k / |(A.submatrix I J).det| := by
  have hk_le : k ≤ r := card_le_of_isUnit_submatrix_weightedInner σ u v A hA I J hS
  have hr_nn : 0 ≤ extSingVal σ k / |(A.submatrix I J).det| :=
    div_nonneg (extSingVal_nonneg hσ_nonneg k) (abs_nonneg _)
  refine (Matrix.norm_le_iff hr_nn).mpr fun ℓ p ↦ ?_
  rw [Real.norm_eq_abs, curResidual_eq_weightedBladeInner_div_det σ u v A hA I J hS ℓ p, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  have hdep₁ : ¬ LinearIndependent ℝ
      (fun a ↦ leadProj k r hk_le (Fin.snoc (α := fun _ ↦ Fin r → ℝ) (u ∘ I) (u ℓ) a)) :=
    not_linearIndependent_leadProj_of_lt hk_le (Nat.lt_succ_self k) _
  have hdep₂ : ¬ LinearIndependent ℝ
      (fun b ↦ leadProj k r hk_le (Fin.snoc (α := fun _ ↦ Fin r → ℝ) (v ∘ J) (v p) b)) :=
    not_linearIndependent_leadProj_of_lt hk_le (Nat.lt_succ_self k) _
  have hbound := abs_weightedBladeInner_le_sqrt_mul_of_not_linearIndependent
    hσ_nonneg hσ_anti hσ_le (hu ℓ) (fun a ↦ hu (I a)) (hv p) (fun b ↦ hv (J b))
    hk_le hk_le hdep₁ hdep₂
  rwa [Real.sqrt_mul_self (extSingVal_nonneg hσ_nonneg k)] at hbound

/-- Variant of `norm_curResidual_le_div_abs_det` normalized by `σ_0 = 1`. -/
theorem norm_curResidual_le_div_abs_det_of_first_eq_one {n m r k : ℕ}
    (σ : Fin r → ℝ) (hr : 0 < r) (hσ_nonneg : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ)
    (hσ0 : σ ⟨0, hr⟩ = 1)
    (u : Fin n → Fin r → ℝ) (hu : ∀ i, ∑ q, u i q ^ 2 ≤ 1)
    (v : Fin m → Fin r → ℝ) (hv : ∀ j, ∑ q, v j q ^ 2 ≤ 1)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det) :
    ‖curResidual A I J‖ ≤ extSingVal σ k / |(A.submatrix I J).det| := by
  have hσ_le : ∀ q : Fin r, σ q ≤ 1 := fun q ↦
    (hσ_anti (Fin.mk_le_mk.mpr (Nat.zero_le q.1))).trans_eq hσ0
  exact norm_curResidual_le_div_abs_det σ hσ_nonneg hσ_anti hσ_le u hu v hv A hA I J hS

/-- Specialization of `norm_curResidual_le_div_abs_det` when `k < r`. -/
theorem norm_curResidual_le_div_abs_det_lt {n m r k : ℕ}
    (σ : Fin r → ℝ) (hσ_nonneg : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ)
    (hσ_le : ∀ q, σ q ≤ 1)
    (u : Fin n → Fin r → ℝ) (hu : ∀ i, ∑ q, u i q ^ 2 ≤ 1)
    (v : Fin m → Fin r → ℝ) (hv : ∀ j, ∑ q, v j q ^ 2 ≤ 1)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det)
    (hk : k < r) :
    ‖curResidual A I J‖ ≤ σ ⟨k, hk⟩ / |(A.submatrix I J).det| := by
  simpa [extSingVal_lt σ hk] using
    norm_curResidual_le_div_abs_det σ hσ_nonneg hσ_anti hσ_le u hu v hv A hA I J hS

/-- Specialization of `norm_curResidual_le_div_abs_det_of_first_eq_one` when `k < r`. -/
theorem norm_curResidual_le_div_abs_det_lt_of_first_eq_one {n m r k : ℕ}
    (σ : Fin r → ℝ) (hr : 0 < r) (hσ_nonneg : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ)
    (hσ0 : σ ⟨0, hr⟩ = 1)
    (u : Fin n → Fin r → ℝ) (hu : ∀ i, ∑ q, u i q ^ 2 ≤ 1)
    (v : Fin m → Fin r → ℝ) (hv : ∀ j, ∑ q, v j q ^ 2 ≤ 1)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det)
    (hk : k < r) :
    ‖curResidual A I J‖ ≤ σ ⟨k, hk⟩ / |(A.submatrix I J).det| := by
  simpa [extSingVal_lt σ hk] using
    norm_curResidual_le_div_abs_det_of_first_eq_one σ hr hσ_nonneg hσ_anti hσ0
      u hu v hv A hA I J hS

private lemma weightedBladeInner_ιMulti_eq_zero_of_not_linearIndependent_left
    {r s M : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ)
    (hM : M ≤ r) (hσM : extSingVal σ M = 0)
    (x y : Fin s → Fin r → ℝ)
    (hdep : ¬ LinearIndependent ℝ (fun a ↦ leadProj M r hM (x a))) :
    weightedBladeInner σ s
        (_root_.exteriorPower.ιMulti ℝ s x) (_root_.exteriorPower.ιMulti ℝ s y) = 0 := by
  rw [weightedBladeInner_ιMulti_eq_sum]
  refine Finset.sum_eq_zero fun K _ ↦ ?_
  by_cases hK : ∀ q ∈ K.1, q.1 < M
  · rw [plucker_eq_zero_of_not_linearIndependent_leadProj hM x hdep K hK, mul_zero, zero_mul]
  · push Not at hK
    obtain ⟨q₀, hq₀_mem, hq₀_ge⟩ := hK
    have hMr : M < r := lt_of_le_of_lt hq₀_ge q₀.2
    have hσq₀ : σ q₀ = 0 := by
      have hle : σ q₀ ≤ 0 := by
        calc
          σ q₀ ≤ σ ⟨M, hMr⟩ := hσ_anti (Fin.mk_le_mk.mpr hq₀_ge)
          _ = extSingVal σ M := (extSingVal_lt σ hMr).symm
          _ = 0 := hσM
      exact le_antisymm hle (hσ q₀)
    rw [Finset.prod_eq_zero hq₀_mem hσq₀, zero_mul, zero_mul]

/-- Exact row annihilation criterion: if `S = A(I, J)` is nonsingular, `extSingVal σ M = 0`, and
`P_M u_ℓ ∈ span{P_M u_{i_0}, …, P_M u_{i_{k-1}}}`, then the entire `ℓ`-th row of the CUR
residual vanishes. -/
theorem curResidual_apply_eq_zero_of_leadProj_mem_span {n m r k M : ℕ}
    (σ : Fin r → ℝ) (hσ : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det)
    (hM : M ≤ r) (hσM : extSingVal σ M = 0) (ℓ : Fin n)
    (hspan : leadProj M r hM (u ℓ) ∈
      Submodule.span ℝ (Set.range (fun a ↦ leadProj M r hM (u (I a)))))
    (p : Fin m) :
    curResidual A I J ℓ p = 0 := by
  rw [curResidual_eq_weightedBladeInner_div_det σ u v A hA I J hS ℓ p]
  have hdep : ¬ LinearIndependent ℝ
      (fun a ↦ leadProj M r hM (Fin.snoc (α := fun _ ↦ Fin r → ℝ) (u ∘ I) (u ℓ) a)) := by
    rw [leadProj_snoc]
    exact not_linearIndependent_snoc_of_mem_span _ hspan
  rw [weightedBladeInner_ιMulti_eq_zero_of_not_linearIndependent_left hσ hσ_anti hM hσM _ _ hdep,
    zero_div]

/-- Specialization of `curResidual_apply_eq_zero_of_leadProj_mem_span` when `M < r`. -/
theorem curResidual_apply_eq_zero_of_leadProj_mem_span_lt {n m r k M : ℕ}
    (σ : Fin r → ℝ) (hσ : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det)
    (hM : M < r) (hσM : σ ⟨M, hM⟩ = 0) (ℓ : Fin n)
    (hspan : leadProj M r hM.le (u ℓ) ∈
      Submodule.span ℝ (Set.range (fun a ↦ leadProj M r hM.le (u (I a)))))
    (p : Fin m) :
    curResidual A I J ℓ p = 0 :=
  curResidual_apply_eq_zero_of_leadProj_mem_span σ hσ hσ_anti u v A hA I J hS hM.le
    ((extSingVal_lt σ hM).trans hσM) ℓ hspan p

/-- Exact column annihilation criterion: if `S = A(I, J)` is nonsingular, `extSingVal σ M = 0`,
and `P_M v_p ∈ span{P_M v_{j_0}, …, P_M v_{j_{k-1}}}`, then the entire `p`-th column of the CUR
residual vanishes. -/
theorem curResidual_apply_eq_zero_of_right_leadProj_mem_span {n m r k M : ℕ}
    (σ : Fin r → ℝ) (hσ : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det)
    (hM : M ≤ r) (hσM : extSingVal σ M = 0) (p : Fin m)
    (hspan : leadProj M r hM (v p) ∈
      Submodule.span ℝ (Set.range (fun b ↦ leadProj M r hM (v (J b)))))
    (ℓ : Fin n) :
    curResidual A I J ℓ p = 0 := by
  rw [curResidual_eq_weightedBladeInner_div_det σ u v A hA I J hS ℓ p, weightedBladeInner_comm]
  have hdep : ¬ LinearIndependent ℝ
      (fun b ↦ leadProj M r hM (Fin.snoc (α := fun _ ↦ Fin r → ℝ) (v ∘ J) (v p) b)) := by
    rw [leadProj_snoc]
    exact not_linearIndependent_snoc_of_mem_span _ hspan
  rw [weightedBladeInner_ιMulti_eq_zero_of_not_linearIndependent_left hσ hσ_anti hM hσM _ _ hdep,
    zero_div]

/-- Specialization of `curResidual_apply_eq_zero_of_right_leadProj_mem_span` when `M < r`. -/
theorem curResidual_apply_eq_zero_of_right_leadProj_mem_span_lt {n m r k M : ℕ}
    (σ : Fin r → ℝ) (hσ : ∀ q, 0 ≤ σ q) (hσ_anti : Antitone σ)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det)
    (hM : M < r) (hσM : σ ⟨M, hM⟩ = 0) (p : Fin m)
    (hspan : leadProj M r hM.le (v p) ∈
      Submodule.span ℝ (Set.range (fun b ↦ leadProj M r hM.le (v (J b)))))
    (ℓ : Fin n) :
    curResidual A I J ℓ p = 0 :=
  curResidual_apply_eq_zero_of_right_leadProj_mem_span σ hσ hσ_anti u v A hA I J hS hM.le
    ((extSingVal_lt σ hM).trans hσM) p hspan ℓ

end SpectralBounds

section HadamardExample

/-- Normalized `4 × 4` orthogonal Hadamard matrix for the worked rank-one annihilation
example. -/
@[expose] noncomputable def hadamardFourQ : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

/-- Singular values `(1, 1/2, 0, 0)` of the `4 × 4` worked Hadamard matrix. -/
@[expose] noncomputable def hadamardFourSigma : Fin 4 → ℝ := ![1, 1 / 2, 0, 0]

/-- Worked `4 × 4` rank-two matrix `Q * diag(1, 1/2, 0, 0) * Qᵀ`. -/
@[expose] noncomputable def hadamardFourA : Matrix (Fin 4) (Fin 4) ℝ :=
  hadamardFourQ * Matrix.diagonal hadamardFourSigma * hadamardFourQᵀ

theorem hadamardFourQ_mem_orthogonalGroup :
    hadamardFourQ ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardFourQ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem hadamardFourSigma_nonneg : ∀ q : Fin 4, 0 ≤ hadamardFourSigma q := by
  intro q
  fin_cases q <;> simp [hadamardFourSigma]

theorem hadamardFourSigma_anti : Antitone hadamardFourSigma := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd hab (by decide)
    | (simp [hadamardFourSigma]; done)
    | (simp [hadamardFourSigma]; norm_num)

theorem hadamardFourA_apply (i j : Fin 4) :
    hadamardFourA i j =
      weightedInner hadamardFourSigma (hadamardFourQ i) (hadamardFourQ j) := by
  simp only [hadamardFourA, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    mul_ite, mul_zero, weightedInner_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_eq_single q (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦ (hx h).elim)
    (fun h ↦ (h (Finset.mem_univ q)).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  ring

theorem hadamardFourA_eq_of :
    hadamardFourA =
      (1 / 8 : ℝ) • !![3, 1, 3, 1; 1, 3, 1, 3; 3, 1, 3, 1; 1, 3, 1, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardFourA_apply, hadamardFourQ, hadamardFourSigma, weightedInner_def,
      Fin.sum_univ_four] <;> norm_num

theorem hadamardFourA_submatrix_det :
    (hadamardFourA.submatrix ![0] ![2]).det = 3 / 8 := by
  rw [Matrix.det_unique]
  simp [hadamardFourA_eq_of]
  norm_num

theorem hadamardFourA_submatrix_isUnit :
    IsUnit (hadamardFourA.submatrix ![0] ![2]).det := by
  rw [hadamardFourA_submatrix_det]
  exact Ne.isUnit (by norm_num)

theorem curResidual_hadamardFourA_row_two (p : Fin 4) :
    curResidual hadamardFourA ![0] ![2] 2 p = 0 := by
  have hM : (2 : ℕ) ≤ 4 := by omega
  have hproj : leadProj 2 4 hM (hadamardFourQ 2) = leadProj 2 4 hM (hadamardFourQ (![0] 0)) := by
    ext q
    fin_cases q <;> simp [leadProj_apply, hadamardFourQ]
  have hspan : leadProj 2 4 hM (hadamardFourQ 2) ∈
      Submodule.span ℝ (Set.range (fun a ↦ leadProj 2 4 hM (hadamardFourQ (![0] a)))) := by
    rw [hproj]
    exact Submodule.subset_span ⟨0, rfl⟩
  exact curResidual_apply_eq_zero_of_leadProj_mem_span hadamardFourSigma
    hadamardFourSigma_nonneg hadamardFourSigma_anti hadamardFourQ hadamardFourQ
    hadamardFourA hadamardFourA_apply ![0] ![2] hadamardFourA_submatrix_isUnit
    hM (by simp [hadamardFourSigma]) 2 hspan p

theorem curResidual_hadamardFourA_col_zero (ℓ : Fin 4) :
    curResidual hadamardFourA ![0] ![2] ℓ 0 = 0 := by
  have hM : (2 : ℕ) ≤ 4 := by omega
  have hproj : leadProj 2 4 hM (hadamardFourQ 0) = leadProj 2 4 hM (hadamardFourQ (![2] 0)) := by
    ext q
    fin_cases q <;> simp [leadProj_apply, hadamardFourQ]
  have hspan : leadProj 2 4 hM (hadamardFourQ 0) ∈
      Submodule.span ℝ (Set.range (fun b ↦ leadProj 2 4 hM (hadamardFourQ (![2] b)))) := by
    rw [hproj]
    exact Submodule.subset_span ⟨0, rfl⟩
  exact curResidual_apply_eq_zero_of_right_leadProj_mem_span hadamardFourSigma
    hadamardFourSigma_nonneg hadamardFourSigma_anti hadamardFourQ hadamardFourQ
    hadamardFourA hadamardFourA_apply ![0] ![2] hadamardFourA_submatrix_isUnit
    hM (by simp [hadamardFourSigma]) 0 hspan ℓ

private lemma inv_fin_one_eq {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S 0 0 ≠ 0) :
    S⁻¹ = Matrix.of (fun _ _ ↦ (S 0 0)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, hS]

theorem curResidual_hadamardFourA_eq_of :
    curResidual hadamardFourA ![0] ![2] =
      !![0, 0, 0, 0; 0, 1 / 3, 0, 1 / 3; 0, 0, 0, 0; 0, 1 / 3, 0, 1 / 3] := by
  have hS00 : hadamardFourA.submatrix ![0] ![2] 0 0 = 3 / 8 := by
    simp [hadamardFourA_eq_of]
    norm_num
  have hinv : (hadamardFourA.submatrix ![0] ![2])⁻¹ =
      Matrix.of (fun _ _ ↦ (3 / 8 : ℝ)⁻¹) := by
    rw [inv_fin_one_eq (by rw [hS00]; norm_num), hS00]
  ext i j
  rw [curResidual_apply, hinv, Matrix.mul_apply, Fintype.sum_unique]
  rw [Matrix.mul_apply, Fintype.sum_unique]
  fin_cases i <;> fin_cases j <;>
    simp [hadamardFourA_eq_of] <;> norm_num

end HadamardExample

section RandomBlades

/-- Random `s`-blade `∑ K, coord K ω • e_K` in `⋀[ℝ]^s (Fin r → ℝ)` with given standard
exterior basis coordinates. -/
@[expose] noncomputable def randomBlade {Ω : Type*} (r s : ℕ)
    (coord : Set.powersetCard (Fin r) s → Ω → ℝ) (ω : Ω) : ⋀[ℝ]^s (Fin r → ℝ) :=
  ∑ K : Set.powersetCard (Fin r) s, coord K ω • stdExteriorBasis r s K

theorem randomBlade_def {Ω : Type*} (r s : ℕ)
    (coord : Set.powersetCard (Fin r) s → Ω → ℝ) (ω : Ω) :
    randomBlade r s coord ω =
      ∑ K : Set.powersetCard (Fin r) s, coord K ω • stdExteriorBasis r s K := rfl

@[simp]
theorem repr_randomBlade {Ω : Type*} (r s : ℕ)
    (coord : Set.powersetCard (Fin r) s → Ω → ℝ) (ω : Ω)
    (K : Set.powersetCard (Fin r) s) :
    (stdExteriorBasis r s).repr (randomBlade r s coord ω) K = coord K ω := by
  rw [randomBlade, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finset.sum_apply']
  rw [Finset.sum_eq_single K]
  · simp
  · intro K' _ hne
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ K)).elim

private lemma integrable_of_hasLaw_gaussianReal {Ω : Type*} [MeasureSpace Ω]
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) ℙ) :
    Integrable Z ℙ :=
  hZ.integrable_comp ((memLp_id_gaussianReal 1).integrable le_rfl)

private lemma integrable_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasureSpace Ω]
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) ℙ) :
    Integrable (fun ω ↦ Z ω ^ 2) ℙ :=
  hZ.integrable_comp (memLp_id_gaussianReal 2).integrable_sq

private lemma integral_of_hasLaw_gaussianReal {Ω : Type*} [MeasureSpace Ω]
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) ℙ) :
    ∫ ω, Z ω ∂ℙ = 0 := by
  rw [hZ.integral_eq, integral_id_gaussianReal]

private lemma integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasureSpace Ω]
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) ℙ) :
    ∫ ω, Z ω ^ 2 ∂ℙ = 1 := by
  have hcomp : ∫ ω, Z ω ^ 2 ∂ℙ = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) :=
    hZ.integral_comp (measurable_id.pow_const 2).aestronglyMeasurable
  rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal]
  norm_num

private lemma integral_weightedBladeNormSq_of_hasLaw {Ω : Type*} [MeasureSpace Ω]
    {r s : ℕ} (σ : Fin r → ℝ) (Z_coord : Set.powersetCard (Fin r) s → Ω → ℝ)
    (hZ : ∀ K, HasLaw (Z_coord K) (gaussianReal 0 1) ℙ) :
    ∫ ω, weightedBladeNormSq σ s (randomBlade r s Z_coord ω) ∂ℙ =
      ∑ K : Set.powersetCard (Fin r) s, ∏ q ∈ K.1, σ q := by
  have hexp : ∀ ω, weightedBladeNormSq σ s (randomBlade r s Z_coord ω) =
      ∑ K : Set.powersetCard (Fin r) s, (∏ q ∈ K.1, σ q) * Z_coord K ω ^ 2 := by
    intro ω
    rw [weightedBladeNormSq_eq_sum]
    simp only [repr_randomBlade]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun K _ ↦
    (integrable_sq_of_hasLaw_gaussianReal (hZ K)).const_mul _]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [integral_const_mul, integral_sq_of_hasLaw_gaussianReal (hZ K), mul_one]

/-- Second moment of the weighted inner product between two independent standard Gaussian
`s`-blades: `E[⟨X, Y⟩_σ^2] = ∑_{|K|=s} σ_K^2`. -/
theorem integral_weightedBladeInner_sq {Ω : Type*} [MeasureSpace Ω]
    {r s : ℕ} (σ : Fin r → ℝ)
    (X_coord Y_coord : Set.powersetCard (Fin r) s → Ω → ℝ)
    (hX : ∀ K, HasLaw (X_coord K) (gaussianReal 0 1) ℙ)
    (hY : ∀ K, HasLaw (Y_coord K) (gaussianReal 0 1) ℙ)
    (hind : iIndepFun (Sum.elim X_coord Y_coord) ℙ) :
    ∫ ω, weightedBladeInner σ s
        (randomBlade r s X_coord ω) (randomBlade r s Y_coord ω) ^ 2 ∂ℙ =
      ∑ K : Set.powersetCard (Fin r) s, (∏ q ∈ K.1, σ q) ^ 2 := by
  have hW_meas : ∀ i, AEMeasurable (Sum.elim X_coord Y_coord i) ℙ := by
    rintro (K | K)
    · exact (hX K).aemeasurable
    · exact (hY K).aemeasurable
  have hXY_int : ∀ K, Integrable (fun ω ↦ X_coord K ω * Y_coord K ω) ℙ := fun K ↦
    (hind.indepFun (by simp : (Sum.inl K : _ ⊕ _) ≠ Sum.inr K)).integrable_mul
      (integrable_of_hasLaw_gaussianReal (hX K))
      (integrable_of_hasLaw_gaussianReal (hY K))
  have hXY_zero : ∀ K, ∫ ω, X_coord K ω * Y_coord K ω ∂ℙ = 0 := fun K ↦ by
    have hindK : IndepFun (X_coord K) (Y_coord K) ℙ :=
      hind.indepFun (by simp : (Sum.inl K : _ ⊕ _) ≠ Sum.inr K)
    rw [← Pi.mul_def, hindK.integral_mul_eq_mul_integral
      (integrable_of_hasLaw_gaussianReal (hX K)).aestronglyMeasurable
      (integrable_of_hasLaw_gaussianReal (hY K)).aestronglyMeasurable,
      integral_of_hasLaw_gaussianReal (hX K), integral_of_hasLaw_gaussianReal (hY K), mul_zero]
  have hprod_int : ∀ K₁ K₂,
      Integrable (fun ω ↦ (X_coord K₁ ω * Y_coord K₁ ω) * (X_coord K₂ ω * Y_coord K₂ ω)) ℙ := by
    intro K₁ K₂
    by_cases hK : K₁ = K₂
    · subst hK
      have hindK : IndepFun (fun ω ↦ X_coord K₁ ω ^ 2) (fun ω ↦ Y_coord K₁ ω ^ 2) ℙ :=
        (hind.indepFun (by simp : (Sum.inl K₁ : _ ⊕ _) ≠ Sum.inr K₁)).comp
          (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      have heq : (fun ω ↦ (X_coord K₁ ω * Y_coord K₁ ω) * (X_coord K₁ ω * Y_coord K₁ ω)) =
          (fun ω ↦ X_coord K₁ ω ^ 2 * Y_coord K₁ ω ^ 2) := by
        ext ω
        ring
      rw [heq]
      exact hindK.integrable_mul (integrable_sq_of_hasLaw_gaussianReal (hX K₁))
        (integrable_sq_of_hasLaw_gaussianReal (hY K₁))
    · have hind4 : IndepFun
          (fun ω ↦ X_coord K₁ ω * Y_coord K₁ ω)
          (fun ω ↦ X_coord K₂ ω * Y_coord K₂ ω) ℙ :=
        (hind.indepFun_prodMk_prodMk₀ hW_meas
          (Sum.inl K₁) (Sum.inr K₁) (Sum.inl K₂) (Sum.inr K₂)
          (by simp [hK]) (by simp) (by simp) (by simp [hK])).comp
          (continuous_fst.mul continuous_snd).measurable
          (continuous_fst.mul continuous_snd).measurable
      exact hind4.integrable_mul (hXY_int K₁) (hXY_int K₂)
  have hprod_val : ∀ K₁ K₂,
      (∫ ω, (X_coord K₁ ω * Y_coord K₁ ω) * (X_coord K₂ ω * Y_coord K₂ ω) ∂ℙ) =
        if K₁ = K₂ then 1 else 0 := by
    intro K₁ K₂
    by_cases hK : K₁ = K₂
    · subst hK
      simp only [↓reduceIte]
      have hindK : IndepFun (fun ω ↦ X_coord K₁ ω ^ 2) (fun ω ↦ Y_coord K₁ ω ^ 2) ℙ :=
        (hind.indepFun (by simp : (Sum.inl K₁ : _ ⊕ _) ≠ Sum.inr K₁)).comp
          (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      have heq : (fun ω ↦ (X_coord K₁ ω * Y_coord K₁ ω) * (X_coord K₁ ω * Y_coord K₁ ω)) =
          (fun ω ↦ X_coord K₁ ω ^ 2 * Y_coord K₁ ω ^ 2) := by
        ext ω
        ring
      rw [heq, ← Pi.mul_def, hindK.integral_mul_eq_mul_integral
        (integrable_sq_of_hasLaw_gaussianReal (hX K₁)).aestronglyMeasurable
        (integrable_sq_of_hasLaw_gaussianReal (hY K₁)).aestronglyMeasurable,
        integral_sq_of_hasLaw_gaussianReal (hX K₁),
        integral_sq_of_hasLaw_gaussianReal (hY K₁), mul_one]
    · simp only [hK, ↓reduceIte]
      have hind4 : IndepFun
          (fun ω ↦ X_coord K₁ ω * Y_coord K₁ ω)
          (fun ω ↦ X_coord K₂ ω * Y_coord K₂ ω) ℙ :=
        (hind.indepFun_prodMk_prodMk₀ hW_meas
          (Sum.inl K₁) (Sum.inr K₁) (Sum.inl K₂) (Sum.inr K₂)
          (by simp [hK]) (by simp) (by simp) (by simp [hK])).comp
          (continuous_fst.mul continuous_snd).measurable
          (continuous_fst.mul continuous_snd).measurable
      rw [← Pi.mul_def, hind4.integral_mul_eq_mul_integral
        (hXY_int K₁).aestronglyMeasurable (hXY_int K₂).aestronglyMeasurable,
        hXY_zero K₁, hXY_zero K₂, mul_zero]
  have hexpand : ∀ ω,
      weightedBladeInner σ s (randomBlade r s X_coord ω) (randomBlade r s Y_coord ω) ^ 2 =
        ∑ K₁ : Set.powersetCard (Fin r) s, ∑ K₂ : Set.powersetCard (Fin r) s,
          ((∏ q ∈ K₁.1, σ q) * (∏ q ∈ K₂.1, σ q)) *
          ((X_coord K₁ ω * Y_coord K₁ ω) * (X_coord K₂ ω * Y_coord K₂ ω)) := by
    intro ω
    rw [weightedBladeInner_apply, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun K₁ _ ↦ Finset.sum_congr rfl fun K₂ _ ↦ ?_
    simp only [repr_randomBlade]
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun K₁ _ ↦
    integrable_finsetSum _ fun K₂ _ ↦ (hprod_int K₁ K₂).const_mul _]
  refine Finset.sum_congr rfl fun K₁ _ ↦ ?_
  rw [integral_finsetSum _ fun K₂ _ ↦ (hprod_int K₁ K₂).const_mul _]
  refine (Finset.sum_eq_single K₁ (fun K₂ _ hne ↦ ?_) (fun h ↦ (h (Finset.mem_univ K₁)).elim)).trans
    ?_
  · rw [integral_const_mul, hprod_val K₁ K₂, ite_eq_right_iff.mpr (fun h ↦ (hne h.symm).elim),
      mul_zero]
  · rw [integral_const_mul, hprod_val K₁ K₁, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      mul_one, ← sq]

/-- Expected squared weighted norm of an independent standard Gaussian `s`-blade:
`E[‖Z‖_σ^2] = ∑_{|K|=s} σ_K`. -/
theorem integral_weightedBladeNormSq_eq {Ω : Type*} [MeasureSpace Ω]
    {r s : ℕ} (σ : Fin r → ℝ)
    (Z_coord : Set.powersetCard (Fin r) s → Ω → ℝ)
    (hZ : ∀ K, HasLaw (Z_coord K) (gaussianReal 0 1) ℙ) :
    ∫ ω, weightedBladeNormSq σ s (randomBlade r s Z_coord ω) ∂ℙ =
      ∑ K : Set.powersetCard (Fin r) s, ∏ q ∈ K.1, σ q :=
  integral_weightedBladeNormSq_of_hasLaw σ Z_coord hZ

/-- Canonical `Measure.pi` probability space carrying independent standard Gaussian coordinates
for two random `s`-blades in `⋀[ℝ]^s (Fin r → ℝ)`. -/
theorem exists_independent_gaussian_blades (r s : ℕ) :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (X_coord Y_coord : Set.powersetCard (Fin r) s → Ω → ℝ),
      (∀ K, HasLaw (X_coord K) (gaussianReal 0 1) ℙ) ∧
      (∀ K, HasLaw (Y_coord K) (gaussianReal 0 1) ℙ) ∧
      iIndepFun (Sum.elim X_coord Y_coord) ℙ := by
  let ι := Set.powersetCard (Fin r) s ⊕ Set.powersetCard (Fin r) s
  let Ω := ι → ℝ
  let μ : ι → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let mΩ : MeasureSpace Ω := ⟨Measure.pi μ⟩
  have hprob : @IsProbabilityMeasure Ω mΩ.toMeasurableSpace (ℙ : Measure Ω) :=
    Measure.pi.instIsProbabilityMeasure μ
  let X_coord : Set.powersetCard (Fin r) s → Ω → ℝ := fun K ω ↦ ω (Sum.inl K)
  let Y_coord : Set.powersetCard (Fin r) s → Ω → ℝ := fun K ω ↦ ω (Sum.inr K)
  refine ⟨Ω, mΩ, hprob, X_coord, Y_coord, ?_, ?_, ?_⟩
  · intro K
    exact (measurePreserving_eval μ (Sum.inl K)).hasLaw
  · intro K
    exact (measurePreserving_eval μ (Sum.inr K)).hasLaw
  · have heq : Sum.elim X_coord Y_coord = fun (i : ι) (ω : Ω) ↦ id (ω i) := by
      ext i ω
      rcases i with K | K <;> rfl
    rw [heq]
    exact iIndepFun_pi (fun _ ↦ aemeasurable_id)

end RandomBlades

end

end Papers.arxiv_2609_17947
