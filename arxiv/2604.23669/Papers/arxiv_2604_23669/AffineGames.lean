module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Feik, Nicolas Lanzetti, Saverio
   Bolognani, Florian Dörfler, Dario Paccagnan, "Strategically Robust Aggregative Games",
   arXiv:2604.23669 (v1), https://arxiv.org/abs/2604.23669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23669.ConvexDualAttainment
public import Papers.arxiv_2604_23669.FiniteDimDuality

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Aggregative Games with Affine Prices and Box Aggregate Constraints (Example 1 & Appendix D)

This module formalizes Example 1 and Appendix D of *Strategically Robust
Aggregative Games* (`arXiv:2604.23669v1`), instantiating Corollary 1 (`p = 2`, Euclidean norm) on
$E = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ n)$ for aggregative games with affine
prices $p_k(\sigma_k) = \alpha_k \sigma_k + \beta_k$, player cost
$J^i(x^i, \sigma) = \sum_{k=1}^n x_k^i p_k(\sigma_k)$, and box aggregate space
$\mathcal{X}_\sigma = \{\sigma \in \mathbb{R}^n : \sigma_k \in [0, \sigma_{\max}]\}$ encoded by
the $2n$ linear inequality constraints $f_k^{\mathrm{l}}(\sigma) = -\sigma_k \le 0$ and
$f_k^{\mathrm{u}}(\sigma) = \sigma_k - \sigma_{\max} \le 0$.

## Main declarations

- `hadamardProd`, `affinePrice`, `affinePriceCost`, `affinePriceGame`: element-wise product
  $\alpha \odot x^i$, affine prices, and the affine-price aggregative game.
- `boxAggregateSpace`, `boxLowerConstraint`, `boxUpperConstraint`, `boxConstraints`,
  `convexConstraintAggregateSpace_boxConstraints`: box aggregate constraints and exact equivalence
  with `convexConstraintAggregateSpace`.
- `partialCostConjugate_affinePriceGame`, `fenchelConjugate_boxLowerConstraint`,
  `perspectiveConjugateEReal_boxLowerConstraint`, `fenchelConjugate_boxUpperConstraint`,
  `perspectiveConjugateEReal_boxUpperConstraint`: exact conjugates and closed perspectives of
  Appendix D.
- `affineDualObjective`, `affineDualObjectiveReal`, `corollary1DualObjective_boxAffine_eq`:
  explicit dual quadratic objective of Example 1 and exact equivalence with
  `corollary1DualObjective`.
- `affinePriceGame_augmentedCost_le_affineDualObjective`,
  `affinePriceGame_augmentedCost_eq_sInf_affineDualObjective`,
  `exists_nonneg_affineDualObjective_eq_augmentedCost`, `isLeast_affineDualObjective`,
  `isLeast_affineDualObjectiveReal`: weak duality, unconditional strong duality, and exact
  dual attainment (`IsLeast`).
- `affinePriceGame_example_witness`: non-degenerate active witness for $N = 2, n = 2$.

## Source correspondence

- `chapters/2_theory.tex`, `\label{ex:affine}` (Example 1, lines 216–235).
- `chapters/appendix_proofs.tex`, Appendix D (lines 83–87).

## Formalization Notes

None (for $0 < \sigma_{\max}$ and $0 < \lambda^i$, Example 1 inherits Slater attainment from
`ConvexDualAttainment.lean`, and even for $\sigma_{\max} = 0$ or $\lambda^i = 0$ the affine-box
dual attains its minimum directly).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2604_23669

/-! ### 1. Affine-Price Aggregative Games and Box Aggregate Constraints -/

section AffineBoxDefs

variable {n : ℕ}

/-- Element-wise (Hadamard) product $\alpha \odot x$ on `EuclideanSpace ℝ (Fin n)`. -/
def hadamardProd (a b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n ↦ a k * b k

/-- Defining formula for `hadamardProd`. -/
theorem hadamardProd_def (a b : EuclideanSpace ℝ (Fin n)) :
    hadamardProd a b = WithLp.toLp 2 fun k : Fin n ↦ a k * b k := (rfl)

@[simp]
theorem hadamardProd_apply (a b : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    hadamardProd a b k = a k * b k := (rfl)

/-- Scalar affine price function $p_k(\sigma_k) = \alpha_k \sigma_k + \beta_k$. -/
def affinePrice (αk βk s : ℝ) : ℝ := αk * s + βk

/-- Defining formula for `affinePrice`. -/
theorem affinePrice_def (αk βk s : ℝ) : affinePrice αk βk s = αk * s + βk := (rfl)

/-- Player cost $J^i(x^i, \sigma) = \sum_{k=1}^n x_k^i (\alpha_k \sigma_k + \beta_k)$
for an aggregative game with affine prices. -/
def affinePriceCost (α β x_i σ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, x_i k * affinePrice (α k) (β k) (σ k)

/-- Defining formula for `affinePriceCost`. -/
theorem affinePriceCost_def (α β x_i σ : EuclideanSpace ℝ (Fin n)) :
    affinePriceCost α β x_i σ = ∑ k : Fin n, x_i k * (α k * σ k + β k) := (rfl)

/-- Aggregative game $\mathcal{G}$ on `EuclideanSpace ℝ (Fin n)` with affine prices
$p_k(\sigma_k) = \alpha_k \sigma_k + \beta_k$. -/
def affinePriceGame (N : ℕ) (X : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (agg : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) :
    AggregativeGame N (EuclideanSpace ℝ (Fin n)) where
  actionSet := X
  aggregate := agg
  cost := fun _ x_i σ ↦ affinePriceCost α β x_i σ

@[simp]
theorem affinePriceGame_actionSet (N : ℕ) (X : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (agg : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) :
    (affinePriceGame N X agg α β).actionSet = X := (rfl)

@[simp]
theorem affinePriceGame_aggregate (N : ℕ) (X : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (agg : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) :
    (affinePriceGame N X agg α β).aggregate = agg := (rfl)

@[simp]
theorem affinePriceGame_cost (N : ℕ) (X : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (agg : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) (i : Fin N) (x_i σ : EuclideanSpace ℝ (Fin n)) :
    (affinePriceGame N X agg α β).cost i x_i σ = affinePriceCost α β x_i σ := (rfl)

/-- Box aggregate space $\mathcal{X}_\sigma = \{\sigma \in \mathbb{R}^n :
\sigma_k \in [0, \sigma_{\max}]\}$. -/
def boxAggregateSpace (n : ℕ) (σ_max : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {σ : EuclideanSpace ℝ (Fin n) | ∀ k : Fin n, σ k ∈ Set.Icc 0 σ_max}

/-- Defining set-comprehension of `boxAggregateSpace`. -/
theorem boxAggregateSpace_def (n : ℕ) (σ_max : ℝ) :
    boxAggregateSpace n σ_max =
      {σ : EuclideanSpace ℝ (Fin n) | ∀ k : Fin n, σ k ∈ Set.Icc 0 σ_max} := (rfl)

@[simp, grind =]
theorem mem_boxAggregateSpace_iff {σ_max : ℝ} {σ : EuclideanSpace ℝ (Fin n)} :
    σ ∈ boxAggregateSpace n σ_max ↔ ∀ k : Fin n, 0 ≤ σ k ∧ σ k ≤ σ_max := (Iff.rfl)

theorem nonempty_boxAggregateSpace {σ_max : ℝ} (hσ : 0 ≤ σ_max) :
    (boxAggregateSpace n σ_max).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, hσ⟩⟩

theorem isCompact_boxAggregateSpace (n : ℕ) (σ_max : ℝ) :
    IsCompact (boxAggregateSpace n σ_max) := by
  let B : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 σ_max
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have him : (EuclideanSpace.equiv (Fin n) ℝ).symm '' B = boxAggregateSpace n σ_max := by
    ext σ
    simp only [Set.mem_image, B, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_boxAggregateSpace_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ k; exact hx k
    · intro hσ
      exact ⟨WithLp.ofLp σ, fun k ↦ hσ k, rfl⟩
  rw [← him]
  exact hB.image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

theorem convex_boxAggregateSpace (n : ℕ) (σ_max : ℝ) :
    Convex ℝ (boxAggregateSpace n σ_max) := by
  intro x hx y hy a b ha hb hab k
  simp only [mem_boxAggregateSpace_iff] at hx hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  have hsum : a * σ_max + b * σ_max = σ_max := by rw [← add_mul, hab, one_mul]
  exact ⟨add_nonneg (mul_nonneg ha (hx k).1) (mul_nonneg hb (hy k).1), by
    nlinarith [(hx k).2, (hy k).2]⟩

/-- Lower box constraint $f_k^{\mathrm{l}}(\sigma) = -\sigma_k$. -/
def boxLowerConstraint (k : Fin n) (σ : EuclideanSpace ℝ (Fin n)) : ℝ := -σ k

/-- Defining formula for `boxLowerConstraint`. -/
theorem boxLowerConstraint_def (k : Fin n) (σ : EuclideanSpace ℝ (Fin n)) :
    boxLowerConstraint k σ = -σ k := (rfl)

/-- Upper box constraint $f_k^{\mathrm{u}}(\sigma) = \sigma_k - \sigma_{\max}$. -/
def boxUpperConstraint (σ_max : ℝ) (k : Fin n) (σ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  σ k - σ_max

/-- Defining formula for `boxUpperConstraint`. -/
theorem boxUpperConstraint_def (σ_max : ℝ) (k : Fin n) (σ : EuclideanSpace ℝ (Fin n)) :
    boxUpperConstraint σ_max k σ = σ k - σ_max := (rfl)

/-- Combined $2n$ extended-real constraints encoding $\mathcal{X}_\sigma = [0, \sigma_{\max}]^n$:
the first $n$ constraints are $f_k^{\mathrm{l}}(\sigma) = -\sigma_k \le 0$ and the remaining $n$
constraints are $f_k^{\mathrm{u}}(\sigma) = \sigma_k - \sigma_{\max} \le 0$. -/
def boxConstraints (σ_max : ℝ) :
    Fin (n + n) → EuclideanSpace ℝ (Fin n) → EReal :=
  Fin.addCases (fun k σ ↦ (boxLowerConstraint k σ : EReal))
    (fun k σ ↦ (boxUpperConstraint σ_max k σ : EReal))

/-- Defining formula for `boxConstraints`. -/
theorem boxConstraints_def (σ_max : ℝ) :
    boxConstraints σ_max =
      Fin.addCases (fun k (σ : EuclideanSpace ℝ (Fin n)) ↦ (boxLowerConstraint k σ : EReal))
        (fun k (σ : EuclideanSpace ℝ (Fin n)) ↦ (boxUpperConstraint σ_max k σ : EReal)) := (rfl)

@[simp]
theorem boxConstraints_castAdd (σ_max : ℝ) (k : Fin n) :
    boxConstraints σ_max (Fin.castAdd n k) =
      fun σ : EuclideanSpace ℝ (Fin n) ↦ (boxLowerConstraint k σ : EReal) := by
  dsimp only [boxConstraints]
  exact Fin.addCases_left k

theorem boxConstraints_natAdd (σ_max : ℝ) (k : Fin n) :
    boxConstraints σ_max (Fin.natAdd n k) =
      fun σ : EuclideanSpace ℝ (Fin n) ↦ (boxUpperConstraint σ_max k σ : EReal) := by
  dsimp only [boxConstraints]
  exact Fin.addCases_right k

/-- The $2n$ inequalities `boxConstraints σ_max` define `boxAggregateSpace n σ_max`. -/
theorem convexConstraintAggregateSpace_boxConstraints (n : ℕ) (σ_max : ℝ) :
    convexConstraintAggregateSpace (boxConstraints (n := n) σ_max) =
      boxAggregateSpace n σ_max := by
  ext σ
  rw [mem_convexConstraintAggregateSpace_iff, mem_boxAggregateSpace_iff, Fin.forall_fin_add]
  simp only [boxConstraints_castAdd, boxConstraints_natAdd, boxLowerConstraint_def,
    boxUpperConstraint_def, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  constructor
  · rintro ⟨hl, hu⟩ k; exact ⟨by linarith [hl k], by linarith [hu k]⟩
  · intro h; exact ⟨fun k ↦ by linarith [(h k).1], fun k ↦ by linarith [(h k).2]⟩

end AffineBoxDefs

/-! ### 2. Exact Fenchel Conjugates and Closed Perspectives (Appendix D) -/

section AppendixDConjugates

private lemma toDual_apply_eq_sum {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) a) b = ∑ k : Fin n, a k * b k := by
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma toDual_basisFun_apply {n : ℕ} (j : Fin n) (σ : EuclideanSpace ℝ (Fin n)) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.basisFun (Fin n) ℝ j)) σ = σ j := by
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.basisFun_inner]

private lemma sum_smul_toDual_basisFun {n : ℕ} (c : Fin n → ℝ) :
    (∑ j : Fin n, c j • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.basisFun (Fin n) ℝ j)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 c) := by
  ext σ
  simp only [sum_apply, smul_apply, smul_eq_mul, toDual_basisFun_apply]
  rw [toDual_apply_eq_sum]

private lemma boxLowerConstraint_convex {n : ℕ} (j : Fin n) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ |
      (boxLowerConstraint j q.1 : EReal) ≤ q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb _
  simp only [Set.mem_ofPred_eq, boxLowerConstraint_def, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
  nlinarith

private lemma boxLowerConstraint_lsc {n : ℕ} (j : Fin n) :
    LowerSemicontinuous (fun σ : EuclideanSpace ℝ (Fin n) ↦
      (boxLowerConstraint j σ : EReal)) :=
  (continuous_coe_real_ereal.comp
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).neg).lowerSemicontinuous

private lemma boxUpperConstraint_convex {n : ℕ} (σ_max : ℝ) (j : Fin n) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ |
      (boxUpperConstraint σ_max j q.1 : EReal) ≤ q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, boxUpperConstraint_def, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
  have hsum : a * σ_max + b * σ_max = σ_max := by rw [← add_mul, hab, one_mul]
  nlinarith

private lemma boxUpperConstraint_lsc {n : ℕ} (σ_max : ℝ) (j : Fin n) :
    LowerSemicontinuous (fun σ : EuclideanSpace ℝ (Fin n) ↦
      (boxUpperConstraint σ_max j σ : EReal)) :=
  (continuous_coe_real_ereal.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).sub continuous_const)).lowerSemicontinuous

/-- Partial conjugate $(-J^i)^{*,2}(x^i, v)$ for affine prices $p_k(\sigma_k) =
\alpha_k \sigma_k + \beta_k$: equals
$\sum_{k=1}^n \beta_k x_k^i + \iota_{\{-\alpha \odot x^i\}}(v)$, i.e., $\sum_{k=1}^n \beta_k x_k^i$
when $v + \alpha \odot x^i = 0$ and $\top$ otherwise. -/
theorem partialCostConjugate_affinePriceGame {N n : ℕ}
    (X : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (agg : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) (i : Fin N) (x_i : EuclideanSpace ℝ (Fin n))
    (v : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    (affinePriceGame N X agg α β).partialCostConjugate i x_i v =
      ((∑ k : Fin n, β k * x_i k : ℝ) : EReal) +
        TauCeti.erealIndicator
          {-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (hadamardProd α x_i))} v := by
  let E := EuclideanSpace ℝ (Fin n)
  let v₀ : StrongDual ℝ E := -(InnerProductSpace.toDual ℝ E (hadamardProd α x_i))
  rw [AggregativeGame.partialCostConjugate_def]
  by_cases hv : v = v₀
  · rw [TauCeti.erealIndicator_of_mem hv, add_zero]
    subst hv
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun σ ↦ ?_) ?_
    · rw [TauCeti.strongDualPairing_apply, affinePriceGame_cost, affinePriceCost_def]
      dsimp only [v₀]
      rw [neg_apply, toDual_apply_eq_sum, ← EReal.coe_neg, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have hid : -∑ k : Fin n, (hadamardProd α x_i) k * σ k -
          (-(∑ k : Fin n, x_i k * (α k * σ k + β k))) = ∑ k : Fin n, β k * x_i k := by
        rw [sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hadamardProd_apply]; ring
      exact hid.le
    · have h0 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
        (fun σ : E ↦ (-(affinePriceGame N X agg α β).cost i x_i σ : EReal)) 0 v₀
      rw [TauCeti.strongDualPairing_apply, map_zero, affinePriceGame_cost, affinePriceCost_def,
        ← EReal.coe_neg, ← EReal.coe_sub] at h0
      refine le_trans (le_of_eq ?_) h0
      rw [EReal.coe_eq_coe_iff]
      simp [PiLp.zero_apply, mul_comm]
  · rw [TauCeti.erealIndicator_of_notMem hv, EReal.coe_add_top, eq_top_iff]
    refine EReal.ge_of_forall_gt_iff_ge.1 fun M _ ↦ ?_
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : E, (v - v₀) σ₀ ≠ 0 := by
      by_contra! hall; exact hv (sub_eq_zero.1 (ContinuousLinearMap.ext hall))
    let c : ℝ := v σ₀ + ∑ k : Fin n, x_i k * (α k * σ₀ k)
    have hc_eq : c = (v - v₀) σ₀ := by
      dsimp only [c, v₀]
      rw [sub_apply, neg_apply, toDual_apply_eq_sum, sub_neg_eq_add]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by rw [hadamardProd_apply]; ring
    have hc : c ≠ 0 := hc_eq ▸ hσ₀
    let b0 : ℝ := ∑ k : Fin n, x_i k * β k
    let t : ℝ := (M - b0 + 1) / c
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
      (fun σ : E ↦ (-(affinePriceGame N X agg α β).cost i x_i σ : EReal)) (t • σ₀) v
    rw [TauCeti.strongDualPairing_apply, affinePriceGame_cost, affinePriceCost_def,
      ← EReal.coe_neg, ← EReal.coe_sub] at hsub
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
    have hval : v (t • σ₀) - -(∑ k : Fin n, x_i k * (α k * (t • σ₀) k + β k)) =
        t * c + b0 := by
      rw [map_smul, smul_eq_mul, sub_neg_eq_add]
      have hsum : ∑ k : Fin n, x_i k * (α k * (t • σ₀) k + β k) =
          t * (∑ k : Fin n, x_i k * (α k * σ₀ k)) + b0 := by
        simp only [b0, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ by
          change x_i k * (α k * (t * σ₀ k)) = t * (x_i k * (α k * σ₀ k)); ring
      rw [hsum]; dsimp only [c]; ring
    rw [hval, show t * c = M - b0 + 1 by dsimp only [t]; exact div_mul_cancel₀ _ hc]
    linarith

/-- Fenchel conjugate of the lower box constraint $f_j^{\mathrm{l}}(\sigma) = -\sigma_j$:
equals $\iota_{\{-e_j\}}(w)$, i.e., $0$ when $w = -e_j$ and $\top$ otherwise. -/
theorem fenchelConjugate_boxLowerConstraint {n : ℕ} (j : Fin n)
    (w : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing
        (fun σ : EuclideanSpace ℝ (Fin n) ↦ (boxLowerConstraint j σ : EReal)) w =
      TauCeti.erealIndicator
        {-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace.basisFun (Fin n) ℝ j))} w := by
  let E := EuclideanSpace ℝ (Fin n)
  let e_j : E := EuclideanSpace.basisFun (Fin n) ℝ j
  let w₀ : StrongDual ℝ E := -(InnerProductSpace.toDual ℝ E e_j)
  by_cases hw : w = w₀
  · rw [TauCeti.erealIndicator_of_mem hw]; subst hw
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun σ ↦ ?_) ?_
    · rw [TauCeti.strongDualPairing_apply, boxLowerConstraint_def]
      dsimp only [w₀]; rw [neg_apply, toDual_basisFun_apply]
      rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith
    · have h0 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
        (fun σ : E ↦ (boxLowerConstraint j σ : EReal)) 0 w₀
      simpa [boxLowerConstraint_def, PiLp.zero_apply] using h0
  · rw [TauCeti.erealIndicator_of_notMem hw, eq_top_iff]
    refine EReal.ge_of_forall_gt_iff_ge.1 fun M _ ↦ ?_
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : E, (w - w₀) σ₀ ≠ 0 := by
      by_contra! hall; exact hw (sub_eq_zero.1 (ContinuousLinearMap.ext hall))
    have hc : w σ₀ + σ₀ j ≠ 0 := by
      have h := hσ₀
      dsimp only [w₀] at h
      rwa [sub_apply, neg_apply, toDual_basisFun_apply, sub_neg_eq_add] at h
    let t : ℝ := (M + 1) / (w σ₀ + σ₀ j)
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
      (fun σ : E ↦ (boxLowerConstraint j σ : EReal)) (t • σ₀) w
    rw [TauCeti.strongDualPairing_apply, boxLowerConstraint_def, ← EReal.coe_sub] at hsub
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
    rw [map_smul, smul_eq_mul, PiLp.smul_apply, smul_eq_mul]
    have heq : t * w σ₀ - -(t * σ₀ j) = t * (w σ₀ + σ₀ j) := by ring
    rw [heq, div_mul_cancel₀ _ hc]
    linarith

/-- Closed perspective of $(f_j^{\mathrm{l}})^*$ for $\tau \ge 0$: equals
$\iota_{\{-\tau e_j\}}(z)$, i.e., $0$ when $z = -\tau e_j$ and $\top$ otherwise. -/
theorem perspectiveConjugateEReal_boxLowerConstraint {n : ℕ} (j : Fin n)
    {τ : ℝ} (hτ : 0 ≤ τ) (z : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    perspectiveConjugateEReal
        (fun σ : EuclideanSpace ℝ (Fin n) ↦ (boxLowerConstraint j σ : EReal)) τ z =
      TauCeti.erealIndicator
        {-(τ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace.basisFun (Fin n) ℝ j))} z := by
  let E := EuclideanSpace ℝ (Fin n)
  let ejDual := InnerProductSpace.toDual ℝ E (EuclideanSpace.basisFun (Fin n) ℝ j)
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp only [zero_smul, neg_zero]
    by_cases hz : z = 0
    · rw [TauCeti.erealIndicator_of_mem hz, hz]
      exact perspectiveConjugateEReal_zero_zero (TauCeti.isProper_coe _)
        (boxLowerConstraint_convex j) (boxLowerConstraint_lsc j)
    · rw [TauCeti.erealIndicator_of_notMem hz]
      exact perspectiveConjugateEReal_zero_of_ne_zero_coe
        (boxLowerConstraint_convex j) (boxLowerConstraint_lsc j) hz
  · rw [perspectiveConjugateEReal_of_pos _ hτ_pos, fenchelConjugate_boxLowerConstraint j]
    have heqv : (τ⁻¹ • z = -ejDual) ↔ (z = -(τ • ejDual)) := by
      constructor
      · intro h
        have h1 := congrArg (fun u : StrongDual ℝ E ↦ τ • u) h
        rwa [smul_inv_smul₀ hτ_pos.ne', smul_neg] at h1
      · intro h
        rw [h, smul_neg, inv_smul_smul₀ hτ_pos.ne']
    by_cases hz : z = -(τ • ejDual)
    · rw [TauCeti.erealIndicator_of_mem (heqv.2 hz), TauCeti.erealIndicator_of_mem hz, mul_zero]
    · rw [TauCeti.erealIndicator_of_notMem (fun h ↦ hz (heqv.1 h)),
        TauCeti.erealIndicator_of_notMem hz, EReal.coe_mul_top_of_pos hτ_pos]

/-- Fenchel conjugate of the upper box constraint $f_j^{\mathrm{u}}(\sigma) = \sigma_j -
\sigma_{\max}$: equals $\sigma_{\max} + \iota_{\{e_j\}}(w)$, i.e., $\sigma_{\max}$ when
$w = e_j$ and $\top$ otherwise. -/
theorem fenchelConjugate_boxUpperConstraint {n : ℕ} (σ_max : ℝ) (j : Fin n)
    (w : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing
        (fun σ : EuclideanSpace ℝ (Fin n) ↦ (boxUpperConstraint σ_max j σ : EReal)) w =
      (σ_max : EReal) +
        TauCeti.erealIndicator
          {InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace.basisFun (Fin n) ℝ j)} w := by
  let E := EuclideanSpace ℝ (Fin n)
  let e_j : E := EuclideanSpace.basisFun (Fin n) ℝ j
  let w₀ : StrongDual ℝ E := InnerProductSpace.toDual ℝ E e_j
  by_cases hw : w = w₀
  · rw [TauCeti.erealIndicator_of_mem hw, add_zero]; subst hw
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun σ ↦ ?_) ?_
    · rw [TauCeti.strongDualPairing_apply, boxUpperConstraint_def]
      dsimp only [w₀]; rw [toDual_basisFun_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    · have h0 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
        (fun σ : E ↦ (boxUpperConstraint σ_max j σ : EReal)) 0 w₀
      simpa [boxUpperConstraint_def, PiLp.zero_apply] using h0
  · rw [TauCeti.erealIndicator_of_notMem hw, EReal.coe_add_top, eq_top_iff]
    refine EReal.ge_of_forall_gt_iff_ge.1 fun M _ ↦ ?_
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : E, (w - w₀) σ₀ ≠ 0 := by
      by_contra! hall; exact hw (sub_eq_zero.1 (ContinuousLinearMap.ext hall))
    have hc : w σ₀ - σ₀ j ≠ 0 := by
      have h := hσ₀
      dsimp only [w₀] at h
      rwa [sub_apply, toDual_basisFun_apply] at h
    let t : ℝ := (M - σ_max + 1) / (w σ₀ - σ₀ j)
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
      (fun σ : E ↦ (boxUpperConstraint σ_max j σ : EReal)) (t • σ₀) w
    rw [TauCeti.strongDualPairing_apply, boxUpperConstraint_def, ← EReal.coe_sub] at hsub
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
    rw [map_smul, smul_eq_mul, PiLp.smul_apply, smul_eq_mul]
    have heq : t * w σ₀ - (t * σ₀ j - σ_max) = t * (w σ₀ - σ₀ j) + σ_max := by ring
    rw [heq, div_mul_cancel₀ _ hc]
    linarith

/-- Closed perspective of $(f_j^{\mathrm{u}})^*$ for $\tau \ge 0$: equals
$\sigma_{\max} \tau + \iota_{\{\tau e_j\}}(z)$, i.e., $\sigma_{\max} \tau$ when $z = \tau e_j$
and $\top$ otherwise. -/
theorem perspectiveConjugateEReal_boxUpperConstraint {n : ℕ} (σ_max : ℝ) (j : Fin n)
    {τ : ℝ} (hτ : 0 ≤ τ) (z : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    perspectiveConjugateEReal
        (fun σ : EuclideanSpace ℝ (Fin n) ↦ (boxUpperConstraint σ_max j σ : EReal)) τ z =
      ((σ_max * τ : ℝ) : EReal) +
        TauCeti.erealIndicator
          {τ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace.basisFun (Fin n) ℝ j)} z := by
  let E := EuclideanSpace ℝ (Fin n)
  let ejDual := InnerProductSpace.toDual ℝ E (EuclideanSpace.basisFun (Fin n) ℝ j)
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp only [zero_smul, mul_zero, EReal.coe_zero, zero_add]
    by_cases hz : z = 0
    · rw [TauCeti.erealIndicator_of_mem hz, hz]
      exact perspectiveConjugateEReal_zero_zero (TauCeti.isProper_coe _)
        (boxUpperConstraint_convex σ_max j) (boxUpperConstraint_lsc σ_max j)
    · rw [TauCeti.erealIndicator_of_notMem hz]
      exact perspectiveConjugateEReal_zero_of_ne_zero_coe
        (boxUpperConstraint_convex σ_max j) (boxUpperConstraint_lsc σ_max j) hz
  · rw [perspectiveConjugateEReal_of_pos _ hτ_pos, fenchelConjugate_boxUpperConstraint σ_max j]
    have heqv : (τ⁻¹ • z = ejDual) ↔ (z = τ • ejDual) := by
      constructor
      · intro h
        have h1 := congrArg (fun u : StrongDual ℝ E ↦ τ • u) h
        rwa [smul_inv_smul₀ hτ_pos.ne'] at h1
      · intro h; rw [h, inv_smul_smul₀ hτ_pos.ne']
    by_cases hz : z = τ • ejDual
    · rw [TauCeti.erealIndicator_of_mem (heqv.2 hz), TauCeti.erealIndicator_of_mem hz, add_zero,
        add_zero, ← EReal.coe_mul, mul_comm]
    · rw [TauCeti.erealIndicator_of_notMem (fun h ↦ hz (heqv.1 h)),
        TauCeti.erealIndicator_of_notMem hz, EReal.coe_add_top,
        EReal.coe_add_top, EReal.coe_mul_top_of_pos hτ_pos]

end AppendixDConjugates

/-! ### 3. Dual Objective, Strong Duality, and Exact Dual Attainment for Example 1 -/

section Example1Duality

/-- Extended-real dual objective of Example 1, valid for all
$\lambda^i \ge 0$ and $\tau^{\mathrm{l}}, \tau^{\mathrm{u}} \in \mathbb{R}_{\ge 0}^n$. -/
def affineDualObjective {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) (σ_max ε : ℝ)
    (x_i : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (σ : EuclideanSpace ℝ (Fin n))
    (τl τu : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((lam * ε ^ 2 + ∑ k : Fin n,
      (x_i k * (α k * σ k + β k) + σ k * (τl k - τu k) + σ_max * τu k) : ℝ) : EReal) +
    dualNormOptPenalty 2 lam
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (τl - τu + hadamardProd α x_i))

/-- Defining formula for `affineDualObjective`. -/
theorem affineDualObjective_def {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) (σ_max ε : ℝ)
    (x_i : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (σ : EuclideanSpace ℝ (Fin n))
    (τl τu : EuclideanSpace ℝ (Fin n)) :
    affineDualObjective α β σ_max ε x_i lam σ τl τu =
      ((lam * ε ^ 2 + ∑ k : Fin n,
          (x_i k * (α k * σ k + β k) + σ k * (τl k - τu k) + σ_max * τu k) : ℝ) : EReal) +
        dualNormOptPenalty 2 lam
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (τl - τu + hadamardProd α x_i)) := (rfl)

/-- Real-valued closed-form dual objective of Example 1 (`2_theory.tex:226-232`) for
$\lambda^i > 0$. -/
def affineDualObjectiveReal {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) (σ_max ε : ℝ)
    (x_i : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (σ : EuclideanSpace ℝ (Fin n))
    (τl τu : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam * ε ^ 2 +
    (∑ k : Fin n, (x_i k * (α k * σ k + β k) + σ k * (τl k - τu k) + σ_max * τu k)) +
    ‖τl - τu + hadamardProd α x_i‖ ^ 2 / (4 * lam)

/-- Defining formula for `affineDualObjectiveReal`. -/
theorem affineDualObjectiveReal_def {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) (σ_max ε : ℝ)
    (x_i : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (σ : EuclideanSpace ℝ (Fin n))
    (τl τu : EuclideanSpace ℝ (Fin n)) :
    affineDualObjectiveReal α β σ_max ε x_i lam σ τl τu =
      lam * ε ^ 2 +
        (∑ k : Fin n, (x_i k * (α k * σ k + β k) + σ k * (τl k - τu k) + σ_max * τu k)) +
        ‖τl - τu + hadamardProd α x_i‖ ^ 2 / (4 * lam) := (rfl)

/-- When $\lambda^i > 0$, `affineDualObjective` equals `(affineDualObjectiveReal ... : EReal)`. -/
@[simp]
theorem affineDualObjective_of_pos {n : ℕ} (α β : EuclideanSpace ℝ (Fin n)) (σ_max ε : ℝ)
    (x_i : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (σ τl τu : EuclideanSpace ℝ (Fin n)) :
    affineDualObjective α β σ_max ε x_i lam σ τl τu =
      (affineDualObjectiveReal α β σ_max ε x_i lam σ τl τu : EReal) := by
  rw [affineDualObjective_def, dualNormOptPenalty_two hlam,
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map, ← EReal.coe_add]
  rfl

/-- Substitution of the Appendix D dual variables into `corollary1DualObjective` yields
`affineDualObjective`. -/
theorem corollary1DualObjective_boxAffine_eq {N n : ℕ}
    (X : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (agg : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) (σ_max ε : ℝ) (i : Fin N)
    (x_i : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (σ τl τu : EuclideanSpace ℝ (Fin n))
    (hτl : ∀ k, 0 ≤ τl k) (hτu : ∀ k, 0 ≤ τu k) :
    let E := EuclideanSpace ℝ (Fin n)
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let v : StrongDual ℝ E := -(InnerProductSpace.toDual ℝ E (hadamardProd α x_i))
    let z : Fin (n + n) → StrongDual ℝ E :=
      Fin.addCases (fun j ↦ -(τl j • InnerProductSpace.toDual ℝ E (e j)))
        (fun j ↦ τu j • InnerProductSpace.toDual ℝ E (e j))
    let τ : Fin (n + n) → ℝ := Fin.addCases τl τu
    corollary1DualObjective (affinePriceGame N X agg α β) (boxConstraints σ_max)
      2 ε i x_i lam σ v z τ = affineDualObjective α β σ_max ε x_i lam σ τl τu := by
  intro E e v z τ
  have hpart : (affinePriceGame N X agg α β).partialCostConjugate i x_i v =
      ((∑ k : Fin n, β k * x_i k : ℝ) : EReal) := by
    rw [partialCostConjugate_affinePriceGame, TauCeti.erealIndicator_of_mem rfl, add_zero]
  have hpersp :
      (∑ k : Fin (n + n), perspectiveConjugateEReal (boxConstraints σ_max k) (τ k) (z k)) =
        ((∑ k : Fin n, σ_max * τu k : ℝ) : EReal) := by
    rw [Fin.sum_univ_add]
    have h1 : (∑ k : Fin n, perspectiveConjugateEReal
        (boxConstraints σ_max (Fin.castAdd n k)) (τ (Fin.castAdd n k))
        (z (Fin.castAdd n k))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hkτ : τ (Fin.castAdd n k) = τl k := Fin.addCases_left k
      have hkz : z (Fin.castAdd n k) = -(τl k • InnerProductSpace.toDual ℝ E (e k)) :=
        Fin.addCases_left k
      rw [boxConstraints_castAdd, hkτ, hkz, perspectiveConjugateEReal_boxLowerConstraint k (hτl k),
        TauCeti.erealIndicator_of_mem rfl]
    have h2 : (∑ k : Fin n, perspectiveConjugateEReal
        (boxConstraints σ_max (Fin.natAdd n k)) (τ (Fin.natAdd n k))
        (z (Fin.natAdd n k))) = ((∑ k : Fin n, σ_max * τu k : ℝ) : EReal) := by
      have hterm (k : Fin n) : perspectiveConjugateEReal
          (boxConstraints σ_max (Fin.natAdd n k)) (τ (Fin.natAdd n k))
          (z (Fin.natAdd n k)) = ((σ_max * τu k : ℝ) : EReal) := by
        have hkτ : τ (Fin.natAdd n k) = τu k := Fin.addCases_right k
        have hkz : z (Fin.natAdd n k) = τu k • InnerProductSpace.toDual ℝ E (e k) :=
          Fin.addCases_right k
        rw [boxConstraints_natAdd, hkτ, hkz,
          perspectiveConjugateEReal_boxUpperConstraint σ_max k (hτu k),
          TauCeti.erealIndicator_of_mem rfl, add_zero]
      simp_rw [hterm]
      clear hterm
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, ih, EReal.coe_add]
    rw [h1, h2, zero_add]
  have hw : -(v + ∑ k : Fin (n + n), z k) =
      InnerProductSpace.toDual ℝ E (τl - τu + hadamardProd α x_i) := by
    have hz_sum : ∑ k : Fin (n + n), z k =
        InnerProductSpace.toDual ℝ E (-τl + τu) := by
      rw [Fin.sum_univ_add]
      have hz1 : (∑ k : Fin n, z (Fin.castAdd n k)) =
          -(InnerProductSpace.toDual ℝ E (WithLp.toLp 2 (fun k ↦ τl k))) := by
        have ht (k : Fin n) : z (Fin.castAdd n k) =
            -(τl k • InnerProductSpace.toDual ℝ E (e k)) := Fin.addCases_left k
        simp_rw [ht, Finset.sum_neg_distrib]
        rw [sum_smul_toDual_basisFun (fun k ↦ τl k)]
      have hz2 : (∑ k : Fin n, z (Fin.natAdd n k)) =
          InnerProductSpace.toDual ℝ E (WithLp.toLp 2 (fun k ↦ τu k)) := by
        have ht (k : Fin n) : z (Fin.natAdd n k) =
            τu k • InnerProductSpace.toDual ℝ E (e k) := Fin.addCases_right k
        simp_rw [ht]
        rw [sum_smul_toDual_basisFun (fun k ↦ τu k)]
      rw [hz1, hz2, ← map_neg, ← map_add]
    rw [hz_sum]
    dsimp only [v]
    simp only [← map_neg, ← map_add]
    congr 1
    exact PiLp.ext fun k ↦ by
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply,
        Pi.sub_apply, hadamardProd_apply]
      change -(-(α.ofLp k * x_i.ofLp k) + (-τl.ofLp k + τu.ofLp k)) =
        τl.ofLp k - τu.ofLp k + α.ofLp k * x_i.ofLp k
      ring
  have hneg_w_apply : -(v + ∑ k : Fin (n + n), z k) σ =
      ∑ k : Fin n, (τl k - τu k + α k * x_i k) * σ k := by
    rw [show -(v + ∑ k : Fin (n + n), z k) σ = (-(v + ∑ k : Fin (n + n), z k)) σ from
        (neg_apply _ _).symm, hw, toDual_apply_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [PiLp.add_apply, PiLp.sub_apply, hadamardProd_apply]
  rw [corollary1DualObjective_def, hpart, hpersp, hw, hneg_w_apply, affineDualObjective_def,
    ← EReal.coe_add, ← EReal.coe_add, add_right_comm, ← EReal.coe_add]
  congr 1
  rw [EReal.coe_eq_coe_iff]
  have hrpow : ε ^ (2 : ℝ) = ε ^ (2 : ℕ) := by norm_cast
  rw [hrpow, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsum_eq :
      (∑ k : Fin n, (β k * x_i k + σ_max * τu k + (τl k - τu k + α k * x_i k) * σ k)) =
        ∑ k : Fin n, (x_i k * (α k * σ k + β k) + σ k * (τl k - τu k) + σ_max * τu k) := by
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith [hsum_eq]

/-- Any dual tuple `(v, z, τ)` with `0 ≤ τ` either yields `⊤` in `corollary1DualObjective`
or collapses to the Appendix D multipliers `(τl, τu)` in `affineDualObjective`. -/
theorem corollary1DualObjective_boxAffine_eq_top_or {N n : ℕ}
    (X : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (agg : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) (σ_max ε : ℝ) (i : Fin N)
    (x_i : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (σ : EuclideanSpace ℝ (Fin n))
    (v : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
    (z : Fin (n + n) → StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (τ : Fin (n + n) → ℝ)
    (hτ : ∀ k, 0 ≤ τ k) :
    corollary1DualObjective (affinePriceGame N X agg α β) (boxConstraints σ_max)
        2 ε i x_i lam σ v z τ = ⊤ ∨
      ∃ (τl τu : EuclideanSpace ℝ (Fin n)), (∀ k, 0 ≤ τl k) ∧ (∀ k, 0 ≤ τu k) ∧
        corollary1DualObjective (affinePriceGame N X agg α β) (boxConstraints σ_max)
          2 ε i x_i lam σ v z τ = affineDualObjective α β σ_max ε x_i lam σ τl τu := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  by_cases htop : corollary1DualObjective (affinePriceGame N X agg α β) (boxConstraints σ_max)
      2 ε i x_i lam σ v z τ = ⊤
  · exact Or.inl htop
  · right
    have hp_bot : (affinePriceGame N X agg α β).partialCostConjugate i x_i v ≠ ⊥ := by
      rw [AggregativeGame.partialCostConjugate_def]
      exact TauCeti.fenchelConjugate_ne_bot
        (f := fun s : E ↦ (-(affinePriceGame N X agg α β).cost i x_i s : EReal))
        TauCeti.strongDualPairing
        (EReal.coe_ne_top (-(affinePriceGame N X agg α β).cost i x_i 0)) v
    have hpersp_bot (k : Fin (n + n)) :
        perspectiveConjugateEReal (boxConstraints σ_max k) (τ k) (z k) ≠ ⊥ :=
      Fin.addCases (m := n) (n := n)
        (motive := fun k ↦
          perspectiveConjugateEReal (boxConstraints σ_max k) (τ k) (z k) ≠ ⊥)
        (fun j ↦ by
          rw [boxConstraints_castAdd]
          exact perspectiveConjugateEReal_ne_bot (TauCeti.isProper_coe _)
            (boxLowerConstraint_convex j) (boxLowerConstraint_lsc j) (τ _) (z _))
        (fun j ↦ by
          rw [boxConstraints_natAdd]
          exact perspectiveConjugateEReal_ne_bot (TauCeti.isProper_coe _)
            (boxUpperConstraint_convex σ_max j)
            (boxUpperConstraint_lsc σ_max j) (τ _) (z _))
        k
    have hsum_bot :
        (∑ k : Fin (n + n),
          perspectiveConjugateEReal (boxConstraints σ_max k) (τ k) (z k)) ≠ ⊥ := by
      clear htop
      induction (Finset.univ : Finset (Fin (n + n))) using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.sum_insert hk]
        exact EReal.add_ne_bot_iff.2 ⟨hpersp_bot k, ih⟩
    have hd_bot : dualNormOptPenalty 2 lam (-(v + ∑ k : Fin (n + n), z k)) ≠ ⊥ :=
      dualNormOptPenalty_ne_bot _ _ _
    have hv_eq : v = -(InnerProductSpace.toDual ℝ E (hadamardProd α x_i)) := by
      by_contra hne
      have hp_top : (affinePriceGame N X agg α β).partialCostConjugate i x_i v = ⊤ := by
        rw [partialCostConjugate_affinePriceGame, TauCeti.erealIndicator_of_notMem hne,
          EReal.coe_add_top]
      apply htop
      rw [corollary1DualObjective_def, hp_top, EReal.top_add_of_ne_bot hsum_bot,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot hd_bot,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    have hk_ne_top (k : Fin (n + n)) :
        perspectiveConjugateEReal (boxConstraints σ_max k) (τ k) (z k) ≠ ⊤ := by
      intro hk_top
      have hsum_top :
          (∑ j : Fin (n + n),
            perspectiveConjugateEReal (boxConstraints σ_max j) (τ j) (z j)) = ⊤ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk_top]
        refine EReal.top_add_of_ne_bot ?_
        have haux : ∀ s : Finset (Fin (n + n)),
            (∑ j ∈ s, perspectiveConjugateEReal (boxConstraints σ_max j) (τ j) (z j)) ≠ ⊥ := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert j s' hj' ih' =>
            rw [Finset.sum_insert hj']
            exact EReal.add_ne_bot_iff.2 ⟨hpersp_bot j, ih'⟩
        exact haux _
      apply htop
      rw [corollary1DualObjective_def, hsum_top, EReal.add_top_of_ne_bot hp_bot,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot hd_bot,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    let τl : E := WithLp.toLp 2 fun j : Fin n ↦ τ (Fin.castAdd n j)
    let τu : E := WithLp.toLp 2 fun j : Fin n ↦ τ (Fin.natAdd n j)
    have hτl : ∀ j, 0 ≤ τl j := fun j ↦ hτ (Fin.castAdd n j)
    have hτu : ∀ j, 0 ≤ τu j := fun j ↦ hτ (Fin.natAdd n j)
    have hzl (j : Fin n) :
        z (Fin.castAdd n j) = -(τl j • InnerProductSpace.toDual ℝ E (e j)) := by
      have hnt := hk_ne_top (Fin.castAdd n j)
      rw [boxConstraints_castAdd,
        perspectiveConjugateEReal_boxLowerConstraint j (hτ (Fin.castAdd n j))] at hnt
      by_contra hne
      rw [TauCeti.erealIndicator_of_notMem hne] at hnt
      exact hnt rfl
    have hzu (j : Fin n) :
        z (Fin.natAdd n j) = τu j • InnerProductSpace.toDual ℝ E (e j) := by
      have hnt := hk_ne_top (Fin.natAdd n j)
      rw [boxConstraints_natAdd,
        perspectiveConjugateEReal_boxUpperConstraint σ_max j (hτ (Fin.natAdd n j))] at hnt
      by_contra hne
      rw [TauCeti.erealIndicator_of_notMem hne, EReal.coe_add_top] at hnt
      exact hnt rfl
    have hz_eq : z = Fin.addCases (fun j ↦ -(τl j • InnerProductSpace.toDual ℝ E (e j)))
        (fun j ↦ τu j • InnerProductSpace.toDual ℝ E (e j)) := by
      funext k
      refine Fin.addCases (m := n) (n := n)
        (motive := fun k ↦
          z k = Fin.addCases (fun j ↦ -(τl j • InnerProductSpace.toDual ℝ E (e j)))
            (fun j ↦ τu j • InnerProductSpace.toDual ℝ E (e j)) k)
        (fun j ↦ by rw [Fin.addCases_left, hzl j])
        (fun j ↦ by rw [Fin.addCases_right, hzu j]) k
    have hτ_eq : τ = Fin.addCases τl τu := by
      funext k
      exact Fin.addCases (m := n) (n := n) (motive := fun k ↦ τ k = Fin.addCases τl τu k)
        (fun j ↦ by rw [Fin.addCases_left])
        (fun j ↦ by rw [Fin.addCases_right]) k
    refine ⟨τl, τu, hτl, hτu, ?_⟩
    rw [hv_eq, hz_eq, hτ_eq]
    exact corollary1DualObjective_boxAffine_eq X agg α β σ_max ε i x_i lam σ τl τu hτl hτu

private lemma boxConstraints_ne_bot {n : ℕ} (σ_max : ℝ) (k : Fin (n + n))
    (σ : EuclideanSpace ℝ (Fin n)) : boxConstraints σ_max k σ ≠ ⊥ :=
  Fin.addCases (m := n) (n := n) (motive := fun k ↦ boxConstraints σ_max k σ ≠ ⊥)
    (fun j ↦ by rw [boxConstraints_castAdd]; exact EReal.coe_ne_bot _)
    (fun j ↦ by rw [boxConstraints_natAdd]; exact EReal.coe_ne_bot _) k

private lemma boxConstraints_convex {n : ℕ} (σ_max : ℝ) (k : Fin (n + n)) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | boxConstraints σ_max k q.1 ≤ q.2} :=
  Fin.addCases (m := n) (n := n)
    (motive := fun k ↦
      Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | boxConstraints σ_max k q.1 ≤ q.2})
    (fun j ↦ by
      rw [boxConstraints_castAdd]
      exact boxLowerConstraint_convex j)
    (fun j ↦ by
      rw [boxConstraints_natAdd]
      exact boxUpperConstraint_convex σ_max j) k

private lemma boxConstraints_lsc {n : ℕ} (σ_max : ℝ) (k : Fin (n + n)) :
    LowerSemicontinuous (boxConstraints σ_max k) :=
  Fin.addCases (m := n) (n := n) (motive := fun k ↦ LowerSemicontinuous (boxConstraints σ_max k))
    (fun j ↦ by
      rw [boxConstraints_castAdd]
      exact boxLowerConstraint_lsc j)
    (fun j ↦ by
      rw [boxConstraints_natAdd]
      exact boxUpperConstraint_lsc σ_max j) k

private lemma concaveOn_affinePriceCost {n : ℕ} (α β x_i : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ Set.univ (fun σ : EuclideanSpace ℝ (Fin n) ↦ affinePriceCost α β x_i σ) := by
  refine ⟨convex_univ, fun σ₁ _ σ₂ _ a b _ _ hab ↦ ?_⟩
  simp only [affinePriceCost_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h : (∑ k : Fin n, x_i k * (α k * (a * σ₁ k + b * σ₂ k) + β k)) =
      a * (∑ k : Fin n, x_i k * (α k * σ₁ k + β k)) +
        b * (∑ k : Fin n, x_i k * (α k * σ₂ k + β k)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hβ : x_i k * β k = (a + b) * (x_i k * β k) := by rw [hab, one_mul]
    calc x_i k * (α k * (a * σ₁ k + b * σ₂ k) + β k)
        = x_i k * (α k * (a * σ₁ k + b * σ₂ k)) + (a + b) * (x_i k * β k) := by
          rw [← hβ]; ring
      _ = a * (x_i k * (α k * σ₁ k + β k)) + b * (x_i k * (α k * σ₂ k + β k)) := by ring
  rw [h]

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert k s' hk ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert k s', f j x) = fun x ↦ f k x + ∑ j ∈ s', f j x := by
      ext x; exact Finset.sum_insert hk
    rw [hsum]
    exact (hf k (Finset.mem_insert_self k s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_affinePriceCost {n : ℕ} (α β x_i : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun σ : EuclideanSpace ℝ (Fin n) ↦ affinePriceCost α β x_i σ) := by
  simp only [affinePriceCost_def]
  exact continuous_sum_finset Finset.univ _ fun k _ ↦
    continuous_const.mul
      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k)).add continuous_const)

/-- **Weak duality for Example 1**: for all $\sigma_{\max} \ge 0$,
$\lambda^i \ge 0$, and multipliers $\tau^{\mathrm{l}}, \tau^{\mathrm{u}} \ge 0$, the augmented cost
$\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma)$ is bounded above by
`affineDualObjective`. -/
theorem affinePriceGame_augmentedCost_le_affineDualObjective {N n : ℕ}
    (X : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (agg : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) {σ_max : ℝ} (hσ_max : 0 ≤ σ_max) (ε : ℝ)
    (i : Fin N) (x_i : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (σ τl τu : EuclideanSpace ℝ (Fin n)) (hτl : ∀ k, 0 ≤ τl k) (hτu : ∀ k, 0 ≤ τu k) :
    ((affinePriceGame N X agg α β).augmentedCost (boxAggregateSpace n σ_max)
        2 ε i (x_i, lam) σ : EReal) ≤
      affineDualObjective α β σ_max ε x_i lam σ τl τu := by
  have hXσ_eq := convexConstraintAggregateSpace_boxConstraints n σ_max
  rw [← hXσ_eq, ← corollary1DualObjective_boxAffine_eq X agg α β σ_max ε i x_i lam σ τl τu
    hτl hτu]
  exact augmentedCost_le_corollary1DualObjective (affinePriceGame N X agg α β)
    (boxConstraints σ_max) (boxConstraints_ne_bot σ_max) (boxConstraints_convex σ_max)
    (boxConstraints_lsc σ_max) (hXσ_eq.symm ▸ nonempty_boxAggregateSpace hσ_max)
    (by norm_num : (1 : ℝ) ≤ 2) ε i x_i hlam σ _ _ _

/-- **Strong `sInf` duality for Example 1**: for all $\sigma_{\max} \ge 0$ and $\lambda^i \ge 0$,
$\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma)$ equals the infimum of `affineDualObjective`
over $\tau^{\mathrm{l}}, \tau^{\mathrm{u}} \in \mathbb{R}_{\ge 0}^n$. -/
theorem affinePriceGame_augmentedCost_eq_sInf_affineDualObjective {N n : ℕ}
    (X : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (agg : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) {σ_max : ℝ} (hσ_max : 0 ≤ σ_max) (ε : ℝ)
    (i : Fin N) (x_i : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (σ : EuclideanSpace ℝ (Fin n)) :
    ((affinePriceGame N X agg α β).augmentedCost (boxAggregateSpace n σ_max)
        2 ε i (x_i, lam) σ : EReal) =
      sInf {val : EReal | ∃ (τl τu : EuclideanSpace ℝ (Fin n)),
        (∀ k, 0 ≤ τl k) ∧ (∀ k, 0 ≤ τu k) ∧
          val = affineDualObjective α β σ_max ε x_i lam σ τl τu} := by
  have hXσ_eq := convexConstraintAggregateSpace_boxConstraints n σ_max
  have hcor := augmentedCost_eq_sInf_corollary1DualObjective (affinePriceGame N X agg α β)
    (boxConstraints σ_max) (boxConstraints_ne_bot σ_max) (boxConstraints_convex σ_max)
    (boxConstraints_lsc σ_max) (hXσ_eq.symm ▸ isCompact_boxAggregateSpace n σ_max)
    (hXσ_eq.symm ▸ nonempty_boxAggregateSpace hσ_max) (by norm_num : (1 : ℝ) ≤ 2) ε i x_i
    (concaveOn_affinePriceCost α β x_i) hlam σ
  rw [← hXσ_eq, hcor]
  refine le_antisymm (le_sInf fun val ⟨τl, τu, hτl, hτu, hval⟩ ↦ ?_)
    (le_sInf fun val ⟨v, z, τ, hτ, hval⟩ ↦ ?_)
  · let E := EuclideanSpace ℝ (Fin n)
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let τ : Fin (n + n) → ℝ := Fin.addCases (fun j : Fin n ↦ τl j) (fun j : Fin n ↦ τu j)
    have hτ' : ∀ k : Fin (n + n), 0 ≤ τ k :=
      Fin.addCases (m := n) (n := n) (motive := fun k ↦ 0 ≤ τ k)
        (fun j ↦ by dsimp only [τ]; rw [Fin.addCases_left]; exact hτl j)
        (fun j ↦ by dsimp only [τ]; rw [Fin.addCases_right]; exact hτu j)
    refine sInf_le ⟨-(InnerProductSpace.toDual ℝ E (hadamardProd α x_i)),
      Fin.addCases (fun j ↦ -(τl j • InnerProductSpace.toDual ℝ E (e j)))
        (fun j ↦ τu j • InnerProductSpace.toDual ℝ E (e j)),
      τ, hτ', ?_⟩
    exact hval.trans (corollary1DualObjective_boxAffine_eq X agg α β σ_max ε i x_i lam σ τl τu
      hτl hτu).symm
  · rcases corollary1DualObjective_boxAffine_eq_top_or X agg α β σ_max ε i x_i lam σ v z τ hτ with
        htop | ⟨τl, τu, hτl, hτu, heq⟩
    · rw [hval, htop]; exact le_top
    · exact sInf_le ⟨τl, τu, hτl, hτu, hval.trans heq⟩

/-- **Dual attainment for Example 1**: for all $\sigma_{\max} \ge 0$ and $\lambda^i \ge 0$, the
Example 1 dual objective `affineDualObjective` attains the augmented cost
$\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma)$ at nonnegative multipliers
$\tau^{\mathrm{l}}, \tau^{\mathrm{u}} \in \mathbb{R}_{\ge 0}^n$. -/
theorem exists_nonneg_affineDualObjective_eq_augmentedCost {N n : ℕ}
    (X : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (agg : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) {σ_max : ℝ} (hσ_max : 0 ≤ σ_max) (ε : ℝ)
    (i : Fin N) (x_i : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (σ : EuclideanSpace ℝ (Fin n)) :
    ∃ (τl τu : EuclideanSpace ℝ (Fin n)), (∀ k, 0 ≤ τl k) ∧ (∀ k, 0 ≤ τu k) ∧
      affineDualObjective α β σ_max ε x_i lam σ τl τu =
        ((affinePriceGame N X agg α β).augmentedCost (boxAggregateSpace n σ_max)
          2 ε i (x_i, lam) σ : EReal) := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases eq_or_lt_of_le hσ_max with rfl | hσ_pos
  · have hXσ0 : boxAggregateSpace n 0 = ({0} : Set E) := by
      ext s
      simp only [mem_boxAggregateSpace_iff, Set.mem_singleton_iff, PiLp.ext_iff, PiLp.zero_apply]
      exact ⟨fun h k ↦ le_antisymm (h k).2 (h k).1, fun h k ↦ ⟨(h k).ge, (h k).le⟩⟩
    have haug0 :
        (affinePriceGame N X agg α β).augmentedCost (boxAggregateSpace n 0) 2 ε i (x_i, lam) σ =
          (∑ k : Fin n, x_i k * β k) - lam * ‖σ‖ ^ 2 + lam * ε ^ 2 := by
      rw [AggregativeGame.augmentedCost_def, hXσ0, Set.image_singleton, csSup_singleton,
        affinePriceGame_cost, affinePriceCost_def]
      have hσ_norm : ‖σ - (0 : E)‖ ^ (2 : ℝ) = ‖σ‖ ^ 2 := by
        rw [sub_zero]; norm_cast
      have hε_sq : ε ^ (2 : ℝ) = ε ^ 2 := by norm_cast
      rw [hσ_norm, hε_sq]
      simp only [PiLp.zero_apply, mul_zero, zero_add]
    let c : Fin n → ℝ := fun k ↦ α k * x_i k + 2 * lam * σ k
    let τl : E := WithLp.toLp 2 fun k ↦ max (-c k) 0
    let τu : E := WithLp.toLp 2 fun k ↦ max (c k) 0
    have hτl : ∀ k, 0 ≤ τl k := fun k ↦ le_max_right _ _
    have hτu : ∀ k, 0 ≤ τu k := fun k ↦ le_max_right _ _
    have hdiff (k : Fin n) : τl k - τu k = -c k := by
      change max (-c k) 0 - max (c k) 0 = -c k
      rcases le_total (c k) 0 with hk | hk
      · rw [max_eq_left (neg_nonneg.2 hk), max_eq_right hk, sub_zero]
      · rw [max_eq_right (neg_nonpos.2 hk), max_eq_left hk, zero_sub]
    have hvec : τl - τu + hadamardProd α x_i = -((2 * lam) • σ) := by
      refine PiLp.ext fun k ↦ ?_
      change τl k - τu k + (hadamardProd α x_i) k = -((2 * lam) * σ k)
      rw [hdiff k, hadamardProd_apply]
      dsimp only [c]
      ring
    have hnorm_sq : ∑ k : Fin n, σ k ^ 2 = ‖σ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hsum_lin :
        ∑ k : Fin n, (x_i k * (α k * σ k + β k) + σ k * (τl k - τu k) + 0 * τu k) =
          (∑ k : Fin n, x_i k * β k) - 2 * lam * ‖σ‖ ^ 2 := by
      have hterm (k : Fin n) :
          x_i k * (α k * σ k + β k) + σ k * (τl k - τu k) + 0 * τu k =
            x_i k * β k - 2 * lam * σ k ^ 2 := by
        rw [hdiff k]; dsimp only [c]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm_sq]
    refine ⟨τl, τu, hτl, hτu, ?_⟩
    rw [affineDualObjective_def, hsum_lin, hvec, haug0]
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · have hzero : InnerProductSpace.toDual ℝ E (-((2 * (0 : ℝ)) • σ)) = 0 := by simp
      rw [hzero, dualNormOptPenalty_of_one_lt one_lt_two,
        show (2 : ℝ) / (2 - 1) = 2 by norm_num,
        TauCeti.dualNormPerspective_zero_of_eq_zero _ rfl, add_zero, EReal.coe_eq_coe_iff]
      ring
    · rw [dualNormOptPenalty_two hlam_pos, LinearIsometryEquiv.norm_map, norm_neg, norm_smul,
        Real.norm_of_nonneg (by linarith), ← EReal.coe_add, EReal.coe_eq_coe_iff]
      have hpen : (2 * lam * ‖σ‖) ^ 2 / (4 * lam) = lam * ‖σ‖ ^ 2 := by
        field_simp [hlam_pos.ne']; ring
      rw [hpen]; ring
  · let fReal : Fin (n + n) → E → ℝ :=
      Fin.addCases (fun j s ↦ boxLowerConstraint j s) (fun j s ↦ boxUpperConstraint σ_max j s)
    have hf_eq : (fun k s ↦ (fReal k s : EReal)) = boxConstraints σ_max := by
      ext k s
      exact Fin.addCases (m := n) (n := n)
        (motive := fun k ↦ (fReal k s : EReal) = boxConstraints σ_max k s)
        (fun j ↦ by simp only [fReal, Fin.addCases_left, boxConstraints_castAdd])
        (fun j ↦ by simp only [fReal, Fin.addCases_right, boxConstraints_natAdd]) k
    have hf_conv : ∀ k, ConvexOn ℝ Set.univ (fReal k) :=
      Fin.addCases (m := n) (n := n) (motive := fun k ↦ ConvexOn ℝ Set.univ (fReal k))
        (fun j ↦ by
          have heq : fReal (Fin.castAdd n j) = fun s : E ↦ -s j := by
            ext s; simp only [fReal, Fin.addCases_left, boxLowerConstraint_def]
          rw [heq]
          exact ⟨convex_univ, fun s₁ _ s₂ _ a b _ _ _ ↦ by
            change -(a * s₁ j + b * s₂ j) ≤ a * (-s₁ j) + b * (-s₂ j)
            linarith⟩)
        (fun j ↦ by
          have heq : fReal (Fin.natAdd n j) = fun s : E ↦ s j - σ_max := by
            ext s; simp only [fReal, Fin.addCases_right, boxUpperConstraint_def]
          rw [heq]
          exact ⟨convex_univ, fun s₁ _ s₂ _ a b _ _ hab ↦ by
            change (a * s₁ j + b * s₂ j) - σ_max ≤ a * (s₁ j - σ_max) + b * (s₂ j - σ_max)
            have hsum : a * σ_max + b * σ_max = σ_max := by rw [← add_mul, hab, one_mul]
            linarith⟩)
    have hf_cont : ∀ k, Continuous (fReal k) :=
      Fin.addCases (m := n) (n := n) (motive := fun k ↦ Continuous (fReal k))
        (fun j ↦ by
          have heq : fReal (Fin.castAdd n j) = fun s : E ↦ -s j := by
            ext s; simp only [fReal, Fin.addCases_left, boxLowerConstraint_def]
          rw [heq]
          exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).neg)
        (fun j ↦ by
          have heq : fReal (Fin.natAdd n j) = fun s : E ↦ s j - σ_max := by
            ext s; simp only [fReal, Fin.addCases_right, boxUpperConstraint_def]
          rw [heq]
          exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).sub continuous_const)
    have hXσ_eq := convexConstraintAggregateSpace_boxConstraints n σ_max
    have hsl : ∃ σ₀ : E, ∀ k : Fin (n + n), fReal k σ₀ < 0 := by
      refine ⟨WithLp.toLp 2 fun _ : Fin n ↦ σ_max / 2, ?_⟩
      exact Fin.addCases (m := n) (n := n)
        (motive := fun k ↦ fReal k (WithLp.toLp 2 fun _ : Fin n ↦ σ_max / 2) < 0)
        (fun j ↦ by
          simp only [fReal, Fin.addCases_left, boxLowerConstraint_def]
          change -(σ_max / 2) < 0; linarith)
        (fun j ↦ by
          simp only [fReal, Fin.addCases_right, boxUpperConstraint_def]
          change σ_max / 2 - σ_max < 0; linarith)
    obtain ⟨v, z, τ, hτ, heq⟩ :=
      exists_nonneg_corollary1DualObjective_eq_augmentedCost_of_coe (affinePriceGame N X agg α β)
        fReal hf_conv hf_cont
        (hf_eq.symm ▸ hXσ_eq.symm ▸ isCompact_boxAggregateSpace n σ_max)
        (by norm_num : (1 : ℝ) ≤ 2) ε i x_i (concaveOn_affinePriceCost α β x_i)
        (continuous_affinePriceCost α β x_i) hsl hlam σ
    rw [hf_eq, hXσ_eq] at heq
    have hne_top : corollary1DualObjective (affinePriceGame N X agg α β) (boxConstraints σ_max)
        2 ε i x_i lam σ v z τ ≠ ⊤ := by
      rw [heq]; exact EReal.coe_ne_top _
    rcases corollary1DualObjective_boxAffine_eq_top_or X agg α β σ_max ε i x_i lam σ v z τ hτ with
        htop | ⟨τl, τu, hτl, hτu, haff⟩
    · exact absurd htop hne_top
    · exact ⟨τl, τu, hτl, hτu, haff.symm.trans heq⟩

/-- **Exact minimax (`IsLeast`) formulation of Example 1**: for all
$\sigma_{\max} \ge 0$ and $\lambda^i \ge 0$, the augmented cost is the minimum of
`affineDualObjective` over $\tau^{\mathrm{l}}, \tau^{\mathrm{u}} \in \mathbb{R}_{\ge 0}^n$. -/
theorem isLeast_affineDualObjective {N n : ℕ}
    (X : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (agg : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) {σ_max : ℝ} (hσ_max : 0 ≤ σ_max) (ε : ℝ)
    (i : Fin N) (x_i : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (σ : EuclideanSpace ℝ (Fin n)) :
    IsLeast
      {val : EReal | ∃ (τl τu : EuclideanSpace ℝ (Fin n)),
        (∀ k, 0 ≤ τl k) ∧ (∀ k, 0 ≤ τu k) ∧
          val = affineDualObjective α β σ_max ε x_i lam σ τl τu}
      ((affinePriceGame N X agg α β).augmentedCost (boxAggregateSpace n σ_max)
        2 ε i (x_i, lam) σ : EReal) := by
  obtain ⟨τl, τu, hτl, hτu, heq⟩ :=
    exists_nonneg_affineDualObjective_eq_augmentedCost X agg α β hσ_max ε i x_i hlam σ
  refine ⟨⟨τl, τu, hτl, hτu, heq.symm⟩, ?_⟩
  rintro _ ⟨τl', τu', hτl', hτu', rfl⟩
  exact affinePriceGame_augmentedCost_le_affineDualObjective X agg α β hσ_max ε i x_i hlam σ
    τl' τu' hτl' hτu'

/-- **Real-valued closed-form Example 1 (`2_theory.tex:226-232`)**: for all $\sigma_{\max} \ge 0$
and $\lambda^i > 0$, $\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma)$ is the exact minimum of
`affineDualObjectiveReal` over $\tau^{\mathrm{l}}, \tau^{\mathrm{u}} \in \mathbb{R}_{\ge 0}^n$. -/
theorem isLeast_affineDualObjectiveReal {N n : ℕ}
    (X : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (agg : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) {σ_max : ℝ} (hσ_max : 0 ≤ σ_max) (ε : ℝ)
    (i : Fin N) (x_i : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (σ : EuclideanSpace ℝ (Fin n)) :
    IsLeast
      {val : ℝ | ∃ (τl τu : EuclideanSpace ℝ (Fin n)),
        (∀ k, 0 ≤ τl k) ∧ (∀ k, 0 ≤ τu k) ∧
          val = affineDualObjectiveReal α β σ_max ε x_i lam σ τl τu}
      ((affinePriceGame N X agg α β).augmentedCost (boxAggregateSpace n σ_max)
        2 ε i (x_i, lam) σ) := by
  have hl := isLeast_affineDualObjective X agg α β hσ_max ε i x_i hlam.le σ
  rcases hl.1 with ⟨τl, τu, hτl, hτu, heq⟩
  refine ⟨⟨τl, τu, hτl, hτu, ?_⟩, ?_⟩
  · rw [affineDualObjective_of_pos α β σ_max ε x_i hlam σ τl τu, EReal.coe_eq_coe_iff] at heq
    exact heq
  · rintro _ ⟨τl', τu', hτl', hτu', rfl⟩
    have hle := hl.2 ⟨τl', τu', hτl', hτu', rfl⟩
    rw [affineDualObjective_of_pos α β σ_max ε x_i hlam σ τl' τu',
      EReal.coe_le_coe_iff] at hle
    exact hle

/-- **Non-degenerate active witness for Example 1 ($N = 2, n = 2$)**: with two players choosing
actions in $[0, 1]^2$, sum aggregate $\sigma(x) = x^0 + x^1 \in [0, 2]^2$, heterogeneous positive
price slopes $\alpha = (1, 2)$ and intercepts $\beta = (3, 1)$, and robustness radius
$\varepsilon = 1/2$, the affine-price game is a valid convex aggregative game with compact box
aggregate space, admits a pure strategically robust Wardrop equilibrium, and satisfies exact
closed-form `affineDualObjectiveReal` minimization (`IsLeast`). -/
theorem affinePriceGame_example_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let _ : MeasurableSpace E := borel E
    let X : Fin 2 → Set E := fun _ ↦ boxAggregateSpace 2 1
    let agg : (Fin 2 → E) → E := fun x ↦ x 0 + x 1
    let α : E := WithLp.toLp 2 (fun k : Fin 2 ↦ (k : ℝ) + 1)
    let β : E := WithLp.toLp 2 (fun k : Fin 2 ↦ 2 - (k : ℝ))
    let G := affinePriceGame 2 X agg α β
    let x₀ : E := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    let σ₀ : E := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    IsConvexAggregativeGame G ∧
      IsCompactAggregateSpace G (boxAggregateSpace 2 2) ∧
      (∃ xW : Fin 2 → E,
        @AggregativeGame.IsStrategicallyRobustWardropEquilibrium 2 E _ (borel E)
          G (boxAggregateSpace 2 2) 2 (1 / 2) xW) ∧
      IsLeast
        {val : ℝ | ∃ (τl τu : E),
          (∀ k, 0 ≤ τl k) ∧ (∀ k, 0 ≤ τu k) ∧
            val = affineDualObjectiveReal α β 2 (1 / 2) x₀ 1 σ₀ τl τu}
        (G.augmentedCost (boxAggregateSpace 2 2) 2 (1 / 2) 0 (x₀, 1) σ₀) := by
  intro E _ X agg α β G x₀ σ₀
  let _ : MeasurableSpace E := borel E
  have _hb : BorelSpace E := ⟨rfl⟩
  have hG : IsConvexAggregativeGame G :=
    { actionSet_nonempty := fun _ ↦ nonempty_boxAggregateSpace zero_le_one
      actionSet_compact := fun _ ↦ isCompact_boxAggregateSpace 2 1
      actionSet_convex := fun _ ↦ convex_boxAggregateSpace 2 1
      cost_convex := fun _ σ ↦ by
        refine ⟨convex_boxAggregateSpace 2 1, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩
        change ∑ k : Fin 2, (a • x₁ + b • x₂) k * (α k * σ k + β k) ≤
          a * (∑ k : Fin 2, x₁ k * (α k * σ k + β k)) +
            b * (∑ k : Fin 2, x₂ k * (α k * σ k + β k))
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ le_of_eq ?_
        change (a * x₁ k + b * x₂ k) * (α k * σ k + β k) =
          a * (x₁ k * (α k * σ k + β k)) + b * (x₂ k * (α k * σ k + β k))
        ring
      aggregate_continuousOn :=
        ((continuous_apply (0 : Fin 2)).add (continuous_apply (1 : Fin 2))).continuousOn
      cost_continuous := fun _ ↦ continuous_sum_finset Finset.univ _ fun k _ ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) k).comp continuous_fst).mul
          ((continuous_const.mul
            ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) k).comp continuous_snd)).add
            continuous_const) }
  have hXσ : IsCompactAggregateSpace G (boxAggregateSpace 2 2) := by
    refine ⟨isCompact_boxAggregateSpace 2 2, ?_⟩
    rintro σ ⟨x, hx, rfl⟩ k
    have hx0 := (hx 0 (Set.mem_univ 0) k)
    have hx1 := (hx 1 (Set.mem_univ 1) k)
    rw [affinePriceGame_aggregate]
    dsimp only [agg]
    change 0 ≤ x 0 k + x 1 k ∧ x 0 k + x 1 k ≤ 2
    exact ⟨by linarith [hx0.1, hx1.1], by linarith [hx0.2, hx1.2]⟩
  refine ⟨hG, hXσ, ?_, ?_⟩
  · exact G.exists_isStrategicallyRobustWardropEquilibrium hG hXσ (by norm_num) (by norm_num)
  · exact isLeast_affineDualObjectiveReal X agg α β (by norm_num) (1 / 2) 0 x₀ zero_lt_one σ₀

end Example1Duality

end Papers.arxiv_2604_23669

end

end


