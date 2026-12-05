module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Lorena Bociu, Birgit Jacob
   and Kirsten Morris, "On Solvability of Irregular Infinite-Dimensional Differential-Algebraic
   Equations", arXiv:2611.12721 (v1), https://arxiv.org/abs/2611.12721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2611_12721.Defs

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Wellposedness of Irregular Dissipative Infinite-Dimensional DAEs

This module formalizes the main generation theorem, Showalter equivalence, block-operator setting,
erratum counterexample and repaired Corollary 1, and irregular `ℓ²` example from Section 2 of
`arXiv:2611.12721v1`.

## Main declarations

* `Papers.arxiv_2611_12721.reducedOp_generatesContractionSemigroup`: Theorem 1.
* `Papers.arxiv_2611_12721.showalter_kernel_iff`: Lemma 1.
* `Papers.arxiv_2611_12721.showalter_range_iff`: Remark 1 range equivalence.
* `Papers.arxiv_2611_12721.blockE`, `Papers.arxiv_2611_12721.blockQ`: block operators
  (`\eqref{block-operators}`).
* `Papers.arxiv_2611_12721.comparison_zwart_counterexample`: counterexample to literal
  Corollary 1 showing `IsRegularPair` does not force `1 ∈ ρ(E, A)`.
* `Papers.arxiv_2611_12721.comparison_zwart_repaired`: repaired Corollary 1 assuming
  `∃ s₀, 0 < s₀.re ∧ s₀ ∈ ρ(E, A Q)`.
* `Papers.arxiv_2611_12721.example_ell2_irregular`: `ℓ² × ℓ²` irregular example generating a
  contraction semigroup.

## Source correspondence

* `Manuscript.tex` (`arXiv:2611.12721v1`), lines 315--463.

## Formalization Notes

* Corollary 1 in `arXiv:2611.12721v1` omits the hypothesis
  `∃ s₀ ∈ ρ(E, AQ)` with `Re s₀ > 0` (witnessed by `comparison_zwart_counterexample` and
  repaired in `comparison_zwart_repaired`).
-/

public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2611_12721

/-! ### Theorem 1: Generation of a contraction semigroup by the reduced operator -/

section Theorem1

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

/-- **Theorem 1**: under closed range of `E`, positivity of `Q* E`,
dissipativity of `Q* A Q` on `D`, `X₂ ∩ D = {0}`, and `ran E ⊆ ran(E - A Q)`, the reduced
operator `A_r` generates a contraction semigroup on `(X₁, ⟨·, ·⟩_{X₁})`. -/
theorem reducedOp_generatesContractionSemigroup (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hdiss : ∀ x : X, (hx : x ∈ constrainedDom E Q A) →
      (⟪(Q : X →L[ℂ] Z).adjoint (A ⟨Q x, ((mem_constrainedDom_iff E Q A x).mp hx).1⟩),
        x⟫_ℂ).re ≤ 0)
    (hker : algSubspace E ⊓ constrainedDom E Q A = ⊥)
    (hrange : ∀ y : X, ∃ x : X, ∃ hx : Q x ∈ A.domain, E x - A ⟨Q x, hx⟩ = E y) :
    GeneratesContractionSemigroup (reducedOp E Q A hEclosed hEQ hker) := by
  have _ : CompleteSpace (dynSubspace E Q) :=
    (isClosed_dynSubspace E Q hEclosed).completeSpace_coe
  refine (hilbert_lumer_phillips (reducedOp E Q A hEclosed hEQ hker)).mpr ⟨?_, ?_⟩
  · intro x₁
    obtain ⟨x₂, hx₂, hxD⟩ :=
      (mem_reducedDom_iff E Q A hEclosed hEQ (x₁ : DynSpace E Q hEclosed hEQ)).mp
        ((reducedOp_domain E Q A hEclosed hEQ hker) ▸ x₁.2)
    have hEq := reducedOp_apply_eq E Q A hEclosed hEQ hker x₁ hx₂ hxD
    have hinner :
        ⟪reducedOp E Q A hEclosed hEQ hker x₁, (x₁ : DynSpace E Q hEclosed hEQ)⟫_ℂ =
          ⟪(Q : X →L[ℂ] Z).adjoint
              (A ⟨Q ((x₁.1.val : X) + x₂),
                ((mem_constrainedDom_iff E Q A _).mp hxD).1⟩),
            (x₁.1.val : X) + x₂⟫_ℂ := by
      rw [EnergySpace.inner_eq, ← (tildeE_isPositive E Q hEQ).inner_left_eq_inner_right,
        hEq, Submodule.coe_inner]
      have horth :
          ⟪(Q : X →L[ℂ] Z).adjoint
              (A ⟨Q ((x₁.1.val : X) + x₂),
                ((mem_constrainedDom_iff E Q A _).mp hxD).1⟩),
            x₂⟫_ℂ = 0 := by
        have hmem :
            (Q : X →L[ℂ] Z).adjoint
                (A ⟨Q ((x₁.1.val : X) + x₂),
                  ((mem_constrainedDom_iff E Q A _).mp hxD).1⟩) ∈
              (algSubspace E)ᗮ := by
          rw [← dynSubspace_eq_algSubspace_orthogonal E Q hEclosed hEQ]
          exact ((mem_constrainedDom_iff E Q A _).mp hxD).2
        exact inner_eq_zero_symm.mp (hmem x₂ hx₂)
      rw [inner_add_right, horth, add_zero]
    rw [hinner]
    exact hdiss ((x₁.1.val : X) + x₂) hxD
  · intro y₁
    obtain ⟨x, hxDom, hEq⟩ := hrange (y₁.val : X)
    have hsup : x ∈ dynSubspace E Q ⊔ algSubspace E := by
      rw [dynSubspace_sup_algSubspace E Q hEclosed hEQ]
      exact Submodule.mem_top
    obtain ⟨x₁, hx₁, x₂, hx₂, hxsum⟩ := Submodule.mem_sup.mp hsup
    have hEx₂ : E x₂ = 0 := (mem_algSubspace_iff E x₂).mp hx₂
    have hEx : E x = E x₁ := by rw [← hxsum, map_add, hEx₂, add_zero]
    have hQAx :
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x, hxDom⟩) =
          (Q : X →L[ℂ] Z).adjoint (E (x₁ - (y₁.val : X))) := by
      have hsub : A ⟨Q x, hxDom⟩ = E x - E (y₁.val : X) := by rw [← hEq]; abel
      rw [hsub, hEx, ← map_sub, map_sub, map_sub]
    have hxDyn : (Q : X →L[ℂ] Z).adjoint (A ⟨Q x, hxDom⟩) ∈ dynSubspace E Q := by
      rw [hQAx]
      have hmem :
          (Q : X →L[ℂ] Z).adjoint (E (x₁ - (y₁.val : X))) ∈
            LinearMap.range ((Q : X →L[ℂ] Z).adjoint ∘L E : X →ₗ[ℂ] X) :=
        ⟨x₁ - (y₁.val : X), rfl⟩
      rwa [← dynSubspace_def] at hmem
    have hxDom' : Q (x₁ + x₂) ∈ A.domain := by rw [hxsum]; exact hxDom
    have hxD : x₁ + x₂ ∈ constrainedDom E Q A := by
      rw [mem_constrainedDom_iff]
      refine ⟨hxDom', ?_⟩
      have hdomEq : (⟨Q (x₁ + x₂), hxDom'⟩ : A.domain) = ⟨Q x, hxDom⟩ :=
        Subtype.ext (by dsimp only; rw [hxsum])
      rw [hdomEq]
      exact hxDyn
    let x₁E : DynSpace E Q hEclosed hEQ := ⟨⟨x₁, hx₁⟩⟩
    have hx₁Dom : x₁E ∈ (reducedOp E Q A hEclosed hEQ hker).domain := by
      rw [reducedOp_domain, mem_reducedDom_iff]
      exact ⟨x₂, hx₂, hxD⟩
    refine ⟨⟨x₁E, hx₁Dom⟩, ?_⟩
    apply EnergySpace.ext
    apply (tildeE_bijective E Q hEclosed hEQ).1
    rw [EnergySpace.val_sub, map_sub,
      reducedOp_apply_eq E Q A hEclosed hEQ hker ⟨x₁E, hx₁Dom⟩ hx₂ hxD]
    apply Subtype.ext
    rw [Submodule.coe_sub, coe_tildeE_apply, coe_tildeE_apply]
    have hdomEq :
        (⟨Q ((x₁E.val : X) + x₂), ((mem_constrainedDom_iff E Q A _).mp hxD).1⟩ : A.domain) =
          ⟨Q x, hxDom⟩ :=
      Subtype.ext (by dsimp only; rw [← hxsum])
    change (Q : X →L[ℂ] Z).adjoint (E x₁) -
        (Q : X →L[ℂ] Z).adjoint
          (A ⟨Q ((x₁E.val : X) + x₂), ((mem_constrainedDom_iff E Q A _).mp hxD).1⟩) =
      (Q : X →L[ℂ] Z).adjoint (E (y₁.val : X))
    rw [hdomEq, hQAx, map_sub, map_sub]
    abel

end Theorem1

/-! ### Lemma 1 and Remark 1: Comparison with Showalter -/

section Showalter

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- **Lemma 1**: for `Q = I`, the kernel condition
`X₂ ∩ D = {0}` of Theorem 1 is equivalent to Showalter's two kernel conditions
`X₂ ∩ D ⊆ ker A` and `X₂ ∩ ker A = {0}`. -/
theorem showalter_kernel_iff (E : X →L[ℂ] X) (A : X →ₗ.[ℂ] X) :
    algSubspace E ⊓ constrainedDom E (ContinuousLinearEquiv.refl ℂ X) A = ⊥ ↔
      (∀ x ∈ algSubspace E, (hx : x ∈ constrainedDom E (ContinuousLinearEquiv.refl ℂ X) A) →
        A ⟨x, ((mem_constrainedDom_iff E (ContinuousLinearEquiv.refl ℂ X) A x).mp hx).1⟩ = 0) ∧
      (∀ x ∈ algSubspace E, (hx : x ∈ A.domain) → A ⟨x, hx⟩ = 0 → x = 0) := by
  let Q := ContinuousLinearEquiv.refl ℂ X
  constructor
  · intro hbot
    refine ⟨?_, ?_⟩
    · intro x hx2 hxD
      have hmem : x ∈ algSubspace E ⊓ constrainedDom E Q A := ⟨hx2, hxD⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 : (⟨x, ((mem_constrainedDom_iff E Q A x).mp hxD).1⟩ : A.domain) = 0 :=
        Subtype.ext hmem
      rw [h0, A.map_zero]
    · intro x hx2 hxdom hAx
      have hxD : x ∈ constrainedDom E Q A := by
        rw [mem_constrainedDom_iff]
        refine ⟨hxdom, ?_⟩
        change (Q : X →L[ℂ] X).adjoint (A ⟨x, hxdom⟩) ∈ dynSubspace E Q
        rw [hAx, map_zero]
        exact (dynSubspace E Q).zero_mem
      have hmem : x ∈ algSubspace E ⊓ constrainedDom E Q A := ⟨hx2, hxD⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
  · rintro ⟨h1, h2⟩
    rw [Submodule.eq_bot_iff]
    intro x ⟨hx2, hxD⟩
    exact h2 x hx2 ((mem_constrainedDom_iff E Q A x).mp hxD).1 (h1 x hx2 hxD)

/-- **Remark 1**: for `Q = I`, `ran E ⊆ ran(E - A)` is equivalent to surjectivity of
`E - A : D → ran E`, where `D = {x ∈ D(A) : A x ∈ ran E}`. -/
theorem showalter_range_iff (E : X →L[ℂ] X) (A : X →ₗ.[ℂ] X) :
    (∀ y : X, ∃ x : X, ∃ hx : x ∈ A.domain, E x - A ⟨x, hx⟩ = E y) ↔
      (∀ z ∈ LinearMap.range (E : X →ₗ[ℂ] X), ∃ x : X,
        ∃ hx : x ∈ constrainedDom E (ContinuousLinearEquiv.refl ℂ X) A,
        E x - A ⟨x, ((mem_constrainedDom_iff E (ContinuousLinearEquiv.refl ℂ X) A x).mp hx).1⟩ =
          z) := by
  let Q := ContinuousLinearEquiv.refl ℂ X
  have hdyeq : dynSubspace E Q = LinearMap.range (E : X →ₗ[ℂ] X) := by
    have hQid : (Q : X →L[ℂ] X) = ContinuousLinearMap.id ℂ X := rfl
    rw [dynSubspace_def, hQid, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp]
  constructor
  · intro hrange z hz
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨x, hxdom, hEq⟩ := hrange y
    have hAx : A ⟨x, hxdom⟩ ∈ dynSubspace E Q := by
      rw [hdyeq]
      have hsub : A ⟨x, hxdom⟩ = E (x - y) := by rw [map_sub, ← hEq]; abel
      rw [hsub]
      exact ⟨x - y, rfl⟩
    have hxD : x ∈ constrainedDom E Q A := by
      rw [mem_constrainedDom_iff]
      refine ⟨hxdom, ?_⟩
      have hQid : (Q : X →L[ℂ] X) = ContinuousLinearMap.id ℂ X := rfl
      change (Q : X →L[ℂ] X).adjoint (A ⟨x, hxdom⟩) ∈ dynSubspace E Q
      rw [hQid, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
      exact hAx
    exact ⟨x, hxD, hEq⟩
  · intro hsurj y
    obtain ⟨x, hxD, hEq⟩ := hsurj (E y) ⟨y, rfl⟩
    exact ⟨x, ((mem_constrainedDom_iff E Q A x).mp hxD).1, hEq⟩

end Showalter

/-! ### Block operator setting (`\eqref{block-operators}`, Remark 2) -/

section BlockSetting

/-- Block operator `E = diag(E₁, 0)` on `WithLp 2 (X₁ × X₂)` (`\eqref{block-operators}`). -/
def blockE {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] (E₁ : X₁ →L[ℂ] X₁) :
    WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).symm.toContinuousLinearMap).comp
    ((E₁.prodMap (0 : X₂ →L[ℂ] X₂)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).toContinuousLinearMap)

theorem blockE_def {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] (E₁ : X₁ →L[ℂ] X₁) :
    blockE (X₂ := X₂) E₁ =
      ((WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).symm.toContinuousLinearMap).comp
        ((E₁.prodMap (0 : X₂ →L[ℂ] X₂)).comp
          (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).toContinuousLinearMap) := by
  rfl

@[simp]
theorem blockE_fst {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] (E₁ : X₁ →L[ℂ] X₁)
    (p : WithLp 2 (X₁ × X₂)) :
    (blockE (X₂ := X₂) E₁ p).fst = E₁ p.fst := by
  rfl

@[simp]
theorem blockE_snd {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] (E₁ : X₁ →L[ℂ] X₁)
    (p : WithLp 2 (X₁ × X₂)) :
    (blockE (X₂ := X₂) E₁ p).snd = 0 := by
  rfl

/-- Block isomorphism `Q = diag(Q₁, Q₂)` on `WithLp 2 (X₁ × X₂)` (`\eqref{block-operators}`). -/
def blockQ {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂]
    (Q₁ : X₁ ≃L[ℂ] X₁) (Q₂ : X₂ ≃L[ℂ] X₂) :
    WithLp 2 (X₁ × X₂) ≃L[ℂ] WithLp 2 (X₁ × X₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).trans
    ((Q₁.prodCongr Q₂).trans (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).symm)

theorem blockQ_def {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂]
    (Q₁ : X₁ ≃L[ℂ] X₁) (Q₂ : X₂ ≃L[ℂ] X₂) :
    blockQ Q₁ Q₂ =
      (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).trans
        ((Q₁.prodCongr Q₂).trans (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).symm) := by
  rfl

@[simp]
theorem blockQ_fst {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂]
    (Q₁ : X₁ ≃L[ℂ] X₁) (Q₂ : X₂ ≃L[ℂ] X₂) (p : WithLp 2 (X₁ × X₂)) :
    (blockQ Q₁ Q₂ p).fst = Q₁ p.fst := by
  rfl

@[simp]
theorem blockQ_snd {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂]
    (Q₁ : X₁ ≃L[ℂ] X₁) (Q₂ : X₂ ≃L[ℂ] X₂) (p : WithLp 2 (X₁ × X₂)) :
    (blockQ Q₁ Q₂ p).snd = Q₂ p.snd := by
  rfl

@[simp]
theorem blockQ_symm_fst {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂]
    (Q₁ : X₁ ≃L[ℂ] X₁) (Q₂ : X₂ ≃L[ℂ] X₂) (p : WithLp 2 (X₁ × X₂)) :
    ((blockQ Q₁ Q₂).symm p).fst = Q₁.symm p.fst := by
  rfl

@[simp]
theorem blockQ_symm_snd {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂]
    (Q₁ : X₁ ≃L[ℂ] X₁) (Q₂ : X₂ ≃L[ℂ] X₂) (p : WithLp 2 (X₁ × X₂)) :
    ((blockQ Q₁ Q₂).symm p).snd = Q₂.symm p.snd := by
  rfl

@[simp]
theorem blockQ_adjoint_fst {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [CompleteSpace X₁] [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] [CompleteSpace X₂]
    (Q₁ : X₁ ≃L[ℂ] X₁) (Q₂ : X₂ ≃L[ℂ] X₂) (p : WithLp 2 (X₁ × X₂)) :
    ((blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)).adjoint p).fst =
      (Q₁ : X₁ →L[ℂ] X₁).adjoint p.fst := by
  refine ext_inner_left ℂ fun u ↦ ?_
  have h := ContinuousLinearMap.adjoint_inner_right
    (blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂))
    (WithLp.toLp 2 (u, (0 : X₂))) p
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, ContinuousLinearEquiv.coe_coe,
    WithLp.toLp_fst, WithLp.toLp_snd, blockQ_fst, blockQ_snd, map_zero, inner_zero_left,
    add_zero] at h
  rw [h, ContinuousLinearMap.adjoint_inner_right]
  rfl

@[simp]
theorem blockQ_adjoint_snd {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [CompleteSpace X₁] [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] [CompleteSpace X₂]
    (Q₁ : X₁ ≃L[ℂ] X₁) (Q₂ : X₂ ≃L[ℂ] X₂) (p : WithLp 2 (X₁ × X₂)) :
    ((blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)).adjoint p).snd =
      (Q₂ : X₂ →L[ℂ] X₂).adjoint p.snd := by
  refine ext_inner_left ℂ fun v ↦ ?_
  have h := ContinuousLinearMap.adjoint_inner_right
    (blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂))
    (WithLp.toLp 2 ((0 : X₁), v)) p
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, ContinuousLinearEquiv.coe_coe,
    WithLp.toLp_fst, WithLp.toLp_snd, blockQ_fst, blockQ_snd, map_zero, inner_zero_left,
    zero_add] at h
  rw [h, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- If `E₁` is boundedly invertible, then `ran(blockE E₁) = {p | p.snd = 0}` is closed. -/
theorem isClosed_range_blockE {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [CompleteSpace X₁] [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂]
    {E₁ : X₁ →L[ℂ] X₁} (hE₁ : IsUnit E₁) :
    IsClosed (LinearMap.range (blockE (X₂ := X₂) E₁ :
      WithLp 2 (X₁ × X₂) →ₗ[ℂ] WithLp 2 (X₁ × X₂)) : Set (WithLp 2 (X₁ × X₂))) := by
  have hbij : Function.Bijective E₁ := ContinuousLinearMap.isUnit_iff_bijective.mp hE₁
  have hset :
      (LinearMap.range (blockE (X₂ := X₂) E₁ :
          WithLp 2 (X₁ × X₂) →ₗ[ℂ] WithLp 2 (X₁ × X₂)) : Set (WithLp 2 (X₁ × X₂))) =
        (WithLp.sndL 2 ℂ X₁ X₂) ⁻¹' {0} := by
    ext p
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_preimage, Set.mem_singleton_iff, WithLp.sndL_apply]
    constructor
    · rintro ⟨q, rfl⟩; exact blockE_snd E₁ q
    · intro hp
      obtain ⟨u₁, hu₁⟩ := hbij.2 p.fst
      refine ⟨WithLp.toLp 2 (u₁, (0 : X₂)), ?_⟩
      exact (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective
        (Prod.ext hu₁ hp.symm)
  rw [hset]
  exact isClosed_singleton.preimage (WithLp.sndL 2 ℂ X₁ X₂).continuous

/-- If `Q₁* E₁` is positive, then `(blockQ Q₁ Q₂)* (blockE E₁)` is positive. -/
theorem blockQ_adjoint_comp_blockE_isPositive {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [InnerProductSpace ℂ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂]
    [InnerProductSpace ℂ X₂] [CompleteSpace X₂] {E₁ : X₁ →L[ℂ] X₁} {Q₁ : X₁ ≃L[ℂ] X₁}
    {Q₂ : X₂ ≃L[ℂ] X₂} (hEQ₁ : ((Q₁ : X₁ →L[ℂ] X₁).adjoint ∘L E₁).IsPositive) :
    (((blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)).adjoint) ∘L
      blockE (X₂ := X₂) E₁).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, blockQ_adjoint_fst,
      blockQ_adjoint_snd, blockE_fst, blockE_snd, map_zero, inner_zero_left, inner_zero_right,
      add_zero]
    exact hEQ₁.inner_left_eq_inner_right p.fst q.fst
  · simp only [ContinuousLinearMap.comp_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst,
      WithLp.ofLp_snd, blockQ_adjoint_fst, blockQ_adjoint_snd, blockE_fst, blockE_snd, map_zero,
      inner_zero_left, add_zero]
    exact hEQ₁.inner_nonneg_left p.fst

private theorem isUnit_adjoint_continuousLinearEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Q : H ≃L[ℂ] H) :
    IsUnit (Q : H →L[ℂ] H).adjoint := by
  refine ⟨⟨(Q : H →L[ℂ] H).adjoint, (Q.symm : H →L[ℂ] H).adjoint, ?_, ?_⟩, rfl⟩
  · change (Q : H →L[ℂ] H).adjoint ∘L (Q.symm : H →L[ℂ] H).adjoint = ContinuousLinearMap.id ℂ H
    rw [← ContinuousLinearMap.adjoint_comp]
    have hcomp : (Q.symm : H →L[ℂ] H) ∘L (Q : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H := by
      ext u; simp
    rw [hcomp, ContinuousLinearMap.adjoint_id]
  · change (Q.symm : H →L[ℂ] H).adjoint ∘L (Q : H →L[ℂ] H).adjoint = ContinuousLinearMap.id ℂ H
    rw [← ContinuousLinearMap.adjoint_comp]
    have hcomp : (Q : H →L[ℂ] H) ∘L (Q.symm : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H := by
      ext u; simp
    rw [hcomp, ContinuousLinearMap.adjoint_id]

theorem mem_dynSubspace_block_iff {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [InnerProductSpace ℂ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂]
    [InnerProductSpace ℂ X₂] [CompleteSpace X₂] {E₁ : X₁ →L[ℂ] X₁} (hE₁ : IsUnit E₁)
    (Q₁ : X₁ ≃L[ℂ] X₁) (Q₂ : X₂ ≃L[ℂ] X₂) (p : WithLp 2 (X₁ × X₂)) :
    p ∈ dynSubspace (blockE (X₂ := X₂) E₁) (blockQ Q₁ Q₂) ↔ p.snd = 0 := by
  rw [dynSubspace_def]
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  constructor
  · rintro ⟨q, rfl⟩
    simp only [blockQ_adjoint_snd, blockE_snd, map_zero]
  · intro hp
    have hunit : IsUnit ((Q₁ : X₁ →L[ℂ] X₁).adjoint ∘L E₁) :=
      (isUnit_adjoint_continuousLinearEquiv Q₁).mul hE₁
    have hbij : Function.Bijective ((Q₁ : X₁ →L[ℂ] X₁).adjoint ∘L E₁) :=
      ContinuousLinearMap.isUnit_iff_bijective.mp hunit
    obtain ⟨u₁, hu₁⟩ := hbij.2 p.fst
    refine ⟨WithLp.toLp 2 (u₁, (0 : X₂)), ?_⟩
    refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective (Prod.ext ?_ ?_)
    · simpa [WithLp.ofLp_fst] using hu₁
    · simp only [WithLp.prodContinuousLinearEquiv_apply, WithLp.ofLp_snd, blockQ_adjoint_snd,
        blockE_snd, map_zero, hp]

theorem dynSubspace_block {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [CompleteSpace X₁] [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] [CompleteSpace X₂]
    {E₁ : X₁ →L[ℂ] X₁} (hE₁ : IsUnit E₁) (Q₁ : X₁ ≃L[ℂ] X₁) (Q₂ : X₂ ≃L[ℂ] X₂) :
    dynSubspace (blockE (X₂ := X₂) E₁) (blockQ Q₁ Q₂) =
      LinearMap.ker (WithLp.sndL 2 ℂ X₁ X₂ : WithLp 2 (X₁ × X₂) →ₗ[ℂ] X₂) := by
  ext p
  rw [mem_dynSubspace_block_iff hE₁ Q₁ Q₂]
  rfl

theorem mem_algSubspace_block_iff {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [InnerProductSpace ℂ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂]
    [InnerProductSpace ℂ X₂]
    {E₁ : X₁ →L[ℂ] X₁} (hE₁ : IsUnit E₁) (p : WithLp 2 (X₁ × X₂)) :
    p ∈ algSubspace (blockE (X₂ := X₂) E₁) ↔ p.fst = 0 := by
  rw [mem_algSubspace_iff]
  have hinj : Function.Injective E₁ := (ContinuousLinearMap.isUnit_iff_bijective.mp hE₁).1
  constructor
  · intro hp
    have hfst := congrArg WithLp.fst hp
    simp only [blockE_fst, WithLp.zero_fst] at hfst
    exact hinj (hfst.trans (map_zero E₁).symm)
  · intro hp
    refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective (Prod.ext ?_ ?_)
    · simp only [WithLp.prodContinuousLinearEquiv_apply, WithLp.ofLp_fst, blockE_fst, hp,
        map_zero, _root_.map_zero]; rfl
    · simp only [WithLp.prodContinuousLinearEquiv_apply, WithLp.ofLp_snd, blockE_snd,
        _root_.map_zero]; rfl

theorem algSubspace_block {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [CompleteSpace X₁] [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂]
    {E₁ : X₁ →L[ℂ] X₁} (hE₁ : IsUnit E₁) :
    algSubspace (blockE (X₂ := X₂) E₁) =
      LinearMap.ker (WithLp.fstL 2 ℂ X₁ X₂ : WithLp 2 (X₁ × X₂) →ₗ[ℂ] X₁) := by
  ext p
  rw [mem_algSubspace_block_iff hE₁]
  rfl

end BlockSetting

/-! ### Erratum counterexample and repaired Corollary 1 -/

section ComparisonZwart

/-- Precomposition of an unbounded operator `A : Z →ₗ.[ℂ] Z` with a bounded operator
`T : X →L[ℂ] Z`. -/
def precompCLM {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (A : Z →ₗ.[ℂ] Z) (T : X →L[ℂ] Z) :
    X →ₗ.[ℂ] Z where
  domain := A.domain.comap (T : X →ₗ[ℂ] Z)
  toFun := A.toFun.comp
    (((T : X →ₗ[ℂ] Z).domRestrict (A.domain.comap (T : X →ₗ[ℂ] Z))).codRestrict
      A.domain (fun x ↦ x.2))

theorem mem_precompCLM_domain_iff {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (A : Z →ₗ.[ℂ] Z) (T : X →L[ℂ] Z) (x : X) :
    x ∈ (precompCLM A T).domain ↔ T x ∈ A.domain := by
  rfl

@[simp]
theorem precompCLM_apply {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (A : Z →ₗ.[ℂ] Z) (T : X →L[ℂ] Z)
    (x : (precompCLM A T).domain) :
    precompCLM A T x = A ⟨T (x : X), (mem_precompCLM_domain_iff A T (x : X)).mp x.2⟩ := by
  rfl

private abbrev Ell2 := lp (fun _ : ℕ ↦ ℂ) 2

private lemma lp_summable_norm_sq (y : Ell2) : Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) := by
  have h0 : 0 < (2 : ℝ≥0∞).toReal := by simp
  have h := (lp.memℓp y).summable h0
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

private lemma lp_norm_sq_eq_tsum (y : Ell2) : ‖y‖ ^ 2 = ∑' n : ℕ, ‖y n‖ ^ 2 := by
  have h0 : 0 < (2 : ℝ≥0∞).toReal := by simp
  have h := lp.norm_rpow_eq_tsum h0 y
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

private def shiftSeq (y : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => y n

private lemma ell2Shift_memLp (y : Ell2) : Memℓp (shiftSeq y) 2 := by
  have hs : Summable (fun n : ℕ ↦ ‖shiftSeq y (n + 1)‖ ^ 2) := lp_summable_norm_sq y
  have hs' : Summable (fun n : ℕ ↦ ‖shiftSeq y n‖ ^ 2) := (summable_nat_add_iff 1).mp hs
  rw [memℓp_gen_iff (by simp)]
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hs'

private lemma ell2Shift_norm_sq (y : Ell2) :
    ‖(⟨shiftSeq y, ell2Shift_memLp y⟩ : Ell2)‖ ^ 2 = ‖y‖ ^ 2 := by
  let sy : Ell2 := ⟨shiftSeq y, ell2Shift_memLp y⟩
  rw [lp_norm_sq_eq_tsum sy, lp_norm_sq_eq_tsum y,
    Summable.tsum_eq_zero_add (lp_summable_norm_sq sy)]
  have hz : ‖sy 0‖ ^ 2 = 0 := by simp [sy, shiftSeq]
  rw [hz, zero_add]
  rfl

/-- Unilateral right shift on `ℓ²`. -/
private def ell2Shift : Ell2 →L[ℂ] Ell2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨shiftSeq y, ell2Shift_memLp y⟩
      map_add' := fun y₁ y₂ ↦ by
        ext n
        change shiftSeq (fun i ↦ y₁ i + y₂ i) n = shiftSeq y₁ n + shiftSeq y₂ n
        cases n <;> simp [shiftSeq]
      map_smul' := fun c y ↦ by
        ext n
        change shiftSeq (fun i ↦ c * y i) n = c * shiftSeq y n
        cases n <;> simp [shiftSeq] }
    1
    (fun y ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      exact (ell2Shift_norm_sq y).le)

private lemma ell2Shift_apply_zero (y : Ell2) : ell2Shift y 0 = 0 := by rfl

private lemma ell2Shift_apply_succ (y : Ell2) (n : ℕ) : ell2Shift y (n + 1) = y n := by rfl

private lemma ell2Shift_norm (y : Ell2) : ‖ell2Shift y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact ell2Shift_norm_sq y

private lemma id_sub_ell2Shift_injective :
    Function.Injective (ContinuousLinearMap.id ℂ Ell2 - ell2Shift) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  ext n
  induction n with
  | zero =>
    have h0 := congrArg (fun z : Ell2 ↦ z 0) hy
    simp only [sub_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
      ell2Shift_apply_zero, sub_zero, lp.coeFn_zero, Pi.zero_apply] at h0
    exact h0
  | succ k ih =>
    have hk := congrArg (fun z : Ell2 ↦ z (k + 1)) hy
    simp only [sub_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
      ell2Shift_apply_succ, lp.coeFn_zero, Pi.zero_apply] at hk
    rw [sub_eq_zero.mp hk, ih]
    simp

/-- **Erratum Counterexample to Corollary 1**:
On `X = ℓ² ⊕ ℂ`, `E = diag(I, 0)`, `Q = I`, there exists a closed, densely defined dissipative
operator `A` such that `X₂ ∩ D = {0}` and `(E, A)` is regular (`-1 ∈ ρ(E, A)`), yet
`(e₀, 0) ∉ ran(E - A)` (so `ran E ⊈ ran(E - A)` and the conclusion of Theorem 1's range
condition fails). -/
theorem comparison_zwart_counterexample :
    let X₁ := lp (fun _ : ℕ ↦ ℂ) 2
    let X := WithLp 2 (X₁ × ℂ)
    let E := blockE (X₂ := ℂ) (ContinuousLinearMap.id ℂ X₁)
    let Q := ContinuousLinearEquiv.refl ℂ X
    ∃ A : X →ₗ.[ℂ] X,
      A.IsClosed ∧
      Dense (A.domain : Set X) ∧
      (∀ x : A.domain, (⟪A x, (x : X)⟫_ℂ).re ≤ 0) ∧
      algSubspace E ⊓ constrainedDom E Q A = ⊥ ∧
      IsRegularPair E A ∧
      (-1 : ℂ) ∈ eResolventSet E A ∧
      (¬ ∃ x : X, ∃ hx : x ∈ A.domain,
        E x - A ⟨x, hx⟩ = WithLp.toLp 2 (lp.single 2 0 (1 : ℂ), (0 : ℂ))) ∧
      (¬ ∀ y : X, ∃ x : X, ∃ hx : x ∈ A.domain, E x - A ⟨x, hx⟩ = E y) := by
  let X₁ := Ell2
  let X := WithLp 2 (X₁ × ℂ)
  let E := blockE (X₂ := ℂ) (ContinuousLinearMap.id ℂ X₁)
  let Q := ContinuousLinearEquiv.refl ℂ X
  let Tminus : X₁ →L[ℂ] X₁ := ContinuousLinearMap.id ℂ X₁ - ell2Shift
  let Tplus : X₁ →L[ℂ] X₁ := ContinuousLinearMap.id ℂ X₁ + ell2Shift
  have hTinj : Function.Injective Tminus := id_sub_ell2Shift_injective
  let domA : Submodule ℂ X :=
    (LinearMap.range (Tminus : X₁ →ₗ[ℂ] X₁)).comap (WithLp.fstL 2 ℂ X₁ ℂ : X →ₗ[ℂ] X₁)
  have hmem_domA : ∀ p : X, p ∈ domA ↔ ∃ y : X₁, Tminus y = p.fst := fun _ ↦ Iff.rfl
  let preY : domA → X₁ := fun p ↦ Classical.choose ((hmem_domA p.1).mp p.2)
  have hpreY : ∀ p : domA, Tminus (preY p) = p.1.fst :=
    fun p ↦ Classical.choose_spec ((hmem_domA p.1).mp p.2)
  have hpreY_unique : ∀ (p : domA) (y : X₁), Tminus y = p.1.fst → y = preY p :=
    fun p y hy ↦ hTinj (hy.trans (hpreY p).symm)
  let A : X →ₗ.[ℂ] X :=
    { domain := domA
      toFun :=
        { toFun := fun p ↦ WithLp.toLp 2 (Tplus (preY p), -p.1.snd)
          map_add' := fun p q ↦ by
            have hadd : preY (p + q) = preY p + preY q := by
              symm
              refine hpreY_unique (p + q) (preY p + preY q) ?_
              rw [map_add, hpreY p, hpreY q]
              rfl
            refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ ℂ).injective (Prod.ext ?_ ?_)
            · change Tplus (preY (p + q)) = Tplus (preY p) + Tplus (preY q)
              rw [hadd, map_add]
            · change -((p : X) + q).snd = -p.1.snd + -q.1.snd
              rw [WithLp.add_snd, neg_add]
          map_smul' := fun c p ↦ by
            have hsmul : preY (c • p) = c • preY p := by
              symm
              refine hpreY_unique (c • p) (c • preY p) ?_
              rw [map_smul, hpreY p]
              rfl
            refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ ℂ).injective (Prod.ext ?_ ?_)
            · change Tplus (preY (c • p)) = c • Tplus (preY p)
              rw [hsmul, map_smul]
            · change -(c • (p : X)).snd = c * -p.1.snd
              rw [WithLp.smul_snd, smul_eq_mul, mul_neg] } }
  have hA_eval : ∀ (y : X₁) (c : ℂ) (hp : WithLp.toLp 2 (Tminus y, c) ∈ A.domain),
      A ⟨WithLp.toLp 2 (Tminus y, c), hp⟩ = WithLp.toLp 2 (Tplus y, -c) := by
    intro y c hp
    have hy : preY ⟨WithLp.toLp 2 (Tminus y, c), hp⟩ = y :=
      (hpreY_unique ⟨WithLp.toLp 2 (Tminus y, c), hp⟩ y rfl).symm
    change WithLp.toLp 2 (Tplus (preY ⟨WithLp.toLp 2 (Tminus y, c), hp⟩),
        -(WithLp.toLp 2 (Tminus y, c)).snd) = WithLp.toLp 2 (Tplus y, -c)
    rw [hy]
    rfl
  have hm1 : (-1 : ℂ) ∈ eResolventSet E A := by
    let R : X →L[ℂ] X :=
      { toLinearMap :=
          { toFun := fun z ↦ WithLp.toLp 2 (Tminus (-(1 / 2 : ℂ) • z.fst), z.snd)
            map_add' := fun z₁ z₂ ↦ by
              refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ ℂ).injective (Prod.ext ?_ ?_)
              · change Tminus (-(1 / 2 : ℂ) • (z₁ + z₂).fst) =
                  Tminus (-(1 / 2 : ℂ) • z₁.fst) + Tminus (-(1 / 2 : ℂ) • z₂.fst)
                rw [WithLp.add_fst, smul_add, map_add]
              · change (z₁ + z₂).snd = z₁.snd + z₂.snd
                rw [WithLp.add_snd]
            map_smul' := fun c z ↦ by
              refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ ℂ).injective (Prod.ext ?_ ?_)
              · change Tminus (-(1 / 2 : ℂ) • (c • z).fst) =
                  c • Tminus (-(1 / 2 : ℂ) • z.fst)
                rw [WithLp.smul_fst, smul_comm, map_smul]
              · change (c • z).snd = c * z.snd
                rw [WithLp.smul_snd, smul_eq_mul] }
        cont := by
          refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ ℂ).symm.continuous.comp ?_
          refine Continuous.prodMk ?_ (WithLp.sndL 2 ℂ X₁ ℂ).continuous
          exact Tminus.continuous.comp
            (Continuous.const_smul (WithLp.fstL 2 ℂ X₁ ℂ).continuous (-(1 / 2 : ℂ))) }
    rw [mem_eResolventSet_iff]
    refine ⟨R, ⟨fun z ↦ ⟨-(1 / 2 : ℂ) • z.fst, rfl⟩, fun z ↦ ?_, fun x ↦ ?_⟩⟩
    · have hRfst : (R z).fst = Tminus (-(1 / 2 : ℂ) • z.fst) := rfl
      have hA : A ⟨R z, ⟨-(1 / 2 : ℂ) • z.fst, rfl⟩⟩ =
          WithLp.toLp 2 (Tplus (-(1 / 2 : ℂ) • z.fst), -z.snd) := by
        have hp' : R z = WithLp.toLp 2 (Tminus (-(1 / 2 : ℂ) • z.fst), z.snd) := rfl
        have hdom' : WithLp.toLp 2 (Tminus (-(1 / 2 : ℂ) • z.fst), z.snd) ∈ A.domain :=
          ⟨-(1 / 2 : ℂ) • z.fst, rfl⟩
        have hsub : (⟨R z, ⟨-(1 / 2 : ℂ) • z.fst, rfl⟩⟩ : A.domain) =
            ⟨WithLp.toLp 2 (Tminus (-(1 / 2 : ℂ) • z.fst), z.snd), hdom'⟩ :=
          Subtype.ext hp'
        rw [hsub]
        exact hA_eval (-(1 / 2 : ℂ) • z.fst) z.snd hdom'
      refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ ℂ).injective (Prod.ext ?_ ?_)
      · change (-1 : ℂ) • (E (R z)).fst - (A ⟨R z, ⟨-(1 / 2 : ℂ) • z.fst, rfl⟩⟩).fst = z.fst
        rw [blockE_fst, ContinuousLinearMap.id_apply, hRfst, hA, WithLp.toLp_fst]
        let u : X₁ := -(1 / 2 : ℂ) • z.fst
        change (-1 : ℂ) • (u - ell2Shift u) - (u + ell2Shift u) = z.fst
        rw [neg_one_smul,
          show -(u - ell2Shift u) - (u + ell2Shift u) = (-2 : ℂ) • u by
            rw [neg_smul, two_smul]; abel]
        dsimp only [u]
        rw [smul_smul]
        norm_num
      · change (-1 : ℂ) • (E (R z)).snd - (A ⟨R z, ⟨-(1 / 2 : ℂ) • z.fst, rfl⟩⟩).snd = z.snd
        rw [blockE_snd, smul_zero, zero_sub, hA, WithLp.toLp_snd, neg_neg]
    · let y := preY x
      have hA : A x = WithLp.toLp 2 (Tplus y, -x.1.snd) := rfl
      refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ ℂ).injective (Prod.ext ?_ ?_)
      · change Tminus (-(1 / 2 : ℂ) • ((-1 : ℂ) • (E (x : X)).fst - (A x).fst)) = x.1.fst
        rw [blockE_fst, ContinuousLinearMap.id_apply, ← hpreY x, hA, WithLp.toLp_fst]
        have hvec : (-(1 / 2 : ℂ) • ((-1 : ℂ) • Tminus y - Tplus y)) = y := by
          change -(1 / 2 : ℂ) • ((-1 : ℂ) • (y - ell2Shift y) - (y + ell2Shift y)) = y
          rw [neg_one_smul,
            show -(y - ell2Shift y) - (y + ell2Shift y) = (-2 : ℂ) • y by
              rw [neg_smul, two_smul]; abel,
            smul_smul]
          norm_num
        rw [hvec]
      · change ((-1 : ℂ) • (E (x : X)).snd - (A x).snd) = x.1.snd
        rw [blockE_snd, smul_zero, zero_sub, hA, WithLp.toLp_snd, neg_neg]
  have hnot_e0 : ¬ ∃ x : X, ∃ hx : x ∈ A.domain,
      E x - A ⟨x, hx⟩ = WithLp.toLp 2 (lp.single 2 0 (1 : ℂ), (0 : ℂ)) := by
    rintro ⟨p, hp, hEq⟩
    let y := preY ⟨p, hp⟩
    have hfst := congrArg (fun z : X ↦ z.fst 0) hEq
    have hA : A ⟨p, hp⟩ = WithLp.toLp 2 (Tplus y, -p.snd) := rfl
    have hE : (E p).fst = Tminus y := by
      rw [blockE_fst, ContinuousLinearMap.id_apply, ← hpreY ⟨p, hp⟩]
    change (E p).fst 0 - (A ⟨p, hp⟩).fst 0 = (lp.single 2 0 (1 : ℂ) : X₁) 0 at hfst
    rw [hE, hA, WithLp.toLp_fst, lp.single_apply_self] at hfst
    have h0 : (Tminus y).1 0 - (Tplus y).1 0 = 0 := by
      change (y 0 - ell2Shift y 0) - (y 0 + ell2Shift y 0) = 0
      rw [ell2Shift_apply_zero]
      ring
    rw [h0] at hfst
    exact zero_ne_one hfst
  refine ⟨A, ?_, ?_, ?_, ?_, (isRegularPair_def E A).mpr ⟨-1, hm1⟩, hm1, hnot_e0, ?_⟩
  · -- A.IsClosed
    rw [LinearPMap.IsClosed]
    let Φ : X × X →L[ℂ] X₁ × ℂ :=
      { toLinearMap :=
          { toFun := fun pq ↦
              (Tminus ((1 / 2 : ℂ) • (pq.1.fst + pq.2.fst)) - pq.1.fst,
                pq.1.snd + pq.2.snd)
            map_add' := fun a b ↦ Prod.ext
              (by
                change Tminus ((1 / 2 : ℂ) • ((a.1 + b.1).fst + (a.2 + b.2).fst)) -
                    (a.1 + b.1).fst =
                  (Tminus ((1 / 2 : ℂ) • (a.1.fst + a.2.fst)) - a.1.fst) +
                    (Tminus ((1 / 2 : ℂ) • (b.1.fst + b.2.fst)) - b.1.fst)
                rw [WithLp.add_fst, WithLp.add_fst,
                  show (a.1.fst + b.1.fst) + (a.2.fst + b.2.fst) =
                    (a.1.fst + a.2.fst) + (b.1.fst + b.2.fst) by abel,
                  smul_add, map_add]
                abel)
              (by
                change (a.1 + b.1).snd + (a.2 + b.2).snd =
                  (a.1.snd + a.2.snd) + (b.1.snd + b.2.snd)
                rw [WithLp.add_snd, WithLp.add_snd]
                ring)
            map_smul' := fun c a ↦ Prod.ext
              (by
                change Tminus ((1 / 2 : ℂ) • ((c • a.1).fst + (c • a.2).fst)) - (c • a.1).fst =
                  c • (Tminus ((1 / 2 : ℂ) • (a.1.fst + a.2.fst)) - a.1.fst)
                rw [WithLp.smul_fst, WithLp.smul_fst, ← smul_add, smul_comm (1 / 2 : ℂ) c,
                  map_smul, smul_sub])
              (by
                change (c • a.1).snd + (c • a.2).snd = c * (a.1.snd + a.2.snd)
                rw [WithLp.smul_snd, WithLp.smul_snd, smul_eq_mul, smul_eq_mul]
                ring) }
        cont := by
          refine Continuous.prodMk ?_ ?_
          · refine Continuous.sub ?_ (WithLp.fstL 2 ℂ X₁ ℂ).continuous.fst'
            refine Tminus.continuous.comp (Continuous.const_smul ?_ (1 / 2 : ℂ))
            exact (WithLp.fstL 2 ℂ X₁ ℂ).continuous.fst'.add
              (WithLp.fstL 2 ℂ X₁ ℂ).continuous.snd'
          · exact (WithLp.sndL 2 ℂ X₁ ℂ).continuous.fst'.add
              (WithLp.sndL 2 ℂ X₁ ℂ).continuous.snd' }
    have hgraph : (A.graph : Set (X × X)) = Φ ⁻¹' {(0, 0)} := by
      ext ⟨p, q⟩
      simp only [SetLike.mem_coe, A.mem_graph_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Prod.ext_iff]
      change (∃ x : domA, (x : X) = p ∧ WithLp.toLp 2 (Tplus (preY x), -x.1.snd) = q) ↔
        Tminus ((1 / 2 : ℂ) • (p.fst + q.fst)) - p.fst = 0 ∧ p.snd + q.snd = 0
      constructor
      · rintro ⟨x, rfl, rfl⟩
        have h1 : (1 / 2 : ℂ) • (x.1.fst + Tplus (preY x)) = preY x := by
          rw [← hpreY x]
          change (1 / 2 : ℂ) • ((preY x - ell2Shift (preY x)) +
              (preY x + ell2Shift (preY x))) = preY x
          rw [show (preY x - ell2Shift (preY x)) + (preY x + ell2Shift (preY x)) =
              (2 : ℂ) • preY x by rw [two_smul]; abel]
          rw [smul_smul]; norm_num
        refine ⟨?_, by simp⟩
        rw [WithLp.toLp_fst]
        change Tminus ((1 / 2 : ℂ) • (x.1.fst + Tplus (preY x))) - x.1.fst = 0
        rw [h1, hpreY x, sub_self]
      · rintro ⟨h1, h2⟩
        let y := (1 / 2 : ℂ) • (p.fst + q.fst)
        have hy : Tminus y = p.fst := sub_eq_zero.mp h1
        have hpdom : p ∈ domA := ⟨y, hy⟩
        refine ⟨⟨p, hpdom⟩, rfl, ?_⟩
        have hy' : preY ⟨p, hpdom⟩ = y := (hpreY_unique ⟨p, hpdom⟩ y hy).symm
        refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ ℂ).injective (Prod.ext ?_ ?_)
        · change Tplus (preY ⟨p, hpdom⟩) = q.fst
          rw [hy']
          change y + ell2Shift y = q.fst
          have hS : ell2Shift y = y - p.fst := by
            have hT : y - ell2Shift y = p.fst := hy
            rw [← hT]; abel
          rw [hS]
          have h2y : (2 : ℂ) • y = p.fst + q.fst := by
            dsimp only [y]; rw [smul_smul]; norm_num
          rw [show y + (y - p.fst) = (2 : ℂ) • y - p.fst by rw [two_smul]; abel, h2y]
          abel
        · change -p.snd = q.snd
          exact (eq_neg_of_add_eq_zero_right h2).symm
    rw [hgraph]
    exact isClosed_singleton.preimage Φ.continuous
  · -- Dense (A.domain : Set X)
    have horth : A.domainᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      have hz2 : z.snd = 0 := by
        have h0 : WithLp.toLp 2 ((0 : X₁), z.snd) ∈ A.domain := ⟨0, map_zero Tminus⟩
        have hinn := hz (WithLp.toLp 2 ((0 : X₁), z.snd)) h0
        rw [WithLp.prod_inner_apply] at hinn
        simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, inner_zero_left, zero_add] at hinn
        have hsq : ‖z.snd‖ ^ 2 = 0 := by
          have hre := congrArg Complex.re hinn
          rw [Complex.zero_re, ← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ] at hre
          exact hre
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hconst : ∀ n : ℕ, z.fst (n + 1) = z.fst n := by
        intro n
        let en : X₁ := lp.single 2 n (1 : ℂ)
        let p : X := WithLp.toLp 2 (Tminus en, (0 : ℂ))
        have hp : p ∈ A.domain := ⟨en, rfl⟩
        have hc : ⟪p, z⟫_ℂ = 0 := hz p hp
        rw [WithLp.prod_inner_apply] at hc
        simp only [p, WithLp.ofLp_fst, WithLp.ofLp_snd, inner_zero_left, add_zero] at hc
        have hsub : ⟪en, z.fst⟫_ℂ - ⟪ell2Shift en, z.fst⟫_ℂ = 0 := by
          simpa [Tminus, inner_sub_left] using hc
        have h1 : ⟪en, z.fst⟫_ℂ = z.fst n := by
          simpa [en, Complex.inner] using lp.inner_single_left (𝕜 := ℂ) n (1 : ℂ) z.fst
        have hS : ell2Shift en = (lp.single 2 (n + 1) (1 : ℂ) : X₁) := by
          ext m
          cases m with
          | zero => simp [ell2Shift_apply_zero, lp.single_apply]
          | succ k =>
            rw [ell2Shift_apply_succ, lp.single_apply, lp.single_apply]
            by_cases hkn : k = n <;> simp [hkn]
        have h2 : ⟪ell2Shift en, z.fst⟫_ℂ = z.fst (n + 1) := by
          rw [hS]
          simpa [Complex.inner] using lp.inner_single_left (𝕜 := ℂ) (n + 1) (1 : ℂ) z.fst
        rw [h1, h2] at hsub
        exact (sub_eq_zero.mp hsub).symm
      have hzall : ∀ n : ℕ, z.fst n = z.fst 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ k ih => rw [hconst k, ih]
      have hz1 : z.fst = 0 := by
        have h0lim := (lp_summable_norm_sq z.fst).tendsto_atTop_zero
        have hconst_norm : (fun n : ℕ ↦ ‖z.fst n‖ ^ 2) = fun _ ↦ ‖z.fst 0‖ ^ 2 := by
          ext n; rw [hzall n]
        rw [hconst_norm] at h0lim
        have hpow0 : ‖z.fst 0‖ ^ 2 = 0 :=
          (tendsto_nhds_unique h0lim tendsto_const_nhds).symm
        have hz0 : z.fst 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hpow0)
        ext n
        rw [hzall n, hz0, lp.coeFn_zero, Pi.zero_apply]
      exact (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ ℂ).injective (Prod.ext hz1 hz2)
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (Submodule.topologicalClosure_eq_top_iff.mpr horth)
  · -- Dissipative on A.domain
    intro p
    let y := preY p
    have hinner :
        ⟪A p, (p : X)⟫_ℂ = ⟪Tplus y, Tminus y⟫_ℂ + ⟪-p.1.snd, p.1.snd⟫_ℂ := by
      change ⟪WithLp.toLp 2 (Tplus y, -p.1.snd), (p : X)⟫_ℂ = _
      rw [WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
      change ⟪Tplus y, p.1.fst⟫_ℂ + ⟪-p.1.snd, p.1.snd⟫_ℂ = _
      rw [hpreY p]
    have h1re : (⟪Tplus y, Tminus y⟫_ℂ).re = 0 := by
      have hexp :
          ⟪Tplus y, Tminus y⟫_ℂ =
            ⟪y, y⟫_ℂ - ⟪y, ell2Shift y⟫_ℂ + ⟪ell2Shift y, y⟫_ℂ -
              ⟪ell2Shift y, ell2Shift y⟫_ℂ := by
        change ⟪y + ell2Shift y, y - ell2Shift y⟫_ℂ = _
        rw [inner_add_left, inner_sub_right, inner_sub_right]
        abel
      rw [hexp]
      simp only [Complex.sub_re, Complex.add_re]
      have hconj : (⟪ell2Shift y, y⟫_ℂ).re = (⟪y, ell2Shift y⟫_ℂ).re := by
        rw [← inner_conj_symm y (ell2Shift y), Complex.conj_re]
      have hself1 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
        rw [← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ]
      have hself2 : (⟪ell2Shift y, ell2Shift y⟫_ℂ).re = ‖ell2Shift y‖ ^ 2 := by
        rw [← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ]
      rw [hconj, hself1, hself2, ell2Shift_norm]
      ring
    have h2re : (⟪-p.1.snd, p.1.snd⟫_ℂ).re ≤ 0 := by
      rw [inner_neg_left, Complex.neg_re]
      have hnonneg : 0 ≤ (⟪p.1.snd, p.1.snd⟫_ℂ).re := by
        rw [← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ]
        exact sq_nonneg _
      linarith
    rw [hinner, Complex.add_re, h1re, zero_add]
    exact h2re
  · -- algSubspace E ⊓ constrainedDom E Q A = ⊥
    rw [Submodule.eq_bot_iff]
    intro p ⟨hp2, hpD⟩
    have hpfst : p.fst = 0 := (mem_algSubspace_block_iff isUnit_one p).mp hp2
    obtain ⟨hpdom, hpDyn⟩ := (mem_constrainedDom_iff E Q A p).mp hpD
    have hQid : (Q : X →L[ℂ] X) = ContinuousLinearMap.id ℂ X := rfl
    have hAdyn : A ⟨p, hpdom⟩ ∈ dynSubspace E Q := by
      change (Q : X →L[ℂ] X).adjoint (A ⟨p, hpdom⟩) ∈ dynSubspace E Q at hpDyn
      rwa [hQid, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at hpDyn
    have hAsnd : (A ⟨p, hpdom⟩).snd = 0 := by
      have hQblk :
          Q = blockQ (ContinuousLinearEquiv.refl ℂ X₁) (ContinuousLinearEquiv.refl ℂ ℂ) := by
        ext
        rfl
      rw [hQblk] at hAdyn
      exact (mem_dynSubspace_block_iff isUnit_one _ _ _).mp hAdyn
    have hpsnd : p.snd = 0 := by
      change -(⟨p, hpdom⟩ : domA).1.snd = 0 at hAsnd
      exact neg_eq_zero.mp hAsnd
    exact (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ ℂ).injective (Prod.ext hpfst hpsnd)
  · -- ¬ ∀ y, ∃ x ∈ D(A), E x - A x = E y
    intro hrange
    let e0 : X := WithLp.toLp 2 (lp.single 2 0 (1 : ℂ), (0 : ℂ))
    obtain ⟨p, hp, hEq⟩ := hrange e0
    have hEe0 : E e0 = e0 :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ ℂ).injective (Prod.ext rfl rfl)
    rw [hEe0] at hEq
    exact hnot_e0 ⟨p, hp, hEq⟩

private lemma eResolventSet_step {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) {s t : ℂ} (hs : s ∈ eResolventSet E A)
    (hlt : ‖t - s‖ * ‖leftEResolvent E A s‖ < 1) :
    t ∈ eResolventSet E A := by
  let Rs := eResolvent E A s
  let T : Z →L[ℂ] Z := (t - s) • leftEResolvent E A s
  have hTnorm : ‖T‖ < 1 := by
    calc ‖T‖ = ‖t - s‖ * ‖leftEResolvent E A s‖ := norm_smul (t - s) _
      _ < 1 := hlt
  let u : (Z →L[ℂ] Z)ˣ := Units.oneSub (-T) (by simpa [norm_neg] using hTnorm)
  let Uinv : Z →L[ℂ] Z := (u⁻¹ : (Z →L[ℂ] Z)ˣ)
  have hu_val : (u : Z →L[ℂ] Z) = ContinuousLinearMap.id ℂ Z + T := by
    change (u : Z →L[ℂ] Z) = 1 + T
    rw [Units.val_oneSub, sub_neg_eq_add]
  have huUinv : ∀ z : Z, (u : Z →L[ℂ] Z) (Uinv z) = z :=
    fun z ↦ congrArg (fun f : Z →L[ℂ] Z ↦ f z) (Units.mul_inv u)
  have hUinvu : ∀ z : Z, Uinv ((u : Z →L[ℂ] Z) z) = z :=
    fun z ↦ congrArg (fun f : Z →L[ℂ] Z ↦ f z) (Units.inv_mul u)
  rw [mem_eResolventSet_iff]
  refine ⟨Rs.comp Uinv, ⟨fun z ↦ eResolvent_mem_domain hs (Uinv z), fun z ↦ ?_, fun x ↦ ?_⟩⟩
  · let w := Uinv z
    have hw : w + (t - s) • E (Rs w) = z := by
      have h := huUinv z
      rw [hu_val] at h
      simpa [T, leftEResolvent_apply, Rs] using h
    have hs_eq := smul_map_eResolvent_sub hs w
    calc
      t • E (Rs w) - A ⟨Rs w, eResolvent_mem_domain hs w⟩
          = (s • E (Rs w) - A ⟨Rs w, eResolvent_mem_domain hs w⟩) + (t - s) • E (Rs w) := by
            rw [sub_smul]; abel
      _ = w + (t - s) • E (Rs w) := by rw [hs_eq]
      _ = z := hw
  · have hu_apply :
        (u : Z →L[ℂ] Z) (s • E (x : X) - A x) = t • E (x : X) - A x := by
      rw [hu_val]
      simp only [add_apply, ContinuousLinearMap.id_apply, T, smul_apply, leftEResolvent_apply]
      rw [eResolvent_smul_sub_apply hs x, sub_smul]
      abel
    calc
      Rs (Uinv (t • E (x : X) - A x))
          = Rs (Uinv ((u : Z →L[ℂ] Z) (s • E (x : X) - A x))) := by rw [hu_apply]
      _ = Rs (s • E (x : X) - A x) := by rw [hUinvu]
      _ = (x : X) := eResolvent_smul_sub_apply hs x

private lemma quadratic_root_bound {a b d t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hineq : a * t ^ 2 ≤ b * t + d) :
    t ≤ (b + Real.sqrt (a * d)) / a := by
  have h1 : (a * t - b / 2) ^ 2 ≤ (b / 2 + Real.sqrt (a * d)) ^ 2 := by
    have hsq : (a * t - b / 2) ^ 2 ≤ b ^ 2 / 4 + a * d := by
      have hmul : a * (a * t ^ 2) ≤ a * (b * t + d) := mul_le_mul_of_nonneg_left hineq ha.le
      linarith [show (a * t - b / 2) ^ 2 = a * (a * t ^ 2) - a * (b * t) + b ^ 2 / 4 by ring]
    have hsq2 : b ^ 2 / 4 + a * d ≤ (b / 2 + Real.sqrt (a * d)) ^ 2 := by
      have had : 0 ≤ a * d := mul_nonneg ha.le hd
      have hadd : 0 ≤ b * Real.sqrt (a * d) := mul_nonneg hb (Real.sqrt_nonneg _)
      calc b ^ 2 / 4 + a * d
          = b ^ 2 / 4 + (Real.sqrt (a * d)) ^ 2 := by rw [Real.sq_sqrt had]
        _ ≤ b ^ 2 / 4 + b * Real.sqrt (a * d) + (Real.sqrt (a * d)) ^ 2 := by linarith
        _ = (b / 2 + Real.sqrt (a * d)) ^ 2 := by ring
    exact hsq.trans hsq2
  have h2abs : |a * t - b / 2| ≤ b / 2 + Real.sqrt (a * d) := by
    have hrhs : 0 ≤ b / 2 + Real.sqrt (a * d) := by positivity
    rw [← abs_of_nonneg hrhs]
    exact sq_le_sq.mp h1
  have h2 : a * t - b / 2 ≤ b / 2 + Real.sqrt (a * d) := (abs_le.mp h2abs).2
  rw [le_div_iff₀ ha]
  linarith

private lemma leftEResolvent_norm_bound_block {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [InnerProductSpace ℂ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂]
    [InnerProductSpace ℂ X₂] [CompleteSpace X₂] {E₁ : X₁ →L[ℂ] X₁} {Q₁ : X₁ ≃L[ℂ] X₁}
    (Q₂ : X₂ ≃L[ℂ] X₂) (A : WithLp 2 (X₁ × X₂) →ₗ.[ℂ] WithLp 2 (X₁ × X₂))
    (c₁ : ℝ) (hc₁ : 0 < c₁)
    (hcoer : ∀ u : X₁, c₁ * ‖u‖ ^ 2 ≤ (⟪u, ((Q₁ : X₁ →L[ℂ] X₁).adjoint ∘L E₁) u⟫_ℂ).re)
    (hEQ₁ : ((Q₁ : X₁ →L[ℂ] X₁).adjoint ∘L E₁).IsPositive)
    (hdiss : ∀ z : A.domain, (⟪A z, (z : WithLp 2 (X₁ × X₂))⟫_ℂ).re ≤ 0)
    {s₀ s : ℂ} (hs₀ : s₀ ∈ eResolventSet (blockE (X₂ := X₂) E₁)
      (precompCLM A (blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂))))
    (hs : s ∈ eResolventSet (blockE (X₂ := X₂) E₁)
      (precompCLM A (blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂))))
    {δ Rbound : ℝ} (hδ : 0 < δ) (hsre : δ ≤ s.re) (hdist : ‖s₀ - s‖ ≤ Rbound) :
    ‖leftEResolvent (blockE (X₂ := X₂) E₁)
        (precompCLM A (blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂))) s‖ ≤
      ‖E₁‖ *
        ((‖(blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂))‖ * Rbound *
            ‖eResolvent (blockE (X₂ := X₂) E₁)
              (precompCLM A (blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂))) s₀‖ *
            ‖E₁‖ +
          Real.sqrt ((δ * c₁) *
            (‖(blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂))‖ *
              ‖eResolvent (blockE (X₂ := X₂) E₁)
                (precompCLM A (blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂))) s₀‖))) /
        (δ * c₁)) := by
  let X := WithLp 2 (X₁ × X₂)
  let E := blockE (X₂ := X₂) E₁
  let Q := blockQ Q₁ Q₂
  let AQ := precompCLM A (Q : X →L[ℂ] X)
  let Rs := eResolvent E AQ s
  let Rs₀ := eResolvent E AQ s₀
  have hEQ := blockQ_adjoint_comp_blockE_isPositive (X₂ := X₂) (Q₂ := Q₂) hEQ₁
  have hRnonneg : 0 ≤ Rbound := (norm_nonneg (s₀ - s)).trans hdist
  let M : ℝ :=
    (‖(Q : X →L[ℂ] X)‖ * Rbound * ‖Rs₀‖ * ‖E₁‖ +
      Real.sqrt ((δ * c₁) * (‖(Q : X →L[ℂ] X)‖ * ‖Rs₀‖))) / (δ * c₁)
  have hM : 0 ≤ M := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg E₁) hM) fun z ↦ ?_
  have hEx_norm : ‖E (Rs z)‖ ≤ ‖E₁‖ * ‖(Rs z).fst‖ := by
    have hsq : ‖E (Rs z)‖ ^ 2 = ‖E₁ (Rs z).fst‖ ^ 2 := by
      simp [WithLp.prod_norm_sq_eq_of_L2, E]
    have hnorm : ‖E (Rs z)‖ = ‖E₁ (Rs z).fst‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hnorm]
    exact E₁.le_opNorm _
  suffices hfst : ‖(Rs z).fst‖ ≤ M * ‖z‖ by
    calc ‖leftEResolvent E AQ s z‖ = ‖E (Rs z)‖ := by rw [leftEResolvent_apply]
      _ ≤ ‖E₁‖ * ‖(Rs z).fst‖ := hEx_norm
      _ ≤ ‖E₁‖ * (M * ‖z‖) := mul_le_mul_of_nonneg_left hfst (norm_nonneg E₁)
      _ = (‖E₁‖ * M) * ‖z‖ := by ring
  let x := Rs z
  have hxdom : Q x ∈ A.domain := eResolvent_mem_domain hs z
  have hpencil : s • E x - A ⟨Q x, hxdom⟩ = z := smul_map_eResolvent_sub hs z
  have hpos_x : c₁ * ‖x.fst‖ ^ 2 ≤ (⟪(Q : X →L[ℂ] X).adjoint (E x), x⟫_ℂ).re := by
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, blockQ_adjoint_fst, blockQ_adjoint_snd,
      blockE_fst, blockE_snd, map_zero, inner_zero_left, add_zero, Q, E]
    change c₁ * ‖x.fst‖ ^ 2 ≤ (⟪((Q₁ : X₁ →L[ℂ] X₁).adjoint ∘L E₁) x.fst, x.fst⟫_ℂ).re
    rw [hEQ₁.inner_left_eq_inner_right]
    exact hcoer x.fst
  have him_zero : (⟪(Q : X →L[ℂ] X).adjoint (E x), x⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪(Q : X →L[ℂ] X).adjoint (E x), x⟫_ℂ =
        ⟪(Q : X →L[ℂ] X).adjoint (E x), x⟫_ℂ := by
      rw [inner_conj_symm]
      exact (hEQ.inner_left_eq_inner_right x x).symm
    exact Complex.conj_eq_iff_im.mp hconj
  have hsre_eq : (⟪s • E x, Q x⟫_ℂ).re = s.re * (⟪(Q : X →L[ℂ] X).adjoint (E x), x⟫_ℂ).re := by
    change (⟪s • E x, (Q : X →L[ℂ] X) x⟫_ℂ).re = _
    rw [inner_smul_left, ← ContinuousLinearMap.adjoint_inner_left (Q : X →L[ℂ] X)]
    change (starRingEnd ℂ s * ⟪(Q : X →L[ℂ] X).adjoint (E x), x⟫_ℂ).re = _
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, him_zero, mul_zero, sub_zero]
  have hz_inner : (⟪s • E x, Q x⟫_ℂ).re - (⟪A ⟨Q x, hxdom⟩, Q x⟫_ℂ).re = (⟪z, Q x⟫_ℂ).re := by
    rw [← hpencil, inner_sub_left, Complex.sub_re]
  have hdiss_x : (⟪A ⟨Q x, hxdom⟩, Q x⟫_ℂ).re ≤ 0 := hdiss ⟨Q x, hxdom⟩
  have hbound_re : δ * c₁ * ‖x.fst‖ ^ 2 ≤ ‖z‖ * ‖(Q : X →L[ℂ] X)‖ * ‖x‖ := by
    have h1 : δ * c₁ * ‖x.fst‖ ^ 2 ≤ s.re * (⟪(Q : X →L[ℂ] X).adjoint (E x), x⟫_ℂ).re := by
      calc δ * c₁ * ‖x.fst‖ ^ 2 = δ * (c₁ * ‖x.fst‖ ^ 2) := by ring
        _ ≤ s.re * (c₁ * ‖x.fst‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hsre (mul_nonneg hc₁.le (sq_nonneg _))
        _ ≤ s.re * (⟪(Q : X →L[ℂ] X).adjoint (E x), x⟫_ℂ).re :=
            mul_le_mul_of_nonneg_left hpos_x (hδ.le.trans hsre)
    have h2 : (⟪z, Q x⟫_ℂ).re ≤ ‖z‖ * ‖(Q : X →L[ℂ] X)‖ * ‖x‖ := by
      calc (⟪z, Q x⟫_ℂ).re ≤ ‖⟪z, Q x⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖z‖ * ‖Q x‖ := norm_inner_le_norm z (Q x)
        _ ≤ ‖z‖ * (‖(Q : X →L[ℂ] X)‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left ((Q : X →L[ℂ] X).le_opNorm x) (norm_nonneg z)
        _ = ‖z‖ * ‖(Q : X →L[ℂ] X)‖ * ‖x‖ := by ring
    linarith [h1, h2, hsre_eq, hz_inner, hdiss_x]
  have hx_res : x = Rs₀ z + (s₀ - s) • Rs₀ (E x) := by
    have hsub := congrArg (fun T : X →L[ℂ] X ↦ T z) (eResolvent_sub_eResolvent hs hs₀)
    simp only [FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.sub_apply,
      Pi.smul_apply, Function.comp_apply] at hsub
    have heq : x - Rs₀ z = (s₀ - s) • Rs (E (Rs₀ z)) := hsub
    have hcomm : Rs (E (Rs₀ z)) = Rs₀ (E x) := by
      have hsub2 := congrArg (fun T : X →L[ℂ] X ↦ T z) (eResolvent_sub_eResolvent hs₀ hs)
      simp only [FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.sub_apply,
        Pi.smul_apply, Function.comp_apply] at hsub2
      by_cases hst : s₀ = s
      · subst hst; rfl
      · have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
        have hadd : (s₀ - s) • Rs (E (Rs₀ z)) + (s - s₀) • Rs₀ (E x) = 0 := by
          rw [← heq, ← hsub2]; abel
        have hsmul : (s - s₀) • Rs (E (Rs₀ z)) = (s - s₀) • Rs₀ (E x) := by
          rw [show (s - s₀) • Rs (E (Rs₀ z)) = -((s₀ - s) • Rs (E (Rs₀ z))) by
            rw [← neg_smul, neg_sub], eq_neg_of_add_eq_zero_left hadd, neg_neg]
        exact smul_right_injective X hne hsmul
    rw [hcomm] at heq
    exact sub_eq_iff_eq_add'.mp heq
  have hx_norm : ‖x‖ ≤ ‖Rs₀‖ * ‖z‖ + Rbound * ‖Rs₀‖ * ‖E₁‖ * ‖x.fst‖ := by
    calc ‖x‖ = ‖Rs₀ z + (s₀ - s) • Rs₀ (E x)‖ := congrArg norm hx_res
      _ ≤ ‖Rs₀ z‖ + ‖(s₀ - s) • Rs₀ (E x)‖ := norm_add_le _ _
      _ ≤ ‖Rs₀‖ * ‖z‖ + ‖s₀ - s‖ * (‖Rs₀‖ * ‖E x‖) := by
          rw [norm_smul]
          gcongr
          · exact Rs₀.le_opNorm z
          · exact Rs₀.le_opNorm (E x)
      _ ≤ ‖Rs₀‖ * ‖z‖ + Rbound * (‖Rs₀‖ * (‖E₁‖ * ‖x.fst‖)) := by gcongr
      _ = ‖Rs₀‖ * ‖z‖ + Rbound * ‖Rs₀‖ * ‖E₁‖ * ‖x.fst‖ := by ring
  have hquad :
      (δ * c₁) * ‖x.fst‖ ^ 2 ≤
        (‖(Q : X →L[ℂ] X)‖ * Rbound * ‖Rs₀‖ * ‖E₁‖ * ‖z‖) * ‖x.fst‖ +
          (‖(Q : X →L[ℂ] X)‖ * ‖Rs₀‖ * ‖z‖ ^ 2) := by
    have hmul : ‖z‖ * ‖(Q : X →L[ℂ] X)‖ * ‖x‖ ≤
        ‖z‖ * ‖(Q : X →L[ℂ] X)‖ * (‖Rs₀‖ * ‖z‖ + Rbound * ‖Rs₀‖ * ‖E₁‖ * ‖x.fst‖) :=
      mul_le_mul_of_nonneg_left hx_norm
        (mul_nonneg (norm_nonneg z) (norm_nonneg (Q : X →L[ℂ] X)))
    linarith [hbound_re, hmul]
  have hroot := quadratic_root_bound (mul_pos hδ hc₁) (by positivity) (by positivity) hquad
  have hsqrt :
      Real.sqrt ((δ * c₁) * (‖(Q : X →L[ℂ] X)‖ * ‖Rs₀‖ * ‖z‖ ^ 2)) =
        Real.sqrt ((δ * c₁) * (‖(Q : X →L[ℂ] X)‖ * ‖Rs₀‖)) * ‖z‖ := by
    rw [show (δ * c₁) * (‖(Q : X →L[ℂ] X)‖ * ‖Rs₀‖ * ‖z‖ ^ 2) =
        ((δ * c₁) * (‖(Q : X →L[ℂ] X)‖ * ‖Rs₀‖)) * ‖z‖ ^ 2 by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg z)]
  rw [hsqrt] at hroot
  calc ‖x.fst‖
      ≤ (‖(Q : X →L[ℂ] X)‖ * Rbound * ‖Rs₀‖ * ‖E₁‖ * ‖z‖ +
          Real.sqrt ((δ * c₁) * (‖(Q : X →L[ℂ] X)‖ * ‖Rs₀‖)) * ‖z‖) / (δ * c₁) := hroot
    _ = M * ‖z‖ := by dsimp only [M]; ring

/-- **Repaired Corollary 1**: in the block setting
`(blockE E₁, blockQ Q₁ Q₂)` with `IsUnit E₁` and `(Q₁* E₁).IsPositive`, if `A` is dissipative
on `D(A)`, `X₂ ∩ D = {0}`, and `∃ s₀ ∈ ρ(E, A Q)` with `Re s₀ > 0`, then `ℂ₊ ⊆ ρ(E, A Q)` and
the reduced operator `A_r` generates a contraction semigroup on `(X₁, ⟨·, ·⟩_{X₁})`. -/
theorem comparison_zwart_repaired {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [InnerProductSpace ℂ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂]
    [InnerProductSpace ℂ X₂] [CompleteSpace X₂] (E₁ : X₁ →L[ℂ] X₁) (Q₁ : X₁ ≃L[ℂ] X₁)
    (Q₂ : X₂ ≃L[ℂ] X₂) (A : WithLp 2 (X₁ × X₂) →ₗ.[ℂ] WithLp 2 (X₁ × X₂))
    (hE₁ : IsUnit E₁) (hEQ₁ : ((Q₁ : X₁ →L[ℂ] X₁).adjoint ∘L E₁).IsPositive)
    (hdiss : ∀ z : A.domain, (⟪A z, (z : WithLp 2 (X₁ × X₂))⟫_ℂ).re ≤ 0)
    (hker : algSubspace (blockE (X₂ := X₂) E₁) ⊓
      constrainedDom (blockE (X₂ := X₂) E₁) (blockQ Q₁ Q₂) A = ⊥)
    (hs₀ : ∃ s₀ : ℂ, 0 < s₀.re ∧ s₀ ∈ eResolventSet (blockE (X₂ := X₂) E₁)
      (precompCLM A (blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)))) :
    (∀ s : ℂ, 0 < s.re →
      s ∈ eResolventSet (blockE (X₂ := X₂) E₁)
        (precompCLM A (blockQ Q₁ Q₂ : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)))) ∧
      GeneratesContractionSemigroup
        (reducedOp (blockE (X₂ := X₂) E₁) (blockQ Q₁ Q₂) A
          (isClosed_range_blockE hE₁) (blockQ_adjoint_comp_blockE_isPositive hEQ₁) hker) := by
  let X := WithLp 2 (X₁ × X₂)
  let E := blockE (X₂ := X₂) E₁
  let Q := blockQ Q₁ Q₂
  let AQ := precompCLM A (Q : X →L[ℂ] X)
  have hunitT : IsUnit ((Q₁ : X₁ →L[ℂ] X₁).adjoint ∘L E₁) :=
    (isUnit_adjoint_continuousLinearEquiv Q₁).mul hE₁
  obtain ⟨c₁, hc₁, hcoer⟩ := isCoercive_of_isPositive_isUnit hEQ₁ hunitT
  obtain ⟨s₀, hs₀re, hs₀res⟩ := hs₀
  have hrhp : ∀ s : ℂ, 0 < s.re → s ∈ eResolventSet E AQ := by
    intro s hsre
    let δ : ℝ := min s₀.re s.re
    have hδ : 0 < δ := lt_min hs₀re hsre
    let Rbound : ℝ := ‖s₀ - s‖
    let Rs₀ := eResolvent E AQ s₀
    let M : ℝ :=
      ‖E₁‖ *
        ((‖(Q : X →L[ℂ] X)‖ * Rbound * ‖Rs₀‖ * ‖E₁‖ +
          Real.sqrt ((δ * c₁) * (‖(Q : X →L[ℂ] X)‖ * ‖Rs₀‖))) / (δ * c₁))
    have hM : 0 ≤ M := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (M * ‖s - s₀‖)
    have hNpos : 0 < N := by
      have : (0 : ℝ) < N := lt_of_le_of_lt (mul_nonneg hM (norm_nonneg _)) hN
      exact Nat.cast_pos.mp this
    let seg : ℕ → ℂ := fun k ↦ s₀ + ((k : ℂ) / (N : ℂ)) * (s - s₀)
    have hseg_res : ∀ k : ℕ, k ≤ N → seg k ∈ eResolventSet E AQ := by
      intro k
      induction k with
      | zero => intro _; simpa [seg] using hs₀res
      | succ k ih =>
        intro hkN
        have hkN' : k ≤ N := Nat.le_of_succ_le hkN
        have hsk := ih hkN'
        have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
        have hkreal : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN'
        have hfrac_nonneg : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hNreal.le
        have hfrac_le : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNreal).mpr hkreal
        have hre : δ ≤ (seg k).re := by
          have hcast : (k : ℂ) / (N : ℂ) = (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          have hsegre : (seg k).re =
              (1 - (k : ℝ) / (N : ℝ)) * s₀.re + ((k : ℝ) / (N : ℝ)) * s.re := by
            dsimp only [seg]
            rw [hcast, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]
            ring
          rw [hsegre]
          have h1 : δ ≤ s₀.re := min_le_left _ _
          have h2 : δ ≤ s.re := min_le_right _ _
          calc δ = (1 - (k : ℝ) / (N : ℝ)) * δ + ((k : ℝ) / (N : ℝ)) * δ := by ring
            _ ≤ (1 - (k : ℝ) / (N : ℝ)) * s₀.re + ((k : ℝ) / (N : ℝ)) * s.re := by gcongr
        have hdist : ‖s₀ - seg k‖ ≤ Rbound := by
          have hdiff : s₀ - seg k = -(((k : ℂ) / (N : ℂ)) * (s - s₀)) := by
            dsimp only [seg]; abel
          rw [hdiff, norm_neg, norm_mul, norm_div, Complex.norm_natCast,
            Complex.norm_natCast, norm_sub_rev]
          calc ((k : ℝ) / (N : ℝ)) * Rbound ≤ 1 * Rbound :=
                mul_le_mul_of_nonneg_right hfrac_le (norm_nonneg _)
            _ = Rbound := one_mul _
        have hLnorm : ‖leftEResolvent E AQ (seg k)‖ ≤ M :=
          leftEResolvent_norm_bound_block Q₂ A c₁ hc₁ hcoer hEQ₁ hdiss hs₀res hsk hδ hre hdist
        have hstep_diff : seg (k + 1) - seg k = (1 / (N : ℂ)) * (s - s₀) := by
          dsimp only [seg]; push_cast; ring
        have hlt : ‖seg (k + 1) - seg k‖ * ‖leftEResolvent E AQ (seg k)‖ < 1 := by
          rw [hstep_diff, norm_mul, one_div, norm_inv, Complex.norm_natCast]
          calc (N : ℝ)⁻¹ * ‖s - s₀‖ * ‖leftEResolvent E AQ (seg k)‖
              ≤ (N : ℝ)⁻¹ * ‖s - s₀‖ * M := by gcongr
            _ = (M * ‖s - s₀‖) / (N : ℝ) := by ring
            _ < 1 := (div_lt_one hNreal).mpr hN
        exact eResolventSet_step E AQ hsk hlt
    have hN_eq : seg N = s := by
      dsimp only [seg]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      rw [div_self hNne, one_mul, add_sub_cancel]
    rw [← hN_eq]
    exact hseg_res N le_rfl
  refine ⟨hrhp, ?_⟩
  refine reducedOp_generatesContractionSemigroup E Q A
    (isClosed_range_blockE hE₁) (blockQ_adjoint_comp_blockE_isPositive hEQ₁) ?_ hker ?_
  · intro x hx
    have hxdom := ((mem_constrainedDom_iff E Q A x).mp hx).1
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact hdiss ⟨Q x, hxdom⟩
  · intro y
    have h1 : (1 : ℂ) ∈ eResolventSet E AQ := hrhp 1 (by norm_num)
    let x := eResolvent E AQ 1 (E y)
    have hxdom : Q x ∈ A.domain := eResolvent_mem_domain h1 (E y)
    refine ⟨x, hxdom, ?_⟩
    have hEq := smul_map_eResolvent_sub h1 (E y)
    simpa [one_smul, x, AQ, precompCLM_apply] using hEq

end ComparisonZwart

/-! ### Irregular `ℓ² × ℓ²` example (`Manuscript.tex` L451--463) -/

section IrregularExample

private lemma invNat_memLp (y : Ell2) :
    Memℓp (fun n : ℕ ↦ -(1 / ((n : ℂ) + 1)) * y n) 2 := by
  refine (lp.memℓp y).mono' fun n ↦ ?_
  rw [norm_mul, norm_neg, one_div, norm_inv]
  have hn : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  calc ‖(n : ℂ) + 1‖⁻¹ * ‖y n‖ ≤ 1 * ‖y n‖ :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn) (norm_nonneg _)
    _ = ‖y n‖ := one_mul _

private lemma invNat_norm_le (y : Ell2) :
    ‖(⟨fun n : ℕ ↦ -(1 / ((n : ℂ) + 1)) * y n, invNat_memLp y⟩ : Ell2)‖ ≤ ‖y‖ := by
  let ty : Ell2 := ⟨fun n : ℕ ↦ -(1 / ((n : ℂ) + 1)) * y n, invNat_memLp y⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), lp_norm_sq_eq_tsum ty, lp_norm_sq_eq_tsum y]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (lp_summable_norm_sq ty) (lp_summable_norm_sq y)
  have hle : ‖ty n‖ ≤ ‖y n‖ := by
    change ‖-(1 / ((n : ℂ) + 1)) * y n‖ ≤ ‖y n‖
    rw [norm_mul, norm_neg, one_div, norm_inv]
    have hn : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg hpos.le]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc ‖(n : ℂ) + 1‖⁻¹ * ‖y n‖ ≤ 1 * ‖y n‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn) (norm_nonneg _)
      _ = ‖y n‖ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Diagonal multiplier `y ↦ (-(n + 1)⁻¹ y_n)` on `ℓ²`. -/
def ell2InvDiag : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨fun n : ℕ ↦ -(1 / ((n : ℂ) + 1)) * y n, invNat_memLp y⟩
      map_add' := fun y₁ y₂ ↦ by
        ext n
        change -(1 / ((n : ℂ) + 1)) * (y₁ n + y₂ n) =
          -(1 / ((n : ℂ) + 1)) * y₁ n + -(1 / ((n : ℂ) + 1)) * y₂ n
        ring
      map_smul' := fun c y ↦ by
        ext n
        change -(1 / ((n : ℂ) + 1)) * (c * y n) = c * (-(1 / ((n : ℂ) + 1)) * y n)
        ring }
    1
    (fun y ↦ by rw [one_mul]; exact invNat_norm_le y)

@[simp]
theorem ell2InvDiag_apply (y : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    ell2InvDiag y n = -(1 / ((n : ℂ) + 1)) * y n := by
  rfl

/-- **Irregular `ℓ² × ℓ²` Example** (`Manuscript.tex` L451--463):
With `X₁ = X₂ = ℓ²`, `E = diag(I, 0)`, `Q = I`, and `A(x, y) = (-x, (-(n + 1)⁻¹ y_n))`,
all hypotheses of Theorem 1 hold so `A_r` generates a contraction semigroup on `X₁`, yet `(E, A)`
is irregular (`ρ(E, A) = ∅`). -/
theorem example_ell2_irregular :
    let X₁ := lp (fun _ : ℕ ↦ ℂ) 2
    let X := WithLp 2 (X₁ × X₁)
    let E := blockE (X₂ := X₁) (ContinuousLinearMap.id ℂ X₁)
    let Q := ContinuousLinearEquiv.refl ℂ X
    let Aclm : X →L[ℂ] X :=
      ((WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₁).symm.toContinuousLinearMap).comp
        (((-ContinuousLinearMap.id ℂ X₁).prodMap ell2InvDiag).comp
          (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₁).toContinuousLinearMap)
    let A : X →ₗ.[ℂ] X := Aclm.toLinearMap.toPMap ⊤
    ∃ (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] X) : Set X))
      (hEQ : ((Q : X →L[ℂ] X).adjoint ∘L E).IsPositive)
      (hker : algSubspace E ⊓ constrainedDom E Q A = ⊥),
      GeneratesContractionSemigroup (reducedOp E Q A hEclosed hEQ hker) ∧
      IsIrregularPair E A := by
  let X₁ := Ell2
  let X := WithLp 2 (X₁ × X₁)
  let E := blockE (X₂ := X₁) (ContinuousLinearMap.id ℂ X₁)
  let Q := ContinuousLinearEquiv.refl ℂ X
  let Aclm : X →L[ℂ] X :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₁).symm.toContinuousLinearMap).comp
      (((-ContinuousLinearMap.id ℂ X₁).prodMap ell2InvDiag).comp
        (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₁).toContinuousLinearMap)
  let A : X →ₗ.[ℂ] X := Aclm.toLinearMap.toPMap ⊤
  have hQblk : Q = blockQ (ContinuousLinearEquiv.refl ℂ X₁) (ContinuousLinearEquiv.refl ℂ X₁) := by
    ext
    rfl
  have hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] X) : Set X) :=
    isClosed_range_blockE isUnit_one
  have hEQ : ((Q : X →L[ℂ] X).adjoint ∘L E).IsPositive := by
    rw [hQblk]
    refine blockQ_adjoint_comp_blockE_isPositive ?_
    rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.isPositive_iff]
    refine ⟨fun _ _ ↦ rfl, fun x ↦ ?_⟩
    change (0 : ℂ) ≤ ⟪x, x⟫_ℂ
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · rw [Complex.zero_re, ← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ]
      exact sq_nonneg _
    · have him : (@inner ℂ _ _ x x).im = 0 := by
        simpa [RCLike.im_to_complex] using inner_self_im (𝕜 := ℂ) x
      rw [Complex.zero_im, him]
  have hker : algSubspace E ⊓ constrainedDom E Q A = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro p ⟨hp2, hpD⟩
    have hpfst : p.fst = 0 := (mem_algSubspace_block_iff isUnit_one p).mp hp2
    obtain ⟨hpdom, hpDyn⟩ := (mem_constrainedDom_iff E Q A p).mp hpD
    have hQid : (Q : X →L[ℂ] X) = ContinuousLinearMap.id ℂ X := rfl
    have hAdyn : A ⟨p, hpdom⟩ ∈ dynSubspace E Q := by
      change (Q : X →L[ℂ] X).adjoint (A ⟨p, hpdom⟩) ∈ dynSubspace E Q at hpDyn
      rwa [hQid, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at hpDyn
    have hAsnd : (A ⟨p, hpdom⟩).snd = 0 := by
      rw [hQblk] at hAdyn
      exact (mem_dynSubspace_block_iff isUnit_one _ _ _).mp hAdyn
    have hpsnd : p.snd = 0 := by
      have hT : ell2InvDiag p.snd = 0 := hAsnd
      ext n
      have hn := congrArg (fun z : X₁ ↦ z n) hT
      change -(1 / ((n : ℂ) + 1)) * p.snd n = 0 at hn
      have hne : -(1 / ((n : ℂ) + 1)) ≠ 0 := by
        refine neg_ne_zero.mpr (one_div_ne_zero ?_)
        exact_mod_cast (Nat.succ_ne_zero n)
      exact (mul_eq_zero.mp hn).resolve_left hne
    exact (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₁).injective (Prod.ext hpfst hpsnd)
  refine ⟨hEclosed, hEQ, hker, ?_, ?_⟩
  · refine reducedOp_generatesContractionSemigroup E Q A hEclosed hEQ ?_ hker ?_
    · intro p hp
      rw [ContinuousLinearMap.adjoint_inner_left]
      have hQp : (Q : X →L[ℂ] X) p = p := rfl
      rw [hQp]
      change (⟪Aclm p, p⟫_ℂ).re ≤ 0
      rw [WithLp.prod_inner_apply]
      have hfst_le : (⟪(Aclm p).fst, p.fst⟫_ℂ).re ≤ 0 := by
        change (⟪-p.fst, p.fst⟫_ℂ).re ≤ 0
        rw [inner_neg_left, Complex.neg_re]
        have hnn : 0 ≤ (⟪p.fst, p.fst⟫_ℂ).re := by
          rw [← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ]
          exact sq_nonneg _
        linarith
      have hsnd_le : (⟪(Aclm p).snd, p.snd⟫_ℂ).re ≤ 0 := by
        change (⟪ell2InvDiag p.snd, p.snd⟫_ℂ).re ≤ 0
        rw [lp.inner_eq_tsum, ← RCLike.re_to_complex]
        change RCLike.reCLM (∑' n : ℕ, ⟪(ell2InvDiag p.snd) n, p.snd n⟫_ℂ) ≤ 0
        rw [RCLike.reCLM.map_tsum (lp.summable_inner _ _)]
        refine tsum_nonpos fun n ↦ ?_
        rw [RCLike.reCLM_apply, RCLike.re_to_complex, ell2InvDiag_apply, RCLike.inner_apply,
          mul_comm]
        change (starRingEnd ℂ (-(1 / ((n : ℂ) + 1)) * p.snd n) * p.snd n).re ≤ 0
        have hcoef : starRingEnd ℂ (-(1 / ((n : ℂ) + 1))) = -((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
          simp
        rw [map_mul, hcoef, mul_assoc, neg_mul, Complex.neg_re]
        have hreal : ((((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) *
            (starRingEnd ℂ (p.snd n) * p.snd n)).re =
            (1 / ((n : ℝ) + 1)) * ‖p.snd n‖ ^ 2 := by
          rw [Complex.re_ofReal_mul]
          congr 1
          rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [hreal]
        exact neg_nonpos.mpr (by positivity)
      rw [Complex.add_re]
      change (⟪(Aclm p).fst, p.fst⟫_ℂ).re + (⟪(Aclm p).snd, p.snd⟫_ℂ).re ≤ 0
      linarith
    · intro y
      let x : X := WithLp.toLp 2 ((1 / 2 : ℂ) • y.fst, (0 : X₁))
      have hx : Q x ∈ A.domain := trivial
      refine ⟨x, hx, ?_⟩
      refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₁).injective (Prod.ext ?_ ?_)
      · change (E x).fst - (Aclm (Q x)).fst = (E y).fst
        simp only [E, blockE_fst, ContinuousLinearMap.id_apply, Q, ContinuousLinearEquiv.refl_apply]
        change (1 / 2 : ℂ) • y.fst - -((1 / 2 : ℂ) • y.fst) = y.fst
        rw [sub_neg_eq_add, ← two_smul ℂ, smul_smul]
        norm_num
      · change (E x).snd - (Aclm (Q x)).snd = (E y).snd
        simp only [E, blockE_snd, Q, ContinuousLinearEquiv.refl_apply, zero_sub]
        change -(ell2InvDiag (0 : X₁)) = 0
        rw [map_zero, neg_zero]
  · rw [isIrregularPair_def, isRegularPair_def]
    rintro ⟨s, hs⟩
    rw [mem_eResolventSet_iff] at hs
    rcases hs with ⟨R, hR⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖R‖
    let z : X := WithLp.toLp 2 ((0 : X₁), lp.single 2 n (1 : ℂ))
    have hznorm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, sq, mul_zero, zero_add]
        rw [lp.norm_single (by norm_num)]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hEq := hR.pencil_apply z
    have hsnd := congrArg (fun w : X ↦ w.snd n) hEq
    change (s • (E (R z)).snd - (Aclm (R z)).snd) n = z.snd n at hsnd
    rw [blockE_snd, smul_zero, zero_sub, lp.coeFn_neg, Pi.neg_apply] at hsnd
    have hinv : (1 / ((n : ℂ) + 1)) * (R z).snd n = 1 := by
      have hsnd' : -(-(1 / ((n : ℂ) + 1)) * (R z).snd n) = 1 := by
        change -((Aclm (R z)).snd n) = z.snd n at hsnd
        have hAclm : (Aclm (R z)).snd = ell2InvDiag (R z).snd := rfl
        rw [hAclm, ell2InvDiag_apply] at hsnd
        simpa [z, WithLp.toLp_snd] using hsnd
      rw [neg_mul, neg_neg] at hsnd'
      exact hsnd'
    have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hval : (R z).snd n = (n : ℂ) + 1 := by
      calc (R z).snd n = ((n : ℂ) + 1) * (1 / ((n : ℂ) + 1) * (R z).snd n) := by
            rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
        _ = (n : ℂ) + 1 := by rw [hinv, mul_one]
    have hbound : (n : ℝ) + 1 ≤ ‖R‖ := by
      have hnrm : ‖(R z).snd n‖ = (n : ℝ) + 1 := by
        rw [hval]
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg hpos.le]
      have hsnd_le : ‖(R z).snd‖ ≤ ‖R z‖ := by
        have hsq : ‖(R z).snd‖ ^ 2 ≤ ‖R z‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          exact le_add_of_nonneg_left (sq_nonneg _)
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      calc (n : ℝ) + 1 = ‖(R z).snd n‖ := hnrm.symm
        _ ≤ ‖(R z).snd‖ := lp.norm_apply_le_norm (by norm_num) (R z).snd n
        _ ≤ ‖R z‖ := hsnd_le
        _ ≤ ‖R‖ * ‖z‖ := R.le_opNorm z
        _ = ‖R‖ := by rw [hznorm, mul_one]
    linarith

end IrregularExample

end Papers.arxiv_2611_12721

end
