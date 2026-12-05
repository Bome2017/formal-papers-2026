module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haripada Sau, "On de Branges--Rovnyak
   Kernels Admitting a Complete Pick Factor", arXiv:2606.09680,
   https://arxiv.org/abs/2606.09680. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_09680/README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2606_09680.CompletePick
public import Papers.arxiv_2606_09680.Kernels
public import Papers.arxiv_2606_09680.LurkingIsometry
public import Papers.arxiv_2606_09680.Realization

import Mathlib.Analysis.Complex.Schwarz

/-!
# Szegő-Type Kernel Applications, Bidisk Realizations, and Complete Pick Criteria

This module formalizes the applications to Szegő-type kernels
`k_g(x, y) = (1 - g(x) conj(g(y)))⁻¹` and the classical Szegő kernel `s(z, w) = (1 - z conj(w))⁻¹`
on the open unit disk under standard Lean axioms:

1. Equivalence of complete Pick factorizations of `k_g^φ` with hybrid 1D/bidisk contractive
   operator realizations and unitary Agler bidisk realizations, plus basepoint normalization of
   the auxiliary Hilbert-space feature maps when `g x₀ = 0` and `φ x₀ = 0`.
2. Necessary and sufficient operator-block characterization of when `k_g^φ` itself is a complete
   Pick kernel (both on an abstract set `X` and in the holomorphic setting on `Ω ⊆ E`), its
   unit-disk specialization linking Chu's theorem to `scalarBlockOp` realizations, and necessity
   of constancy or injectivity of `φ` on `𝔻` when `s^φ` is a complete Pick kernel.
3. Explicit analysis of the non-injective monomial example `φ(z) = c ^ 2 * z ^ 2` (`0 < ‖c‖ < 1`),
   whose de Branges--Rovnyak kernel `s^φ` is not a complete Pick kernel yet admits an explicit
   rank-2 factor times a normalized complete Pick factor and a constant contractive `3 × 3`
   realization.

## Main declarations

- `SzegoFactorCond1`, `SzegoHybridBidiskCond`, `SzegoUnitaryBidiskCond`: the three conditions for
  admitting a complete Pick factor of `k_g^φ`.
- `szegoType_completePickFactor_tfae`, `exists_normalized_szegoType_factor`: equivalence of the
  three conditions and basepoint normalization of `(u, v)`.
- `isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_iff`,
  `isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_holomorphic_iff`: complete Pick
  characterizations of `k_g^φ`.
- `szego_deBrangesRovnyak_completePick_tfae`,
  `eq_const_or_injOn_of_isCompletePickKernel_szego`: unit-disk Szegő specialization and
  injectivity necessity.
- `example32Symbol`, `example32Symbol_def`, `not_isCompletePickKernel_example32`,
  `example32_factorization`, `example32ConstOp`, `example32_constContraction`: complete Pick
  factorization and constant `3 × 3` realization of `s^(c² z²)`.

## Source correspondence

In `deBR.tex` (`arXiv:2606.09680v1`):

- Section 1.3(1) (`L200–218`) and Section 3.1 (`L776–777`):
  `szego_deBrangesRovnyak_completePick_tfae`, `eq_const_or_injOn_of_isCompletePickKernel_szego`.
- Section 3.1, Theorem 3.1 (`\label{T:Classical}`, `L516–771`): `SzegoFactorCond1`,
  `SzegoHybridBidiskCond`, `SzegoUnitaryBidiskCond`, `szegoType_completePickFactor_tfae`,
  `exists_normalized_szegoType_factor`.
- Section 3.1, Example 3.2 (`\label{constant}`, `L773–806`): `example32Symbol`,
  `not_isCompletePickKernel_example32`, `example32_factorization`, `example32ConstOp`,
  `example32_constContraction`.
- Section 3.1, Theorem 3.3 (`\label{T:deBR_CNP}`, `L810–889`):
  `isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_iff`,
  `isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_holomorphic_iff`.

## Formalization Notes

Example 3.2 scalar kernel formulas (`deBR.tex:776–788`, using `c * conj c = ‖c‖ ^ 2` for general
complex `c ∈ 𝔻 \ {0}`) and Theorem 3.3 / Section 1.3(1) (denominator `1 - ψ(x)` rather than
`1 - φ(x) ψ(x)`, closed-disk bound `‖α‖ ≤ 1`, and composition `z * ψ_tilde (φ z)` in Chu's
characterization) are formalized in their corrected forms; see `README.md#formalization-notes`
and `Papers/arxiv_2606_09680/ErrataCounterexamples.lean`.
-/

public section

open Metric Set
open scoped InnerProductSpace

namespace Papers.arxiv_2606_09680

universe u

/-! ### Helper lemmas -/

private lemma tfae_three {P Q R : Prop} (h12 : P ↔ Q) (h13 : P ↔ R) : List.TFAE [P, Q, R] := by
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12
  · exact h13
  · exact h12.symm
  · exact Iff.rfl
  · exact h12.symm.trans h13
  · exact h13.symm
  · exact h13.symm.trans h12
  · exact Iff.rfl

private lemma tfae_three_cycle {P Q R : Prop} (h13 : P → R) (h32 : R → Q) (h21 : Q → P) :
    List.TFAE [P, Q, R] :=
  tfae_three ⟨fun h ↦ h32 (h13 h), h21⟩ ⟨h13, fun h ↦ h21 (h32 h)⟩

private lemma inner_toLp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (a₁ : E₁) (a₂ : E₂) (b₁ : E₁) (b₂ : E₂) :
    ⟪WithLp.toLp 2 (a₁, a₂), WithLp.toLp 2 (b₁, b₂)⟫_ℂ = ⟪a₁, b₁⟫_ℂ + ⟪a₂, b₂⟫_ℂ :=
  WithLp.prod_inner_apply _ _

private lemma one_sub_mul_conj_ne_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    1 - a * starRingEnd ℂ b ≠ 0 := by
  intro h0
  have heq : a * starRingEnd ℂ b = 1 := (sub_eq_zero.mp h0).symm
  have hlt : ‖a * starRingEnd ℂ b‖ < 1 := by
    calc ‖a * starRingEnd ℂ b‖ = ‖a‖ * ‖b‖ := by simp
      _ < 1 * 1 := mul_lt_mul'' ha hb (norm_nonneg _) (norm_nonneg _)
      _ = 1 := mul_one 1
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_sub_inner_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a b : H} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 1 - ⟪a, b⟫_ℂ ≠ 0 := by
  intro h0
  have heq : ⟪a, b⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
  have hlt : ‖⟪a, b⟫_ℂ‖ < 1 := by
    calc ‖⟪a, b⟫_ℂ‖ ≤ ‖a‖ * ‖b‖ := norm_inner_le_norm a b
      _ < 1 * 1 := mul_lt_mul'' ha hb (norm_nonneg _) (norm_nonneg _)
      _ = 1 := mul_one 1
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma block11_eq {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)) :
    block11 V = WithLp.fstL 2 ℂ E₂ F₂ ∘L V ∘L lpInlL E₁ F₁ := by
  ext x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lpInlL_apply]
  change block11 V x = (V (WithLp.toLp 2 (x, 0))).fst
  conv_rhs => rw [← blockOp_blocks V, blockOp_apply]
  change block11 V x = block11 V x + block12 V 0; simp

private lemma block12_eq {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)) :
    block12 V = WithLp.fstL 2 ℂ E₂ F₂ ∘L V ∘L lpInrL E₁ F₁ := by
  ext y; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lpInrL_apply]
  change block12 V y = (V (WithLp.toLp 2 (0, y))).fst
  conv_rhs => rw [← blockOp_blocks V, blockOp_apply]
  change block12 V y = block11 V 0 + block12 V y; simp

private lemma block21_eq {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)) :
    block21 V = WithLp.sndL 2 ℂ E₂ F₂ ∘L V ∘L lpInlL E₁ F₁ := by
  ext x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lpInlL_apply]
  change block21 V x = (V (WithLp.toLp 2 (x, 0))).snd
  conv_rhs => rw [← blockOp_blocks V, blockOp_apply]
  change block21 V x = block21 V x + block22 V 0; simp

private lemma block22_eq {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)) :
    block22 V = WithLp.sndL 2 ℂ E₂ F₂ ∘L V ∘L lpInrL E₁ F₁ := by
  ext y; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lpInrL_apply]
  change block22 V y = (V (WithLp.toLp 2 (0, y))).snd
  conv_rhs => rw [← blockOp_blocks V, blockOp_apply]
  change block22 V y = block21 V 0 + block22 V y; simp

private lemma blockOp_scalarFirst_eq {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (M : WithLp 2 (ℂ × F₁) →L[ℂ] WithLp 2 (ℂ × F₂)) :
    blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (block11 M 1)) (block12 M)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (block21 M 1)) (block22 M) = M := by
  have h11 : block11 M = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (block11 M 1) := by
    apply ContinuousLinearMap.ext_ring; simp
  have h21 : block21 M = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (block21 M 1) := by
    apply ContinuousLinearMap.ext_ring; simp
  rw [← h11, ← h21, blockOp_blocks]

private noncomputable def reassocBidiskUnitary (V U E : Type u)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    WithLp 2 (ℂ × WithLp 2 (V × WithLp 2 (U × E))) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (ℂ × WithLp 2 (V × U)) × E) where
  toLinearEquiv :=
    { toFun := fun q ↦ WithLp.toLp 2
        (WithLp.toLp 2 (q.fst, WithLp.toLp 2 (q.snd.fst, q.snd.snd.fst)), q.snd.snd.snd)
      invFun := fun p ↦ WithLp.toLp 2
        (p.fst.fst, WithLp.toLp 2 (p.fst.snd.fst, WithLp.toLp 2 (p.fst.snd.snd, p.snd)))
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  norm_map' q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change (‖q.fst‖ ^ 2 + (‖q.snd.fst‖ ^ 2 + ‖q.snd.snd.fst‖ ^ 2)) + ‖q.snd.snd.snd‖ ^ 2 =
      ‖q.fst‖ ^ 2 + (‖q.snd.fst‖ ^ 2 + (‖q.snd.snd.fst‖ ^ 2 + ‖q.snd.snd.snd‖ ^ 2))
    ring

/-! ### Complete Pick factorizations for Szegő-type kernels -/

/-- Existence of a strictly contractive Hilbert-space feature map `u` and a non-vanishing
Hilbert-space feature map `v` factoring the de Branges--Rovnyak kernel associated to
`szegoTypeKernel g` and `φ`. -/
def SzegoFactorCond1 {X : Type u} (g φ : X → ℂ) : Prop :=
  ∃ (U V : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
    (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
    (u : X → U) (v : X → V),
    (∀ x : X, ‖u x‖ < 1) ∧ IsNonvanishingVec v ∧
    ∀ x y : X, (1 - φ x * starRingEnd ℂ (φ y)) / (1 - g x * starRingEnd ℂ (g y)) =
      ⟪v y, v x⟫_ℂ / (1 - ⟪u y, u x⟫_ℂ)

/-- Unfolding identity for `SzegoFactorCond1`. -/
lemma szegoFactorCond1_def {X : Type u} (g φ : X → ℂ) :
    SzegoFactorCond1 g φ =
      (∃ (U V : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U)
        (_ : CompleteSpace U) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
        (_ : CompleteSpace V) (u : X → U) (v : X → V),
        (∀ x : X, ‖u x‖ < 1) ∧ IsNonvanishingVec v ∧
        ∀ x y : X, (1 - φ x * starRingEnd ℂ (φ y)) / (1 - g x * starRingEnd ℂ (g y)) =
          ⟪v y, v x⟫_ℂ / (1 - ⟪u y, u x⟫_ℂ)) := by rfl

/-- Equivalence form of `SzegoFactorCond1`. -/
@[simp, grind =]
lemma szegoFactorCond1_iff {X : Type u} {g φ : X → ℂ} :
    SzegoFactorCond1 g φ ↔
      ∃ (U V : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U)
        (_ : CompleteSpace U) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
        (_ : CompleteSpace V) (u : X → U) (v : X → V),
        (∀ x : X, ‖u x‖ < 1) ∧ IsNonvanishingVec v ∧
        ∀ x y : X, (1 - φ x * starRingEnd ℂ (φ y)) / (1 - g x * starRingEnd ℂ (g y)) =
          ⟪v y, v x⟫_ℂ / (1 - ⟪u y, u x⟫_ℂ) := by rfl

/-- Hybrid bidisk operator-realization condition for `szegoTypeKernel g` and `φ`: existence of a
contractive holomorphic `2 × 2` block-operator family on the unit disk whose induced contractive
holomorphic function `Φ` on the bidisk satisfies `φ x = Φ (g x, φ x)` with non-vanishing state
vector `(1 - g x • D (φ x))⁻¹ (C (φ x))`. -/
def SzegoHybridBidiskCond {X : Type u} (g φ : X → ℂ) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (A : ℂ → ℂ) (B : ℂ → (H →L[ℂ] ℂ)) (C : ℂ → H) (D : ℂ → (H →L[ℂ] H)),
    DifferentiableOn ℂ
      (fun z ↦ blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (A z)) (B z)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C z)) (D z))
      (Metric.ball (0 : ℂ) 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (A z)) (B z)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C z)) (D z)‖ ≤ 1) ∧
    IsNonvanishingVec (fun x : X ↦ Ring.inverse (1 - g x • D (φ x)) (C (φ x))) ∧
    DifferentiableOn ℂ (hybridBidiskRealization A B C D)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) ∧
    (∀ p ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1,
      ‖hybridBidiskRealization A B C D p‖ ≤ 1) ∧
    ∀ x : X, φ x = hybridBidiskRealization A B C D (g x, φ x)

/-- Unfolding identity for `SzegoHybridBidiskCond`. -/
lemma szegoHybridBidiskCond_def {X : Type u} (g φ : X → ℂ) :
    SzegoHybridBidiskCond g φ =
      (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (A : ℂ → ℂ) (B : ℂ → (H →L[ℂ] ℂ)) (C : ℂ → H)
        (D : ℂ → (H →L[ℂ] H)),
        DifferentiableOn ℂ
          (fun z ↦ blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (A z)) (B z)
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C z)) (D z))
          (Metric.ball (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (A z)) (B z)
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C z)) (D z)‖ ≤ 1) ∧
        IsNonvanishingVec (fun x : X ↦ Ring.inverse (1 - g x • D (φ x)) (C (φ x))) ∧
        DifferentiableOn ℂ (hybridBidiskRealization A B C D)
          (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) ∧
        (∀ p ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1,
          ‖hybridBidiskRealization A B C D p‖ ≤ 1) ∧
        ∀ x : X, φ x = hybridBidiskRealization A B C D (g x, φ x)) := by rfl

/-- Equivalence form of `SzegoHybridBidiskCond`. -/
@[simp, grind =]
lemma szegoHybridBidiskCond_iff {X : Type u} {g φ : X → ℂ} :
    SzegoHybridBidiskCond g φ ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (A : ℂ → ℂ) (B : ℂ → (H →L[ℂ] ℂ)) (C : ℂ → H)
        (D : ℂ → (H →L[ℂ] H)),
        DifferentiableOn ℂ
          (fun z ↦ blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (A z)) (B z)
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C z)) (D z))
          (Metric.ball (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (A z)) (B z)
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C z)) (D z)‖ ≤ 1) ∧
        IsNonvanishingVec (fun x : X ↦ Ring.inverse (1 - g x • D (φ x)) (C (φ x))) ∧
        DifferentiableOn ℂ (hybridBidiskRealization A B C D)
          (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) ∧
        (∀ p ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1,
          ‖hybridBidiskRealization A B C D p‖ ≤ 1) ∧
        ∀ x : X, φ x = hybridBidiskRealization A B C D (g x, φ x) := by rfl

/-- Unitary Agler bidisk realization condition for `szegoTypeKernel g` and `φ`: existence of a
unitary operator `U_op` on `ℂ ⊕ (X₁ ⊕ X₂)` whose induced contractive holomorphic function `Ψ` on
the bidisk satisfies `φ x = Ψ (g x, φ x)` with non-vanishing first state component and strictly
contractive second state component. -/
def SzegoUnitaryBidiskCond {X : Type u} (g φ : X → ℂ) : Prop :=
  ∃ (X₁ X₂ : Type u) (_ : NormedAddCommGroup X₁) (_ : InnerProductSpace ℂ X₁)
    (_ : CompleteSpace X₁) (_ : NormedAddCommGroup X₂) (_ : InnerProductSpace ℂ X₂)
    (_ : CompleteSpace X₂)
    (U_op : WithLp 2 (ℂ × WithLp 2 (X₁ × X₂)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × WithLp 2 (X₁ × X₂))),
    let V := U_op.toLinearIsometry.toContinuousLinearMap
    let A : ℂ := block11 V 1; let B := block12 V; let C := block21 V 1; let D := block22 V
    let w : X → WithLp 2 (X₁ × X₂) := fun x ↦ Ring.inverse (1 - D ∘L diagOp (g x) (φ x)) C
    IsNonvanishingVec (fun x : X ↦ (w x).fst) ∧ (∀ x : X, ‖(w x).snd‖ < 1) ∧
    DifferentiableOn ℂ (bidiskRealization A B C D)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) ∧
    (∀ p ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1,
      ‖bidiskRealization A B C D p‖ ≤ 1) ∧
    ∀ x : X, φ x = bidiskRealization A B C D (g x, φ x)

/-- Unfolding identity for `SzegoUnitaryBidiskCond`. -/
lemma szegoUnitaryBidiskCond_def {X : Type u} (g φ : X → ℂ) :
    SzegoUnitaryBidiskCond g φ =
      (∃ (X₁ X₂ : Type u) (_ : NormedAddCommGroup X₁) (_ : InnerProductSpace ℂ X₁)
        (_ : CompleteSpace X₁) (_ : NormedAddCommGroup X₂) (_ : InnerProductSpace ℂ X₂)
        (_ : CompleteSpace X₂)
        (U_op : WithLp 2 (ℂ × WithLp 2 (X₁ × X₂)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × WithLp 2 (X₁ × X₂))),
        let V := U_op.toLinearIsometry.toContinuousLinearMap
        let A : ℂ := block11 V 1; let B := block12 V; let C := block21 V 1; let D := block22 V
        let w : X → WithLp 2 (X₁ × X₂) := fun x ↦ Ring.inverse (1 - D ∘L diagOp (g x) (φ x)) C
        IsNonvanishingVec (fun x : X ↦ (w x).fst) ∧ (∀ x : X, ‖(w x).snd‖ < 1) ∧
        DifferentiableOn ℂ (bidiskRealization A B C D)
          (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) ∧
        (∀ p ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1,
          ‖bidiskRealization A B C D p‖ ≤ 1) ∧
        ∀ x : X, φ x = bidiskRealization A B C D (g x, φ x)) := by rfl

/-- Equivalence form of `SzegoUnitaryBidiskCond`. -/
@[simp, grind =]
lemma szegoUnitaryBidiskCond_iff {X : Type u} {g φ : X → ℂ} :
    SzegoUnitaryBidiskCond g φ ↔
      ∃ (X₁ X₂ : Type u) (_ : NormedAddCommGroup X₁) (_ : InnerProductSpace ℂ X₁)
        (_ : CompleteSpace X₁) (_ : NormedAddCommGroup X₂) (_ : InnerProductSpace ℂ X₂)
        (_ : CompleteSpace X₂)
        (U_op : WithLp 2 (ℂ × WithLp 2 (X₁ × X₂)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × WithLp 2 (X₁ × X₂))),
        let V := U_op.toLinearIsometry.toContinuousLinearMap
        let A : ℂ := block11 V 1; let B := block12 V; let C := block21 V 1; let D := block22 V
        let w : X → WithLp 2 (X₁ × X₂) := fun x ↦ Ring.inverse (1 - D ∘L diagOp (g x) (φ x)) C
        IsNonvanishingVec (fun x : X ↦ (w x).fst) ∧ (∀ x : X, ‖(w x).snd‖ < 1) ∧
        DifferentiableOn ℂ (bidiskRealization A B C D)
          (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) ∧
        (∀ p ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1,
          ‖bidiskRealization A B C D p‖ ≤ 1) ∧
        ∀ x : X, φ x = bidiskRealization A B C D (g x, φ x) := by rfl

/-- Equivalence between the complete Pick factorization condition `SzegoFactorCond1` and the
hybrid bidisk operator-realization condition `SzegoHybridBidiskCond`. -/
theorem szegoFactorCond1_iff_hybridBidisk {X : Type u} {g φ : X → ℂ}
    (hg : ∀ x : X, ‖g x‖ < 1) (hφ : ∀ x : X, ‖φ x‖ < 1) :
    SzegoFactorCond1 g φ ↔ SzegoHybridBidiskCond g φ := by
  constructor
  · rintro ⟨U, V, _, _, _, _, _, _, u, v, hu, hv, hfac⟩
    let E₁ := WithLp 2 (ℂ × V)
    let H₀ := WithLp 2 (E₁ × U)
    let p₁ : X → H₀ := fun x ↦ WithLp.toLp 2 (WithLp.toLp 2 (1, g x • v x), φ x • u x)
    let p₂ : X → H₀ := fun x ↦ WithLp.toLp 2 (WithLp.toLp 2 (φ x, v x), u x)
    have hgram : ∀ x y : X, ⟪p₁ y, p₁ x⟫_ℂ = ⟪p₂ y, p₂ x⟫_ℂ := by
      intro x y
      have hxy := (div_eq_div_iff (one_sub_mul_conj_ne_zero (hg x) (hg y))
        (one_sub_inner_ne_zero (hu y) (hu x))).mp (hfac x y)
      dsimp only [H₀, E₁, p₁, p₂]
      rw [inner_toLp, inner_toLp, inner_toLp, inner_toLp]
      simp only [RCLike.inner_apply, inner_smul_left, inner_smul_right, map_one, mul_one]
      linear_combination hxy
    obtain ⟨W, hW_norm, hW_act⟩ := exists_contractive_lurking_isometry hgram
    let A₀ := block11 W; let B₀ := block12 W; let C₀ := block21 W; let D₀ := block22 W
    have hblk_W : blockOp A₀ B₀ C₀ D₀ = W := blockOp_blocks W
    have hV_norm : ‖blockOp A₀ B₀ C₀ D₀‖ ≤ 1 := hblk_W.symm ▸ hW_norm
    have hD₀_norm : ‖D₀‖ ≤ 1 := norm_block22_le_one hV_norm
    let 𝕌 : ℂ → E₁ →L[ℂ] E₁ := realization1D A₀ B₀ C₀ D₀
    have h𝕌_diff : DifferentiableOn ℂ 𝕌 (ball (0 : ℂ) 1) :=
      differentiableOn_realization1D A₀ B₀ C₀ hD₀_norm
    have h𝕌_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖𝕌 z‖ ≤ 1 :=
      fun z hz ↦ norm_realization1D_le_one hV_norm hz
    have h𝕌_act : ∀ x : X,
        𝕌 (φ x) (WithLp.toLp 2 (1, g x • v x)) = WithLp.toLp 2 (φ x, v x) := by
      intro x
      have hx : blockOp A₀ B₀ C₀ D₀ (p₁ x) = p₂ x := by rw [hblk_W]; exact hW_act x
      exact (realization1D_eval_of_blockOp hD₀_norm (hφ x) hx).2
    let A : ℂ → ℂ := fun z ↦ block11 (𝕌 z) 1
    let B : ℂ → (V →L[ℂ] ℂ) := fun z ↦ block12 (𝕌 z)
    let C : ℂ → V := fun z ↦ block21 (𝕌 z) 1
    let D : ℂ → (V →L[ℂ] V) := fun z ↦ block22 (𝕌 z)
    have hblk_𝕌 : (fun z ↦ blockOp
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (A z)) (B z)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C z)) (D z)) = 𝕌 := by
      ext z p; exact DFunLike.congr_fun (blockOp_scalarFirst_eq (𝕌 z)) p
    let proj11 : (E₁ →L[ℂ] E₁) →L[ℂ] ℂ :=
      WithLp.fstL 2 ℂ ℂ V ∘L ContinuousLinearMap.apply ℂ E₁ (lpInlL ℂ V 1)
    let proj21 : (E₁ →L[ℂ] E₁) →L[ℂ] V :=
      WithLp.sndL 2 ℂ ℂ V ∘L ContinuousLinearMap.apply ℂ E₁ (lpInlL ℂ V 1)
    let proj12 : (E₁ →L[ℂ] E₁) →L[ℂ] (V →L[ℂ] ℂ) :=
      ((ContinuousLinearMap.compL ℂ V E₁ ℂ).flip (lpInrL ℂ V)) ∘L
        ContinuousLinearMap.compL ℂ E₁ E₁ ℂ (WithLp.fstL 2 ℂ ℂ V)
    let proj22 : (E₁ →L[ℂ] E₁) →L[ℂ] (V →L[ℂ] V) :=
      ((ContinuousLinearMap.compL ℂ V E₁ V).flip (lpInrL ℂ V)) ∘L
        ContinuousLinearMap.compL ℂ E₁ E₁ V (WithLp.sndL 2 ℂ ℂ V)
    have hA_eq : A = proj11 ∘ 𝕌 := by ext z; dsimp [A, proj11]; rw [block11_eq]; rfl
    have hC_eq : C = proj21 ∘ 𝕌 := by ext z; dsimp [C, proj21]; rw [block21_eq]; rfl
    have hB_eq : B = proj12 ∘ 𝕌 := by ext z v₀; dsimp [B, proj12]; rw [block12_eq]; rfl
    have hD_eq : D = proj22 ∘ 𝕌 := by ext z v₀; dsimp [D, proj22]; rw [block22_eq]; rfl
    have hdA : DifferentiableOn ℂ A (ball (0 : ℂ) 1) := by
      rw [hA_eq]; exact proj11.differentiable.comp_differentiableOn h𝕌_diff
    have hdC : DifferentiableOn ℂ C (ball (0 : ℂ) 1) := by
      rw [hC_eq]; exact proj21.differentiable.comp_differentiableOn h𝕌_diff
    have hdB : DifferentiableOn ℂ B (ball (0 : ℂ) 1) := by
      rw [hB_eq]; exact proj12.differentiable.comp_differentiableOn h𝕌_diff
    have hdD : DifferentiableOn ℂ D (ball (0 : ℂ) 1) := by
      rw [hD_eq]; exact proj22.differentiable.comp_differentiableOn h𝕌_diff
    have h𝕌_blk_norm : ∀ z ∈ ball (0 : ℂ) 1,
        ‖blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (A z)) (B z)
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C z)) (D z)‖ ≤ 1 := by
      intro z hz; rw [congr_fun hblk_𝕌 z]; exact h𝕌_norm z hz
    have hD_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖D z‖ ≤ 1 :=
      fun z hz ↦ norm_block22_le_one (h𝕌_blk_norm z hz)
    have hv_eq : ∀ x : X, v x = Ring.inverse (1 - g x • D (φ x)) (C (φ x)) ∧
        φ x = hybridBidiskRealization A B C D (g x, φ x) := by
      intro x
      have hφ_mem : φ x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hφ x)
      have hact := h𝕌_act x
      rw [← congr_fun hblk_𝕌 (φ x)] at hact
      obtain ⟨hv_x, hφ_x⟩ := realization1D_eval_of_blockOp (hD_norm (φ x) hφ_mem) (hg x) hact
      exact ⟨by simpa using hv_x, by simpa [hybridBidiskRealization_apply] using hφ_x.symm⟩
    refine ⟨V, inferInstance, inferInstance, inferInstance, A, B, C, D,
      hblk_𝕌.symm ▸ h𝕌_diff, h𝕌_blk_norm, ?_,
      differentiableOn_hybridBidiskRealization hdA hdB hdC hdD hD_norm,
      fun p hp ↦ norm_hybridBidiskRealization_le_one h𝕌_blk_norm hp,
      fun x ↦ (hv_eq x).2⟩
    rw [isNonvanishingVec_iff]
    intro x y; rw [← (hv_eq x).1, ← (hv_eq y).1]; exact hv.apply x y
  · rintro ⟨H, _, _, _, A, B, C, D, h𝕌_diff, h𝕌_norm, hv_nv, _, _, hφ_eq⟩
    let 𝕌 : ℂ → WithLp 2 (ℂ × H) →L[ℂ] WithLp 2 (ℂ × H) := fun z ↦
      blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (A z)) (B z)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C z)) (D z)
    let v : X → H := fun x ↦ Ring.inverse (1 - g x • D (φ x)) (C (φ x))
    let ξ : X → WithLp 2 (ℂ × H) := fun x ↦ WithLp.toLp 2 (1, g x • v x)
    have h𝕌_eval : ∀ x : X, 𝕌 (φ x) (ξ x) = WithLp.toLp 2 (φ x, v x) := by
      intro x
      have hD_le : ‖D (φ x)‖ ≤ 1 :=
        norm_block22_le_one (h𝕌_norm (φ x) (mem_ball_zero_iff.mpr (hφ x)))
      have hgD : ‖g x • D (φ x)‖ < 1 := by
        calc ‖g x • D (φ x)‖ = ‖g x‖ * ‖D (φ x)‖ := norm_smul _ _
          _ ≤ ‖g x‖ * 1 := mul_le_mul_of_nonneg_left hD_le (norm_nonneg _)
          _ < 1 := by linarith [hg x]
      have hsnd : C (φ x) + D (φ x) (g x • v x) = v x := by
        simpa [map_smul] using (eq_inverse_one_sub_iff hgD).mpr (rfl : v x = _)
      have hfst : A (φ x) + B (φ x) (g x • v x) = φ x := by
        have h1 := (hφ_eq x).symm
        rw [hybridBidiskRealization_apply] at h1
        simpa [map_smul, smul_eq_mul] using h1
      apply (WithLp.equiv 2 _).injective
      ext
      · simpa [𝕌, ξ] using hfst
      · simpa [𝕌, ξ] using hsnd
    have hK_psd := isPosSemidefKernel_schurPick h𝕌_diff h𝕌_norm hφ ξ
    obtain ⟨U, _, _, _, u, hu_eq⟩ := exists_kolmogorov_decomposition hK_psd
    have hK_simp : ∀ x y : X,
        1 - (1 - g x * starRingEnd ℂ (g y)) * ⟪v y, v x⟫_ℂ /
            (1 - φ x * starRingEnd ℂ (φ y)) = ⟪u y, u x⟫_ℂ := by
      intro x y
      rw [← hu_eq x y, h𝕌_eval x, h𝕌_eval y]
      have hden_φ : 1 - φ x * starRingEnd ℂ (φ y) ≠ 0 := one_sub_mul_conj_ne_zero (hφ x) (hφ y)
      dsimp only [ξ]
      rw [inner_toLp, inner_toLp]
      simp only [RCLike.inner_apply, inner_smul_left, inner_smul_right, map_one, mul_one]
      field_simp [hden_φ]
      ring
    have hu_norm : ∀ x : X, ‖u x‖ < 1 := by
      intro x
      have hdiag := congr_arg Complex.re (hK_simp x x)
      have huu : (⟪u x, u x⟫_ℂ).re = ‖u x‖ ^ 2 := by
        have h' : ⟪u x, u x⟫_ℂ = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
        rw [h', Complex.ofReal_re]
      have hgg : 1 - g x * starRingEnd ℂ (g x) = (((1 - ‖g x‖ ^ 2 : ℝ)) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      have hφφ : 1 - φ x * starRingEnd ℂ (φ x) = (((1 - ‖φ x‖ ^ 2 : ℝ)) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      have hvv : ⟪v x, v x⟫_ℂ = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
      rw [huu, hgg, hφφ, hvv, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hdiag
      have hv_pos : 0 < ‖v x‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hv_nv.apply_ne_zero x))
      have hquot_pos : 0 < (1 - ‖g x‖ ^ 2) * ‖v x‖ ^ 2 / (1 - ‖φ x‖ ^ 2) :=
        div_pos (mul_pos (by nlinarith [hg x, norm_nonneg (g x)]) hv_pos)
          (by nlinarith [hφ x, norm_nonneg (φ x)])
      nlinarith [norm_nonneg (u x)]
    refine ⟨U, H, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, u, v, hu_norm, hv_nv, fun x y ↦ ?_⟩
    have hden_g : 1 - g x * starRingEnd ℂ (g y) ≠ 0 := one_sub_mul_conj_ne_zero (hg x) (hg y)
    have hden_φ : 1 - φ x * starRingEnd ℂ (φ y) ≠ 0 := one_sub_mul_conj_ne_zero (hφ x) (hφ y)
    have hden_u : 1 - ⟪u y, u x⟫_ℂ ≠ 0 := one_sub_inner_ne_zero (hu_norm y) (hu_norm x)
    rw [div_eq_div_iff hden_g hden_u]
    have hrel' : 1 - ⟪u y, u x⟫_ℂ =
        (1 - g x * starRingEnd ℂ (g y)) * ⟪v y, v x⟫_ℂ /
          (1 - φ x * starRingEnd ℂ (φ y)) := by
      linear_combination hK_simp x y
    rw [hrel']
    field_simp [hden_φ]

/-- Equivalence between the complete Pick factorization condition `SzegoFactorCond1` and the
unitary Agler bidisk realization condition `SzegoUnitaryBidiskCond`. -/
theorem szegoFactorCond1_iff_unitaryBidisk {X : Type u} {g φ : X → ℂ}
    (hg : ∀ x : X, ‖g x‖ < 1) (hφ : ∀ x : X, ‖φ x‖ < 1) :
    SzegoFactorCond1 g φ ↔ SzegoUnitaryBidiskCond g φ := by
  constructor
  · rintro ⟨U, V, _, _, _, _, _, _, u, v, hu, hv, hfac⟩
    let H₁ := WithLp 2 (ℂ × WithLp 2 (V × U))
    let p₁ : X → H₁ := fun x ↦ WithLp.toLp 2 (1, WithLp.toLp 2 (g x • v x, φ x • u x))
    let p₂ : X → H₁ := fun x ↦ WithLp.toLp 2 (φ x, WithLp.toLp 2 (v x, u x))
    have hgram : ∀ x y : X, ⟪p₁ y, p₁ x⟫_ℂ = ⟪p₂ y, p₂ x⟫_ℂ := by
      intro x y
      have hxy := (div_eq_div_iff (one_sub_mul_conj_ne_zero (hg x) (hg y))
        (one_sub_inner_ne_zero (hu y) (hu x))).mp (hfac x y)
      dsimp only [H₁, p₁, p₂]
      rw [inner_toLp, inner_toLp, inner_toLp, inner_toLp]
      simp only [RCLike.inner_apply, inner_smul_left, inner_smul_right, map_one, mul_one]
      linear_combination hxy
    obtain ⟨E, _, _, _, W₀, hW₀⟩ := exists_unitary_lurking_isometry hgram
    let X₁ : Type u := V
    let X₂ : Type u := WithLp 2 (U × E)
    let e := reassocBidiskUnitary V U E
    let U_op : WithLp 2 (ℂ × WithLp 2 (X₁ × X₂)) ≃ₗᵢ[ℂ]
        WithLp 2 (ℂ × WithLp 2 (X₁ × X₂)) := e.trans (W₀.trans e.symm)
    let V_op := U_op.toLinearIsometry.toContinuousLinearMap
    have hV_norm : ‖V_op‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound V_op zero_le_one fun z ↦ by simp [V_op]
    let A : ℂ := block11 V_op 1; let B := block12 V_op
    let C := block21 V_op 1; let D := block22 V_op
    have hblk_V : blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) A) B
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) C) D = V_op :=
      blockOp_scalarFirst_eq V_op
    have hblk_norm : ‖blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) A) B
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) C) D‖ ≤ 1 := hblk_V.symm ▸ hV_norm
    have hD_norm : ‖D‖ ≤ 1 := norm_block22_le_one hblk_norm
    let w₀ : X → WithLp 2 (X₁ × X₂) := fun x ↦ WithLp.toLp 2 (v x, WithLp.toLp 2 (u x, 0))
    have hact : ∀ x : X,
        V_op (WithLp.toLp 2 (1, diagOp (g x) (φ x) (w₀ x))) =
          WithLp.toLp 2 (φ x, w₀ x) := by
      intro x
      have hdiag_w₀ : diagOp (g x) (φ x) (w₀ x) =
          WithLp.toLp 2 (g x • v x, WithLp.toLp 2 (φ x • u x, 0)) := by
        dsimp only [w₀]; rw [diagOp_apply]
        apply (WithLp.equiv 2 _).injective
        ext
        · rfl
        · apply (WithLp.equiv 2 _).injective; ext <;> [rfl; exact smul_zero (φ x)]
      have hin : e (WithLp.toLp 2 (1, diagOp (g x) (φ x) (w₀ x))) =
          WithLp.toLp 2 (p₁ x, 0) := by
        rw [hdiag_w₀]; rfl
      have hout : e.symm (WithLp.toLp 2 (p₂ x, 0)) = WithLp.toLp 2 (φ x, w₀ x) := rfl
      change e.symm (W₀ (e (WithLp.toLp 2 (1, diagOp (g x) (φ x) (w₀ x))))) = _
      rw [hin, hW₀ x, hout]
    have hw_eq : ∀ x : X,
        Ring.inverse (1 - D ∘L diagOp (g x) (φ x)) C = w₀ x ∧
          φ x = bidiskRealization A B C D (g x, φ x) := by
      intro x
      have hmax : max ‖g x‖ ‖φ x‖ < 1 := max_lt (hg x) (hφ x)
      have hT_lt : ‖D ∘L diagOp (X₁ := X₁) (X₂ := X₂) (g x) (φ x)‖ < 1 := by
        calc ‖D ∘L diagOp (X₁ := X₁) (X₂ := X₂) (g x) (φ x)‖
            ≤ ‖D‖ * ‖diagOp (X₁ := X₁) (X₂ := X₂) (g x) (φ x)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * max ‖g x‖ ‖φ x‖ :=
              mul_le_mul hD_norm (norm_diagOp_le (X₁ := X₁) (X₂ := X₂) (g x) (φ x))
                (norm_nonneg (diagOp (X₁ := X₁) (X₂ := X₂) (g x) (φ x))) zero_le_one
          _ < 1 := by linarith
      have hx := hact x
      rw [← hblk_V, blockOp_apply] at hx
      have hfst : A + B (diagOp (g x) (φ x) (w₀ x)) = φ x := by
        simpa using congr_arg WithLp.fst hx
      have hsnd : C + (D ∘L diagOp (g x) (φ x)) (w₀ x) = w₀ x := by
        simpa using congr_arg WithLp.snd hx
      have hw_x : w₀ x = Ring.inverse (1 - D ∘L diagOp (g x) (φ x)) C :=
        (eq_inverse_one_sub_iff hT_lt).mp hsnd
      refine ⟨hw_x.symm, ?_⟩
      rw [bidiskRealization_apply, ← hw_x, hfst]
    refine ⟨X₁, X₂, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, U_op, ?_, ?_,
      differentiableOn_bidiskRealization A B C hD_norm,
      fun p hp ↦ norm_bidiskRealization_le_one hblk_norm hp,
      fun x ↦ (hw_eq x).2⟩
    · rw [isNonvanishingVec_iff]
      intro x y
      change ⟪(Ring.inverse (1 - D ∘L diagOp (g y) (φ y)) C).fst,
        (Ring.inverse (1 - D ∘L diagOp (g x) (φ x)) C).fst⟫_ℂ ≠ 0
      rw [(hw_eq y).1, (hw_eq x).1]
      exact hv.apply x y
    · intro x
      change ‖(Ring.inverse (1 - D ∘L diagOp (g x) (φ x)) C).snd‖ < 1
      rw [(hw_eq x).1]
      have hsq : ‖(w₀ x).snd‖ ^ 2 = ‖u x‖ ^ 2 := by
        change ‖WithLp.toLp 2 (u x, (0 : E))‖ ^ 2 = ‖u x‖ ^ 2
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      have heq_norm : ‖(w₀ x).snd‖ = ‖u x‖ := by
        nlinarith [norm_nonneg (w₀ x).snd, norm_nonneg (u x)]
      rw [heq_norm]; exact hu x
  · rintro ⟨X₁, X₂, _, _, _, _, _, _, U_op, hv_nv, hu_lt, _, _, hφ_eq⟩
    let V_op := U_op.toLinearIsometry.toContinuousLinearMap
    have hV_norm : ‖V_op‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound V_op zero_le_one fun z ↦ by simp [V_op]
    let A : ℂ := block11 V_op 1; let B := block12 V_op
    let C := block21 V_op 1; let D := block22 V_op
    have hblk_V : blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) A) B
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) C) D = V_op :=
      blockOp_scalarFirst_eq V_op
    have hD_norm : ‖D‖ ≤ 1 := norm_block22_le_one (hblk_V.symm ▸ hV_norm)
    let w : X → WithLp 2 (X₁ × X₂) :=
      fun x ↦ Ring.inverse (1 - D ∘L diagOp (g x) (φ x)) C
    have hU_act : ∀ x : X,
        U_op (WithLp.toLp 2 (1, diagOp (g x) (φ x) (w x))) =
          WithLp.toLp 2 (φ x, w x) := by
      intro x
      have hmax : max ‖g x‖ ‖φ x‖ < 1 := max_lt (hg x) (hφ x)
      have hT_lt : ‖D ∘L diagOp (X₁ := X₁) (X₂ := X₂) (g x) (φ x)‖ < 1 := by
        calc ‖D ∘L diagOp (X₁ := X₁) (X₂ := X₂) (g x) (φ x)‖
            ≤ ‖D‖ * ‖diagOp (X₁ := X₁) (X₂ := X₂) (g x) (φ x)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * max ‖g x‖ ‖φ x‖ :=
              mul_le_mul hD_norm (norm_diagOp_le (X₁ := X₁) (X₂ := X₂) (g x) (φ x))
                (norm_nonneg (diagOp (X₁ := X₁) (X₂ := X₂) (g x) (φ x))) zero_le_one
          _ < 1 := by linarith
      have hsnd : C + D (diagOp (g x) (φ x) (w x)) = w x :=
        (eq_inverse_one_sub_iff hT_lt).mpr rfl
      have hfst : A + B (diagOp (g x) (φ x) (w x)) = φ x := by
        simpa [bidiskRealization_apply] using (hφ_eq x).symm
      change V_op (WithLp.toLp 2 (1, diagOp (g x) (φ x) (w x))) = _
      rw [← hblk_V, blockOp_apply]
      apply (WithLp.equiv 2 _).injective
      ext
      · simpa using hfst
      · simpa using hsnd
    refine ⟨X₂, X₁, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance,
      fun x ↦ (w x).snd, fun x ↦ (w x).fst, hu_lt, hv_nv, fun x y ↦ ?_⟩
    have hinn : ⟪WithLp.toLp 2 ((1 : ℂ), diagOp (g y) (φ y) (w y)),
        WithLp.toLp 2 ((1 : ℂ), diagOp (g x) (φ x) (w x))⟫_ℂ =
        ⟪WithLp.toLp 2 (φ y, w y), WithLp.toLp 2 (φ x, w x)⟫_ℂ := by
      rw [← U_op.inner_map_map, hU_act y, hU_act x]
    have hw_eta : ∀ z : X, w z = WithLp.toLp 2 ((w z).fst, (w z).snd) := fun _ ↦ rfl
    rw [hw_eta y, hw_eta x, diagOp_apply, diagOp_apply] at hinn
    simp only [inner_toLp, RCLike.inner_apply, inner_smul_left, inner_smul_right, map_one,
      mul_one] at hinn
    rw [div_eq_div_iff (one_sub_mul_conj_ne_zero (hg x) (hg y))
      (one_sub_inner_ne_zero (hu_lt y) (hu_lt x))]
    linear_combination hinn

/-- Equivalence between the hybrid bidisk realization condition and the unitary Agler bidisk
realization condition for `szegoTypeKernel g` and `φ`. -/
theorem szegoHybridBidiskCond_iff_unitaryBidisk {X : Type u} {g φ : X → ℂ}
    (hg : ∀ x : X, ‖g x‖ < 1) (hφ : ∀ x : X, ‖φ x‖ < 1) :
    SzegoHybridBidiskCond g φ ↔ SzegoUnitaryBidiskCond g φ :=
  (szegoFactorCond1_iff_hybridBidisk hg hφ).symm.trans
    (szegoFactorCond1_iff_unitaryBidisk hg hφ)

/-- **Complete Pick factor characterization for Szegő-type kernels**: for any `g, φ : X → ℂ`
taking values in the open unit disk, the kernel factorization condition `SzegoFactorCond1 g φ`,
the hybrid 1D/bidisk realization condition `SzegoHybridBidiskCond g φ`, and the unitary Agler
bidisk realization condition `SzegoUnitaryBidiskCond g φ` are pairwise equivalent. -/
theorem szegoType_completePickFactor_tfae {X : Type u} {g φ : X → ℂ}
    (hg : ∀ x : X, ‖g x‖ < 1) (hφ : ∀ x : X, ‖φ x‖ < 1) :
    List.TFAE [SzegoFactorCond1 g φ, SzegoHybridBidiskCond g φ, SzegoUnitaryBidiskCond g φ] :=
  tfae_three (szegoFactorCond1_iff_hybridBidisk hg hφ)
    (szegoFactorCond1_iff_unitaryBidisk hg hφ)

/-- When `g x₀ = 0` and `φ x₀ = 0`, the Hilbert-space feature maps `(u, v)` in
`SzegoFactorCond1 g φ` can be simultaneously normalized at `x₀` via `hilbertBallMobius (u x₀)` and
scalar rescaling `v' x = (‖v x₀‖ / ⟪v x₀, v x⟫_ℂ) • v x` so that `u' x₀ = 0` and
`IsNormalizedVecAt v' x₀`. -/
theorem exists_normalized_szegoType_factor {X : Type u} {x₀ : X} {g φ : X → ℂ}
    (hg0 : g x₀ = 0) (hφ0 : φ x₀ = 0) (h : SzegoFactorCond1 g φ) :
    ∃ (U V : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
      (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
      (u : X → U) (v : X → V),
      u x₀ = 0 ∧ (∀ x : X, ‖u x‖ < 1) ∧ IsNonvanishingVec v ∧ IsNormalizedVecAt v x₀ ∧
      ∀ x y : X,
        (1 - φ x * starRingEnd ℂ (φ y)) / (1 - g x * starRingEnd ℂ (g y)) =
          ⟪v y, v x⟫_ℂ / (1 - ⟪u y, u x⟫_ℂ) := by
  rcases h with ⟨U, V, _, _, _, _, _, _, u, v, hu, hv, hfac⟩
  have hv0_rel : ∀ x : X, ⟪v x₀, v x⟫_ℂ = 1 - ⟪u x₀, u x⟫_ℂ := by
    intro x
    have hx0 := hfac x x₀
    simp only [hφ0, hg0, map_zero, mul_zero, sub_zero, div_one] at hx0
    simpa using ((eq_div_iff (one_sub_inner_ne_zero (hu x₀) (hu x))).mp hx0).symm
  have hv0_left : ∀ y : X, ⟪v y, v x₀⟫_ℂ = 1 - ⟪u y, u x₀⟫_ℂ := by
    intro y; simpa [inner_conj_symm] using congr_arg (starRingEnd ℂ) (hv0_rel y)
  have hv0_norm_sq : (((‖v x₀‖ ^ 2 : ℝ)) : ℂ) = (((1 - ‖u x₀‖ ^ 2 : ℝ)) : ℂ) := by
    have h0 := hv0_rel x₀
    have hv00 : ⟪v x₀, v x₀⟫_ℂ = ((‖v x₀‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    have hu00 : ⟪u x₀, u x₀⟫_ℂ = ((‖u x₀‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    rw [hv00, hu00] at h0; rw [h0]; push_cast; ring
  have hv0_ne : (‖v x₀‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hv.apply_ne_zero x₀))
  have hv00_ne : (((‖v x₀‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_pow]; exact pow_ne_zero 2 hv0_ne
  let u' : X → U := fun x ↦ hilbertBallMobius (u x₀) (u x)
  let v' : X → V := fun x ↦ (((‖v x₀‖ : ℝ) : ℂ) / ⟪v x₀, v x⟫_ℂ) • v x
  have hv'_inner : ∀ x y : X,
      ⟪v' y, v' x⟫_ℂ =
        (((‖v x₀‖ ^ 2 : ℝ)) : ℂ) * ⟪v y, v x⟫_ℂ /
          (⟪v y, v x₀⟫_ℂ * ⟪v x₀, v x⟫_ℂ) := by
    intro x y; dsimp [v']
    rw [inner_smul_left, inner_smul_right, map_div₀, Complex.conj_ofReal, inner_conj_symm,
      Complex.ofReal_pow]
    ring
  refine ⟨U, V, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, u', v',
    hilbertBallMobius_self (hu x₀),
    fun x ↦ norm_hilbertBallMobius_lt_one (hu x₀) (hu x), ?_, ?_, fun x y ↦ ?_⟩
  · rw [isNonvanishingVec_iff]
    intro x y; rw [hv'_inner x y]
    exact div_ne_zero (mul_ne_zero hv00_ne (hv.apply x y))
      (mul_ne_zero (hv.apply x₀ y) (hv.apply x x₀))
  · rw [isNormalizedVecAt_iff]
    intro x; rw [hv'_inner x x₀]
    have hv00 : ⟪v x₀, v x₀⟫_ℂ = ((‖v x₀‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    have hv0x : ⟪v x₀, v x⟫_ℂ ≠ 0 := hv.apply x x₀
    rw [hv00]; field_simp [hv0x, hv00_ne]
  · rw [hfac x y, hv'_inner x y]
    have hmob := inner_hilbertBallMobius (hu x₀) (hu y) (hu x)
    change _ = _ / (1 - ⟪hilbertBallMobius (u x₀) (u y), hilbertBallMobius (u x₀) (u x)⟫_ℂ)
    rw [hmob, ← hv0_norm_sq, ← hv0_left y, ← hv0_rel x]
    have hy0 : ⟪v y, v x₀⟫_ℂ ≠ 0 := hv.apply x₀ y
    have h0x : ⟪v x₀, v x⟫_ℂ ≠ 0 := hv.apply x x₀
    have hu_ne : 1 - ⟪u y, u x⟫_ℂ ≠ 0 := one_sub_inner_ne_zero (hu y) (hu x)
    field_simp [hv00_ne, hy0, h0x, hu_ne]

/-! ### When a Szegő-type de Branges--Rovnyak kernel is itself complete Pick -/

private lemma isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_of_factor
    {X : Type u} {g φ : X → ℂ} (hg : ∀ x : X, ‖g x‖ < 1) (hφ : ∀ x : X, ‖φ x‖ < 1)
    {ψ_tilde : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ_tilde (ball (0 : ℂ) 1))
    (hψ_norm : ∀ w ∈ ball (0 : ℂ) 1, ‖ψ_tilde w‖ ≤ 1)
    (hφ_eq : ∀ x : X, φ x = g x * ψ_tilde (φ x)) :
    IsCompletePickKernel (deBrangesRovnyakKernel φ (szegoTypeKernel g)) := by
  let multL : ℂ →L[ℂ] (ℂ →L[ℂ] ℂ) := (ContinuousLinearMap.smulRightL ℂ ℂ ℂ) (1 : ℂ →L[ℂ] ℂ)
  let Θ : ℂ → ℂ →L[ℂ] ℂ := fun w ↦ multL (ψ_tilde w)
  have hΘ_diff : DifferentiableOn ℂ Θ (ball (0 : ℂ) 1) :=
    multL.differentiable.comp_differentiableOn hψ_diff
  have hΘ_norm : ∀ w ∈ ball (0 : ℂ) 1, ‖Θ w‖ ≤ 1 := fun w hw ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      change ‖z • ψ_tilde w‖ ≤ 1 * ‖z‖; rw [norm_smul, one_mul, mul_comm]
      exact mul_le_of_le_one_left (norm_nonneg z) (hψ_norm w hw)
  have hΘ_eval : ∀ x : X, Θ (φ x) (g x) = φ x := fun x ↦ by
    change g x • ψ_tilde (φ x) = φ x; simpa [smul_eq_mul] using (hφ_eq x).symm
  have hK_psd := isPosSemidefKernel_schurPick hΘ_diff hΘ_norm hφ g
  obtain ⟨U, _, _, _, u, hu_eq⟩ := exists_kolmogorov_decomposition hK_psd
  have hK_simp : ∀ x y : X,
      (g x * starRingEnd ℂ (g y) - φ x * starRingEnd ℂ (φ y)) /
        (1 - φ x * starRingEnd ℂ (φ y)) = ⟪u y, u x⟫_ℂ := fun x y ↦ by
    rw [← hu_eq x y, hΘ_eval x, hΘ_eval y]; simp [RCLike.inner_apply]
  have hu_lt : ∀ x : X, ‖u x‖ < 1 := by
    intro x
    have huu : (⟪u x, u x⟫_ℂ).re = ‖u x‖ ^ 2 := by
      have h' : ⟪u x, u x⟫_ℂ = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
      rw [h', Complex.ofReal_re]
    have hnum : g x * starRingEnd ℂ (g x) - φ x * starRingEnd ℂ (φ x) =
        (((‖g x‖ ^ 2 - ‖φ x‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]; push_cast; ring
    have hden : 1 - φ x * starRingEnd ℂ (φ x) = (((1 - ‖φ x‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have hdiag' : (‖g x‖ ^ 2 - ‖φ x‖ ^ 2) / (1 - ‖φ x‖ ^ 2) = ‖u x‖ ^ 2 := by
      have hd2 := congr_arg Complex.re (hK_simp x x)
      rwa [huu, hnum, hden, ← Complex.ofReal_div, Complex.ofReal_re] at hd2
    have hφ_pos : 0 < 1 - ‖φ x‖ ^ 2 := by nlinarith [hφ x, norm_nonneg (φ x)]
    have hlt1 : (‖g x‖ ^ 2 - ‖φ x‖ ^ 2) / (1 - ‖φ x‖ ^ 2) < 1 := by
      rw [div_lt_one hφ_pos]; nlinarith [hg x, norm_nonneg (g x)]
    nlinarith [norm_nonneg (u x)]
  rw [isCompletePickKernel_iff]
  refine ⟨U, inferInstance, inferInstance, inferInstance, fun _ ↦ 1, u,
    fun _ ↦ one_ne_zero, hu_lt, fun x y ↦ ?_⟩
  have hden_φ : 1 - φ x * starRingEnd ℂ (φ y) ≠ 0 := one_sub_mul_conj_ne_zero (hφ x) (hφ y)
  have hden_g : 1 - g x * starRingEnd ℂ (g y) ≠ 0 := one_sub_mul_conj_ne_zero (hg x) (hg y)
  have h1u : 1 - ⟪u y, u x⟫_ℂ =
      (1 - g x * starRingEnd ℂ (g y)) / (1 - φ x * starRingEnd ℂ (φ y)) := by
    rw [← hK_simp x y]; field_simp [hden_φ]; ring
  rw [deBrangesRovnyakKernel_apply, szegoTypeKernel_apply, h1u]
  simp only [map_one, mul_one]; field_simp [hden_φ, hden_g]

private lemma exists_psi_tilde_of_scalarBlockOp {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {g φ : X → ℂ} {b c : H} {D : H →L[ℂ] H} {α : ℂ}
    (hV_norm : ‖scalarBlockOp α b c D‖ ≤ 1)
    (hψ_lt : ∀ x : X, ‖g x * ⟪b, Ring.inverse (1 - φ x • D) c⟫_ℂ‖ < 1)
    (hφ_eq : ∀ x : X, φ x = α * g x / (1 - g x * ⟪b, Ring.inverse (1 - φ x • D) c⟫_ℂ)) :
    ∃ ψ_tilde : ℂ → ℂ, DifferentiableOn ℂ ψ_tilde (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖ψ_tilde w‖ ≤ 1) ∧
      ∀ x : X, φ x = g x * ψ_tilde (φ x) := by
  have hV_blk : ‖blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) α) (innerSL ℂ b)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) D‖ ≤ 1 := by rwa [← scalarBlockOp_def]
  have hD_le : ‖D‖ ≤ 1 := norm_block22_le_one hV_blk
  let R := realization1D (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) α) (innerSL ℂ b)
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) D
  let ψ_tilde : ℂ → ℂ := fun w ↦ R w 1
  have hψ_diff : DifferentiableOn ℂ ψ_tilde (ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).differentiable.comp_differentiableOn
      (differentiableOn_realization1D _ _ _ hD_le)
  have hψ_norm : ∀ w ∈ ball (0 : ℂ) 1, ‖ψ_tilde w‖ ≤ 1 := fun w hw ↦ by
    have hR := norm_realization1D_le_one hV_blk hw
    simpa [ψ_tilde] using (ContinuousLinearMap.le_opNorm (R w) (1 : ℂ)).trans
      (mul_le_of_le_one_left (by positivity) hR)
  refine ⟨ψ_tilde, hψ_diff, hψ_norm, fun x ↦ ?_⟩
  have hψ_val : ψ_tilde (φ x) = α + φ x * ⟪b, Ring.inverse (1 - φ x • D) c⟫_ℂ := by
    simp [ψ_tilde, R, realization1D_apply]
  set ψx : ℂ := g x * ⟪b, Ring.inverse (1 - φ x • D) c⟫_ℂ
  have h1ψ_ne : 1 - ψx ≠ 0 := fun h0 ↦ by
    have hlt : ‖ψx‖ < 1 := hψ_lt x
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hmul : φ x * (1 - ψx) = α * g x := (eq_div_iff h1ψ_ne).mp (hφ_eq x)
  rw [hψ_val]; dsimp [ψx] at hmul; linear_combination hmul

/-- **Complete Pick characterization for Szegő-type de Branges--Rovnyak kernels**: for
`g, φ : X → ℂ` mapping into `Metric.ball 0 1` and vanishing at `x₀ : X`, `k_g^φ` is a complete
Pick kernel if and only if `φ` admits a contractive `2 × 2` block-operator representation
`φ x = α * g x / (1 - ψ x)` with `‖α‖ ≤ 1`, `‖scalarBlockOp α b c D‖ ≤ 1`, and strictly
contractive `ψ x = g x * ⟪b, (1 - φ x • D)⁻¹ c⟫_ℂ`. -/
theorem isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_iff
    {X : Type u} {x₀ : X} {g φ : X → ℂ}
    (hg0 : g x₀ = 0) (hφ0 : φ x₀ = 0)
    (hg : ∀ x : X, ‖g x‖ < 1) (hφ : ∀ x : X, ‖φ x‖ < 1) :
    IsCompletePickKernel (deBrangesRovnyakKernel φ (szegoTypeKernel g)) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (b c : H) (D : H →L[ℂ] H) (α : ℂ),
        ‖α‖ ≤ 1 ∧ ‖scalarBlockOp α b c D‖ ≤ 1 ∧
        let ψ : X → ℂ := fun x ↦ g x * ⟪b, Ring.inverse (1 - φ x • D) c⟫_ℂ
        (∀ x : X, ‖ψ x‖ < 1) ∧
        ∀ x : X, φ x = α * g x / (1 - ψ x) := by
  constructor
  · intro hk
    have hnorm : IsNormalizedAt (deBrangesRovnyakKernel φ (szegoTypeKernel g)) x₀ := by
      rw [isNormalizedAt_iff]; intro x
      simp [deBrangesRovnyakKernel_apply, szegoTypeKernel_apply, hφ0, hg0]
    have hnorm_cp := (hnorm.isCompletePickKernel_iff).mp hk
    rw [isNormalizedCompletePickKernel_iff] at hnorm_cp
    rcases hnorm_cp with ⟨H, _, _, _, u, _, hu_lt, heq⟩
    let p₁ : X → WithLp 2 (ℂ × H) := fun x ↦ WithLp.toLp 2 (g x, φ x • u x)
    let p₂ : X → WithLp 2 (ℂ × H) := fun x ↦ WithLp.toLp 2 (φ x, u x)
    have hgram : ∀ x y : X, ⟪p₁ y, p₁ x⟫_ℂ = ⟪p₂ y, p₂ x⟫_ℂ := by
      intro x y
      have hxy := heq x y
      rw [deBrangesRovnyakKernel_apply, szegoTypeKernel_apply] at hxy
      have hdiv : (1 - φ x * starRingEnd ℂ (φ y)) / (1 - g x * starRingEnd ℂ (g y)) =
          1 / (1 - ⟪u y, u x⟫_ℂ) := by simpa [div_eq_mul_inv] using hxy
      have hcross : (1 - φ x * starRingEnd ℂ (φ y)) * (1 - ⟪u y, u x⟫_ℂ) =
          1 - g x * starRingEnd ℂ (g y) := by
        simpa using (div_eq_div_iff (one_sub_mul_conj_ne_zero (hg x) (hg y))
          (one_sub_inner_ne_zero (hu_lt y) (hu_lt x))).mp hdiv
      dsimp only [p₁, p₂]
      simp only [inner_toLp, RCLike.inner_apply, inner_smul_left, inner_smul_right]
      linear_combination hcross
    obtain ⟨V, hV_norm, hV_act⟩ := exists_contractive_lurking_isometry hgram
    obtain ⟨α, b, c, D, rfl⟩ := exists_eq_scalarBlockOp V
    have hV_blk : ‖blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) α) (innerSL ℂ b)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) D‖ ≤ 1 := by rwa [← scalarBlockOp_def]
    have hα_le : ‖α‖ ≤ 1 := by
      have hcol1 := norm_sq_block_col1_le hV_blk (1 : ℂ)
      have hsmul1 : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) α 1 = α := by simp
      have hsmul2 : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c 1 = c := by simp
      rw [hsmul1, hsmul2, norm_one, one_pow] at hcol1
      nlinarith [norm_nonneg α, sq_nonneg ‖c‖]
    have hD_le : ‖D‖ ≤ 1 := norm_block22_le_one hV_blk
    have hb_le : ‖b‖ ≤ 1 := by
      have hcol2 := norm_sq_block_col2_le hV_blk b
      have hbb : ‖(innerSL ℂ b) b‖ = ‖b‖ ^ 2 := by
        rw [innerSL_apply_apply]
        have h' : ⟪b, b⟫_ℂ = ((‖b‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
        rw [h', Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [hbb] at hcol2
      by_contra hb_gt; push Not at hb_gt; have hb2_gt : 1 < ‖b‖ ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖D b‖]
    let ψ : X → ℂ := fun x ↦ g x * ⟪b, Ring.inverse (1 - φ x • D) c⟫_ℂ
    have hu_formula : ∀ x : X, u x = g x • Ring.inverse (1 - φ x • D) c := by
      intro x
      have hact := hV_act x; dsimp only [p₁, p₂] at hact; rw [scalarBlockOp_apply] at hact
      have hsnd : g x • c + (φ x • D) (u x) = u x := by
        simpa [map_smul] using congr_arg WithLp.snd hact
      have hφD : ‖φ x • D‖ < 1 := by
        calc ‖φ x • D‖ = ‖φ x‖ * ‖D‖ := norm_smul _ _
          _ ≤ ‖φ x‖ * 1 := mul_le_mul_of_nonneg_left hD_le (norm_nonneg _)
          _ < 1 := by linarith [hφ x]
      rw [(eq_inverse_one_sub_iff hφD).mp hsnd, map_smul]
    have hψ_eq_inner : ∀ x : X, ψ x = ⟪b, u x⟫_ℂ := fun x ↦ by
      dsimp [ψ]; rw [hu_formula x, inner_smul_right]
    have hψ_lt : ∀ x : X, ‖ψ x‖ < 1 := fun x ↦ by
      rw [hψ_eq_inner x]
      calc ‖⟪b, u x⟫_ℂ‖ ≤ ‖b‖ * ‖u x‖ := norm_inner_le_norm b (u x)
        _ ≤ 1 * ‖u x‖ := mul_le_mul_of_nonneg_right hb_le (norm_nonneg _)
        _ < 1 := by linarith [hu_lt x]
    refine ⟨H, inferInstance, inferInstance, inferInstance, b, c, D, α, hα_le, hV_norm,
      hψ_lt, fun x ↦ ?_⟩
    have hact := hV_act x; dsimp only [p₁, p₂] at hact; rw [scalarBlockOp_apply] at hact
    have hfst : α * g x + ⟪b, φ x • u x⟫_ℂ = φ x := congr_arg WithLp.fst hact
    rw [inner_smul_right, ← hψ_eq_inner x] at hfst
    have h1ψ_ne : 1 - ψ x ≠ 0 := fun h0 ↦ by
      have hlt := hψ_lt x; rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
    rw [eq_div_iff h1ψ_ne]; linear_combination -hfst
  · rintro ⟨H, _, _, _, b, c, D, α, _, hV_norm, hψ_lt, hφ_eq⟩
    obtain ⟨ψ_tilde, hψ_diff, hψ_norm, hfac⟩ :=
      exists_psi_tilde_of_scalarBlockOp hV_norm hψ_lt hφ_eq
    exact isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_of_factor hg hφ
      hψ_diff hψ_norm hfac

private lemma differentiableOn_szegoPsi {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : Set E} {g φ : E → ℂ} (hg_diff : DifferentiableOn ℂ g Ω)
    (hφ_diff : DifferentiableOn ℂ φ Ω) (hφ_maps : MapsTo φ Ω (ball (0 : ℂ) 1))
    (b c : H) {D : H →L[ℂ] H} (hD : ‖D‖ ≤ 1) :
    DifferentiableOn ℂ (fun x : E ↦ g x * ⟪b, Ring.inverse (1 - φ x • D) c⟫_ℂ) Ω := by
  have hres_ball : DifferentiableOn ℂ
      (fun w : ℂ ↦ (innerSL ℂ b) (Ring.inverse ((1 : H →L[ℂ] H) - w • D) c))
      (ball (0 : ℂ) 1) := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hwD : ‖w • D‖ < 1 := by
      calc ‖w • D‖ = ‖w‖ * ‖D‖ := norm_smul w D
        _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hD (norm_nonneg w)
        _ < 1 := by linarith
    have hunit : IsUnit ((1 : H →L[ℂ] H) - w • D) := isUnit_one_sub_of_norm_lt_one hwD
    have h1 : DifferentiableWithinAt ℂ (fun ζ : ℂ ↦ (1 : H →L[ℂ] H) - ζ • D)
        (ball (0 : ℂ) 1) w :=
      (differentiableWithinAt_const 1).sub (differentiableWithinAt_id.smul_const D)
    have hinv : DifferentiableWithinAt ℂ
        (fun ζ : ℂ ↦ Ring.inverse ((1 : H →L[ℂ] H) - ζ • D)) (ball (0 : ℂ) 1) w :=
      h1.inverse hunit
    let evalL : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ b).comp (ContinuousLinearMap.apply ℂ H c)
    exact evalL.differentiableAt.comp_differentiableWithinAt w hinv
  exact hg_diff.mul (hres_ball.comp hφ_diff hφ_maps)

/-- **Holomorphic complete Pick characterization for Szegő-type de Branges--Rovnyak kernels**:
on a subset `Ω` of a complex normed space `E`, if `g, φ : E → ℂ` are holomorphic on `Ω`, map `Ω`
into `Metric.ball 0 1`, and vanish at `x₀ ∈ Ω`, then `k_g^φ` on `Ω` is a complete Pick kernel if
and only if `φ` admits the contractive `scalarBlockOp` representation with holomorphic strictly
contractive `ψ` on `Ω`. -/
theorem isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_holomorphic_iff
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E} {x₀ : E} {g φ : E → ℂ}
    (hx₀ : x₀ ∈ Ω) (hg_diff : DifferentiableOn ℂ g Ω) (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hg_maps : Set.MapsTo g Ω (Metric.ball 0 1)) (hφ_maps : Set.MapsTo φ Ω (Metric.ball 0 1))
    (hg0 : g x₀ = 0) (hφ0 : φ x₀ = 0) :
    IsCompletePickKernel
        (fun x y : Ω ↦ deBrangesRovnyakKernel φ (szegoTypeKernel g) x.1 y.1) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (b c : H) (D : H →L[ℂ] H) (α : ℂ),
        ‖α‖ ≤ 1 ∧ ‖scalarBlockOp α b c D‖ ≤ 1 ∧
        let ψ : E → ℂ := fun x ↦ g x * ⟪b, Ring.inverse (1 - φ x • D) c⟫_ℂ
        DifferentiableOn ℂ ψ Ω ∧
        (∀ x ∈ Ω, ‖ψ x‖ < 1) ∧
        ∀ x ∈ Ω, φ x = α * g x / (1 - ψ x) := by
  let x₀' : Ω := ⟨x₀, hx₀⟩
  let g' : Ω → ℂ := fun x ↦ g x.1
  let φ' : Ω → ℂ := fun x ↦ φ x.1
  have hg' : ∀ x : Ω, ‖g' x‖ < 1 := fun x ↦ mem_ball_zero_iff.mp (hg_maps x.2)
  have hφ' : ∀ x : Ω, ‖φ' x‖ < 1 := fun x ↦ mem_ball_zero_iff.mp (hφ_maps x.2)
  have hbase := isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_iff
    (x₀ := x₀') (g := g') (φ := φ') hg0 hφ0 hg' hφ'
  have hker_eq : (fun x y : Ω ↦ deBrangesRovnyakKernel φ (szegoTypeKernel g) x.1 y.1) =
      deBrangesRovnyakKernel φ' (szegoTypeKernel g') := by
    ext x y; simp [g', φ', deBrangesRovnyakKernel_apply, szegoTypeKernel_apply]
  rw [hker_eq]
  constructor
  · intro hk
    obtain ⟨H, _, _, _, b, c, D, α, hα, hV, hψ_lt, hφ_eq⟩ := hbase.mp hk
    have hV_blk : ‖blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) α) (innerSL ℂ b)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) D‖ ≤ 1 := by
      rwa [← scalarBlockOp_def]
    have hD : ‖D‖ ≤ 1 := norm_block22_le_one hV_blk
    refine ⟨H, inferInstance, inferInstance, inferInstance, b, c, D, α, hα, hV,
      differentiableOn_szegoPsi hg_diff hφ_diff hφ_maps b c hD,
      fun x hx ↦ hψ_lt ⟨x, hx⟩, fun x hx ↦ hφ_eq ⟨x, hx⟩⟩
  · rintro ⟨H, _, _, _, b, c, D, α, hα, hV, _, hψ_lt, hφ_eq⟩
    exact hbase.mpr ⟨H, inferInstance, inferInstance, inferInstance, b, c, D, α, hα, hV,
      fun x ↦ hψ_lt x.1 x.2, fun x ↦ hφ_eq x.1 x.2⟩

/-- **Unit-disk Szegő complete Pick characterization**: for a holomorphic map `φ : 𝔻 → 𝔻` with
`φ 0 = 0`, the following are equivalent:
1. the de Branges--Rovnyak kernel `s^φ` on `𝔻` is a complete Pick kernel;
2. there exists a contractive holomorphic `ψ_tilde` on `𝔻` such that `φ z = z * ψ_tilde (φ z)` on
   `𝔻` (Chu's criterion);
3. `φ` admits a contractive `scalarBlockOp` representation `φ z = α * z / (1 - ψ z)` on `𝔻` with
   holomorphic strictly contractive `ψ z = z * ⟪b, (1 - φ z • D)⁻¹ c⟫_ℂ`. -/
theorem szego_deBrangesRovnyak_completePick_tfae {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hφ0 : φ 0 = 0) :
    List.TFAE
      [IsCompletePickKernel
          (fun z w : Metric.ball (0 : ℂ) 1 ↦ deBrangesRovnyakKernel φ szegoKernel z.1 w.1),
        ∃ ψ_tilde : ℂ → ℂ, DifferentiableOn ℂ ψ_tilde (Metric.ball (0 : ℂ) 1) ∧
          (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ψ_tilde w‖ ≤ 1) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = z * ψ_tilde (φ z),
        ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
          (b c : H) (D : H →L[ℂ] H) (α : ℂ),
          ‖α‖ ≤ 1 ∧ ‖scalarBlockOp α b c D‖ ≤ 1 ∧
          let ψ : ℂ → ℂ := fun z ↦ z * ⟪b, Ring.inverse (1 - φ z • D) c⟫_ℂ
          DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ < 1) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = α * z / (1 - ψ z)] := by
  have hhol := isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_holomorphic_iff
    (Ω := ball (0 : ℂ) 1) (x₀ := 0) (g := id) (φ := φ)
    (mem_ball_self zero_lt_one) differentiableOn_id hφ_diff
    (fun _ hz ↦ hz) hφ_maps rfl hφ0
  have hker_eq : (fun z w : ball (0 : ℂ) 1 ↦ deBrangesRovnyakKernel φ szegoKernel z.1 w.1) =
      fun z w : ball (0 : ℂ) 1 ↦ deBrangesRovnyakKernel φ (szegoTypeKernel id) z.1 w.1 := by
    ext z w; simp [deBrangesRovnyakKernel_apply, szegoKernel_apply, szegoTypeKernel_apply]
  refine tfae_three_cycle ?_ ?_ ?_
  · intro hk
    rw [hker_eq] at hk
    simpa using hhol.mp hk
  · rintro ⟨H, _, _, _, b, c, D, α, _, hV, _, hψ_lt, hφ_eq⟩
    obtain ⟨ψ_tilde, hψ_diff, hψ_norm, hfac⟩ :=
      exists_psi_tilde_of_scalarBlockOp (X := ball (0 : ℂ) 1)
        (g := fun z ↦ z.1) (φ := fun z ↦ φ z.1)
        hV (fun z ↦ hψ_lt z.1 z.2) (fun z ↦ hφ_eq z.1 z.2)
    exact ⟨ψ_tilde, hψ_diff, hψ_norm, fun z hz ↦ hfac ⟨z, hz⟩⟩
  · rintro ⟨ψ_tilde, hψ_diff, hψ_norm, hφ_eq⟩
    have hg' : ∀ z : ball (0 : ℂ) 1, ‖z.1‖ < 1 := fun z ↦ mem_ball_zero_iff.mp z.2
    have hφ' : ∀ z : ball (0 : ℂ) 1, ‖φ z.1‖ < 1 :=
      fun z ↦ mem_ball_zero_iff.mp (hφ_maps z.2)
    have hcp := isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_of_factor
      (g := fun z : ball (0 : ℂ) 1 ↦ z.1) (φ := fun z : ball (0 : ℂ) 1 ↦ φ z.1)
      hg' hφ' hψ_diff hψ_norm (fun z ↦ hφ_eq z.1 z.2)
    refine hcp.congr fun z w ↦ ?_
    simp [deBrangesRovnyakKernel_apply, szegoKernel_apply, szegoTypeKernel_apply]

private lemma isCompletePickKernel_comp {X Y : Type u} {k : X → X → ℂ}
    (hk : IsCompletePickKernel k) (f : Y → X) :
    IsCompletePickKernel fun y₁ y₂ ↦ k (f y₁) (f y₂) := by
  rw [isCompletePickKernel_iff] at hk ⊢
  rcases hk with ⟨U, _, _, _, δ, u, hδ, hu, heq⟩
  exact ⟨U, inferInstance, inferInstance, inferInstance, δ ∘ f, u ∘ f,
    fun y ↦ hδ (f y), fun y ↦ hu (f y), fun y₁ y₂ ↦ heq (f y₁) (f y₂)⟩

private lemma diskMoebius_eq_fun (a : ℂ) :
    diskMoebius a = fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z) :=
  funext (diskMoebius_def a)

private lemma szegoKernel_diskMoebius {a : ℂ} (ha : ‖a‖ < 1) {z w : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    szegoKernel (diskMoebius a z) (diskMoebius a w) =
      let g₀ : ℂ → ℂ :=
        fun t ↦ (1 - starRingEnd ℂ a * t) / ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ)
      g₀ z * starRingEnd ℂ (g₀ w) * szegoKernel z w := by
  have hz_den : 1 - starRingEnd ℂ a * z ≠ 0 := by
    simpa [mul_comm] using one_sub_mul_conj_ne_zero hz ha
  have hw_den : 1 - a * starRingEnd ℂ w ≠ 0 := one_sub_mul_conj_ne_zero ha hw
  have hzw : 1 - z * starRingEnd ℂ w ≠ 0 := one_sub_mul_conj_ne_zero hz hw
  have h1a_ne : 1 - a * starRingEnd ℂ a ≠ 0 := one_sub_mul_conj_ne_zero ha ha
  have hsq_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hsq : ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) =
      1 - a * starRingEnd ℂ a := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsq_pos.le,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have h1sub : 1 - diskMoebius a z * starRingEnd ℂ (diskMoebius a w) =
      (1 - a * starRingEnd ℂ a) * (1 - z * starRingEnd ℂ w) /
        ((1 - starRingEnd ℂ a * z) * (1 - a * starRingEnd ℂ w)) := by
    have hz_den' : 1 - z * starRingEnd ℂ a ≠ 0 := by rwa [mul_comm]
    have hw_den' : 1 - starRingEnd ℂ w * a ≠ 0 := by rwa [mul_comm]
    simp only [diskMoebius_apply, map_div₀, map_sub, map_one, map_mul, starRingEnd_self_apply]
    field_simp [hz_den, hz_den', hw_den, hw_den']; ring
  let g₀ : ℂ → ℂ := fun t ↦ (1 - starRingEnd ℂ a * t) / ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ)
  have hg₀_prod : g₀ z * starRingEnd ℂ (g₀ w) =
      (1 - starRingEnd ℂ a * z) * (1 - a * starRingEnd ℂ w) / (1 - a * starRingEnd ℂ a) := by
    dsimp only [g₀]
    simp only [map_div₀, map_sub, map_one, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    rw [div_mul_div_comm, hsq]
  change szegoKernel (diskMoebius a z) (diskMoebius a w) =
    g₀ z * starRingEnd ℂ (g₀ w) * szegoKernel z w
  rw [hg₀_prod, szegoKernel_apply, szegoKernel_apply, h1sub]
  field_simp [hz_den, hw_den, hzw, h1a_ne]

/-- **Injectivity necessity for the Szegő kernel**: if `φ : ℂ → ℂ` is holomorphic on `𝔻`, maps `𝔻`
into `𝔻`, and makes the de Branges--Rovnyak kernel `s^φ` on `𝔻` a complete Pick kernel, then `φ`
is either constant on `𝔻` or injective on `𝔻`. -/
theorem eq_const_or_injOn_of_isCompletePickKernel_szego {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hk : IsCompletePickKernel
      (fun z w : Metric.ball (0 : ℂ) 1 ↦ deBrangesRovnyakKernel φ szegoKernel z.1 w.1)) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = φ 0) ∨ Set.InjOn φ (Metric.ball (0 : ℂ) 1) := by
  rw [or_iff_not_imp_right]
  intro hnot_inj
  have hex : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, φ z₁ = φ z₂ ∧ z₁ ≠ z₂ := by
    by_contra hall; push Not at hall
    exact hnot_inj fun z₁ hz₁ z₂ hz₂ hfeq ↦ hall z₁ hz₁ z₂ hz₂ hfeq
  rcases hex with ⟨z₁, hz₁, z₂, hz₂, hφ_eq, hne⟩
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hz₂_lt : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
  let a : ℂ := φ z₁
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hφ_maps hz₁)
  let φ₁ : ℂ → ℂ := diskMoebius a ∘ φ
  have hmoeb_a_diff : DifferentiableOn ℂ (diskMoebius a) (ball (0 : ℂ) 1) := by
    rw [diskMoebius_eq_fun]
    exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hφ₁_diff : DifferentiableOn ℂ φ₁ (ball (0 : ℂ) 1) :=
    hmoeb_a_diff.comp hφ_diff hφ_maps
  have hφ₁_maps : MapsTo φ₁ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦
    mem_ball_zero_iff.mpr (norm_diskMoebius_lt_one ha (mem_ball_zero_iff.mp (hφ_maps hz)))
  have hφ₁_z₁ : φ₁ z₁ = 0 := by simp [φ₁, a]
  have hφ₁_z₂ : φ₁ z₂ = 0 := by simp [φ₁, ← hφ_eq, a]
  have hk₁ : IsCompletePickKernel
      (fun z w : ball (0 : ℂ) 1 ↦ deBrangesRovnyakKernel φ₁ szegoKernel z.1 w.1) := by
    have hk_sub : IsCompletePickKernel
        (deBrangesRovnyakKernel (fun z : ball (0 : ℂ) 1 ↦ φ z.1)
          (fun z w : ball (0 : ℂ) 1 ↦ szegoKernel z.1 w.1)) :=
      hk.congr fun z w ↦ by simp [deBrangesRovnyakKernel_apply]
    have hiff := isCompletePickKernel_deBrangesRovnyak_comp_diskMoebius_iff
      (X := ball (0 : ℂ) 1) ha (fun z : ball (0 : ℂ) 1 ↦ mem_ball_zero_iff.mp (hφ_maps z.2))
      (k := fun z w : ball (0 : ℂ) 1 ↦ szegoKernel z.1 w.1)
    exact (hiff.mpr hk_sub).congr fun z w ↦ by simp [φ₁, deBrangesRovnyakKernel_apply]
  let τ : ℂ → ℂ := diskMoebius (-z₁)
  have hneg_z₁ : ‖-z₁‖ < 1 := by simpa using hz₁_lt
  have hτ_diff : DifferentiableOn ℂ τ (ball (0 : ℂ) 1) := by
    dsimp [τ]; rw [diskMoebius_eq_fun]
    exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_z₁
  have hτ_maps : MapsTo τ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦
    mem_ball_zero_iff.mpr (norm_diskMoebius_lt_one hneg_z₁ (mem_ball_zero_iff.mp hw))
  have hτ0 : τ 0 = z₁ := by simp [τ, diskMoebius_apply]
  let w₀ : ℂ := diskMoebius z₁ z₂
  have hw₀_mem : w₀ ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (norm_diskMoebius_lt_one hz₁_lt hz₂_lt)
  have hw₀_ne : w₀ ≠ 0 := by
    rw [show w₀ = (z₂ - z₁) / (1 - starRingEnd ℂ z₁ * z₂) from diskMoebius_apply z₁ z₂]
    refine div_ne_zero (sub_ne_zero.mpr hne.symm) ?_
    simpa [mul_comm] using one_sub_mul_conj_ne_zero hz₂_lt hz₁_lt
  have hleftInv : LeftInvOn τ (diskMoebius z₁) (ball (0 : ℂ) 1) := by
    dsimp [τ]; rw [diskMoebius_eq_fun, diskMoebius_eq_fun]
    exact TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz₁_lt
  have hτ_w₀ : τ w₀ = z₂ := hleftInv hz₂
  let φ₂ : ℂ → ℂ := φ₁ ∘ τ
  have hφ₂_diff : DifferentiableOn ℂ φ₂ (ball (0 : ℂ) 1) := hφ₁_diff.comp hτ_diff hτ_maps
  have hφ₂_maps : MapsTo φ₂ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hφ₁_maps.comp hτ_maps
  have hφ₂_0 : φ₂ 0 = 0 := by simp [φ₂, hτ0, hφ₁_z₁]
  have hφ₂_w₀ : φ₂ w₀ = 0 := by simp [φ₂, hτ_w₀, hφ₁_z₂]
  have hk₂ : IsCompletePickKernel
      (fun z w : ball (0 : ℂ) 1 ↦ deBrangesRovnyakKernel φ₂ szegoKernel z.1 w.1) := by
    let τ_sub : ball (0 : ℂ) 1 → ball (0 : ℂ) 1 := fun z ↦ ⟨τ z.1, hτ_maps z.2⟩
    have hpull := isCompletePickKernel_comp hk₁ τ_sub
    let g₀ : ℂ → ℂ :=
      fun t ↦ (1 - starRingEnd ℂ (-z₁) * t) / ((Real.sqrt (1 - ‖-z₁‖ ^ 2) : ℝ) : ℂ)
    have hg₀_ne : ∀ z : ball (0 : ℂ) 1, g₀ z.1 ≠ 0 := by
      intro z
      have hs_pos : 0 < 1 - ‖-z₁‖ ^ 2 := by nlinarith [norm_nonneg (-z₁)]
      refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs_pos).ne')
      simpa [mul_comm] using one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp z.2) hneg_z₁
    refine (hpull.mul_factor fun z ↦ inv_ne_zero (hg₀_ne z)).congr fun z w ↦ ?_
    have hsz : szegoKernel (diskMoebius (-z₁) z.1) (diskMoebius (-z₁) w.1) =
        g₀ z.1 * starRingEnd ℂ (g₀ w.1) * szegoKernel z.1 w.1 :=
      szegoKernel_diskMoebius hneg_z₁ (mem_ball_zero_iff.mp z.2) (mem_ball_zero_iff.mp w.2)
    dsimp only [τ_sub, φ₂, Function.comp_apply, τ]
    rw [deBrangesRovnyakKernel_apply, deBrangesRovnyakKernel_apply, hsz, map_inv₀]
    have hgz := hg₀_ne z
    have hgw : starRingEnd ℂ (g₀ w.1) ≠ 0 := star_ne_zero.mpr (hg₀_ne w)
    field_simp [hgz, hgw]; simp only [Function.comp_apply]; ring
  have htfae := szego_deBrangesRovnyak_completePick_tfae hφ₂_diff hφ₂_maps hφ₂_0
  have h12 := htfae _ (List.mem_cons_self) _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨ψ_tilde, hψ_diff, hψ_le, hφ₂_fac⟩ := h12.mp hk₂
  have hψ0 : ψ_tilde 0 = 0 := by
    have hw0_eq := hφ₂_fac w₀ hw₀_mem
    rw [hφ₂_w₀] at hw0_eq
    exact (mul_eq_zero.mp hw0_eq.symm).resolve_left hw₀_ne
  have hψ_schwarz : ∀ ζ : ℂ, ‖ζ‖ < 1 → ‖ψ_tilde ζ‖ ≤ ‖ζ‖ := fun ζ hζ ↦
    Complex.norm_le_norm_of_mapsTo_ball hψ_diff
      (fun u hu ↦ mem_closedBall_zero_iff.mpr (hψ_le u hu)) hψ0 hζ
  have hφ₂_zero : ∀ w ∈ ball (0 : ℂ) 1, φ₂ w = 0 := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hφ₂w_lt : ‖φ₂ w‖ < 1 := mem_ball_zero_iff.mp (hφ₂_maps hw)
    have hle : ‖φ₂ w‖ ≤ ‖w‖ * ‖φ₂ w‖ := by
      calc ‖φ₂ w‖ = ‖w * ψ_tilde (φ₂ w)‖ := congr_arg norm (hφ₂_fac w hw)
        _ = ‖w‖ * ‖ψ_tilde (φ₂ w)‖ := norm_mul _ _
        _ ≤ ‖w‖ * ‖φ₂ w‖ :=
          mul_le_mul_of_nonneg_left (hψ_schwarz (φ₂ w) hφ₂w_lt) (norm_nonneg w)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (φ₂ w)])
  have hφ_eq_a : ∀ z ∈ ball (0 : ℂ) 1, φ z = a := by
    intro z hz
    have hdz_mem : diskMoebius z₁ z ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (norm_diskMoebius_lt_one hz₁_lt (mem_ball_zero_iff.mp hz))
    have hφ₁z : φ₁ z = 0 := by
      have h1 := hφ₂_zero (diskMoebius z₁ z) hdz_mem
      dsimp only [φ₂, Function.comp_apply] at h1
      rwa [hleftInv hz] at h1
    rw [show φ₁ z = (φ z - a) / (1 - starRingEnd ℂ a * φ z) by simp [φ₁]] at hφ₁z
    have hden : 1 - starRingEnd ℂ a * φ z ≠ 0 := by
      simpa [mul_comm] using
        one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp (hφ_maps hz)) ha
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hφ₁z).resolve_right hden)
  intro z hz
  rw [hφ_eq_a z hz, hφ_eq_a 0 (mem_ball_self zero_lt_one)]

/-! ### Explicit non-injective monomial example `φ(z) = c² z²` -/

/-- The non-injective quadratic symbol `example32Symbol c z = c ^ 2 * z ^ 2` on the unit disk. -/
def example32Symbol (c z : ℂ) : ℂ := c ^ 2 * z ^ 2

/-- Unfolding identity for `example32Symbol`. -/
lemma example32Symbol_def (c : ℂ) : example32Symbol c = fun z ↦ c ^ 2 * z ^ 2 := by rfl

/-- Pointwise formula for `example32Symbol`. -/
@[simp, grind =]
lemma example32Symbol_apply (c z : ℂ) : example32Symbol c z = c ^ 2 * z ^ 2 := by rfl

/-- For every `c : ℂ` with `c ≠ 0` and `‖c‖ < 1`, the de Branges--Rovnyak kernel `s^(c² z²)` on
`Metric.ball (0 : ℂ) 1` is not a complete Pick kernel. -/
theorem not_isCompletePickKernel_example32 {c : ℂ} (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) :
    ¬ IsCompletePickKernel
      (fun z w : Metric.ball (0 : ℂ) 1 ↦
        deBrangesRovnyakKernel (example32Symbol c) szegoKernel z.1 w.1) := by
  intro hk
  have hdiff : DifferentiableOn ℂ (example32Symbol c) (ball (0 : ℂ) 1) := by
    rw [example32Symbol_def]; exact (differentiableOn_id.pow 2).const_mul (c ^ 2)
  have hmaps : MapsTo (example32Symbol c) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff, example32Symbol_apply, norm_mul, norm_pow, norm_pow]
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    calc ‖c‖ ^ 2 * ‖z‖ ^ 2
        < 1 * 1 := mul_lt_mul'' (by nlinarith [norm_nonneg c]) (by nlinarith [norm_nonneg z])
          (sq_nonneg _) (sq_nonneg _)
      _ = 1 := mul_one 1
  rcases eq_const_or_injOn_of_isCompletePickKernel_szego hdiff hmaps hk with hconst | hinj
  · have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hval := hconst (1 / 2) hhalf
    simp only [example32Symbol_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hval
    exact pow_ne_zero 2 hc0 ((mul_eq_zero.mp hval).resolve_right (by norm_num))
  · have hhalf1 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hhalf2 : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have heq : example32Symbol c (1 / 2) = example32Symbol c (-1 / 2) := by
      rw [example32Symbol_apply, example32Symbol_apply]; ring
    have h12 := hinj hhalf1 hhalf2 heq
    norm_num at h12

/-- Complete Pick factorization of `s^(c² z²)` on `Metric.ball (0 : ℂ) 1` for `‖c‖ < 1`:
`s^(c² z²)(z, w)` factors as `(1 + ‖c‖² z conj(w)) * ((1 - ‖c‖² z conj(w)) / (1 - z conj(w)))`,
where the first factor is the non-vanishing normalized rank-2 positive semi-definite kernel
`⟪(1, c w), (1, c z)⟫_ℂ` and the second factor is a normalized complete Pick kernel at `0`. -/
theorem example32_factorization {c : ℂ} (hc1 : ‖c‖ < 1) :
    let x₀ : Metric.ball (0 : ℂ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    let ℓ : Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1 → ℂ :=
      fun z w ↦ 1 + (‖c‖ : ℂ) ^ 2 * z.1 * starRingEnd ℂ w.1
    let κ : Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1 → ℂ :=
      fun z w ↦ (1 - (‖c‖ : ℂ) ^ 2 * z.1 * starRingEnd ℂ w.1) / (1 - z.1 * starRingEnd ℂ w.1)
    (∀ z w : Metric.ball (0 : ℂ) 1,
      deBrangesRovnyakKernel (example32Symbol c) szegoKernel z.1 w.1 = ℓ z w * κ z w) ∧
    (∀ z w : Metric.ball (0 : ℂ) 1,
      ℓ z w = ⟪WithLp.toLp 2 ((1 : ℂ), c * w.1), WithLp.toLp 2 ((1 : ℂ), c * z.1)⟫_ℂ) ∧
    IsPosSemidefKernel ℓ ∧ IsNonvanishingKernel ℓ ∧
    IsNormalizedAt ℓ x₀ ∧ IsNormalizedCompletePickKernel x₀ κ := by
  intro x₀ ℓ κ
  have hcc : c * starRingEnd ℂ c = (‖c‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hℓ_inner : ∀ z w : ball (0 : ℂ) 1,
      ℓ z w = ⟪WithLp.toLp 2 ((1 : ℂ), c * w.1), WithLp.toLp 2 ((1 : ℂ), c * z.1)⟫_ℂ := by
    intro z w
    simp only [ℓ, inner_toLp, RCLike.inner_apply, map_one, mul_one, map_mul]
    linear_combination z.1 * starRingEnd ℂ w.1 * hcc.symm
  have hfac : ∀ z w : ball (0 : ℂ) 1,
      deBrangesRovnyakKernel (example32Symbol c) szegoKernel z.1 w.1 = ℓ z w * κ z w := by
    intro z w
    have hcc4 : c ^ 2 * starRingEnd ℂ c ^ 2 = (‖c‖ : ℂ) ^ 4 := by
      calc c ^ 2 * starRingEnd ℂ c ^ 2 = (c * starRingEnd ℂ c) ^ 2 := by ring
        _ = ((‖c‖ : ℂ) ^ 2) ^ 2 := by rw [hcc]
        _ = (‖c‖ : ℂ) ^ 4 := by ring
    simp only [deBrangesRovnyakKernel_apply, example32Symbol_apply, szegoKernel_apply, ℓ, κ,
      map_mul, map_pow, div_eq_mul_inv]
    linear_combination -z.1 ^ 2 * starRingEnd ℂ w.1 ^ 2 * (1 - z.1 * starRingEnd ℂ w.1)⁻¹ * hcc4
  have hℓ_psd : IsPosSemidefKernel ℓ :=
    (isPosSemidefKernel_inner fun z : ball (0 : ℂ) 1 ↦ WithLp.toLp 2 ((1 : ℂ), c * z.1)).congr
      fun z w ↦ (hℓ_inner z w).symm
  have hcu : ∀ z : ball (0 : ℂ) 1, ‖(‖c‖ : ℂ) * z.1‖ < 1 := by
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c)]
    calc ‖c‖ * ‖z.1‖ < 1 * 1 :=
          mul_lt_mul'' hc1 (mem_ball_zero_iff.mp z.2) (norm_nonneg _) (norm_nonneg _)
      _ = 1 := mul_one 1
  have hℓ_nv : IsNonvanishingKernel ℓ := by
    rw [isNonvanishingKernel_iff]
    intro z w h0
    have heq : ((‖c‖ : ℂ) * z.1) * starRingEnd ℂ ((‖c‖ : ℂ) * w.1) = -1 := by
      simp only [map_mul, Complex.conj_ofReal]; linear_combination h0
    have hlt : ‖((‖c‖ : ℂ) * z.1) * starRingEnd ℂ ((‖c‖ : ℂ) * w.1)‖ < 1 := by
      calc ‖((‖c‖ : ℂ) * z.1) * starRingEnd ℂ ((‖c‖ : ℂ) * w.1)‖
          = ‖(‖c‖ : ℂ) * z.1‖ * ‖(‖c‖ : ℂ) * w.1‖ := by simp
        _ < 1 * 1 := mul_lt_mul'' (hcu z) (hcu w) (norm_nonneg _) (norm_nonneg _)
        _ = 1 := mul_one 1
    rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hℓ_norm : IsNormalizedAt ℓ x₀ := isNormalizedAt_iff.mpr fun z ↦ by simp [ℓ, x₀]
  have hκ_cp : IsNormalizedCompletePickKernel x₀ κ := by
    have hκ_norm : IsNormalizedAt κ x₀ := isNormalizedAt_iff.mpr fun z ↦ by simp [κ, x₀]
    have hnum_ne : ∀ z w : ball (0 : ℂ) 1, 1 - (‖c‖ : ℂ) ^ 2 * z.1 * starRingEnd ℂ w.1 ≠ 0 := by
      intro z w
      convert one_sub_mul_conj_ne_zero (hcu z) (hcu w) using 1
      simp only [map_mul, Complex.conj_ofReal]; ring
    have h1sub_psd : IsPosSemidefKernel fun z w : ball (0 : ℂ) 1 ↦ 1 - (κ z w)⁻¹ := by
      have hc_pos : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
      have h_id : IsPosSemidefKernel fun z w : ball (0 : ℂ) 1 ↦ z.1 * starRingEnd ℂ w.1 :=
        (isPosSemidefKernel_inner fun z : ball (0 : ℂ) 1 ↦ z.1).congr fun z w ↦ by
          simp [RCLike.inner_apply]
      have h_inv : IsPosSemidefKernel fun z w : ball (0 : ℂ) 1 ↦
          (1 - (‖c‖ : ℂ) ^ 2 * z.1 * starRingEnd ℂ w.1)⁻¹ :=
        (isPosSemidefKernel_inv_one_sub_inner (H := ℂ) hcu).congr fun z w ↦ by
          simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; congr 1; ring
      refine ((h_id.mul h_inv).smul_nonneg hc_pos).congr fun z w ↦ ?_
      have hnum := hnum_ne z w
      dsimp only [κ]; rw [inv_div]; push_cast; field_simp [hnum]; ring
    obtain ⟨U, _, _, _, u, hu⟩ := exists_kolmogorov_decomposition h1sub_psd
    have hu0 : u x₀ = 0 := inner_self_eq_zero.mp <| by
      rw [← hu x₀ x₀, hκ_norm.apply_diag, inv_one, sub_self]
    have hu_lt : ∀ z : ball (0 : ℂ) 1, ‖u z‖ < 1 := by
      intro z
      have hz : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
      have h1 := congr_arg Complex.re (hu z z)
      have huu : (⟪u z, u z⟫_ℂ).re = ‖u z‖ ^ 2 := by
        have h' : ⟪u z, u z⟫_ℂ = ((‖u z‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
        rw [h', Complex.ofReal_re]
      have hzz : z.1 * starRingEnd ℂ z.1 = ((‖z.1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hκzz : (κ z z)⁻¹ =
          (((1 - ‖z.1‖ ^ 2) / (1 - ‖c‖ ^ 2 * ‖z.1‖ ^ 2) : ℝ) : ℂ) := by
        dsimp only [κ]; rw [inv_div, mul_assoc ((‖c‖ : ℂ) ^ 2), hzz]; push_cast; rfl
      rw [huu, hκzz, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at h1
      have hden_pos : 0 < 1 - ‖c‖ ^ 2 * ‖z.1‖ ^ 2 := by
        have hprod : ‖c‖ ^ 2 * ‖z.1‖ ^ 2 < 1 * 1 :=
          mul_lt_mul'' (by nlinarith [norm_nonneg c]) (by nlinarith [norm_nonneg z.1])
            (sq_nonneg _) (sq_nonneg _)
        linarith
      have hquot_pos : 0 < (1 - ‖z.1‖ ^ 2) / (1 - ‖c‖ ^ 2 * ‖z.1‖ ^ 2) :=
        div_pos (by nlinarith [norm_nonneg z.1]) hden_pos
      nlinarith [norm_nonneg (u z)]
    rw [isNormalizedCompletePickKernel_iff]
    refine ⟨U, inferInstance, inferInstance, inferInstance, u, hu0, hu_lt, fun z w ↦ ?_⟩
    have hzw : 1 - ⟪u w, u z⟫_ℂ = (κ z w)⁻¹ := by rw [← hu z w]; ring
    rw [hzw, inv_inv]
  exact ⟨hfac, hℓ_inner, hℓ_psd, hℓ_nv, hℓ_norm, hκ_cp⟩

/-- Constant `3 × 3` operator `[[0, 0, c], [1, 0, 0], [0, c, 0]]` on `ℂ ⊕ (ℂ ⊕ ℂ)` realizing
`example32Symbol c z = c ^ 2 * z ^ 2`, sending `(x₁, (x₂, x₃)) ↦ (c * x₃, (x₁, c * x₂))`. -/
noncomputable def example32ConstOp (c : ℂ) :
    WithLp 2 (ℂ × WithLp 2 (ℂ × ℂ)) →L[ℂ] WithLp 2 (ℂ × WithLp 2 (ℂ × ℂ)) :=
  blockOp 0
    (ContinuousLinearMap.smulRight (WithLp.sndL 2 ℂ ℂ ℂ) c)
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (WithLp.toLp 2 (1, 0)))
    (blockOp 0 0 (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) 0)

/-- Unfolding identity for `example32ConstOp`. -/
lemma example32ConstOp_def (c : ℂ) :
    example32ConstOp c =
      blockOp 0
        (ContinuousLinearMap.smulRight (WithLp.sndL 2 ℂ ℂ ℂ) c)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (WithLp.toLp 2 (1, 0)))
        (blockOp 0 0 (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) 0) := by rfl

/-- Pointwise evaluation formula for `example32ConstOp`. -/
@[simp, grind =]
lemma example32ConstOp_apply (c x₁ x₂ x₃ : ℂ) :
    example32ConstOp c (WithLp.toLp 2 (x₁, WithLp.toLp 2 (x₂, x₃))) =
      WithLp.toLp 2 (c * x₃, WithLp.toLp 2 (x₁, c * x₂)) := by
  apply (WithLp.equiv 2 _).injective
  ext
  · simp [example32ConstOp, mul_comm]
  · apply (WithLp.equiv 2 _).injective
    ext <;> simp [example32ConstOp, mul_comm]

/-- Properties of the constant operator `example32ConstOp c` for `‖c‖ < 1`: it has operator norm
`1` (hence is a contraction), maps `(1, (z, c z²)) ↦ (c² z², (1, c z))` for all `z : ℂ`, has
non-vanishing resolvent state `(1, c z₁)` on `𝔻`, and induces the hybrid bidisk realization
`Φ(z₁, z₂) = c ^ 2 * z₁ ^ 2`. -/
theorem example32_constContraction {c : ℂ} (hc1 : ‖c‖ < 1) :
    let B_c : WithLp 2 (ℂ × ℂ) →L[ℂ] ℂ := block12 (example32ConstOp c)
    let C_c : WithLp 2 (ℂ × ℂ) := block21 (example32ConstOp c) 1
    let D_c : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := block22 (example32ConstOp c)
    ‖example32ConstOp c‖ = 1 ∧ ‖example32ConstOp c‖ ≤ 1 ∧
    (∀ z : ℂ, example32ConstOp c (WithLp.toLp 2 (1, WithLp.toLp 2 (z, c * z ^ 2))) =
      WithLp.toLp 2 (c ^ 2 * z ^ 2, WithLp.toLp 2 (1, c * z))) ∧
    (∀ z₁ ∈ Metric.ball (0 : ℂ) 1,
      Ring.inverse (1 - z₁ • D_c) C_c = WithLp.toLp 2 (1, c * z₁)) ∧
    IsNonvanishingVec (fun z : Metric.ball (0 : ℂ) 1 ↦ Ring.inverse (1 - z.1 • D_c) C_c) ∧
    ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ z₂ : ℂ,
      hybridBidiskRealization (fun _ ↦ block11 (example32ConstOp c) 1) (fun _ ↦ B_c)
        (fun _ ↦ C_c) (fun _ ↦ D_c) (z₁, z₂) = c ^ 2 * z₁ ^ 2 := by
  intro B_c C_c D_c
  have hle1 : ‖example32ConstOp c‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    have hp_eta : p = WithLp.toLp 2 (p.fst, WithLp.toLp 2 (p.snd.fst, p.snd.snd)) := rfl
    have hsq : ‖example32ConstOp c p‖ ^ 2 ≤ (1 * ‖p‖) ^ 2 := by
      conv_lhs => rw [hp_eta, example32ConstOp_apply]
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, one_mul,
        WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      change ‖c * p.snd.snd‖ ^ 2 + (‖p.fst‖ ^ 2 + ‖c * p.snd.fst‖ ^ 2) ≤
        ‖p.fst‖ ^ 2 + (‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2)
      rw [norm_mul, norm_mul, mul_pow, mul_pow]
      have hc2 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
      nlinarith [sq_nonneg ‖p.snd.fst‖, sq_nonneg ‖p.snd.snd‖]
    nlinarith [norm_nonneg (example32ConstOp c p), norm_nonneg p]
  have hge1 : 1 ≤ ‖example32ConstOp c‖ := by
    let e₀ : WithLp 2 (ℂ × WithLp 2 (ℂ × ℂ)) := WithLp.toLp 2 (1, WithLp.toLp 2 (0, 0))
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        dsimp [e₀]; rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; simp
      nlinarith [norm_nonneg e₀]
    have hΦe₀_norm : ‖example32ConstOp c e₀‖ = 1 := by
      have hsq : ‖example32ConstOp c e₀‖ ^ 2 = 1 := by
        dsimp [e₀]
        rw [example32ConstOp_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp
      nlinarith [norm_nonneg (example32ConstOp c e₀)]
    have h := ContinuousLinearMap.le_opNorm (example32ConstOp c) e₀
    rwa [hΦe₀_norm, he₀_norm, mul_one] at h
  have heq1 : ‖example32ConstOp c‖ = 1 := le_antisymm hle1 hge1
  have hact : ∀ z : ℂ,
      example32ConstOp c (WithLp.toLp 2 (1, WithLp.toLp 2 (z, c * z ^ 2))) =
        WithLp.toLp 2 (c ^ 2 * z ^ 2, WithLp.toLp 2 (1, c * z)) := by
    intro z; rw [example32ConstOp_apply]
    apply (WithLp.equiv 2 _).injective
    ext
    · change c * (c * z ^ 2) = c ^ 2 * z ^ 2; ring
    · rfl
  have hD_norm : ‖D_c‖ ≤ 1 := by
    have hblk := blockOp_scalarFirst_eq (example32ConstOp c)
    exact norm_block22_le_one (hblk.symm ▸ hle1)
  have hres : ∀ z₁ ∈ ball (0 : ℂ) 1,
      Ring.inverse (1 - z₁ • D_c) C_c = WithLp.toLp 2 (1, c * z₁) := by
    intro z₁ hz₁
    have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
    have hzD : ‖z₁ • D_c‖ < 1 := by
      calc ‖z₁ • D_c‖ = ‖z₁‖ * ‖D_c‖ := norm_smul z₁ D_c
        _ ≤ ‖z₁‖ * 1 := mul_le_mul_of_nonneg_left hD_norm (norm_nonneg z₁)
        _ < 1 := by linarith
    symm
    apply (eq_inverse_one_sub_iff hzD).mp
    have hC : C_c = WithLp.toLp 2 (1, 0) := by
      dsimp only [C_c]
      rw [block21_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        lpInlL_apply]
      change (example32ConstOp c (WithLp.toLp 2 (1, WithLp.toLp 2 (0, 0)))).snd = _
      rw [example32ConstOp_apply]; simp
    have hD_eval : D_c (WithLp.toLp 2 (1, c * z₁)) = WithLp.toLp 2 (0, c) := by
      dsimp only [D_c]
      rw [block22_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        lpInrL_apply]
      change (example32ConstOp c (WithLp.toLp 2 (0, WithLp.toLp 2 (1, c * z₁)))).snd = _
      rw [example32ConstOp_apply]; simp
    rw [hC, FunLike.coe_smul, Pi.smul_apply, hD_eval]
    apply (WithLp.equiv 2 _).injective
    ext <;> simp [mul_comm]
  have hnv : IsNonvanishingVec (fun z : ball (0 : ℂ) 1 ↦ Ring.inverse (1 - z.1 • D_c) C_c) := by
    obtain ⟨_, hℓ_inner, _, hℓ_nv, _, _⟩ := example32_factorization hc1
    refine isNonvanishingVec_iff.mpr fun z w ↦ ?_
    rw [hres w.1 w.2, hres z.1 z.2, ← hℓ_inner z w]
    exact hℓ_nv.apply z w
  refine ⟨heq1, hle1, hact, hres, hnv, fun z₁ hz₁ z₂ ↦ ?_⟩
  rw [hybridBidiskRealization_apply, hres z₁ hz₁]
  have hA : block11 (example32ConstOp c) 1 = 0 := by
    rw [block11_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lpInlL_apply]
    change (example32ConstOp c (WithLp.toLp 2 (1, WithLp.toLp 2 (0, 0)))).fst = 0
    rw [example32ConstOp_apply]; simp
  have hB : B_c (WithLp.toLp 2 (1, c * z₁)) = c * (c * z₁) := by
    dsimp only [B_c]
    rw [block12_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      lpInrL_apply]
    change (example32ConstOp c (WithLp.toLp 2 (0, WithLp.toLp 2 (1, c * z₁)))).fst = _
    rw [example32ConstOp_apply]; rfl
  rw [hA, hB, zero_add]; ring

end Papers.arxiv_2606_09680
