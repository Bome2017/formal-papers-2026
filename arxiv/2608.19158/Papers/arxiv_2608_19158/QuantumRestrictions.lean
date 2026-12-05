module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.BooleanPolyBounds
public import Papers.arxiv_2608_19158.QuantumQuery

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators

/-!
# Input Restrictions and Junta Mixtures of Parallel Quantum Query Algorithms

This module constructs two core transformations on `d`-round `t`-parallel quantum query algorithms
used in `get-rid-of-n.tex` and `regularity.tex` of `arXiv:2608.19158`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Input restriction** (`restrictAlg`, `regularity.tex`): fixing coordinates in
   `π : Fin N → Option Bool` replaces oracle queries to fixed coordinates by internal phase gates,
   yielding `acceptProb (restrictAlg A π) x = A.acceptProb (restrictInput π x)` and zeroing query
   weights on fixed coordinates.
2. **Junta mixture** (`juntaMixtureAlg`, `get-rid-of-n.tex:139-157`): averaging over uniform random
   assignments outside a subset `J ⊆ Fin N` produces a `d`-round `t`-parallel algorithm on
   `Fin J.card` whose acceptance probability is `juntaProj J A.acceptProb` and whose expected query
   weights equal those of `A` on `J`, preserving `η`-regularity.

## Main definitions

* `Papers.arxiv_2608_19158.Restriction`: partial assignment `Fin N → Option Bool`.
* `Papers.arxiv_2608_19158.restrictInput`: apply a restriction `π` to an input `x`.
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.restrictAlg`: restricted quantum algorithm `A|_π`.
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.juntaMixtureAlg`: `J`-junta mixture algorithm `ℬ`.

## Main results

* `Papers.arxiv_2608_19158.ParallelQuantumAlg.restrictAlg_acceptProb`,
  `restrictAlg_roundIndexWeight`, `restrictAlg_totalIndexWeight`
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.juntaMixtureAlg_acceptProb`,
  `juntaMixtureAlg_expect_totalIndexWeight`, `juntaMixtureAlg_isRegular`
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2608_19158

/-! ### Helper Linear Isometries on `EuclideanSpace ℂ` -/

private noncomputable def pushForwardVal {α β : Type*}
    (φ : α ↪ β) (ψ : EuclideanSpace ℂ α) (b : β) : ℂ :=
  @dite _ (∃ a : α, φ a = b) (Classical.propDecidable _) (fun h ↦ ψ.ofLp h.choose) (fun _ ↦ 0)

private lemma pushForwardVal_map {α β : Type*}
    (φ : α ↪ β) (ψ : EuclideanSpace ℂ α) (a : α) :
    pushForwardVal φ ψ (φ a) = ψ.ofLp a := by
  have hex : ∃ a' : α, φ a' = φ a := ⟨a, rfl⟩
  have hch : hex.choose = a := φ.injective hex.choose_spec
  unfold pushForwardVal
  rw [dite_eq_left hex, hch]

private lemma pushForwardVal_not_mem {α β : Type*}
    (φ : α ↪ β) (ψ : EuclideanSpace ℂ α) {b : β} (hb : ¬ ∃ a : α, φ a = b) :
    pushForwardVal φ ψ b = 0 := by
  unfold pushForwardVal
  rw [dite_eq_right hb]

private noncomputable def pushForward {α β : Type*} [Fintype α] [Fintype β]
    (φ : α ↪ β) : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (pushForwardVal φ ψ)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext b
        by_cases hb : ∃ a : α, φ a = b
        · obtain ⟨a, rfl⟩ := hb
          change pushForwardVal φ (ψ₁ + ψ₂) (φ a) =
            pushForwardVal φ ψ₁ (φ a) + pushForwardVal φ ψ₂ (φ a)
          rw [pushForwardVal_map, pushForwardVal_map, pushForwardVal_map]; rfl
        · change pushForwardVal φ (ψ₁ + ψ₂) b = pushForwardVal φ ψ₁ b + pushForwardVal φ ψ₂ b
          rw [pushForwardVal_not_mem _ _ hb, pushForwardVal_not_mem _ _ hb,
            pushForwardVal_not_mem _ _ hb, add_zero]
      map_smul' := fun c ψ ↦ by
        ext b
        by_cases hb : ∃ a : α, φ a = b
        · obtain ⟨a, rfl⟩ := hb
          change pushForwardVal φ (c • ψ) (φ a) = c * pushForwardVal φ ψ (φ a)
          rw [pushForwardVal_map, pushForwardVal_map]; rfl
        · change pushForwardVal φ (c • ψ) b = c * pushForwardVal φ ψ b
          rw [pushForwardVal_not_mem _ _ hb, pushForwardVal_not_mem _ _ hb, mul_zero] }
  norm_map' := fun ψ ↦ by
    classical
    have hsq : ‖WithLp.toLp 2 (pushForwardVal φ ψ)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : β ↦ ∃ a : α, φ a = b)]
      have hzero : ∑ b ∈ Finset.univ.filter (fun b : β ↦ ¬ ∃ a : α, φ a = b),
          ‖pushForwardVal φ ψ b‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        rw [pushForwardVal_not_mem _ _ (Finset.mem_filter.mp hb).2]
        simp
      rw [hzero, add_zero]
      symm
      refine Finset.sum_nbij (fun a : α ↦ φ a) ?_ ?_ ?_ ?_
      · intro a _; simp
      · intro a₁ _ a₂ _ h; exact φ.injective h
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        obtain ⟨a, rfl⟩ := hb
        exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
      · intro a _
        change ‖ψ.ofLp a‖ ^ 2 = ‖pushForwardVal φ ψ (φ a)‖ ^ 2
        rw [pushForwardVal_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma pushForward_apply_map {α β : Type*} [Fintype α] [Fintype β]
    (φ : α ↪ β) (ψ : EuclideanSpace ℂ α) (a : α) :
    (pushForward φ ψ).ofLp (φ a) = ψ.ofLp a :=
  pushForwardVal_map φ ψ a

private lemma pushForward_apply_not_mem {α β : Type*} [Fintype α] [Fintype β]
    (φ : α ↪ β) (ψ : EuclideanSpace ℂ α) {b : β} (hb : ¬ ∃ a : α, φ a = b) :
    (pushForward φ ψ).ofLp b = 0 :=
  pushForwardVal_not_mem φ ψ hb

private noncomputable def pullBack {α β : Type*}
    (φ : α ↪ β) : EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ α where
  toFun := fun ψ ↦ WithLp.toLp 2 fun a ↦ ψ.ofLp (φ a)
  map_add' := fun _ _ ↦ by ext a; simp
  map_smul' := fun _ _ ↦ by ext a; simp

private lemma pullBack_apply {α β : Type*}
    (φ : α ↪ β) (ψ : EuclideanSpace ℂ β) (a : α) :
    (pullBack φ ψ).ofLp a = ψ.ofLp (φ a) := by rfl

private lemma pullBack_pushForward {α β : Type*} [Fintype α] [Fintype β]
    (φ : α ↪ β) (ψ : EuclideanSpace ℂ α) :
    pullBack φ (pushForward φ ψ) = ψ := by
  ext a
  rw [pullBack_apply, pushForward_apply_map]

private lemma norm_pullBack_le {α β : Type*} [Fintype α] [Fintype β]
    (φ : α ↪ β) (ψ : EuclideanSpace ℂ β) :
    ‖pullBack φ ψ‖ ≤ ‖ψ‖ := by
  classical
  have hsq : ‖pullBack φ ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : ∑ a : α, ‖(pullBack φ ψ).ofLp a‖ ^ 2 =
        ∑ b ∈ Finset.univ.image φ, ‖ψ.ofLp b‖ ^ 2 := by
      symm
      refine Finset.sum_image fun a₁ _ a₂ _ h ↦ φ.injective h
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (pullBack φ ψ), norm_nonneg ψ]

private noncomputable def extendVal {α β : Type*} [Fintype α]
    (φ : α ↪ β) (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ β) (b : β) : ℂ :=
  @dite _ (∃ a : α, φ a = b) (Classical.propDecidable _)
    (fun h ↦ (U (pullBack φ ψ)).ofLp h.choose) (fun _ ↦ ψ.ofLp b)

private lemma extendVal_map {α β : Type*} [Fintype α]
    (φ : α ↪ β) (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ β) (a : α) :
    extendVal φ U ψ (φ a) = (U (pullBack φ ψ)).ofLp a := by
  have hex : ∃ a' : α, φ a' = φ a := ⟨a, rfl⟩
  have hch : hex.choose = a := φ.injective hex.choose_spec
  unfold extendVal
  rw [dite_eq_left hex, hch]

private lemma extendVal_not_mem {α β : Type*} [Fintype α]
    (φ : α ↪ β) (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ β) {b : β} (hb : ¬ ∃ a : α, φ a = b) :
    extendVal φ U ψ b = ψ.ofLp b := by
  unfold extendVal
  rw [dite_eq_right hb]

private noncomputable def extendIsometry {α β : Type*} [Fintype α] [Fintype β]
    (φ : α ↪ β) (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β →ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (extendVal φ U ψ)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext b
        by_cases hb : ∃ a : α, φ a = b
        · obtain ⟨a, rfl⟩ := hb
          change extendVal φ U (ψ₁ + ψ₂) (φ a) =
            extendVal φ U ψ₁ (φ a) + extendVal φ U ψ₂ (φ a)
          rw [extendVal_map, extendVal_map, extendVal_map, map_add, map_add]; rfl
        · change extendVal φ U (ψ₁ + ψ₂) b = extendVal φ U ψ₁ b + extendVal φ U ψ₂ b
          rw [extendVal_not_mem _ _ _ hb, extendVal_not_mem _ _ _ hb,
            extendVal_not_mem _ _ _ hb]; rfl
      map_smul' := fun c ψ ↦ by
        ext b
        by_cases hb : ∃ a : α, φ a = b
        · obtain ⟨a, rfl⟩ := hb
          change extendVal φ U (c • ψ) (φ a) = c * extendVal φ U ψ (φ a)
          rw [extendVal_map, extendVal_map, map_smul, map_smul]; rfl
        · change extendVal φ U (c • ψ) b = c * extendVal φ U ψ b
          rw [extendVal_not_mem _ _ _ hb, extendVal_not_mem _ _ _ hb]; rfl }
  norm_map' := fun ψ ↦ by
    classical
    have hsq : ‖WithLp.toLp 2 (extendVal φ U ψ)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : β ↦ ∃ a : α, φ a = b)]
      conv_rhs =>
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : β ↦ ∃ a : α, φ a = b)]
      congr 1
      · have hL : ∑ b ∈ Finset.univ.filter (fun b : β ↦ ∃ a : α, φ a = b),
            ‖extendVal φ U ψ b‖ ^ 2 = ‖U (pullBack φ ψ)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          symm
          refine Finset.sum_nbij (fun a : α ↦ φ a) ?_ ?_ ?_ ?_
          · intro a _; simp
          · intro a₁ _ a₂ _ h; exact φ.injective h
          · intro b hb
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            obtain ⟨a, rfl⟩ := hb
            exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
          · intro a _; rw [extendVal_map]
        have hR : ∑ b ∈ Finset.univ.filter (fun b : β ↦ ∃ a : α, φ a = b),
            ‖ψ.ofLp b‖ ^ 2 = ‖pullBack φ ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          symm
          refine Finset.sum_nbij (fun a : α ↦ φ a) ?_ ?_ ?_ ?_
          · intro a _; simp
          · intro a₁ _ a₂ _ h; exact φ.injective h
          · intro b hb
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            obtain ⟨a, rfl⟩ := hb
            exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
          · intro a _; rfl
        rw [hL, hR, U.norm_map]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        change ‖extendVal φ U ψ b‖ ^ 2 = ‖ψ.ofLp b‖ ^ 2
        rw [extendVal_not_mem _ _ _ (Finset.mem_filter.mp hb).2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma extendIsometry_pushForward {α β : Type*} [Fintype α] [Fintype β]
    (φ : α ↪ β) (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ α) :
    extendIsometry φ U (pushForward φ ψ) = pushForward φ (U ψ) := by
  ext b
  by_cases hb : ∃ a : α, φ a = b
  · obtain ⟨a, rfl⟩ := hb
    change extendVal φ U (pushForward φ ψ) (φ a) = (pushForward φ (U ψ)).ofLp (φ a)
    rw [extendVal_map, pullBack_pushForward, pushForward_apply_map]
  · change extendVal φ U (pushForward φ ψ) b = (pushForward φ (U ψ)).ofLp b
    rw [extendVal_not_mem _ _ _ hb, pushForward_apply_not_mem _ _ hb,
      pushForward_apply_not_mem _ _ hb]

private noncomputable def diagPhaseIsometry {β : Type*} [Fintype β]
    (θ : β → ℂ) (hθ : ∀ b, ‖θ b‖ = 1) :
    EuclideanSpace ℂ β →ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun b ↦ θ b * ψ.ofLp b
      map_add' := fun _ _ ↦ by ext b; simp [mul_add]
      map_smul' := fun _ _ ↦ by
        ext b; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  norm_map' := fun ψ ↦ by
    have hsq : ‖WithLp.toLp 2 (fun b : β ↦ θ b * ψ.ofLp b)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun b _ ↦ by simp [hθ b]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma diagPhaseIsometry_apply {β : Type*} [Fintype β]
    (θ : β → ℂ) (hθ : ∀ b, ‖θ b‖ = 1) (ψ : EuclideanSpace ℂ β) (b : β) :
    (diagPhaseIsometry θ hθ ψ).ofLp b = θ b * ψ.ofLp b := by rfl

/-- Block-diagonal extension of an isometry `U` on `α` to `ι × α`, applying `U` to each
`ι`-slice. -/
noncomputable def blockDiagIsometry {ι α : Type*} [Fintype ι] [Fintype α]
    (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (ι × α) →ₗᵢ[ℂ] EuclideanSpace ℂ (ι × α) where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun p ↦
        (U (WithLp.toLp 2 fun a ↦ ψ.ofLp (p.1, a))).ofLp p.2
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext p
        change (U (WithLp.toLp 2 fun a ↦ (ψ₁ + ψ₂).ofLp (p.1, a))).ofLp p.2 = _
        rw [show (WithLp.toLp 2 fun a ↦ (ψ₁ + ψ₂).ofLp (p.1, a)) =
          (WithLp.toLp 2 fun a ↦ ψ₁.ofLp (p.1, a)) +
            (WithLp.toLp 2 fun a ↦ ψ₂.ofLp (p.1, a)) from by ext a; rfl, map_add]
        rfl
      map_smul' := fun c ψ ↦ by
        ext p
        change (U (WithLp.toLp 2 fun a ↦ (c • ψ).ofLp (p.1, a))).ofLp p.2 = _
        rw [show (WithLp.toLp 2 fun a ↦ (c • ψ).ofLp (p.1, a)) =
          c • (WithLp.toLp 2 fun a ↦ ψ.ofLp (p.1, a)) from by ext a; rfl, map_smul]
        rfl }
  norm_map' := fun ψ ↦ by
    have hsq : ‖WithLp.toLp 2 (fun p : ι × α ↦
        (U (WithLp.toLp 2 fun a ↦ ψ.ofLp (p.1, a))).ofLp p.2)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hL : ∑ a : α, ‖(U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (i, a'))).ofLp a‖ ^ 2 =
          ‖U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (i, a'))‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq (U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (i, a')))).symm
      have hR : ∑ a : α, ‖ψ.ofLp (i, a)‖ ^ 2 = ‖WithLp.toLp 2 fun a' ↦ ψ.ofLp (i, a')‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fun a' ↦ ψ.ofLp (i, a'))).symm
      rw [hL, hR, U.norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma blockDiagIsometry_apply {ι α : Type*} [Fintype ι] [Fintype α]
    (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ (ι × α))
    (p : ι × α) :
    (blockDiagIsometry U ψ).ofLp p = (U (WithLp.toLp 2 fun a ↦ ψ.ofLp (p.1, a))).ofLp p.2 := by
  rfl

/-! ### 1. Input Restrictions and `restrictAlg` (`regularity.tex`) -/

/-- A partial restriction `π : Fin N → Option Bool` fixing coordinates with `(π i).isSome` to
their assigned Boolean values and leaving `none` coordinates free. -/
abbrev Restriction (N : ℕ) := Fin N → Option Bool

/-- Apply a restriction `π` to an input `x : Fin N → Bool`. -/
def restrictInput {N : ℕ} (π : Restriction N) (x : Fin N → Bool) : Fin N → Bool :=
  fun i ↦ (π i).getD (x i)

/-- The set of coordinates fixed by a restriction `π`. -/
def Restriction.dom {N : ℕ} (π : Restriction N) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ (π i).isSome

lemma mem_restriction_dom {N : ℕ} {π : Restriction N} {i : Fin N} :
    i ∈ π.dom ↔ (π i).isSome := by
  simp [Restriction.dom]

lemma restrictInput_eq_of_some {N : ℕ} {π : Restriction N} {x : Fin N → Bool}
    {i : Fin N} {b : Bool} (h : π i = some b) :
    restrictInput π x i = b := by
  simp [restrictInput, h]

lemma restrictInput_eq_of_none {N : ℕ} {π : Restriction N} {x : Fin N → Bool}
    {i : Fin N} (h : π i = none) :
    restrictInput π x i = x i := by
  simp [restrictInput, h]

private def embedRestrictFun {N t : ℕ} {W : Type*} (π : Restriction N)
    (p : QueryTuple N t × W) : QueryTuple N t × (W × (Fin t → Option (Fin N))) :=
  (fun j ↦ match (p.1 j).1 with
      | none => (none, (p.1 j).2)
      | some i => if (π i).isSome then (none, (p.1 j).2) else (some i, (p.1 j).2),
    (p.2, fun j ↦ match (p.1 j).1 with
      | none => none
      | some i => if (π i).isSome then some i else none))

private def embedRestrict {N t : ℕ} {W : Type*} (π : Restriction N) :
    QueryTuple N t × W ↪ QueryTuple N t × (W × (Fin t → Option (Fin N))) :=
  ⟨embedRestrictFun π, by
    rintro ⟨q₁, w₁⟩ ⟨q₂, w₂⟩ h
    simp only [embedRestrictFun, Prod.mk.injEq] at h
    obtain ⟨hq, hw, hm⟩ := h
    subst hw
    congr 1
    funext j
    have hqj := congrFun hq j
    have hmj := congrFun hm j
    cases h1 : (q₁ j).1 with
    | none =>
      cases h2 : (q₂ j).1 with
      | none =>
        simp only [h1, h2, Prod.mk.injEq, true_and] at hqj
        exact Prod.ext (h1.trans h2.symm) hqj
      | some i₂ =>
        simp only [h1, h2] at hqj hmj
        split_ifs at hqj hmj; simp at hqj hmj
    | some i₁ =>
      cases h2 : (q₂ j).1 with
      | none =>
        simp only [h1, h2] at hqj hmj
        split_ifs at hqj hmj; simp at hqj hmj
      | some i₂ =>
        simp only [h1, h2] at hqj hmj
        by_cases hp1 : (π i₁).isSome <;> by_cases hp2 : (π i₂).isSome
        · simp only [hp1, hp2, ↓reduceIte, Prod.mk.injEq, Option.some.injEq, true_and] at hqj hmj
          exact Prod.ext (by rw [h1, h2, hmj]) hqj
        · simp [hp1, hp2] at hmj
        · simp [hp1, hp2] at hmj
        · simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
            Option.some.injEq] at hqj
          exact Prod.ext (by rw [h1, h2, hqj.1]) hqj.2⟩

private lemma embedRestrict_apply {N t : ℕ} {W : Type*} (π : Restriction N)
    (p : QueryTuple N t × W) :
    embedRestrict π p = embedRestrictFun π p := rfl

private def fixedPhase {N t : ℕ} (π : Restriction N)
    (q' : QueryTuple N t) (m : Fin t → Option (Fin N)) : ℂ :=
  ∏ j : Fin t, match m j with
    | none => (1 : ℂ)
    | some i => if (q' j).2 && (π i).getD false then (-1 : ℂ) else (1 : ℂ)

private lemma norm_fixedPhase {N t : ℕ} (π : Restriction N)
    (q' : QueryTuple N t) (m : Fin t → Option (Fin N)) :
    ‖fixedPhase π q' m‖ = 1 := by
  unfold fixedPhase
  rw [norm_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  cases m j with
  | none => simp
  | some i => dsimp only; split_ifs <;> simp

private lemma parallelPhase_mul_fixedPhase_embedRestrict {N t : ℕ} {W : Type*}
    (π : Restriction N) (x : Fin N → Bool) (q : QueryTuple N t) (w : W) :
    parallelPhase x (embedRestrict π (q, w)).1 *
      fixedPhase π (embedRestrict π (q, w)).1 (embedRestrict π (q, w)).2.2 =
      parallelPhase (restrictInput π x) q := by
  rw [embedRestrict_apply, parallelPhase_eq_prod, parallelPhase_eq_prod]
  unfold fixedPhase embedRestrictFun
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases hq : (q j).1 with
  | none => simp [hq]
  | some i =>
    cases hπ : π i with
    | none => simp [hq, restrictInput, hπ]
    | some b => simp [hq, restrictInput, hπ]

private lemma mem_queriedSet_embedRestrict {N t : ℕ} {W : Type*}
    (π : Restriction N) (q : QueryTuple N t) (w : W) (i : Fin N) :
    i ∈ queriedSet (embedRestrict π (q, w)).1 ↔ ¬ (π i).isSome ∧ i ∈ queriedSet q := by
  rw [embedRestrict_apply, mem_queriedSet, mem_queriedSet]
  constructor
  · rintro ⟨j, hj⟩
    dsimp only [embedRestrictFun] at hj
    cases hq : (q j).1 with
    | none => simp [hq] at hj
    | some k =>
      rw [hq] at hj
      by_cases hk : (π k).isSome
      · simp [hk] at hj
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hj
        subst hj
        exact ⟨hk, j, hq⟩
  · rintro ⟨hni, j, hj⟩
    refine ⟨j, ?_⟩
    dsimp only [embedRestrictFun]
    rw [hj]
    simp [hni]

namespace ParallelQuantumAlg

/-- Restricted `d`-round `t`-parallel quantum query algorithm `A|_π` that answers queries to
coordinates fixed by `π` internally without querying the oracle. -/
noncomputable def restrictAlg {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) :
    ParallelQuantumAlg N t d (W × (Fin t → Option (Fin N))) where
  unitary := fun r ↦
    (diagPhaseIsometry (fun p ↦ fixedPhase π p.1 p.2.2) (fun p ↦ norm_fixedPhase π p.1 p.2.2)).comp
      (extendIsometry (embedRestrict π) (A.unitary r))
  initState := pushForward (embedRestrict π) A.initState
  norm_initState := by simp [A.norm_initState]
  measOp :=
    (pushForward (embedRestrict π)).toLinearMap.comp (A.measOp.comp (pullBack (embedRestrict π)))
  measOp_contractive := fun ψ ↦ by
    simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map]
    exact (A.measOp_contractive _).trans (norm_pullBack_le (embedRestrict π) ψ)

private lemma restrictAlg_stateAfterRounds {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) (x : Fin N → Bool)
    (k : ℕ) (hk : k ≤ d) :
    (A.restrictAlg π).stateAfterRounds x k hk =
      pushForward (embedRestrict π) (A.stateAfterRounds (restrictInput π x) k hk) := by
  induction k with
  | zero =>
    rw [stateAfterRounds_zero, stateAfterRounds_zero]
    rfl
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    rw [stateAfterRounds_succ, stateAfterRounds_succ, hprev]
    have hunit : (A.restrictAlg π).unitary ⟨k, hk⟩
        (pushForward (embedRestrict π) (A.stateAfterRounds (restrictInput π x) k
          (Nat.le_of_succ_le hk))) =
        diagPhaseIsometry (fun p ↦ fixedPhase π p.1 p.2.2) (fun p ↦ norm_fixedPhase π p.1 p.2.2)
          (pushForward (embedRestrict π)
            (A.unitary ⟨k, hk⟩ (A.stateAfterRounds (restrictInput π x) k
              (Nat.le_of_succ_le hk)))) := by
      change diagPhaseIsometry (fun p ↦ fixedPhase π p.1 p.2.2)
        (fun p ↦ norm_fixedPhase π p.1 p.2.2)
        (extendIsometry (embedRestrict π) (A.unitary ⟨k, hk⟩)
          (pushForward (embedRestrict π) _)) = _
      rw [extendIsometry_pushForward]
    rw [hunit]
    ext p
    rw [parallelPhaseOracle_apply, diagPhaseIsometry_apply]
    by_cases hp : ∃ a : QueryTuple N t × W, embedRestrict π a = p
    · obtain ⟨⟨q, w⟩, rfl⟩ := hp
      rw [pushForward_apply_map, pushForward_apply_map, parallelPhaseOracle_apply]
      rw [← mul_assoc, parallelPhase_mul_fixedPhase_embedRestrict]
    · rw [pushForward_apply_not_mem _ _ hp, pushForward_apply_not_mem _ _ hp]
      ring

private lemma restrictAlg_preQueryState {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) (x : Fin N → Bool) (r : Fin d) :
    (A.restrictAlg π).preQueryState x r =
      diagPhaseIsometry (fun p ↦ fixedPhase π p.1 p.2.2) (fun p ↦ norm_fixedPhase π p.1 p.2.2)
        (pushForward (embedRestrict π) (A.preQueryState (restrictInput π x) r)) := by
  rw [preQueryState_eq, preQueryState_eq, restrictAlg_stateAfterRounds]
  change diagPhaseIsometry (fun p ↦ fixedPhase π p.1 p.2.2)
    (fun p ↦ norm_fixedPhase π p.1 p.2.2)
    (extendIsometry (embedRestrict π) (A.unitary r)
      (pushForward (embedRestrict π) _)) = _
  rw [extendIsometry_pushForward]

/-- Exact acceptance probability of the restricted algorithm `A|_π`. -/
theorem restrictAlg_acceptProb {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) (x : Fin N → Bool) :
    (A.restrictAlg π).acceptProb x = A.acceptProb (restrictInput π x) := by
  rw [acceptProb_eq, acceptProb_eq, finalState_eq, finalState_eq, restrictAlg_stateAfterRounds]
  simp only [restrictAlg, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    LinearIsometry.norm_map, pullBack_pushForward]

/-- Exact round index query weight of the restricted algorithm `A|_π`. -/
theorem restrictAlg_roundIndexWeight {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) (x : Fin N → Bool)
    (r : Fin d) (i : Fin N) :
    (A.restrictAlg π).roundIndexWeight x r i =
      if (π i).isSome then 0 else A.roundIndexWeight (restrictInput π x) r i := by
  classical
  rw [roundIndexWeight_eq_sum, restrictAlg_preQueryState]
  have hnorm : ∀ p : QueryTuple N t × (W × (Fin t → Option (Fin N))),
      ‖(diagPhaseIsometry (fun p ↦ fixedPhase π p.1 p.2.2) (fun p ↦ norm_fixedPhase π p.1 p.2.2)
        (pushForward (embedRestrict π) (A.preQueryState (restrictInput π x) r))).ofLp p‖ ^ 2 =
      ‖(pushForward (embedRestrict π) (A.preQueryState (restrictInput π x) r)).ofLp p‖ ^ 2 := by
    intro p
    rw [diagPhaseIsometry_apply, norm_mul, norm_fixedPhase, one_mul]
  simp_rw [hnorm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p ↦ ∃ a : QueryTuple N t × W, embedRestrict π a = p)]
  have hzero : ∑ p ∈ Finset.univ.filter
      (fun p ↦ ¬ ∃ a : QueryTuple N t × W, embedRestrict π a = p),
      (if i ∈ queriedSet p.1 then
        ‖(pushForward (embedRestrict π) (A.preQueryState (restrictInput π x) r)).ofLp p‖ ^ 2
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hnp : ¬ ∃ a : QueryTuple N t × W, embedRestrict π a = p := (Finset.mem_filter.mp hp).2
    rw [pushForward_apply_not_mem _ _ hnp]
    simp
  rw [hzero, add_zero]
  have hsum_img : ∑ p ∈ Finset.univ.filter
      (fun p ↦ ∃ a : QueryTuple N t × W, embedRestrict π a = p),
      (if i ∈ queriedSet p.1 then
        ‖(pushForward (embedRestrict π) (A.preQueryState (restrictInput π x) r)).ofLp p‖ ^ 2
      else 0) =
      ∑ a : QueryTuple N t × W,
        if i ∈ queriedSet (embedRestrict π a).1 then
          ‖(A.preQueryState (restrictInput π x) r).ofLp a‖ ^ 2
        else 0 := by
    symm
    refine Finset.sum_nbij (fun a ↦ embedRestrict π a) ?_ ?_ ?_ ?_
    · intro a _; simp
    · intro a₁ _ a₂ _ h; exact (embedRestrict π).injective h
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨a, rfl⟩ := hp
      exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
    · intro a _; rw [pushForward_apply_map]
  rw [hsum_img]
  by_cases hπ : (π i).isSome
  · simp only [hπ, ↓reduceIte]
    refine Finset.sum_eq_zero fun ⟨q, w⟩ _ ↦ ?_
    have hni : i ∉ queriedSet (embedRestrict π (q, w)).1 := by
      rw [mem_queriedSet_embedRestrict]; simp [hπ]
    simp [hni]
  · simp only [hπ, Bool.false_eq_true, ↓reduceIte]
    rw [roundIndexWeight_eq_sum]
    refine Finset.sum_congr rfl fun ⟨q, w⟩ _ ↦ ?_
    simp [mem_queriedSet_embedRestrict, hπ]

/-- Exact total index query weight of the restricted algorithm `A|_π`. -/
theorem restrictAlg_totalIndexWeight {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) (x : Fin N → Bool) (i : Fin N) :
    (A.restrictAlg π).totalIndexWeight x i =
      if (π i).isSome then 0 else A.totalIndexWeight (restrictInput π x) i := by
  rw [totalIndexWeight_eq_sum, totalIndexWeight_eq_sum]
  simp_rw [restrictAlg_roundIndexWeight]
  split_ifs <;> simp

end ParallelQuantumAlg

/-! ### 2. Junta Mixture Algorithm `ℬ` (`get-rid-of-n.tex:139-157`) -/

/-- Combine an input `y : Fin J.card → Bool` (indexed via `e : Fin J.card ≃ {i : Fin N // i ∈ J}`)
with a background assignment `r : Fin N → Bool` outside `J`. -/
def mixJuntaInput {N : ℕ} (J : Finset (Fin N)) (e : Fin J.card ≃ {i : Fin N // i ∈ J})
    (y : Fin J.card → Bool) (r : Fin N → Bool) : Fin N → Bool :=
  fun i ↦ if h : i ∈ J then y (e.symm ⟨i, h⟩) else r i

private def embedJuntaFun {N t : ℕ} {W : Type*}
    (J : Finset (Fin N)) (e : Fin J.card ≃ {i : Fin N // i ∈ J})
    (p : (Fin N → Bool) × (QueryTuple N t × W)) :
    QueryTuple J.card t × ((Fin N → Bool) × W × (Fin t → Option (Fin N))) :=
  (fun j ↦ match (p.2.1 j).1 with
      | none => (none, (p.2.1 j).2)
      | some i => if h : i ∈ J then (some (e.symm ⟨i, h⟩), (p.2.1 j).2) else (none, (p.2.1 j).2),
    (p.1, p.2.2, fun j ↦ match (p.2.1 j).1 with
      | none => none
      | some i => if i ∈ J then none else some i))

private def embedJunta {N t : ℕ} {W : Type*}
    (J : Finset (Fin N)) (e : Fin J.card ≃ {i : Fin N // i ∈ J}) :
    (Fin N → Bool) × (QueryTuple N t × W) ↪
      QueryTuple J.card t × ((Fin N → Bool) × W × (Fin t → Option (Fin N))) :=
  ⟨embedJuntaFun J e, by
    rintro ⟨r₁, q₁, w₁⟩ ⟨r₂, q₂, w₂⟩ h
    simp only [embedJuntaFun, Prod.mk.injEq] at h
    obtain ⟨hq, hr, hw, hm⟩ := h
    subst hr; subst hw
    congr 1; congr 1
    funext j
    have hqj := congrFun hq j
    have hmj := congrFun hm j
    cases h1 : (q₁ j).1 with
    | none =>
      cases h2 : (q₂ j).1 with
      | none =>
        simp only [h1, h2, Prod.mk.injEq, true_and] at hqj
        exact Prod.ext (h1.trans h2.symm) hqj
      | some i₂ =>
        simp only [h1, h2] at hqj hmj
        split_ifs at hqj hmj; simp at hqj hmj
    | some i₁ =>
      cases h2 : (q₂ j).1 with
      | none =>
        simp only [h1, h2] at hqj hmj
        split_ifs at hqj hmj; simp at hqj hmj
      | some i₂ =>
        simp only [h1, h2] at hqj hmj
        by_cases hJ1 : i₁ ∈ J <;> by_cases hJ2 : i₂ ∈ J
        · simp only [hJ1, hJ2, ↓reduceDIte, Prod.mk.injEq, Option.some.injEq] at hqj
          have heq : i₁ = i₂ := congrArg Subtype.val (e.symm.injective hqj.1)
          exact Prod.ext (by rw [h1, h2, heq]) hqj.2
        · simp [hJ1, hJ2] at hmj
        · simp [hJ1, hJ2] at hmj
        · simp only [hJ1, hJ2, ↓reduceDIte, ↓reduceIte, Prod.mk.injEq, Option.some.injEq,
            true_and] at hqj hmj
          exact Prod.ext (by rw [h1, h2, hmj]) hqj⟩

private lemma embedJunta_apply {N t : ℕ} {W : Type*}
    (J : Finset (Fin N)) (e : Fin J.card ≃ {i : Fin N // i ∈ J})
    (p : (Fin N → Bool) × (QueryTuple N t × W)) :
    embedJunta J e p = embedJuntaFun J e p := rfl

private def juntaFixedPhase {N t : ℕ} (J : Finset (Fin N))
    (q' : QueryTuple J.card t) (r : Fin N → Bool) (m : Fin t → Option (Fin N)) : ℂ :=
  ∏ j : Fin t, match m j with
    | none => (1 : ℂ)
    | some i => if (q' j).2 && r i then (-1 : ℂ) else (1 : ℂ)

private lemma norm_juntaFixedPhase {N t : ℕ} (J : Finset (Fin N))
    (q' : QueryTuple J.card t) (r : Fin N → Bool) (m : Fin t → Option (Fin N)) :
    ‖juntaFixedPhase J q' r m‖ = 1 := by
  unfold juntaFixedPhase
  rw [norm_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  cases m j with
  | none => simp
  | some i => dsimp only; split_ifs <;> simp

private lemma parallelPhase_mul_juntaFixedPhase_embedJunta {N t : ℕ} {W : Type*}
    (J : Finset (Fin N)) (e : Fin J.card ≃ {i : Fin N // i ∈ J})
    (y : Fin J.card → Bool) (r : Fin N → Bool) (q : QueryTuple N t) (w : W) :
    parallelPhase y (embedJunta J e (r, q, w)).1 *
      juntaFixedPhase J (embedJunta J e (r, q, w)).1 r (embedJunta J e (r, q, w)).2.2.2 =
      parallelPhase (mixJuntaInput J e y r) q := by
  rw [embedJunta_apply, parallelPhase_eq_prod, parallelPhase_eq_prod]
  unfold juntaFixedPhase embedJuntaFun
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases hq : (q j).1 with
  | none => simp [hq]
  | some i =>
    by_cases hi : i ∈ J <;> simp [hq, mixJuntaInput, hi]

private lemma mem_queriedSet_embedJunta {N t : ℕ} {W : Type*}
    (J : Finset (Fin N)) (e : Fin J.card ≃ {i : Fin N // i ∈ J})
    (r : Fin N → Bool) (q : QueryTuple N t) (w : W) (k : Fin J.card) :
    k ∈ queriedSet (embedJunta J e (r, q, w)).1 ↔ (e k).1 ∈ queriedSet q := by
  rw [embedJunta_apply, mem_queriedSet, mem_queriedSet]
  constructor
  · rintro ⟨j, hj⟩
    dsimp only [embedJuntaFun] at hj
    cases hq : (q j).1 with
    | none => simp [hq] at hj
    | some i =>
      rw [hq] at hj
      by_cases hi : i ∈ J
      · simp only [hi, ↓reduceDIte, Option.some.injEq] at hj
        have hik : i = (e k).1 := by
          have := congrArg (fun a ↦ (e a).1) hj
          simpa using this
        exact ⟨j, by rw [hq, hik]⟩
      · simp [hi] at hj
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    dsimp only [embedJuntaFun]
    rw [hj]
    simp [(e k).2]

private lemma card_bool_fun_pos (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩)

private noncomputable def juntaNormConst (N : ℕ) : ℂ :=
  Complex.ofReal (Real.sqrt (Fintype.card (Fin N → Bool) : ℝ))⁻¹

private lemma norm_sq_juntaNormConst (N : ℕ) :
    ‖juntaNormConst N‖ ^ 2 = (Fintype.card (Fin N → Bool) : ℝ)⁻¹ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Bool) : ℝ) := card_bool_fun_pos (Fin N)
  rw [show ‖juntaNormConst N‖ = (Real.sqrt (Fintype.card (Fin N → Bool) : ℝ))⁻¹ by
    simp only [juntaNormConst, Complex.norm_real]
    exact Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rw [inv_pow, Real.sq_sqrt hcard_pos.le]

namespace ParallelQuantumAlg

/-- The `J`-junta mixture quantum query algorithm `ℬ` on `Fin J.card` variables
(`get-rid-of-n.tex:139-157`), preparing a uniform superposition over assignments outside `J`. -/
noncomputable def juntaMixtureAlg {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (J : Finset (Fin N))
    (e : Fin J.card ≃ {i : Fin N // i ∈ J}) :
    ParallelQuantumAlg J.card t d ((Fin N → Bool) × W × (Fin t → Option (Fin N))) where
  unitary := fun s ↦
    (diagPhaseIsometry (fun p ↦ juntaFixedPhase J p.1 p.2.1 p.2.2.2)
      (fun p ↦ norm_juntaFixedPhase J p.1 p.2.1 p.2.2.2)).comp
      (extendIsometry (embedJunta J e) (blockDiagIsometry (A.unitary s)))
  initState :=
    pushForward (embedJunta J e) (WithLp.toLp 2 fun p ↦ juntaNormConst N * A.initState.ofLp p.2)
  norm_initState := by
    simp only [LinearIsometry.norm_map]
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Bool) : ℝ) := card_bool_fun_pos (Fin N)
    have hsq : ‖WithLp.toLp 2 (fun p : (Fin N → Bool) × (QueryTuple N t × W) ↦
        juntaNormConst N * A.initState.ofLp p.2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      change ∑ _r : Fin N → Bool, ∑ a : QueryTuple N t × W,
        ‖juntaNormConst N * A.initState.ofLp a‖ ^ 2 = 1
      have hinner : ∀ _r : Fin N → Bool,
          ∑ a : QueryTuple N t × W, ‖juntaNormConst N * A.initState.ofLp a‖ ^ 2 =
          (Fintype.card (Fin N → Bool) : ℝ)⁻¹ := fun _ ↦ by
        simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, A.norm_initState,
          one_pow, mul_one, norm_sq_juntaNormConst]
      rw [Finset.sum_congr rfl fun r _ ↦ hinner r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard_pos.ne']
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  measOp :=
    let blockMeas : EuclideanSpace ℂ ((Fin N → Bool) × (QueryTuple N t × W)) →ₗ[ℂ]
        EuclideanSpace ℂ ((Fin N → Bool) × (QueryTuple N t × W)) :=
      { toFun := fun ψ ↦ WithLp.toLp 2 fun p ↦
          (A.measOp (WithLp.toLp 2 fun a ↦ ψ.ofLp (p.1, a))).ofLp p.2
        map_add' := fun ψ₁ ψ₂ ↦ by
          ext p
          change (A.measOp (WithLp.toLp 2 fun a ↦ (ψ₁ + ψ₂).ofLp (p.1, a))).ofLp p.2 = _
          rw [show (WithLp.toLp 2 fun a ↦ (ψ₁ + ψ₂).ofLp (p.1, a)) =
            (WithLp.toLp 2 fun a ↦ ψ₁.ofLp (p.1, a)) +
              (WithLp.toLp 2 fun a ↦ ψ₂.ofLp (p.1, a)) from by ext a; rfl, map_add]
          rfl
        map_smul' := fun c ψ ↦ by
          ext p
          change (A.measOp (WithLp.toLp 2 fun a ↦ (c • ψ).ofLp (p.1, a))).ofLp p.2 = _
          rw [show (WithLp.toLp 2 fun a ↦ (c • ψ).ofLp (p.1, a)) =
            c • (WithLp.toLp 2 fun a ↦ ψ.ofLp (p.1, a)) from by ext a; rfl, map_smul]
          rfl }
    (pushForward (embedJunta J e)).toLinearMap.comp
      (blockMeas.comp (pullBack (embedJunta J e)))
  measOp_contractive := fun ψ ↦ by
    simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map]
    set φ := pullBack (embedJunta J e) ψ
    have hsq : ‖WithLp.toLp 2 (fun p : (Fin N → Bool) × (QueryTuple N t × W) ↦
        (A.measOp (WithLp.toLp 2 fun a ↦ φ.ofLp (p.1, a))).ofLp p.2)‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hL : ∑ a : QueryTuple N t × W,
          ‖(A.measOp (WithLp.toLp 2 fun a' ↦ φ.ofLp (r, a'))).ofLp a‖ ^ 2 =
          ‖A.measOp (WithLp.toLp 2 fun a' ↦ φ.ofLp (r, a'))‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq (A.measOp (WithLp.toLp 2 fun a' ↦ φ.ofLp (r, a')))).symm
      have hR : ∑ a : QueryTuple N t × W, ‖φ.ofLp (r, a)‖ ^ 2 =
          ‖WithLp.toLp 2 fun a' ↦ φ.ofLp (r, a')‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fun a' ↦ φ.ofLp (r, a'))).symm
      rw [hL, hR]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.measOp_contractive _) 2
    have hle : ‖WithLp.toLp 2 (fun p : (Fin N → Bool) × (QueryTuple N t × W) ↦
        (A.measOp (WithLp.toLp 2 fun a ↦ φ.ofLp (p.1, a))).ofLp p.2)‖ ≤ ‖φ‖ := by
      nlinarith [norm_nonneg φ, norm_nonneg (WithLp.toLp 2 (fun p : (Fin N → Bool) ×
        (QueryTuple N t × W) ↦ (A.measOp (WithLp.toLp 2 fun a ↦ φ.ofLp (p.1, a))).ofLp p.2))]
    exact hle.trans (norm_pullBack_le (embedJunta J e) ψ)

private lemma juntaMixtureAlg_stateAfterRounds {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (J : Finset (Fin N))
    (e : Fin J.card ≃ {i : Fin N // i ∈ J}) (y : Fin J.card → Bool) (k : ℕ) (hk : k ≤ d) :
    (A.juntaMixtureAlg J e).stateAfterRounds y k hk =
      pushForward (embedJunta J e)
        (WithLp.toLp 2 fun p ↦
          juntaNormConst N * (A.stateAfterRounds (mixJuntaInput J e y p.1) k hk).ofLp p.2) := by
  induction k with
  | zero =>
    rw [stateAfterRounds_zero]
    simp_rw [stateAfterRounds_zero]
    rfl
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    rw [stateAfterRounds_succ, hprev]
    have hunit : (A.juntaMixtureAlg J e).unitary ⟨k, hk⟩
        (pushForward (embedJunta J e)
          (WithLp.toLp 2 fun p ↦
            juntaNormConst N *
              (A.stateAfterRounds (mixJuntaInput J e y p.1) k (Nat.le_of_succ_le hk)).ofLp p.2)) =
        diagPhaseIsometry (fun p ↦ juntaFixedPhase J p.1 p.2.1 p.2.2.2)
          (fun p ↦ norm_juntaFixedPhase J p.1 p.2.1 p.2.2.2)
          (pushForward (embedJunta J e)
            (blockDiagIsometry (A.unitary ⟨k, hk⟩)
              (WithLp.toLp 2 fun p ↦
                juntaNormConst N * (A.stateAfterRounds (mixJuntaInput J e y p.1) k
                  (Nat.le_of_succ_le hk)).ofLp p.2))) := by
      change diagPhaseIsometry (fun p ↦ juntaFixedPhase J p.1 p.2.1 p.2.2.2)
        (fun p ↦ norm_juntaFixedPhase J p.1 p.2.1 p.2.2.2)
        (extendIsometry (embedJunta J e) (blockDiagIsometry (A.unitary ⟨k, hk⟩))
          (pushForward (embedJunta J e) _)) = _
      rw [extendIsometry_pushForward]
    rw [hunit]
    ext p
    rw [parallelPhaseOracle_apply, diagPhaseIsometry_apply]
    by_cases hp : ∃ a : (Fin N → Bool) × (QueryTuple N t × W), embedJunta J e a = p
    · obtain ⟨⟨r, q, w⟩, rfl⟩ := hp
      rw [pushForward_apply_map, pushForward_apply_map, blockDiagIsometry_apply]
      have hslice : (WithLp.toLp 2 fun a : QueryTuple N t × W ↦
          juntaNormConst N *
            (A.stateAfterRounds (mixJuntaInput J e y r) k (Nat.le_of_succ_le hk)).ofLp a) =
          juntaNormConst N • A.stateAfterRounds (mixJuntaInput J e y r) k
            (Nat.le_of_succ_le hk) := by
        ext a; rfl
      rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul]
      change parallelPhase y (embedJunta J e (r, q, w)).1 *
          (juntaFixedPhase J (embedJunta J e (r, q, w)).1 r (embedJunta J e (r, q, w)).2.2.2 *
            (juntaNormConst N * (A.unitary ⟨k, hk⟩ _).ofLp (q, w))) =
        juntaNormConst N * (A.stateAfterRounds (mixJuntaInput J e y r) (k + 1) hk).ofLp (q, w)
      rw [stateAfterRounds_succ, parallelPhaseOracle_apply]
      have hph := parallelPhase_mul_juntaFixedPhase_embedJunta J e y r q w
      calc parallelPhase y (embedJunta J e (r, q, w)).1 *
            (juntaFixedPhase J (embedJunta J e (r, q, w)).1 r (embedJunta J e (r, q, w)).2.2.2 *
              (juntaNormConst N * (A.unitary ⟨k, hk⟩ _).ofLp (q, w)))
          = juntaNormConst N * ((parallelPhase y (embedJunta J e (r, q, w)).1 *
              juntaFixedPhase J (embedJunta J e (r, q, w)).1 r
                (embedJunta J e (r, q, w)).2.2.2) * (A.unitary ⟨k, hk⟩ _).ofLp (q, w)) := by ring
        _ = juntaNormConst N *
              (parallelPhase (mixJuntaInput J e y r) q * (A.unitary ⟨k, hk⟩ _).ofLp (q, w)) := by
            rw [hph]
    · rw [pushForward_apply_not_mem _ _ hp, pushForward_apply_not_mem _ _ hp]
      ring

private lemma juntaMixtureAlg_preQueryState {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (J : Finset (Fin N))
    (e : Fin J.card ≃ {i : Fin N // i ∈ J}) (y : Fin J.card → Bool) (s : Fin d) :
    (A.juntaMixtureAlg J e).preQueryState y s =
      diagPhaseIsometry (fun p ↦ juntaFixedPhase J p.1 p.2.1 p.2.2.2)
        (fun p ↦ norm_juntaFixedPhase J p.1 p.2.1 p.2.2.2)
        (pushForward (embedJunta J e)
          (WithLp.toLp 2 fun p ↦
            juntaNormConst N * (A.preQueryState (mixJuntaInput J e y p.1) s).ofLp p.2)) := by
  rw [preQueryState_eq, juntaMixtureAlg_stateAfterRounds]
  change diagPhaseIsometry (fun p ↦ juntaFixedPhase J p.1 p.2.1 p.2.2.2)
    (fun p ↦ norm_juntaFixedPhase J p.1 p.2.1 p.2.2.2)
    (extendIsometry (embedJunta J e) (blockDiagIsometry (A.unitary s))
      (pushForward (embedJunta J e) _)) = _
  rw [extendIsometry_pushForward]
  congr 2
  ext ⟨r, a⟩
  simp only [blockDiagIsometry_apply, preQueryState_eq]
  have hslice : (WithLp.toLp 2 fun a' : QueryTuple N t × W ↦
      juntaNormConst N * (A.stateAfterRounds (mixJuntaInput J e y r) s.val s.isLt.le).ofLp a') =
      juntaNormConst N • A.stateAfterRounds (mixJuntaInput J e y r) s.val s.isLt.le := by
    ext a'; rfl
  rw [hslice, map_smul]
  rfl

/-- Exact acceptance probability of `juntaMixtureAlg`: equals
`𝔼_r[A.acceptProb (mixJuntaInput y r)]`. -/
theorem juntaMixtureAlg_acceptProb {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (J : Finset (Fin N))
    (e : Fin J.card ≃ {i : Fin N // i ∈ J}) (y : Fin J.card → Bool) :
    (A.juntaMixtureAlg J e).acceptProb y =
      𝔼 r : Fin N → Bool, A.acceptProb (mixJuntaInput J e y r) := by
  rw [acceptProb_eq, finalState_eq, juntaMixtureAlg_stateAfterRounds]
  simp only [juntaMixtureAlg, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    LinearIsometry.norm_map, pullBack_pushForward]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.expect_eq_sum_div_card,
    Finset.card_univ, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hslice : (WithLp.toLp 2 fun a : QueryTuple N t × W ↦
      juntaNormConst N * (A.stateAfterRounds (mixJuntaInput J e y r) d le_rfl).ofLp a) =
      juntaNormConst N • A.finalState (mixJuntaInput J e y r) := by
    ext a; rw [finalState_eq]; rfl
  have hsum_r : ∑ a : QueryTuple N t × W,
      ‖(A.measOp (WithLp.toLp 2 fun a' ↦
        juntaNormConst N * (A.stateAfterRounds (mixJuntaInput J e y r) d le_rfl).ofLp a')).ofLp
        a‖ ^ 2 =
      ‖A.measOp (juntaNormConst N • A.finalState (mixJuntaInput J e y r))‖ ^ 2 := by
    rw [hslice, EuclideanSpace.norm_sq_eq]
  rw [hsum_r, map_smul, norm_smul, mul_pow, norm_sq_juntaNormConst, mul_comm, acceptProb_eq]

/-- Exact acceptance probability of `juntaMixtureAlg` evaluated at the projection `x ↦ x_J` equals
`juntaProj J A.acceptProb x`. -/
theorem juntaMixtureAlg_acceptProb_proj {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (J : Finset (Fin N))
    (e : Fin J.card ≃ {i : Fin N // i ∈ J}) (x : Fin N → Bool) :
    (A.juntaMixtureAlg J e).acceptProb (fun k ↦ x (e k).1) = juntaProj J A.acceptProb x := by
  rw [juntaMixtureAlg_acceptProb, juntaProj_eq_expect]
  refine Finset.expect_congr rfl fun r _ ↦ congrArg A.acceptProb (funext fun i ↦ ?_)
  simp only [mixJuntaInput]
  by_cases hi : i ∈ J
  · simp [hi]
  · simp [hi]

/-- Exact round index query weight of `juntaMixtureAlg`. -/
theorem juntaMixtureAlg_roundIndexWeight {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (J : Finset (Fin N))
    (e : Fin J.card ≃ {i : Fin N // i ∈ J}) (y : Fin J.card → Bool)
    (s : Fin d) (k : Fin J.card) :
    (A.juntaMixtureAlg J e).roundIndexWeight y s k =
      𝔼 r : Fin N → Bool, A.roundIndexWeight (mixJuntaInput J e y r) s (e k).1 := by
  classical
  rw [roundIndexWeight_eq_sum, juntaMixtureAlg_preQueryState]
  have hnorm : ∀ p : QueryTuple J.card t × ((Fin N → Bool) × W × (Fin t → Option (Fin N))),
      ‖(diagPhaseIsometry (fun p ↦ juntaFixedPhase J p.1 p.2.1 p.2.2.2)
        (fun p ↦ norm_juntaFixedPhase J p.1 p.2.1 p.2.2.2)
        (pushForward (embedJunta J e)
          (WithLp.toLp 2 fun p ↦
            juntaNormConst N * (A.preQueryState (mixJuntaInput J e y p.1) s).ofLp p.2))).ofLp
        p‖ ^ 2 =
      ‖(pushForward (embedJunta J e)
        (WithLp.toLp 2 fun p ↦
          juntaNormConst N * (A.preQueryState (mixJuntaInput J e y p.1) s).ofLp p.2)).ofLp
        p‖ ^ 2 := fun p ↦ by
    rw [diagPhaseIsometry_apply, norm_mul, norm_juntaFixedPhase, one_mul]
  simp_rw [hnorm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p ↦ ∃ a : (Fin N → Bool) × (QueryTuple N t × W), embedJunta J e a = p)]
  have hzero : ∑ p ∈ Finset.univ.filter
      (fun p ↦ ¬ ∃ a : (Fin N → Bool) × (QueryTuple N t × W), embedJunta J e a = p),
      (if k ∈ queriedSet p.1 then
        ‖(pushForward (embedJunta J e)
          (WithLp.toLp 2 fun p ↦
            juntaNormConst N * (A.preQueryState (mixJuntaInput J e y p.1) s).ofLp p.2)).ofLp
          p‖ ^ 2
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hnp := (Finset.mem_filter.mp hp).2
    rw [pushForward_apply_not_mem _ _ hnp]
    simp
  rw [hzero, add_zero]
  have hsum_img : ∑ p ∈ Finset.univ.filter
      (fun p ↦ ∃ a : (Fin N → Bool) × (QueryTuple N t × W), embedJunta J e a = p),
      (if k ∈ queriedSet p.1 then
        ‖(pushForward (embedJunta J e)
          (WithLp.toLp 2 fun p ↦
            juntaNormConst N * (A.preQueryState (mixJuntaInput J e y p.1) s).ofLp p.2)).ofLp
          p‖ ^ 2
      else 0) =
      ∑ a : (Fin N → Bool) × (QueryTuple N t × W),
        if k ∈ queriedSet (embedJunta J e a).1 then
          ‖juntaNormConst N * (A.preQueryState (mixJuntaInput J e y a.1) s).ofLp a.2‖ ^ 2
        else 0 := by
    symm
    refine Finset.sum_nbij (fun a ↦ embedJunta J e a) ?_ ?_ ?_ ?_
    · intro a _; simp
    · intro a₁ _ a₂ _ h; exact (embedJunta J e).injective h
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨a, rfl⟩ := hp
      exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
    · intro a _; rw [pushForward_apply_map]
  rw [hsum_img, Fintype.sum_prod_type, Finset.expect_eq_sum_div_card, Finset.card_univ,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [roundIndexWeight_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ⟨q, w⟩ _ ↦ ?_
  simp only [mem_queriedSet_embedJunta]
  split_ifs
  · rw [norm_mul, mul_pow, norm_sq_juntaNormConst, mul_comm]
  · simp

/-- Exact uniform expectation of any function of `mixJuntaInput J e y r` over `(y, r)` equals its
uniform expectation over `x : Fin N → Bool`. -/
lemma expect_mixJuntaInput {N : ℕ} (J : Finset (Fin N))
    (e : Fin J.card ≃ {i : Fin N // i ∈ J}) (F : (Fin N → Bool) → ℝ) :
    𝔼 y : Fin J.card → Bool, 𝔼 r : Fin N → Bool, F (mixJuntaInput J e y r) =
      𝔼 x : Fin N → Bool, F x := by
  have h1 : ∀ y : Fin J.card → Bool,
      𝔼 r : Fin N → Bool, F (mixJuntaInput J e y r) =
        juntaProj J F (fun i ↦ if h : i ∈ J then y (e.symm ⟨i, h⟩) else false) := fun y ↦ by
    rw [juntaProj_eq_expect]
    refine Finset.expect_congr rfl fun r _ ↦ congrArg F (funext fun i ↦ ?_)
    simp only [mixJuntaInput]
    by_cases hi : i ∈ J <;> simp [hi]
  simp_rw [h1]
  have hbij : 𝔼 x : Fin N → Bool, juntaProj J F x =
      𝔼 y : Fin J.card → Bool,
        juntaProj J F (fun i ↦ if h : i ∈ J then y (e.symm ⟨i, h⟩) else false) := by
    let split : (Fin N → Bool) ≃ (Fin J.card → Bool) × ({i : Fin N // i ∉ J} → Bool) :=
      { toFun := fun x ↦ (fun k ↦ x (e k).1, fun u ↦ x u.1)
        invFun := fun p i ↦ if h : i ∈ J then p.1 (e.symm ⟨i, h⟩) else p.2 ⟨i, h⟩
        left_inv := fun x ↦ by
          funext i; by_cases hi : i ∈ J <;> simp [hi]
        right_inv := fun ⟨y, z⟩ ↦ by
          ext k
          · simp [(e k).2]
          · simp [k.2] }
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ,
      Finset.card_univ]
    have hsum : ∑ x : Fin N → Bool, juntaProj J F x =
        (Fintype.card ({i : Fin N // i ∉ J} → Bool) : ℝ) *
          ∑ y : Fin J.card → Bool,
            juntaProj J F (fun i ↦ if h : i ∈ J then y (e.symm ⟨i, h⟩) else false) := by
      rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hconst : ∀ z : {i : Fin N // i ∉ J} → Bool,
          juntaProj J F (split.symm (y, z)) =
            juntaProj J F (fun i ↦ if h : i ∈ J then y (e.symm ⟨i, h⟩) else false) := fun z ↦
        juntaProj_eq_of_eq_on J F fun i hi ↦ by simp [split, hi]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Fin N → Bool) : ℝ) =
        (Fintype.card (Fin J.card → Bool) : ℝ) *
          (Fintype.card ({i : Fin N // i ∉ J} → Bool) : ℝ) := by
      exact_mod_cast (Fintype.card_congr split).trans (Fintype.card_prod _ _)
    have hpos1 : (Fintype.card (Fin J.card → Bool) : ℝ) ≠ 0 :=
      (card_bool_fun_pos (Fin J.card)).ne'
    have hpos2 : (Fintype.card ({i : Fin N // i ∉ J} → Bool) : ℝ) ≠ 0 :=
      (card_bool_fun_pos {i : Fin N // i ∉ J}).ne'
    rw [hsum, hcard]
    field_simp [hpos1, hpos2]
  rw [← hbij, expect_juntaProj]

/-- Expected query weights of `juntaMixtureAlg` equal those of `A` on `J`
(`get-rid-of-n.tex:155`). -/
theorem juntaMixtureAlg_expect_totalIndexWeight {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (J : Finset (Fin N))
    (e : Fin J.card ≃ {i : Fin N // i ∈ J}) (k : Fin J.card) :
    𝔼 y : Fin J.card → Bool, (A.juntaMixtureAlg J e).totalIndexWeight y k =
      𝔼 x : Fin N → Bool, A.totalIndexWeight x (e k).1 := by
  have htot : ∀ y : Fin J.card → Bool,
      (A.juntaMixtureAlg J e).totalIndexWeight y k =
        𝔼 r : Fin N → Bool, A.totalIndexWeight (mixJuntaInput J e y r) (e k).1 := fun y ↦ by
    rw [totalIndexWeight_eq_sum]
    simp_rw [juntaMixtureAlg_roundIndexWeight, ← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun r _ ↦ (A.totalIndexWeight_eq_sum _ _).symm
  simp_rw [htot]
  exact expect_mixJuntaInput J e fun x ↦ A.totalIndexWeight x (e k).1

/-- `juntaMixtureAlg` preserves `η`-regularity (`get-rid-of-n.tex:155`). -/
theorem juntaMixtureAlg_isRegular {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (J : Finset (Fin N))
    (e : Fin J.card ≃ {i : Fin N // i ∈ J}) {η : ℝ} (hreg : A.IsRegular η) :
    (A.juntaMixtureAlg J e).IsRegular η := by
  rw [isRegular_iff]
  intro k
  rw [juntaMixtureAlg_expect_totalIndexWeight]
  exact hreg.le (e k).1

/-- Uniform probability of any predicate `P` on `(juntaMixtureAlg A J e).acceptProb` equals its
uniform probability on `juntaProj J A.acceptProb`. -/
lemma unifProbPred_juntaMixtureAlg {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (J : Finset (Fin N))
    (e : Fin J.card ≃ {i : Fin N // i ∈ J}) (P : ℝ → Prop) :
    unifProbPred (fun y : Fin J.card → Bool ↦ P ((A.juntaMixtureAlg J e).acceptProb y)) =
      unifProbPred (fun x : Fin N → Bool ↦ P (juntaProj J A.acceptProb x)) := by
  classical
  rw [unifProbPred_eq_expect, unifProbPred_eq_expect]
  have h1 : 𝔼 x : Fin N → Bool, (if P (juntaProj J A.acceptProb x) then (1 : ℝ) else 0) =
      𝔼 y : Fin J.card → Bool, 𝔼 r : Fin N → Bool,
        (if P (juntaProj J A.acceptProb (mixJuntaInput J e y r)) then (1 : ℝ) else 0) :=
    (expect_mixJuntaInput J e (fun x ↦ if P (juntaProj J A.acceptProb x) then (1 : ℝ) else 0)).symm
  rw [h1]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  have hconst : ∀ r : Fin N → Bool,
      juntaProj J A.acceptProb (mixJuntaInput J e y r) = (A.juntaMixtureAlg J e).acceptProb y := by
    intro r
    rw [← A.juntaMixtureAlg_acceptProb_proj J e (mixJuntaInput J e y r)]
    congr 1
    funext k
    simp [mixJuntaInput, (e k).2]
  simp_rw [hconst]
  simp

end ParallelQuantumAlg

end Papers.arxiv_2608_19158
