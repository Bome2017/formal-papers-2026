module

/- Source paper attribution (adapted work):
   Adapted from: Guy Blachar, Jonathan Hermon and Justin Salez, "Cutoff on abelian groups",
   arXiv:2611.23180 (v1), https://arxiv.org/abs/2611.23180.
   Copyright (c) 2026 Guy Blachar, Jonathan Hermon and Justin Salez,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2611_23180.PolySharpness

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cartesian-Product Abelian Cayley Walks

Product generating sets `prodCayleySet S₁ S₂ = (S₁ × {0}) ∪ ({0} × S₂)`, convex-combination jump
distributions `prodWalkDist θ₁ θ₂ μ₁ μ₂`, exact product law `abelianWalkLaw_prodWalkDist`,
total-variation and mixing-time bounds, irreducibility from positive spectral gap, and exact
spectral-gap tensorization `abelianWalkSpectralGap_prodWalkDist_eq`.

## Main declarations

- `ProbabilityTheory.prodCayleySet`, `ProbabilityTheory.isIrreducibleAbelianWalk_prodCayleySet`:
  Cartesian-product generating sets and irreducibility.
- `ProbabilityTheory.prodWalkDist`, `ProbabilityTheory.cayleyWalkDist_prodCayleySet_eq`:
  product jump distribution and identification with `cayleyWalkDist (prodCayleySet S₁ S₂)`.
- `ProbabilityTheory.abelianWalkLaw_prodWalkDist`,
  `ProbabilityTheory.abelianWalkDist_prodWalkDist_le`,
  `ProbabilityTheory.abelianWalkDist_le_prodWalkDist_right`: product walk factorization and
  total-variation bounds.
- `ProbabilityTheory.abelianWalkMixTime_prodWalkDist_ge_right`,
  `ProbabilityTheory.abelianWalkStdMixTime_prodWalkDist_le`: product mixing-time bounds.
- `ProbabilityTheory.isIrreducibleAbelianWalk_of_spectralGap_pos`,
  `ProbabilityTheory.abelianWalkSpectralGap_prodWalkDist_eq`: irreducibility from positive
  spectral gap and spectral-gap tensorization.

## Source correspondence

`draft.tex` (`arXiv:2611.23180v1`, Section 3.3):
- Product walk factorization, total-variation bounds, mixing-time bounds, and spectral-gap
  tensorization used in the proof of Theorem 2 (`\label{th:sharp}`).

## Formalization notes

None.
-/

public section

open ProbabilityTheory

namespace Papers.arxiv_2611_23180

open scoped Matrix

section ProdCayleySet

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [DecidableEq G₁] [AddCommGroup G₂] [DecidableEq G₂]

/-- Cartesian-product symmetric generating set `(S₁ × {0}) ∪ ({0} × S₂)` in `G₁ × G₂`. -/
def prodCayleySet (S₁ : Finset G₁) (S₂ : Finset G₂) : Finset (G₁ × G₂) :=
  S₁.image (fun x ↦ (x, (0 : G₂))) ∪ S₂.image (fun y ↦ ((0 : G₁), y))

lemma prodCayleySet_nonempty {S₁ : Finset G₁} {S₂ : Finset G₂} (h₁ : S₁.Nonempty) :
    (prodCayleySet S₁ S₂).Nonempty :=
  Finset.Nonempty.inl (h₁.image _)

lemma prodCayleySet_symm {S₁ : Finset G₁} {S₂ : Finset G₂}
    (h₁ : ∀ x ∈ S₁, -x ∈ S₁) (h₂ : ∀ y ∈ S₂, -y ∈ S₂) :
    ∀ p ∈ prodCayleySet S₁ S₂, -p ∈ prodCayleySet S₁ S₂ := by
  intro p hp
  rw [prodCayleySet, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp ⊢
  rcases hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · left; exact ⟨-x, h₁ x hx, by simp⟩
  · right; exact ⟨-y, h₂ y hy, by simp⟩

lemma prodCayleySet_zero_notMem {S₁ : Finset G₁} {S₂ : Finset G₂}
    (h₁ : (0 : G₁) ∉ S₁) (h₂ : (0 : G₂) ∉ S₂) :
    ((0 : G₁), (0 : G₂)) ∉ prodCayleySet S₁ S₂ := by
  rw [prodCayleySet, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rintro (⟨x, hx, h⟩ | ⟨y, hy, h⟩)
  · have hx0 : x = 0 := congrArg Prod.fst h
    exact h₁ (hx0 ▸ hx)
  · have hy0 : y = 0 := congrArg Prod.snd h
    exact h₂ (hy0 ▸ hy)

lemma prodCayleySet_card {S₁ : Finset G₁} {S₂ : Finset G₂}
    (h₁ : (0 : G₁) ∉ S₁) (_h₂ : (0 : G₂) ∉ S₂) :
    (prodCayleySet S₁ S₂).card = S₁.card + S₂.card := by
  have hdisj : Disjoint (S₁.image (fun x ↦ (x, (0 : G₂))))
      (S₂.image (fun y ↦ ((0 : G₁), y))) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨y, hy, heq⟩
    have hx0 : x = 0 := congrArg Prod.fst heq.symm
    exact h₁ (hx0 ▸ hx)
  have hinj₁ : Function.Injective (fun x : G₁ ↦ (x, (0 : G₂))) := fun _ _ h ↦ congrArg Prod.fst h
  have hinj₂ : Function.Injective (fun y : G₂ ↦ ((0 : G₁), y)) := fun _ _ h ↦ congrArg Prod.snd h
  rw [prodCayleySet, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂]

/-- Convex combination of independent coordinate jump distributions on `G₁ × G₂`. -/
def prodWalkDist (θ₁ θ₂ : ℝ) (μ₁ : G₁ → ℝ) (μ₂ : G₂ → ℝ) : G₁ × G₂ → ℝ :=
  fun p ↦ θ₁ * (μ₁ p.1 * (if p.2 = 0 then 1 else 0)) +
    θ₂ * ((if p.1 = 0 then 1 else 0) * μ₂ p.2)

lemma cayleyWalkDist_prodCayleySet_eq {S₁ : Finset G₁} {S₂ : Finset G₂}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (h₁ : (0 : G₁) ∉ S₁) (h₂ : (0 : G₂) ∉ S₂) :
    cayleyWalkDist (prodCayleySet S₁ S₂) =
      prodWalkDist ((S₁.card : ℝ) / (prodCayleySet S₁ S₂).card)
        ((S₂.card : ℝ) / (prodCayleySet S₁ S₂).card)
        (cayleyWalkDist S₁) (cayleyWalkDist S₂) := by
  ext ⟨x, y⟩
  have hcard : (prodCayleySet S₁ S₂).card = S₁.card + S₂.card := prodCayleySet_card h₁ h₂
  have hc₁ : (S₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS₁.card_pos.ne'
  have hc₂ : (S₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS₂.card_pos.ne'
  have hc : ((prodCayleySet S₁ S₂).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prodCayleySet_nonempty hS₁).card_pos.ne'
  have hmem : (x, y) ∈ prodCayleySet S₁ S₂ ↔ (x ∈ S₁ ∧ y = 0) ∨ (x = 0 ∧ y ∈ S₂) := by
    rw [prodCayleySet, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨a, ha, heq⟩ | ⟨b, hb, heq⟩)
      · left; exact ⟨(Prod.mk.inj heq).1 ▸ ha, (Prod.mk.inj heq).2.symm⟩
      · right; exact ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2 ▸ hb⟩
    · rintro (⟨hx, rfl⟩ | ⟨rfl, hy⟩)
      · left; exact ⟨x, hx, rfl⟩
      · right; exact ⟨y, hy, rfl⟩
  rw [cayleyWalkDist_apply, prodWalkDist, cayleyWalkDist_apply, cayleyWalkDist_apply]
  change (if (x, y) ∈ prodCayleySet S₁ S₂ then ((prodCayleySet S₁ S₂).card : ℝ)⁻¹ else 0) = _
  simp only [hmem]
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
  · subst hx0 hy0
    simp [h₁, h₂]
  · subst hx0
    by_cases hyS : y ∈ S₂
    · simp only [h₁, hy0, hyS, false_and, true_and, false_or, ↓reduceIte, mul_zero, zero_add]
      field_simp [hc, hc₂]
    · simp [h₁, hy0, hyS]
  · subst hy0
    by_cases hxS : x ∈ S₁
    · simp only [hx0, hxS, h₂, and_true, and_false, or_false, ↓reduceIte, mul_zero, add_zero]
      field_simp [hc, hc₁]
    · simp [hx0, hxS, h₂]
  · simp [hx0, hy0]

end ProdCayleySet

section ProductCayleyWalk

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]

lemma isIrreducibleAbelianWalk_prodCayleySet {S₁ : Finset G₁} {S₂ : Finset G₂}
    (_h₁ : S₁.Nonempty) (_h₂ : S₂.Nonempty)
    (hirr₁ : IsIrreducibleAbelianWalk (cayleyWalkDist S₁))
    (hirr₂ : IsIrreducibleAbelianWalk (cayleyWalkDist S₂)) :
    IsIrreducibleAbelianWalk (cayleyWalkDist (prodCayleySet S₁ S₂)) := by
  rw [isIrreducibleAbelianWalk_cayleyWalkDist_iff S₁] at hirr₁
  rw [isIrreducibleAbelianWalk_cayleyWalkDist_iff S₂] at hirr₂
  rw [isIrreducibleAbelianWalk_cayleyWalkDist_iff (prodCayleySet S₁ S₂), eq_top_iff]
  rintro ⟨x₁, x₂⟩ _
  have hx₁ : x₁ ∈ AddSubgroup.closure (S₁ : Set G₁) := hirr₁ ▸ AddSubgroup.mem_top x₁
  have hx₂ : x₂ ∈ AddSubgroup.closure (S₂ : Set G₂) := hirr₂ ▸ AddSubgroup.mem_top x₂
  let φ₁ : G₁ →+ G₁ × G₂ := AddMonoidHom.inl G₁ G₂
  let φ₂ : G₂ →+ G₁ × G₂ := AddMonoidHom.inr G₁ G₂
  have hmem₁ : (x₁, (0 : G₂)) ∈ AddSubgroup.closure (prodCayleySet S₁ S₂ : Set (G₁ × G₂)) := by
    have hmap : φ₁ x₁ ∈ AddSubgroup.map φ₁ (AddSubgroup.closure (S₁ : Set G₁)) :=
      ⟨x₁, hx₁, rfl⟩
    rw [φ₁.map_closure] at hmap
    refine AddSubgroup.closure_mono ?_ hmap
    rintro p ⟨x, hx, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have hmem₂ : ((0 : G₁), x₂) ∈ AddSubgroup.closure (prodCayleySet S₁ S₂ : Set (G₁ × G₂)) := by
    have hmap : φ₂ x₂ ∈ AddSubgroup.map φ₂ (AddSubgroup.closure (S₂ : Set G₂)) :=
      ⟨x₂, hx₂, rfl⟩
    rw [φ₂.map_closure] at hmap
    refine AddSubgroup.closure_mono ?_ hmap
    rintro p ⟨y, hy, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
  have hadd := AddSubgroup.add_mem _ hmem₁ hmem₂
  simpa using hadd

lemma isProbDist_prodWalkDist {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ : θ₁ + θ₂ = 1)
    {μ₁ : G₁ → ℝ} {μ₂ : G₂ → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂) :
    IsProbDist (prodWalkDist θ₁ θ₂ μ₁ μ₂) := by
  refine ⟨fun p ↦ ?_, ?_⟩
  · dsimp [prodWalkDist]
    have h1 : 0 ≤ μ₁ p.1 := hμ₁.nonneg p.1
    have h2 : 0 ≤ μ₂ p.2 := hμ₂.nonneg p.2
    positivity
  · simp only [prodWalkDist, Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum₁ : ∑ x : G₁, μ₁ x * ∑ y : G₂, (if y = (0 : G₂) then (1 : ℝ) else 0) = 1 := by
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hμ₁.sum_eq_one
      exact (congrArg (μ₁ x * ·)
        ((Finset.sum_eq_single (0 : G₂) (fun _ _ hy ↦ by simp [hy]) (by simp)).trans
          (by simp))).trans (mul_one _)
    have hsum₂ : ∑ x : G₁, ∑ y : G₂, (if x = (0 : G₁) then (1 : ℝ) else 0) * μ₂ y = 1 := by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans hμ₂.sum_eq_one
      exact (Finset.sum_eq_single (0 : G₁) (fun _ _ hx ↦ by simp [hx]) (by simp)).trans
        (by simp)
    rw [hsum₁, hsum₂]
    linarith

private noncomputable def liftLeftMat (L₁ : Matrix G₁ G₁ ℝ) :
    Matrix (G₁ × G₂) (G₁ × G₂) ℝ :=
  Matrix.of fun p q ↦ L₁ p.1 q.1 * (if p.2 = q.2 then 1 else 0)

private noncomputable def liftRightMat (L₂ : Matrix G₂ G₂ ℝ) :
    Matrix (G₁ × G₂) (G₁ × G₂) ℝ :=
  Matrix.of fun p q ↦ (if p.1 = q.1 then 1 else 0) * L₂ p.2 q.2

omit [AddCommGroup G₁] [AddCommGroup G₂] in
private lemma liftLeftMat_mul_liftRightMat (L₁ : Matrix G₁ G₁ ℝ) (L₂ : Matrix G₂ G₂ ℝ) :
    liftLeftMat (G₂ := G₂) L₁ * liftRightMat (G₁ := G₁) L₂ =
      Matrix.of fun p q ↦ L₁ p.1 q.1 * L₂ p.2 q.2 := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [liftLeftMat, liftRightMat]

omit [AddCommGroup G₁] [AddCommGroup G₂] in
private lemma liftRightMat_mul_liftLeftMat (L₁ : Matrix G₁ G₁ ℝ) (L₂ : Matrix G₂ G₂ ℝ) :
    liftRightMat (G₁ := G₁) L₂ * liftLeftMat (G₂ := G₂) L₁ =
      Matrix.of fun p q ↦ L₁ p.1 q.1 * L₂ p.2 q.2 := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [liftLeftMat, liftRightMat, mul_comm]

omit [AddCommGroup G₁] [AddCommGroup G₂] in
private lemma liftLeftMat_pow (L₁ : Matrix G₁ G₁ ℝ) (k : ℕ) :
    liftLeftMat (G₂ := G₂) L₁ ^ k = liftLeftMat (L₁ ^ k) := by
  induction k with
  | zero =>
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂ <;>
      simp [liftLeftMat, Matrix.one_apply, Prod.ext_iff, h1, h2]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [liftLeftMat, Matrix.mul_apply]

omit [AddCommGroup G₁] [AddCommGroup G₂] in
private lemma liftRightMat_pow (L₂ : Matrix G₂ G₂ ℝ) (k : ℕ) :
    liftRightMat (G₁ := G₁) L₂ ^ k = liftRightMat (L₂ ^ k) := by
  induction k with
  | zero =>
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂ <;>
      simp [liftRightMat, Matrix.one_apply, Prod.ext_iff, h1, h2]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [liftRightMat, Matrix.mul_apply]

omit [AddCommGroup G₁] [AddCommGroup G₂] in
private lemma exp_liftLeftMat (L₁ : Matrix G₁ G₁ ℝ) (s : ℝ) :
    open scoped Matrix.Norms.Operator in
    NormedSpace.exp (s • liftLeftMat (G₂ := G₂) L₁) =
      liftLeftMat (NormedSpace.exp (s • L₁)) := by
  open scoped Matrix.Norms.Operator in
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • liftLeftMat (G₂ := G₂) L₁)
  open scoped Matrix.Norms.Operator in
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • L₁)
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  open scoped Matrix.Norms.Operator in
  let ev₁ : Matrix (G₁ × G₂) (G₁ × G₂) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M (x₁, x₂) (y₁, y₂)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun M ↦ by
      have hmv := Matrix.linfty_opNorm_mulVec M (Pi.single (y₁, y₂) (1 : ℝ))
      have hpi : ‖(Pi.single (y₁, y₂) (1 : ℝ) : G₁ × G₂ → ℝ)‖ = 1 := by simp [Pi.norm_single]
      have h0 : |M (x₁, x₂) (y₁, y₂)| ≤ ‖M *ᵥ Pi.single (y₁, y₂) (1 : ℝ)‖ := by
        have hle := norm_le_pi_norm (M *ᵥ Pi.single (y₁, y₂) (1 : ℝ)) (x₁, x₂)
        have hm : (M *ᵥ Pi.single (y₁, y₂) (1 : ℝ)) (x₁, x₂) = M (x₁, x₂) (y₁, y₂) := by
          rw [Matrix.mulVec, dotProduct]
          refine (Finset.sum_eq_single (y₁, y₂) (fun z _ hz ↦ ?_)
            (fun h' ↦ absurd (Finset.mem_univ (y₁, y₂)) h')).trans (by simp)
          rw [Pi.single_eq_of_ne hz, mul_zero]
        rwa [hm] at hle
      rw [hpi, mul_one] at hmv; rw [one_mul]; exact h0.trans hmv
  open scoped Matrix.Norms.Operator in
  let ev₂ : Matrix G₁ G₁ ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M x₁ y₁
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun M ↦ by
      have hmv := Matrix.linfty_opNorm_mulVec M (Pi.single y₁ (1 : ℝ))
      have hpi : ‖(Pi.single y₁ (1 : ℝ) : G₁ → ℝ)‖ = 1 := by simp [Pi.norm_single]
      have h0 : |M x₁ y₁| ≤ ‖M *ᵥ Pi.single y₁ (1 : ℝ)‖ := by
        have hle := norm_le_pi_norm (M *ᵥ Pi.single y₁ (1 : ℝ)) x₁
        have hm : (M *ᵥ Pi.single y₁ (1 : ℝ)) x₁ = M x₁ y₁ := by
          rw [Matrix.mulVec, dotProduct]
          refine (Finset.sum_eq_single y₁ (fun z _ hz ↦ ?_)
            (fun h' ↦ absurd (Finset.mem_univ y₁) h')).trans (by simp)
          rw [Pi.single_eq_of_ne hz, mul_zero]
        rwa [hm] at hle
      rw [hpi, mul_one] at hmv; rw [one_mul]; exact h0.trans hmv
  have h1_ev := ev₁.hasSum h1
  have h2_ev := ev₂.hasSum h2
  have h1_fun : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (s • liftLeftMat (G₂ := G₂) L₁) ^ k)
      (x₁, x₂) (y₁, y₂)) =
      fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (s • L₁) ^ k) x₁ y₁ *
        (if x₂ = y₂ then 1 else 0) := by
    ext k
    rw [Matrix.smul_apply, smul_pow, liftLeftMat_pow, Matrix.smul_apply, Matrix.smul_apply,
      smul_pow, Matrix.smul_apply]
    simp only [liftLeftMat, Matrix.of_apply, smul_eq_mul]
    ring
  change HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (s • liftLeftMat (G₂ := G₂) L₁) ^ k)
      (x₁, x₂) (y₁, y₂))
    (NormedSpace.exp (s • liftLeftMat (G₂ := G₂) L₁) (x₁, x₂) (y₁, y₂)) at h1_ev
  rw [h1_fun] at h1_ev
  have h2_mul := h2_ev.mul_right (if x₂ = y₂ then (1 : ℝ) else 0)
  exact h1_ev.unique h2_mul

omit [AddCommGroup G₁] [AddCommGroup G₂] in
private lemma exp_liftRightMat (L₂ : Matrix G₂ G₂ ℝ) (s : ℝ) :
    open scoped Matrix.Norms.Operator in
    NormedSpace.exp (s • liftRightMat (G₁ := G₁) L₂) =
      liftRightMat (NormedSpace.exp (s • L₂)) := by
  open scoped Matrix.Norms.Operator in
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • liftRightMat (G₁ := G₁) L₂)
  open scoped Matrix.Norms.Operator in
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • L₂)
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  open scoped Matrix.Norms.Operator in
  let ev₁ : Matrix (G₁ × G₂) (G₁ × G₂) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M (x₁, x₂) (y₁, y₂)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun M ↦ by
      have hmv := Matrix.linfty_opNorm_mulVec M (Pi.single (y₁, y₂) (1 : ℝ))
      have hpi : ‖(Pi.single (y₁, y₂) (1 : ℝ) : G₁ × G₂ → ℝ)‖ = 1 := by simp [Pi.norm_single]
      have h0 : |M (x₁, x₂) (y₁, y₂)| ≤ ‖M *ᵥ Pi.single (y₁, y₂) (1 : ℝ)‖ := by
        have hle := norm_le_pi_norm (M *ᵥ Pi.single (y₁, y₂) (1 : ℝ)) (x₁, x₂)
        have hm : (M *ᵥ Pi.single (y₁, y₂) (1 : ℝ)) (x₁, x₂) = M (x₁, x₂) (y₁, y₂) := by
          rw [Matrix.mulVec, dotProduct]
          refine (Finset.sum_eq_single (y₁, y₂) (fun z _ hz ↦ ?_)
            (fun h' ↦ absurd (Finset.mem_univ (y₁, y₂)) h')).trans (by simp)
          rw [Pi.single_eq_of_ne hz, mul_zero]
        rwa [hm] at hle
      rw [hpi, mul_one] at hmv; rw [one_mul]; exact h0.trans hmv
  open scoped Matrix.Norms.Operator in
  let ev₂ : Matrix G₂ G₂ ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M x₂ y₂
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun M ↦ by
      have hmv := Matrix.linfty_opNorm_mulVec M (Pi.single y₂ (1 : ℝ))
      have hpi : ‖(Pi.single y₂ (1 : ℝ) : G₂ → ℝ)‖ = 1 := by simp [Pi.norm_single]
      have h0 : |M x₂ y₂| ≤ ‖M *ᵥ Pi.single y₂ (1 : ℝ)‖ := by
        have hle := norm_le_pi_norm (M *ᵥ Pi.single y₂ (1 : ℝ)) x₂
        have hm : (M *ᵥ Pi.single y₂ (1 : ℝ)) x₂ = M x₂ y₂ := by
          rw [Matrix.mulVec, dotProduct]
          refine (Finset.sum_eq_single y₂ (fun z _ hz ↦ ?_)
            (fun h' ↦ absurd (Finset.mem_univ y₂) h')).trans (by simp)
          rw [Pi.single_eq_of_ne hz, mul_zero]
        rwa [hm] at hle
      rw [hpi, mul_one] at hmv; rw [one_mul]; exact h0.trans hmv
  have h1_ev := ev₁.hasSum h1
  have h2_ev := ev₂.hasSum h2
  have h1_fun : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (s • liftRightMat (G₁ := G₁) L₂) ^ k)
      (x₁, x₂) (y₁, y₂)) =
      fun k : ℕ ↦ (if x₁ = y₁ then 1 else 0) *
        ((k.factorial : ℝ)⁻¹ • (s • L₂) ^ k) x₂ y₂ := by
    ext k
    rw [Matrix.smul_apply, smul_pow, liftRightMat_pow, Matrix.smul_apply, Matrix.smul_apply,
      smul_pow, Matrix.smul_apply]
    simp only [liftRightMat, Matrix.of_apply, smul_eq_mul]
    ring
  change HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (s • liftRightMat (G₁ := G₁) L₂) ^ k)
      (x₁, x₂) (y₁, y₂))
    (NormedSpace.exp (s • liftRightMat (G₁ := G₁) L₂) (x₁, x₂) (y₁, y₂)) at h1_ev
  rw [h1_fun] at h1_ev
  have h2_mul := h2_ev.mul_left (if x₁ = y₁ then (1 : ℝ) else 0)
  exact h1_ev.unique h2_mul

/-- Exact product decomposition for the continuous-time walk law of `prodWalkDist`. -/
theorem abelianWalkLaw_prodWalkDist {θ₁ θ₂ : ℝ} (hθ : θ₁ + θ₂ = 1)
    (μ₁ : G₁ → ℝ) (μ₂ : G₂ → ℝ) (t : ℝ) (x₁ : G₁) (x₂ : G₂) :
    abelianWalkLaw (prodWalkDist θ₁ θ₂ μ₁ μ₂) t (x₁, x₂) =
      abelianWalkLaw μ₁ (θ₁ * t) x₁ * abelianWalkLaw μ₂ (θ₂ * t) x₂ := by
  rw [abelianWalkLaw_apply_eq_exp, abelianWalkLaw_apply_eq_exp, abelianWalkLaw_apply_eq_exp]
  let L₁ := abelianWalkGenerator μ₁
  let L₂ := abelianWalkGenerator μ₂
  have hgen : abelianWalkGenerator (prodWalkDist θ₁ θ₂ μ₁ μ₂) =
      θ₁ • liftLeftMat (G₂ := G₂) L₁ + θ₂ • liftRightMat (G₁ := G₁) L₂ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [abelianWalkGenerator_apply, prodWalkDist, Matrix.add_apply, Matrix.smul_apply,
      liftLeftMat, liftRightMat, Matrix.of_apply, smul_eq_mul, L₁, L₂]
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂
    · subst h1 h2
      simp only [sub_self, Prod.fst_zero, Prod.snd_zero, ↓reduceIte, mul_one, one_mul]
      linear_combination hθ
    · have hpne : (a₁, a₂) ≠ (b₁, b₂) := fun h ↦ h2 (congrArg Prod.snd h)
      have hb2 : b₂ - a₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
      simp [h1, h2, hb2]
    · have hpne : (a₁, a₂) ≠ (b₁, b₂) := fun h ↦ h1 (congrArg Prod.fst h)
      have hb1 : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      simp [h1, h2, hb1]
    · have hb1 : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hb2 : b₂ - a₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
      have hpne : (a₁, a₂) ≠ (b₁, b₂) := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h1, h2, hpne, hb1, hb2]
  have hcomm : Commute ((θ₁ * t) • liftLeftMat (G₂ := G₂) L₁)
      ((θ₂ * t) • liftRightMat (G₁ := G₁) L₂) := by
    change ((θ₁ * t) • liftLeftMat (G₂ := G₂) L₁) * ((θ₂ * t) • liftRightMat (G₁ := G₁) L₂) =
      ((θ₂ * t) • liftRightMat (G₁ := G₁) L₂) * ((θ₁ * t) • liftLeftMat (G₂ := G₂) L₁)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      liftLeftMat_mul_liftRightMat, liftRightMat_mul_liftLeftMat, smul_smul, smul_smul,
      mul_comm (θ₁ * t) (θ₂ * t)]
  have hexp_mat :
      NormedSpace.exp ((θ₁ * t) • liftLeftMat (G₂ := G₂) L₁ +
        (θ₂ * t) • liftRightMat (G₁ := G₁) L₂) =
        NormedSpace.exp ((θ₁ * t) • liftLeftMat (G₂ := G₂) L₁) *
          NormedSpace.exp ((θ₂ * t) • liftRightMat (G₁ := G₁) L₂) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_add_of_commute hcomm
  rw [hgen, smul_add, smul_smul, smul_smul, mul_comm t θ₁, mul_comm t θ₂,
    hexp_mat, exp_liftLeftMat, exp_liftRightMat, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [liftLeftMat, liftRightMat]; rfl

/-- Product total-variation upper bound: `d(t) ≤ d₁(θ₁ t) + d₂(θ₂ t)`. -/
theorem abelianWalkDist_prodWalkDist_le {θ₁ θ₂ : ℝ} (hθ₂ : 0 ≤ θ₂)
    (hθ : θ₁ + θ₂ = 1) {μ₁ : G₁ → ℝ} {μ₂ : G₂ → ℝ}
    (hμ₂ : IsProbDist μ₂) {t : ℝ} (ht : 0 ≤ t) :
    abelianWalkDist (prodWalkDist θ₁ θ₂ μ₁ μ₂) t ≤
      abelianWalkDist μ₁ (θ₁ * t) + abelianWalkDist μ₂ (θ₂ * t) := by
  rw [abelianWalkDist_def, abelianWalkDist_def, abelianWalkDist_def]
  simp only [tvDistVec_def, Fintype.sum_prod_type]
  let p₁ := abelianWalkLaw μ₁ (θ₁ * t)
  let p₂ := abelianWalkLaw μ₂ (θ₂ * t)
  let u₁ := TauCeti.uniformProb G₁
  let u₂ := TauCeti.uniformProb G₂
  have hp₂ : IsProbDist p₂ := isProbDist_abelianWalkLaw hμ₂ (mul_nonneg hθ₂ ht)
  have hu₁_sum : ∑ x₁ : G₁, u₁ x₁ = 1 := TauCeti.isProbDist_uniformProb.sum_eq_one
  have hp₂_sum : ∑ x₂ : G₂, p₂ x₂ = 1 := hp₂.sum_eq_one
  have hprod_u : ∀ x₁ x₂, TauCeti.uniformProb (G₁ × G₂) (x₁, x₂) = u₁ x₁ * u₂ x₂ := fun _ _ ↦ by
    simp [u₁, u₂, TauCeti.uniformProb_apply, Fintype.card_prod, Nat.cast_mul]; ring
  have hterm : ∀ x₁ : G₁, ∀ x₂ : G₂,
      |abelianWalkLaw (prodWalkDist θ₁ θ₂ μ₁ μ₂) t (x₁, x₂) -
        TauCeti.uniformProb (G₁ × G₂) (x₁, x₂)| ≤
      |p₁ x₁ - u₁ x₁| * p₂ x₂ + u₁ x₁ * |p₂ x₂ - u₂ x₂| := fun x₁ x₂ ↦ by
    rw [abelianWalkLaw_prodWalkDist hθ μ₁ μ₂ t x₁ x₂, hprod_u]
    calc |p₁ x₁ * p₂ x₂ - u₁ x₁ * u₂ x₂|
        = |(p₁ x₁ - u₁ x₁) * p₂ x₂ + u₁ x₁ * (p₂ x₂ - u₂ x₂)| := by ring_nf
      _ ≤ |(p₁ x₁ - u₁ x₁) * p₂ x₂| + |u₁ x₁ * (p₂ x₂ - u₂ x₂)| := abs_add_le _ _
      _ = |p₁ x₁ - u₁ x₁| * p₂ x₂ + u₁ x₁ * |p₂ x₂ - u₂ x₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hp₂.nonneg x₂),
            abs_of_nonneg (TauCeti.isProbDist_uniformProb.nonneg x₁)]
  have hsum : ∑ x₁ : G₁, ∑ x₂ : G₂,
      |abelianWalkLaw (prodWalkDist θ₁ θ₂ μ₁ μ₂) t (x₁, x₂) -
        TauCeti.uniformProb (G₁ × G₂) (x₁, x₂)| ≤
      (∑ x₁ : G₁, |p₁ x₁ - u₁ x₁|) + ∑ x₂ : G₂, |p₂ x₂ - u₂ x₂| := by
    calc ∑ x₁ : G₁, ∑ x₂ : G₂,
          |abelianWalkLaw (prodWalkDist θ₁ θ₂ μ₁ μ₂) t (x₁, x₂) -
            TauCeti.uniformProb (G₁ × G₂) (x₁, x₂)|
        ≤ ∑ x₁ : G₁, ∑ x₂ : G₂, (|p₁ x₁ - u₁ x₁| * p₂ x₂ + u₁ x₁ * |p₂ x₂ - u₂ x₂|) :=
          Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ hterm x₁ x₂
      _ = (∑ x₁ : G₁, ∑ x₂ : G₂, |p₁ x₁ - u₁ x₁| * p₂ x₂) +
            ∑ x₁ : G₁, ∑ x₂ : G₂, u₁ x₁ * |p₂ x₂ - u₂ x₂| := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ x₁ : G₁, |p₁ x₁ - u₁ x₁|) + ∑ x₂ : G₂, |p₂ x₂ - u₂ x₂| := by
          simp_rw [← Finset.mul_sum, hp₂_sum, mul_one]
          congr 1
          simp_rw [← Finset.sum_mul, hu₁_sum, one_mul]
  linarith

/-- Product total-variation lower bound (second coordinate): `d₂(θ₂ t) ≤ d(t)`. -/
theorem abelianWalkDist_le_prodWalkDist_right {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ + θ₂ = 1)
    {μ₁ : G₁ → ℝ} {μ₂ : G₂ → ℝ} (hμ₁ : IsProbDist μ₁) {t : ℝ} (ht : 0 ≤ t) :
    abelianWalkDist μ₂ (θ₂ * t) ≤ abelianWalkDist (prodWalkDist θ₁ θ₂ μ₁ μ₂) t := by
  rw [abelianWalkDist_def, abelianWalkDist_def]
  simp only [tvDistVec_def, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  let p₁ := abelianWalkLaw μ₁ (θ₁ * t)
  let p₂ := abelianWalkLaw μ₂ (θ₂ * t)
  let u₁ := TauCeti.uniformProb G₁
  let u₂ := TauCeti.uniformProb G₂
  have hp₁ : IsProbDist p₁ := isProbDist_abelianWalkLaw hμ₁ (mul_nonneg hθ₁ ht)
  have hprod_u : ∀ x₁ x₂, TauCeti.uniformProb (G₁ × G₂) (x₁, x₂) = u₁ x₁ * u₂ x₂ := fun _ _ ↦ by
    simp [u₁, u₂, TauCeti.uniformProb_apply, Fintype.card_prod, Nat.cast_mul]; ring
  have hle : ∀ x₂ : G₂, |p₂ x₂ - u₂ x₂| ≤
      ∑ x₁ : G₁, |abelianWalkLaw (prodWalkDist θ₁ θ₂ μ₁ μ₂) t (x₁, x₂) -
        TauCeti.uniformProb (G₁ × G₂) (x₁, x₂)| := fun x₂ ↦ by
    have heq : p₂ x₂ - u₂ x₂ = ∑ x₁ : G₁, (p₁ x₁ * p₂ x₂ - u₁ x₁ * u₂ x₂) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp₁.sum_eq_one,
        TauCeti.isProbDist_uniformProb.sum_eq_one, one_mul, one_mul]
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [abelianWalkLaw_prodWalkDist hθ μ₁ μ₂ t x₁ x₂, hprod_u]
  have hsum := Finset.sum_le_sum fun x₂ (_ : x₂ ∈ Finset.univ) ↦ hle x₂
  linarith

theorem abelianWalkMixTime_prodWalkDist_ge_right {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hθ : θ₁ + θ₂ = 1) {μ₁ : G₁ → ℝ} {μ₂ : G₂ → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂)
    (hirr₁ : IsIrreducibleAbelianWalk μ₁) (hirr₂ : IsIrreducibleAbelianWalk μ₂)
    {ε : ℝ} (hε : 0 < ε) :
    abelianWalkMixTime μ₂ ε / θ₂ ≤
      abelianWalkMixTime (prodWalkDist θ₁ θ₂ μ₁ μ₂) ε := by
  have hex : ∃ t ≥ 0, abelianWalkDist (prodWalkDist θ₁ θ₂ μ₁ μ₂) t ≤ ε := by
    obtain ⟨t₁, ht₁, hd₁⟩ := exists_abelianWalkDist_le hμ₁ hirr₁ (half_pos hε)
    obtain ⟨t₂, ht₂, hd₂⟩ := exists_abelianWalkDist_le hμ₂ hirr₂ (half_pos hε)
    have hmax_nn : 0 ≤ max (t₁ / θ₁) (t₂ / θ₂) := le_max_of_le_left (div_nonneg ht₁ hθ₁.le)
    refine ⟨max (t₁ / θ₁) (t₂ / θ₂), hmax_nn, ?_⟩
    refine (abelianWalkDist_prodWalkDist_le hθ₂.le hθ hμ₂ hmax_nn).trans ?_
    have h1 : abelianWalkDist μ₁ (θ₁ * max (t₁ / θ₁) (t₂ / θ₂)) ≤ ε / 2 :=
      (abelianWalkDist_antitone hμ₁
        (by nlinarith [(div_le_iff₀ hθ₁).mp (le_max_left (t₁ / θ₁) (t₂ / θ₂))])).trans hd₁
    have h2 : abelianWalkDist μ₂ (θ₂ * max (t₁ / θ₁) (t₂ / θ₂)) ≤ ε / 2 :=
      (abelianWalkDist_antitone hμ₂
        (by nlinarith [(div_le_iff₀ hθ₂).mp (le_max_right (t₁ / θ₁) (t₂ / θ₂))])).trans hd₂
    linarith
  rw [abelianWalkMixTime_def]
  refine le_csInf hex ?_
  rintro t ⟨ht, hdt⟩
  have hd₂ : abelianWalkDist μ₂ (θ₂ * t) ≤ ε :=
    (abelianWalkDist_le_prodWalkDist_right hθ₁.le hθ hμ₁ ht).trans hdt
  exact (div_le_iff₀ hθ₂).mpr
    (by rw [mul_comm]; exact abelianWalkMixTime_le_of_le (mul_nonneg hθ₂.le ht) hd₂)

theorem abelianWalkStdMixTime_prodWalkDist_le {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hθ : θ₁ + θ₂ = 1) {μ₁ : G₁ → ℝ} {μ₂ : G₂ → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂)
    (hirr₁ : IsIrreducibleAbelianWalk μ₁) (hirr₂ : IsIrreducibleAbelianWalk μ₂) :
    abelianWalkStdMixTime (prodWalkDist θ₁ θ₂ μ₁ μ₂) ≤
      3 * (abelianWalkStdMixTime μ₁ / θ₁ + abelianWalkStdMixTime μ₂ / θ₂) := by
  let ε : ℝ := 1 / (2 * Real.exp 1)
  have hhalf_pos : 0 < ε / 2 := by positivity
  have hhalf_lt : ε / 2 < 1 := by
    have : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    dsimp [ε]; rw [div_div, div_lt_one (by positivity)]; linarith
  let s₁ := abelianWalkMixTime μ₁ (ε / 2)
  let s₂ := abelianWalkMixTime μ₂ (ε / 2)
  have hs₁_nn : 0 ≤ s₁ := abelianWalkMixTime_nonneg _ _
  have hs₂_nn : 0 ≤ s₂ := abelianWalkMixTime_nonneg _ _
  have hd₁ : abelianWalkDist μ₁ s₁ ≤ ε / 2 :=
    abelianWalkDist_abelianWalkMixTime_le hμ₁ hirr₁ hhalf_pos
  have hd₂ : abelianWalkDist μ₂ s₂ ≤ ε / 2 :=
    abelianWalkDist_abelianWalkMixTime_le hμ₂ hirr₂ hhalf_pos
  have hlog_le : Real.log (1 / (ε / 2)) ≤ 3 := by
    have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have harg : 1 / (ε / 2) = 4 * Real.exp 1 := by dsimp [ε]; field_simp; norm_num
    rw [harg, ← Real.log_exp 3]
    refine Real.log_le_log (by positivity) ?_
    have h16 : (16 : ℝ) < Real.exp 3 := by
      have hexp3 : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      linarith [show (16 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
    linarith
  have hnat : Nat.ceil (Real.log (1 / (ε / 2))) ≤ 3 := Nat.ceil_le.mpr (by exact_mod_cast hlog_le)
  have hs₁_le : s₁ ≤ 3 * abelianWalkStdMixTime μ₁ :=
    (abelianWalkMixTime_le_ceil_log_mul_stdMixTime hμ₁ hirr₁ hhalf_pos hhalf_lt).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (abelianWalkMixTime_nonneg _ _))
  have hs₂_le : s₂ ≤ 3 * abelianWalkStdMixTime μ₂ :=
    (abelianWalkMixTime_le_ceil_log_mul_stdMixTime hμ₂ hirr₂ hhalf_pos hhalf_lt).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (abelianWalkMixTime_nonneg _ _))
  let t := max (s₁ / θ₁) (s₂ / θ₂)
  have ht_nn : 0 ≤ t := le_max_of_le_left (div_nonneg hs₁_nn hθ₁.le)
  have hdt : abelianWalkDist (prodWalkDist θ₁ θ₂ μ₁ μ₂) t ≤ ε := by
    refine (abelianWalkDist_prodWalkDist_le hθ₂.le hθ hμ₂ ht_nn).trans ?_
    have h1 : abelianWalkDist μ₁ (θ₁ * t) ≤ ε / 2 :=
      (abelianWalkDist_antitone hμ₁
        (by nlinarith [(div_le_iff₀ hθ₁).mp (le_max_left (s₁ / θ₁) (s₂ / θ₂))])).trans hd₁
    have h2 : abelianWalkDist μ₂ (θ₂ * t) ≤ ε / 2 :=
      (abelianWalkDist_antitone hμ₂
        (by nlinarith [(div_le_iff₀ hθ₂).mp (le_max_right (s₁ / θ₁) (s₂ / θ₂))])).trans hd₂
    linarith
  rw [abelianWalkStdMixTime_def]
  refine (abelianWalkMixTime_le_of_le ht_nn hdt).trans ?_
  have ht_le : t ≤ s₁ / θ₁ + s₂ / θ₂ :=
    max_le (le_add_of_nonneg_right (div_nonneg hs₂_nn hθ₂.le))
      (le_add_of_nonneg_left (div_nonneg hs₁_nn hθ₁.le))
  have hsum : s₁ / θ₁ + s₂ / θ₂ ≤
      3 * (abelianWalkStdMixTime μ₁ / θ₁ + abelianWalkStdMixTime μ₂ / θ₂) := by
    have h1 : s₁ / θ₁ ≤ (3 * abelianWalkStdMixTime μ₁) / θ₁ :=
      div_le_div_of_nonneg_right hs₁_le hθ₁.le
    have h2 : s₂ / θ₂ ≤ (3 * abelianWalkStdMixTime μ₂) / θ₂ :=
      div_le_div_of_nonneg_right hs₂_le hθ₂.le
    linarith [show (3 * abelianWalkStdMixTime μ₁) / θ₁ + (3 * abelianWalkStdMixTime μ₂) / θ₂ =
      3 * (abelianWalkStdMixTime μ₁ / θ₁ + abelianWalkStdMixTime μ₂ / θ₂) by ring]
  exact ht_le.trans hsum

private lemma abelianVar_eq_inv_card_sum_sq_sub_mean {G : Type*} [AddCommGroup G]
    [Fintype G] [Nonempty G] (f : G → ℝ) :
    abelianVar f =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x - (Fintype.card G : ℝ)⁻¹ * ∑ y : G, f y) ^ 2 := by
  let N : ℝ := Fintype.card G
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let m : ℝ := N⁻¹ * ∑ y : G, f y
  have hm_sum : ∑ x : G, (f x - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [m, N]; field_simp [hN]; ring
  rw [← abelianVar_sub_const f m]
  exact abelianVar_eq_sum_sq_of_sum_eq_zero hm_sum

private lemma abelianVar_pos_of_ne {G : Type*} [AddCommGroup G] [Fintype G]
    [Nonempty G] {f : G → ℝ} {a b : G} (h : f a ≠ f b) : 0 < abelianVar f := by
  classical
  rw [abelianVar_eq_inv_card_sum_sq_sub_mean]
  let m : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ y : G, f y
  have hne : a ≠ b := fun hab ↦ h (hab ▸ rfl)
  have h2 : (f a - m) ^ 2 + (f b - m) ^ 2 ≤ ∑ x : G, (f x - m) ^ 2 := by
    have hsum_pair : ∑ x ∈ ({a, b} : Finset G), (f x - m) ^ 2 = (f a - m) ^ 2 + (f b - m) ^ 2 :=
      Finset.sum_pair hne
    rw [← hsum_pair]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hpos2 : 0 < (f a - m) ^ 2 + (f b - m) ^ 2 := by
    by_contra hle; push Not at hle
    have h1 : f a - m = 0 := by nlinarith [sq_nonneg (f a - m), sq_nonneg (f b - m)]
    have h2' : f b - m = 0 := by nlinarith [sq_nonneg (f a - m), sq_nonneg (f b - m)]
    exact h (by linarith)
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  exact mul_pos (inv_pos.mpr hcard) (lt_of_lt_of_le hpos2 h2)

omit [DecidableEq G₁] in
theorem isIrreducibleAbelianWalk_of_spectralGap_pos {μ₁ : G₁ → ℝ} (hμ₁ : IsProbDist μ₁)
    (hgap : 0 < abelianWalkSpectralGap μ₁) : IsIrreducibleAbelianWalk μ₁ := by
  classical
  rw [isIrreducibleAbelianWalk_iff]
  by_contra hne
  let H := AddSubgroup.closure {s : G₁ | 0 < μ₁ s}
  have hex : ∃ y : G₁, y ∉ H := by
    by_contra hno; push Not at hno
    exact hne (eq_top_iff.mpr fun y _ ↦ hno y)
  obtain ⟨y, hy⟩ := hex
  let f : G₁ → ℝ := fun x ↦ if x ∈ H then 1 else 0
  have hf_pos : 0 < abelianVar f := by
    refine abelianVar_pos_of_ne (a := (0 : G₁)) (b := y) ?_
    have h0 : (0 : G₁) ∈ H := H.zero_mem
    simp [f, h0, hy]
  have hdir0 : abelianDirichlet μ₁ f = 0 := by
    rw [abelianDirichlet_def]
    have hsum0 : ∑ x : G₁, ∑ s : G₁, μ₁ s * (f (x + s) - f x) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hs : μ₁ s = 0
      · simp [hs]
      · have hs_supp : s ∈ H :=
          AddSubgroup.subset_closure (lt_of_le_of_ne (hμ₁.nonneg s) (Ne.symm hs))
        have heq : (x + s ∈ H) ↔ (x ∈ H) :=
          ⟨fun h ↦ by simpa using H.sub_mem h hs_supp, fun h ↦ H.add_mem h hs_supp⟩
        simp [f, heq]
    rw [hsum0, mul_zero]
  have hle := abelianWalkSpectralGap_mul_abelianVar_le hμ₁ f
  rw [hdir0] at hle
  linarith [mul_pos hgap hf_pos]

/-- Exact spectral-gap tensorization for `prodWalkDist`:
`gap(μ) = min (θ₁ * gap(μ₁)) (θ₂ * gap(μ₂))`. -/
theorem abelianWalkSpectralGap_prodWalkDist_eq [Nontrivial G₁] [Nontrivial G₂]
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ : θ₁ + θ₂ = 1)
    {μ₁ : G₁ → ℝ} {μ₂ : G₂ → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂) :
    abelianWalkSpectralGap (prodWalkDist θ₁ θ₂ μ₁ μ₂) =
      min (θ₁ * abelianWalkSpectralGap μ₁) (θ₂ * abelianWalkSpectralGap μ₂) := by
  classical
  let μ := prodWalkDist θ₁ θ₂ μ₁ μ₂
  have hμ : IsProbDist μ := isProbDist_prodWalkDist hθ₁ hθ₂ hθ hμ₁ hμ₂
  have hN₁ : (Fintype.card G₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN₂ : (Fintype.card G₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN₂_pos : (0 : ℝ) < Fintype.card G₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hdir_decomp : ∀ f : G₁ × G₂ → ℝ,
      abelianDirichlet μ f =
        θ₁ * ((Fintype.card G₂ : ℝ)⁻¹ *
          ∑ x₂ : G₂, abelianDirichlet μ₁ (fun x₁ ↦ f (x₁, x₂))) +
        θ₂ * ((Fintype.card G₁ : ℝ)⁻¹ *
          ∑ x₁ : G₁, abelianDirichlet μ₂ (fun x₂ ↦ f (x₁, x₂))) := fun f ↦ by
    rw [abelianDirichlet_def, Fintype.sum_prod_type]
    have hinner : ∀ x₁ : G₁, ∀ x₂ : G₂,
        ∑ s : G₁ × G₂, μ s * (f ((x₁, x₂) + s) - f (x₁, x₂)) ^ 2 =
          θ₁ * ∑ s₁ : G₁, μ₁ s₁ * (f (x₁ + s₁, x₂) - f (x₁, x₂)) ^ 2 +
          θ₂ * ∑ s₂ : G₂, μ₂ s₂ * (f (x₁, x₂ + s₂) - f (x₁, x₂)) ^ 2 := fun x₁ x₂ ↦ by
      rw [Fintype.sum_prod_type]
      simp only [μ, prodWalkDist, add_mul, Finset.sum_add_distrib, Prod.mk_add_mk]
      have hA : ∑ s₁ : G₁, ∑ s₂ : G₂, θ₁ * (μ₁ s₁ * (if s₂ = (0 : G₂) then 1 else 0)) *
          (f (x₁ + s₁, x₂ + s₂) - f (x₁, x₂)) ^ 2 =
          θ₁ * ∑ s₁ : G₁, μ₁ s₁ * (f (x₁ + s₁, x₂) - f (x₁, x₂)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        refine (Finset.sum_eq_single (0 : G₂) ?_ (by simp)).trans (by simp; ring)
        intro s₂ _ hs₂; simp [hs₂]
      have hB : ∑ s₁ : G₁, ∑ s₂ : G₂, θ₂ * ((if s₁ = (0 : G₁) then 1 else 0) * μ₂ s₂) *
          (f (x₁ + s₁, x₂ + s₂) - f (x₁, x₂)) ^ 2 =
          θ₂ * ∑ s₂ : G₂, μ₂ s₂ * (f (x₁, x₂ + s₂) - f (x₁, x₂)) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        refine (Finset.sum_eq_single (0 : G₁) ?_ (by simp)).trans (by simp; ring)
        intro s₁ _ hs₁; simp [hs₁]
      rw [hA, hB]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, abelianDirichlet_def,
      Fintype.card_prod, Nat.cast_mul]
    have hsw : ∑ x₁ : G₁, ∑ x₂ : G₂, ∑ s₁ : G₁, μ₁ s₁ * (f (x₁ + s₁, x₂) - f (x₁, x₂)) ^ 2 =
        ∑ x₂ : G₂, ∑ x₁ : G₁, ∑ s₁ : G₁, μ₁ s₁ * (f (x₁ + s₁, x₂) - f (x₁, x₂)) ^ 2 :=
      Finset.sum_comm
    rw [hsw]
    simp_rw [← Finset.mul_sum]
    field_simp [hN₁, hN₂]
  have hle : min (θ₁ * abelianWalkSpectralGap μ₁) (θ₂ * abelianWalkSpectralGap μ₂) ≤
      abelianWalkSpectralGap μ := by
    have _instNt : Nontrivial (G₁ × G₂) := inferInstance
    obtain ⟨a, b, hab⟩ := exists_pair_ne (G₁ × G₂)
    let f₀ : G₁ × G₂ → ℝ := fun p ↦ if p = a then 1 else 0
    have hf₀_pos : 0 < abelianVar f₀ :=
      abelianVar_pos_of_ne (a := a) (b := b) (by simp [f₀, hab.symm])
    rw [abelianWalkSpectralGap_def μ, ite_eq_left ⟨f₀, hf₀_pos⟩]
    refine le_csInf ⟨_, ⟨f₀, hf₀_pos, rfl⟩⟩ ?_
    rintro _ ⟨f, hf_pos, rfl⟩
    refine (le_div_iff₀ hf_pos).mpr ?_
    let m : G₂ → ℝ := fun x₂ ↦ (Fintype.card G₁ : ℝ)⁻¹ * ∑ x₁ : G₁, f (x₁, x₂)
    let M : ℝ := (Fintype.card G₂ : ℝ)⁻¹ * ∑ x₂ : G₂, m x₂
    have hM_eq : M = (Fintype.card (G₁ × G₂) : ℝ)⁻¹ * ∑ p : G₁ × G₂, f p := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.card_prod, Nat.cast_mul]
      dsimp [M, m]; simp_rw [← Finset.mul_sum]; ring
    have hvar_decomp : abelianVar f =
        (Fintype.card G₂ : ℝ)⁻¹ * ∑ x₂ : G₂, abelianVar (fun x₁ ↦ f (x₁, x₂)) +
        abelianVar m := by
      rw [abelianVar_eq_inv_card_sum_sq_sub_mean f, ← hM_eq,
        abelianVar_eq_inv_card_sum_sq_sub_mean m]
      have hinner : ∀ x₂ : G₂, ∑ x₁ : G₁, (f (x₁, x₂) - M) ^ 2 =
          ∑ x₁ : G₁, (f (x₁, x₂) - m x₂) ^ 2 + (Fintype.card G₁ : ℝ) * (m x₂ - M) ^ 2 := by
        intro x₂
        have hzero : ∑ x₁ : G₁, (f (x₁, x₂) - m x₂) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp [m]; field_simp [hN₁]; ring
        have heq : ∀ x₁ : G₁, (f (x₁, x₂) - M) ^ 2 =
            (f (x₁, x₂) - m x₂) ^ 2 + (m x₂ - M) ^ 2 + 2 * (m x₂ - M) * (f (x₁, x₂) - m x₂) :=
          fun x₁ ↦ by ring
        simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.card_prod, Nat.cast_mul]
      simp_rw [hinner, Finset.sum_add_distrib, abelianVar_eq_inv_card_sum_sq_sub_mean]
      dsimp [m, M]; simp_rw [← Finset.mul_sum]
      field_simp [hN₁, hN₂]
    have hdir_m_le : abelianDirichlet μ₂ m ≤
        (Fintype.card G₁ : ℝ)⁻¹ * ∑ x₁ : G₁, abelianDirichlet μ₂ (fun x₂ ↦ f (x₁, x₂)) := by
      simp_rw [abelianDirichlet_def]
      have hpt : ∀ x₂ s₂ : G₂, (m (x₂ + s₂) - m x₂) ^ 2 ≤
          (Fintype.card G₁ : ℝ)⁻¹ * ∑ x₁ : G₁, (f (x₁, x₂ + s₂) - f (x₁, x₂)) ^ 2 := by
        intro x₂ s₂
        have hcs : (∑ x₁ : G₁, (f (x₁, x₂ + s₂) - f (x₁, x₂))) ^ 2 ≤
            (Fintype.card G₁ : ℝ) * ∑ x₁ : G₁, (f (x₁, x₂ + s₂) - f (x₁, x₂)) ^ 2 := by
          let g : G₁ → ℝ := fun x₁ ↦ f (x₁, x₂ + s₂) - f (x₁, x₂)
          have hsq_nn : 0 ≤ ∑ a : G₁, ∑ b : G₁, (g a - g b) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hid : ∑ a : G₁, ∑ b : G₁, (g a - g b) ^ 2 =
              2 * (Fintype.card G₁ : ℝ) * ∑ a : G₁, g a ^ 2 - 2 * (∑ a : G₁, g a) ^ 2 := by
            have hexp : ∀ a b : G₁, (g a - g b) ^ 2 = g a ^ 2 + g b ^ 2 - 2 * (g a * g b) :=
              fun _ _ ↦ by ring
            simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
          linarith
        have hm_diff : m (x₂ + s₂) - m x₂ =
            (Fintype.card G₁ : ℝ)⁻¹ * ∑ x₁ : G₁, (f (x₁, x₂ + s₂) - f (x₁, x₂)) := by
          dsimp [m]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        rw [hm_diff, mul_pow]
        have hmul :=
          mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ ((Fintype.card G₁ : ℝ)⁻¹) ^ 2)
        refine hmul.trans_eq ?_
        field_simp [hN₁]
      have hsum_le : ∑ x₂ : G₂, ∑ s₂ : G₂, μ₂ s₂ * (m (x₂ + s₂) - m x₂) ^ 2 ≤
          (Fintype.card G₁ : ℝ)⁻¹ *
            ∑ x₁ : G₁, ∑ x₂ : G₂, ∑ s₂ : G₂, μ₂ s₂ * (f (x₁, x₂ + s₂) - f (x₁, x₂)) ^ 2 := by
        calc ∑ x₂ : G₂, ∑ s₂ : G₂, μ₂ s₂ * (m (x₂ + s₂) - m x₂) ^ 2
            ≤ ∑ x₂ : G₂, ∑ s₂ : G₂, μ₂ s₂ *
                ((Fintype.card G₁ : ℝ)⁻¹ * ∑ x₁ : G₁, (f (x₁, x₂ + s₂) - f (x₁, x₂)) ^ 2) :=
              Finset.sum_le_sum fun x₂ _ ↦ Finset.sum_le_sum fun s₂ _ ↦
                mul_le_mul_of_nonneg_left (hpt x₂ s₂) (hμ₂.nonneg s₂)
          _ = ∑ x₂ : G₂, ∑ s₂ : G₂, ∑ x₁ : G₁,
                (Fintype.card G₁ : ℝ)⁻¹ * (μ₂ s₂ * (f (x₁, x₂ + s₂) - f (x₁, x₂)) ^ 2) := by
              refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun x₁ _ ↦ by ring
          _ = ∑ x₂ : G₂, ∑ x₁ : G₁, ∑ s₂ : G₂,
                (Fintype.card G₁ : ℝ)⁻¹ * (μ₂ s₂ * (f (x₁, x₂ + s₂) - f (x₁, x₂)) ^ 2) :=
              Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_comm
          _ = ∑ x₁ : G₁, ∑ x₂ : G₂, ∑ s₂ : G₂,
                (Fintype.card G₁ : ℝ)⁻¹ * (μ₂ s₂ * (f (x₁, x₂ + s₂) - f (x₁, x₂)) ^ 2) :=
              Finset.sum_comm
          _ = (Fintype.card G₁ : ℝ)⁻¹ *
                ∑ x₁ : G₁, ∑ x₂ : G₂, ∑ s₂ : G₂, μ₂ s₂ * (f (x₁, x₂ + s₂) - f (x₁, x₂)) ^ 2 := by
              simp_rw [← Finset.mul_sum]
      calc (1 / 2 : ℝ) * (Fintype.card G₂ : ℝ)⁻¹ *
            ∑ x₂ : G₂, ∑ s₂ : G₂, μ₂ s₂ * (m (x₂ + s₂) - m x₂) ^ 2
          ≤ (1 / 2 : ℝ) * (Fintype.card G₂ : ℝ)⁻¹ *
              ((Fintype.card G₁ : ℝ)⁻¹ *
                ∑ x₁ : G₁, ∑ x₂ : G₂, ∑ s₂ : G₂, μ₂ s₂ * (f (x₁, x₂ + s₂) - f (x₁, x₂)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (Fintype.card G₁ : ℝ)⁻¹ *
              ∑ x₁ : G₁, (1 / 2 : ℝ) * (Fintype.card G₂ : ℝ)⁻¹ *
                ∑ x₂ : G₂, ∑ s₂ : G₂, μ₂ s₂ * (f (x₁, x₂ + s₂) - f (x₁, x₂)) ^ 2 := by
            simp_rw [← Finset.mul_sum]; ring
    have hgap₁ : θ₁ * abelianWalkSpectralGap μ₁ *
        ((Fintype.card G₂ : ℝ)⁻¹ * ∑ x₂ : G₂, abelianVar (fun x₁ ↦ f (x₁, x₂))) ≤
        θ₁ * ((Fintype.card G₂ : ℝ)⁻¹ * ∑ x₂ : G₂, abelianDirichlet μ₁ (fun x₁ ↦ f (x₁, x₂))) := by
      have hs : abelianWalkSpectralGap μ₁ * ∑ x₂ : G₂, abelianVar (fun x₁ ↦ f (x₁, x₂)) ≤
          ∑ x₂ : G₂, abelianDirichlet μ₁ (fun x₁ ↦ f (x₁, x₂)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x₂ _ ↦ abelianWalkSpectralGap_mul_abelianVar_le hμ₁ _
      nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hθ₁ (inv_nonneg.mpr hN₂_pos.le))]
    have hgap₂ : θ₂ * abelianWalkSpectralGap μ₂ * abelianVar m ≤
        θ₂ * ((Fintype.card G₁ : ℝ)⁻¹ * ∑ x₁ : G₁, abelianDirichlet μ₂ (fun x₂ ↦ f (x₁, x₂))) := by
      have hs := (abelianWalkSpectralGap_mul_abelianVar_le hμ₂ m).trans hdir_m_le
      exact (mul_le_mul_of_nonneg_left hs hθ₂).trans_eq' (by ring)
    have hvar₁_nn : 0 ≤ (Fintype.card G₂ : ℝ)⁻¹ * ∑ x₂ : G₂, abelianVar (fun x₁ ↦ f (x₁, x₂)) :=
      mul_nonneg (inv_nonneg.mpr hN₂_pos.le) (Finset.sum_nonneg fun _ _ ↦ abelianVar_nonneg _)
    have hvar₂_nn : 0 ≤ abelianVar m := abelianVar_nonneg m
    rw [hvar_decomp, hdir_decomp]
    nlinarith [min_le_left (θ₁ * abelianWalkSpectralGap μ₁) (θ₂ * abelianWalkSpectralGap μ₂),
      min_le_right (θ₁ * abelianWalkSpectralGap μ₁) (θ₂ * abelianWalkSpectralGap μ₂)]
  have hge_left : abelianWalkSpectralGap μ ≤ θ₁ * abelianWalkSpectralGap μ₁ := by
    by_cases hθ₁0 : θ₁ = 0
    · obtain ⟨a₁, b₁, hab₁⟩ := exists_pair_ne G₁
      let f : G₁ × G₂ → ℝ := fun p ↦ if p.1 = a₁ then 1 else 0
      have hf_pos : 0 < abelianVar f :=
        abelianVar_pos_of_ne (a := (a₁, 0)) (b := (b₁, 0)) (by simp [f, hab₁.symm])
      have hdir0 : abelianDirichlet μ f = 0 := by
        rw [hdir_decomp f, hθ₁0, zero_mul, zero_add]
        have h0 :
            ∑ x₁ : G₁, abelianDirichlet μ₂ (fun _ : G₂ ↦ if x₁ = a₁ then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun x₁ _ ↦ by simp [abelianDirichlet_def]
        rw [h0, mul_zero, mul_zero]
      have hle_f := abelianWalkSpectralGap_mul_abelianVar_le hμ f
      rw [hdir0] at hle_f
      have h0 : abelianWalkSpectralGap μ ≤ 0 := by
        nlinarith [abelianWalkSpectralGap_nonneg hμ, hf_pos]
      rw [hθ₁0, zero_mul]; exact h0
    · have hθ₁_pos : 0 < θ₁ := lt_of_le_of_ne hθ₁ (Ne.symm hθ₁0)
      obtain ⟨a₁, b₁, hab₁⟩ := exists_pair_ne G₁
      have hex₁ : ∃ f₁ : G₁ → ℝ, 0 < abelianVar f₁ :=
        ⟨fun x ↦ if x = a₁ then 1 else 0,
          abelianVar_pos_of_ne (a := a₁) (b := b₁) (by simp [hab₁.symm])⟩
      have hdiv_le : abelianWalkSpectralGap μ / θ₁ ≤ abelianWalkSpectralGap μ₁ := by
        rw [abelianWalkSpectralGap_def μ₁, ite_eq_left hex₁]
        refine le_csInf ⟨_, ⟨hex₁.choose, hex₁.choose_spec, rfl⟩⟩ ?_
        rintro _ ⟨f₁, hf₁, rfl⟩
        let f : G₁ × G₂ → ℝ := fun p ↦ f₁ p.1
        have hvar_eq : abelianVar f = abelianVar f₁ := by
          rw [abelianVar_eq_inv_card_sum_sq_sub_mean, abelianVar_eq_inv_card_sum_sq_sub_mean]
          have hsum : ∑ p : G₁ × G₂, f₁ p.1 = (Fintype.card G₂ : ℝ) * ∑ x₁ : G₁, f₁ x₁ := by
            rw [Fintype.sum_prod_type]
            simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [← Finset.mul_sum]
          dsimp [f]
          rw [hsum, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          field_simp [hN₁, hN₂]
        have hdir_eq : abelianDirichlet μ f = θ₁ * abelianDirichlet μ₁ f₁ := by
          rw [hdir_decomp f]
          have h0 : ∑ x₁ : G₁, abelianDirichlet μ₂ (fun _ : G₂ ↦ f₁ x₁) = 0 :=
            Finset.sum_eq_zero fun x₁ _ ↦ by simp [abelianDirichlet_def]
          rw [h0, mul_zero, mul_zero, add_zero]
          simp only [f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hN₂]
        have hle_f := abelianWalkSpectralGap_mul_abelianVar_le hμ f
        rw [hvar_eq, hdir_eq] at hle_f
        rw [div_le_div_iff₀ hθ₁_pos hf₁]
        exact hle_f.trans_eq (by ring)
      exact (div_le_iff₀ hθ₁_pos).mp hdiv_le |>.trans_eq (mul_comm _ _)
  have hge_right : abelianWalkSpectralGap μ ≤ θ₂ * abelianWalkSpectralGap μ₂ := by
    by_cases hθ₂0 : θ₂ = 0
    · obtain ⟨a₂, b₂, hab₂⟩ := exists_pair_ne G₂
      let f : G₁ × G₂ → ℝ := fun p ↦ if p.2 = a₂ then 1 else 0
      have hf_pos : 0 < abelianVar f :=
        abelianVar_pos_of_ne (a := (0, a₂)) (b := (0, b₂)) (by simp [f, hab₂.symm])
      have hdir0 : abelianDirichlet μ f = 0 := by
        rw [hdir_decomp f, hθ₂0, zero_mul, add_zero]
        have h0 :
            ∑ x₂ : G₂, abelianDirichlet μ₁ (fun _ : G₁ ↦ if x₂ = a₂ then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun x₂ _ ↦ by simp [abelianDirichlet_def]
        rw [h0, mul_zero, mul_zero]
      have hle_f := abelianWalkSpectralGap_mul_abelianVar_le hμ f
      rw [hdir0] at hle_f
      have h0 : abelianWalkSpectralGap μ ≤ 0 := by
        nlinarith [abelianWalkSpectralGap_nonneg hμ, hf_pos]
      rw [hθ₂0, zero_mul]; exact h0
    · have hθ₂_pos : 0 < θ₂ := lt_of_le_of_ne hθ₂ (Ne.symm hθ₂0)
      obtain ⟨a₂, b₂, hab₂⟩ := exists_pair_ne G₂
      have hex₂ : ∃ f₂ : G₂ → ℝ, 0 < abelianVar f₂ :=
        ⟨fun y ↦ if y = a₂ then 1 else 0,
          abelianVar_pos_of_ne (a := a₂) (b := b₂) (by simp [hab₂.symm])⟩
      have hdiv_le : abelianWalkSpectralGap μ / θ₂ ≤ abelianWalkSpectralGap μ₂ := by
        rw [abelianWalkSpectralGap_def μ₂, ite_eq_left hex₂]
        refine le_csInf ⟨_, ⟨hex₂.choose, hex₂.choose_spec, rfl⟩⟩ ?_
        rintro _ ⟨f₂, hf₂, rfl⟩
        let f : G₁ × G₂ → ℝ := fun p ↦ f₂ p.2
        have hvar_eq : abelianVar f = abelianVar f₂ := by
          rw [abelianVar_eq_inv_card_sum_sq_sub_mean, abelianVar_eq_inv_card_sum_sq_sub_mean]
          have hsum : ∑ p : G₁ × G₂, f₂ p.2 = (Fintype.card G₁ : ℝ) * ∑ x₂ : G₂, f₂ x₂ := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [← Finset.mul_sum]
          dsimp [f]
          rw [hsum, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          field_simp [hN₁, hN₂]
        have hdir_eq : abelianDirichlet μ f = θ₂ * abelianDirichlet μ₂ f₂ := by
          rw [hdir_decomp f]
          have h0 : ∑ x₂ : G₂, abelianDirichlet μ₁ (fun _ : G₁ ↦ f₂ x₂) = 0 :=
            Finset.sum_eq_zero fun x₂ _ ↦ by simp [abelianDirichlet_def]
          rw [h0, mul_zero, mul_zero, zero_add]
          simp only [f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hN₁]
        have hle_f := abelianWalkSpectralGap_mul_abelianVar_le hμ f
        rw [hvar_eq, hdir_eq] at hle_f
        rw [div_le_div_iff₀ hθ₂_pos hf₂]
        exact hle_f.trans_eq (by ring)
      exact (div_le_iff₀ hθ₂_pos).mp hdiv_le |>.trans_eq (mul_comm _ _)
  exact le_antisymm (le_min hge_left hge_right) hle

end ProductCayleyWalk

end Papers.arxiv_2611_23180
