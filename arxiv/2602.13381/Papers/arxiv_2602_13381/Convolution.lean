/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Kostic, "Multidimensional
   vector-valued $Z$-transform and its applications", arXiv:2602.13381,
   https://arxiv.org/abs/2602.13381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13381.Defs

/-!
# Discrete Convolution Products and Convolution Theorems (`arXiv:2602.13381`)

This module formalizes the Cesàro convolution semigroup, discrete convolution specializations and
commutativity, the associativity counterexample and sharp triple-summable repair, the
multidimensional vector-valued $Z$-transform convolution theorem, partial-variable discrete
convolutions and their convolution theorem, and the $Z$-transform of generalized Weyl fractional
derivatives inside `namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise fwdDiff

section Helpers

private lemma seminorm_tsum_smul_mul_le {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] (p : Seminorm ℂ X) (hp : Continuous p) {a : ι → ℂ} {v : ι → X}
    (hvec : Summable fun i ↦ a i • v i) (hnorm : Summable fun i ↦ ‖a i‖ * p (v i)) {r : ℝ}
    (hr : 0 ≤ r) : p (∑' i, a i • v i) * r ≤ ∑' i, (‖a i‖ * p (v i)) * r :=
  have hle : p (∑' i, a i • v i) ≤ ∑' i, ‖a i‖ * p (v i) :=
    (le_of_tendsto (hp.continuousAt.tendsto.comp hvec.hasSum) <| Eventually.of_forall fun s ↦
      (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) s _).trans
        ((by simpa only [map_smul_eq_mul] using hnorm :
          Summable fun i ↦ p (a i • v i)).sum_le_tsum s fun _ _ ↦ apply_nonneg p _)).trans_eq
      (tsum_congr fun i ↦ map_smul_eq_mul p (a i) (v i))
  (mul_le_mul_of_nonneg_right hle hr).trans_eq tsum_mul_right.symm

private lemma complex_seminorm_summable {ι : Type*} (f : ι → ℂ) (w : ι → ℝ) :
    (∀ p : Seminorm ℂ ℂ, Continuous p → Summable fun i ↦ p (f i) * w i) ↔
      Summable fun i ↦ ‖f i‖ * w i :=
  ⟨fun h ↦ by simpa only [coe_normSeminorm] using h (normSeminorm ℂ ℂ) continuous_norm,
    fun hs p _ ↦ (hs.mul_right (p 1)).congr fun i ↦ by
      rw [show p (f i) = ‖f i‖ * p 1 by simpa [mul_one] using map_smul_eq_mul p (f i) 1]; ring⟩

private lemma summable_of_seminorm_mul {ι X : Type*} [Countable ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {c : ι → ℂ} {v : ι → X}
    (hc : ∀ p : Seminorm ℂ X, Continuous p → Summable fun i ↦ ‖c i‖ * p (v i)) :
    Summable fun i ↦ c i • v i :=
  LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ by
    simpa only [map_smul_eq_mul] using hc p hp

private lemma tsum_sigma_equiv {α β X : Type*} {γ : β → Type*} [Countable α]
    [∀ b, Countable (γ b)] [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
    [T2Space X] [SeqCompleteSpace X] (e : α ≃ Σ b : β, γ b) (F : α → X)
    (hF : ∀ p : Seminorm ℂ X, Continuous p → Summable fun q ↦ p (F q)) :
    ∑' q : α, F q = ∑' b : β, ∑' c : γ b, F (e.symm ⟨b, c⟩) :=
  (e.symm.tsum_eq F).symm.trans ((e.symm.summable_iff.2
    (LocallyConvex.summable_of_countable_of_continuous_seminorm hF)).tsum_sigma' fun b ↦
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦
      (e.symm.summable_iff.2 (hF p hp)).sigma_factor b)

private lemma sigma_subtype_ext {α β : Type*} {Q : α → Prop} (P : α → β → Prop) :
    ∀ {a₁ a₂ : {a // Q a}}, a₁.1 = a₂.1 → ∀ {b₁ : {b // P a₁.1 b}} {b₂ : {b // P a₂.1 b}},
      b₁.1 = b₂.1 → (⟨a₁, b₁⟩ : Σ a : {a // Q a}, {b // P a.1 b}) = ⟨a₂, b₂⟩
  | ⟨_, _⟩, ⟨_, _⟩, rfl, _, _, hb => congrArg (Sigma.mk _) (Subtype.ext hb)

private lemma fin1_val_eq {f g : Fin 1 → ℤ} (h : f 0 = g 0) : f = g :=
  funext fun i ↦ by rw [Subsingleton.elim i 0, h]

private lemma mvNormZPow_ne_zero_of_forall {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (k : Fin n → ℤ) : mvNormZPow z k ≠ 0 := by
  rw [mvNormZPow_def]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (norm_ne_zero_iff.2 (hz i))

private lemma hasDiscreteConvAt_complex_iff {n : ℕ} (D' D'' : Set (Fin n → ℤ))
    (a b : (Fin n → ℤ) → ℂ) (k : Fin n → ℤ) : HasDiscreteConvAt D' D'' a b k ↔
      Summable fun l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'} ↦ ‖a (k - l.1)‖ * ‖b l.1‖ := by
  simpa only [hasDiscreteConvAt_def, mul_comm] using complex_seminorm_summable
    (fun l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'} ↦ b l.1) (fun l ↦ ‖a (k - l.1)‖)

/-- Equivalence between vector-valued and scalar 1D $Z$-transform convergence for `ℂ`-valued
sequences. -/
theorem hasZTransform1DOn_complex_iff (D : Set ℤ) (Ω : Set ℂ) (a : ℤ → ℂ) :
    HasZTransform1DOn D Ω a ↔ HasScalarZTransform1DOn D Ω a := by
  rw [hasZTransform1DOn_def, hasScalarZTransform1DOn_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h z hz ↦ (complex_seminorm_summable _ _).1 (fun p hp ↦ h p hp z hz),
      fun h p hp z hz ↦ (complex_seminorm_summable _ _).2 (h z hz) p hp⟩

/-- Identification of the 1D scalar and vector-valued $Z$-transforms on `ℂ`. -/
theorem scalarZTransform1D_eq_zTransform1D (D : Set ℤ) (a : ℤ → ℂ) (z : ℂ) :
    scalarZTransform1D D a z = zTransform1D D a z := by
  simp [scalarZTransform1D_apply, zTransform1D_apply, smul_eq_mul, mul_comm]

private lemma sliceReplace_comp {n l : ℕ} (ι : Fin l ↪o Fin n) (k : Fin n → ℤ) (w : Fin l → ℤ) :
    sliceReplace ι k w ∘ ι = w := funext fun r ↦ sliceReplace_apply_mem ι k w r

private lemma sliceReplace_idem {n l : ℕ} (ι : Fin l ↪o Fin n) (u : Fin n → ℤ) (w : Fin l → ℤ) :
    sliceReplace ι (sliceReplace ι u w) (u ∘ ι) = u := by
  ext i; by_cases hi : i ∈ Set.range ι
  · obtain ⟨r, rfl⟩ := hi; exact sliceReplace_apply_mem _ _ _ r
  · simp [sliceReplace_apply_not_mem _ _ _ hi]

private def sliceProdEquiv {n l : ℕ} (ι : Fin l ↪o Fin n)
    (D' : Set (Fin l → ℤ)) (D'' : Set (Fin n → ℤ)) :
    D' × D'' ≃ Σ k : sliceConvDom ι D' D'', sliceConvFiber ι D' D'' k.1 where
  toFun p :=
    let k := sliceReplace ι p.2.1 (p.1.1 + p.2.1 ∘ ι)
    have hmem : p.2.1 ∘ ι ∈ sliceConvFiber ι D' D'' k := mem_sliceConvFiber_iff.2
      ⟨by rw [sliceReplace_comp, add_sub_cancel_right]; exact p.1.2,
        by rw [sliceReplace_idem]; exact p.2.2⟩
    ⟨⟨k, mem_sliceConvDom_iff.2 ⟨_, hmem⟩⟩, ⟨p.2.1 ∘ ι, hmem⟩⟩
  invFun q := let hm := mem_sliceConvFiber_iff.1 q.2.2
    (⟨(q.1.1 ∘ ι) - q.2.1, hm.1⟩, ⟨sliceReplace ι q.1.1 q.2.1, hm.2⟩)
  left_inv p := Prod.ext (Subtype.ext (by simp [sliceReplace_comp]))
    (Subtype.ext (sliceReplace_idem ι _ _))
  right_inv q := by
    rcases q with ⟨⟨k, _⟩, ⟨w, _⟩⟩
    refine sigma_subtype_ext (fun k w ↦ w ∈ sliceConvFiber ι D' D'' k) ?_
      (sliceReplace_comp ι k w)
    dsimp; rw [sliceReplace_comp, sub_add_cancel]; exact sliceReplace_idem ι k w

private lemma mvZPow_slice_mul {n l : ℕ} (ι : Fin l ↪o Fin n) {z : Fin n → ℂ} {s : Fin l → ℤ}
    {u k : Fin n → ℤ} (hs : ZPowDefined (z ∘ ι) (-s)) (hu : ZPowDefined z (-u))
    (hki : k ∘ ι = s + u ∘ ι) (hkc : ∀ i, i ∉ Set.range ι → k i = u i) :
    mvZPow (z ∘ ι) (-s) * mvZPow z (-u) = mvZPow z (-k) := by
  classical
  rw [mvZPow_def, mvZPow_def, mvZPow_def]; simp_rw [Pi.neg_apply]
  let S : Finset (Fin n) := Finset.univ.image ι
  have hcomp : ∏ i ∈ Finset.univ \ S, z i ^ (-u i) = ∏ i ∈ Finset.univ \ S, z i ^ (-k i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [hkc i fun ⟨r, hr⟩ ↦
      (Finset.mem_sdiff.1 hi).2 (hr ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))]
  rw [← Finset.prod_sdiff (Finset.subset_univ S) (f := fun i ↦ z i ^ (-u i)),
    ← Finset.prod_sdiff (Finset.subset_univ S) (f := fun i ↦ z i ^ (-k i)), hcomp,
    Finset.prod_image (fun _ _ _ _ h ↦ ι.injective h),
    Finset.prod_image (fun _ _ _ _ h ↦ ι.injective h), mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hkr : -(k (ι r)) = -s r + -u (ι r) := by
    have := congr_fun hki r; simp only [Function.comp_apply, Pi.add_apply] at this; omega
  rw [hkr]; by_cases hzr : z (ι r) = 0
  · lift -s r to ℕ using ((zPowDefined_iff _ _).1 hs r hzr) with a
    lift -u (ι r) to ℕ using ((zPowDefined_iff _ _).1 hu (ι r) hzr) with b
    norm_cast; exact (pow_add _ _ _).symm
  · exact (zpow_add₀ hzr _ _).symm

private lemma sliceProd_summable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n l : ℕ} (ι : Fin l ↪o Fin n) {D' : Set (Fin l → ℤ)} {D'' : Set (Fin n → ℤ)}
    {Ω : Set (Fin n → ℂ)} {a : (Fin l → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' ((fun z ↦ z ∘ ι) '' Ω) a) (hb : HasZTransformOn D'' Ω b)
    {z : Fin n → ℂ} (hz : z ∈ Ω) {p : Seminorm ℂ X} (hp : Continuous p) :
    Summable fun q : Σ k : sliceConvDom ι D' D'', sliceConvFiber ι D' D'' k.1 ↦
      (‖a ((q.1.1 ∘ ι) - q.2.1)‖ * mvNormZPow (z ∘ ι) (-((q.1.1 ∘ ι) - q.2.1))) *
        (p (b (sliceReplace ι q.1.1 q.2.1)) * mvNormZPow z (-(sliceReplace ι q.1.1 q.2.1))) :=
  (sliceProdEquiv ι D' D'').symm.summable_iff.2
    ((((hasScalarZTransformOn_def D' _ a).1 ha).2.2.2 (z ∘ ι) ⟨z, hz, rfl⟩).mul_of_nonneg
      (((hasZTransformAt_def D'' b z).1 (((hasZTransformOn_def D'' Ω b).1 hb).2.2 z hz)).2 p hp)
      (fun _ ↦ mul_nonneg (norm_nonneg _) (mvNormZPow_nonneg _ _))
      (fun _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _)))

private lemma mvNormZPow_slice_fiber {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n l : ℕ} (ι : Fin l ↪o Fin n) {D' : Set (Fin l → ℤ)} {D'' : Set (Fin n → ℤ)}
    {Ω : Set (Fin n → ℂ)} {a : (Fin l → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' ((fun z ↦ z ∘ ι) '' Ω) a) (hb : HasZTransformOn D'' Ω b)
    {z : Fin n → ℂ} (hz : z ∈ Ω) (k : Fin n → ℤ) (w : sliceConvFiber ι D' D'' k) :
    mvNormZPow (z ∘ ι) (-((k ∘ ι) - w.1)) * mvNormZPow z (-(sliceReplace ι k w.1)) =
      mvNormZPow z (-k) := by
  have hm := mem_sliceConvFiber_iff.1 w.2
  rw [← norm_mvZPow, ← norm_mvZPow, ← norm_mul, mvZPow_slice_mul ι
    (((hasScalarZTransformOn_def D' _ a).1 ha).2.2.1 (z ∘ ι) ⟨z, hz, rfl⟩ _ hm.1)
    (((hasZTransformAt_def D'' b z).1 (((hasZTransformOn_def D'' Ω b).1 hb).2.2 z hz)).1 _ hm.2)
    (by rw [sliceReplace_comp, sub_add_cancel])
    (fun _ hi ↦ (sliceReplace_apply_not_mem _ _ _ hi).symm), norm_mvZPow]

private lemma sliceConvAt_aux {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n l : ℕ} (ι : Fin l ↪o Fin n) {D' : Set (Fin l → ℤ)} {D'' : Set (Fin n → ℤ)}
    {Ω : Set (Fin n → ℂ)} {a : (Fin l → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' ((fun z ↦ z ∘ ι) '' Ω) a) (hb : HasZTransformOn D'' Ω b)
    {z : Fin n → ℂ} (hz : z ∈ Ω) {k : Fin n → ℤ} (hk : k ∈ sliceConvDom ι D' D'')
    (hnz : mvNormZPow z (-k) ≠ 0) : HasSliceDiscreteConvAt ι D' D'' a b k :=
  (hasSliceDiscreteConvAt_def ι D' D'' a b k).2 fun p hp ↦
    (((sliceProd_summable ι ha hb hz hp).sigma_factor ⟨k, hk⟩).mul_right
      (mvNormZPow z (-k))⁻¹).congr fun w ↦ by
        dsimp only; rw [← mul_one (‖a _‖ * p _), ← mul_inv_cancel₀ hnz, ← mul_assoc,
          ← mvNormZPow_slice_fiber ι ha hb hz k w]; ring

private lemma sliceHasZTransformOn_aux {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {n l : ℕ} (ι : Fin l ↪o Fin n)
    {D' : Set (Fin l → ℤ)} {D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {a : (Fin l → ℤ) → ℂ}
    {b : (Fin n → ℤ) → X} (hdom : (sliceConvDom ι D' D'').Nonempty)
    (ha : HasScalarZTransformOn D' ((fun z ↦ z ∘ ι) '' Ω) a) (hb : HasZTransformOn D'' Ω b) :
    HasZTransformOn (sliceConvDom ι D' D'') Ω (sliceDiscreteConv ι D' D'' a b) := by
  have ha_def := (hasScalarZTransformOn_def D' _ a).1 ha
  have hb_def := (hasZTransformOn_def D'' Ω b).1 hb
  refine (hasZTransformOn_def _ _ _).2 ⟨hdom, hb_def.2.1, fun z hz ↦ ?_⟩
  have hb_at := (hasZTransformAt_def D'' b z).1 (hb_def.2.2 z hz)
  refine (hasZTransformAt_def _ _ _).2 ⟨fun k hk ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨w, hw⟩ := mem_sliceConvDom_iff.1 hk; have hm := mem_sliceConvFiber_iff.1 hw
    have hzs := (zPowDefined_iff _ _).1 (ha_def.2.2.1 (z ∘ ι) ⟨z, hz, rfl⟩ ((k ∘ ι) - w) hm.1)
    have hzu := (zPowDefined_iff _ _).1 (hb_at.1 (sliceReplace ι k w) hm.2)
    refine (zPowDefined_iff _ _).2 fun i hzi ↦ ?_
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨r, rfl⟩ := hi; have hrs := hzs r hzi; have hru := hzu (ι r) hzi
      simp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply,
        sliceReplace_apply_mem] at hrs hru ⊢
      omega
    · have hru := hzu i hzi; rwa [Pi.neg_apply, sliceReplace_apply_not_mem _ _ _ hi] at hru
  · refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _))
      (fun k ↦ ?_) (sliceProd_summable ι ha hb hz hp).sigma
    by_cases hnz : mvNormZPow z (-k.1) = 0
    · rw [hnz, mul_zero]; exact tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _)
        (mvNormZPow_nonneg _ _)) (mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _))
    · have hc := (hasSliceDiscreteConvAt_def ι D' D'' a b k.1).1
        (sliceConvAt_aux ι ha hb hz k.2 hnz)
      rw [sliceDiscreteConv_apply]
      exact (seminorm_tsum_smul_mul_le p hp (summable_of_seminorm_mul hc) (hc p hp)
        (mvNormZPow_nonneg _ _)).trans_eq (tsum_congr fun w ↦ by
        rw [← mvNormZPow_slice_fiber ι ha hb hz k.1 w]; ring)

private lemma sliceZTransform_aux {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n l : ℕ} (ι : Fin l ↪o Fin n)
    {D' : Set (Fin l → ℤ)} {D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {a : (Fin l → ℤ) → ℂ}
    {b : (Fin n → ℤ) → X} (ha : HasScalarZTransformOn D' ((fun z ↦ z ∘ ι) '' Ω) a)
    (hb : HasZTransformOn D'' Ω b) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    zTransform (sliceConvDom ι D' D'') (sliceDiscreteConv ι D' D'' a b) z =
      scalarZTransform D' a (z ∘ ι) • zTransform D'' b z := by
  have ha_def := (hasScalarZTransformOn_def D' _ a).1 ha
  have hb_at := ((hasZTransformOn_def D'' Ω b).1 hb).2.2 z hz
  let F : D' × D'' → X :=
    fun q ↦ (a q.1.1 * mvZPow (z ∘ ι) (-q.1.1)) • (mvZPow z (-q.2.1) • b q.2.1)
  have hF_norm : ∀ p : Seminorm ℂ X, Continuous p → Summable fun q : D' × D'' ↦ p (F q) :=
    fun p hp ↦ ((ha_def.2.2.2 (z ∘ ι) ⟨z, hz, rfl⟩).mul_of_nonneg
      (((hasZTransformAt_def D'' b z).1 hb_at).2 p hp)
      (fun _ ↦ mul_nonneg (norm_nonneg _) (mvNormZPow_nonneg _ _))
      (fun _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _))).congr fun q ↦ by
        simp only [F, map_smul_eq_mul, norm_mul, norm_mvZPow]; ring
  have hb_vec := hb_at.summable
  have ha_sum : Summable fun s : D' ↦ a s.1 * mvZPow (z ∘ ι) (-s.1) := Summable.of_norm (by
    simpa only [norm_mul, norm_mvZPow] using ha_def.2.2.2 (z ∘ ι) ⟨z, hz, rfl⟩)
  have hprod_eq : ∑' q : D' × D'', F q = scalarZTransform D' a (z ∘ ι) • zTransform D'' b z := by
    rw [(LocallyConvex.summable_of_countable_of_continuous_seminorm hF_norm).tsum_prod'
      (fun s ↦ hb_vec.const_smul (a s.1 * mvZPow (z ∘ ι) (-s.1)))]
    dsimp only [F]
    rw [tsum_congr fun s ↦ (hb_vec.tsum_const_smul _).trans (by rw [← zTransform_apply]),
      ha_sum.tsum_smul_const, scalarZTransform_apply]
  rw [← hprod_eq]; symm
  rw [tsum_sigma_equiv (sliceProdEquiv ι D' D'') F hF_norm, zTransform_apply]
  refine tsum_congr fun k ↦ ?_
  rw [show (fun w : sliceConvFiber ι D' D'' k.1 ↦ F ((sliceProdEquiv ι D' D'').symm ⟨k, w⟩)) =
      fun w ↦ mvZPow z (-k.1) • (a ((k.1 ∘ ι) - w.1) • b (sliceReplace ι k.1 w.1)) from
    funext fun w ↦ by
      have hm := mem_sliceConvFiber_iff.1 w.2
      simp only [F, sliceProdEquiv, Equiv.coe_fn_symm_mk, smul_smul,
        ← mvZPow_slice_mul ι (ha_def.2.2.1 (z ∘ ι) ⟨z, hz, rfl⟩ _ hm.1)
          (((hasZTransformAt_def D'' b z).1 hb_at).1 _ hm.2)
          (by rw [sliceReplace_comp, sub_add_cancel])
          fun _ hi ↦ (sliceReplace_apply_not_mem ι k.1 w.1 hi).symm]
      exact congrArg (· • _) (by ring)]
  by_cases hnz : mvZPow z (-k.1) = 0
  · simp only [hnz, zero_smul, tsum_zero]
  · rw [(summable_of_seminorm_mul ((hasSliceDiscreteConvAt_def ι D' D'' a b k.1).1
      (sliceConvAt_aux ι ha hb hz k.2 (by
        rw [← norm_mvZPow]; exact norm_ne_zero_iff.2 hnz)))).tsum_const_smul,
      sliceDiscreteConv_apply]

private lemma sliceReplace_refl {n : ℕ} (k w : Fin n → ℤ) :
    sliceReplace (RelEmbedding.refl (· ≤ ·)) k w = w :=
  funext fun i ↦ sliceReplace_apply_mem (RelEmbedding.refl (· ≤ ·)) k w i

private lemma sliceConvDom_refl {n : ℕ} (D' D'' : Set (Fin n → ℤ)) :
    sliceConvDom (RelEmbedding.refl (· ≤ ·)) D' D'' = D' + D'' := by
  ext k; rw [mem_sliceConvDom_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨s, hs, w, hw, h⟩ ↦
    ⟨w, mem_sliceConvFiber_iff.2 ⟨by simpa [← h] using hs, by rwa [sliceReplace_refl]⟩⟩⟩
  have hm := mem_sliceConvFiber_iff.1 hw; rw [sliceReplace_refl] at hm
  exact ⟨k - w, hm.1, w, hm.2, sub_add_cancel k w⟩

private def sliceFiberReflEquiv {n : ℕ} (D' D'' : Set (Fin n → ℤ)) (k : Fin n → ℤ) :
    sliceConvFiber (RelEmbedding.refl (· ≤ ·)) D' D'' k ≃
      {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'} where
  toFun w := ⟨w.1, (sliceReplace_refl k w.1 ▸ mem_sliceConvFiber_iff.1 w.2).symm⟩
  invFun l := ⟨l.1, mem_sliceConvFiber_iff.2 ⟨l.2.2, by rw [sliceReplace_refl]; exact l.2.1⟩⟩
  left_inv _ := rfl; right_inv _ := rfl

private lemma hasSliceDiscreteConvAt_refl_iff {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} (D' D'' : Set (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ)
    (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    HasSliceDiscreteConvAt (RelEmbedding.refl (· ≤ ·)) D' D'' a b k ↔
      HasDiscreteConvAt D' D'' a b k := by
  rw [hasSliceDiscreteConvAt_def, hasDiscreteConvAt_def]
  exact forall₂_congr fun p _ ↦ by
    simpa only [Function.comp_def, RelEmbedding.refl_apply, sliceFiberReflEquiv, Equiv.coe_fn_mk,
      sliceReplace_refl] using
      (sliceFiberReflEquiv D' D'' k).summable_iff (f := fun l ↦ ‖a (k - l.1)‖ * p (b l.1))

private lemma sliceDiscreteConv_refl {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} (D' D'' : Set (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ)
    (b : (Fin n → ℤ) → X) :
    sliceDiscreteConv (RelEmbedding.refl (· ≤ ·)) D' D'' a b = discreteConv D' D'' a b :=
  funext fun k ↦ by
    rw [sliceDiscreteConv_apply, discreteConv_apply, ← (sliceFiberReflEquiv D' D'' k).tsum_eq]
    exact tsum_congr fun w ↦ by rw [sliceReplace_refl]; rfl

end Helpers

section CesaroSemigroup

/-- Extension of the Cesàro sequence `cesaroSeq ν` from `ℕ` to `Fin 1 → ℤ` by `0` on negative
indices. -/
def cesaroExt (ν : ℝ) (k : Fin 1 → ℤ) : ℂ :=
  if 0 ≤ k 0 then cesaroSeq ν (k 0).toNat else 0

theorem cesaroExt_def (ν : ℝ) :
    cesaroExt ν = fun k ↦ if 0 ≤ k 0 then cesaroSeq ν (k 0).toNat else 0 := by rfl

theorem cesaroExt_apply (ν : ℝ) (k : Fin 1 → ℤ) :
    cesaroExt ν k = if 0 ≤ k 0 then cesaroSeq ν (k 0).toNat else 0 := by rfl

@[simp]
theorem cesaroExt_of_nonneg (ν : ℝ) {k : Fin 1 → ℤ} (hk : 0 ≤ k 0) :
    cesaroExt ν k = cesaroSeq ν (k 0).toNat := ite_eq_left_iff.2 fun h ↦ absurd hk h

@[simp]
theorem cesaroExt_of_neg (ν : ℝ) {k : Fin 1 → ℤ} (hk : k 0 < 0) : cesaroExt ν k = 0 :=
  ite_eq_right_iff.2 fun h ↦ absurd hk (not_lt.2 h)

/-- Sumset closure of the nonnegative orthant `natOrthant n`. -/
theorem natOrthant_add_natOrthant (n : ℕ) : natOrthant n + natOrthant n = natOrthant n := by
  ext k; refine ⟨?_, fun hk ↦ ⟨0, mem_natOrthant.2 fun _ ↦ le_rfl, k, hk, zero_add k⟩⟩
  rintro ⟨x, hx, y, hy, rfl⟩
  exact mem_natOrthant.2 fun i ↦ add_nonneg (mem_natOrthant.1 hx i) (mem_natOrthant.1 hy i)

/-- Sumset of `natOrthant n` with `Set.univ`. -/
theorem natOrthant_add_univ (n : ℕ) : natOrthant n + Set.univ = Set.univ := by
  ext k; exact ⟨fun _ ↦ trivial,
    fun _ ↦ ⟨0, mem_natOrthant.2 fun _ ↦ le_rfl, k, trivial, zero_add k⟩⟩

/-- Sumset of `Set.univ` with itself in `Fin n → ℤ`. -/
theorem univ_add_univ (n : ℕ) : (Set.univ : Set (Fin n → ℤ)) + Set.univ = Set.univ := by
  ext k; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, trivial, k, trivial, zero_add k⟩⟩

/-- Absolute convergence of discrete convolution whenever both support sets lie in `natOrthant n`.
-/
theorem hasDiscreteConv_of_subset_natOrthant {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D' D'' : Set (Fin n → ℤ)}
    (hD' : D' ⊆ natOrthant n) (hD'' : D'' ⊆ natOrthant n)
    (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) : HasDiscreteConv D' D'' a b := by
  refine (hasDiscreteConv_def _ _ _ _).2 fun k _ ↦ (hasDiscreteConvAt_def _ _ _ _ _).2 fun p _ ↦ ?_
  have : Finite {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'} := Set.Finite.to_subtype <|
    (Fintype.piFinset fun i ↦ Finset.Icc 0 (k i)).finite_toSet.subset
      (show {l | l ∈ D'' ∧ k - l ∈ D'} ⊆ _ from fun l hl ↦ by
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]; exact fun i ↦
          ⟨mem_natOrthant.1 (hD'' hl.1) i, sub_nonneg.1 (mem_natOrthant.1 (hD' hl.2) i)⟩)
  exact Summable.of_finite

/-- Faltung discrete convolution on `natOrthant n` always converges absolutely because every
convolution fiber is finite. -/
theorem hasDiscreteConv_faltung {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (n : ℕ) (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) :
    HasDiscreteConv (natOrthant n) (natOrthant n) a b :=
  hasDiscreteConv_of_subset_natOrthant Subset.rfl Subset.rfl a b

/-- Convergence of the discrete Faltung convolution of two extended Cesàro sequences for
arbitrary real orders `α, β : ℝ`. -/
theorem hasDiscreteConv_cesaroExt (α β : ℝ) :
    HasDiscreteConv (natOrthant 1) (natOrthant 1) (cesaroExt α) (cesaroExt β) :=
  hasDiscreteConv_faltung 1 (cesaroExt α) (cesaroExt β)

/-- Convolution semigroup property of Cesàro sequences `cesaroExt α *_0 cesaroExt β =
cesaroExt (α + β)` on `natOrthant 1` for arbitrary real orders `α, β : ℝ`. -/
theorem cesaroSeq_faltungConv (α β : ℝ) {k : Fin 1 → ℤ} (hk : k ∈ natOrthant 1) :
    faltungConv (cesaroExt α) (cesaroExt β) k = cesaroExt (α + β) k := by
  have hk0 : 0 ≤ k 0 := mem_natOrthant.1 hk 0
  let m : ℕ := (k 0).toNat; have hkm : (m : ℤ) = k 0 := Int.toNat_of_nonneg hk0
  let e : Fin (m + 1) ≃ {l : Fin 1 → ℤ // l ∈ natOrthant 1 ∧ k - l ∈ natOrthant 1} :=
    { toFun := fun j ↦ ⟨fun _ ↦ (j.1 : ℤ), mem_natOrthant.2 fun _ ↦ Int.natCast_nonneg j.1,
        mem_natOrthant.2 fun i ↦ Subsingleton.elim i 0 ▸
          sub_nonneg.2 (hkm ▸ Int.ofNat_le.2 (Nat.lt_succ_iff.1 j.2))⟩
      invFun := fun l ↦ ⟨(l.1 0).toNat, Int.ofNat_lt.1 (by
        have := Int.toNat_of_nonneg (mem_natOrthant.1 l.2.1 0)
        have := sub_nonneg.1 (mem_natOrthant.1 l.2.2 0); omega)⟩
      left_inv := fun j ↦ Fin.ext (Int.toNat_natCast j.1)
      right_inv := fun l ↦ Subtype.ext (fin1_val_eq (Int.toNat_of_nonneg
        (mem_natOrthant.1 l.2.1 0))) }
  rw [faltungConv_apply, discreteConv_apply, ← e.tsum_eq, tsum_fintype,
    show (∑ j : Fin (m + 1), cesaroExt α (k - (e j).1) • cesaroExt β (e j).1) =
        ∑ j ∈ Finset.range (m + 1), ((DiscreteFractional.cesaroKernel α (m - j) *
          DiscreteFractional.cesaroKernel β j : ℝ) : ℂ) from by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : (k - (e j).1) 0 = ((m - j.1 : ℕ) : ℤ) := by
        simp [e, ← hkm, Int.ofNat_sub (Nat.lt_succ_iff.1 j.2)]
      rw [cesaroExt_of_nonneg α (hsub ▸ Int.natCast_nonneg _),
        cesaroExt_of_nonneg β (by simp [e]), cesaroSeq_apply, cesaroSeq_apply, smul_eq_mul,
        hsub, Int.toNat_natCast, Complex.ofReal_mul]; simp [e],
    ← Complex.ofReal_sum, DiscreteFractional.sum_range_cesaroKernel_mul α β m,
    cesaroExt_of_nonneg (α + β) hk0, cesaroSeq_apply]

/-- Nonnegative-order specialization of the Cesàro convolution semigroup property, recording
real-part nonnegativity alongside the convolution identity. -/
theorem cesaroSeq_faltungConv_of_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {k : Fin 1 → ℤ} (hk : k ∈ natOrthant 1) :
    faltungConv (cesaroExt α) (cesaroExt β) k = cesaroExt (α + β) k ∧
      0 ≤ (cesaroExt (α + β) k).re :=
  ⟨cesaroSeq_faltungConv α β hk, by
    rw [cesaroExt_of_nonneg (α + β) (mem_natOrthant.1 hk 0), cesaroSeq_apply, Complex.ofReal_re]
    exact DiscreteFractional.cesaroKernel_nonneg (add_nonneg hα hβ) (k 0).toNat⟩

end CesaroSemigroup

section SpecializationsAndCommutativity

private def weylFiberEquivN {n : ℕ} (k : Fin n → ℤ) :
    {l : Fin n → ℤ // l ≤ k} ≃
      {l : Fin n → ℤ // l ∈ (Set.univ : Set (Fin n → ℤ)) ∧ k - l ∈ natOrthant n} :=
  Equiv.subtypeEquivRight fun l ↦ by
    simp only [Set.mem_univ, true_and, mem_natOrthant, Pi.sub_apply, sub_nonneg]; rfl

private def bilatFiberEquivN {n : ℕ} (k : Fin n → ℤ) :
    (Fin n → ℤ) ≃ {l : Fin n → ℤ // l ∈ (Set.univ : Set _) ∧ k - l ∈ (Set.univ : Set _)} where
  toFun l := ⟨l, trivial, trivial⟩; invFun l := l.1; left_inv _ := rfl; right_inv _ := rfl

/-- Faltung discrete convolution expressed over `{l | (∀ i, 0 ≤ l i) ∧ l ≤ k}`. -/
theorem faltungConv_eq_sum_le {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    faltungConv a b k =
      ∑' l : {l : Fin n → ℤ // (∀ i, 0 ≤ l i) ∧ l ≤ k}, a (k - l.1) • b l.1 := by
  rw [faltungConv_apply, discreteConv_apply, ← (Equiv.subtypeEquivRight fun l ↦
    by simp only [mem_natOrthant, Pi.sub_apply, sub_nonneg]; rfl).tsum_eq]; rfl

/-- Faltung discrete convolution as an explicit finite sum over coordinatewise intervals
`[0, k i]`. -/
theorem faltungConv_eq_finset_sum {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    faltungConv a b k =
      ∑ l ∈ Fintype.piFinset (fun i ↦ Finset.Icc 0 (k i)), a (k - l) • b l := by
  rw [faltungConv_apply, discreteConv_apply, ← (Equiv.subtypeEquivRight
    (p := fun l ↦ l ∈ Fintype.piFinset fun i ↦ Finset.Icc 0 (k i)) fun l ↦ by
      simp [mem_natOrthant, forall_and]).tsum_eq, tsum_fintype]
  exact Finset.sum_coe_sort _ (fun l ↦ a (k - l) • b l)

/-- Weyl discrete convolution expressed over `{l | l ≤ k}`. -/
theorem weylConv_eq_sum_le {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    weylConv a b k = ∑' l : {l : Fin n → ℤ // l ≤ k}, a (k - l.1) • b l.1 := by
  rw [weylConv_apply, discreteConv_apply, ← (weylFiberEquivN k).tsum_eq]; rfl

/-- Convergence equivalence for Weyl discrete convolution `HasDiscreteConvAt (natOrthant n)
Set.univ a b k`. -/
theorem hasWeylConvAt_iff {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    HasDiscreteConvAt (natOrthant n) Set.univ a b k ↔
      ∀ p : Seminorm ℂ X, Continuous p →
        Summable fun l : {l : Fin n → ℤ // l ≤ k} ↦ ‖a (k - l.1)‖ * p (b l.1) := by
  rw [hasDiscreteConvAt_def]; exact forall₂_congr fun p _ ↦ (weylFiberEquivN k).symm.summable_iff
    (f := fun l : {l : Fin n → ℤ // l ≤ k} ↦ ‖a (k - l.1)‖ * p (b l.1))

/-- Bilateral discrete convolution expressed as an unrestricted sum over `Fin n → ℤ`. -/
theorem bilateralConv_eq_tsum {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    bilateralConv a b k = ∑' l : Fin n → ℤ, a (k - l) • b l := by
  rw [bilateralConv_apply, discreteConv_apply, ← (bilatFiberEquivN k).tsum_eq]; rfl

/-- Convergence equivalence for bilateral discrete convolution `HasDiscreteConvAt Set.univ
Set.univ a b k`. -/
theorem hasBilateralConvAt_iff {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    HasDiscreteConvAt Set.univ Set.univ a b k ↔
      ∀ p : Seminorm ℂ X, Continuous p → Summable fun l : Fin n → ℤ ↦ ‖a (k - l)‖ * p (b l) := by
  rw [hasDiscreteConvAt_def]; exact forall₂_congr fun p _ ↦
    (bilatFiberEquivN k).symm.summable_iff (f := fun l : Fin n → ℤ ↦ ‖a (k - l)‖ * p (b l))

private def convSwapEquiv {n : ℕ} (D' D'' : Set (Fin n → ℤ)) (k : Fin n → ℤ) :
    {s : Fin n → ℤ // s ∈ D' ∧ k - s ∈ D''} ≃ {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'} where
  toFun s := ⟨k - s.1, s.2.2, by simpa only [sub_sub_cancel] using s.2.1⟩
  invFun l := ⟨k - l.1, l.2.2, by simpa only [sub_sub_cancel] using l.2.1⟩
  left_inv s := Subtype.ext (sub_sub_cancel k s.1)
  right_inv l := Subtype.ext (sub_sub_cancel k l.1)

/-- Pointwise absolute convergence symmetry for scalar discrete convolution. -/
theorem hasDiscreteConvAt_comm_iff {n : ℕ} (D' D'' : Set (Fin n → ℤ))
    (a b : (Fin n → ℤ) → ℂ) (k : Fin n → ℤ) :
    HasDiscreteConvAt D' D'' a b k ↔ HasDiscreteConvAt D'' D' b a k := by
  rw [hasDiscreteConvAt_complex_iff, hasDiscreteConvAt_complex_iff,
    ← (convSwapEquiv D' D'' k).summable_iff]
  exact iff_of_eq (congrArg Summable (funext fun s ↦ by simp [convSwapEquiv, mul_comm]))

/-- Domain-wide absolute convergence symmetry for scalar discrete convolution. -/
theorem hasDiscreteConv_comm_iff {n : ℕ} (D' D'' : Set (Fin n → ℤ))
    (a b : (Fin n → ℤ) → ℂ) : HasDiscreteConv D' D'' a b ↔ HasDiscreteConv D'' D' b a := by
  rw [hasDiscreteConv_def, hasDiscreteConv_def, add_comm D' D'']
  exact forall₂_congr fun k _ ↦ hasDiscreteConvAt_comm_iff D' D'' a b k

/-- Commutativity of scalar discrete convolution `discreteConv D' D'' a b =
discreteConv D'' D' b a`. -/
theorem discreteConv_comm {n : ℕ} (D' D'' : Set (Fin n → ℤ)) (a b : (Fin n → ℤ) → ℂ) :
    discreteConv D' D'' a b = discreteConv D'' D' b a := funext fun k ↦ by
  rw [discreteConv_apply, discreteConv_apply, ← (convSwapEquiv D' D'' k).tsum_eq]
  exact tsum_congr fun s ↦ by simp [convSwapEquiv, smul_eq_mul, mul_comm]

/-- Commutativity of scalar Faltung convolution. -/
theorem faltungConv_comm {n : ℕ} (a b : (Fin n → ℤ) → ℂ) : faltungConv a b = faltungConv b a := by
  rw [faltungConv_def, faltungConv_def]; exact discreteConv_comm _ _ a b

/-- Commutativity of scalar bilateral convolution. -/
theorem bilateralConv_comm {n : ℕ} (a b : (Fin n → ℤ) → ℂ) :
    bilateralConv a b = bilateralConv b a := by
  rw [bilateralConv_def, bilateralConv_def]; exact discreteConv_comm _ _ a b

end SpecializationsAndCommutativity

section Associativity

private lemma mem_pair_iff {α : Type*} {x y z : α} : x ∈ ({y, z} : Set α) ↔ x = y ∨ x = z := by simp

private lemma summable_of_ne_single_val {P : (Fin 1 → ℤ) → Prop} (a₀ : Fin 1 → ℤ)
    (f : {l : Fin 1 → ℤ // P l} → ℝ) (hf : ∀ l : {l // P l}, l.1 ≠ a₀ → f l = 0) :
    Summable f := by
  classical
  exact summable_of_ne_finset_zero (s := if h : P a₀ then {⟨a₀, h⟩} else ∅) fun l hl ↦
    hf l fun h0 ↦ hl (by
      split_ifs with hm; exacts [Finset.mem_singleton.2 (Subtype.ext h0), absurd (h0 ▸ l.2) hm])

private lemma ce_conv_ab_eval (m : Fin 1 → ℤ) :
    discreteConv (negNatOrthant 1) ({fun _ ↦ 0, fun _ ↦ 1} : Set (Fin 1 → ℤ))
      (fun _ ↦ (1 : ℂ)) (fun k ↦ if k 0 = 0 then (1 : ℂ) else if k 0 = 1 then -1 else 0) m =
      if m 0 = 1 then (-1 : ℂ) else 0 := by
  classical
  let D'' : Set (Fin 1 → ℤ) := {fun _ ↦ 0, fun _ ↦ 1}
  let p0 : Fin 1 → ℤ := fun _ ↦ 0; let p1 : Fin 1 → ℤ := fun _ ↦ 1
  have hp01 : p0 ≠ p1 := fun h ↦ by simpa [p0, p1] using congr_fun h 0
  let s : Set (Fin 1 → ℤ) := {l | l ∈ D'' ∧ m - l ∈ negNatOrthant 1}
  let g : (Fin 1 → ℤ) → ℂ := fun l ↦ (1 : ℂ) • if l 0 = 0 then 1 else if l 0 = 1 then -1 else 0
  rw [discreteConv_apply, show (∑' l : {l // l ∈ D'' ∧ m - l ∈ negNatOrthant 1}, g l.1) =
      ∑' l : s, g l.1 from rfl, tsum_subtype s g,
    tsum_eq_sum (s := ({p0, p1} : Finset _)) (fun l hl ↦ Set.indicator_of_notMem (fun h ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact (mem_pair_iff.1 (Set.mem_ofPred.1 h).1).elim hl.1 hl.2) _), Finset.sum_pair hp01]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, s, D'', mem_pair_iff, mem_negNatOrthant,
    Fin.forall_fin_one, Pi.sub_apply, p0, p1, true_or, or_true, true_and, g, one_smul]
  split_ifs <;> simp_all <;> omega

private lemma ce_conv_bc_eval (m : Fin 1 → ℤ) :
    discreteConv ({fun _ ↦ 0, fun _ ↦ 1} : Set (Fin 1 → ℤ)) (natOrthant 1)
      (fun k ↦ if k 0 = 0 then (1 : ℂ) else if k 0 = 1 then -1 else 0)
      (fun _ ↦ (1 : ℂ)) m = if m 0 = 0 then (1 : ℂ) else 0 := by
  classical
  let D'' : Set (Fin 1 → ℤ) := {fun _ ↦ 0, fun _ ↦ 1}; let q1 : Fin 1 → ℤ := fun _ ↦ m 0 - 1
  have hmq : m ≠ q1 := fun h ↦ by have := congr_fun h 0; dsimp [q1] at this; omega
  let s : Set (Fin 1 → ℤ) := {l | l ∈ natOrthant 1 ∧ m - l ∈ D''}
  let g : (Fin 1 → ℤ) → ℂ := fun l ↦
    (if (m - l) 0 = 0 then (1 : ℂ) else if (m - l) 0 = 1 then -1 else 0) • (1 : ℂ)
  rw [discreteConv_apply, show (∑' l : {l // l ∈ natOrthant 1 ∧ m - l ∈ D''}, g l.1) =
      ∑' l : s, g l.1 from rfl, tsum_subtype s g,
    tsum_eq_sum (s := ({m, q1} : Finset _)) (fun l hl ↦ Set.indicator_of_notMem (fun h ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      rcases mem_pair_iff.1 (Set.mem_ofPred.1 h).2 with h0 | h0 <;>
        have hc := congr_fun h0 0 <;> simp only [Pi.sub_apply] at hc
      exacts [hl.1 (fin1_val_eq (by omega)), hl.2 (fin1_val_eq (by dsimp [q1]; omega))]) _),
    Finset.sum_pair hmq]
  have h0 : (0 : Fin 1 → ℤ) ∈ D'' := Or.inl rfl
  have h1 : m - q1 ∈ D'' := Or.inr (fin1_val_eq (by simp [q1]))
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, s, h0, h1, and_true, mem_natOrthant,
    Fin.forall_fin_one, g, smul_eq_mul, mul_one, Pi.sub_apply, sub_self, q1, sub_sub_cancel]
  split_ifs <;> simp_all <;> omega

/-- Counterexample showing that naive associativity of `discreteConv` fails even when all four
inner and outer discrete convolutions converge absolutely at every point. -/
theorem discreteConv_assoc_counterexample :
    let D' : Set (Fin 1 → ℤ) := negNatOrthant 1
    let D'' : Set (Fin 1 → ℤ) := {fun _ ↦ 0, fun _ ↦ 1}
    let D''' : Set (Fin 1 → ℤ) := natOrthant 1
    let a : (Fin 1 → ℤ) → ℂ := fun _ ↦ 1
    let b : (Fin 1 → ℤ) → ℂ := fun k ↦ if k 0 = 0 then 1 else if k 0 = 1 then -1 else 0
    let c : (Fin 1 → ℤ) → ℂ := fun _ ↦ 1
    HasDiscreteConv D' D'' a b ∧
      HasDiscreteConv (D' + D'') D''' (discreteConv D' D'' a b) c ∧
      HasDiscreteConv D'' D''' b c ∧
      HasDiscreteConv D' (D'' + D''') a (discreteConv D'' D''' b c) ∧
      discreteConv (D' + D'') D''' (discreteConv D' D'' a b) c 0 = 0 ∧
      discreteConv D' (D'' + D''') a (discreteConv D'' D''' b c) 0 = 1 ∧
      discreteConv (D' + D'') D''' (discreteConv D' D'' a b) c 0 ≠
        discreteConv D' (D'' + D''') a (discreteConv D'' D''' b c) 0 := by
  intro D' D'' D''' a b c
  classical
  have hL : discreteConv (D' + D'') D''' (discreteConv D' D'' a b) c 0 = 0 := by
    rw [discreteConv_apply]; exact (tsum_congr fun l ↦ by
      have hl0 := mem_natOrthant.1 l.2.1 0
      rw [ce_conv_ab_eval, ite_eq_right_iff.2 (fun h ↦ by simp at h; omega), zero_smul]).trans
      tsum_zero
  have hR : discreteConv D' (D'' + D''') a (discreteConv D'' D''' b c) 0 = 1 := by
    rw [discreteConv_apply, tsum_eq_single ⟨0, ⟨⟨fun _ ↦ 0, Or.inl rfl, 0,
        mem_natOrthant.2 fun _ ↦ le_rfl, zero_add _⟩, mem_negNatOrthant.2 fun _ ↦ le_rfl⟩⟩]
    · dsimp only [D'', D''']; rw [ce_conv_bc_eval]; simp [a]
    · intro l hl; have hl0 : l.1 0 ≠ 0 := fun h ↦ hl (Subtype.ext (fin1_val_eq h))
      rw [ce_conv_bc_eval, ite_eq_right_iff.2 (fun h ↦ absurd h hl0), smul_zero]
  refine ⟨?_, ?_, ?_, ?_, hL, hR, by rw [hL, hR]; norm_num⟩
  all_goals refine (hasDiscreteConv_def _ _ _ _).2 fun k _ ↦
    (hasDiscreteConvAt_complex_iff _ _ _ _ _).2 ?_
  · have : Finite {l : Fin 1 → ℤ // l ∈ D'' ∧ k - l ∈ D'} :=
      (((Set.finite_singleton (fun _ ↦ (1 : ℤ))).insert (fun _ ↦ (0 : ℤ))).subset
        (show {l | l ∈ D'' ∧ k - l ∈ D'} ⊆ D'' from fun _ h ↦ h.1)).to_subtype
    exact Summable.of_finite
  · refine summable_of_ne_single_val (fun _ ↦ k 0 - 1) _ fun l hne ↦ ?_
    have hk1 : (k - l.1) 0 ≠ 1 := fun h ↦
      hne (fin1_val_eq (by simp only [Pi.sub_apply] at h; omega))
    rw [ce_conv_ab_eval, ite_eq_right_iff.2 fun h ↦ absurd h hk1, norm_zero, zero_mul]
  · have : Finite {l : Fin 1 → ℤ // l ∈ D''' ∧ k - l ∈ D''} :=
      (((Set.finite_singleton (fun _ ↦ k 0 - 1)).insert (fun _ ↦ k 0)).subset
        (show {l | l ∈ D''' ∧ k - l ∈ D''} ⊆ _ from fun l hl ↦ by
          rcases mem_pair_iff.1 hl.2 with h0 | h0 <;> have hc := congr_fun h0 0 <;>
            simp only [Pi.sub_apply] at hc
          exacts [Or.inl (fin1_val_eq (by omega)), Or.inr (fin1_val_eq (by omega))])).to_subtype
    exact Summable.of_finite
  · refine summable_of_ne_single_val 0 _ fun l hne ↦ ?_
    have hl0 : l.1 0 ≠ 0 := fun h ↦ hne (fin1_val_eq (f := l.1) (g := 0) h)
    rw [ce_conv_bc_eval, ite_eq_right_iff.2 fun h ↦ absurd h hl0, norm_zero, mul_zero]

private def tripleLeftEquiv {n : ℕ} (D' D'' D''' : Set (Fin n → ℤ)) (k : Fin n → ℤ) :
    {t : D' × D'' × D''' // t.1.1 + t.2.1.1 + t.2.2.1 = k} ≃
      Σ w : {w : Fin n → ℤ // w ∈ D''' ∧ k - w ∈ D' + D''},
        {v : Fin n → ℤ // v ∈ D'' ∧ (k - w.1) - v ∈ D'} where
  toFun t :=
    ⟨⟨t.1.2.2.1, t.1.2.2.2, ⟨t.1.1.1, t.1.1.2, t.1.2.1.1, t.1.2.1.2, eq_sub_of_add_eq t.2⟩⟩,
      ⟨t.1.2.1.1, t.1.2.1.2, (by rw [← eq_sub_of_add_eq t.2, add_sub_cancel_right] :
        (k - t.1.2.2.1) - t.1.2.1.1 = t.1.1.1).symm ▸ t.1.1.2⟩⟩
  invFun q := ⟨(⟨(k - q.1.1) - q.2.1, q.2.2.2⟩, ⟨q.2.1, q.2.2.1⟩, ⟨q.1.1, q.1.2.1⟩), by ext i; simp⟩
  left_inv t := Subtype.ext (Prod.ext (Subtype.ext (by
    ext i; have hi := congr_fun t.2 i; dsimp at hi ⊢; omega))
    (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)))
  right_inv q := by rcases q with ⟨⟨w, _⟩, ⟨v, _⟩⟩; rfl

private def tripleRightEquiv {n : ℕ} (D' D'' D''' : Set (Fin n → ℤ)) (k : Fin n → ℤ) :
    {t : D' × D'' × D''' // t.1.1 + t.2.1.1 + t.2.2.1 = k} ≃
      Σ m : {m : Fin n → ℤ // m ∈ D'' + D''' ∧ k - m ∈ D'},
        {w : Fin n → ℤ // w ∈ D''' ∧ m.1 - w ∈ D''} where
  toFun t :=
    ⟨⟨t.1.2.1.1 + t.1.2.2.1, ⟨t.1.2.1.1, t.1.2.1.2, t.1.2.2.1, t.1.2.2.2, rfl⟩,
        (by ext i; have hi := congr_fun t.2 i; dsimp at hi ⊢; omega :
          k - (t.1.2.1.1 + t.1.2.2.1) = t.1.1.1).symm ▸ t.1.1.2⟩,
      ⟨t.1.2.2.1, t.1.2.2.2, by simpa only [add_sub_cancel_right] using t.1.2.1.2⟩⟩
  invFun q := ⟨(⟨k - q.1.1, q.1.2.2⟩, ⟨q.1.1 - q.2.1, q.2.2.2⟩, ⟨q.2.1, q.2.2.1⟩), by ext i; simp⟩
  left_inv t := Subtype.ext (Prod.ext
    (Subtype.ext (by ext i; have hi := congr_fun t.2 i; dsimp at hi ⊢; omega))
    (Prod.ext (Subtype.ext (by ext i; simp)) (Subtype.ext rfl)))
  right_inv q := by rcases q with ⟨⟨m, _⟩, ⟨w, _⟩⟩; exact
    sigma_subtype_ext (fun m w ↦ w ∈ D''' ∧ m - w ∈ D'') (sub_add_cancel m w) rfl

/-- Under joint triple seminorm summability at `k`, the left inner convolution `(a * b)(k - w)`
converges absolutely whenever `c w ≠ 0`. -/
theorem hasDiscreteConvAt_left_inner_of_tripleSummable {X : Type*} [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [T2Space X]
    {n : ℕ} {D' D'' D''' : Set (Fin n → ℤ)} {a b : (Fin n → ℤ) → ℂ} {c : (Fin n → ℤ) → X}
    {k : Fin n → ℤ}
    (htriple : ∀ p : Seminorm ℂ X, Continuous p →
      Summable fun t : {t : D' × D'' × D''' // t.1.1 + t.2.1.1 + t.2.2.1 = k} ↦
        ‖a t.1.1.1‖ * ‖b t.1.2.1.1‖ * p (c t.1.2.2.1))
    {w : Fin n → ℤ} (hw : w ∈ D''') (hkw : k - w ∈ D' + D'') (hcw : c w ≠ 0) :
    HasDiscreteConvAt D' D'' a b (k - w) := by
  have hnot : ¬ ∀ ℓ : StrongDual ℂ X, ℓ (c w) = ℓ 0 :=
    mt LocallyConvex.eq_iff_forall_strongDual.2 hcw
  push Not at hnot; obtain ⟨ℓ, hℓ⟩ := hnot; rw [map_zero] at hℓ
  let p : Seminorm ℂ X := (normSeminorm ℂ ℂ).comp ℓ.toLinearMap
  have hfib := ((tripleLeftEquiv D' D'' D''' k).symm.summable_iff.2
    (htriple p (continuous_norm.comp ℓ.continuous))).sigma_factor ⟨w, hw, hkw⟩
  exact (hasDiscreteConvAt_complex_iff _ _ _ _ _).2 <|
    (hfib.mul_right (p (c w))⁻¹).congr fun v ↦ by
      dsimp only [Function.comp_apply, tripleLeftEquiv, Equiv.coe_fn_symm_mk]
      rw [mul_assoc, mul_inv_cancel₀ (by simpa [p, Seminorm.coe_comp] using hℓ), mul_one]

/-- Under joint triple seminorm summability at `k`, the right inner convolution `(b * c)(m)`
converges absolutely whenever `a (k - m) ≠ 0`. -/
theorem hasDiscreteConvAt_right_inner_of_tripleSummable {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] {n : ℕ} {D' D'' D''' : Set (Fin n → ℤ)}
    {a b : (Fin n → ℤ) → ℂ} {c : (Fin n → ℤ) → X} {k : Fin n → ℤ}
    (htriple : ∀ p : Seminorm ℂ X, Continuous p →
      Summable fun t : {t : D' × D'' × D''' // t.1.1 + t.2.1.1 + t.2.2.1 = k} ↦
        ‖a t.1.1.1‖ * ‖b t.1.2.1.1‖ * p (c t.1.2.2.1))
    {m : Fin n → ℤ} (hm : m ∈ D'' + D''') (hkm : k - m ∈ D') (ham : a (k - m) ≠ 0) :
    HasDiscreteConvAt D'' D''' b c m := by
  rw [hasDiscreteConvAt_def]; intro p hp; have hnorm := norm_ne_zero_iff.mpr ham
  have hfib := ((tripleRightEquiv D' D'' D''' k).symm.summable_iff.2 (htriple p hp)).sigma_factor
    ⟨m, hm, hkm⟩
  exact (hfib.mul_right (‖a (k - m)‖)⁻¹).congr fun w ↦ by
    dsimp only [Function.comp_apply, tripleRightEquiv, Equiv.coe_fn_symm_mk]
    rw [mul_assoc ‖a _‖, mul_comm ‖a _‖, mul_assoc, mul_inv_cancel₀ hnorm, mul_one]

/-- Under joint triple seminorm summability at `k`, the left outer convolution
`((a * b) * c)(k)` converges absolutely. -/
theorem hasDiscreteConvAt_left_outer_of_tripleSummable {X : Type*} [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [T2Space X]
    {n : ℕ} {D' D'' D''' : Set (Fin n → ℤ)} {a b : (Fin n → ℤ) → ℂ} {c : (Fin n → ℤ) → X}
    {k : Fin n → ℤ}
    (htriple : ∀ p : Seminorm ℂ X, Continuous p →
      Summable fun t : {t : D' × D'' × D''' // t.1.1 + t.2.1.1 + t.2.2.1 = k} ↦
        ‖a t.1.1.1‖ * ‖b t.1.2.1.1‖ * p (c t.1.2.2.1)) :
    HasDiscreteConvAt (D' + D'') D''' (discreteConv D' D'' a b) c k := by
  rw [hasDiscreteConvAt_def]; intro p hp
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg p _))
    (fun w ↦ ?_) ((tripleLeftEquiv D' D'' D''' k).symm.summable_iff.2 (htriple p hp)).sigma
  by_cases hcw : c w.1 = 0
  · rw [hcw, map_zero, mul_zero]
    exact tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (apply_nonneg p _)
  · rw [discreteConv_apply]
    exact (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (by
      simpa only [smul_eq_mul, norm_mul] using (hasDiscreteConvAt_complex_iff _ _ _ _ _).1
        (hasDiscreteConvAt_left_inner_of_tripleSummable htriple w.2.1 w.2.2 hcw)))
      (apply_nonneg p _)).trans_eq (tsum_mul_right.symm.trans (tsum_congr fun _ ↦ by
        dsimp only [Function.comp_apply, tripleLeftEquiv, Equiv.coe_fn_symm_mk]
        rw [smul_eq_mul, norm_mul]))

/-- Under joint triple seminorm summability at `k`, the right outer convolution
`(a * (b * c))(k)` converges absolutely. -/
theorem hasDiscreteConvAt_right_outer_of_tripleSummable {X : Type*} [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {n : ℕ}
    {D' D'' D''' : Set (Fin n → ℤ)} {a b : (Fin n → ℤ) → ℂ} {c : (Fin n → ℤ) → X}
    {k : Fin n → ℤ}
    (htriple : ∀ p : Seminorm ℂ X, Continuous p →
      Summable fun t : {t : D' × D'' × D''' // t.1.1 + t.2.1.1 + t.2.2.1 = k} ↦
        ‖a t.1.1.1‖ * ‖b t.1.2.1.1‖ * p (c t.1.2.2.1)) :
    HasDiscreteConvAt D' (D'' + D''') a (discreteConv D'' D''' b c) k := by
  rw [hasDiscreteConvAt_def]; intro p hp
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg p _))
    (fun m ↦ ?_) ((tripleRightEquiv D' D'' D''' k).symm.summable_iff.2 (htriple p hp)).sigma
  by_cases ham : a (k - m.1) = 0
  · rw [ham, norm_zero, zero_mul]
    exact tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (apply_nonneg p _)
  · have hinner_d := (hasDiscreteConvAt_def D'' D''' b c m.1).1
      (hasDiscreteConvAt_right_inner_of_tripleSummable htriple m.2.1 m.2.2 ham)
    rw [discreteConv_apply, mul_comm ‖a (k - m.1)‖]
    exact (seminorm_tsum_smul_mul_le p hp (summable_of_seminorm_mul hinner_d) (hinner_d p hp)
      (norm_nonneg _)).trans_eq (tsum_congr fun _ ↦ by
        dsimp only [Function.comp_apply, tripleRightEquiv, Equiv.coe_fn_symm_mk]; ring)

/-- Sharp associativity repair for discrete convolution under joint triple seminorm
summability at `k`. -/
theorem discreteConv_assoc_of_tripleSummable {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {n : ℕ} {D' D'' D''' : Set (Fin n → ℤ)} {a b : (Fin n → ℤ) → ℂ} {c : (Fin n → ℤ) → X}
    {k : Fin n → ℤ}
    (htriple : ∀ p : Seminorm ℂ X, Continuous p →
      Summable fun t : {t : D' × D'' × D''' // t.1.1 + t.2.1.1 + t.2.2.1 = k} ↦
        ‖a t.1.1.1‖ * ‖b t.1.2.1.1‖ * p (c t.1.2.2.1)) :
    discreteConv (D' + D'') D''' (discreteConv D' D'' a b) c k =
      discreteConv D' (D'' + D''') a (discreteConv D'' D''' b c) k := by
  have hL : (∑' t : {t : D' × D'' × D''' // t.1.1 + t.2.1.1 + t.2.2.1 = k},
      a t.1.1.1 • b t.1.2.1.1 • c t.1.2.2.1) =
      discreteConv (D' + D'') D''' (discreteConv D' D'' a b) c k := by
    rw [tsum_sigma_equiv (tripleLeftEquiv D' D'' D''' k) _ (fun p hp ↦ by
      simpa only [map_smul_eq_mul, mul_assoc] using htriple p hp), discreteConv_apply]
    refine tsum_congr fun w ↦ ?_
    by_cases hcw : c w.1 = 0
    · simp only [tripleLeftEquiv, Equiv.coe_fn_symm_mk, hcw, smul_zero, tsum_zero]
    · have hs := Summable.of_norm (by
        simpa only [← norm_mul] using (hasDiscreteConvAt_complex_iff _ _ _ _ _).1
          (hasDiscreteConvAt_left_inner_of_tripleSummable htriple w.2.1 w.2.2 hcw))
      dsimp only [Function.comp_apply, tripleLeftEquiv, Equiv.coe_fn_symm_mk]
      rw [tsum_congr fun _ ↦ smul_smul _ _ _, hs.tsum_smul_const, discreteConv_apply]; rfl
  have hR : (∑' t : {t : D' × D'' × D''' // t.1.1 + t.2.1.1 + t.2.2.1 = k},
      a t.1.1.1 • b t.1.2.1.1 • c t.1.2.2.1) =
      discreteConv D' (D'' + D''') a (discreteConv D'' D''' b c) k := by
    rw [tsum_sigma_equiv (tripleRightEquiv D' D'' D''' k) _ (fun p hp ↦ by
      simpa only [map_smul_eq_mul, mul_assoc] using htriple p hp), discreteConv_apply]
    refine tsum_congr fun m ↦ ?_
    by_cases ham : a (k - m.1) = 0
    · simp only [tripleRightEquiv, Equiv.coe_fn_symm_mk, ham, zero_smul, tsum_zero]
    · have hs := summable_of_seminorm_mul ((hasDiscreteConvAt_def D'' D''' b c m.1).1
        (hasDiscreteConvAt_right_inner_of_tripleSummable htriple m.2.1 m.2.2 ham))
      dsimp only [Function.comp_apply, tripleRightEquiv, Equiv.coe_fn_symm_mk]
      rw [hs.tsum_const_smul, discreteConv_apply]
  exact hL.symm.trans hR

/-- Mixed associativity identity `\eqref{trsic}`: `(a *_0 b) ∘ c = b ∘ (a ∘ c) = a ∘ (b ∘ c)`
under joint triple seminorm summability at `k`. -/
theorem weylConv_faltungConv_assoc {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ}
    {a b : (Fin n → ℤ) → ℂ} {c : (Fin n → ℤ) → X} {k : Fin n → ℤ}
    (htriple : ∀ p : Seminorm ℂ X, Continuous p →
      Summable fun t :
          {t : (natOrthant n) × (natOrthant n) × (Set.univ : Set (Fin n → ℤ)) //
            t.1.1 + t.2.1.1 + t.2.2.1 = k} ↦
        ‖a t.1.1.1‖ * ‖b t.1.2.1.1‖ * p (c t.1.2.2.1)) :
    weylConv (faltungConv a b) c k = weylConv b (weylConv a c) k ∧
      weylConv b (weylConv a c) k = weylConv a (weylConv b c) k := by
  have h1 : weylConv (faltungConv a b) c k = weylConv a (weylConv b c) k := by
    simpa only [weylConv_def, faltungConv_def, natOrthant_add_natOrthant, natOrthant_add_univ]
      using discreteConv_assoc_of_tripleSummable htriple
  let T := {t : (natOrthant n) × (natOrthant n) × (Set.univ : Set (Fin n → ℤ)) //
    t.1.1 + t.2.1.1 + t.2.2.1 = k}
  let e : T ≃ T :=
    { toFun := fun t ↦ ⟨(t.1.2.1, t.1.1, t.1.2.2), add_comm t.1.2.1.1 t.1.1.1 ▸ t.2⟩
      invFun := fun t ↦ ⟨(t.1.2.1, t.1.1, t.1.2.2), add_comm t.1.2.1.1 t.1.1.1 ▸ t.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h2 : weylConv (faltungConv b a) c k = weylConv b (weylConv a c) k := by
    simpa only [weylConv_def, faltungConv_def, natOrthant_add_natOrthant, natOrthant_add_univ]
      using discreteConv_assoc_of_tripleSummable (a := b) (b := a) (c := c)
        fun p hp ↦ (e.summable_iff.2 (htriple p hp)).congr fun _ ↦ congrArg (· * _) (mul_comm _ _)
  rw [faltungConv_comm b a] at h2; exact ⟨h2, h2.symm.trans h1⟩

end Associativity

section ConvolutionTheorem

private lemma not_summable_one {ι : Type*} [Infinite ι] : ¬ Summable fun _ : ι ↦ (1 : ℝ) :=
  fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_cofinite_zero)

private lemma zero_coord_counterexample_zt :
    HasScalarZTransformOn {s : Fin 2 → ℤ | s 0 ≤ 0} {fun i ↦ if i = 0 then 0 else 2}
      (fun s ↦ if s 0 = -1 then (1 : ℂ) else 0) := by
  let z₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 0 else 2
  rw [hasScalarZTransformOn_def]
  refine ⟨⟨0, by simp⟩, ⟨z₀, rfl⟩, fun z hz s hs ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Set.mem_singleton_iff.1 hz]; exact (zPowDefined_iff z₀ (-s)).2 fun i hzi ↦ by
      fin_cases i; exacts [Int.neg_nonneg.2 hs, by simp [z₀] at hzi]
  · rw [Set.mem_singleton_iff.1 hz]
    refine summable_zero.congr fun s : ({s : Fin 2 → ℤ | s 0 ≤ 0} : Set _) ↦ ?_
    by_cases hs1 : s.1 0 = -1 <;> simp [mvNormZPow_def, Fin.prod_univ_two, hs1]

/-- Any nonempty open subset of `Fin n → ℂ` contains a point with all coordinates nonzero. -/
theorem exists_forall_ne_zero_of_isOpen {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) : ∃ z ∈ Ω, ∀ i : Fin n, z i ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := hne; obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen z₀ hz₀
  let z : Fin n → ℂ := fun i ↦ if z₀ i = 0 then ((ε / 2 : ℝ) : ℂ) else z₀ i
  have hdist : dist z z₀ < ε := (dist_pi_lt_iff hε).2 fun i ↦ by
    dsimp [z]; split_ifs with hzi
    · rw [hzi, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · simpa [dist_self] using hε
  exact ⟨z, hsub hdist, fun i ↦ by
    dsimp [z]; split_ifs with hzi; exacts [Complex.ofReal_ne_zero.2 (half_pos hε).ne', hzi]⟩

/-- If `HasZTransformAt Set.univ f z` holds, then every coordinate of `z` is nonzero. -/
theorem forall_ne_zero_of_hasZTransformAt_univ {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {f : (Fin n → ℤ) → X} {z : Fin n → ℂ}
    (hz : HasZTransformAt Set.univ f z) (i : Fin n) : z i ≠ 0 := fun hzi ↦ by
  have hzp := (zPowDefined_iff _ _).1
    (((hasZTransformAt_def Set.univ f z).1 hz).1 (fun _ ↦ 1) (Set.mem_univ _)) i hzi
  simp only [Pi.neg_apply] at hzp; omega

/-- Counterexample showing that if `Ω` contains only points with a zero coordinate (e.g. `Ω =
{(0, 2)}` in `ℂ²`) and `D', D''` contain negative coordinates, then `HasScalarZTransformOn D' Ω a`
and `HasZTransformOn D'' Ω b` need not imply `HasDiscreteConv D' D'' a b`. -/
theorem hasDiscreteConv_of_hasZTransform_zero_coord_counterexample :
    let D' : Set (Fin 2 → ℤ) := {s | s 0 ≤ 0}
    let D'' : Set (Fin 2 → ℤ) := {l | l 0 ≤ 0}
    let Ω : Set (Fin 2 → ℂ) := {fun i ↦ if i = 0 then 0 else 2}
    let a : (Fin 2 → ℤ) → ℂ := fun s ↦ if s 0 = -1 then 1 else 0
    let b : (Fin 2 → ℤ) → ℂ := fun l ↦ if l 0 = -1 then 1 else 0
    HasScalarZTransformOn D' Ω a ∧ HasZTransformOn D'' Ω b ∧ ¬ HasDiscreteConv D' D'' a b := by
  intro D' D'' Ω a b
  have ha_zt := zero_coord_counterexample_zt
  refine ⟨ha_zt, (hasZTransformOn_complex_iff D' Ω a).2 ha_zt, fun hconv ↦ ?_⟩
  let k : Fin 2 → ℤ := fun i ↦ if i = 0 then -2 else 0
  let p1 : Fin 2 → ℤ := fun i ↦ if i = 0 then -1 else 0
  have hk : k ∈ D' + D'' := ⟨p1, by simp [D', p1], p1, by simp [D'', p1],
    funext fun i ↦ by fin_cases i <;> simp [k, p1]⟩
  have hat := (hasDiscreteConvAt_complex_iff _ _ _ _ _).1
    ((hasDiscreteConv_def _ _ _ _).1 hconv k hk)
  let g : ℤ → {l : Fin 2 → ℤ // l ∈ D'' ∧ k - l ∈ D'} :=
    fun m ↦ ⟨fun i ↦ if i = 0 then -1 else m, by simp [D''], by simp [D', k]⟩
  exact not_summable_one <| (hat.comp_injective (fun m₁ m₂ h ↦ by
    simpa [g] using congr_fun (congrArg Subtype.val h) 1 : Function.Injective g)).congr
    fun m ↦ by simp [g, a, b, k]

/-- Pointwise convergence of discrete convolution at `k ∈ D' + D''` whenever some `z ∈ Ω` has
`mvNormZPow z (-k) ≠ 0`. -/
theorem hasDiscreteConvAt_of_hasZTransform_of_mvNormZPow_ne_zero {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] {n : ℕ} {D' D'' : Set (Fin n → ℤ)}
    {Ω : Set (Fin n → ℂ)} {a : (Fin n → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' Ω a) (hb : HasZTransformOn D'' Ω b)
    {z : Fin n → ℂ} (hz : z ∈ Ω) {k : Fin n → ℤ} (hk : k ∈ D' + D'')
    (hnz : mvNormZPow z (-k) ≠ 0) : HasDiscreteConvAt D' D'' a b k := by
  rw [← hasSliceDiscreteConvAt_refl_iff]
  exact sliceConvAt_aux (RelEmbedding.refl (· ≤ ·)) ((Set.image_id Ω).symm ▸ ha) hb hz
    (by rwa [sliceConvDom_refl]) hnz

/-- Convergence of the discrete convolution `(a *_D b)` when some point `z ∈ Ω` has all
coordinates nonzero. -/
theorem hasDiscreteConv_of_hasZTransform {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D' D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    {a : (Fin n → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' Ω a) (hb : HasZTransformOn D'' Ω b)
    (hΩ0 : ∃ z ∈ Ω, ∀ i : Fin n, z i ≠ 0) : HasDiscreteConv D' D'' a b := by
  obtain ⟨z, hz, hzi⟩ := hΩ0
  exact (hasDiscreteConv_def _ _ _ _).2 fun k hk ↦
    hasDiscreteConvAt_of_hasZTransform_of_mvNormZPow_ne_zero ha hb hz hk
      (mvNormZPow_ne_zero_of_forall hzi (-k))

/-- Convergence of `(a *_D b)` when `Ω` is open and nonempty. -/
theorem hasDiscreteConv_of_hasZTransform_of_isOpen {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D' D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    {a : (Fin n → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (hopen : IsOpen Ω) (ha : HasScalarZTransformOn D' Ω a) (hb : HasZTransformOn D'' Ω b) :
    HasDiscreteConv D' D'' a b :=
  hasDiscreteConv_of_hasZTransform ha hb
    (exists_forall_ne_zero_of_isOpen hopen ((hasScalarZTransformOn_def D' Ω a).1 ha).2.1)

/-- Convergence of `(a *_D b)` when `D'' = Set.univ`. -/
theorem hasDiscreteConv_of_hasZTransform_of_univ_right {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] {n : ℕ} {D' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    {a : (Fin n → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' Ω a) (hb : HasZTransformOn Set.univ Ω b) :
    HasDiscreteConv D' Set.univ a b := by
  obtain ⟨z, hz⟩ := ((hasZTransformOn_def Set.univ Ω b).1 hb).2.1
  exact hasDiscreteConv_of_hasZTransform ha hb
    ⟨z, hz, forall_ne_zero_of_hasZTransformAt_univ (((hasZTransformOn_def _ _ _).1 hb).2.2 z hz)⟩

/-- Convergence of `(a *_D b)` when `D' = Set.univ`. -/
theorem hasDiscreteConv_of_hasZTransform_of_univ_left {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] {n : ℕ} {D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    {a : (Fin n → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn Set.univ Ω a) (hb : HasZTransformOn D'' Ω b) :
    HasDiscreteConv Set.univ D'' a b := by
  obtain ⟨z, hz⟩ := ((hasScalarZTransformOn_def Set.univ Ω a).1 ha).2.1
  exact hasDiscreteConv_of_hasZTransform ha hb ⟨z, hz, forall_ne_zero_of_hasZTransformAt_univ
    (((hasZTransformOn_def Set.univ Ω a).1 ((hasZTransformOn_complex_iff _ _ _).2 ha)).2.2 z hz)⟩

/-- Unconditional convergence of `(a *_D b)` in dimension `n = 1` from $Z$-transform
existence on any nonempty `Ω ⊆ ℂ`. -/
theorem hasDiscreteConv_of_hasZTransform_1d {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {D' D'' : Set (Fin 1 → ℤ)} {Ω : Set (Fin 1 → ℂ)}
    {a : (Fin 1 → ℤ) → ℂ} {b : (Fin 1 → ℤ) → X}
    (ha : HasScalarZTransformOn D' Ω a) (hb : HasZTransformOn D'' Ω b) :
    HasDiscreteConv D' D'' a b := by
  obtain ⟨z, hz⟩ := ((hasScalarZTransformOn_def D' Ω a).1 ha).2.1
  by_cases hz0 : z 0 = 0
  · refine (hasDiscreteConv_def _ _ _ _).2 fun k _ ↦
      (hasDiscreteConvAt_def _ _ _ _ _).2 fun p _ ↦ ?_
    have hza := ((hasScalarZTransformOn_def D' Ω a).1 ha).2.2.1 z hz
    have hzb := ((hasZTransformAt_def D'' b z).1 (((hasZTransformOn_def D'' Ω b).1 hb).2.2 z hz)).1
    have : Finite {l : Fin 1 → ℤ // l ∈ D'' ∧ k - l ∈ D'} :=
      (((Set.finite_Icc (k 0) 0).preimage fun _ _ _ _ h ↦ fin1_val_eq h).subset
        (show {l | l ∈ D'' ∧ k - l ∈ D'} ⊆ (fun f : Fin 1 → ℤ ↦ f 0) ⁻¹' Set.Icc (k 0) 0
          from fun l hl ↦ by
            have h1 := (zPowDefined_iff _ _).1 (hzb l hl.1) 0 hz0
            have h2 := (zPowDefined_iff _ _).1 (hza (k - l) hl.2) 0 hz0
            simp only [Pi.neg_apply, Pi.sub_apply, Set.mem_preimage, Set.mem_Icc] at h1 h2 ⊢
            exact ⟨by omega, by omega⟩)).to_subtype
    exact Summable.of_finite
  · exact hasDiscreteConv_of_hasZTransform ha hb ⟨z, hz, fun i ↦ by rwa [Subsingleton.elim i 0]⟩

/-- Unconditional well-definedness of the multidimensional $Z$-transform of `discreteConv D' D''
a b` on `D' + D''` in `Ω`. -/
theorem hasZTransformOn_discreteConv {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {n : ℕ} {D' D'' : Set (Fin n → ℤ)}
    {Ω : Set (Fin n → ℂ)} {a : (Fin n → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' Ω a) (hb : HasZTransformOn D'' Ω b) :
    HasZTransformOn (D' + D'') Ω (discreteConv D' D'' a b) := by
  have h := sliceHasZTransformOn_aux (RelEmbedding.refl (· ≤ ·))
    (sliceConvDom_refl D' D'' ▸ ((hasScalarZTransformOn_def D' Ω a).1 ha).1.add
      ((hasZTransformOn_def D'' Ω b).1 hb).1) ((Set.image_id Ω).symm ▸ ha) hb
  rwa [sliceConvDom_refl, sliceDiscreteConv_refl] at h

/-- Multidimensional vector-valued convolution theorem:
`zTransform (D' + D'') (discreteConv D' D'' a b) z = scalarZTransform D' a z • zTransform D'' b z`
for all `z ∈ Ω`, unconditionally without extra nonzero-coordinate restrictions. -/
theorem zTransform_discreteConv {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ}
    {D' D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    {a : (Fin n → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' Ω a) (hb : HasZTransformOn D'' Ω b)
    {z : Fin n → ℂ} (hz : z ∈ Ω) :
    zTransform (D' + D'') (discreteConv D' D'' a b) z =
      scalarZTransform D' a z • zTransform D'' b z := by
  have h := sliceZTransform_aux (RelEmbedding.refl (· ≤ ·)) ((Set.image_id Ω).symm ▸ ha) hb hz
  rwa [sliceConvDom_refl, sliceDiscreteConv_refl] at h

/-- Triple seminorm summability deduced from multidimensional $Z$-transform existence at a point
with all coordinates nonzero (justifying associativity via the convolution theorem). -/
theorem tripleSummable_of_hasZTransform {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D' D'' D''' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    {a b : (Fin n → ℤ) → ℂ} {c : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' Ω a) (hb : HasScalarZTransformOn D'' Ω b)
    (hc : HasZTransformOn D''' Ω c) {z : Fin n → ℂ} (hz : z ∈ Ω) (hzi : ∀ i : Fin n, z i ≠ 0)
    (k : Fin n → ℤ) (p : Seminorm ℂ X) (hp : Continuous p) :
    Summable fun t : {t : D' × D'' × D''' // t.1.1 + t.2.1.1 + t.2.2.1 = k} ↦
      ‖a t.1.1.1‖ * ‖b t.1.2.1.1‖ * p (c t.1.2.2.1) := by
  have hab := (((hasScalarZTransformOn_def D' Ω a).1 ha).2.2.2 z hz).mul_of_nonneg
    (((hasScalarZTransformOn_def D'' Ω b).1 hb).2.2.2 z hz)
    (fun _ ↦ mul_nonneg (norm_nonneg _) (mvNormZPow_nonneg _ _))
    (fun _ ↦ mul_nonneg (norm_nonneg _) (mvNormZPow_nonneg _ _))
  have hc_a := (hasZTransformAt_def D''' c z).1 (((hasZTransformOn_def D''' Ω c).1 hc).2.2 z hz)
  have hsub := ((Equiv.prodAssoc D' D'' D''').symm.summable_iff.2 (hab.mul_of_nonneg (hc_a.2 p hp)
    (fun _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (mvNormZPow_nonneg _ _))
      (mul_nonneg (norm_nonneg _) (mvNormZPow_nonneg _ _)))
    (fun _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _)))).subtype
    fun t : D' × D'' × D''' ↦ t.1.1 + t.2.1.1 + t.2.2.1 = k
  exact (hsub.mul_right (mvNormZPow z (-k))⁻¹).congr fun t ↦ by
    have hzp := zPowDefined_of_ne_zero hzi
    have hzk : mvNormZPow z (-k) =
        mvNormZPow z (-t.1.1.1) * mvNormZPow z (-t.1.2.1.1) * mvNormZPow z (-t.1.2.2.1) := by
      rw [show -k = (-t.1.1.1 + -t.1.2.1.1) + -t.1.2.2.1 by rw [← neg_add, ← neg_add, t.2],
        mvNormZPow_add (hzp _) (hzp _), mvNormZPow_add (hzp _) (hzp _)]
    dsimp only [Function.comp_apply, Equiv.prodAssoc, Equiv.coe_fn_symm_mk]
    rw [← mul_one (‖a _‖ * ‖b _‖ * p _),
      ← mul_inv_cancel₀ (mvNormZPow_ne_zero_of_forall hzi (-k)), ← mul_assoc, hzk]; ring

end ConvolutionTheorem

section PartialConvolution

/-- Bijection between `l`-element subsets of `Fin n` and `{j : ℕ // 1 ≤ j ∧ j ≤ n.choose l}`.
-/
def finset_card_equiv_choose (n l : ℕ) :
    {S : Finset (Fin n) // S.card = l} ≃ {j : ℕ // 1 ≤ j ∧ j ≤ n.choose l} :=
  (Equiv.subtypeEquivRight (fun S : Finset (Fin n) ↦ by simp [Finset.mem_powersetCard]) :
      _ ≃ Finset.powersetCard l (Finset.univ : Finset (Fin n))).trans <|
    (Fintype.equivFinOfCardEq
      (by rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin])).trans
      { toFun := fun i ↦ ⟨i.1 + 1, Nat.succ_pos i.1, Nat.succ_le_of_lt i.2⟩
        invFun := fun j ↦ ⟨j.1 - 1, Nat.sub_lt_right_of_lt_add j.2.1 (Nat.lt_succ_of_le j.2.2)⟩
        left_inv := fun i ↦ Fin.ext (Nat.add_sub_cancel i.1 1)
        right_inv := fun j ↦ Subtype.ext (Nat.sub_add_cancel j.2.1) }

/-- Bijection between order embeddings `Fin l ↪o Fin n` and `l`-element subsets of `Fin n`. -/
def orderEmbEquivFinsetCard (n l : ℕ) :
    (Fin l ↪o Fin n) ≃ {S : Finset (Fin n) // S.card = l} where
  toFun ι := ⟨Finset.univ.image ι,
    by rw [Finset.card_image_of_injective _ ι.injective, Finset.card_fin]⟩
  invFun S := S.1.orderEmbOfFin S.2
  left_inv ι := RelEmbedding.ext fun r ↦ congrFun ((StrictMono.range_inj_of_wellFoundedLT
    (Finset.orderEmbOfFin _ _).strictMono ι.strictMono).1
      (by rw [Finset.range_orderEmbOfFin]; ext x; simp [Set.mem_range])) r
  right_inv S := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ Finset.orderEmbOfFin_mem S.1 S.2 r,
      fun hx ↦ Set.mem_range.1 ((Finset.range_orderEmbOfFin S.1 S.2).symm ▸ Finset.mem_coe.2 hx)⟩

/-- Bijection between order embeddings `Fin l ↪o Fin n` and `{j : ℕ // 1 ≤ j ∧ j ≤ n.choose
l}`. -/
def orderEmbEquivChoose (n l : ℕ) :
    (Fin l ↪o Fin n) ≃ {j : ℕ // 1 ≤ j ∧ j ≤ n.choose l} :=
  (orderEmbEquivFinsetCard n l).trans (finset_card_equiv_choose n l)

/-- When both `D' = Set.univ` and `D'' = Set.univ`, the slice fiber is `Set.univ`. -/
theorem sliceConvFiber_eq_univ_of_univ {n l : ℕ} (ι : Fin l ↪o Fin n) (k : Fin n → ℤ) :
    sliceConvFiber ι Set.univ Set.univ k = Set.univ := by ext w; simp [mem_sliceConvFiber_iff]

/-- When `D'' = Set.univ`, the slice fiber equals `{w | (k ∘ ι) - w ∈ D'}`. -/
theorem sliceConvFiber_univ_right {n l : ℕ} (ι : Fin l ↪o Fin n) (D' : Set (Fin l → ℤ))
    (k : Fin n → ℤ) : sliceConvFiber ι D' Set.univ k = {w | (k ∘ ι) - w ∈ D'} := by
  ext w; simp [mem_sliceConvFiber_iff]

/-- Counterexample showing that `D'' = Set.univ` alone does not imply `sliceConvFiber ι D' D'' k =
Set.univ` whenever `D' ≠ Set.univ` and `l ≥ 1`. -/
theorem sliceConvFiber_univ_right_counterexample :
    let ι : Fin 1 ↪o Fin 1 := RelEmbedding.refl (· ≤ ·)
    let D' : Set (Fin 1 → ℤ) := natOrthant 1
    sliceConvFiber ι D' Set.univ 0 ≠ Set.univ := fun h ↦ by
  have h0 := mem_natOrthant.1 (mem_sliceConvFiber_iff.1 (show (1 : Fin 1 → ℤ) ∈ sliceConvFiber
    (RelEmbedding.refl (· ≤ ·)) (natOrthant 1) Set.univ 0 from h.symm ▸ Set.mem_univ 1)).1 0
  simp at h0

/-- When `D'' = Set.univ` and `D'` is nonempty, `sliceConvDom ι D' Set.univ = Set.univ`. -/
theorem sliceConvDom_eq_univ_of_univ {n l : ℕ} (ι : Fin l ↪o Fin n)
    {D' : Set (Fin l → ℤ)} (hD' : D'.Nonempty) : sliceConvDom ι D' Set.univ = Set.univ := by
  ext k; obtain ⟨s₀, hs₀⟩ := hD'; simp only [mem_sliceConvDom_iff, Set.mem_univ, iff_true]
  exact ⟨(k ∘ ι) - s₀,
    mem_sliceConvFiber_iff.2 ⟨by simpa only [sub_sub_cancel] using hs₀, trivial⟩⟩

/-- Nonemptiness of `sliceConvDom ι D' D''` whenever both `D'` and `D''` are nonempty. -/
theorem sliceConvDom_nonempty {n l : ℕ} (ι : Fin l ↪o Fin n)
    {D' : Set (Fin l → ℤ)} {D'' : Set (Fin n → ℤ)}
    (hD' : D'.Nonempty) (hD'' : D''.Nonempty) : (sliceConvDom ι D' D'').Nonempty := by
  obtain ⟨s₀, hs₀⟩ := hD'; obtain ⟨u₀, hu₀⟩ := hD''
  exact ⟨sliceReplace ι u₀ (s₀ + u₀ ∘ ι), mem_sliceConvDom_iff.2 ⟨u₀ ∘ ι, mem_sliceConvFiber_iff.2
    ⟨by rw [sliceReplace_comp, add_sub_cancel_right]; exact hs₀, by rwa [sliceReplace_idem]⟩⟩⟩

/-- Any order embedding `Fin n ↪o Fin n` is the identity function. -/
theorem orderEmbedding_fin_apply {n : ℕ} (ι : Fin n ↪o Fin n) (i : Fin n) : ι i = i := by
  have h2 : ι i ≤ i := Fin.rev_le_rev.1 <| by
    simpa using (Fin.rev_strictAnti.comp
      (ι.strictMono.comp_strictAnti Fin.rev_strictAnti)).id_le (Fin.rev i)
  exact le_antisymm h2 (ι.strictMono.id_le i)

private lemma orderEmbedding_fin_eq_refl {n : ℕ} (ι : Fin n ↪o Fin n) :
    ι = RelEmbedding.refl (· ≤ ·) := RelEmbedding.ext (orderEmbedding_fin_apply ι)

/-- For `l = n`, `sliceReplace ι k w` equals `w`. -/
theorem sliceReplace_full {n : ℕ} (ι : Fin n ↪o Fin n) (k w : Fin n → ℤ) :
    sliceReplace ι k w = w := by rw [orderEmbedding_fin_eq_refl ι, sliceReplace_refl]

/-- For `l = n`, `sliceConvFiber ι D' D'' k` coincides with `{w | w ∈ D'' ∧ k - w ∈ D'}`. -/
theorem sliceConvFiber_full {n : ℕ} (ι : Fin n ↪o Fin n) (D' D'' : Set (Fin n → ℤ))
    (k : Fin n → ℤ) : sliceConvFiber ι D' D'' k = {w | w ∈ D'' ∧ k - w ∈ D'} := by
  ext w; rw [mem_sliceConvFiber_iff, sliceReplace_full, orderEmbedding_fin_eq_refl ι]
  exact and_comm

/-- For `l = n`, `sliceConvDom ι D' D''` coincides with `D' + D''`. -/
theorem sliceConvDom_full {n : ℕ} (ι : Fin n ↪o Fin n) (D' D'' : Set (Fin n → ℤ)) :
    sliceConvDom ι D' D'' = D' + D'' := by rw [orderEmbedding_fin_eq_refl ι, sliceConvDom_refl]

/-- For `l = n`, `HasSliceDiscreteConv ι D' D'' a b` is equivalent to
`HasDiscreteConv D' D'' a b`. -/
theorem hasSliceDiscreteConv_full_iff {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} (ι : Fin n ↪o Fin n) (D' D'' : Set (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) :
    HasSliceDiscreteConv ι D' D'' a b ↔ HasDiscreteConv D' D'' a b := by
  rw [orderEmbedding_fin_eq_refl ι, hasSliceDiscreteConv_def, hasDiscreteConv_def,
    sliceConvDom_refl]; exact forall₂_congr fun k _ ↦ hasSliceDiscreteConvAt_refl_iff D' D'' a b k

/-- For `l = n`, the partial-variable discrete convolution `sliceDiscreteConv ι D' D'' a b`
equals `discreteConv D' D'' a b`. -/
theorem sliceDiscreteConv_full_eq_discreteConv {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} (ι : Fin n ↪o Fin n) (D' D'' : Set (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) :
    sliceDiscreteConv ι D' D'' a b = discreteConv D' D'' a b := by
  rw [orderEmbedding_fin_eq_refl ι, sliceDiscreteConv_refl]

/-- Counterexample showing that if every point in `Ω` has a zero coordinate, partial-variable
convolution convergence `HasSliceDiscreteConv` may fail even under `HasScalarZTransformOn` and
`HasZTransformOn`. -/
theorem hasSliceDiscreteConv_of_hasZTransform_zero_coord_counterexample :
    let ι : Fin 1 ↪o Fin 2 := ⟨⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      fun {a b} ↦ by simp [Subsingleton.elim a 0, Subsingleton.elim b 0]⟩
    let D' : Set (Fin 1 → ℤ) := natOrthant 1
    let D'' : Set (Fin 2 → ℤ) := {u | u 0 ≤ 0}
    let Ω : Set (Fin 2 → ℂ) := {fun i ↦ if i = 0 then 0 else 2}
    let a : (Fin 1 → ℤ) → ℂ := fun _ ↦ 1
    let b : (Fin 2 → ℤ) → ℂ := fun u ↦ if u 0 = -1 then 1 else 0
    HasScalarZTransformOn D' ((fun z ↦ z ∘ ι) '' Ω) a ∧
      HasZTransformOn D'' Ω b ∧ ¬ HasSliceDiscreteConv ι D' D'' a b := by
  intro ι D' D'' Ω a b
  let z₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 0 else 2
  have hι : ∀ r : Fin 1, ι r = 1 := fun _ ↦ rfl
  refine ⟨?_, (hasZTransformOn_complex_iff _ _ _).2 zero_coord_counterexample_zt, fun hconv ↦ ?_⟩
  · rw [hasScalarZTransformOn_def]
    refine ⟨⟨0, mem_natOrthant.2 fun _ ↦ le_rfl⟩, ⟨z₀ ∘ ι, z₀, rfl, rfl⟩,
      fun _ ⟨_, hz, he⟩ _ _ ↦ (zPowDefined_iff _ _).2 fun r hzr ↦ by
        rw [← he, Set.mem_singleton_iff.1 hz] at hzr; simp [hι] at hzr,
      fun _ ⟨_, hz, he⟩ ↦ ?_⟩
    rw [← he, Set.mem_singleton_iff.1 hz]
    let e : ℕ ≃ D' :=
      { toFun := fun m ↦ ⟨fun _ ↦ m, mem_natOrthant.2 fun _ ↦ Int.natCast_nonneg m⟩
        invFun := fun s ↦ (s.1 0).toNat, left_inv := Int.toNat_natCast
        right_inv := fun s ↦
          Subtype.ext (fin1_val_eq (Int.toNat_of_nonneg (mem_natOrthant.1 s.2 0))) }
    rw [← e.summable_iff, show ((fun s : D' ↦ ‖a s.1‖ * mvNormZPow (z₀ ∘ ι) (-s.1)) ∘ e) =
        fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m from funext fun m ↦ by
      simp [a, mvNormZPow_def, e, z₀, hι, zpow_neg]]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · let k : Fin 2 → ℤ := fun i ↦ if i = 0 then -1 else 0
    have h0not : (0 : Fin 2) ∉ Set.range ι := fun ⟨r, hr⟩ ↦ by simp [hι] at hr
    have hmem (m : ℕ) : (fun _ : Fin 1 ↦ -(m : ℤ)) ∈ sliceConvFiber ι D' D'' k :=
      mem_sliceConvFiber_iff.2 ⟨mem_natOrthant.2 fun r ↦ by simp [Subsingleton.elim r 0, k, hι],
        by simp [D'', sliceReplace_apply_not_mem _ _ _ h0not, k]⟩
    have hnorm : Summable fun w : sliceConvFiber ι D' D'' k ↦
        ‖a ((k ∘ ι) - w.1)‖ * ‖b (sliceReplace ι k w.1)‖ := by
      simpa only [coe_normSeminorm] using (hasSliceDiscreteConvAt_def _ _ _ _ _ _).1
        ((hasSliceDiscreteConv_def _ _ _ _ _).1 hconv k (mem_sliceConvDom_iff.2 ⟨_, hmem 0⟩))
        (normSeminorm ℂ ℂ) continuous_norm
    let g : ℕ → sliceConvFiber ι D' D'' k := fun m ↦ ⟨_, hmem m⟩
    exact not_summable_one <| (hnorm.comp_injective (fun m₁ m₂ h ↦ by
      simpa [g] using congr_fun (congrArg Subtype.val h) 0 : Function.Injective g)).congr
      fun m ↦ by simp [g, a, b, sliceReplace_apply_not_mem _ _ _ h0not, k]

/-- Pointwise convergence of partial-variable discrete convolution at `k ∈ sliceConvDom ι D' D''`
whenever some `z ∈ Ω` satisfies `mvNormZPow z (-k) ≠ 0`. -/
theorem hasSliceDiscreteConvAt_of_hasZTransform_of_mvNormZPow_ne_zero {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] {n l : ℕ} (ι : Fin l ↪o Fin n)
    {D' : Set (Fin l → ℤ)} {D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    {a : (Fin l → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' ((fun z ↦ z ∘ ι) '' Ω) a)
    (hb : HasZTransformOn D'' Ω b) {z : Fin n → ℂ} (hz : z ∈ Ω)
    {k : Fin n → ℤ} (hk : k ∈ sliceConvDom ι D' D'') (hnz : mvNormZPow z (-k) ≠ 0) :
    HasSliceDiscreteConvAt ι D' D'' a b k := sliceConvAt_aux ι ha hb hz hk hnz

/-- Convergence of the partial-variable discrete convolution `sliceDiscreteConv ι D' D'' a b`
when some point `z ∈ Ω` has all coordinates nonzero. -/
theorem hasSliceDiscreteConv_of_hasZTransform {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n l : ℕ} (ι : Fin l ↪o Fin n)
    {D' : Set (Fin l → ℤ)} {D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    {a : (Fin l → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' ((fun z ↦ z ∘ ι) '' Ω) a)
    (hb : HasZTransformOn D'' Ω b) (hΩ0 : ∃ z ∈ Ω, ∀ i : Fin n, z i ≠ 0) :
    HasSliceDiscreteConv ι D' D'' a b := by
  obtain ⟨z, hz, hzi⟩ := hΩ0
  exact (hasSliceDiscreteConv_def _ _ _ _ _).2 fun k hk ↦
    sliceConvAt_aux ι ha hb hz hk (mvNormZPow_ne_zero_of_forall hzi (-k))

/-- Convergence of `sliceDiscreteConv ι D' D'' a b` when `Ω` is open and nonempty. -/
theorem hasSliceDiscreteConv_of_hasZTransform_of_isOpen {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n l : ℕ} (ι : Fin l ↪o Fin n)
    {D' : Set (Fin l → ℤ)} {D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    {a : (Fin l → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (hopen : IsOpen Ω) (ha : HasScalarZTransformOn D' ((fun z ↦ z ∘ ι) '' Ω) a)
    (hb : HasZTransformOn D'' Ω b) : HasSliceDiscreteConv ι D' D'' a b :=
  hasSliceDiscreteConv_of_hasZTransform ι ha hb
    (exists_forall_ne_zero_of_isOpen hopen ((hasZTransformOn_def D'' Ω b).1 hb).2.1)

/-- Convergence of `sliceDiscreteConv ι D' Set.univ a b` when `D'' = Set.univ`. -/
theorem hasSliceDiscreteConv_of_hasZTransform_of_univ_right {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] {n l : ℕ} (ι : Fin l ↪o Fin n)
    {D' : Set (Fin l → ℤ)} {Ω : Set (Fin n → ℂ)}
    {a : (Fin l → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' ((fun z ↦ z ∘ ι) '' Ω) a)
    (hb : HasZTransformOn Set.univ Ω b) : HasSliceDiscreteConv ι D' Set.univ a b := by
  obtain ⟨z, hz⟩ := ((hasZTransformOn_def Set.univ Ω b).1 hb).2.1
  exact hasSliceDiscreteConv_of_hasZTransform ι ha hb
    ⟨z, hz, forall_ne_zero_of_hasZTransformAt_univ (((hasZTransformOn_def _ _ _).1 hb).2.2 z hz)⟩

/-- Unconditional well-definedness of the multidimensional $Z$-transform of
`sliceDiscreteConv ι D' D'' a b` on `sliceConvDom ι D' D''` in `Ω`. -/
theorem hasZTransformOn_sliceDiscreteConv {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {n l : ℕ} (ι : Fin l ↪o Fin n)
    {D' : Set (Fin l → ℤ)} {D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    {a : (Fin l → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' ((fun z ↦ z ∘ ι) '' Ω) a)
    (hb : HasZTransformOn D'' Ω b) :
    HasZTransformOn (sliceConvDom ι D' D'') Ω (sliceDiscreteConv ι D' D'' a b) :=
  sliceHasZTransformOn_aux ι (sliceConvDom_nonempty ι ((hasScalarZTransformOn_def D' _ a).1 ha).1
    ((hasZTransformOn_def D'' Ω b).1 hb).1) ha hb

/-- Convolution theorem for partial-variable discrete convolution:
`zTransform (sliceConvDom ι D' D'') (sliceDiscreteConv ι D' D'' a b) z = scalarZTransform D' a
(z ∘ ι) • zTransform D'' b z` for all `z ∈ Ω`. -/
theorem zTransform_sliceDiscreteConv {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n l : ℕ} (ι : Fin l ↪o Fin n)
    {D' : Set (Fin l → ℤ)} {D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    {a : (Fin l → ℤ) → ℂ} {b : (Fin n → ℤ) → X}
    (ha : HasScalarZTransformOn D' ((fun z ↦ z ∘ ι) '' Ω) a)
    (hb : HasZTransformOn D'' Ω b) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    zTransform (sliceConvDom ι D' D'') (sliceDiscreteConv ι D' D'' a b) z =
      scalarZTransform D' a (z ∘ ι) • zTransform D'' b z := sliceZTransform_aux ι ha hb hz

end PartialConvolution

section WeylFractionalZTransform

/-- Any point `z` in the bilateral $Z$-transform convergence set `Ω` (with `D = Set.univ`) is
nonzero. -/
theorem ne_zero_of_hasZTransform1DOn_univ {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} {u : ℤ → X}
    (hu : HasZTransform1DOn Set.univ Ω u) {z : ℂ} (hz : z ∈ Ω) : z ≠ 0 := fun hz0 ↦ by
  have := ((hasZTransform1DOn_def Set.univ Ω u).1 hu).2.2.1 z hz 1 (Set.mem_univ 1) hz0; omega

private def weylFiberEquiv (k : ℤ) :
    ℕ ≃ {l : Fin 1 → ℤ // l ∈ (Set.univ : Set (Fin 1 → ℤ)) ∧ (fun _ ↦ k) - l ∈ natOrthant 1} where
  toFun s := ⟨fun _ ↦ k - (s : ℤ), trivial, mem_natOrthant.2 fun _ ↦ by simp⟩
  invFun l := (k - l.1 0).toNat; left_inv s := by simp
  right_inv l := Subtype.ext (fin1_val_eq (by
    have := Int.toNat_of_nonneg (mem_natOrthant.1 l.2.2 0); dsimp at this ⊢; linarith))

private def shiftUnivEquiv (j : ℤ) : (Set.univ : Set ℤ) ≃ (Set.univ : Set ℤ) where
  toFun k := ⟨k.1 + j, trivial⟩; invFun m := ⟨m.1 - j, trivial⟩
  left_inv k := Subtype.ext (add_sub_cancel_right k.1 j)
  right_inv m := Subtype.ext (sub_add_cancel m.1 j)

private lemma preimage_ici_eq_natOrthant :
    (fun k : Fin 1 → ℤ ↦ k 0) ⁻¹' Set.Ici (0 : ℤ) = natOrthant 1 := by
  ext k; simp only [Set.mem_preimage, Set.mem_Ici, mem_natOrthant]
  exact ⟨fun h i ↦ Subsingleton.elim i 0 ▸ h, fun h ↦ h 0⟩

private lemma summable_z_univ_1d {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {Ω : Set ℂ} {g : ℤ → X}
    (hg : HasZTransform1DOn Set.univ Ω g) {z : ℂ} (hz : z ∈ Ω) :
    Summable fun k : (Set.univ : Set ℤ) ↦ z ^ (-k.1) • g k.1 :=
  ((Equiv.mk (fun k : (Set.univ : Set (Fin 1 → ℤ)) ↦ (⟨k.1 0, trivial⟩ : (Set.univ : Set ℤ)))
      (fun m ↦ ⟨fun _ ↦ m.1, trivial⟩) (fun k ↦ Subtype.ext (fin1_val_eq rfl))
      fun _ ↦ rfl).symm.summable_iff.2 (((hasZTransformOn_def _ _ _).1
    ((hasZTransform1DOn_iff_mv Set.univ Ω g).1 hg)).2.2 (fun _ ↦ z) hz).summable).congr
      fun _ ↦ by simp [mvZPow_def]

private lemma weyl_mv_setup {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {Ω : Set ℂ} {a : ℕ → ℂ} {u : ℤ → X}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) :
    HasScalarZTransformOn (natOrthant 1) ((fun z : Fin 1 → ℂ ↦ z 0) ⁻¹' Ω)
      (fun k ↦ a (k 0).toNat) ∧
      HasZTransformOn Set.univ ((fun z : Fin 1 → ℂ ↦ z 0) ⁻¹' Ω) (fun k ↦ u (k 0)) :=
  ⟨(hasZTransformOn_complex_iff _ _ _).1 (preimage_ici_eq_natOrthant ▸
      (hasZTransform1DOn_iff_mv _ _ _).1 ((hasZTransform1DOn_complex_iff _ _ _).2 ha)),
    Set.preimage_univ ▸ (hasZTransform1DOn_iff_mv Set.univ Ω u).1 hu⟩

private lemma weylDeriv_eq_discreteConv {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] (a : ℕ → ℂ) (u : ℤ → X) (k : Fin 1 → ℤ) :
    weylDeriv a u (k 0) =
      discreteConv (natOrthant 1) Set.univ (fun m ↦ a (m 0).toNat) (fun m ↦ u (m 0)) k := by
  rw [fin1_val_eq (f := k) (g := fun _ ↦ k 0) rfl, weylDeriv_apply, discreteConv_apply,
    ← (weylFiberEquiv (k 0)).tsum_eq]; exact tsum_congr fun s ↦ by simp [weylFiberEquiv]

private lemma weylFracDeriv_eq_sum {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (a : ℕ → ℂ) (m : ℕ) (u : ℤ → X) (k : ℤ) :
    weylFracDeriv a m u k = ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ (m - j) * (m.choose j : ℂ)) • weylDeriv a u (k + (j : ℤ)) := by
  rw [weylFracDeriv_apply, fwdDiff_iter_eq_sum_shift (1 : ℤ) (weylDeriv a u) m k]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Int.cast_smul_eq_zsmul ℂ, nsmul_eq_mul, mul_one]; push_cast; rfl

/-- Absolute convergence of the generalized Weyl derivative `HasWeylDeriv a u` from 1D
$Z$-transform convergence of `a` on `ℕ₀` and `u` on `ℤ`. -/
theorem hasWeylDeriv_of_hasZTransform1D {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} {a : ℕ → ℂ} {u : ℤ → X}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) : HasWeylDeriv a u := by
  obtain ⟨ha_mv, hu_mv⟩ := weyl_mv_setup ha hu
  rw [hasWeylDeriv_def]; intro p hp k
  have hat := (hasDiscreteConvAt_def _ _ _ _ _).1 ((hasDiscreteConv_def _ _ _ _).1
    (hasDiscreteConv_of_hasZTransform_of_univ_right ha_mv hu_mv) (fun _ ↦ k)
    (by rw [natOrthant_add_univ]; trivial)) p hp
  exact ((weylFiberEquiv k).summable_iff.2 hat).congr fun s ↦ by simp [weylFiberEquiv]

/-- Existence of the 1D bilateral $Z$-transform of `weylDeriv a u` on `Ω`. -/
theorem hasZTransform1DOn_weylDeriv {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {Ω : Set ℂ} {a : ℕ → ℂ} {u : ℤ → X}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) : HasZTransform1DOn Set.univ Ω (weylDeriv a u) := by
  obtain ⟨ha_mv, hu_mv⟩ := weyl_mv_setup ha hu
  have hmv := natOrthant_add_univ 1 ▸ hasZTransformOn_discreteConv ha_mv hu_mv
  rw [hasZTransform1DOn_iff_mv]; change HasZTransformOn Set.univ _ _
  rwa [funext (weylDeriv_eq_discreteConv a u)]

/-- Convolution formula for the 1D $Z$-transform of the generalized Weyl derivative:
`zTransform1D Set.univ (weylDeriv a u) z = scalarZTransform1D (Set.Ici 0) (fun k ↦ a k.toNat) z •
zTransform1D Set.univ u z`. -/
theorem zTransform1D_weylDeriv {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {Ω : Set ℂ} {a : ℕ → ℂ}
    {u : ℤ → X} (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) {z : ℂ} (hz : z ∈ Ω) :
    zTransform1D Set.univ (weylDeriv a u) z =
      scalarZTransform1D (Set.Ici (0 : ℤ)) (fun k ↦ a k.toNat) z • zTransform1D Set.univ u z := by
  obtain ⟨ha_mv, hu_mv⟩ := weyl_mv_setup ha hu
  have hzt := zTransform_discreteConv ha_mv hu_mv (z := fun _ ↦ z) hz
  rw [natOrthant_add_univ, scalarZTransform_eq_zTransform] at hzt
  rw [zTransform1D_eq_zTransform, scalarZTransform1D_eq_zTransform1D, zTransform1D_eq_zTransform,
    zTransform1D_eq_zTransform, preimage_ici_eq_natOrthant]
  change zTransform Set.univ (fun k ↦ weylDeriv a u (k 0)) _ = _
  rwa [funext (weylDeriv_eq_discreteConv a u)]

/-- Shift invariance of 1D bilateral $Z$-transform convergence on `Set.univ`. -/
theorem hasZTransform1DOn_shift_univ {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} {g : ℤ → X}
    (hg : HasZTransform1DOn Set.univ Ω g) (j : ℤ) :
    HasZTransform1DOn Set.univ Ω (fun k ↦ g (k + j)) := by
  have hg_def := (hasZTransform1DOn_def Set.univ Ω g).1 hg
  rw [hasZTransform1DOn_def]; refine ⟨hg_def.1, hg_def.2.1, hg_def.2.2.1, fun p hp z hz ↦ ?_⟩
  have hnorm0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_hasZTransform1DOn_univ hg hz)
  exact (((shiftUnivEquiv j).summable_iff.2 (hg_def.2.2.2 p hp z hz)).mul_left
    (‖z‖ ^ j)).congr fun k ↦ by
      dsimp only [Function.comp_apply, shiftUnivEquiv, Equiv.coe_fn_mk]
      rw [mul_left_comm, ← zpow_add₀ hnorm0, show j + -(k.1 + j) = -k.1 by ring]

/-- 1D bilateral shifting formula `zTransform1D Set.univ (fun k ↦ g (k + j)) z = z ^ j •
zTransform1D Set.univ g z`. -/
theorem zTransform1D_shift_univ {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {Ω : Set ℂ} {g : ℤ → X}
    (hg : HasZTransform1DOn Set.univ Ω g) (j : ℤ) {z : ℂ} (hz : z ∈ Ω) :
    zTransform1D Set.univ (fun k ↦ g (k + j)) z = z ^ j • zTransform1D Set.univ g z := by
  have hz0 : z ≠ 0 := ne_zero_of_hasZTransform1DOn_univ hg hz
  rw [zTransform1D_apply, zTransform1D_apply, ← (summable_z_univ_1d hg hz).tsum_const_smul (z ^ j),
    ← (shiftUnivEquiv j).tsum_eq (fun m ↦ z ^ j • (z ^ (-m.1) • g m.1))]
  exact tsum_congr fun k ↦ by
    rw [show -k.1 = j + -(k.1 + j) by ring, zpow_add₀ hz0]
    simp only [shiftUnivEquiv, Equiv.coe_fn_mk, smul_smul]

/-- Existence of the 1D bilateral $Z$-transform of the generalized Weyl `(a, m)`-fractional
derivative `weylFracDeriv a m u` on `Ω`. -/
theorem hasZTransform1DOn_weylFracDeriv {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {Ω : Set ℂ} {a : ℕ → ℂ} (m : ℕ)
    {u : ℤ → X} (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) : HasZTransform1DOn Set.univ Ω (weylFracDeriv a m u) := by
  have hg := hasZTransform1DOn_weylDeriv ha hu
  have hg_def := (hasZTransform1DOn_def Set.univ Ω (weylDeriv a u)).1 hg
  rw [hasZTransform1DOn_def]; refine ⟨hg_def.1, hg_def.2.1, hg_def.2.2.1, fun p hp z hz ↦ ?_⟩
  let c : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ)
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (apply_nonneg p _) (zpow_nonneg (norm_nonneg _) _)) (fun k ↦ ?_)
    (summable_sum fun j (_ : j ∈ Finset.range (m + 1)) ↦ (((hasZTransform1DOn_def _ _ _).1
      (hasZTransform1DOn_shift_univ hg (j : ℤ))).2.2.2 p hp z hz).mul_left ‖c j‖)
  rw [weylFracDeriv_eq_sum]; refine (mul_le_mul_of_nonneg_right
    ((Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ map_smul_eq_mul p _ _))
    (zpow_nonneg (norm_nonneg _) _)).trans_eq ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [c]; ring

/-- $Z$-transform formula `\eqref{cos}` for the generalized Weyl `(a, m)`-fractional derivative:
`zTransform1D Set.univ (weylFracDeriv a m u) z = (∑ j ∈ range (m + 1), (-1)^(m-j) * C(m, j) *
z^j) • (scalarZTransform1D (Ici 0) (fun k ↦ a k.toNat) z • zTransform1D univ u z)`. -/
theorem zTransform1D_weylFracDeriv {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {Ω : Set ℂ} {a : ℕ → ℂ} (m : ℕ)
    {u : ℤ → X} (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) {z : ℂ} (hz : z ∈ Ω) :
    zTransform1D Set.univ (weylFracDeriv a m u) z =
      (∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ (m - j) * (m.choose j : ℂ)) * z ^ j) •
        (scalarZTransform1D (Set.Ici (0 : ℤ)) (fun k ↦ a k.toNat) z •
          zTransform1D Set.univ u z) := by
  have hg := hasZTransform1DOn_weylDeriv ha hu
  let c : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ)
  have hsj (j : ℕ) := summable_z_univ_1d (hasZTransform1DOn_shift_univ hg (j : ℤ)) hz
  rw [zTransform1D_apply, show (fun k : (Set.univ : Set ℤ) ↦ z ^ (-k.1) • weylFracDeriv a m u k.1)
      = fun k ↦ ∑ j ∈ Finset.range (m + 1), c j • (z ^ (-k.1) • weylDeriv a u (k.1 + (j : ℤ)))
      from funext fun k ↦ by
        rw [weylFracDeriv_eq_sum, Finset.smul_sum]; dsimp [c]; simp_rw [smul_comm (z ^ (-k.1))],
    Summable.tsum_finsetSum fun j _ ↦ (hsj j).const_smul (c j),
    Finset.sum_congr rfl fun j _ ↦ by
      rw [(hsj j).tsum_const_smul,
        ← zTransform1D_apply Set.univ (fun k ↦ weylDeriv a u (k + (j : ℤ))) z,
        zTransform1D_shift_univ hg (j : ℤ) hz, smul_smul, zpow_natCast],
    ← Finset.sum_smul, zTransform1D_weylDeriv ha hu hz]

/-- Compact binomial form of the $Z$-transform of the generalized Weyl `(a, m)`-fractional
derivative: `zTransform1D Set.univ (weylFracDeriv a m u) z = (z - 1) ^ m • ...`. -/
theorem zTransform1D_weylFracDeriv_eq_sub_one_pow {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {Ω : Set ℂ} {a : ℕ → ℂ} (m : ℕ) {u : ℤ → X}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) {z : ℂ} (hz : z ∈ Ω) :
    zTransform1D Set.univ (weylFracDeriv a m u) z =
      (z - 1) ^ m •
        (scalarZTransform1D (Set.Ici (0 : ℤ)) (fun k ↦ a k.toNat) z •
          zTransform1D Set.univ u z) := by
  rw [zTransform1D_weylFracDeriv m ha hu hz, sub_eq_add_neg, add_pow]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

end WeylFractionalZTransform

end Papers.arxiv_2602_13381
