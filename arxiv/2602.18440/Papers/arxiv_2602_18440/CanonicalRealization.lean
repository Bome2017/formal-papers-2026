module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18440.CanonicalCenters

/-!
# Canonical Realizations of Signatures and the 4D Inner-Swap Counterexample

This module formalizes the explicit constructions of maximal equidistant spacings in equilateral
normal form realizing prescribed combinatorial signatures (Proposition 2.7.9), together with the
4D inner-swap squash-and-stretch counterexample (`(1, [1, 2])` vs `(1, [2, 1])`) from Subsection
2.7 of Michael Puthawala, *Maximal Equidistant Spacings* (`arXiv:2602.18440v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18440.realizeSignatureNeq`,
  `Papers.arxiv_2602_18440.exists_isMaximalNonCoinciding_signature_eq`,
  `Papers.arxiv_2602_18440.exists_isMaximalNonCoinciding_of_mem_maxValidSignaturesNeq`:
  canonical non-coinciding maximal realizations in equilateral normal form.
* `Papers.arxiv_2602_18440.realizeSignatureEqZero`,
  `Papers.arxiv_2602_18440.realizeSignatureEqZeroSqrt`,
  `Papers.arxiv_2602_18440.not_exists_centersCoincide_signature_eq_of_not_isFullySorted`,
  `Papers.arxiv_2602_18440.realizeSignatureEqOneZero`,
  `Papers.arxiv_2602_18440.realizeSignatureEqOnePos`,
  `Papers.arxiv_2602_18440.exists_isMaximalCoinciding_of_mem_maxValidSignaturesEq`:
  canonical coinciding-center maximal realizations and necessity of `IsFullySorted`.
* `Papers.arxiv_2602_18440.EquidistantSpacing.IsMaximal.isSquashStretchIsoBy_constructSpacing`:
  squash-and-stretch isomorphism criterion for `constructSpacing` over `Y.classDirection`.
* `Papers.arxiv_2602_18440.exists_squashStretchIso_signature_ne`: explicit 4D counterexample
  (`(1, [1, 2])` vs `(1, [2, 1])`) of two non-coinciding maximal spacings in equilateral normal
  form that are squash-and-stretch isomorphic (hence `AreSpacingIsometric`) yet have distinct
  signatures and fail `AreInnerSpacingIsometric`.

## Source correspondence

* `\label{prop:equidistant-spacings-from-signatures}`:
  `realizeSignatureNeq`, `exists_isMaximalNonCoinciding_signature_eq`,
  `exists_isMaximalNonCoinciding_of_mem_maxValidSignaturesNeq`,
  `realizeSignatureEqZero`, `realizeSignatureEqZeroSqrt`,
  `not_exists_centersCoincide_signature_eq_of_not_isFullySorted`,
  `realizeSignatureEqOneZero`, `realizeSignatureEqOnePos`,
  `exists_isMaximalCoinciding_of_mem_maxValidSignaturesEq`.
* Subsection 2.7:
  `exists_squashStretchIso_signature_ne`.

## Formalization Notes

* In `\label{prop:equidistant-spacings-from-signatures}` (`arXiv:2602.18440v1`), part 2 requires
  the positive-radius dimensions `(d_1, ..., d_k)` to be fully nonincreasing (`s.IsFullySorted`)
  for `Y.signature = s` to hold (`not_exists_centersCoincide_signature_eq_of_not_isFullySorted`).
* In `\label{def:squash-stretch}` and `\label{lem:signatures-are-invariant-under-isometries}`
  (`arXiv:2602.18440v1`), unrestricted squash-and-stretch maps need not preserve the inner class
  when `n ≥ 4`, allowing two non-coinciding maximal spacings in `ℝ^4` with distinct signatures
  `(1, [1, 2])` and `(1, [2, 1])` to be squash-and-stretch isomorphic
  (`exists_squashStretchIso_signature_ne`).
-/

public section

noncomputable section

open Affine AffineSubspace EuclideanGeometry Finset Function Module Submodule
open scoped Pointwise InnerProductSpace RealInnerProductSpace EuclideanSpace

namespace Papers.arxiv_2602_18440

local notation:max "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Orthogonal Coordinate-Block Subspaces and List Sorting Helpers -/

private def blockStart {I : ℕ} (offset : ℕ) (dims : Fin I → ℕ) (i : Fin I) : ℕ :=
  offset + ∑ j ∈ Finset.univ.filter (· < i), dims j

private lemma blockStart_add_le_of_lt {I : ℕ} (offset : ℕ) (dims : Fin I → ℕ) {i j : Fin I}
    (hij : i < j) : blockStart offset dims i + dims i ≤ blockStart offset dims j := by
  dsimp only [blockStart]
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.elim (fun h ↦ h ▸ hij) fun h ↦ lt_trans h hij
  have hle := Finset.sum_le_sum_of_subset (f := dims) hsub
  rw [Finset.sum_insert hnot] at hle; omega

private lemma blockStart_add_le_tot {I : ℕ} (offset : ℕ) (dims : Fin I → ℕ) (i : Fin I) :
    blockStart offset dims i + dims i ≤ offset + ∑ k : Fin I, dims k := by
  dsimp only [blockStart]
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  have hle := Finset.sum_le_sum_of_subset (f := dims)
    (Finset.subset_univ (insert i (Finset.univ.filter (· < i))))
  rw [Finset.sum_insert hnot] at hle; omega

private def coordBlockSubspace {I n : ℕ} (offset : ℕ) (dims : Fin I → ℕ)
    (hbound : offset + ∑ i : Fin I, dims i ≤ n) (i : Fin I) : Submodule ℝ (Euc n) :=
  Submodule.span ℝ (Set.range fun s : Fin (dims i) ↦
    (EuclideanSpace.single ⟨blockStart offset dims i + s.1,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left s.2 _)
        ((blockStart_add_le_tot offset dims i).trans hbound)⟩ (1 : ℝ) : Euc n))

private lemma coordBlockSubspace_finrank {I n : ℕ} (offset : ℕ) (dims : Fin I → ℕ)
    (hbound : offset + ∑ i : Fin I, dims i ≤ n) (i : Fin I) :
    Module.finrank ℝ (coordBlockSubspace offset dims hbound i) = dims i := by
  let emb : Fin (dims i) ↪ Fin n :=
    ⟨fun s ↦ ⟨blockStart offset dims i + s.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left s.2 _)
          ((blockStart_add_le_tot offset dims i).trans hbound)⟩,
      fun a b h ↦ by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)⟩
  have hon :
      Orthonormal ℝ (fun s : Fin (dims i) ↦ (EuclideanSpace.single (emb s) (1 : ℝ) : Euc n)) :=
    EuclideanSpace.orthonormal_single.comp emb emb.injective
  change Module.finrank ℝ (Submodule.span ℝ (Set.range fun s : Fin (dims i) ↦
    (EuclideanSpace.single (emb s) (1 : ℝ) : Euc n))) = dims i
  rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]

private lemma coordBlockSubspace_pairwise_ortho {I n : ℕ} (offset : ℕ) (dims : Fin I → ℕ)
    (hbound : offset + ∑ i : Fin I, dims i ≤ n) :
    Pairwise (fun i j ↦ coordBlockSubspace offset dims hbound i ⟂
      coordBlockSubspace offset dims hbound j) := by
  intro i j hij
  unfold coordBlockSubspace
  rw [Submodule.isOrtho_span]
  rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
  apply EuclideanSpace.orthonormal_single.2
  intro heq
  have hv : blockStart offset dims i + s₁.1 = blockStart offset dims j + s₂.1 :=
    congrArg Fin.val heq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := blockStart_add_le_of_lt offset dims hlt; omega
  · have := blockStart_add_le_of_lt offset dims hgt; omega

private lemma coordBlockSubspace_ortho_of_coord_zero {I n : ℕ} (offset : ℕ) (dims : Fin I → ℕ)
    (hbound : offset + ∑ i : Fin I, dims i ≤ n) {c : Fin I → Euc n}
    (hc : ∀ m : Fin I, ∀ t : Fin n, offset ≤ t.1 → c m t = 0) (i : Fin I) :
    coordBlockSubspace offset dims hbound i ⟂ vectorSpan ℝ (Set.range c) := by
  rw [isOrtho_vectorSpan_range_iff_forall_inner_eq_zero]
  intro a b v hv
  unfold coordBlockSubspace at hv
  refine Submodule.span_induction ?_ (inner_zero_left _)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun r x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
  rintro _ ⟨s, rfl⟩
  let t : Fin n := ⟨blockStart offset dims i + s.1,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left s.2 _)
      ((blockStart_add_le_tot offset dims i).trans hbound)⟩
  have hge : offset ≤ t.1 := by dsimp [t, blockStart]; omega
  change ⟪(EuclideanSpace.single t (1 : ℝ) : Euc n), c a - c b⟫_ℝ = 0
  simp [EuclideanSpace.inner_single_left, hc a t hge, hc b t hge]

private lemma sum_fin_getElem : ∀ l : List ℕ, (∑ a : Fin l.length, l[a.1]) = l.sum
  | [] => by simp
  | d :: ds => by
    change (∑ a : Fin (ds.length + 1), (d :: ds)[a.1]) = d + ds.sum
    rw [Fin.sum_univ_succ]
    simp [sum_fin_getElem ds]

private lemma eq_of_perm_of_pairwise_ge :
    ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁ = l₂
  | [], l₂, hp, _, _ => (hp.nil_eq).symm ▸ rfl
  | a :: as, [], hp, _, _ => absurd hp.symm.nil_eq.symm (List.cons_ne_nil a as)
  | a :: as, b :: bs, hp, h₁, h₂ => by
    obtain ⟨ha_ge, has⟩ := List.pairwise_cons.mp h₁
    obtain ⟨hb_ge, hbs⟩ := List.pairwise_cons.mp h₂
    have hab : a = b := by
      have ha_mem : a ∈ b :: bs := hp.subset List.mem_cons_self
      have hb_mem : b ∈ a :: as := hp.symm.subset List.mem_cons_self
      have hba : a ≤ b := by
        rcases List.mem_cons.mp ha_mem with rfl | ha'
        · exact le_rfl
        · exact hb_ge a ha'
      have hab' : b ≤ a := by
        rcases List.mem_cons.mp hb_mem with rfl | hb'
        · exact le_rfl
        · exact ha_ge b hb'
      omega
    subst hab
    exact congrArg (a :: ·) (eq_of_perm_of_pairwise_ge hp.cons_inv has hbs)

private lemma multiset_sort_ge_coe_eq {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  eq_of_perm_of_pairwise_ge (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≥ ·)))
    (Multiset.pairwise_sort (l : Multiset ℕ) (· ≥ ·)) hl

private lemma half_mem_Ioo_sqrt2_div2 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2) := by
  refine ⟨by norm_num, ?_⟩
  rw [← sq_lt_sq₀ (by norm_num) (by positivity), div_pow, div_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-! ### Section 2: Canonical Realizations of Signatures (Proposition 2.7.9) -/

private def sigFinEquiv (s : SpacingSignature) :
    Fin s.classCount ≃ Fin (s.zeroCount + s.posCount) :=
  finCongr s.classCount_eq_zeroCount_add_posCount

private def neqClassDims (s : SpacingSignature) (i : Fin s.classCount) : ℕ :=
  if hi : i.1 < s.posDims.length then s.posDims[i.1]'hi else 0

private lemma sum_neqClassDims (s : SpacingSignature) :
    (∑ i : Fin s.classCount, neqClassDims s i) = s.dimSum := by
  let emb : Fin s.posDims.length ↪ Fin s.classCount :=
    ⟨fun a ↦ ⟨a.1, by
        have := s.classCount_def
        omega⟩,
      fun a b h ↦ by
        have hv := congrArg Fin.val h
        dsimp at hv
        exact Fin.ext hv⟩
  have hsub : (∑ a : Fin s.posDims.length, s.posDims[a.1]) =
      ∑ i ∈ Finset.univ.map emb, neqClassDims s i := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hv : (emb a).1 = a.1 := rfl
    dsimp [neqClassDims]
    rw [dite_eq_left (by rw [hv]; exact a.2)]
    rfl
  rw [s.dimSum_def, ← sum_fin_getElem s.posDims, hsub]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  have hneg : ¬ i.1 < s.posDims.length := fun hlt ↦ hi <|
    Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  dsimp [neqClassDims]; exact dite_eq_right hneg

/-- Canonical non-coinciding maximal realization of a signature `s` (`1 ≤ s.posCount`,
`3 ≤ s.classCount`) at outer positive radius `r ∈ (0, √2 / 2)` (Proposition 2.7.9(1)). -/
def realizeSignatureNeq (s : SpacingSignature) (hpos : 1 ≤ s.posCount) (hcls : 3 ≤ s.classCount)
    (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    EquidistantSpacing s.classCount (s.classCount - 2 + s.dimSum) :=
  have hsum : 3 ≤ s.zeroCount + s.posCount := by
    rwa [← s.classCount_eq_zeroCount_add_posCount]
  have hdim_c : s.zeroCount + s.posCount - 2 ≤ s.classCount - 2 + s.dimSum := by
    rw [← s.classCount_eq_zeroCount_add_posCount]; omega
  constructSpacing (by omega)
    (fun i ↦ canonicalNonCoincidingRadii s.zeroCount s.posCount r (sigFinEquiv s i))
    (show ∀ i : Fin s.classCount, _ ∈ Set.Icc 0 1 from fun i ↦
      canonicalNonCoincidingRadii_mem_Icc hpos hsum hr (sigFinEquiv s i))
    (fun i ↦ canonicalNonCoincidingCenters s.zeroCount s.posCount
      (s.classCount - 2 + s.dimSum) r hdim_c (sigFinEquiv s i))
    (coordBlockSubspace (s.classCount - 2) (neqClassDims s) (by rw [sum_neqClassDims]))
    (fun _ _ hij ↦ canonicalNonCoincidingCenters_norm_sub_sq hpos hsum hr hdim_c
      ((sigFinEquiv s).injective.ne hij))
    (fun i ↦ by
      rw [coordBlockSubspace_finrank, canonicalNonCoincidingRadii_def]
      have hval : (sigFinEquiv s i).1 = i.1 := rfl
      rw [hval]
      dsimp only [neqClassDims]
      have hplen := s.posCount_def
      by_cases hi0 : i.1 = 0
      · rw [ite_eq_left hi0, dite_eq_left (by omega)]
        exact ⟨fun _ ↦ s.pos_of_mem _ (List.getElem_mem _),
          fun _ ↦ lt_trans (by positivity) (sqrt_two_div_two_lt_normalFormInnerRadius hpos hsum hr)⟩
      · rw [ite_eq_right hi0]
        by_cases hik : i.1 < s.posCount
        · have hik' : i.1 < s.posDims.length := by omega
          rw [ite_eq_left hik, dite_eq_left hik']
          exact ⟨fun _ ↦ s.pos_of_mem _ (List.getElem_mem _), fun _ ↦ hr.1⟩
        · have hik' : ¬ i.1 < s.posDims.length := by omega
          rw [ite_eq_right hik, dite_eq_right hik']; simp)
    (coordBlockSubspace_pairwise_ortho _ _ _)
    (coordBlockSubspace_ortho_of_coord_zero _ _ _ fun m t ht ↦ by
      have ht' : s.zeroCount + s.posCount - 2 ≤ t.1 := by
        rwa [← s.classCount_eq_zeroCount_add_posCount]
      exact canonicalNonCoincidingCenters_coord_eq_zero r hdim_c (sigFinEquiv s m) ht')

@[simp] theorem realizeSignatureNeq_center (s : SpacingSignature) (hpos : 1 ≤ s.posCount)
    (hcls : 3 ≤ s.classCount) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2))
    (i : Fin s.classCount) :
    (realizeSignatureNeq s hpos hcls r hr).center i =
      canonicalNonCoincidingCenters s.zeroCount s.posCount (s.classCount - 2 + s.dimSum) r
        (by rw [← s.classCount_eq_zeroCount_add_posCount]; omega)
        (finCongr s.classCount_eq_zeroCount_add_posCount i) := by
  unfold realizeSignatureNeq
  exact constructSpacing_center _ _ _ _ _ _ _ _ _ i

@[simp] theorem realizeSignatureNeq_radius (s : SpacingSignature) (hpos : 1 ≤ s.posCount)
    (hcls : 3 ≤ s.classCount) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2))
    (i : Fin s.classCount) :
    (realizeSignatureNeq s hpos hcls r hr).radius i =
      canonicalNonCoincidingRadii s.zeroCount s.posCount r
        (finCongr s.classCount_eq_zeroCount_add_posCount i) := by
  unfold realizeSignatureNeq
  exact constructSpacing_radius _ _ _ _ _ _ _ _ _ i

private lemma realizeSignatureNeq_classDirection (s : SpacingSignature) (hpos : 1 ≤ s.posCount)
    (hcls : 3 ≤ s.classCount) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2))
    (i : Fin s.classCount) :
    Module.finrank ℝ ((realizeSignatureNeq s hpos hcls r hr).classDirection i) =
      neqClassDims s i := by
  unfold realizeSignatureNeq
  rw [constructSpacing_classDirection, coordBlockSubspace_finrank]

private lemma isOrthocentricSystem_congr {d₁ d₂ n : ℕ} (hd : d₁ = d₂)
    {x₁ : Fin (d₁ + 2) → Euc n} {x₂ : Fin (d₂ + 2) → Euc n}
    (hx : ∀ p : Fin (d₁ + 2), x₁ p = x₂ (finCongr (by omega) p))
    (hsys : IsOrthocentricSystem x₂) :
    IsOrthocentricSystem x₁ := by
  subst hd
  have heq : x₁ = x₂ := funext fun p ↦ by simpa using hx p
  rwa [heq]

theorem realizeSignatureNeq_isMaximalNonCoinciding (s : SpacingSignature) (hpos : 1 ≤ s.posCount)
    (hcls : 3 ≤ s.classCount) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    (realizeSignatureNeq s hpos hcls r hr).IsMaximalNonCoinciding := by
  set Y := realizeSignatureNeq s hpos hcls r hr
  have hsum : 3 ≤ s.zeroCount + s.posCount := by
    rwa [← s.classCount_eq_zeroCount_add_posCount]
  have hdim_c : s.zeroCount + s.posCount - 2 ≤ s.classCount - 2 + s.dimSum := by
    rw [← s.classCount_eq_zeroCount_add_posCount]; omega
  let c_can := canonicalNonCoincidingCenters s.zeroCount s.posCount
    (s.classCount - 2 + s.dimSum) r hdim_c
  have hYc : Y.center = c_can ∘ sigFinEquiv s :=
    funext (realizeSignatureNeq_center s hpos hcls r hr)
  have hsys : IsOrthocentricSystem
      (Y.center ∘ finCongr (by omega : (s.classCount - 2) + 2 = s.classCount)) :=
    isOrthocentricSystem_congr
      (by rw [s.classCount_eq_zeroCount_add_posCount])
      (fun p ↦ by
        dsimp only [Function.comp_apply]
        rw [hYc]
        apply congrArg c_can
        ext; rfl)
      (canonicalNonCoincidingCenters_isOrthocentricSystem hpos hsum hr hdim_c)
  refine Y.isMaximal_of_orthocentric_full hcls hsys
    (fun i ↦ by
      dsimp only [Y, realizeSignatureNeq]
      rw [constructSpacing_classes, constructSpacing_center, constructSpacing_radius,
        constructSpacing_classAffineSpan])
    ?_
  have hrng : Set.range Y.center = Set.range c_can := by
    rw [hYc]; exact (sigFinEquiv s).surjective.range_comp c_can
  rw [Y.centersDirection_eq_vectorSpan, hrng,
    finrank_vectorSpan_canonicalNonCoincidingCenters hpos hsum hr hdim_c]
  have hcls_sum : (∑ i : Fin s.classCount, Module.finrank ℝ (Y.classDirection i)) = s.dimSum :=
    (Finset.sum_congr rfl fun i _ ↦
      realizeSignatureNeq_classDirection s hpos hcls r hr i).trans (sum_neqClassDims s)
  rw [hcls_sum, ← s.classCount_eq_zeroCount_add_posCount]

theorem realizeSignatureNeq_isInnerClass_zero (s : SpacingSignature) (hpos : 1 ≤ s.posCount)
    (hcls : 3 ≤ s.classCount) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    (realizeSignatureNeq s hpos hcls r hr).IsInnerClass ⟨0, by omega⟩ := by
  rw [EquidistantSpacing.isInnerClass_iff]
  have hsum : 3 ≤ s.zeroCount + s.posCount := by
    rwa [← s.classCount_eq_zeroCount_add_posCount]
  have hdim_c : s.zeroCount + s.posCount - 2 ≤ s.classCount - 2 + s.dimSum := by
    rw [← s.classCount_eq_zeroCount_add_posCount]; omega
  let c_can := canonicalNonCoincidingCenters s.zeroCount s.posCount
    (s.classCount - 2 + s.dimSum) r hdim_c
  let z0 : Fin s.classCount := ⟨0, by omega⟩
  let zc : Fin (s.zeroCount + s.posCount) := ⟨0, by omega⟩
  have h0_eq : (realizeSignatureNeq s hpos hcls r hr).center z0 = c_can zc := by
    rw [realizeSignatureNeq_center]; rfl
  have himg : (realizeSignatureNeq s hpos hcls r hr).center '' ({z0}ᶜ : Set (Fin s.classCount)) =
      c_can '' ({zc}ᶜ : Set (Fin (s.zeroCount + s.posCount))) := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
      realizeSignatureNeq_center]
    refine ⟨fun ⟨j, hj, hjx⟩ ↦
        ⟨finCongr s.classCount_eq_zeroCount_add_posCount j,
          fun h ↦ hj (Fin.ext (congrArg Fin.val h)), hjx⟩,
      fun ⟨q, hq, hqx⟩ ↦
        ⟨(finCongr s.classCount_eq_zeroCount_add_posCount).symm q,
          fun h ↦ hq (Fin.ext (congrArg Fin.val h)), by
            rw [Equiv.apply_symm_apply]; exact hqx⟩⟩
  change (realizeSignatureNeq s hpos hcls r hr).center z0 ∈
    convexHull ℝ ((realizeSignatureNeq s hpos hcls r hr).center '' ({z0}ᶜ : Set (Fin s.classCount)))
  rw [h0_eq, himg]
  exact canonicalNonCoincidingCenters_zero_mem_convexHull hpos hsum hr hdim_c

theorem realizeSignatureNeq_isEquilateralNormalForm (s : SpacingSignature) (hpos : 1 ≤ s.posCount)
    (hcls : 3 ≤ s.classCount) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    (realizeSignatureNeq s hpos hcls r hr).IsEquilateralNormalForm := by
  refine ⟨(realizeSignatureNeq_isMaximalNonCoinciding s hpos hcls r hr).1, r, hr,
    fun i hni hri ↦ ?_⟩
  have hi0 : i.1 ≠ 0 := fun h0 ↦ by
    have hieq : i = ⟨0, by omega⟩ := Fin.ext h0
    exact hni (hieq ▸ realizeSignatureNeq_isInnerClass_zero s hpos hcls r hr)
  have hi0' : (finCongr s.classCount_eq_zeroCount_add_posCount i).1 ≠ 0 := hi0
  rw [realizeSignatureNeq_radius, canonicalNonCoincidingRadii_def, ite_eq_right hi0'] at hri ⊢
  by_cases hik : (finCongr s.classCount_eq_zeroCount_add_posCount i).1 < s.posCount
  · exact ite_eq_left hik
  · rw [ite_eq_right hik] at hri; exact absurd hri (lt_irrefl 0)

private lemma list_getElem_zero_cons_drop_one :
    ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl :: l.drop 1 = l
  | [], hl => absurd hl (lt_irrefl 0)
  | _ :: _, _ => rfl

private lemma list_getElem_drop_one :
    ∀ (l : List ℕ) (a : ℕ) (ha : a < (l.drop 1).length),
      (l.drop 1)[a]'ha = l[a + 1]'(by simp at ha; omega)
  | [], _, ha => by simp at ha
  | _ :: _, _, _ => rfl

private lemma map_univ_getElem_eq_coe :
    ∀ l : List ℕ,
      ((Finset.univ : Finset (Fin l.length)).val.map fun a : Fin l.length ↦ l[a.1]) =
        (l : Multiset ℕ)
  | [] => by simp
  | x :: xs => by
    have hu : (Finset.univ : Finset (Fin (xs.length + 1))) =
        insert 0 ((Finset.univ : Finset (Fin xs.length)).map (Fin.succEmb xs.length)) := by
      ext a
      cases a using Fin.cases with
      | zero => simp
      | succ b => simp
    have hnot : (0 : Fin (xs.length + 1)) ∉
        (Finset.univ : Finset (Fin xs.length)).map (Fin.succEmb xs.length) := by simp
    change ((Finset.univ : Finset (Fin (xs.length + 1))).val.map
        fun a : Fin (xs.length + 1) ↦ (x :: xs)[a.1]) = ((x :: xs : List ℕ) : Multiset ℕ)
    rw [hu, Finset.insert_val_of_notMem hnot, Multiset.map_cons, Finset.map_val,
      Multiset.map_map]
    have htail : (Multiset.map ((fun a : Fin (xs.length + 1) ↦ (x :: xs)[a.1]) ∘
          (Fin.succEmb xs.length)) (Finset.univ : Finset (Fin xs.length)).val) =
        ((Finset.univ : Finset (Fin xs.length)).val.map fun a : Fin xs.length ↦ xs[a.1]) := rfl
    rw [htail, map_univ_getElem_eq_coe xs]
    rfl

@[simp] theorem realizeSignatureNeq_signature (s : SpacingSignature) (hpos : 1 ≤ s.posCount)
    (hcls : 3 ≤ s.classCount) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2)) :
    (realizeSignatureNeq s hpos hcls r hr).signature = s := by
  set Y := realizeSignatureNeq s hpos hcls r hr
  have hmax := realizeSignatureNeq_isMaximalNonCoinciding s hpos hcls r hr
  have hin0 := realizeSignatureNeq_isInnerClass_zero s hpos hcls r hr
  have hfr : ∀ i : Fin s.classCount, Module.finrank ℝ (Y.classDirection i) = neqClassDims s i :=
    realizeSignatureNeq_classDirection s hpos hcls r hr
  apply SpacingSignature.ext
  · rw [EquidistantSpacing.signature_zeroCount, EquidistantSpacing.zeroDimCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin s.classCount ↦
        Module.finrank ℝ (Y.classDirection i) = 0) =
        Finset.univ.filter fun i : Fin s.classCount ↦ ¬ i.1 < s.posDims.length := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfr i, neqClassDims]
      by_cases hik : i.1 < s.posDims.length
      · rw [dite_eq_left hik]
        have hpos_i : 1 ≤ s.posDims[i.1] := s.pos_of_mem _ (List.getElem_mem _)
        exact ⟨fun h0 ↦ by omega, fun hnk ↦ absurd hik hnk⟩
      · rw [dite_eq_right hik]; simp [hik]
    rw [hfilt]
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s.classCount)))
      (p := fun i : Fin s.classCount ↦ i.1 < s.posDims.length)
    have hlt_card : #{i : Fin s.classCount | i.1 < s.posDims.length} = s.posDims.length := by
      let emb : Fin s.posDims.length ↪ Fin s.classCount :=
        ⟨fun a ↦ ⟨a.1, by have := s.classCount_def; omega⟩,
          fun a b h ↦ by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv⟩
      have heq : (Finset.univ.filter fun i : Fin s.classCount ↦ i.1 < s.posDims.length) =
          Finset.univ.map emb := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [hlt_card, Finset.card_univ, Fintype.card_fin] at hadd
    have := s.classCount_def; omega
  · rw [hmax.signature_posDims_of_isInnerClass hin0, hfr ⟨0, by omega⟩]
    have hlen_pos : 0 < s.posDims.length := by rwa [← s.posCount_def]
    have hd0 : neqClassDims s ⟨0, by omega⟩ = s.posDims[0]'hlen_pos := by
      dsimp [neqClassDims]; exact dite_eq_left hlen_pos
    rw [hd0]
    refine (congrArg (s.posDims[0]'hlen_pos :: ·) ?_).trans
      (list_getElem_zero_cons_drop_one s.posDims hlen_pos)
    have hms : (((Finset.univ.filter fun j : Fin s.classCount ↦
          j ≠ ⟨0, by omega⟩ ∧ 0 < Module.finrank ℝ (Y.classDirection j)).val).map
        fun j ↦ Module.finrank ℝ (Y.classDirection j)) = (s.posDims.drop 1 : Multiset ℕ) := by
      let emb : Fin (s.posDims.drop 1).length ↪ Fin s.classCount :=
        ⟨fun a ↦ ⟨a.1 + 1, by
            have ha : a.1 < s.posDims.length - 1 := List.length_drop ▸ a.2
            have := s.classCount_def
            omega⟩,
          fun a b h ↦ by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)⟩
      have hfeq : (Finset.univ.filter fun j : Fin s.classCount ↦
            j ≠ ⟨0, by omega⟩ ∧ 0 < Module.finrank ℝ (Y.classDirection j)) =
          Finset.univ.map emb := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hfr j,
          neqClassDims]
        refine ⟨fun ⟨hj0, hjpos⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
        · have hne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hjk : j.1 < s.posDims.length := by
            by_contra hnk; rw [dite_eq_right hnk] at hjpos; omega
          refine ⟨⟨j.1 - 1, by rw [List.length_drop]; omega⟩, Fin.ext ?_⟩
          change (j.1 - 1) + 1 = j.1; omega
        · subst ha
          have hv : (emb a).1 = a.1 + 1 := rfl
          have ha2 : a.1 < s.posDims.length - 1 := List.length_drop ▸ a.2
          have hlt : (emb a).1 < s.posDims.length := by omega
          refine ⟨fun h ↦ by
            have hfv := congrArg Fin.val h
            change a.1 + 1 = 0 at hfv
            omega, ?_⟩
          rw [dite_eq_left hlt]; exact s.pos_of_mem _ (List.getElem_mem _)
      rw [hfeq, Finset.map_val, Multiset.map_map]
      have hfn : ∀ a : Fin (s.posDims.drop 1).length,
          ((fun j ↦ Module.finrank ℝ (Y.classDirection j)) ∘ emb) a =
            (s.posDims.drop 1)[a.1] := fun a ↦ by
        dsimp only [Function.comp_apply]
        have hv : (emb a).1 = a.1 + 1 := rfl
        have ha2 : a.1 < s.posDims.length - 1 := List.length_drop ▸ a.2
        have hlt : (emb a).1 < s.posDims.length := by omega
        rw [hfr (emb a)]; dsimp [neqClassDims]; rw [dite_eq_left hlt]
        exact (list_getElem_drop_one s.posDims a.1 a.2).symm
      rw [Multiset.map_congr rfl fun a _ ↦ hfn a]
      exact map_univ_getElem_eq_coe (s.posDims.drop 1)
    rw [hms]
    exact multiset_sort_ge_coe_eq s.tail_sorted

/-- Existential Proposition 2.7.9(1): every signature `s` with `1 ≤ s.posCount` and
`3 ≤ s.classCount` is realized by a non-coinciding maximal spacing in equilateral normal form. -/
theorem exists_isMaximalNonCoinciding_signature_eq (s : SpacingSignature)
    (hpos : 1 ≤ s.posCount) (hcls : 3 ≤ s.classCount) :
    ∃ Y : EquidistantSpacing s.classCount (s.classCount - 2 + s.dimSum),
      Y.IsMaximalNonCoinciding ∧ Y.IsEquilateralNormalForm ∧ Y.signature = s :=
  ⟨realizeSignatureNeq s hpos hcls (1 / 2) half_mem_Ioo_sqrt2_div2,
    realizeSignatureNeq_isMaximalNonCoinciding s hpos hcls (1 / 2) half_mem_Ioo_sqrt2_div2,
    realizeSignatureNeq_isEquilateralNormalForm s hpos hcls (1 / 2) half_mem_Ioo_sqrt2_div2,
    realizeSignatureNeq_signature s hpos hcls (1 / 2) half_mem_Ioo_sqrt2_div2⟩

/-- Every `s ∈ maxValidSignaturesNeq I n` is realized in `EquidistantSpacing I n` by a
non-coinciding maximal spacing in equilateral normal form. -/
theorem exists_isMaximalNonCoinciding_of_mem_maxValidSignaturesNeq {I n : ℕ} {s : SpacingSignature}
    (hs : s ∈ maxValidSignaturesNeq I n) :
    ∃ Y : EquidistantSpacing I n,
      Y.IsMaximalNonCoinciding ∧ Y.IsEquilateralNormalForm ∧ Y.signature = s := by
  obtain ⟨hpos, rfl, hI, hdim⟩ := hs
  have hn : s.classCount - 2 + s.dimSum = n := by omega
  obtain ⟨Y, hmax, henf, hsig⟩ := exists_isMaximalNonCoinciding_signature_eq s hpos hI
  exact hn ▸ ⟨Y, hmax, henf, hsig⟩

private def posClassDims (s : SpacingSignature) (i : Fin s.posCount) : ℕ :=
  s.posDims[i.1]'(by have := s.posCount_def; omega)

private lemma sum_posClassDims (s : SpacingSignature) :
    (∑ i : Fin s.posCount, posClassDims s i) = s.dimSum := by
  rw [s.dimSum_def, ← sum_fin_getElem s.posDims]
  let e : Fin s.posCount ≃ Fin s.posDims.length := finCongr s.posCount_def
  exact e.sum_comp (fun a : Fin s.posDims.length ↦ s.posDims[a.1])

/-- Canonical coinciding-center maximal realization of a fully-sorted signature `s` with
`s.zeroCount = 0` and `1 ≤ s.posCount` (Proposition 2.7.9(2)), using radius `1 / 2` when
`s.posCount = 1` (so `IsEquilateralNormalForm` holds for all `1 ≤ s.posCount`) and `√2 / 2` when
`2 ≤ s.posCount`. -/
def realizeSignatureEqZero (s : SpacingSignature) (_hz : s.zeroCount = 0) (hpos : 1 ≤ s.posCount)
    (_hsort : s.IsFullySorted) : EquidistantSpacing s.posCount s.dimSum :=
  let r₀ : ℝ := if s.posCount = 1 then 1 / 2 else Real.sqrt 2 / 2
  constructSpacing hpos (fun _ ↦ r₀)
    (show ∀ _ : Fin s.posCount, r₀ ∈ Set.Icc 0 1 from fun _ ↦ by
      dsimp only [r₀]
      split_ifs
      · norm_num
      · refine ⟨by positivity, ?_⟩
        have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ 1 ^ 2 := by
          rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
        exact (sq_le_sq₀ (by positivity) zero_le_one).mp hsq)
    (fun _ ↦ 0)
    (coordBlockSubspace 0 (posClassDims s) (by rw [zero_add, sum_posClassDims]))
    (fun i j hij ↦ by
      have hk2 : s.posCount ≠ 1 := fun h1 ↦ hij (by
        have hi : i.1 < 1 := h1 ▸ i.2; have hj : j.1 < 1 := h1 ▸ j.2; exact Fin.ext (by omega))
      dsimp only [r₀]; rw [ite_eq_right hk2, sub_self, norm_zero, div_pow,
        Real.sq_sqrt zero_le_two]; norm_num)
    (fun i ↦ by
      rw [coordBlockSubspace_finrank]
      have hri : 0 < r₀ := by dsimp only [r₀]; split_ifs <;> positivity
      exact ⟨fun _ ↦ s.pos_of_mem _ (List.getElem_mem _), fun _ ↦ hri⟩)
    (coordBlockSubspace_pairwise_ortho _ _ _)
    (coordBlockSubspace_ortho_of_coord_zero _ _ _ fun _ _ _ ↦ rfl)

/-- Variant of `realizeSignatureEqZero` using constant radius `√2 / 2` for all `1 ≤ s.posCount`,
matching the literal formula `S^{n - 1}_{√2 / 2}(0) ∩ V_i` in the proof of Proposition 2.7.9(2). -/
def realizeSignatureEqZeroSqrt (s : SpacingSignature) (_hz : s.zeroCount = 0)
    (hpos : 1 ≤ s.posCount) (_hsort : s.IsFullySorted) : EquidistantSpacing s.posCount s.dimSum :=
  constructSpacing hpos (fun _ ↦ Real.sqrt 2 / 2)
    (show ∀ _ : Fin s.posCount, Real.sqrt 2 / 2 ∈ Set.Icc 0 1 from fun _ ↦
      ⟨by positivity, (sq_le_sq₀ (by positivity) zero_le_one).mp
        (by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num)⟩)
    (fun _ ↦ 0)
    (coordBlockSubspace 0 (posClassDims s) (by rw [zero_add, sum_posClassDims]))
    (fun _ _ _ ↦ by rw [sub_self, norm_zero, div_pow, Real.sq_sqrt zero_le_two]; norm_num)
    (fun i ↦ by
      rw [coordBlockSubspace_finrank]
      exact ⟨fun _ ↦ s.pos_of_mem _ (List.getElem_mem _), fun _ ↦ by positivity⟩)
    (coordBlockSubspace_pairwise_ortho _ _ _)
    (coordBlockSubspace_ortho_of_coord_zero _ _ _ fun _ _ _ ↦ rfl)

private lemma realizeSignatureEqZero_classDirection (s : SpacingSignature) (hz : s.zeroCount = 0)
    (hpos : 1 ≤ s.posCount) (hsort : s.IsFullySorted) (i : Fin s.posCount) :
    Module.finrank ℝ ((realizeSignatureEqZero s hz hpos hsort).classDirection i) =
      posClassDims s i := by
  unfold realizeSignatureEqZero
  rw [constructSpacing_classDirection, coordBlockSubspace_finrank]

theorem realizeSignatureEqZero_isMaximalCoinciding (s : SpacingSignature) (hz : s.zeroCount = 0)
    (hpos : 1 ≤ s.posCount) (hsort : s.IsFullySorted) :
    (realizeSignatureEqZero s hz hpos hsort).IsMaximalCoinciding := by
  refine (realizeSignatureEqZero s hz hpos hsort).isMaximal_of_coinciding_full
    (fun i ↦ by
      unfold realizeSignatureEqZero
      rw [constructSpacing_classes, constructSpacing_center, constructSpacing_radius,
        constructSpacing_classAffineSpan])
    ((Finset.sum_congr rfl fun i _ ↦
      realizeSignatureEqZero_classDirection s hz hpos hsort i).trans (sum_posClassDims s))

theorem realizeSignatureEqZero_isEquilateralNormalForm (s : SpacingSignature)
    (hz : s.zeroCount = 0) (hpos : 1 ≤ s.posCount) (hsort : s.IsFullySorted) :
    (realizeSignatureEqZero s hz hpos hsort).IsEquilateralNormalForm := by
  have hmax := realizeSignatureEqZero_isMaximalCoinciding s hz hpos hsort
  rcases eq_or_lt_of_le hpos with h1 | h2
  · refine ⟨hmax.1, 1 / 2, half_mem_Ioo_sqrt2_div2, fun i _ _ ↦ ?_⟩
    unfold realizeSignatureEqZero
    rw [constructSpacing_radius, ite_eq_left h1.symm]
  · exact hmax.isEquilateralNormalForm_of_two_le h2

@[simp] theorem realizeSignatureEqZero_sortedSignature (s : SpacingSignature)
    (hz : s.zeroCount = 0) (hpos : 1 ≤ s.posCount) (hsort : s.IsFullySorted) :
    (realizeSignatureEqZero s hz hpos hsort).sortedSignature = s := by
  set Y := realizeSignatureEqZero s hz hpos hsort
  have hfr : ∀ i : Fin s.posCount, Module.finrank ℝ (Y.classDirection i) = posClassDims s i :=
    realizeSignatureEqZero_classDirection s hz hpos hsort
  apply SpacingSignature.ext
  · rw [EquidistantSpacing.sortedSignature_zeroCount, EquidistantSpacing.zeroDimCount_def, hz]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [hfr i]; dsimp [posClassDims]
    exact Nat.ne_of_gt (s.pos_of_mem _ (List.getElem_mem _))
  · rw [EquidistantSpacing.sortedSignature_posDims, EquidistantSpacing.posDimMultiset_def]
    have hfilt : (Finset.univ.filter fun i : Fin s.posCount ↦
        0 < Module.finrank ℝ (Y.classDirection i)) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hfr i, posClassDims]
      exact s.pos_of_mem _ (List.getElem_mem _)
    rw [hfilt]
    have hms : ((Finset.univ : Finset (Fin s.posCount)).val.map
        fun i : Fin s.posCount ↦ Module.finrank ℝ (Y.classDirection i)) =
        (s.posDims : Multiset ℕ) := by
      simp_rw [hfr]
      let e : Fin s.posCount ≃ Fin s.posDims.length := finCongr s.posCount_def
      have hmap_eq : ((Finset.univ : Finset (Fin s.posCount)).val.map (posClassDims s)) =
          ((Finset.univ : Finset (Fin s.posDims.length)).val.map
            fun a : Fin s.posDims.length ↦ s.posDims[a.1]) := by
        have huniv_map : (Finset.univ : Finset (Fin s.posDims.length)) =
            (Finset.univ : Finset (Fin s.posCount)).map e.toEmbedding := by
          ext a; simp
        rw [huniv_map, Finset.map_val, Multiset.map_map]; rfl
      rw [hmap_eq, map_univ_getElem_eq_coe]
    rw [hms]
    exact multiset_sort_ge_coe_eq (s.isFullySorted_iff.mp hsort)

@[simp] theorem realizeSignatureEqZero_signature (s : SpacingSignature) (hz : s.zeroCount = 0)
    (hpos : 1 ≤ s.posCount) (hsort : s.IsFullySorted) :
    (realizeSignatureEqZero s hz hpos hsort).signature = s := by
  rw [(realizeSignatureEqZero_isMaximalCoinciding s hz hpos hsort).2.signature_eq_sortedSignature,
    realizeSignatureEqZero_sortedSignature]

private lemma realizeSignatureEqZeroSqrt_classDirection (s : SpacingSignature)
    (hz : s.zeroCount = 0) (hpos : 1 ≤ s.posCount) (hsort : s.IsFullySorted)
    (i : Fin s.posCount) :
    Module.finrank ℝ ((realizeSignatureEqZeroSqrt s hz hpos hsort).classDirection i) =
      posClassDims s i := by
  unfold realizeSignatureEqZeroSqrt
  rw [constructSpacing_classDirection, coordBlockSubspace_finrank]

theorem realizeSignatureEqZeroSqrt_isMaximalCoinciding (s : SpacingSignature)
    (hz : s.zeroCount = 0) (hpos : 1 ≤ s.posCount) (hsort : s.IsFullySorted) :
    (realizeSignatureEqZeroSqrt s hz hpos hsort).IsMaximalCoinciding := by
  refine (realizeSignatureEqZeroSqrt s hz hpos hsort).isMaximal_of_coinciding_full
    (fun i ↦ by
      unfold realizeSignatureEqZeroSqrt
      rw [constructSpacing_classes, constructSpacing_center, constructSpacing_radius,
        constructSpacing_classAffineSpan])
    ((Finset.sum_congr rfl fun i _ ↦
      realizeSignatureEqZeroSqrt_classDirection s hz hpos hsort i).trans (sum_posClassDims s))

@[simp] theorem realizeSignatureEqZeroSqrt_signature (s : SpacingSignature) (hz : s.zeroCount = 0)
    (hpos : 1 ≤ s.posCount) (hsort : s.IsFullySorted) :
    (realizeSignatureEqZeroSqrt s hz hpos hsort).signature = s := by
  set Y := realizeSignatureEqZeroSqrt s hz hpos hsort
  have hmax := realizeSignatureEqZeroSqrt_isMaximalCoinciding s hz hpos hsort
  rw [hmax.2.signature_eq_sortedSignature]
  have hfr : ∀ i : Fin s.posCount, Module.finrank ℝ (Y.classDirection i) = posClassDims s i :=
    realizeSignatureEqZeroSqrt_classDirection s hz hpos hsort
  apply SpacingSignature.ext
  · rw [EquidistantSpacing.sortedSignature_zeroCount, EquidistantSpacing.zeroDimCount_def, hz]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [hfr i]; dsimp [posClassDims]
    exact Nat.ne_of_gt (s.pos_of_mem _ (List.getElem_mem _))
  · rw [EquidistantSpacing.sortedSignature_posDims, EquidistantSpacing.posDimMultiset_def]
    have hfilt : (Finset.univ.filter fun i : Fin s.posCount ↦
        0 < Module.finrank ℝ (Y.classDirection i)) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hfr i, posClassDims]
      exact s.pos_of_mem _ (List.getElem_mem _)
    rw [hfilt]
    have hms : ((Finset.univ : Finset (Fin s.posCount)).val.map
        fun i : Fin s.posCount ↦ Module.finrank ℝ (Y.classDirection i)) =
        (s.posDims : Multiset ℕ) := by
      simp_rw [hfr]
      let e : Fin s.posCount ≃ Fin s.posDims.length := finCongr s.posCount_def
      have hmap_eq : ((Finset.univ : Finset (Fin s.posCount)).val.map (posClassDims s)) =
          ((Finset.univ : Finset (Fin s.posDims.length)).val.map
            fun a : Fin s.posDims.length ↦ s.posDims[a.1]) := by
        have huniv_map : (Finset.univ : Finset (Fin s.posDims.length)) =
            (Finset.univ : Finset (Fin s.posCount)).map e.toEmbedding := by
          ext a; simp
        rw [huniv_map, Finset.map_val, Multiset.map_map]; rfl
      rw [hmap_eq, map_univ_getElem_eq_coe]
    rw [hms]
    exact multiset_sort_ge_coe_eq (s.isFullySorted_iff.mp hsort)

/-- Sharpness of `s.IsFullySorted` in Proposition 2.7.9(2): if `¬ s.IsFullySorted` (for instance
`s = (0, [1, 2])`), no coinciding-center spacing `Y` satisfies `Y.signature = s`. -/
theorem not_exists_centersCoincide_signature_eq_of_not_isFullySorted {I n : ℕ}
    {s : SpacingSignature} (hns : ¬ s.IsFullySorted) :
    ¬ ∃ Y : EquidistantSpacing I n, Y.CentersCoincide ∧ Y.signature = s := by
  rintro ⟨Y, hc, rfl⟩
  exact hns (hc.signature_eq_sortedSignature ▸ Y.sortedSignature_isFullySorted)

/-- Canonical realization of `s = (1, [])` in `EquidistantSpacing 1 0` (`Y_0 = {0}`,
Proposition 2.7.9(3)). -/
def realizeSignatureEqOneZero (s : SpacingSignature) (_hz : s.zeroCount = 1)
    (_hp : s.posCount = 0) : EquidistantSpacing 1 0 :=
  constructSpacing (by decide) (fun _ ↦ 0)
    (show ∀ _ : Fin 1, (0 : ℝ) ∈ Set.Icc 0 1 from fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun _ ↦ 0)
    (fun _ ↦ ⊥) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ by simp)
    (show Pairwise (fun _ _ : Fin 1 ↦ (⊥ : Submodule ℝ (Euc 0)) ⟂ ⊥) from
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun _ ↦ by simp)

private lemma realizeSignatureEqOneZero_classDirection (s : SpacingSignature)
    (hz : s.zeroCount = 1) (hp : s.posCount = 0) (i : Fin 1) :
    Module.finrank ℝ ((realizeSignatureEqOneZero s hz hp).classDirection i) = 0 := by
  unfold realizeSignatureEqOneZero
  rw [constructSpacing_classDirection]
  exact finrank_bot ℝ (Euc 0)

theorem realizeSignatureEqOneZero_isMaximalCoinciding (s : SpacingSignature)
    (hz : s.zeroCount = 1) (hp : s.posCount = 0) :
    (realizeSignatureEqOneZero s hz hp).IsMaximalCoinciding := by
  refine (realizeSignatureEqOneZero s hz hp).isMaximal_of_coinciding_full
    (fun i ↦ by
      unfold realizeSignatureEqOneZero
      rw [constructSpacing_classes, constructSpacing_center, constructSpacing_radius,
        constructSpacing_classAffineSpan])
    ?_
  rw [Fintype.sum_unique]
  exact realizeSignatureEqOneZero_classDirection s hz hp 0

theorem realizeSignatureEqOneZero_isEquilateralNormalForm (s : SpacingSignature)
    (hz : s.zeroCount = 1) (hp : s.posCount = 0) :
    (realizeSignatureEqOneZero s hz hp).IsEquilateralNormalForm :=
  ⟨(realizeSignatureEqOneZero_isMaximalCoinciding s hz hp).1, 1 / 2, half_mem_Ioo_sqrt2_div2,
    fun i _ hri ↦ by
      unfold realizeSignatureEqOneZero at hri
      rw [constructSpacing_radius] at hri
      exact absurd hri (lt_irrefl 0)⟩

@[simp] theorem realizeSignatureEqOneZero_signature (s : SpacingSignature)
    (hz : s.zeroCount = 1) (hp : s.posCount = 0) :
    (realizeSignatureEqOneZero s hz hp).signature = s := by
  set Y := realizeSignatureEqOneZero s hz hp
  have hmax := realizeSignatureEqOneZero_isMaximalCoinciding s hz hp
  have hfr0 : ∀ i : Fin 1, Module.finrank ℝ (Y.classDirection i) = 0 :=
    realizeSignatureEqOneZero_classDirection s hz hp
  rw [hmax.2.signature_eq_sortedSignature]
  apply SpacingSignature.ext
  · rw [EquidistantSpacing.sortedSignature_zeroCount, EquidistantSpacing.zeroDimCount_def, hz]
    have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ Module.finrank ℝ (Y.classDirection i) = 0) =
        Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfr0 i]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · rw [EquidistantSpacing.sortedSignature_posDims, EquidistantSpacing.posDimMultiset_def,
      s.posCount_eq_zero_iff.mp hp]
    have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ 0 < Module.finrank ℝ (Y.classDirection i)) =
        ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfr0 i, lt_self_iff_false,
        Finset.notMem_empty]
    rw [hfilt]; simp

/-- Canonical realization of `s = (1, [d_1])` in `EquidistantSpacing 2 s.dimSum` (`Y_0 = {0}`,
`Y_1 = S^{d_1 - 1}_1(0)`, Proposition 2.7.9(3)). -/
def realizeSignatureEqOnePos (s : SpacingSignature) (_hz : s.zeroCount = 1)
    (hp : s.posCount = 1) : EquidistantSpacing 2 s.dimSum :=
  have hd_pos : 0 < s.dimSum := by have := s.posCount_le_dimSum; omega
  let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let V : Fin 2 → Submodule ℝ (Euc s.dimSum) := fun i ↦ if i = 0 then ⊥ else ⊤
  constructSpacing (by decide) r
    (show ∀ i : Fin 2, r i ∈ Set.Icc 0 1 from fun i ↦ by
      dsimp [r]; split_ifs <;> norm_num)
    (fun _ ↦ 0)
    V
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals simp [r])
    (fun i ↦ by
      fin_cases i
      · change (0 : ℝ) < 0 ↔ 0 < Module.finrank ℝ (⊥ : Submodule ℝ (Euc s.dimSum))
        rw [finrank_bot]; simp
      · change (0 : ℝ) < 1 ↔ 0 < Module.finrank ℝ (⊤ : Submodule ℝ (Euc s.dimSum))
        rw [finrank_top, finrank_euclideanSpace_fin]; simp [hd_pos])
    (show Pairwise (fun i j : Fin 2 ↦ V i ⟂ V j) from fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals simp [V])
    (fun i ↦ by
      have hrng : Set.range (fun _ : Fin 2 ↦ (0 : Euc s.dimSum)) = {0} := by ext x; simp
      rw [hrng, vectorSpan_singleton]
      exact Submodule.isOrtho_iff_inner_eq.mpr fun _ _ _ hy ↦ by
        rw [(Submodule.mem_bot ℝ).mp hy, inner_zero_right])

@[simp] theorem realizeSignatureEqOnePos_classDirection (s : SpacingSignature)
    (hz : s.zeroCount = 1) (hp : s.posCount = 1) (i : Fin 2) :
    Module.finrank ℝ ((realizeSignatureEqOnePos s hz hp).classDirection i) =
      if i = 0 then 0 else s.dimSum := by
  unfold realizeSignatureEqOnePos
  rw [constructSpacing_classDirection]
  fin_cases i
  · rw [Fin.zero_eta, ite_eq_left rfl, ite_eq_left rfl]
    exact finrank_bot ℝ (Euc s.dimSum)
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [Fin.mk_one, ite_eq_right h10, ite_eq_right h10, finrank_top, finrank_euclideanSpace_fin]

theorem realizeSignatureEqOnePos_isMaximalCoinciding (s : SpacingSignature)
    (hz : s.zeroCount = 1) (hp : s.posCount = 1) :
    (realizeSignatureEqOnePos s hz hp).IsMaximalCoinciding := by
  refine (realizeSignatureEqOnePos s hz hp).isMaximal_of_coinciding_full
    (fun i ↦ by
      unfold realizeSignatureEqOnePos
      rw [constructSpacing_classes, constructSpacing_center, constructSpacing_radius,
        constructSpacing_classAffineSpan])
    ?_
  rw [Fin.sum_univ_two, realizeSignatureEqOnePos_classDirection,
    realizeSignatureEqOnePos_classDirection]
  simp

theorem realizeSignatureEqOnePos_isEquilateralNormalForm (s : SpacingSignature)
    (hz : s.zeroCount = 1) (hp : s.posCount = 1) :
    (realizeSignatureEqOnePos s hz hp).IsEquilateralNormalForm :=
  (realizeSignatureEqOnePos_isMaximalCoinciding s hz hp).isEquilateralNormalForm_of_two_le
    (by decide)

@[simp] theorem realizeSignatureEqOnePos_signature (s : SpacingSignature)
    (hz : s.zeroCount = 1) (hp : s.posCount = 1) :
    (realizeSignatureEqOnePos s hz hp).signature = s := by
  set Y := realizeSignatureEqOnePos s hz hp
  have hmax := realizeSignatureEqOnePos_isMaximalCoinciding s hz hp
  have hd_pos : 0 < s.dimSum := by have := s.posCount_le_dimSum; omega
  have hfr0 : Module.finrank ℝ (Y.classDirection 0) = 0 := by simp [Y]
  have hfr1 : Module.finrank ℝ (Y.classDirection 1) = s.dimSum := by simp [Y]
  rw [hmax.2.signature_eq_sortedSignature]
  apply SpacingSignature.ext
  · rw [EquidistantSpacing.sortedSignature_zeroCount, EquidistantSpacing.zeroDimCount_def, hz]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ Module.finrank ℝ (Y.classDirection i) = 0) =
        {0} := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, hfr0]
      · simp only [Fin.mk_one, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, hfr1, hd_pos.ne', show ¬ ((1 : Fin 2) = 0) by decide]
    rw [hfilt]; simp
  · rw [EquidistantSpacing.sortedSignature_posDims, EquidistantSpacing.posDimMultiset_def]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ 0 < Module.finrank ℝ (Y.classDirection i)) =
        {1} := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, hfr0, lt_self_iff_false, show ¬ ((0 : Fin 2) = 1) by decide]
      · simp only [Fin.mk_one, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, hfr1, hd_pos]
    have hpd : s.posDims = [s.dimSum] := by
      rcases h : s.posDims with _ | ⟨d₀, _ | ⟨d₁, ds⟩⟩
      · exfalso; rw [s.posCount_def, h] at hp; simp at hp
      · simp [s.dimSum_def, h]
      · exfalso; rw [s.posCount_def, h] at hp; simp at hp
    rw [hfilt, hpd]
    change (({(1 : Fin 2)} : Finset (Fin 2)).val.map
        fun i : Fin 2 ↦ Module.finrank ℝ (Y.classDirection i)).sort (· ≥ ·) = [s.dimSum]
    simp [hfr1]

/-- Every `s ∈ maxValidSignaturesEq I n` is realized in `EquidistantSpacing I n` by a
coinciding-center maximal spacing in equilateral normal form. -/
theorem exists_isMaximalCoinciding_of_mem_maxValidSignaturesEq {I n : ℕ} {s : SpacingSignature}
    (hs : s ∈ maxValidSignaturesEq I n) :
    ∃ Y : EquidistantSpacing I n,
      Y.IsMaximalCoinciding ∧ Y.IsEquilateralNormalForm ∧ Y.signature = s := by
  obtain ⟨hsort, rfl, hI, rfl, hz_cases⟩ := hs
  have hcls_eq := s.classCount_eq_zeroCount_add_posCount
  rcases hz_cases with hz0 | ⟨hz1, hle2⟩
  · have hpos : 1 ≤ s.posCount := by omega
    have hI_eq : s.posCount = s.classCount := by omega
    exact hI_eq ▸ ⟨realizeSignatureEqZero s hz0 hpos hsort,
      realizeSignatureEqZero_isMaximalCoinciding s hz0 hpos hsort,
      realizeSignatureEqZero_isEquilateralNormalForm s hz0 hpos hsort,
      realizeSignatureEqZero_signature s hz0 hpos hsort⟩
  · rcases Nat.eq_zero_or_pos s.posCount with hp0 | hp_pos
    · have hI1 : 1 = s.classCount := by omega
      have hn0 : 0 = s.dimSum := (s.dimSum_eq_zero_iff.mpr (s.posCount_eq_zero_iff.mp hp0)).symm
      exact hI1 ▸ hn0 ▸ ⟨realizeSignatureEqOneZero s hz1 hp0,
        realizeSignatureEqOneZero_isMaximalCoinciding s hz1 hp0,
        realizeSignatureEqOneZero_isEquilateralNormalForm s hz1 hp0,
        realizeSignatureEqOneZero_signature s hz1 hp0⟩
    · have hp1 : s.posCount = 1 := by omega
      have hI2 : 2 = s.classCount := by omega
      exact hI2 ▸ ⟨realizeSignatureEqOnePos s hz1 hp1,
        realizeSignatureEqOnePos_isMaximalCoinciding s hz1 hp1,
        realizeSignatureEqOnePos_isEquilateralNormalForm s hz1 hp1,
        realizeSignatureEqOnePos_signature s hz1 hp1⟩

/-! ### Section 3: Squash-and-Stretch Construction Criterion and the 4D Counterexample -/

/-- General squash-and-stretch isomorphism criterion for `constructSpacing` over
`Y.classDirection` on any maximal equidistant spacing `Y`. -/
theorem EquidistantSpacing.IsMaximal.isSquashStretchIsoBy_constructSpacing {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal)
    (r' : Fin I → ℝ) (hr' : ∀ i, r' i ∈ Set.Icc 0 1)
    (c' : Fin I → Euc n)
    (hc' : ∀ i j, i ≠ j → ‖c' i - c' j‖ ^ 2 = 1 - r' i ^ 2 - r' j ^ 2)
    (hdim' : ∀ i, 0 < r' i ↔ 0 < Module.finrank ℝ (Y.classDirection i))
    (hVcenters : ∀ i, Y.classDirection i ⟂ vectorSpan ℝ (Set.range c'))
    (hc'_iff : ∀ i j : Fin I, Y.center i = Y.center j ↔ c' i = c' j)
    (δ : Fin I → ℝ) (hδ_pos : ∀ i, 0 < δ i) (hδ_rad : ∀ i, δ i * Y.radius i = r' i) :
    IsSquashStretchIsoBy Y
      (constructSpacing Y.one_le r' hr' c' Y.classDirection hc' hdim'
        (show Pairwise (fun i j ↦ Y.classDirection i ⟂ Y.classDirection j) from
          fun _ _ hij ↦ Y.classDirection_ortho hij)
        hVcenters)
      (mkSquashStretchMap Y c' δ) := by
  have hc'_imp : ∀ i j : Fin I, Y.center i = Y.center j → c' i = c' j :=
    fun i j h ↦ (hc'_iff i j).mp h
  refine ⟨isSquashStretchOf_mkSquashStretchMap Y hc'_iff (fun i ↦ (hδ_pos i).ne'), fun i ↦ ?_⟩
  ext z
  rw [constructSpacing_classes, Y.classes_eq_sphere_inter_of_isMaximal hY i]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hxs, hxA⟩, rfl⟩
    rw [mkSquashStretchMap_apply_of_mem Y hc'_imp δ hxA]
    rw [Metric.mem_sphere, dist_eq_norm] at hxs
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hδ_pos i), hxs, hδ_rad i]
    · rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
      exact (Y.classDirection i).smul_mem (δ i)
        (AffineSubspace.vsub_mem_direction hxA (Y.center_mem_classAffineSpan i))
  · rintro ⟨hzs, hzA⟩
    rw [Metric.mem_sphere, dist_eq_norm] at hzs
    rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzA
    let x : Euc n := (δ i)⁻¹ • (z - c' i) + Y.center i
    have hxA : x ∈ Y.classAffineSpan i :=
      AffineSubspace.vadd_mem_of_mem_direction ((Y.classDirection i).smul_mem (δ i)⁻¹ hzA)
        (Y.center_mem_classAffineSpan i)
    refine ⟨x, ⟨?_, hxA⟩, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm]; dsimp only [x]
      rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδ_pos i),
        hzs, ← hδ_rad i, inv_mul_cancel_left₀ (hδ_pos i).ne']
    · rw [mkSquashStretchMap_apply_of_mem Y hc'_imp δ hxA]; dsimp only [x]
      rw [add_sub_cancel_right, smul_inv_smul₀ (hδ_pos i).ne']; abel

/-- Signature `(1, [1, 2])` in `maxValidSignaturesNeq 3 4`. -/
def sig1_12 : SpacingSignature where
  zeroCount := 1
  posDims := [1, 2]
  pos_of_mem := by decide
  tail_sorted := by decide

/-- Signature `(1, [2, 1])` in `maxValidSignaturesNeq 3 4`. -/
def sig1_21 : SpacingSignature where
  zeroCount := 1
  posDims := [2, 1]
  pos_of_mem := by decide
  tail_sorted := by decide

@[simp] theorem sig1_12_zeroCount : sig1_12.zeroCount = 1 := by unfold sig1_12; rfl
@[simp] theorem sig1_12_posDims : sig1_12.posDims = [1, 2] := by unfold sig1_12; rfl
@[simp] theorem sig1_21_zeroCount : sig1_21.zeroCount = 1 := by unfold sig1_21; rfl
@[simp] theorem sig1_21_posDims : sig1_21.posDims = [2, 1] := by unfold sig1_21; rfl

private theorem exists_inner_swap_squashStretchIso {I n : ℕ} (hI : I = 3) (hn : n = 4)
    (Y₁ : EquidistantSpacing I n) (hY₁_max : Y₁.IsMaximalNonCoinciding)
    (hin0 : Y₁.IsInnerClass ⟨0, by omega⟩)
    (hr1 : Y₁.radius ⟨1, by omega⟩ = 1 / 2)
    (hfr0 : Module.finrank ℝ (Y₁.classDirection ⟨0, by omega⟩) = 1)
    (hfr1 : Module.finrank ℝ (Y₁.classDirection ⟨1, by omega⟩) = 2)
    (hfr2 : Module.finrank ℝ (Y₁.classDirection ⟨2, by omega⟩) = 0) :
    ∃ Y₂ : EquidistantSpacing I n,
      Y₂.IsMaximalNonCoinciding ∧
      Y₂.IsEquilateralNormalForm ∧
      AreSquashStretchIsomorphic Y₁ Y₂ ∧
      AreSpacingIsometric Y₁ Y₂ ∧
      Y₂.signature = sig1_21 := by
  subst hI; subst hn
  change Y₁.IsInnerClass 0 at hin0
  change Y₁.radius 1 = 1 / 2 at hr1
  change Module.finrank ℝ (Y₁.classDirection 0) = 1 at hfr0
  change Module.finrank ℝ (Y₁.classDirection 1) = 2 at hfr1
  change Module.finrank ℝ (Y₁.classDirection 2) = 0 at hfr2
  let swap01 : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  let r' : Fin 3 → ℝ := fun i ↦ Y₁.radius (swap01 i)
  let c' : Fin 3 → Euc 4 := fun i ↦ Y₁.center (swap01 i)
  have hr' : ∀ i : Fin 3, r' i ∈ Set.Icc 0 1 := fun i ↦ Y₁.radius_mem_Icc (swap01 i)
  have hc' : ∀ i j : Fin 3, i ≠ j → ‖c' i - c' j‖ ^ 2 = 1 - r' i ^ 2 - r' j ^ 2 :=
    fun i j hij ↦ Y₁.norm_center_sub_center_sq (swap01.injective.ne hij)
  have hrad0_pos : 0 < Y₁.radius 0 :=
    (Y₁.radius_pos_iff_finrank_classDirection_pos 0).mpr (by omega)
  have hrad1_pos : 0 < Y₁.radius 1 :=
    (Y₁.radius_pos_iff_finrank_classDirection_pos 1).mpr (by omega)
  have hrad2_zero : Y₁.radius 2 = 0 :=
    (Y₁.radius_eq_zero_iff_finrank_classDirection_eq_zero 2).mpr hfr2
  have hdim' : ∀ i : Fin 3, 0 < r' i ↔ 0 < Module.finrank ℝ (Y₁.classDirection i) := fun i ↦ by
    fin_cases i
    · change 0 < Y₁.radius 1 ↔ 0 < Module.finrank ℝ (Y₁.classDirection 0)
      rw [hfr0]; exact ⟨fun _ ↦ by omega, fun _ ↦ hrad1_pos⟩
    · change 0 < Y₁.radius 0 ↔ 0 < Module.finrank ℝ (Y₁.classDirection 1)
      rw [hfr1]; exact ⟨fun _ ↦ by omega, fun _ ↦ hrad0_pos⟩
    · change 0 < Y₁.radius 2 ↔ 0 < Module.finrank ℝ (Y₁.classDirection 2)
      rw [hrad2_zero, hfr2]; simp
  have hrng_c' : Set.range c' = Set.range Y₁.center := swap01.surjective.range_comp Y₁.center
  have hVc' : ∀ i : Fin 3, Y₁.classDirection i ⟂ vectorSpan ℝ (Set.range c') := fun i ↦ by
    rw [hrng_c', ← Y₁.centersDirection_eq_vectorSpan]
    exact Y₁.classDirection_ortho_centersDirection i
  have hsys₁ := hY₁_max.isOrthocentricSystem_center
  have hinj_c₁ : Function.Injective Y₁.center := by
    intro a b hab
    let e := finCongr (show (3 - 2) + 2 = 3 by decide)
    have hinj := hsys₁.injective (by decide)
    have hcomp : (Y₁.center ∘ e) (e.symm a) = (Y₁.center ∘ e) (e.symm b) := by simp [hab]
    simpa using congrArg e (hinj hcomp)
  have hc'_iff : ∀ i j : Fin 3, Y₁.center i = Y₁.center j ↔ c' i = c' j :=
    fun i j ↦ ⟨fun h ↦ by rw [hinj_c₁ h],
      fun h ↦ by rw [swap01.injective (hinj_c₁ h)]⟩
  let δ : Fin 3 → ℝ := fun i ↦
    if i = 0 then r' 0 / Y₁.radius 0 else if i = 1 then r' 1 / Y₁.radius 1 else 1
  have hδ_pos : ∀ i : Fin 3, 0 < δ i := fun i ↦ by
    fin_cases i
    · exact div_pos hrad1_pos hrad0_pos
    · exact div_pos hrad0_pos hrad1_pos
    · dsimp [δ]; norm_num
  have hδ_rad : ∀ i : Fin 3, δ i * Y₁.radius i = r' i := fun i ↦ by
    fin_cases i
    · exact div_mul_cancel₀ (r' 0) hrad0_pos.ne'
    · exact div_mul_cancel₀ (r' 1) hrad1_pos.ne'
    · change 1 * Y₁.radius 2 = Y₁.radius 2; ring
  let Y₂ := constructSpacing Y₁.one_le r' hr' c' Y₁.classDirection hc' hdim'
    (show Pairwise (fun i j ↦ Y₁.classDirection i ⟂ Y₁.classDirection j) from
      fun _ _ hij ↦ Y₁.classDirection_ortho hij)
    hVc'
  have hiso : IsSquashStretchIsoBy Y₁ Y₂ (mkSquashStretchMap Y₁ c' δ) :=
    hY₁_max.1.isSquashStretchIsoBy_constructSpacing r' hr' c' hc' hdim' hVc' hc'_iff δ
      hδ_pos hδ_rad
  have hY₂_max : Y₂.IsMaximalNonCoinciding := hiso.isMaximalNonCoinciding_iff.mpr hY₁_max
  have hin1_Y₂ : Y₂.IsInnerClass 1 := by
    rw [EquidistantSpacing.isInnerClass_iff]
    have hc1 : Y₂.center 1 = Y₁.center 0 := by
      dsimp only [Y₂]; rw [constructSpacing_center]; rfl
    have himg : Y₂.center '' ({(1 : Fin 3)}ᶜ : Set (Fin 3)) =
        Y₁.center '' ({(0 : Fin 3)}ᶜ : Set (Fin 3)) := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨j, hj1, hjx⟩ ↦ ⟨swap01 j, fun h ↦ hj1 ?_, ?_⟩,
        fun ⟨k, hk0, hkx⟩ ↦ ⟨swap01 k, fun h ↦ hk0 ?_, ?_⟩⟩
      · have := congrArg swap01 h; simpa [swap01] using this
      · rw [← hjx]; dsimp only [Y₂]; rw [constructSpacing_center]
      · have := congrArg swap01 h; simpa [swap01] using this
      · rw [← hkx]; dsimp only [Y₂]; rw [constructSpacing_center]; dsimp [c', swap01]; simp
    rw [hc1, himg]
    exact EquidistantSpacing.isInnerClass_iff.mp hin0
  have hY₂_enf : Y₂.IsEquilateralNormalForm := by
    refine ⟨hY₂_max.1, 1 / 2, half_mem_Ioo_sqrt2_div2, fun i hni hri ↦ ?_⟩
    have hi_ne1 : i ≠ 1 := fun h1 ↦ hni (h1 ▸ hin1_Y₂)
    dsimp only [Y₂] at hri ⊢
    rw [constructSpacing_radius] at hri ⊢
    fin_cases i
    · exact hr1
    · exact absurd rfl hi_ne1
    · change 0 < Y₁.radius 2 at hri
      rw [hrad2_zero] at hri
      exact absurd hri (lt_irrefl 0)
  have hY₂_fr : ∀ i : Fin 3, Module.finrank ℝ (Y₂.classDirection i) =
      Module.finrank ℝ (Y₁.classDirection i) := fun i ↦ by
    dsimp only [Y₂]; rw [constructSpacing_classDirection]
  have hY₂_sig : Y₂.signature = sig1_21 := by
    apply SpacingSignature.ext
    · rw [EquidistantSpacing.signature_zeroCount, EquidistantSpacing.zeroDimCount_def,
        sig1_21_zeroCount]
      have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ Module.finrank ℝ (Y₂.classDirection i) = 0) =
          {2} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        fin_cases i
        · rw [Fin.zero_eta, hY₂_fr 0, hfr0]; decide
        · rw [Fin.mk_one, hY₂_fr 1, hfr1]; decide
        · have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
          rw [h2, hY₂_fr 2, hfr2]; decide
      rw [hfilt]; rfl
    · rw [hY₂_max.signature_posDims_of_isInnerClass hin1_Y₂, hY₂_fr 1, hfr1, sig1_21_posDims]
      have hfilt : (Finset.univ.filter fun j : Fin 3 ↦
          j ≠ 1 ∧ 0 < Module.finrank ℝ (Y₂.classDirection j)) = {0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        fin_cases j
        · rw [Fin.zero_eta, hY₂_fr 0, hfr0]; decide
        · constructor
          · rintro ⟨h, _⟩; exact absurd rfl h
          · intro h; exact absurd h (by decide)
        · have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
          rw [h2, hY₂_fr 2, hfr2]; decide
      rw [hfilt]
      change 2 :: (({(0 : Fin 3)} : Finset (Fin 3)).val.map
          fun j : Fin 3 ↦ Module.finrank ℝ (Y₂.classDirection j)).sort (· ≥ ·) = [2, 1]
      simp [hY₂_fr 0, hfr0]
  exact ⟨Y₂, hY₂_max, hY₂_enf, ⟨_, hiso⟩,
    AreSpacingIsometric.of_squashStretchIsomorphic ⟨_, hiso⟩, hY₂_sig⟩

/-- Explicit 4D counterexample (`(1, [1, 2])` vs `(1, [2, 1])`) showing that two non-coinciding
maximal equidistant spacings in `EquidistantSpacing 3 4` can both be in equilateral normal form and
squash-and-stretch isomorphic (hence `AreSpacingIsometric`) while having distinct signatures and
failing `AreInnerSpacingIsometric`. -/
theorem exists_squashStretchIso_signature_ne :
    ∃ Y₁ Y₂ : EquidistantSpacing 3 4,
      Y₁.IsMaximalNonCoinciding ∧
      Y₂.IsMaximalNonCoinciding ∧
      Y₁.IsEquilateralNormalForm ∧
      Y₂.IsEquilateralNormalForm ∧
      AreSquashStretchIsomorphic Y₁ Y₂ ∧
      AreSpacingIsometric Y₁ Y₂ ∧
      Y₁.signature = sig1_12 ∧
      Y₂.signature = sig1_21 ∧
      Y₁.signature ≠ Y₂.signature := by
  have hpos : 1 ≤ sig1_12.posCount := by
    rw [SpacingSignature.posCount_def, sig1_12_posDims]; decide
  have hcls : 3 ≤ sig1_12.classCount := by
    rw [SpacingSignature.classCount_def, sig1_12_zeroCount, sig1_12_posDims]; decide
  have hI : sig1_12.classCount = 3 := by
    rw [SpacingSignature.classCount_def, sig1_12_zeroCount, sig1_12_posDims]; decide
  have hn : sig1_12.classCount - 2 + sig1_12.dimSum = 4 := by
    rw [hI, SpacingSignature.dimSum_def, sig1_12_posDims]; rfl
  let Y₁ := realizeSignatureNeq sig1_12 hpos hcls (1 / 2) half_mem_Ioo_sqrt2_div2
  have hY₁_max := realizeSignatureNeq_isMaximalNonCoinciding sig1_12 hpos hcls (1 / 2)
    half_mem_Ioo_sqrt2_div2
  have hY₁_enf := realizeSignatureNeq_isEquilateralNormalForm sig1_12 hpos hcls (1 / 2)
    half_mem_Ioo_sqrt2_div2
  have hY₁_sig := realizeSignatureNeq_signature sig1_12 hpos hcls (1 / 2)
    half_mem_Ioo_sqrt2_div2
  have hin0 := realizeSignatureNeq_isInnerClass_zero sig1_12 hpos hcls (1 / 2)
    half_mem_Ioo_sqrt2_div2
  have hr1 : Y₁.radius ⟨1, by omega⟩ = 1 / 2 := by
    dsimp only [Y₁]
    rw [realizeSignatureNeq_radius, canonicalNonCoincidingRadii_def]
    have hval : (finCongr sig1_12.classCount_eq_zeroCount_add_posCount ⟨1, by omega⟩).1 = 1 := rfl
    have h10 : (finCongr sig1_12.classCount_eq_zeroCount_add_posCount ⟨1, by omega⟩).1 ≠ 0 := by
      rw [hval]; decide
    have h1k : (finCongr sig1_12.classCount_eq_zeroCount_add_posCount ⟨1, by omega⟩).1 <
        sig1_12.posCount := by
      rw [hval, SpacingSignature.posCount_def, sig1_12_posDims]; decide
    rw [ite_eq_right h10, ite_eq_left h1k]
  have hfr0 : Module.finrank ℝ (Y₁.classDirection ⟨0, by omega⟩) = 1 := by
    dsimp only [Y₁]; rw [realizeSignatureNeq_classDirection]; rfl
  have hfr1 : Module.finrank ℝ (Y₁.classDirection ⟨1, by omega⟩) = 2 := by
    dsimp only [Y₁]; rw [realizeSignatureNeq_classDirection]; rfl
  have hfr2 : Module.finrank ℝ (Y₁.classDirection ⟨2, by omega⟩) = 0 := by
    dsimp only [Y₁]; rw [realizeSignatureNeq_classDirection]; rfl
  obtain ⟨Y₂, hY₂_max, hY₂_enf, hss, hiso, hY₂_sig⟩ :=
    exists_inner_swap_squashStretchIso hI hn Y₁ hY₁_max hin0 hr1 hfr0 hfr1 hfr2
  have hne : sig1_12 ≠ sig1_21 := fun h ↦ by
    have hp := congrArg SpacingSignature.posDims h
    simp at hp
  exact hI ▸ hn ▸ ⟨Y₁, Y₂, hY₁_max, hY₂_max, hY₁_enf, hY₂_enf, hss, hiso, hY₁_sig, hY₂_sig,
    by rw [hY₁_sig, hY₂_sig]; exact hne⟩

end Papers.arxiv_2602_18440

end
