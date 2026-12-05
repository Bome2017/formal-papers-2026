module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hoefnagel, N. Martins-Ferreira, M.
   Sobral, "On the zero-classes of monoid semi-congruences", arXiv:2602.14015,
   https://arxiv.org/abs/2602.14015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14015.Examples
public import Papers.arxiv_2602_14015.Subcategories
public import Papers.arxiv_2602_14015.Witnesses

/-!
# Strictness of Full Subcategory Inclusions in Section 4

This module proves the strictness of all full subcategory inclusions established in Section 4 of
*On the zero-classes of monoid semi-congruences* (`arXiv:2602.14015`):

- **Primary chain `𝒞₅ ⊂ 𝒞₄ ⊂ 𝒞₃ ⊂ 𝒞₂ ⊂ 𝒞₁ ⊂ 𝒞`** (`main.tex:285–292`):
  `propC1_ne_top`, `propC2_ne_propC1`, `propC3_ne_propC2`, `propC4_ne_propC3`, `propC5_ne_propC4`.
- **Zero-class chain `𝒞_{(1,0)} ⊂ 𝒞_{0.5} ⊂ 𝒞₀ ⊂ 𝒞` and vertical separations**
  (`main.tex:308, 324–332`): `propC0_ne_top_and_propC1_ne_propC0`,
  `s3SwapSubgroup_separates_zeroClass_layers`, `parallel_zeroClass_chain_strict`.
- **Positive-cone and homogeneity chain `𝒞_{(4,0)} ⊂ 𝒟_i ⊂ 𝒟 ⊂ 𝒞_{0.5} ⊂ 𝒞`**
  (`main.tex:353–362`): `propD_ne_propC05`, `propDr_and_propDl_ne_propD`,
  `propC40_ne_propDr_and_propDl`.
- **Group-cone subcategories `𝒟_{h,r}` and `𝒟_{h,l}`** (`main.tex:376–379`, Note 3):
  `dyadicAffine_separates_Dhr_Dhl_and_C50`.

## Source correspondence

- `main.tex`, Section 4 (lines 285–292, 308, 324–332, 353–362,
  376–379).

## Formalization notes

- **Section 3 Example 2 & line 287** (`main.tex:213–227, 287`): `(Function.End ℕ+,
  doublingSubmonoid)` belongs to `𝒞₁ \ 𝒞₀` (`propC0_ne_top_and_propC1_ne_propC0`), whereas
  Example 1 `(BicyclicMonoid, evenBicyclicSubmonoid)` witnesses `𝒞₁ ≠ 𝒞` (`propC1_ne_top`).
- **Section 4 `𝒟_h`** (`main.tex:376–379`): `propDhr ≠ propDhl` and `propDr ≠ propDl`, witnessed
  by `(DyadicAffine, dyadicBaseSubgroup)` and its opposite
  (`dyadicAffine_separates_Dhr_Dhl_and_C50`).
-/

public section

namespace Papers.arxiv_2602_14015

open CategoryTheory

section PrimaryChainStrictness

open Semigroup

/-- **Section 4 (`main.tex:287`, Example 1)**: `(BicyclicMonoid, evenBicyclicSubmonoid) ∉ 𝒞₁`,
hence `𝒞₁ ≠ 𝒞`. -/
theorem propC1_ne_top :
    ¬ propC1 (SubmonoidPair.of BicyclicMonoid evenBicyclicSubmonoid) ∧
      propC1.{0} ≠ ⊤ := by
  have hNot : ¬ propC1 (SubmonoidPair.of BicyclicMonoid evenBicyclicSubmonoid) := by
    rw [propC1_apply]
    exact not_isSemiCongruence_mRel_evenBicyclic.2.1
  refine ⟨hNot, fun hEq ↦ hNot ?_⟩
  have htop : (⊤ : ObjectProperty SubmonoidPair.{0})
      (SubmonoidPair.of BicyclicMonoid evenBicyclicSubmonoid) := trivial
  rwa [← hEq] at htop

/-- **Section 4 (`main.tex:288`, Example I(ii))**: `(Function.End ℕ, ⊥) ∈ 𝒞₁ \ 𝒞₂`,
hence `𝒞₂ ≠ 𝒞₁`. -/
theorem propC2_ne_propC1 :
    propC1 (SubmonoidPair.of (Function.End ℕ) ⊥) ∧
      ¬ propC2 (SubmonoidPair.of (Function.End ℕ) ⊥) ∧
      propC2.{0} ≠ propC1.{0} := by
  have h1 : propC1 (SubmonoidPair.of (Function.End ℕ) ⊥) := by
    rw [propC1_apply]
    exact (isSemiCongruence_mRel_bot (A := Function.End ℕ)).internal
  have h2 : ¬ propC2 (SubmonoidPair.of (Function.End ℕ) ⊥) := by
    rw [propC2_apply]
    exact endNat_bot_not_conditionStar.2
  refine ⟨h1, h2, fun hEq ↦ h2 ?_⟩
  rwa [hEq]

/-- **Section 4 (`main.tex:289`, Example I(i))**: `(Function.End ℕ, ⊤) ∈ 𝒞₂ \ 𝒞₃`,
hence `𝒞₃ ≠ 𝒞₂`. -/
theorem propC3_ne_propC2 :
    propC2 (SubmonoidPair.of (Function.End ℕ) ⊤) ∧
      ¬ propC3 (SubmonoidPair.of (Function.End ℕ) ⊤) ∧
      propC3.{0} ≠ propC2.{0} := by
  have h2 : propC2 (SubmonoidPair.of (Function.End ℕ) ⊤) := by
    rw [propC2_apply]
    exact endNat_top_conditionStar.1
  have h3 : ¬ propC3 (SubmonoidPair.of (Function.End ℕ) ⊤) := by
    rw [propC3_apply]
    exact endNat_top_conditionStar.2
  refine ⟨h2, h3, fun hEq ↦ h3 ?_⟩
  rwa [hEq]

/-- **Section 4 (`main.tex:290`)**: `(Multiplicative ℕ, ⊥) ∈ 𝒞₃ \ 𝒞₄`,
hence `𝒞₄ ≠ 𝒞₃`. -/
theorem propC4_ne_propC3 :
    propC3 (SubmonoidPair.of (Multiplicative ℕ) ⊥) ∧
      ¬ propC4 (SubmonoidPair.of (Multiplicative ℕ) ⊥) ∧
      propC4.{0} ≠ propC3.{0} := by
  have h3 : propC3 (SubmonoidPair.of (Multiplicative ℕ) ⊥) := by
    rw [propC3_apply]
    exact isDedekindFiniteMonoid_of_commMonoid (Multiplicative ℕ)
  have h4 : ¬ propC4 (SubmonoidPair.of (Multiplicative ℕ) ⊥) := by
    rw [propC4_apply]
    exact not_isMonoidGroup_multiplicative_nat
  refine ⟨h3, h4, fun hEq ↦ h4 ?_⟩
  rwa [hEq]

/-- **Section 4 (`main.tex:291`)**: `(Multiplicative ℤ, nonnegIntSubmonoid) ∈ 𝒞₄ \ 𝒞₅`,
hence `𝒞₅ ≠ 𝒞₄`. -/
theorem propC5_ne_propC4 :
    propC4 (SubmonoidPair.of (Multiplicative ℤ) nonnegIntSubmonoid) ∧
      ¬ propC5 (SubmonoidPair.of (Multiplicative ℤ) nonnegIntSubmonoid) ∧
      propC5.{0} ≠ propC4.{0} := by
  have h4 : propC4 (SubmonoidPair.of (Multiplicative ℤ) nonnegIntSubmonoid) := by
    rw [propC4_apply]
    exact (isMonoidGroup_iff (Multiplicative ℤ)).mpr
      fun a ↦ ⟨a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩
  have h5 : ¬ propC5 (SubmonoidPair.of (Multiplicative ℤ) nonnegIntSubmonoid) := by
    rw [propC5_apply]
    exact fun h ↦ not_isSubmonoidGroup_nonnegIntSubmonoid.2 h.2
  refine ⟨h4, h5, fun hEq ↦ h5 ?_⟩
  rwa [hEq]

end PrimaryChainStrictness

section ZeroClassAndParallelStrictness

/-- **Section 4 (`main.tex:308`, Example 2)**: `(Function.End ℕ+, doublingSubmonoid) ∈ 𝒞₁ \ 𝒞₀`,
hence `𝒞₀ ≠ 𝒞` and `𝒞₁ ≠ 𝒞₀`. -/
theorem propC0_ne_top_and_propC1_ne_propC0 :
    propC1 (SubmonoidPair.of (Function.End ℕ+) doublingSubmonoid) ∧
      ¬ propC0 (SubmonoidPair.of (Function.End ℕ+) doublingSubmonoid) ∧
      propC0.{0} ≠ ⊤ ∧
      propC1.{0} ≠ propC0.{0} := by
  have h1 : propC1 (SubmonoidPair.of (Function.End ℕ+) doublingSubmonoid) := by
    rw [propC1_apply]
    exact isSemiCongruence_mRel_doublingSubmonoid.internal
  have h0 : ¬ propC0 (SubmonoidPair.of (Function.End ℕ+) doublingSubmonoid) := by
    rw [propC0_apply]
    exact fun h ↦
      not_conditionR_doublingSubmonoid ((zeroClass_mRel_eq_iff_conditionR doublingSubmonoid).mp h)
  refine ⟨h1, h0, fun hEq ↦ h0 ?_, fun hEq ↦ h0 ?_⟩
  · have htop : (⊤ : ObjectProperty SubmonoidPair.{0})
        (SubmonoidPair.of (Function.End ℕ+) doublingSubmonoid) := trivial
    rwa [← hEq] at htop
  · rwa [← hEq]

/-- `(Equiv.Perm (Fin 3), s3SwapSubgroup.toSubmonoid) ∈ 𝒞₅ \ 𝒞₀`, separating `𝒞_{(i,0)}` from
`𝒞_i` for every `i ∈ {1, 2, 3, 4, 5}` (`main.tex:324–332`). -/
theorem s3SwapSubgroup_separates_zeroClass_layers :
    propC5 (SubmonoidPair.of (Equiv.Perm (Fin 3)) s3SwapSubgroup.toSubmonoid) ∧
      ¬ propC0 (SubmonoidPair.of (Equiv.Perm (Fin 3)) s3SwapSubgroup.toSubmonoid) ∧
      propC50.{0} ≠ propC5.{0} ∧
      propC40.{0} ≠ propC4.{0} ∧
      propC30.{0} ≠ propC3.{0} ∧
      propC20.{0} ≠ propC2.{0} ∧
      propC10.{0} ≠ propC1.{0} := by
  let P : SubmonoidPair.{0} := SubmonoidPair.of (Equiv.Perm (Fin 3)) s3SwapSubgroup.toSubmonoid
  have hC5 : propC5 P := by
    rw [propC5_apply]
    refine ⟨(isMonoidGroup_iff _).mpr fun a ↦ ⟨a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩,
      isSubmonoidGroup_iff.mpr fun u hu ↦
        ⟨u⁻¹, s3SwapSubgroup.inv_mem hu, mul_inv_cancel u, inv_mul_cancel u⟩⟩
  have hC4 : propC4 P := propC5_le_propC4 P hC5
  have hC3 : propC3 P := propC4_le_propC3 P hC4
  have hC2 : propC2 P := propC3_le_propC2 P hC3
  have hC1 : propC1 P := propC2_le_propC1 P hC2
  have hNotC0 : ¬ propC0 P := by
    rw [propC0_apply]
    exact not_conditionR_s3SwapSubgroup.2.2
  refine ⟨hC5, hNotC0,
    fun hEq ↦ hNotC0 ((propC50_apply P).mp (hEq ▸ hC5)).2,
    fun hEq ↦ hNotC0 ((propC40_apply P).mp (hEq ▸ hC4)).2,
    fun hEq ↦ hNotC0 ((propC30_apply P).mp (hEq ▸ hC3)).2,
    fun hEq ↦ hNotC0 ((propC20_apply P).mp (hEq ▸ hC2)).2,
    fun hEq ↦ hNotC0 ((propC10_apply P).mp (hEq ▸ hC1)).2⟩

/-- Strictness of the parallel zero-class chain `𝒞_{(5,0)} ⊂ 𝒞_{(4,0)} ⊂ 𝒞_{(3,0)} ⊂ 𝒞_{(2,0)}
⊂ 𝒞_{(1,0)}` (`main.tex:324–332`). -/
theorem parallel_zeroClass_chain_strict :
    propC50.{0} ≠ propC40.{0} ∧
      propC40.{0} ≠ propC30.{0} ∧
      propC30.{0} ≠ propC20.{0} ∧
      propC20.{0} ≠ propC10.{0} := by
  have h50_40 : propC50.{0} ≠ propC40.{0} := by
    let P := SubmonoidPair.of (Multiplicative ℤ) nonnegIntSubmonoid
    have h40 : propC40 P :=
      (propC40_apply P).mpr ⟨propC5_ne_propC4.1,
        (propC0_apply P).mpr ((zeroClass_mRel_eq_iff_conditionR nonnegIntSubmonoid).mpr
          not_isSubmonoidGroup_nonnegIntSubmonoid.1)⟩
    intro hEq
    exact propC5_ne_propC4.2.1 ((propC50_apply P).mp (hEq ▸ h40)).1
  have h40_30 : propC40.{0} ≠ propC30.{0} := by
    let P := SubmonoidPair.of (Multiplicative ℕ) ⊥
    have h30 : propC30 P :=
      (propC30_apply P).mpr ⟨propC4_ne_propC3.1,
        (propC0_apply P).mpr
          ((zeroClass_mRel_eq_iff_conditionR (⊥ : Submonoid (Multiplicative ℕ))).mpr
            (conditionR_iff.mpr fun x y u hu hxy ↦ by
              rw [Submonoid.mem_bot] at hu ⊢; subst hu; simpa only [mul_one] using hxy))⟩
    intro hEq
    exact propC4_ne_propC3.2.1 ((propC40_apply P).mp (hEq ▸ h30)).1
  have h30_20 : propC30.{0} ≠ propC20.{0} := by
    let P := SubmonoidPair.of (Function.End ℕ) ⊤
    have h20 : propC20 P :=
      (propC20_apply P).mpr ⟨propC3_ne_propC2.1,
        (propC0_apply P).mpr
          ((zeroClass_mRel_eq_iff_conditionR (⊤ : Submonoid (Function.End ℕ))).mpr
            (conditionR_iff.mpr fun _ _ _ _ _ ↦ Submonoid.mem_top _))⟩
    intro hEq
    exact propC3_ne_propC2.2.1 ((propC30_apply P).mp (hEq ▸ h20)).1
  have h20_10 : propC20.{0} ≠ propC10.{0} := by
    let P := SubmonoidPair.of (Function.End ℕ) ⊥
    have h10 : propC10 P :=
      (propC10_apply P).mpr ⟨propC2_ne_propC1.1,
        (propC0_apply P).mpr
          ((zeroClass_mRel_eq_iff_conditionR (⊥ : Submonoid (Function.End ℕ))).mpr
            (conditionR_iff.mpr fun x y u hu hxy ↦ by
              rw [Submonoid.mem_bot] at hu ⊢; subst hu; simpa only [mul_one] using hxy))⟩
    intro hEq
    exact propC2_ne_propC1.2.1 ((propC20_apply P).mp (hEq ▸ h10)).1
  exact ⟨h50_40, h40_30, h30_20, h20_10⟩

end ZeroClassAndParallelStrictness

section PositiveConeAndHomogeneityStrictness

/-- **Section 4 (`main.tex:359`)**: `(MonFin3Zero, monFin3ZeroClot) ∈ 𝒞_{0.5} \ 𝒟`,
hence `𝒟 ≠ 𝒞_{0.5}`. -/
theorem propD_ne_propC05 :
    propC05 (SubmonoidPair.of MonFin3Zero monFin3ZeroClot) ∧
      ¬ propD (SubmonoidPair.of MonFin3Zero monFin3ZeroClot) ∧
      propD.{0} ≠ propC05.{0} := by
  have hC05 : propC05 (SubmonoidPair.of MonFin3Zero monFin3ZeroClot) := by
    rw [propC05_apply]
    exact monFin3Zero_clot_not_positiveCone.2.2.1
  have hNotD : ¬ propD (SubmonoidPair.of MonFin3Zero monFin3ZeroClot) := by
    rw [propD_apply]
    exact monFin3Zero_clot_not_positiveCone.2.2.2
  refine ⟨hC05, hNotD, fun hEq ↦ hNotD ?_⟩
  rwa [hEq]

/-- **Section 4 (`main.tex:360`, Example 3)**: `(Function.End (Fin 3), permEndSubmonoid (Fin 3))`
lies in `𝒟 \ (𝒟_r ∪ 𝒟_l)`, hence `𝒟_r ≠ 𝒟` and `𝒟_l ≠ 𝒟`. -/
theorem propDr_and_propDl_ne_propD :
    propD (SubmonoidPair.of (Function.End (Fin 3)) (permEndSubmonoid (Fin 3))) ∧
      ¬ propDr (SubmonoidPair.of (Function.End (Fin 3)) (permEndSubmonoid (Fin 3))) ∧
      ¬ propDl (SubmonoidPair.of (Function.End (Fin 3)) (permEndSubmonoid (Fin 3))) ∧
      propDr.{0} ≠ propD.{0} ∧
      propDl.{0} ≠ propD.{0} := by
  let P := SubmonoidPair.of (Function.End (Fin 3)) (permEndSubmonoid (Fin 3))
  have hNorm : IsNormalSubmonoid (permEndSubmonoid (Fin 3)) :=
    isNormalSubmonoid_permEndSubmonoid (Fin 3)
  have hD : propD P := by
    rw [propD_apply]
    obtain ⟨E, hE⟩ := isNormalSubmonoid_iff.mp hNorm
    exact IsPositiveCone.mk _ (Con.isInternalEquivalence E).isInternalPreorder hE
  have hNotDr : ¬ propDr P := fun h ↦
    not_isRightHomogeneous_permEndSubmonoid_fin3 ((propDr_apply P).mp h).2
  have hNotDl : ¬ propDl P := fun h ↦
    (not_isLeftHomogeneous_permEndSubmonoid (Fin 3)).1 ((propDl_apply P).mp h).2
  refine ⟨hD, hNotDr, hNotDl, fun hEq ↦ hNotDr ?_, fun hEq ↦ hNotDl ?_⟩
  · rwa [hEq]
  · rwa [hEq]

/-- **Section 4 (`main.tex:361`)**: `(Multiplicative ℕ, ⊥) ∈ (𝒟_r ⊓ 𝒟_l) \ 𝒞_{(4,0)}`,
hence `𝒞_{(4,0)} ≠ 𝒟_r` and `𝒞_{(4,0)} ≠ 𝒟_l`. -/
theorem propC40_ne_propDr_and_propDl :
    propDr (SubmonoidPair.of (Multiplicative ℕ) ⊥) ∧
      propDl (SubmonoidPair.of (Multiplicative ℕ) ⊥) ∧
      ¬ propC40 (SubmonoidPair.of (Multiplicative ℕ) ⊥) ∧
      propC40.{0} ≠ propDr.{0} ∧
      propC40.{0} ≠ propDl.{0} := by
  let P := SubmonoidPair.of (Multiplicative ℕ) ⊥
  have hCone : IsPositiveCone (⊥ : Submonoid (Multiplicative ℕ)) := by
    rw [isPositiveCone_iff_zeroClass_syntacticPreorder]
    ext x
    simp only [SetLike.mem_coe, Submonoid.mem_bot, mem_zeroClass_iff, syntacticPreorderRel_iff]
    refine ⟨fun hx y z hyz ↦ ?_, fun h ↦ ?_⟩
    · subst hx; simpa only [mul_one] using hyz
    · have h1 := h 1 1 (by simp only [mul_one])
      simpa only [one_mul, mul_one] using h1
  have hRHom : IsRightHomogeneous (⊥ : Submonoid (Multiplicative ℕ)) :=
    isRightHomogeneous_iff.mpr fun a u hu ↦ ⟨u, hu, mul_comm a u⟩
  have hLHom : IsLeftHomogeneous (⊥ : Submonoid (Multiplicative ℕ)) :=
    isLeftHomogeneous_iff.mpr fun a u hu ↦ ⟨u, hu, mul_comm u a⟩
  have hDr : propDr P := (propDr_apply P).mpr ⟨hCone, hRHom⟩
  have hDl : propDl P := (propDl_apply P).mpr ⟨hCone, hLHom⟩
  have hNotC40 : ¬ propC40 P := fun h ↦ propC4_ne_propC3.2.1 ((propC40_apply P).mp h).1
  refine ⟨hDr, hDl, hNotC40, fun hEq ↦ hNotC40 ?_, fun hEq ↦ hNotC40 ?_⟩
  · rwa [hEq]
  · rwa [hEq]

/-- **Section 4 (`main.tex:376–379`, Formalization note 3)**: `(DyadicAffine, dyadicBaseSubgroup)`
lies in `𝒟_{h,r} \ 𝒟_{h,l}` and `(DyadicAffineᵐᵒᵖ, dyadicBaseSubgroupOp)` lies in
`𝒟_{h,l} \ 𝒟_{h,r}`, hence `𝒟_{h,r} ≠ 𝒟_{h,l}`, `𝒟_r ≠ 𝒟_l`, `𝒞_{(5,0)} ≠ 𝒟_{h,r}`, and
`𝒞_{(5,0)} ≠ 𝒟_{h,l}`. -/
theorem dyadicAffine_separates_Dhr_Dhl_and_C50 :
    propDhr (SubmonoidPair.of DyadicAffine dyadicBaseSubgroup) ∧
      ¬ propDhl (SubmonoidPair.of DyadicAffine dyadicBaseSubgroup) ∧
      propDhl (SubmonoidPair.of DyadicAffineᵐᵒᵖ dyadicBaseSubgroupOp) ∧
      ¬ propDhr (SubmonoidPair.of DyadicAffineᵐᵒᵖ dyadicBaseSubgroupOp) ∧
      propDhr.{0} ≠ propDhl.{0} ∧
      propDr.{0} ≠ propDl.{0} ∧
      propC50.{0} ≠ propDhr.{0} ∧
      propC50.{0} ≠ propDhl.{0} := by
  obtain ⟨⟨hGrp, hRHom, hCone, hNotL, _⟩, ⟨hGrpOp, hLHomOp, hConeOp, hNotROp⟩⟩ :=
    dyadicBaseSubgroup_separates_Dh
  let Pr := SubmonoidPair.of DyadicAffine dyadicBaseSubgroup
  let Pl := SubmonoidPair.of DyadicAffineᵐᵒᵖ dyadicBaseSubgroupOp
  have hPr_Dhr : propDhr Pr := (propDhr_apply Pr).mpr ⟨⟨hCone, hRHom⟩, hGrp⟩
  have hPr_not_Dhl : ¬ propDhl Pr := fun h ↦ hNotL ((propDhl_apply Pr).mp h).1.2
  have hPl_Dhl : propDhl Pl := (propDhl_apply Pl).mpr ⟨⟨hConeOp, hLHomOp⟩, hGrpOp⟩
  have hPl_not_Dhr : ¬ propDhr Pl := fun h ↦ hNotROp ((propDhr_apply Pl).mp h).1.2
  have hNotGrp : ¬ IsMonoidGroup DyadicAffine := by
    intro hG
    obtain ⟨b, hb, _⟩ := (isMonoidGroup_iff DyadicAffine).mp hG ⟨0, 1⟩
    have hpow := congrArg DyadicAffine.pow hb
    simp only [DyadicAffine.mul_pow, DyadicAffine.one_pow] at hpow
    omega
  have hNotGrpOp : ¬ IsMonoidGroup DyadicAffineᵐᵒᵖ := by
    intro hG
    obtain ⟨b, hb, _⟩ := (isMonoidGroup_iff DyadicAffineᵐᵒᵖ).mp hG (MulOpposite.op ⟨0, 1⟩)
    have hb' := congrArg MulOpposite.unop hb
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_one] at hb'
    have hpow := congrArg DyadicAffine.pow hb'
    simp only [DyadicAffine.mul_pow, DyadicAffine.one_pow] at hpow
    omega
  refine ⟨hPr_Dhr, hPr_not_Dhl, hPl_Dhl, hPl_not_Dhr,
    fun hEq ↦ hPr_not_Dhl (hEq ▸ hPr_Dhr),
    fun hEq ↦ hNotL ((propDl_apply Pr).mp (hEq ▸ ((propDr_apply Pr).mpr ⟨hCone, hRHom⟩))).2,
    fun hEq ↦ hNotGrp ((propC5_apply Pr).mp ((propC50_apply Pr).mp (hEq ▸ hPr_Dhr)).1).1,
    fun hEq ↦ hNotGrpOp ((propC5_apply Pl).mp ((propC50_apply Pl).mp (hEq ▸ hPl_Dhl)).1).1⟩

end PositiveConeAndHomogeneityStrictness

end Papers.arxiv_2602_14015
