module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Benayadi, Sofiane Bouarroudj, Hamza El
   Ouali, "Pseudo-Euclidean Novikov Superalgebras: Structure and Properties", arXiv:2605.20775,
   https://arxiv.org/abs/2605.20775, DOI: https://doi.org/10.1016/j.bulsci.2026.103971. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20775.SuperBilin
public import PaperLib.Algebra.Superalgebra.SemiAlternative.Basic

/-!
# Superalgebra Operators, Varieties, Series, and Isomorphisms

Core definitions for Novikov, `L`-, `R`-, `LR`-, left-Leibniz, and pseudo-Euclidean Novikov
superalgebras, their multiplication operators, normalizers, ideals, solvability and nilpotency
series, and pseudo-Euclidean superalgebra isomorphisms.

## Main declarations

- `Papers.arxiv_2605_20775.leftMul`, `rightMul`, `leftNormalizer`, `rightNormalizer`,
  `twoSidedNormalizer`, `mulSubmodule`, `prodSubmodule`, `IsLeftIdeal`, `IsTwoSidedIdeal`.
- `Papers.arxiv_2605_20775.IsLeftSymmSuper`, `IsRightSymmSuper`, `IsLSuper`, `IsRSuper`,
  `IsLRSuper`, `IsLeftLeibnizSuper`, `IsNovikovSuper`, `IsLeftMulSkew`,
  `IsPseudoEuclideanNovikovSuper`.
- `Papers.arxiv_2605_20775.derivedSeriesSuper`, `leftLowerSeries`, `rightLowerSeries`,
  `nilpotentSeries`, `IsSolvableSuper`, `IsLeftNilpotentSuper`, `IsRightNilpotentSuper`,
  `IsNilpotentSuper`, `lieLowerCentralSeries`, `IsNilpotentLieSuper`, `IsTwoStepSolvableLieSuper`,
  `IsTwoStepNilpotentLieSuper`.
- `Papers.arxiv_2605_20775.PseudoEuclideanIso`.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Section 2 (Novikov
  superalgebras) and Section 3.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

private lemma zmod2_ne_add_one' (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma units_smul_eq_zero_iff' {M : Type*} [AddCommGroup M] (u : ℤˣ) {x : M} :
    u • x = 0 ↔ x = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-! ### Left and right multiplication operators and normalizers -/

section MulOps

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Left multiplication operator `L^•_u(v) = u • v`. -/
def leftMul (mul : A →ₗ[K] A →ₗ[K] A) (u : A) : A →ₗ[K] A := mul u

theorem leftMul_def (mul : A →ₗ[K] A →ₗ[K] A) (u : A) : leftMul mul u = mul u := by rfl

@[simp] theorem leftMul_apply (mul : A →ₗ[K] A →ₗ[K] A) (u v : A) :
    leftMul mul u v = mul u v := by rfl

/-- Left normalizer `N_l(A, •) = {u ∈ A | L^•_u = 0}`. -/
def leftNormalizer (mul : A →ₗ[K] A →ₗ[K] A) : Submodule K A where
  carrier := {u | ∀ v, mul u v = 0}
  zero_mem' _ := by simp
  add_mem' hu hv w := by simp [hu w, hv w]
  smul_mem' r _ hu w := by simp [hu w]

theorem leftNormalizer_def (mul : A →ₗ[K] A →ₗ[K] A) :
    (leftNormalizer mul : Set A) = {u | ∀ v, mul u v = 0} := by rfl

@[simp] theorem mem_leftNormalizer_iff {mul : A →ₗ[K] A →ₗ[K] A} {u : A} :
    u ∈ leftNormalizer mul ↔ ∀ v, mul u v = 0 := Iff.rfl

/-- The product submodule `S • T` spanned by `{x • y | x ∈ S, y ∈ T}`. -/
def mulSubmodule (mul : A →ₗ[K] A →ₗ[K] A) (S T : Submodule K A) : Submodule K A :=
  Submodule.span K {z | ∃ x ∈ S, ∃ y ∈ T, mul x y = z}

theorem mulSubmodule_def (mul : A →ₗ[K] A →ₗ[K] A) (S T : Submodule K A) :
    mulSubmodule mul S T = Submodule.span K {z | ∃ x ∈ S, ∃ y ∈ T, mul x y = z} := by rfl

@[simp] theorem mulSubmodule_le_iff {mul : A →ₗ[K] A →ₗ[K] A} {S T U : Submodule K A} :
    mulSubmodule mul S T ≤ U ↔ ∀ x ∈ S, ∀ y ∈ T, mul x y ∈ U := by
  rw [mulSubmodule_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, hxy⟩ ↦ hxy ▸ h x hx y hy⟩

/-- Every product `mul x y` with `x ∈ S` and `y ∈ T` belongs to `mulSubmodule mul S T`. -/
theorem mul_mem_mulSubmodule {mul : A →ₗ[K] A →ₗ[K] A} {S T : Submodule K A}
    {x y : A} (hx : x ∈ S) (hy : y ∈ T) : mul x y ∈ mulSubmodule mul S T :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- The square (product ideal) `A • A = mulSubmodule mul ⊤ ⊤`. -/
def prodSubmodule (mul : A →ₗ[K] A →ₗ[K] A) : Submodule K A :=
  mulSubmodule mul ⊤ ⊤

theorem prodSubmodule_def (mul : A →ₗ[K] A →ₗ[K] A) :
    prodSubmodule mul = mulSubmodule mul ⊤ ⊤ := by rfl

@[simp] theorem prodSubmodule_le_iff {mul : A →ₗ[K] A →ₗ[K] A} {U : Submodule K A} :
    prodSubmodule mul ≤ U ↔ ∀ x y : A, mul x y ∈ U := by
  rw [prodSubmodule_def, mulSubmodule_le_iff]
  exact ⟨fun h x y ↦ h x trivial y trivial, fun h x _ y _ ↦ h x y⟩

/-- Every product `mul x y` belongs to `prodSubmodule mul`. -/
theorem mul_mem_prodSubmodule (mul : A →ₗ[K] A →ₗ[K] A) (x y : A) :
    mul x y ∈ prodSubmodule mul :=
  mul_mem_mulSubmodule (S := ⊤) (T := ⊤) trivial trivial

/-- A submodule `I` is a left ideal of `(A, mul)` if `A • I ⊆ I`. -/
def IsLeftIdeal (mul : A →ₗ[K] A →ₗ[K] A) (I : Submodule K A) : Prop :=
  ∀ u : A, ∀ x ∈ I, mul u x ∈ I

theorem isLeftIdeal_def (mul : A →ₗ[K] A →ₗ[K] A) (I : Submodule K A) :
    IsLeftIdeal mul I = (∀ u : A, ∀ x ∈ I, mul u x ∈ I) := by rfl

@[simp] theorem isLeftIdeal_iff {mul : A →ₗ[K] A →ₗ[K] A} {I : Submodule K A} :
    IsLeftIdeal mul I ↔ ∀ u : A, ∀ x ∈ I, mul u x ∈ I := Iff.rfl

/-- A submodule `I` is a two-sided ideal of `(A, mul)` if `A • I ⊆ I` and `I • A ⊆ I`. -/
def IsTwoSidedIdeal (mul : A →ₗ[K] A →ₗ[K] A) (I : Submodule K A) : Prop :=
  (∀ u : A, ∀ x ∈ I, mul u x ∈ I) ∧ (∀ x ∈ I, ∀ u : A, mul x u ∈ I)

theorem isTwoSidedIdeal_def (mul : A →ₗ[K] A →ₗ[K] A) (I : Submodule K A) :
    IsTwoSidedIdeal mul I =
      ((∀ u : A, ∀ x ∈ I, mul u x ∈ I) ∧ (∀ x ∈ I, ∀ u : A, mul x u ∈ I)) := by rfl

@[simp] theorem isTwoSidedIdeal_iff {mul : A →ₗ[K] A →ₗ[K] A} {I : Submodule K A} :
    IsTwoSidedIdeal mul I ↔
      (∀ u : A, ∀ x ∈ I, mul u x ∈ I) ∧ (∀ x ∈ I, ∀ u : A, mul x u ∈ I) := Iff.rfl

end MulOps

section RightMulOps

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]

/-- Right multiplication operator `R^•_u(v) = (-1)^(|u||v|) v • u`, extended bilinearly via
homogeneous projections. -/
def rightMul (mul : A →ₗ[K] A →ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  LinearMap.mk₂ K
    (fun u v ↦ mul (proj 𝒜 0 v) u + mul (proj 𝒜 1 v) (proj 𝒜 0 u - proj 𝒜 1 u))
    (fun u₁ u₂ v ↦ by
      have h : proj 𝒜 0 (u₁ + u₂) - proj 𝒜 1 (u₁ + u₂) =
          (proj 𝒜 0 u₁ - proj 𝒜 1 u₁) + (proj 𝒜 0 u₂ - proj 𝒜 1 u₂) := by
        simp only [map_add]; abel
      rw [h, map_add, map_add]; abel)
    (fun r u v ↦ by
      have h : proj 𝒜 0 (r • u) - proj 𝒜 1 (r • u) = r • (proj 𝒜 0 u - proj 𝒜 1 u) := by
        simp only [map_smul, smul_sub]
      rw [h, map_smul, map_smul, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])

theorem rightMul_def (mul : A →ₗ[K] A →ₗ[K] A) (u v : A) :
    rightMul 𝒜 mul u v = mul (proj 𝒜 0 v) u + mul (proj 𝒜 1 v) (proj 𝒜 0 u - proj 𝒜 1 u) := by rfl

/-- Evaluation of `rightMul 𝒜 mul u v` on homogeneous elements `u ∈ 𝒜 i` and `v ∈ 𝒜 j`. -/
theorem rightMul_apply_of_mem (mul : A →ₗ[K] A →ₗ[K] A) {i j : ZMod 2} {u v : A}
    (hu : u ∈ 𝒜 i) (hv : v ∈ 𝒜 j) :
    rightMul 𝒜 mul u v = koszulSign i j • mul v u := by
  rw [rightMul_def]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [proj_of_mem_same 𝒜 hv, proj_of_mem_ne (j := 1) 𝒜 hv (by decide)]; simp
  · rw [proj_of_mem_ne (j := 0) 𝒜 hv (by decide), proj_of_mem_same 𝒜 hv,
      proj_of_mem_same 𝒜 hu, proj_of_mem_ne (j := 1) 𝒜 hu (by decide)]; simp
  · rw [proj_of_mem_same 𝒜 hv, proj_of_mem_ne (j := 1) 𝒜 hv (by decide)]; simp
  · rw [proj_of_mem_ne (j := 0) 𝒜 hv (by decide), proj_of_mem_same 𝒜 hv,
      proj_of_mem_ne (j := 0) 𝒜 hu (by decide), proj_of_mem_same 𝒜 hu]; simp

/-- Relation `ad_u = L^•_u - R^•_u` for the supercommutator `unnormSuperComm 𝒜 mul`. -/
theorem unnormSuperComm_eq_leftMul_sub_rightMul (mul : A →ₗ[K] A →ₗ[K] A) (u v : A) :
    unnormSuperComm 𝒜 mul u v = leftMul mul u v - rightMul 𝒜 mul u v := by
  rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
  simp only [leftMul_apply, map_add, LinearMap.add_apply]
  have hcell : ∀ i j : ZMod 2,
      unnormSuperComm 𝒜 mul (proj 𝒜 i u) (proj 𝒜 j v) =
        mul (proj 𝒜 i u) (proj 𝒜 j v) - rightMul 𝒜 mul (proj 𝒜 i u) (proj 𝒜 j v) := by
    intro i j
    rw [unnormSuperComm_apply_of_mem 𝒜 mul (proj_mem 𝒜 i u) (proj_mem 𝒜 j v),
      rightMul_apply_of_mem 𝒜 mul (proj_mem 𝒜 i u) (proj_mem 𝒜 j v)]
  rw [hcell 0 0, hcell 0 1, hcell 1 0, hcell 1 1]
  abel

/-- Right normalizer `N_r(A, •) = {u ∈ A | R^•_u = 0}`. -/
def rightNormalizer (mul : A →ₗ[K] A →ₗ[K] A) : Submodule K A :=
  LinearMap.ker (rightMul 𝒜 mul)

theorem rightNormalizer_def (mul : A →ₗ[K] A →ₗ[K] A) :
    rightNormalizer 𝒜 mul = LinearMap.ker (rightMul 𝒜 mul) := by rfl

@[simp] theorem mem_rightNormalizer_iff {mul : A →ₗ[K] A →ₗ[K] A} {u : A} :
    u ∈ rightNormalizer 𝒜 mul ↔ rightMul 𝒜 mul u = 0 := Iff.rfl

/-- For an even superalgebra product `mul`, `u ∈ N_r(A, •)` iff `v • u = 0` for all `v : A`. -/
theorem mem_rightNormalizer_iff_forall_mul_eq_zero {mul : A →ₗ[K] A →ₗ[K] A}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) {u : A} :
    u ∈ rightNormalizer 𝒜 mul ↔ ∀ v : A, mul v u = 0 := by
  have hpiece : ∀ (j : ZMod 2) (v : A), v ∈ 𝒜 j →
      ((mul v (proj 𝒜 0 u) = 0 ∧ mul v (proj 𝒜 1 u) = 0) ↔ mul v u = 0) := by
    intro j v hv
    constructor
    · rintro ⟨h0, h1⟩
      rw [← proj_zero_add_proj_one 𝒜 u, map_add, h0, h1, add_zero]
    · intro h
      have hsum : mul v (proj 𝒜 0 u) + mul v (proj 𝒜 1 u) = 0 := by
        rw [← map_add, proj_zero_add_proj_one, h]
      have hm0 : mul v (proj 𝒜 0 u) ∈ 𝒜 j := by simpa using hmul hv (proj_mem 𝒜 0 u)
      have hm1 : mul v (proj 𝒜 1 u) ∈ 𝒜 (j + 1) := by simpa using hmul hv (proj_mem 𝒜 1 u)
      have hp0 := congrArg (proj 𝒜 j) hsum
      have hp1 := congrArg (proj 𝒜 (j + 1)) hsum
      rw [map_add, map_zero, proj_of_mem_same 𝒜 hm0,
        proj_of_mem_ne 𝒜 hm1 (zmod2_ne_add_one' j).symm, add_zero] at hp0
      rw [map_add, map_zero, proj_of_mem_ne 𝒜 hm0 (zmod2_ne_add_one' j),
        proj_of_mem_same 𝒜 hm1, zero_add] at hp1
      exact ⟨hp0, hp1⟩
  rw [mem_rightNormalizer_iff]
  constructor
  · intro hR v
    rw [← proj_zero_add_proj_one 𝒜 v, map_add, LinearMap.add_apply]
    have hcell : ∀ j : ZMod 2, mul (proj 𝒜 j v) u = 0 := fun j ↦ by
      have hv := proj_mem 𝒜 j v
      have h0 : rightMul 𝒜 mul u (proj 𝒜 j v) = 0 := by rw [hR]; rfl
      rw [← proj_zero_add_proj_one 𝒜 u, map_add, LinearMap.add_apply,
        rightMul_apply_of_mem 𝒜 mul (proj_mem 𝒜 0 u) hv,
        rightMul_apply_of_mem 𝒜 mul (proj_mem 𝒜 1 u) hv] at h0
      have hm0 : koszulSign 0 j • mul (proj 𝒜 j v) (proj 𝒜 0 u) ∈ 𝒜 j := by
        simpa using hmul hv (proj_mem 𝒜 0 u)
      have hm1 : koszulSign 1 j • mul (proj 𝒜 j v) (proj 𝒜 1 u) ∈ 𝒜 (j + 1) := by
        rw [koszulSign_smul_eq_ite]; split_ifs
        · exact neg_mem (by simpa using hmul hv (proj_mem 𝒜 1 u))
        · simpa using hmul hv (proj_mem 𝒜 1 u)
      have hp0 := congrArg (proj 𝒜 j) h0
      have hp1 := congrArg (proj 𝒜 (j + 1)) h0
      rw [map_add, map_zero, proj_of_mem_same 𝒜 hm0,
        proj_of_mem_ne 𝒜 hm1 (zmod2_ne_add_one' j).symm, add_zero] at hp0
      rw [map_add, map_zero, proj_of_mem_ne 𝒜 hm0 (zmod2_ne_add_one' j),
        proj_of_mem_same 𝒜 hm1, zero_add] at hp1
      exact (hpiece j (proj 𝒜 j v) hv).mp
        ⟨(units_smul_eq_zero_iff' _).mp hp0, (units_smul_eq_zero_iff' _).mp hp1⟩
    rw [hcell 0, hcell 1, add_zero]
  · intro h
    refine linearMap_ext_of_mem 𝒜 fun j v hv ↦ ?_
    have ⟨h0, h1⟩ := (hpiece j v hv).mpr (h v)
    rw [LinearMap.zero_apply, ← proj_zero_add_proj_one 𝒜 u, map_add, LinearMap.add_apply,
      rightMul_apply_of_mem 𝒜 mul (proj_mem 𝒜 0 u) hv,
      rightMul_apply_of_mem 𝒜 mul (proj_mem 𝒜 1 u) hv, h0, h1, smul_zero, smul_zero, add_zero]

/-- Two-sided normalizer `N(A, •) = N_l(A, •) ∩ N_r(A, •)`. -/
def twoSidedNormalizer (mul : A →ₗ[K] A →ₗ[K] A) : Submodule K A :=
  leftNormalizer mul ⊓ rightNormalizer 𝒜 mul

theorem twoSidedNormalizer_def (mul : A →ₗ[K] A →ₗ[K] A) :
    twoSidedNormalizer 𝒜 mul = leftNormalizer mul ⊓ rightNormalizer 𝒜 mul := by rfl

@[simp] theorem mem_twoSidedNormalizer_iff {mul : A →ₗ[K] A →ₗ[K] A} {u : A} :
    u ∈ twoSidedNormalizer 𝒜 mul ↔ u ∈ leftNormalizer mul ∧ u ∈ rightNormalizer 𝒜 mul := Iff.rfl

/-- The product submodule of two graded submodules under an even product is graded. -/
theorem isGradedSubmodule_mulSubmodule {mul : A →ₗ[K] A →ₗ[K] A}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) {S T : Submodule K A}
    (hS : IsGradedSubmodule 𝒜 S) (hT : IsGradedSubmodule 𝒜 T) :
    IsGradedSubmodule 𝒜 (mulSubmodule mul S T) := by
  intro i
  change mulSubmodule mul S T ≤ (mulSubmodule mul S T).comap (proj 𝒜 i)
  rw [mulSubmodule_le_iff]
  intro x hx y hy
  have hhom : ∀ {p q : ZMod 2} {a b : A}, a ∈ S → b ∈ T → a ∈ 𝒜 p → b ∈ 𝒜 q →
      proj 𝒜 i (mul a b) ∈ mulSubmodule mul S T := fun {p q a b} haS hbT hap hbq ↦ by
    have hab : mul a b ∈ 𝒜 (p + q) := by simpa using hmul hap hbq
    by_cases h : p + q = i
    · rw [proj_of_mem_same 𝒜 (h ▸ hab)]; exact mul_mem_mulSubmodule haS hbT
    · rw [proj_of_mem_ne 𝒜 hab h]; exact zero_mem _
  change proj 𝒜 i (mul x y) ∈ mulSubmodule mul S T
  rw [← proj_zero_add_proj_one 𝒜 x, ← proj_zero_add_proj_one 𝒜 y]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
    exact hhom (hS _ x hx) (hT _ y hy) (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _)

/-- For an even superalgebra product, `A • A` is a graded submodule. -/
theorem isGradedSubmodule_prodSubmodule {mul : A →ₗ[K] A →ₗ[K] A}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) : IsGradedSubmodule 𝒜 (prodSubmodule mul) :=
  isGradedSubmodule_mulSubmodule 𝒜 hmul (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)

end RightMulOps

/-! ### Superalgebra varieties and pseudo-Euclidean Novikov superalgebras -/

section Varieties

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable (𝒜 : ZMod 2 → Submodule K A)

/-- Left-symmetric superalgebra: even product with `(u, v, w) = (-1)^(|u||v|) (v, u, w)`. -/
def IsLeftSymmSuper (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  IsHomogeneousBilinearMap 𝒜 0 mul ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
      LinearMap.mulAssociator mul u v w = koszulSign i j • LinearMap.mulAssociator mul v u w

theorem isLeftSymmSuper_def (mul : A →ₗ[K] A →ₗ[K] A) :
    IsLeftSymmSuper 𝒜 mul =
      (IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
          LinearMap.mulAssociator mul u v w = koszulSign i j • LinearMap.mulAssociator mul v u w) :=
  by rfl

@[simp] theorem isLeftSymmSuper_iff {mul : A →ₗ[K] A →ₗ[K] A} :
    IsLeftSymmSuper 𝒜 mul ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
          LinearMap.mulAssociator mul u v w = koszulSign i j • LinearMap.mulAssociator mul v u w :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ hu hv w ↦ h2 hu hv w⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ hu hv w ↦ h2 _ _ _ _ hu hv w⟩⟩

/-- Right-symmetric superalgebra: even product with `(w, u, v) = (-1)^(|u||v|) (w, v, u)`. -/
def IsRightSymmSuper (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  IsHomogeneousBilinearMap 𝒜 0 mul ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
      LinearMap.mulAssociator mul w u v = koszulSign i j • LinearMap.mulAssociator mul w v u

theorem isRightSymmSuper_def (mul : A →ₗ[K] A →ₗ[K] A) :
    IsRightSymmSuper 𝒜 mul =
      (IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
          LinearMap.mulAssociator mul w u v = koszulSign i j • LinearMap.mulAssociator mul w v u) :=
  by rfl

@[simp] theorem isRightSymmSuper_iff {mul : A →ₗ[K] A →ₗ[K] A} :
    IsRightSymmSuper 𝒜 mul ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
          LinearMap.mulAssociator mul w u v = koszulSign i j • LinearMap.mulAssociator mul w v u :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ hu hv w ↦ h2 hu hv w⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ hu hv w ↦ h2 _ _ _ _ hu hv w⟩⟩

/-- `L`-superalgebra: even product satisfying `u • (v • w) = (-1)^(|u||v|) v • (u • w)`. -/
def IsLSuper (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  IsHomogeneousBilinearMap 𝒜 0 mul ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
      mul u (mul v w) = koszulSign i j • mul v (mul u w)

theorem isLSuper_def (mul : A →ₗ[K] A →ₗ[K] A) :
    IsLSuper 𝒜 mul =
      (IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
          mul u (mul v w) = koszulSign i j • mul v (mul u w)) := by rfl

@[simp] theorem isLSuper_iff {mul : A →ₗ[K] A →ₗ[K] A} :
    IsLSuper 𝒜 mul ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
          mul u (mul v w) = koszulSign i j • mul v (mul u w) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ hu hv w ↦ h2 hu hv w⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ hu hv w ↦ h2 _ _ _ _ hu hv w⟩⟩

/-- `R`-superalgebra: even product satisfying `(w • u) • v = (-1)^(|u||v|) (w • v) • u`. -/
def IsRSuper (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  IsHomogeneousBilinearMap 𝒜 0 mul ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
      mul (mul w u) v = koszulSign i j • mul (mul w v) u

theorem isRSuper_def (mul : A →ₗ[K] A →ₗ[K] A) :
    IsRSuper 𝒜 mul =
      (IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
          mul (mul w u) v = koszulSign i j • mul (mul w v) u) := by rfl

@[simp] theorem isRSuper_iff {mul : A →ₗ[K] A →ₗ[K] A} :
    IsRSuper 𝒜 mul ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
          mul (mul w u) v = koszulSign i j • mul (mul w v) u :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ hu hv w ↦ h2 hu hv w⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ hu hv w ↦ h2 _ _ _ _ hu hv w⟩⟩

/-- `LR`-superalgebra: both an `L`-superalgebra and an `R`-superalgebra. -/
def IsLRSuper (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  IsLSuper 𝒜 mul ∧ IsRSuper 𝒜 mul

theorem isLRSuper_def (mul : A →ₗ[K] A →ₗ[K] A) :
    IsLRSuper 𝒜 mul = (IsLSuper 𝒜 mul ∧ IsRSuper 𝒜 mul) := by rfl

@[simp] theorem isLRSuper_iff {mul : A →ₗ[K] A →ₗ[K] A} :
    IsLRSuper 𝒜 mul ↔ IsLSuper 𝒜 mul ∧ IsRSuper 𝒜 mul := Iff.rfl

/-- Left-Leibniz superalgebra: even product satisfying
`(u • v) • w = u • (v • w) - (-1)^(|u||v|) v • (u • w)`. -/
def IsLeftLeibnizSuper (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  IsHomogeneousBilinearMap 𝒜 0 mul ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
      mul (mul u v) w = mul u (mul v w) - koszulSign i j • mul v (mul u w)

theorem isLeftLeibnizSuper_def (mul : A →ₗ[K] A →ₗ[K] A) :
    IsLeftLeibnizSuper 𝒜 mul =
      (IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
          mul (mul u v) w = mul u (mul v w) - koszulSign i j • mul v (mul u w)) := by rfl

@[simp] theorem isLeftLeibnizSuper_iff {mul : A →ₗ[K] A →ₗ[K] A} :
    IsLeftLeibnizSuper 𝒜 mul ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧
        ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
          mul (mul u v) w = mul u (mul v w) - koszulSign i j • mul v (mul u w) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ hu hv w ↦ h2 hu hv w⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ hu hv w ↦ h2 _ _ _ _ hu hv w⟩⟩

/-- Novikov superalgebra: a left-symmetric `R`-superalgebra. -/
def IsNovikovSuper (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  IsLeftSymmSuper 𝒜 mul ∧ IsRSuper 𝒜 mul

theorem isNovikovSuper_def (mul : A →ₗ[K] A →ₗ[K] A) :
    IsNovikovSuper 𝒜 mul = (IsLeftSymmSuper 𝒜 mul ∧ IsRSuper 𝒜 mul) := by rfl

@[simp] theorem isNovikovSuper_iff {mul : A →ₗ[K] A →ₗ[K] A} :
    IsNovikovSuper 𝒜 mul ↔ IsLeftSymmSuper 𝒜 mul ∧ IsRSuper 𝒜 mul := Iff.rfl

/-- Antisymmetry of all left multiplication operators with respect to `B`:
`B (u • v) w = -((-1)^(|u||v|) • B v (u • w))`. -/
def IsLeftMulSkew (B : LinearMap.BilinForm K A) (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
    B (mul u v) w = -(koszulSign i j • B v (mul u w))

theorem isLeftMulSkew_def (B : LinearMap.BilinForm K A) (mul : A →ₗ[K] A →ₗ[K] A) :
    IsLeftMulSkew 𝒜 B mul =
      (∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
        B (mul u v) w = -(koszulSign i j • B v (mul u w))) := by rfl

@[simp] theorem isLeftMulSkew_iff {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A} :
    IsLeftMulSkew 𝒜 B mul ↔
      ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
        B (mul u v) w = -(koszulSign i j • B v (mul u w)) :=
  ⟨fun h _ _ _ _ hu hv w ↦ h hu hv w, fun h _ _ _ _ hu hv w ↦ h _ _ _ _ hu hv w⟩

/-- A pseudo-Euclidean Novikov superalgebra of parity `p` (Definition `\ref{My Nov}`):
`(A, 𝒜, B)` is a pseudo-Euclidean superspace of parity `p`, `(A, 𝒜, mul)` is a Novikov
superalgebra, and every left multiplication operator is `B`-antisymmetric. -/
def IsPseudoEuclideanNovikovSuper (p : ZMod 2) (B : LinearMap.BilinForm K A)
    (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  IsPseudoEuclideanSuperspace 𝒜 p B ∧ IsNovikovSuper 𝒜 mul ∧ IsLeftMulSkew 𝒜 B mul

theorem isPseudoEuclideanNovikovSuper_def (p : ZMod 2) (B : LinearMap.BilinForm K A)
    (mul : A →ₗ[K] A →ₗ[K] A) :
    IsPseudoEuclideanNovikovSuper 𝒜 p B mul =
      (IsPseudoEuclideanSuperspace 𝒜 p B ∧ IsNovikovSuper 𝒜 mul ∧ IsLeftMulSkew 𝒜 B mul) := by rfl

@[simp] theorem isPseudoEuclideanNovikovSuper_iff {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} :
    IsPseudoEuclideanNovikovSuper 𝒜 p B mul ↔
      IsPseudoEuclideanSuperspace 𝒜 p B ∧ IsNovikovSuper 𝒜 mul ∧ IsLeftMulSkew 𝒜 B mul := Iff.rfl

end Varieties

/-! ### Solvability and nilpotency series -/

section Series

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Derived series `A^0 = A`, `A^(n+1) = A^n • A^n`. -/
def derivedSeriesSuper (mul : A →ₗ[K] A →ₗ[K] A) : ℕ → Submodule K A
  | 0 => ⊤
  | n + 1 => mulSubmodule mul (derivedSeriesSuper mul n) (derivedSeriesSuper mul n)

@[simp] theorem derivedSeriesSuper_zero (mul : A →ₗ[K] A →ₗ[K] A) :
    derivedSeriesSuper mul 0 = ⊤ := by rfl

@[simp] theorem derivedSeriesSuper_succ (mul : A →ₗ[K] A →ₗ[K] A) (n : ℕ) :
    derivedSeriesSuper mul (n + 1) =
      mulSubmodule mul (derivedSeriesSuper mul n) (derivedSeriesSuper mul n) := by rfl

/-- Left lower series `A^(0) = A`, `A^(n+1) = A • A^(n)`. -/
def leftLowerSeries (mul : A →ₗ[K] A →ₗ[K] A) : ℕ → Submodule K A
  | 0 => ⊤
  | n + 1 => mulSubmodule mul ⊤ (leftLowerSeries mul n)

@[simp] theorem leftLowerSeries_zero (mul : A →ₗ[K] A →ₗ[K] A) :
    leftLowerSeries mul 0 = ⊤ := by rfl

@[simp] theorem leftLowerSeries_succ (mul : A →ₗ[K] A →ₗ[K] A) (n : ℕ) :
    leftLowerSeries mul (n + 1) = mulSubmodule mul ⊤ (leftLowerSeries mul n) := by rfl

/-- Right lower series `A^⟨0⟩ = A`, `A^⟨n+1⟩ = A^⟨n⟩ • A`. -/
def rightLowerSeries (mul : A →ₗ[K] A →ₗ[K] A) : ℕ → Submodule K A
  | 0 => ⊤
  | n + 1 => mulSubmodule mul (rightLowerSeries mul n) ⊤

@[simp] theorem rightLowerSeries_zero (mul : A →ₗ[K] A →ₗ[K] A) :
    rightLowerSeries mul 0 = ⊤ := by rfl

@[simp] theorem rightLowerSeries_succ (mul : A →ₗ[K] A →ₗ[K] A) (n : ℕ) :
    rightLowerSeries mul (n + 1) = mulSubmodule mul (rightLowerSeries mul n) ⊤ := by rfl

/-- Full nilpotent series `A_1 = A`, `A_n = ∑_{i=1}^{n-1} A_i • A_{n-i}` (for `n ≥ 2`). -/
def nilpotentSeries (mul : A →ₗ[K] A →ₗ[K] A) : ℕ → Submodule K A
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 =>
    ⨆ i : Fin (n + 1),
      mulSubmodule mul (nilpotentSeries mul (i.1 + 1)) (nilpotentSeries mul (n + 1 - i.1))

@[simp] theorem nilpotentSeries_one (mul : A →ₗ[K] A →ₗ[K] A) :
    nilpotentSeries mul 1 = ⊤ := by rw [nilpotentSeries]

@[simp] theorem nilpotentSeries_add_two (mul : A →ₗ[K] A →ₗ[K] A) (n : ℕ) :
    nilpotentSeries mul (n + 2) =
      ⨆ i : Fin (n + 1),
        mulSubmodule mul (nilpotentSeries mul (i.1 + 1)) (nilpotentSeries mul (n + 1 - i.1)) := by
  rw [nilpotentSeries]

/-- A superalgebra `(A, mul)` is solvable if `A^n = 0` for some `n : ℕ`. -/
def IsSolvableSuper (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  ∃ n : ℕ, derivedSeriesSuper mul n = ⊥

@[simp] theorem isSolvableSuper_iff {mul : A →ₗ[K] A →ₗ[K] A} :
    IsSolvableSuper mul ↔ ∃ n : ℕ, derivedSeriesSuper mul n = ⊥ := Iff.rfl

/-- A superalgebra `(A, mul)` is left nilpotent if `A^(n) = 0` for some `n : ℕ`. -/
def IsLeftNilpotentSuper (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  ∃ n : ℕ, leftLowerSeries mul n = ⊥

@[simp] theorem isLeftNilpotentSuper_iff {mul : A →ₗ[K] A →ₗ[K] A} :
    IsLeftNilpotentSuper mul ↔ ∃ n : ℕ, leftLowerSeries mul n = ⊥ := Iff.rfl

/-- A superalgebra `(A, mul)` is right nilpotent if `A^⟨n⟩ = 0` for some `n : ℕ`. -/
def IsRightNilpotentSuper (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  ∃ n : ℕ, rightLowerSeries mul n = ⊥

@[simp] theorem isRightNilpotentSuper_iff {mul : A →ₗ[K] A →ₗ[K] A} :
    IsRightNilpotentSuper mul ↔ ∃ n : ℕ, rightLowerSeries mul n = ⊥ := Iff.rfl

/-- A superalgebra `(A, mul)` is nilpotent if `A_n = 0` for some `n ≥ 1`. -/
def IsNilpotentSuper (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ nilpotentSeries mul n = ⊥

@[simp] theorem isNilpotentSuper_iff {mul : A →ₗ[K] A →ₗ[K] A} :
    IsNilpotentSuper mul ↔ ∃ n : ℕ, 1 ≤ n ∧ nilpotentSeries mul n = ⊥ := Iff.rfl

/-- Lower central series `C^0(L) = L`, `C^(n+1)(L) = [L, C^n(L)]` of a Lie superalgebra. -/
def lieLowerCentralSeries (ℒ : ZMod 2 → Submodule K A) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] : ℕ → Submodule K A
  | 0 => ⊤
  | n + 1 => mulSubmodule (LieSuperalgebra.bracket ℒ) ⊤ (lieLowerCentralSeries ℒ n)

@[simp] theorem lieLowerCentralSeries_zero (ℒ : ZMod 2 → Submodule K A) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] : lieLowerCentralSeries ℒ 0 = ⊤ := by rfl

@[simp] theorem lieLowerCentralSeries_succ (ℒ : ZMod 2 → Submodule K A) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] (n : ℕ) :
    lieLowerCentralSeries ℒ (n + 1) =
      mulSubmodule (LieSuperalgebra.bracket ℒ) ⊤ (lieLowerCentralSeries ℒ n) := by rfl

/-- A Lie superalgebra `(A, ℒ)` is nilpotent if its lower central series terminates at `⊥`. -/
def IsNilpotentLieSuper (ℒ : ZMod 2 → Submodule K A) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] : Prop :=
  ∃ n : ℕ, lieLowerCentralSeries ℒ n = ⊥

@[simp] theorem isNilpotentLieSuper_iff {ℒ : ZMod 2 → Submodule K A} [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] :
    IsNilpotentLieSuper ℒ ↔ ∃ n : ℕ, lieLowerCentralSeries ℒ n = ⊥ := Iff.rfl

/-- A Lie superalgebra `(A, ℒ)` is `2`-step solvable if `[[A, A], [A, A]] = 0`. -/
def IsTwoStepSolvableLieSuper (ℒ : ZMod 2 → Submodule K A) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] : Prop :=
  derivedSeriesSuper (LieSuperalgebra.bracket ℒ) 2 = ⊥

@[simp] theorem isTwoStepSolvableLieSuper_iff {ℒ : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] :
    IsTwoStepSolvableLieSuper ℒ ↔
      ∀ u v w z : A,
        LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ u v)
          (LieSuperalgebra.bracket ℒ w z) = 0 := by
  unfold IsTwoStepSolvableLieSuper
  rw [derivedSeriesSuper_succ, derivedSeriesSuper_succ, derivedSeriesSuper_zero,
    ← le_bot_iff, mulSubmodule_le_iff]
  constructor
  · intro h u v w z
    exact (Submodule.mem_bot K).mp
      (h _ (mul_mem_mulSubmodule (S := ⊤) (T := ⊤) trivial trivial)
        _ (mul_mem_mulSubmodule (S := ⊤) (T := ⊤) trivial trivial))
  · intro h x hx y hy
    rw [Submodule.mem_bot]
    change y ∈ LinearMap.ker (LieSuperalgebra.bracket ℒ x)
    have hker : mulSubmodule (LieSuperalgebra.bracket ℒ) ⊤ ⊤ ≤
        LinearMap.ker (LieSuperalgebra.bracket ℒ x) := by
      rw [mulSubmodule_le_iff]
      intro w _ z _
      change x ∈ LinearMap.ker ((LieSuperalgebra.bracket ℒ).flip (LieSuperalgebra.bracket ℒ w z))
      have hker' : mulSubmodule (LieSuperalgebra.bracket ℒ) ⊤ ⊤ ≤
          LinearMap.ker ((LieSuperalgebra.bracket ℒ).flip (LieSuperalgebra.bracket ℒ w z)) := by
        rw [mulSubmodule_le_iff]
        intro u _ v _
        exact h u v w z
      exact hker' hx
    exact hker hy

/-- A Lie superalgebra `(A, ℒ)` is `2`-step nilpotent if `[A, [A, A]] = 0`. -/
def IsTwoStepNilpotentLieSuper (ℒ : ZMod 2 → Submodule K A) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] : Prop :=
  lieLowerCentralSeries ℒ 2 = ⊥

@[simp] theorem isTwoStepNilpotentLieSuper_iff {ℒ : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] :
    IsTwoStepNilpotentLieSuper ℒ ↔
      ∀ u v w : A, LieSuperalgebra.bracket ℒ u (LieSuperalgebra.bracket ℒ v w) = 0 := by
  unfold IsTwoStepNilpotentLieSuper
  rw [lieLowerCentralSeries_succ, lieLowerCentralSeries_succ, lieLowerCentralSeries_zero,
    ← le_bot_iff, mulSubmodule_le_iff]
  constructor
  · intro h u v w
    exact (Submodule.mem_bot K).mp
      (h u trivial _ (mul_mem_mulSubmodule (S := ⊤) (T := ⊤) trivial trivial))
  · intro h u _ y hy
    rw [Submodule.mem_bot]
    change y ∈ LinearMap.ker (LieSuperalgebra.bracket ℒ u)
    have hker : mulSubmodule (LieSuperalgebra.bracket ℒ) ⊤ ⊤ ≤
        LinearMap.ker (LieSuperalgebra.bracket ℒ u) := by
      rw [mulSubmodule_le_iff]
      intro v _ w _
      exact h u v w
    exact hker hy

end Series

/-! ### Isomorphisms of pseudo-Euclidean superalgebras -/

section PseudoEuclideanIso

variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

/-- An isomorphism of pseudo-Euclidean superalgebras `(A, 𝒜, mulA, formA) ≃ (B, ℬ, mulB, formB)`:
an even linear equivalence preserving both the bilinear product and the bilinear form. -/
structure PseudoEuclideanIso (𝒜 : ZMod 2 → Submodule K A) (ℬ : ZMod 2 → Submodule K B)
    (mulA : A →ₗ[K] A →ₗ[K] A) (mulB : B →ₗ[K] B →ₗ[K] B)
    (formA : LinearMap.BilinForm K A) (formB : LinearMap.BilinForm K B) where
  /-- Underlying `K`-linear equivalence `A ≃ₗ[K] B`. -/
  toLinearEquiv : A ≃ₗ[K] B
  /-- Preservation of the `ZMod 2`-grading: `e(𝒜 i) ⊆ ℬ i`. -/
  map_mem_grading : ∀ ⦃i : ZMod 2⦄ ⦃x : A⦄, x ∈ 𝒜 i → toLinearEquiv x ∈ ℬ i
  /-- Preservation of the `ZMod 2`-grading by the inverse: `e⁻¹(ℬ i) ⊆ 𝒜 i`. -/
  symm_map_mem_grading : ∀ ⦃i : ZMod 2⦄ ⦃y : B⦄, y ∈ ℬ i → toLinearEquiv.symm y ∈ 𝒜 i
  /-- Preservation of the superalgebra product. -/
  map_mul : ∀ x y : A, toLinearEquiv (mulA x y) = mulB (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of the bilinear form (isometry). -/
  map_form : ∀ x y : A, formB (toLinearEquiv x) (toLinearEquiv y) = formA x y

/-- Reflexivity of `PseudoEuclideanIso`. -/
def PseudoEuclideanIso.refl (𝒜 : ZMod 2 → Submodule K A) (mulA : A →ₗ[K] A →ₗ[K] A)
    (formA : LinearMap.BilinForm K A) : PseudoEuclideanIso 𝒜 𝒜 mulA mulA formA formA where
  toLinearEquiv := LinearEquiv.refl K A
  map_mem_grading _ _ hx := hx
  symm_map_mem_grading _ _ hx := hx
  map_mul _ _ := rfl
  map_form _ _ := rfl

/-- Symmetry of `PseudoEuclideanIso`. -/
def PseudoEuclideanIso.symm {𝒜 : ZMod 2 → Submodule K A} {ℬ : ZMod 2 → Submodule K B}
    {mulA : A →ₗ[K] A →ₗ[K] A} {mulB : B →ₗ[K] B →ₗ[K] B}
    {formA : LinearMap.BilinForm K A} {formB : LinearMap.BilinForm K B}
    (e : PseudoEuclideanIso 𝒜 ℬ mulA mulB formA formB) :
    PseudoEuclideanIso ℬ 𝒜 mulB mulA formB formA where
  toLinearEquiv := e.toLinearEquiv.symm
  map_mem_grading _ _ hy := e.symm_map_mem_grading hy
  symm_map_mem_grading _ _ hx := e.map_mem_grading hx
  map_mul x y := by
    apply e.toLinearEquiv.injective
    rw [e.toLinearEquiv.apply_symm_apply, e.map_mul,
      e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply]
  map_form x y := by
    have h := e.map_form (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)
    rw [e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply] at h
    exact h.symm

/-- Transitivity of `PseudoEuclideanIso`. -/
def PseudoEuclideanIso.trans {C : Type*} [AddCommGroup C] [Module K C]
    {𝒜 : ZMod 2 → Submodule K A} {ℬ : ZMod 2 → Submodule K B} {𝒞 : ZMod 2 → Submodule K C}
    {mulA : A →ₗ[K] A →ₗ[K] A} {mulB : B →ₗ[K] B →ₗ[K] B} {mulC : C →ₗ[K] C →ₗ[K] C}
    {formA : LinearMap.BilinForm K A} {formB : LinearMap.BilinForm K B}
    {formC : LinearMap.BilinForm K C}
    (e₁ : PseudoEuclideanIso 𝒜 ℬ mulA mulB formA formB)
    (e₂ : PseudoEuclideanIso ℬ 𝒞 mulB mulC formB formC) :
    PseudoEuclideanIso 𝒜 𝒞 mulA mulC formA formC where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mem_grading _ _ hx := e₂.map_mem_grading (e₁.map_mem_grading hx)
  symm_map_mem_grading _ _ hz := e₁.symm_map_mem_grading (e₂.symm_map_mem_grading hz)
  map_mul x y := by
    change e₂.toLinearEquiv (e₁.toLinearEquiv (mulA x y)) = _
    rw [e₁.map_mul, e₂.map_mul]; rfl
  map_form x y := by
    change formC (e₂.toLinearEquiv (e₁.toLinearEquiv x)) (e₂.toLinearEquiv (e₁.toLinearEquiv y)) = _
    rw [e₂.map_form, e₁.map_form]

end PseudoEuclideanIso

end Papers.arxiv_2605_20775
