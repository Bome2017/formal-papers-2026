module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2603_26368.Presentations
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Borel Subgroup Module and Interval Functor Setup

Module-theoretic and functor-category setup for the Borel subgroup `B_n(𝔽_q)` of invertible
upper-triangular matrices over a field `𝔽_q` under standard Lean axioms:
1. `LowerTriangularRing Fq n` and `UpperTriangularRing Fq n`: subrings of lower- and
   upper-triangular `n × n` matrices, paired with `TauCeti.upperTriangularGroup (Fin n) Fq`
   (the Borel subgroup `B_n(𝔽_q) ≤ GL_n(𝔽_q)`).
2. `borelColMod Fq n j` (`M_j = R e_{jj}`): indecomposable projective column modules over
   `LowerTriangularRing Fq n`, standard generators `borelColGen`, standard morphisms `borelColHom`
   (`f_{ij}` for `j ≤ i`), vanishing of `Hom_R(M_i, M_j)` for `i < j`, endomorphism ring
   isomorphisms `End_R(M_j) ≃+* Fq`, pairwise non-isomorphism, left `R`-module isomorphism
   `M ≅ R` (`borelModLinearEquivRing`), endomorphism ring isomorphisms `End_R(M) ≃+*
   UpperTriangularRing Fq n ≃+* Rᵐᵒᵖ`, and automorphism group isomorphism `borelAutMulEquiv :
   Aut_R(M) ≃* TauCeti.upperTriangularGroup (Fin n) Fq`.
3. `BorelFunctorCat Fq n`, `borelSingle`, `borelSingleScaledHom`, `borelSingleHom`,
   `borelSingleHomEquiv`, `borelScalarEnd`, `bιCoord`, `bπCoord`, and `borelCoordScalar`:
   representable coordinate inclusions/projections and scalar matrix coefficients in
   `BorelAddSpan Fq n` for downstream interval functors.

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 691–705).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject

universe u

/-! ### 1. Lower-triangular matrix ring, Borel subgroup, and column modules -/

section LowerTriangularAndBorel

/-- Subring `R ⊆ M_n(Fq)` of lower-triangular `n × n` matrices (`A i j = 0` for `i < j`). -/
def LowerTriangularRing (Fq : Type u) [Field Fq] (n : ℕ) :
    Subring (Matrix (Fin n) (Fin n) Fq) where
  carrier := {A | ∀ i j : Fin n, i < j → A i j = 0}
  mul_mem' {A B} hA hB i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i < k
    · rw [hA i k hik, zero_mul]
    · rw [hB k j (lt_of_le_of_lt (not_lt.mp hik) hij), mul_zero]
  one_mem' _ _ hij := Matrix.one_apply_ne (ne_of_lt hij)
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' _ _ _ := rfl
  neg_mem' {A} hA i j hij := by simp [hA i j hij]

@[simp, grind =] theorem mem_lowerTriangularRing_iff {Fq : Type u} [Field Fq] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) Fq} :
    A ∈ LowerTriangularRing Fq n ↔ ∀ i j : Fin n, i < j → A i j = 0 := Iff.rfl

instance instFiniteLowerTriangularRing (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) :
    Finite (LowerTriangularRing Fq n) := Subtype.finite

/-- Subring of upper-triangular `n × n` matrices (`U i j = 0` for `j < i`). -/
def UpperTriangularRing (Fq : Type u) [Field Fq] (n : ℕ) :
    Subring (Matrix (Fin n) (Fin n) Fq) where
  carrier := {U | ∀ i j : Fin n, j < i → U i j = 0}
  mul_mem' {U V} hU hV i j hji := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k < i
    · rw [hU i k hki, zero_mul]
    · rw [hV k j (lt_of_lt_of_le hji (not_lt.mp hki)), mul_zero]
  one_mem' _ _ hji := Matrix.one_apply_ne (ne_of_gt hji)
  add_mem' {U V} hU hV i j hji := by simp [hU i j hji, hV i j hji]
  zero_mem' _ _ _ := rfl
  neg_mem' {U} hU i j hji := by simp [hU i j hji]

@[simp, grind =] theorem mem_upperTriangularRing_iff {Fq : Type u} [Field Fq] {n : ℕ}
    {U : Matrix (Fin n) (Fin n) Fq} :
    U ∈ UpperTriangularRing Fq n ↔ ∀ i j : Fin n, j < i → U i j = 0 := Iff.rfl

/-- Transpose ring isomorphism `UpperTriangularRing Fq n ≃+* (LowerTriangularRing Fq n)ᵐᵒᵖ`. -/
def upperTriangularRingEquivOp (Fq : Type u) [Field Fq] (n : ℕ) :
    UpperTriangularRing Fq n ≃+* (LowerTriangularRing Fq n)ᵐᵒᵖ where
  toFun U := MulOpposite.op ⟨U.1.transpose, fun i j hij ↦ U.2 j i hij⟩
  invFun A := ⟨A.unop.1.transpose, fun i j hji ↦ A.unop.2 j i hji⟩
  left_inv _ := Subtype.ext (Matrix.transpose_transpose _)
  right_inv _ := MulOpposite.unop_injective (Subtype.ext (Matrix.transpose_transpose _))
  map_mul' U V := MulOpposite.unop_injective (Subtype.ext (Matrix.transpose_mul U.1 V.1))
  map_add' U V := MulOpposite.unop_injective (Subtype.ext (Matrix.transpose_add U.1 V.1))


/-! ### 1b. Projective column modules `borelColMod Fq n j` (`M_j = R e_{jj}`) -/

/-- Underlying carrier of the `j`-th projective column module
`M_j = R e_{jj} = {v : Fin n → Fq | ∀ i < j, v i = 0}`. -/
structure BorelCol (Fq : Type u) [Field Fq] (n : ℕ) (j : Fin n) : Type u where
  /-- Column vector entries in `Fin n → Fq`. -/
  vec : Fin n → Fq
  /-- Entries strictly above row `j` vanish. -/
  eq_zero_of_lt : ∀ i : Fin n, i < j → vec i = 0

@[ext] theorem BorelCol.ext {Fq : Type u} [Field Fq] {n : ℕ} {j : Fin n}
    {v w : BorelCol Fq n j} (h : v.vec = w.vec) : v = w := by
  cases v; cases w; cases h; rfl

instance instAddCommGroupBorelCol (Fq : Type u) [Field Fq] (n : ℕ) (j : Fin n) :
    AddCommGroup (BorelCol Fq n j) where
  zero := ⟨0, fun _ _ ↦ rfl⟩
  add v w := ⟨v.vec + w.vec, fun i hi ↦ by simp [v.eq_zero_of_lt i hi, w.eq_zero_of_lt i hi]⟩
  neg v := ⟨-v.vec, fun i hi ↦ by simp [v.eq_zero_of_lt i hi]⟩
  sub v w := ⟨v.vec - w.vec, fun i hi ↦ by simp [v.eq_zero_of_lt i hi, w.eq_zero_of_lt i hi]⟩
  nsmul m v := ⟨m • v.vec, fun i hi ↦ by simp [v.eq_zero_of_lt i hi]⟩
  zsmul m v := ⟨m • v.vec, fun i hi ↦ by simp [v.eq_zero_of_lt i hi]⟩
  add_assoc _ _ _ := BorelCol.ext (add_assoc _ _ _)
  zero_add _ := BorelCol.ext (zero_add _)
  add_zero _ := BorelCol.ext (add_zero _)
  neg_add_cancel _ := BorelCol.ext (neg_add_cancel _)
  add_comm _ _ := BorelCol.ext (add_comm _ _)
  sub_eq_add_neg _ _ := BorelCol.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := BorelCol.ext (zero_smul ℕ _)
  nsmul_succ _ _ := BorelCol.ext (succ_nsmul _ _)
  zsmul_zero' _ := BorelCol.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := BorelCol.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := BorelCol.ext (SubNegMonoid.zsmul_neg' _ _)

@[simp, grind =] theorem BorelCol.zero_vec {Fq : Type u} [Field Fq] {n : ℕ} {j : Fin n} :
    (0 : BorelCol Fq n j).vec = 0 := by rfl
@[simp, grind =] theorem BorelCol.add_vec {Fq : Type u} [Field Fq] {n : ℕ} {j : Fin n}
    (v w : BorelCol Fq n j) : (v + w).vec = v.vec + w.vec := by rfl
@[simp, grind =] theorem BorelCol.neg_vec {Fq : Type u} [Field Fq] {n : ℕ} {j : Fin n}
    (v : BorelCol Fq n j) : (-v).vec = -v.vec := by rfl
@[simp, grind =] theorem BorelCol.sub_vec {Fq : Type u} [Field Fq] {n : ℕ} {j : Fin n}
    (v w : BorelCol Fq n j) : (v - w).vec = v.vec - w.vec := by rfl

instance instModuleLowerTriangularBorelCol (Fq : Type u) [Field Fq] (n : ℕ) (j : Fin n) :
    Module (LowerTriangularRing Fq n) (BorelCol Fq n j) where
  smul A v :=
    ⟨A.1.mulVec v.vec, fun i hij ↦ by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i < k
      · rw [A.2 i k hik, zero_mul]
      · rw [v.eq_zero_of_lt k (lt_of_le_of_lt (not_lt.mp hik) hij), mul_zero]⟩
  one_smul v := BorelCol.ext (Matrix.one_mulVec v.vec)
  mul_smul A B v := BorelCol.ext (Matrix.mulVec_mulVec v.vec A.1 B.1).symm
  smul_zero A := BorelCol.ext (Matrix.mulVec_zero A.1)
  smul_add A v w := BorelCol.ext (Matrix.mulVec_add A.1 v.vec w.vec)
  add_smul A B v := BorelCol.ext (Matrix.add_mulVec A.1 B.1 v.vec)
  zero_smul v := BorelCol.ext (Matrix.zero_mulVec v.vec)

@[simp, grind =] theorem BorelCol.smul_vec {Fq : Type u} [Field Fq] {n : ℕ} {j : Fin n}
    (A : LowerTriangularRing Fq n) (v : BorelCol Fq n j) :
    (A • v).vec = A.1.mulVec v.vec := by rfl

instance instFiniteBorelCol (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) (j : Fin n) :
    Finite (BorelCol Fq n j) :=
  Finite.of_injective BorelCol.vec fun _ _ h ↦ BorelCol.ext h

/-- The `j`-th indecomposable projective column module `M_j = R e_{jj}` in
`ModuleCat (LowerTriangularRing Fq n)`. -/
abbrev borelColMod (Fq : Type u) [Field Fq] (n : ℕ) (j : Fin n) :
    ModuleCat.{u} (LowerTriangularRing Fq n) :=
  ModuleCat.of (LowerTriangularRing Fq n) (BorelCol Fq n j)

instance instFiniteBorelColMod (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) (j : Fin n) :
    Finite (borelColMod Fq n j) :=
  inferInstanceAs (Finite (BorelCol Fq n j))

/-- Canonical generator `e_{jj}` of `borelColMod Fq n j` (`1` in row `j`, `0` elsewhere). -/
def borelColGen (Fq : Type u) [Field Fq] (n : ℕ) (j : Fin n) : borelColMod Fq n j :=
  ⟨Pi.single j 1, fun _ hij ↦ Pi.single_eq_of_ne (ne_of_lt hij) 1⟩

@[simp, grind =] theorem borelColGen_vec (Fq : Type u) [Field Fq] (n : ℕ) (j : Fin n) :
    (borelColGen Fq n j).vec = Pi.single j 1 := by rfl

/-- Matrix in `LowerTriangularRing Fq n` placing `v : BorelCol Fq n j` in column `j` and `0`
elsewhere, witnessing `v = borelColMat v • borelColGen Fq n j`. -/
private def borelColMat {Fq : Type u} [Field Fq] {n : ℕ} {j : Fin n}
    (v : BorelCol Fq n j) : LowerTriangularRing Fq n :=
  ⟨Matrix.of fun r s ↦ if s = j then v.vec r else 0, fun r s hrs ↦ by
    simp only [Matrix.of_apply]
    split_ifs with hs
    · subst hs; exact v.eq_zero_of_lt r hrs
    · rfl⟩

private lemma borelColMat_smul_gen {Fq : Type u} [Field Fq] {n : ℕ} {j : Fin n}
    (v : borelColMod Fq n j) :
    borelColMat v • borelColGen Fq n j = v := by
  ext r; simp [borelColMat, Matrix.mulVec, dotProduct]

/-- Diagonal matrix unit `e_{ii} ∈ LowerTriangularRing Fq n`. -/
private def borelDiagUnit (Fq : Type u) [Field Fq] (n : ℕ) (i : Fin n) :
    LowerTriangularRing Fq n :=
  ⟨Matrix.of fun r s ↦ if r = i ∧ s = i then 1 else 0, fun r s hrs ↦ by
    simp only [Matrix.of_apply, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd hrs (lt_irrefl _)⟩

private lemma borelDiagUnit_smul_gen (Fq : Type u) [Field Fq] (n : ℕ) (i : Fin n) :
    borelDiagUnit Fq n i • borelColGen Fq n i = borelColGen Fq n i := by
  ext r; simp only [BorelCol.smul_vec, borelDiagUnit, borelColGen_vec, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hri : r = i
    · subst hri; simp
    · simp [hri]
  · intro s _ hsi; simp [hsi]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hom_gen_vec_eq_zero_of_ne {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n}
    (φ : borelColMod Fq n i ⟶ borelColMod Fq n j) {r : Fin n} (hri : r ≠ i) :
    (φ.hom (borelColGen Fq n i)).vec r = 0 := by
  have h1 : φ.hom (borelColGen Fq n i) = borelDiagUnit Fq n i • φ.hom (borelColGen Fq n i) := by
    rw [← map_smul, borelDiagUnit_smul_gen]
  have h2 := congrFun (congrArg BorelCol.vec h1) r
  simpa [borelDiagUnit, Matrix.mulVec, dotProduct, hri] using h2

private lemma borelColMod_hom_ext_gen {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n}
    {φ ψ : borelColMod Fq n i ⟶ borelColMod Fq n j}
    (h : φ.hom (borelColGen Fq n i) = ψ.hom (borelColGen Fq n i)) : φ = ψ := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
  rw [← borelColMat_smul_gen v, map_smul, map_smul, h]

/-- When `i < j`, `Hom_R(M_i, M_j) = 0`. -/
theorem borelColHom_subsingleton_of_lt (Fq : Type u) [Field Fq] (n : ℕ) {i j : Fin n}
    (hij : i < j) : Subsingleton (borelColMod Fq n i ⟶ borelColMod Fq n j) :=
  ⟨fun φ ψ ↦ borelColMod_hom_ext_gen <| BorelCol.ext <| funext fun r ↦ by
    by_cases hri : r = i
    · subst hri
      rw [(φ.hom _).eq_zero_of_lt r hij, (ψ.hom _).eq_zero_of_lt r hij]
    · rw [hom_gen_vec_eq_zero_of_ne φ hri, hom_gen_vec_eq_zero_of_ne ψ hri]⟩

theorem borelColHom_eq_zero_of_lt {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n} (hij : i < j)
    (φ : borelColMod Fq n i ⟶ borelColMod Fq n j) : φ = 0 :=
  @Subsingleton.elim _ (borelColHom_subsingleton_of_lt Fq n hij) φ 0

/-- Scaled standard morphism `c • f_{ij} : M_i ⟶ M_j` for `j ≤ i` (`hji : j ≤ i`) and `c : Fq`. -/
def borelColScaledHom (Fq : Type u) [Field Fq] (n : ℕ) {i j : Fin n} (hji : j ≤ i) (c : Fq) :
    borelColMod Fq n i ⟶ borelColMod Fq n j :=
  ModuleCat.ofHom
    { toFun := fun v ↦ ⟨c • v.vec, fun r hr ↦ by
        simp [v.eq_zero_of_lt r (lt_of_lt_of_le hr hji)]⟩
      map_add' := fun v w ↦ BorelCol.ext (smul_add c v.vec w.vec)
      map_smul' := fun A v ↦ BorelCol.ext (Matrix.mulVec_smul A.1 c v.vec).symm }

@[simp, grind =] theorem borelColScaledHom_vec {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n}
    (hji : j ≤ i) (c : Fq) (v : BorelCol Fq n i) :
    ((borelColScaledHom Fq n hji c).hom v).vec = c • v.vec := by rfl

@[simp] theorem borelColScaledHom_zero {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n}
    (hji : j ≤ i) : borelColScaledHom Fq n hji 0 = 0 := by
  apply ModuleCat.hom_ext; ext v r
  change (0 : Fq) * v.vec r = 0
  simp

/-- Standard basis morphism `f_{ij} : M_i ⟶ M_j` (`e_{ki} ↦ e_{kj}`) for `j ≤ i`. -/
def borelColHom (Fq : Type u) [Field Fq] (n : ℕ) {i j : Fin n} (hji : j ≤ i) :
    borelColMod Fq n i ⟶ borelColMod Fq n j :=
  borelColScaledHom Fq n hji 1

@[simp, grind =] theorem borelColHom_vec {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n}
    (hji : j ≤ i) (v : BorelCol Fq n i) :
    ((borelColHom Fq n hji).hom v).vec = v.vec := by
  rw [borelColHom, borelColScaledHom_vec, one_smul]

@[simp] theorem borelColHom_refl (Fq : Type u) [Field Fq] (n : ℕ) (i : Fin n) :
    borelColHom Fq n (le_refl i) = 𝟙 (borelColMod Fq n i) := by
  apply ModuleCat.hom_ext; ext v r
  exact congrFun (borelColHom_vec (le_refl i) v) r

@[simp] theorem borelColScaledHom_comp {Fq : Type u} [Field Fq] {n : ℕ} {i j k : Fin n}
    (hji : j ≤ i) (hkj : k ≤ j) (c₁ c₂ : Fq) :
    borelColScaledHom Fq n hji c₁ ≫ borelColScaledHom Fq n hkj c₂ =
      borelColScaledHom Fq n (hkj.trans hji) (c₁ * c₂) := by
  apply ModuleCat.hom_ext; ext v r
  change c₂ * (c₁ * v.vec r) = (c₁ * c₂) * v.vec r
  ring

@[simp] theorem borelColHom_comp {Fq : Type u} [Field Fq] {n : ℕ} {i j k : Fin n}
    (hji : j ≤ i) (hkj : k ≤ j) :
    borelColHom Fq n hji ≫ borelColHom Fq n hkj = borelColHom Fq n (hkj.trans hji) := by
  simp [borelColHom]

/-- Additive isomorphism `Fq ≃+ (borelColMod Fq n i ⟶ borelColMod Fq n j)` when `j ≤ i`. -/
def borelColHomEquiv (Fq : Type u) [Field Fq] (n : ℕ) {i j : Fin n} (hji : j ≤ i) :
    Fq ≃+ (borelColMod Fq n i ⟶ borelColMod Fq n j) where
  toFun := borelColScaledHom Fq n hji
  invFun φ := (φ.hom (borelColGen Fq n i)).vec i
  left_inv c := by dsimp only; rw [borelColScaledHom_vec]; simp
  right_inv φ := borelColMod_hom_ext_gen <| BorelCol.ext <| funext fun r ↦ by
    rw [borelColScaledHom_vec]
    by_cases hri : r = i
    · subst hri; simp
    · simp [Pi.single_eq_of_ne hri, hom_gen_vec_eq_zero_of_ne φ hri]
  map_add' c₁ c₂ := by
    apply ModuleCat.hom_ext; ext v r
    change (c₁ + c₂) * v.vec r = c₁ * v.vec r + c₂ * v.vec r
    ring

@[simp, grind =] theorem borelColHomEquiv_apply {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n}
    (hji : j ≤ i) (c : Fq) :
    borelColHomEquiv Fq n hji c = borelColScaledHom Fq n hji c := by rfl

@[simp, grind =] theorem borelColHomEquiv_symm_apply {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n}
    (hji : j ≤ i) (φ : borelColMod Fq n i ⟶ borelColMod Fq n j) :
    (borelColHomEquiv Fq n hji).symm φ = (φ.hom (borelColGen Fq n i)).vec i := by rfl

/-- Endomorphism ring isomorphism `End (borelColMod Fq n j) ≃+* Fq`. -/
def borelColEndRingEquiv (Fq : Type u) [Field Fq] (n : ℕ) (j : Fin n) :
    End (borelColMod Fq n j) ≃+* Fq where
  toFun φ := (borelColHomEquiv Fq n (le_refl j)).symm φ.asHom
  invFun c := End.of (borelColHomEquiv Fq n (le_refl j) c)
  left_inv φ := End.ext ((borelColHomEquiv Fq n (le_refl j)).apply_symm_apply φ.asHom)
  right_inv c := (borelColHomEquiv Fq n (le_refl j)).symm_apply_apply c
  map_mul' φ₁ φ₂ := by
    obtain ⟨c₁, hc₁⟩ := (borelColHomEquiv Fq n (le_refl j)).surjective φ₁.asHom
    obtain ⟨c₂, hc₂⟩ := (borelColHomEquiv Fq n (le_refl j)).surjective φ₂.asHom
    change (borelColHomEquiv Fq n (le_refl j)).symm (φ₂.asHom ≫ φ₁.asHom) = _
    rw [← hc₁, ← hc₂, borelColHomEquiv_apply, borelColHomEquiv_apply, borelColScaledHom_comp]
    simp [← borelColHomEquiv_apply, mul_comm]
  map_add' φ₁ φ₂ := (borelColHomEquiv Fq n (le_refl j)).symm.map_add φ₁.asHom φ₂.asHom

/-- Every projective column module `borelColMod Fq n j` is indecomposable. -/
theorem borelColMod_indecomposable (Fq : Type u) [Field Fq] (n : ℕ) (j : Fin n) :
    Indecomposable (borelColMod Fq n j) := by
  have : IsLocalRing (End (borelColMod Fq n j)) :=
    (borelColEndRingEquiv Fq n j).symm.isLocalRing
  exact TauCeti.indecomposable_of_isLocalRing_end

/-- Distinct projective column modules `borelColMod Fq n i` and `borelColMod Fq n j` are
non-isomorphic. -/
theorem borelColMod_nonIso (Fq : Type u) [Field Fq] (n : ℕ) :
    Pairwise fun i j : Fin n ↦ IsEmpty (borelColMod Fq n i ≅ borelColMod Fq n j) := by
  have aux : ∀ {a b : Fin n}, a < b → IsEmpty (borelColMod Fq n a ≅ borelColMod Fq n b) :=
    fun {a b} hab ↦ ⟨fun e ↦ by
      have h0 : e.hom = 0 := borelColHom_eq_zero_of_lt hab e.hom
      have hid : 𝟙 (borelColMod Fq n a) = 0 := by rw [← e.hom_inv_id, h0, zero_comp]
      have h10 : (1 : Fq) = 0 := by
        simpa using congrArg (fun φ : borelColMod Fq n a ⟶ borelColMod Fq n a ↦
          (φ.hom (borelColGen Fq n a)).vec a) hid
      exact one_ne_zero h10⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact aux hlt
  · exact ⟨fun e ↦ (aux hgt).false e.symm⟩

/-! ### 1c. `M ≅ R` and `Aut_R(M) ≃* TauCeti.upperTriangularGroup (Fin n) Fq` -/

/-- Additive span `𝒞 = ⟨M_1, ..., M_n⟩` of the Borel column modules. -/
abbrev BorelAddSpan (Fq : Type u) [Field Fq] (n : ℕ) : Type u :=
  AddSpan (borelColMod Fq n)

/-- Single-summand object `M_k` inside `BorelAddSpan Fq n`. -/
noncomputable abbrev borelSingle (Fq : Type u) [Field Fq] (n : ℕ) (k : Fin n) :
    BorelAddSpan Fq n :=
  singleObj (borelColMod Fq n) k

/-- Basic generator `M = ⨁_{j=1}^n M_j` inside `BorelAddSpan Fq n`. -/
abbrev borelMod (Fq : Type u) [Field Fq] (n : ℕ) : BorelAddSpan Fq n :=
  basicGen (borelColMod Fq n)

/-- Left `R`-module isomorphism `objMod (borelMod Fq n) ≃ₗ[R] LowerTriangularRing Fq n` (`M ≅ R`),
identifying the `j`-th summand `M_j` with the `j`-th column of `R`. -/
def borelModLinearEquivRing (Fq : Type u) [Field Fq] (n : ℕ) :
    objMod (borelColMod Fq n) (borelMod Fq n) ≃ₗ[LowerTriangularRing Fq n]
      LowerTriangularRing Fq n where
  toFun m :=
    ⟨Matrix.of fun i j ↦ (m j ⟨0, by simp⟩).vec i,
      fun i j hij ↦ (m j ⟨0, by simp⟩).eq_zero_of_lt i hij⟩
  invFun A j _ := ⟨fun i ↦ A.1 i j, fun i hij ↦ A.2 i j hij⟩
  left_inv m := funext fun j ↦ funext fun k ↦ by
    have hk : k = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using k.2))
    subst hk; rfl
  right_inv A := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
  map_add' _ _ := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
  map_smul' C m := Subtype.ext (Matrix.ext fun i j ↦ by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct])

theorem borelSingleHom_subsingleton_of_lt {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n}
    (hij : i < j) : Subsingleton (borelSingle Fq n i ⟶ borelSingle Fq n j) :=
  (singleHomAddEquiv (borelColMod Fq n) i j).toEquiv.subsingleton_congr.mpr
    (borelColHom_subsingleton_of_lt Fq n hij)

private lemma ιBasic_πBasic_of_ne {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ιBasic (borelColMod Fq n) i ≫ πBasic (borelColMod Fq n) j = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact @Subsingleton.elim _ (borelSingleHom_subsingleton_of_lt hlt) _ 0
  · suffices ∀ (d : ℕ) (a b : Fin n), b < a → a.1 - b.1 = d →
        ιBasic (borelColMod Fq n) a ≫ πBasic (borelColMod Fq n) b = 0 from
      this (i.1 - j.1) i j hgt rfl
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a b hba hd
      let x := ιBasic (borelColMod Fq n) a ≫ πBasic (borelColMod Fq n) b
      have hsum : x = ∑ m : Fin n,
          (ιBasic (borelColMod Fq n) a ≫ πBasic (borelColMod Fq n) m) ≫
            (ιBasic (borelColMod Fq n) m ≫ πBasic (borelColMod Fq n) b) := by
        calc x = ιBasic _ a ≫ 𝟙 (borelMod Fq n) ≫ πBasic _ b := by simp [x]
          _ = ιBasic _ a ≫ (∑ m : Fin n, πBasic _ m ≫ ιBasic _ m) ≫ πBasic _ b := by
              rw [← id_basicGen_eq_sum (borelColMod Fq n)]
          _ = _ := by
              rw [Preadditive.sum_comp, Preadditive.comp_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by simp [Category.assoc]
      have hpair : ∑ m : Fin n,
          (ιBasic (borelColMod Fq n) a ≫ πBasic (borelColMod Fq n) m) ≫
            (ιBasic (borelColMod Fq n) m ≫ πBasic (borelColMod Fq n) b) = x + x := by
        classical
        rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _) (fun m _ hm ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          rcases lt_or_gt_of_ne hm.1 with hma | ham
          · rcases lt_or_gt_of_ne hm.2 with hmb | hbm
            · rw [@Subsingleton.elim _ (borelSingleHom_subsingleton_of_lt hmb)
                (ιBasic _ m ≫ πBasic _ b) 0, comp_zero]
            · rw [ih (m.1 - b.1) (by omega) m b hbm rfl, comp_zero]
          · rw [@Subsingleton.elim _ (borelSingleHom_subsingleton_of_lt ham)
              (ιBasic _ a ≫ πBasic _ m) 0, zero_comp])]
        rw [Finset.sum_pair (ne_of_gt hba)]
        simp [x]
      have hcancel : x + x = x + 0 := by rw [add_zero]; exact (hsum.trans hpair).symm
      exact add_left_cancel hcancel

/-- Upper-triangular matrix attached to `φ : borelMod Fq n ⟶ borelMod Fq n`, with `(k, j)` entry
given by the `Fq`-scalar of `ιBasic j ≫ φ ≫ πBasic k : M_j ⟶ M_k`. -/
noncomputable def borelEndMatrix (Fq : Type u) [Field Fq] (n : ℕ)
    (φ : borelMod Fq n ⟶ borelMod Fq n) : Matrix (Fin n) (Fin n) Fq :=
  Matrix.of fun k j ↦
    ((singleHomAddEquiv (borelColMod Fq n) j k
      (ιBasic (borelColMod Fq n) j ≫ φ ≫ πBasic (borelColMod Fq n) k)).hom
      (borelColGen Fq n j)).vec j

theorem borelEndMatrix_mem_upperTriangular {Fq : Type u} [Field Fq] {n : ℕ}
    (φ : borelMod Fq n ⟶ borelMod Fq n) :
    borelEndMatrix Fq n φ ∈ UpperTriangularRing Fq n :=
  fun k j hjk ↦ ((singleHomAddEquiv (borelColMod Fq n) j k
    (ιBasic (borelColMod Fq n) j ≫ φ ≫ πBasic (borelColMod Fq n) k)).hom
    (borelColGen Fq n j)).eq_zero_of_lt j hjk

/-- Endomorphism of `borelMod Fq n` built from `U : UpperTriangularRing Fq n`. -/
noncomputable def borelEndOfUpper (Fq : Type u) [Field Fq] (n : ℕ)
    (U : UpperTriangularRing Fq n) : borelMod Fq n ⟶ borelMod Fq n :=
  ∑ j : Fin n, ∑ k : {k : Fin n // k ≤ j},
    πBasic (borelColMod Fq n) j ≫
      (singleHomAddEquiv (borelColMod Fq n) j k.1).symm
        (borelColScaledHom Fq n k.2 (U.1 k.1 j)) ≫
      ιBasic (borelColMod Fq n) k.1

private lemma borelMod_end_ext {Fq : Type u} [Field Fq] {n : ℕ}
    {φ ψ : borelMod Fq n ⟶ borelMod Fq n}
    (h : ∀ j k : Fin n,
      ιBasic (borelColMod Fq n) j ≫ φ ≫ πBasic (borelColMod Fq n) k =
      ιBasic (borelColMod Fq n) j ≫ ψ ≫ πBasic (borelColMod Fq n) k) : φ = ψ := by
  have expand : ∀ η : borelMod Fq n ⟶ borelMod Fq n,
      η = ∑ j : Fin n, ∑ k : Fin n,
        πBasic (borelColMod Fq n) j ≫
          (ιBasic (borelColMod Fq n) j ≫ η ≫ πBasic (borelColMod Fq n) k) ≫
          ιBasic (borelColMod Fq n) k := fun η ↦ by
    calc η = (∑ j : Fin n, πBasic _ j ≫ ιBasic _ j) ≫
            (η ≫ ∑ k : Fin n, πBasic _ k ≫ ιBasic _ k) := by
          rw [← id_basicGen_eq_sum (borelColMod Fq n)]; simp
      _ = _ := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Preadditive.comp_sum, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [Category.assoc]
  rw [expand φ, expand ψ]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [h j k]

private lemma ιBasic_borelEndOfUpper_πBasic {Fq : Type u} [Field Fq] {n : ℕ}
    (U : UpperTriangularRing Fq n) (j₀ k₀ : Fin n) :
    ιBasic (borelColMod Fq n) j₀ ≫ borelEndOfUpper Fq n U ≫ πBasic (borelColMod Fq n) k₀ =
      if h : k₀ ≤ j₀ then
        (singleHomAddEquiv (borelColMod Fq n) j₀ k₀).symm
          (borelColScaledHom Fq n h (U.1 k₀ j₀))
      else 0 := by
  rw [borelEndOfUpper, Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single j₀]
  · rw [Preadditive.sum_comp, Preadditive.comp_sum]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨k₀, h⟩]
      · simp [Category.assoc, reassoc_of% (ιBasic_πBasic (borelColMod Fq n) j₀)]
      · intro k _ hk
        have hne : k.1 ≠ k₀ := fun heq ↦ hk (Subtype.ext heq)
        simp [Category.assoc, ιBasic_πBasic_of_ne hne]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.1 ≠ k₀ := fun heq ↦ h (heq ▸ k.2)
      simp [Category.assoc, ιBasic_πBasic_of_ne hne]
  · intro j _ hjj₀
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Category.assoc (ιBasic _ j₀), ← Category.assoc (ιBasic _ j₀),
      ιBasic_πBasic_of_ne hjj₀.symm, zero_comp, zero_comp]
  · intro hj; exact absurd (Finset.mem_univ _) hj

private lemma borelEndMatrix_borelEndOfUpper {Fq : Type u} [Field Fq] {n : ℕ}
    (U : UpperTriangularRing Fq n) :
    borelEndMatrix Fq n (borelEndOfUpper Fq n U) = U.1 := by
  ext k j
  simp only [borelEndMatrix, Matrix.of_apply, ιBasic_borelEndOfUpper_πBasic]
  split_ifs with h
  · rw [AddEquiv.apply_symm_apply, borelColScaledHom_vec]; simp
  · simp [U.2 k j (not_le.mp h)]

private lemma borelEndOfUpper_borelEndMatrix {Fq : Type u} [Field Fq] {n : ℕ}
    (φ : borelMod Fq n ⟶ borelMod Fq n) :
    borelEndOfUpper Fq n ⟨borelEndMatrix Fq n φ, borelEndMatrix_mem_upperTriangular φ⟩ = φ := by
  refine borelMod_end_ext fun j k ↦ ?_
  rw [ιBasic_borelEndOfUpper_πBasic]
  split_ifs with h
  · apply (singleHomAddEquiv (borelColMod Fq n) j k).injective
    rw [AddEquiv.apply_symm_apply, ← borelColHomEquiv_apply]
    exact (borelColHomEquiv Fq n h).apply_symm_apply _
  · exact (@Subsingleton.elim _ (borelSingleHom_subsingleton_of_lt (not_le.mp h)) _ 0).symm

@[simp] theorem borelEndOfUpper_add {Fq : Type u} [Field Fq] {n : ℕ}
    (U₁ U₂ : UpperTriangularRing Fq n) :
    borelEndOfUpper Fq n (U₁ + U₂) = borelEndOfUpper Fq n U₁ + borelEndOfUpper Fq n U₂ := by
  refine borelMod_end_ext fun j k ↦ ?_
  rw [Preadditive.add_comp, Preadditive.comp_add, ιBasic_borelEndOfUpper_πBasic,
    ιBasic_borelEndOfUpper_πBasic, ιBasic_borelEndOfUpper_πBasic]
  split_ifs with h
  · rw [← map_add, ← borelColHomEquiv_apply, ← borelColHomEquiv_apply, ← borelColHomEquiv_apply,
      ← map_add]; rfl
  · simp

@[simp] theorem borelEndOfUpper_mul {Fq : Type u} [Field Fq] {n : ℕ}
    (U₁ U₂ : UpperTriangularRing Fq n) :
    borelEndOfUpper Fq n (U₁ * U₂) = borelEndOfUpper Fq n U₂ ≫ borelEndOfUpper Fq n U₁ := by
  refine borelMod_end_ext fun j k ↦ ?_
  have hmid : ιBasic (borelColMod Fq n) j ≫
      (borelEndOfUpper Fq n U₂ ≫ borelEndOfUpper Fq n U₁) ≫ πBasic (borelColMod Fq n) k =
      ∑ m : Fin n,
        (ιBasic _ j ≫ borelEndOfUpper Fq n U₂ ≫ πBasic _ m) ≫
          (ιBasic _ m ≫ borelEndOfUpper Fq n U₁ ≫ πBasic _ k) := by
    calc _ = ιBasic _ j ≫ borelEndOfUpper Fq n U₂ ≫ 𝟙 (borelMod Fq n) ≫
            borelEndOfUpper Fq n U₁ ≫ πBasic _ k := by simp [Category.assoc]
      _ = ιBasic _ j ≫ borelEndOfUpper Fq n U₂ ≫ (∑ m : Fin n, πBasic _ m ≫ ιBasic _ m) ≫
            borelEndOfUpper Fq n U₁ ≫ πBasic _ k := by
          rw [← id_basicGen_eq_sum (borelColMod Fq n)]
      _ = _ := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by simp [Category.assoc]
  rw [hmid, ιBasic_borelEndOfUpper_πBasic]
  split_ifs with hkj
  · apply (singleHomAddEquiv (borelColMod Fq n) j k).injective
    rw [AddEquiv.apply_symm_apply, map_sum, ← borelColHomEquiv_apply]
    have hterm : ∀ m : Fin n,
        singleHomAddEquiv (borelColMod Fq n) j k
          ((ιBasic _ j ≫ borelEndOfUpper Fq n U₂ ≫ πBasic _ m) ≫
            (ιBasic _ m ≫ borelEndOfUpper Fq n U₁ ≫ πBasic _ k)) =
        borelColHomEquiv Fq n hkj (U₁.1 k m * U₂.1 m j) := fun m ↦ by
      rw [singleHomAddEquiv_comp, ιBasic_borelEndOfUpper_πBasic, ιBasic_borelEndOfUpper_πBasic]
      split_ifs with hmj hkm
      · simp [mul_comm]
      · simp [U₁.2 k m (not_le.mp hkm)]
      · simp [U₂.2 m j (not_le.mp hmj)]
      · simp [U₂.2 m j (not_le.mp hmj)]
    simp_rw [hterm, ← map_sum]
    rfl
  · refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
    rw [ιBasic_borelEndOfUpper_πBasic, ιBasic_borelEndOfUpper_πBasic]
    split_ifs with hmj hkm
    · exact absurd (hkm.trans hmj) hkj
    · simp
    · simp
    · simp

/-- Ring isomorphism `End (borelMod Fq n) ≃+* UpperTriangularRing Fq n` (`End_R(M) ≃+* R^{op}`). -/
noncomputable def borelEndUpperRingEquiv (Fq : Type u) [Field Fq] (n : ℕ) :
    End (borelMod Fq n) ≃+* UpperTriangularRing Fq n :=
  RingEquiv.symm
    { toFun := fun U ↦ End.of (borelEndOfUpper Fq n U)
      invFun := fun φ ↦ ⟨borelEndMatrix Fq n φ.asHom, borelEndMatrix_mem_upperTriangular φ.asHom⟩
      left_inv := fun U ↦ Subtype.ext (borelEndMatrix_borelEndOfUpper U)
      right_inv := fun φ ↦ End.ext (borelEndOfUpper_borelEndMatrix φ.asHom)
      map_mul' := fun U₁ U₂ ↦ End.ext (borelEndOfUpper_mul U₁ U₂)
      map_add' := fun U₁ U₂ ↦ End.ext (borelEndOfUpper_add U₁ U₂) }

@[simp, grind =] theorem borelEndUpperRingEquiv_apply_coe {Fq : Type u} [Field Fq] {n : ℕ}
    (φ : End (borelMod Fq n)) :
    (borelEndUpperRingEquiv Fq n φ).1 = borelEndMatrix Fq n φ.asHom := by rfl

@[simp, grind =] theorem borelEndUpperRingEquiv_symm_asHom {Fq : Type u} [Field Fq] {n : ℕ}
    (U : UpperTriangularRing Fq n) :
    ((borelEndUpperRingEquiv Fq n).symm U).asHom = borelEndOfUpper Fq n U := by rfl

/-- Ring isomorphism `End (borelMod Fq n) ≃+* (LowerTriangularRing Fq n)ᵐᵒᵖ`. -/
noncomputable def borelEndOpRingEquiv (Fq : Type u) [Field Fq] (n : ℕ) :
    End (borelMod Fq n) ≃+* (LowerTriangularRing Fq n)ᵐᵒᵖ :=
  (borelEndUpperRingEquiv Fq n).trans (upperTriangularRingEquivOp Fq n)

private def upperUnitsMulEquivUpperTriangular (Fq : Type u) [Field Fq] (n : ℕ) :
    (UpperTriangularRing Fq n)ˣ ≃* TauCeti.upperTriangularGroup (Fin n) Fq where
  toFun u :=
    ⟨⟨u.val.1, u.inv.1, congrArg Subtype.val u.val_inv, congrArg Subtype.val u.inv_val⟩,
      TauCeti.UpperTriangularGroup.mem_iff.mpr fun _ _ hij ↦
        mem_upperTriangularRing_iff.mp u.val.2 _ _ hij⟩
  invFun B :=
    ⟨⟨B.1.1, mem_upperTriangularRing_iff.mpr fun _ _ hij ↦
        TauCeti.UpperTriangularGroup.isUpperTriangular B hij⟩,
      ⟨(B⁻¹).1.1, mem_upperTriangularRing_iff.mpr fun _ _ hij ↦
        TauCeti.UpperTriangularGroup.isUpperTriangular B⁻¹ hij⟩,
      Subtype.ext (Units.mul_inv B.1), Subtype.ext (Units.inv_mul B.1)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Group isomorphism `Aut (basicGen (borelColMod Fq n)) ≃* TauCeti.upperTriangularGroup (Fin n) Fq`
(`Aut_R(M) ≃* B_n(Fq)`). -/
noncomputable def borelAutMulEquiv (Fq : Type u) [Field Fq] (n : ℕ) :
    Aut (basicGen (borelColMod Fq n)) ≃* TauCeti.upperTriangularGroup (Fin n) Fq :=
  ((Aut.unitsEndEquivAut (borelMod Fq n)).symm.trans
    (Units.mapEquiv (borelEndUpperRingEquiv Fq n).toMulEquiv)).trans
    (upperUnitsMulEquivUpperTriangular Fq n)

@[simp, grind =] theorem borelAutMulEquiv_apply_val {Fq : Type u} [Field Fq] {n : ℕ}
    (g : Aut (basicGen (borelColMod Fq n))) :
    ((borelAutMulEquiv Fq n g).1 : Matrix (Fin n) (Fin n) Fq) =
      borelEndMatrix Fq n g.asIso.hom := by rfl

@[simp, grind =] theorem borelAutMulEquiv_symm_hom {Fq : Type u} [Field Fq] {n : ℕ}
    (B : TauCeti.upperTriangularGroup (Fin n) Fq) :
    ((borelAutMulEquiv Fq n).symm B).asIso.hom =
      borelEndOfUpper Fq n ⟨B.1.1, mem_upperTriangularRing_iff.mpr fun _ _ hij ↦
        TauCeti.UpperTriangularGroup.isUpperTriangular B hij⟩ :=
  by rfl

end LowerTriangularAndBorel

/-! ### 2. Functor category `BorelFunctorCat`, single-module morphisms, and coordinate scalars -/

section BorelFunctorSetup

/-- The finite additive functor category `𝒞_{+1} = AddFunctorCat (borelColMod Fq n)`. -/
abbrev BorelFunctorCat (Fq : Type u) [Field Fq] (n : ℕ) : Type (u + 1) :=
  AddFunctorCat (borelColMod Fq n)

/-- Scaled standard morphism `c • f_{ij} : borelSingle i ⟶ borelSingle j` for `j ≤ i`. -/
noncomputable def borelSingleScaledHom (Fq : Type u) [Field Fq] (n : ℕ) {i j : Fin n}
    (hji : j ≤ i) (c : Fq) : borelSingle Fq n i ⟶ borelSingle Fq n j :=
  AddSpan.ofLinearMap <|
    (singleLinearEquiv (borelColMod Fq n) j).symm.toLinearMap.comp <|
      (borelColScaledHom Fq n hji c).hom.comp
        (singleLinearEquiv (borelColMod Fq n) i).toLinearMap

/-- Standard basis morphism `f_{ij} : borelSingle i ⟶ borelSingle j` for `j ≤ i`. -/
noncomputable def borelSingleHom (Fq : Type u) [Field Fq] (n : ℕ) {i j : Fin n} (hji : j ≤ i) :
    borelSingle Fq n i ⟶ borelSingle Fq n j :=
  borelSingleScaledHom Fq n hji 1

theorem borelSingleHom_def (Fq : Type u) [Field Fq] (n : ℕ) {i j : Fin n} (hji : j ≤ i) :
    borelSingleHom Fq n hji = borelSingleScaledHom Fq n hji 1 := by rfl

@[simp] theorem borelSingleScaledHom_zero {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n}
    (hji : j ≤ i) : borelSingleScaledHom Fq n hji 0 = 0 := by
  apply AddSpan.hom_ext; apply LinearMap.ext; intro f
  simp [borelSingleScaledHom]

@[simp] theorem borelSingleScaledHom_add {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n}
    (hji : j ≤ i) (c₁ c₂ : Fq) :
    borelSingleScaledHom Fq n hji (c₁ + c₂) =
      borelSingleScaledHom Fq n hji c₁ + borelSingleScaledHom Fq n hji c₂ := by
  have hcol : borelColScaledHom Fq n hji (c₁ + c₂) =
      borelColScaledHom Fq n hji c₁ + borelColScaledHom Fq n hji c₂ :=
    (borelColHomEquiv Fq n hji).map_add c₁ c₂
  apply AddSpan.hom_ext; apply LinearMap.ext; intro f
  simp [borelSingleScaledHom, hcol]

@[simp] theorem borelSingleScaledHom_comp {Fq : Type u} [Field Fq] {n : ℕ} {i j k : Fin n}
    (hji : j ≤ i) (hkj : k ≤ j) (c₁ c₂ : Fq) :
    borelSingleScaledHom Fq n hji c₁ ≫ borelSingleScaledHom Fq n hkj c₂ =
      borelSingleScaledHom Fq n (hkj.trans hji) (c₁ * c₂) := by
  apply AddSpan.hom_ext; apply LinearMap.ext; intro f
  simp only [borelSingleScaledHom, AddSpan.toLinearMap_comp, AddSpan.toLinearMap_ofLinearMap,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [← ModuleCat.comp_apply, borelColScaledHom_comp]

@[simp] theorem borelSingleHom_refl (Fq : Type u) [Field Fq] (n : ℕ) (i : Fin n) :
    borelSingleHom Fq n (le_refl i) = 𝟙 (borelSingle Fq n i) := by
  apply AddSpan.hom_ext; apply LinearMap.ext; intro f
  simp only [borelSingleHom, borelSingleScaledHom, AddSpan.toLinearMap_ofLinearMap,
    LinearMap.comp_apply, LinearEquiv.coe_coe, AddSpan.toLinearMap_id, LinearMap.id_apply]
  have h1 : (borelColScaledHom Fq n (le_refl i) 1).hom
      (singleLinearEquiv (borelColMod Fq n) i f) =
      singleLinearEquiv (borelColMod Fq n) i f := by
    apply BorelCol.ext; funext r
    rw [borelColScaledHom_vec]; simp
  rw [h1, LinearEquiv.symm_apply_apply]

@[simp] theorem borelSingleHom_comp {Fq : Type u} [Field Fq] {n : ℕ} {i j k : Fin n}
    (hji : j ≤ i) (hkj : k ≤ j) :
    borelSingleHom Fq n hji ≫ borelSingleHom Fq n hkj = borelSingleHom Fq n (hkj.trans hji) := by
  simp [borelSingleHom]

/-- Additive isomorphism `Fq ≃+ (borelSingle Fq n i ⟶ borelSingle Fq n j)` when `j ≤ i`. -/
noncomputable def borelSingleHomEquiv (Fq : Type u) [Field Fq] (n : ℕ) {i j : Fin n}
    (hji : j ≤ i) : Fq ≃+ (borelSingle Fq n i ⟶ borelSingle Fq n j) where
  toFun := borelSingleScaledHom Fq n hji
  invFun φ :=
    (borelColHomEquiv Fq n hji).symm <| ModuleCat.ofHom <|
      (singleLinearEquiv (borelColMod Fq n) j).toLinearMap.comp <|
        (AddSpan.toLinearMap φ).comp (singleLinearEquiv (borelColMod Fq n) i).symm.toLinearMap
  left_inv c := by
    have heq : ModuleCat.ofHom
        ((singleLinearEquiv (borelColMod Fq n) j).toLinearMap.comp
          ((AddSpan.toLinearMap (borelSingleScaledHom Fq n hji c)).comp
            (singleLinearEquiv (borelColMod Fq n) i).symm.toLinearMap)) =
        borelColScaledHom Fq n hji c := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
      simp [borelSingleScaledHom]
    dsimp only; rw [heq, ← borelColHomEquiv_apply, AddEquiv.symm_apply_apply]
  right_inv φ := by
    dsimp only
    set ψ : borelColMod Fq n i ⟶ borelColMod Fq n j := ModuleCat.ofHom
      ((singleLinearEquiv (borelColMod Fq n) j).toLinearMap.comp
        ((AddSpan.toLinearMap φ).comp
          (singleLinearEquiv (borelColMod Fq n) i).symm.toLinearMap))
    have hψ : borelColScaledHom Fq n hji ((borelColHomEquiv Fq n hji).symm ψ) = ψ :=
      (borelColHomEquiv Fq n hji).apply_symm_apply ψ
    apply AddSpan.hom_ext; apply LinearMap.ext; intro f
    change (singleLinearEquiv (borelColMod Fq n) j).symm
        (borelColScaledHom Fq n hji ((borelColHomEquiv Fq n hji).symm ψ)
          (singleLinearEquiv (borelColMod Fq n) i f)) =
      AddSpan.toLinearMap φ f
    rw [hψ]
    simp [ψ]
  map_add' := borelSingleScaledHom_add hji

@[simp, grind =] theorem borelSingleHomEquiv_apply {Fq : Type u} [Field Fq] {n : ℕ}
    {i j : Fin n} (hji : j ≤ i) (c : Fq) :
    borelSingleHomEquiv Fq n hji c = borelSingleScaledHom Fq n hji c := by rfl

/-- Central scalar matrix `c • 1 ∈ LowerTriangularRing Fq n`. -/
private def borelScalarMat (Fq : Type u) [Field Fq] (n : ℕ) (c : Fq) :
    LowerTriangularRing Fq n :=
  ⟨Matrix.scalar (Fin n) c, fun i j hij ↦ by
    simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (ne_of_lt hij)]⟩

private lemma borelScalarMat_comm {Fq : Type u} [Field Fq] {n : ℕ}
    (A : LowerTriangularRing Fq n) (c : Fq) :
    A * borelScalarMat Fq n c = borelScalarMat Fq n c * A := by
  ext i j; simp [borelScalarMat, mul_comm]

/-- Central scalar multiplication endomorphism `c • 𝟙 X : X ⟶ X` in `BorelAddSpan Fq n`. -/
def borelScalarEnd (Fq : Type u) [Field Fq] (n : ℕ) (X : BorelAddSpan Fq n) (c : Fq) : X ⟶ X :=
  AddSpan.ofLinearMap
    { toFun := fun m ↦ borelScalarMat Fq n c • m
      map_add' := fun m₁ m₂ ↦ smul_add _ m₁ m₂
      map_smul' := fun A m ↦ by
        simp only [RingHom.id_apply]
        rw [← mul_smul, ← mul_smul, borelScalarMat_comm] }

@[simp] theorem borelScalarEnd_zero (Fq : Type u) [Field Fq] (n : ℕ) (X : BorelAddSpan Fq n) :
    borelScalarEnd Fq n X 0 = 0 := by
  apply AddSpan.hom_ext; apply LinearMap.ext; intro m
  have h0 : borelScalarMat Fq n 0 = 0 := by ext i j; simp [borelScalarMat]
  simp [borelScalarEnd, h0]

@[simp] theorem borelScalarEnd_one (Fq : Type u) [Field Fq] (n : ℕ) (X : BorelAddSpan Fq n) :
    borelScalarEnd Fq n X 1 = 𝟙 X := by
  apply AddSpan.hom_ext; apply LinearMap.ext; intro m
  have h1 : borelScalarMat Fq n 1 = 1 := by ext i j; simp [borelScalarMat]
  simp [borelScalarEnd, h1]

@[simp] theorem borelScalarEnd_add {Fq : Type u} [Field Fq] {n : ℕ} (X : BorelAddSpan Fq n)
    (c₁ c₂ : Fq) :
    borelScalarEnd Fq n X (c₁ + c₂) = borelScalarEnd Fq n X c₁ + borelScalarEnd Fq n X c₂ := by
  apply AddSpan.hom_ext; apply LinearMap.ext; intro m
  have hadd : borelScalarMat Fq n (c₁ + c₂) =
      borelScalarMat Fq n c₁ + borelScalarMat Fq n c₂ := by ext i j; simp [borelScalarMat]
  simp [borelScalarEnd, hadd, add_smul]

@[simp] theorem borelScalarEnd_mul {Fq : Type u} [Field Fq] {n : ℕ} (X : BorelAddSpan Fq n)
    (c₁ c₂ : Fq) :
    borelScalarEnd Fq n X (c₁ * c₂) = borelScalarEnd Fq n X c₁ ≫ borelScalarEnd Fq n X c₂ := by
  apply AddSpan.hom_ext; apply LinearMap.ext; intro m
  have hmul : borelScalarMat Fq n (c₁ * c₂) =
      borelScalarMat Fq n c₂ * borelScalarMat Fq n c₁ := by
    ext i j; simp [borelScalarMat, mul_comm]
  simp [borelScalarEnd, hmul, mul_smul]

theorem borelScalarEnd_comm {Fq : Type u} [Field Fq] {n : ℕ} {X Y : BorelAddSpan Fq n}
    (f : X ⟶ Y) (c : Fq) :
    borelScalarEnd Fq n X c ≫ f = f ≫ borelScalarEnd Fq n Y c := by
  apply AddSpan.hom_ext; apply LinearMap.ext; intro m
  exact (AddSpan.toLinearMap f).map_smul (borelScalarMat Fq n c) m

@[simp] theorem borelScalarEnd_borelSingle {Fq : Type u} [Field Fq] {n : ℕ} (i : Fin n) (c : Fq) :
    borelScalarEnd Fq n (borelSingle Fq n i) c = borelSingleScaledHom Fq n (le_refl i) c := by
  apply AddSpan.hom_ext; apply LinearMap.ext; intro f
  suffices h : singleLinearEquiv (borelColMod Fq n) i
      (AddSpan.toLinearMap (borelScalarEnd Fq n (borelSingle Fq n i) c) f) =
      singleLinearEquiv (borelColMod Fq n) i
      (AddSpan.toLinearMap (borelSingleScaledHom Fq n (le_refl i) c) f) from
    (singleLinearEquiv (borelColMod Fq n) i).injective h
  apply BorelCol.ext; funext r
  simp only [borelScalarEnd, borelSingleScaledHom, AddSpan.toLinearMap_ofLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rw [map_smul, BorelCol.smul_vec, borelColScaledHom_vec]
  simp [borelScalarMat]

theorem borelSingleScaledHom_eq_comp_borelScalarEnd {Fq : Type u} [Field Fq] (n : ℕ) {i j : Fin n}
    (hji : j ≤ i) (c : Fq) :
    borelSingleScaledHom Fq n hji c =
      borelSingleHom Fq n hji ≫ borelScalarEnd Fq n (borelSingle Fq n j) c := by
  rw [borelScalarEnd_borelSingle, borelSingleHom_def, borelSingleScaledHom_comp, one_mul]

/-- Explicit coordinate inclusion `borelSingle Fq n k ⟶ X` with transparent `toLinearMap`. -/
noncomputable def bιCoord {Fq : Type u} [Field Fq] {n : ℕ} (X : BorelAddSpan Fq n)
    (k : Fin n) (r : Fin (X.mult k)) : borelSingle Fq n k ⟶ X :=
  AddSpan.ofLinearMap
    { toFun := fun f m t ↦
        if h : m = k then
          if t = h ▸ r then h ▸ singleLinearEquiv (borelColMod Fq n) k f else 0
        else 0
      map_add' := fun _ _ ↦ funext fun m ↦ funext fun t ↦ by
        simp only [Pi.add_apply]
        split_ifs with h ht
        · subst h; simp [map_add]
        · simp
        · simp
      map_smul' := fun _ _ ↦ funext fun m ↦ funext fun t ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs with h ht
        · subst h; simp [map_smul]
        · simp
        · simp }

/-- Explicit coordinate projection `X ⟶ borelSingle Fq n k` with transparent `toLinearMap`. -/
noncomputable def bπCoord {Fq : Type u} [Field Fq] {n : ℕ} (X : BorelAddSpan Fq n)
    (k : Fin n) (r : Fin (X.mult k)) : X ⟶ borelSingle Fq n k :=
  AddSpan.ofLinearMap <| (singleLinearEquiv (borelColMod Fq n) k).symm.toLinearMap.comp
    ({ toFun := fun f ↦ f k r, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      ((m : Fin n) → Fin (X.mult m) → BorelCol Fq n m) →ₗ[LowerTriangularRing Fq n]
        BorelCol Fq n k)

@[simp] theorem bιCoord_bπCoord_same {Fq : Type u} [Field Fq] {n : ℕ} (X : BorelAddSpan Fq n)
    (k : Fin n) (r : Fin (X.mult k)) :
    bιCoord X k r ≫ bπCoord X k r = 𝟙 (borelSingle Fq n k) := by
  apply AddSpan.hom_ext; apply LinearMap.ext; intro f
  have hval : (AddSpan.toLinearMap (bιCoord X k r) f) k r =
      singleLinearEquiv (borelColMod Fq n) k f := by simp [bιCoord]
  simp [bπCoord, hval]

theorem bιCoord_bπCoord_of_ne {Fq : Type u} [Field Fq] {n : ℕ} (X : BorelAddSpan Fq n)
    {k l : Fin n} {r : Fin (X.mult k)} {s : Fin (X.mult l)}
    (hne : (⟨k, r⟩ : Σ m : Fin n, Fin (X.mult m)) ≠ ⟨l, s⟩) :
    bιCoord X k r ≫ bπCoord X l s = 0 := by
  apply AddSpan.hom_ext; apply LinearMap.ext; intro f
  have hval : (AddSpan.toLinearMap (bιCoord X k r) f) l s = 0 := by
    by_cases hlk : l = k
    · subst hlk; have hsr : s ≠ r := fun h ↦ hne (congrArg _ h.symm); simp [bιCoord, hsr]
    · simp [bιCoord, hlk]
  simp [bπCoord, hval]

private lemma toLinearMap_finset_sum_apply {Fq : Type u} [Field Fq] {n : ℕ} {α : Type*}
    (s : Finset α) {X Y : BorelAddSpan Fq n} (g : α → (X ⟶ Y))
    (f : (m : Fin n) → Fin (X.mult m) → BorelCol Fq n m) (l : Fin n) (t : Fin (Y.mult l)) :
    AddSpan.toLinearMap (∑ a ∈ s, g a) f l t = ∑ a ∈ s, AddSpan.toLinearMap (g a) f l t := by
  classical induction s using Finset.induction_on with
  | empty => rfl | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem id_eq_sum_bCoord {Fq : Type u} [Field Fq] {n : ℕ} (X : BorelAddSpan Fq n) :
    𝟙 X = ∑ k : Fin n, ∑ r : Fin (X.mult k), bπCoord X k r ≫ bιCoord X k r := by
  apply AddSpan.hom_ext; apply LinearMap.ext; intro f; funext l t
  rw [AddSpan.toLinearMap_id, LinearMap.id_apply, toLinearMap_finset_sum_apply]; symm
  rw [Finset.sum_eq_single l]
  · rw [toLinearMap_finset_sum_apply, Finset.sum_eq_single t]
    · simp [bπCoord, bιCoord]
    · intro r _ hrt; simp [bπCoord, bιCoord, Ne.symm hrt]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  · intro k _ hkl; rw [toLinearMap_finset_sum_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [bπCoord, bιCoord, Ne.symm hkl]
  · intro hl; exact absurd (Finset.mem_univ l) hl

@[simp] theorem bπCoord_single {Fq : Type u} [Field Fq] {n : ℕ} (k : Fin n)
    (r : Fin ((borelSingle Fq n k).mult k)) :
    bπCoord (borelSingle Fq n k) k r = 𝟙 (borelSingle Fq n k) := by
  have hr : r = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using r.2))
  subst hr
  apply AddSpan.hom_ext; apply LinearMap.ext; intro f
  change (singleLinearEquiv (borelColMod Fq n) k).symm (f k ⟨0, by simp⟩) = f
  rw [← singleLinearEquiv_apply (borelColMod Fq n) k f, LinearEquiv.symm_apply_apply]

@[simp] theorem bιCoord_single {Fq : Type u} [Field Fq] {n : ℕ} (k : Fin n)
    (r : Fin ((borelSingle Fq n k).mult k)) :
    bιCoord (borelSingle Fq n k) k r = 𝟙 (borelSingle Fq n k) := by
  have h := bιCoord_bπCoord_same (borelSingle Fq n k) k r
  rwa [bπCoord_single, Category.comp_id] at h

/-- Scalar entry in `Fq` of the `(k, r) → (l, s)` component of `f : X ⟶ Y` in `BorelAddSpan Fq n`.
-/
noncomputable def borelCoordScalar {Fq : Type u} [Field Fq] {n : ℕ}
    {X Y : BorelAddSpan Fq n} (f : X ⟶ Y) (k : Fin n) (r : Fin (X.mult k))
    (l : Fin n) (s : Fin (Y.mult l)) : Fq :=
  ((singleLinearEquiv (borelColMod Fq n) l)
    (AddSpan.toLinearMap (bιCoord X k r ≫ f ≫ bπCoord Y l s)
      ((singleLinearEquiv (borelColMod Fq n) k).symm (borelColGen Fq n k)))).vec k

theorem borelCoordScalar_eq_of_comp_eq_zero {Fq : Type u} [Field Fq] {n : ℕ}
    {X Y : BorelAddSpan Fq n} {f : X ⟶ Y} {k l : Fin n} {r : Fin (X.mult k)}
    {s : Fin (Y.mult l)} (h : bιCoord X k r ≫ f ≫ bπCoord Y l s = 0) :
    borelCoordScalar f k r l s = 0 := by
  simp [borelCoordScalar, h]

theorem borelCoordScalar_eq_of_comp_eq_borelSingleScaledHom {Fq : Type u} [Field Fq] {n : ℕ}
    {X Y : BorelAddSpan Fq n} {f : X ⟶ Y} {k l : Fin n} (hlk : l ≤ k)
    {r : Fin (X.mult k)} {s : Fin (Y.mult l)} {c : Fq}
    (h : bιCoord X k r ≫ f ≫ bπCoord Y l s = borelSingleScaledHom Fq n hlk c) :
    borelCoordScalar f k r l s = c := by
  rw [borelCoordScalar, h]
  simp only [borelSingleScaledHom, AddSpan.toLinearMap_ofLinearMap, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  change ((borelColScaledHom Fq n hlk c).hom (borelColGen Fq n k : BorelCol Fq n k)).vec k = c
  rw [borelColScaledHom_vec]; simp

theorem borelCoordScalar_eq_zero_of_lt {Fq : Type u} [Field Fq] {n : ℕ}
    {X Y : BorelAddSpan Fq n} (f : X ⟶ Y) {k l : Fin n} (hkl : k < l)
    (r : Fin (X.mult k)) (s : Fin (Y.mult l)) :
    borelCoordScalar f k r l s = 0 :=
  ((singleLinearEquiv (borelColMod Fq n) l) _).eq_zero_of_lt k hkl

theorem bιCoord_comp_bπCoord_eq {Fq : Type u} [Field Fq] {n : ℕ}
    {X Y : BorelAddSpan Fq n} (f : X ⟶ Y) {k l : Fin n} (hlk : l ≤ k)
    (r : Fin (X.mult k)) (s : Fin (Y.mult l)) :
    bιCoord X k r ≫ f ≫ bπCoord Y l s =
      borelSingleScaledHom Fq n hlk (borelCoordScalar f k r l s) := by
  apply (borelSingleHomEquiv Fq n hlk).symm.injective
  rw [← borelSingleHomEquiv_apply hlk, AddEquiv.symm_apply_apply]
  rfl

@[simp] theorem borelCoordScalar_zero {Fq : Type u} [Field Fq] {n : ℕ}
    {X Y : BorelAddSpan Fq n} (k : Fin n) (r : Fin (X.mult k))
    (l : Fin n) (s : Fin (Y.mult l)) :
    borelCoordScalar (0 : X ⟶ Y) k r l s = 0 := by
  simp [borelCoordScalar]

@[simp] theorem borelCoordScalar_add {Fq : Type u} [Field Fq] {n : ℕ}
    {X Y : BorelAddSpan Fq n} (f₁ f₂ : X ⟶ Y) (k : Fin n) (r : Fin (X.mult k))
    (l : Fin n) (s : Fin (Y.mult l)) :
    borelCoordScalar (f₁ + f₂) k r l s =
      borelCoordScalar f₁ k r l s + borelCoordScalar f₂ k r l s := by
  simp [borelCoordScalar, Preadditive.comp_add, Preadditive.add_comp, map_add]

@[simp] theorem borelCoordScalar_neg {Fq : Type u} [Field Fq] {n : ℕ}
    {X Y : BorelAddSpan Fq n} (f : X ⟶ Y) (k : Fin n) (r : Fin (X.mult k))
    (l : Fin n) (s : Fin (Y.mult l)) :
    borelCoordScalar (-f) k r l s = -borelCoordScalar f k r l s := by
  simp [borelCoordScalar, Preadditive.comp_neg, Preadditive.neg_comp, map_neg]

@[simp] theorem borelCoordScalar_sub {Fq : Type u} [Field Fq] {n : ℕ}
    {X Y : BorelAddSpan Fq n} (f₁ f₂ : X ⟶ Y) (k : Fin n) (r : Fin (X.mult k))
    (l : Fin n) (s : Fin (Y.mult l)) :
    borelCoordScalar (f₁ - f₂) k r l s =
      borelCoordScalar f₁ k r l s - borelCoordScalar f₂ k r l s := by
  rw [sub_eq_add_neg, borelCoordScalar_add, borelCoordScalar_neg, ← sub_eq_add_neg]

@[simp] theorem borelCoordScalar_borelSingleScaledHom {Fq : Type u} [Field Fq] {n : ℕ}
    {k l : Fin n} (hlk : l ≤ k) (c : Fq) (r : Fin ((borelSingle Fq n k).mult k))
    (s : Fin ((borelSingle Fq n l).mult l)) :
    borelCoordScalar (borelSingleScaledHom Fq n hlk c) k r l s = c := by
  rw [borelCoordScalar, bιCoord_single, bπCoord_single, Category.id_comp, Category.comp_id]
  simp only [borelSingleScaledHom, AddSpan.toLinearMap_ofLinearMap, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  change ((borelColScaledHom Fq n hlk c).hom (borelColGen Fq n k : BorelCol Fq n k)).vec k = c
  rw [borelColScaledHom_vec]; simp

@[simp] theorem borelCoordScalar_borelSingleHom {Fq : Type u} [Field Fq] {n : ℕ}
    {k l : Fin n} (hlk : l ≤ k) (r : Fin ((borelSingle Fq n k).mult k))
    (s : Fin ((borelSingle Fq n l).mult l)) :
    borelCoordScalar (borelSingleHom Fq n hlk) k r l s = 1 :=
  borelCoordScalar_borelSingleScaledHom hlk 1 r s

@[simp] theorem borelCoordScalar_id_same {Fq : Type u} [Field Fq] {n : ℕ}
    (X : BorelAddSpan Fq n) (k : Fin n) (r s : Fin (X.mult k)) :
    borelCoordScalar (𝟙 X) k r k s = if r = s then 1 else 0 := by
  split_ifs with hrs
  · subst hrs
    rw [borelCoordScalar, Category.id_comp, bιCoord_bπCoord_same]
    simp
  · have hne : (⟨k, r⟩ : Σ m : Fin n, Fin (X.mult m)) ≠ ⟨k, s⟩ :=
      fun h ↦ hrs (eq_of_heq (Sigma.mk.inj h).2)
    rw [borelCoordScalar, Category.id_comp, bιCoord_bπCoord_of_ne X hne]
    simp

@[simp] theorem borelCoordScalar_id_of_ne {Fq : Type u} [Field Fq] {n : ℕ}
    (X : BorelAddSpan Fq n) {k l : Fin n} (hkl : k ≠ l) (r : Fin (X.mult k))
    (s : Fin (X.mult l)) :
    borelCoordScalar (𝟙 X) k r l s = 0 := by
  have hne : (⟨k, r⟩ : Σ m : Fin n, Fin (X.mult m)) ≠ ⟨l, s⟩ :=
    fun h ↦ hkl (congrArg Sigma.fst h)
  rw [borelCoordScalar, Category.id_comp, bιCoord_bπCoord_of_ne X hne]
  simp

theorem borelCoordScalar_comp {Fq : Type u} [Field Fq] {n : ℕ}
    {X Y Z : BorelAddSpan Fq n} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : Fin n) (r : Fin (X.mult k)) (p : Fin n) (u : Fin (Z.mult p)) :
    borelCoordScalar (f ≫ g) k r p u =
      ∑ m : Fin n, ∑ t : Fin (Y.mult m),
        borelCoordScalar f k r m t * borelCoordScalar g m t p u := by
  by_cases hpk : p ≤ k
  · have hmid : bιCoord X k r ≫ (f ≫ g) ≫ bπCoord Z p u =
        ∑ m : Fin n, ∑ t : Fin (Y.mult m),
          (bιCoord X k r ≫ f ≫ bπCoord Y m t) ≫ (bιCoord Y m t ≫ g ≫ bπCoord Z p u) := by
      calc _ = bιCoord X k r ≫ f ≫ 𝟙 Y ≫ g ≫ bπCoord Z p u := by simp [Category.assoc]
        _ = bιCoord X k r ≫ f ≫
              (∑ m : Fin n, ∑ t : Fin (Y.mult m), bπCoord Y m t ≫ bιCoord Y m t) ≫
              g ≫ bπCoord Z p u := by rw [← id_eq_sum_bCoord Y]
        _ = _ := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by simp [Category.assoc]
    have hterm : ∀ (m : Fin n) (t : Fin (Y.mult m)),
        (bιCoord X k r ≫ f ≫ bπCoord Y m t) ≫ (bιCoord Y m t ≫ g ≫ bπCoord Z p u) =
          borelSingleScaledHom Fq n hpk
            (borelCoordScalar f k r m t * borelCoordScalar g m t p u) := fun m t ↦ by
      by_cases hmk : m ≤ k
      · by_cases hpm : p ≤ m
        · rw [bιCoord_comp_bπCoord_eq f hmk, bιCoord_comp_bπCoord_eq g hpm,
            borelSingleScaledHom_comp]
        · rw [borelCoordScalar_eq_zero_of_lt g (not_le.mp hpm), mul_zero,
            borelSingleScaledHom_zero,
            @Subsingleton.elim _ (borelSingleHom_subsingleton_of_lt (not_le.mp hpm))
              (bιCoord Y m t ≫ g ≫ bπCoord Z p u) 0, comp_zero]
      · rw [borelCoordScalar_eq_zero_of_lt f (not_le.mp hmk), zero_mul,
          borelSingleScaledHom_zero,
          @Subsingleton.elim _ (borelSingleHom_subsingleton_of_lt (not_le.mp hmk))
            (bιCoord X k r ≫ f ≫ bπCoord Y m t) 0, zero_comp]
    have hsum : bιCoord X k r ≫ (f ≫ g) ≫ bπCoord Z p u =
        borelSingleScaledHom Fq n hpk
          (∑ m : Fin n, ∑ t : Fin (Y.mult m),
            borelCoordScalar f k r m t * borelCoordScalar g m t p u) := by
      rw [hmid]
      simp_rw [hterm, ← borelSingleHomEquiv_apply hpk, ← map_sum (borelSingleHomEquiv Fq n hpk)]
    rw [bιCoord_comp_bπCoord_eq (f ≫ g) hpk] at hsum
    exact (borelSingleHomEquiv Fq n hpk).injective hsum
  · rw [borelCoordScalar_eq_zero_of_lt (f ≫ g) (not_le.mp hpk)]; symm
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hkm : k < m
    · rw [borelCoordScalar_eq_zero_of_lt f hkm, zero_mul]
    · rw [borelCoordScalar_eq_zero_of_lt g (lt_of_le_of_lt (not_lt.mp hkm) (not_le.mp hpk)),
        mul_zero]

@[simp] theorem borelCoordScalar_bιCoord {Fq : Type u} [Field Fq] {n : ℕ}
    (X : BorelAddSpan Fq n) {k l : Fin n} (r : Fin (X.mult k)) (s : Fin (X.mult l))
    (t : Fin ((borelSingle Fq n k).mult k)) :
    borelCoordScalar (bιCoord X k r) k t l s =
      if h : l = k then if s = h ▸ r then 1 else 0 else 0 := by
  have ht : t = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using t.2))
  subst ht
  rw [borelCoordScalar, bιCoord_single, Category.id_comp]
  split_ifs with hlk hsr
  · subst hlk; subst hsr; rw [bιCoord_bπCoord_same]; simp
  · subst hlk
    have hne : (⟨l, r⟩ : Σ m : Fin n, Fin (X.mult m)) ≠ ⟨l, s⟩ :=
      fun h ↦ hsr (eq_of_heq (Sigma.mk.inj h).2).symm
    rw [bιCoord_bπCoord_of_ne X hne]; simp
  · have hne : (⟨k, r⟩ : Σ m : Fin n, Fin (X.mult m)) ≠ ⟨l, s⟩ :=
      fun h ↦ hlk (congrArg Sigma.fst h).symm
    rw [bιCoord_bπCoord_of_ne X hne]; simp

@[simp] theorem borelCoordScalar_bπCoord {Fq : Type u} [Field Fq] {n : ℕ}
    (X : BorelAddSpan Fq n) {k l : Fin n} (r : Fin (X.mult k)) (s : Fin (X.mult l))
    (t : Fin ((borelSingle Fq n l).mult l)) :
    borelCoordScalar (bπCoord X l s) k r l t =
      if h : k = l then if r = h ▸ s then 1 else 0 else 0 := by
  have ht : t = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using t.2))
  subst ht
  rw [borelCoordScalar, bπCoord_single, Category.comp_id]
  split_ifs with hkl hrs
  · subst hkl; subst hrs; rw [bιCoord_bπCoord_same]; simp
  · subst hkl
    have hne : (⟨k, r⟩ : Σ m : Fin n, Fin (X.mult m)) ≠ ⟨k, s⟩ :=
      fun h ↦ hrs (eq_of_heq (Sigma.mk.inj h).2)
    rw [bιCoord_bπCoord_of_ne X hne]; simp
  · have hne : (⟨k, r⟩ : Σ m : Fin n, Fin (X.mult m)) ≠ ⟨l, s⟩ :=
      fun h ↦ hkl (congrArg Sigma.fst h)
    rw [bιCoord_bπCoord_of_ne X hne]; simp

end BorelFunctorSetup

end Papers.arxiv_2603_26368
