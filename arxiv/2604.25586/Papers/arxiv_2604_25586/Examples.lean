module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Nilpotency and
   Frattini theory for transposed Poisson algebras", arXiv:2604.25586 (v2),
   https://arxiv.org/abs/2604.25586, DOI: https://doi.org/10.1142/s0219498828500144. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.25586/README.md.
-/

public import Papers.arxiv_2604_25586.Socles
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Concrete Examples, Sharpness Witnesses, and Remarks

This module formalizes all concrete examples and remarks across Sections 2–4 of Jin and Hong
(`arXiv:2604.25586v2`) under standard Lean axioms, over any field `K` with `char(K) ≠ 2`, and
simultaneously provides concrete non-vacuity and sharpness witnesses for the main predicates and
theorems in the paper.

## Main declarations

- `Papers.«arxiv-2604.25586».RmkProdTP`, `Papers.«arxiv-2604.25586».rmkProd_mul_top_not_ideal`:
  Remark 2.10 (`Jin_Hong_4_27__arxiv.tex:L465-480`), `3`-dimensional transposed Poisson algebra with
  `P · P = K ∙ e₁` not an ideal.
- `Papers.«arxiv-2604.25586».Ex2TP`, `Papers.«arxiv-2604.25586».ex2_engelL_e1_not_subalgebra`,
  `Papers.«arxiv-2604.25586».ex2_isSupersolvable`,
  `Papers.«arxiv-2604.25586».ex2_unique_coatom_and_not_nilpotent`,
  `Papers.«arxiv-2604.25586».ex2_frattiniSubalgebra_eq_derived`: Remark 2.15 (`L509-515`), Example
  `\label{ex2}` (`L381-388`, `L853-859`, `L965`).
- `Papers.«arxiv-2604.25586».Ex311TP`,
  `Papers.«arxiv-2604.25586».ex311_nilRadical_eq_assocNilRadical`: Example 3.11 (`L721-727`),
  `3`-dimensional Lie-nilpotent transposed Poisson algebra with `Nil(P) = Nil_A(P) = K e₁ ⊕ K e₃`.
- `Papers.«arxiv-2604.25586».Ex0TP`, `Papers.«arxiv-2604.25586».ex0_frattini_bounds_coincide`:
  Example 4.5 (`\label{ex0}`, `L774-785`), `3`-dimensional nilpotent transposed Poisson algebra with
  `Ann_P(P) ∩ P^1 = F(P) = φ(P) = P^1 = K ∙ e₃ ≠ ⊥`.
- `Papers.«arxiv-2604.25586».Ex5TP`, `Papers.«arxiv-2604.25586».ex5_e1_isPrincipalIdempotent`,
  `Papers.«arxiv-2604.25586».ex5_internalDirectSum_and_socles`: Example 4.14 (`\label{ex5}`,
  `L896-902`, `L1007`), `2`-dimensional transposed Poisson algebra with `P = K e₁ ⊕ Nil(P)`,
  `F(P) = φ(P) = 0`, and `Zsoc(P) = Nil(P) = Ann_P(Soc(P)) = K ∙ e₂`.

## Source correspondence

From `Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`):
- Remark (L465–471) & `\delete{ex}` (L473–480): `RmkProdTP`, `rmkProd_mul_top_not_ideal`.
- Remark (L509–515): `Ex2TP`, `ex2_engelL_e1_not_subalgebra`.
- Example 3.11 (L721–727): `Ex311TP`, `ex311_nilRadical_eq_assocNilRadical`.
- Example `\label{ex0}` (L774–785): `Ex0TP`, `ex0_frattini_bounds_coincide`.
- Example `\label{ex2}` (L381–388, L853–859, L965): `Ex2TP`, `ex2_isSupersolvable`,
  `ex2_unique_coatom_and_not_nilpotent`, `ex2_frattiniSubalgebra_eq_derived`.
- Example `\label{ex5}` (L896–902, L1007): `Ex5TP`, `ex5_e1_isPrincipalIdempotent`,
  `ex5_internalDirectSum_and_socles`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2604_25586

/-! ### 1. Remark L465–471: `P · P` Need Not Be an Ideal -/

section RmkProdNotIdeal

/-- Three-dimensional transposed Poisson algebra over `K` (`Jin_Hong_4_27__arxiv.tex:L465-471`) with
`e₃ · e₃ = e₁`, `[e₁, e₃] = e₁ + e₂`, and `[e₂, e₃] = e₂`. -/
@[ext]
structure RmkProdTP (K : Type*) where
  /-- Coordinate along `e₁`. -/
  x : K
  /-- Coordinate along `e₂`. -/
  y : K
  /-- Coordinate along `e₃`. -/
  z : K

namespace RmkProdTP

instance instNonUnitalCommRing {K : Type*} [CommRing K] : NonUnitalCommRing (RmkProdTP K) where
  add u v := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
  add_assoc _ _ _ := RmkProdTP.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0, 0⟩
  zero_add _ := RmkProdTP.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := RmkProdTP.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul n u := ⟨n • u.x, n • u.y, n • u.z⟩
  nsmul_zero _ := RmkProdTP.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := RmkProdTP.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  neg u := ⟨-u.x, -u.y, -u.z⟩
  zsmul n u := ⟨n • u.x, n • u.y, n • u.z⟩
  zsmul_zero' _ := RmkProdTP.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := RmkProdTP.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := RmkProdTP.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := RmkProdTP.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := RmkProdTP.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  mul u v := ⟨u.z * v.z, 0, 0⟩
  left_distrib _ _ _ := RmkProdTP.ext (mul_add _ _ _) (add_zero 0).symm (add_zero 0).symm
  right_distrib _ _ _ := RmkProdTP.ext (add_mul _ _ _) (add_zero 0).symm (add_zero 0).symm
  zero_mul _ := RmkProdTP.ext (zero_mul _) rfl rfl
  mul_zero _ := RmkProdTP.ext (mul_zero _) rfl rfl
  mul_assoc _ _ _ := RmkProdTP.ext (by
    change 0 * _ = _ * 0
    rw [zero_mul, mul_zero]) rfl rfl
  mul_comm _ _ := RmkProdTP.ext (mul_comm _ _) rfl rfl

instance instModule {K : Type*} [CommRing K] : Module K (RmkProdTP K) where
  smul c u := ⟨c * u.x, c * u.y, c * u.z⟩
  one_smul _ := RmkProdTP.ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := RmkProdTP.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := RmkProdTP.ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := RmkProdTP.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := RmkProdTP.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := RmkProdTP.ext (zero_mul _) (zero_mul _) (zero_mul _)

instance instIsScalarTower {K : Type*} [CommRing K] :
    IsScalarTower K (RmkProdTP K) (RmkProdTP K) where
  smul_assoc c _ _ := RmkProdTP.ext (mul_assoc _ _ _) (mul_zero c).symm (mul_zero c).symm

instance instSMulCommClass {K : Type*} [CommRing K] :
    SMulCommClass K (RmkProdTP K) (RmkProdTP K) where
  smul_comm c _ _ := RmkProdTP.ext (mul_left_comm _ _ _) (mul_zero c) (mul_zero c)

@[simp] theorem zero_x {K : Type*} [CommRing K] : (0 : RmkProdTP K).x = 0 := rfl
@[simp] theorem zero_y {K : Type*} [CommRing K] : (0 : RmkProdTP K).y = 0 := rfl
@[simp] theorem zero_z {K : Type*} [CommRing K] : (0 : RmkProdTP K).z = 0 := rfl
@[simp] theorem add_x {K : Type*} [CommRing K] (u v : RmkProdTP K) : (u + v).x = u.x + v.x := rfl
@[simp] theorem add_y {K : Type*} [CommRing K] (u v : RmkProdTP K) : (u + v).y = u.y + v.y := rfl
@[simp] theorem add_z {K : Type*} [CommRing K] (u v : RmkProdTP K) : (u + v).z = u.z + v.z := rfl
@[simp] theorem neg_x {K : Type*} [CommRing K] (u : RmkProdTP K) : (-u).x = -u.x := rfl
@[simp] theorem neg_y {K : Type*} [CommRing K] (u : RmkProdTP K) : (-u).y = -u.y := rfl
@[simp] theorem neg_z {K : Type*} [CommRing K] (u : RmkProdTP K) : (-u).z = -u.z := rfl
@[simp] theorem smul_x {K : Type*} [CommRing K] (c : K) (u : RmkProdTP K) :
    (c • u).x = c * u.x := rfl
@[simp] theorem smul_y {K : Type*} [CommRing K] (c : K) (u : RmkProdTP K) :
    (c • u).y = c * u.y := rfl
@[simp] theorem smul_z {K : Type*} [CommRing K] (c : K) (u : RmkProdTP K) :
    (c • u).z = c * u.z := rfl
@[simp] theorem nsmul_x {K : Type*} [CommRing K] (n : ℕ) (u : RmkProdTP K) :
    (n • u).x = n • u.x := rfl
@[simp] theorem nsmul_y {K : Type*} [CommRing K] (n : ℕ) (u : RmkProdTP K) :
    (n • u).y = n • u.y := rfl
@[simp] theorem nsmul_z {K : Type*} [CommRing K] (n : ℕ) (u : RmkProdTP K) :
    (n • u).z = n • u.z := rfl
@[simp] theorem mul_x {K : Type*} [CommRing K] (u v : RmkProdTP K) : (u * v).x = u.z * v.z := rfl
@[simp] theorem mul_y {K : Type*} [CommRing K] (u v : RmkProdTP K) : (u * v).y = 0 := rfl
@[simp] theorem mul_z {K : Type*} [CommRing K] (u v : RmkProdTP K) : (u * v).z = 0 := rfl

end RmkProdTP

/-- Lie bracket `[e₁, e₃] = e₁ + e₂`, `[e₂, e₃] = e₂` on `RmkProdTP K`. -/
def rmkProdBr (K : Type*) [CommRing K] : RmkProdTP K →ₗ[K] RmkProdTP K →ₗ[K] RmkProdTP K where
  toFun u :=
    { toFun := fun v ↦ ⟨u.x * v.z - u.z * v.x, (u.x + u.y) * v.z - u.z * (v.x + v.y), 0⟩
      map_add' := fun v₁ v₂ ↦ RmkProdTP.ext (by
            simp
            ring) (by
            simp
            ring) (add_zero 0).symm
      map_smul' := fun c v ↦ RmkProdTP.ext (by
            simp
            ring) (by
            simp
            ring) (mul_zero c).symm }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦
    RmkProdTP.ext (by
          simp
          ring) (by
          simp
          ring) (add_zero 0).symm
  map_smul' c u := LinearMap.ext fun v ↦
    RmkProdTP.ext (by
          simp
          ring) (by
          simp
          ring) (mul_zero c).symm

/-- `rmkProdBr K` is a transposed Poisson bracket on `RmkProdTP K`. -/
theorem rmkProdBr_isTransposedPoissonBracket (K : Type*) [CommRing K] :
    (rmkProdBr K).IsTransposedPoissonBracket := by
  rw [LinearMap.isTransposedPoissonBracket_iff, LinearMap.isLieBracket_iff,
    LinearMap.isTransposedLeibniz_iff]
  refine ⟨⟨fun u ↦ ?_, fun u v w ↦ ?_⟩, fun u v w ↦ ?_⟩
  · refine RmkProdTP.ext ?_ ?_ rfl
    · dsimp [rmkProdBr]
      ring
    · dsimp [rmkProdBr]
      ring
  · refine RmkProdTP.ext ?_ ?_ (by simp [rmkProdBr])
    · simp [rmkProdBr]
      ring
    · simp [rmkProdBr]
      ring
  · refine RmkProdTP.ext ?_ ?_ (by simp [rmkProdBr])
    · simp only [rmkProdBr, LinearMap.coe_mk, AddHom.coe_mk, RmkProdTP.mul_x, RmkProdTP.mul_y,
        RmkProdTP.mul_z, RmkProdTP.nsmul_x, RmkProdTP.add_x]
      ring
    · simp only [rmkProdBr, LinearMap.coe_mk, AddHom.coe_mk, RmkProdTP.mul_x, RmkProdTP.mul_y,
        RmkProdTP.mul_z, RmkProdTP.nsmul_y, RmkProdTP.add_y]
      ring

/-- **Remark (L465–471)**: in `RmkProdTP K`, `P · P = K ∙ e₁`, and `P · P` is not an ideal of `P`.
-/
theorem rmkProd_mul_top_not_ideal (K : Type*) [Field K] :
    bilinSpan (LinearMap.mul K (RmkProdTP K)) ⊤ ⊤ = (K ∙ (⟨1, 0, 0⟩ : RmkProdTP K)) ∧
      ¬ ∃ I : DialgebraIdeal (LinearMap.mul K (RmkProdTP K)) (rmkProdBr K),
          I.toSubmodule = bilinSpan (LinearMap.mul K (RmkProdTP K)) ⊤ ⊤ := by
  have hspan : bilinSpan (LinearMap.mul K (RmkProdTP K)) ⊤ ⊤ =
      (K ∙ (⟨1, 0, 0⟩ : RmkProdTP K)) := by
    refine le_antisymm ?_ ?_
    · rw [bilinSpan_le_iff]
      intro u _ v _
      rw [Submodule.mem_span_singleton]
      refine ⟨u.z * v.z, RmkProdTP.ext ?_ ?_ ?_⟩
      · simp
      · simp
      · simp
    · rw [Submodule.span_singleton_le_iff_mem]
      have heq : (⟨1, 0, 0⟩ : RmkProdTP K) =
          LinearMap.mul K (RmkProdTP K) ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ := by
        ext
        · simp
        · rfl
        · rfl
      rw [heq]
      exact apply_mem_bilinSpan trivial trivial
  refine ⟨hspan, ?_⟩
  rintro ⟨I, hI⟩
  have he1 : (⟨1, 0, 0⟩ : RmkProdTP K) ∈ I := by
    rw [← DialgebraIdeal.mem_toSubmodule, hI, hspan]
    exact Submodule.mem_span_singleton_self _
  have hbr := I.br_mem_right ⟨0, 0, 1⟩ he1
  rw [← DialgebraIdeal.mem_toSubmodule, hI, hspan, Submodule.mem_span_singleton] at hbr
  rcases hbr with ⟨c, hc⟩
  have hy := congr_arg RmkProdTP.y hc
  simp [rmkProdBr] at hy

end RmkProdNotIdeal

/-! ### 2. `Ex2TP`: Remark L509–515 and Example 4.10 (`\label{ex2}`, L381–388, L853–859, L965) -/

section Ex2

/-- Two-dimensional transposed Poisson algebra over `K` (`Jin_Hong_4_27__arxiv.tex:L509-515`,
`L853-859`) with `e₁ · e₁ = e₂` and `[e₁, e₂] = e₂`. -/
@[ext]
structure Ex2TP (K : Type*) where
  /-- Coordinate along `e₁`. -/
  x : K
  /-- Coordinate along `e₂`. -/
  y : K

namespace Ex2TP

instance instNonUnitalCommRing {K : Type*} [CommRing K] : NonUnitalCommRing (Ex2TP K) where
  add u v := ⟨u.x + v.x, u.y + v.y⟩
  add_assoc _ _ _ := Ex2TP.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0⟩
  zero_add _ := Ex2TP.ext (zero_add _) (zero_add _)
  add_zero _ := Ex2TP.ext (add_zero _) (add_zero _)
  nsmul n u := ⟨n • u.x, n • u.y⟩
  nsmul_zero _ := Ex2TP.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Ex2TP.ext (succ_nsmul _ _) (succ_nsmul _ _)
  neg u := ⟨-u.x, -u.y⟩
  zsmul n u := ⟨n • u.x, n • u.y⟩
  zsmul_zero' _ := Ex2TP.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := Ex2TP.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Ex2TP.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Ex2TP.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Ex2TP.ext (add_comm _ _) (add_comm _ _)
  mul u v := ⟨0, u.x * v.x⟩
  left_distrib _ _ _ := Ex2TP.ext (add_zero 0).symm (mul_add _ _ _)
  right_distrib _ _ _ := Ex2TP.ext (add_zero 0).symm (add_mul _ _ _)
  zero_mul _ := Ex2TP.ext rfl (zero_mul _)
  mul_zero _ := Ex2TP.ext rfl (mul_zero _)
  mul_assoc _ _ _ := Ex2TP.ext rfl (by
    change 0 * _ = _ * 0
    rw [zero_mul, mul_zero])
  mul_comm _ _ := Ex2TP.ext rfl (mul_comm _ _)

instance instModule {K : Type*} [CommRing K] : Module K (Ex2TP K) where
  smul c u := ⟨c * u.x, c * u.y⟩
  one_smul _ := Ex2TP.ext (one_mul _) (one_mul _)
  mul_smul _ _ _ := Ex2TP.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := Ex2TP.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := Ex2TP.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := Ex2TP.ext (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := Ex2TP.ext (zero_mul _) (zero_mul _)

instance instIsScalarTower {K : Type*} [CommRing K] :
    IsScalarTower K (Ex2TP K) (Ex2TP K) where
  smul_assoc c _ _ := Ex2TP.ext (mul_zero c).symm (mul_assoc _ _ _)

instance instSMulCommClass {K : Type*} [CommRing K] :
    SMulCommClass K (Ex2TP K) (Ex2TP K) where
  smul_comm c _ _ := Ex2TP.ext (mul_zero c) (mul_left_comm _ _ _)

@[simp] theorem zero_x {K : Type*} [CommRing K] : (0 : Ex2TP K).x = 0 := rfl
@[simp] theorem zero_y {K : Type*} [CommRing K] : (0 : Ex2TP K).y = 0 := rfl
@[simp] theorem add_x {K : Type*} [CommRing K] (u v : Ex2TP K) : (u + v).x = u.x + v.x := rfl
@[simp] theorem add_y {K : Type*} [CommRing K] (u v : Ex2TP K) : (u + v).y = u.y + v.y := rfl
@[simp] theorem neg_x {K : Type*} [CommRing K] (u : Ex2TP K) : (-u).x = -u.x := rfl
@[simp] theorem neg_y {K : Type*} [CommRing K] (u : Ex2TP K) : (-u).y = -u.y := rfl
@[simp] theorem sub_x {K : Type*} [CommRing K] (u v : Ex2TP K) : (u - v).x = u.x - v.x := by
  rw [sub_eq_add_neg, add_x, neg_x, sub_eq_add_neg]
@[simp] theorem sub_y {K : Type*} [CommRing K] (u v : Ex2TP K) : (u - v).y = u.y - v.y := by
  rw [sub_eq_add_neg, add_y, neg_y, sub_eq_add_neg]
@[simp] theorem smul_x {K : Type*} [CommRing K] (c : K) (u : Ex2TP K) :
    (c • u).x = c * u.x := rfl
@[simp] theorem smul_y {K : Type*} [CommRing K] (c : K) (u : Ex2TP K) :
    (c • u).y = c * u.y := rfl
@[simp] theorem nsmul_x {K : Type*} [CommRing K] (n : ℕ) (u : Ex2TP K) :
    (n • u).x = n • u.x := rfl
@[simp] theorem nsmul_y {K : Type*} [CommRing K] (n : ℕ) (u : Ex2TP K) :
    (n • u).y = n • u.y := rfl
@[simp] theorem mul_x {K : Type*} [CommRing K] (u v : Ex2TP K) : (u * v).x = 0 := rfl
@[simp] theorem mul_y {K : Type*} [CommRing K] (u v : Ex2TP K) : (u * v).y = u.x * v.x := rfl

/-- Coordinate linear equivalence `Ex2TP K ≃ₗ[K] (Fin 2 → K)`. -/
def finEquiv (K : Type*) [CommRing K] : Ex2TP K ≃ₗ[K] (Fin 2 → K) where
  toFun u := ![u.x, u.y]
  invFun f := ⟨f 0, f 1⟩
  map_add' _ _ := by
    ext i
    fin_cases i
    · rfl
    · rfl
  map_smul' _ _ := by
    ext i
    fin_cases i
    · rfl
    · rfl
  left_inv _ := rfl
  right_inv f := by
    ext i
    fin_cases i
    · rfl
    · rfl

instance instFiniteDimensional {K : Type*} [Field K] : FiniteDimensional K (Ex2TP K) :=
  LinearEquiv.finiteDimensional (finEquiv K).symm

theorem finrank_eq_two (K : Type*) [Field K] : Module.finrank K (Ex2TP K) = 2 := by
  rw [LinearEquiv.finrank_eq (finEquiv K), Module.finrank_fin_fun]

end Ex2TP

/-- Lie bracket `[e₁, e₂] = e₂` on `Ex2TP K`. -/
def ex2Br (K : Type*) [CommRing K] : Ex2TP K →ₗ[K] Ex2TP K →ₗ[K] Ex2TP K where
  toFun u :=
    { toFun := fun v ↦ ⟨0, u.x * v.y - u.y * v.x⟩
      map_add' := fun _ _ ↦ Ex2TP.ext (add_zero 0).symm (by
            dsimp
            ring)
      map_smul' := fun c _ ↦ Ex2TP.ext (mul_zero c).symm (by
            dsimp
            ring) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Ex2TP.ext (add_zero 0).symm (by
        dsimp
        ring)
  map_smul' c _ := LinearMap.ext fun _ ↦ Ex2TP.ext (mul_zero c).symm (by
        dsimp
        ring)

/-- `ex2Br K` is a transposed Poisson bracket on `Ex2TP K`. -/
theorem ex2Br_isTransposedPoissonBracket (K : Type*) [CommRing K] :
    (ex2Br K).IsTransposedPoissonBracket := by
  rw [LinearMap.isTransposedPoissonBracket_iff, LinearMap.isLieBracket_iff,
    LinearMap.isTransposedLeibniz_iff]
  refine ⟨⟨fun _ ↦ Ex2TP.ext rfl (by
      dsimp [ex2Br]
      ring),
    fun _ _ _ ↦ Ex2TP.ext (by simp [ex2Br]) (by
      simp [ex2Br]
      ring)⟩,
    fun _ _ _ ↦ Ex2TP.ext (by simp [ex2Br]) (by
      simp [ex2Br]
      ring)⟩

/-- **Remark (L509–515)**: in `Ex2TP K`, `E_P^L(e₁) = K ∙ e₁`, which is not a subalgebra of `P`. -/
theorem ex2_engelL_e1_not_subalgebra (K : Type*) [Field K] :
    engelL (ex2Br K) (⟨1, 0⟩ : Ex2TP K) = (K ∙ (⟨1, 0⟩ : Ex2TP K)) ∧
      ¬ ∃ S : DialgebraSubalgebra (LinearMap.mul K (Ex2TP K)) (ex2Br K),
          S.toSubmodule = engelL (ex2Br K) (⟨1, 0⟩ : Ex2TP K) := by
  have hpow : ∀ (k : ℕ) (v : Ex2TP K),
      (leftBrOp (ex2Br K) ⟨1, 0⟩ ^ (k + 1)) v = ⟨0, v.y⟩ := by
    intro k
    induction k with
    | zero =>
      intro v
      rw [pow_one, leftBrOp_apply]
      ext
      · rfl
      · dsimp [ex2Br]
        ring
    | succ k ihk =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, ihk v, leftBrOp_apply]
      ext
      · rfl
      · dsimp [ex2Br]
        ring
  have hengel : engelL (ex2Br K) (⟨1, 0⟩ : Ex2TP K) = (K ∙ (⟨1, 0⟩ : Ex2TP K)) := by
    ext v
    rw [mem_engelL, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨v.x, Ex2TP.ext ?_ ?_⟩
      · simp
      · have hy0 : v.y = 0 := by
          have hstep : (leftBrOp (ex2Br K) ⟨1, 0⟩ ^ (k + 1)) v = 0 := by
            rw [pow_succ', mul_apply_eq_comp, hk, map_zero]
          rw [hpow k v] at hstep
          exact congr_arg Ex2TP.y hstep
        simp [hy0]
    · rintro ⟨c, rfl⟩
      refine ⟨1, ?_⟩
      rw [hpow 0]
      ext
      · rfl
      · simp
  refine ⟨hengel, ?_⟩
  rintro ⟨S, hS⟩
  have he1 : (⟨1, 0⟩ : Ex2TP K) ∈ S := by
    rw [← DialgebraSubalgebra.mem_toSubmodule, hS, hengel]
    exact Submodule.mem_span_singleton_self _
  have hmul := S.mul_mem he1 he1
  rw [← DialgebraSubalgebra.mem_toSubmodule, hS, hengel, Submodule.mem_span_singleton] at hmul
  rcases hmul with ⟨c, hc⟩
  have hy := congr_arg Ex2TP.y hc
  simp at hy

/-- Ideal `K ∙ e₂` inside `Ex2TP K`. -/
def ex2IdealE2 (K : Type*) [CommRing K] :
    DialgebraIdeal (LinearMap.mul K (Ex2TP K)) (ex2Br K) where
  toSubmodule := K ∙ (⟨0, 1⟩ : Ex2TP K)
  mul_mem_left' p {v} _ := Submodule.mem_span_singleton.mpr
    ⟨p.x * v.x, Ex2TP.ext (by simp) (by simp)⟩
  mul_mem_right' {v} p _ := Submodule.mem_span_singleton.mpr
    ⟨v.x * p.x, Ex2TP.ext (by simp) (by simp)⟩
  br_mem_left' p {v} _ := Submodule.mem_span_singleton.mpr
    ⟨p.x * v.y - p.y * v.x, Ex2TP.ext (by simp [ex2Br]) (by simp [ex2Br])⟩
  br_mem_right' {v} p _ := Submodule.mem_span_singleton.mpr
    ⟨v.x * p.y - v.y * p.x, Ex2TP.ext (by simp [ex2Br]) (by simp [ex2Br])⟩

/-- **Example `\label{ex2}` (L381–388)**: `Ex2TP K` is supersolvable (`0 < K e₂ < P`), showing the
converse of Proposition `\ref{nil-supersol}` fails. -/
theorem ex2_isSupersolvable (K : Type*) [Field K] :
    IsSupersolvable (LinearMap.mul K (Ex2TP K)) (ex2Br K) := by
  rw [isSupersolvable_def]
  have hdim := Ex2TP.finrank_eq_two K
  let flagNat : ℕ → DialgebraIdeal (LinearMap.mul K (Ex2TP K)) (ex2Br K)
    | 0 => ⊥
    | 1 => ex2IdealE2 K
    | _ + 2 => ⊤
  have he2_ne : (⟨0, 1⟩ : Ex2TP K) ≠ 0 := fun h ↦ one_ne_zero (congr_arg Ex2TP.y h)
  have hdim1 : Module.finrank K ↥(ex2IdealE2 K).toSubmodule = 1 :=
    finrank_span_singleton he2_ne
  have hdim2 : Module.finrank K
      ↥(⊤ : DialgebraIdeal (LinearMap.mul K (Ex2TP K)) (ex2Br K)).toSubmodule = 2 := by
    rw [DialgebraIdeal.toSubmodule_top, finrank_top, hdim]
  refine ⟨fun i ↦ flagNat i.val, rfl, ?_, ?_, ?_⟩
  · change flagNat (Module.finrank K (Ex2TP K)) = ⊤
    rw [hdim]
  · intro i j hij
    have hi : i.val < 3 := by omega
    have hj : j.val < 3 := by omega
    have hij_val : i.val < j.val := hij
    have hlt01 : (⊥ : DialgebraIdeal (LinearMap.mul K (Ex2TP K)) (ex2Br K)) < ex2IdealE2 K := by
      refine lt_of_le_of_ne bot_le fun h ↦ he2_ne ?_
      have hm : (⟨0, 1⟩ : Ex2TP K) ∈ (ex2IdealE2 K).toSubmodule :=
        Submodule.mem_span_singleton_self _
      rw [← h, DialgebraIdeal.toSubmodule_bot] at hm
      exact (Submodule.mem_bot K).mp hm
    have hlt12 : ex2IdealE2 K < ⊤ := by
      refine lt_of_le_of_ne le_top fun h ↦ ?_
      have hm : (⟨1, 0⟩ : Ex2TP K) ∈ (ex2IdealE2 K).toSubmodule := by
        rw [h, DialgebraIdeal.toSubmodule_top]
        trivial
      rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
      have hx := congr_arg Ex2TP.x hc
      simp at hx
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi1
    · rcases (show j.val = 1 ∨ j.val = 2 by omega) with hj1 | hj2
      · change flagNat i.val < flagNat j.val
        rw [hi0, hj1]
        exact hlt01
      · change flagNat i.val < flagNat j.val
        rw [hi0, hj2]
        exact hlt01.trans hlt12
    · have hj2 : j.val = 2 := by omega
      change flagNat i.val < flagNat j.val
      rw [hi1, hj2]
      exact hlt12
  · intro i
    have hi : i.val < 3 := by omega
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h0 | h1 | h2
    · change Module.finrank K ↥(flagNat i.val).toSubmodule = i.val
      rw [h0, DialgebraIdeal.toSubmodule_bot, finrank_bot]
    · change Module.finrank K ↥(flagNat i.val).toSubmodule = i.val
      rw [h1]
      exact hdim1
    · change Module.finrank K ↥(flagNat i.val).toSubmodule = i.val
      rw [h2]
      exact hdim2

/-- **Example 4.10 (`\label{ex2}`, L853–859)**: the unique maximal subalgebra of `Ex2TP K` is
`(ex2IdealE2 K).toSubalgebra` (`K ∙ e₂`), which is an ideal, yet `Ex2TP K` is not nilpotent. -/
theorem ex2_unique_coatom_and_not_nilpotent (K : Type*) [Field K] :
    (∀ M : DialgebraSubalgebra (LinearMap.mul K (Ex2TP K)) (ex2Br K),
      IsCoatom M ↔ M = (ex2IdealE2 K).toSubalgebra) ∧
      ¬ IsDialgebraNilpotent (LinearMap.mul K (Ex2TP K)) (ex2Br K) ⊤ := by
  have he2_ne : (⟨0, 1⟩ : Ex2TP K) ≠ 0 := fun h ↦ one_ne_zero (congr_arg Ex2TP.y h)
  have hE2_coatom : IsCoatom (ex2IdealE2 K).toSubalgebra := by
    refine ⟨fun htop ↦ ?_, fun T hT ↦ ?_⟩
    · have hm : (⟨1, 0⟩ : Ex2TP K) ∈ (ex2IdealE2 K).toSubmodule := by
        change (⟨1, 0⟩ : Ex2TP K) ∈ (ex2IdealE2 K).toSubalgebra
        rw [htop]
        exact DialgebraSubalgebra.mem_top _
      rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
      have hx := congr_arg Ex2TP.x hc
      simp at hx
    · have hlt_dim := Submodule.finrank_lt_finrank_of_lt hT
      have hle_dim : Module.finrank K ↥T.toSubmodule ≤ 2 := by
        rw [← Ex2TP.finrank_eq_two K]
        exact Submodule.finrank_le _
      have hdim1 : Module.finrank K ↥(ex2IdealE2 K).toSubalgebra.toSubmodule = 1 :=
        finrank_span_singleton he2_ne
      have hT_dim : Module.finrank K ↥T.toSubmodule = Module.finrank K (Ex2TP K) := by
        rw [Ex2TP.finrank_eq_two K]
        omega
      apply DialgebraSubalgebra.toSubmodule_injective
      rw [DialgebraSubalgebra.toSubmodule_top]
      exact Submodule.eq_top_of_finrank_eq hT_dim
  have hall_le : ∀ M : DialgebraSubalgebra (LinearMap.mul K (Ex2TP K)) (ex2Br K),
      M ≠ ⊤ → M ≤ (ex2IdealE2 K).toSubalgebra := by
    intro M hM u hu
    by_contra hu_not
    have hux_ne : u.x ≠ 0 := by
      intro hx0
      apply hu_not
      change u ∈ K ∙ (⟨0, 1⟩ : Ex2TP K)
      rw [Submodule.mem_span_singleton]
      exact ⟨u.y, Ex2TP.ext (by simp [hx0]) (by simp)⟩
    have hv : (⟨1, u.x⁻¹ * u.y⟩ : Ex2TP K) ∈ M := by
      have heq : (⟨1, u.x⁻¹ * u.y⟩ : Ex2TP K) = u.x⁻¹ • u :=
        Ex2TP.ext (inv_mul_cancel₀ hux_ne).symm rfl
      rw [heq]
      exact M.smul_mem u.x⁻¹ hu
    have he2_M : (⟨0, 1⟩ : Ex2TP K) ∈ M := by
      have heq : (⟨0, 1⟩ : Ex2TP K) = (⟨1, u.x⁻¹ * u.y⟩ : Ex2TP K) * ⟨1, u.x⁻¹ * u.y⟩ :=
        Ex2TP.ext rfl (one_mul 1).symm
      rw [heq]
      exact M.mul_mem hv hv
    have he1_M : (⟨1, 0⟩ : Ex2TP K) ∈ M := by
      have heq : (⟨1, 0⟩ : Ex2TP K) =
          ⟨1, u.x⁻¹ * u.y⟩ - (u.x⁻¹ * u.y) • (⟨0, 1⟩ : Ex2TP K) :=
        Ex2TP.ext (by simp) (by simp)
      rw [heq]
      exact M.sub_mem hv (M.smul_mem _ he2_M)
    apply hM
    ext w
    simp only [DialgebraSubalgebra.mem_top, iff_true]
    have hw_eq : w = w.x • (⟨1, 0⟩ : Ex2TP K) + w.y • (⟨0, 1⟩ : Ex2TP K) :=
      Ex2TP.ext (by simp) (by simp)
    rw [hw_eq]
    exact M.add_mem (M.smul_mem w.x he1_M) (M.smul_mem w.y he2_M)
  refine ⟨fun M ↦ ⟨fun hM ↦ ?_, fun h ↦ h ▸ hE2_coatom⟩, ?_⟩
  · have hle := hall_le M hM.1
    by_contra hne
    exact hE2_coatom.1 (hM.2 _ (lt_of_le_of_ne hle hne))
  · intro hnil
    have he2_in : ∀ k : ℕ, (⟨0, 1⟩ : Ex2TP K) ∈
        lowerCentralSeries (LinearMap.mul K (Ex2TP K)) (ex2Br K) ⊤ k := by
      intro k
      induction k with
      | zero =>
        rw [lowerCentralSeries_zero]
        exact Submodule.mem_top
      | succ k ihk =>
        rw [lowerCentralSeries_succ]
        refine Submodule.mem_iSup_of_mem (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ?_
        simp only [Nat.sub_zero, lowerCentralSeries_zero]
        have heq : (⟨0, 1⟩ : Ex2TP K) = ex2Br K ⟨1, 0⟩ ⟨0, 1⟩ :=
          Ex2TP.ext rfl (by
                dsimp [ex2Br]
                ring)
        rw [heq]
        exact Submodule.mem_sup_right (apply_mem_bilinSpan trivial ihk)
    rcases isDialgebraNilpotent_iff.mp hnil with ⟨m, hm⟩
    have hmem := he2_in m
    rw [hm] at hmem
    exact he2_ne ((Submodule.mem_bot K).mp hmem)

/-- **L965 Sharpness Witness (`\label{ex2}`)**: in `Ex2TP K`, `F(P) = P^1 = K ∙ e₂`, yet `Ex2TP K`
is not nilpotent (showing Lie-nilpotency cannot be dropped in Theorem 4.21 `\ref{FP-Pnil}`). -/
theorem ex2_frattiniSubalgebra_eq_derived (K : Type*) [Field K] :
    (frattiniSubalgebra (LinearMap.mul K (Ex2TP K)) (ex2Br K)).toSubmodule =
        lowerCentralSeries (LinearMap.mul K (Ex2TP K)) (ex2Br K) ⊤ 1 ∧
      lowerCentralSeries (LinearMap.mul K (Ex2TP K)) (ex2Br K) ⊤ 1 =
        (K ∙ (⟨0, 1⟩ : Ex2TP K)) := by
  obtain ⟨huniq, _⟩ := ex2_unique_coatom_and_not_nilpotent K
  have hFP : (frattiniSubalgebra (LinearMap.mul K (Ex2TP K)) (ex2Br K)).toSubmodule =
      (K ∙ (⟨0, 1⟩ : Ex2TP K)) := by
    ext x
    simp only [DialgebraSubalgebra.mem_toSubmodule, mem_frattiniSubalgebra, huniq, forall_eq]
    rfl
  have hP1 : lowerCentralSeries (LinearMap.mul K (Ex2TP K)) (ex2Br K) ⊤ 1 =
      (K ∙ (⟨0, 1⟩ : Ex2TP K)) := by
    refine le_antisymm ?_ ?_
    · rw [lowerCentralSeries_one]
      refine sup_le ?_ ?_
      · rw [bilinSpan_le_iff]
        intro u _ v _
        rw [Submodule.mem_span_singleton]
        exact ⟨u.x * v.x, Ex2TP.ext (by simp) (by simp)⟩
      · rw [bilinSpan_le_iff]
        intro u _ v _
        rw [Submodule.mem_span_singleton]
        exact ⟨u.x * v.y - u.y * v.x, Ex2TP.ext (by simp [ex2Br]) (by
              dsimp [ex2Br]
              simp)⟩
    · rw [ ← hFP ]
      exact frattiniSubalgebra_le_derived _ _
  exact ⟨hFP.trans hP1.symm, hP1⟩

end Ex2

/-! ### 3. Example 3.11 (`L721-727`): `Nil(P) = Nil_A(P) = K e₁ ⊕ K e₃` -/

section Ex311

/-- Three-dimensional Lie-nilpotent transposed Poisson algebra over `K` (Example 3.11,
`Jin_Hong_4_27__arxiv.tex:L721-727`) with `e₁ · e₂ = e₁`, `e₂ · e₂ = e₂`, `e₂ · e₃ = e₃`, and
`[e₁, e₂] = e₃`. -/
@[ext]
structure Ex311TP (K : Type*) where
  /-- Coordinate along `e₁`. -/
  x : K
  /-- Coordinate along `e₂`. -/
  y : K
  /-- Coordinate along `e₃`. -/
  z : K

namespace Ex311TP

instance instNonUnitalCommRing {K : Type*} [CommRing K] : NonUnitalCommRing (Ex311TP K) where
  add u v := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
  add_assoc _ _ _ := Ex311TP.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0, 0⟩
  zero_add _ := Ex311TP.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := Ex311TP.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul n u := ⟨n • u.x, n • u.y, n • u.z⟩
  nsmul_zero _ := Ex311TP.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Ex311TP.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  neg u := ⟨-u.x, -u.y, -u.z⟩
  zsmul n u := ⟨n • u.x, n • u.y, n • u.z⟩
  zsmul_zero' _ := Ex311TP.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := Ex311TP.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Ex311TP.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Ex311TP.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Ex311TP.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  mul u v := ⟨u.x * v.y + u.y * v.x, u.y * v.y, u.y * v.z + u.z * v.y⟩
  left_distrib u v w := Ex311TP.ext
    (by
      change u.x * (v.y + w.y) + u.y * (v.x + w.x) =
        (u.x * v.y + u.y * v.x) + (u.x * w.y + u.y * w.x)
      ring)
    (mul_add _ _ _)
    (by
      change u.y * (v.z + w.z) + u.z * (v.y + w.y) =
        (u.y * v.z + u.z * v.y) + (u.y * w.z + u.z * w.y)
      ring)
  right_distrib u v w := Ex311TP.ext
    (by
      change (u.x + v.x) * w.y + (u.y + v.y) * w.x =
        (u.x * w.y + u.y * w.x) + (v.x * w.y + v.y * w.x)
      ring)
    (add_mul _ _ _)
    (by
      change (u.y + v.y) * w.z + (u.z + v.z) * w.y =
        (u.y * w.z + u.z * w.y) + (v.y * w.z + v.z * w.y)
      ring)
  zero_mul u := Ex311TP.ext
    (by
      change 0 * u.y + 0 * u.x = 0
      ring)
    (zero_mul _)
    (by
      change 0 * u.z + 0 * u.y = 0
      ring)
  mul_zero u := Ex311TP.ext
    (by
      change u.x * 0 + u.y * 0 = 0
      ring)
    (mul_zero _)
    (by
      change u.y * 0 + u.z * 0 = 0
      ring)
  mul_assoc u v w := Ex311TP.ext
    (by
      change (u.x * v.y + u.y * v.x) * w.y + (u.y * v.y) * w.x =
        u.x * (v.y * w.y) + u.y * (v.x * w.y + v.y * w.x)
      ring)
    (mul_assoc _ _ _)
    (by
      change (u.y * v.y) * w.z + (u.y * v.z + u.z * v.y) * w.y =
        u.y * (v.y * w.z + v.z * w.y) + u.z * (v.y * w.y)
      ring)
  mul_comm u v := Ex311TP.ext
    (by
      change u.x * v.y + u.y * v.x = v.x * u.y + v.y * u.x
      ring)
    (mul_comm _ _)
    (by
      change u.y * v.z + u.z * v.y = v.y * u.z + v.z * u.y
      ring)

instance instModule {K : Type*} [CommRing K] : Module K (Ex311TP K) where
  smul c u := ⟨c * u.x, c * u.y, c * u.z⟩
  one_smul _ := Ex311TP.ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := Ex311TP.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := Ex311TP.ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := Ex311TP.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := Ex311TP.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := Ex311TP.ext (zero_mul _) (zero_mul _) (zero_mul _)

instance instIsScalarTower {K : Type*} [CommRing K] :
    IsScalarTower K (Ex311TP K) (Ex311TP K) where
  smul_assoc c u v := Ex311TP.ext
    (by
      change (c * u.x) * v.y + (c * u.y) * v.x = c * (u.x * v.y + u.y * v.x)
      ring)
    (mul_assoc _ _ _)
    (by
      change (c * u.y) * v.z + (c * u.z) * v.y = c * (u.y * v.z + u.z * v.y)
      ring)

instance instSMulCommClass {K : Type*} [CommRing K] :
    SMulCommClass K (Ex311TP K) (Ex311TP K) where
  smul_comm c u v := Ex311TP.ext
    (by
      change c * (u.x * v.y + u.y * v.x) = u.x * (c * v.y) + u.y * (c * v.x)
      ring)
    (mul_left_comm _ _ _)
    (by
      change c * (u.y * v.z + u.z * v.y) = u.y * (c * v.z) + u.z * (c * v.y)
      ring)

@[simp] theorem zero_x {K : Type*} [CommRing K] : (0 : Ex311TP K).x = 0 := rfl
@[simp] theorem zero_y {K : Type*} [CommRing K] : (0 : Ex311TP K).y = 0 := rfl
@[simp] theorem zero_z {K : Type*} [CommRing K] : (0 : Ex311TP K).z = 0 := rfl
@[simp] theorem add_x {K : Type*} [CommRing K] (u v : Ex311TP K) : (u + v).x = u.x + v.x := rfl
@[simp] theorem add_y {K : Type*} [CommRing K] (u v : Ex311TP K) : (u + v).y = u.y + v.y := rfl
@[simp] theorem add_z {K : Type*} [CommRing K] (u v : Ex311TP K) : (u + v).z = u.z + v.z := rfl
@[simp] theorem neg_x {K : Type*} [CommRing K] (u : Ex311TP K) : (-u).x = -u.x := rfl
@[simp] theorem neg_y {K : Type*} [CommRing K] (u : Ex311TP K) : (-u).y = -u.y := rfl
@[simp] theorem neg_z {K : Type*} [CommRing K] (u : Ex311TP K) : (-u).z = -u.z := rfl
@[simp] theorem smul_x {K : Type*} [CommRing K] (c : K) (u : Ex311TP K) :
    (c • u).x = c * u.x := rfl
@[simp] theorem smul_y {K : Type*} [CommRing K] (c : K) (u : Ex311TP K) :
    (c • u).y = c * u.y := rfl
@[simp] theorem smul_z {K : Type*} [CommRing K] (c : K) (u : Ex311TP K) :
    (c • u).z = c * u.z := rfl
@[simp] theorem nsmul_x {K : Type*} [CommRing K] (n : ℕ) (u : Ex311TP K) :
    (n • u).x = n • u.x := rfl
@[simp] theorem nsmul_y {K : Type*} [CommRing K] (n : ℕ) (u : Ex311TP K) :
    (n • u).y = n • u.y := rfl
@[simp] theorem nsmul_z {K : Type*} [CommRing K] (n : ℕ) (u : Ex311TP K) :
    (n • u).z = n • u.z := rfl
@[simp] theorem mul_x {K : Type*} [CommRing K] (u v : Ex311TP K) :
    (u * v).x = u.x * v.y + u.y * v.x := rfl
@[simp] theorem mul_y {K : Type*} [CommRing K] (u v : Ex311TP K) :
    (u * v).y = u.y * v.y := rfl
@[simp] theorem mul_z {K : Type*} [CommRing K] (u v : Ex311TP K) :
    (u * v).z = u.y * v.z + u.z * v.y := rfl

/-- Coordinate linear equivalence `Ex311TP K ≃ₗ[K] (Fin 3 → K)`. -/
def finEquiv (K : Type*) [CommRing K] : Ex311TP K ≃ₗ[K] (Fin 3 → K) where
  toFun u := ![u.x, u.y, u.z]
  invFun f := ⟨f 0, f 1, f 2⟩
  map_add' _ _ := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  map_smul' _ _ := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  left_inv _ := rfl
  right_inv f := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl

instance instFiniteDimensional {K : Type*} [Field K] : FiniteDimensional K (Ex311TP K) :=
  LinearEquiv.finiteDimensional (finEquiv K).symm

end Ex311TP

/-- Lie bracket `[e₁, e₂] = e₃` on `Ex311TP K`. -/
def ex311Br (K : Type*) [CommRing K] : Ex311TP K →ₗ[K] Ex311TP K →ₗ[K] Ex311TP K where
  toFun u :=
    { toFun := fun v ↦ ⟨0, 0, u.x * v.y - u.y * v.x⟩
      map_add' := fun _ _ ↦ Ex311TP.ext (add_zero 0).symm (add_zero 0).symm (by
            dsimp
            ring)
      map_smul' := fun c _ ↦ Ex311TP.ext (mul_zero c).symm (mul_zero c).symm (by
            dsimp
            ring) }
  map_add' _ _ := LinearMap.ext fun _ ↦
    Ex311TP.ext (add_zero 0).symm (add_zero 0).symm (by
          dsimp
          ring)
  map_smul' c _ := LinearMap.ext fun _ ↦
    Ex311TP.ext (mul_zero c).symm (mul_zero c).symm (by
          dsimp
          ring)

/-- `ex311Br K` is a transposed Poisson bracket on `Ex311TP K`. -/
theorem ex311Br_isTransposedPoissonBracket (K : Type*) [CommRing K] :
    (ex311Br K).IsTransposedPoissonBracket := by
  rw [LinearMap.isTransposedPoissonBracket_iff, LinearMap.isLieBracket_iff,
    LinearMap.isTransposedLeibniz_iff]
  refine ⟨⟨fun _ ↦ Ex311TP.ext (by simp [ex311Br]) (by simp [ex311Br]) (by
      simp [ex311Br]
      ring),
    fun _ _ _ ↦ Ex311TP.ext (by simp [ex311Br]) (by simp [ex311Br]) (by
      simp [ex311Br])⟩,
    fun _ _ _ ↦ Ex311TP.ext (by simp [ex311Br]) (by simp [ex311Br]) (by
      simp [ex311Br, two_nsmul]
      ring)⟩

/-- **Example 3.11 (L721–727)**: `Ex311TP K` is Lie-nilpotent and satisfies
`Nil(P) = Nil_A(P) = (K ∙ e₁) ⊔ (K ∙ e₃)`. -/
theorem ex311_nilRadical_eq_assocNilRadical (K : Type*) [Field K] [NeZero (2 : K)] :
    IsLieNilpotent (ex311Br K) ⊤ ∧
      (nilRadical (LinearMap.mul K (Ex311TP K)) (ex311Br K)).toSubmodule =
        assocNilRadical K (Ex311TP K) ∧
      assocNilRadical K (Ex311TP K) =
        (K ∙ (⟨1, 0, 0⟩ : Ex311TP K)) ⊔ (K ∙ (⟨0, 0, 1⟩ : Ex311TP K)) := by
  have hLie : IsLieNilpotent (ex311Br K) ⊤ := by
    refine isLieNilpotent_iff.mpr ⟨2, eq_bot_iff.mpr ?_⟩
    rw [lieLowerCentralSeries_succ, bilinSpan_le_iff]
    intro u _ v hv
    rw [lieLowerCentralSeries_succ, lieLowerCentralSeries_zero] at hv
    refine bilinSpan_induction (motive := fun w ↦ ex311Br K u w ∈ ⊥) hv ?_
      (by simp)
      (fun a b ha hb ↦ by
        rw [map_add]
        exact Submodule.add_mem _ ha hb)
      (fun c a ha ↦ by
        rw [map_smul]
        exact Submodule.smul_mem _ c ha)
    intro a _ b _
    rw [Submodule.mem_bot]
    refine Ex311TP.ext (by simp [ex311Br]) (by simp [ex311Br]) (by
      simp [ex311Br])
  have hnil_eq := nilRadical_toSubmodule_eq_assocNilRadical
    (ex311Br_isTransposedPoissonBracket K) hLie
  refine ⟨hLie, hnil_eq, ?_⟩
  ext u
  rw [mem_assocNilRadical_iff_isNilpotent]
  constructor
  · rintro ⟨k, hk⟩
    have hy_pow : ∀ m : ℕ, ((leftMulOp K u ^ m) ⟨0, 1, 0⟩).y = u.y ^ m := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, one_apply_eq_self, pow_zero]
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp, leftMulOp_apply]
        change u.y * ((leftMulOp K u ^ m) ⟨0, 1, 0⟩).y = u.y ^ (m + 1)
        rw [ihm, pow_succ']
    have hyk : u.y ^ k = 0 := by
      rw [← hy_pow k, hk, LinearMap.zero_apply, Ex311TP.zero_y]
    have hy0 : u.y = 0 := by
      by_contra hne
      exact pow_ne_zero k hne hyk
    have hu_eq : u = u.x • (⟨1, 0, 0⟩ : Ex311TP K) + u.z • (⟨0, 0, 1⟩ : Ex311TP K) :=
      Ex311TP.ext (by simp) (by simp [hy0]) (by simp)
    rw [hu_eq]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨u.x, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨u.z, rfl⟩)
  · intro hu
    rcases Submodule.mem_sup.mp hu with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv₁ with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv₂ with ⟨c, rfl⟩
    refine ⟨2, LinearMap.ext fun w ↦ ?_⟩
    rw [pow_two, mul_apply_eq_comp, leftMulOp_apply, leftMulOp_apply, LinearMap.zero_apply]
    refine Ex311TP.ext (by simp) (by simp) (by simp)

end Ex311

/-! ### 4. Example 4.5 (`\label{ex0}`, L774–785): Coinciding Frattini Bounds -/

section Ex0

/-- Three-dimensional nilpotent transposed Poisson algebra over `K` (Example 4.5 `\label{ex0}`,
`Jin_Hong_4_27__arxiv.tex:L774-785`) with `e₂ · e₂ = e₃` and `[e₁, e₂] = e₃`. -/
@[ext]
structure Ex0TP (K : Type*) where
  /-- Coordinate along `e₁`. -/
  x : K
  /-- Coordinate along `e₂`. -/
  y : K
  /-- Coordinate along `e₃`. -/
  z : K

namespace Ex0TP

instance instNonUnitalCommRing {K : Type*} [CommRing K] : NonUnitalCommRing (Ex0TP K) where
  add u v := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
  add_assoc _ _ _ := Ex0TP.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0, 0⟩
  zero_add _ := Ex0TP.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := Ex0TP.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul n u := ⟨n • u.x, n • u.y, n • u.z⟩
  nsmul_zero _ := Ex0TP.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Ex0TP.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  neg u := ⟨-u.x, -u.y, -u.z⟩
  zsmul n u := ⟨n • u.x, n • u.y, n • u.z⟩
  zsmul_zero' _ := Ex0TP.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := Ex0TP.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Ex0TP.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Ex0TP.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Ex0TP.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  mul u v := ⟨0, 0, u.y * v.y⟩
  left_distrib _ _ _ := Ex0TP.ext (add_zero 0).symm (add_zero 0).symm (mul_add _ _ _)
  right_distrib _ _ _ := Ex0TP.ext (add_zero 0).symm (add_zero 0).symm (add_mul _ _ _)
  zero_mul _ := Ex0TP.ext rfl rfl (zero_mul _)
  mul_zero _ := Ex0TP.ext rfl rfl (mul_zero _)
  mul_assoc _ _ _ := Ex0TP.ext rfl rfl (by
    change 0 * _ = _ * 0
    rw [zero_mul, mul_zero])
  mul_comm _ _ := Ex0TP.ext rfl rfl (mul_comm _ _)

instance instModule {K : Type*} [CommRing K] : Module K (Ex0TP K) where
  smul c u := ⟨c * u.x, c * u.y, c * u.z⟩
  one_smul _ := Ex0TP.ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := Ex0TP.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := Ex0TP.ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := Ex0TP.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := Ex0TP.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := Ex0TP.ext (zero_mul _) (zero_mul _) (zero_mul _)

instance instIsScalarTower {K : Type*} [CommRing K] :
    IsScalarTower K (Ex0TP K) (Ex0TP K) where
  smul_assoc c _ _ := Ex0TP.ext (mul_zero c).symm (mul_zero c).symm (mul_assoc _ _ _)

instance instSMulCommClass {K : Type*} [CommRing K] :
    SMulCommClass K (Ex0TP K) (Ex0TP K) where
  smul_comm c _ _ := Ex0TP.ext (mul_zero c) (mul_zero c) (mul_left_comm _ _ _)

@[simp] theorem zero_x {K : Type*} [CommRing K] : (0 : Ex0TP K).x = 0 := rfl
@[simp] theorem zero_y {K : Type*} [CommRing K] : (0 : Ex0TP K).y = 0 := rfl
@[simp] theorem zero_z {K : Type*} [CommRing K] : (0 : Ex0TP K).z = 0 := rfl
@[simp] theorem add_x {K : Type*} [CommRing K] (u v : Ex0TP K) : (u + v).x = u.x + v.x := rfl
@[simp] theorem add_y {K : Type*} [CommRing K] (u v : Ex0TP K) : (u + v).y = u.y + v.y := rfl
@[simp] theorem add_z {K : Type*} [CommRing K] (u v : Ex0TP K) : (u + v).z = u.z + v.z := rfl
@[simp] theorem neg_x {K : Type*} [CommRing K] (u : Ex0TP K) : (-u).x = -u.x := rfl
@[simp] theorem neg_y {K : Type*} [CommRing K] (u : Ex0TP K) : (-u).y = -u.y := rfl
@[simp] theorem neg_z {K : Type*} [CommRing K] (u : Ex0TP K) : (-u).z = -u.z := rfl
@[simp] theorem smul_x {K : Type*} [CommRing K] (c : K) (u : Ex0TP K) :
    (c • u).x = c * u.x := rfl
@[simp] theorem smul_y {K : Type*} [CommRing K] (c : K) (u : Ex0TP K) :
    (c • u).y = c * u.y := rfl
@[simp] theorem smul_z {K : Type*} [CommRing K] (c : K) (u : Ex0TP K) :
    (c • u).z = c * u.z := rfl
@[simp] theorem nsmul_x {K : Type*} [CommRing K] (n : ℕ) (u : Ex0TP K) :
    (n • u).x = n • u.x := rfl
@[simp] theorem nsmul_y {K : Type*} [CommRing K] (n : ℕ) (u : Ex0TP K) :
    (n • u).y = n • u.y := rfl
@[simp] theorem nsmul_z {K : Type*} [CommRing K] (n : ℕ) (u : Ex0TP K) :
    (n • u).z = n • u.z := rfl
@[simp] theorem mul_x {K : Type*} [CommRing K] (u v : Ex0TP K) : (u * v).x = 0 := rfl
@[simp] theorem mul_y {K : Type*} [CommRing K] (u v : Ex0TP K) : (u * v).y = 0 := rfl
@[simp] theorem mul_z {K : Type*} [CommRing K] (u v : Ex0TP K) : (u * v).z = u.y * v.y := rfl

end Ex0TP

/-- Lie bracket `[e₁, e₂] = e₃` on `Ex0TP K`. -/
def ex0Br (K : Type*) [CommRing K] : Ex0TP K →ₗ[K] Ex0TP K →ₗ[K] Ex0TP K where
  toFun u :=
    { toFun := fun v ↦ ⟨0, 0, u.x * v.y - u.y * v.x⟩
      map_add' := fun _ _ ↦ Ex0TP.ext (add_zero 0).symm (add_zero 0).symm (by
            dsimp
            ring)
      map_smul' := fun c _ ↦ Ex0TP.ext (mul_zero c).symm (mul_zero c).symm (by
            dsimp
            ring) }
  map_add' _ _ := LinearMap.ext fun _ ↦
    Ex0TP.ext (add_zero 0).symm (add_zero 0).symm (by
          dsimp
          ring)
  map_smul' c _ := LinearMap.ext fun _ ↦
    Ex0TP.ext (mul_zero c).symm (mul_zero c).symm (by
          dsimp
          ring)

/-- `ex0Br K` is a transposed Poisson bracket on `Ex0TP K`. -/
theorem ex0Br_isTransposedPoissonBracket (K : Type*) [CommRing K] :
    (ex0Br K).IsTransposedPoissonBracket := by
  rw [LinearMap.isTransposedPoissonBracket_iff, LinearMap.isLieBracket_iff,
    LinearMap.isTransposedLeibniz_iff]
  refine ⟨⟨fun _ ↦ Ex0TP.ext (by simp [ex0Br]) (by simp [ex0Br]) (by
      simp [ex0Br]
      ring),
    fun _ _ _ ↦ Ex0TP.ext (by simp [ex0Br]) (by simp [ex0Br]) (by
      simp [ex0Br])⟩,
    fun _ _ _ ↦ Ex0TP.ext (by simp [ex0Br]) (by simp [ex0Br]) (by
      simp [ex0Br])⟩

/-- **Example 4.5 (`\label{ex0}`, L774–785)**: `Ex0TP K` is nilpotent and satisfies
`Ann_P(P) ∩ P^1 = F(P) = φ(P) = P^1 = K ∙ e₃ ≠ ⊥`. -/
theorem ex0_frattini_bounds_coincide (K : Type*) [Field K] [NeZero (2 : K)] :
    IsDialgebraNilpotent (LinearMap.mul K (Ex0TP K)) (ex0Br K) ⊤ ∧
      annihilator (LinearMap.mul K (Ex0TP K)) (ex0Br K) ⊤ ⊓
          lowerCentralSeries (LinearMap.mul K (Ex0TP K)) (ex0Br K) ⊤ 1 =
        (K ∙ (⟨0, 0, 1⟩ : Ex0TP K)) ∧
      (frattiniSubalgebra (LinearMap.mul K (Ex0TP K)) (ex0Br K)).toSubmodule =
        (K ∙ (⟨0, 0, 1⟩ : Ex0TP K)) ∧
      (frattiniIdeal (LinearMap.mul K (Ex0TP K)) (ex0Br K)).toSubmodule =
        (K ∙ (⟨0, 0, 1⟩ : Ex0TP K)) ∧
      lowerCentralSeries (LinearMap.mul K (Ex0TP K)) (ex0Br K) ⊤ 1 =
        (K ∙ (⟨0, 0, 1⟩ : Ex0TP K)) ∧
      (K ∙ (⟨0, 0, 1⟩ : Ex0TP K)) ≠ ⊥ := by
  have hB := ex0Br_isTransposedPoissonBracket K
  have hP1 : lowerCentralSeries (LinearMap.mul K (Ex0TP K)) (ex0Br K) ⊤ 1 =
      (K ∙ (⟨0, 0, 1⟩ : Ex0TP K)) := by
    refine le_antisymm ?_ ?_
    · rw [lowerCentralSeries_one]
      refine sup_le ?_ ?_
      · rw [bilinSpan_le_iff]
        intro u _ v _
        rw [Submodule.mem_span_singleton]
        exact ⟨u.y * v.y, Ex0TP.ext (by simp) (by simp) (by simp)⟩
      · rw [bilinSpan_le_iff]
        intro u _ v _
        rw [Submodule.mem_span_singleton]
        exact ⟨u.x * v.y - u.y * v.x,
          Ex0TP.ext (by simp [ex0Br]) (by simp [ex0Br]) (by simp [ex0Br])⟩
    · rw [Submodule.span_singleton_le_iff_mem, lowerCentralSeries_one]
      have heq : (⟨0, 0, 1⟩ : Ex0TP K) =
          LinearMap.mul K (Ex0TP K) ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ :=
        Ex0TP.ext rfl rfl (one_mul 1).symm
      rw [heq]
      exact Submodule.mem_sup_left (apply_mem_bilinSpan trivial trivial)
  have hAnn_ge : (K ∙ (⟨0, 0, 1⟩ : Ex0TP K)) ≤
      annihilator (LinearMap.mul K (Ex0TP K)) (ex0Br K) ⊤ := by
    rw [Submodule.span_singleton_le_iff_mem, mem_annihilator]
    intro p _
    refine ⟨Ex0TP.ext (by simp) (by simp) (by simp), Ex0TP.ext (by simp) (by simp) (by simp),
      Ex0TP.ext rfl rfl (by
            dsimp [ex0Br]
            ring),
      Ex0TP.ext rfl rfl (by
            dsimp [ex0Br]
            ring)⟩
  have hnil : IsDialgebraNilpotent (LinearMap.mul K (Ex0TP K)) (ex0Br K) ⊤ := by
    refine isDialgebraNilpotent_iff.mpr ⟨2, eq_bot_iff.mpr ?_⟩
    have hsucc := lowerCentralSeries_succ_eq hB
      (⊤ : DialgebraSubalgebra (LinearMap.mul K (Ex0TP K)) (ex0Br K)) 1
    rw [DialgebraSubalgebra.toSubmodule_top, hP1] at hsucc
    rw [hsucc]
    refine sup_le ?_ ?_
    · rw [bilinSpan_le_iff]
      intro p _ z hz
      rw [(mem_annihilator.mp (hAnn_ge hz) p trivial).2.1]
      exact Submodule.zero_mem _
    · rw [bilinSpan_le_iff]
      intro p _ z hz
      rw [(mem_annihilator.mp (hAnn_ge hz) p trivial).2.2.2]
      exact Submodule.zero_mem _
  have hFP : (frattiniSubalgebra (LinearMap.mul K (Ex0TP K)) (ex0Br K)).toSubmodule =
      (K ∙ (⟨0, 0, 1⟩ : Ex0TP K)) :=
    (frattiniSubalgebra_eq_derived_of_nilpotent hB hnil).trans hP1
  have hPhi : (frattiniIdeal (LinearMap.mul K (Ex0TP K)) (ex0Br K)).toSubmodule =
      (K ∙ (⟨0, 0, 1⟩ : Ex0TP K)) := by
    rw [← DialgebraIdeal.toSubalgebra_toSubmodule,
      frattiniIdeal_toSubalgebra_eq_frattiniSubalgebra_of_nilpotent hB hnil, hFP]
  have hinf : annihilator (LinearMap.mul K (Ex0TP K)) (ex0Br K) ⊤ ⊓
      lowerCentralSeries (LinearMap.mul K (Ex0TP K)) (ex0Br K) ⊤ 1 =
      (K ∙ (⟨0, 0, 1⟩ : Ex0TP K)) := by
    rw [hP1, inf_eq_right]
    exact hAnn_ge
  have hne : (K ∙ (⟨0, 0, 1⟩ : Ex0TP K)) ≠ ⊥ := by
    intro hbot
    have hm : (⟨0, 0, 1⟩ : Ex0TP K) ∈ (⊥ : Submodule K (Ex0TP K)) :=
      hbot ▸ Submodule.mem_span_singleton_self _
    have hz := congr_arg Ex0TP.z ((Submodule.mem_bot K).mp hm)
    exact one_ne_zero hz
  exact ⟨hnil, hinf, hFP, hPhi, hP1, hne⟩

end Ex0

/-! ### 5. Example 4.14 (`\label{ex5}`, L896–902, L1007): Principal Idempotent & Zero Socle -/

section Ex5

/-- Two-dimensional transposed Poisson algebra over `K` (Example 4.14 `\label{ex5}`,
`Jin_Hong_4_27__arxiv.tex:L896-902`, `L1007`) with `e₁ · e₁ = e₁` and trivial Lie bracket `0`. -/
@[ext]
structure Ex5TP (K : Type*) where
  /-- Coordinate along `e₁`. -/
  x : K
  /-- Coordinate along `e₂`. -/
  y : K

namespace Ex5TP

instance instNonUnitalCommRing {K : Type*} [CommRing K] : NonUnitalCommRing (Ex5TP K) where
  add u v := ⟨u.x + v.x, u.y + v.y⟩
  add_assoc _ _ _ := Ex5TP.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0⟩
  zero_add _ := Ex5TP.ext (zero_add _) (zero_add _)
  add_zero _ := Ex5TP.ext (add_zero _) (add_zero _)
  nsmul n u := ⟨n • u.x, n • u.y⟩
  nsmul_zero _ := Ex5TP.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Ex5TP.ext (succ_nsmul _ _) (succ_nsmul _ _)
  neg u := ⟨-u.x, -u.y⟩
  zsmul n u := ⟨n • u.x, n • u.y⟩
  zsmul_zero' _ := Ex5TP.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := Ex5TP.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Ex5TP.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Ex5TP.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Ex5TP.ext (add_comm _ _) (add_comm _ _)
  mul u v := ⟨u.x * v.x, 0⟩
  left_distrib _ _ _ := Ex5TP.ext (mul_add _ _ _) (add_zero 0).symm
  right_distrib _ _ _ := Ex5TP.ext (add_mul _ _ _) (add_zero 0).symm
  zero_mul _ := Ex5TP.ext (zero_mul _) rfl
  mul_zero _ := Ex5TP.ext (mul_zero _) rfl
  mul_assoc _ _ _ := Ex5TP.ext (mul_assoc _ _ _) rfl
  mul_comm _ _ := Ex5TP.ext (mul_comm _ _) rfl

instance instModule {K : Type*} [CommRing K] : Module K (Ex5TP K) where
  smul c u := ⟨c * u.x, c * u.y⟩
  one_smul _ := Ex5TP.ext (one_mul _) (one_mul _)
  mul_smul _ _ _ := Ex5TP.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := Ex5TP.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := Ex5TP.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := Ex5TP.ext (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := Ex5TP.ext (zero_mul _) (zero_mul _)

instance instIsScalarTower {K : Type*} [CommRing K] :
    IsScalarTower K (Ex5TP K) (Ex5TP K) where
  smul_assoc c _ _ := Ex5TP.ext (mul_assoc _ _ _) (mul_zero c).symm

instance instSMulCommClass {K : Type*} [CommRing K] :
    SMulCommClass K (Ex5TP K) (Ex5TP K) where
  smul_comm c _ _ := Ex5TP.ext (mul_left_comm _ _ _) (mul_zero c)

@[simp] theorem zero_x {K : Type*} [CommRing K] : (0 : Ex5TP K).x = 0 := rfl
@[simp] theorem zero_y {K : Type*} [CommRing K] : (0 : Ex5TP K).y = 0 := rfl
@[simp] theorem add_x {K : Type*} [CommRing K] (u v : Ex5TP K) : (u + v).x = u.x + v.x := rfl
@[simp] theorem add_y {K : Type*} [CommRing K] (u v : Ex5TP K) : (u + v).y = u.y + v.y := rfl
@[simp] theorem neg_x {K : Type*} [CommRing K] (u : Ex5TP K) : (-u).x = -u.x := rfl
@[simp] theorem neg_y {K : Type*} [CommRing K] (u : Ex5TP K) : (-u).y = -u.y := rfl
@[simp] theorem smul_x {K : Type*} [CommRing K] (c : K) (u : Ex5TP K) :
    (c • u).x = c * u.x := rfl
@[simp] theorem smul_y {K : Type*} [CommRing K] (c : K) (u : Ex5TP K) :
    (c • u).y = c * u.y := rfl
@[simp] theorem nsmul_x {K : Type*} [CommRing K] (n : ℕ) (u : Ex5TP K) :
    (n • u).x = n • u.x := rfl
@[simp] theorem nsmul_y {K : Type*} [CommRing K] (n : ℕ) (u : Ex5TP K) :
    (n • u).y = n • u.y := rfl
@[simp] theorem mul_x {K : Type*} [CommRing K] (u v : Ex5TP K) : (u * v).x = u.x * v.x := rfl
@[simp] theorem mul_y {K : Type*} [CommRing K] (u v : Ex5TP K) : (u * v).y = 0 := rfl

/-- Coordinate linear equivalence `Ex5TP K ≃ₗ[K] (Fin 2 → K)`. -/
def finEquiv (K : Type*) [CommRing K] : Ex5TP K ≃ₗ[K] (Fin 2 → K) where
  toFun u := ![u.x, u.y]
  invFun f := ⟨f 0, f 1⟩
  map_add' _ _ := by
    ext i
    fin_cases i
    · rfl
    · rfl
  map_smul' _ _ := by
    ext i
    fin_cases i
    · rfl
    · rfl
  left_inv _ := rfl
  right_inv f := by
    ext i
    fin_cases i
    · rfl
    · rfl

instance instFiniteDimensional {K : Type*} [Field K] : FiniteDimensional K (Ex5TP K) :=
  LinearEquiv.finiteDimensional (finEquiv K).symm

theorem finrank_eq_two (K : Type*) [Field K] : Module.finrank K (Ex5TP K) = 2 := by
  rw [LinearEquiv.finrank_eq (finEquiv K), Module.finrank_fin_fun]

end Ex5TP

/-- Zero bracket on `Ex5TP K` is a trivial transposed Poisson bracket. -/
theorem ex5_zero_isTransposedPoissonBracket (K : Type*) [CommRing K] :
    (0 : Ex5TP K →ₗ[K] Ex5TP K →ₗ[K] Ex5TP K).IsTransposedPoissonBracket := by
  rw [LinearMap.isTransposedPoissonBracket_iff, LinearMap.isLieBracket_iff,
    LinearMap.isTransposedLeibniz_iff]
  exact ⟨⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩, fun _ _ _ ↦ by simp⟩

/-- `Ex5TP K` with zero bracket is a trivial transposed Poisson algebra. -/
theorem ex5_isTrivialTransposedPoisson (K : Type*) [CommRing K] :
    IsTrivialTransposedPoisson K (0 : Ex5TP K →ₗ[K] Ex5TP K →ₗ[K] Ex5TP K) :=
  isTrivialTransposedPoisson_iff.mpr (Or.inr rfl)

/-- **Example 4.14 (`\label{ex5}`, L896–902)**: `e₁ = ⟨1, 0⟩` is a principal idempotent of
`Ex5TP K`. -/
theorem ex5_e1_isPrincipalIdempotent (K : Type*) [Field K] :
    IsPrincipalIdempotent (⟨1, 0⟩ : Ex5TP K) := by
  rw [isPrincipalIdempotent_iff]
  refine ⟨Ex5TP.ext (one_mul 1) rfl, fun h ↦ one_ne_zero (congr_arg Ex5TP.x h), ?_⟩
  intro u hu hu0
  have hux : u.x = 0 := by
    have := congr_arg Ex5TP.x hu0
    simpa using this
  have huy : u.y = 0 := by
    have := congr_arg Ex5TP.y hu.eq
    simpa using this.symm
  exact Ex5TP.ext hux huy

/-- Ideals `K ∙ e₁` and `K ∙ e₂` of `Ex5TP K`. -/
def ex5IdealE1 (K : Type*) [CommRing K] :
    DialgebraIdeal (LinearMap.mul K (Ex5TP K)) 0 where
  toSubmodule := K ∙ (⟨1, 0⟩ : Ex5TP K)
  mul_mem_left' p {v} _ := Submodule.mem_span_singleton.mpr
    ⟨p.x * v.x, Ex5TP.ext (by simp) (by simp)⟩
  mul_mem_right' {v} p _ := Submodule.mem_span_singleton.mpr
    ⟨v.x * p.x, Ex5TP.ext (by simp) (by simp)⟩
  br_mem_left' _ {_} _ := Submodule.zero_mem _
  br_mem_right' {_} _ _ := Submodule.zero_mem _

/-- Ideal `K ∙ e₂` of `Ex5TP K`. -/
def ex5IdealE2 (K : Type*) [CommRing K] :
    DialgebraIdeal (LinearMap.mul K (Ex5TP K)) 0 where
  toSubmodule := K ∙ (⟨0, 1⟩ : Ex5TP K)
  mul_mem_left' p {v} hv := by
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    have h0 : LinearMap.mul K (Ex5TP K) p (c • (⟨0, 1⟩ : Ex5TP K)) = 0 :=
      Ex5TP.ext (by simp) (by simp)
    rw [h0]
    exact Submodule.zero_mem _
  mul_mem_right' {v} p hv := by
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    have h0 : LinearMap.mul K (Ex5TP K) (c • (⟨0, 1⟩ : Ex5TP K)) p = 0 :=
      Ex5TP.ext (by simp) (by simp)
    rw [h0]
    exact Submodule.zero_mem _
  br_mem_left' _ {_} _ := Submodule.zero_mem _
  br_mem_right' {_} _ _ := Submodule.zero_mem _

/-- **Example 4.14 (`\label{ex5}`, L896–902 & L1007)**: the maximal subalgebras of `Ex5TP K` are
`K ∙ e₁` and `K ∙ e₂` (both ideals), `F(P) = φ(P) = ⊥`, `P = (K ∙ e₁) ⊕ Nil(P)` with
`Nil(P) = (1 - e₁) · P = K ∙ e₂`, and `Zsoc(P) = Nil(P) = Ann_P(Soc(P)) = K ∙ e₂`. -/
theorem ex5_internalDirectSum_and_socles (K : Type*) [Field K] [NeZero (2 : K)] :
    (∀ M : DialgebraSubalgebra (LinearMap.mul K (Ex5TP K)) 0,
      IsCoatom M ↔ M = (ex5IdealE1 K).toSubalgebra ∨ M = (ex5IdealE2 K).toSubalgebra) ∧
      frattiniSubalgebra (LinearMap.mul K (Ex5TP K)) 0 = ⊥ ∧
      frattiniIdeal (LinearMap.mul K (Ex5TP K)) 0 = ⊥ ∧
      (zeroSocle (LinearMap.mul K (Ex5TP K)) 0).toSubmodule =
        (K ∙ (⟨0, 1⟩ : Ex5TP K)) ∧
      (nilRadical (LinearMap.mul K (Ex5TP K)) 0).toSubmodule =
        (K ∙ (⟨0, 1⟩ : Ex5TP K)) ∧
      annihilator (LinearMap.mul K (Ex5TP K)) 0
          (socle (LinearMap.mul K (Ex5TP K)) 0).toSubmodule =
        (K ∙ (⟨0, 1⟩ : Ex5TP K)) := by
  have hB := ex5_zero_isTransposedPoissonBracket K
  have he1_ne : (⟨1, 0⟩ : Ex5TP K) ≠ 0 := fun h ↦ one_ne_zero (congr_arg Ex5TP.x h)
  have he2_ne : (⟨0, 1⟩ : Ex5TP K) ≠ 0 := fun h ↦ one_ne_zero (congr_arg Ex5TP.y h)
  have hcoatom_of_dim1 : ∀ S : DialgebraSubalgebra (LinearMap.mul K (Ex5TP K)) 0,
      Module.finrank K ↥S.toSubmodule = 1 → IsCoatom S := by
    intro S hdim1
    refine ⟨fun htop ↦ ?_, fun T hST ↦ ?_⟩
    · rw [htop, DialgebraSubalgebra.toSubmodule_top, finrank_top, Ex5TP.finrank_eq_two K] at hdim1
      omega
    · have hlt := Submodule.finrank_lt_finrank_of_lt hST
      have hle : Module.finrank K ↥T.toSubmodule ≤ 2 := by
        rw [← Ex5TP.finrank_eq_two K]
        exact Submodule.finrank_le _
      have hT2 : Module.finrank K ↥T.toSubmodule = Module.finrank K (Ex5TP K) := by
        rw [Ex5TP.finrank_eq_two K]
        omega
      apply DialgebraSubalgebra.toSubmodule_injective
      rw [DialgebraSubalgebra.toSubmodule_top]
      exact Submodule.eq_top_of_finrank_eq hT2
  have hE1_coatom : IsCoatom (ex5IdealE1 K).toSubalgebra :=
    hcoatom_of_dim1 _ (finrank_span_singleton he1_ne)
  have hE2_coatom : IsCoatom (ex5IdealE2 K).toSubalgebra :=
    hcoatom_of_dim1 _ (finrank_span_singleton he2_ne)
  have hcoatom_iff : ∀ M : DialgebraSubalgebra (LinearMap.mul K (Ex5TP K)) 0,
      IsCoatom M ↔ M = (ex5IdealE1 K).toSubalgebra ∨ M = (ex5IdealE2 K).toSubalgebra := by
    intro M
    constructor
    · intro hM
      by_cases hx_all : ∀ u ∈ M, u.x = 0
      · refine Or.inr ?_
        have hle : M ≤ (ex5IdealE2 K).toSubalgebra := fun u hu ↦
          Submodule.mem_span_singleton.mpr
            ⟨u.y, Ex5TP.ext (by simp [hx_all u hu]) (by simp)⟩
        by_contra hne
        exact hE2_coatom.1 (hM.2 _ (lt_of_le_of_ne hle hne))
      · push Not at hx_all
        obtain ⟨u, huM, hux⟩ := hx_all
        have he1_M : (⟨1, 0⟩ : Ex5TP K) ∈ M := by
          have hu2 : u * u ∈ M := M.mul_mem huM huM
          have heq : (⟨1, 0⟩ : Ex5TP K) = (u.x * u.x)⁻¹ • (u * u) :=
            Ex5TP.ext
              (by
                change 1 = (u.x * u.x)⁻¹ * (u.x * u.x)
                exact (inv_mul_cancel₀ (mul_ne_zero hux hux)).symm)
              (by simp)
          rw [heq]
          exact M.smul_mem _ hu2
        have hE1_le : (ex5IdealE1 K).toSubalgebra ≤ M := by
          intro v hv
          rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
          exact M.smul_mem c he1_M
        refine Or.inl ?_
        by_contra hne
        exact hM.1 (hE1_coatom.2 M (lt_of_le_of_ne hE1_le fun h ↦ hne h.symm))
    · rintro (rfl | rfl)
      · exact hE1_coatom
      · exact hE2_coatom
  have hFP_bot : frattiniSubalgebra (LinearMap.mul K (Ex5TP K)) 0 = ⊥ := by
    ext u
    simp only [mem_frattiniSubalgebra, hcoatom_iff, DialgebraSubalgebra.mem_bot]
    constructor
    · intro h
      have h1 : u ∈ K ∙ (⟨1, 0⟩ : Ex5TP K) := h _ (Or.inl rfl)
      have h2 : u ∈ K ∙ (⟨0, 1⟩ : Ex5TP K) := h _ (Or.inr rfl)
      rcases Submodule.mem_span_singleton.mp h1 with ⟨a, ha⟩
      rcases Submodule.mem_span_singleton.mp h2 with ⟨b, hb⟩
      have huy : u.y = 0 := by
        have := congr_arg Ex5TP.y ha
        simpa using this.symm
      have hux : u.x = 0 := by
        have := congr_arg Ex5TP.x hb
        simpa using this.symm
      exact Ex5TP.ext hux huy
    · rintro rfl _ (rfl | rfl)
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
  have hPhi_bot : frattiniIdeal (LinearMap.mul K (Ex5TP K)) 0 = ⊥ := by
    apply DialgebraIdeal.toSubmodule_injective
    rw [DialgebraIdeal.toSubmodule_bot, eq_bot_iff]
    intro x hx
    have hmem : x ∈ frattiniSubalgebra (LinearMap.mul K (Ex5TP K)) 0 :=
      frattiniIdeal_le_frattiniSubalgebra (LinearMap.mul K (Ex5TP K)) 0 hx
    rw [hFP_bot, DialgebraSubalgebra.mem_bot] at hmem
    exact (Submodule.mem_bot K).mpr hmem
  have hLie : IsLieNilpotent (0 : Ex5TP K →ₗ[K] Ex5TP K →ₗ[K] Ex5TP K) ⊤ :=
    isLieNilpotent_iff.mpr ⟨1, by
      rw [lieLowerCentralSeries_succ, bilinSpan_eq_bot_iff]
      intro _ _ _ _
      rfl⟩
  have hNilA : assocNilRadical K (Ex5TP K) = (K ∙ (⟨0, 1⟩ : Ex5TP K)) := by
    ext u
    rw [mem_assocNilRadical_iff_isNilpotent, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      have hx_pow : ∀ m : ℕ, ((leftMulOp K u ^ m) ⟨1, 0⟩).x = u.x ^ m := by
        intro m
        induction m with
        | zero =>
          rw [pow_zero, one_apply_eq_self, pow_zero]
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp, leftMulOp_apply]
          change u.x * ((leftMulOp K u ^ m) ⟨1, 0⟩).x = u.x ^ (m + 1)
          rw [ihm, pow_succ']
      have hxk : u.x ^ k = 0 := by
        rw [← hx_pow k, hk, LinearMap.zero_apply, Ex5TP.zero_x]
      have hux : u.x = 0 := by
        by_contra hne
        exact pow_ne_zero k hne hxk
      exact ⟨u.y, Ex5TP.ext (by simp [hux]) (by simp)⟩
    · rintro ⟨c, rfl⟩
      refine ⟨1, LinearMap.ext fun w ↦ ?_⟩
      rw [pow_one, leftMulOp_apply, LinearMap.zero_apply]
      exact Ex5TP.ext (by simp) (by simp)
  have hNil := (nilRadical_toSubmodule_eq_assocNilRadical hB hLie).trans hNilA
  have hSoc := zeroSocle_eq_nilRadical_eq_annihilator_socle hB hPhi_bot
  exact ⟨hcoatom_iff, hFP_bot, hPhi_bot, hSoc.1.trans hNil, hNil, hSoc.2.symm.trans hNil⟩

end Ex5

end Papers.arxiv_2604_25586
