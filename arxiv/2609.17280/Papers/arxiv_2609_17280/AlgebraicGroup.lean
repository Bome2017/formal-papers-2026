module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Holtrup, Jeroen Zuiddam, "Concise
   tensors with maximal symmetries", arXiv:2609.17280, https://arxiv.org/abs/2609.17280.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17280.Defs
public import Papers.arxiv_2609_17280.TupleDefs
import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Product
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

/-!
# Stabilizer dimension, Lie algebras, orbit dimension, and degeneration

Formalization of the algebraic-group stabilizer properties for 3-tensors and matrix tuples:
equality of algebraic-group stabilizer dimension and Lie algebra dimension, invariance under
isomorphism, mode permutations, and dimension casts, upper semi-continuity under Zariski
degeneration, and the orbit-stabilizer dimension formula, under standard Lean axioms.

## Main declarations

* `stabDim_eq_finrank_stabLie`, `tupleStabDim_eq_finrank_tupleStabLie`: equality of algebraic
  stabilizer dimension and stabilizer Lie algebra dimension for 3-tensors and matrix tuples.
* `stabDim_eq_of_areTensorIso`, `stabDim_permuteTensor`, `stabDim_castCubeTensor`,
  `tupleStabDim_eq_of_tupleAction`: invariance of stabilizer dimension under group actions, mode
  permutations, and dimension casts.
* `stabDim_le_of_degeneratesTo`: upper semi-continuity of stabilizer dimension under Zariski
  degeneration.
* `stabDim_add_orbitDim`, `stabDim_eq_sub_orbitDim`, `stabilizer_dim_basics`: orbit-stabilizer
  dimension identity and bundled summary of Section 1.1 Lemma (1)–(4).

## Source correspondence

Formalizes Section 1.1 Lemma (1)–(4) and the matrix-tuple stabilizer Lie algebra dimension
identity in Section 1.4 of `arXiv:2609.17280v1`.

-/

public section

open scoped TensorProduct Matrix
open WithConv

namespace Papers.arxiv_2609_17280

/-! ### Lie algebra identification and stabilizer dimension -/

section LieAlgebra

private lemma differential_transport {R H M N : Type*}
    [CommRing R] [CommRing H] [Bialgebra R H] [AddCommGroup M] [Module R M]
    [TauCeti.Comodule R H M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (d : Derivation R H (TauCeti.Bialgebra.CounitAlgebra R H R)) (m : M) :
    (let _ : TauCeti.Comodule R H N := TauCeti.Comodule.Transport e
     TauCeti.Comodule.differential (R := R) (H := H) (M := N) d (e m)) =
      e (TauCeti.Comodule.differential (R := R) (H := H) (M := M) d m) := by
  let _ : TauCeti.Comodule R H N := TauCeti.Comodule.Transport e
  rw [TauCeti.Comodule.differential_apply, TauCeti.Comodule.differential_apply,
    TauCeti.Comodule.transport_coact_apply, LinearEquiv.symm_apply_apply]
  generalize TauCeti.Comodule.coact (R := R) (C := H) m = z
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
      LinearMap.tensorComponent_tmul, map_smul]
  | add _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

private lemma differential_standardComodule (n : ℕ)
    (d : Derivation ℂ (glOneHopfAlgebra n)
      (TauCeti.Bialgebra.CounitAlgebra ℂ (glOneHopfAlgebra n) ℂ))
    (w : Fin n → ℂ) :
    (let _ := TauCeti.GeneralLinear.standardComodule ℂ n
     TauCeti.Comodule.differential (R := ℂ) (H := glOneHopfAlgebra n) (M := Fin n → ℂ) d w) =
      TauCeti.GeneralLinear.tangentMatrix n d *ᵥ w := by
  let _ := TauCeti.GeneralLinear.standardComodule ℂ n
  have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hw, map_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Matrix.mulVec_smul]; congr 1
  rw [TauCeti.Comodule.differential_apply]
  change LinearMap.tensorComponent
      ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf ℂ (glOneHopfAlgebra n) ℂ).toLinearMap ∘ₗ
        d.toLinearMap)
      ((TauCeti.GeneralLinear.standardComodule ℂ n).coact (Pi.single j 1)) = _
  rw [TauCeti.GeneralLinear.standardComodule_coact,
    TauCeti.GeneralLinear.standardCoact_apply_basisFun, map_sum]
  ext i
  simp only [LinearMap.tensorComponent_tmul, LinearMap.comp_apply, Derivation.coeFn_coe,
    Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct, Finset.sum_ite_eq',
    TauCeti.GeneralLinear.tangentMatrix_apply, AlgEquiv.toLinearMap_apply]

private lemma differential_corestrict_gl {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    (n : ℕ) (φ : glOneHopfAlgebra n →ₐc[ℂ] H)
    (d : Derivation ℂ H (TauCeti.Bialgebra.CounitAlgebra ℂ H ℂ)) (w : Fin n → ℂ) :
    (let _ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n φ
     TauCeti.Comodule.differential (R := ℂ) (H := H) (M := Fin n → ℂ) d w) =
      TauCeti.GeneralLinear.tangentMatrix n (TauCeti.derivationComp (B := ℂ) φ d) *ᵥ w := by
  let _ := TauCeti.GeneralLinear.standardComodule ℂ n
  simpa only [differential_standardComodule] using
    TauCeti.Comodule.differential_corestrict (R := ℂ) (H := glOneHopfAlgebra n) (M := Fin n → ℂ)
      φ d w

private noncomputable def glTwoTangentEquiv (n : ℕ) :
    Derivation ℂ (glTwoHopfAlgebra n)
        (TauCeti.Bialgebra.CounitAlgebra ℂ (glTwoHopfAlgebra n) ℂ) ≃ₗ[ℂ]
      (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
  (Derivation.tensorProductLieEquiv (R := ℂ) (B := ℂ)
    (H₁ := glOneHopfAlgebra n) (H₂ := glOneHopfAlgebra n)).toLinearEquiv.trans
    (LinearEquiv.prodCongr
      (TauCeti.GeneralLinear.tangentLinearEquivMatrix (R := ℂ) (B := ℂ) n)
      (TauCeti.GeneralLinear.tangentLinearEquivMatrix (R := ℂ) (B := ℂ) n))

private lemma glTwoTangentEquiv_fst {n : ℕ}
    (d : Derivation ℂ (glTwoHopfAlgebra n)
      (TauCeti.Bialgebra.CounitAlgebra ℂ (glTwoHopfAlgebra n) ℂ)) :
    (glTwoTangentEquiv n d).1 =
      TauCeti.GeneralLinear.tangentMatrix n
        (TauCeti.derivationComp (B := ℂ) (glTwoInclLeft n) d) := by
  simp [glTwoTangentEquiv, glTwoInclLeft_def]

private lemma glTwoTangentEquiv_snd {n : ℕ}
    (d : Derivation ℂ (glTwoHopfAlgebra n)
      (TauCeti.Bialgebra.CounitAlgebra ℂ (glTwoHopfAlgebra n) ℂ)) :
    (glTwoTangentEquiv n d).2 =
      TauCeti.GeneralLinear.tangentMatrix n
        (TauCeti.derivationComp (B := ℂ) (glTwoInclRight n) d) := by
  simp [glTwoTangentEquiv, glTwoInclRight_def]

private noncomputable def glThreeTangentEquiv (n : ℕ) :
    Derivation ℂ (glThreeHopfAlgebra n)
        (TauCeti.Bialgebra.CounitAlgebra ℂ (glThreeHopfAlgebra n) ℂ) ≃ₗ[ℂ]
      (Fin 3 → Matrix (Fin n) (Fin n) ℂ) :=
  let ePair :
      ((Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) × Matrix (Fin n) (Fin n) ℂ) ≃ₗ[ℂ]
        (Fin 3 → Matrix (Fin n) (Fin n) ℂ) :=
    { toFun := fun p ↦ ![p.1.1, p.1.2, p.2]
      invFun := fun X ↦ ((X 0, X 1), X 2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun X ↦ by ext m i j; fin_cases m <;> rfl
      map_add' := fun _ _ ↦ by ext m i j; fin_cases m <;> rfl
      map_smul' := fun _ _ ↦ by ext m i j; fin_cases m <;> rfl }
  ((Derivation.tensorProductLieEquiv (R := ℂ) (B := ℂ)
    (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)).toLinearEquiv.trans
    (LinearEquiv.prodCongr (glTwoTangentEquiv n)
      (TauCeti.GeneralLinear.tangentLinearEquivMatrix (R := ℂ) (B := ℂ) n))).trans ePair

private lemma glThreeTangentEquiv_apply {n : ℕ}
    (d : Derivation ℂ (glThreeHopfAlgebra n)
      (TauCeti.Bialgebra.CounitAlgebra ℂ (glThreeHopfAlgebra n) ℂ)) (m : Fin 3) :
    glThreeTangentEquiv n d m =
      TauCeti.GeneralLinear.tangentMatrix n
        (TauCeti.derivationComp (B := ℂ) (glThreeIncl n m) d) := by
  fin_cases m
  · simp only [glThreeTangentEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LieEquiv.coe_toLinearEquiv, Derivation.tensorProductLieEquiv_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change (glTwoTangentEquiv n (TauCeti.derivationComp (B := ℂ)
      (TauCeti.Bialgebra.TensorProduct.includeLeft (R := ℂ)
        (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)) d)).1 =
      TauCeti.GeneralLinear.tangentMatrix n (TauCeti.derivationComp (B := ℂ) (glThreeIncl n 0) d)
    rw [glTwoTangentEquiv_fst, glThreeIncl_zero_def, TauCeti.derivationComp_comp]; rfl
  · simp only [glThreeTangentEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LieEquiv.coe_toLinearEquiv, Derivation.tensorProductLieEquiv_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change (glTwoTangentEquiv n (TauCeti.derivationComp (B := ℂ)
      (TauCeti.Bialgebra.TensorProduct.includeLeft (R := ℂ)
        (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)) d)).2 =
      TauCeti.GeneralLinear.tangentMatrix n (TauCeti.derivationComp (B := ℂ) (glThreeIncl n 1) d)
    rw [glTwoTangentEquiv_snd, glThreeIncl_one_def, TauCeti.derivationComp_comp]; rfl
  · simp only [glThreeTangentEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LieEquiv.coe_toLinearEquiv, Derivation.tensorProductLieEquiv_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change TauCeti.GeneralLinear.tangentLinearEquivMatrix (R := ℂ) (B := ℂ) n
      (TauCeti.derivationComp (B := ℂ) (TauCeti.Bialgebra.TensorProduct.includeRight (R := ℂ)
        (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)) d) =
      TauCeti.GeneralLinear.tangentMatrix n (TauCeti.derivationComp (B := ℂ) (glThreeIncl n 2) d)
    rw [TauCeti.GeneralLinear.tangentLinearEquivMatrix_apply, glThreeIncl_two_def]

private lemma differential_cubeTensorComodule (n : ℕ)
    (d : Derivation ℂ (glThreeHopfAlgebra n)
      (TauCeti.Bialgebra.CounitAlgebra ℂ (glThreeHopfAlgebra n) ℂ)) (T : CubeTensor n) :
    (let _ := cubeTensorComodule n
     TauCeti.Comodule.differential (R := ℂ) (H := glThreeHopfAlgebra n)
       (M := CubeTensor n) d T) =
      infinitesimalAction (glThreeTangentEquiv n d) T := by
  let c₀ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glThreeIncl n 0)
  let c₁ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glThreeIncl n 1)
  let c₂ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glThreeIncl n 2)
  let c₀₁ := @TauCeti.Comodule.tensor ℂ (glThreeHopfAlgebra n) (Fin n → ℂ) (Fin n → ℂ)
    _ _ _ _ _ c₀ _ _ c₁
  let c₀₁₂ := @TauCeti.Comodule.tensor ℂ (glThreeHopfAlgebra n)
    ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) (Fin n → ℂ) _ _ _ _ _ c₀₁ _ _ c₂
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul, map_smul, infinitesimalAction_tprod]; congr 1
    have hrep : (⨂ₜ[ℂ] m, v m) = cubeTensorEquivTensor n ((v 0 ⊗ₜ[ℂ] v 1) ⊗ₜ[ℂ] v 2) := by
      rw [cubeTensorEquivTensor_tmul]; congr 1; funext m; fin_cases m <;> rfl
    rw [hrep]
    let _ := c₀₁₂
    have htr := differential_transport (R := ℂ) (H := glThreeHopfAlgebra n)
      (cubeTensorEquivTensor n) d ((v 0 ⊗ₜ[ℂ] v 1) ⊗ₜ[ℂ] v 2)
    have h1 := @TauCeti.Comodule.differential_tensor_tmul ℂ (glThreeHopfAlgebra n)
      ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) (Fin n → ℂ) _ _ _ _ _ c₀₁ _ _ c₂ d (v 0 ⊗ₜ[ℂ] v 1) (v 2)
    have h2 := @TauCeti.Comodule.differential_tensor_tmul ℂ (glThreeHopfAlgebra n)
      (Fin n → ℂ) (Fin n → ℂ) _ _ _ _ _ c₀ _ _ c₁ d (v 0) (v 1)
    have hd0 := differential_corestrict_gl n (glThreeIncl n 0) d (v 0)
    have hd1 := differential_corestrict_gl n (glThreeIncl n 1) d (v 1)
    have hd2 := differential_corestrict_gl n (glThreeIncl n 2) d (v 2)
    rw [cubeTensorComodule_def, htr, h1, h2, hd0, hd1, hd2, TensorProduct.add_tmul, map_add,
      map_add, cubeTensorEquivTensor_tmul, cubeTensorEquivTensor_tmul, cubeTensorEquivTensor_tmul]
    simp only [glThreeTangentEquiv_apply]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private lemma differential_matrixTupleComodule (n d : ℕ)
    (δ : Derivation ℂ (glTwoHopfAlgebra n)
      (TauCeti.Bialgebra.CounitAlgebra ℂ (glTwoHopfAlgebra n) ℂ))
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    (let _ := matrixTupleComodule n d
     TauCeti.Comodule.differential (R := ℂ) (H := glTwoHopfAlgebra n)
       (M := Fin d → Matrix (Fin n) (Fin n) ℂ) δ M) =
      tupleInfinitesimalAction (glTwoTangentEquiv n δ) M := by
  let cTriv := TauCeti.Comodule.trivial (R := ℂ) (C := glTwoHopfAlgebra n) (M := Fin d → ℂ)
  let cL := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glTwoInclLeft n)
  let cR := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glTwoInclRight n)
  let cLR := @TauCeti.Comodule.tensor ℂ (glTwoHopfAlgebra n) (Fin n → ℂ) (Fin n → ℂ)
    _ _ _ _ _ cL _ _ cR
  let cAll := @TauCeti.Comodule.tensor ℂ (glTwoHopfAlgebra n)
    (Fin d → ℂ) ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) _ _ _ _ _ cTriv _ _ cLR
  have hT (w : Fin d → ℂ) : (let _ := cTriv
      TauCeti.Comodule.differential (R := ℂ) (H := glTwoHopfAlgebra n) (M := Fin d → ℂ) δ w) =
        0 :=
    @TauCeti.Comodule.differential_eq_zero_of_coact_eq_tmul_one ℂ (glTwoHopfAlgebra n)
      (Fin d → ℂ) _ _ _ _ _ cTriv w rfl δ
  suffices h : ∀ z : (Fin d → ℂ) ⊗[ℂ] ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)),
      (let _ := matrixTupleComodule n d
       TauCeti.Comodule.differential (R := ℂ) (H := glTwoHopfAlgebra n)
         (M := Fin d → Matrix (Fin n) (Fin n) ℂ) δ (tupleEquivTensor n d z)) =
        tupleInfinitesimalAction (glTwoTangentEquiv n δ) (tupleEquivTensor n d z) from
    by simpa only [LinearEquiv.apply_symm_apply] using h ((tupleEquivTensor n d).symm M)
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul w t =>
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      let _ := cAll
      have htr := differential_transport (R := ℂ) (H := glTwoHopfAlgebra n)
        (tupleEquivTensor n d) δ (w ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] v))
      have h1 := @TauCeti.Comodule.differential_tensor_tmul ℂ (glTwoHopfAlgebra n)
        (Fin d → ℂ) ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) _ _ _ _ _ cTriv _ _ cLR δ w (u ⊗ₜ[ℂ] v)
      have h2 := @TauCeti.Comodule.differential_tensor_tmul ℂ (glTwoHopfAlgebra n)
        (Fin n → ℂ) (Fin n → ℂ) _ _ _ _ _ cL _ _ cR δ u v
      rw [matrixTupleComodule_def, htr, h1, h2, hT w, TensorProduct.zero_tmul, zero_add,
        TensorProduct.tmul_add, map_add, differential_corestrict_gl n (glTwoInclLeft n),
        differential_corestrict_gl n (glTwoInclRight n)]
      ext k i j
      simp only [Pi.add_apply, Matrix.add_apply, tupleEquivTensor_tmul,
        tupleInfinitesimalAction_apply, glTwoTangentEquiv_fst, glTwoTangentEquiv_snd,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
  | add _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

/-- **Section 1.1 Lemma (1)**: The algebraic-group stabilizer dimension of a cubic 3-tensor `T`
equals the vector-space dimension of its stabilizer Lie algebra `stabLie T`. -/
theorem stabDim_eq_finrank_stabLie {n : ℕ} (T : CubeTensor n) :
    stabDim T = Module.finrank ℂ (stabLie T) := by
  let _ := cubeTensorComodule n
  let _ : LieRing (Module.End ℂ (CubeTensor n)) := LieRing.ofAssociativeRing
  have _ : Algebra.FiniteType ℂ (glThreeHopfAlgebra n) := algebraFiniteType_glThreeHopfAlgebra n
  have hkrull := TauCeti.Comodule.ringKrullDim_quotient_stabilizerHopfIdeal
    (k := ℂ) (H := glThreeHopfAlgebra n) (M := CubeTensor n) T
  have h1 : (stabDim T : WithBot ℕ∞) =
      (Module.finrank ℂ (LinearMap.ker
        ((TauCeti.Comodule.differential (R := ℂ) (H := glThreeHopfAlgebra n)
          (M := CubeTensor n)).toLinearMap.flip T)) : WithBot ℕ∞) := by
    rw [← ringKrullDim_quotient_stabHopfIdeal_eq T, stabHopfIdeal_def]
    exact hkrull
  have hnat : stabDim T = Module.finrank ℂ (LinearMap.ker
      ((TauCeti.Comodule.differential (R := ℂ) (H := glThreeHopfAlgebra n)
        (M := CubeTensor n)).toLinearMap.flip T)) := by
    exact_mod_cast h1
  rw [hnat]
  refine LinearEquiv.finrank_eq
    { toFun := fun d ↦ ⟨glThreeTangentEquiv n d.1, by
        rw [mem_stabLie_iff, ← differential_cubeTensorComodule]
        exact d.2⟩
      invFun := fun X ↦ ⟨(glThreeTangentEquiv n).symm X.1, by
        change TauCeti.Comodule.differential (R := ℂ) (H := glThreeHopfAlgebra n)
          (M := CubeTensor n) ((glThreeTangentEquiv n).symm X.1) T = 0
        rw [differential_cubeTensorComodule, LinearEquiv.apply_symm_apply]
        exact mem_stabLie_iff.mp X.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun d ↦ Subtype.ext (LinearEquiv.symm_apply_apply _ _)
      right_inv := fun X ↦ Subtype.ext (LinearEquiv.apply_symm_apply _ _) }

/-- **Section 1.4 Lie algebra dimension identity**: The algebraic-group stabilizer dimension of a
matrix tuple `M` equals the vector-space dimension of its stabilizer Lie algebra
`tupleStabLie M`. -/
theorem tupleStabDim_eq_finrank_tupleStabLie {n d : ℕ}
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    tupleStabDim M = Module.finrank ℂ (tupleStabLie M) := by
  let _ := matrixTupleComodule n d
  let _ : LieRing (Module.End ℂ (Fin d → Matrix (Fin n) (Fin n) ℂ)) := LieRing.ofAssociativeRing
  have _ : Algebra.FiniteType ℂ (glTwoHopfAlgebra n) := algebraFiniteType_glTwoHopfAlgebra n
  have hkrull := TauCeti.Comodule.ringKrullDim_quotient_stabilizerHopfIdeal
    (k := ℂ) (H := glTwoHopfAlgebra n) (M := Fin d → Matrix (Fin n) (Fin n) ℂ) M
  have h1 : (tupleStabDim M : WithBot ℕ∞) =
      (Module.finrank ℂ (LinearMap.ker
        ((TauCeti.Comodule.differential (R := ℂ) (H := glTwoHopfAlgebra n)
          (M := Fin d → Matrix (Fin n) (Fin n) ℂ)).toLinearMap.flip M)) : WithBot ℕ∞) := by
    rw [← ringKrullDim_quotient_tupleStabHopfIdeal_eq M, tupleStabHopfIdeal_def]
    exact hkrull
  have hnat : tupleStabDim M = Module.finrank ℂ (LinearMap.ker
      ((TauCeti.Comodule.differential (R := ℂ) (H := glTwoHopfAlgebra n)
        (M := Fin d → Matrix (Fin n) (Fin n) ℂ)).toLinearMap.flip M)) := by
    exact_mod_cast h1
  rw [hnat]
  refine LinearEquiv.finrank_eq
    { toFun := fun δ ↦ ⟨glTwoTangentEquiv n δ.1, by
        rw [tupleStabLie_def]
        change tupleInfinitesimalAction (glTwoTangentEquiv n δ.1) M = 0
        rw [← differential_matrixTupleComodule]
        exact δ.2⟩
      invFun := fun XY ↦ ⟨(glTwoTangentEquiv n).symm XY.1, by
        change TauCeti.Comodule.differential (R := ℂ) (H := glTwoHopfAlgebra n)
          (M := Fin d → Matrix (Fin n) (Fin n) ℂ) ((glTwoTangentEquiv n).symm XY.1) M = 0
        rw [differential_matrixTupleComodule, LinearEquiv.apply_symm_apply]
        have hmem : XY.1 ∈ (tupleInfinitesimalAction.flip M).ker := by
          rw [← tupleStabLie_def]
          exact XY.2
        exact hmem⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun δ ↦ Subtype.ext (LinearEquiv.symm_apply_apply _ _)
      right_inv := fun XY ↦ Subtype.ext (LinearEquiv.apply_symm_apply _ _) }

end LieAlgebra

/-! ### Invariance under isomorphism, mode permutations, casts, and tuple actions -/

section Invariance

private lemma gl_inv_mul_val {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (g : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

private lemma gl_mul_inv_val {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (g : Matrix (Fin n) (Fin n) ℂ) *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma infinitesimalAction_conj {n : ℕ} (g : TensorGroup n)
    (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (T : CubeTensor n) :
    infinitesimalAction
        (fun m ↦ (g m : Matrix (Fin n) (Fin n) ℂ) * X m *
          (((g m)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
        (tensorAction g T) =
      tensorAction g (infinitesimalAction X T) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, tensorAction_tprod, infinitesimalAction_tprod, map_add]
    congr 1
    congr 1
    · congr 1
      · congr 1; funext m
        fin_cases m <;>
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      · congr 1; funext m
        fin_cases m <;>
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · congr 1; funext m
      fin_cases m <;>
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- **Section 1.1 Lemma (3)**: Isomorphic tensors have equal stabilizer dimensions. -/
theorem stabDim_eq_of_areTensorIso {n : ℕ} {S T : CubeTensor n} (h : AreTensorIso S T) :
    stabDim S = stabDim T := by
  rw [areTensorIso_iff] at h
  rcases h with ⟨g, rfl⟩
  rw [stabDim_eq_finrank_stabLie, stabDim_eq_finrank_stabLie]
  symm
  refine LinearEquiv.finrank_eq
    { toFun := fun X ↦
        ⟨fun m ↦ (g m : Matrix (Fin n) (Fin n) ℂ) * X.1 m *
          (((g m)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ),
          by rw [mem_stabLie_iff, infinitesimalAction_conj, mem_stabLie_iff.mp X.2, map_zero]⟩
      invFun := fun Y ↦
        ⟨fun m ↦ (((g m)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          Y.1 m * (g m : Matrix (Fin n) (Fin n) ℂ),
          by
            rw [mem_stabLie_iff]
            have hinv := infinitesimalAction_conj g⁻¹ Y.1 (tensorAction g T)
            simp only [Pi.inv_apply, inv_inv, ← tensorAction_mul, inv_mul_cancel,
              tensorAction_one, LinearEquiv.refl_apply, mem_stabLie_iff.mp Y.2, map_zero] at hinv
            exact hinv⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp
      left_inv := fun X ↦ Subtype.ext <| funext fun m ↦ by
        simp only [Matrix.mul_assoc, gl_inv_mul_val, Matrix.mul_one]
        rw [← Matrix.mul_assoc, gl_inv_mul_val, Matrix.one_mul]
      right_inv := fun Y ↦ Subtype.ext <| funext fun m ↦ by
        simp only [Matrix.mul_assoc, gl_mul_inv_val, Matrix.mul_one]
        rw [← Matrix.mul_assoc, gl_mul_inv_val, Matrix.one_mul] }

private lemma infinitesimalAction_permuteTensor {n : ℕ} (σ : Equiv.Perm (Fin 3))
    (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (T : CubeTensor n) :
    infinitesimalAction (fun m ↦ X (σ.symm m)) (permuteTensor σ T) =
      permuteTensor σ (infinitesimalAction X T) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul, map_smul, map_smul, map_smul]; congr 1
    rw [permuteTensor_tprod, infinitesimalAction_def, infinitesimalAction_def,
      LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    conv_rhs => rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, permuteTensor_tprod]
    congr 1; funext k
    by_cases hkm : k = m
    · subst hkm; simp only [Function.update_self]
    · have hneq : σ.symm k ≠ σ.symm m := fun h ↦ hkm (σ.symm.injective h)
      simp only [Function.update_of_ne hkm, Function.update_of_ne hneq]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- Stabilizer dimension is invariant under mode permutations `σ ∈ S_3`. -/
theorem stabDim_permuteTensor {n : ℕ} (σ : Equiv.Perm (Fin 3)) (T : CubeTensor n) :
    stabDim (permuteTensor σ T) = stabDim T := by
  rw [stabDim_eq_finrank_stabLie, stabDim_eq_finrank_stabLie]
  symm
  refine LinearEquiv.finrank_eq
    { toFun := fun X ↦ ⟨fun m ↦ X.1 (σ.symm m), by
        rw [mem_stabLie_iff, infinitesimalAction_permuteTensor, mem_stabLie_iff.mp X.2, map_zero]⟩
      invFun := fun Y ↦ ⟨fun m ↦ Y.1 (σ m), by
        rw [mem_stabLie_iff]
        have h := infinitesimalAction_permuteTensor σ⁻¹ Y.1 (permuteTensor σ T)
        simp only [← permuteTensor_mul, inv_mul_cancel, permuteTensor_one,
          LinearEquiv.refl_apply, mem_stabLie_iff.mp Y.2, map_zero] at h
        exact h⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun X ↦ Subtype.ext <| funext fun m ↦ by simp
      right_inv := fun Y ↦ Subtype.ext <| funext fun m ↦ by simp }

/-- Stabilizer dimension is invariant under casting along `h : n = m`. -/
theorem stabDim_castCubeTensor {n m : ℕ} (h : n = m) (T : CubeTensor n) :
    stabDim (castCubeTensor h T) = stabDim T := by
  subst h; simp

/-- Tuple stabilizer dimension is invariant under the `GL_n(ℂ) × GL_n(ℂ)` action. -/
theorem tupleStabDim_eq_of_tupleAction {n d : ℕ} (g : MatrixTupleGroup n)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    tupleStabDim (tupleAction g M) = tupleStabDim M := by
  rw [tupleStabDim_eq_finrank_tupleStabLie, tupleStabDim_eq_finrank_tupleStabLie]
  symm
  let g1 : Matrix (Fin n) (Fin n) ℂ := g.1
  let g1i : Matrix (Fin n) (Fin n) ℂ := (g.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)
  let g2 : Matrix (Fin n) (Fin n) ℂ := g.2
  let g2i : Matrix (Fin n) (Fin n) ℂ := (g.2⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)
  have h1l : g1i * g1 = 1 := gl_inv_mul_val g.1
  have h1r : g1 * g1i = 1 := gl_mul_inv_val g.1
  have h2l : g2i * g2 = 1 := gl_inv_mul_val g.2
  have h2r : g2 * g2i = 1 := gl_mul_inv_val g.2
  have h2tr : g2ᵀ * g2iᵀ = 1 := by rw [← Matrix.transpose_mul, h2l, Matrix.transpose_one]
  have h2tl : g2iᵀ * g2ᵀ = 1 := by rw [← Matrix.transpose_mul, h2r, Matrix.transpose_one]
  refine LinearEquiv.finrank_eq
    { toFun := fun XY ↦ ⟨(g1 * XY.1.1 * g1i, g2 * XY.1.2 * g2i), by
        rw [mem_tupleStabLie_iff]; intro i
        simp only [tupleAction_apply]
        have hi := (mem_tupleStabLie_iff.mp XY.2) i
        calc
          g1 * XY.1.1 * g1i * (g1 * M i * g2ᵀ) +
              g1 * M i * g2ᵀ * (g2 * XY.1.2 * g2i)ᵀ
            = g1 * (XY.1.1 * M i + M i * XY.1.2ᵀ) * g2ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
              congr 1
              · rw [← Matrix.mul_assoc g1i g1, h1l, Matrix.one_mul]
              · rw [← Matrix.mul_assoc g2ᵀ g2iᵀ, h2tr, Matrix.one_mul]
          _ = 0 := by rw [hi, Matrix.mul_zero, Matrix.zero_mul]⟩
      invFun := fun XY ↦ ⟨(g1i * XY.1.1 * g1, g2i * XY.1.2 * g2), by
        rw [mem_tupleStabLie_iff]; intro i
        have hi := (mem_tupleStabLie_iff.mp XY.2) i
        simp only [tupleAction_apply] at hi
        calc
          g1i * XY.1.1 * g1 * M i + M i * (g2i * XY.1.2 * g2)ᵀ
            = g1i * (XY.1.1 * (g1 * M i * g2ᵀ) + (g1 * M i * g2ᵀ) * XY.1.2ᵀ) * g2iᵀ := by
              simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
              congr 1
              · rw [h2tr, Matrix.mul_one]
              · rw [← Matrix.mul_assoc g1i g1, h1l, Matrix.one_mul]
          _ = 0 := by rw [hi, Matrix.mul_zero, Matrix.zero_mul]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| Prod.ext
        (by simp [Matrix.mul_add, Matrix.add_mul])
        (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun _ _ ↦ Subtype.ext <| Prod.ext (by simp) (by simp)
      left_inv := fun XY ↦ Subtype.ext <| Prod.ext
        (by simp only [Matrix.mul_assoc, h1l, Matrix.mul_one]; rw [← Matrix.mul_assoc, h1l,
          Matrix.one_mul])
        (by simp only [Matrix.mul_assoc, h2l, Matrix.mul_one]; rw [← Matrix.mul_assoc, h2l,
          Matrix.one_mul])
      right_inv := fun XY ↦ Subtype.ext <| Prod.ext
        (by simp only [Matrix.mul_assoc, h1r, Matrix.mul_one]; rw [← Matrix.mul_assoc, h1r,
          Matrix.one_mul])
        (by simp only [Matrix.mul_assoc, h2r, Matrix.mul_one]; rw [← Matrix.mul_assoc, h2r,
          Matrix.one_mul]) }

end Invariance

/-! ### Coordinate matrices and upper semi-continuity under degeneration -/

section SemiContinuity

private noncomputable def tensorBasis (n : ℕ) : Module.Basis (Fin 3 → Fin n) ℂ (CubeTensor n) :=
  Module.Basis.ofEquivFun (PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin 3 ↦ Fin n))

private lemma tensorBasis_equivFun_apply {n : ℕ} (T : CubeTensor n) (p : Fin 3 → Fin n) :
    (tensorBasis n).equivFun T p = tensorCoord T (p 0) (p 1) (p 2) := by
  have hp : ![p 0, p 1, p 2] = p := by ext m; fin_cases m <;> rfl
  simp [tensorBasis, tensorCoord_def, hp]

private def lieCoordEquiv (n : ℕ) :
    (Fin 3 → Matrix (Fin n) (Fin n) ℂ) ≃ₗ[ℂ] (Fin 3 × Fin n × Fin n → ℂ) where
  toFun X c := X c.1 c.2.1 c.2.2
  invFun x m i j := x (m, i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma lieCoordEquiv_apply {n : ℕ} (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (c : Fin 3 × Fin n × Fin n) : lieCoordEquiv n X c = X c.1 c.2.1 c.2.2 := rfl

private noncomputable def infMatPoly (n : ℕ) :
    Matrix (Fin 3 → Fin n) (Fin 3 × Fin n × Fin n) (MvPolynomial (Fin 3 → Fin n) ℂ) :=
  Matrix.of fun p c ↦ if p c.1 = c.2.1 then MvPolynomial.X (Function.update p c.1 c.2.2) else 0

private noncomputable def infMat {n : ℕ} (T : CubeTensor n) :
    Matrix (Fin 3 → Fin n) (Fin 3 × Fin n × Fin n) ℂ :=
  (infMatPoly n).map (MvPolynomial.eval ((tensorBasis n).equivFun T))

private lemma infMat_mulVecLin {n : ℕ} (T : CubeTensor n) :
    Matrix.mulVecLin (infMat T) =
      (tensorBasis n).equivFun.toLinearMap ∘ₗ
        (infinitesimalAction.flip T) ∘ₗ (lieCoordEquiv n).symm.toLinearMap := by
  apply LinearMap.ext; intro x; ext p
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
    tensorBasis_equivFun_apply, tensorCoord_infinitesimalAction, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, infMat, infMatPoly, Matrix.map_apply, Matrix.of_apply,
    apply_ite (MvPolynomial.eval ((tensorBasis n).equivFun T)), MvPolynomial.eval_X, map_zero,
    Fintype.sum_prod_type, Fin.sum_univ_three, ite_mul, zero_mul]
  have hsum : ∀ (m : Fin 3) (g : Fin n → Fin n → ℂ),
      (∑ a : Fin n, ∑ b : Fin n, if p m = a then g a b else 0) = ∑ b : Fin n, g (p m) b := by
    intro m g
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by simp
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ by
        change tensorCoord T _ _ _ * x (0, p 0, b) = x (0, p 0, b) * tensorCoord T b (p 1) (p 2)
        simp [Function.update_self, Function.update_of_ne, mul_comm]
    · refine Finset.sum_congr rfl fun b _ ↦ by
        change tensorCoord T _ _ _ * x (1, p 1, b) = x (1, p 1, b) * tensorCoord T (p 0) b (p 2)
        simp [Function.update_self, Function.update_of_ne, mul_comm]
  · refine Finset.sum_congr rfl fun b _ ↦ by
      change tensorCoord T _ _ _ * x (2, p 2, b) = x (2, p 2, b) * tensorCoord T (p 0) (p 1) b
      simp [Function.update_self, Function.update_of_ne, mul_comm]

private lemma rank_infMat_eq {n : ℕ} (T : CubeTensor n) :
    (infMat T).rank = Module.finrank ℂ (LinearMap.range (infinitesimalAction.flip T)) := by
  rw [Matrix.rank, infMat_mulVecLin, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top]
  exact LinearEquiv.finrank_eq
    ((tensorBasis n).equivFun.submoduleMap (LinearMap.range (infinitesimalAction.flip T))).symm

private lemma stabDim_add_rank_infMat {n : ℕ} (T : CubeTensor n) :
    stabDim T + (infMat T).rank = 3 * n ^ 2 := by
  rw [stabDim_eq_finrank_stabLie, stabLie_def, rank_infMat_eq, add_comm,
    LinearMap.finrank_range_add_finrank_ker]
  rw [LinearEquiv.finrank_eq (lieCoordEquiv n), Module.finrank_pi, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- **Section 1.1 Lemma (4)**: Stabilizer dimension is upper semi-continuous under Zariski
degeneration: if `S ⊴ T`, then `stabDim T ≤ stabDim S`. -/
theorem stabDim_le_of_degeneratesTo {n : ℕ} {S T : CubeTensor n} (h : DegeneratesTo S T) :
    stabDim T ≤ stabDim S := by
  let _ : TopologicalSpace (CubeTensor n) := Module.zariskiTopology ℂ (CubeTensor n)
  let r : ℕ := (infMat T).rank
  let Z : Set (CubeTensor n) := {X : CubeTensor n | stabDim T ≤ stabDim X}
  have hZ_eq : Z = ⋂ (rIdx : Fin (r + 1) ↪ (Fin 3 → Fin n))
      (cIdx : Fin (r + 1) ↪ (Fin 3 × Fin n × Fin n)),
      {X : CubeTensor n |
        MvPolynomial.eval ((tensorBasis n).equivFun X)
          (((infMatPoly n).submatrix rIdx cIdx).det) = 0} := by
    ext X
    simp only [Z, Set.mem_ofPred_eq, Set.mem_iInter]
    have hX := stabDim_add_rank_infMat X
    have hT := stabDim_add_rank_infMat T
    have hle : stabDim T ≤ stabDim X ↔ (infMat X).rank ≤ r := by
      dsimp only [r]; omega
    rw [hle, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    refine forall_congr' fun rIdx ↦ forall_congr' fun cIdx ↦ ?_
    have hdet : ((infMat X).submatrix rIdx cIdx).det =
        MvPolynomial.eval ((tensorBasis n).equivFun X)
          (((infMatPoly n).submatrix rIdx cIdx).det) := by
      change ((((infMatPoly n).submatrix rIdx cIdx).map
        (MvPolynomial.eval ((tensorBasis n).equivFun X))).det) = _
      exact (RingHom.map_det (MvPolynomial.eval ((tensorBasis n).equivFun X)) _).symm
    rw [hdet]
  have hZ_closed : IsClosed Z := by
    rw [hZ_eq]
    refine isClosed_iInter fun rIdx ↦ isClosed_iInter fun cIdx ↦ ?_
    rw [← isOpen_compl_iff]
    exact Module.isOpen_zariski_principal (tensorBasis n) (((infMatPoly n).submatrix rIdx cIdx).det)
  have horb : tensorOrbit T ⊆ Z := by
    intro X hX
    rw [mem_tensorOrbit_iff] at hX
    rcases hX with ⟨g, rfl⟩
    exact le_of_eq (stabDim_eq_of_areTensorIso (areTensorIso_iff.mpr ⟨g, rfl⟩)).symm
  exact closure_minimal horb hZ_closed (degeneratesTo_iff.mp h)

end SemiContinuity

/-! ### Orbit-stabilizer dimension identity (Lemma (2)) -/

section OrbitDim

private lemma card_le_rank_jacobian_of_algebraicIndependent
    {κ : Type*} [Fintype κ] {m : ℕ}
    (f : Fin m → MvPolynomial κ ℂ) (hf : AlgebraicIndependent ℂ f) :
    m ≤ (Matrix.of fun (i : Fin m) (j : κ) ↦
      algebraMap (MvPolynomial κ ℂ) (FractionRing (MvPolynomial κ ℂ))
        (MvPolynomial.pderiv j (f i))).rank := by
  classical
  let R := MvPolynomial κ ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  -- Extend `Set.range f` to a transcendence basis `u` of `R` inside `Set.range f ∪ Set.range X`.
  let s : Set R := Set.range f
  let t : Set R := s ∪ Set.range (MvPolynomial.X : κ → R)
  have hs_indep : AlgebraicIndepOn ℂ id s := by
    let e : Fin m ≃ s := Equiv.ofBijective (fun i ↦ ⟨f i, ⟨i, rfl⟩⟩)
      ⟨fun a b h ↦ hf.injective (congrArg Subtype.val h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
    have hcomp : ((Subtype.val : s → R) ∘ e) = f := rfl
    have hcomp' : (fun x : s ↦ x.1) = f ∘ e.symm := by
      funext x
      simpa using congrArg (fun k : Fin m → R ↦ k (e.symm x)) hcomp
    change AlgebraicIndependent ℂ (fun x : s ↦ x.1)
    rw [hcomp']
    exact hf.comp e.symm e.symm.injective
  have ht_top : Algebra.adjoin ℂ t = ⊤ := by
    rw [eq_top_iff, ← MvPolynomial.adjoin_range_X (R := ℂ) (σ := κ)]
    exact Algebra.adjoin_mono Set.subset_union_right
  have ht_alg : Algebra.IsAlgebraic (Algebra.adjoin ℂ t) R := by
    refine ⟨fun x ↦ ?_⟩
    have hx : x ∈ Algebra.adjoin ℂ t := ht_top ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : Algebra.adjoin ℂ t)
  obtain ⟨u, hsu, hut, hu_basis⟩ :=
    exists_isTranscendenceBasis_between (R := ℂ) (A := R) s t Set.subset_union_left hs_indep
  -- Compare `#u` with `#κ` using `IsTranscendenceBasis.mvPolynomial`.
  have hX_basis : IsTranscendenceBasis ℂ (MvPolynomial.X : κ → R) :=
    IsTranscendenceBasis.mvPolynomial κ ℂ
  have hu_card_eq : Cardinal.mk u = Cardinal.mk κ := by
    have h := hu_basis.lift_cardinalMk_eq hX_basis
    simpa using h
  have hu_fin : u.Finite :=
    ((Set.finite_range f).union (Set.finite_range (MvPolynomial.X : κ → R))).subset hut
  have hs_fin : s.Finite := Set.finite_range f
  let B : Finset κ := Finset.univ.filter fun j ↦ MvPolynomial.X j ∈ u \ s
  have hB_image : (MvPolynomial.X : κ → R) '' (B : Set κ) = u \ s := by
    ext r
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · rintro ⟨hru, hrns⟩
      rcases hut hru with hrs | ⟨j, rfl⟩
      · exact absurd hrs hrns
      · exact ⟨j, ⟨hru, hrns⟩, rfl⟩
  have hm_add_B : m + B.card = Fintype.card κ := by
    have hs_ncard : s.ncard = m := by
      simpa [s] using Set.ncard_range_of_injective hf.injective
    have hdiff_ncard : (u \ s).ncard = B.card := by
      rw [← hB_image, Set.ncard_image_of_injective _ MvPolynomial.X_injective,
        Set.ncard_coe_finset]
    have hu_ncard : u.ncard = Fintype.card κ := by
      have : Fintype u := hu_fin.fintype
      rw [Set.ncard_eq_toFinset_card' u]
      have hcard := hu_card_eq
      rw [Cardinal.mk_fintype, Cardinal.mk_fintype, ← Set.toFinset_card] at hcard
      exact_mod_cast hcard
    have hsplit : (u \ s).ncard + s.ncard = u.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hsu hu_fin
    omega
  -- Express `u` as the range of `g : Fin m ⊕ B → R`.
  let g : Fin m ⊕ B → R := Sum.elim f (fun j ↦ MvPolynomial.X j.1)
  have hg_range : Set.range g = u := by
    ext r
    simp only [Set.mem_range, g]
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact hsu ⟨i, rfl⟩
      · exact ((Finset.mem_filter.mp j.2).2).1
    · intro hru
      by_cases hrs : r ∈ s
      · rcases hrs with ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
      · have hr : r ∈ u \ s := ⟨hru, hrs⟩
        rw [← hB_image] at hr
        rcases hr with ⟨j, hjB, rfl⟩
        exact ⟨Sum.inr ⟨j, hjB⟩, rfl⟩
  let A₀ : Subalgebra ℂ R := Algebra.adjoin ℂ (Set.range g)
  have hA₀_alg : Algebra.IsAlgebraic A₀ R := by
    have hsub : Algebra.adjoin ℂ (Set.range ((↑) : u → R)) ≤ A₀ := by
      simp only [A₀, Subtype.range_coe, hg_range, le_refl]
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨p, hp0, hpx⟩ := hu_basis.isAlgebraic.isAlgebraic x
    let fSub := Subalgebra.inclusion hsub
    refine ⟨p.map fSub.toRingHom, ?_, ?_⟩
    · intro h0
      exact hp0 (Polynomial.map_injective fSub.toRingHom
        (Subalgebra.inclusion_injective hsub) (by simpa using h0))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpx
  -- Define the row space of the Jacobian matrix and the `B`-coordinate subspace in `κ → K`.
  let J : Matrix (Fin m) κ K := Matrix.of fun i j ↦ ι (MvPolynomial.pderiv j (f i))
  let Wf : Submodule K (κ → K) := Submodule.span K (Set.range fun i : Fin m ↦ fun j : κ ↦ J i j)
  let WB : Submodule K (κ → K) :=
    Submodule.span K (Set.range fun j : B ↦ (Pi.single j.1 (1 : K) : κ → K))
  -- Show every standard basis vector `Pi.single l 1` lies in `Wf ⊔ WB`.
  have hsingle_mem : ∀ l : κ, (Pi.single l (1 : K) : κ → K) ∈ Wf ⊔ WB := by
    intro l
    have hex : ∃ d : ℕ, ∃ p : Polynomial A₀,
        p ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X l : R) p = 0 ∧ p.natDegree = d := by
      obtain ⟨p, hp0, hproot⟩ := hA₀_alg.isAlgebraic (MvPolynomial.X l)
      exact ⟨p.natDegree, p, hp0, hproot, rfl⟩
    obtain ⟨p, hp0, hproot, hpdeg⟩ := Nat.find_spec hex
    have hpdeg_pos : 0 < p.natDegree := by
      by_contra h0
      have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      rw [hpC, Polynomial.aeval_C] at hproot
      have hc0 : p.coeff 0 = 0 := Subtype.ext hproot
      rw [hpC, hc0, map_zero] at hp0
      exact hp0 rfl
    have hderiv_ne : p.derivative ≠ 0 := by
      intro hd0
      have hcoeff := congrArg (fun q : Polynomial A₀ ↦ q.coeff (p.natDegree - 1)) hd0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative,
        Nat.sub_add_cancel hpdeg_pos] at hcoeff
      have hcast : ((p.natDegree - 1 : ℕ) : A₀) + 1 = (p.natDegree : A₀) := by
        exact_mod_cast Nat.sub_add_cancel hpdeg_pos
      rw [hcast] at hcoeff
      have hlead_ne : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hnat_ne : (p.natDegree : A₀) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpdeg_pos)
      exact mul_ne_zero hlead_ne hnat_ne hcoeff
    have hderiv_root_ne : Polynomial.aeval (MvPolynomial.X l : R) p.derivative ≠ 0 := by
      intro hzero
      have hlt : p.derivative.natDegree < Nat.find hex := by
        rw [← hpdeg]
        exact Polynomial.natDegree_derivative_lt (Nat.pos_iff_ne_zero.mp hpdeg_pos)
      exact Nat.find_min hex hlt ⟨p.derivative, hderiv_ne, hzero, rfl⟩
    -- Lift each coefficient `p.coeff r ∈ A₀ = (MvPolynomial.aeval g).range` to a polynomial `P r`.
    have hrange_aeval : (MvPolynomial.aeval (R := ℂ) g).range = A₀ :=
      (Algebra.adjoin_range_eq_range_aeval ℂ g).symm
    have hcoeff_lift : ∀ r : ℕ, ∃ P : MvPolynomial (Fin m ⊕ B) ℂ,
        MvPolynomial.aeval g P = (p.coeff r).1 := fun r ↦ by
      have hr : (p.coeff r).1 ∈ (MvPolynomial.aeval (R := ℂ) g).range := by
        rw [hrange_aeval]; exact (p.coeff r).2
      rcases hr with ⟨P, hP⟩
      exact ⟨P, hP⟩
    choose P hP using hcoeff_lift
    let Q : MvPolynomial (Option (Fin m ⊕ B)) ℂ :=
      ∑ r ∈ Finset.range (p.natDegree + 1),
        MvPolynomial.rename some (P r) * (MvPolynomial.X none) ^ r
    let h : Option (Fin m ⊕ B) → R
      | none => MvPolynomial.X l
      | some u => g u
    have hQ_eval : MvPolynomial.aeval h Q = 0 := by
      rw [← hproot, Polynomial.aeval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
      have hcomp : h ∘ some = g := rfl
      rw [hcomp, hP r]; rfl
    have hQ_pderiv_none :
        MvPolynomial.aeval h (MvPolynomial.pderiv none Q) =
          Polynomial.aeval (MvPolynomial.X l : R) p.derivative := by
      have hpderiv_Q : MvPolynomial.pderiv none Q =
          ∑ r ∈ Finset.range (p.natDegree + 1),
            MvPolynomial.rename some (P r) * ((r : ℂ) • (MvPolynomial.X none) ^ (r - 1)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Derivation.leibniz]
        have hzero : MvPolynomial.pderiv none (MvPolynomial.rename some (P r)) = 0 := by
          apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
          intro hmem
          have := MvPolynomial.vars_rename some (P r) hmem
          simp at this
        rw [hzero, smul_zero, add_zero, smul_eq_mul]
        congr 1
        cases r with
        | zero => simp
        | succ r =>
          rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
          simp [Algebra.smul_def]
      rw [hpderiv_Q, map_sum, Polynomial.aeval_eq_sum_range' (n := p.natDegree + 1)
        (Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _)))]
      have hshift :
          (∑ r ∈ Finset.range (p.natDegree + 1),
            (MvPolynomial.aeval h)
              (MvPolynomial.rename some (P r) * ((r : ℂ) • (MvPolynomial.X none) ^ (r - 1)))) =
          ∑ r ∈ Finset.range p.natDegree,
            (MvPolynomial.aeval h)
              (MvPolynomial.rename some (P (r + 1)) * (((r + 1 : ℕ) : ℂ) •
                (MvPolynomial.X none) ^ r)) := by
        rw [Finset.sum_range_succ']
        simp
      rw [hshift]
      rw [Finset.sum_range_succ]
      have htop : p.derivative.coeff p.natDegree = 0 := by
        rw [Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul]
      rw [htop, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, map_smul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
      have hcomp : h ∘ some = g := rfl
      rw [hcomp, hP (r + 1), Polynomial.coeff_derivative, Algebra.smul_def, Algebra.smul_def]
      simp only [map_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
      change (p.coeff (r + 1)).1 * ((↑r + 1) * (MvPolynomial.X l : R) ^ r) =
        (p.coeff (r + 1)).1 * (↑r + 1) * (MvPolynomial.X l : R) ^ r
      ring
    -- Differentiate `MvPolynomial.aeval h Q = 0` with `pderiv k` for each `k : κ`.
    let α : K := ι (MvPolynomial.aeval h (MvPolynomial.pderiv none Q))
    have hα_ne : α ≠ 0 := by
      dsimp only [α]
      rw [hQ_pderiv_none]
      exact fun h0 ↦ hderiv_root_ne (hι_inj (by simpa using h0))
    have hvec :
        α • (Pi.single l (1 : K) : κ → K) =
          -(∑ i : Fin m,
              ι (MvPolynomial.aeval h (MvPolynomial.pderiv (some (Sum.inl i)) Q)) •
                (fun k : κ ↦ J i k)) -
            ∑ j : B,
              ι (MvPolynomial.aeval h (MvPolynomial.pderiv (some (Sum.inr j)) Q)) •
                (Pi.single j.1 (1 : K) : κ → K) := by
      ext k
      have hdiff : MvPolynomial.pderiv k (MvPolynomial.aeval h Q) = 0 := by rw [hQ_eval, map_zero]
      rw [MvPolynomial.pderiv_aeval, Fintype.sum_option, Fintype.sum_sum_type] at hdiff
      have hdiffK := congrArg ι hdiff
      simp only [map_zero, map_add, map_sum, map_mul] at hdiffK
      have hpX : ∀ a : κ, ι (MvPolynomial.pderiv k (MvPolynomial.X a : R)) =
          (Pi.single a (1 : K) : κ → K) k := fun a ↦ by
        rw [MvPolynomial.pderiv_X, Pi.single_apply]
        split_ifs with hka
        · subst hka; simp
        · simp [Ne.symm hka]
      simp only [h, g, Sum.elim_inl, Sum.elim_inr, hpX] at hdiffK
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, J,
        Matrix.of_apply]
      linear_combination hdiffK
    have hα_mem : α • (Pi.single l (1 : K) : κ → K) ∈ Wf ⊔ WB := by
      rw [hvec]
      refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) ?_
      · exact Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      · exact Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    simpa [inv_smul_smul₀ hα_ne] using Submodule.smul_mem (Wf ⊔ WB) α⁻¹ hα_mem
  -- Deduce `Wf ⊔ WB = ⊤` and compare dimensions.
  have hsup_top : Wf ⊔ WB = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ l : κ, v l • (Pi.single l (1 : K) : κ → K) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (hsingle_mem l)
  have hWf_eq : Wf = LinearMap.range (Matrix.mulVecLin Jᵀ) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext k; simp
    · rintro _ ⟨v, rfl⟩
      have hv : Jᵀ *ᵥ v = ∑ i : Fin m, v i • (fun k : κ ↦ J i k) := by
        ext k; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [Matrix.mulVecLin_apply, hv]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdim_Wf : Module.finrank K Wf = J.rank := by
    rw [hWf_eq, ← Matrix.rank, Matrix.rank_transpose]
  have hdim_WB : Module.finrank K WB ≤ B.card := by
    calc Module.finrank K WB
        ≤ (Set.range fun j : B ↦ (Pi.single j.1 (1 : K) : κ → K)).toFinset.card :=
          finrank_span_le_card _
      _ ≤ Fintype.card B := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = B.card := Fintype.card_coe B
  have hdim_sup : Fintype.card κ ≤ J.rank + B.card := by
    have hsup_le : Module.finrank K ↥(Wf ⊔ WB) ≤ Module.finrank K Wf + Module.finrank K WB := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq Wf WB
      omega
    calc Fintype.card κ
        = Module.finrank K (κ → K) := (Module.finrank_pi K).symm
      _ = Module.finrank K (⊤ : Submodule K (κ → K)) := (finrank_top K (κ → K)).symm
      _ = Module.finrank K ↥(Wf ⊔ WB) := by rw [hsup_top]
      _ ≤ Module.finrank K Wf + Module.finrank K WB := hsup_le
      _ ≤ J.rank + B.card := Nat.add_le_add (le_of_eq hdim_Wf) hdim_WB
  change m ≤ J.rank
  omega

private noncomputable def orbitPoly {n : ℕ} (T : CubeTensor n) (p : Fin 3 → Fin n) :
    MvPolynomial (Fin 3 × Fin n × Fin n) ℂ :=
  ∑ q : Fin 3 → Fin n,
    (∏ m : Fin 3, MvPolynomial.X (m, p m, q m)) * MvPolynomial.C ((tensorBasis n).equivFun T q)

private noncomputable def detProdPoly (n : ℕ) : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ :=
  ∏ m : Fin 3, (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (m, i, j)).det

private def groupToCoord {n : ℕ} (g : TensorGroup n) : Fin 3 × Fin n × Fin n → ℂ :=
  fun c ↦ (g c.1 : Matrix (Fin n) (Fin n) ℂ) c.2.1 c.2.2

private lemma aeval_detProdPoly {n : ℕ} (x : Fin 3 × Fin n × Fin n → ℂ) :
    MvPolynomial.aeval x (detProdPoly n) =
      ∏ m : Fin 3, (Matrix.of fun i j : Fin n ↦ x (m, i, j)).det := by
  simp only [detProdPoly, map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [AlgHom.map_det]
  congr 1; ext i j; simp

private lemma aeval_detProdPoly_groupToCoord {n : ℕ} (g : TensorGroup n) :
    MvPolynomial.aeval (groupToCoord g) (detProdPoly n) ≠ 0 := by
  rw [aeval_detProdPoly]
  exact Finset.prod_ne_zero_iff.mpr fun m _ ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp (g m).isUnit).ne_zero

private lemma exists_groupToCoord_of_detProd_ne_zero {n : ℕ} {x : Fin 3 × Fin n × Fin n → ℂ}
    (hx : MvPolynomial.aeval x (detProdPoly n) ≠ 0) :
    ∃ g : TensorGroup n, groupToCoord g = x := by
  rw [aeval_detProdPoly, Finset.prod_ne_zero_iff] at hx
  refine ⟨fun m ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of fun i j : Fin n ↦ x (m, i, j)) (hx m (Finset.mem_univ m)), ?_⟩
  ext ⟨m, i, j⟩; rfl

private lemma aeval_orbitPoly_groupToCoord {n : ℕ} (T : CubeTensor n) (g : TensorGroup n)
    (p : Fin 3 → Fin n) :
    MvPolynomial.aeval (groupToCoord g) (orbitPoly T p) =
      (tensorBasis n).equivFun (tensorAction g T) p := by
  rw [orbitPoly, map_sum, tensorBasis_equivFun_apply, tensorCoord_tensorAction]
  let e : (Fin 3 → Fin n) ≃ (Fin n × Fin n × Fin n) :=
    { toFun := fun q ↦ (q 0, q 1, q 2)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      left_inv := fun q ↦ by ext m; fin_cases m <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Fin.prod_univ_three, groupToCoord, tensorBasis_equivFun_apply, Algebra.algebraMap_self,
    RingHom.id_apply, e, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma image_orbitPoly_basicOpen {n : ℕ} (T : CubeTensor n) :
    (fun x p ↦ MvPolynomial.aeval x (orbitPoly T p)) ''
        {x : Fin 3 × Fin n × Fin n → ℂ | MvPolynomial.aeval x (detProdPoly n) ≠ 0} =
      (tensorBasis n).equivFun '' tensorOrbit T := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_tensorOrbit_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨g, rfl⟩ := exists_groupToCoord_of_detProd_ne_zero hx
    refine ⟨tensorAction g T, ⟨g, rfl⟩, ?_⟩
    ext p; exact (aeval_orbitPoly_groupToCoord T g p).symm
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨groupToCoord g, aeval_detProdPoly_groupToCoord g, ?_⟩
    ext p; exact aeval_orbitPoly_groupToCoord T g p

private lemma jacobiMatrixAt_orbitPoly_mulVec {n : ℕ} (T : CubeTensor n) (g : TensorGroup n)
    (Y : Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.jacobiMatrixAt (orbitPoly T) (groupToCoord g) *ᵥ lieCoordEquiv n Y =
      (tensorBasis n).equivFun
        (tensorAction g (infinitesimalAction
          (fun m ↦
            (((g m)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * Y m)
          T)) := by
  ext p
  let G : Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun m ↦ (g m : Matrix (Fin n) (Fin n) ℂ)
  let Gi : Fin 3 → Matrix (Fin n) (Fin n) ℂ :=
    fun m ↦ (((g m)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval]
  have hsnd :
      (MvPolynomial.aeval (fun c ↦ TrivSqZeroExt.inl (groupToCoord g c) +
          TrivSqZeroExt.inr (lieCoordEquiv n Y c) :
            Fin 3 × Fin n × Fin n → TrivSqZeroExt ℂ ℂ) (orbitPoly T p)).snd =
        ∑ q : Fin 3 → Fin n,
          (Y 0 (p 0) (q 0) * G 1 (p 1) (q 1) * G 2 (p 2) (q 2) +
           G 0 (p 0) (q 0) * Y 1 (p 1) (q 1) * G 2 (p 2) (q 2) +
           G 0 (p 0) (q 0) * G 1 (p 1) (q 1) * Y 2 (p 2) (q 2)) *
            tensorCoord T (q 0) (q 1) (q 2) := by
    simp only [orbitPoly, map_sum, TrivSqZeroExt.snd_sum, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Fin.prod_univ_three, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, op_smul_eq_mul, smul_eq_mul, groupToCoord, lieCoordEquiv_apply,
      tensorBasis_equivFun_apply, G]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsnd, tensorBasis_equivFun_apply, tensorCoord_tensorAction]
  let e : (Fin 3 → Fin n) ≃ (Fin n × Fin n × Fin n) :=
    { toFun := fun q ↦ (q 0, q 1, q 2)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      left_inv := fun q ↦ by ext m; fin_cases m <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    tensorCoord_infinitesimalAction, mul_add, add_mul, Finset.sum_add_distrib]
  have hmul : ∀ (m : Fin 3) (i j : Fin n),
      ∑ a : Fin n, G m i a * (Gi m * Y m) a j = Y m i j := fun m i j ↦ by
    change (G m * (Gi m * Y m)) i j = Y m i j
    rw [← Matrix.mul_assoc]
    change ((g m : Matrix (Fin n) (Fin n) ℂ) *
      (((g m)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * Y m) i j =
      Y m i j
    rw [gl_mul_inv_val, Matrix.one_mul]
  change
    ((∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        Y 0 (p 0) a * G 1 (p 1) b * G 2 (p 2) c * tensorCoord T a b c) +
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        G 0 (p 0) a * Y 1 (p 1) b * G 2 (p 2) c * tensorCoord T a b c) +
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        G 0 (p 0) a * G 1 (p 1) b * Y 2 (p 2) c * tensorCoord T a b c =
    ((∑ r : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        G 0 (p 0) r * G 1 (p 1) b * G 2 (p 2) c *
          ∑ a : Fin n, (Gi 0 * Y 0) r a * tensorCoord T a b c) +
      ∑ a : Fin n, ∑ r : Fin n, ∑ c : Fin n,
        G 0 (p 0) a * G 1 (p 1) r * G 2 (p 2) c *
          ∑ b : Fin n, (Gi 1 * Y 1) r b * tensorCoord T a b c) +
      ∑ a : Fin n, ∑ b : Fin n, ∑ r : Fin n,
        G 0 (p 0) a * G 1 (p 1) b * G 2 (p 2) r *
          ∑ c : Fin n, (Gi 2 * Y 2) r c * tensorCoord T a b c
  congr 1
  · congr 1
    · calc
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            Y 0 (p 0) a * G 1 (p 1) b * G 2 (p 2) c * tensorCoord T a b c
          = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              (∑ r : Fin n, G 0 (p 0) r * (Gi 0 * Y 0) r a) *
              G 1 (p 1) b * G 2 (p 2) c * tensorCoord T a b c := by simp only [hmul]
        _ = ∑ r : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              G 0 (p 0) r * G 1 (p 1) b * G 2 (p 2) c *
                (∑ a : Fin n, (Gi 0 * Y 0) r a * tensorCoord T a b c) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          exact Finset.sum_congr rfl fun a _ ↦ by ring
    · calc
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            G 0 (p 0) a * Y 1 (p 1) b * G 2 (p 2) c * tensorCoord T a b c
          = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              G 0 (p 0) a * (∑ r : Fin n, G 1 (p 1) r * (Gi 1 * Y 1) r b) *
              G 2 (p 2) c * tensorCoord T a b c := by simp only [hmul]
        _ = ∑ a : Fin n, ∑ r : Fin n, ∑ c : Fin n,
              G 0 (p 0) a * G 1 (p 1) r * G 2 (p 2) c *
                (∑ b : Fin n, (Gi 1 * Y 1) r b * tensorCoord T a b c) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          exact Finset.sum_congr rfl fun b _ ↦ by ring
  · calc
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          G 0 (p 0) a * G 1 (p 1) b * Y 2 (p 2) c * tensorCoord T a b c
        = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            G 0 (p 0) a * G 1 (p 1) b * (∑ r : Fin n, G 2 (p 2) r * (Gi 2 * Y 2) r c) *
            tensorCoord T a b c := by simp only [hmul]
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ r : Fin n,
            G 0 (p 0) a * G 1 (p 1) b * G 2 (p 2) r *
              (∑ c : Fin n, (Gi 2 * Y 2) r c * tensorCoord T a b c) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma rank_jacobiMatrixAt_orbitPoly {n : ℕ} (T : CubeTensor n) (g : TensorGroup n) :
    (TauCeti.jacobiMatrixAt (orbitPoly T) (groupToCoord g)).rank = (infMat T).rank := by
  let leftInv : (Fin 3 → Matrix (Fin n) (Fin n) ℂ) ≃ₗ[ℂ] (Fin 3 → Matrix (Fin n) (Fin n) ℂ) :=
    { toFun := fun Y m ↦
        (((g m)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * Y m
      invFun := fun Y m ↦ (g m : Matrix (Fin n) (Fin n) ℂ) * Y m
      left_inv := fun Y ↦ funext fun m ↦ by
        dsimp only
        rw [← Matrix.mul_assoc, gl_mul_inv_val, Matrix.one_mul]
      right_inv := fun Y ↦ funext fun m ↦ by
        dsimp only
        rw [← Matrix.mul_assoc, gl_inv_mul_val, Matrix.one_mul]
      map_add' := fun _ _ ↦ funext fun _ ↦ Matrix.mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hlin :
      Matrix.mulVecLin (TauCeti.jacobiMatrixAt (orbitPoly T) (groupToCoord g)) =
        ((tensorBasis n).equivFun.toLinearMap ∘ₗ (tensorAction g).toLinearMap) ∘ₗ
          (infinitesimalAction.flip T) ∘ₗ
          (leftInv.toLinearMap ∘ₗ (lieCoordEquiv n).symm.toLinearMap) := by
    apply LinearMap.ext; intro x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
      Matrix.mulVecLin_apply, LinearEquiv.apply_symm_apply, leftInv, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk] using
      jacobiMatrixAt_orbitPoly_mulVec T g ((lieCoordEquiv n).symm x)
  rw [rank_infMat_eq, Matrix.rank, hlin, LinearMap.range_comp, LinearMap.range_comp]
  have hsurj :
      LinearMap.range (leftInv.toLinearMap ∘ₗ (lieCoordEquiv n).symm.toLinearMap) = ⊤ :=
    LinearEquiv.range ((lieCoordEquiv n).symm.trans leftInv)
  rw [hsurj, Submodule.map_top]
  exact LinearEquiv.finrank_eq
    (((tensorAction g).trans (tensorBasis n).equivFun).submoduleMap
      (LinearMap.range (infinitesimalAction.flip T))).symm

private lemma orbitDim_eq_rank_infMat {n : ℕ} (T : CubeTensor n) :
    orbitDim T = (infMat T).rank := by
  let _ : TopologicalSpace (CubeTensor n) := Module.zariskiTopology ℂ (CubeTensor n)
  let _ : TopologicalSpace ((Fin 3 → Fin n) → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3 → Fin n)
  let _ : TopologicalSpace (Fin 3 × Fin n × Fin n → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3 × Fin n × Fin n)
  let r : ℕ := (infMat T).rank
  let U : Set (Fin 3 × Fin n × Fin n → ℂ) :=
    {x | MvPolynomial.aeval x (detProdPoly n) ≠ 0}
  have hU_open : @IsOpen (Fin 3 × Fin n × Fin n → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3 × Fin n × Fin n)) U :=
    AlgebraicGeometry.isOpen_affineZariski_basicOpen (detProdPoly n)
  let Z : Set ((Fin 3 → Fin n) → ℂ) := (tensorBasis n).equivFun '' tensorOrbit T
  have hZ_eq : (fun x p ↦ MvPolynomial.aeval x (orbitPoly T p)) '' U = Z :=
    image_orbitPoly_basicOpen T
  have hhomeo :
      @topologicalKrullDim {S // S ∈ tensorOrbit T}
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (CubeTensor n))) =
      @topologicalKrullDim {y // y ∈ Z}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3 → Fin n))) := by
    have he := Module.isHomeomorph_zariski_of_linearEquiv (tensorBasis n).equivFun
    let φ : {S // S ∈ tensorOrbit T} → {y // y ∈ Z} :=
      fun S ↦ ⟨(tensorBasis n).equivFun S.1, ⟨S.1, S.2, rfl⟩⟩
    have hφ : @IsHomeomorph {S // S ∈ tensorOrbit T} {y // y ∈ Z}
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (CubeTensor n)))
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3 → Fin n))) φ := by
      rw [isHomeomorph_iff_isEmbedding_surjective]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact (Topology.IsInducing.of_comp_iff
          (f := φ) (g := Subtype.val) Topology.IsInducing.subtypeVal).mp
          (he.isInducing.comp Topology.IsInducing.subtypeVal)
      · intro ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ hEq
        exact Subtype.ext ((tensorBasis n).equivFun.injective (congrArg Subtype.val hEq))
      · rintro ⟨_, ⟨S, hS, rfl⟩⟩
        exact ⟨⟨S, hS⟩, rfl⟩
    exact hφ.topologicalKrullDim_eq
  -- Lower bound: `r ≤ orbitDim T`.
  have hle : r ≤ orbitDim T := by
    have hrank1 : (TauCeti.jacobiMatrixAt (orbitPoly T) (groupToCoord (1 : TensorGroup n))).rank =
        r := rank_jacobiMatrixAt_orbitPoly T 1
    obtain ⟨rIdx, cIdx, hdet⟩ :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_of_eq hrank1.symm)
    have hlow := AlgebraicGeometry.le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero
      (orbitPoly T) hU_open (aeval_detProdPoly_groupToCoord (1 : TensorGroup n)) rIdx cIdx hdet
    rw [hZ_eq, ← hhomeo, topologicalKrullDim_tensorOrbit_eq T] at hlow
    exact_mod_cast hlow
  -- Upper bound: `orbitDim T ≤ r`.
  have hge : orbitDim T ≤ r := by
    -- Every `(r + 1) × (r + 1)` minor of the symbolic Jacobian matrix over `K` vanishes.
    let R := MvPolynomial (Fin 3 × Fin n × Fin n) ℂ
    let K := FractionRing R
    let Jpoly : Matrix (Fin 3 → Fin n) (Fin 3 × Fin n × Fin n) R :=
      Matrix.of fun p c ↦ MvPolynomial.pderiv c (orbitPoly T p)
    let JK : Matrix (Fin 3 → Fin n) (Fin 3 × Fin n × Fin n) K :=
      Jpoly.map (algebraMap R K)
    have hdetProd_ne : detProdPoly n ≠ 0 := fun h0 ↦
      aeval_detProdPoly_groupToCoord (1 : TensorGroup n) (by rw [h0, map_zero])
    have hJK_rank : JK.rank ≤ r := by
      rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
      intro rIdx cIdx
      have hminor_zero : (Jpoly.submatrix rIdx cIdx).det = 0 := by
        have hmul_zero : detProdPoly n * (Jpoly.submatrix rIdx cIdx).det = 0 := by
          apply MvPolynomial.funext; intro x
          rw [map_zero, map_mul]
          by_cases hx : MvPolynomial.aeval x (detProdPoly n) = 0
          · rw [MvPolynomial.aeval_eq_eval] at hx; rw [hx, zero_mul]
          · obtain ⟨g, rfl⟩ := exists_groupToCoord_of_detProd_ne_zero hx
            have hrank_g := rank_jacobiMatrixAt_orbitPoly T g
            have hdet_g :
                ((TauCeti.jacobiMatrixAt (orbitPoly T) (groupToCoord g)).submatrix rIdx cIdx).det =
                  0 :=
              Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp (le_of_eq hrank_g) rIdx cIdx
            have heval :
                MvPolynomial.eval (groupToCoord g) (Jpoly.submatrix rIdx cIdx).det =
                  ((TauCeti.jacobiMatrixAt (orbitPoly T) (groupToCoord g)).submatrix
                    rIdx cIdx).det := by
              rw [RingHom.map_det]
              congr 1; ext a b
              simp [Jpoly, TauCeti.jacobiMatrixAt_apply]
            rw [heval, hdet_g, mul_zero]
        exact (mul_eq_zero.mp hmul_zero).resolve_left hdetProd_ne
      change ((algebraMap R K).mapMatrix (Jpoly.submatrix rIdx cIdx)).det = 0
      rw [← RingHom.map_det, hminor_zero, map_zero]
    -- Identify `vanishingIdeal ℂ Z = RingHom.ker (aeval (orbitPoly T))`.
    let φ : MvPolynomial (Fin 3 → Fin n) ℂ →ₐ[ℂ] R := MvPolynomial.aeval (orbitPoly T)
    have hvan_eq : MvPolynomial.vanishingIdeal ℂ Z = RingHom.ker φ.toRingHom := by
      ext q
      rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker, ← hZ_eq]
      change (∀ y ∈ (fun x p ↦ MvPolynomial.aeval x (orbitPoly T p)) '' U,
          MvPolynomial.aeval y q = 0) ↔ φ q = 0
      constructor
      · intro hq
        have hmul : detProdPoly n * φ q = 0 := by
          apply MvPolynomial.funext; intro x
          rw [map_zero, map_mul]
          by_cases hx : MvPolynomial.aeval x (detProdPoly n) = 0
          · rw [MvPolynomial.aeval_eq_eval] at hx; rw [hx, zero_mul]
          · have hmem : (fun p ↦ MvPolynomial.aeval x (orbitPoly T p)) ∈
                (fun x p ↦ MvPolynomial.aeval x (orbitPoly T p)) '' U := ⟨x, hx, rfl⟩
            have h0 := hq _ hmem
            have hcomp : MvPolynomial.eval x (φ q) =
                MvPolynomial.aeval (fun p ↦ MvPolynomial.aeval x (orbitPoly T p)) q := by
              rw [← MvPolynomial.aeval_eq_eval]
              exact DFunLike.congr_fun
                (MvPolynomial.comp_aeval (orbitPoly T) (MvPolynomial.aeval x)) q
            rw [hcomp, h0, mul_zero]
        exact (mul_eq_zero.mp hmul).resolve_left hdetProd_ne
      · rintro hq _ ⟨x, _, rfl⟩
        have hcomp : MvPolynomial.aeval (fun p ↦ MvPolynomial.aeval x (orbitPoly T p)) q =
            MvPolynomial.aeval x (φ q) :=
          (DFunLike.congr_fun
            (MvPolynomial.comp_aeval (orbitPoly T) (MvPolynomial.aeval x)) q).symm
        rw [hcomp, hq, map_zero]
    -- Bound `trdeg ℂ φ.range ≤ r` via our char-0 Jacobian criterion.
    have hdim_range : ringKrullDim (MvPolynomial (Fin 3 → Fin n) ℂ ⧸
        MvPolynomial.vanishingIdeal ℂ Z) = (Algebra.trdeg ℂ φ.range).toNat := by
      have hker : RingHom.ker φ.toRingHom = RingHom.ker φ.rangeRestrict := by
        ext q; simp [RingHom.mem_ker, Subtype.ext_iff]
      rw [hvan_eq, hker]
      let eQuot : (MvPolynomial (Fin 3 → Fin n) ℂ ⧸ RingHom.ker φ.rangeRestrict) ≃ₐ[ℂ] φ.range :=
        Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective φ)
      rw [ringKrullDim_eq_of_ringEquiv eQuot.toRingEquiv]
      have _ : Algebra.FiniteType ℂ φ.range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
      exact TauCeti.ringKrullDim_eq_toNat_trdeg ℂ φ.range
    have htrdeg_le : (Algebra.trdeg ℂ φ.range).toNat ≤ r := by
      let s₀ : Set φ.range := Set.range fun p : Fin 3 → Fin n ↦
        (⟨orbitPoly T p, ⟨MvPolynomial.X p, by simp [φ]⟩⟩ : φ.range)
      have hs₀_top : Algebra.adjoin ℂ s₀ = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨y, hy⟩ _
        have hy' : y ∈ Algebra.adjoin ℂ (Set.range (orbitPoly T)) := by
          rwa [Algebra.adjoin_range_eq_range_aeval]
        have hmap : Subalgebra.map φ.range.val (Algebra.adjoin ℂ s₀) =
            Algebra.adjoin ℂ (Set.range (orbitPoly T)) := by
          rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
        have hmem : y ∈ Subalgebra.map φ.range.val (Algebra.adjoin ℂ s₀) := hmap.symm ▸ hy'
        rcases Subalgebra.mem_map.mp hmem with ⟨z, hz, hzy⟩
        have hEq : z = ⟨y, hy⟩ := Subtype.ext hzy
        exact hEq ▸ hz
      have hs₀_alg : Algebra.IsAlgebraic (Algebra.adjoin ℂ s₀) φ.range := by
        refine ⟨fun x ↦ ?_⟩
        exact isAlgebraic_algebraMap (⟨x, hs₀_top ▸ Algebra.mem_top⟩ : Algebra.adjoin ℂ s₀)
      obtain ⟨t₀, ht₀_sub, ht₀_basis⟩ :=
        exists_isTranscendenceBasis_subset (R := ℂ) (A := φ.range) s₀
      have ht₀_fin : t₀.Finite := (Set.finite_range _).subset ht₀_sub
      have : Fintype t₀ := ht₀_fin.fintype
      let m : ℕ := Fintype.card t₀
      have htrdeg_eq : (Algebra.trdeg ℂ φ.range).toNat = m := by
        have hcard := ht₀_basis.cardinalMk_eq_trdeg
        rw [← hcard, Cardinal.mk_fintype, Cardinal.toNat_natCast]
      rw [htrdeg_eq]
      -- Pull back the transcendence basis `t₀ ⊆ s₀` to `rIdx : Fin m ↪ (Fin 3 → Fin n)`.
      let eT : Fin m ≃ t₀ := (Fintype.equivFin t₀).symm
      have hpick : ∀ i : Fin m, ∃ p : Fin 3 → Fin n,
          (⟨orbitPoly T p, ⟨MvPolynomial.X p, by simp [φ]⟩⟩ : φ.range) = (eT i).1 := fun i ↦ by
        rcases ht₀_sub (eT i).2 with ⟨p, hp⟩
        exact ⟨p, hp⟩
      choose rFun hrFun using hpick
      have hrFun_inj : Function.Injective rFun := fun a b hab ↦ by
        have h1 : (eT a).1 = (eT b).1 := by rw [← hrFun a, ← hrFun b, hab]
        exact eT.injective (Subtype.ext h1)
      let rIdx : Fin m ↪ (Fin 3 → Fin n) := ⟨rFun, hrFun_inj⟩
      have hf_indep : AlgebraicIndependent ℂ (orbitPoly T ∘ rIdx) := by
        have hind1 : AlgebraicIndependent ℂ (fun i : Fin m ↦ (eT i).1) :=
          ht₀_basis.1.comp eT eT.injective
        have hind2 := hind1.map' (f := φ.range.val) Subtype.val_injective
        have hfun : (φ.range.val ∘ fun i : Fin m ↦ (eT i).1) = orbitPoly T ∘ rIdx := by
          funext i; exact congrArg Subtype.val (hrFun i).symm
        rwa [hfun] at hind2
      have hm_le := card_le_rank_jacobian_of_algebraicIndependent (orbitPoly T ∘ rIdx) hf_indep
      have hsub_rank :
          (Matrix.of fun (i : Fin m) (c : Fin 3 × Fin n × Fin n) ↦
            algebraMap R K (MvPolynomial.pderiv c (orbitPoly T (rIdx i)))).rank ≤ r := by
        rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
        intro r' c'
        exact Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp hJK_rank (r'.trans rIdx) c'
      exact hm_le.trans hsub_rank
    have htop_le := AlgebraicGeometry.topologicalKrullDim_subspace_le_ringKrullDim_quotient Z
    rw [← hhomeo, topologicalKrullDim_tensorOrbit_eq T, hdim_range] at htop_le
    have hnat_le : orbitDim T ≤ (Algebra.trdeg ℂ φ.range).toNat := by exact_mod_cast htop_le
    exact hnat_le.trans htrdeg_le
  exact le_antisymm hge hle

/-- **Section 1.1 Lemma (2) (additive form)**: For any cubic 3-tensor `T : CubeTensor n`,
`stabDim T + orbitDim T = 3 * n ^ 2`. -/
theorem stabDim_add_orbitDim {n : ℕ} (T : CubeTensor n) :
    stabDim T + orbitDim T = 3 * n ^ 2 := by
  rw [orbitDim_eq_rank_infMat, stabDim_add_rank_infMat]

/-- **Section 1.1 Lemma (2)**: For any cubic 3-tensor `T : CubeTensor n`,
`stabDim T = 3 * n ^ 2 - orbitDim T`. -/
theorem stabDim_eq_sub_orbitDim {n : ℕ} (T : CubeTensor n) :
    stabDim T = 3 * n ^ 2 - orbitDim T := by
  have h := stabDim_add_orbitDim T
  omega

/-- **Section 1.1 Lemma (1)–(4)**: Bundled summary of the four basic properties of the
stabilizer dimension of cubic 3-tensors. -/
theorem stabilizer_dim_basics {n : ℕ} (S T : CubeTensor n) :
    (stabDim T = Module.finrank ℂ (stabLie T)) ∧
    (stabDim T = 3 * n ^ 2 - orbitDim T) ∧
    (AreTensorIso S T → stabDim S = stabDim T) ∧
    (DegeneratesTo S T → stabDim T ≤ stabDim S) :=
  ⟨stabDim_eq_finrank_stabLie T, stabDim_eq_sub_orbitDim T,
    stabDim_eq_of_areTensorIso, stabDim_le_of_degeneratesTo⟩

end OrbitDim

end Papers.arxiv_2609_17280
