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

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2609_17280.AlgebraicGroup
public import Papers.arxiv_2609_17280.BoundedRank
public import Papers.arxiv_2609_17280.Defs
public import Papers.arxiv_2609_17280.SliceDefs
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Map
import Mathlib.Algebra.Lie.OfAssociative
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Product

/-!
# Concise subtensors, zero padding, and symmetry group conventions

Formalization of the Section 1.1 remarks on concise subtensors and zero padding, together with
the Section 1.5 discussion of alternative stabilizer conventions (quotienting by trivial scalar
symmetries `K` and restricting to `SL_n(ℂ)^3`), built on Mathlib, TauCeti, and PaperLib under
standard Lean axioms.

## Main declarations

* `RectTensor`, `rectTensorCoord`, `zeroPadRectTensor`, `IsConciseRect`,
  `isConciseRect_iff_isConcise`, `exists_areTensorIso_zeroPadRectTensor_isConcise`: rectangular
  3-tensors, zero-padding into `CubeTensor n`, conciseness, and equivalence of every tensor to a
  concise subtensor.
* `stabDim_zeroPadTensor`: stabilizer dimension formula `stabDim (zeroPadTensor hnm T) =
  stabDim T + 3 * m * (m - n)` for concise `T` and `n ≤ m`.
* `trivialSymmetrySubgroup`, `trivialSymmetrySubgroup_le_stabilizerSubgroup`,
  `trivialSymmetryLie`, `trivialSymmetryLie_le_stabLie`, `finrank_trivialSymmetryLie`,
  `two_le_stabDim`, `finrank_stabLie_quot_trivialSymmetry`: the two-dimensional trivial symmetry
  subgroup `K` and its Lie algebra quotient.
* `slThreeStabSubgroup`, `slThreeStabLie`, `traceTripleMap`, `detImageDim`,
  `slThreeDefiningHopfIdeal`, `slThreeStabHopfIdeal`, `slThreeStabDim`,
  `mem_quotientPointsSubgroup_slThreeStabHopfIdeal_iff`, `slThreeStabDim_eq_finrank_slThreeStabLie`,
  `finrank_slThreeStabLie_add_detImageDim`, `finrank_slThreeStabLie_eq_sub`,
  `slThreeStabDim_add_detImageDim`, `slThreeStabDim_eq_sub`, `two_le_detImageDim`,
  `detImageDim_le_three`, `detImageDim_eq_two_or_three`, `detImageDim_skewTensor`,
  `detImageDim_nullAlgebraTensor_one`, `detImageDim_nullAlgebraTensor`: the `SL_n(ℂ)^3` stabilizer,
  determinant-image dimension `δ(T) ∈ {2, 3}`, and evaluations on `skewTensor` and
  `nullAlgebraTensor n`.

## Source correspondence

Formalizes Section 1.1 Remarks (concise subtensor and `rem:padding`) and Section 1.5
(`rem:conventions` (1)–(2)) of `arXiv:2609.17280v1`.

-/

public section

open scoped TensorProduct Matrix
open WithConv

namespace Papers.arxiv_2609_17280

/-! ### Concise subtensors of cubic 3-tensors (Section 1.1 Remark) -/

section ConciseSubtensor

/-- Rectangular 3-tensor space `ℂ^{d 0} ⊗ ℂ^{d 1} ⊗ ℂ^{d 2}`. -/
abbrev RectTensor (d : Fin 3 → ℕ) : Type := ⨂[ℂ] m : Fin 3, (Fin (d m) → ℂ)

private def fin3Dep {α : Fin 3 → Type*} (a : α 0) (b : α 1) (c : α 2) : ∀ m : Fin 3, α m
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Coordinate access `(i, j, k) ↦ S_{i, j, k}` on a rectangular 3-tensor `S : RectTensor d`. -/
noncomputable def rectTensorCoord {d : Fin 3 → ℕ} (S : RectTensor d)
    (i : Fin (d 0)) (j : Fin (d 1)) (k : Fin (d 2)) : ℂ :=
  PiTensorProduct.piFunEquiv (R := ℂ) (fun m : Fin 3 ↦ Fin (d m)) S (fin3Dep i j k)

private theorem rectTensorCoord_def {d : Fin 3 → ℕ} (S : RectTensor d)
    (i : Fin (d 0)) (j : Fin (d 1)) (k : Fin (d 2)) :
    rectTensorCoord S i j k =
      PiTensorProduct.piFunEquiv (R := ℂ) (fun m : Fin 3 ↦ Fin (d m)) S (fin3Dep i j k) := by
  rfl

@[simp, grind =] theorem rectTensorCoord_zero {d : Fin 3 → ℕ}
    (i : Fin (d 0)) (j : Fin (d 1)) (k : Fin (d 2)) :
    rectTensorCoord (0 : RectTensor d) i j k = 0 := by
  simp [rectTensorCoord]

@[simp, grind =] theorem rectTensorCoord_add {d : Fin 3 → ℕ} (S T : RectTensor d)
    (i : Fin (d 0)) (j : Fin (d 1)) (k : Fin (d 2)) :
    rectTensorCoord (S + T) i j k = rectTensorCoord S i j k + rectTensorCoord T i j k := by
  simp [rectTensorCoord]

@[simp, grind =] theorem rectTensorCoord_smul {d : Fin 3 → ℕ} (c : ℂ) (S : RectTensor d)
    (i : Fin (d 0)) (j : Fin (d 1)) (k : Fin (d 2)) :
    rectTensorCoord (c • S) i j k = c * rectTensorCoord S i j k := by
  simp [rectTensorCoord]

@[simp, grind =] theorem rectTensorCoord_tprod {d : Fin 3 → ℕ} (v : ∀ m : Fin 3, Fin (d m) → ℂ)
    (i : Fin (d 0)) (j : Fin (d 1)) (k : Fin (d 2)) :
    rectTensorCoord (⨂ₜ[ℂ] m, v m) i j k = v 0 i * v 1 j * v 2 k := by
  simp [rectTensorCoord, PiTensorProduct.piFunEquiv_tprod_apply, Fin.prod_univ_three, fin3Dep]

/-- Extensionality for `RectTensor d` via coordinates `rectTensorCoord`. -/
theorem rectTensorCoord_ext {d : Fin 3 → ℕ} {S T : RectTensor d}
    (h : ∀ i j k, rectTensorCoord S i j k = rectTensorCoord T i j k) : S = T := by
  apply (PiTensorProduct.piFunEquiv (R := ℂ) (fun m : Fin 3 ↦ Fin (d m))).injective
  ext x
  have hx : x = fin3Dep (x 0) (x 1) (x 2) := by
    funext m; fin_cases m <;> rfl
  rw [hx]
  exact h (x 0) (x 1) (x 2)

private def zeroPadVecRect {k n : ℕ} (_ : k ≤ n) : (Fin k → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v i := if h : i.1 < k then v ⟨i.1, h⟩ else 0
  map_add' _ _ := by ext i; by_cases h : i.1 < k <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : i.1 < k <;> simp [h]

private def truncVecRect {k n : ℕ} (h : k ≤ n) : (Fin n → ℂ) →ₗ[ℂ] (Fin k → ℂ) where
  toFun v i := v (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Zero-padding a rectangular 3-tensor `S : RectTensor d` into `CubeTensor n` when `d m ≤ n`. -/
noncomputable def zeroPadRectTensor {d : Fin 3 → ℕ} {n : ℕ} (hd : ∀ m, d m ≤ n) :
    RectTensor d →ₗ[ℂ] CubeTensor n :=
  PiTensorProduct.map fun m : Fin 3 ↦ zeroPadVecRect (hd m)

private theorem zeroPadRectTensor_def {d : Fin 3 → ℕ} {n : ℕ} (hd : ∀ m, d m ≤ n) :
    zeroPadRectTensor hd = PiTensorProduct.map fun m : Fin 3 ↦ zeroPadVecRect (hd m) := by rfl

@[simp, grind =] theorem tensorCoord_zeroPadRectTensor {d : Fin 3 → ℕ} {n : ℕ}
    (hd : ∀ m, d m ≤ n) (S : RectTensor d) (i j k : Fin n) :
    tensorCoord (zeroPadRectTensor hd S) i j k =
      if h : i.1 < d 0 ∧ j.1 < d 1 ∧ k.1 < d 2 then
        rectTensorCoord S ⟨i.1, h.1⟩ ⟨j.1, h.2.1⟩ ⟨k.1, h.2.2⟩
      else 0 := by
  induction S using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [zeroPadRectTensor, map_smul, PiTensorProduct.map_tprod, tensorCoord_smul,
      tensorCoord_tprod, rectTensorCoord_smul, rectTensorCoord_tprod, zeroPadVecRect,
      LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : i.1 < d 0 <;> by_cases hj : j.1 < d 1 <;> by_cases hk : k.1 < d 2 <;>
      simp [hi, hj, hk]
  | add _ _ hx hy =>
    simp only [map_add, tensorCoord_add, rectTensorCoord_add] at hx hy ⊢
    rw [hx, hy]; split_ifs <;> simp

/-- Conciseness of a rectangular 3-tensor `S : RectTensor d`: all three flattenings have maximal
rank `d m`. -/
def IsConciseRect {d : Fin 3 → ℕ} (S : RectTensor d) : Prop :=
  ∀ m : Fin 3,
    Module.finrank ℂ
      (LinearMap.range (PiTensorProduct.flattening ℂ (fun r : Fin 3 ↦ Fin (d r) → ℂ) m S)) = d m

@[grind =] theorem isConciseRect_iff {d : Fin 3 → ℕ} {S : RectTensor d} :
    IsConciseRect S ↔
      ∀ m : Fin 3,
        Module.finrank ℂ
          (LinearMap.range (PiTensorProduct.flattening ℂ (fun r : Fin 3 ↦ Fin (d r) → ℂ) m S)) =
          d m := Iff.rfl

/-- For cubic dimensions `fun _ ↦ n`, `IsConciseRect` coincides with `IsConcise`. -/
theorem isConciseRect_iff_isConcise {n : ℕ} (T : CubeTensor n) :
    IsConciseRect (d := fun _ ↦ n) T ↔ IsConcise T :=
  (isConcise_iff_flattening_finrank T).symm

private noncomputable def linEquivToGL {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  let toMat (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦ f (Pi.single j (1 : ℂ)) i
  have hmul (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ) : toMat f *ᵥ v = f v := by
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply, Finset.sum_apply]
    conv_rhs => rw [hv, map_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, toMat, Matrix.of_apply, Finset.sum_apply, map_smul,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  ⟨toMat e.toLinearMap, toMat e.symm.toLinearMap,
    Matrix.ext_of_mulVec_single fun j ↦ by
      rw [← Matrix.mulVec_mulVec, hmul, hmul, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, Matrix.one_mulVec],
    Matrix.ext_of_mulVec_single fun j ↦ by
      rw [← Matrix.mulVec_mulVec, hmul, hmul, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, Matrix.one_mulVec]⟩

private lemma linEquivToGL_mulVec {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ) :
    (linEquivToGL e : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = e v := by
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℂ) := by
    ext i; simp [Pi.single_apply, Finset.sum_apply]
  conv_rhs => rw [hv, map_sum]
  ext i
  simp only [linEquivToGL, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, LinearEquiv.coe_coe]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma exists_linearEquiv_map_submodule_eq_zeroPad {n : ℕ}
    (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      W.map e.toLinearMap =
        LinearMap.range (zeroPadVecRect
          ((Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun ℂ))) := by
  set k : ℕ := Module.finrank ℂ W
  have hk : k ≤ n := (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun ℂ)
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl W
  have hCdim : Module.finrank ℂ C = n - k := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_fin_fun] at hsum; omega
  let eW : W ≃ₗ[ℂ] (Fin k → ℂ) :=
    LinearEquiv.ofFinrankEq W (Fin k → ℂ) (by rw [Module.finrank_fin_fun])
  let eC : C ≃ₗ[ℂ] (Fin (n - k) → ℂ) :=
    LinearEquiv.ofFinrankEq C (Fin (n - k) → ℂ) (by rw [Module.finrank_fin_fun, hCdim])
  let eSplit : ((Fin k → ℂ) × (Fin (n - k) → ℂ)) ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun p i ↦ if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
      invFun := fun v ↦ (fun i ↦ v (Fin.castLE hk i), fun j ↦ v ⟨k + j.1, by omega⟩)
      map_add' := fun _ _ ↦ by ext i; by_cases h : i.1 < k <;> simp [h]
      map_smul' := fun _ _ ↦ by ext i; by_cases h : i.1 < k <;> simp [h]
      left_inv := fun ⟨u, w⟩ ↦ by
        ext i
        · simp [i.2]
        · have hnot : ¬ (k + i.1 < k) := by omega
          simp [hnot]
      right_inv := fun v ↦ by
        ext i; by_cases h : i.1 < k
        · simp [h]
        · simp only [dite_eq_right h]
          exact congrArg v (Fin.ext (by dsimp; omega)) }
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    ((Submodule.prodEquivOfIsCompl W C hcompl).symm.trans (LinearEquiv.prodCongr eW eC)).trans
      eSplit
  refine ⟨e, le_antisymm ?_ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨eW ⟨w, hw⟩, ?_⟩
    have hpair : (Submodule.prodEquivOfIsCompl W C hcompl).symm w = (⟨w, hw⟩, 0) :=
      (Submodule.prodEquivOfIsCompl W C hcompl).symm_apply_eq.mpr (by simp)
    ext i
    simp only [e, LinearEquiv.coe_coe, LinearEquiv.trans_apply, hpair, LinearEquiv.prodCongr_apply,
      map_zero, eSplit, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      zeroPadVecRect, Pi.zero_apply]
    rfl
  · rintro _ ⟨u, rfl⟩
    refine ⟨(eW.symm u : Fin n → ℂ), (eW.symm u).2, ?_⟩
    have hpair :
        (Submodule.prodEquivOfIsCompl W C hcompl).symm (eW.symm u : Fin n → ℂ) = (eW.symm u, 0) :=
      (Submodule.prodEquivOfIsCompl W C hcompl).symm_apply_eq.mpr (by simp)
    ext i
    simp only [e, LinearEquiv.coe_coe, LinearEquiv.trans_apply, hpair, LinearEquiv.prodCongr_apply,
      LinearEquiv.apply_symm_apply, map_zero, eSplit, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, zeroPadVecRect, Pi.zero_apply]
    rfl

private lemma tensorCoord_eq_flattening_eval {n : ℕ} (T : CubeTensor n) (m : Fin 3)
    (i j k : Fin n) :
    ∃ ψ : Module.Dual ℂ (⨂[ℂ] _ : ({m}ᶜ : Set (Fin 3)), (Fin n → ℂ)),
      PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) m T ψ (![i, j, k] m) =
        tensorCoord T i j k := by
  let coords : ({m}ᶜ : Set (Fin 3)) → Fin n := fun r ↦ ![i, j, k] r.1
  let ψ : Module.Dual ℂ (⨂[ℂ] _ : ({m}ᶜ : Set (Fin 3)), (Fin n → ℂ)) :=
    (LinearMap.proj coords).comp
      (PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : ({m}ᶜ : Set (Fin 3)) ↦ Fin n)).toLinearMap
  refine ⟨ψ, ?_⟩
  induction T using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      PiTensorProduct.flattening_tprod, tensorCoord_smul, tensorCoord_tprod, ψ,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply,
      PiTensorProduct.piFunEquiv_tprod_apply, coords]
    have hprod :
        (∏ r : ({m}ᶜ : Set (Fin 3)), v r.1 (![i, j, k] r.1)) * v m (![i, j, k] m) =
          v 0 i * v 1 j * v 2 k := by
      have hsub :
          (∏ r : ({m}ᶜ : Set (Fin 3)), v r.1 (![i, j, k] r.1)) =
            ∏ q ∈ Finset.univ.erase m, v q (![i, j, k] q) :=
        Finset.prod_bij (fun r _ ↦ r.1)
          (fun r _ ↦ Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp r.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun q hq ↦ ⟨⟨q, Set.mem_compl_singleton_iff.mpr (Finset.mem_erase.mp hq).1⟩,
            Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsub, mul_comm,
        Finset.mul_prod_erase Finset.univ (fun q ↦ v q (![i, j, k] q)) (Finset.mem_univ m),
        Fin.prod_univ_three]
      rfl
    rw [mul_assoc, hprod]
    ring
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply, tensorCoord_add, hx, hy]

/-- **Section 1.1 Remark**: Every cubic 3-tensor `T : CubeTensor n` is `GL_n(ℂ)^3`-isomorphic to
the zero-padding of a concise rectangular subtensor `S : RectTensor d` with `d m ≤ n`. -/
theorem exists_areTensorIso_zeroPadRectTensor_isConcise {n : ℕ} (T : CubeTensor n) :
    ∃ (d : Fin 3 → ℕ) (hd : ∀ m, d m ≤ n) (S : RectTensor d),
      IsConciseRect S ∧ AreTensorIso T (zeroPadRectTensor hd S) := by
  let W : Fin 3 → Submodule ℂ (Fin n → ℂ) := fun m ↦
    LinearMap.range (PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) m T)
  let d : Fin 3 → ℕ := fun m ↦ Module.finrank ℂ (W m)
  have hd : ∀ m : Fin 3, d m ≤ n := fun m ↦
    (Submodule.finrank_le (W m)).trans_eq (Module.finrank_fin_fun ℂ)
  have hex : ∀ m : Fin 3, ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      (W m).map e.toLinearMap = LinearMap.range (zeroPadVecRect (hd m)) :=
    fun m ↦ exists_linearEquiv_map_submodule_eq_zeroPad (W m)
  choose e he using hex
  let g : TensorGroup n := fun m ↦ linEquivToGL (e m)
  let T' : CubeTensor n := tensorAction g T
  have hT'_map : T' = PiTensorProduct.map (fun m : Fin 3 ↦ (e m).toLinearMap) T := by
    change tensorAction g T = _
    rw [← LinearEquiv.coe_toLinearMap, tensorAction_def]
    congr 1; apply congrArg PiTensorProduct.map; funext m; apply LinearMap.ext; intro v
    exact linEquivToGL_mulVec (e m) v
  have hrange_T' (m : Fin 3) :
      LinearMap.range (PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) m T') =
        LinearMap.range (zeroPadVecRect (hd m)) := by
    rw [← he m]; apply le_antisymm
    · rintro _ ⟨ψ, rfl⟩
      rw [hT'_map, PiTensorProduct.flattening_map]
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
      let ψ' : Module.Dual ℂ (⨂[ℂ] _ : ({m}ᶜ : Set (Fin 3)), (Fin n → ℂ)) :=
        ψ.comp (PiTensorProduct.map fun r : ({m}ᶜ : Set (Fin 3)) ↦ (e r.1).symm.toLinearMap)
      refine ⟨ψ', ?_⟩
      rw [hT'_map, PiTensorProduct.flattening_map]
      congr 1; apply congrArg (PiTensorProduct.flattening ℂ (fun _ ↦ Fin n → ℂ) m T)
      rw [LinearMap.comp_assoc, ← PiTensorProduct.map_comp]
      have hid : (PiTensorProduct.map fun r : ({m}ᶜ : Set (Fin 3)) ↦
          (e r.1).symm.toLinearMap.comp (e r.1).toLinearMap) = LinearMap.id := by
        convert PiTensorProduct.map_id (R := ℂ) (s := fun _ : ({m}ᶜ : Set (Fin 3)) ↦ Fin n → ℂ)
        apply LinearMap.ext; intro v; simp
      rw [hid, LinearMap.comp_id]
  let S : RectTensor d := PiTensorProduct.map (fun m : Fin 3 ↦ truncVecRect (hd m)) T'
  have hpad : zeroPadRectTensor hd S = T' := by
    apply tensorCoord_ext; intro i j k
    have hS_coord (a : Fin (d 0)) (b : Fin (d 1)) (c : Fin (d 2)) :
        rectTensorCoord S a b c =
          tensorCoord T' (Fin.castLE (hd 0) a) (Fin.castLE (hd 1) b) (Fin.castLE (hd 2) c) := by
      dsimp only [S]
      induction T' using PiTensorProduct.induction_on with
      | smul_tprod r v =>
        simp [map_smul, PiTensorProduct.map_tprod, rectTensorCoord_tprod, tensorCoord_tprod,
          truncVecRect]
      | add _ _ hx hy => simp [map_add, hx, hy]
    rw [tensorCoord_zeroPadRectTensor]
    split_ifs with h
    · rw [hS_coord]; rfl
    · symm
      have hvanish (m : Fin 3) (hge : d m ≤ (![i, j, k] m).1) : tensorCoord T' i j k = 0 := by
        obtain ⟨ψ, hψ⟩ := tensorCoord_eq_flattening_eval T' m i j k
        rw [← hψ]
        have hmem :
            PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) m T' ψ ∈
              LinearMap.range (zeroPadVecRect (hd m)) := by
          rw [← hrange_T' m]; exact ⟨ψ, rfl⟩
        rcases hmem with ⟨u, hu⟩
        rw [← hu]
        simp only [zeroPadVecRect, LinearMap.coe_mk, AddHom.coe_mk]
        exact dite_eq_right (by omega)
      by_cases hi : i.1 < d 0
      · by_cases hj : j.1 < d 1
        · exact hvanish 2 (by simp; omega)
        · exact hvanish 1 (by simp; omega)
      · exact hvanish 0 (by simp; omega)
  have hconcise : IsConciseRect S := by
    intro m
    have hle1 :
        LinearMap.range (PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) m T') ≤
          (LinearMap.range (PiTensorProduct.flattening ℂ (fun r ↦ Fin (d r) → ℂ) m S)).map
            (zeroPadVecRect (hd m)) := by
      rintro _ ⟨ψ, rfl⟩
      rw [← hpad, zeroPadRectTensor_def, PiTensorProduct.flattening_map]
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    have hdim_T' :
        Module.finrank ℂ
            (LinearMap.range (PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) m T')) =
          d m := by
      rw [hrange_T' m, ← he m, ← LinearEquiv.finrank_eq ((e m).submoduleMap (W m))]
    have hge : d m ≤ Module.finrank ℂ
        (LinearMap.range (PiTensorProduct.flattening ℂ (fun r ↦ Fin (d r) → ℂ) m S)) := by
      calc d m
          = Module.finrank ℂ
              (LinearMap.range (PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) m T')) :=
            hdim_T'.symm
        _ ≤ Module.finrank ℂ
              ((LinearMap.range (PiTensorProduct.flattening ℂ (fun r ↦ Fin (d r) → ℂ) m S)).map
                (zeroPadVecRect (hd m))) := Submodule.finrank_mono hle1
        _ ≤ Module.finrank ℂ
              (LinearMap.range (PiTensorProduct.flattening ℂ (fun r ↦ Fin (d r) → ℂ) m S)) :=
            Submodule.finrank_map_le _ _
    have hle2 : Module.finrank ℂ
        (LinearMap.range (PiTensorProduct.flattening ℂ (fun r ↦ Fin (d r) → ℂ) m S)) ≤ d m :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)
    omega
  exact ⟨d, hd, S, hconcise, (areTensorIso_iff.mpr ⟨g, hpad.symm⟩).symm⟩

end ConciseSubtensor

/-! ### Stabilizer dimension under zero padding (`rem:padding`) -/

section ZeroPadding

private lemma eq_zero_of_sum_smul_slice_eq_zero {n : ℕ} {T : CubeTensor n} (hT : IsConcise T)
    (r : Fin 3) {v : Fin n → ℂ} (hv : ∑ p : Fin n, v p • slice r T p = 0) : v = 0 := by
  let Φ : (Fin n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun u ↦ ∑ p : Fin n, u p • slice r T p
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hrange : LinearMap.range Φ = sliceSpan r T := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      change ∑ p : Fin n, u p • slice r T p ∈ sliceSpan r T
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (slice_mem_sliceSpan r T p)
    · rw [sliceSpan_def, Submodule.span_le]; rintro _ ⟨p, rfl⟩
      refine ⟨Pi.single p (1 : ℂ), ?_⟩
      change ∑ q : Fin n, (Pi.single p (1 : ℂ) : Fin n → ℂ) q • slice r T q = slice r T p
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
      · simp
      · intro q _ hqp; simp [hqp]
  have hker : LinearMap.ker Φ = ⊥ := by
    have hnull := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hrange, (isConcise_iff_finrank_sliceSpan T).mp hT r, Module.finrank_fin_fun] at hnull
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hv_ker : v ∈ LinearMap.ker Φ := LinearMap.mem_ker.mpr hv
  rw [hker] at hv_ker
  exact hv_ker

private lemma sum_fin_castLE_eq {n m : ℕ} (hnm : n ≤ m) (f : Fin m → ℂ)
    (hf : ∀ p : Fin m, n ≤ p.1 → f p = 0) :
    ∑ p : Fin m, f p = ∑ p : Fin n, f (Fin.castLE hnm p) := by
  let s : Finset (Fin m) := Finset.univ.image (Fin.castLE hnm)
  have hzero : ∀ p ∈ (Finset.univ : Finset (Fin m)), p ∉ s → f p = 0 := by
    intro p _ hp
    apply hf p
    by_contra hlt
    exact hp (Finset.mem_image.mpr ⟨⟨p.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [← Finset.sum_subset (Finset.subset_univ s) hzero,
    Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hnm h]

private lemma mem_stabLie_zeroPadTensor_iff {n m : ℕ} (hnm : n ≤ m) {T : CubeTensor n}
    (hT : IsConcise T) (X : Fin 3 → Matrix (Fin m) (Fin m) ℂ) :
    X ∈ stabLie (zeroPadTensor hnm T) ↔
      (fun r ↦ Matrix.of fun a b : Fin n ↦ X r (Fin.castLE hnm a) (Fin.castLE hnm b)) ∈
          stabLie T ∧
        ∀ (r : Fin 3) (a : Fin m) (b : Fin n), n ≤ a.1 → X r a (Fin.castLE hnm b) = 0 := by
  constructor
  · intro hX
    have hcoord (i j k : Fin m) :
        (∑ p : Fin m, X 0 i p * tensorCoord (zeroPadTensor hnm T) p j k) +
          (∑ p : Fin m, X 1 j p * tensorCoord (zeroPadTensor hnm T) i p k) +
          (∑ p : Fin m, X 2 k p * tensorCoord (zeroPadTensor hnm T) i j p) = 0 := by
      have h0 := congrArg (fun S ↦ tensorCoord S i j k) (mem_stabLie_iff.mp hX)
      rwa [tensorCoord_infinitesimalAction, tensorCoord_zero] at h0
    refine ⟨?_, ?_⟩
    · rw [mem_stabLie_iff]; apply tensorCoord_ext; intro i j k
      rw [tensorCoord_infinitesimalAction, tensorCoord_zero]
      have hijk := hcoord (Fin.castLE hnm i) (Fin.castLE hnm j) (Fin.castLE hnm k)
      rw [sum_fin_castLE_eq hnm _ (fun p hp ↦ by
            rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]),
          sum_fin_castLE_eq hnm _ (fun p hp ↦ by
            rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]),
          sum_fin_castLE_eq hnm _ (fun p hp ↦ by
            rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero])] at hijk
      simpa only [tensorCoord_zeroPadTensor_castLE, Matrix.of_apply] using hijk
    · intro r a b ha
      fin_cases r
      · have hv : ∑ p : Fin n, X 0 a (Fin.castLE hnm p) • slice 0 T p = 0 := by
          ext j k
          simp only [Matrix.sum_apply, Matrix.smul_apply, slice_zero_apply, smul_eq_mul,
            Matrix.zero_apply]
          have hijk := hcoord a (Fin.castLE hnm j) (Fin.castLE hnm k)
          have h2 : ∑ p : Fin m, X 1 (Fin.castLE hnm j) p *
              tensorCoord (zeroPadTensor hnm T) a p (Fin.castLE hnm k) = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
          have h3 : ∑ p : Fin m, X 2 (Fin.castLE hnm k) p *
              tensorCoord (zeroPadTensor hnm T) a (Fin.castLE hnm j) p = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
          rw [h2, h3, add_zero, add_zero, sum_fin_castLE_eq hnm _ (fun p hp ↦ by
            rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero])] at hijk
          simpa only [tensorCoord_zeroPadTensor, Fin.val_castLE, Fin.is_lt, and_self,
            ↓reduceDIte] using hijk
        exact congrFun (eq_zero_of_sum_smul_slice_eq_zero hT 0 hv) b
      · have hv : ∑ p : Fin n, X 1 a (Fin.castLE hnm p) • slice 1 T p = 0 := by
          ext i k
          simp only [Matrix.sum_apply, Matrix.smul_apply, slice_one_apply, smul_eq_mul,
            Matrix.zero_apply]
          have hijk := hcoord (Fin.castLE hnm i) a (Fin.castLE hnm k)
          have h1 : ∑ p : Fin m, X 0 (Fin.castLE hnm i) p *
              tensorCoord (zeroPadTensor hnm T) p a (Fin.castLE hnm k) = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
          have h3 : ∑ p : Fin m, X 2 (Fin.castLE hnm k) p *
              tensorCoord (zeroPadTensor hnm T) (Fin.castLE hnm i) a p = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
          rw [h1, h3, zero_add, add_zero, sum_fin_castLE_eq hnm _ (fun p hp ↦ by
            rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero])] at hijk
          simpa only [tensorCoord_zeroPadTensor, Fin.val_castLE, Fin.is_lt, and_self,
            ↓reduceDIte] using hijk
        exact congrFun (eq_zero_of_sum_smul_slice_eq_zero hT 1 hv) b
      · have hv : ∑ p : Fin n, X 2 a (Fin.castLE hnm p) • slice 2 T p = 0 := by
          ext i j
          simp only [Matrix.sum_apply, Matrix.smul_apply, slice_two_apply, smul_eq_mul,
            Matrix.zero_apply]
          have hijk := hcoord (Fin.castLE hnm i) (Fin.castLE hnm j) a
          have h1 : ∑ p : Fin m, X 0 (Fin.castLE hnm i) p *
              tensorCoord (zeroPadTensor hnm T) p (Fin.castLE hnm j) a = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
          have h2 : ∑ p : Fin m, X 1 (Fin.castLE hnm j) p *
              tensorCoord (zeroPadTensor hnm T) (Fin.castLE hnm i) p a = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
          rw [h1, h2, zero_add, zero_add, sum_fin_castLE_eq hnm _ (fun p hp ↦ by
            rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero])] at hijk
          simpa only [tensorCoord_zeroPadTensor, Fin.val_castLE, Fin.is_lt, and_self,
            ↓reduceDIte] using hijk
        exact congrFun (eq_zero_of_sum_smul_slice_eq_zero hT 2 hv) b
  · rintro ⟨hTL, hBL⟩
    rw [mem_stabLie_iff]; apply tensorCoord_ext; intro i j k
    rw [tensorCoord_infinitesimalAction, tensorCoord_zero]
    by_cases hi : i.1 < n
    · by_cases hj : j.1 < n
      · by_cases hk : k.1 < n
        · rw [sum_fin_castLE_eq hnm _ (fun p hp ↦ by
                rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]),
              sum_fin_castLE_eq hnm _ (fun p hp ↦ by
                rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]),
              sum_fin_castLE_eq hnm _ (fun p hp ↦ by
                rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero])]
          have h0 := congrArg (fun S ↦ tensorCoord S ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨k.1, hk⟩)
            (mem_stabLie_iff.mp hTL)
          rw [tensorCoord_infinitesimalAction, tensorCoord_zero] at h0
          have hci : Fin.castLE hnm ⟨i.1, hi⟩ = i := Fin.ext rfl
          have hcj : Fin.castLE hnm ⟨j.1, hj⟩ = j := Fin.ext rfl
          have hck : Fin.castLE hnm ⟨k.1, hk⟩ = k := Fin.ext rfl
          simpa only [tensorCoord_zeroPadTensor, Fin.val_castLE, Fin.is_lt, hi, hj, hk, and_self,
            ↓reduceDIte, Matrix.of_apply, hci, hcj, hck] using h0
        · have h1 : ∑ p : Fin m, X 0 i p * tensorCoord (zeroPadTensor hnm T) p j k = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
          have h2 : ∑ p : Fin m, X 1 j p * tensorCoord (zeroPadTensor hnm T) i p k = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
          have h3 : ∑ p : Fin m, X 2 k p * tensorCoord (zeroPadTensor hnm T) i j p = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              by_cases hp : p.1 < n
              · have := hBL 2 k ⟨p.1, hp⟩ (by omega)
                change X 2 k p = 0 at this
                rw [this, zero_mul]
              · rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
          rw [h1, h2, h3, add_zero, add_zero]
      · have h1 : ∑ p : Fin m, X 0 i p * tensorCoord (zeroPadTensor hnm T) p j k = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
        have h2 : ∑ p : Fin m, X 1 j p * tensorCoord (zeroPadTensor hnm T) i p k = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            by_cases hp : p.1 < n
            · have := hBL 1 j ⟨p.1, hp⟩ (by omega)
              change X 1 j p = 0 at this
              rw [this, zero_mul]
            · rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
        have h3 : ∑ p : Fin m, X 2 k p * tensorCoord (zeroPadTensor hnm T) i j p = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
        rw [h1, h2, h3, add_zero, add_zero]
    · have h1 : ∑ p : Fin m, X 0 i p * tensorCoord (zeroPadTensor hnm T) p j k = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          by_cases hp : p.1 < n
          · have := hBL 0 i ⟨p.1, hp⟩ (by omega)
            change X 0 i p = 0 at this
            rw [this, zero_mul]
          · rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
      have h2 : ∑ p : Fin m, X 1 j p * tensorCoord (zeroPadTensor hnm T) i p k = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
      have h3 : ∑ p : Fin m, X 2 k p * tensorCoord (zeroPadTensor hnm T) i j p = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          rw [tensorCoord_zeroPadTensor, dite_eq_right (by omega), mul_zero]
      rw [h1, h2, h3, add_zero, add_zero]

/-- **Section 1.1 Remark (`rem:padding`)**: Padding a concise tensor `T : CubeTensor n` with zeros
to `CubeTensor m` (`n ≤ m`) increases the stabilizer dimension by `3 * m * (m - n)`. -/
theorem stabDim_zeroPadTensor {n m : ℕ} (hnm : n ≤ m) {T : CubeTensor n} (hT : IsConcise T) :
    stabDim (zeroPadTensor hnm T) = stabDim T + 3 * m * (m - n) := by
  rw [stabDim_eq_finrank_stabLie, stabDim_eq_finrank_stabLie]
  let e : stabLie (zeroPadTensor hnm T) ≃ₗ[ℂ]
      stabLie T × (Fin 3 → Fin m → Fin (m - n) → ℂ) :=
    { toFun := fun X ↦
        (⟨fun r ↦ Matrix.of fun a b : Fin n ↦ X.1 r (Fin.castLE hnm a) (Fin.castLE hnm b),
            ((mem_stabLie_zeroPadTensor_iff hnm hT X.1).mp X.2).1⟩,
         fun r i j ↦ X.1 r i ⟨n + j.1, by omega⟩)
      invFun := fun p ↦
        ⟨fun r ↦ Matrix.of fun i j ↦
            if hj : j.1 < n then
              if hi : i.1 < n then p.1.1 r ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
            else p.2 r i ⟨j.1 - n, by omega⟩,
          (mem_stabLie_zeroPadTensor_iff hnm hT _).mpr
            ⟨by convert p.1.2 using 1; funext r; ext a b; simp,
             fun r a b ha ↦ by simp [show ¬ a.1 < n by omega]⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun X ↦ by
        apply Subtype.ext; funext r; ext i j
        simp only [Matrix.of_apply]
        by_cases hj : j.1 < n
        · by_cases hi : i.1 < n
          · simp [hi, hj]
          · simp only [hj, hi, ↓reduceDIte]
            exact (((mem_stabLie_zeroPadTensor_iff hnm hT X.1).mp X.2).2 r i ⟨j.1, hj⟩
              (by omega)).symm
        · simp only [hj, ↓reduceDIte]
          exact congrArg (X.1 r i) (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨Y, R⟩ ↦ by
        apply Prod.ext
        · apply Subtype.ext; funext r; ext a b; simp
        · funext r i j
          have hnot : ¬ n + j.1 < n := by omega
          simp only [Matrix.of_apply, hnot, ↓reduceDIte]
          exact congrArg (R r i) (Fin.ext (by dsimp; omega)) }
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Module.finrank_self]
  ring

end ZeroPadding

/-! ### Trivial scalar symmetries `K` (`rem:conventions` (1)) -/

section TrivialSymmetries

/-- The trivial scalar symmetry subgroup
`K = {(a I, b I, c I) ∈ GL_n(ℂ)^3 | a b c = 1}` of `TensorGroup n`. -/
def trivialSymmetrySubgroup (n : ℕ) : Subgroup (TensorGroup n) where
  carrier := {g : TensorGroup n | ∃ a b c : ℂˣ, a * b * c = 1 ∧
    (g 0 : Matrix (Fin n) (Fin n) ℂ) = (a : ℂ) • 1 ∧
    (g 1 : Matrix (Fin n) (Fin n) ℂ) = (b : ℂ) • 1 ∧
    (g 2 : Matrix (Fin n) (Fin n) ℂ) = (c : ℂ) • 1}
  one_mem' := ⟨1, 1, 1, by simp, by simp, by simp, by simp⟩
  mul_mem' := by
    rintro g h ⟨a₁, b₁, c₁, h₁, hg0, hg1, hg2⟩ ⟨a₂, b₂, c₂, h₂, hh0, hh1, hh2⟩
    refine ⟨a₁ * a₂, b₁ * b₂, c₁ * c₂, ?_, ?_, ?_, ?_⟩
    · calc a₁ * a₂ * (b₁ * b₂) * (c₁ * c₂) = (a₁ * b₁ * c₁) * (a₂ * b₂ * c₂) := by
            ext; push_cast; ring
        _ = 1 := by rw [h₁, h₂, mul_one]
    · simp only [Pi.mul_apply, Units.val_mul, hg0, hh0, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]; rw [mul_comm]
    · simp only [Pi.mul_apply, Units.val_mul, hg1, hh1, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]; rw [mul_comm]
    · simp only [Pi.mul_apply, Units.val_mul, hg2, hh2, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]; rw [mul_comm]
  inv_mem' := by
    rintro g ⟨a, b, c, habc, hg0, hg1, hg2⟩
    have hinv (u : Matrix.GeneralLinearGroup (Fin n) ℂ) (x : ℂˣ)
        (hu : (u : Matrix (Fin n) (Fin n) ℂ) = (x : ℂ) • 1) :
        ((u⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
          ((x⁻¹ : ℂˣ) : ℂ) • 1 := by
      calc ((u⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
          = ((u⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
              ((u : Matrix (Fin n) (Fin n) ℂ) * (((x⁻¹ : ℂˣ) : ℂ) • 1)) := by
            rw [hu, Matrix.smul_mul, Matrix.one_mul, smul_smul,
              ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, Matrix.mul_one]
        _ = (((u⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
              (u : Matrix (Fin n) (Fin n) ℂ)) * (((x⁻¹ : ℂˣ) : ℂ) • 1) := by rw [Matrix.mul_assoc]
        _ = ((x⁻¹ : ℂˣ) : ℂ) • 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    refine ⟨a⁻¹, b⁻¹, c⁻¹, ?_, hinv (g 0) a hg0, hinv (g 1) b hg1, hinv (g 2) c hg2⟩
    calc a⁻¹ * b⁻¹ * c⁻¹ = (a * b * c)⁻¹ := by simp only [mul_inv_rev]; ac_rfl
      _ = 1 := by rw [habc, inv_one]

theorem trivialSymmetrySubgroup_def (n : ℕ) :
    (trivialSymmetrySubgroup n : Set (TensorGroup n)) =
      {g : TensorGroup n | ∃ a b c : ℂˣ, a * b * c = 1 ∧
        (g 0 : Matrix (Fin n) (Fin n) ℂ) = (a : ℂ) • 1 ∧
        (g 1 : Matrix (Fin n) (Fin n) ℂ) = (b : ℂ) • 1 ∧
        (g 2 : Matrix (Fin n) (Fin n) ℂ) = (c : ℂ) • 1} := by rfl

@[simp, grind =] theorem mem_trivialSymmetrySubgroup_iff {n : ℕ} {g : TensorGroup n} :
    g ∈ trivialSymmetrySubgroup n ↔
      ∃ a b c : ℂˣ, a * b * c = 1 ∧
        (g 0 : Matrix (Fin n) (Fin n) ℂ) = (a : ℂ) • 1 ∧
        (g 1 : Matrix (Fin n) (Fin n) ℂ) = (b : ℂ) • 1 ∧
        (g 2 : Matrix (Fin n) (Fin n) ℂ) = (c : ℂ) • 1 := Iff.rfl

/-- Every trivial scalar symmetry fixes every tensor `T : CubeTensor n`. -/
theorem trivialSymmetrySubgroup_le_stabilizerSubgroup {n : ℕ} (T : CubeTensor n) :
    trivialSymmetrySubgroup n ≤ stabilizerSubgroup T := by
  rintro g ⟨a, b, c, habc, hg0, hg1, hg2⟩
  rw [mem_stabilizerSubgroup_iff]
  apply tensorCoord_ext; intro i j k
  rw [tensorCoord_tensorAction, hg0, hg1, hg2]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · have h1 : (a : ℂ) * (b : ℂ) * (c : ℂ) = 1 := by
          rw [← Units.val_mul, ← Units.val_mul, habc, Units.val_one]
        simp [h1]
      · intro p _ hpk; simp [Ne.symm hpk]
    · intro q _ hqj; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hqj]
  · intro r _ hri
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hri]

/-- The Lie algebra `{(a I, b I, c I) | a + b + c = 0}` of the trivial symmetry subgroup `K`. -/
def trivialSymmetryLie (n : ℕ) : Submodule ℂ (Fin 3 → Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | ∃ a b c : ℂ, a + b + c = 0 ∧ X 0 = a • 1 ∧ X 1 = b • 1 ∧ X 2 = c • 1}
  zero_mem' := ⟨0, 0, 0, by ring, by simp, by simp, by simp⟩
  add_mem' := by
    rintro X Y ⟨a₁, b₁, c₁, h₁, hX0, hX1, hX2⟩ ⟨a₂, b₂, c₂, h₂, hY0, hY1, hY2⟩
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by linear_combination h₁ + h₂, ?_, ?_, ?_⟩ <;>
      simp [add_smul, hX0, hX1, hX2, hY0, hY1, hY2]
  smul_mem' := by
    rintro r X ⟨a, b, c, habc, hX0, hX1, hX2⟩
    refine ⟨r * a, r * b, r * c, by linear_combination r * habc, ?_, ?_, ?_⟩ <;>
      simp [smul_smul, hX0, hX1, hX2]

theorem trivialSymmetryLie_def (n : ℕ) :
    (trivialSymmetryLie n : Set (Fin 3 → Matrix (Fin n) (Fin n) ℂ)) =
      {X | ∃ a b c : ℂ, a + b + c = 0 ∧ X 0 = a • 1 ∧ X 1 = b • 1 ∧ X 2 = c • 1} := by rfl

@[simp, grind =] theorem mem_trivialSymmetryLie_iff {n : ℕ}
    {X : Fin 3 → Matrix (Fin n) (Fin n) ℂ} :
    X ∈ trivialSymmetryLie n ↔
      ∃ a b c : ℂ, a + b + c = 0 ∧ X 0 = a • 1 ∧ X 1 = b • 1 ∧ X 2 = c • 1 := Iff.rfl

/-- The trivial symmetry Lie algebra lies inside `stabLie T` for every tensor `T`. -/
theorem trivialSymmetryLie_le_stabLie {n : ℕ} (T : CubeTensor n) :
    trivialSymmetryLie n ≤ stabLie T := by
  rintro X ⟨a, b, c, habc, hX0, hX1, hX2⟩
  rw [mem_stabLie_iff]; apply tensorCoord_ext; intro i j k
  rw [tensorCoord_infinitesimalAction, tensorCoord_zero, hX0, hX1, hX2]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  linear_combination tensorCoord T i j k * habc

/-- For `n > 0`, the trivial symmetry Lie algebra has dimension `2`. -/
theorem finrank_trivialSymmetryLie {n : ℕ} (hn : 0 < n) :
    Module.finrank ℂ (trivialSymmetryLie n) = 2 := by
  let z : Fin n := ⟨0, hn⟩
  let e : (ℂ × ℂ) ≃ₗ[ℂ] trivialSymmetryLie n :=
    { toFun := fun p ↦ ⟨![p.1 • 1, p.2 • 1, (-(p.1 + p.2)) • 1],
        ⟨p.1, p.2, -(p.1 + p.2), by ring, rfl, rfl, rfl⟩⟩
      invFun := fun X ↦ (X.1 0 z z, X.1 1 z z)
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
        apply Subtype.ext; funext m; ext i j
        fin_cases m <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Prod.fst_add, Prod.snd_add,
            Submodule.coe_add, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons] <;> ring
      map_smul' := fun r ⟨a, b⟩ ↦ by
        apply Subtype.ext; funext m; ext i j
        fin_cases m <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Prod.smul_fst, Prod.smul_snd,
            RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons] <;> ring
      left_inv := fun ⟨a, b⟩ ↦ by simp [z]
      right_inv := fun X ↦ by
        rcases X.2 with ⟨a, b, c, habc, h0, h1, h2⟩
        have hc : -(a + b) = c := by linear_combination -habc
        apply Subtype.ext; funext m
        fin_cases m
        · simp [h0]
        · simp [h1]
        · simp [h0, h1, h2, hc] }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_self]

/-- For `n > 0`, every tensor `T : CubeTensor n` has stabilizer dimension at least `2`. -/
theorem two_le_stabDim {n : ℕ} (hn : 0 < n) (T : CubeTensor n) : 2 ≤ stabDim T := by
  rw [stabDim_eq_finrank_stabLie, ← finrank_trivialSymmetryLie hn]
  exact Submodule.finrank_mono (trivialSymmetryLie_le_stabLie T)

/-- **Section 1.5 `rem:conventions` (1)**: Quotienting the stabilizer Lie algebra by the trivial
symmetry Lie algebra reduces the dimension by `2`: `dim (𝔤_T / 𝔨) = dim G_T - 2`. -/
theorem finrank_stabLie_quot_trivialSymmetry {n : ℕ} (hn : 0 < n) (T : CubeTensor n) :
    Module.finrank ℂ (stabLie T ⧸ (trivialSymmetryLie n).comap (stabLie T).subtype) =
      stabDim T - 2 := by
  set K' : Submodule ℂ (stabLie T) := (trivialSymmetryLie n).comap (stabLie T).subtype
  have hsum := Submodule.finrank_quotient_add_finrank K'
  let eK : K' ≃ₗ[ℂ] trivialSymmetryLie n :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, trivialSymmetryLie_le_stabLie T y.2⟩, y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hK : Module.finrank ℂ K' = 2 := by
    rw [LinearEquiv.finrank_eq eK, finrank_trivialSymmetryLie hn]
  rw [hK, ← stabDim_eq_finrank_stabLie] at hsum
  omega

end TrivialSymmetries

/-! ### Special linear group stabilizer `G'_T` and `δ(T)` (`rem:conventions` (2)) -/

section SpecialLinearConvention

/-- The `SL_n(ℂ)^3` stabilizer subgroup
`G'_T = {g ∈ SL_n(ℂ)^3 | g · T = T}`. -/
def slThreeStabSubgroup {n : ℕ} (T : CubeTensor n) :
    Subgroup (Fin 3 → Matrix.SpecialLinearGroup (Fin n) ℂ) where
  carrier := {g | tensorAction (fun m ↦ Matrix.SpecialLinearGroup.toGL (g m)) T = T}
  one_mem' := by
    change tensorAction (fun m ↦ Matrix.SpecialLinearGroup.toGL (1 : _)) T = T
    have h1 : (fun _ : Fin 3 ↦ Matrix.SpecialLinearGroup.toGL
        (1 : Matrix.SpecialLinearGroup (Fin n) ℂ)) = (1 : TensorGroup n) := by
      funext _; exact map_one _
    rw [h1, tensorAction_one]
    rfl
  mul_mem' := by
    intro g h hg hh
    change tensorAction (fun m ↦ Matrix.SpecialLinearGroup.toGL ((g * h) m)) T = T
    have hmul :
        (fun m ↦ Matrix.SpecialLinearGroup.toGL ((g * h) m)) =
          (fun m ↦ Matrix.SpecialLinearGroup.toGL (g m)) *
            (fun m ↦ Matrix.SpecialLinearGroup.toGL (h m)) := by
      funext m; simp [map_mul]
    rw [hmul, tensorAction_mul, hh, hg]
  inv_mem' := by
    intro g hg
    change tensorAction (fun m ↦ Matrix.SpecialLinearGroup.toGL (g⁻¹ m)) T = T
    have hinv :
        (fun m ↦ Matrix.SpecialLinearGroup.toGL (g⁻¹ m)) =
          (fun m ↦ Matrix.SpecialLinearGroup.toGL (g m))⁻¹ := by
      funext m; simp [map_inv]
    rw [hinv]
    calc tensorAction (fun m ↦ Matrix.SpecialLinearGroup.toGL (g m))⁻¹ T
        = tensorAction (fun m ↦ Matrix.SpecialLinearGroup.toGL (g m))⁻¹
            (tensorAction (fun m ↦ Matrix.SpecialLinearGroup.toGL (g m)) T) := by rw [hg]
      _ = T := by rw [← tensorAction_mul, inv_mul_cancel, tensorAction_one]; rfl

theorem slThreeStabSubgroup_def {n : ℕ} (T : CubeTensor n) :
    (slThreeStabSubgroup T : Set (Fin 3 → Matrix.SpecialLinearGroup (Fin n) ℂ)) =
      {g | tensorAction (fun m ↦ Matrix.SpecialLinearGroup.toGL (g m)) T = T} := by rfl

@[simp, grind =] theorem mem_slThreeStabSubgroup_iff {n : ℕ} {T : CubeTensor n}
    {g : Fin 3 → Matrix.SpecialLinearGroup (Fin n) ℂ} :
    g ∈ slThreeStabSubgroup T ↔
      tensorAction (fun m ↦ Matrix.SpecialLinearGroup.toGL (g m)) T = T := Iff.rfl

/-- The Lie algebra `𝔤'_T = {X ∈ 𝔤_T | ∀ m, tr(X m) = 0}` of the `SL_n(ℂ)^3` stabilizer `G'_T`. -/
def slThreeStabLie {n : ℕ} (T : CubeTensor n) :
    Submodule ℂ (Fin 3 → Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | X ∈ stabLie T ∧ ∀ m : Fin 3, (X m).trace = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ by simp⟩
  add_mem' := fun ha hb ↦
    ⟨Submodule.add_mem _ ha.1 hb.1, fun m ↦ by simp [Matrix.trace_add, ha.2 m, hb.2 m]⟩
  smul_mem' := fun c _ ha ↦
    ⟨Submodule.smul_mem _ c ha.1, fun m ↦ by simp [Matrix.trace_smul, ha.2 m]⟩

theorem slThreeStabLie_def {n : ℕ} (T : CubeTensor n) :
    (slThreeStabLie T : Set (Fin 3 → Matrix (Fin n) (Fin n) ℂ)) =
      {X | X ∈ stabLie T ∧ ∀ m : Fin 3, (X m).trace = 0} := by rfl

@[simp, grind =] theorem mem_slThreeStabLie_iff {n : ℕ} {T : CubeTensor n}
    {X : Fin 3 → Matrix (Fin n) (Fin n) ℂ} :
    X ∈ slThreeStabLie T ↔ X ∈ stabLie T ∧ ∀ m : Fin 3, (X m).trace = 0 := Iff.rfl

/-- The trace triple linear map `𝔤_T → ℂ^3`, `X ↦ (tr (X 0), tr (X 1), tr (X 2))`, which is the
differential of `(det, det, det) : G_T → (ℂ*)^3`. -/
def traceTripleMap {n : ℕ} (T : CubeTensor n) : stabLie T →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun X m := (X.1 m).trace
  map_add' _ _ := by funext m; simp [Matrix.trace_add]
  map_smul' _ _ := by funext m; simp [Matrix.trace_smul]

theorem traceTripleMap_def {n : ℕ} (T : CubeTensor n) :
    traceTripleMap T =
      { toFun := fun X m ↦ (X.1 m).trace
        map_add' := fun _ _ ↦ by funext m; simp [Matrix.trace_add]
        map_smul' := fun _ _ ↦ by funext m; simp [Matrix.trace_smul] } := by rfl

@[simp, grind =] theorem traceTripleMap_apply {n : ℕ} (T : CubeTensor n) (X : stabLie T)
    (m : Fin 3) : traceTripleMap T X m = (X.1 m).trace := by rfl

/-- The dimension `δ(T)` of the image of `G_T` under `(det, det, det)` (computed via the rank of
its differential `traceTripleMap T`). -/
noncomputable def detImageDim {n : ℕ} (T : CubeTensor n) : ℕ :=
  Module.finrank ℂ (LinearMap.range (traceTripleMap T))

theorem detImageDim_def {n : ℕ} (T : CubeTensor n) :
    detImageDim T = Module.finrank ℂ (LinearMap.range (traceTripleMap T)) := by rfl

/-- Defining Hopf ideal of `SL_n(ℂ)^3` inside `glThreeHopfAlgebra n`. -/
noncomputable def slThreeDefiningHopfIdeal (n : ℕ) :
    TauCeti.HopfIdeal ℂ (glThreeHopfAlgebra n) :=
  ((TauCeti.SpecialLinear.definingHopfIdeal ℂ n).map (glThreeIncl n 0)) ⊔
    ((TauCeti.SpecialLinear.definingHopfIdeal ℂ n).map (glThreeIncl n 1)) ⊔
    ((TauCeti.SpecialLinear.definingHopfIdeal ℂ n).map (glThreeIncl n 2))

theorem slThreeDefiningHopfIdeal_def (n : ℕ) :
    slThreeDefiningHopfIdeal n =
      ((TauCeti.SpecialLinear.definingHopfIdeal ℂ n).map (glThreeIncl n 0)) ⊔
        ((TauCeti.SpecialLinear.definingHopfIdeal ℂ n).map (glThreeIncl n 1)) ⊔
        ((TauCeti.SpecialLinear.definingHopfIdeal ℂ n).map (glThreeIncl n 2)) := by rfl

/-- Stabilizer Hopf ideal of `T` in `SL_n(ℂ)^3` inside `glThreeHopfAlgebra n`. -/
noncomputable def slThreeStabHopfIdeal {n : ℕ} (T : CubeTensor n) :
    TauCeti.HopfIdeal ℂ (glThreeHopfAlgebra n) :=
  stabHopfIdeal T ⊔ slThreeDefiningHopfIdeal n

theorem slThreeStabHopfIdeal_def {n : ℕ} (T : CubeTensor n) :
    slThreeStabHopfIdeal T = stabHopfIdeal T ⊔ slThreeDefiningHopfIdeal n := by rfl

/-- Algebraic-group dimension `dim G'_T` via Krull dimension of
`𝒪(GL_n^3) / I(G'_T)`. -/
noncomputable def slThreeStabDim {n : ℕ} (T : CubeTensor n) : ℕ :=
  ((ringKrullDim (glThreeHopfAlgebra n ⧸ (slThreeStabHopfIdeal T).toIdeal)).unbotD 0).toNat

theorem slThreeStabDim_def {n : ℕ} (T : CubeTensor n) :
    slThreeStabDim T =
      ((ringKrullDim (glThreeHopfAlgebra n ⧸ (slThreeStabHopfIdeal T).toIdeal)).unbotD 0).toNat :=
  by rfl

private lemma mem_quotientPointsSubgroup_sup_iff {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    (I J : TauCeti.HopfIdeal ℂ H) (f : WithConv (H →ₐ[ℂ] ℂ)) :
    f ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (CommHopfAlgCat.of ℂ H) (I ⊔ J) (CommAlgCat.of ℂ ℂ) ↔
      f ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (CommHopfAlgCat.of ℂ H) I (CommAlgCat.of ℂ ℂ) ∧
        f ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (CommHopfAlgCat.of ℂ H) J (CommAlgCat.of ℂ ℂ) := by
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
    TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
    TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  constructor
  · intro h
    exact ⟨fun x hx ↦
        h x (TauCeti.HopfIdeal.mem_sup.mpr ⟨x, hx, 0, J.toIdeal.zero_mem, add_zero x⟩),
      fun y hy ↦
        h y (TauCeti.HopfIdeal.mem_sup.mpr ⟨0, I.toIdeal.zero_mem, y, hy, zero_add y⟩)⟩
  · rintro ⟨hI, hJ⟩ w hw
    rcases TauCeti.HopfIdeal.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, hI x hx, hJ y hy, add_zero]

/-- The `ℂ`-points of `𝒪(GL_n^3) / I(G'_T)` correspond to `G_T ∩ SL_n(ℂ)^3`. -/
theorem mem_quotientPointsSubgroup_slThreeStabHopfIdeal_iff {n : ℕ} (T : CubeTensor n)
    (f : WithConv (glThreeHopfAlgebra n →ₐ[ℂ] ℂ)) :
    f ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (CommHopfAlgCat.of ℂ (glThreeHopfAlgebra n)) (slThreeStabHopfIdeal T)
        (CommAlgCat.of ℂ ℂ) ↔
      glThreePointsEquiv n f ∈ stabilizerSubgroup T ∧
        ∀ m : Fin 3, (glThreePointsEquiv n f m : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
  have hmap (m : Fin 3) :
      f ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (CommHopfAlgCat.of ℂ (glThreeHopfAlgebra n))
          ((TauCeti.SpecialLinear.definingHopfIdeal ℂ n).map (glThreeIncl n m))
          (CommAlgCat.of ℂ ℂ) ↔
        (glThreePointsEquiv n f m : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    have h1 := TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff
      (H := CommHopfAlgCat.of ℂ (glOneHopfAlgebra n))
      (K := CommHopfAlgCat.of ℂ (glThreeHopfAlgebra n))
      (CommHopfAlgCat.ofHom (glThreeIncl n m))
      (TauCeti.SpecialLinear.definingHopfIdeal ℂ n) (CommAlgCat.of ℂ ℂ) f
    have h2 := TauCeti.SpecialLinear.mem_definingPointsSubgroup_iff_det_eq_one (R := ℂ) (A := ℂ) n
      (BialgHom.mapDomain (glThreeIncl n m) f)
    rw [glThreePointsEquiv_apply]
    exact h1.trans h2
  rw [slThreeStabHopfIdeal_def, slThreeDefiningHopfIdeal_def,
    mem_quotientPointsSubgroup_sup_iff, mem_quotientPointsSubgroup_stabHopfIdeal_iff,
    mem_quotientPointsSubgroup_sup_iff, mem_quotientPointsSubgroup_sup_iff,
    hmap 0, hmap 1, hmap 2]
  exact ⟨fun ⟨hS, ⟨h0, h1⟩, h2⟩ ↦ ⟨hS, fun m ↦ by fin_cases m <;> assumption⟩,
    fun ⟨hS, hdet⟩ ↦ ⟨hS, ⟨hdet 0, hdet 1⟩, hdet 2⟩⟩

private lemma differential_transport_aux {R H M N : Type*}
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

private lemma differential_standardComodule_aux (n : ℕ)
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

private lemma differential_corestrict_gl_aux {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    (n : ℕ) (φ : glOneHopfAlgebra n →ₐc[ℂ] H)
    (d : Derivation ℂ H (TauCeti.Bialgebra.CounitAlgebra ℂ H ℂ)) (w : Fin n → ℂ) :
    (let _ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n φ
     TauCeti.Comodule.differential (R := ℂ) (H := H) (M := Fin n → ℂ) d w) =
      TauCeti.GeneralLinear.tangentMatrix n (TauCeti.derivationComp (B := ℂ) φ d) *ᵥ w := by
  let _ := TauCeti.GeneralLinear.standardComodule ℂ n
  simpa only [differential_standardComodule_aux] using
    TauCeti.Comodule.differential_corestrict (R := ℂ) (H := glOneHopfAlgebra n) (M := Fin n → ℂ)
      φ d w

private noncomputable def glThreeTangentEquivAux (n : ℕ) :
    Derivation ℂ (glThreeHopfAlgebra n)
        (TauCeti.Bialgebra.CounitAlgebra ℂ (glThreeHopfAlgebra n) ℂ) ≃ₗ[ℂ]
      (Fin 3 → Matrix (Fin n) (Fin n) ℂ) :=
  let eTwo := (Derivation.tensorProductLieEquiv (R := ℂ) (B := ℂ)
    (H₁ := glOneHopfAlgebra n) (H₂ := glOneHopfAlgebra n)).toLinearEquiv.trans
    (LinearEquiv.prodCongr
      (TauCeti.GeneralLinear.tangentLinearEquivMatrix (R := ℂ) (B := ℂ) n)
      (TauCeti.GeneralLinear.tangentLinearEquivMatrix (R := ℂ) (B := ℂ) n))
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
    (LinearEquiv.prodCongr eTwo
      (TauCeti.GeneralLinear.tangentLinearEquivMatrix (R := ℂ) (B := ℂ) n))).trans ePair

private lemma glThreeTangentEquivAux_apply {n : ℕ}
    (d : Derivation ℂ (glThreeHopfAlgebra n)
      (TauCeti.Bialgebra.CounitAlgebra ℂ (glThreeHopfAlgebra n) ℂ)) (m : Fin 3) :
    glThreeTangentEquivAux n d m =
      TauCeti.GeneralLinear.tangentMatrix n
        (TauCeti.derivationComp (B := ℂ) (glThreeIncl n m) d) := by
  fin_cases m
  · simp only [glThreeTangentEquivAux, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LieEquiv.coe_toLinearEquiv, Derivation.tensorProductLieEquiv_apply,
      TauCeti.GeneralLinear.tangentLinearEquivMatrix_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change TauCeti.GeneralLinear.tangentMatrix n
        (TauCeti.derivationComp (B := ℂ)
          (TauCeti.Bialgebra.TensorProduct.includeLeft (R := ℂ)
            (H₁ := glOneHopfAlgebra n) (H₂ := glOneHopfAlgebra n))
          (TauCeti.derivationComp (B := ℂ)
            (TauCeti.Bialgebra.TensorProduct.includeLeft (R := ℂ)
              (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)) d)) =
      TauCeti.GeneralLinear.tangentMatrix n (TauCeti.derivationComp (B := ℂ) (glThreeIncl n 0) d)
    rw [glThreeIncl_zero_def, glTwoInclLeft_def, TauCeti.derivationComp_comp]; rfl
  · simp only [glThreeTangentEquivAux, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LieEquiv.coe_toLinearEquiv, Derivation.tensorProductLieEquiv_apply,
      TauCeti.GeneralLinear.tangentLinearEquivMatrix_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change TauCeti.GeneralLinear.tangentMatrix n
        (TauCeti.derivationComp (B := ℂ)
          (TauCeti.Bialgebra.TensorProduct.includeRight (R := ℂ)
            (H₁ := glOneHopfAlgebra n) (H₂ := glOneHopfAlgebra n))
          (TauCeti.derivationComp (B := ℂ)
            (TauCeti.Bialgebra.TensorProduct.includeLeft (R := ℂ)
              (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)) d)) =
      TauCeti.GeneralLinear.tangentMatrix n (TauCeti.derivationComp (B := ℂ) (glThreeIncl n 1) d)
    rw [glThreeIncl_one_def, glTwoInclRight_def, TauCeti.derivationComp_comp]; rfl
  · simp only [glThreeTangentEquivAux, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LieEquiv.coe_toLinearEquiv, Derivation.tensorProductLieEquiv_apply,
      TauCeti.GeneralLinear.tangentLinearEquivMatrix_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change TauCeti.GeneralLinear.tangentMatrix n
        (TauCeti.derivationComp (B := ℂ)
          (TauCeti.Bialgebra.TensorProduct.includeRight (R := ℂ)
            (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)) d) =
      TauCeti.GeneralLinear.tangentMatrix n (TauCeti.derivationComp (B := ℂ) (glThreeIncl n 2) d)
    rw [glThreeIncl_two_def]

private lemma differential_cubeTensorComodule_aux (n : ℕ)
    (d : Derivation ℂ (glThreeHopfAlgebra n)
      (TauCeti.Bialgebra.CounitAlgebra ℂ (glThreeHopfAlgebra n) ℂ)) (T : CubeTensor n) :
    (let _ := cubeTensorComodule n
     TauCeti.Comodule.differential (R := ℂ) (H := glThreeHopfAlgebra n)
       (M := CubeTensor n) d T) =
      infinitesimalAction (glThreeTangentEquivAux n d) T := by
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
    have htr := differential_transport_aux (R := ℂ) (H := glThreeHopfAlgebra n)
      (cubeTensorEquivTensor n) d ((v 0 ⊗ₜ[ℂ] v 1) ⊗ₜ[ℂ] v 2)
    have h1 := @TauCeti.Comodule.differential_tensor_tmul ℂ (glThreeHopfAlgebra n)
      ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) (Fin n → ℂ) _ _ _ _ _ c₀₁ _ _ c₂ d (v 0 ⊗ₜ[ℂ] v 1) (v 2)
    have h2 := @TauCeti.Comodule.differential_tensor_tmul ℂ (glThreeHopfAlgebra n)
      (Fin n → ℂ) (Fin n → ℂ) _ _ _ _ _ c₀ _ _ c₁ d (v 0) (v 1)
    have hd0 := differential_corestrict_gl_aux n (glThreeIncl n 0) d (v 0)
    have hd1 := differential_corestrict_gl_aux n (glThreeIncl n 1) d (v 1)
    have hd2 := differential_corestrict_gl_aux n (glThreeIncl n 2) d (v 2)
    rw [cubeTensorComodule_def, htr, h1, h2, hd0, hd1, hd2, TensorProduct.add_tmul, map_add,
      map_add, cubeTensorEquivTensor_tmul, cubeTensorEquivTensor_tmul, cubeTensorEquivTensor_tmul]
    simp only [glThreeTangentEquivAux_apply]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- The algebraic-group dimension `slThreeStabDim T` equals the dimension of `slThreeStabLie T`. -/
theorem slThreeStabDim_eq_finrank_slThreeStabLie {n : ℕ} (T : CubeTensor n) :
    slThreeStabDim T = Module.finrank ℂ (slThreeStabLie T) := by
  let _ := cubeTensorComodule n
  let _ : LieRing (Module.End ℂ (CubeTensor n)) := LieRing.ofAssociativeRing
  have _ : Algebra.FiniteType ℂ (glThreeHopfAlgebra n) := algebraFiniteType_glThreeHopfAlgebra n
  have hkrull := TauCeti.HopfIdeal.ringKrullDim_quotient_eq_finrank_lieSubalgebra
    (k := ℂ) (H := glThreeHopfAlgebra n) (slThreeStabHopfIdeal T)
  have hdim : slThreeStabDim T =
      Module.finrank ℂ ((slThreeStabHopfIdeal T).lieSubalgebra (B := ℂ)) := by
    rw [slThreeStabDim_def, hkrull]; simp
  rw [hdim]
  have hmem (d : Derivation ℂ (glThreeHopfAlgebra n)
      (TauCeti.Bialgebra.CounitAlgebra ℂ (glThreeHopfAlgebra n) ℂ)) :
      d ∈ (slThreeStabHopfIdeal T).lieSubalgebra (B := ℂ) ↔
        glThreeTangentEquivAux n d ∈ slThreeStabLie T := by
    rw [slThreeStabHopfIdeal_def, slThreeDefiningHopfIdeal_def,
      TauCeti.HopfIdeal.mem_lieSubalgebra_sup_iff, TauCeti.HopfIdeal.mem_lieSubalgebra_sup_iff,
      TauCeti.HopfIdeal.mem_lieSubalgebra_sup_iff, stabHopfIdeal_def,
      TauCeti.Comodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff,
      differential_cubeTensorComodule_aux, ← mem_stabLie_iff,
      TauCeti.HopfIdeal.lieSubalgebra_map, TauCeti.HopfIdeal.lieSubalgebra_map,
      TauCeti.HopfIdeal.lieSubalgebra_map, LieSubalgebra.mem_comap, LieSubalgebra.mem_comap,
      LieSubalgebra.mem_comap, TauCeti.derivationCompLieHom_apply,
      TauCeti.derivationCompLieHom_apply, TauCeti.derivationCompLieHom_apply,
      TauCeti.SpecialLinear.mem_lieSubalgebra_definingHopfIdeal_iff,
      TauCeti.SpecialLinear.mem_lieSubalgebra_definingHopfIdeal_iff,
      TauCeti.SpecialLinear.mem_lieSubalgebra_definingHopfIdeal_iff,
      ← glThreeTangentEquivAux_apply d 0, ← glThreeTangentEquivAux_apply d 1,
      ← glThreeTangentEquivAux_apply d 2, mem_slThreeStabLie_iff]
    exact ⟨fun ⟨hS, ⟨h0, h1⟩, h2⟩ ↦ ⟨hS, fun m ↦ by fin_cases m <;> assumption⟩,
      fun ⟨hS, htr⟩ ↦ ⟨hS, ⟨htr 0, htr 1⟩, htr 2⟩⟩
  refine LinearEquiv.finrank_eq
    { toFun := fun d ↦ ⟨glThreeTangentEquivAux n d.1, (hmem d.1).mp d.2⟩
      invFun := fun X ↦ ⟨(glThreeTangentEquivAux n).symm X.1,
        (hmem _).mpr (by simpa only [LinearEquiv.apply_symm_apply] using X.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun d ↦ Subtype.ext (LinearEquiv.symm_apply_apply _ _)
      right_inv := fun X ↦ Subtype.ext (LinearEquiv.apply_symm_apply _ _) }

/-- Rank-nullity identity for the trace triple map:
`dim 𝔤'_T + δ(T) = dim G_T`. -/
theorem finrank_slThreeStabLie_add_detImageDim {n : ℕ} (T : CubeTensor n) :
    Module.finrank ℂ (slThreeStabLie T) + detImageDim T = stabDim T := by
  let eKer : LinearMap.ker (traceTripleMap T) ≃ₗ[ℂ] slThreeStabLie T :=
    { toFun := fun X ↦ ⟨X.1.1, X.1.2, fun m ↦ congrFun (LinearMap.mem_ker.mp X.2) m⟩
      invFun := fun Y ↦ ⟨⟨Y.1, Y.2.1⟩, LinearMap.mem_ker.mpr (funext Y.2.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← LinearEquiv.finrank_eq eKer, detImageDim_def, add_comm,
    LinearMap.finrank_range_add_finrank_ker, stabDim_eq_finrank_stabLie]

/-- `dim 𝔤'_T = dim G_T - δ(T)`. -/
theorem finrank_slThreeStabLie_eq_sub {n : ℕ} (T : CubeTensor n) :
    Module.finrank ℂ (slThreeStabLie T) = stabDim T - detImageDim T := by
  have h := finrank_slThreeStabLie_add_detImageDim T; omega

/-- **Section 1.5 `rem:conventions` (2)**: `dim G'_T + δ(T) = dim G_T`. -/
theorem slThreeStabDim_add_detImageDim {n : ℕ} (T : CubeTensor n) :
    slThreeStabDim T + detImageDim T = stabDim T := by
  rw [slThreeStabDim_eq_finrank_slThreeStabLie, finrank_slThreeStabLie_add_detImageDim]

/-- **Section 1.5 `rem:conventions` (2)**: `dim G'_T = dim G_T - δ(T)`. -/
theorem slThreeStabDim_eq_sub {n : ℕ} (T : CubeTensor n) :
    slThreeStabDim T = stabDim T - detImageDim T := by
  rw [slThreeStabDim_eq_finrank_slThreeStabLie, finrank_slThreeStabLie_eq_sub]

private def traceSumMap : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := v 0 + v 1 + v 2
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma finrank_ker_traceSumMap :
    Module.finrank ℂ (LinearMap.ker traceSumMap) = 2 := by
  have hsurj : LinearMap.range traceSumMap = ⊤ := by
    rw [eq_top_iff]; intro c _
    exact ⟨![c, 0, 0], by simp [traceSumMap]⟩
  have hnull := LinearMap.finrank_range_add_finrank_ker traceSumMap
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hnull
  omega

private lemma ker_traceSumMap_le_range_traceTripleMap {n : ℕ} (hn : 0 < n) (T : CubeTensor n) :
    LinearMap.ker traceSumMap ≤ LinearMap.range (traceTripleMap T) := by
  intro v hv
  have hsum : v 0 + v 1 + v 2 = 0 := LinearMap.mem_ker.mp hv
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  let X : Fin 3 → Matrix (Fin n) (Fin n) ℂ :=
    ![((v 0 / n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)),
      ((v 1 / n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)),
      ((v 2 / n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))]
  have hX : X ∈ stabLie T :=
    trivialSymmetryLie_le_stabLie T ⟨v 0 / n, v 1 / n, v 2 / n, by
      rw [← add_div, ← add_div, hsum, zero_div], rfl, rfl, rfl⟩
  refine ⟨⟨X, hX⟩, ?_⟩
  funext m
  fin_cases m <;>
    simp [traceTripleMap_apply, X, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ hn0]

/-- For `n > 0`, the image of `G_T` under `(det, det, det)` has dimension at least `2`. -/
theorem two_le_detImageDim {n : ℕ} (hn : 0 < n) (T : CubeTensor n) : 2 ≤ detImageDim T := by
  rw [detImageDim_def, ← finrank_ker_traceSumMap]
  exact Submodule.finrank_mono (ker_traceSumMap_le_range_traceTripleMap hn T)

/-- The image of `G_T` under `(det, det, det)` has dimension at most `3`. -/
theorem detImageDim_le_three {n : ℕ} (T : CubeTensor n) : detImageDim T ≤ 3 :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)

/-- **Section 1.5 `rem:conventions` (2)**: For `n > 0`, `δ(T) ∈ {2, 3}`. -/
theorem detImageDim_eq_two_or_three {n : ℕ} (hn : 0 < n) (T : CubeTensor n) :
    detImageDim T = 2 ∨ detImageDim T = 3 := by
  have h2 := two_le_detImageDim hn T
  have h3 := detImageDim_le_three T
  omega

private lemma tensorCoord_skewTensor_diag_perm (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tensorCoord skewTensor a b c ≠ 0 ∧
      (∀ p : Fin 3, p ≠ a → tensorCoord skewTensor p b c = 0) ∧
      (∀ p : Fin 3, p ≠ b → tensorCoord skewTensor a p c = 0) ∧
      (∀ p : Fin 3, p ≠ c → tensorCoord skewTensor a b p = 0) := by
  have hzero {i j k : Fin 3} (h : i = j ∨ i = k ∨ j = k) : tensorCoord skewTensor i j k = 0 := by
    rw [tensorCoord_skewTensor]
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    have hnot : ¬ (π 0 = i ∧ π 1 = j ∧ π 2 = k) := by
      rintro ⟨h0, h1, h2⟩
      rcases h with rfl | rfl | rfl
      · exact (by decide : (0 : Fin 3) ≠ 1) (π.injective (h0.trans h1.symm))
      · exact (by decide : (0 : Fin 3) ≠ 2) (π.injective (h0.trans h2.symm))
      · exact (by decide : (1 : Fin 3) ≠ 2) (π.injective (h1.trans h2.symm))
    simp [hnot]
  have hne : tensorCoord skewTensor a b c ≠ 0 := by
    let π : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective (fun m : Fin 3 ↦ ![a, b, c] m)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun x y hxy ↦ by
            fin_cases x <;> fin_cases y <;> simp_all [hab.symm, hac.symm, hbc.symm], rfl⟩)
    have hπ0 : π 0 = a := rfl
    have hπ1 : π 1 = b := rfl
    have hπ2 : π 2 = c := rfl
    rw [tensorCoord_skewTensor, Finset.sum_eq_single π]
    · simp only [hπ0, hπ1, hπ2, and_self, ↓reduceIte]
      have hsign : (Equiv.Perm.sign π : ℤ) ≠ 0 := Units.ne_zero _
      exact Int.cast_ne_zero.mpr hsign
    · intro τ _ hτ
      have hnot : ¬ (τ 0 = a ∧ τ 1 = b ∧ τ 2 = c) := fun ⟨h0, h1, h2⟩ ↦
        hτ (Equiv.ext fun m ↦ by fin_cases m <;> simp [h0, h1, h2, hπ0, hπ1, hπ2])
      simp [hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmem (x y z w : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hwx : w ≠ x) :
      w = y ∨ w = z := by
    have h1 : x.1 ≠ y.1 := Fin.val_ne_of_ne hxy
    have h2 : x.1 ≠ z.1 := Fin.val_ne_of_ne hxz
    have h3 : y.1 ≠ z.1 := Fin.val_ne_of_ne hyz
    have h4 : w.1 ≠ x.1 := Fin.val_ne_of_ne hwx
    rcases (by omega : w.1 = y.1 ∨ w.1 = z.1) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  refine ⟨hne, fun p hp ↦ hzero ?_, fun p hp ↦ hzero ?_, fun p hp ↦ hzero ?_⟩
  · rcases hmem a b c p hab hac hbc hp with rfl | rfl <;> simp
  · rcases hmem b a c p hab.symm hbc hac hp with rfl | rfl <;> simp
  · rcases hmem c a b p hac.symm hbc.symm hab hp with rfl | rfl <;> simp

/-- **Section 1.5 `rem:conventions` (2)**: For the skew-symmetric tensor `D`, `δ(D) = 2`. -/
theorem detImageDim_skewTensor : detImageDim skewTensor = 2 := by
  have hle : LinearMap.range (traceTripleMap skewTensor) ≤ LinearMap.ker traceSumMap := by
    rintro _ ⟨⟨X, hX⟩, rfl⟩
    rw [LinearMap.mem_ker]
    have hdiag (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
        X 0 a a + X 1 b b + X 2 c c = 0 := by
      obtain ⟨hne, hz0, hz1, hz2⟩ := tensorCoord_skewTensor_diag_perm a b c hab hac hbc
      have h0 := congrArg (fun S ↦ tensorCoord S a b c) (mem_stabLie_iff.mp hX)
      rw [tensorCoord_infinitesimalAction, tensorCoord_zero,
        Finset.sum_eq_single a (fun p _ hp ↦ by rw [hz0 p hp, mul_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single b (fun p _ hp ↦ by rw [hz1 p hp, mul_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single c (fun p _ hp ↦ by rw [hz2 p hp, mul_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim)] at h0
      have hfac : (X 0 a a + X 1 b b + X 2 c c) * tensorCoord skewTensor a b c = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_right hne
    have h012 := hdiag 0 1 2 (by decide) (by decide) (by decide)
    have h120 := hdiag 1 2 0 (by decide) (by decide) (by decide)
    have h201 := hdiag 2 0 1 (by decide) (by decide) (by decide)
    simp only [traceSumMap, LinearMap.coe_mk, AddHom.coe_mk, traceTripleMap_apply,
      Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    linear_combination h012 + h120 + h201
  have hupper : detImageDim skewTensor ≤ 2 := by
    rw [detImageDim_def, ← finrank_ker_traceSumMap]
    exact Submodule.finrank_mono hle
  have hlower := two_le_detImageDim (by decide : 0 < 3) skewTensor
  omega

/-- **Erratum witness for Section 1.5 `rem:conventions` (2)**: At `n = 1`, `N_1 = e_1 ⊗ e_1 ⊗ e_1`
has `δ(N_1) = 2` (not `3`). -/
theorem detImageDim_nullAlgebraTensor_one : detImageDim (nullAlgebraTensor 1) = 2 := by
  have hle :
      LinearMap.range (traceTripleMap (nullAlgebraTensor 1)) ≤ LinearMap.ker traceSumMap := by
    rintro _ ⟨⟨X, hX⟩, rfl⟩
    rw [LinearMap.mem_ker]
    have h0 := congrArg (fun S ↦ tensorCoord S 0 0 0) (mem_stabLie_iff.mp hX)
    rw [tensorCoord_infinitesimalAction, tensorCoord_zero] at h0
    simp only [Fin.sum_univ_one, tensorCoord_nullAlgebraTensor, Fin.val_zero, and_self, or_self,
      ↓reduceIte, mul_one] at h0
    simpa only [traceSumMap, LinearMap.coe_mk, AddHom.coe_mk, traceTripleMap_apply,
      Matrix.trace, Matrix.diag, Fin.sum_univ_one] using h0
  have hupper : detImageDim (nullAlgebraTensor 1) ≤ 2 := by
    rw [detImageDim_def, ← finrank_ker_traceSumMap]
    exact Submodule.finrank_mono hle
  have hlower := two_le_detImageDim (by decide : 0 < 1) (nullAlgebraTensor 1)
  omega

/-- **Section 1.5 `rem:conventions` (2) (sharp form)**: For every `n ≥ 2`, the null algebra tensor
`N_n` satisfies `δ(N_n) = 3`. -/
theorem detImageDim_nullAlgebraTensor {n : ℕ} (hn : 2 ≤ n) :
    detImageDim (nullAlgebraTensor n) = 3 := by
  let d0 : Fin n → ℂ := fun i ↦ if i.1 = 0 then 0 else 1
  let d1 : Fin n → ℂ := fun i ↦ if i.1 = 0 then 0 else -1
  let X₀ : Fin 3 → Matrix (Fin n) (Fin n) ℂ :=
    ![Matrix.diagonal d0, Matrix.diagonal d1, Matrix.diagonal d1]
  have hX₀ : X₀ ∈ stabLie (nullAlgebraTensor n) := by
    rw [mem_stabLie_iff]; apply tensorCoord_ext; intro i j k
    rw [tensorCoord_infinitesimalAction, tensorCoord_zero]
    simp only [X₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, tensorCoord_nullAlgebraTensor]
    split_ifs with h
    · rcases h with ⟨rfl, hk⟩ | ⟨rfl, hj⟩
      · by_cases hi : i.1 = 0 <;> simp [d0, d1, hi, hk]
      · by_cases hi : i.1 = 0 <;> simp [d0, d1, hi, hj]
    · ring
  have hne : traceSumMap (traceTripleMap (nullAlgebraTensor n) ⟨X₀, hX₀⟩) ≠ 0 := by
    have htr (c : ℂ) :
        ∑ i : Fin n, (if i.1 = 0 then (0 : ℂ) else c) = ((n - 1 : ℕ) : ℂ) * c := by
      have hz : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hz]
      simp only [↓reduceIte, zero_add]
      have hcongr :
          ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
            (if x.1 = 0 then (0 : ℂ) else c) =
          ∑ _x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), c :=
        Finset.sum_congr rfl fun x hx ↦
          ite_eq_right fun h0 ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h0)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hz, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hval :
        traceSumMap (traceTripleMap (nullAlgebraTensor n) ⟨X₀, hX₀⟩) =
          -((n - 1 : ℕ) : ℂ) := by
      simp only [traceSumMap, LinearMap.coe_mk, AddHom.coe_mk, traceTripleMap_apply, X₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.trace_diagonal, d0, d1, htr]
      ring
    rw [hval, neg_ne_zero, Nat.cast_ne_zero]
    omega
  have hlt : LinearMap.ker traceSumMap < LinearMap.range (traceTripleMap (nullAlgebraTensor n)) :=
    lt_of_le_of_ne (ker_traceSumMap_le_range_traceTripleMap (by omega) _) fun heq ↦
      hne (LinearMap.mem_ker.mp (heq ▸ ⟨⟨X₀, hX₀⟩, rfl⟩))
  have hgt : 2 < detImageDim (nullAlgebraTensor n) := by
    rw [detImageDim_def, ← finrank_ker_traceSumMap]
    exact Submodule.finrank_lt_finrank_of_lt hlt
  have hle := detImageDim_le_three (nullAlgebraTensor n)
  omega

end SpecialLinearConvention

end Papers.arxiv_2609_17280
