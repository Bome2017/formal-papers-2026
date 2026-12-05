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

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.PiTensorProduct.Subrank
public import Papers.arxiv_2609_17280.Defs

/-!
# Slices, conciseness, max-rank, and benchmark tensors

Slice operators, horizontal and vertical slice concatenations, conciseness, flattening ranks,
max-rank, binding tensors, and the explicit benchmark tensors (`unitTensor`, `zeroPadTensor`,
`directSumTensor`, `matMulTensor`, `nullAlgebraTensor`, `skewTensor`), built on Mathlib, TauCeti,
and PaperLib under standard Lean axioms.

## Main declarations

* `slice`, `slice_two_tensorAction`, `mem_stabLie_iff_slice`, `sliceSpan`, `horizConcat`,
  `vertConcat`, `IsConcise`, `finrank_range_flattening_zero`, `finrank_range_flattening_one`,
  `finrank_range_flattening_two`, `isConcise_iff_flattening_finrank`, `maxRank`, `IsBinding`.
* `unitTensor`, `zeroPadTensor`, `directSumTensor`, `matMulIndexEquiv`, `matMulTensor`,
  `nullAlgebraTensor`, `skewTensor`.

## Source correspondence

Formalizes the definitions in `arXiv:2609.17280v1`: Section 1.1 (`ex:scalar`, `ex:unit`,
`rem:padding`, `ex:matmul`, `ex:null-algebra`, `ex:skew`) and Section 1.2 (conciseness,
max-rank, and binding tensors).

-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2609_17280

/-! ### Slices, concatenations, conciseness, max-rank, and binding tensors -/

section SlicesAndConcise

variable {n d : ℕ}

/-- The `k`-th slice of `T : CubeTensor n` in direction `m : Fin 3`. -/
noncomputable def slice (m : Fin 3) (T : CubeTensor n) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  match m with
  | ⟨0, _⟩ => Matrix.of fun j l ↦ tensorCoord T k j l
  | ⟨1, _⟩ => Matrix.of fun i l ↦ tensorCoord T i k l
  | ⟨2, _⟩ => Matrix.of fun i j ↦ tensorCoord T i j k
@[simp, grind =] theorem slice_zero_apply (T : CubeTensor n) (k j l : Fin n) :
    slice 0 T k j l = tensorCoord T k j l := by rfl
@[simp, grind =] theorem slice_one_apply (T : CubeTensor n) (k i l : Fin n) :
    slice 1 T k i l = tensorCoord T i k l := by rfl
@[simp, grind =] theorem slice_two_apply (T : CubeTensor n) (k i j : Fin n) :
    slice 2 T k i j = tensorCoord T i j k := by rfl
@[simp, grind =] theorem slice_zero (m : Fin 3) (k : Fin n) :
    slice m (0 : CubeTensor n) k = 0 := by fin_cases m <;> ext i j <;> simp
@[simp, grind =] theorem slice_add (m : Fin 3) (S T : CubeTensor n) (k : Fin n) :
    slice m (S + T) k = slice m S k + slice m T k := by fin_cases m <;> ext i j <;> simp
@[simp, grind =] theorem slice_smul (m : Fin 3) (c : ℂ) (T : CubeTensor n) (k : Fin n) :
    slice m (c • T) k = c • slice m T k := by fin_cases m <;> ext i j <;> simp
@[simp, grind =] theorem slice_sum {ι : Type*} (m : Fin 3) (s : Finset ι)
    (f : ι → CubeTensor n) (k : Fin n) :
    slice m (∑ a ∈ s, f a) k = ∑ a ∈ s, slice m (f a) k := by
  fin_cases m <;> ext i j <;> simp [Matrix.sum_apply]

/-- Action of `g : TensorGroup n` on direction-2 slices. -/
theorem slice_two_tensorAction (g : TensorGroup n) (T : CubeTensor n) (k : Fin n) :
    slice 2 (tensorAction g T) k =
      ∑ c : Fin n, (g 2 : Matrix (Fin n) (Fin n) ℂ) k c •
        ((g 0 : Matrix (Fin n) (Fin n) ℂ) * slice 2 T c * (g 1 : Matrix (Fin n) (Fin n) ℂ)ᵀ) := by
  ext i j
  simp only [slice_two_apply, tensorCoord_tensorAction, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Slice formulation of `stabLie T`: `X 0 * M_k + M_k * (X 1)ᵀ + ∑ p, X 2 k p • M_p = 0`. -/
theorem mem_stabLie_iff_slice {T : CubeTensor n} {X : Fin 3 → Matrix (Fin n) (Fin n) ℂ} :
    X ∈ stabLie T ↔ ∀ k : Fin n,
      X 0 * slice 2 T k + slice 2 T k * (X 1)ᵀ + ∑ p : Fin n, X 2 k p • slice 2 T p = 0 := by
  rw [mem_stabLie_iff]
  have hEntry (i j k : Fin n) :
      (X 0 * slice 2 T k + slice 2 T k * (X 1)ᵀ + ∑ p : Fin n, X 2 k p • slice 2 T p) i j =
        tensorCoord (infinitesimalAction X T) i j k := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, slice_two_apply, smul_eq_mul, tensorCoord_infinitesimalAction]
    congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨fun h k ↦ ?_, fun h ↦ tensorCoord_ext fun i j k ↦ ?_⟩
  · ext i j; rw [hEntry, h, tensorCoord_zero, Matrix.zero_apply]
  · rw [← hEntry, h k, Matrix.zero_apply, tensorCoord_zero]

/-- Linear span of the slices of `T` in direction `m : Fin 3`. -/
noncomputable def sliceSpan (m : Fin 3) (T : CubeTensor n) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Submodule.span ℂ (Set.range (slice m T))
theorem sliceSpan_def (m : Fin 3) (T : CubeTensor n) :
    sliceSpan m T = Submodule.span ℂ (Set.range (slice m T)) := by rfl
theorem slice_mem_sliceSpan (m : Fin 3) (T : CubeTensor n) (k : Fin n) :
    slice m T k ∈ sliceSpan m T := Submodule.subset_span ⟨k, rfl⟩

/-- Horizontal concatenation `(M_0 ; ... ; M_{d-1})` of a `d`-tuple of `n × n` matrices. -/
def horizConcat (M : Fin d → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin d × Fin n) ℂ :=
  Matrix.of fun i p ↦ M p.1 i p.2

/-- Vertical concatenation of a `d`-tuple of `n × n` matrices. -/
def vertConcat (M : Fin d → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin d × Fin n) (Fin n) ℂ :=
  Matrix.of fun p j ↦ M p.1 p.2 j
@[simp, grind =] theorem horizConcat_apply (M : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) (p : Fin d × Fin n) : horizConcat M i p = M p.1 i p.2 := by rfl
@[simp, grind =] theorem vertConcat_apply (M : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin d × Fin n) (j : Fin n) : vertConcat M p j = M p.1 p.2 j := by rfl

/-- Conciseness of a cubic tensor `T : CubeTensor n`. -/
def IsConcise (T : CubeTensor n) : Prop :=
  (horizConcat (slice 2 T)).rank = n ∧
    (vertConcat (slice 2 T)).rank = n ∧ Module.finrank ℂ (sliceSpan 2 T) = n
@[grind =] theorem isConcise_iff {T : CubeTensor n} :
    IsConcise T ↔ (horizConcat (slice 2 T)).rank = n ∧
      (vertConcat (slice 2 T)).rank = n ∧ Module.finrank ℂ (sliceSpan 2 T) = n := Iff.rfl
private noncomputable def dualEval (m : Fin 3)
    (e : Fin n × Fin n ≃ (({m}ᶜ : Set (Fin 3)) → Fin n)) :
    Module.Dual ℂ (⨂[ℂ] _ : ({m}ᶜ : Set (Fin 3)), (Fin n → ℂ)) →ₗ[ℂ] (Fin n × Fin n → ℂ) where
  toFun ψ p := ψ (⨂ₜ[ℂ] r : ({m}ᶜ : Set (Fin 3)), Pi.single (e p r) (1 : ℂ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private lemma dualEval_surjective (m : Fin 3)
    (e : Fin n × Fin n ≃ (({m}ᶜ : Set (Fin 3)) → Fin n)) :
    Function.Surjective (dualEval m e) := by
  intro v
  let ψ : Module.Dual ℂ (⨂[ℂ] _ : ({m}ᶜ : Set (Fin 3)), (Fin n → ℂ)) :=
    { toFun := fun z ↦ ∑ p : Fin n × Fin n,
        v p * PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : ({m}ᶜ : Set (Fin 3)) ↦ Fin n) z (e p)
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  refine ⟨ψ, ?_⟩; ext q
  simp only [dualEval, LinearMap.coe_mk, AddHom.coe_mk, ψ, PiTensorProduct.piFunEquiv_tprod_apply]
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ q)]
  · simp
  · intro p _ hpq
    obtain ⟨r, hr⟩ : ∃ r, e p r ≠ e q r := Function.ne_iff.mp fun h ↦ hpq (e.injective h)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (Pi.single_eq_of_ne hr 1), mul_zero]
private lemma finrank_flattening_eq_rank (m : Fin 3)
    (e : Fin n × Fin n ≃ (({m}ᶜ : Set (Fin 3)) → Fin n)) (T : CubeTensor n) :
    Module.finrank ℂ
        (LinearMap.range (PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) m T)) =
      (Matrix.of fun (i : Fin n) (p : Fin n × Fin n) ↦
        PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin 3 ↦ Fin n) T
          (Function.subtypeNeLift (M := fun _ ↦ Fin n) m (e p) i)).rank := by
  set M : Matrix (Fin n) (Fin n × Fin n) ℂ := Matrix.of fun i p ↦
    PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin 3 ↦ Fin n) T
      (Function.subtypeNeLift (M := fun _ ↦ Fin n) m (e p) i)
  have hcomp : PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) m T =
      (Matrix.mulVecLin M).comp (dualEval m e) := by
    induction T using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      ext ψ i
      have hv : (⨂ₜ[ℂ] r : ({m}ᶜ : Set (Fin 3)), v r.1) =
          ∑ p : Fin n × Fin n, (∏ r : ({m}ᶜ : Set (Fin 3)), v r.1 (e p r)) •
            ⨂ₜ[ℂ] r : ({m}ᶜ : Set (Fin 3)), Pi.single (e p r) (1 : ℂ) := by
        apply (PiTensorProduct.piFunEquiv (R := ℂ)
          (fun _ : ({m}ᶜ : Set (Fin 3)) ↦ Fin n)).injective
        ext x
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          PiTensorProduct.piFunEquiv_tprod_apply]
        rw [Finset.sum_eq_single_of_mem (e.symm x) (Finset.mem_univ _)]
        · simp
        · intro p _ hp
          obtain ⟨r, hr⟩ : ∃ r, e p r ≠ x r :=
            Function.ne_iff.mp fun h ↦ hp (e.symm_apply_eq.mpr h.symm).symm
          have h0 : (Pi.single (e p r) (1 : ℂ) : Fin n → ℂ) (x r) = 0 :=
            Pi.single_eq_of_ne (M := fun _ ↦ ℂ) (Ne.symm hr) (1 : ℂ)
          exact mul_eq_zero_of_right _ <|
            Finset.prod_eq_zero (Finset.mem_univ r) (by simpa only [id] using h0)
      simp only [map_smul, LinearMap.smul_apply, PiTensorProduct.flattening_tprod, Pi.smul_apply,
        smul_eq_mul, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M,
        Matrix.of_apply, PiTensorProduct.piFunEquiv_tprod_apply, dualEval, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [hv, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
        Function.subtypeNeLift_compl_self]
      have hprod : (∏ q ∈ Finset.univ.erase m,
            v q (Function.subtypeNeLift (M := fun _ ↦ Fin n) m (e p) i q)) =
            ∏ r : ({m}ᶜ : Set (Fin 3)), v r.1 (e p r) :=
        Finset.prod_bij
          (fun q hq ↦ ⟨q, Set.mem_compl_singleton_iff.mpr (Finset.mem_erase.mp hq).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun r _ ↦ ⟨r.1, Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp r.2,
            Finset.mem_univ _⟩, rfl⟩)
          (fun q hq ↦ by
            rw [Function.subtypeNeLift_compl_of_ne _ _ _ _ (Finset.mem_erase.mp hq).1])
      rw [hprod]; ring
    | add S T hS hT =>
      ext ψ i
      have hS' := congrArg (fun f ↦ f ψ i) hS; have hT' := congrArg (fun f ↦ f ψ i) hT
      simp only [map_add, LinearMap.add_apply, Pi.add_apply, LinearMap.comp_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply, add_mul,
        Finset.sum_add_distrib] at hS' hT' ⊢
      rw [hS', hT']
  rw [hcomp, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (dualEval_surjective m e)), Matrix.rank]

/-- Mode-0 flattening rank equals the horizontal slice concatenation rank. -/
theorem finrank_range_flattening_zero (T : CubeTensor n) :
    Module.finrank ℂ
        (LinearMap.range (PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) 0 T)) =
      (horizConcat (slice 2 T)).rank := by
  let e : Fin n × Fin n ≃ (({(0 : Fin 3)}ᶜ : Set (Fin 3)) → Fin n) :=
    { toFun := fun p r ↦ if r.1 = 1 then p.2 else p.1
      invFun := fun f ↦ (f ⟨2, by decide⟩, f ⟨1, by decide⟩), left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun ⟨r, hr⟩ ↦ by
        fin_cases r <;> first | exact absurd rfl hr | simp }
  rw [finrank_flattening_eq_rank 0 e T]; congr 1; ext i ⟨k, j⟩
  have h : Function.subtypeNeLift (M := fun _ ↦ Fin n) 0 (e (k, j)) i = ![i, j, k] := by
    funext r; fin_cases r <;> simp [Function.subtypeNeLift, e]
  simp [h, tensorCoord_def]

/-- Mode-1 flattening rank equals the vertical slice concatenation rank. -/
theorem finrank_range_flattening_one (T : CubeTensor n) :
    Module.finrank ℂ
        (LinearMap.range (PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) 1 T)) =
      (vertConcat (slice 2 T)).rank := by
  let e : Fin n × Fin n ≃ (({(1 : Fin 3)}ᶜ : Set (Fin 3)) → Fin n) :=
    { toFun := fun p r ↦ if r.1 = 0 then p.2 else p.1
      invFun := fun f ↦ (f ⟨2, by decide⟩, f ⟨0, by decide⟩), left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun ⟨r, hr⟩ ↦ by
        fin_cases r <;> first | exact absurd rfl hr | simp }
  rw [finrank_flattening_eq_rank 1 e T, ← Matrix.rank_transpose (vertConcat (slice 2 T))]
  congr 1; ext j ⟨k, i⟩
  have h : Function.subtypeNeLift (M := fun _ ↦ Fin n) 1 (e (k, i)) j = ![i, j, k] := by
    funext r; fin_cases r <;> simp [Function.subtypeNeLift, e]
  simp [h, tensorCoord_def]

/-- Mode-2 flattening rank equals the dimension of the direction-2 slice span. -/
theorem finrank_range_flattening_two (T : CubeTensor n) :
    Module.finrank ℂ
        (LinearMap.range (PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) 2 T)) =
      Module.finrank ℂ (sliceSpan 2 T) := by
  let e : Fin n × Fin n ≃ (({(2 : Fin 3)}ᶜ : Set (Fin 3)) → Fin n) :=
    { toFun := fun p r ↦ if r.1 = 0 then p.1 else p.2
      invFun := fun f ↦ (f ⟨0, by decide⟩, f ⟨1, by decide⟩), left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun ⟨r, hr⟩ ↦ by
        fin_cases r <;> first | exact absurd rfl hr | simp }
  let A : Matrix (Fin n × Fin n) (Fin n) ℂ := Matrix.of fun p k ↦ slice 2 T k p.1 p.2
  have hA : (Matrix.of fun (k : Fin n) (p : Fin n × Fin n) ↦
      PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin 3 ↦ Fin n) T
        (Function.subtypeNeLift (M := fun _ ↦ Fin n) 2 (e p) k)) = Aᵀ := by
    ext k ⟨i, j⟩
    have h : Function.subtypeNeLift (M := fun _ ↦ Fin n) 2 (e (i, j)) k = ![i, j, k] := by
      funext r; fin_cases r <;> simp [Function.subtypeNeLift, e]
    simp [A, h, tensorCoord_def]
  let eMat : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] (Fin n × Fin n → ℂ) :=
    { toFun := fun M p ↦ M p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j), left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl }
  have hrange : LinearMap.range (Matrix.mulVecLin A) = (sliceSpan 2 T).map eMat.toLinearMap := by
    rw [sliceSpan_def, Submodule.map_span]; apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hsum : Matrix.mulVecLin A c = ∑ k : Fin n, c k • eMat (slice 2 T k) := by
        ext p; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hsum]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨slice 2 T k, ⟨k, rfl⟩, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨Pi.single k (1 : ℂ), ?_⟩; ext p
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]; rfl
  rw [finrank_flattening_eq_rank 2 e T, hA, Matrix.rank_transpose, Matrix.rank, hrange,
    ← LinearEquiv.finrank_eq (eMat.submoduleMap (sliceSpan 2 T))]

/-- Conciseness is equivalent to all three flattenings having maximal rank `n`. -/
theorem isConcise_iff_flattening_finrank (T : CubeTensor n) :
    IsConcise T ↔ ∀ m : Fin 3, Module.finrank ℂ
      (LinearMap.range (PiTensorProduct.flattening ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) m T)) = n := by
  rw [isConcise_iff, ← finrank_range_flattening_zero T, ← finrank_range_flattening_one T,
    ← finrank_range_flattening_two T]
  exact ⟨fun ⟨h0, h1, h2⟩ m ↦ by fin_cases m <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩

/-- The `m`-th max-rank `Q_m(T) = max { rk M | M ∈ sliceSpan m T }`. -/
noncomputable def maxRank (m : Fin 3) (T : CubeTensor n) : ℕ :=
  sSup ((Matrix.rank : Matrix (Fin n) (Fin n) ℂ → ℕ) ''
    (sliceSpan m T : Set (Matrix (Fin n) (Fin n) ℂ)))
theorem maxRank_def (m : Fin 3) (T : CubeTensor n) : maxRank m T =
    sSup ((Matrix.rank : Matrix (Fin n) (Fin n) ℂ → ℕ) ''
      (sliceSpan m T : Set (Matrix (Fin n) (Fin n) ℂ))) := by rfl
private lemma bddAbove_rank_sliceSpan (m : Fin 3) (T : CubeTensor n) :
    BddAbove ((Matrix.rank : Matrix (Fin n) (Fin n) ℂ → ℕ) ''
      (sliceSpan m T : Set (Matrix (Fin n) (Fin n) ℂ))) :=
  ⟨n, by rintro _ ⟨A, _, rfl⟩; exact Matrix.rank_le_height A⟩
private lemma nonempty_rank_sliceSpan (m : Fin 3) (T : CubeTensor n) :
    ((Matrix.rank : Matrix (Fin n) (Fin n) ℂ → ℕ) ''
      (sliceSpan m T : Set (Matrix (Fin n) (Fin n) ℂ))).Nonempty :=
  ⟨0, 0, Submodule.zero_mem _, Matrix.rank_zero⟩
theorem rank_le_maxRank {m : Fin 3} {T : CubeTensor n} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ sliceSpan m T) : A.rank ≤ maxRank m T :=
  le_csSup (bddAbove_rank_sliceSpan m T) ⟨A, hA, rfl⟩
theorem maxRank_le (m : Fin 3) (T : CubeTensor n) : maxRank m T ≤ n :=
  csSup_le (nonempty_rank_sliceSpan m T) fun _ ⟨A, _, hA⟩ ↦ hA ▸ Matrix.rank_le_height A
theorem exists_mem_sliceSpan_rank_eq_maxRank (m : Fin 3) (T : CubeTensor n) :
    ∃ A ∈ sliceSpan m T, A.rank = maxRank m T := by
  simpa only [Set.mem_image, SetLike.mem_coe, ← maxRank_def] using
    Nat.sSup_mem (nonempty_rank_sliceSpan m T) (bddAbove_rank_sliceSpan m T)

/-- A tensor `T : CubeTensor n` is binding if two distinct directions have full max-rank `n`. -/
def IsBinding (T : CubeTensor n) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ maxRank i T = n ∧ maxRank j T = n
@[grind =] theorem isBinding_iff {T : CubeTensor n} :
    IsBinding T ↔ ∃ i j : Fin 3, i ≠ j ∧ maxRank i T = n ∧ maxRank j T = n := Iff.rfl

end SlicesAndConcise

/-! ### Explicit benchmark tensors -/

/-- The unit (diagonal) tensor `E_n = ∑_{i} e_i ⊗ e_i ⊗ e_i`. -/
noncomputable def unitTensor (n : ℕ) : CubeTensor n :=
  PiTensorProduct.diagTensor ℂ (Fin 3) n
theorem unitTensor_def (n : ℕ) : unitTensor n = PiTensorProduct.diagTensor ℂ (Fin 3) n := by rfl
theorem unitTensor_eq_sum (n : ℕ) : unitTensor n = ∑ i : Fin n, basisTensor i i i := by
  rw [unitTensor_def, PiTensorProduct.diagTensor_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [basisTensor_def]; congr 1; funext m; fin_cases m <;> rfl
@[simp, grind =] theorem tensorCoord_unitTensor {n : ℕ} (i j k : Fin n) :
    tensorCoord (unitTensor n) i j k = if i = j ∧ j = k then 1 else 0 := by
  rw [unitTensor_def, tensorCoord_def, PiTensorProduct.piFunEquiv_diagTensor_apply]
  have hiff : (∃ a : Fin n, ![i, j, k] = fun _ ↦ a) ↔ i = j ∧ j = k :=
    ⟨fun ⟨a, ha⟩ ↦ ⟨(congrFun ha 0).trans (congrFun ha 1).symm,
      (congrFun ha 1).trans (congrFun ha 2).symm⟩,
     fun ⟨h1, h2⟩ ↦ ⟨i, by subst h1 h2; funext m; fin_cases m <;> rfl⟩⟩
  simp [hiff]

private def zeroPadVec {n m : ℕ} (_ : n ≤ m) : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) where
  toFun v i := if h : i.1 < n then v ⟨i.1, h⟩ else 0
  map_add' _ _ := by ext i; by_cases h : i.1 < n <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : i.1 < n <;> simp [h]

/-- Zero-padding `CubeTensor n` into `CubeTensor m` along `Fin.castLE hnm` for `n ≤ m`. -/
noncomputable def zeroPadTensor {n m : ℕ} (hnm : n ≤ m) (T : CubeTensor n) : CubeTensor m :=
  PiTensorProduct.map (fun _ : Fin 3 ↦ zeroPadVec hnm) T
@[simp, grind =] theorem tensorCoord_zeroPadTensor {n m : ℕ} (hnm : n ≤ m) (T : CubeTensor n)
    (i j k : Fin m) : tensorCoord (zeroPadTensor hnm T) i j k = if h : i.1 < n ∧ j.1 < n ∧ k.1 < n
      then tensorCoord T ⟨i.1, h.1⟩ ⟨j.1, h.2.1⟩ ⟨k.1, h.2.2⟩ else 0 := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [zeroPadTensor, map_smul, PiTensorProduct.map_tprod, tensorCoord_smul,
      tensorCoord_tprod, zeroPadVec, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> by_cases hk : k.1 < n <;>
      simp [hi, hj, hk]
  | add _ _ hx hy =>
    simp only [zeroPadTensor, map_add, tensorCoord_add] at hx hy ⊢
    rw [hx, hy]; split_ifs <;> simp
@[grind =] theorem tensorCoord_zeroPadTensor_castLE {n m : ℕ} (hnm : n ≤ m)
    (T : CubeTensor n) (i j k : Fin n) :
    tensorCoord (zeroPadTensor hnm T) (Fin.castLE hnm i) (Fin.castLE hnm j) (Fin.castLE hnm k) =
      tensorCoord T i j k := by simp [i.2, j.2, k.2]

private def shiftPadVec (n₁ n₂ : ℕ) : (Fin n₂ → ℂ) →ₗ[ℂ] (Fin (n₁ + n₂) → ℂ) where
  toFun v i := if h : n₁ ≤ i.1 then v ⟨i.1 - n₁, by omega⟩ else 0
  map_add' _ _ := by ext i; by_cases h : n₁ ≤ i.1 <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : n₁ ≤ i.1 <;> simp [h]

/-- Direct sum `S ⊕ T : CubeTensor (n₁ + n₂)` of two cubic tensors. -/
noncomputable def directSumTensor {n₁ n₂ : ℕ} (S : CubeTensor n₁) (T : CubeTensor n₂) :
    CubeTensor (n₁ + n₂) :=
  zeroPadTensor (Nat.le_add_right n₁ n₂) S +
    PiTensorProduct.map (fun _ : Fin 3 ↦ shiftPadVec n₁ n₂) T
theorem tensorCoord_directSumTensor {n₁ n₂ : ℕ} (S : CubeTensor n₁) (T : CubeTensor n₂)
    (i j k : Fin (n₁ + n₂)) :
    tensorCoord (directSumTensor S T) i j k =
      (if h : i.1 < n₁ ∧ j.1 < n₁ ∧ k.1 < n₁ then
        tensorCoord S ⟨i.1, h.1⟩ ⟨j.1, h.2.1⟩ ⟨k.1, h.2.2⟩
      else 0) + (if h : n₁ ≤ i.1 ∧ n₁ ≤ j.1 ∧ n₁ ≤ k.1 then
        tensorCoord T ⟨i.1 - n₁, by omega⟩ ⟨j.1 - n₁, by omega⟩ ⟨k.1 - n₁, by omega⟩
      else 0) := by
  rw [directSumTensor, tensorCoord_add, tensorCoord_zeroPadTensor]; congr 1
  induction T using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, PiTensorProduct.map_tprod, tensorCoord_smul, tensorCoord_tprod,
      shiftPadVec, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : n₁ ≤ i.1 <;> by_cases hj : n₁ ≤ j.1 <;> by_cases hk : n₁ ≤ k.1 <;>
      simp [hi, hj, hk]
  | add _ _ hx hy =>
    simp only [map_add, tensorCoord_add] at hx hy ⊢; rw [hx, hy]; split_ifs <;> simp
@[simp, grind =] theorem tensorCoord_directSumTensor_castAdd {n₁ n₂ : ℕ} (S : CubeTensor n₁)
    (T : CubeTensor n₂) (i j k : Fin n₁) :
    tensorCoord (directSumTensor S T) (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) (Fin.castAdd n₂ k) =
      tensorCoord S i j k := by
  rw [tensorCoord_directSumTensor]; simp [i.2, j.2, k.2, show ¬ n₁ ≤ i.1 by omega]
@[simp, grind =] theorem tensorCoord_directSumTensor_natAdd {n₁ n₂ : ℕ} (S : CubeTensor n₁)
    (T : CubeTensor n₂) (i j k : Fin n₂) :
    tensorCoord (directSumTensor S T) (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) (Fin.natAdd n₁ k) =
      tensorCoord T i j k := by
  rw [tensorCoord_directSumTensor]; simp [Fin.val_natAdd, show ¬ n₁ + i.1 < n₁ by omega]

/-- Canonical indexing equivalence `Fin m × Fin m ≃ Fin (m ^ 2)` for matrix multiplication. -/
def matMulIndexEquiv (m : ℕ) : Fin m × Fin m ≃ Fin (m ^ 2) :=
  finProdFinEquiv.trans (finCongr (sq m).symm)
theorem matMulIndexEquiv_def (m : ℕ) :
    matMulIndexEquiv m = finProdFinEquiv.trans (finCongr (sq m).symm) := by rfl

/-- The `m × m` matrix multiplication tensor `∑_{i,j,k} e_{i,j} ⊗ e_{j,k} ⊗ e_{k,i}`. -/
noncomputable def matMulTensor (m : ℕ) : CubeTensor (m ^ 2) :=
  ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
    basisTensor (matMulIndexEquiv m (i, j)) (matMulIndexEquiv m (j, k))
      (matMulIndexEquiv m (k, i))
theorem matMulTensor_def (m : ℕ) : matMulTensor m = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
    basisTensor (matMulIndexEquiv m (i, j)) (matMulIndexEquiv m (j, k))
      (matMulIndexEquiv m (k, i)) := by rfl
@[simp, grind =] theorem tensorCoord_matMulTensor {m : ℕ} (p q r : Fin m × Fin m) :
    tensorCoord (matMulTensor m) (matMulIndexEquiv m p) (matMulIndexEquiv m q)
        (matMulIndexEquiv m r) =
      if p.2 = q.1 ∧ q.2 = r.1 ∧ r.2 = p.1 then 1 else 0 := by
  simp only [matMulTensor, tensorCoord_sum, tensorCoord_basisTensor,
    (matMulIndexEquiv m).injective.eq_iff, Prod.ext_iff]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem p.1 (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem q.1 (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem r.1 (Finset.mem_univ _)]
        · simp [h.1, h.2.1, h.2.2]
        · intro k _ hkr; simp [Ne.symm hkr]
      · intro j _ hjq; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hjq]
    · intro i _ hip
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hip]
  · refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ ?_
    split_ifs with heq
    · exact (h ⟨heq.1.2.trans heq.2.1.1.symm, heq.2.1.2.trans heq.2.2.1.symm,
        heq.2.2.2.trans heq.1.1.symm⟩).elim
    · rfl

/-- The null algebra tensor
`N_n = e_0 ⊗ e_0 ⊗ e_0 + ∑_{i ≠ 0} (e_i ⊗ e_i ⊗ e_0 + e_i ⊗ e_0 ⊗ e_i)` (and `0` for `n = 0`). -/
noncomputable def nullAlgebraTensor (n : ℕ) : CubeTensor n :=
  if hn : 0 < n then
    let z : Fin n := ⟨0, hn⟩
    basisTensor z z z + ∑ i ∈ Finset.univ.erase z, (basisTensor i i z + basisTensor i z i)
  else 0
theorem nullAlgebraTensor_def {n : ℕ} (hn : 0 < n) :
    nullAlgebraTensor n = basisTensor ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩ +
      ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (basisTensor i i ⟨0, hn⟩ + basisTensor i ⟨0, hn⟩ i) := by
  simp [nullAlgebraTensor, hn]
@[simp, grind =] theorem tensorCoord_nullAlgebraTensor {n : ℕ} (a b c : Fin n) :
    tensorCoord (nullAlgebraTensor n) a b c =
      if (a = b ∧ c.1 = 0) ∨ (a = c ∧ b.1 = 0) then 1 else 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 a)
  rw [nullAlgebraTensor_def hn, tensorCoord_add, tensorCoord_basisTensor, tensorCoord_sum]
  set z : Fin n := ⟨0, hn⟩; have hzero (x : Fin n) : x = z ↔ x.1 = 0 := Fin.ext_iff
  by_cases ha : a = z
  · subst ha
    rw [Finset.sum_eq_zero fun i hi ↦ by
        simp [tensorCoord_add, tensorCoord_basisTensor, Ne.symm (Finset.mem_erase.mp hi).1],
      add_zero]
    by_cases hb : b = z <;> by_cases hc : c = z <;> simp [hb, hc, ← hzero, eq_comm]
  · rw [show (if a = z ∧ b = z ∧ c = z then (1 : ℂ) else 0) = 0 by simp [ha], zero_add,
      Finset.sum_eq_single_of_mem a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)]
    · simp only [tensorCoord_add, tensorCoord_basisTensor, true_and, ← hzero]
      by_cases h1 : b = a ∧ c = z
      · simp [ha, h1.1, h1.2]
      · by_cases h2 : b = z ∧ c = a
        · simp [ha, h2.1, h2.2]
        · simp [h1, h2, show ¬ (a = b ∧ c = z) from fun h ↦ h1 ⟨h.1.symm, h.2⟩,
            show ¬ (a = c ∧ b = z) from fun h ↦ h2 ⟨h.2, h.1.symm⟩]
    · intro i _ hia; simp [tensorCoord_add, tensorCoord_basisTensor, Ne.symm hia]

/-- The skew-symmetric 3-tensor `D = ∑_{π ∈ S_3} sign(π) e_{π(0)} ⊗ e_{π(1)} ⊗ e_{π(2)}`. -/
noncomputable def skewTensor : CubeTensor 3 :=
  ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℂ) • basisTensor (π 0) (π 1) (π 2)
theorem skewTensor_def : skewTensor = ∑ π : Equiv.Perm (Fin 3),
    ((Equiv.Perm.sign π : ℤ) : ℂ) • basisTensor (π 0) (π 1) (π 2) := by rfl
theorem tensorCoord_skewTensor (i j k : Fin 3) :
    tensorCoord skewTensor i j k = ∑ π : Equiv.Perm (Fin 3),
      if π 0 = i ∧ π 1 = j ∧ π 2 = k then ((Equiv.Perm.sign π : ℤ) : ℂ) else 0 := by
  simp only [skewTensor, tensorCoord_sum, tensorCoord_smul, tensorCoord_basisTensor,
    mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases h : π 0 = i ∧ π 1 = j ∧ π 2 = k
  · simp [h.1, h.2.1, h.2.2]
  · simp [h, show ¬ (i = π 0 ∧ j = π 1 ∧ k = π 2) from
      fun h' ↦ h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩]

end Papers.arxiv_2609_17280
