module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Alternating Differential Array Algebra and Wedge Arrays

This module formalizes the linear and multilinear algebra of `k`-dimensional alternating arrays
and normalized wedge arrays on subspaces `V ⊆ ℝⁿ` from Section 2 of Alvaro Almeida Gomez and
Jorge Duque Franco, *Data-Driven Diffusion Processes on Differential Forms via the Projected
Ambient Connection Laplacian* (`arXiv:2607.23192`).

For an ambient dimension `n` and degree `k`, a `k`-dimensional array over `ℝⁿ` is an element of
`KArray n k := EuclideanSpace ℝ (Fin k → Fin n)`, equipped canonically with the Frobenius inner
product `⟪A, B⟫ = ∑ I, A I * B I`. Normalized wedge arrays `wedgeArray v` carry the Gram
determinant pairing `⟪wedgeArray u, wedgeArray v⟫ = det (⟪u p, v q⟫)` and map orthonormal families
in `ℝⁿ` to orthonormal families indexed by `MultiIndex d k := Set.powersetCard (Fin d) k`.

## Main declarations

* `Papers.«arxiv-2607.23192».DifferentialArray.KArray`,
  `Papers.«arxiv-2607.23192».DifferentialArray.frobInner_eq_sum`: `k`-dimensional arrays over `ℝⁿ`
  and their Frobenius inner product formula.
* `Papers.«arxiv-2607.23192».DifferentialArray.vecTensorProd`,
  `Papers.«arxiv-2607.23192».DifferentialArray.inner_vecTensorProd`,
  `Papers.«arxiv-2607.23192».DifferentialArray.tensorPowerSubspace`: elementary tensor arrays,
  multiplicative Frobenius inner product, and the subspace `V^{⊗ k} ⊆ ℝ^{n^k}`.
* `Papers.«arxiv-2607.23192».DifferentialArray.IsAlternatingArray`,
  `Papers.«arxiv-2607.23192».DifferentialArray.alternatingArraySubspace`: alternating `k`-arrays
  and the subspace `Λ^k V ⊆ V^{⊗ k}`.
* `Papers.«arxiv-2607.23192».DifferentialArray.wedgeArray`,
  `Papers.«arxiv-2607.23192».DifferentialArray.inner_wedgeArray_wedgeArray`,
  `Papers.«arxiv-2607.23192».DifferentialArray.inner_wedgeArray_vecTensorProd`,
  `Papers.«arxiv-2607.23192».DifferentialArray.MultiIndex`,
  `Papers.«arxiv-2607.23192».DifferentialArray.multiIndexFun`,
  `Papers.«arxiv-2607.23192».DifferentialArray.orthonormal_wedgeArray_of_orthonormal`:
  normalized wedge arrays, Gram determinant pairing, and orthonormality on multi-indices.

## Source correspondence

* `def:k-array` (`main.tex` lines 317–327, Frobenius inner product lines 370–377):
  `KArray`, `frobInner_eq_sum`.
* Elementary tensor arrays and `V^{⊗ k}` (`main.tex` lines 351–377):
  `vecTensorProd`, `inner_vecTensorProd`, `tensorPowerSubspace`.
* `def:alternating-array` (`main.tex` lines 381–394):
  `IsAlternatingArray`, `alternatingArraySubspace`.
* Wedge arrays and Gram determinant (`main.tex` lines 396–418, lines 914–985):
  `wedgeArray`, `inner_wedgeArray_wedgeArray`, `orthonormal_wedgeArray_of_orthonormal`.
-/

@[expose] public section

noncomputable section

open Function Matrix Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2607_23192.DifferentialArray

/-! ### 1. `k`-dimensional arrays and the Frobenius inner product -/

/-- A `k`-dimensional array over `ℝⁿ`, realized as `EuclideanSpace ℝ (Fin k → Fin n)` so that its
canonical real inner product is the Frobenius inner product `∑ I, A I * B I`. -/
abbrev KArray (n k : ℕ) : Type :=
  EuclideanSpace ℝ (Fin k → Fin n)

/-- The canonical inner product on `KArray n k` is the Frobenius inner product summing entrywise
products over all `k`-tuples of indices `I : Fin k → Fin n`. -/
theorem frobInner_eq_sum {n k : ℕ} (A B : KArray n k) :
    ⟪A, B⟫ = ∑ I : Fin k → Fin n, A I * B I := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun I _ ↦ by simp [mul_comm]

/-! ### 2. Elementary tensor arrays and the tensor-power subspace `V^{⊗ k}` -/

/-- The elementary `k`-dimensional tensor array `v₁ ⊗ ⋯ ⊗ vₖ` of `k` vectors in `ℝⁿ`, evaluated on
a multi-index `I = (i₁, …, iₖ)` as `∏ r, v r (I r)`. -/
def vecTensorProd {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) : KArray n k :=
  WithLp.toLp 2 fun I : Fin k → Fin n ↦ ∏ r : Fin k, v r (I r)

/-- Definitional formula for `vecTensorProd`. -/
theorem vecTensorProd_def {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    vecTensorProd v = WithLp.toLp 2 fun I : Fin k → Fin n ↦ ∏ r : Fin k, v r (I r) := by
  rfl

@[simp, grind =]
theorem vecTensorProd_apply {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n))
    (I : Fin k → Fin n) :
    vecTensorProd v I = ∏ r : Fin k, v r (I r) := by
  rfl

/-- Reindexing an elementary tensor array by a permutation `σ` permutes the multi-index entries by
`σ⁻¹`, i.e. `(v ∘ σ) I = v (I ∘ σ.symm)`. -/
theorem vecTensorProd_comp_perm_apply {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n))
    (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin n) :
    vecTensorProd (v ∘ σ) I = vecTensorProd v (I ∘ σ.symm) := by
  simp only [vecTensorProd_apply, Function.comp_apply]
  rw [← Equiv.prod_comp σ fun r ↦ v r (I (σ.symm r))]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [σ.symm_apply_apply]

/-- Evaluating an elementary tensor array at a permuted multi-index `I ∘ σ` agrees with permuting
the input vectors by `σ.symm`. -/
theorem vecTensorProd_apply_comp_perm {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n))
    (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin n) :
    vecTensorProd v (I ∘ σ) = vecTensorProd (v ∘ σ.symm) I := by
  simpa using (vecTensorProd_comp_perm_apply v σ.symm I).symm

/-- **Multiplicativity of the Frobenius inner product on elementary tensors**:
`⟪u₁ ⊗ ⋯ ⊗ uₖ, v₁ ⊗ ⋯ ⊗ vₖ⟫_F = ∏ r, ⟪u r, v r⟫`. -/
@[simp, grind =]
theorem inner_vecTensorProd {n k : ℕ} (u v : Fin k → EuclideanSpace ℝ (Fin n)) :
    ⟪vecTensorProd u, vecTensorProd v⟫ = ∏ r : Fin k, ⟪u r, v r⟫ := by
  rw [frobInner_eq_sum]
  simp_rw [vecTensorProd_apply, ← Finset.prod_mul_distrib]
  symm
  calc
    (∏ r : Fin k, ⟪u r, v r⟫) = ∏ r : Fin k, ∑ j : Fin n, u r j * v r j := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    _ = ∑ I : Fin k → Fin n, ∏ r : Fin k, u r (I r) * v r (I r) := by
      simpa using (Fintype.prod_sum fun (r : Fin k) (j : Fin n) ↦ u r j * v r j)

/-- `vecTensorProd` is additive in each slot. -/
theorem vecTensorProd_update_add {n k : ℕ} [DecidableEq (Fin k)]
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (r : Fin k)
    (x y : EuclideanSpace ℝ (Fin n)) :
    vecTensorProd (Function.update v r (x + y)) =
      vecTensorProd (Function.update v r x) + vecTensorProd (Function.update v r y) := by
  ext I
  simp only [vecTensorProd_apply, PiLp.add_apply]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ r),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
  have heq (z : EuclideanSpace ℝ (Fin n)) :
      (∏ s ∈ Finset.univ.erase r, Function.update v r z s (I s)) =
        ∏ s ∈ Finset.univ.erase r, v s (I s) :=
    Finset.prod_congr rfl fun s hs ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [heq (x + y), heq x, heq y]
  simp only [Function.update_self, PiLp.add_apply]
  ring

/-- `vecTensorProd` is homogeneous in each slot. -/
theorem vecTensorProd_update_smul {n k : ℕ} [DecidableEq (Fin k)]
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (r : Fin k)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    vecTensorProd (Function.update v r (c • x)) =
      c • vecTensorProd (Function.update v r x) := by
  ext I
  simp only [vecTensorProd_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
  have heq (z : EuclideanSpace ℝ (Fin n)) :
      (∏ s ∈ Finset.univ.erase r, Function.update v r z s (I s)) =
        ∏ s ∈ Finset.univ.erase r, v s (I s) :=
    Finset.prod_congr rfl fun s hs ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [heq (c • x), heq x]
  simp only [Function.update_self, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `vecTensorProd` bundled as a multilinear map `(Fin k → ℝⁿ) → KArray n k`. -/
def vecTensorProdMultilinear (n k : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) (KArray n k) where
  toFun := vecTensorProd
  map_update_add' v r x y := vecTensorProd_update_add v r x y
  map_update_smul' v r c x := vecTensorProd_update_smul v r c x

@[simp]
theorem vecTensorProdMultilinear_apply {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    vecTensorProdMultilinear n k v = vecTensorProd v := by
  rfl

/-- Smoothness of `vecTensorProd` applied to a `C^m` family of Euclidean vectors on a normed
space. -/
theorem contDiff_vecTensorProd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n k : ℕ} {m : WithTop ℕ∞} {v : Fin k → F → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ r, ContDiff ℝ m (v r)) :
    ContDiff ℝ m (fun x ↦ vecTensorProd fun r ↦ v r x) := by
  refine contDiff_piLp' 2 fun I ↦ ?_
  change ContDiff ℝ m (fun x ↦ ∏ r ∈ Finset.univ, v r x (I r))
  exact contDiff_prod fun r _ ↦ (contDiff_piLp_apply 2).comp (hv r)

/-- Smoothness of `vecTensorProd` applied to a `C^m` family of Euclidean vectors on a manifold. -/
theorem contMDiff_vecTensorProd {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n k : ℕ} {m : WithTop ℕ∞} {v : Fin k → M → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ r, ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m (v r)) :
    ContMDiff I 𝓘(ℝ, KArray n k) m (fun x ↦ vecTensorProd fun r ↦ v r x) := by
  have hpi : ContDiff ℝ m
      (fun u : Fin k → EuclideanSpace ℝ (Fin n) ↦ vecTensorProd u) :=
    contDiff_vecTensorProd fun r ↦
      contDiff_apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) r
  exact hpi.comp_contMDiff (contMDiff_pi_module_iff.2 hv)

/-- Smoothness at a point of `vecTensorProd` applied to a `C^m` family of Euclidean vectors on a
manifold. -/
theorem contMDiffAt_vecTensorProd {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n k : ℕ} {m : WithTop ℕ∞} {v : Fin k → M → EuclideanSpace ℝ (Fin n)} {x : M}
    (hv : ∀ r, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m (v r) x) :
    ContMDiffAt I 𝓘(ℝ, KArray n k) m (fun y ↦ vecTensorProd fun r ↦ v r y) x := by
  have hpi : ContDiff ℝ m
      (fun u : Fin k → EuclideanSpace ℝ (Fin n) ↦ vecTensorProd u) :=
    contDiff_vecTensorProd fun r ↦
      contDiff_apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) r
  have hv_pi : ContMDiffAt I 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) m
      (fun y r ↦ v r y) x :=
    contMDiffAt_pi_module_iff.2 hv
  exact hpi.contDiffAt.comp_contMDiffAt hv_pi

/-- For a linear subspace `V ⊆ ℝⁿ`, its `k`-fold tensor-power array subspace `V^{⊗ k}` is the
linear span in `KArray n k` of all elementary tensors `v₁ ⊗ ⋯ ⊗ vₖ` with `v₁, …, vₖ ∈ V`. -/
def tensorPowerSubspace {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Submodule ℝ (KArray n k) :=
  Submodule.span ℝ (Set.range fun v : Fin k → V ↦
    vecTensorProd fun r ↦ (v r : EuclideanSpace ℝ (Fin n)))

/-- Definitional characterization of `tensorPowerSubspace`. -/
theorem tensorPowerSubspace_def {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    tensorPowerSubspace V k =
      Submodule.span ℝ (Set.range fun v : Fin k → V ↦
        vecTensorProd fun r ↦ (v r : EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- An elementary tensor of vectors in `V` belongs to `tensorPowerSubspace V k`. -/
theorem vecTensorProd_mem_tensorPowerSubspace {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {v : Fin k → EuclideanSpace ℝ (Fin n)} (hv : ∀ r, v r ∈ V) :
    vecTensorProd v ∈ tensorPowerSubspace V k :=
  Submodule.subset_span ⟨fun r ↦ ⟨v r, hv r⟩, rfl⟩

/-- Two arrays in `tensorPowerSubspace V k` are equal whenever they have the same Frobenius inner
products against all elementary tensors of vectors in `V`. -/
theorem ext_inner_vecTensorProd {n k : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {W₁ W₂ : KArray n k} (hW₁ : W₁ ∈ tensorPowerSubspace V k)
    (hW₂ : W₂ ∈ tensorPowerSubspace V k)
    (h : ∀ v : Fin k → V,
      ⟪W₁, vecTensorProd fun r ↦ (v r : EuclideanSpace ℝ (Fin n))⟫ =
        ⟪W₂, vecTensorProd fun r ↦ (v r : EuclideanSpace ℝ (Fin n))⟫) :
    W₁ = W₂ := by
  have hsub : W₁ - W₂ ∈ tensorPowerSubspace V k := Submodule.sub_mem _ hW₁ hW₂
  have horth : ∀ T ∈ tensorPowerSubspace V k, ⟪W₁ - W₂, T⟫ = 0 := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [inner_sub_left, h v, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (W₁ - W₂) hsub))

/-! ### 3. Alternating `k`-arrays and the exterior-array subspace `Λ^k V` -/

/-- Permuting the multi-index arguments of an array `A` by `σ ∈ S_k`:
`(permArray σ A) I = A (I ∘ σ)`. -/
def permArray {n k : ℕ} (σ : Equiv.Perm (Fin k)) (A : KArray n k) : KArray n k :=
  WithLp.toLp 2 fun I : Fin k → Fin n ↦ A (I ∘ σ)

@[simp, grind =]
theorem permArray_apply {n k : ℕ} (σ : Equiv.Perm (Fin k)) (A : KArray n k)
    (I : Fin k → Fin n) :
    permArray σ A I = A (I ∘ σ) := by
  rfl

@[simp]
theorem permArray_zero {n k : ℕ} (σ : Equiv.Perm (Fin k)) :
    permArray σ (0 : KArray n k) = 0 := by
  ext I; simp

@[simp]
theorem permArray_add {n k : ℕ} (σ : Equiv.Perm (Fin k)) (A B : KArray n k) :
    permArray σ (A + B) = permArray σ A + permArray σ B := by
  ext I; simp

@[simp]
theorem permArray_smul {n k : ℕ} (σ : Equiv.Perm (Fin k)) (c : ℝ) (A : KArray n k) :
    permArray σ (c • A) = c • permArray σ A := by
  ext I; simp

/-- Permuting a finite sum of arrays commutes with the sum. -/
theorem permArray_sum {n k : ℕ} {ι : Type*} (σ : Equiv.Perm (Fin k)) (s : Finset ι)
    (f : ι → KArray n k) :
    permArray σ (∑ i ∈ s, f i) = ∑ i ∈ s, permArray σ (f i) := by
  ext I
  simp [permArray_apply]

/-- Frobenius inner product of a permuted array against an elementary tensor permutes the tensor
factors: `⟪W^σ, v₁ ⊗ ⋯ ⊗ vₖ⟫_F = ⟪W, v_{σ(1)} ⊗ ⋯ ⊗ v_{σ(k)}⟫_F`. -/
theorem inner_permArray_vecTensorProd {n k : ℕ} (σ : Equiv.Perm (Fin k)) (W : KArray n k)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    ⟪permArray σ W, vecTensorProd v⟫ = ⟪W, vecTensorProd (v ∘ σ)⟫ := by
  rw [frobInner_eq_sum, frobInner_eq_sum]
  let e : (Fin k → Fin n) ≃ (Fin k → Fin n) := Equiv.arrowCongr σ (Equiv.refl (Fin n))
  conv_lhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have he : e I = I ∘ σ.symm := rfl
  have hcomp : (I ∘ σ.symm) ∘ σ = I := by
    funext r
    exact congrArg I (σ.symm_apply_apply r)
  rw [he, permArray_apply, hcomp, vecTensorProd_comp_perm_apply]

/-- A `k`-dimensional array `W` in `ℝⁿ` is *alternating* (`def:alternating-array`) if permuting its
indices by any `σ ∈ S_k` multiplies `W` by `sgn(σ)`. -/
def IsAlternatingArray {n k : ℕ} (W : KArray n k) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin n),
    W (I ∘ σ) = (Equiv.Perm.sign σ : ℤ) * W I

/-- Definitional characterization of `IsAlternatingArray`. -/
theorem isAlternatingArray_def {n k : ℕ} (W : KArray n k) :
    IsAlternatingArray W ↔
      ∀ (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin n),
        W (I ∘ σ) = (Equiv.Perm.sign σ : ℤ) * W I :=
  Iff.rfl

/-- Array-level characterization of `IsAlternatingArray` via `permArray`. -/
theorem isAlternatingArray_iff_permArray {n k : ℕ} {W : KArray n k} :
    IsAlternatingArray W ↔
      ∀ σ : Equiv.Perm (Fin k), permArray σ W = (Equiv.Perm.sign σ : ℤ) • W := by
  rw [isAlternatingArray_def]
  refine forall_congr' fun σ ↦ ?_
  rw [PiLp.ext_iff]
  exact forall_congr' fun I ↦ by simp [zsmul_eq_mul]

theorem isAlternatingArray_zero {n k : ℕ} : IsAlternatingArray (0 : KArray n k) := by
  intro σ I; simp

theorem IsAlternatingArray.add {n k : ℕ} {W₁ W₂ : KArray n k}
    (h₁ : IsAlternatingArray W₁) (h₂ : IsAlternatingArray W₂) :
    IsAlternatingArray (W₁ + W₂) := by
  intro σ I
  simp only [PiLp.add_apply, h₁ σ I, h₂ σ I]
  ring

theorem IsAlternatingArray.smul {n k : ℕ} (c : ℝ) {W : KArray n k}
    (hW : IsAlternatingArray W) :
    IsAlternatingArray (c • W) := by
  intro σ I
  simp only [PiLp.smul_apply, smul_eq_mul, hW σ I]
  ring

/-- For a linear subspace `V ⊆ ℝⁿ`, the subspace `Λ^k V` of alternating `k`-arrays
(`def:alternating-array`) consists of all `W ∈ V^{⊗ k}` satisfying `IsAlternatingArray W`. -/
def alternatingArraySubspace {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Submodule ℝ (KArray n k) where
  carrier := {W | W ∈ tensorPowerSubspace V k ∧ IsAlternatingArray W}
  zero_mem' := ⟨Submodule.zero_mem _, isAlternatingArray_zero⟩
  add_mem' h₁ h₂ := ⟨Submodule.add_mem _ h₁.1 h₂.1, h₁.2.add h₂.2⟩
  smul_mem' c _ hW := ⟨Submodule.smul_mem _ c hW.1, hW.2.smul c⟩

@[simp, grind =]
theorem mem_alternatingArraySubspace_iff {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {W : KArray n k} :
    W ∈ alternatingArraySubspace V k ↔ W ∈ tensorPowerSubspace V k ∧ IsAlternatingArray W :=
  Iff.rfl

/-- Every array in `alternatingArraySubspace V k` belongs to `tensorPowerSubspace V k`. -/
theorem alternatingArraySubspace_le_tensorPowerSubspace {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    alternatingArraySubspace V k ≤ tensorPowerSubspace V k :=
  fun _ hW ↦ hW.1

/-- Pairing an alternating array against an elementary tensor with two equal vector factors
vanishes, so `v ↦ ⟪W, v₁ ⊗ ⋯ ⊗ vₖ⟫_F` is alternating. -/
theorem inner_vecTensorProd_eq_zero_of_isAlternatingArray {n k : ℕ} {W : KArray n k}
    (hW : IsAlternatingArray W) {v : Fin k → EuclideanSpace ℝ (Fin n)}
    {i j : Fin k} (hv : v i = v j) (hij : i ≠ j) :
    ⟪W, vecTensorProd v⟫ = 0 := by
  classical
  let σ : Equiv.Perm (Fin k) := Equiv.swap i j
  have hcomp : v ∘ σ = v := by
    ext r
    simp only [σ, Function.comp_apply]
    rcases eq_or_ne r i with rfl | hri
    · simp [hv]
    · rcases eq_or_ne r j with rfl | hrj
      · simp [hv.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hri hrj]
  have hpair : ⟪permArray σ W, vecTensorProd v⟫ = ⟪W, vecTensorProd v⟫ := by
    rw [inner_permArray_vecTensorProd, hcomp]
  have hsign : permArray σ W = -W := by
    rw [isAlternatingArray_iff_permArray.mp hW σ, Equiv.Perm.sign_swap hij]
    simp
  rw [hsign, inner_neg_left] at hpair
  linarith

/-! ### 4. Normalized wedge arrays, Gram determinants, and multi-index orthonormality -/

/-- The normalized wedge array
`v₁ ∧ ⋯ ∧ vₖ = (1 / √(k!)) ∑_{σ ∈ S_k} sgn(σ) v_{σ(1)} ⊗ ⋯ ⊗ v_{σ(k)}`
of `k` vectors in `ℝⁿ` (`main.tex` lines 407–417). -/
def wedgeArray {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) : KArray n k :=
  (1 / Real.sqrt (Nat.factorial k : ℝ)) •
    ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) • vecTensorProd (v ∘ σ)

/-- Definitional formula for `wedgeArray`. -/
theorem wedgeArray_def {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    wedgeArray v =
      (1 / Real.sqrt (Nat.factorial k : ℝ)) •
        ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) • vecTensorProd (v ∘ σ) := by
  rfl

/-- Every normalized wedge array `wedgeArray v` is an alternating array. -/
theorem isAlternatingArray_wedgeArray {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    IsAlternatingArray (wedgeArray v) := by
  rw [isAlternatingArray_iff_permArray]
  intro τ
  rw [wedgeArray_def, permArray_smul, permArray_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  let e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) := Equiv.mulRight τ⁻¹
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have he : e.symm σ = σ * τ := by simp [e]
  have hsign : (Equiv.Perm.sign (σ * τ) : ℤ) =
      (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ) := by
    rw [map_mul, Units.val_mul, mul_comm]
  rw [he, ← Int.cast_smul_eq_zsmul ℝ, permArray_smul, Int.cast_smul_eq_zsmul ℝ, smul_smul, hsign]
  congr 1
  ext I
  simp only [permArray_apply, vecTensorProd_apply, Function.comp_apply, Equiv.Perm.coe_mul]
  exact Equiv.prod_comp τ fun r ↦ v (σ r) (I r)

/-- If every `v r` belongs to `V`, then `wedgeArray v` belongs to `alternatingArraySubspace V k`. -/
theorem wedgeArray_mem_alternatingArraySubspace {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {v : Fin k → EuclideanSpace ℝ (Fin n)} (hv : ∀ r, v r ∈ V) :
    wedgeArray v ∈ alternatingArraySubspace V k := by
  refine ⟨?_, isAlternatingArray_wedgeArray v⟩
  rw [wedgeArray_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ ?_)
  rw [← Int.cast_smul_eq_zsmul ℝ]
  exact Submodule.smul_mem _ _ (vecTensorProd_mem_tensorPowerSubspace fun r ↦ hv (σ r))

/-- Permuting the vectors of a wedge array multiplies it by the permutation's sign. -/
theorem wedgeArray_comp_perm {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n))
    (τ : Equiv.Perm (Fin k)) :
    wedgeArray (v ∘ τ) = (Equiv.Perm.sign τ : ℤ) • wedgeArray v := by
  rw [wedgeArray_def, wedgeArray_def, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  let e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) := Equiv.mulLeft τ
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcomp : (v ∘ τ) ∘ σ = v ∘ (e σ) := rfl
  have hsign : Equiv.Perm.sign (e σ) = Equiv.Perm.sign τ * Equiv.Perm.sign σ := map_mul _ τ σ
  have hunit : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [hcomp, smul_smul, hsign, Units.val_mul, ← mul_assoc, hunit, one_mul]

/-- Smoothness of `wedgeArray` applied to a `C^m` family of Euclidean vectors on a manifold. -/
theorem contMDiff_wedgeArray {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n k : ℕ} {m : WithTop ℕ∞} {v : Fin k → M → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ r, ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m (v r)) :
    ContMDiff I 𝓘(ℝ, KArray n k) m (fun x ↦ wedgeArray fun r ↦ v r x) := by
  have hsmul (c : ℝ) {f : M → KArray n k} (hf : ContMDiff I 𝓘(ℝ, KArray n k) m f) :
      ContMDiff I 𝓘(ℝ, KArray n k) m (fun x ↦ c • f x) :=
    (ContinuousLinearMap.lsmul ℝ ℝ c : KArray n k →L[ℝ] KArray n k).contDiff.comp_contMDiff hf
  simp only [wedgeArray_def]
  refine hsmul _ (contMDiff_finsetSum fun σ _ ↦ ?_)
  simp_rw [← Int.cast_smul_eq_zsmul ℝ]
  exact hsmul _ (contMDiff_vecTensorProd fun r ↦ hv (σ r))

/-- Smoothness at a point of `wedgeArray` applied to a `C^m` family of Euclidean vectors on a
manifold. -/
theorem contMDiffAt_wedgeArray {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n k : ℕ} {m : WithTop ℕ∞} {v : Fin k → M → EuclideanSpace ℝ (Fin n)} {x : M}
    (hv : ∀ r, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m (v r) x) :
    ContMDiffAt I 𝓘(ℝ, KArray n k) m (fun y ↦ wedgeArray fun r ↦ v r y) x := by
  have hsmul (c : ℝ) {f : M → KArray n k} (hf : ContMDiffAt I 𝓘(ℝ, KArray n k) m f x) :
      ContMDiffAt I 𝓘(ℝ, KArray n k) m (fun y ↦ c • f y) x :=
    (ContinuousLinearMap.lsmul ℝ ℝ c : KArray n k →L[ℝ] KArray n k).contDiff.contDiffAt
      |>.comp_contMDiffAt hf
  simp only [wedgeArray_def]
  refine hsmul _ (contMDiffAt_finsetSum fun σ _ ↦ ?_)
  simp_rw [← Int.cast_smul_eq_zsmul ℝ]
  exact hsmul _ (contMDiffAt_vecTensorProd fun r ↦ hv (σ r))

/-- Pairing a normalized wedge array `wedgeArray u` against an elementary tensor `vecTensorProd v`
gives `(1 / √(k!)) * det (⟪u p, v q⟫)`. -/
theorem inner_wedgeArray_vecTensorProd {n k : ℕ}
    (u v : Fin k → EuclideanSpace ℝ (Fin n)) :
    ⟪wedgeArray u, vecTensorProd v⟫ =
      (1 / Real.sqrt (Nat.factorial k : ℝ)) * (Matrix.of fun p q ↦ ⟪u p, v q⟫).det := by
  rw [wedgeArray_def, real_inner_smul_left, sum_inner]
  congr 1
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, inner_vecTensorProd, Units.smul_def,
    zsmul_eq_mul]
  rfl

/-- **Gram determinant formula for wedge arrays** (`main.tex` lines 914–985):
`⟪u₁ ∧ ⋯ ∧ uₖ, v₁ ∧ ⋯ ∧ vₖ⟫_F = det (⟪u p, v q⟫_{p,q=1}^k)`. -/
@[simp, grind =]
theorem inner_wedgeArray_wedgeArray {n k : ℕ}
    (u v : Fin k → EuclideanSpace ℝ (Fin n)) :
    ⟪wedgeArray u, wedgeArray v⟫ = (Matrix.of fun p q ↦ ⟪u p, v q⟫).det := by
  nth_rw 2 [wedgeArray_def]
  rw [real_inner_smul_right, inner_sum]
  have hterm (σ : Equiv.Perm (Fin k)) :
      ⟪wedgeArray u, (Equiv.Perm.sign σ : ℤ) • vecTensorProd (v ∘ σ)⟫ =
        (1 / Real.sqrt (Nat.factorial k : ℝ)) * (Matrix.of fun p q ↦ ⟪u p, v q⟫).det := by
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, inner_wedgeArray_vecTensorProd]
    have hdet : (Matrix.of fun p q ↦ ⟪u p, (v ∘ σ) q⟫).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.of fun p q ↦ ⟪u p, v q⟫).det := by
      have hsub : (Matrix.of fun p q ↦ ⟪u p, (v ∘ σ) q⟫) =
          (Matrix.of fun p q ↦ ⟪u p, v q⟫).submatrix id σ := rfl
      rw [hsub, Matrix.det_permute']
    rw [hdet]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    calc
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (1 / Real.sqrt (Nat.factorial k : ℝ) *
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.of fun p q ↦ ⟪u p, v q⟫).det)) =
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) *
          ((1 / Real.sqrt (Nat.factorial k : ℝ)) * (Matrix.of fun p q ↦ ⟪u p, v q⟫).det) := by ring
      _ = (1 / Real.sqrt (Nat.factorial k : ℝ)) * (Matrix.of fun p q ↦ ⟪u p, v q⟫).det := by
        rw [hsq, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  let s := Real.sqrt (Nat.factorial k : ℝ)
  calc
    1 / s * ((Nat.factorial k : ℝ) * (1 / s * (Matrix.of fun p q ↦ ⟪u p, v q⟫).det)) =
        ((Nat.factorial k : ℝ) / (s * s)) * (Matrix.of fun p q ↦ ⟪u p, v q⟫).det := by ring
    _ = (Matrix.of fun p q ↦ ⟪u p, v q⟫).det := by
      rw [Real.mul_self_sqrt hpos.le, div_self hpos.ne', one_mul]

/-- Strictly increasing multi-indices of length `k` in `Fin d`, represented canonically as
`k`-element subsets `Set.powersetCard (Fin d) k` to match `TauCeti.alternatingFormInner_eq_sum`. -/
abbrev MultiIndex (d k : ℕ) : Type :=
  Set.powersetCard (Fin d) k

/-- The strictly increasing order embedding `Fin k ↪o Fin d` associated to `J : MultiIndex d k`. -/
def multiIndexFun {d k : ℕ} (J : MultiIndex d k) : Fin k ↪o Fin d :=
  Set.powersetCard.ofFinEmbEquiv.symm J

/-- Definitional formula for `multiIndexFun`. -/
theorem multiIndexFun_def {d k : ℕ} (J : MultiIndex d k) :
    multiIndexFun J = Set.powersetCard.ofFinEmbEquiv.symm J :=
  rfl

@[simp]
theorem multiIndexFun_injective {d k : ℕ} :
    Function.Injective (multiIndexFun (d := d) (k := k)) :=
  Set.powersetCard.ofFinEmbEquiv.symm.injective

/-- The number of strictly increasing `k`-multi-indices in `{0, …, d - 1}` is `d.choose k`. -/
theorem card_multiIndex (d k : ℕ) :
    Fintype.card (MultiIndex d k) = Nat.choose d k := by
  rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin]

/-- If `e : Fin d → ℝⁿ` is an orthonormal family in `ℝⁿ`, then the family of wedge arrays
`J ↦ wedgeArray (e ∘ multiIndexFun J)` indexed by `MultiIndex d k` is orthonormal. -/
theorem orthonormal_wedgeArray_of_orthonormal {n d k : ℕ}
    {e : Fin d → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e) :
    Orthonormal ℝ (fun J : MultiIndex d k ↦ wedgeArray (e ∘ multiIndexFun J)) := by
  classical
  rw [orthonormal_iff_ite]
  intro J L
  rw [inner_wedgeArray_wedgeArray]
  split_ifs with hJL
  · subst hJL
    have horth : Orthonormal ℝ (e ∘ multiIndexFun J) :=
      he.comp _ (multiIndexFun J).injective
    have hmat : (Matrix.of fun p q ↦ ⟪(e ∘ multiIndexFun J) p, (e ∘ multiIndexFun J) q⟫) = 1 := by
      ext p q
      rw [Matrix.of_apply, Matrix.one_apply]
      exact orthonormal_iff_ite.mp horth p q
    rw [hmat, Matrix.det_one]
  · obtain ⟨i, hiJ, hiL⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne J L).mp hJL
    simp only [Set.mem_range, not_exists,
      ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hiJ hiL
    obtain ⟨p, rfl⟩ := hiJ
    refine Matrix.det_eq_zero_of_row_eq_zero p fun q ↦ ?_
    exact he.inner_eq_zero (fun h ↦ hiL q h.symm)

end Papers.arxiv_2607_23192.DifferentialArray

end
