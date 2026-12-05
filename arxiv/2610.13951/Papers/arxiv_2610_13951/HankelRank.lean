module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim V. Churilov, "Predictive Holonomy and
   Minimal Completion of Coarse Dynamics", arXiv:2610.13951 (v1),
   https://arxiv.org/abs/2610.13951v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2610_13951.CoarseDynamics

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Finsupp.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Block Hankel Operators, Closure Rank, and Memory Depth

Formalization in Lean under standard Lean axioms of Sections 5.1, 5.3, and 8 (rank bounds) of
Maxim V. Churilov, *Predictive Holonomy and Minimal Completion of Coarse Dynamics*
(`arXiv:2610.13951v1`).

## Main declarations

* Finite Hankel, observability, and controllability matrices:
  `CoarseMarkovChain.blockHankel`, `CoarseMarkovChain.blockHankelShift`,
  `CoarseMarkovChain.obsMatrix`, `CoarseMarkovChain.ctrlMatrix`,
  `CoarseMarkovChain.blockHankel_eq_obsMatrix_mul_ctrlMatrix`,
  `CoarseMarkovChain.blockHankelShift_eq_obsMatrix_mul_hiddenGenH_mul_ctrlMatrix`.
* Realization trajectory/controllability maps: `obsSeriesLin`, `ctrlSeriesLin`,
  `ker_obsSeriesLin_eq`, `range_ctrlSeriesLin_eq`, `finrank_range_obsSeriesLin_eq`.
* Infinite Hankel operator and closure rank: `CoarseMarkovChain.hankelOp`,
  `CoarseMarkovChain.finiteDimensional_range_hankelOp`, `CoarseMarkovChain.closureRank`,
  `CoarseMarkovChain.closureRank_le_finrank_controllable`,
  `CoarseMarkovChain.closureRank_le_finrank_observable`,
  `CoarseMarkovChain.closureRank_le_rank_projQ`, `CoarseMarkovChain.closureRank_le_card`,
  `CoarseMarkovChain.rank_blockHankel_le_closureRank`,
  `CoarseMarkovChain.closureRank_eq_zero_iff_forall_memoryMoment_zero`.
* Memory depth: `CoarseMarkovChain.memoryDepth`, `CoarseMarkovChain.memoryDepth_eq_top_iff`,
  `CoarseMarkovChain.memoryDepth_ne_top_iff`, `CoarseMarkovChain.memoryDepth_eq_coe_iff`,
  `CoarseMarkovChain.memoryMoment_eq_zero_of_lt_memoryDepth`,
  `CoarseMarkovChain.memoryMoment_memoryDepth_ne_zero`,
  `CoarseMarkovChain.memoryDepth_eq_top_iff_closureRank_eq_zero`.

## Source correspondence

`main.tex` (`arXiv:2610.13951v1`):
* Sec. 5.1:
  `blockHankel`, `obsMatrix`, `ctrlMatrix`, `hankelOp`, `closureRank`.
* Sec. 5.3: `memoryDepth` and its characterizations.
* Sec. 8 (lines 841–847): `closureRank_le_finrank_controllable`,
  `closureRank_le_finrank_observable`, `closureRank_le_rank_projQ`, `closureRank_le_card`.

## Formalization Notes

None.
-/

open scoped BigOperators Matrix

public section

namespace Papers.arxiv_2610_13951
noncomputable section

/-! ### 1. Block Hankel, observability, and controllability matrices -/

namespace CoarseMarkovChain
section BlockHankel
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  (M : CoarseMarkovChain ι α)

/-- Finite `p × q` block Hankel matrix `(i, a) (j, b) ↦ M_{i + j}(a, b)`. -/
def blockHankel (p q : ℕ) : Matrix (Fin p × α) (Fin q × α) ℝ :=
  Matrix.of fun x y ↦ M.memoryMoment ((x.1 : ℕ) + (y.1 : ℕ)) x.2 y.2

/-- Definitional expansion of `CoarseMarkovChain.blockHankel`. -/
theorem blockHankel_def (p q : ℕ) : M.blockHankel p q =
    Matrix.of fun x y ↦ M.memoryMoment ((x.1 : ℕ) + (y.1 : ℕ)) x.2 y.2 := by rfl

/-- Entrywise formula for `CoarseMarkovChain.blockHankel`. -/
@[simp, grind =] theorem blockHankel_apply (p q : ℕ) (x : Fin p × α) (y : Fin q × α) :
    M.blockHankel p q x y = M.memoryMoment ((x.1 : ℕ) + (y.1 : ℕ)) x.2 y.2 := by rfl

/-- One-step shifted finite `p × q` block Hankel matrix `(i, a) (j, b) ↦ M_{i + j + 1}(a, b)`. -/
def blockHankelShift (p q : ℕ) : Matrix (Fin p × α) (Fin q × α) ℝ :=
  Matrix.of fun x y ↦ M.memoryMoment ((x.1 : ℕ) + (y.1 : ℕ) + 1) x.2 y.2

/-- Definitional expansion of `CoarseMarkovChain.blockHankelShift`. -/
theorem blockHankelShift_def (p q : ℕ) : M.blockHankelShift p q =
    Matrix.of fun x y ↦ M.memoryMoment ((x.1 : ℕ) + (y.1 : ℕ) + 1) x.2 y.2 := by rfl

/-- Entrywise formula for `CoarseMarkovChain.blockHankelShift`. -/
@[simp, grind =] theorem blockHankelShift_apply (p q : ℕ) (x : Fin p × α) (y : Fin q × α) :
    M.blockHankelShift p q x y = M.memoryMoment ((x.1 : ℕ) + (y.1 : ℕ) + 1) x.2 y.2 := by rfl

/-- Finite `p`-block observability matrix stacking `A * H ^ i` for `0 ≤ i < p`. -/
def obsMatrix (p : ℕ) : Matrix (Fin p × α) ι ℝ :=
  Matrix.of fun x k ↦ (M.returnOpA * M.hiddenGenH ^ (x.1 : ℕ)) x.2 k

/-- Definitional expansion of `CoarseMarkovChain.obsMatrix`. -/
theorem obsMatrix_def (p : ℕ) : M.obsMatrix p =
    Matrix.of fun x k ↦ (M.returnOpA * M.hiddenGenH ^ (x.1 : ℕ)) x.2 k := by rfl

/-- Entrywise formula for `CoarseMarkovChain.obsMatrix`. -/
@[simp, grind =] theorem obsMatrix_apply (p : ℕ) (x : Fin p × α) (k : ι) :
    M.obsMatrix p x k = (M.returnOpA * M.hiddenGenH ^ (x.1 : ℕ)) x.2 k := by rfl

/-- Finite `q`-block controllability matrix stacking `H ^ j * B` for `0 ≤ j < q`. -/
def ctrlMatrix (q : ℕ) : Matrix ι (Fin q × α) ℝ :=
  Matrix.of fun k y ↦ (M.hiddenGenH ^ (y.1 : ℕ) * M.exitOpB) k y.2

/-- Definitional expansion of `CoarseMarkovChain.ctrlMatrix`. -/
theorem ctrlMatrix_def (q : ℕ) : M.ctrlMatrix q =
    Matrix.of fun k y ↦ (M.hiddenGenH ^ (y.1 : ℕ) * M.exitOpB) k y.2 := by rfl

/-- Entrywise formula for `CoarseMarkovChain.ctrlMatrix`. -/
@[simp, grind =] theorem ctrlMatrix_apply (q : ℕ) (k : ι) (y : Fin q × α) :
    M.ctrlMatrix q k y = (M.hiddenGenH ^ (y.1 : ℕ) * M.exitOpB) k y.2 := by rfl

/-- Factorization `H_{p,q} = O_p * C_q` of the finite block Hankel matrix. -/
theorem blockHankel_eq_obsMatrix_mul_ctrlMatrix (p q : ℕ) :
    M.blockHankel p q = M.obsMatrix p * M.ctrlMatrix q := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [blockHankel_apply, Matrix.mul_apply, obsMatrix_apply, ctrlMatrix_apply,
    memoryMoment_def]
  have h : ((M.returnOpA * M.hiddenGenH ^ (i : ℕ)) * (M.hiddenGenH ^ (j : ℕ) * M.exitOpB)) a b =
      (M.returnOpA * M.hiddenGenH ^ ((i : ℕ) + (j : ℕ)) * M.exitOpB) a b := by
    rw [pow_add]
    simp only [Matrix.mul_assoc]
  simpa [Matrix.mul_apply] using h.symm

/-- Factorization `H^+_{p,q} = O_p * H * C_q` of the shifted block Hankel matrix. -/
theorem blockHankelShift_eq_obsMatrix_mul_hiddenGenH_mul_ctrlMatrix (p q : ℕ) :
    M.blockHankelShift p q = M.obsMatrix p * M.hiddenGenH * M.ctrlMatrix q := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [blockHankelShift_apply, Matrix.mul_apply, obsMatrix_apply, ctrlMatrix_apply,
    memoryMoment_def]
  have h : ((M.returnOpA * M.hiddenGenH ^ (i : ℕ)) * M.hiddenGenH *
      (M.hiddenGenH ^ (j : ℕ) * M.exitOpB)) a b =
      (M.returnOpA * M.hiddenGenH ^ ((i : ℕ) + (j : ℕ) + 1) * M.exitOpB) a b := by
    rw [show (i : ℕ) + (j : ℕ) + 1 = (i : ℕ) + 1 + (j : ℕ) by omega, pow_add, pow_add, pow_one]
    simp only [Matrix.mul_assoc]
  simpa [Matrix.mul_apply, Finset.sum_mul] using h.symm

end BlockHankel
end CoarseMarkovChain

/-! ### 2. Realization observability and controllability operators -/

section RealizationOperators

/-- Infinite observability trajectory map `x ↦ (i ↦ (A * H ^ i) *ᵥ x)`. -/
def obsSeriesLin {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix α κ ℝ) (H : Matrix κ κ ℝ) : (κ → ℝ) →ₗ[ℝ] (ℕ → (α → ℝ)) where
  toFun x i := (A * H ^ i) *ᵥ x
  map_add' _ _ := by ext i a; simp [Matrix.mulVec_add]
  map_smul' _ _ := by ext i a; simp [Matrix.mulVec_smul]

/-- Evaluation formula for `obsSeriesLin`. -/
@[simp, grind =] theorem obsSeriesLin_apply {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix α κ ℝ) (H : Matrix κ κ ℝ) (x : κ → ℝ) (i : ℕ) :
    obsSeriesLin A H x i = (A * H ^ i) *ᵥ x := by rfl

/-- Infinite controllability input map `u ↦ ∑ j ∈ u.support, (H ^ j * B) *ᵥ u j`. -/
def ctrlSeriesLin {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (H : Matrix κ κ ℝ) (B : Matrix κ α ℝ) : (ℕ →₀ (α → ℝ)) →ₗ[ℝ] (κ → ℝ) where
  toFun u := ∑ j ∈ u.support, (H ^ j * B) *ᵥ u j
  map_add' u v := by
    change (u + v).sum (fun j w ↦ (H ^ j * B) *ᵥ w) = _
    rw [Finsupp.sum_add_index' (fun _ ↦ Matrix.mulVec_zero _) (fun _ _ _ ↦ Matrix.mulVec_add _ _ _)]
    rfl
  map_smul' c u := by
    change (c • u).sum (fun j w ↦ (H ^ j * B) *ᵥ w) = c • u.sum (fun j w ↦ (H ^ j * B) *ᵥ w)
    rw [Finsupp.sum_smul_index' (fun _ ↦ Matrix.mulVec_zero _), Finsupp.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ c (u j)

/-- Definitional expansion of `ctrlSeriesLin`. -/
theorem ctrlSeriesLin_def {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (H : Matrix κ κ ℝ) (B : Matrix κ α ℝ) (u : ℕ →₀ (α → ℝ)) :
    ctrlSeriesLin H B u = ∑ j ∈ u.support, (H ^ j * B) *ᵥ u j := by rfl

/-- Action of `ctrlSeriesLin` on a single-index impulse `Finsupp.single j v`. -/
@[simp] theorem ctrlSeriesLin_single {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (H : Matrix κ κ ℝ) (B : Matrix κ α ℝ) (j : ℕ) (v : α → ℝ) :
    ctrlSeriesLin H B (Finsupp.single j v) = (H ^ j * B) *ᵥ v := by
  classical
  by_cases hv : v = 0
  · subst hv; simp [ctrlSeriesLin]
  · simp [ctrlSeriesLin, hv]

/-- Range of `ctrlSeriesLin H B` equals the supremum of ranges `H ^ k * B`. -/
theorem range_ctrlSeriesLin_eq {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (H : Matrix κ κ ℝ) (B : Matrix κ α ℝ) :
    LinearMap.range (ctrlSeriesLin H B) = ⨆ k : ℕ, LinearMap.range (H ^ k * B).mulVecLin := by
  refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
  · rintro _ ⟨u, rfl⟩
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j ⟨u j, rfl⟩
  · rintro _ ⟨v, rfl⟩; exact ⟨Finsupp.single k v, ctrlSeriesLin_single H B k v⟩

/-- Kernel of `obsSeriesLin A H` equals the infimum of kernels `A * H ^ k`. -/
theorem ker_obsSeriesLin_eq {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix α κ ℝ) (H : Matrix κ κ ℝ) :
    LinearMap.ker (obsSeriesLin A H) = ⨅ k : ℕ, LinearMap.ker (A * H ^ k).mulVecLin := by
  ext x; simp [obsSeriesLin, Submodule.mem_iInf, funext_iff]

/-- Finite rank of `LinearMap.range (obsSeriesLin A H)` equals the observability subspace
dimension `finrank (⨆ k, range (A * H ^ k)ᵀ)`. -/
theorem finrank_range_obsSeriesLin_eq {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (A : Matrix α κ ℝ) (H : Matrix κ κ ℝ) :
    Module.finrank ℝ (LinearMap.range (obsSeriesLin A H)) =
      Module.finrank ℝ ↥(⨆ k : ℕ, LinearMap.range ((A * H ^ k)ᵀ).mulVecLin) := by
  classical
  let T : ℕ → Matrix α κ ℝ := fun k ↦ A * H ^ k
  let W : Submodule ℝ (κ → ℝ) := ⨆ k : ℕ, LinearMap.range (T k)ᵀ.mulVecLin
  let Wn : ℕ → Submodule ℝ (κ → ℝ) := fun n ↦ ⨆ k : Fin n, LinearMap.range (T k.1)ᵀ.mulVecLin
  have hmono : Monotone Wn := fun _ _ hmn ↦
    iSup_le fun k ↦ le_iSup_of_le ⟨k.1, k.2.trans_le hmn⟩ le_rfl
  have hW_eq : W = ⨆ n : ℕ, Wn n := le_antisymm
    (iSup_le fun k ↦ le_iSup_of_le (k + 1) (le_iSup_of_le ⟨k, Nat.lt_succ_self k⟩ le_rfl))
    (iSup_le fun _ ↦ iSup_le fun k ↦ le_iSup_of_le k.1 le_rfl)
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian W
  choose idx hidx using fun x (hx : x ∈ S) ↦
    (Submodule.mem_iSup_of_directed Wn hmono.directed_le).mp
      (by rw [← hW_eq, ← hS]; exact Submodule.subset_span hx)
  let N : ℕ := S.attach.sup fun x ↦ idx x.1 x.2
  have hWN : W = Wn N := le_antisymm (by
    rw [← hS, Submodule.span_le]; exact fun x hx ↦ hmono (Finset.le_sup (f := fun y : S ↦
      idx y.1 y.2) (Finset.mem_attach S ⟨x, hx⟩)) (hidx x hx)) (hW_eq ▸ le_iSup Wn N)
  let KN : Submodule ℝ (κ → ℝ) := ⨅ k : Fin N, LinearMap.ker (T k.1).mulVecLin
  have hcomplN : IsCompl KN (Wn N) := by
    simpa [KN, Wn] using
      Matrix.isCompl_iInf_ker_mulVecLin_iSup_range_mulVecLin_conjTranspose (fun k : Fin N ↦ T k.1)
  have hdot : ∀ x ∈ KN, ∀ w ∈ Wn N, dotProduct x w = 0 := fun x hx w hw ↦
    Submodule.iSup_induction (p := fun k : Fin N ↦ LinearMap.range (T k.1)ᵀ.mulVecLin)
      (motive := fun u ↦ dotProduct x u = 0) hw (fun k _ ⟨v, hv⟩ ↦ by
        rw [Submodule.mem_iInf] at hx; have hxk : T k.1 *ᵥ x = 0 := hx k
        rw [← hv, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hxk,
          zero_dotProduct])
      (by simp) (fun _ _ hy hz ↦ by rw [dotProduct_add, hy, hz, add_zero])
  have hK_eq : LinearMap.ker (obsSeriesLin A H) = KN := by
    refine le_antisymm (by rw [ker_obsSeriesLin_eq]; exact le_iInf fun k ↦ iInf_le _ k.1)
      fun x hx ↦ ?_
    rw [ker_obsSeriesLin_eq, Submodule.mem_iInf]; intro k
    have hd := hdot x hx _
      (by rw [← hWN]; exact Submodule.mem_iSup_of_mem k ⟨(T k) *ᵥ x, rfl⟩)
    rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hd
    exact LinearMap.mem_ker.mpr (dotProduct_self_eq_zero.mp hd)
  have hrk := (obsSeriesLin A H).finrank_range_add_finrank_ker
  have hsum := Submodule.finrank_add_eq_of_isCompl (by rwa [hK_eq, hWN] :
    IsCompl (LinearMap.ker (obsSeriesLin A H)) W)
  have hW_fin : Module.finrank ℝ ↥W =
      Module.finrank ℝ ↥(⨆ k : ℕ, LinearMap.range ((A * H ^ k)ᵀ).mulVecLin) := rfl
  rw [Module.finrank_fintype_fun_eq_card] at hrk hsum; rw [← hW_fin]; omega

end RealizationOperators

/-! ### 3. Infinite Hankel operator, closure rank, and memory depth -/

namespace CoarseMarkovChain
section InfiniteHankel

private def blockProj {α : Type*} (p : ℕ) : (ℕ → (α → ℝ)) →ₗ[ℝ] (Fin p × α → ℝ) where
  toFun f x := f x.1.1 x.2; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def blockIncl {α : Type*} (q : ℕ) : (Fin q × α → ℝ) →ₗ[ℝ] (ℕ →₀ (α → ℝ)) :=
  ∑ j : Fin q, (Finsupp.lsingle (j : ℕ)).comp
    ({ toFun := fun v b ↦ v (j, b), map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (Fin q × α → ℝ) →ₗ[ℝ] (α → ℝ))

private lemma blockIncl_apply {α : Type*} (q : ℕ) (v : Fin q × α → ℝ) :
    blockIncl q v = ∑ j : Fin q, Finsupp.single (j : ℕ) (fun b ↦ v (j, b)) := by simp [blockIncl]

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  (M : CoarseMarkovChain ι α)

/-- Infinite block Hankel operator `H_∞ : (ℕ →₀ (α → ℝ)) →ₗ[ℝ] (ℕ → (α → ℝ))`. -/
def hankelOp : (ℕ →₀ (α → ℝ)) →ₗ[ℝ] (ℕ → (α → ℝ)) where
  toFun u i := ∑ j ∈ u.support, M.memoryMoment (i + j) *ᵥ u j
  map_add' u v := by
    ext i a; exact congrFun (Finsupp.sum_add_index' (f := u) (g := v)
      (h := fun j w ↦ M.memoryMoment (i + j) *ᵥ w)
      (fun _ ↦ Matrix.mulVec_zero _) (fun _ _ _ ↦ Matrix.mulVec_add _ _ _)) a
  map_smul' c u := by
    ext i a
    change ((c • u).sum fun j w ↦ M.memoryMoment (i + j) *ᵥ w) a =
      (c • (u.sum fun j w ↦ M.memoryMoment (i + j) *ᵥ w)) a
    rw [Finsupp.sum_smul_index' (fun _ ↦ Matrix.mulVec_zero _), Finsupp.smul_sum]
    exact congrFun (Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ c (u j)) a

/-- Definitional characterization of `CoarseMarkovChain.hankelOp`. -/
theorem hankelOp_def (u : ℕ →₀ (α → ℝ)) :
    M.hankelOp u = fun i ↦ ∑ j ∈ u.support, M.memoryMoment (i + j) *ᵥ u j := by rfl

/-- Evaluation formula for `CoarseMarkovChain.hankelOp`. -/
@[simp, grind =] theorem hankelOp_apply (u : ℕ →₀ (α → ℝ)) (i : ℕ) :
    M.hankelOp u i = ∑ j ∈ u.support, M.memoryMoment (i + j) *ᵥ u j := by rfl

/-- Action of `CoarseMarkovChain.hankelOp` on a single-index impulse `Finsupp.single j v`. -/
theorem hankelOp_single (j : ℕ) (v : α → ℝ) (i : ℕ) :
    M.hankelOp (Finsupp.single j v) i = M.memoryMoment (i + j) *ᵥ v := by
  classical
  by_cases hv : v = 0
  · subst hv; simp
  · simp [hv]

private lemma hankelOp_eq_obsSeriesLin_comp_ctrlSeriesLin :
    M.hankelOp =
      (obsSeriesLin M.returnOpA M.hiddenGenH).comp (ctrlSeriesLin M.hiddenGenH M.exitOpB) := by
  refine LinearMap.ext fun u ↦ funext fun i ↦ funext fun a ↦ ?_
  change (∑ j ∈ u.support, M.memoryMoment (i + j) *ᵥ u j) a =
    ((M.returnOpA * M.hiddenGenH ^ i) *ᵥ ∑ j ∈ u.support, (M.hiddenGenH ^ j * M.exitOpB) *ᵥ u j) a
  rw [Matrix.mulVec_sum]; refine congrFun (Finset.sum_congr rfl fun j _ ↦ ?_) a
  rw [Matrix.mulVec_mulVec, memoryMoment_def, pow_add]; simp only [Matrix.mul_assoc]

/-- The range of `M.hankelOp` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_range_hankelOp : FiniteDimensional ℝ (LinearMap.range M.hankelOp) := by
  have hle : LinearMap.range M.hankelOp ≤
      LinearMap.range (obsSeriesLin M.returnOpA M.hiddenGenH) := by
    rw [M.hankelOp_eq_obsSeriesLin_comp_ctrlSeriesLin]; exact LinearMap.range_comp_le_range _ _
  exact Submodule.finiteDimensional_of_le hle

/-- The linear closure rank `r_cl = rank H_∞ = dim (range H_∞)`. -/
def closureRank : ℕ := Module.finrank ℝ (LinearMap.range M.hankelOp)

/-- Definitional expansion of `CoarseMarkovChain.closureRank`. -/
theorem closureRank_def : M.closureRank = Module.finrank ℝ (LinearMap.range M.hankelOp) := by rfl

/-- Controllability upper bound `r_cl ≤ dim span {H^k (im B) : k ≥ 0}`. -/
theorem closureRank_le_finrank_controllable : M.closureRank ≤
    Module.finrank ℝ ↥(⨆ k : ℕ, LinearMap.range (M.hiddenGenH ^ k * M.exitOpB).mulVecLin) := by
  rw [closureRank_def, M.hankelOp_eq_obsSeriesLin_comp_ctrlSeriesLin, LinearMap.range_comp,
    range_ctrlSeriesLin_eq]
  exact Submodule.finrank_map_le _ _

/-- Observability upper bound `r_cl ≤ dim span {(Hᵀ)^k (im Aᵀ) : k ≥ 0}`. -/
theorem closureRank_le_finrank_observable : M.closureRank ≤ Module.finrank ℝ
    ↥(⨆ k : ℕ, LinearMap.range ((M.returnOpA * M.hiddenGenH ^ k)ᵀ).mulVecLin) := by
  rw [closureRank_def, ← finrank_range_obsSeriesLin_eq M.returnOpA M.hiddenGenH]
  exact Submodule.finrank_mono (by
    rw [M.hankelOp_eq_obsSeriesLin_comp_ctrlSeriesLin]; exact LinearMap.range_comp_le_range _ _)

/-- Hidden-projection invariance `Q * (H^k * B) = H^k * B`. -/
theorem projQ_mul_hiddenGenH_pow_mul_exitOpB (k : ℕ) :
    M.projQ * (M.hiddenGenH ^ k * M.exitOpB) = M.hiddenGenH ^ k * M.exitOpB := by
  induction k with
  | zero => rw [pow_zero, Matrix.one_mul, exitOpB_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      M.projQ_mul_projQ]
  | succ k _ =>
    simp only [pow_succ', hiddenGenH_def, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M.projQ M.projQ, M.projQ_mul_projQ]

/-- Hidden-projection rank bound `r_cl ≤ rank Q`. -/
theorem closureRank_le_rank_projQ : M.closureRank ≤ M.projQ.rank := by
  refine M.closureRank_le_finrank_controllable.trans (Submodule.finrank_mono (iSup_le fun k ↦ ?_))
  rintro _ ⟨v, rfl⟩; exact ⟨(M.hiddenGenH ^ k * M.exitOpB) *ᵥ v, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      M.projQ_mul_hiddenGenH_pow_mul_exitOpB k]⟩

/-- Ambient dimension bound `r_cl ≤ Fintype.card ι`. -/
theorem closureRank_le_card : M.closureRank ≤ Fintype.card ι :=
  M.closureRank_le_rank_projQ.trans M.projQ.rank_le_card_height

/-- Matrix linear map identity `H_{p,q} = Π_p ∘ H_∞ ∘ ι_q`. -/
private lemma blockHankel_mulVecLin_eq (p q : ℕ) :
    (M.blockHankel p q).mulVecLin =
      (blockProj (α := α) p).comp (M.hankelOp.comp (blockIncl (α := α) q)) := by
  refine LinearMap.ext fun v ↦ funext fun ⟨i, a⟩ ↦ ?_
  simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, blockProj, blockIncl_apply,
    LinearMap.coe_mk, AddHom.coe_mk, map_sum, hankelOp_single, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, blockHankel_apply]
  simp

/-- Every finite block Hankel matrix has rank at most `M.closureRank`. -/
theorem rank_blockHankel_le_closureRank (p q : ℕ) : (M.blockHankel p q).rank ≤ M.closureRank := by
  rw [Matrix.rank, M.blockHankel_mulVecLin_eq p q, LinearMap.range_comp, closureRank_def]
  have := M.finiteDimensional_range_hankelOp
  exact (Submodule.finrank_map_le _ _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

/-- Zero closure rank is equivalent to vanishing of all memory moments. -/
theorem closureRank_eq_zero_iff_forall_memoryMoment_zero :
    M.closureRank = 0 ↔ ∀ k : ℕ, M.memoryMoment k = 0 := by
  constructor
  · intro hr k
    have hbot : LinearMap.range M.hankelOp = ⊥ := by
      have := M.finiteDimensional_range_hankelOp
      exact Submodule.finrank_eq_zero.mp (M.closureRank_def ▸ hr)
    ext a b
    have hv : M.hankelOp (Finsupp.single 0 (Pi.single b (1 : ℝ))) ∈
        LinearMap.range M.hankelOp := ⟨_, rfl⟩
    rw [hbot, Submodule.mem_bot] at hv
    simpa [M.hankelOp_single, Matrix.mulVec_single] using congrFun (congrFun hv k) a
  · intro h0
    have hhop : M.hankelOp = 0 := by ext u i a; simp [M.hankelOp_apply, h0]
    rw [closureRank_def, hhop, LinearMap.range_zero, finrank_bot]

/-- Memory depth `d_⋆ = min {k ≥ 0 : M_k ≠ 0}` in `WithTop ℕ`, taking value `⊤` under closure. -/
def memoryDepth : WithTop ℕ := sInf (Nat.cast '' {k : ℕ | M.memoryMoment k ≠ 0})

/-- Definitional expansion of `CoarseMarkovChain.memoryDepth`. -/
theorem memoryDepth_def :
    M.memoryDepth = sInf (Nat.cast '' {k : ℕ | M.memoryMoment k ≠ 0}) := by rfl

/-- `M.memoryDepth = ⊤` if and only if every memory moment vanishes. -/
theorem memoryDepth_eq_top_iff : M.memoryDepth = ⊤ ↔ ∀ k : ℕ, M.memoryMoment k = 0 := by
  rw [memoryDepth_def, sInf_eq_top]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  refine ⟨fun h k ↦ by_contra fun hk ↦ WithTop.coe_ne_top (h _ k hk rfl),
    fun h _ k hk _ ↦ absurd (h k) hk⟩

/-- `M.memoryDepth ≠ ⊤` if and only if some memory moment is nonzero. -/
theorem memoryDepth_ne_top_iff : M.memoryDepth ≠ ⊤ ↔ ∃ k : ℕ, M.memoryMoment k ≠ 0 := by
  rw [ne_eq, M.memoryDepth_eq_top_iff, not_forall]

/-- `M.memoryDepth = d` if and only if `M_d ≠ 0` and `M_k = 0` for all `k < d`. -/
theorem memoryDepth_eq_coe_iff (d : ℕ) :
    M.memoryDepth = (d : ℕ) ↔ M.memoryMoment d ≠ 0 ∧ ∀ k < d, M.memoryMoment k = 0 := by
  constructor
  · intro hd
    refine ⟨by_contra fun hd0 ↦ ?_, fun k hk ↦ by_contra fun hk0 ↦ ?_⟩
    · have hd0' : M.memoryMoment d = 0 := not_not.mp hd0
      have hle : ((d + 1 : ℕ) : WithTop ℕ) ≤ M.memoryDepth := le_sInf fun _ ⟨k, hk, hkx⟩ ↦ by
        rw [← hkx]
        have hkd : k ≠ d := fun h ↦ hk (h ▸ hd0')
        have hle' : (d : WithTop ℕ) ≤ (k : WithTop ℕ) := by rw [← hd]; exact sInf_le ⟨k, hk, rfl⟩
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt
          (lt_of_le_of_ne (Nat.cast_le.mp hle') (Ne.symm hkd)))
      rw [hd] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)
    · have hle : M.memoryDepth ≤ (k : WithTop ℕ) := sInf_le ⟨k, hk0, rfl⟩
      rw [hd] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)
  · rintro ⟨hd, hlt⟩
    refine le_antisymm (sInf_le ⟨d, hd, rfl⟩) (le_sInf fun _ ⟨k, hk, hkx⟩ ↦ ?_)
    rw [← hkx]; exact Nat.cast_le.mpr (Nat.le_of_not_lt fun hlt' ↦ hk (hlt k hlt'))

/-- Every memory moment below `M.memoryDepth` vanishes. -/
theorem memoryMoment_eq_zero_of_lt_memoryDepth {k : ℕ}
    (hk : (k : WithTop ℕ) < M.memoryDepth) : M.memoryMoment k = 0 := by
  cases h : M.memoryDepth with
  | top => exact M.memoryDepth_eq_top_iff.mp h k
  | coe d => exact ((M.memoryDepth_eq_coe_iff d).mp h).2 k (WithTop.coe_lt_coe.mp (h ▸ hk))

/-- If `M.memoryDepth = d` is finite, then `M_d ≠ 0`. -/
theorem memoryMoment_memoryDepth_ne_zero {d : ℕ} (hd : M.memoryDepth = (d : ℕ)) :
    M.memoryMoment d ≠ 0 :=
  ((M.memoryDepth_eq_coe_iff d).mp hd).1

/-- Memory depth is infinite if and only if closure rank is zero. -/
theorem memoryDepth_eq_top_iff_closureRank_eq_zero : M.memoryDepth = ⊤ ↔ M.closureRank = 0 :=
  M.memoryDepth_eq_top_iff.trans M.closureRank_eq_zero_iff_forall_memoryMoment_zero.symm

end InfiniteHankel
end CoarseMarkovChain

end
end Papers.arxiv_2610_13951
