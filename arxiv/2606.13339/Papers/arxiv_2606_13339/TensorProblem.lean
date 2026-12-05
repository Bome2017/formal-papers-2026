module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirong Liu, Heping Wang, "A Note About
   Algebraic $(s, t)$-Weak Tractability Of Linear Tensor Product Problems In The Worst-Case
   Setting", arXiv:2606.13339, https://arxiv.org/abs/2606.13339. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Topology.Order.DecreasingRearrangement

import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Linear Tensor Product Problems, Worst-Case Error, and Weak Tractability

This module formalizes under standard Lean axioms the foundational Hilbert-space tensor-product
and information-based complexity framework for linear tensor product problems $S = (S_d)_{d \ge 1}$
in the worst-case setting under arbitrary continuous linear information $\Lambda^{\mathrm{all}}$.

Starting from an arbitrary bounded (and when required compact) linear operator $S_1 : H_1 \to G_1$
between real inner product / Hilbert spaces, we construct the $1$-indexed $d$-fold completed Hilbert
tensor powers $H_d = H_1^{\widehat{\otimes} d}$ and $G_d = G_1^{\widehat{\otimes} d}$ so that
$H_1^{\widehat{\otimes} 1} = H_1$ definitionally, pure tensors, tensor Hilbert bases, the $d$-fold
completed tensor operator $S_d = S_1^{\widehat{\otimes} d}$, and the Gram operator
$W_d = S_d^* S_d = W_1^{\widehat{\otimes} d}$, establishing compactness of $S_d$ from compactness
of $S_1$. We then formalize the univariate and $d$-fold ordered squared singular values $\lambda_j$
and $\lambda_{d, j}$, their connection to eigenvalues of $W_1$ on infinite-dimensional Hilbert
spaces, their characterization as the non-increasing rearrangement of tensor-product eigenvalues
$\lambda_{d, \mathbf{j}} = \prod_{k=1}^d \lambda_{j_k}$, and the top eigenvalue multiplicity $m$.
Finally, we formalize arbitrary continuous linear algorithms $A_{n, d}$ using $n$ evaluations from
$\Lambda^{\mathrm{all}}$, prove the Hilbert-space worst-case error identity
$e(n, d) = a_n(S_d) = \sqrt{\lambda_{d, n+1}}$, establish the superlevel-cardinality formula for
information complexity $n^X(\varepsilon, S_d)$ under the absolute and normalized error criteria,
and define the joint tractability filter $\varepsilon^{-1} + d \to \infty$ together with algebraic
and exponential $(s, t)$-weak tractability.

## Main declarations

* `Papers.«arxiv-2606.13339».tensorSpace`, `Papers.«arxiv-2606.13339».pureTensor`,
  `Papers.«arxiv-2606.13339».hilbertBasisTensor`, `Papers.«arxiv-2606.13339».tensorOp`,
  `Papers.«arxiv-2606.13339».gramOp`, `Papers.«arxiv-2606.13339».isCompactOperator_tensorOp`:
  $1$-indexed $d$-fold completed Hilbert tensor powers, pure tensors, tensor Hilbert bases,
  completed tensor-power operators, Gram operators, and preservation of compactness.
* `Papers.«arxiv-2606.13339».univariateEigenvalue`,
  `Papers.«arxiv-2606.13339».tensorProductEigenvalue`,
  `Papers.«arxiv-2606.13339».tensorEigenvalue`,
  `Papers.«arxiv-2606.13339».hasEigenvalue_gramOp_univariateEigenvalue`,
  `Papers.«arxiv-2606.13339».tensorEigenvalue_eq_decreasingRearrangement`,
  `Papers.«arxiv-2606.13339».topMultiplicity`: univariate and $d$-fold squared singular values,
  spectral realization via $W_1 = S_1^* S_1$, decreasing-rearrangement and superlevel-multiplicity
  identities, and top eigenvalue multiplicity.
* `Papers.«arxiv-2606.13339».LinearInfoAlgorithm`, `Papers.«arxiv-2606.13339».worstCaseError`,
  `Papers.«arxiv-2606.13339».initialError`,
  `Papers.«arxiv-2606.13339».worstCaseError_eq_singularValue`,
  `Papers.«arxiv-2606.13339».ErrorCriterion`, `Papers.«arxiv-2606.13339».critFactor`,
  `Papers.«arxiv-2606.13339».infoComplexity`,
  `Papers.«arxiv-2606.13339».infoComplexity_eq_sInf_eigenvalue`,
  `Papers.«arxiv-2606.13339».infoComplexity_eq_ncard`: $\Lambda^{\mathrm{all}}$ algorithms,
  worst-case and initial errors, singular-value identity, and information complexity formulas.
* `Papers.«arxiv-2606.13339».tractabilityFilter`,
  `Papers.«arxiv-2606.13339».IsAlgWeaklyTractable`,
  `Papers.«arxiv-2606.13339».IsExpWeaklyTractable`,
  `Papers.«arxiv-2606.13339».posLog_natCast_eq_log`: joint IBC tractability filter, slice
  convergence lemmas, and algebraic / exponential $(s, t)$-weak tractability predicates.

## Source correspondence

From `wt8.tex` (Section 1.1, lines 325–432):
* Lines 335–363 ($H_d$, $G_d$, $S_d$, $W_d$, $\lambda_j$, $m$, $\lambda_{d, \mathbf{j}}$,
  $\lambda_{d, j}$): `tensorSpace`, `pureTensor`, `hilbertBasisTensor`, `tensorOp`, `gramOp`,
  `isCompactOperator_tensorOp`, `univariateEigenvalue`, `tensorProductEigenvalue`,
  `tensorEigenvalue`, `hasEigenvalue_gramOp_univariateEigenvalue`,
  `tensorEigenvalue_eq_decreasingRearrangement`, `tensorEigenvalue_one`, `topMultiplicity`.
* Lines 366–410 ($\Lambda^{\mathrm{all}}$, $A_{n, d}$, $e(n, d)$, $e(0, d)$, $\mathrm{CRI}_d$,
  $n^X(\varepsilon, S_d)$, `\label{1.1}`): `LinearInfoAlgorithm`, `algoWorstCaseErrorENNReal`,
  `worstCaseError`, `initialError`, `worstCaseError_eq_singularValue`,
  `worstCaseError_tensorOp_eq_sqrt`, `initialError_tensorOp_eq`, `ErrorCriterion`, `critFactor`,
  `infoComplexity`, `infoComplexity_abs_eq_nor`, `infoComplexity_abs_mul_eq_nor_one`,
  `infoComplexity_smul`, `infoComplexity_eq_sInf_eigenvalue`, `infoComplexity_eq_ncard`.
* Lines 412–432 (ALG-$(s, t)$-WT and EXP-$(s, t)$-WT as $\varepsilon^{-1} + d \to \infty$):
  `tractabilityFilter`, `tendsto_tractabilityFilter_nhds_zero_iff`, `IsAlgWeaklyTractable`,
  `IsExpWeaklyTractable`, `posLog_natCast_eq_log`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2606_13339

/-! ### 1-indexed $d$-fold completed Hilbert tensor powers and operators -/

section TensorPower

universe u

/-- Bundled real inner product space structure used in the recursive construction of
`tensorSpace`. -/
structure TensorSpaceBundle : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Normed additive commutative group structure on `carrier`. -/
  instNormedAddCommGroup : NormedAddCommGroup carrier
  /-- Real inner product space structure on `carrier`. -/
  instInnerProductSpace :
    @InnerProductSpace ℝ carrier _ instNormedAddCommGroup.toSeminormedAddCommGroup

/-- Zero-indexed recursive bundle of completed Hilbert tensor powers: `0 ↦ E` and
`k + 1 ↦ HilbertTensor ℝ E prev`. -/
noncomputable def tensorSpaceAux (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ℕ → TensorSpaceBundle.{u}
  | 0 => ⟨E, inferInstance, inferInstance⟩
  | k + 1 =>
    let prev := tensorSpaceAux E k
    let _ : NormedAddCommGroup prev.carrier := prev.instNormedAddCommGroup
    let _ : InnerProductSpace ℝ prev.carrier := prev.instInnerProductSpace
    ⟨HilbertTensor ℝ E prev.carrier, inferInstance, inferInstance⟩

/-- Normed additive commutative group structure on `(tensorSpaceAux E k).carrier`. -/
noncomputable instance instNormedAddCommGroupTensorSpaceAux (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) :
    NormedAddCommGroup (tensorSpaceAux E k).carrier :=
  (tensorSpaceAux E k).instNormedAddCommGroup

/-- Real inner product space structure on `(tensorSpaceAux E k).carrier`. -/
noncomputable instance instInnerProductSpaceTensorSpaceAux (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) :
    InnerProductSpace ℝ (tensorSpaceAux E k).carrier :=
  (tensorSpaceAux E k).instInnerProductSpace

/-- The $1$-indexed $d$-fold completed Hilbert tensor power $E^{\widehat{\otimes} d}$ for
$d \in \mathbb{N}_+$, defined from `d.natPred` so that `tensorSpace E 1 = E` definitionally. -/
def tensorSpace (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ+) : Type u :=
  (tensorSpaceAux E d.natPred).carrier

/-- Normed additive commutative group structure on `tensorSpace E d`, definitionally equal to the
given instance on `E` when `d = 1`. -/
noncomputable instance instNormedAddCommGroupTensorSpace (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ+) :
    NormedAddCommGroup (tensorSpace E d) :=
  (tensorSpaceAux E d.natPred).instNormedAddCommGroup

/-- Real inner product space structure on `tensorSpace E d`, definitionally equal to the given
instance on `E` when `d = 1`. -/
noncomputable instance instInnerProductSpaceTensorSpace (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ+) :
    InnerProductSpace ℝ (tensorSpace E d) :=
  (tensorSpaceAux E d.natPred).instInnerProductSpace

private theorem completeSpace_tensorSpaceAux_succ (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : ℕ) : CompleteSpace (tensorSpaceAux E (k + 1)).carrier := by
  change CompleteSpace (HilbertTensor ℝ E (tensorSpaceAux E k).carrier)
  infer_instance

/-- Completeness of `(tensorSpaceAux E k).carrier` whenever `E` is complete. -/
instance instCompleteSpaceTensorSpaceAux (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (k : ℕ) :
    CompleteSpace (tensorSpaceAux E k).carrier := by
  cases k with
  | zero => exact ‹CompleteSpace E›
  | succ k => exact completeSpace_tensorSpaceAux_succ E k

/-- Completeness of `tensorSpace E d` whenever `E` is complete. -/
instance instCompleteSpaceTensorSpace (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (d : ℕ+) : CompleteSpace (tensorSpace E d) :=
  instCompleteSpaceTensorSpaceAux E d.natPred

end TensorPower

section PureTensorAndBasis

/-- Zero-indexed recursive pure tensor on `(k + 1)` vectors in `E`. -/
noncomputable def pureTensorAux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ∀ k : ℕ, (Fin (k + 1) → E) → (tensorSpaceAux E k).carrier
  | 0, v => v 0
  | k + 1, v => HilbertTensor.tmul ℝ (v 0) (pureTensorAux k (Fin.tail v))

/-- Completed pure tensor $v_0 \mathbin{\widehat{\otimes}} \cdots \mathbin{\widehat{\otimes}}
v_{d-1}$ in `tensorSpace E d`. -/
noncomputable def pureTensor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ+} (v : Fin d → E) : tensorSpace E d :=
  pureTensorAux d.natPred (fun i ↦ v (Fin.cast (PNat.natPred_add_one d) i))

/-- Definitional unfolding of `pureTensor`. -/
theorem pureTensor_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ+} (v : Fin d → E) :
    pureTensor v = pureTensorAux d.natPred (fun i ↦ v (Fin.cast (PNat.natPred_add_one d) i)) :=
  rfl

@[simp, grind =] theorem pureTensor_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin (1 : ℕ+) → E) : pureTensor v = (v 0 : tensorSpace E 1) := rfl

private theorem inner_pureTensorAux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ (k : ℕ) (u v : Fin (k + 1) → E),
      inner ℝ (pureTensorAux k u) (pureTensorAux k v) = ∏ i : Fin (k + 1), inner ℝ (u i) (v i)
  | 0, u, v => by
    change inner ℝ (u 0) (v 0) = ∏ i : Fin 1, inner ℝ (u i) (v i)
    simp
  | k + 1, u, v => by
    change inner ℝ (HilbertTensor.tmul ℝ (u 0) (pureTensorAux k (Fin.tail u)))
        (HilbertTensor.tmul ℝ (v 0) (pureTensorAux k (Fin.tail v))) = _
    rw [HilbertTensor.inner_tmul, inner_pureTensorAux k,
      Fin.prod_univ_succ (f := fun i : Fin (k + 2) ↦ inner ℝ (u i) (v i))]
    rfl

@[simp, grind =] theorem inner_pureTensor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ+} (u v : Fin d → E) :
    inner ℝ (pureTensor u) (pureTensor v) = ∏ k : Fin d, inner ℝ (u k) (v k) := by
  change inner ℝ (pureTensorAux d.natPred _) (pureTensorAux d.natPred _) = _
  rw [inner_pureTensorAux]
  exact Equiv.prod_comp (Fin.castOrderIso (PNat.natPred_add_one d)).toEquiv
    (fun k ↦ inner ℝ (u k) (v k))

private theorem norm_pureTensorAux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ (k : ℕ) (v : Fin (k + 1) → E), ‖pureTensorAux k v‖ = ∏ i : Fin (k + 1), ‖v i‖
  | 0, v => by
    change ‖v 0‖ = ∏ i : Fin 1, ‖v i‖
    simp
  | k + 1, v => by
    change ‖HilbertTensor.tmul ℝ (v 0) (pureTensorAux k (Fin.tail v))‖ = _
    rw [HilbertTensor.norm_tmul, norm_pureTensorAux k,
      Fin.prod_univ_succ (f := fun i : Fin (k + 2) ↦ ‖v i‖)]
    rfl

@[simp, grind =] theorem norm_pureTensor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ+} (v : Fin d → E) : ‖pureTensor v‖ = ∏ k : Fin d, ‖v k‖ := by
  change ‖pureTensorAux d.natPred _‖ = _
  rw [norm_pureTensorAux]
  exact Equiv.prod_comp (Fin.castOrderIso (PNat.natPred_add_one d)).toEquiv (fun k ↦ ‖v k‖)

private theorem dense_span_pureTensorAux {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ι ℝ E) :
    ∀ k : ℕ, ⊤ ≤ (Submodule.span ℝ
      (Set.range fun idx : Fin (k + 1) → ι ↦
        pureTensorAux k (fun j ↦ b (idx j)))).topologicalClosure
  | 0 => by
    change ⊤ ≤ (Submodule.span ℝ
      (Set.range fun idx : Fin 1 → ι ↦ b (idx 0))).topologicalClosure
    have hrange : (Set.range fun idx : Fin 1 → ι ↦ b (idx 0)) = Set.range b := by
      ext x; constructor
      · rintro ⟨idx, rfl⟩; exact ⟨idx 0, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨fun _ ↦ i, rfl⟩
    rw [hrange, b.dense_span]
  | k + 1 => by
    let S : Submodule ℝ (HilbertTensor ℝ E (tensorSpaceAux E k).carrier) :=
      (Submodule.span ℝ (Set.range fun idx : Fin (k + 2) → ι ↦
        HilbertTensor.tmul ℝ (b (idx 0))
          (pureTensorAux k (Fin.tail (fun j ↦ b (idx j)))))).topologicalClosure
    change ⊤ ≤ S
    rw [← HilbertTensor.topologicalClosure_span_tmul]
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]
    rintro _ ⟨x, w, rfl⟩
    have hbi : ∀ i : ι, HilbertTensor.tmul ℝ (b i) w ∈ S := fun i ↦ by
      let K₁ : Submodule ℝ (tensorSpaceAux E k).carrier :=
        S.comap (HilbertTensor.tmulRight ℝ (b i)).toLinearMap
      have hK₁_closed : IsClosed (K₁ : Set (tensorSpaceAux E k).carrier) :=
        (Submodule.isClosed_topologicalClosure _).preimage
          (HilbertTensor.tmulRight ℝ (b i)).continuous
      have hK₁_top : ⊤ ≤ K₁ := by
        refine (dense_span_pureTensorAux b k).trans
          (Submodule.topologicalClosure_minimal _ ?_ hK₁_closed)
        rw [Submodule.span_le]
        rintro _ ⟨idx', rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
          HilbertTensor.tmulRight_apply]
        have hcons : (HilbertTensor.tmul ℝ (b i) (pureTensorAux k fun j ↦ b (idx' j))) =
            HilbertTensor.tmul ℝ (b ((Fin.cons i idx' : Fin (k + 2) → ι) 0))
              (pureTensorAux k (Fin.tail fun j ↦ b ((Fin.cons i idx' : Fin (k + 2) → ι) j))) := by
          have htl : (Fin.tail fun j : Fin (k + 2) ↦ b ((Fin.cons i idx' : Fin (k + 2) → ι) j)) =
              fun j : Fin (k + 1) ↦ b (idx' j) := by
            ext j; simp [Fin.tail]
          rw [Fin.cons_zero, htl]
        exact Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨Fin.cons i idx', hcons.symm⟩)
      have hw : w ∈ K₁ := hK₁_top trivial
      rwa [Submodule.mem_comap, ContinuousLinearMap.coe_coe, HilbertTensor.tmulRight_apply] at hw
    let K₂ : Submodule ℝ E := S.comap (HilbertTensor.tmulLeft ℝ w).toLinearMap
    have hK₂_closed : IsClosed (K₂ : Set E) :=
      (Submodule.isClosed_topologicalClosure _).preimage (HilbertTensor.tmulLeft ℝ w).continuous
    have hK₂_top : ⊤ ≤ K₂ := by
      rw [← b.dense_span]
      refine Submodule.topologicalClosure_minimal _ ?_ hK₂_closed
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
        HilbertTensor.tmulLeft_apply]
      exact hbi i
    have hx : x ∈ K₂ := hK₂_top trivial
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, HilbertTensor.tmulLeft_apply] at hx
    exact hx

/-- The $d$-fold tensor Hilbert basis on `tensorSpace E d` induced by a Hilbert basis `b` of `E`,
mapping each multi-index `idx : Fin d → ι` to `pureTensor (fun k ↦ b (idx k))`. -/
noncomputable def hilbertBasisTensor {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ι ℝ E) (d : ℕ+) : HilbertBasis (Fin d → ι) ℝ (tensorSpace E d) :=
  @HilbertBasis.mk (Fin d → ι) ℝ _ (tensorSpace E d) _ _
    (@instCompleteSpaceTensorSpace E _ _
      (b.repr.toIsometryEquiv.completeSpace_iff.mpr inferInstance) d)
    (fun idx : Fin d → ι ↦ pureTensor (fun k ↦ b (idx k)))
    (by
      refine ⟨fun idx ↦ ?_, fun {idx₁ idx₂} hne ↦ ?_⟩
      · rw [norm_pureTensor]
        exact Finset.prod_eq_one fun k _ ↦ b.orthonormal.1 (idx k)
      · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
        rw [inner_pureTensor]
        exact Finset.prod_eq_zero (Finset.mem_univ k₀) (b.orthonormal.2 hk₀))
    (by
      change ⊤ ≤ (Submodule.span ℝ
        (Set.range fun idx : Fin d → ι ↦
          pureTensorAux d.natPred (fun i ↦ b (idx (Fin.cast (PNat.natPred_add_one d) i))))
        ).topologicalClosure
      have hrange :
          (Set.range fun idx : Fin d → ι ↦
            pureTensorAux d.natPred (fun i ↦ b (idx (Fin.cast (PNat.natPred_add_one d) i)))) =
          Set.range (fun idx : Fin (d.natPred + 1) → ι ↦
            pureTensorAux d.natPred (fun j ↦ b (idx j))) := by
        ext z; constructor
        · rintro ⟨idx, rfl⟩
          exact ⟨fun j ↦ idx (Fin.cast (PNat.natPred_add_one d) j), rfl⟩
        · rintro ⟨idx, rfl⟩
          exact ⟨fun k ↦ idx (Fin.cast (PNat.natPred_add_one d).symm k), by simp⟩
      rw [hrange]
      exact dense_span_pureTensorAux b d.natPred)

@[simp, grind =] theorem hilbertBasisTensor_apply {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ι ℝ E) (d : ℕ+) (idx : Fin d → ι) :
    hilbertBasisTensor b d idx = pureTensor (fun k ↦ b (idx k)) := by
  unfold hilbertBasisTensor
  exact congrFun (@HilbertBasis.coe_mk (Fin d → ι) ℝ _ (tensorSpace E d) _ _
    (@instCompleteSpaceTensorSpace E _ _
      (b.repr.toIsometryEquiv.completeSpace_iff.mpr inferInstance) d) _ _ _) idx

end PureTensorAndBasis

section TensorOpAndGram

/-- Zero-indexed recursive completed tensor power of a bounded linear operator. -/
noncomputable def tensorOpAux {H₁ G₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    (S₁ : H₁ →L[ℝ] G₁) :
    ∀ k : ℕ, (tensorSpaceAux H₁ k).carrier →L[ℝ] (tensorSpaceAux G₁ k).carrier
  | 0 => S₁
  | k + 1 => HilbertTensor.mapL S₁ (tensorOpAux S₁ k)

/-- The $1$-indexed $d$-fold completed tensor-power operator
$S_d = S_1^{\widehat{\otimes} d} : H_1^{\widehat{\otimes} d} \to G_1^{\widehat{\otimes} d}$,
constructed so that `tensorOp S₁ 1 = S₁` definitionally. -/
noncomputable def tensorOp {H₁ G₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) : tensorSpace H₁ d →L[ℝ] tensorSpace G₁ d :=
  tensorOpAux S₁ d.natPred

@[simp, grind =] theorem tensorOp_one {H₁ G₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    (S₁ : H₁ →L[ℝ] G₁) : tensorOp S₁ 1 = (S₁ : tensorSpace H₁ 1 →L[ℝ] tensorSpace G₁ 1) := rfl

private theorem tensorOpAux_pureTensorAux {H₁ G₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    (S₁ : H₁ →L[ℝ] G₁) : ∀ (k : ℕ) (v : Fin (k + 1) → H₁),
      tensorOpAux S₁ k (pureTensorAux k v) = pureTensorAux k (fun i ↦ S₁ (v i))
  | 0, _ => rfl
  | k + 1, v => by
    change HilbertTensor.mapL S₁ (tensorOpAux S₁ k)
      (HilbertTensor.tmul ℝ (v 0) (pureTensorAux k (Fin.tail v))) = _
    rw [HilbertTensor.mapL_tmul, tensorOpAux_pureTensorAux S₁ k]; rfl

@[simp, grind =] theorem tensorOp_pureTensor {H₁ G₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    (S₁ : H₁ →L[ℝ] G₁) {d : ℕ+} (v : Fin d → H₁) :
    tensorOp S₁ d (pureTensor v) = pureTensor (fun k ↦ S₁ (v k)) :=
  tensorOpAux_pureTensorAux S₁ d.natPred _

private theorem tensorOpAux_smul {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] (c : ℝ) (S₁ : H₁ →L[ℝ] G₁) :
    ∀ k : ℕ, tensorOpAux (c • S₁) k = (c ^ (k + 1)) • tensorOpAux S₁ k
  | 0 => by
    change c • S₁ = (c ^ 1) • S₁
    rw [pow_one]
  | k + 1 => by
    change HilbertTensor.mapL (c • S₁) (tensorOpAux (c • S₁) k) =
      (c ^ (k + 1 + 1)) • HilbertTensor.mapL S₁ (tensorOpAux S₁ k)
    rw [tensorOpAux_smul c S₁ k, HilbertTensor.mapL_smul_left, HilbertTensor.mapL_smul_right,
      smul_smul]
    congr 1; ring

/-- Scalar homogeneity of `tensorOp`:
$(c S_1)^{\widehat{\otimes} d} = c^d S_1^{\widehat{\otimes} d}$. -/
theorem tensorOp_smul {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] (c : ℝ) (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) :
    tensorOp (c • S₁) d = (c ^ (d : ℕ)) • tensorOp S₁ d := by
  have hd := tensorOpAux_smul c S₁ d.natPred
  rw [PNat.natPred_add_one] at hd
  exact hd

private theorem norm_tensorOpAux_le {H₁ G₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    (S₁ : H₁ →L[ℝ] G₁) : ∀ k : ℕ, ‖tensorOpAux S₁ k‖ ≤ ‖S₁‖ ^ (k + 1)
  | 0 => by
    change ‖S₁‖ ≤ ‖S₁‖ ^ 1
    rw [pow_one]
  | k + 1 => by
    change ‖HilbertTensor.mapL S₁ (tensorOpAux S₁ k)‖ ≤ ‖S₁‖ ^ (k + 1 + 1)
    refine (HilbertTensor.norm_mapL_le S₁ (tensorOpAux S₁ k)).trans ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (norm_tensorOpAux_le S₁ k) (norm_nonneg S₁)

/-- Operator-norm multiplicativity $\|S_1^{\widehat{\otimes} d}\| = \|S_1\|^d$. -/
theorem norm_tensorOp {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) :
    ‖tensorOp S₁ d‖ = ‖S₁‖ ^ (d : ℕ) := by
  refine le_antisymm ?_ ?_
  · have hd := norm_tensorOpAux_le S₁ d.natPred
    rw [PNat.natPred_add_one] at hd
    exact hd
  · have hpow : ∀ r : ℝ, 0 ≤ r → r < ‖S₁‖ → r ^ (d : ℕ) ≤ ‖tensorOp S₁ d‖ := fun r hr hlt ↦ by
      have hex : ∃ x : H₁, r * ‖x‖ < ‖S₁ x‖ := by
        by_contra! hle
        exact hlt.not_ge (S₁.opNorm_le_bound hr hle)
      obtain ⟨x, hx⟩ := hex
      have hx0 : 0 < ‖x‖ := by
        by_contra! hle
        have h0 : x = 0 := norm_le_zero_iff.mp hle
        simp [h0] at hx
      let u : H₁ := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx0.ne']
      have hSu : r < ‖S₁ u‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, lt_inv_mul_iff₀' hx0]
        exact hx
      calc r ^ (d : ℕ) ≤ ‖S₁ u‖ ^ (d : ℕ) := pow_le_pow_left₀ hr hSu.le _
        _ = ‖tensorOp S₁ d (pureTensor fun _ : Fin d ↦ u)‖ := by
          rw [tensorOp_pureTensor, norm_pureTensor, Finset.prod_const, Finset.card_fin]
        _ ≤ ‖tensorOp S₁ d‖ * ‖pureTensor fun _ : Fin d ↦ u‖ := (tensorOp S₁ d).le_opNorm _
        _ = ‖tensorOp S₁ d‖ := by simp [hu]
    rcases eq_or_lt_of_le (norm_nonneg S₁) with h0 | hpos
    · rw [← h0, zero_pow d.ne_zero]; exact norm_nonneg _
    · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
      rcases lt_or_ge a 0 with ha0 | ha0
      · exact ha0.le.trans (norm_nonneg _)
      · have hr_lt : a ^ ((d : ℝ)⁻¹) < ‖S₁‖ := by
          have hd_pos : (0 : ℝ) < (d : ℕ) := Nat.cast_pos.mpr d.pos
          rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg ha0 _) (norm_nonneg S₁) hd_pos,
            ← Real.rpow_mul ha0, inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
          simpa only [Real.rpow_natCast] using ha
        have hle := hpow (a ^ ((d : ℝ)⁻¹)) (Real.rpow_nonneg ha0 _) hr_lt
        rwa [← Real.rpow_natCast, ← Real.rpow_mul ha0,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr d.ne_zero), Real.rpow_one] at hle

private theorem tensorOpAux_comp {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (T₁ : F →L[ℝ] G) (S₁ : E →L[ℝ] F) :
    ∀ k : ℕ, tensorOpAux (T₁ ∘L S₁) k = tensorOpAux T₁ k ∘L tensorOpAux S₁ k
  | 0 => rfl
  | k + 1 => by
    change HilbertTensor.mapL (T₁ ∘L S₁) (tensorOpAux (T₁ ∘L S₁) k) =
      HilbertTensor.mapL T₁ (tensorOpAux T₁ k) ∘L HilbertTensor.mapL S₁ (tensorOpAux S₁ k)
    rw [tensorOpAux_comp T₁ S₁ k, HilbertTensor.mapL_comp]

/-- Functoriality of `tensorOp` under operator composition. -/
theorem tensorOp_comp {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (T₁ : F →L[ℝ] G) (S₁ : E →L[ℝ] F) (d : ℕ+) :
    tensorOp (T₁ ∘L S₁) d = tensorOp T₁ d ∘L tensorOp S₁ d :=
  tensorOpAux_comp T₁ S₁ d.natPred

private theorem adjoint_tensorOpAux {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] [CompleteSpace G₁]
    (S₁ : H₁ →L[ℝ] G₁) : ∀ k : ℕ, (tensorOpAux S₁ k).adjoint = tensorOpAux S₁.adjoint k
  | 0 => rfl
  | k + 1 => by
    change (HilbertTensor.mapL S₁ (tensorOpAux S₁ k)).adjoint =
      HilbertTensor.mapL S₁.adjoint (tensorOpAux S₁.adjoint k)
    rw [HilbertTensor.adjoint_mapL, adjoint_tensorOpAux S₁ k]

/-- Hilbert-space adjoint compatibility
$(S_1^{\widehat{\otimes} d})^* = (S_1^*)^{\widehat{\otimes} d}$. -/
theorem adjoint_tensorOp {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] [CompleteSpace G₁]
    (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) : (tensorOp S₁ d).adjoint = tensorOp S₁.adjoint d :=
  adjoint_tensorOpAux S₁ d.natPred

/-- The Gram operator $W = T^* T : E \to E$ of a bounded linear operator between Hilbert spaces. -/
noncomputable def gramOp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) : E →L[ℝ] E :=
  T.adjoint ∘L T

/-- Definitional formula for `gramOp`. -/
theorem gramOp_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) : gramOp T = T.adjoint ∘L T := rfl

/-- The Gram operator $T^* T$ is self-adjoint. -/
theorem isSelfAdjoint_gramOp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) : IsSelfAdjoint (gramOp T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', gramOp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- The Gram operator $T^* T$ is positive (`ContinuousLinearMap.IsPositive`). -/
theorem isPositive_gramOp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) : (gramOp T).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_gramOp T, fun x ↦ ?_⟩
  change 0 ≤ RCLike.re (inner ℝ ((T.adjoint ∘L T) x) x)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  exact real_inner_self_nonneg

/-- If $T$ is compact, its Gram operator $T^* T$ is compact. -/
theorem isCompactOperator_gramOp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {T : E →L[ℝ] F} (hT : IsCompactOperator T) : IsCompactOperator (gramOp T) :=
  hT.clm_comp T.adjoint

/-- Tensor-power compatibility for Gram operators: $W_d = S_d^* S_d = W_1^{\widehat{\otimes} d}$. -/
theorem gramOp_tensorOp {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] [CompleteSpace G₁]
    (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) : gramOp (tensorOp S₁ d) = tensorOp (gramOp S₁) d := by
  rw [gramOp_def, adjoint_tensorOp, ← tensorOp_comp, ← gramOp_def]

private theorem tendsto_prod_cofinite_zero {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hr : Tendsto r cofinite (𝓝 0)) (d : ℕ+) :
    Tendsto (fun idx : Fin d → ι ↦ ∏ k : Fin d, r (idx k)) cofinite (𝓝 0) := by
  classical
  obtain ⟨C, hC⟩ := hr.bddAbove_range_of_cofinite
  set M : ℝ := max 1 C
  have hM1 : 1 ≤ M := le_max_left 1 C
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hrM : ∀ i, r i ≤ M := fun i ↦ (hC (Set.mem_range_self i)).trans (le_max_right 1 C)
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun idx ↦
    ha.trans_le (Finset.prod_nonneg fun k _ ↦ hr0 (idx k)), fun ε hε ↦ eventually_cofinite.mpr ?_⟩
  have hpow_pos : 0 < M ^ ((d : ℕ) - 1) := pow_pos hM_pos _
  set δ : ℝ := ε / M ^ ((d : ℕ) - 1)
  have hδ : 0 < δ := div_pos hε hpow_pos
  have hS : {i : ι | δ ≤ r i}.Finite := by
    simpa only [eventually_cofinite, not_lt] using hr.eventually_lt_const hδ
  have hpi : (Set.pi Set.univ fun _ : Fin d ↦ {i : ι | δ ≤ r i}).Finite :=
    Set.Finite.pi fun _ ↦ hS
  refine hpi.subset fun idx hidx ↦ ?_
  rw [Set.mem_ofPred_eq, not_lt] at hidx
  intro k₀ _
  rw [Set.mem_ofPred_eq, div_le_iff₀ hpow_pos]
  refine hidx.trans ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ r (idx k)) (Finset.mem_univ k₀)]
  refine mul_le_mul_of_nonneg_left ?_ (hr0 (idx k₀))
  calc ∏ k ∈ Finset.univ.erase k₀, r (idx k)
      ≤ ∏ _ ∈ Finset.univ.erase k₀, M :=
        Finset.prod_le_prod₀ (fun k _ ↦ hr0 (idx k)) (fun k _ ↦ hrM (idx k))
    _ = M ^ ((d : ℕ) - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]

private theorem pairwise_inner_tensorOp_hilbertBasisTensor {ι H₁ G₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    (b : HilbertBasis ι ℝ H₁) {S₁ : H₁ →L[ℝ] G₁}
    (hS₁_orth : Pairwise fun i j ↦ ⟪S₁ (b i), S₁ (b j)⟫_ℝ = 0) (d : ℕ+) :
    Pairwise fun idx₁ idx₂ : Fin d → ι ↦
      ⟪tensorOp S₁ d (hilbertBasisTensor b d idx₁),
        tensorOp S₁ d (hilbertBasisTensor b d idx₂)⟫_ℝ = 0 := by
  intro idx₁ idx₂ hne
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
  rw [hilbertBasisTensor_apply, hilbertBasisTensor_apply, tensorOp_pureTensor, tensorOp_pureTensor,
    inner_pureTensor]
  exact Finset.prod_eq_zero (Finset.mem_univ k₀) (hS₁_orth hk₀)

/-- If $S_1 : H_1 \to G_1$ is a compact operator from a real Hilbert space $H_1$ into a real inner
product space $G_1$, then every $d$-fold completed tensor-power operator $S_d =
S_1^{\widehat{\otimes} d}$ is compact. -/
theorem isCompactOperator_tensorOp {H₁ G₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁) (d : ℕ+) :
    IsCompactOperator (tensorOp S₁ d) := by
  rcases eq_or_ne d 1 with rfl | hd1
  · exact hS₁
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, d = (k + 1).succPNat := by
      refine ⟨d.natPred - 1, ?_⟩
      have hd2 : 1 ≤ d.natPred := by
        have := d.pos
        have : (d : ℕ) ≠ 1 := fun h ↦ hd1 (PNat.eq h)
        rw [PNat.natPred]; omega
      apply PNat.eq
      change (d : ℕ) = d.natPred - 1 + 1 + 1
      have := PNat.natPred_add_one d; omega
    subst hk
    have : CompleteSpace (tensorSpace G₁ (k + 1).succPNat) :=
      completeSpace_tensorSpaceAux_succ G₁ k
    obtain ⟨s, b, -, hS₁_orth⟩ := hS₁.exists_hilbertBasis_pairwise_inner_eq_zero
    let bT := hilbertBasisTensor b (k + 1).succPNat
    have hT_orth := pairwise_inner_tensorOp_hilbertBasisTensor b hS₁_orth (k + 1).succPNat
    have hnorm : (fun idx : Fin (k + 1).succPNat → s ↦
        ‖tensorOp S₁ (k + 1).succPNat (bT idx)‖) =
        fun idx ↦ ∏ j, ‖S₁ (b (idx j))‖ := by
      ext idx
      change ‖tensorOp S₁ (k + 1).succPNat (hilbertBasisTensor b (k + 1).succPNat idx)‖ = _
      rw [hilbertBasisTensor_apply, tensorOp_pureTensor, norm_pureTensor]
    have hnull : Tendsto (fun idx ↦ ‖tensorOp S₁ (k + 1).succPNat (bT idx)‖) cofinite (𝓝 0) := by
      rw [hnorm]
      exact tendsto_prod_cofinite_zero (fun _ ↦ norm_nonneg _)
        (b.orthonormal.tendsto_norm_apply_cofinite hS₁) (k + 1).succPNat
    have hlim_real : Tendsto (fun n ↦ ((tensorOp S₁ (k + 1).succPNat).singularValue n : ℝ))
        atTop (𝓝 0) := by
      simp_rw [bT.singularValue_eq_decreasingRearrangement hT_orth]
      exact TauCeti.tendsto_decreasingRearrangement hnull
    exact ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue
      (NNReal.tendsto_coe.mp hlim_real)

end TensorOpAndGram

/-! ### Univariate and $d$-fold ordered eigenvalues / squared singular values -/

section Eigenvalues

variable {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]

/-- The $j$-th univariate squared singular value $\lambda_j = a_{j-1}(S_1)^2$ for $j \in
\mathbb{N}_+$. -/
noncomputable def univariateEigenvalue (S₁ : H₁ →L[ℝ] G₁) (j : ℕ+) : ℝ :=
  (S₁.singularValue j.natPred : ℝ) ^ 2

/-- Definitional formula for `univariateEigenvalue`. -/
theorem univariateEigenvalue_def (S₁ : H₁ →L[ℝ] G₁) (j : ℕ+) :
    univariateEigenvalue S₁ j = (S₁.singularValue j.natPred : ℝ) ^ 2 := rfl

/-- Product eigenvalue $\lambda_{d, \mathbf{j}} = \prod_{k=1}^d \lambda_{j_k}$ indexed by
$\mathbf{j} \in \mathbb{N}_+^d$. -/
noncomputable def tensorProductEigenvalue (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) (bsj : Fin d → ℕ+) : ℝ :=
  ∏ k : Fin d, univariateEigenvalue S₁ (bsj k)

/-- Definitional formula for `tensorProductEigenvalue`. -/
theorem tensorProductEigenvalue_def (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) (bsj : Fin d → ℕ+) :
    tensorProductEigenvalue S₁ d bsj = ∏ k : Fin d, univariateEigenvalue S₁ (bsj k) := rfl

/-- The $j$-th ordered squared singular value $\lambda_{d, j} = a_{j-1}(S_d)^2$ of the $d$-fold
tensor operator $S_d = S_1^{\widehat{\otimes} d}$. -/
noncomputable def tensorEigenvalue (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) (j : ℕ+) : ℝ :=
  ((tensorOp S₁ d).singularValue j.natPred : ℝ) ^ 2

/-- Definitional formula for `tensorEigenvalue`. -/
theorem tensorEigenvalue_def (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) (j : ℕ+) :
    tensorEigenvalue S₁ d j = ((tensorOp S₁ d).singularValue j.natPred : ℝ) ^ 2 := rfl

/-- Every univariate squared singular value $\lambda_j$ is nonnegative. -/
theorem univariateEigenvalue_nonneg (S₁ : H₁ →L[ℝ] G₁) (j : ℕ+) :
    0 ≤ univariateEigenvalue S₁ j :=
  sq_nonneg _

/-- Every tensor-product eigenvalue $\lambda_{d, \mathbf{j}}$ is nonnegative. -/
theorem tensorProductEigenvalue_nonneg (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) (bsj : Fin d → ℕ+) :
    0 ≤ tensorProductEigenvalue S₁ d bsj :=
  Finset.prod_nonneg fun k _ ↦ univariateEigenvalue_nonneg S₁ (bsj k)

/-- The sequence $j \mapsto \lambda_j$ is non-increasing (`Antitone`). -/
theorem antitone_univariateEigenvalue (S₁ : H₁ →L[ℝ] G₁) :
    Antitone (univariateEigenvalue S₁) := by
  intro i j hij
  exact pow_le_pow_left₀ (NNReal.coe_nonneg _)
    (NNReal.coe_le_coe.mpr (S₁.antitone_singularValue (PNat.natPred_monotone hij))) 2

/-- The top univariate squared singular value is $\lambda_1 = \|S_1\|^2$. -/
theorem univariateEigenvalue_one (S₁ : H₁ →L[ℝ] G₁) :
    univariateEigenvalue S₁ 1 = ‖S₁‖ ^ 2 := by
  rw [univariateEigenvalue_def, show (1 : ℕ+).natPred = 0 from rfl,
    ContinuousLinearMap.singularValue_zero, coe_nnNorm]

/-- Scalar homogeneity $\lambda_j(c S_1) = c^2 \lambda_j(S_1)$. -/
theorem univariateEigenvalue_smul (c : ℝ) (S₁ : H₁ →L[ℝ] G₁) (j : ℕ+) :
    univariateEigenvalue (c • S₁) j = c ^ 2 * univariateEigenvalue S₁ j := by
  rw [univariateEigenvalue_def, ContinuousLinearMap.singularValue_smul, NNReal.coe_mul,
    coe_nnNorm, Real.norm_eq_abs, mul_pow, sq_abs, ← univariateEigenvalue_def]

/-- For a compact operator $S_1$, $\lim_{j \to \infty} \lambda_j = 0$. -/
theorem tendsto_univariateEigenvalue_atTop_zero {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁) :
    Tendsto (univariateEigenvalue S₁) atTop (𝓝 0) := by
  have hpred : Tendsto PNat.natPred atTop atTop := OrderIso.pnatIsoNat.tendsto_atTop
  have hsq : Tendsto (fun n : ℕ ↦ (S₁.singularValue n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (S₁.singularValue n : ℝ)) atTop (𝓝 0) :=
      NNReal.tendsto_coe.mpr hS₁.tendsto_singularValue
    simpa only [zero_pow two_ne_zero] using h0.pow 2
  exact hsq.comp hpred

/-- Every $d$-fold squared singular value $\lambda_{d, j}$ is nonnegative. -/
theorem tensorEigenvalue_nonneg (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) (j : ℕ+) :
    0 ≤ tensorEigenvalue S₁ d j :=
  sq_nonneg _

/-- The sequence $j \mapsto \lambda_{d, j}$ is non-increasing (`Antitone`). -/
theorem antitone_tensorEigenvalue (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) :
    Antitone (tensorEigenvalue S₁ d) := by
  intro i j hij
  exact pow_le_pow_left₀ (NNReal.coe_nonneg _)
    (NNReal.coe_le_coe.mpr ((tensorOp S₁ d).antitone_singularValue (PNat.natPred_monotone hij))) 2

/-- In dimension $d = 1$, $\lambda_{1, j} = \lambda_j$. -/
theorem tensorEigenvalue_one_dim (S₁ : H₁ →L[ℝ] G₁) (j : ℕ+) :
    tensorEigenvalue S₁ 1 j = univariateEigenvalue S₁ j := rfl

/-- On an infinite-dimensional real Hilbert space $H_1$, every univariate squared singular value
$\lambda_j$ of a compact operator $S_1 : H_1 \to G_1$ is an eigenvalue of the Gram operator
$W_1 = S_1^* S_1$. -/
theorem hasEigenvalue_gramOp_univariateEigenvalue [CompleteSpace H₁] [CompleteSpace G₁]
    {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁) (hinf : ¬ FiniteDimensional ℝ H₁) (j : ℕ+) :
    Module.End.HasEigenvalue (gramOp S₁ : Module.End ℝ H₁) (univariateEigenvalue S₁ j) := by
  have hW_cpt : IsCompactOperator (gramOp S₁) := isCompactOperator_gramOp hS₁
  have hW_symm : ((gramOp S₁ : H₁ →L[ℝ] H₁) : H₁ →ₗ[ℝ] H₁).IsSymmetric :=
    (isPositive_gramOp S₁).isSymmetric
  obtain ⟨s, b, nu, hb, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hW_cpt hW_symm
  have h_apply (i : s) : gramOp S₁ (b i) = nu i • b i := by
    rw [hb]; exact Module.End.mem_eigenspace_iff.mp (hev i).1
  have h_nu (i : s) : nu i = ‖S₁ (b i)‖ ^ 2 := by
    have h1 : inner ℝ (b i) (gramOp S₁ (b i)) = nu i := by
      rw [h_apply i, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    have h2 : inner ℝ (b i) (gramOp S₁ (b i)) = ‖S₁ (b i)‖ ^ 2 := by
      rw [gramOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    exact h1.symm.trans h2
  have h_orth : Pairwise fun i₁ i₂ : s ↦ ⟪S₁ (b i₁), S₁ (b i₂)⟫_ℝ = 0 := fun i₁ i₂ hne ↦ by
    calc ⟪S₁ (b i₁), S₁ (b i₂)⟫_ℝ = ⟪b i₁, gramOp S₁ (b i₂)⟫_ℝ := by
          rw [gramOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      _ = 0 := by rw [h_apply i₂, real_inner_smul_right, b.orthonormal.inner_eq_zero hne, mul_zero]
  have hnull : Tendsto (fun i : s ↦ ‖S₁ (b i)‖) cofinite (𝓝 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite hS₁
  have h_sv := b.singularValue_eq_decreasingRearrangement h_orth j.natPred
  rcases eq_or_lt_of_le (univariateEigenvalue_nonneg S₁ j) with h0 | hpos
  · rw [← h0, Module.End.hasEigenvalue_iff]
    intro hbot
    have hker : LinearMap.ker (gramOp S₁ : H₁ →ₗ[ℝ] H₁) = ⊥ := by
      rwa [← Module.End.eigenspace_zero]
    have hinj : Function.Injective (gramOp S₁) := LinearMap.ker_eq_bot.mp hker
    have hnu_pos : ∀ i : s, 0 < ‖S₁ (b i)‖ := fun i ↦ by
      refine norm_pos_iff.mpr fun hS0 ↦ (hev i).2 ?_
      apply hinj
      rw [map_zero, ← hb, gramOp_def, ContinuousLinearMap.comp_apply, hS0, map_zero]
    have hinf_univ : (Set.univ : Set s).Infinite := by
      rw [Set.infinite_univ_iff]
      refine not_finite_iff_infinite.mp fun hfin ↦ hinf ?_
      let _ : Fintype s := Fintype.ofFinite s
      exact b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
    have hlt_sv : 0 < (S₁.singularValue j.natPred : ℝ) := by
      rw [h_sv]
      obtain ⟨t, -, ht⟩ := hinf_univ.exists_subset_card_eq (j.natPred + 1)
      have hne : t.Nonempty := Finset.card_pos.mp (by omega)
      have hmin_pos : 0 < t.inf' hne (fun i ↦ ‖S₁ (b i)‖) :=
        (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hnu_pos i
      exact hmin_pos.trans_le (TauCeti.le_decreasingRearrangement hnull.bddAbove_range_of_cofinite
        ht fun i hi ↦ Finset.inf'_le _ hi)
    have : 0 < univariateEigenvalue S₁ j := sq_pos_of_pos hlt_sv
    linarith
  · have hlt_sv : 0 < (S₁.singularValue j.natPred : ℝ) := by
      by_contra! hle
      have h0 : (S₁.singularValue j.natPred : ℝ) = 0 := le_antisymm hle (NNReal.coe_nonneg _)
      rw [univariateEigenvalue_def, h0] at hpos; norm_num at hpos
    rw [h_sv] at hlt_sv
    obtain ⟨i, hi⟩ := TauCeti.exists_eq_decreasingRearrangement hnull hlt_sv
    rw [← h_sv] at hi
    have hnu_eq : nu i = univariateEigenvalue S₁ j := by
      rw [h_nu i, hi, univariateEigenvalue_def]
    rw [← hnu_eq]
    exact Module.End.hasEigenvalue_of_hasEigenvector (hev i)

private theorem decreasingRearrangement_sq {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hr : BddAbove (Set.range r)) (n : ℕ) :
    TauCeti.decreasingRearrangement (fun i ↦ (r i) ^ 2) n =
      (TauCeti.decreasingRearrangement r n) ^ 2 := by
  have hr2 : BddAbove (Set.range fun i ↦ (r i) ^ 2) := by
    obtain ⟨M, hM⟩ := hr
    refine ⟨(max 0 M) ^ 2, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact pow_le_pow_left₀ (hr0 i) ((hM (Set.mem_range_self i)).trans (le_max_right 0 M)) 2
  have h1 : 0 ≤ TauCeti.decreasingRearrangement (fun i ↦ (r i) ^ 2) n :=
    TauCeti.decreasingRearrangement_nonneg n
  have h2 : 0 ≤ (TauCeti.decreasingRearrangement r n) ^ 2 := sq_nonneg _
  have key (a : ℝ) (ha : 0 ≤ a) :
      a < TauCeti.decreasingRearrangement (fun i ↦ (r i) ^ 2) n ↔
        a < (TauCeti.decreasingRearrangement r n) ^ 2 := by
    rw [TauCeti.lt_decreasingRearrangement_iff hr2 ha n]
    have hsq_iff : a < (TauCeti.decreasingRearrangement r n) ^ 2 ↔
        Real.sqrt a < TauCeti.decreasingRearrangement r n := by
      constructor
      · intro h
        by_contra! hle
        have := pow_le_pow_left₀ (TauCeti.decreasingRearrangement_nonneg n) hle 2
        rw [Real.sq_sqrt ha] at this
        linarith
      · intro h
        calc a = (Real.sqrt a) ^ 2 := (Real.sq_sqrt ha).symm
          _ < (TauCeti.decreasingRearrangement r n) ^ 2 :=
            pow_lt_pow_left₀ h (Real.sqrt_nonneg a) two_ne_zero
    rw [hsq_iff, TauCeti.lt_decreasingRearrangement_iff hr (Real.sqrt_nonneg a) n]
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
    constructor
    · intro h
      by_contra! hle
      have := pow_le_pow_left₀ (hr0 i) hle 2
      rw [Real.sq_sqrt ha] at this
      linarith
    · intro h
      calc a = (Real.sqrt a) ^ 2 := (Real.sq_sqrt ha).symm
        _ < (r i) ^ 2 := pow_lt_pow_left₀ h (Real.sqrt_nonneg a) two_ne_zero
  rcases lt_trichotomy (TauCeti.decreasingRearrangement (fun i ↦ (r i) ^ 2) n)
    ((TauCeti.decreasingRearrangement r n) ^ 2) with h | h | h
  · exact absurd ((key _ h1).mpr h) (lt_irrefl _)
  · exact h
  · exact absurd ((key _ h2).mp h) (lt_irrefl _)

private theorem lt_decreasingRearrangement_iff_encard {γ : Type*} {r : γ → ℝ}
    (hr : BddAbove (Set.range r)) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    a < TauCeti.decreasingRearrangement r n ↔ ((n + 1 : ℕ) : ℕ∞) ≤ {z | a < r z}.encard := by
  rw [TauCeti.lt_decreasingRearrangement_iff hr ha n]
  constructor
  · rintro ⟨s, hs, hsa⟩
    have hsub : (s : Set γ) ⊆ {z | a < r z} := fun z hz ↦ hsa z hz
    calc ((n + 1 : ℕ) : ℕ∞) = (s.card : ℕ∞) := by rw [hs]
      _ = (s : Set γ).encard := (Set.encard_coe_eq_coe_finsetCard s).symm
      _ ≤ {z | a < r z}.encard := Set.encard_le_encard hsub
  · intro hle
    rcases ({z | a < r z}).finite_or_infinite with hfin | hinf
    · rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_le] at hle
      obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq hle
      exact ⟨s, hcard, fun z hz ↦ hfin.mem_toFinset.mp (hsub hz)⟩
    · obtain ⟨s, hsub, hcard⟩ := hinf.exists_subset_card_eq (n + 1)
      exact ⟨s, hcard, fun z hz ↦ hsub hz⟩

private theorem decreasingRearrangement_eq_of_encard_superlevel_eq {α β : Type*}
    {f : α → ℝ} {g : β → ℝ} (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g))
    (henc : ∀ a > 0, {x | a < f x}.encard = {y | a < g y}.encard) (n : ℕ) :
    TauCeti.decreasingRearrangement f n = TauCeti.decreasingRearrangement g n := by
  have key (a : ℝ) (ha : 0 < a) :
      a < TauCeti.decreasingRearrangement f n ↔ a < TauCeti.decreasingRearrangement g n := by
    rw [lt_decreasingRearrangement_iff_encard hf ha.le n,
      lt_decreasingRearrangement_iff_encard hg ha.le n, henc a ha]
  have hf0 : 0 ≤ TauCeti.decreasingRearrangement f n := TauCeti.decreasingRearrangement_nonneg n
  have hg0 : 0 ≤ TauCeti.decreasingRearrangement g n := TauCeti.decreasingRearrangement_nonneg n
  rcases lt_trichotomy (TauCeti.decreasingRearrangement f n)
    (TauCeti.decreasingRearrangement g n) with h | h | h
  · obtain ⟨c, hc1, hc2⟩ := exists_between h
    exact absurd ((key c (hf0.trans_lt hc1)).mpr hc2) (not_lt_of_gt hc1)
  · exact h
  · obtain ⟨c, hc1, hc2⟩ := exists_between h
    exact absurd ((key c (hg0.trans_lt hc1)).mp hc2) (not_lt_of_gt hc1)

private theorem tendsto_univariateEigenvalue_cofinite_zero {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) : Tendsto (univariateEigenvalue S₁) cofinite (𝓝 0) := by
  have hcof : (cofinite : Filter ℕ+) = atTop := by
    ext s
    rw [mem_cofinite, mem_atTop_sets]
    constructor
    · intro hfin
      by_cases hne : sᶜ.Nonempty
      · refine ⟨hfin.bddAbove.choose + 1, fun b hb ↦ ?_⟩
        by_contra hbs
        have hle : b ≤ hfin.bddAbove.choose := hfin.bddAbove.choose_spec hbs
        exact (PNat.lt_add_one_iff.mpr hle).not_ge hb
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
        exact ⟨1, fun b _ ↦ by simp [hne]⟩
    · rintro ⟨N, hN⟩
      refine ((Set.finite_le_nat (N : ℕ)).preimage PNat.coe_injective.injOn).subset fun j hj ↦ ?_
      change (j : ℕ) ≤ (N : ℕ)
      by_contra! hgt
      exact hj (hN j (le_of_lt hgt))
  rw [hcof]
  exact tendsto_univariateEigenvalue_atTop_zero hS₁

/-- For a compact operator $S_1 : H_1 \to G_1$ and any positive threshold $\tau > 0$, only finitely
many multi-indices $\mathbf{j} \in \mathbb{N}_+^d$ satisfy
$\lambda_{d, \mathbf{j}} = \prod_{k=1}^d \lambda_{j_k} > \tau$. -/
theorem finite_superlevel_tensorProductEigenvalue {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (d : ℕ+) {τ : ℝ} (hτ : 0 < τ) :
    {bsj : Fin d → ℕ+ | τ < tensorProductEigenvalue S₁ d bsj}.Finite := by
  have hprod := tendsto_prod_cofinite_zero (univariateEigenvalue_nonneg S₁)
    (tendsto_univariateEigenvalue_cofinite_zero hS₁) d
  simpa only [eventually_cofinite, not_le, tensorProductEigenvalue_def] using
    hprod.eventually_le_const hτ

private theorem exists_equiv_superlevel_of_encard_eq {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Tendsto f cofinite (𝓝 0)) (hg : Tendsto g cofinite (𝓝 0))
    (henc : ∀ a > 0, {x | a < f x}.encard = {y | a < g y}.encard) {τ : ℝ} (hτ : 0 < τ) :
    ∃ e : {x : α // τ < f x} ≃ {y : β // τ < g y}, ∀ x, g (e x).1 = f x.1 := by
  classical
  have hfinA : {x : α | τ < f x}.Finite := by
    simpa only [eventually_cofinite, not_le] using hf.eventually_le_const hτ
  have hfinB : {y : β | τ < g y}.Finite := by
    simpa only [eventually_cofinite, not_le] using hg.eventually_le_const hτ
  let vals : Finset ℝ := hfinA.toFinset.image f ∪ hfinB.toFinset.image g
  have hvals_gt : ∀ v ∈ vals, τ < v := fun v hv ↦ by
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv; exact hfinA.mem_toFinset.mp hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv; exact hfinB.mem_toFinset.mp hy
  have hgapA_gen : ∀ {c v : ℝ}, τ < c → c < v → (∀ w ∈ vals, w < v → w ≤ 2 * c - v) →
      {x : α | τ < f x ∧ f x = v} = {x : α | c < f x} \ {x : α | v < f x} := by
    intro c v hc_gt hc_lt hmax
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
    refine ⟨fun ⟨_, hfx⟩ ↦ ?_, fun ⟨hcx, hvx⟩ ↦ ⟨hc_gt.trans hcx, hvx.eq_of_not_lt fun hlt ↦ ?_⟩⟩
    · rw [hfx]; exact ⟨hc_lt, le_rfl⟩
    · have := hmax (f x) (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (hfinA.mem_toFinset.mpr (hc_gt.trans hcx)))) hlt
      linarith
  have hgapB_gen : ∀ {c v : ℝ}, τ < c → c < v → (∀ w ∈ vals, w < v → w ≤ 2 * c - v) →
      {y : β | τ < g y ∧ g y = v} = {y : β | c < g y} \ {y : β | v < g y} := by
    intro c v hc_gt hc_lt hmax
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
    refine ⟨fun ⟨_, hgy⟩ ↦ ?_, fun ⟨hcy, hvy⟩ ↦ ⟨hc_gt.trans hcy, hvy.eq_of_not_lt fun hlt ↦ ?_⟩⟩
    · rw [hgy]; exact ⟨hc_lt, le_rfl⟩
    · have := hmax (g y) (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hfinB.mem_toFinset.mpr (hc_gt.trans hcy)))) hlt
      linarith
  have hexact : ∀ v : vals, ∃ ev : {x : α // τ < f x ∧ f x = v.1} ≃
      {y : β // τ < g y ∧ g y = v.1}, True := fun ⟨v, hv⟩ ↦ by
    let below : Finset ℝ := insert τ (vals.filter (· < v))
    have hne : below.Nonempty := ⟨τ, Finset.mem_insert_self _ _⟩
    have hmax_lt : below.max' hne < v := (Finset.max'_lt_iff _ _).mpr fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hvals_gt v hv
      · exact (Finset.mem_filter.mp hz).2
    let c : ℝ := (below.max' hne + v) / 2
    have hτ_le : τ ≤ below.max' hne := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hc_gt : τ < c := by dsimp only [c]; linarith
    have hc_lt : c < v := by dsimp only [c]; linarith
    have hmax : ∀ w ∈ vals, w < v → w ≤ 2 * c - v := fun w hw hlt ↦ by
      have hwb : w ≤ below.max' hne :=
        Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hw, hlt⟩))
      dsimp only [c]; linarith
    have henc_eq : {x : α | τ < f x ∧ f x = v}.encard = {y : β | τ < g y ∧ g y = v}.encard := by
      rw [hgapA_gen hc_gt hc_lt hmax, hgapB_gen hc_gt hc_lt hmax,
        Set.encard_sdiff (fun _ hx ↦ hc_lt.trans hx)
          (hfinA.subset fun _ hx ↦ (hc_gt.trans hc_lt).trans hx),
        Set.encard_sdiff (fun _ hy ↦ hc_lt.trans hy)
          (hfinB.subset fun _ hy ↦ (hc_gt.trans hc_lt).trans hy),
        henc c (hτ.trans hc_gt), henc v (hτ.trans (hvals_gt v hv))]
    let hfin_fA : {x : α | τ < f x ∧ f x = v}.Finite := hfinA.subset fun _ hx ↦ hx.1
    let hfin_fB : {y : β | τ < g y ∧ g y = v}.Finite := hfinB.subset fun _ hy ↦ hy.1
    let _ : Fintype {x : α // τ < f x ∧ f x = v} := hfin_fA.fintype
    let _ : Fintype {y : β // τ < g y ∧ g y = v} := hfin_fB.fintype
    have hcard : Fintype.card {x : α // τ < f x ∧ f x = v} =
        Fintype.card {y : β // τ < g y ∧ g y = v} :=
      Nat.cast_injective
        ((Set.coe_fintypeCard _).trans (henc_eq.trans (Set.coe_fintypeCard _).symm))
    exact ⟨Fintype.equivOfCardEq hcard, trivial⟩
  choose ev _ using hexact
  have hmemA (x : {x : α // τ < f x}) : f x.1 ∈ vals :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hfinA.mem_toFinset.mpr x.2))
  have hmemB (y : {y : β // τ < g y}) : g y.1 ∈ vals :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hfinB.mem_toFinset.mpr y.2))
  let fibA : {x : α // τ < f x} ≃ Σ v : vals, {x : α // τ < f x ∧ f x = v.1} :=
    { toFun := fun x ↦ ⟨⟨f x.1, hmemA x⟩, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨v, hv⟩, ⟨x, hx, hfx⟩⟩
        change (⟨⟨f x, hmemA ⟨x, hx⟩⟩, ⟨x, hx, rfl⟩⟩ :
          Σ v : vals, {x : α // τ < f x ∧ f x = v.1}) = ⟨⟨v, hv⟩, ⟨x, hx, hfx⟩⟩
        change f x = v at hfx; subst hfx; rfl }
  let fibB : {y : β // τ < g y} ≃ Σ v : vals, {y : β // τ < g y ∧ g y = v.1} :=
    { toFun := fun y ↦ ⟨⟨g y.1, hmemB y⟩, ⟨y.1, y.2, rfl⟩⟩
      invFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨v, hv⟩, ⟨y, hy, hgy⟩⟩
        change (⟨⟨g y, hmemB ⟨y, hy⟩⟩, ⟨y, hy, rfl⟩⟩ :
          Σ v : vals, {y : β // τ < g y ∧ g y = v.1}) = ⟨⟨v, hv⟩, ⟨y, hy, hgy⟩⟩
        change g y = v at hgy; subst hgy; rfl }
  refine ⟨fibA.trans ((Equiv.sigmaCongrRight ev).trans fibB.symm), fun x ↦ ?_⟩
  exact (ev ⟨f x.1, hmemA x⟩ ⟨x.1, x.2, rfl⟩).2.2

private theorem exists_equiv_fin_prod_superlevel {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hf : Tendsto f cofinite (𝓝 0)) (hg : Tendsto g cofinite (𝓝 0))
    (henc : ∀ a > 0, {x | a < f x}.encard = {y | a < g y}.encard) :
    ∀ (k : ℕ) {τ : ℝ}, 0 < τ →
      ∃ e : {idx : Fin k → α // τ < ∏ j : Fin k, f (idx j)} ≃
          {bsj : Fin k → β // τ < ∏ j : Fin k, g (bsj j)},
        ∀ idx, (∏ j : Fin k, g ((e idx).1 j)) = ∏ j : Fin k, f (idx.1 j)
  | 0, τ, _ => by
    by_cases hτ1 : τ < 1
    · exact ⟨⟨fun _ ↦ ⟨Fin.elim0, by simp [hτ1]⟩, fun _ ↦ ⟨Fin.elim0, by simp [hτ1]⟩,
        fun _ ↦ Subtype.ext (Subsingleton.elim _ _), fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩,
        fun _ ↦ by simp⟩
    · exact ⟨⟨fun ⟨_, h⟩ ↦ absurd (by simpa using h) hτ1,
        fun ⟨_, h⟩ ↦ absurd (by simpa using h) hτ1,
        fun ⟨_, h⟩ ↦ absurd (by simpa using h) hτ1,
        fun ⟨_, h⟩ ↦ absurd (by simpa using h) hτ1⟩,
        fun ⟨_, h⟩ ↦ absurd (by simpa using h) hτ1⟩
  | k + 1, τ, hτ => by
    obtain ⟨CA, hCA⟩ := hf.bddAbove_range_of_cofinite
    obtain ⟨CB, hCB⟩ := hg.bddAbove_range_of_cofinite
    set M : ℝ := max 1 (max CA CB)
    have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    have hfM (x : α) : f x ≤ M :=
      (hCA (Set.mem_range_self x)).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hgM (y : β) : g y ≤ M :=
      (hCB (Set.mem_range_self y)).trans ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨e₁, he₁⟩ := exists_equiv_superlevel_of_encard_eq hf hg henc
      (div_pos hτ (pow_pos hM_pos k))
    obtain ⟨e_tl, he_tl⟩ := exists_equiv_fin_prod_superlevel hf0 hg0 hf hg henc k
      (div_pos hτ hM_pos)
    have hf_hd (idx : Fin (k + 1) → α) (hgt : τ < ∏ j : Fin (k + 1), f (idx j)) :
        τ / M ^ k < f (idx 0) := by
      rw [Fin.prod_univ_succ] at hgt
      rw [div_lt_iff₀ (pow_pos hM_pos k)]
      refine hgt.trans_le (mul_le_mul_of_nonneg_left ?_ (hf0 _))
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ hf0 _) (fun _ _ ↦ hfM _)).trans_eq (by simp)
    have hf_tl (idx : Fin (k + 1) → α) (hgt : τ < ∏ j : Fin (k + 1), f (idx j)) :
        τ / M < ∏ j : Fin k, f (Fin.tail idx j) := by
      rw [Fin.prod_univ_succ] at hgt
      rw [div_lt_iff₀' hM_pos]
      exact hgt.trans_le (mul_le_mul_of_nonneg_right (hfM _) (Finset.prod_nonneg fun _ _ ↦ hf0 _))
    have hg_hd (bsj : Fin (k + 1) → β) (hgt : τ < ∏ j : Fin (k + 1), g (bsj j)) :
        τ / M ^ k < g (bsj 0) := by
      rw [Fin.prod_univ_succ] at hgt
      rw [div_lt_iff₀ (pow_pos hM_pos k)]
      refine hgt.trans_le (mul_le_mul_of_nonneg_left ?_ (hg0 _))
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ hg0 _) (fun _ _ ↦ hgM _)).trans_eq (by simp)
    have hg_tl (bsj : Fin (k + 1) → β) (hgt : τ < ∏ j : Fin (k + 1), g (bsj j)) :
        τ / M < ∏ j : Fin k, g (Fin.tail bsj j) := by
      rw [Fin.prod_univ_succ] at hgt
      rw [div_lt_iff₀' hM_pos]
      exact hgt.trans_le (mul_le_mul_of_nonneg_right (hgM _) (Finset.prod_nonneg fun _ _ ↦ hg0 _))
    let toF : {idx : Fin (k + 1) → α // τ < ∏ j : Fin (k + 1), f (idx j)} →
        {bsj : Fin (k + 1) → β // τ < ∏ j : Fin (k + 1), g (bsj j)} := fun ⟨idx, hgt⟩ ↦
      ⟨Fin.cons (e₁ ⟨idx 0, hf_hd idx hgt⟩).1 (e_tl ⟨Fin.tail idx, hf_tl idx hgt⟩).1,
        by
          rw [Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [he₁ ⟨idx 0, hf_hd idx hgt⟩, he_tl ⟨Fin.tail idx, hf_tl idx hgt⟩]
          simpa only [Fin.prod_univ_succ, Fin.tail] using hgt⟩
    let invF : {bsj : Fin (k + 1) → β // τ < ∏ j : Fin (k + 1), g (bsj j)} →
        {idx : Fin (k + 1) → α // τ < ∏ j : Fin (k + 1), f (idx j)} := fun ⟨bsj, hgt⟩ ↦
      ⟨Fin.cons (e₁.symm ⟨bsj 0, hg_hd bsj hgt⟩).1
          (e_tl.symm ⟨Fin.tail bsj, hg_tl bsj hgt⟩).1,
        by
          rw [Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          have h1 := he₁ (e₁.symm ⟨bsj 0, hg_hd bsj hgt⟩)
          have h2 := he_tl (e_tl.symm ⟨Fin.tail bsj, hg_tl bsj hgt⟩)
          rw [e₁.apply_symm_apply] at h1
          rw [e_tl.apply_symm_apply] at h2
          rw [← h1, ← h2]
          simpa only [Fin.prod_univ_succ, Fin.tail] using hgt⟩
    refine ⟨⟨toF, invF, fun ⟨idx, hgt⟩ ↦ Subtype.ext ?_, fun ⟨bsj, hgt⟩ ↦ Subtype.ext ?_⟩,
      fun ⟨idx, hgt⟩ ↦ ?_⟩
    · set b0 := toF ⟨idx, hgt⟩
      have hs0 : (⟨b0.1 0, hg_hd b0.1 b0.2⟩ : {y : β // τ / M ^ k < g y}) =
          e₁ ⟨idx 0, hf_hd idx hgt⟩ := Subtype.ext rfl
      have hst : (⟨Fin.tail b0.1, hg_tl b0.1 b0.2⟩ :
          {bsj : Fin k → β // τ / M < ∏ j : Fin k, g (bsj j)}) =
          e_tl ⟨Fin.tail idx, hf_tl idx hgt⟩ := Subtype.ext (by ext; rfl)
      have h0 : (e₁.symm ⟨b0.1 0, hg_hd b0.1 b0.2⟩).1 = idx 0 := by
        rw [hs0, e₁.symm_apply_apply]
      have ht : (e_tl.symm ⟨Fin.tail b0.1, hg_tl b0.1 b0.2⟩).1 = Fin.tail idx := by
        rw [hst, e_tl.symm_apply_apply]
      change Fin.cons (e₁.symm ⟨b0.1 0, hg_hd b0.1 b0.2⟩).1
        (e_tl.symm ⟨Fin.tail b0.1, hg_tl b0.1 b0.2⟩).1 = idx
      rw [h0, ht, Fin.cons_self_tail]
    · set a0 := invF ⟨bsj, hgt⟩
      have hs0 : (⟨a0.1 0, hf_hd a0.1 a0.2⟩ : {x : α // τ / M ^ k < f x}) =
          e₁.symm ⟨bsj 0, hg_hd bsj hgt⟩ := Subtype.ext rfl
      have hst : (⟨Fin.tail a0.1, hf_tl a0.1 a0.2⟩ :
          {idx : Fin k → α // τ / M < ∏ j : Fin k, f (idx j)}) =
          e_tl.symm ⟨Fin.tail bsj, hg_tl bsj hgt⟩ := Subtype.ext (by ext; rfl)
      have h0 : (e₁ ⟨a0.1 0, hf_hd a0.1 a0.2⟩).1 = bsj 0 := by
        rw [hs0, e₁.apply_symm_apply]
      have ht : (e_tl ⟨Fin.tail a0.1, hf_tl a0.1 a0.2⟩).1 = Fin.tail bsj := by
        rw [hst, e_tl.apply_symm_apply]
      change Fin.cons (e₁ ⟨a0.1 0, hf_hd a0.1 a0.2⟩).1
        (e_tl ⟨Fin.tail a0.1, hf_tl a0.1 a0.2⟩).1 = bsj
      rw [h0, ht, Fin.cons_self_tail]
    · change (∏ j : Fin (k + 1), g ((toF ⟨idx, hgt⟩).1 j)) = ∏ j : Fin (k + 1), f (idx j)
      have hb0 : (toF ⟨idx, hgt⟩).1 0 = (e₁ ⟨idx 0, hf_hd idx hgt⟩).1 := rfl
      have hbs : ∀ j : Fin k, (toF ⟨idx, hgt⟩).1 j.succ =
          (e_tl ⟨Fin.tail idx, hf_tl idx hgt⟩).1 j := fun _ ↦ rfl
      rw [Fin.prod_univ_succ, hb0]; simp_rw [hbs]
      rw [he₁, he_tl, Fin.prod_univ_succ]; rfl

/-- For a compact operator $S_1 : H_1 \to G_1$ on a real Hilbert space $H_1$, the $d$-fold ordered
squared singular values $\lambda_{d, j}$ equal the non-increasing rearrangement of the product
family $\mathbf{j} \mapsto \prod_{k=1}^d \lambda_{j_k}$. -/
theorem tensorEigenvalue_eq_decreasingRearrangement [CompleteSpace H₁] {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (d : ℕ+) (j : ℕ+) :
    tensorEigenvalue S₁ d j =
      TauCeti.decreasingRearrangement (tensorProductEigenvalue S₁ d) j.natPred := by
  obtain ⟨s, b, -, hS₁_orth⟩ := hS₁.exists_hilbertBasis_pairwise_inner_eq_zero
  let bT := hilbertBasisTensor b d
  have hT_orth := pairwise_inner_tensorOp_hilbertBasisTensor b hS₁_orth d
  have hnull₁ : Tendsto (fun i : s ↦ ‖S₁ (b i)‖) cofinite (𝓝 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite hS₁
  have hnull_sq₁ : Tendsto (fun i : s ↦ ‖S₁ (b i)‖ ^ 2) cofinite (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using hnull₁.pow 2
  have hnull_T : Tendsto (fun idx : Fin d → s ↦ ‖tensorOp S₁ d (bT idx)‖) cofinite (𝓝 0) := by
    have h_eq : (fun idx : Fin d → s ↦ ‖tensorOp S₁ d (bT idx)‖) =
        fun idx ↦ ∏ k : Fin d, ‖S₁ (b (idx k))‖ := by
      ext idx
      change ‖tensorOp S₁ d (hilbertBasisTensor b d idx)‖ = _
      rw [hilbertBasisTensor_apply, tensorOp_pureTensor, norm_pureTensor]
    rw [h_eq]
    exact tendsto_prod_cofinite_zero (fun _ ↦ norm_nonneg _) hnull₁ d
  rw [tensorEigenvalue_def, bT.singularValue_eq_decreasingRearrangement hT_orth j.natPred,
    ← decreasingRearrangement_sq (fun _ ↦ norm_nonneg _) hnull_T.bddAbove_range_of_cofinite]
  have h_sq_eq : (fun idx : Fin d → s ↦ ‖tensorOp S₁ d (bT idx)‖ ^ 2) =
      fun idx : Fin d → s ↦ ∏ k : Fin d, ‖S₁ (b (idx k))‖ ^ 2 := by
    ext idx
    change ‖tensorOp S₁ d (hilbertBasisTensor b d idx)‖ ^ 2 = _
    rw [hilbertBasisTensor_apply, tensorOp_pureTensor, norm_pureTensor, Finset.prod_pow]
  rw [h_sq_eq]
  have hbdd_left : BddAbove (Set.range fun idx : Fin d → s ↦ ∏ k : Fin d, ‖S₁ (b (idx k))‖ ^ 2) :=
    (tendsto_prod_cofinite_zero (fun _ ↦ sq_nonneg _) hnull_sq₁ d).bddAbove_range_of_cofinite
  have hbdd_right : BddAbove (Set.range (tensorProductEigenvalue S₁ d)) :=
    (tendsto_prod_cofinite_zero (univariateEigenvalue_nonneg S₁)
      (tendsto_univariateEigenvalue_cofinite_zero hS₁) d).bddAbove_range_of_cofinite
  have h_uni (n : ℕ) : univariateEigenvalue S₁ n.succPNat =
      TauCeti.decreasingRearrangement (fun i : s ↦ ‖S₁ (b i)‖ ^ 2) n := by
    rw [univariateEigenvalue_def, Nat.natPred_succPNat,
      b.singularValue_eq_decreasingRearrangement hS₁_orth n,
      decreasingRearrangement_sq (fun _ ↦ norm_nonneg _) hnull₁.bddAbove_range_of_cofinite n]
  have h_uni_enc : ∀ a > 0, {i : s | a < ‖S₁ (b i)‖ ^ 2}.encard =
      {m : ℕ+ | a < univariateEigenvalue S₁ m}.encard := fun a ha ↦ by
    have hfin1 : {i : s | a < ‖S₁ (b i)‖ ^ 2}.Finite := by
      simpa only [eventually_cofinite, not_le] using hnull_sq₁.eventually_le_const ha
    have hset : {n : ℕ | a < univariateEigenvalue S₁ n.succPNat} =
        Set.Iio hfin1.toFinset.card := by
      simp_rw [h_uni]
      exact TauCeti.setOf_lt_decreasingRearrangement ha.le hfin1
    have himg : Nat.succPNat '' {n : ℕ | a < univariateEigenvalue S₁ n.succPNat} =
        {m : ℕ+ | a < univariateEigenvalue S₁ m} := by
      ext m; exact ⟨by rintro ⟨n, hn, rfl⟩; exact hn,
        fun hm ↦ ⟨m.natPred, by simpa using hm, PNat.succPNat_natPred m⟩⟩
    rw [← himg, Nat.succPNat_injective.injOn.encard_image, hset,
      hfin1.encard_eq_coe_toFinset_card]
    have hIio : (Set.Iio hfin1.toFinset.card : Set ℕ) =
        (Finset.range hfin1.toFinset.card : Set ℕ) := by ext n; simp
    rw [hIio, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  refine decreasingRearrangement_eq_of_encard_superlevel_eq hbdd_left hbdd_right (fun a ha ↦ ?_)
    j.natPred
  obtain ⟨e, -⟩ := exists_equiv_fin_prod_superlevel (fun _ ↦ sq_nonneg _)
    (univariateEigenvalue_nonneg S₁) hnull_sq₁ (tendsto_univariateEigenvalue_cofinite_zero hS₁)
    h_uni_enc (d : ℕ) ha
  rw [Set.encard_ofPred, Set.encard_ofPred]
  exact ENat.card_congr e

/-- The top $d$-fold squared singular value satisfies $\lambda_{d, 1} = \lambda_1^d$. -/
theorem tensorEigenvalue_one (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) :
    tensorEigenvalue S₁ d 1 = (univariateEigenvalue S₁ 1) ^ (d : ℕ) := by
  rw [tensorEigenvalue_def, show (1 : ℕ+).natPred = 0 from rfl,
    ContinuousLinearMap.singularValue_zero, coe_nnNorm, norm_tensorOp, univariateEigenvalue_one,
    ← pow_mul, mul_comm (d : ℕ) 2, pow_mul]

/-- For a compact operator $S_1 : H_1 \to G_1$ on a real Hilbert space $H_1$ and every threshold
$\tau > 0$, the strict superlevel set of ordered eigenvalues
$\{n \in \mathbb{N} \mid \tau < \lambda_{d, n+1}\}$ equals the initial segment
$\mathrm{Iio}\,|\{\mathbf{j} \in \mathbb{N}_+^d \mid \tau < \lambda_{d, \mathbf{j}}\}|$. -/
theorem setOf_lt_tensorEigenvalue [CompleteSpace H₁] {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (d : ℕ+) {τ : ℝ} (hτ : 0 < τ) :
    {n : ℕ | τ < tensorEigenvalue S₁ d n.succPNat} =
      Set.Iio {bsj : Fin d → ℕ+ | τ < tensorProductEigenvalue S₁ d bsj}.ncard := by
  have hfin := finite_superlevel_tensorProductEigenvalue hS₁ d hτ
  rw [Set.ncard_eq_toFinset_card _ hfin,
    ← TauCeti.setOf_lt_decreasingRearrangement (r := tensorProductEigenvalue S₁ d) hτ.le hfin]
  ext n
  simp only [Set.mem_ofPred_eq, tensorEigenvalue_eq_decreasingRearrangement hS₁ d n.succPNat,
    Nat.natPred_succPNat]

/-- Multiplicity preservation: for every $\tau > 0$, the number of indices $n \in \mathbb{N}$ with
$\lambda_{d, n+1} > \tau$ equals the number of multi-indices $\mathbf{j} \in \mathbb{N}_+^d$ with
$\lambda_{d, \mathbf{j}} > \tau$. -/
theorem ncard_lt_tensorEigenvalue_eq [CompleteSpace H₁] {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (d : ℕ+) {τ : ℝ} (hτ : 0 < τ) :
    {n : ℕ | τ < tensorEigenvalue S₁ d n.succPNat}.ncard =
      {bsj : Fin d → ℕ+ | τ < tensorProductEigenvalue S₁ d bsj}.ncard := by
  rw [setOf_lt_tensorEigenvalue hS₁ d hτ]
  set k := {bsj : Fin d → ℕ+ | τ < tensorProductEigenvalue S₁ d bsj}.ncard
  have hIio : (Set.Iio k : Set ℕ) = (Finset.range k : Set ℕ) := by ext n; simp
  rw [hIio, Set.ncard_coe_finset, Finset.card_range]

/-- Existence of an index above $1$ where $\lambda_j < \lambda_1$ when $S_1$ is compact and
$\lambda_1 > 0$. -/
theorem exists_succ_succPNat_lt_univariateEigenvalue_one {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hpos : 0 < univariateEigenvalue S₁ 1) :
    ∃ k : ℕ, univariateEigenvalue S₁ (k + 1).succPNat < univariateEigenvalue S₁ 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_univariateEigenvalue_atTop_zero hS₁).eventually_lt_const hpos)
  have hj := hN N le_rfl
  have hj_gt : (1 : ℕ+) < N := by
    by_contra! hle
    have h1 : N = 1 := le_antisymm hle (OrderBot.bot_le N)
    subst h1; exact lt_irrefl _ hj
  have hpred_pos : 1 ≤ N.natPred := by
    have : 1 < (N : ℕ) := hj_gt
    rw [PNat.natPred]; omega
  refine ⟨N.natPred - 1, ?_⟩
  rwa [Nat.sub_add_cancel hpred_pos, PNat.succPNat_natPred]

/-- The multiplicity $m \in \mathbb{N}_+$ of the top univariate squared singular value $\lambda_1$:
when $S_1$ is compact and $\lambda_1 > 0$, $m$ is the unique positive integer satisfying
$\lambda_1 = \cdots = \lambda_m > \lambda_{m+1}$; otherwise `topMultiplicity S₁ = 1`. -/
noncomputable def topMultiplicity (S₁ : H₁ →L[ℝ] G₁) : ℕ+ :=
  @dite ℕ+ (IsCompactOperator S₁ ∧ 0 < univariateEigenvalue S₁ 1) (Classical.propDecidable _)
    (fun h ↦
      (@Nat.find (fun k : ℕ ↦
        univariateEigenvalue S₁ (k + 1).succPNat < univariateEigenvalue S₁ 1)
        (fun _ ↦ Classical.propDecidable _)
        (exists_succ_succPNat_lt_univariateEigenvalue_one h.1 h.2)).succPNat)
    (fun _ ↦ 1)

/-- For every $j \le m = \mathrm{topMultiplicity}(S_1)$, $\lambda_j = \lambda_1$. -/
theorem univariateEigenvalue_eq_one_of_le_topMultiplicity (S₁ : H₁ →L[ℝ] G₁) {j : ℕ+}
    (hj : j ≤ topMultiplicity S₁) :
    univariateEigenvalue S₁ j = univariateEigenvalue S₁ 1 := by
  by_cases h : IsCompactOperator S₁ ∧ 0 < univariateEigenvalue S₁ 1
  · have htm : topMultiplicity S₁ =
        (@Nat.find (fun k : ℕ ↦
          univariateEigenvalue S₁ (k + 1).succPNat < univariateEigenvalue S₁ 1)
          (fun _ ↦ Classical.propDecidable _)
          (exists_succ_succPNat_lt_univariateEigenvalue_one h.1 h.2)).succPNat :=
      dite_eq_left h
    rw [htm] at hj
    have h1le : (1 : ℕ+) ≤ j := OrderBot.bot_le j
    rcases eq_or_lt_of_le h1le with h1 | hgt
    · rw [← h1]
    · have h1' : 1 ≤ j.natPred := by
        have : 1 < (j : ℕ) := hgt
        rw [PNat.natPred]; omega
      have hk_lt : j.natPred - 1 < @Nat.find (fun k : ℕ ↦
          univariateEigenvalue S₁ (k + 1).succPNat < univariateEigenvalue S₁ 1)
          (fun _ ↦ Classical.propDecidable _)
          (exists_succ_succPNat_lt_univariateEigenvalue_one h.1 h.2) := by
        have h2' := PNat.natPred_monotone hj
        rw [Nat.natPred_succPNat] at h2'; omega
      have hnot : ¬ univariateEigenvalue S₁ (j.natPred - 1 + 1).succPNat <
          univariateEigenvalue S₁ 1 :=
        @Nat.find_min (fun k : ℕ ↦
          univariateEigenvalue S₁ (k + 1).succPNat < univariateEigenvalue S₁ 1)
          (fun _ ↦ Classical.propDecidable _)
          (exists_succ_succPNat_lt_univariateEigenvalue_one h.1 h.2) _ hk_lt
      rw [Nat.sub_add_cancel h1', PNat.succPNat_natPred, not_lt] at hnot
      exact le_antisymm (antitone_univariateEigenvalue S₁ h1le) hnot
  · have htm : topMultiplicity S₁ = 1 := dite_eq_right h
    rw [htm] at hj
    rw [le_antisymm hj (OrderBot.bot_le j)]

/-- When $S_1$ is compact and $\lambda_1 > 0$, $\lambda_{m+1} < \lambda_1$ where
$m = \mathrm{topMultiplicity}(S_1)$. -/
theorem univariateEigenvalue_topMultiplicity_add_one_lt {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hpos : 0 < univariateEigenvalue S₁ 1) :
    univariateEigenvalue S₁ (topMultiplicity S₁ + 1) < univariateEigenvalue S₁ 1 := by
  have hcond : IsCompactOperator S₁ ∧ 0 < univariateEigenvalue S₁ 1 := ⟨hS₁, hpos⟩
  have htm : topMultiplicity S₁ =
      (@Nat.find (fun k : ℕ ↦
        univariateEigenvalue S₁ (k + 1).succPNat < univariateEigenvalue S₁ 1)
        (fun _ ↦ Classical.propDecidable _)
        (exists_succ_succPNat_lt_univariateEigenvalue_one hS₁ hpos)).succPNat :=
    dite_eq_left hcond
  have hsucc : topMultiplicity S₁ + 1 =
      (@Nat.find (fun k : ℕ ↦
        univariateEigenvalue S₁ (k + 1).succPNat < univariateEigenvalue S₁ 1)
        (fun _ ↦ Classical.propDecidable _)
        (exists_succ_succPNat_lt_univariateEigenvalue_one hS₁ hpos) + 1).succPNat := by
    rw [htm]; exact PNat.eq rfl
  rw [hsucc]
  exact @Nat.find_spec (fun k : ℕ ↦
    univariateEigenvalue S₁ (k + 1).succPNat < univariateEigenvalue S₁ 1)
    (fun _ ↦ Classical.propDecidable _)
    (exists_succ_succPNat_lt_univariateEigenvalue_one hS₁ hpos)

/-- Uniqueness of `topMultiplicity`: if $S_1$ is compact, $\lambda_1 > 0$, $\lambda_j = \lambda_1$
for all $j \le m$, and $\lambda_{m+1} < \lambda_1$, then `topMultiplicity S₁ = m`. -/
theorem topMultiplicity_eq_of_forall_eq_of_lt {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hpos : 0 < univariateEigenvalue S₁ 1) {m : ℕ+}
    (heq : ∀ j ≤ m, univariateEigenvalue S₁ j = univariateEigenvalue S₁ 1)
    (hlt : univariateEigenvalue S₁ (m + 1) < univariateEigenvalue S₁ 1) :
    topMultiplicity S₁ = m := by
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    exact hlt.ne (univariateEigenvalue_eq_one_of_le_topMultiplicity S₁
      (PNat.add_one_le_iff.mpr hgt))
  · by_contra! hlt_m
    exact (univariateEigenvalue_topMultiplicity_add_one_lt hS₁ hpos).ne
      (heq _ (PNat.add_one_le_iff.mpr hlt_m))

/-- Nonzero scalar invariance of `topMultiplicity`: $\mathrm{topMultiplicity}(c S_1) =
\mathrm{topMultiplicity}(S_1)$ for $c \ne 0$. -/
theorem topMultiplicity_smul {c : ℝ} (hc : c ≠ 0) (S₁ : H₁ →L[ℝ] G₁) :
    topMultiplicity (c • S₁) = topMultiplicity S₁ := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  by_cases h : IsCompactOperator S₁ ∧ 0 < univariateEigenvalue S₁ 1
  · refine topMultiplicity_eq_of_forall_eq_of_lt (h.1.smul c)
      (by rw [univariateEigenvalue_smul]; exact mul_pos hc2 h.2) (fun j hj ↦ ?_) ?_
    · rw [univariateEigenvalue_smul, univariateEigenvalue_smul,
        univariateEigenvalue_eq_one_of_le_topMultiplicity S₁ hj]
    · rw [univariateEigenvalue_smul, univariateEigenvalue_smul]
      exact mul_lt_mul_of_pos_left (univariateEigenvalue_topMultiplicity_add_one_lt h.1 h.2) hc2
  · have hc_not : ¬ (IsCompactOperator (c • S₁) ∧ 0 < univariateEigenvalue (c • S₁) 1) := by
      rintro ⟨hc1, hc2'⟩
      refine h ⟨by simpa [inv_smul_smul₀ hc] using hc1.smul c⁻¹, ?_⟩
      rw [univariateEigenvalue_smul] at hc2'
      exact pos_of_mul_pos_right hc2' hc2.le
    unfold topMultiplicity
    rw [dite_eq_right hc_not, dite_eq_right h]

end Eigenvalues

end Papers.arxiv_2606_13339
