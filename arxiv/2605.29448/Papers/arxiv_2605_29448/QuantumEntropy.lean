module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff A. Bilmes, Gantavya Bhatt, Arnav M.
   Das, "How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral
   Functions", arXiv:2605.29448 (v2), https://arxiv.org/abs/2605.29448v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_2605_29448.Defs
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import TauCeti.Order.Lattice.Submodular

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.StrongSubadditivity
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantum (von Neumann) Entropy, Strong Subadditivity, and Matrix Spectral Contrast

Formalization of Section 3.1 (`L942–969`) and Appendix J (`\label{sec:von-neumann-entropy}`,
`L5139–5584`) of *How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral
Functions* (`arXiv:2605.29448v2`), proved unconditionally under standard Lean axioms.

## Main declarations

- Partial trace: `subsysSplit`, `subsetPartialTrace`, `subsetPartialTrace_apply`,
  `subsetPartialTrace_piKronecker`, `isHermitian_subsetPartialTrace`,
  `posSemidef_subsetPartialTrace`, `trace_subsetPartialTrace`, `isDensityMatrix_subsetPartialTrace`.
- SSA: `quantumEntropySetFn`, `quantumEntropySetFn_empty`,
  `quantumEntropySetFn_univ`, `quantumEntropySetFn_isSubmodular`,
  `quantumEntropySetFn_tripartite_ssa`.
- Bell state (`L5499–5513`): `bellVec`, `bellDensityMatrix`, `bellDensityMatrix_isDensityMatrix`,
  `quantumEntropySetFn_bellDensityMatrix_univ`, `quantumEntropySetFn_bellDensityMatrix_zero`,
  `quantumEntropySetFn_bellDensityMatrix_one`, `not_monotone_quantumEntropySetFn_bellDensityMatrix`.
- `√x` counterexample (`L5516–5565`): `sqrtCounterexampleDiag`, `sqrtCounterexampleDensityMatrix`,
  `sqrtCounterexampleDensityMatrix_isDensityMatrix`, `sqrtPartialTraceFun`,
  `sqrtPartialTraceFun_zero_one`, `sqrtPartialTraceFun_one_two`, `sqrtPartialTraceFun_univ`,
  `sqrtPartialTraceFun_one`, `sqrtPartialTraceFun_submodularity_gap`,
  `not_isSubmodular_sqrtPartialTraceFun`, `isMatrixMonotoneOn_neg_deriv_sqrt`.
- Diagonal & general PSD principal-submatrix contrast (`L5567–5583`): `matrixSpectralFun_diagonal`,
  `matrixSpectralFun_sqrt_diagonal`, `matrixSpectralFun_sqrt_diagonal_modular`,
  `matrixSpectralFun_sqrt_diagonal_isSubmodular`, `matrixSpectralFun_sqrt_diagonal_monotone`,
  `matrixSpectralFun_diagonal_monotone`, `matrixSpectralFun_sqrt_diagonal_fin_eight`,
  `matrixSpectralFun_monotone_of_monotoneOn_Icc`, `matrixSpectralFun_monotone_of_monotoneOn_Ici`,
  `matrixSpectralFun_monotone_nonDiagonal_witness`.

## Source correspondence

- Section 3.1 (`L942–969`) and Appendix J (`\label{sec:von-neumann-entropy}`, `L5139–5584`):
  partial trace (`L5284–5463`), SSA (`L5454–5498`), Bell state (`L5499–5513`), `8 × 8` `√x`
  counterexample & `-(√x)'` matrix monotonicity (`L5516–5565`), diagonal & general PSD
  monotonicity contrast (`L5567–5583`).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Finset Set Real
open scoped MatrixOrder ComplexOrder

namespace Papers.arxiv_2605_29448

/-! ### Multipartite Subset Partial Trace -/

section SubsetPartialTrace

variable {V : Type*} [Fintype V] [DecidableEq V] {H : V → Type*}

/-- Canonical equivalence splitting `(∀ i : V, H i)` into coordinates in `S` and coordinates in
`Finset.univ \ S`. -/
def subsysSplit (S : Finset V) :
    (∀ i : V, H i) ≃ (∀ i : S, H i) × (∀ i : ↥(Finset.univ \ S), H i) where
  toFun σ := (fun i ↦ σ i.1, fun i ↦ σ i.1)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩
    else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  left_inv σ := funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := Prod.ext (funext fun ⟨i, hi⟩ ↦ by simp [hi])
    (funext fun ⟨i, hi⟩ ↦ by have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2; simp [hiS])

theorem subsysSplit_def (S : Finset V) (σ : ∀ i : V, H i) :
    subsysSplit (H := H) S σ = (fun i : S ↦ σ i.1, fun i : ↥(Finset.univ \ S) ↦ σ i.1) := by rfl

@[simp]
theorem subsysSplit_apply_fst (S : Finset V) (σ : ∀ i, H i) (i : S) :
    (subsysSplit S σ).1 i = σ i.1 := by rfl

@[simp]
theorem subsysSplit_apply_snd (S : Finset V) (σ : ∀ i, H i) (i : ↥(Finset.univ \ S)) :
    (subsysSplit S σ).2 i = σ i.1 := by rfl

@[simp]
theorem subsysSplit_symm_apply_mem (S : Finset V)
    (p : (∀ i : S, H i) × (∀ i : ↥(Finset.univ \ S), H i)) {i : V} (hi : i ∈ S) :
    (subsysSplit S).symm p i = p.1 ⟨i, hi⟩ := by simp [subsysSplit, hi]

@[simp]
theorem subsysSplit_symm_apply_notMem (S : Finset V)
    (p : (∀ i : S, H i) × (∀ i : ↥(Finset.univ \ S), H i)) {i : V} (hi : i ∉ S) :
    (subsysSplit S).symm p i = p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩ := by
  simp [subsysSplit, hi]

section PartialTraceOps

variable [∀ i, Fintype (H i)]

/-- Reduced matrix `Tr_{V \ S}(ρ)` tracing out all subsystems outside `S : Finset V`. -/
def subsetPartialTrace {R : Type*} [AddCommMonoid R]
    (ρ : Matrix (∀ i, H i) (∀ i, H i) R) (S : Finset V) :
    Matrix (∀ i : S, H i) (∀ i : S, H i) R :=
  (ρ.submatrix (subsysSplit S).symm (subsysSplit S).symm).partialTraceRight

theorem subsetPartialTrace_def {R : Type*} [AddCommMonoid R]
    (ρ : Matrix (∀ i, H i) (∀ i, H i) R) (S : Finset V) :
    subsetPartialTrace ρ S =
      (ρ.submatrix (subsysSplit S).symm (subsysSplit S).symm).partialTraceRight := by rfl

/-- Entrywise expansion of `subsetPartialTrace` (`eqn:partial_trace_as_sum_over_inner_product`). -/
@[simp]
theorem subsetPartialTrace_apply {R : Type*} [AddCommMonoid R]
    (ρ : Matrix (∀ i, H i) (∀ i, H i) R) (S : Finset V) (σ τ : ∀ i : S, H i) :
    subsetPartialTrace ρ S σ τ =
      ∑ η : ∀ i : ↥(Finset.univ \ S), H i,
        ρ ((subsysSplit S).symm (σ, η)) ((subsysSplit S).symm (τ, η)) := by
  simp [subsetPartialTrace_def, Matrix.partialTraceRight_apply]

/-- Subset partial trace of a multi-factor Kronecker product (`L5331–5335`). -/
theorem subsetPartialTrace_piKronecker {R : Type*} [CommSemiring R]
    (M : ∀ i : V, Matrix (H i) (H i) R) (S : Finset V) :
    subsetPartialTrace (piKronecker M) S =
      (∏ i : ↥(Finset.univ \ S), (M i.1).trace) • piKronecker (fun i : S ↦ M i.1) := by
  ext σ τ
  rw [subsetPartialTrace_apply, Matrix.smul_apply, piKronecker_apply, smul_eq_mul]
  have hterm (η : ∀ i : ↥(Finset.univ \ S), H i) :
      piKronecker M ((subsysSplit S).symm (σ, η)) ((subsysSplit S).symm (τ, η)) =
        (∏ i : ↥(Finset.univ \ S), M i.1 (η i) (η i)) * (∏ i : S, M i.1 (σ i) (τ i)) := by
    rw [piKronecker_apply, ← Finset.prod_sdiff (Finset.subset_univ S),
      ← Finset.prod_coe_sort (Finset.univ \ S), ← Finset.prod_coe_sort S]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
    · simp [(Finset.mem_sdiff.mp i.2).2]
    · simp [i.2]
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1; simp only [Matrix.trace, Matrix.diag_apply]
  exact (Fintype.prod_sum fun (i : ↥(Finset.univ \ S)) a ↦ M i.1 a a).symm

/-- Taking the subset partial trace preserves Hermiticity (`L5350–5354`). -/
theorem isHermitian_subsetPartialTrace {R : Type*} [AddCommMonoid R] [StarAddMonoid R]
    {ρ : Matrix (∀ i, H i) (∀ i, H i) R} (hρ : ρ.IsHermitian) (S : Finset V) :
    (subsetPartialTrace ρ S).IsHermitian := by
  rw [subsetPartialTrace_def, IsHermitian, ← partialTraceRight_conjTranspose,
    (hρ.submatrix (subsysSplit S).symm).eq]

/-- Taking the subset partial trace preserves positive semidefiniteness (`L5350–5354`). -/
theorem posSemidef_subsetPartialTrace {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] {ρ : Matrix (∀ i, H i) (∀ i, H i) R} (hρ : ρ.PosSemidef) (S : Finset V) :
    (subsetPartialTrace ρ S).PosSemidef :=
  (hρ.submatrix (subsysSplit S).symm).partialTraceRight

/-- The subset partial trace preserves total trace. -/
theorem trace_subsetPartialTrace {R : Type*} [AddCommMonoid R]
    (ρ : Matrix (∀ i, H i) (∀ i, H i) R) (S : Finset V) :
    (subsetPartialTrace ρ S).trace = ρ.trace := by
  rw [subsetPartialTrace_def, trace_partialTraceRight]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp (subsysSplit S).symm fun σ ↦ ρ σ σ

/-- Taking the subset partial trace of a density matrix yields a density matrix (`L5350–5354`). -/
theorem isDensityMatrix_subsetPartialTrace {𝕜 : Type*} [RCLike 𝕜]
    {ρ : Matrix (∀ i, H i) (∀ i, H i) 𝕜} (hρ : ρ.IsDensityMatrix) (S : Finset V) :
    (subsetPartialTrace ρ S).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_subsetPartialTrace hρ.posSemidef S, (trace_subsetPartialTrace ρ S).trans hρ.trace⟩

end PartialTraceOps

end SubsetPartialTrace

/-! ### Quantum Entropy Set Function and Strong Subadditivity -/

section QuantumEntropySSA

section SSABridge

private def piDisjointUnionEquiv {V : Type*} [DecidableEq V] (H : V → Type*)
    {P Q U : Finset V} (hPQ : Disjoint P Q) (hU : P ∪ Q = U) :
    (∀ i : P, H i) × (∀ i : Q, H i) ≃ ∀ i : U, H i where
  toFun pq i := if hiP : i.1 ∈ P then pq.1 ⟨i.1, hiP⟩
    else pq.2 ⟨i.1, (Finset.mem_union.mp (hU ▸ i.2)).resolve_left hiP⟩
  invFun u := (fun i ↦ u ⟨i.1, hU ▸ Finset.mem_union_left Q i.2⟩,
    fun i ↦ u ⟨i.1, hU ▸ Finset.mem_union_right P i.2⟩)
  left_inv pq := Prod.ext (funext fun ⟨i, hi⟩ ↦ by simp [hi])
    (funext fun ⟨i, hi⟩ ↦ by have hiP : i ∉ P := Finset.disjoint_right.mp hPQ hi; simp [hiP])
  right_inv u := funext fun i ↦ by by_cases hiP : i.1 ∈ P <;> simp [hiP]

private lemma ssa_submatrix_bridge {V 𝕜 : Type*} [Fintype V] [DecidableEq V] {H : V → Type*}
    [∀ i, Fintype (H i)] [RCLike 𝕜]
    (ρ : Matrix (∀ i, H i) (∀ i, H i) 𝕜) (S T : Finset V) :
    ∃ (eABC : (∀ i : ↥(S \ T), H i) × (∀ i : ↥(S ∩ T), H i) × (∀ i : ↥(T \ S), H i) ≃
        ∀ i : ↥(S ∪ T), H i)
      (eAB : (∀ i : ↥(S \ T), H i) × (∀ i : ↥(S ∩ T), H i) ≃ ∀ i : S, H i)
      (eBC : (∀ i : ↥(S ∩ T), H i) × (∀ i : ↥(T \ S), H i) ≃ ∀ i : T, H i),
      let M := (subsetPartialTrace ρ (S ∪ T)).submatrix eABC eABC
      M.partialTraceLeft.partialTraceRight = subsetPartialTrace ρ (S ∩ T) ∧
      (M.submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)).partialTraceRight =
        (subsetPartialTrace ρ S).submatrix eAB eAB ∧
      M.partialTraceLeft = (subsetPartialTrace ρ T).submatrix eBC eBC := by
  let A := S \ T; let B := S ∩ T; let C := T \ S; let D := Finset.univ \ (S ∪ T)
  let eAB := piDisjointUnionEquiv H (Finset.disjoint_sdiff_inter S T) (Finset.sdiff_union_inter S T)
  let eBC := piDisjointUnionEquiv H (U := T)
    (Finset.disjoint_left.mpr fun _ hB hC ↦ (Finset.mem_sdiff.mp hC).2 (Finset.mem_inter.mp hB).1)
    (by rw [Finset.inter_comm, Finset.union_comm]; exact Finset.sdiff_union_inter T S)
  let eAT := piDisjointUnionEquiv H (P := A) (Q := T) (U := S ∪ T)
    (Finset.disjoint_left.mpr fun _ hA hT ↦ (Finset.mem_sdiff.mp hA).2 hT)
    Finset.sdiff_union_self_eq_union
  let eABC := ((Equiv.refl (∀ i : A, H i)).prodCongr eBC).trans eAT
  have hCD_disj : Disjoint C D := Finset.disjoint_left.mpr fun _ hx hD ↦
    (Finset.mem_sdiff.mp hD).2 (Finset.mem_union_right S (Finset.mem_sdiff.mp hx).1)
  let eCD := piDisjointUnionEquiv H (U := Finset.univ \ S) hCD_disj (by
    ext x; simp only [C, D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto)
  have hAD_disj : Disjoint A D := Finset.disjoint_left.mpr fun _ hx hD ↦
    (Finset.mem_sdiff.mp hD).2 (Finset.mem_union_left T (Finset.mem_sdiff.mp hx).1)
  let eAD := piDisjointUnionEquiv H (U := Finset.univ \ T) hAD_disj (by
    ext x; simp only [A, D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto)
  have hAC_disj : Disjoint A C :=
    Finset.disjoint_left.mpr fun _ hx hC ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hC).1
  let eAC_D := ((piDisjointUnionEquiv H hAC_disj rfl).prodCongr (Equiv.refl _)).trans
    (piDisjointUnionEquiv H (U := Finset.univ \ B)
      (Finset.disjoint_union_left.mpr ⟨hAD_disj, hCD_disj⟩) (by
        ext x; simp only [A, B, C, D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
          Finset.mem_univ, true_and]; tauto))
  have hvec (a : ∀ i : A, H i) (b : ∀ i : B, H i) (c : ∀ i : C, H i) (η : ∀ i : D, H i) (i : V) :
      (subsysSplit (S ∪ T)).symm (eABC (a, b, c), η) i =
        (subsysSplit S).symm (eAB (a, b), eCD (c, η)) i ∧
      (subsysSplit (S ∪ T)).symm (eABC (a, b, c), η) i =
        (subsysSplit T).symm (eBC (b, c), eAD (a, η)) i ∧
      (subsysSplit (S ∪ T)).symm (eABC (a, b, c), η) i =
        (subsysSplit B).symm (b, eAC_D ((a, c), η)) i := by
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
      simp [subsysSplit, piDisjointUnionEquiv, eABC, eAT, eAB, eBC, eCD, eAD, eAC_D,
        A, B, C, D, hiS, hiT]
  refine ⟨eABC, eAB, eBC, ?_, ?_, ?_⟩
  · ext b₁ b₂
    simp only [partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply,
      subsetPartialTrace_apply]
    rw [Finset.sum_comm, ← Equiv.sum_comp eAC_D]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun η _ ↦ by
        rw [funext fun i ↦ (hvec a b₁ c η i).2.2, funext fun i ↦ (hvec a b₂ c η i).2.2]
  · ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [partialTraceRight_apply, submatrix_apply, Equiv.prodAssoc_apply,
      subsetPartialTrace_apply]
    rw [← Equiv.sum_comp eCD, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun η _ ↦ by
      rw [funext fun i ↦ (hvec a₁ b₁ c η i).1, funext fun i ↦ (hvec a₂ b₂ c η i).1]
  · ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [partialTraceLeft_apply, submatrix_apply, subsetPartialTrace_apply]
    rw [← Equiv.sum_comp eAD, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun η _ ↦ by
      rw [funext fun i ↦ (hvec a b₁ c₁ η i).2.1, funext fun i ↦ (hvec a b₂ c₂ η i).2.1]

end SSABridge

section QuantumEntropySetFn

variable {V 𝕜 : Type*} [Fintype V] [DecidableEq V] {H : V → Type*}
  [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [RCLike 𝕜]

/-- Quantum entropy set function `f(S) = S(Tr_{V \ S}(ρ))` (`eqn:quantum_entropy_as_set_function`).
-/
def quantumEntropySetFn (ρ : Matrix (∀ i, H i) (∀ i, H i) 𝕜) (S : Finset V) : ℝ :=
  (subsetPartialTrace ρ S).vonNeumannEntropy

theorem quantumEntropySetFn_def (ρ : Matrix (∀ i, H i) (∀ i, H i) 𝕜) (S : Finset V) :
    quantumEntropySetFn ρ S = (subsetPartialTrace ρ S).vonNeumannEntropy := by rfl

/-- Normalization at the empty set (`L5495–5498`): if `ρ.trace = 1`, then `f(∅) = 0`. -/
@[simp]
theorem quantumEntropySetFn_empty {ρ : Matrix (∀ i, H i) (∀ i, H i) 𝕜} (hρ : ρ.trace = 1) :
    quantumEntropySetFn ρ ∅ = 0 := by
  let η₀ : ∀ i : (∅ : Finset V), H i := fun i ↦ (Finset.notMem_empty i.1 i.2).elim
  have huniq : ∀ σ : ∀ i : (∅ : Finset V), H i, σ = η₀ := fun σ ↦
    funext fun i ↦ (Finset.notMem_empty i.1 i.2).elim
  have htr : (subsetPartialTrace ρ ∅).trace = 1 := (trace_subsetPartialTrace ρ ∅).trans hρ
  simp only [Matrix.trace, Matrix.diag_apply] at htr
  rw [Finset.sum_eq_single η₀ (fun σ _ hne ↦ absurd (huniq σ) hne)
    (fun h ↦ absurd (Finset.mem_univ η₀) h)] at htr
  have heq1 : subsetPartialTrace ρ ∅ = 1 := by
    ext σ τ; rw [huniq σ, huniq τ, htr, Matrix.one_apply_eq]
  rw [quantumEntropySetFn_def, heq1, Matrix.vonNeumannEntropy_one]

/-- On the full ground set `Finset.univ`, `quantumEntropySetFn ρ Finset.univ` equals
`ρ.vonNeumannEntropy`. -/
@[simp]
theorem quantumEntropySetFn_univ (ρ : Matrix (∀ i, H i) (∀ i, H i) 𝕜) :
    quantumEntropySetFn ρ Finset.univ = ρ.vonNeumannEntropy := by
  let e : (∀ i : (Finset.univ : Finset V), H i) ≃ (∀ i : V, H i) :=
    { toFun := fun σ i ↦ σ ⟨i, Finset.mem_univ i⟩, invFun := fun σ i ↦ σ i.1
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let η₀ : ∀ i : ↥(Finset.univ \ (Finset.univ : Finset V)), H i := fun i ↦ absurd i.2 (by simp)
  have huniq : ∀ η : ∀ i : ↥(Finset.univ \ (Finset.univ : Finset V)), H i, η = η₀ :=
    fun η ↦ funext fun i ↦ absurd i.2 (by simp)
  have hsub : subsetPartialTrace ρ Finset.univ = ρ.submatrix e e := by
    ext σ τ
    rw [subsetPartialTrace_apply, Matrix.submatrix_apply, Finset.sum_eq_single η₀
      (fun η _ hne ↦ absurd (huniq η) hne) (fun h ↦ absurd (Finset.mem_univ η₀) h)]
    congr 1 <;> exact funext fun i ↦ by simp [e]
  rw [quantumEntropySetFn_def, hsub, Matrix.vonNeumannEntropy_submatrix_equiv e ρ]

end QuantumEntropySetFn

private noncomputable def rclikeToComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →⋆ₐ[ℝ] ℂ :=
  if hI : (RCLike.I : 𝕜) = 0 then
    { toFun := fun x ↦ (RCLike.re x : ℂ)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hx : ((RCLike.re x : ℝ) : 𝕜) = x := by simpa [hI] using RCLike.re_add_im x
        have hy : ((RCLike.re y : ℝ) : 𝕜) = y := by simpa [hI] using RCLike.re_add_im y
        have hxy : x * y = ((RCLike.re x * RCLike.re y : ℝ) : 𝕜) := by
          conv_lhs => rw [← hx, ← hy]
          rw [← RCLike.ofReal_mul]
        rw [hxy, RCLike.ofReal_re, Complex.ofReal_mul]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp
      commutes' := fun r ↦ by simp
      map_star' := fun x ↦ by
        have hx : ((RCLike.re x : ℝ) : 𝕜) = x := by simpa [hI] using RCLike.re_add_im x
        rw [RCLike.star_def, ← hx, RCLike.conj_ofReal, RCLike.ofReal_re, Complex.star_def,
          Complex.conj_ofReal] }
  else
    { toFun := fun x ↦ ⟨RCLike.re x, RCLike.im x⟩
      map_one' := Complex.ext (by simp) (by simp)
      map_mul' := fun x y ↦ by
        have hI2 : (RCLike.I : 𝕜) * RCLike.I = -1 := RCLike.I_mul_I_of_ne_zero hI
        have hI_im : RCLike.im (RCLike.I : 𝕜) = 1 := by
          have h := RCLike.re_add_im (RCLike.I : 𝕜)
          rw [RCLike.I_re, RCLike.ofReal_zero, zero_add,
            show ((RCLike.im (RCLike.I : 𝕜) : ℝ) : 𝕜) * RCLike.I =
              ((RCLike.im (RCLike.I : 𝕜) : ℝ) : 𝕜) * RCLike.I from rfl] at h
          have hmul1 : ((RCLike.im (RCLike.I : 𝕜) : ℝ) : 𝕜) * RCLike.I = 1 * RCLike.I := by
            simpa using h
          have hcoe : ((RCLike.im (RCLike.I : 𝕜) : ℝ) : 𝕜) = (1 : 𝕜) :=
            mul_right_cancel₀ hI hmul1
          simpa using congrArg RCLike.re hcoe
        have hre_I (r : ℝ) : RCLike.re ((r : 𝕜) * RCLike.I) = 0 := by
          rw [show (r : 𝕜) * RCLike.I = r • (RCLike.I : 𝕜) from
              (Algebra.smul_def r (RCLike.I : 𝕜)).symm,
            RCLike.smul_re, RCLike.I_re, mul_zero]
        have him_I (r : ℝ) : RCLike.im ((r : 𝕜) * RCLike.I) = r := by
          rw [show (r : 𝕜) * RCLike.I = r • (RCLike.I : 𝕜) from
              (Algebra.smul_def r (RCLike.I : 𝕜)).symm,
            RCLike.smul_im, hI_im, mul_one]
        have hmul : x * y = ((RCLike.re x * RCLike.re y - RCLike.im x * RCLike.im y : ℝ) : 𝕜) +
            ((RCLike.re x * RCLike.im y + RCLike.im x * RCLike.re y : ℝ) : 𝕜) * RCLike.I := by
          conv_lhs => rw [← RCLike.re_add_im x, ← RCLike.re_add_im y]
          simp only [RCLike.ofReal_sub, RCLike.ofReal_add, RCLike.ofReal_mul]
          ring_nf
          rw [sq, hI2]
          ring
        have hre : RCLike.re (x * y) = RCLike.re x * RCLike.re y - RCLike.im x * RCLike.im y := by
          rw [hmul, map_add, RCLike.ofReal_re, hre_I, add_zero]
        have him : RCLike.im (x * y) = RCLike.re x * RCLike.im y + RCLike.im x * RCLike.re y := by
          rw [hmul, map_add, RCLike.ofReal_im, him_I, zero_add]
        exact Complex.ext (by simp [Complex.mul_re, hre]) (by simp [Complex.mul_im, him])
      map_zero' := Complex.ext (by simp) (by simp)
      map_add' := fun x y ↦ Complex.ext (by simp) (by simp)
      commutes' := fun r ↦ Complex.ext (by simp) (by simp)
      map_star' := fun x ↦ Complex.ext (by simp [RCLike.star_def]) (by simp [RCLike.star_def]) }

private lemma vonNeumannEntropy_diagonal_ofReal {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] (d : m → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : 𝕜)).vonNeumannEntropy = ∑ i, Real.negMulLog (d i) := by
  let D : Matrix m m 𝕜 := Matrix.diagonal fun i ↦ (d i : 𝕜)
  have hD : D.IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D, RCLike.star_def]
    · simp [D, h, Ne.symm h]
  have hcfc : cfc Real.negMulLog D = Matrix.diagonal fun i ↦ (Real.negMulLog (d i) : 𝕜) := by
    ext j i
    let v : m → 𝕜 := Pi.single i (1 : 𝕜)
    let e_i : EuclideanSpace 𝕜 m := WithLp.toLp 2 v
    have hx : Matrix.toEuclideanLin D e_i = (d i : 𝕜) • e_i := by
      ext k
      change (D *ᵥ v) k = (d i : 𝕜) * v k
      rw [Matrix.mulVec_diagonal]
      by_cases hk : k = i
      · subst hk; simp [v]
      · simp [v, hk]
    have hres := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog hx
    have hcoord := congrArg (fun w : EuclideanSpace 𝕜 m ↦ w j) hres
    change ((cfc Real.negMulLog D) *ᵥ v) j = ((Real.negMulLog (d i) : ℝ) : 𝕜) * v j at hcoord
    dsimp only [v] at hcoord
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hcoord
    by_cases hij : j = i
    · subst hij; simpa [Matrix.diagonal_apply] using hcoord
    · simpa [Matrix.diagonal_apply, hij] using hcoord
  rw [Matrix.vonNeumannEntropy_def, hcfc]
  simp [Matrix.trace, Matrix.diag_apply]

private lemma posSemidef_map_rclikeToComplex {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    (A.map (rclikeToComplex 𝕜)).PosSemidef ∧
      (A.map (rclikeToComplex 𝕜)).vonNeumannEntropy = A.vonNeumannEntropy := by
  let f := rclikeToComplex 𝕜
  let U : Matrix m m 𝕜 := (hA.1.eigenvectorUnitary : Matrix m m 𝕜)
  let D𝕜 : Matrix m m 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues)
  let Dℂ : Matrix m m ℂ := Matrix.diagonal fun i ↦ (hA.1.eigenvalues i : ℂ)
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.1.eigenvectorUnitary.2
  have hspec : A = U * D𝕜 * Uᴴ := by
    simpa [U, D𝕜, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, star_eq_conjTranspose] using
      hA.1.spectral_theorem
  have hmap_mul (X Y : Matrix m m 𝕜) : (X * Y).map f = X.map f * Y.map f := by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hmap_ct (X : Matrix m m 𝕜) : Xᴴ.map f = (X.map f)ᴴ := by
    ext i j
    rw [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, map_star]
  have hmap_one : (1 : Matrix m m 𝕜).map f = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hmap_D : D𝕜.map f = Dℂ := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.map_apply, D𝕜, Dℂ, Matrix.diagonal_apply_eq, Function.comp_apply]
      exact f.commutes (hA.1.eigenvalues i)
    · simp [D𝕜, Dℂ, h]
  have hUℂ : (U.map f)ᴴ * U.map f = 1 := by
    rw [← hmap_ct, ← hmap_mul, hU1, hmap_one]
  have hspecℂ : A.map f = U.map f * Dℂ * (U.map f)ᴴ := by
    rw [hspec, hmap_mul, hmap_mul, hmap_D, hmap_ct]
  have hDℂ : Dℂ.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      change (0 : ℂ) ≤ ((hA.1.eigenvalues i : ℝ) : ℂ)
      exact Complex.zero_le_real.mpr (hA.eigenvalues_nonneg i)
  refine ⟨?_, ?_⟩
  · rw [hspecℂ]
    exact hDℂ.mul_mul_conjTranspose_same (U.map f)
  · have hDℂ_ent : Dℂ.vonNeumannEntropy = ∑ i, Real.negMulLog (hA.1.eigenvalues i) :=
      vonNeumannEntropy_diagonal_ofReal (𝕜 := ℂ) hA.1.eigenvalues
    rw [hspecℂ, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hUℂ, hDℂ_ent,
      hA.1.vonNeumannEntropy_eq_sum_negMulLog]

private lemma map_partialTraceRight {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    (M : Matrix (m × n) (m × n) 𝕜) :
    (M.map (rclikeToComplex 𝕜)).partialTraceRight =
      M.partialTraceRight.map (rclikeToComplex 𝕜) := by
  ext i j; simp [Matrix.partialTraceRight_apply, map_sum]

private lemma map_partialTraceLeft {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (M : Matrix (m × n) (m × n) 𝕜) :
    (M.map (rclikeToComplex 𝕜)).partialTraceLeft =
      M.partialTraceLeft.map (rclikeToComplex 𝕜) := by
  ext i j; simp [Matrix.partialTraceLeft_apply, map_sum]

private lemma posSemidef_strongSubadditivity {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜} (hρ : ρ.PosSemidef) :
    ρ.vonNeumannEntropy + ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy ≤
      ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy +
        ρ.partialTraceLeft.vonNeumannEntropy := by
  let f := rclikeToComplex 𝕜
  let e := Equiv.prodAssoc α β γ
  let ρt : Matrix ((α × β) × γ) ((α × β) × γ) 𝕜 := ρ.submatrix e e
  have hρt : ρt.PosSemidef := hρ.submatrix e
  have hssa := (posSemidef_map_rclikeToComplex hρt).1.vonNeumannEntropy_strong_subadditivity
  have h1 : (ρt.map f).vonNeumannEntropy = ρ.vonNeumannEntropy := by
    rw [(posSemidef_map_rclikeToComplex hρt).2]
    exact Matrix.vonNeumannEntropy_submatrix_equiv e ρ
  have h2 : (ρt.map f).partialTraceRight.partialTraceLeft.vonNeumannEntropy =
      ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy := by
    rw [map_partialTraceRight, map_partialTraceLeft,
      (posSemidef_map_rclikeToComplex hρt.partialTraceRight.partialTraceLeft).2]
    have heq : ρt.partialTraceRight.partialTraceLeft = ρ.partialTraceLeft.partialTraceRight := by
      ext b₁ b₂
      simp only [ρt, Matrix.partialTraceLeft_apply, Matrix.partialTraceRight_apply,
        Matrix.submatrix_apply, e, Equiv.prodAssoc_apply]
      exact Finset.sum_comm
    rw [heq]
  have h3 : (ρt.map f).partialTraceRight.vonNeumannEntropy =
      ρt.partialTraceRight.vonNeumannEntropy := by
    rw [map_partialTraceRight, (posSemidef_map_rclikeToComplex hρt.partialTraceRight).2]
  have h4 : (Matrix.reindex e e (ρt.map f)).partialTraceLeft.vonNeumannEntropy =
      ρ.partialTraceLeft.vonNeumannEntropy := by
    have hre : Matrix.reindex e e (ρt.map f) = ρ.map f := by
      ext p q; simp [ρt, e]
    rw [hre, map_partialTraceLeft, (posSemidef_map_rclikeToComplex hρ.partialTraceLeft).2]
  linarith

variable {V 𝕜 : Type*} [Fintype V] [DecidableEq V] {H : V → Type*}
  [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [RCLike 𝕜]

/-- **Strong subadditivity as submodularity** (`eqn:SSA_as_submodularity`) for any positive
semidefinite multipartite matrix `ρ`. -/
theorem PosSemidef.quantumEntropySetFn_isSubmodular {ρ : Matrix (∀ i, H i) (∀ i, H i) 𝕜}
    (hρ : ρ.PosSemidef) : TauCeti.IsSubmodular (quantumEntropySetFn ρ) := by
  rw [TauCeti.isSubmodular_def]; intro S T
  obtain ⟨eABC, eAB, eBC, hB, hAB, hBC⟩ := ssa_submatrix_bridge ρ S T
  have hssa :=
    posSemidef_strongSubadditivity ((posSemidef_subsetPartialTrace hρ (S ∪ T)).submatrix eABC)
  rwa [hB, hAB, hBC, Matrix.vonNeumannEntropy_submatrix_equiv eABC,
    Matrix.vonNeumannEntropy_submatrix_equiv eAB,
    Matrix.vonNeumannEntropy_submatrix_equiv eBC] at hssa

/-- **Strong subadditivity as submodularity** (`eqn:SSA_as_submodularity`, L5454–5498): for any
multipartite density matrix `ρ`, `f(S) = S(ρ_S)` is submodular, derived directly from
strong subadditivity (`Matrix.PosSemidef.vonNeumannEntropy_strong_subadditivity`). -/
theorem quantumEntropySetFn_isSubmodular {ρ : Matrix (∀ i, H i) (∀ i, H i) 𝕜}
    (hρ : ρ.IsDensityMatrix) : TauCeti.IsSubmodular (quantumEntropySetFn ρ) :=
  PosSemidef.quantumEntropySetFn_isSubmodular hρ.posSemidef

/-- **Tripartite specialization of strong subadditivity** (`eqn:SSA_as_submodularity`, L5471–5484):
for subsystem groups `A, B, C : Finset V` with `Disjoint A C` (in particular, pairwise disjoint),
`S(ρ_{ABC}) + S(ρ_B) ≤ S(ρ_{AB}) + S(ρ_{BC})`. -/
theorem quantumEntropySetFn_tripartite_ssa {ρ : Matrix (∀ i, H i) (∀ i, H i) 𝕜}
    (hρ : ρ.IsDensityMatrix) {A B C : Finset V} (hAC : Disjoint A C) :
    quantumEntropySetFn ρ (A ∪ B ∪ C) + quantumEntropySetFn ρ B ≤
      quantumEntropySetFn ρ (A ∪ B) + quantumEntropySetFn ρ (B ∪ C) := by
  have hunion : (A ∪ B) ∪ (B ∪ C) = A ∪ B ∪ C := by ext x; simp only [Finset.mem_union]; tauto
  have hinter : (A ∪ B) ∩ (B ∪ C) = B := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨?_, fun hxB ↦ ⟨Or.inr hxB, Or.inl hxB⟩⟩
    rintro ⟨hxA | hxB, hxB' | hxC⟩
    · exact hxB'
    · exact absurd hxC (Finset.disjoint_left.mp hAC hxA)
    all_goals exact hxB
  simpa [hunion, hinter] using (quantumEntropySetFn_isSubmodular hρ).apply (A ∪ B) (B ∪ C)

end QuantumEntropySSA

/-! ### Bell-State Non-Monotonicity -/

section BellState

/-- Unnormalized two-qubit Bell vector `x = (1, 0, 0, 1)ᵀ` indexed on `Fin 2 → Fin 2`. -/
def bellVec : (Fin 2 → Fin 2) → ℂ := fun σ ↦ if σ 0 = σ 1 then 1 else 0

theorem bellVec_def : bellVec = fun σ : Fin 2 → Fin 2 ↦ if σ 0 = σ 1 then 1 else 0 := by rfl

@[simp]
theorem bellVec_apply (σ : Fin 2 → Fin 2) : bellVec σ = if σ 0 = σ 1 then 1 else 0 := by rfl

/-- Two-qubit Bell-state density matrix `ρ = (1 / 2) • (x * xᴴ)` (`L5499–5513`). -/
def bellDensityMatrix : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  (1 / 2 : ℂ) • Matrix.vecMulVec bellVec (star bellVec)

theorem bellDensityMatrix_def :
    bellDensityMatrix = (1 / 2 : ℂ) • Matrix.vecMulVec bellVec (star bellVec) := by rfl

@[simp]
theorem bellDensityMatrix_apply (σ τ : Fin 2 → Fin 2) :
    bellDensityMatrix σ τ = (1 / 2 : ℂ) * (bellVec σ * star (bellVec τ)) := by
  simp [bellDensityMatrix_def, Matrix.vecMulVec_apply]

private lemma bellDensityMatrix_exists_pure :
    ∃ V : Matrix (Fin 2 → Fin 2) Unit ℂ, bellDensityMatrix = V * Vᴴ ∧ Vᴴ * V = 1 := by
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let V : Matrix (Fin 2 → Fin 2) Unit ℂ := Matrix.of fun σ _ ↦ c * bellVec σ
  have hc : c * star c = (1 / 2 : ℂ) := by
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
    simpa [c, Complex.conj_ofReal] using congrArg (RCLike.ofReal (K := ℂ)) hsq
  refine ⟨V, ?_, ?_⟩
  · ext σ τ
    simp only [bellDensityMatrix_apply, Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply,
      Matrix.of_apply, star_mul', V]
    rw [← hc]; ring
  · ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte, star_mul', V]
    let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p ↦ ![p.1, p.2], invFun := fun σ ↦ (σ 0, σ 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun σ ↦ funext fun i ↦ by fin_cases i <;> rfl }
    have hsum : ∑ σ : Fin 2 → Fin 2, star (bellVec σ) * bellVec σ = 2 := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [e]; norm_num
    rw [show ∑ σ, star c * star (bellVec σ) * (c * bellVec σ) =
        (c * star c) * ∑ σ, star (bellVec σ) * bellVec σ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hc, hsum]; norm_num

/-- The Bell-state matrix `bellDensityMatrix` is a valid density matrix (`L5501–5503`). -/
theorem bellDensityMatrix_isDensityMatrix : bellDensityMatrix.IsDensityMatrix := by
  obtain ⟨V, hpur, hVV⟩ := bellDensityMatrix_exists_pure
  rw [Matrix.isDensityMatrix_iff, hpur]
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose V, ?_⟩
  rw [Matrix.trace_mul_comm, hVV, Matrix.trace_one, Fintype.card_unit, Nat.cast_one]

/-- The full-system von Neumann entropy of `bellDensityMatrix` is `0` (`L5504–5506`). -/
theorem quantumEntropySetFn_bellDensityMatrix_univ :
    quantumEntropySetFn bellDensityMatrix Finset.univ = 0 := by
  obtain ⟨V, hpur, hVV⟩ := bellDensityMatrix_exists_pure
  have hconj : V * Vᴴ = V * (1 : Matrix Unit Unit ℂ) * Vᴴ := by simp
  rw [quantumEntropySetFn_univ, hpur, hconj,
    Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hVV, Matrix.vonNeumannEntropy_one]

private lemma quantumEntropySetFn_bellDensityMatrix_singleton (k : Fin 2) :
    quantumEntropySetFn bellDensityMatrix {k} = Real.log 2 := by
  let e : Fin 2 ≃ ∀ _ : ({k} : Finset (Fin 2)), Fin 2 :=
    { toFun := fun a _ ↦ a, invFun := fun σ ↦ σ ⟨k, Finset.mem_singleton_self k⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun σ ↦ funext fun ⟨i, hi⟩ ↦ by
        obtain rfl : i = k := Finset.mem_singleton.mp hi; rfl }
  let k' : Fin 2 := if k = 0 then 1 else 0
  have hkk' : k' ≠ k := by fin_cases k <;> decide
  let eC : Fin 2 ≃ ∀ _ : ↥(Finset.univ \ ({k} : Finset (Fin 2))), Fin 2 :=
    { toFun := fun b _ ↦ b
      invFun := fun η ↦ η ⟨k', Finset.mem_sdiff.mpr ⟨Finset.mem_univ k',
        Finset.notMem_singleton.mpr hkk'⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun η ↦ funext fun ⟨i, hi⟩ ↦ by
        have hik' : i = k' := (by decide : ∀ k i : Fin 2, i ≠ k → i = if k = 0 then 1 else 0)
          k i (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hi).2)
        subst hik'; rfl }
  have hmarg : (subsetPartialTrace bellDensityMatrix {k}).submatrix e e =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    rw [Matrix.submatrix_apply, subsetPartialTrace_apply, ← Equiv.sum_comp eC, Fin.sum_univ_two]
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [e, eC, bellDensityMatrix_apply, RCLike.real_smul_eq_coe_mul]
  rw [quantumEntropySetFn_def, ← Matrix.vonNeumannEntropy_submatrix_equiv e, hmarg,
    Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin, Nat.cast_ofNat]

/-- The subsystem `{0}` marginal entropy of `bellDensityMatrix` is `log 2` (`L5506–5510`). -/
theorem quantumEntropySetFn_bellDensityMatrix_zero :
    quantumEntropySetFn bellDensityMatrix {0} = Real.log 2 :=
  quantumEntropySetFn_bellDensityMatrix_singleton 0

/-- The subsystem `{1}` marginal entropy of `bellDensityMatrix` is `log 2` (`L5506–5510`). -/
theorem quantumEntropySetFn_bellDensityMatrix_one :
    quantumEntropySetFn bellDensityMatrix {1} = Real.log 2 :=
  quantumEntropySetFn_bellDensityMatrix_singleton 1

/-- **Non-monotonicity of quantum entropy** (`L5499–5513`): for `bellDensityMatrix`,
`f({0}) = log 2 > 0 = f(V)`, so `quantumEntropySetFn bellDensityMatrix` is not monotone. -/
theorem not_monotone_quantumEntropySetFn_bellDensityMatrix :
    ¬ Monotone (quantumEntropySetFn bellDensityMatrix) := by
  intro hmono
  have hle := hmono (Finset.subset_univ ({0} : Finset (Fin 2)))
  rw [quantumEntropySetFn_bellDensityMatrix_zero, quantumEntropySetFn_bellDensityMatrix_univ] at hle
  linarith [Real.log_pos one_lt_two]

end BellState

/-! ### `√x` Partial-Trace Counterexample and Matrix Monotonicity of `-(√x)'` -/

section SqrtCounterexample

private lemma cfc_diagonal_ofReal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (ψ : ℝ → ℝ) (d : n → ℝ) :
    cfc ψ (Matrix.diagonal fun i ↦ RCLike.ofReal (K := 𝕜) (d i)) =
      Matrix.diagonal fun i ↦ RCLike.ofReal (K := 𝕜) (ψ (d i)) := by
  let D : Matrix n n 𝕜 := Matrix.diagonal fun i ↦ RCLike.ofReal (d i)
  have hD : D.IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ by simp [IsSelfAdjoint, RCLike.conj_ofReal]
  ext i j
  let B : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.diagonal fun _ ↦ RCLike.ofReal (d j)
  have hB : B.IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ by simp [IsSelfAdjoint, RCLike.conj_ofReal]
  let V : Matrix n (Fin 1) 𝕜 := Matrix.of fun a _ ↦ if a = j then 1 else 0
  have hmul : D * V = V * B := by
    ext a b; fin_cases b
    by_cases ha : a = j <;> simp [D, V, B, Matrix.mul_apply, Matrix.diagonal_apply, ha]
  have hBal : B = algebraMap ℝ (Matrix (Fin 1) (Fin 1) 𝕜) (d j) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext a b; fin_cases a; fin_cases b; simp [B, RCLike.real_smul_eq_coe_mul]
  have hcfcB : cfc ψ B = (ψ (d j) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
    rw [hBal, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  have hcol := congrFun (congrFun (hD.cfc_mul_eq_mul_cfc hB hmul ψ) i) 0
  have hlhs : (cfc ψ D * V) i 0 = cfc ψ D i j := by simp [V, Matrix.mul_apply]
  have hrhs : (V * cfc ψ B) i 0 = if i = j then RCLike.ofReal (K := 𝕜) (ψ (d j)) else 0 := by
    rw [hcfcB]; simp [V, Matrix.mul_apply, RCLike.real_smul_eq_coe_mul]
  rw [hlhs, hrhs] at hcol
  by_cases hij : i = j
  · subst hij; simpa [D] using hcol
  · simpa [D, hij] using hcol

private lemma re_trace_cfc_diagonal_ofReal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (ψ : ℝ → ℝ) (d : n → ℝ) :
    RCLike.re (cfc ψ (Matrix.diagonal fun i ↦ RCLike.ofReal (K := 𝕜) (d i))).trace =
      ∑ i : n, ψ (d i) := by
  rw [cfc_diagonal_ofReal, Matrix.trace_diagonal, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re (ψ (d i))

private lemma subsetPartialTrace_diagonal_ofReal {V 𝕜 : Type*} [Fintype V] [DecidableEq V]
    (H : V → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [RCLike 𝕜]
    (d : (∀ i : V, H i) → ℝ) (S : Finset V) :
    subsetPartialTrace (Matrix.diagonal fun σ ↦ RCLike.ofReal (K := 𝕜) (d σ)) S =
      Matrix.diagonal fun σ : ∀ i : S, H i ↦ RCLike.ofReal (K := 𝕜)
        (∑ η : ∀ i : ↥(Finset.univ \ S), H i, d ((subsysSplit S).symm (σ, η))) := by
  ext σ τ; rw [subsetPartialTrace_apply]
  by_cases hst : σ = τ
  · subst hst; simp [map_sum]
  · rw [Matrix.diagonal_apply_ne _ hst]
    refine Finset.sum_eq_zero fun η _ ↦ Matrix.diagonal_apply_ne _ fun heq ↦
      hst (Prod.ext_iff.mp ((subsysSplit S).symm.injective heq)).1

/-- Real diagonal weights for the `8 × 8` three-qubit density matrix (`L5527–5543`): `1/4` when
subsystem `1` is `0`, and `0` otherwise. -/
def sqrtCounterexampleDiag : (Fin 3 → Fin 2) → ℝ :=
  fun σ ↦ if σ 1 = 0 then (1 / 4 : ℝ) else 0

theorem sqrtCounterexampleDiag_def :
    sqrtCounterexampleDiag = fun σ : Fin 3 → Fin 2 ↦ if σ 1 = 0 then (1 / 4 : ℝ) else 0 := by rfl

@[simp]
theorem sqrtCounterexampleDiag_apply (σ : Fin 3 → Fin 2) :
    sqrtCounterexampleDiag σ = if σ 1 = 0 then (1 / 4 : ℝ) else 0 := by rfl

/-- The `8 × 8` diagonal density matrix on `Fin 3 → Fin 2` (`L5527–5543`). -/
def sqrtCounterexampleDensityMatrix : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  Matrix.diagonal fun σ ↦ RCLike.ofReal (sqrtCounterexampleDiag σ)

theorem sqrtCounterexampleDensityMatrix_def :
    sqrtCounterexampleDensityMatrix =
      Matrix.diagonal fun σ : Fin 3 → Fin 2 ↦ RCLike.ofReal (sqrtCounterexampleDiag σ) := by rfl

/-- `sqrtCounterexampleDensityMatrix` is a density matrix (`L5525–5540`). -/
theorem sqrtCounterexampleDensityMatrix_isDensityMatrix :
    sqrtCounterexampleDensityMatrix.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.diagonal fun σ ↦ ?_, ?_⟩
  · by_cases h : σ 1 = 0 <;> simp [sqrtCounterexampleDiag_apply, h]
  · let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
      { toFun := fun p ↦ ![p.1, p.2.1, p.2.2], invFun := fun σ ↦ (σ 0, σ 1, σ 2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun σ ↦ funext fun i ↦ by fin_cases i <;> rfl }
    rw [sqrtCounterexampleDensityMatrix_def, Matrix.trace_diagonal, ← Equiv.sum_comp e]
    simp_rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, e, sqrtCounterexampleDiag_apply]; norm_num

/-- Set function `S ↦ Re Tr(√(Tr_{V \ S}(ρ)))` on `Finset (Fin 3)` for the `8 × 8`
counterexample (`L5545–5548`). -/
def sqrtPartialTraceFun (S : Finset (Fin 3)) : ℝ :=
  RCLike.re (cfc Real.sqrt (subsetPartialTrace sqrtCounterexampleDensityMatrix S)).trace

theorem sqrtPartialTraceFun_def (S : Finset (Fin 3)) :
    sqrtPartialTraceFun S =
      RCLike.re (cfc Real.sqrt (subsetPartialTrace sqrtCounterexampleDensityMatrix S)).trace := by
  rfl

private lemma sqrtPartialTraceFun_eq_sum (S : Finset (Fin 3)) :
    sqrtPartialTraceFun S = ∑ σ : ∀ _ : S, Fin 2, Real.sqrt
      (∑ η : ∀ _ : ↥(Finset.univ \ S), Fin 2,
        sqrtCounterexampleDiag ((subsysSplit S).symm (σ, η))) := by
  rw [sqrtPartialTraceFun_def, sqrtCounterexampleDensityMatrix_def,
    subsetPartialTrace_diagonal_ofReal (H := fun _ ↦ Fin 2), re_trace_cfc_diagonal_ofReal]

private lemma sqrtPartialTraceFun_pair_one (k : Fin 3) (hk : k ≠ 1) :
    sqrtPartialTraceFun {k, 1} = Real.sqrt 2 := by
  let k' : Fin 3 := if k = 0 then 2 else 0
  have hkk' : k' ≠ k ∧ k' ≠ 1 :=
    (by decide : ∀ k : Fin 3, k ≠ 1 → (if k = 0 then (2 : Fin 3) else 0) ≠ k ∧
      (if k = 0 then (2 : Fin 3) else 0) ≠ 1) k hk
  have hk'_mem : k' ∈ Finset.univ \ ({k, 1} : Finset (Fin 3)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ k', by simp [hkk'.1, hkk'.2]⟩
  let e : (Fin 2 × Fin 2) ≃ ∀ _ : ({k, 1} : Finset (Fin 3)), Fin 2 :=
    { toFun := fun p i ↦ if i.1 = k then p.1 else p.2
      invFun := fun σ ↦ (σ ⟨k, by simp⟩, σ ⟨1, by simp⟩)
      left_inv := fun ⟨a, b⟩ ↦ by simp [hk.symm]
      right_inv := fun σ ↦ funext fun ⟨i, hi⟩ ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simp
        · obtain rfl : i = 1 := Finset.mem_singleton.mp hi'; simp [hk.symm] }
  let eC : Fin 2 ≃ ∀ _ : ↥(Finset.univ \ ({k, 1} : Finset (Fin 3))), Fin 2 :=
    { toFun := fun c _ ↦ c, invFun := fun η ↦ η ⟨k', hk'_mem⟩, left_inv := fun _ ↦ rfl
      right_inv := fun η ↦ funext fun ⟨i, hi⟩ ↦ by
        have hi' : i ≠ k ∧ i ≠ 1 := by
          simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hi
        have hik' : i = k' := (by decide : ∀ k i : Fin 3,
          k ≠ 1 → i ≠ k → i ≠ 1 → i = if k = 0 then 2 else 0) k i hk hi'.1 hi'.2
        subst hik'; rfl }
  rw [sqrtPartialTraceFun_eq_sum, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner (a b : Fin 2) :
      (∑ η : ∀ _ : ↥(Finset.univ \ ({k, 1} : Finset (Fin 3))), Fin 2,
        sqrtCounterexampleDiag ((subsysSplit {k, 1}).symm (e (a, b), η))) =
        if b = 0 then (1 / 2 : ℝ) else 0 := by
    rw [← Equiv.sum_comp eC, Fin.sum_univ_two]
    have h1 : (1 : Fin 3) ∈ ({k, 1} : Finset (Fin 3)) := by simp
    simp [sqrtCounterexampleDiag_apply, h1, e, hk.symm]; split_ifs <;> norm_num
  simp_rw [hinner, Fin.sum_univ_two]
  simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), Real.sqrt_zero, add_zero]
  rw [← two_mul, Real.sqrt_div (by norm_num), Real.sqrt_one, mul_one_div,
    div_eq_iff (Real.sqrt_ne_zero'.mpr two_pos), Real.mul_self_sqrt zero_le_two]

/-- Value at `S = {0, 1}` (`L5556–5557`): `sqrtPartialTraceFun {0, 1} = Real.sqrt 2`. -/
theorem sqrtPartialTraceFun_zero_one : sqrtPartialTraceFun {0, 1} = Real.sqrt 2 :=
  sqrtPartialTraceFun_pair_one 0 (by decide)

/-- Value at `T = {1, 2}` (`L5558–5559`): `sqrtPartialTraceFun {1, 2} = Real.sqrt 2`. -/
theorem sqrtPartialTraceFun_one_two : sqrtPartialTraceFun {1, 2} = Real.sqrt 2 := by
  rw [Finset.pair_comm]; exact sqrtPartialTraceFun_pair_one 2 (by decide)

/-- Value at `{0, 1} ∪ {1, 2} = Finset.univ` (`L5560`): `sqrtPartialTraceFun Finset.univ = 2`. -/
theorem sqrtPartialTraceFun_univ : sqrtPartialTraceFun Finset.univ = 2 := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ ∀ _ : (Finset.univ : Finset (Fin 3)), Fin 2 :=
    { toFun := fun p i ↦ ![p.1, p.2.1, p.2.2] i.1
      invFun := fun σ ↦ (σ ⟨0, Finset.mem_univ 0⟩, σ ⟨1, Finset.mem_univ 1⟩,
        σ ⟨2, Finset.mem_univ 2⟩)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun σ ↦ funext fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl }
  let η₀ : ∀ i : ↥(Finset.univ \ (Finset.univ : Finset (Fin 3))), Fin 2 :=
    fun i ↦ absurd i.2 (by simp)
  have huniq : ∀ η : ∀ i : ↥(Finset.univ \ (Finset.univ : Finset (Fin 3))), Fin 2, η = η₀ :=
    fun η ↦ funext fun i ↦ absurd i.2 (by simp)
  rw [sqrtPartialTraceFun_eq_sum, ← Equiv.sum_comp e]; simp_rw [Fintype.sum_prod_type]
  have hinner (a b c : Fin 2) :
      (∑ η : ∀ _ : ↥(Finset.univ \ (Finset.univ : Finset (Fin 3))), Fin 2,
        sqrtCounterexampleDiag ((subsysSplit Finset.univ).symm (e (a, b, c), η))) =
        if b = 0 then (1 / 4 : ℝ) else 0 := by
    rw [Finset.sum_eq_single η₀ (fun η _ hne ↦ absurd (huniq η) hne)
      (fun h ↦ absurd (Finset.mem_univ η₀) h)]
    simp [sqrtCounterexampleDiag_apply, e]
  simp_rw [hinner, Fin.sum_univ_two]
  have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  norm_num [h4]

/-- Value at `{0, 1} ∩ {1, 2} = {1}` (`L5561–5562`): `sqrtPartialTraceFun {1} = 1`. -/
theorem sqrtPartialTraceFun_one : sqrtPartialTraceFun {1} = 1 := by
  let e : Fin 2 ≃ ∀ _ : ({1} : Finset (Fin 3)), Fin 2 :=
    { toFun := fun b _ ↦ b, invFun := fun σ ↦ σ ⟨1, Finset.mem_singleton_self 1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun σ ↦ funext fun ⟨i, hi⟩ ↦ by
        obtain rfl : i = 1 := Finset.mem_singleton.mp hi; rfl }
  let eC : (Fin 2 × Fin 2) ≃ ∀ _ : ↥(Finset.univ \ ({1} : Finset (Fin 3))), Fin 2 :=
    { toFun := fun p i ↦ if i.1 = 0 then p.1 else p.2
      invFun := fun η ↦ (η ⟨0, by decide⟩, η ⟨2, by decide⟩)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun η ↦ funext fun ⟨i, hi⟩ ↦ by
        fin_cases i <;> first | rfl | exact absurd hi (by decide) }
  rw [sqrtPartialTraceFun_eq_sum, ← Equiv.sum_comp e]
  have hinner (b : Fin 2) :
      (∑ η : ∀ _ : ↥(Finset.univ \ ({1} : Finset (Fin 3))), Fin 2,
        sqrtCounterexampleDiag ((subsysSplit {1}).symm (e b, η))) = if b = 0 then 1 else 0 := by
    rw [← Equiv.sum_comp eC, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    have h1 : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := Finset.mem_singleton_self 1
    simp [sqrtCounterexampleDiag_apply, h1, e]; split_ifs <;> norm_num
  simp_rw [hinner, Fin.sum_univ_two]; simp

/-- Strict submodularity violation witness (`L5563–5564`):
`f({0, 1}) + f({1, 2}) = 2 √2 < 3 = f({0, 1} ∪ {1, 2}) + f({0, 1} ∩ {1, 2})`. -/
theorem sqrtPartialTraceFun_submodularity_gap :
    sqrtPartialTraceFun {0, 1} + sqrtPartialTraceFun {1, 2} = 2 * Real.sqrt 2 ∧
      2 * Real.sqrt 2 < 3 ∧
      sqrtPartialTraceFun ({0, 1} ∪ {1, 2}) + sqrtPartialTraceFun ({0, 1} ∩ {1, 2}) = 3 := by
  have hunion : ({0, 1} : Finset (Fin 3)) ∪ ({1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  have hinter : ({0, 1} : Finset (Fin 3)) ∩ ({1, 2} : Finset (Fin 3)) = {1} := by decide
  refine ⟨?_, by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2], ?_⟩
  · rw [sqrtPartialTraceFun_zero_one, sqrtPartialTraceFun_one_two, two_mul]
  · rw [hunion, hinter, sqrtPartialTraceFun_univ, sqrtPartialTraceFun_one]; norm_num

/-- **Failure of submodularity for `√(Tr_{V \ S}(ρ))`** (`L5516–5565`). -/
theorem not_isSubmodular_sqrtPartialTraceFun : ¬ TauCeti.IsSubmodular sqrtPartialTraceFun := by
  intro hsub
  obtain ⟨hlhs, hlt, hrhs⟩ := sqrtPartialTraceFun_submodularity_gap
  have hle := hsub.apply ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
  change sqrtPartialTraceFun ({0, 1} ∪ {1, 2}) + sqrtPartialTraceFun ({0, 1} ∩ {1, 2}) ≤
    sqrtPartialTraceFun {0, 1} + sqrtPartialTraceFun {1, 2} at hle
  linarith

/-- **Matrix monotonicity of `-(√x)'` on `(0, ∞)`** (`L5516–5522`): `-deriv Real.sqrt` is
matrix monotone on `Set.Ioi 0`, via `Matrix.PosDef.rpow_le_rpow_of_mem_Icc_neg_one_zero` at
`p = -1 / 2`. -/
theorem isMatrixMonotoneOn_neg_deriv_sqrt :
    IsMatrixMonotoneOn (fun x ↦ -deriv Real.sqrt x) (Set.Ioi 0) := by
  rw [isMatrixMonotoneOn_def]
  intro m A B hA hB hsA hsB hAB
  have hpd {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) (hs : spectrum ℝ M ⊆ Set.Ioi 0) :
      M.PosDef := hM.posDef_iff_eigenvalues_pos.mpr fun i ↦ hs (hM.eigenvalues_mem_spectrum_real i)
  have hA_pd := hpd hA hsA; have hB_pd := hpd hB hsB
  have hderiv_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      -deriv Real.sqrt x = -((1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ)) := fun x (hx : 0 < x) ↦ by
    rw [(Real.deriv_sqrt_aux hx.ne').1.hasDerivAt.deriv, ← Real.inv_sqrt_eq_rpow]; ring
  have hcfc {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (hs : spectrum ℝ M ⊆ Set.Ioi 0) :
      cfc (fun x ↦ -deriv Real.sqrt x) M = -((1 / 2 : ℝ) • M ^ (-1 / 2 : ℝ)) := by
    rw [cfc_congr fun x hx ↦ hderiv_eq x (hs hx), cfc_neg,
      cfc_const_mul (1 / 2 : ℝ) _ M (M.finite_real_spectrum.continuousOn _),
      CFC.rpow_eq_cfc_real hM.posSemidef.nonneg]
  rw [hcfc hA_pd hsA, hcfc hB_pd hsB]
  have hrpow : B ^ (-1 / 2 : ℝ) ≤ A ^ (-1 / 2 : ℝ) :=
    hA_pd.rpow_le_rpow_of_mem_Icc_neg_one_zero (by constructor <;> norm_num) hAB
  rw [Matrix.le_iff] at hrpow ⊢
  have hdiff : -((1 / 2 : ℝ) • B ^ (-1 / 2 : ℝ)) - -((1 / 2 : ℝ) • A ^ (-1 / 2 : ℝ)) =
      (1 / 2 : ℝ) • (A ^ (-1 / 2 : ℝ) - B ^ (-1 / 2 : ℝ)) := by rw [smul_sub]; abel
  rw [hdiff]; exact hrpow.smul (by norm_num)

end SqrtCounterexample

/-! ### Contrast with Diagonal Principal-Submatrix Spectral Functions -/

section DiagonalPrincipalSubmatrix

variable {E : Type*}

/-- For any diagonal matrix `M`, the principal-submatrix matrix spectral function
`matrixSpectralFun ϕ M S` evaluates to the modular sum `∑ i ∈ S, ϕ (M i i)`. -/
theorem matrixSpectralFun_diagonal (ϕ : ℝ → ℝ) {M : Matrix E E ℝ}
    (hM : ∀ i j, i ≠ j → M i j = 0) (S : Finset E) :
    matrixSpectralFun ϕ M S = ∑ i ∈ S, ϕ (M i i) := by
  classical
  have hP : principalSubmatrix M S = Matrix.diagonal fun i : S ↦ M i.1 i.1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, hM i.1 j.1 (Subtype.coe_ne_coe.mpr hij)]
  have hdiag : (Matrix.diagonal fun i : S ↦ M i.1 i.1) =
      Matrix.diagonal fun i : S ↦ RCLike.ofReal (K := ℝ) (M i.1 i.1) := by ext i j; simp
  rw [matrixSpectralFun_def, hP, hdiag, cfc_diagonal_ofReal, Matrix.trace_diagonal]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.sum_coe_sort S fun i ↦ ϕ (M i i)

/-- For any diagonal matrix `M`, `matrixSpectralFun Real.sqrt M S = ∑ i ∈ S, Real.sqrt (M i i)`
(`L5567–5579`). -/
theorem matrixSpectralFun_sqrt_diagonal {M : Matrix E E ℝ}
    (hM : ∀ i j, i ≠ j → M i j = 0) (S : Finset E) :
    matrixSpectralFun Real.sqrt M S = ∑ i ∈ S, Real.sqrt (M i i) :=
  matrixSpectralFun_diagonal Real.sqrt hM S

/-- Modularity of `matrixSpectralFun Real.sqrt M` on any diagonal matrix `M` (`L5574–5579`). -/
theorem matrixSpectralFun_sqrt_diagonal_modular [DecidableEq E] {M : Matrix E E ℝ}
    (hM : ∀ i j, i ≠ j → M i j = 0) (S T : Finset E) :
    matrixSpectralFun Real.sqrt M (S ∪ T) + matrixSpectralFun Real.sqrt M (S ∩ T) =
      matrixSpectralFun Real.sqrt M S + matrixSpectralFun Real.sqrt M T := by
  simp_rw [matrixSpectralFun_sqrt_diagonal hM]; exact Finset.sum_union_inter

/-- Submodularity of `matrixSpectralFun Real.sqrt M` on any diagonal matrix `M` (`L5574–5579`). -/
theorem matrixSpectralFun_sqrt_diagonal_isSubmodular [DecidableEq E] {M : Matrix E E ℝ}
    (hM : ∀ i j, i ≠ j → M i j = 0) :
    TauCeti.IsSubmodular (matrixSpectralFun Real.sqrt M) := by
  rw [show matrixSpectralFun Real.sqrt M = fun S ↦ ∑ i ∈ S, Real.sqrt (M i i) from
    funext (matrixSpectralFun_sqrt_diagonal hM)]
  exact TauCeti.isSubmodular_finsetSum fun i ↦ Real.sqrt (M i i)

/-- Monotonicity of `matrixSpectralFun Real.sqrt M` on any diagonal matrix `M` (`L5580–5582`). -/
theorem matrixSpectralFun_sqrt_diagonal_monotone {M : Matrix E E ℝ}
    (hM : ∀ i j, i ≠ j → M i j = 0) : Monotone (matrixSpectralFun Real.sqrt M) := by
  intro S T hST
  rw [matrixSpectralFun_sqrt_diagonal hM S, matrixSpectralFun_sqrt_diagonal hM T]
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ Real.sqrt_nonneg _

/-- Monotonicity of `matrixSpectralFun ϕ M` for any diagonal PSD matrix `M` and `ϕ` satisfying
`ϕ 0 = 0` and `MonotoneOn ϕ (Set.Ici 0)` (`L5580–5582`). -/
theorem matrixSpectralFun_diagonal_monotone {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0)
    (hϕ_mono : MonotoneOn ϕ (Set.Ici 0)) {M : Matrix E E ℝ} (hM_psd : M.PosSemidef)
    (hM_diag : ∀ i j, i ≠ j → M i j = 0) : Monotone (matrixSpectralFun ϕ M) := by
  intro S T hST
  rw [matrixSpectralFun_diagonal ϕ hM_diag S, matrixSpectralFun_diagonal ϕ hM_diag T]
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦
    hϕ0 ▸ hϕ_mono (Set.mem_Ici.mpr le_rfl) (hM_psd.diag_nonneg) (hM_psd.diag_nonneg)

/-- Explicit `8 × 8` specialization of the diagonal principal-submatrix contrast (`L5572–5582`):
for any diagonal matrix `M : Matrix (Fin 8) (Fin 8) ℝ`, `matrixSpectralFun Real.sqrt M` equals
`fun S ↦ ∑ i ∈ S, Real.sqrt (M i i)`, is modular, submodular, and monotone. -/
theorem matrixSpectralFun_sqrt_diagonal_fin_eight {M : Matrix (Fin 8) (Fin 8) ℝ}
    (hM_diag : ∀ i j, i ≠ j → M i j = 0) :
    (∀ S : Finset (Fin 8), matrixSpectralFun Real.sqrt M S = ∑ i ∈ S, Real.sqrt (M i i)) ∧
      (∀ S T : Finset (Fin 8),
        matrixSpectralFun Real.sqrt M (S ∪ T) + matrixSpectralFun Real.sqrt M (S ∩ T) =
          matrixSpectralFun Real.sqrt M S + matrixSpectralFun Real.sqrt M T) ∧
      TauCeti.IsSubmodular (matrixSpectralFun Real.sqrt M) ∧
      Monotone (matrixSpectralFun Real.sqrt M) :=
  ⟨matrixSpectralFun_sqrt_diagonal hM_diag, matrixSpectralFun_sqrt_diagonal_modular hM_diag,
   matrixSpectralFun_sqrt_diagonal_isSubmodular hM_diag,
   matrixSpectralFun_sqrt_diagonal_monotone hM_diag⟩

end DiagonalPrincipalSubmatrix

/-! ### Monotonicity of General PSD Matrix Spectral Functions -/

section GeneralPSDMonotonicity

private lemma sum_comp_eigenvalues_eq_sum_comp_eigenvaluesInc {S : Type*} [Fintype S]
    [DecidableEq S] {M : Matrix S S ℝ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    ∑ i : S, f (hM.eigenvalues i) = ∑ j : Fin (Fintype.card S), f (hM.eigenvaluesInc j) := by
  have h1 : ∑ i : S, f (hM.eigenvalues i) = ∑ k : Fin (Fintype.card S), f (hM.eigenvalues₀ k) :=
    Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl
  have h2 : ∑ j : Fin (Fintype.card S), f (hM.eigenvaluesInc j) =
      ∑ k : Fin (Fintype.card S), f (hM.eigenvalues₀ k) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by simp [Matrix.IsHermitian.eigenvaluesInc_def]
  exact h1.trans h2.symm

private lemma interlaces_congr_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M₁ M₂ : Matrix m m ℝ} {A : Matrix n n ℝ} (heq : M₁ = M₂)
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (hA : A.IsHermitian)
    (h : Interlaces hM₁ hA) : Interlaces hM₂ hA := by subst heq; exact h

/-- **Monotonicity of matrix spectral functions (`L5580–5583`)**: for any PSD matrix
`B : Matrix E E ℝ` whose eigenvalues lie in `[0, ϱ]` and any function `ϕ : ℝ → ℝ` normalized by
`ϕ 0 = 0` and monotone nondecreasing on `[0, ϱ]`, `matrixSpectralFun ϕ B` is monotone under
subset inclusion. -/
theorem matrixSpectralFun_monotone_of_monotoneOn_Icc {E : Type*} [Fintype E] [DecidableEq E]
    {ϕ : ℝ → ℝ} {ϱ : ℝ} (hϕ0 : ϕ 0 = 0) (hϕ_mono : MonotoneOn ϕ (Set.Icc 0 ϱ))
    {B : Matrix E E ℝ} (hB : B.PosSemidef) (hspec : ∀ i, hB.isHermitian.eigenvalues i ≤ ϱ) :
    Monotone (matrixSpectralFun ϕ B) := by
  intro X Y hXY
  by_cases hY : Y.Nonempty
  · have hBX := posSemidef_principalSubmatrix hB X
    have hBY := posSemidef_principalSubmatrix hB Y
    have hBXh := isHermitian_principalSubmatrix hB.isHermitian X
    have hBYh := isHermitian_principalSubmatrix hB.isHermitian Y
    have heig_B_inc : ∀ k, hB.isHermitian.eigenvaluesInc k ≤ ϱ := fun k ↦ by
      simpa [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvaluesInc_def] using
        hspec (Fintype.equivOfCardEq (Fintype.card_fin _) k.rev)
    have hint_BE : Matrix.Interlaces hBYh hB.isHermitian := interlaces_congr_left
      (principalSubmatrix_def B Y).symm _ hBYh hB.isHermitian
      (Matrix.Interlaces.submatrix hB.isHermitian (Function.Embedding.subtype (· ∈ Y)))
    have heig_BY_mem : ∀ j, hBYh.eigenvaluesInc j ∈ Set.Icc 0 ϱ := fun j ↦
      ⟨hBY.eigenvaluesInc_nonneg j, (hint_BE.eigenvaluesInc_le j).trans (heig_B_inc _)⟩
    obtain ⟨y₀, hy₀⟩ := hY
    have hcardY_pos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨⟨y₀, hy₀⟩⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 ϱ :=
      ⟨le_rfl, (hBY.eigenvaluesInc_nonneg ⟨0, hcardY_pos⟩).trans
        (heig_BY_mem ⟨0, hcardY_pos⟩).2⟩
    let f : X ↪ Y := ⟨fun x ↦ ⟨x.1, hXY x.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩
    have hint_XY : Matrix.Interlaces hBXh hBYh := interlaces_congr_left
      (by rw [principalSubmatrix_def, principalSubmatrix_def]; rfl) _ hBXh hBYh
      (Matrix.Interlaces.submatrix hBYh f)
    have hcard : Fintype.card X ≤ Fintype.card Y := hint_XY.card_le
    let g : Fin (Fintype.card X) → Fin (Fintype.card Y) := fun i ↦
      ⟨i.1 + (Fintype.card Y - Fintype.card X), by have := i.2; omega⟩
    have hg_inj : Function.Injective g := fun _ _ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp [g] at hv; omega)
    simp only [matrixSpectralFun_def, hBXh.trace_cfc, hBYh.trace_cfc,
      RCLike.ofReal_real_eq_id, id_eq]
    rw [sum_comp_eigenvalues_eq_sum_comp_eigenvaluesInc hBXh ϕ,
      sum_comp_eigenvalues_eq_sum_comp_eigenvaluesInc hBYh ϕ]
    calc ∑ i : Fin (Fintype.card X), ϕ (hBXh.eigenvaluesInc i)
        ≤ ∑ i : Fin (Fintype.card X), ϕ (hBYh.eigenvaluesInc (g i)) :=
          Finset.sum_le_sum fun i _ ↦ hϕ_mono
            ⟨hBX.eigenvaluesInc_nonneg i, (hint_XY.eigenvaluesInc_le i).trans (heig_BY_mem _).2⟩
            (heig_BY_mem (g i)) (hint_XY.eigenvaluesInc_le i)
      _ = ∑ j ∈ Finset.univ.image g, ϕ (hBYh.eigenvaluesInc j) := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hg_inj h]
      _ ≤ ∑ j : Fin (Fintype.card Y), ϕ (hBYh.eigenvaluesInc j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
            hϕ0 ▸ hϕ_mono h0_mem (heig_BY_mem j) (hBY.eigenvaluesInc_nonneg j)
  · have hYe : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
    have hXe : X = ∅ := Finset.subset_empty.mp (hYe ▸ hXY)
    rw [hXe, hYe]

/-- Global `[0, ∞)` version of `matrixSpectralFun_monotone_of_monotoneOn_Icc` (`L5580–5583`):
for any PSD matrix `B : Matrix E E ℝ` and any `ϕ : ℝ → ℝ` with `ϕ 0 = 0` and
`MonotoneOn ϕ (Set.Ici 0)`, `matrixSpectralFun ϕ B` is monotone under subset inclusion. -/
theorem matrixSpectralFun_monotone_of_monotoneOn_Ici {E : Type*}
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) (hϕ_mono : MonotoneOn ϕ (Set.Ici 0))
    {B : Matrix E E ℝ} (hB : B.PosSemidef) : Monotone (matrixSpectralFun ϕ B) := by
  intro X Y hXY
  classical
  have hBX := posSemidef_principalSubmatrix hB X
  have hBY := posSemidef_principalSubmatrix hB Y
  have hBXh := isHermitian_principalSubmatrix hB.isHermitian X
  have hBYh := isHermitian_principalSubmatrix hB.isHermitian Y
  let f : X ↪ Y := ⟨fun x ↦ ⟨x.1, hXY x.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩
  have hint_XY : Matrix.Interlaces hBXh hBYh := interlaces_congr_left
    (by rw [principalSubmatrix_def, principalSubmatrix_def]; rfl) _ hBXh hBYh
    (Matrix.Interlaces.submatrix hBYh f)
  have hcard : Fintype.card X ≤ Fintype.card Y := hint_XY.card_le
  let g : Fin (Fintype.card X) → Fin (Fintype.card Y) := fun i ↦
    ⟨i.1 + (Fintype.card Y - Fintype.card X), by have := i.2; omega⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp [g] at hv; omega)
  simp only [matrixSpectralFun_def, hBXh.trace_cfc, hBYh.trace_cfc,
    RCLike.ofReal_real_eq_id, id_eq]
  rw [sum_comp_eigenvalues_eq_sum_comp_eigenvaluesInc hBXh ϕ,
    sum_comp_eigenvalues_eq_sum_comp_eigenvaluesInc hBYh ϕ]
  calc ∑ i : Fin (Fintype.card X), ϕ (hBXh.eigenvaluesInc i)
      ≤ ∑ i : Fin (Fintype.card X), ϕ (hBYh.eigenvaluesInc (g i)) :=
        Finset.sum_le_sum fun i _ ↦ hϕ_mono
          (Set.mem_Ici.mpr (hBX.eigenvaluesInc_nonneg i))
          (Set.mem_Ici.mpr (hBY.eigenvaluesInc_nonneg (g i)))
          (hint_XY.eigenvaluesInc_le i)
    _ = ∑ j ∈ Finset.univ.image g, ϕ (hBYh.eigenvaluesInc j) := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ hg_inj h]
    _ ≤ ∑ j : Fin (Fintype.card Y), ϕ (hBYh.eigenvaluesInc j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
          hϕ0 ▸ hϕ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hBY.eigenvaluesInc_nonneg j))
            (hBY.eigenvaluesInc_nonneg j)

/-- Non-diagonal PSD bounded-spectrum monotonicity witness (`L5580–5583`): constructs a concrete
non-diagonal `2 × 2` PSD matrix `B` and `ϕ(x) = x(1 - x)` which is normalized (`ϕ 0 = 0`) and
monotone on `[0, 1 / 2]` (containing all eigenvalues of `B`), yet not monotone on `[0, ∞)`,
giving `Monotone (matrixSpectralFun ϕ B)`. -/
theorem matrixSpectralFun_monotone_nonDiagonal_witness :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (ϕ : ℝ → ℝ),
      B 0 1 ≠ 0 ∧ B.PosSemidef ∧ ϕ 0 = 0 ∧ MonotoneOn ϕ (Set.Icc 0 (1 / 2)) ∧
        ¬ MonotoneOn ϕ (Set.Ici 0) ∧ Monotone (matrixSpectralFun ϕ B) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 6, 1 / 12], ![1 / 12, 1 / 6]]
  let ϕ : ℝ → ℝ := fun x ↦ x * (1 - x)
  have hB_symm : B.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> rfl
  have hB_psd : B.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨hB_symm, fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, B, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have h_sub_symm : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      hB_symm.eq]
  have h_sub_psd : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨h_sub_symm, fun x ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, B, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hspec : ∀ i : Fin 2, hB_psd.isHermitian.eigenvalues i ≤ 1 / 2 := fun i ↦ by
    let v : Fin 2 → ℝ := fun j ↦ (hB_psd.isHermitian.eigenvectorBasis i) j
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hn := congrArg (· ^ 2) (hB_psd.isHermitian.eigenvectorBasis.orthonormal.1 i)
      rw [one_pow, EuclideanSpace.norm_sq_eq] at hn
      simp only [Real.norm_eq_abs, pow_two] at hn
      simpa [dotProduct, v, Fin.sum_univ_two] using hn
    have hv_eig : B *ᵥ v = hB_psd.isHermitian.eigenvalues i • v := by
      have hlin := hB_psd.isHermitian.mulVec_eigenvectorBasis i
      simpa [v] using hlin
    have hq := (posSemidef_iff_dotProduct_mulVec.mp h_sub_psd).2 v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_eig] at hq
    rw [hv_norm, mul_one, mul_one] at hq
    linarith
  have hϕ_mono : MonotoneOn ϕ (Set.Icc 0 (1 / 2)) := fun x hx y hy hxy ↦ by
    dsimp only [ϕ]
    have h1 : 0 ≤ 1 - x - y := by linarith [hx.2, hy.2]
    nlinarith
  have hϕ_not : ¬ MonotoneOn ϕ (Set.Ici 0) := fun h ↦ by
    have hle := h (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 0))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num)
    norm_num [ϕ] at hle
  refine ⟨B, ϕ, by norm_num [B], hB_psd, by norm_num [ϕ], hϕ_mono, hϕ_not,
    matrixSpectralFun_monotone_of_monotoneOn_Icc (by norm_num [ϕ]) hϕ_mono hB_psd hspec⟩

end GeneralPSDMonotonicity

end Papers.arxiv_2605_29448
