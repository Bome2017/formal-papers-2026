module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Yusuf Tahir, "Dealing with
   locality in QAOA", arXiv:2606.14447, https://arxiv.org/abs/2606.14447. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Local Qubit Algebras, Minimal Operator Supports, and Pauli Algebra

This module sets up the finite-qubit Hilbert space `QubitSpace V` and operator algebra
`QubitOp V` on an arbitrary finite vertex set `V` for the formalization of
Mithilesh Kumar and Yusuf Tahir, *"Dealing with locality in QAOA"* (`arXiv:2606.14447`).

We reuse `TauCeti.QuantumSpin.inclusion` and `Cslib.Quantum.{pauliX, pauliY, pauliZ}` to build:

## Main definitions

* `QubitSpace`, `QubitOp`: the `2^|V|`-dimensional qubit Hilbert space and its matrix algebra.
* `embed`: the unital `⋆`-algebra inclusion `Matrix (S → Bool) (S → Bool) ℂ →⋆ₐ[ℂ] QubitOp V`.
* `SupportedOn`: predicate asserting that an operator acts trivially outside `S : Finset V`.
* `opSupport`: the unique minimum support `Finset V` of an operator `O : QubitOp V`.
* `siteOp`, `pauliXAt`, `pauliYAt`, `pauliZAt`: single-qubit operator embeddings.
* `uniformState`, `productState`, `productDensityMatrix`: product states on `V`.

## Main results

* `opSupport_subset_iff`: `opSupport O ⊆ S ↔ SupportedOn S O`.
* `commute_of_disjoint_opSupport`: operators with disjoint supports commute.
* `exp_smul_of_mul_self_eq_one`, `exp_neg_I_smul_mem_unitaryGroup`: exact Euler expansion for
  involutions and unitarity of Hermitian exponentials.
* `trace_productDensityMatrix_mul_of_disjoint`: expectation factorization across disjoint
  supports for product density matrices.
-/

public section

noncomputable section

open Complex Finset Matrix NormedSpace
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_14447

section CoreTypes

variable {V : Type*}

/-- The computational-basis Hilbert space `ℂ^(V → Bool)` of a qubit register indexed by `V`. -/
abbrev QubitSpace (V : Type*) := EuclideanSpace ℂ (V → Bool)

/-- The operator algebra `M_{2^|V|}(ℂ)` on the qubit register indexed by `V`. -/
abbrev QubitOp (V : Type*) := Matrix (V → Bool) (V → Bool) ℂ

/-- The commutator `[A, B] = A * B - B * A` of two operators on `V`. -/
def commutator [Fintype V] [DecidableEq V] (A B : QubitOp V) : QubitOp V := A * B - B * A

/-- Expansion of `commutator A B` as `A * B - B * A`. -/
theorem commutator_eq [Fintype V] [DecidableEq V] (A B : QubitOp V) :
    commutator A B = A * B - B * A := by
  rfl

/-- `[A, B] = 0` if and only if `A` and `B` commute. -/
theorem commutator_eq_zero_iff [Fintype V] [DecidableEq V] {A B : QubitOp V} :
    commutator A B = 0 ↔ Commute A B :=
  sub_eq_zero

/-- The commutator is additive in the first argument. -/
theorem commutator_add_left [Fintype V] [DecidableEq V] (A B C : QubitOp V) :
    commutator (A + B) C = commutator A C + commutator B C := by
  simp only [commutator, add_mul, mul_add]
  abel

/-- The commutator is additive in the second argument. -/
theorem commutator_add_right [Fintype V] [DecidableEq V] (A B C : QubitOp V) :
    commutator A (B + C) = commutator A B + commutator A C := by
  simp only [commutator, add_mul, mul_add]
  abel

end CoreTypes

section EmbeddingAndSupport

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical equivalence between configurations on `Finset.univ` and `V → Bool`. -/
private def univConfigEquiv : (({x : V // x ∈ (Finset.univ : Finset V)}) → Bool) ≃ (V → Bool) :=
  Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ) (Equiv.refl Bool)

/-- Reindexing isomorphism `Matrix (univ → Bool) (univ → Bool) ℂ ≃⋆ₐ[ℂ] QubitOp V`. -/
private def univMatrixStarEquiv :
    Matrix (({x : V // x ∈ (Finset.univ : Finset V)}) → Bool)
      (({x : V // x ∈ (Finset.univ : Finset V)}) → Bool) ℂ ≃⋆ₐ[ℂ] QubitOp V where
  toFun M := M.submatrix univConfigEquiv.symm univConfigEquiv.symm
  invFun M := M.submatrix univConfigEquiv univConfigEquiv
  left_inv M := by ext σ τ; simp
  right_inv M := by ext σ τ; simp
  map_mul' A B := by rw [Matrix.submatrix_mul_equiv]
  map_add' A B := by ext σ τ; rfl
  map_smul' c A := by ext σ τ; rfl
  map_star' A := by ext σ τ; simp [star_eq_conjTranspose]

/-- Embedding of an operator acting on a subsystem `S ⊆ V` into the full register `V` by tensoring
with the identity on `V \ S`. Built directly on `TauCeti.QuantumSpin.inclusion`. -/
def embed (S : Finset V) : Matrix (S → Bool) (S → Bool) ℂ →⋆ₐ[ℂ] QubitOp V :=
  (univMatrixStarEquiv (V := V)).toStarAlgHom.comp
    (TauCeti.QuantumSpin.inclusion (S := Bool) (R := ℂ) (Finset.subset_univ S))

/-- Explicit entrywise formula for `embed S A`: entries match `A` restricted to `S` whenever the
configurations agree off `S`, and vanish otherwise. -/
theorem embed_apply (S : Finset V) (A : Matrix (S → Bool) (S → Bool) ℂ) (σ τ : V → Bool) :
    embed S A σ τ =
      if ∀ v ∉ S, σ v = τ v then A (fun i ↦ σ i.1) (fun i ↦ τ i.1) else 0 := by
  change (TauCeti.QuantumSpin.inclusion (S := Bool) (R := ℂ) (Finset.subset_univ S) A)
    (univConfigEquiv.symm σ) (univConfigEquiv.symm τ) = _
  rw [TauCeti.QuantumSpin.inclusion_apply]
  have hcond :
      (∀ i : {x : V // x ∈ (Finset.univ : Finset V)},
        (i : V) ∉ S → univConfigEquiv.symm σ i = univConfigEquiv.symm τ i) ↔
      (∀ v ∉ S, σ v = τ v) := by
    constructor
    · intro h v hv
      exact h ⟨v, Finset.mem_univ v⟩ hv
    · intro h i hi
      exact h i.1 hi
  refine if_congr hcond ?_ rfl
  congr 1

/-- `embed S` is injective. -/
theorem embed_injective (S : Finset V) : Function.Injective (embed S) :=
  univMatrixStarEquiv.injective.comp (TauCeti.QuantumSpin.inclusion_injective _)

/-- `embed S` is continuous. -/
@[fun_prop]
theorem continuous_embed (S : Finset V) : Continuous (embed S) := by
  refine continuous_matrix fun σ τ ↦ ?_
  simp_rw [embed_apply]
  split_ifs
  · exact continuous_id.matrix_elem _ _
  · exact continuous_const

/-- `embed` commutes with the matrix exponential: `exp (embed S A) = embed S (exp A)`. -/
theorem exp_embed (S : Finset V) (A : Matrix (S → Bool) (S → Bool) ℂ) :
    exp (embed S A) = embed S (exp A) :=
  (map_exp_of_mem_ball (𝕂 := ℂ) (embed S).toAlgHom (continuous_embed S) A
    (by simp [expSeries_radius_eq_top])).symm

/-- Transitivity of local-algebra inclusions into the full register. -/
theorem embed_inclusion {S T : Finset V} (hST : S ⊆ T)
    (A : Matrix (S → Bool) (S → Bool) ℂ) :
    embed T (TauCeti.QuantumSpin.inclusion hST A) = embed S A := by
  ext σ τ
  change (TauCeti.QuantumSpin.inclusion (Finset.subset_univ T)
    (TauCeti.QuantumSpin.inclusion hST A))
    (univConfigEquiv.symm σ) (univConfigEquiv.symm τ) =
    (TauCeti.QuantumSpin.inclusion (Finset.subset_univ S) A)
    (univConfigEquiv.symm σ) (univConfigEquiv.symm τ)
  rw [TauCeti.QuantumSpin.inclusion_inclusion]

/-- Operators embedded on disjoint subsets of qubits commute. -/
theorem commute_embed_of_disjoint {S T : Finset V} (hd : Disjoint S T)
    (A : Matrix (S → Bool) (S → Bool) ℂ) (B : Matrix (T → Bool) (T → Bool) ℂ) :
    Commute (embed S A) (embed T B) := by
  have hc := TauCeti.QuantumSpin.commute_inclusion_inclusion
    (Finset.subset_univ S) (Finset.subset_univ T) hd A B
  exact hc.map (univMatrixStarEquiv (V := V)).toStarAlgHom

/-- Entrywise product formula for operators embedded on disjoint subsets. -/
theorem embed_mul_embed_apply {S T : Finset V} (hd : Disjoint S T)
    (A : Matrix (S → Bool) (S → Bool) ℂ) (B : Matrix (T → Bool) (T → Bool) ℂ)
    (σ τ : V → Bool) :
    (embed S A * embed T B) σ τ =
      if ∀ v, v ∉ S → v ∉ T → σ v = τ v then
        A (fun i ↦ σ i.1) (fun i ↦ τ i.1) * B (fun j ↦ σ j.1) (fun j ↦ τ j.1)
      else 0 := by
  let ρ : V → Bool := fun v ↦ if v ∈ S then τ v else σ v
  have hρS : (fun i : S ↦ ρ i.1) = (fun i : S ↦ τ i.1) := by
    ext i; simp [ρ, i.2]
  have hρT : (fun j : T ↦ ρ j.1) = (fun j : T ↦ σ j.1) := by
    ext j; simp [ρ, Finset.disjoint_right.1 hd j.2]
  have hσρ : ∀ v ∉ S, σ v = ρ v := fun v hv ↦ by simp [ρ, hv]
  have hρτ : (∀ v ∉ T, ρ v = τ v) ↔ (∀ v, v ∉ S → v ∉ T → σ v = τ v) := by
    refine ⟨fun h v hvS hvT ↦ by simpa [ρ, hvS] using h v hvT, fun h v hvT ↦ ?_⟩
    by_cases hvS : v ∈ S
    · simp [ρ, hvS]
    · simpa [ρ, hvS] using h v hvS hvT
  rw [Matrix.mul_apply, Finset.sum_eq_single ρ]
  · simp only [embed_apply, eq_true hσρ, ↓reduceIte, hρS, hρT, mul_ite, mul_zero]
    exact if_congr hρτ rfl rfl
  · intro ρ' _ hne
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hne
    simp only [embed_apply]
    by_cases hvS : v ∈ S
    · have hnot : ¬∀ w ∉ T, ρ' w = τ w := fun h' ↦
        hv (by simpa [ρ, hvS] using h' v (Finset.disjoint_left.1 hd hvS))
      simp only [hnot, ↓reduceIte, mul_zero]
    · have hnot : ¬∀ w ∉ S, σ w = ρ' w := fun h' ↦
        hv (by simpa [ρ, hvS] using (h' v hvS).symm)
      simp only [hnot, ↓reduceIte, zero_mul]
  · simp

/-- An operator `O` is **supported on** a subset `S ⊆ V` if it lies in the image of `embed S`,
i.e., it acts as the identity on all qubits outside `S`. -/
def SupportedOn (S : Finset V) (O : QubitOp V) : Prop :=
  ∃ A : Matrix (S → Bool) (S → Bool) ℂ, embed S A = O

/-- Entrywise characterization of `SupportedOn S O`. -/
theorem supportedOn_iff_entries (S : Finset V) (O : QubitOp V) :
    SupportedOn S O ↔
      (∀ σ τ : V → Bool, (∃ v ∉ S, σ v ≠ τ v) → O σ τ = 0) ∧
      (∀ σ τ σ' τ' : V → Bool,
        (∀ v ∈ S, σ v = σ' v) → (∀ v ∈ S, τ v = τ' v) →
        (∀ v ∉ S, σ v = τ v) → (∀ v ∉ S, σ' v = τ' v) → O σ τ = O σ' τ') := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨?_, ?_⟩
    · intro σ τ ⟨v, hvS, hne⟩
      rw [embed_apply]
      have hnot : ¬∀ w ∉ S, σ w = τ w := fun h ↦ hne (h v hvS)
      simp [hnot]
    · intro σ τ σ' τ' hσ hτ hστ hστ'
      simp only [embed_apply, eq_true hστ, eq_true hστ', ↓reduceIte]
      congr 1
      · ext i; exact hσ i.1 i.2
      · ext i; exact hτ i.1 i.2
  · rintro ⟨hzero, hindep⟩
    refine ⟨Matrix.of fun σ₀ τ₀ ↦
      O (fun v ↦ if hv : v ∈ S then σ₀ ⟨v, hv⟩ else false)
        (fun v ↦ if hv : v ∈ S then τ₀ ⟨v, hv⟩ else false), ?_⟩
    ext σ τ
    rw [embed_apply]
    split_ifs with h
    · apply hindep
      · intro v hv; simp [hv]
      · intro v hv; simp [hv]
      · intro v hv; simp [hv]
      · exact h
    · push Not at h
      exact (hzero σ τ h).symm

/-- Every embedded operator is supported on its domain `S`. -/
theorem supportedOn_embed (S : Finset V) (A : Matrix (S → Bool) (S → Bool) ℂ) :
    SupportedOn S (embed S A) :=
  ⟨A, rfl⟩

/-- Every operator is supported on `Finset.univ`. -/
theorem supportedOn_univ (O : QubitOp V) : SupportedOn Finset.univ O := by
  refine ⟨O.submatrix univConfigEquiv univConfigEquiv, ?_⟩
  ext σ τ
  have htriv : ∀ v ∉ (Finset.univ : Finset V), σ v = τ v :=
    fun v hv ↦ (hv (Finset.mem_univ v)).elim
  simp only [embed_apply, eq_true htriv, ↓reduceIte, Matrix.submatrix_apply]
  rfl

/-- Support containment is monotone in the region `S`. -/
theorem SupportedOn.mono {S T : Finset V} {O : QubitOp V} (hST : S ⊆ T)
    (hO : SupportedOn S O) : SupportedOn T O := by
  rcases hO with ⟨A, rfl⟩
  exact ⟨TauCeti.QuantumSpin.inclusion hST A, embed_inclusion hST A⟩

/-- Support containment is closed under binary intersection. -/
theorem SupportedOn.inter {S₁ S₂ : Finset V} {O : QubitOp V}
    (h₁ : SupportedOn S₁ O) (h₂ : SupportedOn S₂ O) : SupportedOn (S₁ ∩ S₂) O := by
  rw [supportedOn_iff_entries] at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · intro σ τ ⟨v, hv, hne⟩
    rw [Finset.mem_inter, not_and_or] at hv
    rcases hv with hv₁ | hv₂
    · exact h₁.1 σ τ ⟨v, hv₁, hne⟩
    · exact h₂.1 σ τ ⟨v, hv₂, hne⟩
  · intro σ τ σ' τ' hσ hτ hστ hστ'
    let σt : V → Bool := fun v ↦
      if v ∈ S₂ then σ v else σ' v
    let τt : V → Bool := fun v ↦
      if v ∈ S₂ then τ v else τ' v
    have hstep1 : O σ τ = O σt τt := by
      apply h₂.2
      · intro v hv; simp [σt, hv]
      · intro v hv; simp [τt, hv]
      · intro v hv; exact hστ v (fun hmem ↦ hv (Finset.mem_inter.1 hmem).2)
      · intro v hv
        simp only [σt, τt, hv, ↓reduceIte]
        exact hστ' v (fun hmem ↦ hv (Finset.mem_inter.1 hmem).2)
    have hstep2 : O σt τt = O σ' τ' := by
      apply h₁.2
      · intro v hv
        by_cases hv₂ : v ∈ S₂
        · simp only [σt, hv₂, ↓reduceIte]
          exact hσ v (Finset.mem_inter.2 ⟨hv, hv₂⟩)
        · simp [σt, hv₂]
      · intro v hv
        by_cases hv₂ : v ∈ S₂
        · simp only [τt, hv₂, ↓reduceIte]
          exact hτ v (Finset.mem_inter.2 ⟨hv, hv₂⟩)
        · simp [τt, hv₂]
      · intro v hv
        by_cases hv₂ : v ∈ S₂
        · simp only [σt, τt, hv₂, ↓reduceIte]
          exact hστ v (fun hmem ↦ hv (Finset.mem_inter.1 hmem).1)
        · simp only [σt, τt, hv₂, ↓reduceIte]
          exact hστ' v (fun hmem ↦ hv (Finset.mem_inter.1 hmem).1)
      · intro v hv
        exact hστ' v (fun hmem ↦ hv (Finset.mem_inter.1 hmem).1)
    exact hstep1.trans hstep2

/-- Closure of `SupportedOn S` under the identity operator. -/
theorem supportedOn_one (S : Finset V) : SupportedOn S (1 : QubitOp V) :=
  ⟨1, map_one (embed S)⟩

/-- Closure of `SupportedOn S` under zero. -/
theorem supportedOn_zero (S : Finset V) : SupportedOn S (0 : QubitOp V) :=
  ⟨0, map_zero (embed S)⟩

/-- Closure of `SupportedOn S` under scalar multiplication. -/
theorem SupportedOn.smul {S : Finset V} {O : QubitOp V} (c : ℂ) (hO : SupportedOn S O) :
    SupportedOn S (c • O) := by
  rcases hO with ⟨A, rfl⟩
  exact ⟨c • A, map_smul (embed S) c A⟩

/-- Closure of `SupportedOn S` under negation. -/
theorem SupportedOn.neg {S : Finset V} {O : QubitOp V} (hO : SupportedOn S O) :
    SupportedOn S (-O) := by
  rcases hO with ⟨A, rfl⟩
  exact ⟨-A, map_neg (embed S) A⟩

/-- Closure of `SupportedOn S` under addition. -/
theorem SupportedOn.add {S : Finset V} {A B : QubitOp V}
    (hA : SupportedOn S A) (hB : SupportedOn S B) : SupportedOn S (A + B) := by
  rcases hA with ⟨A₀, rfl⟩
  rcases hB with ⟨B₀, rfl⟩
  exact ⟨A₀ + B₀, map_add (embed S) A₀ B₀⟩

/-- Closure of `SupportedOn S` under subtraction. -/
theorem SupportedOn.sub {S : Finset V} {A B : QubitOp V}
    (hA : SupportedOn S A) (hB : SupportedOn S B) : SupportedOn S (A - B) := by
  rcases hA with ⟨A₀, rfl⟩
  rcases hB with ⟨B₀, rfl⟩
  exact ⟨A₀ - B₀, map_sub (embed S) A₀ B₀⟩

/-- Closure of `SupportedOn S` under multiplication. -/
theorem SupportedOn.mul {S : Finset V} {A B : QubitOp V}
    (hA : SupportedOn S A) (hB : SupportedOn S B) : SupportedOn S (A * B) := by
  rcases hA with ⟨A₀, rfl⟩
  rcases hB with ⟨B₀, rfl⟩
  exact ⟨A₀ * B₀, map_mul (embed S) A₀ B₀⟩

/-- Closure of `SupportedOn S` under conjugate transpose. -/
theorem SupportedOn.conjTranspose {S : Finset V} {O : QubitOp V} (hO : SupportedOn S O) :
    SupportedOn S Oᴴ := by
  rcases hO with ⟨A, rfl⟩
  exact ⟨Aᴴ, map_star (embed S) A⟩

/-- Closure of `SupportedOn S` under matrix exponential. -/
theorem SupportedOn.exp {S : Finset V} {O : QubitOp V} (hO : SupportedOn S O) :
    SupportedOn S (NormedSpace.exp O) := by
  rcases hO with ⟨A, rfl⟩
  exact ⟨NormedSpace.exp A, (exp_embed S A).symm⟩

/-- Closure of `SupportedOn S` under finite sums. -/
theorem supportedOn_sum {ι : Type*} (s : Finset ι) (S : Finset V) (f : ι → QubitOp V)
    (hf : ∀ i ∈ s, SupportedOn S (f i)) : SupportedOn S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using supportedOn_zero S
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closure of `SupportedOn S` under list products. -/
theorem supportedOn_list_prod (S : Finset V) (l : List (QubitOp V))
    (hl : ∀ U ∈ l, SupportedOn S U) : SupportedOn S l.prod := by
  induction l with
  | nil => exact supportedOn_one S
  | cons U rest ih =>
    rw [List.prod_cons]
    exact (hl U (List.mem_cons_self ..)).mul (ih fun W hW ↦ hl W (List.mem_cons_of_mem _ hW))

/-- Operators supported on disjoint subsets commute. -/
theorem SupportedOn.commute_of_disjoint {S T : Finset V} {A B : QubitOp V}
    (hd : Disjoint S T) (hA : SupportedOn S A) (hB : SupportedOn T B) : Commute A B := by
  rcases hA with ⟨A₀, rfl⟩
  rcases hB with ⟨B₀, rfl⟩
  exact commute_embed_of_disjoint hd A₀ B₀

/-- Operators supported on distinct singletons commute. -/
theorem commute_of_supportedOn_singleton_ne {u v : V} (huv : u ≠ v) {A B : QubitOp V}
    (hA : SupportedOn {u} A) (hB : SupportedOn {v} B) : Commute A B :=
  hA.commute_of_disjoint (Finset.disjoint_singleton.2 huv) hB

/-- Closure of `unitaryGroup` under commuting finite products. -/
theorem noncommProd_mem_unitaryGroup {ι : Type*} (s : Finset ι) (f : ι → QubitOp V)
    (hcomm : (s : Set ι).Pairwise (Function.onFun Commute f))
    (hf : ∀ i ∈ s, f i ∈ unitaryGroup (V → Bool) ℂ) :
    s.noncommProd f hcomm ∈ unitaryGroup (V → Bool) ℂ :=
  Finset.noncommProd_induction s f hcomm (fun U ↦ U ∈ unitaryGroup (V → Bool) ℂ)
    (fun _ _ hA hB ↦ Submonoid.mul_mem _ hA hB) (Submonoid.one_mem _) hf

/-- Conjugating an operator `O` supported on `R` by a unitary `U` supported on a disjoint region `T`
leaves `O` invariant. -/
theorem conj_unitary_eq_self_of_disjoint {R T : Finset V} {O U : QubitOp V}
    (hU : U ∈ unitaryGroup (V → Bool) ℂ) (hd : Disjoint R T)
    (hO : SupportedOn R O) (hUT : SupportedOn T U) :
    Uᴴ * O * U = O := by
  have hcomm : Commute O U := hO.commute_of_disjoint hd hUT
  have hU_mul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').1 hU
  calc
    Uᴴ * O * U = Uᴴ * (O * U) := by rw [Matrix.mul_assoc]
    _ = Uᴴ * (U * O) := by rw [hcomm.eq]
    _ = (Uᴴ * U) * O := by rw [← Matrix.mul_assoc]
    _ = O := by rw [hU_mul, Matrix.one_mul]

/-- Conjugating an operator `O` supported on `R` by an operator `U` supported on `T` produces an
operator supported on `R ∪ T`. -/
theorem SupportedOn.conj_subset_union {R T : Finset V} {O U : QubitOp V}
    (hO : SupportedOn R O) (hU : SupportedOn T U) :
    SupportedOn (R ∪ T) (Uᴴ * O * U) :=
  ((hU.mono Finset.subset_union_right).conjTranspose.mul
    (hO.mono Finset.subset_union_left)).mul (hU.mono Finset.subset_union_right)

/-- The **minimal support** `opSupport O ⊆ V` of an operator `O : QubitOp V`: the set of qubits on
which `O` acts nontrivially. -/
def opSupport (O : QubitOp V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ ¬ SupportedOn (Finset.univ.erase v) O

/-- Characterization of membership in `opSupport O`. -/
theorem mem_opSupport_iff {O : QubitOp V} {v : V} :
    v ∈ opSupport O ↔ ¬ SupportedOn (Finset.univ.erase v) O := by
  classical
  simp [opSupport]

/-- Every operator `O` is supported on its minimal support `opSupport O`. -/
theorem supportedOn_opSupport (O : QubitOp V) : SupportedOn (opSupport O) O := by
  have haux : ∀ s : Finset V,
      (∀ v ∈ s, SupportedOn (Finset.univ.erase v) O) →
      SupportedOn (Finset.univ \ s) O := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      simpa using supportedOn_univ O
    | @insert a s ha ih =>
      intro h
      have h1 : SupportedOn (Finset.univ \ s) O :=
        ih fun v hv ↦ h v (Finset.mem_insert_of_mem hv)
      have h2 : SupportedOn (Finset.univ.erase a) O :=
        h a (Finset.mem_insert_self a s)
      have heq : (Finset.univ \ s) ∩ Finset.univ.erase a = Finset.univ \ insert a s := by
        ext v
        simp [and_comm, not_or]
      rw [← heq]
      exact h1.inter h2
  have hcomp : Finset.univ \ (Finset.univ \ opSupport O) = opSupport O := by
    ext v; simp
  rw [← hcomp]
  apply haux
  intro v hv
  have hnot : v ∉ opSupport O := (Finset.mem_sdiff.1 hv).2
  exact not_not.1 (mt mem_opSupport_iff.2 hnot)

/-- Universal property of minimal support: `opSupport O ⊆ S ↔ SupportedOn S O`. -/
theorem opSupport_subset_iff (O : QubitOp V) (S : Finset V) :
    opSupport O ⊆ S ↔ SupportedOn S O := by
  constructor
  · intro h
    exact (supportedOn_opSupport O).mono h
  · intro hS v hv
    by_contra hvS
    have hsub : S ⊆ Finset.univ.erase v := by
      intro w hw
      exact Finset.mem_erase.2 ⟨fun hweq ↦ hvS (hweq ▸ hw), Finset.mem_univ w⟩
    exact (mem_opSupport_iff.1 hv) (hS.mono hsub)

/-- Operators with disjoint minimal supports commute. -/
theorem commute_of_disjoint_opSupport {A B : QubitOp V}
    (hd : Disjoint (opSupport A) (opSupport B)) : Commute A B :=
  (supportedOn_opSupport A).commute_of_disjoint hd (supportedOn_opSupport B)

/-- If `O` fails to commute with an operator supported on `{v}`, then `v ∈ opSupport O`. -/
theorem mem_opSupport_of_not_commute {O A : QubitOp V} {v : V}
    (hA : SupportedOn {v} A) (hnc : ¬ Commute O A) : v ∈ opSupport O := by
  rw [mem_opSupport_iff]
  intro hO
  apply hnc
  exact hO.commute_of_disjoint (Finset.disjoint_singleton_right.2 (Finset.notMem_erase v _)) hA

end EmbeddingAndSupport

section ExponentialAndUnitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exponential of a scalar multiple of an idempotent matrix `P * P = P`:
`exp (c • P) = 1 + (Complex.exp c - 1) • P`. -/
theorem exp_smul_of_mul_self_eq_self {P : Matrix ι ι ℂ} (hP : P * P = P) (c : ℂ) :
    exp (c • P) = 1 + (Complex.exp c - 1) • P := by
  have hpow : ∀ n : ℕ, (c • P) ^ (n + 1) = c ^ (n + 1) • P := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, smul_mul_smul_comm, hP, ← pow_succ]
  have hterm : ∀ n : ℕ,
      (((n + 1).factorial : ℂ)⁻¹ • (c • P) ^ (n + 1)) =
        ((((n + 1).factorial : ℂ)⁻¹ * c ^ (n + 1)) • P) := by
    intro n
    rw [hpow, smul_smul]
  have hsum_c : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * c ^ n)) (Complex.exp c) := by
    have h := NormedSpace.expSeries_div_hasSum_exp c
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [div_eq_inv_mul, mul_comm] using h
  have hsum_shift :
      HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℂ)⁻¹ * c ^ (n + 1))) (Complex.exp c - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 hsum_c
    simpa using h
  have hsum_mat :
      HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℂ)⁻¹ • (c • P) ^ (n + 1)))
        ((Complex.exp c - 1) • P) := by
    have h := hsum_shift.smul_const P
    simpa [hterm] using h
  have hexp_mat :
      HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (c • P) ^ n)) (exp (c • P)) := by
    have h : HasSum (fun n ↦ expSeries ℂ (Matrix ι ι ℂ) n fun _ ↦ c • P)
        ((expSeries ℂ (Matrix ι ι ℂ)).sum (c • P)) :=
      (expSeries ℂ (Matrix ι ι ℂ)).hasSum (by simp [expSeries_radius_eq_top])
    rw [← NormedSpace.exp_eq_expSeries_sum (𝕂 := ℂ)] at h
    simpa only [NormedSpace.expSeries_apply_eq] using h
  have hexp_split :
      HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℂ)⁻¹ • (c • P) ^ (n + 1)))
        (exp (c • P) - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 hexp_mat
    simpa using h
  exact sub_eq_iff_eq_add'.1 (hexp_split.unique hsum_mat)

/-- Exact exponential formula for an involution `H * H = 1`:
`exp (z • H) = ((Complex.exp z + Complex.exp (-z)) / 2) • 1 +
  ((Complex.exp z - Complex.exp (-z)) / 2) • H`. -/
theorem exp_smul_of_mul_self_eq_one {H : Matrix ι ι ℂ} (hH : H * H = 1) (z : ℂ) :
    exp (z • H) =
      ((Complex.exp z + Complex.exp (-z)) / 2) • (1 : Matrix ι ι ℂ) +
        ((Complex.exp z - Complex.exp (-z)) / 2) • H := by
  let Pp : Matrix ι ι ℂ := (2 : ℂ)⁻¹ • (1 + H)
  let Pm : Matrix ι ι ℂ := (2 : ℂ)⁻¹ • (1 - H)
  have hPp_sq : Pp * Pp = Pp := by
    dsimp [Pp]
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, hH]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hPm_sq : Pm * Pm = Pm := by
    dsimp [Pm]
    rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, hH]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hPpPm : Pp * Pm = 0 := by
    dsimp [Pp, Pm]
    rw [smul_mul_smul_comm, add_mul, mul_sub, mul_sub, hH]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hPmPp : Pm * Pp = 0 := by
    dsimp [Pp, Pm]
    rw [smul_mul_smul_comm, sub_mul, mul_add, mul_add, hH]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hdecomp : z • H = z • Pp + (-z) • Pm := by
    ext i j
    simp only [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute (z • Pp) ((-z) • Pm) := by
    change (z • Pp) * ((-z) • Pm) = ((-z) • Pm) * (z • Pp)
    calc
      (z • Pp) * ((-z) • Pm) = (z * (-z)) • (Pp * Pm) := smul_mul_smul_comm ..
      _ = 0 := by rw [hPpPm, smul_zero]
      _ = ((-z) * z) • (Pm * Pp) := by rw [hPmPp, smul_zero]
      _ = ((-z) • Pm) * (z • Pp) := (smul_mul_smul_comm ..).symm
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm,
    exp_smul_of_mul_self_eq_self hPp_sq z, exp_smul_of_mul_self_eq_self hPm_sq (-z)]
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, hPpPm, smul_zero, add_zero]
  simp only [Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Euler expansion for `exp ((-I * θ) • H)` when `H * H = 1`:
`exp ((-I * θ) • H) = Complex.cos θ • 1 - (I * Complex.sin θ) • H`. -/
theorem exp_neg_I_mul_of_mul_self_eq_one {H : Matrix ι ι ℂ} (hH : H * H = 1) (θ : ℂ) :
    exp ((-Complex.I * θ) • H) =
      Complex.cos θ • (1 : Matrix ι ι ℂ) - (Complex.I * Complex.sin θ) • H := by
  rw [exp_smul_of_mul_self_eq_one hH (-Complex.I * θ)]
  have hcos : (Complex.exp (-Complex.I * θ) + Complex.exp (-(-Complex.I * θ))) / 2 =
      Complex.cos θ := by
    rw [Complex.cos]
    have h1 : -(-Complex.I * θ) = θ * Complex.I := by ring
    have h2 : -Complex.I * θ = -θ * Complex.I := by ring
    rw [h1, h2, add_comm]
  have hsin : (Complex.exp (-Complex.I * θ) - Complex.exp (-(-Complex.I * θ))) / 2 =
      -(Complex.I * Complex.sin θ) := by
    rw [Complex.sin]
    have h1 : -(-Complex.I * θ) = θ * Complex.I := by ring
    have h2 : -Complex.I * θ = -θ * Complex.I := by ring
    rw [h1, h2]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hcos, hsin, neg_smul, sub_eq_add_neg]

/-- `exp (-I • H)` is unitary for every Hermitian matrix `H`. -/
theorem exp_neg_I_smul_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    exp ((-Complex.I) • H) ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change exp ((-Complex.I) • H) * (exp ((-Complex.I) • H))ᴴ = 1
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq]
  have hstar : star (-Complex.I) = Complex.I := by simp
  rw [hstar]
  have hcomm : Commute ((-Complex.I) • H) (Complex.I • H) :=
    ((Commute.refl H).smul_left (-Complex.I)).smul_right Complex.I
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero]

/-- `exp ((-I * (θ : ℂ)) • H)` is unitary for every Hermitian `H` and real angle `θ`. -/
theorem exp_neg_I_mul_real_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (θ : ℝ) :
    exp ((-Complex.I * (θ : ℂ)) • H) ∈ unitaryGroup ι ℂ := by
  have hθH : ((θ : ℂ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, hH.eq, Complex.star_def, Complex.conj_ofReal]
  have h := exp_neg_I_smul_mem_unitaryGroup hθH
  rwa [smul_smul] at h

/-- If a matrix `P` commutes with `A`, then `P` commutes with `exp A`. -/
theorem commute_exp_right {P A : Matrix ι ι ℂ} (h : Commute P A) : Commute P (exp A) :=
  h.exp_right

/-- Conjugation of an involution exponential by an anticommuting operator:
if `H * H = 1` and `H * A = -(A * H)`, then
`exp ((I * θ) • H) * A * exp ((-I * θ) • H) = cos (2 * θ) • A + (I * sin (2 * θ)) • (H * A)`. -/
theorem conj_exp_of_anticommute {H A : Matrix ι ι ℂ} (hH : H * H = 1)
    (hanti : H * A = -(A * H)) (θ : ℝ) :
    exp ((Complex.I * (θ : ℂ)) • H) * A * exp ((-Complex.I * (θ : ℂ)) • H) =
      Complex.cos (2 * θ : ℂ) • A + (Complex.I * Complex.sin (2 * θ : ℂ)) • (H * A) := by
  have h1 : A * exp ((-Complex.I * (θ : ℂ)) • H) = exp ((Complex.I * (θ : ℂ)) • H) * A := by
    have heq : (Complex.I * (θ : ℂ)) • H = (-Complex.I * (-(θ : ℂ))) • H := by
      congr 1; ring
    rw [exp_neg_I_mul_of_mul_self_eq_one hH (θ : ℂ), heq,
      exp_neg_I_mul_of_mul_self_eq_one hH (-(θ : ℂ)), Complex.cos_neg, Complex.sin_neg]
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul,
      mul_smul_comm, smul_mul_assoc, hanti, mul_neg, neg_smul, smul_neg]
    abel
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
  have hcomm : Commute ((Complex.I * (θ : ℂ)) • H) ((Complex.I * (θ : ℂ)) • H) := Commute.refl _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  have hsum : Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = -Complex.I * (-(2 * (θ : ℂ))) := by
    ring
  rw [hsum, exp_neg_I_mul_of_mul_self_eq_one hH (-(2 * (θ : ℂ))), Complex.cos_neg,
    Complex.sin_neg]
  simp only [mul_neg, neg_smul, sub_neg_eq_add, add_mul, smul_mul_assoc, Matrix.one_mul]

end ExponentialAndUnitary

section SiteOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equivalence `({v} → Bool) ≃ Bool` for a singleton qubit subset. -/
private def singletonConfigEquiv (v : V) :
    (({x : V // x ∈ ({v} : Finset V)}) → Bool) ≃ Bool where
  toFun f := f ⟨v, Finset.mem_singleton_self v⟩
  invFun b _ := b
  left_inv f := by
    ext ⟨x, hx⟩
    have hx' : x = v := Finset.mem_singleton.1 hx
    subst hx'
    rfl
  right_inv _ := rfl

/-- Embed a single-qubit `2 × 2` matrix `M` at site `v : V`. -/
def siteOp (v : V) : Matrix Bool Bool ℂ →⋆ₐ[ℂ] QubitOp V :=
  (embed ({v} : Finset V)).comp
    { toFun := fun M ↦ M.submatrix (singletonConfigEquiv v) (singletonConfigEquiv v)
      map_one' := by
        ext σ τ
        simp only [Matrix.submatrix_apply, Matrix.one_apply, singletonConfigEquiv,
          Equiv.coe_fn_mk]
        exact if_congr (singletonConfigEquiv v).injective.eq_iff rfl rfl
      map_mul' := fun A B ↦ by rw [Matrix.submatrix_mul_equiv]
      map_zero' := by ext σ τ; rfl
      map_add' := fun A B ↦ by ext σ τ; rfl
      commutes' := fun c ↦ by
        ext σ τ
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.submatrix_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, singletonConfigEquiv,
          Equiv.coe_fn_mk]
        exact if_congr (singletonConfigEquiv v).injective.eq_iff rfl rfl
      map_star' := fun A ↦ by ext σ τ; simp [star_eq_conjTranspose] }

/-- Explicit entrywise formula for `siteOp v M`. -/
theorem siteOp_apply (v : V) (M : Matrix Bool Bool ℂ) (σ τ : V → Bool) :
    siteOp v M σ τ = if ∀ w ≠ v, σ w = τ w then M (σ v) (τ v) else 0 := by
  change embed ({v} : Finset V) (M.submatrix (singletonConfigEquiv v) (singletonConfigEquiv v))
    σ τ = _
  rw [embed_apply]
  have hcond : (∀ w ∉ ({v} : Finset V), σ w = τ w) ↔ (∀ w ≠ v, σ w = τ w) := by
    simp
  exact if_congr hcond rfl rfl

/-- Every single-qubit operator at `v` is supported on `{v}`. -/
theorem supportedOn_siteOp (v : V) (M : Matrix Bool Bool ℂ) :
    SupportedOn {v} (siteOp v M) :=
  supportedOn_embed {v} _

/-- Single-qubit operators on distinct vertices commute. -/
theorem commute_siteOp_of_ne {u v : V} (huv : u ≠ v) (A B : Matrix Bool Bool ℂ) :
    Commute (siteOp u A) (siteOp v B) :=
  (supportedOn_siteOp u A).commute_of_disjoint (Finset.disjoint_singleton.2 huv)
    (supportedOn_siteOp v B)

/-- `siteOp v` commutes with the matrix exponential. -/
theorem exp_siteOp (v : V) (M : Matrix Bool Bool ℂ) :
    exp (siteOp v M) = siteOp v (exp M) := by
  have hcont : Continuous (siteOp v) := by
    refine continuous_matrix fun σ τ ↦ ?_
    simp_rw [siteOp_apply]
    split_ifs
    · exact continuous_id.matrix_elem _ _
    · exact continuous_const
  exact (map_exp_of_mem_ball (𝕂 := ℂ) (siteOp v).toAlgHom hcont M
    (by simp [expSeries_radius_eq_top])).symm

/-- `siteOp v` preserves Hermiticity. -/
theorem isHermitian_siteOp {v : V} {M : Matrix Bool Bool ℂ} (hM : M.IsHermitian) :
    (siteOp v M).IsHermitian := by
  rw [Matrix.IsHermitian, ← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, hM.eq]

/-- `siteOp v` preserves unitarity. -/
theorem mem_unitaryGroup_siteOp {v : V} {M : Matrix Bool Bool ℂ}
    (hM : M ∈ unitaryGroup Bool ℂ) :
    siteOp v M ∈ unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [← map_star, ← map_mul, hM, map_one]

/-- Pauli `X` operator acting on qubit `v`, built on `Cslib.Quantum.pauliX`. -/
def pauliXAt (v : V) : QubitOp V := siteOp v Cslib.Quantum.pauliX

/-- Pauli `Y` operator acting on qubit `v`, built on `Cslib.Quantum.pauliY`. -/
def pauliYAt (v : V) : QubitOp V := siteOp v Cslib.Quantum.pauliY

/-- Pauli `Z` operator acting on qubit `v`, built on `Cslib.Quantum.pauliZ`. -/
def pauliZAt (v : V) : QubitOp V := siteOp v Cslib.Quantum.pauliZ

/-- Bridge between `pauliXAt v` and `siteOp v Cslib.Quantum.pauliX`. -/
theorem pauliXAt_eq_siteOp (v : V) : pauliXAt v = siteOp v Cslib.Quantum.pauliX := by rfl

/-- Bridge between `pauliYAt v` and `siteOp v Cslib.Quantum.pauliY`. -/
theorem pauliYAt_eq_siteOp (v : V) : pauliYAt v = siteOp v Cslib.Quantum.pauliY := by rfl

/-- Bridge between `pauliZAt v` and `siteOp v Cslib.Quantum.pauliZ`. -/
theorem pauliZAt_eq_siteOp (v : V) : pauliZAt v = siteOp v Cslib.Quantum.pauliZ := by rfl

/-- Entrywise formula for `pauliXAt v`. -/
theorem pauliXAt_apply (v : V) (σ τ : V → Bool) :
    pauliXAt v σ τ = if ∀ w ≠ v, σ w = τ w then Cslib.Quantum.pauliX (σ v) (τ v) else 0 :=
  siteOp_apply v Cslib.Quantum.pauliX σ τ

/-- Entrywise formula for `pauliYAt v`. -/
theorem pauliYAt_apply (v : V) (σ τ : V → Bool) :
    pauliYAt v σ τ = if ∀ w ≠ v, σ w = τ w then Cslib.Quantum.pauliY (σ v) (τ v) else 0 :=
  siteOp_apply v Cslib.Quantum.pauliY σ τ

/-- Entrywise formula for `pauliZAt v`. -/
theorem pauliZAt_apply (v : V) (σ τ : V → Bool) :
    pauliZAt v σ τ = if ∀ w ≠ v, σ w = τ w then Cslib.Quantum.pauliZ (σ v) (τ v) else 0 :=
  siteOp_apply v Cslib.Quantum.pauliZ σ τ

/-- Support of `pauliXAt v` is contained in `{v}`. -/
theorem supportedOn_pauliXAt (v : V) : SupportedOn {v} (pauliXAt v) :=
  supportedOn_siteOp v _

/-- Support of `pauliYAt v` is contained in `{v}`. -/
theorem supportedOn_pauliYAt (v : V) : SupportedOn {v} (pauliYAt v) :=
  supportedOn_siteOp v _

/-- Support of `pauliZAt v` is contained in `{v}`. -/
theorem supportedOn_pauliZAt (v : V) : SupportedOn {v} (pauliZAt v) :=
  supportedOn_siteOp v _

/-- `pauliXAt v` is Hermitian. -/
theorem pauliXAt_isHermitian (v : V) : (pauliXAt v).IsHermitian :=
  isHermitian_siteOp Cslib.Quantum.pauliX_isHermitian

/-- `pauliYAt v` is Hermitian. -/
theorem pauliYAt_isHermitian (v : V) : (pauliYAt v).IsHermitian :=
  isHermitian_siteOp Cslib.Quantum.pauliY_isHermitian

/-- `pauliZAt v` is Hermitian. -/
theorem pauliZAt_isHermitian (v : V) : (pauliZAt v).IsHermitian :=
  isHermitian_siteOp Cslib.Quantum.pauliZ_isHermitian

/-- `pauliXAt v` squares to the identity. -/
@[simp]
theorem pauliXAt_mul_self (v : V) : pauliXAt v * pauliXAt v = 1 := by
  rw [pauliXAt, ← map_mul, Cslib.Quantum.pauliX_mul_self, map_one]

/-- `pauliYAt v` squares to the identity. -/
@[simp]
theorem pauliYAt_mul_self (v : V) : pauliYAt v * pauliYAt v = 1 := by
  rw [pauliYAt, ← map_mul, Cslib.Quantum.pauliY_mul_self, map_one]

/-- `pauliZAt v` squares to the identity. -/
@[simp]
theorem pauliZAt_mul_self (v : V) : pauliZAt v * pauliZAt v = 1 := by
  rw [pauliZAt, ← map_mul, Cslib.Quantum.pauliZ_mul_self, map_one]

/-- Single-qubit Pauli product `X * Y = i • Z`. -/
theorem pauliX_mul_pauliY_eq :
    Cslib.Quantum.pauliX * Cslib.Quantum.pauliY = Complex.I • Cslib.Quantum.pauliZ := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Single-qubit Pauli product `Y * Z = i • X`. -/
theorem pauliY_mul_pauliZ_eq :
    Cslib.Quantum.pauliY * Cslib.Quantum.pauliZ = Complex.I • Cslib.Quantum.pauliX := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Single-qubit Pauli product `Z * X = i • Y`. -/
theorem pauliZ_mul_pauliX_eq :
    Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX = Complex.I • Cslib.Quantum.pauliY := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Single-qubit Pauli product `X * Z = -i • Y`. -/
theorem pauliX_mul_pauliZ_eq :
    Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ = (-Complex.I) • Cslib.Quantum.pauliY := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Single-qubit Pauli product `Y * X = -i • Z`. -/
theorem pauliY_mul_pauliX_eq :
    Cslib.Quantum.pauliY * Cslib.Quantum.pauliX = (-Complex.I) • Cslib.Quantum.pauliZ := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Single-qubit Pauli product `Z * Y = -i • X`. -/
theorem pauliZ_mul_pauliY_eq :
    Cslib.Quantum.pauliZ * Cslib.Quantum.pauliY = (-Complex.I) • Cslib.Quantum.pauliX := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Site-level Pauli product `X_v Y_v = i • Z_v`. -/
theorem pauliXAt_mul_pauliYAt (v : V) :
    pauliXAt v * pauliYAt v = Complex.I • pauliZAt v := by
  rw [pauliXAt, pauliYAt, pauliZAt, ← map_mul, pauliX_mul_pauliY_eq, map_smul]

/-- Site-level Pauli product `Y_v Z_v = i • X_v`. -/
theorem pauliYAt_mul_pauliZAt (v : V) :
    pauliYAt v * pauliZAt v = Complex.I • pauliXAt v := by
  rw [pauliYAt, pauliZAt, pauliXAt, ← map_mul, pauliY_mul_pauliZ_eq, map_smul]

/-- Site-level Pauli product `Z_v X_v = i • Y_v`. -/
theorem pauliZAt_mul_pauliXAt (v : V) :
    pauliZAt v * pauliXAt v = Complex.I • pauliYAt v := by
  rw [pauliZAt, pauliXAt, pauliYAt, ← map_mul, pauliZ_mul_pauliX_eq, map_smul]

/-- Site-level Pauli product `X_v Z_v = -i • Y_v`. -/
theorem pauliXAt_mul_pauliZAt (v : V) :
    pauliXAt v * pauliZAt v = (-Complex.I) • pauliYAt v := by
  rw [pauliXAt, pauliZAt, pauliYAt, ← map_mul, pauliX_mul_pauliZ_eq, map_smul]

/-- Site-level Pauli product `Y_v X_v = -i • Z_v`. -/
theorem pauliYAt_mul_pauliXAt (v : V) :
    pauliYAt v * pauliXAt v = (-Complex.I) • pauliZAt v := by
  rw [pauliYAt, pauliXAt, pauliZAt, ← map_mul, pauliY_mul_pauliX_eq, map_smul]

/-- Site-level Pauli product `Z_v Y_v = -i • X_v`. -/
theorem pauliZAt_mul_pauliYAt (v : V) :
    pauliZAt v * pauliYAt v = (-Complex.I) • pauliXAt v := by
  rw [pauliZAt, pauliYAt, pauliXAt, ← map_mul, pauliZ_mul_pauliY_eq, map_smul]

/-- All `X_u` operators commute with one another. -/
theorem commute_pauliXAt (u v : V) : Commute (pauliXAt u) (pauliXAt v) := by
  by_cases huv : u = v
  · subst huv; exact Commute.refl _
  · exact commute_siteOp_of_ne huv _ _

/-- All `Z_u` operators commute with one another. -/
theorem commute_pauliZAt (u v : V) : Commute (pauliZAt u) (pauliZAt v) := by
  by_cases huv : u = v
  · subst huv; exact Commute.refl _
  · exact commute_siteOp_of_ne huv _ _

/-- All `Y_u` operators commute with one another. -/
theorem commute_pauliYAt (u v : V) : Commute (pauliYAt u) (pauliYAt v) := by
  by_cases huv : u = v
  · subst huv; exact Commute.refl _
  · exact commute_siteOp_of_ne huv _ _

/-- `X_v` and `Z_v` anticommute at the same site. -/
theorem pauliXAt_mul_pauliZAt_anticommute (v : V) :
    pauliXAt v * pauliZAt v = -(pauliZAt v * pauliXAt v) := by
  rw [pauliXAt_mul_pauliZAt, pauliZAt_mul_pauliXAt, neg_smul]

/-- `X_v` and `Y_v` anticommute at the same site. -/
theorem pauliXAt_mul_pauliYAt_anticommute (v : V) :
    pauliXAt v * pauliYAt v = -(pauliYAt v * pauliXAt v) := by
  rw [pauliXAt_mul_pauliYAt, pauliYAt_mul_pauliXAt, neg_smul, neg_neg]

/-- `Z_v` and `Y_v` anticommute at the same site. -/
theorem pauliZAt_mul_pauliYAt_anticommute (v : V) :
    pauliZAt v * pauliYAt v = -(pauliYAt v * pauliZAt v) := by
  rw [pauliZAt_mul_pauliYAt, pauliYAt_mul_pauliZAt, neg_smul]

/-- `pauliZAt v` is nonzero (in fact its square is `1`). -/
theorem pauliZAt_ne_zero (v : V) : pauliZAt v ≠ 0 := by
  intro h
  have h1 : (1 : QubitOp V) = 0 := by simpa [h] using (pauliZAt_mul_self v).symm
  have h00 := congrFun (congrFun h1 (fun _ ↦ false)) (fun _ ↦ false)
  simp at h00

/-- Exact minimal support of `pauliZAt v` is `{v}`. -/
theorem opSupport_pauliZAt (v : V) : opSupport (pauliZAt v) = {v} := by
  apply Finset.Subset.antisymm
  · exact (opSupport_subset_iff _ _).2 (supportedOn_pauliZAt v)
  · rw [Finset.singleton_subset_iff]
    refine mem_opSupport_of_not_commute (supportedOn_pauliXAt v) ?_
    intro hcomm
    have h1 : pauliZAt v * pauliXAt v = -(pauliZAt v * pauliXAt v) := by
      have := hcomm.eq
      rw [pauliXAt_mul_pauliZAt_anticommute] at this
      exact this
    have h2 : pauliZAt v * pauliXAt v = 0 := by
      have := add_eq_zero_iff_eq_neg.2 h1
      have h2' : (2 : ℂ) • (pauliZAt v * pauliXAt v) = 0 := by
        simpa [two_smul] using this
      exact (smul_eq_zero.1 h2').resolve_left (by norm_num)
    have h3 : pauliZAt v = 0 := by
      calc pauliZAt v = pauliZAt v * (pauliXAt v * pauliXAt v) := by simp
        _ = (pauliZAt v * pauliXAt v) * pauliXAt v := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [h2, Matrix.zero_mul]
    exact pauliZAt_ne_zero v h3

end SiteOperators

section ProductStatesBasic

/-- Single-qubit `|+⟩ = (|0⟩ + |1⟩) / √2` state vector. -/
def plusKet : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun _ : Bool ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))

/-- `|+⟩` is a unit vector. -/
theorem norm_plusKet : ‖plusKet‖ = 1 := by
  have hsq : ‖plusKet‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [plusKet, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [norm_nonneg plusKet]

variable {V : Type*} [Fintype V]

/-- Product pure state `⨂_{v ∈ V} ψ_v` in `QubitSpace V`. -/
def productState (ψ : V → EuclideanSpace ℂ Bool) : QubitSpace V :=
  WithLp.toLp 2 (fun σ : V → Bool ↦ ∏ v : V, (ψ v).ofLp (σ v))

/-- Coordinate evaluation of `productState`. -/
theorem productState_ofLp (ψ : V → EuclideanSpace ℂ Bool) (σ : V → Bool) :
    (productState ψ).ofLp σ = ∏ v : V, (ψ v).ofLp (σ v) := by rfl

/-- Restricted product state `⨂_{v ∈ S} ψ_v` on a subsystem `S ⊆ V`. -/
def restrictedProductState {W : Type*} (S : Finset W) (ψ : W → EuclideanSpace ℂ Bool) :
    EuclideanSpace ℂ (S → Bool) :=
  WithLp.toLp 2 (fun σ : S → Bool ↦ ∏ i : S, (ψ i.1).ofLp (σ i))

/-- Restricted uniform superposition state `|+⟩^{⊗ S}` on a subsystem `S ⊆ V`. -/
def restrictedUniformState {W : Type*} (S : Finset W) : EuclideanSpace ℂ (S → Bool) :=
  restrictedProductState S (fun _ ↦ plusKet)

/-- Product density matrix `ρ = ⨂_{v ∈ V} ρ_v` on `V`. -/
def productDensityMatrix (ρ : V → Matrix Bool Bool ℂ) : QubitOp V :=
  Matrix.of fun σ τ ↦ ∏ v : V, ρ v (σ v) (τ v)

/-- Entrywise formula for `productDensityMatrix`. -/
theorem productDensityMatrix_apply (ρ : V → Matrix Bool Bool ℂ) (σ τ : V → Bool) :
    productDensityMatrix ρ σ τ = ∏ v : V, ρ v (σ v) (τ v) := by
  rfl

end ProductStatesBasic

/-- The uniform superposition state `|s⟩ = |+⟩^{⊗ V}` on `V`. -/
def uniformState (V : Type*) [Fintype V] : QubitSpace V :=
  productState (fun _ : V ↦ plusKet)

section ProductStatesFactorization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Norm-squared of a product state equals the product of the single-qubit norm-squared values. -/
theorem norm_sq_productState (ψ : V → EuclideanSpace ℂ Bool) :
    ‖productState ψ‖ ^ 2 = ∏ v : V, ‖ψ v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [productState, WithLp.ofLp_toLp, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun v b ↦ ‖(ψ v).ofLp b‖ ^ 2)]
  congr 1
  ext v
  rw [EuclideanSpace.norm_sq_eq]

/-- A product of unit single-qubit states is a unit vector. -/
theorem norm_productState {ψ : V → EuclideanSpace ℂ Bool} (hψ : ∀ v, ‖ψ v‖ = 1) :
    ‖productState ψ‖ = 1 := by
  have hsq : ‖productState ψ‖ ^ 2 = 1 := by
    rw [norm_sq_productState]
    simp [hψ]
  nlinarith [norm_nonneg (productState ψ)]

/-- The uniform superposition state `|s⟩ = |+⟩^{⊗ V}` has unit norm. -/
theorem norm_uniformState : ‖uniformState V‖ = 1 :=
  norm_productState (fun _ ↦ norm_plusKet)

/-- Expectation value `⟨ψ | O | ψ⟩` of an operator `O` in a state `ψ : QubitSpace V`. -/
def stateExpectation (ψ : QubitSpace V) (O : QubitOp V) : ℂ :=
  inner ℂ ψ (WithLp.toLp 2 (O *ᵥ ψ.ofLp))

/-- Expectation value of an operator on a subsystem `S`. -/
def restrictedExpectation {W : Type*} [DecidableEq W] (S : Finset W)
    (ψ : EuclideanSpace ℂ (S → Bool)) (A : Matrix (S → Bool) (S → Bool) ℂ) : ℂ :=
  inner ℂ ψ (WithLp.toLp 2 (A *ᵥ ψ.ofLp))

/-- Explicit double-sum formula for `stateExpectation`. -/
theorem stateExpectation_eq_sum (ψ : QubitSpace V) (O : QubitOp V) :
    stateExpectation ψ O = ∑ σ : V → Bool, ∑ τ : V → Bool,
      conj (ψ.ofLp σ) * O σ τ * ψ.ofLp τ := by
  simp only [stateExpectation, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  change O σ τ * ψ.ofLp τ * conj (ψ.ofLp σ) = conj (ψ.ofLp σ) * O σ τ * ψ.ofLp τ
  ring

/-- Explicit double-sum formula for `restrictedExpectation`. -/
theorem restrictedExpectation_eq_sum {W : Type*} [DecidableEq W] (S : Finset W)
    (ψ : EuclideanSpace ℂ (S → Bool)) (A : Matrix (S → Bool) (S → Bool) ℂ) :
    restrictedExpectation S ψ A = ∑ σ : S → Bool, ∑ τ : S → Bool,
      conj (ψ.ofLp σ) * A σ τ * ψ.ofLp τ := by
  simp only [restrictedExpectation, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Matrix.mulVec]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  change A σ τ * ψ.ofLp τ * conj (ψ.ofLp σ) = conj (ψ.ofLp σ) * A σ τ * ψ.ofLp τ
  ring

/-- Trace of a product matrix equals the product of single-site traces. -/
theorem trace_productDensityMatrix (ρ : V → Matrix Bool Bool ℂ) :
    (productDensityMatrix ρ).trace = ∏ v : V, (ρ v).trace := by
  simp only [Matrix.trace, Matrix.diag, productDensityMatrix_apply]
  rw [← Fintype.prod_sum (fun v b ↦ ρ v b b)]

/-- The expectation value of an embedded operator `embed S A` in a normalized product state
equals the expectation value of `A` in the restricted product state on `S`. -/
theorem stateExpectation_embed_productState (S : Finset V)
    (ψ : V → EuclideanSpace ℂ Bool) (hψ : ∀ v, ‖ψ v‖ = 1)
    (A : Matrix (S → Bool) (S → Bool) ℂ) :
    stateExpectation (productState ψ) (embed S A) =
      restrictedExpectation S (restrictedProductState S ψ) A := by
  let e : (V → Bool) ≃ (S → Bool) × ({v : V // v ∉ S} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v ↦ v ∈ S) (fun _ ↦ Bool)
  have hprod_split : ∀ σ : V → Bool,
      (∏ v : V, (ψ v).ofLp (σ v)) =
        (∏ i : S, (ψ i.1).ofLp ((e σ).1 i)) *
          (∏ j : {v : V // v ∉ S}, (ψ j.1).ofLp ((e σ).2 j)) := by
    intro σ
    rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun v ↦ v ∈ S)
      (f := fun v ↦ (ψ v).ofLp (σ v))]
    congr 1
    exact Finset.prod_congr (by ext x; simp) fun _ _ ↦ rfl
  rw [stateExpectation_eq_sum, restrictedExpectation_eq_sum]
  rw [← e.symm.sum_comp]
  simp_rw [← e.symm.sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ (σ₁ τ₁ : S → Bool) (ζ : {v : V // v ∉ S} → Bool),
      ∑ η : {v : V // v ∉ S} → Bool,
        conj ((productState ψ).ofLp (e.symm (σ₁, ζ))) *
          embed S A (e.symm (σ₁, ζ)) (e.symm (τ₁, η)) *
          (productState ψ).ofLp (e.symm (τ₁, η)) =
        (conj (∏ i : S, (ψ i.1).ofLp (σ₁ i)) * A σ₁ τ₁ * ∏ i : S, (ψ i.1).ofLp (τ₁ i)) *
          (∏ j : {v : V // v ∉ S},
            conj ((ψ j.1).ofLp (ζ j)) * (ψ j.1).ofLp (ζ j)) := by
    intro σ₁ τ₁ ζ
    rw [Finset.sum_eq_single ζ]
    · have hagree : ∀ v ∉ S, e.symm (σ₁, ζ) v = e.symm (τ₁, ζ) v := by
        intro v hv
        have h1 : (e (e.symm (σ₁, ζ))).2 ⟨v, hv⟩ = ζ ⟨v, hv⟩ := by simp
        have h2 : (e (e.symm (τ₁, ζ))).2 ⟨v, hv⟩ = ζ ⟨v, hv⟩ := by simp
        exact h1.trans h2.symm
      have hres1 : (fun i : S ↦ e.symm (σ₁, ζ) i.1) = σ₁ := by
        ext i; change (e (e.symm (σ₁, ζ))).1 i = σ₁ i; simp
      have hres2 : (fun i : S ↦ e.symm (τ₁, ζ) i.1) = τ₁ := by
        ext i; change (e (e.symm (τ₁, ζ))).1 i = τ₁ i; simp
      simp only [embed_apply, eq_true hagree, ↓reduceIte, hres1, hres2, productState,
        WithLp.ofLp_toLp]
      rw [hprod_split (e.symm (σ₁, ζ)), hprod_split (e.symm (τ₁, ζ))]
      simp only [Equiv.apply_symm_apply, map_mul, Finset.prod_mul_distrib, map_prod]
      ring
    · intro η _ hne
      have hnot : ¬∀ v ∉ S, e.symm (σ₁, ζ) v = e.symm (τ₁, η) v := by
        intro h
        apply hne
        ext ⟨v, hv⟩
        have h1 : (e (e.symm (σ₁, ζ))).2 ⟨v, hv⟩ = ζ ⟨v, hv⟩ := by simp
        have h2 : (e (e.symm (τ₁, η))).2 ⟨v, hv⟩ = η ⟨v, hv⟩ := by simp
        exact (h2.symm.trans (h v hv).symm).trans h1
      simp only [embed_apply, eq_false hnot, ↓reduceIte, mul_zero, zero_mul]
    · simp
  have hsum_out :
      ∑ ζ : {v : V // v ∉ S} → Bool,
        ∏ j : {v : V // v ∉ S}, conj ((ψ j.1).ofLp (ζ j)) * (ψ j.1).ofLp (ζ j) = 1 := by
    rw [← Fintype.prod_sum (fun (j : {v : V // v ∉ S}) (b : Bool) ↦
      conj ((ψ j.1).ofLp b) * (ψ j.1).ofLp b)]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hnorm : ‖ψ j.1‖ ^ 2 = 1 := by rw [hψ j.1, one_pow]
    have hinner_eq : ∑ b : Bool, conj ((ψ j.1).ofLp b) * (ψ j.1).ofLp b =
        ((‖ψ j.1‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact Complex.conj_mul' _
    rw [hinner_eq, hnorm, Complex.ofReal_one]
  trans ∑ σ₁ : S → Bool, ∑ τ₁ : S → Bool,
      (conj (∏ i : S, (ψ i.1).ofLp (σ₁ i)) * A σ₁ τ₁ * ∏ i : S, (ψ i.1).ofLp (τ₁ i)) *
        (∑ ζ : {v : V // v ∉ S} → Bool,
          ∏ j : {v : V // v ∉ S}, conj ((ψ j.1).ofLp (ζ j)) * (ψ j.1).ofLp (ζ j))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    exact hinner σ₁ τ₁ ζ
  · simp_rw [hsum_out, mul_one]
    rfl

/-- Expectation value `Tr(ρ * embed S A)` in a product state `ρ = ⨂_v ρ_v` with unit-trace factors
depends only on the restricted factors on `S`. -/
theorem trace_productDensityMatrix_mul_embed (S : Finset V)
    (ρ : V → Matrix Bool Bool ℂ) (hρ : ∀ v, (ρ v).trace = 1)
    (A : Matrix (S → Bool) (S → Bool) ℂ) :
    (productDensityMatrix ρ * embed S A).trace =
      ∑ σ₁ : S → Bool, ∑ τ₁ : S → Bool,
        (∏ i : S, ρ i.1 (σ₁ i) (τ₁ i)) * A τ₁ σ₁ := by
  let e : (V → Bool) ≃ (S → Bool) × ({v : V // v ∉ S} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v ↦ v ∈ S) (fun _ ↦ Bool)
  have hsplit : ∀ σ τ : V → Bool,
      productDensityMatrix ρ σ τ =
        (∏ i : S, ρ i.1 ((e σ).1 i) ((e τ).1 i)) *
          (∏ j : {v : V // v ∉ S}, ρ j.1 ((e σ).2 j) ((e τ).2 j)) := by
    intro σ τ
    rw [productDensityMatrix_apply,
      ← Fintype.prod_subtype_mul_prod_subtype (p := fun v ↦ v ∈ S)
        (f := fun v ↦ ρ v (σ v) (τ v))]
    congr 1
    exact Finset.prod_congr (by ext x; simp) fun _ _ ↦ rfl
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  rw [← e.symm.sum_comp]
  simp_rw [← e.symm.sum_comp]
  rw [Fintype.sum_prod_type]
  have hsum_out :
      ∑ ζ : {v : V // v ∉ S} → Bool, ∏ j : {v : V // v ∉ S}, ρ j.1 (ζ j) (ζ j) = 1 := by
    rw [← Fintype.prod_sum (fun (j : {v : V // v ∉ S}) (b : Bool) ↦ ρ j.1 b b)]
    exact Finset.prod_eq_one fun j _ ↦ hρ j.1
  have hstep : ∀ σ₁ : S → Bool,
      ∑ ζ : {v : V // v ∉ S} → Bool,
        ∑ p : (S → Bool) × ({v : V // v ∉ S} → Bool),
          productDensityMatrix ρ (e.symm (σ₁, ζ)) (e.symm p) *
            embed S A (e.symm p) (e.symm (σ₁, ζ)) =
      ∑ τ₁ : S → Bool, (∏ i : S, ρ i.1 (σ₁ i) (τ₁ i)) * A τ₁ σ₁ := by
    intro σ₁
    trans ∑ τ₁ : S → Bool,
        ((∏ i : S, ρ i.1 (σ₁ i) (τ₁ i)) * A τ₁ σ₁) *
          (∑ ζ : {v : V // v ∉ S} → Bool, ∏ j : {v : V // v ∉ S}, ρ j.1 (ζ j) (ζ j))
    · simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      rw [Finset.sum_eq_single ζ]
      · have hagree : ∀ v ∉ S, e.symm (τ₁, ζ) v = e.symm (σ₁, ζ) v := by
          intro v hv
          have h1 : (e (e.symm (τ₁, ζ))).2 ⟨v, hv⟩ = ζ ⟨v, hv⟩ := by simp
          have h2 : (e (e.symm (σ₁, ζ))).2 ⟨v, hv⟩ = ζ ⟨v, hv⟩ := by simp
          exact h1.trans h2.symm
        have hres1 : (fun i : S ↦ e.symm (τ₁, ζ) i.1) = τ₁ := by
          ext i; change (e (e.symm (τ₁, ζ))).1 i = τ₁ i; simp
        have hres2 : (fun i : S ↦ e.symm (σ₁, ζ) i.1) = σ₁ := by
          ext i; change (e (e.symm (σ₁, ζ))).1 i = σ₁ i; simp
        simp only [hsplit, embed_apply, eq_true hagree, ↓reduceIte, hres1, hres2,
          Equiv.apply_symm_apply]
        ring
      · intro η _ hne
        have hnot : ¬∀ v ∉ S, e.symm (τ₁, η) v = e.symm (σ₁, ζ) v := by
          intro h
          apply hne
          ext ⟨v, hv⟩
          have h1 : (e (e.symm (τ₁, η))).2 ⟨v, hv⟩ = η ⟨v, hv⟩ := by simp
          have h2 : (e (e.symm (σ₁, ζ))).2 ⟨v, hv⟩ = ζ ⟨v, hv⟩ := by simp
          exact (h1.symm.trans (h v hv)).trans h2
        simp only [embed_apply, eq_false hnot, ↓reduceIte, mul_zero]
      · simp
    · simp_rw [hsum_out, mul_one]
  exact Finset.sum_congr rfl fun σ₁ _ ↦ hstep σ₁

/-- Factorization of product-state expectations across disjoint operator supports:
if `ρ = ⨂_v ρ_v` has `Tr(ρ_v) = 1` for every `v`, and `A`, `B` are supported on disjoint regions
`S`, `T`, then `Tr(ρ * (A * B)) = Tr(ρ * A) * Tr(ρ * B)`. -/
theorem trace_productDensityMatrix_mul_of_disjoint {S T : Finset V} (hd : Disjoint S T)
    (ρ : V → Matrix Bool Bool ℂ) (hρ : ∀ v, (ρ v).trace = 1)
    {A B : QubitOp V} (hA : SupportedOn S A) (hB : SupportedOn T B) :
    (productDensityMatrix ρ * (A * B)).trace =
      (productDensityMatrix ρ * A).trace * (productDensityMatrix ρ * B).trace := by
  rcases hA with ⟨A₀, rfl⟩
  rcases hB with ⟨B₀, rfl⟩
  rw [trace_productDensityMatrix_mul_embed S ρ hρ A₀,
    trace_productDensityMatrix_mul_embed T ρ hρ B₀]
  let eU : ((S ∪ T : Finset V) → Bool) ≃ (S → Bool) × (T → Bool) :=
    { toFun := fun f ↦ (fun i ↦ f ⟨i.1, Finset.mem_union_left T i.2⟩,
        fun j ↦ f ⟨j.1, Finset.mem_union_right S j.2⟩)
      invFun := fun p ⟨v, hv⟩ ↦
        if hvS : v ∈ S then p.1 ⟨v, hvS⟩
        else p.2 ⟨v, (Finset.mem_union.1 hv).resolve_left hvS⟩
      left_inv := fun f ↦ by
        ext ⟨v, hv⟩
        by_cases hvS : v ∈ S <;> simp [hvS]
      right_inv := fun p ↦ by
        ext i
        · simp [i.2]
        · have hnot : i.1 ∉ S := Finset.disjoint_right.1 hd i.2
          simp [hnot] }
  let AB₀ : Matrix ((S ∪ T : Finset V) → Bool) ((S ∪ T : Finset V) → Bool) ℂ :=
    Matrix.of fun σ τ ↦ A₀ (eU σ).1 (eU τ).1 * B₀ (eU σ).2 (eU τ).2
  have hmul : embed S A₀ * embed T B₀ = embed (S ∪ T) AB₀ := by
    ext σ τ
    rw [embed_mul_embed_apply hd, embed_apply]
    have hcond : (∀ v, v ∉ S → v ∉ T → σ v = τ v) ↔ (∀ v ∉ S ∪ T, σ v = τ v) := by
      simp [Finset.mem_union, not_or]
    refine if_congr hcond ?_ rfl
    rfl
  rw [hmul, trace_productDensityMatrix_mul_embed (S ∪ T) ρ hρ AB₀]
  rw [← eU.symm.sum_comp]
  simp_rw [← eU.symm.sum_comp]
  rw [Fintype.sum_prod_type]
  have hprod_union : ∀ (σ₁ τ₁ : S → Bool) (σ₂ τ₂ : T → Bool),
      (∏ k : (S ∪ T : Finset V),
          ρ k.1 (eU.symm (σ₁, σ₂) k) (eU.symm (τ₁, τ₂) k)) =
        (∏ i : S, ρ i.1 (σ₁ i) (τ₁ i)) * (∏ j : T, ρ j.1 (σ₂ j) (τ₂ j)) := by
    intro σ₁ τ₁ σ₂ τ₂
    have hattach := Finset.prod_union (s₁ := S) (s₂ := T) hd
      (f := fun v ↦ if hv : v ∈ S ∪ T then
        ρ v (eU.symm (σ₁, σ₂) ⟨v, hv⟩) (eU.symm (τ₁, τ₂) ⟨v, hv⟩) else 1)
    have hLHS :
        (∏ k : (S ∪ T : Finset V),
            ρ k.1 (eU.symm (σ₁, σ₂) k) (eU.symm (τ₁, τ₂) k)) =
        ∏ v ∈ S ∪ T, if hv : v ∈ S ∪ T then
          ρ v (eU.symm (σ₁, σ₂) ⟨v, hv⟩) (eU.symm (τ₁, τ₂) ⟨v, hv⟩) else 1 := by
      rw [← Finset.prod_coe_sort (S ∪ T)]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [k.2]
    have hS :
        (∏ v ∈ S, if hv : v ∈ S ∪ T then
          ρ v (eU.symm (σ₁, σ₂) ⟨v, hv⟩) (eU.symm (τ₁, τ₂) ⟨v, hv⟩) else 1) =
        ∏ i : S, ρ i.1 (σ₁ i) (τ₁ i) := by
      rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hiU : i.1 ∈ S ∪ T := Finset.mem_union_left T i.2
      simp [hiU, eU, i.2]
    have hT :
        (∏ v ∈ T, if hv : v ∈ S ∪ T then
          ρ v (eU.symm (σ₁, σ₂) ⟨v, hv⟩) (eU.symm (τ₁, τ₂) ⟨v, hv⟩) else 1) =
        ∏ j : T, ρ j.1 (σ₂ j) (τ₂ j) := by
      rw [← Finset.prod_coe_sort T]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hjU : j.1 ∈ S ∪ T := Finset.mem_union_right S j.2
      have hjS : j.1 ∉ S := Finset.disjoint_right.1 hd j.2
      simp [hjU, eU, hjS]
    rw [hLHS, hattach, hS, hT]
  simp_rw [Fintype.sum_prod_type]
  trans (∑ σ₁ : S → Bool, ∑ τ₁ : S → Bool, (∏ i : S, ρ i.1 (σ₁ i) (τ₁ i)) * A₀ τ₁ σ₁) *
      (∑ σ₂ : T → Bool, ∑ τ₂ : T → Bool, (∏ j : T, ρ j.1 (σ₂ j) (τ₂ j)) * B₀ τ₂ σ₂)
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    rw [hprod_union]
    simp only [AB₀, Matrix.of_apply, Equiv.apply_symm_apply]
    ring
  · rfl

omit [DecidableEq V] in
/-- `uniformState V` equals the all-`|+⟩` product state. -/
theorem uniformState_eq_productState :
    uniformState V = productState (fun _ : V ↦ plusKet) := by rfl

omit [Fintype V] [DecidableEq V] in
/-- `restrictedUniformState ℒ` equals the all-`|+⟩` restricted product state. -/
theorem restrictedUniformState_eq_restrictedProductState (ℒ : Finset V) :
    restrictedUniformState ℒ = restrictedProductState ℒ (fun _ : V ↦ plusKet) := by rfl

/-- Embedding a single-site operator from the subsystem `ℒ` into `V` matches `siteOp` at the
underlying vertex. -/
theorem embed_siteOp (ℒ : Finset V) (v : ↥ℒ) (M : Matrix Bool Bool ℂ) :
    embed ℒ (siteOp v M) = siteOp v.1 M := by
  ext σ τ
  rw [embed_apply, siteOp_apply, siteOp_apply]
  by_cases h1 : ∀ w ∉ ℒ, σ w = τ w
  · simp only [eq_true h1, ↓reduceIte]
    by_cases h2 : ∀ w ≠ v.1, σ w = τ w
    · have hsub : ∀ w : ↥ℒ, w ≠ v → σ w.1 = τ w.1 :=
        fun w hw ↦ h2 w.1 (fun heq ↦ hw (Subtype.ext heq))
      simp only [eq_true h2, eq_true hsub, ↓reduceIte]
    · have hnot : ¬ ∀ w : ↥ℒ, w ≠ v → σ w.1 = τ w.1 := by
        intro hall
        apply h2
        intro w hw
        by_cases hwℒ : w ∈ ℒ
        · exact hall ⟨w, hwℒ⟩ (fun heq ↦ hw (congrArg Subtype.val heq))
        · exact h1 w hwℒ
      simp only [eq_false h2, eq_false hnot, ↓reduceIte]
  · simp only [eq_false h1, ↓reduceIte]
    have hnot : ¬ ∀ w ≠ v.1, σ w = τ w := by
      intro h2
      apply h1
      intro w hwℒ
      exact h2 w (fun heq ↦ hwℒ (heq ▸ v.2))
    simp only [eq_false hnot, ↓reduceIte]

/-- Embedding `pauliXAt` from `ℒ` yields `pauliXAt` on `V`. -/
theorem embed_pauliXAt (ℒ : Finset V) (v : ↥ℒ) :
    embed ℒ (pauliXAt v) = pauliXAt v.1 := by
  rw [pauliXAt_eq_siteOp, pauliXAt_eq_siteOp, embed_siteOp]

/-- Embedding `pauliYAt` from `ℒ` yields `pauliYAt` on `V`. -/
theorem embed_pauliYAt (ℒ : Finset V) (v : ↥ℒ) :
    embed ℒ (pauliYAt v) = pauliYAt v.1 := by
  rw [pauliYAt_eq_siteOp, pauliYAt_eq_siteOp, embed_siteOp]

/-- Embedding `pauliZAt` from `ℒ` yields `pauliZAt` on `V`. -/
theorem embed_pauliZAt (ℒ : Finset V) (v : ↥ℒ) :
    embed ℒ (pauliZAt v) = pauliZAt v.1 := by
  rw [pauliZAt_eq_siteOp, pauliZAt_eq_siteOp, embed_siteOp]

end ProductStatesFactorization

end Papers.arxiv_2606_14447
