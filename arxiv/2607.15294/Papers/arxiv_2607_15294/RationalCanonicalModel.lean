module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caden Young, "Sharp Exponential Asymptotics
   for Normal Sign Matrices", arXiv:2607.15294, https://arxiv.org/abs/2607.15294. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2607_15294.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.AdjoinRoot

/-!
# Rational Canonical Models and Centralizer Carriers over `𝔽₂`

This module defines rational canonical types, canonical model `𝔽₂[X]`-modules, combinatorial
centralizer and balanced-form invariants, and centralizer carriers for `n × n` matrices over `𝔽₂`
(`arXiv:2607.15294`):

* Monic irreducible polynomials over `𝔽₂` (`MonicIrreducibleF2`), rational canonical types
  (`RationalCanonicalType`), canonical model `𝔽₂[X]`-modules (`RationalCanonicalModel`), and the
  relation `HasRationalCanonicalType`.
* Combinatorial centralizer dimension `centralizerDim`, parity identity `even_add_centralizerDim`,
  balanced-form dimension `symmBalancedDim`, symmetric type slices (`symmTypeFinset`,
  `symmTypeCount`), balanced bilinear forms (`IsBalancedBilinForm`, `symmBalancedSubmodule`), and
  centralizers (`glCentralizer`, `matrixCentralizerSubmodule`, `symmCentralizerSubmodule`).
* Dimension and realization of rational canonical models (`finrank_rationalCanonicalModel`,
  `exists_matrix_hasRationalCanonicalType`).

## Source correspondence
* `normal_sign_matrices_arxiv_zero_one.tex`, Subsections 5.1, 5.2, and 5.3 (`arXiv:2607.15294`).
-/

public section

namespace Papers.arxiv_2607_15294

open Polynomial
open scoped Matrix

/-! ## Monic irreducible polynomials and rational canonical types -/

/-- Monic irreducible polynomials over `𝔽₂`. -/
abbrev MonicIrreducibleF2 : Type :=
  {φ : Polynomial (ZMod 2) // φ.Monic ∧ Irreducible φ}

/-- Every monic irreducible polynomial over `𝔽₂` is monic. -/
theorem MonicIrreducibleF2.monic (φ : MonicIrreducibleF2) : φ.1.Monic :=
  φ.2.1

/-- Every monic irreducible polynomial over `𝔽₂` is irreducible. -/
theorem MonicIrreducibleF2.irreducible (φ : MonicIrreducibleF2) : Irreducible φ.1 :=
  φ.2.2

/-- Every monic irreducible polynomial over `𝔽₂` is nonzero. -/
theorem MonicIrreducibleF2.ne_zero (φ : MonicIrreducibleF2) : φ.1 ≠ 0 :=
  φ.2.1.ne_zero

/-- Every monic irreducible polynomial over `𝔽₂` has positive degree. -/
theorem MonicIrreducibleF2.natDegree_pos (φ : MonicIrreducibleF2) :
    0 < φ.1.natDegree :=
  φ.2.1.natDegree_pos.mpr φ.2.2.ne_one

/-- Over `𝔽₂`, every nonzero polynomial is automatically monic. -/
theorem monic_of_ne_zero_zmod2 {f : Polynomial (ZMod 2)} (hf : f ≠ 0) : f.Monic := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hcases : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases hcases f.leadingCoeff with h0 | h1
  · exact absurd h0 hlc
  · exact h1

/-- Distinct monic irreducible polynomials over `𝔽₂` are coprime. -/
theorem MonicIrreducibleF2.isCoprime_of_ne {φ ψ : MonicIrreducibleF2} (hne : φ ≠ ψ) :
    IsCoprime φ.1 ψ.1 := by
  rw [Irreducible.coprime_iff_not_dvd φ.2.2]
  intro hdvd
  apply hne
  ext1
  exact eq_of_monic_of_associated φ.2.1 ψ.2.1 (Irreducible.associated_of_dvd φ.2.2 ψ.2.2 hdvd)

/-- Powers of distinct monic irreducible polynomials over `𝔽₂` are coprime. -/
theorem MonicIrreducibleF2.isCoprime_pow_of_ne {φ ψ : MonicIrreducibleF2} (hne : φ ≠ ψ)
    (a b : ℕ) :
    IsCoprime (φ.1 ^ a) (ψ.1 ^ b) :=
  (MonicIrreducibleF2.isCoprime_of_ne hne).pow

/-- A rational canonical type `Λ = (λ_φ)` of size `n` over `𝔽₂`, given by finitely supported
partition sizes `|λ_φ|` and partitions `λ_φ` satisfying `∑_φ deg(φ) |λ_φ| = n`. -/
structure RationalCanonicalType (n : ℕ) where
  /-- Finitely supported map assigning the size `|λ_φ|` to each monic irreducible `φ`. -/
  partSize : MonicIrreducibleF2 →₀ ℕ
  /-- The partition `λ_φ` of `partSize φ` for each monic irreducible `φ`. -/
  partition : ∀ φ : MonicIrreducibleF2, Nat.Partition (partSize φ)
  /-- Total weighted size identity `∑_φ deg(φ) |λ_φ| = n`. -/
  sum_deg_mul_size : (partSize.sum fun φ m ↦ φ.1.natDegree * m) = n

/-- For every `φ`, the sum of `(Λ.partition φ).parts` equals `Λ.partSize φ`. -/
@[simp]
theorem RationalCanonicalType.parts_sum {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : MonicIrreducibleF2) :
    (Λ.partition φ).parts.sum = Λ.partSize φ :=
  (Λ.partition φ).parts_sum

/-- Two rational canonical types of size `n` are equal iff all their partition multisets agree. -/
@[ext]
theorem RationalCanonicalType.ext {n : ℕ} {Λ₁ Λ₂ : RationalCanonicalType n}
    (hparts : ∀ φ, (Λ₁.partition φ).parts = (Λ₂.partition φ).parts) :
    Λ₁ = Λ₂ := by
  cases Λ₁ with
  | mk s₁ p₁ hs₁ =>
    cases Λ₂ with
    | mk s₂ p₂ hs₂ =>
      have hs : s₁ = s₂ := by
        ext φ
        rw [← (p₁ φ).parts_sum, ← (p₂ φ).parts_sum, hparts φ]
      subst hs
      simp only [mk.injEq, true_and, heq_eq_eq]
      funext φ
      exact Nat.Partition.ext (hparts φ)

/-- Outside `Λ.partSize.support`, the partition `Λ.partition φ` has empty multiset of parts. -/
theorem RationalCanonicalType.parts_eq_zero_of_notMem_support {n : ℕ}
    (Λ : RationalCanonicalType n) {φ : MonicIrreducibleF2} (hφ : φ ∉ Λ.partSize.support) :
    (Λ.partition φ).parts = 0 := by
  have hz : Λ.partSize φ = 0 := Finsupp.notMem_support_iff.mp hφ
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  have hle : a ≤ 0 := hz ▸ (Λ.partition φ).parts_sum ▸ Multiset.le_sum_of_mem ha
  exact ((Λ.partition φ).parts_pos ha).not_ge hle

/-- The parts of `Λ.partition φ` sorted in non-increasing order. -/
def RationalCanonicalType.sortedParts {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : MonicIrreducibleF2) : List ℕ :=
  (Λ.partition φ).parts.sort (· ≥ ·)

/-- Definitional unfolding of `RationalCanonicalType.sortedParts`. -/
theorem RationalCanonicalType.sortedParts_def {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : MonicIrreducibleF2) :
    Λ.sortedParts φ = (Λ.partition φ).parts.sort (· ≥ ·) := by
  rfl

/-- Converting `Λ.sortedParts φ` back to a `Multiset` recovers `(Λ.partition φ).parts`. -/
@[simp]
theorem RationalCanonicalType.ofList_sortedParts {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : MonicIrreducibleF2) :
    Multiset.ofList (Λ.sortedParts φ) = (Λ.partition φ).parts :=
  Multiset.sort_eq _ _

/-- The sum of `Λ.sortedParts φ` equals `Λ.partSize φ`. -/
@[simp]
theorem RationalCanonicalType.sum_sortedParts {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : MonicIrreducibleF2) :
    (Λ.sortedParts φ).sum = Λ.partSize φ := by
  rw [← Multiset.sum_coe, Λ.ofList_sortedParts, Λ.parts_sum]

/-- Every entry of `Λ.sortedParts φ` is positive. -/
theorem RationalCanonicalType.pos_of_mem_sortedParts {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : MonicIrreducibleF2) {a : ℕ} (ha : a ∈ Λ.sortedParts φ) :
    0 < a := by
  rw [RationalCanonicalType.sortedParts_def, Multiset.mem_sort] at ha
  exact (Λ.partition φ).parts_pos ha

/-- The length of `Λ.sortedParts φ` equals `(Λ.partition φ).parts.card`. -/
@[simp]
theorem RationalCanonicalType.length_sortedParts {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : MonicIrreducibleF2) :
    (Λ.sortedParts φ).length = (Λ.partition φ).parts.card :=
  Multiset.length_sort _

/-- The model `𝔽₂[X]`-module `⨁_{φ} ⨁_{a ∈ λ_φ} 𝔽₂[X] / (φ^a)` of rational canonical type `Λ`. -/
abbrev RationalCanonicalModel {n : ℕ} (Λ : RationalCanonicalType n) : Type :=
  ∀ φ : Λ.partSize.support, ∀ i : Fin (Λ.sortedParts φ.1).length,
    Polynomial (ZMod 2) ⧸
      Ideal.span ({φ.1.1 ^ (Λ.sortedParts φ.1)[i]} : Set (Polynomial (ZMod 2)))

/-- A matrix `T ∈ M_n(𝔽₂)` has rational canonical type `Λ` if its induced `𝔽₂[X]`-module
`Module.AEval' (Matrix.toLin' T)` is `𝔽₂[X]`-linearly isomorphic to `RationalCanonicalModel Λ`. -/
def HasRationalCanonicalType {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2))
    (Λ : RationalCanonicalType n) : Prop :=
  Nonempty (Module.AEval' (Matrix.toLin' T) ≃ₗ[Polynomial (ZMod 2)] RationalCanonicalModel Λ)

/-- Definitional unfolding of `HasRationalCanonicalType`. -/
theorem hasRationalCanonicalType_def {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2))
    (Λ : RationalCanonicalType n) :
    HasRationalCanonicalType T Λ =
      Nonempty (Module.AEval' (Matrix.toLin' T) ≃ₗ[Polynomial (ZMod 2)]
        RationalCanonicalModel Λ) := by
  rfl

/-- Characterization of `HasRationalCanonicalType` by existence of a module isomorphism. -/
@[simp]
theorem hasRationalCanonicalType_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ : RationalCanonicalType n} :
    HasRationalCanonicalType T Λ ↔
      Nonempty (Module.AEval' (Matrix.toLin' T) ≃ₗ[Polynomial (ZMod 2)]
        RationalCanonicalModel Λ) := by
  rfl

/-! ## Centralizer dimensions, balanced forms, and centralizer carriers -/

/-- Combinatorial centralizer dimension `c(Λ) = ∑_φ deg(φ) ∑_j (λ'_{φ, j})^2` of type `Λ`. -/
def centralizerDim {n : ℕ} (Λ : RationalCanonicalType n) : ℕ :=
  Λ.partSize.sum fun φ _ ↦
    φ.1.natDegree * ((Λ.partition φ).conjugate.parts.map fun x ↦ x ^ 2).sum

/-- Definitional unfolding of `centralizerDim`. -/
theorem centralizerDim_def {n : ℕ} (Λ : RationalCanonicalType n) :
    centralizerDim Λ =
      Λ.partSize.sum fun φ _ ↦
        φ.1.natDegree * ((Λ.partition φ).conjugate.parts.map fun x ↦ x ^ 2).sum := by
  rfl

/-- For any partition `μ` of `m` with sorted parts `L = μ.parts.sort (· ≥ ·)`, the sum of squares
of the parts of `μ.conjugate` equals `∑_{i, j} min L[i] L[j]`. -/
theorem sum_sq_conjugate_parts_eq_sum_min {m : ℕ} (μ : m.Partition) :
    ((μ.conjugate.parts.map fun x ↦ x ^ 2).sum) =
      ∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
        ∑ j : Fin (μ.parts.sort (· ≥ ·)).length,
          min (μ.parts.sort (· ≥ ·))[i] (μ.parts.sort (· ≥ ·))[j] := by
  let L := μ.parts.sort (· ≥ ·)
  rw [Nat.Partition.sum_map_conjugate_parts μ (fun x ↦ x ^ 2) rfl
    (fun a ha ↦ (Multiset.le_sum_of_mem ha).trans μ.parts_sum.le)]
  have hL : List.ofFn (fun i : Fin L.length ↦ L[i]) = L :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hparts : μ.parts = Multiset.ofList (List.ofFn fun i : Fin L.length ↦ L[i]) := by
    rw [hL]
    exact (Multiset.sort_eq _ _).symm
  have hcard : ∀ k : ℕ,
      (μ.parts.filter (k < ·)).card =
        ∑ i : Fin L.length, if k < L[i] then 1 else 0 := by
    intro k
    have huniv : (List.finRange L.length : Multiset (Fin L.length)) = Finset.univ.val := rfl
    conv_lhs => rw [hparts]
    rw [List.ofFn_eq_map, ← Multiset.map_coe, huniv, Multiset.filter_map, Multiset.card_map]
    change ((Finset.univ.filter fun i : Fin L.length ↦ k < L[i]).val).card = _
    rw [← Finset.card_def, Finset.card_filter]
  have hsq : ∀ k : ℕ,
      ((μ.parts.filter (k < ·)).card) ^ 2 =
        ∑ i : Fin L.length, ∑ j : Fin L.length, if k < min L[i] L[j] then 1 else 0 := by
    intro k
    rw [hcard k, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> omega
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem : L[i] ∈ μ.parts := (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
  have hmin_le : min L[i] L[j] ≤ m :=
    (min_le_left _ _).trans ((Multiset.le_sum_of_mem hmem).trans μ.parts_sum.le)
  rw [← Finset.card_filter]
  have hfilt : (Finset.range m).filter (fun k ↦ k < min L[i] L[j]) =
      Finset.range (min L[i] L[j]) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt, Finset.card_range]

/-- Pairwise-minimum formula `c(Λ) = ∑_{φ ∈ supp} deg(φ) ∑_{i, j} min(λ_{φ, i}, λ_{φ, j})`. -/
theorem centralizerDim_eq_sum_min {n : ℕ} (Λ : RationalCanonicalType n) :
    centralizerDim Λ =
      ∑ φ : Λ.partSize.support,
        φ.1.1.natDegree *
          ∑ i : Fin (Λ.sortedParts φ.1).length,
            ∑ j : Fin (Λ.sortedParts φ.1).length,
              min (Λ.sortedParts φ.1)[i] (Λ.sortedParts φ.1)[j] := by
  have hφ : ∀ φ : Λ.partSize.support,
      φ.1.1.natDegree *
          (∑ i : Fin (Λ.sortedParts φ.1).length,
            ∑ j : Fin (Λ.sortedParts φ.1).length,
              min (Λ.sortedParts φ.1)[i] (Λ.sortedParts φ.1)[j]) =
        φ.1.1.natDegree * ((Λ.partition φ.1).conjugate.parts.map fun x ↦ x ^ 2).sum := by
    intro φ
    rw [sum_sq_conjugate_parts_eq_sum_min (Λ.partition φ.1)]
    rfl
  symm
  simp_rw [hφ]
  rw [Finset.univ_eq_attach, centralizerDim_def, Finsupp.sum]
  exact Finset.sum_attach Λ.partSize.support
    fun φ ↦ φ.1.natDegree * ((Λ.partition φ).conjugate.parts.map fun x ↦ x ^ 2).sum

/-- For every rational canonical type `Λ` of size `n`, `n + centralizerDim Λ` is even. -/
theorem even_add_centralizerDim {n : ℕ} (Λ : RationalCanonicalType n) :
    Even (n + centralizerDim Λ) := by
  nth_rw 1 [← Λ.sum_deg_mul_size]
  rw [centralizerDim_def, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.even_sum _ fun φ _ ↦ ?_
  rw [← mul_add]
  nth_rw 1 [← ((Λ.partition φ).conjugate).parts_sum]
  have hmap :
      (Λ.partition φ).conjugate.parts.sum +
        ((Λ.partition φ).conjugate.parts.map fun x ↦ x ^ 2).sum =
      ((Λ.partition φ).conjugate.parts.map fun x ↦ x + x ^ 2).sum := by
    conv_lhs =>
      enter [1]
      rw [← Multiset.map_id' (Λ.partition φ).conjugate.parts]
    rw [← Multiset.sum_map_add]
  rw [hmap]
  refine Even.mul_left ?_ _
  induction (Λ.partition φ).conjugate.parts using Multiset.induction_on with
  | empty => exact Even.zero
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    have ha : Even (a + a ^ 2) := by
      have hmul : a + a ^ 2 = a * (a + 1) := by ring
      rw [hmul]
      exact Nat.even_mul_succ_self a
    exact ha.add ih

/-- Combinatorial dimension `s(Λ) = (n + c(Λ)) / 2` of symmetric balanced bilinear forms. -/
def symmBalancedDim {n : ℕ} (Λ : RationalCanonicalType n) : ℕ :=
  (n + centralizerDim Λ) / 2

/-- Definitional unfolding of `symmBalancedDim`. -/
theorem symmBalancedDim_def {n : ℕ} (Λ : RationalCanonicalType n) :
    symmBalancedDim Λ = (n + centralizerDim Λ) / 2 := by
  rfl

/-- Exact division identity `2 * symmBalancedDim Λ = n + centralizerDim Λ`. -/
theorem two_mul_symmBalancedDim {n : ℕ} (Λ : RationalCanonicalType n) :
    2 * symmBalancedDim Λ = n + centralizerDim Λ := by
  rcases even_add_centralizerDim Λ with ⟨k, hk⟩
  rw [symmBalancedDim_def, hk, ← two_mul, Nat.mul_div_cancel_left _ (by positivity)]

/-- The finite set of symmetric matrices in `M_n(𝔽₂)` having rational canonical type `Λ`. -/
noncomputable def symmTypeFinset {n : ℕ} (Λ : RationalCanonicalType n) :
    Finset (Matrix (Fin n) (Fin n) (ZMod 2)) :=
  @Finset.filter _ (fun X ↦ X.IsSymm ∧ HasRationalCanonicalType X Λ)
    (Classical.decPred _) Finset.univ

/-- Unfolding of `symmTypeFinset` as a `Finset.filter`. -/
theorem symmTypeFinset_def {n : ℕ} (Λ : RationalCanonicalType n)
    [DecidablePred fun X : Matrix (Fin n) (Fin n) (ZMod 2) ↦
      X.IsSymm ∧ HasRationalCanonicalType X Λ] :
    symmTypeFinset Λ = Finset.univ.filter fun X ↦ X.IsSymm ∧ HasRationalCanonicalType X Λ := by
  ext X
  simp [symmTypeFinset]

/-- Membership in `symmTypeFinset Λ`. -/
@[simp]
theorem mem_symmTypeFinset_iff {n : ℕ} {Λ : RationalCanonicalType n}
    {X : Matrix (Fin n) (Fin n) (ZMod 2)} :
    X ∈ symmTypeFinset Λ ↔ X.IsSymm ∧ HasRationalCanonicalType X Λ := by
  simp [symmTypeFinset]

/-- The number `S(Λ)` of symmetric `n × n` matrices over `𝔽₂` of rational canonical type `Λ`. -/
noncomputable def symmTypeCount {n : ℕ} (Λ : RationalCanonicalType n) : ℕ :=
  (symmTypeFinset Λ).card

/-- Definitional unfolding of `symmTypeCount`. -/
theorem symmTypeCount_def {n : ℕ} (Λ : RationalCanonicalType n) :
    symmTypeCount Λ = (symmTypeFinset Λ).card := by
  rfl

/-- A bilinear form `B` on `V` is `T`-balanced if `B (T u) v = B u (T v)` for all `u, v`. -/
def IsBalancedBilinForm {V K : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (B : LinearMap.BilinForm K V) : Prop :=
  ∀ u v : V, B (T u) v = B u (T v)

/-- Definitional unfolding of `IsBalancedBilinForm`. -/
theorem isBalancedBilinForm_def {V K : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) :
    IsBalancedBilinForm T = fun B : LinearMap.BilinForm K V ↦ ∀ u v : V, B (T u) v = B u (T v) := by
  rfl

/-- Characterization of `IsBalancedBilinForm`. -/
@[simp]
theorem isBalancedBilinForm_iff {V K : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {T : V →ₗ[K] V} {B : LinearMap.BilinForm K V} :
    IsBalancedBilinForm T B ↔ ∀ u v : V, B (T u) v = B u (T v) := by
  rfl

/-- The submodule of symmetric `T`-balanced bilinear forms on `V`. -/
def symmBalancedSubmodule {V K : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) : Submodule K (LinearMap.BilinForm K V) where
  carrier := {B | B.IsSymm ∧ IsBalancedBilinForm T B}
  zero_mem' := ⟨LinearMap.BilinForm.isSymm_zero, fun _ _ ↦ by simp⟩
  add_mem' {B₁ B₂} h₁ h₂ :=
    ⟨h₁.1.add h₂.1, fun u v ↦ by simp [h₁.2 u v, h₂.2 u v]⟩
  smul_mem' c {B} h :=
    ⟨h.1.smul c, fun u v ↦ by simp [h.2 u v]⟩

/-- Definitional unfolding of the carrier of `symmBalancedSubmodule`. -/
theorem symmBalancedSubmodule_def {V K : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) :
    (symmBalancedSubmodule T : Set (LinearMap.BilinForm K V)) =
      {B | B.IsSymm ∧ IsBalancedBilinForm T B} := by
  rfl

/-- Membership in `symmBalancedSubmodule T`. -/
@[simp]
theorem mem_symmBalancedSubmodule_iff {V K : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {T : V →ₗ[K] V} {B : LinearMap.BilinForm K V} :
    B ∈ symmBalancedSubmodule T ↔ B.IsSymm ∧ IsBalancedBilinForm T B := by
  rfl

/-- The `GL_n(𝔽₂)`-centralizer subgroup `{g ∈ GL_n(𝔽₂) : g T = T g}` of `T`. -/
def glCentralizer {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Subgroup (GL (Fin n) (ZMod 2)) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) (ZMod 2)) * T =
    T * (g : Matrix (Fin n) (Fin n) (ZMod 2))}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    dsimp at hg hh ⊢
    rw [mul_assoc, hh, ← mul_assoc, hg, mul_assoc]
  inv_mem' {g} hg := by
    dsimp at hg ⊢
    calc
      (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T
          = (↑g⁻¹ * T) * (↑g * ↑g⁻¹) := by simp
      _ = ↑g⁻¹ * (T * ↑g) * ↑g⁻¹ := by simp only [mul_assoc]
      _ = ↑g⁻¹ * (↑g * T) * ↑g⁻¹ := by rw [hg]
      _ = (↑g⁻¹ * ↑g) * T * ↑g⁻¹ := by simp only [mul_assoc]
      _ = T * ↑g⁻¹ := by simp

/-- Definitional unfolding of the carrier of `glCentralizer`. -/
theorem glCentralizer_def {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (glCentralizer T : Set (GL (Fin n) (ZMod 2))) =
      {g : GL (Fin n) (ZMod 2) | (g : Matrix (Fin n) (Fin n) (ZMod 2)) * T =
        T * (g : Matrix (Fin n) (Fin n) (ZMod 2))} := by
  rfl

/-- Membership in `glCentralizer T`. -/
@[simp]
theorem mem_glCentralizer_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {g : GL (Fin n) (ZMod 2)} :
    g ∈ glCentralizer T ↔
      (g : Matrix (Fin n) (Fin n) (ZMod 2)) * T =
        T * (g : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  rfl

/-- The full matrix centralizer subspace `{Z ∈ M_n(𝔽₂) : Z T = T Z}` of `T`. -/
def matrixCentralizerSubmodule {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) where
  carrier := {Z | Z * T = T * Z}
  zero_mem' := by simp
  add_mem' {Z₁ Z₂} h₁ h₂ := by
    dsimp at h₁ h₂ ⊢
    rw [add_mul, mul_add, h₁, h₂]
  smul_mem' c {Z} h := by
    dsimp at h ⊢
    rw [Matrix.smul_mul, Matrix.mul_smul, h]

/-- Definitional unfolding of `matrixCentralizerSubmodule`. -/
theorem matrixCentralizerSubmodule_def {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (matrixCentralizerSubmodule T : Set (Matrix (Fin n) (Fin n) (ZMod 2))) =
      {Z | Z * T = T * Z} := by
  rfl

/-- Membership in `matrixCentralizerSubmodule T`. -/
@[simp]
theorem mem_matrixCentralizerSubmodule_iff {n : ℕ} {T Z : Matrix (Fin n) (Fin n) (ZMod 2)} :
    Z ∈ matrixCentralizerSubmodule T ↔ Z * T = T * Z := by
  rfl

/-- `matrixCentralizerSubmodule T` coincides with the underlying submodule of
`Subalgebra.centralizer (ZMod 2) {T}`. -/
theorem matrixCentralizerSubmodule_eq_subalgebraCentralizer {n : ℕ}
    (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matrixCentralizerSubmodule T =
      (Subalgebra.centralizer (ZMod 2)
        ({T} : Set (Matrix (Fin n) (Fin n) (ZMod 2)))).toSubmodule := by
  ext Z
  simp [Subalgebra.mem_centralizer_iff, eq_comm]

/-- The symmetric matrix centralizer subspace `{Y ∈ Sym_n(𝔽₂) : Y X = X Y}` of `X`. -/
def symmCentralizerSubmodule {n : ℕ} (X : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) where
  carrier := {Y | Y.IsSymm ∧ Y * X = X * Y}
  zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩
  add_mem' {Y₁ Y₂} h₁ h₂ :=
    ⟨h₁.1.add h₂.1, by rw [add_mul, mul_add, h₁.2, h₂.2]⟩
  smul_mem' c {Y} h :=
    ⟨h.1.smul c, by rw [Matrix.smul_mul, Matrix.mul_smul, h.2]⟩

/-- Definitional unfolding of `symmCentralizerSubmodule`. -/
theorem symmCentralizerSubmodule_def {n : ℕ} (X : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (symmCentralizerSubmodule X : Set (Matrix (Fin n) (Fin n) (ZMod 2))) =
      {Y | Y.IsSymm ∧ Y * X = X * Y} := by
  rfl

/-- Membership in `symmCentralizerSubmodule X`. -/
@[simp]
theorem mem_symmCentralizerSubmodule_iff {n : ℕ} {X Y : Matrix (Fin n) (Fin n) (ZMod 2)} :
    Y ∈ symmCentralizerSubmodule X ↔ Y.IsSymm ∧ Y * X = X * Y := by
  rfl

/-! ## Dimension and realization of rational canonical models -/

private abbrev PrimQuot (φ : MonicIrreducibleF2) (a : ℕ) : Type :=
  Polynomial (ZMod 2) ⧸ Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))

/-- For a nonzero polynomial `f` over `𝔽₂`, the quotient `𝔽₂[X] / (f)` is finite over `𝔽₂`. -/
theorem moduleFinite_quotient_span_of_ne_zero {f : Polynomial (ZMod 2)} (hf : f ≠ 0) :
    Module.Finite (ZMod 2)
      (Polynomial (ZMod 2) ⧸ Ideal.span ({f} : Set (Polynomial (ZMod 2)))) :=
  (AdjoinRoot.powerBasis hf).finite

/-- For a monic irreducible `φ` over `𝔽₂`, `𝔽₂[X] / (φ^a)` has `𝔽₂`-dimension `deg(φ) * a`. -/
theorem finrank_quotient_span_monic_pow (φ : MonicIrreducibleF2) (a : ℕ) :
    Module.finrank (ZMod 2)
      (Polynomial (ZMod 2) ⧸ Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))) =
    φ.1.natDegree * a := by
  rw [finrank_quotient_span_eq_natDegree, Polynomial.natDegree_pow, mul_comm]

/-- `RationalCanonicalModel Λ` is finite-dimensional over `𝔽₂`. -/
theorem moduleFinite_rationalCanonicalModel {n : ℕ} (Λ : RationalCanonicalType n) :
    Module.Finite (ZMod 2) (RationalCanonicalModel Λ) := by
  have h1 : ∀ (φ : Λ.partSize.support) (i : Fin (Λ.sortedParts φ.1).length),
      Module.Finite (ZMod 2) (PrimQuot φ.1 (Λ.sortedParts φ.1)[i]) :=
    fun φ _ ↦ moduleFinite_quotient_span_of_ne_zero (pow_ne_zero _ φ.1.ne_zero)
  infer_instance

/-- The `𝔽₂`-dimension of `RationalCanonicalModel Λ` equals `n`. -/
@[simp]
theorem finrank_rationalCanonicalModel {n : ℕ} (Λ : RationalCanonicalType n) :
    Module.finrank (ZMod 2) (RationalCanonicalModel Λ) = n := by
  have h1 : ∀ (φ : Λ.partSize.support) (i : Fin (Λ.sortedParts φ.1).length),
      Module.Finite (ZMod 2) (PrimQuot φ.1 (Λ.sortedParts φ.1)[i]) :=
    fun φ _ ↦ moduleFinite_quotient_span_of_ne_zero (pow_ne_zero _ φ.1.ne_zero)
  rw [Module.finrank_pi_fintype]
  have hinner : ∀ φ : Λ.partSize.support,
      Module.finrank (ZMod 2) (∀ i : Fin (Λ.sortedParts φ.1).length,
        PrimQuot φ.1 (Λ.sortedParts φ.1)[i]) = φ.1.1.natDegree * Λ.partSize φ.1 := by
    intro φ
    rw [Module.finrank_pi_fintype]
    simp_rw [finrank_quotient_span_monic_pow, ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_def, ← Λ.sum_sortedParts]
    congr 1
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
  simp_rw [hinner]
  refine Eq.trans ?_ Λ.sum_deg_mul_size
  rw [Finset.univ_eq_attach, Finsupp.sum]
  exact Finset.sum_attach Λ.partSize.support fun φ ↦ φ.1.natDegree * Λ.partSize φ

/-- Every rational canonical type `Λ` of size `n` is realized by some matrix `T ∈ M_n(𝔽₂)`. -/
theorem exists_matrix_hasRationalCanonicalType {n : ℕ} (Λ : RationalCanonicalType n) :
    ∃ T : Matrix (Fin n) (Fin n) (ZMod 2), HasRationalCanonicalType T Λ := by
  have hfin : Module.Finite (ZMod 2) (RationalCanonicalModel Λ) :=
    moduleFinite_rationalCanonicalModel Λ
  have hrank : Module.finrank (ZMod 2) (Fin n → ZMod 2) =
      Module.finrank (ZMod 2) (RationalCanonicalModel Λ) := by
    rw [Module.finrank_fin_fun, finrank_rationalCanonicalModel]
  let e := LinearEquiv.ofFinrankEq (Fin n → ZMod 2) (RationalCanonicalModel Λ) hrank
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    e.symm.toLinearMap ∘ₗ
      (Algebra.lsmul (ZMod 2) (ZMod 2) (RationalCanonicalModel Λ) (X : Polynomial (ZMod 2))) ∘ₗ
      e.toLinearMap
  refine ⟨LinearMap.toMatrix' L, ⟨LinearEquiv.ofAEval (Matrix.toLin' (LinearMap.toMatrix' L)) e ?_⟩⟩
  intro v
  rw [Matrix.toLin'_toMatrix']
  exact e.apply_symm_apply ((X : Polynomial (ZMod 2)) • e v)

end Papers.arxiv_2607_15294
