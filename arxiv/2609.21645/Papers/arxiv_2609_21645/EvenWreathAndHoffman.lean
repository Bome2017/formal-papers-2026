module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee, Abisek Dewan, Rajiv
   Mishra, "Even-Intersecting Families of Permutations", arXiv:2609.21645,
   https://arxiv.org/abs/2609.21645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalCayleyExtra
public import PaperLib.Combinatorics.SpectralGraph.WeightedHoffmanExt
public import PaperLib.Data.Nat.DoubleFactorial
public import PaperLib.Optimization.LinearProgramming.MixedForm
public import Papers.arxiv_2609_21645.Defs
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Even-`n` Wreath-Product Lower Bound and Weighted Hoffman LP Bridge

Formalization of the even-`n` lower bound (`n!! ≤ M(n)` via `S_2 ≀ S_{n/2}`) and the
weighted Hoffman / mixed-LP bridge (`lem:Weighted_Adjacency_eigenvlues` and §4.1
`subsec:Even_intersecting_family_even_n`) for *Even-Intersecting Families of Permutations*
(`arXiv:2609.21645`, `main.tex` lines 221–231, 569–581, and 1172–1308).

## Main declarations

* Part 1 (`n!! ≤ M(n)`): `Papers.arxiv_2609_21645.finProdBoolEquiv`,
  `Papers.arxiv_2609_21645.evenWreathFamily`, `Papers.arxiv_2609_21645.card_evenWreathFamily`,
  `Papers.arxiv_2609_21645.isEvenIntersecting_evenWreathFamily`,
  `Papers.arxiv_2609_21645.doubleFactorial_le_maxEvenIntersecting`.
* Part 2 (weighted Cayley spectrum): `Papers.arxiv_2609_21645.oddConjWeights`,
  `Papers.arxiv_2609_21645.oddPermWeights`,
  `Papers.arxiv_2609_21645.weightedOddMatrix`,
  `Papers.arxiv_2609_21645.weightedOddMatrix_mem_weightedAdjSet`,
  `Papers.arxiv_2609_21645.hasConstRowSum_weightedOddMatrix`,
  `Papers.arxiv_2609_21645.cayleyEigenvalue_oddConjWeights`,
  `Papers.arxiv_2609_21645.exists_weightedMinEigenvalue_eq_characterSum`.
* Part 3 (mixed LP and Hoffman bridge): `Papers.arxiv_2609_21645.EvenLPVar`,
  `Papers.arxiv_2609_21645.EvenLPIneqIdx`,
  `Papers.arxiv_2609_21645.abs_spechtCharValue_le_standardCount`,
  `Papers.arxiv_2609_21645.exists_evenLP_primalFeasible`,
  `Papers.arxiv_2609_21645.exists_evenLP_dualFeasible`,
  `Papers.arxiv_2609_21645.maxEvenIntersecting_le_of_dual_bound`,
  `Papers.arxiv_2609_21645.maxEvenIntersecting_le_factorial_mul_of_dual_bound`,
  `Papers.arxiv_2609_21645.mem_eigenspace_balancedCharVec_of_oddMatrix_hoffman_eq`.
-/

public section

namespace Papers.arxiv_2609_21645

open scoped Finset Matrix Nat
open Equiv TauCeti

/-! ### Part 1: Even-`n` Wreath-Product Lower Bound (`n!! ≤ M(n)`) -/

section EvenWreathLowerBound

private def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i == 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Canonical bijection `Fin m × Bool ≃ Fin (2 * m)` pairing `(i, false)` and `(i, true)`
for each block `i : Fin m`. -/
def finProdBoolEquiv (m : ℕ) : Fin m × Bool ≃ Fin (2 * m) :=
  ((Equiv.prodCongr (Equiv.refl (Fin m)) boolEquivFinTwo).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm m 2))

private def permCongrMulHom {α β : Type*} (e : α ≃ β) : Perm α →* Perm β where
  toFun := e.permCongr
  map_one' := by ext x; simp
  map_mul' σ τ := by ext x; simp

private noncomputable def evenWreathHom (m : ℕ) :
    WreathProduct (Perm Bool) (Fin m) →* Perm (Fin (2 * m)) :=
  (permCongrMulHom (finProdBoolEquiv m)).comp
    (WreathProduct.imprimitiveToPerm (Perm Bool) (Fin m) Bool)

private theorem evenWreathHom_injective (m : ℕ) : Function.Injective (evenWreathHom m) :=
  (finProdBoolEquiv m).permCongr.injective.comp
    (WreathProduct.imprimitiveToPerm_injective (Perm Bool) (Fin m) Bool)

/-- The imprimitive wreath-product family `S_2 ≀ S_m ≤ S_{2m}` inside `Perm (Fin (2 * m))`. -/
noncomputable def evenWreathFamily (m : ℕ) : Finset (Perm (Fin (2 * m))) := by
  classical
  exact Finset.univ.filter fun σ ↦ σ ∈ Set.range (evenWreathHom m)

private theorem mem_evenWreathFamily_iff (m : ℕ) (σ : Perm (Fin (2 * m))) :
    σ ∈ evenWreathFamily m ↔
      ∃ w : WreathProduct (Perm Bool) (Fin m), evenWreathHom m w = σ := by
  classical
  simp [evenWreathFamily]

/-- Cardinality of the even wreath-product family: `|S_2 ≀ S_m| = (2m)‼`. -/
theorem card_evenWreathFamily (m : ℕ) : #(evenWreathFamily m) = (2 * m)‼ := by
  classical
  let _ := Finite.of_injective _ (evenWreathHom_injective m)
  let _ := Fintype.ofFinite (WreathProduct (Perm Bool) (Fin m))
  have himg : evenWreathFamily m = Finset.univ.image (evenWreathHom m) := by
    ext σ; simp [mem_evenWreathFamily_iff]
  rw [himg, Finset.card_image_of_injective Finset.univ (evenWreathHom_injective m),
    Finset.card_univ, ← Nat.card_eq_fintype_card, WreathProduct.card, Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_bool, Nat.factorial_two, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.doubleFactorial_of_even (even_two_mul m),
    Nat.mul_div_right m zero_lt_two]

private theorem even_card_fixedPoints_of_mem_range_imprimitiveToPerm {m : ℕ}
    {π : Perm (Fin m × Bool)}
    (hπ : π ∈ (WreathProduct.imprimitiveToPerm (Perm Bool) (Fin m) Bool).range) :
    Even (Fintype.card (Function.fixedPoints π)) := by
  classical
  have hflip := WreathProduct.mem_range_imprimitiveToPerm_bool_iff.mp hπ
  have hiff : ∀ (i : Fin m) (b : Bool),
      (i, b) ∈ Function.fixedPoints π ↔ (i, false) ∈ Function.fixedPoints π := by
    intro i b; cases b
    · rfl
    · simp only [Function.mem_fixedPoints_iff]
      exact ⟨fun h ↦ by simpa [h] using hflip (i, true),
        fun h ↦ by simpa [h] using hflip (i, false)⟩
  have hcard : Fintype.card (Function.fixedPoints π) =
      Fintype.card ({i : Fin m // (i, false) ∈ Function.fixedPoints π} × Bool) :=
    Fintype.card_congr
      { toFun := fun x ↦ (⟨x.1.1, (hiff x.1.1 x.1.2).mp x.2⟩, x.1.2)
        invFun := fun p ↦ ⟨(p.1.1, p.2), (hiff p.1.1 p.2).mpr p.1.2⟩
        left_inv := fun x ↦ Subtype.ext (Prod.ext rfl rfl)
        right_inv := fun p ↦ Prod.ext (Subtype.ext rfl) rfl }
  rw [hcard, Fintype.card_prod, Fintype.card_bool, mul_comm]
  exact even_two_mul _

private theorem card_fixedPoints_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (π : Perm α) :
    Fintype.card (Function.fixedPoints (e.permCongr π)) =
      Fintype.card (Function.fixedPoints π) :=
  Fintype.card_congr
    { toFun := fun x ↦ ⟨e.symm x.1, by
        have hx := x.2; rw [Function.mem_fixedPoints_iff] at hx ⊢
        simpa [Equiv.permCongr_apply] using congrArg e.symm hx⟩
      invFun := fun y ↦ ⟨e y.1, by
        have hy := y.2; rw [Function.mem_fixedPoints_iff] at hy ⊢
        simp [Equiv.permCongr_apply, hy]⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }

/-- The wreath product `S_2 ≀ S_m` is even-intersecting in `S_{2m}`. -/
theorem isEvenIntersecting_evenWreathFamily (m : ℕ) :
    IsEvenIntersecting (evenWreathFamily m) := by
  rw [isEvenIntersecting_iff_fixedPoints_mul_inv]
  intro σ hσ τ hτ _
  obtain ⟨w₁, rfl⟩ := (mem_evenWreathFamily_iff m σ).mp hσ
  obtain ⟨w₂, rfl⟩ := (mem_evenWreathFamily_iff m τ).mp hτ
  have hmul : evenWreathHom m w₁ * (evenWreathHom m w₂)⁻¹ = evenWreathHom m (w₁ * w₂⁻¹) := by
    rw [← map_inv, ← map_mul]
  rw [hmul]
  change Even (Fintype.card (Function.fixedPoints ((finProdBoolEquiv m).permCongr
    (WreathProduct.imprimitiveToPerm (Perm Bool) (Fin m) Bool (w₁ * w₂⁻¹)))))
  rw [card_fixedPoints_permCongr]
  exact even_card_fixedPoints_of_mem_range_imprimitiveToPerm ⟨w₁ * w₂⁻¹, rfl⟩

/-- **Even-`n` wreath-product lower bound**: for every even `n`, `n‼ ≤ M(n)`. -/
theorem doubleFactorial_le_maxEvenIntersecting {n : ℕ} (hn : Even n) :
    n‼ ≤ maxEvenIntersecting n := by
  obtain ⟨m, rfl⟩ := hn
  rw [← two_mul, ← card_evenWreathFamily m]
  exact card_le_maxEvenIntersecting_of_isEvenIntersecting (isEvenIntersecting_evenWreathFamily m)

end EvenWreathLowerBound

/-! ### Part 2: Class-Weighted Cayley Matrix on `S_n` and Spectrum -/

section WeightedOddCayley

/-- Conjugacy-class weight `c_ρ = ω_ρ / |X_ρ|` supported on `𝒪_n = oddFixedPartitions n`. -/
noncomputable def oddConjWeights (n : ℕ) (ω : n.Partition → ℝ)
    (C : ConjClasses (Perm (Fin n))) : ℝ :=
  let ρ := (partitionEquivConjClasses n).symm C
  if ρ ∈ oddFixedPartitions n then ω ρ / (Nat.card C.carrier : ℝ) else 0

theorem oddConjWeights_def (n : ℕ) (ω : n.Partition → ℝ)
    (C : ConjClasses (Perm (Fin n))) :
    oddConjWeights n ω C = let ρ := (partitionEquivConjClasses n).symm C
      if ρ ∈ oddFixedPartitions n then ω ρ / (Nat.card C.carrier : ℝ) else 0 := (rfl)

theorem oddConjWeights_apply (n : ℕ) (ω : n.Partition → ℝ)
    (C : ConjClasses (Perm (Fin n))) :
    oddConjWeights n ω C = if (partitionEquivConjClasses n).symm C ∈ oddFixedPartitions n then
      ω ((partitionEquivConjClasses n).symm C) / (Nat.card C.carrier : ℝ) else 0 := (rfl)

/-- Permutation-level conjugation-invariant weight `g ↦ oddConjWeights n ω (ConjClasses.mk g)`
on `S_n`. -/
noncomputable def oddPermWeights (n : ℕ) (ω : n.Partition → ℝ) (g : Perm (Fin n)) : ℝ :=
  oddConjWeights n ω (ConjClasses.mk g)

theorem oddPermWeights_def (n : ℕ) (ω : n.Partition → ℝ) :
    oddPermWeights n ω = fun g ↦ oddConjWeights n ω (ConjClasses.mk g) := (rfl)

@[simp, grind =]
theorem oddPermWeights_apply (n : ℕ) (ω : n.Partition → ℝ) (g : Perm (Fin n)) :
    oddPermWeights n ω g = oddConjWeights n ω (ConjClasses.mk g) := (rfl)

/-- The weighted adjacency matrix `A = ∑_{ρ ∈ 𝒪_n} (ω_ρ / |X_ρ|) A_ρ` of `Γ = Cay(S_n, O_n)`. -/
noncomputable def weightedOddMatrix (n : ℕ) (ω : n.Partition → ℝ) :
    Matrix (Perm (Fin n)) (Perm (Fin n)) ℝ :=
  RepresentationTheory.realRightWalkMatrix (oddPermWeights n ω)

theorem weightedOddMatrix_def (n : ℕ) (ω : n.Partition → ℝ) :
    weightedOddMatrix n ω = RepresentationTheory.realRightWalkMatrix (oddPermWeights n ω) := (rfl)

@[simp, grind =]
theorem weightedOddMatrix_apply (n : ℕ) (ω : n.Partition → ℝ) (u v : Perm (Fin n)) :
    weightedOddMatrix n ω u v = oddConjWeights n ω (ConjClasses.mk (v * u⁻¹)) := (rfl)

/-- Conjugacy-class weights are invariant under group inversion. -/
theorem oddConjWeights_mk_inv (n : ℕ) (ω : n.Partition → ℝ) (g : Perm (Fin n)) :
    oddConjWeights n ω (ConjClasses.mk g⁻¹) = oddConjWeights n ω (ConjClasses.mk g) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj.mpr
    (Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv g))]

/-- Permutation-level weights are invariant under inversion. -/
theorem oddPermWeights_inv (n : ℕ) (ω : n.Partition → ℝ) (g : Perm (Fin n)) :
    oddPermWeights n ω g⁻¹ = oddPermWeights n ω g :=
  oddConjWeights_mk_inv n ω g

/-- Permutation-level weights are invariant under conjugation. -/
theorem oddPermWeights_conj (n : ℕ) (ω : n.Partition → ℝ) (s t : Perm (Fin n)) :
    oddPermWeights n ω (t * s * t⁻¹) = oddPermWeights n ω s := by
  simp only [oddPermWeights_apply]
  exact congrArg (oddConjWeights n ω)
    (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨t, rfl⟩).symm)

/-- The weighted Cayley matrix `weightedOddMatrix n ω` is real symmetric. -/
theorem isSymm_weightedOddMatrix (n : ℕ) (ω : n.Partition → ℝ) :
    (weightedOddMatrix n ω).IsSymm := by
  rw [weightedOddMatrix_def]
  exact (RepresentationTheory.isHermitian_realRightWalkMatrix (oddPermWeights_inv n ω)).isSymm

/-- For even `n`, the identity conjugacy class receives weight `0`. -/
theorem oddConjWeights_mk_one {n : ℕ} (hn : Even n) (ω : n.Partition → ℝ) :
    oddConjWeights n ω (ConjClasses.mk 1) = 0 := by
  rw [oddConjWeights_apply]
  have hnot : (partitionEquivConjClasses n).symm (ConjClasses.mk 1) ∉ oddFixedPartitions n := by
    rw [mem_oddFixedPartitions_iff, partMultiplicity_one_partitionEquivConjClasses_symm]
    have hcard : Fintype.card (Function.fixedPoints (1 : Perm (Fin n))) = n := by simp
    rwa [hcard, Nat.not_odd_iff_even]
  exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim

/-- For even `n`, `weightedOddMatrix n ω` is an admissible weighted adjacency matrix of
`oddFixedCayleyGraph n`. -/
theorem weightedOddMatrix_mem_weightedAdjSet {n : ℕ} (hn : Even n) (ω : n.Partition → ℝ) :
    weightedOddMatrix n ω ∈ (oddFixedCayleyGraph n).weightedAdjSet := by
  rw [oddFixedCayleyGraph_def, weightedOddMatrix_def]
  refine SimpleGraph.realRightWalkMatrix_mem_weightedAdjSet (oddPermWeights_inv n ω)
    (oddPermWeights_conj n ω) (oddConjWeights_mk_one hn ω) ?_
  intro g _ hne
  rw [oddPermWeights_apply, oddConjWeights_apply] at hne
  have hmem : (partitionEquivConjClasses n).symm (ConjClasses.mk g) ∈ oddFixedPartitions n := by
    by_contra hnot; exact hne (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
  exact (mem_oddFixedPermSet_iff_mem_oddFixedPartitions g).mpr hmem

private theorem natCard_carrier_partitionEquivConjClasses_pos (n : ℕ) (ρ : n.Partition) :
    0 < Nat.card (partitionEquivConjClasses n ρ).carrier := by
  have hmul := card_carrier_partitionEquivConjClasses_mul_zPart ρ
  have hfac : 0 < n ! := Nat.factorial_pos n
  exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; exact hfac.ne' hmul.symm

/-- Normalized weights `∑ ω_ρ = 1` give constant row sum `1`. -/
theorem hasConstRowSum_weightedOddMatrix {n : ℕ} {ω : n.Partition → ℝ}
    (hω : ∑ ρ ∈ oddFixedPartitions n, ω ρ = 1) :
    (weightedOddMatrix n ω).HasConstRowSum 1 := by
  have hrow := RepresentationTheory.hasConstRowSum_realRightWalkMatrix_conjClasses
    (oddConjWeights n ω)
  have hsum :
      ∑ C : ConjClasses (Perm (Fin n)), (Nat.card C.carrier : ℝ) * oddConjWeights n ω C = 1 := by
    calc ∑ C : ConjClasses (Perm (Fin n)), (Nat.card C.carrier : ℝ) * oddConjWeights n ω C
        = ∑ ρ : n.Partition, (Nat.card (partitionEquivConjClasses n ρ).carrier : ℝ) *
            oddConjWeights n ω (partitionEquivConjClasses n ρ) :=
          (Fintype.sum_equiv (partitionEquivConjClasses n) _ _ fun _ ↦ rfl).symm
      _ = ∑ ρ : n.Partition, if ρ ∈ oddFixedPartitions n then ω ρ else 0 :=
          Finset.sum_congr rfl fun ρ _ ↦ by
            rw [oddConjWeights_apply, Equiv.symm_apply_apply]
            split_ifs with hρ
            · exact mul_div_cancel₀ _
                (Nat.cast_ne_zero.mpr (natCard_carrier_partitionEquivConjClasses_pos n ρ).ne')
            · exact mul_zero _
      _ = ∑ ρ ∈ oddFixedPartitions n, ω ρ := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = 1 := hω
  rw [hsum] at hrow
  simpa [weightedOddMatrix_def, oddPermWeights_def] using hrow

/-- Degree of the `lam`-th irreducible character of `S_n` equals `f^lam`. -/
theorem characterDegree_partitionEquivIrreducibleIndex {n : ℕ} (lam : n.Partition) :
    characterDegree ℂ (G := Perm (Fin n)) (partitionEquivIrreducibleIndex n lam) =
      standardCount (YoungDiagram.ofPartition lam) := by
  have h1 : (characterDegree ℂ (G := Perm (Fin n))
      (partitionEquivIrreducibleIndex n lam) : ℂ) =
      (standardCount (YoungDiagram.ofPartition lam) : ℂ) := by
    rw [← irreducibleCharacter_one ℂ (partitionEquivIrreducibleIndex n lam),
      irreducibleCharacter_partitionEquivIrreducibleIndex, spechtChar_one, finrank_spechtModule]
    simp
  exact Nat.cast_injective h1

/-- **Class-weighted Cayley eigenvalue formula**: the `lam`-eigenvalue of `weightedOddMatrix n ω`
equals `∑_{ρ ∈ 𝒪_n} ω_ρ χ^lam(ρ) / f^lam`. -/
theorem cayleyEigenvalue_oddConjWeights (n : ℕ) (ω : n.Partition → ℝ) (lam : n.Partition) :
    (RepresentationTheory.cayleyEigenvalue (fun g ↦ (oddPermWeights n ω g : ℂ))
      (irreducibleRepresentation ℂ (G := Perm (Fin n))
        (partitionEquivIrreducibleIndex n lam))).re =
      ∑ ρ ∈ oddFixedPartitions n,
        ω ρ * (spechtCharValue lam ρ : ℝ) /
          (standardCount (YoungDiagram.ofPartition lam) : ℝ) := by
  have heig := RepresentationTheory.cayleyEigenvalue_comp_mk_irreducibleRepresentation
    (G := Perm (Fin n)) (fun C ↦ (oddConjWeights n ω C : ℂ))
    (partitionEquivIrreducibleIndex n lam)
  rw [show (fun g ↦ (oddPermWeights n ω g : ℂ)) =
      (fun g ↦ (oddConjWeights n ω (ConjClasses.mk g) : ℂ)) from rfl,
    heig, characterDegree_partitionEquivIrreducibleIndex]
  have hsum :
      (∑ C : ConjClasses (Perm (Fin n)), (Nat.card C.carrier : ℂ) *
          (oddConjWeights n ω C : ℂ) *
          characterTable ℂ (Perm (Fin n)) (partitionEquivIrreducibleIndex n lam) C) =
        ∑ ρ : n.Partition, (Nat.card (partitionEquivConjClasses n ρ).carrier : ℂ) *
          (oddConjWeights n ω (partitionEquivConjClasses n ρ) : ℂ) *
          (spechtCharValue lam ρ : ℂ) :=
    (Fintype.sum_equiv (partitionEquivConjClasses n) _ _ fun ρ ↦ by
      rw [characterTable_partitionEquivIrreducibleIndex, symmetricCharacterTable_apply]).symm
  have hreal :
      (((∑ ρ : n.Partition, (Nat.card (partitionEquivConjClasses n ρ).carrier : ℂ) *
            (oddConjWeights n ω (partitionEquivConjClasses n ρ) : ℂ) *
            (spechtCharValue lam ρ : ℂ)) /
          (standardCount (YoungDiagram.ofPartition lam) : ℂ)) : ℂ) =
        (((∑ ρ : n.Partition, (Nat.card (partitionEquivConjClasses n ρ).carrier : ℝ) *
            oddConjWeights n ω (partitionEquivConjClasses n ρ) *
            (spechtCharValue lam ρ : ℝ)) /
          (standardCount (YoungDiagram.ofPartition lam) : ℝ)) : ℝ) := by push_cast; rfl
  rw [hsum, hreal, Complex.ofReal_re]
  have hterm :
      ∑ ρ : n.Partition, (Nat.card (partitionEquivConjClasses n ρ).carrier : ℝ) *
          oddConjWeights n ω (partitionEquivConjClasses n ρ) *
          (spechtCharValue lam ρ : ℝ) =
        ∑ ρ ∈ oddFixedPartitions n, ω ρ * (spechtCharValue lam ρ : ℝ) := by
    calc
      ∑ ρ : n.Partition, (Nat.card (partitionEquivConjClasses n ρ).carrier : ℝ) *
            oddConjWeights n ω (partitionEquivConjClasses n ρ) *
            (spechtCharValue lam ρ : ℝ)
          = ∑ ρ : n.Partition,
              if ρ ∈ oddFixedPartitions n then ω ρ * (spechtCharValue lam ρ : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            rw [oddConjWeights_apply, Equiv.symm_apply_apply]
            split_ifs with hρ
            · have hpos : (Nat.card (partitionEquivConjClasses n ρ).carrier : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (natCard_carrier_partitionEquivConjClasses_pos n ρ).ne'
              field_simp [hpos]
            · simp
      _ = ∑ ρ ∈ oddFixedPartitions n, ω ρ * (spechtCharValue lam ρ : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hterm, Finset.sum_div]

private theorem weightedMinEigenvalue_congr_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A B : Matrix V V ℝ} (hAB : A = B) (hA : A.IsSymm) (hB : B.IsSymm) :
    SimpleGraph.weightedMinEigenvalue hA = SimpleGraph.weightedMinEigenvalue hB := by
  subst hAB; rfl

/-- The least eigenvalue of `weightedOddMatrix n ω` is attained at some partition `lam ⊢ n`
and lower-bounds every `lam' ⊢ n` character eigenvalue. -/
theorem exists_weightedMinEigenvalue_eq_characterSum (n : ℕ) (ω : n.Partition → ℝ) :
    (∃ lam : n.Partition,
      SimpleGraph.weightedMinEigenvalue (isSymm_weightedOddMatrix n ω) =
        ∑ ρ ∈ oddFixedPartitions n,
          ω ρ * (spechtCharValue lam ρ : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam) : ℝ)) ∧
    ∀ lam' : n.Partition,
      SimpleGraph.weightedMinEigenvalue (isSymm_weightedOddMatrix n ω) ≤
        ∑ ρ ∈ oddFixedPartitions n,
          ω ρ * (spechtCharValue lam' ρ : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam') : ℝ) := by
  have hsymm : (RepresentationTheory.realRightWalkMatrix (oddPermWeights n ω)).IsSymm := by
    rw [← weightedOddMatrix_def]; exact isSymm_weightedOddMatrix n ω
  obtain ⟨⟨i, hi⟩, hmin⟩ :=
    SimpleGraph.exists_weightedMinEigenvalue_realRightWalkMatrix_irreducibleRepresentation
      hsymm (oddPermWeights_conj n ω)
  have hmin_eq := weightedMinEigenvalue_congr_eq (weightedOddMatrix_def n ω)
    (isSymm_weightedOddMatrix n ω) hsymm
  rw [hmin_eq]
  refine ⟨⟨(partitionEquivIrreducibleIndex n).symm i, ?_⟩, fun lam' ↦ ?_⟩
  · rw [hi, ← cayleyEigenvalue_oddConjWeights n ω
      ((partitionEquivIrreducibleIndex n).symm i), Equiv.apply_symm_apply]
  · exact (hmin (partitionEquivIrreducibleIndex n lam')).trans_eq
      (cayleyEigenvalue_oddConjWeights n ω lam')

end WeightedOddCayley

/-! ### Part 3: Primal-Dual LP (`MixedForm`) and Even Upper Bound Bridge -/

section EvenHoffmanLPBridge

/-- Primal variable index for the even-`n` Hoffman LP: weights `ω_ρ` (`ρ ∈ 𝒪_n`) and `y`. -/
abbrev EvenLPVar (n : ℕ) : Type :=
  {ρ : n.Partition // ρ ∈ oddFixedPartitions n} ⊕ Unit

/-- Inequality constraint index for the even-`n` Hoffman LP: non-trivial partitions
`λ ≠ (n)` and nonnegativity of `ω_ρ` (`ρ ∈ 𝒪_n`). -/
abbrev EvenLPIneqIdx (n : ℕ) : Type :=
  {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n} ⊕
    {ρ : n.Partition // ρ ∈ oddFixedPartitions n}

/-- Equality constraint matrix for the even-`n` Hoffman LP (`∑_{ρ ∈ 𝒪_n} ω_ρ = 1`). -/
def evenLP_Aeq (n : ℕ) : Matrix Unit (EvenLPVar n) ℝ :=
  Matrix.of fun _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

theorem evenLP_Aeq_def (n : ℕ) :
    evenLP_Aeq n = Matrix.of fun _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) := (rfl)

@[simp] theorem evenLP_Aeq_inl (n : ℕ) (u : Unit)
    (ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n}) :
    evenLP_Aeq n u (Sum.inl ρ) = 1 := by rw [evenLP_Aeq_def]; rfl

@[simp] theorem evenLP_Aeq_inr (n : ℕ) (u v : Unit) :
    evenLP_Aeq n u (Sum.inr v) = 0 := by rw [evenLP_Aeq_def]; rfl

/-- Equality right-hand side for the even-`n` Hoffman LP (`1`). -/
def evenLP_beq : Unit → ℝ := fun _ ↦ 1

theorem evenLP_beq_def : evenLP_beq = fun _ : Unit ↦ (1 : ℝ) := (rfl)

@[simp] theorem evenLP_beq_apply (u : Unit) : evenLP_beq u = 1 := by rw [evenLP_beq_def]

/-- Inequality constraint matrix for the even-`n` Hoffman LP:
row `inl lam` encodes `∑ (χ^lam(ρ) / f^lam) ω_ρ + y ≥ 0`, and row `inr ρ` encodes `ω_ρ ≥ 0`. -/
noncomputable def evenLP_Aineq (n : ℕ) : Matrix (EvenLPIneqIdx n) (EvenLPVar n) ℝ :=
  Matrix.of <| Sum.elim
    (fun lam ↦ Sum.elim
      (fun ρ ↦ (spechtCharValue lam.1 ρ.1 : ℝ) /
        (standardCount (YoungDiagram.ofPartition lam.1) : ℝ))
      (fun _ ↦ 1))
    (fun ρ₀ ↦ Sum.elim (fun ρ ↦ if ρ = ρ₀ then 1 else 0) (fun _ ↦ 0))

theorem evenLP_Aineq_def (n : ℕ) :
    evenLP_Aineq n = Matrix.of (Sum.elim
      (fun lam ↦ Sum.elim
        (fun ρ ↦ (spechtCharValue lam.1 ρ.1 : ℝ) /
          (standardCount (YoungDiagram.ofPartition lam.1) : ℝ))
        (fun _ ↦ 1))
      (fun ρ₀ ↦ Sum.elim (fun ρ ↦ if ρ = ρ₀ then 1 else 0) (fun _ ↦ 0))) := (rfl)

@[simp] theorem evenLP_Aineq_inl_inl (n : ℕ)
    (lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n})
    (ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n}) :
    evenLP_Aineq n (Sum.inl lam) (Sum.inl ρ) =
      (spechtCharValue lam.1 ρ.1 : ℝ) / (standardCount (YoungDiagram.ofPartition lam.1) : ℝ) := by
  rw [evenLP_Aineq_def]; rfl

@[simp] theorem evenLP_Aineq_inl_inr (n : ℕ)
    (lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n}) (u : Unit) :
    evenLP_Aineq n (Sum.inl lam) (Sum.inr u) = 1 := by rw [evenLP_Aineq_def]; rfl

@[simp] theorem evenLP_Aineq_inr_inl (n : ℕ)
    (ρ₀ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n}) :
    evenLP_Aineq n (Sum.inr ρ₀) (Sum.inl ρ) = if ρ = ρ₀ then 1 else 0 := by
  rw [evenLP_Aineq_def]; rfl

@[simp] theorem evenLP_Aineq_inr_inr (n : ℕ)
    (ρ₀ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n}) (u : Unit) :
    evenLP_Aineq n (Sum.inr ρ₀) (Sum.inr u) = 0 := by rw [evenLP_Aineq_def]; rfl

/-- Inequality right-hand side for the even-`n` Hoffman LP (`0`). -/
def evenLP_bineq (n : ℕ) : EvenLPIneqIdx n → ℝ := fun _ ↦ 0

theorem evenLP_bineq_def (n : ℕ) :
    evenLP_bineq n = fun _ : EvenLPIneqIdx n ↦ (0 : ℝ) := (rfl)

@[simp] theorem evenLP_bineq_apply (n : ℕ) (i : EvenLPIneqIdx n) : evenLP_bineq n i = 0 := by
  rw [evenLP_bineq_def]

/-- Objective vector for the even-`n` Hoffman LP (extracting `y`). -/
def evenLP_c (n : ℕ) : EvenLPVar n → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

theorem evenLP_c_def (n : ℕ) :
    evenLP_c n = (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) : EvenLPVar n → ℝ) := (rfl)

@[simp] theorem evenLP_c_inl (n : ℕ) (ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n}) :
    evenLP_c n (Sum.inl ρ) = 0 := by rw [evenLP_c_def]; rfl

@[simp] theorem evenLP_c_inr (n : ℕ) (u : Unit) :
    evenLP_c n (Sum.inr u) = 1 := by rw [evenLP_c_def]; rfl

private theorem standardCount_pos {n : ℕ} (lam : n.Partition) :
    0 < standardCount (YoungDiagram.ofPartition lam) := by
  rw [← finrank_spechtModule]; exact finrank_spechtModule_pos lam

private theorem standardCount_indiscrete (n : ℕ) :
    standardCount (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)) = 1 := by
  rw [← finrank_spechtModule, finrank_spechtModule_indiscrete]

private theorem standardCount_ones (n : ℕ) :
    standardCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)) = 1 := by
  rw [← finrank_spechtModule, finrank_spechtModule_ones]

/-- Character-value bound `|χ^lam(rho)| ≤ f^lam` for all partitions `lam, rho ⊢ n`. -/
theorem abs_spechtCharValue_le_standardCount {n : ℕ} (lam rho : n.Partition) :
    |(spechtCharValue lam rho : ℝ)| ≤ (standardCount (YoungDiagram.ofPartition lam) : ℝ) := by
  obtain ⟨σ, hσ⟩ := ConjClasses.exists_rep (partitionEquivConjClasses n rho)
  rw [spechtCharValue_eq_spechtChar lam rho hσ]
  have hle := FDRep.norm_char_le_finrank (spechtModuleℂ lam) σ
  rw [character_spechtModuleℂ_intCast, finrank_spechtModuleℂ, finrank_spechtModule] at hle
  simpa [Complex.norm_intCast] using hle

/-- Unpacking primal feasibility of the even-`n` Hoffman LP. -/
theorem evenLP_primalFeasible_iff (n : ℕ) (x : EvenLPVar n → ℝ) :
    LinearProgramming.IsMixedLPPrimalFeasible (evenLP_Aeq n) evenLP_beq
        (evenLP_Aineq n) (evenLP_bineq n) x ↔
      (∑ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n}, x (Sum.inl ρ)) = 1 ∧
      (∀ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n}, 0 ≤ x (Sum.inl ρ)) ∧
      (∀ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
        0 ≤ (∑ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n},
          x (Sum.inl ρ) * (spechtCharValue lam.1 ρ.1 : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam.1) : ℝ)) + x (Sum.inr ())) := by
  rw [LinearProgramming.isMixedLPPrimalFeasible_iff]
  have heq_iff : (evenLP_Aeq n *ᵥ x = evenLP_beq) ↔
      (∑ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n}, x (Sum.inl ρ)) = 1 := by
    simp only [funext_iff, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      evenLP_Aeq_inl, evenLP_Aeq_inr, one_mul, zero_mul, add_zero, evenLP_beq_apply,
      forall_const]
  have hineq_iff : (∀ i : EvenLPIneqIdx n, evenLP_bineq n i ≤ (evenLP_Aineq n *ᵥ x) i) ↔
      (∀ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n}, 0 ≤ x (Sum.inl ρ)) ∧
      (∀ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
        0 ≤ (∑ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n},
          x (Sum.inl ρ) * (spechtCharValue lam.1 ρ.1 : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam.1) : ℝ)) + x (Sum.inr ())) := by
    rw [Sum.forall]
    have hinl : (∀ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
        evenLP_bineq n (Sum.inl lam) ≤ (evenLP_Aineq n *ᵥ x) (Sum.inl lam)) ↔
        (∀ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
          0 ≤ (∑ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n},
            x (Sum.inl ρ) * (spechtCharValue lam.1 ρ.1 : ℝ) /
              (standardCount (YoungDiagram.ofPartition lam.1) : ℝ)) + x (Sum.inr ())) := by
      refine forall_congr' fun lam ↦ ?_
      simp only [evenLP_bineq_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, evenLP_Aineq_inl_inl, evenLP_Aineq_inl_inr, one_mul]
      simp_rw [mul_comm (_ / _) (x (Sum.inl _)), mul_div_assoc']
    have hinr : (∀ ρ₀ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n},
        evenLP_bineq n (Sum.inr ρ₀) ≤ (evenLP_Aineq n *ᵥ x) (Sum.inr ρ₀)) ↔
        ∀ ρ₀ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n}, 0 ≤ x (Sum.inl ρ₀) :=
      forall_congr' fun ρ₀ ↦ by simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hinl, hinr, and_comm]
  rw [heq_iff, hineq_iff]

/-- Explicit primal feasible solution for `3 ≤ n` via `(n - 1, 1) ∈ 𝒪_n` and `y = 2`. -/
theorem exists_evenLP_primalFeasible {n : ℕ} (hn : 3 ≤ n) :
    ∃ x : EvenLPVar n → ℝ,
      LinearProgramming.IsMixedLPPrimalFeasible (evenLP_Aeq n) evenLP_beq
        (evenLP_Aineq n) (evenLP_bineq n) x := by
  let ρ₀ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n} :=
    ⟨hookTwoPartition n (by omega), hookTwoPartition_mem_oddFixedPartitions hn⟩
  refine ⟨Sum.elim (fun ρ ↦ if ρ = ρ₀ then 1 else 0) (fun _ ↦ 2), ?_⟩
  rw [evenLP_primalFeasible_iff]
  refine ⟨by simp, fun ρ ↦ by simp only [Sum.elim_inl]; split_ifs <;> norm_num, fun lam ↦ ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hsum : (∑ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n},
      (if ρ = ρ₀ then (1 : ℝ) else 0) * (spechtCharValue lam.1 ρ.1 : ℝ) /
        (standardCount (YoungDiagram.ofPartition lam.1) : ℝ)) =
      (spechtCharValue lam.1 ρ₀.1 : ℝ) /
        (standardCount (YoungDiagram.ofPartition lam.1) : ℝ) := by
    rw [Finset.sum_eq_single ρ₀] <;> simp_all
  rw [hsum]
  have hf_pos : (0 : ℝ) < (standardCount (YoungDiagram.ofPartition lam.1) : ℝ) :=
    Nat.cast_pos.mpr (standardCount_pos lam.1)
  have hge : (-1 : ℝ) ≤ (spechtCharValue lam.1 ρ₀.1 : ℝ) /
      (standardCount (YoungDiagram.ofPartition lam.1) : ℝ) := by
    rw [le_div_iff₀ hf_pos]
    linarith [(abs_le.mp (abs_spechtCharValue_le_standardCount lam.1 ρ₀.1)).1]
  linarith

/-- Unpacking dual feasibility of the even-`n` Hoffman LP. -/
theorem evenLP_dualFeasible_iff (n : ℕ) (y_eq : Unit → ℝ) (y_ineq : EvenLPIneqIdx n → ℝ) :
    LinearProgramming.IsMixedLPDualFeasible (evenLP_Aeq n) (evenLP_Aineq n) (evenLP_c n)
        y_eq y_ineq ↔
      (∀ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
        0 ≤ y_ineq (Sum.inl lam)) ∧
      (∑ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
        y_ineq (Sum.inl lam)) = 1 ∧
      (∀ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n},
        y_eq () + (∑ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
          y_ineq (Sum.inl lam) * (spechtCharValue lam.1 ρ.1 : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam.1) : ℝ)) +
          y_ineq (Sum.inr ρ) = 0 ∧ 0 ≤ y_ineq (Sum.inr ρ)) := by
  rw [LinearProgramming.isMixedLPDualFeasible_iff]
  have heq_iff : ((evenLP_Aeq n)ᵀ *ᵥ y_eq + (evenLP_Aineq n)ᵀ *ᵥ y_ineq = evenLP_c n) ↔
      (∑ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
        y_ineq (Sum.inl lam)) = 1 ∧
      (∀ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n},
        y_eq () + (∑ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
          y_ineq (Sum.inl lam) * (spechtCharValue lam.1 ρ.1 : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam.1) : ℝ)) +
          y_ineq (Sum.inr ρ) = 0) := by
    rw [funext_iff, Sum.forall, and_comm]
    refine and_congr ?_ (forall_congr' fun ρ ↦ ?_)
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fintype.sum_sum_type, evenLP_Aeq_inr, zero_mul, evenLP_Aineq_inl_inr, one_mul,
        evenLP_Aineq_inr_inr, Finset.sum_const_zero, add_zero, zero_add, evenLP_c_inr,
        forall_const]
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fintype.sum_unique, Fintype.sum_sum_type, evenLP_Aeq_inl, one_mul, evenLP_Aineq_inl_inl,
        evenLP_Aineq_inr_inl, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        evenLP_c_inl, add_assoc]
      simp_rw [mul_comm (_ / _) (y_ineq (Sum.inl _)), mul_div_assoc']
  have hineq_iff : (∀ i : EvenLPIneqIdx n, 0 ≤ y_ineq i) ↔
      (∀ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
        0 ≤ y_ineq (Sum.inl lam)) ∧
      (∀ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n}, 0 ≤ y_ineq (Sum.inr ρ)) := Sum.forall
  rw [heq_iff, hineq_iff]
  exact ⟨fun ⟨⟨hs, hρ⟩, hnl, hnr⟩ ↦ ⟨hnl, hs, fun r ↦ ⟨hρ r, hnr r⟩⟩,
    fun ⟨hnl, hs, h⟩ ↦ ⟨⟨hs, fun r ↦ (h r).1⟩, hnl, fun r ↦ (h r).2⟩⟩

private theorem sum_filter_ne_indiscrete_eq (n : ℕ) (f : n.Partition → ℝ) :
    (∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n), f lam) =
      ∑ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n}, f lam.1 :=
  Finset.sum_subtype _ (by simp) f

/-- Partition-indexed characterization of achievable dual objective values `z = y_eq ()`. -/
theorem exists_evenLP_dualFeasible_iff (n : ℕ) (z : ℝ) :
    (∃ (y_eq : Unit → ℝ) (y_ineq : EvenLPIneqIdx n → ℝ),
        LinearProgramming.IsMixedLPDualFeasible (evenLP_Aeq n) (evenLP_Aineq n) (evenLP_c n)
          y_eq y_ineq ∧ y_eq () = z) ↔
      ∃ x : n.Partition → ℝ,
        (∀ lam, lam ≠ Nat.Partition.indiscrete n → 0 ≤ x lam) ∧
        (∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n), x lam) = 1 ∧
        (∀ ρ ∈ oddFixedPartitions n,
          z ≤ -∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n),
            x lam * (spechtCharValue lam ρ : ℝ) /
              (standardCount (YoungDiagram.ofPartition lam) : ℝ)) := by
  constructor
  · rintro ⟨y_eq, y_ineq, hy, hz⟩
    obtain ⟨hnonneg, hsum, hρ⟩ := (evenLP_dualFeasible_iff n y_eq y_ineq).mp hy
    let x : n.Partition → ℝ := fun lam ↦
      if h : lam ≠ Nat.Partition.indiscrete n then y_ineq (Sum.inl ⟨lam, h⟩) else 0
    have hx_sub : ∀ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
        x lam.1 = y_ineq (Sum.inl lam) := by
      intro lam; dsimp only [x]; split_ifs with h <;> [rfl; exact (h lam.2).elim]
    refine ⟨x, fun lam h ↦ by simpa [x, h] using hnonneg ⟨lam, h⟩, ?_, fun ρ hρmem ↦ ?_⟩
    · rw [sum_filter_ne_indiscrete_eq]; simpa [hx_sub] using hsum
    · have hρ' := hρ ⟨ρ, hρmem⟩; rw [hz] at hρ'
      rw [sum_filter_ne_indiscrete_eq]
      have heq_sum : (∑ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
          x lam.1 * (spechtCharValue lam.1 ρ : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam.1) : ℝ)) =
          ∑ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
            y_ineq (Sum.inl lam) * (spechtCharValue lam.1 ρ : ℝ) /
              (standardCount (YoungDiagram.ofPartition lam.1) : ℝ) :=
        Finset.sum_congr rfl fun lam _ ↦ by rw [hx_sub lam]
      rw [heq_sum]; linarith [hρ'.1, hρ'.2]
  · rintro ⟨x, hnonneg, hsum, hbound⟩
    let y_ineq : EvenLPIneqIdx n → ℝ := Sum.elim (fun lam ↦ x lam.1)
      (fun ρ ↦ -(z + ∑ lam : {lam : n.Partition // lam ≠ Nat.Partition.indiscrete n},
        x lam.1 * (spechtCharValue lam.1 ρ.1 : ℝ) /
          (standardCount (YoungDiagram.ofPartition lam.1) : ℝ)))
    refine ⟨fun _ ↦ z, y_ineq, (evenLP_dualFeasible_iff n (fun _ ↦ z) y_ineq).mpr ?_, rfl⟩
    refine ⟨fun lam ↦ hnonneg lam.1 lam.2, ?_, fun ρ ↦ ?_⟩
    · rwa [sum_filter_ne_indiscrete_eq] at hsum
    · have hb := hbound ρ.1 ρ.2
      rw [sum_filter_ne_indiscrete_eq] at hb
      simp only [y_ineq, Sum.elim_inl, Sum.elim_inr]
      constructor <;> linarith

/-- Explicit dual feasible solution for `2 ≤ n` via `x_{(1^n)} = 1` and `z = -1`. -/
theorem exists_evenLP_dualFeasible {n : ℕ} (hn : 2 ≤ n) :
    ∃ (y_eq : Unit → ℝ) (y_ineq : EvenLPIneqIdx n → ℝ),
      LinearProgramming.IsMixedLPDualFeasible (evenLP_Aeq n) (evenLP_Aineq n) (evenLP_c n)
        y_eq y_ineq := by
  have hne : TauCeti.Nat.Partition.ones n ≠ Nat.Partition.indiscrete n := by
    intro heq
    have hcard := congrArg (fun p : n.Partition ↦ p.parts.card) heq
    rw [TauCeti.Nat.Partition.ones_parts, Nat.Partition.indiscrete_parts (by omega),
      Multiset.card_replicate, Multiset.card_singleton] at hcard
    omega
  refine ((exists_evenLP_dualFeasible_iff n (-1)).mpr ?_).imp fun _ ⟨y_ineq, hy, _⟩ ↦
    ⟨y_ineq, hy⟩
  refine ⟨fun lam ↦ if lam = TauCeti.Nat.Partition.ones n then 1 else 0,
    fun lam _ ↦ by dsimp only; split_ifs <;> norm_num, ?_, fun ρ _ ↦ ?_⟩
  · rw [Finset.sum_ite_eq']; simp [hne]
  · have hsum_ones : (∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n),
        (if lam = TauCeti.Nat.Partition.ones n then (1 : ℝ) else 0) *
          (spechtCharValue lam ρ : ℝ) / (standardCount (YoungDiagram.ofPartition lam) : ℝ)) =
        (spechtCharValue (TauCeti.Nat.Partition.ones n) ρ : ℝ) /
          (standardCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)) : ℝ) := by
      rw [Finset.sum_eq_single (TauCeti.Nat.Partition.ones n)]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact (hnot (by simp [hne])).elim
    have hval : (spechtCharValue (TauCeti.Nat.Partition.ones n) ρ : ℝ) /
        (standardCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)) : ℝ) =
        (-1 : ℝ) ^ (n + Multiset.card ρ.parts) := by
      rw [spechtCharValue_ones, standardCount_ones]; push_cast; simp
    have hle : (-1 : ℝ) ^ (n + Multiset.card ρ.parts) ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ (n + Multiset.card ρ.parts) with h | h <;> [rw [h];
        (rw [h]; norm_num)]
    rw [hsum_ones, hval]; linarith

/-- **Even-`n` Hoffman–LP upper bound bridge**: for even `n ≥ 4`, any uniform upper bound `B ≥ 0`
on the dual objective yields `M(n) ≤ n! * B / (1 + B)`. -/
theorem maxEvenIntersecting_le_of_dual_bound {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (B : ℝ)
    (hB_nonneg : 0 ≤ B)
    (hB : ∀ (x : n.Partition → ℝ) (z : ℝ),
      (∀ lam, lam ≠ Nat.Partition.indiscrete n → 0 ≤ x lam) →
      (∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n), x lam) = 1 →
      (∀ ρ ∈ oddFixedPartitions n,
        z ≤ -∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n),
          x lam * (spechtCharValue lam ρ : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam) : ℝ)) →
      z ≤ B) :
    (maxEvenIntersecting n : ℝ) ≤ (n ! : ℝ) * B / (1 + B) := by
  obtain ⟨x_opt, y_eq_opt, y_ineq_opt, hx_opt, hy_opt, heq_opt⟩ :=
    LinearProgramming.exists_isMixedLPPrimalOptimal_and_dualOptimal_of_feasible
      (exists_evenLP_primalFeasible (n := n) (by omega))
      (exists_evenLP_dualFeasible (n := n) (by omega))
  have hobj_primal : evenLP_c n ⬝ᵥ x_opt = x_opt (Sum.inr ()) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hobj_dual : evenLP_beq ⬝ᵥ y_eq_opt + evenLP_bineq n ⬝ᵥ y_ineq_opt = y_eq_opt () := by
    simp [dotProduct]
  have hx_le_B : x_opt (Sum.inr ()) ≤ B := by
    obtain ⟨x_d, hx_d_nonneg, hx_d_sum, hx_d_bound⟩ :=
      (exists_evenLP_dualFeasible_iff n (y_eq_opt ())).mp
        ⟨y_eq_opt, y_ineq_opt, hy_opt.isMixedLPDualFeasible, rfl⟩
    have hy_le_B := hB x_d (y_eq_opt ()) hx_d_nonneg hx_d_sum hx_d_bound
    linarith [hobj_primal ▸ hobj_dual ▸ heq_opt]
  let ω : n.Partition → ℝ := fun ρ ↦
    if h : ρ ∈ oddFixedPartitions n then x_opt (Sum.inl ⟨ρ, h⟩) else 0
  have hω_sub : ∀ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n},
      ω ρ.1 = x_opt (Sum.inl ρ) := by
    intro ρ; dsimp only [ω]; split_ifs with h <;> [rfl; exact (h ρ.2).elim]
  obtain ⟨hω_sum_sub, _, hω_ineq_sub⟩ :=
    (evenLP_primalFeasible_iff n x_opt).mp hx_opt.isMixedLPPrimalFeasible
  have hω_sum : ∑ ρ ∈ oddFixedPartitions n, ω ρ = 1 := by
    rw [← Finset.sum_coe_sort (oddFixedPartitions n) ω]; simpa [hω_sub] using hω_sum_sub
  let W := weightedOddMatrix n ω
  have hW : W ∈ (oddFixedCayleyGraph n).weightedAdjSet := weightedOddMatrix_mem_weightedAdjSet hn ω
  have hd : W.HasConstRowSum 1 := hasConstRowSum_weightedOddMatrix hω_sum
  let μ := SimpleGraph.weightedMinEigenvalue hW.1
  have hμ_lt_zero : μ < 0 :=
    SimpleGraph.weightedMinEigenvalue_lt_zero_of_pos_rowSum hW hd zero_lt_one
  obtain ⟨⟨lam, hlam_eq⟩, _⟩ := exists_weightedMinEigenvalue_eq_characterSum n ω
  have hlam_ne : lam ≠ Nat.Partition.indiscrete n := by
    intro htriv; subst htriv
    have h1 : μ = 1 := by
      rw [show μ = SimpleGraph.weightedMinEigenvalue (isSymm_weightedOddMatrix n ω) from rfl,
        hlam_eq]
      calc ∑ ρ ∈ oddFixedPartitions n,
              ω ρ * (spechtCharValue (Nat.Partition.indiscrete n) ρ : ℝ) /
                (standardCount (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)) : ℝ)
          = ∑ ρ ∈ oddFixedPartitions n, ω ρ := Finset.sum_congr rfl fun ρ _ ↦ by
              rw [spechtCharValue_indiscrete, standardCount_indiscrete]; norm_num
        _ = 1 := hω_sum
    linarith
  have hlam_ineq := hω_ineq_sub ⟨lam, hlam_ne⟩
  have hsum_eq : (∑ ρ : {ρ : n.Partition // ρ ∈ oddFixedPartitions n},
      x_opt (Sum.inl ρ) * (spechtCharValue lam ρ.1 : ℝ) /
        (standardCount (YoungDiagram.ofPartition lam) : ℝ)) = μ := by
    change _ = SimpleGraph.weightedMinEigenvalue (isSymm_weightedOddMatrix n ω)
    rw [hlam_eq, ← Finset.sum_coe_sort (oddFixedPartitions n) (fun ρ ↦
      ω ρ * (spechtCharValue lam ρ : ℝ) / (standardCount (YoungDiagram.ofPartition lam) : ℝ))]
    exact Finset.sum_congr rfl fun ρ _ ↦ by rw [hω_sub ρ]
  rw [hsum_eq] at hlam_ineq
  have hnegμ_le_B : -μ ≤ B := by linarith
  have hratio_le : (-μ) / (1 + (-μ)) ≤ B / (1 + B) := by
    rw [div_le_div_iff₀ (by linarith) (add_pos_of_pos_of_nonneg zero_lt_one hB_nonneg)]
    nlinarith
  have hhoffman := SimpleGraph.indepNum_le_weighted_hoffman_ratio_of_pos hW hd zero_lt_one
  rw [← maxEvenIntersecting_eq_indepNum hn, Fintype.card_perm, Fintype.card_fin] at hhoffman
  calc (maxEvenIntersecting n : ℝ) ≤ (n ! : ℝ) * (-μ) / (1 - μ) := hhoffman
    _ = (n ! : ℝ) * ((-μ) / (1 + (-μ))) := by ring
    _ ≤ (n ! : ℝ) * (B / (1 + B)) := mul_le_mul_of_nonneg_left hratio_le (Nat.cast_nonneg _)
    _ = (n ! : ℝ) * B / (1 + B) := by ring

/-- Weakened factorial-times-`B` version of `maxEvenIntersecting_le_of_dual_bound`:
for even `n ≥ 4`, `M(n) ≤ n! * B`. -/
theorem maxEvenIntersecting_le_factorial_mul_of_dual_bound {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (B : ℝ) (hB_nonneg : 0 ≤ B)
    (hB : ∀ (x : n.Partition → ℝ) (z : ℝ),
      (∀ lam, lam ≠ Nat.Partition.indiscrete n → 0 ≤ x lam) →
      (∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n), x lam) = 1 →
      (∀ ρ ∈ oddFixedPartitions n,
        z ≤ -∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n),
          x lam * (spechtCharValue lam ρ : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam) : ℝ)) →
      z ≤ B) :
    (maxEvenIntersecting n : ℝ) ≤ (n ! : ℝ) * B :=
  (maxEvenIntersecting_le_of_dual_bound hn hn4 B hB_nonneg hB).trans
    (div_le_self (mul_nonneg (Nat.cast_nonneg _) hB_nonneg) (by linarith))

/-- Equality-case eigenspace specialization of weighted Hoffman's ratio bound for
`weightedOddMatrix n ω`: if an even-intersecting family `F ⊆ S_n` attains the weighted Hoffman
ratio bound, its balanced characteristic vector lies in the `μ`-eigenspace. -/
theorem mem_eigenspace_balancedCharVec_of_oddMatrix_hoffman_eq
    {n : ℕ} (hn : Even n) {ω : n.Partition → ℝ}
    (hω : ∑ ρ ∈ oddFixedPartitions n, ω ρ = 1)
    {F : Finset (Perm (Fin n))} (hF : IsEvenIntersecting F)
    (heq : (#F : ℝ) = (n ! : ℝ) *
      (-SimpleGraph.weightedMinEigenvalue (isSymm_weightedOddMatrix n ω)) /
      (1 - SimpleGraph.weightedMinEigenvalue (isSymm_weightedOddMatrix n ω))) :
    SimpleGraph.balancedCharVec F ∈
      Module.End.eigenspace (Matrix.toLin' (weightedOddMatrix n ω))
        (SimpleGraph.weightedMinEigenvalue (isSymm_weightedOddMatrix n ω)) := by
  have hW := weightedOddMatrix_mem_weightedAdjSet hn ω
  have hd := hasConstRowSum_weightedOddMatrix hω
  have hμlt := SimpleGraph.weightedMinEigenvalue_lt_rowSum_of_pos hW hd zero_lt_one
  have hI := (isEvenIntersecting_iff_isIndepSet hn F).mp hF
  have heq' : (#F : ℝ) = (Fintype.card (Perm (Fin n)) : ℝ) *
      (-SimpleGraph.weightedMinEigenvalue hW.1) /
        (1 - SimpleGraph.weightedMinEigenvalue hW.1) := by
    simpa [Fintype.card_perm, Fintype.card_fin] using heq
  simpa using SimpleGraph.mem_eigenspace_of_weighted_hoffman_eq hW hd hμlt hI heq'

end EvenHoffmanLPBridge

end Papers.arxiv_2609_21645
