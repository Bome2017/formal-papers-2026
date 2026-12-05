module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Papers.arxiv_2601_22363.ChainComplexDefs

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polynomial Representation of Boundary Operators over `ZMod 2`

Formalizes SM §S2 (`QBP20260129.tex:1269-1320`) and the polynomial algebra underlying
the quantum bootstrap product (`QBP20260129.tex:211-228`):

1. **Polynomial algebra `PolyAlg p`**: realized canonically as the binary exterior algebra
   `ExteriorAlgebra (ZMod 2) (Fin p → ZMod 2)`, which is commutative over `ZMod 2` and satisfies
   `δ^i * δ^i = 0`, with canonical basis `polyBasis p : Basis (Finset (Fin p)) (ZMod 2) (PolyAlg p)`
   and monomials `monomial S`.
2. **Degree grading, support, Hamming weight, restriction, and elementary symmetric polynomials**:
   `polySupp`, `polyWeight`, `polyCoeff`, `polyGrade p k`, `supportSubalg I`, `restrictPoly I`
   (as a `ZMod 2`-algebra endomorphism `PolyAlg p →ₐ[ZMod 2] PolyAlg p`), and `elemSym I d`.
3. **Global tensor-product representation (`monomialOp`, `polyRep`)**:
   the canonical `ZMod 2`-algebra homomorphism
   `polyRep C : PolyAlg p →ₐ[ZMod 2] Module.End (ZMod 2) (GlobalSpace Bit Check)` sending
   `δ^S` to `⨂_j O^j` (`extDiff (C j)` on `j ∈ S`, `id` on `j ∉ S`), proved faithful when
   every input code has `δ ≠ 0`, preserving graded chain groups, and translating
   `restrictPoly I ∂₁ * ξ = 0` into the chain complex condition on `sectorSubmodule Bit Check I`.

## Main declarations

* `Papers.arxiv_2601_22363.PolyAlg`, `delta`, `polyBasis`, `monomial`, `monomial_mul`,
  `polyAlg_mul_comm`.
* `Papers.arxiv_2601_22363.polyGrade`, `finrank_polyGrade`, `supportSubalg`, `restrictPoly`,
  `elemSym`, `restrictPoly_elemSym`.
* `Papers.arxiv_2601_22363.monomialOp`, `polyRep`, `polyRep_monomial`, `polyRep_injective`,
  `polyRep_mapsTo_tpChainGroup`, `bootstrap_eq_suffic`, `bootstrap_eq_iff`.

## Source correspondence

* `QBP20260129.tex:211-228`: polynomial `∂₁^{(p,q,w)}`, restriction `R_{I_t^l}[∂₁]`, bootstrap eq.
* `QBP20260129.tex:1289-1320` (SM §S2): monomials `δ^S`, linearity, action on `C_1^{(p,q,w)}`.
* `QBP20260129.tex:1333-1365` (SM §S3): restricted symmetric polynomial `τ`, polynomial weight.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Module PiTensorProduct
open scoped TensorProduct

/-! ### 1. Squarefree Binary Polynomial Algebra `PolyAlg p` -/

section Algebra

/-- The commutative squarefree binary algebra `𝔽₂[δ¹, …, δᵖ] / ⟨(δⁱ)²⟩`, realized canonically
as `ExteriorAlgebra (ZMod 2) (Fin p → ZMod 2)`. -/
abbrev PolyAlg (p : ℕ) : Type :=
  ExteriorAlgebra (ZMod 2) (Fin p → ZMod 2)

/-- Generator `δ^i` (`i : Fin p`) in `PolyAlg p`. -/
noncomputable def delta (p : ℕ) (i : Fin p) : PolyAlg p :=
  ExteriorAlgebra.ι (ZMod 2) (Pi.single i 1)

/-- Definitional unfolding of `delta`. -/
theorem delta_def (p : ℕ) (i : Fin p) :
    delta p i = ExteriorAlgebra.ι (ZMod 2) (Pi.single i 1) := (rfl)

/-- Every generator squares to zero: `δ^i * δ^i = 0`. -/
@[simp]
theorem delta_sq (p : ℕ) (i : Fin p) : delta p i * delta p i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

private lemma zmod2_neg_eq {p : ℕ} (x : PolyAlg p) : -x = x := by
  have h1 : (-1 : ZMod 2) = 1 := by decide
  rw [← neg_one_smul (ZMod 2) x, h1, one_smul]

private lemma zmod2_units_smul_eq {p : ℕ} (u : ℤˣ) (x : PolyAlg p) : u • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simpa [neg_one_zsmul] using zmod2_neg_eq x

private lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a
  decide

/-- Generators commute: `δ^i * δ^j = δ^j * δ^i`. -/
theorem delta_comm (p : ℕ) (i j : Fin p) : delta p i * delta p j = delta p j * delta p i := by
  have h : delta p i * delta p j + delta p j * delta p i = 0 :=
    ExteriorAlgebra.ι_add_mul_swap _ _
  have hneg := eq_neg_of_add_eq_zero_left h
  rwa [zmod2_neg_eq] at hneg

private lemma noncommProd_delta_empty (p : ℕ) :
    (∅ : Finset (Fin p)).noncommProd (delta p) (fun _ _ _ _ _ ↦ delta_comm p _ _) = 1 :=
  Finset.noncommProd_empty _ _

private lemma noncommProd_delta_insert {p : ℕ} {a : Fin p} {S : Finset (Fin p)} (ha : a ∉ S) :
    (insert a S).noncommProd (delta p) (fun _ _ _ _ _ ↦ delta_comm p _ _) =
      delta p a * S.noncommProd (delta p) (fun _ _ _ _ _ ↦ delta_comm p _ _) :=
  Finset.noncommProd_insert_of_notMem S a (delta p) _ ha

/-- Canonical monomial basis of `PolyAlg p` indexed by `Finset (Fin p)`. -/
noncomputable def polyBasis (p : ℕ) : Basis (Finset (Fin p)) (ZMod 2) (PolyAlg p) :=
  (Pi.basisFun (ZMod 2) (Fin p)).ExteriorAlgebra

/-- Monomial `δ^S = ∏_{i ∈ S} δ^i` for `S : Finset (Fin p)`. -/
noncomputable def monomial {p : ℕ} (S : Finset (Fin p)) : PolyAlg p :=
  polyBasis p S

/-- Definitional unfolding of `monomial`. -/
theorem monomial_def {p : ℕ} (S : Finset (Fin p)) :
    monomial S = polyBasis p S := (rfl)

/-- `monomial ∅ = 1`. -/
@[simp]
theorem monomial_empty (p : ℕ) : monomial (∅ : Finset (Fin p)) = 1 := by
  rw [monomial_def, polyBasis,
    ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun (ZMod 2) (Fin p)) Finset.card_empty]
  simp [ExteriorAlgebra.ιMulti_family]

/-- Multiplication of monomials over `ZMod 2`: `δ^S * δ^T = δ^{S ∪ T}` if disjoint, else `0`. -/
@[simp]
theorem monomial_mul {p : ℕ} (S T : Finset (Fin p)) :
    monomial S * monomial T = if Disjoint S T then monomial (S ∪ T) else 0 := by
  let s : Set.powersetCard (Fin p) S.card := ⟨S, rfl⟩
  let t : Set.powersetCard (Fin p) T.card := ⟨T, rfl⟩
  have hs : monomial S = (Pi.basisFun (ZMod 2) (Fin p)).ExteriorAlgebra s := rfl
  have ht : monomial T = (Pi.basisFun (ZMod 2) (Fin p)).ExteriorAlgebra t := rfl
  rw [hs, ht]
  by_cases h : Disjoint S T
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h',
      ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun (ZMod 2) (Fin p)) s t h,
      zmod2_units_smul_eq]
    change (polyBasis p) (Finset.disjUnion S T h) = monomial (S ∪ T)
    rw [Finset.disjUnion_eq_union, ← monomial_def]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
      ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun (ZMod 2) (Fin p)) s t h]

/-- `PolyAlg p` is commutative: `a * b = b * a`. -/
theorem polyAlg_mul_comm {p : ℕ} (a b : PolyAlg p) : a * b = b * a := by
  change LinearMap.mul (ZMod 2) (PolyAlg p) a b =
    (LinearMap.mul (ZMod 2) (PolyAlg p)).flip a b
  have h1 : ∀ S T : Finset (Fin p),
      LinearMap.mul (ZMod 2) (PolyAlg p) (polyBasis p S) (polyBasis p T) =
        (LinearMap.mul (ZMod 2) (PolyAlg p)).flip (polyBasis p S) (polyBasis p T) := by
    intro S T
    simp only [LinearMap.mul_apply', LinearMap.flip_apply, ← monomial_def, monomial_mul,
      disjoint_comm, union_comm]
  have h2 : ∀ S : Finset (Fin p),
      LinearMap.mul (ZMod 2) (PolyAlg p) (polyBasis p S) =
        (LinearMap.mul (ZMod 2) (PolyAlg p)).flip (polyBasis p S) :=
    fun S ↦ (polyBasis p).ext fun T ↦ h1 S T
  have h3 : LinearMap.mul (ZMod 2) (PolyAlg p) =
      (LinearMap.mul (ZMod 2) (PolyAlg p)).flip :=
    (polyBasis p).ext h2
  exact LinearMap.congr_fun (LinearMap.congr_fun h3 a) b

/-- Expressing `monomial S` as the sorted product `Finset.noncommProd` of `delta p i`. -/
theorem monomial_eq_noncommProd {p : ℕ} (S : Finset (Fin p)) :
    monomial S = S.noncommProd (delta p) (fun _ _ _ _ _ ↦ delta_comm p _ _) := by
  induction S using Finset.induction_on with
  | empty => rw [monomial_empty, noncommProd_delta_empty]
  | @insert a S ha ih =>
    rw [noncommProd_delta_insert ha, ← ih]
    have hdisj : Disjoint ({a} : Finset (Fin p)) S := Finset.disjoint_singleton_left.mpr ha
    have hsing : monomial ({a} : Finset (Fin p)) = delta p a := by
      rw [monomial_def, polyBasis,
        ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun (ZMod 2) (Fin p))
          (Finset.card_singleton a)]
      have hidx : (Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.ofCard (Finset.card_singleton a))) 0 = a :=
        Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({a} : Finset (Fin p))
          (Finset.card_singleton a) 0)
      simp [ExteriorAlgebra.ιMulti_family, delta_def, hidx]
    rw [← hsing, monomial_mul, ite_eq_left_iff.mpr fun h ↦ absurd hdisj h, Finset.singleton_union]

/-- `monomial {i} = delta p i`. -/
@[simp]
theorem monomial_singleton {p : ℕ} (i : Fin p) : monomial ({i} : Finset (Fin p)) = delta p i := by
  rw [monomial_eq_noncommProd, Finset.noncommProd_singleton]

/-- Inserting `i ∉ S` multiplies `monomial S` by `delta p i`. -/
theorem delta_mul_monomial_of_notMem {p : ℕ} {i : Fin p} {S : Finset (Fin p)} (hi : i ∉ S) :
    delta p i * monomial S = monomial (insert i S) := by
  have hdisj : Disjoint ({i} : Finset (Fin p)) S := Finset.disjoint_singleton_left.mpr hi
  rw [← monomial_singleton, monomial_mul, ite_eq_left_iff.mpr fun h ↦ absurd hdisj h,
    Finset.singleton_union]

/-- If `i ∈ S`, then `delta p i * monomial S = 0`. -/
theorem delta_mul_monomial_of_mem {p : ℕ} {i : Fin p} {S : Finset (Fin p)} (hi : i ∈ S) :
    delta p i * monomial S = 0 := by
  have hndisj : ¬ Disjoint ({i} : Finset (Fin p)) S := by simpa using hi
  rw [← monomial_singleton, monomial_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hndisj]

/-- Over `ZMod 2`, squaring any linear combination of generators vanishes. -/
theorem sum_delta_sq_zero {p : ℕ} (c : Fin p → ZMod 2) :
    (∑ i : Fin p, c i • delta p i) * (∑ i : Fin p, c i • delta p i) = 0 := by
  have hsum : ∑ i : Fin p, c i • delta p i = ExteriorAlgebra.ι (ZMod 2) c := by
    have hc : c = ∑ i : Fin p, c i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [delta_def]
  rw [hsum, ExteriorAlgebra.ι_sq_zero]

/-- `PolyAlg p` has finite dimension `2^p` over `ZMod 2`. -/
theorem finrank_polyAlg (p : ℕ) : Module.finrank (ZMod 2) (PolyAlg p) = 2 ^ p := by
  rw [Module.finrank_eq_card_basis (polyBasis p), Fintype.card_finset, Fintype.card_fin]

end Algebra

/-! ### 2. Coordinates, Grading, Support Subalgebra, and Restriction -/

section GradingAndRestriction

variable {p : ℕ}

/-- Support (set of nonzero monomials) of `ξ : PolyAlg p` in `polyBasis p`. -/
noncomputable def polySupp (ξ : PolyAlg p) : Finset (Finset (Fin p)) :=
  ((polyBasis p).repr ξ).support

/-- Definitional unfolding of `polySupp`. -/
theorem polySupp_def (ξ : PolyAlg p) :
    polySupp ξ = ((polyBasis p).repr ξ).support := (rfl)

/-- Coefficient of `monomial S` in `ξ : PolyAlg p`. -/
noncomputable def polyCoeff (ξ : PolyAlg p) (S : Finset (Fin p)) : ZMod 2 :=
  (polyBasis p).repr ξ S

/-- Definitional unfolding of `polyCoeff`. -/
theorem polyCoeff_def (ξ : PolyAlg p) (S : Finset (Fin p)) :
    polyCoeff ξ S = (polyBasis p).repr ξ S := (rfl)

/-- Membership in `polySupp ξ` iff `polyCoeff ξ S ≠ 0`. -/
@[simp, grind =]
theorem mem_polySupp_iff (ξ : PolyAlg p) (S : Finset (Fin p)) :
    S ∈ polySupp ξ ↔ polyCoeff ξ S ≠ 0 :=
  Finsupp.mem_support_iff

/-- Over `ZMod 2`, `S ∈ polySupp ξ ↔ polyCoeff ξ S = 1`. -/
theorem mem_polySupp_iff_eq_one (ξ : PolyAlg p) (S : Finset (Fin p)) :
    S ∈ polySupp ξ ↔ polyCoeff ξ S = 1 := by
  rw [mem_polySupp_iff, zmod2_ne_zero_iff]

/-- Expansion of `ξ : PolyAlg p` over all `S : Finset (Fin p)`. -/
theorem poly_eq_sum_univ (ξ : PolyAlg p) :
    ξ = ∑ S : Finset (Fin p), polyCoeff ξ S • monomial S := by
  simp [polyCoeff_def, monomial_def]

/-- Expansion of `ξ : PolyAlg p` as sum over `polySupp ξ`. -/
theorem poly_eq_sum_polySupp (ξ : PolyAlg p) :
    ξ = ∑ S ∈ polySupp ξ, monomial S := by
  conv_lhs => rw [poly_eq_sum_univ ξ]
  rw [← Finset.sum_subset (Finset.subset_univ (polySupp ξ))]
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(mem_polySupp_iff_eq_one ξ S).mp hS, one_smul]
  · intro S _ hS
    have h0 : polyCoeff ξ S = 0 := not_not.mp ((mem_polySupp_iff ξ S).not.mp hS)
    rw [h0, zero_smul]

/-- Two elements of `PolyAlg p` are equal iff they have the same `polyCoeff` everywhere. -/
theorem poly_ext {ξ η : PolyAlg p} (h : ∀ S, polyCoeff ξ S = polyCoeff η S) : ξ = η :=
  (polyBasis p).repr.injective (Finsupp.ext h)

@[simp]
theorem polyCoeff_zero (S : Finset (Fin p)) : polyCoeff (0 : PolyAlg p) S = 0 := by
  simp [polyCoeff_def]

@[simp]
theorem polyCoeff_add (ξ η : PolyAlg p) (S : Finset (Fin p)) :
    polyCoeff (ξ + η) S = polyCoeff ξ S + polyCoeff η S := by
  simp [polyCoeff_def]

@[simp]
theorem polyCoeff_monomial (S T : Finset (Fin p)) :
    polyCoeff (monomial S) T = if S = T then 1 else 0 := by
  simp only [polyCoeff_def, monomial_def, Basis.repr_self, Finsupp.single_apply]

/-- Hamming weight `weight(ξ)` of a polynomial: number of monomial terms in `ξ` (SM §S3). -/
noncomputable def polyWeight (ξ : PolyAlg p) : ℕ :=
  (polySupp ξ).card

/-- Definitional unfolding of `polyWeight`. -/
theorem polyWeight_def (ξ : PolyAlg p) : polyWeight ξ = (polySupp ξ).card := (rfl)

@[simp]
theorem polyWeight_zero : polyWeight (0 : PolyAlg p) = 0 := by
  simp [polyWeight_def, polySupp_def]

theorem polyWeight_eq_zero_iff (ξ : PolyAlg p) : polyWeight ξ = 0 ↔ ξ = 0 := by
  rw [polyWeight_def, Finset.card_eq_zero, polySupp_def, Finsupp.support_eq_empty]
  exact (polyBasis p).repr.map_eq_zero_iff

/-- Homogeneous degree-`k` subspace of `PolyAlg p`. -/
noncomputable def polyGrade (p k : ℕ) : Submodule (ZMod 2) (PolyAlg p) :=
  Submodule.span (ZMod 2) (Set.range fun S : Finset.powersetCard k (Finset.univ : Finset (Fin p)) ↦
    monomial S.1)

/-- Definitional unfolding of `polyGrade`. -/
theorem polyGrade_def (p k : ℕ) :
    polyGrade p k = Submodule.span (ZMod 2)
      (Set.range fun S : Finset.powersetCard k (Finset.univ : Finset (Fin p)) ↦
        monomial S.1) := (rfl)

/-- Membership in `polyGrade p k` holds iff every monomial in `polySupp ξ` has cardinality `k`. -/
@[simp]
theorem mem_polyGrade_iff (k : ℕ) (ξ : PolyAlg p) :
    ξ ∈ polyGrade p k ↔ ∀ S ∈ polySupp ξ, S.card = k := by
  classical
  have hs : polyGrade p k =
      Submodule.span (ZMod 2) (polyBasis p '' {S : Finset (Fin p) | S.card = k}) := by
    rw [polyGrade_def]
    congr 1
    ext y
    simp only [Set.mem_range, Subtype.exists, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Set.mem_image, Set.mem_ofPred_eq, ← monomial_def]
    exact ⟨fun ⟨S, hS, h⟩ ↦ ⟨S, hS, h⟩, fun ⟨S, hS, h⟩ ↦ ⟨S, hS, h⟩⟩
  rw [hs, Basis.mem_span_image (polyBasis p)]
  simp only [Set.subset_def, Set.mem_ofPred_eq, ← polySupp_def, Finset.mem_coe]

/-- `monomial S ∈ polyGrade p S.card`. -/
theorem monomial_mem_polyGrade (S : Finset (Fin p)) : monomial S ∈ polyGrade p S.card := by
  rw [mem_polyGrade_iff]
  intro T hT
  rw [mem_polySupp_iff, polyCoeff_monomial] at hT
  by_cases h : S = T
  · subst h; rfl
  · simp [h] at hT

/-- Product of homogeneous polynomials of degrees `d₁` and `d₂` has degree `d₁ + d₂`. -/
theorem mul_mem_polyGrade {d₁ d₂ : ℕ} {ξ η : PolyAlg p}
    (hξ : ξ ∈ polyGrade p d₁) (hη : η ∈ polyGrade p d₂) :
    ξ * η ∈ polyGrade p (d₁ + d₂) := by
  rw [poly_eq_sum_polySupp ξ, poly_eq_sum_polySupp η, Finset.sum_mul]
  refine Submodule.sum_mem _ fun S hS ↦ ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun T hT ↦ ?_
  rw [monomial_mul]
  split_ifs with hST
  · have hSc : S.card = d₁ := (mem_polyGrade_iff d₁ ξ).mp hξ S hS
    have hTc : T.card = d₂ := (mem_polyGrade_iff d₂ η).mp hη T hT
    rw [← hSc, ← hTc, ← Finset.card_union_of_disjoint hST]
    exact monomial_mem_polyGrade (S ∪ T)
  · exact Submodule.zero_mem _

/-- Canonical basis of `polyGrade p k` indexed by `k`-element subsets of `Fin p`. -/
noncomputable def polyGradeBasis (p k : ℕ) :
    Basis {S : Finset (Fin p) // S.card = k} (ZMod 2) (polyGrade p k) := by
  have h1 : polyGrade p k = Submodule.span (ZMod 2)
      (Set.range fun S : {S : Finset (Fin p) // S.card = k} ↦ polyBasis p S.1) := by
    rw [polyGrade_def]
    congr 1
    ext y
    simp only [Set.mem_range, Subtype.exists, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, ← monomial_def]
  exact (Basis.span ((polyBasis p).linearIndependent.comp Subtype.val
    Subtype.val_injective)).map (LinearEquiv.ofEq _ _ h1.symm)

/-- Dimension of `polyGrade p k` is `Nat.choose p k`. -/
theorem finrank_polyGrade (p k : ℕ) :
    Module.finrank (ZMod 2) (polyGrade p k) = Nat.choose p k := by
  classical
  rw [Module.finrank_eq_card_basis (polyGradeBasis p k), Fintype.card_finset_len, Fintype.card_fin]

/-- Subspace (subalgebra) of `PolyAlg p` supported on variables in `I : Finset (Fin p)`. -/
noncomputable def supportSubalg (I : Finset (Fin p)) : Submodule (ZMod 2) (PolyAlg p) :=
  Submodule.span (ZMod 2) (Set.range fun S : {S : Finset (Fin p) // S ⊆ I} ↦ monomial S.1)

/-- Definitional unfolding of `supportSubalg`. -/
theorem supportSubalg_def (I : Finset (Fin p)) :
    supportSubalg I = Submodule.span (ZMod 2)
      (Set.range fun S : {S : Finset (Fin p) // S ⊆ I} ↦ monomial S.1) := (rfl)

/-- Membership in `supportSubalg I` holds iff every monomial in `polySupp ξ` is a subset of `I`. -/
@[simp]
theorem mem_supportSubalg_iff (I : Finset (Fin p)) (ξ : PolyAlg p) :
    ξ ∈ supportSubalg I ↔ ∀ S ∈ polySupp ξ, S ⊆ I := by
  classical
  have hs : supportSubalg I =
      Submodule.span (ZMod 2) (polyBasis p '' {S : Finset (Fin p) | S ⊆ I}) := by
    rw [supportSubalg_def]
    congr 1
    ext y
    simp only [Set.mem_range, Subtype.exists, Set.mem_image, Set.mem_ofPred_eq, ← monomial_def]
    exact ⟨fun ⟨S, hS, h⟩ ↦ ⟨S, hS, h⟩, fun ⟨S, hS, h⟩ ↦ ⟨S, hS, h⟩⟩
  rw [hs, Basis.mem_span_image (polyBasis p)]
  simp only [Set.subset_def, Set.mem_ofPred_eq, ← polySupp_def, Finset.mem_coe]

/-- `monomial S ∈ supportSubalg I` iff `S ⊆ I`. -/
theorem monomial_mem_supportSubalg_iff (I S : Finset (Fin p)) :
    monomial S ∈ supportSubalg I ↔ S ⊆ I := by
  rw [mem_supportSubalg_iff]
  constructor
  · intro h
    exact h S (by simp)
  · intro hSI T hT
    rw [mem_polySupp_iff, polyCoeff_monomial] at hT
    by_cases h : S = T
    · subst h; exact hSI
    · simp [h] at hT

/-- Product of two elements of `supportSubalg I` lies in `supportSubalg I`. -/
theorem mul_mem_supportSubalg {I : Finset (Fin p)} {ξ η : PolyAlg p}
    (hξ : ξ ∈ supportSubalg I) (hη : η ∈ supportSubalg I) :
    ξ * η ∈ supportSubalg I := by
  rw [poly_eq_sum_polySupp ξ, poly_eq_sum_polySupp η, Finset.sum_mul]
  refine Submodule.sum_mem _ fun S hS ↦ ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun T hT ↦ ?_
  rw [monomial_mul]
  split_ifs
  · exact (monomial_mem_supportSubalg_iff I (S ∪ T)).mpr
      (Finset.union_subset ((mem_supportSubalg_iff I ξ).mp hξ S hS)
        ((mem_supportSubalg_iff I η).mp hη T hT))
  · exact Submodule.zero_mem _

/-- Restriction operator `R_I : PolyAlg p →ₐ[ZMod 2] PolyAlg p` projecting onto the subalgebra
generated by `{δ^i | i ∈ I}` (setting `δ^j ↦ 0` for `j ∉ I`). -/
noncomputable def restrictPoly (I : Finset (Fin p)) : PolyAlg p →ₐ[ZMod 2] PolyAlg p := by
  classical
  let f : (Fin p → ZMod 2) →ₗ[ZMod 2] PolyAlg p :=
    { toFun := fun v ↦ ExteriorAlgebra.ι (ZMod 2) (fun i ↦ if i ∈ I then v i else 0)
      map_add' := fun u v ↦ by
        have h : (fun i ↦ if i ∈ I then u i + v i else 0) =
            (fun i ↦ if i ∈ I then u i else 0) + (fun i ↦ if i ∈ I then v i else 0) := by
          ext i; by_cases hi : i ∈ I <;> simp [hi]
        simp only [Pi.add_apply]
        rw [h, map_add]
      map_smul' := fun r v ↦ by
        have h : (fun i ↦ if i ∈ I then r * v i else 0) =
            r • (fun i ↦ if i ∈ I then v i else 0) := by
          ext i; by_cases hi : i ∈ I <;> simp [hi]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [h, map_smul] }
  exact ExteriorAlgebra.lift (ZMod 2) ⟨f, fun v ↦ ExteriorAlgebra.ι_sq_zero _⟩

/-- `restrictPoly I` sends `delta p i` to `delta p i` if `i ∈ I`, and `0` otherwise. -/
@[simp]
theorem restrictPoly_delta (I : Finset (Fin p)) (i : Fin p) :
    restrictPoly I (delta p i) = if i ∈ I then delta p i else 0 := by
  classical
  rw [delta_def, restrictPoly, ExteriorAlgebra.lift_ι_apply]
  dsimp
  by_cases hi : i ∈ I
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    have hfun : (fun j : Fin p ↦ if j ∈ I then (Pi.single i (1 : ZMod 2) : Fin p → ZMod 2) j
        else 0) = Pi.single i 1 := by
      ext j
      by_cases hij : j = i
      · subst hij; simp [hi]
      · simp [hij]
    rw [hfun]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    have hfun : (fun j : Fin p ↦ if j ∈ I then (Pi.single i (1 : ZMod 2) : Fin p → ZMod 2) j
        else 0) = 0 := by
      ext j
      by_cases hij : j = i
      · subst hij; simp [hi]
      · simp [hij]
    rw [hfun, map_zero]

/-- `restrictPoly I` sends `monomial S` to `monomial S` if `S ⊆ I`, and `0` otherwise. -/
@[simp]
theorem restrictPoly_monomial (I S : Finset (Fin p)) :
    restrictPoly I (monomial S) = if S ⊆ I then monomial S else 0 := by
  classical
  rw [monomial_eq_noncommProd]
  induction S using Finset.induction_on with
  | empty =>
    rw [noncommProd_delta_empty, map_one,
      ite_eq_left_iff.mpr fun h ↦ absurd (empty_subset I) h]
  | @insert a S ha ih =>
    rw [noncommProd_delta_insert ha, map_mul, restrictPoly_delta]
    by_cases haI : a ∈ I
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd haI h, ih]
      by_cases hSI : S ⊆ I
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hSI h,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.insert_subset_iff.mpr ⟨haI, hSI⟩) h,
          ← monomial_eq_noncommProd, delta_mul_monomial_of_notMem ha]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSI, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd (Finset.insert_subset_iff.mp h).2 hSI]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h haI, zero_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.insert_subset_iff.mp h).1 haI]

/-- `restrictPoly I` preserves `polyGrade p k`. -/
theorem restrictPoly_mem_polyGrade {k : ℕ} (I : Finset (Fin p)) {ξ : PolyAlg p}
    (hξ : ξ ∈ polyGrade p k) :
    restrictPoly I ξ ∈ polyGrade p k := by
  rw [poly_eq_sum_polySupp ξ, map_sum]
  refine Submodule.sum_mem _ fun S hS ↦ ?_
  rw [restrictPoly_monomial]
  split_ifs
  · rw [← (mem_polyGrade_iff k ξ).mp hξ S hS]
    exact monomial_mem_polyGrade S
  · exact Submodule.zero_mem _

/-- Image of `restrictPoly I` lies in `supportSubalg I`. -/
theorem restrictPoly_mem_supportSubalg (I : Finset (Fin p)) (ξ : PolyAlg p) :
    restrictPoly I ξ ∈ supportSubalg I := by
  rw [poly_eq_sum_polySupp ξ, map_sum]
  refine Submodule.sum_mem _ fun S _ ↦ ?_
  rw [restrictPoly_monomial]
  split_ifs with hSI
  · exact (monomial_mem_supportSubalg_iff I S).mpr hSI
  · exact Submodule.zero_mem _

/-- `restrictPoly I` acts as the identity on `supportSubalg I`. -/
theorem restrictPoly_eq_self_of_mem_supportSubalg {I : Finset (Fin p)} {ξ : PolyAlg p}
    (hξ : ξ ∈ supportSubalg I) :
    restrictPoly I ξ = ξ := by
  classical
  conv_lhs => rw [poly_eq_sum_polySupp ξ, map_sum]
  conv_rhs => rw [poly_eq_sum_polySupp ξ]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSI : S ⊆ I := (mem_supportSubalg_iff I ξ).mp hξ S hS
  rw [restrictPoly_monomial, ite_eq_left_iff.mpr fun h ↦ absurd hSI h]

/-- `restrictPoly I` acts on `polyCoeff` by keeping `S ⊆ I` and zeroing outside `I`. -/
theorem polyCoeff_restrictPoly (I : Finset (Fin p)) (ξ : PolyAlg p) (S : Finset (Fin p)) :
    polyCoeff (restrictPoly I ξ) S = if S ⊆ I then polyCoeff ξ S else 0 := by
  classical
  conv_lhs => rw [poly_eq_sum_univ ξ, map_sum]
  simp_rw [map_smul, restrictPoly_monomial]
  have hcoord : ∀ y : PolyAlg p, polyCoeff y S = (polyBasis p).coord S y := fun _ ↦ rfl
  simp_rw [hcoord, map_sum, map_smul, smul_eq_mul]
  have hterm : ∀ T : Finset (Fin p),
      (polyBasis p).coord S (if T ⊆ I then monomial T else 0) =
        if T ⊆ I then (if T = S then 1 else 0) else 0 := fun T ↦ by
    by_cases hTI : T ⊆ I
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hTI h, ite_eq_left_iff.mpr fun h ↦ absurd hTI h]
      exact polyCoeff_monomial T S
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTI, ite_eq_right_iff.mpr fun h ↦ absurd h hTI,
        map_zero]
  simp_rw [hterm]
  by_cases hSI : S ⊆ I
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hSI h]
    rw [Finset.sum_eq_single S]
    · simp [hSI, ← hcoord]
    · intro T _ hTS
      by_cases hTI : T ⊆ I
      · simp [hTI, hTS]
      · simp [hTI]
    · intro h
      exact absurd (Finset.mem_univ S) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSI]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    by_cases hTI : T ⊆ I
    · have hTS : T ≠ S := fun h ↦ hSI (h ▸ hTI)
      simp [hTI, hTS]
    · simp [hTI]

/-- Elementary symmetric polynomial `e_d(I) = ∑_{S ⊆ I, |S| = d} δ^S` of degree `d` on `I`. -/
noncomputable def elemSym (I : Finset (Fin p)) (d : ℕ) : PolyAlg p :=
  ∑ S ∈ I.powersetCard d, monomial S

/-- Definitional unfolding of `elemSym`. -/
theorem elemSym_def (I : Finset (Fin p)) (d : ℕ) :
    elemSym I d = ∑ S ∈ I.powersetCard d, monomial S := (rfl)

/-- `elemSym I d` is homogeneous of degree `d`. -/
theorem elemSym_mem_polyGrade (I : Finset (Fin p)) (d : ℕ) :
    elemSym I d ∈ polyGrade p d := by
  rw [elemSym_def]
  refine Submodule.sum_mem _ fun S hS ↦ ?_
  rw [← (Finset.mem_powersetCard.mp hS).2]
  exact monomial_mem_polyGrade S

/-- `elemSym I d` is supported on `I`. -/
theorem elemSym_mem_supportSubalg (I : Finset (Fin p)) (d : ℕ) :
    elemSym I d ∈ supportSubalg I := by
  rw [elemSym_def]
  refine Submodule.sum_mem _ fun S hS ↦ ?_
  exact (monomial_mem_supportSubalg_iff I S).mpr (Finset.mem_powersetCard.mp hS).1

/-- Restricting `elemSym J d` to `I` yields `elemSym (J ∩ I) d` (SM Eq. (S6)-(S7)). -/
@[simp]
theorem restrictPoly_elemSym (J I : Finset (Fin p)) (d : ℕ) :
    restrictPoly I (elemSym J d) = elemSym (J ∩ I) d := by
  classical
  rw [elemSym_def, map_sum, elemSym_def]
  simp_rw [restrictPoly_monomial]
  have hsub : (J ∩ I).powersetCard d = (J.powersetCard d).filter (fun S ↦ S ⊆ I) := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]
    tauto
  rw [hsub, Finset.sum_filter]

/-- Specialization of `restrictPoly_elemSym` to `J = Finset.univ`. -/
theorem restrictPoly_elemSym_univ (I : Finset (Fin p)) (d : ℕ) :
    restrictPoly I (elemSym Finset.univ d) = elemSym I d := by
  rw [restrictPoly_elemSym, Finset.univ_inter]

/-- `elemSym I 1` is the linear sum `∑ i ∈ I, delta p i`. -/
theorem elemSym_one (I : Finset (Fin p)) :
    elemSym I 1 = ∑ i ∈ I, delta p i := by
  rw [elemSym_def, Finset.powersetCard_one]
  simp

/-- `elemSym I 0 = 1`. -/
@[simp]
theorem elemSym_zero (I : Finset (Fin p)) : elemSym I 0 = 1 := by
  rw [elemSym_def, Finset.powersetCard_zero]
  simp

end GradingAndRestriction

/-! ### 3. Tensor-Product Representation on `GlobalSpace` and Faithfulness -/

section Representation

variable {p : ℕ} {Bit Check : Fin p → Type*}

/-- Monomial operator `δ^S = ⨂_{j} O^j` on `GlobalSpace Bit Check`, where `O^j = extDiff (C j)`
for `j ∈ S` and `O^j = id` for `j ∉ S` (SM Eq. (S3)-(S4)). -/
noncomputable def monomialOp (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (S : Finset (Fin p)) :
    GlobalSpace Bit Check →ₗ[ZMod 2] GlobalSpace Bit Check :=
  PiTensorProduct.map fun j ↦ if j ∈ S then extDiff (C j) else LinearMap.id

/-- Definitional unfolding of `monomialOp`. -/
theorem monomialOp_def (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (S : Finset (Fin p)) :
    monomialOp C S =
      PiTensorProduct.map fun j ↦ if j ∈ S then extDiff (C j) else LinearMap.id := (rfl)

/-- Action of `monomialOp C S` on a pure tensor `⨂ₜ i, v i` (SM Eq. (S5)). -/
@[simp]
theorem monomialOp_tprod (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (S : Finset (Fin p)) (v : Π i : Fin p, LocalSpace (Bit i) (Check i)) :
    monomialOp C S (⨂ₜ[ZMod 2] i, v i) =
      ⨂ₜ[ZMod 2] i, if i ∈ S then extDiff (C i) (v i) else v i := by
  classical
  rw [monomialOp_def, PiTensorProduct.map_tprod]
  refine congrArg (PiTensorProduct.tprod (ZMod 2)) (funext fun i ↦ ?_)
  by_cases hi : i ∈ S <;> simp [hi]

/-- `monomialOp C ∅ = id`. -/
@[simp]
theorem monomialOp_empty (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) :
    monomialOp C (∅ : Finset (Fin p)) = LinearMap.id := by
  rw [monomialOp_def]
  simp [PiTensorProduct.map_id]

/-- Composition of monomial operators matches multiplication in `PolyAlg p`. -/
theorem monomialOp_comp (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (S T : Finset (Fin p)) :
    (monomialOp C S).comp (monomialOp C T) =
      if Disjoint S T then monomialOp C (S ∪ T) else 0 := by
  classical
  rw [monomialOp_def, monomialOp_def, ← PiTensorProduct.map_comp]
  by_cases h : Disjoint S T
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', monomialOp_def]
    refine congrArg PiTensorProduct.map (funext fun i ↦ ?_)
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
    · exact absurd hiT (Finset.disjoint_left.mp h hiS)
    · simp [hiS, hiT]
    · simp [hiS, hiT]
    · simp [hiS, hiT]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    rw [Finset.not_disjoint_iff] at h
    obtain ⟨j, hjS, hjT⟩ := h
    refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply,
      PiTensorProduct.tprod_eq_tprodCoeff_one]
    refine PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ j ?_
    simp [hjS, hjT]

private lemma sum_symmetric_finset_zero {E : Type*} [AddCommMonoid E] [Module (ZMod 2) E]
    (f : Fin p → Fin p → E) (hdiag : ∀ i, f i i = 0) (hsym : ∀ i j, f i j = f j i)
    (S : Finset (Fin p)) :
    ∑ i ∈ S, ∑ j ∈ S, f i j = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    rw [hdiag a, zero_add, Finset.sum_add_distrib, ih, add_zero]
    have hswap : ∑ x ∈ S, f x a = ∑ x ∈ S, f a x :=
      Finset.sum_congr rfl fun x _ ↦ hsym x a
    rw [hswap]
    have hadd : (∑ x ∈ S, f a x) + ∑ x ∈ S, f a x = (1 + 1 : ZMod 2) • ∑ x ∈ S, f a x := by
      rw [add_smul, one_smul]
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [hadd, h2, zero_smul]

/-- Canonical `ZMod 2`-algebra representation `polyRep C : PolyAlg p →ₐ[ZMod 2] End (GlobalSpace)`
sending `δ^i` to `monomialOp C {i}` and `monomial S` to `monomialOp C S` (SM §S2.3). -/
noncomputable def polyRep (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) :
    PolyAlg p →ₐ[ZMod 2] Module.End (ZMod 2) (GlobalSpace Bit Check) := by
  classical
  let f : (Fin p → ZMod 2) →ₗ[ZMod 2] Module.End (ZMod 2) (GlobalSpace Bit Check) :=
    { toFun := fun c ↦ ∑ i : Fin p, c i • monomialOp C {i}
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  refine ExteriorAlgebra.lift (ZMod 2) ⟨f, fun c ↦ ?_⟩
  change (∑ i : Fin p, c i • monomialOp C {i}) * (∑ j : Fin p, c j • monomialOp C {j}) = 0
  let g : Fin p → Fin p → Module.End (ZMod 2) (GlobalSpace Bit Check) :=
    fun i j ↦ (c i • monomialOp C {i}) * (c j • monomialOp C {j})
  have hdiag : ∀ i, g i i = 0 := fun i ↦ by
    change (c i • monomialOp C {i}).comp (c i • monomialOp C {i}) = 0
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, monomialOp_comp]
    simp
  have hsym : ∀ i j, g i j = g j i := fun i j ↦ by
    change (c i • monomialOp C {i}).comp (c j • monomialOp C {j}) =
      (c j • monomialOp C {j}).comp (c i • monomialOp C {i})
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, monomialOp_comp,
      mul_comm (c i) (c j), disjoint_comm, union_comm]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact sum_symmetric_finset_zero g hdiag hsym Finset.univ

/-- `polyRep C` maps generator `delta p i` to `monomialOp C {i}`. -/
@[simp]
theorem polyRep_delta (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (i : Fin p) :
    polyRep C (delta p i) = monomialOp C {i} := by
  rw [polyRep, delta_def, ExteriorAlgebra.lift_ι_apply]
  dsimp
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `polyRep C` maps `monomial S` to `monomialOp C S`. -/
@[simp]
theorem polyRep_monomial (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (S : Finset (Fin p)) :
    polyRep C (monomial S) = monomialOp C S := by
  rw [monomial_eq_noncommProd]
  induction S using Finset.induction_on with
  | empty =>
    rw [noncommProd_delta_empty, map_one, monomialOp_empty]
    rfl
  | @insert a S ha ih =>
    have hdisj : Disjoint ({a} : Finset (Fin p)) S := Finset.disjoint_singleton_left.mpr ha
    rw [noncommProd_delta_insert ha, map_mul, polyRep_delta, ih]
    change (monomialOp C {a}).comp (monomialOp C S) = monomialOp C (insert a S)
    rw [monomialOp_comp, ite_eq_left_iff.mpr fun h ↦ absurd hdisj h, Finset.singleton_union]

private lemma monomialOp_tprod_basis_eval
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (hC : ∀ i : Fin p, (C i).δ ≠ 0) (I S : Finset (Fin p)) (hSI : S ⊆ I) :
    ∃ b₀ : Π i, Bit i → ZMod 2,
      let vI : GlobalSpace Bit Check :=
        ⨂ₜ[ZMod 2] i, if i ∈ I then (b₀ i, 0) else (0, (C i).δ (b₀ i))
      ∃ ψ : GlobalSpace Bit Check →ₗ[ZMod 2] ZMod 2,
        ∀ T : Finset (Fin p), T ⊆ I →
          ψ (monomialOp C T vI) = if T = S then 1 else 0 := by
  classical
  have hex : ∀ i : Fin p, ∃ (b : Bit i → ZMod 2) (j : Bit i) (k : Check i),
      b j = 1 ∧ (C i).δ b k = 1 := by
    intro i
    have hne : ∃ b : Bit i → ZMod 2, (C i).δ b ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hC i (LinearMap.ext h0)
    obtain ⟨b, hb⟩ := hne
    have hbk : ∃ k : Check i, (C i).δ b k ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hb (funext h0)
    obtain ⟨k, hk⟩ := hbk
    have hbne : b ≠ 0 := by
      rintro rfl
      rw [map_zero] at hb
      exact hb rfl
    have hbj : ∃ j : Bit i, b j ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hbne (funext h0)
    obtain ⟨j, hj⟩ := hbj
    exact ⟨b, j, k, (zmod2_ne_zero_iff (b j)).mp hj, (zmod2_ne_zero_iff _).mp hk⟩
  choose b₀ j₀ k₀ hb₁ hc₁ using hex
  refine ⟨b₀, ?_⟩
  let φ : (Π i : Fin p, LocalSpace (Bit i) (Check i)) →ₘₗ[ZMod 2] ZMod 2 :=
    MultilinearMap.mkPiRing (ZMod 2) (Fin p) 1 |>.compLinearMap
      fun i ↦ if i ∈ I \ S then
        ({ toFun := fun v ↦ v.1 (j₀ i)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : LocalSpace (Bit i) (Check i) →ₗ[ZMod 2] ZMod 2)
      else
        ({ toFun := fun v ↦ v.2 (k₀ i)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : LocalSpace (Bit i) (Check i) →ₗ[ZMod 2] ZMod 2)
  refine ⟨PiTensorProduct.lift φ, fun T hTI ↦ ?_⟩
  rw [monomialOp_tprod, PiTensorProduct.lift.tprod]
  dsimp only [φ, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply]
  rw [smul_eq_mul, mul_one]
  by_cases hTS : T = S
  · subst hTS
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hiIS : i ∈ I \ T
    · have hiI : i ∈ I := (Finset.mem_sdiff.mp hiIS).1
      have hiT : i ∉ T := (Finset.mem_sdiff.mp hiIS).2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hiIS h]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiT,
        ite_eq_left_iff.mpr fun h ↦ absurd hiI h]
      exact hb₁ i
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiIS]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hiT : i ∈ T
      · have hiI : i ∈ I := hTI hiT
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hiT h,
          ite_eq_left_iff.mpr fun h ↦ absurd hiI h, extDiff_apply]
        exact hc₁ i
      · have hiI : i ∉ I := fun h ↦ hiIS (Finset.mem_sdiff.mpr ⟨h, hiT⟩)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiT,
          ite_eq_right_iff.mpr fun h ↦ absurd h hiI]
        exact hc₁ i
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTS]
    have hdiff : ∃ i : Fin p, (i ∈ T ∧ i ∉ S) ∨ (i ∉ T ∧ i ∈ S) := by
      by_contra hnone
      push Not at hnone
      apply hTS
      ext i
      have hi := hnone i
      tauto
    obtain ⟨i, ⟨hiT, hiS⟩ | ⟨hiT, hiS⟩⟩ := hdiff
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hiI : i ∈ I := hTI hiT
      have hiIS : i ∈ I \ S := Finset.mem_sdiff.mpr ⟨hiI, hiS⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hiIS h]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hiT h,
        ite_eq_left_iff.mpr fun h ↦ absurd hiI h, extDiff_apply]
      rfl
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hiI : i ∈ I := hSI hiS
      have hiIS : i ∉ I \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hiS
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiIS]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiT,
        ite_eq_left_iff.mpr fun h ↦ absurd hiI h]
      rfl

/-- If every input code has `δ ≠ 0`, then `polyRep C` is injective on `PolyAlg p`. -/
theorem polyRep_injective (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (hC : ∀ i : Fin p, (C i).δ ≠ 0) :
    Function.Injective (polyRep C) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  apply poly_ext
  intro S
  rw [polyCoeff_zero]
  obtain ⟨b₀, ψ, hψ⟩ := monomialOp_tprod_basis_eval C hC Finset.univ S (Finset.subset_univ S)
  let v : GlobalSpace Bit Check := ⨂ₜ[ZMod 2] i, (b₀ i, (0 : Check i → ZMod 2))
  have hv_eq : v = ⨂ₜ[ZMod 2] i, if i ∈ (Finset.univ : Finset (Fin p))
      then (b₀ i, 0) else (0, (C i).δ (b₀ i)) := by
    refine congrArg (PiTensorProduct.tprod (ZMod 2)) (funext fun i ↦ ?_)
    simp
  have hzero : ψ (polyRep C ξ v) = 0 := by rw [hξ]; simp
  rw [poly_eq_sum_univ ξ, map_sum] at hzero
  simp only [map_smul, polyRep_monomial, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, smul_eq_mul] at hzero
  rw [hv_eq] at hzero
  simp_rw [hψ _ (Finset.subset_univ _)] at hzero
  simpa using hzero

/-- On a pure tensor in `sectorSubmodule T`, `monomialOp C S` lands in `sectorSubmodule (T \ S)`
when `S ⊆ T`, and vanishes when `¬ (S ⊆ T)`. -/
theorem monomialOp_tprod_sector
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (S T : Finset (Fin p)) (v : Π i : Fin p, LocalSpace (Bit i) (Check i))
    (hbit : ∀ i ∈ T, (v i).2 = 0) (hchk : ∀ j ∉ T, (v j).1 = 0) :
    monomialOp C S (⨂ₜ[ZMod 2] i, v i) ∈
      if S ⊆ T then sectorSubmodule Bit Check (T \ S) else ⊥ := by
  classical
  by_cases hST : S ⊆ T
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hST h, monomialOp_tprod]
    refine tprod_mem_sectorSubmodule (T \ S) _ ?_ ?_
    · intro i hi
      have hiT : i ∈ T := (Finset.mem_sdiff.mp hi).1
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiS]
      exact hbit i hiT
    · intro j hj
      by_cases hjS : j ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjS h, extDiff_apply]
      · have hjT : j ∉ T := fun h ↦ hj (Finset.mem_sdiff.mpr ⟨h, hjS⟩)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjS]
        exact hchk j hjT
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hST, Submodule.mem_bot, monomialOp_tprod,
      PiTensorProduct.tprod_eq_tprodCoeff_one]
    rw [Finset.not_subset] at hST
    obtain ⟨j, hjS, hjT⟩ := hST
    refine PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ j ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hjS h, extDiff_apply, hchk j hjT, map_zero]
    rfl

/-- Applying `monomialOp C S` to `sectorSubmodule T`: lands in `sectorSubmodule (T \ S)` if
`S ⊆ T`, and vanishes if `¬ (S ⊆ T)`. -/
theorem monomialOp_mapsTo_sector
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (S T : Finset (Fin p)) {v : GlobalSpace Bit Check}
    (hv : v ∈ sectorSubmodule Bit Check T) :
    monomialOp C S v ∈ if S ⊆ T then sectorSubmodule Bit Check (T \ S) else ⊥ := by
  classical
  let _instF : Fintype {x : Π i : Fin p, Bit i ⊕ Check i // bitSupport x = T} :=
    Fintype.ofFinite _
  rw [sectorSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [map_sum]
  refine Submodule.sum_mem _ fun ⟨x, hx⟩ _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [globalBasis_apply]
  refine monomialOp_tprod_sector C S T _ ?_ ?_
  · intro i hi
    rw [← hx, mem_bitSupport_iff] at hi
    obtain ⟨b, hb⟩ := hi
    simp [hb]
  · intro j hj
    cases hxj : x j with
    | inl b => exact absurd ((mem_bitSupport_iff x j).mpr ⟨b, hxj⟩) (hx.symm ▸ hj)
    | inr c =>
      change (localSpaceBasis (Bit j) (Check j) (x j)).1 = 0
      rw [hxj, localSpaceBasis_inr]

/-- If `¬ (S ⊆ T)`, `monomialOp C S` vanishes identically on `sectorSubmodule Bit Check T`. -/
theorem monomialOp_eq_zero_on_sector_of_not_subset
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    {S T : Finset (Fin p)} (h : ¬ S ⊆ T) {v : GlobalSpace Bit Check}
    (hv : v ∈ sectorSubmodule Bit Check T) :
    monomialOp C S v = 0 := by
  have hm := monomialOp_mapsTo_sector C S T hv
  rwa [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, Submodule.mem_bot] at hm

/-- If `S ⊆ T`, `monomialOp C S` maps `sectorSubmodule T` into `sectorSubmodule (T \ S)`. -/
theorem monomialOp_mem_sector_of_subset
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    {S T : Finset (Fin p)} (h : S ⊆ T) {v : GlobalSpace Bit Check}
    (hv : v ∈ sectorSubmodule Bit Check T) :
    monomialOp C S v ∈ sectorSubmodule Bit Check (T \ S) := by
  have hm := monomialOp_mapsTo_sector C S T hv
  rwa [ite_eq_left_iff.mpr fun h' ↦ absurd h h'] at hm

/-- A homogeneous polynomial `ξ ∈ polyGrade p d` maps `tpChainGroup k` into
`tpChainGroup (k - d)` when `d ≤ k`, and annihilates `tpChainGroup k` when `k < d`. -/
theorem polyRep_mapsTo_tpChainGroup
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    {d k : ℕ} {ξ : PolyAlg p} (hξ : ξ ∈ polyGrade p d)
    {v : GlobalSpace Bit Check} (hv : v ∈ tpChainGroup Bit Check k) :
    polyRep C ξ v ∈ if d ≤ k then tpChainGroup Bit Check (k - d) else ⊥ := by
  classical
  let _instF : Fintype {x : Π i : Fin p, Bit i ⊕ Check i // (bitSupport x).card = k} :=
    Fintype.ofFinite _
  rw [tpChainGroup_def, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [map_sum]
  refine Submodule.sum_mem _ fun ⟨x, hx⟩ _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hx_mem : globalBasis (Bit := Bit) (Check := Check) x ∈
      sectorSubmodule Bit Check (bitSupport x) := by
    rw [sectorSubmodule_def]
    exact Submodule.subset_span ⟨⟨x, rfl⟩, rfl⟩
  rw [poly_eq_sum_polySupp ξ, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun S hS ↦ ?_
  rw [polyRep_monomial]
  have hScard : S.card = d := (mem_polyGrade_iff d ξ).mp hξ S hS
  by_cases hSx : S ⊆ bitSupport x
  · have hdk : d ≤ k := by rw [← hScard, ← hx]; exact Finset.card_le_card hSx
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hdk h, tpChainGroup_eq_iSup_sector]
    have hdiff : (bitSupport x \ S).card = k - d := by
      rw [Finset.card_sdiff_of_subset hSx, hx, hScard]
    refine Submodule.mem_iSup_of_mem (bitSupport x \ S) ?_
    refine Submodule.mem_iSup_of_mem
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hdiff⟩) ?_
    exact monomialOp_mem_sector_of_subset C hSx hx_mem
  · rw [monomialOp_eq_zero_on_sector_of_not_subset C hSx hx_mem]
    exact Submodule.zero_mem _

/-- If `ξ ∈ polyGrade p d` and `d ≤ k`, `polyRep C ξ` maps `tpChainGroup k` to
`tpChainGroup (k - d)`. -/
theorem polyRep_mem_tpChainGroup
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    {d k : ℕ} (hdk : d ≤ k) {ξ : PolyAlg p} (hξ : ξ ∈ polyGrade p d)
    {v : GlobalSpace Bit Check} (hv : v ∈ tpChainGroup Bit Check k) :
    polyRep C ξ v ∈ tpChainGroup Bit Check (k - d) := by
  have h := polyRep_mapsTo_tpChainGroup C hξ hv
  rwa [ite_eq_left_iff.mpr fun h' ↦ absurd hdk h'] at h

/-- On `sectorSubmodule S` with `S ⊆ I`, `polyRep C P` agrees with
`polyRep C (restrictPoly I P)`. -/
theorem polyRep_restrictPoly_on_sector
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    {I S : Finset (Fin p)} (hSI : S ⊆ I) (P : PolyAlg p)
    {v : GlobalSpace Bit Check} (hv : v ∈ sectorSubmodule Bit Check S) :
    polyRep C P v = polyRep C (restrictPoly I P) v := by
  classical
  conv_lhs => rw [poly_eq_sum_polySupp P, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [poly_eq_sum_polySupp P, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [restrictPoly_monomial]
  by_cases hTI : T ⊆ I
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hTI h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTI, map_zero, LinearMap.zero_apply,
      polyRep_monomial]
    have hnTS : ¬ T ⊆ S := fun h ↦ hTI (h.trans hSI)
    exact monomialOp_eq_zero_on_sector_of_not_subset C hnTS hv

/-- If `ξ ∈ supportSubalg I` and `v ∈ sectorSubmodule Bit Check I`, then `polyRep C ξ v` stays in
the span of sectors `S ⊆ I`, hence
`polyRep C P (polyRep C ξ v) = polyRep C (restrictPoly I P * ξ) v`. -/
theorem polyRep_comp_on_sectorSubmodule
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    {I : Finset (Fin p)} (P : PolyAlg p) {ξ : PolyAlg p} (hξ : ξ ∈ supportSubalg I)
    {v : GlobalSpace Bit Check} (hv : v ∈ sectorSubmodule Bit Check I) :
    polyRep C P (polyRep C ξ v) = polyRep C (restrictPoly I P * ξ) v := by
  rw [poly_eq_sum_polySupp ξ]
  simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum, polyRep_monomial]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSI : S ⊆ I := (mem_supportSubalg_iff I ξ).mp hξ S hS
  have hmem : monomialOp C S v ∈ sectorSubmodule Bit Check (I \ S) :=
    monomialOp_mem_sector_of_subset C hSI hv
  rw [polyRep_restrictPoly_on_sector C Finset.sdiff_subset P hmem,
    ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← polyRep_monomial C S, ← map_mul]

/-- Sufficiency of the bootstrap equation for ALL classical input codes: if
`restrictPoly I P * ξ = 0` and `ξ ∈ supportSubalg I`, then `(polyRep C P) ∘ₗ (polyRep C ξ)`
vanishes on `sectorSubmodule Bit Check I`. -/
theorem bootstrap_eq_suffic
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    {I : Finset (Fin p)} (P : PolyAlg p) {ξ : PolyAlg p} (hξ : ξ ∈ supportSubalg I)
    (hboot : restrictPoly I P * ξ = 0)
    {v : GlobalSpace Bit Check} (hv : v ∈ sectorSubmodule Bit Check I) :
    polyRep C P (polyRep C ξ v) = 0 := by
  rw [polyRep_comp_on_sectorSubmodule C P hξ hv, hboot, map_zero, LinearMap.zero_apply]

/-- For `P ∈ supportSubalg I` and codes with `∀ i, (C i).δ ≠ 0`, `polyRep C P` vanishes on
`sectorSubmodule Bit Check I` if and only if `P = 0`. -/
theorem polyRep_vanish_on_sectorSubmodule_iff
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hC : ∀ i : Fin p, (C i).δ ≠ 0)
    (I : Finset (Fin p)) {P : PolyAlg p} (hP : P ∈ supportSubalg I) :
    (∀ v ∈ sectorSubmodule Bit Check I, polyRep C P v = 0) ↔ P = 0 := by
  classical
  constructor
  · intro hvan
    apply poly_ext
    intro S
    rw [polyCoeff_zero]
    by_cases hSI : S ⊆ I
    · obtain ⟨b₀, ψ, hψ⟩ := monomialOp_tprod_basis_eval C hC I S hSI
      let vI : GlobalSpace Bit Check :=
        ⨂ₜ[ZMod 2] i, if i ∈ I then (b₀ i, 0) else (0, (C i).δ (b₀ i))
      have hvI_mem : vI ∈ sectorSubmodule Bit Check I := by
        refine tprod_mem_sectorSubmodule I _ ?_ ?_
        · intro i hi; simp [hi]
        · intro j hj; simp [hj]
      have hzero : ψ (polyRep C P vI) = 0 := by rw [hvan vI hvI_mem, map_zero]
      rw [poly_eq_sum_polySupp P, map_sum, LinearMap.sum_apply, map_sum] at hzero
      have hsum : ∑ T ∈ polySupp P, ψ (polyRep C (monomial T) vI) =
          if S ∈ polySupp P then (1 : ZMod 2) else 0 := by
        have hT : ∀ T ∈ polySupp P, ψ (polyRep C (monomial T) vI) =
            if T = S then (1 : ZMod 2) else 0 := by
          intro T hTmem
          rw [polyRep_monomial]
          exact hψ T ((mem_supportSubalg_iff I P).mp hP T hTmem)
        rw [Finset.sum_congr rfl hT]
        simp [Finset.sum_ite_eq']
      rw [hsum] at hzero
      by_cases hSin : S ∈ polySupp P
      · simp [hSin] at hzero
      · exact Finsupp.notMem_support_iff.mp hSin
    · exact Finsupp.notMem_support_iff.mp fun hSin ↦
        hSI ((mem_supportSubalg_iff I P).mp hP S hSin)
  · rintro rfl v _
    simp

/-- Necessity and sufficiency of the bootstrap equation (`QBP20260129.tex:218-221`) when every
input code has `δ ≠ 0`: for `ξ ∈ supportSubalg I`, `(polyRep C P) ∘ (polyRep C ξ)` vanishes on
`sectorSubmodule Bit Check I` if and only if `restrictPoly I P * ξ = 0`. -/
theorem bootstrap_eq_iff
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hC : ∀ i : Fin p, (C i).δ ≠ 0)
    (I : Finset (Fin p)) (P : PolyAlg p) {ξ : PolyAlg p} (hξ : ξ ∈ supportSubalg I) :
    (∀ v ∈ sectorSubmodule Bit Check I, polyRep C P (polyRep C ξ v) = 0) ↔
      restrictPoly I P * ξ = 0 := by
  have hmem : restrictPoly I P * ξ ∈ supportSubalg I :=
    mul_mem_supportSubalg (restrictPoly_mem_supportSubalg I P) hξ
  have heq : ∀ v ∈ sectorSubmodule Bit Check I,
      polyRep C P (polyRep C ξ v) = polyRep C (restrictPoly I P * ξ) v :=
    fun v hv ↦ polyRep_comp_on_sectorSubmodule C P hξ hv
  refine Iff.trans (forall₂_congr fun v hv ↦ ?_)
    (polyRep_vanish_on_sectorSubmodule_iff C hC I hmem)
  rw [heq v hv]

end Representation

end Papers.arxiv_2601_22363
