/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Jiang, "Discrete Concavity of
   Token-Graph Spectral Radii via Lorentzian Semigroups", arXiv:2609.25037,
   https://arxiv.org/abs/2609.25037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LorentzianPolarize
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2609_25037.TokenMatrix

/-!
# Multiaffine Polynomial Encoding, Local/Global Generators, and Slice Identification

Formalizes the polynomial encoding and generator-slice correspondence from Sections 2 and 4 of
`arXiv:2609.25037v1` inside `namespace Papers.arxiv_2609_25037`:
the subset polynomial isomorphism (`subsetPoly`), level-$k$ homogeneous encoding (`levelPoly`),
the $\kappa$-bounded homogeneous polynomial space $\mathbb{R}_\kappa[y, z]$ with
$\kappa = (n, 1, \dots, 1)$ (`tokenKappa`, `BoundedIdx`, `boundedVecToPoly`, `polyToBoundedVec`),
the local edge generators $L_e^{(\vartheta)}$ (`localEdgeGenMatrix`, `localEdgeGenPoly`), the
global generator $L^{(\vartheta)} = \sum_e w_e L_e^{(\vartheta)}$ (`globalGenMatrix`,
`globalGenPoly`), and the slice identification `eq:slice-identification` and semigroup slice
`eq:slice-semigroup`.

## Main declarations

- **Subset and level polynomial maps**: `subsetMonomial`, `subsetPoly`, `coeff_subsetPoly`,
  `injective_subsetPoly`, `levelPoly`, `isHomogeneous_levelPoly`, `injective_levelPoly`.
- **$\kappa$-bounded polynomial space**: `tokenKappa`, `BoundedIdx`, `boundedBasisMonomial`,
  `boundedMultiIdx`, `boundedVecToPoly`, `polyToBoundedVec`, `hasDegBound_boundedVecToPoly`,
  `polyToBoundedVec_boundedVecToPoly`, `boundedVecToPoly_polyToBoundedVec`.
- **Generators and slice correspondence**: `localEdgeGenMatrix`, `localEdgeGenPoly`,
  `localEdgeGenPoly_apply_of_card_inter_eq_one`, `localEdgeGenPoly_apply_of_card_inter_ne_one`,
  `globalGenMatrix`, `globalGenPoly`, `globalGenPoly_eq_sum`, `levelToBoundedVec`,
  `globalGenMatrix_mulVec_levelToBoundedVec`, `pow_globalGenMatrix_mulVec_levelToBoundedVec`,
  `exp_globalGenMatrix_mulVec_levelToBoundedVec`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.25037v1`):
Section 2 (`eq:subset-polynomial-identification`, `eq:local-generator`, `eq:slice-identification`,
`eq:kappa-prelim`) and Section 4 (`eq:slice-semigroup`).

## Formalization Notes

None.
-/

@[expose] public section

open WeightedGraph
open scoped Matrix symmDiff

namespace Papers.arxiv_2609_25037

/-! ### 1. Multiaffine Subset Polynomials and Bounded Degree Encoding -/

section PolynomialEncoding

variable {V : Type*}

/-- The multiaffine monomial `z^S = ∏ v ∈ S, X v` in `MvPolynomial V ℝ`. -/
noncomputable def subsetMonomial (S : Finset V) : MvPolynomial V ℝ := ∏ v ∈ S, MvPolynomial.X v

theorem subsetMonomial_def (S : Finset V) : subsetMonomial S = ∏ v ∈ S, MvPolynomial.X v := rfl

@[simp]
theorem subsetMonomial_empty : subsetMonomial (∅ : Finset V) = 1 := by
  simp [subsetMonomial_def]

/-- `subsetMonomial S` is homogeneous of degree `S.card`. -/
theorem isHomogeneous_subsetMonomial (S : Finset V) : (subsetMonomial S).IsHomogeneous S.card := by
  rw [subsetMonomial_def]
  simpa using MvPolynomial.IsHomogeneous.prod S (fun v ↦ MvPolynomial.X v) (fun _ ↦ 1)
    fun v _ ↦ MvPolynomial.isHomogeneous_X ℝ v

private lemma subsetMonomial_eq_monomial (S : Finset V) :
    subsetMonomial S = MvPolynomial.monomial (∑ v ∈ S, Finsupp.single v 1) (1 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [subsetMonomial_empty]
  | insert a S ha ih =>
    rw [subsetMonomial_def, Finset.prod_insert ha, ← subsetMonomial_def, ih,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, Finset.sum_insert ha]

private lemma sum_single_one_apply [DecidableEq V] (S : Finset V) (v : V) :
    (∑ x ∈ S, Finsupp.single x 1) v = if v ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hva : a = v
    · subst hva; simp [ha]
    · simp [hva, Ne.symm hva]

private lemma sum_single_one_injective :
    Function.Injective (fun S : Finset V ↦ ∑ v ∈ S, Finsupp.single v (1 : ℕ)) := by
  classical
  intro S T h; ext v
  have hv := congrFun (congrArg DFunLike.coe h) v
  rw [sum_single_one_apply, sum_single_one_apply] at hv
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;> simp [hS, hT] at hv ⊢

/-- The linear identification `(c_S)_{S ⊆ V} ↦ ∑_{S ⊆ V} c_S z^S`. -/
noncomputable def subsetPoly [Fintype V] : (Finset V → ℝ) →ₗ[ℝ] MvPolynomial V ℝ where
  toFun c := ∑ S : Finset V, MvPolynomial.C (c S) * subsetMonomial S
  map_add' c₁ c₂ := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by simp [Algebra.smul_def, mul_assoc]

theorem subsetPoly_def [Fintype V] (c : Finset V → ℝ) :
    subsetPoly c = ∑ S : Finset V, MvPolynomial.C (c S) * subsetMonomial S := rfl

/-- Coefficient extraction for `subsetPoly`. -/
theorem coeff_subsetPoly [Fintype V] (c : Finset V → ℝ) (T : Finset V) :
    (subsetPoly c).coeff (∑ v ∈ T, Finsupp.single v 1) = c T := by
  classical
  rw [subsetPoly_def, MvPolynomial.coeff_sum, Finset.sum_eq_single T]
  · rw [subsetMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]; simp
  · intro S _ hST
    rw [subsetMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    split_ifs with h
    · exact absurd (sum_single_one_injective h) hST
    · rfl
  · intro hT; exact absurd (Finset.mem_univ T) hT

/-- `subsetPoly` is injective. -/
theorem injective_subsetPoly [Fintype V] : Function.Injective (subsetPoly (V := V)) := by
  intro c₁ c₂ h; ext T
  have hc := congrArg (fun f : MvPolynomial V ℝ ↦ f.coeff (∑ v ∈ T, Finsupp.single v 1)) h
  rwa [coeff_subsetPoly, coeff_subsetPoly] at hc

/-- The level-`k` linear identification `(c_S)_{|S| = k} ↦ ∑_{|S| = k} c_S z^S`. -/
noncomputable def levelPoly [Fintype V] (k : ℕ) :
    (TokenConfig V k → ℝ) →ₗ[ℝ] MvPolynomial V ℝ where
  toFun c := ∑ S : TokenConfig V k, MvPolynomial.C (c S) * subsetMonomial S.1
  map_add' c₁ c₂ := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by simp [Algebra.smul_def, mul_assoc]

theorem levelPoly_def [Fintype V] (k : ℕ) (c : TokenConfig V k → ℝ) :
    levelPoly k c = ∑ S : TokenConfig V k, MvPolynomial.C (c S) * subsetMonomial S.1 := rfl

/-- `levelPoly k c` is homogeneous of degree `k`. -/
theorem isHomogeneous_levelPoly [Fintype V] (k : ℕ) (c : TokenConfig V k → ℝ) :
    (levelPoly k c).IsHomogeneous k := by
  rw [levelPoly_def]; refine MvPolynomial.IsHomogeneous.sum _ _ k fun S _ ↦ ?_
  simpa only [S.2] using (isHomogeneous_subsetMonomial S.1).C_mul (c S)

/-- `levelPoly k` is injective. -/
theorem injective_levelPoly [Fintype V] (k : ℕ) : Function.Injective (levelPoly (V := V) k) := by
  have hsub : ∀ c : TokenConfig V k → ℝ,
      levelPoly k c = subsetPoly (fun S ↦ if h : S.card = k then c ⟨S, h⟩ else 0) := by
    intro c; rw [levelPoly_def, subsetPoly_def]
    have hfilt : (∑ S : Finset V,
        MvPolynomial.C (if h : S.card = k then c ⟨S, h⟩ else 0) * subsetMonomial S) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ S.card = k),
          MvPolynomial.C (if h : S.card = k then c ⟨S, h⟩ else 0) * subsetMonomial S := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hS : S.card = k <;> simp [hS]
    rw [hfilt]
    exact Finset.sum_bij (fun S _ ↦ S.1)
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      fun S _ ↦ by simp [S.2]
  intro c₁ c₂ h; rw [hsub, hsub] at h
  have hinj := injective_subsetPoly h; ext S; have hS := congrFun hinj S.1; simpa [S.2] using hS

/-- Coefficient extraction for `levelPoly k c` on `k`-subsets. -/
theorem coeff_levelPoly [Fintype V] {k : ℕ} (c : TokenConfig V k → ℝ) (T : TokenConfig V k) :
    (levelPoly k c).coeff (∑ v ∈ T.1, Finsupp.single v 1) = c T := by
  classical
  rw [levelPoly_def, MvPolynomial.coeff_sum, Finset.sum_eq_single T]
  · rw [subsetMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]; simp
  · intro S _ hST
    rw [subsetMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    split_ifs with h
    · exact absurd (Subtype.ext (sum_single_one_injective h)) hST
    · rfl
  · intro hT; exact absurd (Finset.mem_univ T) hT

/-- Coordinatewise degree bound `κ = (n, 1, ..., 1)` on `Option V`. -/
def tokenKappa (V : Type*) [Fintype V] : Option V → ℕ
  | none => Fintype.card V
  | some _ => 1

@[simp, grind =]
theorem tokenKappa_none (V : Type*) [Fintype V] :
    tokenKappa V none = Fintype.card V := rfl

@[simp, grind =]
theorem tokenKappa_some (V : Type*) [Fintype V] (v : V) :
    tokenKappa V (some v) = 1 := rfl

/-- Basis index `(q, S)` for the bounded space `ℝ_κ[y, z]` corresponding to `y^q z^S`. -/
abbrev BoundedIdx (V : Type*) [Fintype V] : Type _ := Fin (Fintype.card V + 1) × Finset V

/-- The basis monomial `y^q z^S` in `MvPolynomial (Option V) ℝ`. -/
noncomputable def boundedBasisMonomial [Fintype V] (p : BoundedIdx V) :
    MvPolynomial (Option V) ℝ :=
  MvPolynomial.X none ^ (p.1 : ℕ) * ∏ v ∈ p.2, MvPolynomial.X (some v)

theorem boundedBasisMonomial_def [Fintype V] (p : BoundedIdx V) :
    boundedBasisMonomial p =
      MvPolynomial.X none ^ (p.1 : ℕ) * ∏ v ∈ p.2, MvPolynomial.X (some v) := rfl

/-- Exponent multi-index in `Option V →₀ ℕ` corresponding to `p : BoundedIdx V`. -/
noncomputable def boundedMultiIdx [Fintype V] (p : BoundedIdx V) : Option V →₀ ℕ := by
  classical exact Finsupp.single none (p.1 : ℕ) + ∑ v ∈ p.2, Finsupp.single (some v) 1

/-- Value of `boundedMultiIdx p` at the homogenizing coordinate `none`. -/
theorem boundedMultiIdx_none [Fintype V] (p : BoundedIdx V) :
    boundedMultiIdx p none = (p.1 : ℕ) := by
  classical
  have hsum : (∑ v ∈ p.2, Finsupp.single (some v : Option V) 1) none = 0 := by
    rw [Finset.sum_apply']; exact Finset.sum_eq_zero fun v _ ↦ Finsupp.single_eq_of_ne (by simp)
  rw [boundedMultiIdx, Finsupp.add_apply, Finsupp.single_eq_same, hsum, add_zero]

/-- Value of `boundedMultiIdx p` at an occupation coordinate `some v`. -/
theorem boundedMultiIdx_some [Fintype V] [DecidableEq V] (p : BoundedIdx V) (v : V) :
    boundedMultiIdx p (some v) = if v ∈ p.2 then 1 else 0 := by
  classical
  have hsingle : Finsupp.single (none : Option V) (p.1 : ℕ) (some v) = 0 :=
    Finsupp.single_eq_of_ne (by simp)
  have hsum : (∑ u ∈ p.2, Finsupp.single (some u : Option V) 1) (some v) =
      if v ∈ p.2 then 1 else 0 := by
    induction p.2 using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
      by_cases hva : a = v
      · subst hva; simp [ha]
      · simp [hva, Ne.symm hva]
  rw [boundedMultiIdx, Finsupp.add_apply, hsingle, zero_add]; exact hsum

/-- `boundedMultiIdx` is injective on `BoundedIdx V`. -/
theorem boundedMultiIdx_injective [Fintype V] :
    Function.Injective (boundedMultiIdx (V := V)) := by
  classical
  intro p₁ p₂ h
  have hnone := congrFun (congrArg DFunLike.coe h) none
  rw [boundedMultiIdx_none, boundedMultiIdx_none] at hnone
  refine Prod.ext (Fin.ext hnone) ?_
  ext v; have hsome := congrFun (congrArg DFunLike.coe h) (some v)
  rw [boundedMultiIdx_some, boundedMultiIdx_some] at hsome
  by_cases h1 : v ∈ p₁.2 <;> by_cases h2 : v ∈ p₂.2 <;> simp [h1, h2] at hsome ⊢

/-- Monomial form of `boundedBasisMonomial`. -/
theorem boundedBasisMonomial_eq_monomial [Fintype V] (p : BoundedIdx V) :
    boundedBasisMonomial p = MvPolynomial.monomial (boundedMultiIdx p) (1 : ℝ) := by
  classical
  rw [boundedBasisMonomial_def, MvPolynomial.X_pow_eq_monomial]
  have hprod : (∏ v ∈ p.2, (MvPolynomial.X (some v) : MvPolynomial (Option V) ℝ)) =
      MvPolynomial.monomial (∑ v ∈ p.2, Finsupp.single (some v : Option V) 1) 1 := by
    induction p.2 using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        Finset.sum_insert ha]
  rw [hprod, MvPolynomial.monomial_mul_monomial, mul_one]; congr 1

/-- Every multi-index dominated by `tokenKappa V` arises from `boundedMultiIdx`. -/
theorem exists_boundedIdx_of_le_tokenKappa [Fintype V] {m : Option V →₀ ℕ}
    (hm : ∀ x, m x ≤ tokenKappa V x) : ∃ p : BoundedIdx V, boundedMultiIdx p = m := by
  classical
  refine ⟨(⟨m none, Nat.lt_succ_of_le (hm none)⟩, Finset.univ.filter fun v ↦ m (some v) = 1), ?_⟩
  ext x; cases x with
  | none => rw [boundedMultiIdx_none]
  | some v =>
    rw [boundedMultiIdx_some]
    have hle := hm (some v); rw [tokenKappa_some] at hle
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs with h <;> omega

/-- Linear forward map from coordinate vectors on `BoundedIdx V` to `MvPolynomial (Option V) ℝ`. -/
noncomputable def boundedVecToPoly [Fintype V] :
    (BoundedIdx V → ℝ) →ₗ[ℝ] MvPolynomial (Option V) ℝ where
  toFun c := ∑ p : BoundedIdx V, MvPolynomial.C (c p) * boundedBasisMonomial p
  map_add' c₁ c₂ := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [Algebra.smul_def, mul_assoc]

theorem boundedVecToPoly_def [Fintype V] (c : BoundedIdx V → ℝ) :
    boundedVecToPoly c = ∑ p : BoundedIdx V, MvPolynomial.C (c p) * boundedBasisMonomial p := rfl

/-- Every polynomial in the image of `boundedVecToPoly` satisfies `HasDegBound (tokenKappa V)`. -/
theorem hasDegBound_boundedVecToPoly [Fintype V] (c : BoundedIdx V → ℝ) :
    MvPolynomial.HasDegBound (tokenKappa V) (boundedVecToPoly c) := by
  classical
  rw [MvPolynomial.hasDegBound_iff]
  intro m hm x
  rw [boundedVecToPoly_def, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [boundedBasisMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial] at hp
  split_ifs at hp with hpm
  · subst hpm
    cases x with
    | none => rw [boundedMultiIdx_none, tokenKappa_none]; exact Nat.lt_succ_iff.mp p.1.2
    | some v => rw [boundedMultiIdx_some, tokenKappa_some]; split_ifs <;> simp
  · exact False.elim (hp rfl)

/-- Linear coefficient-extraction map from `MvPolynomial (Option V) ℝ` to `BoundedIdx V → ℝ`. -/
noncomputable def polyToBoundedVec [Fintype V] :
    MvPolynomial (Option V) ℝ →ₗ[ℝ] (BoundedIdx V → ℝ) where
  toFun f p := f.coeff (boundedMultiIdx p)
  map_add' f g := by ext p; simp
  map_smul' r f := by ext p; simp

theorem polyToBoundedVec_def [Fintype V] (f : MvPolynomial (Option V) ℝ) (p : BoundedIdx V) :
    polyToBoundedVec f p = f.coeff (boundedMultiIdx p) := rfl

@[simp]
theorem polyToBoundedVec_boundedVecToPoly [Fintype V] (c : BoundedIdx V → ℝ) :
    polyToBoundedVec (boundedVecToPoly c) = c := by
  classical
  ext p
  rw [polyToBoundedVec_def, boundedVecToPoly_def, MvPolynomial.coeff_sum, Finset.sum_eq_single p]
  · rw [boundedBasisMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]; simp
  · intro q _ hqp
    rw [boundedBasisMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    split_ifs with h
    · exact absurd (boundedMultiIdx_injective h) hqp
    · rfl
  · intro hp; exact absurd (Finset.mem_univ p) hp

@[simp]
theorem boundedVecToPoly_single_one [Fintype V] [DecidableEq V] (p : BoundedIdx V) :
    boundedVecToPoly (Pi.single p 1) = boundedBasisMonomial p := by
  rw [boundedVecToPoly_def, Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [hq]
  · intro h; exact absurd (Finset.mem_univ p) h

@[simp]
theorem polyToBoundedVec_boundedBasisMonomial [Fintype V] [DecidableEq V] (p : BoundedIdx V) :
    polyToBoundedVec (boundedBasisMonomial p) = Pi.single p 1 := by
  rw [← boundedVecToPoly_single_one p, polyToBoundedVec_boundedVecToPoly]

/-- Coefficient formula for `boundedVecToPoly c`: matches `c p` on `boundedMultiIdx p` and `0`
elsewhere. -/
theorem coeff_boundedVecToPoly [Fintype V] (c : BoundedIdx V → ℝ) (m : Option V →₀ ℕ) :
    (boundedVecToPoly c).coeff m =
      if h : ∃ p : BoundedIdx V, boundedMultiIdx p = m then c h.choose else 0 := by
  classical
  split_ifs with h
  · conv_lhs => rw [← h.choose_spec]
    rw [← polyToBoundedVec_def, polyToBoundedVec_boundedVecToPoly]
  · by_contra hne
    have hmem : m ∈ (boundedVecToPoly c).support := MvPolynomial.mem_support_iff.mpr hne
    obtain ⟨p, hp⟩ := exists_boundedIdx_of_le_tokenKappa (hasDegBound_boundedVecToPoly c m hmem)
    exact h ⟨p, hp⟩

/-- Right inverse property on the $\kappa$-bounded subspace: if `HasDegBound (tokenKappa V) f`,
then `boundedVecToPoly (polyToBoundedVec f) = f`. -/
theorem boundedVecToPoly_polyToBoundedVec [Fintype V] {f : MvPolynomial (Option V) ℝ}
    (hf : MvPolynomial.HasDegBound (tokenKappa V) f) :
    boundedVecToPoly (polyToBoundedVec f) = f := by
  classical
  rw [boundedVecToPoly_def]; conv_rhs => rw [f.as_sum]
  simp_rw [polyToBoundedVec_def, boundedBasisMonomial_eq_monomial, MvPolynomial.C_mul_monomial,
    mul_one]
  have hfilt : (∑ p : BoundedIdx V,
      MvPolynomial.monomial (boundedMultiIdx p) (f.coeff (boundedMultiIdx p))) =
        ∑ p ∈ Finset.univ.filter (fun p : BoundedIdx V ↦ boundedMultiIdx p ∈ f.support),
          MvPolynomial.monomial (boundedMultiIdx p) (f.coeff (boundedMultiIdx p)) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hmem : boundedMultiIdx p ∈ f.support
    · simp [hmem]
    · simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]
  rw [hfilt]
  refine Finset.sum_bij (fun p _ ↦ boundedMultiIdx p)
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2) (fun _ _ _ _ h ↦ boundedMultiIdx_injective h)
    (fun m hm ↦ let ⟨p, hp⟩ := exists_boundedIdx_of_le_tokenKappa (hf m hm)
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp ▸ hm⟩, hp⟩) fun _ _ ↦ rfl

end PolynomialEncoding

/-! ### 2. Local and Global Generators and Slice Identification -/

section LocalAndGlobalGenerators

variable {V : Type*}

/-- Matrix representation on `BoundedIdx V` of the local edge generator `L_e^(ϑ)`. -/
noncomputable def localEdgeGenMatrix [Fintype V] (e : Finset V) (ϑ : ℝ) :
    Matrix (BoundedIdx V) (BoundedIdx V) ℝ := by
  classical exact Matrix.of fun p₁ p₂ ↦
    if e.card = 2 ∧ (p₂.2 ∩ e).card = 1 ∧ p₁.1 = p₂.1 then
      (if p₁.2 = p₂.2 then ϑ else 0) + (if p₁.2 = symmDiff p₂.2 e then 1 else 0)
    else 0

theorem localEdgeGenMatrix_def [Fintype V] (e : Finset V) (ϑ : ℝ) :
    localEdgeGenMatrix e ϑ = by
      classical exact Matrix.of fun p₁ p₂ ↦
        if e.card = 2 ∧ (p₂.2 ∩ e).card = 1 ∧ p₁.1 = p₂.1 then
          (if p₁.2 = p₂.2 then ϑ else 0) + (if p₁.2 = symmDiff p₂.2 e then 1 else 0)
        else 0 := rfl

/-- Explicit `DecidableEq`-indexed entry evaluation for `localEdgeGenMatrix`. -/
theorem localEdgeGenMatrix_apply [Fintype V] [DecidableEq V] (e : Finset V) (ϑ : ℝ)
    (p₁ p₂ : BoundedIdx V) :
    localEdgeGenMatrix e ϑ p₁ p₂ =
      if e.card = 2 ∧ (p₂.2 ∩ e).card = 1 ∧ p₁.1 = p₂.1 then
        (if p₁.2 = p₂.2 then ϑ else 0) + (if p₁.2 = symmDiff p₂.2 e then 1 else 0)
      else 0 := by
  classical rw [localEdgeGenMatrix_def, Matrix.of_apply]; convert rfl

/-- The local edge generator `L_e^(ϑ)` acting on `MvPolynomial (Option V) ℝ`. -/
noncomputable def localEdgeGenPoly [Fintype V] (e : Finset V) (ϑ : ℝ) :
    MvPolynomial (Option V) ℝ →ₗ[ℝ] MvPolynomial (Option V) ℝ :=
  boundedVecToPoly ∘ₗ Matrix.mulVecLin (localEdgeGenMatrix e ϑ) ∘ₗ polyToBoundedVec

theorem localEdgeGenPoly_def [Fintype V] (e : Finset V) (ϑ : ℝ) :
    localEdgeGenPoly e ϑ =
      boundedVecToPoly ∘ₗ Matrix.mulVecLin (localEdgeGenMatrix e ϑ) ∘ₗ polyToBoundedVec := rfl

/-- Action of `localEdgeGenPoly e ϑ` on `y^q z^S` when `e.card = 2` and `|S ∩ e| = 1`. -/
theorem localEdgeGenPoly_apply_of_card_inter_eq_one [Fintype V] [DecidableEq V] {e : Finset V}
    (he : e.card = 2) (ϑ : ℝ) (q : Fin (Fintype.card V + 1)) {S : Finset V}
    (hS : (S ∩ e).card = 1) :
    localEdgeGenPoly e ϑ (boundedBasisMonomial (q, S)) =
      ϑ • boundedBasisMonomial (q, S) + boundedBasisMonomial (q, symmDiff S e) := by
  have hcol : localEdgeGenMatrix e ϑ *ᵥ Pi.single (q, S) 1 =
      ϑ • Pi.single (q, S) 1 + Pi.single (q, symmDiff S e) 1 := by
    ext ⟨q₁, S₁⟩; rw [Matrix.mulVec_single_one, Matrix.col_apply, localEdgeGenMatrix_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq,
      he, hS, true_and]
    by_cases hq : q₁ = q <;> by_cases hS1 : S₁ = S <;> by_cases hS2 : S₁ = symmDiff S e <;>
      simp [hq, hS1, hS2]
  rw [localEdgeGenPoly_def, LinearMap.comp_apply, LinearMap.comp_apply,
    polyToBoundedVec_boundedBasisMonomial, Matrix.mulVecLin_apply, hcol, map_add, map_smul,
    boundedVecToPoly_single_one, boundedVecToPoly_single_one]

/-- Action of `localEdgeGenPoly e ϑ` on `y^q z^S` when `|S ∩ e| ≠ 1`. -/
theorem localEdgeGenPoly_apply_of_card_inter_ne_one [Fintype V] [DecidableEq V] (e : Finset V)
    (ϑ : ℝ) (q : Fin (Fintype.card V + 1)) {S : Finset V} (hS : (S ∩ e).card ≠ 1) :
    localEdgeGenPoly e ϑ (boundedBasisMonomial (q, S)) = 0 := by
  rw [localEdgeGenPoly_def, LinearMap.comp_apply, LinearMap.comp_apply,
    polyToBoundedVec_boundedBasisMonomial, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    boundedVecToPoly_def]
  exact Finset.sum_eq_zero fun p₁ _ ↦ by simp [Matrix.col_apply, localEdgeGenMatrix_apply, hS]

/-- The global generator matrix `∑_{|e| = 2} w_e L_e^(ϑ)` on `BoundedIdx V`. -/
noncomputable def globalGenMatrix [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    Matrix (BoundedIdx V) (BoundedIdx V) ℝ := by
  classical exact ∑ e ∈ (Finset.univ : Finset V).powersetCard 2,
    edgeSetWeight w e • localEdgeGenMatrix e ϑ

theorem globalGenMatrix_def [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    globalGenMatrix w ϑ = by
      classical exact ∑ e ∈ (Finset.univ : Finset V).powersetCard 2,
        edgeSetWeight w e • localEdgeGenMatrix e ϑ := rfl

private lemma globalGenMatrix_apply [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) (p₁ p₂ : BoundedIdx V) :
    globalGenMatrix w ϑ p₁ p₂ = ∑ e ∈ (Finset.univ : Finset V).powersetCard 2,
      edgeSetWeight w e * localEdgeGenMatrix e ϑ p₁ p₂ := by
  classical rw [globalGenMatrix_def, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun e _ ↦ by simp [Matrix.smul_apply]

/-- The global generator `L^(ϑ)` acting on `MvPolynomial (Option V) ℝ`. -/
noncomputable def globalGenPoly [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    MvPolynomial (Option V) ℝ →ₗ[ℝ] MvPolynomial (Option V) ℝ :=
  boundedVecToPoly ∘ₗ Matrix.mulVecLin (globalGenMatrix w ϑ) ∘ₗ polyToBoundedVec

theorem globalGenPoly_def [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    globalGenPoly w ϑ =
      boundedVecToPoly ∘ₗ Matrix.mulVecLin (globalGenMatrix w ϑ) ∘ₗ polyToBoundedVec := rfl

/-- Decomposition of `globalGenPoly w ϑ` as the weighted sum of `localEdgeGenPoly e ϑ`. -/
theorem globalGenPoly_eq_sum [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    globalGenPoly w ϑ = ∑ e ∈ (Finset.univ : Finset V).powersetCard 2,
      edgeSetWeight w e • localEdgeGenPoly e ϑ := by
  classical
  refine LinearMap.ext fun f ↦ ?_
  simp only [globalGenPoly_def, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Matrix.mulVecLin_apply, localEdgeGenPoly_def]
  have hmul : globalGenMatrix w ϑ *ᵥ polyToBoundedVec f =
      ∑ e ∈ (Finset.univ : Finset V).powersetCard 2,
        edgeSetWeight w e • (localEdgeGenMatrix e ϑ *ᵥ polyToBoundedVec f) := by
    ext p; simp only [Matrix.mulVec, dotProduct, globalGenMatrix_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, map_sum]; exact Finset.sum_congr rfl fun e _ ↦ by rw [map_smul]

/-- Homogeneous level-`k` slice embedding `(TokenConfig V k → ℝ) →ₗ[ℝ] (BoundedIdx V → ℝ)`. -/
def levelToBoundedVec [Fintype V] {k : ℕ} (_hk : k ≤ Fintype.card V) :
    (TokenConfig V k → ℝ) →ₗ[ℝ] (BoundedIdx V → ℝ) where
  toFun c p :=
    if h : p.1 = ⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ ∧ p.2.card = k then
      c ⟨p.2, h.2⟩
    else 0
  map_add' c₁ c₂ := by
    ext p
    by_cases hp : p.1 = ⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ ∧ p.2.card = k <;>
      simp [hp]
  map_smul' r c := by
    ext p
    by_cases hp : p.1 = ⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ ∧ p.2.card = k <;>
      simp [hp]

theorem levelToBoundedVec_def [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V)
    (c : TokenConfig V k → ℝ) (p : BoundedIdx V) :
    levelToBoundedVec hk c p =
      if h : p.1 = ⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ ∧ p.2.card = k then
        c ⟨p.2, h.2⟩
      else 0 := rfl

@[simp, grind =]
theorem levelToBoundedVec_apply_slice [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V)
    (c : TokenConfig V k → ℝ) (S : TokenConfig V k) :
    levelToBoundedVec hk c (⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, S.1) =
      c S := by rw [levelToBoundedVec_def]; simp [S.2]

/-- Outside the level-`k` slice (`q ≠ n - k` or `|S| ≠ k`), `levelToBoundedVec hk c (q, S) = 0`. -/
theorem levelToBoundedVec_apply_of_ne [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V)
    (c : TokenConfig V k → ℝ) {p : BoundedIdx V}
    (hp : p.1 ≠ ⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ ∨ p.2.card ≠ k) :
    levelToBoundedVec hk c p = 0 := by
  rw [levelToBoundedVec_def]; split_ifs with h
  · exfalso; rcases hp with h1 | h2 <;> [exact h1 h.1; exact h2 h.2]
  · rfl

/-- `levelToBoundedVec hk` is injective. -/
theorem injective_levelToBoundedVec [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V) :
    Function.Injective (levelToBoundedVec (V := V) hk) := by
  intro c₁ c₂ h; ext S
  simpa using congrFun h (⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, S.1)

private lemma globalGenMatrix_slice_entry [Fintype V] (w : V → V → ℝ) {k : ℕ}
    (ϑ : ℝ) (q₀ : Fin (Fintype.card V + 1)) (S' T : TokenConfig V k) :
    globalGenMatrix w ϑ (q₀, S'.1) (q₀, T.1) =
      (ϑ • tokenDegMatrix w k) S' T + tokenAdjMatrix w k S' T := by
  classical
  rw [globalGenMatrix_apply]
  have hterm : ∀ e ∈ (Finset.univ : Finset V).powersetCard 2,
      edgeSetWeight w e * localEdgeGenMatrix e ϑ (q₀, S'.1) (q₀, T.1) =
        (if (T.1 ∩ e).card = 1 ∧ S'.1 = T.1 then ϑ * edgeSetWeight w e else 0) +
        (if (T.1 ∩ e).card = 1 ∧ S'.1 = symmDiff T.1 e then edgeSetWeight w e else 0) := by
    intro e he; have he2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
    rw [localEdgeGenMatrix_apply]
    by_cases hinter : (T.1 ∩ e).card = 1
    · simp only [he2, hinter, true_and, ite_true]; split_ifs <;> ring
    · simp [hinter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]; congr 1
  · by_cases hST : S' = T
    · subst hST; simp only [Matrix.smul_apply, smul_eq_mul, tokenDegMatrix_apply_diag,
        tokenDeg_apply, Finset.mul_sum, eq_self, and_true]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    · have hST_val : S'.1 ≠ T.1 := fun h ↦ hST (Subtype.ext h)
      simp only [Matrix.smul_apply, smul_eq_mul, tokenDegMatrix_apply_ne w k hST, mul_zero]
      exact Finset.sum_eq_zero fun e _ ↦ by simp [hST_val]
  · by_cases hcard2 : (symmDiff S'.1 T.1).card = 2
    · rw [Finset.sum_eq_single (symmDiff S'.1 T.1)]
      · have hsymm : S'.1 = symmDiff T.1 (symmDiff S'.1 T.1) := by
          rw [symmDiff_comm S'.1 T.1, symmDiff_symmDiff_cancel_left]
        have hinter := inter_card_eq_one_of_symmDiff_eq (T.2.trans S'.2.symm) hcard2 hsymm
        have hL : (if (T.1 ∩ symmDiff S'.1 T.1).card = 1 ∧
              S'.1 = symmDiff T.1 (symmDiff S'.1 T.1)
            then edgeSetWeight w (symmDiff S'.1 T.1) else 0) =
            edgeSetWeight w (symmDiff S'.1 T.1) := by
          split_ifs with h
          · rfl
          · exact absurd ⟨hinter, hsymm⟩ h
        have hR : (if (symmDiff S'.1 T.1).card = 2 then edgeSetWeight w (symmDiff S'.1 T.1)
            else 0) = edgeSetWeight w (symmDiff S'.1 T.1) := by split_ifs; rfl
        rw [tokenAdjMatrix_apply, hL, hR]
      · intro e _ hne; split_ifs with hcond
        · exfalso; apply hne; rw [hcond.2, symmDiff_comm T.1 e, symmDiff_symmDiff_cancel_right]
        · rfl
      · intro h; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard2⟩) h
    · rw [tokenAdjMatrix_apply]; simp only [hcard2, ite_false]
      refine Finset.sum_eq_zero fun e he ↦ ?_; split_ifs with hcond
      · exfalso; apply hcard2
        rw [hcond.2, symmDiff_comm T.1 e, symmDiff_symmDiff_cancel_right]
        exact (Finset.mem_powersetCard.mp he).2
      · rfl

/-- **Slice identification (`eq:slice-identification`)**: restricting `globalGenMatrix w ϑ` to the
level-`k` slice equals `tokenHamiltonian w k ϑ`. -/
theorem globalGenMatrix_mulVec_levelToBoundedVec [Fintype V] (w : V → V → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card V) (ϑ : ℝ) (c : TokenConfig V k → ℝ) :
    globalGenMatrix w ϑ *ᵥ levelToBoundedVec hk c =
      levelToBoundedVec hk (tokenHamiltonian w k ϑ *ᵥ c) := by
  classical
  set q₀ : Fin (Fintype.card V + 1) :=
    ⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  ext ⟨q, S⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single q₀]
  · have hsum_T : (∑ T : Finset V,
        globalGenMatrix w ϑ (q, S) (q₀, T) * levelToBoundedVec hk c (q₀, T)) =
        ∑ T : TokenConfig V k, globalGenMatrix w ϑ (q, S) (q₀, T.1) * c T := by
      have hfilt : (∑ T : Finset V,
          globalGenMatrix w ϑ (q, S) (q₀, T) * levelToBoundedVec hk c (q₀, T)) =
          ∑ T ∈ Finset.univ.filter (fun T : Finset V ↦ T.card = k),
            globalGenMatrix w ϑ (q, S) (q₀, T) * levelToBoundedVec hk c (q₀, T) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T _ ↦ ?_
        by_cases hT : T.card = k
        · simp [hT]
        · have hne : (q₀, T).2.card ≠ k := hT
          simp [hT, levelToBoundedVec_apply_of_ne hk c (Or.inr hne)]
      rw [hfilt]
      exact (Finset.sum_bij (fun T _ ↦ T.1)
        (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun T hT ↦ ⟨⟨T, (Finset.mem_filter.mp hT).2⟩, Finset.mem_univ _, rfl⟩)
        fun T _ ↦ by rw [levelToBoundedVec_apply_slice hk c T]).symm
    rw [hsum_T]
    by_cases hq : q = q₀
    · subst hq; by_cases hSk : S.card = k
      · let S' : TokenConfig V k := ⟨S, hSk⟩
        rw [show (q₀, S) = (q₀, S'.1) from rfl, levelToBoundedVec_apply_slice hk _ S']
        simp_rw [globalGenMatrix_slice_entry w ϑ q₀ S', add_mul, Finset.sum_add_distrib]
        rw [tokenHamiltonian_def, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct,
          Matrix.mulVec, dotProduct, add_comm]
      · rw [levelToBoundedVec_apply_of_ne hk _ (Or.inr hSk)]
        refine Finset.sum_eq_zero fun T _ ↦ mul_eq_zero_of_left ?_ _
        rw [globalGenMatrix_apply]; refine Finset.sum_eq_zero fun e he ↦ mul_eq_zero_of_right _ ?_
        have he2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
        rw [localEdgeGenMatrix_apply]
        by_cases hc : e.card = 2 ∧ (T.1 ∩ e).card = 1
        · simp only [hc, true_and, ite_true]
          by_cases h1 : S = T.1
          · subst h1; exact absurd T.2 hSk
          · by_cases h2 : S = symmDiff T.1 e
            · rw [h2, card_symmDiff_eq_of_inter_one he2 hc.2, T.2] at hSk
              exact absurd rfl hSk
            · simp [h1, h2]
        · simp [hc]
    · rw [levelToBoundedVec_apply_of_ne hk _ (Or.inl hq)]
      refine Finset.sum_eq_zero fun T _ ↦ mul_eq_zero_of_left ?_ _
      rw [globalGenMatrix_apply]
      exact Finset.sum_eq_zero fun e _ ↦ by rw [localEdgeGenMatrix_apply]; simp [hq]
  · intro q₁ _ hq₁; refine Finset.sum_eq_zero fun T _ ↦ ?_
    rw [levelToBoundedVec_apply_of_ne hk c (Or.inl hq₁), mul_zero]
  · intro hqm; exact absurd (Finset.mem_univ q₀) hqm

/-- Power-slice identification: `(globalGenMatrix w ϑ ^ m) *ᵥ levelToBoundedVec hk c` equals
`levelToBoundedVec hk ((tokenHamiltonian w k ϑ ^ m) *ᵥ c)`. -/
theorem pow_globalGenMatrix_mulVec_levelToBoundedVec [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    {k : ℕ} (hk : k ≤ Fintype.card V) (ϑ : ℝ) (m : ℕ) (c : TokenConfig V k → ℝ) :
    (globalGenMatrix w ϑ ^ m) *ᵥ levelToBoundedVec hk c =
      levelToBoundedVec hk ((tokenHamiltonian w k ϑ ^ m) *ᵥ c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih,
      globalGenMatrix_mulVec_levelToBoundedVec w hk ϑ]

/-- **Semigroup slice identification (`eq:slice-semigroup`)**:
`exp(t • globalGenMatrix w ϑ) *ᵥ levelToBoundedVec hk c` equals
`levelToBoundedVec hk (exp(t • tokenHamiltonian w k ϑ) *ᵥ c)`. -/
theorem exp_globalGenMatrix_mulVec_levelToBoundedVec [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    {k : ℕ} (hk : k ≤ Fintype.card V) (ϑ t : ℝ) (c : TokenConfig V k → ℝ) :
    NormedSpace.exp (t • globalGenMatrix w ϑ) *ᵥ levelToBoundedVec hk c =
      levelToBoundedVec hk (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ c) := by
  set G := t • globalGenMatrix w ϑ; set H := t • tokenHamiltonian w k ϑ
  have hpow : ∀ m : ℕ, (G ^ m) *ᵥ levelToBoundedVec hk c =
      levelToBoundedVec hk ((H ^ m) *ᵥ c) := fun m ↦ by
    simp only [G, H, smul_pow, Matrix.smul_mulVec]
    rw [pow_globalGenMatrix_mulVec_levelToBoundedVec w hk ϑ m c, map_smul]
  ext p
  have hsG := hasSum_exp_mulVec G (levelToBoundedVec hk c) p
  simp_rw [hpow] at hsG
  by_cases hp : p.1 = ⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ ∧ p.2.card = k
  · let S : TokenConfig V k := ⟨p.2, hp.2⟩
    have hp_eq : p = (⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, S.1) :=
      Prod.ext hp.1 rfl
    have heval : ∀ v : TokenConfig V k → ℝ, levelToBoundedVec hk v p = v S := fun v ↦ by
      conv_lhs => rw [hp_eq]
      exact levelToBoundedVec_apply_slice hk v S
    simp_rw [heval] at hsG ⊢
    exact hsG.unique (hasSum_exp_mulVec H c S)
  · have heval : ∀ v : TokenConfig V k → ℝ, levelToBoundedVec hk v p = 0 :=
      fun v ↦ levelToBoundedVec_apply_of_ne hk v (not_and_or.mp hp)
    simp_rw [heval, smul_zero] at hsG ⊢
    exact hsG.unique hasSum_zero

end LocalAndGlobalGenerators

end Papers.arxiv_2609_25037
