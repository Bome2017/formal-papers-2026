module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Huang and Jose Israel Rodriguez, "Euclidean Distance Degrees in Macaulay2",
arXiv:2607.13277 (v1), https://arxiv.org/abs/2607.13277. Original paper copyright (c) 2026
William Huang and Jose Israel Rodriguez, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2607_13277.Defs

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Saturation Nullstellensatz, Critical Ideal Minors Theorem, and ED Degree Invariants

This module establishes the minors characterization of nonsingular Euclidean distance (ED)
critical points, the zero-locus theorem for the weighted critical ideal, and the weighted, unit,
and generic ED degree invariants from Huang and Rodriguez (2026), Section 2 and Subsection 2.1
(`arXiv:2607.13277v1`).

## Main declarations

- `Papers.arxiv_2607_13277.zeroLocus_idealSaturation`,
  `Papers.arxiv_2607_13277.idealDegree`,
  `Papers.arxiv_2607_13277.quotientEquivPiZeroLocus`,
  `Papers.arxiv_2607_13277.finite_and_idealDegree_eq_ncard_of_isRadical`.
- `Papers.arxiv_2607_13277.IsWeightedEDCriticalPoint`,
  `Papers.arxiv_2607_13277.weightedEDCriticalSet`,
  `Papers.arxiv_2607_13277.unitEDCriticalSet`,
  `Papers.arxiv_2607_13277.forall_zariskiTangentSubspace_eq_zero_iff_rank_augmentedJacobian_le`,
  `Papers.arxiv_2607_13277.mem_weightedEDCriticalSet_iff_augmentedJacobian_minors`,
  `Papers.arxiv_2607_13277.weightedEDCriticalSet_eq_zeroLocus_sdiff`,
  `Papers.arxiv_2607_13277.zeroLocus_weightedCriticalIdeal_eq_zariskiClosure`,
  `Papers.arxiv_2607_13277.zeroLocus_weightedCriticalIdeal_eq_of_finite`.
- `Papers.arxiv_2607_13277.HasConstantWeightedEDDegree`,
  `Papers.arxiv_2607_13277.weightedEDDegree`,
  `Papers.arxiv_2607_13277.unitEDDegree`,
  `Papers.arxiv_2607_13277.HasConstantGenericEDDegree`,
  `Papers.arxiv_2607_13277.genericEDDegree`.
- `Papers.arxiv_2607_13277.weightedEDCriticalSet_coordHyperplane`,
  `Papers.arxiv_2607_13277.hasConstantWeightedEDDegree_coordHyperplane`,
  `Papers.arxiv_2607_13277.weightedEDDegree_coordHyperplane`,
  `Papers.arxiv_2607_13277.unitEDDegree_coordHyperplane`,
  `Papers.arxiv_2607_13277.hasConstantGenericEDDegree_coordHyperplane`,
  `Papers.arxiv_2607_13277.genericEDDegree_coordHyperplane`.

## Source correspondence

Source: `main.tex` (`arXiv:2607.13277v1`).

- Section `\label{sec:background}`: `IsWeightedEDCriticalPoint`, `weightedEDCriticalSet`,
  `unitEDCriticalSet`, `HasConstantWeightedEDDegree`, `weightedEDDegree`, `unitEDDegree`,
  `HasConstantGenericEDDegree`, `genericEDDegree`.
- Subsection `\label{subsec:symbolic}`, Eq. `\label{eq:critideal}`: `zeroLocus_idealSaturation`,
  `idealDegree`, `quotientEquivPiZeroLocus`, `finite_and_idealDegree_eq_ncard_of_isRadical`,
  `mem_weightedEDCriticalSet_iff_augmentedJacobian_minors`,
  `zeroLocus_weightedCriticalIdeal_eq_zariskiClosure`,
  `zeroLocus_weightedCriticalIdeal_eq_of_finite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13277

open AlgebraicGeometry MvPolynomial

/-! ### Part 1: Saturation Nullstellensatz and zero-dimensional ideal degree -/

section SaturationNullstellensatz

/-- **Saturation Nullstellensatz**: over an algebraically closed field `K` and finite variable set
`σ`, the zero locus of the ideal saturation `I.idealSaturation J` equals the Zariski closure of
the set difference `zeroLocus K I \ zeroLocus K J`. -/
theorem zeroLocus_idealSaturation {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    (I J : Ideal (MvPolynomial σ K)) :
    zeroLocus K (I.idealSaturation J) = zariskiClosure K (zeroLocus K I \ zeroLocus K J) := by
  refine subset_antisymm ?_ ?_
  · intro x hx
    rw [mem_zariskiClosure_iff]
    intro p hp
    have hprod_rad : Ideal.span {p} * J ≤ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (k := K) (K := K) I, Ideal.mul_le]
      intro a ha b hb y hy
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, map_mul]
      by_cases hyJ : y ∈ zeroLocus K J
      · rw [hyJ b hb, mul_zero]
      · rw [hp y ⟨hy, hyJ⟩, zero_mul, zero_mul]
    obtain ⟨n, hn⟩ :=
      Ideal.exists_pow_le_of_le_radical_of_fg hprod_rad (IsNoetherian.noetherian _)
    have hp_mem : p ^ n ∈ I.idealSaturation J := by
      rw [Ideal.mem_idealSaturation_iff]
      refine ⟨n, Ideal.mem_colon_set_iff.mpr fun q hq ↦ ?_⟩
      rw [mul_pow] at hn
      exact hn (Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span rfl) n) hq)
    exact eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact hx _ hp_mem)
  · rw [zariskiClosure_le_zeroLocus_iff]
    rintro x ⟨hxI, hxJ⟩ p hp
    obtain ⟨n, hn⟩ := Ideal.mem_idealSaturation_iff.mp hp
    simp only [mem_zeroLocus_iff, not_forall, exists_prop] at hxJ
    obtain ⟨g, hgJ, hxg⟩ := hxJ
    have h0 : aeval x (p * g ^ n) = 0 :=
      hxI _ (Ideal.mem_colon_set_iff.mp hn (g ^ n) (Ideal.pow_mem_pow hgJ n))
    rw [map_mul, map_pow, mul_eq_zero] at h0
    exact h0.resolve_right (pow_ne_zero n hxg)

end SaturationNullstellensatz

section IdealDegree

/-- The degree of an ideal `I ≤ MvPolynomial σ K` over a field `K`, defined as the `K`-vector
space dimension `Module.finrank K (MvPolynomial σ K ⧸ I)`. -/
noncomputable def idealDegree {K σ : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) : ℕ :=
  Module.finrank K (MvPolynomial σ K ⧸ I)

/-- Definitional expansion of `idealDegree`. -/
theorem idealDegree_def {K σ : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) :
    idealDegree I = Module.finrank K (MvPolynomial σ K ⧸ I) := rfl

/-- Over an algebraically closed field `K` and finite variable set `σ`, if `I` is a radical ideal
with finite zero locus `zeroLocus K I`, then evaluation induces a `K`-algebra isomorphism
`(MvPolynomial σ K ⧸ I) ≃ₐ[K] (zeroLocus K I → K)` via Lagrange indicator interpolation. -/
noncomputable def quotientEquivPiZeroLocus {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hrad : I.IsRadical) (hfin : (zeroLocus K I).Finite) :
    (MvPolynomial σ K ⧸ I) ≃ₐ[K] (zeroLocus K I → K) := by
  classical
  let ev : MvPolynomial σ K →ₐ[K] (zeroLocus K I → K) :=
    { toFun := fun p x ↦ eval x.1 p
      map_one' := funext fun _ ↦ map_one _
      map_mul' := fun _ _ ↦ funext fun _ ↦ map_mul _ _ _
      map_zero' := funext fun _ ↦ map_zero _
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      commutes' := fun _ ↦ funext fun _ ↦ eval_C _ }
  have hle : I ≤ RingHom.ker ev.toRingHom := fun p hp ↦ by
    change ev p = 0; ext x
    simpa [ev, aeval_eq_eval] using le_vanishingIdeal_zeroLocus I hp x.1 x.2
  let φ : (MvPolynomial σ K ⧸ I) →ₐ[K] (zeroLocus K I → K) := Ideal.Quotient.liftₐ I ev hle
  have hinj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hp0 : ∀ y : zeroLocus K I, eval y.1 p = 0 := fun y ↦ congr_fun hq y
    have hp_van : p ∈ vanishingIdeal K (zeroLocus K I) := fun x hx ↦ by
      simpa [aeval_eq_eval] using hp0 ⟨x, hx⟩
    rw [vanishingIdeal_zeroLocus_eq_radical, hrad.radical] at hp_van
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hp_van)
  have hsurj : Function.Surjective φ := by
    intro g
    have : Fintype (zeroLocus K I) := hfin.fintype
    let factor (a b : zeroLocus K I) : MvPolynomial σ K :=
      if h : a = b then 1
      else
        let i : σ := Classical.choose (Function.ne_iff.mp (Subtype.coe_ne_coe.mpr h))
        C ((a.1 i - b.1 i)⁻¹) * (X i - C (b.1 i))
    have hfactor_self (a b : zeroLocus K I) : eval a.1 (factor a b) = 1 := by
      by_cases h : a = b
      · simp [factor, h]
      · simp only [factor, h, ↓reduceDIte, map_mul, eval_C, map_sub, eval_X]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr
          (Classical.choose_spec (Function.ne_iff.mp (Subtype.coe_ne_coe.mpr h))))
    have hfactor_other {a b : zeroLocus K I} (h : a ≠ b) : eval b.1 (factor a b) = 0 := by
      simp [factor, h]
    let ind (a : zeroLocus K I) : MvPolynomial σ K := ∏ b : zeroLocus K I, factor a b
    have hind_self (a : zeroLocus K I) : eval a.1 (ind a) = 1 := by
      simp [ind, map_prod, hfactor_self]
    have hind_other {a b : zeroLocus K I} (h : a ≠ b) : eval b.1 (ind a) = 0 := by
      simp only [ind, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ b) (hfactor_other h)
    let P : MvPolynomial σ K := ∑ a : zeroLocus K I, C (g a) * ind a
    refine ⟨Ideal.Quotient.mk I P, funext fun b ↦ ?_⟩
    change eval b.1 P = g b
    simp only [P, map_sum, map_mul, eval_C]
    rw [Finset.sum_eq_single b]
    · rw [hind_self, mul_one]
    · intro a _ hab; rw [hind_other hab, mul_zero]
    · exact fun hb ↦ (hb (Finset.mem_univ b)).elim
  exact AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Evaluation formula on quotient classes for `quotientEquivPiZeroLocus`. -/
@[simp, grind =]
theorem quotientEquivPiZeroLocus_mk {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hrad : I.IsRadical) (hfin : (zeroLocus K I).Finite)
    (p : MvPolynomial σ K) (x : zeroLocus K I) :
    quotientEquivPiZeroLocus hrad hfin (Ideal.Quotient.mk I p) x = eval x.1 p := rfl

/-- For a radical ideal `I ≤ MvPolynomial σ K` over an algebraically closed field `K` (`[Finite σ]`)
with finite zero locus `zeroLocus K I`, the quotient `MvPolynomial σ K ⧸ I` is finite-dimensional
over `K` and its `idealDegree I` equals `(zeroLocus K I).ncard`. -/
theorem finite_and_idealDegree_eq_ncard_of_isRadical {K σ : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] {I : Ideal (MvPolynomial σ K)} (hrad : I.IsRadical)
    (hfin : (zeroLocus K I).Finite) :
    Module.Finite K (MvPolynomial σ K ⧸ I) ∧ idealDegree I = (zeroLocus K I).ncard := by
  have : Fintype (zeroLocus K I) := hfin.fintype
  let e := quotientEquivPiZeroLocus hrad hfin
  refine ⟨Module.Finite.equiv e.toLinearEquiv.symm, ?_⟩
  rw [idealDegree_def, e.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Set.ncard_eq_toFinset_card _ hfin, Set.Finite.card_toFinset]

end IdealDegree

/-! ### Part 2: Nonsingular critical points, minors theorem, and ED degree invariants -/

section CriticalPointsAndMinors

/-- A point `x : Fin n → K` is a nonsingular critical point of the weighted squared Euclidean
distance from `u` with weights `w` on the variety cut out by `f` (relative to codimension `c`) if
`x` lies in `zeroLocus K (Ideal.span (Set.range f)) \ zeroLocus K (jacobiSingularIdeal f c)` and
the weighted distance gradient `j ↦ 2 * w j * (x j - u j)` vanishes on the Zariski tangent space
`zariskiTangentSubspace f x`. -/
def IsWeightedEDCriticalPoint {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) (u w x : Fin n → K) : Prop :=
  x ∈ zeroLocus K (Ideal.span (Set.range f)) \ zeroLocus K (jacobiSingularIdeal f c) ∧
    ∀ v ∈ zariskiTangentSubspace f x, ∑ j : Fin n, 2 * w j * (x j - u j) * v j = 0
/-- Characterization of `IsWeightedEDCriticalPoint`. -/
@[simp, grind =]
theorem isWeightedEDCriticalPoint_iff {K : Type*} {k n : ℕ} [Field K]
    {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ} {u w x : Fin n → K} :
    IsWeightedEDCriticalPoint f c u w x ↔
      x ∈ zeroLocus K (Ideal.span (Set.range f)) \ zeroLocus K (jacobiSingularIdeal f c) ∧
        ∀ v ∈ zariskiTangentSubspace f x, ∑ j : Fin n, 2 * w j * (x j - u j) * v j = 0 :=
  Iff.rfl

/-- The set of nonsingular weighted ED critical points of `f` at codimension `c` for data `u` and
weights `w`. -/
def weightedEDCriticalSet {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) (u w : Fin n → K) : Set (Fin n → K) :=
  {x | IsWeightedEDCriticalPoint f c u w x}
/-- Definitional expansion of `weightedEDCriticalSet`. -/
theorem weightedEDCriticalSet_def {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) (u w : Fin n → K) :
    weightedEDCriticalSet f c u w = {x | IsWeightedEDCriticalPoint f c u w x} := rfl
/-- Membership characterization for `weightedEDCriticalSet`. -/
@[simp, grind =]
theorem mem_weightedEDCriticalSet_iff {K : Type*} {k n : ℕ} [Field K]
    {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ} {u w x : Fin n → K} :
    x ∈ weightedEDCriticalSet f c u w ↔ IsWeightedEDCriticalPoint f c u w x := Iff.rfl
/-- The set of nonsingular unit-weight ED critical points `weightedEDCriticalSet f c u 1`. -/
def unitEDCriticalSet {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) (u : Fin n → K) : Set (Fin n → K) :=
  weightedEDCriticalSet f c u 1
/-- Definitional expansion of `unitEDCriticalSet`. -/
theorem unitEDCriticalSet_def {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) (u : Fin n → K) :
    unitEDCriticalSet f c u = weightedEDCriticalSet f c u 1 := rfl
/-- Setting unit weights `1` in `weightedEDCriticalSet` recovers `unitEDCriticalSet`. -/
@[simp]
theorem weightedEDCriticalSet_one {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) (u : Fin n → K) :
    weightedEDCriticalSet f c u 1 = unitEDCriticalSet f c u := rfl

/-- Linear-algebraic rank characterization of tangent orthogonality: over a field `K` with
`(2 : K) ≠ 0`, at any point `x` where `(TauCeti.jacobiMatrixAt f x).rank = c`, the weighted
distance gradient annihilates `zariskiTangentSubspace f x` if and only if the evaluated augmented
Jacobian `(augmentedJacobian f u w).map (eval x)` has rank at most `c`. -/
theorem forall_zariskiTangentSubspace_eq_zero_iff_rank_augmentedJacobian_le {K : Type*} {k n : ℕ}
    [Field K] (h2 : (2 : K) ≠ 0) {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ} (u w x : Fin n → K)
    (hrank : (TauCeti.jacobiMatrixAt f x).rank = c) :
    (∀ v ∈ zariskiTangentSubspace f x, ∑ j : Fin n, 2 * w j * (x j - u j) * v j = 0) ↔
      ((augmentedJacobian f u w).map (eval x)).rank ≤ c := by
  let J : Matrix (Fin k) (Fin n) K := TauCeti.jacobiMatrixAt f x
  let A : Matrix (Fin (k + 1)) (Fin n) K := (augmentedJacobian f u w).map (eval x)
  let g : Fin n → K := fun j ↦ w j * (x j - u j)
  have hrow0 : A 0 = g := map_eval_augmentedJacobian_zero f u w x
  have hrow_succ : ∀ i : Fin k, A i.succ = J i := fun i ↦ by
    ext j; simp [A, J, TauCeti.jacobiMatrixAt_apply]
  have hker_iff : ∀ v : Fin n → K,
      v ∈ LinearMap.ker A.mulVecLin ↔ v ∈ LinearMap.ker J.mulVecLin ∧ g ⬝ᵥ v = 0 := by
    intro v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply,
      Matrix.mulVec, Fin.forall_fin_succ]
    exact ⟨fun ⟨h0, hs⟩ ↦ ⟨fun i ↦ by simpa [hrow_succ i] using hs i, by simpa [hrow0] using h0⟩,
      fun ⟨hs, h0⟩ ↦ ⟨by simpa [hrow0] using h0, fun i ↦ by simpa [hrow_succ i] using hs i⟩⟩
  have hker_le : LinearMap.ker A.mulVecLin ≤ LinearMap.ker J.mulVecLin := fun v hv ↦
    ((hker_iff v).mp hv).1
  have hdimA : A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = n := by
    rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]
  have hdimJ : J.rank + Module.finrank K (LinearMap.ker J.mulVecLin) = n := by
    rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]
  have htan : (∀ v ∈ zariskiTangentSubspace f x, ∑ j : Fin n, 2 * w j * (x j - u j) * v j = 0) ↔
      ∀ v ∈ LinearMap.ker J.mulVecLin, g ⬝ᵥ v = 0 := by
    refine forall₂_congr fun v _ ↦ ?_
    have hsum : ∑ j : Fin n, 2 * w j * (x j - u j) * v j = 2 * (g ⬝ᵥ v) := by
      simp only [g, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, mul_eq_zero, or_iff_right h2]
  rw [htan, ← hrank]
  change (∀ v ∈ LinearMap.ker J.mulVecLin, g ⬝ᵥ v = 0) ↔ A.rank ≤ J.rank
  refine ⟨fun hall ↦ ?_, fun hle v hv ↦ ?_⟩
  · have hker_eq : LinearMap.ker A.mulVecLin = LinearMap.ker J.mulVecLin := by
      ext v; rw [hker_iff]; exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, hall v hv⟩⟩
    rw [hker_eq] at hdimA; omega
  · have hfin_le :
        Module.finrank K (LinearMap.ker J.mulVecLin) ≤
          Module.finrank K (LinearMap.ker A.mulVecLin) := by omega
    have hker_eq : LinearMap.ker A.mulVecLin = LinearMap.ker J.mulVecLin :=
      Submodule.eq_of_le_of_finrank_le hker_le hfin_le
    exact ((hker_iff v).mp (hker_eq ▸ hv)).2

/-- **Minors characterization of weighted ED critical points**: over a field `K` with `(2 : K) ≠ 0`,
if `(TauCeti.jacobiMatrixAt f x).rank ≤ c` on `zeroLocus K (Ideal.span (Set.range f))`, then
`x ∈ weightedEDCriticalSet f c u w` if and only if `x` lies in the difference of zero loci of
`Ideal.span (Set.range f)` joined with the `(c + 1)`-minors of `augmentedJacobian f u w` and
`jacobiSingularIdeal f c`. -/
theorem mem_weightedEDCriticalSet_iff_augmentedJacobian_minors {K : Type*} {k n : ℕ} [Field K]
    (h2 : (2 : K) ≠ 0) {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ}
    (hrank : ∀ x ∈ zeroLocus K (Ideal.span (Set.range f)), (TauCeti.jacobiMatrixAt f x).rank ≤ c)
    (u w x : Fin n → K) :
    x ∈ weightedEDCriticalSet f c u w ↔
      x ∈ zeroLocus K
          (Ideal.span (Set.range f) ⊔
            (LinearMap.range (augmentedJacobian f u w).mulVecLin).minorsIdeal (c + 1)) \
        zeroLocus K (jacobiSingularIdeal f c) := by
  simp only [mem_weightedEDCriticalSet_iff, isWeightedEDCriticalPoint_iff, Set.mem_sdiff,
    zeroLocus_sup, Set.mem_inter_iff]
  have hsdiff := mem_zeroLocus_sdiff_jacobiSingularIdeal_iff_of_rank_le hrank (x := x)
  rw [Set.mem_sdiff] at hsdiff
  constructor
  · rintro ⟨hmem, htan⟩
    obtain ⟨hx0, hrank_eq⟩ := hsdiff.mp hmem
    have hmin : x ∈ zeroLocus K
        ((LinearMap.range (augmentedJacobian f u w).mulVecLin).minorsIdeal (c + 1)) := by
      rw [mem_zeroLocus_minorsIdeal_range_iff_rank_lt, Nat.lt_succ_iff]
      exact (forall_zariskiTangentSubspace_eq_zero_iff_rank_augmentedJacobian_le
        h2 u w x hrank_eq).mp htan
    exact ⟨⟨hx0, hmin⟩, hmem.2⟩
  · rintro ⟨⟨hx0, hmin⟩, hnsing⟩
    have hmem : x ∈ zeroLocus K (Ideal.span (Set.range f)) ∧
        x ∉ zeroLocus K (jacobiSingularIdeal f c) := ⟨hx0, hnsing⟩
    obtain ⟨_, hrank_eq⟩ := hsdiff.mp hmem
    rw [mem_zeroLocus_minorsIdeal_range_iff_rank_lt, Nat.lt_succ_iff] at hmin
    exact ⟨hmem, (forall_zariskiTangentSubspace_eq_zero_iff_rank_augmentedJacobian_le
      h2 u w x hrank_eq).mpr hmin⟩

/-- Set-level minors characterization of `weightedEDCriticalSet f c u w`. -/
theorem weightedEDCriticalSet_eq_zeroLocus_sdiff {K : Type*} {k n : ℕ} [Field K]
    (h2 : (2 : K) ≠ 0) {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ}
    (hrank : ∀ x ∈ zeroLocus K (Ideal.span (Set.range f)), (TauCeti.jacobiMatrixAt f x).rank ≤ c)
    (u w : Fin n → K) :
    weightedEDCriticalSet f c u w =
      zeroLocus K
          (Ideal.span (Set.range f) ⊔
            (LinearMap.range (augmentedJacobian f u w).mulVecLin).minorsIdeal (c + 1)) \
        zeroLocus K (jacobiSingularIdeal f c) :=
  Set.ext fun x ↦ mem_weightedEDCriticalSet_iff_augmentedJacobian_minors h2 hrank u w x

/-- Over an algebraically closed field `K` with `(2 : K) ≠ 0`, when
`(TauCeti.jacobiMatrixAt f x).rank ≤ c` on `zeroLocus K (Ideal.span (Set.range f))`, the zero
locus of `weightedCriticalIdeal f c u w` equals the Zariski closure of
`weightedEDCriticalSet f c u w`. -/
theorem zeroLocus_weightedCriticalIdeal_eq_zariskiClosure {K : Type*} {k n : ℕ} [Field K]
    [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ}
    (hrank : ∀ x ∈ zeroLocus K (Ideal.span (Set.range f)), (TauCeti.jacobiMatrixAt f x).rank ≤ c)
    (u w : Fin n → K) :
    zeroLocus K (weightedCriticalIdeal f c u w) =
      zariskiClosure K (weightedEDCriticalSet f c u w) := by
  rw [weightedCriticalIdeal_def, zeroLocus_idealSaturation,
    weightedEDCriticalSet_eq_zeroLocus_sdiff h2 hrank u w]

/-- Over an algebraically closed field `K` with `(2 : K) ≠ 0`, if `weightedEDCriticalSet f c u w`
is finite and `(TauCeti.jacobiMatrixAt f x).rank ≤ c` on
`zeroLocus K (Ideal.span (Set.range f))`, then `zeroLocus K (weightedCriticalIdeal f c u w)` equals
`weightedEDCriticalSet f c u w` exactly. -/
theorem zeroLocus_weightedCriticalIdeal_eq_of_finite {K : Type*} {k n : ℕ} [Field K]
    [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ}
    (hrank : ∀ x ∈ zeroLocus K (Ideal.span (Set.range f)), (TauCeti.jacobiMatrixAt f x).rank ≤ c)
    {u w : Fin n → K} (hfin : (weightedEDCriticalSet f c u w).Finite) :
    zeroLocus K (weightedCriticalIdeal f c u w) = weightedEDCriticalSet f c u w := by
  rw [zeroLocus_weightedCriticalIdeal_eq_zariskiClosure h2 hrank u w,
    ← isClosed_affineZariski_iff_zariskiClosure]
  exact @Set.Finite.isClosed _ (affineZariskiTopology K (Fin n)) t1Space_affineZariski _ hfin

end CriticalPointsAndMinors

section EDDegreeInvariants

private theorem exists_eval_ne_zero_of_ne_zero {K : Type*} {n : ℕ} [Field K] [Infinite K]
    {P : MvPolynomial (Fin n) K} (hP : P ≠ 0) : ∃ u : Fin n → K, eval u P ≠ 0 := by
  by_contra hall; push Not at hall
  have hmem : P ∈ vanishingIdeal K (Set.univ : Set (Fin n → K)) := fun u _ ↦ by
    simpa [aeval_eq_eval] using hall u
  rw [vanishingIdeal_univ, Ideal.mem_bot] at hmem
  exact hP hmem

/-- `HasConstantWeightedEDDegree f c w d` holds when there exists a nonzero polynomial
`Δ : MvPolynomial (Fin n) K` outside whose zero locus the weighted critical locus
`weightedEDCriticalSet f c u w` is finite of constant cardinality `d`. -/
def HasConstantWeightedEDDegree {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) (w : Fin n → K) (d : ℕ) : Prop :=
  ∃ Δ : MvPolynomial (Fin n) K, Δ ≠ 0 ∧
    ∀ u : Fin n → K, eval u Δ ≠ 0 →
      (weightedEDCriticalSet f c u w).Finite ∧ (weightedEDCriticalSet f c u w).ncard = d
/-- Characterization of `HasConstantWeightedEDDegree`. -/
theorem hasConstantWeightedEDDegree_iff {K : Type*} {k n : ℕ} [Field K]
    {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ} {w : Fin n → K} {d : ℕ} :
    HasConstantWeightedEDDegree f c w d ↔
      ∃ Δ : MvPolynomial (Fin n) K, Δ ≠ 0 ∧
        ∀ u : Fin n → K, eval u Δ ≠ 0 →
          (weightedEDCriticalSet f c u w).Finite ∧ (weightedEDCriticalSet f c u w).ncard = d :=
  Iff.rfl
/-- Over an infinite field `K`, the constant weighted ED degree `d` in
`HasConstantWeightedEDDegree f c w d` is unique. -/
theorem HasConstantWeightedEDDegree.unique {K : Type*} {k n : ℕ} [Field K] [Infinite K]
    {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ} {w : Fin n → K} {d₁ d₂ : ℕ}
    (h₁ : HasConstantWeightedEDDegree f c w d₁) (h₂ : HasConstantWeightedEDDegree f c w d₂) :
    d₁ = d₂ := by
  obtain ⟨Δ₁, hΔ₁, hcard₁⟩ := h₁
  obtain ⟨Δ₂, hΔ₂, hcard₂⟩ := h₂
  obtain ⟨u, hu⟩ := exists_eval_ne_zero_of_ne_zero (mul_ne_zero hΔ₁ hΔ₂)
  rw [map_mul, mul_ne_zero_iff] at hu
  exact (hcard₁ u hu.1).2.symm.trans (hcard₂ u hu.2).2

/-- The weighted Euclidean distance degree of `f` at codimension `c` with respect to weights `w`:
the unique generic-data critical-point count when `∃ d, HasConstantWeightedEDDegree f c w d`, and
`0` otherwise. -/
noncomputable def weightedEDDegree {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) (w : Fin n → K) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, HasConstantWeightedEDDegree f c w d then h.choose else 0
/-- Definitional expansion of `weightedEDDegree`. -/
theorem weightedEDDegree_def {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) (w : Fin n → K) :
    weightedEDDegree f c w = by
      classical
      exact if h : ∃ d : ℕ, HasConstantWeightedEDDegree f c w d then h.choose else 0 := rfl
/-- Over an infinite field `K`, if `HasConstantWeightedEDDegree f c w d` holds, then
`weightedEDDegree f c w = d`. -/
theorem HasConstantWeightedEDDegree.weightedEDDegree_eq {K : Type*} {k n : ℕ} [Field K]
    [Infinite K] {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ} {w : Fin n → K} {d : ℕ}
    (h : HasConstantWeightedEDDegree f c w d) : weightedEDDegree f c w = d := by
  classical
  rw [weightedEDDegree_def]
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact (hex ⟨d, h⟩).elim

/-- The unit Euclidean distance degree `weightedEDDegree f c 1`. -/
noncomputable def unitEDDegree {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) : ℕ := weightedEDDegree f c 1
/-- Definitional expansion of `unitEDDegree`. -/
theorem unitEDDegree_def {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) : unitEDDegree f c = weightedEDDegree f c 1 := rfl
/-- Setting unit weights `1` in `weightedEDDegree` recovers `unitEDDegree`. -/
@[simp]
theorem weightedEDDegree_one {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) : weightedEDDegree f c 1 = unitEDDegree f c := rfl
/-- Over an infinite field `K`, if `HasConstantWeightedEDDegree f c 1 d` holds, then
`unitEDDegree f c = d`. -/
theorem HasConstantWeightedEDDegree.unitEDDegree_eq {K : Type*} {k n : ℕ} [Field K] [Infinite K]
    {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ} {d : ℕ}
    (h : HasConstantWeightedEDDegree f c 1 d) : unitEDDegree f c = d := by
  rw [unitEDDegree_def, h.weightedEDDegree_eq]

/-- `HasConstantGenericEDDegree f c d` holds when there exists a nonzero polynomial
`Ω : MvPolynomial (Fin n) K` outside whose zero locus every weight vector `w` satisfies
`HasConstantWeightedEDDegree f c w d`. -/
def HasConstantGenericEDDegree {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) (d : ℕ) : Prop :=
  ∃ Ω : MvPolynomial (Fin n) K, Ω ≠ 0 ∧
    ∀ w : Fin n → K, eval w Ω ≠ 0 → HasConstantWeightedEDDegree f c w d
/-- Characterization of `HasConstantGenericEDDegree`. -/
theorem hasConstantGenericEDDegree_iff {K : Type*} {k n : ℕ} [Field K]
    {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ} {d : ℕ} :
    HasConstantGenericEDDegree f c d ↔
      ∃ Ω : MvPolynomial (Fin n) K, Ω ≠ 0 ∧
        ∀ w : Fin n → K, eval w Ω ≠ 0 → HasConstantWeightedEDDegree f c w d :=
  Iff.rfl
/-- Over an infinite field `K`, the generic ED degree `d` in
`HasConstantGenericEDDegree f c d` is unique. -/
theorem HasConstantGenericEDDegree.unique {K : Type*} {k n : ℕ} [Field K] [Infinite K]
    {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ} {d₁ d₂ : ℕ}
    (h₁ : HasConstantGenericEDDegree f c d₁) (h₂ : HasConstantGenericEDDegree f c d₂) :
    d₁ = d₂ := by
  obtain ⟨Ω₁, hΩ₁, hw₁⟩ := h₁
  obtain ⟨Ω₂, hΩ₂, hw₂⟩ := h₂
  obtain ⟨w, hw⟩ := exists_eval_ne_zero_of_ne_zero (mul_ne_zero hΩ₁ hΩ₂)
  rw [map_mul, mul_ne_zero_iff] at hw
  exact (hw₁ w hw.1).unique (hw₂ w hw.2)

/-- The generic Euclidean distance degree of `f` at codimension `c`: the unique generic-weight ED
degree when `∃ d, HasConstantGenericEDDegree f c d`, and `0` otherwise. -/
noncomputable def genericEDDegree {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, HasConstantGenericEDDegree f c d then h.choose else 0
/-- Definitional expansion of `genericEDDegree`. -/
theorem genericEDDegree_def {K : Type*} {k n : ℕ} [Field K]
    (f : Fin k → MvPolynomial (Fin n) K) (c : ℕ) :
    genericEDDegree f c = by
      classical
      exact if h : ∃ d : ℕ, HasConstantGenericEDDegree f c d then h.choose else 0 := rfl
/-- Over an infinite field `K`, if `HasConstantGenericEDDegree f c d` holds, then
`genericEDDegree f c = d`. -/
theorem HasConstantGenericEDDegree.genericEDDegree_eq {K : Type*} {k n : ℕ} [Field K] [Infinite K]
    {f : Fin k → MvPolynomial (Fin n) K} {c : ℕ} {d : ℕ}
    (h : HasConstantGenericEDDegree f c d) : genericEDDegree f c = d := by
  classical
  rw [genericEDDegree_def]
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact (hex ⟨d, h⟩).elim

end EDDegreeInvariants

section CoordinateHyperplaneWitness

/-- For the coordinate hyperplane `![X 0]` in `MvPolynomial (Fin (n + 1)) K` over a field `K`
with `(2 : K) ≠ 0`, whenever all weights `w j` are nonzero, the weighted ED critical set for data
`u` is the singleton `{Function.update u 0 0}`. -/
theorem weightedEDCriticalSet_coordHyperplane {K : Type*} {n : ℕ} [Field K] (h2 : (2 : K) ≠ 0)
    (u : Fin (n + 1) → K) {w : Fin (n + 1) → K} (hw : ∀ j, w j ≠ 0) :
    weightedEDCriticalSet ![X (0 : Fin (n + 1))] 1 u w = {Function.update u 0 0} := by
  classical
  let f : Fin 1 → MvPolynomial (Fin (n + 1)) K := ![X 0]
  have hjac_rank : ∀ y : Fin (n + 1) → K, (TauCeti.jacobiMatrixAt f y).rank = 1 := by
    intro y
    refine le_antisymm ?_ ?_
    · rw [← Matrix.rank_transpose]
      simpa using (TauCeti.jacobiMatrixAt f y).transpose.rank_le_card_width
    · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      refine ⟨⟨fun _ ↦ 0, Function.injective_of_subsingleton _⟩,
        ⟨fun _ ↦ 0, Function.injective_of_subsingleton _⟩, ?_⟩
      simp [f, TauCeti.jacobiMatrixAt_apply]
  have htan_iff : ∀ y v : Fin (n + 1) → K,
      v ∈ zariskiTangentSubspace f y ↔ v 0 = 0 := by
    intro y v
    rw [mem_zariskiTangentSubspace_iff, funext_iff]
    have hmul0 : (TauCeti.jacobiMatrixAt f y).mulVec v 0 = v 0 := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
      · simp [f, TauCeti.jacobiMatrixAt_apply]
      · intro j _ hj
        simp [f, TauCeti.jacobiMatrixAt_apply, pderiv_X, Ne.symm hj]
      · exact fun h0 ↦ (h0 (Finset.mem_univ 0)).elim
    exact ⟨fun hv ↦ hmul0 ▸ hv 0, fun hv0 i ↦ by fin_cases i; exact hmul0.trans hv0⟩
  ext x
  rw [mem_weightedEDCriticalSet_iff, isWeightedEDCriticalPoint_iff, Set.mem_sdiff,
    mem_zeroLocus_jacobiSingularIdeal_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx0, _⟩, hcrit⟩
    have hx_zero : x 0 = 0 := by
      simpa [f, aeval_eq_eval] using hx0 (f 0) (Ideal.subset_span ⟨0, rfl⟩)
    ext j
    by_cases hj : j = 0
    · subst hj; simp [hx_zero]
    · have hv_mem : Pi.single j (1 : K) ∈ zariskiTangentSubspace f x := by
        rw [htan_iff, Pi.single_eq_of_ne (Ne.symm hj)]
      have hsum := hcrit (Pi.single j 1) hv_mem
      rw [Finset.sum_eq_single j] at hsum
      · simp only [Pi.single_eq_same, mul_one, mul_eq_zero] at hsum
        have hdiff : x j - u j = 0 := by
          rcases hsum with (h | h) | h
          · exact (h2 h).elim
          · exact (hw j h).elim
          · exact h
        simp [Function.update, hj, sub_eq_zero.mp hdiff]
      · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
      · exact fun hj' ↦ (hj' (Finset.mem_univ j)).elim
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun v hv ↦ ?_⟩
    · rw [zeroLocus_span]; rintro _ ⟨i, rfl⟩; fin_cases i; simp
    · rintro ⟨_, hlt⟩; rw [hjac_rank] at hlt; omega
    · have hv0 : v 0 = 0 := (htan_iff _ v).mp hv
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = 0
      · subst hj; simp [hv0]
      · simp [Function.update, hj]

/-- For the coordinate hyperplane `![X 0]` in `MvPolynomial (Fin (n + 1)) K` over a field `K`
with `(2 : K) ≠ 0`, any everywhere-nonzero weight vector `w` satisfies
`HasConstantWeightedEDDegree ![X 0] 1 w 1`. -/
theorem hasConstantWeightedEDDegree_coordHyperplane {K : Type*} {n : ℕ} [Field K]
    (h2 : (2 : K) ≠ 0) {w : Fin (n + 1) → K} (hw : ∀ j, w j ≠ 0) :
    HasConstantWeightedEDDegree ![X (0 : Fin (n + 1))] 1 w 1 := by
  refine ⟨1, one_ne_zero, fun u _ ↦ ?_⟩
  rw [weightedEDCriticalSet_coordHyperplane h2 u hw]
  exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩

/-- For the coordinate hyperplane `![X 0]` in `MvPolynomial (Fin (n + 1)) K` over an infinite field
`K` with `(2 : K) ≠ 0`, `weightedEDDegree ![X 0] 1 w = 1` whenever all weights `w j` are nonzero. -/
theorem weightedEDDegree_coordHyperplane {K : Type*} {n : ℕ} [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) {w : Fin (n + 1) → K} (hw : ∀ j, w j ≠ 0) :
    weightedEDDegree ![X (0 : Fin (n + 1))] 1 w = 1 :=
  (hasConstantWeightedEDDegree_coordHyperplane h2 hw).weightedEDDegree_eq

/-- For the coordinate hyperplane `![X 0]` in `MvPolynomial (Fin (n + 1)) K` over an infinite field
`K` with `(2 : K) ≠ 0`, `unitEDDegree ![X 0] 1 = 1`. -/
theorem unitEDDegree_coordHyperplane {K : Type*} {n : ℕ} [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) :
    unitEDDegree ![(X 0 : MvPolynomial (Fin (n + 1)) K)] 1 = 1 :=
  (hasConstantWeightedEDDegree_coordHyperplane h2 fun _ ↦ one_ne_zero).unitEDDegree_eq

/-- For the coordinate hyperplane `![X 0]` in `MvPolynomial (Fin (n + 1)) K` over a field `K`
with `(2 : K) ≠ 0`, `HasConstantGenericEDDegree ![X 0] 1 1` holds via the generic-weight
discriminant `∏ j, X j`. -/
theorem hasConstantGenericEDDegree_coordHyperplane {K : Type*} {n : ℕ} [Field K]
    (h2 : (2 : K) ≠ 0) :
    HasConstantGenericEDDegree ![(X 0 : MvPolynomial (Fin (n + 1)) K)] 1 1 := by
  refine ⟨∏ j : Fin (n + 1), X j, ?_, fun w hw ↦ ?_⟩
  · rw [Finset.prod_ne_zero_iff]; exact fun j _ ↦ X_ne_zero j
  · have hwnz : ∀ j : Fin (n + 1), w j ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff] at hw
      intro j; simpa using hw j (Finset.mem_univ j)
    exact hasConstantWeightedEDDegree_coordHyperplane h2 hwnz

/-- For the coordinate hyperplane `![X 0]` in `MvPolynomial (Fin (n + 1)) K` over an infinite field
`K` with `(2 : K) ≠ 0`, `genericEDDegree ![X 0] 1 = 1`. -/
theorem genericEDDegree_coordHyperplane {K : Type*} {n : ℕ} [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) :
    genericEDDegree ![(X 0 : MvPolynomial (Fin (n + 1)) K)] 1 = 1 :=
  (hasConstantGenericEDDegree_coordHyperplane h2).genericEDDegree_eq

end CoordinateHyperplaneWitness

end Papers.arxiv_2607_13277
