module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Huang and Jose Israel Rodriguez, "Euclidean Distance Degrees in Macaulay2",
arXiv:2607.13277 (v1), https://arxiv.org/abs/2607.13277. Original paper copyright (c) 2026
William Huang and Jose Israel Rodriguez, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2607_13277.LeftKernel

import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Two-Stage Homotopy Multiplier Method Beyond Complete Intersections

This module formalizes the two-stage homotopy multiplier method of Huang and Rodriguez (2026),
Subsection 2.3 (`arXiv:2607.13277v1`), for computing Euclidean distance (ED) degrees of an
irreducible component `V(F)` embedded in a complete intersection `V(G)`:

- **Homotopy multiplier system and Stage-2 filter**: `IsHomotopyMultiplierSolution`,
  `homotopyMultiplierSet`, and `filteredHomotopySet`.
- **Tangent-space equality along codimension-`m` components**:
  `zariskiTangentSubspace_le_of_span_le`, `zariskiTangentSubspace_eq_of_span_le_of_rank_eq`, and
  `zariskiTangentSubspace_eq_of_subset_of_rank_eq`.
- **Stage-2 bijection and Stage-1 cardinality bound**: `filteredHomotopyEquiv`,
  `weightedEDCriticalSet_sdiff_subset`, and `ncard_weightedEDCriticalSet_sdiff_le`.

## Main declarations

- `Papers.arxiv_2607_13277.IsHomotopyMultiplierSolution`,
  `Papers.arxiv_2607_13277.homotopyMultiplierSet`,
  `Papers.arxiv_2607_13277.filteredHomotopySet`.
- `Papers.arxiv_2607_13277.zariskiTangentSubspace_le_of_span_le`,
  `Papers.arxiv_2607_13277.zariskiTangentSubspace_eq_of_span_le_of_rank_eq`,
  `Papers.arxiv_2607_13277.zariskiTangentSubspace_eq_of_subset_of_rank_eq`.
- `Papers.arxiv_2607_13277.filteredHomotopyEquiv`,
  `Papers.arxiv_2607_13277.weightedEDCriticalSet_sdiff_subset`,
  `Papers.arxiv_2607_13277.ncard_weightedEDCriticalSet_sdiff_le`.

## Source correspondence

Source: `main.tex` (`arXiv:2607.13277v1`).

- Subsection `\label{subsec:numeric}`, Eq. `\label{eq:symbSystem}`:
  `IsHomotopyMultiplierSolution`, `homotopyMultiplierSet`, `filteredHomotopySet`,
  `zariskiTangentSubspace_eq_of_span_le_of_rank_eq`,
  `zariskiTangentSubspace_eq_of_subset_of_rank_eq`, `filteredHomotopyEquiv`,
  `ncard_weightedEDCriticalSet_sdiff_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13277

open AlgebraicGeometry MvPolynomial
open scoped LinearAlgebra.Projectivization Matrix

section HomotopyMethod

private theorem mem_range_vecMulLinear_iff_forall_ker_mulVecLin {K m σ : Type*} [Field K]
    [Fintype m] [Fintype σ] (J : Matrix m σ K) (g : σ → K) :
    g ∈ LinearMap.range J.vecMulLinear ↔ ∀ v ∈ LinearMap.ker J.mulVecLin, g ⬝ᵥ v = 0 := by
  have hdual : Submodule.euclideanDual (LinearMap.range J.vecMulLinear) =
      LinearMap.ker J.mulVecLin := by
    ext v; rw [_root_.range_vecMulLinear, Submodule.mem_euclideanDual_span, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, funext_iff]
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, Pi.zero_apply,
      Matrix.mulVec]; rfl
  rw [← Submodule.euclideanDual_euclideanDual (LinearMap.range J.vecMulLinear), hdual,
    Submodule.mem_euclideanDual']

variable {K : Type*} {k m n : ℕ} [Field K]
/-- A pair `(x, lam)` satisfies the projective homotopy multiplier equation for `G`, data `u`, and
weights `w` if `lam.rep 0 * (2 * w j * (x j - u j)) + ∑ i, lam.rep i.succ * eval x (pderiv j (G i))
= 0` for all `j : Fin n`. -/
def IsHomotopyMultiplierSolution (G : Fin m → MvPolynomial (Fin n) K) (u w x : Fin n → K)
    (lam : ℙ K (Fin (m + 1) → K)) : Prop :=
  ∀ j : Fin n,
    lam.rep 0 * (2 * w j * (x j - u j)) + ∑ i : Fin m, lam.rep i.succ * eval x (pderiv j (G i)) = 0
@[simp, grind =] theorem isHomotopyMultiplierSolution_iff {G : Fin m → MvPolynomial (Fin n) K}
    {u w x : Fin n → K} {lam : ℙ K (Fin (m + 1) → K)} :
    IsHomotopyMultiplierSolution G u w x lam ↔ ∀ j : Fin n, lam.rep 0 * (2 * w j * (x j - u j)) +
      ∑ i : Fin m, lam.rep i.succ * eval x (pderiv j (G i)) = 0 := Iff.rfl
/-- Homogeneous-coordinate characterization of `IsHomotopyMultiplierSolution`. -/
@[grind =] theorem mk_isHomotopyMultiplierSolution_iff {G : Fin m → MvPolynomial (Fin n) K}
    {u w x : Fin n → K} {v : Fin (m + 1) → K} (hv : v ≠ 0) :
    IsHomotopyMultiplierSolution G u w x (Projectivization.mk K v hv) ↔ ∀ j : Fin n,
      v 0 * (2 * w j * (x j - u j)) + ∑ i : Fin m, v i.succ * eval x (pderiv j (G i)) = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [isHomotopyMultiplierSolution_iff]; refine forall_congr' fun j ↦ ?_
  rw [← ha, Units.smul_def]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← mul_add, mul_eq_zero,
    or_iff_right a.ne_zero]
/-- The projective homotopy multiplier solution set for `G`, data point `u`, and weights `w`. -/
def homotopyMultiplierSet (G : Fin m → MvPolynomial (Fin n) K) (u w : Fin n → K) :
    Set ((Fin n → K) × ℙ K (Fin (m + 1) → K)) := {p | IsHomotopyMultiplierSolution G u w p.1 p.2}
theorem homotopyMultiplierSet_def (G : Fin m → MvPolynomial (Fin n) K) (u w : Fin n → K) :
    homotopyMultiplierSet G u w = {p | IsHomotopyMultiplierSolution G u w p.1 p.2} := rfl
@[simp, grind =] theorem mem_homotopyMultiplierSet_iff {G : Fin m → MvPolynomial (Fin n) K}
    {u w : Fin n → K} {p : (Fin n → K) × ℙ K (Fin (m + 1) → K)} :
    p ∈ homotopyMultiplierSet G u w ↔ IsHomotopyMultiplierSolution G u w p.1 p.2 := Iff.rfl
theorem mk_mem_homotopyMultiplierSet_iff {G : Fin m → MvPolynomial (Fin n) K} {u w x : Fin n → K}
    {v : Fin (m + 1) → K} (hv : v ≠ 0) :
    (x, Projectivization.mk K v hv) ∈ homotopyMultiplierSet G u w ↔ ∀ j : Fin n,
      v 0 * (2 * w j * (x j - u j)) + ∑ i : Fin m, v i.succ * eval x (pderiv j (G i)) = 0 :=
  mk_isHomotopyMultiplierSolution_iff hv
/-- The Stage-2 filtered homotopy set `{p ∈ homotopyMultiplierSet G u w | p.1 ∈ zeroLocus K
(Ideal.span (Set.range F)) ∧ p.2.rep 0 ≠ 0}`. -/
def filteredHomotopySet (F : Fin k → MvPolynomial (Fin n) K) (G : Fin m → MvPolynomial (Fin n) K)
    (u w : Fin n → K) : Set ((Fin n → K) × ℙ K (Fin (m + 1) → K)) :=
  {p ∈ homotopyMultiplierSet G u w |
    p.1 ∈ zeroLocus K (Ideal.span (Set.range F)) ∧ p.2.rep 0 ≠ 0}
theorem filteredHomotopySet_def (F : Fin k → MvPolynomial (Fin n) K)
    (G : Fin m → MvPolynomial (Fin n) K) (u w : Fin n → K) :
    filteredHomotopySet F G u w = {p ∈ homotopyMultiplierSet G u w |
      p.1 ∈ zeroLocus K (Ideal.span (Set.range F)) ∧ p.2.rep 0 ≠ 0} := rfl
@[simp, grind =] theorem mem_filteredHomotopySet_iff {F : Fin k → MvPolynomial (Fin n) K}
    {G : Fin m → MvPolynomial (Fin n) K} {u w : Fin n → K}
    {p : (Fin n → K) × ℙ K (Fin (m + 1) → K)} :
    p ∈ filteredHomotopySet F G u w ↔ p ∈ homotopyMultiplierSet G u w ∧
      p.1 ∈ zeroLocus K (Ideal.span (Set.range F)) ∧ p.2.rep 0 ≠ 0 := Iff.rfl
theorem mk_mem_filteredHomotopySet_iff {F : Fin k → MvPolynomial (Fin n) K}
    {G : Fin m → MvPolynomial (Fin n) K} {u w x : Fin n → K} {v : Fin (m + 1) → K} (hv : v ≠ 0) :
    (x, Projectivization.mk K v hv) ∈ filteredHomotopySet F G u w ↔
      (x, Projectivization.mk K v hv) ∈ homotopyMultiplierSet G u w ∧
        x ∈ zeroLocus K (Ideal.span (Set.range F)) ∧ v 0 ≠ 0 := by
  rw [mem_filteredHomotopySet_iff, mk_rep_zero_ne_zero_iff]

variable {F : Fin k → MvPolynomial (Fin n) K} {G : Fin m → MvPolynomial (Fin n) K}
/-- If `Ideal.span (Set.range G) ≤ Ideal.span (Set.range F)`, then at every
`x ∈ zeroLocus K (Ideal.span (Set.range F))`, `zariskiTangentSubspace F x ≤ zariskiTangentSubspace G
x`. -/
theorem zariskiTangentSubspace_le_of_span_le
    (hGF : Ideal.span (Set.range G) ≤ Ideal.span (Set.range F))
    {x : Fin n → K} (hx : x ∈ zeroLocus K (Ideal.span (Set.range F))) :
    zariskiTangentSubspace F x ≤ zariskiTangentSubspace G x := by
  have hx_aff : x ∈ TauCeti.affineZeroLocus F := by
    rwa [← Ideal.affineZeroLocus_span_range_eq, Ideal.affineZeroLocus_eq_zeroLocus]
  intro v hv; rw [mem_zariskiTangentSubspace_iff]; ext i
  rw [Pi.zero_apply, ← directionalDerivAt_eq_mulVec_jacobiMatrixAt]
  exact directionalDerivAt_eq_zero_of_mem_span_range hx_aff hv (hGF (Ideal.subset_span ⟨i, rfl⟩))

/-- When `Ideal.span (Set.range G) ≤ Ideal.span (Set.range F)` and both Jacobian ranks at
`x ∈ zeroLocus K (Ideal.span (Set.range F))` equal `m`, `zariskiTangentSubspace F x =
zariskiTangentSubspace G x`. -/
theorem zariskiTangentSubspace_eq_of_span_le_of_rank_eq
    (hGF : Ideal.span (Set.range G) ≤ Ideal.span (Set.range F))
    {x : Fin n → K} (hx : x ∈ zeroLocus K (Ideal.span (Set.range F)))
    (hrF : (TauCeti.jacobiMatrixAt F x).rank = m) (hrG : (TauCeti.jacobiMatrixAt G x).rank = m) :
    zariskiTangentSubspace F x = zariskiTangentSubspace G x := by
  have hdF := rank_add_finrank_zariskiTangentSubspace F x
  have hdG := rank_add_finrank_zariskiTangentSubspace G x
  exact Submodule.eq_of_le_of_finrank_eq (zariskiTangentSubspace_le_of_span_le hGF hx) (by omega)

/-- Over `[IsAlgClosed K]`, if `Ideal.span (Set.range F)` is radical and
`zeroLocus K (Ideal.span (Set.range F)) ⊆ zeroLocus K (Ideal.span (Set.range G))`, then at every
`x ∈ zeroLocus K (Ideal.span (Set.range F))` where both Jacobian ranks equal `m`,
`zariskiTangentSubspace F x = zariskiTangentSubspace G x`. -/
theorem zariskiTangentSubspace_eq_of_subset_of_rank_eq [IsAlgClosed K]
    (hrad : (Ideal.span (Set.range F)).IsRadical)
    (hsub : zeroLocus K (Ideal.span (Set.range F)) ⊆ zeroLocus K (Ideal.span (Set.range G)))
    {x : Fin n → K} (hx : x ∈ zeroLocus K (Ideal.span (Set.range F)))
    (hrF : (TauCeti.jacobiMatrixAt F x).rank = m) (hrG : (TauCeti.jacobiMatrixAt G x).rank = m) :
    zariskiTangentSubspace F x = zariskiTangentSubspace G x :=
  zariskiTangentSubspace_eq_of_span_le_of_rank_eq
    ((le_vanishingIdeal_zeroLocus _).trans ((vanishingIdeal_anti_mono hsub).trans
      ((vanishingIdeal_zeroLocus_eq_radical _).trans hrad.radical).le)) hx hrF hrG

/-- When `Ideal.span (Set.range G) ≤ Ideal.span (Set.range F)` and `rank J_F ≤ m` on `V(F)`, every
`p ∈ filteredHomotopySet F G u w` outside `zeroLocus K (jacobiSingularIdeal G m)` satisfies
`p.1 ∈ weightedEDCriticalSet F m u w`. -/
theorem mem_weightedEDCriticalSet_of_mem_filteredHomotopySet {u w : Fin n → K}
    (hGF : Ideal.span (Set.range G) ≤ Ideal.span (Set.range F))
    (hrank : ∀ y ∈ zeroLocus K (Ideal.span (Set.range F)), (TauCeti.jacobiMatrixAt F y).rank ≤ m)
    {p : (Fin n → K) × ℙ K (Fin (m + 1) → K)} (hp : p ∈ filteredHomotopySet F G u w)
    (hnsingG : p.1 ∉ zeroLocus K (jacobiSingularIdeal G m)) :
    p.1 ∈ weightedEDCriticalSet F m u w := by
  rcases hp with ⟨hmul, hxF, h0⟩
  rw [mem_homotopyMultiplierSet_iff, isHomotopyMultiplierSolution_iff] at hmul
  have hrG := rank_jacobiMatrixAt_eq_of_notMem_jacobiSingularIdeal
    (zeroLocus_anti_mono hGF hxF) hnsingG
  have hdF := rank_add_finrank_zariskiTangentSubspace F p.1
  have hdG := rank_add_finrank_zariskiTangentSubspace G p.1
  have hfin_le := Submodule.finrank_mono (zariskiTangentSubspace_le_of_span_le hGF hxF)
  have hrF_le := hrank p.1 hxF
  have hrF : (TauCeti.jacobiMatrixAt F p.1).rank = m := by omega
  have hnsingF : p.1 ∉ zeroLocus K (jacobiSingularIdeal F m) := by
    rw [mem_zeroLocus_jacobiSingularIdeal_iff]; rintro ⟨_, hlt⟩; omega
  have htan_eq := zariskiTangentSubspace_eq_of_span_le_of_rank_eq hGF hxF hrF hrG
  have hrange : (fun j ↦ 2 * w j * (p.1 j - u j)) ∈
      LinearMap.range (TauCeti.jacobiMatrixAt G p.1).vecMulLinear :=
    ⟨fun i ↦ -(p.2.rep 0)⁻¹ * p.2.rep i.succ, funext fun j ↦ by
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, TauCeti.jacobiMatrixAt_apply,
        mul_assoc, ← Finset.mul_sum, eq_neg_of_add_eq_zero_right (hmul j), neg_mul_neg,
        inv_mul_cancel_left₀ h0]⟩
  have horthG := (mem_range_vecMulLinear_iff_forall_ker_mulVecLin _ _).mp hrange
  exact ⟨⟨hxF, hnsingF⟩, fun v hv ↦ horthG v (by rwa [htan_eq, zariskiTangentSubspace_def] at hv)⟩

/-- When `Ideal.span (Set.range G) ≤ Ideal.span (Set.range F)` and `rank J_F ≤ m` on `V(F)`, every
`x ∈ weightedEDCriticalSet F m u w` outside `zeroLocus K (jacobiSingularIdeal G m)` admits a unique
`lam` with `(x, lam) ∈ filteredHomotopySet F G u w`. -/
theorem existsUnique_filteredHomotopy_of_mem_weightedEDCriticalSet {u w : Fin n → K}
    (hGF : Ideal.span (Set.range G) ≤ Ideal.span (Set.range F))
    (hrank : ∀ y ∈ zeroLocus K (Ideal.span (Set.range F)), (TauCeti.jacobiMatrixAt F y).rank ≤ m)
    {x : Fin n → K} (hx : x ∈ weightedEDCriticalSet F m u w)
    (hnsingG : x ∉ zeroLocus K (jacobiSingularIdeal G m)) :
    ∃! lam : ℙ K (Fin (m + 1) → K), (x, lam) ∈ filteredHomotopySet F G u w := by
  rw [mem_weightedEDCriticalSet_iff, isWeightedEDCriticalPoint_iff, Set.mem_sdiff] at hx
  have hrF := ((mem_zeroLocus_sdiff_jacobiSingularIdeal_iff_of_rank_le hrank).mp hx.1).2
  have hrG := rank_jacobiMatrixAt_eq_of_notMem_jacobiSingularIdeal
    (zeroLocus_anti_mono hGF hx.1.1) hnsingG
  have htan_eq := zariskiTangentSubspace_eq_of_span_le_of_rank_eq hGF hx.1.1 hrF hrG
  have horthG : ∀ v ∈ LinearMap.ker (TauCeti.jacobiMatrixAt G x).mulVecLin,
      (fun j ↦ -(2 * w j * (x j - u j))) ⬝ᵥ v = 0 := fun v hv ↦ by
    rw [← zariskiTangentSubspace_def, ← htan_eq] at hv
    simpa only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] using hx.2 v hv
  obtain ⟨μ, hμ⟩ := (mem_range_vecMulLinear_iff_forall_ker_mulVecLin _ _).mpr horthG
  let v : Fin (m + 1) → K := Fin.cons (1 : K) μ
  have hv_ne : v ≠ 0 := fun h ↦
    one_ne_zero (α := K) (by simpa [v] using congr_fun h (0 : Fin (m + 1)))
  have hmem : (x, Projectivization.mk K v hv_ne) ∈ filteredHomotopySet F G u w := by
    rw [mk_mem_filteredHomotopySet_iff, mk_mem_homotopyMultiplierSet_iff]
    refine ⟨fun j ↦ ?_, hx.1.1, one_ne_zero⟩
    have hj := congr_fun hμ j
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      TauCeti.jacobiMatrixAt_apply] at hj
    simp only [v, Fin.cons_zero, Fin.cons_succ, one_mul, hj, add_neg_cancel]
  refine ⟨Projectivization.mk K v hv_ne, hmem, fun lam' ⟨hmul', _, h0'⟩ ↦ ?_⟩
  rw [mem_homotopyMultiplierSet_iff, isHomotopyMultiplierSolution_iff] at hmul'
  have hinj : Function.Injective (TauCeti.jacobiMatrixAt G x).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective _).mp (by simpa using hrG)
  let μ' : Fin m → K := fun i ↦ (lam'.rep 0)⁻¹ * lam'.rep i.succ
  have hμ_same : μ' = μ := hinj <| by
    change (TauCeti.jacobiMatrixAt G x).vecMul μ' = (TauCeti.jacobiMatrixAt G x).vecMul μ
    rw [Matrix.vecMulLinear_apply] at hμ; rw [hμ]; ext j
    simp only [μ', Matrix.vecMul, dotProduct, TauCeti.jacobiMatrixAt_apply, mul_assoc,
      ← Finset.mul_sum, eq_neg_of_add_eq_zero_right (hmul' j), mul_neg, inv_mul_cancel_left₀ h0']
  rw [← lam'.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨lam'.rep 0, funext fun r ↦ Fin.cases ?_ (fun i ↦ ?_) r⟩
  · change lam'.rep 0 * (1 : K) = lam'.rep 0; exact mul_one _
  · simp only [v, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, ← congr_fun hμ_same i, μ']
    exact mul_inv_cancel_left₀ h0' _

/-- **Stage-2 Filtered Homotopy Bijection**: assuming `Ideal.span (Set.range G) ≤
Ideal.span (Set.range F)` and `(TauCeti.jacobiMatrixAt F y).rank ≤ m` on
`zeroLocus K (Ideal.span (Set.range F))`, projection to the first factor restricts to a bijection
between `filteredHomotopySet F G u w` and `weightedEDCriticalSet F m u w` away from
`zeroLocus K (jacobiSingularIdeal G m)`. -/
noncomputable def filteredHomotopyEquiv (hGF : Ideal.span (Set.range G) ≤ Ideal.span (Set.range F))
    (hrank : ∀ y ∈ zeroLocus K (Ideal.span (Set.range F)), (TauCeti.jacobiMatrixAt F y).rank ≤ m)
    (u w : Fin n → K) :
    {p : (Fin n → K) × ℙ K (Fin (m + 1) → K) //
      p ∈ filteredHomotopySet F G u w ∧ p.1 ∉ zeroLocus K (jacobiSingularIdeal G m)} ≃
      {x : Fin n → K //
        x ∈ weightedEDCriticalSet F m u w ∧ x ∉ zeroLocus K (jacobiSingularIdeal G m)} where
  toFun p :=
    ⟨p.1.1, mem_weightedEDCriticalSet_of_mem_filteredHomotopySet hGF hrank p.2.1 p.2.2, p.2.2⟩
  invFun x :=
    ⟨(x.1, (existsUnique_filteredHomotopy_of_mem_weightedEDCriticalSet hGF hrank x.2.1
        x.2.2).choose),
      (existsUnique_filteredHomotopy_of_mem_weightedEDCriticalSet hGF hrank x.2.1
        x.2.2).choose_spec.1,
      x.2.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl
    ((existsUnique_filteredHomotopy_of_mem_weightedEDCriticalSet hGF hrank
      (mem_weightedEDCriticalSet_of_mem_filteredHomotopySet hGF hrank p.2.1 p.2.2)
      p.2.2).choose_spec.2 p.1.2 p.2.1).symm)
  right_inv _ := Subtype.ext rfl
@[simp, grind =] theorem filteredHomotopyEquiv_apply
    (hGF : Ideal.span (Set.range G) ≤ Ideal.span (Set.range F))
    (hrank : ∀ y ∈ zeroLocus K (Ideal.span (Set.range F)), (TauCeti.jacobiMatrixAt F y).rank ≤ m)
    (u w : Fin n → K)
    (p : {q : (Fin n → K) × ℙ K (Fin (m + 1) → K) //
      q ∈ filteredHomotopySet F G u w ∧ q.1 ∉ zeroLocus K (jacobiSingularIdeal G m)}) :
    (filteredHomotopyEquiv hGF hrank u w p : Fin n → K) = p.1.1 := rfl
@[simp, grind =] theorem filteredHomotopyEquiv_symm_apply_fst
    (hGF : Ideal.span (Set.range G) ≤ Ideal.span (Set.range F))
    (hrank : ∀ y ∈ zeroLocus K (Ideal.span (Set.range F)), (TauCeti.jacobiMatrixAt F y).rank ≤ m)
    (u w : Fin n → K)
    (x : {y : Fin n → K //
      y ∈ weightedEDCriticalSet F m u w ∧ y ∉ zeroLocus K (jacobiSingularIdeal G m)}) :
    ((filteredHomotopyEquiv hGF hrank u w).symm x).1.1 = x.1 := rfl

/-- Every nonsingular weighted ED critical point of `F` at codimension `m` outside
`zeroLocus K (jacobiSingularIdeal G m)` lies in `weightedEDCriticalSet G m u w`. -/
theorem weightedEDCriticalSet_sdiff_subset
    (hGF : Ideal.span (Set.range G) ≤ Ideal.span (Set.range F))
    (hrank : ∀ y ∈ zeroLocus K (Ideal.span (Set.range F)), (TauCeti.jacobiMatrixAt F y).rank ≤ m)
    (u w : Fin n → K) :
    weightedEDCriticalSet F m u w \ zeroLocus K (jacobiSingularIdeal G m) ⊆
      weightedEDCriticalSet G m u w := by
  rintro x ⟨hxF_crit, hnsingG⟩
  rw [mem_weightedEDCriticalSet_iff, isWeightedEDCriticalPoint_iff, Set.mem_sdiff] at hxF_crit ⊢
  have hrF := ((mem_zeroLocus_sdiff_jacobiSingularIdeal_iff_of_rank_le hrank).mp hxF_crit.1).2
  have hxG := zeroLocus_anti_mono hGF hxF_crit.1.1
  have hrG := rank_jacobiMatrixAt_eq_of_notMem_jacobiSingularIdeal hxG hnsingG
  have htan_eq := zariskiTangentSubspace_eq_of_span_le_of_rank_eq hGF hxF_crit.1.1 hrF hrG
  exact ⟨⟨hxG, hnsingG⟩, htan_eq ▸ hxF_crit.2⟩

/-- **Stage-1 Homotopy Cardinality Bound**: when `Ideal.span (Set.range G) ≤
Ideal.span (Set.range F)`, `(TauCeti.jacobiMatrixAt F y).rank ≤ m` on
`zeroLocus K (Ideal.span (Set.range F))`, and `weightedEDCriticalSet G m u w` is finite,
`(weightedEDCriticalSet F m u w \ zeroLocus K (jacobiSingularIdeal G m)).ncard ≤
(weightedEDCriticalSet G m u w).ncard`. -/
theorem ncard_weightedEDCriticalSet_sdiff_le
    (hGF : Ideal.span (Set.range G) ≤ Ideal.span (Set.range F))
    (hrank : ∀ y ∈ zeroLocus K (Ideal.span (Set.range F)), (TauCeti.jacobiMatrixAt F y).rank ≤ m)
    {u w : Fin n → K} (hfin : (weightedEDCriticalSet G m u w).Finite) :
    (weightedEDCriticalSet F m u w \ zeroLocus K (jacobiSingularIdeal G m)).ncard ≤
      (weightedEDCriticalSet G m u w).ncard :=
  Set.ncard_le_ncard (weightedEDCriticalSet_sdiff_subset hGF hrank u w) hfin

end HomotopyMethod

end Papers.arxiv_2607_13277
