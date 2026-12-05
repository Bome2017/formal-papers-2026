module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng-Hong Lai, Jen-Chi Lee, Yi Yang,
   "Scattering Equations as the lowest order K-identities in the calculation of Stringy Scaling
   of Hard String Scattering Amplitudes", arXiv:2608.28311 (v2),
   https://arxiv.org/abs/2608.28311v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28311/README.md.
-/

public import Papers.arxiv_2608_28311.Defs
public import Papers.arxiv_2608_28311.OffShellKIdentities
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus
import Papers.arxiv_2608_28311.BezoutBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Localization.Away.Quotient
import TauCeti.RingTheory.Smooth.Jacobian
import TauCeti.RingTheory.Smooth.KrullDimension

/-!
# Möbius Symmetry, Vandermonde Reduction, and Dolan–Goddard Solution Counting

Formalizes the Möbius Ward identities, reduction to `n - 3` independent scattering equations,
`OnePoint 𝕜` (`GL (Fin 2) 𝕜` and `PSL(2, 𝕜)`) Möbius covariance and 3-point gauge fixing via
`OnePoint.instGLAction`, `OnePoint.instMulActionPSL`, `OnePoint.pslMk_smul`, and
`OnePoint.exists_smul_zero_infty_eq`, the Dolan–Goddard polynomial system with general-`n` affine
Bézout `(n - 3)!` upper bound, and exact solution counts for `n = 4, 5` from Section 6
(`DK_identity_fixed__1_.tex`, lines 654–661) and Sections 2/5 of `arXiv:2608.28311v2` under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_28311

open scoped OnePoint LinearAlgebra.Projectivization MatrixGroups

section WardIdentities

private theorem sum_ne_eq_Ioi_add_swap {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) :
    (∑ i : Fin n, ∑ j with j ≠ i, f i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (f i j + f j i) := by
  have hsplit : ∀ i : Fin n,
      (∑ j with j ≠ i, f i j) =
        (∑ j ∈ Finset.Ioi i, f i j) + ∑ j ∈ Finset.Iio i, f i j := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ≠ i)) (i < ·)]
    refine congrArg₂ (· + ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
      (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt h, h⟩⟩
    · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, not_lt]
      exact ⟨fun h ↦ lt_of_le_of_ne h.2 h.1, fun h ↦ ⟨ne_of_lt h, le_of_lt h⟩⟩
  have hswap :
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i, f i j) =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f j i := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    exact Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨_, _⟩ hp ↦ by simpa using hp)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨i, j⟩ hq ↦ ⟨⟨j, i⟩, by simpa using hq, rfl⟩) (fun ⟨_, _⟩ _ ↦ rfl)
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm

private theorem sum_ne_eq_zero_of_skew {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (f : Fin n → Fin n → 𝕜) (hf : ∀ i j, f i j = -f j i) :
    ∑ i : Fin n, ∑ j with j ≠ i, f i j = 0 := by
  rw [sum_ne_eq_Ioi_add_swap]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [hf i j, neg_add_cancel]

private lemma sum_ne_bilin_row_eq_zero {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} (B : LinearMap.BilinForm 𝕜 V) {k : Fin n → V}
    (hk_sum : ∑ i, k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0) (i : Fin n) :
    ∑ j with j ≠ i, B (k i) (k j) = 0 := by
  have h := Finset.add_sum_erase Finset.univ (fun j ↦ B (k i) (k j)) (Finset.mem_univ i)
  rw [← Finset.filter_ne', hk_null i, zero_add] at h
  rw [h, ← map_sum, hk_sum, map_zero]

private theorem sum_ne_bilin_eq_zero_of_tot {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} (B : LinearMap.BilinForm 𝕜 V) {u : Fin n → V}
    (htot : B (∑ i, u i) (∑ i, u i) = 0) (hu : ∀ i, B (u i) (u i) = 0) :
    ∑ i : Fin n, ∑ j with j ≠ i, B (u i) (u j) = 0 := by
  have hsplit : ∀ i : Fin n,
      (∑ j with j ≠ i, B (u i) (u j)) = ∑ j : Fin n, B (u i) (u j) := fun i ↦ by
    have h := Finset.add_sum_erase Finset.univ (fun j ↦ B (u i) (u j)) (Finset.mem_univ i)
    rwa [← Finset.filter_ne', hu i, zero_add] at h
  simp_rw [hsplit, ← map_sum]
  rw [← LinearMap.map_sum₂, htot]

private theorem sum_Ioi_bilin_eq_zero {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (h2 : (2 : 𝕜) ≠ 0)
    {u : Fin n → V} (htot : B (∑ i, u i) (∑ i, u i) = 0) (hu : ∀ i, B (u i) (u i) = 0) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, B (u i) (u j) = 0 := by
  have hdoub : 2 * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, B (u i) (u j)) = 0 := by
    rw [two_mul, ← Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin n, ((∑ j ∈ Finset.Ioi i, B (u i) (u j)) +
          ∑ j ∈ Finset.Ioi i, B (u i) (u j))) =
          ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (B (u i) (u j) + B (u j) (u i)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hB.eq (u j) (u i)]
    rw [hswap, ← sum_ne_eq_Ioi_add_swap, sum_ne_bilin_eq_zero_of_tot B htot hu]
  exact (mul_eq_zero.mp hdoub).resolve_left h2

private theorem sum_mul_ne_div_eq_zero {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (h2 : (2 : 𝕜) ≠ 0)
    {u : Fin n → V} (htot : B (∑ i, u i) (∑ i, u i) = 0) (hu : ∀ i, B (u i) (u i) = 0)
    {z : Fin n → 𝕜} (hz : Function.Injective z) :
    ∑ i : Fin n, z i * ∑ j with j ≠ i, B (u i) (u j) / (z i - z j) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [sum_ne_eq_Ioi_add_swap (fun i j ↦ z i * (B (u i) (u j) / (z i - z j)))]
  have hpair :
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        (z i * (B (u i) (u j) / (z i - z j)) + z j * (B (u j) (u i) / (z j - z i)))) =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, B (u i) (u j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
      have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      have hnz : z i - z j ≠ 0 := sub_ne_zero.mpr (hz.ne hij)
      have hnz' : z j - z i ≠ 0 := sub_ne_zero.mpr (hz.ne hij.symm)
      rw [hB.eq (u j) (u i)]; field_simp; ring
  rw [hpair, sum_Ioi_bilin_eq_zero hB h2 htot hu]

/-- Zeroth Möbius Ward identity: `∑ i, ℰ_i = 0` for any symmetric bilinear form `B`. -/
theorem sum_scatteringEq_eq_zero {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    (k : Fin n → V) (z : Fin n → 𝕜) :
    ∑ i : Fin n, scatteringEq B k z i = 0 := by
  simp_rw [scatteringEq_eq_sum_sub B k z, mandelstam_apply]
  refine sum_ne_eq_zero_of_skew (fun i j ↦ B (k i) (k j) / (z i - z j)) fun i j ↦ ?_
  rw [hB.eq (k i) (k j), ← neg_sub (z j) (z i), div_neg]

/-- First Möbius Ward identity: `∑ i, z_i ℰ_i = 0` under momentum conservation,
masslessness, pairwise distinct `z`, and `2 ≠ 0`. -/
theorem sum_mul_scatteringEq_eq_zero {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (h2 : (2 : 𝕜) ≠ 0)
    {k : Fin n → V} (hk_sum : ∑ i : Fin n, k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    {z : Fin n → 𝕜} (hz : Function.Injective z) :
    ∑ i : Fin n, z i * scatteringEq B k z i = 0 := by
  simp_rw [scatteringEq_eq_sum_sub, mandelstam_apply]
  exact sum_mul_ne_div_eq_zero hB h2 (by rw [hk_sum, map_zero]) hk_null hz

/-- Second Möbius Ward identity: `∑ i, z_i² ℰ_i = 0` under momentum conservation,
masslessness, and pairwise distinct `z`. -/
theorem sum_sq_mul_scatteringEq_eq_zero {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    {k : Fin n → V} (hk_sum : ∑ i : Fin n, k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    {z : Fin n → 𝕜} (hz : Function.Injective z) :
    ∑ i : Fin n, z i ^ 2 * scatteringEq B k z i = 0 := by
  have hsplit :
      (∑ i : Fin n, z i ^ 2 * scatteringEq B k z i) =
        (∑ i : Fin n, z i * ∑ j with j ≠ i, B (k i) (k j)) +
          ∑ i : Fin n, ∑ j with j ≠ i, (z i * z j * B (k i) (k j)) / (z i - z j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [scatteringEq_eq_sum_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hnz : z i - z j ≠ 0 := sub_ne_zero.mpr (hz.ne (Finset.mem_filter.mp hj).2.symm)
    rw [mandelstam_apply]; field_simp; ring
  have h1 : (∑ i : Fin n, z i * ∑ j with j ≠ i, B (k i) (k j)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [sum_ne_bilin_row_eq_zero B hk_sum hk_null i, mul_zero]
  have h2sum :
      (∑ i : Fin n, ∑ j with j ≠ i, (z i * z j * B (k i) (k j)) / (z i - z j)) = 0 :=
    sum_ne_eq_zero_of_skew _ fun i j ↦ by
      rw [mul_comm (z i) (z j), hB.eq (k i) (k j), ← neg_sub (z j) (z i), div_neg]
  rw [hsplit, h1, h2sum, add_zero]

/-- Vandermonde reduction: vanishing of `n - 3` scattering equations away from any triple of
distinct indices `{a, b, c}` implies vanishing of all `n` scattering equations. -/
theorem scatteringEq_eq_zero_of_compl_triple {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (h2 : (2 : 𝕜) ≠ 0)
    {k : Fin n → V} (hk_sum : ∑ i : Fin n, k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    {z : Fin n → 𝕜} (hz : Function.Injective z) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcompl : ∀ i, i ≠ a → i ≠ b → i ≠ c → scatteringEq B k z i = 0) :
    ∀ i, scatteringEq B k z i = 0 := by
  let idx : Fin 3 → Fin n := ![a, b, c]
  have hidx : Function.Injective idx := fun r₁ r₂ hr ↦ by
    fin_cases r₁ <;> fin_cases r₂ <;> first
      | rfl | exact absurd hr hab | exact absurd hr hac | exact absurd hr hbc
      | exact absurd hr.symm hab | exact absurd hr.symm hac | exact absurd hr.symm hbc
  let v : Fin 3 → 𝕜 := fun r ↦ scatteringEq B k z (idx r)
  have hfv : ∀ p : Fin 3, (∑ r : Fin 3, v r * (z ∘ idx) r ^ (p : ℕ)) = 0 := fun p ↦ by
    have hS :
        (∑ r : Fin 3, v r * (z ∘ idx) r ^ (p : ℕ)) =
          ∑ i : Fin n, z i ^ (p : ℕ) * scatteringEq B k z i := by
      rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun i _ hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hcompl i hi.1 hi.2.1 hi.2.2, mul_zero]]
      rw [Finset.sum_insert (by simp [hab, hac]),
        Finset.sum_insert (Finset.notMem_singleton.mpr hbc),
        Finset.sum_singleton, Fin.sum_univ_three]
      dsimp [v, idx]; ring
    rw [hS]; fin_cases p
    · simp [sum_scatteringEq_eq_zero hB k z]
    · simp [sum_mul_scatteringEq_eq_zero hB h2 hk_sum hk_null hz]
    · simp [sum_sq_mul_scatteringEq_eq_zero hB hk_sum hk_null hz]
  have hv0 : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hz.comp hidx) hfv
  intro i
  by_cases hia : i = a; · subst hia; exact congrFun hv0 0
  by_cases hib : i = b; · subst hib; exact congrFun hv0 1
  by_cases hic : i = c; · subst hic; exact congrFun hv0 2
  exact hcompl i hia hib hic

/-- Equivalence between all `n` scattering equations and the `n - 3` equations outside
any distinct triple `{a, b, c}` (Section 6, lines 656–658). -/
theorem forall_scatteringEq_eq_zero_iff_compl_triple {𝕜 : Type*} [Field 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    (h2 : (2 : 𝕜) ≠ 0) {k : Fin n → V} (hk_sum : ∑ i : Fin n, k i = 0)
    (hk_null : ∀ i, B (k i) (k i) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∀ i, scatteringEq B k z i = 0) ↔
      (∀ i, i ≠ a → i ≠ b → i ≠ c → scatteringEq B k z i = 0) :=
  ⟨fun h i _ _ _ ↦ h i, scatteringEq_eq_zero_of_compl_triple hB h2 hk_sum hk_null hz hab hac hbc⟩

end WardIdentities

section MobiusCovariance

/-- Difference of two finite coordinates related by the `GL (Fin 2) 𝕜` action on `OnePoint 𝕜`. -/
theorem coe_gl2_smul_sub {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] (g : GL (Fin 2) 𝕜)
    {z₁ z₂ w₁ w₂ : 𝕜}
    (hw₁ : (w₁ : OnePoint 𝕜) = g • (z₁ : OnePoint 𝕜))
    (hw₂ : (w₂ : OnePoint 𝕜) = g • (z₂ : OnePoint 𝕜)) :
    w₁ - w₂ =
      ((g : Matrix (Fin 2) (Fin 2) 𝕜).det * (z₁ - z₂)) /
        ((g 1 0 * z₁ + g 1 1) * (g 1 0 * z₂ + g 1 1)) := by
  obtain ⟨h₁, rfl⟩ := eq_div_of_coe_eq_gl2_smul hw₁
  obtain ⟨h₂, rfl⟩ := eq_div_of_coe_eq_gl2_smul hw₂
  rw [Matrix.det_fin_two, div_sub_div _ _ h₁ h₂]
  congr 1; ring

/-- Guarded composition law for `affineCoord` under the `GL (Fin 2) 𝕜` action on `OnePoint 𝕜`. -/
theorem affineCoord_gl2_mul_smul {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜]
    (g h : GL (Fin 2) 𝕜) (z : 𝕜)
    (hh : h • (z : OnePoint 𝕜) ≠ ∞) (hg : g • (h • (z : OnePoint 𝕜)) ≠ ∞) :
    affineCoord ((g * h) • (z : OnePoint 𝕜)) (by rwa [mul_smul]) =
      affineCoord (g • ((affineCoord (h • (z : OnePoint 𝕜)) hh : 𝕜) : OnePoint 𝕜))
        (by rwa [coe_affineCoord]) := by
  apply OnePoint.coe_injective
  rw [coe_affineCoord, coe_affineCoord, coe_affineCoord, mul_smul]

/-- If `g • z_m = ∞` for pairwise distinct points `z : Fin (m + 1) → 𝕜`, then every preceding
puncture `z b.castSucc` maps to a finite point in `OnePoint 𝕜`. -/
theorem onePoint_smul_castSucc_ne_infty {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] {m : ℕ}
    (g : GL (Fin 2) 𝕜) {z : Fin (m + 1) → 𝕜} (hz : Function.Injective z)
    (hg_last : g • (z (Fin.last m) : OnePoint 𝕜) = ∞) (b : Fin m) :
    g • (z b.castSucc : OnePoint 𝕜) ≠ ∞ := by
  intro hb
  have heq : (z b.castSucc : OnePoint 𝕜) = (z (Fin.last m) : OnePoint 𝕜) :=
    MulAction.injective g (hb.trans hg_last.symm)
  exact Fin.castSucc_ne_last b (hz (OnePoint.coe_injective heq))

/-- Injectivity is preserved when `(z' j : OnePoint 𝕜) = g • (z j : OnePoint 𝕜)` for all `j`. -/
theorem gl2_smul_inj_of_coe_eq {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] {ι : Type*}
    (g : GL (Fin 2) 𝕜) {z z' : ι → 𝕜} (hz : Function.Injective z)
    (hz' : ∀ j, (z' j : OnePoint 𝕜) = g • (z j : OnePoint 𝕜)) :
    Function.Injective z' := fun i j hij ↦ by
  have h1 : g • (z i : OnePoint 𝕜) = g • (z j : OnePoint 𝕜) := by
    rw [← hz' i, ← hz' j, hij]
  exact hz (OnePoint.coe_injective (MulAction.injective g h1))

/-- Möbius covariance of the scattering equations under the `GL (Fin 2) 𝕜` action on
`OnePoint 𝕜`. -/
theorem scatteringEq_gl2_smul {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] {n : ℕ} (B : LinearMap.BilinForm 𝕜 V) {k : Fin n → V}
    (hk_sum : ∑ i : Fin n, k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    {z z' : Fin n → 𝕜} (hz : Function.Injective z) (g : GL (Fin 2) 𝕜)
    (hz' : ∀ j, (z' j : OnePoint 𝕜) = g • (z j : OnePoint 𝕜)) (i : Fin n) :
    scatteringEq B k z' i =
      ((g 1 0 * z i + g 1 1) ^ 2 / (g : Matrix (Fin 2) (Fin 2) 𝕜).det) *
        scatteringEq B k z i := by
  let d : Fin n → 𝕜 := fun j ↦ g 1 0 * z j + g 1 1
  let Δ : 𝕜 := (g : Matrix (Fin 2) (Fin 2) 𝕜).det
  have hΔ : Δ ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  have hden : ∀ j, d j ≠ 0 := fun j ↦ (eq_div_of_coe_eq_gl2_smul (hz' j)).1
  rw [scatteringEq_eq_sum_sub, scatteringEq_eq_sum_sub, Finset.mul_sum]
  simp_rw [mandelstam_apply]
  have hshift :
      (∑ j with j ≠ i, B (k i) (k j) / (z' i - z' j)) =
        (∑ j with j ≠ i, (d i ^ 2 / Δ) * (B (k i) (k j) / (z i - z j))) -
          (d i * g 1 0 / Δ) * ∑ j with j ≠ i, B (k i) (k j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hzij : z i - z j ≠ 0 := sub_ne_zero.mpr (hz.ne (Finset.mem_filter.mp hj).2.symm)
    rw [coe_gl2_smul_sub g (hz' i) (hz' j)]
    have hdi := hden i; have hdj := hden j; dsimp only [d, Δ]; field_simp; ring
  rw [hshift, sum_ne_bilin_row_eq_zero B hk_sum hk_null i, mul_zero, sub_zero]

/-- Invariance of the vanishing locus of `ℰ_i` under the `GL (Fin 2) 𝕜` action on
`OnePoint 𝕜`. -/
theorem scatteringEq_gl2_smul_eq_zero_iff {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] {n : ℕ} (B : LinearMap.BilinForm 𝕜 V) {k : Fin n → V}
    (hk_sum : ∑ i : Fin n, k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    {z z' : Fin n → 𝕜} (hz : Function.Injective z) (g : GL (Fin 2) 𝕜)
    (hz' : ∀ j, (z' j : OnePoint 𝕜) = g • (z j : OnePoint 𝕜)) (i : Fin n) :
    scatteringEq B k z' i = 0 ↔ scatteringEq B k z i = 0 := by
  have hden : g 1 0 * z i + g 1 1 ≠ 0 := (eq_div_of_coe_eq_gl2_smul (hz' i)).1
  rw [scatteringEq_gl2_smul B hk_sum hk_null hz g hz' i, mul_eq_zero]
  have hfac : (g 1 0 * z i + g 1 1) ^ 2 / (g : Matrix (Fin 2) (Fin 2) 𝕜).det ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hden) (Matrix.GeneralLinearGroup.det_ne_zero g)
  simp [hfac]

/-- Specialization of Möbius covariance to `PSL(2, 𝕜)` acting on `OnePoint 𝕜`. -/
theorem scatteringEq_psl2_smul {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] {n : ℕ} (B : LinearMap.BilinForm 𝕜 V) {k : Fin n → V}
    (hk_sum : ∑ i : Fin n, k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    {z z' : Fin n → 𝕜} (hz : Function.Injective z) (g : SL(2, 𝕜))
    (hz' : ∀ j, (z' j : OnePoint 𝕜) = (g : PSL(2, 𝕜)) • (z j : OnePoint 𝕜)) (i : Fin n) :
    scatteringEq B k z' i = (g 1 0 * z i + g 1 1) ^ 2 * scatteringEq B k z i := by
  have hz'' : ∀ j, (z' j : OnePoint 𝕜) = (g : GL (Fin 2) 𝕜) • (z j : OnePoint 𝕜) := fun j ↦ by
    simpa [OnePoint.pslMk_smul] using hz' j
  rw [scatteringEq_gl2_smul B hk_sum hk_null hz (g : GL (Fin 2) 𝕜) hz'' i,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, g.det_coe, div_one]

/-- Three-point Möbius gauge fixing sending distinct `z₁, z₂, z₃ : OnePoint 𝕜` to
`(0, 1, ∞)`. -/
theorem exists_gl2_gauge_fix_zero_one {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜]
    {z₁ z₂ z₃ : OnePoint 𝕜} (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) :
    ∃ g : GL (Fin 2) 𝕜, g • z₁ = ((0 : 𝕜) : OnePoint 𝕜) ∧
      g • z₂ = ((1 : 𝕜) : OnePoint 𝕜) ∧ g • z₃ = ∞ := by
  obtain ⟨h, _, hh0, hhinf⟩ := OnePoint.exists_smul_zero_infty_eq h13
  have hz1 : h⁻¹ • z₁ = ((0 : 𝕜) : OnePoint 𝕜) := inv_smul_eq_iff.mpr hh0.symm
  have hz3 : h⁻¹ • z₃ = ∞ := inv_smul_eq_iff.mpr hhinf.symm
  have hw_ne_zero : h⁻¹ • z₂ ≠ ((0 : 𝕜) : OnePoint 𝕜) := fun heq ↦
    h12 (MulAction.injective h⁻¹ (hz1.trans heq.symm))
  have hw_ne_inf : h⁻¹ • z₂ ≠ ∞ := fun heq ↦
    h23 (MulAction.injective h⁻¹ (heq.trans hz3.symm))
  let w : 𝕜 := affineCoord (h⁻¹ • z₂) hw_ne_inf
  have hw_eq : (w : OnePoint 𝕜) = h⁻¹ • z₂ := coe_affineCoord (h⁻¹ • z₂) hw_ne_inf
  have hw0 : w ≠ 0 := fun h0 ↦ hw_ne_zero (by rw [← hw_eq, h0])
  let D : Matrix (Fin 2) (Fin 2) 𝕜 := !![1, 0; 0, w]
  have hdetD : D.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simpa [D] using hw0
  let d : GL (Fin 2) 𝕜 := Matrix.GeneralLinearGroup.mkOfDetNeZero D hdetD
  have hd : (d : Matrix (Fin 2) (Fin 2) 𝕜) = D := rfl
  refine ⟨d * h⁻¹, ?_, ?_, ?_⟩
  · rw [mul_smul, hz1, OnePoint.smul_some_eq_ite]
    simp [hd, D, hw0]
  · rw [mul_smul, ← hw_eq, OnePoint.smul_some_eq_ite]
    simp [hd, D, hw0]
  · rw [mul_smul, hz3, OnePoint.smul_infty_eq_self_iff]
    simp [hd, D]

/-- Sharp 3-transitivity of `GL (Fin 2) 𝕜` on `OnePoint 𝕜`: mapping any pairwise distinct
triple `(z₁, z₂, z₃)` to any pairwise distinct triple `(w₁, w₂, w₃)`. -/
theorem exists_gl2_triple_smul {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜]
    {z₁ z₂ z₃ w₁ w₂ w₃ : OnePoint 𝕜}
    (hz12 : z₁ ≠ z₂) (hz13 : z₁ ≠ z₃) (hz23 : z₂ ≠ z₃)
    (hw12 : w₁ ≠ w₂) (hw13 : w₁ ≠ w₃) (hw23 : w₂ ≠ w₃) :
    ∃ g : GL (Fin 2) 𝕜, g • z₁ = w₁ ∧ g • z₂ = w₂ ∧ g • z₃ = w₃ := by
  obtain ⟨g₁, hg₁1, hg₁2, hg₁3⟩ := exists_gl2_gauge_fix_zero_one hz12 hz13 hz23
  obtain ⟨g₂, hg₂1, hg₂2, hg₂3⟩ := exists_gl2_gauge_fix_zero_one hw12 hw13 hw23
  refine ⟨g₂⁻¹ * g₁, ?_, ?_, ?_⟩
  · rw [mul_smul, hg₁1, inv_smul_eq_iff, hg₂1]
  · rw [mul_smul, hg₁2, inv_smul_eq_iff, hg₂2]
  · rw [mul_smul, hg₁3, inv_smul_eq_iff, hg₂3]

end MobiusCovariance

section DolanGoddardPolynomial

/-- Gauge-fixed reduced scattering equations after sending the `(m + 1)`-st puncture
`z_m → ∞` (leaving `m = n - 1` finite coordinates `z : Fin m → 𝕜`). -/
def reducedScatteringEq {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {m : ℕ} (B : LinearMap.BilinForm 𝕜 V) (k : Fin (m + 1) → V) (z : Fin m → 𝕜)
    (a : Fin m) : 𝕜 :=
  ∑ b with b ≠ a, B (k a.castSucc) (k b.castSucc) / (z a - z b)

theorem reducedScatteringEq_def {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {m : ℕ} (B : LinearMap.BilinForm 𝕜 V) (k : Fin (m + 1) → V) (z : Fin m → 𝕜)
    (a : Fin m) :
    reducedScatteringEq B k z a =
      ∑ b with b ≠ a, B (k a.castSucc) (k b.castSucc) / (z a - z b) := by
  rw [reducedScatteringEq]

private lemma castSucc_tot_null {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {m : ℕ} (B : LinearMap.BilinForm 𝕜 V) {k : Fin (m + 1) → V}
    (hk_sum : ∑ i : Fin (m + 1), k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0) :
    B (∑ a : Fin m, k a.castSucc) (∑ a : Fin m, k a.castSucc) = 0 := by
  have hK : (∑ a : Fin m, k a.castSucc) = -k (Fin.last m) :=
    eq_neg_of_add_eq_zero_left ((Fin.sum_univ_castSucc k).symm.trans hk_sum)
  rw [hK, LinearMap.map_neg₂, map_neg, neg_neg, hk_null (Fin.last m)]

/-- Zeroth Ward identity for the reduced scattering equations: `∑ a, ℰ_a^{red} = 0`. -/
theorem sum_reducedScatteringEq_eq_zero {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {m : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    (k : Fin (m + 1) → V) (z : Fin m → 𝕜) :
    ∑ a : Fin m, reducedScatteringEq B k z a = 0 := by
  simp_rw [reducedScatteringEq_def]
  exact sum_ne_eq_zero_of_skew _ fun a b ↦ by
    rw [hB.eq (k a.castSucc) (k b.castSucc), ← neg_sub (z b) (z a), div_neg]

/-- First Ward identity for the reduced scattering equations: `∑ a, z_a ℰ_a^{red} = 0`. -/
theorem sum_mul_reducedScatteringEq_eq_zero {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {m : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (h2 : (2 : 𝕜) ≠ 0)
    {k : Fin (m + 1) → V} (hk_sum : ∑ i : Fin (m + 1), k i = 0)
    (hk_null : ∀ i, B (k i) (k i) = 0) {z : Fin m → 𝕜} (hz : Function.Injective z) :
    ∑ a : Fin m, z a * reducedScatteringEq B k z a = 0 := by
  simp_rw [reducedScatteringEq_def]
  exact sum_mul_ne_div_eq_zero hB h2 (castSucc_tot_null B hk_sum hk_null)
    (fun a ↦ hk_null a.castSucc) hz

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  rw [← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- Dolan–Goddard univariate polynomial `∑_a ℰ_a^{red} ∏_{b ≠ a} (X - z_b)`. -/
noncomputable def scatteringPoly {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {m : ℕ} (B : LinearMap.BilinForm 𝕜 V) (k : Fin (m + 1) → V) (z : Fin m → 𝕜) :
    Polynomial 𝕜 :=
  ∑ a : Fin m,
    Polynomial.C (reducedScatteringEq B k z a) *
      ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (z b))

theorem scatteringPoly_def {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {m : ℕ} (B : LinearMap.BilinForm 𝕜 V) (k : Fin (m + 1) → V) (z : Fin m → 𝕜) :
    scatteringPoly B k z =
      ∑ a : Fin m, Polynomial.C (reducedScatteringEq B k z a) *
        ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (z b)) := by
  rw [scatteringPoly]

/-- Pair-sum form of the Dolan–Goddard polynomial `scatteringPoly` (valid for symmetric `B` and
pairwise distinct `z`). -/
theorem scatteringPoly_eq_pair_sum {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {m : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    (k : Fin (m + 1) → V) {z : Fin m → 𝕜} (hz : Function.Injective z) :
    scatteringPoly B k z =
      ∑ a : Fin m, ∑ b ∈ Finset.Ioi a,
        Polynomial.C (B (k a.castSucc) (k b.castSucc)) *
          ∏ c ∈ (Finset.univ.erase a).erase b, (Polynomial.X - Polynomial.C (z c)) := by
  rw [scatteringPoly_def]
  let P (a : Fin m) : Polynomial 𝕜 :=
    ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (z b))
  have h1 :
      (∑ a : Fin m, Polynomial.C (reducedScatteringEq B k z a) * P a) =
        ∑ a : Fin m, ∑ b with b ≠ a,
          Polynomial.C (B (k a.castSucc) (k b.castSucc) / (z a - z b)) * P a :=
    Finset.sum_congr rfl fun a _ ↦ by rw [reducedScatteringEq_def, map_sum, Finset.sum_mul]
  rw [h1, sum_ne_eq_Ioi_add_swap]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have hne : a ≠ b := ne_of_lt (Finset.mem_Ioi.mp hb)
  have hPa : P a = (Polynomial.X - Polynomial.C (z b)) *
      ∏ c ∈ (Finset.univ.erase a).erase b, (Polynomial.X - Polynomial.C (z c)) :=
    (Finset.mul_prod_erase (Finset.univ.erase a) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)).symm
  have hPb : P b = (Polynomial.X - Polynomial.C (z a)) *
      ∏ c ∈ (Finset.univ.erase a).erase b, (Polynomial.X - Polynomial.C (z c)) := by
    rw [show (Finset.univ.erase a).erase b = (Finset.univ.erase b).erase a by
      ext c; simp [and_comm]]
    exact (Finset.mul_prod_erase (Finset.univ.erase b) _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩)).symm
  rw [hPa, hPb, hB.eq (k b.castSucc) (k a.castSucc),
    show z b - z a = -(z a - z b) by ring, div_neg, map_neg, ← mul_assoc, ← mul_assoc, ← add_mul,
    show Polynomial.C (B (k a.castSucc) (k b.castSucc) / (z a - z b)) *
        (Polynomial.X - Polynomial.C (z b)) +
      -Polynomial.C (B (k a.castSucc) (k b.castSucc) / (z a - z b)) *
        (Polynomial.X - Polynomial.C (z a)) =
      Polynomial.C (B (k a.castSucc) (k b.castSucc) / (z a - z b)) * Polynomial.C (z a - z b) by
      rw [map_sub]; ring,
    ← map_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr (hz.ne hne))]

private theorem prod_X_sub_C_coeff_card {𝕜 ι : Type*} [Field 𝕜] (s : Finset ι) (f : ι → 𝕜) :
    (∏ c ∈ s, (Polynomial.X - Polynomial.C (f c))).coeff s.card = 1 := by
  have hmonic : (∏ c ∈ s, (Polynomial.X - Polynomial.C (f c))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C (f c)
  rw [← Polynomial.natDegree_finsetProd_X_sub_C_eq_card s f]
  exact hmonic.leadingCoeff

/-- Degree bound `(scatteringPoly B k z).natDegree ≤ m - 3` for `3 ≤ m` (`4 ≤ n`), expressing
that two Möbius Ward identities cancel the top two powers `X^{m-1}` and `X^{m-2}`. -/
theorem scatteringPoly_natDegree_le {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {m : ℕ} (hm : 3 ≤ m) {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    (h2 : (2 : 𝕜) ≠ 0) {k : Fin (m + 1) → V} (hk_sum : ∑ i : Fin (m + 1), k i = 0)
    (hk_null : ∀ i, B (k i) (k i) = 0) {z : Fin m → 𝕜} (hz : Function.Injective z) :
    (scatteringPoly B k z).natDegree ≤ m - 3 := by
  rw [scatteringPoly_eq_pair_sum hB k hz]
  set Q := ∑ a : Fin m, ∑ b ∈ Finset.Ioi a,
    Polynomial.C (B (k a.castSucc) (k b.castSucc)) *
      ∏ c ∈ (Finset.univ.erase a).erase b, (Polynomial.X - Polynomial.C (z c))
  have hcard : ∀ a : Fin m, ∀ b ∈ Finset.Ioi a,
      ((Finset.univ.erase a).erase b).card = m - 2 := fun a b hb ↦ by
    have hmem := Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_Ioi.mp hb), Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_fin]; omega
  have hdeg_le : Q.natDegree ≤ m - 2 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ ↦
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun b hb ↦
        le_trans Polynomial.natDegree_mul_le (by
          rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
            hcard a b hb])
  have hcoeff : Q.coeff (m - 2) = 0 := by
    dsimp only [Q]; simp_rw [coeff_finset_sum, Polynomial.coeff_C_mul]
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ by
      rw [← hcard a b hb, prod_X_sub_C_coeff_card, mul_one]]
    exact sum_Ioi_bilin_eq_zero hB h2 (castSucc_tot_null B hk_sum hk_null)
      (fun a ↦ hk_null a.castSucc)
  by_cases hQ : Q = 0
  · rw [hQ, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · have hne : Q.natDegree ≠ m - 2 := fun heq ↦
      hQ (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, heq, hcoeff]))
    omega

/-- Evaluating `scatteringPoly` at `z a` extracts `ℰ_a^{red} * ∏_{b ≠ a} (z_a - z_b)`. -/
theorem scatteringPoly_eval {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {m : ℕ} (B : LinearMap.BilinForm 𝕜 V) (k : Fin (m + 1) → V) (z : Fin m → 𝕜) (a : Fin m) :
    (scatteringPoly B k z).eval (z a) =
      reducedScatteringEq B k z a * ∏ b ∈ Finset.univ.erase a, (z a - z b) := by
  rw [scatteringPoly_def, eval_finset_sum, Finset.sum_eq_single a]
  · simp [Polynomial.eval_prod]
  · intro b _ hba
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba.symm, Finset.mem_univ a⟩)
      (sub_self (z a)), mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- For pairwise distinct `z`, `scatteringPoly` vanishes iff all `m` reduced scattering
equations vanish. -/
theorem scatteringPoly_eq_zero_iff {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {m : ℕ} (B : LinearMap.BilinForm 𝕜 V) (k : Fin (m + 1) → V)
    {z : Fin m → 𝕜} (hz : Function.Injective z) :
    scatteringPoly B k z = 0 ↔ ∀ a : Fin m, reducedScatteringEq B k z a = 0 := by
  constructor
  · intro h a
    have hev : (scatteringPoly B k z).eval (z a) = 0 := by rw [h, Polynomial.eval_zero]
    rw [scatteringPoly_eval] at hev
    exact (mul_eq_zero.mp hev).resolve_right (Finset.prod_ne_zero_iff.mpr fun b hb ↦
      sub_ne_zero.mpr (hz.ne (Finset.mem_erase.mp hb).1.symm))
  · intro h; rw [scatteringPoly_def]; exact Finset.sum_eq_zero fun a _ ↦ by simp [h a]

/-- Vanishing of the `m - 2 = n - 3` interior reduced scattering equations (`a ≠ 0`,
`a ≠ m - 1`) implies vanishing of all `m` reduced scattering equations. -/
theorem forall_reducedScatteringEq_eq_zero_iff_interior {𝕜 : Type*} [Field 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] {m : ℕ} (hm : 2 ≤ m) {B : LinearMap.BilinForm 𝕜 V}
    (hB : B.IsSymm) (h2 : (2 : 𝕜) ≠ 0) {k : Fin (m + 1) → V}
    (hk_sum : ∑ i : Fin (m + 1), k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    {z : Fin m → 𝕜} (hz : Function.Injective z) :
    (∀ a : Fin m, reducedScatteringEq B k z a = 0) ↔
      (∀ a : Fin m, a.val ≠ 0 → a.val ≠ m - 1 → reducedScatteringEq B k z a = 0) := by
  refine ⟨fun h a _ _ ↦ h a, fun hint a ↦ ?_⟩
  let a₀ : Fin m := ⟨0, by omega⟩; let a₁ : Fin m := ⟨m - 1, by omega⟩
  have ha01 : a₀ ≠ a₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [a₀, a₁] at hv; omega
  have hpair : ∀ f : Fin m → 𝕜, (∀ b, b.val ≠ 0 → b.val ≠ m - 1 → f b = 0) →
      ∑ b : Fin m, f b = f a₀ + f a₁ := fun f hf ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ ({a₀, a₁} : Finset (Fin m))) fun b _ hb ↦
      hf b (fun hv ↦ hb (by simp [Fin.ext_iff, a₀, hv]))
        (fun hv ↦ hb (by simp [Fin.ext_iff, a₁, hv])), Finset.sum_pair ha01]
  have hsum0 : reducedScatteringEq B k z a₀ + reducedScatteringEq B k z a₁ = 0 := by
    rw [← hpair (reducedScatteringEq B k z) hint]; exact sum_reducedScatteringEq_eq_zero hB k z
  have hsum1 : z a₀ * reducedScatteringEq B k z a₀ + z a₁ * reducedScatteringEq B k z a₁ = 0 := by
    rw [← hpair (fun b ↦ z b * reducedScatteringEq B k z b)
      (fun b h0 h1 ↦ by rw [hint b h0 h1, mul_zero])]
    exact sum_mul_reducedScatteringEq_eq_zero hB h2 hk_sum hk_null hz
  have hE0 : reducedScatteringEq B k z a₀ = 0 := by
    rw [eq_neg_of_add_eq_zero_right hsum0] at hsum1
    exact (mul_eq_zero.mp (by linear_combination hsum1 :
      (z a₀ - z a₁) * reducedScatteringEq B k z a₀ = 0)).resolve_left
        (sub_ne_zero.mpr (hz.ne ha01))
  have hE1 : reducedScatteringEq B k z a₁ = 0 := by rwa [hE0, zero_add] at hsum0
  by_cases ha0 : a.val = 0; · convert hE0 using 2; exact Fin.ext ha0
  by_cases ha1 : a.val = m - 1; · convert hE1 using 2; exact Fin.ext ha1
  exact hint a ha0 ha1

/-- Equivalence between `scatteringPoly = 0` and the `m - 2 = n - 3` interior reduced
scattering equations (`2 ≤ m`). -/
theorem scatteringPoly_eq_zero_iff_interior {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {m : ℕ} (hm : 2 ≤ m) {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    (h2 : (2 : 𝕜) ≠ 0) {k : Fin (m + 1) → V} (hk_sum : ∑ i : Fin (m + 1), k i = 0)
    (hk_null : ∀ i, B (k i) (k i) = 0) {z : Fin m → 𝕜} (hz : Function.Injective z) :
    scatteringPoly B k z = 0 ↔
      (∀ a : Fin m, a.val ≠ 0 → a.val ≠ m - 1 → reducedScatteringEq B k z a = 0) :=
  (scatteringPoly_eq_zero_iff B k hz).trans
    (forall_reducedScatteringEq_eq_zero_iff_interior hm hB h2 hk_sum hk_null hz)

/-- The `s`-th Dolan–Goddard multivariate polynomial (`1 ≤ s ≤ r + 1`, `n = r + 4`) in the
`r + 1` gauge-fixed variables `x : Fin (r + 1) → 𝕜` (fixing `z_0 = 0`, `z_{r+2} = 1`,
`z_{r+3} = ∞`), obtained as the `X^{r + 1 - s}` coefficient of the gauge-fixed
Dolan–Goddard univariate polynomial. -/
noncomputable def dolanGoddardPoly {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {r : ℕ} (B : LinearMap.BilinForm 𝕜 V) (k : Fin (r + 4) → V)
    (s : ℕ) : MvPolynomial (Fin (r + 1)) 𝕜 :=
  ((∑ a : Fin (r + 3), ∑ b ∈ Finset.Ioi a,
    Polynomial.C (MvPolynomial.C (B (k a.castSucc) (k b.castSucc))) *
      ∏ c ∈ (Finset.univ.erase a).erase b,
        (Polynomial.X - Polynomial.C
          (Fin.cons (α := fun _ ↦ MvPolynomial (Fin (r + 1)) 𝕜) 0
            (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (r + 1)) 𝕜) MvPolynomial.X 1) c)))).coeff
    (r + 1 - s)

theorem dolanGoddardPoly_def {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {r : ℕ} (B : LinearMap.BilinForm 𝕜 V) (k : Fin (r + 4) → V) (s : ℕ) :
    dolanGoddardPoly B k s =
      ((∑ a : Fin (r + 3), ∑ b ∈ Finset.Ioi a,
        Polynomial.C (MvPolynomial.C (B (k a.castSucc) (k b.castSucc))) *
          ∏ c ∈ (Finset.univ.erase a).erase b,
            (Polynomial.X - Polynomial.C
              (Fin.cons (α := fun _ ↦ MvPolynomial (Fin (r + 1)) 𝕜) 0
                (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (r + 1)) 𝕜)
                  MvPolynomial.X 1) c)))).coeff
        (r + 1 - s) := by
  rw [dolanGoddardPoly]

private theorem coeff_prod_X_sub_C_totalDegree_le {𝕜 σ ι : Type*} [Field 𝕜]
    (s : Finset ι) (f : ι → MvPolynomial σ 𝕜) (hf : ∀ c ∈ s, (f c).totalDegree ≤ 1)
    (d : ℕ) :
    ((∏ c ∈ s, (Polynomial.X - Polynomial.C (f c))).coeff d).totalDegree ≤ s.card - d := by
  classical
  induction s using Finset.induction generalizing d with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, Nat.zero_sub]
    by_cases hd : d = 0
    · subst hd; simp [MvPolynomial.totalDegree_one]
    · rw [Polynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hd),
        MvPolynomial.totalDegree_zero]
  | insert c₀ s' hc₀ ih =>
    have hf' : ∀ c ∈ s', (f c).totalDegree ≤ 1 := fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have hc₀_deg : (f c₀).totalDegree ≤ 1 := hf c₀ (Finset.mem_insert_self c₀ s')
    rw [Finset.prod_insert hc₀, Finset.card_insert_of_notMem hc₀, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    rcases d with _ | d'
    · rw [Polynomial.coeff_X_mul_zero, zero_sub, MvPolynomial.totalDegree_neg]
      have h0 := ih hf' 0; rw [Nat.sub_zero] at h0
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · rw [Polynomial.coeff_X_mul]
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simpa using ih hf' d') ?_)
      by_cases hd' : s'.card < d' + 1
      · have hdegP : (∏ c ∈ s', (Polynomial.X - Polynomial.C (f c))).natDegree ≤ s'.card := by
          rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegP hd'), mul_zero,
          MvPolynomial.totalDegree_zero]
        exact Nat.zero_le _
      · have h1 := ih hf' (d' + 1)
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)

/-- Total-degree bound `(dolanGoddardPoly B k s).totalDegree ≤ s` for every `s`. -/
theorem dolanGoddardPoly_totalDegree_le {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {r : ℕ} (B : LinearMap.BilinForm 𝕜 V) (k : Fin (r + 4) → V) (s : ℕ) :
    (dolanGoddardPoly B k s).totalDegree ≤ s := by
  rw [dolanGoddardPoly_def]
  let Z : Fin (r + 3) → MvPolynomial (Fin (r + 1)) 𝕜 :=
    Fin.cons (α := fun _ ↦ MvPolynomial (Fin (r + 1)) 𝕜) 0
      (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (r + 1)) 𝕜) MvPolynomial.X 1)
  have hZ : ∀ c : Fin (r + 3), (Z c).totalDegree ≤ 1 := Fin.cases
    (by simp [Z, MvPolynomial.totalDegree_zero])
    (Fin.lastCases (by simp [Z, MvPolynomial.totalDegree_one])
      (fun j ↦ by simp [Z, MvPolynomial.totalDegree_X]))
  simp_rw [coeff_finset_sum, Polynomial.coeff_C_mul]
  refine MvPolynomial.totalDegree_finsetSum_le fun a _ ↦
    MvPolynomial.totalDegree_finsetSum_le fun b hb ↦
      le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hmem := Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_Ioi.mp hb), Finset.mem_univ b⟩
  have hcard : ((Finset.univ.erase a).erase b).card = r + 1 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_fin]; omega
  have hdeg := coeff_prod_X_sub_C_totalDegree_le ((Finset.univ.erase a).erase b)
    Z (fun c _ ↦ hZ c) (r + 1 - s)
  rw [hcard] at hdeg; dsimp only [Z] at hdeg; omega

/-- Evaluating `dolanGoddardPoly B k s` at `x : Fin (r + 1) → 𝕜` recovers the `(r + 1 - s)`-th
coefficient of `scatteringPoly` on `Fin.cons 0 (Fin.snoc x 1)`. -/
theorem dolanGoddardPoly_eval_eq_scatteringPoly_coeff {𝕜 : Type*} [Field 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] {r : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    (k : Fin (r + 4) → V) {x : Fin (r + 1) → 𝕜}
    (hx : Function.Injective (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1)))
    (s : ℕ) :
    MvPolynomial.eval x (dolanGoddardPoly B k s) =
      (scatteringPoly B k (Fin.cons (α := fun _ ↦ 𝕜) 0
        (Fin.snoc (α := fun _ ↦ 𝕜) x 1))).coeff (r + 1 - s) := by
  rw [dolanGoddardPoly_def, scatteringPoly_eq_pair_sum hB k hx]
  let Z : Fin (r + 3) → MvPolynomial (Fin (r + 1)) 𝕜 :=
    Fin.cons (α := fun _ ↦ MvPolynomial (Fin (r + 1)) 𝕜) 0
      (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (r + 1)) 𝕜) MvPolynomial.X 1)
  have hZe : ∀ c : Fin (r + 3),
      MvPolynomial.eval x (Z c) =
        Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1) c :=
    Fin.cases (by simp [Z]) (Fin.lastCases (by simp [Z]) (fun j ↦ by simp [Z]))
  have hmap :
      (∑ a : Fin (r + 3), ∑ b ∈ Finset.Ioi a,
        Polynomial.C (MvPolynomial.C (B (k a.castSucc) (k b.castSucc))) *
          ∏ c ∈ (Finset.univ.erase a).erase b, (Polynomial.X - Polynomial.C (Z c))).map
        (MvPolynomial.eval x) =
        ∑ a : Fin (r + 3), ∑ b ∈ Finset.Ioi a,
          Polynomial.C (B (k a.castSucc) (k b.castSucc)) *
            ∏ c ∈ (Finset.univ.erase a).erase b,
              (Polynomial.X - Polynomial.C (Fin.cons (α := fun _ ↦ 𝕜) 0
                (Fin.snoc (α := fun _ ↦ 𝕜) x 1) c)) := by
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_X, MvPolynomial.eval_C, hZe]
  rw [← hmap, Polynomial.coeff_map]

/-- Equivalence between `scatteringPoly = 0` on `Fin.cons 0 (Fin.snoc x 1)` and the simultaneous
vanishing of all `r + 1 = n - 3` Dolan–Goddard polynomials (`1 ≤ s ≤ r + 1`). -/
theorem scatteringPoly_eq_zero_iff_dolanGoddardPoly {𝕜 : Type*} [Field 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] {r : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    (h2 : (2 : 𝕜) ≠ 0) {k : Fin (r + 4) → V} (hk_sum : ∑ i : Fin (r + 4), k i = 0)
    (hk_null : ∀ i, B (k i) (k i) = 0) {x : Fin (r + 1) → 𝕜}
    (hx : Function.Injective (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1))) :
    scatteringPoly B k (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1)) = 0 ↔
      ∀ s ∈ Finset.Icc 1 (r + 1), MvPolynomial.eval x (dolanGoddardPoly B k s) = 0 := by
  refine ⟨fun h s _ ↦ ?_, fun h ↦ ?_⟩
  · rw [dolanGoddardPoly_eval_eq_scatteringPoly_coeff hB k hx s, h, Polynomial.coeff_zero]
  · ext d; rw [Polynomial.coeff_zero]
    by_cases hd : d ≤ r
    · have hev := h (r + 1 - d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rwa [dolanGoddardPoly_eval_eq_scatteringPoly_coeff hB k hx (r + 1 - d),
        show r + 1 - (r + 1 - d) = d by omega] at hev
    · have hdeg := scatteringPoly_natDegree_le (m := r + 3) (by omega) hB h2 hk_sum hk_null hx
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem dolanGoddardPoly_bezout_prod (r : ℕ) :
    (∏ s ∈ Finset.Icc 1 (r + 1), s) = (r + 1).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    conv_rhs => rw [Nat.factorial_succ, mul_comm]

private lemma exists_submatrix_det_ne_zero_of_det_ne_zero {K : Type*} [Field K] {M s : ℕ}
    (hs : s ≤ M) (A : Matrix (Fin M) (Fin M) K) (hdet : A.det ≠ 0) :
    ∃ col : Fin s ↪ Fin M,
      (Matrix.of fun (i j : Fin s) ↦ A ⟨j.1, by omega⟩ (col i)).det ≠ 0 := by
  classical
  have hrow_li : LinearIndependent K (fun r : Fin M ↦ A r) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let emb : Fin s ↪ Fin M := ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let B : Matrix (Fin s) (Fin M) K := Matrix.of fun j c ↦ A (emb j) c
  have hB_row_li : LinearIndependent K (fun j : Fin s ↦ B j) := hrow_li.comp emb emb.injective
  have hB_surj : Function.Surjective B.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    have hrank : B.rank = s := by
      have hli_rank := B.rank_eq_finrank_span_row
      have hrow_eq : B.row = fun j : Fin s ↦ B j := rfl
      rw [hli_rank, hrow_eq, finrank_span_eq_card hB_row_li, Fintype.card_fin]
    have hfin : Module.finrank K (LinearMap.range B.mulVecLin) =
        Module.finrank K (Fin s → K) := by
      rw [Module.finrank_fin_fun]
      exact hrank
    exact Submodule.eq_top_of_finrank_eq hfin
  have hspan_cols : Submodule.span K (Set.range (fun c : Fin M ↦ B.col c)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨v, hv⟩ := hB_surj y
    rw [← hv]
    have hmul : B.mulVecLin v = ∑ c : Fin M, v c • B.col c := by
      ext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
    exists_linearIndependent K (Set.range (fun c : Fin M ↦ B.col c))
  have hI_top : Submodule.span K I = ⊤ := hI_span.trans hspan_cols
  let b : Module.Basis I K (Fin s → K) :=
    Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_top])
  have _ : Finite I := Module.Finite.finite_basis b
  have hI_card : Nat.card I = s := by
    have := Module.finrank_eq_nat_card_basis b
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let eI : Fin s ≃ I := (Finite.equivFinOfCardEq hI_card).symm
  have hpick : ∀ i : Fin s, ∃ c : Fin M, B.col c = (eI i).1 := fun i ↦ hI_sub (eI i).2
  choose f hf using hpick
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    apply eI.injective
    apply Subtype.ext
    rw [← hf i₁, ← hf i₂, hEq]
  let col : Fin s ↪ Fin M := ⟨f, hf_inj⟩
  refine ⟨col, ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  have _ : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  have hli_cols : LinearIndependent K
      (Matrix.of fun (i j : Fin s) ↦ B j (col i)).row := by
    have hfun : (Matrix.of fun (i j : Fin s) ↦ B j (col i)).row =
        (fun i : Fin s ↦ (eI i).1) := by
      funext i j
      exact congrFun (hf i) j
    rw [hfun]
    exact hI_li.comp eI eI.injective
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli_cols)).ne_zero

private lemma ringKrullDim_localizationAway_quotient_le_of_jacobianDet_mul
    {𝕜 : Type*} [Field 𝕜] {M : ℕ}
    (G : Fin M → MvPolynomial (Fin M) 𝕜) (extra : MvPolynomial (Fin M) 𝕜) :
    let u : MvPolynomial (Fin M) 𝕜 :=
      (Matrix.of fun (i j : Fin M) ↦ MvPolynomial.pderiv j (G i)).det * extra
    ∀ s : Fin (M + 1),
      ringKrullDim (Localization.Away u ⧸ Ideal.span (Set.range fun i : Fin s.1 ↦
        algebraMap (MvPolynomial (Fin M) 𝕜) (Localization.Away u) (G ⟨i.1, by omega⟩))) ≤
        ((M - s.1 : ℕ) : WithBot ℕ∞) := by
  classical
  intro u s
  let jacDet : MvPolynomial (Fin M) 𝕜 :=
    (Matrix.of fun (i j : Fin M) ↦ MvPolynomial.pderiv j (G i)).det
  let R := MvPolynomial (Fin M) 𝕜
  let L := Localization.Away u
  let gs : Fin s.1 → R := fun i ↦ G ⟨i.1, by omega⟩
  let I : Ideal R := Ideal.span (Set.range gs)
  let S := R ⧸ I
  let IL : Ideal L := I.map (algebraMap R L)
  have hIL_eq : Ideal.span (Set.range fun i : Fin s.1 ↦ algebraMap R L (gs i)) = IL := by
    change Ideal.span (Set.range (algebraMap R L ∘ gs)) = (Ideal.span (Set.range gs)).map _
    rw [Ideal.map_span, Set.range_comp]
  rw [hIL_eq, ringKrullDim_le_iff_height_le]
  intro P hP
  let uS : S := Ideal.Quotient.mk I u
  let _ : Algebra S (L ⧸ IL) := Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map)
  have _ : IsLocalization.Away uS (L ⧸ IL) := IsLocalization.Away.quotient u I
  let P₀ : Ideal S := P.under S
  have hP₀_prime : P₀.IsPrime := Ideal.IsPrime.comap _
  have huS_notMem : uS ∉ P₀ := by
    intro hmem
    have hunit : IsUnit (algebraMap S (L ⧸ IL) uS) :=
      IsLocalization.Away.algebraMap_isUnit uS
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hmem hunit)
  let q : Ideal R := P₀.comap (Ideal.Quotient.mk I)
  have _ : q.IsPrime := Ideal.IsPrime.comap _
  have hu_notMem : u ∉ q := huS_notMem
  have hjac_notMem_q : jacDet ∉ q := fun hmem ↦ hu_notMem (q.mul_mem_right extra hmem)
  let κ := FractionRing (R ⧸ q)
  let φ : R →+* κ := (algebraMap (R ⧸ q) κ).comp (Ideal.Quotient.mk q)
  have hφ_ker : ∀ r : R, φ r = 0 ↔ r ∈ q := fun r ↦ by
    simp only [φ, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ q) κ),
      Ideal.Quotient.eq_zero_iff_mem]
  let A : Matrix (Fin M) (Fin M) κ := Matrix.of fun i j ↦ φ (MvPolynomial.pderiv j (G i))
  have hA_det : A.det ≠ 0 := by
    have hmap : A.det = φ jacDet := by
      change (Matrix.of fun i j ↦ φ (MvPolynomial.pderiv j (G i))).det =
        φ (Matrix.of fun i j ↦ MvPolynomial.pderiv j (G i)).det
      rw [RingHom.map_det]
      rfl
    rw [hmap]
    exact mt (hφ_ker jacDet).mp hjac_notMem_q
  obtain ⟨col, hcol_det⟩ :=
    exists_submatrix_det_ne_zero_of_det_ne_zero (Nat.lt_succ_iff.mp s.2) A hA_det
  let minor : MvPolynomial (Fin M) 𝕜 :=
    (Matrix.of fun i j ↦ MvPolynomial.pderiv (col i) (gs j)).det
  have hminor_notMem : minor ∉ q := by
    have hmap : φ minor =
        (Matrix.of fun (i j : Fin s.1) ↦ A ⟨j.1, by omega⟩ (col i)).det := by
      rw [RingHom.map_det]
      rfl
    intro hmem
    exact hcol_det (hmap.symm.trans ((hφ_ker _).mpr hmem))
  let pres := Algebra.PreSubmersivePresentation.naive (R := 𝕜) (v := gs) col col.injective
  have hjac_eq : pres.jacobian = Ideal.Quotient.mk I minor := by
    rw [pres.jacobian_eq_jacobiMatrix_det]
    have hmat : pres.jacobiMatrix =
        Matrix.of fun i j ↦ MvPolynomial.pderiv (col i) (gs j) :=
      Matrix.ext fun i j ↦
        Algebra.PreSubmersivePresentation.jacobiMatrix_naive
          (R := 𝕜) (v := gs) col col.injective _ _ i j
    rw [hmat]
    change algebraMap pres.Ring S minor = Ideal.Quotient.mk I minor
    rw [pres.algebraMap_eq]
    have haeval : MvPolynomial.aeval pres.val = Ideal.Quotient.mkₐ 𝕜 I := by
      ext j
      simp only [MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rfl
    exact AlgHom.congr_fun haeval minor
  have hjac_notMem : pres.jacobian ∉ P₀ := by
    rw [hjac_eq]
    exact hminor_notMem
  have hdim_pres : pres.dimension = M - s.1 := by
    simp [Algebra.Presentation.dimension]
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension (M - s.1) 𝕜
      (Localization.Away pres.jacobian) := by
    rw [← hdim_pres]
    exact pres.isStandardSmoothOfRelativeDimension_localizationAway
      (Localization.Away pres.jacobian)
  have hdisj : Disjoint (Submonoid.powers pres.jacobian : Set S) (P₀ : Set S) := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  let P₁ : Ideal (Localization.Away pres.jacobian) :=
    P₀.map (algebraMap S (Localization.Away pres.jacobian))
  have hP₁_prime : P₁.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ P₀ hP₀_prime hdisj
  have _ : Nontrivial (Localization.Away pres.jacobian) := ⟨⟨0, 1, fun h01 ↦
    hP₁_prime.ne_top (Ideal.eq_top_of_isUnit_mem P₁ (h01 ▸ P₁.zero_mem) isUnit_one)⟩⟩
  have hht1 : P.height = P₀.height :=
    (IsLocalization.height_under (Submonoid.powers uS) P).symm
  have hht2 : P₁.height = P₀.height :=
    IsLocalization.height_map_of_disjoint (Submonoid.powers pres.jacobian) P₀ hdisj
  have hht3 : (P₁.height : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away pres.jacobian) :=
    Ideal.height_le_ringKrullDim_of_ne_top hP₁_prime.ne_top
  have hdim_smooth :
      ringKrullDim (Localization.Away pres.jacobian) = ((M - s.1 : ℕ) : WithBot ℕ∞) :=
    TauCeti.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension 𝕜 (M - s.1)
  have hht_le : (P.height : WithBot ℕ∞) ≤ ((M - s.1 : ℕ) : WithBot ℕ∞) := by
    rw [hht1, ← hht2]
    exact hht3.trans_eq hdim_smooth
  exact_mod_cast hht_le

private theorem card_commonZeros_away_le_prod_field {𝕜 : Type*} [Field 𝕜] {M : ℕ}
    (G : Fin M → MvPolynomial (Fin M) 𝕜) (extra : MvPolynomial (Fin M) 𝕜) (δ : Fin M → ℕ)
    (hdeg : ∀ k, (G k).totalDegree ≤ δ k) (S : Set (Fin M → 𝕜))
    (hS : ∀ x ∈ S, (∀ k, MvPolynomial.eval x (G k) = 0) ∧
      MvPolynomial.eval x
        ((Matrix.of fun k l ↦ MvPolynomial.pderiv l (G k)).det * extra) ≠ 0) :
    Finite S ∧ Nat.card S ≤ ∏ k : Fin M, δ k := by
  classical
  let u : MvPolynomial (Fin M) 𝕜 :=
    (Matrix.of fun k l ↦ MvPolynomial.pderiv l (G k)).det * extra
  let R := MvPolynomial (Fin M) 𝕜
  let L := Localization.Away u
  let IL : Ideal L := Ideal.span (Set.range fun k : Fin M ↦ algebraMap R L (G k))
  let A := L ⧸ IL
  have hdim_all := ringKrullDim_localizationAway_quotient_le_of_jacobianDet_mul G extra
  have hbezout : Nat.card (minimalPrimes A) ≤ ∏ k : Fin M, δ k :=
    card_minimalPrimes_le_bezout (M := M) (t := M) le_rfl u G δ hdeg hdim_all
  have hdimA : ringKrullDim A ≤ (0 : WithBot ℕ∞) := by
    have hlast := hdim_all (Fin.last M)
    simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero] at hlast
    exact hlast
  let evL : S → (L →+* 𝕜) := fun x ↦
    IsLocalization.Away.lift u (g := MvPolynomial.eval x.1)
      (isUnit_iff_ne_zero.mpr (hS x.1 x.2).2)
  let evA : S → (A →+* 𝕜) := fun x ↦
    Ideal.Quotient.lift IL (evL x) fun y hy ↦ by
      have hker : IL ≤ RingHom.ker (evL x) := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        change evL x (algebraMap R L (G k)) = 0
        rw [IsLocalization.Away.lift_eq]
        exact (hS x.1 x.2).1 k
      exact hker hy
  let φ : S → minimalPrimes A := fun x ↦
    ⟨RingHom.ker (evA x), by
      have hsurj : Function.Surjective (evA x) := fun r ↦
        ⟨Ideal.Quotient.mk IL (algebraMap R L (MvPolynomial.C r)), by
          change evL x (algebraMap R L (MvPolynomial.C r)) = r
          rw [IsLocalization.Away.lift_eq, MvPolynomial.eval_C]⟩
      have hmax : (RingHom.ker (evA x)).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective (evA x) hsurj
      refine ⟨⟨hmax.isPrime, bot_le⟩, fun Q hQ hle ↦ ?_⟩
      have hht0 : (RingHom.ker (evA x)).height = 0 := by
        have hle0 : ((RingHom.ker (evA x)).height : WithBot ℕ∞) ≤ 0 :=
          (Ideal.height_le_ringKrullDim_of_ne_top hmax.ne_top).trans hdimA
        have hle0' : (RingHom.ker (evA x)).height ≤ 0 := by exact_mod_cast hle0
        exact le_antisymm hle0' bot_le
      by_contra hnotle
      have hlt : Q < RingHom.ker (evA x) := lt_of_le_of_ne hle fun hEq ↦ hnotle hEq.ge
      have _ : Q.IsPrime := hQ.1
      have _ : (RingHom.ker (evA x)).IsPrime := hmax.isPrime
      have h1 : Q.height < (RingHom.ker (evA x)).height :=
        Ideal.height_strict_mono_of_isPrime hlt
      rw [hht0] at h1
      exact not_lt_bot h1⟩
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ hEq
    have hker_eq : RingHom.ker (evA x₁) = RingHom.ker (evA x₂) := congrArg Subtype.val hEq
    apply Subtype.ext
    funext r
    let p : R := MvPolynomial.X r - MvPolynomial.C (x₁.1 r)
    have hmem1 : Ideal.Quotient.mk IL (algebraMap R L p) ∈ RingHom.ker (evA x₁) := by
      change evL x₁ (algebraMap R L p) = 0
      rw [IsLocalization.Away.lift_eq]
      simp [p]
    have hmem2 : Ideal.Quotient.mk IL (algebraMap R L p) ∈ RingHom.ker (evA x₂) :=
      hker_eq ▸ hmem1
    change evL x₂ (algebraMap R L p) = 0 at hmem2
    rw [IsLocalization.Away.lift_eq] at hmem2
    simp only [p, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hmem2
    exact hmem2.symm
  have _ : Finite (minimalPrimes A) := by
    have _ : IsNoetherianRing L := IsLocalization.isNoetherianRing (.powers u) L inferInstance
    have _ : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing IL
    exact minimalPrimes.finite_of_isNoetherianRing A
  exact ⟨Finite.of_injective φ hφ_inj, (Nat.card_le_card_of_injective φ hφ_inj).trans hbezout⟩

/-- Bézout upper bound `(r + 1)! = (n - 3)!` on the common zeros of the `r + 1` Dolan–Goddard
polynomials when their Jacobian determinant does not vanish on the common zero locus. -/
theorem dolanGoddardPoly_card_commonZeros_le {𝕜 : Type*} [Field 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] {r : ℕ} (B : LinearMap.BilinForm 𝕜 V)
    (k : Fin (r + 4) → V)
    (hdet : ∀ x ∈ TauCeti.affineZeroLocus
      (fun s : Fin (r + 1) ↦ dolanGoddardPoly B k (s.val + 1)),
      MvPolynomial.eval x (Matrix.of fun s t ↦
        MvPolynomial.pderiv t (dolanGoddardPoly B k (s.val + 1))).det ≠ 0) :
    Finite (TauCeti.affineZeroLocus
      (fun s : Fin (r + 1) ↦ dolanGoddardPoly B k (s.val + 1))) ∧
      Nat.card (TauCeti.affineZeroLocus
        (fun s : Fin (r + 1) ↦ dolanGoddardPoly B k (s.val + 1))) ≤
        (r + 1).factorial := by
  let G : Fin (r + 1) → MvPolynomial (Fin (r + 1)) 𝕜 :=
    fun s ↦ dolanGoddardPoly B k (s.val + 1)
  have hbound := card_commonZeros_away_le_prod_field G 1 (fun s ↦ s.val + 1)
    (fun s ↦ dolanGoddardPoly_totalDegree_le B k (s.val + 1))
    (TauCeti.affineZeroLocus G) fun x hx ↦ ⟨TauCeti.mem_affineZeroLocus.mp hx, by
      simpa [G] using hdet x hx⟩
  have hprod : (∏ s : Fin (r + 1), (s.val + 1)) = (r + 1).factorial := by
    rw [← dolanGoddardPoly_bezout_prod r]
    refine Finset.prod_bij (fun s _ ↦ s.val + 1)
      (fun s _ ↦ Finset.mem_Icc.mpr ⟨by omega, s.isLt⟩)
      (fun a _ b _ h ↦ Fin.ext (by omega))
      (fun m hm ↦ ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩,
        Finset.mem_univ _, Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1⟩)
      (fun _ _ ↦ rfl)
  exact ⟨hbound.1, hbound.2.trans_eq hprod⟩

/-- General-`n` affine Bézout upper bound `(r + 1)! = (n - 3)!` on gauge-fixed scattering
equation solutions `Fin.cons 0 (Fin.snoc x 1)` over any field `𝕜` with `2 ≠ 0` when the
Dolan–Goddard Jacobian determinant is nonzero at every distinct-puncture solution. -/
theorem card_reducedScatteringEq_le_factorial {𝕜 : Type*} [Field 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (h2 : (2 : 𝕜) ≠ 0) {r : ℕ}
    {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin (r + 4) → V}
    (hk_sum : ∑ i : Fin (r + 4), k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    (hjac : ∀ x : Fin (r + 1) → 𝕜,
      Function.Injective (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1)) →
      (∀ a : Fin (r + 3), reducedScatteringEq B k
        (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1)) a = 0) →
      MvPolynomial.eval x (Matrix.of fun s t ↦
        MvPolynomial.pderiv t (dolanGoddardPoly B k (s.val + 1))).det ≠ 0) :
    Finite {x : Fin (r + 1) → 𝕜 //
        Function.Injective (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1)) ∧
          ∀ a : Fin (r + 3), reducedScatteringEq B k
            (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1)) a = 0} ∧
      Nat.card {x : Fin (r + 1) → 𝕜 //
        Function.Injective (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1)) ∧
          ∀ a : Fin (r + 3), reducedScatteringEq B k
            (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1)) a = 0} ≤
        (r + 1).factorial := by
  let G : Fin (r + 1) → MvPolynomial (Fin (r + 1)) 𝕜 :=
    fun s ↦ dolanGoddardPoly B k (s.val + 1)
  let Z : Fin (r + 3) → MvPolynomial (Fin (r + 1)) 𝕜 :=
    Fin.cons (α := fun _ ↦ MvPolynomial (Fin (r + 1)) 𝕜) 0
      (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (r + 1)) 𝕜) MvPolynomial.X 1)
  let extra : MvPolynomial (Fin (r + 1)) 𝕜 :=
    ∏ a : Fin (r + 3), ∏ b ∈ Finset.Ioi a, (Z a - Z b)
  let S : Set (Fin (r + 1) → 𝕜) :=
    {x | Function.Injective (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1)) ∧
      ∀ a : Fin (r + 3), reducedScatteringEq B k
        (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1)) a = 0}
  have hS : ∀ x ∈ S, (∀ s : Fin (r + 1), MvPolynomial.eval x (G s) = 0) ∧
      MvPolynomial.eval x
        ((Matrix.of fun s t ↦ MvPolynomial.pderiv t (G s)).det * extra) ≠ 0 := by
    rintro x ⟨hx_inj, hx_red⟩
    have hx_int : ∀ a : Fin (r + 3), a.val ≠ 0 → a.val ≠ r + 3 - 1 →
        reducedScatteringEq B k
          (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1)) a = 0 :=
      fun a _ _ ↦ hx_red a
    have hpoly : scatteringPoly B k
        (Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1)) = 0 :=
      (scatteringPoly_eq_zero_iff_interior (m := r + 3) (by omega) hB h2 hk_sum hk_null
        hx_inj).mpr hx_int
    have hdg := (scatteringPoly_eq_zero_iff_dolanGoddardPoly hB h2 hk_sum hk_null hx_inj).mp hpoly
    have hZe : ∀ c : Fin (r + 3), MvPolynomial.eval x (Z c) =
        Fin.cons (α := fun _ ↦ 𝕜) 0 (Fin.snoc (α := fun _ ↦ 𝕜) x 1) c :=
      Fin.cases (by simp [Z]) (Fin.lastCases (by simp [Z]) (fun j ↦ by simp [Z]))
    have hextra : MvPolynomial.eval x extra ≠ 0 := by
      simp only [extra, map_prod, map_sub, hZe]
      rw [Finset.prod_ne_zero_iff]
      intro a _
      rw [Finset.prod_ne_zero_iff]
      intro b hb
      exact sub_ne_zero.mpr (hx_inj.ne (ne_of_lt (Finset.mem_Ioi.mp hb)))
    refine ⟨fun s ↦ hdg (s.val + 1) (Finset.mem_Icc.mpr ⟨by omega, s.isLt⟩), ?_⟩
    rw [map_mul]
    exact mul_ne_zero (hjac x hx_inj hx_red) hextra
  have hbound := card_commonZeros_away_le_prod_field G extra (fun s ↦ s.val + 1)
    (fun s ↦ dolanGoddardPoly_totalDegree_le B k (s.val + 1)) S hS
  have hprod : (∏ s : Fin (r + 1), (s.val + 1)) = (r + 1).factorial := by
    rw [← dolanGoddardPoly_bezout_prod r]
    refine Finset.prod_bij (fun s _ ↦ s.val + 1)
      (fun s _ ↦ Finset.mem_Icc.mpr ⟨by omega, s.isLt⟩)
      (fun a _ b _ h ↦ Fin.ext (by omega))
      (fun m hm ↦ ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩,
        Finset.mem_univ _, Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1⟩)
      (fun _ _ ↦ rfl)
  exact ⟨hbound.1, hbound.2.trans_eq hprod⟩

/-- Exact `n = 4` (`m = 3`, `(4 - 3)! = 1`) uniqueness of the gauge-fixed scattering equation
solution `x = -(k_0 · k_1) / (k_0 · k_2)` for nondegenerate massless kinematics. -/
theorem existsUnique_reducedScatteringEq_four {𝕜 : Type*} [Field 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    (h2 : (2 : 𝕜) ≠ 0) {k : Fin 4 → V} (hk_sum : ∑ i : Fin 4, k i = 0)
    (hk_null : ∀ i, B (k i) (k i) = 0) (h01 : B (k 0) (k 1) ≠ 0)
    (h12 : B (k 1) (k 2) ≠ 0) (h02 : B (k 0) (k 2) ≠ 0) :
    ∃! x : 𝕜, x ≠ 0 ∧ x ≠ 1 ∧ ∀ a : Fin 3, reducedScatteringEq B k ![0, x, 1] a = 0 := by
  have hsum_k : B (k 0) (k 1) + B (k 1) (k 2) + B (k 0) (k 2) = 0 := by
    have htot := sum_Ioi_bilin_eq_zero hB h2 (castSucc_tot_null B hk_sum hk_null)
      (fun a : Fin 3 ↦ hk_null a.castSucc)
    rw [Fin.sum_univ_three, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
      show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide,
      Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty] at htot
    change B (k 0) (k 1) + B (k 0) (k 2) + B (k 1) (k 2) + 0 = 0 at htot
    linear_combination htot
  let x₀ : 𝕜 := -(B (k 0) (k 1)) / B (k 0) (k 2)
  have hx0_ne0 : x₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr h01) h02
  have hx0_ne1 : x₀ ≠ 1 := fun h1 ↦ h12 <| by
    dsimp only [x₀] at h1; rw [div_eq_one_iff_eq h02] at h1; linear_combination hsum_k + h1
  have hinj : Function.Injective ![0, x₀, 1] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> first
      | rfl | exact absurd hij hx0_ne0 | exact absurd hij.symm hx0_ne0
      | exact absurd hij hx0_ne1 | exact absurd hij.symm hx0_ne1
      | exact absurd hij zero_ne_one | exact absurd hij.symm zero_ne_one
  refine ⟨x₀, ⟨hx0_ne0, hx0_ne1, ?_⟩, fun x ⟨hx0, _, hred⟩ ↦ ?_⟩
  · refine (forall_reducedScatteringEq_eq_zero_iff_interior (m := 3) (by omega) hB h2 hk_sum
      hk_null hinj).mpr fun a ha0 ha2 ↦ ?_
    have ha1 : a = 1 := by omega
    subst ha1
    rw [reducedScatteringEq_def, show (Finset.univ.filter (· ≠ (1 : Fin 3))) = {0, 2} by decide,
      Finset.sum_pair (by decide)]
    change B (k 1) (k 0) / (x₀ - 0) + B (k 1) (k 2) / (x₀ - 1) = 0
    have h1x : x₀ - 1 = B (k 1) (k 2) / B (k 0) (k 2) := by
      dsimp only [x₀]; field_simp; linear_combination -hsum_k
    rw [hB.eq (k 1) (k 0), sub_zero, h1x]; dsimp only [x₀]; field_simp; ring
  · have h0 := hred 0
    rw [reducedScatteringEq_def, show (Finset.univ.filter (· ≠ (0 : Fin 3))) = {1, 2} by decide,
      Finset.sum_pair (by decide)] at h0
    change B (k 0) (k 1) / (0 - x) + B (k 0) (k 2) / (0 - 1) = 0 at h0
    dsimp only [x₀]; field_simp at h0 ⊢; linear_combination -h0

private lemma fivePoint_mandelstam_relations {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (h2 : (2 : 𝕜) ≠ 0)
    {k : Fin 5 → V} (hk_sum : ∑ i : Fin 5, k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0) :
    B (k 0) (k 1) + B (k 0) (k 2) + B (k 0) (k 3) + B (k 0) (k 4) = 0 ∧
      B (k 0) (k 1) + B (k 1) (k 2) + B (k 1) (k 3) + B (k 1) (k 4) = 0 ∧
      B (k 0) (k 2) + B (k 1) (k 2) + B (k 2) (k 3) + B (k 2) (k 4) = 0 ∧
      B (k 0) (k 3) + B (k 1) (k 3) + B (k 2) (k 3) + B (k 3) (k 4) = 0 ∧
      B (k 0) (k 4) + B (k 1) (k 4) + B (k 2) (k 4) + B (k 3) (k 4) = 0 ∧
      B (k 0) (k 1) + B (k 0) (k 2) + B (k 0) (k 3) + B (k 0) (k 4) +
        B (k 1) (k 2) + B (k 1) (k 3) + B (k 1) (k 4) +
        B (k 2) (k 3) + B (k 2) (k 4) + B (k 3) (k 4) = 0 := by
  have hrow : ∀ i : Fin 5, ∑ j : Fin 5, B (k i) (k j) = 0 := fun i ↦ by
    rw [← map_sum, hk_sum, map_zero]
  have hsym := fun i j : Fin 5 ↦ hB.eq (k i) (k j)
  have hr0 : B (k 0) (k 1) + B (k 0) (k 2) + B (k 0) (k 3) + B (k 0) (k 4) = 0 := by
    simpa [Fin.sum_univ_five, hk_null 0] using hrow 0
  have hr1 : B (k 0) (k 1) + B (k 1) (k 2) + B (k 1) (k 3) + B (k 1) (k 4) = 0 := by
    simpa [Fin.sum_univ_five, hk_null 1, hsym 1 0] using hrow 1
  have hr2 : B (k 0) (k 2) + B (k 1) (k 2) + B (k 2) (k 3) + B (k 2) (k 4) = 0 := by
    simpa [Fin.sum_univ_five, hk_null 2, hsym 2 0, hsym 2 1] using hrow 2
  have hr3 : B (k 0) (k 3) + B (k 1) (k 3) + B (k 2) (k 3) + B (k 3) (k 4) = 0 := by
    simpa [Fin.sum_univ_five, hk_null 3, hsym 3 0, hsym 3 1, hsym 3 2] using hrow 3
  have hr4 : B (k 0) (k 4) + B (k 1) (k 4) + B (k 2) (k 4) + B (k 3) (k 4) = 0 := by
    simpa [Fin.sum_univ_five, hk_null 4, hsym 4 0, hsym 4 1, hsym 4 2, hsym 4 3] using hrow 4
  have hsum :
      B (k 0) (k 1) + B (k 0) (k 2) + B (k 0) (k 3) + B (k 0) (k 4) +
        B (k 1) (k 2) + B (k 1) (k 3) + B (k 1) (k 4) +
        B (k 2) (k 3) + B (k 2) (k 4) + B (k 3) (k 4) = 0 :=
    (mul_eq_zero.mp (by linear_combination hr0 + hr1 + hr2 + hr3 + hr4 :
      2 * (B (k 0) (k 1) + B (k 0) (k 2) + B (k 0) (k 3) + B (k 0) (k 4) +
        B (k 1) (k 2) + B (k 1) (k 3) + B (k 1) (k 4) +
        B (k 2) (k 3) + B (k 2) (k 4) + B (k 3) (k 4)) = 0)).resolve_left h2
  exact ⟨hr0, hr1, hr2, hr3, hr4, hsum⟩

private lemma fivePoint_scatteringPoly_coeffs {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (h2 : (2 : 𝕜) ≠ 0)
    {k : Fin 5 → V} (hk_sum : ∑ i : Fin 5, k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    (x y : 𝕜) :
    let P := ∑ a : Fin 4, ∑ b ∈ Finset.Ioi a,
      Polynomial.C (B (k a.castSucc) (k b.castSucc)) *
        ∏ c ∈ (Finset.univ.erase a).erase b, (Polynomial.X - Polynomial.C (![0, x, y, 1] c))
    P.coeff 0 =
        B (k 0) (k 2) * x + B (k 0) (k 1) * y + B (k 0) (k 3) * (x * y) ∧
      P.coeff 1 =
        -(B (k 1) (k 4) * x + B (k 2) (k 4) * y + B (k 3) (k 4)) ∧
      P.natDegree ≤ 1 := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hsum⟩ := fivePoint_mandelstam_relations hB h2 hk_sum hk_null
  set P := ∑ a : Fin 4, ∑ b ∈ Finset.Ioi a,
    Polynomial.C (B (k a.castSucc) (k b.castSucc)) *
      ∏ c ∈ (Finset.univ.erase a).erase b, (Polynomial.X - Polynomial.C (![0, x, y, 1] c))
  have h14 : B (k 0) (k 2) + B (k 0) (k 3) + B (k 2) (k 3) = B (k 1) (k 4) := by
    linear_combination hsum - hc1 - hc4
  have h24 : B (k 0) (k 1) + B (k 0) (k 3) + B (k 1) (k 3) = B (k 2) (k 4) := by
    linear_combination hsum - hc2 - hc4
  have h34 : B (k 0) (k 1) + B (k 0) (k 2) + B (k 1) (k 2) = B (k 3) (k 4) := by
    linear_combination hsum - hc3 - hc4
  have htop : B (k 0) (k 1) + B (k 0) (k 2) + B (k 0) (k 3) +
      B (k 1) (k 2) + B (k 1) (k 3) + B (k 2) (k 3) = 0 := by
    linear_combination h14 + h24 + h34 + hc4 - hc0
  have hP : P =
      Polynomial.C (B (k 0) (k 1)) * ((Polynomial.X - Polynomial.C y) *
          (Polynomial.X - Polynomial.C 1)) +
        Polynomial.C (B (k 0) (k 2)) * ((Polynomial.X - Polynomial.C x) *
          (Polynomial.X - Polynomial.C 1)) +
        Polynomial.C (B (k 0) (k 3)) * ((Polynomial.X - Polynomial.C x) *
          (Polynomial.X - Polynomial.C y)) +
        Polynomial.C (B (k 1) (k 2)) * (Polynomial.X * (Polynomial.X - Polynomial.C 1)) +
        Polynomial.C (B (k 1) (k 3)) * (Polynomial.X * (Polynomial.X - Polynomial.C y)) +
        Polynomial.C (B (k 2) (k 3)) * (Polynomial.X * (Polynomial.X - Polynomial.C x)) := by
    dsimp only [P]; rw [Fin.sum_univ_four]
    rw [show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
      show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
      show Finset.Ioi (2 : Fin 4) = {3} by decide, show Finset.Ioi (3 : Fin 4) = ∅ by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty,
      show (Finset.univ.erase (0 : Fin 4)).erase 1 = {2, 3} by decide,
      show (Finset.univ.erase (0 : Fin 4)).erase 2 = {1, 3} by decide,
      show (Finset.univ.erase (0 : Fin 4)).erase 3 = {1, 2} by decide,
      show (Finset.univ.erase (1 : Fin 4)).erase 2 = {0, 3} by decide,
      show (Finset.univ.erase (1 : Fin 4)).erase 3 = {0, 2} by decide,
      show (Finset.univ.erase (2 : Fin 4)).erase 3 = {0, 1} by decide]
    simp only [Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3),
      Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3),
      Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3),
      Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]
    rw [show (0 : Fin 4).castSucc = 0 from rfl, show (1 : Fin 4).castSucc = 1 from rfl,
      show (2 : Fin 4).castSucc = 2 from rfl, show (3 : Fin 4).castSucc = 3 from rfl,
      show (![0, x, y, 1] : Fin 4 → 𝕜) 0 = 0 from rfl,
      show (![0, x, y, 1] : Fin 4 → 𝕜) 1 = x from rfl,
      show (![0, x, y, 1] : Fin 4 → 𝕜) 2 = y from rfl,
      show (![0, x, y, 1] : Fin 4 → 𝕜) 3 = 1 from rfl, map_zero, sub_zero]
    ring
  have hP_simp : P =
      Polynomial.C (-(B (k 1) (k 4) * x + B (k 2) (k 4) * y + B (k 3) (k 4))) * Polynomial.X +
        Polynomial.C (B (k 0) (k 2) * x + B (k 0) (k 1) * y + B (k 0) (k 3) * (x * y)) := by
    have hcoeff2 : P =
        Polynomial.C (B (k 0) (k 1) + B (k 0) (k 2) + B (k 0) (k 3) +
          B (k 1) (k 2) + B (k 1) (k 3) + B (k 2) (k 3)) * Polynomial.X ^ 2 +
          Polynomial.C (-(B (k 1) (k 4) * x + B (k 2) (k 4) * y + B (k 3) (k 4))) *
            Polynomial.X +
          Polynomial.C (B (k 0) (k 2) * x + B (k 0) (k 1) * y + B (k 0) (k 3) * (x * y)) := by
      rw [hP, ← h14, ← h24, ← h34]; simp only [map_add, map_neg, map_mul, map_one]; ring
    rw [hcoeff2, htop, map_zero, zero_mul, zero_add]
  refine ⟨by rw [hP_simp]; simp, by rw [hP_simp]; simp, ?_⟩
  rw [hP_simp]
  exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
    (le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le)
    (by simp only [Polynomial.natDegree_C, zero_le]))

/-- Exact `n = 5` (`m = 4`, `(5 - 3)! = 2`) quadratic reduction of the gauge-fixed scattering
equations on `![0, x, y, 1]`. -/
theorem fivePoint_reducedScatteringEq_iff {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (h2 : (2 : 𝕜) ≠ 0)
    {k : Fin 5 → V} (hk_sum : ∑ i : Fin 5, k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    (hnondeg : ∀ i j : Fin 5, i ≠ j → B (k i) (k j) ≠ 0) (x y : 𝕜) :
    (Function.Injective ![0, x, y, 1] ∧
        ∀ a : Fin 4, reducedScatteringEq B k ![0, x, y, 1] a = 0) ↔
      (y = -(B (k 1) (k 4) * x + B (k 3) (k 4)) / B (k 2) (k 4) ∧
        (B (k 0) (k 3) * B (k 1) (k 4)) * x ^ 2 +
          (B (k 0) (k 3) * B (k 3) (k 4) + B (k 0) (k 1) * B (k 1) (k 4) -
            B (k 0) (k 2) * B (k 2) (k 4)) * x +
          B (k 0) (k 1) * B (k 3) (k 4) = 0) := by
  have h24 : B (k 2) (k 4) ≠ 0 := hnondeg 2 4 (by decide)
  have hquad_eq :
      y = -(B (k 1) (k 4) * x + B (k 3) (k 4)) / B (k 2) (k 4) →
        (B (k 0) (k 3) * B (k 1) (k 4)) * x ^ 2 +
            (B (k 0) (k 3) * B (k 3) (k 4) + B (k 0) (k 1) * B (k 1) (k 4) -
              B (k 0) (k 2) * B (k 2) (k 4)) * x +
            B (k 0) (k 1) * B (k 3) (k 4) =
          -B (k 2) (k 4) *
            (B (k 0) (k 2) * x + B (k 0) (k 1) * y + B (k 0) (k 3) * (x * y)) := fun hy ↦ by
    rw [hy]; field_simp; ring
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hsum_pair⟩ :=
    fivePoint_mandelstam_relations hB h2 hk_sum hk_null
  constructor
  · rintro ⟨hinj, hred⟩
    have hpoly : scatteringPoly B k ![0, x, y, 1] = 0 :=
      (scatteringPoly_eq_zero_iff B k hinj).mpr hred
    rw [scatteringPoly_eq_pair_sum hB k hinj] at hpoly
    obtain ⟨hc_0, hc_1, _⟩ := fivePoint_scatteringPoly_coeffs hB h2 hk_sum hk_null x y
    rw [hpoly, Polynomial.coeff_zero] at hc_0 hc_1
    have hy : y = -(B (k 1) (k 4) * x + B (k 3) (k 4)) / B (k 2) (k 4) := by
      have hlin := neg_eq_zero.mp hc_1.symm; field_simp; linear_combination hlin
    exact ⟨hy, by rw [hquad_eq hy, ← hc_0, mul_zero]⟩
  · rintro ⟨hy, hq⟩
    have hlin : B (k 1) (k 4) * x + B (k 2) (k 4) * y + B (k 3) (k 4) = 0 := by
      rw [hy]; field_simp; ring
    have hbil : B (k 0) (k 2) * x + B (k 0) (k 1) * y + B (k 0) (k 3) * (x * y) = 0 :=
      (mul_eq_zero.mp ((hquad_eq hy).symm.trans hq)).resolve_left (neg_ne_zero.mpr h24)
    have hx0 : x ≠ 0 := fun h0 ↦ by
      simp [h0, hnondeg 0 1 (by decide), hnondeg 3 4 (by decide)] at hq
    have hx1 : x ≠ 1 := fun h1 ↦ by
      rw [h1, one_pow, mul_one, mul_one] at hq
      have hfac : B (k 0) (k 4) * B (k 1) (k 3) = 0 := by
        rw [show B (k 1) (k 3) = B (k 0) (k 2) + B (k 0) (k 4) + B (k 2) (k 4) by
          linear_combination hsum_pair - hc0 - hc2 - hc4]
        linear_combination hq - (B (k 1) (k 4) + B (k 3) (k 4)) * hc0 +
          (B (k 0) (k 2) + B (k 0) (k 4)) * hc4
      exact absurd hfac (mul_ne_zero (hnondeg 0 4 (by decide)) (hnondeg 1 3 (by decide)))
    have hy0 : y ≠ 0 := fun h0 ↦ by
      simp [h0, hnondeg 0 2 (by decide), hx0] at hbil
    have hy1 : y ≠ 1 := fun h1 ↦ by
      rw [h1, mul_one] at hlin hbil
      have hfac : B (k 0) (k 4) * B (k 2) (k 3) = 0 := by
        rw [show B (k 2) (k 3) = B (k 0) (k 1) + B (k 0) (k 4) + B (k 1) (k 4) by
          linear_combination hsum_pair - hc0 - hc1 - hc4]
        linear_combination (B (k 0) (k 2) + B (k 0) (k 3)) * hlin - B (k 1) (k 4) * hbil -
          (B (k 2) (k 4) + B (k 3) (k 4)) * hc0 + (B (k 0) (k 1) + B (k 0) (k 4)) * hc4
      exact absurd hfac (mul_ne_zero (hnondeg 0 4 (by decide)) (hnondeg 2 3 (by decide)))
    have hxy : x ≠ y := fun hxy' ↦ by
      rw [← hxy'] at hlin hbil
      have hbil' : B (k 0) (k 3) * x + (B (k 0) (k 1) + B (k 0) (k 2)) = 0 :=
        (mul_eq_zero.mp (by linear_combination hbil)).resolve_left hx0
      have hfac : B (k 0) (k 4) * B (k 1) (k 2) = 0 := by
        rw [show B (k 1) (k 2) = B (k 0) (k 3) + B (k 0) (k 4) + B (k 3) (k 4) by
          linear_combination hsum_pair - hc0 - hc3 - hc4]
        linear_combination -B (k 0) (k 3) * hlin + (B (k 1) (k 4) + B (k 2) (k 4)) * hbil' -
          (B (k 1) (k 4) + B (k 2) (k 4)) * hc0 + (B (k 0) (k 3) + B (k 0) (k 4)) * hc4
      exact absurd hfac (mul_ne_zero (hnondeg 0 4 (by decide)) (hnondeg 1 2 (by decide)))
    have hinj : Function.Injective ![0, x, y, 1] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp at hij <;> first
        | rfl | exact absurd hij hx0 | exact absurd hij.symm hx0
        | exact absurd hij hx1 | exact absurd hij.symm hx1
        | exact absurd hij hy0 | exact absurd hij.symm hy0
        | exact absurd hij hy1 | exact absurd hij.symm hy1
        | exact absurd hij hxy | exact absurd hij.symm hxy
        | exact absurd hij zero_ne_one | exact absurd hij.symm zero_ne_one
    refine ⟨hinj, (scatteringPoly_eq_zero_iff B k hinj).mp ?_⟩
    rw [scatteringPoly_eq_pair_sum hB k hinj]
    obtain ⟨hc_0, hc_1, hdeg⟩ := fivePoint_scatteringPoly_coeffs hB h2 hk_sum hk_null x y
    ext d; rw [Polynomial.coeff_zero]
    rcases d with _ | _ | d'
    · rw [hc_0, hbil]
    · rw [hc_1, hlin, neg_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Exact `n = 5` (`m = 4`, `(5 - 3)! = 2`) solution count over an algebraically closed field
of characteristic zero when all `10` Mandelstam invariants and the quadratic discriminant are
nonzero (Section 6, lines 658–660). -/
theorem card_fivePoint_reducedScatteringEq_eq_two {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜]
    [CharZero 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin 5 → V}
    (hk_sum : ∑ i : Fin 5, k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    (hnondeg : ∀ i j : Fin 5, i ≠ j → B (k i) (k j) ≠ 0)
    (hdisc : discrim (B (k 0) (k 3) * B (k 1) (k 4))
      (B (k 0) (k 3) * B (k 3) (k 4) + B (k 0) (k 1) * B (k 1) (k 4) -
        B (k 0) (k 2) * B (k 2) (k 4))
      (B (k 0) (k 1) * B (k 3) (k 4)) ≠ 0) :
    Nat.card {p : 𝕜 × 𝕜 // Function.Injective ![0, p.1, p.2, 1] ∧
      ∀ a : Fin 4, reducedScatteringEq B k ![0, p.1, p.2, 1] a = 0} = 2 := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  let a := B (k 0) (k 3) * B (k 1) (k 4)
  let b := B (k 0) (k 3) * B (k 3) (k 4) + B (k 0) (k 1) * B (k 1) (k 4) -
    B (k 0) (k 2) * B (k 2) (k 4)
  let c := B (k 0) (k 1) * B (k 3) (k 4)
  have ha : a ≠ 0 := mul_ne_zero (hnondeg 0 3 (by decide)) (hnondeg 1 4 (by decide))
  let q : Polynomial 𝕜 := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C c
  have hq_deg : q.degree ≠ 0 := fun h0 ↦ by
    have htail : (Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le
        (le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le)
        (by simp only [Polynomial.natDegree_C, zero_le]))
    have hnd : q.natDegree = 2 := by
      dsimp only [q]; rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by
        rw [Polynomial.natDegree_C_mul_X_pow 2 a ha]; omega),
        Polynomial.natDegree_C_mul_X_pow 2 a ha]
    have hn0 : q.natDegree = 0 := by simp [Polynomial.natDegree, h0]
    omega
  obtain ⟨x₁, hx₁_root⟩ := IsAlgClosed.exists_root q hq_deg
  have hx₁ : a * x₁ ^ 2 + b * x₁ + c = 0 := by simpa [q] using hx₁_root
  let x₂ : 𝕜 := -b / a - x₁
  have hx₂ : a * x₂ ^ 2 + b * x₂ + c = 0 := by
    dsimp only [x₂]; field_simp; linear_combination a * hx₁
  have hx12 : x₁ ≠ x₂ := fun heq ↦ hdisc <| by
    have hlin : 2 * a * x₁ + b = 0 := by
      dsimp only [x₂] at heq; field_simp at heq; linear_combination heq
    rw [discrim]; linear_combination (2 * a * x₁ + b) * hlin - 4 * a * hx₁
  let y₁ : 𝕜 := -(B (k 1) (k 4) * x₁ + B (k 3) (k 4)) / B (k 2) (k 4)
  let y₂ : 𝕜 := -(B (k 1) (k 4) * x₂ + B (k 3) (k 4)) / B (k 2) (k 4)
  refine Nat.card_eq_two_iff.mpr ⟨⟨(x₁, y₁),
    (fivePoint_reducedScatteringEq_iff hB h2 hk_sum hk_null hnondeg x₁ y₁).mpr ⟨rfl, hx₁⟩⟩,
    ⟨(x₂, y₂),
      (fivePoint_reducedScatteringEq_iff hB h2 hk_sum hk_null hnondeg x₂ y₂).mpr ⟨rfl, hx₂⟩⟩,
    fun heq ↦ hx12 (congrArg (fun p ↦ p.1.1) heq),
    Set.eq_univ_iff_forall.mpr fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
  obtain ⟨hy, hx⟩ := (fivePoint_reducedScatteringEq_iff hB h2 hk_sum hk_null hnondeg x y).mp hxy
  rcases mul_eq_zero.mp (by linear_combination hx - hx₁ :
      (x - x₁) * (a * (x + x₁) + b) = 0) with hx_eq₁ | hx_eq₂
  · have hxx₁ : x = x₁ := sub_eq_zero.mp hx_eq₁
    exact Or.inl (Subtype.ext (Prod.ext hxx₁ (show y = y₁ by rw [hy, hxx₁])))
  · have hxx₂ : x = x₂ := by dsimp only [x₂]; field_simp; linear_combination hx_eq₂
    exact Or.inr (Subtype.ext (Prod.ext hxx₂ (show y = y₂ by rw [hy, hxx₂])))

end DolanGoddardPolynomial

end Papers.arxiv_2608_28311
