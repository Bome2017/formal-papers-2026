/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald R. Coifman, Jacques Peyrière,
   "Blaschke products and unwinding in higher dimensions", arXiv:2603.07258,
   https://arxiv.org/abs/2603.07258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2603_07258.ProjectionKernels

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# One-Dimensional and Coordinate Möbius Projections

Formalization of the 1D Möbius model space and single-coordinate Möbius projections in Section 5.1
of Ronald R. Coifman and Jacques Peyrière, *Blaschke products and unwinding in higher dimensions*
(`arXiv:2603.07258`), under standard Lean axioms.

## Main declarations

* `mobiusFun`, `coordMobiusPoly`, `mobiusPoly`: 1D Möbius Blaschke factors and their admissible
  denominator polynomials.
* `mobiusShiftOp`, `mobiusSubspace`, `mobiusProjOrthOp`: coordinate Möbius multiplication
  isometries and orthogonal projections onto `(((z_i - a)/(1 - conj(a) z_i)) H²_d)ᗮ`.
* `evalPolydisk_mobiusProjOrthOp`: coordinate projection formula
  `((1 - ‖a‖²) / (1 - conj(a) z_i)) * f(update z i a)`.
* `nu_mobiusPoly`, `mobiusSubspace_orthogonal_eq_span`, `finrank_mobiusSubspace_orthogonal`,
  `blaschkeSubspace_mobiusPoly_orthogonal_eq_span`,
  `finrank_blaschkeSubspace_mobiusPoly_orthogonal`,
  `evalPolydisk_orthProj_mobius_general`, `evalPolydisk_orthProj_mobius`: 1D model-space dimension
  `1`, orthonormal basis `√(1 - ‖a‖²) / (1 - conj(a) z)`, and 1D projection formula.

## Source correspondence

Corresponds to the opening of Section 5.1 ("Tensor products of Moebius functions") of
`Blaschke-nD.tex` (`arXiv:2603.07258`, lines 280–293).

## Formalization Notes

None in the 1D Möbius projection formulas; see `README.md#formalization-notes` for
discrepancies in Section 5.1.1 and other sections.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2603_07258

private theorem norm_sq_eq_mul_conj (x : ℂ) : ((‖x‖ : ℂ) ^ 2) = x * conj x := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

private theorem conj_ne_zero_of_ne_zero {x : ℂ} (hx : x ≠ 0) : conj x ≠ 0 :=
  fun h ↦ hx (by simpa using congrArg conj h)

private theorem mul_div_cancel_factor (x y z w : ℂ) (hz : z ≠ 0) (h : x = w * z) :
    x * (y / z) = w * y := by
  rw [h, mul_assoc, mul_comm z, div_mul_cancel₀ _ hz]

/-- The 1D Möbius Blaschke factor `B_a(z) = (z - a) / (1 - conj(a) z)`. -/
noncomputable def mobiusFun (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

theorem mobiusFun_def : mobiusFun = fun a z ↦ (z - a) / (1 - conj a * z) := by rfl

@[simp]
theorem mobiusFun_apply (a z : ℂ) : mobiusFun a z = (z - a) / (1 - conj a * z) := by rfl

theorem norm_mobiusFun_of_norm_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖mobiusFun a z‖ = 1 := by
  rw [mobiusFun_apply, norm_div]
  have hzmul : z * conj z = 1 := by rw [← norm_sq_eq_mul_conj, hz]; norm_num
  have hfact : conj (1 - conj a * z) * z = z - a := by
    rw [map_sub, map_one, map_mul, Complex.conj_conj, sub_mul, one_mul, mul_assoc,
      mul_comm (conj z) z, hzmul, mul_one]
  rw [← hfact, norm_mul, Complex.norm_conj, hz, mul_one,
    div_self (norm_ne_zero_iff.mpr (one_sub_conj_mul_ne_zero ha hz.le))]

private theorem degreeOf_linear_X {d : ℕ} (i j : Fin d) (α β : ℂ) (hβ : β ≠ 0) :
    (MvPolynomial.C α + MvPolynomial.C β * MvPolynomial.X i).degreeOf j =
      if j = i then 1 else 0 := by
  have hcoeff : ∀ m : Fin d →₀ ℕ,
      (MvPolynomial.C α + MvPolynomial.C β * MvPolynomial.X i).coeff m =
        (if m = 0 then α else 0) + if m = Finsupp.single i 1 then β else 0 := fun m ↦ by
    have hadd : (MvPolynomial.C α + MvPolynomial.C β * MvPolynomial.X i).coeff m =
        (MvPolynomial.C α).coeff m + (MvPolynomial.C β * MvPolynomial.X i).coeff m := by
      change ((MvPolynomial.C α + MvPolynomial.C β * MvPolynomial.X i :
        AddMonoidAlgebra ℂ (Fin d →₀ ℕ)).coeff m) = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hadd, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases h0 : m = 0 <;> by_cases h1 : m = Finsupp.single i 1 <;> simp [h0, h1, eq_comm]
  have hsupp : ∀ m ∈ (MvPolynomial.C α + MvPolynomial.C β * MvPolynomial.X i).support,
      m = 0 ∨ m = Finsupp.single i 1 := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, hcoeff] at hm
    by_contra h; push Not at h; simp [h.1, h.2] at hm
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]
    refine le_antisymm (MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ by
        rcases hsupp m hm with rfl | rfl <;> simp) ?_
    have hmem : Finsupp.single j 1 ∈
        (MvPolynomial.C α + MvPolynomial.C β * MvPolynomial.X j).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      have hne : Finsupp.single j 1 ≠ (0 : Fin d →₀ ℕ) := by simp
      simp [hne, hβ]
    simpa using MvPolynomial.le_degreeOf_of_mem_support j hmem
  · simp only [hji, ↓reduceIte]
    refine Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_)
    rcases hsupp m hm with rfl | rfl
    · simp
    · simp [Finsupp.single_eq_of_ne hji]

/-- Coordinate degree of the linear factor `1 - C c * X i` for `c ≠ 0`. -/
theorem degreeOf_one_sub_C_mul_X {d : ℕ} (i j : Fin d) {c : ℂ} (hc : c ≠ 0) :
    (1 - MvPolynomial.C c * MvPolynomial.X i).degreeOf j = if j = i then 1 else 0 := by
  rw [show (1 - MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin d) ℂ) =
      MvPolynomial.C 1 + MvPolynomial.C (-c) * MvPolynomial.X i by simp [sub_eq_add_neg]]
  exact degreeOf_linear_X i j 1 (-c) (neg_ne_zero.mpr hc)

private theorem degreeOf_X_sub_C {d : ℕ} (i j : Fin d) (a : ℂ) :
    (MvPolynomial.X i - MvPolynomial.C a).degreeOf j = if j = i then 1 else 0 := by
  rw [show (MvPolynomial.X i - MvPolynomial.C a : MvPolynomial (Fin d) ℂ) =
      MvPolynomial.C (-a) + MvPolynomial.C 1 * MvPolynomial.X i by simp [sub_eq_add_neg, add_comm]]
  exact degreeOf_linear_X i j (-a) 1 one_ne_zero

private theorem recipPoly_one_sub_C_mul_X {d : ℕ} (i : Fin d) {a : ℂ} (hne : a ≠ 0) :
    recipPoly (1 - MvPolynomial.C (conj a) * MvPolynomial.X i) =
      MvPolynomial.X i - MvPolynomial.C a := by
  have hconj := conj_ne_zero_of_ne_zero hne
  refine mvPolynomial_eq_of_eval_distinguishedBoundary fun z hz ↦ ?_
  rw [recipPoly_eval_on_distinguishedBoundary _ hz]
  have hprod :
      (∏ j : Fin d, z j ^ polyMultiDeg (1 - MvPolynomial.C (conj a) * MvPolynomial.X i) j) =
        z i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), polyMultiDeg_apply,
      degreeOf_one_sub_C_mul_X i i hconj]
    simp only [↓reduceIte, pow_one]
    rw [Finset.prod_eq_one, mul_one]
    intro j hj
    rw [polyMultiDeg_apply, degreeOf_one_sub_C_mul_X i j hconj,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj), pow_zero]
  have hzmul : z i * conj (z i) = 1 := by
    rw [← norm_sq_eq_mul_conj, (mem_distinguishedBoundary_iff.mp hz) i]; norm_num
  rw [hprod]
  simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Complex.conj_conj]
  linear_combination -a * hzmul

/-- Relative primality of `1 - conj(a) z_i` and `z_j - b` for `0 < ‖a‖ < 1` and `‖b‖ < 1`. -/
theorem isRelPrime_one_sub_C_mul_X_X_sub_C {d : ℕ} (i j : Fin d)
    {a b : ℂ} (ha : ‖a‖ < 1) (ha_ne : a ≠ 0) (hb : ‖b‖ < 1) :
    IsRelPrime (1 - MvPolynomial.C (conj a) * MvPolynomial.X i)
      (MvPolynomial.X j - MvPolynomial.C b) := by
  intro r hr1 hr2
  have hconj := conj_ne_zero_of_ne_zero ha_ne
  have h1ne : (1 - MvPolynomial.C (conj a) * MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ≠ 0 :=
    fun h0 ↦ by have := congrArg (MvPolynomial.eval 0) h0; simp at this
  have h2ne : (MvPolynomial.X j - MvPolynomial.C b : MvPolynomial (Fin d) ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg (MvPolynomial.degreeOf j) h0; rw [degreeOf_X_sub_C] at this; simp at this
  have hr_ne : r ≠ 0 := fun h0 ↦ h1ne (zero_dvd_iff.mp (h0 ▸ hr1))
  rcases hr1 with ⟨q₁, hq₁⟩; rcases hr2 with ⟨q₂, hq₂⟩
  by_cases hij : i = j
  · subst hij
    have hne1 : (1 - conj a * b : ℂ) ≠ 0 := one_sub_conj_mul_ne_zero ha hb.le
    refine isUnit_of_dvd_one ⟨MvPolynomial.C (1 - conj a * b)⁻¹ *
      (q₁ + MvPolynomial.C (conj a) * q₂), ?_⟩
    have hmul : r * (q₁ + MvPolynomial.C (conj a) * q₂) = MvPolynomial.C (1 - conj a * b) := by
      have h1 : r * (q₁ + MvPolynomial.C (conj a) * q₂) =
          r * q₁ + MvPolynomial.C (conj a) * (r * q₂) := by ring
      rw [h1, ← hq₁, ← hq₂]; simp only [map_sub, map_one, map_mul]; ring
    rw [show (1 : MvPolynomial (Fin d) ℂ) = MvPolynomial.C ((1 - conj a * b)⁻¹ *
      (1 - conj a * b)) by rw [inv_mul_cancel₀ hne1, map_one], map_mul, ← hmul]; ring
  · have hq1_ne : q₁ ≠ 0 := fun h0 ↦ h1ne (by rw [hq₁, h0, mul_zero])
    have hq2_ne : q₂ ≠ 0 := fun h0 ↦ h2ne (by rw [hq₂, h0, mul_zero])
    have hdeg_zero : ∀ k : Fin d, r.degreeOf k = 0 := fun k ↦ by
      by_cases hki : k = i
      · subst hki
        have h := MvPolynomial.degreeOf_mul_eq (n := k) hr_ne hq2_ne
        rw [← hq₂, degreeOf_X_sub_C j k b, ite_eq_right_iff.mpr fun h ↦ absurd h hij] at h; omega
      · have h := MvPolynomial.degreeOf_mul_eq (n := k) hr_ne hq1_ne
        rw [← hq₁, degreeOf_one_sub_C_mul_X i k hconj,
          ite_eq_right_iff.mpr fun h ↦ absurd h hki] at h; omega
    have htot : r.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      have hm0 : m = 0 := Finsupp.ext fun k ↦
        Nat.eq_zero_of_le_zero (hdeg_zero k ▸ MvPolynomial.le_degreeOf_of_mem_support k hm)
      subst hm0; simp
    have hrc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htot
    rw [hrc]
    exact (isUnit_iff_ne_zero.mpr fun h0 ↦ hr_ne (by rw [hrc, h0, map_zero])).map MvPolynomial.C

/-- The single-coordinate Möbius denominator polynomial `1 - conj(a) * z_i ∈ 𝒫_d` for
`a ≠ 0` with `‖a‖ < 1`. -/
noncomputable def coordMobiusPoly {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) (hne : a ≠ 0) :
    AdmissiblePoly d where
  poly := 1 - MvPolynomial.C (conj a) * MvPolynomial.X i
  nonconst := fun h0 ↦ by
    have h1 := congrArg (fun f : Fin d →₀ ℕ ↦ f i) h0
    rw [polyMultiDeg_apply, degreeOf_one_sub_C_mul_X i i (conj_ne_zero_of_ne_zero hne)] at h1
    simp at h1
  no_zero_polydisk := fun z hz ↦ by
    simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact one_sub_conj_mul_ne_zero ha ((mem_polydiskSet_iff.mp hz) i).le
  no_zero_boundary := fun z hz ↦ by
    simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact one_sub_conj_mul_ne_zero ha ((mem_distinguishedBoundary_iff.mp hz) i).le
  relPrime_recip := by
    rw [recipPoly_one_sub_C_mul_X i hne]
    exact isRelPrime_one_sub_C_mul_X_X_sub_C i i ha hne ha

/-- The 1D Möbius denominator polynomial `1 - conj(a) * z_0 ∈ 𝒫_1` for `a ≠ 0` with `‖a‖ < 1`. -/
noncomputable def mobiusPoly (a : ℂ) (ha : ‖a‖ < 1) (hne : a ≠ 0) : AdmissiblePoly 1 :=
  coordMobiusPoly (d := 1) 0 a ha hne

@[simp]
theorem coordMobiusPoly_poly {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) (hne : a ≠ 0) :
    (coordMobiusPoly i a ha hne).poly = 1 - MvPolynomial.C (conj a) * MvPolynomial.X i := by rfl

@[simp]
theorem mobiusPoly_poly (a : ℂ) (ha : ‖a‖ < 1) (hne : a ≠ 0) :
    (mobiusPoly a ha hne).poly = 1 - MvPolynomial.C (conj a) * MvPolynomial.X 0 := by rfl

theorem blaschkeFun_coordMobiusPoly {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) (hne : a ≠ 0)
    (z : Fin d → ℂ) : blaschkeFun (coordMobiusPoly i a ha hne) z = mobiusFun a (z i) := by
  rw [blaschkeFun_def, coordMobiusPoly, recipPoly_one_sub_C_mul_X i hne]; simp [mobiusFun_apply]

theorem blaschkeFun_mobiusPoly (a : ℂ) (ha : ‖a‖ < 1) (hne : a ≠ 0) (z : Fin 1 → ℂ) :
    blaschkeFun (mobiusPoly a ha hne) z = mobiusFun a (z 0) :=
  blaschkeFun_coordMobiusPoly 0 a ha hne z

private noncomputable def mobiusBoundary {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) :
    C(UnitAddTorus (Fin d), ℂ) :=
  ⟨fun θ ↦ mobiusFun a (toTorusPoint θ i), by
    rw [mobiusFun_def]
    refine Continuous.div (((continuous_apply i).comp (continuous_toTorusPoint d)).sub
      continuous_const) (continuous_const.sub (continuous_const.mul
        ((continuous_apply i).comp (continuous_toTorusPoint d))))
      fun θ ↦ one_sub_conj_mul_ne_zero ha (norm_toTorusPoint_apply θ i).le⟩

private theorem mobiusBoundary_mul_mem_hardyTorusSubmodule {d : ℕ} (i : Fin d) (a : ℂ)
    (ha : ‖a‖ < 1) {g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hg : g ∈ hardyTorusSubmodule d) :
    MeasureTheory.Lp.multiplicationOperator (contToLinfty (mobiusBoundary i a ha)) g ∈
      hardyTorusSubmodule d := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [show mobiusBoundary i 0 ha = polyBoundary (MvPolynomial.X i) from
      ContinuousMap.ext fun θ ↦ by simp [mobiusBoundary, polyBoundary_apply]]
    exact polyBoundary_mul_mem_hardyTorusSubmodule (MvPolynomial.X i) hg
  · rw [show mobiusBoundary i a ha = blaschkeBoundary (coordMobiusPoly i a ha ha0) from
      ContinuousMap.ext fun θ ↦ by
        simp [mobiusBoundary, blaschkeBoundary_apply, blaschkeFun_coordMobiusPoly]]
    exact blaschkeBoundary_mul_mem_hardyTorusSubmodule (coordMobiusPoly i a ha ha0) hg

/-- Multiplication operator `f ↦ ((z_i - a) / (1 - conj(a) z_i)) * f` on `H²_d`, valid for all
`a ∈ 𝔻` (including `a = 0`, where it reduces to multiplication by `z_i`). -/
noncomputable def mobiusShiftOp {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) :
    HardyPolydisk d →L[ℂ] HardyPolydisk d :=
  hardyMulOp (mobiusBoundary i a ha)
    (fun _ hg ↦ mobiusBoundary_mul_mem_hardyTorusSubmodule i a ha hg)

theorem mobiusShiftOp_eq_blaschkeMulOp {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) (hne : a ≠ 0) :
    mobiusShiftOp i a ha = blaschkeMulOp (coordMobiusPoly i a ha hne) := by
  refine ContinuousLinearMap.ext fun f ↦ (toTorusL2 d).injective ?_
  rw [mobiusShiftOp, toTorusL2_hardyMulOp, toTorusL2_blaschkeMulOp,
    show mobiusBoundary i a ha = blaschkeBoundary (coordMobiusPoly i a ha hne) from
      ContinuousMap.ext fun θ ↦ by
        simp [mobiusBoundary, blaschkeBoundary_apply, blaschkeFun_coordMobiusPoly]]

theorem mobiusShiftOp_isometry {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) :
    Isometry (mobiusShiftOp i a ha) := by
  refine AddMonoidHomClass.isometry_of_norm (mobiusShiftOp i a ha) fun f ↦ ?_
  rw [← (toTorusL2 d).norm_map (mobiusShiftOp i a ha f), mobiusShiftOp, toTorusL2_hardyMulOp,
    MeasureTheory.Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one, (toTorusL2 d).norm_map]
  filter_upwards [contToLinfty_ae (mobiusBoundary i a ha)] with θ hθ
  rw [hθ]; exact norm_mobiusFun_of_norm_eq_one ha (norm_toTorusPoint_apply θ i)

theorem evalPolydisk_mobiusShiftOp {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1)
    (f : HardyPolydisk d) {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (mobiusShiftOp i a ha f) z = mobiusFun a (z i) * evalPolydisk f z := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : mobiusShiftOp i 0 ha = polyMulOp (MvPolynomial.X i) :=
      ContinuousLinearMap.ext fun g ↦ (toTorusL2 d).injective <| by
        rw [mobiusShiftOp, toTorusL2_hardyMulOp, toTorusL2_polyMulOp,
          show mobiusBoundary i 0 ha = polyBoundary (MvPolynomial.X i) from
            ContinuousMap.ext fun θ ↦ by simp [mobiusBoundary, polyBoundary_apply]]
    rw [h0, evalPolydisk_polyMulOp _ _ hz]; simp
  · rw [mobiusShiftOp_eq_blaschkeMulOp i a ha ha0, evalPolydisk_blaschkeMulOp _ _ hz,
      blaschkeFun_coordMobiusPoly]

/-- The closed invariant subspace `((z_i - a) / (1 - conj(a) z_i)) H²_d`. -/
noncomputable def mobiusSubspace {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) :
    Submodule ℂ (HardyPolydisk d) := LinearMap.range (mobiusShiftOp i a ha).toLinearMap

theorem isClosed_mobiusSubspace {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) :
    IsClosed (mobiusSubspace i a ha : Set (HardyPolydisk d)) :=
  (mobiusShiftOp_isometry i a ha).isClosedEmbedding.isClosed_range

instance instHasOrthogonalProjection_mobiusSubspace {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) :
    (mobiusSubspace i a ha).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_mobiusSubspace i a ha)

theorem mobiusSubspace_eq_blaschkeSubspace {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1)
    (hne : a ≠ 0) : mobiusSubspace i a ha = blaschkeSubspace (coordMobiusPoly i a ha hne) := by
  ext f
  simp only [mobiusSubspace, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    mem_blaschkeSubspace_iff, mobiusShiftOp_eq_blaschkeMulOp i a ha hne]

/-- Orthogonal projection `P_i` onto `(((z_i - a) / (1 - conj(a) z_i)) H²_d)ᗮ`. -/
noncomputable def mobiusProjOrthOp {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) :
    HardyPolydisk d →L[ℂ] HardyPolydisk d := (mobiusSubspace i a ha)ᗮ.starProjection

theorem mobiusProjOrthOp_def {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) :
    mobiusProjOrthOp i a ha = (mobiusSubspace i a ha)ᗮ.starProjection := by rfl

theorem starProjection_mobiusSubspace_eq {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1) :
    (mobiusSubspace i a ha).starProjection =
      mobiusShiftOp i a ha ∘L ContinuousLinearMap.adjoint (mobiusShiftOp i a ha) := by
  have hsub : mobiusSubspace i a ha = LinearMap.range (mobiusShiftOp i a ha).toLinearMap := rfl
  have : (LinearMap.range (mobiusShiftOp i a ha).toLinearMap).HasOrthogonalProjection :=
    hsub ▸ inferInstance
  rw [starProjection_congr hsub]
  exact starProjection_range_of_isometry (mobiusShiftOp i a ha) (mobiusShiftOp_isometry i a ha)

/-- One-coordinate Möbius orthogonal projection formula in any dimension `d`:
`(P_i f)(z) = ((1 - ‖a‖²) / (1 - conj(a) z_i)) * f(update z i a)`. -/
theorem evalPolydisk_mobiusProjOrthOp {d : ℕ} (i : Fin d) (a : ℂ) (ha : ‖a‖ < 1)
    (f : HardyPolydisk d) {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (mobiusProjOrthOp i a ha f) z =
      ((1 - (‖a‖ : ℂ) ^ 2) / (1 - conj a * z i)) * evalPolydisk f (Function.update z i a) := by
  have hz' := update_mem_polydiskSet hz i ha
  let c : ℂ := (1 - (‖a‖ : ℂ) ^ 2) / (1 - conj a * z i)
  have hvec : szegoVec z hz - conj (mobiusFun a (z i)) • mobiusShiftOp i a ha (szegoVec z hz) =
      conj c • szegoVec (Function.update z i a) hz' := by
    apply sub_eq_zero.mp; apply eq_zero_of_forall_evalPolydisk_eq_zero; intro w hw
    rw [evalPolydisk_sub, evalPolydisk_sub, evalPolydisk_smul, evalPolydisk_smul,
      evalPolydisk_mobiusShiftOp i a ha _ hw, evalPolydisk_szegoVec z hz hw,
      evalPolydisk_szegoVec _ hz' hw]
    have hwi := (mem_polydiskSet_iff.mp hw) i; have hzi := (mem_polydiskSet_iff.mp hz) i
    have hden1 : 1 - w i * conj a ≠ 0 := by
      rw [mul_comm]; exact one_sub_conj_mul_ne_zero ha hwi.le
    have hden2 : 1 - a * conj (z i) ≠ 0 := by
      simpa only [map_sub, map_one, map_mul, Complex.conj_conj] using
        conj_ne_zero_of_ne_zero (one_sub_conj_mul_ne_zero ha hzi.le)
    have hden3 : 1 - w i * conj (z i) ≠ 0 := by
      rw [mul_comm]; exact one_sub_conj_mul_ne_zero hzi hwi.le
    have h1d : (1 - conj (mobiusFun a (z i)) * mobiusFun a (w i)) * (1 - w i * conj (z i))⁻¹ =
        conj c * (1 - w i * conj a)⁻¹ := by
      have hconjc : conj c = (1 - a * conj a) / (1 - a * conj (z i)) := by
        simp only [c, norm_sq_eq_mul_conj, map_div₀, map_sub, map_one, map_mul, Complex.conj_conj,
          mul_comm (conj a) a]
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hden1 hden2) hden3)
      have hL : (1 - w i * conj a) * (1 - a * conj (z i)) * (1 - w i * conj (z i)) *
          ((1 - conj (mobiusFun a (z i)) * mobiusFun a (w i)) * (1 - w i * conj (z i))⁻¹) =
          (1 - w i * conj a) * (1 - a * conj (z i)) - (conj (z i) - conj a) * (w i - a) := by
        rw [mobiusFun_apply, mobiusFun_apply, map_div₀, map_sub, map_sub, map_one, map_mul,
          Complex.conj_conj, show 1 - conj a * w i = 1 - w i * conj a by ring, ← div_eq_mul_inv,
          mul_div_cancel_factor _ _ _ ((1 - w i * conj a) * (1 - a * conj (z i))) hden3 (by ring),
          mul_sub, mul_one, div_mul_div_comm,
          mul_div_cancel_factor _ _ _ 1 (mul_ne_zero hden2 hden1) (by ring), one_mul]
      have hR : (1 - w i * conj a) * (1 - a * conj (z i)) * (1 - w i * conj (z i)) *
          (conj c * (1 - w i * conj a)⁻¹) = (1 - w i * conj (z i)) * (1 - a * conj a) := by
        rw [hconjc, ← div_eq_mul_inv, div_div,
          mul_div_cancel_factor _ _ _ (1 - w i * conj (z i)) (mul_ne_zero hden2 hden1) (by ring)]
      rw [hL, hR]; ring
    have hker_split : szegoKernel w z =
        (1 - w i * conj (z i))⁻¹ * ∏ j ∈ Finset.univ.erase i, (1 - w j * conj (z j))⁻¹ := by
      rw [szegoKernel_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hker_upd : szegoKernel w (Function.update z i a) =
        (1 - w i * conj a)⁻¹ * ∏ j ∈ Finset.univ.erase i, (1 - w j * conj (z j))⁻¹ := by
      rw [szegoKernel_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hker_split, hker_upd]
    linear_combination (∏ j ∈ Finset.univ.erase i, (1 - w j * conj (z j))⁻¹) * h1d
  rw [mobiusProjOrthOp_def, Submodule.starProjection_orthogonal_val, evalPolydisk_sub,
    starProjection_mobiusSubspace_eq, ContinuousLinearMap.comp_apply,
    evalPolydisk_mobiusShiftOp i a ha _ hz, ← inner_szegoVec_left z hz f,
    ← inner_szegoVec_left z hz (ContinuousLinearMap.adjoint (mobiusShiftOp i a ha) f),
    ContinuousLinearMap.adjoint_inner_right]
  calc ⟪szegoVec z hz, f⟫_ℂ -
        mobiusFun a (z i) * ⟪mobiusShiftOp i a ha (szegoVec z hz), f⟫_ℂ
      = ⟪szegoVec z hz - conj (mobiusFun a (z i)) •
          mobiusShiftOp i a ha (szegoVec z hz), f⟫_ℂ := by
        rw [inner_sub_left, inner_smul_left, Complex.conj_conj]
    _ = ⟪conj c • szegoVec (Function.update z i a) hz', f⟫_ℂ := by rw [hvec]
    _ = c * evalPolydisk f (Function.update z i a) := by
        rw [inner_smul_left, Complex.conj_conj, inner_szegoVec_left]

/-- For `d = 1` and `a ≠ 0`, `invPolyElem (mobiusPoly a ha hne)` equals the Szegő vector at `a`.
-/
theorem invPolyElem_mobiusPoly (a : ℂ) (ha : ‖a‖ < 1) (hne : a ≠ 0) :
    invPolyElem (mobiusPoly a ha hne) =
      szegoVec (fun _ : Fin 1 ↦ a) (mem_polydiskSet_iff.mpr fun _ ↦ ha) := by
  apply sub_eq_zero.mp; apply eq_zero_of_forall_evalPolydisk_eq_zero; intro z hz
  rw [evalPolydisk_sub, evalPolydisk_invPolyElem _ hz, evalPolydisk_szegoVec _ _ hz,
    mobiusPoly, coordMobiusPoly, szegoKernel_apply]
  simp [mul_comm]

/-- Normalization constant `ν(1 - conj(a) z) = √(1 - ‖a‖²)`. -/
theorem nu_mobiusPoly (a : ℂ) (ha : ‖a‖ < 1) (hne : a ≠ 0) :
    nu (mobiusPoly a ha hne) = Real.sqrt (1 - ‖a‖ ^ 2) := by
  have ha1 : (fun _ : Fin 1 ↦ a) ∈ polydiskSet 1 := mem_polydiskSet_iff.mpr fun _ ↦ ha
  rw [nu_def, invPolyElem_mobiusPoly a ha hne]
  have hsq := norm_sq_szegoVec (fun _ : Fin 1 ↦ a) ha1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hsq
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_inv, inv_inv]

/-- The 1D model space `H²_1 ⊖ B_a H²_1` is spanned by the unit vector
`√(1 - ‖a‖²) / (1 - conj(a) z)` for every `a ∈ 𝔻`. -/
theorem mobiusSubspace_orthogonal_eq_span (a : ℂ) (ha : ‖a‖ < 1) :
    (mobiusSubspace (d := 1) 0 a ha)ᗮ =
      ℂ ∙ ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) •
        szegoVec (fun _ : Fin 1 ↦ a) (mem_polydiskSet_iff.mpr fun _ ↦ ha)) := by
  have ha1 : (fun _ : Fin 1 ↦ a) ∈ polydiskSet 1 := mem_polydiskSet_iff.mpr fun _ ↦ ha
  have hsqrt_ne : (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg a])).ne'
  ext f; constructor
  · intro hf
    have hproj : mobiusProjOrthOp (d := 1) 0 a ha f = f :=
      Submodule.starProjection_eq_self_iff.mpr hf
    have hfeq : f = (((1 - (‖a‖ : ℂ) ^ 2) * evalPolydisk f (fun _ ↦ a)) /
        (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ)) •
        ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • szegoVec (fun _ : Fin 1 ↦ a) ha1) := by
      rw [smul_smul, div_mul_cancel₀ _ hsqrt_ne]
      refine sub_eq_zero.mp <| eq_zero_of_forall_evalPolydisk_eq_zero fun z hz ↦ ?_
      have hev : evalPolydisk f z = evalPolydisk (mobiusProjOrthOp 0 a ha f) z :=
        congrArg (fun u ↦ evalPolydisk u z) hproj.symm
      rw [evalPolydisk_sub, evalPolydisk_smul, hev, evalPolydisk_mobiusProjOrthOp 0 a ha f hz,
        evalPolydisk_szegoVec _ ha1 hz, szegoKernel_apply,
        show Function.update z (0 : Fin 1) a = fun _ ↦ a from by ext i; fin_cases i; simp,
        Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, div_eq_mul_inv,
        mul_comm (conj a) (z 0)]; ring
    rw [hfeq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro hf; rcases Submodule.mem_span_singleton.mp hf with ⟨c, rfl⟩
    rw [Submodule.mem_orthogonal]; rintro _ ⟨g, rfl⟩
    simp only [ContinuousLinearMap.coe_coe]
    rw [inner_smul_right, inner_smul_right, ← inner_conj_symm,
      inner_szegoVec_left (fun _ : Fin 1 ↦ a) ha1, evalPolydisk_mobiusShiftOp 0 a ha g ha1]; simp

theorem norm_unit_mobius_basis (a : ℂ) (ha : ‖a‖ < 1) :
    ‖(Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) •
      szegoVec (fun _ : Fin 1 ↦ a) (mem_polydiskSet_iff.mpr fun _ ↦ ha)‖ = 1 := by
  have hsq := norm_sq_szegoVec (fun _ : Fin 1 ↦ a) (mem_polydiskSet_iff.mpr fun _ ↦ ha)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hsq
  have hnorm : ‖szegoVec (fun _ : Fin 1 ↦ a) (mem_polydiskSet_iff.mpr fun _ ↦ ha)‖ =
      (Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_inv]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hnorm,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg a])).ne']

theorem finrank_mobiusSubspace_orthogonal (a : ℂ) (ha : ‖a‖ < 1) :
    Module.finrank ℂ (mobiusSubspace (d := 1) 0 a ha)ᗮ = 1 := by
  rw [mobiusSubspace_orthogonal_eq_span a ha]
  refine finrank_span_singleton fun h0 ↦ ?_
  have hn := congrArg norm h0; rw [norm_unit_mobius_basis a ha, norm_zero] at hn; norm_num at hn

theorem blaschkeSubspace_mobiusPoly_orthogonal_eq_span (a : ℂ) (ha : ‖a‖ < 1) (hne : a ≠ 0) :
    (blaschkeSubspace (mobiusPoly a ha hne))ᗮ =
      ℂ ∙ ((nu (mobiusPoly a ha hne) : ℂ) • invPolyElem (mobiusPoly a ha hne)) := by
  rw [nu_mobiusPoly a ha hne, invPolyElem_mobiusPoly a ha hne, mobiusPoly,
    ← mobiusSubspace_eq_blaschkeSubspace 0 a ha hne]
  exact mobiusSubspace_orthogonal_eq_span a ha

theorem finrank_blaschkeSubspace_mobiusPoly_orthogonal (a : ℂ) (ha : ‖a‖ < 1) (hne : a ≠ 0) :
    Module.finrank ℂ (blaschkeSubspace (mobiusPoly a ha hne))ᗮ = 1 := by
  rw [mobiusPoly, ← mobiusSubspace_eq_blaschkeSubspace 0 a ha hne]
  exact finrank_mobiusSubspace_orthogonal a ha

/-- 1D Möbius orthogonal projection formula for all `a ∈ 𝔻`. -/
theorem evalPolydisk_orthProj_mobius_general (a : ℂ) (ha : ‖a‖ < 1) (f : HardyPolydisk 1)
    {z : Fin 1 → ℂ} (hz : z ∈ polydiskSet 1) :
    evalPolydisk ((mobiusSubspace (d := 1) 0 a ha)ᗮ.starProjection f) z =
      ((1 - (‖a‖ : ℂ) ^ 2) / (1 - conj a * z 0)) * evalPolydisk f (fun _ ↦ a) := by
  have hupd : Function.update z (0 : Fin 1) a = fun _ ↦ a := by ext i; fin_cases i; simp
  simpa [mobiusProjOrthOp_def, hupd] using evalPolydisk_mobiusProjOrthOp 0 a ha f hz

/-- 1D Möbius orthogonal projection formula for `mobiusPoly a ha hne ∈ 𝒫_1`. -/
theorem evalPolydisk_orthProj_mobius (a : ℂ) (ha : ‖a‖ < 1) (hne : a ≠ 0) (f : HardyPolydisk 1)
    {z : Fin 1 → ℂ} (hz : z ∈ polydiskSet 1) :
    evalPolydisk ((blaschkeSubspace (mobiusPoly a ha hne))ᗮ.starProjection f) z =
      ((1 - (‖a‖ : ℂ) ^ 2) / (1 - conj a * z 0)) * evalPolydisk f (fun _ ↦ a) := by
  have heq : (blaschkeSubspace (mobiusPoly a ha hne))ᗮ = (mobiusSubspace (d := 1) 0 a ha)ᗮ := by
    rw [mobiusPoly, mobiusSubspace_eq_blaschkeSubspace 0 a ha hne]
  rw [starProjection_congr heq]
  exact evalPolydisk_orthProj_mobius_general a ha f hz

end Papers.arxiv_2603_07258
