module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21658.LengthFormula
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-!
# Rational Bivariate Growth Series and Specializations for Lamplighter Groups

Constructs the formal bivariate growth series `W(s, y)` of the lamplighter group `L_F = F ≀ ℤ`
in `ℤ[y, y⁻¹][[s]]`, disproves membership in `ℤ[[s]][y, y⁻¹]`
(`LaurentPolynomial (PowerSeries ℤ)`), proves the core-tail rational factorization via an
explicit three-part decomposition of elements with fixed cursor, and
derives the `y = 1` spherical and ball growth series identities as well as the `y⁰` relative
growth series of the base subgroup `B_F`.

## Main declarations (in `Papers.arxiv_2607_21658`)

* Series & erratum: `bivariateSeries`, `coeff_bivariateSeries`, `coeff_coeff_bivariateSeries`,
  `sphereFiberCount_natAbs_ge_one`, `not_exists_laurentPolynomial_powerSeries_eq_bivariateSeries`.
* Extension & fiber counts: `frozenDenom`, `invFrozenDenom`, `extSeries`, `coeff_extSeries`,
  `coe_sphereFiberCount_eq_coeff`.
* Bivariate rationality: `mapC`, `movingArg`, `yVar`, `yInvVar`, `bivariateSeries_eq_sum_geom`,
  `bivariateSeries_eq_mul_inv`, `bivariateSeries_mul_denom_eq`.
* `y = 1` specialization: `evalOne`, `map_evalOne_bivariateSeries`,
  `sphericalGrowthSeries_lamplighter`, `ballGrowthSeries_lamplighter`.
* Relative growth of `B_F`: `relSphericalGrowth`, `relBallGrowth`, `relSphericalGrowthSeries`,
  `relBallGrowthSeries`, `one_sub_X_mul_relBallGrowthSeries`,
  `relSphericalGrowthSeries_baseSubgroup`, `relBallGrowthSeries_baseSubgroup`.

## Source correspondence

Corresponds to Section 1 and Section 4 of
`arXiv:2607.21658v1`.

## Formalization Notes

* `not_exists_laurentPolynomial_powerSeries_eq_bivariateSeries`: the formal growth series
  `W(s, y)` lies in `ℤ[y, y⁻¹][[s]]` (`PowerSeries (LaurentPolynomial ℤ)`) and not in
  `ℤ[[s]][y, y⁻¹]` (`LaurentPolynomial (PowerSeries ℤ)`), because `S_j(|j|) ≥ 1` for all `j ∈ ℤ`.
-/

public section

namespace Papers.arxiv_2607_21658

/-! ### 1. Formal Bivariate Growth Series `W(s, y)` in `ℤ[y, y⁻¹][[s]]` -/

section BivariateDef

/-- The formal bivariate growth series `W(s, y) = ∑_{x ∈ L_F} s^{|x|} y^{π(x)}` in
`PowerSeries (LaurentPolynomial ℤ)`. -/
noncomputable def bivariateSeries (F : Type*) [Group F] [Fintype F] :
    PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun n : ℕ ↦
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      LaurentPolynomial.C (sphereFiberCount (stdGenFinset F) cursorHom j n : ℤ) *
        LaurentPolynomial.T j

/-- Definitional unfolding of `bivariateSeries`. -/
theorem bivariateSeries_def (F : Type*) [Group F] [Fintype F] :
    bivariateSeries F =
      PowerSeries.mk fun n : ℕ ↦
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          LaurentPolynomial.C (sphereFiberCount (stdGenFinset F) cursorHom j n : ℤ) *
            LaurentPolynomial.T j := by rfl

/-- The `s^n`-coefficient of `bivariateSeries F` in `LaurentPolynomial ℤ`. -/
@[simp]
theorem coeff_bivariateSeries (F : Type*) [Group F] [Fintype F] (n : ℕ) :
    PowerSeries.coeff n (bivariateSeries F) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        LaurentPolynomial.C (sphereFiberCount (stdGenFinset F) cursorHom j n : ℤ) *
          LaurentPolynomial.T j := by
  rw [bivariateSeries_def, PowerSeries.coeff_mk]

private lemma sphereFiberCount_eq_zero_of_lt_abs {F : Type*} [Group F] [Fintype F] {j : ℤ}
    {n : ℕ} (hj : (n : ℤ) < |j|) :
    sphereFiberCount (stdGenFinset F) cursorHom j n = 0 := by
  have h1 : ∀ s ∈ stdGenFinset F, |Multiplicative.toAdd (cursorHom s)| ≤ 1 := fun s hs ↦ by
    rw [toAdd_cursorHom]; exact abs_cursor_le_one_of_mem_stdGenFinset hs
  exact Nat.eq_zero_of_le_zero
    ((sphereFiberCount_le_fiberCount (stdGenFinset F) cursorHom j n).trans_eq
      (fiberCount_eq_zero_of_lt_abs h1 hj))

private lemma coeff_sum_C_mul_T {R : Type*} [Semiring R] (s : Finset ℤ) (a : ℤ → R)
    (j : ℤ) :
    (∑ k ∈ s, LaurentPolynomial.C (a k) * LaurentPolynomial.T k).coeff j =
      if j ∈ s then a j else 0 := by
  simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
  rw [AddMonoidAlgebra.coeff_sum]
  change (∑ k ∈ s, (Finsupp.single k (a k) : ℤ →₀ R)) j = _
  rw [Finset.sum_apply']
  by_cases hj : j ∈ s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
      Finset.sum_eq_single j (fun _ _ h ↦ Finsupp.single_eq_of_ne h.symm)
        (fun h ↦ absurd hj h), Finsupp.single_eq_same]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    exact Finset.sum_eq_zero fun _ hk ↦ Finsupp.single_eq_of_ne (fun h ↦ hj (h ▸ hk))

/-- For every `n : ℕ` and every `j : ℤ`, the `s^n y^j`-coefficient of `bivariateSeries F` equals
`sphereFiberCount (stdGenFinset F) cursorHom j n`. -/
theorem coeff_coeff_bivariateSeries (F : Type*) [Group F] [Fintype F] (n : ℕ) (j : ℤ) :
    (PowerSeries.coeff n (bivariateSeries F)).coeff j =
      (sphereFiberCount (stdGenFinset F) cursorHom j n : ℤ) := by
  rw [coeff_bivariateSeries, coeff_sum_C_mul_T]
  split_ifs with hj
  · rfl
  · rw [Finset.mem_Icc] at hj
    have hlt : (n : ℤ) < |j| := by rcases abs_cases j with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rw [sphereFiberCount_eq_zero_of_lt_abs hlt, Nat.cast_zero]

end BivariateDef

/-! ### 2. Case-1 Source Erratum Disproof: `W(s, y) ∉ ℤ[[s]][y, y⁻¹]` -/

section LaurentNonMembership

private lemma cursor_cursorShift_zpow {F : Type*} [Group F] (j : ℤ) :
    cursor ((cursorShift (F := F)) ^ j) = j := by
  rw [cursor_def, cursorShift_zpow]; simp

private lemma wordLength_cursorShift_zpow {F : Type*} [Group F] [Fintype F] (j : ℤ) :
    Group.wordLength (stdGenFinset F : Set (Lamplighter F)) ((cursorShift (F := F)) ^ j) =
      j.natAbs := by
  have hsupp : lampSupport ((cursorShift (F := F)) ^ j) = ∅ := by
    ext i; rw [mem_lampSupport_iff, cursorShift_zpow]; simp
  have hlamp : lampCount ((cursorShift (F := F)) ^ j) = 0 := by
    rw [lampCount_def, hsupp, Finset.card_empty]
  have hhull : ∀ y ∈ hullFinset ((cursorShift (F := F)) ^ j), y = 0 ∨ y = j := fun y hy ↦ by
    rw [hullFinset_def, hsupp, cursor_cursorShift_zpow] at hy
    simpa [Finset.mem_insert, Finset.mem_singleton] using hy
  have heL : leftExt ((cursorShift (F := F)) ^ j) = 0 := by
    have hle := hullLeft_le_min_zero_cursor ((cursorShift (F := F)) ^ j)
    have hge : min 0 j ≤ hullLeft ((cursorShift (F := F)) ^ j) := by
      rw [hullLeft_def, Finset.le_min'_iff]; intro y hy
      rcases hhull y hy with rfl | rfl <;> omega
    rw [cursor_cursorShift_zpow] at hle
    zify; rw [coe_leftExt, cursor_cursorShift_zpow, le_antisymm hle hge, sub_self]
  have heR : rightExt ((cursorShift (F := F)) ^ j) = 0 := by
    have hge := max_zero_cursor_le_hullRight ((cursorShift (F := F)) ^ j)
    have hle : hullRight ((cursorShift (F := F)) ^ j) ≤ max 0 j := by
      rw [hullRight_def, Finset.max'_le_iff]; intro y hy
      rcases hhull y hy with rfl | rfl <;> omega
    rw [cursor_cursorShift_zpow] at hge
    zify; rw [coe_rightExt, cursor_cursorShift_zpow, le_antisymm hle hge, sub_self]
  rw [wordLength_lamplighter_eq_add_ext, hlamp, cursor_cursorShift_zpow, heL, heR]; omega

/-- For every `j : ℤ`, there is at least one element of `L_F` at cursor `j` of length `|j|`
(namely `t^j`), so `1 ≤ S_j(|j|)`. -/
theorem sphereFiberCount_natAbs_ge_one {F : Type*} [Group F] [Fintype F] (j : ℤ) :
    1 ≤ sphereFiberCount (stdGenFinset F) cursorHom j j.natAbs := by
  classical
  rw [← card_sphereFiberFinset, Finset.one_le_card]
  refine ⟨cursorShift ^ j, mem_sphereFiberFinset_iff.mpr ⟨?_, wordLength_cursorShift_zpow j, ?_⟩⟩
  · exact (closure_stdGenFinset_eq_top (F := F)).symm ▸ Subgroup.mem_top _
  · rw [toAdd_cursorHom, cursor_cursorShift_zpow]

/-- **Case-1 source erratum**: the bivariate growth series `W(s, y)` cannot lie in
`ℤ[[s]][y, y⁻¹]` (`LaurentPolynomial (PowerSeries ℤ)`), because every Laurent polynomial has
finitely supported `y`-exponents whereas `S_j(|j|) ≥ 1` for all `j ∈ ℤ`. -/
theorem not_exists_laurentPolynomial_powerSeries_eq_bivariateSeries
    (F : Type*) [Group F] [Fintype F] :
    ¬ ∃ f : LaurentPolynomial (PowerSeries ℤ),
      ∀ (n : ℕ) (j : ℤ),
        PowerSeries.coeff n (f.coeff j) =
          (PowerSeries.coeff n (bivariateSeries F)).coeff j := by
  rintro ⟨f, hf⟩
  let m : ℕ := f.coeff.support.sup Int.natAbs
  let j : ℤ := (m : ℤ) + 1
  have hj_notMem : j ∉ f.coeff.support := fun hmem ↦ by
    have hle : j.natAbs ≤ m := Finset.le_sup hmem; omega
  have hlhs := hf j.natAbs j
  rw [Finsupp.notMem_support_iff.mp hj_notMem, map_zero, coeff_coeff_bivariateSeries] at hlhs
  have hge := sphereFiberCount_natAbs_ge_one (F := F) j; omega

end LaurentNonMembership

/-! ### 3. Univariate Extension Factor `P(s)` and Core-Tail Rational Factorization -/

section ExtensionSeries

/-- The frozen denominator polynomial `1 - s^2 (1 + r s)` in `PowerSeries ℤ`. -/
noncomputable def frozenDenom (r : ℕ) : PowerSeries ℤ :=
  1 - PowerSeries.X ^ 2 * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X)

/-- Definitional unfolding of `frozenDenom`. -/
theorem frozenDenom_def (r : ℕ) :
    frozenDenom r = 1 - PowerSeries.X ^ 2 * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X) := by rfl

/-- The constant coefficient of `frozenDenom r` is `1`. -/
@[simp]
theorem constantCoeff_frozenDenom (r : ℕ) : PowerSeries.constantCoeff (frozenDenom r) = 1 := by
  rw [frozenDenom_def]; simp

/-- The formal power-series inverse `(1 - s^2 (1 + r s))⁻¹` in `PowerSeries ℤ`. -/
noncomputable def invFrozenDenom (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (frozenDenom r) 1

/-- Definitional unfolding of `invFrozenDenom`. -/
theorem invFrozenDenom_def (r : ℕ) :
    invFrozenDenom r = PowerSeries.invOfUnit (frozenDenom r) 1 := by rfl

/-- The constant coefficient of `invFrozenDenom r` is `1`. -/
@[simp]
theorem constantCoeff_invFrozenDenom (r : ℕ) :
    PowerSeries.constantCoeff (invFrozenDenom r) = 1 := by
  rw [invFrozenDenom_def, PowerSeries.constantCoeff_invOfUnit]; simp

/-- `frozenDenom r * invFrozenDenom r = 1`. -/
@[simp]
theorem frozenDenom_mul_invFrozenDenom (r : ℕ) :
    frozenDenom r * invFrozenDenom r = 1 := by
  rw [invFrozenDenom_def]; exact PowerSeries.mul_invOfUnit (frozenDenom r) 1 (by simp)

/-- `invFrozenDenom r * frozenDenom r = 1`. -/
@[simp]
theorem invFrozenDenom_mul_frozenDenom (r : ℕ) :
    invFrozenDenom r * frozenDenom r = 1 := by
  rw [mul_comm]; exact frozenDenom_mul_invFrozenDenom r

/-- The univariate extension factor `P(s) = (1 - s^2) / (1 - s^2 (1 + r s))`. -/
noncomputable def extSeries (r : ℕ) : PowerSeries ℤ :=
  (1 - PowerSeries.X ^ 2) * invFrozenDenom r

/-- Definitional unfolding of `extSeries`. -/
theorem extSeries_def (r : ℕ) :
    extSeries r = (1 - PowerSeries.X ^ 2) * invFrozenDenom r := by rfl

/-- The constant coefficient of `extSeries r` is `1`. -/
@[simp]
theorem constantCoeff_extSeries (r : ℕ) :
    PowerSeries.constantCoeff (extSeries r) = 1 := by
  simp [extSeries_def]

/-- `frozenDenom r * extSeries r = 1 - s^2`. -/
theorem frozenDenom_mul_extSeries (r : ℕ) :
    frozenDenom r * extSeries r = 1 - PowerSeries.X ^ 2 := by
  rw [extSeries_def, mul_left_comm, frozenDenom_mul_invFrozenDenom, mul_one]

/-- `extSeries r * frozenDenom r = 1 - s^2`. -/
theorem extSeries_mul_frozenDenom (r : ℕ) :
    extSeries r * frozenDenom r = 1 - PowerSeries.X ^ 2 := by
  rw [mul_comm, frozenDenom_mul_extSeries]

/-- Additive form `P(s) = 1 + r s^3 / (1 - s^2 (1 + r s))` in `PowerSeries ℤ`. -/
theorem extSeries_eq_one_add (r : ℕ) :
    extSeries r = 1 + (PowerSeries.C (r : ℤ) * PowerSeries.X ^ 3) * invFrozenDenom r := by
  rw [extSeries_def, show (1 - PowerSeries.X ^ 2 : PowerSeries ℤ) =
      frozenDenom r + PowerSeries.C (r : ℤ) * PowerSeries.X ^ 3 by rw [frozenDenom_def]; ring,
    add_mul, frozenDenom_mul_invFrozenDenom]

/-- Coefficient formula for `frozenDenom r`. -/
theorem coeff_frozenDenom (r n : ℕ) :
    PowerSeries.coeff n (frozenDenom r) =
      if n = 0 then 1 else if n = 2 then -1 else if n = 3 then -(r : ℤ) else 0 := by
  rw [show frozenDenom r = 1 - PowerSeries.X ^ 2 - PowerSeries.C (r : ℤ) * PowerSeries.X ^ 3
    by rw [frozenDenom_def]; ring, map_sub, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n 2 with rfl | h2
    · simp
    · by_cases h3 : n = 3 <;> simp [h0, h2, h3]

private lemma coeff_invOfUnit_one_sub_eq {R : Type*} [CommRing R] {u : PowerSeries R}
    (hu : PowerSeries.constantCoeff u = 0) {N m : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (PowerSeries.invOfUnit (1 - u) 1) =
      PowerSeries.coeff m (∑ k ∈ Finset.range (N + 1), u ^ k) := by
  have hmul : PowerSeries.invOfUnit (1 - u) 1 * ((1 - u) * ∑ k ∈ Finset.range (N + 1), u ^ k) =
      PowerSeries.invOfUnit (1 - u) 1 * (1 - u ^ (N + 1)) := by
    rw [show (1 - u) * ∑ k ∈ Finset.range (N + 1), u ^ k = 1 - u ^ (N + 1) by
      linear_combination -mul_geom_sum u (N + 1)]
  rw [← mul_assoc, PowerSeries.invOfUnit_mul (1 - u) 1 (by simp [hu]), one_mul, mul_sub,
    mul_one] at hmul
  have hdvd : PowerSeries.X ^ (N + 1) ∣ PowerSeries.invOfUnit (1 - u) 1 * u ^ (N + 1) :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hu) (N + 1)) _
  have hcoeff := congrArg (PowerSeries.coeff m) hmul
  rwa [map_sub, PowerSeries.X_pow_dvd_iff.mp hdvd m (Nat.lt_succ_of_le hm), sub_zero,
    eq_comm] at hcoeff

private lemma coeff_mul_eq_of_le {R : Type*} [CommSemiring R] (P Q₁ Q₂ : PowerSeries R) {n : ℕ}
    (hQ : ∀ m ≤ n, PowerSeries.coeff m Q₁ = PowerSeries.coeff m Q₂) :
    PowerSeries.coeff n (P * Q₁) = PowerSeries.coeff n (P * Q₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [hQ p.2 ((Finset.mem_antidiagonal.mp hp).symm ▸ Nat.le_add_left p.2 p.1)]

private lemma coeff_one_add_C_mul_X_pow (r M m : ℕ) :
    PowerSeries.coeff m ((1 + PowerSeries.C (r : ℤ) * PowerSeries.X) ^ M) =
      (M.choose m : ℤ) * (r : ℤ) ^ m := by
  rw [add_comm 1, add_pow]; simp only [one_pow, mul_one, mul_pow, map_sum]
  have hterm : ∀ k : ℕ, PowerSeries.coeff m
        ((PowerSeries.C (r : ℤ) ^ k * PowerSeries.X ^ k) * (M.choose k : PowerSeries ℤ)) =
      if m = k then (M.choose k : ℤ) * (r : ℤ) ^ k else 0 := fun k ↦ by
    rw [← map_natCast PowerSeries.C (M.choose k), mul_comm, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp [mul_comm]
  simp_rw [hterm]
  by_cases hm : m ≤ M
  · rw [Finset.sum_eq_single m (fun _ _ h ↦ ite_eq_right_iff.mpr fun e ↦ absurd e.symm h)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) h)]
    simp only [↓reduceIte]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hm), Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hm

/-- Exact coefficient formula for `extSeries r`. -/
theorem coeff_extSeries (r n : ℕ) :
    PowerSeries.coeff n (extSeries r) =
      if n = 0 then 1
      else ∑ E ∈ Finset.Icc 1 (n / 2),
        if 2 * E + 1 ≤ n then
          (r : ℤ) * ((E - 1).choose (n - (2 * E + 1)) : ℤ) * (r : ℤ) ^ (n - (2 * E + 1))
        else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), extSeries_eq_one_add, map_add,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hn), zero_add]
    let u : PowerSeries ℤ := PowerSeries.X ^ 2 * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X)
    rw [coeff_mul_eq_of_le (PowerSeries.C (r : ℤ) * PowerSeries.X ^ 3)
        (invFrozenDenom r) (∑ k ∈ Finset.range (n + 1), u ^ k)
        (fun m hm ↦ by rw [invFrozenDenom_def]; exact coeff_invOfUnit_one_sub_eq (by simp) hm),
      Finset.mul_sum, map_sum]
    let f : ℕ → ℤ := fun k ↦
      if 2 * (k + 1) + 1 ≤ n then
        (r : ℤ) * (k.choose (n - (2 * (k + 1) + 1)) : ℤ) * (r : ℤ) ^ (n - (2 * (k + 1) + 1))
      else 0
    have hterm : ∀ k : ℕ,
        PowerSeries.coeff n ((PowerSeries.C (r : ℤ) * PowerSeries.X ^ 3) * u ^ k) =
          f k := fun k ↦ by
      rw [show (PowerSeries.C (r : ℤ) * PowerSeries.X ^ 3) * u ^ k =
          PowerSeries.X ^ (2 * (k + 1) + 1) *
            (PowerSeries.C (r : ℤ) * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X) ^ k) by
          dsimp only [u]; rw [mul_pow, ← pow_mul, show 2 * (k + 1) + 1 = 3 + 2 * k by omega,
            pow_add]; ring,
        PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · rw [PowerSeries.coeff_C_mul, coeff_one_add_C_mul_X_pow]
        simp only [f, hle, ↓reduceIte]; ring
      · simp only [f, hle, ↓reduceIte]
    simp_rw [hterm]
    let S : Finset ℕ := (Finset.Icc 1 (n / 2)).image (· - 1)
    have hsub : S ⊆ Finset.range (n + 1) := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨E, hE, rfl⟩
      rw [Finset.mem_Icc] at hE; exact Finset.mem_range.mpr (by omega)
    have hzero : ∀ k ∈ Finset.range (n + 1), k ∉ S → f k = 0 := fun k _ hnot ↦
      ite_eq_right_iff.mpr fun hle ↦ absurd (Finset.mem_image.mpr
        ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩) hnot
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
    · exact Finset.sum_congr rfl fun E hE ↦ by
        simp only [f, Nat.sub_add_cancel (Finset.mem_Icc.mp hE).1]
    · intro E₁ hE₁ E₂ hE₂ heq; dsimp only at heq
      have h1 := (Finset.mem_Icc.mp hE₁).1; have h2 := (Finset.mem_Icc.mp hE₂).1; omega

end ExtensionSeries

/-! ### 4. Three-Part Combinatorial Decomposition of Fixed-Cursor Spheres -/

section CombinatorialSplit

private noncomputable def finLampWeight {F : Type*} [Group F] {M : ℕ} (g : Fin M → F) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin M ↦ g i ≠ 1).card

private lemma finLampWeight_zero {F : Type*} [Group F] (g : Fin 0 → F) :
    finLampWeight g = 0 := by classical simp [finLampWeight]

private lemma finLampWeight_succ_eq_one {F : Type*} [Group F] {M : ℕ} {g : Fin (M + 1) → F}
    (hg0 : g 0 = 1) : finLampWeight g = finLampWeight (fun i : Fin M ↦ g i.succ) := by
  classical simp only [finLampWeight, Finset.card_filter, Fin.sum_univ_succ]; simp [hg0]

private lemma finLampWeight_succ_ne_one {F : Type*} [Group F] {M : ℕ} {g : Fin (M + 1) → F}
    (hg0 : g 0 ≠ 1) : finLampWeight g = 1 + finLampWeight (fun i : Fin M ↦ g i.succ) := by
  classical simp only [finLampWeight, Finset.card_filter, Fin.sum_univ_succ]; simp [hg0]

private noncomputable def finLampCount (F : Type*) [Group F] (M m : ℕ) : ℕ :=
  Nat.card {g : Fin M → F // finLampWeight g = m}

private lemma natCard_ne_one (F : Type*) [Group F] [Fintype F] :
    Nat.card {c : F // c ≠ 1} = Fintype.card F - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun c : F ↦ c ≠ 1) = Finset.univ.erase 1 := by
    ext c; simp [Finset.mem_erase]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ]

private lemma finLampCount_zero (F : Type*) [Group F] (m : ℕ) :
    finLampCount F 0 m = if m = 0 then 1 else 0 := by
  rw [finLampCount]; rcases eq_or_ne m 0 with rfl | hm
  · have : Unique {g : Fin 0 → F // finLampWeight g = 0} :=
      ⟨⟨Fin.elim0, finLampWeight_zero _⟩, fun _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    simp
  · have : IsEmpty {g : Fin 0 → F // finLampWeight g = m} :=
      ⟨fun g ↦ hm (g.2.symm.trans (finLampWeight_zero g.1))⟩
    simp [hm]

private lemma finLampCount_succ_zero (F : Type*) [Group F] (M : ℕ) :
    finLampCount F (M + 1) 0 = finLampCount F M 0 := by
  rw [finLampCount, finLampCount]
  have hg0 : ∀ g : {g : Fin (M + 1) → F // finLampWeight g = 0}, g.1 0 = 1 := fun g ↦ by
    by_contra hne; have h := finLampWeight_succ_ne_one hne; rw [g.2] at h; omega
  exact Nat.card_congr
    { toFun := fun g ↦ ⟨fun i ↦ g.1 i.succ, (finLampWeight_succ_eq_one (hg0 g)).symm.trans g.2⟩
      invFun := fun g ↦ ⟨Fin.cons 1 g.1,
        (finLampWeight_succ_eq_one (g := Fin.cons 1 g.1) (Fin.cons_zero _ _)).trans
          (by simp only [Fin.cons_succ]; exact g.2)⟩
      left_inv := fun g ↦ Subtype.ext <| funext <| Fin.cases (by simp [hg0 g]) (fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl }

private lemma finLampCount_succ_succ (F : Type*) [Group F] [Fintype F] (M m : ℕ) :
    finLampCount F (M + 1) (m + 1) =
      finLampCount F M (m + 1) + (Fintype.card F - 1) * finLampCount F M m := by
  rw [finLampCount, finLampCount, finLampCount, ← natCard_ne_one F, ← Nat.card_prod,
    ← Nat.card_sum]
  classical
  exact Nat.card_congr
    { toFun := fun g ↦
        if hg0 : g.1 0 = 1 then
          Sum.inl ⟨fun i ↦ g.1 i.succ, (finLampWeight_succ_eq_one hg0).symm.trans g.2⟩
        else Sum.inr (⟨g.1 0, hg0⟩, ⟨fun i ↦ g.1 i.succ, by
          have h := finLampWeight_succ_ne_one hg0; rw [g.2] at h; omega⟩)
      invFun := Sum.elim
        (fun g' ↦ ⟨Fin.cons 1 g'.1, (finLampWeight_succ_eq_one (Fin.cons_zero _ _)).trans
          (by simp only [Fin.cons_succ]; exact g'.2)⟩)
        (fun p ↦ ⟨Fin.cons p.1.1 p.2.1,
          (finLampWeight_succ_ne_one (g := Fin.cons p.1.1 p.2.1) (by simpa using p.1.2)).trans
            (by simp only [Fin.cons_succ, p.2.2]; omega)⟩)
      left_inv := fun g ↦ Subtype.ext <| funext <| by
        by_cases hg0 : g.1 0 = 1
        · simp only [dite_eq_left hg0, Sum.elim_inl]
          exact Fin.cases (by simp [hg0]) (fun _ ↦ rfl)
        · simp only [dite_eq_right hg0, Sum.elim_inr]; exact Fin.cases rfl (fun _ ↦ rfl)
      right_inv := by
        rintro (g' | ⟨⟨c, hc⟩, g'⟩)
        · simp only [Sum.elim_inl, Fin.cons_zero, dite_true]; rfl
        · simp only [Sum.elim_inr, Fin.cons_zero, dite_eq_right hc]; rfl }

private lemma powerSeries_finLampCount (F : Type*) [Group F] [Fintype F] (M : ℕ) :
    PowerSeries.mk (fun m ↦ (finLampCount F M m : ℤ)) =
      (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) ^ M := by
  induction M with
  | zero =>
    ext m; rw [PowerSeries.coeff_mk, pow_zero, PowerSeries.coeff_one, finLampCount_zero]
    split_ifs <;> simp
  | succ M ih =>
    rw [pow_succ', ← ih, add_mul, one_mul]; ext (_ | m)
    · rw [PowerSeries.coeff_mk, finLampCount_succ_zero, map_add, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero,
        PowerSeries.coeff_mk]
    · rw [PowerSeries.coeff_mk, finLampCount_succ_succ, Nat.cast_add, Nat.cast_mul, map_add,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]

private lemma finLampCount_eq_choose (F : Type*) [Group F] [Fintype F] (M m : ℕ) :
    (finLampCount F M m : ℤ) = (M.choose m : ℤ) * ((Fintype.card F - 1 : ℕ) : ℤ) ^ m := by
  have h := congrArg (PowerSeries.coeff m) (powerSeries_finLampCount F M)
  rwa [PowerSeries.coeff_mk, coeff_one_add_C_mul_X_pow] at h

private noncomputable def extLen {F : Type*} [Group F] (f : RestrictedBase F ℕ) : ℕ := by
  classical exact if h : f.support.Nonempty then f.support.max' h + 1 else 0

private noncomputable def extWeight {F : Type*} [Group F] (f : RestrictedBase F ℕ) : ℕ :=
  2 * extLen f + f.support.card

private lemma extWeight_one {F : Type*} [Group F] : extWeight (1 : RestrictedBase F ℕ) = 0 := by
  classical simp [extWeight, extLen, RestrictedBase.support_one]

private lemma extWeight_eq_zero_iff {F : Type*} [Group F] {f : RestrictedBase F ℕ} :
    extWeight f = 0 ↔ f = 1 :=
  ⟨fun h ↦ RestrictedBase.support_eq_empty_iff.mp
      (Finset.card_eq_zero.mp (by rw [extWeight] at h; omega)),
    fun h ↦ h ▸ extWeight_one⟩

private lemma extLen_pos_of_extWeight_pos {F : Type*} [Group F] {f : RestrictedBase F ℕ}
    (h : 1 ≤ extWeight f) : 1 ≤ extLen f := by
  classical
  by_contra h0
  have hem : ¬ f.support.Nonempty := fun hne ↦ by
    have h' : extLen f = 0 := by omega
    rw [extLen, dite_eq_left hne] at h'; omega
  rw [Finset.not_nonempty_iff_eq_empty, RestrictedBase.support_eq_empty_iff] at hem
  rw [hem, extWeight_one] at h; omega

private lemma support_card_of_extLen_pos {F : Type*} [Group F] {f : RestrictedBase F ℕ}
    {E : ℕ} (hE : extLen f = E) (hpos : 1 ≤ E) :
    (f : ℕ → F) (E - 1) ≠ 1 ∧
      f.support.card = 1 + finLampWeight (fun i : Fin (E - 1) ↦ (f : ℕ → F) i.1) := by
  classical
  have hne : f.support.Nonempty := by by_contra h; rw [extLen, dite_eq_right h] at hE; omega
  rw [extLen, dite_eq_left hne] at hE
  have hmax : f.support.max' hne = E - 1 := by omega
  have hne1 : (f : ℕ → F) (E - 1) ≠ 1 :=
    RestrictedBase.mem_support_iff.mp (hmax ▸ Finset.max'_mem f.support hne)
  let s' : Finset ℕ := (Finset.range (E - 1)).filter fun u ↦ (f : ℕ → F) u ≠ 1
  have hpart : f.support = insert (E - 1) s' := by
    ext u; simp only [Finset.mem_insert, s', Finset.mem_filter, Finset.mem_range,
      RestrictedBase.mem_support_iff]
    refine ⟨fun hu ↦ (eq_or_lt_of_le (hmax ▸ Finset.le_max' f.support u
        (RestrictedBase.mem_support_iff.mpr hu))).imp id (⟨·, hu⟩),
      by rintro (rfl | ⟨_, hu⟩) <;> assumption⟩
  have hs'_card : s'.card = finLampWeight (fun i : Fin (E - 1) ↦ (f : ℕ → F) i.1) :=
    Finset.card_bij (fun u hu ↦ ⟨u, Finset.mem_range.mp (Finset.mem_filter.mp hu).1⟩)
      (fun _ hu ↦ by simp [(Finset.mem_filter.mp hu).2]) (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr i.2, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
  rw [hpart, Finset.card_insert_of_notMem (by simp [s']), hs'_card, add_comm]; exact ⟨hne1, rfl⟩

private noncomputable def mkExtFun {F : Type*} [Group F] {E : ℕ} (hE1 : 1 ≤ E) (c : F)
    (g : Fin (E - 1) → F) : RestrictedBase F ℕ :=
  let fn : ℕ → F := fun u ↦ if h : u < E - 1 then g ⟨u, h⟩ else if u = E - 1 then c else 1
  ⟨fn, Subgroup.mem_restrictedPi.mpr <|
    (Finset.finite_toSet (Finset.range E)).subset fun u hu ↦ by
      rw [Function.mem_mulSupport] at hu; simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hnot
      exact hu (by simp [fn, show ¬ u < E - 1 by omega, show u ≠ E - 1 by omega])⟩

private lemma mkExtFun_apply {F : Type*} [Group F] {E : ℕ} (hE1 : 1 ≤ E) (c : F)
    (g : Fin (E - 1) → F) (u : ℕ) :
    (mkExtFun hE1 c g : ℕ → F) u =
      if h : u < E - 1 then g ⟨u, h⟩ else if u = E - 1 then c else 1 := rfl

private lemma extLen_mkExtFun {F : Type*} [Group F] {E : ℕ} (hE1 : 1 ≤ E) {c : F}
    (hc : c ≠ 1) (g : Fin (E - 1) → F) : extLen (mkExtFun hE1 c g) = E := by
  classical
  have hmem : E - 1 ∈ (mkExtFun hE1 c g).support := by
    rw [RestrictedBase.mem_support_iff, mkExtFun_apply]; simpa [Nat.lt_irrefl] using hc
  have hmax : (mkExtFun hE1 c g).support.max' ⟨E - 1, hmem⟩ = E - 1 :=
    le_antisymm ((Finset.max'_le_iff _ _).mpr fun u hu ↦ by
      rw [RestrictedBase.mem_support_iff, mkExtFun_apply] at hu; by_contra hgt
      exact hu (by simp [show ¬ u < E - 1 by omega, show u ≠ E - 1 by omega]))
      (Finset.le_max' _ _ hmem)
  rw [extLen, dite_eq_left ⟨E - 1, hmem⟩, hmax]; omega

private lemma sigma_prod_eq {α : Type} {γ : Type*} {β : α → Type*}
    {p₁ p₂ : Σ a : α, γ × β a} (ha : p₁.1 = p₂.1) (hc : p₁.2.1 = p₂.2.1)
    (hg : HEq p₁.2.2 p₂.2.2) : p₁ = p₂ := by
  rcases p₁ with ⟨_, _, _⟩; rcases p₂ with ⟨_, _, _⟩
  dsimp only at ha hc hg; subst ha; subst hc; cases hg; rfl

private lemma subtype_fin_fun_heq {F : Type*} [Group F] {E₁ E₂ a : ℕ} (hE : E₁ = E₂)
    {g₁ : {g : Fin (E₁ - 1) → F // 2 * E₁ + 1 + finLampWeight g = a}}
    {g₂ : {g : Fin (E₂ - 1) → F // 2 * E₂ + 1 + finLampWeight g = a}}
    (hg : ∀ i : Fin (E₁ - 1), g₁.1 i = g₂.1 ⟨i.1, hE ▸ i.2⟩) : HEq g₁ g₂ := by
  subst hE; exact heq_of_eq (Subtype.ext (funext hg))

private lemma extSubtype_equiv_sigma {F : Type*} [Group F] {a : ℕ} (ha : 1 ≤ a) :
    Nonempty
      ({f : RestrictedBase F ℕ // extWeight f = a} ≃
        Σ E : Finset.Icc 1 (a / 2),
          {c : F // c ≠ 1} × {g : Fin (E.1 - 1) → F // 2 * E.1 + 1 + finLampWeight g = a}) := by
  classical
  refine ⟨
    { toFun := fun f ↦
        have hpos : 1 ≤ extLen f.1 := extLen_pos_of_extWeight_pos (by rw [f.2]; exact ha)
        have hE_le : extLen f.1 ≤ a / 2 := by have := f.2; rw [extWeight] at this; omega
        have hspec := support_card_of_extLen_pos (f := f.1) rfl hpos
        ⟨⟨extLen f.1, Finset.mem_Icc.mpr ⟨hpos, hE_le⟩⟩,
          ⟨(f.1 : ℕ → F) (extLen f.1 - 1), hspec.1⟩,
          ⟨fun i ↦ (f.1 : ℕ → F) i.1, by
            have := f.2; rw [extWeight, hspec.2] at this; dsimp only; omega⟩⟩
      invFun := fun p ↦
        have hE1 : 1 ≤ p.1.1 := (Finset.mem_Icc.mp p.1.2).1
        let f := mkExtFun hE1 p.2.1.1 p.2.2.1
        have hext : extLen f = p.1.1 := extLen_mkExtFun hE1 p.2.1.2 p.2.2.1
        have hg_eq : (fun i : Fin (p.1.1 - 1) ↦ (f : ℕ → F) i.1) = p.2.2.1 := by
          ext i; rw [mkExtFun_apply]; simp [i.2]
        ⟨f, by
          rw [extWeight, hext, (support_card_of_extLen_pos hext hE1).2, hg_eq]
          have := p.2.2.2; omega⟩
      left_inv := fun f ↦ by
        ext u; dsimp only; rw [mkExtFun_apply]
        have hpos : 1 ≤ extLen f.1 := extLen_pos_of_extWeight_pos (by rw [f.2]; exact ha)
        split_ifs with hu1 hu2
        · rfl
        · rw [hu2]
        · by_contra hne
          have hne' : f.1.support.Nonempty :=
            ⟨u, RestrictedBase.mem_support_iff.mpr (Ne.symm hne)⟩
          have hle := Finset.le_max' f.1.support u
            (RestrictedBase.mem_support_iff.mpr (Ne.symm hne))
          have hE : extLen f.1 = f.1.support.max' hne' + 1 := by rw [extLen, dite_eq_left hne']
          omega
      right_inv := fun ⟨⟨E, hE⟩, ⟨c, hc⟩, ⟨g, hg⟩⟩ ↦ by
        have hE1 : 1 ≤ E := (Finset.mem_Icc.mp hE).1
        let f : RestrictedBase F ℕ := mkExtFun hE1 c g
        have hext : extLen f = E := extLen_mkExtFun hE1 hc g
        refine sigma_prod_eq (Subtype.ext (show extLen f = E from hext))
          (Subtype.ext (by
            change (f : ℕ → F) (extLen f - 1) = c; rw [hext, mkExtFun_apply]; simp))
          (subtype_fin_fun_heq (E₁ := extLen f) (E₂ := E) hext fun i ↦ ?_)
        change (f : ℕ → F) i.1 = g ⟨i.1, _⟩; rw [mkExtFun_apply, dite_eq_left (by omega)] }⟩

private lemma finite_extWeight_eq (F : Type*) [Group F] [Finite F] (a : ℕ) :
    Finite {f : RestrictedBase F ℕ // extWeight f = a} := by
  rcases eq_or_ne a 0 with rfl | ha
  · have : Unique {f : RestrictedBase F ℕ // extWeight f = 0} :=
      ⟨⟨1, extWeight_one⟩, fun f ↦ Subtype.ext (extWeight_eq_zero_iff.mp f.2)⟩
    infer_instance
  · obtain ⟨e⟩ := extSubtype_equiv_sigma (F := F) (Nat.pos_of_ne_zero ha)
    exact Finite.of_equiv _ e.symm

private noncomputable def extCount (F : Type*) [Group F] (a : ℕ) : ℕ :=
  Nat.card {f : RestrictedBase F ℕ // extWeight f = a}

private lemma coe_extCount_eq_coeff (F : Type*) [Group F] [Fintype F] (a : ℕ) :
    (extCount F a : ℤ) = PowerSeries.coeff a (extSeries (Fintype.card F - 1)) := by
  rw [coeff_extSeries]; rcases eq_or_ne a 0 with rfl | ha
  · simp only [↓reduceIte, extCount]
    have : Unique {f : RestrictedBase F ℕ // extWeight f = 0} :=
      ⟨⟨1, extWeight_one⟩, fun f ↦ Subtype.ext (extWeight_eq_zero_iff.mp f.2)⟩
    rw [Nat.card_unique, Nat.cast_one]
  · simp only [ha, ↓reduceIte, extCount]
    obtain ⟨e⟩ := extSubtype_equiv_sigma (F := F) (Nat.pos_of_ne_zero ha)
    rw [Nat.card_congr e]
    classical
    have : Fintype {c : F // c ≠ 1} := Fintype.ofFinite _
    have (E : Finset.Icc 1 (a / 2)) :
        Fintype {g : Fin (E.1 - 1) → F // 2 * E.1 + 1 + finLampWeight g = a} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]; simp_rw [Fintype.card_prod]
    conv_lhs => simp only [← Nat.card_eq_fintype_card]
    rw [Finset.sum_coe_sort (Finset.Icc 1 (a / 2)) (fun E : ℕ ↦
        Nat.card {c : F // c ≠ 1} *
          Nat.card {g : Fin (E - 1) → F // 2 * E + 1 + finLampWeight g = a}), Nat.cast_sum]
    refine Finset.sum_congr rfl fun E _ ↦ ?_; rw [natCard_ne_one]
    split_ifs with hle
    · rw [show Nat.card {g : Fin (E - 1) → F // 2 * E + 1 + finLampWeight g = a} =
          finLampCount F (E - 1) (a - (2 * E + 1)) from
        Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by dsimp; omega),
        Nat.cast_mul, finLampCount_eq_choose]; ring
    · have : IsEmpty {g : Fin (E - 1) → F // 2 * E + 1 + finLampWeight g = a} :=
        ⟨fun g ↦ hle (g.2 ▸ Nat.le_add_right _ _)⟩
      rw [Nat.card_of_isEmpty, mul_zero, Nat.cast_zero]

private noncomputable def coreWeight {F : Type*} [Group F] {j : ℕ} (g : Fin (j + 1) → F) : ℕ :=
  j + finLampWeight g

private noncomputable def coreCount (F : Type*) [Group F] (j b : ℕ) : ℕ :=
  Nat.card {g : Fin (j + 1) → F // coreWeight g = b}

private lemma coe_coreCount_eq_coeff (F : Type*) [Group F] [Fintype F] (j b : ℕ) :
    (coreCount F j b : ℤ) =
      PowerSeries.coeff b
        ((1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) ^ (j + 1) *
          PowerSeries.X ^ j) := by
  rw [PowerSeries.coeff_mul_X_pow']; split_ifs with hjb
  · have hcoeff := congrArg (PowerSeries.coeff (b - j)) (powerSeries_finLampCount F (j + 1))
    rw [PowerSeries.coeff_mk] at hcoeff; rw [← hcoeff, coreCount, finLampCount]; congr 1
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun g ↦ by simp [coreWeight]; omega)
  · rw [coreCount]
    have : IsEmpty {g : Fin (j + 1) → F // coreWeight g = b} :=
      ⟨fun g ↦ hjb (g.2 ▸ Nat.le_add_right j _)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

private noncomputable def splitLamplighterEquiv (F : Type*) [Group F] (j : ℕ) :
    {x : Lamplighter F // cursor x = (j : ℤ)} ≃
      RestrictedBase F ℕ × (Fin (j + 1) → F) × RestrictedBase F ℕ where
  toFun x :=
    let η : ℤ → F := fun i ↦ (x.1.left : Multiplicative ℤ → F) (Multiplicative.ofAdd i)
    let mk (g : ℕ → ℤ) (hg : Function.Injective g) : RestrictedBase F ℕ := ⟨fun u ↦ η (g u),
      Subgroup.mem_restrictedPi.mpr <| (RestrictedBase.mulSupport_finite x.1.left).preimage
        fun _ _ _ _ h ↦ hg (by simpa using congrArg Multiplicative.toAdd h)⟩
    (mk (fun u ↦ -((u : ℤ) + 1)) (fun _ _ h ↦ by dsimp only at h; omega), fun k ↦ η (k : ℤ),
      mk (fun v ↦ (j : ℤ) + 1 + (v : ℤ)) (fun _ _ h ↦ by dsimp only at h; omega))
  invFun t :=
    let η : Multiplicative ℤ → F := fun m ↦
      let i := Multiplicative.toAdd m
      if h1 : i < 0 then (t.1 : ℕ → F) (-i - 1).toNat
      else if h2 : i ≤ (j : ℤ) then t.2.1 ⟨i.toNat, by omega⟩
      else (t.2.2 : ℕ → F) (i - (j : ℤ) - 1).toNat
    have hfin : (Function.mulSupport η).Finite := by
      classical
      let S : Finset (Multiplicative ℤ) :=
        (t.1.support.image fun u : ℕ ↦ Multiplicative.ofAdd (-((u : ℤ) + 1))) ∪
          ((Finset.Icc (0 : ℤ) (j : ℤ)).image Multiplicative.ofAdd) ∪
          (t.2.2.support.image fun v : ℕ ↦ Multiplicative.ofAdd ((j : ℤ) + 1 + (v : ℤ)))
      refine (Finset.finite_toSet S).subset fun m hm ↦ ?_
      rw [Function.mem_mulSupport] at hm; rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union]
      set i := Multiplicative.toAdd m
      by_cases h1 : i < 0
      · left; left; refine Finset.mem_image.mpr ⟨(-i - 1).toNat, ?_,
          by rw [show -(((-i - 1).toNat : ℤ) + 1) = i by omega, ofAdd_toAdd]⟩
        rw [RestrictedBase.mem_support_iff]; simpa [η, i, h1] using hm
      · by_cases h2 : i ≤ (j : ℤ)
        · left; right
          exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, h2⟩, ofAdd_toAdd m⟩
        · right; refine Finset.mem_image.mpr ⟨(i - (j : ℤ) - 1).toNat, ?_,
            by rw [show (j : ℤ) + 1 + ((i - (j : ℤ) - 1).toNat : ℤ) = i by omega, ofAdd_toAdd]⟩
          rw [RestrictedBase.mem_support_iff]; simpa [η, i, h1, h2] using hm
    ⟨⟨⟨η, Subgroup.mem_restrictedPi.mpr hfin⟩, Multiplicative.ofAdd (j : ℤ)⟩,
      by simp [cursor_def]⟩
  left_inv x := Subtype.ext <| SemidirectProduct.ext
    (RestrictedBase.ext fun m ↦ by
      have hm : m = Multiplicative.ofAdd (Multiplicative.toAdd m) := (ofAdd_toAdd m).symm
      set i := Multiplicative.toAdd m
      change (if h1 : i < 0 then _ else if h2 : i ≤ (j : ℤ) then _ else _) =
        (x.1.left : Multiplicative ℤ → F) m
      by_cases h1 : i < 0
      · simp only [dite_eq_left h1]; rw [show -((((-i - 1).toNat : ℤ) + 1)) = i by omega, ← hm]
      · by_cases h2 : i ≤ (j : ℤ)
        · simp only [dite_eq_right h1, dite_eq_left h2]
          rw [Int.toNat_of_nonneg (by omega), ← hm]
        · simp only [dite_eq_right h1, dite_eq_right h2]
          rw [show (j : ℤ) + 1 + ((i - (j : ℤ) - 1).toNat : ℤ) = i by omega, ← hm])
    (Multiplicative.toAdd.injective (by
      have hcur := x.2; rw [cursor_def] at hcur; simpa using hcur.symm))
  right_inv := fun ⟨fL, gC, fR⟩ ↦ Prod.ext
    (RestrictedBase.ext fun u ↦ by
      dsimp only; simp only [toAdd_ofAdd, dite_eq_left (show -((u : ℤ) + 1) < 0 by omega)]
      rw [show -(-((u : ℤ) + 1)) - 1 = (u : ℤ) by omega, Int.toNat_natCast])
    (Prod.ext (funext fun k ↦ by
      dsimp only; simp only [toAdd_ofAdd, dite_eq_right (show ¬ ((k.1 : ℤ) < 0) by omega),
        dite_eq_left (show (k.1 : ℤ) ≤ (j : ℤ) by omega)]; congr 1)
    (RestrictedBase.ext fun v ↦ by
      dsimp only; simp only [toAdd_ofAdd,
        dite_eq_right (show ¬ ((j : ℤ) + 1 + (v : ℤ) < 0) by omega),
        dite_eq_right (show ¬ ((j : ℤ) + 1 + (v : ℤ) ≤ (j : ℤ)) by omega)]
      rw [show (j : ℤ) + 1 + (v : ℤ) - (j : ℤ) - 1 = (v : ℤ) by omega, Int.toNat_natCast]))

private lemma lampCount_splitLamplighter {F : Type*} [Group F] (j : ℕ)
    (x : {x : Lamplighter F // cursor x = (j : ℤ)}) :
    let t := splitLamplighterEquiv F j x
    lampCount x.1 = t.1.support.card + finLampWeight t.2.1 + t.2.2.support.card := by
  classical
  dsimp only; set t := splitLamplighterEquiv F j x
  let fL : ℕ → ℤ := fun u ↦ -((u : ℤ) + 1)
  let fC : Fin (j + 1) → ℤ := fun k ↦ (k : ℤ)
  let fR : ℕ → ℤ := fun v ↦ (j : ℤ) + 1 + (v : ℤ)
  let sL := t.1.support.image fL
  let sC := (Finset.univ.filter fun k : Fin (j + 1) ↦ t.2.1 k ≠ 1).image fC
  let sR := t.2.2.support.image fR
  have hpart : lampSupport x.1 = sL ∪ sC ∪ sR := by
    ext i; simp only [Finset.mem_union, sL, sC, sR, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, RestrictedBase.mem_support_iff, mem_lampSupport_iff, fL, fC, fR]
    refine ⟨fun hi ↦ ?_, by rintro ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> assumption⟩
    by_cases h1 : i < 0
    · left; left; refine ⟨(-i - 1).toNat, ?_, by omega⟩
      change (x.1.left : Multiplicative ℤ → F)
        (Multiplicative.ofAdd (-(((-i - 1).toNat : ℤ) + 1))) ≠ 1
      rwa [show -(((-i - 1).toNat : ℤ) + 1) = i by omega]
    · by_cases h2 : i ≤ (j : ℤ)
      · left; right; refine ⟨⟨i.toNat, by omega⟩, ?_, Int.toNat_of_nonneg (by omega)⟩
        change (x.1.left : Multiplicative ℤ → F) (Multiplicative.ofAdd (i.toNat : ℤ)) ≠ 1
        rwa [Int.toNat_of_nonneg (by omega)]
      · right; refine ⟨(i - (j : ℤ) - 1).toNat, ?_, by omega⟩
        change (x.1.left : Multiplicative ℤ → F)
          (Multiplicative.ofAdd ((j : ℤ) + 1 + ((i - (j : ℤ) - 1).toNat : ℤ))) ≠ 1
        rwa [show (j : ℤ) + 1 + ((i - (j : ℤ) - 1).toNat : ℤ) = i by omega]
  have hdLC : Disjoint sL sC := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; dsimp only [fL, fC] at h; omega
  have hdLR : Disjoint sL sR := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; dsimp only [fL, fR] at h; omega
  have hdCR : Disjoint sC sR := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; dsimp only [fC, fR] at h; omega
  rw [lampCount_def, hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hdLR, hdCR⟩), Finset.card_union_of_disjoint hdLC,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by dsimp only [fL] at h; omega),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by dsimp only [fC] at h; omega)),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by dsimp only [fR] at h; omega), finLampWeight]

private lemma mem_fL_support_iff {F : Type*} [Group F] {j : ℕ}
    {x : {x : Lamplighter F // cursor x = (j : ℤ)}} {y : ℤ} (hy : y < 0) :
    (-y - 1).toNat ∈ (splitLamplighterEquiv F j x).1.support ↔ y ∈ lampSupport x.1 := by
  rw [RestrictedBase.mem_support_iff, mem_lampSupport_iff]
  change (x.1.left : Multiplicative ℤ → F)
      (Multiplicative.ofAdd (-(((-y - 1).toNat : ℤ) + 1))) ≠ 1 ↔ _
  rw [show -(((-y - 1).toNat : ℤ) + 1) = y by omega]

private lemma mem_fR_support_iff {F : Type*} [Group F] {j : ℕ}
    {x : {x : Lamplighter F // cursor x = (j : ℤ)}} {y : ℤ} (hy : (j : ℤ) < y) :
    (y - (j : ℤ) - 1).toNat ∈ (splitLamplighterEquiv F j x).2.2.support ↔
      y ∈ lampSupport x.1 := by
  rw [RestrictedBase.mem_support_iff, mem_lampSupport_iff]
  change (x.1.left : Multiplicative ℤ → F)
      (Multiplicative.ofAdd ((j : ℤ) + 1 + ((y - (j : ℤ) - 1).toNat : ℤ))) ≠ 1 ↔ _
  rw [show (j : ℤ) + 1 + ((y - (j : ℤ) - 1).toNat : ℤ) = y by omega]

private lemma leftExt_splitLamplighter {F : Type*} [Group F] (j : ℕ)
    (x : {x : Lamplighter F // cursor x = (j : ℤ)}) :
    leftExt x.1 = extLen (splitLamplighterEquiv F j x).1 := by
  classical
  set fL := (splitLamplighterEquiv F j x).1
  by_cases hne : fL.support.Nonempty
  · let u : ℕ := fL.support.max' hne
    have hu := RestrictedBase.mem_support_iff.mp (Finset.max'_mem fL.support hne)
    change (x.1.left : Multiplicative ℤ → F) (Multiplicative.ofAdd (-((u : ℤ) + 1))) ≠ 1 at hu
    have hle : hullLeft x.1 ≤ -((u : ℤ) + 1) := hullLeft_def (x := x.1) ▸
      Finset.min'_le _ _ (lampSupport_subset_hullFinset x.1 (mem_lampSupport_iff.mpr hu))
    have hge : -((u : ℤ) + 1) ≤ hullLeft x.1 := by
      rw [hullLeft_def, Finset.le_min'_iff]; intro y hy
      rw [hullFinset_def, Finset.mem_insert, Finset.mem_insert, x.2] at hy
      rcases hy with rfl | rfl | hy <;> try omega
      by_contra hlt
      exact absurd (Finset.le_max' fL.support _ ((mem_fL_support_iff (by omega)).mpr hy))
        (by omega)
    zify; rw [coe_leftExt, x.2, min_eq_left (Int.natCast_nonneg j), le_antisymm hle hge,
      extLen, dite_eq_left hne]; omega
  · have hge0 : 0 ≤ hullLeft x.1 := by
      rw [hullLeft_def, Finset.le_min'_iff]; intro y hy
      rw [hullFinset_def, Finset.mem_insert, Finset.mem_insert, x.2] at hy
      rcases hy with rfl | rfl | hy
      · exact le_rfl
      · exact Int.natCast_nonneg j
      · by_contra hy0; exact hne ⟨(-y - 1).toNat, (mem_fL_support_iff (by omega)).mpr hy⟩
    zify; rw [coe_leftExt, x.2, min_eq_left (Int.natCast_nonneg j),
      le_antisymm (hullLeft_le_zero x.1) hge0, extLen, dite_eq_right hne]; omega

private lemma rightExt_splitLamplighter {F : Type*} [Group F] (j : ℕ)
    (x : {x : Lamplighter F // cursor x = (j : ℤ)}) :
    rightExt x.1 = extLen (splitLamplighterEquiv F j x).2.2 := by
  classical
  set fR := (splitLamplighterEquiv F j x).2.2
  by_cases hne : fR.support.Nonempty
  · let v : ℕ := fR.support.max' hne
    have hv := RestrictedBase.mem_support_iff.mp (Finset.max'_mem fR.support hne)
    change (x.1.left : Multiplicative ℤ → F)
      (Multiplicative.ofAdd ((j : ℤ) + 1 + (v : ℤ))) ≠ 1 at hv
    have hge : (j : ℤ) + 1 + (v : ℤ) ≤ hullRight x.1 := hullRight_def (x := x.1) ▸
      Finset.le_max' _ _ (lampSupport_subset_hullFinset x.1 (mem_lampSupport_iff.mpr hv))
    have hle : hullRight x.1 ≤ (j : ℤ) + 1 + (v : ℤ) := by
      rw [hullRight_def, Finset.max'_le_iff]; intro y hy
      rw [hullFinset_def, Finset.mem_insert, Finset.mem_insert, x.2] at hy
      rcases hy with rfl | rfl | hy <;> try omega
      by_contra hgt
      exact absurd (Finset.le_max' fR.support _ ((mem_fR_support_iff (by omega)).mpr hy))
        (by omega)
    zify; rw [coe_rightExt, x.2, max_eq_right (Int.natCast_nonneg j), le_antisymm hle hge,
      extLen, dite_eq_left hne]; omega
  · have hle_j : hullRight x.1 ≤ (j : ℤ) := by
      rw [hullRight_def, Finset.max'_le_iff]; intro y hy
      rw [hullFinset_def, Finset.mem_insert, Finset.mem_insert, x.2] at hy
      rcases hy with rfl | rfl | hy
      · exact Int.natCast_nonneg j
      · exact le_rfl
      · by_contra hyj; exact hne ⟨(y - (j : ℤ) - 1).toNat, (mem_fR_support_iff (by omega)).mpr hy⟩
    have hcur_le := cursor_le_hullRight x.1; rw [x.2] at hcur_le
    zify; rw [coe_rightExt, x.2, max_eq_right (Int.natCast_nonneg j),
      le_antisymm hle_j hcur_le, extLen, dite_eq_right hne]; omega

private lemma wordLength_splitLamplighter {F : Type*} [Group F] [Fintype F] (j : ℕ)
    (x : {x : Lamplighter F // cursor x = (j : ℤ)}) :
    let t := splitLamplighterEquiv F j x
    Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x.1 =
      extWeight t.1 + coreWeight t.2.1 + extWeight t.2.2 := by
  dsimp only
  rw [wordLength_lamplighter_eq_add_ext, lampCount_splitLamplighter, x.2, Int.natAbs_natCast,
    leftExt_splitLamplighter, rightExt_splitLamplighter, extWeight, coreWeight, extWeight]; omega

private lemma antidiag_sigma_equiv {α β : Type*} (w₁ : α → ℕ) (w₂ : β → ℕ) (n : ℕ) :
    Nonempty
      ({p : α × β // w₁ p.1 + w₂ p.2 = n} ≃
        Σ p : Finset.antidiagonal n, {x : α // w₁ x = p.1.1} × {y : β // w₂ y = p.1.2}) :=
  ⟨{ toFun := fun p ↦ ⟨⟨(w₁ p.1.1, w₂ p.1.2), Finset.mem_antidiagonal.mpr p.2⟩,
       ⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩⟩
     invFun := fun q ↦ ⟨(q.2.1.1, q.2.2.1),
       by have h := Finset.mem_antidiagonal.mp q.1.2; rw [q.2.1.2, q.2.2.2]; exact h⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, hx⟩, ⟨_, hy⟩⟩ ↦ by
       dsimp only at hx hy; subst hx; subst hy; rfl }⟩

private lemma finite_add_eq {α β : Type*} (w₁ : α → ℕ) (w₂ : β → ℕ) (n : ℕ)
    (h₁ : ∀ a ≤ n, Finite {x : α // w₁ x = a}) (h₂ : ∀ b ≤ n, Finite {y : β // w₂ y = b}) :
    Finite {p : α × β // w₁ p.1 + w₂ p.2 = n} := by
  obtain ⟨e⟩ := antidiag_sigma_equiv w₁ w₂ n
  have (p : Finset.antidiagonal n) :
      Finite ({x : α // w₁ x = p.1.1} × {y : β // w₂ y = p.1.2}) :=
    have := Finset.mem_antidiagonal.mp p.2
    let _ := h₁ p.1.1 (by omega); let _ := h₂ p.1.2 (by omega); inferInstance
  exact Finite.of_equiv _ e.symm

private lemma natCard_add_eq {α β : Type*} (w₁ : α → ℕ) (w₂ : β → ℕ) (n : ℕ)
    (h₁ : ∀ a ≤ n, Finite {x : α // w₁ x = a}) (h₂ : ∀ b ≤ n, Finite {y : β // w₂ y = b}) :
    Nat.card {p : α × β // w₁ p.1 + w₂ p.2 = n} =
      ∑ p ∈ Finset.antidiagonal n,
        Nat.card {x : α // w₁ x = p.1} * Nat.card {y : β // w₂ y = p.2} := by
  obtain ⟨e⟩ := antidiag_sigma_equiv w₁ w₂ n; classical
  have (p : Finset.antidiagonal n) : Fintype {x : α // w₁ x = p.1.1} :=
    have := Finset.mem_antidiagonal.mp p.2; let _ := h₁ p.1.1 (by omega); Fintype.ofFinite _
  have (p : Finset.antidiagonal n) : Fintype {y : β // w₂ y = p.1.2} :=
    have := Finset.mem_antidiagonal.mp p.2; let _ := h₂ p.1.2 (by omega); Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, Nat.card_prod]
  exact Finset.sum_coe_sort (Finset.antidiagonal n)
    (fun p : ℕ × ℕ ↦ Nat.card {x : α // w₁ x = p.1} * Nat.card {y : β // w₂ y = p.2})

private lemma card_finset_eq_natCard {α : Type*} (S : Finset α) (P : α → Prop)
    (h : ∀ x, x ∈ S ↔ P x) : S.card = Nat.card {x : α // P x} := by
  have hcoe : (S : Set α) = {x : α | P x} := Set.ext h
  rw [← Set.ncard_coe_finset, hcoe, ← Nat.card_coe_set_eq]; rfl

/-- Exact power-series formula for `sphereFiberCount (stdGenFinset F) cursorHom j n`. -/
theorem coe_sphereFiberCount_eq_coeff (F : Type*) [Group F] [Fintype F] (j : ℤ) (n : ℕ) :
    (sphereFiberCount (stdGenFinset F) cursorHom j n : ℤ) =
      PowerSeries.coeff n
        (extSeries (Fintype.card F - 1) ^ 2 *
          (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) *
          (PowerSeries.X *
            (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X)) ^ j.natAbs) := by
  have hj_eq : sphereFiberCount (stdGenFinset F) cursorHom j n =
      sphereFiberCount (stdGenFinset F) cursorHom (j.natAbs : ℤ) n := by
    rcases Int.natAbs_eq j with h | h
    · conv_lhs => rw [h]
    · conv_lhs => rw [h, sphereFiberCount_neg_lamplighter]
  rw [hj_eq]; set k : ℕ := j.natAbs
  have hcard : sphereFiberCount (stdGenFinset F) cursorHom (k : ℤ) n =
      Nat.card {x : Lamplighter F // cursor x = (k : ℤ) ∧
        Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x = n} := by
    classical
    rw [← card_sphereFiberFinset]; refine card_finset_eq_natCard _ _ fun x ↦ ?_
    rw [mem_sphereFiberFinset_iff, toAdd_cursorHom]
    simp [(closure_stdGenFinset_eq_top (F := F)).symm ▸ Subgroup.mem_top x, and_comm]
  let e : {x : Lamplighter F // cursor x = (k : ℤ) ∧
      Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x = n} ≃
      {t : (RestrictedBase F ℕ × (Fin (k + 1) → F)) × RestrictedBase F ℕ //
        (extWeight t.1.1 + coreWeight t.1.2) + extWeight t.2 = n} :=
    { toFun := fun x ↦
        let t := splitLamplighterEquiv F k ⟨x.1, x.2.1⟩
        ⟨((t.1, t.2.1), t.2.2), (wordLength_splitLamplighter k ⟨x.1, x.2.1⟩).symm.trans x.2.2⟩
      invFun := fun t ↦
        let x := (splitLamplighterEquiv F k).symm (t.1.1.1, t.1.1.2, t.1.2)
        ⟨x.1, x.2, by
          have hw := wordLength_splitLamplighter k x
          rw [(splitLamplighterEquiv F k).apply_symm_apply] at hw; exact hw.trans t.2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have h := congrArg Subtype.val ((splitLamplighterEquiv F k).symm_apply_apply ⟨x.1, x.2.1⟩)
        exact h
      right_inv := fun ⟨⟨⟨fL, gC⟩, fR⟩, _⟩ ↦ Subtype.ext <| by
        have h := (splitLamplighterEquiv F k).apply_symm_apply (fL, gC, fR)
        dsimp only at h ⊢; rw [h] }
  have hnat : sphereFiberCount (stdGenFinset F) cursorHom (k : ℤ) n =
      ∑ p ∈ Finset.antidiagonal n,
        (∑ q ∈ Finset.antidiagonal p.1, extCount F q.1 * coreCount F k q.2) * extCount F p.2 := by
    rw [hcard, Nat.card_congr e,
      natCard_add_eq (fun p : RestrictedBase F ℕ × (Fin (k + 1) → F) ↦
        extWeight p.1 + coreWeight p.2) extWeight n
        (fun a _ ↦ finite_add_eq extWeight coreWeight a
          (fun _ _ ↦ finite_extWeight_eq F _) (fun _ _ ↦ inferInstance))
        (fun _ _ ↦ finite_extWeight_eq F _)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [natCard_add_eq extWeight coreWeight p.1 (fun _ _ ↦ finite_extWeight_eq F _)
      (fun _ _ ↦ inferInstance)]; rfl
  let r : ℕ := Fintype.card F - 1
  rw [show extSeries r ^ 2 * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X) *
      (PowerSeries.X * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X)) ^ k =
      extSeries r * ((1 + PowerSeries.C (r : ℤ) * PowerSeries.X) ^ (k + 1) * PowerSeries.X ^ k) *
        extSeries r by rw [pow_succ', mul_pow]; ring,
    PowerSeries.coeff_mul, hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PowerSeries.coeff_mul p.1 (extSeries r), Nat.cast_mul, Nat.cast_sum, coe_extCount_eq_coeff]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Nat.cast_mul, coe_extCount_eq_coeff, coe_coreCount_eq_coeff]

end CombinatorialSplit

/-! ### 5. Rational Factorization in `ℤ[y, y⁻¹][[s]]` -/

section BivariateRational

/-- Coefficient-wise inclusion `ℤ[[s]] →+* (ℤ[y, y⁻¹])[[s]]`. -/
noncomputable def mapC : PowerSeries ℤ →+* PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.map LaurentPolynomial.C

/-- Definitional unfolding of `mapC`. -/
theorem mapC_def : mapC = PowerSeries.map LaurentPolynomial.C := by rfl

/-- Coefficients of `mapC φ`. -/
@[simp]
theorem coeff_mapC (n : ℕ) (φ : PowerSeries ℤ) :
    PowerSeries.coeff n (mapC φ) = LaurentPolynomial.C (PowerSeries.coeff n φ) := by
  rw [mapC_def, PowerSeries.coeff_map]

/-- `mapC` sends `PowerSeries.X` to `PowerSeries.X`. -/
@[simp]
theorem mapC_X : mapC PowerSeries.X = PowerSeries.X := by rw [mapC_def, PowerSeries.map_X]

/-- `mapC` sends `PowerSeries.C a` to `PowerSeries.C (LaurentPolynomial.C a)`. -/
theorem mapC_C (a : ℤ) : mapC (PowerSeries.C a) = PowerSeries.C (LaurentPolynomial.C a) := by
  rw [mapC_def, PowerSeries.map_C]

/-- The moving geometric ratio `s (1 + r s)` in `PowerSeries (LaurentPolynomial ℤ)`. -/
noncomputable def movingArg (r : ℕ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.X * (1 + PowerSeries.C (LaurentPolynomial.C (r : ℤ)) * PowerSeries.X)

/-- Definitional unfolding of `movingArg`. -/
theorem movingArg_def (r : ℕ) :
    movingArg r =
      PowerSeries.X * (1 + PowerSeries.C (LaurentPolynomial.C (r : ℤ)) * PowerSeries.X) := by
  rfl

/-- The constant coefficient of `movingArg r` is `0`. -/
@[simp]
theorem constantCoeff_movingArg (r : ℕ) : PowerSeries.constantCoeff (movingArg r) = 0 := by
  rw [movingArg_def]; simp

/-- `movingArg r` equals `mapC (s * (1 + r * s))`. -/
theorem mapC_movingArg_eq (r : ℕ) :
    mapC (PowerSeries.X * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X)) = movingArg r := by
  rw [movingArg_def, map_mul, map_add, map_one, map_mul, mapC_X, mapC_C]

/-- The Laurent indeterminate `y = T 1` inside `PowerSeries (LaurentPolynomial ℤ)`. -/
noncomputable def yVar : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.C (LaurentPolynomial.T 1)

/-- Definitional unfolding of `yVar`. -/
theorem yVar_def : yVar = PowerSeries.C (LaurentPolynomial.T 1) := by rfl

/-- The constant coefficient of `yVar` is `LaurentPolynomial.T 1`. -/
@[simp]
theorem constantCoeff_yVar : PowerSeries.constantCoeff yVar = LaurentPolynomial.T 1 := by
  rw [yVar_def, PowerSeries.constantCoeff_C]

/-- The inverse Laurent indeterminate `y⁻¹ = T (-1)` in `PowerSeries (LaurentPolynomial ℤ)`. -/
noncomputable def yInvVar : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.C (LaurentPolynomial.T (-1))

/-- Definitional unfolding of `yInvVar`. -/
theorem yInvVar_def : yInvVar = PowerSeries.C (LaurentPolynomial.T (-1)) := by rfl

/-- The constant coefficient of `yInvVar` is `LaurentPolynomial.T (-1)`. -/
@[simp]
theorem constantCoeff_yInvVar : PowerSeries.constantCoeff yInvVar = LaurentPolynomial.T (-1) := by
  rw [yInvVar_def, PowerSeries.constantCoeff_C]

/-- `yVar * yInvVar = 1`. -/
@[simp]
theorem yVar_mul_yInvVar : yVar * yInvVar = 1 := by
  rw [yVar_def, yInvVar_def, ← map_mul, ← LaurentPolynomial.T_add]; simp

/-- `yInvVar * yVar = 1`. -/
@[simp]
theorem yInvVar_mul_yVar : yInvVar * yVar = 1 := by rw [mul_comm, yVar_mul_yInvVar]

/-- The constant coefficient of `1 - movingArg r * yVar` is `1`. -/
theorem constantCoeff_one_sub_movingArg_mul_yVar (r : ℕ) :
    PowerSeries.constantCoeff (1 - movingArg r * yVar) = 1 := by simp

/-- The constant coefficient of `1 - movingArg r * yInvVar` is `1`. -/
theorem constantCoeff_one_sub_movingArg_mul_yInvVar (r : ℕ) :
    PowerSeries.constantCoeff (1 - movingArg r * yInvVar) = 1 := by simp

private lemma yVar_pow_eq (k : ℕ) :
    yVar ^ k = PowerSeries.C (LaurentPolynomial.T (k : ℤ)) := by
  rw [yVar_def, ← map_pow, LaurentPolynomial.T_pow, mul_one]

private lemma yInvVar_pow_eq (k : ℕ) :
    yInvVar ^ k = PowerSeries.C (LaurentPolynomial.T (-(k : ℤ))) := by
  rw [yInvVar_def, ← map_pow, LaurentPolynomial.T_pow]; simp

/-- **Rational bivariate growth series**: geometric-series form in
`PowerSeries (LaurentPolynomial ℤ)`. -/
theorem bivariateSeries_eq_sum_geom (F : Type*) [Group F] [Fintype F] :
    bivariateSeries F =
      mapC (extSeries (Fintype.card F - 1)) ^ 2 *
        mapC (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) *
        (PowerSeries.invOfUnit (1 - movingArg (Fintype.card F - 1) * yVar) 1 +
          PowerSeries.invOfUnit (1 - movingArg (Fintype.card F - 1) * yInvVar) 1 - 1) := by
  let r : ℕ := Fintype.card F - 1
  let A := mapC (extSeries r) ^ 2 * mapC (1 + PowerSeries.C (r : ℤ) * PowerSeries.X)
  let G := PowerSeries.invOfUnit (1 - movingArg r * yVar) 1 +
    PowerSeries.invOfUnit (1 - movingArg r * yInvVar) 1 - 1
  change bivariateSeries F = A * G; refine PowerSeries.ext fun n ↦ ?_
  let f : ℤ → PowerSeries (LaurentPolynomial ℤ) := fun j ↦
    movingArg r ^ j.natAbs * PowerSeries.C (LaurentPolynomial.T j)
  let S : PowerSeries (LaurentPolynomial ℤ) := ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f j
  have hG_eq : ∀ m ≤ n, PowerSeries.coeff m G = PowerSeries.coeff m S := fun m hm ↦ by
    dsimp only [G]
    rw [map_sub, map_add, coeff_invOfUnit_one_sub_eq (by simp) hm,
      coeff_invOfUnit_one_sub_eq (by simp) hm, ← map_add, ← map_sub]
    congr 1
    have hpos : (∑ k ∈ Finset.range (n + 1), (movingArg r * yVar) ^ k) =
        ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), f j :=
      Finset.sum_bij (fun k _ ↦ (k : ℤ))
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j.toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
          by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun k _ ↦ by simp only [f, mul_pow, yVar_pow_eq, Int.natAbs_natCast])
    have hneg : (∑ k ∈ Finset.range (n + 1), (movingArg r * yInvVar) ^ k) - 1 =
        ∑ j ∈ Finset.Ico (-(n : ℤ)) (0 : ℤ), f j := by
      rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
      exact Finset.sum_bij (fun k _ ↦ -((k + 1 : ℕ) : ℤ))
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hk; omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨(-j - 1).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega),
          by rw [Finset.mem_Ico] at hj; omega⟩)
        (fun k _ ↦ by simp only [f, mul_pow, yInvVar_pow_eq, Int.natAbs_neg, Int.natAbs_natCast])
    have hdisj : Disjoint (Finset.Ico (-(n : ℤ)) (0 : ℤ)) (Finset.Icc (0 : ℤ) (n : ℤ)) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp at h1 h2; omega
    rw [add_sub_assoc, hpos, hneg, add_comm, ← Finset.sum_union hdisj,
      show Finset.Ico (-(n : ℤ)) (0 : ℤ) ∪ Finset.Icc (0 : ℤ) (n : ℤ) =
        Finset.Icc (-(n : ℤ)) (n : ℤ) from Finset.ext fun _ ↦ by simp; omega]
  rw [coeff_mul_eq_of_le A G S hG_eq, show S = ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f j from rfl,
    Finset.mul_sum, map_sum, coeff_bivariateSeries]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : A * f j = mapC (extSeries r ^ 2 * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X) *
        (PowerSeries.X * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X)) ^ j.natAbs) *
      PowerSeries.C (LaurentPolynomial.T j) := by
    dsimp only [A, f]; rw [map_mul, map_mul, map_pow, map_pow, mapC_movingArg_eq]; ring
  rw [hterm, PowerSeries.coeff_mul_C, coeff_mapC, ← coe_sphereFiberCount_eq_coeff F j n]

/-- **Rational bivariate growth series**: combined-denominator form. -/
theorem bivariateSeries_eq_mul_inv (F : Type*) [Group F] [Fintype F] :
    bivariateSeries F =
      mapC (extSeries (Fintype.card F - 1)) ^ 2 *
        mapC (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) *
        (1 - movingArg (Fintype.card F - 1) ^ 2) *
        PowerSeries.invOfUnit (1 - movingArg (Fintype.card F - 1) * yVar) 1 *
        PowerSeries.invOfUnit (1 - movingArg (Fintype.card F - 1) * yInvVar) 1 := by
  let r : ℕ := Fintype.card F - 1; let M := movingArg r
  let U₁ := PowerSeries.invOfUnit (1 - M * yVar) 1
  let U₂ := PowerSeries.invOfUnit (1 - M * yInvVar) 1
  have hU₁ : (1 - M * yVar) * U₁ = 1 := PowerSeries.mul_invOfUnit (1 - M * yVar) 1 (by simp [M])
  have hU₂ : (1 - M * yInvVar) * U₂ = 1 :=
    PowerSeries.mul_invOfUnit (1 - M * yInvVar) 1 (by simp [M])
  have h12 : (1 - M * yVar) * U₁ * ((1 - M * yInvVar) * U₂) = 1 := by rw [hU₁, hU₂, mul_one]
  have hfactor : U₁ + U₂ - 1 = (1 - M ^ 2) * U₁ * U₂ := by
    linear_combination -U₁ * hU₂ - U₂ * hU₁ + h12 - M ^ 2 * U₁ * U₂ * yVar_mul_yInvVar
  rw [bivariateSeries_eq_sum_geom]; change _ = _ * (1 - M ^ 2) * U₁ * U₂; rw [hfactor]; ring

/-- Cleared-denominator polynomial identity for `bivariateSeries F`. -/
theorem bivariateSeries_mul_denom_eq (F : Type*) [Group F] [Fintype F] :
    mapC (frozenDenom (Fintype.card F - 1) ^ 2) *
        (1 - movingArg (Fintype.card F - 1) * yVar) *
        (1 - movingArg (Fintype.card F - 1) * yInvVar) * bivariateSeries F =
      mapC ((1 - PowerSeries.X ^ 2) ^ 2 *
          (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X)) *
        (1 - movingArg (Fintype.card F - 1) ^ 2) := by
  let r : ℕ := Fintype.card F - 1; let M := movingArg r
  let U₁ := PowerSeries.invOfUnit (1 - M * yVar) 1
  let U₂ := PowerSeries.invOfUnit (1 - M * yInvVar) 1
  have hU₁ : (1 - M * yVar) * U₁ = 1 := PowerSeries.mul_invOfUnit (1 - M * yVar) 1 (by simp [M])
  have hU₂ : (1 - M * yInvVar) * U₂ = 1 :=
    PowerSeries.mul_invOfUnit (1 - M * yInvVar) 1 (by simp [M])
  have hP : mapC (frozenDenom r ^ 2) * mapC (extSeries r) ^ 2 =
      mapC ((1 - PowerSeries.X ^ 2) ^ 2) := by
    rw [map_pow, ← mul_pow, ← map_mul, frozenDenom_mul_extSeries, map_pow]
  rw [bivariateSeries_eq_mul_inv]
  calc
    mapC (frozenDenom r ^ 2) * (1 - M * yVar) * (1 - M * yInvVar) *
        (mapC (extSeries r) ^ 2 * mapC (1 + PowerSeries.C (r : ℤ) * PowerSeries.X) *
          (1 - M ^ 2) * U₁ * U₂)
        = (mapC (frozenDenom r ^ 2) * mapC (extSeries r) ^ 2) *
            ((1 - M * yVar) * U₁) * ((1 - M * yInvVar) * U₂) *
            mapC (1 + PowerSeries.C (r : ℤ) * PowerSeries.X) * (1 - M ^ 2) := by ring
    _ = mapC ((1 - PowerSeries.X ^ 2) ^ 2 * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X)) *
          (1 - M ^ 2) := by rw [hP, hU₁, hU₂, mul_one, mul_one, map_mul]

end BivariateRational

/-! ### 6. Specializations: `y = 1` Growth Series and `y⁰` Relative Growth of `B_F` -/

section Specializations

/-- Specialization homomorphism `LaurentPolynomial ℤ →+* ℤ` evaluating `y ↦ 1`. -/
noncomputable def evalOne : LaurentPolynomial ℤ →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

/-- Definitional unfolding of `evalOne`. -/
theorem evalOne_def : evalOne = LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 := by rfl

/-- `evalOne` fixes constant Laurent polynomials. -/
theorem evalOne_C (a : ℤ) : evalOne (LaurentPolynomial.C a) = a := by
  rw [evalOne_def, LaurentPolynomial.eval₂_C, RingHom.id_apply]

/-- `evalOne` maps `LaurentPolynomial.T j` to `1`. -/
@[simp]
theorem evalOne_T (j : ℤ) : evalOne (LaurentPolynomial.T j) = 1 := by
  rw [evalOne_def, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]

/-- Composing `evalOne` with `LaurentPolynomial.C` yields the identity on `ℤ`. -/
theorem evalOne_comp_C : evalOne.comp LaurentPolynomial.C = RingHom.id ℤ := by ext a; simp

private lemma map_evalOne_mapC (φ : PowerSeries ℤ) : PowerSeries.map evalOne (mapC φ) = φ := by
  rw [mapC_def, ← RingHom.comp_apply, ← PowerSeries.map_comp, evalOne_comp_C, PowerSeries.map_id]
  rfl

/-- Specializing `W(s, y)` at `y = 1` gives `Group.sphericalGrowthSeries (stdGenFinset F)`. -/
theorem map_evalOne_bivariateSeries (F : Type*) [Group F] [Fintype F] :
    PowerSeries.map evalOne (bivariateSeries F) =
      Group.sphericalGrowthSeries (stdGenFinset F) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_bivariateSeries, Group.coeff_sphericalGrowthSeries, map_sum]
  simp_rw [map_mul, evalOne_C, evalOne_T, mul_one]; rw [← Nat.cast_sum]; congr 1
  refine sum_sphereFiberCount_eq_sphericalGrowth (fun s hs ↦ ?_) n
  rw [toAdd_cursorHom]; exact abs_cursor_le_one_of_mem_stdGenFinset hs

private lemma map_evalOne_invOfUnit_one_sub (u : PowerSeries (LaurentPolynomial ℤ))
    (hu0 : PowerSeries.constantCoeff u = 0) (v : PowerSeries ℤ)
    (hv : PowerSeries.map evalOne u = v) (hv0 : PowerSeries.constantCoeff v = 0) :
    PowerSeries.map evalOne (PowerSeries.invOfUnit (1 - u) 1) =
      PowerSeries.invOfUnit (1 - v) 1 := by
  have h0 := congrArg (PowerSeries.map evalOne)
    (PowerSeries.mul_invOfUnit (1 - u) 1 (by simp [hu0]))
  rw [map_mul, map_sub, map_one, hv] at h0
  have hinv_v := PowerSeries.invOfUnit_mul (1 - v) (1 : ℤˣ) (by simp [hv0])
  linear_combination -(PowerSeries.map evalOne (PowerSeries.invOfUnit (1 - u) 1)) * hinv_v +
    PowerSeries.invOfUnit (1 - v) 1 * h0

/-- Cleared-denominator rational identity for the spherical growth series
`Group.sphericalGrowthSeries (stdGenFinset F)` in `PowerSeries ℤ`. -/
theorem sphericalGrowthSeries_lamplighter (F : Type*) [Group F] [Fintype F] :
    frozenDenom (Fintype.card F - 1) ^ 2 *
        (1 - PowerSeries.X * (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X)) *
        Group.sphericalGrowthSeries (stdGenFinset F) =
      (1 - PowerSeries.X ^ 2) ^ 2 *
        (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) *
        (1 + PowerSeries.X *
          (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X)) := by
  set r : ℕ := Fintype.card F - 1
  let u : PowerSeries ℤ := PowerSeries.X * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X)
  have hinv1 := map_evalOne_invOfUnit_one_sub (movingArg r * yVar) (by simp) u
    (by rw [map_mul, ← mapC_movingArg_eq r, map_evalOne_mapC, yVar_def, PowerSeries.map_C,
      evalOne_T, map_one, mul_one]) (by simp [u])
  have hinv2 := map_evalOne_invOfUnit_one_sub (movingArg r * yInvVar) (by simp) u
    (by rw [map_mul, ← mapC_movingArg_eq r, map_evalOne_mapC, yInvVar_def, PowerSeries.map_C,
      evalOne_T, map_one, mul_one]) (by simp [u])
  have hev := congrArg (PowerSeries.map evalOne) (bivariateSeries_eq_sum_geom F)
  change PowerSeries.map evalOne (bivariateSeries F) = PowerSeries.map evalOne
      (mapC (extSeries r) ^ 2 * mapC (1 + PowerSeries.C (r : ℤ) * PowerSeries.X) *
        (PowerSeries.invOfUnit (1 - movingArg r * yVar) 1 +
          PowerSeries.invOfUnit (1 - movingArg r * yInvVar) 1 - 1)) at hev
  rw [map_evalOne_bivariateSeries] at hev
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_evalOne_mapC, hinv1, hinv2] at hev
  have hcomb : (1 - u) *
      (PowerSeries.invOfUnit (1 - u) 1 + PowerSeries.invOfUnit (1 - u) 1 - 1) = 1 + u := by
    linear_combination 2 * PowerSeries.mul_invOfUnit (1 - u) (1 : ℤˣ) (by simp [u])
  calc
    frozenDenom r ^ 2 * (1 - u) * Group.sphericalGrowthSeries (stdGenFinset F)
        = (frozenDenom r * extSeries r) ^ 2 * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X) *
            ((1 - u) * (PowerSeries.invOfUnit (1 - u) 1 +
              PowerSeries.invOfUnit (1 - u) 1 - 1)) := by rw [hev]; ring
    _ = (1 - PowerSeries.X ^ 2) ^ 2 * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X) * (1 + u) := by
          rw [frozenDenom_mul_extSeries, hcomb]

/-- `(1 - s) * B(s) = Σ(s)` specialized to `stdGenFinset F`. -/
theorem one_sub_X_mul_ballGrowthSeries_lamplighter (F : Type*) [Group F] [Fintype F] :
    (1 - PowerSeries.X) * Group.ballGrowthSeries (stdGenFinset F) =
      Group.sphericalGrowthSeries (stdGenFinset F) :=
  Group.one_sub_X_mul_ballGrowthSeries (stdGenFinset F)

/-- Cleared-denominator rational identity for `Group.ballGrowthSeries (stdGenFinset F)`. -/
theorem ballGrowthSeries_lamplighter (F : Type*) [Group F] [Fintype F] :
    frozenDenom (Fintype.card F - 1) ^ 2 *
        (1 - PowerSeries.X * (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X)) *
        Group.ballGrowthSeries (stdGenFinset F) =
      (1 - PowerSeries.X) * (1 + PowerSeries.X) ^ 2 *
        (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) *
        (1 + PowerSeries.X *
          (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X)) := by
  let r : ℕ := Fintype.card F - 1
  let u : PowerSeries ℤ := PowerSeries.X * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X)
  have hs := sphericalGrowthSeries_lamplighter F
  rw [← one_sub_X_mul_ballGrowthSeries_lamplighter F] at hs
  refine mul_left_cancel₀ (a := 1 - PowerSeries.X) (fun h ↦ by
      have hc := congrArg PowerSeries.constantCoeff h; simp at hc) ?_
  calc
    (1 - PowerSeries.X) * (frozenDenom r ^ 2 * (1 - u) * Group.ballGrowthSeries (stdGenFinset F))
        = frozenDenom r ^ 2 * (1 - u) *
            ((1 - PowerSeries.X) * Group.ballGrowthSeries (stdGenFinset F)) := by ring
    _ = (1 - PowerSeries.X ^ 2) ^ 2 * (1 + PowerSeries.C (r : ℤ) * PowerSeries.X) * (1 + u) := hs
    _ = (1 - PowerSeries.X) * ((1 - PowerSeries.X) * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.C (r : ℤ) * PowerSeries.X) * (1 + u)) := by ring

/-- Relative spherical growth of `H ≤ G` with respect to `S`: `#{g ∈ ⟨S⟩ ∩ H : |g|_S = n}`. -/
noncomputable def relSphericalGrowth {G : Type*} [Group G] (S : Finset G) (H : Subgroup G)
    (n : ℕ) : ℕ :=
  Nat.card
    ↥{g : G | g ∈ Subgroup.closure (S : Set G) ∧ g ∈ H ∧ Group.wordLength (S : Set G) g = n}

/-- Definitional unfolding of `relSphericalGrowth`. -/
theorem relSphericalGrowth_def {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) (n : ℕ) :
    relSphericalGrowth S H n =
      Nat.card ↥{g : G | g ∈ Subgroup.closure (S : Set G) ∧ g ∈ H ∧
        Group.wordLength (S : Set G) g = n} := by rfl

/-- Relative spherical growth at radius `0` is `1`. -/
@[simp]
theorem relSphericalGrowth_zero {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) :
    relSphericalGrowth S H 0 = 1 := by
  rw [relSphericalGrowth_def, show {g : G | g ∈ Subgroup.closure (S : Set G) ∧ g ∈ H ∧
      Group.wordLength (S : Set G) g = 0} = {1} from Set.ext fun g ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hcl, _, h0⟩ ↦ (Group.wordLength_eq_zero_iff hcl).mp h0,
      fun hg ↦ hg ▸ ⟨Subgroup.one_mem _, H.one_mem, Group.wordLength_one _⟩⟩]; simp

/-- Relative ball growth of `H ≤ G` with respect to `S`: `#{g ∈ ⟨S⟩ ∩ H : |g|_S ≤ n}`. -/
noncomputable def relBallGrowth {G : Type*} [Group G] (S : Finset G) (H : Subgroup G)
    (n : ℕ) : ℕ :=
  Nat.card
    ↥{g : G | g ∈ Subgroup.closure (S : Set G) ∧ g ∈ H ∧ Group.wordLength (S : Set G) g ≤ n}

/-- Definitional unfolding of `relBallGrowth`. -/
theorem relBallGrowth_def {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) (n : ℕ) :
    relBallGrowth S H n =
      Nat.card ↥{g : G | g ∈ Subgroup.closure (S : Set G) ∧ g ∈ H ∧
        Group.wordLength (S : Set G) g ≤ n} := by rfl

/-- Relative ball growth at radius `0` is `1`. -/
@[simp]
theorem relBallGrowth_zero {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) :
    relBallGrowth S H 0 = 1 := by
  rw [relBallGrowth_def, show {g : G | g ∈ Subgroup.closure (S : Set G) ∧ g ∈ H ∧
      Group.wordLength (S : Set G) g ≤ 0} = {1} from Set.ext fun g ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.le_zero]
    exact ⟨fun ⟨hcl, _, h0⟩ ↦ (Group.wordLength_eq_zero_iff hcl).mp h0,
      fun hg ↦ hg ▸ ⟨Subgroup.one_mem _, H.one_mem, Group.wordLength_one _⟩⟩]; simp

/-- Relative ball growth recurrence. -/
theorem relBallGrowth_succ {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) (n : ℕ) :
    relBallGrowth S H (n + 1) = relBallGrowth S H n + relSphericalGrowth S H (n + 1) := by
  classical
  have hB (k : ℕ) :
      ((Group.wordBall S k).filter (· ∈ H)).card = relBallGrowth S H k := by
    rw [relBallGrowth_def]; refine card_finset_eq_natCard _ _ fun g ↦ ?_
    simp only [Finset.mem_filter, Group.mem_wordBall_iff, Set.mem_ofPred_eq]; tauto
  let S1 := (Group.wordSphereFinset S (n + 1)).filter (· ∈ H)
  have hS1 : S1.card = relSphericalGrowth S H (n + 1) := by
    rw [relSphericalGrowth_def]; refine card_finset_eq_natCard S1 _ fun g ↦ ?_
    simp only [S1, Finset.mem_filter, Group.mem_wordSphereFinset_iff, Set.mem_ofPred_eq]; tauto
  have hdisj : Disjoint ((Group.wordBall S n).filter (· ∈ H)) S1 :=
    Finset.disjoint_left.mpr fun g h0 h1 ↦ by
      simp only [S1, Finset.mem_filter, Group.mem_wordBall_iff,
        Group.mem_wordSphereFinset_iff] at h0 h1; omega
  have hunion : (Group.wordBall S (n + 1)).filter (· ∈ H) =
      (Group.wordBall S n).filter (· ∈ H) ∪ S1 := by
    ext g; simp only [S1, Finset.mem_union, Finset.mem_filter, Group.mem_wordBall_iff,
      Group.mem_wordSphereFinset_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ (Nat.le_succ_iff.mp h2).imp (⟨⟨h1, ·⟩, h3⟩) (⟨⟨h1, ·⟩, h3⟩),
      by rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) <;> exact ⟨⟨h1, by omega⟩, h3⟩⟩
  rw [← hB (n + 1), ← hB n, ← hS1, hunion, Finset.card_union_of_disjoint hdisj]

/-- Relative spherical growth series `∑_{n ≥ 0} relSphericalGrowth S H n * s^n`. -/
noncomputable def relSphericalGrowthSeries {G : Type*} [Group G] (S : Finset G)
    (H : Subgroup G) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (relSphericalGrowth S H n : ℤ)

/-- Definitional unfolding of `relSphericalGrowthSeries`. -/
theorem relSphericalGrowthSeries_def {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) :
    relSphericalGrowthSeries S H = PowerSeries.mk fun n ↦ (relSphericalGrowth S H n : ℤ) := by rfl

/-- The `s^n`-coefficient of `relSphericalGrowthSeries S H`. -/
@[simp]
theorem coeff_relSphericalGrowthSeries {G : Type*} [Group G] (S : Finset G) (H : Subgroup G)
    (n : ℕ) :
    PowerSeries.coeff n (relSphericalGrowthSeries S H) = (relSphericalGrowth S H n : ℤ) := by
  rw [relSphericalGrowthSeries_def, PowerSeries.coeff_mk]

/-- Relative ball growth series `∑_{n ≥ 0} relBallGrowth S H n * s^n`. -/
noncomputable def relBallGrowthSeries {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) :
    PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (relBallGrowth S H n : ℤ)

/-- Definitional unfolding of `relBallGrowthSeries`. -/
theorem relBallGrowthSeries_def {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) :
    relBallGrowthSeries S H = PowerSeries.mk fun n ↦ (relBallGrowth S H n : ℤ) := by rfl

/-- The `s^n`-coefficient of `relBallGrowthSeries S H`. -/
@[simp]
theorem coeff_relBallGrowthSeries {G : Type*} [Group G] (S : Finset G) (H : Subgroup G)
    (n : ℕ) :
    PowerSeries.coeff n (relBallGrowthSeries S H) = (relBallGrowth S H n : ℤ) := by
  rw [relBallGrowthSeries_def, PowerSeries.coeff_mk]

/-- Relative growth identity `(1 - s) * B_{S,H}(s) = Σ_{S,H}(s)` in `PowerSeries ℤ`. -/
theorem one_sub_X_mul_relBallGrowthSeries {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) :
    (1 - PowerSeries.X) * relBallGrowthSeries S H = relSphericalGrowthSeries S H := by
  ext (_ | n)
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
      coeff_relBallGrowthSeries, coeff_relSphericalGrowthSeries,
      relBallGrowth_zero, relSphericalGrowth_zero]
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, coeff_relBallGrowthSeries,
      coeff_relBallGrowthSeries, coeff_relSphericalGrowthSeries, relBallGrowth_succ]
    push_cast; ring

/-- Relative spherical growth of `baseSubgroup F` equals `S_0(n)`. -/
theorem relSphericalGrowth_baseSubgroup (F : Type*) [Group F] [Fintype F] (n : ℕ) :
    relSphericalGrowth (stdGenFinset F) (baseSubgroup F) n =
      sphereFiberCount (stdGenFinset F) cursorHom 0 n := by
  classical
  rw [← card_sphereFiberFinset, relSphericalGrowth_def]
  refine (card_finset_eq_natCard _ _ fun g ↦ ?_).symm
  simp only [mem_sphereFiberFinset_iff, Set.mem_ofPred_eq, mem_baseSubgroup_iff, toAdd_cursorHom]
  tauto

/-- Relative ball growth of `baseSubgroup F` equals `N_0(n)`. -/
theorem relBallGrowth_baseSubgroup (F : Type*) [Group F] [Fintype F] (n : ℕ) :
    relBallGrowth (stdGenFinset F) (baseSubgroup F) n =
      fiberCount (stdGenFinset F) cursorHom 0 n := by
  classical
  rw [← card_fiberFinset, relBallGrowth_def]
  refine (card_finset_eq_natCard _ _ fun g ↦ ?_).symm
  simp only [mem_fiberFinset_iff, Set.mem_ofPred_eq, mem_baseSubgroup_iff, toAdd_cursorHom]
  tauto

/-- **Relative spherical growth series of `B_F`**. -/
theorem relSphericalGrowthSeries_baseSubgroup (F : Type*) [Group F] [Fintype F] :
    relSphericalGrowthSeries (stdGenFinset F) (baseSubgroup F) =
      (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) *
        extSeries (Fintype.card F - 1) ^ 2 := by
  ext n
  rw [coeff_relSphericalGrowthSeries, relSphericalGrowth_baseSubgroup,
    coe_sphereFiberCount_eq_coeff F 0 n, Int.natAbs_zero, pow_zero, mul_one]
  congr 1; ring

/-- Cleared-denominator identity for
`relSphericalGrowthSeries (stdGenFinset F) (baseSubgroup F)`. -/
theorem frozenDenom_sq_mul_relSphericalGrowthSeries_baseSubgroup (F : Type*) [Group F]
    [Fintype F] :
    frozenDenom (Fintype.card F - 1) ^ 2 *
        relSphericalGrowthSeries (stdGenFinset F) (baseSubgroup F) =
      (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) *
        (1 - PowerSeries.X ^ 2) ^ 2 := by
  rw [relSphericalGrowthSeries_baseSubgroup]
  have hsq : frozenDenom (Fintype.card F - 1) ^ 2 *
      ((1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) *
        extSeries (Fintype.card F - 1) ^ 2) =
      (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) *
        (frozenDenom (Fintype.card F - 1) * extSeries (Fintype.card F - 1)) ^ 2 := by ring
  rw [hsq, frozenDenom_mul_extSeries]

/-- **Relative ball growth series of `B_F`**. -/
theorem relBallGrowthSeries_baseSubgroup (F : Type*) [Group F] [Fintype F] :
    (1 - PowerSeries.X) * relBallGrowthSeries (stdGenFinset F) (baseSubgroup F) =
      (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) *
        extSeries (Fintype.card F - 1) ^ 2 := by
  rw [one_sub_X_mul_relBallGrowthSeries, relSphericalGrowthSeries_baseSubgroup]

/-- Cleared-denominator rational identity for `relBallGrowthSeries` of `B_F`. -/
theorem frozenDenom_sq_mul_relBallGrowthSeries_baseSubgroup (F : Type*) [Group F] [Fintype F] :
    frozenDenom (Fintype.card F - 1) ^ 2 * (1 - PowerSeries.X) *
        relBallGrowthSeries (stdGenFinset F) (baseSubgroup F) =
      (1 + PowerSeries.C ((Fintype.card F - 1 : ℕ) : ℤ) * PowerSeries.X) *
        (1 - PowerSeries.X ^ 2) ^ 2 := by
  rw [mul_assoc, one_sub_X_mul_relBallGrowthSeries,
    frozenDenom_sq_mul_relSphericalGrowthSeries_baseSubgroup]

end Specializations

end Papers.arxiv_2607_21658
