module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Giannitsi and José Madrid,
   "Exponential decay of threshold correlations for symmetric periodic functions",
   arXiv:2610.38135 (v1), https://arxiv.org/abs/2610.38135. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38135.Defs

/-!
# The Cyclic Covering Theorem and Torus Cube Packing

This module formalizes Section 2 (`\label{sec:cyclic}`) and the optimal cyclic covering theorem
(`\label{thm:main-cover}`) of Christina Giannitsi and José Madrid, *"Exponential decay of threshold
correlations for symmetric periodic functions"* (`arXiv:2610.38135v1`):

1. **Cyclic modulus and multiplier sets**: Combinatorial base-`ℓ` definitions
   `Papers.arxiv_2610_38135.cyclicModulusNat` (`q_0 = 1`, `q_{d + 1} = ℓ q_d - 1`) and
   `Papers.arxiv_2610_38135.cyclicMultipliersNat` (`D_1 = {1}`,
   `D_d = {q_{d - 1}} ∪ {ℓ^j | 0 ≤ j ≤ d - 2}`), together with threshold-parameterized versions
   `Papers.arxiv_2610_38135.cyclicModulus`, `Papers.arxiv_2610_38135.cyclicModulusReal`, and
   `Papers.arxiv_2610_38135.cyclicMultipliers`, closed-form formulas, `ℤ`-congruence modulo `ℓ`,
   coprimality, strict monotonicity, and power bounds.
2. **Axis-parallel torus cubes and slice-averaging packing bound**: Closed and open axis-parallel
   cubes `Papers.arxiv_2610_38135.torusClosedCube` and `Papers.arxiv_2610_38135.torusOpenCube` on
   `UnitAddTorus (Fin d)`, equivalence with projected Euclidean intervals and `L^∞` metric balls,
   the interior identity `Papers.arxiv_2610_38135.interior_torusClosedCube`, and the inductive
   slice-integration packing bound (`\label{lem:packing}`).
3. **Optimal strict cyclic covers**: The base-`ℓ` expansion divisibility proof that `D_d` strictly
   separates every `1 ≤ k < q_d` beyond `ρ_α`
   (`Papers.arxiv_2610_38135.exists_mem_cyclicMultipliers`), the discrete boundary-gap refinement
   (`Papers.arxiv_2610_38135.thresholdRadius_add_div_le_norm`), the torus cube-packing optimality
   bound (`Papers.arxiv_2610_38135.le_cyclicModulus_of_strict_cover`), and the combined headline
   theorem `Papers.arxiv_2610_38135.main_cover` (`\label{thm:main-cover}`).

## Main declarations

* `Papers.arxiv_2610_38135.cyclicModulusNat`, `Papers.arxiv_2610_38135.cyclicModulus`,
  `Papers.arxiv_2610_38135.cyclicModulusReal`
* `Papers.arxiv_2610_38135.cyclicMultipliersNat`, `Papers.arxiv_2610_38135.cyclicMultipliers`
* `Papers.arxiv_2610_38135.torusClosedCube`, `Papers.arxiv_2610_38135.torusOpenCube`,
  `Papers.arxiv_2610_38135.interior_torusClosedCube`
* `Papers.arxiv_2610_38135.card_le_cyclicModulusNat_of_pairwise_disjoint_torusOpenCube`,
  `Papers.arxiv_2610_38135.card_le_cyclicModulus_of_pairwise_disjoint_interior`,
  `Papers.arxiv_2610_38135.finset_card_le_cyclicModulus_of_pairwiseDisjoint_interior`
* `Papers.arxiv_2610_38135.exists_mem_cyclicMultipliersNat_lt_norm`,
  `Papers.arxiv_2610_38135.exists_mem_cyclicMultipliers`,
  `Papers.arxiv_2610_38135.thresholdRadius_add_div_le_norm`,
  `Papers.arxiv_2610_38135.le_cyclicModulus_of_strict_cover`,
  `Papers.arxiv_2610_38135.main_cover`

## Source correspondence

* Section 1.1 & Section 2, definitions of `q_d` and `D_d`:
  `Papers.arxiv_2610_38135.cyclicModulusNat`, `Papers.arxiv_2610_38135.cyclicModulus`,
  `Papers.arxiv_2610_38135.cyclicModulusReal`, `Papers.arxiv_2610_38135.cyclicMultipliersNat`,
  `Papers.arxiv_2610_38135.cyclicMultipliers`.
* Section 2, `\label{lem:packing}`:
  `Papers.arxiv_2610_38135.card_le_cyclicModulus_of_pairwise_disjoint_interior`,
  `Papers.arxiv_2610_38135.finset_card_le_cyclicModulus_of_pairwiseDisjoint_interior`.
* Section 1.1 & Section 2, `\label{thm:main-cover}`:
  `Papers.arxiv_2610_38135.exists_mem_cyclicMultipliers`,
  `Papers.arxiv_2610_38135.le_cyclicModulus_of_strict_cover`,
  `Papers.arxiv_2610_38135.le_cyclicModulus_of_strict_cover_sup'`,
  `Papers.arxiv_2610_38135.main_cover`.
-/

public noncomputable section

open MeasureTheory Set
open scoped Pointwise Topology ENNReal

namespace Papers.arxiv_2610_38135

/-! ### Private torus norm and rational-point helpers -/

private lemma norm_le_half_unitAddCircle (x : UnitAddCircle) : ‖x‖ ≤ 1 / 2 := by
  simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero (x := x)

private lemma norm_coe_eq_abs_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖(t : UnitAddCircle)‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using ht)

private lemma coe_intCast_unitAddCircle (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 := by
  have h : (n : ℝ) = n • (1 : ℝ) := by simp
  rw [h, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]

private lemma norm_natCast_div_unitAddCircle (m q : ℕ) :
    ‖(((m : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖ =
      ((min (m % q) (q - m % q) : ℕ) : ℝ) / (q : ℝ) := by
  have hfact : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  simpa using AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := m) (n := q)

private lemma coe_intCast_div_eq_natCast_div_unitAddCircle (z : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    (((z : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) =
      (((((z % (q : ℤ)).toNat : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  set m : ℕ := (z % (q : ℤ)).toNat
  have hm_eq : (m : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hq_pos.ne')
  have hz_div : z = (q : ℤ) * (z / (q : ℤ)) + (m : ℤ) := by
    rw [hm_eq, add_comm]
    exact (Int.emod_add_mul_ediv z (q : ℤ)).symm
  have hz_real : (z : ℝ) / (q : ℝ) = ((z / (q : ℤ) : ℤ) : ℝ) + (m : ℝ) / (q : ℝ) := by
    have hcast : (z : ℝ) = (q : ℝ) * ((z / (q : ℤ) : ℤ) : ℝ) + (m : ℝ) := by exact_mod_cast hz_div
    rw [hcast, add_div, mul_div_cancel_left₀ _ hq_ne]
  rw [hz_real, AddCircle.coe_add, coe_intCast_unitAddCircle, zero_add]

private lemma interior_closedBall_unitAddCircle (c : UnitAddCircle) {r : ℝ} (hr : r < 1 / 2) :
    interior (Metric.closedBall c r) = Metric.ball c r := by
  refine Subset.antisymm (fun x hx ↦ ?_) Metric.ball_subset_interior_closedBall
  rcases lt_or_ge r 0 with hr_neg | hr_nonneg
  · simp [Metric.closedBall_eq_empty.mpr hr_neg] at hx
  have hmem : x ∈ Metric.closedBall c r := interior_subset hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_ne hmem fun heq ↦ ?_
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x - (t₀ : UnitAddCircle))
  set u : ℝ := y - round y
  have hu_coe : (u : UnitAddCircle) = x - (t₀ : UnitAddCircle) := by
    rw [← hy]
    simp [u]
  have hu_le : |u| ≤ 1 / 2 := by simpa [u] using abs_sub_round y
  have hu_abs : |u| = r := by
    rw [← norm_coe_eq_abs_of_abs_le_half hu_le, hu_coe, heq]
  have hx_coe : ((t₀ + u : ℝ) : UnitAddCircle) = x := by
    rw [AddCircle.coe_add, hu_coe, add_sub_cancel]
  have hopen : IsOpen (((↑) : ℝ → UnitAddCircle) ⁻¹' interior (Metric.closedBall
      (t₀ : UnitAddCircle) r)) :=
    isOpen_interior.preimage (AddCircle.continuous_mk' 1)
  have ht₀u_mem : t₀ + u ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹' interior (Metric.closedBall
      (t₀ : UnitAddCircle) r) := by
    simpa [hx_coe] using hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (t₀ + u) ht₀u_mem
  set ε : ℝ := min (δ / 2) ((1 / 2 - r) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hrε_le : r + ε ≤ 1 / 2 := by
    have : ε ≤ (1 / 2 - r) / 2 := min_le_right _ _
    linarith
  obtain ⟨u', hu'_abs, hdist⟩ : ∃ u' : ℝ, |u'| = r + ε ∧ dist (t₀ + u') (t₀ + u) < δ := by
    rcases le_or_gt 0 u with hu0 | hu0
    · have hu_eq : u = r := by rwa [abs_of_nonneg hu0] at hu_abs
      refine ⟨u + ε, ?_, ?_⟩
      · rw [hu_eq]
        exact abs_of_nonneg (by linarith)
      · rw [Real.dist_eq, show t₀ + (u + ε) - (t₀ + u) = ε by ring, abs_of_pos hε_pos]
        exact hε_lt_δ
    · have hu_eq : u = -r := by
        rw [abs_of_neg hu0] at hu_abs
        linarith
      refine ⟨u - ε, ?_, ?_⟩
      · rw [hu_eq, show -r - ε = -(r + ε) by ring, abs_neg]
        exact abs_of_nonneg (by linarith)
      · rw [Real.dist_eq, show t₀ + (u - ε) - (t₀ + u) = -ε by ring, abs_neg, abs_of_pos hε_pos]
        exact hε_lt_δ
  have hmem' : ((t₀ + u' : ℝ) : UnitAddCircle) ∈ interior (Metric.closedBall
      (t₀ : UnitAddCircle) r) := hball hdist
  have hle' : ‖((t₀ + u' : ℝ) : UnitAddCircle) - (t₀ : UnitAddCircle)‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using interior_subset hmem'
  have hsub' : ((t₀ + u' : ℝ) : UnitAddCircle) - (t₀ : UnitAddCircle) = (u' : UnitAddCircle) := by
    rw [AddCircle.coe_add, add_sub_cancel_left]
  rw [hsub', norm_coe_eq_abs_of_abs_le_half (hu'_abs.le.trans hrε_le), hu'_abs] at hle'
  linarith

/-! ### Section 2: Combinatorial cyclic modulus `q_d` and multiplier set `D_d` -/

/-- Base-`ℓ` cyclic covering modulus sequence defined recursively by `q_0 = 1` and
`q_{d + 1} = ℓ * q_d - 1`. -/
def cyclicModulusNat (ℓ : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => ℓ * cyclicModulusNat ℓ d - 1

/-- Definitional unfolding of `cyclicModulusNat` at `0`. -/
@[simp, grind =]
theorem cyclicModulusNat_zero (ℓ : ℕ) : cyclicModulusNat ℓ 0 = 1 := by rfl

/-- Definitional recurrence `q_{d + 1} = ℓ * q_d - 1` of `cyclicModulusNat`. -/
@[simp, grind =]
theorem cyclicModulusNat_succ (ℓ d : ℕ) :
    cyclicModulusNat ℓ (d + 1) = ℓ * cyclicModulusNat ℓ d - 1 := by rfl

/-- Evaluation `q_1 = ℓ - 1` of `cyclicModulusNat` at `d = 1`. -/
@[grind =]
theorem cyclicModulusNat_one (ℓ : ℕ) : cyclicModulusNat ℓ 1 = ℓ - 1 := by
  simp

/-- For `2 ≤ ℓ`, every cyclic modulus `cyclicModulusNat ℓ d` is at least `1`. -/
theorem one_le_cyclicModulusNat {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) : 1 ≤ cyclicModulusNat ℓ d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [cyclicModulusNat_succ]
    have hmul : 2 ≤ ℓ * cyclicModulusNat ℓ d := Nat.mul_le_mul hℓ ih
    omega

/-- For `2 ≤ ℓ`, every cyclic modulus `cyclicModulusNat ℓ d` is positive. -/
theorem cyclicModulusNat_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) : 0 < cyclicModulusNat ℓ d :=
  one_le_cyclicModulusNat hℓ d

/-- Untruncated additive recurrence `q_{d + 1} + 1 = ℓ * q_d` for `2 ≤ ℓ`. -/
theorem cyclicModulusNat_succ_add_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) :
    cyclicModulusNat ℓ (d + 1) + 1 = ℓ * cyclicModulusNat ℓ d := by
  have h1 : 1 ≤ ℓ * cyclicModulusNat ℓ d := by
    have := one_le_cyclicModulusNat hℓ d
    nlinarith
  rw [cyclicModulusNat_succ, Nat.sub_add_cancel h1]

/-- Closed-form polynomial identity `(ℓ - 1) * q_d = (ℓ - 2) * ℓ^d + 1` in `ℕ` for `2 ≤ ℓ`. -/
theorem sub_one_mul_cyclicModulusNat {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) :
    (ℓ - 1) * cyclicModulusNat ℓ d = (ℓ - 2) * ℓ ^ d + 1 := by
  induction d with
  | zero =>
    rw [cyclicModulusNat_zero, pow_zero, mul_one, mul_one]
    omega
  | succ d ih =>
    have hstep := congrArg ((ℓ - 1) * ·) (cyclicModulusNat_succ_add_one hℓ d)
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (ℓ - 1) ℓ, mul_assoc, ih, mul_add, mul_one,
      ← mul_assoc, mul_comm ℓ (ℓ - 2), mul_assoc, ← pow_succ'] at hstep
    omega

/-- Exact `ℕ`-division formula `q_d = ((ℓ - 2) * ℓ^d + 1) / (ℓ - 1)` for `2 ≤ ℓ`. -/
theorem cyclicModulusNat_eq_div {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) :
    cyclicModulusNat ℓ d = ((ℓ - 2) * ℓ ^ d + 1) / (ℓ - 1) := by
  rw [← sub_one_mul_cyclicModulusNat hℓ d, Nat.mul_div_right _ (by omega)]

/-- Closed-form identity `((ℓ : ℤ) - 1) * q_d = ((ℓ : ℤ) - 2) * ℓ^d + 1` in `ℤ` for `2 ≤ ℓ`. -/
theorem sub_one_mul_cyclicModulusNat_int {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) :
    ((ℓ : ℤ) - 1) * (cyclicModulusNat ℓ d : ℤ) = ((ℓ : ℤ) - 2) * (ℓ : ℤ) ^ d + 1 := by
  have h := sub_one_mul_cyclicModulusNat hℓ d
  zify [hℓ, (by omega : 1 ≤ ℓ)] at h
  exact h

/-- Recurrence `(q_{d + 1} : ℤ) = ℓ * q_d - 1` in `ℤ` for `2 ≤ ℓ`. -/
theorem cyclicModulusNat_succ_cast_int {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) :
    (cyclicModulusNat ℓ (d + 1) : ℤ) = (ℓ : ℤ) * (cyclicModulusNat ℓ d : ℤ) - 1 := by
  have h := cyclicModulusNat_succ_add_one hℓ d
  zify at h
  linarith

/-- Recurrence `(q_{d + 1} : ℝ) = ℓ * q_d - 1` in `ℝ` for `2 ≤ ℓ`. -/
theorem cyclicModulusNat_succ_cast_real {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) :
    (cyclicModulusNat ℓ (d + 1) : ℝ) = (ℓ : ℝ) * (cyclicModulusNat ℓ d : ℝ) - 1 := by
  exact_mod_cast cyclicModulusNat_succ_cast_int hℓ d

/-- Closed-form real formula `(q_d : ℝ) = ((ℓ - 2) * ℓ^d + 1) / (ℓ - 1)` for `2 ≤ ℓ`. -/
theorem cyclicModulusNat_cast_real {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) :
    (cyclicModulusNat ℓ d : ℝ) = (((ℓ : ℝ) - 2) * (ℓ : ℝ) ^ d + 1) / ((ℓ : ℝ) - 1) := by
  have hsub : (ℓ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  rw [eq_div_iff hsub, mul_comm]
  exact_mod_cast sub_one_mul_cyclicModulusNat_int hℓ d

/-- Exact step-loss identity `ℓ^d / q_d = (ℓ - 1) / (ℓ - 2 + ℓ^{-d})` in `ℝ` for `2 ≤ ℓ`. -/
theorem pow_div_cyclicModulusNat_cast_real {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) :
    ((ℓ : ℝ) ^ d) / (cyclicModulusNat ℓ d : ℝ) =
      ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2 + ((ℓ : ℝ) ^ d)⁻¹) := by
  have hℓ_ge : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hpow_pos : (0 : ℝ) < (ℓ : ℝ) ^ d := by positivity
  have hq_pos : (0 : ℝ) < (cyclicModulusNat ℓ d : ℝ) := by
    exact_mod_cast cyclicModulusNat_pos hℓ d
  have hden_pos : (0 : ℝ) < (ℓ : ℝ) - 2 + ((ℓ : ℝ) ^ d)⁻¹ := by
    have : 0 ≤ (ℓ : ℝ) - 2 := by linarith
    positivity
  rw [div_eq_div_iff hq_pos.ne' hden_pos.ne']
  have hid : ((ℓ : ℝ) - 1) * (cyclicModulusNat ℓ d : ℝ) =
      ((ℓ : ℝ) - 2) * (ℓ : ℝ) ^ d + 1 := by
    exact_mod_cast sub_one_mul_cyclicModulusNat_int hℓ d
  calc
    (ℓ : ℝ) ^ d * ((ℓ : ℝ) - 2 + ((ℓ : ℝ) ^ d)⁻¹) =
        ((ℓ : ℝ) - 2) * (ℓ : ℝ) ^ d + (ℓ : ℝ) ^ d * ((ℓ : ℝ) ^ d)⁻¹ := by ring
    _ = ((ℓ : ℝ) - 2) * (ℓ : ℝ) ^ d + 1 := by rw [mul_inv_cancel₀ hpow_pos.ne']
    _ = ((ℓ : ℝ) - 1) * (cyclicModulusNat ℓ d : ℝ) := hid.symm

/-- Remainder `q_{d + 1} % ℓ = ℓ - 1` for `2 ≤ ℓ`. -/
theorem cyclicModulusNat_succ_mod {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) :
    cyclicModulusNat ℓ (d + 1) % ℓ = ℓ - 1 := by
  have hqd : 1 ≤ cyclicModulusNat ℓ d := one_le_cyclicModulusNat hℓ d
  have hsplit : cyclicModulusNat ℓ (d + 1) = (ℓ - 1) + ℓ * (cyclicModulusNat ℓ d - 1) := by
    have h := cyclicModulusNat_succ_add_one hℓ d
    have hmul : ℓ * (cyclicModulusNat ℓ d - 1) + ℓ = ℓ * cyclicModulusNat ℓ d := by
      have : cyclicModulusNat ℓ d - 1 + 1 = cyclicModulusNat ℓ d := Nat.sub_add_cancel hqd
      nlinarith
    omega
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Remainder `q_d % ℓ = ℓ - 1` for `2 ≤ ℓ` and `1 ≤ d`. -/
theorem cyclicModulusNat_mod_of_one_le {ℓ d : ℕ} (hℓ : 2 ≤ ℓ) (hd : 1 ≤ d) :
    cyclicModulusNat ℓ d % ℓ = ℓ - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact cyclicModulusNat_succ_mod hℓ m

/-- Modular congruence `(q_d : ℤ) ≡ -1 [ZMOD (ℓ : ℤ)]` for `2 ≤ ℓ` and `1 ≤ d`. -/
theorem cyclicModulusNat_intCast_modEq {ℓ d : ℕ} (hℓ : 2 ≤ ℓ) (hd : 1 ≤ d) :
    (cyclicModulusNat ℓ d : ℤ) ≡ -1 [ZMOD (ℓ : ℤ)] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Int.modEq_iff_dvd]
  refine ⟨-(cyclicModulusNat ℓ m : ℤ), ?_⟩
  rw [cyclicModulusNat_succ_cast_int hℓ m]
  ring

/-- Every cyclic modulus `q_d` is coprime to the base `ℓ` (`2 ≤ ℓ`). -/
theorem coprime_cyclicModulusNat {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) :
    Nat.Coprime ℓ (cyclicModulusNat ℓ d) := by
  cases d with
  | zero => simp
  | succ d =>
    refine Nat.coprime_of_dvd' fun p hp h1 h2 ↦ ?_
    have hsum := cyclicModulusNat_succ_add_one hℓ d
    have hdvd1 : p ∣ cyclicModulusNat ℓ (d + 1) + 1 := hsum.symm ▸ dvd_mul_of_dvd_left h1 _
    exact (Nat.dvd_add_right h2).mp hdvd1

/-- Consecutive cyclic moduli `q_d` and `q_{d + 1}` are coprime (`2 ≤ ℓ`). -/
theorem coprime_cyclicModulusNat_succ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) :
    Nat.Coprime (cyclicModulusNat ℓ d) (cyclicModulusNat ℓ (d + 1)) := by
  refine Nat.coprime_of_dvd' fun p hp h1 h2 ↦ ?_
  have hsum := cyclicModulusNat_succ_add_one hℓ d
  have hdvd1 : p ∣ cyclicModulusNat ℓ (d + 1) + 1 := hsum.symm ▸ dvd_mul_of_dvd_right h1 _
  exact (Nat.dvd_add_right h2).mp hdvd1

/-- Strict growth `q_d < q_{d + 1}` for `3 ≤ ℓ`. -/
theorem cyclicModulusNat_lt_succ {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (d : ℕ) :
    cyclicModulusNat ℓ d < cyclicModulusNat ℓ (d + 1) := by
  have h1 : 1 ≤ cyclicModulusNat ℓ d := one_le_cyclicModulusNat (by omega : 2 ≤ ℓ) d
  have hsum := cyclicModulusNat_succ_add_one (by omega : 2 ≤ ℓ) d
  nlinarith

/-- Strict monotonicity of `d ↦ cyclicModulusNat ℓ d` for `3 ≤ ℓ`. -/
theorem strictMono_cyclicModulusNat {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : StrictMono (cyclicModulusNat ℓ) :=
  strictMono_nat_of_lt_succ (cyclicModulusNat_lt_succ hℓ)

/-- Upper bound `q_d ≤ ℓ^d` for all `d : ℕ` (`2 ≤ ℓ`). -/
theorem cyclicModulusNat_le_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ) :
    cyclicModulusNat ℓ d ≤ ℓ ^ d := by
  have hid := sub_one_mul_cyclicModulusNat hℓ d
  have hpow : 1 ≤ ℓ ^ d := Nat.one_le_pow d ℓ (by omega)
  have hcmp : (ℓ - 1) * cyclicModulusNat ℓ d ≤ (ℓ - 1) * ℓ ^ d := by
    rw [hid]
    have hsub : (ℓ - 1) * ℓ ^ d = (ℓ - 2) * ℓ ^ d + ℓ ^ d := by
      have : ℓ - 1 = (ℓ - 2) + 1 := by omega
      rw [this, add_mul, one_mul]
    omega
  exact Nat.le_of_mul_le_mul_left hcmp (by omega)

/-- Strict upper bound `q_d < ℓ^d` for `2 ≤ ℓ` and `1 ≤ d`. -/
theorem cyclicModulusNat_lt_pow {ℓ d : ℕ} (hℓ : 2 ≤ ℓ) (hd : 1 ≤ d) :
    cyclicModulusNat ℓ d < ℓ ^ d := by
  have hid := sub_one_mul_cyclicModulusNat hℓ d
  have hpow : 2 ≤ ℓ ^ d := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    have : 1 ≤ ℓ ^ m := Nat.one_le_pow m ℓ (by omega)
    rw [pow_succ]
    nlinarith
  have hcmp : (ℓ - 1) * cyclicModulusNat ℓ d < (ℓ - 1) * ℓ ^ d := by
    rw [hid]
    have hsub : (ℓ - 1) * ℓ ^ d = (ℓ - 2) * ℓ ^ d + ℓ ^ d := by
      have : ℓ - 1 = (ℓ - 2) + 1 := by omega
      rw [this, add_mul, one_mul]
    omega
  exact (Nat.mul_lt_mul_left (by omega)).mp hcmp

/-- Strict lower bound `ℓ^{d - 1} < q_d` for `3 ≤ ℓ` and `1 ≤ d`. -/
theorem pow_pred_lt_cyclicModulusNat {ℓ d : ℕ} (hℓ : 3 ≤ ℓ) (hd : 1 ≤ d) :
    ℓ ^ (d - 1) < cyclicModulusNat ℓ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel]
  have hid := sub_one_mul_cyclicModulusNat (by omega : 2 ≤ ℓ) (m + 1)
  have hpow : 1 ≤ ℓ ^ m := Nat.one_le_pow m ℓ (by omega)
  have hcoef : ℓ - 1 ≤ (ℓ - 2) * ℓ := by
    have : (ℓ - 2) * ℓ = (ℓ - 3) * ℓ + ℓ := by
      have hsplit : ℓ - 2 = (ℓ - 3) + 1 := by omega
      rw [hsplit, add_mul, one_mul]
    omega
  have hcmp : (ℓ - 1) * ℓ ^ m < (ℓ - 1) * cyclicModulusNat ℓ (m + 1) := by
    rw [hid, pow_succ', ← mul_assoc]
    calc
      (ℓ - 1) * ℓ ^ m ≤ ((ℓ - 2) * ℓ) * ℓ ^ m := Nat.mul_le_mul_right _ hcoef
      _ < ((ℓ - 2) * ℓ) * ℓ ^ m + 1 := Nat.lt_succ_self _
  exact (Nat.mul_lt_mul_left (by omega)).mp hcmp

/-! ### Section 2: Combinatorial cyclic multiplier set `D_d` -/

/-- Base-`ℓ` cyclic multiplier set `D_d`: empty for `d = 0`, `{1}` for `d = 1`, and
`{q_{d - 1}} ∪ {ℓ^j | 0 ≤ j ≤ d - 2}` for `d ≥ 2` (uniformly given for all `d + 1` by
`insert (cyclicModulusNat ℓ d) ((Finset.range d).image (ℓ ^ ·))`). -/
def cyclicMultipliersNat (ℓ : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | d + 1 => insert (cyclicModulusNat ℓ d) ((Finset.range d).image (ℓ ^ ·))

@[simp, grind =]
theorem cyclicMultipliersNat_zero (ℓ : ℕ) : cyclicMultipliersNat ℓ 0 = ∅ := by rfl

/-- Definitional formula for `cyclicMultipliersNat ℓ (d + 1)`. -/
theorem cyclicMultipliersNat_succ (ℓ d : ℕ) :
    cyclicMultipliersNat ℓ (d + 1) =
      insert (cyclicModulusNat ℓ d) ((Finset.range d).image (ℓ ^ ·)) := by rfl

@[simp, grind =]
theorem cyclicMultipliersNat_one (ℓ : ℕ) : cyclicMultipliersNat ℓ 1 = {1} := by
  simp [cyclicMultipliersNat]

/-- Explicit decomposition `D_d = {q_{d - 1}} ∪ {ℓ^j | 0 ≤ j ≤ d - 2}` for `1 ≤ d`. -/
theorem cyclicMultipliersNat_eq_insert {ℓ d : ℕ} (hd : 1 ≤ d) :
    cyclicMultipliersNat ℓ d =
      insert (cyclicModulusNat ℓ (d - 1)) ((Finset.range (d - 1)).image (ℓ ^ ·)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rfl

/-- For `3 ≤ ℓ`, `q_d` never coincides with any smaller power `ℓ^j` (`0 ≤ j < d`). -/
theorem cyclicModulusNat_notMem_image_pow {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (d : ℕ) :
    cyclicModulusNat ℓ d ∉ (Finset.range d).image (ℓ ^ ·) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · intro hmem
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_range] at hj
    have hj_le : ℓ ^ j ≤ ℓ ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : ℓ ^ (d - 1) < cyclicModulusNat ℓ d :=
      pow_pred_lt_cyclicModulusNat hℓ (Nat.pos_of_ne_zero hd0)
    omega

/-- For `3 ≤ ℓ`, `cyclicMultipliersNat ℓ d` has cardinality `d`. -/
@[simp]
theorem card_cyclicMultipliersNat {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (d : ℕ) :
    (cyclicMultipliersNat ℓ d).card = d := by
  cases d with
  | zero => simp
  | succ d =>
    rw [cyclicMultipliersNat_succ,
      Finset.card_insert_of_notMem (cyclicModulusNat_notMem_image_pow hℓ d),
      Finset.card_image_of_injective _ (Nat.pow_right_injective (by omega)), Finset.card_range]

/-- Every multiplier in `cyclicMultipliersNat ℓ d` (`2 ≤ ℓ`) is a positive integer. -/
theorem one_le_of_mem_cyclicMultipliersNat {ℓ d b : ℕ} (hℓ : 2 ≤ ℓ)
    (hb : b ∈ cyclicMultipliersNat ℓ d) : 1 ≤ b := by
  cases d with
  | zero => simp at hb
  | succ d =>
    rw [cyclicMultipliersNat_succ, Finset.mem_insert, Finset.mem_image] at hb
    rcases hb with rfl | ⟨j, -, rfl⟩
    · exact one_le_cyclicModulusNat hℓ d
    · exact Nat.one_le_pow j ℓ (by omega)

/-- For `1 ≤ d`, `1` belongs to `cyclicMultipliersNat ℓ d`. -/
theorem one_mem_cyclicMultipliersNat (ℓ : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    1 ∈ cyclicMultipliersNat ℓ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  cases m with
  | zero => simp
  | succ m =>
    rw [cyclicMultipliersNat_succ]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega),
      pow_zero ℓ⟩)

/-- For `1 ≤ d`, `q_{d - 1}` belongs to `cyclicMultipliersNat ℓ d`. -/
theorem cyclicModulusNat_mem_cyclicMultipliersNat (ℓ : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    cyclicModulusNat ℓ (d - 1) ∈ cyclicMultipliersNat ℓ d := by
  rw [cyclicMultipliersNat_eq_insert hd]
  exact Finset.mem_insert_self _ _

/-- For `j + 2 ≤ d`, `ℓ^j` belongs to `cyclicMultipliersNat ℓ d`. -/
theorem pow_mem_cyclicMultipliersNat (ℓ : ℕ) {d j : ℕ} (hj : j + 2 ≤ d) :
    ℓ ^ j ∈ cyclicMultipliersNat ℓ d := by
  rw [cyclicMultipliersNat_eq_insert (by omega)]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)

/-- For `1 ≤ d`, `cyclicMultipliersNat ℓ d` is nonempty. -/
theorem nonempty_cyclicMultipliersNat (ℓ : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (cyclicMultipliersNat ℓ d).Nonempty :=
  ⟨1, one_mem_cyclicMultipliersNat ℓ hd⟩

/-- For `3 ≤ ℓ`, every `b ∈ cyclicMultipliersNat ℓ d` is bounded above by `q_{d - 1}`. -/
theorem le_cyclicModulusNat_of_mem_cyclicMultipliersNat {ℓ d b : ℕ} (hℓ : 3 ≤ ℓ)
    (hb : b ∈ cyclicMultipliersNat ℓ d) : b ≤ cyclicModulusNat ℓ (d - 1) := by
  cases d with
  | zero => simp at hb
  | succ d =>
    simp only [Nat.add_sub_cancel]
    rw [cyclicMultipliersNat_succ, Finset.mem_insert, Finset.mem_image] at hb
    rcases hb with rfl | ⟨j, hj, rfl⟩
    · exact le_rfl
    · rw [Finset.mem_range] at hj
      have hj_le : ℓ ^ j ≤ ℓ ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact hj_le.trans (pow_pred_lt_cyclicModulusNat hℓ (by omega)).le

/-- For `3 ≤ ℓ` and `1 ≤ d`, the maximum element `(cyclicMultipliersNat ℓ d).sup id` equals
`q_{d - 1}`. -/
@[simp]
theorem sup_id_cyclicMultipliersNat {ℓ d : ℕ} (hℓ : 3 ≤ ℓ) (hd : 1 ≤ d) :
    (cyclicMultipliersNat ℓ d).sup id = cyclicModulusNat ℓ (d - 1) := by
  refine le_antisymm
    (Finset.sup_le fun b hb ↦ le_cyclicModulusNat_of_mem_cyclicMultipliersNat hℓ hb) ?_
  exact Finset.le_sup (f := id) (cyclicModulusNat_mem_cyclicMultipliersNat ℓ hd)

/-- `Finset.max'` formulation of `sup_id_cyclicMultipliersNat`. -/
theorem max'_cyclicMultipliersNat {ℓ d : ℕ} (hℓ : 3 ≤ ℓ) (hd : 1 ≤ d) :
    (cyclicMultipliersNat ℓ d).max' (nonempty_cyclicMultipliersNat ℓ hd) =
      cyclicModulusNat ℓ (d - 1) := by
  rw [Finset.max'_eq_sup', Finset.sup'_eq_sup, sup_id_cyclicMultipliersNat hℓ hd]

/-! ### Section 2: Threshold-parameterized `cyclicModulus`, `cyclicModulusReal`, and
`cyclicMultipliers` -/

/-- Real-valued cyclic modulus formula `((1 - 2 ρ_α) ρ_α^{-d} + ρ_α) / (1 - ρ_α)`. When
`(ρ_α)⁻¹ ∈ ℕ`, this equals `(cyclicModulus f α d : ℝ)`. -/
def cyclicModulusReal (f : ℝ → ℝ) (α : ℝ) (d : ℕ) : ℝ :=
  ((1 - 2 * thresholdRadius f α) * (thresholdRadius f α) ^ (-(d : ℤ)) + thresholdRadius f α) /
    (1 - thresholdRadius f α)

/-- Natural-number cyclic covering modulus `q_d` associated to `f` and `α`, defined as
`cyclicModulusNat ⌊(thresholdRadius f α)⁻¹⌋₊ d`. -/
def cyclicModulus (f : ℝ → ℝ) (α : ℝ) (d : ℕ) : ℕ :=
  cyclicModulusNat ⌊(thresholdRadius f α)⁻¹⌋₊ d

/-- Cyclic multiplier finset `D_d` associated to `f` and `α`, defined as
`cyclicMultipliersNat ⌊(thresholdRadius f α)⁻¹⌋₊ d`. -/
def cyclicMultipliers (f : ℝ → ℝ) (α : ℝ) (d : ℕ) : Finset ℕ :=
  cyclicMultipliersNat ⌊(thresholdRadius f α)⁻¹⌋₊ d

/-- Definitional unfolding of `cyclicModulusReal`. -/
theorem cyclicModulusReal_def (f : ℝ → ℝ) (α : ℝ) (d : ℕ) :
    cyclicModulusReal f α d =
      ((1 - 2 * thresholdRadius f α) * (thresholdRadius f α) ^ (-(d : ℤ)) + thresholdRadius f α) /
        (1 - thresholdRadius f α) := by rfl

/-- Definitional unfolding of `cyclicModulus`. -/
theorem cyclicModulus_def (f : ℝ → ℝ) (α : ℝ) (d : ℕ) :
    cyclicModulus f α d = cyclicModulusNat ⌊(thresholdRadius f α)⁻¹⌋₊ d := by rfl

/-- Definitional unfolding of `cyclicMultipliers`. -/
theorem cyclicMultipliers_def (f : ℝ → ℝ) (α : ℝ) (d : ℕ) :
    cyclicMultipliers f α d = cyclicMultipliersNat ⌊(thresholdRadius f α)⁻¹⌋₊ d := by rfl

@[simp, grind =]
theorem cyclicModulus_zero (f : ℝ → ℝ) (α : ℝ) : cyclicModulus f α 0 = 1 := by rfl

@[simp, grind =]
theorem cyclicMultipliers_zero (f : ℝ → ℝ) (α : ℝ) : cyclicMultipliers f α 0 = ∅ := by rfl

@[simp, grind =]
theorem cyclicMultipliers_one (f : ℝ → ℝ) (α : ℝ) : cyclicMultipliers f α 1 = {1} := by
  simp [cyclicMultipliers]

private lemma four_le_floor_thresholdRadius_inv {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) : 4 ≤ ⌊(thresholdRadius f α)⁻¹⌋₊ := by
  have hpos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hle : thresholdRadius f α ≤ 1 / 4 := thresholdRadius_le_quarter hf hα₀ hα₁
  refine Nat.le_floor ?_
  rw [Nat.cast_ofNat, le_inv_comm₀ (by norm_num) hpos]
  linarith

/-- Whenever `(thresholdRadius f α)⁻¹ = (ℓ : ℝ)`, `cyclicModulus f α d = cyclicModulusNat ℓ d`. -/
theorem cyclicModulus_eq_cyclicModulusNat {f : ℝ → ℝ} {α : ℝ} {ℓ : ℕ}
    (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (d : ℕ) :
    cyclicModulus f α d = cyclicModulusNat ℓ d := by
  rw [cyclicModulus_def, hℓ, Nat.floor_natCast]

/-- Whenever `(thresholdRadius f α)⁻¹ = (ℓ : ℝ)`,
`cyclicMultipliers f α d = cyclicMultipliersNat ℓ d`. -/
theorem cyclicMultipliers_eq_cyclicMultipliersNat {f : ℝ → ℝ} {α : ℝ} {ℓ : ℕ}
    (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (d : ℕ) :
    cyclicMultipliers f α d = cyclicMultipliersNat ℓ d := by
  rw [cyclicMultipliers_def, hℓ, Nat.floor_natCast]

/-- When `(thresholdRadius f α)⁻¹ = (ℓ : ℝ)` for `f ∈ 𝒲` and `0 ≤ α < 1`, the rational expression
`cyclicModulusReal f α d` equals `(cyclicModulusNat ℓ d : ℝ)`. -/
theorem cyclicModulusReal_eq_cyclicModulusNat {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (d : ℕ) :
    cyclicModulusReal f α d = (cyclicModulusNat ℓ d : ℝ) := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_real : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by linarith
  have hℓ1_ne : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have hρ_eq : thresholdRadius f α = ((ℓ : ℝ))⁻¹ := by rw [← inv_inv (thresholdRadius f α), hℓ]
  have hzpow : (thresholdRadius f α) ^ (-(d : ℤ)) = (ℓ : ℝ) ^ d := by
    rw [zpow_neg, ← inv_zpow, hℓ, zpow_natCast]
  rw [cyclicModulusReal_def, hzpow, hρ_eq, cyclicModulusNat_cast_real (by omega)]
  field_simp [hℓ_ne, hℓ1_ne]

/-- Under `(thresholdRadius f α)⁻¹ ∈ ℕ`, `(cyclicModulus f α d : ℝ) = cyclicModulusReal f α d`. -/
theorem cyclicModulus_cast_eq_cyclicModulusReal {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    (d : ℕ) : (cyclicModulus f α d : ℝ) = cyclicModulusReal f α d := by
  obtain ⟨ℓ, -, hℓ⟩ := hρ
  rw [cyclicModulus_eq_cyclicModulusNat hℓ, cyclicModulusReal_eq_cyclicModulusNat hf hα₀ hα₁ hℓ]

/-- Real-cast description of `cyclicMultipliers f α d` for `d ≥ 2` when `(ρ_α)⁻¹ ∈ ℕ`, matching
`{q_{d - 1}} ∪ {ρ_α^{-j} | 0 ≤ j ≤ d - 2}`. -/
theorem image_natCast_cyclicMultipliers {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {d : ℕ} (hd : 2 ≤ d) :
    ((cyclicMultipliers f α d).image (Nat.cast : ℕ → ℝ) : Set ℝ) =
      {cyclicModulusReal f α (d - 1)} ∪
        {x : ℝ | ∃ j : ℕ, j ≤ d - 2 ∧ x = (thresholdRadius f α) ^ (-(j : ℤ))} := by
  obtain ⟨ℓ, -, hℓ⟩ := hρ
  have hmod_eq := cyclicModulusReal_eq_cyclicModulusNat hf hα₀ hα₁ hℓ (d - 1)
  ext x
  simp only [Finset.coe_image, mem_image, Finset.mem_coe,
    cyclicMultipliers_eq_cyclicMultipliersNat hℓ,
    cyclicMultipliersNat_eq_insert (by omega : 1 ≤ d), Finset.mem_insert, Finset.mem_image,
    Finset.mem_range, mem_union, mem_singleton_iff, mem_ofPred_eq, hmod_eq]
  constructor
  · rintro ⟨b, rfl | ⟨j, hj, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨j, by omega, ?_⟩
      rw [zpow_neg, ← inv_zpow, hℓ, zpow_natCast, Nat.cast_pow]
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨cyclicModulusNat ℓ (d - 1), Or.inl rfl, rfl⟩
    · refine ⟨ℓ ^ j, Or.inr ⟨j, by omega, rfl⟩, ?_⟩
      rw [zpow_neg, ← inv_zpow, hℓ, zpow_natCast, Nat.cast_pow]

/-- For `f ∈ 𝒲` and `0 ≤ α < 1`, every `cyclicModulus f α d` is at least `1`. -/
theorem one_le_cyclicModulus {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (d : ℕ) : 1 ≤ cyclicModulus f α d := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact one_le_cyclicModulusNat (by omega) d

/-- For `f ∈ 𝒲` and `0 ≤ α < 1`, `d ↦ cyclicModulus f α d` is strictly increasing. -/
theorem strictMono_cyclicModulus {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) : StrictMono (cyclicModulus f α) := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact strictMono_cyclicModulusNat (by omega)

/-- For `f ∈ 𝒲` and `0 ≤ α < 1`, `cyclicMultipliers f α d` has cardinality `d`. -/
theorem card_cyclicMultipliers {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (d : ℕ) : (cyclicMultipliers f α d).card = d := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact card_cyclicMultipliersNat (by omega) d

/-- For `f ∈ 𝒲` and `0 ≤ α < 1`, every `b ∈ cyclicMultipliers f α d` is at least `1`. -/
theorem one_le_of_mem_cyclicMultipliers {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {d b : ℕ} (hb : b ∈ cyclicMultipliers f α d) : 1 ≤ b := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact one_le_of_mem_cyclicMultipliersNat (by omega) hb

/-- For `1 ≤ d`, `1` belongs to `cyclicMultipliers f α d`. -/
theorem one_mem_cyclicMultipliers (f : ℝ → ℝ) (α : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    1 ∈ cyclicMultipliers f α d :=
  one_mem_cyclicMultipliersNat _ hd

/-- For `f ∈ 𝒲`, `0 ≤ α < 1`, and `1 ≤ d`, `(cyclicMultipliers f α d).sup id` equals
`cyclicModulus f α (d - 1)`. -/
theorem sup_id_cyclicMultipliers {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {d : ℕ} (hd : 1 ≤ d) :
    (cyclicMultipliers f α d).sup id = cyclicModulus f α (d - 1) := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact sup_id_cyclicMultipliersNat (by omega) hd

/-! ### Section 2: Axis-parallel cubes on `UnitAddTorus (Fin d)` and cube packing -/

/-- Axis-parallel closed cube in `𝕋^d = UnitAddTorus (Fin d)` centered at `c` with side length `s`:
`{x ∈ 𝕋^d | ∀ i, ‖x i - c i‖ ≤ s / 2}`. -/
def torusClosedCube {d : ℕ} (c : UnitAddTorus (Fin d)) (s : ℝ) : Set (UnitAddTorus (Fin d)) :=
  {x : UnitAddTorus (Fin d) | ∀ i : Fin d, ‖x i - c i‖ ≤ s / 2}

/-- Axis-parallel open cube in `𝕋^d = UnitAddTorus (Fin d)` centered at `c` with side length `s`:
`{x ∈ 𝕋^d | ∀ i, ‖x i - c i‖ < s / 2}`. -/
def torusOpenCube {d : ℕ} (c : UnitAddTorus (Fin d)) (s : ℝ) : Set (UnitAddTorus (Fin d)) :=
  {x : UnitAddTorus (Fin d) | ∀ i : Fin d, ‖x i - c i‖ < s / 2}

/-- Definitional unfolding of `torusClosedCube`. -/
theorem torusClosedCube_def {d : ℕ} (c : UnitAddTorus (Fin d)) (s : ℝ) :
    torusClosedCube c s = {x : UnitAddTorus (Fin d) | ∀ i : Fin d, ‖x i - c i‖ ≤ s / 2} := by rfl

/-- Definitional unfolding of `torusOpenCube`. -/
theorem torusOpenCube_def {d : ℕ} (c : UnitAddTorus (Fin d)) (s : ℝ) :
    torusOpenCube c s = {x : UnitAddTorus (Fin d) | ∀ i : Fin d, ‖x i - c i‖ < s / 2} := by rfl

@[simp, grind =]
theorem mem_torusClosedCube_iff {d : ℕ} {c x : UnitAddTorus (Fin d)} {s : ℝ} :
    x ∈ torusClosedCube c s ↔ ∀ i : Fin d, ‖x i - c i‖ ≤ s / 2 := by rfl

@[simp, grind =]
theorem mem_torusOpenCube_iff {d : ℕ} {c x : UnitAddTorus (Fin d)} {s : ℝ} :
    x ∈ torusOpenCube c s ↔ ∀ i : Fin d, ‖x i - c i‖ < s / 2 := by rfl

/-- Coordinatewise product representation of `torusClosedCube`. -/
theorem torusClosedCube_eq_pi_closedBall {d : ℕ} (c : UnitAddTorus (Fin d)) (s : ℝ) :
    torusClosedCube c s = Set.univ.pi fun i : Fin d ↦ Metric.closedBall (c i) (s / 2) := by
  ext x
  simp [Metric.mem_closedBall, dist_eq_norm]

/-- Coordinatewise product representation of `torusOpenCube`. -/
theorem torusOpenCube_eq_pi_ball {d : ℕ} (c : UnitAddTorus (Fin d)) (s : ℝ) :
    torusOpenCube c s = Set.univ.pi fun i : Fin d ↦ Metric.ball (c i) (s / 2) := by
  ext x
  simp [Metric.mem_ball, dist_eq_norm]

/-- `L^∞` metric closed-ball representation of `torusClosedCube` for `0 ≤ s`. -/
theorem torusClosedCube_eq_closedBall {d : ℕ} (c : UnitAddTorus (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    torusClosedCube c s = Metric.closedBall c (s / 2) := by
  ext x
  simp [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (div_nonneg hs zero_le_two)]

/-- `L^∞` metric open-ball representation of `torusOpenCube` for `0 < s`. -/
theorem torusOpenCube_eq_ball {d : ℕ} (c : UnitAddTorus (Fin d)) {s : ℝ} (hs : 0 < s) :
    torusOpenCube c s = Metric.ball c (s / 2) := by
  ext x
  simp [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (half_pos hs)]

/-- Every projected closed interval `[a, a + s]` on `UnitAddCircle` equals the closed metric ball
of radius `s / 2` centered at `(a + s / 2 : UnitAddCircle)`. -/
theorem coe_image_Icc_eq_closedBall (a s : ℝ) :
    ((↑) : ℝ → UnitAddCircle) '' Icc a (a + s) =
      Metric.closedBall ((a + s / 2 : ℝ) : UnitAddCircle) (s / 2) := by
  ext x
  simp only [mem_image, mem_Icc, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨t, ⟨ht₁, ht₂⟩, rfl⟩
    rw [← AddCircle.coe_sub]
    refine QuotientAddGroup.norm_mk_le_norm.trans ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · intro hx
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x - ((a + s / 2 : ℝ) : UnitAddCircle))
    set v : ℝ := y - round y
    have hv_coe : (v : UnitAddCircle) = x - ((a + s / 2 : ℝ) : UnitAddCircle) := by
      rw [← hy]
      simp [v]
    have hv_abs : |v| ≤ s / 2 := by
      have hv_half : |v| ≤ 1 / 2 := by simpa [v] using abs_sub_round y
      rw [← norm_coe_eq_abs_of_abs_le_half hv_half, hv_coe]
      exact hx
    rw [abs_le] at hv_abs
    refine ⟨a + s / 2 + v, ⟨by linarith [hv_abs.1], by linarith [hv_abs.2]⟩, ?_⟩
    rw [AddCircle.coe_add, hv_coe, add_sub_cancel]

/-- Every product of projected closed intervals `[a_i, a_i + s]` in `UnitAddTorus (Fin d)` is an
axis-parallel closed cube `torusClosedCube` of side length `s`. -/
theorem pi_coe_image_Icc_eq_torusClosedCube {d : ℕ} (a : Fin d → ℝ) (s : ℝ) :
    (Set.univ.pi fun i : Fin d ↦ ((↑) : ℝ → UnitAddCircle) '' Icc (a i) (a i + s)) =
      torusClosedCube (fun i ↦ ((a i + s / 2 : ℝ) : UnitAddCircle)) s := by
  rw [torusClosedCube_eq_pi_closedBall]
  ext x
  simp [coe_image_Icc_eq_closedBall]

/-- For any `s < 1` (in particular `s ≤ 1 / 2`), the interior of `torusClosedCube c s` in
`UnitAddTorus (Fin d)` is `torusOpenCube c s`. -/
theorem interior_torusClosedCube {d : ℕ} (c : UnitAddTorus (Fin d)) {s : ℝ} (hs : s < 1) :
    interior (torusClosedCube c s) = torusOpenCube c s := by
  rw [torusClosedCube_eq_pi_closedBall, torusOpenCube_eq_pi_ball, interior_pi_set finite_univ]
  ext x
  simp [interior_closedBall_unitAddCircle _ (by linarith : s / 2 < 1 / 2)]

/-- Core slice-averaging cube-packing bound on `𝕋^d`: if `2 ≤ ℓ` and `1 / (ℓ : ℝ) < s ≤ 1 / 2`,
any finite indexed family of pairwise-disjoint axis-parallel open cubes of side length `s` in
`UnitAddTorus (Fin d)` has cardinality at most `cyclicModulusNat ℓ d`. -/
theorem card_le_cyclicModulusNat_of_pairwise_disjoint_torusOpenCube {d ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {s : ℝ} (hs₀ : 1 / (ℓ : ℝ) < s) (hs₁ : s ≤ 1 / 2)
    {ι : Type*} [Fintype ι] {c : ι → UnitAddTorus (Fin d)}
    (hdisj : Pairwise fun i j ↦ Disjoint (torusOpenCube (c i) s) (torusOpenCube (c j) s)) :
    Fintype.card ι ≤ cyclicModulusNat ℓ d := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hs_pos : 0 < s := (div_pos zero_lt_one hℓ_pos).trans hs₀
  induction d generalizing ι with
  | zero =>
    rw [cyclicModulusNat_zero, Fintype.card_le_one_iff]
    intro i j
    by_contra hij
    have hmem (k : ι) : (Fin.elim0 : UnitAddTorus (Fin 0)) ∈ torusOpenCube (c k) s :=
      fun r ↦ Fin.elim0 r
    exact Set.disjoint_left.mp (hdisj hij) (hmem i) (hmem j)
  | succ d ih =>
    classical
    let S : UnitAddCircle → Finset ι := fun x₀ ↦ Finset.univ.filter fun i ↦ ‖x₀ - c i 0‖ < s / 2
    have hslice (x₀ : UnitAddCircle) : (S x₀).card ≤ cyclicModulusNat ℓ d := by
      let c' : {i : ι // i ∈ S x₀} → UnitAddTorus (Fin d) := fun u r ↦ c u.1 r.succ
      have hdisj' : Pairwise fun u v : {i : ι // i ∈ S x₀} ↦
          Disjoint (torusOpenCube (c' u) s) (torusOpenCube (c' v) s) := by
        intro u v huv
        rw [Set.disjoint_left]
        intro y hyu hyv
        let x : UnitAddTorus (Fin (d + 1)) := Fin.cons x₀ y
        have hxu : x ∈ torusOpenCube (c u.1) s := by
          intro k
          refine Fin.cases ?_ ?_ k
          · dsimp only [x]
            rw [Fin.cons_zero]
            exact (Finset.mem_filter.mp u.2).2
          · intro r
            simpa [x, c'] using hyu r
        have hxv : x ∈ torusOpenCube (c v.1) s := by
          intro k
          refine Fin.cases ?_ ?_ k
          · dsimp only [x]
            rw [Fin.cons_zero]
            exact (Finset.mem_filter.mp v.2).2
          · intro r
            simpa [x, c'] using hyv r
        exact Set.disjoint_left.mp (hdisj (Subtype.coe_ne_coe.mpr huv)) hxu hxv
      simpa [Fintype.card_coe] using ih (c := c') hdisj'
    let B : ι → Set UnitAddCircle := fun i ↦ Metric.ball (c i 0) (s / 2)
    have hB_meas (i : ι) : MeasurableSet (B i) := Metric.isOpen_ball.measurableSet
    have hB_vol (i : ι) : volume (B i) = ENNReal.ofReal s := by
      rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
        show 2 * (s / 2) = s by ring, min_eq_right (by linarith)]
    have hsum_eq : ∫⁻ x₀ : UnitAddCircle,
        (∑ i : ι, (B i).indicator (1 : UnitAddCircle → ℝ≥0∞) x₀) ∂volume =
          ENNReal.ofReal ((Fintype.card ι : ℝ) * s) := by
      rw [lintegral_finsetSum Finset.univ
        (f := fun i x₀ ↦ (B i).indicator (1 : UnitAddCircle → ℝ≥0∞) x₀)
        (fun i _ ↦ measurable_const.indicator (hB_meas i))]
      simp only [lintegral_indicator_one (hB_meas _), hB_vol, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hptwise (x₀ : UnitAddCircle) :
        (∑ i : ι, (B i).indicator (1 : UnitAddCircle → ℝ≥0∞) x₀) ≤
          ENNReal.ofReal (cyclicModulusNat ℓ d : ℝ) := by
      have hind : (∑ i : ι, (B i).indicator (1 : UnitAddCircle → ℝ≥0∞) x₀) =
          ((S x₀).card : ℝ≥0∞) := by
        have hcongr (i : ι) :
            (B i).indicator (1 : UnitAddCircle → ℝ≥0∞) x₀ = if i ∈ S x₀ then 1 else 0 := by
          simp [B, S, Set.indicator_apply, Metric.mem_ball, dist_eq_norm]
        simp_rw [hcongr]
        simp
      rw [hind, ENNReal.ofReal_natCast]
      exact_mod_cast hslice x₀
    have hlint_le : ENNReal.ofReal ((Fintype.card ι : ℝ) * s) ≤
        ENNReal.ofReal (cyclicModulusNat ℓ d : ℝ) := by
      rw [← hsum_eq]
      refine (lintegral_mono hptwise).trans_eq ?_
      simp
    have hreal_le : (Fintype.card ι : ℝ) * s ≤ (cyclicModulusNat ℓ d : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hlint_le
    rcases eq_or_ne (Fintype.card ι) 0 with h0 | hne0
    · omega
    · have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
      have hstrict : (Fintype.card ι : ℝ) * (1 / (ℓ : ℝ)) < (cyclicModulusNat ℓ d : ℝ) :=
        (mul_lt_mul_of_pos_left hs₀ hcard_pos).trans_le hreal_le
      have hmul_lt : (Fintype.card ι : ℝ) < ((ℓ * cyclicModulusNat ℓ d : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        have := mul_lt_mul_of_pos_left hstrict hℓ_pos
        rwa [← mul_assoc, mul_comm (ℓ : ℝ), mul_assoc, mul_one_div_cancel hℓ_pos.ne', mul_one]
          at this
      have hnat_lt : Fintype.card ι < ℓ * cyclicModulusNat ℓ d := by exact_mod_cast hmul_lt
      rw [cyclicModulusNat_succ]
      omega

/-- Axis-parallel cube-packing bound on `𝕋^d`: for an antipodal wave `f`, threshold `0 ≤ α < 1`
with `(ρ_α)⁻¹ ∈ ℕ`, and side length `ρ_α < s ≤ 1 / 2`, any finite indexed family of axis-parallel
closed cubes of side length `s` in `UnitAddTorus (Fin d)` with pairwise disjoint interiors has
cardinality at most `cyclicModulus f α d`. -/
theorem card_le_cyclicModulus_of_pairwise_disjoint_interior {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {s : ℝ} (hs₀ : thresholdRadius f α < s) (hs₁ : s ≤ 1 / 2)
    {d : ℕ} {ι : Type*} [Fintype ι] {c : ι → UnitAddTorus (Fin d)}
    (hdisj : Pairwise fun i j ↦
      Disjoint (interior (torusClosedCube (c i) s)) (interior (torusClosedCube (c j) s))) :
    Fintype.card ι ≤ cyclicModulus f α d := by
  obtain ⟨ℓ, -, hℓ⟩ := hρ
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hρ_eq : thresholdRadius f α = 1 / (ℓ : ℝ) := by
    rw [← inv_inv (thresholdRadius f α), hℓ, one_div]
  rw [cyclicModulus_eq_cyclicModulusNat hℓ]
  have hdisj_open :
      Pairwise fun i j ↦ Disjoint (torusOpenCube (c i) s) (torusOpenCube (c j) s) := by
    simpa [interior_torusClosedCube _ (hs₁.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))] using hdisj
  exact card_le_cyclicModulusNat_of_pairwise_disjoint_torusOpenCube (by omega) (hρ_eq ▸ hs₀) hs₁
    hdisj_open

/-- Finite-family formulation of the torus cube-packing bound: any finite collection `𝒞` of
axis-parallel closed cubes of side length `s` (`ρ_α < s ≤ 1 / 2`) in `UnitAddTorus (Fin d)` whose
interiors are pairwise disjoint satisfies `𝒞.card ≤ cyclicModulus f α d`. -/
theorem finset_card_le_cyclicModulus_of_pairwiseDisjoint_interior {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {s : ℝ} (hs₀ : thresholdRadius f α < s) (hs₁ : s ≤ 1 / 2)
    {d : ℕ} {𝒞 : Finset (Set (UnitAddTorus (Fin d)))}
    (hcubes : ∀ Q ∈ 𝒞, ∃ c : UnitAddTorus (Fin d), Q = torusClosedCube c s)
    (hdisj : (𝒞 : Set (Set (UnitAddTorus (Fin d)))).PairwiseDisjoint interior) :
    𝒞.card ≤ cyclicModulus f α d := by
  let c : {Q // Q ∈ 𝒞} → UnitAddTorus (Fin d) := fun u ↦ (hcubes u.1 u.2).choose
  have hc_eq (u : {Q // Q ∈ 𝒞}) : u.1 = torusClosedCube (c u) s :=
    (hcubes u.1 u.2).choose_spec
  have hpair : Pairwise fun u v : {Q // Q ∈ 𝒞} ↦
      Disjoint (interior (torusClosedCube (c u) s)) (interior (torusClosedCube (c v) s)) := by
    intro u v huv
    rw [← hc_eq u, ← hc_eq v]
    exact hdisj u.2 v.2 (Subtype.coe_ne_coe.mpr huv)
  simpa [Fintype.card_coe] using
    card_le_cyclicModulus_of_pairwise_disjoint_interior hf hα₀ hα₁ hρ hs₀ hs₁ hpair

/-! ### Section 2: Strict cyclic covering, boundary gap, and optimality -/

private lemma dvd_pow_mul_div_of_forall_min_le {ℓ m r : ℕ} (hℓ : 4 ≤ ℓ)
    (hr_lt : r < cyclicModulusNat ℓ (m + 1))
    (hrem_bound : ∀ j < m + 1,
      ℓ * min ((ℓ ^ j * r) % cyclicModulusNat ℓ (m + 1))
        (cyclicModulusNat ℓ (m + 1) - (ℓ ^ j * r) % cyclicModulusNat ℓ (m + 1)) ≤
        cyclicModulusNat ℓ (m + 1)) :
    (ℓ - 1) ∣ ((ℓ ^ (m + 1) * r) / cyclicModulusNat ℓ (m + 1)) := by
  set q : ℕ := cyclicModulusNat ℓ (m + 1)
  have hq_pos : 0 < q := cyclicModulusNat_pos (by omega : 2 ≤ ℓ) (m + 1)
  have hnot_dvd_q : ¬ (ℓ ∣ q) := by
    intro hdvd
    have hmod0 := Nat.mod_eq_zero_of_dvd hdvd
    have hmod1 : q % ℓ = ℓ - 1 := cyclicModulusNat_succ_mod (by omega : 2 ≤ ℓ) m
    omega
  have hdig_dvd (j : ℕ) (hj : j < m + 1) : (ℓ - 1) ∣ ((ℓ * ((ℓ ^ j * r) % q)) / q) := by
    set t : ℕ := (ℓ ^ j * r) % q
    have ht_lt : t < q := Nat.mod_lt _ hq_pos
    have hlt_j : ℓ * min t (q - t) < q :=
      lt_of_le_of_ne (hrem_bound j hj) fun heq ↦ hnot_dvd_q ⟨_, heq.symm⟩
    rcases le_total t (q - t) with hmin | hmin
    · rw [min_eq_left hmin] at hlt_j
      rw [Nat.div_eq_of_lt hlt_j]
      exact dvd_zero _
    · rw [min_eq_right hmin] at hlt_j
      have hsub1 : (ℓ - 1) * q + q = ℓ * q := by
        have : ℓ - 1 + 1 = ℓ := by omega
        nlinarith
      have hlow : (ℓ - 1) * q < ℓ * t := by
        have hsub : ℓ * (q - t) = ℓ * q - ℓ * t := Nat.mul_sub ℓ q t
        omega
      have hhigh : ℓ * t - (ℓ - 1) * q < q := by
        have hlt_top : ℓ * t < ℓ * q := Nat.mul_lt_mul_of_pos_left ht_lt (by omega)
        omega
      have hsplit : ℓ * t = (ℓ * t - (ℓ - 1) * q) + q * (ℓ - 1) := by
        rw [mul_comm q (ℓ - 1)]
        omega
      rw [hsplit, Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt hhigh, zero_add]
  have hquot_dvd : ∀ j ≤ m + 1, (ℓ - 1) ∣ ((ℓ ^ j * r) / q) := by
    intro j hj
    induction j with
    | zero => simp [Nat.div_eq_of_lt hr_lt]
    | succ j ih =>
      have hdvd_prev : (ℓ - 1) ∣ ((ℓ ^ j * r) / q) := ih (by omega)
      have hstep : (ℓ ^ (j + 1) * r) / q = ℓ * ((ℓ ^ j * r) / q) + (ℓ * ((ℓ ^ j * r) % q)) / q := by
        have hdiv : ℓ ^ j * r = q * ((ℓ ^ j * r) / q) + (ℓ ^ j * r) % q :=
          (Nat.div_add_mod (ℓ ^ j * r) q).symm
        have hmul : ℓ ^ (j + 1) * r = ℓ * ((ℓ ^ j * r) % q) + q * (ℓ * ((ℓ ^ j * r) / q)) := by
          calc
            ℓ ^ (j + 1) * r = ℓ * (ℓ ^ j * r) := by rw [pow_succ', mul_assoc]
            _ = ℓ * (q * ((ℓ ^ j * r) / q) + (ℓ ^ j * r) % q) := congrArg (ℓ * ·) hdiv
            _ = ℓ * ((ℓ ^ j * r) % q) + q * (ℓ * ((ℓ ^ j * r) / q)) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ hq_pos, add_comm]
      rw [hstep]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_prev ℓ) (hdig_dvd j (by omega))
  exact hquot_dvd (m + 1) le_rfl

private lemma not_dvd_pow_mul_div_cyclicModulusNat {ℓ m r : ℕ} (hℓ : 4 ≤ ℓ)
    (hr_pos : 1 ≤ r) (hr_lt : r < cyclicModulusNat ℓ (m + 1)) :
    ¬ ((ℓ - 1) ∣ ((ℓ ^ (m + 1) * r) / cyclicModulusNat ℓ (m + 1))) := by
  intro hdvd_top
  set q : ℕ := cyclicModulusNat ℓ (m + 1)
  have hq_pos : 0 < q := by omega
  set u : ℕ := r / (ℓ - 2)
  set s : ℕ := r % (ℓ - 2)
  have hs_lt : s < ℓ - 2 := Nat.mod_lt r (by omega)
  have hr_decomp : r = (ℓ - 2) * u + s := (Nat.div_add_mod r (ℓ - 2)).symm
  have hid : (ℓ - 1) * q = (ℓ - 2) * ℓ ^ (m + 1) + 1 :=
    sub_one_mul_cyclicModulusNat (by omega : 2 ≤ ℓ) (m + 1)
  rcases eq_or_ne s 0 with hs0 | hs_ne
  · rw [hs0, add_zero] at hr_decomp
    have hu_pos : 1 ≤ u := by
      rcases eq_or_ne u 0 with hu0 | hu
      · rw [hu0, mul_zero] at hr_decomp
        omega
      · exact Nat.pos_of_ne_zero hu
    have hu_lt : u < q := by nlinarith
    have h1_le_lu : 1 ≤ (ℓ - 1) * u := Nat.mul_pos (by omega) hu_pos
    have hdiv_eq : (ℓ ^ (m + 1) * r) / q = (ℓ - 1) * u - 1 := by
      have hident : ℓ ^ (m + 1) * r = (q - u) + q * ((ℓ - 1) * u - 1) := by
        zify [h1_le_lu, hu_lt.le, (by omega : 1 ≤ ℓ), (by omega : 2 ≤ ℓ)] at hid hr_decomp ⊢
        calc
          (ℓ : ℤ) ^ (m + 1) * (r : ℤ) = (((ℓ : ℤ) - 2) * (ℓ : ℤ) ^ (m + 1)) * (u : ℤ) := by
            rw [hr_decomp]
            ring
          _ = (((ℓ : ℤ) - 1) * (q : ℤ) - 1) * (u : ℤ) := by
            have : ((ℓ : ℤ) - 2) * (ℓ : ℤ) ^ (m + 1) = ((ℓ : ℤ) - 1) * (q : ℤ) - 1 := by linarith
            rw [this]
          _ = ((q : ℤ) - (u : ℤ)) + (q : ℤ) * (((ℓ : ℤ) - 1) * (u : ℤ) - 1) := by ring
      rw [hident, Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv_eq] at hdvd_top
    have hdvd_one : (ℓ - 1) ∣ 1 := by
      refine (Nat.dvd_add_right hdvd_top).mp ?_
      have hadd : (ℓ - 1) * u - 1 + 1 = (ℓ - 1) * u := Nat.sub_add_cancel h1_le_lu
      rw [hadd]
      exact dvd_mul_right (ℓ - 1) u
    have : ℓ - 1 ≤ 1 := Nat.le_of_dvd one_pos hdvd_one
    omega
  · have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs_ne
    have hdiv_eq : (ℓ ^ (m + 1) * r) / q = (ℓ - 1) * u + s := by
      have hdiff_int :
          ((ℓ : ℤ) - 2) * ((ℓ : ℤ) ^ (m + 1) * (r : ℤ) -
              (((ℓ : ℤ) - 1) * (u : ℤ) + (s : ℤ)) * (q : ℤ)) =
            (s : ℤ) * (q : ℤ) - (r : ℤ) := by
        zify [(by omega : 1 ≤ ℓ), (by omega : 2 ≤ ℓ)] at hid hr_decomp
        calc
          ((ℓ : ℤ) - 2) * ((ℓ : ℤ) ^ (m + 1) * (r : ℤ) -
              (((ℓ : ℤ) - 1) * (u : ℤ) + (s : ℤ)) * (q : ℤ)) =
              (((ℓ : ℤ) - 2) * (ℓ : ℤ) ^ (m + 1)) * (r : ℤ) -
                (((ℓ : ℤ) - 1) * (((ℓ : ℤ) - 2) * (u : ℤ)) +
                  ((ℓ : ℤ) - 2) * (s : ℤ)) * (q : ℤ) := by
            ring
          _ = (((ℓ : ℤ) - 1) * (q : ℤ) - 1) * (r : ℤ) -
                (((ℓ : ℤ) - 1) * ((r : ℤ) - (s : ℤ)) + ((ℓ : ℤ) - 2) * (s : ℤ)) * (q : ℤ) := by
            have h1 : ((ℓ : ℤ) - 2) * (ℓ : ℤ) ^ (m + 1) = ((ℓ : ℤ) - 1) * (q : ℤ) - 1 := by
              linarith
            have h2 : ((ℓ : ℤ) - 2) * (u : ℤ) = (r : ℤ) - (s : ℤ) := by linarith
            rw [h1, h2]
          _ = (s : ℤ) * (q : ℤ) - (r : ℤ) := by ring
      have hsq_pos : 0 < (s : ℤ) * (q : ℤ) - (r : ℤ) := by
        have : (1 : ℤ) * (q : ℤ) ≤ (s : ℤ) * (q : ℤ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hs_pos) (by positivity)
        have : (r : ℤ) < (q : ℤ) := by exact_mod_cast hr_lt
        linarith
      have hsq_lt : (s : ℤ) * (q : ℤ) - (r : ℤ) < ((ℓ : ℤ) - 2) * (q : ℤ) := by
        have hs_le_int : (s : ℤ) ≤ (ℓ : ℤ) - 3 := by omega
        have : (s : ℤ) * (q : ℤ) ≤ ((ℓ : ℤ) - 3) * (q : ℤ) :=
          mul_le_mul_of_nonneg_right hs_le_int (by positivity)
        have : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr_pos
        have : (1 : ℤ) ≤ (q : ℤ) := by omega
        linarith
      have hpos_l2 : (0 : ℤ) < (ℓ : ℤ) - 2 := by omega
      have hlow : ((ℓ - 1) * u + s) * q ≤ ℓ ^ (m + 1) * r := by
        zify [(by omega : 1 ≤ ℓ)]
        nlinarith
      have hhigh : ℓ ^ (m + 1) * r < ((ℓ - 1) * u + s + 1) * q := by
        zify [(by omega : 1 ≤ ℓ)]
        nlinarith
      exact le_antisymm
        (Nat.le_pred_of_lt ((Nat.div_lt_iff_lt_mul hq_pos).mpr hhigh))
        ((Nat.le_div_iff_mul_le hq_pos).mpr hlow)
    rw [hdiv_eq] at hdvd_top
    have hdvd_s : (ℓ - 1) ∣ s := (Nat.dvd_add_right (dvd_mul_right (ℓ - 1) u)).mp hdvd_top
    have : ℓ - 1 ≤ s := Nat.le_of_dvd hs_pos hdvd_s
    omega

/-- Base-`ℓ` strict cyclic covering theorem: for `4 ≤ ℓ`, `1 ≤ d`, and every `1 ≤ k < q_d`, some
multiplier `b ∈ cyclicMultipliersNat ℓ d` satisfies `1 / ℓ < ‖(b * k) / q_d‖_𝕋`. -/
theorem exists_mem_cyclicMultipliersNat_lt_norm {ℓ d k : ℕ} (hℓ : 4 ≤ ℓ) (hd : 1 ≤ d)
    (hk₀ : 1 ≤ k) (hk₁ : k < cyclicModulusNat ℓ d) :
    ∃ b ∈ cyclicMultipliersNat ℓ d,
      1 / (ℓ : ℝ) < ‖((((b * k : ℕ) : ℝ) / (cyclicModulusNat ℓ d : ℝ) : ℝ) : UnitAddCircle)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  set q' : ℕ := cyclicModulusNat ℓ m
  set q : ℕ := cyclicModulusNat ℓ (m + 1)
  have hℓq' : ℓ * q' = q + 1 := (cyclicModulusNat_succ_add_one (by omega : 2 ≤ ℓ) m).symm
  set r : ℕ := (q' * k) % q
  have hr_lt : r < q := Nat.mod_lt _ (by omega)
  have hr_pos : 1 ≤ r := by
    refine Nat.pos_of_ne_zero fun hr0 ↦ ?_
    have hdvd : q ∣ q' * k := Nat.dvd_of_mod_eq_zero hr0
    have hdvd_mul : q ∣ (ℓ * q') * k := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right hdvd ℓ
    rw [hℓq', add_mul, one_mul] at hdvd_mul
    have hdvd_k : q ∣ k := (Nat.dvd_add_right ⟨k, rfl⟩).mp hdvd_mul
    have hle : q ≤ k := Nat.le_of_dvd (by omega) hdvd_k
    omega
  by_contra! hle
  have hmin_le (b : ℕ) (hb : b ∈ cyclicMultipliersNat ℓ (m + 1)) :
      ℓ * min ((b * k) % q) (q - (b * k) % q) ≤ q := by
    have hb_norm := hle b hb
    rw [norm_natCast_div_unitAddCircle] at hb_norm
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hreal : (ℓ : ℝ) * ((min ((b * k) % q) (q - (b * k) % q) : ℕ) : ℝ) ≤ (q : ℝ) := by
      rw [div_le_div_iff₀ hq_pos hℓ_pos, one_mul, mul_comm] at hb_norm
      exact hb_norm
    exact_mod_cast hreal
  have hrem_bound (j : ℕ) (hj : j < m + 1) :
      ℓ * min ((ℓ ^ j * r) % q) (q - (ℓ ^ j * r) % q) ≤ q := by
    cases j with
    | zero =>
      have h0 : (ℓ ^ 0 * r) % q = (q' * k) % q := by simp [r]
      rw [h0]
      exact hmin_le q' (cyclicModulusNat_mem_cyclicMultipliersNat ℓ (Nat.succ_pos m))
    | succ i =>
      have hi_mem : ℓ ^ i ∈ cyclicMultipliersNat ℓ (m + 1) :=
        pow_mem_cyclicMultipliersNat ℓ (by omega)
      have hmod : (ℓ ^ (i + 1) * r) % q = (ℓ ^ i * k) % q := by
        calc
          (ℓ ^ (i + 1) * ((q' * k) % q)) % q = (ℓ ^ (i + 1) * (q' * k)) % q := by
            rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_refl q), ← Nat.mul_mod]
          _ = (ℓ ^ i * ((ℓ * q') * k)) % q := by rw [pow_succ, mul_assoc, mul_assoc]
          _ = (ℓ ^ i * ((q + 1) * k)) % q := by rw [hℓq']
          _ = (ℓ ^ i * k + q * (ℓ ^ i * k)) % q := by ring_nf
          _ = (ℓ ^ i * k) % q := Nat.add_mul_mod_self_left _ _ _
      rw [hmod]
      exact hmin_le (ℓ ^ i) hi_mem
  exact not_dvd_pow_mul_div_cyclicModulusNat hℓ hr_pos hr_lt
    (dvd_pow_mul_div_of_forall_min_le hℓ hr_lt hrem_bound)

/-- Integer-numerator formulation of `exists_mem_cyclicMultipliersNat_lt_norm` for any `k : ℤ` not
divisible by `cyclicModulusNat ℓ d`. -/
theorem exists_mem_cyclicMultipliersNat_lt_norm_int {ℓ d : ℕ} {k : ℤ} (hℓ : 4 ≤ ℓ) (hd : 1 ≤ d)
    (hk : ¬ ((cyclicModulusNat ℓ d : ℤ) ∣ k)) :
    ∃ b ∈ cyclicMultipliersNat ℓ d,
      1 / (ℓ : ℝ) < ‖((((b : ℤ) * k : ℤ) : ℝ) / (cyclicModulusNat ℓ d : ℝ) : UnitAddCircle)‖ := by
  set q : ℕ := cyclicModulusNat ℓ d
  have hq1 : 1 ≤ q := one_le_cyclicModulusNat (by omega) d
  have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
  set k' : ℕ := (k % (q : ℤ)).toNat
  have hk'_eq : (k' : ℤ) = k % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hq_pos.ne')
  have hk'_lt : k' < q := by
    have : (k' : ℤ) < (q : ℤ) := hk'_eq ▸ Int.emod_lt_of_pos k hq_pos
    exact_mod_cast this
  have hk'_pos : 1 ≤ k' := by
    refine Nat.pos_of_ne_zero fun h0 ↦ hk ?_
    have : k % (q : ℤ) = 0 := by omega
    exact Int.dvd_of_emod_eq_zero this
  obtain ⟨b, hb, hnorm⟩ := exists_mem_cyclicMultipliersNat_lt_norm hℓ hd hk'_pos hk'_lt
  refine ⟨b, hb, ?_⟩
  have hmod_eq : (((b : ℤ) * k) % (q : ℤ)).toNat = (b * k') % q := by
    have h1 : ((b : ℤ) * k) % (q : ℤ) = (((b * k') % q : ℕ) : ℤ) := by
      have hmod2 : ((b : ℤ) * (k % (q : ℤ))) % (q : ℤ) = ((b : ℤ) * k) % (q : ℤ) := by
        rw [Int.mul_emod (b : ℤ) (k % (q : ℤ)), Int.emod_emod, ← Int.mul_emod]
      rw [← hmod2, ← hk'_eq]
      exact_mod_cast rfl
    rw [h1, Int.toNat_natCast]
  rw [coe_intCast_div_eq_natCast_div_unitAddCircle ((b : ℤ) * k) hq1, hmod_eq,
    norm_natCast_div_unitAddCircle, Nat.mod_mod]
  rwa [norm_natCast_div_unitAddCircle] at hnorm

/-- Discrete boundary-gap inequality on `UnitAddCircle`: for positive integers `ℓ, q ≥ 1` and any
`z : ℤ`, strict separation `1 / ℓ < ‖z / q‖_𝕋` implies `1 / ℓ + 1 / (ℓ * q) ≤ ‖z / q‖_𝕋`. -/
theorem one_div_add_div_le_norm_of_lt {ℓ q : ℕ} (hℓ : 1 ≤ ℓ) (hq : 1 ≤ q) {z : ℤ}
    (hlt : 1 / (ℓ : ℝ) < ‖(((z : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖) :
    1 / (ℓ : ℝ) + 1 / ((ℓ : ℝ) * (q : ℝ)) ≤ ‖(((z : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖ := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [coe_intCast_div_eq_natCast_div_unitAddCircle z hq, norm_natCast_div_unitAddCircle] at hlt ⊢
  set m : ℕ := (z % (q : ℤ)).toNat
  set t : ℕ := min (m % q) (q - m % q)
  have hq_lt_lt : q < ℓ * t := by
    have hreal : (q : ℝ) < (ℓ : ℝ) * (t : ℝ) := by
      rwa [div_lt_div_iff₀ hℓ_pos hq_pos, one_mul, mul_comm (t : ℝ) (ℓ : ℝ)] at hlt
    exact_mod_cast hreal
  have hq1_le : ((q : ℝ) + 1) ≤ (ℓ : ℝ) * (t : ℝ) := by exact_mod_cast hq_lt_lt
  have hcomb :
      1 / (ℓ : ℝ) + 1 / ((ℓ : ℝ) * (q : ℝ)) = ((q : ℝ) + 1) / ((ℓ : ℝ) * (q : ℝ)) := by
    field_simp
  rw [hcomb, div_le_div_iff₀ (mul_pos hℓ_pos hq_pos) hq_pos]
  nlinarith

/-- Threshold-radius boundary-gap inequality: when `(ρ_α)⁻¹ ∈ ℕ` and `1 ≤ q`, any `z : ℤ`
satisfying `ρ_α < ‖z / q‖_𝕋` actually satisfies `ρ_α + ρ_α / q ≤ ‖z / q‖_𝕋`. -/
theorem thresholdRadius_add_div_le_norm {f : ℝ → ℝ} {α : ℝ}
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {q : ℕ} (hq : 1 ≤ q) {z : ℤ}
    (hlt : thresholdRadius f α < ‖(((z : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖) :
    thresholdRadius f α + thresholdRadius f α / (q : ℝ) ≤
      ‖(((z : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖ := by
  obtain ⟨ℓ, hℓ1, hℓ⟩ := hρ
  have hρ_eq : thresholdRadius f α = 1 / (ℓ : ℝ) := by
    rw [← inv_inv (thresholdRadius f α), hℓ, one_div]
  rw [hρ_eq] at hlt ⊢
  rw [div_div]
  exact one_div_add_div_le_norm_of_lt hℓ1 hq hlt

/-- Strict cyclic covering property for `cyclicMultipliers f α d`: when `f ∈ 𝒲`, `0 ≤ α < 1`,
`(ρ_α)⁻¹ ∈ ℕ`, and `1 ≤ d`, every `1 ≤ k < cyclicModulus f α d` admits `b ∈ cyclicMultipliers f α d`
with `ρ_α < ‖(b * k) / q_d‖_𝕋`. -/
theorem exists_mem_cyclicMultipliers {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {d k : ℕ} (hd : 1 ≤ d) (hk₀ : 1 ≤ k) (hk₁ : k < cyclicModulus f α d) :
    ∃ b ∈ cyclicMultipliers f α d,
      thresholdRadius f α <
        ‖((((b * k : ℕ) : ℝ) / (cyclicModulus f α d : ℝ) : ℝ) : UnitAddCircle)‖ := by
  obtain ⟨ℓ, -, hℓ⟩ := hρ
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hρ_eq : thresholdRadius f α = 1 / (ℓ : ℝ) := by
    rw [← inv_inv (thresholdRadius f α), hℓ, one_div]
  rw [cyclicMultipliers_eq_cyclicMultipliersNat hℓ, cyclicModulus_eq_cyclicModulusNat hℓ, hρ_eq]
  rw [cyclicModulus_eq_cyclicModulusNat hℓ] at hk₁
  exact exists_mem_cyclicMultipliersNat_lt_norm hℓ4 hd hk₀ hk₁

/-- Integer-numerator strict cyclic covering property for `cyclicMultipliers f α d` whenever `k : ℤ`
is not divisible by `cyclicModulus f α d`. -/
theorem exists_mem_cyclicMultipliers_int {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {d : ℕ} (hd : 1 ≤ d) {k : ℤ} (hk : ¬ ((cyclicModulus f α d : ℤ) ∣ k)) :
    ∃ b ∈ cyclicMultipliers f α d,
      thresholdRadius f α <
        ‖((((b : ℤ) * k : ℤ) : ℝ) / (cyclicModulus f α d : ℝ) : UnitAddCircle)‖ := by
  obtain ⟨ℓ, -, hℓ⟩ := hρ
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hρ_eq : thresholdRadius f α = 1 / (ℓ : ℝ) := by
    rw [← inv_inv (thresholdRadius f α), hℓ, one_div]
  rw [cyclicMultipliers_eq_cyclicMultipliersNat hℓ, cyclicModulus_eq_cyclicModulusNat hℓ, hρ_eq]
  rw [cyclicModulus_eq_cyclicModulusNat hℓ] at hk
  exact exists_mem_cyclicMultipliersNat_lt_norm_int hℓ4 hd hk

/-- Base-`ℓ` optimality of `cyclicModulusNat ℓ d`: if `2 ≤ ℓ`, `2 ≤ q`, and `b : Fin d → ℤ`
satisfy `∃ j, 1 / ℓ < ‖(k * b j) / q‖_𝕋` for all `1 ≤ k < q`, then `q ≤ cyclicModulusNat ℓ d`. -/
theorem le_cyclicModulusNat_of_strict_cover {ℓ d q : ℕ} (hℓ : 2 ≤ ℓ) (hq : 2 ≤ q)
    {b : Fin d → ℤ}
    (hcov : ∀ k : ℕ, 1 ≤ k → k < q →
      ∃ j : Fin d, 1 / (ℓ : ℝ) < ‖((((k : ℤ) * b j : ℤ) : ℝ) / (q : ℝ) : UnitAddCircle)‖) :
    q ≤ cyclicModulusNat ℓ d := by
  let z : Fin q → UnitAddTorus (Fin d) := fun u j ↦
    (((((u : ℕ) : ℤ) * b j : ℤ) : ℝ) / (q : ℝ) : UnitAddCircle)
  have hdiff_gt : ∀ {u v : Fin q}, u ≠ v → 1 / (ℓ : ℝ) < ‖z u - z v‖ := by
    have hlt_case : ∀ {u v : Fin q}, v < u → 1 / (ℓ : ℝ) < ‖z u - z v‖ := by
      intro u v hvu
      set k : ℕ := (u : ℕ) - (v : ℕ)
      have hk₀ : 1 ≤ k := by omega
      have hk₁ : k < q := by omega
      obtain ⟨j, hj⟩ := hcov k hk₀ hk₁
      have hcoord : (z u - z v) j =
          ((((k : ℤ) * b j : ℤ) : ℝ) / (q : ℝ) : UnitAddCircle) := by
        simp only [z, Pi.sub_apply, ← AddCircle.coe_sub]
        congr 1
        have hsub : ((u : ℕ) : ℤ) - ((v : ℕ) : ℤ) = (k : ℤ) := by omega
        have hcast : (((u : ℕ) : ℝ) - ((v : ℕ) : ℝ)) = (k : ℝ) := by exact_mod_cast hsub
        push_cast
        rw [← sub_div, ← sub_mul, hcast]
      exact hj.trans_le (hcoord ▸ norm_le_pi_norm (z u - z v) j)
    intro u v huv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [norm_sub_rev]
      exact hlt_case hlt
    · exact hlt_case hgt
  let off : Finset (Fin q × Fin q) := (Finset.univ : Finset (Fin q)).offDiag
  have hoff_ne : off.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [off]
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image off (fun p ↦ ‖z p.1 - z p.2‖) hoff_ne
  set s : ℝ := ‖z p₀.1 - z p₀.2‖
  have hs_le_of_ne {u v : Fin q} (huv : u ≠ v) : s ≤ ‖z u - z v‖ :=
    hmin (u, v) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, huv⟩)
  have hs₀ : 1 / (ℓ : ℝ) < s := hdiff_gt (Finset.mem_offDiag.mp hp₀).2.2
  have hs_pos : 0 < s := (by positivity : (0 : ℝ) < 1 / (ℓ : ℝ)).trans hs₀
  have hs₁ : s ≤ 1 / 2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ norm_le_half_unitAddCircle _
  have hdisj :
      Pairwise fun u v : Fin q ↦ Disjoint (torusOpenCube (z u) s) (torusOpenCube (z v) s) := by
    intro u v huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    have hs_le : s ≤ ‖z u - z v‖ := hs_le_of_ne huv
    have hnorm_lt : ‖z u - z v‖ < s := by
      refine (pi_norm_lt_iff hs_pos).mpr fun j ↦ ?_
      have heq : z u j - z v j = (x j - z v j) - (x j - z u j) := by abel
      calc
        ‖(z u - z v) j‖ = ‖(x j - z v j) - (x j - z u j)‖ := by rw [Pi.sub_apply, heq]
        _ ≤ ‖x j - z v j‖ + ‖x j - z u j‖ := norm_sub_le _ _
        _ < s / 2 + s / 2 := add_lt_add (hxv j) (hxu j)
        _ = s := add_halves s
    exact hs_le.not_gt hnorm_lt
  simpa [Fintype.card_fin] using
    card_le_cyclicModulusNat_of_pairwise_disjoint_torusOpenCube hℓ hs₀ hs₁ hdisj

/-- Optimality of `cyclicModulus f α d`: if `f ∈ 𝒲`, `0 ≤ α < 1`, `(ρ_α)⁻¹ ∈ ℕ`, `2 ≤ q`, and
`b : Fin d → ℤ` strictly separate every `1 ≤ k < q` beyond `ρ_α`, then `q ≤ cyclicModulus f α d`. -/
theorem le_cyclicModulus_of_strict_cover {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {d q : ℕ} (hq : 2 ≤ q) {b : Fin d → ℤ}
    (hcov : ∀ k : ℕ, 1 ≤ k → k < q →
      ∃ j : Fin d,
        thresholdRadius f α < ‖((((k : ℤ) * b j : ℤ) : ℝ) / (q : ℝ) : UnitAddCircle)‖) :
    q ≤ cyclicModulus f α d := by
  obtain ⟨ℓ, -, hℓ⟩ := hρ
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hρ_eq : thresholdRadius f α = 1 / (ℓ : ℝ) := by
    rw [← inv_inv (thresholdRadius f α), hℓ, one_div]
  rw [cyclicModulus_eq_cyclicModulusNat hℓ]
  exact le_cyclicModulusNat_of_strict_cover (by omega : 2 ≤ ℓ) hq (b := b)
    (by simpa [hρ_eq] using hcov)

/-- `Finset.sup'` (`max_{1 ≤ j ≤ d}`) formulation of `le_cyclicModulus_of_strict_cover` for
`1 ≤ d`. -/
theorem le_cyclicModulus_of_strict_cover_sup' {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) {b : Fin d → ℤ}
    (hcov : ∀ k : ℕ, 1 ≤ k → k < q →
      thresholdRadius f α <
        Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
          fun j : Fin d ↦ ‖((((k : ℤ) * b j : ℤ) : ℝ) / (q : ℝ) : UnitAddCircle)‖) :
    q ≤ cyclicModulus f α d := by
  refine le_cyclicModulus_of_strict_cover hf hα₀ hα₁ hρ hq (b := b) fun k hk₀ hk₁ ↦ ?_
  obtain ⟨j, -, hj⟩ := (Finset.lt_sup'_iff _).mp (hcov k hk₀ hk₁)
  exact ⟨j, hj⟩

/-- Optimal strict cyclic covering theorem: for any antipodal wave `f ∈ 𝒲` and threshold
`0 ≤ α < 1` with `(ρ_α)⁻¹ ∈ ℕ`,
1. for every `d ≥ 0`, `cyclicModulusReal f α d` is the positive integer `cyclicModulus f α d`;
2. for every `d ≥ 1`, `cyclicMultipliers f α d` consists of `d` distinct positive integers;
3. for every `d ≥ 1` and `1 ≤ k < cyclicModulus f α d`, there exists
   `b ∈ cyclicMultipliers f α d` such that `‖(b * k) / cyclicModulus f α d‖_𝕋 > ρ_α`;
4. `cyclicModulus f α d` is the largest integer modulus admitting a strict cyclic cover with `d`
   integer multipliers `b_1, …, b_d ∈ ℤ`. -/
theorem main_cover {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    (∀ d : ℕ, (cyclicModulus f α d : ℝ) = cyclicModulusReal f α d ∧ 1 ≤ cyclicModulus f α d) ∧
      (∀ d : ℕ, 1 ≤ d →
        (cyclicMultipliers f α d).card = d ∧
          (∀ b ∈ cyclicMultipliers f α d, 1 ≤ b) ∧
          ∀ k : ℕ, 1 ≤ k → k < cyclicModulus f α d →
            ∃ b ∈ cyclicMultipliers f α d,
              thresholdRadius f α <
                ‖((((b * k : ℕ) : ℝ) / (cyclicModulus f α d : ℝ) : ℝ) : UnitAddCircle)‖) ∧
      ∀ (d q : ℕ), 2 ≤ q → ∀ b : Fin d → ℤ,
        (∀ k : ℕ, 1 ≤ k → k < q →
          ∃ j : Fin d,
            thresholdRadius f α < ‖((((k : ℤ) * b j : ℤ) : ℝ) / (q : ℝ) : UnitAddCircle)‖) →
        q ≤ cyclicModulus f α d :=
  ⟨fun d ↦ ⟨cyclicModulus_cast_eq_cyclicModulusReal hf hα₀ hα₁ hρ d,
      one_le_cyclicModulus hf hα₀ hα₁ d⟩,
    fun d hd ↦ ⟨card_cyclicMultipliers hf hα₀ hα₁ d,
      fun _ hb ↦ one_le_of_mem_cyclicMultipliers hf hα₀ hα₁ hb,
      fun _ hk₀ hk₁ ↦ exists_mem_cyclicMultipliers hf hα₀ hα₁ hρ hd hk₀ hk₁⟩,
    fun _ _ hq _ hcov ↦ le_cyclicModulus_of_strict_cover hf hα₀ hα₁ hρ hq hcov⟩

/-- Concrete specialization of `cyclicModulus` to the cosine sign-correlation threshold (`α = 0`,
`ρ_0 = 1 / 4`), yielding `q_d = (2 * 4^d + 1) / 3` (`1, 3, 11, 43, …`). -/
theorem cyclicModulus_cosineWave_zero (d : ℕ) :
    cyclicModulus cosineWave 0 d = (2 * 4 ^ d + 1) / 3 := by
  have hℓ : (thresholdRadius cosineWave 0)⁻¹ = ((4 : ℕ) : ℝ) := by
    rw [thresholdRadius_cosineWave_zero]
    norm_num
  rw [cyclicModulus_eq_cyclicModulusNat hℓ, cyclicModulusNat_eq_div (by omega)]

end Papers.arxiv_2610_38135
