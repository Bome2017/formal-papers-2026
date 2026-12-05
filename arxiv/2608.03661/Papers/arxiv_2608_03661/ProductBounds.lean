module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Swaroop Hegde, Andrew Lott, Giorgis Petridis,
and Nagendar Reddy Ponagandla, "Refined upper bounds on Schur-like numbers", arXiv:2608.03661v1
(math.CO, math.NT; submitted 2026-08-04, updated 2026-08-05), https://arxiv.org/abs/2608.03661.
Original paper copyright (c) 2026 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Product Bounds and Asymptotics for Schur-Like Numbers

This module defines the real-valued product bound
`Papers.arxiv_2608_03661.schurLikeProd m r = ∏ k ∈ {1, …, r}, (1 + 2 k^(1/m))`
for `m`-Schur-like numbers and develops its algebraic, degree-drop, and asymptotic properties
(all declarations in `namespace Papers.arxiv_2608_03661`).

## Main declarations

- **Product functional and basic API**:
  - `Papers.arxiv_2608_03661.schurLikeProd`, `Papers.arxiv_2608_03661.schurLikeProd_def`,
    `Papers.arxiv_2608_03661.schurLikeProd_zero_right`,
    `Papers.arxiv_2608_03661.schurLikeProd_one_right`,
    `Papers.arxiv_2608_03661.schurLikeProd_succ`: definition, small-index evaluations, and
    one-step recurrence for `∏ k ∈ {1, …, r}, (1 + 2 k^(1/m))`.
  - `Papers.arxiv_2608_03661.one_le_schurLikeProd`, `Papers.arxiv_2608_03661.schurLikeProd_pos`,
    `Papers.arxiv_2608_03661.schurLikeProd_mono_right`,
    `Papers.arxiv_2608_03661.prod_one_div_eq_inv_schurLikeProd`: positivity, monotonicity in `r`,
    and reciprocal product representation of vertex weights.
- **Degree-drop, vertex-weight, and inductive-step estimates**:
  - `Papers.arxiv_2608_03661.one_add_two_rpow_mul_inv_schurLikeProd_le`: degree-drop
    weight-amplification factor `1 + 2 d^(1/m)` when `d ≤ du` and `d' + 1 ≤ du`.
  - `Papers.arxiv_2608_03661.inv_schurLikeProd_succ_le_third_mul`,
    `Papers.arxiv_2608_03661.inv_schurLikeProd_le_one_div_three_rpow`: shift bound
    `(schurLikeProd m (s + 1))⁻¹ ≤ (1 / 3) * (schurLikeProd m s)⁻¹` and single-vertex weight
    upper bound `(schurLikeProd m d)⁻¹ ≤ 1 / (3 d^(1/m))` for `1 ≤ d`.
  - `Papers.arxiv_2608_03661.rpow_pow_sub_one_div_two_eq`: exponent simplification
    `(d^(1/m))^(m - 1) / (2 d) = 1 / (2 d^(1/m))` for `1 ≤ m` and `1 ≤ d`.
  - `Papers.arxiv_2608_03661.case_two_weight_lower_bound`,
    `Papers.arxiv_2608_03661.case_two_total_weight_le_one`,
    `Papers.arxiv_2608_03661.case_two_total_weight_lt_one`: closing algebraic estimates deducing
    `W ≤ 1` (and `W < 1` when `1 ≤ m` and `2 ≤ d`) in the dense-branching case.
- **Factorial comparison and asymptotic forms**:
  - `Papers.arxiv_2608_03661.schurLikeProd_le_three_pow_mul_factorial`,
    `Papers.arxiv_2608_03661.schurLikeProd_lt_three_pow_mul_factorial`: comparison
    `schurLikeProd m r ≤ 3^r (r!)^(1/m)`, strict when `1 ≤ m` and `2 ≤ r`.
  - `Papers.arxiv_2608_03661.schurLikeFixedError`,
    `Papers.arxiv_2608_03661.schurLikeFixedError_def`,
    `Papers.arxiv_2608_03661.schurLikeProd_eq_two_rpow_add_mul_factorial`,
    `Papers.arxiv_2608_03661.isLittleO_schurLikeFixedError`: fixed-`m` identity
    `schurLikeProd m r = 2^(r + schurLikeFixedError m r) (r!)^(1/m)` with
    `schurLikeFixedError m =o[atTop] (fun r ↦ (r : ℝ))` for `1 ≤ m`.
  - `Papers.arxiv_2608_03661.schurLikeLogError`,
    `Papers.arxiv_2608_03661.schurLikeLogError_def`,
    `Papers.arxiv_2608_03661.three_pow_mul_factorial_rpow_eq_three_rpow_add`,
    `Papers.arxiv_2608_03661.isLittleO_schurLikeLogError`: logarithmic-regime identity
    `3^r (r!)^(1 / m r) = 3^(r + schurLikeLogError m r)` with
    `schurLikeLogError m =o[atTop] (fun r ↦ (r : ℝ))` whenever `m r / log r → ∞`.

## Source correspondence

- Section 1, Theorem 1 (`\label{thm:schurlike}`, line 118) and Eq. `\eqref{eq:Smr}` (line 125):
  `schurLikeProd`, `schurLikeProd_le_three_pow_mul_factorial`,
  `schurLikeProd_lt_three_pow_mul_factorial`.
- Section 1, fixed-`m` and logarithmic-`m` asymptotics (lines 127–134):
  `schurLikeFixedError`, `schurLikeProd_eq_two_rpow_add_mul_factorial`,
  `isLittleO_schurLikeFixedError`, `schurLikeLogError`,
  `three_pow_mul_factorial_rpow_eq_three_rpow_add`, `isLittleO_schurLikeLogError`.
- Section 2, Eq. `\eqref{eq:weights}` (line 192), Proposition 4 (`\label{prop:weight_le1}`,
  lines 220–293), and proof of Theorem 1 (line 303):
  `prod_one_div_eq_inv_schurLikeProd`, `one_add_two_rpow_mul_inv_schurLikeProd_le`,
  `inv_schurLikeProd_succ_le_third_mul`, `inv_schurLikeProd_le_one_div_three_rpow`,
  `rpow_pow_sub_one_div_two_eq`, `case_two_weight_lower_bound`,
  `case_two_total_weight_le_one`, `case_two_total_weight_lt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03661

/-! ### Product functional and basic properties -/

/-- The product `∏ k ∈ {1, …, r}, (1 + 2 k^(1/m))` bounding `m`-Schur-like numbers for
`r`-colorings. -/
noncomputable def schurLikeProd (m r : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 r, (1 + 2 * (k : ℝ) ^ (1 / (m : ℝ)))

/-- Unfolding identity for `Nat.schurLikeProd`. -/
theorem schurLikeProd_def (m r : ℕ) :
    schurLikeProd m r = ∏ k ∈ Finset.Icc 1 r, (1 + 2 * (k : ℝ) ^ (1 / (m : ℝ))) :=
  rfl

@[simp]
theorem schurLikeProd_zero_right (m : ℕ) : schurLikeProd m 0 = 1 := by
  simp [schurLikeProd]

@[simp]
theorem schurLikeProd_one_right (m : ℕ) : schurLikeProd m 1 = 3 := by
  rw [schurLikeProd, Finset.Icc_self, Finset.prod_singleton, Nat.cast_one, Real.one_rpow]
  norm_num

/-- One-step recurrence extending `Nat.schurLikeProd` from `r` to `r + 1`. -/
theorem schurLikeProd_succ (m r : ℕ) :
    schurLikeProd m (r + 1) =
      schurLikeProd m r * (1 + 2 * ((r + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ))) := by
  simpa [schurLikeProd] using
    Finset.prod_Icc_succ_top (a := 1) (b := r) (Nat.le_add_left 1 r)
      (fun k ↦ 1 + 2 * (k : ℝ) ^ (1 / (m : ℝ)))

private lemma one_le_schurLikeFactor (m k : ℕ) :
    1 ≤ 1 + 2 * (k : ℝ) ^ (1 / (m : ℝ)) := by
  have hk : 0 ≤ (k : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  linarith

/-- `Nat.schurLikeProd m r` is always at least `1`. -/
theorem one_le_schurLikeProd (m r : ℕ) : 1 ≤ schurLikeProd m r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [schurLikeProd_succ]
    exact one_le_mul_of_one_le_of_one_le ih (one_le_schurLikeFactor m (r + 1))

/-- `Nat.schurLikeProd m r` is strictly positive for all `m` and `r`. -/
theorem schurLikeProd_pos (m r : ℕ) : 0 < schurLikeProd m r :=
  lt_of_lt_of_le zero_lt_one (one_le_schurLikeProd m r)

/-- `Nat.schurLikeProd m r` is monotone in `r`. -/
theorem schurLikeProd_mono_right {m r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    schurLikeProd m r₁ ≤ schurLikeProd m r₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, schurLikeProd_succ]
    exact ih.trans (le_mul_of_one_le_right (schurLikeProd_pos m (r₁ + k)).le
      (one_le_schurLikeFactor m (r₁ + k + 1)))

/-- The product of `1 / (1 + 2 k^(1/m))` over `k ∈ {1, …, d}` equals `(Nat.schurLikeProd m d)⁻¹`. -/
theorem prod_one_div_eq_inv_schurLikeProd (m d : ℕ) :
    (∏ k ∈ Finset.Icc 1 d, (1 / (1 + 2 * (k : ℝ) ^ (1 / (m : ℝ))))) =
      (schurLikeProd m d)⁻¹ := by
  simp [schurLikeProd, one_div, Finset.prod_inv_distrib]

/-! ### Weight-ratio, vertex-weight, and Case 2 algebraic estimates -/

/-- Decreasing the degree parameter from `du ≥ d` to `d'` with `d' + 1 ≤ du` multiplies the
reciprocal product `(Nat.schurLikeProd m du)⁻¹` by at least `1 + 2 d^(1/m)`. -/
theorem one_add_two_rpow_mul_inv_schurLikeProd_le {m d du d' : ℕ}
    (hd : d ≤ du) (hdrop : d' + 1 ≤ du) :
    (1 + 2 * (d : ℝ) ^ (1 / (m : ℝ))) * (schurLikeProd m du)⁻¹ ≤ (schurLikeProd m d')⁻¹ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hdrop)
  have hs : d' ≤ s := Nat.le_of_succ_le_succ hdrop
  have hpow : (d : ℝ) ^ (1 / (m : ℝ)) ≤ ((s + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg d) (Nat.cast_le.mpr hd)
      (div_nonneg zero_le_one (Nat.cast_nonneg m))
  have hprod :
      schurLikeProd m d' * (1 + 2 * (d : ℝ) ^ (1 / (m : ℝ))) ≤ schurLikeProd m (s + 1) := by
    rw [schurLikeProd_succ]
    exact mul_le_mul (schurLikeProd_mono_right hs) (by linarith)
      (le_trans zero_le_one (one_le_schurLikeFactor m d)) (schurLikeProd_pos m s).le
  have hpos_du : 0 < schurLikeProd m (s + 1) := schurLikeProd_pos m (s + 1)
  have hpos_d' : 0 < schurLikeProd m d' := schurLikeProd_pos m d'
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpos_du hpos_d']
  linarith

private lemma three_mul_schurLikeProd_le_succ (m s : ℕ) :
    3 * schurLikeProd m s ≤ schurLikeProd m (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [schurLikeProd_succ m (s + 1)]
    have hpow : ((s + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ)) ≤ ((s + 2 : ℕ) : ℝ) ^ (1 / (m : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ (s + 1))
        (div_nonneg zero_le_one (Nat.cast_nonneg m))
    calc
      3 * schurLikeProd m (s + 1)
        = (3 * schurLikeProd m s) * (1 + 2 * ((s + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ))) := by
            rw [schurLikeProd_succ m s]; ring
      _ ≤ schurLikeProd m (s + 1) * (1 + 2 * ((s + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ))) :=
            mul_le_mul_of_nonneg_right ih
              (le_trans zero_le_one (one_le_schurLikeFactor m (s + 1)))
      _ ≤ schurLikeProd m (s + 1) * (1 + 2 * ((s + 2 : ℕ) : ℝ) ^ (1 / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (schurLikeProd_pos m (s + 1)).le

/-- Incrementing the upper index of `(Nat.schurLikeProd m s)⁻¹` multiplies it by at most
`1 / 3`. -/
theorem inv_schurLikeProd_succ_le_third_mul (m s : ℕ) :
    (schurLikeProd m (s + 1))⁻¹ ≤ (1 / 3 : ℝ) * (schurLikeProd m s)⁻¹ := by
  have h := inv_anti₀ (mul_pos (by norm_num : (0 : ℝ) < 3) (schurLikeProd_pos m s))
    (three_mul_schurLikeProd_le_succ m s)
  simpa [one_div, mul_inv, mul_comm] using h

/-- For every `d ≥ 1`, `(Nat.schurLikeProd m d)⁻¹ ≤ 1 / (3 d^(1/m))`. -/
theorem inv_schurLikeProd_le_one_div_three_rpow {m d : ℕ} (hd : 1 ≤ d) :
    (schurLikeProd m d)⁻¹ ≤ 1 / (3 * (d : ℝ) ^ (1 / (m : ℝ))) := by
  have hd_pos : 0 < (d : ℝ) ^ (1 / (m : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  have hle : 3 * (d : ℝ) ^ (1 / (m : ℝ)) ≤ schurLikeProd m d := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hd
    rcases s with _ | s
    · simp
    · rw [schurLikeProd_succ m (s + 1)]
      have hs1 : 3 ≤ schurLikeProd m (s + 1) := by
        simpa using schurLikeProd_mono_right (m := m) (Nat.le_add_left 1 s)
      have hnn : 0 ≤ ((s + 1 + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ)) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact mul_le_mul hs1 (by linarith) hnn (schurLikeProd_pos m (s + 1)).le
  simpa [one_div] using inv_anti₀ (by positivity) hle

/-- For `1 ≤ m` and `1 ≤ d`, `(d^(1/m))^(m - 1) / (2 d) = 1 / (2 d^(1/m))`. -/
theorem rpow_pow_sub_one_div_two_eq {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ((d : ℝ) ^ (1 / (m : ℝ))) ^ (m - 1) / (2 * (d : ℝ)) =
      1 / (2 * (d : ℝ) ^ (1 / (m : ℝ))) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hx0 : 0 < (d : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hd0 _
  rw [div_eq_div_iff (by positivity) (by positivity)]
  calc
    ((d : ℝ) ^ (1 / (m : ℝ))) ^ (m - 1) * (2 * (d : ℝ) ^ (1 / (m : ℝ)))
      = 2 * (((d : ℝ) ^ (1 / (m : ℝ))) ^ (m - 1) * (d : ℝ) ^ (1 / (m : ℝ))) := by ring
    _ = 2 * (((d : ℝ) ^ (1 / (m : ℝ))) ^ (m - 1 + 1)) := by rw [← pow_succ]
    _ = 2 * (((d : ℝ) ^ (1 / (m : ℝ))) ^ m) := by rw [Nat.sub_add_cancel hm]
    _ = 2 * ((d : ℝ) ^ (1 / (m : ℝ) * (m : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    _ = 2 * ((d : ℝ) ^ (1 : ℝ)) := by rw [one_div_mul_cancel hm0.ne']
    _ = 1 * (2 * (d : ℝ)) := by rw [Real.rpow_one, one_mul]

/-- Combining `(W - wv) / (2 d^(1/m)) ≤ wZ` with `(1 + 2 d^(1/m)) wZ ≤ wH'` yields
`(1 + 1 / (2 d^(1/m))) (W - wv) ≤ wH'` whenever `1 ≤ d`. -/
theorem case_two_weight_lower_bound {m d : ℕ} {W wv wZ wH' : ℝ} (hd : 1 ≤ d)
    (hwZ : (W - wv) / (2 * (d : ℝ) ^ (1 / (m : ℝ))) ≤ wZ)
    (hwH' : (1 + 2 * (d : ℝ) ^ (1 / (m : ℝ))) * wZ ≤ wH') :
    (1 + 1 / (2 * (d : ℝ) ^ (1 / (m : ℝ)))) * (W - wv) ≤ wH' := by
  set x : ℝ := (d : ℝ) ^ (1 / (m : ℝ))
  have hx : 0 < x := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  have hid : (1 + 1 / (2 * x)) * (W - wv) = (1 + 2 * x) * ((W - wv) / (2 * x)) := by
    field_simp
    ring
  rw [hid]
  exact (mul_le_mul_of_nonneg_left hwZ (by positivity)).trans hwH'

/-- From `0 ≤ W - wv`, `wv ≤ 1 / (3 d^(1/m))`, `(1 + 1 / (2 d^(1/m))) (W - wv) ≤ wH'`, and
`wH' ≤ 1` for `1 ≤ d`, it follows that `W ≤ 1`. -/
theorem case_two_total_weight_le_one {m d : ℕ} {W wv wH' : ℝ} (hd : 1 ≤ d)
    (hsub : 0 ≤ W - wv)
    (hwv : wv ≤ 1 / (3 * (d : ℝ) ^ (1 / (m : ℝ))))
    (hwH'_lb : (1 + 1 / (2 * (d : ℝ) ^ (1 / (m : ℝ)))) * (W - wv) ≤ wH')
    (hwH'_ub : wH' ≤ 1) :
    W ≤ 1 := by
  set x : ℝ := (d : ℝ) ^ (1 / (m : ℝ))
  have hx1 : 1 ≤ x :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hd) (div_nonneg zero_le_one (Nat.cast_nonneg m))
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hc0 : 0 ≤ 1 - 1 / (3 * x) := by
    have h3 : 1 / (3 * x) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hid : (1 - 1 / (3 * x)) * (1 + 1 / (2 * x)) = 1 + (x - 1) / (6 * x ^ 2) := by
    field_simp
    ring
  have hextra : 0 ≤ ((x - 1) / (6 * x ^ 2)) * (W - wv) :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) hsub
  have hmul : (1 + (x - 1) / (6 * x ^ 2)) * (W - wv) ≤ 1 - 1 / (3 * x) := by
    calc
      (1 + (x - 1) / (6 * x ^ 2)) * (W - wv)
        = (1 - 1 / (3 * x)) * ((1 + 1 / (2 * x)) * (W - wv)) := by rw [← hid, mul_assoc]
      _ ≤ (1 - 1 / (3 * x)) * 1 := mul_le_mul_of_nonneg_left (hwH'_lb.trans hwH'_ub) hc0
      _ = 1 - 1 / (3 * x) := mul_one _
  linarith

/-- Strict refinement of `Nat.case_two_total_weight_le_one`: when `1 ≤ m`, `2 ≤ d`, and
`0 < W - wv`, the total weight satisfies `W < 1`. -/
theorem case_two_total_weight_lt_one {m d : ℕ} {W wv wH' : ℝ} (hm : 1 ≤ m) (hd : 2 ≤ d)
    (hsub : 0 < W - wv)
    (hwv : wv ≤ 1 / (3 * (d : ℝ) ^ (1 / (m : ℝ))))
    (hwH'_lb : (1 + 1 / (2 * (d : ℝ) ^ (1 / (m : ℝ)))) * (W - wv) ≤ wH')
    (hwH'_ub : wH' ≤ 1) :
    W < 1 := by
  set x : ℝ := (d : ℝ) ^ (1 / (m : ℝ))
  have hx1 : 1 < x :=
    Real.one_lt_rpow (Nat.one_lt_cast.mpr hd) (one_div_pos.mpr (Nat.cast_pos.mpr hm))
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hc0 : 0 ≤ 1 - 1 / (3 * x) := by
    have h3 : 1 / (3 * x) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hid : (1 - 1 / (3 * x)) * (1 + 1 / (2 * x)) = 1 + (x - 1) / (6 * x ^ 2) := by
    field_simp
    ring
  have hextra : 0 < ((x - 1) / (6 * x ^ 2)) * (W - wv) :=
    _root_.mul_pos (_root_.div_pos (by linarith) (by positivity)) hsub
  have hmul : (1 + (x - 1) / (6 * x ^ 2)) * (W - wv) ≤ 1 - 1 / (3 * x) := by
    calc
      (1 + (x - 1) / (6 * x ^ 2)) * (W - wv)
        = (1 - 1 / (3 * x)) * ((1 + 1 / (2 * x)) * (W - wv)) := by rw [← hid, mul_assoc]
      _ ≤ (1 - 1 / (3 * x)) * 1 := mul_le_mul_of_nonneg_left (hwH'_lb.trans hwH'_ub) hc0
      _ = 1 - 1 / (3 * x) := mul_one _
  linarith

/-! ### Factorial upper bounds -/

/-- For all natural numbers `m` and `r`, `Nat.schurLikeProd m r ≤ 3^r (r!)^(1/m)`. -/
theorem schurLikeProd_le_three_pow_mul_factorial (m r : ℕ) :
    schurLikeProd m r ≤ (3 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) := by
  induction r with
  | zero => simp [Real.one_rpow]
  | succ r ih =>
    rw [schurLikeProd_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hy : 1 ≤ ((r + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 r)
        (div_nonneg zero_le_one (Nat.cast_nonneg m))
    calc
      schurLikeProd m r * (1 + 2 * ((r + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ)))
        ≤ ((3 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ))) *
            (3 * ((r + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ))) :=
          mul_le_mul ih (by linarith) (le_trans zero_le_one (one_le_schurLikeFactor m (r + 1)))
            (by positivity)
      _ = (3 : ℝ) ^ r * 3 *
            (((r + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ)) * (r.factorial : ℝ) ^ (1 / (m : ℝ))) := by ring

/-- When `1 ≤ m` and `2 ≤ r`, the inequality `Nat.schurLikeProd m r < 3^r (r!)^(1/m)` is strict. -/
theorem schurLikeProd_lt_three_pow_mul_factorial {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) :
    schurLikeProd m r < (3 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [schurLikeProd_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hy : 1 < ((s + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ)) :=
    Real.one_lt_rpow (Nat.one_lt_cast.mpr hr) (one_div_pos.mpr (Nat.cast_pos.mpr hm))
  have hlt :
      schurLikeProd m s * (1 + 2 * ((s + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ))) <
        schurLikeProd m s * (3 * ((s + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ))) :=
    mul_lt_mul_of_pos_left (by linarith) (schurLikeProd_pos m s)
  have hle :
      schurLikeProd m s * (3 * ((s + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ))) ≤
        ((3 : ℝ) ^ s * (s.factorial : ℝ) ^ (1 / (m : ℝ))) *
          (3 * ((s + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ))) :=
    mul_le_mul_of_nonneg_right (schurLikeProd_le_three_pow_mul_factorial m s) (by linarith)
  calc
    schurLikeProd m s * (1 + 2 * ((s + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ)))
      < ((3 : ℝ) ^ s * (s.factorial : ℝ) ^ (1 / (m : ℝ))) *
          (3 * ((s + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ))) := lt_of_lt_of_le hlt hle
    _ = (3 : ℝ) ^ s * 3 *
          (((s + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ)) * (s.factorial : ℝ) ^ (1 / (m : ℝ))) := by ring

/-! ### Asymptotic representations -/

/-- Additive exponent error in `Nat.schurLikeProd m r = 2^(r + o(r)) (r!)^(1/m)` for fixed `m`. -/
noncomputable def schurLikeFixedError (m r : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 r, Real.log (1 + 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ))))) / Real.log 2

/-- Unfolding identity for `Nat.schurLikeFixedError`. -/
theorem schurLikeFixedError_def (m r : ℕ) :
    schurLikeFixedError m r =
      (∑ k ∈ Finset.Icc 1 r, Real.log (1 + 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ))))) / Real.log 2 :=
  rfl

/-- Exact representation `Nat.schurLikeProd m r = 2^(r + schurLikeFixedError m r) (r!)^(1/m)`. -/
theorem schurLikeProd_eq_two_rpow_add_mul_factorial (m r : ℕ) :
    schurLikeProd m r =
      (2 : ℝ) ^ ((r : ℝ) + schurLikeFixedError m r) * (r.factorial : ℝ) ^ (1 / (m : ℝ)) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  induction r with
  | zero =>
    simp [schurLikeFixedError, Real.one_rpow]
  | succ r ih =>
    set y : ℝ := ((r + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ))
    have hy : 0 < y := Real.rpow_pos_of_pos (by positivity) _
    have h1y : 0 < 1 + 1 / (2 * y) := by positivity
    have herr :
        schurLikeFixedError m (r + 1) =
          schurLikeFixedError m r + Real.log (1 + 1 / (2 * y)) / Real.log 2 := by
      rw [schurLikeFixedError, schurLikeFixedError,
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 r), add_div]
    have hexp :
        (2 : ℝ) ^ (Real.log (1 + 1 / (2 * y)) / Real.log 2) = 1 + 1 / (2 * y) := by
      rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ hlog2, Real.exp_log h1y]
    have hrpow :
        (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) + schurLikeFixedError m (r + 1)) =
          (2 : ℝ) ^ ((r : ℝ) + schurLikeFixedError m r) * 2 * (1 + 1 / (2 * y)) := by
      have hsplit :
          ((r + 1 : ℕ) : ℝ) + schurLikeFixedError m (r + 1) =
            ((r : ℝ) + schurLikeFixedError m r) + 1 +
              Real.log (1 + 1 / (2 * y)) / Real.log 2 := by
        rw [herr]
        push_cast
        ring
      rw [hsplit, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_one, hexp]
    have hfac : 1 + 2 * y = 2 * y * (1 + 1 / (2 * y)) := by
      field_simp
      ring
    rw [schurLikeProd_succ, ih, hrpow, Nat.factorial_succ, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    change (2 : ℝ) ^ ((r : ℝ) + schurLikeFixedError m r) *
        (r.factorial : ℝ) ^ (1 / (m : ℝ)) * (1 + 2 * y) =
      (2 : ℝ) ^ ((r : ℝ) + schurLikeFixedError m r) * 2 * (1 + 1 / (2 * y)) *
        (y * (r.factorial : ℝ) ^ (1 / (m : ℝ)))
    rw [hfac]
    ring

private lemma schurLikeFixedTerm_nonneg (m k : ℕ) :
    0 ≤ Real.log (1 + 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ)))) := by
  apply Real.log_nonneg
  have hk : 0 ≤ (k : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hdiv : 0 ≤ 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ))) := div_nonneg zero_le_one (by linarith)
  linarith

private lemma schurLikeFixedTerm_le_inv_two_rpow (m k : ℕ) :
    Real.log (1 + 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ)))) ≤
      1 / (2 * (k : ℝ) ^ (1 / (m : ℝ))) := by
  set t : ℝ := 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ)))
  have ht : 0 ≤ t := div_nonneg zero_le_one (mul_nonneg zero_le_two
    (Real.rpow_nonneg (Nat.cast_nonneg k) _))
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
  linarith

/-- For any fixed `m ≥ 1`, `Nat.schurLikeFixedError m =o[Filter.atTop] (fun r ↦ (r : ℝ))`. -/
theorem isLittleO_schurLikeFixedError {m : ℕ} (hm : 1 ≤ m) :
    (schurLikeFixedError m) =o[Filter.atTop] (fun r : ℕ ↦ (r : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (c * Real.log 2))
  have hNpos : 0 < (N : ℝ) := lt_trans (by positivity) hN
  set K : ℕ := N ^ m
  obtain ⟨R, hR⟩ := exists_nat_ge ((2 * (K : ℝ)) / (c * Real.log 2))
  filter_upwards [Filter.eventually_ge_atTop R] with r hr
  have herr_nn : 0 ≤ schurLikeFixedError m r :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ schurLikeFixedTerm_nonneg m k) hlog2.le
  have hsum_split :
      (∑ k ∈ Finset.Icc 1 r, Real.log (1 + 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ))))) ≤
        (K : ℝ) + (r : ℝ) * (1 / (2 * (N : ℝ))) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 r) (fun k ↦ k ≤ K)
      (fun k ↦ Real.log (1 + 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ)))))).symm
    rw [hpart]
    have hlow :
        (∑ k ∈ (Finset.Icc 1 r).filter (fun k ↦ k ≤ K),
          Real.log (1 + 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ))))) ≤ (K : ℝ) := by
      have hsub : (Finset.Icc 1 r).filter (fun k ↦ k ≤ K) ⊆ Finset.Icc 1 K := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨hk.1.1, hk.2⟩
      calc
        (∑ k ∈ (Finset.Icc 1 r).filter (fun k ↦ k ≤ K),
            Real.log (1 + 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ)))))
          ≤ ∑ k ∈ Finset.Icc 1 K, Real.log (1 + 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
              schurLikeFixedTerm_nonneg m k
        _ ≤ ∑ _k ∈ Finset.Icc 1 K, (1 : ℝ) := by
            apply Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hpow : 1 ≤ (k : ℝ) ^ (1 / (m : ℝ)) :=
              Real.one_le_rpow (Nat.one_le_cast.mpr hk1)
                (div_nonneg zero_le_one (Nat.cast_nonneg m))
            have hdiv : 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ))) ≤ 1 := by
              rw [div_le_iff₀ (by linarith)]
              linarith
            exact (schurLikeFixedTerm_le_inv_two_rpow m k).trans hdiv
        _ = (K : ℝ) := by simp
    have hhigh :
        (∑ k ∈ (Finset.Icc 1 r).filter (fun k ↦ ¬ k ≤ K),
          Real.log (1 + 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ))))) ≤
            (r : ℝ) * (1 / (2 * (N : ℝ))) := by
      calc
        (∑ k ∈ (Finset.Icc 1 r).filter (fun k ↦ ¬ k ≤ K),
            Real.log (1 + 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ)))))
          ≤ ∑ _k ∈ (Finset.Icc 1 r).filter (fun k ↦ ¬ k ≤ K), (1 / (2 * (N : ℝ))) := by
            apply Finset.sum_le_sum fun k hk ↦ ?_
            have hkK : K ≤ k := Nat.le_of_lt (not_le.mp (Finset.mem_filter.mp hk).2)
            have hNm : (N : ℝ) ≤ (k : ℝ) ^ (1 / (m : ℝ)) := by
              calc
                (N : ℝ) = (N : ℝ) ^ ((m : ℝ) * (1 / (m : ℝ))) := by
                  rw [mul_one_div_cancel hm0.ne', Real.rpow_one]
                _ = ((N : ℝ) ^ m) ^ (1 / (m : ℝ)) := by
                  rw [Real.rpow_mul hNpos.le, Real.rpow_natCast]
                _ = (K : ℝ) ^ (1 / (m : ℝ)) := by simp [K]
                _ ≤ (k : ℝ) ^ (1 / (m : ℝ)) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg K) (Nat.cast_le.mpr hkK)
                    (div_nonneg zero_le_one hm0.le)
            exact (schurLikeFixedTerm_le_inv_two_rpow m k).trans
              (one_div_le_one_div_of_le (by positivity) (by linarith))
        _ ≤ ∑ _k ∈ Finset.Icc 1 r, (1 / (2 * (N : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity
        _ = (r : ℝ) * (1 / (2 * (N : ℝ))) := by simp
    exact _root_.add_le_add hlow hhigh
  have hK_le : (K : ℝ) ≤ (c * Real.log 2 / 2) * (r : ℝ) := by
    have hrR : (2 * (K : ℝ)) / (c * Real.log 2) ≤ (r : ℝ) :=
      hR.trans (Nat.cast_le.mpr hr)
    rw [div_le_iff₀ (by positivity)] at hrR
    linarith
  have hN_le : 1 / (2 * (N : ℝ)) ≤ c * Real.log 2 / 2 := by
    have hN' : 1 < (N : ℝ) * (c * Real.log 2) := (div_lt_iff₀ (by positivity)).mp hN
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hsum_le :
      (∑ k ∈ Finset.Icc 1 r, Real.log (1 + 1 / (2 * (k : ℝ) ^ (1 / (m : ℝ))))) ≤
        (c * Real.log 2) * (r : ℝ) := by
    have hr_mul : (r : ℝ) * (1 / (2 * (N : ℝ))) ≤ (r : ℝ) * (c * Real.log 2 / 2) :=
      mul_le_mul_of_nonneg_left hN_le (Nat.cast_nonneg r)
    linarith
  have herr_le : schurLikeFixedError m r ≤ c * (r : ℝ) := by
    rw [schurLikeFixedError, div_le_iff₀ hlog2]
    linarith
  rw [Real.norm_of_nonneg herr_nn, Real.norm_of_nonneg (Nat.cast_nonneg r)]
  exact herr_le

/-- Additive exponent error in `3^r (r!)^(1 / m r) = 3^(r + o(r))` in the logarithmic regime. -/
noncomputable def schurLikeLogError (m : ℕ → ℕ) (r : ℕ) : ℝ :=
  Real.log (r.factorial : ℝ) / ((m r : ℝ) * Real.log 3)

/-- Unfolding identity for `Nat.schurLikeLogError`. -/
theorem schurLikeLogError_def (m : ℕ → ℕ) (r : ℕ) :
    schurLikeLogError m r = Real.log (r.factorial : ℝ) / ((m r : ℝ) * Real.log 3) :=
  rfl

/-- Exact representation `3^r (r!)^(1 / m r) = 3^(r + schurLikeLogError m r)`. -/
theorem three_pow_mul_factorial_rpow_eq_three_rpow_add (m : ℕ → ℕ) (r : ℕ) :
    (3 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m r : ℝ)) =
      (3 : ℝ) ^ ((r : ℝ) + schurLikeLogError m r) := by
  have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hfac_pos : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast]
  congr 1
  rw [Real.rpow_def_of_pos hfac_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    schurLikeLogError]
  congr 1
  calc
    Real.log (r.factorial : ℝ) * (1 / (m r : ℝ))
      = Real.log (r.factorial : ℝ) * (m r : ℝ)⁻¹ * (Real.log 3 * (Real.log 3)⁻¹) := by
          rw [mul_inv_cancel₀ hlog3, mul_one, one_div]
    _ = Real.log 3 * (Real.log (r.factorial : ℝ) / ((m r : ℝ) * Real.log 3)) := by
          rw [div_eq_mul_inv, mul_inv]
          ring

/-- Whenever `m r / log r → ∞` as `r → ∞`,
`Nat.schurLikeLogError m =o[Filter.atTop] (fun r ↦ (r : ℝ))`. -/
theorem isLittleO_schurLikeLogError {m : ℕ → ℕ}
    (hlim : Filter.Tendsto (fun r : ℕ ↦ (m r : ℝ) / Real.log (r : ℝ))
      Filter.atTop Filter.atTop) :
    (schurLikeLogError m) =o[Filter.atTop] (fun r : ℕ ↦ (r : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  set M : ℝ := 1 / (c * Real.log 3)
  have hM : 0 < M := by positivity
  filter_upwards [Filter.eventually_ge_atTop 2,
    hlim.eventually (Filter.eventually_ge_atTop M)] with r hr2 hrM
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr2
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos hr1
  have hm_lb : M * Real.log (r : ℝ) ≤ (m r : ℝ) := (le_div_iff₀ hlogr).mp hrM
  have hmr_pos : 0 < (m r : ℝ) := lt_of_lt_of_le (mul_pos hM hlogr) hm_lb
  have hfac_one : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hlog_nn : 0 ≤ Real.log (r.factorial : ℝ) := Real.log_nonneg hfac_one
  have herr_nn : 0 ≤ schurLikeLogError m r := by
    rw [schurLikeLogError]
    positivity
  have hlog_fac : Real.log (r.factorial : ℝ) ≤ (r : ℝ) * Real.log (r : ℝ) := by
    have hpow : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by
      exact_mod_cast Nat.factorial_le_pow r
    calc
      Real.log (r.factorial : ℝ)
        ≤ Real.log ((r : ℝ) ^ r) := Real.log_le_log (by positivity) hpow
      _ = (r : ℝ) * Real.log (r : ℝ) := Real.log_pow (r : ℝ) r
  have herr_le : schurLikeLogError m r ≤ c * (r : ℝ) := by
    rw [schurLikeLogError]
    calc
      Real.log (r.factorial : ℝ) / ((m r : ℝ) * Real.log 3)
        ≤ ((r : ℝ) * Real.log (r : ℝ)) / ((m r : ℝ) * Real.log 3) :=
          div_le_div_of_nonneg_right hlog_fac (by positivity)
      _ ≤ ((r : ℝ) * Real.log (r : ℝ)) / ((M * Real.log (r : ℝ)) * Real.log 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hm_lb hlog3.le)
      _ = c * (r : ℝ) := by
          have hlogr_ne : Real.log (r : ℝ) ≠ 0 := hlogr.ne'
          have hlog3_ne : Real.log 3 ≠ 0 := hlog3.ne'
          have hc_ne : c ≠ 0 := hc.ne'
          dsimp [M]
          field_simp
  rw [Real.norm_of_nonneg herr_nn, Real.norm_of_nonneg (Nat.cast_nonneg r)]
  exact herr_le

end Papers.arxiv_2608_03661
