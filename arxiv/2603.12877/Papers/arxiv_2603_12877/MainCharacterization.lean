module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Niels Langeveld, "Coincidence
   of invariant measure for the alternate base transformations", arXiv:2603.12877,
   https://arxiv.org/abs/2603.12877v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12877.RationalBase
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Characterization of Coincidence of Alternate-Base Invariant Measures

Complete characterization of coincidence $\mu_{(\beta, n)} = \mu_{(\beta', m)}$ for non-integer
real bases $\beta, \beta' > 1$ and integers $n, m \ge 2$: exclusion for irrational bases at equal
and unequal integers, the sharp repaired main equivalence (incorporating the diagonal
$(\beta, n) = (\beta', m)$), and universal non-coincidence when $\gcd(m, n) = 1$.

## Main declarations

- `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_ne_of_irrational_same_nat` (Theorem 3.3).
- `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_ne_of_irrational` (Theorem 3.4).
- `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_ne_of_irrational_nat_ne` (Remark 3.5).
- `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_eq_iff_of_not_nat`
  (sharp repaired Theorems 1.2 and 3.6).
- `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_ne_of_coprime` (Theorem 3.7).

## Source correspondence

- `coincidence_of_invariant_measures.tex` (`arXiv:2603.12877v1`):
  - Section 1, Theorem 1.2 and Section 3, Theorem 3.6:
    `pairAlternateBaseMeasure_eq_iff_of_not_nat`.
  - Section 3, Theorem 3.3:
    `pairAlternateBaseMeasure_ne_of_irrational_same_nat`.
  - Section 3, Theorem 3.4: `pairAlternateBaseMeasure_ne_of_irrational`.
  - Section 3, Remark 3.5:
    `pairAlternateBaseMeasure_ne_of_irrational_nat_ne`.
  - Section 3, Theorem 3.7: `pairAlternateBaseMeasure_ne_of_coprime`.

## Formalization notes

- Theorems 1.2 and 3.6 in `arXiv:2603.12877v1` omit the diagonal case $(\beta, n) = (\beta', m)$
  when $\beta$ is non-rational or $\beta = p/q$ with $q \nmid n$;
  `pairAlternateBaseMeasure_eq_iff_of_not_nat` includes `(β = β' ∧ n = m)`.
-/

@[expose] public section

namespace Papers.arxiv_2603_12877

open Dynamics Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-! ### Quadratic-Step Exclusion for Irrational Bases -/

private lemma upperBetaOrbit_quadratic_alt {α : ℝ} (hα : 1 < α) {p q : ℕ}
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hquad : α ^ 2 = (p : ℝ) * α + (q : ℝ)) :
    (∀ k : ℕ, upperBetaOrbit α (2 * k) = 1 ∧ upperBetaOrbit α (2 * k + 1) = α - (p : ℝ)) ∧
      (∀ k : ℕ, upperBetaOrbit (α + 1) (k + 1) = α - (p : ℝ)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hp_lt_α : (p : ℝ) < α := by
    have h1 : (p : ℝ) * α < α ^ 2 := by linarith
    nlinarith
  have hα_lt_p1 : α < (p : ℝ) + 1 := by
    by_contra hge; push Not at hge
    have h1 : ((p : ℝ) + 1) ^ 2 ≤ α ^ 2 := by nlinarith
    have hq_le_p : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
    nlinarith
  have hceil_α : Nat.ceil α = p + 1 :=
    le_antisymm (Nat.ceil_le.mpr (by push_cast; exact hα_lt_p1.le))
      (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr hp_lt_α))
  have hb1_α : upperBetaOrbit α 1 = α - (p : ℝ) := by
    rw [upperBetaOrbit_one, hceil_α, Nat.add_sub_cancel]
  have hprod_α : α * (α - (p : ℝ)) = (q : ℝ) := by linarith
  have hb2_α : upperBetaOrbit α 2 = 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, upperBetaOrbit_succ, hb1_α, upperBetaMap_apply, hprod_α,
      Nat.ceil_natCast, Nat.cast_sub hq1, Nat.cast_one]
    ring
  have horb_α : ∀ k : ℕ,
      upperBetaOrbit α (2 * k) = 1 ∧ upperBetaOrbit α (2 * k + 1) = α - (p : ℝ) := by
    intro k; induction k with
    | zero => exact ⟨upperBetaOrbit_zero α, hb1_α⟩
    | succ k ih =>
      have h2k2 : upperBetaOrbit α (2 * (k + 1)) = 1 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, upperBetaOrbit_succ, ih.2,
          upperBetaMap_apply, hprod_α, Nat.ceil_natCast, Nat.cast_sub hq1, Nat.cast_one]
        ring
      refine ⟨h2k2, ?_⟩
      rw [show 2 * (k + 1) + 1 = 2 * (k + 1) + 1 from rfl, upperBetaOrbit_succ, h2k2]
      simpa [upperBetaOrbit_one] using hb1_α
  have hceil_α1 : Nat.ceil (α + 1) = p + 2 :=
    le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith))
      (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr (by push_cast; linarith)))
  have hb1_α1 : upperBetaOrbit (α + 1) 1 = α - (p : ℝ) := by
    rw [upperBetaOrbit_one, hceil_α1, show p + 2 - 1 = p + 1 by omega]
    push_cast; ring
  have hprod_α1 : (α + 1) * (α - (p : ℝ)) = (q : ℝ) + (α - (p : ℝ)) := by linarith
  have hceil_prod : Nat.ceil ((α + 1) * (α - (p : ℝ))) = q + 1 := by
    rw [hprod_α1]
    refine le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith))
      (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr (by linarith)))
  have hb2_α1 : upperBetaOrbit (α + 1) 2 = α - (p : ℝ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, upperBetaOrbit_succ, hb1_α1, upperBetaMap_apply,
      hceil_prod, Nat.add_sub_cancel, hprod_α1]
    ring
  have horb_α1 : ∀ k : ℕ, upperBetaOrbit (α + 1) (k + 1) = α - (p : ℝ) := by
    intro k; induction k with
    | zero => exact hb1_α1
    | succ k ih =>
      have hstep_α1 : upperBetaMap (α + 1) (α - (p : ℝ)) = α - (p : ℝ) := by
        have h2 : upperBetaMap (α + 1) (upperBetaOrbit (α + 1) 1) = α - (p : ℝ) := hb2_α1
        rwa [hb1_α1] at h2
      rw [upperBetaOrbit_succ, ih, hstep_α1]
  exact ⟨horb_α, horb_α1⟩

private lemma irrational_quadratic_step_ne_betaCompMeasure {β β' : ℝ} (hβ : 1 < β) (hβ' : 1 < β')
    (hirr : Irrational β) {n m p q : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hq1 : 1 ≤ q) (hqp : q ≤ p)
    (hquad : ((n : ℝ) * β) ^ 2 = (p : ℝ) * ((n : ℝ) * β) + (q : ℝ))
    (hstep : (m : ℝ) * β' = (n : ℝ) * β + 1) :
    betaCompMeasure β (n : ℝ) ≠ betaCompMeasure β' (m : ℝ) := by
  intro hcomp_eq
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ'0 : 0 < β' := zero_lt_one.trans hβ'
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast hm
  let α : ℝ := (n : ℝ) * β
  let α' : ℝ := (m : ℝ) * β'
  have hα_gt1 : 1 < α := one_lt_mul_of_lt_of_le hn_gt1 hβ.le
  have hα'_eq : α' = α + 1 := hstep
  have hα'_gt1 : 1 < α' := by linarith
  rw [betaCompMeasure_natCast_right hn hβ, betaCompMeasure_natCast_right hm hβ',
    map_betaMap_parryMeasure_eq_withDensity hβ hα_gt1,
    map_betaMap_parryMeasure_eq_withDensity hβ' hα'_gt1] at hcomp_eq
  have hdens : EqOn (pushParryDensity β α) (pushParryDensity β' α') (Ico (0 : ℝ) 1) :=
    eqOn_Ico_of_withDensity_eq_of_tendsto_nhdsGT
      (fun x _ ↦ pushParryDensity_nonneg hβ hα_gt1 x)
      (fun x _ ↦ pushParryDensity_nonneg hβ' hα'_gt1 x)
      (integrableOn_pushParryDensity_Ico hβ hα_gt1)
      (integrableOn_pushParryDensity_Ico hβ' hα'_gt1)
      (fun x _ ↦ tendsto_pushParryDensity_nhdsGT hβ hα_gt1 x)
      (fun x _ ↦ tendsto_pushParryDensity_nhdsGT hβ' hα'_gt1 x) hcomp_eq
  obtain ⟨horb_α, horb_α1⟩ := upperBetaOrbit_quadratic_alt hα_gt1 hq1 hqp hquad
  have horb_α' : ∀ k : ℕ, upperBetaOrbit α' (k + 1) = α - (p : ℝ) := fun k ↦ by
    rw [hα'_eq]; exact horb_α1 k
  -- `β'` is irrational, so `x₀ = upperBetaMap β' 1 ∈ (0, 1)`.
  have hirr_α : Irrational α := hirr.natCast_mul (by omega)
  have hirr_α' : Irrational α' := by rw [hα'_eq]; simpa using hirr_α.add_natCast 1
  have hirr_β' : Irrational β' := by
    have hdiv : α' / (m : ℝ) = β' := by dsimp only [α']; field_simp [hm_pos.ne']
    rw [← hdiv]; exact hirr_α'.div_natCast (by omega)
  let x₀ : ℝ := upperBetaMap β' 1
  have hx₀_mem : x₀ ∈ Ioo (0 : ℝ) 1 := by
    have hm1 := upperBetaMap_mem_Ioc hβ'0 zero_lt_one
    refine ⟨hm1.1, lt_of_le_of_ne hm1.2 fun h1 ↦ ?_⟩
    dsimp only [x₀] at h1
    rw [upperBetaMap_apply, mul_one] at h1
    have hc_pos : 1 ≤ Nat.ceil β' := Nat.ceil_pos.mpr hβ'0
    have hsub : ((Nat.ceil β' - 1 : ℕ) : ℝ) = (Nat.ceil β' : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    have hnat : β' = (Nat.ceil β' : ℕ) := by linarith
    exact hirr_β'.ne_nat (Nat.ceil β') hnat
  -- Any point `y ∈ (0, x₀)` has `pushParryDensity β' α' y > pushParryDensity β' α' x₀`.
  have hjump_β' : ∀ y ∈ Ioo (0 : ℝ) x₀,
      pushParryDensity β' α' x₀ < pushParryDensity β' α' y := by
    intro y hy
    rw [pushParryDensity_def, pushParryDensity_def]
    refine mul_lt_mul_of_pos_left ?_
      (inv_pos.mpr (mul_pos hβ'0 (parryNormConst_pos_of_one_lt hα'_gt1)))
    have hs_y := summable_pushParryDensity_term hβ' hα'_gt1 y
    have hs_x := summable_pushParryDensity_term hβ' hα'_gt1 x₀
    rw [hs_y.tsum_eq_zero_add, hs_x.tsum_eq_zero_add]
    have h0_lt :
        (1 / α') ^ 0 * (((Nat.ceil (β' * upperBetaOrbit α' 0) - 1 : ℕ) : ℝ) +
          if x₀ < upperBetaMap β' (upperBetaOrbit α' 0) then 1 else 0) <
        (1 / α') ^ 0 * (((Nat.ceil (β' * upperBetaOrbit α' 0) - 1 : ℕ) : ℝ) +
          if y < upperBetaMap β' (upperBetaOrbit α' 0) then 1 else 0) := by
      rw [upperBetaOrbit_zero]
      simp only [pow_zero, one_mul, show upperBetaMap β' 1 = x₀ from rfl,
        lt_irrefl, ↓reduceIte, add_zero, hy.2]
      linarith
    have htail_le :
        (∑' k : ℕ, (1 / α') ^ (k + 1) *
          (((Nat.ceil (β' * upperBetaOrbit α' (k + 1)) - 1 : ℕ) : ℝ) +
            if x₀ < upperBetaMap β' (upperBetaOrbit α' (k + 1)) then 1 else 0)) ≤
        (∑' k : ℕ, (1 / α') ^ (k + 1) *
          (((Nat.ceil (β' * upperBetaOrbit α' (k + 1)) - 1 : ℕ) : ℝ) +
            if y < upperBetaMap β' (upperBetaOrbit α' (k + 1)) then 1 else 0)) := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) (hs_x.comp_injective (add_left_injective 1))
        (hs_y.comp_injective (add_left_injective 1))
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
      split_ifs with hx hy'
      · exact le_rfl
      · exact absurd (hy.2.trans hx) hy'
      · norm_num
      · exact le_rfl
    linarith
  -- Conversely, if `x₀` differs from both `upperBetaMap β 1` and `upperBetaMap β (α - p)`,
  -- then `pushParryDensity β α` is constant on `(x₀ - δ, x₀]` for small `δ > 0`.
  have hx₀_hit : x₀ = upperBetaMap β 1 ∨ x₀ = upperBetaMap β (α - (p : ℝ)) := by
    by_contra hneither; push Not at hneither
    let z₁ : ℝ := upperBetaMap β 1
    let z₂ : ℝ := upperBetaMap β (α - (p : ℝ))
    let d₁ : ℝ := if x₀ < z₁ then x₀ else x₀ - z₁
    let d₂ : ℝ := if x₀ < z₂ then x₀ else x₀ - z₂
    have hd₁ : 0 < d₁ := by
      dsimp only [d₁]
      split_ifs with h
      · exact hx₀_mem.1
      · exact sub_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hneither.1.symm)
    have hd₂ : 0 < d₂ := by
      dsimp only [d₂]
      split_ifs with h
      · exact hx₀_mem.1
      · exact sub_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hneither.2.symm)
    let y : ℝ := x₀ - min d₁ d₂ / 2
    have hy_mem : y ∈ Ioo (0 : ℝ) x₀ := by
      have hmin_pos : 0 < min d₁ d₂ := lt_min hd₁ hd₂
      have hmin_le : min d₁ d₂ ≤ x₀ := by
        refine (min_le_left d₁ d₂).trans ?_
        dsimp only [d₁]
        split_ifs
        · exact le_rfl
        · linarith [(upperBetaMap_mem_Ioc hβ0 zero_lt_one).1]
      exact ⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩
    have hy_Ico : y ∈ Ico (0 : ℝ) 1 := ⟨hy_mem.1.le, hy_mem.2.trans hx₀_mem.2⟩
    have hx₀_Ico : x₀ ∈ Ico (0 : ℝ) 1 := ⟨hx₀_mem.1.le, hx₀_mem.2⟩
    have hconst_α : pushParryDensity β α y = pushParryDensity β α x₀ := by
      rw [pushParryDensity_def, pushParryDensity_def]
      congr 1; refine tsum_congr fun k ↦ ?_; congr 1; congr 1
      have horb_case : upperBetaOrbit α k = 1 ∨ upperBetaOrbit α k = α - (p : ℝ) := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [← two_mul]; exact Or.inl (horb_α j).1
        · exact Or.inr (horb_α j).2
      have hmin_pos : 0 < min d₁ d₂ := lt_min hd₁ hd₂
      rcases horb_case with h1 | h2
      · rw [h1]
        change (if y < z₁ then 1 else 0) = if x₀ < z₁ then 1 else 0
        by_cases hlt : x₀ < z₁
        · have hy_lt : y < z₁ := hy_mem.2.trans hlt
          simp [hlt, hy_lt]
        · have hgt : z₁ < x₀ := lt_of_le_of_ne (not_lt.mp hlt) hneither.1.symm
          have hd1_eq : d₁ = x₀ - z₁ := by dsimp only [d₁]; simp [hlt]
          have hle_y : z₁ ≤ y := by
            dsimp only [y]; have := min_le_left d₁ d₂; linarith
          simp [not_lt.mpr hgt.le, not_lt.mpr hle_y]
      · rw [h2]
        change (if y < z₂ then 1 else 0) = if x₀ < z₂ then 1 else 0
        by_cases hlt : x₀ < z₂
        · have hy_lt : y < z₂ := hy_mem.2.trans hlt
          simp [hlt, hy_lt]
        · have hgt : z₂ < x₀ := lt_of_le_of_ne (not_lt.mp hlt) hneither.2.symm
          have hd2_eq : d₂ = x₀ - z₂ := by dsimp only [d₂]; simp [hlt]
          have hle_y : z₂ ≤ y := by
            dsimp only [y]; have := min_le_right d₁ d₂; linarith
          simp [not_lt.mpr hgt.le, not_lt.mpr hle_y]
    have h_eq_y := hdens hy_Ico
    have h_eq_x₀ := hdens hx₀_Ico
    linarith [hjump_β' y hy_mem]
  -- Rule out both `x₀ = upperBetaMap β 1` and `x₀ = upperBetaMap β (α - p)` via irrationality.
  have hx₀_form : x₀ = ((n : ℝ) / (m : ℝ)) * β + (1 / (m : ℝ) - ((Nat.ceil β' - 1 : ℕ) : ℝ)) := by
    dsimp only [x₀]; rw [upperBetaMap_apply, mul_one]
    have hβ'_eq : β' = ((n : ℝ) / (m : ℝ)) * β + 1 / (m : ℝ) := by
      have := congr_arg (· / (m : ℝ)) hstep
      field_simp [hm_pos.ne'] at this ⊢; linarith
    rw [hβ'_eq]; ring
  rcases hx₀_hit with h_hit1 | h_hit2
  · rw [upperBetaMap_apply, mul_one] at h_hit1
    have hlin : (((n : ℚ) / (m : ℚ) - 1 : ℚ) : ℝ) * β =
        (((Nat.ceil β' - 1 : ℕ) : ℝ) - ((Nat.ceil β - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
      push_cast; linarith
    have hcoeff0 : ((n : ℚ) / (m : ℚ) - 1 : ℚ) = 0 := by
      by_contra hne0
      let r_rhs : ℚ := ((Nat.ceil β' - 1 : ℕ) : ℚ) - ((Nat.ceil β - 1 : ℕ) : ℚ) - 1 / (m : ℚ)
      have hne0_real : ((n : ℝ) / (m : ℝ) - 1) ≠ 0 := by
        intro h; apply hne0
        have hq0 : (((n : ℚ) / (m : ℚ) - 1 : ℚ) : ℝ) = 0 := by push_cast; exact h
        exact Rat.cast_eq_zero.mp hq0
      have hlin_real : ((n : ℝ) / (m : ℝ) - 1) * β = (r_rhs : ℝ) := by
        dsimp only [r_rhs]; push_cast at hlin ⊢; exact hlin
      have hβ_rat : (r_rhs / ((n : ℚ) / (m : ℚ) - 1) : ℚ) = β := by
        push_cast; rw [div_eq_iff hne0_real, mul_comm]; exact hlin_real.symm
      exact hirr.ne_rat _ hβ_rat.symm
    have hnm : n = m := by
      have h1 : (n : ℚ) / (m : ℚ) = 1 := sub_eq_zero.mp hcoeff0
      have h2 : (n : ℚ) = (m : ℚ) := (div_eq_one_iff_eq (by exact_mod_cast hm_pos.ne')).mp h1
      exact_mod_cast h2
    subst hnm
    rw [div_self hn_pos.ne', one_mul] at hx₀_form
    have h1n : 1 / (n : ℝ) = ((Nat.ceil β' - 1 : ℕ) : ℝ) - ((Nat.ceil β - 1 : ℕ) : ℝ) := by
      linarith
    have h1n_lt : 1 / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]; exact_mod_cast (by omega : 1 < n)
    have h1n_pos : 0 < 1 / (n : ℝ) := by positivity
    let c' : ℤ := ((Nat.ceil β' - 1 : ℕ) : ℤ)
    let c : ℤ := ((Nat.ceil β - 1 : ℕ) : ℤ)
    have hint_eq : ((c' - c : ℤ) : ℝ) = 1 / (n : ℝ) := by
      dsimp only [c', c]; push_cast; linarith
    have hint_pos : (0 : ℤ) < c' - c := by exact_mod_cast (hint_eq.symm ▸ h1n_pos)
    have hint_lt1 : c' - c < 1 := by exact_mod_cast (hint_eq.symm ▸ h1n_lt)
    omega
  · -- `upperBetaMap β (α - p)` is rational since `β * (α - p) = q / n`, while `x₀` is irrational.
    have hβ_prod : β * (α - (p : ℝ)) = (q : ℝ) / (n : ℝ) := by
      have h1 : (n : ℝ) * (β * (α - (p : ℝ))) = (q : ℝ) := by
        dsimp only [α] at hquad ⊢; linarith
      rw [eq_div_iff hn_pos.ne', mul_comm]; exact h1
    have hrhs_rat : ∃ r : ℚ, (r : ℝ) = upperBetaMap β (α - (p : ℝ)) := by
      rw [upperBetaMap_apply, hβ_prod]
      refine ⟨(q : ℚ) / (n : ℚ) - ((Nat.ceil ((q : ℝ) / (n : ℝ)) - 1 : ℕ) : ℚ), ?_⟩
      push_cast; ring
    obtain ⟨r, hr⟩ := hrhs_rat
    have hirr_x₀ : Irrational x₀ := by
      rw [hx₀_form]
      have hcoeff_ne : ((n : ℚ) / (m : ℚ) : ℚ) ≠ 0 :=
        div_ne_zero (by exact_mod_cast hn_pos.ne') (by exact_mod_cast hm_pos.ne')
      have hmul_irr : Irrational ((((n : ℚ) / (m : ℚ) : ℚ) : ℝ) * β) :=
        hirr.ratCast_mul hcoeff_ne
      let c_rat : ℚ := 1 / (m : ℚ) - ((Nat.ceil β' - 1 : ℕ) : ℚ)
      have hadd_irr : Irrational ((((n : ℚ) / (m : ℚ) : ℚ) : ℝ) * β + (c_rat : ℝ)) :=
        hmul_irr.add_ratCast c_rat
      convert hadd_irr using 1
      dsimp only [c_rat]; push_cast; ring
    exact hirr_x₀.ne_rat r (h_hit2.trans hr.symm)

/-! ### Main Theorems (Theorems 1.2, 3.3, 3.4, 3.5, 3.6 and Remark 3.4) -/

/-- **Theorem 3.3**:
let $\beta > 1$ be irrational and $n \ge 2$ an integer. Then for any $\beta' > 1$ with
$\beta \ne \beta'$, $\mu_{(\beta, n)} \ne \mu_{(\beta', n)}$. -/
theorem pairAlternateBaseMeasure_ne_of_irrational_same_nat {β β' : ℝ} (hβ : 1 < β) (hβ' : 1 < β')
    (hirr : Irrational β) (hne : β ≠ β') {n : ℕ} (hn : 2 ≤ n) :
    pairAlternateBaseMeasure β (n : ℝ) ≠ pairAlternateBaseMeasure β' (n : ℝ) := by
  intro heq
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  rw [pairAlternateBaseMeasure_eq_iff hβ hn_gt1 hβ' hn_gt1,
    betaCompMeasure_natCast_left hn hβ, betaCompMeasure_natCast_left hn hβ'] at heq
  obtain ⟨hleft, hright⟩ := heq
  have hnβ_gt1 : 1 < (n : ℝ) * β := one_lt_mul_of_lt_of_le hn_gt1 hβ.le
  have hnβ'_gt1 : 1 < (n : ℝ) * β' := one_lt_mul_of_lt_of_le hn_gt1 hβ'.le
  have hirr_nβ : Irrational ((n : ℝ) * β) := hirr.natCast_mul (by omega)
  have hne_nβ : (n : ℝ) * β ≠ (n : ℝ) * β' := fun h ↦ hne (mul_left_cancel₀ hn_pos.ne' h)
  have hnot_nat_nβ : ∀ k : ℕ, (n : ℝ) * β ≠ (k : ℝ) := fun k ↦ hirr_nβ.ne_nat k
  have hnot_nat_nβ' : ∀ k : ℕ, (n : ℝ) * β' ≠ (k : ℝ) := fun k hk_eq ↦ by
    have hk2 : 2 ≤ k := by
      by_contra hk_lt
      have hk_le1 : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
      linarith [hnβ'_gt1]
    rw [hk_eq, parryMeasure_natCast hk2,
      parryMeasure_eq_volume_restrict_iff hnβ_gt1] at hleft
    obtain ⟨m, _, hm_eq⟩ := hleft
    exact hirr_nβ.ne_nat m hm_eq
  have hirr_β' : Irrational β' := by
    by_contra hrat
    rw [Irrational, not_not] at hrat
    obtain ⟨r, rfl⟩ := hrat
    have hr_gt1 : 1 < (((n : ℚ) * r : ℚ) : ℝ) := by push_cast; exact hnβ'_gt1
    exact parryMeasure_ne_of_rat_of_ne hr_gt1 hnβ_gt1
      (fun k h ↦ hnot_nat_nβ' k (by push_cast at h ⊢; exact h))
      (by push_cast; exact hne_nβ.symm) (by push_cast; exact hleft.symm)
  rcases (parryMeasure_eq_iff_of_ne hnβ_gt1 hnβ'_gt1 hne_nβ hnot_nat_nβ hnot_nat_nβ').mp hleft with
    ⟨hstep, p, q, hq1, hqp, hquad⟩ | ⟨hstep, p, q, hq1, hqp, hquad⟩
  · exact irrational_quadratic_step_ne_betaCompMeasure hβ hβ' hirr hn hn hq1 hqp hquad hstep hright
  · exact irrational_quadratic_step_ne_betaCompMeasure hβ' hβ hirr_β' hn hn hq1 hqp hquad hstep
      hright.symm

/-- **Theorem 3.4**:
let $\beta > 1$ be irrational and $n, m \ge 2$ integers. Then for any irrational $\beta' > 1$
with $\beta' \ne \beta$, $\mu_{(\beta, n)} \ne \mu_{(\beta', m)}$. -/
theorem pairAlternateBaseMeasure_ne_of_irrational {β β' : ℝ} (hβ : 1 < β) (hβ' : 1 < β')
    (hirr : Irrational β) (hirr' : Irrational β') (hne : β' ≠ β) {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    pairAlternateBaseMeasure β (n : ℝ) ≠ pairAlternateBaseMeasure β' (m : ℝ) := by
  by_cases hnm : n = m
  · subst hnm
    exact pairAlternateBaseMeasure_ne_of_irrational_same_nat hβ hβ' hirr hne.symm hn
  · intro heq
    have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast hm
    rw [pairAlternateBaseMeasure_eq_iff hβ hn_gt1 hβ' hm_gt1,
      betaCompMeasure_natCast_left hn hβ, betaCompMeasure_natCast_left hm hβ'] at heq
    obtain ⟨hleft, hright⟩ := heq
    have hnβ_gt1 : 1 < (n : ℝ) * β := one_lt_mul_of_lt_of_le hn_gt1 hβ.le
    have hmβ'_gt1 : 1 < (m : ℝ) * β' := one_lt_mul_of_lt_of_le hm_gt1 hβ'.le
    have hirr_nβ : Irrational ((n : ℝ) * β) := hirr.natCast_mul (by omega)
    have hirr_mβ' : Irrational ((m : ℝ) * β') := hirr'.natCast_mul (by omega)
    have hnot_nat_nβ : ∀ k : ℕ, (n : ℝ) * β ≠ (k : ℝ) := fun k ↦ hirr_nβ.ne_nat k
    have hnot_nat_mβ' : ∀ k : ℕ, (m : ℝ) * β' ≠ (k : ℝ) := fun k ↦ hirr_mβ'.ne_nat k
    by_cases hprod_eq : (n : ℝ) * β = (m : ℝ) * β'
    · -- Equal products `γ = n * β = m * β'` with `n ≠ m` contradict Equal-Product Exclusion.
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hδn : ((n : ℝ) * β) / (n : ℝ) = β := by field_simp [hn_pos.ne']
      have hδm : ((n : ℝ) * β) / (m : ℝ) = β' := by rw [hprod_eq]; field_simp [hm_pos.ne']
      rw [betaCompMeasure_natCast_right hn hβ, betaCompMeasure_natCast_right hm hβ', ← hprod_eq]
        at hright
      exact map_betaMap_parryMeasure_ne_of_nat_ne hnβ_gt1 hnot_nat_nβ hn hm hnm
        (hδn.symm ▸ hβ) (hδm.symm ▸ hβ') (by simpa only [hδn, hδm] using hright)
    · rcases (parryMeasure_eq_iff_of_ne hnβ_gt1 hmβ'_gt1 hprod_eq hnot_nat_nβ hnot_nat_mβ').mp
        hleft with ⟨hstep, p, q, hq1, hqp, hquad⟩ | ⟨hstep, p, q, hq1, hqp, hquad⟩
      · exact irrational_quadratic_step_ne_betaCompMeasure hβ hβ' hirr hn hm hq1 hqp hquad hstep
          hright
      · exact irrational_quadratic_step_ne_betaCompMeasure hβ' hβ hirr' hm hn hq1 hqp hquad hstep
          hright.symm

/-- **Remark 3.5**:
if $m \ne n$ ($m, n \ge 2$) and $\beta > 1$ is irrational, then
$\mu_{(\beta, n)} \ne \mu_{(\beta, m)}$. -/
theorem pairAlternateBaseMeasure_ne_of_irrational_nat_ne {β : ℝ} (hβ : 1 < β)
    (hirr : Irrational β) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hnm : n ≠ m) :
    pairAlternateBaseMeasure β (n : ℝ) ≠ pairAlternateBaseMeasure β (m : ℝ) := by
  intro heq
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast hm
  rw [pairAlternateBaseMeasure_eq_iff hβ hn_gt1 hβ hm_gt1,
    betaCompMeasure_natCast_left hn hβ, betaCompMeasure_natCast_left hm hβ] at heq
  obtain ⟨hleft, _⟩ := heq
  have hnβ_gt1 : 1 < (n : ℝ) * β := one_lt_mul_of_lt_of_le hn_gt1 hβ.le
  have hmβ_gt1 : 1 < (m : ℝ) * β := one_lt_mul_of_lt_of_le hm_gt1 hβ.le
  have hirr_nβ : Irrational ((n : ℝ) * β) := hirr.natCast_mul (by omega)
  have hirr_mβ : Irrational ((m : ℝ) * β) := hirr.natCast_mul (by omega)
  have hprod_ne : (n : ℝ) * β ≠ (m : ℝ) * β := fun h ↦
    hnm (by exact_mod_cast mul_right_cancel₀ (zero_lt_one.trans hβ).ne' h)
  rcases (parryMeasure_eq_iff_of_ne hnβ_gt1 hmβ_gt1 hprod_ne
    (fun k ↦ hirr_nβ.ne_nat k) (fun k ↦ hirr_mβ.ne_nat k)).mp hleft with
    ⟨hstep, _, _, _, _, _⟩ | ⟨hstep, _, _, _, _, _⟩
  · have hdiff : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * β = 1 := by push_cast; linarith
    have hdiff_ne : ((m : ℤ) - (n : ℤ) : ℚ) ≠ 0 := by
      have : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast hnm.symm
      exact_mod_cast sub_ne_zero.mpr this
    have hrat : (1 / ((m : ℤ) - (n : ℤ) : ℚ) : ℚ) = β := by
      push_cast at hdiff ⊢
      rw [div_eq_iff (by exact_mod_cast hdiff_ne), mul_comm]; exact hdiff.symm
    exact hirr.ne_rat _ hrat.symm
  · have hdiff : (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * β = 1 := by push_cast; linarith
    have hdiff_ne : ((n : ℤ) - (m : ℤ) : ℚ) ≠ 0 := by
      have : (n : ℤ) ≠ (m : ℤ) := by exact_mod_cast hnm
      exact_mod_cast sub_ne_zero.mpr this
    have hrat : (1 / ((n : ℤ) - (m : ℤ) : ℚ) : ℚ) = β := by
      push_cast at hdiff ⊢
      rw [div_eq_iff (by exact_mod_cast hdiff_ne), mul_comm]; exact hdiff.symm
    exact hirr.ne_rat _ hrat.symm

/-- **Sharp Repaired Main Theorem (Theorems 1.2 `\label{th:maintheorem}` and 3.6)**:
let $\beta, \beta' > 1$ be real non-integer numbers and $n, m \ge 2$ integers. Then
$\mu_{(\beta, n)} = \mu_{(\beta', m)}$ if and only if either $(\beta, n) = (\beta', m)$ or
$\beta = \beta' = \frac{p}{q}$ with $p > q > 1$ coprime and $n, m \in \{kq : k \ge 1\}$. -/
theorem pairAlternateBaseMeasure_eq_iff_of_not_nat {β β' : ℝ} (hβ : 1 < β) (hβ' : 1 < β')
    (hβ_not_nat : ∀ k : ℕ, β ≠ (k : ℝ)) (hβ'_not_nat : ∀ k : ℕ, β' ≠ (k : ℝ))
    {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    pairAlternateBaseMeasure β (n : ℝ) = pairAlternateBaseMeasure β' (m : ℝ) ↔
      (β = β' ∧ n = m) ∨
        (∃ p q k l : ℕ, 1 < q ∧ q < p ∧ Nat.Coprime p q ∧ 1 ≤ k ∧ 1 ≤ l ∧
          β = (p : ℝ) / (q : ℝ) ∧ β' = (p : ℝ) / (q : ℝ) ∧ n = k * q ∧ m = l * q) := by
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = β
  · -- Rational non-integer `β = p / q`: apply sharp repaired Theorem 3.2.
    obtain ⟨r, rfl⟩ := hrat
    have hr_pos : (0 : ℚ) < r := by exact_mod_cast (zero_lt_one.trans hβ)
    have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr_pos
    let p : ℕ := r.num.natAbs
    let q : ℕ := r.den
    have hcop : Nat.Coprime p q := r.reduced
    have hq_pos : 0 < q := r.den_pos
    have hq_real : (0 : ℝ) < q := by exact_mod_cast hq_pos
    have hr_eq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
      rw [← Rat.num_div_den r, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      congr 1
      have hcast : (p : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
      exact_mod_cast hcast.symm
    have hqp : q < p := by
      have h1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := hr_eq ▸ hβ
      exact_mod_cast (one_lt_div hq_real).mp h1
    have hq_gt1 : 1 < q := by
      by_contra hq1
      have hq_eq1 : q = 1 := by omega
      exact hβ_not_nat p (by rw [hr_eq, hq_eq1]; simp)
    rw [hr_eq, pairAlternateBaseMeasure_rat_eq_iff hq_gt1 hqp hcop hn hm hβ']
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, ⟨k, hk1, rfl⟩, ⟨l, hl1, rfl⟩⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨p, q, k, l, hq_gt1, hqp, hcop, hk1, hl1, rfl, rfl, rfl, rfl⟩
    · rintro (⟨hβ_eq, rfl⟩ | ⟨p', q', k, l, hq'_gt1, hq'p', hcop', hk1, hl1, hpq_eq, rfl, rfl, rfl⟩)
      · exact Or.inl ⟨hβ_eq.symm, rfl⟩
      · have hq'_pos : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
        have hmul_nat : p * q' = p' * q := by
          have h1 : (p : ℝ) * (q' : ℝ) = (p' : ℝ) * (q : ℝ) := by
            have := congr_arg (· * ((q : ℝ) * (q' : ℝ))) hpq_eq
            field_simp [hq_real.ne', hq'_pos.ne'] at this; linarith
          exact_mod_cast h1
        have hp_eq : p = p' := Nat.dvd_antisymm
          (Nat.Coprime.dvd_of_dvd_mul_right hcop ⟨q', hmul_nat.symm⟩)
          (Nat.Coprime.dvd_of_dvd_mul_right hcop' ⟨q, hmul_nat⟩)
        have hq_eq : q = q' := by nlinarith
        subst hp_eq; subst hq_eq
        exact Or.inr ⟨rfl, ⟨k, hk1, rfl⟩, ⟨l, hl1, rfl⟩⟩
  · -- Irrational `β`: apply Theorems 3.3, 3.4, and Remark 3.5.
    have hirr : Irrational β := by
      rw [Irrational]; exact fun ⟨r, hr⟩ ↦ hrat ⟨r, hr⟩
    refine ⟨fun heq ↦ ?_, ?_⟩
    · by_cases hβ_eq : β = β'
      · subst hβ_eq
        by_cases hnm : n = m
        · exact Or.inl ⟨rfl, hnm⟩
        · exact (pairAlternateBaseMeasure_ne_of_irrational_nat_ne hβ hirr hn hm hnm heq).elim
      · by_cases hirr' : Irrational β'
        · exact (pairAlternateBaseMeasure_ne_of_irrational hβ hβ' hirr hirr'
            (Ne.symm hβ_eq) hn hm heq).elim
        · rw [Irrational, not_not] at hirr'
          obtain ⟨r', rfl⟩ := hirr'
          have hr'_pos : (0 : ℚ) < r' := by exact_mod_cast (zero_lt_one.trans hβ')
          have hnum'_pos : (0 : ℤ) < r'.num := Rat.num_pos.mpr hr'_pos
          let p' : ℕ := r'.num.natAbs
          let q' : ℕ := r'.den
          have hcop' : Nat.Coprime p' q' := r'.reduced
          have hq'_pos : 0 < q' := r'.den_pos
          have hq'_real : (0 : ℝ) < q' := by exact_mod_cast hq'_pos
          have hr'_eq : (r' : ℝ) = (p' : ℝ) / (q' : ℝ) := by
            rw [← Rat.num_div_den r', Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
            congr 1
            have hcast : (p' : ℤ) = r'.num := Int.natAbs_of_nonneg hnum'_pos.le
            exact_mod_cast hcast.symm
          have hq'p' : q' < p' := by
            have h1 : (1 : ℝ) < (p' : ℝ) / (q' : ℝ) := hr'_eq ▸ hβ'
            exact_mod_cast (one_lt_div hq'_real).mp h1
          have hq'_gt1 : 1 < q' := by
            by_contra hq'1
            have hq'_eq1 : q' = 1 := by omega
            exact hβ'_not_nat p' (by rw [hr'_eq, hq'_eq1]; simp)
          have hsym := heq.symm
          rw [hr'_eq, pairAlternateBaseMeasure_rat_eq_iff hq'_gt1 hq'p' hcop' hm hn hβ] at hsym
          rcases hsym with ⟨hβ_eq', _⟩ | ⟨hβ_eq', _, _⟩
          · exact (hβ_eq (hβ_eq'.trans hr'_eq.symm)).elim
          · exact (hβ_eq (hβ_eq'.trans hr'_eq.symm)).elim
    · rintro (⟨rfl, rfl⟩ | ⟨p, q, k, l, hq_gt1, hqp, hcop, hk1, hl1, rfl, rfl, rfl, rfl⟩)
      · rfl
      · exact pairAlternateBaseMeasure_rat_eq hq_gt1 hqp hcop hk1 hl1

/-- Explicit refutation of the literal statement of Theorems 1.2 and
3.6 when the diagonal $(\beta, n) = (\beta', m)$ is omitted: $(\beta, n) = (\beta', m) =
(3/2, 3)$ satisfies all hypotheses and equal measures while $3 \notin \{2k : k \ge 1\}$. -/
theorem not_mainTheorem_literal :
    ¬ (∀ (β β' : ℝ) (n m : ℕ), 1 < β → 1 < β' →
      (∀ k : ℕ, β ≠ (k : ℝ)) → (∀ k : ℕ, β' ≠ (k : ℝ)) → 2 ≤ n → 2 ≤ m →
      (pairAlternateBaseMeasure β (n : ℝ) = pairAlternateBaseMeasure β' (m : ℝ) ↔
        ∃ p q k l : ℕ, 1 < q ∧ q < p ∧ Nat.Coprime p q ∧ 1 ≤ k ∧ 1 ≤ l ∧
          β = (p : ℝ) / (q : ℝ) ∧ β' = (p : ℝ) / (q : ℝ) ∧ n = k * q ∧ m = l * q)) := by
  intro h
  have hnot_nat : ∀ k : ℕ, ((3 : ℝ) / 2) ≠ (k : ℝ) := fun k hk ↦ by
    have h1 : (3 : ℤ) = 2 * (k : ℤ) := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * (k : ℝ))
    omega
  have hspec := (h ((3 : ℝ) / 2) ((3 : ℝ) / 2) 3 3 (by norm_num) (by norm_num)
    hnot_nat hnot_nat (by norm_num) (by norm_num)).mp rfl
  rcases hspec with ⟨p, q, k, _, hq, _, hcop, _, _, hpq, _, hn, _⟩
  have hmul : 3 * q = 2 * p := by
    have h1 : (3 : ℝ) * (q : ℝ) = 2 * (p : ℝ) := by
      have := congr_arg (· * (2 * (q : ℝ))) hpq
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      field_simp [hq0] at this; linarith
    exact_mod_cast h1
  have hq_dvd : q ∣ 2 := Nat.Coprime.dvd_of_dvd_mul_right hcop.symm ⟨3, by linarith⟩
  have hq2 : q = 2 := by
    have := Nat.le_of_dvd (by norm_num) hq_dvd
    omega
  subst hq2; omega

/-- **Theorem 3.7**:
let $m \ge 2$ and $n \ge 2$ be relatively prime integers. Then for any two non-integer real
numbers $\beta, \beta' > 1$, $\mu_{(\beta, n)} \ne \mu_{(\beta', m)}$. -/
theorem pairAlternateBaseMeasure_ne_of_coprime {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop_mn : Nat.Coprime m n) {β β' : ℝ} (hβ : 1 < β) (hβ' : 1 < β')
    (hβ_not_nat : ∀ k : ℕ, β ≠ (k : ℝ)) (hβ'_not_nat : ∀ k : ℕ, β' ≠ (k : ℝ)) :
    pairAlternateBaseMeasure β (n : ℝ) ≠ pairAlternateBaseMeasure β' (m : ℝ) := by
  intro heq
  rw [pairAlternateBaseMeasure_eq_iff_of_not_nat hβ hβ' hβ_not_nat hβ'_not_nat hn hm] at heq
  rcases heq with ⟨_, hnm⟩ | ⟨p, q, k, l, hq_gt1, _, _, _, _, _, _, rfl, rfl⟩
  · subst hnm
    have hn1 : n = 1 := (Nat.coprime_self n).mp hcop_mn
    omega
  · have hq_dvd : q ∣ Nat.gcd (l * q) (k * q) := Nat.dvd_gcd ⟨l, mul_comm l q⟩ ⟨k, mul_comm k q⟩
    rw [hcop_mn] at hq_dvd
    have hq1 : q = 1 := Nat.eq_one_of_dvd_one hq_dvd
    omega

end Papers.arxiv_2603_12877
