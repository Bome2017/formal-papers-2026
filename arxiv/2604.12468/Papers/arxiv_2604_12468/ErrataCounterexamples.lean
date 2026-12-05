module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadrita Paul, Anwesh Ray,
   "Multivariable automatic arrays and transcendence", arXiv:2604.12468 (v4),
   https://arxiv.org/abs/2604.12468v4. Original paper copyright (c) 2026 Aadrita Paul, Anwesh Ray
   (retained under license), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   disclaimer of warranties; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensor is implied. See
   Papers/arxiv_2604_12468/README.md. -/

public import PaperLib.Computability.AutomaticSequence.Stammering
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Papers.arxiv_2604_12468.Transcendence

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Non-Vacuity Witnesses and Section 4 Erratum Counterexamples (`arXiv:2604.12468v4`)

This module provides:
1. Joint non-vacuity witnesses for `isRational_or_transcendental_of_stammerExponent_gt` on `r = 2`,
   multiplicatively independent bases `a = ![2, 3]`, both for rational periodic series and for the
   non-eventually-periodic `11`-automatic sequence `AutomaticSequence.highStammerSeq 11` (`w = 10`).
2. `erratum_singleOrthant_tail_ne`: a compiling counterexample on `r = 2`, `a = ![2, 3]` with
   Thue–Morse automatic arrays refuting the cross-term-free single-orthant tail representation in
   `v4.tex` (lines 819–820 and 901–908).

## Main declarations

- `Papers.arxiv_2604_12468.erratum_singleOrthant_tail_ne`
-/

public section

open AutomaticSequence Dynamics Filter Finset NumberField TauCeti

namespace Papers.arxiv_2604_12468
/-! ### Non-vacuity witnesses and Section 4 erratum counterexample -/

section NonVacuityAndErrata

private lemma log_two_and_three_linearIndependent :
    LinearIndependent ℚ (fun i : Fin 2 ↦ Real.log ((![2, 3] i : ℕ) : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Nat.cast_ofNat] at hg
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors ℤ) (Finset.univ.image g)
  have hN_ne : (N : ℤ) ≠ 0 := nonZeroDivisors.ne_zero N.2
  obtain ⟨m₀, hm₀⟩ := hN (g 0) (Finset.mem_image_of_mem g (Finset.mem_univ 0))
  obtain ⟨m₁, hm₁⟩ := hN (g 1) (Finset.mem_image_of_mem g (Finset.mem_univ 1))
  have hlog_int : (m₀ : ℝ) * Real.log 2 + (m₁ : ℝ) * Real.log 3 = 0 := by
    rw [Rat.smul_def, Rat.smul_def] at hg
    have h1 : ((N : ℚ) : ℝ) * ((g 0 : ℝ) * Real.log 2 + (g 1 : ℝ) * Real.log 3) = 0 := by
      rw [hg, mul_zero]
    have hm₀R : ((N : ℚ) : ℝ) * (g 0 : ℝ) = (m₀ : ℝ) := by
      have h := congrArg (algebraMap ℚ ℝ) hm₀
      simpa [Rat.smul_def] using h.symm
    have hm₁R : ((N : ℚ) : ℝ) * (g 1 : ℝ) = (m₁ : ℝ) := by
      have h := congrArg (algebraMap ℚ ℝ) hm₁
      simpa [Rat.smul_def] using h.symm
    linear_combination h1 - Real.log 2 * hm₀R - Real.log 3 * hm₁R
  have hpow_eq : (2 : ℝ) ^ m₀ * (3 : ℝ) ^ m₁ = 1 := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr zero_lt_one)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow,
      Real.log_one, hlog_int]
  have hm₀_zero : m₀ = 0 := by
    by_contra hm₀_ne
    rcases lt_or_gt_of_ne hm₀_ne with hneg | hpos
    · have h2_eq : (3 : ℝ) ^ m₁ = (2 : ℝ) ^ (-m₀) := by
        have h := congrArg (fun x ↦ x * (2 : ℝ) ^ (-m₀)) hpow_eq
        rw [mul_comm ((2 : ℝ) ^ m₀), mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          add_neg_cancel, zpow_zero, mul_one, one_mul] at h
        exact h
      have hm₁_pos : 0 < m₁ := by
        by_contra hm₁_le
        push Not at hm₁_le
        have h3_le1 : (3 : ℝ) ^ m₁ ≤ 1 :=
          (zpow_le_zpow_right₀ (by norm_num) hm₁_le).trans (by simp)
        have h2_gt1 : 1 < (2 : ℝ) ^ (-m₀) :=
          lt_of_lt_of_le (by norm_num : (1 : ℝ) < (2 : ℝ) ^ (1 : ℤ))
            (zpow_le_zpow_right₀ (by norm_num) (by omega : (1 : ℤ) ≤ -m₀))
        linarith
      have h3_eq : (3 : ℕ) ^ m₁.toNat = (2 : ℕ) ^ (-m₀).toNat := by
        have hR : ((3 : ℕ) ^ m₁.toNat : ℝ) = ((2 : ℕ) ^ (-m₀).toNat : ℝ) := by
          push_cast
          rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hm₁_pos.le,
            Int.toNat_of_nonneg (by omega)]
          exact h2_eq
        exact_mod_cast hR
      have hdvd : 3 ∣ 2 ^ (-m₀).toNat := by
        rw [← h3_eq]
        exact dvd_pow_self 3 (by omega)
      have h3_dvd_2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) hdvd
      omega
    · have h3_eq : (2 : ℝ) ^ m₀ = (3 : ℝ) ^ (-m₁) := by
        have h := congrArg (fun x ↦ x * (3 : ℝ) ^ (-m₁)) hpow_eq
        rw [mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
          mul_one, one_mul] at h
        exact h
      have hm₁_neg : m₁ < 0 := by
        by_contra hm₁_ge
        push Not at hm₁_ge
        have h3_le1 : (3 : ℝ) ^ (-m₁) ≤ 1 :=
          (zpow_le_zpow_right₀ (by norm_num) (by omega : -m₁ ≤ 0)).trans (by simp)
        have h2_gt1 : 1 < (2 : ℝ) ^ m₀ :=
          lt_of_lt_of_le (by norm_num : (1 : ℝ) < (2 : ℝ) ^ (1 : ℤ))
            (zpow_le_zpow_right₀ (by norm_num) (by omega : (1 : ℤ) ≤ m₀))
        linarith
      have h2_eq : (2 : ℕ) ^ m₀.toNat = (3 : ℕ) ^ (-m₁).toNat := by
        have hR : ((2 : ℕ) ^ m₀.toNat : ℝ) = ((3 : ℕ) ^ (-m₁).toNat : ℝ) := by
          push_cast
          rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hpos.le,
            Int.toNat_of_nonneg (by omega)]
          exact h3_eq
        exact_mod_cast hR
      have hdvd : 2 ∣ 3 ^ (-m₁).toNat := by
        rw [← h2_eq]
        exact dvd_pow_self 2 (by omega)
      have h2_dvd_3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide) hdvd
      omega
  have hm₁_zero : m₁ = 0 := by
    rw [hm₀_zero, Int.cast_zero, zero_mul, zero_add] at hlog_int
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hlog_int).resolve_right hlog3_pos.ne')
  intro i
  fin_cases i
  · have hN_Q : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN_ne
    rw [hm₀_zero, map_zero, zsmul_eq_mul] at hm₀
    exact (mul_eq_zero.mp hm₀.symm).resolve_left hN_Q
  · have hN_Q : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN_ne
    rw [hm₁_zero, map_zero, zsmul_eq_mul] at hm₁
    exact (mul_eq_zero.mp hm₁.symm).resolve_left hN_Q

/-- Non-vacuity witness (rational branch): on `r = 2`, multiplicatively independent bases
`a = ![2, 3]`, and `2`-automatic constant sequences `p_n(i) = 1`, the joint hypotheses of
`isRational_or_transcendental_of_stammerExponent_gt` are inhabited and produce a rational
series (`¬ Irrational α`). -/
example :
    ∃ (a : Fin 2 → ℕ) (ha : ∀ i, 2 ≤ a i) (_ : IsMultiplicativelyIndependent (baseUnits a ha))
      (k : Fin 2 → ℕ) (_ : ∀ i, NeZero (k i)) (_ : ∀ i, 2 ≤ k i)
      (p : Fin 2 → ℕ → ℤ) (_ : ∀ i, IsAutomatic (k i) (p i))
      (f : (Fin 2 → ℤ) → ℤ) (S : SyncStammerData 2 p),
      ((2 : ℝ) * (S.ratioBound + 1) * S.highConst *
          Real.log ((Finset.univ.sup a : ℕ) : ℝ) / (S.lowConst * Real.log 2) < S.w) ∧
        ¬ Irrational (multiAutoSeries a fun m ↦ f fun i ↦ p i (m i)) := by
  let a : Fin 2 → ℕ := ![2, 3]
  have ha : ∀ i, 2 ≤ a i := fun i ↦ by fin_cases i <;> decide
  have hindep : IsMultiplicativelyIndependent (baseUnits a ha) :=
    (isMultiplicativelyIndependent_iff_linearIndependent_log ha).mpr
      log_two_and_three_linearIndependent
  let k : Fin 2 → ℕ := fun _ ↦ 2
  have hk : ∀ i, 2 ≤ k i := fun _ ↦ le_rfl
  let p : Fin 2 → ℕ → ℤ := fun _ _ ↦ 1
  have hp : ∀ i, IsAutomatic (k i) (p i) := fun _ ↦
    isAutomatic_of_eventually_periodic (N := 0) (p := 1) (by decide) fun _ _ ↦ rfl
  let S : SyncStammerData 2 p := {
    w := 100
    hw := by norm_num
    scaleBase := 2
    hscaleBase := le_rfl
    preLen := fun _ _ ↦ 0
    perLen := fun n _ ↦ 2 ^ n
    hs_pos := fun _ _ _ ↦ Nat.one_le_two_pow
    hs_strictMono := fun _ _ _ hlt ↦ Nat.pow_lt_pow_right (by decide) hlt
    ratioBound := 1
    hratio_ge := le_rfl
    hratio := fun _ _ _ ↦ by simp
    lowConst := 1
    highConst := 1
    hlow_pos := zero_lt_one
    hhigh_pos := zero_lt_one
    hs_low := fun _ _ _ ↦ by simp
    hs_high := fun _ _ _ ↦ by simp
    hagree := fun _ _ _ _ _ ↦ by
      obtain ⟨_, hm'⟩ := exists_eq_periodicApproxSeq (fun _ : ℕ ↦ (1 : ℤ)) 0 _ _
      exact hm'.symm
  }
  have hw_large :
      ((2 : ℝ) * (S.ratioBound + 1) * S.highConst *
          Real.log ((Finset.univ.sup a : ℕ) : ℝ) / (S.lowConst * Real.log 2) < S.w) := by
    have hsup : Finset.univ.sup a = 3 := by decide
    dsimp only [S]
    rw [hsup]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3 : Real.log 3 < 2 * Real.log 2 := by
      have h : Real.log 3 < Real.log (2 ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    rw [div_lt_iff₀ (by linarith)]
    norm_num
    linarith
  refine ⟨a, ha, hindep, k, inferInstance, hk, p, hp, (fun _ ↦ 0), S, hw_large, ?_⟩
  have hzero : multiAutoSeries a (fun _ ↦ (0 : ℤ)) = 0 := by
    rw [multiAutoSeries_def]
    simp
  rw [hzero]
  simp

/-- Non-vacuity witness (non-eventually-periodic / high-stammering branch): on `r = 2`,
multiplicatively independent bases `a = ![2, 3]`, and the non-eventually-periodic `11`-automatic
sequence `TauCeti.highStammerSeq 11`, the joint hypotheses of
`isRational_or_transcendental_of_stammerExponent_gt` are inhabited with `w = 10` and
`c₁ = c₂ = 1`. -/
example :
    ∃ (a : Fin 2 → ℕ) (ha : ∀ i, 2 ≤ a i) (_ : IsMultiplicativelyIndependent (baseUnits a ha))
      (k : Fin 2 → ℕ) (_ : ∀ i, NeZero (k i)) (_ : ∀ i, 2 ≤ k i)
      (p : Fin 2 → ℕ → ℤ) (_ : ∀ i, IsAutomatic (k i) (p i))
      (S : SyncStammerData 2 p),
      (∀ i, ¬ ∃ N per : ℕ, 0 < per ∧ ∀ m ≥ N, p i (m + per) = p i m) ∧
      ((2 : ℝ) * (S.ratioBound + 1) * S.highConst *
          Real.log ((Finset.univ.sup a : ℕ) : ℝ) / (S.lowConst * Real.log 2) < S.w) := by
  let a : Fin 2 → ℕ := ![2, 3]
  have ha : ∀ i, 2 ≤ a i := fun i ↦ by fin_cases i <;> decide
  have hindep : IsMultiplicativelyIndependent (baseUnits a ha) :=
    (isMultiplicativelyIndependent_iff_linearIndependent_log ha).mpr
      log_two_and_three_linearIndependent
  let k : Fin 2 → ℕ := fun _ ↦ 11
  have hk : ∀ i, 2 ≤ k i := fun _ ↦ by decide
  let p : Fin 2 → ℕ → ℤ := fun _ ↦ AutomaticSequence.highStammerSeq 11
  have hp : ∀ i, IsAutomatic (k i) (p i) := fun _ ↦ AutomaticSequence.isAutomatic_highStammerSeq 11
  let S : SyncStammerData 2 p := {
    w := 10
    hw := by norm_num
    scaleBase := 11
    hscaleBase := by decide
    preLen := fun _ _ ↦ 0
    perLen := fun n _ ↦ 11 ^ n
    hs_pos := fun _ _ _ ↦ pow_pos (by decide : 0 < 11) _
    hs_strictMono := fun _ _ _ hlt ↦ Nat.pow_lt_pow_right (by decide) hlt
    ratioBound := 1
    hratio_ge := le_rfl
    hratio := fun _ _ _ ↦ by simp
    lowConst := 1
    highConst := 1
    hlow_pos := zero_lt_one
    hhigh_pos := zero_lt_one
    hs_low := fun _ _ _ ↦ by simp
    hs_high := fun _ _ _ ↦ by simp
    hagree := fun n _ m hn1 hm ↦ by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hpref := AutomaticSequence.isWordPrefix_rpow_highStammerPeriod (k := 11) (by decide) n'
      norm_num at hpref
      have hlen_per : (highStammerPeriod 11 n').length = 11 ^ (n' + 1) :=
        length_highStammerPeriod 11 n'
      have hlen_rpow : ((highStammerPeriod 11 n').rpow 10).length =
          ⌈(10 : ℝ) * ((11 ^ (n' + 1) : ℕ) : ℝ)⌉₊ := by
        rw [List.length_rpow (by norm_num), hlen_per]
      have hm_lt : m < ((highStammerPeriod 11 n').rpow 10).length := by
        rw [hlen_rpow]
        simpa using hm
      have hget1 := hpref m hm_lt
      have hne_per : highStammerPeriod 11 n' ≠ [] :=
        List.length_pos_iff.mp (by rw [hlen_per]; exact pow_pos (by decide) _)
      have hget_rpow : ((highStammerPeriod 11 n').rpow 10)[m]'hm_lt =
          (highStammerPeriod 11 n')[m % (highStammerPeriod 11 n').length]'(Nat.mod_lt _
            (by rw [hlen_per]; exact pow_pos (by decide) _)) :=
        List.getElem_rpow hne_per m hm_lt
      have hlen_le : 11 ^ (n' + 1) ≤ ((highStammerPeriod 11 n').rpow 10).length := by
        rw [hlen_rpow, ← Nat.cast_le (α := ℝ)]
        have hpos : (0 : ℝ) ≤ ((11 ^ (n' + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        exact (by linarith : ((11 ^ (n' + 1) : ℕ) : ℝ) ≤ (10 : ℝ) * ((11 ^ (n' + 1) : ℕ) : ℝ)).trans
          (Nat.le_ceil _)
      have hm_mod_lt : m % 11 ^ (n' + 1) < ((highStammerPeriod 11 n').rpow 10).length :=
        (Nat.mod_lt _ (pow_pos (by decide) _)).trans_le hlen_le
      have hget2 := hpref (m % 11 ^ (n' + 1)) hm_mod_lt
      dsimp only [p]
      rw [periodicApproxSeq_eq_mod (Nat.zero_le m)]
      simp only [Nat.zero_add, Nat.sub_zero]
      rw [hget1, hget_rpow, hget2, List.getElem_rpow hne_per _ hm_mod_lt]
      simp only [hlen_per, Nat.mod_mod]
  }
  have hw_large :
      ((2 : ℝ) * (S.ratioBound + 1) * S.highConst *
          Real.log ((Finset.univ.sup a : ℕ) : ℝ) / (S.lowConst * Real.log 2) < S.w) := by
    have hsup : Finset.univ.sup a = 3 := by decide
    dsimp only [S]
    rw [hsup]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3 : Real.log 3 < 2 * Real.log 2 := by
      have h : Real.log 3 < Real.log (2 ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    rw [div_lt_iff₀ (by linarith)]
    norm_num
    linarith
  refine ⟨a, ha, hindep, k, inferInstance, hk, p, hp, S, fun _ ↦ ?_, hw_large⟩
  exact AutomaticSequence.not_eventually_periodic_highStammerSeq (k := 11) (by decide)

/-- **Section 4 erratum counterexample (`arXiv:2604.12468v4`, lines 819–820 and 901–908)**:
on `r = 2`, multiplicatively independent bases `a = ![2, 3]`, and the `2`-automatic Thue–Morse
sequences `p_n(i) = 1_{thueMorse(n)}` with `f(x_1, x_2) = x_1 x_2`, `r_0 = (0, 0)`, `s_0 = (1, 1)`,
and `w = 2`:
1. The off-diagonal index `(1, 2)` lies outside the single-orthant domain
   `{m | ∀ i, r_0(i) + ⌈w s_0(i)⌉ + 1 ≤ m_i} = {m | 3 ≤ m_0 ∧ 3 ≤ m_1}`, yet
   `(c_{1,2} - c'_{1,2}) / (2^1 3^2) = 1 / 18 ≠ 0`.
2. Consequently, `α - α_0` strictly exceeds the single-orthant sum, and
   `|(approxDenom a r_0 s_0 : ℝ)| * |α - α_0| ≥ 1 / 3`, refuting the cross-term-free single-orthant
   representation in `v4.tex` (lines 819–820 and 901–908). -/
theorem erratum_singleOrthant_tail_ne :
    let a : Fin 2 → ℕ := ![2, 3]
    let p : Fin 2 → ℕ → ℤ := fun _ n ↦ if TauCeti.thueMorse n then 1 else 0
    let f : (Fin 2 → ℤ) → ℤ := fun v ↦ v 0 * v 1
    let r₀ : Fin 2 → ℕ := ![0, 0]
    let s₀ : Fin 2 → ℕ := ![1, 1]
    let c : (Fin 2 → ℕ) → ℤ := fun m ↦ f fun i ↦ p i (m i)
    let c' : (Fin 2 → ℕ) → ℤ := fun m ↦ f fun i ↦ periodicApproxSeq (p i) (r₀ i) (s₀ i) (m i)
    let Orthant : Set (Fin 2 → ℕ) :=
      {m : Fin 2 → ℕ | ∀ i : Fin 2, r₀ i + ⌈(2 : ℝ) * (s₀ i : ℝ)⌉₊ + 1 ≤ m i}
    (![1, 2] ∉ Orthant ∧
      ((c ![1, 2] : ℝ) / ((a 0 : ℝ) ^ (1 : ℕ) * (a 1 : ℝ) ^ (2 : ℕ)) -
        (c' ![1, 2] : ℝ) / ((a 0 : ℝ) ^ (1 : ℕ) * (a 1 : ℝ) ^ (2 : ℕ))) = 1 / 18) ∧
    (multiAutoSeries a c - multiAutoSeries a c' ≠
      ∑' m : Orthant,
        ((c m.1 : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m.1 i -
          (c' m.1 : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m.1 i)) ∧
    (1 / 3 : ℝ) ≤
      |(approxDenom a r₀ s₀ : ℝ)| * |multiAutoSeries a c - multiAutoSeries a c'| := by
  intro a p f r₀ s₀ c c' Orthant
  have ha : ∀ i : Fin 2, 2 ≤ a i := fun i ↦ by fin_cases i <;> decide
  have hc'_zero : ∀ m : Fin 2 → ℕ, c' m = 0 := by
    intro m
    dsimp only [c', f, p, r₀, s₀]
    simp only [Matrix.cons_val_zero]
    rw [periodicApproxSeq_eq_mod (Nat.zero_le (m 0))]
    simp [Nat.mod_one, TauCeti.thueMorse_zero]
  have hc_nonneg : ∀ m : Fin 2 → ℕ, (0 : ℝ) ≤ (c m : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m i := by
    intro m
    refine div_nonneg ?_ (Finset.prod_nonneg fun i _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
    dsimp only [c, f, p]
    have h0 : (0 : ℤ) ≤ if TauCeti.thueMorse (m 0) then 1 else 0 := by split_ifs <;> decide
    have h1 : (0 : ℤ) ≤ if TauCeti.thueMorse (m 1) then 1 else 0 := by split_ifs <;> decide
    exact_mod_cast mul_nonneg h0 h1
  have hc_le1 : ∀ m : Fin 2 → ℕ, |c m| ≤ (1 : ℤ) := by
    intro m
    dsimp only [c, f, p]
    rw [abs_mul]
    have h0 : |(if TauCeti.thueMorse (m 0) then (1 : ℤ) else 0)| ≤ 1 := by split_ifs <;> decide
    have h1 : |(if TauCeti.thueMorse (m 1) then (1 : ℤ) else 0)| ≤ 1 := by split_ifs <;> decide
    exact mul_le_mul h0 h1 (abs_nonneg _) zero_le_one
  have hnot_mem : ![1, 2] ∉ Orthant := by
    intro hmem
    have h0 := hmem 0
    dsimp only [r₀, s₀] at h0
    simp only [Matrix.cons_val_zero, Nat.cast_one, mul_one, zero_add] at h0
    have hceil : ⌈(2 : ℝ)⌉₊ = 2 := by exact_mod_cast Nat.ceil_natCast 2
    omega
  have hval12 :
      ((c ![1, 2] : ℝ) / ((a 0 : ℝ) ^ (1 : ℕ) * (a 1 : ℝ) ^ (2 : ℕ)) -
        (c' ![1, 2] : ℝ) / ((a 0 : ℝ) ^ (1 : ℕ) * (a 1 : ℝ) ^ (2 : ℕ))) = 1 / 18 := by
    rw [hc'_zero]
    have htm2 : TauCeti.thueMorse 2 = true := by
      simpa using TauCeti.thueMorse_two_pow 1
    dsimp only [c, f, p, a]
    simp [TauCeti.thueMorse_one, htm2]
    norm_num
  have hsum_c : Summable (fun m : Fin 2 → ℕ ↦ (c m : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m i) :=
    summable_multiAutoSeries ha hc_le1
  have hseries_c'_zero : multiAutoSeries a c' = 0 := by
    rw [multiAutoSeries_def]
    simp [hc'_zero]
  have hge_sixth : (1 / 6 : ℝ) ≤ multiAutoSeries a c - multiAutoSeries a c' := by
    rw [hseries_c'_zero, sub_zero, multiAutoSeries_def]
    have hsingle := Summable.le_tsum hsum_c (![1, 1] : Fin 2 → ℕ) fun m _ ↦ hc_nonneg m
    have h11 : ((c ![1, 1] : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ ((![1, 1] : Fin 2 → ℕ) i)) = 1 / 6 := by
      dsimp only [c, f, p, a]
      simp [Fin.prod_univ_two, TauCeti.thueMorse_one]
      norm_num
    linarith
  have horth_le :
      (∑' m : Orthant,
        ((c m.1 : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m.1 i -
          (c' m.1 : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m.1 i)) ≤ 1 / 72 := by
    have hterm_le : ∀ m : Orthant,
        ((c m.1 : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m.1 i -
          (c' m.1 : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m.1 i) ≤
        ((a 0 : ℝ)⁻¹) ^ m.1 0 * ((a 1 : ℝ)⁻¹) ^ m.1 1 := by
      intro m
      rw [hc'_zero, Int.cast_zero, zero_div, sub_zero, Fin.prod_univ_two, div_eq_mul_inv,
        mul_inv, ← inv_pow, ← inv_pow]
      have hc1R : (c m.1 : ℝ) ≤ 1 := by exact_mod_cast (le_abs_self (c m.1)).trans (hc_le1 m.1)
      exact mul_le_of_le_one_left (by positivity) hc1R
    have hsum_dom : Summable (fun m : Orthant ↦
        ((a 0 : ℝ)⁻¹) ^ m.1 0 * ((a 1 : ℝ)⁻¹) ^ m.1 1) := by
      have hdom : Summable (fun m : Fin 2 → ℕ ↦ ((a 0 : ℝ)⁻¹) ^ m 0 * ((a 1 : ℝ)⁻¹) ^ m 1) := by
        have h0 := summable_inv_pow_prod (r := 2) (a := a) ha
        simp only [Fin.prod_univ_two] at h0
        simpa [inv_pow] using h0
      exact hdom.subtype (· ∈ Orthant)
    have hsum_lhs : Summable (fun m : Orthant ↦
        ((c m.1 : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m.1 i -
          (c' m.1 : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m.1 i)) := by
      have hsub : Summable (fun m : Fin 2 → ℕ ↦
          (c m : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m i -
            (c' m : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m i) :=
        hsum_c.sub (summable_multiAutoSeries (M := 0) ha fun m ↦ by simp [hc'_zero])
      exact hsub.subtype (· ∈ Orthant)
    calc
      (∑' m : Orthant,
          ((c m.1 : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m.1 i -
            (c' m.1 : ℝ) / ∏ i : Fin 2, (a i : ℝ) ^ m.1 i))
        ≤ ∑' m : Orthant, ((a 0 : ℝ)⁻¹) ^ m.1 0 * ((a 1 : ℝ)⁻¹) ^ m.1 1 :=
          hsum_lhs.tsum_le_tsum hterm_le hsum_dom
      _ = (∑' k : ℕ, ((a 0 : ℝ)⁻¹) ^ (k + 3)) * (∑' l : ℕ, ((a 1 : ℝ)⁻¹) ^ (l + 3)) := by
          let e : (ℕ × ℕ) ≃ Orthant := {
            toFun := fun kl ↦ ⟨![kl.1 + 3, kl.2 + 3], fun i ↦ by
              fin_cases i <;> simp [r₀, s₀]⟩
            invFun := fun m ↦ (m.1 0 - 3, m.1 1 - 3)
            left_inv := fun kl ↦ by ext <;> simp
            right_inv := fun m ↦ by
              ext i
              have hi := m.2 i
              fin_cases i
              · have h3 : 3 ≤ m.1 0 := by simpa [r₀, s₀] using hi
                exact Nat.sub_add_cancel h3
              · have h3 : 3 ≤ m.1 1 := by simpa [r₀, s₀] using hi
                exact Nat.sub_add_cancel h3
          }
          rw [← e.tsum_eq]
          have h0 : Summable (fun k : ℕ ↦ ((a 0 : ℝ)⁻¹) ^ (k + 3)) :=
            ((summable_geometric_of_lt_one (by positivity) (by norm_num [a])).comp_injective
              (add_left_injective 3))
          have h1 : Summable (fun l : ℕ ↦ ((a 1 : ℝ)⁻¹) ^ (l + 3)) :=
            ((summable_geometric_of_lt_one (by positivity) (by norm_num [a])).comp_injective
              (add_left_injective 3))
          rw [h0.tsum_mul_tsum h1
            (h0.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity))]
          rfl
      _ = 1 / 72 := by
          simp_rw [pow_add, tsum_mul_right]
          dsimp only [a]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Nat.cast_ofNat]
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
            tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
  have hden_eq : |(approxDenom a r₀ s₀ : ℝ)| = 2 := by
    rw [approxDenom_def]
    dsimp only [a, r₀, s₀]
    simp [Fin.prod_univ_two]
    norm_num
  refine ⟨⟨hnot_mem, hval12⟩, fun heq ↦ by linarith, ?_⟩
  rw [hden_eq, abs_of_nonneg (by linarith)]
  linarith

end NonVacuityAndErrata

end Papers.arxiv_2604_12468
