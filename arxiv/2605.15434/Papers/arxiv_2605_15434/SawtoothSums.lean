module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chapman, Akshat Mudgal, "Counting
   solutions to the quadratic determinant equation", arXiv:2605.15434,
   https://arxiv.org/abs/2605.15434. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15434.ProgressionSetup

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Modular-Inverse Sawtooth Sums and Endpoint Congruence Bounds

This module establishes the progression branch characterizations, integer lower-endpoint congruence
sums, incomplete Kloosterman-based sawtooth estimates, and near-complete Ramanujan-based sawtooth
estimates in Chapman and Mudgal's paper *Counting solutions to the quadratic determinant equation*
(`arXiv:2605.15434v1`), under standard Lean axioms.

## Main declarations

- **Progression branch characterizations**: `add_branch_iff`, `diff_branch_iff`,
  `h_le_two_mul_sq_of_addLowerU_le`, and `h_le_two_mul_sq_of_diffLowerU_le`.
- **Integer lower-endpoint congruence sums**: `addIntegerEndpoint_sum_le`,
  `diffIntegerEndpoint_sum_le`, `addIntegerLowerBound_sum_le`, and `diffIntegerLowerBound_sum_le`
  (Lemma 6.1, $\ll_\varepsilon N^{1 + \varepsilon}$).
- **Modular-inverse sawtooth estimates**: `sum_interval_sawtooth_inv_le` (Lemma 6.3,
  $O_\varepsilon(N^\varepsilon (N / d)^{3/2})$), `sum_complete_interval_sawtooth_inv_le` (Lemma 8.1,
  $O_{C_0, \varepsilon}(N^{1 + \varepsilon} (1 + \sigma) / d)$), and the one-sided coefficient
  counterexample `not_sum_interval_sawtooth_inv_le_of_le_only`.

## Source correspondence

Corresponds to Sections 6 and 8 of
`QuadraticDeterminantPaper_arXiv.tex` (`arXiv:2605.15434v1`):
Lemma `\ref{lem6.1}`, Lemma `\ref{lem6.3}`, and Lemma `\ref{lem8.1}`.

## Formalization notes

In `arXiv:2605.15434v1`, Lemmas `\ref{lem6.3}` and `\ref{lem8.1}` write $r_1, r_2 \le N^{10}$,
whereas the proof of Lemma `\ref{lem6.2}` specifies $r_1, r_2 \in [-N^{10}, N^{10}]$, i.e.
$|r_1|, |r_2| \le N^{10}$. Both theorems use `r₁.natAbs ≤ N ^ 10` and `r₂.natAbs ≤ N ^ 10`, and
`not_sum_interval_sawtooth_inv_le_of_le_only` refutes the one-sided formulation via $r_1 = -1$,
$r_2 = -N!$, $I_u = [1, u]$, $d = 1$.
-/

public section

namespace Papers.arxiv_2605_15434

open scoped BigOperators

/-! ### Shared Analytic, Branch, and Congruence-Counting Helpers -/

private lemma exists_card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε :=
  ⟨Nat.divisorRpowBoundConst ε, Nat.divisorRpowBoundConst_pos hε,
    Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε⟩

private lemma log_add_one_le_mul_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x + 1 ≤ (1 / δ + 1) * x ^ δ := by
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hlog : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_rpow (by linarith)] at hlog
  have h1 : Real.log x ≤ (1 / δ) * x ^ δ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
  nlinarith

private lemma sub_div_le_sub_div_iff (a b c d : ℤ) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) {P : Prop}
    (hP : (a - b) * (v : ℤ) ≤ (c - d) * (u : ℤ) ↔ P) :
    (((a : ℝ) - (b : ℝ)) / (u : ℝ) ≤ ((c : ℝ) - (d : ℝ)) / (v : ℝ)) ↔ P := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hv)]
  exact (by norm_cast : ((a : ℝ) - b) * v ≤ ((c : ℝ) - d) * u ↔
    (a - b) * (v : ℤ) ≤ (c - d) * u).trans hP

/-- Linear integer characterizations of $U \le V$ and the endpoint `min`/`max` branch comparisons
for the additive progression parameters `addLowerU` and `addUpperV`. -/
theorem add_branch_iff {u v N : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcop : Nat.Coprime u v) (hN : 1 ≤ N) (q : ℤ) :
    (addLowerU u v N q ≤ addUpperV u v N q ↔
      q ≤ (N : ℤ) * u + (N : ℤ) * v ∧ (u : ℤ) + v ≤ q) ∧
    (((N : ℝ) - (addBaseB u v q : ℝ)) / (u : ℝ) ≤ ((addBaseA u v q : ℝ) - 1) / (v : ℝ) ↔
      (N : ℤ) * v + u ≤ q) ∧
    (((addBaseA u v q : ℝ) - (N : ℝ)) / (v : ℝ) ≤ (1 - (addBaseB u v q : ℝ)) / (u : ℝ) ↔
      q ≤ (N : ℤ) * u + v) := by
  have hlin := addBaseA_mul_add_addBaseB_mul hu hcop q
  have hAB := sub_div_le_sub_div_iff N (addBaseB u v q) (addBaseA u v q) 1 hu hv (P :=
    (N : ℤ) * v + u ≤ q) ⟨fun h ↦ by linear_combination h + hlin,
      fun h ↦ by linear_combination h - hlin⟩
  have hDC := sub_div_le_sub_div_iff (addBaseA u v q) N 1 (addBaseB u v q) hv hu (P :=
    q ≤ (N : ℤ) * u + v) ⟨fun h ↦ by linear_combination h - hlin,
      fun h ↦ by linear_combination h + hlin⟩
  have hDA := sub_div_le_sub_div_iff (addBaseA u v q) N N (addBaseB u v q) hv hu (P :=
    q ≤ (N : ℤ) * u + (N : ℤ) * v) ⟨fun h ↦ by linear_combination h - hlin,
      fun h ↦ by linear_combination h + hlin⟩
  have hCB := sub_div_le_sub_div_iff 1 (addBaseB u v q) (addBaseA u v q) 1 hu hv (P :=
    (u : ℤ) + v ≤ q) ⟨fun h ↦ by linear_combination h + hlin,
      fun h ↦ by linear_combination h - hlin⟩
  simp only [Int.cast_natCast, Int.cast_one] at hAB hDC hDA hCB
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hCA := div_le_div_of_nonneg_right (by linarith : 1 - (addBaseB u v q : ℝ) ≤
    (N : ℝ) - (addBaseB u v q : ℝ)) (Nat.cast_nonneg u)
  have hDB := div_le_div_of_nonneg_right (by linarith : (addBaseA u v q : ℝ) - (N : ℝ) ≤
    (addBaseA u v q : ℝ) - 1) (Nat.cast_nonneg v)
  refine ⟨?_, hAB, hDC⟩
  rw [addLowerU_def, addUpperV_def, max_le_iff, le_min_iff, le_min_iff, hDA, hCB]; tauto

/-- Linear integer characterizations of $U_- \le V_-$ and the endpoint `min`/`max` branch
comparisons for the difference progression parameters `diffLowerU` and `diffUpperV`. -/
theorem diff_branch_iff {u v N : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcop : Nat.Coprime u v) (hN : 1 ≤ N) (q : ℤ) :
    (diffLowerU u v N q ≤ diffUpperV u v N q ↔
      (v : ℤ) + q ≤ (N : ℤ) * u ∧ (u : ℤ) ≤ (N : ℤ) * v + q) ∧
    (((N : ℝ) - (diffBaseA u v q : ℝ)) / (v : ℝ) ≤
      ((N : ℝ) - (diffBaseB u v q : ℝ)) / (u : ℝ) ↔ (N : ℤ) * u ≤ (N : ℤ) * v + q) ∧
    ((1 - (diffBaseB u v q : ℝ)) / (u : ℝ) ≤
      (1 - (diffBaseA u v q : ℝ)) / (v : ℝ) ↔ (v : ℤ) + q ≤ u) := by
  have hlin := diffBaseA_mul_sub_diffBaseB_mul hu hcop q
  have hAB := sub_div_le_sub_div_iff N (diffBaseA u v q) N (diffBaseB u v q) hv hu (P :=
    (N : ℤ) * u ≤ (N : ℤ) * v + q) ⟨fun h ↦ by linear_combination h + hlin,
      fun h ↦ by linear_combination h - hlin⟩
  have hDC := sub_div_le_sub_div_iff 1 (diffBaseB u v q) 1 (diffBaseA u v q) hu hv (P :=
    (v : ℤ) + q ≤ u) ⟨fun h ↦ by linear_combination h - hlin,
      fun h ↦ by linear_combination h + hlin⟩
  have hDA := sub_div_le_sub_div_iff 1 (diffBaseB u v q) N (diffBaseA u v q) hu hv (P :=
    (v : ℤ) + q ≤ (N : ℤ) * u) ⟨fun h ↦ by linear_combination h - hlin,
      fun h ↦ by linear_combination h + hlin⟩
  have hCB := sub_div_le_sub_div_iff 1 (diffBaseA u v q) N (diffBaseB u v q) hv hu (P :=
    (u : ℤ) ≤ (N : ℤ) * v + q) ⟨fun h ↦ by linear_combination h + hlin,
      fun h ↦ by linear_combination h - hlin⟩
  simp only [Int.cast_natCast, Int.cast_one] at hAB hDC hDA hCB
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hCA := div_le_div_of_nonneg_right (by linarith : 1 - (diffBaseA u v q : ℝ) ≤
    (N : ℝ) - (diffBaseA u v q : ℝ)) (Nat.cast_nonneg v)
  have hDB := div_le_div_of_nonneg_right (by linarith : 1 - (diffBaseB u v q : ℝ) ≤
    (N : ℝ) - (diffBaseB u v q : ℝ)) (Nat.cast_nonneg u)
  refine ⟨?_, hAB, hDC⟩
  rw [diffLowerU_def, diffUpperV_def, max_le_iff, le_min_iff, le_min_iff, hDA, hCB]; tauto

/-- Support bound $h \le 2 N^2$ whenever a valid additive progression interval satisfies
`addLowerU ≤ addUpperV`. -/
theorem h_le_two_mul_sq_of_addLowerU_le {h : ℤ} {N d u v : ℕ}
    (hd : d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N))
    (hu : u ∈ Finset.Icc 1 (N / d))
    (hv : v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u))
    (hle : addLowerU u v N (h / (d : ℤ)) ≤ addUpperV u v N (h / (d : ℤ))) :
    h ≤ 2 * (N : ℤ) ^ 2 := by
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  rw [Finset.mem_Icc] at hu; rw [Finset.mem_filter, Finset.mem_Icc] at hv
  have hqZ : h / (d : ℤ) ≤ (N : ℤ) * ((u : ℤ) + (v : ℤ)) := by
    have := ((add_branch_iff hu.1 hv.1.1 hv.2 (hd.2.1.trans hd.2.2) (h / (d : ℤ))).1.mp hle).1
    linarith
  have hudZ : (u : ℤ) * (d : ℤ) ≤ (N : ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_right d hu.2).trans (Nat.div_mul_le_self N d)
  have hvdZ : (v : ℤ) * (d : ℤ) ≤ (N : ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_right d hv.1.2).trans (Nat.div_mul_le_self N d)
  have hhq : h = (h / (d : ℤ)) * (d : ℤ) := (Int.ediv_mul_cancel (Int.natCast_dvd.mpr hd.1.1)).symm
  nlinarith [Int.natCast_nonneg N, Int.natCast_nonneg d]

/-- Support bound $h \le 2 N^2$ whenever a valid difference progression interval satisfies
`diffLowerU ≤ diffUpperV`. -/
theorem h_le_two_mul_sq_of_diffLowerU_le {h : ℤ} {N d u v : ℕ}
    (hd : d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N))
    (hu : u ∈ Finset.Icc 1 (N / d))
    (hv : v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u))
    (hle : diffLowerU u v N (h / (d : ℤ)) ≤ diffUpperV u v N (h / (d : ℤ))) :
    h ≤ 2 * (N : ℤ) ^ 2 := by
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  rw [Finset.mem_Icc] at hu; rw [Finset.mem_filter, Finset.mem_Icc] at hv
  have hqZ : h / (d : ℤ) ≤ (N : ℤ) * (u : ℤ) := by
    have := ((diff_branch_iff hu.1 hv.1.1 hv.2 (hd.2.1.trans hd.2.2) (h / (d : ℤ))).1.mp hle).1
    omega
  have hudZ : (u : ℤ) * (d : ℤ) ≤ (N : ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_right d hu.2).trans (Nat.div_mul_le_self N d)
  have hhq : h = (h / (d : ℤ)) * (d : ℤ) := (Int.ediv_mul_cancel (Int.natCast_dvd.mpr hd.1.1)).symm
  nlinarith [Int.natCast_nonneg N, Int.natCast_nonneg d]

private lemma card_filter_dvd_sub_Icc_Z_le (u : ℕ) (a b q : ℤ) :
    (((Finset.Icc a b).filter (fun v : ℤ ↦ (u : ℤ) ∣ v - q)).card : ℝ) ≤
      (((Finset.Icc a b).card / u : ℕ) : ℝ) + 1 := by
  have hcard : ((Finset.Icc a b).filter (fun v : ℤ ↦ (u : ℤ) ∣ v - q)).card ≤
      (Finset.range ((Finset.Icc a b).card / u + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun v ↦ (v - a).toNat / u) (fun v hv ↦ ?_)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hv
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, Int.card_Icc a b]
      exact Nat.div_le_div_right (by omega)
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hv₁ hv₂
      have hdvd : (u : ℤ) ∣ (v₁ - a) - (v₂ - a) := by
        rw [show (v₁ - a) - (v₂ - a) = (v₁ - q) - (v₂ - q) by ring]; exact dvd_sub hv₁.2 hv₂.2
      have hmod_eq : (v₁ - a).toNat % u = (v₂ - a).toNat % u := by
        rw [← Int.natCast_inj, Int.natCast_emod, Int.natCast_emod,
          Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
      dsimp only at heq
      have htoNat : (v₁ - a).toNat = (v₂ - a).toNat := by
        rw [← Nat.div_add_mod (v₁ - a).toNat u, ← Nat.div_add_mod (v₂ - a).toNat u, heq, hmod_eq]
      omega
  rw [Finset.card_range] at hcard; exact_mod_cast hcard

private lemma card_filter_linear_zmod_raw_le {u : ℕ} (hu : 1 ≤ u) (a b r₁ r₂ : ℤ) :
    (((Finset.Icc a b).filter
        (fun v : ℤ ↦ (r₁ : ZMod u) * (v : ZMod u) + (r₂ : ZMod u) = 0)).card : ℝ) ≤
      ((Finset.Icc a b).card : ℝ) * (Nat.gcd r₁.natAbs u : ℝ) / (u : ℝ) + 1 := by
  set S := (Finset.Icc a b).filter
    (fun v : ℤ ↦ (r₁ : ZMod u) * (v : ZMod u) + (r₂ : ZMod u) = 0)
  by_cases hS : S = ∅
  · rw [hS, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  rw [Finset.mem_filter] at hv₀
  set g : ℕ := Nat.gcd r₁.natAbs u
  set u' : ℕ := u / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right r₁.natAbs hu
  have hu'_pos : 1 ≤ u' := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_right _ _)) hg_pos
  have hu'_mul : u' * g = u := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hsub : S ⊆ (Finset.Icc a b).filter (fun v : ℤ ↦ (u' : ℤ) ∣ v - v₀) := by
    intro v hv; rw [Finset.mem_filter] at hv ⊢; refine ⟨hv.1, ?_⟩
    have hz : ((r₁ * (v - v₀) : ℤ) : ZMod u) = 0 := by push_cast; linear_combination hv.2 - hv₀.2
    have hdvd_u := (ZMod.intCast_zmod_eq_zero_iff_dvd (r₁ * (v - v₀)) u).mp hz
    set q₁ : ℤ := r₁ / (g : ℤ)
    have hq₁_eq : q₁ * (g : ℤ) = r₁ :=
      Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    have hdvd_u' : (u' : ℤ) ∣ q₁ * (v - v₀) := by
      rcases hdvd_u with ⟨k, hk⟩
      refine ⟨k, mul_right_cancel₀ (by exact_mod_cast hg_pos.ne' : (g : ℤ) ≠ 0) ?_⟩
      calc q₁ * (v - v₀) * (g : ℤ) = (q₁ * (g : ℤ)) * (v - v₀) := by ring
        _ = (u : ℤ) * k := by rw [hq₁_eq, hk]
        _ = (u' : ℤ) * k * (g : ℤ) := by
            rw [show (u : ℤ) = (u' : ℤ) * (g : ℤ) by exact_mod_cast hu'_mul.symm]; ring
    have hq₁_abs : q₁.natAbs = r₁.natAbs / g := Nat.eq_div_of_mul_eq_left hg_pos.ne'
      (by rw [← Int.natAbs_natCast g, ← Int.natAbs_mul, hq₁_eq])
    exact (Int.isCoprime_iff_nat_coprime.mpr (by
      simpa [Int.natAbs_natCast, hq₁_abs] using
        (Nat.coprime_div_gcd_div_gcd hg_pos).symm)).dvd_of_dvd_mul_left hdvd_u'
  have hcard1 : (S.card : ℝ) ≤ (((Finset.Icc a b).card / u' : ℕ) : ℝ) + 1 :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_filter_dvd_sub_Icc_Z_le u' a b v₀)
  have hu'_posR : (0 : ℝ) < u' := Nat.cast_pos.mpr hu'_pos
  have hdiv_le : (((Finset.Icc a b).card / u' : ℕ) : ℝ) ≤ ((Finset.Icc a b).card : ℝ) / (u' : ℝ) :=
    (le_div_iff₀ hu'_posR).mpr (by exact_mod_cast Nat.div_mul_le_self (Finset.Icc a b).card u')
  have hu_eqR : (u : ℝ) = (u' : ℝ) * (g : ℝ) := by exact_mod_cast hu'_mul.symm
  have hg_neR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  calc _ ≤ ((Finset.Icc a b).card : ℝ) / (u' : ℝ) + 1 := by linarith
    _ = ((Finset.Icc a b).card : ℝ) * (g : ℝ) / (u : ℝ) + 1 := by
        rw [hu_eqR]; field_simp [hu'_posR.ne', hg_neR]

private lemma sum_Icc_gcd_div_le {M : ℕ} (hM : 1 ≤ M) {r : ℤ} (hr : r ≠ 0) :
    ∑ u ∈ Finset.Icc 1 M, (Nat.gcd r.natAbs u : ℝ) / (u : ℝ) ≤
      (r.natAbs.divisors.card : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hr_abs : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr
  rw [← Finset.sum_fiberwise_of_maps_to (fun u _ ↦ Nat.mem_divisors.mpr
      ⟨Nat.gcd_dvd_left r.natAbs u, hr_abs⟩), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun g hg ↦ ?_
  have hg_pos : 0 < g :=
    Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hg) (Nat.pos_of_ne_zero hr_abs)
  have hg_neR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  set S := (Finset.Icc 1 M).filter (fun u ↦ Nat.gcd r.natAbs u = g)
  have hcongr : (∑ u ∈ S, (Nat.gcd r.natAbs u : ℝ) / (u : ℝ)) =
      ∑ k ∈ S.image (· / g), (k : ℝ)⁻¹ := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hgu : g = Nat.gcd r.natAbs u := (Finset.mem_filter.mp hu).2.symm
      have hu_eq : (u : ℝ) = (g : ℝ) * ((u / g : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (hgu ▸ Nat.gcd_dvd_right r.natAbs u)).symm
      rw [← hgu, hu_eq, inv_eq_one_div]; field_simp [hg_neR]
    · intro u₁ hu₁ u₂ hu₂ heq; dsimp only at heq
      have hdvd₁ : g ∣ u₁ := (Finset.mem_filter.mp hu₁).2 ▸ Nat.gcd_dvd_right r.natAbs u₁
      have hdvd₂ : g ∣ u₂ := (Finset.mem_filter.mp hu₂).2 ▸ Nat.gcd_dvd_right r.natAbs u₂
      rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, heq]
  have hsub_icc : S.image (· / g) ⊆ Finset.Icc 1 (M / g) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu.1.1
      (hu.2 ▸ Nat.gcd_dvd_right r.natAbs u)) hg_pos, Nat.div_le_div_right hu.1.2⟩
  have hsum_le : ∑ k ∈ Finset.Icc 1 (M / g), (k : ℝ)⁻¹ ≤ Real.log (M : ℝ) + 1 := by
    by_cases hMg : M / g = 0
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      linarith [Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ M)]
    · have hlog := Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self M g :
        ((M / g : ℕ) : ℝ) ≤ M)
      linarith [Nat.sum_Icc_inv_le_log_add_one (Nat.pos_of_ne_zero hMg)]
  rw [hcongr]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun _ _ _ ↦ by positivity).trans hsum_le

/-! ### Lemma 6.1: Integer Lower-Endpoint Congruence Sums -/

private lemma sub_eq_mul_of_div_int {a c : ℤ} {v : ℕ} (hv : 1 ≤ v) {m : ℤ}
    (hm : ((a : ℝ) - (c : ℝ)) / (v : ℝ) = (m : ℝ)) : a - c = m * (v : ℤ) :=
  Int.cast_injective <| by
    have h2 := (div_eq_iff (Nat.cast_ne_zero.mpr (by omega) : (v : ℝ) ≠ 0)).mp hm
    change ((a - c : ℤ) : ℝ) = ((m * (v : ℤ) : ℤ) : ℝ); push_cast; exact h2

private lemma one_sub_eq_one_of_div_int {b : ℤ} {u : ℕ} (hu : 1 ≤ u) (hb1 : 1 ≤ b) (hbu : b ≤ u)
    {m : ℤ} (hm : (1 - (b : ℝ)) / (u : ℝ) = (m : ℝ)) : b = 1 := by
  have hZ := sub_eq_mul_of_div_int (a := 1) (c := b) hu (by simpa using hm)
  by_cases hm0 : m = 0
  · subst hm0; omega
  · have h2 : u ≤ m.natAbs * u := Nat.le_mul_of_pos_left u (Int.natAbs_pos.mpr hm0)
    have h4 : (1 - b).natAbs = m.natAbs * u := by rw [hZ, Int.natAbs_mul, Int.natAbs_natCast]
    omega

private lemma addLowerU_eq_intCast_imp {u v N : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcop : Nat.Coprime u v) (q : ℤ) (h_int : ∃ m : ℤ, addLowerU u v N q = (m : ℝ)) :
    ((1 : ZMod u) * (v : ZMod u) + (-q : ZMod u) = 0) ∨
      (((N : ℤ) : ZMod v) * (u : ZMod v) + (-q : ZMod v) = 0) := by
  rcases h_int with ⟨m, hm⟩; rw [addLowerU_def] at hm
  have hlin := addBaseA_mul_add_addBaseB_mul hu hcop q
  rcases max_choice ((1 - (addBaseB u v q : ℝ)) / (u : ℝ))
      (((addBaseA u v q : ℝ) - (N : ℝ)) / (v : ℝ)) with hmax | hmax
  · left
    have hb_eq := one_sub_eq_one_of_div_int hu (one_le_addBaseB hu q) (addBaseB_le hu q)
      (hmax.symm.trans hm)
    rw [hb_eq, one_mul] at hlin
    have hz : (((v : ℤ) - q : ℤ) : ZMod u) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ u).mpr ⟨-addBaseA u v q, by linarith⟩
    push_cast at hz ⊢; linear_combination hz
  · right
    have hZ := sub_eq_mul_of_div_int hv (hmax.symm.trans hm)
    have hz : (((N : ℤ) * (u : ℤ) - q : ℤ) : ZMod v) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ v).mpr
        ⟨-addBaseB u v q - m * (u : ℤ), by linear_combination hlin - (u : ℤ) * hZ⟩
    push_cast at hz ⊢; linear_combination hz

private lemma diffLowerU_eq_intCast_imp {u v N : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcop : Nat.Coprime u v) (q : ℤ) (h_int : ∃ m : ℤ, diffLowerU u v N q = (m : ℝ)) :
    ((1 : ZMod u) * (v : ZMod u) + (q : ZMod u) = 0) ∨
      ((-1 : ZMod v) * (u : ZMod v) + (q : ZMod v) = 0) := by
  rcases h_int with ⟨m, hm⟩; rw [diffLowerU_def] at hm
  have hlin := diffBaseA_mul_sub_diffBaseB_mul hu hcop q
  rcases max_choice ((1 - (diffBaseA u v q : ℝ)) / (v : ℝ))
      ((1 - (diffBaseB u v q : ℝ)) / (u : ℝ)) with hmax | hmax
  · right
    have hZ := sub_eq_mul_of_div_int (a := 1) (c := diffBaseA u v q) hv
      (by simpa using hmax.symm.trans hm)
    have hz : ((-(u : ℤ) + q : ℤ) : ZMod v) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ v).mpr
        ⟨-diffBaseB u v q - m * (u : ℤ), by linear_combination -hlin - (u : ℤ) * hZ⟩
    push_cast at hz ⊢; linear_combination hz
  · left
    have hb_eq := one_sub_eq_one_of_div_int hu (one_le_diffBaseB hu q) (diffBaseB_le hu q)
      (hmax.symm.trans hm)
    rw [hb_eq, one_mul] at hlin
    have hz : (((v : ℤ) + q : ℤ) : ZMod u) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ u).mpr ⟨diffBaseA u v q, by linarith⟩
    push_cast at hz ⊢; linear_combination hz

private lemma sum_linear_zmod_Icc_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {r₁ : ℤ} (hr₁ : r₁ ≠ 0) (hr₁_le : r₁.natAbs ≤ N) (r₂ : ℤ)
    {C_div δ : ℝ} (hC_div : 0 < C_div) (hδ : 0 < δ)
    (htau : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ δ) :
    (∑ x ∈ Finset.Icc 1 M, (((Finset.Icc 1 M).filter
      (fun y : ℕ ↦ (r₁ : ZMod x) * (y : ZMod x) + (r₂ : ZMod x) = 0)).card : ℝ)) ≤
      2 * C_div * (1 / δ + 1) * (N : ℝ) ^ (2 * δ) * (M : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hM.trans hMN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hM.trans hMN)
  have hterm : ∀ x ∈ Finset.Icc 1 M,
      (((Finset.Icc 1 M).filter
          (fun y : ℕ ↦ (r₁ : ZMod x) * (y : ZMod x) + (r₂ : ZMod x) = 0)).card : ℝ) ≤
        2 * (M : ℝ) * (Nat.gcd r₁.natAbs x : ℝ) / (x : ℝ) := fun x hx ↦ by
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hxM⟩
    have hinj := Finset.card_le_card_of_injOn (Nat.cast : ℕ → ℤ)
      (s := (Finset.Icc 1 M).filter (fun y : ℕ ↦ (r₁ : ZMod x) * (y : ZMod x) + (r₂ : ZMod x) = 0))
      (t := (Finset.Icc (1 : ℤ) (M : ℤ)).filter
        (fun y : ℤ ↦ (r₁ : ZMod x) * (y : ZMod x) + (r₂ : ZMod x) = 0))
      (fun y hy ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
        exact ⟨⟨by omega, by omega⟩, by simpa using hy.2⟩) (fun _ _ _ _ h ↦ Nat.cast_injective h)
    have hraw := card_filter_linear_zmod_raw_le hx1 (1 : ℤ) (M : ℤ) r₁ r₂
    have hcardZ : ((Finset.Icc (1 : ℤ) (M : ℤ)).card : ℝ) ≤ (M : ℝ) := by
      rw [Int.card_Icc]; exact_mod_cast (by omega : ((M : ℤ) + 1 - 1).toNat ≤ M)
    have hge1 : (1 : ℝ) ≤ (M : ℝ) * (Nat.gcd r₁.natAbs x : ℝ) / (x : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr hx1)]
      have : (1 : ℝ) ≤ Nat.gcd r₁.natAbs x := by
        exact_mod_cast Nat.gcd_pos_of_pos_right r₁.natAbs hx1
      nlinarith [show (x : ℝ) ≤ M by exact_mod_cast hxM]
    have hmul : ((Finset.Icc (1 : ℤ) (M : ℤ)).card : ℝ) * (Nat.gcd r₁.natAbs x : ℝ) / (x : ℝ) ≤
      (M : ℝ) * (Nat.gcd r₁.natAbs x : ℝ) / (x : ℝ) := by gcongr
    exact ((Nat.cast_le.mpr hinj).trans hraw).trans
      ((add_le_add hmul hge1).trans_eq (by ring))
  have htau_r : (r₁.natAbs.divisors.card : ℝ) ≤ C_div * (N : ℝ) ^ δ :=
    (htau r₁.natAbs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hr₁_le) hδ.le) hC_div.le)
  have hlogM : Real.log (M : ℝ) + 1 ≤ (1 / δ + 1) * (N : ℝ) ^ δ := by
    linarith [Real.log_le_log (Nat.cast_pos.mpr hM) (by exact_mod_cast hMN : (M : ℝ) ≤ N),
      log_add_one_le_mul_rpow hN1 hδ]
  calc (∑ x ∈ Finset.Icc 1 M, _)
      ≤ (2 * (M : ℝ)) * ∑ x ∈ Finset.Icc 1 M, (Nat.gcd r₁.natAbs x : ℝ) / (x : ℝ) := by
          rw [Finset.mul_sum]
          exact (Finset.sum_le_sum hterm).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ ≤ (2 * (M : ℝ)) * ((C_div * (N : ℝ) ^ δ) * ((1 / δ + 1) * (N : ℝ) ^ δ)) := by
          gcongr
          exact (sum_Icc_gcd_div_le hM hr₁).trans
            (mul_le_mul htau_r hlogM (by positivity) (by positivity))
    _ = 2 * C_div * (1 / δ + 1) * (N : ℝ) ^ (2 * δ) * (M : ℝ) := by
          rw [show (N : ℝ) ^ (2 * δ) = (N : ℝ) ^ δ * (N : ℝ) ^ δ from by
            rw [← Real.rpow_add hN_pos, show δ + δ = 2 * δ by ring]]; ring

private lemma integerEndpoint_sum_le_of_branch (L : ℕ → ℕ → ℕ → ℤ → ℝ)
    (r₁ : ℤ) (r₂ : ℕ → ℤ) (c₁ c₂ : ℤ → ℤ)
    (hr₁_ne : r₁ ≠ 0) (hr₁_le : ∀ {N : ℕ}, 1 ≤ N → r₁.natAbs ≤ N)
    (hr₂_ne : ∀ {N : ℕ}, 1 ≤ N → r₂ N ≠ 0) (hr₂_le : ∀ {N : ℕ}, 1 ≤ N → (r₂ N).natAbs ≤ N)
    (h_branch : ∀ {u v N : ℕ}, 1 ≤ u → 1 ≤ v → Nat.Coprime u v → ∀ q : ℤ,
      (∃ m : ℤ, L u v N q = (m : ℝ)) →
      ((r₁ : ZMod u) * (v : ZMod u) + (c₁ q : ZMod u) = 0) ∨
        ((r₂ N : ZMod v) * (u : ZMod v) + (c₂ q : ZMod v) = 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      (∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N), ∑ u ∈ Finset.Icc 1 (N / d),
        ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
          @ite ℝ (∃ m : ℤ, L u v N (h / (d : ℤ)) = (m : ℝ))
            (Classical.propDecidable _) (1 : ℝ) 0) ≤ C * (N : ℝ) ^ ((1 : ℝ) + ε) := by
  intro ε hε; set δ : ℝ := ε / 3; have hδ : 0 < δ := by positivity
  obtain ⟨C_div, hC_div, htau⟩ := exists_card_divisors_le_rpow hδ
  refine ⟨4 * C_div * (1 / δ + 1) ^ 2, by positivity, fun h _hh N hN ↦ ?_⟩
  set D := h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd_bound : ∀ d ∈ D, (∑ u ∈ Finset.Icc 1 (N / d),
      ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
        @ite ℝ (∃ m : ℤ, L u v N (h / (d : ℤ)) = (m : ℝ))
          (Classical.propDecidable _) (1 : ℝ) 0) ≤
      4 * C_div * (1 / δ + 1) * (N : ℝ) ^ (2 * δ) * ((N : ℝ) / (d : ℝ)) := fun d hd ↦ by
    rcases (Finset.mem_filter.mp hd).2 with ⟨hd1, hdN⟩
    set M : ℕ := N / d; have hM : 1 ≤ M := Nat.div_pos hdN hd1
    have hMN : M ≤ N := Nat.div_le_self N d
    set q : ℤ := h / (d : ℤ)
    let P₁ : ℕ → ℕ → Prop := fun u v ↦ (r₁ : ZMod u) * (v : ZMod u) + (c₁ q : ZMod u) = 0
    let P₂ : ℕ → ℕ → Prop := fun u v ↦ (r₂ N : ZMod v) * (u : ZMod v) + (c₂ q : ZMod v) = 0
    have hpt : (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ (Finset.Icc 1 M).filter (Nat.Coprime u),
          @ite ℝ (∃ m : ℤ, L u v N q = (m : ℝ)) (Classical.propDecidable _) (1 : ℝ) 0) ≤
        (∑ u ∈ Finset.Icc 1 M, (((Finset.Icc 1 M).filter (P₁ u)).card : ℝ)) +
        (∑ v ∈ Finset.Icc 1 M, (((Finset.Icc 1 M).filter (fun u ↦ P₂ u v)).card : ℝ)) := by
      refine (Finset.sum_le_sum fun u hu ↦
        (Finset.sum_le_sum (g := fun v ↦ (if P₁ u v then (1 : ℝ) else 0) +
            (if P₂ u v then (1 : ℝ) else 0)) fun v hv ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
            positivity)).trans_eq ?_
      · rcases Finset.mem_filter.mp hv with ⟨hv_icc, hcop⟩
        by_cases hm : ∃ m : ℤ, L u v N q = (m : ℝ)
        · rw [ite_eq_left hm]
          rcases h_branch (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hv_icc).1 hcop q hm with
            hP₁ | hP₂
          · rw [ite_eq_left hP₁]; linarith [(by positivity : 0 ≤ if P₂ u v then (1 : ℝ) else 0)]
          · rw [ite_eq_left hP₂]; linarith [(by positivity : 0 ≤ if P₁ u v then (1 : ℝ) else 0)]
        · rw [ite_eq_right hm]; positivity
      · simp_rw [Finset.sum_add_distrib]; congr 1
        · exact Finset.sum_congr rfl fun u _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hb1 := sum_linear_zmod_Icc_le hM hMN hr₁_ne (hr₁_le hN) (c₁ q) hC_div hδ htau
    have hb2 := sum_linear_zmod_Icc_le hM hMN (hr₂_ne hN) (hr₂_le hN) (c₂ q) hC_div hδ htau
    have hM_le_div : (M : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr hd1)).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
    exact hpt.trans (((add_le_add hb1 hb2).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hM_le_div (by positivity)))
  have hsum_d : (∑ d ∈ D, (N : ℝ) / (d : ℝ)) ≤ (1 / δ + 1) * (N : ℝ) ^ ((1 : ℝ) + δ) := by
    have h1 : (∑ d ∈ D, (N : ℝ) / (d : ℝ)) ≤ (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hd).2)
        fun _ _ _ ↦ by positivity).trans_eq (Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _)
    have hharm := (Nat.sum_Icc_inv_le_log_add_one hN).trans (log_add_one_le_mul_rpow hN1 hδ)
    exact (h1.trans (mul_le_mul_of_nonneg_left hharm hN_pos.le)).trans_eq
      (by rw [Real.rpow_add hN_pos, Real.rpow_one]; ring)
  calc (∑ d ∈ D, _)
      ≤ 4 * C_div * (1 / δ + 1) * (N : ℝ) ^ (2 * δ) * ∑ d ∈ D, (N : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hd_bound
    _ ≤ 4 * C_div * (1 / δ + 1) * (N : ℝ) ^ (2 * δ) * ((1 / δ + 1) * (N : ℝ) ^ ((1 : ℝ) + δ)) :=
          mul_le_mul_of_nonneg_left hsum_d (by positivity)
    _ = 4 * C_div * (1 / δ + 1) ^ 2 * (N : ℝ) ^ ((1 : ℝ) + ε) := by
          rw [show (N : ℝ) ^ ((1 : ℝ) + ε) = (N : ℝ) ^ (2 * δ) * (N : ℝ) ^ ((1 : ℝ) + δ) by
            rw [← Real.rpow_add hN_pos]; congr 1; dsimp [δ]; ring]; ring

/-- Upper bound on the integer lower-endpoint congruence sum without the $V \ge U$ filter for
the additive progression: $\sum_{d \mid h,\, d \le N} \sum_{1 \le u, v \le N/d,\, (u, v) = 1}
\mathbf{1}_{\mathbb{Z}}(U) \ll_\varepsilon N^{1 + \varepsilon}$. -/
theorem addIntegerEndpoint_sum_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      (∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N), ∑ u ∈ Finset.Icc 1 (N / d),
        ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
          @ite ℝ (∃ m : ℤ, addLowerU u v N (h / (d : ℤ)) = (m : ℝ))
            (Classical.propDecidable _) (1 : ℝ) 0) ≤ C * (N : ℝ) ^ ((1 : ℝ) + ε) :=
  integerEndpoint_sum_le_of_branch addLowerU 1 (fun N ↦ (N : ℤ)) (fun q ↦ -q) (fun q ↦ -q)
    (by decide) (fun hN ↦ by simpa using hN) (fun {N} hN ↦ by exact_mod_cast (by omega : N ≠ 0))
    (fun {N} _ ↦ by simp)
    (fun hu hv hcop q hm ↦ by simpa using addLowerU_eq_intCast_imp hu hv hcop q hm)

/-- Upper bound on the integer lower-endpoint congruence sum without the $V_- \ge U_-$ filter
for the difference progression:
$\sum_{d \mid h,\, d \le N} \sum_{1 \le u, v \le N/d,\, (u, v) = 1} \mathbf{1}_{\mathbb{Z}}(U_-)
\ll_\varepsilon N^{1 + \varepsilon}$. -/
theorem diffIntegerEndpoint_sum_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      (∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N), ∑ u ∈ Finset.Icc 1 (N / d),
        ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
          @ite ℝ (∃ m : ℤ, diffLowerU u v N (h / (d : ℤ)) = (m : ℝ))
            (Classical.propDecidable _) (1 : ℝ) 0) ≤ C * (N : ℝ) ^ ((1 : ℝ) + ε) :=
  integerEndpoint_sum_le_of_branch diffLowerU 1 (fun _ ↦ -1) (fun q ↦ q) (fun q ↦ q)
    (by decide) (fun hN ↦ by simpa using hN) (fun _ ↦ by decide) (fun hN ↦ by simpa using hN)
    (fun hu hv hcop q hm ↦ by simpa using diffLowerU_eq_intCast_imp hu hv hcop q hm)

/-- Upper bound on the integer lower-endpoint boundary sum in the additive progression error
term: $\sum_{d \mid h,\, d \le N} \sum_{1 \le u, v \le N/d,\, (u, v) = 1}
\mathbf{1}_{\mathbb{Z}}(U)\,\mathbf{1}_{V \ge U} \ll_\varepsilon N^{1 + \varepsilon}$. -/
theorem addIntegerLowerBound_sum_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      (∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N), ∑ u ∈ Finset.Icc 1 (N / d),
        ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
          @ite ℝ (addLowerU u v N (h / (d : ℤ)) ≤ addUpperV u v N (h / (d : ℤ)) ∧
            ∃ m : ℤ, addLowerU u v N (h / (d : ℤ)) = (m : ℝ))
            (Classical.propDecidable _) (1 : ℝ) 0) ≤ C * (N : ℝ) ^ ((1 : ℝ) + ε) := by
  intro ε hε; obtain ⟨C, hC, hbound⟩ := addIntegerEndpoint_sum_le ε hε
  refine ⟨C, hC, fun h hh N hN ↦ (Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun u _ ↦
    Finset.sum_le_sum fun v _ ↦ by
      by_cases h1 : addLowerU u v N (h / (d : ℤ)) ≤ addUpperV u v N (h / (d : ℤ)) <;>
        by_cases h2 : ∃ m : ℤ, addLowerU u v N (h / (d : ℤ)) = (m : ℝ) <;> simp [h1, h2]).trans
    (hbound h hh N hN)⟩

/-- Upper bound on the integer lower-endpoint boundary sum in the difference progression error
term: $\sum_{d \mid h,\, d \le N} \sum_{1 \le u, v \le N/d,\, (u, v) = 1}
\mathbf{1}_{\mathbb{Z}}(U_-)\,\mathbf{1}_{V_- \ge U_-} \ll_\varepsilon N^{1 + \varepsilon}$. -/
theorem diffIntegerLowerBound_sum_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      (∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N), ∑ u ∈ Finset.Icc 1 (N / d),
        ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
          @ite ℝ (diffLowerU u v N (h / (d : ℤ)) ≤ diffUpperV u v N (h / (d : ℤ)) ∧
            ∃ m : ℤ, diffLowerU u v N (h / (d : ℤ)) = (m : ℝ))
            (Classical.propDecidable _) (1 : ℝ) 0) ≤ C * (N : ℝ) ^ ((1 : ℝ) + ε) := by
  intro ε hε; obtain ⟨C, hC, hbound⟩ := diffIntegerEndpoint_sum_le ε hε
  refine ⟨C, hC, fun h hh N hN ↦ (Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun u _ ↦
    Finset.sum_le_sum fun v _ ↦ by
      by_cases h1 : diffLowerU u v N (h / (d : ℤ)) ≤ diffUpperV u v N (h / (d : ℤ)) <;>
        by_cases h2 : ∃ m : ℤ, diffLowerU u v N (h / (d : ℤ)) = (m : ℝ) <;> simp [h1, h2]).trans
    (hbound h hh N hN)⟩

/-! ### Shared Fourier Decomposition and Remainder Estimates for Sawtooth Sums -/

private lemma natCast_pow_rpow (N k : ℕ) (δ : ℝ) :
    (((N : ℝ) ^ k) ^ δ) = (N : ℝ) ^ ((k : ℝ) * δ) := by
  rw [← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg N)]

private lemma isUnit_intCast_zmod_iff (v : ℤ) (u : ℕ) :
    IsUnit (v : ZMod u) ↔ Nat.Coprime v.natAbs u := by
  rcases Int.natAbs_eq v with h | h
  · rw [h, Int.natAbs_natCast, Int.cast_natCast, ZMod.isUnit_iff_coprime]
  · rw [h, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast,
      IsUnit.neg_iff, ZMod.isUnit_iff_coprime]

private lemma zmod_intCast_inv_mul {v : ℤ} {u : ℕ} (hcop : Nat.Coprime v.natAbs u) :
    (v : ZMod u)⁻¹ * (v : ZMod u) = 1 := by
  rcases (isUnit_intCast_zmod_iff v u).mpr hcop with ⟨x, hx⟩; rw [← hx]; simp

private lemma isUnit_zmod_inv_of_coprime {v : ℤ} {u : ℕ} (hcop : Nat.Coprime v.natAbs u) :
    IsUnit (v : ZMod u)⁻¹ :=
  ⟨⟨(v : ZMod u)⁻¹, (v : ZMod u), zmod_intCast_inv_mul hcop,
    by rw [mul_comm]; exact zmod_intCast_inv_mul hcop⟩, rfl⟩

private lemma mem_erase_zero_Icc_floor_pow {N : ℕ} {s r₂ : ℤ}
    (hs : s ∈ (Finset.Icc (-⌊(N : ℝ) ^ 100⌋) ⌊(N : ℝ) ^ 100⌋).erase 0)
    (hr₂ : r₂ ≠ 0) (hr₂_le : r₂.natAbs ≤ N ^ 10) :
    s * r₂ ≠ 0 ∧ (s * r₂).natAbs ≤ N ^ 110 := by
  rcases Finset.mem_erase.mp hs with ⟨hs_ne, hs_icc⟩
  rw [Finset.mem_Icc, show ⌊(N : ℝ) ^ 100⌋ = ((N ^ 100 : ℕ) : ℤ) from by
    rw [← show ((N ^ 100 : ℕ) : ℝ) = (N : ℝ) ^ 100 from by push_cast; ring,
      Int.floor_natCast]] at hs_icc
  refine ⟨mul_ne_zero hs_ne hr₂, ?_⟩
  rw [Int.natAbs_mul]
  exact (Nat.mul_le_mul (by omega : s.natAbs ≤ N ^ 100) hr₂_le).trans_eq (by rw [← pow_add])

private lemma distInt_div_natCast_ge_inv {t : ℤ} {u : ℕ} (hu : 1 ≤ u) (hdvd : ¬ ((u : ℤ) ∣ t)) :
    1 / (u : ℝ) ≤ Real.distInt ((t : ℝ) / (u : ℝ)) := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((t : ℝ) / (u : ℝ))
  rw [hm, show (t : ℝ) / (u : ℝ) - (m : ℝ) = ((t : ℝ) - (m : ℝ) * (u : ℝ)) / (u : ℝ) by
    field_simp [hu_pos.ne'], abs_div, abs_of_pos hu_pos]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Int.one_le_abs (fun h ↦ hdvd ⟨m, by linarith⟩)) hu_pos.le

private lemma sawtooth_rem_le {u : ℕ} (hu : 1 ≤ u) {Q : ℝ} (hQ : 0 < Q)
    (r₁ r₂ v : ℤ) (hcop : Nat.Coprime v.natAbs u) :
    (if Real.distInt (((r₁ : ℝ) + (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ)) = 0 then
        (1 : ℝ)
      else min 1 (1 / (Q * Real.distInt (((r₁ : ℝ) +
        (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ))))) ≤
      (if (r₁ : ZMod u) * (v : ZMod u) + (r₂ : ZMod u) = 0 then (1 : ℝ) else 0) + (u : ℝ) / Q := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  by_cases hcongr : (r₁ : ZMod u) * (v : ZMod u) + (r₂ : ZMod u) = 0
  · rw [ite_eq_left hcongr]
    have h1 : (if Real.distInt (((r₁ : ℝ) + (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ)) = 0
        then (1 : ℝ) else min 1 (1 / (Q * Real.distInt (((r₁ : ℝ) +
          (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ))))) ≤ 1 := by
      split_ifs <;> [exact le_rfl; exact min_le_left _ _]
    linarith [(by positivity : (0 : ℝ) ≤ (u : ℝ) / Q)]
  · rw [ite_eq_right hcongr, zero_add]
    set t : ℤ := r₁ + r₂ * (((v : ZMod u)⁻¹).val : ℤ)
    have htheta : ((r₁ : ℝ) + (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ) =
        (t : ℝ) / (u : ℝ) := by dsimp [t]; push_cast; ring
    have hdvd : ¬ ((u : ℤ) ∣ t) := fun hd ↦ hcongr <| by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd t u).mpr hd
      have : NeZero u := ⟨by omega⟩
      have hz' : (r₁ : ZMod u) + (r₂ : ZMod u) * (v : ZMod u)⁻¹ = 0 := by
        dsimp [t] at hz; push_cast at hz; rwa [ZMod.natCast_zmod_val] at hz
      rw [show (r₁ : ZMod u) * (v : ZMod u) + (r₂ : ZMod u) =
          ((r₁ : ZMod u) + (r₂ : ZMod u) * (v : ZMod u)⁻¹) * (v : ZMod u) by
        rw [add_mul, mul_assoc, zmod_intCast_inv_mul hcop, mul_one], hz', zero_mul]
    have hdist_ge := distInt_div_natCast_ge_inv hu hdvd
    rw [htheta, ite_eq_right (lt_of_lt_of_le (by positivity) hdist_ge).ne']
    refine (min_le_right _ _).trans ((one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hdist_ge hQ.le)).trans_eq ?_)
    field_simp [hQ.ne', hu_pos.ne']

private lemma sum_erase_zero_inv_abs_le (N : ℕ) (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    (∑ s ∈ (Finset.Icc (-⌊(N : ℝ) ^ 100⌋) ⌊(N : ℝ) ^ 100⌋).erase 0,
        1 / (2 * Real.pi * |(s : ℝ)|)) ≤
      (100 / Real.pi) * (1 / δ + 1) * (N : ℝ) ^ δ := by
  set K : ℕ := N ^ 100
  have hfl : ⌊(N : ℝ) ^ 100⌋ = (K : ℤ) := by
    rw [← show ((K : ℕ) : ℝ) = (N : ℝ) ^ 100 from by dsimp [K]; push_cast; ring, Int.floor_natCast]
  have hsplit : (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0 =
      (Finset.Icc 1 K).image (Nat.cast : ℕ → ℤ) ∪
        (Finset.Icc 1 K).image (fun k : ℕ ↦ -(k : ℤ)) := by
    ext s; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨hs0, _, _⟩ ↦ ?_, ?_⟩
    · rcases lt_or_gt_of_ne hs0 with _ | _
      · exact Or.inr ⟨s.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inl ⟨s.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨_, ⟨_, _⟩, rfl⟩ | ⟨_, ⟨_, _⟩, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
  have hdisj : Disjoint ((Finset.Icc 1 K).image (Nat.cast : ℕ → ℤ))
      ((Finset.Icc 1 K).image (fun k : ℕ ↦ -(k : ℤ))) := by
    rw [Finset.disjoint_left]; intro s hs1 hs2
    rcases Finset.mem_image.mp hs1 with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hs2 with ⟨k₂, hk₂, _⟩
    rw [Finset.mem_Icc] at hk₁ hk₂; omega
  have hsum_pos : (∑ k ∈ Finset.Icc 1 K, 1 / (2 * Real.pi * |((k : ℤ) : ℝ)|)) ≤
      (50 / Real.pi) * (1 / δ + 1) * (N : ℝ) ^ δ := by
    have hcongr : (∑ k ∈ Finset.Icc 1 K, 1 / (2 * Real.pi * |((k : ℤ) : ℝ)|)) =
        (1 / (2 * Real.pi)) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Int.cast_natCast, abs_of_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1),
        inv_eq_one_div]; ring
    have hlogK : Real.log (K : ℝ) + 1 ≤ 100 * (Real.log (N : ℝ) + 1) := by
      rw [show (K : ℝ) = (N : ℝ) ^ (100 : ℕ) from by dsimp [K]; push_cast; rfl, Real.log_pow]
      push_cast; linarith
    have hlogN := log_add_one_le_mul_rpow (by exact_mod_cast hN : (1 : ℝ) ≤ N) hδ
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    rw [hcongr]
    exact (mul_le_mul_of_nonneg_left ((Nat.sum_Icc_inv_le_log_add_one (one_le_pow₀ hN)).trans
      (hlogK.trans (mul_le_mul_of_nonneg_left hlogN (by norm_num)))) (by positivity)).trans_eq
      (by ring)
  have hsum_neg : (∑ k ∈ Finset.Icc 1 K, 1 / (2 * Real.pi * |((-(k : ℤ) : ℤ) : ℝ)|)) ≤
      (50 / Real.pi) * (1 / δ + 1) * (N : ℝ) ^ δ := by
    rwa [show (∑ k ∈ Finset.Icc 1 K, 1 / (2 * Real.pi * |((-(k : ℤ) : ℤ) : ℝ)|)) =
      ∑ k ∈ Finset.Icc 1 K, 1 / (2 * Real.pi * |((k : ℤ) : ℝ)|) from
        Finset.sum_congr rfl fun k _ ↦ by push_cast; rw [abs_neg]]
  rw [hfl, hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective (neg_inj.mp h))]
  exact (add_le_add hsum_pos hsum_neg).trans_eq (by ring)

private lemma sum_sawtooth_fourier_core
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N) (a b : ℕ → ℤ)
    {K : ℝ} (_hK : 0 ≤ K) (hcard : ∀ u ∈ Finset.Icc 1 M, ((Finset.Icc (a u) (b u)).card : ℝ) ≤ K)
    {r₁ r₂ : ℤ} (hr₁_ne : r₁ ≠ 0) (hr₁_le : r₁.natAbs ≤ N ^ 10)
    {C_div δ : ℝ} (hC_div : 0 < C_div) (hδ : 0 < δ)
    (htau : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ δ)
    {B_main : ℝ} (hB_main : 0 ≤ B_main)
    (hmain : ∀ s ∈ (Finset.Icc (-⌊(N : ℝ) ^ 100⌋) ⌊(N : ℝ) ^ 100⌋).erase 0,
      (∑ u ∈ Finset.Icc 1 M,
        ‖∑ v ∈ (Finset.Icc (a u) (b u)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
          CircleMethod.stdExp
            (((s * r₂ : ℤ) : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / (u : ℝ))‖) ≤ B_main) :
    |∑ u ∈ Finset.Icc 1 M,
        ∑ v ∈ (Finset.Icc (a u) (b u)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
          sawtooth (((r₁ : ℝ) + (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ))| ≤
      (100 / Real.pi) * (1 / δ + 1) * (N : ℝ) ^ δ * B_main +
        4 * K * C_div * (1 / δ + 1) * (N : ℝ) ^ (11 * δ) +
        4 * (M : ℝ) + 4 * (M : ℝ) ^ 2 * K / (N : ℝ) ^ 100 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set Q : ℝ := (N : ℝ) ^ 100
  have hQ : 1 ≤ Q := one_le_pow₀ hN1
  have hQ_pos : 0 < Q := by positivity
  let V : ℕ → Finset ℤ := fun u ↦ (Finset.Icc (a u) (b u)).filter (fun v ↦ Nat.Coprime v.natAbs u)
  let θ : ℕ → ℤ → ℝ := fun u v ↦ ((r₁ : ℝ) + (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ)
  let F : ℕ → ℤ → ℂ := fun u v ↦ -(∑ s ∈ (Finset.Icc (-⌊Q⌋) ⌊Q⌋).erase 0,
    CircleMethod.stdExp (θ u v * s) / (2 * Real.pi * Complex.I * s))
  let R_rem : ℕ → ℤ → ℝ := fun u v ↦
    if Real.distInt (θ u v) = 0 then (1 : ℝ) else min 1 (1 / (Q * Real.distInt (θ u v)))
  have htri : |∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, sawtooth (θ u v)| ≤
      ‖∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, F u v‖ +
      4 * ∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, R_rem u v := by
    have hcast : |∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, sawtooth (θ u v)| =
        ‖∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, (sawtooth (θ u v) : ℂ)‖ := by
      symm; simp_rw [← Complex.ofReal_sum]; rw [Complex.norm_real, Real.norm_eq_abs]
    have hdecomp : (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, (sawtooth (θ u v) : ℂ)) =
        (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, F u v) +
        (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, ((sawtooth (θ u v) : ℂ) - F u v)) := by
      simp_rw [← Finset.sum_add_distrib, add_sub_cancel]
    have hrem_sum : ‖∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, ((sawtooth (θ u v) : ℂ) - F u v)‖ ≤
        4 * ∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, R_rem u v := by
      rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ sawtooth_fourier_approx Q hQ _)
    rw [hcast, hdecomp]; exact (norm_add_le _ _).trans (add_le_add le_rfl hrem_sum)
  have hF_bound : ‖∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, F u v‖ ≤
      (100 / Real.pi) * (1 / δ + 1) * (N : ℝ) ^ δ * B_main := by
    have hswap : (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, F u v) =
        - ∑ s ∈ (Finset.Icc (-⌊Q⌋) ⌊Q⌋).erase 0, ∑ u ∈ Finset.Icc 1 M,
            (CircleMethod.stdExp (((s : ℝ) * r₁) / (u : ℝ)) / (2 * Real.pi * Complex.I * s)) *
            ∑ v ∈ V u, CircleMethod.stdExp
              (((s * r₂ : ℤ) : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / (u : ℝ)) := by
      simp only [F, Finset.sum_neg_distrib]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [show θ u v * s = ((s : ℝ) * r₁) / (u : ℝ) +
          ((s * r₂ : ℤ) : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / (u : ℝ) from by
          dsimp [θ]; push_cast; ring, CircleMethod.stdExp_add]; ring
    rw [hswap, norm_neg]
    have hs_bound : ∀ s ∈ (Finset.Icc (-⌊Q⌋) ⌊Q⌋).erase 0,
        ‖∑ u ∈ Finset.Icc 1 M,
            (CircleMethod.stdExp (((s : ℝ) * r₁) / (u : ℝ)) / (2 * Real.pi * Complex.I * s)) *
            ∑ v ∈ V u, CircleMethod.stdExp
              (((s * r₂ : ℤ) : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / (u : ℝ))‖ ≤
          (1 / (2 * Real.pi * |(s : ℝ)|)) * B_main := fun s hs ↦ by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)).trans
        ((Finset.mul_sum _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_left (hmain s hs) (by positivity)))
      have hden : 2 * Real.pi * Complex.I * (s : ℂ) =
          (((2 * Real.pi * (s : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [norm_mul, norm_div, CircleMethod.norm_stdExp, hden, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_I, mul_one, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hs_bound)).trans
      ((Finset.sum_mul _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right (sum_erase_zero_inv_abs_le N hN hδ) hB_main))
  have hrem_bound : 4 * (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, R_rem u v) ≤
      4 * K * C_div * (1 / δ + 1) * (N : ℝ) ^ (11 * δ) +
        4 * (M : ℝ) + 4 * (M : ℝ) ^ 2 * K / Q := by
    have hu_rem : ∀ u ∈ Finset.Icc 1 M, (∑ v ∈ V u, R_rem u v) ≤
        K * ((Nat.gcd r₁.natAbs u : ℝ) / (u : ℝ)) + (1 + K * (M : ℝ) / Q) := fun u hu ↦ by
      rcases Finset.mem_Icc.mp hu with ⟨hu1, huM⟩
      have h1 : (∑ v ∈ V u, R_rem u v) ≤
          (∑ v ∈ V u, if (r₁ : ZMod u) * (v : ZMod u) + (r₂ : ZMod u) = 0 then (1 : ℝ) else 0) +
          (∑ _v ∈ V u, (u : ℝ) / Q) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun v hv ↦
          sawtooth_rem_le hu1 hQ_pos r₁ r₂ v (Finset.mem_filter.mp hv).2
      have hcongr_le :
          (∑ v ∈ V u, if (r₁ : ZMod u) * (v : ZMod u) + (r₂ : ZMod u) = 0 then (1 : ℝ) else 0) ≤
            K * ((Nat.gcd r₁.natAbs u : ℝ) / (u : ℝ)) + 1 := by
        have hsub : (∑ v ∈ V u, if (r₁ : ZMod u) * (v : ZMod u) + (r₂ : ZMod u) = 0 then (1 : ℝ)
            else 0) ≤ ∑ v ∈ Finset.Icc (a u) (b u),
              if (r₁ : ZMod u) * (v : ZMod u) + (r₂ : ZMod u) = 0 then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
        nth_rw 2 [← Finset.sum_filter] at hsub; rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsub
        have hraw := card_filter_linear_zmod_raw_le hu1 (a u) (b u) r₁ r₂
        have hmul_le : ((Finset.Icc (a u) (b u)).card : ℝ) * (Nat.gcd r₁.natAbs u : ℝ) / (u : ℝ) ≤
            K * ((Nat.gcd r₁.natAbs u : ℝ) / (u : ℝ)) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (hcard u hu) (by positivity)
        linarith
      have htail_le : (∑ _v ∈ V u, (u : ℝ) / Q) ≤ K * (M : ℝ) / Q := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : ((V u).card : ℝ) ≤ K :=
          (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (hcard u hu)
        have huR : (u : ℝ) ≤ M := by exact_mod_cast huM
        exact (by gcongr : ((V u).card : ℝ) * ((u : ℝ) / Q) ≤ K * ((M : ℝ) / Q)).trans_eq (by ring)
      linarith
    have htau_r1 : (r₁.natAbs.divisors.card : ℝ) ≤ C_div * (N : ℝ) ^ (10 * δ) :=
      (htau r₁.natAbs).trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast hr₁_le : (r₁.natAbs : ℝ) ≤ (N : ℝ) ^ 10) hδ.le).trans_eq
        (by rw [natCast_pow_rpow]; norm_num)) hC_div.le)
    have hlogM_le : Real.log (M : ℝ) + 1 ≤ (1 / δ + 1) * (N : ℝ) ^ δ := by
      linarith [Real.log_le_log hM_pos (by exact_mod_cast hMN : (M : ℝ) ≤ N),
        log_add_one_le_mul_rpow hN1 hδ]
    have hfirst_sum : 4 * K * (∑ u ∈ Finset.Icc 1 M, (Nat.gcd r₁.natAbs u : ℝ) / (u : ℝ)) ≤
        4 * K * C_div * (1 / δ + 1) * (N : ℝ) ^ (11 * δ) :=
      (mul_le_mul_of_nonneg_left ((sum_Icc_gcd_div_le hM hr₁_ne).trans
        (mul_le_mul htau_r1 hlogM_le (by positivity) (by positivity))) (by positivity)).trans_eq
        (by rw [show (N : ℝ) ^ (11 * δ) = (N : ℝ) ^ (10 * δ) * (N : ℝ) ^ δ from by
          rw [← Real.rpow_add hN_pos, show 10 * δ + δ = 11 * δ by ring]]; ring)
    have hsum_all : (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ V u, R_rem u v) ≤
        K * (∑ u ∈ Finset.Icc 1 M, (Nat.gcd r₁.natAbs u : ℝ) / (u : ℝ)) +
          (M : ℝ) * (1 + K * (M : ℝ) / Q) :=
      (Finset.sum_le_sum hu_rem).trans_eq <| by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]
    linarith [show 4 * ((M : ℝ) * (1 + K * (M : ℝ) / Q)) =
      4 * (M : ℝ) + 4 * (M : ℝ) ^ 2 * K / Q by ring]
  linarith [htri, hF_bound, hrem_bound]

/-! ### Lemma 6.3: Incomplete Modular-Inverse Sawtooth Sums -/

private lemma sum_incompleteKloosterman_cauchy_schwarz
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (a b : ℕ → ℤ) (hab : ∀ u ∈ Finset.Icc 1 M, (Finset.Icc (a u) (b u)).card ≤ M)
    {m : ℤ} (hm_ne : m ≠ 0) (hm_le : m.natAbs ≤ N ^ 110)
    {C_kloo C_gcd δ : ℝ} (hC_kloo : 0 < C_kloo) (hC_gcd : 0 < C_gcd) (hδ : 0 < δ)
    (hkloo : ∀ N' u : ℕ, 1 ≤ N' → 1 ≤ u → u ≤ N' ^ 10 →
      ∀ r : ℤ, r ≠ 0 → r.natAbs ≤ N' ^ 10 → ∀ a' b' : ℤ,
        ‖∑ v ∈ (Finset.Icc a' b').filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
          CircleMethod.stdExp ((r : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / u)‖ ≤
          C_kloo * (N' : ℝ) ^ δ * (Real.sqrt (Nat.gcd r.natAbs u) / Real.sqrt u) *
            (((Finset.Icc a' b').card : ℝ) + (u : ℝ) * Real.log u))
    (hgcd : ∀ r : ℤ, r ≠ 0 → ∀ M' : ℝ, 1 ≤ M' →
      ∑ u ∈ Finset.Icc 1 ⌊M'⌋₊, (Nat.gcd u r.natAbs : ℝ) ≤ C_gcd * M' * (r.natAbs : ℝ) ^ δ) :
    (∑ u ∈ Finset.Icc 1 M,
        ‖∑ v ∈ (Finset.Icc (a u) (b u)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
          CircleMethod.stdExp ((m : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / (u : ℝ))‖) ≤
      (C_kloo * (1 / δ + 1) * Real.sqrt (C_gcd * (1 / δ + 1))) *
        (N : ℝ) ^ ((135 / 2 : ℝ) * δ) * (M : ℝ) ^ ((3 : ℝ) / 2) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlogN_le := log_add_one_le_mul_rpow hN1 hδ
  have hterm : ∀ u ∈ Finset.Icc 1 M,
      ‖∑ v ∈ (Finset.Icc (a u) (b u)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
          CircleMethod.stdExp ((m : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / (u : ℝ))‖ ≤
        (C_kloo * (1 / δ + 1) * (N : ℝ) ^ (12 * δ) * (M : ℝ)) *
          (Real.sqrt (Nat.gcd m.natAbs u) / Real.sqrt u) := fun u hu ↦ by
    rcases Finset.mem_Icc.mp hu with ⟨hu1, huM⟩
    have huN10 : u ≤ (N ^ 11) ^ 10 :=
      (huM.trans hMN).trans ((Nat.le_self_pow (by decide : 110 ≠ 0) N).trans_eq (by rw [← pow_mul]))
    have hk := hkloo (N ^ 11) u (one_le_pow₀ hN) hu1 huN10 m hm_ne
      (hm_le.trans_eq (by rw [← pow_mul])) (a u) (b u)
    rw [Nat.cast_pow, natCast_pow_rpow, show ((11 : ℕ) : ℝ) * δ = 11 * δ by norm_num] at hk
    have hcard_u : ((Finset.Icc (a u) (b u)).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hab u hu
    have hu_leR : (u : ℝ) ≤ (M : ℝ) := by exact_mod_cast huM
    have hlog_u_le :=
      Real.log_le_log (Nat.cast_pos.mpr hu1) (by exact_mod_cast huM.trans hMN : (u : ℝ) ≤ N)
    have hbracket : ((Finset.Icc (a u) (b u)).card : ℝ) + (u : ℝ) * Real.log (u : ℝ) ≤
        (1 / δ + 1) * (N : ℝ) ^ δ * (M : ℝ) := by
      have h2 := mul_le_mul hu_leR hlog_u_le (Real.log_natCast_nonneg u) hM_nn
      calc _ ≤ (M : ℝ) * (Real.log (N : ℝ) + 1) := by linarith
        _ ≤ (M : ℝ) * ((1 / δ + 1) * (N : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hlogN_le hM_nn
        _ = (1 / δ + 1) * (N : ℝ) ^ δ * (M : ℝ) := by ring
    refine (hk.trans (mul_le_mul_of_nonneg_left hbracket (by positivity))).trans_eq ?_
    rw [show (N : ℝ) ^ (12 * δ) = (N : ℝ) ^ (11 * δ) * (N : ℝ) ^ δ from by
      rw [← Real.rpow_add hN_pos, show 11 * δ + δ = 12 * δ by ring]]; ring
  set S_cs : ℝ := ∑ u ∈ Finset.Icc 1 M, Real.sqrt (Nat.gcd m.natAbs u) / Real.sqrt u
  have hcs : S_cs ^ 2 ≤
      (∑ u ∈ Finset.Icc 1 M, (Nat.gcd u m.natAbs : ℝ)) * (∑ u ∈ Finset.Icc 1 M, (u : ℝ)⁻¹) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M)
      (fun u ↦ Real.sqrt (Nat.gcd m.natAbs u)) (fun u ↦ 1 / Real.sqrt u)
    rw [show ∑ u ∈ Finset.Icc 1 M, Real.sqrt (Nat.gcd m.natAbs u) * (1 / Real.sqrt u) = S_cs from
      Finset.sum_congr rfl fun u _ ↦ (div_eq_mul_one_div _ _).symm,
      show (∑ u ∈ Finset.Icc 1 M, (Real.sqrt (Nat.gcd m.natAbs u)) ^ 2) =
        ∑ u ∈ Finset.Icc 1 M, (Nat.gcd u m.natAbs : ℝ) from Finset.sum_congr rfl fun u _ ↦ by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.gcd_comm],
      show (∑ u ∈ Finset.Icc 1 M, (1 / Real.sqrt u) ^ 2) = ∑ u ∈ Finset.Icc 1 M, (u : ℝ)⁻¹ from
        Finset.sum_congr rfl fun u _ ↦ by
          rw [one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg u)]] at h1
    exact h1
  have hsum_gcd_le : (∑ u ∈ Finset.Icc 1 M, (Nat.gcd u m.natAbs : ℝ)) ≤
      C_gcd * (N : ℝ) ^ (110 * δ) * (M : ℝ) := by
    have h1 := hgcd m hm_ne (M : ℝ) (by exact_mod_cast hM); rw [Nat.floor_natCast M] at h1
    have hm_rpow : (m.natAbs : ℝ) ^ δ ≤ (N : ℝ) ^ (110 * δ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast hm_le : (m.natAbs : ℝ) ≤ (N : ℝ) ^ 110) hδ.le).trans_eq
        (by rw [natCast_pow_rpow]; norm_num)
    linarith [mul_le_mul_of_nonneg_left hm_rpow (by positivity : 0 ≤ C_gcd * (M : ℝ))]
  have hsum_inv_le : ∑ u ∈ Finset.Icc 1 M, (u : ℝ)⁻¹ ≤ (1 / δ + 1) * (N : ℝ) ^ δ := by
    have hlogM := Real.log_le_log hM_pos (by exact_mod_cast hMN : (M : ℝ) ≤ N)
    linarith [Nat.sum_Icc_inv_le_log_add_one hM]
  have hcs_sq : S_cs ^ 2 ≤ (C_gcd * (1 / δ + 1)) * (N : ℝ) ^ (111 * δ) * (M : ℝ) := by
    refine (hcs.trans (mul_le_mul hsum_gcd_le hsum_inv_le
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))).trans_eq ?_
    rw [show (N : ℝ) ^ (111 * δ) = (N : ℝ) ^ (110 * δ) * (N : ℝ) ^ δ from by
      rw [← Real.rpow_add hN_pos, show 110 * δ + δ = 111 * δ by ring]]; ring
  have hS_cs_le : S_cs ≤
      Real.sqrt (C_gcd * (1 / δ + 1)) * (N : ℝ) ^ ((111 / 2 : ℝ) * δ) * Real.sqrt (M : ℝ) := by
    have h1 := (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity : 0 ≤ S_cs)).symm.trans_le
      (Real.sqrt_le_sqrt hcs_sq)
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show Real.sqrt ((N : ℝ) ^ (111 * δ)) = (N : ℝ) ^ ((111 / 2 : ℝ) * δ) from by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_nn]; congr 1; ring] at h1
  have hM_rpow : (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) ^ ((3 : ℝ) / 2) := by
    nth_rw 1 [← Real.rpow_one (M : ℝ)]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM_pos]; congr 1
    norm_num
  refine ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hS_cs_le (by positivity)).trans_eq ?_)
  rw [← hM_rpow, show (N : ℝ) ^ ((135 / 2 : ℝ) * δ) =
    (N : ℝ) ^ (12 * δ) * (N : ℝ) ^ ((111 / 2 : ℝ) * δ) from by
      rw [← Real.rpow_add hN_pos,
        show 12 * δ + (111 / 2 : ℝ) * δ = (135 / 2 : ℝ) * δ by ring]]; ring

/-- Incomplete modular-inverse sawtooth estimate: for $\varepsilon > 0$,
$1 \le d \le N$, intervals $I_u = [a_u, b_u]$ of length $|I_u| \le N / d$, and nonzero integers
$r_1, r_2 \in [-N^{10}, N^{10}]$,
$\bigl|\sum_{1 \le u \le N/d} \sum_{v \in I_u,\, (u, v) = 1}
\psi((r_1 + r_2 \overline{v}) / u)\bigr| \ll_\varepsilon N^\varepsilon (N / d)^{3/2}$. -/
theorem sum_interval_sawtooth_inv_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ N d : ℕ, 1 ≤ N → 1 ≤ d → d ≤ N → ∀ a b : ℕ → ℤ,
        (∀ u ∈ Finset.Icc 1 (N / d), (Finset.Icc (a u) (b u)).card ≤ N / d) →
        ∀ r₁ r₂ : ℤ, r₁ ≠ 0 → r₂ ≠ 0 → r₁.natAbs ≤ N ^ 10 → r₂.natAbs ≤ N ^ 10 →
          |∑ u ∈ Finset.Icc 1 (N / d),
              ∑ v ∈ (Finset.Icc (a u) (b u)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
                sawtooth (((r₁ : ℝ) + (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ))| ≤
            C * (N : ℝ) ^ ε * ((N : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 2) := by
  intro ε hε; set δ : ℝ := ε / 70; have hδ : 0 < δ := by positivity
  obtain ⟨C_kloo, hC_kloo, hkloo⟩ := norm_incompleteKloostermanSum_le δ hδ
  obtain ⟨C_gcd, hC_gcd, hgcd⟩ := sum_gcd_int_le δ hδ
  obtain ⟨C_div, hC_div, htau⟩ := exists_card_divisors_le_rpow hδ
  set C_main : ℝ :=
    (100 / Real.pi) * (1 / δ + 1) * (C_kloo * (1 / δ + 1) * Real.sqrt (C_gcd * (1 / δ + 1)))
  set C_err : ℝ := 4 * C_div * (1 / δ + 1) + 8
  refine ⟨C_main + C_err, by positivity,
    fun N d hN hd hdN a b hab r₁ r₂ hr₁_ne hr₂_ne hr₁_le hr₂_le ↦ ?_⟩
  set M : ℕ := N / d; have hM : 1 ≤ M := Nat.div_pos hdN hd; have hMN : M ≤ N := Nat.div_le_self N d
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set B_main : ℝ := (C_kloo * (1 / δ + 1) * Real.sqrt (C_gcd * (1 / δ + 1))) *
    (N : ℝ) ^ ((135 / 2 : ℝ) * δ) * (M : ℝ) ^ ((3 : ℝ) / 2)
  have hcore := sum_sawtooth_fourier_core hN hM hMN a b hM_nn
    (fun u hu ↦ by exact_mod_cast hab u hu) hr₁_ne hr₁_le hC_div hδ htau (B_main := B_main)
    (by positivity) fun s hs ↦
      let ⟨hsr_ne, hsr_abs⟩ := mem_erase_zero_Icc_floor_pow hs hr₂_ne hr₂_le
      sum_incompleteKloosterman_cauchy_schwarz hN hM hMN a b hab hsr_ne hsr_abs
        hC_kloo hC_gcd hδ hkloo hgcd
  have hmain_bound : (100 / Real.pi) * (1 / δ + 1) * (N : ℝ) ^ δ * B_main =
      C_main * (N : ℝ) ^ ((137 / 2 : ℝ) * δ) * (M : ℝ) ^ ((3 : ℝ) / 2) := by
    dsimp [B_main, C_main]
    rw [show (N : ℝ) ^ ((137 / 2 : ℝ) * δ) = (N : ℝ) ^ δ * (N : ℝ) ^ ((135 / 2 : ℝ) * δ) from by
      rw [← Real.rpow_add hN_pos, show δ + (135 / 2 : ℝ) * δ = (137 / 2 : ℝ) * δ by ring]]; ring
  have hM_le_rpow : (M : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := by
    nth_rw 1 [← Real.rpow_one (M : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hdiv_pow : 4 * (M : ℝ) ^ 2 * (M : ℝ) / (N : ℝ) ^ 100 ≤ 4 := by
    have hM3 : (M : ℝ) ^ 3 / (N : ℝ) ^ 100 ≤ 1 := (div_le_one (by positivity)).mpr
      ((pow_le_pow_left₀ hM_nn (by exact_mod_cast hMN) 3).trans (pow_le_pow_right₀ hN1 (by decide)))
    linarith [show 4 * (M : ℝ) ^ 2 * (M : ℝ) / (N : ℝ) ^ 100 =
      4 * ((M : ℝ) ^ 3 / (N : ℝ) ^ 100) by ring]
  have herr_all : 4 * (M : ℝ) * C_div * (1 / δ + 1) * (N : ℝ) ^ (11 * δ) + 4 * (M : ℝ) +
      4 * (M : ℝ) ^ 2 * (M : ℝ) / (N : ℝ) ^ 100 ≤
      C_err * (N : ℝ) ^ (11 * δ) * (M : ℝ) ^ ((3 : ℝ) / 2) := by
    have : 4 * C_div * (1 / δ + 1) * (N : ℝ) ^ (11 * δ) * (M : ℝ) ≤
      4 * C_div * (1 / δ + 1) * (N : ℝ) ^ (11 * δ) * (M : ℝ) ^ ((3 : ℝ) / 2) := by gcongr
    dsimp [C_err]; nlinarith [Real.one_le_rpow hM1 (by norm_num : (0 : ℝ) ≤ 3 / 2),
      Real.one_le_rpow hN1 (by positivity : (0 : ℝ) ≤ 11 * δ)]
  have hN_exp1 : (N : ℝ) ^ ((137 / 2 : ℝ) * δ) ≤ (N : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [δ]; linarith)
  have hN_exp2 : (N : ℝ) ^ (11 * δ) ≤ (N : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [δ]; linarith)
  have hM_div_le : (M : ℝ) ^ ((3 : ℝ) / 2) ≤ ((N : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hM_nn
      ((le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast Nat.div_mul_le_self N d))
      (by norm_num)
  calc |∑ u ∈ Finset.Icc 1 M, ∑ v ∈ _, _|
      ≤ C_main * (N : ℝ) ^ ((137 / 2 : ℝ) * δ) * (M : ℝ) ^ ((3 : ℝ) / 2) +
          C_err * (N : ℝ) ^ (11 * δ) * (M : ℝ) ^ ((3 : ℝ) / 2) := by linarith
    _ ≤ C_main * (N : ℝ) ^ ε * ((N : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 2) +
          C_err * (N : ℝ) ^ ε * ((N : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 2) := by gcongr
    _ = (C_main + C_err) * (N : ℝ) ^ ε * ((N : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 2) := by ring

/-! ### Section 8 Errata Counterexample: One-Sided Coefficient Bounds Fail -/

private lemma sawtooth_neg_inv_add_neg_factorial {N u : ℕ} (hu4 : 4 ≤ u) (huN : u ≤ N) (v : ℤ) :
    (1 / 4 : ℝ) ≤ sawtooth ((((-1 : ℤ) : ℝ) + ((-(N.factorial : ℤ) : ℤ) : ℝ) *
      (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ)) := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < u) huN
  have hdiv : ((((-1 : ℤ) : ℝ) + ((-(N.factorial : ℤ) : ℤ) : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) /
      (u : ℝ)) = (-1 / (u : ℝ)) + (((-(k : ℤ) * (((v : ZMod u)⁻¹).val : ℤ)) : ℤ) : ℝ) := by
    have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : (N.factorial : ℝ) = (u : ℝ) * (k : ℝ) := by exact_mod_cast hk
    push_cast [hfac]; field_simp [hu_ne]
  rw [hdiv, sawtooth_add_intCast, sawtooth_def]
  have hu_pos : (0 : ℝ) < u := by positivity
  have hfl : ⌊-1 / (u : ℝ)⌋ = -1 := by
    rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_one, neg_add_cancel]
    refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) hu_pos⟩
    rw [neg_div, neg_le_neg_iff, div_le_one hu_pos]
    linarith [show (4 : ℝ) ≤ u by exact_mod_cast hu4]
  rw [hfl, Int.cast_neg, Int.cast_one]
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
    (by exact_mod_cast hu4 : (4 : ℝ) ≤ u), show -1 / (u : ℝ) - (-1) = 1 - 1 / (u : ℝ) by ring]

private lemma exists_neg_factorial_sawtooth_sum_ge :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ 2 ≤ |∑ u ∈ Finset.Icc 1 N,
        ∑ v ∈ (Finset.Icc (1 : ℤ) (u : ℤ)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
          sawtooth ((((-1 : ℤ) : ℝ) + ((-(N.factorial : ℤ) : ℤ) : ℝ) *
            (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ))| := by
  obtain ⟨c₀, hc₀, N₁, _hN₁, htot⟩ := Nat.exists_totientPartialSum_ge
  set K : ℕ := Nat.ceil (48 / c₀) + 1; set N₀ : ℕ := max N₁ (max 4 K)
  refine ⟨c₀ / 8, by positivity, N₀, le_trans (le_max_left 4 K) (le_max_right N₁ _), fun N hN ↦ ?_⟩
  let V : ℕ → Finset ℤ := fun u ↦ (Finset.Icc 1 (u : ℤ)).filter (fun v ↦ Nat.Coprime v.natAbs u)
  let term : ℕ → ℝ := fun u ↦ ∑ v ∈ V u, sawtooth
    ((((-1 : ℤ) : ℝ) + ((-(N.factorial : ℤ) : ℤ) : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ))
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 3 ∪ Finset.Icc 4 N := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 N) := by
    rw [Finset.disjoint_left]; intro u hu1 hu2; rw [Finset.mem_Icc] at hu1 hu2; omega
  have hhead : -(3 : ℝ) ≤ ∑ u ∈ Finset.Icc 1 3, term u := by
    have hterm_ge : ∀ u ∈ Finset.Icc (1 : ℕ) 3, -(u : ℝ) / 2 ≤ term u := fun u _ ↦ by
      have hcard : ((V u).card : ℝ) ≤ (u : ℝ) := by
        dsimp [V]; exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Int.card_Icc]; omega)
      calc -(u : ℝ) / 2 ≤ ((V u).card : ℝ) * (-(1 / 2 : ℝ)) := by linarith
        _ = ∑ _v ∈ V u, -(1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ term u := Finset.sum_le_sum fun v _ ↦ (abs_le.mp (abs_sawtooth_le_half _)).1
    have hval : ∑ u ∈ Finset.Icc (1 : ℕ) 3, (-(u : ℝ) / 2) = -3 := by
      rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]; norm_num
    linarith [Finset.sum_le_sum hterm_ge]
  have hcard_tot : ∀ u : ℕ, 4 ≤ u → (V u).card = u.totient := fun u hu4 ↦ by
    rw [Nat.totient_eq_card_coprime]; dsimp [V]
    exact (Finset.card_bij (fun (v : ℕ) _ ↦ (v : ℤ))
      (fun v hv ↦ by
        rcases Finset.mem_filter.mp hv with ⟨hvu, hcop⟩; rw [Finset.mem_range] at hvu
        have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hcop; omega
        rw [Finset.mem_filter, Finset.mem_Icc, Int.natAbs_natCast]
        exact ⟨⟨by omega, by omega⟩, Nat.coprime_comm.mp hcop⟩)
      (fun _ _ _ _ h ↦ Nat.cast_injective h)
      (fun z hz ↦ by
        rcases Finset.mem_filter.mp hz with ⟨hz_icc, hcop⟩
        rcases Finset.mem_Icc.mp hz_icc with ⟨hz1, hzu⟩
        have hzu_ne : z ≠ (u : ℤ) := fun h ↦ by subst h; simp at hcop; omega
        exact ⟨z.natAbs, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by simpa [Nat.coprime_comm] using hcop⟩, by omega⟩)).symm
  have htail : (1 / 4 : ℝ) * ((Nat.totientPartialSum N : ℝ) - 4) ≤
      ∑ u ∈ Finset.Icc 4 N, term u := by
    have hsum_tot : ∑ u ∈ Finset.Icc 4 N, (u.totient : ℝ) = (Nat.totientPartialSum N : ℝ) - 4 := by
      rw [Nat.totientPartialSum_def, hsplit, Finset.sum_union hdisj, Nat.cast_add,
        show (∑ u ∈ Finset.Icc 1 3, u.totient : ℕ) = 4 by decide, Nat.cast_sum]; ring
    rw [← hsum_tot, Finset.mul_sum]; refine Finset.sum_le_sum fun u hu ↦ ?_
    rcases Finset.mem_Icc.mp hu with ⟨hu4, huN⟩; dsimp only [term]
    have h1 := Finset.sum_le_sum (s := V u) fun v _ ↦ sawtooth_neg_inv_add_neg_factorial hu4 huN v
    rw [Finset.sum_const, nsmul_eq_mul, hcard_tot u (by omega)] at h1; linarith
  have hN_sq : 48 ≤ c₀ * (N : ℝ) ^ 2 := by
    have hK_le : 48 ≤ (K : ℝ) * c₀ := (div_le_iff₀ hc₀).mp
      (by have := Nat.le_ceil (48 / c₀); dsimp [K]; push_cast; linarith)
    have hK_N : (K : ℝ) ≤ N :=
      by exact_mod_cast (le_trans (le_max_right 4 K) (le_max_right _ _)).trans hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith [mul_le_mul_of_nonneg_right hK_N hc₀.le,
      mul_le_mul_of_nonneg_left hN1 (by positivity : (0 : ℝ) ≤ c₀ * N)]
  have hlow : (c₀ / 8) * (N : ℝ) ^ 2 ≤ ∑ u ∈ Finset.Icc 1 N, term u := by
    rw [hsplit, Finset.sum_union hdisj]; dsimp [term, V] at hhead htail ⊢
    linarith [htot N ((le_max_left _ _).trans hN)]
  exact hlow.trans (le_abs_self _)

/-- Counterexample showing that weakening the two-sided bound $|r_1|, |r_2| \le N^{10}$ to the
one-sided inequality $r_1, r_2 \le N^{10}$ falsifies both the
$O_\varepsilon(N^\varepsilon (N/d)^{3/2})$ and $O_{C_0,\varepsilon}(N^{1+\varepsilon}(1+\sigma)/d)$
modular-inverse sawtooth bounds, witnessed by
$d = 1$, $I_u = [1, u]$, $r_1 = -1$, $r_2 = -N!$, and $\varepsilon = 1 / 4$. -/
theorem not_sum_interval_sawtooth_inv_le_of_le_only :
    (¬ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ N d : ℕ, 1 ≤ N → 1 ≤ d → d ≤ N → ∀ a b : ℕ → ℤ,
        (∀ u ∈ Finset.Icc 1 (N / d), (Finset.Icc (a u) (b u)).card ≤ N / d) →
        ∀ r₁ r₂ : ℤ, r₁ ≠ 0 → r₂ ≠ 0 → r₁ ≤ (N : ℤ) ^ 10 → r₂ ≤ (N : ℤ) ^ 10 →
          |∑ u ∈ Finset.Icc 1 (N / d),
              ∑ v ∈ (Finset.Icc (a u) (b u)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
                sawtooth (((r₁ : ℝ) + (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ))| ≤
            C * (N : ℝ) ^ ε * ((N : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 2)) ∧
    (¬ ∀ C₀ ε : ℝ, 0 ≤ C₀ → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 0 < σ →
      ∀ N d : ℕ, 1 ≤ N → 1 ≤ d → d ≤ N → ∀ a b : ℕ → ℤ,
        (∀ u ∈ Finset.Icc 1 (N / d),
          |((Finset.Icc (a u) (b u)).card : ℝ) - (u : ℝ)| ≤ C₀ * σ) →
        ∀ r₁ r₂ : ℤ, r₁ ≠ 0 → r₂ ≠ 0 → r₁ ≤ (N : ℤ) ^ 10 → r₂ ≤ (N : ℤ) ^ 10 →
          |∑ u ∈ Finset.Icc 1 (N / d),
              ∑ v ∈ (Finset.Icc (a u) (b u)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
                sawtooth (((r₁ : ℝ) + (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ))| ≤
            C * (N : ℝ) ^ (1 + ε) * (1 + σ) / (d : ℝ)) := by
  obtain ⟨c, hc, N₀, hN₀, hlow⟩ := exists_neg_factorial_sawtooth_sum_ge
  have hsetup : ∀ (B : ℝ), 0 < B → ∃ N : ℕ, 1 ≤ N ∧ (-1 : ℤ) ≠ 0 ∧ (-(N.factorial : ℤ)) ≠ 0 ∧
      (-1 : ℤ) ≤ (N : ℤ) ^ 10 ∧ (-(N.factorial : ℤ)) ≤ (N : ℤ) ^ 10 ∧
      (∀ u ∈ Finset.Icc 1 (N / 1), (Finset.Icc (1 : ℤ) (u : ℤ)).card ≤ N / 1) ∧
      (∀ u ∈ Finset.Icc 1 (N / 1), |((Finset.Icc (1 : ℤ) (u : ℤ)).card : ℝ) - (u : ℝ)| ≤ 1 * 1) ∧
      B * (N : ℝ) ^ ((7 : ℝ) / 4) < |∑ u ∈ Finset.Icc 1 (N / 1),
        ∑ v ∈ (Finset.Icc (1 : ℤ) (u : ℤ)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
          sawtooth ((((-1 : ℤ) : ℝ) + ((-(N.factorial : ℤ) : ℤ) : ℝ) *
            (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ))| := fun B hB ↦ by
    set K : ℕ := Nat.ceil (B / c) + 1; set N : ℕ := max N₀ (K ^ 4)
    have hK_ge : B / c < (K : ℝ) := by have := Nat.le_ceil (B / c); dsimp [K]; push_cast; linarith
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hK_rpow : (K : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (K : ℝ) = ((K : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [natCast_pow_rpow, show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one]
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity)
              (by exact_mod_cast le_max_right N₀ (K ^ 4)) (by norm_num)
    have hlt2 : B * (N : ℝ) ^ ((7 : ℝ) / 4) < c * (N : ℝ) ^ 2 := by
      have hlt : B < c * (N : ℝ) ^ ((1 : ℝ) / 4) := by have := (div_lt_iff₀ hc).mp hK_ge; nlinarith
      refine (mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hN_pos _)).trans_eq ?_
      rw [mul_assoc, ← Real.rpow_add hN_pos, show (1 : ℝ) / 4 + (7 : ℝ) / 4 = 2 by norm_num,
        Real.rpow_two]
    have hpow : (0 : ℤ) ≤ (N : ℤ) ^ 10 := by positivity
    have hfac : (0 : ℤ) < (N.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos N
    refine ⟨N, hN1, by decide, by omega, by linarith, by linarith,
      fun u hu ↦ ?_, fun u _ ↦ ?_, ?_⟩
    · rw [Nat.div_one] at hu ⊢; rw [Int.card_Icc]
      exact le_trans (by omega) (Finset.mem_Icc.mp hu).2
    · rw [Int.card_Icc, show ((u : ℤ) + 1 - 1).toNat = u by omega, sub_self, abs_zero]; norm_num
    · rw [Nat.div_one]; exact hlt2.trans_le (hlow N (le_max_left _ _))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, hC, hbound⟩ := h (1 / 4) (by norm_num)
    obtain ⟨N, hN1, hr1, hr2, hr1le, hr2le, hcard, _, hgt⟩ := hsetup C hC
    have hb := hbound N 1 hN1 (by decide) hN1 (fun _ ↦ 1) (fun u ↦ (u : ℤ))
      hcard (-1) (-(N.factorial : ℤ)) hr1 hr2 hr1le hr2le
    simp only [Nat.cast_one, div_one] at hb
    rw [mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hN1),
      show (1 : ℝ) / 4 + (3 : ℝ) / 2 = (7 : ℝ) / 4 by norm_num] at hb; linarith
  · obtain ⟨C, hC, hbound⟩ := h 1 (1 / 4) zero_le_one (by norm_num)
    obtain ⟨N, hN1, hr1, hr2, hr1le, hr2le, _, hdiff, hgt⟩ := hsetup (2 * C) (by positivity)
    have hb := hbound 1 zero_lt_one N 1 hN1 (by decide) hN1 (fun _ ↦ 1) (fun u ↦ (u : ℤ))
      hdiff (-1) (-(N.factorial : ℤ)) hr1 hr2 hr1le hr2le
    simp only [Nat.cast_one, div_one] at hb
    have hb2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hN1 : (1 : ℝ) ≤ N) (by norm_num : (1 : ℝ) + 1 / 4 ≤ 7 / 4))
      (by positivity : 0 ≤ 2 * C)
    linarith [show C * (N : ℝ) ^ ((1 : ℝ) + 1 / 4) * (1 + 1) =
      (2 * C) * (N : ℝ) ^ ((1 : ℝ) + 1 / 4) by ring]

/-! ### Lemma 8.1: Near-Complete Modular-Inverse Sawtooth Sums -/

private lemma sum_Icc_stdExp_inv_complete_eq (u : ℕ) (hu : 1 ≤ u) (a₀ : ℤ) (m : ℤ) :
    (∑ v ∈ (Finset.Icc a₀ (a₀ + (u : ℤ) - 1)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
        CircleMethod.stdExp ((m : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / (u : ℝ))) =
      ∑ v' ∈ (Finset.Icc 1 u).filter (fun v' : ℕ ↦ Nat.Coprime v' u),
        CircleMethod.stdExp ((m : ℝ) * (v' : ℝ) / (u : ℝ)) := by
  have : NeZero u := ⟨by omega⟩
  let f : ℤ → ℕ := fun v ↦ let val := ((v : ZMod u)⁻¹).val; if val = 0 then u else val
  refine Finset.sum_nbij f (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
    (fun v' hv' ↦ ?_) (fun v _ ↦ ?_)
  · rw [Finset.mem_filter] at hv; rw [Finset.mem_filter, Finset.mem_Icc]
    have hcop_inv := (ZMod.isUnit_iff_coprime ((v : ZMod u)⁻¹).val u).mp
      (by simpa [ZMod.natCast_zmod_val] using isUnit_zmod_inv_of_coprime hv.2)
    dsimp [f]; split_ifs with h0
    · rw [h0, Nat.coprime_zero_left] at hcop_inv; exact ⟨⟨hu, le_rfl⟩, by simp [hcop_inv]⟩
    · exact ⟨⟨Nat.pos_of_ne_zero h0, (ZMod.val_lt _).le⟩, hcop_inv⟩
  · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv₁) with ⟨hv₁_icc, hcop₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv₂) with ⟨hv₂_icc, hcop₂⟩
    rw [Finset.mem_Icc] at hv₁_icc hv₂_icc
    have hf_zmod : ∀ v : ℤ, (f v : ZMod u) = (v : ZMod u)⁻¹ := fun v ↦ by
      dsimp [f]; split_ifs with h0
      · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val (v : ZMod u)⁻¹, h0, Nat.cast_zero]
      · rw [ZMod.natCast_zmod_val]
    have hinv_eq : (v₁ : ZMod u)⁻¹ = (v₂ : ZMod u)⁻¹ := by rw [← hf_zmod v₁, ← hf_zmod v₂, heq]
    have hv_zmod : (v₁ : ZMod u) = (v₂ : ZMod u) := by
      calc (v₁ : ZMod u) = ((v₂ : ZMod u)⁻¹ * (v₂ : ZMod u)) * (v₁ : ZMod u) := by
            rw [zmod_intCast_inv_mul hcop₂, one_mul]
        _ = (v₂ : ZMod u) * ((v₁ : ZMod u)⁻¹ * (v₁ : ZMod u)) := by rw [← hinv_eq]; ring
        _ = (v₂ : ZMod u) := by rw [zmod_intCast_inv_mul hcop₁, mul_one]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (v₁ - v₂) u).mp
      (by push_cast; rw [hv_zmod, sub_self]) with ⟨k, hk⟩
    have hlt : |v₁ - v₂| < u := abs_lt.mpr ⟨by omega, by omega⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 := le_mul_of_one_le_right (by positivity : (0 : ℤ) ≤ u) (Int.one_le_abs hkne)
      have h2 : |v₁ - v₂| = (u : ℤ) * |k| := by rw [hk, abs_mul, abs_of_pos (by omega)]
      linarith
    linarith [show v₁ - v₂ = 0 by rw [hk, hk0, mul_zero]]
  · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv') with ⟨hv'_icc, hcop'⟩
    rw [Finset.mem_Icc] at hv'_icc
    set x : ZMod u := (v' : ZMod u)⁻¹; set k : ℤ := (x.val : ℤ) - a₀
    set v : ℤ := a₀ + (k % (u : ℤ))
    have hmod_ge : 0 ≤ k % (u : ℤ) := Int.emod_nonneg k (by exact_mod_cast (by omega : u ≠ 0))
    have hmod_lt : k % (u : ℤ) < u := Int.emod_lt_of_pos k (by exact_mod_cast (by omega : 0 < u))
    have hv_zmod : (v : ZMod u) = x := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - (x.val : ℤ)) u).mpr ⟨-(k / (u : ℤ)), by
        have := Int.mul_ediv_add_emod k (u : ℤ); dsimp [v, k] at *; linarith⟩
      rwa [Int.cast_sub, sub_eq_zero, Int.cast_natCast, ZMod.natCast_zmod_val] at hz
    rcases (ZMod.isUnit_iff_coprime v' u).mpr hcop' with ⟨w, hw⟩
    have hinv_v : (v : ZMod u)⁻¹ = (v' : ZMod u) := by rw [hv_zmod]; dsimp [x]; rw [← hw]; simp
    have hcop_v : Nat.Coprime v.natAbs u := (isUnit_intCast_zmod_iff v u).mp <| by
      rw [hv_zmod]; dsimp [x]
      simpa [Int.cast_natCast] using
        isUnit_zmod_inv_of_coprime (v := (v' : ℤ)) (by simpa using hcop')
    refine ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop_v⟩), ?_⟩
    dsimp [f]; rw [hinv_v]
    rcases eq_or_lt_of_le hv'_icc.2 with rfl | hlt
    · rw [ZMod.val_natCast, Nat.mod_self, ite_eq_left rfl]
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ite_eq_right (by omega)]
  · dsimp [f]; split_ifs with h0
    · have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show ((m : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / (u : ℝ)) =
        ((m : ℝ) * (u : ℝ) / (u : ℝ)) + (-(m : ℤ) : ℤ) from by
          rw [h0]; push_cast; field_simp [hu_ne]; ring, CircleMethod.stdExp_add_intCast]
    · rfl

private lemma norm_sum_Icc_sub_Icc_le (g : ℤ → ℂ) (hg : ∀ x : ℤ, ‖g x‖ ≤ 1)
    {p q r : ℤ} (hpq : p ≤ q) (hpr : p ≤ r) :
    ‖∑ x ∈ Finset.Icc p q, g x - ∑ x ∈ Finset.Icc p r, g x‖ ≤
      |((Finset.Icc p q).card : ℝ) - ((Finset.Icc p r).card : ℝ)| := by
  have hnorm_icc : ∀ a b : ℤ, ‖∑ x ∈ Finset.Icc a b, g x‖ ≤ ((Finset.Icc a b).card : ℝ) :=
    fun a b ↦ (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun x _ ↦ hg x).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
  have hcard_eq : ∀ a b : ℤ, a ≤ b → ((Finset.Icc a b).card : ℝ) = (b + 1 - a : ℤ) := fun a b h ↦ by
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have hsplit_sub : ∀ a b c : ℤ, a ≤ b → b ≤ c →
      ∑ x ∈ Finset.Icc a c, g x - ∑ x ∈ Finset.Icc a b, g x =
        ∑ x ∈ Finset.Icc (b + 1) c, g x := fun a b c hab hbc ↦ by
    have h1 : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have h2 : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
    rw [h1, Finset.sum_union h2]; ring
  rcases le_or_gt r q with hrq | hqr
  · rw [hsplit_sub p r q hpr hrq]; refine (hnorm_icc (r + 1) q).trans ?_
    by_cases hr1q : r + 1 ≤ q
    · rw [hcard_eq (r + 1) q hr1q, hcard_eq p q hpq, hcard_eq p r hpr]
      push_cast; linarith [le_abs_self ((q : ℝ) + 1 - p - (r + 1 - p))]
    · rw [Finset.Icc_eq_empty hr1q, Finset.card_empty, Nat.cast_zero]; exact abs_nonneg _
  · rw [← norm_neg, neg_sub, hsplit_sub p q r hpq hqr.le]; refine (hnorm_icc (q + 1) r).trans ?_
    rw [hcard_eq (q + 1) r (by omega), hcard_eq p q hpq, hcard_eq p r hpr]
    push_cast; linarith [neg_le_abs ((q : ℝ) + 1 - p - (r + 1 - p))]

private lemma norm_sum_interval_stdExp_inv_le {u : ℕ} (hu : 1 ≤ u) (a b m : ℤ) {σ : ℝ}
    (hdiff : |((Finset.Icc a b).card : ℝ) - (u : ℝ)| ≤ σ) :
    ‖∑ v ∈ (Finset.Icc a b).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
        CircleMethod.stdExp ((m : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / (u : ℝ))‖ ≤
      (u.divisors.card : ℝ) * (Nat.gcd m.natAbs u : ℝ) + σ := by
  let g : ℤ → ℂ := fun v ↦ if Nat.Coprime v.natAbs u then
    CircleMethod.stdExp ((m : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / (u : ℝ)) else 0
  have hg : ∀ v : ℤ, ‖g v‖ ≤ 1 := fun v ↦ by
    dsimp [g]; split_ifs with h <;> [exact (CircleMethod.norm_stdExp _).le; norm_num]
  have hcomp : ‖∑ v ∈ Finset.Icc a (a + (u : ℤ) - 1), g v‖ ≤
      (u.divisors.card : ℝ) * (Nat.gcd m.natAbs u : ℝ) := by
    dsimp [g]; rw [← Finset.sum_filter, sum_Icc_stdExp_inv_complete_eq u hu a m]
    exact norm_ramanujanSum_le_card_divisors_mul_gcd u hu m
  have hcard_u : ((Finset.Icc a (a + (u : ℤ) - 1)).card : ℝ) = (u : ℝ) := by
    rw [Int.card_Icc]; exact_mod_cast (by omega : (a + (u : ℤ) - 1 + 1 - a).toNat = u)
  have hdiff_sum :
      ‖∑ v ∈ Finset.Icc a b, g v‖ ≤ ‖∑ v ∈ Finset.Icc a (a + (u : ℤ) - 1), g v‖ + σ := by
    by_cases hab : a ≤ b
    · have h1 := norm_sum_Icc_sub_Icc_le g hg hab (by omega : a ≤ a + (u : ℤ) - 1)
      rw [hcard_u] at h1
      linarith [norm_sub_norm_le (∑ v ∈ Finset.Icc a b, g v)
        (∑ v ∈ Finset.Icc a (a + (u : ℤ) - 1), g v)]
    · simp only [Finset.Icc_eq_empty hab, Finset.sum_empty, norm_zero, Finset.card_empty,
        Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast] at hdiff ⊢
      linarith [norm_nonneg (∑ v ∈ Finset.Icc a (a + (u : ℤ) - 1), g v),
        (by exact_mod_cast hu : (1 : ℝ) ≤ u)]
  dsimp only [g] at hdiff_sum; rw [← Finset.sum_filter] at hdiff_sum; linarith

/-- Near-complete modular-inverse sawtooth estimate: for $C_0 \ge 0$, $\varepsilon > 0$,
$\sigma > 0$, $1 \le d \le N$, intervals $I_u = [a_u, b_u]$ with $||I_u| - u| \le C_0 \sigma$,
and nonzero $r_1, r_2 \in [-N^{10}, N^{10}]$, the modular-inverse sawtooth sum is
$\ll_{C_0, \varepsilon} N^{1 + \varepsilon} (1 + \sigma) / d$. -/
theorem sum_complete_interval_sawtooth_inv_le :
    ∀ C₀ ε : ℝ, 0 ≤ C₀ → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 0 < σ →
      ∀ N d : ℕ, 1 ≤ N → 1 ≤ d → d ≤ N → ∀ a b : ℕ → ℤ,
        (∀ u ∈ Finset.Icc 1 (N / d),
          |((Finset.Icc (a u) (b u)).card : ℝ) - (u : ℝ)| ≤ C₀ * σ) →
        ∀ r₁ r₂ : ℤ, r₁ ≠ 0 → r₂ ≠ 0 → r₁.natAbs ≤ N ^ 10 → r₂.natAbs ≤ N ^ 10 →
          |∑ u ∈ Finset.Icc 1 (N / d),
              ∑ v ∈ (Finset.Icc (a u) (b u)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
                sawtooth (((r₁ : ℝ) + (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ))| ≤
            C * (N : ℝ) ^ (1 + ε) * (1 + σ) / (d : ℝ) := by
  intro C₀ ε hC₀ hε; set δ : ℝ := ε / 115; have hδ : 0 < δ := by positivity
  obtain ⟨C_gcd, hC_gcd, hgcd⟩ := sum_gcd_int_le δ hδ
  obtain ⟨C_div, hC_div, htau⟩ := exists_card_divisors_le_rpow hδ
  set C_main : ℝ := (100 / Real.pi) * (1 / δ + 1) * (C_div * C_gcd + C₀)
  set C_err : ℝ := 4 * (1 + C₀) * C_div * (1 / δ + 1) + 4 + 4 * (1 + C₀)
  refine ⟨C_main + C_err, by positivity,
    fun σ hσ N d hN hd hdN a b hab r₁ r₂ hr₁_ne hr₂_ne hr₁_le hr₂_le ↦ ?_⟩
  set M : ℕ := N / d; have hM : 1 ≤ M := Nat.div_pos hdN hd; have hMN : M ≤ N := Nat.div_le_self N d
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hM_le_div : (M : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
    (le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
  have h1_le_div : (1 : ℝ) ≤ (N : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hdN)
  set K : ℝ := (M : ℝ) * (1 + C₀ * σ)
  have hcard_K : ∀ u ∈ Finset.Icc 1 M, ((Finset.Icc (a u) (b u)).card : ℝ) ≤ K := fun u hu ↦ by
    have h1 := (abs_le.mp (hab u hu)).2
    have huM : (u : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hu).2
    dsimp [K]; nlinarith [hM1, show 0 ≤ C₀ * σ by positivity]
  have hN_le_112 : (N : ℝ) ≤ (N : ℝ) ^ (1 + 112 * δ) :=
    le_trans (by rw [Real.rpow_one]) (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  set B_main : ℝ := (C_div * C_gcd + C₀) * (N : ℝ) ^ (1 + 112 * δ) * (1 + σ) / (d : ℝ)
  have hcore := sum_sawtooth_fourier_core hN hM hMN a b (by positivity) hcard_K hr₁_ne hr₁_le
    hC_div hδ htau (B_main := B_main) (by positivity) fun s hs ↦ by
    rcases mem_erase_zero_Icc_floor_pow hs hr₂_ne hr₂_le with ⟨hsr_ne, hsr_abs⟩
    have hterm : ∀ u ∈ Finset.Icc 1 M,
        ‖∑ v ∈ (Finset.Icc (a u) (b u)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
            CircleMethod.stdExp (((s * r₂ : ℤ) : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / (u : ℝ))‖ ≤
          (C_div * (N : ℝ) ^ δ) * (Nat.gcd (s * r₂).natAbs u : ℝ) + C₀ * σ := fun u hu ↦ by
      have huN : u ≤ N := (Finset.mem_Icc.mp hu).2.trans hMN
      have htau_u : (u.divisors.card : ℝ) ≤ C_div * (N : ℝ) ^ δ :=
        (htau u).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast huN) hδ.le) hC_div.le)
      have := norm_sum_interval_stdExp_inv_le (Finset.mem_Icc.mp hu).1
        (a u) (b u) (s * r₂) (hab u hu)
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.gcd (s * r₂).natAbs u)]
    have hsum_gcd_le : (∑ u ∈ Finset.Icc 1 M, (Nat.gcd (s * r₂).natAbs u : ℝ)) ≤
        C_gcd * (N : ℝ) ^ (110 * δ) * ((N : ℝ) / (d : ℝ)) := by
      have h1 := hgcd (s * r₂) hsr_ne (M : ℝ) hM1; rw [Nat.floor_natCast M] at h1
      have hsr_rpow : ((s * r₂).natAbs : ℝ) ^ δ ≤ (N : ℝ) ^ (110 * δ) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast hsr_abs : ((s * r₂).natAbs : ℝ) ≤ (N : ℝ) ^ 110) hδ.le).trans_eq
          (by rw [natCast_pow_rpow]; norm_num)
      have h1' : (∑ u ∈ Finset.Icc 1 M, (Nat.gcd (s * r₂).natAbs u : ℝ)) ≤
          C_gcd * (M : ℝ) * ((s * r₂).natAbs : ℝ) ^ δ := by simpa [Nat.gcd_comm] using h1
      exact (h1'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hM_le_div hC_gcd.le) hsr_rpow
        (by positivity) (by positivity))).trans_eq (by ring)
    have hN_pow1 : (N : ℝ) ^ (1 + 111 * δ) = (N : ℝ) ^ δ * (N : ℝ) ^ (110 * δ) * (N : ℝ) := by
      rw [show (1 : ℝ) + 111 * δ = 1 + (δ + 110 * δ) by ring, Real.rpow_add hN_pos,
        Real.rpow_add hN_pos, Real.rpow_one]; ring
    have hN_111 : (N : ℝ) ^ (1 + 111 * δ) ≤ (N : ℝ) ^ (1 + 112 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hpart1 : (C_div * (N : ℝ) ^ δ) * (∑ u ∈ Finset.Icc 1 M, (Nat.gcd (s * r₂).natAbs u : ℝ)) ≤
        C_div * C_gcd * (N : ℝ) ^ (1 + 112 * δ) * (1 + σ) / (d : ℝ) := by
      calc (C_div * (N : ℝ) ^ δ) * (∑ u ∈ Finset.Icc 1 M, (Nat.gcd (s * r₂).natAbs u : ℝ))
          ≤ (C_div * (N : ℝ) ^ δ) * (C_gcd * (N : ℝ) ^ (110 * δ) * ((N : ℝ) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_gcd_le (by positivity)
        _ = C_div * C_gcd * (N : ℝ) ^ (1 + 111 * δ) / (d : ℝ) := by rw [hN_pow1]; ring
        _ ≤ C_div * C_gcd * (N : ℝ) ^ (1 + 112 * δ) * 1 / (d : ℝ) := by rw [mul_one]; gcongr
        _ ≤ C_div * C_gcd * (N : ℝ) ^ (1 + 112 * δ) * (1 + σ) / (d : ℝ) := by gcongr; linarith
    have hpart2 : (M : ℝ) * (C₀ * σ) ≤ C₀ * (N : ℝ) ^ (1 + 112 * δ) * (1 + σ) / (d : ℝ) := by
      calc (M : ℝ) * (C₀ * σ) ≤ ((N : ℝ) / (d : ℝ)) * (C₀ * (1 + σ)) :=
            mul_le_mul hM_le_div (by nlinarith) (by positivity) (by positivity)
        _ = C₀ * (N : ℝ) * (1 + σ) / (d : ℝ) := by ring
        _ ≤ C₀ * (N : ℝ) ^ (1 + 112 * δ) * (1 + σ) / (d : ℝ) := by gcongr
    have hsum_split := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul] at hsum_split
    exact hsum_split.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp [B_main]; ring))
  have hmain_term : (100 / Real.pi) * (1 / δ + 1) * (N : ℝ) ^ δ * B_main =
      C_main * (N : ℝ) ^ (1 + 113 * δ) * (1 + σ) / (d : ℝ) := by
    dsimp [B_main, C_main]
    rw [show (N : ℝ) ^ (1 + 113 * δ) = (N : ℝ) ^ δ * (N : ℝ) ^ (1 + 112 * δ) from by
      rw [← Real.rpow_add hN_pos]; congr 1; ring]; ring
  have h1_C0 : 1 + C₀ * σ ≤ (1 + C₀) * (1 + σ) := by nlinarith
  have hN_pow11 : (N : ℝ) ^ (1 + 11 * δ) = (N : ℝ) * (N : ℝ) ^ (11 * δ) := by
    rw [Real.rpow_add hN_pos, Real.rpow_one]
  have hN_le_N11 : (N : ℝ) ≤ (N : ℝ) ^ (1 + 11 * δ) :=
    le_trans (by rw [Real.rpow_one]) (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hM_mul_N11 : (M : ℝ) * (N : ℝ) ^ (11 * δ) ≤ (N : ℝ) ^ (1 + 11 * δ) / (d : ℝ) :=
    (mul_le_mul_of_nonneg_right hM_le_div (by positivity)).trans_eq (by rw [hN_pow11]; ring)
  have herr1 : 4 * K * C_div * (1 / δ + 1) * (N : ℝ) ^ (11 * δ) ≤
      4 * (1 + C₀) * C_div * (1 / δ + 1) * (N : ℝ) ^ (1 + 11 * δ) * (1 + σ) / (d : ℝ) := by
    calc 4 * K * C_div * (1 / δ + 1) * (N : ℝ) ^ (11 * δ)
        = (4 * C_div * (1 / δ + 1)) * (1 + C₀ * σ) * ((M : ℝ) * (N : ℝ) ^ (11 * δ)) := by
            dsimp [K]; ring
      _ ≤ (4 * C_div * (1 / δ + 1)) * ((1 + C₀) * (1 + σ)) *
            ((N : ℝ) ^ (1 + 11 * δ) / (d : ℝ)) := by gcongr
      _ = 4 * (1 + C₀) * C_div * (1 / δ + 1) * (N : ℝ) ^ (1 + 11 * δ) * (1 + σ) / (d : ℝ) := by
            ring
  have herr2 : 4 * (M : ℝ) ≤ 4 * (N : ℝ) ^ (1 + 11 * δ) * (1 + σ) / (d : ℝ) :=
    (mul_le_mul_of_nonneg_left hM_le_div (by norm_num)).trans
      ((by ring : 4 * ((N : ℝ) / (d : ℝ)) = 4 * (N : ℝ) / (d : ℝ)) ▸
        div_le_div_of_nonneg_right (by nlinarith [hN_le_N11]) hd_pos.le)
  have herr3 : 4 * (M : ℝ) ^ 2 * K / (N : ℝ) ^ 100 ≤
      4 * (1 + C₀) * (N : ℝ) ^ (1 + 11 * δ) * (1 + σ) / (d : ℝ) := by
    have hM3_le : (M : ℝ) ^ 3 / (N : ℝ) ^ 100 ≤ (N : ℝ) / (d : ℝ) :=
      ((div_le_one (by positivity)).mpr
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hMN) 3).trans
          (pow_le_pow_right₀ hN1 (by decide)))).trans h1_le_div
    calc 4 * (M : ℝ) ^ 2 * K / (N : ℝ) ^ 100
        = 4 * (1 + C₀ * σ) * ((M : ℝ) ^ 3 / (N : ℝ) ^ 100) := by dsimp [K]; ring
      _ ≤ 4 * ((1 + C₀) * (1 + σ)) * ((N : ℝ) / (d : ℝ)) := by gcongr
      _ = 4 * (1 + C₀) * (N : ℝ) * (1 + σ) / (d : ℝ) := by ring
      _ ≤ 4 * (1 + C₀) * (N : ℝ) ^ (1 + 11 * δ) * (1 + σ) / (d : ℝ) := by gcongr
  have hN_exp1 : (N : ℝ) ^ (1 + 113 * δ) ≤ (N : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [δ]; linarith)
  have hN_exp2 : (N : ℝ) ^ (1 + 11 * δ) ≤ (N : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [δ]; linarith)
  have herr_sum := (add_le_add (add_le_add herr1 herr2) herr3).trans_eq
    (by dsimp [C_err]; ring : _ = C_err * (N : ℝ) ^ (1 + 11 * δ) * (1 + σ) / (d : ℝ))
  calc |∑ u ∈ Finset.Icc 1 M, ∑ v ∈ _, _|
      ≤ C_main * (N : ℝ) ^ (1 + 113 * δ) * (1 + σ) / (d : ℝ) +
          C_err * (N : ℝ) ^ (1 + 11 * δ) * (1 + σ) / (d : ℝ) := by
          linarith [hcore, hmain_term, herr_sum]
    _ ≤ C_main * (N : ℝ) ^ (1 + ε) * (1 + σ) / (d : ℝ) +
          C_err * (N : ℝ) ^ (1 + ε) * (1 + σ) / (d : ℝ) := by gcongr
    _ = (C_main + C_err) * (N : ℝ) ^ (1 + ε) * (1 + σ) / (d : ℝ) := by ring

end Papers.arxiv_2605_15434
