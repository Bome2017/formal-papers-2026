module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Müller, "The Bombieri--van der
   Poorten Formula for Partial Quotients of Higher Degree Algebraic Irrationals",
   arXiv:2603.00571 (v1), https://arxiv.org/abs/2603.00571. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.00571/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bombieri--van der Poorten Formula: Continued Fraction Foundations and Algebraic Decomposition

This module formalizes Section 1 of Karsten Müller, *The Bombieri--van der Poorten Formula for
Partial Quotients of Higher Degree Algebraic Irrationals* (`arXiv:2603.00571v1`).

## Main declarations

- `Papers.arxiv_2603_00571.realNthRoot`: the real $m$-th root $\sqrt[m]{k} = k^{1/m}$ for
  natural numbers $m, k$.
- `Papers.arxiv_2603_00571.cfNum`, `Papers.arxiv_2603_00571.cfDen`,
  `Papers.arxiv_2603_00571.prevCfNum`, `Papers.arxiv_2603_00571.prevCfDen`: integer continuants
  $p_n, q_n, p_{n-1}, q_{n-1}$ of the regular continued fraction of a real number, proved equal to
  Mathlib's `GenContFract.of` numerators and denominators and `Real.convergent`.
- `Papers.arxiv_2603_00571.completeQuot`, `Papers.arxiv_2603_00571.partialQuot`,
  `Papers.arxiv_2603_00571.remQuot`: the complete quotients $\theta_n$, partial quotients $b_n$,
  and fractional remainders $\delta_n$.
- `Papers.arxiv_2603_00571.algDist`, `Papers.arxiv_2603_00571.leadingTerm`,
  `Papers.arxiv_2603_00571.algCorrTerm`, `Papers.arxiv_2603_00571.remainderTerm`: the algebraic
  distance $d_n = \lvert p_n^m - k q_n^m \rvert$, leading approximation term
  $H_n = m p_n^{m-1} / (d_n q_n)$, algebraic correction term $V_n^{(m)}$, and remainder $R_n$.
- `Papers.arxiv_2603_00571.completeQuot_add_prevCfDen_div_cfDen`: the universal identity
  $\theta_n + q_{n-1}/q_n = 1 / (q_n^2 \lvert x_n - \alpha \rvert)$.
- `Papers.arxiv_2603_00571.completeQuot_eq_leadingTerm_add_remainderTerm`: the exact decomposition
  $\theta_n = H_n + R_n$.

## Source correspondence

- Equations (1)--(8) in Section 1 of `Bombieri_Van_der_Poorren_formula.tex` (`arXiv:2603.00571v1`).

## Formalization notes

- Equations (1)--(2) in the source omit the alternating sign $(-1)^n$ (equivalently, the absolute
  value around $q_n \alpha - p_n$) before Equation (4) restores $\lvert q_n \alpha - p_n \rvert$.
  Both the signed identity with $(-1)^n$ and the unsigned identity with
  $\lvert q_n \alpha - p_n \rvert$ are proved here.
-/

@[expose] public section

namespace Papers.arxiv_2603_00571

open GenContFract

/-! ### Real $m$-th roots -/

/-- The positive real $m$-th root $\sqrt[m]{k} = k^{1/m}$ for natural numbers $m, k$. -/
noncomputable def realNthRoot (m k : ℕ) : ℝ :=
  (k : ℝ) ^ ((1 : ℝ) / (m : ℝ))

/-- Unfolding lemma for `realNthRoot`. -/
theorem realNthRoot_def (m k : ℕ) :
    realNthRoot m k = (k : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
  rfl

/-- For positive `k`, `realNthRoot m k` is strictly positive. -/
theorem realNthRoot_pos {m k : ℕ} (hk : 0 < k) : 0 < realNthRoot m k :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _

/-- Raising `realNthRoot m k` to the `m`-th power recovers `k` whenever `m ≠ 0`. -/
theorem realNthRoot_pow {m k : ℕ} (hm : m ≠ 0) : (realNthRoot m k) ^ m = (k : ℝ) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [realNthRoot_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k),
    one_div_mul_cancel hmR, Real.rpow_one]

/-- For `2 ≤ k` and `0 < m`, `1 < realNthRoot m k`. -/
theorem one_lt_realNthRoot {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : 1 < realNthRoot m k := by
  rw [realNthRoot_def]
  exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < k))
    (div_pos zero_lt_one (Nat.cast_pos.mpr hm))

/-- An irrational real $m$-th root of a positive integer satisfies `2 ≤ k`. -/
theorem two_le_of_irrational_realNthRoot {m k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) : 2 ≤ k := by
  by_contra hlt
  have hk1 : k = 1 := by omega
  subst hk1
  have h1 : realNthRoot m 1 = 1 := by simp [realNthRoot_def]
  rw [h1] at hirr
  exact hirr.ne_one rfl

/-- If `k : ℕ` is not an `m`-th power in `ℕ` (`m ≠ 0`), then `realNthRoot m k` is irrational. -/
theorem irrational_realNthRoot_of_not_isPow {m k : ℕ} (hm : m ≠ 0)
    (hnotpow : ∀ a : ℕ, a ^ m ≠ k) : Irrational (realNthRoot m k) := by
  rintro ⟨q, hq⟩
  have hq_nonneg : 0 ≤ q := by
    have h0 : (0 : ℝ) ≤ (q : ℝ) := hq.symm ▸ Real.rpow_nonneg (Nat.cast_nonneg k) _
    exact Rat.cast_nonneg.mp h0
  have hpowR : ((q : ℚ) : ℝ) ^ m = (k : ℝ) := by
    rw [hq, realNthRoot_pow hm]
  have hpowQ : q ^ m = (k : ℚ) := by exact_mod_cast hpowR
  have hmul : q.num ^ m = (k : ℤ) * (q.den : ℤ) ^ m := by
    have hden1 : (q ^ m).den = q.den ^ m := Rat.den_pow q m
    have hnum : (q ^ m).num = (k : ℤ) * ((q ^ m).den : ℤ) := by
      rw [hpowQ, Rat.num_natCast, Rat.den_natCast]
      ring
    rw [Rat.num_pow, hden1, Nat.cast_pow] at hnum
    exact hnum
  have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg
  have hnat : q.num.natAbs ^ m = k * q.den ^ m := by
    zify [hnum_nonneg]
    simpa [abs_of_nonneg hnum_nonneg] using hmul
  have hcop : Nat.Coprime (q.den ^ m) (q.num.natAbs ^ m) := (q.reduced.symm).pow m m
  have hdvd : q.den ^ m ∣ 1 := by
    have h1 : q.den ^ m ∣ q.num.natAbs ^ m := ⟨k, by linarith⟩
    exact hcop.dvd_of_dvd_mul_left (by simpa using h1)
  have hden_pow_one : q.den ^ m = 1 := Nat.eq_one_of_dvd_one hdvd
  have hden_one : q.den = 1 := by
    by_contra hne
    have hgt : 1 < q.den := Nat.lt_of_le_of_ne q.pos (Ne.symm hne)
    exact (Nat.one_lt_pow hm hgt).ne' hden_pow_one
  exact hnotpow q.num.natAbs (by simpa [hden_one] using hnat)

/-! ### Continued fraction continuants, complete quotients, and partial quotients -/

/-- Auxiliary integer continuant pairs `(p_{n-1}, q_{n-1})` of the regular continued fraction of
`α`, with index `0` giving `(1, 0)` and index `1` giving `(⌊α⌋, 1)`. -/
noncomputable def cfContsAux (α : ℝ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (⌊α⌋, 1)
  | n + 2 =>
    match IntFractPair.stream α (n + 1) with
    | none => cfContsAux α (n + 1)
    | some ifp =>
      let ppred := cfContsAux α n
      let pred := cfContsAux α (n + 1)
      (ifp.b * pred.1 + ppred.1, ifp.b * pred.2 + ppred.2)

/-- The `n`-th convergent numerator $p_n \in \mathbb{Z}$ of `α`. -/
noncomputable def cfNum (α : ℝ) (n : ℕ) : ℤ :=
  (cfContsAux α (n + 1)).1

/-- The `n`-th convergent denominator $q_n \in \mathbb{Z}$ of `α`. -/
noncomputable def cfDen (α : ℝ) (n : ℕ) : ℤ :=
  (cfContsAux α (n + 1)).2

/-- The `(n - 1)`-th convergent numerator $p_{n-1} \in \mathbb{Z}$ of `α` (with $p_{-1} = 1$). -/
noncomputable def prevCfNum (α : ℝ) (n : ℕ) : ℤ :=
  (cfContsAux α n).1

/-- The `(n - 1)`-th convergent denominator $q_{n-1} \in \mathbb{Z}$ of `α` (with $q_{-1} = 0$). -/
noncomputable def prevCfDen (α : ℝ) (n : ℕ) : ℤ :=
  (cfContsAux α n).2

/-- The `n`-th complete quotient $\theta_n$ of `α`, defined recursively by
$\theta_0 = (\mathrm{fract}\,\alpha)^{-1}$ and $\theta_{n+1} = (\mathrm{fract}\,\theta_n)^{-1}$. -/
noncomputable def completeQuot (α : ℝ) : ℕ → ℝ
  | 0 => (Int.fract α)⁻¹
  | n + 1 => (Int.fract (completeQuot α n))⁻¹

/-- The `n`-th partial quotient $b_n \in \mathbb{Z}$ of `α`, with $b_0 = \lfloor \alpha \rfloor$ and
$b_{n+1} = \lfloor \theta_n \rfloor$. -/
noncomputable def partialQuot (α : ℝ) : ℕ → ℤ
  | 0 => ⌊α⌋
  | n + 1 => ⌊completeQuot α n⌋

/-- The `n`-th fractional remainder $\delta_n = \mathrm{fract}(\theta_n)$ of `α`. -/
noncomputable def remQuot (α : ℝ) (n : ℕ) : ℝ :=
  Int.fract (completeQuot α n)

@[simp]
theorem cfContsAux_zero (α : ℝ) : cfContsAux α 0 = (1, 0) := rfl

@[simp]
theorem cfContsAux_one (α : ℝ) : cfContsAux α 1 = (⌊α⌋, 1) := rfl

@[simp]
theorem cfNum_zero (α : ℝ) : cfNum α 0 = ⌊α⌋ := rfl

@[simp]
theorem cfDen_zero (α : ℝ) : cfDen α 0 = 1 := rfl

@[simp]
theorem prevCfNum_zero (α : ℝ) : prevCfNum α 0 = 1 := rfl

@[simp]
theorem prevCfDen_zero (α : ℝ) : prevCfDen α 0 = 0 := rfl

@[simp]
theorem prevCfNum_succ (α : ℝ) (n : ℕ) : prevCfNum α (n + 1) = cfNum α n := rfl

@[simp]
theorem prevCfDen_succ (α : ℝ) (n : ℕ) : prevCfDen α (n + 1) = cfDen α n := rfl

@[simp]
theorem completeQuot_zero (α : ℝ) : completeQuot α 0 = (Int.fract α)⁻¹ := rfl

@[simp]
theorem completeQuot_succ (α : ℝ) (n : ℕ) :
    completeQuot α (n + 1) = (Int.fract (completeQuot α n))⁻¹ := rfl

@[simp]
theorem partialQuot_zero (α : ℝ) : partialQuot α 0 = ⌊α⌋ := rfl

@[simp]
theorem partialQuot_succ (α : ℝ) (n : ℕ) : partialQuot α (n + 1) = ⌊completeQuot α n⌋ := rfl

theorem remQuot_def (α : ℝ) (n : ℕ) : remQuot α n = Int.fract (completeQuot α n) := rfl

/-- Decomposition $\theta_n = b_{n+1} + \delta_n$ of the `n`-th complete quotient into the
`(n + 1)`-st partial quotient and fractional remainder. -/
theorem completeQuot_eq_partialQuot_add_remQuot (α : ℝ) (n : ℕ) :
    completeQuot α n = (partialQuot α (n + 1) : ℝ) + remQuot α n := by
  rw [partialQuot_succ, remQuot_def, add_comm, Int.fract_add_floor]

/-- For an irrational number `α`, the stream of integer-fraction pairs never terminates and its
`n`-th entry has fractional part `(completeQuot α n)⁻¹`. -/
theorem stream_eq_some_of_irrational {α : ℝ} (hirr : Irrational α) (n : ℕ) :
    ∃ ifp : IntFractPair ℝ,
      IntFractPair.stream α n = some ifp ∧ ifp.fr = (completeQuot α n)⁻¹ ∧ 0 < ifp.fr := by
  induction n with
  | zero =>
    refine ⟨IntFractPair.of α, IntFractPair.stream_zero α, ?_, ?_⟩
    · simp [IntFractPair.of, completeQuot_zero]
    · simp only [IntFractPair.of]
      exact Int.fract_pos.mpr fun h => hirr ⟨⌊α⌋, h.symm⟩
  | succ n ih =>
    obtain ⟨ifp, hstream, hfr, hfr_pos⟩ := ih
    have hne : ifp.fr ≠ 0 := hfr_pos.ne'
    refine ⟨IntFractPair.of ifp.fr⁻¹, IntFractPair.stream_succ_of_some hstream hne, ?_, ?_⟩
    · simp [IntFractPair.of, hfr, completeQuot_succ]
    · simp only [IntFractPair.of]
      refine Int.fract_pos.mpr fun h => ?_
      have hfr0 : (IntFractPair.of ifp.fr⁻¹).fr = 0 := by
        rw [IntFractPair.of]
        exact sub_eq_zero.mpr h
      have hterm_n : (GenContFract.of α).TerminatedAt (n + 1) := by
        rw [of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none]
        exact IntFractPair.stream_eq_none_of_fr_eq_zero
          (IntFractPair.stream_succ_of_some hstream hne) hfr0
      obtain ⟨q, hq⟩ := GenContFract.exists_rat_eq_of_terminates ⟨n + 1, hterm_n⟩
      exact hirr ⟨q, hq.symm⟩

/-- For an irrational number `α`, `1 < completeQuot α n` for every `n`. -/
theorem one_lt_completeQuot {α : ℝ} (hirr : Irrational α) (n : ℕ) :
    1 < completeQuot α n := by
  induction n with
  | zero =>
    rw [completeQuot_zero]
    have hpos : 0 < Int.fract α := Int.fract_pos.mpr fun h => hirr ⟨⌊α⌋, h.symm⟩
    exact one_lt_inv₀ hpos |>.mpr (Int.fract_lt_one α)
  | succ n =>
    rw [completeQuot_succ]
    obtain ⟨ifp, _, hfr, hfr_pos⟩ := stream_eq_some_of_irrational hirr (n + 1)
    have hfrac_pos : 0 < Int.fract (completeQuot α n) := by
      have : Int.fract (completeQuot α n) = ((completeQuot α (n + 1))⁻¹) := by
        rw [completeQuot_succ, inv_inv]
      rw [this, ← hfr]
      exact hfr_pos
    exact one_lt_inv₀ hfrac_pos |>.mpr (Int.fract_lt_one _)

/-- For an irrational number `α`, `0 < remQuot α n` and `remQuot α n < 1`. -/
theorem remQuot_mem_Ioo {α : ℝ} (hirr : Irrational α) (n : ℕ) :
    remQuot α n ∈ Set.Ioo 0 1 := by
  refine ⟨?_, Int.fract_lt_one _⟩
  obtain ⟨ifp, _, hfr, hfr_pos⟩ := stream_eq_some_of_irrational hirr (n + 1)
  have h1 : Int.fract (completeQuot α n) = (completeQuot α (n + 1))⁻¹ := by
    rw [completeQuot_succ, inv_inv]
  rw [remQuot_def, h1, ← hfr]
  exact hfr_pos

/-- For an irrational number `α`, every partial quotient `b_{n+1}` is at least `1`. -/
theorem one_le_partialQuot_succ {α : ℝ} (hirr : Irrational α) (n : ℕ) :
    1 ≤ partialQuot α (n + 1) := by
  rw [partialQuot_succ]
  exact Int.le_floor.mpr (by exact_mod_cast (one_lt_completeQuot hirr n).le)

/-- Exact correspondence between integer `cfContsAux` and `(GenContFract.of α).contsAux`. -/
theorem coe_cfContsAux (α : ℝ) (n : ℕ) :
    (((cfContsAux α n).1 : ℝ), ((cfContsAux α n).2 : ℝ)) =
      (((GenContFract.of α).contsAux n).a, ((GenContFract.of α).contsAux n).b) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [cfContsAux, contsAux]
    · simp [cfContsAux, contsAux, of_h_eq_floor]
    · simp only [cfContsAux, contsAux]
      cases hstream : IntFractPair.stream α (n + 1) with
      | none =>
        have hnone : (GenContFract.of α).s.get? n = none := by
          rw [← terminatedAt_iff_s_none,
            of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none]
          exact hstream
        simp only [hnone]
        exact ih (n + 1) (by omega)
      | some ifp =>
        have hsome : (GenContFract.of α).s.get? n = some ⟨1, (ifp.b : ℝ)⟩ :=
          get?_of_eq_some_of_succ_get?_intFractPair_stream hstream
        have ih0 := ih n (by omega)
        have ih1 := ih (n + 1) (by omega)
        simp only [hsome, nextConts, nextNum, nextDen, one_mul, Int.cast_add, Int.cast_mul]
        rw [Prod.mk.injEq] at ih0 ih1 ⊢
        exact ⟨by rw [ih0.1, ih1.1], by rw [ih0.2, ih1.2]⟩

/-- Casting `cfNum α n` to `ℝ` gives `(GenContFract.of α).nums n`. -/
theorem coe_cfNum (α : ℝ) (n : ℕ) : (cfNum α n : ℝ) = (GenContFract.of α).nums n := by
  rw [cfNum, num_eq_conts_a, nth_cont_eq_succ_nth_contAux]
  have h := coe_cfContsAux α (n + 1)
  rw [Prod.mk.injEq] at h
  exact h.1

/-- Casting `cfDen α n` to `ℝ` gives `(GenContFract.of α).dens n`. -/
theorem coe_cfDen (α : ℝ) (n : ℕ) : (cfDen α n : ℝ) = (GenContFract.of α).dens n := by
  rw [cfDen, den_eq_conts_b, nth_cont_eq_succ_nth_contAux]
  have h := coe_cfContsAux α (n + 1)
  rw [Prod.mk.injEq] at h
  exact h.2

/-- Casting `prevCfNum α n` to `ℝ` gives `((GenContFract.of α).contsAux n).a`. -/
theorem coe_prevCfNum (α : ℝ) (n : ℕ) :
    (prevCfNum α n : ℝ) = ((GenContFract.of α).contsAux n).a := by
  have h := coe_cfContsAux α n
  rw [Prod.mk.injEq] at h
  exact h.1

/-- Casting `prevCfDen α n` to `ℝ` gives `((GenContFract.of α).contsAux n).b`. -/
theorem coe_prevCfDen (α : ℝ) (n : ℕ) :
    (prevCfDen α n : ℝ) = ((GenContFract.of α).contsAux n).b := by
  have h := coe_cfContsAux α n
  rw [Prod.mk.injEq] at h
  exact h.2

/-- The ratio `(cfNum α n : ℚ) / (cfDen α n : ℚ)` equals Mathlib's `α.convergent n`. -/
theorem cfNum_div_cfDen_eq_convergent (α : ℝ) (n : ℕ) :
    (cfNum α n : ℚ) / (cfDen α n : ℚ) = α.convergent n := by
  apply Rat.cast_inj (α := ℝ).mp
  push_cast
  rw [coe_cfNum, coe_cfDen, ← conv_eq_num_div_den, Real.convs_eq_convergent]

/-- Real cast of `α.convergent n` as `(cfNum α n : ℝ) / (cfDen α n : ℝ)`. -/
theorem convergent_cast_eq_div (α : ℝ) (n : ℕ) :
    ((α.convergent n : ℚ) : ℝ) = (cfNum α n : ℝ) / (cfDen α n : ℝ) := by
  rw [← cfNum_div_cfDen_eq_convergent]
  push_cast
  rfl

/-- Recurrence for `cfNum` and `cfDen` at `n + 1` when `α` is irrational. -/
theorem cfContsAux_succ_succ_of_irrational {α : ℝ} (hirr : Irrational α) (n : ℕ) :
    cfContsAux α (n + 2) =
      (partialQuot α (n + 1) * cfNum α n + prevCfNum α n,
       partialQuot α (n + 1) * cfDen α n + prevCfDen α n) := by
  obtain ⟨ifp, hstream, _, _⟩ := stream_eq_some_of_irrational hirr (n + 1)
  have hb : ifp.b = partialQuot α (n + 1) := by
    obtain ⟨ifp0, hstream0, hfr0, hfr0_pos⟩ := stream_eq_some_of_irrational hirr n
    have hsucc := IntFractPair.stream_succ_of_some hstream0 hfr0_pos.ne'
    rw [hstream] at hsucc
    injection hsucc with h_eq
    rw [h_eq]
    simp [IntFractPair.of, hfr0, partialQuot_succ]
  simp only [cfContsAux, hstream, hb, cfNum, cfDen, prevCfNum, prevCfDen]

/-- For every real number `α` and every `n : ℕ`, `1 ≤ cfDen α n`. -/
theorem one_le_cfDen (α : ℝ) (n : ℕ) : 1 ≤ cfDen α n := by
  have haux : ∀ r : ℕ, 1 ≤ (cfContsAux α (r + 1)).2 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      rcases r with _ | _ | r
      · rw [cfContsAux_one]
      · rw [cfContsAux]
        cases hs : IntFractPair.stream α 1 with
        | none => exact le_rfl
        | some ifp =>
          have hb : 1 ≤ ifp.b := IntFractPair.one_le_succ_nth_stream_b hs
          rw [cfContsAux_one, cfContsAux_zero]
          dsimp only
          omega
      · rw [cfContsAux]
        cases hs : IntFractPair.stream α (r + 2) with
        | none => exact ih (r + 1) (by omega)
        | some ifp =>
          have hb : 1 ≤ ifp.b := IntFractPair.one_le_succ_nth_stream_b hs
          have ih0 : 1 ≤ (cfContsAux α (r + 1)).2 := ih r (by omega)
          have ih1 : 1 ≤ (cfContsAux α (r + 2)).2 := ih (r + 1) (by omega)
          dsimp only
          nlinarith
  exact haux n

/-- Fibonacci lower bound `(Nat.fib (n + 1) : ℤ) ≤ cfDen α n` for irrational `α`. -/
theorem fib_succ_le_cfDen {α : ℝ} (hirr : Irrational α) (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ≤ cfDen α n := by
  have hfib : (Nat.fib (n + 1) : ℝ) ≤ (GenContFract.of α).dens n := by
    refine succ_nth_fib_le_of_nth_den ?_
    rcases n with _ | n
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none]
      obtain ⟨ifp, hstream, _, _⟩ := stream_eq_some_of_irrational hirr (n + 1)
      simp [hstream]
  rw [← coe_cfDen] at hfib
  exact Int.cast_le.mp hfib

/-- For every real number `α` and every `n : ℕ`, `cfDen α n` is strictly positive. -/
theorem cfDen_pos (α : ℝ) (n : ℕ) : 0 < cfDen α n :=
  zero_lt_one.trans_le (one_le_cfDen α n)

/-- For every real number `α` and every `n : ℕ`, `0 ≤ prevCfDen α n`. -/
theorem prevCfDen_nonneg (α : ℝ) (n : ℕ) : 0 ≤ prevCfDen α n := by
  rcases n with _ | n
  · simp
  · exact (cfDen_pos α n).le

/-- When `2 ≤ cfDen α n`, we have `0 < prevCfDen α n` and `prevCfDen α n < cfDen α n`. -/
theorem prevCfDen_pos_and_lt_of_two_le {α : ℝ} (hirr : Irrational α) {n : ℕ}
    (hq : 2 ≤ cfDen α n) : 0 < prevCfDen α n ∧ prevCfDen α n < cfDen α n := by
  rcases n with _ | _ | n
  · simp at hq
  · simp only [prevCfDen_succ, cfDen_zero]
    exact ⟨zero_lt_one, by omega⟩
  · have hrec := cfContsAux_succ_succ_of_irrational hirr (n + 1)
    rw [Prod.mk.injEq] at hrec
    have hq_eq : cfDen α (n + 2) =
        partialQuot α (n + 2) * cfDen α (n + 1) + prevCfDen α (n + 1) := hrec.2
    have hb : 1 ≤ partialQuot α (n + 2) := one_le_partialQuot_succ hirr (n + 1)
    have hq1 : 0 < cfDen α (n + 1) := cfDen_pos α (n + 1)
    have hq0 : 0 < prevCfDen α (n + 1) := cfDen_pos α n
    rw [prevCfDen_succ]
    refine ⟨hq1, ?_⟩
    nlinarith

/-- For an irrational number `α`, `(n : ℤ) ≤ cfDen α n` for all `n`. -/
theorem natCast_le_cfDen {α : ℝ} (hirr : Irrational α) (n : ℕ) :
    (n : ℤ) ≤ cfDen α n := by
  have hfib := fib_succ_le_cfDen hirr n
  have hlin : n ≤ Nat.fib (n + 1) := by
    rcases n with _ | _ | _ | _ | _ | n
    · decide
    · decide
    · decide
    · decide
    · decide
    · have h1 : n + 5 ≤ Nat.fib (n + 5) := Nat.le_fib_self (by omega)
      have h2 : Nat.fib (n + 5) ≤ Nat.fib (n + 1 + 1 + 1 + 1 + 1 + 1) := Nat.fib_le_fib_succ
      omega
  exact (Int.ofNat_le.mpr hlin).trans hfib

/-- Determinant identity $p_{n-1} q_n - p_n q_{n-1} = (-1)^n$ for regular continued fractions. -/
theorem prevCfNum_mul_cfDen_sub_cfNum_mul_prevCfDen {α : ℝ} (hirr : Irrational α) (n : ℕ) :
    prevCfNum α n * cfDen α n - cfNum α n * prevCfDen α n = (-1 : ℤ) ^ n := by
  apply Int.cast_inj (α := ℝ).mp
  push_cast
  rw [coe_prevCfNum, coe_cfDen, coe_cfNum, coe_prevCfDen, num_eq_conts_a, den_eq_conts_b,
    nth_cont_eq_succ_nth_contAux]
  rcases n with _ | n
  · simp [contsAux]
  · have hnot : ¬ (GenContFract.of α).TerminatedAt n := by
      rw [of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none]
      obtain ⟨ifp, hstream, _, _⟩ := stream_eq_some_of_irrational hirr (n + 1)
      simp [hstream]
    have hdet := (SimpContFract.of α).determinant hnot
    simp only [num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux] at hdet
    change ((GenContFract.of α).contsAux (n + 1)).a *
        ((GenContFract.of α).contsAux (n + 1 + 1)).b -
      ((GenContFract.of α).contsAux (n + 1)).b *
        ((GenContFract.of α).contsAux (n + 1 + 1)).a = (-1) ^ (n + 1) at hdet
    linear_combination hdet

/-- Equation (1): for irrational `α`,
$\alpha = \frac{p_n \theta_n + p_{n-1}}{q_n \theta_n + q_{n-1}}$
with nonzero denominator $q_n \theta_n + q_{n-1} > 0$. -/
theorem eq_mobius_completeQuot {α : ℝ} (hirr : Irrational α) (n : ℕ) :
    0 < (cfDen α n : ℝ) * completeQuot α n + (prevCfDen α n : ℝ) ∧
    α = ((cfNum α n : ℝ) * completeQuot α n + (prevCfNum α n : ℝ)) /
        ((cfDen α n : ℝ) * completeQuot α n + (prevCfDen α n : ℝ)) := by
  obtain ⟨ifp, hstream, hfr, hfr_pos⟩ := stream_eq_some_of_irrational hirr n
  have hcomp := compExactValue_correctness_of_stream_eq_some hstream
  have hfr_ne : ifp.fr ≠ 0 := hfr_pos.ne'
  have hinv : ifp.fr⁻¹ = completeQuot α n := by rw [hfr, inv_inv]
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hpq_nonneg : (0 : ℝ) ≤ prevCfDen α n := by exact_mod_cast prevCfDen_nonneg α n
  have hθ_pos : 0 < completeQuot α n := zero_lt_one.trans (one_lt_completeQuot hirr n)
  have hden_pos : 0 < (cfDen α n : ℝ) * completeQuot α n + (prevCfDen α n : ℝ) := by positivity
  refine ⟨hden_pos, ?_⟩
  conv_lhs => rw [hcomp]
  simp only [GenContFract.compExactValue, hfr_ne, ↓reduceIte, nextConts, nextNum, nextDen,
    one_mul, hinv, ← coe_prevCfNum, ← coe_prevCfDen, prevCfNum_succ, prevCfDen_succ]
  ring

/-- Signed version of Equation (2): for irrational `α`,
$\theta_n + \frac{q_{n-1}}{q_n} = \frac{(-1)^n}{q_n (q_n \alpha - p_n)}$. -/
theorem completeQuot_add_prevCfDen_div_cfDen_signed {α : ℝ} (hirr : Irrational α) (n : ℕ) :
    completeQuot α n + (prevCfDen α n : ℝ) / (cfDen α n : ℝ) =
      ((-1 : ℝ) ^ n) / ((cfDen α n : ℝ) * ((cfDen α n : ℝ) * α - (cfNum α n : ℝ))) := by
  obtain ⟨hden_pos, hα⟩ := eq_mobius_completeQuot hirr n
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hq_ne : (cfDen α n : ℝ) ≠ 0 := hq_pos.ne'
  have hdet : (prevCfNum α n : ℝ) * (cfDen α n : ℝ) - (cfNum α n : ℝ) * (prevCfDen α n : ℝ) =
      (-1 : ℝ) ^ n := by
    exact_mod_cast prevCfNum_mul_cfDen_sub_cfNum_mul_prevCfDen hirr n
  set p : ℝ := (cfNum α n : ℝ)
  set q : ℝ := (cfDen α n : ℝ)
  set p' : ℝ := (prevCfNum α n : ℝ)
  set q' : ℝ := (prevCfDen α n : ℝ)
  set θ : ℝ := completeQuot α n
  have hmul : q * α - p = (-1 : ℝ) ^ n / (q * θ + q') := by
    rw [hα]
    field_simp [hden_pos.ne']
    linear_combination hdet
  have hpow_ne : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [hmul]
  field_simp [hq_ne, hden_pos.ne', hpow_ne]

/-- Unsigned Equation (2): for irrational `α`, with $x_n = p_n / q_n$,
$\theta_n + \frac{q_{n-1}}{q_n} = \frac{1}{q_n \lvert q_n \alpha - p_n \rvert}
= \frac{1}{q_n^2 \lvert x_n - \alpha \rvert}$. -/
theorem completeQuot_add_prevCfDen_div_cfDen {α : ℝ} (hirr : Irrational α) (n : ℕ) :
    completeQuot α n + (prevCfDen α n : ℝ) / (cfDen α n : ℝ) =
      1 / ((cfDen α n : ℝ) * |(cfDen α n : ℝ) * α - (cfNum α n : ℝ)|) ∧
    completeQuot α n + (prevCfDen α n : ℝ) / (cfDen α n : ℝ) =
      1 / ((cfDen α n : ℝ) ^ 2 * |((α.convergent n : ℚ) : ℝ) - α|) := by
  have hpq_nonneg : (0 : ℝ) ≤ prevCfDen α n := by exact_mod_cast prevCfDen_nonneg α n
  have hθ_pos : 0 < completeQuot α n := zero_lt_one.trans (one_lt_completeQuot hirr n)
  have hsigned := completeQuot_add_prevCfDen_div_cfDen_signed hirr n
  set p : ℝ := (cfNum α n : ℝ)
  set q : ℝ := (cfDen α n : ℝ)
  have hq_pos : 0 < q := Int.cast_pos.mpr (cfDen_pos α n)
  have hLHS_pos : 0 < completeQuot α n + (prevCfDen α n : ℝ) / q := by positivity
  have habs_lhs : |completeQuot α n + (prevCfDen α n : ℝ) / q| =
      completeQuot α n + (prevCfDen α n : ℝ) / q := abs_of_pos hLHS_pos
  have h1 : completeQuot α n + (prevCfDen α n : ℝ) / q =
      1 / (q * |q * α - p|) := by
    calc completeQuot α n + (prevCfDen α n : ℝ) / q
        = |completeQuot α n + (prevCfDen α n : ℝ) / q| := habs_lhs.symm
      _ = |((-1 : ℝ) ^ n) / (q * (q * α - p))| := by rw [hsigned]
      _ = 1 / (q * |q * α - p|) := by
          rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_mul, abs_of_pos hq_pos]
  refine ⟨h1, ?_⟩
  rw [h1, convergent_cast_eq_div]
  have hdiff : |q * α - p| = q * |p / q - α| := by
    calc |q * α - p| = |-(q * (p / q - α))| := by
          congr 1
          field_simp [hq_pos.ne']
          ring
      _ = |q * (p / q - α)| := abs_neg _
      _ = q * |p / q - α| := by rw [abs_mul, abs_of_pos hq_pos]
  rw [hdiff]
  ring

/-! ### Bombieri--van der Poorten definitions and Section 1 algebraic identities -/

/-- The algebraic distance $d_n = \lvert p_n^m - k q_n^m \rvert$ associated to the `n`-th
convergent $p_n / q_n$ of $\alpha = \sqrt[m]{k}$. -/
noncomputable def algDist (m k : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  |(cfNum α n : ℝ) ^ m - (k : ℝ) * (cfDen α n : ℝ) ^ m|

/-- The leading approximation term $H_n = \frac{m p_n^{m-1}}{d_n q_n}$. -/
noncomputable def leadingTerm (m k : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  (m : ℝ) * (cfNum α n : ℝ) ^ (m - 1) / (algDist m k α n * (cfDen α n : ℝ))

/-- The degree-$m$ algebraic linearization error term
$V_n^{(m)} = \frac{q_n^{m-2}}{d_n} \left( \sum_{j=0}^{m-1} x_n^j \alpha^{m-1-j} - m x_n^{m-1}
\right)$. -/
noncomputable def algCorrTerm (m k : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  let x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
  ((cfDen α n : ℝ) ^ (m - 2) / algDist m k α n) *
    ((∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j)) - (m : ℝ) * x_n ^ (m - 1))

/-- The remainder term $R_n = V_n^{(m)} - \frac{q_{n-1}}{q_n}$. -/
noncomputable def remainderTerm (m k : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  algCorrTerm m k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ)

theorem algDist_def (m k : ℕ) (α : ℝ) (n : ℕ) :
    algDist m k α n = |(cfNum α n : ℝ) ^ m - (k : ℝ) * (cfDen α n : ℝ) ^ m| := rfl

theorem leadingTerm_def (m k : ℕ) (α : ℝ) (n : ℕ) :
    leadingTerm m k α n =
      (m : ℝ) * (cfNum α n : ℝ) ^ (m - 1) / (algDist m k α n * (cfDen α n : ℝ)) := rfl

theorem remainderTerm_def (m k : ℕ) (α : ℝ) (n : ℕ) :
    remainderTerm m k α n = algCorrTerm m k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ) := rfl

/-- For irrational $\alpha = \sqrt[m]{k}$ ($m \ne 0$), the algebraic distance $d_n$ is strictly
positive for every convergent $n$. -/
theorem algDist_pos {m k : ℕ} (hm : m ≠ 0) (hirr : Irrational (realNthRoot m k)) (n : ℕ) :
    0 < algDist m k (realNthRoot m k) n := by
  set α := realNthRoot m k
  have hk_ne : k ≠ 0 := by
    rintro rfl
    have h0 : α = 0 := by
      simp only [α, realNthRoot_def, Nat.cast_zero]
      exact Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hm))
    exact hirr.ne_zero h0
  have hα_pos : 0 < α := realNthRoot_pos (Nat.pos_of_ne_zero hk_ne)
  rw [algDist_def, abs_pos, sub_ne_zero]
  intro heq
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hq_ne : (cfDen α n : ℝ) ≠ 0 := hq_pos.ne'
  have hx_pow : ((cfNum α n : ℝ) / (cfDen α n : ℝ)) ^ m = α ^ m := by
    rw [div_pow, div_eq_iff (pow_ne_zero m hq_ne), heq, realNthRoot_pow hm]
  have habs_pow : |(cfNum α n : ℝ) / (cfDen α n : ℝ)| ^ m = α ^ m := by
    rw [← abs_pow, hx_pow, abs_of_pos (pow_pos hα_pos m)]
  have habs_eq : |(cfNum α n : ℝ) / (cfDen α n : ℝ)| = α :=
    (pow_left_inj₀ (abs_nonneg _) hα_pos.le hm).mp habs_pow
  rcases le_or_gt 0 ((cfNum α n : ℝ) / (cfDen α n : ℝ)) with hnn | hneg
  · rw [abs_of_nonneg hnn] at habs_eq
    exact hirr ⟨(cfNum α n : ℚ) / (cfDen α n : ℚ), by push_cast; exact habs_eq⟩
  · rw [abs_of_neg hneg] at habs_eq
    exact hirr ⟨-((cfNum α n : ℚ) / (cfDen α n : ℚ)), by push_cast; exact habs_eq⟩

/-- Equation (3): for $\alpha = \sqrt[m]{k}$ ($m \ne 0$, $k > 0$),
$d_n = q_n^m \lvert x_n - \alpha \rvert \sum_{j=0}^{m-1} x_n^j \alpha^{m-1-j}$. -/
theorem algDist_eq_mul_geomSum {m k : ℕ} (hm : m ≠ 0) (hk : 0 < k) (n : ℕ) :
    let α := realNthRoot m k
    let x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
    algDist m k α n =
      (cfDen α n : ℝ) ^ m * |x_n - α| * (∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j)) := by
  intro α x_n
  have hx_eq : x_n = (cfNum α n : ℝ) / (cfDen α n : ℝ) := convergent_cast_eq_div α n
  have hα_pos : 0 < α := realNthRoot_pos hk
  have hq_pos : (0 : ℝ) < cfDen α n := by exact_mod_cast (zero_lt_one.trans_le (one_le_cfDen α n))
  have hgeom : x_n ^ m - α ^ m = (x_n - α) * (∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j)) := by
    rw [mul_comm]
    exact (geom_sum₂_mul x_n α m).symm
  have haux_nonneg : ∀ r : ℕ, 0 ≤ (cfContsAux α r).1 ∧ 0 ≤ (cfContsAux α r).2 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      rcases r with _ | _ | r
      · simp only [cfContsAux_zero]
        exact ⟨zero_le_one, le_rfl⟩
      · rw [cfContsAux_one]
        exact ⟨Int.floor_nonneg.mpr hα_pos.le, zero_le_one⟩
      · simp only [cfContsAux]
        cases hs : IntFractPair.stream α (r + 1) with
        | none => exact ih (r + 1) (by omega)
        | some ifp =>
          have hb : 0 ≤ ifp.b :=
            zero_le_one.trans (IntFractPair.one_le_succ_nth_stream_b hs)
          have ih0 := ih r (by omega)
          have ih1 := ih (r + 1) (by omega)
          exact ⟨by nlinarith, by nlinarith⟩
  have hx_nonneg : 0 ≤ x_n := by
    rw [hx_eq]
    have hnum : (0 : ℝ) ≤ cfNum α n := by exact_mod_cast (haux_nonneg (n + 1)).1
    exact div_nonneg hnum hq_pos.le
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hx_nonneg j) (pow_nonneg hα_pos.le _)
  set p : ℝ := (cfNum α n : ℝ)
  set q : ℝ := (cfDen α n : ℝ)
  have hpow_eq : p ^ m - (k : ℝ) * q ^ m = q ^ m * (x_n ^ m - α ^ m) := by
    rw [hx_eq, div_pow, realNthRoot_pow hm]
    field_simp [hq_pos.ne']
  rw [algDist_def, hpow_eq, hgeom, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq_pos.le m),
    abs_of_nonneg hsum_nonneg, mul_assoc]

/-- Equation (4): for irrational $\alpha = \sqrt[m]{k}$ ($m \ge 2$),
$\frac{1}{q_n^2 \lvert x_n - \alpha \rvert}
= \frac{q_n^{m-2}}{d_n} \sum_{j=0}^{m-1} x_n^j \alpha^{m-1-j}$. -/
theorem one_div_cfDen_sq_mul_abs_sub_eq {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) (n : ℕ) :
    let α := realNthRoot m k
    let x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
    1 / ((cfDen α n : ℝ) ^ 2 * |x_n - α|) =
      ((cfDen α n : ℝ) ^ (m - 2) / algDist m k α n) *
        (∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j)) := by
  intro α x_n
  have hm0 : m ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hd_pos : 0 < algDist m k α n := algDist_pos hm0 hirr n
  have hd_eq : algDist m k α n =
      (cfDen α n : ℝ) ^ m * |x_n - α| * (∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j)) :=
    algDist_eq_mul_geomSum hm0 hk n
  have hx_ne : |x_n - α| ≠ 0 := by
    rw [abs_ne_zero, sub_ne_zero]
    intro hxeq
    dsimp only [x_n, α] at hxeq
    exact hirr ⟨(realNthRoot m k).convergent n, hxeq⟩
  have hsum_ne : ∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hd_eq
    linarith
  set q : ℝ := (cfDen α n : ℝ)
  have hq_pow : q ^ (m - 2) * q ^ 2 = q ^ m := by
    rw [← pow_add]
    congr 1
    omega
  rw [hd_eq, ← hq_pow]
  field_simp [hq_pos.ne', hx_ne, hsum_ne]

/-- Equation (5) rewritten via $x_n = p_n / q_n$:
$H_n = \frac{q_n^{m-2}}{d_n} \cdot m x_n^{m-1}$ for $m \ge 2$. -/
theorem leadingTerm_eq_cfDen_pow_mul {m k : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    let α := realNthRoot m k
    let x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
    leadingTerm m k α n =
      ((cfDen α n : ℝ) ^ (m - 2) / algDist m k α n) * ((m : ℝ) * x_n ^ (m - 1)) := by
  intro α x_n
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hx_eq : x_n = (cfNum α n : ℝ) / (cfDen α n : ℝ) := convergent_cast_eq_div α n
  rw [leadingTerm_def, hx_eq, div_pow]
  set p : ℝ := (cfNum α n : ℝ)
  set q : ℝ := (cfDen α n : ℝ)
  have hpow : q ^ (m - 2) * q = q ^ (m - 1) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [← hpow]
  field_simp [hq_pos.ne']

/-- Equations (6)--(8): exact Bombieri--van der Poorten decomposition
$\theta_n = H_n + R_n$ with $R_n = V_n^{(m)} - \frac{q_{n-1}}{q_n}$ for all $m \ge 2$. -/
theorem completeQuot_eq_leadingTerm_add_remainderTerm {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) (n : ℕ) :
    let α := realNthRoot m k
    completeQuot α n = leadingTerm m k α n + remainderTerm m k α n := by
  intro α
  have h2 := (completeQuot_add_prevCfDen_div_cfDen hirr n).2
  have h3 := one_div_cfDen_sq_mul_abs_sub_eq hm hk hirr n
  have h4 := leadingTerm_eq_cfDen_pow_mul (k := k) hm n
  dsimp only at h3 h4
  have hθ : completeQuot α n =
      ((cfDen α n : ℝ) ^ (m - 2) / algDist m k α n) *
        (∑ j ∈ Finset.range m, ((α.convergent n : ℚ) : ℝ) ^ j * α ^ (m - 1 - j)) -
      (prevCfDen α n : ℝ) / (cfDen α n : ℝ) := by
    linarith [h2, h3]
  rw [hθ, h4, remainderTerm_def, algCorrTerm]
  ring

end Papers.arxiv_2603_00571
