module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell C. Siegel, "The Hydra Map and Numen
   Formalisms for Collatz-Type Problems", arXiv:2601.17030 (v4),
   https://arxiv.org/abs/2601.17030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Papers.arxiv_2601_17030.HydraDefs
public import Papers.arxiv_2601_17030.PAdicRing

import all Papers.arxiv_2601_17030.HydraDefs
import all Papers.arxiv_2601_17030.PAdicRing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Correspondence Principle and Rationality of Numens

Formalizes Section 6 (Remark on rational $p$-adic integers and Theorem `thm:CP`, the
Correspondence Principle) of Maxwell C. Siegel, *The Hydra Map and Numen Formalisms for
Collatz-Type Problems* (`arXiv:2601.17030v4`).

## Main declarations

- `IsNatPAdic`, `IsRationalPAdic`, `periodicPAdic`: natural, rational, and purely periodic
  elements $B_p(w)$ of `PAdicBase p`, together with their base-$p$ digit characterizations
  (`isNatPAdic_iff_eventually_zero_digit`, `isRationalPAdic_iff_eventuallyPeriodic_digit`,
  `periodicPAdic_mul_one_sub_pow`).
- `HydraMap.scalarMult`, `HydraMap.scalarMultFin`, `absOfNormedFieldHom`: scalar multiplier
  extraction for scalar $\Lambda$-Hydra maps and absolute values induced by normed-field
  embeddings.
- `tendsto_numen_periodicPAdic`, `numen_rational_mem_range`: convergence of $X_H(B_p(w))$ under
  contraction and rationality of convergent numens $X_H(\mathfrak{z}) \in K$ for
  $\mathfrak{z} \in \mathbb{Z}_p \cap \mathbb{Q}$.
- `denom_ideal_eq`, `valuation_branch_scalar_of_le`, `exists_place_expanding_of_isIntegral`,
  `branch_eq_of_valuation_le_one`, `properNumenNat_notMem_range_of_pos`: Dedekind-domain
  $\Lambda$-integrality and non-archimedean valuation analysis for integral scalar $\Lambda$-Hydra
  maps.
- `correspondence_part1`, `correspondence_part1_nonzero`: Theorem `thm:CP` (`v4`) characterizing
  periodic points $z \in R$ of a proper, centered, integral, scalar $\Lambda$-Hydra map via
  rational $p$-adic integers $\mathfrak{z} \in \mathbb{Z}_p \cap \mathbb{Q}$ (and non-natural
  $\mathfrak{z} \in (\mathbb{Z}_p \setminus \mathbb{N}_0) \cap \mathbb{Q}$ for $z \neq 0$).
- `shortenedCollatz_contracting`, `shortenedCollatz_expanding_two`,
  `shortenedCollatz_correspondence_nonvacuous`: verification of the hypotheses and joint
  non-vacuity of Theorem `thm:CP` on the shortened Collatz map $T_3$ at $z = 0$ and $z = 1$.

## Source correspondence

- Section 6 (`Hydra_Map_Formalism.tex:1435-1462`): Remark on $\mathfrak{z} \in \mathbb{Z}_p \cap
  \mathbb{Q}$ and $X_H(\mathfrak{z}) \in K$.
- Section 6 (`Hydra_Map_Formalism.tex:1494-1508`): Theorem `thm:CP` (Correspondence Principle,
  `v4`).

## Formalization notes

None. (`thm:CP` in `v4` holds directly for all $z \in \mathcal{O}_K$ and
$\mathfrak{z} \in \mathbb{Z}_p \cap \mathbb{Q}$ under $K$-linearity; the necessity of
$K$-linearity is shown in `CorrespondenceCounterexamples.lean`.)
-/

public section

namespace Papers.arxiv_2601_17030

/-! ### Natural, Rational, and Purely Periodic Elements of `PAdicBase p` -/

section PAdicRational

/-- Predicate asserting that `z ∈ PAdicBase p` is a natural number. -/
def IsNatPAdic {p : ℕ} (z : PAdicBase p) : Prop :=
  ∃ n : ℕ, z = (n : PAdicBase p)

/-- Predicate asserting that `z ∈ PAdicBase p` is rational (`b * z = a` with `b > 0`,
`p.Coprime b`). -/
def IsRationalPAdic (p : ℕ) (z : PAdicBase p) : Prop :=
  ∃ (a : ℤ) (b : ℕ), 0 < b ∧ p.Coprime b ∧ (b : PAdicBase p) * z = (a : PAdicBase p)

/-- The purely periodic `p`-adic integer obtained by repeating a nonempty base-`p` digit block `w`,
realizing `B_p(n) = n / (1 - p^{|w|})` from Section 6. -/
noncomputable def periodicPAdic {p : ℕ} (w : List (Fin p)) (hw : w ≠ []) : PAdicBase p :=
  PAdicBase.ofDigits
    fun k ↦ w.get ⟨k % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hw)⟩

/-- List of the first `n` base-`p` Hensel digits of `z ∈ PAdicBase p`. -/
noncomputable def digitList {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (z : PAdicBase p) : List (Fin p) :=
  List.ofFn fun i : Fin n ↦ PAdicBase.digit hp i.val z

@[simp]
lemma digitList_length {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (z : PAdicBase p) :
    (digitList hp n z).length = n := by simp [digitList]

@[simp]
lemma digitList_zero {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) : digitList hp 0 z = [] := by
  simp [digitList]

lemma digit_shift_iterate {p : ℕ} (hp : 2 ≤ p) (m k : ℕ) (z : PAdicBase p) :
    PAdicBase.digit hp k ((PAdicBase.shift hp)^[m] z) = PAdicBase.digit hp (m + k) z := by
  induction m generalizing k with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', PAdicBase.digit_shift, ih]; congr 1; omega

lemma eq_pow_mul_shift_iterate_add_apprPow {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (z : PAdicBase p) :
    z = (p : PAdicBase p) ^ k * (PAdicBase.shift hp)^[k] z +
      (PAdicBase.apprPow k z : PAdicBase p) := by
  induction k with
  | zero => simp [PAdicBase.apprPow_zero hp]
  | succ k ih =>
    have hstep := PAdicBase.mul_p_add_digit_zero hp ((PAdicBase.shift hp)^[k] z)
    rw [digit_shift_iterate hp k 0 z, add_zero,
      ← Function.iterate_succ_apply' (PAdicBase.shift hp) k z] at hstep
    rw [PAdicBase.apprPow_succ hp k z, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ']
    nth_rw 1 [ih, ← hstep]; ring

lemma digSum_digitList {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (z : PAdicBase p) :
    digSum (digitList hp n z) = PAdicBase.apprPow n z := by
  induction n with
  | zero => simp [digitList, PAdicBase.apprPow_zero hp]
  | succ n ih =>
    have hof : digitList hp (n + 1) z = digitList hp n z ++ [PAdicBase.digit hp n z] := by
      rw [digitList, List.ofFn_succ', List.concat_eq_append]; rfl
    rw [hof, digSum_append, ih, digitList_length, digSum_cons, digSum_nil, mul_zero, add_zero,
      PAdicBase.apprPow_succ hp, mul_comm]

lemma digitList_add {p : ℕ} (hp : 2 ≤ p) (a b : ℕ) (z : PAdicBase p) :
    digitList hp (a + b) z =
      digitList hp a z ++ digitList hp b ((PAdicBase.shift hp)^[a] z) := by
  apply List.ext_getElem
  · simp [digitList]
  · intro i _ _; simp only [digitList, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hia
    · simp
    · simp only [digit_shift_iterate]; congr 1; omega

private lemma mul_p_left_cancel {p : ℕ} (hp : 2 ≤ p) {x y : PAdicBase p}
    (h : (p : PAdicBase p) * x = (p : PAdicBase p) * y) : x = y := by
  have hx := PAdicBase.shift_mul_p_add hp x ⟨0, by omega⟩
  have hy := PAdicBase.shift_mul_p_add hp y ⟨0, by omega⟩
  simp only [Nat.cast_zero, add_zero] at hx hy; rw [← hx, h, hy]

private lemma mul_coprime_left_cancel {p b : ℕ} (hcop : p.Coprime b)
    {x y : PAdicBase p} (h : (b : PAdicBase p) * x = (b : PAdicBase p) * y) : x = y := by
  refine PAdicBase.ext_toZModPow fun n ↦ ?_
  have h1 := congr_arg (PAdicBase.toZModPow p n) h
  simp only [map_mul, PAdicBase.toZModPow_natCast] at h1
  exact ((ZMod.isUnit_iff_coprime b (p ^ n)).mpr (hcop.pow_left n).symm).mul_left_cancel h1

private lemma digit_natCast_eq_zero_of_lt {p : ℕ} (hp : 2 ≤ p) {n k : ℕ} (h : n < p ^ k) :
    PAdicBase.digit hp k (n : PAdicBase p) = ⟨0, by omega⟩ := by
  have h1 : n < p ^ (k + 1) := lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
  apply Fin.ext; change PAdicBase.apprPow (k + 1) (n : PAdicBase p) / p ^ k = 0
  rw [PAdicBase.apprPow_natCast hp, Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h]

/-- Characterization of natural numbers in `PAdicBase p`: `z ∈ ℕ` iff its base-`p` digits are
eventually zero. -/
theorem isNatPAdic_iff_eventually_zero_digit {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) :
    IsNatPAdic z ↔ ∃ M, ∀ k ≥ M, PAdicBase.digit hp k z = ⟨0, by omega⟩ := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, fun k hk ↦ digit_natCast_eq_zero_of_lt hp (lt_of_lt_of_le
      (Nat.lt_two_pow_self (n := n))
      (le_trans (Nat.pow_le_pow_left hp n) (Nat.pow_le_pow_right (by omega) hk)))⟩
  · rintro ⟨M, hM⟩
    refine ⟨PAdicBase.apprPow M z, PAdicBase.ext_digit hp fun k ↦ ?_⟩
    by_cases hk : k < M
    · apply Fin.ext
      change PAdicBase.apprPow (k + 1) z / p ^ k =
        PAdicBase.apprPow (k + 1) (PAdicBase.apprPow M z : PAdicBase p) / p ^ k
      rw [PAdicBase.apprPow_natCast hp, PAdicBase.apprPow_mod_eq hp (Nat.succ_le_of_lt hk) z]
    · push Not at hk; rw [hM k hk, digit_natCast_eq_zero_of_lt hp
        (lt_of_lt_of_le (PAdicBase.apprPow_lt hp M z) (Nat.pow_le_pow_right (by omega) hk))]

lemma periodicPAdic_digit {p : ℕ} (hp : 2 ≤ p) (w : List (Fin p)) (hw : w ≠ []) (k : ℕ) :
    PAdicBase.digit hp k (periodicPAdic w hw) =
      w.get ⟨k % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hw)⟩ :=
  PAdicBase.digit_ofDigits hp _ k

lemma periodicPAdic_shift_iterate {p : ℕ} (hp : 2 ≤ p) (w : List (Fin p)) (hw : w ≠ []) :
    (PAdicBase.shift hp)^[w.length] (periodicPAdic w hw) = periodicPAdic w hw := by
  refine PAdicBase.ext_digit hp fun k ↦ ?_
  rw [digit_shift_iterate, periodicPAdic_digit, periodicPAdic_digit]
  congr 1; exact Fin.ext (Nat.add_mod_left w.length k)

lemma periodicPAdic_digitList_length {p : ℕ} (hp : 2 ≤ p) (w : List (Fin p)) (hw : w ≠ []) :
    digitList hp w.length (periodicPAdic w hw) = w := by
  apply List.ext_getElem
  · simp
  · intro i _ hi; simp only [digitList, List.getElem_ofFn, periodicPAdic_digit, List.get_eq_getElem]
    congr 1; exact Nat.mod_eq_of_lt hi

lemma periodicPAdic_apprPow_length {p : ℕ} (hp : 2 ≤ p) (w : List (Fin p)) (hw : w ≠ []) :
    PAdicBase.apprPow w.length (periodicPAdic w hw) = digSum w := by
  rw [← digSum_digitList hp w.length, periodicPAdic_digitList_length hp w hw]

/-- Algebraic identity `(1 - p^{|w|}) * B_p(w) = DigSum_p(w)` in `PAdicBase p` matching
`B_p(n) = n / (1 - p^{λ_p(n)})`. -/
theorem periodicPAdic_mul_one_sub_pow {p : ℕ} (hp : 2 ≤ p) (w : List (Fin p)) (hw : w ≠ []) :
    (1 - (p : PAdicBase p) ^ w.length) * periodicPAdic w hw = (digSum w : PAdicBase p) := by
  have heq := eq_pow_mul_shift_iterate_add_apprPow hp w.length (periodicPAdic w hw)
  rw [periodicPAdic_shift_iterate hp w hw, periodicPAdic_apprPow_length hp w hw] at heq
  rw [sub_mul, one_mul]; nth_rw 1 [heq]; ring

/-- Every purely periodic `p`-adic integer `periodicPAdic w hw` is rational. -/
theorem periodicPAdic_isRationalPAdic {p : ℕ} (hp : 2 ≤ p) (w : List (Fin p)) (hw : w ≠ []) :
    IsRationalPAdic p (periodicPAdic w hw) := by
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  have hpow : 1 < p ^ w.length := one_lt_pow₀ (by omega : 1 < p) (Nat.ne_of_gt hlen)
  have hcop : p.Coprime (p ^ w.length - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hsub := Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_left _ _)
      (dvd_pow_self p (Nat.ne_of_gt hlen))) (Nat.gcd_dvd_right p (p ^ w.length - 1))
    rw [show p ^ w.length - (p ^ w.length - 1) = 1 by omega] at hsub; exact Nat.dvd_one.mp hsub
  refine ⟨-(digSum w : ℤ), p ^ w.length - 1, by omega, hcop, ?_⟩
  rw [Nat.cast_sub (le_of_lt hpow), Nat.cast_pow, Nat.cast_one,
    show ((p : PAdicBase p) ^ w.length - 1) * periodicPAdic w hw =
      -((1 - (p : PAdicBase p) ^ w.length) * periodicPAdic w hw) by ring,
    periodicPAdic_mul_one_sub_pow hp w hw]; push_cast; rfl

/-- A purely periodic `p`-adic integer whose repeating block has a nonzero digit is not in `ℕ`. -/
theorem periodicPAdic_not_isNatPAdic_of_exists_ne_zero {p : ℕ} (hp : 2 ≤ p)
    (w : List (Fin p)) (hw : w ≠ []) (hne : ∃ j ∈ w, j.val ≠ 0) :
    ¬ IsNatPAdic (periodicPAdic w hw) := by
  rw [isNatPAdic_iff_eventually_zero_digit hp]
  rintro ⟨M, hM⟩; obtain ⟨j, hjmem, hjne⟩ := hne; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hjmem
  have hdig := congr_arg Fin.val (hM (M * w.length + i)
    (by have := Nat.le_mul_of_pos_right M (List.length_pos_of_ne_nil hw); omega))
  rw [periodicPAdic_digit hp w hw, List.get_eq_getElem] at hdig
  have hmod : (M * w.length + i) % w.length = i := by
    rw [show M * w.length + i = i + w.length * M by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  simp only [hmod] at hdig; exact hjne hdig

private lemma eventuallyPeriodic_shift_eq {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p)
    (M T : ℕ) (hT : 0 < T)
    (hper : ∀ k ≥ M, PAdicBase.digit hp (k + T) z = PAdicBase.digit hp k z) :
    ∃ hw : digitList hp T ((PAdicBase.shift hp)^[M] z) ≠ [],
      (PAdicBase.shift hp)^[M] z =
        periodicPAdic (digitList hp T ((PAdicBase.shift hp)^[M] z)) hw := by
  set w := digitList hp T ((PAdicBase.shift hp)^[M] z)
  have hw : w ≠ [] := fun h ↦ by have := congr_arg List.length h; simp [w] at this; omega
  refine ⟨hw, PAdicBase.ext_digit hp fun k ↦ ?_⟩
  rw [digit_shift_iterate, periodicPAdic_digit hp w hw k,
    show w.get ⟨k % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hw)⟩ =
      PAdicBase.digit hp (M + k % T) z by
        simp [w, digitList, List.get_eq_getElem, digit_shift_iterate]]
  have hper_mul : ∀ q, PAdicBase.digit hp (M + (q * T + k % T)) z =
      PAdicBase.digit hp (M + k % T) z := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show M + ((q + 1) * T + k % T) = (M + (q * T + k % T)) + T by ring,
        hper _ (by omega), ih]
  rw [show M + k = M + ((k / T) * T + k % T) by
    linarith [Nat.div_add_mod k T, mul_comm T (k / T)]]
  exact hper_mul (k / T)

private lemma exists_ne_zero_period_of_not_isNat {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p)
    (hnotnat : ¬ IsNatPAdic z) (M T : ℕ) (hT : 0 < T)
    (hper : ∀ k ≥ M, PAdicBase.digit hp (k + T) z = PAdicBase.digit hp k z) :
    ∃ d ∈ digitList hp T ((PAdicBase.shift hp)^[M] z), d.val ≠ 0 := by
  obtain ⟨hw, hsh⟩ := eventuallyPeriodic_shift_eq hp z M T hT hper
  by_contra hall; push Not at hall
  refine hnotnat ((isNatPAdic_iff_eventually_zero_digit hp z).mpr ⟨M, fun k hk ↦ ?_⟩)
  have h1 := congr_arg (PAdicBase.digit hp (k - M)) hsh
  rw [digit_shift_iterate, show M + (k - M) = k by omega, periodicPAdic_digit] at h1
  rw [h1]; exact Fin.ext (hall _ (List.get_mem _ _))

/-- Characterization of rational `p`-adic integers: `z ∈ ℤ_p ∩ ℚ` iff its base-`p` Hensel digits
are eventually periodic. -/
theorem isRationalPAdic_iff_eventuallyPeriodic_digit {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) :
    IsRationalPAdic p z ↔
      ∃ M T, 0 < T ∧ ∀ k ≥ M, PAdicBase.digit hp (k + T) z = PAdicBase.digit hp k z := by
  constructor
  · rintro ⟨a₀, b, hbpos, hcop, hab⟩
    let aSeq : ℕ → ℤ := fun k ↦ Nat.rec (motive := fun _ ↦ ℤ) a₀
      (fun n a ↦ (a - (b : ℤ) * ((PAdicBase.digit hp n z).val : ℤ)) / (p : ℤ)) k
    have hstep_dvd : ∀ k, (b : PAdicBase p) * (PAdicBase.shift hp)^[k] z = (aSeq k : PAdicBase p) →
        (p : ℤ) * aSeq (k + 1) = aSeq k - (b : ℤ) * ((PAdicBase.digit hp k z).val : ℤ) ∧
        (b : PAdicBase p) * (PAdicBase.shift hp)^[k + 1] z = (aSeq (k + 1) : PAdicBase p) := by
      intro k hk
      have hsh := PAdicBase.mul_p_add_digit_zero hp ((PAdicBase.shift hp)^[k] z)
      rw [digit_shift_iterate hp k 0 z, add_zero,
        ← Function.iterate_succ_apply' (PAdicBase.shift hp) k z] at hsh
      have hmul : ((aSeq k - (b : ℤ) * ((PAdicBase.digit hp k z).val : ℤ) : ℤ) : PAdicBase p) =
          (p : PAdicBase p) * ((b : PAdicBase p) * (PAdicBase.shift hp)^[k + 1] z) := by
        push_cast; rw [← hk, ← hsh]; ring
      have hdvd : (p : ℤ) ∣ aSeq k - (b : ℤ) * ((PAdicBase.digit hp k z).val : ℤ) := by
        have hz1 := congr_arg (PAdicBase.toZModPow p 1) hmul
        rw [PAdicBase.toZModPow_intCast, map_mul, PAdicBase.toZModPow_natCast,
          show (p : ZMod (p ^ 1)) = ((p ^ 1 : ℕ) : ZMod (p ^ 1)) by simp,
          ZMod.natCast_self, zero_mul, pow_one] at hz1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz1
      have heq := Int.mul_ediv_cancel' hdvd
      exact ⟨heq, mul_p_left_cancel hp (by rw [← hmul, ← heq]; push_cast; rfl)⟩
    have ha_eq : ∀ k, (b : PAdicBase p) * (PAdicBase.shift hp)^[k] z = (aSeq k : PAdicBase p) := by
      intro k; induction k with
      | zero => simpa [aSeq] using hab
      | succ k ih => exact (hstep_dvd k ih).2
    let B : ℤ := max |a₀| (b : ℤ)
    have hbound : ∀ k, aSeq k ∈ Finset.Icc (-B) B := by
      intro k; induction k with
      | zero => exact Finset.mem_Icc.mpr (abs_le.mp (le_max_left _ _))
      | succ k ih =>
        rw [Finset.mem_Icc] at ih ⊢
        have hrel := (hstep_dvd k (ha_eq k)).1
        have hbB : (b : ℤ) ≤ B := le_max_right _ _
        have hdig := (PAdicBase.digit hp k z).isLt
        exact ⟨le_of_mul_le_mul_left (by nlinarith) (by omega : (0 : ℤ) < p),
          le_of_mul_le_mul_left (by nlinarith) (by omega : (0 : ℤ) < p)⟩
    obtain ⟨i, j, hij, hfeq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨aSeq k, hbound k⟩ : Finset.Icc (-B) B))
    have hshift_eq : (PAdicBase.shift hp)^[i] z = (PAdicBase.shift hp)^[j] z :=
      mul_coprime_left_cancel hcop (by rw [ha_eq i, ha_eq j, show aSeq i = aSeq j from
        congr_arg Subtype.val hfeq])
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hfeq.symm hshift_eq.symm (by omega)
    refine ⟨i, j - i, by omega, fun k hk ↦ ?_⟩
    have h1 := congr_arg (PAdicBase.digit hp (k - i)) hshift_eq
    rw [digit_shift_iterate, digit_shift_iterate, show i + (k - i) = k by omega,
      show j + (k - i) = k + (j - i) by omega] at h1
    exact h1.symm
  · rintro ⟨M, T, hT, hper⟩
    obtain ⟨hw, hshift⟩ := eventuallyPeriodic_shift_eq hp z M T hT hper
    have hdecomp := eq_pow_mul_shift_iterate_add_apprPow hp M z; rw [hshift] at hdecomp
    obtain ⟨a, b, hbpos, hcop, hab⟩ := periodicPAdic_isRationalPAdic hp _ hw
    refine ⟨((p ^ M : ℕ) : ℤ) * a + (b : ℤ) * (PAdicBase.apprPow M z : ℤ), b, hbpos, hcop, ?_⟩
    push_cast; conv_lhs => rw [hdecomp]
    rw [mul_add, mul_left_comm, hab]

private lemma ofNatDigits_ne_nil {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    ofNatDigits hp n ≠ [] := by
  rw [ofNatDigits_pos hp hn]
  exact List.cons_ne_nil _ _

private lemma ofNatDigits_getLast_ne_zero {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    ((ofNatDigits hp n).getLast (ofNatDigits_ne_nil hp hn)).val ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hpos : ofNatDigits hp n =
        ⟨n % p, Nat.mod_lt _ (by omega)⟩ :: ofNatDigits hp (n / p) :=
      ofNatDigits_pos hp hn
    by_cases hlt : n < p
    · have hdiv : n / p = 0 := Nat.div_eq_of_lt hlt
      have hsingle : ofNatDigits hp n = [⟨n % p, Nat.mod_lt _ (by omega)⟩] := by
        rw [hpos, hdiv, ofNatDigits_zero]
      simp only [hsingle, List.getLast_singleton]
      change n % p ≠ 0
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · have hdiv_pos : 1 ≤ n / p := Nat.div_pos (not_lt.mp hlt) (by omega)
      have hdiv_lt : n / p < n := Nat.div_lt_self hn (by omega)
      have htail : ofNatDigits hp (n / p) ≠ [] := ofNatDigits_ne_nil hp hdiv_pos
      have heq : (ofNatDigits hp n).getLast (ofNatDigits_ne_nil hp hn) =
          (ofNatDigits hp (n / p)).getLast htail := by
        have hfn : ∀ (a : Fin p) (l : List (Fin p)),
            l = a :: ofNatDigits hp (n / p) →
            ∀ (h₁ : l ≠ []), l.getLast h₁ = (ofNatDigits hp (n / p)).getLast htail := by
          rintro _ _ rfl _; exact List.getLast_cons htail
        exact hfn _ _ hpos _
      rw [heq]
      exact ih (n / p) hdiv_lt hdiv_pos

private lemma ofNatDigits_digSum_of_getLast_ne_zero {p : ℕ} (hp : 2 ≤ p) :
    ∀ (w : List (Fin p)) (hw : w ≠ []), (w.getLast hw).val ≠ 0 →
      ofNatDigits hp (digSum w) = w
  | [], hw, _ => absurd rfl hw
  | [d], _, hlast => by
    have hd0 : 0 < d.val := by
      have : d.val ≠ 0 := by simpa using hlast
      omega
    have hdig : digSum [d] = d.val := by simp
    rw [hdig, ofNatDigits_pos hp hd0, Nat.div_eq_of_lt d.isLt, ofNatDigits_zero]
    exact congr_arg (fun x ↦ [x]) (Fin.ext (Nat.mod_eq_of_lt d.isLt))
  | d :: e :: ds, _, hlast => by
    have htail : e :: ds ≠ [] := List.cons_ne_nil e ds
    have hlast_tail : ((e :: ds).getLast htail).val ≠ 0 := by
      simpa [List.getLast_cons htail] using hlast
    have ih := ofNatDigits_digSum_of_getLast_ne_zero hp (e :: ds) htail hlast_tail
    have hdig_tail_pos : 0 < digSum (e :: ds) := by
      by_contra h0
      have h0' : digSum (e :: ds) = 0 := by omega
      rw [h0', ofNatDigits_zero] at ih
      exact htail ih.symm
    have hdig_pos : 0 < digSum (d :: e :: ds) := by
      rw [digSum_cons]
      have : 0 < p * digSum (e :: ds) := mul_pos (by omega) hdig_tail_pos
      omega
    rw [ofNatDigits_pos hp hdig_pos, digSum_cons]
    refine congr_arg₂ List.cons (Fin.ext ?_) ?_
    · dsimp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
    · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt d.isLt, zero_add, ih]

end PAdicRational

/-! ### Scalar Multipliers, Induced Absolute Values, and Rational Numens (Remark L1435–1462) -/

section ScalarNumens

variable {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
variable {Λ : Ideal R}

private lemma multSeq_eq_linear (H : HydraMap F R K Λ) (js : List (R ⧸ Λ)) :
    H.multSeq js = (H.compSeq js).linear := rfl
private lemma numenList_eq_apply_zero (H : HydraMap F R K Λ) (js : List (R ⧸ Λ)) :
    H.numenList js = (H.compSeq js) 0 := rfl
private lemma numenFinList_eq_numenList (H : HydraMap F R K Λ) {p : ℕ}
    (β : CosetEnum R Λ p) (js : List (Fin p)) :
    H.numenFinList β js = H.numenList (β.liftList js) := rfl

omit [IsDedekindDomain R] in
private lemma liftList_length {p : ℕ} (β : CosetEnum R Λ p) (js : List (Fin p)) :
    (β.liftList js).length = js.length := by
  induction js with | nil => simp | cons _ _ ih => simp [ih]

omit [IsDedekindDomain R] in
private lemma liftList_getElem {p : ℕ} (β : CosetEnum R Λ p) (js : List (Fin p))
    (i : ℕ) (hi : i < (β.liftList js).length) :
    (β.liftList js)[i] = β.equiv.symm (js[i]'(by rwa [liftList_length] at hi)) := by
  induction js generalizing i with
  | nil => simp at hi
  | cons _ _ ih => cases i with | zero => simp | succ i => simp [ih]

omit [IsDedekindDomain R] in
private lemma liftList_replicate_flatten {p : ℕ} (β : CosetEnum R Λ p) (k : ℕ) (w : List (Fin p)) :
    β.liftList (List.replicate k w).flatten = (List.replicate k (β.liftList w)).flatten := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, CosetEnum.liftList_append, ih]

/-- The scalar multiplier `M_H(j)(1) ∈ K` of a composition sequence `H_j`. For a scalar Hydra map,
`H.multSeq j z = H.scalarMult j * z` for every `z ∈ K`. -/
def HydraMap.scalarMult (H : HydraMap F R K Λ) (js : List (R ⧸ Λ)) : K := H.multSeq js 1

/-- The scalar multiplier of a base-`p` digit string via a coset enumeration `β`. -/
def HydraMap.scalarMultFin (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p)
    (js : List (Fin p)) : K := H.scalarMult (β.liftList js)

lemma HydraMap.branch_linear_eq_mul {H : HydraMap F R K Λ} (hSc : H.IsScalarHydra)
    (j : R ⧸ Λ) (z : K) : (H.branch j).linear z = (H.branch j).linear 1 * z := by
  obtain ⟨u, hu⟩ := hSc j; rw [hu z, hu 1, mul_one]

lemma HydraMap.branch_linear_one_ne_zero {H : HydraMap F R K Λ} (hSc : H.IsScalarHydra)
    (j : R ⧸ Λ) : (H.branch j).linear 1 ≠ 0 := by
  obtain ⟨u, hu⟩ := hSc j; rw [hu 1, mul_one]; exact u.ne_zero

lemma HydraMap.multSeq_apply_of_isScalar {H : HydraMap F R K Λ} (hSc : H.IsScalarHydra)
    (js : List (R ⧸ Λ)) (z : K) : H.multSeq js z = H.scalarMult js * z := by
  induction js with
  | nil => simp [HydraMap.scalarMult]
  | cons j js ih =>
    simp only [HydraMap.scalarMult, multSeq_eq_linear, HydraMap.compSeq_cons,
      AffMap.mul_linear, LinearEquiv.trans_apply] at ih ⊢
    rw [ih, H.branch_linear_eq_mul hSc j, H.branch_linear_eq_mul hSc j ((H.compSeq js).linear 1),
      mul_assoc]

lemma HydraMap.scalarMult_nil (H : HydraMap F R K Λ) : H.scalarMult [] = 1 := by
  simp [HydraMap.scalarMult]

lemma HydraMap.scalarMult_cons {H : HydraMap F R K Λ} (hSc : H.IsScalarHydra)
    (j : R ⧸ Λ) (js : List (R ⧸ Λ)) :
    H.scalarMult (j :: js) = (H.branch j).linear 1 * H.scalarMult js := by
  simp only [HydraMap.scalarMult, multSeq_eq_linear, HydraMap.compSeq_cons,
    AffMap.mul_linear, LinearEquiv.trans_apply]
  exact H.branch_linear_eq_mul hSc j _

lemma HydraMap.scalarMult_append {H : HydraMap F R K Λ} (hSc : H.IsScalarHydra)
    (i j : List (R ⧸ Λ)) : H.scalarMult (i ++ j) = H.scalarMult i * H.scalarMult j := by
  induction i with
  | nil => simp [HydraMap.scalarMult_nil]
  | cons a as ih =>
    rw [List.cons_append, H.scalarMult_cons hSc, H.scalarMult_cons hSc, ih, mul_assoc]

lemma HydraMap.scalarMult_ne_zero {H : HydraMap F R K Λ} (hSc : H.IsScalarHydra)
    (js : List (R ⧸ Λ)) : H.scalarMult js ≠ 0 := by
  induction js with
  | nil => simp [HydraMap.scalarMult_nil]
  | cons a as ih =>
    rw [H.scalarMult_cons hSc]; exact mul_ne_zero (H.branch_linear_one_ne_zero hSc a) ih

lemma HydraMap.compSeq_apply_of_isScalar {H : HydraMap F R K Λ} (hSc : H.IsScalarHydra)
    (js : List (R ⧸ Λ)) (z : K) : H.compSeq js z = H.scalarMult js * z + H.numenList js := by
  rw [HydraMap.compSeq_apply, H.multSeq_apply_of_isScalar hSc]

lemma HydraMap.compSeq_fixedPoint {H : HydraMap F R K Λ} (hSc : H.IsScalarHydra)
    (js : List (R ⧸ Λ)) (hne : H.scalarMult js ≠ 1) :
    H.compSeq js ((1 - H.scalarMult js)⁻¹ * H.numenList js) =
      (1 - H.scalarMult js)⁻¹ * H.numenList js := by
  rw [H.compSeq_apply_of_isScalar hSc]; have h1 := sub_ne_zero.mpr hne.symm; field_simp [h1]; ring

lemma HydraMap.compSeq_pow_sub_fixedPoint {H : HydraMap F R K Λ} (hSc : H.IsScalarHydra)
    (js : List (R ⧸ Λ)) (hne : H.scalarMult js ≠ 1) (k : ℕ) (t : K) :
    ((H.compSeq js) ^ k) t - (1 - H.scalarMult js)⁻¹ * H.numenList js =
      H.scalarMult js ^ k * (t - (1 - H.scalarMult js)⁻¹ * H.numenList js) := by
  set y := (1 - H.scalarMult js)⁻¹ * H.numenList js
  have hfix : H.compSeq js y = y := H.compSeq_fixedPoint hSc js hne
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AffMap.mul_apply]; nth_rw 1 [← hfix]
    rw [H.compSeq_apply_of_isScalar hSc, H.compSeq_apply_of_isScalar hSc,
      show H.scalarMult js * ((H.compSeq js) ^ k) t + H.numenList js -
        (H.scalarMult js * y + H.numenList js) =
        H.scalarMult js * (((H.compSeq js) ^ k) t - y) by ring, ih, pow_succ']; ring

/-- Absolute value on `K` induced by a ring homomorphism `ι : K →+* L` into a normed field `L`. -/
def absOfNormedFieldHom {K' L : Type*} [Field K'] [NormedField L] (ι : K' →+* L) :
    AbsoluteValue K' ℝ where
  toFun x := ‖ι x‖
  map_mul' x y := by rw [map_mul, norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' _ := by rw [norm_eq_zero, map_eq_zero_iff ι ι.injective]
  add_le' _ _ := by rw [map_add]; exact norm_add_le _ _

@[simp]
lemma absOfNormedFieldHom_apply {K' L : Type*} [Field K'] [NormedField L]
    (ι : K' →+* L) (x : K') : absOfNormedFieldHom ι x = ‖ι x‖ := by rfl

/-- Bridge lemma: convergence in `absOfNormedFieldHom ι` is equivalent to convergence in `L`. -/
lemma tendsto_absOfNormedFieldHom_iff {K' L : Type*} [Field K'] [NormedField L]
    (ι : K' →+* L) (a : ℕ → K') (z : K') :
    Filter.Tendsto (fun n ↦ absOfNormedFieldHom ι (a n - z)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n ↦ ι (a n)) Filter.atTop (nhds (ι z)) := by
  symm; rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [absOfNormedFieldHom_apply, map_sub]

lemma properNumenNat_apprPow_eq_numenFinList {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered) (n : ℕ) (z : PAdicBase p) :
    H.properNumenNat β hP (PAdicBase.apprPow n z) =
      H.numenFinList β (digitList β.two_le n z) := by
  rw [HydraMap.properNumenNat_eq_numenNat β hP hC, ← digSum_digitList β.two_le n z,
    H.numenNat_digSum β hC]

private lemma digitList_periodicPAdic_mul_add {p : ℕ} (hp : 2 ≤ p) (w : List (Fin p))
    (hw : w ≠ []) (k r : ℕ) (hr : r < w.length) :
    digitList hp (k * w.length + r) (periodicPAdic w hw) =
      (List.replicate k w).flatten ++ w.take r := by
  induction k with
  | zero =>
    simp only [zero_mul, zero_add, List.replicate_zero, List.flatten_nil, List.nil_append]
    apply List.ext_getElem
    · simp [Nat.min_eq_left (le_of_lt hr)]
    · intro i hi₁ _
      simp only [digitList, List.getElem_ofFn, periodicPAdic_digit, List.get_eq_getElem,
        List.getElem_take]
      congr 1; exact Nat.mod_eq_of_lt (lt_trans (by simpa [digitList] using hi₁) hr)
  | succ k ih =>
    rw [show (k + 1) * w.length + r = w.length + (k * w.length + r) by ring,
      digitList_add hp w.length (k * w.length + r), periodicPAdic_digitList_length hp w hw,
      periodicPAdic_shift_iterate hp w hw, ih, List.replicate_succ, List.flatten_cons,
      List.append_assoc]

private lemma compSeq_flatten_replicate (H : HydraMap F R K Λ) (js : List (R ⧸ Λ)) (k : ℕ) :
    H.compSeq (List.replicate k js).flatten = (H.compSeq js) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, HydraMap.compSeq_append, ih, pow_succ']

private lemma properNumenNat_subseq_eventuallyPeriodic {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered) (z : PAdicBase p)
    (M T : ℕ) (hT : 0 < T)
    (hper : ∀ k ≥ M, PAdicBase.digit β.two_le (k + T) z = PAdicBase.digit β.two_le k z) (k : ℕ) :
    H.properNumenNat β hP (PAdicBase.apprPow (M + k * T) z) =
      H.compSeq (β.liftList (digitList β.two_le M z))
        (((H.compSeq (β.liftList (digitList β.two_le T ((PAdicBase.shift β.two_le)^[M] z)))) ^ k)
          0) := by
  obtain ⟨hw, hshift⟩ := eventuallyPeriodic_shift_eq β.two_le z M T hT hper
  set w := digitList β.two_le T ((PAdicBase.shift β.two_le)^[M] z)
  rw [properNumenNat_apprPow_eq_numenFinList β hP hC, digitList_add β.two_le M (k * T), hshift,
    show k * T = k * w.length + 0 by rw [digitList_length β.two_le T, add_zero],
    digitList_periodicPAdic_mul_add β.two_le w hw k 0 (List.length_pos_of_ne_nil hw),
    List.take_zero, List.append_nil, numenFinList_eq_numenList, CosetEnum.liftList_append,
    HydraMap.numenList_append, liftList_replicate_flatten, numenList_eq_apply_zero,
    compSeq_flatten_replicate]

/-- Convergence of `X_H([B_p(w)]_{p^n})` to `(1 - M_H(w))⁻¹ * X_H(w)` with respect to any
absolute value `v : AbsoluteValue K ℝ` contracting `M_H(w)`. -/
theorem tendsto_numen_periodicPAdic_abs {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered) (hSc : H.IsScalarHydra)
    (w : List (Fin p)) (hw : w ≠ []) (v : AbsoluteValue K ℝ)
    (hv : v (H.scalarMultFin β w) < 1) :
    Filter.Tendsto
      (fun n ↦ v (H.properNumenNat β hP (PAdicBase.apprPow n (periodicPAdic w hw)) -
        (1 - H.scalarMultFin β w)⁻¹ * H.numenFinList β w))
      Filter.atTop (nhds 0) := by
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  have hmne : H.scalarMult (β.liftList w) ≠ 1 := fun h ↦ by
    have : v (H.scalarMultFin β w) = 1 := by simp [HydraMap.scalarMultFin, h]
    linarith
  set y : K := (1 - H.scalarMult (β.liftList w))⁻¹ * H.numenList (β.liftList w)
  let fC : Fin w.length → ℝ := fun r ↦ v (H.numenList (β.liftList (w.take r.val)) - y)
  let C : ℝ := ∑ r : Fin w.length, fC r
  have hle : ∀ n : ℕ,
      v (H.properNumenNat β hP (PAdicBase.apprPow n (periodicPAdic w hw)) - y) ≤
        v (H.scalarMult (β.liftList w)) ^ (n / w.length) * C := fun n ↦ by
    have hdiv : (n / w.length) * w.length + n % w.length = n := by
      linarith [Nat.div_add_mod n w.length, mul_comm w.length (n / w.length)]
    have hmod_lt : n % w.length < w.length := Nat.mod_lt n hlen
    have hstep :
        H.properNumenNat β hP (PAdicBase.apprPow n (periodicPAdic w hw)) =
          ((H.compSeq (β.liftList w)) ^ (n / w.length))
            (H.numenList (β.liftList (w.take (n % w.length)))) := by
      rw [properNumenNat_apprPow_eq_numenFinList β hP hC]
      conv_lhs => rw [← hdiv]
      rw [digitList_periodicPAdic_mul_add β.two_le w hw (n / w.length) (n % w.length) hmod_lt,
        numenFinList_eq_numenList, CosetEnum.liftList_append, HydraMap.numenList_append,
        liftList_replicate_flatten, compSeq_flatten_replicate]
    rw [hstep, H.compSeq_pow_sub_fixedPoint hSc (β.liftList w) hmne (n / w.length),
      map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fC) (fun i _ ↦ v.nonneg _)
        (Finset.mem_univ (⟨n % w.length, hmod_lt⟩ : Fin w.length)))
      (pow_nonneg (v.nonneg _) _)
  have hdiv_tend : Filter.Tendsto (fun n : ℕ ↦ n / w.length) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b * w.length, fun _ hn ↦ (Nat.le_div_iff_mul_le hlen).mpr hn⟩
  exact squeeze_zero (fun _ ↦ v.nonneg _) hle (by
    simpa [HydraMap.scalarMultFin] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) hv).comp hdiv_tend).mul_const C)

/-- Convergence of `ι (X_H([B_p(w)]_{p^n}))` to `ι ((1 - M_H(w))⁻¹ * X_H(w))` in any normed
field `L` under `ι : K →+* L` with `‖ι (M_H(w))‖ < 1`. -/
theorem tendsto_numen_periodicPAdic {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered) (hSc : H.IsScalarHydra)
    {L : Type*} [NormedField L] (ι : K →+* L)
    (w : List (Fin p)) (hw : w ≠ []) (hnorm : ‖ι (H.scalarMultFin β w)‖ < 1) :
    Filter.Tendsto
      (fun n ↦ ι (H.properNumenNat β hP (PAdicBase.apprPow n (periodicPAdic w hw))))
      Filter.atTop (nhds (ι ((1 - H.scalarMultFin β w)⁻¹ * H.numenFinList β w))) :=
  (tendsto_absOfNormedFieldHom_iff ι _ _).mp
    (tendsto_numen_periodicPAdic_abs β hP hC hSc w hw (absOfNormedFieldHom ι) hnorm)

private lemma tendsto_add_mul_atTop (M T : ℕ) (hT : 0 < T) :
    Filter.Tendsto (fun k : ℕ ↦ M + k * T) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun N ↦
    ⟨N, fun k hk ↦ by have := Nat.le_mul_of_pos_right k hT; omega⟩

/-- Explicit limit identity for eventually periodic `z ∈ PAdicBase p`: if `X_H([z]_{p^n})`
converges to `y ∈ K` in an absolute value `v` and `M_H(period) ≠ 1`, then
`y = H_preperiod ((1 - M_H(period))⁻¹ * X_H(period))`. -/
theorem numen_eventuallyPeriodic_eq_abs {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered) (hSc : H.IsScalarHydra)
    (v : AbsoluteValue K ℝ) (z : PAdicBase p) (M T : ℕ) (hT : 0 < T)
    (hper : ∀ k ≥ M, PAdicBase.digit β.two_le (k + T) z = PAdicBase.digit β.two_le k z)
    (y : K)
    (hTend : Filter.Tendsto
      (fun n ↦ v (H.properNumenNat β hP (PAdicBase.apprPow n z) - y)) Filter.atTop (nhds 0))
    (hmne : H.scalarMultFin β (digitList β.two_le T ((PAdicBase.shift β.two_le)^[M] z)) ≠ 1) :
    y = H.compSeq (β.liftList (digitList β.two_le M z))
      ((1 - H.scalarMultFin β (digitList β.two_le T ((PAdicBase.shift β.two_le)^[M] z)))⁻¹ *
        H.numenFinList β (digitList β.two_le T ((PAdicBase.shift β.two_le)^[M] z))) := by
  set u := digitList β.two_le M z
  set w := digitList β.two_le T ((PAdicBase.shift β.two_le)^[M] z)
  let b : ℕ → K := fun k ↦ ((H.compSeq (β.liftList w)) ^ k) 0
  set m_u := H.scalarMult (β.liftList u); set x_u := H.numenList (β.liftList u)
  set m_w := H.scalarMult (β.liftList w); set x_w := H.numenList (β.liftList w)
  have hmu_ne : m_u ≠ 0 := H.scalarMult_ne_zero hSc _
  set y' := m_u⁻¹ * (y - x_u)
  have hsub_tend : Filter.Tendsto (fun k : ℕ ↦ v (b k - y')) Filter.atTop (nhds 0) := by
    rw [show (fun k ↦ v (b k - y')) =
        fun k ↦ (v m_u)⁻¹ * v (H.properNumenNat β hP (PAdicBase.apprPow (M + k * T) z) - y) from
      funext fun k ↦ by
        rw [properNumenNat_subseq_eventuallyPeriodic β hP hC z M T hT hper k,
          H.compSeq_apply_of_isScalar hSc,
          show m_u * b k + x_u - y = m_u * (b k - y') by dsimp only [y']; field_simp [hmu_ne]; ring,
          map_mul, inv_mul_cancel_left₀ (v.ne_zero hmu_ne)]]
    simpa using (hTend.comp (tendsto_add_mul_atTop M T hT)).const_mul (v m_u)⁻¹
  have hconst_le : ∀ k, v ((1 - m_w) * y' - x_w) ≤ v (b (k + 1) - y') + v m_w * v (b k - y') := by
    intro k
    have hstep : b (k + 1) = m_w * b k + x_w := by
      simp only [b, pow_succ', AffMap.mul_apply, H.compSeq_apply_of_isScalar hSc, m_w, x_w]
    rw [show (1 - m_w) * y' - x_w = -(b (k + 1) - y') + m_w * (b k - y') by rw [hstep]; ring]
    exact le_trans (v.add_le _ _) (by rw [v.map_neg, map_mul])
  have hrhs_tend : Filter.Tendsto (fun k ↦ v (b (k + 1) - y') + v m_w * v (b k - y'))
      Filter.atTop (nhds 0) := by
    simpa using (hsub_tend.comp (Filter.tendsto_add_atTop_nat 1)).add (hsub_tend.const_mul (v m_w))
  have hlin : (1 - m_w) * y' - x_w = 0 :=
    v.eq_zero.mp (le_antisymm (ge_of_tendsto' hrhs_tend hconst_le) (v.nonneg _))
  have h1m : 1 - m_w ≠ 0 := sub_ne_zero.mpr (by simpa [m_w, HydraMap.scalarMultFin] using hmne.symm)
  have hy' : y' = (1 - m_w)⁻¹ * x_w := by rw [← sub_eq_zero.mp hlin, inv_mul_cancel_left₀ h1m]
  rw [H.compSeq_apply_of_isScalar hSc, HydraMap.scalarMultFin, numenFinList_eq_numenList, ← hy']
  dsimp only [y']; field_simp [hmu_ne]; ring

/-- Remark (Section 6, `Hydra_Map_Formalism.tex:1435-1462`): for any rational `p`-adic integer
`z ∈ ℤ_p ∩ ℚ`, if `X_H([z]_{p^n})` converges in a normed field `L` containing `K` via `ι`, then
its limit lies in `K` (i.e. in `Set.range ι`). -/
theorem numen_rational_mem_range {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered) (hSc : H.IsScalarHydra)
    {L : Type*} [NormedField L] (ι : K →+* L)
    (z : PAdicBase p) (hz : IsRationalPAdic p z) (y : L)
    (hTend : Filter.Tendsto
      (fun n ↦ ι (H.properNumenNat β hP (PAdicBase.apprPow n z))) Filter.atTop (nhds y)) :
    y ∈ Set.range ι := by
  obtain ⟨M, T, hT, hper⟩ := (isRationalPAdic_iff_eventuallyPeriodic_digit β.two_le z).mp hz
  set u := digitList β.two_le M z
  set w := digitList β.two_le T ((PAdicBase.shift β.two_le)^[M] z)
  let b : ℕ → K := fun k ↦ ((H.compSeq (β.liftList w)) ^ k) 0
  set m_u := H.scalarMult (β.liftList u); set x_u := H.numenList (β.liftList u)
  set m_w := H.scalarMult (β.liftList w); set x_w := H.numenList (β.liftList w)
  have hmu_ne : ι m_u ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr (H.scalarMult_ne_zero hSc _)
  have ha_tend : Filter.Tendsto (fun k ↦ ι (H.compSeq (β.liftList u) (b k)))
      Filter.atTop (nhds y) := by
    rw [show (fun k ↦ ι (H.compSeq (β.liftList u) (b k))) =
        (fun n ↦ ι (H.properNumenNat β hP (PAdicBase.apprPow n z))) ∘ fun k ↦ M + k * T from
      funext fun k ↦
        congr_arg ι (properNumenNat_subseq_eventuallyPeriodic β hP hC z M T hT hper k).symm]
    exact hTend.comp (tendsto_add_mul_atTop M T hT)
  set y' : L := (ι m_u)⁻¹ * (y - ι x_u)
  have hb_tend : Filter.Tendsto (fun k ↦ ι (b k)) Filter.atTop (nhds y') := by
    rw [show (fun k ↦ ι (b k)) =
        fun k ↦ (ι m_u)⁻¹ * (ι (H.compSeq (β.liftList u) (b k)) - ι x_u) from funext fun k ↦ by
      rw [H.compSeq_apply_of_isScalar hSc, map_add, map_mul]; field_simp [hmu_ne]; ring]
    exact (ha_tend.sub tendsto_const_nhds).const_mul _
  have hb_rec : ∀ k, b (k + 1) = m_w * b k + x_w := fun k ↦ by
    simp only [b, pow_succ', AffMap.mul_apply, H.compSeq_apply_of_isScalar hSc, m_w, x_w]
  have hfix : y' = ι m_w * y' + ι x_w :=
    tendsto_nhds_unique (hb_tend.comp (Filter.tendsto_add_atTop_nat 1)) (by
      rw [show ((fun k ↦ ι (b k)) ∘ fun a ↦ a + 1) = fun k ↦ ι m_w * ι (b k) + ι x_w from
        funext fun k ↦ by simp only [Function.comp_apply, hb_rec k, map_add, map_mul]]
      exact (hb_tend.const_mul (ι m_w)).add tendsto_const_nhds)
  by_cases hmw : m_w = 1
  · have hxw : x_w = 0 := (map_eq_zero_iff ι ι.injective).mp (by
      rw [hmw, map_one, one_mul] at hfix; exact add_left_cancel (by rw [add_zero]; exact hfix.symm))
    have hb0 : ∀ k, b k = 0 := fun k ↦ by
      induction k with | zero => simp [b] | succ k ih => rw [hb_rec k, ih, hxw, mul_zero, add_zero]
    rw [show (fun k ↦ ι (H.compSeq (β.liftList u) (b k))) = fun _ ↦ ι x_u from funext fun k ↦ by
      rw [hb0 k, H.compSeq_apply_of_isScalar hSc, mul_zero, zero_add]] at ha_tend
    exact ⟨x_u, (tendsto_nhds_unique ha_tend tendsto_const_nhds).symm⟩
  · have h1m : 1 - ι m_w ≠ 0 := by
      rw [← map_one ι, ← map_sub]
      exact (map_ne_zero_iff ι ι.injective).mpr (sub_ne_zero.mpr (Ne.symm hmw))
    have hy'eq : y' = ι ((1 - m_w)⁻¹ * x_w) := by
      have hlin : (1 - ι m_w) * y' = ι x_w := by rw [sub_mul, one_mul]; exact sub_eq_of_eq_add' hfix
      rw [map_mul, map_inv₀, map_sub, map_one, ← hlin, inv_mul_cancel_left₀ h1m]
    refine ⟨H.compSeq (β.liftList u) ((1 - m_w)⁻¹ * x_w), ?_⟩
    rw [H.compSeq_apply_of_isScalar hSc, map_add, map_mul, ← hy'eq]
    dsimp only [y']; field_simp [hmu_ne]; ring

private lemma scalarMult_perm {H : HydraMap F R K Λ} (hSc : H.IsScalarHydra)
    {js₁ js₂ : List (R ⧸ Λ)} (hperm : js₁.Perm js₂) :
    H.scalarMult js₁ = H.scalarMult js₂ := by
  induction hperm with
  | nil => rfl
  | cons a _ ih => rw [H.scalarMult_cons hSc, H.scalarMult_cons hSc, ih]
  | swap a b l =>
    rw [H.scalarMult_cons hSc, H.scalarMult_cons hSc, H.scalarMult_cons hSc,
      H.scalarMult_cons hSc, mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma scalarMultFin_perm {H : HydraMap F R K Λ} (hSc : H.IsScalarHydra)
    {p : ℕ} (β : CosetEnum R Λ p) {w₁ w₂ : List (Fin p)} (hperm : w₁.Perm w₂) :
    H.scalarMultFin β w₁ = H.scalarMultFin β w₂ :=
  scalarMult_perm hSc (hperm.map β.equiv.symm)

private lemma contraction_of_nat_contraction {H : HydraMap F R K Λ} {p : ℕ}
    {β : CosetEnum R Λ p} (hSc : H.IsScalarHydra)
    (hContr : ∀ n : ℕ, 1 ≤ n →
      ∃ v : AbsoluteValue K ℝ, v (H.scalarMultFin β (ofNatDigits β.two_le n)) < 1) :
    ∀ w : List (Fin p), w ≠ [] → (∃ d ∈ w, d.val ≠ 0) →
      ∃ v : AbsoluteValue K ℝ, v (H.scalarMultFin β w) < 1 := by
  intro w _ ⟨d, hd_mem, hd_ne⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd_mem
  let w' : List (Fin p) := w.drop (k + 1) ++ w.take (k + 1)
  have hperm : w.Perm w' := by
    conv_lhs => rw [← List.take_append_drop (k + 1) w]
    exact List.perm_append_comm
  have htake_ne : w.take (k + 1) ≠ [] := by
    intro hnil
    have hlen := congr_arg List.length hnil
    simp only [List.length_take, List.length_nil] at hlen
    omega
  have hw'_ne : w' ≠ [] := List.append_ne_nil_of_right_ne_nil _ htake_ne
  have hlast_take : ((w.take (k + 1)).getLast htake_ne).val ≠ 0 := by
    have hlen : (w.take (k + 1)).length = k + 1 := List.length_take_of_le hk
    rw [List.getLast_eq_getElem]
    simp only [hlen, Nat.add_sub_cancel, List.getElem_take]
    exact hd_ne
  have hlast : (w'.getLast hw'_ne).val ≠ 0 := by
    rw [show w'.getLast hw'_ne = (w.take (k + 1)).getLast htake_ne from
      List.getLast_append_of_ne_nil hw'_ne htake_ne]
    exact hlast_take
  have hdig_eq : ofNatDigits β.two_le (digSum w') = w' :=
    ofNatDigits_digSum_of_getLast_ne_zero β.two_le w' hw'_ne hlast
  have hdig_pos : 1 ≤ digSum w' := by
    by_contra h0
    have h0' : digSum w' = 0 := by omega
    rw [h0', ofNatDigits_zero] at hdig_eq
    exact hw'_ne hdig_eq.symm
  obtain ⟨v, hv⟩ := hContr (digSum w') hdig_pos
  rw [hdig_eq, ← scalarMultFin_perm hSc β hperm] at hv
  exact ⟨v, hv⟩

end ScalarNumens

/-! ### Dedekind-Domain `Λ`-Integrality Analysis and Theorem `thm:CP` -/

section DedekindCorrespondence

variable {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
variable {Λ : Ideal R}

private lemma branch_eq_eval_add_mul {H : HydraMap F R K Λ} (hSc : H.IsScalarHydra)
    (j : R ⧸ Λ) (a : R) (ha : Ideal.Quotient.mk Λ a = j) (x : K) :
    H.branch j x = algebraMap R K (H.eval a) +
      (H.branch j).linear 1 * (x - algebraMap R K a) := by
  rw [H.algebraMap_eval, ha]
  change (H.branch j).linear x + (H.branch j).shift =
    ((H.branch j).linear (algebraMap R K a) + (H.branch j).shift) +
      (H.branch j).linear 1 * (x - algebraMap R K a)
  rw [H.branch_linear_eq_mul hSc j x, H.branch_linear_eq_mul hSc j (algebraMap R K a)]; ring

/-- Denominator ideal characterization for an integral scalar `Λ`-Hydra map: the multipliers `r_j`
satisfy `{t ∈ R | r_j * t ∈ R} = Λ`. -/
theorem denom_ideal_eq {H : HydraMap F R K Λ} (hInt : H.IsIntegral) (hSc : H.IsScalarHydra)
    (j : R ⧸ Λ) :
    {t : R | ∃ s : R, algebraMap R K s = (H.branch j).linear 1 * algebraMap R K t} =
      (Λ : Set R) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective j
  ext t; simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  have h1 := hInt (a + t) j
  rw [branch_eq_eval_add_mul hSc j a ha, map_add, add_sub_cancel_left, map_add, ha, add_eq_left,
    Ideal.Quotient.eq_zero_iff_mem] at h1
  rw [← h1]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨H.eval a + s, by rw [map_add, hs]⟩,
    fun ⟨w, hw⟩ ↦ ⟨w - H.eval a, by rw [map_sub, hw, add_sub_cancel_left]⟩⟩

private lemma mem_denom_ideal_iff {H : HydraMap F R K Λ} (hInt : H.IsIntegral)
    (hSc : H.IsScalarHydra) (j : R ⧸ Λ) (t : R) :
    (∃ s : R, algebraMap R K s = (H.branch j).linear 1 * algebraMap R K t) ↔ t ∈ Λ := by
  simpa using Set.ext_iff.mp (denom_ideal_eq hInt hSc j) t

/-- At any height-one prime `v` not dividing `Λ`, every branch scalar has `v`-valuation `≤ 1`. -/
theorem valuation_branch_scalar_le_one_of_not_le {H : HydraMap F R K Λ}
    (hInt : H.IsIntegral) (hSc : H.IsScalarHydra)
    (v : IsDedekindDomain.HeightOneSpectrum R) (hv : ¬ Λ ≤ v.asIdeal) (j : R ⧸ Λ) :
    v.valuation K ((H.branch j).linear 1) ≤ 1 := by
  obtain ⟨t, htΛ, htv⟩ := IsConcreteLE.not_le_iff_exists.mp hv
  obtain ⟨s, hs⟩ := (mem_denom_ideal_iff hInt hSc j t).mpr htΛ
  have hle : v.valuation K ((H.branch j).linear 1 * algebraMap R K t) ≤ 1 :=
    hs ▸ v.valuation_le_one s
  rwa [map_mul, (v.valuation_eq_one_iff_notMem).mpr htv, mul_one] at hle

/-- At any height-one prime `v` not dividing `Λ`, every branch preserves `v.valuation K x ≤ 1`. -/
theorem valuation_branch_le_one_of_not_le {H : HydraMap F R K Λ}
    (hInt : H.IsIntegral) (hSc : H.IsScalarHydra)
    (v : IsDedekindDomain.HeightOneSpectrum R) (hv : ¬ Λ ≤ v.asIdeal) (j : R ⧸ Λ)
    {x : K} (hx : v.valuation K x ≤ 1) :
    v.valuation K (H.branch j x) ≤ 1 := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective j
  rw [branch_eq_eval_add_mul hSc j a ha]
  refine Valuation.map_add_le _ (v.valuation_le_one _) (by
    rw [map_mul]
    exact mul_le_one' (valuation_branch_scalar_le_one_of_not_le hInt hSc v hv j)
      (Valuation.map_sub_le _ hx (v.valuation_le_one a)))

/-- Exact `v`-adic valuation of every branch scalar at primes `v` dividing `Λ`: it equals
`exp (ord_v(Λ))`, independently of the branch `j`. -/
theorem valuation_branch_scalar_of_le {H : HydraMap F R K Λ}
    (hInt : H.IsIntegral) (hSc : H.IsScalarHydra)
    (v : IsDedekindDomain.HeightOneSpectrum R) (hΛv : Λ ≤ v.asIdeal) (j : R ⧸ Λ) :
    v.valuation K ((H.branch j).linear 1) =
      WithZero.exp (((Associates.mk v.asIdeal).count (Associates.mk Λ).factors : ℕ) : ℤ) := by
  set r := (H.branch j).linear 1
  have hvr0 : v.valuation K r ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (H.branch_linear_one_ne_zero hSc j)
  set e : ℕ := (Associates.mk v.asIdeal).count (Associates.mk Λ).factors
  have hpow_le : ∀ n : ℕ, Λ ≤ v.asIdeal ^ n ↔ n ≤ e := fun n ↦ by
    rw [← Ideal.dvd_iff_le, ← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
      Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr H.ideal_ne_bot)
        v.associates_irreducible]
  have he_pos : 1 ≤ e := (hpow_le 1).mp (by simpa using hΛv)
  apply le_antisymm
  · obtain ⟨t, htΛ, htv⟩ := IsConcreteLE.not_le_iff_exists.mp (by rw [hpow_le]; omega :
      ¬ Λ ≤ v.asIdeal ^ (e + 1))
    have ht_le : v.valuation K (algebraMap R K t) ≤ WithZero.exp (-(e : ℤ)) := by
      rw [v.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
      exact (hpow_le e).mpr le_rfl htΛ
    have ht_gt : WithZero.exp (-((e + 1 : ℕ) : ℤ)) < v.valuation K (algebraMap R K t) := by
      rw [v.valuation_of_algebraMap, ← not_le, v.intValuation_le_pow_iff_mem]; exact htv
    have hvt_ne : v.valuation K (algebraMap R K t) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le ht_gt)
    have hvt_eq : v.valuation K (algebraMap R K t) = WithZero.exp (-(e : ℤ)) := by
      rw [← WithZero.exp_log hvt_ne] at ht_le ht_gt ⊢
      rw [WithZero.exp_le_exp] at ht_le; rw [WithZero.exp_lt_exp] at ht_gt; congr 1; omega
    obtain ⟨s, hs⟩ := (mem_denom_ideal_iff hInt hSc j t).mpr htΛ
    have hmul' := mul_le_mul_of_nonneg_right
      (show v.valuation K r * WithZero.exp (-(e : ℤ)) ≤ 1 by
        rw [← hvt_eq, ← map_mul, ← hs]; exact v.valuation_le_one s)
      (zero_le : 0 ≤ WithZero.exp (e : ℤ))
    rwa [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one,
      one_mul] at hmul'
  · by_contra hlt; push Not at hlt
    have hvr_le : v.valuation K r ≤ WithZero.exp (((e - 1 : ℕ) : ℤ)) := by
      rw [← WithZero.exp_log hvr0] at hlt ⊢
      rw [WithZero.exp_lt_exp] at hlt; rw [WithZero.exp_le_exp]; omega
    obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hΛv
    have hI_ne : I ≠ ⊥ := fun hbot ↦ H.ideal_ne_bot (by rw [hI, hbot, Ideal.mul_bot])
    obtain ⟨t, htI, htΛ⟩ := IsConcreteLE.not_le_iff_exists.mp (show ¬ I ≤ Λ from fun hle ↦
      v.isPrime.ne_top (mul_right_cancel₀ hI_ne (by
        rw [Ideal.top_mul]; exact le_antisymm Ideal.mul_le_right (hI ▸ hle))))
    have hmem_range : r * algebraMap R K t ∈ (algebraMap R K).range := by
      apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      intro w; by_cases hwv : w = v
      · subst hwv
        have hI_le : I ≤ w.asIdeal ^ (e - 1) := by
          rw [← Ideal.dvd_iff_le]; refine (mul_dvd_mul_iff_left w.ne_bot).mp ?_
          rw [← pow_succ', Nat.sub_add_cancel he_pos, ← hI, Ideal.dvd_iff_le]
          exact (hpow_le e).mpr le_rfl
        rw [map_mul]
        exact (mul_le_mul' hvr_le (by
          rw [w.valuation_of_algebraMap, w.intValuation_le_pow_iff_mem]; exact hI_le htI)).trans
          (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
      · obtain ⟨u, huv, huw⟩ := IsConcreteLE.not_le_iff_exists.mp (show ¬ v.asIdeal ≤ w.asIdeal
          from fun hle ↦ hwv (IsDedekindDomain.HeightOneSpectrum.ext
            ((v.isPrime.isMaximal v.ne_bot).eq_of_le w.isPrime.ne_top hle)).symm)
        obtain ⟨s, hs⟩ := (mem_denom_ideal_iff hInt hSc j (u * t)).mpr
          (hI ▸ Ideal.mul_mem_mul huv htI)
        have hle : w.valuation K (r * algebraMap R K (u * t)) ≤ 1 := hs ▸ w.valuation_le_one s
        rw [map_mul, map_mul, map_mul, (w.valuation_eq_one_iff_notMem).mpr huw, one_mul] at hle
        simpa [map_mul] using hle
    exact htΛ ((mem_denom_ideal_iff hInt hSc j t).mp hmem_range)

/-- At every height-one prime `v` dividing `Λ`, every branch scalar has `v`-valuation `> 1`. -/
theorem one_lt_valuation_branch_scalar_of_le {H : HydraMap F R K Λ}
    (hInt : H.IsIntegral) (hSc : H.IsScalarHydra)
    (v : IsDedekindDomain.HeightOneSpectrum R) (hΛv : Λ ≤ v.asIdeal) (j : R ⧸ Λ) :
    1 < v.valuation K ((H.branch j).linear 1) := by
  rw [valuation_branch_scalar_of_le hInt hSc v hΛv j, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  have h1 : 1 ≤ (Associates.mk v.asIdeal).count (Associates.mk Λ).factors := by
    rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr H.ideal_ne_bot)
      v.associates_irreducible, pow_one, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]
    exact hΛv
  exact Int.natCast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1)

/-- Hypothesis (ii) of Theorem `thm:CP` holds automatically for every integral scalar `Λ`-Hydra map
on a Dedekind domain `R` since `Λ` is nonzero and proper. -/
theorem exists_place_expanding_of_isIntegral {H : HydraMap F R K Λ}
    (hInt : H.IsIntegral) (hSc : H.IsScalarHydra) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum R,
      Λ ≤ v.asIdeal ∧ ∀ j : R ⧸ Λ, 1 < v.valuation K ((H.branch j).linear 1) := by
  obtain ⟨M, hMmax, hΛM⟩ := Ideal.exists_le_maximal Λ H.ideal_ne_top
  exact ⟨⟨M, hMmax.isPrime, fun hbot ↦ H.ideal_ne_bot (le_bot_iff.mp (hbot ▸ hΛM))⟩, hΛM,
    fun j ↦ one_lt_valuation_branch_scalar_of_le hInt hSc _ hΛM j⟩

/-- Strict `v`-adic expansion outside `v.valuation K x ≤ 1` at primes `v` dividing `Λ`. -/
theorem valuation_branch_gt_of_one_lt {H : HydraMap F R K Λ}
    (hInt : H.IsIntegral) (hSc : H.IsScalarHydra)
    (v : IsDedekindDomain.HeightOneSpectrum R) (hΛv : Λ ≤ v.asIdeal) (j : R ⧸ Λ)
    {x : K} (hx : 1 < v.valuation K x) :
    v.valuation K x < v.valuation K (H.branch j x) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective j
  rw [branch_eq_eval_add_mul hSc j a ha]
  have hprod :
      v.valuation K x < v.valuation K ((H.branch j).linear 1 * (x - algebraMap R K a)) := by
    rw [map_mul, Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (v.valuation_le_one a) hx)]
    exact lt_mul_of_one_lt_left (lt_trans (WithZero.zero_lt_coe _) hx)
      (one_lt_valuation_branch_scalar_of_le hInt hSc v hΛv j)
  rwa [Valuation.map_add_eq_of_lt_right _
    (lt_trans (lt_of_le_of_lt (v.valuation_le_one _) hx) hprod)]

/-- Uniqueness of the `Λ`-integral branch at `x ∈ K`: at most one branch `j ∈ R ⧸ Λ` maps `x`
back into the `Λ`-local integers `⋂_{v ∣ Λ} {y | v(y) ≤ 1}`. -/
theorem branch_eq_of_valuation_le_one {H : HydraMap F R K Λ}
    (hInt : H.IsIntegral) (hSc : H.IsScalarHydra)
    {x : K} {j₁ j₂ : R ⧸ Λ}
    (h₁ : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      Λ ≤ v.asIdeal → v.valuation K (H.branch j₁ x) ≤ 1)
    (h₂ : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      Λ ≤ v.asIdeal → v.valuation K (H.branch j₂ x) ≤ 1) :
    j₁ = j₂ := by
  obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective j₁
  obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective j₂
  have hmem : (H.branch j₁).linear 1 * algebraMap R K (a₁ - a₂) ∈ (algebraMap R K).range := by
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v; by_cases hv : Λ ≤ v.asIdeal
    · have hdiff1 : v.valuation K ((H.branch j₁).linear 1 * (x - algebraMap R K a₁)) ≤ 1 := by
        rw [show (H.branch j₁).linear 1 * (x - algebraMap R K a₁) =
            H.branch j₁ x - algebraMap R K (H.eval a₁) by
          rw [branch_eq_eval_add_mul hSc j₁ a₁ ha₁ x]; ring]
        exact Valuation.map_sub_le _ (h₁ v hv) (v.valuation_le_one _)
      have hdiff2 : v.valuation K ((H.branch j₁).linear 1 * (x - algebraMap R K a₂)) ≤ 1 := by
        rw [map_mul, valuation_branch_scalar_of_le hInt hSc v hv j₁,
          ← valuation_branch_scalar_of_le hInt hSc v hv j₂, ← map_mul,
          show (H.branch j₂).linear 1 * (x - algebraMap R K a₂) =
            H.branch j₂ x - algebraMap R K (H.eval a₂) by
          rw [branch_eq_eval_add_mul hSc j₂ a₂ ha₂ x]; ring]
        exact Valuation.map_sub_le _ (h₂ v hv) (v.valuation_le_one _)
      rw [show (H.branch j₁).linear 1 * algebraMap R K (a₁ - a₂) =
          (H.branch j₁).linear 1 * (x - algebraMap R K a₂) -
            (H.branch j₁).linear 1 * (x - algebraMap R K a₁) by rw [map_sub]; ring]
      exact Valuation.map_sub_le _ hdiff2 hdiff1
    · rw [map_mul]
      exact mul_le_one' (valuation_branch_scalar_le_one_of_not_le hInt hSc v hv j₁)
        (v.valuation_le_one _)
  rw [← ha₁, ← ha₂]
  have h0 : Ideal.Quotient.mk Λ (a₁ - a₂) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr ((mem_denom_ideal_iff hInt hSc j₁ (a₁ - a₂)).mp hmem)
  rwa [map_sub, sub_eq_zero] at h0

private lemma compSeq_reverse_eq_foldl (H : HydraMap F R K Λ) (L : List (R ⧸ Λ)) (x : K) :
    H.compSeq L.reverse x = L.foldl (fun t j ↦ H.branch j t) x := by
  induction L generalizing x with
  | nil => simp
  | cons a as ih =>
    rw [List.reverse_cons, HydraMap.compSeq_append, AffMap.mul_apply, List.foldl_cons,
      ← ih (H.branch a x)]; simp

private lemma valuation_foldl_ge_of_one_lt {H : HydraMap F R K Λ}
    (hInt : H.IsIntegral) (hSc : H.IsScalarHydra)
    (v : IsDedekindDomain.HeightOneSpectrum R) (hΛv : Λ ≤ v.asIdeal)
    (L : List (R ⧸ Λ)) {x : K} (hx : 1 < v.valuation K x) :
    v.valuation K x ≤ v.valuation K (L.foldl (fun t j ↦ H.branch j t) x) := by
  induction L generalizing x with
  | nil => exact le_rfl
  | cons a as ih =>
    rw [List.foldl_cons]
    have h1 := valuation_branch_gt_of_one_lt hInt hSc v hΛv a hx
    exact le_trans (le_of_lt h1) (ih (lt_trans hx h1))

private lemma compSeq_orbit_of_eval (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p)
    (z : R) (k : ℕ) :
    H.compSeq (β.liftList
      (List.ofFn fun i : Fin k ↦
        β.equiv (Ideal.Quotient.mk Λ ((H.eval)^[k - 1 - i.val] z)))) (algebraMap R K z) =
      algebraMap R K ((H.eval)^[k] z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let g : Fin (k + 1) → Fin p :=
      fun i ↦ β.equiv (Ideal.Quotient.mk Λ ((H.eval)^[k - i.val] z))
    have hofFn : List.ofFn g =
        g 0 :: List.ofFn fun i : Fin k ↦
          β.equiv (Ideal.Quotient.mk Λ ((H.eval)^[k - 1 - i.val] z)) := by
      rw [List.ofFn_succ]; congr 1
      apply List.ext_getElem <;> simp only [List.length_ofFn, List.getElem_ofFn, g, Fin.val_succ]
      intro i _ _; congr 3; omega
    change H.compSeq (β.liftList (List.ofFn g)) (algebraMap R K z) = _
    rw [hofFn, CosetEnum.liftList_cons, HydraMap.compSeq_cons, AffMap.mul_apply, ih]
    simp only [g, Fin.val_zero, Nat.sub_zero, Equiv.symm_apply_apply,
      Function.iterate_succ_apply', H.algebraMap_eval]

/-- For a proper, centered, integral, scalar `Λ`-Hydra map `H` and any `n ≥ 1`, the numen value
`X_H(n)` does not belong to `R` (embedded in `K`). -/
theorem properNumenNat_notMem_range_of_pos {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered)
    (hInt : H.IsIntegral) (hSc : H.IsScalarHydra) (n : ℕ) (hn : 1 ≤ n) :
    H.properNumenNat β hP n ∉ (algebraMap R K).range := by
  rw [HydraMap.properNumenNat_eq_numenNat β hP hC,
    show n = digSum (ofNatDigits β.two_le n) from (digSum_ofNatDigits β.two_le n).symm,
    H.numenNat_digSum β hC]
  set w := ofNatDigits β.two_le n
  have hw : w ≠ [] := ofNatDigits_ne_nil β.two_le hn
  have hlast_ne : (w.getLast hw).val ≠ 0 := ofNatDigits_getLast_ne_zero β.two_le hn
  set d := w.getLast hw
  have hw_eq : w = w.dropLast ++ [d] := (List.dropLast_append_getLast hw).symm
  set j₀ := β.equiv.symm d
  have hj₀_ne : j₀ ≠ 0 := by
    intro h0
    have hd_fin : d = β.zeroFin := β.equiv.symm.injective (h0.trans β.symm_zeroFin.symm)
    exact hlast_ne (congr_arg Fin.val hd_fin)
  set L' : List (R ⧸ Λ) := (β.liftList w.dropLast).reverse
  have hnum_eq : H.numenFinList β w = L'.foldl (fun t j ↦ H.branch j t) (H.branch j₀ 0) := by
    have hrev : β.liftList w = (j₀ :: L').reverse := by
      rw [List.reverse_cons, List.reverse_reverse]
      conv_lhs => rw [hw_eq, CosetEnum.liftList_append]
      rfl
    rw [numenFinList_eq_numenList, numenList_eq_apply_zero, hrev,
      compSeq_reverse_eq_foldl, List.foldl_cons]
  have hx₁_notMem : H.branch j₀ 0 ∉ (algebraMap R K).range := by
    rintro ⟨r, hr⟩
    have hmk : Ideal.Quotient.mk Λ (0 : R) = j₀ :=
      (hInt 0 j₀).mp ⟨r, by simpa using hr⟩
    rw [map_zero] at hmk
    exact hj₀_ne hmk.symm
  have hex_v : ∃ v : IsDedekindDomain.HeightOneSpectrum R,
      1 < v.valuation K (H.branch j₀ 0) := by
    by_contra hall; push Not at hall
    exact hx₁_notMem
      (IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hall)
  obtain ⟨v, hv_gt⟩ := hex_v
  have hΛv : Λ ≤ v.asIdeal := by
    by_contra hnot
    have hv_le := valuation_branch_le_one_of_not_le hInt hSc v hnot j₀
      (show v.valuation K (0 : K) ≤ 1 by simp)
    exact not_lt_of_ge hv_le hv_gt
  have hval_gt : 1 < v.valuation K (H.numenFinList β w) := by
    rw [hnum_eq]
    exact lt_of_lt_of_le hv_gt (valuation_foldl_ge_of_one_lt hInt hSc v hΛv L' hv_gt)
  rintro ⟨r, hr⟩
  rw [← hr] at hval_gt
  exact not_lt_of_ge (v.valuation_le_one r) hval_gt

private lemma correspondence_part1_backward_notNat {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered)
    (hInt : H.IsIntegral) (hSc : H.IsScalarHydra)
    (hContr : ∀ w : List (Fin p), w ≠ [] → (∃ d ∈ w, d.val ≠ 0) →
      ∃ v : AbsoluteValue K ℝ, v (H.scalarMultFin β w) < 1)
    (𝔷 : PAdicBase p) (hrat : IsRationalPAdic p 𝔷) (hnotnat : ¬ IsNatPAdic 𝔷)
    (v_conv : AbsoluteValue K ℝ) (z : R)
    (hTend : Filter.Tendsto
      (fun n ↦ v_conv (H.properNumenNat β hP (PAdicBase.apprPow n 𝔷) - algebraMap R K z))
      Filter.atTop (nhds 0)) :
    ∃ T ≥ 1, (H.eval)^[T] z = z := by
  obtain ⟨M, T, hT, hper⟩ := (isRationalPAdic_iff_eventuallyPeriodic_digit β.two_le 𝔷).mp hrat
  set u := digitList β.two_le M 𝔷
  set w := digitList β.two_le T ((PAdicBase.shift β.two_le)^[M] 𝔷)
  have hwlen : w.length = T := digitList_length β.two_le T _
  have hw : w ≠ [] := fun h ↦ by rw [h] at hwlen; simp at hwlen; omega
  obtain ⟨v_c, hv_c⟩ := hContr w hw
    (exists_ne_zero_period_of_not_isNat β.two_le 𝔷 hnotnat M T hT hper)
  have hmne : H.scalarMultFin β w ≠ 1 := fun h ↦ by rw [h, map_one] at hv_c; linarith
  have hzeq := numen_eventuallyPeriodic_eq_abs β hP hC hSc v_conv 𝔷 M T hT hper
    (algebraMap R K z) hTend hmne
  set y := (1 - H.scalarMultFin β w)⁻¹ * H.numenFinList β w
  set W : List (R ⧸ Λ) := (β.liftList w).reverse; set U : List (R ⧸ Λ) := (β.liftList u).reverse
  have hWlen : W.length = T := by rw [List.length_reverse, liftList_length, hwlen]
  have hW_fold : W.foldl (fun t j ↦ H.branch j t) y = y := by
    rw [← compSeq_reverse_eq_foldl H W y, List.reverse_reverse]
    exact H.compSeq_fixedPoint hSc (β.liftList w) hmne
  have hU_fold : U.foldl (fun t j ↦ H.branch j t) y = algebraMap R K z := by
    rw [← compSeq_reverse_eq_foldl H U y, List.reverse_reverse]; exact hzeq.symm
  let g : ℕ → R ⧸ Λ := fun k ↦ W.get ⟨k % W.length, Nat.mod_lt k (by omega)⟩
  let orb : ℕ → K := fun k ↦ Nat.rec (motive := fun _ ↦ K) y (fun n t ↦ H.branch (g n) t) k
  have horb_foldl : ∀ k ≤ W.length, orb k = (W.take k).foldl (fun t j ↦ H.branch j t) y := by
    intro k hk; induction k with
    | zero => simp [orb]
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
        List.foldl_nil, ← ih (by omega)]
      change H.branch (g k) (orb k) = H.branch W[k] (orb k)
      congr 2; simp [g, Nat.mod_eq_of_lt (by omega : k < W.length)]
  have horb_per : ∀ k, orb (k + T) = orb k := fun k ↦ by
    induction k with
    | zero =>
      have h1 := horb_foldl W.length le_rfl; rw [List.take_length, hW_fold, hWlen] at h1
      simpa [orb] using h1
    | succ k ih =>
      rw [show k + 1 + T = (k + T) + 1 by omega]
      change H.branch (g (k + T)) (orb (k + T)) = H.branch (g k) (orb k)
      rw [ih]; congr 2; simp [g, hWlen, Nat.add_mod_right]
  have horb_val : ∀ (v : IsDedekindDomain.HeightOneSpectrum R),
      Λ ≤ v.asIdeal → ∀ k, v.valuation K (orb k) ≤ 1 := by
    intro v hv k; by_contra hgt; push Not at hgt
    have hinc : ∀ m ≥ 1, v.valuation K (orb k) < v.valuation K (orb (k + m)) := by
      intro m hm; induction m with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exact valuation_branch_gt_of_one_lt hInt hSc v hv (g k) hgt
        · exact lt_trans (ih hmpos)
            (valuation_branch_gt_of_one_lt hInt hSc v hv (g (k + m)) (lt_trans hgt (ih hmpos)))
    have hlt := hinc T hT; rw [horb_per k] at hlt; exact lt_irrefl _ hlt
  let uOrb : ℕ → K := fun k ↦ (U.take k).foldl (fun t j ↦ H.branch j t) y
  have huOrb_val : ∀ (v : IsDedekindDomain.HeightOneSpectrum R),
      Λ ≤ v.asIdeal → ∀ k ≤ U.length, v.valuation K (uOrb k) ≤ 1 := by
    intro v hv k _; by_contra hgt; push Not at hgt
    have hle := valuation_foldl_ge_of_one_lt hInt hSc v hv (U.drop k) hgt
    rw [show (U.drop k).foldl (fun t j ↦ H.branch j t) (uOrb k) = algebraMap R K z by
      rw [← List.foldl_append, List.take_append_drop, hU_fold]] at hle
    exact not_lt_of_ge (le_trans hle (v.valuation_le_one z)) hgt
  have huOrb_eq_orb : ∀ k ≤ U.length, uOrb k = orb k := fun k hk ↦ by
    induction k with
    | zero => simp [uOrb, orb]
    | succ k ih =>
      have hstep_u : uOrb (k + 1) = H.branch U[k] (orb k) := by
        dsimp only [uOrb]
        rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
          List.foldl_nil, ← ih (by omega)]
      have hj : U[k] = g k := branch_eq_of_valuation_le_one hInt hSc
        (fun v hv ↦ by rw [← hstep_u]; exact huOrb_val v hv (k + 1) hk)
        (fun v hv ↦ horb_val v hv (k + 1))
      rw [hstep_u, hj]
  have horb_U : orb U.length = algebraMap R K z := by
    rw [← huOrb_eq_orb U.length le_rfl]; simpa [uOrb] using hU_fold
  have horb_eval : ∀ m, orb (U.length + m) = algebraMap R K ((H.eval)^[m] z) := fun m ↦ by
    induction m with
    | zero => simpa using horb_U
    | succ m ih =>
      have hmem : orb (U.length + m + 1) ∈ (algebraMap R K).range := by
        apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
        intro v; by_cases hv : Λ ≤ v.asIdeal
        · exact horb_val v hv (U.length + m + 1)
        · change v.valuation K (H.branch (g (U.length + m)) (orb (U.length + m))) ≤ 1
          rw [ih]
          exact valuation_branch_le_one_of_not_le hInt hSc v hv _ (v.valuation_le_one _)
      obtain ⟨s, hs⟩ := hmem
      have hcos : Ideal.Quotient.mk Λ ((H.eval)^[m] z) = g (U.length + m) :=
        (hInt _ _).mp ⟨s, by simpa [orb, ih] using hs⟩
      change H.branch (g (U.length + m)) (orb (U.length + m)) = _
      rw [ih, ← hcos, ← H.algebraMap_eval, Function.iterate_succ_apply']
  refine ⟨T, hT, IsFractionRing.injective R K ?_⟩
  rw [← horb_eval T, horb_per U.length, horb_U]

/-- Nonzero strengthening of Theorem `thm:CP` (`Hydra_Map_Formalism.tex:1494-1508`): for a proper,
centered, integral, scalar `Λ`-Hydra map `H` satisfying the contraction hypothesis (i) for all
`n ≥ 1`, a nonzero element `z ∈ R \ {0}` is periodic under `H` if and only if `z` is the limit of
`X_H([𝔷]_{p^n})` at some absolute value on `K` for some rational non-natural `p`-adic integer
`𝔷 ∈ (ℤ_p \ ℕ₀) ∩ ℚ`. -/
theorem correspondence_part1_nonzero {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered)
    (hInt : H.IsIntegral) (hSc : H.IsScalarHydra)
    (hContr : ∀ n : ℕ, 1 ≤ n →
      ∃ v : AbsoluteValue K ℝ, v (H.scalarMultFin β (ofNatDigits β.two_le n)) < 1)
    (z : R) (hz : z ≠ 0) :
    (∃ T ≥ 1, (H.eval)^[T] z = z) ↔
      ∃ (𝔷 : PAdicBase p), IsRationalPAdic p 𝔷 ∧ ¬ IsNatPAdic 𝔷 ∧
        ∃ v : AbsoluteValue K ℝ,
          Filter.Tendsto
            (fun n ↦ v (H.properNumenNat β hP (PAdicBase.apprPow n 𝔷) - algebraMap R K z))
            Filter.atTop (nhds 0) := by
  have hContr' := contraction_of_nat_contraction hSc hContr
  constructor
  · rintro ⟨T, hT, hper⟩
    let w : List (Fin p) :=
      List.ofFn fun i : Fin T ↦ β.equiv (Ideal.Quotient.mk Λ ((H.eval)^[T - 1 - i.val] z))
    have hwlen : w.length = T := List.length_ofFn
    have hw : w ≠ [] := fun h ↦ by rw [h] at hwlen; simp at hwlen; omega
    have hfix : H.compSeq (β.liftList w) (algebraMap R K z) = algebraMap R K z := by
      simpa [w, hper] using compSeq_orbit_of_eval H β z T
    have hne_zero : ∃ d ∈ w, d.val ≠ 0 := by
      by_contra hall; push Not at hall
      have hzero_list : β.liftList w = List.replicate T (0 : R ⧸ Λ) := by
        apply List.ext_getElem
        · rw [liftList_length, List.length_replicate, hwlen]
        · intro i hi₁ _
          rw [liftList_getElem, List.getElem_replicate,
            show w[i]'(by rwa [liftList_length] at hi₁) = β.zeroFin from
              Fin.ext (hall _ (List.getElem_mem _)), CosetEnum.symm_zeroFin]
      have hpow0 : ∀ k (x : K),
          H.compSeq (List.replicate k (0 : R ⧸ Λ)) x = ((H.branch 0).linear 1) ^ k * x := by
        intro k x; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.replicate_succ, HydraMap.compSeq_cons, AffMap.mul_apply, ih, AffMap.eval_def,
            H.branch_linear_eq_mul hSc 0, (HydraMap.isCentered_iff_shift_eq_zero H).mp hC,
            add_zero, pow_succ', mul_assoc]
      rw [hzero_list, hpow0] at hfix
      have hrpow1 : ((H.branch 0).linear 1) ^ T = 1 :=
        mul_right_cancel₀ ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hz)
          (by simpa [one_mul] using hfix)
      obtain ⟨v, _, hv⟩ := exists_place_expanding_of_isIntegral hInt hSc
      have hgt1 : 1 < v.valuation K (((H.branch 0).linear 1) ^ T) := by
        rw [map_pow]; exact one_lt_pow₀ (hv 0) (by omega)
      rw [hrpow1, map_one] at hgt1; exact lt_irrefl _ hgt1
    obtain ⟨v, hv⟩ := hContr' w hw hne_zero
    have hmne : H.scalarMultFin β w ≠ 1 := fun h ↦ by rw [h, map_one] at hv; linarith
    have hzeq : algebraMap R K z = (1 - H.scalarMultFin β w)⁻¹ * H.numenFinList β w := by
      rw [H.compSeq_apply_of_isScalar hSc] at hfix
      have hlin : (1 - H.scalarMultFin β w) * algebraMap R K z = H.numenFinList β w := by
        rw [HydraMap.scalarMultFin, numenFinList_eq_numenList, sub_mul, one_mul]
        exact sub_eq_of_eq_add' hfix.symm
      rw [← hlin, inv_mul_cancel_left₀ (sub_ne_zero.mpr hmne.symm)]
    refine ⟨periodicPAdic w hw, periodicPAdic_isRationalPAdic β.two_le w hw,
      periodicPAdic_not_isNatPAdic_of_exists_ne_zero β.two_le w hw hne_zero, v, ?_⟩
    rw [hzeq]; exact tendsto_numen_periodicPAdic_abs β hP hC hSc w hw v hv
  · rintro ⟨𝔷, hrat, hnotnat, v_conv, hTend⟩
    exact correspondence_part1_backward_notNat β hP hC hInt hSc hContr' 𝔷 hrat hnotnat v_conv z
      hTend

/-- Theorem `thm:CP` (`Hydra_Map_Formalism.tex:1494-1508`, `v4`): for a proper, centered, integral,
scalar `Λ`-Hydra map `H` satisfying the contraction hypothesis (i) for all `n ≥ 1`, an element
`z ∈ R` is periodic under `H` if and only if `z` is the limit of `X_H([𝔷]_{p^n})` at some
absolute value on `K` for some rational `p`-adic integer `𝔷 ∈ ℤ_p ∩ ℚ`. -/
theorem correspondence_part1 {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered)
    (hInt : H.IsIntegral) (hSc : H.IsScalarHydra)
    (hContr : ∀ n : ℕ, 1 ≤ n →
      ∃ v : AbsoluteValue K ℝ, v (H.scalarMultFin β (ofNatDigits β.two_le n)) < 1)
    (z : R) :
    (∃ T ≥ 1, (H.eval)^[T] z = z) ↔
      ∃ (𝔷 : PAdicBase p), IsRationalPAdic p 𝔷 ∧
        ∃ v : AbsoluteValue K ℝ,
          Filter.Tendsto
            (fun n ↦ v (H.properNumenNat β hP (PAdicBase.apprPow n 𝔷) - algebraMap R K z))
            Filter.atTop (nhds 0) := by
  constructor
  · intro hper
    by_cases hz : z = 0
    · subst hz
      obtain ⟨v, _⟩ := hContr 1 le_rfl
      refine ⟨0, ⟨0, 1, Nat.one_pos, Nat.coprime_one_right p, by simp⟩, v, ?_⟩
      have h0 : (fun n ↦ v (H.properNumenNat β hP
            (PAdicBase.apprPow n (0 : PAdicBase p)) - algebraMap R K 0)) = fun _ ↦ 0 := by
        ext n
        rw [show (0 : PAdicBase p) = ((0 : ℕ) : PAdicBase p) from Nat.cast_zero.symm,
          PAdicBase.apprPow_natCast β.two_le, Nat.zero_mod,
          HydraMap.properNumenNat_eq_numenNat β hP hC, HydraMap.numenNat_zero,
          map_zero, sub_self, map_zero]
      rw [h0]
      exact tendsto_const_nhds
    · obtain ⟨𝔷, hrat, _, v, htend⟩ :=
        (correspondence_part1_nonzero β hP hC hInt hSc hContr z hz).mp hper
      exact ⟨𝔷, hrat, v, htend⟩
  · rintro ⟨𝔷, hrat, v_conv, hTend⟩
    by_cases hnat : IsNatPAdic 𝔷
    · obtain ⟨n, rfl⟩ := hnat
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hconst : (fun m ↦ v_conv (H.properNumenNat β hP
              (PAdicBase.apprPow m ((0 : ℕ) : PAdicBase p)) - algebraMap R K z)) =
            fun _ ↦ v_conv (algebraMap R K z) := by
          ext m
          rw [PAdicBase.apprPow_natCast β.two_le, Nat.zero_mod,
            HydraMap.properNumenNat_eq_numenNat β hP hC, HydraMap.numenNat_zero, zero_sub,
            v_conv.map_neg]
        rw [hconst] at hTend
        have hv0 : v_conv (algebraMap R K z) = 0 :=
          tendsto_nhds_unique (tendsto_const_nhds (x := v_conv (algebraMap R K z))) hTend
        have hz0 : z = 0 :=
          IsFractionRing.injective R K (by rw [map_zero]; exact v_conv.eq_zero.mp hv0)
        exact ⟨1, le_rfl,
          by rw [hz0, Function.iterate_one]; exact HydraMap.eval_zero_of_isCentered hC⟩
      · have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) β.two_le
        have hev : ∀ m ≥ n, v_conv (H.properNumenNat β hP
              (PAdicBase.apprPow m (n : PAdicBase p)) - algebraMap R K z) =
            v_conv (H.properNumenNat β hP n - algebraMap R K z) := fun m hm ↦ by
          have hlt : n < p ^ m := lt_of_lt_of_le (Nat.lt_two_pow_self (n := n))
            (le_trans (Nat.pow_le_pow_left β.two_le n) (Nat.pow_le_pow_right hp_pos hm))
          rw [PAdicBase.apprPow_natCast β.two_le, Nat.mod_eq_of_lt hlt]
        have hconst_tend : Filter.Tendsto
            (fun _ : ℕ ↦ v_conv (H.properNumenNat β hP n - algebraMap R K z))
            Filter.atTop (nhds 0) :=
          hTend.congr' (Filter.eventually_atTop.mpr ⟨n, hev⟩)
        have hv0 : v_conv (H.properNumenNat β hP n - algebraMap R K z) = 0 :=
          tendsto_nhds_unique
            (tendsto_const_nhds (x := v_conv (H.properNumenNat β hP n - algebraMap R K z)))
            hconst_tend
        have hmem : H.properNumenNat β hP n ∈ (algebraMap R K).range :=
          ⟨z, (sub_eq_zero.mp (v_conv.eq_zero.mp hv0)).symm⟩
        exact absurd hmem (properNumenNat_notMem_range_of_pos β hP hC hInt hSc n hn)
    · exact correspondence_part1_backward_notNat β hP hC hInt hSc
        (contraction_of_nat_contraction hSc hContr) 𝔷 hrat hnat v_conv z hTend

end DedekindCorrespondence

/-! ### Shortened Collatz Hypotheses and Non-Vacuity for Theorem `thm:CP` -/

section CollatzVerification

open HydraMap

private lemma shortenedCollatz_linear_one_zero :
    (shortenedCollatz.branch 0).linear 1 = (1 / 2 : ℚ) := by classical simp [shortenedCollatz]
private lemma shortenedCollatz_linear_one_one :
    (shortenedCollatz.branch 1).linear 1 = (3 / 2 : ℚ) := by
  classical simp [shortenedCollatz, quotTwo_one_ne_zero]

private lemma norm3_int_eq_one {k : ℤ} (h : ¬ (3 : ℤ) ∣ k) : ‖(k : ℚ_[3])‖ = 1 :=
  le_antisymm (Padic.norm_int_le_one k)
    (not_lt.mp fun hlt ↦ h (by simpa using (Padic.norm_intCast_lt_one_iff (p := 3)).mp hlt))
private lemma norm3_two : ‖(2 : ℚ_[3])‖ = 1 := by
  simpa using norm3_int_eq_one (k := 2) (by omega)
private lemma norm3_three : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 3)
private lemma fin2_cases (d : Fin 2) : d = 0 ∨ d = 1 := by fin_cases d <;> simp

private lemma shortenedCollatz_scalarMultFin_eq (w : List (Fin 2)) :
    shortenedCollatz.scalarMultFin twoCosetEnum w =
      (3 : ℚ) ^ (w.count 1) / (2 : ℚ) ^ w.length := by
  induction w with
  | nil => simp [HydraMap.scalarMultFin, HydraMap.scalarMult_nil]
  | cons d ds ih =>
    rw [HydraMap.scalarMultFin, CosetEnum.liftList_cons,
      shortenedCollatz.scalarMult_cons shortenedCollatz_isScalar]
    change (shortenedCollatz.branch (twoCosetEnum.equiv.symm d)).linear 1 *
        shortenedCollatz.scalarMultFin twoCosetEnum ds = _
    rw [ih]
    rcases fin2_cases d with rfl | rfl
    · rw [twoCosetEnum_symm_zero, shortenedCollatz_linear_one_zero,
        List.count_cons_of_ne (by decide), List.length_cons, pow_succ']; ring
    · rw [twoCosetEnum_symm_one, shortenedCollatz_linear_one_one, List.count_cons_self,
        List.length_cons, pow_succ', pow_succ']; ring

private lemma shortenedCollatz_scalarMultFin_norm3_lt (w : List (Fin 2))
    (h1 : ∃ d ∈ w, d.val ≠ 0) :
    ‖(shortenedCollatz.scalarMultFin twoCosetEnum w : ℚ_[3])‖ < 1 := by
  rw [shortenedCollatz_scalarMultFin_eq]
  have hcnt : 0 < w.count 1 := by
    obtain ⟨d, hmem, hne⟩ := h1
    have hd1 : d = 1 := by rcases fin2_cases d with rfl | rfl <;> simp_all
    exact List.count_pos_iff.mpr (hd1 ▸ hmem)
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_pow, norm_div, norm_pow, norm_pow]
  simp only [Rat.cast_ofNat, norm3_two, norm3_three, one_pow, div_one]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hcnt)

/-- Hypothesis (i) of Theorem `thm:CP` holds for `shortenedCollatz` (`T_3`): every nonempty
string `w : List (Fin 2)` has a contracting absolute value (`|·|_3` if `1 ∈ w`, `|·|_∞` if all
digits are `0`). -/
theorem shortenedCollatz_contracting (w : List (Fin 2)) (hw : w ≠ []) :
    ∃ v : AbsoluteValue ℚ ℝ, v (shortenedCollatz.scalarMultFin twoCosetEnum w) < 1 := by
  by_cases h1 : ∃ d ∈ w, d.val ≠ 0
  · exact ⟨absOfNormedFieldHom (Rat.castHom ℚ_[3]),
      shortenedCollatz_scalarMultFin_norm3_lt w h1⟩
  · push Not at h1
    refine ⟨absOfNormedFieldHom (Rat.castHom ℝ), ?_⟩
    have hcnt : w.count 1 = 0 := List.count_eq_zero.mpr fun hmem ↦ by
      have := h1 1 hmem; simp at this
    rw [absOfNormedFieldHom_apply, shortenedCollatz_scalarMultFin_eq, hcnt, pow_zero, one_div,
      map_inv₀, map_pow, map_ofNat, Real.norm_eq_abs, abs_inv, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), ← inv_pow]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (List.length_pos_of_ne_nil hw))

/-- Hypothesis (ii) of Theorem `thm:CP` holds for `shortenedCollatz` (`T_3`) at the `2`-adic
place: both branch scalars `1/2` and `3/2` have `2`-adic norm `2 > 1`. -/
theorem shortenedCollatz_expanding_two :
    ∀ j : ℤ ⧸ twoIdeal, 1 < ‖((shortenedCollatz.branch j).linear 1 : ℚ_[2])‖ := by
  have h2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
  have h3 : ‖(3 : ℚ_[2])‖ = 1 := by
    simpa using (Padic.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by decide)
  intro j; rcases quotTwo_eq_zero_or_one j with rfl | rfl
  · rw [shortenedCollatz_linear_one_zero]; simp [h2]
  · rw [shortenedCollatz_linear_one_one]; simp [h2, h3]

/-- Joint non-vacuity witness for Theorem `thm:CP` (`correspondence_part1`): `shortenedCollatz`
satisfies all hypotheses of `correspondence_part1`, and both sides of the equivalence hold at
`z = 0` and `z = 1`. -/
theorem shortenedCollatz_correspondence_nonvacuous :
    shortenedCollatz.IsProper ∧ shortenedCollatz.IsCentered ∧
      shortenedCollatz.IsIntegral ∧ shortenedCollatz.IsScalarHydra ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ v : AbsoluteValue ℚ ℝ,
          v (shortenedCollatz.scalarMultFin twoCosetEnum
            (ofNatDigits twoCosetEnum.two_le n)) < 1) ∧
      (∃ T ≥ 1, (shortenedCollatz.eval)^[T] 0 = 0) ∧
      (∃ (𝔷 : PAdicBase 2), IsRationalPAdic 2 𝔷 ∧
        ∃ v : AbsoluteValue ℚ ℝ,
          Filter.Tendsto
            (fun n ↦ v (shortenedCollatz.properNumenNat twoCosetEnum shortenedCollatz_isProper
              (PAdicBase.apprPow n 𝔷) - algebraMap ℤ ℚ 0))
            Filter.atTop (nhds 0)) ∧
      (∃ T ≥ 1, (shortenedCollatz.eval)^[T] 1 = 1) ∧
      (∃ (𝔷 : PAdicBase 2), IsRationalPAdic 2 𝔷 ∧
        ∃ v : AbsoluteValue ℚ ℝ,
          Filter.Tendsto
            (fun n ↦ v (shortenedCollatz.properNumenNat twoCosetEnum shortenedCollatz_isProper
              (PAdicBase.apprPow n 𝔷) - algebraMap ℤ ℚ 1))
            Filter.atTop (nhds 0)) := by
  have hContr : ∀ n : ℕ, 1 ≤ n →
      ∃ v : AbsoluteValue ℚ ℝ,
        v (shortenedCollatz.scalarMultFin twoCosetEnum
          (ofNatDigits twoCosetEnum.two_le n)) < 1 :=
    fun n hn ↦ shortenedCollatz_contracting _ (ofNatDigits_ne_nil twoCosetEnum.two_le hn)
  have h0_per : ∃ T ≥ 1, (shortenedCollatz.eval)^[T] 0 = 0 := by
    refine ⟨1, le_rfl, ?_⟩
    rw [Function.iterate_one]
    exact HydraMap.eval_zero_of_isCentered shortenedCollatz_isCentered
  have h1_per : ∃ T ≥ 1, (shortenedCollatz.eval)^[T] 1 = 1 := by
    refine ⟨2, by omega, ?_⟩
    change shortenedCollatz.eval (shortenedCollatz.eval 1) = 1
    rw [show shortenedCollatz.eval 1 = 2 by simpa using shortenedCollatz_eval_odd 0,
      show shortenedCollatz.eval 2 = 1 by simpa using shortenedCollatz_eval_even 1]
  have h0_num := (correspondence_part1 twoCosetEnum shortenedCollatz_isProper
    shortenedCollatz_isCentered shortenedCollatz_isIntegral shortenedCollatz_isScalar
    hContr 0).mp h0_per
  have h1_num := (correspondence_part1 twoCosetEnum shortenedCollatz_isProper
    shortenedCollatz_isCentered shortenedCollatz_isIntegral shortenedCollatz_isScalar
    hContr 1).mp h1_per
  exact ⟨shortenedCollatz_isProper, shortenedCollatz_isCentered, shortenedCollatz_isIntegral,
    shortenedCollatz_isScalar, hContr, h0_per, h0_num, h1_per, h1_num⟩

end CollatzVerification

end Papers.arxiv_2601_17030
