module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Nyadjo Fonga, "The Multiplicative
   Persistence Conjecture: Resolving the \(2\)-Adic Obstruction for Nonzero Even Targets",
   arXiv:2608.27802, https://arxiv.org/abs/2608.27802. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_27802/README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2608_27802.Defs

import Mathlib.Algebra.Field.GeomSum

/-!
# Uniform Bounds for $p$-Adic Valuations and Resolution of Conjecture B

This module formalizes Section 3 and the resolution of Conjecture B from
Patrick Nyadjo Fonga, *The Multiplicative Persistence Conjecture: Resolving the $2$-Adic
Obstruction for Nonzero Even Targets* (`arXiv:2608.27802`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_27802.coeffSumBound`: coefficient sum bound
  $B(\nu) = 1 + (b - 1)\sum_{d=2}^{b-1} (d - 1)\nu_d$.
- `Papers.arxiv_2608_27802.growthFactor`: growth factor $\lambda = \log_p(b) / v_p(b)$.
- `Papers.arxiv_2608_27802.initialValBound`: initial valuation bound $\rho_p(\nu)$.
- `Papers.arxiv_2608_27802.recursiveValBound`: recursive valuation upper-bound sequence
  $(R_k)_{k \ge 0}$.
- `Papers.arxiv_2608_27802.padicValNat_eq_zero_of_no_dvd_exceptional`,
  `Papers.arxiv_2608_27802.padicValNat_le_recursiveValBound`,
  `Papers.arxiv_2608_27802.general_padicVal_bound_of_gt_one`,
  `Papers.arxiv_2608_27802.general_padicVal_bound_of_eq_one`,
  `Papers.arxiv_2608_27802.sup_padicValNat_lt_top`,
  `Papers.arxiv_2608_27802.bddAbove_padicValNat_fixedDigitFamily`:
  Theorem `thm:general-bound`, establishing uniform finiteness and explicit upper bounds on
  $v_p(x)$ for $x \in \mathcal{A}_b(\nu)$.
- `Papers.arxiv_2608_27802.decimalInitialValBound`,
  `Papers.arxiv_2608_27802.initialValBound_ten_two_eq`,
  `Papers.arxiv_2608_27802.brier_conjecture_bound`,
  `Papers.arxiv_2608_27802.brier_conjecture_sup_lt_top`:
  decimal specialization and Corollary `cor:brier-conjecture`.
- `Papers.arxiv_2608_27802.BrierConjectureB`,
  `Papers.arxiv_2608_27802.brierConjectureB_holds`:
  statement and proof of Conjecture B.

## Source correspondence

- `main.tex` (`arXiv:2608.27802`):
  - Conjecture B (lines 130--145): `BrierConjectureB`, `brierConjectureB_holds`.
  - Theorem `thm:general-bound` (lines 342--685): `coeffSumBound`, `growthFactor`,
    `initialValBound`, `recursiveValBound`, `padicValNat_eq_zero_of_no_dvd_exceptional`,
    `padicValNat_le_recursiveValBound`, `general_padicVal_bound_of_gt_one` (`eq:general-bound`),
    `general_padicVal_bound_of_eq_one` (`eq:general-bound-pure-power`),
    `sup_padicValNat_lt_top`, `bddAbove_padicValNat_fixedDigitFamily`.
  - Decimal table and equation `eq 5` (lines 686--722): `padicValNat_two_digit_two`,
    `padicValNat_two_digit_four`, `padicValNat_two_digit_six`, `padicValNat_two_digit_eight`,
    `decimalInitialValBound`, `initialValBound_ten_two_eq`.
  - Corollary `cor:brier-conjecture` (lines 725--739): `brier_conjecture_bound`
    (`eq:decimal-closed-bound`), `brier_conjecture_sup_lt_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27802

/-! ### 1. Constants and Recursive Upper-Bound Sequence -/

/-- The coefficient sum bound `B(ν) = 1 + (b - 1) * ∑_{d = 2}^{b - 1} (d - 1) * ν d` appearing
in Theorem `thm:general-bound`. -/
def coeffSumBound (b : ℕ) (ν : ℕ → ℕ) : ℕ :=
  1 + (b - 1) * ∑ d ∈ Finset.Ico 2 b, (d - 1) * ν d

/-- Definitional equality for `coeffSumBound`. -/
theorem coeffSumBound_def (b : ℕ) (ν : ℕ → ℕ) :
    coeffSumBound b ν = 1 + (b - 1) * ∑ d ∈ Finset.Ico 2 b, (d - 1) * ν d := by
  rfl

/-- `coeffSumBound b ν` is always at least `1`. -/
theorem one_le_coeffSumBound (b : ℕ) (ν : ℕ → ℕ) : 1 ≤ coeffSumBound b ν := by
  rw [coeffSumBound_def]
  omega

/-- `coeffSumBound b ν` is strictly positive. -/
theorem coeffSumBound_pos (b : ℕ) (ν : ℕ → ℕ) : 0 < coeffSumBound b ν :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_coeffSumBound b ν)

/-- The growth factor `λ = log_p(b) / v_p(b)` associated with a prime `p` dividing the base `b`.
-/
noncomputable def growthFactor (p b : ℕ) : ℝ :=
  Real.logb (p : ℝ) (b : ℝ) / (padicValNat p b : ℝ)

/-- Definitional equality for `growthFactor`. -/
theorem growthFactor_def (p b : ℕ) :
    growthFactor p b = Real.logb (p : ℝ) (b : ℝ) / (padicValNat p b : ℝ) := by
  rfl

private lemma pow_padicValNat_dvd_self {p b : ℕ} (hp : p.Prime) :
    p ^ padicValNat p b ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff (multiplicity p b) b).mpr (Or.inr le_rfl)

/-- If `p` is prime and `p ∣ b` with `2 ≤ b`, then `1 ≤ growthFactor p b`. -/
theorem one_le_growthFactor {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b) :
    1 ≤ growthFactor p b := by
  rw [growthFactor_def]
  set e := padicValNat p b
  have he_pos : 0 < e := padicValNat_base_pos hp hb hpb
  have he_pos_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpow_le : p ^ e ≤ b := Nat.le_of_dvd (by omega) (pow_padicValNat_dvd_self hp)
  have hpow_le_r : ((p : ℝ) ^ e) ≤ (b : ℝ) := by exact_mod_cast hpow_le
  have hlog_le : Real.logb (p : ℝ) ((p : ℝ) ^ e) ≤ Real.logb (p : ℝ) (b : ℝ) :=
    Real.logb_le_logb_of_le hp_gt1 (by positivity) hpow_le_r
  rw [Real.logb_pow, Real.logb_self_eq_one hp_gt1, mul_one] at hlog_le
  exact (one_le_div he_pos_r).mpr hlog_le

/-- If `p` is prime and `p ∣ b` with `2 ≤ b`, then `growthFactor p b = 1` if and only if
`b = p ^ padicValNat p b`. -/
theorem growthFactor_eq_one_iff {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b) :
    growthFactor p b = 1 ↔ b = p ^ padicValNat p b := by
  rw [growthFactor_def]
  set e := padicValNat p b
  have he_pos : 0 < e := padicValNat_base_pos hp hb hpb
  have he_pos_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  constructor
  · intro h1
    have hlogb : Real.logb (p : ℝ) (b : ℝ) = (e : ℝ) := by
      rwa [div_eq_one_iff_eq he_pos_r.ne'] at h1
    have hlog_p_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hlog_eq : Real.log (b : ℝ) = Real.log ((p : ℝ) ^ e) := by
      rw [Real.log_pow, ← hlogb, Real.logb, div_mul_cancel₀ _ hlog_p_pos.ne']
    have hb_eq_r : (b : ℝ) = ((p ^ e : ℕ) : ℝ) := by
      have h := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (b : ℝ)))
        (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (p : ℝ) ^ e)) hlog_eq
      simpa using h
    exact_mod_cast hb_eq_r
  · intro hEq
    have hcast : (b : ℝ) = (p : ℝ) ^ e := by exact_mod_cast hEq
    rw [hcast, Real.logb_pow, Real.logb_self_eq_one hp_gt1, mul_one, div_self he_pos_r.ne']

/-- The initial valuation bound `ρ_p(ν) = max ({0} ∪ {v_p((b - 1)(d - 1) - 1) | 2 ≤ d < b,
0 < ν d, p ∣ d})`. -/
def initialValBound (p b : ℕ) (ν : ℕ → ℕ) : ℕ :=
  ((Finset.Ico 2 b).filter fun d ↦ 0 < ν d ∧ p ∣ d).sup
    fun d ↦ padicValNat p ((b - 1) * (d - 1) - 1)

/-- Definitional equality for `initialValBound`. -/
theorem initialValBound_def (p b : ℕ) (ν : ℕ → ℕ) :
    initialValBound p b ν =
      ((Finset.Ico 2 b).filter fun d ↦ 0 < ν d ∧ p ∣ d).sup
        fun d ↦ padicValNat p ((b - 1) * (d - 1) - 1) := by
  rfl

/-- Any prescribed exceptional digit `d` divisible by `p` has initial valuation at most
`initialValBound p b ν`. -/
theorem le_initialValBound {p b d : ℕ} {ν : ℕ → ℕ}
    (h2 : 2 ≤ d) (hdb : d < b) (hν : 0 < ν d) (hpd : p ∣ d) :
    padicValNat p ((b - 1) * (d - 1) - 1) ≤ initialValBound p b ν := by
  rw [initialValBound_def]
  exact Finset.le_sup (f := fun t ↦ padicValNat p ((b - 1) * (t - 1) - 1))
    (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h2, hdb⟩, hν, hpd⟩)

/-- The recursive upper-bound sequence `R_k` from Theorem `thm:general-bound`:
`R_0 = ρ_p(ν)` and `R_{k + 1} = ⌊λ R_k + log_p B(ν)⌋₊`. -/
noncomputable def recursiveValBound (p b : ℕ) (ν : ℕ → ℕ) : ℕ → ℕ
  | 0 => initialValBound p b ν
  | k + 1 =>
    ⌊growthFactor p b * (recursiveValBound p b ν k : ℝ) +
      Real.logb (p : ℝ) (coeffSumBound b ν : ℝ)⌋₊

/-- Base value `R_0 = ρ_p(ν)` of `recursiveValBound`. -/
@[simp]
theorem recursiveValBound_zero (p b : ℕ) (ν : ℕ → ℕ) :
    recursiveValBound p b ν 0 = initialValBound p b ν := by
  rfl

/-- Recursive step `R_{k + 1} = ⌊λ R_k + log_p B(ν)⌋₊` of `recursiveValBound`. -/
@[simp]
theorem recursiveValBound_succ (p b : ℕ) (ν : ℕ → ℕ) (k : ℕ) :
    recursiveValBound p b ν (k + 1) =
      ⌊growthFactor p b * (recursiveValBound p b ν k : ℝ) +
        Real.logb (p : ℝ) (coeffSumBound b ν : ℝ)⌋₊ := by
  rfl

/-- The sequence `recursiveValBound p b ν` is nondecreasing whenever `p` is prime and `p ∣ b`
with `2 ≤ b`. -/
theorem recursiveValBound_le_succ {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b)
    (ν : ℕ → ℕ) (k : ℕ) :
    recursiveValBound p b ν k ≤ recursiveValBound p b ν (k + 1) := by
  rw [recursiveValBound_succ]
  have hlam : 1 ≤ growthFactor p b := one_le_growthFactor hp hb hpb
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hB_ge1 : (1 : ℝ) ≤ (coeffSumBound b ν : ℝ) := by exact_mod_cast one_le_coeffSumBound b ν
  have hlog_nonneg : 0 ≤ Real.logb (p : ℝ) (coeffSumBound b ν : ℝ) :=
    Real.logb_nonneg hp_gt1 hB_ge1
  have hRk_nonneg : (0 : ℝ) ≤ (recursiveValBound p b ν k : ℝ) := Nat.cast_nonneg _
  refine Nat.le_floor ?_
  nlinarith

/-- Geometric-sum upper bound for `recursiveValBound p b ν k`. -/
theorem recursiveValBound_le_geom_sum {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b)
    (ν : ℕ → ℕ) (k : ℕ) :
    (recursiveValBound p b ν k : ℝ) ≤
      (initialValBound p b ν : ℝ) * (growthFactor p b) ^ k +
        Real.logb (p : ℝ) (coeffSumBound b ν : ℝ) *
          ∑ j ∈ Finset.range k, (growthFactor p b) ^ j := by
  have hlam_ge1 : 1 ≤ growthFactor p b := one_le_growthFactor hp hb hpb
  have hlam_nonneg : 0 ≤ growthFactor p b := by linarith
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hB_ge1 : (1 : ℝ) ≤ (coeffSumBound b ν : ℝ) := by exact_mod_cast one_le_coeffSumBound b ν
  have hlog_nonneg : 0 ≤ Real.logb (p : ℝ) (coeffSumBound b ν : ℝ) :=
    Real.logb_nonneg hp_gt1 hB_ge1
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [recursiveValBound_succ]
    have harg_nonneg :
        0 ≤ growthFactor p b * (recursiveValBound p b ν k : ℝ) +
          Real.logb (p : ℝ) (coeffSumBound b ν : ℝ) := by
      have : (0 : ℝ) ≤ (recursiveValBound p b ν k : ℝ) := Nat.cast_nonneg _
      positivity
    have hfl : (⌊growthFactor p b * (recursiveValBound p b ν k : ℝ) +
        Real.logb (p : ℝ) (coeffSumBound b ν : ℝ)⌋₊ : ℝ) ≤
        growthFactor p b * (recursiveValBound p b ν k : ℝ) +
          Real.logb (p : ℝ) (coeffSumBound b ν : ℝ) :=
      Nat.floor_le harg_nonneg
    have hmul := mul_le_mul_of_nonneg_left ih hlam_nonneg
    have hsum :
        ∑ j ∈ Finset.range (k + 1), (growthFactor p b) ^ j =
          growthFactor p b * (∑ j ∈ Finset.range k, (growthFactor p b) ^ j) + 1 := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
    calc
      (⌊growthFactor p b * (recursiveValBound p b ν k : ℝ) +
          Real.logb (p : ℝ) (coeffSumBound b ν : ℝ)⌋₊ : ℝ)
        ≤ growthFactor p b * (recursiveValBound p b ν k : ℝ) +
            Real.logb (p : ℝ) (coeffSumBound b ν : ℝ) := hfl
      _ ≤ growthFactor p b *
            ((initialValBound p b ν : ℝ) * (growthFactor p b) ^ k +
              Real.logb (p : ℝ) (coeffSumBound b ν : ℝ) *
                ∑ j ∈ Finset.range k, (growthFactor p b) ^ j) +
            Real.logb (p : ℝ) (coeffSumBound b ν : ℝ) := by linarith
      _ = (initialValBound p b ν : ℝ) * (growthFactor p b) ^ (k + 1) +
            Real.logb (p : ℝ) (coeffSumBound b ν : ℝ) *
              (growthFactor p b * (∑ j ∈ Finset.range k, (growthFactor p b) ^ j) + 1) := by
            rw [pow_succ']
            ring
      _ = (initialValBound p b ν : ℝ) * (growthFactor p b) ^ (k + 1) +
            Real.logb (p : ℝ) (coeffSumBound b ν : ℝ) *
              ∑ j ∈ Finset.range (k + 1), (growthFactor p b) ^ j := by rw [← hsum]

/-- Closed-form bound for `recursiveValBound` when `1 < growthFactor p b`. -/
theorem recursiveValBound_le_closed_gt_one {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b)
    (hlam : 1 < growthFactor p b) (ν : ℕ → ℕ) (k : ℕ) :
    recursiveValBound p b ν k ≤
      ⌊(initialValBound p b ν : ℝ) * (growthFactor p b) ^ k +
        Real.logb (p : ℝ) (coeffSumBound b ν : ℝ) *
          (((growthFactor p b) ^ k - 1) / (growthFactor p b - 1))⌋₊ := by
  refine Nat.le_floor ?_
  have hgeom := recursiveValBound_le_geom_sum hp hb hpb ν k
  rwa [geom_sum_eq (ne_of_gt hlam)] at hgeom

/-- Closed-form bound for `recursiveValBound` when `growthFactor p b = 1`. -/
theorem recursiveValBound_le_closed_eq_one {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b)
    (hlam : growthFactor p b = 1) (ν : ℕ → ℕ) (k : ℕ) :
    recursiveValBound p b ν k ≤
      ⌊(initialValBound p b ν : ℝ) +
        (k : ℝ) * Real.logb (p : ℝ) (coeffSumBound b ν : ℝ)⌋₊ := by
  refine Nat.le_floor ?_
  have hgeom := recursiveValBound_le_geom_sum hp hb hpb ν k
  rw [hlam] at hgeom
  simpa [mul_comm] using hgeom

/-! ### 2. Uniform $p$-Adic Valuation Bound (Theorem `thm:general-bound`) -/

/-- First case of Theorem `thm:general-bound`: if no prescribed exceptional digit is divisible by
`p`, then `padicValNat p x = 0` for every `x ∈ FixedDigitFamily b ν`. -/
theorem padicValNat_eq_zero_of_no_dvd_exceptional {p b : ℕ} {ν : ℕ → ℕ} {x : ℕ}
    (hp : p.Prime) (hb : 3 ≤ b) (hpb : p ∣ b)
    (hno : ∀ d, 2 ≤ d → d < b → 0 < ν d → ¬ p ∣ d)
    (hx : x ∈ FixedDigitFamily b ν) :
    padicValNat p x = 0 := by
  have hx_mem := mem_fixedDigitFamily_iff.mp hx
  have hx_pos : 0 < x := hx_mem.1
  have hndvd : ¬ p ∣ x := by
    intro hpx
    have hmod_mem : x % b ∈ Nat.digits b x := by
      rw [Nat.digits_of_two_le_of_pos (by omega) hx_pos]
      exact List.mem_cons_self
    have hbnd := digit_bounds_of_mem_fixedDigitFamily (by omega) hx hmod_mem
    have hp_mod : p ∣ x % b := by
      have hdiv : x = x % b + b * (x / b) := by rw [add_comm, Nat.div_add_mod]
      have hmul : p ∣ b * (x / b) := dvd_mul_of_dvd_left hpb _
      exact (Nat.dvd_add_left hmul).mp (hdiv ▸ hpx)
    have hmod_ne1 : x % b ≠ 1 := fun h1 ↦ hp.not_dvd_one (h1 ▸ hp_mod)
    have hmod_ge2 : 2 ≤ x % b := by omega
    have hcnt_pos : 0 < ν (x % b) := by
      rw [← hx_mem.2.2 (x % b) hmod_ge2 hbnd.2]
      exact List.count_pos_iff.mpr hmod_mem
    exact hno (x % b) hmod_ge2 hbnd.2 hcnt_pos hp_mod
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hndvd

private lemma sum_sub_one_eq_of_map_eq {b : ℕ} {ν : ℕ → ℕ}
    {d : Fin (exceptionalCount b ν) → ℕ}
    (hmap : Finset.univ.val.map d = exceptionalMultiset b ν) :
    ∑ i : Fin (exceptionalCount b ν), (d i - 1) =
      ∑ t ∈ Finset.Ico 2 b, (t - 1) * ν t := by
  have hms : ∀ s : Finset ℕ,
      ((s.sum fun t ↦ Multiset.replicate (ν t) t).map (fun t ↦ t - 1)).sum =
        ∑ t ∈ s, (t - 1) * ν t := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, mul_comm, ih]
  calc
    ∑ i : Fin (exceptionalCount b ν), (d i - 1)
      = ((Finset.univ.val.map d).map (fun t ↦ t - 1)).sum := by
          rw [Multiset.map_map]
          rfl
    _ = ((exceptionalMultiset b ν).map (fun t ↦ t - 1)).sum := by rw [hmap]
    _ = ∑ t ∈ Finset.Ico 2 b, (t - 1) * ν t := by
          rw [exceptionalMultiset_def]
          exact hms (Finset.Ico 2 b)

/-- Recursive bound of Theorem `thm:general-bound`: for every prime `p ∣ b` with `3 ≤ b` and every
`x ∈ FixedDigitFamily b ν`, `padicValNat p x ≤ recursiveValBound p b ν (exceptionalCount b ν)`. -/
theorem padicValNat_le_recursiveValBound {p b : ℕ} {ν : ℕ → ℕ} {x : ℕ}
    (hp : p.Prime) (hb : 3 ≤ b) (hpb : p ∣ b)
    (hx : x ∈ FixedDigitFamily b ν) :
    padicValNat p x ≤ recursiveValBound p b ν (exceptionalCount b ν) := by
  by_cases hpx : p ∣ x
  · have hb2 : 2 ≤ b := by omega
    have hx_pos : 0 < x := (mem_fixedDigitFamily_iff.mp hx).1
    set q := exceptionalCount b ν
    set L := (Nat.digits b x).length
    obtain ⟨_, r, d, hr_mono, hr_lt, hd_bounds, hd_eq, hother, hmap, _, hcorr_mul⟩ :=
      exists_ordered_exceptional_positions hb2 hx
    obtain ⟨hq, hr0, hpd0⟩ :=
      head_exceptional_of_prime_dvd hp hb2 hpb hx hpx hr_mono hd_eq hother
    let a : ℕ → ℕ := fun i ↦ if h : i < q then r ⟨i, h⟩ else L
    let c : ℕ → ℕ := fun i ↦ if h : i < q then (b - 1) * (d ⟨i, h⟩ - 1) else 1
    let T : ℕ → ℕ := fun k ↦ (∑ i ∈ Finset.range (k + 1), c i * b ^ a i) - 1
    have ha0 : a 0 = 0 := by
      have hq' : 0 < q := hq
      dsimp only [a]
      simp only [hq', ↓reduceDIte]
      exact hr0
    have hc0 : c 0 = (b - 1) * (d ⟨0, hq⟩ - 1) := by
      have hq' : 0 < q := hq
      dsimp only [c]
      simp only [hq', ↓reduceDIte]
    have ha_q : a q = L := by
      dsimp only [a]
      simp only [lt_irrefl, ↓reduceDIte]
    have hc_q : c q = 1 := by
      dsimp only [c]
      simp only [lt_irrefl, ↓reduceDIte]
    have hc_pos : ∀ i, 0 < c i := by
      intro i
      dsimp only [c]
      split_ifs with hi
      · have hdi := (hd_bounds ⟨i, hi⟩).1
        have : 0 < b - 1 := by omega
        have : 0 < d ⟨i, hi⟩ - 1 := by omega
        positivity
      · exact Nat.zero_lt_one
    have ha_mono : ∀ i j, i ≤ j → j ≤ q → a i ≤ a j := by
      intro i j hij hjq
      dsimp only [a]
      split_ifs with hi hj
      · exact hr_mono.monotone (Fin.mk_le_mk.mpr hij)
      · exact (hr_lt ⟨i, hi⟩).le
      · omega
      · exact le_rfl
    have hsum_c_range : ∑ i ∈ Finset.range q, c i =
        (b - 1) * ∑ i : Fin q, (d i - 1) := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]
      simp only [i.isLt, ↓reduceDIte]
      rfl
    have hsum_c : ∑ i ∈ Finset.range (q + 1), c i = coeffSumBound b ν := by
      rw [Finset.sum_range_succ, hc_q, hsum_c_range, sum_sub_one_eq_of_map_eq hmap,
        coeffSumBound_def, add_comm]
    have hsum_ge2 : ∀ k, 2 ≤ ∑ i ∈ Finset.range (k + 1), c i * b ^ a i := by
      intro k
      have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
      have hle := Finset.single_le_sum (f := fun i ↦ c i * b ^ a i)
        (fun _ _ ↦ Nat.zero_le _) h0_mem
      rw [ha0, pow_zero, mul_one, hc0] at hle
      have hd0 : 2 ≤ d ⟨0, hq⟩ := (hd_bounds ⟨0, hq⟩).1
      have hprod : 2 ≤ (b - 1) * (d ⟨0, hq⟩ - 1) := by
        have h1 : 2 ≤ b - 1 := by omega
        have h2 : 1 ≤ d ⟨0, hq⟩ - 1 := by omega
        nlinarith
      exact le_trans hprod hle
    have hT_pos : ∀ k, 0 < T k := fun k ↦ by
      dsimp only [T]
      have := hsum_ge2 k
      omega
    have hT_succ : ∀ k, T (k + 1) = T k + c (k + 1) * b ^ a (k + 1) := fun k ↦ by
      dsimp only [T]
      rw [Finset.sum_range_succ]
      have h1 : 1 ≤ ∑ i ∈ Finset.range (k + 1), c i * b ^ a i := le_trans (by decide) (hsum_ge2 k)
      exact Nat.sub_add_comm h1
    have hT_lt : ∀ k, k ≤ q → T k < coeffSumBound b ν * b ^ a k := by
      intro k hkq
      have hsum_le : ∑ i ∈ Finset.range (k + 1), c i * b ^ a i ≤
          coeffSumBound b ν * b ^ a k := by
        calc
          ∑ i ∈ Finset.range (k + 1), c i * b ^ a i
            ≤ ∑ i ∈ Finset.range (k + 1), c i * b ^ a k := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                exact Nat.mul_le_mul_left _
                  (Nat.pow_le_pow_right (by omega) (ha_mono i k hik hkq))
          _ = (∑ i ∈ Finset.range (k + 1), c i) * b ^ a k := (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ i ∈ Finset.range (q + 1), c i) * b ^ a k := by
                refine Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset ?_)
                exact Finset.range_mono (Nat.succ_le_succ hkq)
          _ = coeffSumBound b ν * b ^ a k := by rw [hsum_c]
      have hge := hsum_ge2 k
      dsimp only [T]
      omega
    have hind : ∀ k, k ≤ q → padicValNat p (T k) ≤ recursiveValBound p b ν k := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [recursiveValBound_zero]
        have hT0 : T 0 = (b - 1) * (d ⟨0, hq⟩ - 1) - 1 := by
          dsimp only [T]
          rw [Finset.sum_range_one, ha0, pow_zero, mul_one, hc0]
        rw [hT0]
        have hmem_ms : d ⟨0, hq⟩ ∈ exceptionalMultiset b ν := by
          rw [← hmap]
          exact Multiset.mem_map_of_mem d (Finset.mem_univ (⟨0, hq⟩ : Fin (exceptionalCount b ν)))
        have hmem := (mem_exceptionalMultiset_iff b ν (d ⟨0, hq⟩)).mp hmem_ms
        exact le_initialValBound hmem.1 hmem.2.1 hmem.2.2 hpd0
      | succ k ih =>
        intro hk1
        have hstep := valuation_control_step hp hb2 hpb (hc_pos (k + 1)) (coeffSumBound_pos b ν)
          (hT_pos k) (by rw [← hT_succ k]; exact hT_lt (k + 1) hk1)
        rw [← hT_succ k] at hstep
        have ih' := ih (Nat.le_of_succ_le hk1)
        rcases hstep with heq | hlt
        · rw [heq]
          exact le_trans ih' (recursiveValBound_le_succ hp hb2 hpb ν k)
        · rw [recursiveValBound_succ]
          refine Nat.le_floor ?_
          rw [← growthFactor_def] at hlt
          have hlam_nonneg : 0 ≤ growthFactor p b := by
            linarith [one_le_growthFactor hp hb2 hpb]
          have hih_r : (padicValNat p (T k) : ℝ) ≤ (recursiveValBound p b ν k : ℝ) := by
            exact_mod_cast ih'
          have hmul : growthFactor p b * (padicValNat p (T k) : ℝ) ≤
              growthFactor p b * (recursiveValBound p b ν k : ℝ) :=
            mul_le_mul_of_nonneg_left hih_r hlam_nonneg
          linarith
    have hTq : T q = (b - 1) * x := by
      have hrange_q : ∑ i ∈ Finset.range q, c i * b ^ a i =
          ∑ i : Fin q, (b - 1) * (d i - 1) * b ^ r i := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [a, c]
        simp only [i.isLt, ↓reduceDIte]
        rfl
      have hpow_ge1 : 1 ≤ b ^ L := Nat.one_le_pow L b (by omega)
      dsimp only [T]
      rw [Finset.sum_range_succ, ha_q, hc_q, one_mul, hrange_q, add_comm,
        Nat.sub_add_comm hpow_ge1, hcorr_mul]
    have hbound := hind q le_rfl
    rw [hTq, padicValNat_mul_base_sub_one hp hb2 hpb hx_pos.ne'] at hbound
    exact hbound
  · rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hpx]
    exact Nat.zero_le _

/-- Explicit closed-form bound `eq:general-bound` of Theorem `thm:general-bound` when
`1 < growthFactor p b`. -/
theorem general_padicVal_bound_of_gt_one {p b : ℕ} {ν : ℕ → ℕ} {x : ℕ}
    (hp : p.Prime) (hb : 3 ≤ b) (hpb : p ∣ b) (hlam : 1 < growthFactor p b)
    (hx : x ∈ FixedDigitFamily b ν) :
    padicValNat p x ≤
      ⌊(initialValBound p b ν : ℝ) * (growthFactor p b) ^ (exceptionalCount b ν) +
        Real.logb (p : ℝ) (coeffSumBound b ν : ℝ) *
          (((growthFactor p b) ^ (exceptionalCount b ν) - 1) / (growthFactor p b - 1))⌋₊ :=
  le_trans (padicValNat_le_recursiveValBound hp hb hpb hx)
    (recursiveValBound_le_closed_gt_one hp (by omega) hpb hlam ν (exceptionalCount b ν))

/-- Explicit closed-form bound `eq:general-bound-pure-power` of Theorem `thm:general-bound` when
`growthFactor p b = 1` (equivalently `b` is a pure power of `p`). -/
theorem general_padicVal_bound_of_eq_one {p b : ℕ} {ν : ℕ → ℕ} {x : ℕ}
    (hp : p.Prime) (hb : 3 ≤ b) (hpb : p ∣ b) (hlam : growthFactor p b = 1)
    (hx : x ∈ FixedDigitFamily b ν) :
    padicValNat p x ≤
      ⌊(initialValBound p b ν : ℝ) +
        (exceptionalCount b ν : ℝ) * Real.logb (p : ℝ) (coeffSumBound b ν : ℝ)⌋₊ :=
  le_trans (padicValNat_le_recursiveValBound hp hb hpb hx)
    (recursiveValBound_le_closed_eq_one hp (by omega) hpb hlam ν (exceptionalCount b ν))

/-- Uniform boundedness of `padicValNat p` on `FixedDigitFamily b ν`
(Theorem `thm:general-bound`). -/
theorem bddAbove_padicValNat_fixedDigitFamily {p b : ℕ} (hp : p.Prime) (hb : 3 ≤ b)
    (hpb : p ∣ b) (ν : ℕ → ℕ) :
    BddAbove ((padicValNat p) '' FixedDigitFamily b ν) := by
  refine ⟨recursiveValBound p b ν (exceptionalCount b ν), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact padicValNat_le_recursiveValBound hp hb hpb hx

/-- Extended-natural supremum form of Theorem `thm:general-bound`:
`⨆ x ∈ FixedDigitFamily b ν, (padicValNat p x : ℕ∞) < ⊤`. -/
theorem sup_padicValNat_lt_top {p b : ℕ} (hp : p.Prime) (hb : 3 ≤ b) (hpb : p ∣ b)
    (ν : ℕ → ℕ) :
    (⨆ x ∈ FixedDigitFamily b ν, (padicValNat p x : ℕ∞)) < ⊤ := by
  refine lt_of_le_of_lt ?_ (WithTop.coe_lt_top (recursiveValBound p b ν (exceptionalCount b ν)))
  refine iSup₂_le fun x hx ↦ ?_
  exact Nat.cast_le.mpr (padicValNat_le_recursiveValBound hp hb hpb hx)

/-! ### 3. Decimal Specialization, Corollary `cor:brier-conjecture`, and Conjecture B -/

private lemma padicValNat_two_pow_mul_odd {k m : ℕ} (hm : ¬ 2 ∣ m) :
    padicValNat 2 (2 ^ k * m) = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm0 : m ≠ 0 := fun h0 ↦ hm (h0 ▸ dvd_zero 2)
  rw [Nat.padicValNat_def, Nat.multiplicity_mul (by positivity) hm0,
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hm, add_zero]

/-- Table value `v_2(9 * (2 - 1) - 1) = v_2(8) = 3`. -/
theorem padicValNat_two_digit_two : padicValNat 2 (9 * (2 - 1) - 1) = 3 := by
  change padicValNat 2 (2 ^ 3 * 1) = 3
  exact padicValNat_two_pow_mul_odd (by decide)

/-- Table value `v_2(9 * (4 - 1) - 1) = v_2(26) = 1`. -/
theorem padicValNat_two_digit_four : padicValNat 2 (9 * (4 - 1) - 1) = 1 := by
  change padicValNat 2 (2 ^ 1 * 13) = 1
  exact padicValNat_two_pow_mul_odd (by decide)

/-- Table value `v_2(9 * (6 - 1) - 1) = v_2(44) = 2`. -/
theorem padicValNat_two_digit_six : padicValNat 2 (9 * (6 - 1) - 1) = 2 := by
  change padicValNat 2 (2 ^ 2 * 11) = 2
  exact padicValNat_two_pow_mul_odd (by decide)

/-- Table value `v_2(9 * (8 - 1) - 1) = v_2(62) = 1`. -/
theorem padicValNat_two_digit_eight : padicValNat 2 (9 * (8 - 1) - 1) = 1 := by
  change padicValNat 2 (2 ^ 1 * 31) = 1
  exact padicValNat_two_pow_mul_odd (by decide)

/-- Explicit piecewise formula for the decimal initial valuation bound `ρ_2(ν)` in base `10`. -/
def decimalInitialValBound (ν : ℕ → ℕ) : ℕ :=
  if 0 < ν 2 then 3
  else if 0 < ν 6 then 2
  else if 0 < ν 4 + ν 8 then 1
  else 0

/-- Definitional equality for `decimalInitialValBound`. -/
theorem decimalInitialValBound_def (ν : ℕ → ℕ) :
    decimalInitialValBound ν =
      if 0 < ν 2 then 3
      else if 0 < ν 6 then 2
      else if 0 < ν 4 + ν 8 then 1
      else 0 := by
  rfl

/-- Agreement of `initialValBound 2 10 ν` with the explicit piecewise formula
`decimalInitialValBound ν`. -/
theorem initialValBound_ten_two_eq (ν : ℕ → ℕ) :
    initialValBound 2 10 ν = decimalInitialValBound ν := by
  apply le_antisymm
  · rw [initialValBound_def, decimalInitialValBound_def]
    refine Finset.sup_le fun d hd ↦ ?_
    obtain ⟨hdIco, hνd, h2d⟩ := Finset.mem_filter.mp hd
    obtain ⟨h2, h10⟩ := Finset.mem_Ico.mp hdIco
    have hcases : d = 2 ∨ d = 4 ∨ d = 6 ∨ d = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [padicValNat_two_digit_two]
      simp only [hνd, ↓reduceIte, le_rfl]
    · rw [padicValNat_two_digit_four]
      split_ifs <;> omega
    · rw [padicValNat_two_digit_six]
      split_ifs <;> omega
    · rw [padicValNat_two_digit_eight]
      split_ifs <;> omega
  · rw [decimalInitialValBound_def]
    split_ifs with h2 h6 h48
    · rw [← padicValNat_two_digit_two]
      exact le_initialValBound (p := 2) (b := 10) (by decide) (by decide) h2 (by decide)
    · exact le_trans padicValNat_two_digit_six.ge
        (le_initialValBound (p := 2) (b := 10) (by decide) (by decide) h6 (by decide))
    · by_cases h4 : 0 < ν 4
      · rw [← padicValNat_two_digit_four]
        exact le_initialValBound (p := 2) (b := 10) (by decide) (by decide) h4 (by decide)
      · have h8 : 0 < ν 8 := by omega
        rw [← padicValNat_two_digit_eight]
        exact le_initialValBound (p := 2) (b := 10) (by decide) (by decide) h8 (by decide)
    · exact Nat.zero_le _

/-- `v_2(10) = 1`. -/
theorem padicValNat_two_ten : padicValNat 2 10 = 1 := by
  change padicValNat 2 (2 ^ 1 * 5) = 1
  exact padicValNat_two_pow_mul_odd (by decide)

/-- In base `10` with `p = 2`, the growth factor equals `log_2(10)`. -/
theorem growthFactor_two_ten : growthFactor 2 10 = Real.logb 2 10 := by
  rw [growthFactor_def, padicValNat_two_ten]
  norm_num

/-- The decimal growth factor `log_2(10)` satisfies `1 < growthFactor 2 10`. -/
theorem one_lt_growthFactor_two_ten : 1 < growthFactor 2 10 := by
  have hle := one_le_growthFactor (p := 2) (b := 10) Nat.prime_two (by decide) (by decide)
  refine lt_of_le_of_ne hle fun hEq ↦ ?_
  have hpow :=
    (growthFactor_eq_one_iff (p := 2) (b := 10) Nat.prime_two (by decide) (by decide)).mp hEq.symm
  rw [padicValNat_two_ten] at hpow
  omega

/-- Corollary `cor:brier-conjecture` (`eq:decimal-closed-bound`): explicit uniform upper bound on
`v_2(x)` for every decimal integer `x ∈ FixedDigitFamily 10 ν`. -/
theorem brier_conjecture_bound {ν : ℕ → ℕ} {x : ℕ}
    (hx : x ∈ FixedDigitFamily 10 ν) :
    padicValNat 2 x ≤
      ⌊(decimalInitialValBound ν : ℝ) * (Real.logb 2 10) ^ (exceptionalCount 10 ν) +
        (((Real.logb 2 10) ^ (exceptionalCount 10 ν) - 1) / (Real.logb 2 10 - 1)) *
          Real.logb 2 (coeffSumBound 10 ν : ℝ)⌋₊ := by
  have h := general_padicVal_bound_of_gt_one Nat.prime_two (by decide) (by decide)
    one_lt_growthFactor_two_ten hx
  rw [initialValBound_ten_two_eq, growthFactor_two_ten] at h
  simpa [mul_comm] using h

/-- Extended-natural supremum form of Corollary `cor:brier-conjecture`:
`⨆ x ∈ FixedDigitFamily 10 ν, (padicValNat 2 x : ℕ∞) < ⊤`. -/
theorem brier_conjecture_sup_lt_top (ν : ℕ → ℕ) :
    (⨆ x ∈ FixedDigitFamily 10 ν, (padicValNat 2 x : ℕ∞)) < ⊤ :=
  sup_padicValNat_lt_top Nat.prime_two (by decide) (by decide) ν

/-- Conjecture B (Brier, Clavier, Gutsche, and Naccache): for every fixed multiplicity vector
`ν : ℕ → ℕ` of decimal digits `2, ..., 9`, the `2`-adic valuation `v_2(x)` is uniformly bounded
over `x ∈ FixedDigitFamily 10 ν`. -/
def BrierConjectureB : Prop :=
  ∀ ν : ℕ → ℕ, ∃ C : ℕ, ∀ x ∈ FixedDigitFamily 10 ν, padicValNat 2 x ≤ C

/-- Definitional equality for `BrierConjectureB`. -/
theorem brierConjectureB_def :
    BrierConjectureB =
      (∀ ν : ℕ → ℕ, ∃ C : ℕ, ∀ x ∈ FixedDigitFamily 10 ν, padicValNat 2 x ≤ C) := by
  rfl

/-- Resolution of Conjecture B as an immediate consequence of Corollary `cor:brier-conjecture`. -/
theorem brierConjectureB_holds : BrierConjectureB := by
  rw [brierConjectureB_def]
  intro ν
  refine ⟨⌊(decimalInitialValBound ν : ℝ) * (Real.logb 2 10) ^ (exceptionalCount 10 ν) +
    (((Real.logb 2 10) ^ (exceptionalCount 10 ν) - 1) / (Real.logb 2 10 - 1)) *
      Real.logb 2 (coeffSumBound 10 ν : ℝ)⌋₊, ?_⟩
  intro x hx
  exact brier_conjecture_bound hx

end Papers.arxiv_2608_27802
