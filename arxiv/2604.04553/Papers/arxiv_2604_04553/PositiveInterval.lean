module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Yang, Jinxia Liang, Yaping Mao,
   Chenxu Yang, and Ayun Zhang, "On the minimum number of monochromatic solutions to the strict
   Schur inequality in 2-colored integer intervals with negative left endpoint",
   arXiv:2604.04553 (v1), https://arxiv.org/abs/2604.04553. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2604_04553.Defs

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Positive-Interval Counts and Kosek–Robertson–Sabo–Schaal Theorems

Exact solution counts for the strict Schur inequality system $x_1 \le x_2 \le x_3$ and
$x_1 + x_2 < x_3$ on positive integer intervals $[a, b]$, together with unconditional proofs in
standard Lean axioms of the Kosek–Robertson–Sabo–Schaal two-block extremal lower bound, the
exact two-block minimization formula on $[k + 1, k + n]$ for $k \ge 0$, and the cubic asymptotic
formula $M_k(n) = C n^3 (1 + o_k(1))$ with $C = \frac{1}{12(1 + 2\sqrt{2})^2}$, following
Gang Yang, Jinxia Liang, Yaping Mao, Chenxu Yang, and Ayun Zhang (`arXiv:2604.04553v1`).

## Main declarations

- **Exact positive-interval counts**: `Int.strictSchurCount_eq_sum`,
  `Int.strictSchurCount_eq_zero_of_sub_two_mul_nonpos`,
  `Int.six_mul_strictSchurCount_eq_of_sub_two_mul_even`,
  `Int.strictSchurCount_eq_of_sub_two_mul_even`,
  `Int.six_mul_strictSchurCount_eq_of_sub_two_mul_odd`,
  `Int.strictSchurCount_eq_of_sub_two_mul_odd`, `Int.strictSchurCount_closedForm`.
- **Endpoint peeling and Kosek–Robertson–Sabo–Schaal two-block minimization**:
  `Int.strictSchurCount_add_setStrictSchurCount_erase_le_left`,
  `Int.strictSchurCount_add_setStrictSchurCount_erase_le_right`,
  `Int.setStrictSchurCount_add_ge_of_partition_Icc`,
  `Int.kosek_robertson_sabo_schaal_lower_bound`,
  `Int.monoStrictSchurCount_twoBlockColoring`,
  `Int.strictSchurMultiplicity_nonneg_eq_min`.
- **Cubic approximation and nonnegative-shift asymptotics**:
  `Int.strictSchurCount_sub_cubic_abs_le`,
  `Int.twoBlock_strictSchurCount_sub_cubic_abs_le`,
  `Int.exists_bound_twoBlock_sub_cubic`, `Int.exists_bound_pos_twoBlock_sub_cubic`,
  `Int.exists_bound_min_twoBlock_sub_cubic`, `Int.exists_bound_min_pos_twoBlock_sub_cubic`,
  `Int.exists_strictSchurMultiplicity_sub_cubic_bound`,
  `Int.strictSchurMultiplicity_sub_cubic_isBigO_nonneg`,
  `Int.strictSchurMultiplicity_sub_cubic_isLittleO_nonneg`,
  `Int.strictSchurMultiplicity_asymptotic_nonneg`,
  `Int.tendsto_strictSchurMultiplicity_div_cubic_nonneg`.

## Source correspondence

- Section 2:
  `Int.strictSchurCount_eq_sum`, `Int.strictSchurCount_eq_zero_of_sub_two_mul_nonpos`,
  `Int.six_mul_strictSchurCount_eq_of_sub_two_mul_even`,
  `Int.strictSchurCount_eq_of_sub_two_mul_even`,
  `Int.six_mul_strictSchurCount_eq_of_sub_two_mul_odd`,
  `Int.strictSchurCount_eq_of_sub_two_mul_odd`, `Int.strictSchurCount_closedForm`.
- Section 1 (`\label{thm1:kosek}`, Equation `(1.1)`):
  `Int.kosek_robertson_sabo_schaal_lower_bound`, `Int.monoStrictSchurCount_twoBlockColoring`,
  `Int.strictSchurMultiplicity_nonneg_eq_min`.
- Section 1 and Section 5:
  `Int.exists_bound_min_twoBlock_sub_cubic`, `Int.exists_bound_min_pos_twoBlock_sub_cubic`,
  `Int.strictSchurMultiplicity_sub_cubic_isBigO_nonneg`,
  `Int.strictSchurMultiplicity_sub_cubic_isLittleO_nonneg`,
  `Int.strictSchurMultiplicity_asymptotic_nonneg`,
  `Int.tendsto_strictSchurMultiplicity_div_cubic_nonneg`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_04553.Int

@[expose] public section

/-! ### 1. Exact count on positive intervals -/

private lemma two_mul_choose_two (r : ℤ) : 2 * Ring.choose r 2 = r * (r - 1) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose r 2
  rw [show (2 : ℕ).factorial = 2 by decide, nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [← h, show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right, descPochhammer_one]
  simp [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X]

private lemma sum_range_add_one_eq_choose (m : ℕ) :
    (∑ k ∈ Finset.range m, ((k : ℤ) + 1)) = Ring.choose ((m : ℤ) + 1) 2 := by
  have h2 : 2 * (∑ k ∈ Finset.range m, ((k : ℤ) + 1)) = ((m : ℤ) + 1) * (m : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hEq : 2 * (∑ k ∈ Finset.range m, ((k : ℤ) + 1)) = 2 * Ring.choose ((m : ℤ) + 1) 2 := by
    rw [h2, two_mul_choose_two]
    ring
  omega

private lemma le_floor_sub_one_div_two_iff {i b : ℤ} :
    i ≤ ⌊((b : ℚ) - 1) / 2⌋ ↔ 2 * i ≤ b - 1 := by
  rw [Int.le_floor]
  constructor <;> intro h
  · have hq : 2 * (i : ℚ) ≤ (b : ℚ) - 1 := by linarith
    exact_mod_cast hq
  · have hq : 2 * (i : ℚ) ≤ (b : ℚ) - 1 := by exact_mod_cast h
    linarith

private lemma fiber_card_strictSchurTriples {a b i : ℤ} (ha : 1 ≤ a) (hai : a ≤ i)
    (hi : 2 * i ≤ b - 1) :
    (((strictSchurTriples a b).filter fun t ↦ t.1 = i).card : ℤ) =
      Ring.choose (b - 2 * i + 1) 2 := by
  let S := (Finset.Icc i (b - i - 1)).sigma fun j ↦ Finset.Icc (i + j + 1) b
  have hcard_eq : ((strictSchurTriples a b).filter fun t ↦ t.1 = i).card = S.card := by
    refine Finset.card_bij (fun t _ ↦ ⟨t.2.1, t.2.2⟩) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, mem_strictSchurTriples] at ht
      obtain ⟨⟨_, h12, h23, h3b, hsum⟩, rfl⟩ := ht
      simp only [S, Finset.mem_sigma, Finset.mem_Icc]
      omega
    · intro s hs t ht hst
      simp only [Finset.mem_filter] at hs ht
      rcases s with ⟨s₁, s₂, s₃⟩
      rcases t with ⟨t₁, t₂, t₃⟩
      simp only [Sigma.mk.injEq] at hst
      rcases hst with ⟨rfl, hst'⟩
      have hs₃ : s₃ = t₃ := eq_of_heq hst'
      subst hs₃
      dsimp only at hs ht
      rw [hs.2, ht.2]
    · intro p hp
      rcases p with ⟨j, x₃⟩
      rcases Finset.mem_sigma.mp hp with ⟨hj, hx₃⟩
      dsimp only at hj hx₃
      rw [Finset.mem_Icc] at hj hx₃
      refine ⟨(i, j, x₃), Finset.mem_filter.mpr
        ⟨mem_strictSchurTriples.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩, rfl⟩ <;>
        · dsimp only
          omega
  rw [hcard_eq, Finset.card_sigma, Nat.cast_sum]
  have hsum_step :
      (∑ j ∈ Finset.Icc i (b - i - 1), ((Finset.Icc (i + j + 1) b).card : ℤ)) =
        ∑ j ∈ Finset.Icc i (b - i - 1), (b - i - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [Int.card_Icc_of_le (i + j + 1) b (by omega)]
    omega
  rw [hsum_step]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - 2 * i by omega)
  have hbij :
      (∑ j ∈ Finset.Icc i (b - i - 1), (b - i - j)) =
        ∑ k ∈ Finset.range m, ((k : ℤ) + 1) := by
    refine Finset.sum_bij (fun j _ ↦ (b - i - 1 - j).natAbs) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ hEq
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨b - i - 1 - (k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
  rw [hbij, sum_range_add_one_eq_choose, show b - 2 * i + 1 = (m : ℤ) + 1 by omega]

/-- For integers `1 ≤ a ≤ b`, the strict Schur count `S(a, b)` equals
`∑ i ∈ [a, ⌊(b - 1) / 2⌋], choose(b - 2i + 1, 2)`. -/
theorem strictSchurCount_eq_sum {a b : ℤ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (strictSchurCount a b : ℤ) =
      ∑ i ∈ Finset.Icc a ⌊((b : ℚ) - 1) / 2⌋, Ring.choose (b - 2 * i + 1) 2 := by
  classical
  rw [strictSchurCount_def]
  have hpart :
      strictSchurTriples a b =
        (Finset.Icc a b).biUnion fun i ↦ (strictSchurTriples a b).filter fun t ↦ t.1 = i := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_strictSchurTriples]
    constructor
    · intro ht
      exact ⟨t.1, ⟨ht.1, by omega⟩, ht, rfl⟩
    · rintro ⟨i, _, ht, _⟩
      exact ht
  have hdisj :
      Set.PairwiseDisjoint (Finset.Icc a b : Set ℤ)
        (fun i ↦ (strictSchurTriples a b).filter fun t ↦ t.1 = i) := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro t hti htj
    simp only [Finset.mem_filter] at hti htj
    exact hij (hti.2.symm.trans htj.2)
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hfloor_le_b : ⌊((b : ℚ) - 1) / 2⌋ ≤ b := by
    rw [Int.floor_le_iff]
    have hb1 : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast ha.trans hab
    linarith
  have hsub : Finset.Icc a ⌊((b : ℚ) - 1) / 2⌋ ⊆ Finset.Icc a b :=
    Finset.Icc_subset_Icc_right hfloor_le_b
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc, le_floor_sub_one_div_two_iff] at hi
    exact fiber_card_strictSchurTriples ha hi.1 hi.2
  · intro i hi hni
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_Icc, le_floor_sub_one_div_two_iff] at hni
    have hemp : ((strictSchurTriples a b).filter fun t ↦ t.1 = i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht hti
      rw [mem_strictSchurTriples] at ht
      omega
    simp [hemp]

/-- When `1 ≤ a ≤ b` and `b - 2a ≤ 0`, there are no strict Schur triples in `[a, b]`. -/
theorem strictSchurCount_eq_zero_of_sub_two_mul_nonpos {a b : ℤ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hd : b - 2 * a ≤ 0) :
    strictSchurCount a b = 0 := by
  have hsum := strictSchurCount_eq_sum ha hab
  have hlt : ⌊((b : ℚ) - 1) / 2⌋ < a := by
    rw [Int.floor_lt]
    have hdq : (b : ℚ) - 2 * (a : ℚ) ≤ 0 := by exact_mod_cast hd
    linarith
  rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty] at hsum
  exact Int.ofNat_eq_zero.mp hsum

private lemma six_mul_sum_choose_odd (m : ℕ) :
    6 * (∑ j ∈ Finset.range m, Ring.choose (2 * ((j : ℤ) + 1) + 1) 2) =
      (m : ℤ) * ((m : ℤ) + 1) * (4 * (m : ℤ) + 5) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hc6 : 6 * Ring.choose (2 * ((m : ℤ) + 1) + 1) 2 =
        3 * ((2 * ((m : ℤ) + 1) + 1) * (2 * ((m : ℤ) + 1))) := by
      calc 6 * Ring.choose (2 * ((m : ℤ) + 1) + 1) 2
          = 3 * (2 * Ring.choose (2 * ((m : ℤ) + 1) + 1) 2) := by ring
        _ = 3 * ((2 * ((m : ℤ) + 1) + 1) * (2 * ((m : ℤ) + 1))) := by
            rw [two_mul_choose_two]
            ring
    rw [hc6]
    push_cast
    ring

private lemma six_mul_sum_choose_even (m : ℕ) :
    6 * (∑ j ∈ Finset.range (m + 1), Ring.choose (2 * (j : ℤ) + 2) 2) =
      ((m : ℤ) + 1) * ((m : ℤ) + 2) * (4 * (m : ℤ) + 3) := by
  induction m with
  | zero =>
    have hc := two_mul_choose_two 2
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add]
    omega
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hc6 : 6 * Ring.choose (2 * ((m : ℤ) + 1) + 2) 2 =
        3 * ((2 * ((m : ℤ) + 1) + 2) * (2 * ((m : ℤ) + 1) + 1)) := by
      calc 6 * Ring.choose (2 * ((m : ℤ) + 1) + 2) 2
          = 3 * (2 * Ring.choose (2 * ((m : ℤ) + 1) + 2) 2) := by ring
        _ = 3 * ((2 * ((m : ℤ) + 1) + 2) * (2 * ((m : ℤ) + 1) + 1)) := by
            rw [two_mul_choose_two]
            ring
    push_cast at hc6 ⊢
    linarith [hc6]

/-- Integer closed form for `6 * S(a, b)` when `1 ≤ a ≤ b` and `b - 2a = 2u` with `1 ≤ u`. -/
theorem six_mul_strictSchurCount_eq_of_sub_two_mul_even {a b u : ℤ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hu : 1 ≤ u) (hd : b - 2 * a = 2 * u) :
    6 * (strictSchurCount a b : ℤ) = u * (u + 1) * (4 * u + 5) := by
  rw [strictSchurCount_eq_sum ha hab]
  have hfl : ⌊((b : ℚ) - 1) / 2⌋ = a + u - 1 := by
    rw [Int.floor_eq_iff]
    have hdq : (b : ℚ) = 2 * (a : ℚ) + 2 * (u : ℚ) := by
      have : b = 2 * a + 2 * u := by omega
      exact_mod_cast this
    push_cast
    constructor <;> linarith
  rw [hfl]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u by omega)
  have hbij :
      (∑ i ∈ Finset.Icc a (a + (m : ℤ) - 1), Ring.choose (b - 2 * i + 1) 2) =
        ∑ j ∈ Finset.range m, Ring.choose (2 * ((j : ℤ) + 1) + 1) 2 := by
    refine Finset.sum_bij (fun i _ ↦ (a + (m : ℤ) - 1 - i).natAbs) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ hEq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨a + (m : ℤ) - 1 - (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      congr 1
      omega
  rw [hbij, six_mul_sum_choose_odd]

/-- Rational closed form for `S(a, b)` when `1 ≤ a ≤ b` and `b - 2a = 2u` with `1 ≤ u`. -/
theorem strictSchurCount_eq_of_sub_two_mul_even {a b u : ℤ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hu : 1 ≤ u) (hd : b - 2 * a = 2 * u) :
    (strictSchurCount a b : ℚ) = (u : ℚ) * (u + 1) * (4 * u + 5) / 6 := by
  have h6 : (6 : ℚ) * (strictSchurCount a b : ℚ) = (u : ℚ) * (u + 1) * (4 * u + 5) := by
    exact_mod_cast six_mul_strictSchurCount_eq_of_sub_two_mul_even ha hab hu hd
  linarith

/-- Integer closed form for `6 * S(a, b)` when `1 ≤ a ≤ b` and `b - 2a = 2u + 1` with `0 ≤ u`. -/
theorem six_mul_strictSchurCount_eq_of_sub_two_mul_odd {a b u : ℤ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hu : 0 ≤ u) (hd : b - 2 * a = 2 * u + 1) :
    6 * (strictSchurCount a b : ℤ) = (u + 1) * (u + 2) * (4 * u + 3) := by
  rw [strictSchurCount_eq_sum ha hab]
  have hfl : ⌊((b : ℚ) - 1) / 2⌋ = a + u := by
    rw [Int.floor_eq_iff]
    have hdq : (b : ℚ) = 2 * (a : ℚ) + 2 * (u : ℚ) + 1 := by
      have : b = 2 * a + 2 * u + 1 := by omega
      exact_mod_cast this
    push_cast
    constructor <;> linarith
  rw [hfl]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hu
  have hbij :
      (∑ i ∈ Finset.Icc a (a + (m : ℤ)), Ring.choose (b - 2 * i + 1) 2) =
        ∑ j ∈ Finset.range (m + 1), Ring.choose (2 * (j : ℤ) + 2) 2 := by
    refine Finset.sum_bij (fun i _ ↦ (a + (m : ℤ) - i).natAbs) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ hEq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨a + (m : ℤ) - (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      congr 1
      omega
  rw [hbij, six_mul_sum_choose_even]

/-- Rational closed form for `S(a, b)` when `1 ≤ a ≤ b` and `b - 2a = 2u + 1` with `0 ≤ u`. -/
theorem strictSchurCount_eq_of_sub_two_mul_odd {a b u : ℤ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hu : 0 ≤ u) (hd : b - 2 * a = 2 * u + 1) :
    (strictSchurCount a b : ℚ) = ((u : ℚ) + 1) * (u + 2) * (4 * u + 3) / 6 := by
  have h6 : (6 : ℚ) * (strictSchurCount a b : ℚ) = ((u : ℚ) + 1) * (u + 2) * (4 * u + 3) := by
    exact_mod_cast six_mul_strictSchurCount_eq_of_sub_two_mul_odd ha hab hu hd
  linarith

/-- Unified three-branch closed form for `(strictSchurCount a b : ℚ)` on a positive integer
interval `1 ≤ a ≤ b`. -/
theorem strictSchurCount_closedForm {a b : ℤ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (strictSchurCount a b : ℚ) =
      if b - 2 * a ≤ 0 then 0
      else if Even (b - 2 * a) then
        let u : ℤ := (b - 2 * a) / 2
        (u : ℚ) * (u + 1) * (4 * u + 5) / 6
      else
        let u : ℤ := (b - 2 * a) / 2
        ((u : ℚ) + 1) * (u + 2) * (4 * u + 3) / 6 := by
  split_ifs with hd heven
  · rw [strictSchurCount_eq_zero_of_sub_two_mul_nonpos ha hab hd, Nat.cast_zero]
  · obtain ⟨u, hu_eq⟩ := heven
    have hu_div : (b - 2 * a) / 2 = u := by omega
    rw [hu_div]
    exact strictSchurCount_eq_of_sub_two_mul_even ha hab (by omega) (by omega)
  · have hodd : (b - 2 * a) % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one (b - 2 * a) with h0 | h1
      · exact False.elim (heven (Int.even_iff.mpr h0))
      · exact h1
    set u : ℤ := (b - 2 * a) / 2
    exact strictSchurCount_eq_of_sub_two_mul_odd ha hab (by omega) (by omega)

/-! ### 2. Endpoint peeling and Kosek–Robertson–Sabo–Schaal lower bound -/

private lemma strictMono_fin_sub_ge {m : ℕ} {f : Fin m → ℤ} (hf : StrictMono f)
    {i j : Fin m} (hij : i ≤ j) :
    (j.1 : ℤ) - (i.1 : ℤ) ≤ f j - f i := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  have haux : ∀ d : ℕ, (hd' : i.1 + d < m) →
      (d : ℤ) ≤ f ⟨i.1 + d, hd'⟩ - f i := by
    intro d
    induction d with
    | zero =>
      intro hd'
      have hfin : (⟨i.1 + 0, hd'⟩ : Fin m) = i := Fin.ext (by simp)
      rw [hfin]
      simp
    | succ d ih =>
      intro hd'
      have hd0 : i.1 + d < m := by omega
      have hlt : f ⟨i.1 + d, hd0⟩ < f ⟨i.1 + (d + 1), hd'⟩ :=
        hf (show (⟨i.1 + d, hd0⟩ : Fin m) < ⟨i.1 + (d + 1), hd'⟩ by simp [Fin.lt_def])
      have hprev := ih hd0
      omega
  have hj : j = ⟨i.1 + d, hd ▸ j.2⟩ := Fin.ext hd
  have hstep := haux d (hd ▸ j.2)
  rw [← hj] at hstep
  omega

/-- Left-endpoint peeling inequality: if `X : Finset ℤ` has size `r` and minimum element `k + 1`,
then removing `k + 1` from `X` destroys at least as many strict Schur triples as shrinking
`[k + 1, k + r]` to `[k + 2, k + r]`. -/
theorem strictSchurCount_add_setStrictSchurCount_erase_le_left {k r : ℤ} {X : Finset ℤ}
    (hcard : (X.card : ℤ) = r) (hmem : k + 1 ∈ X) (hmin : ∀ x ∈ X, k + 1 ≤ x) :
    strictSchurCount (k + 1) (k + r) + setStrictSchurCount (X.erase (k + 1)) ≤
      strictSchurCount (k + 2) (k + r) + setStrictSchurCount X := by
  classical
  have hsub₁ : strictSchurTriples (k + 2) (k + r) ⊆ strictSchurTriples (k + 1) (k + r) := by
    rw [strictSchurTriples_def, strictSchurTriples_def]
    exact setStrictSchurTriples_mono (Finset.Icc_subset_Icc_left (by omega))
  have hsub₂ : setStrictSchurTriples (X.erase (k + 1)) ⊆ setStrictSchurTriples X :=
    setStrictSchurTriples_mono (Finset.erase_subset _ _)
  have hc₁ := Finset.card_sdiff_add_card_eq_card hsub₁
  have hc₂ := Finset.card_sdiff_add_card_eq_card hsub₂
  rw [← strictSchurCount_def, ← strictSchurCount_def] at hc₁
  rw [← setStrictSchurCount_def, ← setStrictSchurCount_def] at hc₂
  suffices hsdiff :
      (strictSchurTriples (k + 1) (k + r) \ strictSchurTriples (k + 2) (k + r)).card ≤
        (setStrictSchurTriples X \ setStrictSchurTriples (X.erase (k + 1))).card by
    omega
  let e : Fin X.card ↪o ℤ := X.orderEmbOfFin rfl
  let P : Finset (Fin X.card × Fin X.card) :=
    Finset.univ.filter fun p ↦
      p.1 ≤ p.2 ∧ (k + 1) + (k + 1 + (p.1.1 : ℤ)) < k + 1 + (p.2.1 : ℤ)
  have hP_eq :
      P.card = (strictSchurTriples (k + 1) (k + r) \ strictSchurTriples (k + 2) (k + r)).card := by
    refine Finset.card_bij (fun p _ ↦ (k + 1, k + 1 + (p.1.1 : ℤ), k + 1 + (p.2.1 : ℤ))) ?_ ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hp
      have hp2 : (p.2.1 : ℤ) < r := by
        have := p.2.2
        omega
      simp only [Finset.mem_sdiff, mem_strictSchurTriples]
      omega
    · intro p₁ _ p₂ _ hEq
      simp only [Prod.mk.injEq] at hEq
      ext <;> omega
    · intro t ht
      simp only [Finset.mem_sdiff, mem_strictSchurTriples] at ht
      have ht1 : t.1 = k + 1 := by omega
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t.2.1 - (k + 1) by omega)
      obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t.2.2 - (k + 1) by omega)
      have hj_lt : j < X.card := by omega
      have hl_lt : l < X.card := by omega
      refine ⟨(⟨j, hj_lt⟩, ⟨l, hl_lt⟩), ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      · rcases t with ⟨t₁, t₂, t₃⟩
        dsimp only at ht1 hj hl
        simp only [Prod.mk.injEq]
        omega
  rw [← hP_eq]
  refine Finset.card_le_card_of_injOn (fun p ↦ (k + 1, e p.1, e p.2)) ?_ ?_
  · intro p hp
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hdiff : (p.2.1 : ℤ) - (p.1.1 : ℤ) ≤ e p.2 - e p.1 :=
      strictMono_fin_sub_ge e.strictMono hp.1
    have he_p1 : k + 1 ≤ e p.1 := hmin (e p.1) (Finset.orderEmbOfFin_mem X rfl p.1)
    have he_p12 : e p.1 ≤ e p.2 := e.monotone hp.1
    simp only [Finset.mem_coe, Finset.mem_sdiff, mem_setStrictSchurTriples, Finset.mem_erase,
      ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true]
    refine ⟨hmem, Finset.orderEmbOfFin_mem X rfl p.1, Finset.orderEmbOfFin_mem X rfl p.2,
      he_p1, he_p12, ?_⟩
    omega
  · intro p₁ _ p₂ _ hEq
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hEq
    exact Prod.ext hEq.2.1 hEq.2.2

/-- Right-endpoint peeling inequality: if `m < n` and `Y ⊆ [k + 1, k + n]` has size `n - m` and
contains `k + n`, then removing `k + n` from `Y` destroys at least as many strict Schur triples as
shrinking `[k + m + 1, k + n]` to `[k + m + 1, k + n - 1]`. -/
theorem strictSchurCount_add_setStrictSchurCount_erase_le_right {k m n : ℤ} {Y : Finset ℤ}
    (hmn : m < n) (hYsub : Y ⊆ Finset.Icc (k + 1) (k + n))
    (hcard : (Y.card : ℤ) = n - m) (hmem : k + n ∈ Y) :
    strictSchurCount (k + m + 1) (k + n) + setStrictSchurCount (Y.erase (k + n)) ≤
      strictSchurCount (k + m + 1) (k + n - 1) + setStrictSchurCount Y := by
  classical
  have hsub₁ : strictSchurTriples (k + m + 1) (k + n - 1) ⊆
      strictSchurTriples (k + m + 1) (k + n) := by
    rw [strictSchurTriples_def, strictSchurTriples_def]
    exact setStrictSchurTriples_mono (Finset.Icc_subset_Icc_right (by omega))
  have hsub₂ : setStrictSchurTriples (Y.erase (k + n)) ⊆ setStrictSchurTriples Y :=
    setStrictSchurTriples_mono (Finset.erase_subset _ _)
  have hc₁ := Finset.card_sdiff_add_card_eq_card hsub₁
  have hc₂ := Finset.card_sdiff_add_card_eq_card hsub₂
  rw [← strictSchurCount_def, ← strictSchurCount_def] at hc₁
  rw [← setStrictSchurCount_def, ← setStrictSchurCount_def] at hc₂
  suffices hsdiff :
      (strictSchurTriples (k + m + 1) (k + n) \
          strictSchurTriples (k + m + 1) (k + n - 1)).card ≤
        (setStrictSchurTriples Y \ setStrictSchurTriples (Y.erase (k + n))).card by
    omega
  have hpos : 0 < Y.card := by omega
  let e : Fin Y.card ↪o ℤ := Y.orderEmbOfFin rfl
  let last : Fin Y.card := ⟨Y.card - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  have helast : e last = k + n := by
    change Y.orderEmbOfFin rfl ⟨Y.card - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ = k + n
    rw [Finset.orderEmbOfFin_last rfl hpos]
    refine le_antisymm ?_ (Finset.le_max' Y (k + n) hmem)
    exact Finset.max'_le Y ⟨k + n, hmem⟩ (k + n) fun y hy ↦ (Finset.mem_Icc.mp (hYsub hy)).2
  have he_ub : ∀ i : Fin Y.card, e i ≤ k + m + 1 + (i.1 : ℤ) := by
    intro i
    have hle : i ≤ last := Fin.le_def.mpr (by dsimp [last]; have := i.2; omega)
    have hdiff := strictMono_fin_sub_ge e.strictMono hle
    have hlast_val : (last.1 : ℤ) = n - m - 1 := by
      dsimp [last]
      omega
    rw [helast, hlast_val] at hdiff
    omega
  let Q : Finset (Fin Y.card × Fin Y.card) :=
    Finset.univ.filter fun p ↦
      p.1 ≤ p.2 ∧ (k + m + 1 + (p.1.1 : ℤ)) + (k + m + 1 + (p.2.1 : ℤ)) < k + n
  have hQ_eq :
      Q.card = (strictSchurTriples (k + m + 1) (k + n) \
        strictSchurTriples (k + m + 1) (k + n - 1)).card := by
    refine Finset.card_bij
      (fun p _ ↦ (k + m + 1 + (p.1.1 : ℤ), k + m + 1 + (p.2.1 : ℤ), k + n)) ?_ ?_ ?_
    · intro p hp
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hp
      have hp2 : (p.2.1 : ℤ) < n - m := by
        have := p.2.2
        omega
      simp only [Finset.mem_sdiff, mem_strictSchurTriples]
      omega
    · intro p₁ _ p₂ _ hEq
      simp only [Prod.mk.injEq] at hEq
      ext <;> omega
    · intro t ht
      simp only [Finset.mem_sdiff, mem_strictSchurTriples] at ht
      have ht3 : t.2.2 = k + n := by omega
      obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t.1 - (k + m + 1) by omega)
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t.2.1 - (k + m + 1) by omega)
      have hi_lt : i < Y.card := by omega
      have hj_lt : j < Y.card := by omega
      refine ⟨(⟨i, hi_lt⟩, ⟨j, hj_lt⟩), ?_, ?_⟩
      · simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      · rcases t with ⟨t₁, t₂, t₃⟩
        dsimp only at ht3 hi hj
        simp only [Prod.mk.injEq]
        omega
  rw [← hQ_eq]
  refine Finset.card_le_card_of_injOn (fun p ↦ (e p.1, e p.2, k + n)) ?_ ?_
  · intro p hp
    simp only [Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hb1 := he_ub p.1
    have hb2 := he_ub p.2
    have he12 : e p.1 ≤ e p.2 := e.monotone hp.1
    have he2n : e p.2 ≤ k + n := by
      rw [← helast]
      exact e.monotone (Fin.le_def.mpr (by dsimp [last]; have := p.2.2; omega))
    simp only [Finset.mem_coe, Finset.mem_sdiff, mem_setStrictSchurTriples, Finset.mem_erase,
      ne_eq, not_true_eq_false, false_and, and_false, not_false_eq_true, and_true]
    refine ⟨Finset.orderEmbOfFin_mem Y rfl p.1, Finset.orderEmbOfFin_mem Y rfl p.2, hmem,
      he12, he2n, ?_⟩
    omega
  · intro p₁ _ p₂ _ hEq
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hEq
    exact Prod.ext hEq.1 hEq.2.1

private lemma two_mul_left_step_strictSchurCount {a b : ℤ} (ha : 1 ≤ a) :
    2 * ((strictSchurCount a b : ℤ) - (strictSchurCount (a + 1) b : ℤ)) =
      max 0 (b - 2 * a) * (max 0 (b - 2 * a) + 1) := by
  by_cases hd : b - 2 * a ≤ 0
  · have hmax : max 0 (b - 2 * a) = 0 := max_eq_left hd
    have hs1 : strictSchurCount a b = 0 := by
      by_cases hab : a ≤ b
      · exact strictSchurCount_eq_zero_of_sub_two_mul_nonpos ha hab hd
      · exact strictSchurCount_of_gt (by omega)
    have hs2 : strictSchurCount (a + 1) b = 0 := by
      by_cases hab1 : a + 1 ≤ b
      · exact strictSchurCount_eq_zero_of_sub_two_mul_nonpos (by omega) hab1 (by omega)
      · exact strictSchurCount_of_gt (by omega)
    simp [hmax, hs1, hs2]
  · have hmax : max 0 (b - 2 * a) = b - 2 * a := max_eq_right (by omega)
    have hab1 : a + 1 ≤ b := by omega
    rw [strictSchurCount_eq_sum ha (by omega), strictSchurCount_eq_sum (by omega) hab1]
    have ha_fl : a ≤ ⌊((b : ℚ) - 1) / 2⌋ := by
      rw [le_floor_sub_one_div_two_iff]
      omega
    have hins :
        Finset.Icc a ⌊((b : ℚ) - 1) / 2⌋ =
          insert a (Finset.Icc (a + 1) ⌊((b : ℚ) - 1) / 2⌋) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotin : a ∉ Finset.Icc (a + 1) ⌊((b : ℚ) - 1) / 2⌋ := by
      simp
    rw [hins, Finset.sum_insert hnotin, add_sub_cancel_right, two_mul_choose_two, hmax]
    ring

private lemma four_mul_right_step_strictSchurCount_le {a b : ℤ} (ha : 1 ≤ a) :
    4 * ((strictSchurCount a b : ℤ) - (strictSchurCount a (b - 1) : ℤ)) ≤
      if b - 2 * a ≤ 0 then 0 else (b - 2 * a + 1) ^ 2 := by
  split_ifs with hd
  · have hs1 : strictSchurCount a b = 0 := by
      by_cases hab : a ≤ b
      · exact strictSchurCount_eq_zero_of_sub_two_mul_nonpos ha hab hd
      · exact strictSchurCount_of_gt (by omega)
    have hs2 : strictSchurCount a (b - 1) = 0 := by
      by_cases hab1 : a ≤ b - 1
      · exact strictSchurCount_eq_zero_of_sub_two_mul_nonpos ha hab1 (by omega)
      · exact strictSchurCount_of_gt (by omega)
    simp [hs1, hs2]
  · rcases Int.even_or_odd (b - 2 * a) with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hu1 : 1 ≤ u := by omega
      have hs1 := six_mul_strictSchurCount_eq_of_sub_two_mul_even ha (by omega) hu1
        (show b - 2 * a = 2 * u by omega)
      have hs2 := six_mul_strictSchurCount_eq_of_sub_two_mul_odd ha (by omega)
        (show 0 ≤ u - 1 by omega) (show b - 1 - 2 * a = 2 * (u - 1) + 1 by omega)
      have hdiff : (strictSchurCount a b : ℤ) - (strictSchurCount a (b - 1) : ℤ) = u * (u + 1) := by
        have h6 : 6 * ((strictSchurCount a b : ℤ) - (strictSchurCount a (b - 1) : ℤ)) =
            6 * (u * (u + 1)) := by
          calc 6 * ((strictSchurCount a b : ℤ) - (strictSchurCount a (b - 1) : ℤ))
              = 6 * (strictSchurCount a b : ℤ) - 6 * (strictSchurCount a (b - 1) : ℤ) := by ring
            _ = u * (u + 1) * (4 * u + 5) - (u - 1 + 1) * (u - 1 + 2) * (4 * (u - 1) + 3) := by
                rw [hs1, hs2]
            _ = 6 * (u * (u + 1)) := by ring
        omega
      rw [hdiff, show b - 2 * a + 1 = 2 * u + 1 by omega]
      nlinarith
    · have hu0 : 0 ≤ u := by omega
      have hs1 := six_mul_strictSchurCount_eq_of_sub_two_mul_odd ha (by omega) hu0 hu
      have hs2 : 6 * (strictSchurCount a (b - 1) : ℤ) = u * (u + 1) * (4 * u + 5) := by
        by_cases hu_zero : u = 0
        · subst hu_zero
          have hz : strictSchurCount a (b - 1) = 0 :=
            strictSchurCount_eq_zero_of_sub_two_mul_nonpos ha (by omega) (by omega)
          simp [hz]
        · exact six_mul_strictSchurCount_eq_of_sub_two_mul_even ha (by omega) (by omega)
            (show b - 1 - 2 * a = 2 * u by omega)
      have hdiff : (strictSchurCount a b : ℤ) - (strictSchurCount a (b - 1) : ℤ) = (u + 1) ^ 2 := by
        have h6 : 6 * ((strictSchurCount a b : ℤ) - (strictSchurCount a (b - 1) : ℤ)) =
            6 * (u + 1) ^ 2 := by
          calc 6 * ((strictSchurCount a b : ℤ) - (strictSchurCount a (b - 1) : ℤ))
              = 6 * (strictSchurCount a b : ℤ) - 6 * (strictSchurCount a (b - 1) : ℤ) := by ring
            _ = (u + 1) * (u + 2) * (4 * u + 3) - u * (u + 1) * (4 * u + 5) := by rw [hs1, hs2]
            _ = 6 * (u + 1) ^ 2 := by ring
        omega
      rw [hdiff, show b - 2 * a + 1 = 2 * u + 2 by omega]
      nlinarith

private lemma double_peel_step_ineq {k m n : ℤ} (hk : 0 ≤ k) (hm : 1 ≤ m) (hmn : 2 * m ≤ n) :
    ((strictSchurCount (k + 1) (k + m) : ℤ) - (strictSchurCount (k + 2) (k + m) : ℤ)) +
        ((strictSchurCount (k + m + 1) (k + n) : ℤ) -
          (strictSchurCount (k + m + 1) (k + n - 1) : ℤ)) ≤
      (strictSchurCount (k + 1) (k + n - m) : ℤ) -
        (strictSchurCount (k + 2) (k + n - m) : ℤ) := by
  have hL := two_mul_left_step_strictSchurCount (a := k + 1) (b := k + n - m) (by omega)
  have hR1 := two_mul_left_step_strictSchurCount (a := k + 1) (b := k + m) (by omega)
  rw [show k + 1 + 1 = k + 2 by ring] at hL hR1
  have hR2 := four_mul_right_step_strictSchurCount_le (a := k + m + 1) (b := k + n) (by omega)
  set d₁ : ℤ := max 0 (k + n - m - 2 * (k + 1))
  set d₂ : ℤ := max 0 (k + m - 2 * (k + 1))
  suffices h4 :
      2 * (d₂ * (d₂ + 1)) +
        (if k + n - 2 * (k + m + 1) ≤ 0 then 0 else (k + n - 2 * (k + m + 1) + 1) ^ 2) ≤
      2 * (d₁ * (d₁ + 1)) by
    omega
  split_ifs with hy
  · have hd2_nonneg : 0 ≤ d₂ := le_max_left _ _
    have hd2_le_d1 : d₂ ≤ d₁ := max_le_max le_rfl (by omega)
    nlinarith
  · set y : ℤ := k + n - 2 * (k + m + 1)
    have hy1 : 1 ≤ y := by omega
    by_cases hx : k + m - 2 * (k + 1) ≤ 0
    · have hd2_zero : d₂ = 0 := max_eq_left hx
      have hd1_ge : y + 1 ≤ d₁ := le_trans (by omega) (le_max_right 0 (k + n - m - 2 * (k + 1)))
      rw [hd2_zero]
      nlinarith
    · set x : ℤ := k + m - 2 * (k + 1)
      have hx1 : 1 ≤ x := by omega
      have hd2_eq : d₂ = x := max_eq_right (by omega)
      have hd1_ge : x + y + 2 ≤ d₁ :=
        le_trans (by omega) (le_max_right 0 (k + n - m - 2 * (k + 1)))
      rw [hd2_eq]
      nlinarith

private lemma erase_left_union_eq_Icc {a b : ℤ} {X Y : Finset ℤ}
    (hXYu : X ∪ Y = Finset.Icc a b) (hanotY : a ∉ Y) :
    X.erase a ∪ Y = Finset.Icc (a + 1) b := by
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Icc]
  have hx_iff : x ∈ X ∨ x ∈ Y ↔ a ≤ x ∧ x ≤ b := by
    rw [← Finset.mem_union, hXYu, Finset.mem_Icc]
  constructor
  · rintro (⟨hne, hxX⟩ | hxY)
    · have := hx_iff.mp (Or.inl hxX)
      omega
    · have hne : x ≠ a := fun hEq ↦ hanotY (hEq ▸ hxY)
      have := hx_iff.mp (Or.inr hxY)
      omega
  · intro hx
    rcases hx_iff.mpr ⟨by omega, hx.2⟩ with hxX | hxY
    · exact Or.inl ⟨by omega, hxX⟩
    · exact Or.inr hxY

private lemma union_erase_right_eq_Icc {a b : ℤ} {X Y : Finset ℤ}
    (hXYu : X ∪ Y = Finset.Icc a b) (hbnotX : b ∉ X) :
    X ∪ Y.erase b = Finset.Icc a (b - 1) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Icc]
  have hx_iff : x ∈ X ∨ x ∈ Y ↔ a ≤ x ∧ x ≤ b := by
    rw [← Finset.mem_union, hXYu, Finset.mem_Icc]
  constructor
  · rintro (hxX | ⟨hne, hxY⟩)
    · have hne : x ≠ b := fun hEq ↦ hbnotX (hEq ▸ hxX)
      have := hx_iff.mp (Or.inl hxX)
      omega
    · have := hx_iff.mp (Or.inr hxY)
      omega
  · intro hx
    rcases hx_iff.mpr ⟨hx.1, by omega⟩ with hxX | hxY
    · exact Or.inl hxX
    · exact Or.inr ⟨by omega, hxY⟩

private lemma erase_right_union_erase_left_eq_Icc {a b : ℤ} {X Y : Finset ℤ}
    (hXYu : X ∪ Y = Finset.Icc a b) (hanotX : a ∉ X) (hbnotY : b ∉ Y) :
    X.erase b ∪ Y.erase a = Finset.Icc (a + 1) (b - 1) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Icc]
  have hx_iff : x ∈ X ∨ x ∈ Y ↔ a ≤ x ∧ x ≤ b := by
    rw [← Finset.mem_union, hXYu, Finset.mem_Icc]
  constructor
  · rintro (⟨hne_b, hxX⟩ | ⟨hne_a, hxY⟩)
    · have hne_a : x ≠ a := fun hEq ↦ hanotX (hEq ▸ hxX)
      have := hx_iff.mp (Or.inl hxX)
      omega
    · have hne_b : x ≠ b := fun hEq ↦ hbnotY (hEq ▸ hxY)
      have := hx_iff.mp (Or.inr hxY)
      omega
  · intro hx
    rcases hx_iff.mpr ⟨by omega, by omega⟩ with hxX | hxY
    · exact Or.inl ⟨by omega, hxX⟩
    · exact Or.inr ⟨by omega, hxY⟩

private lemma setStrictSchurCount_add_ge_of_partition_nat :
    ∀ n₀ : ℕ, 1 ≤ n₀ → ∀ {k q : ℤ}, 0 ≤ k → 0 ≤ q → 2 * q ≤ (n₀ : ℤ) →
      ∀ {A B : Finset ℤ}, Disjoint A B → A ∪ B = Finset.Icc (k + 1) (k + (n₀ : ℤ)) →
        (A.card : ℤ) = q →
        strictSchurCount (k + 1) (k + q) + strictSchurCount (k + q + 1) (k + (n₀ : ℤ)) ≤
          setStrictSchurCount A + setStrictSchurCount B := by
  classical
  intro n₀
  induction n₀ using Nat.strong_induction_on with
  | ind n₀ ih =>
    intro hn₀ k q hk hq h2q A B hAB hunion hAcard
    have hzero_q :
        q = 0 →
          strictSchurCount (k + 1) (k + q) + strictSchurCount (k + q + 1) (k + (n₀ : ℤ)) ≤
            setStrictSchurCount A + setStrictSchurCount B := by
      rintro rfl
      have hA_empty : A = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hA_empty
      rw [Finset.empty_union] at hunion
      subst hunion
      rw [add_zero, strictSchurCount_of_gt (by omega), zero_add, setStrictSchurCount_empty,
        zero_add, setStrictSchurCount_Icc]
    rcases (show n₀ = 1 ∨ n₀ = 2 ∨ 3 ≤ n₀ by omega) with rfl | rfl | hn3
    · exact hzero_q (by omega)
    · by_cases hq0 : q = 0
      · exact hzero_q hq0
      · have hq_eq : q = 1 := by omega
        subst hq_eq
        have hs1 : strictSchurCount (k + 1) (k + 1) = 0 :=
          strictSchurCount_eq_zero_of_sub_two_mul_nonpos (by omega) le_rfl (by omega)
        have hs2 : strictSchurCount (k + 1 + 1) (k + ((2 : ℕ) : ℤ)) = 0 :=
          strictSchurCount_eq_zero_of_sub_two_mul_nonpos (by omega) (by omega) (by omega)
        rw [hs1, hs2]
        omega
    · by_cases hq0 : q = 0
      · exact hzero_q hq0
      · have hq1 : 1 ≤ q := by omega
        have hBcard : (B.card : ℤ) = (n₀ : ℤ) - q := by
          have hc := Finset.card_union_of_disjoint hAB
          rw [hunion] at hc
          have hIcc : ((Finset.Icc (k + 1) (k + (n₀ : ℤ))).card : ℤ) = (n₀ : ℤ) := by
            rw [Int.card_Icc_of_le (k + 1) (k + (n₀ : ℤ)) (by omega)]
            omega
          omega
        have h_left_case :
            ∀ {X Y : Finset ℤ}, Disjoint X Y → X ∪ Y = Finset.Icc (k + 1) (k + (n₀ : ℤ)) →
              (X.card : ℤ) = q → k + 1 ∈ X →
              strictSchurCount (k + 1) (k + q) + strictSchurCount (k + q + 1) (k + (n₀ : ℤ)) ≤
                setStrictSchurCount X + setStrictSchurCount Y := by
          intro X Y hXY hXYu hXcard hk1X
          have hk1notY : k + 1 ∉ Y := Finset.disjoint_left.mp hXY hk1X
          have hdisj' : Disjoint (X.erase (k + 1)) Y :=
            hXY.mono_left (Finset.erase_subset _ _)
          have hunion' :
              X.erase (k + 1) ∪ Y =
                Finset.Icc ((k + 1) + 1) ((k + 1) + ((n₀ - 1 : ℕ) : ℤ)) := by
            rw [erase_left_union_eq_Icc hXYu hk1notY,
              show (k + 1) + ((n₀ - 1 : ℕ) : ℤ) = k + (n₀ : ℤ) by omega]
          have hXerase : ((X.erase (k + 1)).card : ℤ) = q - 1 := by
            rw [Finset.card_erase_of_mem hk1X]
            omega
          have hih := ih (n₀ - 1) (by omega) (by omega) (k := k + 1) (q := q - 1) (by omega)
            (by omega) (by omega) hdisj' hunion' hXerase
          have hXmin : ∀ x ∈ X, k + 1 ≤ x := by
            intro x hx
            have hxIcc : x ∈ Finset.Icc (k + 1) (k + (n₀ : ℤ)) := by
              rw [← hXYu]
              exact Finset.mem_union_left Y hx
            exact (Finset.mem_Icc.mp hxIcc).1
          have hpeel := strictSchurCount_add_setStrictSchurCount_erase_le_left hXcard hk1X hXmin
          rw [show (k + 1) + 1 = k + 2 by omega,
            show (k + 1) + (q - 1) = k + q by omega,
            show (k + 1) + ((n₀ - 1 : ℕ) : ℤ) = k + (n₀ : ℤ) by omega] at hih
          omega
        by_cases hk1A : k + 1 ∈ A
        · exact h_left_case hAB hunion hAcard hk1A
        · have hk1_mem : k + 1 ∈ A ∪ B := by
            rw [hunion, Finset.mem_Icc]
            omega
          have hk1B : k + 1 ∈ B := (Finset.mem_union.mp hk1_mem).resolve_left hk1A
          by_cases hknB : k + (n₀ : ℤ) ∈ B
          · by_cases h2q_strict : 2 * q ≤ (n₀ : ℤ) - 1
            · have hkn_notA : k + (n₀ : ℤ) ∉ A := Finset.disjoint_right.mp hAB hknB
              have hdisj' : Disjoint A (B.erase (k + (n₀ : ℤ))) :=
                hAB.mono_right (Finset.erase_subset _ _)
              have hunion' :
                  A ∪ B.erase (k + (n₀ : ℤ)) =
                    Finset.Icc (k + 1) (k + ((n₀ - 1 : ℕ) : ℤ)) := by
                rw [union_erase_right_eq_Icc hunion hkn_notA,
                  show k + ((n₀ - 1 : ℕ) : ℤ) = k + (n₀ : ℤ) - 1 by omega]
              have hih := ih (n₀ - 1) (by omega) (by omega) hk hq (by omega) hdisj' hunion' hAcard
              have hBsub : B ⊆ Finset.Icc (k + 1) (k + (n₀ : ℤ)) := by
                rw [← hunion]
                exact Finset.subset_union_right
              have hpeel := strictSchurCount_add_setStrictSchurCount_erase_le_right
                (by omega) hBsub hBcard hknB
              rw [show k + ((n₀ - 1 : ℕ) : ℤ) = k + (n₀ : ℤ) - 1 by omega] at hih
              omega
            · have hstep := h_left_case hAB.symm (Finset.union_comm A B ▸ hunion) (by omega) hk1B
              omega
          · have hkn_mem : k + (n₀ : ℤ) ∈ A ∪ B := by
              rw [hunion, Finset.mem_Icc]
              omega
            have hknA : k + (n₀ : ℤ) ∈ A := (Finset.mem_union.mp hkn_mem).resolve_right hknB
            have hdisj' : Disjoint (A.erase (k + (n₀ : ℤ))) (B.erase (k + 1)) :=
              (hAB.mono_left (Finset.erase_subset _ _)).mono_right (Finset.erase_subset _ _)
            have hunion' :
                A.erase (k + (n₀ : ℤ)) ∪ B.erase (k + 1) =
                  Finset.Icc ((k + 1) + 1) ((k + 1) + ((n₀ - 2 : ℕ) : ℤ)) := by
              rw [erase_right_union_erase_left_eq_Icc hunion hk1A hknB,
                show (k + 1) + ((n₀ - 2 : ℕ) : ℤ) = k + (n₀ : ℤ) - 1 by omega]
            have hAerase : ((A.erase (k + (n₀ : ℤ))).card : ℤ) = q - 1 := by
              rw [Finset.card_erase_of_mem hknA]
              omega
            have hih := ih (n₀ - 2) (by omega) (by omega) (k := k + 1) (q := q - 1) (by omega)
              (by omega) (by omega) hdisj' hunion' hAerase
            rw [show (k + 1) + 1 = k + 2 by omega,
              show (k + 1) + (q - 1) = k + q by omega,
              show (k + 1) + ((n₀ - 2 : ℕ) : ℤ) = k + (n₀ : ℤ) - 1 by omega] at hih
            have hAmono : setStrictSchurCount (A.erase (k + (n₀ : ℤ))) ≤ setStrictSchurCount A :=
              setStrictSchurCount_mono (Finset.erase_subset _ _)
            have hBmin : ∀ x ∈ B, k + 1 ≤ x := by
              intro x hx
              have hxIcc : x ∈ Finset.Icc (k + 1) (k + (n₀ : ℤ)) := by
                rw [← hunion]
                exact Finset.mem_union_right A hx
              exact (Finset.mem_Icc.mp hxIcc).1
            have hpeelB := strictSchurCount_add_setStrictSchurCount_erase_le_left
              (r := (n₀ : ℤ) - q) hBcard hk1B hBmin
            have harith := double_peel_step_ineq hk hq1 h2q
            rw [show k + ((n₀ : ℤ) - q) = k + (n₀ : ℤ) - q by omega] at hpeelB
            omega

/-- Partition lower bound on `[k + 1, k + n]`: for `0 ≤ k`, `0 ≤ m`, `1 ≤ n`, and `2 * m ≤ n`,
any partition of `[k + 1, k + n]` into disjoint finsets `A` and `B` with `|A| = m` has at least
`S(k + 1, k + m) + S(k + m + 1, k + n)` monochromatic strict Schur triples. -/
theorem setStrictSchurCount_add_ge_of_partition_Icc {k m n : ℤ}
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hn : 1 ≤ n) (h2m : 2 * m ≤ n)
    {A B : Finset ℤ} (hAB : Disjoint A B) (hunion : A ∪ B = Finset.Icc (k + 1) (k + n))
    (hAcard : (A.card : ℤ) = m) :
    strictSchurCount (k + 1) (k + m) + strictSchurCount (k + m + 1) (k + n) ≤
      setStrictSchurCount A + setStrictSchurCount B := by
  obtain ⟨n₀, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  exact setStrictSchurCount_add_ge_of_partition_nat n₀ (by omega) hk hm h2m hAB hunion hAcard

/-- Kosek–Robertson–Sabo–Schaal lower bound: for integers `0 ≤ k`, `0 ≤ m`, and `1 ≤ n` with
`m ≤ n / 2`, any `2`-coloring `Δ` of `[k + 1, k + n]` having `m` elements of color `0` admits at
least `S(k + 1, k + m) + S(k + m + 1, k + n)` monochromatic strict Schur triples. -/
theorem kosek_robertson_sabo_schaal_lower_bound {k m n : ℤ}
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hn : 1 ≤ n) (hmn : (m : ℚ) ≤ (n : ℚ) / 2)
    (Δ : ↥(Finset.Icc (k + 1) (k + n)) → Fin 2)
    (hΔ : ((Finset.univ.filter fun x ↦ Δ x = 0).card : ℤ) = m) :
    strictSchurCount (k + 1) (k + m) + strictSchurCount (k + m + 1) (k + n) ≤
      monoStrictSchurCount (k + 1) (k + n) Δ := by
  have h2m : 2 * m ≤ n := by
    have hq : 2 * (m : ℚ) ≤ (n : ℚ) := by linarith
    exact_mod_cast hq
  have hAcard : ((colorClass (k + 1) (k + n) Δ 0).card : ℤ) = m := by
    rw [card_colorClass_eq]
    exact hΔ
  rw [monoStrictSchurCount_eq_add_setStrictSchurCount]
  exact setStrictSchurCount_add_ge_of_partition_Icc hk hm hn h2m
    disjoint_colorClass_zero_one colorClass_zero_union_one hAcard

/-- Attainment by the two-block coloring: for `0 ≤ m ≤ n`, coloring `[k + 1, k + m]` by `0` and
`[k + m + 1, k + n]` by `1` yields `S(k + 1, k + m) + S(k + m + 1, k + n)` monochromatic strict
Schur triples. -/
theorem monoStrictSchurCount_twoBlockColoring {k m n : ℤ} (hm : 0 ≤ m) (hmn : m ≤ n) :
    monoStrictSchurCount (k + 1) (k + n) (twoBlockColoring (k + 1) (k + n) (k + m)) =
      strictSchurCount (k + 1) (k + m) + strictSchurCount (k + m + 1) (k + n) := by
  rw [monoStrictSchurCount_eq_add_setStrictSchurCount,
    colorClass_twoBlockColoring_zero, colorClass_twoBlockColoring_one,
    min_eq_right (show k + m ≤ k + n by omega),
    max_eq_right (show k + 1 ≤ k + m + 1 by omega),
    setStrictSchurCount_Icc, setStrictSchurCount_Icc]

/-- Exact two-block minimization formula on nonnegative-shift intervals: for `0 ≤ k` and `1 ≤ n`,
the multiplicity `M_k(n)` equals the minimum of `S(k + 1, k + m) + S(k + m + 1, k + n)` over
`0 ≤ m ≤ ⌊n / 2⌋`. -/
theorem strictSchurMultiplicity_nonneg_eq_min {k n : ℤ} (hk : 0 ≤ k) (hn : 1 ≤ n) :
    (strictSchurMultiplicity k n : ℤ) =
      ((Finset.Icc 0 ⌊(n : ℚ) / 2⌋).image fun m ↦
        (strictSchurCount (k + 1) (k + m) + strictSchurCount (k + m + 1) (k + n) : ℤ)).min'
        ((Finset.nonempty_Icc.mpr (Int.floor_nonneg.mpr
          (div_nonneg (Int.cast_nonneg (zero_le_one.trans hn)) zero_le_two))).image _) := by
  apply le_antisymm
  · rw [Finset.le_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, hmIcc, rfl⟩
    rw [Finset.mem_Icc, Int.le_floor] at hmIcc
    have hm_le_n : m ≤ n := by
      have hq : 2 * (m : ℚ) ≤ (n : ℚ) := by linarith [hmIcc.2]
      have h2m : 2 * m ≤ n := by exact_mod_cast hq
      omega
    have hle := strictSchurMultiplicity_le k n (twoBlockColoring (k + 1) (k + n) (k + m))
    rw [monoStrictSchurCount_twoBlockColoring hmIcc.1 hm_le_n] at hle
    exact_mod_cast hle
  · obtain ⟨Δ, hΔ⟩ := exists_monoStrictSchurCount_eq_strictSchurMultiplicity k n
    rw [← hΔ]
    set m₀ : ℤ := ((colorClass (k + 1) (k + n) Δ 0).card : ℤ)
    set m₁ : ℤ := ((colorClass (k + 1) (k + n) Δ 1).card : ℤ)
    have hsum : m₀ + m₁ = n := by
      have h := card_colorClass_zero_add_one (Δ := Δ) (by omega)
      omega
    by_cases hm₀_half : 2 * m₀ ≤ n
    · have hm₀_q : (m₀ : ℚ) ≤ (n : ℚ) / 2 := by
        have : 2 * (m₀ : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm₀_half
        linarith
      have hm₀_mem : m₀ ∈ Finset.Icc 0 ⌊(n : ℚ) / 2⌋ :=
        Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, Int.le_floor.mpr hm₀_q⟩
      have hmin_le := Finset.min'_le
        ((Finset.Icc 0 ⌊(n : ℚ) / 2⌋).image fun m ↦
          (strictSchurCount (k + 1) (k + m) + strictSchurCount (k + m + 1) (k + n) : ℤ))
        _ (Finset.mem_image_of_mem _ hm₀_mem)
      have hkosek := kosek_robertson_sabo_schaal_lower_bound hk (Int.natCast_nonneg _) hn hm₀_q Δ
        (by rw [← card_colorClass_eq])
      exact hmin_le.trans (by exact_mod_cast hkosek)
    · have hm₁_half : 2 * m₁ ≤ n := by omega
      have hm₁_q : (m₁ : ℚ) ≤ (n : ℚ) / 2 := by
        have : 2 * (m₁ : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm₁_half
        linarith
      have hm₁_mem : m₁ ∈ Finset.Icc 0 ⌊(n : ℚ) / 2⌋ :=
        Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, Int.le_floor.mpr hm₁_q⟩
      have hmin_le := Finset.min'_le
        ((Finset.Icc 0 ⌊(n : ℚ) / 2⌋).image fun m ↦
          (strictSchurCount (k + 1) (k + m) + strictSchurCount (k + m + 1) (k + n) : ℤ))
        _ (Finset.mem_image_of_mem _ hm₁_mem)
      have hcard_compl :
          ((Finset.univ.filter fun x ↦ complementColoring Δ x = 0).card : ℤ) = m₁ := by
        rw [← card_colorClass_eq, colorClass_complementColoring_zero]
      have hkosek := kosek_robertson_sabo_schaal_lower_bound hk (Int.natCast_nonneg _) hn hm₁_q
        (complementColoring Δ) hcard_compl
      rw [monoStrictSchurCount_complementColoring] at hkosek
      exact hmin_le.trans (by exact_mod_cast hkosek)

/-! ### 3. Cubic approximation and asymptotic formula on nonnegative shifts -/

/-- Quantitative cubic estimate on `strictSchurCount a b` for `1 ≤ a`: letting
`d = max 0 (b - 2a)` in `ℝ`, `|(strictSchurCount a b : ℝ) - d^3 / 12| ≤ d^2 + d + 1`. -/
theorem strictSchurCount_sub_cubic_abs_le {a b : ℤ} (ha : 1 ≤ a) :
    let d : ℝ := max 0 ((b - 2 * a : ℤ) : ℝ)
    |(strictSchurCount a b : ℝ) - d ^ 3 / 12| ≤ d ^ 2 + d + 1 := by
  intro d
  by_cases hd : b - 2 * a ≤ 0
  · have hd0 : d = 0 := max_eq_left (by exact_mod_cast hd)
    have hs0 : strictSchurCount a b = 0 := by
      by_cases hab : a ≤ b
      · exact strictSchurCount_eq_zero_of_sub_two_mul_nonpos ha hab hd
      · exact strictSchurCount_of_gt (by omega)
    simp [hd0, hs0]
  · have hab : a ≤ b := by omega
    have hd_pos : 0 ≤ ((b - 2 * a : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ b - 2 * a by omega)
    have hd_eq : d = ((b - 2 * a : ℤ) : ℝ) := max_eq_right hd_pos
    rcases Int.even_or_odd (b - 2 * a) with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hu1 : 1 ≤ u := by omega
      have h6 : (6 : ℝ) * (strictSchurCount a b : ℝ) = (u : ℝ) * (u + 1) * (4 * u + 5) := by
        exact_mod_cast six_mul_strictSchurCount_eq_of_sub_two_mul_even ha hab hu1
          (show b - 2 * a = 2 * u by omega)
      have hdu : d = 2 * (u : ℝ) := by
        rw [hd_eq, show b - 2 * a = 2 * u by omega]
        push_cast
        ring
      have hdiff : (strictSchurCount a b : ℝ) - d ^ 3 / 12 = (9 * d ^ 2 + 10 * d) / 24 := by
        rw [hdu] at *
        linarith [show (u : ℝ) * (u + 1) * (4 * u + 5) =
          4 * (u : ℝ) ^ 3 + 9 * (u : ℝ) ^ 2 + 5 * (u : ℝ) by ring]
      rw [hdiff, abs_of_nonneg (by positivity)]
      nlinarith [hd_eq ▸ hd_pos]
    · have hu0 : 0 ≤ u := by omega
      have h6 : (6 : ℝ) * (strictSchurCount a b : ℝ) = ((u : ℝ) + 1) * (u + 2) * (4 * u + 3) := by
        exact_mod_cast six_mul_strictSchurCount_eq_of_sub_two_mul_odd ha hab hu0 hu
      have hdu : d = 2 * (u : ℝ) + 1 := by
        rw [hd_eq, hu]
        push_cast
        ring
      have hdiff : (strictSchurCount a b : ℝ) - d ^ 3 / 12 = (9 * d ^ 2 + 10 * d + 3) / 24 := by
        rw [hdu] at *
        linarith [show ((u : ℝ) + 1) * (u + 2) * (4 * u + 3) =
          4 * (u : ℝ) ^ 3 + 15 * (u : ℝ) ^ 2 + 17 * (u : ℝ) + 6 by ring,
          show (2 * (u : ℝ) + 1) ^ 3 =
          8 * (u : ℝ) ^ 3 + 12 * (u : ℝ) ^ 2 + 6 * (u : ℝ) + 1 by ring,
          show (2 * (u : ℝ) + 1) ^ 2 = 4 * (u : ℝ) ^ 2 + 4 * (u : ℝ) + 1 by ring]
      rw [hdiff, abs_of_nonneg (by positivity)]
      nlinarith [hd_eq ▸ hd_pos]

private lemma single_block_sub_shifted_cubic_abs_le {x s n : ℝ}
    (hx0 : 0 ≤ x) (hxn : x ≤ n) (hs0 : 0 ≤ s) :
    let d := max 0 (x - s)
    |d ^ 3 / 12 - x ^ 3 / 12| ≤ (s / 4) * n ^ 2 := by
  intro d
  have hd0 : 0 ≤ d := le_max_left _ _
  have hdx : d ≤ x := max_le hx0 (by linarith)
  have hxd : x - d ≤ s := by
    by_cases hxs : x - s ≤ 0
    · rw [show d = 0 from max_eq_left hxs]
      linarith
    · rw [show d = x - s from max_eq_right (by linarith)]
      linarith
  have hdn : d ≤ n := hdx.trans hxn
  have hsq : x ^ 2 + x * d + d ^ 2 ≤ 3 * n ^ 2 := by
    nlinarith
  have h3 : x ^ 3 - d ^ 3 ≤ s * (3 * n ^ 2) := by
    calc x ^ 3 - d ^ 3 = (x - d) * (x ^ 2 + x * d + d ^ 2) := by ring
      _ ≤ s * (3 * n ^ 2) := by
          exact mul_le_mul hxd hsq (by positivity) hs0
  have hnonneg : 0 ≤ x ^ 3 - d ^ 3 := by
    calc 0 ≤ (x - d) * (x ^ 2 + x * d + d ^ 2) := by
            exact mul_nonneg (by linarith) (by positivity)
      _ = x ^ 3 - d ^ 3 := by ring
  rw [show d ^ 3 / 12 - x ^ 3 / 12 = -((x ^ 3 - d ^ 3) / 12) by ring, abs_neg,
    abs_of_nonneg (by positivity)]
  linarith

/-- Uniform quadratic approximation of the two-block count
`S(k + 1, k + q) + S(k + q + 1, k + N)` by `(q^3 + (N - 2q)^3) / 12` for `0 ≤ k`, `1 ≤ N`, and
`0 ≤ q ≤ ⌊N / 2⌋`. -/
theorem twoBlock_strictSchurCount_sub_cubic_abs_le {k N q : ℤ}
    (hk : 0 ≤ k) (hN : 1 ≤ N) (hq : q ∈ Finset.Icc 0 ⌊(N : ℚ) / 2⌋) :
    |((strictSchurCount (k + 1) (k + q) + strictSchurCount (k + q + 1) (k + N) : ℕ) : ℝ) -
        ((q : ℝ) ^ 3 + ((N : ℝ) - 2 * (q : ℝ)) ^ 3) / 12| ≤
      ((k : ℝ) + 8) * (N : ℝ) ^ 2 := by
  rw [Finset.mem_Icc, Int.le_floor] at hq
  have h2q : 2 * q ≤ N := by
    have : 2 * (q : ℚ) ≤ (N : ℚ) := by linarith [hq.2]
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
  have hqN : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show q ≤ N by omega)
  have hr0 : (0 : ℝ) ≤ (N : ℝ) - 2 * (q : ℝ) := by
    have : (0 : ℝ) ≤ ((N - 2 * q : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ N - 2 * q by omega)
    push_cast at this
    linarith
  have hrN : (N : ℝ) - 2 * (q : ℝ) ≤ (N : ℝ) := by linarith
  have hs1 := strictSchurCount_sub_cubic_abs_le (a := k + 1) (b := k + q) (by omega)
  have hs2 := strictSchurCount_sub_cubic_abs_le (a := k + q + 1) (b := k + N) (by omega)
  set d₁ : ℝ := max 0 ((k + q - 2 * (k + 1) : ℤ) : ℝ)
  set d₂ : ℝ := max 0 ((k + N - 2 * (k + q + 1) : ℤ) : ℝ)
  have hd1_eq : d₁ = max 0 ((q : ℝ) - ((k : ℝ) + 2)) := by
    dsimp [d₁]
    congr 1
    push_cast
    ring
  have hd2_eq : d₂ = max 0 (((N : ℝ) - 2 * (q : ℝ)) - ((k : ℝ) + 2)) := by
    dsimp [d₂]
    congr 1
    push_cast
    ring
  have hd1_le : d₁ ≤ (N : ℝ) := by
    rw [hd1_eq]
    exact max_le (by linarith) (by linarith)
  have hd2_le : d₂ ≤ (N : ℝ) := by
    rw [hd2_eq]
    exact max_le (by linarith) (by linarith)
  have hd1_0 : 0 ≤ d₁ := le_max_left _ _
  have hd2_0 : 0 ≤ d₂ := le_max_left _ _
  have hq1 : d₁ ^ 2 + d₁ + 1 ≤ 3 * (N : ℝ) ^ 2 := by nlinarith
  have hq2 : d₂ ^ 2 + d₂ + 1 ≤ 3 * (N : ℝ) ^ 2 := by nlinarith
  have hc1 := single_block_sub_shifted_cubic_abs_le hq0 hqN (s := (k : ℝ) + 2) (by linarith)
  have hc2 := single_block_sub_shifted_cubic_abs_le hr0 hrN (s := (k : ℝ) + 2) (by linarith)
  rw [← hd1_eq] at hc1
  rw [← hd2_eq] at hc2
  have hcast :
      ((strictSchurCount (k + 1) (k + q) + strictSchurCount (k + q + 1) (k + N) : ℕ) : ℝ) -
          ((q : ℝ) ^ 3 + ((N : ℝ) - 2 * (q : ℝ)) ^ 3) / 12 =
        ((strictSchurCount (k + 1) (k + q) : ℝ) - d₁ ^ 3 / 12) +
          (d₁ ^ 3 / 12 - (q : ℝ) ^ 3 / 12) +
          ((strictSchurCount (k + q + 1) (k + N) : ℝ) - d₂ ^ 3 / 12) +
          (d₂ ^ 3 / 12 - ((N : ℝ) - 2 * (q : ℝ)) ^ 3 / 12) := by
    push_cast
    ring
  rw [hcast]
  have htri :
      |((strictSchurCount (k + 1) (k + q) : ℝ) - d₁ ^ 3 / 12) +
          (d₁ ^ 3 / 12 - (q : ℝ) ^ 3 / 12) +
          ((strictSchurCount (k + q + 1) (k + N) : ℝ) - d₂ ^ 3 / 12) +
          (d₂ ^ 3 / 12 - ((N : ℝ) - 2 * (q : ℝ)) ^ 3 / 12)| ≤
        |(strictSchurCount (k + 1) (k + q) : ℝ) - d₁ ^ 3 / 12| +
          |d₁ ^ 3 / 12 - (q : ℝ) ^ 3 / 12| +
          |(strictSchurCount (k + q + 1) (k + N) : ℝ) - d₂ ^ 3 / 12| +
          |d₂ ^ 3 / 12 - ((N : ℝ) - 2 * (q : ℝ)) ^ 3 / 12| := by
    linarith [abs_add_le
        (((strictSchurCount (k + 1) (k + q) : ℝ) - d₁ ^ 3 / 12) +
          (d₁ ^ 3 / 12 - (q : ℝ) ^ 3 / 12) +
          ((strictSchurCount (k + q + 1) (k + N) : ℝ) - d₂ ^ 3 / 12))
        (d₂ ^ 3 / 12 - ((N : ℝ) - 2 * (q : ℝ)) ^ 3 / 12),
      abs_add_le
        (((strictSchurCount (k + 1) (k + q) : ℝ) - d₁ ^ 3 / 12) +
          (d₁ ^ 3 / 12 - (q : ℝ) ^ 3 / 12))
        ((strictSchurCount (k + q + 1) (k + N) : ℝ) - d₂ ^ 3 / 12),
      abs_add_le
        ((strictSchurCount (k + 1) (k + q) : ℝ) - d₁ ^ 3 / 12)
        (d₁ ^ 3 / 12 - (q : ℝ) ^ 3 / 12)]
  nlinarith

private lemma cubic_twoBlock_sq_identity (x : ℝ) :
    (1 + 2 * Real.sqrt 2) ^ 2 * (x ^ 3 + (1 - 2 * x) ^ 3) - 1 =
      ((1 + 2 * Real.sqrt 2) * x - Real.sqrt 2) ^ 2 * (4 + 2 * Real.sqrt 2 - 7 * x) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hs]
  ring

private lemma cubic_twoBlock_unit_ge {x : ℝ} (hx : x ≤ 1 / 2) :
    strictSchurAsymptoticConst ≤ (x ^ 3 + (1 - 2 * x) ^ 3) / 12 := by
  rw [strictSchurAsymptoticConst_def]
  have hpos : 0 < 12 * (1 + 2 * Real.sqrt 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num)]
  have hid := cubic_twoBlock_sq_identity x
  have hfac : 0 ≤ 4 + 2 * Real.sqrt 2 - 7 * x := by
    have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith
  have hsq : 0 ≤ ((1 + 2 * Real.sqrt 2) * x - Real.sqrt 2) ^ 2 * (4 + 2 * Real.sqrt 2 - 7 * x) :=
    mul_nonneg (sq_nonneg _) hfac
  linarith

private lemma cubic_twoBlock_homog_ge {N q : ℤ} (hN : 1 ≤ N)
    (hq : q ∈ Finset.Icc 0 ⌊(N : ℚ) / 2⌋) :
    strictSchurAsymptoticConst * (N : ℝ) ^ 3 ≤
      ((q : ℝ) ^ 3 + ((N : ℝ) - 2 * (q : ℝ)) ^ 3) / 12 := by
  rw [Finset.mem_Icc, Int.le_floor] at hq
  have h2q : 2 * (q : ℝ) ≤ (N : ℝ) := by
    have h2q_int : 2 * q ≤ N := by
      have : 2 * (q : ℚ) ≤ (N : ℚ) := by linarith [hq.2]
      exact_mod_cast this
    exact_mod_cast h2q_int
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  set x : ℝ := (q : ℝ) / (N : ℝ)
  have hx_le : x ≤ 1 / 2 := by
    dsimp [x]
    rw [div_le_iff₀ hNpos]
    linarith
  have hunit := cubic_twoBlock_unit_ge hx_le
  have hmul := mul_le_mul_of_nonneg_right hunit (show 0 ≤ (N : ℝ) ^ 3 by positivity)
  have hscale :
      (x ^ 3 + (1 - 2 * x) ^ 3) / 12 * (N : ℝ) ^ 3 =
        ((q : ℝ) ^ 3 + ((N : ℝ) - 2 * (q : ℝ)) ^ 3) / 12 := by
    dsimp [x]
    field_simp
  rwa [hscale] at hmul

private lemma exists_opt_q_cubic_upper {N : ℤ} (hN : 1 ≤ N) :
    ∃ q₀ ∈ Finset.Icc 0 ⌊(N : ℚ) / 2⌋,
      ((q₀ : ℝ) ^ 3 + ((N : ℝ) - 2 * (q₀ : ℝ)) ^ 3) / 12 ≤
        strictSchurAsymptoticConst * (N : ℝ) ^ 3 + (N : ℝ) := by
  set s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_le_two : s ≤ 2 := by
    dsimp [s]
    rw [Real.sqrt_le_iff]
    norm_num
  have hden_pos : 0 < 1 + 2 * s := by positivity
  set α : ℝ := s / (1 + 2 * s)
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_lt_half : α < 1 / 2 := by
    dsimp [α]
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let q₀ : ℤ := ⌊α * (N : ℝ)⌋
  have hq0_nonneg : 0 ≤ q₀ := Int.floor_nonneg.mpr (mul_nonneg hα_nonneg hN_pos.le)
  have hq0_le_αN : (q₀ : ℝ) ≤ α * (N : ℝ) := Int.floor_le (α * (N : ℝ))
  have hαN_lt_q0 : α * (N : ℝ) < (q₀ : ℝ) + 1 := Int.lt_floor_add_one (α * (N : ℝ))
  have h2q0_lt : 2 * (q₀ : ℝ) < (N : ℝ) := by
    calc 2 * (q₀ : ℝ) ≤ 2 * (α * (N : ℝ)) := by linarith
      _ < 2 * ((1 / 2) * (N : ℝ)) := by nlinarith
      _ = (N : ℝ) := by ring
  have h2q0_int : 2 * q₀ ≤ N := by
    have : 2 * q₀ < N := by exact_mod_cast h2q0_lt
    omega
  have hq0_mem : q₀ ∈ Finset.Icc 0 ⌊(N : ℚ) / 2⌋ := by
    refine Finset.mem_Icc.mpr ⟨hq0_nonneg, Int.le_floor.mpr ?_⟩
    have : 2 * (q₀ : ℚ) ≤ (N : ℚ) := by exact_mod_cast h2q0_int
    linarith
  refine ⟨q₀, hq0_mem, ?_⟩
  set x₀ : ℝ := (q₀ : ℝ) / (N : ℝ)
  have hx0_nonneg : 0 ≤ x₀ := div_nonneg (by exact_mod_cast hq0_nonneg) hN_pos.le
  have hid := cubic_twoBlock_sq_identity x₀
  have hlin : (1 + 2 * s) * x₀ - s = (1 + 2 * s) * ((q₀ : ℝ) - α * (N : ℝ)) / (N : ℝ) := by
    dsimp [x₀, α]
    field_simp
  have hscale :
      ((q₀ : ℝ) ^ 3 + ((N : ℝ) - 2 * (q₀ : ℝ)) ^ 3) / 12 -
          strictSchurAsymptoticConst * (N : ℝ) ^ 3 =
        (N : ℝ) * ((q₀ : ℝ) - α * (N : ℝ)) ^ 2 * (4 + 2 * s - 7 * x₀) / 12 := by
    rw [strictSchurAsymptoticConst_def]
    change ((q₀ : ℝ) ^ 3 + ((N : ℝ) - 2 * (q₀ : ℝ)) ^ 3) / 12 -
        1 / (12 * (1 + 2 * s) ^ 2) * (N : ℝ) ^ 3 =
      (N : ℝ) * ((q₀ : ℝ) - α * (N : ℝ)) ^ 2 * (4 + 2 * s - 7 * x₀) / 12
    have hcube :
        (q₀ : ℝ) ^ 3 + ((N : ℝ) - 2 * (q₀ : ℝ)) ^ 3 =
          (N : ℝ) ^ 3 * (x₀ ^ 3 + (1 - 2 * x₀) ^ 3) := by
      dsimp [x₀]
      field_simp
    have hid_s :
        (1 + 2 * s) ^ 2 * (x₀ ^ 3 + (1 - 2 * x₀) ^ 3) - 1 =
          ((1 + 2 * s) * x₀ - s) ^ 2 * (4 + 2 * s - 7 * x₀) := hid
    rw [hcube]
    have hden_ne : (1 + 2 * s) ≠ 0 := hden_pos.ne'
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    calc (N : ℝ) ^ 3 * (x₀ ^ 3 + (1 - 2 * x₀) ^ 3) / 12 -
            1 / (12 * (1 + 2 * s) ^ 2) * (N : ℝ) ^ 3
        = (N : ℝ) ^ 3 * ((1 + 2 * s) ^ 2 * (x₀ ^ 3 + (1 - 2 * x₀) ^ 3) - 1) /
            (12 * (1 + 2 * s) ^ 2) := by
          field_simp
      _ = (N : ℝ) ^ 3 * (((1 + 2 * s) * x₀ - s) ^ 2 * (4 + 2 * s - 7 * x₀)) /
            (12 * (1 + 2 * s) ^ 2) := by
          rw [hid_s]
      _ = (N : ℝ) * ((q₀ : ℝ) - α * (N : ℝ)) ^ 2 * (4 + 2 * s - 7 * x₀) / 12 := by
          rw [hlin]
          field_simp
  have hsq_le : ((q₀ : ℝ) - α * (N : ℝ)) ^ 2 ≤ 1 := by
    nlinarith
  have hfac_nonneg : 0 ≤ 4 + 2 * s - 7 * x₀ := by
    have hx0_le : x₀ ≤ 1 / 2 := by
      dsimp [x₀]
      rw [div_le_iff₀ hN_pos]
      linarith
    linarith
  have hfac_le : 4 + 2 * s - 7 * x₀ ≤ 8 := by linarith
  have hprod_le :
      (N : ℝ) * ((q₀ : ℝ) - α * (N : ℝ)) ^ 2 * (4 + 2 * s - 7 * x₀) / 12 ≤ (N : ℝ) := by
    have h1 : ((q₀ : ℝ) - α * (N : ℝ)) ^ 2 * (4 + 2 * s - 7 * x₀) ≤ 8 := by
      nlinarith [sq_nonneg ((q₀ : ℝ) - α * (N : ℝ))]
    nlinarith
  linarith [hscale, hprod_le]

/-- Quantitative two-sided quadratic bounds around `strictSchurAsymptoticConst * N^3` for the
two-block expression `S(k + 1, k + q) + S(k + q + 1, k + N)` with `0 ≤ k`. -/
theorem exists_bound_twoBlock_sub_cubic {k : ℤ} (hk : 0 ≤ k) :
    ∃ C > 0, ∀ N : ℤ, 1 ≤ N →
      (∀ q ∈ Finset.Icc 0 ⌊(N : ℚ) / 2⌋,
        strictSchurAsymptoticConst * (N : ℝ) ^ 3 - C * (N : ℝ) ^ 2 ≤
          ((strictSchurCount (k + 1) (k + q) +
            strictSchurCount (k + q + 1) (k + N) : ℕ) : ℝ)) ∧
      ∃ q₀ ∈ Finset.Icc 0 ⌊(N : ℚ) / 2⌋,
        ((strictSchurCount (k + 1) (k + q₀) +
          strictSchurCount (k + q₀ + 1) (k + N) : ℕ) : ℝ) ≤
          strictSchurAsymptoticConst * (N : ℝ) ^ 3 + C * (N : ℝ) ^ 2 := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨(k : ℝ) + 9, by linarith, fun N hN ↦ ⟨?_, ?_⟩⟩
  · intro q hq
    have happrox := twoBlock_strictSchurCount_sub_cubic_abs_le hk hN hq
    have hlb := cubic_twoBlock_homog_ge hN hq
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have habs := neg_abs_le
      (((strictSchurCount (k + 1) (k + q) + strictSchurCount (k + q + 1) (k + N) : ℕ) : ℝ) -
        ((q : ℝ) ^ 3 + ((N : ℝ) - 2 * (q : ℝ)) ^ 3) / 12)
    nlinarith
  · obtain ⟨q₀, hq₀, hub⟩ := exists_opt_q_cubic_upper hN
    refine ⟨q₀, hq₀, ?_⟩
    have happrox := twoBlock_strictSchurCount_sub_cubic_abs_le hk hN hq₀
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have habs := le_abs_self
      (((strictSchurCount (k + 1) (k + q₀) + strictSchurCount (k + q₀ + 1) (k + N) : ℕ) : ℝ) -
        ((q₀ : ℝ) ^ 3 + ((N : ℝ) - 2 * (q₀ : ℝ)) ^ 3) / 12)
    nlinarith

/-- Quantitative two-sided quadratic bounds around `strictSchurAsymptoticConst * N^3` for the
unshifted positive two-block count `S(1, q) + S(q + 1, N)`. -/
theorem exists_bound_pos_twoBlock_sub_cubic :
    ∃ C > 0, ∀ N : ℤ, 1 ≤ N →
      (∀ q ∈ Finset.Icc 0 ⌊(N : ℚ) / 2⌋,
        strictSchurAsymptoticConst * (N : ℝ) ^ 3 - C * (N : ℝ) ^ 2 ≤
          ((strictSchurCount 1 q + strictSchurCount (q + 1) N : ℕ) : ℝ)) ∧
      ∃ q₀ ∈ Finset.Icc 0 ⌊(N : ℚ) / 2⌋,
        ((strictSchurCount 1 q₀ + strictSchurCount (q₀ + 1) N : ℕ) : ℝ) ≤
          strictSchurAsymptoticConst * (N : ℝ) ^ 3 + C * (N : ℝ) ^ 2 := by
  simpa only [zero_add] using exists_bound_twoBlock_sub_cubic (le_refl (0 : ℤ))

/-- Quantitative `O_k(N^2)` error bound between the minimum of the two-block count
`S(k + 1, k + q) + S(k + q + 1, k + N)` over `0 ≤ q ≤ ⌊N / 2⌋` and
`strictSchurAsymptoticConst * N^3` for `0 ≤ k`. -/
theorem exists_bound_min_twoBlock_sub_cubic {k : ℤ} (hk : 0 ≤ k) :
    ∃ C > 0, ∀ (N : ℤ) (hN : 1 ≤ N),
      |((((Finset.Icc 0 ⌊(N : ℚ) / 2⌋).image fun q ↦
            (strictSchurCount (k + 1) (k + q) +
              strictSchurCount (k + q + 1) (k + N) : ℤ)).min'
            ((Finset.nonempty_Icc.mpr (Int.floor_nonneg.mpr
              (div_nonneg (Int.cast_nonneg (zero_le_one.trans hN))
                zero_le_two))).image _) : ℤ) : ℝ) -
          strictSchurAsymptoticConst * (N : ℝ) ^ 3| ≤ C * (N : ℝ) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_twoBlock_sub_cubic hk
  refine ⟨C, hC, fun N hN ↦ ?_⟩
  obtain ⟨hlb, ⟨q₀, hq₀, hub⟩⟩ := hbound N hN
  set Simg := (Finset.Icc 0 ⌊(N : ℚ) / 2⌋).image fun q ↦
    (strictSchurCount (k + 1) (k + q) + strictSchurCount (k + q + 1) (k + N) : ℤ)
  set hne : Simg.Nonempty := ((Finset.nonempty_Icc.mpr (Int.floor_nonneg.mpr
    (div_nonneg (Int.cast_nonneg (zero_le_one.trans hN)) zero_le_two))).image _)
  rw [abs_le]
  constructor
  · have hmem : Simg.min' hne ∈ Simg := Finset.min'_mem Simg hne
    rcases Finset.mem_image.mp hmem with ⟨q, hq, hq_eq⟩
    rw [← hq_eq]
    have hq_lb := hlb q hq
    push_cast at hq_lb ⊢
    linarith
  · have hmin_le : Simg.min' hne ≤
        (strictSchurCount (k + 1) (k + q₀) + strictSchurCount (k + q₀ + 1) (k + N) : ℤ) :=
      Finset.min'_le Simg _ (Finset.mem_image_of_mem _ hq₀)
    have hmin_le_r : ((Simg.min' hne : ℤ) : ℝ) ≤
        ((strictSchurCount (k + 1) (k + q₀) + strictSchurCount (k + q₀ + 1) (k + N) : ℕ) : ℝ) := by
      exact_mod_cast hmin_le
    linarith

/-- Quantitative `O(N^2)` error bound between `min_{0 ≤ q ≤ ⌊N / 2⌋} (S(1, q) + S(q + 1, N))`
and `strictSchurAsymptoticConst * N^3`. -/
theorem exists_bound_min_pos_twoBlock_sub_cubic :
    ∃ C > 0, ∀ (N : ℤ) (hN : 1 ≤ N),
      |((((Finset.Icc 0 ⌊(N : ℚ) / 2⌋).image fun q ↦
            (strictSchurCount 1 q + strictSchurCount (q + 1) N : ℤ)).min'
            ((Finset.nonempty_Icc.mpr (Int.floor_nonneg.mpr
              (div_nonneg (Int.cast_nonneg (zero_le_one.trans hN))
                zero_le_two))).image _) : ℤ) : ℝ) -
          strictSchurAsymptoticConst * (N : ℝ) ^ 3| ≤ C * (N : ℝ) ^ 2 := by
  simpa only [zero_add] using exists_bound_min_twoBlock_sub_cubic (le_refl (0 : ℤ))

/-- Quantitative `O_k(n^2)` error bound between `strictSchurMultiplicity k n` and
`strictSchurAsymptoticConst * n^3` for `0 ≤ k` and `1 ≤ n`. -/
theorem exists_strictSchurMultiplicity_sub_cubic_bound {k : ℤ} (hk : 0 ≤ k) :
    ∃ C > 0, ∀ n : ℤ, 1 ≤ n →
      |(strictSchurMultiplicity k n : ℝ) - strictSchurAsymptoticConst * (n : ℝ) ^ 3| ≤
        C * (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_min_twoBlock_sub_cubic hk
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have heq : (strictSchurMultiplicity k n : ℝ) =
      ((((Finset.Icc 0 ⌊(n : ℚ) / 2⌋).image fun q ↦
          (strictSchurCount (k + 1) (k + q) +
            strictSchurCount (k + q + 1) (k + n) : ℤ)).min'
          ((Finset.nonempty_Icc.mpr (Int.floor_nonneg.mpr
            (div_nonneg (Int.cast_nonneg (zero_le_one.trans hn))
              zero_le_two))).image _) : ℤ) : ℝ) := by
    exact_mod_cast strictSchurMultiplicity_nonneg_eq_min hk hn
  rw [heq]
  exact hbound n hn

/-- Big-`O` error bound `M_k(n) - C n^3 = O_k(n^2)` as `n → ∞` for every fixed `0 ≤ k`. -/
theorem strictSchurMultiplicity_sub_cubic_isBigO_nonneg {k : ℤ} (hk : 0 ≤ k) :
    (fun n : ℤ ↦ (strictSchurMultiplicity k n : ℝ) - strictSchurAsymptoticConst * (n : ℝ) ^ 3)
      =O[Filter.atTop] (fun n : ℤ ↦ (n : ℝ) ^ 2) := by
  obtain ⟨C, _, hbound⟩ := exists_strictSchurMultiplicity_sub_cubic_bound hk
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]
  exact hbound n hn

/-- Little-`o` error bound `M_k(n) - C n^3 = o_k(n^3)` as `n → ∞` for every fixed `0 ≤ k`. -/
theorem strictSchurMultiplicity_sub_cubic_isLittleO_nonneg {k : ℤ} (hk : 0 ≤ k) :
    (fun n : ℤ ↦ (strictSchurMultiplicity k n : ℝ) - strictSchurAsymptoticConst * (n : ℝ) ^ 3)
      =o[Filter.atTop] (fun n : ℤ ↦ (n : ℝ) ^ 3) := by
  obtain ⟨C, hC, hbound⟩ := exists_strictSchurMultiplicity_sub_cubic_bound hk
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  refine Filter.eventually_atTop.mpr ⟨max 1 (⌈C / ε⌉ + 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : ⌈C / ε⌉ + 1 ≤ n := (le_max_right _ _).trans hn
  have hdiv_lt : C / ε < (n : ℝ) := by
    calc C / ε ≤ (⌈C / ε⌉ : ℝ) := Int.le_ceil (C / ε)
      _ < (⌈C / ε⌉ : ℝ) + 1 := by linarith
      _ ≤ (n : ℝ) := by exact_mod_cast hn_ceil
  have hC_le : C ≤ ε * (n : ℝ) := by
    have := (div_lt_iff₀ hε).mp hdiv_lt
    linarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn_nonneg 3)]
  calc |(strictSchurMultiplicity k n : ℝ) - strictSchurAsymptoticConst * (n : ℝ) ^ 3|
      ≤ C * (n : ℝ) ^ 2 := hbound n hn1
    _ ≤ (ε * (n : ℝ)) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hC_le (sq_nonneg (n : ℝ))
    _ = ε * (n : ℝ) ^ 3 := by ring

/-- Multiplicative asymptotic formula `M_k(n) = C n^3 (1 + r(n))` with `r(n) = o(1)` as `n → ∞`
for every fixed integer `0 ≤ k` (Kosek–Robertson–Sabo–Schaal). -/
theorem strictSchurMultiplicity_asymptotic_nonneg {k : ℤ} (hk : 0 ≤ k) :
    ∃ r : ℤ → ℝ,
      r =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧
        ∀ n : ℤ, 1 ≤ n →
          (strictSchurMultiplicity k n : ℝ) =
            strictSchurAsymptoticConst * (n : ℝ) ^ 3 * (1 + r n) := by
  have hCpos : 0 < strictSchurAsymptoticConst := strictSchurAsymptoticConst_pos
  let r : ℤ → ℝ := fun n ↦
    if 1 ≤ n then
      ((strictSchurMultiplicity k n : ℝ) - strictSchurAsymptoticConst * (n : ℝ) ^ 3) /
        (strictSchurAsymptoticConst * (n : ℝ) ^ 3)
    else 0
  refine ⟨r, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have ho :=
      (Asymptotics.isLittleO_iff.mp (strictSchurMultiplicity_sub_cubic_isLittleO_nonneg hk))
        (mul_pos hε hCpos)
    filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℤ)] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hden_pos : 0 < strictSchurAsymptoticConst * (n : ℝ) ^ 3 := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hn_pos 3)] at hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
    simp only [r, hn1, ↓reduceIte]
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    linarith
  · intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hden_ne : strictSchurAsymptoticConst * (n : ℝ) ^ 3 ≠ 0 :=
      (mul_pos hCpos (pow_pos hn_pos 3)).ne'
    simp only [r, hn1, ↓reduceIte]
    field_simp
    ring

/-- Ratio convergence `M_k(n) / n^3 → C` as `n → ∞` for every fixed integer `0 ≤ k`. -/
theorem tendsto_strictSchurMultiplicity_div_cubic_nonneg {k : ℤ} (hk : 0 ≤ k) :
    Filter.Tendsto (fun n : ℤ ↦ (strictSchurMultiplicity k n : ℝ) / (n : ℝ) ^ 3)
      Filter.atTop (nhds strictSchurAsymptoticConst) := by
  obtain ⟨r, hr, hreq⟩ := strictSchurMultiplicity_asymptotic_nonneg hk
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp hr
  have hlin :
      Filter.Tendsto (fun n : ℤ ↦ strictSchurAsymptoticConst * (1 + r n))
        Filter.atTop (nhds (strictSchurAsymptoticConst * (1 + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add hr_tendsto)
  rw [add_zero, mul_one] at hlin
  refine hlin.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℤ)] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hpow_ne : (n : ℝ) ^ 3 ≠ 0 := (pow_pos hn_pos 3).ne'
  rw [hreq n hn1]
  field_simp

end

end Papers.arxiv_2604_04553.Int
