module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang and Lilu Zhao,
   "On additive complements in natural numbers", arXiv:2609.13900 (v1, 2026-09-12),
   https://arxiv.org/abs/2609.13900. Original paper copyright (c) 2026 Quan-Hui Yang and
   Lilu Zhao, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.Nat

/-!
# Preparations for Additive Complements with Bounded Ratio

This module formalizes Section 2 (*Preparations*) of Quan-Hui Yang and Lilu Zhao,
*On additive complements in natural numbers* (`arXiv:2609.13900v1`):

1. **Signed integer difference counts (`Set.signedDiffRepENat`, `Set.signedDiffRepCount`)**:
   extended (`ℕ∞`-valued) and natural-valued counts `d(t) = #{(a, b) ∈ A × B : b - a = t}` for
   `t : ℤ`, symmetry under negation, bridges to `Set.diffRepCount` on nonnegative and nonpositive
   integers, finiteness of the difference fiber under eventual sum-representation uniqueness, and
   the bound `d(t) ≤ 1` for `|t| ≥ n₀`.
2. **Difference-representation excess constant (`Set.signedDiffExcessSum`)**: the total excess
   `K = ∑_{t ∈ ℤ} max(d(t) - 1, 0)`, its finite-interval reduction over `(-n₀, n₀)`, finite-sum
   monotonicity bounds, `ℝ≥0∞`-valued finiteness `< ⊤` under eventual uniqueness and under the
   complement non-divergence hypothesis, and agreement with the `ℤ`-valued `tsum` of
   `max (d(t) - 1) 0`.
3. **Prefix sum of representations, discrete `liminf` attainment, upper-tail identity, and total
   representation defect (`E`)**: the lower bound `x - N₀ ≤ A(x) B(x)` from eventual positivity of
   `r(n)`, the affine prefix-sum formula `∑_{n = 0}^x r(n) = x + (1 + repDefectSum A B n₀)`, the
   rectangle decomposition `A(x) B(x) = x + (1 + repDefectSum A B n₀) + T(x)`, attainment of
   `L₀ = liminf_{k → ∞} (A(k) B(k) - k)` along a strictly increasing sequence `x_j ≥ n₀` with
   `T(x_j) = L₀ - (1 + repDefectSum A B n₀)`, and the series identity
   `∑' n : ℕ, |r(n) - 1| = E`.

## Main declarations

- `Set.signedDiffRepENat`, `Set.signedDiffRepENat_def`, `Set.signedDiffRepENat_empty_left`,
  `Set.signedDiffRepENat_empty_right`, `Set.signedDiffRepENat_neg_comm`,
  `Set.signedDiffRepENat_natCast`, `Set.signedDiffRepENat_neg_natCast`: extended signed difference
  representation counts and bridges to `Set.diffRepCount`.
- `Set.signedDiffRepCount`, `Set.signedDiffRepCount_def`, `Set.signedDiffRepCount_empty_left`,
  `Set.signedDiffRepCount_empty_right`,
  `Set.finite_signedDiffRepSet_of_eventually_sumRepCount_eq_one`,
  `Set.coe_signedDiffRepCount_eq_signedDiffRepENat`, `Set.signedDiffRepCount_le_one_of_le_abs`:
  natural-valued signed difference counts, fiber finiteness, and `≤ 1` bound for `|t| ≥ n₀`.
- `Set.signedDiffExcessSum`, `Set.signedDiffExcessSum_def`, `Set.signedDiffExcessSum_empty_left`,
  `Set.signedDiffExcessSum_empty_right`, `Set.summable_signedDiffRepCount_sub_one`,
  `Set.signedDiffExcessSum_eq_sum_Ioo`, `Set.sum_signedDiffRepCount_sub_one_le`,
  `Set.tsum_signedDiffRepENat_sub_one_eq_signedDiffExcessSum`,
  `Set.tsum_signedDiffRepENat_sub_one_lt_top_of_eventually_sumRepCount_eq_one`,
  `Set.summable_max_signedDiffRepCount_sub_one`, `Set.tsum_max_signedDiffRepCount_sub_one_eq`,
  `Set.tsum_signedDiffRepENat_sub_one_lt_top`: the finite difference-excess constant `K`.
- `Set.sub_le_natCount_mul_natCount_of_forall_ge`, `Set.sum_sumRepCount_eq_add_const`,
  `Set.natCount_mul_natCount_eq_add_upperTailCount`,
  `Set.exists_strictMono_excess_eq_liminf_and_upperTailCount`,
  `Set.summable_abs_repDefect_of_eventually_sumRepCount_eq_one`,
  `Set.tsum_abs_repDefect_eq_repDefectError`: representation-count prefix formula, discrete
  `liminf` sequence `x_j`, upper-tail identity, and defect error `E`.

## Source correspondence

Corresponds to Section 2 (*Preparations*, lines 143–187) of `arXiv:2609.13900v1`:

- Unnumbered display `A(x) B(x) ≥ x - N₀` (line 150):
  `Set.sub_le_natCount_mul_natCount_of_forall_ge`
- `\label{eq:uniqueness}` (lines 152–154): `Set.exists_eventually_sumRepCount_eq_one_and_tight_seq`
  (imported from `PaperLib.Combinatorics.Additive.AdditiveComplement`) and the first component of
  `Set.exists_strictMono_excess_eq_liminf_and_upperTailCount`
- `\label{eq:representation-count}` (lines 156–158): `Set.sum_sumRepCount_eq_add_const` (with
  explicit constant `m₀ = 1 + A.repDefectSum B n₀`)
- `\label{ABx}` and `L₀ = liminf_{x → +∞} (A(x) B(x) - x)` (lines 159–162):
  `Set.exists_strictMono_excess_eq_liminf_and_upperTailCount`
- `\label{eq:tail-bound}` and `A(x) B(x) = x + m₀ + T(x)` (lines 167–170; note minor clerical slips
  in intermediate prose on line 167 writing `\sum_{n=0}^x r(x)` and `x \geqslant x_0` for
  `\sum_{n=0}^x r(n)` and `x \geqslant n_0`):
  `Set.natCount_mul_natCount_eq_add_upperTailCount` and
  `Set.exists_strictMono_excess_eq_liminf_and_upperTailCount`
- Definition of `d(t)` (lines 173–175): `Set.signedDiffRepENat`, `Set.signedDiffRepCount`
- Section 2 Lemma `K := ∑_{t ∈ ℤ} max(d(t) - 1, 0) < +∞` and its proof `d(t) ≤ 1` for `|t| ≥ n₀`
  (lines 176–182): `Set.signedDiffRepCount_le_one_of_le_abs`, `Set.signedDiffExcessSum`,
  `Set.signedDiffExcessSum_eq_sum_Ioo`, `Set.tsum_max_signedDiffRepCount_sub_one_eq`,
  `Set.tsum_signedDiffRepENat_sub_one_lt_top_of_eventually_sumRepCount_eq_one`,
  `Set.tsum_signedDiffRepENat_sub_one_lt_top`
- Definition of `E := ∑_{n = 0}^{+∞} |r(n) - 1| = ∑_{n = 0}^{n₀ - 1} |r(n) - 1|` (lines 184–186;
  note minor clerical slip on line 185 writing `x_0 - 1` for `n_0 - 1`):
  `Set.summable_abs_repDefect_of_eventually_sumRepCount_eq_one`,
  `Set.tsum_abs_repDefect_eq_repDefectError`

-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2609_13900

open Set

/-! ### 1. Signed integer difference representation counts -/

section SignedDiffRep

/-- Extended number of ordered pairs `(a, b) ∈ A × B` with integer difference
`(b : ℤ) - (a : ℤ) = t`, taking values in `ℕ∞`. -/
noncomputable def signedDiffRepENat (A B : Set ℕ) (t : ℤ) : ℕ∞ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ (p.2 : ℤ) - (p.1 : ℤ) = t}.encard

/-- Definitional unfolding of `signedDiffRepENat`. -/
theorem signedDiffRepENat_def (A B : Set ℕ) (t : ℤ) :
    signedDiffRepENat A B t =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ (p.2 : ℤ) - (p.1 : ℤ) = t}.encard := rfl

/-- An empty left factor yields zero extended signed difference representations. -/
@[simp, grind =]
theorem signedDiffRepENat_empty_left (B : Set ℕ) (t : ℤ) :
    signedDiffRepENat ∅ B t = 0 := by
  simp [signedDiffRepENat_def]

/-- An empty right factor yields zero extended signed difference representations. -/
@[simp, grind =]
theorem signedDiffRepENat_empty_right (A : Set ℕ) (t : ℤ) :
    signedDiffRepENat A ∅ t = 0 := by
  simp [signedDiffRepENat_def]

/-- Negating the target difference swaps `A` and `B` in `signedDiffRepENat`. -/
theorem signedDiffRepENat_neg_comm (A B : Set ℕ) (t : ℤ) :
    signedDiffRepENat A B (-t) = signedDiffRepENat B A t := by
  rw [signedDiffRepENat_def, signedDiffRepENat_def, encard_ofPred, encard_ofPred]
  exact ENat.card_congr
    ⟨fun ⟨⟨a, b⟩, ha, hb, h⟩ ↦ ⟨(b, a), hb, ha, by omega⟩,
      fun ⟨⟨b, a⟩, hb, ha, h⟩ ↦ ⟨(a, b), ha, hb, by omega⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

/-- At a nonnegative integer `(n : ℤ)`, `signedDiffRepENat A B (n : ℤ)` agrees with
`B.diffRepCount A n`. -/
theorem signedDiffRepENat_natCast (A B : Set ℕ) (n : ℕ) :
    signedDiffRepENat A B (n : ℤ) = B.diffRepCount A n := by
  rw [signedDiffRepENat_def, diffRepCount_def, encard_ofPred, encard_ofPred]
  exact ENat.card_congr
    ⟨fun ⟨⟨a, b⟩, ha, hb, h⟩ ↦ ⟨(b, a), hb, ha, by omega⟩,
      fun ⟨⟨b, a⟩, hb, ha, h⟩ ↦ ⟨(a, b), ha, hb, by omega⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

/-- At a nonpositive integer `-(n : ℤ)`, `signedDiffRepENat A B (-(n : ℤ))` agrees with
`A.diffRepCount B n`. -/
theorem signedDiffRepENat_neg_natCast (A B : Set ℕ) (n : ℕ) :
    signedDiffRepENat A B (-(n : ℤ)) = A.diffRepCount B n := by
  rw [signedDiffRepENat_neg_comm, signedDiffRepENat_natCast]

/-- Natural-valued number of ordered pairs `(a, b) ∈ A × B` with integer difference
`(b : ℤ) - (a : ℤ) = t`. -/
noncomputable def signedDiffRepCount (A B : Set ℕ) (t : ℤ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ (p.2 : ℤ) - (p.1 : ℤ) = t}.ncard

/-- Definitional unfolding of `signedDiffRepCount`. -/
theorem signedDiffRepCount_def (A B : Set ℕ) (t : ℤ) :
    signedDiffRepCount A B t =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ (p.2 : ℤ) - (p.1 : ℤ) = t}.ncard := rfl

/-- An empty left factor yields zero signed difference representations. -/
@[simp, grind =]
theorem signedDiffRepCount_empty_left (B : Set ℕ) (t : ℤ) :
    signedDiffRepCount ∅ B t = 0 := by
  simp [signedDiffRepCount_def]

/-- An empty right factor yields zero signed difference representations. -/
@[simp, grind =]
theorem signedDiffRepCount_empty_right (A : Set ℕ) (t : ℤ) :
    signedDiffRepCount A ∅ t = 0 := by
  simp [signedDiffRepCount_def]

/-- Under eventual sum-representation uniqueness `A.sumRepCount B n = 1` for `n ≥ n₀`, every signed
difference fiber `{(a, b) ∈ A × B | (b : ℤ) - (a : ℤ) = t}` is finite. -/
theorem finite_signedDiffRepSet_of_eventually_sumRepCount_eq_one {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) (t : ℤ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ (p.2 : ℤ) - (p.1 : ℤ) = t}.Finite := by
  rw [← encard_lt_top_iff, ← signedDiffRepENat_def]
  rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
  · rw [signedDiffRepENat_natCast, diffRepCount_def, encard_lt_top_iff]
    exact finite_diffRepSet_of_eventually_sumRepCount_eq_one
      (fun m hm ↦ (sumRepCount_comm B A m).trans (huniq m hm)) n
  · rw [signedDiffRepENat_neg_natCast, diffRepCount_def, encard_lt_top_iff]
    exact finite_diffRepSet_of_eventually_sumRepCount_eq_one huniq n

/-- Under eventual sum-representation uniqueness, `(signedDiffRepCount A B t : ℕ∞)` equals
`signedDiffRepENat A B t` for every `t : ℤ`. -/
theorem coe_signedDiffRepCount_eq_signedDiffRepENat {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) (t : ℤ) :
    (signedDiffRepCount A B t : ℕ∞) = signedDiffRepENat A B t := by
  rw [signedDiffRepCount_def, signedDiffRepENat_def]
  exact (finite_signedDiffRepSet_of_eventually_sumRepCount_eq_one huniq t).cast_ncard_eq

/-- Under eventual sum-representation uniqueness `A.sumRepCount B n = 1` for `n ≥ n₀`, every
integer `t` with `(n₀ : ℤ) ≤ |t|` has at most one difference representation `(b : ℤ) - (a : ℤ) = t`
with `(a, b) ∈ A × B`. -/
theorem signedDiffRepCount_le_one_of_le_abs {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) {t : ℤ} (ht : (n₀ : ℤ) ≤ |t|) :
    signedDiffRepCount A B t ≤ 1 := by
  rw [← ENat.natCast_le_natCast, Nat.cast_one, coe_signedDiffRepCount_eq_signedDiffRepENat huniq t]
  rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
  · have hn : n₀ ≤ n := by
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) n)] at ht
      exact_mod_cast ht
    rw [signedDiffRepENat_natCast]
    exact (diffRepCount_le_one_of_eventually_sumRepCount_eq_one huniq hn).2
  · have hn : n₀ ≤ n := by
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) n)] at ht
      exact_mod_cast ht
    rw [signedDiffRepENat_neg_natCast]
    exact (diffRepCount_le_one_of_eventually_sumRepCount_eq_one huniq hn).1

end SignedDiffRep

/-! ### 2. Total difference-representation excess constant `K` -/

section SignedDiffExcess

/-- Total difference-representation excess `∑' t : ℤ, (signedDiffRepCount A B t - 1)`. -/
noncomputable def signedDiffExcessSum (A B : Set ℕ) : ℕ :=
  ∑' t : ℤ, (signedDiffRepCount A B t - 1)

/-- Definitional unfolding of `signedDiffExcessSum`. -/
theorem signedDiffExcessSum_def (A B : Set ℕ) :
    signedDiffExcessSum A B = ∑' t : ℤ, (signedDiffRepCount A B t - 1) := rfl

/-- An empty left factor has zero difference-representation excess. -/
@[simp, grind =]
theorem signedDiffExcessSum_empty_left (B : Set ℕ) :
    signedDiffExcessSum ∅ B = 0 := by
  simp [signedDiffExcessSum_def]

/-- An empty right factor has zero difference-representation excess. -/
@[simp, grind =]
theorem signedDiffExcessSum_empty_right (A : Set ℕ) :
    signedDiffExcessSum A ∅ = 0 := by
  simp [signedDiffExcessSum_def]

private lemma signedDiffRepCount_sub_one_eq_zero_of_notMem_Ioo {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) {t : ℤ}
    (ht : t ∉ Finset.Ioo (-(n₀ : ℤ)) (n₀ : ℤ)) :
    signedDiffRepCount A B t - 1 = 0 := by
  rw [Finset.mem_Ioo] at ht
  have habs : (n₀ : ℤ) ≤ |t| := by
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_neg h0]; omega
  have hle := signedDiffRepCount_le_one_of_le_abs huniq habs
  omega

/-- Under eventual sum-representation uniqueness, `fun t : ℤ ↦ signedDiffRepCount A B t - 1` has
finite support and is therefore summable. -/
theorem summable_signedDiffRepCount_sub_one {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) :
    Summable (fun t : ℤ ↦ signedDiffRepCount A B t - 1) :=
  summable_of_ne_finset_zero (s := Finset.Ioo (-(n₀ : ℤ)) (n₀ : ℤ)) fun _ ht ↦
    signedDiffRepCount_sub_one_eq_zero_of_notMem_Ioo huniq ht

/-- Under eventual sum-representation uniqueness `A.sumRepCount B n = 1` for `n ≥ n₀`,
`signedDiffExcessSum A B` reduces to the finite sum over `Finset.Ioo (-(n₀ : ℤ)) (n₀ : ℤ)`. -/
theorem signedDiffExcessSum_eq_sum_Ioo {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) :
    signedDiffExcessSum A B =
      ∑ t ∈ Finset.Ioo (-(n₀ : ℤ)) (n₀ : ℤ), (signedDiffRepCount A B t - 1) := by
  rw [signedDiffExcessSum_def]
  exact tsum_eq_sum fun _ ht ↦ signedDiffRepCount_sub_one_eq_zero_of_notMem_Ioo huniq ht

/-- Under eventual sum-representation uniqueness, every finite partial sum of
`signedDiffRepCount A B t - 1` is bounded above by `signedDiffExcessSum A B`. -/
theorem sum_signedDiffRepCount_sub_one_le {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) (S : Finset ℤ) :
    (∑ t ∈ S, (signedDiffRepCount A B t - 1)) ≤ signedDiffExcessSum A B := by
  rw [signedDiffExcessSum_eq_sum_Ioo huniq]
  refine Finset.sum_le_sum_of_ne_zero fun t _ hne ↦ ?_
  by_contra ht
  exact hne (signedDiffRepCount_sub_one_eq_zero_of_notMem_Ioo huniq ht)

/-- Under eventual sum-representation uniqueness, the `ℝ≥0∞`-valued series
`∑' t : ℤ, ((signedDiffRepENat A B t : ℝ≥0∞) - 1)` equals `(signedDiffExcessSum A B : ℝ≥0∞)`. -/
theorem tsum_signedDiffRepENat_sub_one_eq_signedDiffExcessSum {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) :
    (∑' t : ℤ, ((signedDiffRepENat A B t : ℝ≥0∞) - 1)) = (signedDiffExcessSum A B : ℝ≥0∞) := by
  have hterm : ∀ t : ℤ, ((signedDiffRepENat A B t : ℝ≥0∞) - 1) =
      ((signedDiffRepCount A B t - 1 : ℕ) : ℝ≥0∞) := fun t ↦ by
    rw [← coe_signedDiffRepCount_eq_signedDiffRepENat huniq t, ENat.toENNReal_coe]
    norm_cast
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.Ioo (-(n₀ : ℤ)) (n₀ : ℤ)) fun t ht ↦ by
      simp [signedDiffRepCount_sub_one_eq_zero_of_notMem_Ioo huniq ht]]
  rw [signedDiffExcessSum_eq_sum_Ioo huniq, Nat.cast_sum]

/-- Under eventual sum-representation uniqueness, the extended difference-excess series
`∑' t : ℤ, ((signedDiffRepENat A B t : ℝ≥0∞) - 1)` is finite (`< ⊤`). -/
theorem tsum_signedDiffRepENat_sub_one_lt_top_of_eventually_sumRepCount_eq_one {A B : Set ℕ}
    {n₀ : ℕ} (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) :
    (∑' t : ℤ, ((signedDiffRepENat A B t : ℝ≥0∞) - 1)) < ⊤ := by
  rw [tsum_signedDiffRepENat_sub_one_eq_signedDiffExcessSum huniq]
  exact ENNReal.natCast_lt_top _

/-- Under eventual sum-representation uniqueness, the `ℤ`-valued excess sequence
`fun t : ℤ ↦ max ((signedDiffRepCount A B t : ℤ) - 1) 0` is summable. -/
theorem summable_max_signedDiffRepCount_sub_one {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) :
    Summable (fun t : ℤ ↦ max ((signedDiffRepCount A B t : ℤ) - 1) 0) := by
  refine summable_of_ne_finset_zero (s := Finset.Ioo (-(n₀ : ℤ)) (n₀ : ℤ)) fun t ht ↦ ?_
  have h0 := signedDiffRepCount_sub_one_eq_zero_of_notMem_Ioo huniq ht
  omega

/-- Under eventual sum-representation uniqueness, the `ℤ`-valued series
`∑' t : ℤ, max ((signedDiffRepCount A B t : ℤ) - 1) 0` equals `(signedDiffExcessSum A B : ℤ)`. -/
theorem tsum_max_signedDiffRepCount_sub_one_eq {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) :
    (∑' t : ℤ, max ((signedDiffRepCount A B t : ℤ) - 1) 0) = (signedDiffExcessSum A B : ℤ) := by
  rw [tsum_eq_sum (s := Finset.Ioo (-(n₀ : ℤ)) (n₀ : ℤ)) fun t ht ↦ by
      have h0 := signedDiffRepCount_sub_one_eq_zero_of_notMem_Ioo huniq ht; omega]
  rw [signedDiffExcessSum_eq_sum_Ioo huniq, Nat.cast_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by omega

/-- If `A` and `B` are additive complements whose counting excess
`(A.realCount x * B.realCount x : ℝ) - x` fails to diverge to `+∞`, then the extended
difference-excess series `∑' t : ℤ, ((A.signedDiffRepENat B t : ℝ≥0∞) - 1)` is finite (`< ⊤`). -/
theorem tsum_signedDiffRepENat_sub_one_lt_top {A B : Set ℕ} (hAB : A.IsAdditiveComplement B)
    (hnot : ¬ Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) - x)
      Filter.atTop Filter.atTop) :
    (∑' t : ℤ, ((signedDiffRepENat A B t : ℝ≥0∞) - 1)) < ⊤ := by
  obtain ⟨_, _, huniq, _⟩ := exists_eventually_sumRepCount_eq_one_and_tight_seq hAB hnot
  exact tsum_signedDiffRepENat_sub_one_lt_top_of_eventually_sumRepCount_eq_one huniq

end SignedDiffExcess

/-! ### 3. Prefix sum of representations, discrete `liminf` attainment, and defect error `E` -/

section Preparations

/-- If every `n ≥ N₀` has at least one sum representation in `A + B`, then for every `x ≥ N₀` the
product of counting functions satisfies `(x : ℤ) - N₀ ≤ A.natCount x * B.natCount x`. -/
theorem sub_le_natCount_mul_natCount_of_forall_ge {A B : Set ℕ} {N₀ x : ℕ}
    (hrep : ∀ n ≥ N₀, 1 ≤ A.sumRepCount B n) (hx : N₀ ≤ x) :
    (x : ℤ) - N₀ ≤ (A.natCount x * B.natCount x : ℤ) := by
  have hrect := natCount_mul_natCount_eq_sum_add_upperTailCount A B x
  have h1 : x + 1 - N₀ ≤ ∑ n ∈ Finset.Ico N₀ (x + 1), A.sumRepCount B n := by
    calc x + 1 - N₀
        = ∑ _n ∈ Finset.Ico N₀ (x + 1), 1 := by simp
      _ ≤ ∑ n ∈ Finset.Ico N₀ (x + 1), A.sumRepCount B n :=
          Finset.sum_le_sum fun n hn ↦ hrep n (Finset.mem_Ico.mp hn).1
  have h2 : ∑ n ∈ Finset.Ico N₀ (x + 1), A.sumRepCount B n ≤
      ∑ n ∈ Finset.range (x + 1), A.sumRepCount B n :=
    Finset.sum_le_sum_of_subset fun n hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
  omega

/-- Under eventual sum-representation uniqueness `A.sumRepCount B n = 1` for `n ≥ n₀`, the prefix
sum of `A.sumRepCount B n` up to `x ≥ n₀` equals `x + (1 + A.repDefectSum B n₀)`. -/
theorem sum_sumRepCount_eq_add_const {A B : Set ℕ} {n₀ x : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) (hx : n₀ ≤ x) :
    (∑ n ∈ Finset.range (x + 1), (A.sumRepCount B n : ℤ)) =
      (x : ℤ) + (1 + A.repDefectSum B n₀) := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · have hsum : ∑ n ∈ Finset.range (x + 1), (A.sumRepCount B n : ℤ) =
        ∑ _n ∈ Finset.range (x + 1), (1 : ℤ) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [huniq n (Nat.zero_le n)]; rfl
    rw [hsum, repDefectSum_def]
    simp
  · have h := sum_sumRepCount_eq_of_eventually_eq_one (N := x) hn₀ huniq (by omega)
    omega

/-- Under eventual sum-representation uniqueness `A.sumRepCount B n = 1` for `n ≥ n₀`, for every
`x ≥ n₀` the rectangle identity reduces to
`A.natCount x * B.natCount x = x + (1 + A.repDefectSum B n₀) + A.upperTailCount B x`. -/
theorem natCount_mul_natCount_eq_add_upperTailCount {A B : Set ℕ} {n₀ x : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) (hx : n₀ ≤ x) :
    (A.natCount x * B.natCount x : ℤ) =
      (x : ℤ) + (1 + A.repDefectSum B n₀) + A.upperTailCount B x := by
  have hrect : (A.natCount x * B.natCount x : ℤ) =
      (∑ n ∈ Finset.range (x + 1), (A.sumRepCount B n : ℤ)) + A.upperTailCount B x := by
    exact_mod_cast natCount_mul_natCount_eq_sum_add_upperTailCount A B x
  rw [hrect, sum_sumRepCount_eq_add_const huniq hx]

/-- If `A` and `B` are additive complements whose real counting excess
`(A.realCount x * B.realCount x : ℝ) - x` fails to diverge to `+∞`, then there exists `n₀ ≥ 1`
such that `A.sumRepCount B n = 1` for all `n ≥ n₀`, the discrete excess sequence
`k ↦ (A.natCount k * B.natCount k : ℤ) - k` is bounded below eventually and cobounded (frequently
bounded above) along `Filter.atTop`, and its integer `Filter.liminf` is attained along a strictly
increasing sequence `x : ℕ → ℕ` with `x j ≥ n₀` and constant upper-tail count
`A.upperTailCount B (x j) = liminf - (1 + A.repDefectSum B n₀)`. -/
theorem exists_strictMono_excess_eq_liminf_and_upperTailCount {A B : Set ℕ}
    (hAB : A.IsAdditiveComplement B)
    (hnot : ¬ Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) - x)
      Filter.atTop Filter.atTop) :
    ∃ n₀ ≥ 1, (∀ n ≥ n₀, A.sumRepCount B n = 1) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun k : ℕ ↦ (A.natCount k * B.natCount k : ℤ) - k) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
        (fun k : ℕ ↦ (A.natCount k * B.natCount k : ℤ) - k) ∧
      ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ j, n₀ ≤ x j) ∧
        (∀ j, (A.natCount (x j) * B.natCount (x j) : ℤ) - x j =
          Filter.liminf (fun k : ℕ ↦ (A.natCount k * B.natCount k : ℤ) - k) Filter.atTop) ∧
        (∀ j, (A.upperTailCount B (x j) : ℤ) =
          Filter.liminf (fun k : ℕ ↦ (A.natCount k * B.natCount k : ℤ) - k) Filter.atTop -
            (1 + A.repDefectSum B n₀)) := by
  obtain ⟨n₀, hn₀, huniq, X, M, hX_strict, hX_abs, _⟩ :=
    exists_eventually_sumRepCount_eq_one_and_tight_seq hAB hnot
  let u : ℕ → ℤ := fun k ↦ (A.natCount k * B.natCount k : ℤ) - k
  have hev_lb : ∀ᶠ k in Filter.atTop, (-(n₀ : ℤ)) ≤ u k := by
    rw [Filter.eventually_atTop]
    refine ⟨n₀, fun k hk ↦ ?_⟩
    have hle := sub_le_natCount_mul_natCount_of_forall_ge
      (fun n hn ↦ by rw [huniq n hn]) hk
    dsimp only [u]; omega
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.isBoundedUnder_of_eventually_ge hev_lb
  have hfreq_ub : ∃ᶠ k in Filter.atTop, u k ≤ (M : ℤ) := by
    rw [Filter.frequently_atTop]
    exact fun K ↦ ⟨X K, hX_strict.id_le K, (abs_le.mp (hX_abs K)).2⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.IsCoboundedUnder.of_frequently_le hfreq_ub
  let S : Set ℤ := {a : ℤ | ∀ᶠ k in Filter.atTop, a ≤ u k}
  have hS_ne : S.Nonempty := ⟨-(n₀ : ℤ), hev_lb⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(M : ℤ), fun a ha ↦ ?_⟩
    obtain ⟨k, hkM, hka⟩ := (hfreq_ub.and_eventually ha).exists
    exact hka.trans hkM
  let L₀ : ℤ := Filter.liminf u Filter.atTop
  have hL₀_eq : L₀ = sSup S := Filter.liminf_eq
  have hev_L₀ : ∀ᶠ k in Filter.atTop, L₀ ≤ u k := by
    rw [hL₀_eq]
    exact Int.csSup_mem hS_ne hS_bdd
  have hnot_succ : ¬ ∀ᶠ k in Filter.atTop, L₀ + 1 ≤ u k := fun hmem ↦ by
    have hle : L₀ + 1 ≤ L₀ := hL₀_eq ▸ le_csSup hS_bdd hmem
    omega
  have hfreq_le : ∃ᶠ k in Filter.atTop, u k ≤ L₀ := by
    rw [Filter.not_eventually] at hnot_succ
    exact hnot_succ.mono fun k hk ↦ by omega
  have hfreq_eq : ∃ᶠ k in Filter.atTop, u k = L₀ :=
    (hfreq_le.and_eventually hev_L₀).mono fun k ⟨h1, h2⟩ ↦ le_antisymm h1 h2
  have hex : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ u k = L₀ := Filter.frequently_atTop.mp hfreq_eq
  choose nextk hnextk_ge hnextk_eq using hex
  let x : ℕ → ℕ := Nat.rec (nextk n₀) (fun _ prev ↦ nextk (prev + 1))
  have hx_strict : StrictMono x :=
    strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hnextk_ge (x j + 1))
  have hx_ge : ∀ j, n₀ ≤ x j := fun j ↦ by
    induction j with
    | zero => exact hnextk_ge n₀
    | succ j ih => exact ih.trans (Nat.le_of_lt (hx_strict (Nat.lt_succ_self j)))
  have hx_eq : ∀ j, u (x j) = L₀ := fun j ↦ by
    cases j with
    | zero => exact hnextk_eq n₀
    | succ j => exact hnextk_eq (x j + 1)
  refine ⟨n₀, hn₀, huniq, hbdd, hcobdd, x, hx_strict, hx_ge, hx_eq, fun j ↦ ?_⟩
  have hrect := natCount_mul_natCount_eq_add_upperTailCount huniq (hx_ge j)
  have hxj := hx_eq j
  dsimp only [u, L₀] at hxj ⊢
  linarith

/-- Under eventual sum-representation uniqueness `A.sumRepCount B n = 1` for `n ≥ n₀`, the absolute
representation-defect sequence `n ↦ |A.repDefect B n|` has finite support and is summable. -/
theorem summable_abs_repDefect_of_eventually_sumRepCount_eq_one {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) :
    Summable (fun n : ℕ ↦ |A.repDefect B n|) := by
  refine summable_of_ne_finset_zero (s := Finset.range n₀) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [repDefect_def, huniq n hn]
  simp

/-- Under eventual sum-representation uniqueness `A.sumRepCount B n = 1` for `n ≥ n₀`, the series
`∑' n : ℕ, |A.repDefect B n|` equals `(A.repDefectError B n₀ : ℤ)`. -/
theorem tsum_abs_repDefect_eq_repDefectError {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) :
    (∑' n : ℕ, |A.repDefect B n|) = (A.repDefectError B n₀ : ℤ) := by
  rw [tsum_eq_sum (s := Finset.range n₀) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      rw [repDefect_def, huniq n hn]
      simp]
  rw [repDefectError_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun n _ ↦ (Int.natCast_natAbs _).symm

end Preparations

end Papers.arxiv_2609_13900
