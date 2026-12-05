module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Huixi Li, Junfeng Li, Wei Niu,
   Xiamiao Zhao, "Adjacent comparison bounds and extremal sets for Ruzsa numbers",
   arXiv:2606.11069, https://arxiv.org/abs/2606.11069. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2606_11069.Comparison
public import Papers.arxiv_2606_11069.ExtremalSize

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Extremal Family Counting Bounds, Affine Orbits, and Attainment of Multiplicity Two

This module formalizes, under standard Lean axioms, the counting estimates, orbit-stabilizer
lower bounds, open monotonicity and multiplicity problems, and multiplicity-two attainment theorem
for the family $\mathscr{A}_m$ of extremal modular Ruzsa bases in $\mathbb{Z}_m$:

1. **Eventual monotonicity problem**: `MonotoneExtremalFamilyProblem` asking whether
   `#(extremalBases m) ≤ #(extremalBases (m + 1))` eventually holds.
2. **Translation orbits, binomial partial sums, and logarithmic bounds**: `translationStabilizer`,
   `translationOrbit`, exact orbit-stabilizer identity, `#(translationStabilizer A) ≤ #A`,
   binomial entropy bound `∑ j ≤ K, (m.choose j : ℝ) ≤ (Real.exp 1 * m / K) ^ K`, two-sided bounds
   on `Real.log #(extremalBases m)`, unboundedness, and infinitely-often strict growth.
3. **Invertible affine orbits and totient lower bounds**: `affineAction`, `affineStabilizer`,
   `affineOrbit`, exact `(ZMod m)ˣ × ZMod m` orbit-stabilizer identity, and totient lower bounds.
4. **Minimum extremal basis size and multiplicity attainment**: `minExtremalBasisCard` (with `sInf`
   bridge), `MinExtremalCardDropsProblem`, and `AttainsAllMultiplicitiesFromTwoProblem` (with top
   endpoint reduction).
5. **Attainment of multiplicity two**: `4 * m - 3 * #A ≤ #A ^ 2` when multiplicity `2` is avoided,
   `Filter.limsup` boundedness guard in `[0, 192]`, and eventual attainment of `2` when
   `limsup (#(A j) ^ 2 / m j) < 4`.

## Main declarations

* `Papers.arxiv_2606_11069.MonotoneExtremalFamilyProblem`
* `Papers.arxiv_2606_11069.translationStabilizer`, `Papers.arxiv_2606_11069.translationOrbit`,
  `Papers.arxiv_2606_11069.card_translationStabilizer_le_card`,
  `Papers.arxiv_2606_11069.mul_le_card_extremalBases_mul_card_translationStabilizer`,
  `Papers.arxiv_2606_11069.div_card_le_card_extremalBases`
* `Papers.arxiv_2606_11069.sum_choose_le_exp_mul_div_pow`,
  `Papers.arxiv_2606_11069.card_extremalBases_le_sum_choose`,
  `Papers.arxiv_2606_11069.half_log_sub_le_log_card_extremalBases`,
  `Papers.arxiv_2606_11069.exists_log_card_extremalBases_upper_bound`,
  `Papers.arxiv_2606_11069.log_card_extremalBases_bounds`,
  `Papers.arxiv_2606_11069.tendsto_card_extremalBases_atTop`,
  `Papers.arxiv_2606_11069.frequently_card_extremalBases_lt_succ`
* `Papers.arxiv_2606_11069.affineAction`, `Papers.arxiv_2606_11069.affineStabilizer`,
  `Papers.arxiv_2606_11069.affineOrbit`,
  `Papers.arxiv_2606_11069.mul_totient_le_card_extremalBases_mul_card_affineStabilizer`,
  `Papers.arxiv_2606_11069.mul_totient_div_card_affineStabilizer_le`,
  `Papers.arxiv_2606_11069.totient_div_191_mul_le_card_extremalBases`,
  `Papers.arxiv_2606_11069.frequently_totient_div_191_mul_le_card_extremalBases`
* `Papers.arxiv_2606_11069.minExtremalBasisCard`,
  `Papers.arxiv_2606_11069.MinExtremalCardDropsProblem`,
  `Papers.arxiv_2606_11069.AttainsAllMultiplicitiesFromTwoProblem`
* `Papers.arxiv_2606_11069.four_mul_sub_three_mul_card_le_card_sq_of_forall_ne_two`,
  `Papers.arxiv_2606_11069.isBoundedUnder_extremal_density_seq`,
  `Papers.arxiv_2606_11069.eventually_exists_addConvolution_eq_two_of_limsup_lt_four`

## Source correspondence

From `Version-2-revisited.tex` (`arXiv:2606.11069`):
* Section 5, Problem 5.5 (`\label{probl:5}`, lines 1125–1131):
  `MonotoneExtremalFamilyProblem`, `monotoneExtremalFamilyProblem_def`,
  `monotoneExtremalFamilyProblem_iff`.
* Section 5, Proposition 5.3 (`\label{pro-prob-new-1}`, lines 1134–1222):
  `translationStabilizer`, `translationOrbit`,
  `card_translationOrbit_mul_card_translationStabilizer`, `card_translationStabilizer_le_card`,
  `mul_le_card_extremalBases_mul_card_translationStabilizer`, `div_card_le_card_extremalBases`,
  `card_extremalBases_le_sum_choose`, `sum_choose_le_exp_mul_div_pow`,
  `sqrt_div_191_le_card_extremalBases`, `half_log_sub_le_log_card_extremalBases`,
  `exists_log_card_extremalBases_upper_bound`, `log_card_extremalBases_bounds`,
  `tendsto_card_extremalBases_atTop`, `frequently_card_extremalBases_lt_succ`.
* Section 5, Remark 5.1 (`\label{rem-affine}`, lines 1224–1246):
  `affineAction`, `affineStabilizer`, `affineOrbit`,
  `card_affineOrbit_mul_card_affineStabilizer`,
  `mul_totient_le_card_extremalBases_mul_card_affineStabilizer`,
  `mul_totient_div_card_affineStabilizer_le`, `totient_div_191_mul_le_card_extremalBases`,
  `frequently_totient_div_191_mul_le_card_extremalBases`.
* Section 5, Problem 5.6 (`\label{probl:6}`, lines 1250–1255):
  `minExtremalBasisCard`, `minExtremalBasisCard_eq_sInf`, `MinExtremalCardDropsProblem`,
  `minExtremalCardDropsProblem_def`, `minExtremalCardDropsProblem_iff`.
* Section 5, Problem 5.7 (`\label{probl:7}`, lines 1257–1259) and unlabelled endpoint remark
  (lines 1261–1267):
  `AttainsAllMultiplicitiesFromTwoProblem`, `attainsAllMultiplicitiesFromTwoProblem_def`,
  `attainsAllMultiplicitiesFromTwoProblem_iff`, `attainsAllMultiplicitiesFromTwoProblem_iff_lt`.
* Section 5, Proposition 5.4 (`\label{pro-value-2}`, lines 1269–1293):
  `four_mul_sub_three_mul_card_le_card_sq_of_forall_ne_two`,
  `isBoundedUnder_extremal_density_seq`,
  `eventually_exists_addConvolution_eq_two_of_limsup_lt_four`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2606_11069

/-! ### 1. Eventual Monotonicity Problem for `extremalBases` -/

/-- Open problem asking whether the number `#(extremalBases m)` of extremal Ruzsa bases in
`ZMod m` is eventually non-decreasing in `m`, i.e., `#(extremalBases m) ≤ #(extremalBases (m + 1))`
for all sufficiently large `m`. -/
@[expose] def MonotoneExtremalFamilyProblem : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m], #(extremalBases m) ≤ #(extremalBases (m + 1))

/-- Definitional unfolding of `MonotoneExtremalFamilyProblem`. -/
theorem monotoneExtremalFamilyProblem_def :
    MonotoneExtremalFamilyProblem =
      ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m], #(extremalBases m) ≤ #(extremalBases (m + 1)) :=
  rfl

/-- Explicit threshold characterization of `MonotoneExtremalFamilyProblem`. -/
theorem monotoneExtremalFamilyProblem_iff :
    MonotoneExtremalFamilyProblem ↔
      ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ [NeZero m], #(extremalBases m) ≤ #(extremalBases (m + 1)) :=
  Filter.eventually_atTop

/-! ### 2. Translation Stabilizers, Binomial Sums, and Bounds on `log #(extremalBases m)` -/

/-- The additive translation stabilizer $\mathrm{Stab}(\mathcal{A}) = \{h \in \mathbb{Z}_m :
h + \mathcal{A} = \mathcal{A}\}$ of a finite subset `A ⊆ ZMod m`. -/
@[expose] def translationStabilizer {m : ℕ} [NeZero m] (A : Finset (ZMod m)) : Finset (ZMod m) :=
  Finset.univ.filter fun h : ZMod m ↦ h +ᵥ A = A

/-- Definitional unfolding of `translationStabilizer`. -/
theorem translationStabilizer_def {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    translationStabilizer A = Finset.univ.filter fun h : ZMod m ↦ h +ᵥ A = A :=
  rfl

@[simp, grind =]
theorem mem_translationStabilizer {m : ℕ} [NeZero m] {A : Finset (ZMod m)} {h : ZMod m} :
    h ∈ translationStabilizer A ↔ h +ᵥ A = A := by
  simp [translationStabilizer_def]

/-- Zero always belongs to `translationStabilizer A`. -/
theorem zero_mem_translationStabilizer {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    (0 : ZMod m) ∈ translationStabilizer A := by simp

/-- The translation stabilizer of any subset `A ⊆ ZMod m` is nonempty. -/
theorem translationStabilizer_nonempty {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    (translationStabilizer A).Nonempty :=
  ⟨0, zero_mem_translationStabilizer A⟩

/-- The translation stabilizer of any subset `A ⊆ ZMod m` has positive cardinality. -/
theorem card_translationStabilizer_pos {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    0 < #(translationStabilizer A) :=
  Finset.card_pos.mpr (translationStabilizer_nonempty A)

/-- For any nonempty subset `A ⊆ ZMod m`, `#(translationStabilizer A) ≤ #A` since `h ↦ h + a₀`
injects `translationStabilizer A` into `A` for any fixed `a₀ ∈ A`. -/
theorem card_translationStabilizer_le_card {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A.Nonempty) : #(translationStabilizer A) ≤ #A := by
  obtain ⟨a₀, ha₀⟩ := hA
  refine Finset.card_le_card_of_injOn (fun h ↦ h + a₀) ?_ fun _ _ _ _ ↦ add_right_cancel
  intro h hh
  have hstab : h +ᵥ A = A := mem_translationStabilizer.mp (Finset.mem_coe.mp hh)
  have hmem : h +ᵥ a₀ ∈ h +ᵥ A := Finset.mem_vadd_finset.mpr ⟨a₀, ha₀, rfl⟩
  rwa [hstab, vadd_eq_add] at hmem

/-- The family of additive translates `{h +ᵥ A | h : ZMod m}` of `A ⊆ ZMod m`. -/
@[expose] def translationOrbit {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    Finset (Finset (ZMod m)) :=
  Finset.univ.image fun h : ZMod m ↦ h +ᵥ A

/-- Definitional unfolding of `translationOrbit`. -/
theorem translationOrbit_def {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    translationOrbit A = Finset.univ.image fun h : ZMod m ↦ h +ᵥ A :=
  rfl

@[simp, grind =]
theorem mem_translationOrbit {m : ℕ} [NeZero m] {A B : Finset (ZMod m)} :
    B ∈ translationOrbit A ↔ ∃ h : ZMod m, h +ᵥ A = B := by
  simp [translationOrbit_def]

private lemma card_filter_vadd_eq_card_translationStabilizer {m : ℕ} [NeZero m]
    (A : Finset (ZMod m)) (h₀ : ZMod m) :
    #{h : ZMod m | h +ᵥ A = h₀ +ᵥ A} = #(translationStabilizer A) := by
  refine Finset.card_nbij' (fun h ↦ h - h₀) (fun k ↦ k + h₀) ?_ ?_
    (fun h _ ↦ sub_add_cancel h h₀) (fun k _ ↦ add_sub_cancel_right k h₀)
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_translationStabilizer] at hh ⊢
    rw [sub_eq_neg_add, add_vadd, hh, ← add_vadd, neg_add_cancel, zero_vadd]
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_translationStabilizer] at hk ⊢
    rw [add_comm, add_vadd, hk]

/-- Orbit-stabilizer identity for additive translates in `ZMod m`:
`#(translationOrbit A) * #(translationStabilizer A) = m`. -/
theorem card_translationOrbit_mul_card_translationStabilizer {m : ℕ} [NeZero m]
    (A : Finset (ZMod m)) : #(translationOrbit A) * #(translationStabilizer A) = m := by
  have hfib :
      ∀ B ∈ Finset.univ.image (fun h : ZMod m ↦ h +ᵥ A),
        #{h ∈ (Finset.univ : Finset (ZMod m)) | h +ᵥ A = B} = #(translationStabilizer A) := by
    intro B hB
    obtain ⟨h₀, _, rfl⟩ := Finset.mem_image.mp hB
    exact card_filter_vadd_eq_card_translationStabilizer A h₀
  calc
    #(translationOrbit A) * #(translationStabilizer A)
      = ∑ _B ∈ Finset.univ.image (fun h : ZMod m ↦ h +ᵥ A), #(translationStabilizer A) := by
          rw [translationOrbit_def, Finset.sum_const, smul_eq_mul]
    _ = ∑ B ∈ Finset.univ.image (fun h : ZMod m ↦ h +ᵥ A),
          #{h ∈ (Finset.univ : Finset (ZMod m)) | h +ᵥ A = B} :=
          Finset.sum_congr rfl fun B hB ↦ (hfib B hB).symm
    _ = #(Finset.univ : Finset (ZMod m)) :=
          (Finset.card_eq_sum_card_image (fun h : ZMod m ↦ h +ᵥ A) Finset.univ).symm
    _ = m := by simp [ZMod.card]

/-- Real division form of the number of distinct translates of `A ⊆ ZMod m`:
`(#(translationOrbit A) : ℝ) = m / #(translationStabilizer A)`. -/
theorem card_translationOrbit_eq_div {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    (#(translationOrbit A) : ℝ) = (m : ℝ) / (#(translationStabilizer A) : ℝ) := by
  have hpos : (0 : ℝ) < #(translationStabilizer A) :=
    Nat.cast_pos.mpr (card_translationStabilizer_pos A)
  rw [eq_div_iff hpos.ne']
  exact_mod_cast card_translationOrbit_mul_card_translationStabilizer A

/-- For any `A ∈ extremalBases m`, all additive translates of `A` lie in `extremalBases m`. -/
theorem translationOrbit_subset_extremalBases {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) : translationOrbit A ⊆ extremalBases m := by
  intro B hB
  obtain ⟨h, rfl⟩ := mem_translationOrbit.mp hB
  exact vadd_mem_extremalBases hA h

/-- Orbit-stabilizer lower bound on `#(extremalBases m)` from additive translations:
`m ≤ #(extremalBases m) * #(translationStabilizer A)` for every `A ∈ extremalBases m`. -/
theorem mul_le_card_extremalBases_mul_card_translationStabilizer {m : ℕ} [NeZero m]
    {A : Finset (ZMod m)} (hA : A ∈ extremalBases m) :
    m ≤ #(extremalBases m) * #(translationStabilizer A) := by
  calc
    m = #(translationOrbit A) * #(translationStabilizer A) :=
        (card_translationOrbit_mul_card_translationStabilizer A).symm
    _ ≤ #(extremalBases m) * #(translationStabilizer A) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card (translationOrbit_subset_extremalBases hA))

/-- Translation lower bound `(m : ℝ) / (#A : ℝ) ≤ #(extremalBases m)` for every extremal Ruzsa
basis `A ∈ extremalBases m`. -/
theorem div_card_le_card_extremalBases {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) : (m : ℝ) / (#A : ℝ) ≤ #(extremalBases m) := by
  have hne : A.Nonempty := nonempty_of_mem_extremalBases hA
  rw [div_le_iff₀ (Nat.cast_pos.mpr hne.card_pos)]
  exact_mod_cast (mul_le_card_extremalBases_mul_card_translationStabilizer hA).trans
    (Nat.mul_le_mul_left _ (card_translationStabilizer_le_card hne))

/-- Binomial partial-sum upper bound: for `0 < K ≤ m`,
`∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) ≤ (Real.exp 1 * m / K) ^ K`. -/
theorem sum_choose_le_exp_mul_div_pow {m K : ℕ} (hK : 0 < K) (hKm : K ≤ m) :
    (∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ)) ≤
      (Real.exp 1 * (m : ℝ) / (K : ℝ)) ^ K := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hK hKm)
  let x : ℝ := (K : ℝ) / (m : ℝ)
  have hx_pos : 0 < x := div_pos hK_pos hm_pos
  have hx_le_one : x ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hKm)
  have hmul_le : (∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ)) * x ^ K ≤ (Real.exp 1) ^ K := by
    calc
      (∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ)) * x ^ K
        = ∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) * x ^ K := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) * x ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hx_pos.le hx_le_one
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * x ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hKm 1))
            fun j _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx_pos.le j)
      _ = (x + 1) ^ m := by
          rw [add_pow x 1 m]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (Real.exp x) ^ m := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) m
      _ = Real.exp ((m : ℝ) * x) := (Real.exp_nat_mul x m).symm
      _ = Real.exp (K : ℝ) := by congr 1; dsimp [x]; field_simp [hm_pos.ne']
      _ = (Real.exp 1) ^ K := by rw [← Real.exp_nat_mul, mul_one]
  have hquot : (Real.exp 1) ^ K / x ^ K = (Real.exp 1 * (m : ℝ) / (K : ℝ)) ^ K := by
    rw [← div_pow]; congr 1; dsimp [x]; field_simp [hK_pos.ne', hm_pos.ne']
  rwa [← hquot, le_div_iff₀ (pow_pos hx_pos K)]

/-- Subset-size counting bound: if every extremal Ruzsa basis `A ∈ extremalBases m` has cardinality
at most `K`, then `#(extremalBases m) ≤ ∑ j ∈ Finset.range (K + 1), m.choose j`. -/
theorem card_extremalBases_le_sum_choose {m K : ℕ} [NeZero m]
    (hK : ∀ A ∈ extremalBases m, #A ≤ K) :
    #(extremalBases m) ≤ ∑ j ∈ Finset.range (K + 1), m.choose j := by
  rw [Finset.card_eq_sum_card_fiberwise
    (fun A hA ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hK A hA)))]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsub : ({A ∈ extremalBases m | #A = j} : Finset (Finset (ZMod m))) ⊆
      (Finset.univ : Finset (ZMod m)).powersetCard j := fun A hA ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, (Finset.mem_filter.mp hA).2⟩
  exact (Finset.card_le_card hsub).trans_eq
    ((Finset.card_powersetCard j Finset.univ).trans (by simp [ZMod.card]))

/-- Square-root cardinality lower bound `√(m / 191) ≤ #(extremalBases m)` for all sufficiently
large moduli `m`. -/
theorem sqrt_div_191_le_card_extremalBases :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m],
      Real.sqrt ((m : ℝ) / 191) ≤ #(extremalBases m) := by
  filter_upwards [card_le_sqrt_191_mul] with m hm _
  obtain ⟨A, hA⟩ := extremalBases_nonempty m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (nonempty_of_mem_extremalBases hA).card_pos
  have hsqrt_pos : 0 < Real.sqrt (191 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hident : Real.sqrt ((m : ℝ) / 191) = (m : ℝ) / Real.sqrt (191 * (m : ℝ)) := by
    rw [eq_div_iff hsqrt_pos.ne', ← Real.sqrt_mul (by positivity)]
    have hmul : (m : ℝ) / 191 * (191 * (m : ℝ)) = (m : ℝ) ^ 2 := by ring
    rw [hmul, Real.sqrt_sq hm_pos.le]
  exact hident.trans_le ((div_le_div_of_nonneg_left hm_pos.le hA_pos (hm hA)).trans
    (div_card_le_card_extremalBases hA))

/-- Asymptotic logarithmic lower bound
`(1 / 2) * log m - (1 / 2) * log 191 ≤ log #(extremalBases m)` for all sufficiently large `m`. -/
theorem half_log_sub_le_log_card_extremalBases :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m],
      (1 / 2 : ℝ) * Real.log m - (1 / 2 : ℝ) * Real.log 191 ≤ Real.log #(extremalBases m) := by
  filter_upwards [sqrt_div_191_le_card_extremalBases] with m hm _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) / 191) := Real.sqrt_pos.mpr (by positivity)
  have hlog := Real.log_le_log hsqrt_pos hm
  rw [Real.log_sqrt (by positivity), Real.log_div hm_pos.ne' (by norm_num)] at hlog
  linarith

/-- Asymptotic logarithmic upper bound on `#(extremalBases m)`: there exists `C : ℝ` such that for
all sufficiently large `m`,
`log #(extremalBases m) ≤ √(191 * m) * log (e * √(m / 191)) + C * log m`. -/
theorem exists_log_card_extremalBases_upper_bound :
    ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m],
      Real.log #(extremalBases m) ≤
        Real.sqrt (191 * (m : ℝ)) * Real.log (Real.exp 1 * Real.sqrt ((m : ℝ) / 191)) +
          C * Real.log m := by
  refine ⟨3 / 2, ?_⟩
  filter_upwards [card_le_sqrt_191_mul, Filter.eventually_ge_atTop 1000,
    Filter.eventually_ge_atTop ⌈Real.exp 1⌉₊] with m hm_ub hm1000 hm_exp _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm1000_real : (1000 : ℝ) ≤ m := by exact_mod_cast hm1000
  let S : ℝ := Real.sqrt (191 * (m : ℝ))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  let K : ℕ := ⌈S⌉₊
  have hK_pos : 0 < K := Nat.ceil_pos.mpr hS_pos
  have hS_le_K : S ≤ (K : ℝ) := Nat.le_ceil S
  have hK_lt_S1 : (K : ℝ) < S + 1 := Nat.ceil_lt_add_one hS_pos.le
  have hS_lt_pred : S < (m : ℝ) - 1 := by
    have hsq : S ^ 2 < ((m : ℝ) - 1) ^ 2 := by
      have hS2 : S ^ 2 = 191 * (m : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith
    calc
      S = Real.sqrt (S ^ 2) := (Real.sqrt_sq hS_pos.le).symm
      _ < Real.sqrt (((m : ℝ) - 1) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg S) hsq
      _ = (m : ℝ) - 1 := Real.sqrt_sq (by linarith)
  have hKm : K ≤ m := by
    have hK_lt_m : (K : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast hK_lt_m.le
  have hA_le_K : ∀ A ∈ extremalBases m, #A ≤ K := fun A hA ↦ by
    exact_mod_cast (hm_ub hA).trans hS_le_K
  have hcard_pos : (0 : ℝ) < #(extremalBases m) :=
    Nat.cast_pos.mpr (extremalBases_nonempty m).card_pos
  have hcard_le_pow : (#(extremalBases m) : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (K : ℝ)) ^ K := by
    calc
      (#(extremalBases m) : ℝ) ≤ ((∑ j ∈ Finset.range (K + 1), m.choose j : ℕ) : ℝ) := by
          exact_mod_cast card_extremalBases_le_sum_choose hA_le_K
      _ = ∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) := Nat.cast_sum _ _
      _ ≤ (Real.exp 1 * (m : ℝ) / (K : ℝ)) ^ K := sum_choose_le_exp_mul_div_pow hK_pos hKm
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hbase_pos : 0 < Real.exp 1 * (m : ℝ) / (K : ℝ) := by positivity
  have hlog1 :
      Real.log #(extremalBases m) ≤ (K : ℝ) * Real.log (Real.exp 1 * (m : ℝ) / (K : ℝ)) :=
    (Real.log_le_log hcard_pos hcard_le_pow).trans_eq (Real.log_pow _ K)
  have hdiv_S : (m : ℝ) / S = Real.sqrt ((m : ℝ) / 191) := by
    rw [div_eq_iff hS_pos.ne', mul_comm, ← Real.sqrt_mul (by positivity)]
    have hmul : 191 * (m : ℝ) * ((m : ℝ) / 191) = (m : ℝ) ^ 2 := by ring
    rw [hmul, Real.sqrt_sq hm_pos.le]
  have hbase_le :
      Real.exp 1 * (m : ℝ) / (K : ℝ) ≤ Real.exp 1 * Real.sqrt ((m : ℝ) / 191) := by
    calc
      Real.exp 1 * (m : ℝ) / (K : ℝ) ≤ Real.exp 1 * (m : ℝ) / S :=
          div_le_div_of_nonneg_left (by positivity) hS_pos hS_le_K
      _ = Real.exp 1 * ((m : ℝ) / S) := mul_div_assoc _ _ _
      _ = Real.exp 1 * Real.sqrt ((m : ℝ) / 191) := by rw [hdiv_S]
  have hlog2 := Real.log_le_log hbase_pos hbase_le
  have hsqrt_ge_one : 1 ≤ Real.sqrt ((m : ℝ) / 191) := by
    calc
      (1 : ℝ) = Real.sqrt ((1 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((m : ℝ) / 191) := Real.sqrt_le_sqrt (by linarith)
  have hlog_nonneg : 0 ≤ Real.log (Real.exp 1 * Real.sqrt ((m : ℝ) / 191)) := by
    refine Real.log_nonneg ?_
    have hexp1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  have hexp_le_m : Real.exp 1 ≤ (m : ℝ) :=
    (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast hm_exp)
  have hone_le_log_m : 1 ≤ Real.log m :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp_le_m)
  have hlog_191_nonneg : 0 ≤ Real.log 191 := Real.log_nonneg (by norm_num)
  have hlog_err :
      Real.log (Real.exp 1 * Real.sqrt ((m : ℝ) / 191)) ≤ (3 / 2 : ℝ) * Real.log m := by
    have hsqrt_ne : Real.sqrt ((m : ℝ) / 191) ≠ 0 := by positivity
    rw [Real.log_mul (Real.exp_pos 1).ne' hsqrt_ne, Real.log_exp,
      Real.log_sqrt (by positivity), Real.log_div hm_pos.ne' (by norm_num)]
    linarith
  calc
    Real.log #(extremalBases m)
      ≤ (K : ℝ) * Real.log (Real.exp 1 * (m : ℝ) / (K : ℝ)) := hlog1
    _ ≤ (K : ℝ) * Real.log (Real.exp 1 * Real.sqrt ((m : ℝ) / 191)) :=
        mul_le_mul_of_nonneg_left hlog2 hK_real_pos.le
    _ ≤ (S + 1) * Real.log (Real.exp 1 * Real.sqrt ((m : ℝ) / 191)) :=
        mul_le_mul_of_nonneg_right hK_lt_S1.le hlog_nonneg
    _ = S * Real.log (Real.exp 1 * Real.sqrt ((m : ℝ) / 191)) +
          Real.log (Real.exp 1 * Real.sqrt ((m : ℝ) / 191)) := by ring
    _ ≤ S * Real.log (Real.exp 1 * Real.sqrt ((m : ℝ) / 191)) +
          (3 / 2 : ℝ) * Real.log m := by linarith

/-- Combined two-sided asymptotic bounds on `log #(extremalBases m)`: there exists `C : ℝ` such
that eventually `(1 / 2) * log m - (1 / 2) * log 191 ≤ log #(extremalBases m)` and
`log #(extremalBases m) ≤ √(191 * m) * log (e * √(m / 191)) + C * log m`. -/
theorem log_card_extremalBases_bounds :
    ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m],
      (1 / 2 : ℝ) * Real.log m - (1 / 2 : ℝ) * Real.log 191 ≤ Real.log #(extremalBases m) ∧
        Real.log #(extremalBases m) ≤
          Real.sqrt (191 * (m : ℝ)) * Real.log (Real.exp 1 * Real.sqrt ((m : ℝ) / 191)) +
            C * Real.log m := by
  obtain ⟨C, hC⟩ := exists_log_card_extremalBases_upper_bound
  refine ⟨C, ?_⟩
  filter_upwards [half_log_sub_le_log_card_extremalBases, hC] with m hlo hhi _
  exact ⟨hlo, hhi⟩

/-- The cardinality `#(extremalBases m)` tends to `+∞` as `m → ∞`. -/
theorem tendsto_card_extremalBases_atTop :
    Filter.Tendsto (fun m : ℕ ↦ if hm : m = 0 then 0 else #(@extremalBases m ⟨hm⟩))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [sqrt_div_191_le_card_extremalBases, Filter.eventually_gt_atTop 0,
    Filter.eventually_ge_atTop (191 * B ^ 2)] with m hsqrt hm_pos hmB
  split_ifs with hm0
  · omega
  · let inst : NeZero m := ⟨hm0⟩
    have hmB_real : (191 : ℝ) * (B : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hmB
    have hB_le : (B : ℝ) ≤ #(@extremalBases m inst) := by
      calc
        (B : ℝ) = Real.sqrt ((B : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg B)).symm
        _ ≤ Real.sqrt ((m : ℝ) / 191) := Real.sqrt_le_sqrt (by linarith)
        _ ≤ #(@extremalBases m inst) := @hsqrt inst
    exact_mod_cast hB_le

/-- The strict adjacent growth inequality `#(extremalBases m) < #(extremalBases (m + 1))` holds for
infinitely many positive moduli `m`. -/
theorem frequently_card_extremalBases_lt_succ :
    ∃ᶠ m : ℕ in Filter.atTop, ∃ (hm : NeZero m),
      #(@extremalBases m hm) < #(extremalBases (m + 1)) := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hnot
  let f : ℕ → ℕ := fun m ↦ if hm : m = 0 then 0 else #(@extremalBases m ⟨hm⟩)
  let M₁ : ℕ := max M₀ 1
  have hstep : ∀ m ≥ M₁, f (m + 1) ≤ f m := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have hno := hM₀ m ((le_max_left M₀ 1).trans hm)
    push Not at hno
    have hle : #(extremalBases (m + 1)) ≤ #(@extremalBases m ⟨hm0⟩) := hno ⟨hm0⟩
    dsimp [f]
    split_ifs with h1
    · omega
    · exact hle
  have hbdd : ∀ k : ℕ, f (M₁ + k) ≤ f M₁ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (Nat.add_assoc M₁ k 1 ▸ hstep (M₁ + k) (Nat.le_add_right M₁ k)).trans ih
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_card_extremalBases_atTop (f M₁ + 1))
  have hlarge : f M₁ + 1 ≤ f (max M₁ M₂) := hM₂ (max M₁ M₂) (le_max_right M₁ M₂)
  have hsmall : f (max M₁ M₂) ≤ f M₁ := by
    rw [(Nat.add_sub_of_le (le_max_left M₁ M₂)).symm]
    exact hbdd (max M₁ M₂ - M₁)
  omega

/-! ### 3. Invertible Affine Action, Affine Stabilizers, and Totient Lower Bounds -/

/-- Action of the invertible affine group `(ZMod m)ˣ × ZMod m` on finite subsets `A ⊆ ZMod m`,
sending `(u, h)` and `A` to `{h + u * a | a ∈ A}`. -/
@[expose] def affineAction {m : ℕ} (g : (ZMod m)ˣ × ZMod m) (A : Finset (ZMod m)) :
    Finset (ZMod m) :=
  g.2 +ᵥ (A.image fun a ↦ (g.1 : ZMod m) * a)

/-- Definitional unfolding of `affineAction`. -/
theorem affineAction_def {m : ℕ} (g : (ZMod m)ˣ × ZMod m) (A : Finset (ZMod m)) :
    affineAction g A = g.2 +ᵥ (A.image fun a ↦ (g.1 : ZMod m) * a) := rfl

@[simp, grind =]
theorem mem_affineAction {m : ℕ} {g : (ZMod m)ˣ × ZMod m} {A : Finset (ZMod m)} {x : ZMod m} :
    x ∈ affineAction g A ↔ ∃ a ∈ A, g.2 + (g.1 : ZMod m) * a = x := by
  simp only [affineAction_def, Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨(g.1 : ZMod m) * a, ⟨a, ha, rfl⟩, rfl⟩

/-- Identity law `affineAction (1, 0) A = A`. -/
@[simp]
theorem affineAction_one {m : ℕ} (A : Finset (ZMod m)) : affineAction (1, 0) A = A := by
  ext x; simp

/-- Semidirect-product composition law for `affineAction`: applying `(u₁, h₁)` after `(u₂, h₂)`
agrees with applying `(u₁ * u₂, h₁ + u₁ * h₂)`. -/
theorem affineAction_mul {m : ℕ} (u₁ u₂ : (ZMod m)ˣ) (h₁ h₂ : ZMod m) (A : Finset (ZMod m)) :
    affineAction (u₁, h₁) (affineAction (u₂, h₂) A) =
      affineAction (u₁ * u₂, h₁ + (u₁ : ZMod m) * h₂) A := by
  ext x
  simp only [mem_affineAction, Units.val_mul]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by ring⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨h₂ + (u₂ : ZMod m) * a, ⟨a, ha, rfl⟩, by ring⟩

/-- Invertible affine transformations preserve subset cardinality. -/
theorem card_affineAction {m : ℕ} (g : (ZMod m)ˣ × ZMod m) (A : Finset (ZMod m)) :
    #(affineAction g A) = #A := by
  rw [affineAction_def, Finset.card_vadd_finset]
  refine Finset.card_image_of_injective A fun a₁ a₂ heq ↦ ?_
  simpa [← mul_assoc] using congrArg ((↑g.1⁻¹ : ZMod m) * ·) heq

/-- The family `extremalBases m` is invariant under `affineAction g` for every
`g : (ZMod m)ˣ × ZMod m`. -/
theorem affineAction_mem_extremalBases {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) (g : (ZMod m)ˣ × ZMod m) :
    affineAction g A ∈ extremalBases m :=
  units_smul_vadd_mem_extremalBases hA g.1 g.2

/-- The affine stabilizer $\mathrm{AffStab}(\mathcal{A}) = \{(u, h) \in (\mathbb{Z}_m)^\times
\times \mathbb{Z}_m : u \mathcal{A} + h = \mathcal{A}\}$ of a subset `A ⊆ ZMod m`. -/
@[expose] def affineStabilizer {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    Finset ((ZMod m)ˣ × ZMod m) :=
  Finset.univ.filter fun g ↦ affineAction g A = A

/-- Definitional unfolding of `affineStabilizer`. -/
theorem affineStabilizer_def {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    affineStabilizer A = Finset.univ.filter fun g ↦ affineAction g A = A :=
  rfl

@[simp, grind =]
theorem mem_affineStabilizer {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    {g : (ZMod m)ˣ × ZMod m} :
    g ∈ affineStabilizer A ↔ affineAction g A = A := by
  simp [affineStabilizer_def]

/-- The identity pair `(1, 0)` always belongs to `affineStabilizer A`. -/
theorem one_mem_affineStabilizer {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    ((1 : (ZMod m)ˣ), (0 : ZMod m)) ∈ affineStabilizer A := by simp

/-- The affine stabilizer of any `A ⊆ ZMod m` is nonempty. -/
theorem affineStabilizer_nonempty {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    (affineStabilizer A).Nonempty :=
  ⟨(1, 0), one_mem_affineStabilizer A⟩

/-- The affine stabilizer of any `A ⊆ ZMod m` has positive cardinality. -/
theorem card_affineStabilizer_pos {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    0 < #(affineStabilizer A) :=
  Finset.card_pos.mpr (affineStabilizer_nonempty A)

/-- The invertible affine orbit `{affineAction g A | g : (ZMod m)ˣ × ZMod m}` of `A ⊆ ZMod m`. -/
@[expose] def affineOrbit {m : ℕ} [NeZero m] (A : Finset (ZMod m)) : Finset (Finset (ZMod m)) :=
  Finset.univ.image fun g : (ZMod m)ˣ × ZMod m ↦ affineAction g A

/-- Definitional unfolding of `affineOrbit`. -/
theorem affineOrbit_def {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    affineOrbit A = Finset.univ.image fun g : (ZMod m)ˣ × ZMod m ↦ affineAction g A :=
  rfl

@[simp, grind =]
theorem mem_affineOrbit {m : ℕ} [NeZero m] {A B : Finset (ZMod m)} :
    B ∈ affineOrbit A ↔ ∃ g : (ZMod m)ˣ × ZMod m, affineAction g A = B := by
  simp [affineOrbit_def]

private lemma card_filter_affineAction_eq_card_affineStabilizer {m : ℕ} [NeZero m]
    (A : Finset (ZMod m)) (g₀ : (ZMod m)ˣ × ZMod m) :
    #{g : (ZMod m)ˣ × ZMod m | affineAction g A = affineAction g₀ A} = #(affineStabilizer A) := by
  refine Finset.card_nbij'
    (fun g ↦ (g₀.1⁻¹ * g.1, (↑g₀.1⁻¹ : ZMod m) * (g.2 - g₀.2)))
    (fun k ↦ (g₀.1 * k.1, g₀.2 + (g₀.1 : ZMod m) * k.2)) ?_ ?_ ?_ ?_
  · rintro ⟨u, h⟩ hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_affineStabilizer] at hg ⊢
    have hsub : (↑g₀.1⁻¹ : ZMod m) * (h - g₀.2) =
        -(↑g₀.1⁻¹ : ZMod m) * g₀.2 + (↑g₀.1⁻¹ : ZMod m) * h := by ring
    rw [hsub, ← affineAction_mul g₀.1⁻¹ u (-(↑g₀.1⁻¹ : ZMod m) * g₀.2) h A, hg,
      affineAction_mul g₀.1⁻¹ g₀.1 (-(↑g₀.1⁻¹ : ZMod m) * g₀.2) g₀.2 A]
    have hzero : -(↑g₀.1⁻¹ : ZMod m) * g₀.2 + (↑g₀.1⁻¹ : ZMod m) * g₀.2 = 0 := by ring
    rw [inv_mul_cancel, hzero, affineAction_one]
  · rintro ⟨v, k⟩ hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_affineStabilizer] at hk ⊢
    rw [← affineAction_mul g₀.1 v g₀.2 k A, hk]
  · rintro ⟨u, h⟩ _
    refine Prod.ext (mul_inv_cancel_left g₀.1 u) ?_
    dsimp only
    rw [← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel]
  · rintro ⟨v, k⟩ _
    refine Prod.ext (inv_mul_cancel_left g₀.1 v) ?_
    dsimp only
    rw [add_sub_cancel_left, ← mul_assoc, Units.inv_mul, one_mul]

/-- Exact orbit-stabilizer identity for the invertible affine group `(ZMod m)ˣ × ZMod m`:
`#(affineOrbit A) * #(affineStabilizer A) = m * Nat.totient m`. -/
theorem card_affineOrbit_mul_card_affineStabilizer {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    #(affineOrbit A) * #(affineStabilizer A) = m * Nat.totient m := by
  have hfib :
      ∀ B ∈ Finset.univ.image (fun g : (ZMod m)ˣ × ZMod m ↦ affineAction g A),
        #{g ∈ (Finset.univ : Finset ((ZMod m)ˣ × ZMod m)) | affineAction g A = B} =
          #(affineStabilizer A) := by
    intro B hB
    obtain ⟨g₀, _, rfl⟩ := Finset.mem_image.mp hB
    exact card_filter_affineAction_eq_card_affineStabilizer A g₀
  calc
    #(affineOrbit A) * #(affineStabilizer A)
      = ∑ _B ∈ Finset.univ.image (fun g : (ZMod m)ˣ × ZMod m ↦ affineAction g A),
          #(affineStabilizer A) := by rw [affineOrbit_def, Finset.sum_const, smul_eq_mul]
    _ = ∑ B ∈ Finset.univ.image (fun g : (ZMod m)ˣ × ZMod m ↦ affineAction g A),
          #{g ∈ (Finset.univ : Finset ((ZMod m)ˣ × ZMod m)) | affineAction g A = B} :=
          Finset.sum_congr rfl fun B hB ↦ (hfib B hB).symm
    _ = #(Finset.univ : Finset ((ZMod m)ˣ × ZMod m)) :=
          (Finset.card_eq_sum_card_image
            (fun g : (ZMod m)ˣ × ZMod m ↦ affineAction g A) Finset.univ).symm
    _ = m * Nat.totient m := by
          rw [Finset.card_univ, Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card, mul_comm]

/-- For any `A ∈ extremalBases m`, its invertible affine orbit lies inside `extremalBases m`. -/
theorem affineOrbit_subset_extremalBases {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) : affineOrbit A ⊆ extremalBases m := by
  intro B hB
  obtain ⟨g, rfl⟩ := mem_affineOrbit.mp hB
  exact affineAction_mem_extremalBases hA g

/-- Affine orbit-stabilizer lower bound on `#(extremalBases m)`:
`m * Nat.totient m ≤ #(extremalBases m) * #(affineStabilizer A)` for every `A ∈ extremalBases m`. -/
theorem mul_totient_le_card_extremalBases_mul_card_affineStabilizer {m : ℕ} [NeZero m]
    {A : Finset (ZMod m)} (hA : A ∈ extremalBases m) :
    m * Nat.totient m ≤ #(extremalBases m) * #(affineStabilizer A) := by
  calc
    m * Nat.totient m = #(affineOrbit A) * #(affineStabilizer A) :=
      (card_affineOrbit_mul_card_affineStabilizer A).symm
    _ ≤ #(extremalBases m) * #(affineStabilizer A) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card (affineOrbit_subset_extremalBases hA))

/-- Real division form of the affine orbit-stabilizer lower bound:
`(m : ℝ) * Nat.totient m / #(affineStabilizer A) ≤ #(extremalBases m)` for `A ∈ extremalBases m`. -/
theorem mul_totient_div_card_affineStabilizer_le {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) :
    (m : ℝ) * Nat.totient m / #(affineStabilizer A) ≤ #(extremalBases m) := by
  have hpos : (0 : ℝ) < #(affineStabilizer A) :=
    Nat.cast_pos.mpr (card_affineStabilizer_pos A)
  rw [div_le_iff₀ hpos]
  exact_mod_cast mul_totient_le_card_extremalBases_mul_card_affineStabilizer hA

/-- Eventual totient lower bound under quadratic affine-stabilizer growth: for any `C > 0` and all
sufficiently large `m`, if `A ∈ extremalBases m` satisfies
`(#(affineStabilizer A) : ℝ) ≤ C * (#A : ℝ) ^ 2`, then
`(Nat.totient m : ℝ) / (191 * C) ≤ #(extremalBases m)`. -/
theorem totient_div_191_mul_le_card_extremalBases {C : ℝ} (hC : 0 < C) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m] {A : Finset (ZMod m)},
      A ∈ extremalBases m →
        (#(affineStabilizer A) : ℝ) ≤ C * (#A : ℝ) ^ 2 →
        (Nat.totient m : ℝ) / (191 * C) ≤ #(extremalBases m) := by
  filter_upwards [card_sq_le_191_mul] with m hm _ A hA hstab
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hstab_pos : (0 : ℝ) < #(affineStabilizer A) :=
    Nat.cast_pos.mpr (card_affineStabilizer_pos A)
  have hstab_le : (#(affineStabilizer A) : ℝ) ≤ (191 * C) * (m : ℝ) := by
    have hsq : (#A : ℝ) ^ 2 ≤ 191 * (m : ℝ) := hm hA
    nlinarith
  calc
    (Nat.totient m : ℝ) / (191 * C)
      = ((m : ℝ) * Nat.totient m) / ((191 * C) * (m : ℝ)) := by
          field_simp [hm_pos.ne', hC.ne']
    _ ≤ ((m : ℝ) * Nat.totient m) / (#(affineStabilizer A) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hstab_pos hstab_le
    _ ≤ #(extremalBases m) := mul_totient_div_card_affineStabilizer_le hA

/-- Infinitely-often totient lower bound: if `C > 0` and infinitely many moduli `m` admit
`A ∈ extremalBases m` with `(#(affineStabilizer A) : ℝ) ≤ C * (#A : ℝ) ^ 2`, then
`(Nat.totient m : ℝ) / (191 * C) ≤ #(extremalBases m)` holds for infinitely many `m`. -/
theorem frequently_totient_div_191_mul_le_card_extremalBases {C : ℝ} (hC : 0 < C)
    (hfreq : ∃ᶠ m : ℕ in Filter.atTop, ∃ (hm : NeZero m),
      ∃ A ∈ @extremalBases m hm, (#(@affineStabilizer m hm A) : ℝ) ≤ C * (#A : ℝ) ^ 2) :
    ∃ᶠ m : ℕ in Filter.atTop, ∃ (hm : NeZero m),
      (Nat.totient m : ℝ) / (191 * C) ≤ #(@extremalBases m hm) :=
  hfreq.mp ((totient_div_191_mul_le_card_extremalBases hC).mono
    fun _ hev ⟨hm, _, hA, hstab⟩ ↦ ⟨hm, @hev hm _ hA hstab⟩)

/-! ### 4. Minimum Extremal Basis Cardinality and Multiplicity-Attainment Problems -/

/-- Minimum cardinality $\min_{\mathcal{A} \in \mathscr{A}_m} |\mathcal{A}|$ of an extremal Ruzsa
basis in `ZMod m`, defined via `Finset.inf'` on the nonempty finite family `extremalBases m`. -/
@[expose] noncomputable def minExtremalBasisCard (m : ℕ) [NeZero m] : ℕ :=
  (extremalBases m).inf' (extremalBases_nonempty m) Finset.card

/-- Definitional unfolding of `minExtremalBasisCard`. -/
theorem minExtremalBasisCard_def (m : ℕ) [NeZero m] :
    minExtremalBasisCard m = (extremalBases m).inf' (extremalBases_nonempty m) Finset.card :=
  rfl

/-- Every `A ∈ extremalBases m` has cardinality at least `minExtremalBasisCard m`. -/
theorem minExtremalBasisCard_le_of_mem {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) : minExtremalBasisCard m ≤ #A :=
  Finset.inf'_le Finset.card hA

/-- There exists an extremal Ruzsa basis `A ∈ extremalBases m` attaining
`minExtremalBasisCard m`. -/
theorem exists_mem_extremalBases_card_eq_minExtremalBasisCard (m : ℕ) [NeZero m] :
    ∃ A ∈ extremalBases m, #A = minExtremalBasisCard m := by
  obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_inf' (extremalBases_nonempty m) Finset.card
  exact ⟨A, hA, heq.symm⟩

/-- For every positive modulus `m`, `minExtremalBasisCard m` is strictly positive. -/
theorem minExtremalBasisCard_pos (m : ℕ) [NeZero m] : 0 < minExtremalBasisCard m := by
  obtain ⟨A, hA, heq⟩ := exists_mem_extremalBases_card_eq_minExtremalBasisCard m
  exact heq ▸ (nonempty_of_mem_extremalBases hA).card_pos

/-- Agreement of `minExtremalBasisCard m` with `sInf` of the image of `Finset.card` on
`extremalBases m`. -/
theorem minExtremalBasisCard_eq_sInf (m : ℕ) [NeZero m] :
    minExtremalBasisCard m =
      sInf ((Finset.card '' (extremalBases m : Set (Finset (ZMod m)))) : Set ℕ) := by
  obtain ⟨A₀, hA₀, hcard₀⟩ := exists_mem_extremalBases_card_eq_minExtremalBasisCard m
  have hmem₀ : minExtremalBasisCard m ∈
      ((Finset.card '' (extremalBases m : Set (Finset (ZMod m)))) : Set ℕ) :=
    ⟨A₀, Finset.mem_coe.mpr hA₀, hcard₀⟩
  refine le_antisymm (le_csInf ⟨minExtremalBasisCard m, hmem₀⟩ ?_)
    (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ hmem₀)
  rintro _ ⟨A, hA, rfl⟩
  exact minExtremalBasisCard_le_of_mem (Finset.mem_coe.mp hA)

/-- Open problem asking whether the strict drop
`minExtremalBasisCard m > minExtremalBasisCard (m + 1)` occurs for infinitely many positive moduli
`m`. -/
@[expose] def MinExtremalCardDropsProblem : Prop :=
  ∃ᶠ m : ℕ in Filter.atTop, ∃ (hm : NeZero m),
    @minExtremalBasisCard m hm > minExtremalBasisCard (m + 1)

/-- Definitional unfolding of `MinExtremalCardDropsProblem`. -/
theorem minExtremalCardDropsProblem_def :
    MinExtremalCardDropsProblem =
      ∃ᶠ m : ℕ in Filter.atTop, ∃ (hm : NeZero m),
        @minExtremalBasisCard m hm > minExtremalBasisCard (m + 1) :=
  rfl

/-- Explicit unbounded-witness characterization of `MinExtremalCardDropsProblem`. -/
theorem minExtremalCardDropsProblem_iff :
    MinExtremalCardDropsProblem ↔
      ∀ M₀ : ℕ, ∃ m ≥ M₀, ∃ (hm : NeZero m),
        @minExtremalBasisCard m hm > minExtremalBasisCard (m + 1) :=
  Filter.frequently_atTop

/-- Open problem asking whether for all sufficiently large `m`, every extremal Ruzsa basis
`A ∈ extremalBases m` attains every integer representation multiplicity `v` in
`2 ≤ v ≤ ZMod.ruzsaNumber m`. -/
@[expose] def AttainsAllMultiplicitiesFromTwoProblem : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m] {A : Finset (ZMod m)},
    A ∈ extremalBases m →
      ∀ v : ℕ, 2 ≤ v → v ≤ ZMod.ruzsaNumber m → ∃ n : ZMod m, A.addConvolution A n = v

/-- Definitional unfolding of `AttainsAllMultiplicitiesFromTwoProblem`. -/
theorem attainsAllMultiplicitiesFromTwoProblem_def :
    AttainsAllMultiplicitiesFromTwoProblem =
      ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m] {A : Finset (ZMod m)},
        A ∈ extremalBases m →
          ∀ v : ℕ, 2 ≤ v → v ≤ ZMod.ruzsaNumber m → ∃ n : ZMod m, A.addConvolution A n = v :=
  rfl

/-- Explicit threshold characterization of `AttainsAllMultiplicitiesFromTwoProblem`. -/
theorem attainsAllMultiplicitiesFromTwoProblem_iff :
    AttainsAllMultiplicitiesFromTwoProblem ↔
      ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ [NeZero m] {A : Finset (ZMod m)},
        A ∈ extremalBases m →
          ∀ v : ℕ, 2 ≤ v → v ≤ ZMod.ruzsaNumber m → ∃ n : ZMod m, A.addConvolution A n = v :=
  Filter.eventually_atTop

/-- Because the top multiplicity `v = ZMod.ruzsaNumber m` is automatically attained by every
`A ∈ extremalBases m`, `AttainsAllMultiplicitiesFromTwoProblem` is equivalent to requiring
attainment only for `2 ≤ v < ZMod.ruzsaNumber m`. -/
theorem attainsAllMultiplicitiesFromTwoProblem_iff_lt :
    AttainsAllMultiplicitiesFromTwoProblem ↔
      ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m] {A : Finset (ZMod m)},
        A ∈ extremalBases m →
          ∀ v : ℕ, 2 ≤ v → v < ZMod.ruzsaNumber m → ∃ n : ZMod m, A.addConvolution A n = v := by
  rw [attainsAllMultiplicitiesFromTwoProblem_def]
  refine ⟨fun h ↦ h.mono fun m hm _ A hA v hv2 hvlt ↦ hm hA v hv2 hvlt.le,
    fun h ↦ h.mono fun m hm _ A hA v hv2 hvle ↦ ?_⟩
  rcases lt_or_eq_of_le hvle with hvlt | rfl
  · exact hm hA v hv2 hvlt
  · exact exists_addConvolution_eq_ruzsaNumber hA

/-! ### 5. Attainment of Representation Multiplicity Two -/

/-- If an extremal Ruzsa basis `A ∈ extremalBases m` avoids representation multiplicity `2`, i.e.,
`A.addConvolution A n ≠ 2` for every `n : ZMod m`, then `4 * m - 3 * #A ≤ #A ^ 2` in `ℤ`. -/
theorem four_mul_sub_three_mul_card_le_card_sq_of_forall_ne_two {m : ℕ} [NeZero m]
    {A : Finset (ZMod m)} (hA : A ∈ extremalBases m)
    (hne : ∀ n : ZMod m, A.addConvolution A n ≠ 2) :
    4 * (m : ℤ) - 3 * (#A : ℤ) ≤ (#A : ℤ) ^ 2 := by
  let Ω : Finset (ZMod m) := {n : ZMod m | Odd (A.addConvolution A n)}
  have hΩ_le : #Ω ≤ #A := card_odd_addConvolution_le_card A
  have hpart : #(Finset.univ \ Ω) + #Ω = m := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Ω)]
    simp [ZMod.card]
  have hcov : ∀ n : ZMod m, 1 ≤ A.addConvolution A n :=
    fun n ↦ (mem_extremalBases_iff_addConvolution.mp hA n).1
  have hsum_split :
      #A ^ 2 = (∑ n ∈ Finset.univ \ Ω, A.addConvolution A n) + ∑ n ∈ Ω, A.addConvolution A n := by
    rw [card_sq_eq_sum_addConvolution A, ← Finset.sum_sdiff (Finset.subset_univ Ω)]
  have hΩ_sum : #Ω ≤ ∑ n ∈ Ω, A.addConvolution A n := by
    simpa using Finset.sum_le_sum fun n (_ : n ∈ Ω) ↦ hcov n
  have heven_sum : 4 * #(Finset.univ \ Ω) ≤ ∑ n ∈ Finset.univ \ Ω, A.addConvolution A n := by
    calc
      4 * #(Finset.univ \ Ω) = ∑ _n ∈ Finset.univ \ Ω, 4 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ Finset.univ \ Ω, A.addConvolution A n := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hnot_odd : ¬ Odd (A.addConvolution A n) := by
          simpa [Ω] using (Finset.mem_sdiff.mp hn).2
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot_odd
        have h1 := hcov n
        have h2 := hne n
        omega
  have hnat_ineq : 4 * #(Finset.univ \ Ω) + #Ω ≤ #A ^ 2 :=
    hsum_split ▸ Nat.add_le_add heven_sum hΩ_sum
  have hint_ineq : 4 * (#(Finset.univ \ Ω) : ℤ) + (#Ω : ℤ) ≤ (#A : ℤ) ^ 2 := by
    exact_mod_cast hnat_ineq
  have hint_part : (#(Finset.univ \ Ω) : ℤ) + (#Ω : ℤ) = (m : ℤ) := by exact_mod_cast hpart
  have hint_Ω : (#Ω : ℤ) ≤ (#A : ℤ) := by exact_mod_cast hΩ_le
  linarith

/-- Boundedness and coboundedness guard for any sequence of extremal basis densities
`(#(A j) : ℝ) ^ 2 / (m j : ℝ)`, ensuring `Filter.limsup` is unconditionally non-junk in
`[0, 192]`. -/
theorem isBoundedUnder_extremal_density_seq {m : ℕ → ℕ} [∀ j, NeZero (m j)]
    {A : ∀ j, Finset (ZMod (m j))} (hA : ∀ j, A j ∈ extremalBases (m j)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun j ↦ (#(A j) : ℝ) ^ 2 / (m j : ℝ)) ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun j ↦ (#(A j) : ℝ) ^ 2 / (m j : ℝ)) :=
  ⟨Filter.isBoundedUnder_of ⟨192, fun j ↦ density_le_192_of_mem_extremalBases (hA j)⟩,
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ by positivity⟩

/-- For any sequence of positive moduli `m j → ∞` and extremal Ruzsa bases
`A j ∈ extremalBases (m j)`, if `limsup_{j → ∞} (#(A j)^2 / m j) < 4`, then eventually `A j`
attains representation multiplicity `2` at some residue class `n : ZMod (m j)`. -/
theorem eventually_exists_addConvolution_eq_two_of_limsup_lt_four
    {m : ℕ → ℕ} [∀ j, NeZero (m j)] (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    {A : ∀ j, Finset (ZMod (m j))} (hA : ∀ j, A j ∈ extremalBases (m j))
    (hlim : Filter.limsup (fun j ↦ (#(A j) : ℝ) ^ 2 / (m j : ℝ)) Filter.atTop < 4) :
    ∀ᶠ j : ℕ in Filter.atTop, ∃ n : ZMod (m j), (A j).addConvolution (A j) n = 2 := by
  let u : ℕ → ℝ := fun j ↦ (#(A j) : ℝ) ^ 2 / (m j : ℝ)
  let B : ℝ := (Filter.limsup u Filter.atTop + 4) / 2
  let δ : ℝ := 4 - B
  have hB_gt : Filter.limsup u Filter.atTop < B := by dsimp [B, u]; linarith
  have hδ_pos : 0 < δ := by dsimp [δ, B, u]; linarith
  have hu_lt : ∀ᶠ j : ℕ in Filter.atTop, u j < B :=
    Filter.eventually_lt_of_limsup_lt hB_gt (isBoundedUnder_extremal_density_seq hA).1
  let M₀ : ℕ := ⌈1728 / δ ^ 2⌉₊ + 1
  have hm_large : ∀ᶠ j : ℕ in Filter.atTop, M₀ ≤ m j := Filter.tendsto_atTop.mp hm M₀
  filter_upwards [hu_lt, hm_large] with j hj_u hj_m
  by_contra hno
  push Not at hno
  have hm_pos : (0 : ℝ) < m j := Nat.cast_pos.mpr (NeZero.pos (m j))
  have hsq_lt : (#(A j) : ℝ) ^ 2 < B * (m j : ℝ) := (div_lt_iff₀ hm_pos).mp hj_u
  have hm_gt : 1728 / δ ^ 2 < (m j : ℝ) := by
    have hceil : 1728 / δ ^ 2 ≤ (⌈1728 / δ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hM₀ : (⌈1728 / δ ^ 2⌉₊ : ℝ) + 1 ≤ (m j : ℝ) := by exact_mod_cast hj_m
    linarith
  have h1728_lt : 1728 < (m j : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp hm_gt
  have hk192 : (#(A j) : ℝ) ^ 2 ≤ 192 * (m j : ℝ) := by
    exact_mod_cast card_sq_le_192_mul_of_mem_extremalBases (hA j)
  have hlin_sq : (3 * (#(A j) : ℝ)) ^ 2 < (δ * (m j : ℝ)) ^ 2 := by nlinarith
  have hlin_lt : 3 * (#(A j) : ℝ) < δ * (m j : ℝ) := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hlin_sq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
  have hstrict : (#(A j) : ℝ) ^ 2 < 4 * (m j : ℝ) - 3 * (#(A j) : ℝ) := by
    dsimp [δ] at hlin_lt; linarith
  have hge_real : 4 * (m j : ℝ) - 3 * (#(A j) : ℝ) ≤ (#(A j) : ℝ) ^ 2 := by
    exact_mod_cast four_mul_sub_three_mul_card_le_card_sq_of_forall_ne_two (hA j) hno
  linarith

end Papers.arxiv_2606_11069
