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
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Dyadic Gaps, Gap Representation Sum, and Real/Discrete Counting Bridges

This module formalizes the dyadic-interval gap arguments, the representation-sum identity across a
doubling gap `(x, 2x]`, and the equivalences between real-argument and discrete counting
asymptotics from Quan-Hui Yang and Lilu Zhao, *On additive complements in natural numbers*
(`arXiv:2609.13900v1`):

1. **Sublinear growth and upper-half interval bounds**: under an eventual product bound
   `A(n) B(n) ≤ κ n` with `B` infinite, `A(n) / n → 0` as `n → ∞`; moreover, for every `X : ℕ`,
   `(A(X) - A(X / 2)) (B(X) - B(X / 2)) ≤ T(X)`.
2. **Dyadic empty-half-interval alternative and doubling-gap sequence**: when `A, B ⊆ ℕ` are
   infinite, `A(n) B(n) ≤ κ n` eventually with `κ < 2`, and `x : ℕ → ℕ` is a strictly increasing
   sequence with bounded excess `|A(x_j) B(x_j) - x_j| ≤ M` and bounded upper tail `T(x_j) ≤ M`,
   at least one of `A ∩ (x_j / 2, x_j]` or `B ∩ (x_j / 2, x_j]` is empty infinitely often; taking
   `a_j = max(A ∩ [0, x_j])` along such indices yields a sequence in `A` tending to `+∞` with
   `A ∩ (a_j, 2 a_j] = ∅`.
3. **Representation sum across a `(x, 2x]` gap**: whenever `A ∩ (x, 2x] = ∅`,
   `∑ n ∈ [0, 2x], r(n) = ∑ᶠ u ∈ A ∩ [0, x], B(2x - u)`.
4. **Real vs. discrete asymptotic bridges**: equality of `EReal`-valued upper limits of
   `A(x) B(x) / x` over `x : ℝ` and `n : ℕ`, and equivalence of divergence to `+∞` for the real
   excess `A(x) B(x) - x` and the integer excess `A(n) B(n) - n`.

## Main declarations

- `Set.tendsto_natCount_div_atTop_zero_of_eventually_mul_le`: sublinear counting growth
  `A.natCount n / n → 0` under an eventual bound `A.natCount n * B.natCount n ≤ κ * n` with `B`
  infinite.
- `Set.mul_natCount_sub_div_two_le_upperTailCount`: upper-half interval product inequality
  `(A.natCount X - A.natCount (X / 2)) * (B.natCount X - B.natCount (X / 2)) ≤
  A.upperTailCount B X`.
- `Set.frequently_inter_Ioc_div_two_eq_empty`: dyadic empty-half-interval alternative showing that
  either `A ∩ (x_j / 2, x_j] = ∅` infinitely often or `B ∩ (x_j / 2, x_j] = ∅` infinitely often
  whenever `κ < 2`.
- `Set.exists_doubling_gap_seq_of_frequently_inter_Ioc_div_two_eq_empty`: extraction of a sequence
  `a : ℕ → ℕ` tending to `+∞` with `a j ∈ A` and `A ∩ (a j, 2 * a j] = ∅`.
- `Set.sum_sumRepCount_two_mul_eq_finsum_natCount`: representation-sum decomposition
  `∑ n ≤ 2x, A.sumRepCount B n = ∑ᶠ u ∈ A ∩ [0, x], B.natCount (2x - u)` across a `(x, 2x]` gap.
- `Set.limsup_realCount_mul_div_eq_limsup_natCount`: equality of `EReal` upper limits for
  `A.realCount x * B.realCount x / x` and `A.natCount n * B.natCount n / n`.
- `Set.tendsto_realCount_mul_sub_atTop_iff_natCount`: equivalence between real and discrete
  counting-excess divergence `A(x) B(x) - x → +∞`.

## Source correspondence

Corresponds to Section 1 (lines 99–131) and the first half of Section 4 (lines 303–349) of
`YangZhao20260912.tex`:

- Section 1, `\label{condition}` and `\label{toinfty}` (lines 99–131):
  `Set.limsup_realCount_mul_div_eq_limsup_natCount`,
  `Set.tendsto_realCount_mul_sub_atTop_iff_natCount`
- Section 4, `\label{boundbykappa}` consequence `A(x) = o(x)` (lines 304–306):
  `Set.tendsto_natCount_div_atTop_zero_of_eventually_mul_le`
- Section 4, `u_j v_j ≤ T(x_j)` (lines 310–316):
  `Set.mul_natCount_sub_div_two_le_upperTailCount`
- Section 4, `\label{nothing}` dyadic empty-half-interval claim (lines 317–330):
  `Set.frequently_inter_Ioc_div_two_eq_empty`
- Section 4, doubling-gap sequence `a_j = max(A ∩ [0, x_j])` (lines 332–335):
  `Set.exists_doubling_gap_seq_of_frequently_inter_Ioc_div_two_eq_empty`
- Section 4, representation-sum identity across `(x, 2x]` (line 343):
  `Set.sum_sumRepCount_two_mul_eq_finsum_natCount`

-/

@[expose] public section

namespace Papers.arxiv_2609_13900

open Set

/-! ### 1. Sublinear growth and upper-half interval bounds -/

section SublinearAndUpperHalf

/-- If `B ⊆ ℕ` is infinite and `(A.natCount n * B.natCount n : ℝ) ≤ κ * n` holds eventually as
`n → ∞`, then `(A.natCount n : ℝ) / n` tends to `0` as `n → ∞`. -/
theorem tendsto_natCount_div_atTop_zero_of_eventually_mul_le {A B : Set ℕ} (hB : B.Infinite)
    {κ : ℝ} (hbound : ∀ᶠ n : ℕ in Filter.atTop, (A.natCount n * B.natCount n : ℝ) ≤ κ * n) :
    Filter.Tendsto (fun n : ℕ ↦ (A.natCount n : ℝ) / n) Filter.atTop (nhds 0) := by
  have hB_top : Filter.Tendsto (fun n : ℕ ↦ (B.natCount n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_natCount_atTop_iff_infinite.mpr hB)
  have hupper_zero :
      Filter.Tendsto (fun n : ℕ ↦ max κ 0 / (B.natCount n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hB_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero
    (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
  have hB_pos : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ B.natCount n :=
    (tendsto_natCount_atTop_iff_infinite.mpr hB).eventually_ge_atTop 1
  filter_upwards [Filter.eventually_ge_atTop 1, hB_pos, hbound] with n hn hBn hle
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hBn_pos : (0 : ℝ) < B.natCount n := by exact_mod_cast hBn
  rw [div_le_div_iff₀ hn_pos hBn_pos]
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left κ 0) (Nat.cast_nonneg n))

/-- Product of upper-half interval counts `(X / 2, X]` in `A` and `B` is bounded above by the
upper-tail count `A.upperTailCount B X`. -/
theorem mul_natCount_sub_div_two_le_upperTailCount (A B : Set ℕ) (X : ℕ) :
    (A.natCount X - A.natCount (X / 2)) * (B.natCount X - B.natCount (X / 2)) ≤
      A.upperTailCount B X := by
  rw [natCount_sub_natCount_eq_ncard_Ioc A (Nat.div_le_self X 2),
    natCount_sub_natCount_eq_ncard_Ioc B (Nat.div_le_self X 2),
    ← Set.ncard_prod, upperTailCount_def]
  have hfin : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≤ X ∧ p.2 ≤ X ∧ X < p.1 + p.2}.Finite :=
    ((Set.finite_Iic X).prod (Set.finite_Iic X)).subset fun ⟨_, _⟩ ⟨_, _, haX, hbX, _⟩ ↦
      ⟨haX, hbX⟩
  refine Set.ncard_le_ncard ?_ hfin
  rintro ⟨a, b⟩ ⟨⟨haA, ha1, ha2⟩, ⟨hbB, hb1, hb2⟩⟩
  exact ⟨haA, hbB, ha2, hb2, by omega⟩

end SublinearAndUpperHalf

/-! ### 2. Dyadic empty-half-interval alternative and doubling-gap sequence -/

section DyadicGaps

private lemma tendsto_div_two_atTop {x : ℕ → ℕ} (hx : StrictMono x) :
    Filter.Tendsto (fun j ↦ x j / 2) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 * b, fun j hj ↦ ?_⟩
  have hxj : 2 * b ≤ x j := hj.trans (hx.id_le j)
  omega

/-- If `A, B ⊆ ℕ` are infinite, `(A.natCount n * B.natCount n : ℝ) ≤ κ * n` holds eventually with
`κ < 2`, and `x : ℕ → ℕ` is a strictly increasing sequence along which the counting excess
`|(A.natCount (x j) * B.natCount (x j) : ℤ) - x j|` and upper-tail count
`A.upperTailCount B (x j)` are bounded by `M`, then either `A ∩ (x j / 2, x j] = ∅` infinitely
often or `B ∩ (x j / 2, x j] = ∅` infinitely often. -/
theorem frequently_inter_Ioc_div_two_eq_empty {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    {κ : ℝ} (hκ : κ < 2)
    (hbound : ∀ᶠ n : ℕ in Filter.atTop, (A.natCount n * B.natCount n : ℝ) ≤ κ * n)
    {x : ℕ → ℕ} {M : ℕ} (hx : StrictMono x)
    (hexcess : ∀ j, |(A.natCount (x j) * B.natCount (x j) : ℤ) - x j| ≤ M)
    (htail : ∀ j, A.upperTailCount B (x j) ≤ M) :
    (∃ᶠ j in Filter.atTop, A ∩ Set.Ioc (x j / 2) (x j) = ∅) ∨
      (∃ᶠ j in Filter.atTop, B ∩ Set.Ioc (x j / 2) (x j) = ∅) := by
  by_contra hnot
  rw [not_or, Filter.not_frequently, Filter.not_frequently] at hnot
  obtain ⟨hA_ne, hB_ne⟩ := hnot
  have hbound_symm : ∀ᶠ n : ℕ in Filter.atTop, (B.natCount n * A.natCount n : ℝ) ≤ κ * n := by
    filter_upwards [hbound] with n hn using by linarith
  have hAo : Filter.Tendsto (fun j ↦ (A.natCount (x j) : ℝ) / (x j : ℝ))
      Filter.atTop (nhds 0) :=
    (tendsto_natCount_div_atTop_zero_of_eventually_mul_le hB hbound).comp hx.tendsto_atTop
  have hBo : Filter.Tendsto (fun j ↦ (B.natCount (x j) : ℝ) / (x j : ℝ))
      Filter.atTop (nhds 0) :=
    (tendsto_natCount_div_atTop_zero_of_eventually_mul_le hA hbound_symm).comp hx.tendsto_atTop
  have hMo : Filter.Tendsto (fun j ↦ (M : ℝ) / (x j : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hx.tendsto_atTop)
  let κ' : ℝ := max κ 0
  have hκ'_nonneg : 0 ≤ κ' := le_max_right κ 0
  have hκ'_lt : κ' < 2 := max_lt hκ (by norm_num)
  have hhalf_bound : ∀ᶠ j in Filter.atTop,
      (A.natCount (x j / 2) * B.natCount (x j / 2) : ℝ) ≤ (κ' / 2) * (x j : ℝ) := by
    filter_upwards [(tendsto_div_two_atTop hx).eventually hbound] with j hj
    have hdiv_le : ((x j / 2 : ℕ) : ℝ) ≤ (x j : ℝ) / 2 := by
      have hmul : (x j / 2) * 2 ≤ x j := Nat.div_mul_le_self (x j) 2
      have hmul_r : ((x j / 2 : ℕ) : ℝ) * 2 ≤ (x j : ℝ) := by exact_mod_cast hmul
      linarith
    calc
      (A.natCount (x j / 2) * B.natCount (x j / 2) : ℝ)
          ≤ κ * ((x j / 2 : ℕ) : ℝ) := hj
      _ ≤ κ' * ((x j / 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left κ 0) (Nat.cast_nonneg _)
      _ ≤ κ' * ((x j : ℝ) / 2) := mul_le_mul_of_nonneg_left hdiv_le hκ'_nonneg
      _ = (κ' / 2) * (x j : ℝ) := by ring
  let lhs : ℕ → ℝ := fun j ↦
    1 - (M : ℝ) / (x j : ℝ) - (M : ℝ) * ((B.natCount (x j) : ℝ) / (x j : ℝ)) -
      (M : ℝ) * ((A.natCount (x j) : ℝ) / (x j : ℝ))
  have hlhs_tendsto : Filter.Tendsto lhs Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun j ↦ 1 - (M : ℝ) / (x j : ℝ)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hMo
    have h2 : Filter.Tendsto (fun j ↦ (M : ℝ) * ((B.natCount (x j) : ℝ) / (x j : ℝ)))
        Filter.atTop (nhds ((M : ℝ) * 0)) := tendsto_const_nhds.mul hBo
    have h3 : Filter.Tendsto (fun j ↦ (M : ℝ) * ((A.natCount (x j) : ℝ) / (x j : ℝ)))
        Filter.atTop (nhds ((M : ℝ) * 0)) := tendsto_const_nhds.mul hAo
    simpa [lhs] using (h1.sub h2).sub h3
  have hlhs_le : ∀ᶠ j in Filter.atTop, lhs j ≤ κ' / 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hA_ne, hB_ne, hhalf_bound] with
      j hj hAj hBj hhalf
    have hxj_pos : (0 : ℝ) < (x j : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hj.trans (hx.id_le j))
    let u : ℕ := A.natCount (x j) - A.natCount (x j / 2)
    let v : ℕ := B.natCount (x j) - B.natCount (x j / 2)
    have hu_pos : 1 ≤ u := by
      have hfinA : (A ∩ Set.Ioc (x j / 2) (x j)).Finite :=
        (Set.finite_Ioc _ _).subset Set.inter_subset_right
      dsimp only [u]
      rw [natCount_sub_natCount_eq_ncard_Ioc A (Nat.div_le_self (x j) 2)]
      exact (Set.ncard_pos hfinA).mpr (Set.nonempty_iff_ne_empty.mpr hAj)
    have hv_pos : 1 ≤ v := by
      have hfinB : (B ∩ Set.Ioc (x j / 2) (x j)).Finite :=
        (Set.finite_Ioc _ _).subset Set.inter_subset_right
      dsimp only [v]
      rw [natCount_sub_natCount_eq_ncard_Ioc B (Nat.div_le_self (x j) 2)]
      exact (Set.ncard_pos hfinB).mpr (Set.nonempty_iff_ne_empty.mpr hBj)
    have huv_le : u * v ≤ M :=
      (mul_natCount_sub_div_two_le_upperTailCount A B (x j)).trans (htail j)
    have hu_le : u ≤ M := (Nat.le_mul_of_pos_right u hv_pos).trans huv_le
    have hv_le : v ≤ M := (Nat.le_mul_of_pos_left v hu_pos).trans huv_le
    have hA_eq : (A.natCount (x j / 2) : ℝ) = (A.natCount (x j) : ℝ) - (u : ℝ) := by
      have hadd : A.natCount (x j / 2) + u = A.natCount (x j) :=
        Nat.add_sub_of_le (A.natCount_mono (Nat.div_le_self (x j) 2))
      have hadd_r : (A.natCount (x j / 2) : ℝ) + (u : ℝ) = (A.natCount (x j) : ℝ) := by
        exact_mod_cast hadd
      linarith
    have hB_eq : (B.natCount (x j / 2) : ℝ) = (B.natCount (x j) : ℝ) - (v : ℝ) := by
      have hadd : B.natCount (x j / 2) + v = B.natCount (x j) :=
        Nat.add_sub_of_le (B.natCount_mono (Nat.div_le_self (x j) 2))
      have hadd_r : (B.natCount (x j / 2) : ℝ) + (v : ℝ) = (B.natCount (x j) : ℝ) := by
        exact_mod_cast hadd
      linarith
    have hex_low : (x j : ℝ) - (M : ℝ) ≤ (A.natCount (x j) * B.natCount (x j) : ℝ) := by
      have habs := (abs_le.mp (hexcess j)).1
      have habs_r : -((M : ℝ)) ≤
          (A.natCount (x j) : ℝ) * (B.natCount (x j) : ℝ) - (x j : ℝ) := by
        exact_mod_cast habs
      linarith
    have hu_mul : (u : ℝ) * (B.natCount (x j) : ℝ) ≤ (M : ℝ) * (B.natCount (x j) : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hu_le) (Nat.cast_nonneg _)
    have hv_mul : (v : ℝ) * (A.natCount (x j) : ℝ) ≤ (M : ℝ) * (A.natCount (x j) : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hv_le) (Nat.cast_nonneg _)
    have huv_nonneg : (0 : ℝ) ≤ (u : ℝ) * (v : ℝ) := by positivity
    have hmul_ineq :
        (x j : ℝ) - (M : ℝ) - (M : ℝ) * (B.natCount (x j) : ℝ) -
            (M : ℝ) * (A.natCount (x j) : ℝ) ≤
          (κ' / 2) * (x j : ℝ) := by
      have hprod : (A.natCount (x j / 2) * B.natCount (x j / 2) : ℝ) =
          (A.natCount (x j) * B.natCount (x j) : ℝ) -
            (u : ℝ) * (B.natCount (x j) : ℝ) -
            (v : ℝ) * (A.natCount (x j) : ℝ) + (u : ℝ) * (v : ℝ) := by
        rw [hA_eq, hB_eq]; ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hmul_ineq hxj_pos.le
    have hdiv_eq :
        ((x j : ℝ) - (M : ℝ) - (M : ℝ) * (B.natCount (x j) : ℝ) -
            (M : ℝ) * (A.natCount (x j) : ℝ)) / (x j : ℝ) = lhs j := by
      dsimp only [lhs]
      field_simp [hxj_pos.ne']
    have hrhs_eq : (κ' / 2) * (x j : ℝ) / (x j : ℝ) = κ' / 2 :=
      mul_div_cancel_right₀ (κ' / 2) hxj_pos.ne'
    rwa [hdiv_eq, hrhs_eq] at hdiv
  have h1_le : (1 : ℝ) ≤ κ' / 2 := le_of_tendsto hlhs_tendsto hlhs_le
  linarith

/-- If `A ⊆ ℕ` is infinite, `x : ℕ → ℕ` is strictly increasing, and `A ∩ (x j / 2, x j] = ∅`
holds for infinitely many `j`, then there exists a sequence `a : ℕ → ℕ` tending to `+∞` such that
`a j ∈ A` and `A ∩ (a j, 2 * a j] = ∅` for every `j`. -/
theorem exists_doubling_gap_seq_of_frequently_inter_Ioc_div_two_eq_empty {A : Set ℕ}
    (hA : A.Infinite) {x : ℕ → ℕ} (hx : StrictMono x)
    (hfreq : ∃ᶠ j in Filter.atTop, A ∩ Set.Ioc (x j / 2) (x j) = ∅) :
    ∃ a : ℕ → ℕ, Filter.Tendsto a Filter.atTop Filter.atTop ∧
      ∀ j, a j ∈ A ∧ A ∩ Set.Ioc (a j) (2 * a j) = ∅ := by
  classical
  have hex : ∀ j : ℕ, ∃ α : ℕ, j ≤ α ∧ α ∈ A ∧ A ∩ Set.Ioc α (2 * α) = ∅ := by
    intro j
    obtain ⟨a₀, ha₀A, hja₀⟩ := hA.exists_gt j
    obtain ⟨k, hka₀, hgap⟩ := Filter.frequently_atTop.mp hfreq a₀
    have ha₀_xk : a₀ ≤ x k := hka₀.trans (hx.id_le k)
    let S : Finset ℕ := (Finset.Iic (x k)).filter (· ∈ A)
    have ha₀S : a₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ha₀_xk, ha₀A⟩
    have hS : S.Nonempty := ⟨a₀, ha₀S⟩
    let α : ℕ := S.max' hS
    have hαS : α ∈ S := Finset.max'_mem S hS
    obtain ⟨hα_le_xk, hαA⟩ := Finset.mem_filter.mp hαS
    rw [Finset.mem_Iic] at hα_le_xk
    have hj_le_α : j ≤ α := hja₀.le.trans (Finset.le_max' S a₀ ha₀S)
    have hα_half : α ≤ x k / 2 := by
      by_contra hgt
      have hmem : α ∈ A ∩ Set.Ioc (x k / 2) (x k) := ⟨hαA, Nat.lt_of_not_ge hgt, hα_le_xk⟩
      rw [hgap] at hmem
      exact hmem
    have h2α_le : 2 * α ≤ x k := by omega
    refine ⟨α, hj_le_α, hαA, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hyA, hαy, hy2α⟩
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hy2α.trans h2α_le), hyA⟩
    exact (Nat.not_le.mpr hαy) (Finset.le_max' S y hyS)
  choose a ha_ge ha_mem ha_gap using hex
  exact ⟨a, Filter.tendsto_atTop_mono ha_ge Filter.tendsto_id, fun j ↦ ⟨ha_mem j, ha_gap j⟩⟩

end DyadicGaps

/-! ### 3. Representation sum across a `(x, 2x]` gap -/

section GapRepSum

/-- Whenever `A ∩ (x, 2x] = ∅`, the cumulative representation count up to `2x` decomposes as
`∑ n ∈ Finset.range (2 * x + 1), A.sumRepCount B n = ∑ᶠ u ∈ A ∩ Set.Iic x, B.natCount (2 * x - u)`.
-/
theorem sum_sumRepCount_two_mul_eq_finsum_natCount {A B : Set ℕ} {x : ℕ}
    (hdisj : A ∩ Set.Ioc x (2 * x) = ∅) :
    (∑ n ∈ Finset.range (2 * x + 1), A.sumRepCount B n) =
      ∑ᶠ u ∈ A ∩ Set.Iic x, B.natCount (2 * x - u) := by
  classical
  let FA : Finset ℕ := (Finset.Iic x).filter (· ∈ A)
  have hFA_coe : (FA : Set ℕ) = A ∩ Set.Iic x := by
    ext u; simp [FA, and_comm]
  have hterm : ∀ n ∈ Finset.range (2 * x + 1),
      A.sumRepCount B n = ∑ u ∈ FA, if u ≤ n ∧ n - u ∈ B then 1 else 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [sumRepCount_eq_card_filter]
    have hfilt : ((Finset.range (n + 1)).filter fun u ↦ u ∈ A ∧ n - u ∈ B) =
        FA.filter (fun u ↦ u ≤ n ∧ n - u ∈ B) := by
      ext u
      simp only [FA, Finset.mem_filter, Finset.mem_range, Finset.mem_Iic]
      constructor
      · rintro ⟨hun, huA, hnuB⟩
        have hux : u ≤ x := by
          by_contra hgt
          have hmem : u ∈ A ∩ Set.Ioc x (2 * x) := ⟨huA, Nat.lt_of_not_ge hgt, by omega⟩
          rw [hdisj] at hmem
          exact hmem
        exact ⟨⟨hux, huA⟩, by omega, hnuB⟩
      · rintro ⟨⟨_, huA⟩, hun, hnuB⟩
        exact ⟨by omega, huA, hnuB⟩
    rw [hfilt, Finset.card_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, ← hFA_coe, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hux : u ≤ x := Finset.mem_Iic.mp (Finset.mem_filter.mp hu).1
  have hsplit : 2 * x + 1 = u + (2 * x - u + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hhead : (∑ n ∈ Finset.range u, if u ≤ n ∧ n - u ∈ B then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    simp [Nat.not_le.mpr hn]
  have htail : (∑ k ∈ Finset.range (2 * x - u + 1),
      if u ≤ u + k ∧ (u + k) - u ∈ B then 1 else 0) = B.natCount (2 * x - u) := by
    rw [B.natCount_eq_sum_indicator (2 * x - u)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hhead, zero_add, htail]

end GapRepSum

/-! ### 4. Real vs. discrete asymptotic bridges -/

section RealDiscreteBridges

/-- The `EReal`-valued upper limit of `(A.realCount x * B.realCount x : ℝ) / x` as `x → +∞` over
`ℝ` equals the `EReal`-valued upper limit of `(A.natCount n * B.natCount n : ℝ) / n` as `n → +∞`
over `ℕ`. -/
theorem limsup_realCount_mul_div_eq_limsup_natCount (A B : Set ℕ) :
    Filter.limsup (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
      Filter.atTop =
    Filter.limsup (fun n : ℕ ↦ (((A.natCount n * B.natCount n : ℝ) / n : ℝ) : EReal))
      Filter.atTop := by
  let fR : ℝ → EReal := fun x ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal)
  let fN : ℕ → EReal := fun n ↦ (((A.natCount n * B.natCount n : ℝ) / n : ℝ) : EReal)
  change Filter.limsup fR Filter.atTop = Filter.limsup fN Filter.atTop
  rw [Filter.limsup_eq, Filter.limsup_eq]
  refine le_antisymm (sInf_le_sInf fun a ha ↦ ?_) (sInf_le_sInf fun a ha ↦ ?_)
  · have hfl : ∀ᶠ x : ℝ in Filter.atTop, fN ⌊x⌋₊ ≤ a :=
      (Filter.tendsto_atTop_atTop.mpr fun b : ℕ ↦ ⟨(b : ℝ), fun _ hx ↦ Nat.le_floor hx⟩).eventually
        ha
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hfl] with x hx1 hxa
    have hx0 : (0 : ℝ) ≤ x := zero_le_one.trans hx1
    have hfloor_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
      have h1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.lt_floor_add_one x
        rw [h0] at this; norm_num at this; linarith)
      exact_mod_cast h1
    have hle_real :
        (A.realCount x * B.realCount x : ℝ) / x ≤
          (A.natCount ⌊x⌋₊ * B.natCount ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) := by
      rw [realCount_eq_natCount_floor A hx0, realCount_eq_natCount_floor B hx0]
      exact div_le_div_of_nonneg_left (by positivity) hfloor_pos (Nat.floor_le hx0)
    exact (EReal.coe_le_coe_iff.mpr hle_real).trans hxa
  · have hnat : ∀ᶠ n : ℕ in Filter.atTop, fR (n : ℝ) ≤ a :=
      tendsto_natCast_atTop_atTop.eventually ha
    filter_upwards [hnat] with n hn
    simpa [fR, fN, realCount_natCast] using hn

/-- The real counting excess `(A.realCount x * B.realCount x : ℝ) - x` diverges to `+∞` as
`x → +∞` if and only if the discrete counting excess `(A.natCount n * B.natCount n : ℤ) - n`
diverges to `+∞` as `n → +∞`. -/
theorem tendsto_realCount_mul_sub_atTop_iff_natCount (A B : Set ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) - x)
      Filter.atTop Filter.atTop ↔
    Filter.Tendsto (fun n : ℕ ↦ (A.natCount n * B.natCount n : ℤ) - n)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop, Filter.tendsto_atTop_atTop]
  constructor
  · intro hR b
    obtain ⟨X₀, hX₀⟩ := hR (b : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_ge X₀
    refine ⟨N, fun n hn ↦ ?_⟩
    have hval := hX₀ (n : ℝ) (hN.trans (by exact_mod_cast hn))
    rw [realCount_natCast, realCount_natCast] at hval
    have hcast : ((b : ℤ) : ℝ) ≤ (((A.natCount n * B.natCount n : ℤ) - (n : ℤ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  · intro hN b
    obtain ⟨k, hk⟩ := exists_int_gt (b + 1)
    obtain ⟨N, hN_ge⟩ := hN k
    refine ⟨(N : ℝ), fun x hx ↦ ?_⟩
    have hx0 : (0 : ℝ) ≤ x := (Nat.cast_nonneg N).trans hx
    have hNfl : N ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hk_le : (k : ℝ) ≤ (A.natCount ⌊x⌋₊ * B.natCount ⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) := by
      have hZ := hN_ge ⌊x⌋₊ hNfl
      have hZ_cast :
          (k : ℝ) ≤ (((A.natCount ⌊x⌋₊ * B.natCount ⌊x⌋₊ : ℤ) - (⌊x⌋₊ : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hZ
      push_cast at hZ_cast
      linarith
    have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [realCount_eq_natCount_floor A hx0, realCount_eq_natCount_floor B hx0]
    linarith

end RealDiscreteBridges

end Papers.arxiv_2609_13900
