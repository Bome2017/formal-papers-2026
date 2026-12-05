module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Zi Li Lim, Akshat Mudgal,
   "Generalised Fermat equations in dense variables over finite fields and rings",
   arXiv:2601.00135, https://arxiv.org/abs/2601.00135. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00135.Defs
public import Papers.arxiv_2601_00135.FiniteFieldFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ZMod.Basic

/-!
# Extremal Constructions and Congruence Obstructions for `arxiv-2601.00135`

This module formalizes the sharpness and obstruction examples of Chow–Lim–Mudgal
(`arXiv:2601.00135`, `DenseFermat.tex` Section 1):

1. **Optimal density threshold over `𝔽_p`** (`optimalDensitySet`, `exmp1_6_no_solutions`,
   `exmp1_6_density_error`, `exmp1_6_density_asymptotic`): for any discrete interval partition
   `P` of `Fin s` into `r` intervals of sizes `k_1, ..., k_r`, strictly increasing exponents
   `1 ≤ i_1 < ... < i_r`, and nonzero coefficients `λ_1, ..., λ_r ∈ ZMod p`, the set
   `A = {x ∈ ZMod p | ∀ j, 0 < (λ_j x^{i_j}).val < p / (k_j r)}` has no solutions to the
   homogeneous generalised Fermat equation (`u = 0`) and satisfies
   `|A| = (1 + o(1)) p ∏_j 1 / (k_j r)` as `p → ∞`.
2. **Csikvári–Gyarmati–Sárközy example** (`cgsCounterexampleSet`,
   `cgsCounterexampleSet_eq_optimalDensitySet`, `cgsCounterexampleSet_no_solutions`,
   `cgsCounterexampleSet_density_asymptotic`): the special case `x + y = z^2` with
   `A = {x ∈ ZMod p | x ∈ (0, p/4) ∧ x^2 ∈ (p/2, p)}`, which has no solutions and density
   `1 / 8 + o(1)`.
3. **Congruence obstruction for composite moduli** (`congruenceObstructionSet`,
   `exmp1_7_card_odd`, `exmp1_7_card_even`, `exmp1_7_density_odd`, `exmp1_7_density_even`,
   `exmp1_7_no_representation`): for `N = 3 N'` with `Nat.Coprime N' 3`, the set
   `A = {x ∈ ZMod N | x^k ≡ 1 [MOD 3]}` has density `1 / 3` (`k` odd) or `2 / 3` (`k` even), yet
   cannot represent every residue class as a sum of `s` `k`-th powers for any `s ≥ 1`.

## Main declarations

- `Papers.arxiv_2601_00135.optimalDensitySet`
- `Papers.arxiv_2601_00135.exmp1_6_no_solutions`
- `Papers.arxiv_2601_00135.exmp1_6_density_error`
- `Papers.arxiv_2601_00135.exmp1_6_density_asymptotic`
- `Papers.arxiv_2601_00135.cgsCounterexampleSet`
- `Papers.arxiv_2601_00135.cgsCounterexampleSet_eq_optimalDensitySet`
- `Papers.arxiv_2601_00135.cgsCounterexampleSet_no_solutions`
- `Papers.arxiv_2601_00135.cgsCounterexampleSet_density_asymptotic`
- `Papers.arxiv_2601_00135.congruenceObstructionSet`
- `Papers.arxiv_2601_00135.exmp1_7_card_odd`
- `Papers.arxiv_2601_00135.exmp1_7_card_even`
- `Papers.arxiv_2601_00135.exmp1_7_no_representation`

## Source correspondence

- `DenseFermat.tex` Section 1 (`\eqref{densecount}`, lines 501–505, 517):
  `cgsCounterexampleSet`, `cgsCounterexampleSet_eq_optimalDensitySet`,
  `cgsCounterexampleSet_no_solutions`, `cgsCounterexampleSet_density_asymptotic`.
- `DenseFermat.tex` Section 1 (Example 1.6, lines 659–668): `optimalDensitySet`,
  `exmp1_6_no_solutions`, `exmp1_6_density_error`, `exmp1_6_density_asymptotic`.
- `DenseFermat.tex` Section 1 (Example 1.7, lines 673–680): `congruenceObstructionSet`,
  `exmp1_7_card_odd`, `exmp1_7_card_even`, `exmp1_7_density_odd`, `exmp1_7_density_even`,
  `exmp1_7_no_representation`.

## Formalization Notes

None.
-/

public section

open Finset Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2601_00135

/-! ### 1. Example 1.6: Optimal Density Threshold over `𝔽_p` -/

section OptimalDensityExample

/-- The extremal solution-free subset of `ZMod p` for a discrete interval partition `P` of `Fin s`
into `r` intervals, exponents `exps`, and block coefficients `lam`:
`{x ∈ ZMod p | ∀ j, 0 < (lam j * x ^ exps j).val < p / (P.sizes j * r)}`. -/
noncomputable def optimalDensitySet {r s : ℕ} (P : IntervalPartition r s) (exps : Fin r → ℕ)
    (p : ℕ) [NeZero p] (lam : Fin r → ZMod p) : Finset (ZMod p) :=
  @Finset.filter (ZMod p)
    (fun x : ZMod p ↦
      ∀ j : Fin r,
        0 < (lam j * x ^ exps j).val ∧
          ((lam j * x ^ exps j).val : ℝ) < (p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)))
    (Classical.decPred _) Finset.univ

theorem optimalDensitySet_def {r s : ℕ} (P : IntervalPartition r s) (exps : Fin r → ℕ)
    (p : ℕ) [NeZero p] (lam : Fin r → ZMod p) :
    optimalDensitySet P exps p lam =
      @Finset.filter (ZMod p)
        (fun x : ZMod p ↦
          ∀ j : Fin r,
            0 < (lam j * x ^ exps j).val ∧
              ((lam j * x ^ exps j).val : ℝ) < (p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)))
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_optimalDensitySet_iff {r s : ℕ} {P : IntervalPartition r s} {exps : Fin r → ℕ}
    {p : ℕ} [NeZero p] {lam : Fin r → ZMod p} {x : ZMod p} :
    x ∈ optimalDensitySet P exps p lam ↔
      ∀ j : Fin r,
        0 < (lam j * x ^ exps j).val ∧
          ((lam j * x ^ exps j).val : ℝ) < (p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)) := by
  simp [optimalDensitySet]

/-- The set `optimalDensitySet P exps p lam` contains no solutions to the homogeneous generalised
Fermat equation `∑_j ∑_{n ∈ I_j} lam j * x_n^{exps j} = 0` in `ZMod p`. -/
theorem exmp1_6_no_solutions {r s : ℕ} (hr : 1 ≤ r) (P : IntervalPartition r s)
    (exps : Fin r → ℕ) (p : ℕ) [NeZero p] (lam : Fin r → ZMod p) :
    fermatSolCount P exps (fun n ↦ lam (P.blockOf n)) 0 (optimalDensitySet P exps p lam) = 0 := by
  rw [fermatSolCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hsum
  rw [Fintype.mem_piFinset] at hx
  let S : ℕ := ∑ j : Fin r, ∑ n ∈ P.sets j, (lam j * x n ^ exps j).val
  have hS_pos : 0 < S := by
    let j₀ : Fin r := ⟨0, hr⟩
    obtain ⟨n₀, hn₀⟩ := P.sets_nonempty j₀
    have hterm_pos : 0 < (lam j₀ * x n₀ ^ exps j₀).val :=
      ((mem_optimalDensitySet_iff.mp (hx n₀)) j₀).1
    have hinner : (lam j₀ * x n₀ ^ exps j₀).val ≤
        ∑ n ∈ P.sets j₀, (lam j₀ * x n ^ exps j₀).val :=
      Finset.single_le_sum (f := fun n ↦ (lam j₀ * x n ^ exps j₀).val)
        (fun _ _ ↦ Nat.zero_le _) hn₀
    have houter : (∑ n ∈ P.sets j₀, (lam j₀ * x n ^ exps j₀).val) ≤ S :=
      Finset.single_le_sum
        (f := fun j ↦ ∑ n ∈ P.sets j, (lam j * x n ^ exps j).val)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
    omega
  have hS_lt : S < p := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hS_real : (S : ℝ) < (p : ℝ) := by
      have hcast : (S : ℝ) =
          ∑ j : Fin r, ∑ n ∈ P.sets j, ((lam j * x n ^ exps j).val : ℝ) := by
        simp [S]
      rw [hcast]
      have hblock : ∀ j : Fin r,
          (∑ n ∈ P.sets j, ((lam j * x n ^ exps j).val : ℝ)) < (p : ℝ) / (r : ℝ) := fun j ↦ by
        have hkj_pos : (0 : ℝ) < (P.sizes j : ℝ) := Nat.cast_pos.mpr (P.one_le_sizes j)
        calc ∑ n ∈ P.sets j, ((lam j * x n ^ exps j).val : ℝ)
            < ∑ _n ∈ P.sets j, (p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty (P.sets_nonempty j) fun n _ ↦
                ((mem_optimalDensitySet_iff.mp (hx n)) j).2
          _ = (#(P.sets j) : ℝ) * ((p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (P.sizes j : ℝ) * ((p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))) := by
              rw [P.card_eq j]
          _ = (p : ℝ) / (r : ℝ) := by field_simp [hkj_pos.ne', hr_pos.ne']
      have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      calc ∑ j : Fin r, ∑ n ∈ P.sets j, ((lam j * x n ^ exps j).val : ℝ)
          < ∑ _j : Fin r, (p : ℝ) / (r : ℝ) :=
            Finset.sum_lt_sum_of_nonempty huniv_ne fun j _ ↦ hblock j
        _ = (r : ℝ) * ((p : ℝ) / (r : ℝ)) := by simp
        _ = (p : ℝ) := mul_div_cancel₀ _ hr_pos.ne'
    exact Nat.cast_lt.mp hS_real
  have hS_zmod : (S : ZMod p) = 0 := by
    have hcast : (S : ZMod p) =
        ∑ j : Fin r, ∑ n ∈ P.sets j, ((lam j * x n ^ exps j).val : ZMod p) := by
      simp [S]
    rw [hcast]
    have hcongr : ∑ j : Fin r, ∑ n ∈ P.sets j, ((lam j * x n ^ exps j).val : ZMod p) =
        ∑ j : Fin r, ∑ n ∈ P.sets j, lam (P.blockOf n) * x n ^ exps j := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
      rw [ZMod.natCast_zmod_val, P.blockOf_eq_iff.mpr hn]
    rw [hcongr, hsum]
  have hval : (S : ZMod p).val = S := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hS_lt]
  rw [hS_zmod, ZMod.val_zero] at hval
  omega

/-- Product-difference telescoping bound on `[0, 1]`: if `0 ≤ a j ≤ b j ≤ 1` for all `j ∈ S`,
then `0 ≤ ∏ j ∈ S, b j - ∏ j ∈ S, a j ≤ ∑ j ∈ S, (b j - a j)`. -/
private lemma prod_sub_prod_le_sum_sub {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ j ∈ S, 0 ≤ a j) (hab : ∀ j ∈ S, a j ≤ b j) (hb : ∀ j ∈ S, b j ≤ 1) :
    0 ≤ (∏ j ∈ S, b j) - (∏ j ∈ S, a j) ∧
      (∏ j ∈ S, b j) - (∏ j ∈ S, a j) ≤ ∑ j ∈ S, (b j - a j) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have ha_s : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hab_s : ∀ j ∈ s, a j ≤ b j := fun j hj ↦ hab j (Finset.mem_insert_of_mem hj)
    have hb_s : ∀ j ∈ s, b j ≤ 1 := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    obtain ⟨hnn_s, hle_s⟩ := ih ha_s hab_s hb_s
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have habi : a i ≤ b i := hab i (Finset.mem_insert_self i s)
    have hbi : b i ≤ 1 := hb i (Finset.mem_insert_self i s)
    have hb_nn_s : ∀ j ∈ s, 0 ≤ b j := fun j hj ↦ (ha_s j hj).trans (hab_s j hj)
    have hprod_b_nn : 0 ≤ ∏ j ∈ s, b j := Finset.prod_nonneg hb_nn_s
    have hprod_b_le : (∏ j ∈ s, b j) ≤ 1 := by
      simpa using Finset.prod_le_prod₀ hb_nn_s hb_s
    have hai_le : a i ≤ 1 := habi.trans hbi
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hdecomp : b i * (∏ j ∈ s, b j) - a i * (∏ j ∈ s, a j) =
        (b i - a i) * (∏ j ∈ s, b j) + a i * ((∏ j ∈ s, b j) - (∏ j ∈ s, a j)) := by ring
    rw [hdecomp]
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr habi) hprod_b_nn) (mul_nonneg hai hnn_s), ?_⟩
    have h1 : (b i - a i) * (∏ j ∈ s, b j) ≤ (b i - a i) * 1 :=
      mul_le_mul_of_nonneg_left hprod_b_le (sub_nonneg.mpr habi)
    have h2 : a i * ((∏ j ∈ s, b j) - (∏ j ∈ s, a j)) ≤ 1 * ∑ j ∈ s, (b j - a j) :=
      calc a i * ((∏ j ∈ s, b j) - (∏ j ∈ s, a j))
          ≤ 1 * ((∏ j ∈ s, b j) - (∏ j ∈ s, a j)) := mul_le_mul_of_nonneg_right hai_le hnn_s
        _ ≤ 1 * ∑ j ∈ s, (b j - a j) := mul_le_mul_of_nonneg_left hle_s zero_le_one
    linarith

/-- Quantitative cardinality bound for `optimalDensitySet P exps p lam` via finite-field
equidistribution of powers and unit-step progression Fourier decay. -/
theorem exmp1_6_density_error {r s : ℕ} (hr : 1 ≤ r) (P : IntervalPartition r s)
    {exps : Fin r → ℕ} (hexps_pos : 1 ≤ exps ⟨0, hr⟩) (hexps_mono : StrictMono exps)
    (p : ℕ) [Fact p.Prime] (hexps_lt : exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ < p)
    (lam : Fin r → ZMod p) (hlam : ∀ j : Fin r, lam j ≠ 0) :
    |(#(optimalDensitySet P exps p lam) : ℝ) -
        (p : ℝ) * ∏ j : Fin r, (1 : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))| ≤
      (r : ℝ) +
        (exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ) *
          (4 * Real.log p) ^ r * Real.sqrt p := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let L : Fin r → ℕ := fun j ↦ Nat.ceil ((p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)))
  let X : Fin r → Finset (ZMod p) := fun j ↦
    Finset.univ.filter fun y : ZMod p ↦ 1 ≤ (lam j * y).val ∧ (lam j * y).val < L j
  have hmem_X : ∀ (j : Fin r) (y : ZMod p),
      y ∈ X j ↔
        0 < (lam j * y).val ∧
          ((lam j * y).val : ℝ) < (p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)) := fun j y ↦ by
    simp only [X, L, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_ceil]
    exact and_congr_left' (by omega)
  have hopt_eq : optimalDensitySet P exps p lam =
      Finset.univ.filter fun x : ZMod p ↦ ∀ j : Fin r, x ^ exps j ∈ X j := by
    ext x
    simp only [mem_optimalDensitySet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' fun j ↦ (hmem_X j (x ^ exps j)).symm
  have hX_prog : ∀ j : Fin r, ZMod.IsUnitStepProgression (X j) := fun j ↦
    ZMod.isUnitStepProgression_filter_val_mem_Ico 1 (L j) (hlam j).isUnit
  have hX_l1 : ∀ j : Fin r,
      paperL1Norm (paperHat (fun y : ZMod p ↦ if y ∈ X j then (1 : ℂ) else 0)) ≤
        4 * Real.log p := fun j ↦ by
    simpa using lem4_2_linearFunctional_fourier_decay p
      (LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (hX_prog j)
  have hL_pos : ∀ j : Fin r, 1 ≤ L j := fun j ↦ by
    have hpos : (0 : ℝ) < (p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)) :=
      div_pos hp_pos (mul_pos (Nat.cast_pos.mpr (P.one_le_sizes j)) (Nat.cast_pos.mpr hr))
    exact Nat.ceil_pos.mpr hpos
  have hL_le_p : ∀ j : Fin r, L j ≤ p := fun j ↦ by
    refine Nat.ceil_le.mpr ?_
    have hdenom : (1 : ℝ) ≤ (P.sizes j : ℝ) * (r : ℝ) := by
      have h1 : (1 : ℝ) ≤ (P.sizes j : ℝ) := Nat.one_le_cast.mpr (P.one_le_sizes j)
      have h2 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      nlinarith
    exact div_le_self hp_pos.le hdenom
  have hX_card : ∀ j : Fin r, #(X j) = L j - 1 := fun j ↦ by
    have hbij : #(X j) = #(Finset.Ico 1 (L j)) := by
      refine Finset.card_nbij'
        (fun y : ZMod p ↦ (lam j * y).val)
        (fun k : ℕ ↦ (lam j)⁻¹ * (k : ZMod p)) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, X, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico] at hy ⊢
        exact hy
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico, X, Finset.mem_filter, Finset.mem_univ,
          true_and] at hk ⊢
        have hmul : lam j * ((lam j)⁻¹ * (k : ZMod p)) = (k : ZMod p) := by
          rw [← mul_assoc, mul_inv_cancel₀ (hlam j), one_mul]
        have hk_lt_p : k < p := lt_of_lt_of_le hk.2 (hL_le_p j)
        rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt_p]
        exact hk
      · intro y _
        simp only [ZMod.natCast_zmod_val, ← mul_assoc, inv_mul_cancel₀ (hlam j), one_mul]
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        dsimp only
        have hmul : lam j * ((lam j)⁻¹ * (k : ZMod p)) = (k : ZMod p) := by
          rw [← mul_assoc, mul_inv_cancel₀ (hlam j), one_mul]
        rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hk.2 (hL_le_p j))]
    rw [hbij, Nat.card_Ico]
  have hweil := lem4_1_equidistribution_powers' p hr X hexps_pos hexps_mono hexps_lt
  rw [← hopt_eq, ZMod.card] at hweil
  have hprod_l1 :
      (∏ j : Fin r,
        paperL1Norm (paperHat (fun y : ZMod p ↦ if y ∈ X j then (1 : ℂ) else 0))) ≤
        (4 * Real.log p) ^ r := by
    calc ∏ j : Fin r,
          paperL1Norm (paperHat (fun y : ZMod p ↦ if y ∈ X j then (1 : ℂ) else 0))
        ≤ ∏ _j : Fin r, (4 * Real.log p) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ paperL1Norm_nonneg _) fun j _ ↦ hX_l1 j
      _ = (4 * Real.log p) ^ r := by simp
  have hweil' :
      |(#(optimalDensitySet P exps p lam) : ℝ) -
          (∏ j : Fin r, (#(X j) : ℝ)) / (p : ℝ) ^ (r - 1)| ≤
        (exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ) *
          (4 * Real.log p) ^ r * Real.sqrt p := by
    refine hweil.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod_l1 (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  let a : Fin r → ℝ := fun j ↦ (#(X j) : ℝ) / (p : ℝ)
  let b : Fin r → ℝ := fun j ↦ (1 : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))
  have ha_nn : ∀ j ∈ (Finset.univ : Finset (Fin r)), 0 ≤ a j := fun j _ ↦
    div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hab : ∀ j ∈ (Finset.univ : Finset (Fin r)), a j ≤ b j := fun j _ ↦ by
    have hcard_lt : (#(X j) : ℝ) < (p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)) := by
      rw [hX_card j, Nat.cast_sub (hL_pos j), Nat.cast_one]
      have hnn : 0 ≤ (p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)) :=
        div_nonneg hp_pos.le
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      linarith [Nat.ceil_lt_add_one hnn]
    calc a j = (#(X j) : ℝ) / (p : ℝ) := rfl
      _ ≤ ((p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))) / (p : ℝ) :=
          div_le_div_of_nonneg_right hcard_lt.le hp_pos.le
      _ = b j := by
          dsimp [b]
          rw [div_div, mul_comm ((P.sizes j : ℝ) * (r : ℝ)) (p : ℝ),
            div_mul_eq_div_div, div_self hp_pos.ne']
  have hb_le : ∀ j ∈ (Finset.univ : Finset (Fin r)), b j ≤ 1 := fun j _ ↦ by
    have hdenom : (1 : ℝ) ≤ (P.sizes j : ℝ) * (r : ℝ) := by
      have h1 : (1 : ℝ) ≤ (P.sizes j : ℝ) := Nat.one_le_cast.mpr (P.one_le_sizes j)
      have h2 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      nlinarith
    exact div_le_one_of_le₀ hdenom (zero_le_one.trans hdenom)
  have hsub_le : ∀ j : Fin r, b j - a j ≤ (1 : ℝ) / (p : ℝ) := fun j ↦ by
    have hcard_ge : (p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)) - 1 ≤ (#(X j) : ℝ) := by
      rw [hX_card j, Nat.cast_sub (hL_pos j), Nat.cast_one]
      linarith [Nat.le_ceil ((p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)))]
    have hdiv : ((p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)) - 1) / (p : ℝ) ≤ a j :=
      div_le_div_of_nonneg_right hcard_ge hp_pos.le
    have hrew : ((p : ℝ) / ((P.sizes j : ℝ) * (r : ℝ)) - 1) / (p : ℝ) = b j - 1 / (p : ℝ) := by
      dsimp [b]
      rw [sub_div, div_div, mul_comm ((P.sizes j : ℝ) * (r : ℝ)) (p : ℝ),
        div_mul_eq_div_div, div_self hp_pos.ne']
    linarith
  obtain ⟨hprod_nn, hprod_le⟩ := prod_sub_prod_le_sum_sub Finset.univ a b ha_nn hab hb_le
  have hprod_a :
      (p : ℝ) * (∏ j : Fin r, a j) = (∏ j : Fin r, (#(X j) : ℝ)) / (p : ℝ) ^ (r - 1) := by
    have hpa : ∏ j : Fin r, a j = (∏ j : Fin r, (#(X j) : ℝ)) / (p : ℝ) ^ r := by
      simp [a, Finset.prod_div_distrib]
    rw [hpa, ← mul_div_assoc]
    have hpow : (p : ℝ) ^ r = (p : ℝ) * (p : ℝ) ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_add, pow_one, mul_comm]
    rw [hpow, mul_div_mul_left _ _ hp_pos.ne']
  have hmain_diff :
      |(∏ j : Fin r, (#(X j) : ℝ)) / (p : ℝ) ^ (r - 1) - (p : ℝ) * (∏ j : Fin r, b j)| ≤
        (r : ℝ) := by
    rw [← hprod_a, abs_sub_comm, ← mul_sub, abs_of_nonneg (mul_nonneg hp_pos.le hprod_nn)]
    calc (p : ℝ) * ((∏ j : Fin r, b j) - (∏ j : Fin r, a j))
        ≤ (p : ℝ) * ∑ j : Fin r, (b j - a j) := mul_le_mul_of_nonneg_left hprod_le hp_pos.le
      _ ≤ (p : ℝ) * ∑ _j : Fin r, (1 : ℝ) / (p : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hsub_le j) hp_pos.le
      _ = (r : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hp_pos.ne']
  have htri :
      |(#(optimalDensitySet P exps p lam) : ℝ) - (p : ℝ) * (∏ j : Fin r, b j)| ≤
        |(#(optimalDensitySet P exps p lam) : ℝ) -
            (∏ j : Fin r, (#(X j) : ℝ)) / (p : ℝ) ^ (r - 1)| +
          |(∏ j : Fin r, (#(X j) : ℝ)) / (p : ℝ) ^ (r - 1) - (p : ℝ) * (∏ j : Fin r, b j)| :=
    abs_sub_le _ _ _
  linarith

/-- Helper limit: for any fixed `r : ℕ`, `(Real.log x) ^ r / Real.sqrt x → 0` as `x → ∞`. -/
private lemma tendsto_log_pow_div_sqrt_atTop (r : ℕ) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ r / Real.sqrt x) atTop (𝓝 0) := by
  have h :=
    (isLittleO_log_rpow_rpow_atTop (r : ℝ)
      (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _
  rw [Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- Asymptotic density of `optimalDensitySet P exps p lam`: for every `δ > 0`, for all sufficiently
large primes `p` and all nonzero `lam : Fin r → ZMod p`,
`|#(optimalDensitySet P exps p lam) / p - ∏_j 1 / (P.sizes j * r)| < δ`. -/
theorem exmp1_6_density_asymptotic {r s : ℕ} (hr : 1 ≤ r) (P : IntervalPartition r s)
    {exps : Fin r → ℕ} (hexps_pos : 1 ≤ exps ⟨0, hr⟩) (hexps_mono : StrictMono exps)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      ∀ (lam : Fin r → ZMod p), (∀ j : Fin r, lam j ≠ 0) →
        |(#(optimalDensitySet P exps p lam) : ℝ) / (p : ℝ) -
            ∏ j : Fin r, (1 : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))| < δ := by
  let kmax : ℕ := exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  let errFn : ℝ → ℝ := fun x ↦
    (r : ℝ) / x + (kmax : ℝ) * (4 : ℝ) ^ r * ((Real.log x) ^ r / Real.sqrt x)
  have htend1 : Tendsto (fun x : ℝ ↦ (r : ℝ) / x) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_id
  have htend2 : Tendsto (fun x : ℝ ↦ (kmax : ℝ) * (4 : ℝ) ^ r *
      ((Real.log x) ^ r / Real.sqrt x)) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_sqrt_atTop r).const_mul ((kmax : ℝ) * (4 : ℝ) ^ r)
  have htend : Tendsto errFn atTop (𝓝 0) := by
    simpa [errFn] using htend1.add htend2
  have hev : ∀ᶠ x : ℝ in atTop, errFn x < δ :=
    htend.eventually (Iio_mem_nhds hδ)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (kmax + 1) (Nat.ceil M), fun p _ hp_ge lam hlam ↦ ?_⟩
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlt : exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ < p := by
    have h1 : kmax + 1 ≤ p := (le_max_left _ _).trans hp_ge
    omega
  have hM_le : M ≤ (p : ℝ) :=
    (Nat.le_ceil M).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hp_ge))
  have herr := exmp1_6_density_error hr P hexps_pos hexps_mono p hlt lam hlam
  have hdiv :
      |(#(optimalDensitySet P exps p lam) : ℝ) / (p : ℝ) -
          ∏ j : Fin r, (1 : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))| ≤ errFn (p : ℝ) := by
    have hrew :
        |(#(optimalDensitySet P exps p lam) : ℝ) / (p : ℝ) -
            ∏ j : Fin r, (1 : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))| =
          |(#(optimalDensitySet P exps p lam) : ℝ) -
              (p : ℝ) * ∏ j : Fin r, (1 : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))| / (p : ℝ) := by
      calc |(#(optimalDensitySet P exps p lam) : ℝ) / (p : ℝ) -
              ∏ j : Fin r, (1 : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))|
          = |((#(optimalDensitySet P exps p lam) : ℝ) -
              (p : ℝ) * ∏ j : Fin r, (1 : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))) / (p : ℝ)| := by
            rw [sub_div, mul_div_cancel_left₀ _ hp_pos.ne']
        _ = |(#(optimalDensitySet P exps p lam) : ℝ) -
              (p : ℝ) * ∏ j : Fin r, (1 : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))| / (p : ℝ) := by
            rw [abs_div, abs_of_pos hp_pos]
    rw [hrew]
    calc |(#(optimalDensitySet P exps p lam) : ℝ) -
            (p : ℝ) * ∏ j : Fin r, (1 : ℝ) / ((P.sizes j : ℝ) * (r : ℝ))| / (p : ℝ)
        ≤ ((r : ℝ) + (kmax : ℝ) * (4 * Real.log p) ^ r * Real.sqrt p) / (p : ℝ) :=
          div_le_div_of_nonneg_right herr hp_pos.le
      _ = errFn (p : ℝ) := by
          dsimp [errFn]
          rw [add_div, mul_pow]
          have hsq : Real.sqrt (p : ℝ) / (p : ℝ) = (Real.sqrt (p : ℝ))⁻¹ := by
            have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
            rw [div_eq_iff hp_pos.ne', inv_mul_eq_div, eq_div_iff hsp.ne',
              Real.mul_self_sqrt hp_pos.le]
          rw [mul_div_assoc, hsq, ← div_eq_mul_inv]
          ring
  exact lt_of_le_of_lt hdiv (hM (p : ℝ) hM_le)

end OptimalDensityExample

/-! ### 2. Csikvári–Gyarmati–Sárközy Example for `x + y = z²` -/

section CGSExample

/-- The Csikvári–Gyarmati–Sárközy set in `ZMod p`:
`A = {x ∈ ZMod p | 0 < x.val < p / 4 ∧ p / 2 < (x ^ 2).val < p}`. -/
noncomputable def cgsCounterexampleSet (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  @Finset.filter (ZMod p)
    (fun x : ZMod p ↦
      0 < x.val ∧ (x.val : ℝ) < (p : ℝ) / 4 ∧
        (p : ℝ) / 2 < ((x ^ 2).val : ℝ) ∧ ((x ^ 2).val : ℝ) < (p : ℝ))
    (Classical.decPred _) Finset.univ

theorem cgsCounterexampleSet_def (p : ℕ) [NeZero p] :
    cgsCounterexampleSet p =
      @Finset.filter (ZMod p)
        (fun x : ZMod p ↦
          0 < x.val ∧ (x.val : ℝ) < (p : ℝ) / 4 ∧
            (p : ℝ) / 2 < ((x ^ 2).val : ℝ) ∧ ((x ^ 2).val : ℝ) < (p : ℝ))
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_cgsCounterexampleSet_iff {p : ℕ} [NeZero p] {x : ZMod p} :
    x ∈ cgsCounterexampleSet p ↔
      0 < x.val ∧ (x.val : ℝ) < (p : ℝ) / 4 ∧
        (p : ℝ) / 2 < ((x ^ 2).val : ℝ) ∧ ((x ^ 2).val : ℝ) < (p : ℝ) := by
  simp [cgsCounterexampleSet]

/-- Identification of the Csikvári–Gyarmati–Sárközy set with the `r = 2`, `s = 3` instance of
`optimalDensitySet` for `x + y - z^2 = 0`. -/
theorem cgsCounterexampleSet_eq_optimalDensitySet (p : ℕ) [NeZero p] :
    cgsCounterexampleSet p =
      optimalDensitySet IntervalPartition.twoOne ![1, 2] p ![1, -1] := by
  ext x
  rw [mem_cgsCounterexampleSet_iff, mem_optimalDensitySet_iff, Fin.forall_fin_two]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, one_mul,
    neg_one_mul, IntervalPartition.twoOne_sizes_zero, IntervalPartition.twoOne_sizes_one,
    Nat.cast_ofNat, Nat.cast_one]
  have h1 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h1]
  have hneg :
      ((p : ℝ) / 2 < ((x ^ 2).val : ℝ) ∧ ((x ^ 2).val : ℝ) < (p : ℝ)) ↔
        (0 < (-(x ^ 2)).val ∧ ((-(x ^ 2)).val : ℝ) < (p : ℝ) / 2) := by
    by_cases hy : x ^ 2 = 0
    · rw [hy, neg_zero, ZMod.val_zero]
      constructor
      · intro h
        linarith
      · intro h
        exact absurd h.1 (lt_irrefl 0)
    · have hval_lt : (x ^ 2).val < p := ZMod.val_lt (x ^ 2)
      have _ : NeZero (x ^ 2) := ⟨hy⟩
      have hneg_val : (-(x ^ 2)).val = p - (x ^ 2).val := ZMod.val_neg_of_ne_zero (x ^ 2)
      rw [hneg_val, Nat.cast_sub hval_lt.le]
      constructor
      · intro h
        exact ⟨Nat.sub_pos_of_lt hval_lt, by linarith⟩
      · intro h
        exact ⟨by linarith, Nat.cast_lt.mpr hval_lt⟩
  tauto

/-- The Csikvári–Gyarmati–Sárközy set has no solutions to `x + y = z^2` in `ZMod p`. -/
theorem cgsCounterexampleSet_no_solutions (p : ℕ) [NeZero p] :
    #{xyz ∈ cgsCounterexampleSet p ×ˢ cgsCounterexampleSet p ×ˢ cgsCounterexampleSet p |
      xyz.1 + xyz.2.1 = xyz.2.2 ^ 2} = 0 := by
  rw [← fermatSolCount_twoOne_eq_sum_eq_sq, cgsCounterexampleSet_eq_optimalDensitySet]
  have hc : (fun n : Fin 3 ↦ (![1, -1] : Fin 2 → ZMod p) (IntervalPartition.twoOne.blockOf n)) =
      ![1, 1, -1] := by
    funext n
    fin_cases n
    · have h0 : IntervalPartition.twoOne.blockOf 0 = 0 :=
        IntervalPartition.twoOne.blockOf_eq_iff.mpr (by simp [IntervalPartition.twoOne_sets_zero])
      simp [h0]
    · have h1 : IntervalPartition.twoOne.blockOf 1 = 0 :=
        IntervalPartition.twoOne.blockOf_eq_iff.mpr (by simp [IntervalPartition.twoOne_sets_zero])
      simp [h1]
    · have h2 : IntervalPartition.twoOne.blockOf 2 = 1 :=
        IntervalPartition.twoOne.blockOf_eq_iff.mpr (by simp [IntervalPartition.twoOne_sets_one])
      simp [h2]
  rw [← hc]
  exact exmp1_6_no_solutions (by decide : 1 ≤ 2) IntervalPartition.twoOne ![1, 2] p ![1, -1]

/-- Asymptotic density `1 / 8 + o(1)` of the Csikvári–Gyarmati–Sárközy set as `p → ∞`. -/
theorem cgsCounterexampleSet_density_asymptotic {δ : ℝ} (hδ : 0 < δ) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      |(#(cgsCounterexampleSet p) : ℝ) / (p : ℝ) - 1 / 8| < δ := by
  have hmono : StrictMono (![1, 2] : Fin 2 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨P₀, hP₀⟩ := exmp1_6_density_asymptotic (by decide : 1 ≤ 2) IntervalPartition.twoOne
    (exps := ![1, 2]) (by decide) hmono hδ
  refine ⟨P₀, fun p _ hp_ge ↦ ?_⟩
  have hlam : ∀ j : Fin 2, (![1, -1] : Fin 2 → ZMod p) j ≠ 0 := fun j ↦ by
    fin_cases j
    · simp
    · simp
  have h := hP₀ p hp_ge ![1, -1] hlam
  rw [← cgsCounterexampleSet_eq_optimalDensitySet] at h
  have hprod :
      (∏ j : Fin 2, (1 : ℝ) / ((IntervalPartition.twoOne.sizes j : ℝ) * ((2 : ℕ) : ℝ))) =
        1 / 8 := by
    rw [Fin.prod_univ_two]
    simp only [IntervalPartition.twoOne_sizes_zero, IntervalPartition.twoOne_sizes_one]
    norm_num
  rwa [hprod] at h

end CGSExample

/-! ### 3. Example 1.7: Congruence Obstruction for Composite Moduli -/

section CongruenceObstructionExample

/-- The congruence obstruction subset of `ZMod N`: `{x ∈ ZMod N | (x ^ k).val % 3 = 1}`. -/
def congruenceObstructionSet (k N : ℕ) [NeZero N] : Finset (ZMod N) :=
  Finset.univ.filter fun x : ZMod N ↦ (x ^ k).val % 3 = 1

theorem congruenceObstructionSet_def (k N : ℕ) [NeZero N] :
    congruenceObstructionSet k N =
      Finset.univ.filter fun x : ZMod N ↦ (x ^ k).val % 3 = 1 := by
  rfl

@[simp]
theorem mem_congruenceObstructionSet_iff {k N : ℕ} [NeZero N] {x : ZMod N} :
    x ∈ congruenceObstructionSet k N ↔ (x ^ k).val % 3 = 1 := by
  simp [congruenceObstructionSet]

/-- When `3 ∣ N`, membership in `congruenceObstructionSet k N` is equivalent to
`(ZMod.castHom h3 (ZMod 3) x) ^ k = 1`. -/
theorem mem_congruenceObstructionSet_iff_castHom {k N : ℕ} [NeZero N] (h3 : 3 ∣ N)
    {x : ZMod N} :
    x ∈ congruenceObstructionSet k N ↔ (ZMod.castHom h3 (ZMod 3) x) ^ k = 1 := by
  rw [mem_congruenceObstructionSet_iff, ← map_pow]
  have hcast : ZMod.castHom h3 (ZMod 3) (x ^ k) = ((x ^ k).val : ZMod 3) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (x ^ k)]
    exact map_natCast (ZMod.castHom h3 (ZMod 3)) (x ^ k).val
  rw [hcast]
  constructor
  · intro h
    apply ZMod.val_injective 3
    rw [ZMod.val_natCast, h]
    rfl
  · intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast] at hval
    exact hval

private lemma card_congruenceObstructionSet_eq {k N N' : ℕ} [NeZero N] (hN : N = 3 * N')
    (hcop : Nat.Coprime N' 3) :
    #(congruenceObstructionSet k N) =
      #(Finset.univ.filter fun a : ZMod 3 ↦ a ^ k = 1) * N' := by
  subst hN
  have h3 : 3 ∣ 3 * N' := dvd_mul_right 3 N'
  let e : ZMod (3 * N') ≃+* ZMod 3 × ZMod N' := ZMod.chineseRemainder hcop.symm
  have he_fst : ∀ x : ZMod (3 * N'), (e x).1 = ZMod.castHom h3 (ZMod 3) x := fun x ↦ by
    rw [← ZMod.natCast_zmod_val x]
    have h1 : (e (x.val : ZMod (3 * N'))).1 = ((x.val : ZMod 3 × ZMod N')).1 := by
      rw [map_natCast]
    rw [h1, Prod.fst_natCast, map_natCast]
  have _ : NeZero N' := ⟨by
    intro h0
    have hne : 3 * N' ≠ 0 := NeZero.ne (3 * N')
    omega⟩
  have hcard : #(congruenceObstructionSet k (3 * N')) =
      #((Finset.univ.filter fun a : ZMod 3 ↦ a ^ k = 1) ×ˢ (Finset.univ : Finset (ZMod N'))) := by
    refine Finset.card_nbij' (fun x ↦ e x) (fun ab ↦ e.symm ab) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, mem_congruenceObstructionSet_iff_castHom h3] at hx
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, by rw [he_fst]; exact hx⟩, Finset.mem_univ _⟩
    · intro ab hab
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hab
      rw [Finset.mem_coe, mem_congruenceObstructionSet_iff_castHom h3, ← he_fst,
        e.apply_symm_apply]
      exact hab.1.2
    · intro x _
      exact e.symm_apply_apply x
    · intro ab _
      exact e.apply_symm_apply ab
  rw [hcard, Finset.card_product, Finset.card_univ, ZMod.card]

private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have hlt : a.val < 3 := ZMod.val_lt a
  have hcast : (a.val : ZMod 3) = a := ZMod.natCast_zmod_val a
  interval_cases a.val
  · left; rw [← hcast]; rfl
  · right; left; rw [← hcast]; rfl
  · right; right; rw [← hcast]; rfl

/-- For odd `k ≥ 1` and `N = 3 * N'` with `Nat.Coprime N' 3`,
`#(congruenceObstructionSet k N) = N'`. -/
theorem exmp1_7_card_odd {k N N' : ℕ} [NeZero N] (hk : 1 ≤ k) (hodd : Odd k)
    (hN : N = 3 * N') (hcop : Nat.Coprime N' 3) :
    #(congruenceObstructionSet k N) = N' := by
  rw [card_congruenceObstructionSet_eq hN hcop]
  have hfilt : (Finset.univ.filter fun a : ZMod 3 ↦ a ^ k = 1) = {1} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases zmod3_cases a with rfl | rfl | rfl
    · rw [zero_pow (by omega : k ≠ 0)]
    · simp
    · have h2 : (2 : ZMod 3) = -1 := by decide
      rw [h2, hodd.neg_one_pow]
  rw [hfilt, Finset.card_singleton, one_mul]

/-- For even `k ≥ 1` and `N = 3 * N'` with `Nat.Coprime N' 3`,
`#(congruenceObstructionSet k N) = 2 * N'`. -/
theorem exmp1_7_card_even {k N N' : ℕ} [NeZero N] (hk : 1 ≤ k) (heven : Even k)
    (hN : N = 3 * N') (hcop : Nat.Coprime N' 3) :
    #(congruenceObstructionSet k N) = 2 * N' := by
  rw [card_congruenceObstructionSet_eq hN hcop]
  have hfilt : (Finset.univ.filter fun a : ZMod 3 ↦ a ^ k = 1) = {1, 2} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases zmod3_cases a with rfl | rfl | rfl
    · rw [zero_pow (by omega : k ≠ 0)]
      decide
    · simp
    · have h2 : (2 : ZMod 3) = -1 := by decide
      rw [h2, heven.neg_one_pow]
      simp
  rw [hfilt, Finset.card_pair (by decide : (1 : ZMod 3) ≠ 2)]

/-- Density `1 / 3` of `congruenceObstructionSet k N` for odd `k ≥ 1`. -/
theorem exmp1_7_density_odd {k N N' : ℕ} [NeZero N] (hk : 1 ≤ k) (hodd : Odd k)
    (hN : N = 3 * N') (hcop : Nat.Coprime N' 3) :
    (#(congruenceObstructionSet k N) : ℝ) / (N : ℝ) = 1 / 3 := by
  have hN'_ne : (N' : ℝ) ≠ 0 := by
    have hne : N ≠ 0 := NeZero.ne N
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [exmp1_7_card_odd hk hodd hN hcop, hN, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hN'_ne]

/-- Density `2 / 3` of `congruenceObstructionSet k N` for even `k ≥ 1`. -/
theorem exmp1_7_density_even {k N N' : ℕ} [NeZero N] (hk : 1 ≤ k) (heven : Even k)
    (hN : N = 3 * N') (hcop : Nat.Coprime N' 3) :
    (#(congruenceObstructionSet k N) : ℝ) / (N : ℝ) = 2 / 3 := by
  have hN'_ne : (N' : ℝ) ≠ 0 := by
    have hne : N ≠ 0 := NeZero.ne N
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [exmp1_7_card_even hk heven hN hcop, hN]
  push_cast
  field_simp [hN'_ne]

/-- For every `s ≥ 1` and every `N` divisible by `3`, `congruenceObstructionSet k N` fails to
represent `u = (s + 1 : ZMod N)` as a sum of `s` `k`-th powers. -/
theorem exmp1_7_no_representation {k N s : ℕ} [NeZero N] (h3 : 3 ∣ N) (hs : 1 ≤ s) :
    ∃ u : ZMod N,
      fermatSolCount (IntervalPartition.single hs) (fun _ ↦ k) (fun _ ↦ 1) u
        (congruenceObstructionSet k N) = 0 := by
  refine ⟨((s + 1 : ℕ) : ZMod N), ?_⟩
  rw [fermatSolCount_single_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hsum
  rw [Fintype.mem_piFinset] at hx
  have hmap := congrArg (ZMod.castHom h3 (ZMod 3)) hsum
  simp only [map_sum, one_mul, map_pow, map_natCast] at hmap
  have hterm : ∀ i : Fin s, (ZMod.castHom h3 (ZMod 3) (x i)) ^ k = 1 := fun i ↦
    (mem_congruenceObstructionSet_iff_castHom h3).mp (hx i)
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one] at hmap
  have hsub := congrArg (fun z : ZMod 3 ↦ z - (s : ZMod 3)) hmap
  simp at hsub

end CongruenceObstructionExample

end Papers.arxiv_2601_00135
