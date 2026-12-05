module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wang, "Geometry of BPS Attractor,
   Hessian, and Spectral Flows", arXiv:2606.29190 (v3), https://arxiv.org/abs/2606.29190.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29190.CompletedQuantumTorus

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

namespace Papers.arxiv_2606_29190

/-!
# Quantum Dilogarithm Convergence and Refutations of Lemmas 6.2–6.3 (`arXiv:2606.29190v3`)

This module constructs the convergent infinite-product quantum dilogarithm on `CompletedConeQT`,
proves joint non-vacuity of the standing and local hypotheses of `Lemma6_2_Rank1_Claim` and
`Lemma6_2_MutationSequenceClaim`, and formally refutes Lemma 6.2 (`lem:local`) and Lemma 6.3
(`lem:indstep`) from Qiang Wang, *Geometry of BPS Attractor, Hessian, and Spectral Flows*
(`arXiv:2606.29190v3`, `main.tex`), alongside depth and leaf-count
bounds for split attractor trees.

## Main declarations

* `dilogPartialCoeffSigned`, `dilogPartialCoeffSigned_eq`, `partial_prod_coneAffineUnit_signed`,
  `tendsto_coneAffineUnit_prod_signed`, `rayDilogLimitCoeff`, `rayDilogLimitCoeff_recurrence`,
  `rayDilogLimitCoeff_two`, `coneDilog`, `coneQuantumDilogRep1`, `coneQuantumDilogRep`:
  monotone-convergent infinite-product quantum dilogarithm
  `E(σ U_γ) = ∏_{n=0}^∞ (1 - q^{n+1/2} σ U_γ)⁻¹` on all nonzero cone charges in
  `CompletedConeQT m qHalfHalfUnit` (`m = 1, 2`, `σ ∈ {1, -1}`) at `ℏ = i log(2) / π`
  (`q = 1 / 4`, `q^{1/2} = 1 / 2`).
* `nonvacuity_lemma6_2_rank1_hypotheses`, `disprove_lemma6_2_rank1`,
  `disprove_lemma6_2_rank1_swapped_order`: joint non-vacuity and disproofs of both outer orderings
  for the `v3` `|m| = 1` pentagon claim (`2 / 9 ≠ 14 / 9` at `(1, 1)` and `128 / 135 ≠ 38 / 135`
  at `(2, 1)`).
* `nonvacuity_lemma6_2_hypotheses`, `disprove_lemma6_2_mutation_sequence`,
  `disprove_lemma6_2_mutation_sequence_swapped`, `disprove_lemma6_2_three_factor`,
  `disprove_lemma6_2_swapped_order`: joint non-vacuity and disproofs of arbitrary finite cluster
  mutation sequences and explicit three-factor splittings at pairing `m = 2 > 1`.
* `safTreeProduct`, `InductiveSplittingClaimV3`, `disprove_lemma6_3_indstep`: recursive split
  attractor tree product and formal disproof of the `v3` inductive factorization step at tree
  depth `1` (`k = 0`, `m = 2`).
* `SplitAttractorTree.node_depth_gt_left`, `SplitAttractorTree.node_depth_gt_right`,
  `SplitAttractorTree.leafCount_le_two_pow_depth`: depth and leaf-count bounds for split attractor
  trees.

## Source correspondence

* Definition 6.1 (`main.tex:255–257`): `SplitAttractorTree.node_depth_gt_left`,
  `SplitAttractorTree.node_depth_gt_right`, `SplitAttractorTree.leafCount_le_two_pow_depth`.
* Lemma 6.2 (`\label{lem:local}`, `main.tex:259–273`): `nonvacuity_lemma6_2_rank1_hypotheses`,
  `disprove_lemma6_2_rank1`, `disprove_lemma6_2_rank1_swapped_order`,
  `nonvacuity_lemma6_2_hypotheses`, `disprove_lemma6_2_mutation_sequence`,
  `disprove_lemma6_2_mutation_sequence_swapped`, `disprove_lemma6_2_three_factor`,
  `disprove_lemma6_2_swapped_order`.
* Lemma 6.3 (`\label{lem:indstep}`, `main.tex:275–287`):
  `safTreeProduct`, `InductiveSplittingClaimV3`, `disprove_lemma6_3_indstep`.

## Formalization notes

Lemma 6.2 (`lem:local`, `main.tex:259–273`) and Lemma 6.3 (`lem:indstep`, `main.tex:275–287`) are
refuted on `CompletedConeQT` by `disprove_lemma6_2_rank1`, `disprove_lemma6_2_mutation_sequence`,
and `disprove_lemma6_3_indstep`; see `Papers/arxiv_2606_29190/README.md`.
-/

@[expose] public section

noncomputable section

open scoped Topology

section RaySeriesAndDilog

/-- Partial-product Taylor coefficients of `∏_{n=0}^{N-1} (1 - (1/4)^n (1/2) X)⁻¹`. -/
def dilogPartialCoeff : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | N + 1, k => ∑ x ∈ Finset.antidiagonal k,
      dilogPartialCoeff N x.1 * ((1 / 4 : ℝ) ^ N * (1 / 2)) ^ x.2

/-- Signed partial-product coefficients of `∏_{n=0}^{N-1} (1 - (1/4)^n (1/2) σ X)⁻¹`. -/
def dilogPartialCoeffSigned (σ : ℤ) : ℕ → ℕ → ℂ
  | 0, k => if k = 0 then 1 else 0
  | N + 1, k => ∑ x ∈ Finset.antidiagonal k,
      dilogPartialCoeffSigned σ N x.1 * ((1 / 4 : ℂ) ^ N * (1 / 2) * (σ : ℂ)) ^ x.2

/-- Signed partial-product coefficients factor as `σ^k * dilogPartialCoeff N k`. -/
theorem dilogPartialCoeffSigned_eq (σ : ℤ) (N k : ℕ) :
    dilogPartialCoeffSigned σ N k = (σ : ℂ) ^ k * (dilogPartialCoeff N k : ℂ) := by
  induction N generalizing k with
  | zero => dsimp only [dilogPartialCoeffSigned, dilogPartialCoeff]; split_ifs with hk <;> simp [hk]
  | succ N ih =>
    dsimp only [dilogPartialCoeffSigned, dilogPartialCoeff]
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [ih x.1, ← Finset.mem_antidiagonal.mp hx, pow_add, mul_pow]; ring

private lemma dilogPartialCoeff_nonneg (N k : ℕ) : 0 ≤ dilogPartialCoeff N k := by
  induction N generalizing k with
  | zero => dsimp only [dilogPartialCoeff]; by_cases hk : k = 0 <;> simp [hk]
  | succ N ih =>
    dsimp only [dilogPartialCoeff]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih x.1) (by positivity)

private lemma dilogPartialCoeff_mono (k : ℕ) : Monotone (fun N ↦ dilogPartialCoeff N k) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  dsimp only [dilogPartialCoeff]
  have hmem : (k, 0) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (Nat.add_zero k)
  have hle := Finset.single_le_sum
    (f := fun x : ℕ × ℕ ↦ dilogPartialCoeff N x.1 * ((1 / 4 : ℝ) ^ N * (1 / 2)) ^ x.2)
    (fun x _ ↦ mul_nonneg (dilogPartialCoeff_nonneg N x.1) (by positivity)) hmem
  simpa using hle

private lemma one_sub_mul_sum_antidiagonal_pow (r : ℝ) (k : ℕ) :
    (1 - r) * (∑ x ∈ Finset.antidiagonal k, r ^ x.2) = 1 - r ^ (k + 1) := by
  induction k with
  | zero =>
    rw [sum_antidiagonal_zero_nat]
    ring
  | succ m ih =>
    rw [Finset.Nat.sum_antidiagonal_succ, mul_add, ih]
    ring

private def dilogUpperProd : ℕ → ℝ
  | 0 => 1
  | N + 1 => dilogUpperProd N * (1 - (1 / 4 : ℝ) ^ N * (1 / 2))⁻¹

private lemma dilogUpperProd_nonneg (N : ℕ) : 0 ≤ dilogUpperProd N := by
  induction N with
  | zero => norm_num [dilogUpperProd]
  | succ N ih =>
    dsimp only [dilogUpperProd]
    have hpow : (1 / 4 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpos : 0 < 1 - (1 / 4 : ℝ) ^ N * (1 / 2) := by linarith
    exact mul_nonneg ih (inv_nonneg.mpr hpos.le)

private lemma dilogPartialCoeff_le_upperProd (N k : ℕ) :
    dilogPartialCoeff N k ≤ dilogUpperProd N := by
  induction N generalizing k with
  | zero => dsimp only [dilogPartialCoeff, dilogUpperProd]; by_cases hk : k = 0 <;> simp [hk]
  | succ N ih =>
    dsimp only [dilogPartialCoeff, dilogUpperProd]
    set r : ℝ := (1 / 4 : ℝ) ^ N * (1 / 2)
    have hr_nonneg : 0 ≤ r := by positivity
    have hpow_le : (1 / 4 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hr_lt : 0 < 1 - r := by
      dsimp only [r]
      linarith
    have hsum_le :
        (∑ x ∈ Finset.antidiagonal k, dilogPartialCoeff N x.1 * r ^ x.2) ≤
          dilogUpperProd N * ∑ x ∈ Finset.antidiagonal k, r ^ x.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_right (ih x.1) (pow_nonneg hr_nonneg x.2)
    have hgeom_le : (∑ x ∈ Finset.antidiagonal k, r ^ x.2) ≤ (1 - r)⁻¹ := by
      have hid := one_sub_mul_sum_antidiagonal_pow r k
      have hrk : 0 ≤ r ^ (k + 1) := pow_nonneg hr_nonneg (k + 1)
      have hmul : (1 - r) * (∑ x ∈ Finset.antidiagonal k, r ^ x.2) ≤ 1 := by linarith
      calc
        (∑ x ∈ Finset.antidiagonal k, r ^ x.2) =
            (1 - r)⁻¹ * ((1 - r) * ∑ x ∈ Finset.antidiagonal k, r ^ x.2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr_lt.ne', one_mul]
        _ ≤ (1 - r)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hr_lt.le)
        _ = (1 - r)⁻¹ := mul_one _
    exact hsum_le.trans (mul_le_mul_of_nonneg_left hgeom_le (dilogUpperProd_nonneg N))

private lemma dilogUpperProd_le_exp (N : ℕ) :
    dilogUpperProd N ≤ Real.exp ((4 / 3 : ℝ) - (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ N) := by
  induction N with
  | zero =>
    norm_num [dilogUpperProd]
  | succ N ih =>
    dsimp only [dilogUpperProd]
    set r : ℝ := (1 / 4 : ℝ) ^ N * (1 / 2)
    have hpow_le : (1 / 4 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_half : r ≤ 1 / 2 := by
      dsimp only [r]
      linarith
    have hr_pos : 0 < 1 - r := by linarith
    have hinv_exp : (1 - r)⁻¹ ≤ Real.exp (2 * r) := by
      rw [inv_le_iff_one_le_mul₀' hr_pos]
      have hexp : 1 + 2 * r ≤ Real.exp (2 * r) := by
        linarith [Real.add_one_le_exp (2 * r)]
      have hquad : 1 ≤ (1 - r) * (1 + 2 * r) := by nlinarith
      exact hquad.trans (mul_le_mul_of_nonneg_left hexp hr_pos.le)
    have hprod :
        dilogUpperProd N * (1 - r)⁻¹ ≤
          Real.exp ((4 / 3 : ℝ) - (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ N) * Real.exp (2 * r) :=
      mul_le_mul ih hinv_exp (inv_nonneg.mpr hr_pos.le) (Real.exp_pos _).le
    rw [← Real.exp_add] at hprod
    have hexp_eq :
        ((4 / 3 : ℝ) - (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ N) + 2 * r =
          (4 / 3 : ℝ) - (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (N + 1) := by
      dsimp only [r]
      ring
    rwa [hexp_eq] at hprod

/-- Limit coefficients `c_k = ⨆ N, dilogPartialCoeff N k` of the infinite-product quantum
dilogarithm at `q = 1 / 4`, `q^{1/2} = 1 / 2`. -/
def rayDilogLimitCoeff (k : ℕ) : ℝ :=
  ⨆ N : ℕ, dilogPartialCoeff N k

private lemma bddAbove_dilogPartialCoeff (k : ℕ) :
    BddAbove (Set.range fun N : ℕ ↦ dilogPartialCoeff N k) := by
  refine ⟨Real.exp (4 / 3), ?_⟩
  rintro _ ⟨N, rfl⟩
  have h1 := (dilogPartialCoeff_le_upperProd N k).trans (dilogUpperProd_le_exp N)
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hpow : 0 ≤ (1 / 4 : ℝ) ^ N := by positivity
  linarith

/-- Convergence of the partial-product coefficients `dilogPartialCoeff N k` to
`rayDilogLimitCoeff k` in `ℂ`. -/
theorem tendsto_dilogPartialCoeff (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ (dilogPartialCoeff N k : ℂ))
      Filter.atTop (nhds (rayDilogLimitCoeff k : ℂ)) := by
  rw [rayDilogLimitCoeff]
  exact (Complex.continuous_ofReal.continuousAt.tendsto).comp
    (tendsto_atTop_ciSup (dilogPartialCoeff_mono k) (bddAbove_dilogPartialCoeff k))

/-- Constant term normalization `dilogPartialCoeff N 0 = 1`. -/
theorem dilogPartialCoeff_zero (N : ℕ) : dilogPartialCoeff N 0 = 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    dsimp only [dilogPartialCoeff]
    rw [sum_antidiagonal_zero_nat, ih]
    norm_num

/-- Constant term normalization `rayDilogLimitCoeff 0 = 1`. -/
theorem rayDilogLimitCoeff_zero : rayDilogLimitCoeff 0 = 1 := by
  rw [rayDilogLimitCoeff]
  have ht1 := tendsto_atTop_ciSup (dilogPartialCoeff_mono 0) (bddAbove_dilogPartialCoeff 0)
  have ht2 : Filter.Tendsto (fun N : ℕ ↦ dilogPartialCoeff N 0) Filter.atTop (nhds 1) := by
    simp_rw [dilogPartialCoeff_zero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht1 ht2

/-- Linear term formula `dilogPartialCoeff N 1 = (1 / 2) * ∑_{n < N} (1 / 4)^n`. -/
theorem dilogPartialCoeff_one (N : ℕ) :
    dilogPartialCoeff N 1 = (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, (1 / 4 : ℝ) ^ n := by
  induction N with
  | zero => simp [dilogPartialCoeff]
  | succ N ih =>
    dsimp only [dilogPartialCoeff]
    rw [sum_antidiagonal_one_nat, dilogPartialCoeff_zero N, ih, Finset.sum_range_succ]
    ring

/-- Linear limit coefficient `rayDilogLimitCoeff 1 = 2 / 3`. -/
theorem rayDilogLimitCoeff_one : rayDilogLimitCoeff 1 = 2 / 3 := by
  rw [rayDilogLimitCoeff]
  have ht1 := tendsto_atTop_ciSup (dilogPartialCoeff_mono 1) (bddAbove_dilogPartialCoeff 1)
  have hsum : HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) (1 - (1 / 4 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hval : (1 - (1 / 4 : ℝ))⁻¹ = (4 / 3 : ℝ) := by norm_num
  rw [hval] at hsum
  have ht2 : Filter.Tendsto (fun N : ℕ ↦ dilogPartialCoeff N 1)
      Filter.atTop (nhds (2 / 3 : ℝ)) := by
    simp_rw [dilogPartialCoeff_one]
    convert Filter.Tendsto.const_mul (1 / 2 : ℝ) hsum.tendsto_sum_nat using 1
    norm_num
  exact tendsto_nhds_unique ht1 ht2

/-- Series supported along multiples `scaleBideg k γ` of a ray `γ ∈ ℕ × ℕ`. -/
def raySeries {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) (s : ℕ → ℂ) : CompletedConeQT m qHalf :=
  ⟨fun p ↦ ∑ k ∈ Finset.range (p.1 + p.2 + 1), if scaleBideg k γ = p then s k else 0⟩

@[simp]
theorem raySeries_coeff {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) (s : ℕ → ℂ) (p : ℕ × ℕ) :
    (raySeries (m := m) (qHalf := qHalf) γ s).coeff p =
      ∑ k ∈ Finset.range (p.1 + p.2 + 1), if scaleBideg k γ = p then s k else 0 := rfl

private lemma sum_pos_of_ne_zero {γ : ℕ × ℕ} (hγ : γ ≠ (0, 0)) : 0 < γ.1 + γ.2 := by
  rcases γ with ⟨g₁, g₂⟩
  have hne : g₁ ≠ 0 ∨ g₂ ≠ 0 := by
    by_contra h
    push Not at h
    exact hγ (Prod.ext h.1 h.2)
  omega

private lemma sum_antidiagonal_two_nat {α : Type*} [AddCommMonoid α] (g : ℕ × ℕ → α) :
    ∑ x ∈ Finset.antidiagonal 2, g x = g (0, 2) + g (1, 1) + g (2, 0) := by
  rw [Finset.Nat.sum_antidiagonal_succ, sum_antidiagonal_one_nat, ← add_assoc]

private lemma raySeries_e1_coeff {m : ℤ} {qHalf : ℂˣ} (s : ℕ → ℂ) (i j : ℕ) :
    (raySeries (m := m) (qHalf := qHalf) (1, 0) s).coeff (i, j) =
      if j = 0 then s i else 0 := by
  rw [raySeries_coeff]
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte]; rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hj, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hj]

private lemma raySeries_e2_coeff {m : ℤ} {qHalf : ℂˣ} (s : ℕ → ℂ) (i j : ℕ) :
    (raySeries (m := m) (qHalf := qHalf) (0, 1) s).coeff (i, j) =
      if i = 0 then s j else 0 := by
  rw [raySeries_coeff]
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte]; rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hi]

private lemma raySeries_e12_coeff {m : ℤ} {qHalf : ℂˣ} (s : ℕ → ℂ) (i j : ℕ) :
    (raySeries (m := m) (qHalf := qHalf) (1, 1) s).coeff (i, j) =
      if i = j then s i else 0 := by
  rw [raySeries_coeff]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : scaleBideg k (1, 1) ≠ (i, j) := fun h ↦
      hij ((congrArg Prod.fst h).symm.trans (by simpa using congrArg Prod.snd h))
    simp only [hne, ↓reduceIte]

private lemma coeff_finset_sum {m : ℤ} {qHalf : ℂˣ} {ι : Type*} (I : Finset ι)
    (F : ι → CompletedConeQT m qHalf) (p : ℕ × ℕ) :
    (∑ i ∈ I, F i).coeff p = ∑ i ∈ I, (F i).coeff p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cone_add_coeff, ih]

private lemma raySeries_eq_trunc_coeff {m : ℤ} {qHalf : ℂˣ} {γ : ℕ × ℕ} (hγ : γ ≠ (0, 0))
    (N : ℕ) (s : ℕ → ℂ) {p : ℕ × ℕ} (hp : p.1 + p.2 < N) :
    (raySeries (m := m) (qHalf := qHalf) γ s).coeff p =
      (∑ k ∈ Finset.range N, s k • coneMonomial (m := m) (qHalf := qHalf) (scaleBideg k γ)).coeff
        p := by
  have hγ_pos : 0 < γ.1 + γ.2 := sum_pos_of_ne_zero hγ
  rw [raySeries_coeff, coeff_finset_sum]
  have hsub : Finset.range (p.1 + p.2 + 1) ⊆ Finset.range N :=
    Finset.range_mono (Nat.succ_le_of_lt hp)
  refine (Finset.sum_subset hsub ?_).trans ?_
  · intro k hkN hkp
    rw [Finset.mem_range] at hkN hkp
    have hne : scaleBideg k γ ≠ p := by
      intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      simp only [scaleBideg_apply] at h1 h2
      nlinarith
    simp only [hne, ↓reduceIte]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [cone_smul_coeff, coneMonomial_coeff]
    by_cases heq : scaleBideg k γ = p
    · subst heq
      simp
    · simp only [heq, Ne.symm heq, ↓reduceIte, mul_zero]

/-- Cauchy convolution multiplication law for two formal ray series supported along the same
nonzero ray `γ ∈ ℕ × ℕ`. -/
theorem raySeries_mul {m : ℤ} {qHalf : ℂˣ} {γ : ℕ × ℕ} (hγ : γ ≠ (0, 0))
    (s₁ s₂ : ℕ → ℂ) :
    raySeries (m := m) (qHalf := qHalf) γ s₁ * raySeries γ s₂ =
      raySeries γ (fun k ↦ ∑ x ∈ Finset.antidiagonal k, s₁ x.1 * s₂ x.2) := by
  have hγ_pos : 0 < γ.1 + γ.2 := sum_pos_of_ne_zero hγ
  refine CompletedConeQT.ext (funext fun p ↦ ?_)
  set N : ℕ := p.1 + p.2 + 1
  let P₁ : CompletedConeQT m qHalf :=
    ∑ k ∈ Finset.range N, s₁ k • coneMonomial (scaleBideg k γ)
  let P₂ : CompletedConeQT m qHalf :=
    ∑ k ∈ Finset.range N, s₂ k • coneMonomial (scaleBideg k γ)
  have hp_mul : (raySeries (m := m) (qHalf := qHalf) γ s₁ * raySeries γ s₂).coeff p =
      (P₁ * P₂).coeff p := by
    rw [cone_mul_coeff, cone_mul_coeff]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have ha' := Finset.mem_antidiagonal.mp ha
    have hb' := Finset.mem_antidiagonal.mp hb
    rw [raySeries_eq_trunc_coeff hγ N s₁ (by omega), raySeries_eq_trunc_coeff hγ N s₂ (by omega)]
  rw [hp_mul]
  have hpoly : P₁ * P₂ =
      ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
        (s₁ k₁ * s₂ k₂) • coneMonomial (scaleBideg (k₁ + k₂) γ) := by
    dsimp only [P₁, P₂]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, coneMonomial_mul,
      coneTwist_scaleBideg, one_smul]
    congr 2
    ext <;> simp [Nat.add_mul]
  rw [hpoly, coeff_finset_sum, raySeries_coeff]
  simp_rw [coeff_finset_sum, cone_smul_coeff, coneMonomial_coeff]
  have hsmul_inj (j₁ j₂ : ℕ) : scaleBideg j₁ γ = scaleBideg j₂ γ ↔ j₁ = j₂ := by
    refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [scaleBideg_apply] at h1 h2
    exact Nat.eq_of_mul_eq_mul_right hγ_pos (by linarith)
  by_cases hp : ∃ k : ℕ, scaleBideg k γ = p
  · rcases hp with ⟨k, rfl⟩
    have hkN : k < N := by
      simp only [N, scaleBideg_apply]
      nlinarith
    symm
    rw [Finset.sum_eq_single k ?_ ?_]
    · simp only [↓reduceIte]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ s₁ i * s₂ j)]
      have hsub : Finset.range (k + 1) ⊆ Finset.range N :=
        Finset.range_mono (Nat.succ_le_of_lt hkN)
      refine (Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_).trans (Finset.sum_subset hsub ?_)
      · rw [Finset.mem_range] at hk₁
        symm
        rw [Finset.sum_eq_single (k - k₁) ?_ ?_]
        · have hγ_eq : scaleBideg k γ = scaleBideg (k₁ + (k - k₁)) γ :=
            congrArg (scaleBideg · γ) (by omega)
          simp only [hγ_eq, ↓reduceIte, mul_one]
        · intro k₂ _ hk₂ne
          have hne : scaleBideg k γ ≠ scaleBideg (k₁ + k₂) γ := fun heq ↦
            hk₂ne (by have := (hsmul_inj k (k₁ + k₂)).mp heq; omega)
          simp only [hne, ↓reduceIte, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro k₁ hk₁N hk₁k
        rw [Finset.mem_range] at hk₁N hk₁k
        refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
        have hne : scaleBideg k γ ≠ scaleBideg (k₁ + k₂) γ := fun heq ↦
          hk₁k (by have := (hsmul_inj k (k₁ + k₂)).mp heq; omega)
        simp only [hne, ↓reduceIte, mul_zero]
    · intro j _ hjk
      have hne : scaleBideg j γ ≠ scaleBideg k γ := mt (hsmul_inj j k).mp hjk
      simp only [hne, ↓reduceIte]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hkN) hnot
  · push Not at hp
    have hrhs :
        (∑ k ∈ Finset.range (p.1 + p.2 + 1),
          if scaleBideg k γ = p then ∑ x ∈ Finset.antidiagonal k, s₁ x.1 * s₂ x.2 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp only [hp k, ↓reduceIte]
    rw [hrhs]
    refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ ?_
    simp only [Ne.symm (hp (k₁ + k₂)), ↓reduceIte, mul_zero]

private lemma raySeries_one {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) :
    raySeries (m := m) (qHalf := qHalf) γ (fun k ↦ if k = 0 then 1 else 0) = 1 := by
  refine CompletedConeQT.ext (funext fun p ↦ ?_)
  rw [raySeries_coeff, cone_one_coeff]
  by_cases hp : p = (0, 0)
  · subst hp; rw [Finset.sum_eq_single 0] <;> simp_all
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk0 : k = 0 <;> [subst hk0; simp [hk0]]
    simp [Ne.symm hp]

private lemma raySeries_affine {m : ℤ} {qHalf : ℂˣ} {γ : ℕ × ℕ} (hγ : γ ≠ (0, 0)) (a : ℂ) :
    raySeries (m := m) (qHalf := qHalf) γ
      (fun k ↦ if k = 0 then 1 else if k = 1 then -a else 0) =
      1 - a • coneMonomial γ := by
  have hγ_pos : 0 < γ.1 + γ.2 := sum_pos_of_ne_zero hγ
  refine CompletedConeQT.ext (funext fun p ↦ ?_)
  rw [raySeries_coeff, cone_sub_coeff, cone_one_coeff, cone_smul_coeff, coneMonomial_coeff]
  by_cases hp0 : p = (0, 0)
  · subst hp0
    have hneγ : (0, 0) ≠ γ := Ne.symm hγ
    rw [Finset.sum_eq_single 0 ?_ ?_]
    · simp [hneγ]
    · intro k _ hk0
      have hne : scaleBideg k γ ≠ (0, 0) := by
        intro heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        simp only [scaleBideg_apply] at h1 h2
        have hsum : k * (γ.1 + γ.2) = 0 := by linarith
        rcases mul_eq_zero.mp hsum with rfl | h0
        · exact hk0 rfl
        · omega
      simp only [hne, ↓reduceIte]
    · simp
  · by_cases hpγ : p = γ
    · subst p
      rw [Finset.sum_eq_single 1 ?_ ?_]
      · have hscale1 : scaleBideg 1 γ = γ := Prod.ext (Nat.one_mul _) (Nat.one_mul _)
        rw [hscale1]
        simp [hp0]
      · intro k _ hk1
        have hne : scaleBideg k γ ≠ γ := by
          intro heq
          apply hk1
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          simp only [scaleBideg_apply] at h1 h2
          have hsum : k * (γ.1 + γ.2) = 1 * (γ.1 + γ.2) := by linarith
          exact Nat.eq_of_mul_eq_mul_right hγ_pos hsum
        simp only [hne, ↓reduceIte]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_range]
        omega
    · simp only [hp0, hpγ, ↓reduceIte, mul_zero, sub_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk0 : k = 0
      · subst hk0
        simp [Ne.symm hp0]
      · by_cases hk1 : k = 1
        · subst hk1
          have hscale1 : scaleBideg 1 γ = γ := Prod.ext (Nat.one_mul _) (Nat.one_mul _)
          rw [hscale1]
          simp [Ne.symm hpγ]
        · simp [hk0, hk1]

private lemma affine_cauchy_geom (a : ℂ) (k : ℕ) :
    (∑ x ∈ Finset.antidiagonal k,
      (if x.1 = 0 then (1 : ℂ) else if x.1 = 1 then -a else 0) * a ^ x.2) =
    if k = 0 then 1 else 0 := by
  rcases k with _ | n
  · rw [sum_antidiagonal_zero_nat]
    simp
  · have hsucc : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [hsucc, ↓reduceIte]
    rw [Finset.Nat.sum_antidiagonal_succ]
    rcases n with _ | l
    · rw [sum_antidiagonal_zero_nat]
      simp
    · rw [Finset.Nat.sum_antidiagonal_succ]
      have htail :
          (∑ p ∈ Finset.antidiagonal l,
            (if p.1 + 1 + 1 = 0 then (1 : ℂ) else if p.1 + 1 + 1 = 1 then -a else 0) *
              a ^ p.2) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        simp
      rw [htail, add_zero]
      have h10 : (1 : ℕ) ≠ 0 := by decide
      simp only [↓reduceIte, h10]
      ring

/-- Invertible affine factor `1 - a • U_γ` in `(CompletedConeQT m qHalf)ˣ` for any nonzero bidegree
`γ ≠ (0, 0)`, with geometric inverse `∑_{k ≥ 0} a^k U_{k γ}`. -/
def coneAffineUnit {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) (hγ : γ ≠ (0, 0)) (a : ℂ) :
    (CompletedConeQT m qHalf)ˣ where
  val := 1 - a • coneMonomial γ
  inv := raySeries γ (fun k ↦ a ^ k)
  val_inv := by
    rw [← raySeries_affine hγ a, raySeries_mul hγ]
    simp_rw [affine_cauchy_geom]
    exact raySeries_one γ
  inv_val := by
    rw [← raySeries_affine hγ a, raySeries_mul hγ]
    have hcomm :
        (fun k : ℕ ↦ ∑ x ∈ Finset.antidiagonal k,
          a ^ x.1 * (if x.2 = 0 then (1 : ℂ) else if x.2 = 1 then -a else 0)) =
        fun k : ℕ ↦ if k = 0 then 1 else 0 := by
      ext k
      rw [← Finset.Nat.sum_antidiagonal_swap]
      have hswap :
          (∑ p ∈ Finset.antidiagonal k,
            a ^ p.swap.1 * (if p.swap.2 = 0 then (1 : ℂ) else if p.swap.2 = 1 then -a else 0)) =
          ∑ p ∈ Finset.antidiagonal k,
            (if p.1 = 0 then (1 : ℂ) else if p.1 = 1 then -a else 0) * a ^ p.2 :=
        Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      rw [hswap, affine_cauchy_geom]
    rw [hcomm]
    exact raySeries_one γ

/-- Finite product `∏_{n < N} (1 - (1/4)^n (1/2) σ U_γ)⁻¹` as a signed ray series. -/
theorem partial_prod_coneAffineUnit_signed {m : ℤ} {qHalf : ℂˣ} (σ : ℤ)
    (γ : ℕ × ℕ) (hγ : γ ≠ (0, 0)) (N : ℕ) :
    ((List.range N).map (fun n : ℕ ↦
      (((coneAffineUnit (m := m) (qHalf := qHalf) γ hγ
        ((1 / 4 : ℂ) ^ n * (1 / 2) * (σ : ℂ)))⁻¹ : (CompletedConeQT m qHalf)ˣ) :
        CompletedConeQT m qHalf))).prod =
      raySeries γ (fun k ↦ dilogPartialCoeffSigned σ N k) := by
  induction N with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.prod_nil]
    have h0 : (fun k ↦ dilogPartialCoeffSigned σ 0 k) = fun k ↦ if k = 0 then 1 else 0 := rfl
    rw [h0, raySeries_one]
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih]
    change raySeries γ (fun k ↦ dilogPartialCoeffSigned σ N k) *
        raySeries γ (fun k ↦ ((1 / 4 : ℂ) ^ N * (1 / 2) * (σ : ℂ)) ^ k) =
      raySeries γ (fun k ↦ dilogPartialCoeffSigned σ (N + 1) k)
    rw [raySeries_mul hγ]; rfl

/-- The finite product `∏_{n < N} (1 - (1/4)^n (1/2) U_γ)⁻¹` equals the ray series with
coefficients `dilogPartialCoeff N k`. -/
theorem partial_prod_coneAffineUnit {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) (hγ : γ ≠ (0, 0))
    (N : ℕ) :
    ((List.range N).map (fun n : ℕ ↦
      (((coneAffineUnit (m := m) (qHalf := qHalf) γ hγ
        ((1 / 4 : ℂ) ^ n * (1 / 2)))⁻¹ : (CompletedConeQT m qHalf)ˣ) :
        CompletedConeQT m qHalf))).prod =
      raySeries γ (fun k ↦ (dilogPartialCoeff N k : ℂ)) := by
  simpa [dilogPartialCoeffSigned_eq] using
    partial_prod_coneAffineUnit_signed (m := m) (qHalf := qHalf) 1 γ hγ N

private lemma partial_prod_coneAffineUnit_shift {m : ℤ} {qHalf : ℂˣ} (N : ℕ) :
    ((List.range N).map (fun n : ℕ ↦
      (((coneAffineUnit (m := m) (qHalf := qHalf) (1, 0) (by decide)
        ((1 / 4 : ℂ) ^ (n + 1) * (1 / 2)))⁻¹ : (CompletedConeQT m qHalf)ˣ) :
        CompletedConeQT m qHalf))).prod =
      raySeries (1, 0) (fun k ↦ (1 / 4 : ℂ) ^ k * (dilogPartialCoeff N k : ℂ)) := by
  induction N with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.prod_nil]
    have h0 : (fun k ↦ (1 / 4 : ℂ) ^ k * (dilogPartialCoeff 0 k : ℂ)) =
        fun k ↦ if k = 0 then 1 else 0 := by
      ext k; by_cases hk : k = 0 <;> simp [dilogPartialCoeff, hk]
    rw [h0, raySeries_one]
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih]
    change raySeries (1, 0) (fun k ↦ (1 / 4 : ℂ) ^ k * (dilogPartialCoeff N k : ℂ)) *
        raySeries (1, 0) (fun k ↦ ((1 / 4 : ℂ) ^ (N + 1) * (1 / 2)) ^ k) =
      raySeries (1, 0) (fun k ↦ (1 / 4 : ℂ) ^ k * (dilogPartialCoeff (N + 1) k : ℂ))
    rw [raySeries_mul (by decide)]
    congr 1
    ext k
    dsimp only [dilogPartialCoeff]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    rw [← hsum, pow_add, pow_succ, mul_assoc, mul_pow]
    ring

/-- The quantum dilogarithm limit coefficients satisfy the `q`-Pochhammer recurrence
`(1 - (1 / 4)^(k + 1)) * c_{k + 1} = (1 / 2) * c_k`. -/
theorem rayDilogLimitCoeff_recurrence (k : ℕ) :
    (1 - (1 / 4 : ℝ) ^ (k + 1)) * rayDilogLimitCoeff (k + 1) =
      (1 / 2 : ℝ) * rayDilogLimitCoeff k := by
  have hstep (N : ℕ) :
      (dilogPartialCoeff (N + 1) (k + 1) : ℂ) -
        (1 / 2 : ℂ) * (dilogPartialCoeff (N + 1) k : ℂ) =
      (1 / 4 : ℂ) ^ (k + 1) * (dilogPartialCoeff N (k + 1) : ℂ) := by
    let u0 : (CompletedConeQT 1 1)ˣ :=
      coneAffineUnit (m := 1) (qHalf := 1) (1, 0) (by decide) ((1 / 4 : ℂ) ^ 0 * (1 / 2))
    have hprod := partial_prod_coneAffineUnit (m := 1) (qHalf := 1) (1, 0) (by decide) (N + 1)
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map] at hprod
    have hshift := partial_prod_coneAffineUnit_shift (m := 1) (qHalf := 1) N
    have hprod' : ((u0⁻¹ : (CompletedConeQT 1 1)ˣ) : CompletedConeQT 1 1) *
        raySeries (1, 0) (fun j ↦ (1 / 4 : ℂ) ^ j * (dilogPartialCoeff N j : ℂ)) =
        raySeries (1, 0) (fun j ↦ (dilogPartialCoeff (N + 1) j : ℂ)) := by
      simpa only [Function.comp_def, hshift] using hprod
    have hmul : (u0 : CompletedConeQT 1 1) *
        raySeries (1, 0) (fun j ↦ (dilogPartialCoeff (N + 1) j : ℂ)) =
        raySeries (1, 0) (fun j ↦ (1 / 4 : ℂ) ^ j * (dilogPartialCoeff N j : ℂ)) := by
      rw [← hprod', ← mul_assoc, Units.mul_inv, one_mul]
    have hu0_eq : (u0 : CompletedConeQT 1 1) =
        raySeries (1, 0) (fun j ↦ if j = 0 then (1 : ℂ) else if j = 1 then -(1 / 2) else 0) := by
      rw [raySeries_affine (by decide) (1 / 2 : ℂ)]
      change 1 - ((1 / 4 : ℂ) ^ 0 * (1 / 2)) • coneMonomial (1, 0) =
        1 - (1 / 2 : ℂ) • coneMonomial (1, 0)
      norm_num
    rw [hu0_eq, raySeries_mul (by decide)] at hmul
    have hcoeff := congrArg (fun f : CompletedConeQT 1 1 ↦ f.coeff (k + 1, 0)) hmul
    simp only [raySeries_e1_coeff, ↓reduceIte] at hcoeff
    rw [Finset.Nat.sum_antidiagonal_succ] at hcoeff
    have htail :
        (∑ x ∈ Finset.antidiagonal k,
          (if x.1 + 1 = 0 then (1 : ℂ) else if x.1 + 1 = 1 then -(1 / 2) else 0) *
            (dilogPartialCoeff (N + 1) x.2 : ℂ)) =
        -(1 / 2 : ℂ) * (dilogPartialCoeff (N + 1) k : ℂ) := by
      rw [Finset.sum_eq_single (0, k)]
      · simp
      · intro x hxmem hx
        have hx1 : x.1 ≠ 0 := fun h0 ↦ hx (by
          have hsum := Finset.mem_antidiagonal.mp hxmem
          exact Prod.ext h0 (by omega))
        simp [hx1]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add k)) hnot
    rw [htail] at hcoeff
    simpa [sub_eq_add_neg] using hcoeff
  have hlhs : Filter.Tendsto
      (fun N : ℕ ↦ (dilogPartialCoeff (N + 1) (k + 1) : ℂ) -
        (1 / 2 : ℂ) * (dilogPartialCoeff (N + 1) k : ℂ))
      Filter.atTop
      (nhds ((rayDilogLimitCoeff (k + 1) : ℂ) - (1 / 2 : ℂ) * (rayDilogLimitCoeff k : ℂ))) :=
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_dilogPartialCoeff (k + 1))).sub
      (((Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_dilogPartialCoeff k)).const_mul
        (1 / 2 : ℂ))
  have hrhs : Filter.Tendsto
      (fun N : ℕ ↦ (1 / 4 : ℂ) ^ (k + 1) * (dilogPartialCoeff N (k + 1) : ℂ))
      Filter.atTop
      (nhds ((1 / 4 : ℂ) ^ (k + 1) * (rayDilogLimitCoeff (k + 1) : ℂ))) :=
    (tendsto_dilogPartialCoeff (k + 1)).const_mul ((1 / 4 : ℂ) ^ (k + 1))
  have hlim : (rayDilogLimitCoeff (k + 1) : ℂ) - (1 / 2 : ℂ) * (rayDilogLimitCoeff k : ℂ) =
      (1 / 4 : ℂ) ^ (k + 1) * (rayDilogLimitCoeff (k + 1) : ℂ) := by
    simp_rw [hstep] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hr : rayDilogLimitCoeff (k + 1) - (1 / 2 : ℝ) * rayDilogLimitCoeff k =
      (1 / 4 : ℝ) ^ (k + 1) * rayDilogLimitCoeff (k + 1) :=
    Complex.ofReal_injective (by push_cast; exact hlim)
  linarith

/-- Quadratic limit coefficient `rayDilogLimitCoeff 2 = 16 / 45`. -/
theorem rayDilogLimitCoeff_two : rayDilogLimitCoeff 2 = 16 / 45 := by
  have h := rayDilogLimitCoeff_recurrence 1
  rw [rayDilogLimitCoeff_one] at h
  linarith

/-- Convergent quantum dilogarithm operator `E(x) = ∑_{k ≥ 0} c_k x^k` on the augmentation ideal
`{x | x.coeff (0, 0) = 0}` of `CompletedConeQT m qHalf` at `q = 1 / 4`, `q^{1/2} = 1 / 2`. -/
def coneDilog {m : ℤ} {qHalf : ℂˣ} (x : CompletedConeQT m qHalf) : CompletedConeQT m qHalf :=
  ⟨fun p ↦ if x.coeff (0, 0) = 0 then
    ∑ k ∈ Finset.range (p.1 + p.2 + 1), (rayDilogLimitCoeff k : ℂ) * (x ^ k).coeff p
  else 0⟩

private lemma coneDilog_smul_monomial_eq_raySeries {m : ℤ} {qHalf : ℂˣ}
    (γ : ℕ × ℕ) (hγ : γ ≠ (0, 0)) (c : ℂ) :
    coneDilog (c • coneMonomial (m := m) (qHalf := qHalf) γ) =
      raySeries γ (fun k ↦ (rayDilogLimitCoeff k : ℂ) * c ^ k) := by
  refine CompletedConeQT.ext (funext fun p ↦ ?_)
  have hc0 : (c • coneMonomial (m := m) (qHalf := qHalf) γ).coeff (0, 0) = 0 := by
    simp [Ne.symm hγ]
  dsimp only [coneDilog]
  simp only [hc0, ↓reduceIte, raySeries_coeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, coneMonomial_pow, cone_smul_coeff, coneMonomial_coeff]
  by_cases hk : scaleBideg k γ = p
  · subst hk; simp
  · simp only [hk, Ne.symm hk, ↓reduceIte, mul_zero]

/-- On any nonzero basis monomial `U_γ`, `coneDilog (U_γ)` equals the ray series with limit
coefficients `rayDilogLimitCoeff k`. -/
theorem coneDilog_monomial_eq_raySeries {m : ℤ} {qHalf : ℂˣ}
    (γ : ℕ × ℕ) (hγ : γ ≠ (0, 0)) :
    coneDilog (coneMonomial (m := m) (qHalf := qHalf) γ) =
      raySeries γ (fun k ↦ (rayDilogLimitCoeff k : ℂ)) := by
  simpa using coneDilog_smul_monomial_eq_raySeries (m := m) (qHalf := qHalf) γ hγ 1

/-- Convergence of `∏_{n=0}^{N-1} (1 - (1/4)^n (1/2) σ U_γ)⁻¹` to `coneDilog (σ • U_γ)`. -/
theorem tendsto_coneAffineUnit_prod_signed {m : ℤ} {qHalf : ℂˣ} (σ : ℤ)
    (γ : ℕ × ℕ) (hγ : γ ≠ (0, 0)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((List.range N).map (fun n : ℕ ↦
        (((coneAffineUnit (m := m) (qHalf := qHalf) γ hγ
          ((1 / 4 : ℂ) ^ n * (1 / 2) * (σ : ℂ)))⁻¹ : (CompletedConeQT m qHalf)ˣ) :
          CompletedConeQT m qHalf))).prod)
      Filter.atTop
      (nhds (coneDilog ((σ : ℂ) • coneMonomial (m := m) (qHalf := qHalf) γ))) := by
  rw [coneDilog_smul_monomial_eq_raySeries γ hγ (σ : ℂ)]
  simp_rw [partial_prod_coneAffineUnit_signed σ γ hγ, dilogPartialCoeffSigned_eq]
  have hind : Topology.IsInducing (CompletedConeQT.coeff (m := m) (qHalf := qHalf)) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
  intro p
  simp_rw [Function.comp_apply, raySeries_coeff]
  induction Finset.range (p.1 + p.2 + 1) using Finset.induction_on with
  | empty => simp
  | insert k J hk ih =>
    simp_rw [Finset.sum_insert hk]; refine Filter.Tendsto.add ?_ ih
    by_cases hkp : scaleBideg k γ = p <;> simp only [hkp, ↓reduceIte]
    · simpa [mul_comm] using (tendsto_dilogPartialCoeff k).const_mul ((σ : ℂ) ^ k)
    · exact tendsto_const_nhds

/-- Convergence of the finite products `∏_{n=0}^{N-1} (1 - (1/4)^n (1/2) U_γ)⁻¹` to
`coneDilog (coneMonomial γ)` in `CompletedConeQT m qHalf`. -/
theorem tendsto_coneAffineUnit_prod {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) (hγ : γ ≠ (0, 0)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((List.range N).map (fun n : ℕ ↦
        (((coneAffineUnit (m := m) (qHalf := qHalf) γ hγ
          ((1 / 4 : ℂ) ^ n * (1 / 2)))⁻¹ : (CompletedConeQT m qHalf)ˣ) :
          CompletedConeQT m qHalf))).prod)
      Filter.atTop (nhds (coneDilog (coneMonomial (m := m) (qHalf := qHalf) γ))) := by
  simpa using tendsto_coneAffineUnit_prod_signed (m := m) (qHalf := qHalf) 1 γ hγ

private lemma coneTruncHom_apply (m : ℤ) (qHalf : ℂˣ) (f : CompletedConeQT m qHalf) :
    coneTruncHom m qHalf f = coneTruncFun m qHalf f := rfl

private lemma coneTruncHom_dilog_e1 {m : ℤ} {qHalf : ℂˣ} :
    coneTruncHom m qHalf (coneDilog (coneMonomial (m := m) (qHalf := qHalf) (1, 0))) =
      1 + (2 / 3 : ℂ) • heisenbergParamE1 (((qHalf ^ m : ℂˣ) : ℂ)) := by
  rw [coneDilog_monomial_eq_raySeries (1, 0) (by decide), coneTruncHom_apply]
  refine HeisenbergParamTrunc4C.ext ?_ ?_ ?_ ?_
  · rw [coneTruncFun_c0, raySeries_e1_coeff]; simp [rayDilogLimitCoeff_zero]
  · rw [coneTruncFun_c1, raySeries_e1_coeff]; simp [rayDilogLimitCoeff_one]
  · rw [coneTruncFun_c2, raySeries_e1_coeff]; simp
  · rw [coneTruncFun_c12, raySeries_e1_coeff]; simp

private lemma coneTruncHom_dilog_e2 {m : ℤ} {qHalf : ℂˣ} :
    coneTruncHom m qHalf (coneDilog (coneMonomial (m := m) (qHalf := qHalf) (0, 1))) =
      1 + (2 / 3 : ℂ) • heisenbergParamE2 (((qHalf ^ m : ℂˣ) : ℂ)) := by
  rw [coneDilog_monomial_eq_raySeries (0, 1) (by decide), coneTruncHom_apply]
  refine HeisenbergParamTrunc4C.ext ?_ ?_ ?_ ?_
  · rw [coneTruncFun_c0, raySeries_e2_coeff]; simp [rayDilogLimitCoeff_zero]
  · rw [coneTruncFun_c1, raySeries_e2_coeff]; simp
  · rw [coneTruncFun_c2, raySeries_e2_coeff]; simp [rayDilogLimitCoeff_one]
  · rw [coneTruncFun_c12, raySeries_e2_coeff]; simp

private lemma coneTruncHom_dilog_e12 {m : ℤ} {qHalf : ℂˣ} :
    coneTruncHom m qHalf (coneDilog (coneMonomial (m := m) (qHalf := qHalf) (1, 1))) =
      1 + (2 / 3 : ℂ) • heisenbergParamE12 (((qHalf ^ m : ℂˣ) : ℂ)) := by
  rw [coneDilog_monomial_eq_raySeries (1, 1) (by decide), coneTruncHom_apply]
  refine HeisenbergParamTrunc4C.ext ?_ ?_ ?_ ?_
  · rw [coneTruncFun_c0, raySeries_e12_coeff]; simp [rayDilogLimitCoeff_zero]
  · rw [coneTruncFun_c1, raySeries_e12_coeff]; simp
  · rw [coneTruncFun_c2, raySeries_e12_coeff]; simp
  · rw [coneTruncFun_c12, raySeries_e12_coeff]; simp [rayDilogLimitCoeff_one]

private lemma coneTruncHom_dilog_smul_intermediate {m : ℤ} {qHalf : ℂˣ}
    {γ : ℕ × ℕ} (hγ0 : γ ≠ (0, 0)) (hγ1 : γ ≠ (1, 0)) (hγ2 : γ ≠ (0, 1)) (c : ℂ) :
    coneTruncHom m qHalf (coneDilog (c • coneMonomial (m := m) (qHalf := qHalf) γ)) =
      ⟨1, 0, 0, if γ = (1, 1) then c * (2 / 3 : ℂ) else 0⟩ := by
  rw [coneDilog_smul_monomial_eq_raySeries γ hγ0 c, coneTruncHom_apply]
  refine HeisenbergParamTrunc4C.ext ?_ ?_ ?_ ?_
  · simp [coneTruncFun_c0, rayDilogLimitCoeff_zero]
  · simp only [coneTruncFun_c1, raySeries_coeff]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [hγ1]
  · simp only [coneTruncFun_c2, raySeries_coeff]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [hγ2]
  · simp only [coneTruncFun_c12, raySeries_coeff]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h2 : ¬ ((1 + 1) * γ.1 = 1 ∧ (1 + 1) * γ.2 = 1) := by omega
    simp only [scaleBideg_apply, Nat.zero_mul, one_mul, Prod.mk.injEq, zero_ne_one, and_self,
      ↓reduceIte, zero_add, h2, add_zero, rayDilogLimitCoeff_one, pow_one]
    by_cases h11 : γ = (1, 1)
    · subst h11; simp [mul_comm]
    · have hne : ¬ (γ.1 = 1 ∧ γ.2 = 1) := fun h ↦ h11 (Prod.ext h.1 h.2)
      simp [h11, hne]

end RaySeriesAndDilog

section CounterexampleAndRefutations

/-- Invertible half-coupling unit `q^{1/2} = 1 / 2 ∈ ℂˣ` corresponding to `ℏ = i log(2) / π`. -/
def qHalfHalfUnit : ℂˣ where
  val := 1 / 2
  inv := 2
  val_inv := by norm_num
  inv_val := by norm_num

/-- Skew-symmetric Dirac–Schwinger–Zwanziger pairing `⟨γ₁, γ₂⟩ = γ₁.1 * γ₂.2 - γ₂.1 * γ₁.2`
with primitive pairing `⟨(1, 0), (0, 1)⟩ = 1`. -/
def heisenbergPairing1 (γ₁ γ₂ : ℤ × ℤ) : ℤ :=
  γ₁.1 * γ₂.2 - γ₂.1 * γ₁.2

private theorem heisenbergPairing1_skew (γ₁ γ₂ : ℤ × ℤ) :
    heisenbergPairing1 γ₁ γ₂ = -heisenbergPairing1 γ₂ γ₁ := by
  simp only [heisenbergPairing1]; ring

private theorem heisenbergPairing1_add_left (γ₁ γ₂ γ₃ : ℤ × ℤ) :
    heisenbergPairing1 (γ₁ + γ₂) γ₃ = heisenbergPairing1 γ₁ γ₃ + heisenbergPairing1 γ₂ γ₃ := by
  simp only [heisenbergPairing1, Prod.fst_add, Prod.snd_add]; ring

private theorem heisenbergPairing1_add_right (γ₁ γ₂ γ₃ : ℤ × ℤ) :
    heisenbergPairing1 γ₁ (γ₂ + γ₃) = heisenbergPairing1 γ₁ γ₂ + heisenbergPairing1 γ₁ γ₃ := by
  simp only [heisenbergPairing1, Prod.fst_add, Prod.snd_add]; ring

/-- Skew-symmetric Dirac–Schwinger–Zwanziger pairing `⟨γ₁, γ₂⟩ = 2 (γ₁.1 * γ₂.2 - γ₂.1 * γ₁.2)`
with primitive pairing `⟨(1, 0), (0, 1)⟩ = 2`. -/
def heisenbergPairing (γ₁ γ₂ : ℤ × ℤ) : ℤ :=
  2 * (γ₁.1 * γ₂.2 - γ₂.1 * γ₁.2)

private theorem heisenbergPairing_skew (γ₁ γ₂ : ℤ × ℤ) :
    heisenbergPairing γ₁ γ₂ = -heisenbergPairing γ₂ γ₁ := by
  simp only [heisenbergPairing]; ring

private theorem heisenbergPairing_add_left (γ₁ γ₂ γ₃ : ℤ × ℤ) :
    heisenbergPairing (γ₁ + γ₂) γ₃ = heisenbergPairing γ₁ γ₃ + heisenbergPairing γ₂ γ₃ := by
  simp only [heisenbergPairing, Prod.fst_add, Prod.snd_add]; ring

private theorem heisenbergPairing_add_right (γ₁ γ₂ γ₃ : ℤ × ℤ) :
    heisenbergPairing γ₁ (γ₂ + γ₃) = heisenbergPairing γ₁ γ₂ + heisenbergPairing γ₁ γ₃ := by
  simp only [heisenbergPairing, Prod.fst_add, Prod.snd_add]; ring

/-- Nonnegative-quadrant charge cone `ℕ × ℕ ⊆ ℤ × ℤ` as an `AddSubmonoid (ℤ × ℤ)`. -/
def nonnegQuadrantCone : AddSubmonoid (ℤ × ℤ) where
  carrier := {γ : ℤ × ℤ | 0 ≤ γ.1 ∧ 0 ≤ γ.2}
  add_mem' ha hb := ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2 hb.2⟩
  zero_mem' := ⟨le_rfl, le_rfl⟩

/-- Charge-to-monomial map `U : ℤ × ℤ → CompletedConeQT m qHalfHalfUnit` sending `(a, b) ∈ ℕ × ℕ`
to `coneMonomial (a.toNat, b.toNat)` and `0` outside the positive quadrant. -/
def coneChargeMonomialFor (m : ℤ) (γ : ℤ × ℤ) : CompletedConeQT m qHalfHalfUnit :=
  if 0 ≤ γ.1 ∧ 0 ≤ γ.2 then coneMonomial (γ.1.toNat, γ.2.toNat) else 0

/-- Charge-to-monomial map `U : ℤ × ℤ → CompletedConeQT 2 qHalfHalfUnit` sending `(a, b) ∈ ℕ × ℕ`
to `coneMonomial (a.toNat, b.toNat)` and `0` outside the positive quadrant. -/
def coneChargeMonomial (γ : ℤ × ℤ) : CompletedConeQT 2 qHalfHalfUnit :=
  coneChargeMonomialFor 2 γ

/-- Evaluation `exp(π i ℏ) = 1 / 2` at `ℏ = i log(2) / π`. -/
theorem exp_pi_I_hbar_half :
    Complex.exp ((Real.pi : ℂ) * Complex.I *
        ((Complex.I * (Real.log 2 : ℂ)) / (Real.pi : ℂ))) = (1 / 2 : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : (Real.pi : ℂ) * Complex.I *
      ((Complex.I * (Real.log 2 : ℂ)) / (Real.pi : ℂ)) = -(Real.log 2 : ℂ) := by
    field_simp [hpi]
    rw [Complex.I_sq]
    ring
  rw [harg, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Evaluation `exp(2π i ℏ) = 1 / 4` at `ℏ = i log(2) / π`. -/
theorem exp_two_pi_I_hbar_quarter :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((Complex.I * (Real.log 2 : ℂ)) / (Real.pi : ℂ))) = (1 / 4 : ℂ) := by
  have h2 : 2 * (Real.pi : ℂ) * Complex.I *
      ((Complex.I * (Real.log 2 : ℂ)) / (Real.pi : ℂ)) =
      (2 : ℕ) * ((Real.pi : ℂ) * Complex.I *
        ((Complex.I * (Real.log 2 : ℂ)) / (Real.pi : ℂ))) := by
    push_cast
    ring
  rw [h2, Complex.exp_nat_mul, exp_pi_I_hbar_half]
  norm_num

private lemma toNat_pair_ne {γ : ℤ × ℤ} {a b : ℕ} (h1 : 0 ≤ γ.1) (h2 : 0 ≤ γ.2)
    (hne : γ ≠ ((a : ℤ), (b : ℤ))) : (γ.1.toNat, γ.2.toNat) ≠ (a, b) := by
  intro h
  simp only [Prod.mk.injEq] at h
  exact hne (Prod.ext (by omega) (by omega))

/-- Parametric positive-cone quantum torus representation on `CompletedConeQT m qHalfHalfUnit` at
`ℏ = i log(2) / π`, `q = 1 / 4`, `q^{1/2} = 1 / 2`. -/
def mkConeQuantumDilogRep (m : ℤ) (pairing : ℤ × ℤ → ℤ × ℤ → ℤ)
    (hpair : ∀ γ₁ γ₂, pairing γ₁ γ₂ = m * (γ₁.1 * γ₂.2 - γ₂.1 * γ₁.2)) :
    QuantumDilogConeRep (ℤ × ℤ) pairing (CompletedConeQT m qHalfHalfUnit) where
  hbar := (Complex.I * (Real.log 2 : ℂ)) / (Real.pi : ℂ)
  q := 1 / 4
  qHalf := qHalfHalfUnit
  q_eq_exp := exp_two_pi_I_hbar_quarter.symm
  qHalf_eq_exp := exp_pi_I_hbar_half.symm
  qHalf_sq := by
    change (1 / 2 : ℂ) ^ 2 = 1 / 4
    norm_num
  hq_ne_one := by norm_num
  cone := nonnegQuadrantCone
  chargeMonomial := coneChargeMonomialFor m
  chargeMonomial_zero := by simp [coneChargeMonomialFor]
  chargeMonomial_mul {γ₁ γ₂} h₁ h₂ := by
    have h₁' : 0 ≤ γ₁.1 ∧ 0 ≤ γ₁.2 := h₁
    have h₂' : 0 ≤ γ₂.1 ∧ 0 ≤ γ₂.2 := h₂
    have h₁₂' : 0 ≤ (γ₁ + γ₂).1 ∧ 0 ≤ (γ₁ + γ₂).2 :=
      ⟨add_nonneg h₁'.1 h₂'.1, add_nonneg h₁'.2 h₂'.2⟩
    simp only [coneChargeMonomialFor, h₁', h₂', h₁₂', and_self, ↓reduceIte]
    rw [coneMonomial_mul]
    have hsum : ((γ₁ + γ₂).1.toNat, (γ₁ + γ₂).2.toNat) =
        (γ₁.1.toNat + γ₂.1.toNat, γ₁.2.toNat + γ₂.2.toNat) :=
      Prod.ext (Int.toNat_add h₁'.1 h₂'.1) (Int.toNat_add h₁'.2 h₂'.2)
    have htwist : coneTwist m qHalfHalfUnit (γ₁.1.toNat, γ₁.2.toNat) (γ₂.1.toNat, γ₂.2.toNat) =
        ((qHalfHalfUnit ^ pairing γ₁ γ₂ : ℂˣ) : ℂ) := by
      rw [coneTwist_def, hpair]
      simp only [Int.toNat_of_nonneg h₁'.1, Int.toNat_of_nonneg h₁'.2,
        Int.toNat_of_nonneg h₂'.1, Int.toNat_of_nonneg h₂'.2]
    rw [htwist, ← hsum]
  chargeMonomial_pow_ne_zero {γ} hγ k := by
    have hγ' : 0 ≤ γ.1 ∧ 0 ≤ γ.2 := hγ
    simp only [coneChargeMonomialFor, hγ', and_self, ↓reduceIte]
    exact coneMonomial_pow_ne_zero (γ.1.toNat, γ.2.toNat) k
  dilog := coneDilog
  dilog_tendsto σ _ {γ} hγ hne := by
    have hγ' : 0 ≤ γ.1 ∧ 0 ≤ γ.2 := hγ
    have hγNat_ne : (γ.1.toNat, γ.2.toNat) ≠ (0, 0) := toNat_pair_ne hγ'.1 hγ'.2 hne
    have hmon : coneChargeMonomialFor m γ = coneMonomial (γ.1.toNat, γ.2.toNat) := by
      simp [coneChargeMonomialFor, hγ']
    rw [hmon]
    refine ⟨fun n ↦ coneAffineUnit (γ.1.toNat, γ.2.toNat) hγNat_ne
        ((1 / 4 : ℂ) ^ n * (1 / 2) * (σ : ℂ)),
      fun _ ↦ rfl, tendsto_coneAffineUnit_prod_signed σ (γ.1.toNat, γ.2.toNat) hγNat_ne⟩

/-- Genuine positive-cone quantum torus representation on `CompletedConeQT 1 qHalfHalfUnit` at
`ℏ = i log(2) / π`, `q = 1 / 4`, `q^{1/2} = 1 / 2`, with primitive pairing `m = 1`. -/
def coneQuantumDilogRep1 :
    QuantumDilogConeRep (ℤ × ℤ) heisenbergPairing1 (CompletedConeQT 1 qHalfHalfUnit) :=
  mkConeQuantumDilogRep 1 heisenbergPairing1 fun _ _ ↦ by simp [heisenbergPairing1]

/-- Genuine positive-cone quantum torus representation on `CompletedConeQT 2 qHalfHalfUnit` at
`ℏ = i log(2) / π`, `q = 1 / 4`, `q^{1/2} = 1 / 2`, with primitive pairing `m = 2`. -/
def coneQuantumDilogRep :
    QuantumDilogConeRep (ℤ × ℤ) heisenbergPairing (CompletedConeQT 2 qHalfHalfUnit) :=
  mkConeQuantumDilogRep 2 heisenbergPairing fun _ _ ↦ rfl

/-- Central charge `Z_{(a, b)}(u) = (a + b) u` on `ℂ` aligning `(1, 0)` and `(0, 1)` at `ϑ = 0`
and `u₀ = 1`. -/
def heisenbergCentralCharge (γ : ℤ × ℤ) (u : ℂ) : ℂ :=
  ((γ.1 + γ.2 : ℤ) : ℂ) * u

private theorem heisenbergCentralCharge_add (γ₁ γ₂ : ℤ × ℤ) (u : ℂ) :
    heisenbergCentralCharge (γ₁ + γ₂) u =
      heisenbergCentralCharge γ₁ u + heisenbergCentralCharge γ₂ u := by
  simp only [heisenbergCentralCharge, Prod.fst_add, Prod.snd_add]; push_cast; ring

private theorem heisenbergCentralCharge_neg (γ : ℤ × ℤ) (u : ℂ) :
    heisenbergCentralCharge (-γ) u = -heisenbergCentralCharge γ u := by
  simp only [heisenbergCentralCharge, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

private theorem heisenbergCentralCharge_differentiable (γ : ℤ × ℤ) :
    Differentiable ℂ (heisenbergCentralCharge γ) :=
  (differentiable_const (((γ.1 + γ.2 : ℤ) : ℂ))).mul differentiable_id

private theorem heisenbergWall_one :
    (1 : ℂ) ∈ marginalStabilityWall (heisenbergCentralCharge (1, 0)) 0 :=
  ⟨by simp [heisenbergCentralCharge], 1, zero_lt_one, by simp [heisenbergCentralCharge]⟩

private theorem heisenbergWall_two :
    (1 : ℂ) ∈ marginalStabilityWall (heisenbergCentralCharge (0, 1)) 0 :=
  ⟨by simp [heisenbergCentralCharge], 1, zero_lt_one, by simp [heisenbergCentralCharge]⟩

/-- Joint non-vacuity witness for `Lemma6_2_Rank1_Claim`: all hypotheses hold jointly on
`Γ = ℤ × ℤ` at pairing `m = 1` in the non-nilpotent completed quantum torus
`CompletedConeQT 1 qHalfHalfUnit`, with non-commuting generators
`U_{(1, 0)} * U_{(0, 1)} ≠ U_{(0, 1)} * U_{(1, 0)}`. -/
theorem nonvacuity_lemma6_2_rank1_hypotheses :
    ∃ (Γ : Type) (_ : AddCommGroup Γ) (pairing : Γ → Γ → ℤ),
      (∀ γ₁ γ₂, pairing γ₁ γ₂ = -pairing γ₂ γ₁) ∧
      (∀ γ₁ γ₂ γ₃, pairing (γ₁ + γ₂) γ₃ = pairing γ₁ γ₃ + pairing γ₂ γ₃) ∧
      (∀ γ₁ γ₂ γ₃, pairing γ₁ (γ₂ + γ₃) = pairing γ₁ γ₂ + pairing γ₁ γ₃) ∧
      ∃ (Γ₁ Γ₂ : Γ) (m : ℤ), (m = 1 ∨ m = -1) ∧ pairing Γ₁ Γ₂ = m ∧
      ∃ (Z : Γ → ℂ → ℂ) (u₀ : ℂ) (ϑ : ℝ),
        (∀ γ₁ γ₂ u, Z (γ₁ + γ₂) u = Z γ₁ u + Z γ₂ u) ∧
        (∀ γ u, Z (-γ) u = -Z γ u) ∧
        (∀ γ, Differentiable ℂ (Z γ)) ∧
        u₀ ∈ marginalStabilityWall (Z Γ₁) ϑ ∧
        u₀ ∈ marginalStabilityWall (Z Γ₂) ϑ ∧
      ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (_ : TopologicalSpace A)
        (_ : T2Space A) (_ : IsTopologicalRing A)
        (QD : QuantumDilogConeRep Γ pairing A),
        Γ₁ ∈ QD.cone ∧ Γ₂ ∈ QD.cone ∧
        Γ₁ ≠ 0 ∧ Γ₂ ≠ 0 ∧ Γ₁ + Γ₂ ≠ 0 ∧
        QD.chargeMonomial Γ₁ * QD.chargeMonomial Γ₂ ≠
          QD.chargeMonomial Γ₂ * QD.chargeMonomial Γ₁ := by
  refine ⟨ℤ × ℤ, inferInstance, heisenbergPairing1, heisenbergPairing1_skew,
    heisenbergPairing1_add_left, heisenbergPairing1_add_right,
    (1, 0), (0, 1), 1, Or.inl rfl, rfl,
    heisenbergCentralCharge, 1, 0, heisenbergCentralCharge_add, heisenbergCentralCharge_neg,
    heisenbergCentralCharge_differentiable, heisenbergWall_one, heisenbergWall_two,
    CompletedConeQT 1 qHalfHalfUnit, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, coneQuantumDilogRep1, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, by decide, by decide, by decide, ?_⟩
  intro hcomm
  have hc := congrFun (congrArg CompletedConeQT.coeff hcomm) (1, 1)
  have h10 : coneQuantumDilogRep1.chargeMonomial (1, 0) = coneMonomial (1, 0) := rfl
  have h01 : coneQuantumDilogRep1.chargeMonomial (0, 1) = coneMonomial (0, 1) := rfl
  rw [h10, h01, coneMonomial_mul, coneMonomial_mul] at hc
  have hq : (qHalfHalfUnit : ℂ) = 1 / 2 := rfl
  simp only [cone_smul_coeff, coneMonomial_coeff, coneTwist_def, Units.val_zpow_eq_zpow_val, hq,
    ↓reduceIte, mul_one] at hc
  norm_num at hc

/-- Formal disproof of `Lemma6_2_Rank1_Claim` at pairing `m = 1` in
`CompletedConeQT 1 qHalfHalfUnit` (`2 / 9 ≠ 14 / 9` at bidegree `(1, 1)`). -/
theorem disprove_lemma6_2_rank1 : ¬ Lemma6_2_Rank1_Claim := by
  intro hclaim
  have hid := hclaim (ℤ × ℤ) heisenbergPairing1 heisenbergPairing1_skew
    heisenbergPairing1_add_left heisenbergPairing1_add_right (1, 0) (0, 1) 1 (Or.inl rfl) rfl
    heisenbergCentralCharge 1 0 heisenbergCentralCharge_add heisenbergCentralCharge_neg
    heisenbergCentralCharge_differentiable heisenbergWall_one heisenbergWall_two
    (CompletedConeQT 1 qHalfHalfUnit) coneQuantumDilogRep1
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)
  simp only [↓reduceIte] at hid
  rw [show ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (1 : ℤ)) by decide] at hid
  have htrunc := congrArg (coneTruncHom 1 qHalfHalfUnit) hid
  change coneTruncHom 1 qHalfHalfUnit
      (coneDilog (coneMonomial (1, 0)) * coneDilog (coneMonomial (0, 1))) =
    coneTruncHom 1 qHalfHalfUnit
      (coneDilog (coneMonomial (0, 1)) * (coneDilog (coneMonomial (1, 1)) ^ 1) *
        coneDilog (coneMonomial (1, 0))) at htrunc
  rw [pow_one, map_mul, map_mul, map_mul,
    coneTruncHom_dilog_e1, coneTruncHom_dilog_e2, coneTruncHom_dilog_e12] at htrunc
  have h12 := congrArg HeisenbergParamTrunc4C.c12 htrunc
  have hq : (qHalfHalfUnit : ℂ) = 1 / 2 := rfl
  simp [hq] at h12; norm_num at h12

/-- Even with the outer factors swapped, the `m = 1` pentagon identity
`E(U_{(0, 1)}) * E(U_{(1, 0)}) = E(U_{(1, 0)}) * E(U_{(1, 1)}) * E(U_{(0, 1)})` also fails in
`CompletedConeQT 1 qHalfHalfUnit` at bidegree `(2, 1)` (`128 / 135 ≠ 38 / 135`). -/
theorem disprove_lemma6_2_rank1_swapped_order :
    ¬ LocalSplittingIdentity coneQuantumDilogRep1.dilog
        (coneQuantumDilogRep1.chargeMonomial (0, 1))
        (coneQuantumDilogRep1.chargeMonomial (1, 0))
        (coneQuantumDilogRep1.chargeMonomial ((1, 0) + (0, 1))) 1 := by
  rw [show ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (1 : ℤ)) by decide]
  intro hid
  have h21 : (coneDilog (coneMonomial (m := 1) (qHalf := qHalfHalfUnit) (0, 1)) *
      coneDilog (coneMonomial (1, 0))).coeff (2, 1) =
      (coneDilog (coneMonomial (1, 0)) * (coneDilog (coneMonomial (1, 1)) ^ 1) *
        coneDilog (coneMonomial (0, 1))).coeff (2, 1) :=
    congrArg (fun f : CompletedConeQT 1 qHalfHalfUnit ↦ f.coeff (2, 1)) hid
  rw [pow_one, coneDilog_monomial_eq_raySeries (1, 0) (by decide),
    coneDilog_monomial_eq_raySeries (0, 1) (by decide),
    coneDilog_monomial_eq_raySeries (1, 1) (by decide)] at h21
  have hq : (qHalfHalfUnit : ℂ) = 1 / 2 := rfl
  simp only [cone_mul_coeff, sum_antidiagonal_two_nat, sum_antidiagonal_one_nat,
    sum_antidiagonal_zero_nat, raySeries_e1_coeff, raySeries_e2_coeff, raySeries_e12_coeff,
    coneTwist_def, Units.val_zpow_eq_zpow_val, hq,
    rayDilogLimitCoeff_zero, rayDilogLimitCoeff_one, rayDilogLimitCoeff_two] at h21
  norm_num at h21

private lemma list_sum_intCast_mul (l : List ℤ) (c : ℂ) :
    (l.map fun z : ℤ ↦ (z : ℂ) * c).sum = (l.sum : ℂ) * c := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, add_mul]

private lemma coneTrunc_intermediate_prod
    (L : ℕ) (γ : Fin L → ℤ × ℤ) (σ : Fin L → ℤ) (e : Fin L → ℤ)
    (u : Fin L → (CompletedConeQT 2 qHalfHalfUnit)ˣ)
    (hseq : ∀ i, γ i ∈ nonnegQuadrantCone ∧ γ i ≠ 0 ∧ γ i ≠ (1, 0) ∧ γ i ≠ (0, 1) ∧
      (σ i = 1 ∨ σ i = -1) ∧
      (u i : CompletedConeQT 2 qHalfHalfUnit) =
        coneDilog ((σ i : ℂ) • coneChargeMonomialFor 2 (γ i))) :
    ∃ K : ℤ,
      let P := coneTruncHom 2 qHalfHalfUnit
        ((List.ofFn fun i : Fin L ↦
          ((u i ^ e i : (CompletedConeQT 2 qHalfHalfUnit)ˣ) :
            CompletedConeQT 2 qHalfHalfUnit))).prod
      P.c0 = 1 ∧ P.c1 = 0 ∧ P.c2 = 0 ∧ P.c12 = (K : ℂ) * (2 / 3 : ℂ) := by
  let t2 : ℂ := ((qHalfHalfUnit ^ (2 : ℤ) : ℂˣ) : ℂ)
  let f : CompletedConeQT 2 qHalfHalfUnit →* HeisenbergParamTrunc4C t2 :=
    (coneTruncHom 2 qHalfHalfUnit).toMonoidHom
  let γNat : Fin L → ℕ × ℕ := fun i ↦ ((γ i).1.toNat, (γ i).2.toNat)
  let coef : Fin L → ℤ := fun i ↦ e i * if γNat i = (1, 1) then σ i else 0
  have hfactor (i : Fin L) :
      let x := coneTruncHom 2 qHalfHalfUnit
        ((u i ^ e i : (CompletedConeQT 2 qHalfHalfUnit)ˣ) : CompletedConeQT 2 qHalfHalfUnit)
      x.c0 = 1 ∧ x.c1 = 0 ∧ x.c2 = 0 ∧ x.c12 = (coef i : ℂ) * (2 / 3 : ℂ) := by
    rcases hseq i with ⟨hmem, hne0, hne10, hne01, _, hu⟩
    have hnonneg : 0 ≤ (γ i).1 ∧ 0 ≤ (γ i).2 := hmem
    have hγ0 : γNat i ≠ (0, 0) := toNat_pair_ne hnonneg.1 hnonneg.2 hne0
    have hγ1 : γNat i ≠ (1, 0) := toNat_pair_ne hnonneg.1 hnonneg.2 hne10
    have hγ2 : γNat i ≠ (0, 1) := toNat_pair_ne hnonneg.1 hnonneg.2 hne01
    have hmon : coneChargeMonomialFor 2 (γ i) = coneMonomial (γNat i) := by
      simp [coneChargeMonomialFor, hnonneg, γNat]
    let v : (HeisenbergParamTrunc4C t2)ˣ := Units.map f (u i)
    have hv_val : (v : HeisenbergParamTrunc4C t2) =
        ⟨1, 0, 0, if γNat i = (1, 1) then (σ i : ℂ) * (2 / 3 : ℂ) else 0⟩ := by
      change coneTruncHom 2 qHalfHalfUnit (u i : CompletedConeQT 2 qHalfHalfUnit) = _
      rw [hu, hmon]
      exact coneTruncHom_dilog_smul_intermediate hγ0 hγ1 hγ2 (σ i : ℂ)
    have hv0 : (v : HeisenbergParamTrunc4C t2).c0 = 1 := by rw [hv_val]
    have hv1 : (v : HeisenbergParamTrunc4C t2).c1 = 0 := by rw [hv_val]
    have hv2 : (v : HeisenbergParamTrunc4C t2).c2 = 0 := by rw [hv_val]
    have hzpow := heisenbergParam_unit_zpow_of_c0_one v hv0 hv1 hv2 (e i)
    have hmap : coneTruncHom 2 qHalfHalfUnit
        ((u i ^ e i : (CompletedConeQT 2 qHalfHalfUnit)ˣ) : CompletedConeQT 2 qHalfHalfUnit) =
        ((v ^ e i : (HeisenbergParamTrunc4C t2)ˣ) : HeisenbergParamTrunc4C t2) :=
      congrArg Units.val (map_zpow (Units.map f) (u i) (e i))
    rw [hmap]
    refine ⟨hzpow.1, hzpow.2.1, hzpow.2.2.1, ?_⟩
    rw [hzpow.2.2.2, hv_val]
    dsimp only [coef]
    split_ifs
    · push_cast; ring
    · simp
  refine ⟨(List.ofFn coef).sum, ?_⟩
  let ls : List (HeisenbergParamTrunc4C t2) :=
    List.ofFn fun i : Fin L ↦ coneTruncHom 2 qHalfHalfUnit
      ((u i ^ e i : (CompletedConeQT 2 qHalfHalfUnit)ˣ) : CompletedConeQT 2 qHalfHalfUnit)
  have hP : coneTruncHom 2 qHalfHalfUnit
      ((List.ofFn fun i : Fin L ↦
        ((u i ^ e i : (CompletedConeQT 2 qHalfHalfUnit)ˣ) :
          CompletedConeQT 2 qHalfHalfUnit))).prod = ls.prod := by
    rw [map_list_prod, List.map_ofFn]; rfl
  rw [hP]
  have hls := heisenbergParam_list_prod_of_c0_one ls (by
    intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact ⟨(hfactor i).1, (hfactor i).2.1, (hfactor i).2.2.1⟩)
  refine ⟨hls.1, hls.2.1, hls.2.2.1, ?_⟩
  rw [hls.2.2.2]
  have hmap_c12 : ls.map HeisenbergParamTrunc4C.c12 =
      (List.ofFn coef).map fun z : ℤ ↦ (z : ℂ) * (2 / 3 : ℂ) := by
    dsimp only [ls]
    rw [List.map_ofFn, List.map_ofFn]
    congr 1; ext i; exact (hfactor i).2.2.2
  rw [hmap_c12, list_sum_intCast_mul]

private theorem cone_not_mutationSequence :
    ¬ ∃ (L : ℕ) (γ : Fin L → ℤ × ℤ) (σ : Fin L → ℤ) (e : Fin L → ℤ)
      (u : Fin L → (CompletedConeQT 2 qHalfHalfUnit)ˣ),
      (∀ i, γ i ∈ coneQuantumDilogRep.cone ∧ γ i ≠ 0 ∧ γ i ≠ (1, 0) ∧ γ i ≠ (0, 1) ∧
        (σ i = 1 ∨ σ i = -1) ∧
        (u i : CompletedConeQT 2 qHalfHalfUnit) =
          coneQuantumDilogRep.dilog ((σ i : ℂ) • coneQuantumDilogRep.chargeMonomial (γ i))) ∧
      coneQuantumDilogRep.dilog (coneQuantumDilogRep.chargeMonomial (1, 0)) *
        coneQuantumDilogRep.dilog (coneQuantumDilogRep.chargeMonomial (0, 1)) =
      coneQuantumDilogRep.dilog (coneQuantumDilogRep.chargeMonomial (0, 1)) *
        ((List.ofFn fun i : Fin L ↦
          ((u i ^ e i : (CompletedConeQT 2 qHalfHalfUnit)ˣ) :
            CompletedConeQT 2 qHalfHalfUnit))).prod *
        coneQuantumDilogRep.dilog (coneQuantumDilogRep.chargeMonomial (1, 0)) := by
  rintro ⟨L, γ, σ, e, u, hseq, hid⟩
  rcases coneTrunc_intermediate_prod L γ σ e u hseq with ⟨K, hP0, hP1, hP2, hP12⟩
  have htrunc := congrArg (coneTruncHom 2 qHalfHalfUnit) hid
  rw [map_mul, map_mul, map_mul] at htrunc
  change coneTruncHom 2 qHalfHalfUnit (coneDilog (coneMonomial (1, 0))) *
      coneTruncHom 2 qHalfHalfUnit (coneDilog (coneMonomial (0, 1))) =
    coneTruncHom 2 qHalfHalfUnit (coneDilog (coneMonomial (0, 1))) *
      coneTruncHom 2 qHalfHalfUnit
        ((List.ofFn fun i : Fin L ↦
          ((u i ^ e i : (CompletedConeQT 2 qHalfHalfUnit)ˣ) :
            CompletedConeQT 2 qHalfHalfUnit))).prod *
      coneTruncHom 2 qHalfHalfUnit (coneDilog (coneMonomial (1, 0))) at htrunc
  rw [coneTruncHom_dilog_e1, coneTruncHom_dilog_e2] at htrunc
  have h12 := congrArg HeisenbergParamTrunc4C.c12 htrunc
  have hq : (qHalfHalfUnit : ℂ) = 1 / 2 := rfl
  have h12' : (2 / 3 : ℂ) * (2 / 3) * (1 / 2) ^ 2 =
      (K : ℂ) * (2 / 3) + (2 / 3) * (2 / 3) * ((1 / 2) ^ 2)⁻¹ := by
    simpa [hP0, hP1, hP2, hP12, hq] using h12
  have hint : (1 : ℤ) = 16 + 6 * K :=
    Int.cast_injective (α := ℂ) (by push_cast; linear_combination 9 * h12')
  omega

/-- Joint non-vacuity witness for `Lemma6_2_MutationSequenceClaim`: all hypotheses hold jointly on
`Γ = ℤ × ℤ` at pairing `m = 2 > 1` in the non-nilpotent completed quantum torus
`CompletedConeQT 2 qHalfHalfUnit`, with non-commuting generators
`U_{(1, 0)} * U_{(0, 1)} ≠ U_{(0, 1)} * U_{(1, 0)}`. -/
theorem nonvacuity_lemma6_2_hypotheses :
    ∃ (Γ : Type) (_ : AddCommGroup Γ) (pairing : Γ → Γ → ℤ),
      (∀ γ₁ γ₂, pairing γ₁ γ₂ = -pairing γ₂ γ₁) ∧
      (∀ γ₁ γ₂ γ₃, pairing (γ₁ + γ₂) γ₃ = pairing γ₁ γ₃ + pairing γ₂ γ₃) ∧
      (∀ γ₁ γ₂ γ₃, pairing γ₁ (γ₂ + γ₃) = pairing γ₁ γ₂ + pairing γ₁ γ₃) ∧
      ∃ (Γ₁ Γ₂ : Γ) (m : ℕ), 1 < m ∧ pairing Γ₁ Γ₂ = (m : ℤ) ∧
      ∃ (Z : Γ → ℂ → ℂ) (u₀ : ℂ) (ϑ : ℝ),
        (∀ γ₁ γ₂ u, Z (γ₁ + γ₂) u = Z γ₁ u + Z γ₂ u) ∧
        (∀ γ u, Z (-γ) u = -Z γ u) ∧
        (∀ γ, Differentiable ℂ (Z γ)) ∧
        u₀ ∈ marginalStabilityWall (Z Γ₁) ϑ ∧
        u₀ ∈ marginalStabilityWall (Z Γ₂) ϑ ∧
      ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (_ : TopologicalSpace A)
        (_ : T2Space A) (_ : IsTopologicalRing A)
        (QD : QuantumDilogConeRep Γ pairing A),
        Γ₁ ∈ QD.cone ∧ Γ₂ ∈ QD.cone ∧
        Γ₁ ≠ 0 ∧ Γ₂ ≠ 0 ∧ Γ₁ + Γ₂ ≠ 0 ∧
        QD.chargeMonomial Γ₁ * QD.chargeMonomial Γ₂ ≠
          QD.chargeMonomial Γ₂ * QD.chargeMonomial Γ₁ := by
  refine ⟨ℤ × ℤ, inferInstance, heisenbergPairing, heisenbergPairing_skew,
    heisenbergPairing_add_left, heisenbergPairing_add_right,
    (1, 0), (0, 1), 2, by norm_num, rfl,
    heisenbergCentralCharge, 1, 0, heisenbergCentralCharge_add, heisenbergCentralCharge_neg,
    heisenbergCentralCharge_differentiable, heisenbergWall_one, heisenbergWall_two,
    CompletedConeQT 2 qHalfHalfUnit, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, coneQuantumDilogRep, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, by decide, by decide, by decide, ?_⟩
  intro hcomm
  have hc := congrFun (congrArg CompletedConeQT.coeff hcomm) (1, 1)
  have h10 : coneQuantumDilogRep.chargeMonomial (1, 0) = coneMonomial (1, 0) := rfl
  have h01 : coneQuantumDilogRep.chargeMonomial (0, 1) = coneMonomial (0, 1) := rfl
  rw [h10, h01, coneMonomial_mul, coneMonomial_mul] at hc
  have hq : (qHalfHalfUnit : ℂ) = 1 / 2 := rfl
  simp only [cone_smul_coeff, coneMonomial_coeff, coneTwist_def, Units.val_zpow_eq_zpow_val, hq,
    ↓reduceIte, mul_one] at hc
  norm_num at hc

/-- Formal disproof of `Lemma6_2_MutationSequenceClaim` at pairing `m = 2 > 1` in
`CompletedConeQT 2 qHalfHalfUnit`: no finite product of signed integer powers of intermediate
quantum dilogarithms can bridge the `(1, 1)` discrepancy `1 / 9 = 16 / 9 + K * (2 / 3)`. -/
theorem disprove_lemma6_2_mutation_sequence : ¬ Lemma6_2_MutationSequenceClaim := by
  intro hclaim
  exact cone_not_mutationSequence
    (hclaim (ℤ × ℤ) heisenbergPairing heisenbergPairing_skew
      heisenbergPairing_add_left heisenbergPairing_add_right (1, 0) (0, 1) 2 (by norm_num) rfl
      heisenbergCentralCharge 1 0 heisenbergCentralCharge_add heisenbergCentralCharge_neg
      heisenbergCentralCharge_differentiable heisenbergWall_one heisenbergWall_two
      (CompletedConeQT 2 qHalfHalfUnit) coneQuantumDilogRep
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by decide) (by decide))

/-- Even with the outer factors swapped, no finite product of signed integer powers of intermediate
quantum dilogarithms satisfies
`E(U_{(0, 1)}) * E(U_{(1, 0)}) = E(U_{(1, 0)}) * (∏ i, E(σᵢ U_{γᵢ})^{eᵢ}) * E(U_{(0, 1)})`
at pairing `m = 2 > 1` (`16 / 9 = 1 / 9 + K * (2 / 3)` yields `16 = 1 + 6 * K`). -/
theorem disprove_lemma6_2_mutation_sequence_swapped :
    ¬ ∃ (L : ℕ) (γ : Fin L → ℤ × ℤ) (σ : Fin L → ℤ) (e : Fin L → ℤ)
      (u : Fin L → (CompletedConeQT 2 qHalfHalfUnit)ˣ),
      (∀ i, γ i ∈ coneQuantumDilogRep.cone ∧ γ i ≠ 0 ∧ γ i ≠ (1, 0) ∧ γ i ≠ (0, 1) ∧
        (σ i = 1 ∨ σ i = -1) ∧
        (u i : CompletedConeQT 2 qHalfHalfUnit) =
          coneQuantumDilogRep.dilog ((σ i : ℂ) • coneQuantumDilogRep.chargeMonomial (γ i))) ∧
      coneQuantumDilogRep.dilog (coneQuantumDilogRep.chargeMonomial (0, 1)) *
        coneQuantumDilogRep.dilog (coneQuantumDilogRep.chargeMonomial (1, 0)) =
      coneQuantumDilogRep.dilog (coneQuantumDilogRep.chargeMonomial (1, 0)) *
        ((List.ofFn fun i : Fin L ↦
          ((u i ^ e i : (CompletedConeQT 2 qHalfHalfUnit)ˣ) :
            CompletedConeQT 2 qHalfHalfUnit))).prod *
        coneQuantumDilogRep.dilog (coneQuantumDilogRep.chargeMonomial (0, 1)) := by
  rintro ⟨L, γ, σ, e, u, hseq, hid⟩
  rcases coneTrunc_intermediate_prod L γ σ e u hseq with ⟨K, hP0, hP1, hP2, hP12⟩
  have htrunc := congrArg (coneTruncHom 2 qHalfHalfUnit) hid
  rw [map_mul, map_mul, map_mul] at htrunc
  change coneTruncHom 2 qHalfHalfUnit (coneDilog (coneMonomial (0, 1))) *
      coneTruncHom 2 qHalfHalfUnit (coneDilog (coneMonomial (1, 0))) =
    coneTruncHom 2 qHalfHalfUnit (coneDilog (coneMonomial (1, 0))) *
      coneTruncHom 2 qHalfHalfUnit
        ((List.ofFn fun i : Fin L ↦
          ((u i ^ e i : (CompletedConeQT 2 qHalfHalfUnit)ˣ) :
            CompletedConeQT 2 qHalfHalfUnit))).prod *
      coneTruncHom 2 qHalfHalfUnit (coneDilog (coneMonomial (0, 1))) at htrunc
  rw [coneTruncHom_dilog_e1, coneTruncHom_dilog_e2] at htrunc
  have h12 := congrArg HeisenbergParamTrunc4C.c12 htrunc
  have hq : (qHalfHalfUnit : ℂ) = 1 / 2 := rfl
  have h12' : (2 / 3 : ℂ) * (2 / 3) * ((1 / 2) ^ 2)⁻¹ =
      (K : ℂ) * (2 / 3) + (2 / 3) * (2 / 3) * (1 / 2) ^ 2 := by
    simpa [hP0, hP1, hP2, hP12, hq] using h12
  have hint : (16 : ℤ) = 1 + 6 * K :=
    Int.cast_injective (α := ℂ) (by push_cast; linear_combination 9 * h12')
  omega

/-- Explicit three-factor splitting identity
`E(U_{(1, 0)}) * E(U_{(0, 1)}) = E(U_{(0, 1)}) * E(U_{(1, 1)})^2 * E(U_{(1, 0)})` fails at
pairing `m = 2 > 1` in `CompletedConeQT 2 qHalfHalfUnit` (`1 / 9 ≠ 28 / 9` at `(1, 1)`). -/
theorem disprove_lemma6_2_three_factor :
    ¬ LocalSplittingIdentity coneQuantumDilogRep.dilog
        (coneQuantumDilogRep.chargeMonomial (1, 0))
        (coneQuantumDilogRep.chargeMonomial (0, 1))
        (coneQuantumDilogRep.chargeMonomial ((1, 0) + (0, 1))) 2 := by
  rw [show ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (1 : ℤ)) by decide]
  intro hid
  have htrunc := congrArg (coneTruncHom 2 qHalfHalfUnit) hid
  change coneTruncHom 2 qHalfHalfUnit
      (coneDilog (coneMonomial (1, 0)) * coneDilog (coneMonomial (0, 1))) =
    coneTruncHom 2 qHalfHalfUnit
      (coneDilog (coneMonomial (0, 1)) * (coneDilog (coneMonomial (1, 1)) ^ 2) *
        coneDilog (coneMonomial (1, 0))) at htrunc
  rw [map_mul, map_mul, map_mul, map_pow,
    coneTruncHom_dilog_e1, coneTruncHom_dilog_e2, coneTruncHom_dilog_e12] at htrunc
  have h12 := congrArg HeisenbergParamTrunc4C.c12 htrunc
  have hq : (qHalfHalfUnit : ℂ) = 1 / 2 := rfl
  simp [sq, hq] at h12; norm_num at h12

/-- Even with the outer factors reversed, the three-factor identity
`E(U_{(0, 1)}) * E(U_{(1, 0)}) = E(U_{(1, 0)}) * E(U_{(1, 1)})^2 * E(U_{(0, 1)})` also fails at
pairing `m = 2 > 1` in `CompletedConeQT 2 qHalfHalfUnit` (`16 / 9 ≠ 13 / 9` at `(1, 1)`). -/
theorem disprove_lemma6_2_swapped_order :
    ¬ LocalSplittingIdentity coneQuantumDilogRep.dilog
        (coneQuantumDilogRep.chargeMonomial (0, 1))
        (coneQuantumDilogRep.chargeMonomial (1, 0))
        (coneQuantumDilogRep.chargeMonomial ((1, 0) + (0, 1))) 2 := by
  rw [show ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (1 : ℤ)) by decide]
  intro hid
  have htrunc := congrArg (coneTruncHom 2 qHalfHalfUnit) hid
  change coneTruncHom 2 qHalfHalfUnit
      (coneDilog (coneMonomial (0, 1)) * coneDilog (coneMonomial (1, 0))) =
    coneTruncHom 2 qHalfHalfUnit
      (coneDilog (coneMonomial (1, 0)) * (coneDilog (coneMonomial (1, 1)) ^ 2) *
        coneDilog (coneMonomial (0, 1))) at htrunc
  rw [map_mul, map_mul, map_mul, map_pow,
    coneTruncHom_dilog_e1, coneTruncHom_dilog_e2, coneTruncHom_dilog_e12] at htrunc
  have h12 := congrArg HeisenbergParamTrunc4C.c12 htrunc
  have hq : (qHalfHalfUnit : ℂ) = 1 / 2 := rfl
  simp [sq, hq] at h12; norm_num at h12

end CounterexampleAndRefutations

section InductiveStepAndTrees

/-- Recursive ordered product `∏_{leaf γ ∈ T} E(U_γ)` along a split attractor tree `T`. -/
def safTreeProduct {Γ A : Type*} [AddCommGroup Γ] {pairing : Γ → Γ → ℤ}
    [Ring A] [Algebra ℂ A] [TopologicalSpace A]
    (QD : QuantumDilogConeRep Γ pairing A) : SplitAttractorTree Γ → A
  | .leaf γ => QD.dilog (QD.chargeMonomial γ)
  | .node _ l r => safTreeProduct QD l * safTreeProduct QD r

@[simp]
theorem safTreeProduct_leaf {Γ A : Type*} [AddCommGroup Γ] {pairing : Γ → Γ → ℤ}
    [Ring A] [Algebra ℂ A] [TopologicalSpace A]
    (QD : QuantumDilogConeRep Γ pairing A) (γ : Γ) :
    safTreeProduct QD (.leaf γ) = QD.dilog (QD.chargeMonomial γ) := rfl

@[simp]
theorem safTreeProduct_node {Γ A : Type*} [AddCommGroup Γ] {pairing : Γ → Γ → ℤ}
    [Ring A] [Algebra ℂ A] [TopologicalSpace A]
    (QD : QuantumDilogConeRep Γ pairing A) (γ : Γ) (l r : SplitAttractorTree Γ) :
    safTreeProduct QD (.node γ l r) = safTreeProduct QD l * safTreeProduct QD r := rfl

/-- `v3` depth-1 (`k = 0`) base case of the inductive-step factorization claim (Lemma 6.3,
`lem:indstep`, `eq:splitprod`): for any split attractor tree `T = .node (Γ₁ + Γ₂) T₁ T₂` of
depth `1` with elementary leaf subtrees `T₁, T₂` of depth `≤ 0` (for which the depth-0 base case
of `Theorem 1.3` holds trivially) and pairing `⟨Γ₁, Γ₂⟩ = m > 1` aligned on a marginal stability
wall of a holomorphic `ℤ`-linear central charge `Z`, `safTreeProduct QD T` equals
`safTreeProduct QD T₂ * (∏ i, E(σᵢ U_{γᵢ})^{eᵢ}) * safTreeProduct QD T₁` for some finite
intermediate cluster mutation sequence `(L, γ, σ, e, u)` with `γ i ∈ QD.cone \ {0, Γ₁, Γ₂}` and
`σ i ∈ {1, -1}`. -/
def InductiveSplittingClaimV3 : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ] (pairing : Γ → Γ → ℤ),
    (∀ γ₁ γ₂, pairing γ₁ γ₂ = -pairing γ₂ γ₁) →
    (∀ γ₁ γ₂ γ₃, pairing (γ₁ + γ₂) γ₃ = pairing γ₁ γ₃ + pairing γ₂ γ₃) →
    (∀ γ₁ γ₂ γ₃, pairing γ₁ (γ₂ + γ₃) = pairing γ₁ γ₂ + pairing γ₁ γ₃) →
    ∀ (T₁ T₂ : SplitAttractorTree Γ),
      T₁.depth ≤ 0 → T₂.depth ≤ 0 →
      (SplitAttractorTree.node (T₁.rootCharge + T₂.rootCharge) T₁ T₂).depth = 1 →
    ∀ (m : ℕ), 1 < m → pairing T₁.rootCharge T₂.rootCharge = (m : ℤ) →
    ∀ (Z : Γ → ℂ → ℂ) (u₀ : ℂ) (ϑ : ℝ),
      (∀ γ₁ γ₂ u, Z (γ₁ + γ₂) u = Z γ₁ u + Z γ₂ u) →
      (∀ γ u, Z (-γ) u = -Z γ u) →
      (∀ γ, Differentiable ℂ (Z γ)) →
      u₀ ∈ marginalStabilityWall (Z T₁.rootCharge) ϑ →
      u₀ ∈ marginalStabilityWall (Z T₂.rootCharge) ϑ →
    ∀ (A : Type) [Ring A] [Algebra ℂ A] [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
      (QD : QuantumDilogConeRep Γ pairing A),
      T₁.rootCharge ∈ QD.cone → T₂.rootCharge ∈ QD.cone →
      T₁.rootCharge ≠ 0 → T₂.rootCharge ≠ 0 → T₁.rootCharge + T₂.rootCharge ≠ 0 →
      ∃ (L : ℕ) (γ : Fin L → Γ) (σ : Fin L → ℤ) (e : Fin L → ℤ) (u : Fin L → Aˣ),
        (∀ i, γ i ∈ QD.cone ∧ γ i ≠ 0 ∧ γ i ≠ T₁.rootCharge ∧ γ i ≠ T₂.rootCharge ∧
          (σ i = 1 ∨ σ i = -1) ∧
          (u i : A) = QD.dilog ((σ i : ℂ) • QD.chargeMonomial (γ i))) ∧
        safTreeProduct QD (.node (T₁.rootCharge + T₂.rootCharge) T₁ T₂) =
          safTreeProduct QD T₂ *
            ((List.ofFn fun i : Fin L ↦ ((u i ^ e i : Aˣ) : A))).prod *
            safTreeProduct QD T₁

/-- Joint non-vacuity witness for `InductiveSplittingClaimV3` (`Lemma 6.3` at `k = 0`) using
`T₁ = .leaf (1, 0)` and `T₂ = .leaf (0, 1)` at pairing `m = 2 > 1` in `CompletedConeQT 2
qHalfHalfUnit`. -/
theorem nonvacuity_lemma6_3_hypotheses :
    ∃ (Γ : Type) (_ : AddCommGroup Γ) (pairing : Γ → Γ → ℤ),
      (∀ γ₁ γ₂, pairing γ₁ γ₂ = -pairing γ₂ γ₁) ∧
      (∀ γ₁ γ₂ γ₃, pairing (γ₁ + γ₂) γ₃ = pairing γ₁ γ₃ + pairing γ₂ γ₃) ∧
      (∀ γ₁ γ₂ γ₃, pairing γ₁ (γ₂ + γ₃) = pairing γ₁ γ₂ + pairing γ₁ γ₃) ∧
      ∃ (T₁ T₂ : SplitAttractorTree Γ) (m : ℕ),
        T₁.depth ≤ 0 ∧ T₂.depth ≤ 0 ∧
        (SplitAttractorTree.node (T₁.rootCharge + T₂.rootCharge) T₁ T₂).depth = 1 ∧
        1 < m ∧ pairing T₁.rootCharge T₂.rootCharge = (m : ℤ) ∧
      ∃ (Z : Γ → ℂ → ℂ) (u₀ : ℂ) (ϑ : ℝ),
        (∀ γ₁ γ₂ u, Z (γ₁ + γ₂) u = Z γ₁ u + Z γ₂ u) ∧
        (∀ γ u, Z (-γ) u = -Z γ u) ∧ (∀ γ, Differentiable ℂ (Z γ)) ∧
        u₀ ∈ marginalStabilityWall (Z T₁.rootCharge) ϑ ∧
        u₀ ∈ marginalStabilityWall (Z T₂.rootCharge) ϑ ∧
      ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (_ : TopologicalSpace A)
        (_ : T2Space A) (_ : IsTopologicalRing A) (QD : QuantumDilogConeRep Γ pairing A),
        T₁.rootCharge ∈ QD.cone ∧ T₂.rootCharge ∈ QD.cone ∧
        T₁.rootCharge ≠ 0 ∧ T₂.rootCharge ≠ 0 ∧ T₁.rootCharge + T₂.rootCharge ≠ 0 ∧
        QD.chargeMonomial T₁.rootCharge * QD.chargeMonomial T₂.rootCharge ≠
          QD.chargeMonomial T₂.rootCharge * QD.chargeMonomial T₁.rootCharge := by
  rcases nonvacuity_lemma6_2_hypotheses with ⟨Γ, _, pairing, hskew, haddL, haddR,
    Γ₁, Γ₂, m, hm, hpair, Z, u₀, ϑ, hZa, hZn, hZd, hw₁, hw₂, A, _, _, _, _, _, QD,
    hc₁, hc₂, h0₁, h0₂, h0₁₂, hnc⟩
  exact ⟨Γ, inferInstance, pairing, hskew, haddL, haddR, .leaf Γ₁, .leaf Γ₂, m,
    le_rfl, le_rfl, rfl, hm, hpair, Z, u₀, ϑ, hZa, hZn, hZd, hw₁, hw₂,
    A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, QD,
    hc₁, hc₂, h0₁, h0₂, h0₁₂, hnc⟩

/-- Formal disproof of `InductiveSplittingClaimV3` at base depth `k = 0` (`T` of depth `1`) with
pairing `m = 2` in `CompletedConeQT 2 qHalfHalfUnit`. -/
theorem disprove_lemma6_3_indstep : ¬ InductiveSplittingClaimV3 := by
  intro hind
  have heq := hind (ℤ × ℤ) heisenbergPairing heisenbergPairing_skew
    heisenbergPairing_add_left heisenbergPairing_add_right
    (.leaf (1, 0)) (.leaf (0, 1)) le_rfl le_rfl rfl 2 (by norm_num) rfl
    heisenbergCentralCharge 1 0 heisenbergCentralCharge_add heisenbergCentralCharge_neg
    heisenbergCentralCharge_differentiable heisenbergWall_one heisenbergWall_two
    (CompletedConeQT 2 qHalfHalfUnit) coneQuantumDilogRep
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (by decide) (by decide) (by decide)
  exact cone_not_mutationSequence heq

/-- The left subtree of an internal splitting vertex has strictly smaller depth. -/
theorem SplitAttractorTree.node_depth_gt_left {Γ : Type*} (γ : Γ) (l r : SplitAttractorTree Γ) :
    l.depth < (SplitAttractorTree.node γ l r).depth := by
  simp only [SplitAttractorTree.depth_node]; omega

/-- The right subtree of an internal splitting vertex has strictly smaller depth. -/
theorem SplitAttractorTree.node_depth_gt_right {Γ : Type*} (γ : Γ) (l r : SplitAttractorTree Γ) :
    r.depth < (SplitAttractorTree.node γ l r).depth := by
  simp only [SplitAttractorTree.depth_node]; omega

/-- A binary split attractor tree of depth `d` has at most `2 ^ d` elementary attractor leaves. -/
theorem SplitAttractorTree.leafCount_le_two_pow_depth {Γ : Type*} (t : SplitAttractorTree Γ) :
    t.leafCount ≤ 2 ^ t.depth := by
  induction t with
  | leaf _ => simp
  | node _ l r ihl ihr =>
    simp only [SplitAttractorTree.leafCount_node, SplitAttractorTree.depth_node]
    calc l.leafCount + r.leafCount ≤ 2 ^ l.depth + 2 ^ r.depth := Nat.add_le_add ihl ihr
      _ ≤ 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth :=
        Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
          (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
      _ = 2 ^ (1 + max l.depth r.depth) := by ring

end InductiveStepAndTrees
end
end
end Papers.arxiv_2606_29190
