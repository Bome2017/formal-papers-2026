module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Amitabh Basu, "Theoretical
   Challenges in Learning for Branch-and-Cut", arXiv:2601.23249 (v1),
   https://arxiv.org/abs/2601.23249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_23249.BranchAndBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Suboptimality of LP Bound Improvement vs. Efficacy for Root Cut Selection

This module formalizes the root cut selection results of Section 3.1, Section 5.1.1, and
Section 5.1.2 of Hongyu Cheng and Amitabh Basu, *Theoretical Challenges in Learning for
Branch-and-Cut* (`arXiv:2601.23249v1`), under standard Lean axioms:

- A two-variable mixed-integer linear programming family (`toyCutMismatchMILP s` for $s \in (1, 2)$)
  and parametric cuts (`toyParamCut a b`) whose root LP bound improvements and proxy scores
  (efficacy $\phi_{\mathrm{eff}}$ and objective parallelism $\phi_{\mathrm{par}}$) admit closed-form
  expressions, together with concrete cuts `toyCut1` and `toyCut2` at $s = 3/2$ where LP bound
  improvement ranks the two cuts in the strictly opposite order from every convex combination
  $\lambda \phi_{\mathrm{eff}} + (1 - \lambda) \phi_{\mathrm{par}}$ with $\lambda \in [0, 1]$
  (`toy_cut_mismatch_opposite_ranking`).
- The $m$-block $0$--$1$ MILP family (`shahCutMILP m`) built on the two-dimensional gadget polytope
  (`shahBlockPoly`) and competing root cut pools `shahCutSet1 m` ($20 y_i - 7 x_i \le 0$) and
  `shahCutSet2 m` ($13 x_i + 10 y_i \le 14$), establishing that selecting the top $m$ cuts from
  `shahCutSet1 m ∪ shahCutSet2 m` by single-cut LP bound improvement uniquely yields `shahCutSet2 m`
  whereas selecting by efficacy uniquely yields `shahCutSet1 m`, while under strong branching for
  every $\eta_{\mathrm{SB}} > 0$ the resulting search trees satisfy
  $|\mathcal{T}_{\pi_{\mathrm{SB}}}(I_m; \mathcal{C}_1)| = 2m + 1$ and
  $|\mathcal{T}_{\pi_{\mathrm{SB}}}(I_m; \mathcal{C}_2)| \ge 1 + 6(2^{\lfloor m/9 \rfloor} - 1)$
  (`global_cut_eff_vs_improve`).

## Main declarations

- `Papers.arxiv_2601_23249.toyCutMismatchMILP`, `toyParamCut`, `toyCut1`, `toyCut2`,
  `lpOptSet_root_toyCutMismatchMILP`, `rootLPVal_toyCutMismatchMILP`,
  `mipRegion_toyCutMismatchMILP`, `singleCutImprovement_toyParamCut`,
  `toy_cut_mismatch_opposite_ranking`: two-variable root ranking reversal between LP bound
  improvement and convex-combination proxy scores.
- `Papers.arxiv_2601_23249.shahBlockPoly`, `shahCutMILP`, `shahRootLPOpt`, `shahCutSet1`,
  `shahCutSet2`, `isUniqueTopKSubset_shahCutSet2_singleCutImprovement`,
  `isUniqueTopKSubset_shahCutSet1_efficacy`, `bbTreeSize_policySB_shahCutSet1`,
  `bbTreeSize_policySB_shahCutSet2_ge`, `global_cut_eff_vs_improve`: exponential separation between
  LP bound improvement and efficacy under strong branching.

## Source correspondence

- : `toyCutMismatchMILP`, `toyParamCut`, `toyCut1`, `toyCut2`,
  `lpOptSet_root_toyCutMismatchMILP`, `rootLPVal_toyCutMismatchMILP`,
  `mipRegion_toyCutMismatchMILP`, `lt_of_toyParamCut`, `isCuttingPlaneAt_toyParamCut`,
  `efficacy_toyParamCut`, `parallelism_toyParamCut`, `singleCutImprovement_toyParamCut`,
  `toy_cut_mismatch_opposite_ranking`.
- , :
  `shahBlockPoly`, `shahCutMILP`, `shahRootLPOpt`, `shahCutSet1`, `shahCutSet2`,
  `isUniqueTopKSubset_shahCutSet2_singleCutImprovement`,
  `isUniqueTopKSubset_shahCutSet1_efficacy`, `bbTreeSize_policySB_shahCutSet1`,
  `bbTreeSize_policySB_shahCutSet2_ge`, `global_cut_eff_vs_improve`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2601_23249

/-- Classical decidable equality on `LinearCut n` for finite cut-pool operations. -/
noncomputable local instance instDecidableEqLinearCutCutSubopt {n : ℕ} :
    DecidableEq (LinearCut n) := Classical.decEq _

/-! ### 1. Two-Variable Mixed-Integer Root Cut Ranking Mismatch -/

/-- Two-variable mixed-integer program $\max -y$ subject to $x + y \le s$, $-x - y \le -s$,
$-x \le 0$, $-y \le 0$, with $x \in \mathbb{Z}$ (`n₁ = 1`) and $y \in \mathbb{R}$. -/
def toyCutMismatchMILP (s : ℝ) : MILPInstance 4 2 where
  A := Matrix.of ![![1, 1], ![-1, -1], ![-1, 0], ![0, -1]]
  b := ![s, -s, 0, 0]
  c := ![0, -1]
  n₁ := 1

private lemma mem_lpRegion_toyCutMismatchMILP_iff {s : ℝ} {z : Fin 2 → ℝ} :
    z ∈ (toyCutMismatchMILP s).lpRegion ↔ z 0 + z 1 = s ∧ 0 ≤ z 0 ∧ 0 ≤ z 1 := by
  rw [MILPInstance.mem_lpRegion_iff]; constructor
  · intro h
    have h0 : 1 * z 0 + 1 * z 1 ≤ s := by
      simpa [toyCutMismatchMILP, Matrix.mulVec, Fin.sum_univ_two, dotProduct] using h 0
    have h1 : -1 * z 0 + -1 * z 1 ≤ -s := by
      simpa [toyCutMismatchMILP, Matrix.mulVec, Fin.sum_univ_two, dotProduct] using h 1
    have h2 : -z 0 ≤ 0 := by
      simpa [toyCutMismatchMILP, Matrix.mulVec, Fin.sum_univ_two, dotProduct] using h 2
    have h3 : -z 1 ≤ 0 := by
      simpa [toyCutMismatchMILP, Matrix.mulVec, Fin.sum_univ_two, dotProduct] using h 3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨heq, hz0, hz1⟩ i; fin_cases i
    · suffices z 0 + z 1 ≤ s by
        simpa [toyCutMismatchMILP, Matrix.mulVec, Fin.sum_univ_two, dotProduct] using this
      linarith
    · suffices -(z 1 + z 0) ≤ -s by
        simpa [toyCutMismatchMILP, Matrix.mulVec, Fin.sum_univ_two, dotProduct] using this
      linarith
    · suffices -z 0 ≤ 0 by
        simpa [toyCutMismatchMILP, Matrix.mulVec, Fin.sum_univ_two, dotProduct] using this
      linarith
    · suffices -z 1 ≤ 0 by
        simpa [toyCutMismatchMILP, Matrix.mulVec, Fin.sum_univ_two, dotProduct] using this
      linarith

private lemma obj_toyCutMismatchMILP (s : ℝ) (z : Fin 2 → ℝ) :
    (toyCutMismatchMILP s).c ⬝ᵥ z = -z 1 := by
  simp [toyCutMismatchMILP, dotProduct, Fin.sum_univ_two]

private lemma fin2_ext {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

/-- For $s > 1$, the uncut root LP relaxation of `toyCutMismatchMILP s` has the unique optimal
solution `![s, 0]`. -/
theorem lpOptSet_root_toyCutMismatchMILP {s : ℝ} (hs1 : 1 < s) :
    (BBNode.root : BBNode 2).lpOptSet (toyCutMismatchMILP s) ∅ = {![s, 0]} := by
  refine BBNode.lpOptSet_eq_singleton_of_strict_max (v := 0) ?_
    (by rw [obj_toyCutMismatchMILP]; simp) ?_
  · rw [BBNode.region_root, MILPInstance.cutRegion_empty, mem_lpRegion_toyCutMismatchMILP_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by ring, by linarith, le_rfl⟩
  · intro y hy hne
    rw [BBNode.region_root, MILPInstance.cutRegion_empty, mem_lpRegion_toyCutMismatchMILP_iff] at hy
    rw [obj_toyCutMismatchMILP]
    have hy1_ne : y 1 ≠ 0 := fun hy1 ↦ hne <| fin2_ext
      (by simp only [Matrix.cons_val_zero]; linarith [hy.1]) (by simpa using hy1)
    linarith [lt_of_le_of_ne hy.2.2 (Ne.symm hy1_ne)]

/-- For $s > 1$, the uncut root LP optimal value of `toyCutMismatchMILP s` is `0`. -/
theorem rootLPVal_toyCutMismatchMILP {s : ℝ} (hs1 : 1 < s) :
    (toyCutMismatchMILP s).rootLPVal = 0 := by
  refine (toyCutMismatchMILP s).rootLPVal_eq_of_mem_of_forall_le (xStar := ![s, 0]) ?_ ?_
    (by rw [obj_toyCutMismatchMILP]; simp)
  · rw [mem_lpRegion_toyCutMismatchMILP_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by ring, by linarith, le_rfl⟩
  · intro z hz; rw [mem_lpRegion_toyCutMismatchMILP_iff] at hz
    rw [obj_toyCutMismatchMILP]; linarith [hz.2.2]

/-- For $s \in (1, 2)$, the mixed-integer feasible set of `toyCutMismatchMILP s` consists of the
two points `![0, s]` and `![1, s - 1]`. -/
theorem mipRegion_toyCutMismatchMILP {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    (toyCutMismatchMILP s).mipRegion = {![0, s], ![1, s - 1]} := by
  ext z; rw [MILPInstance.mem_mipRegion_iff, mem_lpRegion_toyCutMismatchMILP_iff,
    mem_mixedIntPoints_iff_forall_isIntVal]
  simp only [MILPInstance.mem_intVarSet_iff, toyCutMismatchMILP, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hsum, hz0, hz1⟩, hint⟩
    obtain ⟨k, hk⟩ := hint 0 (by decide)
    have hk0' : 0 ≤ k := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (k : ℝ))
    have hk2' : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < (2 : ℝ))
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · left; push_cast at hk; refine fin2_ext (by simpa using hk.symm) ?_
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    · right; push_cast at hk; refine fin2_ext (by simpa using hk.symm) ?_
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  · rintro (rfl | rfl)
    · refine ⟨⟨by simp, le_rfl, by simp; linarith⟩, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := Fin.ext (by omega); simp
    · refine ⟨⟨by simp, by simp, by simp; linarith⟩, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := Fin.ext (by omega); simp

/-- Parametric linear inequality $-a x - b y \le -1$ in $\mathbb{R}^2$. -/
def toyParamCut (a b : ℝ) : LinearCut 2 := ⟨![-a, -b], -1⟩

/-- Under $s > 1$, $b s \ge 1$, and $a s < 1$, the coefficients satisfy $a < b$. -/
theorem lt_of_toyParamCut {s a b : ℝ} (hs1 : 1 < s) (hbs : 1 ≤ b * s) (has : a * s < 1) :
    a < b := by nlinarith

/-- For $s \in (1, 2)$, `toyParamCut a b` is a valid cutting plane at the root LP optimum `![s, 0]`
whenever $b s \ge 1$, $a + b(s - 1) \ge 1$, and $a s < 1$. -/
theorem isCuttingPlaneAt_toyParamCut {s a b : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    (hbs : 1 ≤ b * s) (hab : 1 ≤ a + b * (s - 1)) (has : a * s < 1) :
    (toyParamCut a b).IsCuttingPlaneAt (toyCutMismatchMILP s) ![s, 0] := by
  rw [LinearCut.isCuttingPlaneAt_iff, LinearCut.isValidFor_iff,
    mipRegion_toyCutMismatchMILP hs1 hs2]
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;>
      simp only [toyParamCut, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> linarith
  · simp only [toyParamCut, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith

private lemma eucNorm_toyParamCut_α (a b : ℝ) :
    eucNorm (toyParamCut a b).α = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [eucNorm_eq_sqrt_sum]
  simp only [toyParamCut, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; ring_nf

/-- Closed-form efficacy $(1 - s a) / \sqrt{a^2 + b^2}$ of `toyParamCut a b` at `![s, 0]`. -/
theorem efficacy_toyParamCut (s a b : ℝ) :
    (toyParamCut a b).efficacy ![s, 0] = (1 - s * a) / Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [LinearCut.efficacy_def, eucNorm_toyParamCut_α]; congr 1
  simp only [toyParamCut, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; ring

/-- Closed-form objective parallelism $b / \sqrt{a^2 + b^2}$ of `toyParamCut a b` for $b > 0$. -/
theorem parallelism_toyParamCut (s a : ℝ) {b : ℝ} (hb : 0 < b) :
    (toyParamCut a b).parallelism (toyCutMismatchMILP s).c = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [LinearCut.parallelism_def, eucNorm_toyParamCut_α]
  have hcNorm : eucNorm (toyCutMismatchMILP s).c = 1 := by
    rw [eucNorm_eq_sqrt_sum]; simp [toyCutMismatchMILP, Fin.sum_univ_two]
  have hdot : (toyParamCut a b).α ⬝ᵥ (toyCutMismatchMILP s).c = b := by
    simp [toyParamCut, toyCutMismatchMILP, dotProduct, Fin.sum_univ_two]
  rw [hcNorm, mul_one, hdot, abs_of_pos hb]

/-- Closed-form single-cut LP bound improvement $(1 - s a) / (b - a)$ of `toyParamCut a b` on
`toyCutMismatchMILP s`. -/
theorem singleCutImprovement_toyParamCut {s a b : ℝ} (hs1 : 1 < s) (hbs : 1 ≤ b * s)
    (has : a * s < 1) :
    (toyCutMismatchMILP s).singleCutImprovement (toyParamCut a b) = (1 - s * a) / (b - a) := by
  have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_toyParamCut hs1 hbs has)
  rw [MILPInstance.singleCutImprovement_def, MILPInstance.lpBoundImprovement_def,
    rootLPVal_toyCutMismatchMILP hs1]
  set Δ : ℝ := (1 - s * a) / (b - a)
  suffices hOpt : (toyCutMismatchMILP s).lpOptVal {toyParamCut a b} = -Δ by linarith
  refine (toyCutMismatchMILP s).lpOptVal_eq_of_mem_of_forall_le (xStar := ![s - Δ, Δ]) ?_ ?_
    (by rw [obj_toyCutMismatchMILP]; simp)
  · rw [MILPInstance.mem_cutRegion_iff, mem_lpRegion_toyCutMismatchMILP_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Finset.mem_singleton, forall_eq, toyParamCut, dotProduct, Fin.sum_univ_two]
    have hsΔ : s - Δ = (b * s - 1) / (b - a) := by dsimp only [Δ]; field_simp [hba_pos.ne']; ring
    have hcut_eq : -a * (s - Δ) + -b * Δ = -1 := by dsimp only [Δ]; field_simp [hba_pos.ne']; ring
    exact ⟨⟨by ring, hsΔ ▸ div_nonneg (by linarith) hba_pos.le,
      div_nonneg (by linarith) hba_pos.le⟩, hcut_eq.le⟩
  · intro z hz
    rw [MILPInstance.mem_cutRegion_iff, mem_lpRegion_toyCutMismatchMILP_iff] at hz
    have hcut' := hz.2 (toyParamCut a b) (Finset.mem_singleton_self _)
    simp only [toyParamCut, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcut'
    rw [show z 0 = s - z 1 by linarith [hz.1.1]] at hcut'
    have hz1_ge : Δ ≤ z 1 := (div_le_iff₀ hba_pos).mpr (by linarith)
    rw [obj_toyCutMismatchMILP]; linarith

/-- First concrete cut $-\tfrac{1}{2} x - y \le -1$ at $s = 3/2$. -/
noncomputable def toyCut1 : LinearCut 2 := toyParamCut (1 / 2) 1

/-- Second concrete cut $-\tfrac{1}{3} x - 2 y \le -1$ at $s = 3/2$. -/
noncomputable def toyCut2 : LinearCut 2 := toyParamCut (1 / 3) 2

private lemma singleCutImprovement_toyCut1 :
    (toyCutMismatchMILP (3 / 2)).singleCutImprovement toyCut1 = 1 / 2 := by
  rw [toyCut1, singleCutImprovement_toyParamCut (by norm_num) (by norm_num) (by norm_num)]; norm_num
private lemma singleCutImprovement_toyCut2 :
    (toyCutMismatchMILP (3 / 2)).singleCutImprovement toyCut2 = 3 / 10 := by
  rw [toyCut2, singleCutImprovement_toyParamCut (by norm_num) (by norm_num) (by norm_num)]; norm_num
private lemma sqrt_toy1_norm : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1 ^ 2) = Real.sqrt 5 / 2 := by
  rw [show (1 / 2 : ℝ) ^ 2 + 1 ^ 2 = 5 / 4 by norm_num, Real.sqrt_div (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private lemma sqrt_toy2_norm : Real.sqrt ((1 / 3 : ℝ) ^ 2 + 2 ^ 2) = Real.sqrt 37 / 3 := by
  rw [show (1 / 3 : ℝ) ^ 2 + 2 ^ 2 = 37 / 9 by norm_num, Real.sqrt_div (by norm_num),
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private lemma efficacy_toyCut1 : toyCut1.efficacy ![3 / 2, 0] = 1 / (2 * Real.sqrt 5) := by
  rw [toyCut1, efficacy_toyParamCut, sqrt_toy1_norm]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']; ring
private lemma efficacy_toyCut2 : toyCut2.efficacy ![3 / 2, 0] = 3 / (2 * Real.sqrt 37) := by
  rw [toyCut2, efficacy_toyParamCut, sqrt_toy2_norm]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 37)).ne']; ring
private lemma parallelism_toyCut1 :
    toyCut1.parallelism (toyCutMismatchMILP (3 / 2)).c = 2 / Real.sqrt 5 := by
  rw [toyCut1, parallelism_toyParamCut _ _ (by norm_num), sqrt_toy1_norm]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
private lemma parallelism_toyCut2 :
    toyCut2.parallelism (toyCutMismatchMILP (3 / 2)).c = 6 / Real.sqrt 37 := by
  rw [toyCut2, parallelism_toyParamCut _ _ (by norm_num), sqrt_toy2_norm]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 37)).ne']; ring

/-- At $s = 3/2$, both `toyCut1` and `toyCut2` are valid cutting planes at the root LP optimum
`![3 / 2, 0]`, LP bound improvement ranks `toyCut1` strictly above `toyCut2`, and every convex
combination $\lambda \phi_{\mathrm{eff}} + (1 - \lambda) \phi_{\mathrm{par}}$ with
$\lambda \in [0, 1]$ ranks `toyCut2` strictly above `toyCut1`. -/
theorem toy_cut_mismatch_opposite_ranking :
    toyCut1.IsCuttingPlaneAt (toyCutMismatchMILP (3 / 2)) ![3 / 2, 0] ∧
      toyCut2.IsCuttingPlaneAt (toyCutMismatchMILP (3 / 2)) ![3 / 2, 0] ∧
      (toyCutMismatchMILP (3 / 2)).singleCutImprovement toyCut2 <
        (toyCutMismatchMILP (3 / 2)).singleCutImprovement toyCut1 ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        toyCut1.proxyScore lam ![3 / 2, 0] (toyCutMismatchMILP (3 / 2)).c <
          toyCut2.proxyScore lam ![3 / 2, 0] (toyCutMismatchMILP (3 / 2)).c := by
  refine ⟨isCuttingPlaneAt_toyParamCut (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    isCuttingPlaneAt_toyParamCut (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    by rw [singleCutImprovement_toyCut1, singleCutImprovement_toyCut2]; norm_num, ?_⟩
  intro lam ⟨hlam0, hlam1⟩
  rw [LinearCut.proxyScore_def, LinearCut.proxyScore_def, efficacy_toyCut1, efficacy_toyCut2,
    parallelism_toyCut1, parallelism_toyCut2]
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h37pos : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
  have hcmp : Real.sqrt 37 < 3 * Real.sqrt 5 := by
    have hsq : (Real.sqrt 37) ^ 2 < (3 * Real.sqrt 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have heff : 1 / (2 * Real.sqrt 5) < 3 / (2 * Real.sqrt 37) := by
    rw [div_lt_div_iff₀ (mul_pos zero_lt_two h5pos) (mul_pos zero_lt_two h37pos)]; linarith
  have hpar : 2 / Real.sqrt 5 < 6 / Real.sqrt 37 := by rw [div_lt_div_iff₀ h5pos h37pos]; linarith
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · linarith
  · linarith [mul_lt_mul_of_pos_left heff hlam_pos,
      mul_le_mul_of_nonneg_left hpar.le (by linarith : 0 ≤ 1 - lam)]

/-! ### 2. Single-Block Two-Dimensional Gadget Polytope -/

/-- Single-block polytope $P = \{(x, y) \in [0, 1]^2 : -7x + y \le 3/10,\ 5x + 8y \le 17/2,\
3x + 2y \le 37/10\}$. -/
def shahBlockPoly : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    -7 * p.1 + p.2 ≤ 3 / 10 ∧ 5 * p.1 + 8 * p.2 ≤ 17 / 2 ∧ 3 * p.1 + 2 * p.2 ≤ 37 / 10}

/-- Single-block linear objective $6x + 5y$. -/
def shahBlockObj (p : ℝ × ℝ) : ℝ := 6 * p.1 + 5 * p.2

private lemma strict_max_of_le_of_eq {S : Set (ℝ × ℝ)} {pStar : ℝ × ℝ} {v : ℝ}
    (heq : ∀ p ∈ S, v ≤ shahBlockObj p → p.1 = pStar.1 ∧ p.2 = pStar.2) :
    ∀ p ∈ S, p ≠ pStar → shahBlockObj p < v := fun p hp hne ↦ by
  by_contra hnotlt; obtain ⟨h1, h2⟩ := heq p hp (not_lt.mp hnotlt); exact hne (Prod.ext h1 h2)

/-- The binary points of `shahBlockPoly` are precisely `(0, 0)` and `(1, 0)`. -/
theorem shahBlockPoly_inter_binary :
    {p ∈ shahBlockPoly | Optimization.IsBinary p.1 ∧ Optimization.IsBinary p.2} =
      {(0, 0), (1, 0)} := by
  ext ⟨x, y⟩; simp only [shahBlockPoly, Set.mem_ofPred_eq, Optimization.isBinary_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  exact ⟨by rintro ⟨⟨_, _, _, _, h1, _, h3⟩, hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;>
    norm_num at *, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num⟩

/-- Unique LP maximizer `(9 / 10, 1 / 2)` with value `79 / 10` over uncut `shahBlockPoly`. -/
theorem shahBlock_uncut_opt :
    ((9 / 10 : ℝ), (1 / 2 : ℝ)) ∈ shahBlockPoly ∧ shahBlockObj (9 / 10, 1 / 2) = 79 / 10 ∧
      ∀ p ∈ shahBlockPoly, p ≠ (9 / 10, 1 / 2) → shahBlockObj p < 79 / 10 :=
  ⟨by norm_num [shahBlockPoly], by norm_num [shahBlockObj],
    strict_max_of_le_of_eq fun p ⟨_, _, _, _, _, h58, h32⟩ hge ↦ by
      dsimp only [shahBlockObj] at hge; exact ⟨by linarith, by linarith⟩⟩

/-- Unique LP maximizer `(1, 7 / 20)` with value `31 / 4` over `shahBlockPoly ∩ {20y - 7x ≤ 0}`. -/
theorem shahBlock_cut1_opt :
    let S := {p ∈ shahBlockPoly | 20 * p.2 - 7 * p.1 ≤ 0}
    ((1 : ℝ), (7 / 20 : ℝ)) ∈ S ∧ shahBlockObj (1, 7 / 20) = 31 / 4 ∧
      ∀ p ∈ S, p ≠ (1, 7 / 20) → shahBlockObj p < 31 / 4 := by intro S; exact
  ⟨by norm_num [S, shahBlockPoly], by norm_num [shahBlockObj],
    strict_max_of_le_of_eq fun p ⟨⟨_, hx1, _, _, _, _, _⟩, hcut⟩ hge ↦ by
      dsimp only [shahBlockObj] at hge; exact ⟨by linarith, by linarith⟩⟩

private lemma shahBlock_cut1_y0_opt :
    let S := {p ∈ shahBlockPoly | 20 * p.2 - 7 * p.1 ≤ 0 ∧ p.2 ≤ 0}
    ((1 : ℝ), (0 : ℝ)) ∈ S ∧ shahBlockObj (1, 0) = 6 ∧
      ∀ p ∈ S, p ≠ (1, 0) → shahBlockObj p < 6 := by intro S; exact
  ⟨by norm_num [S, shahBlockPoly], by norm_num [shahBlockObj],
    strict_max_of_le_of_eq fun p ⟨⟨_, hx1, hy0, _, _, _, _⟩, _, hy_le⟩ hge ↦ by
      dsimp only [shahBlockObj] at hge; exact ⟨by linarith, by linarith⟩⟩
private lemma shahBlock_cut1_y1_empty :
    {p ∈ shahBlockPoly | 20 * p.2 - 7 * p.1 ≤ 0 ∧ 1 ≤ p.2} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro p ⟨⟨_, hx1, _, _, _, _, _⟩, hcut, hy1⟩; linarith

/-- Unique LP maximizer `(1 / 2, 3 / 4)` with value `27 / 4` on `shahBlockPoly ∩ {13x + 10y ≤ 14}`.
-/
theorem shahBlock_cut2_opt :
    let S := {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14}
    ((1 / 2 : ℝ), (3 / 4 : ℝ)) ∈ S ∧ shahBlockObj (1 / 2, 3 / 4) = 27 / 4 ∧
      ∀ p ∈ S, p ≠ (1 / 2, 3 / 4) → shahBlockObj p < 27 / 4 := by intro S; exact
  ⟨by norm_num [S, shahBlockPoly], by norm_num [shahBlockObj],
    strict_max_of_le_of_eq fun p ⟨⟨_, _, _, _, _, h58, _⟩, hcut⟩ hge ↦ by
      dsimp only [shahBlockObj] at hge; exact ⟨by linarith, by linarith⟩⟩

private lemma shahBlock_cut2_x0_opt :
    let S := {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ p.1 ≤ 0}
    ((0 : ℝ), (3 / 10 : ℝ)) ∈ S ∧ shahBlockObj (0, 3 / 10) = 3 / 2 ∧
      ∀ p ∈ S, p ≠ (0, 3 / 10) → shahBlockObj p < 3 / 2 := by intro S; exact
  ⟨by norm_num [S, shahBlockPoly], by norm_num [shahBlockObj],
    strict_max_of_le_of_eq fun p ⟨⟨hx0, _, _, _, h71, _, _⟩, _, hx_le⟩ hge ↦ by
      dsimp only [shahBlockObj] at hge; exact ⟨by linarith, by linarith⟩⟩
private lemma shahBlock_cut2_x1_opt :
    let S := {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ 1 ≤ p.1}
    ((1 : ℝ), (1 / 10 : ℝ)) ∈ S ∧ shahBlockObj (1, 1 / 10) = 13 / 2 ∧
      ∀ p ∈ S, p ≠ (1, 1 / 10) → shahBlockObj p < 13 / 2 := by intro S; exact
  ⟨by norm_num [S, shahBlockPoly], by norm_num [shahBlockObj],
    strict_max_of_le_of_eq fun p ⟨⟨_, hx1, _, _, _, _, _⟩, hcut, hx_ge⟩ hge ↦ by
      dsimp only [shahBlockObj] at hge; exact ⟨by linarith, by linarith⟩⟩
private lemma shahBlock_cut2_y0_opt :
    let S := {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ p.2 ≤ 0}
    ((1 : ℝ), (0 : ℝ)) ∈ S ∧ shahBlockObj (1, 0) = 6 ∧
      ∀ p ∈ S, p ≠ (1, 0) → shahBlockObj p < 6 := by intro S; exact
  ⟨by norm_num [S, shahBlockPoly], by norm_num [shahBlockObj],
    strict_max_of_le_of_eq fun p ⟨⟨_, hx1, hy0, _, _, _, _⟩, _, hy_le⟩ hge ↦ by
      dsimp only [shahBlockObj] at hge; exact ⟨by linarith, by linarith⟩⟩
private lemma shahBlock_cut2_y1_opt :
    let S := {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ 1 ≤ p.2}
    ((1 / 10 : ℝ), (1 : ℝ)) ∈ S ∧ shahBlockObj (1 / 10, 1) = 28 / 5 ∧
      ∀ p ∈ S, p ≠ (1 / 10, 1) → shahBlockObj p < 28 / 5 := by intro S; exact
  ⟨by norm_num [S, shahBlockPoly], by norm_num [shahBlockObj],
    strict_max_of_le_of_eq fun p ⟨⟨_, _, _, hy1_le, h71, h58, _⟩, _, hy1_ge⟩ _ ↦
      ⟨by linarith, by linarith⟩⟩
private lemma shahBlock_cut2_x0_y0_opt :
    let S := {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ p.1 ≤ 0 ∧ p.2 ≤ 0}
    ((0 : ℝ), (0 : ℝ)) ∈ S ∧ shahBlockObj (0, 0) = 0 ∧
      ∀ p ∈ S, p ≠ (0, 0) → shahBlockObj p < 0 := by intro S; exact
  ⟨by norm_num [S, shahBlockPoly], by norm_num [shahBlockObj],
    strict_max_of_le_of_eq fun p ⟨⟨hx0, _, hy0, _, _, _, _⟩, _, hx_le, hy_le⟩ _ ↦
      ⟨by linarith, by linarith⟩⟩
private lemma shahBlock_cut2_x1_y0_opt :
    let S := {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ 1 ≤ p.1 ∧ p.2 ≤ 0}
    ((1 : ℝ), (0 : ℝ)) ∈ S ∧ shahBlockObj (1, 0) = 6 ∧
      ∀ p ∈ S, p ≠ (1, 0) → shahBlockObj p < 6 := by intro S; exact
  ⟨by norm_num [S, shahBlockPoly], by norm_num [shahBlockObj],
    strict_max_of_le_of_eq fun p ⟨⟨_, hx1, hy0, _, _, _, _⟩, _, hx_ge, hy_le⟩ _ ↦
      ⟨by linarith, by linarith⟩⟩
private lemma shahBlock_cut2_x0_y1_empty :
    {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ p.1 ≤ 0 ∧ 1 ≤ p.2} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro p ⟨⟨_, _, _, _, h71, _, _⟩, _, hx_le, hy_ge⟩; linarith
private lemma shahBlock_cut2_x1_y1_empty :
    {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro p ⟨_, hcut, hx_ge, hy_ge⟩; linarith

/-! ### 3. Product $0$--$1$ MILP Family and Competing Root Cut Pools -/

/-- Variable index $\langle i, \dots \rangle \in \{0, \dots, m - 1\}$ of $x_i$ in block $i$. -/
def shahXIdx {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨i.val, by omega⟩

/-- Variable index $\langle m + i, \dots \rangle \in \{m, \dots, 2m - 1\}$ of $y_i$ in block $i$,
ordered so every $x_i$ strictly precedes every $y_j$. -/
def shahYIdx {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨m + i.val, by omega⟩

@[simp] lemma val_shahXIdx {m : ℕ} (i : Fin m) : (shahXIdx i).val = i.val := by simp [shahXIdx]
@[simp] lemma val_shahYIdx {m : ℕ} (i : Fin m) : (shahYIdx i).val = m + i.val := by simp [shahYIdx]

private lemma shahXIdx_injective (m : ℕ) : Function.Injective (shahXIdx (m := m)) :=
  fun _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h)
private lemma shahYIdx_injective (m : ℕ) : Function.Injective (shahYIdx (m := m)) := fun _ _ h ↦ by
  have hv := congr_arg Fin.val h; simp only [val_shahYIdx] at hv; exact Fin.ext (by omega)
private lemma shahXIdx_lt_shahYIdx {m : ℕ} (i j : Fin m) : shahXIdx i < shahYIdx j := by
  change i.val < m + j.val; omega
private lemma shahXIdx_ne_shahYIdx {m : ℕ} (i j : Fin m) : shahXIdx i ≠ shahYIdx j :=
  (shahXIdx_lt_shahYIdx i j).ne

private def shahVarEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun := Sum.elim shahXIdx shahYIdx
  invFun v := if hv : v.val < m then Sum.inl ⟨v.val, hv⟩ else Sum.inr ⟨v.val - m, by omega⟩
  left_inv x := by
    rcases x with i | i
    · simp [shahXIdx, i.isLt]
    · have hnot : ¬ (m + i.val < m) := by omega
      simp [shahYIdx, hnot]
  right_inv v := by dsimp only; split_ifs with hv; exacts [by ext; simp, by ext; simp; omega]

private lemma shah_var_cases {m : ℕ} (v : Fin (2 * m)) :
    (∃ i : Fin m, v = shahXIdx i) ∨ (∃ i : Fin m, v = shahYIdx i) :=
  if hv : v.val < m then Or.inl ⟨⟨v.val, hv⟩, by ext; simp⟩
  else Or.inr ⟨⟨v.val - m, by omega⟩, by ext; simp; omega⟩
private lemma sum_fin_two_mul {m : ℕ} (f : Fin (2 * m) → ℝ) :
    (∑ v : Fin (2 * m), f v) = ∑ i : Fin m, (f (shahXIdx i) + f (shahYIdx i)) := by
  rw [← Equiv.sum_comp (shahVarEquiv m) f, Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl
private lemma sum_block_pair {m : ℕ} (i : Fin m) (a b : ℝ) (g : Fin (2 * m) → ℝ) :
    (∑ v : Fin (2 * m), (if v = shahXIdx i then a else if v = shahYIdx i then b else 0) * g v) =
      a * g (shahXIdx i) + b * g (shahYIdx i) := by
  rw [sum_fin_two_mul]
  have hcongr : ∀ j : Fin m,
      ((if shahXIdx j = shahXIdx i then a else if shahXIdx j = shahYIdx i then b else 0) *
          g (shahXIdx j) +
       (if shahYIdx j = shahXIdx i then a else if shahYIdx j = shahYIdx i then b else 0) *
          g (shahYIdx j)) = if j = i then a * g (shahXIdx i) + b * g (shahYIdx i) else 0 := by
    intro j; have hyx : shahYIdx j ≠ shahXIdx i := (shahXIdx_ne_shahYIdx i j).symm
    by_cases hj : j = i
    · subst hj; simp [hyx]
    · have hxx : shahXIdx j ≠ shahXIdx i := fun h ↦ hj (shahXIdx_injective m h)
      have hyy : shahYIdx j ≠ shahYIdx i := fun h ↦ hj (shahYIdx_injective m h)
      simp [hj, hxx, hyy, shahXIdx_ne_shahYIdx j i, hyx]
  rw [Finset.sum_congr rfl fun j _ ↦ hcongr j]; simp
private lemma eucNorm_block_pair {m : ℕ} (i : Fin m) (a b : ℝ) :
    eucNorm (fun v : Fin (2 * m) ↦ if v = shahXIdx i then a else if v = shahYIdx i then b else 0) =
      Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [eucNorm_eq_sqrt_sum]
  have hsq : ∀ v : Fin (2 * m),
      (if v = shahXIdx i then a else if v = shahYIdx i then b else 0) ^ 2 =
      (if v = shahXIdx i then a ^ 2 else if v = shahYIdx i then b ^ 2 else 0) * 1 :=
    fun _ ↦ by split_ifs <;> ring
  simp_rw [hsq, sum_block_pair i (a ^ 2) (b ^ 2) (fun _ ↦ 1), mul_one]

/-- Coordinate pair $(x_i, y_i)$ extracted from $z \in \mathbb{R}^{2m}$ on block $i$. -/
def shahBlock {m : ℕ} (z : Fin (2 * m) → ℝ) (i : Fin m) : ℝ × ℝ :=
  (z (shahXIdx i), z (shahYIdx i))

/-- Vector in $\mathbb{R}^{2m}$ assembled from block coordinate pairs `p : Fin m → ℝ × ℝ`. -/
def shahVec {m : ℕ} (p : Fin m → ℝ × ℝ) : Fin (2 * m) → ℝ :=
  fun v ↦ if hv : v.val < m then (p ⟨v.val, hv⟩).1 else (p ⟨v.val - m, by omega⟩).2

@[simp] lemma shahVec_shahXIdx {m : ℕ} (p : Fin m → ℝ × ℝ) (i : Fin m) :
    shahVec p (shahXIdx i) = (p i).1 := by simp [shahVec, shahXIdx, i.isLt]
@[simp] lemma shahVec_shahYIdx {m : ℕ} (p : Fin m → ℝ × ℝ) (i : Fin m) :
    shahVec p (shahYIdx i) = (p i).2 := by
  have hnot : ¬ (m + i.val < m) := by omega
  simp [shahVec, shahYIdx, hnot]
@[simp] lemma shahBlock_shahVec {m : ℕ} (p : Fin m → ℝ × ℝ) (i : Fin m) :
    shahBlock (shahVec p) i = p i := by ext <;> simp [shahBlock]
@[simp] lemma shahVec_shahBlock {m : ℕ} (z : Fin (2 * m) → ℝ) :
    shahVec (shahBlock z) = z := by
  ext v; simp only [shahVec, shahBlock]; split_ifs with hv
  · rfl
  · congr 1; ext; simp; omega

private def shahRowCoeffs : Fin 7 → ℝ × ℝ
  | 0 => (-1, 0) | 1 => (1, 0) | 2 => (0, -1) | 3 => (0, 1)
  | 4 => (-7, 1) | 5 => (5, 8) | 6 => (3, 2)
private noncomputable def shahRowRHS : Fin 7 → ℝ
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 3 / 10 | 5 => 17 / 2 | 6 => 37 / 10

/-- The $m$-block pure binary MILP instance $I_m$ with $2m$ binary variables and $7m$ defining
inequalities encoding $(x_i, y_i) \in P$ for each block $i \in \{0, \dots, m - 1\}$ under objective
$\sum_{i=0}^{m-1} (6 x_i + 5 y_i)$. -/
noncomputable def shahCutMILP (m : ℕ) : MILPInstance (7 * m) (2 * m) where
  A := Matrix.of fun r v ↦
    let blk : Fin m := ⟨r.val / 7, by omega⟩
    let q : Fin 7 := ⟨r.val % 7, Nat.mod_lt _ (by decide)⟩
    if v = shahXIdx blk then (shahRowCoeffs q).1
    else if v = shahYIdx blk then (shahRowCoeffs q).2 else 0
  b r := shahRowRHS ⟨r.val % 7, Nat.mod_lt _ (by decide)⟩
  c v := if v.val < m then 6 else 5
  n₁ := 2 * m

private lemma shahCutMILP_row_mulVec {m : ℕ} (z : Fin (2 * m) → ℝ) (r : Fin (7 * m)) :
    ((shahCutMILP m).A *ᵥ z) r =
      let blk : Fin m := ⟨r.val / 7, by omega⟩
      let q : Fin 7 := ⟨r.val % 7, Nat.mod_lt _ (by decide)⟩
      (shahRowCoeffs q).1 * z (shahXIdx blk) + (shahRowCoeffs q).2 * z (shahYIdx blk) := by
  simpa [Matrix.mulVec, dotProduct, shahCutMILP] using
    sum_block_pair (⟨r.val / 7, by omega⟩ : Fin m)
      (shahRowCoeffs ⟨r.val % 7, Nat.mod_lt _ (by decide)⟩).1
      (shahRowCoeffs ⟨r.val % 7, Nat.mod_lt _ (by decide)⟩).2 z

lemma mem_lpRegion_shahCutMILP_iff {m : ℕ} {z : Fin (2 * m) → ℝ} :
    z ∈ (shahCutMILP m).lpRegion ↔ ∀ i : Fin m, shahBlock z i ∈ shahBlockPoly := by
  rw [MILPInstance.mem_lpRegion_iff]; constructor
  · intro h i
    have hrow (q : Fin 7) :
        (shahRowCoeffs q).1 * z (shahXIdx i) + (shahRowCoeffs q).2 * z (shahYIdx i) ≤
          shahRowRHS q := by
      let r : Fin (7 * m) := ⟨7 * i.val + q.val, by omega⟩
      have hr := h r; rw [shahCutMILP_row_mulVec] at hr
      have hblk : (⟨r.val / 7, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [r]; omega)
      have hq : (⟨r.val % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = q := Fin.ext (by dsimp [r]; omega)
      simpa [shahCutMILP, hblk, hq] using hr
    have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
    have h4 := hrow 4; have h5 := hrow 5; have h6 := hrow 6
    simp only [shahRowCoeffs, shahRowRHS] at h0 h1 h2 h3 h4 h5 h6
    simp only [shahBlockPoly, shahBlock, Set.mem_ofPred_eq]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  · intro h r; rw [shahCutMILP_row_mulVec]
    let blk : Fin m := ⟨r.val / 7, by omega⟩
    obtain ⟨hx0, hx1, hy0, hy1, h71, h58, h32⟩ := h blk
    simp only [shahBlock] at hx0 hx1 hy0 hy1 h71 h58 h32
    suffices ∀ q : Fin 7, (shahRowCoeffs q).1 * z (shahXIdx blk) +
        (shahRowCoeffs q).2 * z (shahYIdx blk) ≤ shahRowRHS q from
      this ⟨r.val % 7, Nat.mod_lt _ (by decide)⟩
    intro q; fin_cases q <;> simp only [shahRowCoeffs, shahRowRHS] <;> linarith

private lemma obj_shahCutMILP {m : ℕ} (z : Fin (2 * m) → ℝ) :
    (shahCutMILP m).c ⬝ᵥ z = ∑ i : Fin m, shahBlockObj (shahBlock z i) := by
  simp only [dotProduct, sum_fin_two_mul, shahCutMILP, val_shahXIdx, val_shahYIdx, shahBlockObj,
    shahBlock]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnot : ¬ (m + i.val < m) := by omega
  simp [i.isLt, hnot]

/-- `shahCutMILP m` is a pure binary ($0$--$1$) MILP for every $m \in \mathbb{N}$. -/
theorem isBinaryMILP_shahCutMILP (m : ℕ) : (shahCutMILP m).IsBinaryMILP := by
  rw [MILPInstance.isBinaryMILP_iff]; refine ⟨rfl, fun z hz v ↦ ?_⟩
  rw [mem_lpRegion_shahCutMILP_iff] at hz
  by_cases hv : v.val < m
  · obtain ⟨hx0, hx1, _⟩ := hz ⟨v.val, hv⟩; exact ⟨hx0, hx1⟩
  · have hi := hz ⟨v.val - m, by omega⟩
    have hveq : shahYIdx ⟨v.val - m, by omega⟩ = v := by ext; simp; omega
    rw [← hveq]; exact ⟨hi.2.2.1, hi.2.2.2.1⟩

private lemma shahBlock_mem_pair_of_mipRegion {m : ℕ} {z : Fin (2 * m) → ℝ}
    (hz : z ∈ (shahCutMILP m).mipRegion) (i : Fin m) :
    shahBlock z i = (0, 0) ∨ shahBlock z i = (1, 0) := by
  rw [(isBinaryMILP_shahCutMILP m).mem_mipRegion_iff_isBinaryVec,
    mem_lpRegion_shahCutMILP_iff] at hz
  have hbin : shahBlock z i ∈
      {p ∈ shahBlockPoly | Optimization.IsBinary p.1 ∧ Optimization.IsBinary p.2} :=
    ⟨hz.1 i, hz.2 (shahXIdx i), hz.2 (shahYIdx i)⟩
  rwa [shahBlockPoly_inter_binary] at hbin

/-- Uncut root LP optimum of `shahCutMILP m`, setting $(x_i, y_i) = (9/10, 1/2)$ in every block. -/
noncomputable def shahRootLPOpt (m : ℕ) : Fin (2 * m) → ℝ := shahVec fun _ ↦ (9 / 10, 1 / 2)

/-- Block-$i$ cut $20 y_i - 7 x_i \le 0$ belonging to $\mathcal{C}_1$. -/
def shahCut1 (m : ℕ) (i : Fin m) : LinearCut (2 * m) where
  α v := if v = shahXIdx i then -7 else if v = shahYIdx i then 20 else 0
  β := 0

/-- Block-$i$ cut $13 x_i + 10 y_i \le 14$ belonging to $\mathcal{C}_2$. -/
def shahCut2 (m : ℕ) (i : Fin m) : LinearCut (2 * m) where
  α v := if v = shahXIdx i then 13 else if v = shahYIdx i then 10 else 0
  β := 14

private lemma shahCut1_dotProduct {m : ℕ} (i : Fin m) (z : Fin (2 * m) → ℝ) :
    (shahCut1 m i).α ⬝ᵥ z = 20 * (shahBlock z i).2 - 7 * (shahBlock z i).1 := by
  have h := sum_block_pair i (-7) 20 z; simp only [dotProduct, shahCut1, shahBlock]; linarith
private lemma shahCut2_dotProduct {m : ℕ} (i : Fin m) (z : Fin (2 * m) → ℝ) :
    (shahCut2 m i).α ⬝ᵥ z = 13 * (shahBlock z i).1 + 10 * (shahBlock z i).2 := by
  simpa [dotProduct, shahCut2, shahBlock] using sum_block_pair i 13 10 z
private lemma shahCut1_injective (m : ℕ) : Function.Injective (shahCut1 m) := by
  intro i j h; by_contra hij
  have hval := congr_fun (congr_arg LinearCut.α h) (shahXIdx i)
  have hxx : shahXIdx i ≠ shahXIdx j := fun heq ↦ hij (shahXIdx_injective m heq)
  simp only [shahCut1, ↓reduceIte, hxx, shahXIdx_ne_shahYIdx i j] at hval; norm_num at hval
private lemma shahCut2_injective (m : ℕ) : Function.Injective (shahCut2 m) := by
  intro i j h; by_contra hij
  have hval := congr_fun (congr_arg LinearCut.α h) (shahXIdx i)
  have hxx : shahXIdx i ≠ shahXIdx j := fun heq ↦ hij (shahXIdx_injective m heq)
  simp only [shahCut2, ↓reduceIte, hxx, shahXIdx_ne_shahYIdx i j] at hval; norm_num at hval

/-- First root cut set $\mathcal{C}_1 = \{20 y_i - 7 x_i \le 0 : i \in [m]\}$. -/
def shahCutSet1 (m : ℕ) : Finset (LinearCut (2 * m)) :=
  Finset.univ.map ⟨shahCut1 m, shahCut1_injective m⟩

/-- Second root cut set $\mathcal{C}_2 = \{13 x_i + 10 y_i \le 14 : i \in [m]\}$. -/
def shahCutSet2 (m : ℕ) : Finset (LinearCut (2 * m)) :=
  Finset.univ.map ⟨shahCut2 m, shahCut2_injective m⟩

@[simp] lemma card_shahCutSet1 (m : ℕ) : (shahCutSet1 m).card = m := by simp [shahCutSet1]
@[simp] lemma card_shahCutSet2 (m : ℕ) : (shahCutSet2 m).card = m := by simp [shahCutSet2]
@[simp] lemma mem_shahCutSet1_iff {m : ℕ} {cut : LinearCut (2 * m)} :
    cut ∈ shahCutSet1 m ↔ ∃ i : Fin m, shahCut1 m i = cut := by simp [shahCutSet1]
@[simp] lemma mem_shahCutSet2_iff {m : ℕ} {cut : LinearCut (2 * m)} :
    cut ∈ shahCutSet2 m ↔ ∃ i : Fin m, shahCut2 m i = cut := by simp [shahCutSet2]

private lemma shah_node_lp_unique {m : ℕ} {𝒞 : Finset (LinearCut (2 * m))} {N : BBNode (2 * m)}
    {B : Fin m → Set (ℝ × ℝ)} {pStar : Fin m → ℝ × ℝ} {v : Fin m → ℝ}
    (hReg : ∀ z : Fin (2 * m) → ℝ,
      z ∈ N.region (shahCutMILP m) 𝒞 ↔ ∀ i : Fin m, shahBlock z i ∈ B i)
    (hOpt : ∀ i : Fin m, pStar i ∈ B i ∧ shahBlockObj (pStar i) = v i ∧
      ∀ p ∈ B i, p ≠ pStar i → shahBlockObj p < v i) :
    N.lpOptSet (shahCutMILP m) 𝒞 = {shahVec pStar} ∧
      N.lpVal (shahCutMILP m) 𝒞 = ((∑ i : Fin m, v i : ℝ) : EReal) := by
  have hzMem : shahVec pStar ∈ N.region (shahCutMILP m) 𝒞 := by
    rw [hReg]; intro i; simpa using (hOpt i).1
  have hzObj : (shahCutMILP m).c ⬝ᵥ shahVec pStar = ∑ i : Fin m, v i := by
    rw [obj_shahCutMILP]; exact Finset.sum_congr rfl fun i _ ↦ by simpa using (hOpt i).2.1
  have hStrict : ∀ z ∈ N.region (shahCutMILP m) 𝒞, z ≠ shahVec pStar →
      (shahCutMILP m).c ⬝ᵥ z < ∑ i : Fin m, v i := by
    intro z hz hne; rw [hReg] at hz
    have hex : ∃ i : Fin m, shahBlock z i ≠ pStar i := by
      by_contra hall; push Not at hall; apply hne
      rw [← shahVec_shahBlock z]; congr 1; ext i <;> simp [hall i]
    obtain ⟨i₀, hi₀⟩ := hex; rw [obj_shahCutMILP]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, (hOpt i₀).2.2 _ (hz i₀) hi₀⟩
    by_cases hEq : shahBlock z i = pStar i
    · rw [hEq, (hOpt i).2.1]
    · exact ((hOpt i).2.2 _ (hz i) hEq).le
  have hSing := BBNode.lpOptSet_eq_singleton_of_strict_max hzMem hzObj hStrict
  have hMemOpt : shahVec pStar ∈ N.lpOptSet (shahCutMILP m) 𝒞 := by
    rw [hSing]; exact Set.mem_singleton _
  exact ⟨hSing, (BBNode.lpVal_eq_coe_of_mem_lpOptSet hMemOpt).trans (by rw [hzObj])⟩

/-- The uncut root LP relaxation of `shahCutMILP m` is uniquely optimized at `shahRootLPOpt m`. -/
theorem lpOptSet_root_shahCutMILP (m : ℕ) :
    (BBNode.root : BBNode (2 * m)).lpOptSet (shahCutMILP m) ∅ = {shahRootLPOpt m} := by
  refine (shah_node_lp_unique (B := fun _ ↦ shahBlockPoly)
    (pStar := fun _ ↦ (9 / 10, 1 / 2)) (v := fun _ ↦ 79 / 10) ?_ fun _ ↦ shahBlock_uncut_opt).1
  intro z; rw [BBNode.region_root, MILPInstance.cutRegion_empty, mem_lpRegion_shahCutMILP_iff]

/-- The uncut root LP value of `shahCutMILP m` equals $m \cdot (79 / 10)$. -/
theorem rootLPVal_shahCutMILP (m : ℕ) :
    (shahCutMILP m).rootLPVal = (m : ℝ) * (79 / 10) := by
  have hBdd := (isBinaryMILP_shahCutMILP m).isBounded_cutRegion ∅
  have hne : ((shahCutMILP m).cutRegion ∅).Nonempty := ⟨shahRootLPOpt m, by
    rw [MILPInstance.cutRegion_empty, mem_lpRegion_shahCutMILP_iff]
    intro i; simpa [shahRootLPOpt] using shahBlock_uncut_opt.1⟩
  have hVal := (shah_node_lp_unique (m := m) (N := BBNode.root) (𝒞 := ∅)
    (B := fun _ ↦ shahBlockPoly) (pStar := fun _ ↦ (9 / 10, 1 / 2)) (v := fun _ ↦ 79 / 10)
    (fun z ↦ by rw [BBNode.region_root, MILPInstance.cutRegion_empty,
      mem_lpRegion_shahCutMILP_iff]) (fun _ ↦ shahBlock_uncut_opt)).2
  rw [BBNode.lpVal_root_eq_coe_lpOptVal hBdd hne] at hVal
  simpa [MILPInstance.rootLPVal_def] using EReal.coe_eq_coe_iff.mp hVal

/-- The mixed-integer optimal value of `shahCutMILP m` equals $6 m$. -/
theorem mipOptVal_shahCutMILP (m : ℕ) : (shahCutMILP m).mipOptVal = 6 * (m : ℝ) := by
  let xStar : Fin (2 * m) → ℝ := shahVec fun _ ↦ (1, 0)
  have hxMIP : xStar ∈ (shahCutMILP m).mipRegion := by
    rw [(isBinaryMILP_shahCutMILP m).mem_mipRegion_iff_isBinaryVec, mem_lpRegion_shahCutMILP_iff]
    refine ⟨fun _ ↦ by norm_num [xStar, shahBlockPoly], fun v ↦ ?_⟩
    simp only [xStar, shahVec]; split_ifs <;> simp
  refine (shahCutMILP m).mipOptVal_eq_of_mem_of_forall_le hxMIP (fun z hz ↦ ?_)
    (by rw [obj_shahCutMILP]; simp [xStar, shahBlockObj, mul_comm])
  rw [obj_shahCutMILP]
  have hle : ∀ i : Fin m, shahBlockObj (shahBlock z i) ≤ 6 := fun i ↦ by
    rcases shahBlock_mem_pair_of_mipRegion hz i with h | h <;> rw [h] <;> norm_num [shahBlockObj]
  exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq (by simp [mul_comm])

private lemma isCuttingPlaneAt_shahCut1 (m : ℕ) (i : Fin m) :
    (shahCut1 m i).IsCuttingPlaneAt (shahCutMILP m) (shahRootLPOpt m) := by
  rw [LinearCut.isCuttingPlaneAt_iff, LinearCut.isValidFor_iff]; refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [shahCut1_dotProduct]
    rcases shahBlock_mem_pair_of_mipRegion hz i with h | h <;> rw [h] <;> norm_num [shahCut1]
  · rw [shahCut1_dotProduct]; simp only [shahRootLPOpt, shahBlock_shahVec, shahCut1]; norm_num
private lemma isCuttingPlaneAt_shahCut2 (m : ℕ) (i : Fin m) :
    (shahCut2 m i).IsCuttingPlaneAt (shahCutMILP m) (shahRootLPOpt m) := by
  rw [LinearCut.isCuttingPlaneAt_iff, LinearCut.isValidFor_iff]; refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [shahCut2_dotProduct]
    rcases shahBlock_mem_pair_of_mipRegion hz i with h | h <;> rw [h] <;> norm_num [shahCut2]
  · rw [shahCut2_dotProduct]; simp only [shahRootLPOpt, shahBlock_shahVec, shahCut2]; norm_num

/-- Every cut in `shahCutSet1 m ∪ shahCutSet2 m` is a cutting plane at `shahRootLPOpt m`. -/
theorem isCuttingPlaneAt_mem_shahCutPool {m : ℕ} {cut : LinearCut (2 * m)}
    (hcut : cut ∈ shahCutSet1 m ∪ shahCutSet2 m) :
    cut.IsCuttingPlaneAt (shahCutMILP m) (shahRootLPOpt m) := by
  rcases Finset.mem_union.mp hcut with h1 | h2
  · obtain ⟨i, rfl⟩ := mem_shahCutSet1_iff.mp h1; exact isCuttingPlaneAt_shahCut1 m i
  · obtain ⟨i, rfl⟩ := mem_shahCutSet2_iff.mp h2; exact isCuttingPlaneAt_shahCut2 m i

private lemma singleCut_lpOptVal {m : ℕ} (i : Fin m) (cut : LinearCut (2 * m))
    (Pcut : ℝ × ℝ → Prop) (p₀ : ℝ × ℝ) (v₀ : ℝ)
    (hCutIff : ∀ z : Fin (2 * m) → ℝ, cut.α ⬝ᵥ z ≤ cut.β ↔ Pcut (shahBlock z i))
    (hOpt₀ : p₀ ∈ {p ∈ shahBlockPoly | Pcut p} ∧ shahBlockObj p₀ = v₀ ∧
      ∀ p ∈ {p ∈ shahBlockPoly | Pcut p}, p ≠ p₀ → shahBlockObj p < v₀) :
    (shahCutMILP m).lpOptVal {cut} = ((m : ℝ) - 1) * (79 / 10) + v₀ := by
  let B : Fin m → Set (ℝ × ℝ) := fun j ↦
    if j = i then {p ∈ shahBlockPoly | Pcut p} else shahBlockPoly
  let pStar : Fin m → ℝ × ℝ := fun j ↦ if j = i then p₀ else (9 / 10, 1 / 2)
  let v : Fin m → ℝ := fun j ↦ if j = i then v₀ else 79 / 10
  have hReg : ∀ z : Fin (2 * m) → ℝ,
      z ∈ (BBNode.root : BBNode (2 * m)).region (shahCutMILP m) {cut} ↔
        ∀ j : Fin m, shahBlock z j ∈ B j := fun z ↦ by
    rw [BBNode.region_root, MILPInstance.mem_cutRegion_iff, mem_lpRegion_shahCutMILP_iff]
    simp only [Finset.mem_singleton, forall_eq, hCutIff]
    refine ⟨fun ⟨hz, hc⟩ j ↦ ?_, fun hj ↦ ⟨fun j ↦ ?_, ?_⟩⟩
    · dsimp only [B]; split_ifs with hji
      · subst hji; exact ⟨hz _, hc⟩
      · exact hz j
    · have hj' := hj j; dsimp only [B] at hj'; split_ifs at hj'; exacts [hj'.1, hj']
    · have hi' := hj i; simp only [B, ↓reduceIte] at hi'; exact hi'.2
  have hBdd := (isBinaryMILP_shahCutMILP m).isBounded_cutRegion {cut}
  have hne : ((shahCutMILP m).cutRegion {cut}).Nonempty := ⟨shahVec pStar, by
    rw [← BBNode.region_root, hReg]; intro j; dsimp only [B, pStar]; rw [shahBlock_shahVec]
    split_ifs; exacts [hOpt₀.1, shahBlock_uncut_opt.1]⟩
  have hVal := (shah_node_lp_unique (m := m) (N := BBNode.root) (𝒞 := {cut}) (B := B)
    (pStar := pStar) (v := v) hReg fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [B, pStar, v] using hOpt₀
      · simpa [B, pStar, v, hji] using shahBlock_uncut_opt).2
  rw [BBNode.lpVal_root_eq_coe_lpOptVal hBdd hne] at hVal
  have hReal := EReal.coe_eq_coe_iff.mp hVal
  have hadd := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
  have herase : ∑ j ∈ Finset.univ.erase i, v j = ((m : ℝ) - 1) * (79 / 10) := by
    have hcongr : ∑ j ∈ Finset.univ.erase i, v j = ∑ _ ∈ Finset.univ.erase i, (79 / 10 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [v, Finset.ne_of_mem_erase hj]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_of_lt i.isLt), Nat.cast_one]
  rw [hReal, ← hadd, herase]; simp only [v, ↓reduceIte]; ring

/-- Single-cut root LP bound improvement of `shahCut1 m i` equals $3 / 20$. -/
theorem singleCutImprovement_shahCut1 (m : ℕ) (i : Fin m) :
    (shahCutMILP m).singleCutImprovement (shahCut1 m i) = 3 / 20 := by
  rw [MILPInstance.singleCutImprovement_def, MILPInstance.lpBoundImprovement_def,
    rootLPVal_shahCutMILP, singleCut_lpOptVal i (shahCut1 m i) (fun p ↦ 20 * p.2 - 7 * p.1 ≤ 0)
      (1, 7 / 20) (31 / 4) (fun z ↦ by rw [shahCut1_dotProduct]; rfl) shahBlock_cut1_opt]; ring

/-- Single-cut root LP bound improvement of `shahCut2 m i` equals $23 / 20$. -/
theorem singleCutImprovement_shahCut2 (m : ℕ) (i : Fin m) :
    (shahCutMILP m).singleCutImprovement (shahCut2 m i) = 23 / 20 := by
  rw [MILPInstance.singleCutImprovement_def, MILPInstance.lpBoundImprovement_def,
    rootLPVal_shahCutMILP, singleCut_lpOptVal i (shahCut2 m i) (fun p ↦ 13 * p.1 + 10 * p.2 ≤ 14)
      (1 / 2, 3 / 4) (27 / 4) (fun z ↦ by rw [shahCut2_dotProduct]; rfl) shahBlock_cut2_opt]; ring

/-- Efficacy of `shahCut1 m i` at `shahRootLPOpt m` equals $37 / (10 \sqrt{449})$. -/
theorem efficacy_shahCut1 (m : ℕ) (i : Fin m) :
    (shahCut1 m i).efficacy (shahRootLPOpt m) = 37 / (10 * Real.sqrt 449) := by
  rw [LinearCut.efficacy_def, shahCut1_dotProduct]
  have hnorm : eucNorm (shahCut1 m i).α = Real.sqrt 449 := by
    simpa [shahCut1] using (eucNorm_block_pair i (-7) 20).trans (by norm_num)
  rw [hnorm]; simp only [shahRootLPOpt, shahBlock_shahVec, shahCut1]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 449)).ne']; ring

/-- Efficacy of `shahCut2 m i` at `shahRootLPOpt m` equals $27 / (10 \sqrt{269})$. -/
theorem efficacy_shahCut2 (m : ℕ) (i : Fin m) :
    (shahCut2 m i).efficacy (shahRootLPOpt m) = 27 / (10 * Real.sqrt 269) := by
  rw [LinearCut.efficacy_def, shahCut2_dotProduct]
  have hnorm : eucNorm (shahCut2 m i).α = Real.sqrt 269 := by
    simpa [shahCut2] using (eucNorm_block_pair i 13 10).trans (by norm_num)
  rw [hnorm]; simp only [shahRootLPOpt, shahBlock_shahVec, shahCut2]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 269)).ne']; ring

/-- Selecting the top $m$ cuts from `shahCutSet1 m ∪ shahCutSet2 m` by single-cut LP bound
improvement uniquely returns `shahCutSet2 m`. -/
theorem isUniqueTopKSubset_shahCutSet2_singleCutImprovement (m : ℕ) :
    IsUniqueTopKSubset (shahCutSet1 m ∪ shahCutSet2 m) m
      (shahCutMILP m).singleCutImprovement (shahCutSet2 m) := by
  rw [isUniqueTopKSubset_def]
  refine ⟨Finset.subset_union_right, card_shahCutSet2 m, fun a ha b hb ↦ ?_⟩
  obtain ⟨i, rfl⟩ := mem_shahCutSet2_iff.mp ha
  obtain ⟨hbU, hbNot2⟩ := Finset.mem_sdiff.mp hb
  rcases Finset.mem_union.mp hbU with hb1 | hb2
  · obtain ⟨j, rfl⟩ := mem_shahCutSet1_iff.mp hb1
    rw [singleCutImprovement_shahCut1, singleCutImprovement_shahCut2]; norm_num
  · exact False.elim (hbNot2 hb2)

/-- Selecting the top $m$ cuts from `shahCutSet1 m ∪ shahCutSet2 m` by efficacy at
`shahRootLPOpt m` uniquely returns `shahCutSet1 m`. -/
theorem isUniqueTopKSubset_shahCutSet1_efficacy (m : ℕ) :
    IsUniqueTopKSubset (shahCutSet1 m ∪ shahCutSet2 m) m
      (fun cut ↦ cut.efficacy (shahRootLPOpt m)) (shahCutSet1 m) := by
  rw [isUniqueTopKSubset_def]
  refine ⟨Finset.subset_union_left, card_shahCutSet1 m, fun a ha b hb ↦ ?_⟩
  obtain ⟨i, rfl⟩ := mem_shahCutSet1_iff.mp ha
  obtain ⟨hbU, hbNot1⟩ := Finset.mem_sdiff.mp hb
  rcases Finset.mem_union.mp hbU with hb1 | hb2
  · exact False.elim (hbNot1 hb1)
  · obtain ⟨j, rfl⟩ := mem_shahCutSet2_iff.mp hb2; rw [efficacy_shahCut1, efficacy_shahCut2]
    have h449 : 0 < Real.sqrt 449 := Real.sqrt_pos.mpr (by norm_num)
    have h269 : 0 < Real.sqrt 269 := Real.sqrt_pos.mpr (by norm_num)
    have hcmp : 27 * Real.sqrt 449 < 37 * Real.sqrt 269 := by
      have hsq : (27 * Real.sqrt 449) ^ 2 < (37 * Real.sqrt 269) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

/-! ### 4. Strong Branching Tree Size Separation (`shahCutSet1` vs. `shahCutSet2`) -/

private lemma policySB_eq_scoreBased {m n : ℕ} (ηSB : ℝ) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) :
    policySB ηSB I 𝒞 = scoreBasedPolicy (scoreSB ηSB I 𝒞) minIndexTieBreaker I 𝒞 := rfl

private lemma minIndexTieBreaker_eq_min' {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    minIndexTieBreaker S hS = S.min' hS := rfl

private lemma policySB_eq_some_of_min_cand {m n : ℕ} {ηSB : ℝ} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {N : BBNode n} {jStar : Fin n} (hj : jStar ∈ N.candidateVars I 𝒞)
    (hmax : ∀ j ∈ N.candidateVars I 𝒞, scoreSB ηSB I 𝒞 N j ≤ scoreSB ηSB I 𝒞 N jStar)
    (hmin : ∀ j ∈ N.candidateVars I 𝒞, jStar ≤ j) : policySB ηSB I 𝒞 N = some jStar := by
  have hCand : (N.candidateVars I 𝒞).Nonempty := ⟨jStar, hj⟩
  rw [policySB_eq_scoreBased, scoreBasedPolicy_eq_some_of_nonempty _ _ _ _ hCand,
    minIndexTieBreaker_eq_min']; congr 1
  let A := argmaxFinset (N.candidateVars I 𝒞) (scoreSB ηSB I 𝒞 N)
  exact le_antisymm (Finset.min'_le A jStar (mem_argmaxFinset_iff.mpr ⟨hj, hmax⟩))
    (Finset.le_min' A (nonempty_argmaxFinset hCand _) jStar fun j hj' ↦
      hmin j (argmaxFinset_subset _ _ hj'))

private lemma valid_shahCutSet1 (m : ℕ) :
    ∀ cut ∈ shahCutSet1 m, cut.IsValidFor (shahCutMILP m) := fun _ h ↦ by
  obtain ⟨i, rfl⟩ := mem_shahCutSet1_iff.mp h; exact (isCuttingPlaneAt_shahCut1 m i).1

private lemma valid_shahCutSet2 (m : ℕ) :
    ∀ cut ∈ shahCutSet2 m, cut.IsValidFor (shahCutMILP m) := fun _ h ↦ by
  obtain ⟨i, rfl⟩ := mem_shahCutSet2_iff.mp h; exact (isCuttingPlaneAt_shahCut2 m i).1

private lemma mem_intVarSet_shahCutMILP {m : ℕ} (j : Fin (2 * m)) :
    j ∈ (shahCutMILP m).intVarSet := by rw [MILPInstance.mem_intVarSet_iff]; exact j.isLt

private lemma shah_splitBound_zero {m : ℕ} (N : BBNode (2 * m))
    (𝒞 : Finset (LinearCut (2 * m))) (j : Fin (2 * m)) :
    N.splitBound (shahCutMILP m) 𝒞 j = 0 :=
  N.splitBound_eq_zero_of_isZeroOneMILP (isBinaryMILP_shahCutMILP m).isZeroOneMILP 𝒞
    (mem_intVarSet_shahCutMILP j)

private lemma mem_cutRegion_shahCutSet1_iff {m : ℕ} {z : Fin (2 * m) → ℝ} :
    z ∈ (shahCutMILP m).cutRegion (shahCutSet1 m) ↔
      ∀ i : Fin m, shahBlock z i ∈ {p ∈ shahBlockPoly | 20 * p.2 - 7 * p.1 ≤ 0} := by
  rw [MILPInstance.mem_cutRegion_iff, mem_lpRegion_shahCutMILP_iff]
  simp only [mem_shahCutSet1_iff, forall_exists_index, forall_apply_eq_imp_iff]
  simp_rw [shahCut1_dotProduct]; simp only [shahCut1, Set.mem_sep_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

private lemma mem_cutRegion_shahCutSet2_iff {m : ℕ} {z : Fin (2 * m) → ℝ} :
    z ∈ (shahCutMILP m).cutRegion (shahCutSet2 m) ↔
      ∀ i : Fin m, shahBlock z i ∈ {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14} := by
  rw [MILPInstance.mem_cutRegion_iff, mem_lpRegion_shahCutMILP_iff]
  simp only [mem_shahCutSet2_iff, forall_exists_index, forall_apply_eq_imp_iff]
  simp_rw [shahCut2_dotProduct]; simp only [shahCut2, Set.mem_sep_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

private lemma not_isIntVal_shah_frac {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ¬ IsIntVal x :=
  not_isIntVal_of_mem_Ioo_zero_one ⟨h0, h1⟩

private lemma not_hasIntegralLPOpt_of_cand {m : ℕ} {𝒞 : Finset (LinearCut (2 * m))}
    {N : BBNode (2 * m)} {zStar : Fin (2 * m) → ℝ} {j : Fin (2 * m)}
    (hOpt : N.lpOptSet (shahCutMILP m) 𝒞 = {zStar})
    (hj : j ∈ N.candidateVars (shahCutMILP m) 𝒞) : ¬ N.hasIntegralLPOpt (shahCutMILP m) 𝒞 := by
  rintro ⟨x, hxOpt, hxInt⟩; rw [hOpt, Set.mem_singleton_iff] at hxOpt; subst hxOpt
  exact ((BBNode.mem_candidateVars_iff_of_unique hOpt).mp hj).2
    ((mem_mixedIntPoints_iff_forall_isIntVal.mp hxInt) j (mem_intVarSet_shahCutMILP j))

/-- Adding root cut set `shahCutSet1 m` yields a strong branching tree of exact size $2m + 1$ for
every $\eta_{\mathrm{SB}} > 0$. -/
theorem bbTreeSize_policySB_shahCutSet1 {m : ℕ} {ηSB : ℝ} (hη : 0 < ηSB) :
    bbTreeSize (policySB ηSB (shahCutMILP m) (shahCutSet1 m))
      (shahCutMILP m) (shahCutSet1 m) = 2 * m + 1 := by
  set I := shahCutMILP m; set 𝒞₁ := shahCutSet1 m
  have hZO := (isBinaryMILP_shahCutMILP m).isZeroOneMILP
  have hBdd := (isBinaryMILP_shahCutMILP m).isBounded_cutRegion 𝒞₁
  let vars : Fin m → Fin (2 * m) := shahYIdx
  let dirs : Fin m → Bool := fun _ ↦ false
  let B : ℕ → Fin m → Set (ℝ × ℝ) := fun t i ↦
    if i.val < t then {p ∈ shahBlockPoly | 20 * p.2 - 7 * p.1 ≤ 0 ∧ p.2 ≤ 0}
    else {p ∈ shahBlockPoly | 20 * p.2 - 7 * p.1 ≤ 0}
  have hSpineReg : ∀ t ≤ m, ∀ z : Fin (2 * m) → ℝ,
      z ∈ (diveSpine vars dirs t).region I 𝒞₁ ↔ ∀ i : Fin m, shahBlock z i ∈ B t i := by
    intro t ht; induction t with
    | zero =>
      intro z; rw [diveSpine_zero, BBNode.region_root, mem_cutRegion_shahCutSet1_iff]; simp [B]
    | succ t ih =>
      have hlt : t < m := Nat.lt_of_succ_le ht
      intro z; rw [diveSpine_succ_of_lt vars dirs hlt]
      change z ∈ ((diveSpine vars dirs t).child0 (shahYIdx ⟨t, hlt⟩) 0).region I 𝒞₁ ↔ _
      rw [BBNode.region_child0, Set.mem_sep_iff, ih hlt.le, Int.cast_zero]
      refine ⟨fun ⟨hz, hzt⟩ i ↦ ?_, fun hz ↦ ⟨fun i ↦ ?_, ?_⟩⟩
      · have hzi := hz i; dsimp only [B] at hzi ⊢
        by_cases hi : i.val < t + 1
        · rw [ite_eq_left hi]; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | heq
          · rwa [ite_eq_left hlt'] at hzi
          · subst vars; obtain rfl : i = ⟨t, hlt⟩ := Fin.ext heq
            rw [ite_eq_right (Nat.lt_irrefl t)] at hzi; exact ⟨hzi.1, hzi.2, hzt⟩
        · rw [ite_eq_right hi]; rwa [ite_eq_right (by omega)] at hzi
      · have hzi := hz i; dsimp only [B] at hzi ⊢
        by_cases hi : i.val < t
        · rw [ite_eq_left hi]; rwa [ite_eq_left (Nat.lt_succ_of_lt hi)] at hzi
        · rw [ite_eq_right hi]; split_ifs at hzi; exacts [⟨hzi.1, hzi.2.1⟩, hzi]
      · have hzt := hz ⟨t, hlt⟩; dsimp only [B] at hzt
        rw [ite_eq_left (Nat.lt_succ_self t)] at hzt; exact hzt.2.2
  have hSpineLP : ∀ t ≤ m,
      (diveSpine vars dirs t).lpOptSet I 𝒞₁ =
        {shahVec fun i ↦ if i.val < t then (1, 0) else (1, 7 / 20)} ∧
      (diveSpine vars dirs t).lpVal I 𝒞₁ =
        ((∑ i : Fin m, (if i.val < t then (6 : ℝ) else 31 / 4) : ℝ) : EReal) := fun t ht ↦
    shah_node_lp_unique (hSpineReg t ht) fun i ↦ by
      dsimp only [B]; split_ifs; exacts [shahBlock_cut1_y0_opt, shahBlock_cut1_opt]
  have hChild1Empty : ∀ t ≤ m, ∀ i : Fin m,
      ((diveSpine vars dirs t).child1 (shahYIdx i) 0).region I 𝒞₁ = ∅ := by
    intro t ht i; rw [Set.eq_empty_iff_forall_notMem]; intro z hz
    rw [BBNode.region_child1, Set.mem_sep_iff, hSpineReg t ht, Int.cast_zero, zero_add] at hz
    have hzi := hz.1 i; dsimp only [B] at hzi
    have hmem : shahBlock z i ∈ {p ∈ shahBlockPoly | 20 * p.2 - 7 * p.1 ≤ 0 ∧ 1 ≤ p.2} := by
      split_ifs at hzi; exacts [⟨hzi.1, hzi.2.1, hz.2⟩, ⟨hzi.1, hzi.2, hz.2⟩]
    rw [shahBlock_cut1_y1_empty] at hmem; exact hmem
  have hCand_mem : ∀ t : Fin m,
      vars t ∈ (diveSpine vars dirs t.val).candidateVars I 𝒞₁ := fun t ↦ by
    rw [BBNode.mem_candidateVars_iff_of_unique (hSpineLP t.val t.isLt.le).1]
    refine ⟨mem_intVarSet_shahCutMILP _, ?_⟩
    simp only [vars, shahVec_shahYIdx, Nat.lt_irrefl, ↓reduceIte]
    exact not_isIntVal_shah_frac (by norm_num) (by norm_num)
  have hFeas : ∀ t : Fin m, ((diveSpine vars dirs t.val).region I 𝒞₁).Nonempty := fun t ↦ by
    have hm : shahVec (fun i ↦ if i.val < t.val then (1, 0) else (1, 7 / 20)) ∈
        (diveSpine vars dirs t.val).lpOptSet I 𝒞₁ := by
      rw [(hSpineLP t.val t.isLt.le).1]; exact Set.mem_singleton _
    exact ⟨_, hm.1⟩
  refine (bbTreeNodes_eq_chain_of_best_bound_dive hBdd (valid_shahCutSet1 m) hZO vars dirs
    hFeas (fun t ↦ not_hasIntegralLPOpt_of_cand (hSpineLP t.val t.isLt.le).1 (hCand_mem t))
    hCand_mem (fun t ↦ ?_) ?_ ?_ (fun s ↦ ?_)).2.2
  · refine policySB_eq_some_of_min_cand (hCand_mem t) (fun j _ ↦ ?_) (fun j hj ↦ ?_)
    · have htop : scoreSB ηSB I 𝒞₁ (diveSpine vars dirs t.val) (vars t) = ⊤ := by
        rw [scoreSB_eq_top_iff hη hBdd (hFeas t)]; right
        simpa [vars, shah_splitBound_zero] using hChild1Empty t.val t.isLt.le t
      rw [htop]; exact le_top
    · rw [BBNode.mem_candidateVars_iff_of_unique (hSpineLP t.val t.isLt.le).1] at hj
      rcases shah_var_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exfalso; apply hj.2; rw [shahVec_shahXIdx]; split_ifs <;> exact isIntVal_one
      · rw [shahVec_shahYIdx] at hj
        by_cases hi : i.val < t.val
        · exfalso; apply hj.2; rw [ite_eq_left hi]; exact isIntVal_zero
        · change m + t.val ≤ m + i.val; omega
  · refine ⟨shahVec fun _ ↦ (1, 0), ?_, ?_⟩
    · have hEq := (hSpineLP m le_rfl).1; simp only [Fin.is_lt, ↓reduceIte] at hEq
      rw [hEq]; exact Set.mem_singleton _
    · rw [mem_mixedIntPoints_iff_forall_isIntVal]
      intro j _; simp only [shahVec]; split_ifs <;> simp
  · rw [(hSpineLP m le_rfl).2, mipOptVal_shahCutMILP]; simp [Fin.is_lt, mul_comm]
  · change ((diveSpine vars dirs s.val).child1 (shahYIdx s) 0).lpVal I 𝒞₁ < _
    rw [BBNode.lpVal_eq_bot_iff.mpr (hChild1Empty s.val s.isLt.le s)]; exact EReal.bot_lt_coe _

private def shahEvenNode (m : ℕ) : (t : ℕ) → (Fin t → Bool) → BBNode (2 * m)
  | 0, _ => BBNode.root
  | t + 1, f =>
      let prev := shahEvenNode m t (f ∘ Fin.castSucc)
      if ht : t < m then
        (prev.child (shahXIdx ⟨t, ht⟩) (f (Fin.last t)) 0).child0 (shahYIdx ⟨t, ht⟩) 0
      else prev

private lemma depth_shahEvenNode {m t : ℕ} (ht : t ≤ m) (f : Fin t → Bool) :
    (shahEvenNode m t f).depth = 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < m := Nat.lt_of_succ_le ht
    simp only [shahEvenNode, hlt, ↓reduceDIte, BBNode.depth_child0, BBNode.depth_child,
      ih hlt.le]; omega

private lemma shahEvenNode_injective {m t : ℕ} (ht : t ≤ m) :
    Function.Injective (shahEvenNode m t) := by
  induction t with
  | zero => intro f₁ f₂ _; exact Subsingleton.elim f₁ f₂
  | succ t ih =>
    have hlt : t < m := Nat.lt_of_succ_le ht
    intro f₁ f₂ hEq; simp only [shahEvenNode, hlt, ↓reduceDIte] at hEq
    obtain ⟨hprev, _, hb, _⟩ := BBNode.child_inj.mp (BBNode.child_inj.mp hEq).1
    have hinit := ih hlt.le hprev; ext s; exact Fin.lastCases hb (fun r ↦ congr_fun hinit r) s

private def shahFree2 : Set (ℝ × ℝ) := {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14}

private def shahMid2 (b : Bool) : Set (ℝ × ℝ) :=
  if b then {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ 1 ≤ p.1}
  else {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ p.1 ≤ 0}

private def shahFix2 (b : Bool) : Set (ℝ × ℝ) :=
  if b then {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ 1 ≤ p.1 ∧ p.2 ≤ 0}
  else {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ p.1 ≤ 0 ∧ p.2 ≤ 0}

private lemma mem_region_child_step {m : ℕ} {N : BBNode (2 * m)} {B : Fin m → Set (ℝ × ℝ)}
    (hReg : ∀ z : Fin (2 * m) → ℝ, z ∈ N.region (shahCutMILP m) (shahCutSet2 m) ↔
      ∀ i : Fin m, shahBlock z i ∈ B i)
    (r : Fin m) (v : Fin (2 * m)) (dir : Bool) (Pstep : ℝ × ℝ → Prop)
    (hStep : ∀ z : Fin (2 * m) → ℝ,
      (if dir then (1 : ℝ) ≤ z v else z v ≤ 0) ↔ Pstep (shahBlock z r)) :
    ∀ z : Fin (2 * m) → ℝ, z ∈ (N.child v dir 0).region (shahCutMILP m) (shahCutSet2 m) ↔
      ∀ i : Fin m, shahBlock z i ∈ (if i = r then {p ∈ B r | Pstep p} else B i) := by
  intro z
  have hChild : z ∈ (N.child v dir 0).region (shahCutMILP m) (shahCutSet2 m) ↔
      z ∈ N.region (shahCutMILP m) (shahCutSet2 m) ∧ (if dir then (1 : ℝ) ≤ z v else z v ≤ 0) := by
    cases dir
    · change z ∈ (N.child0 v 0).region (shahCutMILP m) (shahCutSet2 m) ↔ _
      rw [BBNode.region_child0, Set.mem_sep_iff, Int.cast_zero]; simp
    · change z ∈ (N.child1 v 0).region (shahCutMILP m) (shahCutSet2 m) ↔ _
      rw [BBNode.region_child1, Set.mem_sep_iff, Int.cast_zero, zero_add]; simp
  rw [hChild, hReg, hStep]
  refine ⟨fun ⟨hz, hr⟩ i ↦ ?_, fun hz ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · split_ifs with hi
    · subst hi; exact ⟨hz _, hr⟩
    · exact hz i
  · have hzi := hz i; by_cases hi : i = r
    · subst hi; simp only [↓reduceIte, Set.mem_sep_iff] at hzi; exact hzi.1
    · simpa [hi] using hzi
  · have hzr := hz r; simp only [↓reduceIte, Set.mem_sep_iff] at hzr; exact hzr.2

private lemma region_shahEvenNode {m t : ℕ} (ht : t ≤ m) (f : Fin t → Bool) :
    ∀ z : Fin (2 * m) → ℝ, z ∈ (shahEvenNode m t f).region (shahCutMILP m) (shahCutSet2 m) ↔
      ∀ i : Fin m, shahBlock z i ∈
        (if hi : i.val < t then shahFix2 (f ⟨i.val, hi⟩) else shahFree2) := by
  induction t with
  | zero => intro z; rw [shahEvenNode, BBNode.region_root, mem_cutRegion_shahCutSet2_iff]; rfl
  | succ t ih =>
    have hlt : t < m := Nat.lt_of_succ_le ht
    intro z; simp only [shahEvenNode, hlt, ↓reduceDIte]
    have h1 := mem_region_child_step (ih hlt.le (f ∘ Fin.castSucc)) ⟨t, hlt⟩ (shahXIdx ⟨t, hlt⟩)
      (f (Fin.last t)) (fun p ↦ if f (Fin.last t) then 1 ≤ p.1 else p.1 ≤ 0) (fun _ ↦ Iff.rfl)
    have h2 := mem_region_child_step h1 ⟨t, hlt⟩ (shahYIdx ⟨t, hlt⟩) false (fun p ↦ p.2 ≤ 0)
      (fun _ ↦ Iff.rfl) z
    rw [show ((shahEvenNode m t (f ∘ Fin.castSucc)).child (shahXIdx ⟨t, hlt⟩)
        (f (Fin.last t)) 0).child0 (shahYIdx ⟨t, hlt⟩) 0 =
      ((shahEvenNode m t (f ∘ Fin.castSucc)).child (shahXIdx ⟨t, hlt⟩)
        (f (Fin.last t)) 0).child (shahYIdx ⟨t, hlt⟩) false 0 from rfl, h2]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i.val < t + 1
    · rw [dite_eq_left hi]; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | heq
      · have hne : i ≠ ⟨t, hlt⟩ := fun h ↦ by have hv := congr_arg Fin.val h; simp at hv; omega
        simp [hne, hlt', Function.comp_apply, Fin.castSucc_mk]
      · obtain rfl : i = ⟨t, hlt⟩ := Fin.ext heq
        rw [show (⟨t, hi⟩ : Fin (t + 1)) = Fin.last t from Fin.ext rfl]
        cases f (Fin.last t) <;> { simp [shahFix2, shahFree2]; tauto }
    · have hne : i ≠ ⟨t, hlt⟩ := fun h ↦ by have hv := congr_arg Fin.val h; simp at hv; omega
      have hnot : ¬ i.val < t := by omega
      simp [hi, hne, hnot]

private lemma sum_ge_tail_const {m t : ℕ} (ht : t ≤ m) (c : ℝ) (v : Fin m → ℝ)
    (h0 : ∀ i : Fin m, i.val < t → 0 ≤ v i) (hge : ∀ i : Fin m, ¬ i.val < t → c ≤ v i) :
    ((m - t : ℕ) : ℝ) * c ≤ ∑ i : Fin m, v i := by
  have hle : ∑ i : Fin m, (if i.val < t then (0 : ℝ) else c) ≤ ∑ i : Fin m, v i :=
    Finset.sum_le_sum fun i _ ↦ by split_ifs with hi; exacts [h0 i hi, hge i hi]
  let emb : Fin t ↪ Fin m := ⟨fun r ↦ ⟨r.val, by omega⟩, fun a b h ↦
    Fin.ext (by simpa using congr_arg Fin.val h)⟩
  have hflt : (Finset.univ.filter fun i : Fin m ↦ i.val < t) = Finset.univ.map emb := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨r, hr⟩ ↦ by subst hr; exact r.isLt⟩
  have hcard : (Finset.univ.filter fun i : Fin m ↦ ¬ i.val < t).card = m - t := by
    have htot := Finset.card_filter_add_card_filter_not (fun i : Fin m ↦ i.val < t)
      (s := Finset.univ)
    rw [hflt, Finset.card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin] at htot; omega
  have hsum : (∑ i : Fin m, if i.val < t then (0 : ℝ) else c) = ((m - t : ℕ) : ℝ) * c := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.val < t)]
    have h1 : ∑ x ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < t),
        (if x.val < t then (0 : ℝ) else c) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    have h2 : ∑ x ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.val < t),
        (if x.val < t then (0 : ℝ) else c) = ((m - t : ℕ) : ℝ) * c := by
      rw [Finset.sum_congr rfl (fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2),
        Finset.sum_const, hcard, nsmul_eq_mul]
    rw [h1, h2, zero_add]
  linarith

private lemma sb_prod_ineq {η : ℝ} (hη : 0 < η) :
    max (3 / 4) η * max (23 / 20) η ≤ max (21 / 4) η * max (1 / 4) η := by
  by_cases h1 : η ≤ 3 / 4
  · rw [max_eq_left h1, max_eq_left (by linarith : η ≤ 23 / 20),
      max_eq_left (by linarith : η ≤ 21 / 4)]
    nlinarith [le_max_left (1 / 4) η]
  · push Not at h1; by_cases h2 : η ≤ 21 / 4
    · rw [max_eq_right h1.le, max_eq_left h2, max_eq_right (by linarith : (1 / 4 : ℝ) ≤ η)]
      nlinarith [max_le (by norm_num : (23 / 20 : ℝ) ≤ 21 / 4) h2]
    · push Not at h2; rw [max_eq_right h1.le, max_eq_right (by linarith : (23 / 20 : ℝ) ≤ η),
        max_eq_right h2.le, max_eq_right (by linarith : (1 / 4 : ℝ) ≤ η)]

private noncomputable def shahEvenPt {m t : ℕ} (f : Fin t → Bool) (i : Fin m) : ℝ × ℝ :=
  if hi : i.val < t then (if f ⟨i.val, hi⟩ then (1, 0) else (0, 0)) else (1 / 2, 3 / 4)

private noncomputable def shahEvenVal {m t : ℕ} (f : Fin t → Bool) (i : Fin m) : ℝ :=
  if hi : i.val < t then (if f ⟨i.val, hi⟩ then 6 else 0) else 27 / 4

private lemma shahEven_opt {m t : ℕ} (f : Fin t → Bool) (i : Fin m) :
    let BE := if hi : i.val < t then shahFix2 (f ⟨i.val, hi⟩) else shahFree2
    shahEvenPt f i ∈ BE ∧ shahBlockObj (shahEvenPt f i) = shahEvenVal f i ∧
      ∀ p ∈ BE, p ≠ shahEvenPt f i → shahBlockObj p < shahEvenVal f i := by
  dsimp only [shahEvenPt, shahEvenVal]; by_cases hi : i.val < t
  · rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi]; cases f ⟨i.val, hi⟩
    · simpa [shahFix2] using shahBlock_cut2_x0_y0_opt
    · simpa [shahFix2] using shahBlock_cut2_x1_y0_opt
  · rw [dite_eq_right hi, dite_eq_right hi, dite_eq_right hi]
    simpa [shahFree2] using shahBlock_cut2_opt

private lemma shahOddChild_step {m t : ℕ} {ηSB : ℝ} (hη : 0 < ηSB) (ht9 : 9 * (t + 1) ≤ m)
    (hlt : t < m) (f : Fin t → Bool) (b : Bool)
    (hcb_tree : (shahEvenNode m t f).child (shahXIdx ⟨t, hlt⟩) b 0 ∈
      bbTreeNodes (policySB ηSB (shahCutMILP m) (shahCutSet2 m))
        (shahCutMILP m) (shahCutSet2 m)) :
    (shahEvenNode m t f).child (shahXIdx ⟨t, hlt⟩) b 0 ∈
        bbInternalNodes (policySB ηSB (shahCutMILP m) (shahCutSet2 m))
          (shahCutMILP m) (shahCutSet2 m) ∧
      shahEvenNode m (t + 1) (Fin.snoc f b) ∈
        bbTreeNodes (policySB ηSB (shahCutMILP m) (shahCutSet2 m))
          (shahCutMILP m) (shahCutSet2 m) := by
  set I := shahCutMILP m; set 𝒞₂ := shahCutSet2 m; set π := policySB ηSB I 𝒞₂
  have hBdd := (isBinaryMILP_shahCutMILP m).isBounded_cutRegion 𝒞₂; have hVal := valid_shahCutSet2 m
  let tFin : Fin m := ⟨t, hlt⟩; let E := shahEvenNode m t f; let cb := E.child (shahXIdx tFin) b 0
  let Bcb : Fin m → Set (ℝ × ℝ) := fun i ↦
    if i = tFin then shahMid2 b
    else if hi : i.val < t then shahFix2 (f ⟨i.val, hi⟩) else shahFree2
  let pcb : Fin m → ℝ × ℝ := fun i ↦
    if i = tFin then (if b then (1, 1 / 10) else (0, 3 / 10)) else shahEvenPt f i
  let vcb : Fin m → ℝ := fun i ↦
    if i = tFin then (if b then 13 / 2 else 3 / 2) else shahEvenVal f i
  have hcb_reg : ∀ z : Fin (2 * m) → ℝ,
      z ∈ cb.region I 𝒞₂ ↔ ∀ i : Fin m, shahBlock z i ∈ Bcb i := fun z ↦ by
    rw [mem_region_child_step (region_shahEvenNode hlt.le f) tFin (shahXIdx tFin) b
      (fun p ↦ if b then 1 ≤ p.1 else p.1 ≤ 0) (fun _ ↦ Iff.rfl) z]
    refine forall_congr' fun i ↦ ?_; by_cases hi : i = tFin
    · subst hi; cases b <;> { simp [Bcb, shahMid2, shahFree2, tFin]; tauto }
    · simp [Bcb, hi]
  have hcb_opt : ∀ i : Fin m, pcb i ∈ Bcb i ∧ shahBlockObj (pcb i) = vcb i ∧
      ∀ p ∈ Bcb i, p ≠ pcb i → shahBlockObj p < vcb i := fun i ↦ by
    dsimp only [Bcb, pcb, vcb]; by_cases hi : i = tFin
    · subst hi; simp only [↓reduceIte]; cases b
      · simpa [shahMid2] using shahBlock_cut2_x0_opt
      · simpa [shahMid2] using shahBlock_cut2_x1_opt
    · simp only [hi, ↓reduceIte]; exact shahEven_opt f i
  have hcbLP := shah_node_lp_unique hcb_reg hcb_opt
  have hcb_ne : (cb.region I 𝒞₂).Nonempty := ⟨shahVec pcb, by
    have hm : shahVec pcb ∈ cb.lpOptSet I 𝒞₂ := by rw [hcbLP.1]; exact Set.mem_singleton _
    exact hm.1⟩
  have hyCand : shahYIdx tFin ∈ cb.candidateVars I 𝒞₂ := by
    rw [BBNode.mem_candidateVars_iff_of_unique hcbLP.1]
    refine ⟨mem_intVarSet_shahCutMILP _, ?_⟩
    simp only [shahVec_shahYIdx, pcb, ↓reduceIte]
    cases b <;> exact not_isIntVal_shah_frac (by norm_num) (by norm_num)
  have hcb_gt : ((I.mipOptVal : ℝ) : EReal) < cb.lpVal I 𝒞₂ := by
    rw [hcbLP.2, mipOptVal_shahCutMILP, EReal.coe_lt_coe_iff]
    have h1 := Finset.add_sum_erase Finset.univ vcb (Finset.mem_univ tFin)
    let vTail : Fin m → ℝ := fun i ↦ if i.val < t + 1 then 0 else 27 / 4
    have hTail := sum_ge_tail_const (by omega : t + 1 ≤ m) (27 / 4) vTail
      (fun i hi ↦ by dsimp only [vTail]; rw [ite_eq_left hi])
      (fun i hi ↦ by dsimp only [vTail]; rw [ite_eq_right hi])
    have hvt0 : vTail tFin = 0 := by dsimp only [vTail]; exact ite_eq_left (Nat.lt_succ_self t)
    have h2 := Finset.add_sum_erase Finset.univ vTail (Finset.mem_univ tFin)
    have herase_ge : ∑ i ∈ Finset.univ.erase tFin, vTail i ≤
        ∑ i ∈ Finset.univ.erase tFin, vcb i := Finset.sum_le_sum fun i hi ↦ by
      have hne : i ≠ tFin := Finset.ne_of_mem_erase hi
      simp only [vcb, hne, ↓reduceIte, vTail]
      by_cases hlt' : i.val < t + 1
      · have hval_ne : i.val ≠ t := fun heq ↦ hne (Fin.ext heq)
        have hlt'' : i.val < t := by omega
        simp only [hlt', ↓reduceIte, shahEvenVal, hlt'', ↓reduceDIte]; split_ifs <;> norm_num
      · have hnot : ¬ i.val < t := by omega
        simp [hlt', shahEvenVal, hnot]
    have hvcb_t : (3 / 2 : ℝ) ≤ vcb tFin := by simp only [vcb, ↓reduceIte]; cases b <;> norm_num
    have hsub : ((m - (t + 1) : ℕ) : ℝ) = (m : ℝ) - ((t : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hm9 : 9 * ((t : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast ht9
    linarith
  have hcb_pol : π cb = some (shahYIdx tFin) := by
    refine scoreBasedPolicy_eq_some_of_strict_max (scoreSB ηSB I 𝒞₂)
      isValidTieBreaker_minIndexTieBreaker hyCand fun j hj hne ↦ ?_
    have htopY : scoreSB ηSB I 𝒞₂ cb (shahYIdx tFin) = ⊤ := by
      rw [scoreSB_eq_top_iff hη hBdd hcb_ne, shah_splitBound_zero]; right
      rw [Set.eq_empty_iff_forall_notMem]; intro z hz
      rw [BBNode.region_child1, Set.mem_sep_iff, hcb_reg, Int.cast_zero, zero_add] at hz
      have hzt := hz.1 tFin; simp only [Bcb, ↓reduceIte] at hzt; cases b
      · have hm : shahBlock z tFin ∈
            {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ p.1 ≤ 0 ∧ 1 ≤ p.2} :=
          ⟨hzt.1, hzt.2.1, hzt.2.2, hz.2⟩
        rw [shahBlock_cut2_x0_y1_empty] at hm; exact hm
      · have hm : shahBlock z tFin ∈
            {p ∈ shahBlockPoly | 13 * p.1 + 10 * p.2 ≤ 14 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2} :=
          ⟨hzt.1, hzt.2.1, hzt.2.2, hz.2⟩
        rw [shahBlock_cut2_x1_y1_empty] at hm; exact hm
    rw [htopY, lt_top_iff_ne_top]; rw [BBNode.mem_candidateVars_iff_of_unique hcbLP.1] at hj
    rw [ne_eq, scoreSB_eq_top_iff hη hBdd hcb_ne, shah_splitBound_zero]; push Not
    have hexFree : ∃ i : Fin m, i ≠ tFin ∧ ¬ i.val < t ∧ (j = shahXIdx i ∨ j = shahYIdx i) := by
      rcases shah_var_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · by_cases hi_eq : i = tFin
        · subst hi_eq; exfalso; apply hj.2; simp only [shahVec_shahXIdx, pcb, ↓reduceIte]
          cases b <;> simp
        · by_cases hi_lt : i.val < t
          · exfalso; apply hj.2; simp only [shahVec_shahXIdx, pcb, hi_eq, ↓reduceIte,
              shahEvenPt, hi_lt, ↓reduceDIte]; cases f ⟨i.val, hi_lt⟩ <;> simp
          · exact ⟨i, hi_eq, hi_lt, Or.inl rfl⟩
      · by_cases hi_eq : i = tFin
        · exact False.elim (hne (congr_arg shahYIdx hi_eq))
        · by_cases hi_lt : i.val < t
          · exfalso; apply hj.2; simp only [shahVec_shahYIdx, pcb, hi_eq, ↓reduceIte,
              shahEvenPt, hi_lt, ↓reduceDIte]; cases f ⟨i.val, hi_lt⟩ <;> simp
          · exact ⟨i, hi_eq, hi_lt, Or.inr rfl⟩
    obtain ⟨i, hi_ne, hi_nlt, hj_cases⟩ := hexFree
    have hUpd : ∀ p₀ ∈ shahFree2,
        shahVec (fun r ↦ if r = i then p₀ else pcb r) ∈ cb.region I 𝒞₂ := fun p₀ hp₀ ↦ by
      rw [hcb_reg]; intro r; rw [shahBlock_shahVec]; by_cases hri : r = i
      · subst hri; simpa [Bcb, hi_ne, hi_nlt] using hp₀
      · simpa [hri] using (hcb_opt r).1
    refine ⟨⟨shahVec (fun r ↦ if r = i then (0, 0) else pcb r), ?_⟩, ?_⟩
    · rw [BBNode.region_child0, Set.mem_sep_iff, Int.cast_zero]
      exact ⟨hUpd (0, 0) (by norm_num [shahFree2, shahBlockPoly]),
        by rcases hj_cases with rfl | rfl <;> simp⟩
    · rcases hj_cases with rfl | rfl
      · exact ⟨shahVec (fun r ↦ if r = i then (1, 0) else pcb r), by
          rw [BBNode.region_child1, Set.mem_sep_iff, Int.cast_zero, zero_add]
          exact ⟨hUpd (1, 0) (by norm_num [shahFree2, shahBlockPoly]), by simp⟩⟩
      · exact ⟨shahVec (fun r ↦ if r = i then (1 / 10, 1) else pcb r), by
          rw [BBNode.region_child1, Set.mem_sep_iff, Int.cast_zero, zero_add]
          exact ⟨hUpd (1 / 10, 1) (by norm_num [shahFree2, shahBlockPoly]), by simp⟩⟩
  obtain ⟨hcb_int, hcb_ch⟩ := mem_bbInternalNodes_and_children_of_gt_mipOptVal hBdd hVal hcb_tree
    hcb_ne (not_hasIntegralLPOpt_of_cand hcbLP.1 hyCand) hcb_gt
  obtain ⟨hcY0, _⟩ := hcb_ch (shahYIdx tFin) hyCand hcb_pol
  rw [shah_splitBound_zero] at hcY0
  have hSnocEq : shahEvenNode m (t + 1) (Fin.snoc f b) = cb.child0 (shahYIdx tFin) 0 := by
    have hcast : ((Fin.snoc f b) ∘ Fin.castSucc) = f := by ext r; simp
    have hlast : @Fin.snoc _ (fun _ ↦ Bool) f b (Fin.last t) = b := by simp
    simp only [shahEvenNode, hlt, ↓reduceDIte, hcast, hlast, cb, E, tFin]
  exact ⟨hcb_int, hSnocEq ▸ hcY0⟩

private lemma shahEvenNode_step {m t : ℕ} {ηSB : ℝ} (hη : 0 < ηSB) (ht9 : 9 * (t + 1) ≤ m)
    (f : Fin t → Bool) (hEmem : shahEvenNode m t f ∈
      bbTreeNodes (policySB ηSB (shahCutMILP m) (shahCutSet2 m))
        (shahCutMILP m) (shahCutSet2 m)) :
    have hlt : t < m := by omega
    shahEvenNode m t f ∈
        bbInternalNodes (policySB ηSB (shahCutMILP m) (shahCutSet2 m))
          (shahCutMILP m) (shahCutSet2 m) ∧
      (∀ b : Bool, (shahEvenNode m t f).child (shahXIdx ⟨t, hlt⟩) b 0 ∈
        bbInternalNodes (policySB ηSB (shahCutMILP m) (shahCutSet2 m))
          (shahCutMILP m) (shahCutSet2 m)) ∧
      (∀ b : Bool, shahEvenNode m (t + 1) (Fin.snoc f b) ∈
        bbTreeNodes (policySB ηSB (shahCutMILP m) (shahCutSet2 m))
          (shahCutMILP m) (shahCutSet2 m)) := by
  have hlt : t < m := by omega
  set I := shahCutMILP m; set 𝒞₂ := shahCutSet2 m; set π := policySB ηSB I 𝒞₂
  have hBdd := (isBinaryMILP_shahCutMILP m).isBounded_cutRegion 𝒞₂; have hVal := valid_shahCutSet2 m
  let tFin : Fin m := ⟨t, hlt⟩; let E := shahEvenNode m t f
  have hELP := shah_node_lp_unique (region_shahEvenNode hlt.le f) (shahEven_opt f)
  have hE_ne : (E.region I 𝒞₂).Nonempty := ⟨shahVec (shahEvenPt f), by
    have hm : shahVec (shahEvenPt f) ∈ E.lpOptSet I 𝒞₂ := by rw [hELP.1]; exact Set.mem_singleton _
    exact hm.1⟩
  have htCand : shahXIdx tFin ∈ E.candidateVars I 𝒞₂ := by
    rw [BBNode.mem_candidateVars_iff_of_unique hELP.1]
    refine ⟨mem_intVarSet_shahCutMILP _, ?_⟩
    simp only [shahVec_shahXIdx, shahEvenPt, tFin, Nat.lt_irrefl, ↓reduceDIte]
    exact not_isIntVal_shah_frac (by norm_num) (by norm_num)
  have hE_gt : ((I.mipOptVal : ℝ) : EReal) < E.lpVal I 𝒞₂ := by
    rw [hELP.2, mipOptVal_shahCutMILP, EReal.coe_lt_coe_iff]
    have hge := sum_ge_tail_const hlt.le (27 / 4) (shahEvenVal f)
      (fun i hi ↦ by simp only [shahEvenVal, hi, ↓reduceDIte]; split_ifs <;> norm_num)
      (fun i hi ↦ by simp [shahEvenVal, hi])
    have hsub : ((m - t : ℕ) : ℝ) = (m : ℝ) - (t : ℝ) := Nat.cast_sub hlt.le
    have hm9 : 9 * ((t : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast ht9
    linarith
  have hProbeVal : ∀ (i : Fin m), ¬ i.val < t → ∀ (v : Fin (2 * m)) (dir : Bool)
      (Pstep : ℝ × ℝ → Prop) (p₀ : ℝ × ℝ) (v₀ : ℝ),
      (∀ z : Fin (2 * m) → ℝ,
        (if dir then (1 : ℝ) ≤ z v else z v ≤ 0) ↔ Pstep (shahBlock z i)) →
      (p₀ ∈ {p ∈ shahFree2 | Pstep p} ∧ shahBlockObj p₀ = v₀ ∧
        ∀ p ∈ {p ∈ shahFree2 | Pstep p}, p ≠ p₀ → shahBlockObj p < v₀) →
      (E.child v dir 0).lpVal I 𝒞₂ =
        (((∑ j : Fin m, shahEvenVal f j) - (27 / 4 - v₀) : ℝ) : EReal) := by
    intro i hi v dir Pstep p₀ v₀ hStep hOpt₀
    have hLP_c := (shah_node_lp_unique
      (mem_region_child_step (region_shahEvenNode hlt.le f) i v dir Pstep hStep)
      (pStar := fun j ↦ if j = i then p₀ else shahEvenPt f j)
      (v := fun j ↦ if j = i then v₀ else shahEvenVal f j) fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa [hi] using hOpt₀
        · simpa [hji] using shahEven_opt f j).2
    rw [hLP_c]; congr 1
    have h1 := Finset.add_sum_erase Finset.univ (shahEvenVal f) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ if j = i then v₀ else shahEvenVal f j)
      (Finset.mem_univ i)
    have heq : ∑ j ∈ Finset.univ.erase i, (if j = i then v₀ else shahEvenVal f j) =
        ∑ j ∈ Finset.univ.erase i, shahEvenVal f j :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
    have hvEi : shahEvenVal f i = 27 / 4 := dite_eq_right hi
    simp only [↓reduceIte] at h2; linarith
  have hScore : ∀ (i : Fin m), ¬ i.val < t →
      scoreSB ηSB I 𝒞₂ E (shahXIdx i) = ((max (21 / 4) ηSB * max (1 / 4) ηSB : ℝ) : EReal) ∧
      scoreSB ηSB I 𝒞₂ E (shahYIdx i) = ((max (3 / 4) ηSB * max (23 / 20) ηSB : ℝ) : EReal) := by
    intro i hi
    have hx0 : E.childLPVal0 I 𝒞₂ (shahXIdx i) =
        (((∑ j : Fin m, shahEvenVal f j) - 21 / 4 : ℝ) : EReal) := by
      change (E.child0 (shahXIdx i) (E.splitBound I 𝒞₂ (shahXIdx i))).lpVal I 𝒞₂ = _
      rw [shah_splitBound_zero]
      exact (hProbeVal i hi (shahXIdx i) false (fun p ↦ p.1 ≤ 0) (0, 3 / 10) (3 / 2)
        (fun _ ↦ Iff.rfl) (by simpa [shahFree2, and_assoc] using shahBlock_cut2_x0_opt)).trans
        (by congr 1; ring)
    have hx1 : E.childLPVal1 I 𝒞₂ (shahXIdx i) =
        (((∑ j : Fin m, shahEvenVal f j) - 1 / 4 : ℝ) : EReal) := by
      change (E.child1 (shahXIdx i) (E.splitBound I 𝒞₂ (shahXIdx i))).lpVal I 𝒞₂ = _
      rw [shah_splitBound_zero]
      exact (hProbeVal i hi (shahXIdx i) true (fun p ↦ 1 ≤ p.1) (1, 1 / 10) (13 / 2)
        (fun _ ↦ Iff.rfl) (by simpa [shahFree2, and_assoc] using shahBlock_cut2_x1_opt)).trans
        (by congr 1; ring)
    have hy0 : E.childLPVal0 I 𝒞₂ (shahYIdx i) =
        (((∑ j : Fin m, shahEvenVal f j) - 3 / 4 : ℝ) : EReal) := by
      change (E.child0 (shahYIdx i) (E.splitBound I 𝒞₂ (shahYIdx i))).lpVal I 𝒞₂ = _
      rw [shah_splitBound_zero]
      exact (hProbeVal i hi (shahYIdx i) false (fun p ↦ p.2 ≤ 0) (1, 0) 6
        (fun _ ↦ Iff.rfl) (by simpa [shahFree2, and_assoc] using shahBlock_cut2_y0_opt)).trans
        (by congr 1; ring)
    have hy1 : E.childLPVal1 I 𝒞₂ (shahYIdx i) =
        (((∑ j : Fin m, shahEvenVal f j) - 23 / 20 : ℝ) : EReal) := by
      change (E.child1 (shahYIdx i) (E.splitBound I 𝒞₂ (shahYIdx i))).lpVal I 𝒞₂ = _
      rw [shah_splitBound_zero]
      exact (hProbeVal i hi (shahYIdx i) true (fun p ↦ 1 ≤ p.2) (1 / 10, 1) (28 / 5)
        (fun _ ↦ Iff.rfl) (by simpa [shahFree2, and_assoc] using shahBlock_cut2_y1_opt)).trans
        (by congr 1; ring)
    exact ⟨by rw [scoreSB_eq_coe ηSB hELP.2 hx0 hx1, sub_sub_cancel, sub_sub_cancel],
      by rw [scoreSB_eq_coe ηSB hELP.2 hy0 hy1, sub_sub_cancel, sub_sub_cancel]⟩
  have hE_pol : π E = some (shahXIdx tFin) := by
    refine policySB_eq_some_of_min_cand htCand (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · rw [BBNode.mem_candidateVars_iff_of_unique hELP.1] at hj
      rw [(hScore tFin (Nat.lt_irrefl t)).1]
      rcases shah_var_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · by_cases hi : i.val < t
        · exfalso; apply hj.2; simp only [shahVec_shahXIdx, shahEvenPt, hi, ↓reduceDIte]
          cases f ⟨i.val, hi⟩ <;> simp
        · rw [(hScore i hi).1]
      · by_cases hi : i.val < t
        · exfalso; apply hj.2; simp only [shahVec_shahYIdx, shahEvenPt, hi, ↓reduceDIte]
          cases f ⟨i.val, hi⟩ <;> simp
        · rw [(hScore i hi).2, EReal.coe_le_coe_iff]; exact sb_prod_ineq hη
    · rw [BBNode.mem_candidateVars_iff_of_unique hELP.1] at hj
      rcases shah_var_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · by_cases hi : i.val < t
        · exfalso; apply hj.2; simp only [shahVec_shahXIdx, shahEvenPt, hi, ↓reduceDIte]
          cases f ⟨i.val, hi⟩ <;> simp
        · change t ≤ i.val; omega
      · change t ≤ m + i.val; omega
  obtain ⟨hE_int, hE_ch⟩ := mem_bbInternalNodes_and_children_of_gt_mipOptVal hBdd hVal hEmem
    hE_ne (not_hasIntegralLPOpt_of_cand hELP.1 htCand) hE_gt
  obtain ⟨hc0_tree, hc1_tree⟩ := hE_ch (shahXIdx tFin) htCand hE_pol
  rw [shah_splitBound_zero] at hc0_tree hc1_tree
  have hOdd : ∀ b : Bool, E.child (shahXIdx tFin) b 0 ∈ bbInternalNodes π I 𝒞₂ ∧
      shahEvenNode m (t + 1) (Fin.snoc f b) ∈ bbTreeNodes π I 𝒞₂ := fun b ↦
    shahOddChild_step hη ht9 hlt f b (by cases b; exacts [hc0_tree, hc1_tree])
  exact ⟨hE_int, fun b ↦ (hOdd b).1, fun b ↦ (hOdd b).2⟩

/-- Adding root cut set `shahCutSet2 m` forces the strong branching tree to have size at least
$1 + 6(2^{\lfloor m/9 \rfloor} - 1)$ for every $\eta_{\mathrm{SB}} > 0$. -/
theorem bbTreeSize_policySB_shahCutSet2_ge {m : ℕ} {ηSB : ℝ} (hη : 0 < ηSB) :
    1 + 6 * (2 ^ (m / 9) - 1) ≤
      bbTreeSize (policySB ηSB (shahCutMILP m) (shahCutSet2 m))
        (shahCutMILP m) (shahCutSet2 m) := by
  set I := shahCutMILP m; set 𝒞₂ := shahCutSet2 m; set π := policySB ηSB I 𝒞₂; let k := m / 9
  have hEvenMem : ∀ t ≤ k, ∀ f : Fin t → Bool, shahEvenNode m t f ∈ bbTreeNodes π I 𝒞₂ := by
    intro t htk; induction t with
    | zero => intro _; exact root_mem_bbTreeNodes π I 𝒞₂
    | succ t ih =>
      intro g; rw [(Fin.snoc_init_self g).symm]
      exact (shahEvenNode_step hη (by omega) (g ∘ Fin.castSucc) (ih (by omega) _)).2.2
        (g (Fin.last t))
  let lvlMap : (t : ℕ) → Fin 3 × (Fin t → Bool) → BBNode (2 * m) := fun t ⟨s, f⟩ ↦
    if ht : t < m then match s with
      | 0 => shahEvenNode m t f
      | 1 => (shahEvenNode m t f).child (shahXIdx ⟨t, ht⟩) false 0
      | 2 => (shahEvenNode m t f).child (shahXIdx ⟨t, ht⟩) true 0
    else BBNode.root
  let lvlSet : ℕ → Finset (BBNode (2 * m)) := fun t ↦ Finset.univ.image (lvlMap t)
  have hlvl_sub : ∀ t ∈ Finset.range k, lvlSet t ⊆ bbInternalNodes π I 𝒞₂ := by
    intro t ht N hN; have htk := Finset.mem_range.mp ht; have hlt : t < m := by omega
    obtain ⟨⟨s, f⟩, _, rfl⟩ := Finset.mem_image.mp hN
    have hS := shahEvenNode_step hη (by omega) f (hEvenMem t htk.le f)
    fin_cases s <;> dsimp only [lvlMap] <;> rw [dite_eq_left hlt]
    exacts [hS.1, hS.2.1 false, hS.2.1 true]
  have hlvl_depth_div : ∀ t ∈ Finset.range k, ∀ N ∈ lvlSet t, N.depth / 2 = t := by
    intro t ht N hN; have htk := Finset.mem_range.mp ht; have hlt : t < m := by omega
    obtain ⟨⟨s, f⟩, _, rfl⟩ := Finset.mem_image.mp hN; have hd := depth_shahEvenNode hlt.le f
    fin_cases s <;> dsimp only [lvlMap] <;> rw [dite_eq_left hlt] <;>
      simp only [BBNode.depth_child, hd] <;> omega
  have hlvl_disj : (Finset.range k : Set ℕ).PairwiseDisjoint lvlSet := by
    intro t₁ ht₁ t₂ ht₂ hne; change Disjoint (lvlSet t₁) (lvlSet t₂); rw [Finset.disjoint_left]
    exact fun N h1 h2 ↦ hne ((hlvl_depth_div t₁ ht₁ N h1).symm.trans (hlvl_depth_div t₂ ht₂ N h2))
  have hlvl_card : ∀ t ∈ Finset.range k, (lvlSet t).card = 3 * 2 ^ t := by
    intro t ht; have htk := Finset.mem_range.mp ht; have hlt : t < m := by omega
    have hinj : Function.Injective (lvlMap t) := by
      rintro ⟨s₁, f₁⟩ ⟨s₂, f₂⟩ hEq
      have hd1 := depth_shahEvenNode hlt.le f₁; have hd2 := depth_shahEvenNode hlt.le f₂
      dsimp only [lvlMap] at hEq; rw [dite_eq_left hlt, dite_eq_left hlt] at hEq
      fin_cases s₁ <;> fin_cases s₂ <;> dsimp only at hEq
      · exact Prod.ext rfl (shahEvenNode_injective hlt.le hEq)
      · have hd := congr_arg BBNode.depth hEq; rw [BBNode.depth_child, hd1, hd2] at hd; omega
      · have hd := congr_arg BBNode.depth hEq; rw [BBNode.depth_child, hd1, hd2] at hd; omega
      · have hd := congr_arg BBNode.depth hEq; rw [BBNode.depth_child, hd1, hd2] at hd; omega
      · exact Prod.ext rfl (shahEvenNode_injective hlt.le (BBNode.child_inj.mp hEq).1)
      · exact False.elim (Bool.false_ne_true (BBNode.child_inj.mp hEq).2.2.1)
      · have hd := congr_arg BBNode.depth hEq; rw [BBNode.depth_child, hd1, hd2] at hd; omega
      · exact False.elim (Bool.false_ne_true (BBNode.child_inj.mp hEq).2.2.1.symm)
      · exact Prod.ext rfl (shahEvenNode_injective hlt.le (BBNode.child_inj.mp hEq).1)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hCardGe : ∑ t ∈ Finset.range k, 3 * 2 ^ t ≤ (bbInternalNodes π I 𝒞₂).card :=
    (Finset.sum_congr rfl fun t ht ↦ (hlvl_card t ht).symm).trans_le
      ((Finset.card_biUnion hlvl_disj).symm.le.trans
        (Finset.card_le_card (Finset.biUnion_subset.mpr hlvl_sub)))
  have hGeom : ∀ r : ℕ, ∑ t ∈ Finset.range r, 3 * 2 ^ t = 3 * (2 ^ r - 1) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow; have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega
  rw [hGeom k] at hCardGe
  rw [card_bbTreeNodes_eq_two_mul_card_bbInternalNodes_add_one π
    ((isBinaryMILP_shahCutMILP m).isBounded_cutRegion 𝒞₂) (valid_shahCutSet2 m)]
  have hPow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; dsimp only [k, I] at hCardGe hPow1 ⊢; omega

/-- **Exponential Suboptimality of LP Bound Improvement vs. Efficacy under Strong Branching.**
For every $m \in \mathbb{N}$, there exists a pure binary MILP instance $I_m$ on $2m$ binary
variables with unique uncut root LP optimum $x^{\mathrm{LP}}$ and two root cut sets
$\mathcal{C}_1, \mathcal{C}_2$ of valid cutting planes at $x^{\mathrm{LP}}$ such that:
1. Selecting the top $m$ cuts from $\mathcal{C}_1 \cup \mathcal{C}_2$ by single-cut LP bound
   improvement uniquely selects $\mathcal{C}_2$, whereas selecting by efficacy uniquely selects
   $\mathcal{C}_1$;
2. For every $\eta_{\mathrm{SB}} > 0$, best-bound strong branching achieves
   $|\mathcal{T}_{\pi_{\mathrm{SB}}}(I_m; \mathcal{C}_1)| \le 2m + 1$ and
   $|\mathcal{T}_{\pi_{\mathrm{SB}}}(I_m; \mathcal{C}_2)| \ge 1 + 6(2^{\lfloor m/9 \rfloor} - 1)$.
-/
theorem global_cut_eff_vs_improve (m : ℕ) :
    ∃ (r : ℕ) (I : MILPInstance r (2 * m)) (xLP : Fin (2 * m) → ℝ)
      (𝒞₁ 𝒞₂ : Finset (LinearCut (2 * m))),
      I.IsBinaryMILP ∧
      (BBNode.root : BBNode (2 * m)).lpOptSet I ∅ = {xLP} ∧
      (∀ cut ∈ 𝒞₁ ∪ 𝒞₂, cut.IsCuttingPlaneAt I xLP) ∧
      IsUniqueTopKSubset (𝒞₁ ∪ 𝒞₂) m I.singleCutImprovement 𝒞₂ ∧
      IsUniqueTopKSubset (𝒞₁ ∪ 𝒞₂) m (fun cut ↦ cut.efficacy xLP) 𝒞₁ ∧
      ∀ ηSB : ℝ, 0 < ηSB →
        bbTreeSize (policySB ηSB I 𝒞₁) I 𝒞₁ ≤ 2 * m + 1 ∧
        1 + 6 * (2 ^ (m / 9) - 1) ≤ bbTreeSize (policySB ηSB I 𝒞₂) I 𝒞₂ :=
  ⟨7 * m, shahCutMILP m, shahRootLPOpt m, shahCutSet1 m, shahCutSet2 m,
    isBinaryMILP_shahCutMILP m, lpOptSet_root_shahCutMILP m,
    fun _ hcut ↦ isCuttingPlaneAt_mem_shahCutPool hcut,
    isUniqueTopKSubset_shahCutSet2_singleCutImprovement m,
    isUniqueTopKSubset_shahCutSet1_efficacy m,
    fun _ hη ↦ ⟨(bbTreeSize_policySB_shahCutSet1 hη).le, bbTreeSize_policySB_shahCutSet2_ge hη⟩⟩

end Papers.arxiv_2601_23249
