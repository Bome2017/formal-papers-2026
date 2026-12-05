module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import Papers.arxiv_2609_35213.Defs
public import Papers.arxiv_2609_35213.TreeRenewal
public import Papers.arxiv_2609_35213.TreeReturns

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Regular Tree Generating Functions, Escape Constants, and Geometric-Catalan Tail Series

This module formalizes the generating-function identities, escape probabilities, truncated escape
approximations, and exact geometric-Catalan tail representation for simple random walk on the
$D$-regular tree $\mathbb{T}_D$:

* **Closed-form generating functions**:
  Summation of the binomial-Catalan series $1 - \sqrt{1 - w} = \sum_{j \ge 0} c_j w^j$ on $[0, 1]$
  (including the critical endpoint $w = 1$), yielding exact formulas for the first-return
  generating function $F(z)$, parent-hitting generating function $H(z)$, and return generating
  function $U(z) = (1 - F(z))^{-1}$ for $|z| \le \rho^{-1}$.
* **Escape identities and truncated escape approximations**:
  Evaluation at $z = \rho^{-1}$ and $z = 1$ gives $1 - F(\rho^{-1}) = \alpha$ and
  $1 - F(1) = \beta$, together with the truncated quantities $\alpha_L, \beta_L \in [0, 1]$,
  convergence $\alpha_L \to \alpha$, $\beta_L \to \beta$, and the geometric tail bound
  $0 \le \beta_L - \beta \le \rho^L$.
* **Geometric-Catalan tail representation**:
  From the one-step difference $t_{2n} - t_{2(n+1)} = \frac{D}{2} c_{n+1} \rho^{2(n+1)}$ and
  summability of $t_r$, telescoping yields $t_{2n} = \frac{D}{2} \sum_{j > n} c_j \rho^{2j}$.

## Main declarations

* `Papers.«arxiv-2609.35213».treeFirstReturnGF`, `Papers.«arxiv-2609.35213».treeReturnGF`,
  `Papers.«arxiv-2609.35213».treeHitParentGF`: generating functions $F(z)$, $U(z)$, and $H(z)$.
* `Papers.«arxiv-2609.35213».hasSum_treeCatalanCoeff_mul_pow`,
  `Papers.«arxiv-2609.35213».hasSum_treeFirstReturnProb_mul_pow`,
  `Papers.«arxiv-2609.35213».treeFirstReturnGF_eq`,
  `Papers.«arxiv-2609.35213».treeReturnGF_eq_inv_one_sub`,
  `Papers.«arxiv-2609.35213».hasSum_treeReturnProb_mul_pow`,
  `Papers.«arxiv-2609.35213».treeReturnGF_eq`,
  `Papers.«arxiv-2609.35213».treeReturnGF_eq_rat`: closed-form generating function identities.
* `Papers.«arxiv-2609.35213».one_sub_treeFirstReturnGF_inv_rho`,
  `Papers.«arxiv-2609.35213».one_sub_treeFirstReturnGF_one`,
  `Papers.«arxiv-2609.35213».hasSum_treeFirstReturnProb_mul_inv_rho_pow`,
  `Papers.«arxiv-2609.35213».hasSum_treeFirstReturnProb`: exact escape identities at $z = \rho^{-1}$
  and $z = 1$.
* `Papers.«arxiv-2609.35213».truncatedAlpha`, `Papers.«arxiv-2609.35213».truncatedBeta`,
  `Papers.«arxiv-2609.35213».tendsto_truncatedAlpha`,
  `Papers.«arxiv-2609.35213».tendsto_truncatedBeta`,
  `Papers.«arxiv-2609.35213».truncatedBeta_sub_beta_le`,
  `Papers.«arxiv-2609.35213».abs_truncatedBeta_sub_beta_le`: truncated escape constants and
  geometric tail bounds.
* `Papers.«arxiv-2609.35213».treeReturnProb_two_mul_sub_succ`,
  `Papers.«arxiv-2609.35213».hasSum_treeReturnProb_two_mul_tail`,
  `Papers.«arxiv-2609.35213».treeReturnProb_two_mul_eq_tsum`: exact geometric-Catalan tail series
  for $t_{2n}$.

## Source correspondence

Corresponds to Section 3 (`\label{lem:tree}`, specifically `\label{eq:treegf}`,
`\label{eq:escapes}`, and the geometric-Catalan tail identity), Section 6
(`\label{eq:truncatedescapes}`), and Section 7 ($\beta_L - \beta = O(\rho^L)$) of
`R-bridges.tex` (`arXiv:2609.35213`), proved in Lean under standard
Lean axioms.

-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2609_35213

section GeneratingFunctions

/-- Generating function $F(z) = \sum_{r \ge 0} f_{\mathbb{T}}(r) z^r$ of first-return probabilities
on $\mathbb{T}_D$ (with $f_{\mathbb{T}}(0) = 0$). -/
noncomputable def treeFirstReturnGF (D : ℕ) (z : ℝ) : ℝ :=
  ∑' r : ℕ, treeFirstReturnProb D r * z ^ r

/-- Definitional expansion of `treeFirstReturnGF`. -/
theorem treeFirstReturnGF_def (D : ℕ) (z : ℝ) :
    treeFirstReturnGF D z = ∑' r : ℕ, treeFirstReturnProb D r * z ^ r := by
  rfl

/-- Generating function $U(z) = \sum_{r \ge 0} t_r z^r$ of return probabilities on $\mathbb{T}_D$.
-/
noncomputable def treeReturnGF (D : ℕ) (z : ℝ) : ℝ :=
  ∑' r : ℕ, treeReturnProb D r * z ^ r

/-- Definitional expansion of `treeReturnGF`. -/
theorem treeReturnGF_def (D : ℕ) (z : ℝ) :
    treeReturnGF D z = ∑' r : ℕ, treeReturnProb D r * z ^ r := by
  rfl

/-- Generating function $H(z) = \sum_{r \ge 0} h_{\mathbb{T}}(r) z^r$ of child-to-parent first-hit
probabilities on $\mathbb{T}_D$. -/
noncomputable def treeHitParentGF (D : ℕ) (z : ℝ) : ℝ :=
  ∑' r : ℕ, treeHitParentProb D r * z ^ r

/-- Definitional expansion of `treeHitParentGF`. -/
theorem treeHitParentGF_def (D : ℕ) (z : ℝ) :
    treeHitParentGF D z = ∑' r : ℕ, treeHitParentProb D r * z ^ r := by
  rfl

private lemma rho_sq_eq {D : ℕ} (hD : 1 ≤ D) :
    rho D ^ 2 = 4 * ((D : ℝ) - 1) / (D : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  rw [rho_def, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  ring

private lemma sum_antidiagonal_treeCatalanCoeff_add_two (d : ℕ) :
    (∑ ij ∈ Finset.antidiagonal (d + 2), treeCatalanCoeff ij.1 * treeCatalanCoeff ij.2) =
      2 * treeCatalanCoeff (d + 2) := by
  have hfilt :
      (∑ ij ∈ Finset.antidiagonal (d + 2), treeCatalanCoeff ij.1 * treeCatalanCoeff ij.2) =
        ∑ ij ∈ (Finset.antidiagonal (d + 2)).filter (fun ij ↦ ij.1 ≠ 0 ∧ ij.2 ≠ 0),
          treeCatalanCoeff ij.1 * treeCatalanCoeff ij.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases h : ij.1 ≠ 0 ∧ ij.2 ≠ 0
    · simp [h]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      rcases not_and_or.mp h with h1 | h2
      · rw [not_ne_iff.mp h1, treeCatalanCoeff_zero, zero_mul]
      · rw [not_ne_iff.mp h2, treeCatalanCoeff_zero, mul_zero]
  rw [hfilt]
  have hbij :
      (∑ ij ∈ (Finset.antidiagonal (d + 2)).filter (fun ij ↦ ij.1 ≠ 0 ∧ ij.2 ≠ 0),
        treeCatalanCoeff ij.1 * treeCatalanCoeff ij.2) =
        ∑ ab ∈ Finset.antidiagonal d,
          treeCatalanCoeff (ab.1 + 1) * treeCatalanCoeff (ab.2 + 1) := by
    symm
    refine Finset.sum_bij (fun ab _ ↦ (ab.1 + 1, ab.2 + 1)) ?_ ?_ ?_ ?_
    · intro ab hab
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      have hs : ab.1 + ab.2 = d := Finset.mem_antidiagonal.mp hab
      exact ⟨by omega, Nat.succ_ne_zero _, Nat.succ_ne_zero _⟩
    · intro ab₁ _ ab₂ _ heq
      rw [Prod.mk.injEq] at heq
      ext <;> omega
    · intro ij hij
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
      refine ⟨(ij.1 - 1, ij.2 - 1), ?_, ?_⟩
      · rw [Finset.mem_antidiagonal]
        omega
      · ext <;> dsimp only <;> omega
    · intro _ _
      rfl
  rw [hbij]
  have hterm :
      ∀ ab ∈ Finset.antidiagonal d,
        treeCatalanCoeff (ab.1 + 1) * treeCatalanCoeff (ab.2 + 1) =
          ((catalan ab.1 * catalan ab.2 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ d) := by
    intro ab hab
    have hs : ab.1 + ab.2 = d := Finset.mem_antidiagonal.mp hab
    have h4 : (4 : ℝ) ^ ab.1 * (4 : ℝ) ^ ab.2 = (4 : ℝ) ^ d := by rw [← pow_add, hs]
    rw [treeCatalanCoeff_succ, treeCatalanCoeff_succ, div_mul_div_comm, Nat.cast_mul]
    congr 1
    calc 2 * (4 : ℝ) ^ ab.1 * (2 * (4 : ℝ) ^ ab.2)
        = 4 * ((4 : ℝ) ^ ab.1 * (4 : ℝ) ^ ab.2) := by ring
      _ = 4 * (4 : ℝ) ^ d := by rw [h4]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, ← catalan_succ' d,
    treeCatalanCoeff_succ (d + 1), pow_succ]
  have h4d : (4 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [h4d]

private lemma sum_antidiagonal_treeCatalanCoeff (m : ℕ) :
    (∑ ij ∈ Finset.antidiagonal m, treeCatalanCoeff ij.1 * treeCatalanCoeff ij.2) +
      (if m = 1 then 1 else 0) = 2 * treeCatalanCoeff m := by
  rcases m with _ | _ | d
  · have ha0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    simp [ha0]
  · have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
    rw [ha1, Finset.sum_pair (by decide), treeCatalanCoeff_zero, treeCatalanCoeff_succ 0,
      catalan_zero]
    norm_num
  · simpa using sum_antidiagonal_treeCatalanCoeff_add_two d

private lemma disjoint_antidiagonal_on {s : Finset ℕ} :
    (s : Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
  intro m₁ _ m₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro ab h1 h2
  exact hne ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2))

/-- Binomial-Catalan power series identity $1 - \sqrt{1 - w} = \sum_{j \ge 0} c_j w^j$ for all
$w \in [0, 1]$ (including the boundary endpoint $w = 1$). -/
theorem hasSum_treeCatalanCoeff_mul_pow {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    HasSum (fun j : ℕ ↦ treeCatalanCoeff j * w ^ j) (1 - Real.sqrt (1 - w)) := by
  let g : ℕ → ℝ := fun j ↦ treeCatalanCoeff j * w ^ j
  let S : ℕ → ℝ := fun N ↦ ∑ j ∈ Finset.range N, g j
  have hg_nonneg : ∀ j, 0 ≤ g j := fun j ↦
    mul_nonneg (treeCatalanCoeff_nonneg j) (pow_nonneg hw0 j)
  have hS_nonneg : ∀ N, 0 ≤ S N := fun N ↦ Finset.sum_nonneg fun j _ ↦ hg_nonneg j
  have hprod_nonneg : ∀ ab : ℕ × ℕ, 0 ≤ g ab.1 * g ab.2 := fun ab ↦
    mul_nonneg (hg_nonneg ab.1) (hg_nonneg ab.2)
  have hS_sq_eq : ∀ N, (S N) ^ 2 = ∑ ab ∈ Finset.range N ×ˢ Finset.range N, g ab.1 * g ab.2 := by
    intro N
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hanti_sum : ∀ m, (∑ ab ∈ Finset.antidiagonal m, g ab.1 * g ab.2) =
      (2 * treeCatalanCoeff m - if m = 1 then 1 else 0) * w ^ m := by
    intro m
    have hcongr : ∀ ab ∈ Finset.antidiagonal m,
        g ab.1 * g ab.2 = (treeCatalanCoeff ab.1 * treeCatalanCoeff ab.2) * w ^ m := by
      intro ab hab
      dsimp only [g]
      rw [show (treeCatalanCoeff ab.1 * w ^ ab.1) * (treeCatalanCoeff ab.2 * w ^ ab.2) =
        (treeCatalanCoeff ab.1 * treeCatalanCoeff ab.2) * (w ^ ab.1 * w ^ ab.2) by ring,
        ← pow_add, Finset.mem_antidiagonal.mp hab]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, ← sum_antidiagonal_treeCatalanCoeff m]
    ring
  have hbi_eq : ∀ M : ℕ, 2 ≤ M →
      (∑ ab ∈ (Finset.range M).biUnion Finset.antidiagonal, g ab.1 * g ab.2) =
        2 * S M - w := by
    intro M hM
    rw [Finset.sum_biUnion disjoint_antidiagonal_on, Finset.sum_congr rfl fun m _ ↦ hanti_sum m]
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hite : (∑ m ∈ Finset.range M, (if m = 1 then (1 : ℝ) else 0) * w ^ m) = w := by
      have h1 : (1 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 1]
      · simp
      · intro m _ hm1
        simp [hm1]
      · intro hnot
        exact absurd h1 hnot
    rw [hite]
  have hrec_le : ∀ N, 2 * S (N + 1) ≤ w + (S N) ^ 2 := by
    intro N
    cases N with
    | zero =>
      dsimp only [S, g]
      simp only [zero_add, Finset.range_one, Finset.range_zero, Finset.sum_singleton,
        Finset.sum_empty, treeCatalanCoeff_zero, zero_mul]
      linarith
    | succ k =>
      have h2le : 2 ≤ k + 2 := by omega
      suffices hsub : 2 * S (k + 2) - w ≤ (S (k + 1)) ^ 2 by linarith
      rw [← hbi_eq (k + 2) h2le, hS_sq_eq (k + 1)]
      have hfilt :
          (∑ ab ∈ (Finset.range (k + 2)).biUnion Finset.antidiagonal, g ab.1 * g ab.2) =
            ∑ ab ∈ ((Finset.range (k + 2)).biUnion Finset.antidiagonal).filter
              (fun ab ↦ ab.1 ≠ 0 ∧ ab.2 ≠ 0), g ab.1 * g ab.2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        by_cases h : ab.1 ≠ 0 ∧ ab.2 ≠ 0
        · simp [h]
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
          rcases not_and_or.mp h with h1 | h2
          · simp [g, not_ne_iff.mp h1]
          · simp [g, not_ne_iff.mp h2]
      rw [hfilt]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ab _ _ ↦ hprod_nonneg ab)
      intro ab hab
      rw [Finset.mem_filter, Finset.mem_biUnion] at hab
      rcases hab with ⟨⟨m, hm, habm⟩, h1, h2⟩
      rw [Finset.mem_range] at hm
      have hs := Finset.mem_antidiagonal.mp habm
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
  let α : ℝ := 1 - Real.sqrt (1 - w)
  have hsqrt_le_one : Real.sqrt (1 - w) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hα_nonneg : 0 ≤ α := sub_nonneg.mpr hsqrt_le_one
  have hα_quad : w + α ^ 2 = 2 * α := by
    have hsq : (Real.sqrt (1 - w)) ^ 2 = 1 - w := Real.sq_sqrt (by linarith)
    dsimp only [α]
    nlinarith
  have hS_le_α : ∀ N, S N ≤ α := by
    intro N
    induction N with
    | zero => simpa [S] using hα_nonneg
    | succ N ih =>
      have hsq_le : (S N) ^ 2 ≤ α ^ 2 :=
        pow_le_pow_left₀ (hS_nonneg N) ih 2
      linarith [hrec_le N, hα_quad]
  have hsum_g : Summable g := summable_of_sum_range_le hg_nonneg hS_le_α
  let L : ℝ := ∑' j, g j
  have hhas : HasSum g L := hsum_g.hasSum
  have hS_le_L : ∀ N, S N ≤ L := fun N ↦ hsum_g.sum_le_tsum (Finset.range N) fun j _ ↦ hg_nonneg j
  have hL_le_α : L ≤ α :=
    le_of_tendsto hhas.tendsto_sum_nat (Filter.eventually_atTop.mpr ⟨0, fun N _ ↦ hS_le_α N⟩)
  have hupper_sq : ∀ N : ℕ, 1 ≤ N → (S N) ^ 2 ≤ 2 * L - w := by
    intro N hN
    have hsq_sub : (S N) ^ 2 ≤ 2 * S (2 * N) - w := by
      rw [hS_sq_eq N, ← hbi_eq (2 * N) (by omega)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ab _ _ ↦ hprod_nonneg ab)
      intro ab hab
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
      rw [Finset.mem_biUnion]
      refine ⟨ab.1 + ab.2, Finset.mem_range.mpr (by omega), Finset.mem_antidiagonal.mpr rfl⟩
    linarith [hS_le_L (2 * N)]
  have hL_sq_le : L ^ 2 ≤ 2 * L - w := by
    have htend : Tendsto (fun N : ℕ ↦ (S N) ^ 2) atTop (𝓝 (L ^ 2)) :=
      hhas.tendsto_sum_nat.pow 2
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hupper_sq N hN⟩)
  have h1L_nonneg : 0 ≤ 1 - L := by
    dsimp only [α] at hL_le_α
    linarith [Real.sqrt_nonneg (1 - w)]
  have hsqrt_le_1L : Real.sqrt (1 - w) ≤ 1 - L := by dsimp only [α] at hL_le_α; linarith
  have h1w_le : 1 - w ≤ (1 - L) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg (1 - w)) hsqrt_le_1L 2
    rwa [Real.sq_sqrt (by linarith)] at h
  have h1L_sq_eq : (1 - L) ^ 2 = (Real.sqrt (1 - w)) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    nlinarith
  have h1L_eq : 1 - L = Real.sqrt (1 - w) := by
    have h := congrArg Real.sqrt h1L_sq_eq
    rwa [Real.sqrt_sq h1L_nonneg, Real.sqrt_sq (Real.sqrt_nonneg _)] at h
  have hL_eq : L = 1 - Real.sqrt (1 - w) := by linarith
  rwa [← hL_eq]

private lemma rho_sq_mul_sq_le_one {D : ℕ} (hD : 3 ≤ D) {z : ℝ} (hz : |z| ≤ (rho D)⁻¹) :
    rho D ^ 2 * z ^ 2 ≤ 1 := by
  have hρ : 0 < rho D := rho_pos hD
  have hmul : rho D * |z| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hz hρ.le
    rwa [mul_inv_cancel₀ hρ.ne'] at this
  have hsq := pow_le_pow_left₀ (by positivity) hmul 2
  rwa [mul_pow, sq_abs, one_pow] at hsq

/-- Exact power-series summation of `treeFirstReturnProb D r * z ^ r` for `3 ≤ D` and
`|z| ≤ (rho D)⁻¹`. -/
theorem hasSum_treeFirstReturnProb_mul_pow {D : ℕ} (hD : 3 ≤ D) {z : ℝ}
    (hz : |z| ≤ (rho D)⁻¹) :
    HasSum (fun r : ℕ ↦ treeFirstReturnProb D r * z ^ r)
      (((D : ℝ) / (2 * ((D : ℝ) - 1))) * (1 - Real.sqrt (1 - rho D ^ 2 * z ^ 2))) := by
  have hw0 : 0 ≤ rho D ^ 2 * z ^ 2 := by positivity
  have hw1 : rho D ^ 2 * z ^ 2 ≤ 1 := rho_sq_mul_sq_le_one hD hz
  have hcat := (hasSum_treeCatalanCoeff_mul_pow hw0 hw1).mul_left
    ((D : ℝ) / (2 * ((D : ℝ) - 1)))
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) :=
    mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)
  rw [← hinj.hasSum_iff]
  · refine hcat.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [treeFirstReturnProb_two_mul (by omega) n]
    have hpow : rho D ^ (2 * n) * z ^ (2 * n) = (rho D ^ 2 * z ^ 2) ^ n := by
      rw [← mul_pow, pow_mul, mul_pow]
    calc ((D : ℝ) / (2 * ((D : ℝ) - 1))) * treeCatalanCoeff n * rho D ^ (2 * n) * z ^ (2 * n)
        = ((D : ℝ) / (2 * ((D : ℝ) - 1))) *
            (treeCatalanCoeff n * (rho D ^ (2 * n) * z ^ (2 * n))) := by ring
      _ = ((D : ℝ) / (2 * ((D : ℝ) - 1))) *
            (treeCatalanCoeff n * (rho D ^ 2 * z ^ 2) ^ n) := by rw [hpow]
  · intro r hr
    have hodd : Odd r := Nat.not_even_iff_odd.mp fun ⟨n, hn⟩ ↦ hr ⟨n, by dsimp only; omega⟩
    rw [treeFirstReturnProb_odd hodd, zero_mul]

/-- Closed-form formula for the first-return generating function
$F(z) = \frac{D}{2(D - 1)} (1 - \sqrt{1 - \rho^2 z^2})$ for $3 \le D$ and $|z| \le \rho^{-1}$. -/
theorem treeFirstReturnGF_eq {D : ℕ} (hD : 3 ≤ D) {z : ℝ} (hz : |z| ≤ (rho D)⁻¹) :
    treeFirstReturnGF D z =
      ((D : ℝ) / (2 * ((D : ℝ) - 1))) * (1 - Real.sqrt (1 - rho D ^ 2 * z ^ 2)) := by
  rw [treeFirstReturnGF_def]
  exact (hasSum_treeFirstReturnProb_mul_pow hD hz).tsum_eq

/-- Shift relation $z H(z) = F(z)$ between the parent-hitting and root first-return generating
functions (`1 ≤ D`, all `z : ℝ`). -/
theorem mul_treeHitParentGF_eq {D : ℕ} (hD : 1 ≤ D) (z : ℝ) :
    z * treeHitParentGF D z = treeFirstReturnGF D z := by
  rw [treeHitParentGF_def, treeFirstReturnGF_def]
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [zero_mul]
    symm
    convert tsum_zero with r
    cases r <;> simp
  · let g : ℕ → ℝ := fun r ↦ treeHitParentProb D r * z ^ r
    let f : ℕ → ℝ := fun r ↦ treeFirstReturnProb D r * z ^ r
    have hshift : ∀ r, f (r + 1) = z * g r := fun r ↦ by
      dsimp only [f, g]
      rw [treeFirstReturnProb_succ hD r, pow_succ']
      ring
    by_cases hsum : Summable g
    · have hsum_shift : Summable (fun r ↦ f (r + 1)) := by
        simpa only [hshift] using hsum.mul_left z
      have hsum_f : Summable f := (_root_.summable_nat_add_iff 1).mp hsum_shift
      rw [hsum_f.tsum_eq_zero_add, show f 0 = 0 by simp [f], zero_add]
      simp_rw [hshift, tsum_mul_left]
      rfl
    · have hnot_f : ¬ Summable f := fun hf ↦ hsum <| by
        have h1 : Summable (fun r ↦ z⁻¹ * f (r + 1)) :=
          ((_root_.summable_nat_add_iff 1).mpr hf).mul_left z⁻¹
        refine h1.congr fun r ↦ ?_
        rw [hshift, inv_mul_cancel_left₀ hz0]
      rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hnot_f, mul_zero]

private lemma quadratic_treeFirstReturnGF {D : ℕ} (hD : 3 ≤ D) {z : ℝ}
    (hz : |z| ≤ (rho D)⁻¹) :
    (D : ℝ) * treeFirstReturnGF D z - ((D : ℝ) - 1) * (treeFirstReturnGF D z) ^ 2 = z ^ 2 := by
  have hD1 : 1 ≤ D := by omega
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := by linarith
  have hDm1 : (D : ℝ) - 1 ≠ 0 := by linarith
  have hw1 : rho D ^ 2 * z ^ 2 ≤ 1 := rho_sq_mul_sq_le_one hD hz
  have hsq : (Real.sqrt (1 - rho D ^ 2 * z ^ 2)) ^ 2 = 1 - rho D ^ 2 * z ^ 2 :=
    Real.sq_sqrt (by linarith)
  rw [treeFirstReturnGF_eq hD hz]
  set s := Real.sqrt (1 - rho D ^ 2 * z ^ 2)
  have halg :
      (D : ℝ) * (((D : ℝ) / (2 * ((D : ℝ) - 1))) * (1 - s)) -
        ((D : ℝ) - 1) * (((D : ℝ) / (2 * ((D : ℝ) - 1))) * (1 - s)) ^ 2 =
      ((D : ℝ) ^ 2 / (4 * ((D : ℝ) - 1))) * (1 - s ^ 2) := by
    field_simp [hDm1]
    ring
  rw [halg, hsq, rho_sq_eq hD1]
  field_simp [hD0, hDm1]
  ring

/-- First-step quadratic functional equation $H(z) = \frac{z}{D} + \frac{D - 1}{D} z H(z)^2$ for
the child-to-parent hitting generating function (`3 ≤ D`, `|z| ≤ (rho D)⁻¹`). -/
theorem treeHitParentGF_quadratic {D : ℕ} (hD : 3 ≤ D) {z : ℝ} (hz : |z| ≤ (rho D)⁻¹) :
    treeHitParentGF D z =
      z / (D : ℝ) + (((D : ℝ) - 1) / (D : ℝ)) * z * (treeHitParentGF D z) ^ 2 := by
  have hD1 : 1 ≤ D := by omega
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := by linarith
  rcases eq_or_ne z 0 with rfl | hz0
  · have hH0 : treeHitParentGF D 0 = 0 := by
      rw [treeHitParentGF_def]
      convert tsum_zero with r
      cases r <;> simp
    simp [hH0]
  · have hquad := quadratic_treeFirstReturnGF hD hz
    rw [← mul_treeHitParentGF_eq hD1 z] at hquad
    have hlin : z * ((D : ℝ) * treeHitParentGF D z) =
        z * (z + ((D : ℝ) - 1) * z * (treeHitParentGF D z) ^ 2) := by
      calc z * ((D : ℝ) * treeHitParentGF D z)
          = ((D : ℝ) * (z * treeHitParentGF D z) -
              ((D : ℝ) - 1) * (z * treeHitParentGF D z) ^ 2) +
              ((D : ℝ) - 1) * z ^ 2 * (treeHitParentGF D z) ^ 2 := by ring
        _ = z ^ 2 + ((D : ℝ) - 1) * z ^ 2 * (treeHitParentGF D z) ^ 2 := by rw [hquad]
        _ = z * (z + ((D : ℝ) - 1) * z * (treeHitParentGF D z) ^ 2) := by ring
    have hcancel := mul_left_cancel₀ hz0 hlin
    field_simp [hD0]
    linarith

private lemma abs_one_le_inv_rho {D : ℕ} (hD : 3 ≤ D) : |(1 : ℝ)| ≤ (rho D)⁻¹ := by
  rw [abs_one, le_inv_comm₀ zero_lt_one (rho_pos hD), inv_one]
  exact (rho_lt_one hD).le

/-- First escape identity $1 - F(\rho^{-1}) = \alpha$ for $3 \le D$. -/
theorem one_sub_treeFirstReturnGF_inv_rho {D : ℕ} (hD : 3 ≤ D) :
    1 - treeFirstReturnGF D (rho D)⁻¹ = alpha D := by
  have hρ : 0 < rho D := rho_pos hD
  have hz : |(rho D)⁻¹| ≤ (rho D)⁻¹ := by rw [abs_of_pos (inv_pos.mpr hρ)]
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hDm1 : (D : ℝ) - 1 ≠ 0 := by linarith
  rw [treeFirstReturnGF_eq hD hz, alpha_def, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hρ.ne'),
    sub_self, Real.sqrt_zero, sub_zero, mul_one]
  field_simp [hDm1]
  ring

/-- Second escape identity $1 - F(1) = \beta$ for $3 \le D$. -/
theorem one_sub_treeFirstReturnGF_one {D : ℕ} (hD : 3 ≤ D) :
    1 - treeFirstReturnGF D 1 = beta D := by
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := by linarith
  have hDm1 : (D : ℝ) - 1 ≠ 0 := by linarith
  rw [treeFirstReturnGF_eq hD (abs_one_le_inv_rho hD), beta_def, one_pow, mul_one,
    sqrt_one_sub_rho_sq_eq hD]
  field_simp [hD0, hDm1]
  ring

/-- Critical-radius summation $\sum_{r \ge 0} f_{\mathbb{T}}(r) \rho^{-r} = 1 - \alpha$ for
$3 \le D$. -/
theorem hasSum_treeFirstReturnProb_mul_inv_rho_pow {D : ℕ} (hD : 3 ≤ D) :
    HasSum (fun r : ℕ ↦ treeFirstReturnProb D r * ((rho D)⁻¹) ^ r) (1 - alpha D) := by
  have hρ : 0 < rho D := rho_pos hD
  have hz : |(rho D)⁻¹| ≤ (rho D)⁻¹ := by rw [abs_of_pos (inv_pos.mpr hρ)]
  have h := hasSum_treeFirstReturnProb_mul_pow hD hz
  rw [← treeFirstReturnGF_eq hD hz] at h
  have heq : treeFirstReturnGF D (rho D)⁻¹ = 1 - alpha D := by
    linarith [one_sub_treeFirstReturnGF_inv_rho hD]
  rwa [heq] at h

/-- Total return-probability summation $\sum_{r \ge 0} f_{\mathbb{T}}(r) = 1 - \beta$ for
$3 \le D$. -/
theorem hasSum_treeFirstReturnProb {D : ℕ} (hD : 3 ≤ D) :
    HasSum (treeFirstReturnProb D) (1 - beta D) := by
  have hz := abs_one_le_inv_rho hD
  have h := hasSum_treeFirstReturnProb_mul_pow hD hz
  rw [← treeFirstReturnGF_eq hD hz] at h
  have heq : treeFirstReturnGF D 1 = 1 - beta D := by
    linarith [one_sub_treeFirstReturnGF_one hD]
  simpa [heq] using h

/-- Truncated critical-radius escape quantity
$\alpha_L = 1 - \sum_{r=1}^L f_{\mathbb{T}}(r) \rho^{-r}$. -/
noncomputable def truncatedAlpha (D L : ℕ) : ℝ :=
  1 - ∑ r ∈ Finset.Icc 1 L, treeFirstReturnProb D r * (rho D)⁻¹ ^ r

/-- Definitional expansion of `truncatedAlpha`. -/
theorem truncatedAlpha_def (D L : ℕ) :
    truncatedAlpha D L =
      1 - ∑ r ∈ Finset.Icc 1 L, treeFirstReturnProb D r * (rho D)⁻¹ ^ r := by
  rfl

@[simp, grind =]
theorem truncatedAlpha_zero (D : ℕ) : truncatedAlpha D 0 = 1 := by
  simp [truncatedAlpha_def]

/-- Truncated unconditioned escape probability
$\beta_L = 1 - \sum_{r=1}^L f_{\mathbb{T}}(r)$. -/
noncomputable def truncatedBeta (D L : ℕ) : ℝ :=
  1 - ∑ r ∈ Finset.Icc 1 L, treeFirstReturnProb D r

/-- Definitional expansion of `truncatedBeta`. -/
theorem truncatedBeta_def (D L : ℕ) :
    truncatedBeta D L = 1 - ∑ r ∈ Finset.Icc 1 L, treeFirstReturnProb D r := by
  rfl

@[simp, grind =]
theorem truncatedBeta_zero (D : ℕ) : truncatedBeta D 0 = 1 := by
  simp [truncatedBeta_def]

private lemma range_succ_eq_insert_Icc (L : ℕ) :
    Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
  ext r
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

/-- Rewriting `truncatedAlpha` via `Finset.range (L + 1)` using `treeFirstReturnProb D 0 = 0`. -/
theorem truncatedAlpha_eq_one_sub_sum_range (D L : ℕ) :
    truncatedAlpha D L =
      1 - ∑ r ∈ Finset.range (L + 1), treeFirstReturnProb D r * (rho D)⁻¹ ^ r := by
  rw [truncatedAlpha_def, range_succ_eq_insert_Icc L, Finset.sum_insert (by simp),
    treeFirstReturnProb_zero, zero_mul, zero_add]

/-- Rewriting `truncatedBeta` via `Finset.range (L + 1)` using `treeFirstReturnProb D 0 = 0`. -/
theorem truncatedBeta_eq_one_sub_sum_range (D L : ℕ) :
    truncatedBeta D L = 1 - ∑ r ∈ Finset.range (L + 1), treeFirstReturnProb D r := by
  rw [truncatedBeta_def, range_succ_eq_insert_Icc L, Finset.sum_insert (by simp),
    treeFirstReturnProb_zero, zero_add]

/-- Upper bound $\alpha_L \le 1$ on `truncatedAlpha`. -/
theorem truncatedAlpha_le_one {D : ℕ} (hD : 3 ≤ D) (L : ℕ) : truncatedAlpha D L ≤ 1 := by
  rw [truncatedAlpha_def]
  have hsum : 0 ≤ ∑ r ∈ Finset.Icc 1 L, treeFirstReturnProb D r * (rho D)⁻¹ ^ r :=
    Finset.sum_nonneg fun r _ ↦
      mul_nonneg (treeFirstReturnProb_nonneg D r) (pow_nonneg (inv_nonneg.mpr (rho_pos hD).le) r)
  linarith

/-- Lower bound $\alpha \le \alpha_L$ on `truncatedAlpha` for $3 \le D$. -/
theorem alpha_le_truncatedAlpha {D : ℕ} (hD : 3 ≤ D) (L : ℕ) :
    alpha D ≤ truncatedAlpha D L := by
  rw [truncatedAlpha_eq_one_sub_sum_range]
  have h := hasSum_treeFirstReturnProb_mul_inv_rho_pow hD
  have hle :
      ∑ r ∈ Finset.range (L + 1), treeFirstReturnProb D r * (rho D)⁻¹ ^ r ≤ 1 - alpha D := by
    rw [← h.tsum_eq]
    exact h.summable.sum_le_tsum (Finset.range (L + 1)) fun r _ ↦
      mul_nonneg (treeFirstReturnProb_nonneg D r) (pow_nonneg (inv_nonneg.mpr (rho_pos hD).le) r)
  linarith

/-- Upper bound $\beta_L \le 1$ on `truncatedBeta`. -/
theorem truncatedBeta_le_one (D L : ℕ) : truncatedBeta D L ≤ 1 := by
  rw [truncatedBeta_def]
  have hsum : 0 ≤ ∑ r ∈ Finset.Icc 1 L, treeFirstReturnProb D r :=
    Finset.sum_nonneg fun r _ ↦ treeFirstReturnProb_nonneg D r
  linarith

/-- Lower bound $\beta \le \beta_L$ on `truncatedBeta` for $3 \le D$. -/
theorem beta_le_truncatedBeta {D : ℕ} (hD : 3 ≤ D) (L : ℕ) :
    beta D ≤ truncatedBeta D L := by
  rw [truncatedBeta_eq_one_sub_sum_range]
  have h := hasSum_treeFirstReturnProb hD
  have hle : ∑ r ∈ Finset.range (L + 1), treeFirstReturnProb D r ≤ 1 - beta D := by
    rw [← h.tsum_eq]
    exact h.summable.sum_le_tsum (Finset.range (L + 1)) fun r _ ↦ treeFirstReturnProb_nonneg D r
  linarith

/-- Convergence $\alpha_L \to \alpha$ as $L \to \infty$ for $3 \le D$. -/
theorem tendsto_truncatedAlpha {D : ℕ} (hD : 3 ≤ D) :
    Tendsto (truncatedAlpha D) atTop (𝓝 (alpha D)) := by
  have h := (hasSum_treeFirstReturnProb_mul_inv_rho_pow hD).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hsub :
      Tendsto
        (fun L : ℕ ↦ 1 - ∑ r ∈ Finset.range (L + 1), treeFirstReturnProb D r * (rho D)⁻¹ ^ r)
        atTop (𝓝 (1 - (1 - alpha D))) :=
    tendsto_const_nhds.sub h
  rw [sub_sub_cancel] at hsub
  exact hsub.congr fun L ↦ (truncatedAlpha_eq_one_sub_sum_range D L).symm

/-- Convergence $\beta_L \to \beta$ as $L \to \infty$ for $3 \le D$. -/
theorem tendsto_truncatedBeta {D : ℕ} (hD : 3 ≤ D) :
    Tendsto (truncatedBeta D) atTop (𝓝 (beta D)) := by
  have h := (hasSum_treeFirstReturnProb hD).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsub :
      Tendsto (fun L : ℕ ↦ 1 - ∑ r ∈ Finset.range (L + 1), treeFirstReturnProb D r)
        atTop (𝓝 (1 - (1 - beta D))) :=
    tendsto_const_nhds.sub h
  rw [sub_sub_cancel] at hsub
  exact hsub.congr fun L ↦ (truncatedBeta_eq_one_sub_sum_range D L).symm

/-- Nonnegativity $0 \le \beta_L - \beta$ of the truncated escape tail for $3 \le D$. -/
theorem truncatedBeta_sub_beta_nonneg {D : ℕ} (hD : 3 ≤ D) (L : ℕ) :
    0 ≤ truncatedBeta D L - beta D :=
  sub_nonneg.mpr (beta_le_truncatedBeta hD L)

/-- Geometric tail bound $\beta_L - \beta \le \rho^L$ for $3 \le D$ and all $L \in \mathbb{N}$. -/
theorem truncatedBeta_sub_beta_le {D : ℕ} (hD : 3 ≤ D) (L : ℕ) :
    truncatedBeta D L - beta D ≤ rho D ^ L := by
  have hρ_pos : 0 < rho D := rho_pos hD
  have hρ_lt : rho D < 1 := rho_lt_one hD
  have hf := hasSum_treeFirstReturnProb hD
  have hg := hasSum_treeFirstReturnProb_mul_inv_rho_pow hD
  have hpart : ∀ N : ℕ, L + 1 ≤ N →
      (∑ r ∈ Finset.range N, treeFirstReturnProb D r) -
        (∑ r ∈ Finset.range (L + 1), treeFirstReturnProb D r) ≤ rho D ^ L := by
    intro N hN
    have hsplit := Finset.sum_range_add_sum_Ico (treeFirstReturnProb D) hN
    have hdiff :
        (∑ r ∈ Finset.range N, treeFirstReturnProb D r) -
          (∑ r ∈ Finset.range (L + 1), treeFirstReturnProb D r) =
          ∑ r ∈ Finset.Ico (L + 1) N, treeFirstReturnProb D r := by
      linarith
    rw [hdiff]
    have hterm : ∀ r ∈ Finset.Ico (L + 1) N,
        treeFirstReturnProb D r ≤
          (treeFirstReturnProb D r * (rho D)⁻¹ ^ r) * rho D ^ L := by
      intro r hr
      have hLr : L ≤ r := by
        have := (Finset.mem_Ico.mp hr).1
        omega
      have hpow_le : rho D ^ r ≤ rho D ^ L :=
        pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hLr
      have hcancel : (treeFirstReturnProb D r * (rho D)⁻¹ ^ r) * rho D ^ r =
          treeFirstReturnProb D r := by
        rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero r hρ_pos.ne'), mul_one]
      calc treeFirstReturnProb D r
          = (treeFirstReturnProb D r * (rho D)⁻¹ ^ r) * rho D ^ r := hcancel.symm
        _ ≤ (treeFirstReturnProb D r * (rho D)⁻¹ ^ r) * rho D ^ L :=
            mul_le_mul_of_nonneg_left hpow_le
              (mul_nonneg (treeFirstReturnProb_nonneg D r)
                (pow_nonneg (inv_nonneg.mpr hρ_pos.le) r))
    have hsum_ico :
        ∑ r ∈ Finset.Ico (L + 1) N, treeFirstReturnProb D r ≤
          (∑ r ∈ Finset.Ico (L + 1) N, treeFirstReturnProb D r * (rho D)⁻¹ ^ r) * rho D ^ L := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have hg_sum_le :
        ∑ r ∈ Finset.Ico (L + 1) N, treeFirstReturnProb D r * (rho D)⁻¹ ^ r ≤ 1 := by
      have h1 :
          ∑ r ∈ Finset.Ico (L + 1) N, treeFirstReturnProb D r * (rho D)⁻¹ ^ r ≤ 1 - alpha D := by
        rw [← hg.tsum_eq]
        exact hg.summable.sum_le_tsum (Finset.Ico (L + 1) N) fun r _ ↦
          mul_nonneg (treeFirstReturnProb_nonneg D r) (pow_nonneg (inv_nonneg.mpr hρ_pos.le) r)
      linarith [alpha_pos hD]
    exact hsum_ico.trans
      (by simpa using mul_le_mul_of_nonneg_right hg_sum_le (pow_nonneg hρ_pos.le L))
  have htend :
      Tendsto
        (fun N : ℕ ↦ (∑ r ∈ Finset.range N, treeFirstReturnProb D r) -
          (∑ r ∈ Finset.range (L + 1), treeFirstReturnProb D r))
        atTop (𝓝 ((1 - beta D) - ∑ r ∈ Finset.range (L + 1), treeFirstReturnProb D r)) :=
    hf.tendsto_sum_nat.sub tendsto_const_nhds
  have hlim_le :
      (1 - beta D) - (∑ r ∈ Finset.range (L + 1), treeFirstReturnProb D r) ≤ rho D ^ L :=
    le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨L + 1, hpart⟩)
  rw [truncatedBeta_eq_one_sub_sum_range]
  linarith

/-- Absolute-value geometric tail bound $|\beta_L - \beta| \le \rho^L$ for $3 \le D$ and all
$L \in \mathbb{N}$. -/
theorem abs_truncatedBeta_sub_beta_le {D : ℕ} (hD : 3 ≤ D) (L : ℕ) :
    |truncatedBeta D L - beta D| ≤ rho D ^ L := by
  rw [abs_of_nonneg (truncatedBeta_sub_beta_nonneg hD L)]
  exact truncatedBeta_sub_beta_le hD L

private lemma summable_norm_treeReturnProb_mul_pow {D : ℕ} (hD : 3 ≤ D) {z : ℝ}
    (hz : |z| ≤ (rho D)⁻¹) :
    Summable (fun r : ℕ ↦ ‖treeReturnProb D r * z ^ r‖) := by
  let w := |z|
  have hw0 : 0 ≤ w := abs_nonneg z
  have hw_le : |w| ≤ (rho D)⁻¹ := by simpa [w] using hz
  let a : ℕ → ℝ := fun r ↦ treeReturnProb D r * w ^ r
  let b : ℕ → ℝ := fun r ↦ treeFirstReturnProb D r * w ^ r
  have ha_nonneg : ∀ r, 0 ≤ a r := fun r ↦
    mul_nonneg (treeReturnProb_nonneg D r) (pow_nonneg hw0 r)
  have hb_nonneg : ∀ r, 0 ≤ b r := fun r ↦
    mul_nonneg (treeFirstReturnProb_nonneg D r) (pow_nonneg hw0 r)
  have hb_has : HasSum b (treeFirstReturnGF D w) := by
    rw [treeFirstReturnGF_eq hD hw_le]
    exact hasSum_treeFirstReturnProb_mul_pow hD hw_le
  have hb_inv := hasSum_treeFirstReturnProb_mul_inv_rho_pow hD
  have hb_le_inv : ∀ r, b r ≤ treeFirstReturnProb D r * ((rho D)⁻¹) ^ r := fun r ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hz r) (treeFirstReturnProb_nonneg D r)
  have hGF_le : treeFirstReturnGF D w ≤ 1 - alpha D := by
    rw [← hb_has.tsum_eq, ← hb_inv.tsum_eq]
    exact hb_has.summable.tsum_le_tsum hb_le_inv hb_inv.summable
  have hb_sum_le : ∀ R, ∑ k ∈ Finset.range R, b k ≤ 1 - alpha D := fun R ↦
    (hb_has.summable.sum_le_tsum (Finset.range R) fun k _ ↦ hb_nonneg k).trans
      (hb_has.tsum_eq.le.trans hGF_le)
  have hA_le : ∀ R, ∑ r ∈ Finset.range R, a r ≤ (alpha D)⁻¹ := by
    intro R
    cases R with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact inv_nonneg.mpr (alpha_pos hD).le
    | succ M =>
      let A := ∑ r ∈ Finset.range (M + 1), a r
      have hA_split : A = 1 + ∑ r ∈ Finset.Ico 1 (M + 1), a r := by
        have hrange : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
          ext r
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        dsimp only [A]
        rw [hrange, Finset.sum_insert (by simp)]
        simp [a]
      have hren_term : ∀ r ∈ Finset.Ico 1 (M + 1),
          a r = ∑ ab ∈ (Finset.antidiagonal r).filter (fun ab ↦ ab.1 ≠ 0), b ab.1 * a ab.2 := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
        dsimp only [a]
        rw [treeReturnProb_renewal (by omega) hr1, Finset.sum_mul]
        refine Finset.sum_bij (fun k _ ↦ (k, r - k)) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_filter, Finset.mem_antidiagonal]
          omega
        · intro k₁ _ k₂ _ heq
          exact (Prod.mk.inj heq).1
        · intro ab hab
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hab
          exact ⟨ab.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext rfl (by dsimp only; omega)⟩
        · intro k hk
          have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
          dsimp only [b, a]
          have hpow : w ^ r = w ^ k * w ^ (r - k) := by rw [← pow_add, Nat.add_sub_of_le hkr]
          rw [hpow]
          ring
      have hsum_ico :
          (∑ r ∈ Finset.Ico 1 (M + 1), a r) ≤ (∑ k ∈ Finset.range (M + 1), b k) * A := by
        rw [Finset.sum_congr rfl hren_term]
        have hdisj : ((Finset.Ico 1 (M + 1) : Set ℕ)).PairwiseDisjoint
            (fun r ↦ (Finset.antidiagonal r).filter (fun ab ↦ ab.1 ≠ 0)) := by
          intro r₁ hr₁ r₂ hr₂ hne
          refine Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_
          exact disjoint_antidiagonal_on hr₁ hr₂ hne
        rw [← Finset.sum_biUnion hdisj, Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun ab _ _ ↦ mul_nonneg (hb_nonneg ab.1) (ha_nonneg ab.2))
        intro ab hab
        rw [Finset.mem_biUnion] at hab
        rcases hab with ⟨r, hr, habr⟩
        rw [Finset.mem_Ico] at hr
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at habr
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun r _ ↦ ha_nonneg r
      have hB_le : (∑ k ∈ Finset.range (M + 1), b k) * A ≤ (1 - alpha D) * A :=
        mul_le_mul_of_nonneg_right (hb_sum_le (M + 1)) hA_nonneg
      have hlin : alpha D * A ≤ 1 := by linarith
      have hα_pos : 0 < alpha D := alpha_pos hD
      exact le_of_mul_le_mul_left (by rw [mul_inv_cancel₀ hα_pos.ne']; exact hlin) hα_pos
  have hsum_a : Summable a := summable_of_sum_range_le ha_nonneg hA_le
  refine hsum_a.congr fun r ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (treeReturnProb_nonneg D r), abs_pow]

/-- Renewal identity $U(z) = (1 - F(z))^{-1}$ for `3 ≤ D` and `|z| ≤ (rho D)⁻¹`. -/
theorem treeReturnGF_eq_inv_one_sub {D : ℕ} (hD : 3 ≤ D) {z : ℝ} (hz : |z| ≤ (rho D)⁻¹) :
    treeReturnGF D z = (1 - treeFirstReturnGF D z)⁻¹ := by
  let a : ℕ → ℝ := fun r ↦ treeReturnProb D r * z ^ r
  let b : ℕ → ℝ := fun r ↦ treeFirstReturnProb D r * z ^ r
  have ha_norm : Summable (fun r ↦ ‖a r‖) := summable_norm_treeReturnProb_mul_pow hD hz
  have hb_norm : Summable (fun r ↦ ‖b r‖) := by
    refine ha_norm.of_nonneg_of_le (fun r ↦ norm_nonneg _) fun r ↦ ?_
    dsimp only [a, b]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (treeFirstReturnProb_nonneg D r), abs_of_nonneg (treeReturnProb_nonneg D r)]
    exact mul_le_mul_of_nonneg_right (treeFirstReturnProb_le_treeReturnProb D r) (abs_nonneg _)
  have ha_sum : Summable a := ha_norm.of_norm
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hb_norm ha_norm
  have hanti : ∀ r : ℕ,
      (∑ kl ∈ Finset.antidiagonal r, b kl.1 * a kl.2) = if r = 0 then 0 else a r := by
    intro r
    cases r with
    | zero =>
      have ha0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
      simp [ha0, b]
    | succ m =>
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc (Nat.succ_ne_zero m))]
      dsimp only [a]
      rw [treeReturnProb_renewal (by omega) (Nat.succ_pos m), Finset.sum_mul]
      have hfilt :
          (∑ kl ∈ Finset.antidiagonal (m + 1), b kl.1 * (treeReturnProb D kl.2 * z ^ kl.2)) =
            ∑ kl ∈ (Finset.antidiagonal (m + 1)).filter (fun kl ↦ kl.1 ≠ 0),
              b kl.1 * (treeReturnProb D kl.2 * z ^ kl.2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun kl _ ↦ ?_
        by_cases h0 : kl.1 ≠ 0
        · simp [h0]
        · simp [b, not_ne_iff.mp h0]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun k _ ↦ (k, m + 1 - k)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        omega
      · intro k₁ _ k₂ _ heq
        exact (Prod.mk.inj heq).1
      · intro kl hkl
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hkl
        exact ⟨kl.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext rfl (by dsimp only; omega)⟩
      · intro k hk
        have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
        dsimp only [b]
        have hpow : z ^ (m + 1) = z ^ k * z ^ (m + 1 - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkm]
        rw [hpow]
        ring
  simp_rw [hanti] at hcauchy
  have hshift_sum : (∑' r : ℕ, if r = 0 then (0 : ℝ) else a r) = (∑' r, a r) - 1 := by
    have hsum_ite : Summable (fun r : ℕ ↦ if r = 0 then (0 : ℝ) else a r) := by
      rw [← _root_.summable_nat_add_iff 1]
      simpa using (_root_.summable_nat_add_iff 1).mpr ha_sum
    rw [hsum_ite.tsum_eq_zero_add, ha_sum.tsum_eq_zero_add]
    simp [a]
  rw [hshift_sum, ← treeFirstReturnGF_def, ← treeReturnGF_def] at hcauchy
  have h1F_pos : 0 < 1 - treeFirstReturnGF D z := by
    have habs_le : treeFirstReturnGF D z ≤ treeFirstReturnGF D |z| := by
      rw [treeFirstReturnGF_def, treeFirstReturnGF_def]
      refine hb_norm.of_norm.tsum_le_tsum (fun r ↦ ?_) ?_
      · refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_nonneg (treeFirstReturnProb_nonneg D r), abs_pow]
      · refine hb_norm.congr fun r ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (treeFirstReturnProb_nonneg D r), abs_pow]
    have hGF_abs_le : treeFirstReturnGF D |z| ≤ 1 - alpha D := by
      have hz_abs : |(|z|)| ≤ (rho D)⁻¹ := by rwa [abs_abs]
      have h1 := hasSum_treeFirstReturnProb_mul_pow hD hz_abs
      have h2 := hasSum_treeFirstReturnProb_mul_inv_rho_pow hD
      rw [treeFirstReturnGF_eq hD hz_abs, ← h1.tsum_eq, ← h2.tsum_eq]
      exact h1.summable.tsum_le_tsum
        (fun r ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz r)
          (treeFirstReturnProb_nonneg D r))
        h2.summable
    linarith [alpha_pos hD]
  have hmul_one : (1 - treeFirstReturnGF D z) * treeReturnGF D z = 1 := by linarith
  exact eq_inv_of_mul_eq_one_right hmul_one

/-- Closed-form formula for the return generating function
$U(z) = \frac{2(D - 1)}{(D - 2) + D \sqrt{1 - \rho^2 z^2}}$ for $3 \le D$ and $|z| \le \rho^{-1}$.
-/
theorem treeReturnGF_eq {D : ℕ} (hD : 3 ≤ D) {z : ℝ} (hz : |z| ≤ (rho D)⁻¹) :
    treeReturnGF D z =
      2 * ((D : ℝ) - 1) / ((D : ℝ) - 2 + (D : ℝ) * Real.sqrt (1 - rho D ^ 2 * z ^ 2)) := by
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hDm1 : (D : ℝ) - 1 ≠ 0 := by linarith
  rw [treeReturnGF_eq_inv_one_sub hD hz, treeFirstReturnGF_eq hD hz]
  have h1F :
      1 - ((D : ℝ) / (2 * ((D : ℝ) - 1))) * (1 - Real.sqrt (1 - rho D ^ 2 * z ^ 2)) =
        ((D : ℝ) - 2 + (D : ℝ) * Real.sqrt (1 - rho D ^ 2 * z ^ 2)) /
          (2 * ((D : ℝ) - 1)) := by
    field_simp [hDm1]
    ring
  rw [h1F, inv_div]

/-- Exact power-series `HasSum` for `treeReturnProb D r * z ^ r` for `3 ≤ D` and
`|z| ≤ (rho D)⁻¹`. -/
theorem hasSum_treeReturnProb_mul_pow {D : ℕ} (hD : 3 ≤ D) {z : ℝ} (hz : |z| ≤ (rho D)⁻¹) :
    HasSum (fun r : ℕ ↦ treeReturnProb D r * z ^ r)
      (2 * ((D : ℝ) - 1) / ((D : ℝ) - 2 + (D : ℝ) * Real.sqrt (1 - rho D ^ 2 * z ^ 2))) := by
  have hsum := (summable_norm_treeReturnProb_mul_pow hD hz).of_norm
  rw [← treeReturnGF_eq hD hz, treeReturnGF_def]
  exact hsum.hasSum

/-- Rationalized generating function identity
$U(z) = \frac{D \sqrt{1 - \rho^2 z^2} - (D - 2)}{2 (1 - z^2)}$ for $3 \le D$, $|z| \le \rho^{-1}$,
and $z^2 \ne 1$. -/
theorem treeReturnGF_eq_rat {D : ℕ} (hD : 3 ≤ D) {z : ℝ} (hz : |z| ≤ (rho D)⁻¹)
    (hz1 : z ^ 2 ≠ 1) :
    treeReturnGF D z =
      ((D : ℝ) * Real.sqrt (1 - rho D ^ 2 * z ^ 2) - ((D : ℝ) - 2)) / (2 * (1 - z ^ 2)) := by
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := by linarith
  have hw1 : rho D ^ 2 * z ^ 2 ≤ 1 := rho_sq_mul_sq_le_one hD hz
  have hs_nonneg : 0 ≤ Real.sqrt (1 - rho D ^ 2 * z ^ 2) := Real.sqrt_nonneg _
  have hden_pos : 0 < (D : ℝ) - 2 + (D : ℝ) * Real.sqrt (1 - rho D ^ 2 * z ^ 2) := by
    nlinarith
  have h1z : 2 * (1 - z ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hz1.symm)
  rw [treeReturnGF_eq hD hz, div_eq_div_iff hden_pos.ne' h1z]
  have hsq : (Real.sqrt (1 - rho D ^ 2 * z ^ 2)) ^ 2 = 1 - rho D ^ 2 * z ^ 2 :=
    Real.sq_sqrt (by linarith)
  set s := Real.sqrt (1 - rho D ^ 2 * z ^ 2)
  calc 2 * ((D : ℝ) - 1) * (2 * (1 - z ^ 2))
      = 4 * ((D : ℝ) - 1) - 4 * ((D : ℝ) - 1) * z ^ 2 := by ring
    _ = 4 * ((D : ℝ) - 1) - (D : ℝ) ^ 2 * (rho D ^ 2 * z ^ 2) := by
          rw [rho_sq_eq (by omega)]
          field_simp [hD0]
    _ = (D : ℝ) ^ 2 * (1 - rho D ^ 2 * z ^ 2) - ((D : ℝ) - 2) ^ 2 := by ring
    _ = (D : ℝ) ^ 2 * s ^ 2 - ((D : ℝ) - 2) ^ 2 := by rw [← hsq]
    _ = ((D : ℝ) * s - ((D : ℝ) - 2)) * ((D : ℝ) - 2 + (D : ℝ) * s) := by ring

private lemma even_renewal_treeReturnProb {D : ℕ} (hD : 1 ≤ D) {n : ℕ} (hn : 1 ≤ n) :
    treeReturnProb D (2 * n) =
      ∑ k ∈ Finset.Icc 1 n, treeFirstReturnProb D (2 * k) * treeReturnProb D (2 * (n - k)) := by
  rw [treeReturnProb_renewal hD (by omega : 1 ≤ 2 * n)]
  have hfilt :
      (∑ r ∈ Finset.Icc 1 (2 * n), treeFirstReturnProb D r * treeReturnProb D (2 * n - r)) =
        ∑ r ∈ (Finset.Icc 1 (2 * n)).filter Even,
          treeFirstReturnProb D r * treeReturnProb D (2 * n - r) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases he : Even r
    · simp [he]
    · simp [he, treeFirstReturnProb_odd (Nat.not_even_iff_odd.mp he)]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun k _ ↦ 2 * k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, even_two_mul k⟩
  · intro k₁ _ k₂ _ heq
    omega
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨k, hk⟩ := hr.2
    exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [show 2 * n - 2 * k = 2 * (n - k) by omega]

private lemma sum_firstReturn_mul_firstReturn_two_mul {D : ℕ} (hD : 2 ≤ D) (m : ℕ) :
    ((D : ℝ) - 1) *
        (∑ k ∈ Finset.Icc 1 (m + 1),
          treeFirstReturnProb D (2 * k) * treeFirstReturnProb D (2 * (m + 2 - k))) =
      (D : ℝ) * treeFirstReturnProb D (2 * (m + 2)) := by
  have h2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hDm1 : (D : ℝ) - 1 ≠ 0 := by linarith
  have hbij :
      (∑ k ∈ Finset.Icc 1 (m + 1),
        treeFirstReturnProb D (2 * k) * treeFirstReturnProb D (2 * (m + 2 - k))) =
      ((D : ℝ) / (2 * ((D : ℝ) - 1))) ^ 2 * rho D ^ (2 * (m + 2)) *
        ∑ ij ∈ Finset.antidiagonal (m + 2), treeCatalanCoeff ij.1 * treeCatalanCoeff ij.2 := by
    have hfilt :
        (∑ ij ∈ Finset.antidiagonal (m + 2), treeCatalanCoeff ij.1 * treeCatalanCoeff ij.2) =
          ∑ ij ∈ (Finset.antidiagonal (m + 2)).filter (fun ij ↦ ij.1 ≠ 0 ∧ ij.2 ≠ 0),
            treeCatalanCoeff ij.1 * treeCatalanCoeff ij.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      by_cases h : ij.1 ≠ 0 ∧ ij.2 ≠ 0
      · simp [h]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
        rcases not_and_or.mp h with h1 | h2
        · simp [not_ne_iff.mp h1]
        · simp [not_ne_iff.mp h2]
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k, m + 2 - k)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      omega
    · intro k₁ _ k₂ _ heq
      exact (Prod.mk.inj heq).1
    · intro ij hij
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
      exact ⟨ij.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext rfl (by dsimp only; omega)⟩
    · intro k hk
      have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
      rw [treeFirstReturnProb_two_mul hD k, treeFirstReturnProb_two_mul hD (m + 2 - k)]
      have hpow : rho D ^ (2 * k) * rho D ^ (2 * (m + 2 - k)) = rho D ^ (2 * (m + 2)) := by
        rw [← pow_add, show 2 * k + 2 * (m + 2 - k) = 2 * (m + 2) by omega]
      calc ((D : ℝ) / (2 * ((D : ℝ) - 1))) * treeCatalanCoeff k * rho D ^ (2 * k) *
              (((D : ℝ) / (2 * ((D : ℝ) - 1))) * treeCatalanCoeff (m + 2 - k) *
                rho D ^ (2 * (m + 2 - k)))
          = ((D : ℝ) / (2 * ((D : ℝ) - 1))) ^ 2 *
              (rho D ^ (2 * k) * rho D ^ (2 * (m + 2 - k))) *
              (treeCatalanCoeff k * treeCatalanCoeff (m + 2 - k)) := by ring
        _ = ((D : ℝ) / (2 * ((D : ℝ) - 1))) ^ 2 * rho D ^ (2 * (m + 2)) *
              (treeCatalanCoeff k * treeCatalanCoeff (m + 2 - k)) := by rw [hpow]
  rw [hbij, sum_antidiagonal_treeCatalanCoeff_add_two m, treeFirstReturnProb_two_mul hD (m + 2)]
  field_simp [hDm1]

private lemma treeReturnProb_two_mul_diff_eq_neg_mul_firstReturn {D : ℕ} (hD : 2 ≤ D) :
    ∀ n : ℕ, treeReturnProb D (2 * (n + 1)) - treeReturnProb D (2 * n) =
      -((D : ℝ) - 1) * treeFirstReturnProb D (2 * (n + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
    have hD0 : (D : ℝ) ≠ 0 := by linarith
    have hDm1 : (D : ℝ) - 1 ≠ 0 := by linarith
    cases n with
    | zero =>
      rw [even_renewal_treeReturnProb (by omega) (le_refl 1), Finset.Icc_self,
        Finset.sum_singleton, Nat.sub_self, mul_zero, treeReturnProb_zero, mul_one]
      have hf2 : treeFirstReturnProb D 2 = 1 / (D : ℝ) := by
        have h := treeFirstReturnProb_two_mul hD 1
        rw [treeCatalanCoeff_succ, catalan_zero, pow_zero, mul_one, mul_one,
          rho_sq_eq (by omega)] at h
        rw [show (2 : ℕ) = 2 * 1 by rfl, h]
        field_simp [hD0, hDm1]
        ring
      rw [show 2 * (0 + 1) = 2 by rfl, hf2]
      field_simp [hD0]
      ring
    | succ m =>
      have hu_succ := even_renewal_treeReturnProb (D := D) (by omega) (by omega : 1 ≤ m + 2)
      have hu_curr := even_renewal_treeReturnProb (D := D) (by omega) (by omega : 1 ≤ m + 1)
      have hicc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hicc, Finset.sum_insert (by simp), Nat.sub_self, mul_zero, treeReturnProb_zero,
        mul_one] at hu_succ
      rw [hu_succ, hu_curr]
      have hdiff_sum :
          (∑ x ∈ Finset.Icc 1 (m + 1),
              treeFirstReturnProb D (2 * x) * treeReturnProb D (2 * (m + 2 - x))) -
            (∑ x ∈ Finset.Icc 1 (m + 1),
              treeFirstReturnProb D (2 * x) * treeReturnProb D (2 * (m + 1 - x))) =
          -((D : ℝ) - 1) *
            ∑ x ∈ Finset.Icc 1 (m + 1),
              treeFirstReturnProb D (2 * x) * treeFirstReturnProb D (2 * (m + 2 - x)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxm : x ≤ m + 1 := (Finset.mem_Icc.mp hx).2
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
        have hsub : m + 2 - x = (m + 1 - x) + 1 := by omega
        rw [hsub, ← mul_sub, ih (m + 1 - x) (by omega)]
        ring
      linarith [sum_firstReturn_mul_firstReturn_two_mul hD m]

/-- Exact one-step telescoping difference of even-time tree return probabilities (`2 ≤ D`):
$t_{2n} - t_{2(n + 1)} = \frac{D}{2} c_{n + 1} \rho^{2(n + 1)}$. -/
theorem treeReturnProb_two_mul_sub_succ {D : ℕ} (hD : 2 ≤ D) (n : ℕ) :
    treeReturnProb D (2 * n) - treeReturnProb D (2 * (n + 1)) =
      ((D : ℝ) / 2) * treeCatalanCoeff (n + 1) * rho D ^ (2 * (n + 1)) := by
  have h2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hDm1 : (D : ℝ) - 1 ≠ 0 := by linarith
  have hdiff := treeReturnProb_two_mul_diff_eq_neg_mul_firstReturn hD n
  have hf := treeFirstReturnProb_two_mul hD (n + 1)
  have hsub : treeReturnProb D (2 * n) - treeReturnProb D (2 * (n + 1)) =
      ((D : ℝ) - 1) * treeFirstReturnProb D (2 * (n + 1)) := by linarith
  rw [hsub, hf]
  field_simp [hDm1]

/-- Exact `HasSum` geometric-Catalan tail representation of `treeReturnProb D (2 * n)` (`3 ≤ D`).
-/
theorem hasSum_treeReturnProb_two_mul_tail {D : ℕ} (hD : 3 ≤ D) (n : ℕ) :
    HasSum (fun j : ℕ ↦ ((D : ℝ) / 2) * (treeCatalanCoeff (n + 1 + j) * rho D ^ (2 * (n + 1 + j))))
      (treeReturnProb D (2 * n)) := by
  have htele : ∀ M : ℕ,
      (∑ j ∈ Finset.range M,
          ((D : ℝ) / 2) * (treeCatalanCoeff (n + 1 + j) * rho D ^ (2 * (n + 1 + j)))) =
        treeReturnProb D (2 * n) - treeReturnProb D (2 * (n + M)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show n + 1 + M = (n + M) + 1 by omega, ← mul_assoc,
        ← treeReturnProb_two_mul_sub_succ (by omega) (n + M)]
      ring
  have hsum_ret : Summable (treeReturnProb D) := by
    simpa using (hasSum_treeReturnProb_mul_pow hD (abs_one_le_inv_rho hD)).summable
  have htend_zero : Tendsto (fun M : ℕ ↦ treeReturnProb D (2 * (n + M))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ 2 * (n + M)) atTop atTop := by
      simpa only [Nat.add_comm] using
        (tendsto_add_atTop_nat n).const_mul_atTop' (by decide : 0 < 2)
    exact hsum_ret.tendsto_atTop_zero.comp h1
  have hnonneg : ∀ j : ℕ,
      0 ≤ ((D : ℝ) / 2) * (treeCatalanCoeff (n + 1 + j) * rho D ^ (2 * (n + 1 + j))) := fun j ↦
    mul_nonneg (by positivity)
      (mul_nonneg (treeCatalanCoeff_nonneg _) (pow_nonneg (rho_pos hD).le _))
  have hsum_tail :
      Summable (fun j : ℕ ↦
        ((D : ℝ) / 2) * (treeCatalanCoeff (n + 1 + j) * rho D ^ (2 * (n + 1 + j)))) := by
    refine summable_of_sum_range_le hnonneg (c := treeReturnProb D (2 * n)) fun M ↦ ?_
    rw [htele M]
    linarith [treeReturnProb_nonneg D (2 * (n + M))]
  rw [hsum_tail.hasSum_iff_tendsto_nat]
  simp_rw [htele]
  simpa using tendsto_const_nhds.sub htend_zero

/-- Exact geometric-Catalan tail formula $t_{2n} = \frac{D}{2} \sum_{j > n} c_j \rho^{2j}$ for
$3 \le D$ and all $n \in \mathbb{N}$. -/
theorem treeReturnProb_two_mul_eq_tsum {D : ℕ} (hD : 3 ≤ D) (n : ℕ) :
    treeReturnProb D (2 * n) =
      ((D : ℝ) / 2) * ∑' j : ℕ, treeCatalanCoeff (n + 1 + j) * rho D ^ (2 * (n + 1 + j)) := by
  rw [← tsum_mul_left]
  exact (hasSum_treeReturnProb_two_mul_tail hD n).tsum_eq.symm

end GeneratingFunctions

end Papers.arxiv_2609_35213
