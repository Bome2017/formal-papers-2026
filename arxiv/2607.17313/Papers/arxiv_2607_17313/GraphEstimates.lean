module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Aleotti, Davide Bianchi, Florian
   Bossmann, Marco Donatelli, Pietro Maurino, "Iterated graph Laplacian for image restoration
   problems", arXiv:2607.17313, https://arxiv.org/abs/2607.17313. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17313.GraphLaplacian

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dimension-Free Graph and Regularizer Estimates (`arXiv:2607.17313v1`, Subsection 2.1)

Dimension-free uniform operator bounds and reference-image Lipschitz bounds for the Gaussian
graph Laplacian $\Delta_z$ and regularizer $\mathcal{R}_z^q$ (Lemma 2.2 and Corollary 2.3),
together with their Manhattan pixel-grid specializations.

## Main declarations

- **Constants**: `Papers.arxiv_2607_17313.laplacianLip`,
  `Papers.arxiv_2607_17313.regGuideConst`.
- **Lemma 2.2**:
  `Papers.arxiv_2607_17313.normQ_gaussianLaplacian_le`,
  `Papers.arxiv_2607_17313.normInfty_gaussianLaplacian_le`,
  `Papers.arxiv_2607_17313.normQ_gaussianLaplacian_sub_le`,
  `Papers.arxiv_2607_17313.normInfty_gaussianLaplacian_sub_le`.
- **Corollary 2.3**:
  `Papers.arxiv_2607_17313.graphReg_le_of_degree`,
  `Papers.arxiv_2607_17313.abs_graphReg_sub_le`,
  `Papers.arxiv_2607_17313.tendsto_graphReg`.
- **Manhattan-grid specializations**:
  `Papers.arxiv_2607_17313.normQ_gaussianLaplacian_manhattan_le`,
  `Papers.arxiv_2607_17313.normQ_gaussianLaplacian_sub_manhattan_le`,
  `Papers.arxiv_2607_17313.graphReg_manhattan_le`,
  `Papers.arxiv_2607_17313.abs_graphReg_sub_manhattan_le`.

## Source correspondence

Corresponds to `iterated_graph_Laplacian.tex` Subsection 2.1: Lemma 2.2 (`\label{lem:graph-bounds}`:
`\label{eq:Delta-uniform-bound}`) and Corollary 2.3
(`\label{cor:R-bounds}`: `\label{eq:R-uniform-bound}`).

## Formalization Notes

None. The uniform and Lipschitz bounds in `Lemma 2.2` and
`Corollary 2.3` hold without requiring $0 < B_{\mathrm{c}}$ or $q \le 2$;
unnecessary hypotheses are omitted to avoid unused propositional binders.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2607_17313

/-! ### Dimension-Free Graph and Regularizer Estimates (Lemma 2.2 & Corollary 2.3) -/

section GraphEstimates

/-- Dimension-free Lipschitz constant
$L_\Delta = \frac{4 d_R}{\sigma}\sqrt{\frac{2}{\mathrm{e}}}$. -/
noncomputable def laplacianLip (dR : ℕ) (σ : ℝ) : ℝ :=
  (4 * (dR : ℝ) / σ) * Real.sqrt (2 / Real.exp 1)

/-- Definitional expansion of `laplacianLip`. -/
lemma laplacianLip_def (dR : ℕ) (σ : ℝ) :
    laplacianLip dR σ = (4 * (dR : ℝ) / σ) * Real.sqrt (2 / Real.exp 1) := rfl

/-- Nonnegativity of `laplacianLip` when $0 \le \sigma$. -/
lemma laplacianLip_nonneg (dR : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ laplacianLip dR σ :=
  mul_nonneg (div_nonneg (by positivity) hσ) (Real.sqrt_nonneg _)

/-- Dimension-free constant $C_{R, q} = 2 (2 d_R)^{q - 1} L_\Delta$. -/
noncomputable def regGuideConst (dR : ℕ) (σ q : ℝ) : ℝ :=
  2 * (2 * (dR : ℝ)) ^ (q - 1) * laplacianLip dR σ

/-- Definitional expansion of `regGuideConst`. -/
lemma regGuideConst_def (dR : ℕ) (σ q : ℝ) :
    regGuideConst dR σ q = 2 * (2 * (dR : ℝ)) ^ (q - 1) * laplacianLip dR σ := rfl

/-- Nonnegativity of `regGuideConst` when $0 \le \sigma$. -/
lemma regGuideConst_nonneg (dR : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (q : ℝ) :
    0 ≤ regGuideConst dR σ q :=
  mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
    (laplacianLip_nonneg dR hσ)

private lemma abs_mul_exp_neg_sq_le (u : ℝ) :
    |u| * Real.exp (-(u ^ 2)) ≤ Real.sqrt (1 / (2 * Real.exp 1)) := by
  have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp2 : 0 < Real.exp (2 * u ^ 2) := Real.exp_pos _
  have hlin : 2 * u ^ 2 ≤ Real.exp (2 * u ^ 2 - 1) := by
    have h := Real.add_one_le_exp (2 * u ^ 2 - 1); linarith
  rw [Real.exp_sub] at hlin
  have hmul : 2 * u ^ 2 * Real.exp 1 ≤ Real.exp (2 * u ^ 2) := (le_div_iff₀ hexp1).mp hlin
  have hsq : (|u| * Real.exp (-(u ^ 2))) ^ 2 ≤ 1 / (2 * Real.exp 1) := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_neg, Real.exp_neg,
      ← div_eq_mul_inv, div_le_div_iff₀ hexp2 (mul_pos two_pos hexp1)]
    linarith
  rw [← Real.sqrt_sq (mul_nonneg (abs_nonneg u) (Real.exp_pos _).le)]
  exact Real.sqrt_le_sqrt hsq

private lemma exp_neg_sq_div_lipschitz {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    |Real.exp (-(a ^ 2) / σ ^ 2) - Real.exp (-(b ^ 2) / σ ^ 2)| ≤
      (1 / σ) * Real.sqrt (2 / Real.exp 1) * |a - b| := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ 2) / σ ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.exp (-(t ^ 2) / σ ^ 2) * (-(2 * t) / σ ^ 2)) t := by
    intro t
    have hinner : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / σ ^ 2) (-(2 * t ^ 1) / σ ^ 2) t :=
      ((hasDerivAt_pow 2 t).neg).div_const (σ ^ 2)
    rw [pow_one] at hinner; exact hinner.exp
  have hbound : ∀ t ∈ (Set.univ : Set ℝ),
      ‖deriv f t‖ ≤ (1 / σ) * Real.sqrt (2 / Real.exp 1) := by
    intro t _
    rw [(hderiv t).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
      abs_neg, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hσ)]
    have hexp_eq : Real.exp (-(t ^ 2) / σ ^ 2) = Real.exp (-((t / σ) ^ 2)) := by congr 1; ring
    have hsqrt_eq : (2 / σ) * Real.sqrt (1 / (2 * Real.exp 1)) =
        (1 / σ) * Real.sqrt (2 / Real.exp 1) := by
      have hsq : ((2 / σ) * Real.sqrt (1 / (2 * Real.exp 1))) ^ 2 =
          ((1 / σ) * Real.sqrt (2 / Real.exp 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
      rw [← Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _)), hsq,
        Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
    calc Real.exp (-(t ^ 2) / σ ^ 2) * (2 * |t| / σ ^ 2)
        = (2 / σ) * (|t / σ| * Real.exp (-((t / σ) ^ 2))) := by
          rw [hexp_eq, abs_div, abs_of_pos hσ]; ring
      _ ≤ (2 / σ) * Real.sqrt (1 / (2 * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left (abs_mul_exp_neg_sq_le (t / σ)) (by positivity)
      _ = (1 / σ) * Real.sqrt (2 / Real.exp 1) := hsqrt_eq
  simpa only [Real.norm_eq_abs, f] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hderiv t).differentiableAt) hbound (Set.mem_univ b) (Set.mem_univ a)

private lemma abs_min_sub_min_le (r s Bc : ℝ) : |min r Bc - min s Bc| ≤ |r - s| := by
  rcases le_total r Bc with hr | hr <;> rcases le_total s Bc with hs | hs
  · rw [min_eq_left hr, min_eq_left hs]
  · rw [min_eq_left hr, min_eq_right hs, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right hr, min_eq_left hs, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right hr, min_eq_right hs, sub_self, abs_zero]; exact abs_nonneg _

private lemma abs_gaussianWeight_sub_normInfty_le {P : Type*} [Fintype P] [Nonempty P]
    (G : SimpleGraph P) (Bc : ℝ) {σ : ℝ} (hσ : 0 < σ) (x z : P → ℝ) {i j : P}
    (hadj : G.Adj i j) :
    |gaussianWeight G Bc σ x i j - gaussianWeight G Bc σ z i j| ≤
      (2 / σ) * Real.sqrt (2 / Real.exp 1) * normInfty (x - z) := by
  rw [gaussianWeight_of_adj Bc σ x hadj, gaussianWeight_of_adj Bc σ z hadj]
  have h1 := exp_neg_sq_div_lipschitz hσ (contrastCap Bc (x i) (x j)) (contrastCap Bc (z i) (z j))
  have h2 : |contrastCap Bc (x i) (x j) - contrastCap Bc (z i) (z j)| ≤
      2 * normInfty (x - z) := by
    have hi := abs_apply_le_normInfty (x - z) i; have hj := abs_apply_le_normInfty (x - z) j
    simp only [Pi.sub_apply] at hi hj
    calc |contrastCap Bc (x i) (x j) - contrastCap Bc (z i) (z j)|
        ≤ |(|x i - x j|) - (|z i - z j|)| := abs_min_sub_min_le _ _ Bc
      _ ≤ |(x i - x j) - (z i - z j)| := abs_abs_sub_abs_le _ _
      _ = |(x i - z i) - (x j - z j)| := by congr 1; ring
      _ ≤ |x i - z i| + |x j - z j| := abs_sub _ _
      _ ≤ 2 * normInfty (x - z) := by linarith
  calc |Real.exp (-(contrastCap Bc (x i) (x j)) ^ 2 / σ ^ 2) -
          Real.exp (-(contrastCap Bc (z i) (z j)) ^ 2 / σ ^ 2)|
      ≤ (1 / σ) * Real.sqrt (2 / Real.exp 1) *
          |contrastCap Bc (x i) (x j) - contrastCap Bc (z i) (z j)| := h1
    _ ≤ (1 / σ) * Real.sqrt (2 / Real.exp 1) * (2 * normInfty (x - z)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    _ = (2 / σ) * Real.sqrt (2 / Real.exp 1) * normInfty (x - z) := by ring

private lemma sum_neighbor_laplacian_eq {P : Type*} [Fintype P] (G : SimpleGraph P)
    [G.LocallyFinite] {c : P → P → ℝ} (hsupp : ∀ i j, ¬ G.Adj i j → c i j = 0)
    (u : P → ℝ) (i : P) :
    graphLaplacian c u i = ∑ j ∈ G.neighborFinset i, c i j * (u i - u j) := by
  rw [graphLaplacian_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  rw [SimpleGraph.mem_neighborFinset] at hj; rw [hsupp i j hj, zero_mul]

private lemma normInfty_graphLaplacian_le_of_bound {P : Type*} [Fintype P] [Nonempty P]
    (G : SimpleGraph P) [G.LocallyFinite] {dR : ℕ}
    (hd : ∀ i, (G.neighborFinset i).card ≤ dR) {c : P → P → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsupp : ∀ i j, ¬ G.Adj i j → c i j = 0) (hbnd : ∀ i j, G.Adj i j → |c i j| ≤ M)
    (u : P → ℝ) :
    normInfty (graphLaplacian c u) ≤ 2 * (dR : ℝ) * M * normInfty u := by
  rw [normInfty_le_iff]; intro i; rw [sum_neighbor_laplacian_eq G hsupp u i]
  calc |∑ j ∈ G.neighborFinset i, c i j * (u i - u j)|
      ≤ ∑ j ∈ G.neighborFinset i, |c i j * (u i - u j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ G.neighborFinset i, M * (2 * normInfty u) := Finset.sum_le_sum fun j hj ↦ by
        rw [abs_mul]
        refine mul_le_mul (hbnd i j ((G.mem_neighborFinset i j).mp hj)) ?_ (abs_nonneg _) hM
        calc |u i - u j| ≤ |u i| + |u j| := abs_sub _ _
          _ ≤ normInfty u + normInfty u :=
              add_le_add (abs_apply_le_normInfty u i) (abs_apply_le_normInfty u j)
          _ = 2 * normInfty u := by ring
    _ = ((G.neighborFinset i).card : ℝ) * (M * (2 * normInfty u)) := by simp
    _ ≤ (dR : ℝ) * (M * (2 * normInfty u)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd i))
          (mul_nonneg hM (mul_nonneg two_pos.le (normInfty_nonneg u)))
    _ = 2 * (dR : ℝ) * M * normInfty u := by ring

private lemma sum_adj_rpow_le {P : Type*} [Fintype P] (G : SimpleGraph P) [G.LocallyFinite]
    {dR : ℕ} (hd : ∀ i, (G.neighborFinset i).card ≤ dR) {q : ℝ} (hq : 1 ≤ q) (u : P → ℝ) :
    ∑ i : P, (∑ j ∈ G.neighborFinset i, |u j|) ^ q ≤ (dR : ℝ) ^ q * ∑ j : P, |u j| ^ q := by
  classical
  have hrow : ∀ i : P, (∑ j ∈ G.neighborFinset i, |u j|) ^ q ≤
      (dR : ℝ) ^ (q - 1) * ∑ j ∈ G.neighborFinset i, |u j| ^ q := fun i ↦
    (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (G.neighborFinset i)
      (f := fun j ↦ |u j|) hq fun _ _ ↦ abs_nonneg _).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (hd i)) (sub_nonneg.mpr hq))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
  have hswap : ∑ i : P, ∑ j ∈ G.neighborFinset i, |u j| ^ q ≤ (dR : ℝ) * ∑ j : P, |u j| ^ q := by
    have hrew : ∀ i : P, ∑ j ∈ G.neighborFinset i, |u j| ^ q =
        ∑ j : P, if G.Adj i j then |u j| ^ q else 0 := fun i ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext j; simp
    simp_rw [hrew]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hset : Finset.univ.filter (fun i : P ↦ G.Adj i j) = G.neighborFinset j := by
      ext i; simp [SimpleGraph.adj_comm]
    rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd j)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hd_pow : (dR : ℝ) ^ (q - 1) * (dR : ℝ) = (dR : ℝ) ^ q := by
    rcases Nat.eq_zero_or_pos dR with rfl | hdpos
    · simp [(zero_lt_one.trans_le hq).ne']
    · nth_rw 2 [← Real.rpow_one (dR : ℝ)]
      rw [← Real.rpow_add (Nat.cast_pos.mpr hdpos), sub_add_cancel]
  calc ∑ i : P, (∑ j ∈ G.neighborFinset i, |u j|) ^ q
      ≤ ∑ i : P, (dR : ℝ) ^ (q - 1) * ∑ j ∈ G.neighborFinset i, |u j| ^ q :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (dR : ℝ) ^ (q - 1) * ∑ i : P, ∑ j ∈ G.neighborFinset i, |u j| ^ q := by
        rw [← Finset.mul_sum]
    _ ≤ (dR : ℝ) ^ (q - 1) * ((dR : ℝ) * ∑ j : P, |u j| ^ q) :=
        mul_le_mul_of_nonneg_left hswap (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (dR : ℝ) ^ q * ∑ j : P, |u j| ^ q := by rw [← mul_assoc, hd_pow]

private lemma normQ_le_mul_of_sum_rpow_le {P : Type*} [Fintype P] {q C : ℝ} (hq : 1 ≤ q)
    (hC : 0 ≤ C) {v u : P → ℝ} (hsum : ∑ i : P, |v i| ^ q ≤ C ^ q * ∑ j : P, |u j| ^ q) :
    normQ q v ≤ C * normQ q u := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hpow : (normQ q v) ^ q ≤ (C * normQ q u) ^ q := by
    rw [normQ_rpow_q hq0, Real.mul_rpow hC (normQ_nonneg q u), normQ_rpow_q hq0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
  exact (Real.rpow_le_rpow_iff (normQ_nonneg q v) (mul_nonneg hC (normQ_nonneg q u)) hq0).mp hpow

private lemma normQ_graphLaplacian_le_of_bound {P : Type*} [Fintype P] (G : SimpleGraph P)
    [G.LocallyFinite] {dR : ℕ} (hd : ∀ i, (G.neighborFinset i).card ≤ dR) {c : P → P → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hsupp : ∀ i j, ¬ G.Adj i j → c i j = 0)
    (hbnd : ∀ i j, G.Adj i j → |c i j| ≤ M) {q : ℝ} (hq : 1 ≤ q) (u : P → ℝ) :
    normQ q (graphLaplacian c u) ≤ 2 * (dR : ℝ) * M * normQ q u := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let degTerm : P → ℝ := fun i ↦ (∑ j ∈ G.neighborFinset i, c i j) * u i
  let adjTerm : P → ℝ := fun i ↦ ∑ j ∈ G.neighborFinset i, c i j * u j
  have hsplit : graphLaplacian c u = degTerm + (-adjTerm) := by
    ext i; rw [Pi.add_apply, Pi.neg_apply, sum_neighbor_laplacian_eq G hsupp u i]
    simp only [degTerm, adjTerm, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdeg : normQ q degTerm ≤ (dR : ℝ) * M * normQ q u := by
    refine normQ_le_mul_of_sum_rpow_le hq (mul_nonneg (Nat.cast_nonneg _) hM) ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Real.mul_rpow (mul_nonneg (Nat.cast_nonneg _) hM) (abs_nonneg (u i))]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
    rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |∑ j ∈ G.neighborFinset i, c i j| ≤ ∑ j ∈ G.neighborFinset i, |c i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ G.neighborFinset i, M :=
          Finset.sum_le_sum fun j hj ↦ hbnd i j ((G.mem_neighborFinset i j).mp hj)
      _ = ((G.neighborFinset i).card : ℝ) * M := by simp
      _ ≤ (dR : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd i)) hM
  have hadj : normQ q adjTerm ≤ (dR : ℝ) * M * normQ q u := by
    refine normQ_le_mul_of_sum_rpow_le hq (mul_nonneg (Nat.cast_nonneg _) hM) ?_
    have hrow : ∀ i : P, |adjTerm i| ^ q ≤ M ^ q * (∑ j ∈ G.neighborFinset i, |u j|) ^ q := by
      intro i; rw [← Real.mul_rpow hM (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
      calc |∑ j ∈ G.neighborFinset i, c i j * u j|
          ≤ ∑ j ∈ G.neighborFinset i, |c i j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ G.neighborFinset i, M * |u j| := Finset.sum_le_sum fun j hj ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right
              (hbnd i j ((G.mem_neighborFinset i j).mp hj)) (abs_nonneg _)
        _ = M * ∑ j ∈ G.neighborFinset i, |u j| := by rw [← Finset.mul_sum]
    calc ∑ i : P, |adjTerm i| ^ q
        ≤ ∑ i : P, M ^ q * (∑ j ∈ G.neighborFinset i, |u j|) ^ q :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = M ^ q * ∑ i : P, (∑ j ∈ G.neighborFinset i, |u j|) ^ q := by rw [← Finset.mul_sum]
      _ ≤ M ^ q * ((dR : ℝ) ^ q * ∑ j : P, |u j| ^ q) :=
          mul_le_mul_of_nonneg_left (sum_adj_rpow_le G hd hq u) (Real.rpow_nonneg hM _)
      _ = ((dR : ℝ) * M) ^ q * ∑ j : P, |u j| ^ q := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) hM]; ring
  calc normQ q (graphLaplacian c u) = normQ q (degTerm + (-adjTerm)) := by rw [hsplit]
    _ ≤ normQ q degTerm + normQ q (-adjTerm) := normQ_add_le hq degTerm (-adjTerm)
    _ = normQ q degTerm + normQ q adjTerm := by rw [normQ_neg]
    _ ≤ (dR : ℝ) * M * normQ q u + (dR : ℝ) * M * normQ q u := add_le_add hdeg hadj
    _ = 2 * (dR : ℝ) * M * normQ q u := by ring

variable {P : Type*} [Fintype P]

/-- Uniform $\ell^q$ operator bound for the Gaussian graph Laplacian (Lemma 2.2): $\|\Delta_z
u\|_q \le 2 d_R \|u\|_q$ for $1 \le q$. -/
theorem normQ_gaussianLaplacian_le (G : SimpleGraph P) [G.LocallyFinite]
    {dR : ℕ} (hd : ∀ i, (G.neighborFinset i).card ≤ dR)
    (Bc σ : ℝ) {q : ℝ} (hq : 1 ≤ q) (z u : P → ℝ) :
    normQ q (gaussianLaplacian G Bc σ z u) ≤ 2 * (dR : ℝ) * normQ q u := by
  have h := normQ_graphLaplacian_le_of_bound G hd (c := gaussianWeight G Bc σ z) (M := 1)
    zero_le_one (fun i j hij ↦ gaussianWeight_of_not_adj Bc σ z hij)
    (fun i j _ ↦ (abs_of_nonneg (gaussianWeight_nonneg G Bc σ z i j)).trans_le
      (gaussianWeight_le_one G Bc σ z i j)) hq u
  simpa only [mul_one, gaussianLaplacian_def] using h

/-- Uniform $\ell^\infty$ operator bound for the Gaussian graph Laplacian (Lemma 2.2,
`\label{eq:Delta-uniform-bound}` at $q = \infty$):
$\|\Delta_z u\|_\infty \le 2 d_R \|u\|_\infty$. -/
theorem normInfty_gaussianLaplacian_le [Nonempty P] (G : SimpleGraph P) [G.LocallyFinite]
    {dR : ℕ} (hd : ∀ i, (G.neighborFinset i).card ≤ dR) (Bc σ : ℝ) (z u : P → ℝ) :
    normInfty (gaussianLaplacian G Bc σ z u) ≤ 2 * (dR : ℝ) * normInfty u := by
  have h := normInfty_graphLaplacian_le_of_bound G hd (c := gaussianWeight G Bc σ z) (M := 1)
    zero_le_one (fun i j hij ↦ gaussianWeight_of_not_adj Bc σ z hij)
    (fun i j _ ↦ (abs_of_nonneg (gaussianWeight_nonneg G Bc σ z i j)).trans_le
      (gaussianWeight_le_one G Bc σ z i j)) u
  simpa only [mul_one, gaussianLaplacian_def] using h

private lemma gaussianLaplacian_sub_eq_graphLaplacian (G : SimpleGraph P) (Bc σ : ℝ)
    (x z u : P → ℝ) :
    gaussianLaplacian G Bc σ x u - gaussianLaplacian G Bc σ z u =
      graphLaplacian (fun i j ↦ gaussianWeight G Bc σ x i j - gaussianWeight G Bc σ z i j) u := by
  ext i
  simp only [Pi.sub_apply, gaussianLaplacian_apply, graphLaplacian_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Reference-image $\ell^q$ Lipschitz bound for the Gaussian graph Laplacian (Lemma 2.2):
$\|(\Delta_x - \Delta_z) u\|_q \le L_\Delta \|x - z\|_\infty \|u\|_q$ for $1 \le q$. -/
theorem normQ_gaussianLaplacian_sub_le [Nonempty P] (G : SimpleGraph P) [G.LocallyFinite]
    {dR : ℕ} (hd : ∀ i, (G.neighborFinset i).card ≤ dR)
    (Bc : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : 1 ≤ q) (x z u : P → ℝ) :
    normQ q (gaussianLaplacian G Bc σ x u - gaussianLaplacian G Bc σ z u) ≤
      laplacianLip dR σ * normInfty (x - z) * normQ q u := by
  let M : ℝ := (2 / σ) * Real.sqrt (2 / Real.exp 1) * normInfty (x - z)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    (normInfty_nonneg _)
  have h := normQ_graphLaplacian_le_of_bound G hd
    (c := fun i j ↦ gaussianWeight G Bc σ x i j - gaussianWeight G Bc σ z i j) (M := M) hM
    (fun i j hij ↦ by simp [gaussianWeight_of_not_adj Bc σ _ hij])
    (fun i j hij ↦ abs_gaussianWeight_sub_normInfty_le G Bc hσ x z hij) hq u
  rw [← gaussianLaplacian_sub_eq_graphLaplacian] at h
  have hconst : 2 * (dR : ℝ) * M = laplacianLip dR σ * normInfty (x - z) := by
    rw [laplacianLip_def]; simp only [M]; ring
  rwa [hconst] at h

/-- Reference-image $\ell^\infty$ Lipschitz bound for the Gaussian graph Laplacian (Lemma 2.2,
`\label{eq:Delta-Lipschitz}` at $q = \infty$):
$\|(\Delta_x - \Delta_z) u\|_\infty \le L_\Delta \|x - z\|_\infty \|u\|_\infty$. -/
theorem normInfty_gaussianLaplacian_sub_le [Nonempty P] (G : SimpleGraph P) [G.LocallyFinite]
    {dR : ℕ} (hd : ∀ i, (G.neighborFinset i).card ≤ dR)
    (Bc : ℝ) {σ : ℝ} (hσ : 0 < σ) (x z u : P → ℝ) :
    normInfty (gaussianLaplacian G Bc σ x u - gaussianLaplacian G Bc σ z u) ≤
      laplacianLip dR σ * normInfty (x - z) * normInfty u := by
  let M : ℝ := (2 / σ) * Real.sqrt (2 / Real.exp 1) * normInfty (x - z)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    (normInfty_nonneg _)
  have h := normInfty_graphLaplacian_le_of_bound G hd
    (c := fun i j ↦ gaussianWeight G Bc σ x i j - gaussianWeight G Bc σ z i j) (M := M) hM
    (fun i j hij ↦ by simp [gaussianWeight_of_not_adj Bc σ _ hij])
    (fun i j hij ↦ abs_gaussianWeight_sub_normInfty_le G Bc hσ x z hij) u
  rw [← gaussianLaplacian_sub_eq_graphLaplacian] at h
  have hconst : 2 * (dR : ℝ) * M = laplacianLip dR σ * normInfty (x - z) := by
    rw [laplacianLip_def]; simp only [M]; ring
  rwa [hconst] at h

/-- Uniform upper bound on the graph regularizer (Corollary 2.3):
$\mathcal{R}_z^q(u) \le \frac{(2 d_R)^q}{q} \|u\|_q^q$ for $1 \le q$. -/
theorem graphReg_le_of_degree (G : SimpleGraph P) [G.LocallyFinite]
    {dR : ℕ} (hd : ∀ i, (G.neighborFinset i).card ≤ dR)
    (Bc σ : ℝ) {q : ℝ} (hq : 1 ≤ q) (z u : P → ℝ) :
    graphReg G Bc σ q z u ≤ (2 * (dR : ℝ)) ^ q / q * (normQ q u) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq; rw [graphReg_apply]
  have hrpow := Real.rpow_le_rpow (normQ_nonneg q _)
    (normQ_gaussianLaplacian_le G hd Bc σ hq z u) hq0.le
  rw [Real.mul_rpow (by positivity) (normQ_nonneg q u)] at hrpow
  calc (1 / q) * (normQ q (gaussianLaplacian G Bc σ z u)) ^ q
      ≤ (1 / q) * ((2 * (dR : ℝ)) ^ q * (normQ q u) ^ q) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = (2 * (dR : ℝ)) ^ q / q * (normQ q u) ^ q := by ring

private lemma one_div_mul_abs_rpow_sub_rpow_le {q a b : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    (1 / q) * |a ^ q - b ^ q| ≤ (a ^ (q - 1) + b ^ (q - 1)) * |a - b| := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let f : ℝ → ℝ := fun t ↦ (1 / q) * t ^ q
  have hderiv : ∀ t : ℝ, HasDerivAt f (t ^ (q - 1)) t := fun t ↦ by
    have h := (Real.hasDerivAt_rpow_const (x := t) (p := q) (Or.inr hq)).const_mul (1 / q)
    simpa only [← mul_assoc, one_div_mul_cancel hq0.ne', one_mul] using h
  have hbound : ∀ t ∈ Set.Icc 0 (max a b), ‖deriv f t‖ ≤ a ^ (q - 1) + b ^ (q - 1) := by
    intro t ht
    rw [(hderiv t).deriv, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1 _)]
    refine (Real.rpow_le_rpow ht.1 ht.2 (sub_nonneg.mpr hq)).trans ?_
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
    · rw [max_eq_left hba]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  simpa only [f, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hq0), Real.norm_eq_abs] using
    (convex_Icc 0 (max a b)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hderiv t).differentiableAt) hbound ⟨hb, le_max_right a b⟩ ⟨ha, le_max_left a b⟩

/-- Reference-image Lipschitz guide bound for the graph regularizer (Corollary 2.3):
$|\mathcal{R}_x^q(u) - \mathcal{R}_z^q(u)| \le C_{R, q} \|x - z\|_\infty \|u\|_q^q$ for
$1 \le q$. -/
theorem abs_graphReg_sub_le [Nonempty P] (G : SimpleGraph P) [G.LocallyFinite]
    {dR : ℕ} (hd : ∀ i, (G.neighborFinset i).card ≤ dR)
    (Bc : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : 1 ≤ q) (x z u : P → ℝ) :
    |graphReg G Bc σ q x u - graphReg G Bc σ q z u| ≤
      regGuideConst dR σ q * normInfty (x - z) * (normQ q u) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let a : ℝ := normQ q (gaussianLaplacian G Bc σ x u)
  let b : ℝ := normQ q (gaussianLaplacian G Bc σ z u)
  have h1 : |graphReg G Bc σ q x u - graphReg G Bc σ q z u| ≤
      (a ^ (q - 1) + b ^ (q - 1)) * |a - b| := by
    rw [graphReg_apply, graphReg_apply, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hq0)]
    exact one_div_mul_abs_rpow_sub_rpow_le hq (normQ_nonneg q _) (normQ_nonneg q _)
  have hsum_rpow : a ^ (q - 1) + b ^ (q - 1) ≤
      2 * (2 * (dR : ℝ)) ^ (q - 1) * (normQ q u) ^ (q - 1) := by
    have hpow_a : a ^ (q - 1) ≤ (2 * (dR : ℝ)) ^ (q - 1) * (normQ q u) ^ (q - 1) := by
      rw [← Real.mul_rpow (by positivity) (normQ_nonneg q u)]
      exact Real.rpow_le_rpow (normQ_nonneg q _)
        (normQ_gaussianLaplacian_le G hd Bc σ hq x u) (sub_nonneg.mpr hq)
    have hpow_b : b ^ (q - 1) ≤ (2 * (dR : ℝ)) ^ (q - 1) * (normQ q u) ^ (q - 1) := by
      rw [← Real.mul_rpow (by positivity) (normQ_nonneg q u)]
      exact Real.rpow_le_rpow (normQ_nonneg q _)
        (normQ_gaussianLaplacian_le G hd Bc σ hq z u) (sub_nonneg.mpr hq)
    linarith
  have hdiff : |a - b| ≤ laplacianLip dR σ * normInfty (x - z) * normQ q u :=
    (abs_normQ_sub_normQ_le hq _ _).trans (normQ_gaussianLaplacian_sub_le G hd Bc hσ hq x z u)
  have hpow_mul : (normQ q u) ^ (q - 1) * normQ q u = (normQ q u) ^ q := by
    rcases eq_or_lt_of_le (normQ_nonneg q u) with hu0 | hupos
    · rw [← hu0, Real.zero_rpow hq0.ne', mul_zero]
    · nth_rw 2 [← Real.rpow_one (normQ q u)]; rw [← Real.rpow_add hupos, sub_add_cancel]
  calc |graphReg G Bc σ q x u - graphReg G Bc σ q z u|
      ≤ (a ^ (q - 1) + b ^ (q - 1)) * |a - b| := h1
    _ ≤ (2 * (2 * (dR : ℝ)) ^ (q - 1) * (normQ q u) ^ (q - 1)) *
          (laplacianLip dR σ * normInfty (x - z) * normQ q u) :=
        mul_le_mul hsum_rpow hdiff (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg (normQ_nonneg q u) _))
    _ = regGuideConst dR σ q * normInfty (x - z) * ((normQ q u) ^ (q - 1) * normQ q u) := by
        rw [regGuideConst_def]; ring
    _ = regGuideConst dR σ q * normInfty (x - z) * (normQ q u) ^ q := by rw [hpow_mul]

/-- Joint continuity of the graph regularizer along convergent sequences of reference images and
inputs (Corollary 2.3). -/
theorem tendsto_graphReg [Nonempty P] (G : SimpleGraph P) (Bc : ℝ) {σ q : ℝ} (hσ : 0 < σ)
    (hq : 1 ≤ q) {z_m u_m : ℕ → P → ℝ} {z u : P → ℝ}
    (hz : Tendsto z_m atTop (nhds z)) (hu : Tendsto u_m atTop (nhds u)) :
    Tendsto (fun m ↦ graphReg G Bc σ q (z_m m) (u_m m)) atTop
      (nhds (graphReg G Bc σ q z u)) := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hd : ∀ i, (G.neighborFinset i).card ≤ Fintype.card P := fun i ↦ Finset.card_le_univ _
  have hterm2 : Tendsto (fun m ↦ graphReg G Bc σ q z (u_m m)) atTop
      (nhds (graphReg G Bc σ q z u)) :=
    (continuous_graphReg G Bc σ hq0 z).continuousAt.tendsto.comp hu
  have hnorm_u : Tendsto (fun m ↦ (normQ q (u_m m)) ^ q) atTop (nhds ((normQ q u) ^ q)) :=
    ((continuous_normQ hq0).continuousAt.tendsto.comp hu).rpow_const (Or.inr hq0.le)
  have hnorm_z : Tendsto (fun m ↦ normInfty (z_m m - z)) atTop (nhds 0) := by
    simpa only [normInfty_sub_eq_dist] using tendsto_iff_dist_tendsto_zero.mp hz
  have hprod : Tendsto (fun m ↦ regGuideConst (Fintype.card P) σ q *
      normInfty (z_m m - z) * (normQ q (u_m m)) ^ q) atTop (nhds 0) := by
    simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds
      (x := regGuideConst (Fintype.card P) σ q)).mul hnorm_z).mul hnorm_u
  have hdiff1 : Tendsto (fun m ↦ graphReg G Bc σ q (z_m m) (u_m m) -
      graphReg G Bc σ q z (u_m m)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hprod
    simpa only [Real.norm_eq_abs] using abs_graphReg_sub_le G hd Bc hσ hq (z_m m) z (u_m m)
  simpa only [sub_add_cancel, zero_add] using hdiff1.add hterm2

/-- Manhattan-grid specialization of `normQ_gaussianLaplacian_le`. -/
theorem normQ_gaussianLaplacian_manhattan_le (pos : P ↪ ℤ × ℤ) (R : ℕ) (Bc σ : ℝ)
    {q : ℝ} (hq : 1 ≤ q) (z u : P → ℝ) :
    normQ q (gaussianLaplacian (manhattanSpatialGraph pos R) Bc σ z u) ≤
      4 * (R : ℝ) * ((R : ℝ) + 1) * normQ q u := by
  have h := normQ_gaussianLaplacian_le (manhattanSpatialGraph pos R)
    (card_neighborFinset_manhattanSpatialGraph_le pos R) Bc σ hq z u
  push_cast at h; linarith

/-- Manhattan-grid specialization of `normQ_gaussianLaplacian_sub_le`. -/
theorem normQ_gaussianLaplacian_sub_manhattan_le [Nonempty P] (pos : P ↪ ℤ × ℤ) (R : ℕ)
    (Bc : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : 1 ≤ q) (x z u : P → ℝ) :
    normQ q (gaussianLaplacian (manhattanSpatialGraph pos R) Bc σ x u -
      gaussianLaplacian (manhattanSpatialGraph pos R) Bc σ z u) ≤
      laplacianLip (2 * R * (R + 1)) σ * normInfty (x - z) * normQ q u :=
  normQ_gaussianLaplacian_sub_le (manhattanSpatialGraph pos R)
    (card_neighborFinset_manhattanSpatialGraph_le pos R) Bc hσ hq x z u

/-- Manhattan-grid specialization of `graphReg_le_of_degree`. -/
theorem graphReg_manhattan_le (pos : P ↪ ℤ × ℤ) (R : ℕ) (Bc σ : ℝ) {q : ℝ} (hq : 1 ≤ q)
    (z u : P → ℝ) :
    graphReg (manhattanSpatialGraph pos R) Bc σ q z u ≤
      (4 * (R : ℝ) * ((R : ℝ) + 1)) ^ q / q * (normQ q u) ^ q := by
  have h := graphReg_le_of_degree (manhattanSpatialGraph pos R)
    (card_neighborFinset_manhattanSpatialGraph_le pos R) Bc σ hq z u
  push_cast at h
  have hmul : (2 : ℝ) * (2 * (R : ℝ) * ((R : ℝ) + 1)) = 4 * (R : ℝ) * ((R : ℝ) + 1) := by ring
  rwa [hmul] at h

/-- Manhattan-grid specialization of `abs_graphReg_sub_le`. -/
theorem abs_graphReg_sub_manhattan_le [Nonempty P] (pos : P ↪ ℤ × ℤ) (R : ℕ)
    (Bc : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : 1 ≤ q) (x z u : P → ℝ) :
    |graphReg (manhattanSpatialGraph pos R) Bc σ q x u -
      graphReg (manhattanSpatialGraph pos R) Bc σ q z u| ≤
      regGuideConst (2 * R * (R + 1)) σ q * normInfty (x - z) * (normQ q u) ^ q :=
  abs_graphReg_sub_le (manhattanSpatialGraph pos R)
    (card_neighborFinset_manhattanSpatialGraph_le pos R) Bc hσ hq x z u

end GraphEstimates

end Papers.arxiv_2607_17313
