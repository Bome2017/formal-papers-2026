/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Xun Qian,
   Peter Richtárik, "Broximal Alignment for Global Non-Convex Optimization", arXiv:2604.13483,
   https://arxiv.org/abs/2604.13483. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_13483/README.md.
-/

public import Papers.arxiv_2604_13483.Basic
public import Papers.arxiv_2604_13483.Defs

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Convergence Theory for the Ball Proximal Point Method

Establishes the global finite-step convergence theory for the Ball Proximal Point Method (BPM)
on the class $\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$ of Broximal Aligned functions, together
with a one-dimensional counterexample showing that unconditional monotonicity of distances to a
fixed alignment witness $x_\star$ can fail once an iterate enters
$\mathcal{X}_f + \mathcal{B}_{\mathbf{X}}(0, t)$ when $\mathcal{X}_f$ is not a singleton.

## Main declarations

- `eq_of_mem_brox_symm`: symmetric broximal membership between non-optimal points forces equality.
- `bpm_mem_effDom`, `bpm_antitone_apply`, `bpm_mem_globalMinimizers_of_le`: domain preservation,
  monotonicity of objective values, and absorption into $\mathcal{X}_f$ along BPM iterates.
- `bpm_step_ne_of_notMem_globalMinimizers`: strict movement away from non-optimal iterates.
- `bpm_mem_globalMinimizers_of_two_plateaus`: two consecutive constant objective values force
  global optimality.
- `bpm_step_dist_gt`: strict radius-$t$ separation over two or three BPM iterations.
- `bpm_next_mem_globalMinimizers_iff`: one-step optimality characterization.
- `bpm_dist_sq_step_le`, `bpm_dist_strict_decrease`, `bpm_dist_sq_three_step_lt`,
  `bpm_dist_sq_three_step_le`: single-step and three-step squared-distance decrease before
  reaching $\mathcal{X}_f + \mathcal{B}_{\mathbf{X}}(0, t)$.
- `bpm_dist_antitone_of_unique_minimizer`: global monotonicity of
  $\|x_k - x_\star\|_{\mathbf{X}}$ when $\mathcal{X}_f = \{x_\star\}$.
- `bpm_finite_convergence`: exact finite-step convergence after
  $\lfloor K / 3 \rfloor \ge (3 / t^2) \|x_0 - x_\star\|_{\mathbf{X}}^2$ iterations.
- `bpm_dist_not_antitone_counterexample`: concrete one-dimensional counterexample with unique
  alignment witness $x_\star = 0$ where $\|x_1 - x_\star\| > \|x_0 - x_\star\|$.

## Source correspondence

Read against `example_paper.tex` (`arXiv:2604.13483`):
- Appendix A: `eq_of_mem_brox_symm`.
- Appendix A: `bpm_step_ne_of_notMem_globalMinimizers`.
- Appendix A (Remark following `\label{lemma:iters_neq}`):
  `bpm_mem_globalMinimizers_of_two_plateaus`.
- Appendix A: `bpm_step_dist_gt`.
- Section 3 (`\label{thm:nc_bpm}` parts (i)–(iii)) and Appendix B:
  `bpm_next_mem_globalMinimizers_iff`, `bpm_dist_sq_step_le`, `bpm_dist_strict_decrease`,
  `bpm_dist_sq_three_step_lt`, `bpm_dist_sq_three_step_le`,
  `bpm_dist_antitone_of_unique_minimizer`, `bpm_finite_convergence`.

## Formalization Notes

In `\label{thm:nc_bpm}` part (ii), unconditional non-increasingness of
$\|x_k - x_\star\|_{\mathbf{X}}$ for all $k \ge 0$ can fail when $\mathcal{X}_f$ has more than
one element and $x_k$ enters $\mathcal{X}_f + \mathcal{B}_{\mathbf{X}}(0, t)$; see
`bpm_dist_not_antitone_counterexample`. The corrected statements hold strictly on all pre-optimal
steps (`bpm_dist_strict_decrease`, `bpm_dist_sq_three_step_lt`) and globally whenever
$\mathcal{X}_f = \{x_\star\}$ (`bpm_dist_antitone_of_unique_minimizer`).
-/

public section

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2604_13483

/-! ### Auxiliary lemmas for BPM iterates -/

section IterateLemmas

variable {d : ℕ}

/-- Under the broximal alignment condition, two non-optimal points that each belong to the
broximal set of the other must coincide. -/
theorem eq_of_mem_brox_symm {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (has1 : SatisfiesAs1 X t f) {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (hu1_dom : u₁ ∈ effDom f) (hu12 : u₁ ∈ brox X t f u₂) (hu21 : u₂ ∈ brox X t f u₁)
    (hu1_not : u₁ ∉ globalMinimizers f) (hu2_not : u₂ ∉ globalMinimizers f) :
    u₁ = u₂ := by
  have hu2_dom : u₂ ∈ effDom f := mem_effDom_of_mem_brox ht hu1_dom hu21
  have hu2_not_nbhd : u₂ ∉ globalMinimizers f + xBall X 0 t := by
    intro hmem
    have hinter : (xBall X u₂ t ∩ globalMinimizers f).Nonempty := by
      rw [Set.inter_comm]
      exact mem_globalMinimizers_add_xBall_iff.mp hmem
    exact hu1_not (brox_subset_globalMinimizers_of_inter_nonempty hinter hu12)
  have hu1_not_nbhd : u₁ ∉ globalMinimizers f + xBall X 0 t := by
    intro hmem
    have hinter : (xBall X u₁ t ∩ globalMinimizers f).Nonempty := by
      rw [Set.inter_comm]
      exact mem_globalMinimizers_add_xBall_iff.mp hmem
    exact hu2_not (brox_subset_globalMinimizers_of_inter_nonempty hinter hu21)
  obtain ⟨xStar, hxStar⟩ := satisfiesAs1_iff.mp has1
  obtain ⟨_, halign⟩ := satisfiesAs1At_iff.mp hxStar
  have h1 : xInner X (u₂ - u₁) (xStar - u₁) ≤ 0 := halign u₂ ⟨hu2_dom, hu2_not_nbhd⟩ u₁ hu12
  have h2 : xInner X (u₁ - u₂) (xStar - u₂) ≤ 0 := halign u₁ ⟨hu1_dom, hu1_not_nbhd⟩ u₂ hu21
  have hsum : xInner X (u₁ - u₂) (u₁ - u₂) ≤ 0 := by
    have h1' : -xInner X (u₁ - u₂) (xStar - u₁) ≤ 0 := by
      have hneg : u₂ - u₁ = -(u₁ - u₂) := by abel
      rwa [hneg, xInner_neg_left] at h1
    have hdiff : (xStar - u₂) - (xStar - u₁) = u₁ - u₂ := by abel
    have hcomb :
        xInner X (u₁ - u₂) (u₁ - u₂) =
          xInner X (u₁ - u₂) (xStar - u₂) - xInner X (u₁ - u₂) (xStar - u₁) := by
      rw [← xInner_sub_right, hdiff]
    linarith
  have hzero : xInner X (u₁ - u₂) (u₁ - u₂) = 0 :=
    le_antisymm hsum (xInner_self_nonneg hX (u₁ - u₂))
  exact sub_eq_zero.mp ((xInner_self_eq_zero hX).mp hzero)

/-- BPM iterates starting in $\mathrm{dom}(f)$ remain in $\mathrm{dom}(f)$ for all iterations. -/
theorem bpm_mem_effDom {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ} (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbpm : IsBPMIterates X t f x) (hx0 : x 0 ∈ effDom f) :
    ∀ k, x k ∈ effDom f := by
  intro k
  induction k with
  | zero => exact hx0
  | succ k ih => exact mem_effDom_of_mem_brox ht ih ((isBPMIterates_iff.mp hbpm).1 k)

/-- Objective values along a BPM iterate sequence are non-increasing. -/
theorem bpm_antitone_apply {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ} (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbpm : IsBPMIterates X t f x) :
    ∀ j k, j ≤ k → f (x k) ≤ f (x j) :=
  fun _ _ hjk ↦
    antitone_nat_of_succ_le (f := fun m ↦ f (x m))
      (fun m ↦ apply_le_of_mem_brox ht ((isBPMIterates_iff.mp hbpm).1 m)) hjk

/-- Once a BPM iterate reaches the global minimizer set $\mathcal{X}_f$, every subsequent iterate
remains in $\mathcal{X}_f$. -/
theorem bpm_mem_globalMinimizers_of_le {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ} (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbpm : IsBPMIterates X t f x) {j k : ℕ}
    (hj : x j ∈ globalMinimizers f) (hjk : j ≤ k) :
    x k ∈ globalMinimizers f := by
  rw [mem_globalMinimizers_iff] at hj ⊢
  have hle : f (x k) ≤ f (x j) := bpm_antitone_apply ht hbpm j k hjk
  exact ⟨ne_top_of_le_ne_top hj.1 hle, fun y ↦ le_trans hle (hj.2 y)⟩

/-- At any non-optimal iterate $x_k \notin \mathcal{X}_f$, the next BPM iterate strictly moves
away from $x_k$. -/
theorem bpm_step_ne_of_notMem_globalMinimizers {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hlsc : LowerSemicontinuous f) (has2 : SatisfiesAs2 X t f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hbpm : IsBPMIterates X t f x)
    (hx0 : x 0 ∈ effDom f) {k : ℕ} (hk : x k ∉ globalMinimizers f) :
    x k ≠ x (k + 1) := by
  have hxdom : x k ∈ effDom f := bpm_mem_effDom ht hbpm hx0 k
  have hne_sing : brox X t f (x k) ≠ {x k} := fun heq ↦
    hk ((satisfiesAs2_iff.mp has2) (x k) hxdom heq)
  obtain ⟨u, hu⟩ := brox_nonempty hX hlsc (x := x k) ht
  have hdiff : (brox X t f (x k) \ {x k}).Nonempty := by
    by_contra hemp
    apply hne_sing
    rw [Set.eq_singleton_iff_unique_mem]
    have hall : ∀ z ∈ brox X t f (x k), z = x k := by
      intro z hz
      by_contra hzx
      exact hemp ⟨z, hz, hzx⟩
    exact ⟨hall u hu ▸ hu, hall⟩
  exact ((isBPMIterates_iff.mp hbpm).2 k hdiff).symm

/-- If the objective value along BPM iterates of a Broximal Aligned function remains constant over
two consecutive steps, then the iterates are already globally optimal. -/
theorem bpm_mem_globalMinimizers_of_two_plateaus {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hBA : InBroximalAligned X t f) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbpm : IsBPMIterates X t f x) (hx0 : x 0 ∈ effDom f) {k : ℕ}
    (h1 : f (x k) = f (x (k + 1))) (h2 : f (x (k + 1)) = f (x (k + 2))) :
    x k ∈ globalMinimizers f ∧ x (k + 1) ∈ globalMinimizers f := by
  obtain ⟨_, hlsc, has1, has2⟩ := inBroximalAligned_iff.mp hBA
  have hxk_opt : x k ∈ globalMinimizers f := by
    by_contra hxk_not
    have hxk1_not : x (k + 1) ∉ globalMinimizers f := by
      intro hxk1
      rw [mem_globalMinimizers_iff] at hxk1
      apply hxk_not
      rw [mem_globalMinimizers_iff, h1]
      exact hxk1
    have hstep0 : x (k + 1) ∈ brox X t f (x k) := (isBPMIterates_iff.mp hbpm).1 k
    have hstep1 : x (k + 2) ∈ brox X t f (x (k + 1)) := (isBPMIterates_iff.mp hbpm).1 (k + 1)
    have hxk_mem_brox : x k ∈ brox X t f (x (k + 1)) := by
      rw [mem_brox_iff]
      refine ⟨mem_xBall_comm.mp (mem_brox_iff.mp hstep0).1, fun y hy ↦ ?_⟩
      rw [h1, h2]
      exact (mem_brox_iff.mp hstep1).2 y hy
    have heq : x k = x (k + 1) :=
      eq_of_mem_brox_symm hX ht has1 (bpm_mem_effDom ht hbpm hx0 k) hxk_mem_brox hstep0
        hxk_not hxk1_not
    exact bpm_step_ne_of_notMem_globalMinimizers hX ht hlsc has2 hbpm hx0 hxk_not heq
  exact ⟨hxk_opt, bpm_mem_globalMinimizers_of_le ht hbpm hxk_opt (Nat.le_succ k)⟩

/-- Whenever $x_{k+1} \notin \mathcal{X}_f$, BPM iterates of a Broximal Aligned function achieve
strict radius-$t$ separation either between $x_k$ and $x_{k+2}$, or from both $x_k$ and $x_{k+1}$
to $x_{k+3}$; in every case $\|x_k - x_{k+3}\|_{\mathbf{X}} > t$. -/
theorem bpm_step_dist_gt {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hBA : InBroximalAligned X t f) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbpm : IsBPMIterates X t f x) (hx0 : x 0 ∈ effDom f) {k : ℕ}
    (hk : x (k + 1) ∉ globalMinimizers f) :
    (t < xNorm X (x k - x (k + 2)) ∨
      (t < xNorm X (x k - x (k + 3)) ∧ t < xNorm X (x (k + 1) - x (k + 3)))) ∧
      t < xNorm X (x k - x (k + 3)) := by
  have h12 : f (x (k + 2)) ≤ f (x (k + 1)) :=
    apply_le_of_mem_brox ht ((isBPMIterates_iff.mp hbpm).1 (k + 1))
  have h23 : f (x (k + 3)) ≤ f (x (k + 2)) :=
    apply_le_of_mem_brox ht ((isBPMIterates_iff.mp hbpm).1 (k + 2))
  have h13_lt : f (x (k + 3)) < f (x (k + 1)) := by
    apply lt_of_le_of_ne (le_trans h23 h12)
    intro heq
    have heq12 : f (x (k + 1)) = f (x (k + 2)) := le_antisymm (heq ▸ h23) h12
    have heq23 : f (x (k + 2)) = f (x (k + 3)) := le_antisymm (heq ▸ h12) h23
    exact hk (bpm_mem_globalMinimizers_of_two_plateaus hX ht hBA hbpm hx0 heq12 heq23).1
  have hdist03 : t < xNorm X (x k - x (k + 3)) := by
    by_contra hle
    have hball : x (k + 3) ∈ xBall X (x k) t := by
      rw [mem_xBall_iff, xNorm_sub_rev]
      exact le_of_not_gt hle
    have hmin : f (x (k + 1)) ≤ f (x (k + 3)) :=
      (mem_brox_iff.mp ((isBPMIterates_iff.mp hbpm).1 k)).2 (x (k + 3)) hball
    exact not_lt_of_ge hmin h13_lt
  refine ⟨?_, hdist03⟩
  by_cases h02 : t < xNorm X (x k - x (k + 2))
  · exact Or.inl h02
  · refine Or.inr ⟨hdist03, ?_⟩
    have hball02 : x (k + 2) ∈ xBall X (x k) t := by
      rw [mem_xBall_iff, xNorm_sub_rev]
      exact le_of_not_gt h02
    have hle12 : f (x (k + 1)) ≤ f (x (k + 2)) :=
      (mem_brox_iff.mp ((isBPMIterates_iff.mp hbpm).1 k)).2 (x (k + 2)) hball02
    have h23_lt : f (x (k + 3)) < f (x (k + 2)) := lt_of_lt_of_le h13_lt hle12
    by_contra hle13
    have hball13 : x (k + 3) ∈ xBall X (x (k + 1)) t := by
      rw [mem_xBall_iff, xNorm_sub_rev]
      exact le_of_not_gt hle13
    have hmin13 : f (x (k + 2)) ≤ f (x (k + 3)) :=
      (mem_brox_iff.mp ((isBPMIterates_iff.mp hbpm).1 (k + 1))).2 (x (k + 3)) hball13
    exact not_lt_of_ge hmin13 h23_lt

end IterateLemmas

/-! ### Main convergence theorem -/

section MainConvergence

variable {d : ℕ}

/-- One-step optimality characterization for BPM: the closed ball $\mathcal{B}_{\mathbf{X}}(x_k, t)$
meets $\mathcal{X}_f$ if and only if $x_{k+1} \in \mathcal{X}_f$. -/
theorem bpm_next_mem_globalMinimizers_iff {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbpm : IsBPMIterates X t f x) (k : ℕ) :
    (globalMinimizers f ∩ xBall X (x k) t).Nonempty ↔ x (k + 1) ∈ globalMinimizers f := by
  have hstep : x (k + 1) ∈ brox X t f (x k) := (isBPMIterates_iff.mp hbpm).1 k
  constructor
  · intro hinter
    rw [Set.inter_comm] at hinter
    exact brox_subset_globalMinimizers_of_inter_nonempty hinter hstep
  · intro hopt
    exact ⟨x (k + 1), hopt, (mem_brox_iff.mp hstep).1⟩

/-- Single-step squared-distance descent toward an alignment witness $x_\star$ prior to entering
the $t$-neighborhood of $\mathcal{X}_f$. -/
theorem bpm_dist_sq_step_le {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → EReal}
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : SatisfiesAs1At X t f xStar)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hbpm : IsBPMIterates X t f x)
    (hx0 : x 0 ∈ effDom f) {k : ℕ}
    (hdisj : globalMinimizers f ∩ xBall X (x k) t = ∅) :
    xNorm X (x (k + 1) - xStar) ^ 2 ≤
      xNorm X (x k - xStar) ^ 2 - xNorm X (x (k + 1) - x k) ^ 2 := by
  have hnot_nbhd : x k ∉ globalMinimizers f + xBall X 0 t := by
    rw [mem_globalMinimizers_add_xBall_iff, hdisj]
    exact Set.not_nonempty_empty
  have hstep : x (k + 1) ∈ brox X t f (x k) := (isBPMIterates_iff.mp hbpm).1 k
  have hinner : xInner X (x k - x (k + 1)) (xStar - x (k + 1)) ≤ 0 :=
    (satisfiesAs1At_iff.mp hxStar).2 (x k) ⟨bpm_mem_effDom ht hbpm hx0 k, hnot_nbhd⟩
      (x (k + 1)) hstep
  have hinner_ge : 0 ≤ xInner X (x k - x (k + 1)) (x (k + 1) - xStar) := by
    have hneg : x (k + 1) - xStar = -(xStar - x (k + 1)) := by abel
    rw [hneg, xInner_neg_right]
    linarith
  have hdecomp := xNorm_sub_sq_decomp hX (x k) (x (k + 1)) xStar
  linarith

/-- Strict single-step decrease of $\|x_k - x_\star\|_{\mathbf{X}}$ prior to entering the
$t$-neighborhood of $\mathcal{X}_f$. -/
theorem bpm_dist_strict_decrease {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hBA : InBroximalAligned X t f) {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : SatisfiesAs1At X t f xStar) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbpm : IsBPMIterates X t f x) (hx0 : x 0 ∈ effDom f) {k : ℕ}
    (hdisj : globalMinimizers f ∩ xBall X (x k) t = ∅) :
    xNorm X (x (k + 1) - xStar) < xNorm X (x k - xStar) := by
  obtain ⟨_, hlsc, _, has2⟩ := inBroximalAligned_iff.mp hBA
  have hxk_not : x k ∉ globalMinimizers f := by
    intro hopt
    have hmem : x k ∈ globalMinimizers f ∩ xBall X (x k) t :=
      ⟨hopt, self_mem_xBall X (x k) ht⟩
    rw [hdisj] at hmem
    exact hmem
  have hne : x k ≠ x (k + 1) :=
    bpm_step_ne_of_notMem_globalMinimizers hX ht hlsc has2 hbpm hx0 hxk_not
  have hpos : 0 < xNorm X (x (k + 1) - x k) :=
    (xNorm_pos_iff hX).mpr (sub_ne_zero.mpr hne.symm)
  have hsq : xNorm X (x (k + 1) - xStar) ^ 2 < xNorm X (x k - xStar) ^ 2 := by
    have hle := bpm_dist_sq_step_le hX ht hxStar hbpm hx0 hdisj
    nlinarith [sq_pos_of_pos hpos]
  nlinarith [xNorm_nonneg X (x (k + 1) - xStar), xNorm_nonneg X (x k - xStar)]

/-- Strict three-step squared-distance progress of $t^2 / 3$ before reaching the $t$-neighborhood
of $\mathcal{X}_f$. -/
theorem bpm_dist_sq_three_step_lt {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hBA : InBroximalAligned X t f) {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : SatisfiesAs1At X t f xStar) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbpm : IsBPMIterates X t f x) (hx0 : x 0 ∈ effDom f) {k : ℕ}
    (hk : 2 ≤ k) (hdisj : globalMinimizers f ∩ xBall X (x k) t = ∅) :
    xNorm X (x (k + 1) - xStar) ^ 2 < xNorm X (x (k - 2) - xStar) ^ 2 - t ^ 2 / 3 := by
  set m : ℕ := k - 2
  have hm2 : m + 2 = k := by omega
  have hm3 : m + 3 = k + 1 := by omega
  have hdisj2 : globalMinimizers f ∩ xBall X (x (m + 2)) t = ∅ := by rwa [hm2]
  have hnot3 : x (m + 3) ∉ globalMinimizers f := by
    rw [← bpm_next_mem_globalMinimizers_iff hbpm (m + 2), hdisj2]
    exact Set.not_nonempty_empty
  have hnot2 : x (m + 2) ∉ globalMinimizers f := fun h ↦
    hnot3 (bpm_mem_globalMinimizers_of_le ht hbpm h (Nat.le_succ (m + 2)))
  have hnot1 : x (m + 1) ∉ globalMinimizers f := fun h ↦
    hnot2 (bpm_mem_globalMinimizers_of_le ht hbpm h (Nat.le_succ (m + 1)))
  have hdisj1 : globalMinimizers f ∩ xBall X (x (m + 1)) t = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (by rwa [bpm_next_mem_globalMinimizers_iff hbpm (m + 1)])
  have hdisj0 : globalMinimizers f ∩ xBall X (x m) t = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (by rwa [bpm_next_mem_globalMinimizers_iff hbpm m])
  have hs0 := bpm_dist_sq_step_le hX ht hxStar hbpm hx0 hdisj0
  have hs1 := bpm_dist_sq_step_le hX ht hxStar hbpm hx0 hdisj1
  have hs2 := bpm_dist_sq_step_le hX ht hxStar hbpm hx0 hdisj2
  have hsep : t < xNorm X (x m - x (m + 3)) :=
    (bpm_step_dist_gt hX ht hBA hbpm hx0 hnot1).2
  set a : ℝ := xNorm X (x (m + 1) - x m)
  set b : ℝ := xNorm X (x (m + 2) - x (m + 1))
  set c : ℝ := xNorm X (x (m + 3) - x (m + 2))
  have htri : xNorm X (x m - x (m + 3)) ≤ a + b + c := by
    have h1 := xNorm_sub_le hX (x m) (x (m + 1)) (x (m + 3))
    have h2 := xNorm_sub_le hX (x (m + 1)) (x (m + 2)) (x (m + 3))
    rw [xNorm_sub_rev X (x m) (x (m + 1))] at h1
    rw [xNorm_sub_rev X (x (m + 1)) (x (m + 2)), xNorm_sub_rev X (x (m + 2)) (x (m + 3))] at h2
    linarith
  have hsum_gt : t < a + b + c := lt_of_lt_of_le hsep htri
  have hamqm : t ^ 2 / 3 < a ^ 2 + b ^ 2 + c ^ 2 := by
    have hsq_lt : t ^ 2 < (a + b + c) ^ 2 := by nlinarith
    have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    linarith
  have hgoal : xNorm X (x (m + 3) - xStar) ^ 2 < xNorm X (x m - xStar) ^ 2 - t ^ 2 / 3 := by
    linarith
  simpa [hm3] using hgoal

/-- Non-strict three-step squared-distance progress of $t^2 / 3$ before reaching the
$t$-neighborhood of $\mathcal{X}_f$. -/
theorem bpm_dist_sq_three_step_le {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hBA : InBroximalAligned X t f) {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : SatisfiesAs1At X t f xStar) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbpm : IsBPMIterates X t f x) (hx0 : x 0 ∈ effDom f) {k : ℕ}
    (hk : 2 ≤ k) (hdisj : globalMinimizers f ∩ xBall X (x k) t = ∅) :
    xNorm X (x (k + 1) - xStar) ^ 2 ≤ xNorm X (x (k - 2) - xStar) ^ 2 - t ^ 2 / 3 :=
  (bpm_dist_sq_three_step_lt hX ht hBA hxStar hbpm hx0 hk hdisj).le

/-- When $\mathcal{X}_f = \{x_\star\}$ is a singleton, the distances
$\|x_k - x_\star\|_{\mathbf{X}}$ along BPM iterates are non-increasing for all $k \ge 0$. -/
theorem bpm_dist_antitone_of_unique_minimizer {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → EReal}
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : SatisfiesAs1At X t f xStar)
    (huniq : globalMinimizers f = {xStar}) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbpm : IsBPMIterates X t f x) (hx0 : x 0 ∈ effDom f) :
    Antitone (fun k ↦ xNorm X (x k - xStar)) := by
  refine antitone_nat_of_succ_le (fun k ↦ ?_)
  by_cases hinter : (globalMinimizers f ∩ xBall X (x k) t).Nonempty
  · have hopt : x (k + 1) ∈ globalMinimizers f :=
      (bpm_next_mem_globalMinimizers_iff hbpm k).mp hinter
    rw [huniq, Set.mem_singleton_iff] at hopt
    rw [hopt, sub_self, xNorm_zero]
    exact xNorm_nonneg X (x k - xStar)
  · have hdisj : globalMinimizers f ∩ xBall X (x k) t = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hinter
    have hsq := bpm_dist_sq_step_le hX ht hxStar hbpm hx0 hdisj
    nlinarith [sq_nonneg (xNorm X (x (k + 1) - x k)),
      xNorm_nonneg X (x (k + 1) - xStar), xNorm_nonneg X (x k - xStar)]

/-- Finite-step global convergence of BPM on Broximal Aligned functions: if
$\lfloor K / 3 \rfloor \ge (3 / t^2) \|x_0 - x_\star\|_{\mathbf{X}}^2$, then
$x_K \in \mathcal{X}_f$. -/
theorem bpm_finite_convergence {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hBA : InBroximalAligned X t f) {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : SatisfiesAs1At X t f xStar) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbpm : IsBPMIterates X t f x) (hx0 : x 0 ∈ effDom f) {K : ℕ}
    (hK : 3 / t ^ 2 * xNorm X (x 0 - xStar) ^ 2 ≤ ((K / 3 : ℕ) : ℝ)) :
    x K ∈ globalMinimizers f := by
  by_contra hK_not
  have hdisj_lt : ∀ j < K, globalMinimizers f ∩ xBall X (x j) t = ∅ := by
    intro j hj
    refine Set.not_nonempty_iff_eq_empty.mp (fun hinter ↦ ?_)
    have hopt : x (j + 1) ∈ globalMinimizers f :=
      (bpm_next_mem_globalMinimizers_iff hbpm j).mp hinter
    exact hK_not (bpm_mem_globalMinimizers_of_le ht.le hbpm hopt hj)
  set q : ℕ := K / 3
  set r : ℕ := K % 3
  have hKr : r + 3 * q = K := by
    simpa [q, r] using Nat.mod_add_div K 3
  have hr_le : xNorm X (x r - xStar) ^ 2 ≤ xNorm X (x 0 - xStar) ^ 2 := by
    have hmono : ∀ n ≤ K, xNorm X (x n - xStar) ^ 2 ≤ xNorm X (x 0 - xStar) ^ 2 := by
      intro n
      induction n with
      | zero => intro _; exact le_rfl
      | succ n ih =>
        intro hn
        have hstep := bpm_dist_sq_step_le hX ht.le hxStar hbpm hx0 (hdisj_lt n hn)
        have hprev := ih (Nat.le_of_succ_le hn)
        nlinarith [sq_nonneg (xNorm X (x (n + 1) - x n))]
    exact hmono r (by omega)
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · have hnorm_le : 3 / t ^ 2 * xNorm X (x 0 - xStar) ^ 2 ≤ 0 := by
      simpa [q, hq0] using hK
    have hcoeff : 0 < 3 / t ^ 2 := by positivity
    have hsq0 : xNorm X (x 0 - xStar) ^ 2 ≤ 0 := by nlinarith
    have hn0 : xNorm X (x 0 - xStar) = 0 :=
      le_antisymm (by nlinarith [xNorm_nonneg X (x 0 - xStar)]) (xNorm_nonneg X (x 0 - xStar))
    have hx0_eq : x 0 = xStar := sub_eq_zero.mp ((xNorm_eq_zero hX).mp hn0)
    have hx0_opt : x 0 ∈ globalMinimizers f := hx0_eq ▸ (satisfiesAs1At_iff.mp hxStar).1
    exact hK_not (bpm_mem_globalMinimizers_of_le ht.le hbpm hx0_opt (Nat.zero_le K))
  · have hblocks : ∀ n, 1 ≤ n → r + 3 * n ≤ K →
        xNorm X (x (r + 3 * n) - xStar) ^ 2 <
          xNorm X (x r - xStar) ^ 2 - (n : ℝ) * (t ^ 2 / 3) := by
      intro n
      induction n with
      | zero => intro h0; omega
      | succ n ih =>
        intro _ hle
        have h3 := bpm_dist_sq_three_step_lt hX ht.le hBA hxStar hbpm hx0
          (k := r + 3 * n + 2) (by omega) (hdisj_lt (r + 3 * n + 2) (by omega))
        have hidx1 : r + 3 * n + 2 + 1 = r + 3 * (n + 1) := by omega
        have hidx2 : r + 3 * n + 2 - 2 = r + 3 * n := by omega
        rw [hidx1, hidx2] at h3
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simpa using h3
        · have hprev := ih hn_pos (by omega)
          push_cast
          linarith
    have hfinal := hblocks q hqpos (le_of_eq hKr)
    rw [hKr] at hfinal
    have hbound : xNorm X (x 0 - xStar) ^ 2 ≤ (q : ℝ) * (t ^ 2 / 3) := by
      have hmul := mul_le_mul_of_nonneg_right hK (show 0 ≤ t ^ 2 / 3 by positivity)
      have hcancel : 3 / t ^ 2 * xNorm X (x 0 - xStar) ^ 2 * (t ^ 2 / 3) =
          xNorm X (x 0 - xStar) ^ 2 := by
        field_simp [ht.ne']
      rwa [hcancel] at hmul
    nlinarith [sq_nonneg (xNorm X (x K - xStar))]

end MainConvergence

/-! ### Counterexample to unconditional distance monotonicity -/

section Counterexample

private abbrev vec1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ r)

private theorem norm_fin1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private theorem norm_sq_fin1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [norm_fin1, sq_abs]

private theorem inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫ = u 0 * v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private theorem ext_fin1 {u v : EuclideanSpace ℝ (Fin 1)} (h : u 0 = v 0) : u = v := by
  ext i
  fin_cases i
  exact h

/-- Counterexample showing that for a Broximal Aligned function with multiple global minimizers,
the distance $\|x_k - x_\star\|_{\mathbf{X}}$ to the unique alignment witness $x_\star$ can
strictly increase on the step entering $\mathcal{X}_f + \mathcal{B}_{\mathbf{X}}(0, t)$. -/
theorem bpm_dist_not_antitone_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EReal) (xStar : EuclideanSpace ℝ (Fin 1))
      (x : ℕ → EuclideanSpace ℝ (Fin 1)),
      InBroximalAligned (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f ∧
      SatisfiesAs1At (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f xStar ∧
      (∀ y, SatisfiesAs1At (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f y → y = xStar) ∧
      IsBPMIterates (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f x ∧
      x 0 ∈ effDom f ∧
      (∀ y, IsBPMIterates (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f y → y 0 = x 0 →
        y 1 = x 1) ∧
      xNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) (x 0 - xStar) <
        xNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) (x 1 - xStar) ∧
      ¬ Antitone (fun k ↦ xNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) (x k - xStar)) := by
  classical
  let a : EuclideanSpace ℝ (Fin 1) := vec1 2
  let f : EuclideanSpace ℝ (Fin 1) → EReal :=
    fun z ↦ if z = a then 0 else ((‖z‖ ^ 2 : ℝ) : EReal)
  let x : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ match k with
      | 0 => vec1 (8 / 5)
      | _ + 1 => a
  have ha0 : a 0 = 2 := rfl
  have h0_ne_a : (0 : EuclideanSpace ℝ (Fin 1)) ≠ a := fun h ↦ by
    have hval := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h
    norm_num [ha0] at hval
  have hf_eq : ∀ {z}, z ≠ a → f z = ((‖z‖ ^ 2 : ℝ) : EReal) := fun {z} hza ↦ by
    dsimp [f]
    split_ifs with h
    · exact absurd h hza
    · rfl
  have hf_eq_of_ne : ∀ {z}, z ≠ a → f z = (((z 0) ^ 2 : ℝ) : EReal) := fun {z} hza ↦ by
    rw [hf_eq hza, norm_sq_fin1]
  have hf_nonneg : ∀ z, (0 : EReal) ≤ f z := fun z ↦ by
    dsimp [f]; split_ifs
    · exact le_rfl
    · exact_mod_cast sq_nonneg ‖z‖
  have hf_le_sq : ∀ z, f z ≤ (((z 0) ^ 2 : ℝ) : EReal) := fun z ↦ by
    dsimp [f]; split_ifs
    · exact_mod_cast sq_nonneg (z 0)
    · rw [norm_sq_fin1]
  have hf_ne_bot : ∀ z, f z ≠ ⊥ := fun z ↦ by
    dsimp [f]; split_ifs
    · exact EReal.zero_ne_bot
    · exact EReal.coe_ne_bot _
  have hf_ne_top : ∀ z, f z ≠ ⊤ := fun z ↦ by
    dsimp [f]; split_ifs
    · exact EReal.zero_ne_top
    · exact EReal.coe_ne_top _
  have hf_zero : f 0 = 0 := by simp [f, h0_ne_a]
  have hf_a : f a = 0 := by simp [f]
  have hmin_iff : ∀ z, z ∈ globalMinimizers f ↔ z = 0 ∨ z = a := by
    intro z
    rw [mem_globalMinimizers_iff]
    constructor
    · rintro ⟨-, hle⟩
      by_cases hza : z = a
      · exact Or.inr hza
      · left
        have hle0 : f z ≤ 0 := by simpa [hf_zero] using hle 0
        rw [hf_eq_of_ne hza] at hle0
        have hsq : (z 0) ^ 2 ≤ 0 := by exact_mod_cast hle0
        exact ext_fin1 (by change z 0 = 0; nlinarith)
    · rintro (rfl | rfl)
      · exact ⟨hf_ne_top 0, fun y ↦ by simpa [hf_zero] using hf_nonneg y⟩
      · exact ⟨hf_ne_top a, fun y ↦ by simpa [hf_a] using hf_nonneg y⟩
  have hproper : VariationalAnalysis.IsProperPotential f :=
    VariationalAnalysis.isProperPotential_iff.mpr ⟨hf_ne_bot, 0, hf_ne_top 0⟩
  have hlsc : LowerSemicontinuous f := by
    intro z c hc
    by_cases hza : z = a
    · subst hza; rw [hf_a] at hc
      exact Filter.Eventually.of_forall fun y ↦ lt_of_lt_of_le hc (hf_nonneg y)
    · have hc' : c < ((‖z‖ ^ 2 : ℝ) : EReal) := by rwa [hf_eq hza] at hc
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((‖y‖ ^ 2 : ℝ) : EReal)) :=
        continuous_coe_real_ereal.comp (continuous_norm.pow 2)
      filter_upwards [hcont.lowerSemicontinuous z c hc',
        isClosed_singleton.isOpen_compl.mem_nhds hza] with y hy1 hy2
      rwa [hf_eq hy2]
  have hball_iff : ∀ z w : EuclideanSpace ℝ (Fin 1),
      w ∈ xBall (1 : Matrix (Fin 1) (Fin 1) ℝ) z (1 / 2) ↔ |w 0 - z 0| ≤ 1 / 2 := by
    intro z w; rw [mem_xBall_iff, xNorm_one, norm_fin1]; rfl
  have hstep_ball : ∀ (z : EuclideanSpace ℝ (Fin 1)) (s : ℝ), |s| ≤ 1 / 2 →
      vec1 (z 0 + s) ∈ xBall (1 : Matrix (Fin 1) (Fin 1) ℝ) z (1 / 2) := by
    intro z s hs
    rw [hball_iff]
    have hdiff : vec1 (z 0 + s) 0 - z 0 = s := by change (z 0 + s) - z 0 = s; ring
    rwa [hdiff]
  have has1_zero : SatisfiesAs1At (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f 0 := by
    rw [satisfiesAs1At_iff]
    refine ⟨(hmin_iff 0).mpr (Or.inl rfl), fun z hz u hu ↦ ?_⟩
    have hnot_nbhd :
        ¬ (globalMinimizers f ∩ xBall (1 : Matrix (Fin 1) (Fin 1) ℝ) z (1 / 2)).Nonempty :=
      fun h ↦ hz.2 (mem_globalMinimizers_add_xBall_iff.mpr h)
    have hz0 : 1 / 2 < |z 0| := by
      by_contra hle
      exact hnot_nbhd ⟨0, (hmin_iff 0).mpr (Or.inl rfl),
        (hball_iff z 0).mpr (by simpa using le_of_not_gt hle)⟩
    have hz2 : 1 / 2 < |z 0 - 2| := by
      by_contra hle
      refine hnot_nbhd ⟨a, (hmin_iff a).mpr (Or.inr rfl), (hball_iff z a).mpr ?_⟩
      rw [ha0, abs_sub_comm]; exact le_of_not_gt hle
    rw [mem_brox_iff] at hu
    have hnot_a : ∀ w ∈ xBall (1 : Matrix (Fin 1) (Fin 1) ℝ) z (1 / 2), w ≠ a := by
      intro w hw hwa
      rw [hball_iff, hwa, ha0, abs_sub_comm] at hw; linarith
    have hu_ball : |u 0 - z 0| ≤ 1 / 2 := (hball_iff z u).mp hu.1
    have hua : u ≠ a := hnot_a u hu.1
    rw [xInner_one, inner_fin1]
    change (z 0 - u 0) * (0 - u 0) ≤ 0
    have hcmp : ∀ s : ℝ, |s| ≤ 1 / 2 → (u 0) ^ 2 ≤ (z 0 + s) ^ 2 := by
      intro s hs
      have hw_ball := hstep_ball z s hs
      have hf_le := hu.2 (vec1 (z 0 + s)) hw_ball
      rw [hf_eq_of_ne hua, hf_eq_of_ne (hnot_a _ hw_ball)] at hf_le
      exact_mod_cast hf_le
    rcases lt_or_gt_of_ne (show z 0 ≠ 0 by intro h0; rw [h0] at hz0; norm_num at hz0) with
      hz_neg | hz_pos
    · have hz_lt : z 0 < -(1 / 2) := by rw [abs_of_neg hz_neg] at hz0; linarith
      have hsq := hcmp (1 / 2) (by norm_num)
      have hu_le : u 0 ≤ z 0 + 1 / 2 := by linarith [(abs_le.mp hu_ball).2]
      have hu0 : u 0 = z 0 + 1 / 2 := by nlinarith
      rw [hu0]; nlinarith
    · have hz_gt : 1 / 2 < z 0 := by rwa [abs_of_pos hz_pos] at hz0
      have hsq := hcmp (-(1 / 2)) (by norm_num)
      have hu_ge : z 0 - 1 / 2 ≤ u 0 := by linarith [(abs_le.mp hu_ball).1]
      have hu0 : u 0 = z 0 - 1 / 2 := by nlinarith
      rw [hu0]; nlinarith
  have has1_uniq : ∀ y, SatisfiesAs1At (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f y → y = 0 := by
    intro y hy
    rcases (hmin_iff y).mp (satisfiesAs1At_iff.mp hy).1 with rfl | rfl
    · rfl
    · exfalso
      let z1 : EuclideanSpace ℝ (Fin 1) := vec1 1
      let u1 : EuclideanSpace ℝ (Fin 1) := vec1 (1 / 2)
      have hz1_not : z1 ∉ globalMinimizers f + xBall (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 2) := by
        rw [mem_globalMinimizers_add_xBall_iff]
        rintro ⟨w, hw_min, hw_ball⟩
        rw [hball_iff] at hw_ball
        rcases (hmin_iff w).mp hw_min with rfl | rfl
        · norm_num [z1] at hw_ball
        · norm_num [z1, a] at hw_ball
      have hu1a : u1 ≠ a := fun h ↦ by
        have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
        norm_num [u1, ha0] at hv
      have hu1_mem : u1 ∈ brox (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f z1 := by
        rw [mem_brox_iff]
        refine ⟨(hball_iff z1 u1).mpr (by norm_num [z1, u1]), fun w hw ↦ ?_⟩
        rw [hball_iff] at hw
        have hw_ge : 1 / 2 ≤ w 0 := by
          have := (abs_le.mp hw).1
          change -(1 / 2 : ℝ) ≤ w 0 - 1 at this
          linarith
        have hwa : w ≠ a := fun h ↦ by rw [h, ha0] at hw; norm_num [z1] at hw
        rw [hf_eq_of_ne hu1a, hf_eq_of_ne hwa]
        have hu10 : u1 0 = 1 / 2 := rfl
        rw [hu10]
        exact_mod_cast (by nlinarith : (1 / 2 : ℝ) ^ 2 ≤ (w 0) ^ 2)
      have halign := (satisfiesAs1At_iff.mp hy).2 z1
        ⟨mem_effDom_iff.mpr (hf_ne_top z1), hz1_not⟩ u1 hu1_mem
      rw [xInner_one, inner_fin1] at halign
      change (z1 0 - u1 0) * (a 0 - u1 0) ≤ 0 at halign
      norm_num [z1, u1, a] at halign
  have has2 : SatisfiesAs2 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f := by
    rw [satisfiesAs2_iff]
    intro z _ hsing
    by_contra hnot
    have hz0 : z ≠ 0 := fun h ↦ hnot ((hmin_iff z).mpr (Or.inl h))
    have hza : z ≠ a := fun h ↦ hnot ((hmin_iff z).mpr (Or.inr h))
    have hmin_z := (mem_brox_iff.mp (hsing ▸ Set.mem_singleton z)).2
    have hfz : f z = (((z 0) ^ 2 : ℝ) : EReal) := hf_eq_of_ne hza
    have hz0_ne : z 0 ≠ 0 := fun h ↦ hz0 (ext_fin1 h)
    by_cases hsmall : |z 0| ≤ 1 / 2
    · have hle := hmin_z 0 ((hball_iff z 0).mpr (by simpa using hsmall))
      rw [hfz, hf_zero] at hle
      have hsq : (z 0) ^ 2 ≤ 0 := by exact_mod_cast hle
      exact hz0_ne (by nlinarith)
    · have hbig : 1 / 2 < |z 0| := lt_of_not_ge hsmall
      have htry : ∀ s : ℝ, |s| ≤ 1 / 2 → (z 0 + s) ^ 2 < (z 0) ^ 2 → False := by
        intro s hs hlt
        have hle := le_trans (hmin_z (vec1 (z 0 + s)) (hstep_ball z s hs))
          (hf_le_sq (vec1 (z 0 + s)))
        rw [hfz] at hle
        have hsq : (z 0) ^ 2 ≤ (z 0 + s) ^ 2 := by exact_mod_cast hle
        linarith
      rcases lt_or_gt_of_ne hz0_ne with hz_neg | hz_pos
      · have hz_lt : z 0 < -(1 / 2) := by rw [abs_of_neg hz_neg] at hbig; linarith
        exact htry (1 / 2) (by norm_num) (by nlinarith)
      · have hz_gt : 1 / 2 < z 0 := by rwa [abs_of_pos hz_pos] at hbig
        exact htry (-(1 / 2)) (by norm_num) (by nlinarith)
  have hBA : InBroximalAligned (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f :=
    inBroximalAligned_iff.mpr ⟨hproper, hlsc, satisfiesAs1_iff.mpr ⟨0, has1_zero⟩, has2⟩
  have hbrox_eq_a : ∀ z : EuclideanSpace ℝ (Fin 1),
      a ∈ xBall (1 : Matrix (Fin 1) (Fin 1) ℝ) z (1 / 2) → 1 / 2 < |z 0| →
      ∀ u ∈ brox (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f z, u = a := by
    intro z ha_ball hz_far u hu
    have hu_min : u ∈ globalMinimizers f :=
      brox_subset_globalMinimizers_of_inter_nonempty
        ⟨a, ha_ball, (hmin_iff a).mpr (Or.inr rfl)⟩ hu
    rcases (hmin_iff u).mp hu_min with rfl | rfl
    · have h0_ball := (hball_iff z 0).mp (mem_brox_iff.mp hu).1
      simp only [PiLp.zero_apply, zero_sub, abs_neg] at h0_ball
      linarith
    · rfl
  have hbpm : IsBPMIterates (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f x := by
    rw [isBPMIterates_iff]
    constructor
    · intro k
      cases k with
      | zero =>
        rw [mem_brox_iff]
        refine ⟨(hball_iff (x 0) a).mpr (by norm_num [a, x]), fun y _ ↦ ?_⟩
        change f a ≤ f y
        rw [hf_a]
        exact hf_nonneg y
      | succ k =>
        rw [mem_brox_iff]
        refine ⟨self_mem_xBall 1 a (by norm_num), fun y _ ↦ ?_⟩
        change f a ≤ f y
        rw [hf_a]
        exact hf_nonneg y
    · intro k hne
      cases k with
      | zero =>
        intro h
        have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
        norm_num [x, a] at hv
      | succ k =>
        obtain ⟨u, hu_mem, hu_ne⟩ := hne
        exact absurd (hbrox_eq_a a (self_mem_xBall 1 a (by norm_num))
          (by norm_num [a]) u hu_mem) hu_ne
  have hdist_lt :
      xNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) (x 0 - 0) <
        xNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) (x 1 - 0) := by
    rw [sub_zero, sub_zero, xNorm_one, xNorm_one, norm_fin1, norm_fin1]
    norm_num [x, a]
  refine ⟨f, 0, x, hBA, has1_zero, has1_uniq, hbpm, mem_effDom_iff.mpr (hf_ne_top (x 0)), ?_,
    hdist_lt, ?_⟩
  · intro y hybpm hy0
    have hy1 : y 1 ∈ brox (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) f (x 0) := by
      simpa [hy0] using (isBPMIterates_iff.mp hybpm).1 0
    exact hbrox_eq_a (x 0) ((hball_iff (x 0) a).mpr (by norm_num [a, x]))
      (by norm_num [x]) (y 1) hy1
  · intro hanti
    exact not_le_of_gt hdist_lt (hanti (Nat.zero_le 1))

end Counterexample

end Papers.arxiv_2604_13483
