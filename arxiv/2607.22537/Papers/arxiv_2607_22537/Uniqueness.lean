/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alekos Cecchin, Luca Di Persio, Nicola
   Fraccarolo, "A uniqueness result for finite-state mean field games with non-separable
   Hamiltonian", arXiv:2607.22537, https://arxiv.org/abs/2607.22537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22537.MFGSystem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniqueness of Solutions for Finite-State Mean Field Games

Formalization of the duality-gap uniqueness proof (Section 2.3) from
Alekos Cecchin, Luca Di Persio, and Nicola Fraccarolo, *A uniqueness result for finite-state
mean field games with non-separable Hamiltonian* (`arXiv:2607.22537`, `Submission_arXiv.tex`).

## Main declarations

* **Duality gap and derivative decomposition**: `Papers.arxiv_2607_22537.dualityGap`,
  `Papers.arxiv_2607_22537.dualityGap_zero_of_eq`,
  `Papers.arxiv_2607_22537.dualityGap_terminal_nonneg`, `Papers.arxiv_2607_22537.termA`,
  `Papers.arxiv_2607_22537.termB`, `Papers.arxiv_2607_22537.termC`,
  `Papers.arxiv_2607_22537.hasDerivAt_dualityGap`.
* **Termwise and derivative bounds**: `Papers.arxiv_2607_22537.termA_le`,
  `Papers.arxiv_2607_22537.termA_le_sq`, `Papers.arxiv_2607_22537.termB_le`,
  `Papers.arxiv_2607_22537.abs_termC_le`,
  `Papers.arxiv_2607_22537.neg_half_sq_add_mul_sub_le_zero`,
  `Papers.arxiv_2607_22537.uniquenessThresholdSharp`,
  `Papers.arxiv_2607_22537.uniquenessThresholdSharp_le_of_isUniquenessParamBound`,
  `Papers.arxiv_2607_22537.dualityGap_deriv_le`.
* **Flow and HJB uniqueness**: `Papers.arxiv_2607_22537.flow_eq_of_mfg`,
  `Papers.arxiv_2607_22537.hjb_eq_of_flow_eq`, `Papers.arxiv_2607_22537.mfg_uniqueness_sharp`,
  `Papers.arxiv_2607_22537.mfg_uniqueness`,
  `Papers.arxiv_2607_22537.mfg_uniqueness_of_grad_bound`.

## Source correspondence

Read against `Submission_arXiv.tex` (`arXiv:2607.22537`):

* `\label{sec:uniqueness}` (lines 318–610): `dualityGap`–`mfg_uniqueness_of_grad_bound`.

## Formalization Notes

In intermediate display lines of `\label{sec:uniqueness}` in `Submission_arXiv.tex`:
* Line 359 omits the superscript `y` on `\Delta \tilde{u}(x)` (restored on line 367).
* Line 382 prints `+` instead of `-` before
  `\tilde{\mu}(x)([\Delta^y \tilde{u}(x)]_- + b(x,\tilde{\mu}))` (corrected on line 388).
* Lines 579 and 592 use the sharper threshold `(d - 1)(9 d L_b^2 + 2 \|\Delta u\|_\infty L_b)`
  (`Papers.arxiv_2607_22537.uniquenessThresholdSharp`), while `(A4)` (line 305) states the
  slightly larger threshold `d(d - 1)(9 L_b^2 + 2 \|\Delta u\|_\infty L_b)`. Both thresholds
  are proved here.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace Papers.arxiv_2607_22537

/-! ### Duality gap function and derivative decomposition -/

section DualityGap

variable {S : Type*} [Fintype S]

/-- Lasry–Lions duality gap
`dualityGap u uTilde μ μTilde t = ∑ x, (u t x - uTilde t x) * (μ t x - μTilde t x)`. -/
def dualityGap (u uTilde : ℝ → S → ℝ) (μ μTilde : ℝ → EuclideanSpace ℝ S) (t : ℝ) : ℝ :=
  ∑ x : S, (u t x - uTilde t x) * (μ t x - μTilde t x)

/-- Definitional unfolding of `dualityGap`. -/
theorem dualityGap_def (u uTilde : ℝ → S → ℝ) (μ μTilde : ℝ → EuclideanSpace ℝ S) (t : ℝ) :
    dualityGap u uTilde μ μTilde t =
      ∑ x : S, (u t x - uTilde t x) * (μ t x - μTilde t x) := rfl

/-- Vanishing of `dualityGap` at `t = 0` when `μ 0 = μTilde 0`. -/
theorem dualityGap_zero_of_eq (u uTilde : ℝ → S → ℝ) {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (h0 : μ 0 = μTilde 0) :
    dualityGap u uTilde μ μTilde 0 = 0 := by
  rw [dualityGap_def]
  exact Finset.sum_eq_zero fun x _ ↦ by simp [h0]

/-- Nonnegativity of `dualityGap` at terminal time `T` under monotone terminal cost `g`. -/
theorem dualityGap_terminal_nonneg {T : ℝ} {g : S → EuclideanSpace ℝ S → ℝ}
    {u uTilde : ℝ → S → ℝ} {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (hg : IsMonotoneTerminalCost g)
    (hμT : μ T ∈ Convex.probSimplex S) (hμTildeT : μTilde T ∈ Convex.probSimplex S)
    (huT : ∀ x : S, u T x = g x (μ T)) (huTildeT : ∀ x : S, uTilde T x = g x (μTilde T)) :
    0 ≤ dualityGap u uTilde μ μTilde T := by
  rw [dualityGap_def]
  simp_rw [huT, huTildeT]
  exact (isMonotoneTerminalCost_iff.1 hg) (μ T) hμT (μTilde T) hμTildeT

/-- Continuity of `dualityGap` on `[0, T]` from continuity of the value functions and flows. -/
theorem continuousOn_dualityGap {T : ℝ} {u uTilde : ℝ → S → ℝ}
    {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (hu : ∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Icc 0 T))
    (huTilde : ∀ x : S, ContinuousOn (fun t ↦ uTilde t x) (Set.Icc 0 T))
    (hμ : ContinuousOn μ (Set.Icc 0 T))
    (hμTilde : ContinuousOn μTilde (Set.Icc 0 T)) :
    ContinuousOn (dualityGap u uTilde μ μTilde) (Set.Icc 0 T) := by
  have hcoord : ContinuousOn
      (fun t ↦ ∑ x : S, (u t x - uTilde t x) * (μ t x - μTilde t x)) (Set.Icc 0 T) := by
    refine continuousOn_finsetSum Finset.univ fun x _ ↦ ?_
    have hμx : ContinuousOn (fun t ↦ μ t x) (Set.Icc 0 T) :=
      (EuclideanSpace.proj x).continuous.comp_continuousOn hμ
    have hμTx : ContinuousOn (fun t ↦ μTilde t x) (Set.Icc 0 T) :=
      (EuclideanSpace.proj x).continuous.comp_continuousOn hμTilde
    exact ((hu x).sub (huTilde x)).mul (hμx.sub hμTx)
  have heq : dualityGap u uTilde μ μTilde =
      fun t ↦ ∑ x : S, (u t x - uTilde t x) * (μ t x - μTilde t x) :=
    funext fun t ↦ dualityGap_def u uTilde μ μTilde t
  rw [heq]; exact hcoord

/-- First derivative block `(A)` in the decomposition of `(dualityGap)'`. -/
def termA [DecidableEq S] (u uTilde : ℝ → S → ℝ) (μ μTilde : ℝ → EuclideanSpace ℝ S)
    (t : ℝ) : ℝ :=
  ∑ x : S, ∑ y ∈ Finset.univ.erase x, (((1 / 2 : ℝ) * negPart (finDiff (u t) y x) ^ 2 -
      (1 / 2 : ℝ) * negPart (finDiff (uTilde t) y x) ^ 2) * (μ t x - μTilde t x) +
    (finDiff (u t) y x - finDiff (uTilde t) y x) *
      (μ t x * negPart (finDiff (u t) y x) - μTilde t x * negPart (finDiff (uTilde t) y x)))

/-- Definitional unfolding of `termA`. -/
theorem termA_def [DecidableEq S] (u uTilde : ℝ → S → ℝ) (μ μTilde : ℝ → EuclideanSpace ℝ S)
    (t : ℝ) :
    termA u uTilde μ μTilde t = ∑ x : S, ∑ y ∈ Finset.univ.erase x,
      (((1 / 2 : ℝ) * negPart (finDiff (u t) y x) ^ 2 -
          (1 / 2 : ℝ) * negPart (finDiff (uTilde t) y x) ^ 2) * (μ t x - μTilde t x) +
        (finDiff (u t) y x - finDiff (uTilde t) y x) *
          (μ t x * negPart (finDiff (u t) y x) -
            μTilde t x * negPart (finDiff (uTilde t) y x))) := rfl

/-- Rearranged form of `termA` grouping terms by `μ t x` and `-μTilde t x`. -/
theorem termA_eq_sum_sub [DecidableEq S] (u uTilde : ℝ → S → ℝ)
    (μ μTilde : ℝ → EuclideanSpace ℝ S) (t : ℝ) :
    termA u uTilde μ μTilde t = ∑ x : S, ∑ y ∈ Finset.univ.erase x,
      (μ t x * ((1 / 2 : ℝ) * negPart (finDiff (u t) y x) ^ 2 -
          (1 / 2 : ℝ) * negPart (finDiff (uTilde t) y x) ^ 2 +
          negPart (finDiff (u t) y x) * (finDiff (u t) y x - finDiff (uTilde t) y x)) -
        μTilde t x * ((1 / 2 : ℝ) * negPart (finDiff (u t) y x) ^ 2 -
          (1 / 2 : ℝ) * negPart (finDiff (uTilde t) y x) ^ 2 +
          negPart (finDiff (uTilde t) y x) * (finDiff (u t) y x - finDiff (uTilde t) y x))) := by
  rw [termA_def]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Second derivative block `(B)` in the decomposition of `(dualityGap)'`. -/
def termB (f : S → EuclideanSpace ℝ S → ℝ) (μ μTilde : ℝ → EuclideanSpace ℝ S) (t : ℝ) : ℝ :=
  ∑ x : S, (-f x (μ t) + f x (μTilde t)) * (μ t x - μTilde t x)

/-- Definitional unfolding of `termB`. -/
theorem termB_def (f : S → EuclideanSpace ℝ S → ℝ) (μ μTilde : ℝ → EuclideanSpace ℝ S) (t : ℝ) :
    termB f μ μTilde t = ∑ x : S, (-f x (μ t) + f x (μTilde t)) * (μ t x - μTilde t x) := rfl

/-- Negated-difference form of `termB`. -/
theorem termB_eq_neg_sum (f : S → EuclideanSpace ℝ S → ℝ)
    (μ μTilde : ℝ → EuclideanSpace ℝ S) (t : ℝ) :
    termB f μ μTilde t = -∑ x : S, (f x (μ t) - f x (μTilde t)) * (μ t x - μTilde t x) := by
  rw [termB_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Third derivative block `(C)` in the decomposition of `(dualityGap)'`. -/
def termC [DecidableEq S] (b : S → EuclideanSpace ℝ S → ℝ) (u uTilde : ℝ → S → ℝ)
    (μ μTilde : ℝ → EuclideanSpace ℝ S) (t : ℝ) : ℝ :=
  ∑ x : S, ∑ y ∈ Finset.univ.erase x,
    ((-b x (μ t) * finDiff (u t) y x + b x (μTilde t) * finDiff (uTilde t) y x) *
        (μ t x - μTilde t x) +
      (finDiff (u t) y x - finDiff (uTilde t) y x) *
        (μ t x * b x (μ t) - μTilde t x * b x (μTilde t)))

/-- Definitional unfolding of `termC`. -/
theorem termC_def [DecidableEq S] (b : S → EuclideanSpace ℝ S → ℝ) (u uTilde : ℝ → S → ℝ)
    (μ μTilde : ℝ → EuclideanSpace ℝ S) (t : ℝ) :
    termC b u uTilde μ μTilde t = ∑ x : S, ∑ y ∈ Finset.univ.erase x,
      ((-b x (μ t) * finDiff (u t) y x + b x (μTilde t) * finDiff (uTilde t) y x) *
          (μ t x - μTilde t x) +
        (finDiff (u t) y x - finDiff (uTilde t) y x) *
          (μ t x * b x (μ t) - μTilde t x * b x (μTilde t))) := rfl

/-- Factored form of `termC` isolating `b x (μ t) - b x (μTilde t)`. -/
theorem termC_eq [DecidableEq S] (b : S → EuclideanSpace ℝ S → ℝ) (u uTilde : ℝ → S → ℝ)
    (μ μTilde : ℝ → EuclideanSpace ℝ S) (t : ℝ) :
    termC b u uTilde μ μTilde t = ∑ x : S, ∑ y ∈ Finset.univ.erase x,
      (b x (μ t) - b x (μTilde t)) *
        (finDiff (u t) y x * μTilde t x - finDiff (uTilde t) y x * μ t x) := by
  rw [termC_def]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private lemma sum_erase_comm [DecidableEq S] (F : S → S → ℝ) :
    ∑ x : S, ∑ y ∈ Finset.univ.erase x, F x y =
      ∑ x : S, ∑ y ∈ Finset.univ.erase x, F y x := by
  have hrewrite (G : S → S → ℝ) : ∑ x : S, ∑ y ∈ Finset.univ.erase x, G x y =
      ∑ x : S, ∑ y : S, (if y ≠ x then G x y else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext y; simp [Finset.mem_erase, Finset.mem_filter]) fun _ _ ↦ rfl
  rw [hrewrite F, hrewrite (fun x y ↦ F y x), Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : x = y <;> simp [h, ne_comm]

private lemma sum_kolmogorov_mul [DecidableEq S] (w : S → ℝ) (r : S → S → ℝ) :
    ∑ x : S, w x * ∑ y ∈ Finset.univ.erase x, (r y x - r x y) =
      ∑ x : S, ∑ y ∈ Finset.univ.erase x, (w y - w x) * r x y := by
  have h1 : ∑ x : S, w x * ∑ y ∈ Finset.univ.erase x, (r y x - r x y) =
      ∑ x : S, ∑ y ∈ Finset.univ.erase x, w x * r y x -
        ∑ x : S, ∑ y ∈ Finset.univ.erase x, w x * r x y := by
    simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [h1, sum_erase_comm (fun x y ↦ w x * r y x), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Derivative formula for the duality gap `dualityGap` along two MFG solutions on `(0, T)`. -/
theorem hasDerivAt_dualityGap [DecidableEq S] {T : ℝ}
    {f g b : S → EuclideanSpace ℝ S → ℝ} {μ₀ : EuclideanSpace ℝ S}
    {u uTilde : ℝ → S → ℝ} {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (hsol : IsMFGSolution T f g b μ₀ u μ)
    (hsolTilde : IsMFGSolution T f g b μ₀ uTilde μTilde)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (dualityGap u uTilde μ μTilde)
      (termA u uTilde μ μTilde t + termB f μ μTilde t + termC b u uTilde μ μTilde t) t := by
  rcases isMFGSolution_iff.1 hsol with ⟨_, _, _, hu_hjb, hμ_kol, _, _⟩
  rcases isMFGSolution_iff.1 hsolTilde with ⟨_, _, _, huT_hjb, hμT_kol, _, _⟩
  let du' : S → ℝ := fun x ↦
    (hamiltonian x b (μ t) (finDiffVec (u t) x) - f x (μ t)) -
      (hamiltonian x b (μTilde t) (finDiffVec (uTilde t) x) - f x (μTilde t))
  let dμ' : S → ℝ := fun x ↦
    (∑ y ∈ Finset.univ.erase x,
        (μ t y * (negPart (finDiff (u t) x y) + b y (μ t)) -
          μ t x * (negPart (finDiff (u t) y x) + b x (μ t)))) -
      (∑ y ∈ Finset.univ.erase x,
        (μTilde t y * (negPart (finDiff (uTilde t) x y) + b y (μTilde t)) -
          μTilde t x * (negPart (finDiff (uTilde t) y x) + b x (μTilde t))))
  have hsum : HasDerivAt (dualityGap u uTilde μ μTilde)
      (∑ x : S, (du' x * (μ t x - μTilde t x) + (u t x - uTilde t x) * dμ' x)) t := by
    have heq : dualityGap u uTilde μ μTilde =
        fun s ↦ ∑ x : S, (u s x - uTilde s x) * (μ s x - μTilde s x) :=
      funext fun s ↦ dualityGap_def u uTilde μ μTilde s
    rw [heq]
    exact HasDerivAt.fun_sum fun x _ ↦
      HasDerivAt.fun_mul ((hu_hjb t ht x).fun_sub (huT_hjb t ht x))
        ((hμ_kol t ht x).fun_sub (hμT_kol t ht x))
  have hI_x (x : S) : du' x * (μ t x - μTilde t x) =
      (∑ y ∈ Finset.univ.erase x, (((1 / 2 : ℝ) * negPart (finDiff (u t) y x) ^ 2 -
            b x (μ t) * finDiff (u t) y x) - ((1 / 2 : ℝ) * negPart (finDiff (uTilde t) y x) ^ 2 -
            b x (μTilde t) * finDiff (uTilde t) y x)) * (μ t x - μTilde t x)) +
        (-f x (μ t) + f x (μTilde t)) * (μ t x - μTilde t x) := by
    have hsplit : ∀ A B f1 f2 m : ℝ, ((A - f1) - (B - f2)) * m = (A - B) * m + (-f1 + f2) * m :=
      fun _ _ _ _ _ ↦ by ring
    simp only [du', hamiltonian_def, finDiffVec_apply]
    rw [hsplit, ← Finset.sum_sub_distrib, Finset.sum_mul]
  have hI : ∑ x : S, du' x * (μ t x - μTilde t x) =
      (∑ x : S, ∑ y ∈ Finset.univ.erase x, (((1 / 2 : ℝ) * negPart (finDiff (u t) y x) ^ 2 -
            b x (μ t) * finDiff (u t) y x) - ((1 / 2 : ℝ) * negPart (finDiff (uTilde t) y x) ^ 2 -
            b x (μTilde t) * finDiff (uTilde t) y x)) * (μ t x - μTilde t x)) +
        termB f μ μTilde t := by
    simp_rw [hI_x, Finset.sum_add_distrib, termB_def]
  have hII : ∑ x : S, (u t x - uTilde t x) * dμ' x =
      ∑ x : S, ∑ y ∈ Finset.univ.erase x, (finDiff (u t) y x - finDiff (uTilde t) y x) *
        (μ t x * (negPart (finDiff (u t) y x) + b x (μ t)) -
          μTilde t x * (negPart (finDiff (uTilde t) y x) + b x (μTilde t))) := by
    have hsplit : ∑ x : S, (u t x - uTilde t x) * dμ' x =
        (∑ x : S, (u t x - uTilde t x) * ∑ y ∈ Finset.univ.erase x,
          (μ t y * (negPart (finDiff (u t) x y) + b y (μ t)) -
            μ t x * (negPart (finDiff (u t) y x) + b x (μ t)))) -
        (∑ x : S, (u t x - uTilde t x) * ∑ y ∈ Finset.univ.erase x,
          (μTilde t y * (negPart (finDiff (uTilde t) x y) + b y (μTilde t)) -
            μTilde t x * (negPart (finDiff (uTilde t) y x) + b x (μTilde t)))) := by
      simp only [dμ', mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, sum_kolmogorov_mul (fun x ↦ u t x - uTilde t x)
        (fun x y ↦ μ t x * (negPart (finDiff (u t) y x) + b x (μ t))),
      sum_kolmogorov_mul (fun x ↦ u t x - uTilde t x)
        (fun x y ↦ μTilde t x * (negPart (finDiff (uTilde t) y x) + b x (μTilde t))),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by simp only [finDiff_def]; ring
  have hid : ∑ x : S, (du' x * (μ t x - μTilde t x) + (u t x - uTilde t x) * dμ' x) =
      termA u uTilde μ μTilde t + termB f μ μTilde t + termC b u uTilde μ μTilde t := by
    rw [Finset.sum_add_distrib, hI, hII, termA_def, termC_def]
    set s1 := ∑ x : S, ∑ y ∈ Finset.univ.erase x, (((1 / 2 : ℝ) * negPart (finDiff (u t) y x) ^ 2 -
        b x (μ t) * finDiff (u t) y x) - ((1 / 2 : ℝ) * negPart (finDiff (uTilde t) y x) ^ 2 -
        b x (μTilde t) * finDiff (uTilde t) y x)) * (μ t x - μTilde t x)
    set s2 := ∑ x : S, ∑ y ∈ Finset.univ.erase x, (finDiff (u t) y x - finDiff (uTilde t) y x) *
      (μ t x * (negPart (finDiff (u t) y x) + b x (μ t)) -
        μTilde t x * (negPart (finDiff (uTilde t) y x) + b x (μTilde t)))
    have hcomb : s1 + s2 =
        (∑ x : S, ∑ y ∈ Finset.univ.erase x, (((1 / 2 : ℝ) * negPart (finDiff (u t) y x) ^ 2 -
            (1 / 2 : ℝ) * negPart (finDiff (uTilde t) y x) ^ 2) * (μ t x - μTilde t x) +
          (finDiff (u t) y x - finDiff (uTilde t) y x) * (μ t x * negPart (finDiff (u t) y x) -
            μTilde t x * negPart (finDiff (uTilde t) y x)))) +
        (∑ x : S, ∑ y ∈ Finset.univ.erase x, ((-b x (μ t) * finDiff (u t) y x +
            b x (μTilde t) * finDiff (uTilde t) y x) * (μ t x - μTilde t x) +
          (finDiff (u t) y x - finDiff (uTilde t) y x) *
            (μ t x * b x (μ t) - μTilde t x * b x (μTilde t)))) := by
      simp only [s1, s2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    linarith
  exact hid ▸ hsum

end DualityGap

/-! ### Termwise bounds and derivative inequality -/

section TermBounds

variable {S : Type*} [Fintype S]

/-- Termwise upper bound on `termA` with linear simplex weights `μ t x` and `μTilde t x`. -/
theorem termA_le [DecidableEq S] {u uTilde : ℝ → S → ℝ}
    {μ μTilde : ℝ → EuclideanSpace ℝ S} {t : ℝ}
    (hμt : μ t ∈ Convex.probSimplex S) (hμTt : μTilde t ∈ Convex.probSimplex S) :
    termA u uTilde μ μTilde t ≤ ∑ x : S, ∑ y ∈ Finset.univ.erase x,
      (-(1 / 2 : ℝ) * μ t x * (negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)) ^ 2 -
        (1 / 2 : ℝ) * μTilde t x *
          (negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)) ^ 2) := by
  have h1 := (Convex.mem_probSimplex_iff.1 hμt).1
  have h2 := (Convex.mem_probSimplex_iff.1 hμTt).1
  rw [termA_eq_sum_sub]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  have hfirst := mul_le_mul_of_nonneg_left
    (half_negPart_sq_sub_add_negPart_mul_le (finDiff (u t) y x) (finDiff (uTilde t) y x)) (h1 x)
  have hsecond := mul_le_mul_of_nonneg_left
    (le_half_negPart_sq_sub_add_negPart_mul (finDiff (u t) y x) (finDiff (uTilde t) y x)) (h2 x)
  linarith

/-- Squared-weight upper bound on `termA` using `μ t x ^ 2 ≤ μ t x` and
`μTilde t x ^ 2 ≤ μTilde t x` on `Convex.probSimplex S`. -/
theorem termA_le_sq [DecidableEq S] {u uTilde : ℝ → S → ℝ}
    {μ μTilde : ℝ → EuclideanSpace ℝ S} {t : ℝ}
    (hμt : μ t ∈ Convex.probSimplex S) (hμTt : μTilde t ∈ Convex.probSimplex S) :
    termA u uTilde μ μTilde t ≤ ∑ x : S, ∑ y ∈ Finset.univ.erase x,
      (-(1 / 2 : ℝ) * (μ t x) ^ 2 *
          (negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)) ^ 2 -
        (1 / 2 : ℝ) * (μTilde t x) ^ 2 *
          (negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)) ^ 2) := by
  refine (termA_le hμt hμTt).trans (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
  have h1 := (Convex.mem_probSimplex_iff.1 hμt).1 x
  have h1' := Convex.coord_le_one_of_mem_probSimplex hμt x
  have h2 := (Convex.mem_probSimplex_iff.1 hμTt).1 x
  have h2' := Convex.coord_le_one_of_mem_probSimplex hμTt x
  have hsq1 : (μ t x) ^ 2 ≤ μ t x := by nlinarith
  have hsq2 : (μTilde t x) ^ 2 ≤ μTilde t x := by nlinarith
  have hD : 0 ≤ (negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)) ^ 2 := sq_nonneg _
  nlinarith

/-- Upper bound on `termB` from strong $L^1$ monotonicity `(A1)` of `f`. -/
theorem termB_le {f : S → EuclideanSpace ℝ S → ℝ} {Cf : ℝ}
    {μ μTilde : ℝ → EuclideanSpace ℝ S} {t : ℝ}
    (hf : IsStrongL1Monotone f Cf)
    (hμt : μ t ∈ Convex.probSimplex S) (hμTt : μTilde t ∈ Convex.probSimplex S) :
    termB f μ μTilde t ≤ -Cf * l1Dist (μ t) (μTilde t) ^ 2 := by
  rw [termB_eq_neg_sum]
  have hmono := (isStrongL1Monotone_iff.1 hf).2 (μ t) hμt (μTilde t) hμTt
  linarith

private lemma prod_erase_le_one [DecidableEq S] {ν : EuclideanSpace ℝ S}
    (hν : ν ∈ Convex.probSimplex S) (x : S) :
    ∏ z ∈ Finset.univ.erase x, ν z ≤ 1 :=
  Finset.prod_le_one₀ (fun z _ ↦ (Convex.mem_probSimplex_iff.1 hν).1 z)
    (fun z _ ↦ Convex.coord_le_one_of_mem_probSimplex hν z)

private lemma prod_erase_le_coord [DecidableEq S] {ν : EuclideanSpace ℝ S}
    (hν : ν ∈ Convex.probSimplex S) {x y : S} (hxy : x ∈ Finset.univ.erase y) :
    ∏ z ∈ Finset.univ.erase y, ν z ≤ ν x := by
  have hnonneg := (Convex.mem_probSimplex_iff.1 hν).1
  have hsub : ∏ z ∈ (Finset.univ.erase y).erase x, ν z ≤ 1 :=
    Finset.prod_le_one₀ (fun z _ ↦ hnonneg z)
      (fun z _ ↦ Convex.coord_le_one_of_mem_probSimplex hν z)
  rw [← Finset.mul_prod_erase (Finset.univ.erase y) (fun z ↦ ν z) hxy]
  exact mul_le_of_le_one_right (hnonneg x) hsub

private lemma abs_termC_le_split [DecidableEq S] {b : S → EuclideanSpace ℝ S → ℝ} {Lb : ℝ}
    {u uTilde : ℝ → S → ℝ} {μ μTilde : ℝ → EuclideanSpace ℝ S} {t : ℝ}
    (hLb : 0 ≤ Lb) (hb : IsInteractionLip b Lb)
    (hμt : μ t ∈ Convex.probSimplex S) (hμTt : μTilde t ∈ Convex.probSimplex S) :
    |termC b u uTilde μ μTilde t| ≤
      (∑ x : S, ∑ y ∈ Finset.univ.erase x,
        Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
          l1Dist (μ t) (μTilde t) * μ t x *
          |negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)|) +
      (∑ x : S, ∑ y ∈ Finset.univ.erase x,
        Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
          l1Dist (μ t) (μTilde t) * μ t x *
          |posPart (finDiff (u t) y x) - posPart (finDiff (uTilde t) y x)|) +
      (∑ x : S,
        Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
          l1Dist (μ t) (μTilde t) * |μ t x - μTilde t x| *
          ∑ y ∈ Finset.univ.erase x, |finDiff (u t) y x|) := by
  have h1 := (Convex.mem_probSimplex_iff.1 hμt).1
  have h2 := (Convex.mem_probSimplex_iff.1 hμTt).1
  rw [termC_eq]
  have hsum :
      |∑ x : S, ∑ y ∈ Finset.univ.erase x, (b x (μ t) - b x (μTilde t)) *
          (finDiff (u t) y x * μTilde t x - finDiff (uTilde t) y x * μ t x)| ≤
        ∑ x : S, ∑ y ∈ Finset.univ.erase x, |(b x (μ t) - b x (μTilde t)) *
          (finDiff (u t) y x * μTilde t x - finDiff (uTilde t) y x * μ t x)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _)
  have hterm : ∀ x : S, ∀ y ∈ Finset.univ.erase x,
      |(b x (μ t) - b x (μTilde t)) *
          (finDiff (u t) y x * μTilde t x - finDiff (uTilde t) y x * μ t x)| ≤
        Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
          l1Dist (μ t) (μTilde t) * μ t x *
          |negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)| +
        Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
          l1Dist (μ t) (μTilde t) * μ t x *
          |posPart (finDiff (u t) y x) - posPart (finDiff (uTilde t) y x)| +
        Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
          l1Dist (μ t) (μTilde t) * |μ t x - μTilde t x| * |finDiff (u t) y x| := by
    intro x y _
    set W : ℝ := Lb * (∏ z ∈ Finset.univ.erase x, μ t z +
      ∏ z ∈ Finset.univ.erase x, μTilde t z) * l1Dist (μ t) (μTilde t)
    have hW : 0 ≤ W := mul_nonneg (mul_nonneg hLb (add_nonneg
      (Finset.prod_nonneg fun z _ ↦ h1 z) (Finset.prod_nonneg fun z _ ↦ h2 z)))
      (l1Dist_nonneg (μ t) (μTilde t))
    have hdiff_split : |finDiff (u t) y x * μTilde t x - finDiff (uTilde t) y x * μ t x| ≤
        |finDiff (u t) y x| * |μ t x - μTilde t x| +
          μ t x * (|negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)| +
            |posPart (finDiff (u t) y x) - posPart (finDiff (uTilde t) y x)|) := by
      rw [show finDiff (u t) y x * μTilde t x - finDiff (uTilde t) y x * μ t x =
        finDiff (u t) y x * (μTilde t x - μ t x) +
          μ t x * (finDiff (u t) y x - finDiff (uTilde t) y x) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_sub_comm (μTilde t x) (μ t x), abs_of_nonneg (h1 x)]
      gcongr
      · exact h1 x
      · exact abs_sub_le_abs_negPart_sub_add_posPart_sub _ _
    rw [abs_mul]
    exact (mul_le_mul (hb.abs_sub_le x hμt hμTt) hdiff_split (abs_nonneg _) hW).trans_eq (by ring)
  refine (hsum.trans (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦
    hterm x y hy)).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, Finset.mul_sum]

private lemma termC1_le [DecidableEq S] {Lb : ℝ} {u uTilde : ℝ → S → ℝ}
    {μ μTilde : ℝ → EuclideanSpace ℝ S} {t : ℝ}
    (hLb : 0 ≤ Lb) (hμt : μ t ∈ Convex.probSimplex S) (hμTt : μTilde t ∈ Convex.probSimplex S) :
    (∑ x : S, ∑ y ∈ Finset.univ.erase x,
        Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
          l1Dist (μ t) (μTilde t) * μ t x *
          |negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)|) ≤
      ∑ x : S, ∑ y ∈ Finset.univ.erase x,
        2 * Lb * μ t x * |negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)| *
          l1Dist (μ t) (μTilde t) := by
  have h1 := (Convex.mem_probSimplex_iff.1 hμt).1
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  have hprod : ∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z ≤ 2 :=
    (add_le_add (prod_erase_le_one hμt x) (prod_erase_le_one hμTt x)).trans_eq (by norm_num)
  have hmul : Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
        l1Dist (μ t) (μTilde t) * μ t x *
        |negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)| ≤
      Lb * 2 * l1Dist (μ t) (μTilde t) * μ t x *
        |negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)| := by
    gcongr; exacts [h1 x, l1Dist_nonneg _ _]
  exact hmul.trans_eq (by ring)

private lemma termC2_le [DecidableEq S] {Lb : ℝ} {u uTilde : ℝ → S → ℝ}
    {μ μTilde : ℝ → EuclideanSpace ℝ S} {t : ℝ}
    (hLb : 0 ≤ Lb) (hμt : μ t ∈ Convex.probSimplex S) (hμTt : μTilde t ∈ Convex.probSimplex S) :
    (∑ x : S, ∑ y ∈ Finset.univ.erase x,
        Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
          l1Dist (μ t) (μTilde t) * μ t x *
          |posPart (finDiff (u t) y x) - posPart (finDiff (uTilde t) y x)|) ≤
      ∑ x : S, ∑ y ∈ Finset.univ.erase x, Lb * (μ t x + μTilde t x) *
        |negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)| *
        l1Dist (μ t) (μTilde t) := by
  have h1 := (Convex.mem_probSimplex_iff.1 hμt).1
  have hswap :
      (∑ x : S, ∑ y ∈ Finset.univ.erase x,
          Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
            l1Dist (μ t) (μTilde t) * μ t x *
            |posPart (finDiff (u t) y x) - posPart (finDiff (uTilde t) y x)|) =
        ∑ x : S, ∑ y ∈ Finset.univ.erase x,
          Lb * (∏ z ∈ Finset.univ.erase y, μ t z + ∏ z ∈ Finset.univ.erase y, μTilde t z) *
            l1Dist (μ t) (μTilde t) * μ t y *
            |negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)| := by
    simp_rw [posPart_finDiff_eq_negPart]
    exact sum_erase_comm fun x y ↦
      Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
        l1Dist (μ t) (μTilde t) * μ t x *
        |negPart (finDiff (u t) x y) - negPart (finDiff (uTilde t) x y)|
  rw [hswap]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦ ?_
  have hxy : x ∈ Finset.univ.erase y := by
    rw [Finset.mem_erase] at hy ⊢; exact ⟨hy.1.symm, Finset.mem_univ x⟩
  have hprod_mul :
      (∏ z ∈ Finset.univ.erase y, μ t z + ∏ z ∈ Finset.univ.erase y, μTilde t z) * μ t y ≤
        μ t x + μTilde t x :=
    (mul_le_of_le_one_right (add_nonneg (Finset.prod_nonneg fun z _ ↦ h1 z)
        (Finset.prod_nonneg fun z _ ↦ (Convex.mem_probSimplex_iff.1 hμTt).1 z))
      (Convex.coord_le_one_of_mem_probSimplex hμt y)).trans
      (add_le_add (prod_erase_le_coord hμt hxy) (prod_erase_le_coord hμTt hxy))
  have hmul := mul_le_mul_of_nonneg_right hprod_mul (mul_nonneg
    (mul_nonneg hLb (abs_nonneg (negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x))))
    (l1Dist_nonneg (μ t) (μTilde t)))
  linarith

private lemma termC3_le [DecidableEq S] {T Lb : ℝ} {u : ℝ → S → ℝ}
    {μ μTilde : ℝ → EuclideanSpace ℝ S} {t : ℝ}
    (hLb : 0 ≤ Lb) (hcard : 1 < Fintype.card S)
    (hu : ∀ x : S, ContinuousOn (fun s ↦ u s x) (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T)
    (hμt : μ t ∈ Convex.probSimplex S) (hμTt : μTilde t ∈ Convex.probSimplex S) :
    (∑ x : S,
        Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
          l1Dist (μ t) (μTilde t) * |μ t x - μTilde t x| *
          ∑ y ∈ Finset.univ.erase x, |finDiff (u t) y x|) ≤
      2 * ((Fintype.card S : ℝ) - 1) * Lb * gradSupNorm T u * l1Dist (μ t) (μTilde t) ^ 2 := by
  have hG : 0 ≤ gradSupNorm T u := gradSupNorm_nonneg T u
  have hd_ge : 1 ≤ Fintype.card S := Nat.le_of_lt hcard
  calc
    (∑ x : S, Lb * (∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z) *
          l1Dist (μ t) (μTilde t) * |μ t x - μTilde t x| *
          ∑ y ∈ Finset.univ.erase x, |finDiff (u t) y x|)
      ≤ ∑ x : S, Lb * 2 * l1Dist (μ t) (μTilde t) * |μ t x - μTilde t x| *
          (((Fintype.card S : ℝ) - 1) * gradSupNorm T u) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hprod : ∏ z ∈ Finset.univ.erase x, μ t z + ∏ z ∈ Finset.univ.erase x, μTilde t z ≤ 2 :=
          (add_le_add (prod_erase_le_one hμt x) (prod_erase_le_one hμTt x)).trans_eq (by norm_num)
        have hgrad : ∑ y ∈ Finset.univ.erase x, |finDiff (u t) y x| ≤
            ((Fintype.card S : ℝ) - 1) * gradSupNorm T u := by
          refine (Finset.sum_le_sum fun y _ ↦ abs_finDiff_le_gradSupNorm hu ht y x).trans_eq ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
            nsmul_eq_mul, Nat.cast_sub hd_ge, Nat.cast_one]
        have hmul_left : Lb * (∏ z ∈ Finset.univ.erase x, μ t z +
              ∏ z ∈ Finset.univ.erase x, μTilde t z) * l1Dist (μ t) (μTilde t) *
              |μ t x - μTilde t x| ≤ Lb * 2 * l1Dist (μ t) (μTilde t) * |μ t x - μTilde t x| := by
          gcongr; exact l1Dist_nonneg _ _
        exact mul_le_mul hmul_left hgrad (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hLb (by norm_num)) (l1Dist_nonneg _ _))
            (abs_nonneg _))
    _ = 2 * ((Fintype.card S : ℝ) - 1) * Lb * gradSupNorm T u * l1Dist (μ t) (μTilde t) *
          ∑ x : S, |μ t x - μTilde t x| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = 2 * ((Fintype.card S : ℝ) - 1) * Lb * gradSupNorm T u * l1Dist (μ t) (μTilde t) ^ 2 := by
        rw [← l1Dist_eq_sum]; ring

/-- Absolute-value upper bound on `termC` assuming `(A3)` (`IsInteractionLip b Lb`)
and `1 < Fintype.card S`. -/
theorem abs_termC_le [DecidableEq S] {T Lb : ℝ} {b : S → EuclideanSpace ℝ S → ℝ}
    {u uTilde : ℝ → S → ℝ} {μ μTilde : ℝ → EuclideanSpace ℝ S} {t : ℝ}
    (hcard : 1 < Fintype.card S) (hb : IsInteractionLip b Lb)
    (hu : ∀ x : S, ContinuousOn (fun s ↦ u s x) (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T)
    (hμt : μ t ∈ Convex.probSimplex S) (hμTt : μTilde t ∈ Convex.probSimplex S) :
    |termC b u uTilde μ μTilde t| ≤
      (∑ x : S, ∑ y ∈ Finset.univ.erase x,
        (3 * Lb * μ t x * |negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)| *
            l1Dist (μ t) (μTilde t) +
          Lb * μTilde t x * |negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)| *
            l1Dist (μ t) (μTilde t))) +
      2 * ((Fintype.card S : ℝ) - 1) * Lb * gradSupNorm T u * l1Dist (μ t) (μTilde t) ^ 2 := by
  have hLb : 0 ≤ Lb := hb.nonneg_lb hcard
  have hsplit := abs_termC_le_split (u := u) (uTilde := uTilde) hLb hb hμt hμTt
  have hc1 := termC1_le (u := u) (uTilde := uTilde) hLb hμt hμTt
  have hc2 := termC2_le (u := u) (uTilde := uTilde) hLb hμt hμTt
  have hc3 := termC3_le (u := u) (μ := μ) (μTilde := μTilde) hLb hcard hu ht hμt hμTt
  let D : S → S → ℝ := fun x y ↦
    |negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)|
  let B : ℝ := l1Dist (μ t) (μTilde t)
  have hsum12 : (∑ x : S, ∑ y ∈ Finset.univ.erase x, 2 * Lb * μ t x * D x y * B) +
        (∑ x : S, ∑ y ∈ Finset.univ.erase x, Lb * (μ t x + μTilde t x) * D x y * B) =
      ∑ x : S, ∑ y ∈ Finset.univ.erase x,
        (3 * Lb * μ t x * D x y * B + Lb * μTilde t x * D x y * B) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  dsimp [D, B] at hsum12
  linarith

end TermBounds

section Threshold

/-- Quadratic discriminant inequality: `-(1 / 2) * A^2 + c * A * B - (1 / 2) * c^2 * B^2 ≤ 0`. -/
theorem neg_half_sq_add_mul_sub_le_zero (c A B : ℝ) :
    -(1 / 2 : ℝ) * A ^ 2 + c * A * B - (1 / 2 : ℝ) * c ^ 2 * B ^ 2 ≤ 0 := by
  nlinarith [sq_nonneg (A - c * B)]

/-- Sharper uniqueness strong-monotonicity threshold `(d - 1)(9 d L_b^2 + 2 gradU L_b)`. -/
def uniquenessThresholdSharp (S : Type*) [Fintype S] (Lb gradU : ℝ) : ℝ :=
  ((Fintype.card S : ℝ) - 1) * (9 * (Fintype.card S : ℝ) * Lb ^ 2 + 2 * gradU * Lb)

/-- Definitional unfolding of `uniquenessThresholdSharp`. -/
theorem uniquenessThresholdSharp_def (S : Type*) [Fintype S] (Lb gradU : ℝ) :
    uniquenessThresholdSharp S Lb gradU =
      ((Fintype.card S : ℝ) - 1) * (9 * (Fintype.card S : ℝ) * Lb ^ 2 + 2 * gradU * Lb) := rfl

/-- When `Fintype.card S = 1`, `uniquenessThresholdSharp S Lb gradU = 0`. -/
@[simp, grind =] theorem uniquenessThresholdSharp_eq_zero_of_card_eq_one
    {S : Type*} [Fintype S] (hcard : Fintype.card S = 1) (Lb gradU : ℝ) :
    uniquenessThresholdSharp S Lb gradU = 0 := by
  simp [uniquenessThresholdSharp_def, hcard]

/-- Comparison between `uniquenessThresholdSharp` and `(A4)` when `0 ≤ Lb` and `0 ≤ gradU`. -/
theorem uniquenessThresholdSharp_le_card_mul (S : Type*) [Fintype S] {Lb gradU : ℝ}
    (hLb : 0 ≤ Lb) (hgradU : 0 ≤ gradU) :
    uniquenessThresholdSharp S Lb gradU ≤
      (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) * (9 * Lb ^ 2 + 2 * gradU * Lb) := by
  rw [uniquenessThresholdSharp_def]
  nlinarith [sq_nonneg ((Fintype.card S : ℝ) - 1), mul_nonneg hgradU hLb]

/-- Strict bound `uniquenessThresholdSharp S Lb gradU < Cf` under `IsUniquenessParamBound` when
`0 ≤ Lb` and `0 ≤ gradU`. -/
theorem uniquenessThresholdSharp_lt_of_isUniquenessParamBound {S : Type*} [Fintype S]
    {Cf Lb gradU : ℝ} (hLb : 0 ≤ Lb) (hgradU : 0 ≤ gradU)
    (hA4 : IsUniquenessParamBound S Cf Lb gradU) :
    uniquenessThresholdSharp S Lb gradU < Cf :=
  (uniquenessThresholdSharp_le_card_mul S hLb hgradU).trans_lt (isUniquenessParamBound_iff.1 hA4)

/-- Non-strict bound `uniquenessThresholdSharp S Lb gradU ≤ Cf` under `IsUniquenessParamBound`
when `0 ≤ Lb` and `0 ≤ gradU`. -/
theorem uniquenessThresholdSharp_le_of_isUniquenessParamBound {S : Type*} [Fintype S]
    {Cf Lb gradU : ℝ} (hLb : 0 ≤ Lb) (hgradU : 0 ≤ gradU)
    (hA4 : IsUniquenessParamBound S Cf Lb gradU) :
    uniquenessThresholdSharp S Lb gradU ≤ Cf :=
  (uniquenessThresholdSharp_lt_of_isUniquenessParamBound hLb hgradU hA4).le

end Threshold

section DerivBound

variable {S : Type*} [Fintype S]

/-- Quantitative upper bound on `termA + termB + termC` on `(0, T)` for `1 < Fintype.card S`. -/
theorem dualityGap_deriv_le [DecidableEq S] {T Cf Lb : ℝ}
    {f g b : S → EuclideanSpace ℝ S → ℝ} {μ₀ : EuclideanSpace ℝ S}
    {u uTilde : ℝ → S → ℝ} {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (hcard : 1 < Fintype.card S) (hf : IsStrongL1Monotone f Cf) (hb : IsInteractionLip b Lb)
    (hsol : IsMFGSolution T f g b μ₀ u μ)
    (hsolTilde : IsMFGSolution T f g b μ₀ uTilde μTilde)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    termA u uTilde μ μTilde t + termB f μ μTilde t + termC b u uTilde μ μTilde t ≤
      -(Cf - uniquenessThresholdSharp S Lb (gradSupNorm T u)) * l1Dist (μ t) (μTilde t) ^ 2 := by
  rcases isMFGSolution_iff.1 hsol with ⟨hμ_sim, hu_cont, _, _, _, _, _⟩
  rcases isMFGSolution_iff.1 hsolTilde with ⟨hμT_sim, _, _, _, _, _, _⟩
  have ht_cc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
  have hμt : μ t ∈ Convex.probSimplex S := hμ_sim t ht_cc
  have hμTt : μTilde t ∈ Convex.probSimplex S := hμT_sim t ht_cc
  have hA := termA_le_sq (u := u) (uTilde := uTilde) hμt hμTt
  have hB := termB_le (μ := μ) (μTilde := μTilde) hf hμt hμTt
  have hC := (le_abs_self (termC b u uTilde μ μTilde t)).trans
    (abs_termC_le (uTilde := uTilde) hcard hb hu_cont ht_cc hμt hμTt)
  let D : S → S → ℝ := fun x y ↦
    |negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)|
  let B : ℝ := l1Dist (μ t) (μTilde t)
  let qA : S → S → ℝ := fun x y ↦ -(1 / 2 : ℝ) * (μ t x) ^ 2 *
      (negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)) ^ 2 -
    (1 / 2 : ℝ) * (μTilde t x) ^ 2 *
      (negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)) ^ 2
  let qC : S → S → ℝ := fun x y ↦
    3 * Lb * μ t x * D x y * B + Lb * μTilde t x * D x y * B
  have hquad_pair : ∀ x y : S, qA x y + qC x y ≤ 9 * Lb ^ 2 * B ^ 2 := fun x y ↦ by
    have hq1 := neg_half_sq_add_mul_sub_le_zero (3 * Lb) (μ t x * D x y) B
    have hq2 := neg_half_sq_add_mul_sub_le_zero Lb (μTilde t x * D x y) B
    have hsq_nonneg : 0 ≤ Lb ^ 2 * B ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hid (c : ℝ) : (c * D x y) ^ 2 =
        c ^ 2 * (negPart (finDiff (u t) y x) - negPart (finDiff (uTilde t) y x)) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [hid (μ t x)] at hq1; rw [hid (μTilde t x)] at hq2
    dsimp [qA, qC]; linarith
  have hsum_quad : (∑ x : S, ∑ y ∈ Finset.univ.erase x, qA x y) +
        ∑ x : S, ∑ y ∈ Finset.univ.erase x, qC x y ≤
      (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) * (9 * Lb ^ 2 * B ^ 2) := by
    calc
      (∑ x : S, ∑ y ∈ Finset.univ.erase x, qA x y) +
          ∑ x : S, ∑ y ∈ Finset.univ.erase x, qC x y
        = ∑ x : S, ∑ y ∈ Finset.univ.erase x, (qA x y + qC x y) := by
            simp_rw [← Finset.sum_add_distrib]
      _ ≤ ∑ _x : S, ∑ _y ∈ Finset.univ.erase _x, 9 * Lb ^ 2 * B ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hquad_pair x y
      _ = (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) * (9 * Lb ^ 2 * B ^ 2) := by
            have hd_ge : 1 ≤ Fintype.card S := Nat.le_of_lt hcard
            simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hd_ge, Nat.cast_one]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hfinal : (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) * (9 * Lb ^ 2 * B ^ 2) +
        (-Cf * B ^ 2 + 2 * ((Fintype.card S : ℝ) - 1) * Lb * gradSupNorm T u * B ^ 2) =
      -(Cf - uniquenessThresholdSharp S Lb (gradSupNorm T u)) * B ^ 2 := by
    rw [uniquenessThresholdSharp_def]; ring
  dsimp [qA, qC, D, B] at hsum_quad
  linarith

/-- Nonpositivity of `termA + termB + termC` on `(0, T)` when `1 < Fintype.card S` and
`uniquenessThresholdSharp S Lb (gradSupNorm T u) ≤ Cf`. -/
theorem dualityGap_deriv_nonpos [DecidableEq S] {T Cf Lb : ℝ}
    {f g b : S → EuclideanSpace ℝ S → ℝ} {μ₀ : EuclideanSpace ℝ S}
    {u uTilde : ℝ → S → ℝ} {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (hcard : 1 < Fintype.card S) (hf : IsStrongL1Monotone f Cf) (hb : IsInteractionLip b Lb)
    (hsharp : uniquenessThresholdSharp S Lb (gradSupNorm T u) ≤ Cf)
    (hsol : IsMFGSolution T f g b μ₀ u μ)
    (hsolTilde : IsMFGSolution T f g b μ₀ uTilde μTilde)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    termA u uTilde μ μTilde t + termB f μ μTilde t + termC b u uTilde μ μTilde t ≤ 0 := by
  refine (dualityGap_deriv_le hcard hf hb hsol hsolTilde ht).trans ?_
  have hdiff : 0 ≤ Cf - uniquenessThresholdSharp S Lb (gradSupNorm T u) := sub_nonneg.2 hsharp
  nlinarith [sq_nonneg (l1Dist (μ t) (μTilde t))]

end DerivBound

/-! ### Antitonicity, flow equality, HJB uniqueness, and main theorems -/

section UniquenessProof

private lemma eq_of_mem_probSimplex_of_subsingleton {S : Type*} [Fintype S] [Subsingleton S]
    {ν₁ ν₂ : EuclideanSpace ℝ S}
    (h1 : ν₁ ∈ Convex.probSimplex S) (h2 : ν₂ ∈ Convex.probSimplex S) :
    ν₁ = ν₂ := by
  ext z
  have hs1 := (Convex.mem_probSimplex_iff.1 h1).2
  have hs2 := (Convex.mem_probSimplex_iff.1 h2).2
  have hsum (ν : EuclideanSpace ℝ S) : ∑ y : S, ν y = ν z :=
    Finset.sum_eq_single z (fun y _ hy ↦ absurd (Subsingleton.elim y z) hy)
      (fun hz ↦ absurd (Finset.mem_univ z) hz)
  linarith [hsum ν₁, hsum ν₂]

/-- Equality of population flows `μ = μTilde` on `[0, T]` under the sharp parameter condition
`uniquenessThresholdSharp S Lb (gradSupNorm T u) < Cf`. -/
theorem flow_eq_of_mfg {S : Type*} [Fintype S] [DecidableEq S] {T Cf Lb : ℝ}
    {f g b : S → EuclideanSpace ℝ S → ℝ} {μ₀ : EuclideanSpace ℝ S}
    {u uTilde : ℝ → S → ℝ} {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (hf : IsStrongL1Monotone f Cf) (hg : IsMonotoneTerminalCost g)
    (hb : IsInteractionLip b Lb)
    (hsharp : uniquenessThresholdSharp S Lb (gradSupNorm T u) < Cf)
    (hsol : IsMFGSolution T f g b μ₀ u μ)
    (hsolTilde : IsMFGSolution T f g b μ₀ uTilde μTilde) :
    ∀ t ∈ Set.Icc 0 T, μ t = μTilde t := by
  rcases isMFGSolution_iff.1 hsol with ⟨hμ_sim, hu_cont, hμ_cont, _, _, hu_term, hμ_init⟩
  rcases isMFGSolution_iff.1 hsolTilde with
    ⟨hμT_sim, huT_cont, hμT_cont, _, _, huT_term, hμT_init⟩
  by_cases hcard : 1 < Fintype.card S
  · by_cases hT : 0 < T
    · have hcont := continuousOn_dualityGap hu_cont huT_cont hμ_cont hμT_cont
      have hderiv : ∀ t ∈ interior (Set.Icc 0 T),
          HasDerivWithinAt (dualityGap u uTilde μ μTilde)
            (termA u uTilde μ μTilde t + termB f μ μTilde t + termC b u uTilde μ μTilde t)
            (interior (Set.Icc 0 T)) t := fun t ht ↦ by
        rw [interior_Icc] at ht; exact (hasDerivAt_dualityGap hsol hsolTilde ht).hasDerivWithinAt
      have hnonpos : ∀ t ∈ interior (Set.Icc 0 T),
          termA u uTilde μ μTilde t + termB f μ μTilde t + termC b u uTilde μ μTilde t ≤ 0 :=
        fun t ht ↦ by
          rw [interior_Icc] at ht
          exact dualityGap_deriv_nonpos hcard hf hb hsharp.le hsol hsolTilde ht
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hcont hderiv hnonpos
      have hzero0 := dualityGap_zero_of_eq u uTilde (hμ_init.trans hμT_init.symm)
      have hnonnegT := dualityGap_terminal_nonneg hg (hμ_sim T ⟨hT.le, le_rfl⟩)
        (hμT_sim T ⟨hT.le, le_rfl⟩) hu_term huT_term
      have hphi_zero : ∀ t ∈ Set.Icc 0 T, dualityGap u uTilde μ μTilde t = 0 := fun t ht ↦ by
        linarith [hanti ht ⟨hT.le, le_rfl⟩ ht.2, hanti ⟨le_rfl, hT.le⟩ ht ht.1]
      have hEqOn_Ioo : Set.EqOn μ μTilde (Set.Ioo 0 T) := fun t ht ↦ by
        have hev : Filter.EventuallyEq (nhds t) (dualityGap u uTilde μ μTilde) (fun _ ↦ (0 : ℝ)) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
            hphi_zero s (Set.Ioo_subset_Icc_self hs)
        have hderiv_zero := (hasDerivAt_dualityGap hsol hsolTilde ht).unique
          ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
        have hbd := dualityGap_deriv_le hcard hf hb hsol hsolTilde ht
        rw [hderiv_zero] at hbd
        have hpos_coeff : 0 < Cf - uniquenessThresholdSharp S Lb (gradSupNorm T u) :=
          sub_pos.2 hsharp
        exact l1Dist_eq_zero_iff.1 (sq_eq_zero_iff.1 (le_antisymm
          (by nlinarith [sq_nonneg (l1Dist (μ t) (μTilde t))]) (sq_nonneg _)))
      exact Set.EqOn.of_subset_closure hEqOn_Ioo hμ_cont hμT_cont
        Set.Ioo_subset_Icc_self (closure_Ioo hT.ne).symm.subset
    · intro t ht
      have hT0 : T = 0 := le_antisymm (not_lt.1 hT) (ht.1.trans ht.2); subst hT0
      have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
      exact hμ_init.trans hμT_init.symm
  · have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.1 (not_lt.1 hcard)
    exact fun t ht ↦ eq_of_mem_probSimplex_of_subsingleton (hμ_sim t ht) (hμT_sim t ht)

private lemma negPart_le_abs (p : ℝ) : negPart p ≤ |p| := by
  rw [negPart_def]
  exact max_le (neg_le_abs p) (abs_nonneg p)

private lemma hjb_lyapunov_deriv_nonneg {S : Type*} [Fintype S] [DecidableEq S] {T C : ℝ}
    {f b : S → EuclideanSpace ℝ S → ℝ} {u uTilde : ℝ → S → ℝ}
    {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (hC : 0 ≤ C) (hb_bd : ∀ x : S, ∀ ν ∈ Convex.probSimplex S, |b x ν| ≤ C)
    (hμ : ∀ t ∈ Set.Icc 0 T, μ t ∈ Convex.probSimplex S)
    (hu_cont : ∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Icc 0 T))
    (huTilde_cont : ∀ x : S, ContinuousOn (fun t ↦ uTilde t x) (Set.Icc 0 T))
    (hu_hjb : ∀ t ∈ Set.Ioo 0 T, ∀ x : S,
      HasDerivAt (fun s ↦ u s x) (hamiltonian x b (μ t) (finDiffVec (u t) x) - f x (μ t)) t)
    (huTilde_hjb : ∀ t ∈ Set.Ioo 0 T, ∀ x : S,
      HasDerivAt (fun s ↦ uTilde s x)
        (hamiltonian x b (μTilde t) (finDiffVec (uTilde t) x) - f x (μTilde t)) t)
    (hμ_eq : ∀ t ∈ Set.Icc 0 T, μ t = μTilde t)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    let K₀ := (1 / 2 : ℝ) * (gradSupNorm T u + gradSupNorm T uTilde) + C
    let M := 4 * (Fintype.card S : ℝ) * K₀
    let dw := fun x : S ↦
      (hamiltonian x b (μ t) (finDiffVec (u t) x) - f x (μ t)) -
        (hamiltonian x b (μTilde t) (finDiffVec (uTilde t) x) - f x (μTilde t))
    HasDerivAt (fun s ↦ Real.exp (M * s) * ∑ x : S, (u s x - uTilde s x) ^ 2)
      (Real.exp (M * t) *
        (M * ∑ x : S, (u t x - uTilde t x) ^ 2 + ∑ x : S, 2 * (u t x - uTilde t x) * dw x)) t ∧
    0 ≤ Real.exp (M * t) *
      (M * ∑ x : S, (u t x - uTilde t x) ^ 2 + ∑ x : S, 2 * (u t x - uTilde t x) * dw x) := by
  intro K₀ M dw
  have ht_cc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
  have hG : 0 ≤ gradSupNorm T u + gradSupNorm T uTilde :=
    add_nonneg (gradSupNorm_nonneg T u) (gradSupNorm_nonneg T uTilde)
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; linarith
  let w : S → ℝ := fun x ↦ u t x - uTilde t x
  have hsum_deriv : HasDerivAt (fun s ↦ ∑ x : S, (u s x - uTilde s x) ^ 2)
      (∑ x : S, 2 * w x * dw x) t := by
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    have hsub := (hu_hjb t ht x).fun_sub (huTilde_hjb t ht x)
    have hmul := HasDerivAt.fun_mul hsub hsub
    simp_rw [← sq] at hmul; convert hmul using 1; ring
  have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (M * s)) (Real.exp (M * t) * M) t :=
    (Real.hasDerivAt_exp (M * t)).comp t
      (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul M)
  have hprod_deriv : HasDerivAt (fun s ↦ Real.exp (M * s) * ∑ x : S, (u s x - uTilde s x) ^ 2)
      (Real.exp (M * t) * (M * ∑ x : S, w x ^ 2 + ∑ x : S, 2 * w x * dw x)) t := by
    convert hexp_deriv.mul hsum_deriv using 1; ring
  have hdw_bd : ∀ x : S, |dw x| ≤ ∑ y ∈ Finset.univ.erase x, K₀ * (|w y| + |w x|) := by
    intro x
    have hdw_eq : dw x = ∑ y ∈ Finset.univ.erase x,
        ((1 / 2 : ℝ) * (negPart (finDiff (u t) y x) ^ 2 -
            negPart (finDiff (uTilde t) y x) ^ 2) -
          b x (μ t) * (finDiff (u t) y x - finDiff (uTilde t) y x)) := by
      simp only [dw, hμ_eq t ht_cc, hamiltonian_def, finDiffVec_apply,
        sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hdw_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    have hnp1 := (negPart_le_abs _).trans (abs_finDiff_le_gradSupNorm hu_cont ht_cc y x)
    have hnp2 := (negPart_le_abs _).trans (abs_finDiff_le_gradSupNorm huTilde_cont ht_cc y x)
    have hnp_sum : |negPart (finDiff (u t) y x) + negPart (finDiff (uTilde t) y x)| ≤
        gradSupNorm T u + gradSupNorm T uTilde := by
      rw [abs_of_nonneg (add_nonneg (negPart_nonneg _) (negPart_nonneg _))]; linarith
    have hdiff_w : |finDiff (u t) y x - finDiff (uTilde t) y x| ≤ |w y| + |w x| := by
      rw [show finDiff (u t) y x - finDiff (uTilde t) y x = w y - w x by
        simp only [w, finDiff_def]; ring]
      exact abs_sub _ _
    have hterm1 : |(1 / 2 : ℝ) * (negPart (finDiff (u t) y x) ^ 2 -
          negPart (finDiff (uTilde t) y x) ^ 2)| ≤
        (1 / 2 : ℝ) * (gradSupNorm T u + gradSupNorm T uTilde) *
          |finDiff (u t) y x - finDiff (uTilde t) y x| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), sq_sub_sq, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hnp_sum (abs_negPart_sub_le _ _) (abs_nonneg _) hG) (by norm_num)
    have hterm2 : |b x (μ t) * (finDiff (u t) y x - finDiff (uTilde t) y x)| ≤
        C * |finDiff (u t) y x - finDiff (uTilde t) y x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb_bd x (μ t) (hμ t ht_cc)) (abs_nonneg _)
    calc
      |(1 / 2 : ℝ) * (negPart (finDiff (u t) y x) ^ 2 - negPart (finDiff (uTilde t) y x) ^ 2) -
          b x (μ t) * (finDiff (u t) y x - finDiff (uTilde t) y x)|
        ≤ |(1 / 2 : ℝ) * (negPart (finDiff (u t) y x) ^ 2 -
            negPart (finDiff (uTilde t) y x) ^ 2)| +
            |b x (μ t) * (finDiff (u t) y x - finDiff (uTilde t) y x)| := abs_sub _ _
      _ ≤ K₀ * (|w y| + |w x|) :=
          (show _ ≤ K₀ * |finDiff (u t) y x - finDiff (uTilde t) y x| by dsimp [K₀]; linarith).trans
            (mul_le_mul_of_nonneg_left hdiff_w hK₀)
  have hquad_bd : |∑ x : S, 2 * w x * dw x| ≤ M * ∑ x : S, w x ^ 2 := by
    calc
      |∑ x : S, 2 * w x * dw x| ≤ ∑ x : S, 2 * |w x| * |dw x| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun x _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
      _ ≤ ∑ x : S, ∑ y ∈ Finset.univ.erase x, 2 * K₀ * |w x| * (|w y| + |w x|) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hm := mul_le_mul_of_nonneg_left (hdw_bd x)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (w x)))
          rw [Finset.mul_sum] at hm
          exact hm.trans_eq (Finset.sum_congr rfl fun y _ ↦ by ring)
      _ ≤ ∑ x : S, ∑ y ∈ Finset.univ.erase x, (3 * K₀ * w x ^ 2 + K₀ * w y ^ 2) := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
          have hxy : 2 * |w x| * |w y| ≤ w x ^ 2 + w y ^ 2 := by
            nlinarith [sq_nonneg (|w x| - |w y|), sq_abs (w x), sq_abs (w y)]
          have hmul := mul_le_mul_of_nonneg_left hxy hK₀
          rw [show 2 * K₀ * |w x| * (|w y| + |w x|) =
            K₀ * (2 * |w x| * |w y|) + 2 * K₀ * w x ^ 2 by rw [← sq_abs (w x)]; ring]
          linarith
      _ ≤ ∑ x : S, ∑ y : S, (3 * K₀ * w x ^ 2 + K₀ * w y ^ 2) := Finset.sum_le_sum fun x _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x Finset.univ)
            fun y _ _ ↦ add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
              (mul_nonneg hK₀ (sq_nonneg _))
      _ = M * ∑ x : S, w x ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]; simp only [M]; ring
  exact ⟨hprod_deriv, mul_nonneg (Real.exp_pos _).le (by linarith [(neg_le_abs _).trans hquad_bd])⟩

/-- Uniqueness of solutions to the backward HJB equation along equal probability flows
on `[0, T]`. -/
theorem hjb_eq_of_flow_eq {S : Type*} [Fintype S] [DecidableEq S] {T Lb : ℝ}
    {f g b : S → EuclideanSpace ℝ S → ℝ} {u uTilde : ℝ → S → ℝ}
    {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (hb : IsInteractionLip b Lb)
    (hμ : ∀ t ∈ Set.Icc 0 T, μ t ∈ Convex.probSimplex S)
    (hu_cont : ∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Icc 0 T))
    (huTilde_cont : ∀ x : S, ContinuousOn (fun t ↦ uTilde t x) (Set.Icc 0 T))
    (hu_hjb : ∀ t ∈ Set.Ioo 0 T, ∀ x : S,
      HasDerivAt (fun s ↦ u s x) (hamiltonian x b (μ t) (finDiffVec (u t) x) - f x (μ t)) t)
    (huTilde_hjb : ∀ t ∈ Set.Ioo 0 T, ∀ x : S,
      HasDerivAt (fun s ↦ uTilde s x)
        (hamiltonian x b (μTilde t) (finDiffVec (uTilde t) x) - f x (μTilde t)) t)
    (hu_term : ∀ x : S, u T x = g x (μ T))
    (huTilde_term : ∀ x : S, uTilde T x = g x (μTilde T))
    (hμ_eq : ∀ t ∈ Set.Icc 0 T, μ t = μTilde t) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : S, u t x = uTilde t x := by
  by_cases hT : 0 ≤ T
  · obtain ⟨C, hC, hb_bd⟩ := hb.abs_le_const
    let K₀ : ℝ := (1 / 2 : ℝ) * (gradSupNorm T u + gradSupNorm T uTilde) + C
    let M : ℝ := 4 * (Fintype.card S : ℝ) * K₀
    let E : ℝ → ℝ := fun t ↦ Real.exp (M * t) * ∑ x : S, (u t x - uTilde t x) ^ 2
    have hE_cont : ContinuousOn E (Set.Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (continuousOn_finsetSum Finset.univ fun x _ ↦ ((hu_cont x).sub (huTilde_cont x)).pow 2)
    have hmono : MonotoneOn E (Set.Icc 0 T) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hE_cont
        (fun t ht ↦ by rw [interior_Icc] at ht; exact (hjb_lyapunov_deriv_nonneg hC hb_bd hμ
          hu_cont huTilde_cont hu_hjb huTilde_hjb hμ_eq ht).1.hasDerivWithinAt)
        (fun t ht ↦ by rw [interior_Icc] at ht; exact (hjb_lyapunov_deriv_nonneg hC hb_bd hμ
          hu_cont huTilde_cont hu_hjb huTilde_hjb hμ_eq ht).2)
    have hET : E T = 0 := by
      have hsum0 : ∑ x : S, (u T x - uTilde T x) ^ 2 = 0 := Finset.sum_eq_zero fun x _ ↦ by
        rw [hu_term x, huTilde_term x, hμ_eq T ⟨hT, le_rfl⟩, sub_self, zero_pow two_ne_zero]
      simp [E, hsum0]
    intro t ht x
    have hEt_nonneg : 0 ≤ E t :=
      mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hEt_zero : E t = 0 := le_antisymm ((hmono ht ⟨hT, le_rfl⟩ ht.2).trans_eq hET) hEt_nonneg
    have hsum_zero : ∑ z : S, (u t z - uTilde t z) ^ 2 = 0 :=
      (mul_eq_zero.1 hEt_zero).resolve_left (Real.exp_pos _).ne'
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).1 hsum_zero x (Finset.mem_univ x)))
  · exact fun t ht ↦ absurd (ht.1.trans ht.2) (not_le.2 (not_le.1 hT))

/-- Main uniqueness theorem under the sharp threshold
`uniquenessThresholdSharp S Lb (gradSupNorm T u) < Cf`. -/
theorem mfg_uniqueness_sharp {S : Type*} [Fintype S] [DecidableEq S] {T Cf Lb : ℝ}
    {f g b : S → EuclideanSpace ℝ S → ℝ} {μ₀ : EuclideanSpace ℝ S}
    {u uTilde : ℝ → S → ℝ} {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (hT : 0 ≤ T) (hf : IsStrongL1Monotone f Cf) (hg : IsMonotoneTerminalCost g)
    (hb : IsInteractionLip b Lb)
    (hsharp : uniquenessThresholdSharp S Lb (gradSupNorm T u) < Cf)
    (hsol : IsMFGSolution T f g b μ₀ u μ)
    (hsolTilde : IsMFGSolution T f g b μ₀ uTilde μTilde) :
    (∀ t ∈ Set.Icc 0 T, ∀ x : S, u t x = uTilde t x) ∧ (∀ t ∈ Set.Icc 0 T, μ t = μTilde t) := by
  rcases isMFGSolution_iff.1 hsol with ⟨hμ_sim, hu_cont, _, hu_hjb, _, hu_term, hμ_init⟩
  rcases isMFGSolution_iff.1 hsolTilde with ⟨_, huT_cont, _, huT_hjb, _, huT_term, hμT_init⟩
  rcases hT.eq_or_lt with rfl | _
  · have hμ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 0, μ t = μTilde t := fun t ht ↦ by
      have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; exact hμ_init.trans hμT_init.symm
    refine ⟨fun t ht x ↦ ?_, hμ_eq⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
    rw [hu_term x, huT_term x, hμ_eq 0 ⟨le_rfl, le_rfl⟩]
  · have hμ_eq := flow_eq_of_mfg hf hg hb hsharp hsol hsolTilde
    exact ⟨hjb_eq_of_flow_eq hb hμ_sim hu_cont huT_cont hu_hjb huT_hjb
      hu_term huT_term hμ_eq, hμ_eq⟩

/-- Main uniqueness theorem for the finite-state mean field game system under assumptions
`(A1)`–`(A4)`. -/
theorem mfg_uniqueness {S : Type*} [Fintype S] [DecidableEq S] {T Cf Lb : ℝ}
    {f g b : S → EuclideanSpace ℝ S → ℝ} {μ₀ : EuclideanSpace ℝ S}
    {u uTilde : ℝ → S → ℝ} {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (hT : 0 ≤ T) (hf : IsStrongL1Monotone f Cf) (hg : IsMonotoneTerminalCost g)
    (hb : IsInteractionLip b Lb) (hA4 : IsUniquenessParamBound S Cf Lb (gradSupNorm T u))
    (hsol : IsMFGSolution T f g b μ₀ u μ)
    (hsolTilde : IsMFGSolution T f g b μ₀ uTilde μTilde) :
    (∀ t ∈ Set.Icc 0 T, ∀ x : S, u t x = uTilde t x) ∧ (∀ t ∈ Set.Icc 0 T, μ t = μTilde t) := by
  have hsharp : uniquenessThresholdSharp S Lb (gradSupNorm T u) < Cf := by
    by_cases hcard : 1 < Fintype.card S
    · exact uniquenessThresholdSharp_lt_of_isUniquenessParamBound
        (hb.nonneg_lb hcard) (gradSupNorm_nonneg T u) hA4
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (not_lt.1 hcard) with h0 | h1card
      · have : IsEmpty S := Fintype.card_eq_zero_iff.1 h0
        have hsimplex :=
          (Convex.mem_probSimplex_iff.1 ((isMFGSolution_iff.1 hsol).1 0 ⟨le_rfl, hT⟩)).2
        simp at hsimplex
      · rw [uniquenessThresholdSharp_eq_zero_of_card_eq_one h1card]
        have hA4' := isUniquenessParamBound_iff.1 hA4; rw [h1card] at hA4'; simpa using hA4'
  exact mfg_uniqueness_sharp hT hf hg hb hsharp hsol hsolTilde

/-- Uniqueness of finite-state mean field game solutions given an explicit upper bound
`gradSupNorm T u ≤ M` and `(A4)` with `gradU = M`. -/
theorem mfg_uniqueness_of_grad_bound {S : Type*} [Fintype S] [DecidableEq S] {T Cf Lb M : ℝ}
    {f g b : S → EuclideanSpace ℝ S → ℝ} {μ₀ : EuclideanSpace ℝ S}
    {u uTilde : ℝ → S → ℝ} {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (hT : 0 ≤ T) (hf : IsStrongL1Monotone f Cf) (hg : IsMonotoneTerminalCost g)
    (hb : IsInteractionLip b Lb) (hgrad : gradSupNorm T u ≤ M)
    (hA4 : IsUniquenessParamBound S Cf Lb M)
    (hsol : IsMFGSolution T f g b μ₀ u μ)
    (hsolTilde : IsMFGSolution T f g b μ₀ uTilde μTilde) :
    (∀ t ∈ Set.Icc 0 T, ∀ x : S, u t x = uTilde t x) ∧ (∀ t ∈ Set.Icc 0 T, μ t = μTilde t) := by
  have hA4_u : IsUniquenessParamBound S Cf Lb (gradSupNorm T u) := by
    rw [isUniquenessParamBound_iff] at hA4 ⊢
    by_cases hcard : 1 < Fintype.card S
    · have hLb : 0 ≤ Lb := hb.nonneg_lb hcard
      have hd : (1 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast hcard
      have hcoeff : 0 ≤ (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) := by nlinarith
      have hlin : 9 * Lb ^ 2 + 2 * gradSupNorm T u * Lb ≤ 9 * Lb ^ 2 + 2 * M * Lb := by
        nlinarith
      exact (mul_le_mul_of_nonneg_left hlin hcoeff).trans_lt hA4
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (not_lt.1 hcard) with h0 | h1card
      · simpa [h0] using hA4
      · simpa [h1card] using hA4
  exact mfg_uniqueness hT hf hg hb hA4_u hsol hsolTilde

end UniquenessProof

end Papers.arxiv_2607_22537
