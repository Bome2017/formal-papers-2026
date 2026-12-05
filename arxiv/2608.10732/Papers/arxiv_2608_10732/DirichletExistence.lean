module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. Yu. Panov, "On a multi-phase Stefan problem in the half-line with different boundary conditions
at the fixed boundary", arXiv:2608.10732, https://arxiv.org/abs/2608.10732. Original paper
copyright (c) 2026 E. Yu. Panov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_10732.Ansatz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Dirichlet Potential, Coercivity, and Existence of Self-Similar Solutions

Formalizes Section 1.1 of `arXiv:2608.10732`: the variational potential `E_n(ξ)` (`\eqref{5}`),
its gradient identity `∇E_n(ξ) = 0 ↔` Stefan jump system `\eqref{4}`, compactness of sublevel
sets (`Proposition 1.1` / `\label{th1}`, coercivity), attainment of the global minimum, and
existence of self-similar solutions (`Theorem 1.1` / `\label{th1a}`), together with the explicit
self-similar heat ODE and one-sided Stefan jump verification for the ansatz `\eqref{3}`.

## Main declarations

- `Papers.arxiv_2608_10732.dirichletPotential`: variational potential `E_n(ξ)` (`\eqref{5}`).
- `Papers.arxiv_2608_10732.hasDerivAt_dirichletPotential_line`: directional derivative formula
  showing `∇E_n(ξ)` equals `dirichletJumpEqs p n uD ξ`.
- `Papers.arxiv_2608_10732.isCompact_dirichletSublevel`: compactness of `{ξ ∈ Ω_n | E_n(ξ) ≤ c}`
  (`Proposition 1.1` / `\label{th1}`).
- `Papers.arxiv_2608_10732.exists_isMinOn_dirichletPotential`,
  `Papers.arxiv_2608_10732.exists_dirichletJumpEqs_zero`,
  `Papers.arxiv_2608_10732.exists_selfSimilarDirichletSol`: existence of global minimizer and
  self-similar solution (`Theorem 1.1` / `\label{th1a}`).
- `Papers.arxiv_2608_10732.selfSimilarTemp_heatODE`,
  `Papers.arxiv_2608_10732.selfSimilarTemp_stefanJump_iff`: ODE and Stefan jump verification.

## Source correspondence (`EPanov1.tex`, `arXiv:2608.10732`)

- Section 1, Eqs. `\eqref{1}`, `\eqref{St}`, `\eqref{3}`–`\eqref{5}`:
  `dirichletPotential`, `hasDerivAt_dirichletPotential_line`, `selfSimilarTemp_heatODE`,
  `selfSimilarTemp_stefanJump_iff`.
- Section 1.1, `Proposition 1.1`: `isCompact_dirichletSublevel`,
  `exists_isMinOn_dirichletPotential`.
- Section 1.1, `Theorem 1.1`: `exists_dirichletJumpEqs_zero`,
  `exists_selfSimilarDirichletSol`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `Example 2.1`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_10732

/-! ### Variational potential `E_n` (`\eqref{5}`) -/

/-- Variational potential `E_n(ξ)` defined by `EPanov1.tex` `\eqref{5}` on `stefanCone n`. -/
def dirichletPotential (p : StefanParams) (n : ℕ) (uD : ℝ) (ξ : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, p.k i.val * (p.u (i.val + 1) - p.u i.val) *
      Real.log (upperF p ξ i - lowerF p ξ i) -
    p.k n * (uD - p.u n) *
      Real.log (match n with
        | 0 => 1
        | m + 1 => stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) +
    (∑ i : Fin n, p.d (i.val + 1) * (ξ i) ^ 2) / 4

/-- Definitional unfolding of `dirichletPotential`. -/
theorem dirichletPotential_def (p : StefanParams) (n : ℕ) (uD : ℝ) (ξ : Fin n → ℝ) :
    dirichletPotential p n uD ξ =
      -∑ i : Fin n, p.k i.val * (p.u (i.val + 1) - p.u i.val) *
          Real.log (upperF p ξ i - lowerF p ξ i) -
        p.k n * (uD - p.u n) *
          Real.log (match n with
            | 0 => 1
            | m + 1 => stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) +
        (∑ i : Fin n, p.d (i.val + 1) * (ξ i) ^ 2) / 4 := rfl

@[simp]
theorem dirichletPotential_zero (p : StefanParams) (uD : ℝ) (ξ : Fin 0 → ℝ) :
    dirichletPotential p 0 uD ξ = 0 := by
  simp [dirichletPotential_def]

/-- Each phase logarithmic term `-k_i (u_{i+1} - u_i) ln(upperF_i - lowerF_i)` is positive on
`decreasingCone n`. -/
theorem phaseLogTerm_pos (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ stefanCone n) (i : Fin n) :
    0 < -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
      Real.log (upperF p ξ i - lowerF p ξ i)) := by
  have hdiff_pos := upperF_sub_lowerF_pos p hξ.1 i
  have hdiff_lt_one : upperF p ξ i - lowerF p ξ i < 1 := by
    have hlo_gt : -1 < lowerF p ξ i := neg_one_lt_stefanF _
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      rw [upperF_zero, lowerF_eq]
      have hpos : 0 < stefanF (ξ ⟨0, hiv⟩ / p.a 0) :=
        stefanF_pos (div_pos (hξ.2 _) (p.a_pos 0))
      dsimp only
      linarith
    | succ m =>
      rw [upperF_succ, lowerF_eq]
      dsimp only
      have hlo_pos : 0 < stefanF (ξ ⟨m + 1, hiv⟩ / p.a (m + 1)) :=
        stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))
      have hup_lt : stefanF (ξ ⟨m, Nat.lt_of_succ_lt hiv⟩ / p.a (m + 1)) < 1 := stefanF_lt_one _
      linarith
  have hlog_neg : Real.log (upperF p ξ i - lowerF p ξ i) < 0 :=
    Real.log_neg hdiff_pos hdiff_lt_one
  have hku : 0 < p.k i.val * (p.u (i.val + 1) - p.u i.val) :=
    mul_pos (p.k_pos i.val) (p.u_sub_pos i.val)
  nlinarith

/-- On `stefanCone n` with `p.u n ≤ uD`, `0 ≤ dirichletPotential p n uD ξ`. -/
theorem dirichletPotential_nonneg (p : StefanParams) {n : ℕ} {uD : ℝ} (huD : p.u n ≤ uD)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ stefanCone n) :
    0 ≤ dirichletPotential p n uD ξ := by
  cases n with
  | zero => simp
  | succ m =>
    rw [dirichletPotential_def]
    have hsum1 : 0 ≤ -∑ i : Fin (m + 1), p.k i.val * (p.u (i.val + 1) - p.u i.val) *
        Real.log (upperF p ξ i - lowerF p ξ i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_nonneg fun i _ ↦ (phaseLogTerm_pos p hξ i).le
    have hsum2 : 0 ≤ -(p.k (m + 1) * (uD - p.u (m + 1)) *
        Real.log (stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))) := by
      have hpos : 0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
        stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))
      have hlt : stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) < 1 := stefanF_lt_one _
      have hlog : Real.log (stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) ≤ 0 :=
        (Real.log_neg hpos hlt).le
      have hku : 0 ≤ p.k (m + 1) * (uD - p.u (m + 1)) :=
        mul_nonneg (p.k_pos (m + 1)).le (sub_nonneg.mpr huD)
      nlinarith
    have hsum3 : 0 ≤ (∑ i : Fin (m + 1), p.d (i.val + 1) * (ξ i) ^ 2) / 4 := by
      refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by norm_num)
      exact mul_nonneg (p.d_nonneg (i.val + 1) (Nat.succ_pos i.val)) (sq_nonneg _)
    linarith

/-- Strict positivity `0 < dirichletPotential p n uD ξ` for `1 ≤ n`, `p.u n < uD`,
and `ξ ∈ stefanCone n`. -/
theorem dirichletPotential_pos (p : StefanParams) {n : ℕ} (hn : 1 ≤ n) {uD : ℝ} (huD : p.u n < uD)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ stefanCone n) :
    0 < dirichletPotential p n uD ξ := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  rw [dirichletPotential_def]
  have hsum1 : 0 < -∑ i : Fin (m + 1), p.k i.val * (p.u (i.val + 1) - p.u i.val) *
      Real.log (upperF p ξ i - lowerF p ξ i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_pos (fun i _ ↦ phaseLogTerm_pos p hξ i)
      ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩
  have hsum2 : 0 ≤ -(p.k (m + 1) * (uD - p.u (m + 1)) *
      Real.log (stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))) := by
    have hp : 0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
      stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))
    have hlt : stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) < 1 := stefanF_lt_one _
    have hlog := (Real.log_neg hp hlt).le
    have hku : 0 < p.k (m + 1) * (uD - p.u (m + 1)) :=
      mul_pos (p.k_pos (m + 1)) (sub_pos.mpr huD)
    nlinarith
  have hsum3 : 0 ≤ (∑ i : Fin (m + 1), p.d (i.val + 1) * (ξ i) ^ 2) / 4 := by
    refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by norm_num)
    exact mul_nonneg (p.d_nonneg (i.val + 1) (Nat.succ_pos i.val)) (sq_nonneg _)
  linarith

private lemma continuousOn_sum_univ {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    {s : Set α} {f : ι → α → ℝ} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : ι, f i x) s := by
  classical
  have : ∀ S : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert a S ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a S, f i x) = fun x ↦ f a x + ∑ i ∈ S, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]; exact (hf a).add ih
  exact this Finset.univ

/-- Continuity of `dirichletPotential p n uD` on `stefanCone n`. -/
theorem continuousOn_dirichletPotential (p : StefanParams) (n : ℕ) (uD : ℝ) :
    ContinuousOn (dirichletPotential p n uD) (stefanCone n) := by
  cases n with
  | zero =>
    have : dirichletPotential p 0 uD = fun _ ↦ 0 := funext (dirichletPotential_zero p uD)
    rw [this]; exact continuousOn_const
  | succ m =>
    unfold dirichletPotential
    refine ((ContinuousOn.neg ?_).sub ?_).add ?_
    · refine continuousOn_sum_univ fun i ↦ ?_
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ ?_)
      · rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero =>
          have : (fun η : Fin (m + 1) → ℝ ↦ upperF p η ⟨0, hiv⟩ - lowerF p η ⟨0, hiv⟩) =
              fun η ↦ 1 - stefanF (η ⟨0, hiv⟩ / p.a 0) := by
            ext η; rw [upperF_zero, lowerF_eq]
          rw [this]; fun_prop
        | succ k =>
          have : (fun η : Fin (m + 1) → ℝ ↦ upperF p η ⟨k + 1, hiv⟩ - lowerF p η ⟨k + 1, hiv⟩) =
              fun η ↦ stefanF (η ⟨k, Nat.lt_of_succ_lt hiv⟩ / p.a (k + 1)) -
                stefanF (η ⟨k + 1, hiv⟩ / p.a (k + 1)) := by
            ext η; rw [upperF_succ, lowerF_eq]
          rw [this]; fun_prop
      · intro η hη
        exact (upperF_sub_lowerF_pos p hη.1 i).ne'
    · refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ ?_)
      · fun_prop
      · intro η hη
        exact (stefanF_pos (div_pos (hη.2 _) (p.a_pos (m + 1)))).ne'
    · refine ContinuousOn.div_const (continuousOn_sum_univ fun i ↦ ?_) 4
      fun_prop

/-! ### Gradient identity `\nabla E_n(\xi) = 0 \iff` Stefan jump equations `\eqref{4}` -/

private lemma hasDerivAt_stefanF_linear (x v a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ stefanF ((x + t * v) / a)) (deriv stefanF (x / a) * (v / a)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (x + t * v) / a) (v / a) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x).div_const a
  have hcomp := (hasDerivAt_stefanF ((x + 0 * v) / a)).comp 0 hlin
  rw [← deriv_stefanF] at hcomp
  change HasDerivAt (fun t : ℝ ↦ stefanF ((x + t * v) / a)) _ 0 at hcomp
  simpa using hcomp

private lemma hasDerivAt_dirichletPotential_last (p : StefanParams) (n : ℕ) (uD : ℝ) :
    ∀ {ξ : Fin n → ℝ}, ξ ∈ stefanCone n → ∀ (ζ : Fin n → ℝ),
      HasDerivAt
        (fun t : ℝ ↦ -(p.k n * (uD - p.u n) *
          Real.log (match n with
            | 0 => 1
            | m + 1 => stefanF ((ξ + t • ζ) ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))))
        (match n with
          | 0 => 0
          | m + 1 => -(p.k (m + 1) * (uD - p.u (m + 1)) *
              (deriv stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) *
                (ζ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) /
              stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))) 0 := by
  cases n with
  | zero =>
    intro ξ _ ζ
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | succ m =>
    intro ξ hξ ζ
    have hFpos : 0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
      stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))
    have hF : HasDerivAt
        (fun t : ℝ ↦ stefanF ((ξ + t • ζ) ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))
        (deriv stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) *
          (ζ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) 0 :=
      hasDerivAt_stefanF_linear (ξ ⟨m, Nat.lt_succ_self m⟩)
        (ζ ⟨m, Nat.lt_succ_self m⟩) (p.a (m + 1))
    have hlog := hF.log (by simpa using hFpos.ne')
    refine (hlog.const_mul (p.k (m + 1) * (uD - p.u (m + 1)))).neg.congr_deriv ?_
    simp only [zero_smul, add_zero]
    ring

/-- Directional derivative of `dirichletPotential p n uD` at `ξ ∈ stefanCone n` in direction `ζ`:
equals `∑ j : Fin n, dirichletJumpEqs p n uD ξ j * ζ j`. -/
theorem hasDerivAt_dirichletPotential_line (p : StefanParams) (n : ℕ) (uD : ℝ)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ stefanCone n) (ζ : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ dirichletPotential p n uD (ξ + t • ζ))
      (∑ j : Fin n, dirichletJumpEqs p n uD ξ j * ζ j) 0 := by
  cases n with
  | zero =>
    have : (fun t : ℝ ↦ dirichletPotential p 0 uD (ξ + t • ζ)) = fun _ ↦ 0 := by
      ext t; exact dirichletPotential_zero p uD _
    rw [this]; simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | succ m =>
    have hd_term : ∀ i : Fin (m + 1),
        HasDerivAt
          (fun t : ℝ ↦ -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
            Real.log (upperF p (ξ + t • ζ) i - lowerF p (ξ + t • ζ) i)))
          (-(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
            ((if h : 0 < i.val then
                deriv stefanF (ξ ⟨i.val - 1, by omega⟩ / p.a i.val) *
                  (ζ ⟨i.val - 1, by omega⟩ / p.a i.val)
              else 0) -
              deriv stefanF (ξ i / p.a i.val) * (ζ i / p.a i.val)) /
            (upperF p ξ i - lowerF p ξ i))) 0 := by
      intro i
      have hdiff_ne : upperF p ξ i - lowerF p ξ i ≠ 0 :=
        (upperF_sub_lowerF_pos p hξ.1 i).ne'
      have hup : HasDerivAt (fun t : ℝ ↦ upperF p (ξ + t • ζ) i)
          (if h : 0 < i.val then
            deriv stefanF (ξ ⟨i.val - 1, by omega⟩ / p.a i.val) *
              (ζ ⟨i.val - 1, by omega⟩ / p.a i.val)
          else 0) 0 := by
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero =>
          simp only [Nat.lt_irrefl, ↓reduceDIte]
          have : (fun t : ℝ ↦ upperF p (ξ + t • ζ) ⟨0, hiv⟩) = fun _ ↦ 1 := by
            ext t; rw [upperF_zero]
          rw [this]; exact hasDerivAt_const 0 1
        | succ k =>
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
          have : (fun t : ℝ ↦ upperF p (ξ + t • ζ) ⟨k + 1, hiv⟩) =
              fun t ↦ stefanF ((ξ ⟨k, Nat.lt_of_succ_lt hiv⟩ + t * ζ ⟨k, Nat.lt_of_succ_lt hiv⟩) /
                p.a (k + 1)) := by
            ext t; rw [upperF_succ]; rfl
          rw [this]
          exact hasDerivAt_stefanF_linear _ _ _
      have hlo : HasDerivAt (fun t : ℝ ↦ lowerF p (ξ + t • ζ) i)
          (deriv stefanF (ξ i / p.a i.val) * (ζ i / p.a i.val)) 0 := by
        have : (fun t : ℝ ↦ lowerF p (ξ + t • ζ) i) =
            fun t ↦ stefanF ((ξ i + t * ζ i) / p.a i.val) := by
          ext t; rfl
        rw [this]
        exact hasDerivAt_stefanF_linear _ _ _
      have hsub := hup.sub hlo
      have hlog := hsub.log (by simpa using hdiff_ne)
      convert (hlog.const_mul (p.k i.val * (p.u (i.val + 1) - p.u i.val))).neg using 1
      dsimp only [Pi.sub_apply]
      have h0 : ξ + (0 : ℝ) • ζ = ξ := by simp
      rw [h0]
      ring
    have hd_last := hasDerivAt_dirichletPotential_last p (m + 1) uD hξ ζ
    have hd_quad : HasDerivAt
        (fun t : ℝ ↦ (∑ i : Fin (m + 1), p.d (i.val + 1) * ((ξ + t • ζ) i) ^ 2) / 4)
        (∑ j : Fin (m + 1), (p.d (j.val + 1) * ξ j / 2) * ζ j) 0 := by
      have hsum : HasDerivAt
          (fun t : ℝ ↦ ∑ i : Fin (m + 1), p.d (i.val + 1) * ((ξ + t • ζ) i) ^ 2)
          (∑ i : Fin (m + 1), p.d (i.val + 1) * (2 * ξ i * ζ i)) 0 := by
        refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
        have hlin : HasDerivAt (fun t : ℝ ↦ ξ i + t * ζ i) (ζ i) 0 := by
          convert ((hasDerivAt_id (0 : ℝ)).mul_const (ζ i)).const_add (ξ i) using 1
          · ext x; simp
          · ring
        have hsq : HasDerivAt (fun t : ℝ ↦ (ξ i + t * ζ i) ^ 2) (2 * ξ i * ζ i) 0 := by
          simp_rw [sq]
          convert hlin.mul hlin using 1
          ring
        exact hsq.const_mul (p.d (i.val + 1))
      refine (hsum.div_const 4).congr_deriv ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have htot :=
      ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd_term i).add hd_last).add hd_quad
    have hfn : (fun t : ℝ ↦ dirichletPotential p (m + 1) uD (ξ + t • ζ)) =
        fun t : ℝ ↦
          (∑ i : Fin (m + 1), -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
            Real.log (upperF p (ξ + t • ζ) i - lowerF p (ξ + t • ζ) i))) +
          (-(p.k (m + 1) * (uD - p.u (m + 1)) *
            Real.log (stefanF ((ξ + t • ζ) ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))))) +
          (∑ i : Fin (m + 1), p.d (i.val + 1) * ((ξ + t • ζ) i) ^ 2) / 4 := by
      ext t
      simp only [dirichletPotential_def, Finset.sum_neg_distrib]
      ring
    rw [hfn]
    refine htot.congr_deriv ?_
    have hsplit : (∑ i : Fin (m + 1), -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
        ((if h : 0 < i.val then
            deriv stefanF (ξ ⟨i.val - 1, by omega⟩ / p.a i.val) *
              (ζ ⟨i.val - 1, by omega⟩ / p.a i.val)
          else 0) -
          deriv stefanF (ξ i / p.a i.val) * (ζ i / p.a i.val)) /
        (upperF p ξ i - lowerF p ξ i))) =
        (∑ j : Fin (m + 1),
          (-p.k j.val * (p.u (j.val + 1) - p.u j.val) * deriv stefanF (ξ j / p.a j.val) /
            (p.a j.val * (lowerF p ξ j - upperF p ξ j))) * ζ j) +
        (∑ j : Fin (m + 1),
          (if h : j.val + 1 < m + 1 then
            p.k (j.val + 1) * (p.u (j.val + 2) - p.u (j.val + 1)) *
              deriv stefanF (ξ j / p.a (j.val + 1)) /
              (p.a (j.val + 1) * (stefanF (ξ ⟨j.val + 1, h⟩ / p.a (j.val + 1)) -
                stefanF (ξ j / p.a (j.val + 1))))
          else 0) * ζ j) := by
      have hterm_eq : ∀ i : Fin (m + 1),
          -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
            ((if h : 0 < i.val then
                deriv stefanF (ξ ⟨i.val - 1, by omega⟩ / p.a i.val) *
                  (ζ ⟨i.val - 1, by omega⟩ / p.a i.val)
              else 0) -
              deriv stefanF (ξ i / p.a i.val) * (ζ i / p.a i.val)) /
            (upperF p ξ i - lowerF p ξ i)) =
          (-p.k i.val * (p.u (i.val + 1) - p.u i.val) * deriv stefanF (ξ i / p.a i.val) /
            (p.a i.val * (lowerF p ξ i - upperF p ξ i))) * ζ i +
          (if h : 0 < i.val then
            p.k i.val * (p.u (i.val + 1) - p.u i.val) *
              deriv stefanF (ξ ⟨i.val - 1, by omega⟩ / p.a i.val) /
              (p.a i.val * (lowerF p ξ i - upperF p ξ i)) * ζ ⟨i.val - 1, by omega⟩
          else 0) := by
        intro i
        have hapos : p.a i.val ≠ 0 := (p.a_pos i.val).ne'
        have hdiff_ne : upperF p ξ i - lowerF p ξ i ≠ 0 :=
          (upperF_sub_lowerF_pos p hξ.1 i).ne'
        have hdiff_ne' : lowerF p ξ i - upperF p ξ i ≠ 0 := by
          intro h; apply hdiff_ne; linarith
        by_cases h0 : 0 < i.val
        · simp only [h0, ↓reduceDIte]
          rw [show upperF p ξ i - lowerF p ξ i = -(lowerF p ξ i - upperF p ξ i) by ring]
          field_simp [hapos, hdiff_ne']
          ring
        · simp only [h0, ↓reduceDIte]
          rw [show upperF p ξ i - lowerF p ξ i = -(lowerF p ξ i - upperF p ξ i) by ring]
          field_simp [hapos, hdiff_ne']
          ring
      simp_rw [hterm_eq, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_bij_ne_zero (fun i _ _ ↦ ⟨i.val - 1, by omega⟩) ?_ ?_ ?_ ?_
      · intro i _ hne
        simp only [Finset.mem_univ]
      · intro i₁ _ hne₁ i₂ _ hne₂ h_eq
        have h1 : 0 < i₁.val := by by_contra h; simp [h] at hne₁
        have h2 : 0 < i₂.val := by by_contra h; simp [h] at hne₂
        have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h_eq
        exact Fin.ext (by omega)
      · intro j _ hne
        have hj : j.val + 1 < m + 1 := by by_contra h; simp [h] at hne
        refine ⟨⟨j.val + 1, hj⟩, Finset.mem_univ _, ?_, Fin.ext (by simp)⟩
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at hne ⊢
        simp only [hj, ↓reduceDIte, lowerF_eq, upperF_succ] at hne ⊢
        convert hne using 3
      · intro i _ hne
        have h0 : 0 < i.val := by by_contra h; simp [h] at hne
        have hu_eq : i.val - 1 + 2 = i.val + 1 := by omega
        have hlt : i.val - 1 + 1 < m + 1 := by omega
        have hi_eq : i = ⟨i.val - 1 + 1, hlt⟩ := Fin.ext (Nat.sub_add_cancel h0).symm
        have hup_i : upperF p ξ i = stefanF (ξ ⟨i.val - 1, by omega⟩ / p.a i.val) := by
          rw [show upperF p ξ i = upperF p ξ ⟨i.val - 1 + 1, hlt⟩ from congrArg _ hi_eq,
            upperF_succ, Nat.sub_add_cancel h0]
        simp only [h0, i.isLt, ↓reduceDIte, hu_eq, lowerF_eq, hup_i, Nat.sub_add_cancel h0,
          Fin.eta]
    rw [hsplit]
    dsimp only
    have hlast_sum :
        -(p.k (m + 1) * (uD - p.u (m + 1)) *
            (deriv stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) *
              (ζ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) /
            stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) =
        ∑ j : Fin (m + 1),
          (if j.val + 1 = m + 1 then
            p.k (m + 1) * (uD - p.u (m + 1)) * deriv stefanF (ξ j / p.a (m + 1)) /
              (p.a (m + 1) * (0 - stefanF (ξ j / p.a (m + 1))))
          else 0) * ζ j := by
      rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
      · simp only [↓reduceIte]
        have hapos : p.a (m + 1) ≠ 0 := (p.a_pos (m + 1)).ne'
        have hFpos : stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) ≠ 0 :=
          (stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))).ne'
        field_simp [hapos, hFpos]
        ring
      · intro j _ hj
        have hne : j.val ≠ m := fun h ↦ hj (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hlast_sum, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dirichletJumpEqs_def]
    by_cases hlt : j.val + 1 < m + 1
    · have hne : j.val + 1 ≠ m + 1 := hlt.ne
      simp only [hlt, ↓reduceDIte, hne, ↓reduceIte]
      ring
    · have heq : j.val + 1 = m + 1 := Nat.le_antisymm j.isLt (Nat.not_lt.mp hlt)
      simp only [heq, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      ring

/-- Any minimizer `ξ₀ ∈ stefanCone n` of `dirichletPotential p n uD` satisfies the algebraic
Stefan jump system `dirichletJumpEqs p n uD ξ₀ j = 0` for all `j : Fin n`. -/
theorem dirichletJumpEqs_eq_zero_of_isMinOn (p : StefanParams) (n : ℕ) (uD : ℝ)
    {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ stefanCone n)
    (hmin : IsMinOn (dirichletPotential p n uD) (stefanCone n) ξ₀) (j : Fin n) :
    dirichletJumpEqs p n uD ξ₀ j = 0 := by
  let e : Fin n → ℝ := Pi.single j 1
  have hloc : IsLocalMin (fun t : ℝ ↦ dirichletPotential p n uD (ξ₀ + t • e)) 0 := by
    have hcont : Continuous (fun t : ℝ ↦ ξ₀ + t • e) := by fun_prop
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), ξ₀ + t • e ∈ stefanCone n := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      rw [zero_smul, add_zero]
      exact (isOpen_stefanCone n).mem_nhds hξ₀
    filter_upwards [hmem] with t ht
    simpa using hmin ht
  have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_dirichletPotential_line p n uD hξ₀ e)
  have hsum : ∑ i : Fin n, dirichletJumpEqs p n uD ξ₀ i * e i =
      dirichletJumpEqs p n uD ξ₀ j := by
    rw [Finset.sum_eq_single j]
    · simp [e]
    · intro i _ hi; simp [e, hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rwa [hsum] at hd

/-! ### Coercivity and existence (`Proposition 1.1` / `\label{th1}`, `Theorem 1.1`) -/

/-- `Proposition 1.1` (`\label{th1}`, coercivity): for `u_n < u_D` and any `c : ℝ`, the sublevel
set `{ξ ∈ stefanCone n | dirichletPotential p n uD ξ ≤ c}` is compact. -/
theorem isCompact_dirichletSublevel (p : StefanParams) (n : ℕ) {uD : ℝ} (huD : p.u n < uD)
    (c : ℝ) :
    IsCompact {ξ ∈ stefanCone n | dirichletPotential p n uD ξ ≤ c} := by
  cases n with
  | zero =>
    exact Set.Subsingleton.isCompact fun x _ y _ ↦ Subsingleton.elim x y
  | succ m =>
    by_cases hc : c ≤ 0
    · have hemp : {ξ ∈ stefanCone (m + 1) |
          dirichletPotential p (m + 1) uD ξ ≤ c} = ∅ := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro hξ
        exact hc.trans_lt (dirichletPotential_pos p (Nat.succ_pos m) huD hξ)
      rw [hemp]; exact isCompact_empty
    push Not at hc
    let c₀ := p.k 0 * (p.u 1 - p.u 0)
    let cn := p.k (m + 1) * (uD - p.u (m + 1))
    have hc₀ : 0 < c₀ := mul_pos (p.k_pos 0) (p.u_sub_pos 0)
    have hcn : 0 < cn := mul_pos (p.k_pos (m + 1)) (sub_pos.mpr huD)
    let r₁ := p.a (m + 1) * stefanFInv (Real.exp (-c / cn))
    let r₂ := p.a 0 * stefanFInv (1 - Real.exp (-c / c₀))
    let δ : ℕ → ℝ :=
      fun i ↦ p.a i * Real.exp (-c / (p.k i * (p.u (i + 1) - p.u i)))
    have hr₁_pos : 0 < r₁ := by
      refine mul_pos (p.a_pos (m + 1)) (stefanFInv_pos_iff.mpr ⟨Real.exp_pos _, ?_⟩)
      exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hcn)
    have hδ_pos : ∀ i, 0 < δ i := fun i ↦
      mul_pos (p.a_pos i) (Real.exp_pos _)
    let K : Set (Fin (m + 1) → ℝ) :=
      {ξ | r₁ ≤ ξ ⟨m, Nat.lt_succ_self m⟩ ∧ ξ ⟨0, Nat.succ_pos m⟩ ≤ r₂ ∧
        ∀ (i : ℕ) (hi : i + 1 < m + 1),
          δ (i + 1) ≤ ξ ⟨i, Nat.lt_of_succ_lt hi⟩ - ξ ⟨i + 1, hi⟩}
    have hK_sub : K ⊆ stefanCone (m + 1) := by
      intro ξ ⟨hr1, _, hsep⟩
      have hstep : ∀ (k : ℕ) (i : ℕ) (hi : i + k + 1 < m + 1),
          ξ ⟨i + k + 1, hi⟩ < ξ ⟨i, by omega⟩ := by
        intro k
        induction k with
        | zero =>
          intro i hi
          have h1 := hsep i hi
          have h2 := hδ_pos (i + 1)
          linarith
        | succ k ih =>
          intro i hi
          have h1 := ih i (by omega)
          have h2 := hsep (i + k + 1) hi
          have h3 := hδ_pos (i + k + 1 + 1)
          have hfin : (⟨i + (k + 1) + 1, hi⟩ : Fin (m + 1)) = ⟨i + k + 1 + 1, hi⟩ := by
            ext; simp only; omega
          rw [hfin]
          linarith
      have hanti : StrictAnti ξ := by
        intro a b hab
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hab
        have hb : b = ⟨a.val + k + 1, by omega⟩ := Fin.ext (by omega)
        rw [hb]
        exact hstep k a.val (by omega)
      refine ⟨hanti, fun i ↦ ?_⟩
      have hle : ξ ⟨m, Nat.lt_succ_self m⟩ ≤ ξ i :=
        hanti.antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ i.isLt))
      linarith
    have hK_bdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max |r₁| |r₂|, fun ξ hξ ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have hanti := (hK_sub hξ).1
      have hlo : r₁ ≤ ξ i :=
        hξ.1.trans (hanti.antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ i.isLt)))
      have hhi : ξ i ≤ r₂ := (hanti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))).trans hξ.2.1
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, hhi.trans (le_max_of_le_right (le_abs_self r₂))⟩
      have h1 : -max |r₁| |r₂| ≤ -|r₁| := neg_le_neg (le_max_left _ _)
      have h2 : -|r₁| ≤ r₁ := neg_abs_le r₁
      linarith
    have hK_closed : IsClosed K := by
      have heq : K =
          {ξ : Fin (m + 1) → ℝ | r₁ ≤ ξ ⟨m, Nat.lt_succ_self m⟩} ∩
          {ξ : Fin (m + 1) → ℝ | ξ ⟨0, Nat.succ_pos m⟩ ≤ r₂} ∩
          ⋂ p : {i : ℕ // i + 1 < m + 1},
            {ξ : Fin (m + 1) → ℝ |
              δ (p.1 + 1) ≤ ξ ⟨p.1, Nat.lt_of_succ_lt p.2⟩ - ξ ⟨p.1 + 1, p.2⟩} := by
        ext ξ
        simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
        tauto
      rw [heq]
      refine IsClosed.inter (IsClosed.inter ?_ ?_) (isClosed_iInter fun q ↦ ?_)
      · exact isClosed_le continuous_const (continuous_apply _)
      · exact isClosed_le (continuous_apply _) continuous_const
      · exact isClosed_le continuous_const ((continuous_apply _).sub (continuous_apply _))
    have hK_compact : IsCompact K :=
      Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
    have hsub_K : {ξ ∈ stefanCone (m + 1) | dirichletPotential p (m + 1) uD ξ ≤ c} ⊆ K := by
      intro ξ ⟨hξ, hEc⟩
      have hterm_le : ∀ i : Fin (m + 1),
          -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
            Real.log (upperF p ξ i - lowerF p ξ i)) ≤ c := by
        intro i
        have hpos_all : ∀ j : Fin (m + 1),
            0 ≤ -(p.k j.val * (p.u (j.val + 1) - p.u j.val) *
              Real.log (upperF p ξ j - lowerF p ξ j)) :=
          fun j ↦ (phaseLogTerm_pos p hξ j).le
        have hle_sum : -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
            Real.log (upperF p ξ i - lowerF p ξ i)) ≤
            -∑ j : Fin (m + 1), p.k j.val * (p.u (j.val + 1) - p.u j.val) *
              Real.log (upperF p ξ j - lowerF p ξ j) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.single_le_sum (fun j _ ↦ hpos_all j) (Finset.mem_univ i)
        have hlast_nn : 0 ≤ -(cn *
            Real.log (stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))) := by
          have hp : 0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
            stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))
          have hlt := stefanF_lt_one (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))
          have hlog := (Real.log_neg hp hlt).le
          nlinarith
        have hquad_nn : 0 ≤ (∑ j : Fin (m + 1), p.d (j.val + 1) * (ξ j) ^ 2) / 4 := by
          refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (by norm_num)
          exact mul_nonneg (p.d_nonneg (j.val + 1) (Nat.succ_pos j.val)) (sq_nonneg _)
        rw [dirichletPotential_def] at hEc
        dsimp only [cn] at hlast_nn
        linarith
      have hlast_le : -(cn *
          Real.log (stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))) ≤ c := by
        have hsum1_nn : 0 ≤ -∑ j : Fin (m + 1), p.k j.val * (p.u (j.val + 1) - p.u j.val) *
            Real.log (upperF p ξ j - lowerF p ξ j) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_nonneg fun j _ ↦ (phaseLogTerm_pos p hξ j).le
        have hquad_nn : 0 ≤ (∑ j : Fin (m + 1), p.d (j.val + 1) * (ξ j) ^ 2) / 4 := by
          refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (by norm_num)
          exact mul_nonneg (p.d_nonneg (j.val + 1) (Nat.succ_pos j.val)) (sq_nonneg _)
        rw [dirichletPotential_def] at hEc
        dsimp only [cn]
        linarith
      refine ⟨?_, ?_, ?_⟩
      · have hp : 0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
          stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))
        have hlog : -c / cn ≤ Real.log (stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) := by
          rw [div_le_iff₀ hcn]; linarith
        have hexp : Real.exp (-c / cn) ≤ stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
          (Real.le_log_iff_exp_le hp).mp hlog
        have hmem : Real.exp (-c / cn) ∈ Set.Ioo (-1 : ℝ) 1 := by
          refine ⟨by linarith [Real.exp_pos (-c / cn)], ?_⟩
          exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hcn)
        have hinv := (stefanFInv_le_iff hmem).mpr hexp
        dsimp only [r₁]
        rwa [le_div_iff₀ (p.a_pos (m + 1)), mul_comm] at hinv
      · have ht0 := hterm_le ⟨0, Nat.succ_pos m⟩
        rw [upperF_zero, lowerF_eq] at ht0
        have hdiff_pos : 0 < 1 - stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0) :=
          sub_pos.mpr (stefanF_lt_one _)
        have hlog : -c / c₀ ≤ Real.log (1 - stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0)) := by
          rw [div_le_iff₀ hc₀]; dsimp only [c₀] at ht0 ⊢; linarith
        have hexp : Real.exp (-c / c₀) ≤ 1 - stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0) :=
          (Real.le_log_iff_exp_le hdiff_pos).mp hlog
        have hle : stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0) ≤ 1 - Real.exp (-c / c₀) := by linarith
        have hmem : 1 - Real.exp (-c / c₀) ∈ Set.Ioo (-1 : ℝ) 1 := by
          refine ⟨?_, by linarith [Real.exp_pos (-c / c₀)]⟩
          have : Real.exp (-c / c₀) < 1 :=
            Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hc₀)
          linarith
        have hinv2 : ξ ⟨0, Nat.succ_pos m⟩ / p.a 0 ≤ stefanFInv (1 - Real.exp (-c / c₀)) := by
          rw [← stefanFInv_stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0)]
          exact strictMonoOn_stefanFInv.monotoneOn
            ⟨neg_one_lt_stefanF _, stefanF_lt_one _⟩ hmem hle
        dsimp only [r₂]
        rwa [div_le_iff₀ (p.a_pos 0), mul_comm] at hinv2
      · intro i hi
        have hti := hterm_le ⟨i + 1, hi⟩
        rw [upperF_succ, lowerF_eq] at hti
        have hdiff_pos : 0 < stefanF (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ / p.a (i + 1)) -
            stefanF (ξ ⟨i + 1, hi⟩ / p.a (i + 1)) := by
          have := upperF_sub_lowerF_pos p hξ.1 ⟨i + 1, hi⟩
          rwa [upperF_succ, lowerF_eq] at this
        have hci_pos : 0 < p.k (i + 1) * (p.u (i + 2) - p.u (i + 1)) :=
          mul_pos (p.k_pos (i + 1)) (p.u_sub_pos (i + 1))
        have hlog : -c / (p.k (i + 1) * (p.u (i + 2) - p.u (i + 1))) ≤
            Real.log (stefanF (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ / p.a (i + 1)) -
              stefanF (ξ ⟨i + 1, hi⟩ / p.a (i + 1))) := by
          rw [div_le_iff₀ hci_pos]; linarith
        have hexp : Real.exp (-c / (p.k (i + 1) * (p.u (i + 2) - p.u (i + 1)))) ≤
            stefanF (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ / p.a (i + 1)) -
              stefanF (ξ ⟨i + 1, hi⟩ / p.a (i + 1)) :=
          (Real.le_log_iff_exp_le hdiff_pos).mp hlog
        have hlip : stefanF (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ / p.a (i + 1)) -
            stefanF (ξ ⟨i + 1, hi⟩ / p.a (i + 1)) ≤
            (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ - ξ ⟨i + 1, hi⟩) / p.a (i + 1) :=
          (stefanF_sub_le (div_le_div_of_nonneg_right
            (hξ.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))).le (p.a_pos (i + 1)).le)).trans_eq
            (sub_div _ _ _).symm
        dsimp only [δ]
        have hle3 : Real.exp (-c / (p.k (i + 1) * (p.u (i + 2) - p.u (i + 1)))) ≤
            (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ - ξ ⟨i + 1, hi⟩) / p.a (i + 1) := hexp.trans hlip
        rwa [le_div_iff₀ (p.a_pos (i + 1)), mul_comm] at hle3
    have heq_sub : {ξ ∈ stefanCone (m + 1) | dirichletPotential p (m + 1) uD ξ ≤ c} =
        {ξ ∈ K | dirichletPotential p (m + 1) uD ξ ≤ c} := by
      ext ξ
      exact ⟨fun h ↦ ⟨hsub_K h, h.2⟩, fun h ↦ ⟨hK_sub h.1, h.2⟩⟩
    rw [heq_sub]
    have hcontK : ContinuousOn (dirichletPotential p (m + 1) uD) K :=
      (continuousOn_dirichletPotential p (m + 1) uD).mono hK_sub
    have hcl : IsClosed {ξ ∈ K | dirichletPotential p (m + 1) uD ξ ≤ c} :=
      hcontK.preimage_isClosed_of_isClosed hK_closed isClosed_Iic
    exact Metric.isCompact_of_isClosed_isBounded hcl (hK_bdd.subset fun _ h ↦ h.1)

/-- `Proposition 1.1` (`\label{th1}`, global minimum attainment): for `u_n < u_D`, the potential
`dirichletPotential p n uD` attains its global minimum on `stefanCone n`. -/
theorem exists_isMinOn_dirichletPotential (p : StefanParams) (n : ℕ) {uD : ℝ} (huD : p.u n < uD) :
    ∃ ξ₀ ∈ stefanCone n, IsMinOn (dirichletPotential p n uD) (stefanCone n) ξ₀ := by
  obtain ⟨ξ_init, hξ_init⟩ := stefanCone_nonempty n
  let c := dirichletPotential p n uD ξ_init
  let S : Set (Fin n → ℝ) := {ξ ∈ stefanCone n | dirichletPotential p n uD ξ ≤ c}
  have hS_ne : S.Nonempty := ⟨ξ_init, hξ_init, le_rfl⟩
  have hS_comp : IsCompact S := isCompact_dirichletSublevel p n huD c
  have hS_cont : ContinuousOn (dirichletPotential p n uD) S :=
    (continuousOn_dirichletPotential p n uD).mono fun _ h ↦ h.1
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ := hS_comp.exists_isMinOn hS_ne hS_cont
  refine ⟨ξ₀, hξ₀_mem.1, fun ξ hξ ↦ ?_⟩
  by_cases hle : dirichletPotential p n uD ξ ≤ c
  · exact hξ₀_min ⟨hξ, hle⟩
  · push Not at hle
    exact hξ₀_mem.2.trans hle.le

/-- `Theorem 1.1` (`\label{th1a}`, algebraic system): for `u_n < u_D`, there exists
`ξ ∈ stefanCone n` solving the algebraic Stefan jump system `\eqref{4}`. -/
theorem exists_dirichletJumpEqs_zero (p : StefanParams) (n : ℕ) {uD : ℝ} (huD : p.u n < uD) :
    ∃ ξ ∈ stefanCone n, ∀ j : Fin n, dirichletJumpEqs p n uD ξ j = 0 := by
  obtain ⟨ξ₀, hξ₀, hmin⟩ := exists_isMinOn_dirichletPotential p n huD
  exact ⟨ξ₀, hξ₀, dirichletJumpEqs_eq_zero_of_isMinOn p n uD hξ₀ hmin⟩

/-- `Theorem 1.1`: for any Dirichlet boundary temperature `u_D > u_0`, there
exists a self-similar solution `\eqref{3}` of the multi-phase Stefan–Dirichlet problem
`\eqref{1}`, `\eqref{St}`, `\eqref{2}`. -/
theorem exists_selfSimilarDirichletSol (p : StefanParams) {uD : ℝ} (huD : p.u 0 < uD) :
    ∃ U : ℝ → ℝ, IsSelfSimilarDirichletSol p uD U := by
  let n := p.dirichletType uD
  have hlo : p.u n < uD := p.u_dirichletType_lt huD
  have hhi : uD ≤ p.u (n + 1) := p.le_u_dirichletType_succ uD
  obtain ⟨ξ, hξ, heqs⟩ := exists_dirichletJumpEqs_zero p n hlo
  exact ⟨selfSimilarTemp p n ξ uD, n, ξ, hlo, hhi, hξ, heqs, rfl⟩

/-! ### Self-similar heat ODE `\eqref{1}` verification -/

/-- Any affine function `x ↦ c₀ + c₁ * stefanF (x / a)` (`a > 0`) satisfies the self-similar
heat equation `a ^ 2 * u''(x) = -(x / 2) * u'(x)` everywhere on `ℝ`. -/
theorem affine_stefanF_heatODE {a : ℝ} (ha : 0 < a) (c₀ c₁ x : ℝ) :
    let u : ℝ → ℝ := fun s ↦ c₀ + c₁ * stefanF (s / a)
    a ^ 2 * deriv (deriv u) x = -(x / 2) * deriv u x := by
  intro u
  have hd1 : ∀ s : ℝ, HasDerivAt u (c₁ * deriv stefanF (s / a) * a⁻¹) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ ↦ t / a) a⁻¹ s := by
      simpa using (hasDerivAt_id s).div_const a
    have hcomp := (hasDerivAt_stefanF (s / a)).comp s hlin
    rw [← deriv_stefanF] at hcomp
    refine ((hcomp.const_mul c₁).const_add c₀).congr_deriv ?_
    ring
  have hderiv1 : deriv u = fun s : ℝ ↦ c₁ * deriv stefanF (s / a) * a⁻¹ :=
    funext fun s ↦ (hd1 s).deriv
  have hd2 : HasDerivAt (deriv u)
      (c₁ * (-(x / a / 2) * deriv stefanF (x / a)) * a⁻¹ * a⁻¹) x := by
    rw [hderiv1]
    have hlin : HasDerivAt (fun t : ℝ ↦ t / a) a⁻¹ x := by
      simpa using (hasDerivAt_id x).div_const a
    have hcomp := (hasDerivAt_deriv_stefanF (x / a)).comp x hlin
    refine ((hcomp.const_mul c₁).mul_const a⁻¹).congr_deriv ?_
    ring
  rw [hd2.deriv, hderiv1]
  dsimp only
  have ha0 : a ≠ 0 := ha.ne'
  field_simp [ha0]

/-- On every open phase interval (`phaseIndex n ξ x = i`), `U = selfSimilarTemp p n ξ uD`
satisfies `(p.a i) ^ 2 * deriv (deriv U) x = -(x / 2) * deriv U x`. -/
theorem selfSimilarTemp_heatODE (p : StefanParams) {n : ℕ} (ξ : Fin n → ℝ)
    (uD x : ℝ) (hx : ∀ j : Fin n, x ≠ ξ j) :
    let i := phaseIndex n ξ x
    let U := selfSimilarTemp p n ξ uD
    (p.a i) ^ 2 * deriv (deriv U) x = -(x / 2) * deriv U x := by
  intro i U
  let W : Set ℝ := ⋂ j : Fin n, if x < ξ j then Set.Iio (ξ j) else Set.Ioi (ξ j)
  have hW_open : IsOpen W :=
    isOpen_iInter_of_finite fun j ↦ by
      by_cases hxj : x < ξ j <;> simp [hxj, isOpen_Iio, isOpen_Ioi]
  have hxW : x ∈ W := by
    simp only [W, Set.mem_iInter]
    intro j
    by_cases hxj : x < ξ j
    · simp [hxj]
    · simp only [hxj, ↓reduceIte, Set.mem_Ioi]
      exact lt_of_le_of_ne (not_lt.mp hxj) (hx j).symm
  have hev : U =ᶠ[𝓝 x] dirichletPhaseFormula p n ξ uD i := by
    filter_upwards [hW_open.mem_nhds hxW] with y hy
    simp only [W, Set.mem_iInter] at hy
    have hidx : phaseIndex n ξ y = i := by
      simp only [i, phaseIndex_def]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hyj := hy j
      by_cases hxj : x < ξ j
      · simp only [hxj, ↓reduceIte, Set.mem_Iio] at hyj
        exact iff_of_true hyj hxj
      · simp only [hxj, ↓reduceIte, Set.mem_Ioi] at hyj
        exact iff_of_false (not_lt_of_gt hyj) hxj
    rw [show U y = selfSimilarTemp p n ξ uD y from rfl, selfSimilarTemp_def, hidx]
  have hd1_eq : deriv U =ᶠ[𝓝 x] deriv (dirichletPhaseFormula p n ξ uD i) :=
    hev.deriv
  have hd2_eq : deriv (deriv U) x = deriv (deriv (dirichletPhaseFormula p n ξ uD i)) x :=
    hd1_eq.deriv_eq
  rw [hd2_eq, hd1_eq.eq_of_nhds]
  by_cases hi : i < n
  · have hform : dirichletPhaseFormula p n ξ uD i = fun s : ℝ ↦
        (p.u i - (p.u (i + 1) - p.u i) / (lowerF p ξ ⟨i, hi⟩ - upperF p ξ ⟨i, hi⟩) *
          upperF p ξ ⟨i, hi⟩) +
        ((p.u (i + 1) - p.u i) / (lowerF p ξ ⟨i, hi⟩ - upperF p ξ ⟨i, hi⟩)) *
          stefanF (s / p.a i) := by
      ext s; rw [dirichletPhaseFormula_lt p ξ uD hi]; ring
    rw [hform]
    exact affine_stefanF_heatODE (p.a_pos i) _ _ x
  · have hi_eq : i = n := Nat.le_antisymm (phaseIndex_le n ξ x) (Nat.not_lt.mp hi)
    have hform : dirichletPhaseFormula p n ξ uD i = dirichletPhaseFormula p n ξ uD n := by
      rw [hi_eq]
    rw [hform, hi_eq]
    cases n with
    | zero =>
      have hlin : dirichletPhaseFormula p 0 ξ uD 0 = fun s : ℝ ↦
          uD + (-(uD - p.u 0)) * stefanF (s / p.a 0) := by
        ext s; rw [dirichletPhaseFormula_zero]; ring
      rw [hlin]
      exact affine_stefanF_heatODE (p.a_pos 0) _ _ x
    | succ m =>
      let c₁ := -((uD - p.u (m + 1)) / stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))
      have hlin : dirichletPhaseFormula p (m + 1) ξ uD (m + 1) = fun s : ℝ ↦
          (p.u (m + 1) - c₁ * stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) +
            c₁ * stefanF (s / p.a (m + 1)) := by
        ext s; rw [dirichletPhaseFormula_succ p ξ uD (lt_irrefl _)]; dsimp only [c₁]; ring
      rw [hlin]
      exact affine_stefanF_heatODE (p.a_pos (m + 1)) _ _ x

end Papers.arxiv_2608_10732

end
