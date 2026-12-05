module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. Yu. Panov, "On a multi-phase Stefan problem in the half-line with different boundary conditions
at the fixed boundary", arXiv:2608.10732, https://arxiv.org/abs/2608.10732. Original paper
copyright (c) 2026 E. Yu. Panov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_10732.DirichletUniqueness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Neumann Variational Potential, Coercivity, and Minimizer Dichotomy

Formalizes Section 2 (`\eqref{E}`, `Proposition 2.1` `\label{th4}`, and the Case A / Case B
minimizer dichotomy `\eqref{mc1}`–`\eqref{cB}`) of `EPanov1.tex` (`arXiv:2608.10732`).

## Main declarations

- `Papers.arxiv_2608_10732.neumannPotential`: Neumann variational potential `\tilde E_n(\xi)`
  (`\eqref{E}`) on `nonnegStefanCone n`.
- `Papers.arxiv_2608_10732.hasDerivAt_neumannPotential_line`: directional derivative formula
  identifying `\nabla \tilde E_n(\xi)` with `neumannJumpEqs p n bN ξ`.
- `Papers.arxiv_2608_10732.convexOn_neumannPotential`,
  `Papers.arxiv_2608_10732.strictConvexOn_neumannPotential`: convexity (`bN ≤ 0`) and strict
  convexity (`1 ≤ n`, `bN < 0`) of `\tilde E_n` on `nonnegStefanCone n`.
- `Papers.arxiv_2608_10732.isCompact_neumannSublevel`: compactness of sublevel sets
  `{ξ ∈ nonnegStefanCone n | neumannPotential p n bN ξ ≤ c}` (`Proposition 2.1` / `\label{th4}`).
- `Papers.arxiv_2608_10732.existsUnique_isMinOn_neumannPotential`,
  `Papers.arxiv_2608_10732.neumannMinimizer`: existence and uniqueness (`bN < 0`) of the global
  minimizer of `\tilde E_n` on `nonnegStefanCone n`.
- `Papers.arxiv_2608_10732.neumannThreshold`,
  `Papers.arxiv_2608_10732.neumannMinimizer_last_eq_zero_iff`,
  `Papers.arxiv_2608_10732.neumannMinimizer_prefix_eq_dirichletMinimizer`,
  `Papers.arxiv_2608_10732.neumannMinimizer_mem_stefanCone_of_threshold_lt`,
  `Papers.arxiv_2608_10732.neumannMinimizer_jumpEqs_zero_of_threshold_lt`: threshold flux
  `\gamma_n` and Case A / Case B characterization (`\eqref{mc1}`–`\eqref{cB}`).

## Source correspondence (`EPanov1.tex`, `arXiv:2608.10732`)

- Section 2, Eq. `\eqref{E}`: `neumannPotential`, `hasDerivAt_neumannPotential_line`,
  `strictConvexOn_neumannPotential`.
- Section 2, `Proposition 2.1`: `isCompact_neumannSublevel`,
  `existsUnique_isMinOn_neumannPotential`, `neumannMinimizer`.
- Section 2, Eqs. `\eqref{mc1}`–`\eqref{cB}`: `neumannThreshold`,
  `neumannMinimizer_last_eq_zero_iff`, `neumannMinimizer_prefix_eq_dirichletMinimizer`,
  `neumannMinimizer_mem_stefanCone_of_threshold_lt`,
  `neumannMinimizer_jumpEqs_zero_of_threshold_lt`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `Example 2.1`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_10732

/-! ### Neumann variational potential `\tilde E_n` (`\eqref{E}`) -/

/-- Variational potential `\tilde E_n(\xi)` defined by `EPanov1.tex` `\eqref{E}` on
`nonnegStefanCone n`. -/
def neumannPotential (p : StefanParams) (n : ℕ) (bN : ℝ) (ξ : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, p.k i.val * (p.u (i.val + 1) - p.u i.val) *
      Real.log (upperF p ξ i - lowerF p ξ i) +
    (match n with
      | 0 => 0
      | m + 1 => p.a (m + 1) * bN * Real.sqrt Real.pi *
          stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) +
    (∑ i : Fin n, p.d (i.val + 1) * (ξ i) ^ 2) / 4

/-- Definitional unfolding of `neumannPotential`. -/
theorem neumannPotential_def (p : StefanParams) (n : ℕ) (bN : ℝ) (ξ : Fin n → ℝ) :
    neumannPotential p n bN ξ =
      -∑ i : Fin n, p.k i.val * (p.u (i.val + 1) - p.u i.val) *
          Real.log (upperF p ξ i - lowerF p ξ i) +
        (match n with
          | 0 => 0
          | m + 1 => p.a (m + 1) * bN * Real.sqrt Real.pi *
              stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) +
        (∑ i : Fin n, p.d (i.val + 1) * (ξ i) ^ 2) / 4 := rfl

@[simp]
theorem neumannPotential_zero (p : StefanParams) (bN : ℝ) (ξ : Fin 0 → ℝ) :
    neumannPotential p 0 bN ξ = 0 := by
  simp [neumannPotential_def]

private lemma neumannPotential_eq_decreasingPotential_add (p : StefanParams) (n : ℕ) (bN : ℝ)
    (ξ : Fin n → ℝ) :
    neumannPotential p n bN ξ =
      decreasingPotential p n ξ +
        (match n with
          | 0 => 0
          | m + 1 => p.a (m + 1) * bN * Real.sqrt Real.pi *
              stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) +
        (∑ i : Fin n, p.d (i.val + 1) * (ξ i) ^ 2) / 4 := rfl

private lemma continuousOn_sum_univ_neu {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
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

/-- Continuity of `neumannPotential p n bN` on `decreasingCone n` (and hence on
`nonnegStefanCone n`). -/
theorem continuousOn_neumannPotential (p : StefanParams) (n : ℕ) (bN : ℝ) :
    ContinuousOn (neumannPotential p n bN) (decreasingCone n) := by
  cases n with
  | zero =>
    have : neumannPotential p 0 bN = fun _ ↦ 0 := funext (neumannPotential_zero p bN)
    rw [this]; exact continuousOn_const
  | succ m =>
    have hfn : neumannPotential p (m + 1) bN = fun ξ : Fin (m + 1) → ℝ ↦
        -(∑ i : Fin (m + 1), p.k i.val * (p.u (i.val + 1) - p.u i.val) *
            Real.log (upperF p ξ i - lowerF p ξ i)) +
          p.a (m + 1) * bN * Real.sqrt Real.pi *
            stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) +
          (∑ i : Fin (m + 1), p.d (i.val + 1) * (ξ i) ^ 2) / 4 :=
      funext (neumannPotential_def p (m + 1) bN)
    rw [hfn]
    refine ((ContinuousOn.neg ?_).add ?_).add ?_
    · refine continuousOn_sum_univ_neu fun i ↦ ?_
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
        exact (upperF_sub_lowerF_pos p hη i).ne'
    · fun_prop
    · refine ContinuousOn.div_const (continuousOn_sum_univ_neu fun i ↦ ?_) 4
      fun_prop

/-- On the boundary `{ξ ∈ ℝ^{m+1} | ξ_m = 0}`, `\tilde E_{m+1}(\xi_1, \dots, \xi_m, 0)` coincides
with the Dirichlet potential `E_m(\xi_1, \dots, \xi_m)` at `u_D = u_{m+1}` (`EPanov1.tex` §2). -/
theorem neumannPotential_last_zero (p : StefanParams) (m : ℕ) (bN : ℝ) {ξ : Fin (m + 1) → ℝ}
    (hlast : ξ ⟨m, Nat.lt_succ_self m⟩ = 0) :
    neumannPotential p (m + 1) bN ξ =
      dirichletPotential p m (p.u (m + 1))
        (fun i : Fin m ↦ ξ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
  cases m with
  | zero =>
    rw [neumannPotential_def, dirichletPotential_zero, Fin.sum_univ_one, Fin.sum_univ_one]
    have h0 : (0 : Fin 1) = ⟨0, Nat.lt_succ_self 0⟩ := rfl
    rw [h0, upperF_zero, lowerF_eq, hlast, zero_div, stefanF_zero, sub_zero, Real.log_one]
    dsimp only
    rw [hlast]
    simp
  | succ k =>
    let ξ' : Fin (k + 1) → ℝ := fun i ↦ ξ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    rw [neumannPotential_def, dirichletPotential_def,
      Fin.sum_univ_castSucc (n := k + 1), Fin.sum_univ_castSucc (n := k + 1)]
    have hlast_eq : (Fin.last (k + 1) : Fin (k + 2)) = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
    have hlog_cast : ∀ i : Fin (k + 1),
        upperF p ξ i.castSucc - lowerF p ξ i.castSucc = upperF p ξ' i - lowerF p ξ' i := by
      intro i
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero => simp only [Fin.castSucc_mk, upperF_zero, lowerF_eq, ξ']
      | succ r => simp only [Fin.castSucc_mk, upperF_succ, lowerF_eq, ξ']
    have hlog_last :
        upperF p ξ (Fin.last (k + 1)) - lowerF p ξ (Fin.last (k + 1)) =
          stefanF (ξ' ⟨k, Nat.lt_succ_self k⟩ / p.a (k + 1)) := by
      rw [hlast_eq, upperF_succ, lowerF_eq, hlast, zero_div, stefanF_zero, sub_zero]
    have hsum1 : ∑ i : Fin (k + 1), p.k (i.castSucc : Fin (k + 2)).val *
        (p.u ((i.castSucc : Fin (k + 2)).val + 1) - p.u (i.castSucc : Fin (k + 2)).val) *
        Real.log (upperF p ξ i.castSucc - lowerF p ξ i.castSucc) =
        ∑ i : Fin (k + 1), p.k i.val * (p.u (i.val + 1) - p.u i.val) *
          Real.log (upperF p ξ' i - lowerF p ξ' i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hlog_cast i]
      rfl
    have hsum2 : ∑ i : Fin (k + 1), p.d ((i.castSucc : Fin (k + 2)).val + 1) * (ξ i.castSucc) ^ 2 =
        ∑ i : Fin (k + 1), p.d (i.val + 1) * (ξ' i) ^ 2 := rfl
    rw [hsum1, hsum2, hlog_last]
    simp only [hlast_eq, hlast, zero_div, stefanF_zero, mul_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    change -(∑ i : Fin (k + 1), p.k i.val * (p.u (i.val + 1) - p.u i.val) *
          Real.log (upperF p ξ' i - lowerF p ξ' i) +
        p.k (k + 1) * (p.u (k + 2) - p.u (k + 1)) *
          Real.log (stefanF (ξ' ⟨k, Nat.lt_succ_self k⟩ / p.a (k + 1)))) +
      (∑ i : Fin (k + 1), p.d (i.val + 1) * (ξ' i) ^ 2) / 4 = _
    ring

/-! ### Directional derivative `\nabla \tilde E_n` (`\eqref{sysi}`–`\eqref{sysn}`) -/

private lemma hasDerivAt_stefanF_linear_neu (x v a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ stefanF ((x + t * v) / a)) (deriv stefanF (x / a) * (v / a)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (x + t * v) / a) (v / a) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x).div_const a
  have hcomp := (hasDerivAt_stefanF ((x + 0 * v) / a)).comp 0 hlin
  rw [← deriv_stefanF] at hcomp
  change HasDerivAt (fun t : ℝ ↦ stefanF ((x + t * v) / a)) _ 0 at hcomp
  simpa using hcomp

/-- Directional derivative of `neumannPotential p n bN` at any `ξ ∈ decreasingCone n` (including
boundary points of `nonnegStefanCone n` with `ξ_{n-1} = 0`) in any direction `ζ`. -/
theorem hasDerivAt_neumannPotential_line_of_mem_decreasingCone (p : StefanParams) (n : ℕ)
    (bN : ℝ) {ξ : Fin n → ℝ} (hξ : ξ ∈ decreasingCone n) (ζ : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ neumannPotential p n bN (ξ + t • ζ))
      (∑ j : Fin n, neumannJumpEqs p n bN ξ j * ζ j) 0 := by
  cases n with
  | zero =>
    have : (fun t : ℝ ↦ neumannPotential p 0 bN (ξ + t • ζ)) = fun _ ↦ 0 := by
      ext t; exact neumannPotential_zero p bN _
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
        (upperF_sub_lowerF_pos p hξ i).ne'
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
          exact hasDerivAt_stefanF_linear_neu _ _ _
      have hlo : HasDerivAt (fun t : ℝ ↦ lowerF p (ξ + t • ζ) i)
          (deriv stefanF (ξ i / p.a i.val) * (ζ i / p.a i.val)) 0 := by
        have : (fun t : ℝ ↦ lowerF p (ξ + t • ζ) i) =
            fun t ↦ stefanF ((ξ i + t * ζ i) / p.a i.val) := by
          ext t; rfl
        rw [this]
        exact hasDerivAt_stefanF_linear_neu _ _ _
      have hlog := (hup.sub hlo).log (by simpa using hdiff_ne)
      convert (hlog.const_mul (p.k i.val * (p.u (i.val + 1) - p.u i.val))).neg using 1
      dsimp only [Pi.sub_apply]
      have h0 : ξ + (0 : ℝ) • ζ = ξ := by simp
      rw [h0]
      ring
    have hd_last : HasDerivAt
        (fun t : ℝ ↦ p.a (m + 1) * bN * Real.sqrt Real.pi *
          stefanF ((ξ + t • ζ) ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))
        (bN * Real.sqrt Real.pi *
          deriv stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) *
          ζ ⟨m, Nat.lt_succ_self m⟩) 0 := by
      have hF : HasDerivAt
          (fun t : ℝ ↦ stefanF ((ξ + t • ζ) ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))
          (deriv stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) *
            (ζ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) 0 :=
        hasDerivAt_stefanF_linear_neu (ξ ⟨m, Nat.lt_succ_self m⟩)
          (ζ ⟨m, Nat.lt_succ_self m⟩) (p.a (m + 1))
      refine (hF.const_mul (p.a (m + 1) * bN * Real.sqrt Real.pi)).congr_deriv ?_
      have hapos : p.a (m + 1) ≠ 0 := (p.a_pos (m + 1)).ne'
      field_simp [hapos]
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
    have hfn : (fun t : ℝ ↦ neumannPotential p (m + 1) bN (ξ + t • ζ)) =
        fun t : ℝ ↦
          (∑ i : Fin (m + 1), -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
            Real.log (upperF p (ξ + t • ζ) i - lowerF p (ξ + t • ζ) i))) +
          (p.a (m + 1) * bN * Real.sqrt Real.pi *
            stefanF ((ξ + t • ζ) ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) +
          (∑ i : Fin (m + 1), p.d (i.val + 1) * ((ξ + t • ζ) i) ^ 2) / 4 := by
      ext t
      simp only [neumannPotential_def, Finset.sum_neg_distrib]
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
          (upperF_sub_lowerF_pos p hξ i).ne'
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
      · intro i _ _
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
    have hlast_sum :
        bN * Real.sqrt Real.pi *
            deriv stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) *
            ζ ⟨m, Nat.lt_succ_self m⟩ =
        ∑ j : Fin (m + 1),
          (if j.val + 1 < m + 1 then 0
          else bN * Real.sqrt Real.pi * deriv stefanF (ξ j / p.a (m + 1))) * ζ j := by
      rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
      · simp only [lt_irrefl, ↓reduceIte]
      · intro j _ hj
        have hlt : j.val + 1 < m + 1 := by
          have : j.val ≠ m := fun h ↦ hj (Fin.ext h)
          omega
        simp [hlt]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hlast_sum, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neumannJumpEqs_def]
    by_cases hlt : j.val + 1 < m + 1
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      ring
    · have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      have hk_eq : p.k j.val = p.k m := congrArg p.k (by omega)
      have hu1_eq : p.u (j.val + 1) = p.u (m + 1) := congrArg p.u (by omega)
      have hu0_eq : p.u j.val = p.u m := congrArg p.u (by omega)
      have ha_eq : p.a j.val = p.a m := congrArg p.a (by omega)
      have hd_eq : p.d (j.val + 1) = p.d (m + 1) := congrArg p.d (by omega)
      simp only [hlt, ↓reduceDIte, ↓reduceIte, hsub]
      rw [hk_eq, hu1_eq, hu0_eq, ha_eq, hd_eq]
      ring

/-- Directional derivative of `neumannPotential p n bN` at `ξ ∈ stefanCone n` in direction `ζ`:
equals `∑ j : Fin n, neumannJumpEqs p n bN ξ j * ζ j`. -/
theorem hasDerivAt_neumannPotential_line (p : StefanParams) (n : ℕ) (bN : ℝ)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ stefanCone n) (ζ : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ neumannPotential p n bN (ξ + t • ζ))
      (∑ j : Fin n, neumannJumpEqs p n bN ξ j * ζ j) 0 :=
  hasDerivAt_neumannPotential_line_of_mem_decreasingCone p n bN hξ.1 ζ

/-- Any minimizer `ξ₀ ∈ stefanCone n` of `neumannPotential p n bN` on `nonnegStefanCone n`
satisfies `neumannJumpEqs p n bN ξ₀ j = 0` for all `j : Fin n`. -/
theorem neumannJumpEqs_eq_zero_of_isMinOn (p : StefanParams) (n : ℕ) (bN : ℝ)
    {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ stefanCone n)
    (hmin : IsMinOn (neumannPotential p n bN) (nonnegStefanCone n) ξ₀) (j : Fin n) :
    neumannJumpEqs p n bN ξ₀ j = 0 := by
  let e : Fin n → ℝ := Pi.single j 1
  have hloc : IsLocalMin (fun t : ℝ ↦ neumannPotential p n bN (ξ₀ + t • e)) 0 := by
    have hcont : Continuous (fun t : ℝ ↦ ξ₀ + t • e) := by fun_prop
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), ξ₀ + t • e ∈ stefanCone n := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      rw [zero_smul, add_zero]
      exact (isOpen_stefanCone n).mem_nhds hξ₀
    filter_upwards [hmem] with t ht
    simpa using hmin (stefanCone_subset_nonnegStefanCone n ht)
  have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_neumannPotential_line p n bN hξ₀ e)
  have hsum : ∑ i : Fin n, neumannJumpEqs p n bN ξ₀ i * e i =
      neumannJumpEqs p n bN ξ₀ j := by
    rw [Finset.sum_eq_single j]
    · simp [e]
    · intro i _ hi; simp [e, hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rwa [hsum] at hd

private lemma neumannJumpEqs_of_isMinOn_last_zero (p : StefanParams) (m : ℕ) (bN : ℝ)
    {ξ₀ : Fin (m + 1) → ℝ} (hξ₀ : ξ₀ ∈ nonnegStefanCone (m + 1))
    (hlast : ξ₀ ⟨m, Nat.lt_succ_self m⟩ = 0)
    (hmin : IsMinOn (neumannPotential p (m + 1) bN) (nonnegStefanCone (m + 1)) ξ₀) :
    (∀ i : Fin m, neumannJumpEqs p (m + 1) bN ξ₀ i.castSucc = 0) ∧
      0 ≤ neumannJumpEqs p (m + 1) bN ξ₀ ⟨m, Nat.lt_succ_self m⟩ := by
  have hcont_line : ∀ ζ : Fin (m + 1) → ℝ, Continuous (fun t : ℝ ↦ ξ₀ + t • ζ) := fun _ ↦ by
    fun_prop
  refine ⟨fun i ↦ ?_, ?_⟩
  · let e : Fin (m + 1) → ℝ := Pi.single i.castSucc 1
    have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ i.castSucc :=
      Fin.ne_of_val_ne (by simp; omega)
    have hloc : IsLocalMin (fun t : ℝ ↦ neumannPotential p (m + 1) bN (ξ₀ + t • e)) 0 := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), ξ₀ + t • e ∈ decreasingCone (m + 1) := by
        refine (hcont_line e).continuousAt.preimage_mem_nhds ?_
        rw [zero_smul, add_zero]
        exact (isOpen_decreasingCone (m + 1)).mem_nhds hξ₀.1
      filter_upwards [hmem] with t ht
      have ht_nonneg : ξ₀ + t • e ∈ nonnegStefanCone (m + 1) := by
        refine ⟨ht, fun k ↦ ?_⟩
        have hle : (ξ₀ + t • e) ⟨m, Nat.lt_succ_self m⟩ ≤ (ξ₀ + t • e) k :=
          ht.antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ k.isLt))
        have h0 : (ξ₀ + t • e) ⟨m, Nat.lt_succ_self m⟩ = 0 := by
          simp [e, hlast, hne]
        linarith
      simpa using hmin ht_nonneg
    have hd := hloc.hasDerivAt_eq_zero
      (hasDerivAt_neumannPotential_line_of_mem_decreasingCone p (m + 1) bN hξ₀.1 e)
    have hsum : ∑ j : Fin (m + 1), neumannJumpEqs p (m + 1) bN ξ₀ j * e j =
        neumannJumpEqs p (m + 1) bN ξ₀ i.castSucc := by
      rw [Finset.sum_eq_single i.castSucc]
      · simp [e]
      · intro j _ hj; simp [e, hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [hsum] at hd
  · let e : Fin (m + 1) → ℝ := Pi.single ⟨m, Nat.lt_succ_self m⟩ 1
    have hd := hasDerivAt_neumannPotential_line_of_mem_decreasingCone p (m + 1) bN hξ₀.1 e
    have hsum : ∑ j : Fin (m + 1), neumannJumpEqs p (m + 1) bN ξ₀ j * e j =
        neumannJumpEqs p (m + 1) bN ξ₀ ⟨m, Nat.lt_succ_self m⟩ := by
      rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
      · simp [e]
      · intro j _ hj; simp [e, hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum] at hd
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), ξ₀ + t • e ∈ decreasingCone (m + 1) := by
      refine (hcont_line e).continuousAt.preimage_mem_nhds ?_
      rw [zero_smul, add_zero]
      exact (isOpen_decreasingCone (m + 1)).mem_nhds hξ₀.1
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 ≤ t⁻¹ • (neumannPotential p (m + 1) bN (ξ₀ + (0 + t) • e) -
          neumannPotential p (m + 1) bN (ξ₀ + (0 : ℝ) • e)) := by
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htpos
      change 0 < t at htpos
      have ht_nonneg : ξ₀ + t • e ∈ nonnegStefanCone (m + 1) := by
        refine ⟨ht, fun k ↦ ?_⟩
        have hle : (ξ₀ + t • e) ⟨m, Nat.lt_succ_self m⟩ ≤ (ξ₀ + t • e) k :=
          ht.antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ k.isLt))
        have h0 : (ξ₀ + t • e) ⟨m, Nat.lt_succ_self m⟩ = t := by
          simp [e, hlast]
        linarith
      have hle_val := hmin ht_nonneg
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr htpos.le) (sub_nonneg.mpr hle_val)
    exact ge_of_tendsto hd.tendsto_slope_zero_right hslope

/-! ### Convexity and strict convexity of `\tilde E_n` on `\bar\Omega_n` -/

private lemma convexOn_neg_stefanF_Ici : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ -stefanF x) := by
  let g : ℝ → ℝ := fun x ↦ -stefanF x
  have hg_cont : ContinuousOn g (Set.Ici 0) := continuous_stefanF.neg.continuousOn
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ici 0)) :=
    differentiable_stefanF.neg.differentiableOn
  have hg'_eq : deriv g = fun x : ℝ ↦ -deriv stefanF x := by
    ext x
    exact (hasDerivAt_stefanF x).differentiableAt.hasDerivAt.neg.deriv
  have hg'_diff : DifferentiableOn ℝ (deriv g) (interior (Set.Ici 0)) := by
    rw [hg'_eq]
    exact fun x _ ↦ (hasDerivAt_deriv_stefanF x).differentiableAt.neg.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) hg_cont hg_diff hg'_diff fun x hx ↦ ?_
  rw [interior_Ici] at hx
  change 0 < x at hx
  have hg'' : (deriv^[2] g) x = deriv (deriv g) x := rfl
  rw [hg'', hg'_eq]
  have hd2 : HasDerivAt (fun s : ℝ ↦ -deriv stefanF s) (-(-(x / 2) * deriv stefanF x)) x :=
    (hasDerivAt_deriv_stefanF x).neg
  rw [hd2.deriv]
  have hF' : 0 < deriv stefanF x := deriv_stefanF_pos x
  nlinarith

private lemma convexOn_neumannBoundaryTerm (p : StefanParams) (m : ℕ) {bN : ℝ} (hbN : bN ≤ 0) :
    ConvexOn ℝ (nonnegStefanCone (m + 1))
      (fun ξ : Fin (m + 1) → ℝ ↦
        p.a (m + 1) * bN * Real.sqrt Real.pi *
          stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) := by
  let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hc : 0 ≤ p.a (m + 1) * (-bN) * Real.sqrt Real.pi :=
    mul_nonneg (mul_nonneg (p.a_pos (m + 1)).le (neg_nonneg.mpr hbN)) (Real.sqrt_nonneg _)
  let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
    (p.a (m + 1))⁻¹ • (LinearMap.proj last : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ)
  have heq : (fun ξ : Fin (m + 1) → ℝ ↦
      p.a (m + 1) * bN * Real.sqrt Real.pi * stefanF (ξ last / p.a (m + 1))) =
      fun ξ : Fin (m + 1) → ℝ ↦
        (p.a (m + 1) * (-bN) * Real.sqrt Real.pi) • ((fun x : ℝ ↦ -stefanF x) (L ξ)) := by
    ext ξ
    simp only [L, LinearMap.smul_apply, LinearMap.coe_proj, Function.eval,
      smul_eq_mul, div_eq_inv_mul]
    ring
  rw [heq]
  refine ConvexOn.smul hc ((convexOn_neg_stefanF_Ici.comp_linearMap L).subset ?_
    (convex_nonnegStefanCone (m + 1)))
  intro ξ hξ
  change 0 ≤ (p.a (m + 1))⁻¹ * ξ last
  exact mul_nonneg (inv_nonneg.mpr (p.a_pos (m + 1)).le) (hξ.2 last)

private lemma convexOn_neumannQuad (p : StefanParams) (n : ℕ) :
    ConvexOn ℝ (nonnegStefanCone n)
      (fun ξ : Fin n → ℝ ↦ (∑ i : Fin n, p.d (i.val + 1) * (ξ i) ^ 2) / 4) := by
  have hsum : ConvexOn ℝ (nonnegStefanCone n) (∑ i : Fin n, fun ξ : Fin n → ℝ ↦
      (p.d (i.val + 1) / 4) •
        ((fun x : ℝ ↦ x ^ 2) ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) ξ))) := by
    refine Finset.sum_induction _ (ConvexOn ℝ (nonnegStefanCone n)) (fun _ _ ha hb ↦ ha.add hb)
      (convexOn_const 0 (convex_nonnegStefanCone n)) fun i _ ↦ ?_
    refine ConvexOn.smul (div_nonneg (p.d_nonneg (i.val + 1) (by omega)) (by norm_num)) ?_
    exact ((Even.convexOn_pow (by decide : Even 2)).comp_linearMap
      (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)).subset
      (Set.subset_univ _) (convex_nonnegStefanCone n)
  have heq : (fun ξ : Fin n → ℝ ↦ (∑ i : Fin n, p.d (i.val + 1) * (ξ i) ^ 2) / 4) =
      ∑ i : Fin n, fun ξ : Fin n → ℝ ↦
        (p.d (i.val + 1) / 4) •
          ((fun x : ℝ ↦ x ^ 2) ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) ξ)) := by
    ext ξ
    rw [Finset.sum_div]
    simp only [Finset.sum_apply, LinearMap.coe_proj, Function.eval, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]; exact hsum

/-- Convexity of `neumannPotential p n bN` on `nonnegStefanCone n` for all `n : ℕ` and `bN ≤ 0`. -/
theorem convexOn_neumannPotential (p : StefanParams) (n : ℕ) {bN : ℝ} (hbN : bN ≤ 0) :
    ConvexOn ℝ (nonnegStefanCone n) (neumannPotential p n bN) := by
  have h1 : ConvexOn ℝ (nonnegStefanCone n) (decreasingPotential p n) :=
    (strictConvexOn_decreasingPotential p n).convexOn.subset
      (nonnegStefanCone_subset_decreasingCone n) (convex_nonnegStefanCone n)
  have h3 := convexOn_neumannQuad p n
  cases n with
  | zero =>
    have htot : neumannPotential p 0 bN = decreasingPotential p 0 +
        (fun ξ : Fin 0 → ℝ ↦ (∑ i : Fin 0, p.d (i.val + 1) * (ξ i) ^ 2) / 4) := by
      ext ξ
      simp [neumannPotential_eq_decreasingPotential_add]
    rw [htot]; exact h1.add h3
  | succ m =>
    have h2 := convexOn_neumannBoundaryTerm p m hbN
    have htot : neumannPotential p (m + 1) bN =
        decreasingPotential p (m + 1) +
          (fun ξ : Fin (m + 1) → ℝ ↦
            p.a (m + 1) * bN * Real.sqrt Real.pi *
              stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) +
          (fun ξ : Fin (m + 1) → ℝ ↦ (∑ i : Fin (m + 1), p.d (i.val + 1) * (ξ i) ^ 2) / 4) := by
      ext ξ
      rw [neumannPotential_eq_decreasingPotential_add]
      rfl
    rw [htot]; exact (h1.add h2).add h3

/-- Strict convexity of `neumannPotential p n bN` on `nonnegStefanCone n` for `1 ≤ n` and
`bN < 0` (`EPanov1.tex` §2). -/
theorem strictConvexOn_neumannPotential (p : StefanParams) {n : ℕ} (hn : 1 ≤ n) {bN : ℝ}
    (hbN : bN < 0) :
    StrictConvexOn ℝ (nonnegStefanCone n) (neumannPotential p n bN) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  have h1 : StrictConvexOn ℝ (nonnegStefanCone (m + 1)) (decreasingPotential p (m + 1)) :=
    (strictConvexOn_decreasingPotential p (m + 1)).subset
      (nonnegStefanCone_subset_decreasingCone (m + 1)) (convex_nonnegStefanCone (m + 1))
  have h2 := convexOn_neumannBoundaryTerm p m hbN.le
  have htot : neumannPotential p (m + 1) bN =
      decreasingPotential p (m + 1) +
        (fun ξ : Fin (m + 1) → ℝ ↦
          p.a (m + 1) * bN * Real.sqrt Real.pi *
            stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) +
        (fun ξ : Fin (m + 1) → ℝ ↦ (∑ i : Fin (m + 1), p.d (i.val + 1) * (ξ i) ^ 2) / 4) := by
    ext ξ
    rw [neumannPotential_eq_decreasingPotential_add]
    rfl
  rw [htot]
  exact (h1.add_convexOn h2).add_convexOn (convexOn_neumannQuad p (m + 1))

private lemma neumannPotential_strictMin_of_firstOrder (p : StefanParams) (m : ℕ) {bN : ℝ}
    (hbN : bN < 0) {ξ η : Fin (m + 1) → ℝ} (hξ : ξ ∈ nonnegStefanCone (m + 1))
    (hinner : ∀ i : Fin m, neumannJumpEqs p (m + 1) bN ξ i.castSucc = 0)
    (hlast : 0 ≤ neumannJumpEqs p (m + 1) bN ξ ⟨m, Nat.lt_succ_self m⟩)
    (hlast_eq : 0 < ξ ⟨m, Nat.lt_succ_self m⟩ →
      neumannJumpEqs p (m + 1) bN ξ ⟨m, Nat.lt_succ_self m⟩ = 0)
    (hη : η ∈ nonnegStefanCone (m + 1)) (hne : η ≠ ξ) :
    neumannPotential p (m + 1) bN ξ < neumannPotential p (m + 1) bN η := by
  let φ : ℝ → ℝ := fun t ↦ neumannPotential p (m + 1) bN (ξ + t • (η - ξ))
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ξ + t • (η - ξ) ∈ nonnegStefanCone (m + 1) := by
    rintro t ⟨ht0, ht1⟩
    have hcomb : ξ + t • (η - ξ) = (1 - t) • ξ + t • η := by
      ext i; simp [smul_eq_mul]; ring
    rw [hcomb]
    exact convex_nonnegStefanCone (m + 1) hξ hη (sub_nonneg.mpr ht1) ht0 (by ring)
  have hsc : StrictConvexOn ℝ (Set.Icc 0 1) φ := by
    refine ⟨convex_Icc 0 1, ?_⟩
    rintro t₁ ht₁ t₂ ht₂ ht_ne a b ha hb hab
    have hpt_ne : ξ + t₁ • (η - ξ) ≠ ξ + t₂ • (η - ξ) := by
      intro heq
      have hsmul : (t₁ - t₂) • (η - ξ) = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr (add_left_cancel heq)
      rcases smul_eq_zero.mp hsmul with ht0 | hdiff0
      · exact ht_ne (sub_eq_zero.mp ht0)
      · exact hne (sub_eq_zero.mp hdiff0)
    have harg : ξ + (a • t₁ + b • t₂) • (η - ξ) =
        a • (ξ + t₁ • (η - ξ)) + b • (ξ + t₂ • (η - ξ)) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc ξ i + (a * t₁ + b * t₂) * (η i - ξ i)
          = (a + b) * ξ i + (a * t₁ + b * t₂) * (η i - ξ i) := by rw [hab, one_mul]
        _ = a * (ξ i + t₁ * (η i - ξ i)) + b * (ξ i + t₂ * (η i - ξ i)) := by ring
    dsimp only [φ]
    rw [harg]
    exact (strictConvexOn_neumannPotential p (Nat.succ_pos m) hbN).2
      (hseg t₁ ht₁) (hseg t₂ ht₂) hpt_ne ha hb hab
  have hd0 : HasDerivAt φ
      (∑ j : Fin (m + 1), neumannJumpEqs p (m + 1) bN ξ j * (η - ξ) j) 0 :=
    hasDerivAt_neumannPotential_line_of_mem_decreasingCone p (m + 1) bN hξ.1 (η - ξ)
  have hd0_nonneg : 0 ≤ ∑ j : Fin (m + 1), neumannJumpEqs p (m + 1) bN ξ j * (η - ξ) j := by
    rw [Fin.sum_univ_castSucc]
    have hsum_inner : ∑ i : Fin m, neumannJumpEqs p (m + 1) bN ξ i.castSucc *
        (η - ξ) i.castSucc = 0 := by
      simp [hinner]
    rw [hsum_inner, zero_add]
    have hlast_fin : (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := rfl
    rw [hlast_fin]
    rcases (hξ.2 ⟨m, Nat.lt_succ_self m⟩).eq_or_lt with h0 | hpos
    · have hdiff_nn : 0 ≤ (η - ξ) ⟨m, Nat.lt_succ_self m⟩ := by
        simp only [Pi.sub_apply]
        linarith [hη.2 ⟨m, Nat.lt_succ_self m⟩]
      exact mul_nonneg hlast hdiff_nn
    · simp [hlast_eq hpos]
  by_contra hle
  push Not at hle
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_lt : φ (1 / 2) < φ 0 := by
    have hstep := hsc.2 h0_mem h1_mem zero_ne_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have harg : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
    rw [harg] at hstep
    have h0_eq : φ 0 = neumannPotential p (m + 1) bN ξ := by simp [φ]
    have h1_eq : φ 1 = neumannPotential p (m + 1) bN η := by simp [φ]
    simp only [smul_eq_mul, h0_eq, h1_eq] at hstep ⊢
    linarith
  set δ := φ 0 - φ (1 / 2)
  have hδ : 0 < δ := sub_pos.mpr hhalf_lt
  have hslope_le : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (φ (0 + s) - φ 0) ≤ -2 * δ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    have hconv := hsc.convexOn.2 h0_mem hhalf_mem (by linarith [hs.2] : (0 : ℝ) ≤ 1 - 2 * s)
      (by linarith [hs.1] : (0 : ℝ) ≤ 2 * s) (by ring)
    have harg : (1 - 2 * s) • (0 : ℝ) + (2 * s) • (1 / 2 : ℝ) = s := by
      simp [smul_eq_mul]; ring
    rw [harg] at hconv
    simp only [zero_add, smul_eq_mul] at hconv ⊢
    have hdiff : φ s - φ 0 ≤ s * (-2 * δ) := by
      dsimp only [δ]; linarith
    calc s⁻¹ * (φ s - φ 0) ≤ s⁻¹ * (s * (-2 * δ)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hs.1.le)
      _ = -2 * δ := by field_simp [hs.1.ne']
  have hcontra : ∑ j : Fin (m + 1), neumannJumpEqs p (m + 1) bN ξ j * (η - ξ) j ≤ -2 * δ :=
    le_of_tendsto hd0.tendsto_slope_zero_right hslope_le
  linarith

/-! ### Coercivity (`Proposition 2.1` / `\label{th4}`) and unique minimizer -/

private lemma phaseLogTerm_nonneg_of_mem_nonnegStefanCone (p : StefanParams) {n : ℕ}
    {ξ : Fin n → ℝ} (hξ : ξ ∈ nonnegStefanCone n) (i : Fin n) :
    0 ≤ -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
      Real.log (upperF p ξ i - lowerF p ξ i)) := by
  have hdiff_pos := upperF_sub_lowerF_pos p hξ.1 i
  have hdiff_le_one : upperF p ξ i - lowerF p ξ i ≤ 1 := by
    have hlo_nn : 0 ≤ lowerF p ξ i :=
      stefanF_nonneg (div_nonneg (hξ.2 i) (p.a_pos i.val).le)
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      rw [upperF_zero]
      linarith
    | succ m =>
      rw [upperF_succ]
      have hup_lt : stefanF (ξ ⟨m, Nat.lt_of_succ_lt hiv⟩ / p.a (m + 1)) < 1 := stefanF_lt_one _
      linarith
  have hlog_nonpos : Real.log (upperF p ξ i - lowerF p ξ i) ≤ 0 :=
    Real.log_nonpos hdiff_pos.le hdiff_le_one
  have hku : 0 < p.k i.val * (p.u (i.val + 1) - p.u i.val) :=
    mul_pos (p.k_pos i.val) (p.u_sub_pos i.val)
  nlinarith

/-- `Proposition 2.1` (`\label{th4}`, coercivity): for any `bN, c : ℝ`, the sublevel set
`{ξ ∈ nonnegStefanCone n | neumannPotential p n bN ξ ≤ c}` is compact. -/
theorem isCompact_neumannSublevel (p : StefanParams) (n : ℕ) (bN c : ℝ) :
    IsCompact {ξ ∈ nonnegStefanCone n | neumannPotential p n bN ξ ≤ c} := by
  cases n with
  | zero =>
    exact Set.Subsingleton.isCompact fun x _ y _ ↦ Subsingleton.elim x y
  | succ m =>
    let B : ℝ := |p.a (m + 1) * bN * Real.sqrt Real.pi|
    let c₁ : ℝ := c + B
    have hsub_c1 : ∀ ξ ∈ nonnegStefanCone (m + 1), neumannPotential p (m + 1) bN ξ ≤ c →
        -∑ i : Fin (m + 1), p.k i.val * (p.u (i.val + 1) - p.u i.val) *
            Real.log (upperF p ξ i - lowerF p ξ i) +
          (∑ i : Fin (m + 1), p.d (i.val + 1) * (ξ i) ^ 2) / 4 ≤ c₁ := by
      intro ξ _ hEc
      have hF_abs : |stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))| ≤ 1 := by
        rw [abs_le]
        exact ⟨(neg_one_lt_stefanF _).le, (stefanF_lt_one _).le⟩
      have hbnd : -(p.a (m + 1) * bN * Real.sqrt Real.pi *
          stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) ≤ B := by
        calc -(p.a (m + 1) * bN * Real.sqrt Real.pi *
              stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))
            ≤ |p.a (m + 1) * bN * Real.sqrt Real.pi *
                stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))| := neg_le_abs _
          _ = B * |stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))| := abs_mul _ _
          _ ≤ B * 1 := mul_le_mul_of_nonneg_left hF_abs (abs_nonneg _)
          _ = B := mul_one B
      rw [neumannPotential_def] at hEc
      dsimp only [c₁]
      linarith
    by_cases hc₁ : c₁ < 0
    · have hemp : {ξ ∈ nonnegStefanCone (m + 1) |
          neumannPotential p (m + 1) bN ξ ≤ c} = ∅ := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hξ hEc
        have hle := hsub_c1 ξ hξ hEc
        have hsum1 : 0 ≤ -∑ i : Fin (m + 1), p.k i.val * (p.u (i.val + 1) - p.u i.val) *
            Real.log (upperF p ξ i - lowerF p ξ i) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_nonneg fun i _ ↦ phaseLogTerm_nonneg_of_mem_nonnegStefanCone p hξ i
        have hquad : 0 ≤ (∑ i : Fin (m + 1), p.d (i.val + 1) * (ξ i) ^ 2) / 4 := by
          refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by norm_num)
          exact mul_nonneg (p.d_nonneg (i.val + 1) (Nat.succ_pos i.val)) (sq_nonneg _)
        linarith
      rw [hemp]; exact isCompact_empty
    push Not at hc₁
    let c₀ := p.k 0 * (p.u 1 - p.u 0)
    have hc₀ : 0 < c₀ := mul_pos (p.k_pos 0) (p.u_sub_pos 0)
    let r₂ := p.a 0 * stefanFInv (1 - Real.exp (-c₁ / c₀))
    let δ : ℕ → ℝ :=
      fun i ↦ p.a i * Real.exp (-c₁ / (p.k i * (p.u (i + 1) - p.u i)))
    have hr₂_nonneg : 0 ≤ r₂ := by
      refine mul_nonneg (p.a_pos 0).le ?_
      have hexp_le : Real.exp (-c₁ / c₀) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₁) hc₀.le)
      have hmem : 1 - Real.exp (-c₁ / c₀) ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [Real.exp_pos (-c₁ / c₀)], by linarith [Real.exp_pos (-c₁ / c₀)]⟩
      rw [← stefanFInv_zero]
      exact strictMonoOn_stefanFInv.monotoneOn
        ⟨by norm_num, by norm_num⟩ hmem (by linarith)
    have hδ_pos : ∀ i, 0 < δ i := fun i ↦ mul_pos (p.a_pos i) (Real.exp_pos _)
    let K : Set (Fin (m + 1) → ℝ) :=
      {ξ | 0 ≤ ξ ⟨m, Nat.lt_succ_self m⟩ ∧ ξ ⟨0, Nat.succ_pos m⟩ ≤ r₂ ∧
        ∀ (i : ℕ) (hi : i + 1 < m + 1),
          δ (i + 1) ≤ ξ ⟨i, Nat.lt_of_succ_lt hi⟩ - ξ ⟨i + 1, hi⟩}
    have hK_sub : K ⊆ nonnegStefanCone (m + 1) := by
      intro ξ ⟨h0, _, hsep⟩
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
      refine ⟨r₂, fun ξ hξ ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr₂_nonneg]
      intro i
      have hanti := (hK_sub hξ).1
      have hlo : 0 ≤ ξ i := (hK_sub hξ).2 i
      have hhi : ξ i ≤ r₂ := (hanti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))).trans hξ.2.1
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, hhi⟩
    have hK_closed : IsClosed K := by
      have heq : K =
          {ξ : Fin (m + 1) → ℝ | 0 ≤ ξ ⟨m, Nat.lt_succ_self m⟩} ∩
          {ξ : Fin (m + 1) → ℝ | ξ ⟨0, Nat.succ_pos m⟩ ≤ r₂} ∩
          ⋂ q : {i : ℕ // i + 1 < m + 1},
            {ξ : Fin (m + 1) → ℝ |
              δ (q.1 + 1) ≤ ξ ⟨q.1, Nat.lt_of_succ_lt q.2⟩ - ξ ⟨q.1 + 1, q.2⟩} := by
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
    have hsub_K : {ξ ∈ nonnegStefanCone (m + 1) | neumannPotential p (m + 1) bN ξ ≤ c} ⊆ K := by
      intro ξ ⟨hξ, hEc⟩
      have hle_c1 := hsub_c1 ξ hξ hEc
      have hterm_le : ∀ i : Fin (m + 1),
          -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
            Real.log (upperF p ξ i - lowerF p ξ i)) ≤ c₁ := by
        intro i
        have hpos_all : ∀ j : Fin (m + 1),
            0 ≤ -(p.k j.val * (p.u (j.val + 1) - p.u j.val) *
              Real.log (upperF p ξ j - lowerF p ξ j)) :=
          fun j ↦ phaseLogTerm_nonneg_of_mem_nonnegStefanCone p hξ j
        have hle_sum : -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
            Real.log (upperF p ξ i - lowerF p ξ i)) ≤
            -∑ j : Fin (m + 1), p.k j.val * (p.u (j.val + 1) - p.u j.val) *
              Real.log (upperF p ξ j - lowerF p ξ j) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.single_le_sum (fun j _ ↦ hpos_all j) (Finset.mem_univ i)
        have hquad_nn : 0 ≤ (∑ j : Fin (m + 1), p.d (j.val + 1) * (ξ j) ^ 2) / 4 := by
          refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (by norm_num)
          exact mul_nonneg (p.d_nonneg (j.val + 1) (Nat.succ_pos j.val)) (sq_nonneg _)
        linarith
      refine ⟨hξ.2 ⟨m, Nat.lt_succ_self m⟩, ?_, ?_⟩
      · have ht0 := hterm_le ⟨0, Nat.succ_pos m⟩
        rw [upperF_zero, lowerF_eq] at ht0
        have hdiff_pos : 0 < 1 - stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0) :=
          sub_pos.mpr (stefanF_lt_one _)
        have hlog : -c₁ / c₀ ≤ Real.log (1 - stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0)) := by
          rw [div_le_iff₀ hc₀]; dsimp only [c₀] at ht0 ⊢; linarith
        have hexp : Real.exp (-c₁ / c₀) ≤ 1 - stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0) :=
          (Real.le_log_iff_exp_le hdiff_pos).mp hlog
        have hle : stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0) ≤ 1 - Real.exp (-c₁ / c₀) := by linarith
        have hmem : 1 - Real.exp (-c₁ / c₀) ∈ Set.Ioo (-1 : ℝ) 1 :=
          ⟨by linarith [neg_one_lt_stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0)],
           by linarith [Real.exp_pos (-c₁ / c₀)]⟩
        have hinv2 : ξ ⟨0, Nat.succ_pos m⟩ / p.a 0 ≤ stefanFInv (1 - Real.exp (-c₁ / c₀)) := by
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
        have hlog : -c₁ / (p.k (i + 1) * (p.u (i + 2) - p.u (i + 1))) ≤
            Real.log (stefanF (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ / p.a (i + 1)) -
              stefanF (ξ ⟨i + 1, hi⟩ / p.a (i + 1))) := by
          rw [div_le_iff₀ hci_pos]; linarith
        have hexp : Real.exp (-c₁ / (p.k (i + 1) * (p.u (i + 2) - p.u (i + 1)))) ≤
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
        have hle3 : Real.exp (-c₁ / (p.k (i + 1) * (p.u (i + 2) - p.u (i + 1)))) ≤
            (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ - ξ ⟨i + 1, hi⟩) / p.a (i + 1) := hexp.trans hlip
        rwa [le_div_iff₀ (p.a_pos (i + 1)), mul_comm] at hle3
    have heq_sub : {ξ ∈ nonnegStefanCone (m + 1) | neumannPotential p (m + 1) bN ξ ≤ c} =
        {ξ ∈ K | neumannPotential p (m + 1) bN ξ ≤ c} := by
      ext ξ
      exact ⟨fun h ↦ ⟨hsub_K h, h.2⟩, fun h ↦ ⟨hK_sub h.1, h.2⟩⟩
    rw [heq_sub]
    have hcontK : ContinuousOn (neumannPotential p (m + 1) bN) K :=
      (continuousOn_neumannPotential p (m + 1) bN).mono (hK_sub.trans
        (nonnegStefanCone_subset_decreasingCone (m + 1)))
    have hcl : IsClosed {ξ ∈ K | neumannPotential p (m + 1) bN ξ ≤ c} :=
      hcontK.preimage_isClosed_of_isClosed hK_closed isClosed_Iic
    exact Metric.isCompact_of_isClosed_isBounded hcl (hK_bdd.subset fun _ h ↦ h.1)

/-- `nonnegStefanCone n` is nonempty for every `n : ℕ`. -/
theorem nonnegStefanCone_nonempty (n : ℕ) : (nonnegStefanCone n).Nonempty := by
  obtain ⟨ξ, hξ⟩ := stefanCone_nonempty n
  exact ⟨ξ, stefanCone_subset_nonnegStefanCone n hξ⟩

/-- `Proposition 2.1` (`\label{th4}`, global minimum attainment): for any `bN : ℝ`, the Neumann
potential `neumannPotential p n bN` attains its global minimum on `nonnegStefanCone n`. -/
theorem exists_isMinOn_neumannPotential (p : StefanParams) (n : ℕ) (bN : ℝ) :
    ∃ ξ₀ ∈ nonnegStefanCone n, IsMinOn (neumannPotential p n bN) (nonnegStefanCone n) ξ₀ := by
  obtain ⟨ξ_init, hξ_init⟩ := nonnegStefanCone_nonempty n
  let c := neumannPotential p n bN ξ_init
  let S : Set (Fin n → ℝ) := {ξ ∈ nonnegStefanCone n | neumannPotential p n bN ξ ≤ c}
  have hS_ne : S.Nonempty := ⟨ξ_init, hξ_init, le_rfl⟩
  have hS_comp : IsCompact S := isCompact_neumannSublevel p n bN c
  have hS_cont : ContinuousOn (neumannPotential p n bN) S :=
    (continuousOn_neumannPotential p n bN).mono
      (fun _ h ↦ nonnegStefanCone_subset_decreasingCone n h.1)
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ := hS_comp.exists_isMinOn hS_ne hS_cont
  refine ⟨ξ₀, hξ₀_mem.1, fun ξ hξ ↦ ?_⟩
  by_cases hle : neumannPotential p n bN ξ ≤ c
  · exact hξ₀_min ⟨hξ, hle⟩
  · push Not at hle
    exact hξ₀_mem.2.trans hle.le

/-- Existence and uniqueness of the global minimizer of `neumannPotential p n bN` on
`nonnegStefanCone n` when `bN < 0` (`EPanov1.tex` §2). -/
theorem existsUnique_isMinOn_neumannPotential (p : StefanParams) (n : ℕ) {bN : ℝ} (hbN : bN < 0) :
    ∃! ξ₀ : Fin n → ℝ,
      ξ₀ ∈ nonnegStefanCone n ∧ IsMinOn (neumannPotential p n bN) (nonnegStefanCone n) ξ₀ := by
  obtain ⟨ξ₀, hξ₀, hmin₀⟩ := exists_isMinOn_neumannPotential p n bN
  refine ⟨ξ₀, ⟨hξ₀, hmin₀⟩, fun ξ₁ ⟨hξ₁, hmin₁⟩ ↦ ?_⟩
  cases n with
  | zero => exact Subsingleton.elim ξ₁ ξ₀
  | succ m =>
    by_contra hne
    have hmid : (1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₀ ∈ nonnegStefanCone (m + 1) :=
      convex_nonnegStefanCone (m + 1) hξ₁ hξ₀ (by norm_num) (by norm_num) (by norm_num)
    have hlt := (strictConvexOn_neumannPotential p (Nat.succ_pos m) hbN).2 hξ₁ hξ₀ hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hle1 : neumannPotential p (m + 1) bN ξ₁ ≤
        neumannPotential p (m + 1) bN ((1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₀) := hmin₁ hmid
    have hle0 : neumannPotential p (m + 1) bN ξ₀ ≤ neumannPotential p (m + 1) bN ξ₁ := hmin₀ hξ₁
    simp only [smul_eq_mul] at hlt
    linarith

/-- Canonical global minimizer `\bar\xi^n \in \bar\Omega_n` of `neumannPotential p n bN` on
`nonnegStefanCone n`. -/
def neumannMinimizer (p : StefanParams) (n : ℕ) (bN : ℝ) : Fin n → ℝ :=
  Classical.choose (exists_isMinOn_neumannPotential p n bN)

theorem neumannMinimizer_mem_nonnegStefanCone (p : StefanParams) (n : ℕ) (bN : ℝ) :
    neumannMinimizer p n bN ∈ nonnegStefanCone n :=
  (Classical.choose_spec (exists_isMinOn_neumannPotential p n bN)).1

theorem neumannMinimizer_isMinOn (p : StefanParams) (n : ℕ) (bN : ℝ) :
    IsMinOn (neumannPotential p n bN) (nonnegStefanCone n) (neumannMinimizer p n bN) :=
  (Classical.choose_spec (exists_isMinOn_neumannPotential p n bN)).2

theorem neumannMinimizer_eq_of_isMinOn (p : StefanParams) (n : ℕ) {bN : ℝ} (hbN : bN < 0)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ nonnegStefanCone n)
    (hmin : IsMinOn (neumannPotential p n bN) (nonnegStefanCone n) ξ) :
    neumannMinimizer p n bN = ξ :=
  ((existsUnique_isMinOn_neumannPotential p n hbN).unique
    ⟨neumannMinimizer_mem_nonnegStefanCone p n bN, neumannMinimizer_isMinOn p n bN⟩
    ⟨hξ, hmin⟩)

/-! ### Case A / Case B minimizer dichotomy (`\eqref{mc1}`–`\eqref{cB}`) -/

/-- Threshold Neumann flux `\gamma_n` (`EPanov1.tex` `\eqref{con0}`, `\eqref{cB}`, `Lemma 2.1`):
`\gamma_0 = 0`, `\gamma_1 = k_0(u_1 - u_0)/(a_0\sqrt{\pi})`, and
`\gamma_{m+2} = k_{m+1}(u_{m+2} - u_{m+1})/(a_{m+1}\sqrt{\pi} F(\xi^{m+2}_{m+1}/a_{m+1}))`. -/
def neumannThreshold (p : StefanParams) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    p.k k * (p.u (k + 1) - p.u k) /
      (p.a k * Real.sqrt Real.pi *
        match k with
        | 0 => 1
        | m + 1 => stefanF (dirichletMinimizer p (m + 1) (p.u (m + 2))
            ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))

@[simp]
theorem neumannThreshold_zero (p : StefanParams) : neumannThreshold p 0 = 0 := rfl

theorem neumannThreshold_one (p : StefanParams) :
    neumannThreshold p 1 = p.k 0 * (p.u 1 - p.u 0) / (p.a 0 * Real.sqrt Real.pi) := by
  simp [neumannThreshold]

theorem neumannThreshold_succ_succ (p : StefanParams) (m : ℕ) :
    neumannThreshold p (m + 2) =
      p.k (m + 1) * (p.u (m + 2) - p.u (m + 1)) /
        (p.a (m + 1) * Real.sqrt Real.pi *
          stefanF (dirichletMinimizer p (m + 1) (p.u (m + 2))
            ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) := rfl

/-- Positivity `0 < neumannThreshold p n` for `1 ≤ n`. -/
theorem neumannThreshold_pos (p : StefanParams) {n : ℕ} (hn : 1 ≤ n) :
    0 < neumannThreshold p n := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨k, rfl⟩
  dsimp only [neumannThreshold]
  refine div_pos (mul_pos (p.k_pos k) (p.u_sub_pos k)) (mul_pos (mul_pos (p.a_pos k)
    (Real.sqrt_pos.mpr Real.pi_pos)) ?_)
  cases k with
  | zero => exact zero_lt_one
  | succ m =>
    exact stefanF_pos (div_pos
      ((dirichletMinimizer_mem_stefanCone p (m + 1) (p.u (m + 2))).2 _) (p.a_pos (m + 1)))

private lemma neumannJumpEqs_last_zero_castSucc (p : StefanParams) (m : ℕ) (bN : ℝ)
    {ξ : Fin (m + 1) → ℝ} (hlast : ξ ⟨m, Nat.lt_succ_self m⟩ = 0) (i : Fin m) :
    neumannJumpEqs p (m + 1) bN ξ i.castSucc =
      dirichletJumpEqs p m (p.u (m + 1))
        (fun r : Fin m ↦ ξ ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) i := by
  let ξ' : Fin m → ℝ := fun r ↦ ξ ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
  rw [neumannJumpEqs_def, dirichletJumpEqs_def]
  have hlt : (i.castSucc : Fin (m + 1)).val + 1 < m + 1 := Nat.succ_lt_succ i.isLt
  rw [dite_eq_left hlt]
  have hup : upperF p ξ i.castSucc = upperF p ξ' i := by
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => simp only [Fin.castSucc_mk, upperF_zero]
    | succ k => simp only [Fin.castSucc_mk, upperF_succ, ξ']
  have hlo : lowerF p ξ i.castSucc = lowerF p ξ' i := rfl
  change p.d (i.val + 1) * ξ' i / 2 +
      p.k (i.val + 1) * (p.u (i.val + 2) - p.u (i.val + 1)) *
        deriv stefanF (ξ' i / p.a (i.val + 1)) /
        (p.a (i.val + 1) * (stefanF (ξ ⟨i.val + 1, hlt⟩ / p.a (i.val + 1)) -
          stefanF (ξ' i / p.a (i.val + 1)))) -
      p.k i.val * (p.u (i.val + 1) - p.u i.val) * deriv stefanF (ξ' i / p.a i.val) /
        (p.a i.val * (lowerF p ξ i.castSucc - upperF p ξ i.castSucc)) = _
  rw [hup, hlo]
  by_cases hm : i.val + 1 < m
  · have hne : i.val + 1 ≠ m := hm.ne
    rw [dite_eq_left hm, ite_eq_right hne]
  · have heq : i.val + 1 = m := by omega
    have hfin : (⟨i.val + 1, hlt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
    rw [dite_eq_right hm, ite_eq_left heq, hfin, hlast, zero_div, stefanF_zero,
      show i.val + 2 = m + 1 by omega]

private lemma neumannJumpEqs_last_zero_last_zero (p : StefanParams) (bN : ℝ)
    {ξ : Fin 1 → ℝ} (hlast : ξ ⟨0, Nat.lt_succ_self 0⟩ = 0) :
    neumannJumpEqs p 1 bN ξ ⟨0, Nat.lt_succ_self 0⟩ = bN + neumannThreshold p 1 := by
  rw [neumannJumpEqs_def, dite_eq_right (lt_irrefl 1)]
  simp only [Nat.sub_self, hlast, zero_div]
  rw [lowerF_eq, upperF_zero, hlast, zero_div, stefanF_zero, deriv_stefanF, neumannThreshold_one]
  norm_num
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha : p.a 0 ≠ 0 := (p.a_pos 0).ne'
  field_simp [hpi, ha]
  ring

private lemma neumannJumpEqs_last_zero_last_succ (p : StefanParams) (k : ℕ) (bN : ℝ)
    {ξ : Fin (k + 2) → ℝ} (hξ : StrictAnti ξ) (hlast : ξ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0) :
    neumannJumpEqs p (k + 2) bN ξ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ =
      bN + p.k (k + 1) * (p.u (k + 2) - p.u (k + 1)) /
        (p.a (k + 1) * Real.sqrt Real.pi *
          stefanF (ξ ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ / p.a (k + 1))) := by
  rw [neumannJumpEqs_def, dite_eq_right (lt_irrefl (k + 2))]
  have hsub : k + 2 - 1 = k + 1 := Nat.add_sub_cancel (k + 1) 1
  simp only [hsub, hlast, zero_div]
  rw [lowerF_eq, upperF_succ, hlast, zero_div, stefanF_zero, deriv_stefanF]
  norm_num
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha : p.a (k + 1) ≠ 0 := (p.a_pos (k + 1)).ne'
  have hlt : (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : Fin (k + 2)) <
      ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ :=
    Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
  have hξk_pos : 0 < ξ ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := by
    linarith [hξ hlt]
  have hFne : stefanF (ξ ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ / p.a (k + 1)) ≠ 0 :=
    (stefanF_pos (div_pos hξk_pos (p.a_pos (k + 1)))).ne'
  field_simp [hpi, ha, hFne]
  ring

/-- Case B criterion (`EPanov1.tex` `\eqref{mc1}`–`\eqref{cB}`): for `bN < 0`, the global
minimizer `\bar\xi^{m+1}` of `\tilde E_{m+1}` on `\bar\Omega_{m+1}` lies on the boundary
`\bar\xi^{m+1}_m = 0` iff `-bN ≤ neumannThreshold p (m + 1)`. -/
theorem neumannMinimizer_last_eq_zero_iff (p : StefanParams) (m : ℕ) {bN : ℝ} (hbN : bN < 0) :
    neumannMinimizer p (m + 1) bN ⟨m, Nat.lt_succ_self m⟩ = 0 ↔
      -bN ≤ neumannThreshold p (m + 1) := by
  constructor
  · intro hlast
    let ξ₀ := neumannMinimizer p (m + 1) bN
    have hξ₀ : ξ₀ ∈ nonnegStefanCone (m + 1) := neumannMinimizer_mem_nonnegStefanCone p (m + 1) bN
    have hmin₀ : IsMinOn (neumannPotential p (m + 1) bN) (nonnegStefanCone (m + 1)) ξ₀ :=
      neumannMinimizer_isMinOn p (m + 1) bN
    obtain ⟨hinner, hbdry⟩ := neumannJumpEqs_of_isMinOn_last_zero p m bN hξ₀ hlast hmin₀
    let ξ' : Fin m → ℝ := fun r ↦ ξ₀ ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
    have hξ'_cone : ξ' ∈ stefanCone m := by
      refine ⟨fun i j hij ↦ hξ₀.1 hij, fun i ↦ ?_⟩
      have hlt : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) < ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.mk_lt_mk.mpr i.isLt
      have hgt := hξ₀.1 hlt
      linarith
    have hξ'_eq : ξ' = dirichletMinimizer p m (p.u (m + 1)) := by
      symm
      refine dirichletMinimizer_eq_of_jumpEqs_zero p m (p.u_lt_succ m) hξ'_cone fun i ↦ ?_
      rw [← neumannJumpEqs_last_zero_castSucc p m bN hlast i]
      exact hinner i
    rcases m with _ | k
    · rw [neumannJumpEqs_last_zero_last_zero p bN hlast] at hbdry
      linarith
    · rw [neumannJumpEqs_last_zero_last_succ p k bN hξ₀.1 hlast] at hbdry
      have hcoord : ξ₀ ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ =
          dirichletMinimizer p (k + 1) (p.u (k + 2)) ⟨k, Nat.lt_succ_self k⟩ :=
        congrFun hξ'_eq ⟨k, Nat.lt_succ_self k⟩
      rw [hcoord, ← neumannThreshold_succ_succ] at hbdry
      linarith
  · intro hle
    let d := dirichletMinimizer p m (p.u (m + 1))
    have hd_cone : d ∈ stefanCone m := dirichletMinimizer_mem_stefanCone p m (p.u (m + 1))
    let ξ_cand : Fin (m + 1) → ℝ := fun r ↦ if h : r.val < m then d ⟨r.val, h⟩ else 0
    have hcand_last : ξ_cand ⟨m, Nat.lt_succ_self m⟩ = 0 := dite_eq_right (lt_irrefl m)
    have hcand_cast : ∀ i : Fin m, ξ_cand i.castSucc = d i := fun i ↦ dite_eq_left i.isLt
    have hcand_cone : ξ_cand ∈ nonnegStefanCone (m + 1) := by
      refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
      · dsimp only [ξ_cand]
        by_cases ha : a.val < m <;> by_cases hb : b.val < m
        · rw [dite_eq_left ha, dite_eq_left hb]
          exact hd_cone.1 (Fin.mk_lt_mk.mpr hab)
        · rw [dite_eq_left ha, dite_eq_right hb]
          exact hd_cone.2 ⟨a.val, ha⟩
        · exfalso
          have hab' : a.val < b.val := hab
          omega
        · exfalso
          have hab' : a.val < b.val := hab
          omega
      · dsimp only [ξ_cand]
        by_cases ha : a.val < m
        · rw [dite_eq_left ha]
          exact (hd_cone.2 ⟨a.val, ha⟩).le
        · rw [dite_eq_right ha]
    have hcand_inner : ∀ i : Fin m, neumannJumpEqs p (m + 1) bN ξ_cand i.castSucc = 0 := by
      intro i
      rw [neumannJumpEqs_last_zero_castSucc p m bN hcand_last i]
      have hpref : (fun r : Fin m ↦ ξ_cand ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) = d :=
        funext fun r ↦ hcand_cast r
      rw [hpref]
      exact dirichletMinimizer_jumpEqs_zero p m (p.u_lt_succ m) i
    have hcand_bdry : 0 ≤ neumannJumpEqs p (m + 1) bN ξ_cand ⟨m, Nat.lt_succ_self m⟩ := by
      rcases m with _ | k
      · rw [neumannJumpEqs_last_zero_last_zero p bN hcand_last]
        linarith
      · rw [neumannJumpEqs_last_zero_last_succ p k bN hcand_cone.1 hcand_last]
        have hcoord : ξ_cand ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ =
            d ⟨k, Nat.lt_succ_self k⟩ :=
          hcand_cast ⟨k, Nat.lt_succ_self k⟩
        rw [hcoord, ← neumannThreshold_succ_succ]
        linarith
    have hcand_min : IsMinOn (neumannPotential p (m + 1) bN) (nonnegStefanCone (m + 1)) ξ_cand := by
      intro η hη
      by_cases heq : η = ξ_cand
      · rw [heq]; exact le_rfl
      · exact (neumannPotential_strictMin_of_firstOrder p m hbN hcand_cone hcand_inner
          hcand_bdry (fun hpos ↦ by linarith) hη heq).le
    have hmin_eq : neumannMinimizer p (m + 1) bN = ξ_cand :=
      neumannMinimizer_eq_of_isMinOn p (m + 1) hbN hcand_cone hcand_min
    rw [hmin_eq, hcand_last]

/-- Case A criterion (`EPanov1.tex` §2): for `bN < 0`, the last coordinate of the global
minimizer `\bar\xi^{m+1}` is strictly positive iff `neumannThreshold p (m + 1) < -bN`. -/
theorem neumannMinimizer_last_pos_iff (p : StefanParams) (m : ℕ) {bN : ℝ} (hbN : bN < 0) :
    0 < neumannMinimizer p (m + 1) bN ⟨m, Nat.lt_succ_self m⟩ ↔
      neumannThreshold p (m + 1) < -bN := by
  have hnn : 0 ≤ neumannMinimizer p (m + 1) bN ⟨m, Nat.lt_succ_self m⟩ :=
    (neumannMinimizer_mem_nonnegStefanCone p (m + 1) bN).2 _
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, neumannMinimizer_last_eq_zero_iff p m hbN, not_le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hnn, h⟩⟩

/-- In Case B (`-bN ≤ neumannThreshold p (m + 1)`), the first `m` coordinates of
`neumannMinimizer p (m + 1) bN` coincide with `dirichletMinimizer p m (p.u (m + 1))`
(`EPanov1.tex` `\eqref{mc1}`). -/
theorem neumannMinimizer_prefix_eq_dirichletMinimizer (p : StefanParams) (m : ℕ) {bN : ℝ}
    (hbN : bN < 0) (hle : -bN ≤ neumannThreshold p (m + 1)) :
    (fun i : Fin m ↦ neumannMinimizer p (m + 1) bN ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      dirichletMinimizer p m (p.u (m + 1)) := by
  have hlast : neumannMinimizer p (m + 1) bN ⟨m, Nat.lt_succ_self m⟩ = 0 :=
    (neumannMinimizer_last_eq_zero_iff p m hbN).mpr hle
  let ξ₀ := neumannMinimizer p (m + 1) bN
  have hξ₀ : ξ₀ ∈ nonnegStefanCone (m + 1) := neumannMinimizer_mem_nonnegStefanCone p (m + 1) bN
  have hmin₀ : IsMinOn (neumannPotential p (m + 1) bN) (nonnegStefanCone (m + 1)) ξ₀ :=
    neumannMinimizer_isMinOn p (m + 1) bN
  obtain ⟨hinner, _⟩ := neumannJumpEqs_of_isMinOn_last_zero p m bN hξ₀ hlast hmin₀
  let ξ' : Fin m → ℝ := fun r ↦ ξ₀ ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
  have hξ'_cone : ξ' ∈ stefanCone m := by
    refine ⟨fun i j hij ↦ hξ₀.1 hij, fun i ↦ ?_⟩
    have hlt : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) < ⟨m, Nat.lt_succ_self m⟩ :=
      Fin.mk_lt_mk.mpr i.isLt
    have hgt := hξ₀.1 hlt
    linarith
  symm
  refine dirichletMinimizer_eq_of_jumpEqs_zero p m (p.u_lt_succ m) hξ'_cone fun i ↦ ?_
  rw [← neumannJumpEqs_last_zero_castSucc p m bN hlast i]
  exact hinner i

/-- In Case A (`neumannThreshold p (m + 1) < -bN`), the global minimizer
`neumannMinimizer p (m + 1) bN` lies in the open cone `stefanCone (m + 1)`. -/
theorem neumannMinimizer_mem_stefanCone_of_threshold_lt (p : StefanParams) (m : ℕ) {bN : ℝ}
    (hbN : bN < 0) (hlt : neumannThreshold p (m + 1) < -bN) :
    neumannMinimizer p (m + 1) bN ∈ stefanCone (m + 1) := by
  have hcone := neumannMinimizer_mem_nonnegStefanCone p (m + 1) bN
  have hpos := (neumannMinimizer_last_pos_iff p m hbN).mpr hlt
  refine ⟨hcone.1, fun j ↦ ?_⟩
  have hle : neumannMinimizer p (m + 1) bN ⟨m, Nat.lt_succ_self m⟩ ≤
      neumannMinimizer p (m + 1) bN j :=
    hcone.1.antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ j.isLt))
  linarith

/-- In Case A (`neumannThreshold p (m + 1) < -bN`), `neumannMinimizer p (m + 1) bN` solves the
algebraic Neumann Stefan jump system `\eqref{sysi}`–`\eqref{sysn}`. -/
theorem neumannMinimizer_jumpEqs_zero_of_threshold_lt (p : StefanParams) (m : ℕ) {bN : ℝ}
    (hbN : bN < 0) (hlt : neumannThreshold p (m + 1) < -bN) (j : Fin (m + 1)) :
    neumannJumpEqs p (m + 1) bN (neumannMinimizer p (m + 1) bN) j = 0 :=
  neumannJumpEqs_eq_zero_of_isMinOn p (m + 1) bN
    (neumannMinimizer_mem_stefanCone_of_threshold_lt p m hbN hlt)
    (neumannMinimizer_isMinOn p (m + 1) bN) j

end Papers.arxiv_2608_10732

end
