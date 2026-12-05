module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_2608_02861.CombinatoricsGenus
public import Papers.arxiv_2608_02861.PathConvolution

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Non-Commutative Spectral Curve and Noncrossing Pair-Partition Solution

This module formalizes the planar non-commutative spectral equation, Picard graded recursion,
planar path development equation, and noncrossing pair-partition solution from Section 4
(`\label{sec:spectral}`: `\label{sec:nc-spectral}`, `\label{sec:CT}`, `\label{subsec:pp}`) of
Aniceto, Cass, and Crew, "Topological Recursion and Quantum Path Signatures" (`arXiv:2608.02861v1`)
under standard Lean axioms:

- Spectral insertion operator `ncPhi` ($\Phi(\Omega) = \sum_\mu \hat{x}_\mu \Omega \hat{x}_\mu$),
  its exponential-growth lift `ncPhiExp`, and the algebraic product--convolution bridge
  (`bareLaplace_mul_ncPhi`, `ev_bareLaplace_mul_ncPhi`).
- Non-commutative spectral equation $W = 1 - W \cdot \Phi(W)$ (`\label{thm:nc-spectral}`,
  `existsUnique_ncSpectral`), explicit recursive solution `ncSpectralSeries`, and Picard graded
  component formulas (`\label{ex:picard}`).
- Colour-matched noncrossing pair-partition moments `nc2Coeff`, planar Schwinger--Dyson recursion
  `nc2Coeff_sd` (`\label{eq:SD}`), and proof that `nc2Series` solves $W = 1 - W \cdot \Phi(W)$
  (`\label{thm:nc2}`, `nc2Series_solves_ncSpectral`), yields the planar path development equation
  `evSeries_nc2Series_solves_planar_eq` (`\label{thm:CT}`), expands into $2n$-simplex integrals
  `hasSum_evSeries_nc2Series_simplex` (`\label{thm:complete}`, `\label{eq:W-explicit}`), and
  contracts colour-matched products (`sum_colourMatched_prod_general`, `sum_colourMatched_prod`).

## Main declarations

- `Papers.«arxiv-2608.02861».ncPhi`, `Papers.«arxiv-2608.02861».ncPhiExp`,
  `Papers.«arxiv-2608.02861».bareLaplace_mul_ncPhi`,
  `Papers.«arxiv-2608.02861».ev_bareLaplace_mul_ncPhi`
- `Papers.«arxiv-2608.02861».ncSpectralCoeff`, `Papers.«arxiv-2608.02861».ncSpectralSeries`,
  `Papers.«arxiv-2608.02861».existsUnique_ncSpectral`,
  `Papers.«arxiv-2608.02861».homogPart_ncSpectral_of_two_le`,
  `Papers.«arxiv-2608.02861».homogPart_ncSpectral_of_odd`,
  `Papers.«arxiv-2608.02861».homogPart_two_ncSpectral`,
  `Papers.«arxiv-2608.02861».homogPart_four_ncSpectral`
- `Papers.«arxiv-2608.02861».colourMatchedNC2`, `Papers.«arxiv-2608.02861».nc2Coeff`,
  `Papers.«arxiv-2608.02861».nc2Series`, `Papers.«arxiv-2608.02861».nc2SeriesExp`,
  `Papers.«arxiv-2608.02861».nc2Coeff_sd`, `Papers.«arxiv-2608.02861».nc2Series_solves_ncSpectral`,
  `Papers.«arxiv-2608.02861».evSeries_nc2Series_solves_planar_eq`,
  `Papers.«arxiv-2608.02861».sum_colourMatched_prod_general`,
  `Papers.«arxiv-2608.02861».sum_colourMatched_prod`,
  `Papers.«arxiv-2608.02861».hasSum_evSeries_nc2Series_simplex`
-/

public section

open Equiv Equiv.Perm Filter Finset MeasureTheory TauCeti
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2608_02861

section SpectralInsertionOperator

variable {d : ℕ}

/-- Spectral insertion operator $\Phi(\Omega) = \sum_{\mu=0}^{d-1} \hat{x}_\mu \Omega \hat{x}_\mu$
on formal non-commutative power series `NCSeries d`. -/
noncomputable def ncPhi (Ω : NCSeries d) : NCSeries d := ∑ μ : Fin d, ncVar μ * Ω * ncVar μ

/-- Unfolded sum formula for `ncPhi`. -/
theorem ncPhi_def (Ω : NCSeries d) : ncPhi Ω = ∑ μ : Fin d, ncVar μ * Ω * ncVar μ := by
  unfold ncPhi; rfl

private lemma ncVar_mul_wordCoeff (μ : Fin d) (Ω : NCSeries d) (u : List (Fin d)) :
    wordCoeff (ncVar μ * Ω) u =
      match u with | [] => 0 | ν :: mid => if ν = μ then wordCoeff Ω mid else 0 := by
  cases u with
  | nil => simp [mul_wordCoeff]
  | cons ν mid =>
    rw [mul_wordCoeff, List.wordConv_cons]
    have hfn : (fun v : List (Fin d) ↦ wordCoeff (ncVar μ) (ν :: v)) =
        fun v ↦ if v = [] then (if ν = μ then (1 : ℂ) else 0) else 0 := by
      ext v; by_cases hv : v = [] <;> by_cases hν : ν = μ <;> simp [hv, hν]
    rw [ncVar_wordCoeff, ite_eq_right (List.cons_ne_nil _ _).symm, zero_mul, zero_add, hfn,
      wordConv_ite_nil_left]
    dsimp only; split_ifs <;> simp

private lemma mul_ncVar_wordCoeff_general (Ω : NCSeries d) (μ : Fin d) (w : List (Fin d)) :
    wordCoeff (Ω * ncVar μ) w =
      match w.reverse with
      | [] => 0
      | ν :: u => if ν = μ then wordCoeff Ω u.reverse else 0 := by
  induction w using List.reverseRecOn with
  | nil => simp [mul_wordCoeff]
  | append_singleton K ν _ =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
    by_cases hν : ν = μ
    · subst hν; simp
    · rw [ite_eq_right hν]; by_contra hnz
      obtain ⟨K', hK'⟩ := eq_append_of_mul_ncVar_ne_zero hnz
      have hlast := congrArg List.getLast? hK'
      simp only [List.getLast?_concat, Option.some.injEq] at hlast
      exact hν hlast

/-- Word-coefficient formula for `ncPhi`: `wordCoeff (ncPhi Ω) w` equals
`wordCoeff Ω w.tail.dropLast` when `w` has length at least `2` and matching first and last
letters, and `0` otherwise. -/
@[simp]
theorem ncPhi_wordCoeff (Ω : NCSeries d) (w : List (Fin d)) :
    wordCoeff (ncPhi Ω) w =
      if 2 ≤ w.length ∧ w.head? = w.getLast? then wordCoeff Ω w.tail.dropLast else 0 := by
  rw [ncPhi_def, finset_sum_wordCoeff]
  cases w with
  | nil => simp [mul_wordCoeff]
  | cons a tail =>
    induction tail using List.reverseRecOn with
    | nil =>
      simp only [List.length_singleton, Nat.not_ofNat_le_one, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun μ _ ↦ by
        rw [mul_ncVar_wordCoeff_general]; simp [ncVar_mul_wordCoeff]
    | append_singleton mid b _ =>
      have hlen : 2 ≤ (a :: (mid ++ [b])).length := by simp
      have hlast : (a :: (mid ++ [b])).getLast? = some b := by
        change ((a :: mid) ++ [b]).getLast? = some b; exact List.getLast?_concat
      have hterm : ∀ μ : Fin d, wordCoeff (ncVar μ * Ω * ncVar μ) (a :: (mid ++ [b])) =
          if μ = b then (if a = μ then wordCoeff Ω mid else 0) else 0 := fun μ ↦ by
        change wordCoeff (ncVar μ * Ω * ncVar μ) ((a :: mid) ++ [b]) = _
        rw [mul_ncVar_wordCoeff_general]; simp [ncVar_mul_wordCoeff, eq_comm (a := b)]
      simp only [List.head?_cons, hlast, List.tail_cons, List.dropLast_concat, hlen, true_and,
        Option.some.injEq, hterm, Finset.sum_ite_eq' Finset.univ b, Finset.mem_univ, ↓reduceIte]

theorem ncPhi_wordCoeff_of_length_lt_two (Ω : NCSeries d) {w : List (Fin d)}
    (hw : w.length < 2) : wordCoeff (ncPhi Ω) w = 0 := by
  rw [ncPhi_wordCoeff, ite_eq_right (fun h ↦ (not_le_of_gt hw h.1).elim)]

theorem ncPhi_wordCoeff_surround (Ω : NCSeries d) (μ ν : Fin d) (mid : List (Fin d)) :
    wordCoeff (ncPhi Ω) ([μ] ++ mid ++ [ν]) = if μ = ν then wordCoeff Ω mid else 0 := by
  change wordCoeff (ncPhi Ω) (μ :: (mid ++ [ν])) = _
  have hlast : (μ :: (mid ++ [ν])).getLast? = some ν := by
    change ((μ :: mid) ++ [ν]).getLast? = some ν; exact List.getLast?_concat
  rw [ncPhi_wordCoeff]; simp [hlast]

@[simp] theorem ncPhi_zero : ncPhi (0 : NCSeries d) = 0 := by ext w; simp
theorem ncPhi_add (A B : NCSeries d) : ncPhi (A + B) = ncPhi A + ncPhi B := by
  ext w; simp only [ncPhi_wordCoeff, add_wordCoeff]; split_ifs <;> simp
theorem ncPhi_smul (c : ℂ) (A : NCSeries d) : ncPhi (c • A) = c • ncPhi A := by
  ext w; simp only [ncPhi_wordCoeff, smul_wordCoeff]; split_ifs <;> simp

/-- Closure of `HasExpGrowth` under the spectral insertion operator `ncPhi`. -/
theorem HasExpGrowth.ncPhi {Ω : NCSeries d} (hΩ : HasExpGrowth Ω) : HasExpGrowth (ncPhi Ω) := by
  rw [ncPhi_def]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simpa using hasExpGrowth_zero
  | @insert μ s hμ ih =>
    rw [Finset.sum_insert hμ]
    exact hasExpGrowth_add
      (hasExpGrowth_mul (hasExpGrowth_mul (hasExpGrowth_ncVar μ) hΩ) (hasExpGrowth_ncVar μ)) ih

/-- Spectral insertion operator $\Phi$ lifted as a $\mathbb{C}$-linear endomorphism of
`NCSeriesExp d`. -/
noncomputable def ncPhiExp {d : ℕ} : NCSeriesExp d →ₗ[ℂ] NCSeriesExp d where
  toFun Ω := ⟨ncPhi Ω.1, Ω.2.ncPhi⟩
  map_add' A B := Subtype.ext (ncPhi_add A.1 B.1)
  map_smul' c A := Subtype.ext (ncPhi_smul c A.1)

/-- Coercion of `ncPhiExp Ω` to `NCSeries d` is `ncPhi Ω.1`. -/
@[simp] theorem ncPhiExp_coe (Ω : NCSeriesExp d) : (ncPhiExp Ω : NCSeries d) = ncPhi Ω.1 := by
  unfold ncPhiExp; rfl

private lemma coe_finset_sum_ncSeriesExp {ι : Type*} (s : Finset ι) (f : ι → NCSeriesExp d) :
    ((∑ i ∈ s, f i : NCSeriesExp d) : NCSeries d) = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, NCSeriesExp.coe_add, ih]

/-- Factorisation $A \cdot \Phi(B) = \sum_\mu (A\,\hat{x}_\mu)(B\,\hat{x}_\mu)$ in `NCSeries d`. -/
theorem mul_ncPhi (A B : NCSeries d) :
    A * ncPhi B = ∑ μ : Fin d, (A * ncVar μ) * (B * ncVar μ) := by
  rw [ncPhi_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]

/-- Algebraic bridge $\mathcal{L}_B(f) \cdot \Phi(\mathcal{L}_B(g)) =
\sum_{\mu=0}^{d-1} \mathcal{L}_\mu(f)\,\mathcal{L}_\mu(g)$. -/
theorem bareLaplace_mul_ncPhi (f g : SigFunctional d) :
    bareLaplace f * ncPhiExp (bareLaplace g) = ∑ μ : Fin d, dirLaplace μ f * dirLaplace μ g := by
  apply NCSeriesExp.ext
  rw [NCSeriesExp.coe_mul, ncPhiExp_coe, coe_finset_sum_ncSeriesExp, mul_ncPhi]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [NCSeriesExp.coe_mul, dirLaplace_def, dirLaplace_def, NCSeriesExp.coe_mul,
      NCSeriesExp.coe_mul, ncVarExp_coe]

/-- Evaluating $\mathcal{L}_B(f) \cdot \Phi(\mathcal{L}_B(g))$ against a smooth path recovers
the path convolution $f \star_\gamma g$. -/
theorem ev_bareLaplace_mul_ncPhi (f g : SigFunctional d) (γ : SmoothPath d)
    {s t : ℝ} (hst : s ≤ t) :
    evEquiv (bareLaplace f * ncPhiExp (bareLaplace g)) γ s t = pathConv f g γ s t := by
  rw [bareLaplace_mul_ncPhi, evEquiv_apply, ev_sum_dirLaplace_mul f g γ hst]

end SpectralInsertionOperator

section NCSpectralEquation

variable {d : ℕ}

private lemma mul_ncPhi_wordCoeff_of_length_lt_two (A B : NCSeries d) {w : List (Fin d)}
    (hw : w.length < 2) : wordCoeff (A * ncPhi B) w = 0 := by
  rw [mul_wordCoeff, List.wordConv_def, List.sum_map_wordSplits]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [ncPhi_wordCoeff_of_length_lt_two B (by rw [List.length_drop]; omega), mul_zero]

/-- Any solution of $W = 1 - W \cdot \Phi(W)$ automatically has constant term $W_\emptyset = 1$. -/
theorem ncSpectral_wordCoeff_nil {W : NCSeries d} (hW : W = 1 - W * ncPhi W) :
    wordCoeff W [] = 1 := by
  simpa [mul_ncPhi_wordCoeff_of_length_lt_two W W (by simp : ([] : List (Fin d)).length < 2)]
    using congrArg (fun Ω : NCSeries d ↦ wordCoeff Ω []) hW

/-- Any solution of $W = 1 - W \cdot \Phi(W)$ has vanishing degree-$1$ coefficients. -/
theorem ncSpectral_wordCoeff_singleton {W : NCSeries d} (hW : W = 1 - W * ncPhi W) (μ : Fin d) :
    wordCoeff W [μ] = 0 := by
  simpa [mul_ncPhi_wordCoeff_of_length_lt_two W W (by simp : ([μ] : List (Fin d)).length < 2)]
    using congrArg (fun Ω : NCSeries d ↦ wordCoeff Ω [μ]) hW

/-- Recursive word coefficients of the formal solution to $W = 1 - W \cdot \Phi(W)$. -/
noncomputable def ncSpectralCoeff (d : ℕ) : List (Fin d) → ℂ
  | [] => 1
  | a :: u =>
    -∑ i : Fin (a :: u).length,
      if h : 2 ≤ ((a :: u).drop i.1).length ∧
          ((a :: u).drop i.1).head? = ((a :: u).drop i.1).getLast? then
        have _h1 : ((a :: u).take i.1).length < (a :: u).length := by
          have h0 := h.1; rw [List.length_drop] at h0; rw [List.length_take]; omega
        have _h2 : ((a :: u).drop i.1).tail.dropLast.length < (a :: u).length := by
          have h0 := h.1
          simp only [List.length_dropLast, List.length_tail, List.length_drop] at h0 ⊢; omega
        ncSpectralCoeff d ((a :: u).take i.1) *
          ncSpectralCoeff d ((a :: u).drop i.1).tail.dropLast
      else 0
termination_by w => w.length

/-- Formal moment-generating series solving $W = 1 - W \cdot \Phi(W)$. -/
noncomputable def ncSpectralSeries (d : ℕ) : NCSeries d := ofWordCoeff (ncSpectralCoeff d)

/-- Unfolded `ofWordCoeff` definition of `ncSpectralSeries`. -/
theorem ncSpectralSeries_def (d : ℕ) :
    ncSpectralSeries d = ofWordCoeff (ncSpectralCoeff d) := by unfold ncSpectralSeries; rfl

@[simp]
theorem ncSpectralSeries_wordCoeff (w : List (Fin d)) :
    wordCoeff (ncSpectralSeries d) w = ncSpectralCoeff d w := by
  rw [ncSpectralSeries_def, wordCoeff_ofWordCoeff]

/-- `ncSpectralSeries d` solves the non-commutative spectral equation $W = 1 - W \cdot \Phi(W)$. -/
theorem ncSpectralSeries_solves (d : ℕ) :
    ncSpectralSeries d = 1 - ncSpectralSeries d * ncPhi (ncSpectralSeries d) := by
  ext w; cases w with
  | nil =>
    rw [ncSpectralSeries_wordCoeff, ncSpectralCoeff.eq_def, sub_wordCoeff, one_wordCoeff,
      mul_ncPhi_wordCoeff_of_length_lt_two _ _ (by simp : ([] : List (Fin d)).length < 2)]
    simp
  | cons a u =>
    rw [ncSpectralSeries_wordCoeff, ncSpectralCoeff.eq_def]; dsimp only
    rw [sub_wordCoeff, one_wordCoeff, ite_eq_right (List.cons_ne_nil a u), zero_sub,
      mul_wordCoeff, List.wordConv_def, List.sum_map_wordSplits, Fin.sum_univ_castSucc]
    have hlast : wordCoeff (ncSpectralSeries d) ((a :: u).take (Fin.last (a :: u).length).1) *
        wordCoeff (ncPhi (ncSpectralSeries d)) ((a :: u).drop (Fin.last (a :: u).length).1) =
        0 := by simp
    rw [hlast, add_zero]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castSucc, ncPhi_wordCoeff]; split_ifs <;> simp

/-- Uniqueness for $W = 1 - W \cdot \Phi(W)$ in `NCSeries d` by strong induction on word length. -/
theorem ncSpectral_unique {W₁ W₂ : NCSeries d} (h₁ : W₁ = 1 - W₁ * ncPhi W₁)
    (h₂ : W₂ = 1 - W₂ * ncPhi W₂) : W₁ = W₂ := by
  suffices h : ∀ (n : ℕ) (w : List (Fin d)), w.length = n → wordCoeff W₁ w = wordCoeff W₂ w by
    ext w; exact h w.length w rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw
    rw [congrArg (fun Ω ↦ wordCoeff Ω w) h₁, congrArg (fun Ω ↦ wordCoeff Ω w) h₂,
      sub_wordCoeff, sub_wordCoeff]; congr 1
    rw [mul_wordCoeff, mul_wordCoeff, List.wordConv_def, List.wordConv_def,
      List.sum_map_wordSplits, List.sum_map_wordSplits]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ncPhi_wordCoeff, ncPhi_wordCoeff]; split_ifs with hrem
    · have hdrop := hrem.1; rw [List.length_drop] at hdrop
      rw [ih _ (by rw [List.length_take]; omega) _ rfl,
        ih _ (by simp only [List.length_dropLast, List.length_tail, List.length_drop]; omega) _ rfl]
    · simp

/-- **Non-commutative spectral equation (`\label{thm:nc-spectral}`)**: there exists a unique
formal power series $W \in \mathbb{C}\langle\langle\hat{x}_1,\dots,\hat{x}_d\rangle\rangle$
satisfying $W = 1 - W \cdot \Phi(W)$. -/
theorem existsUnique_ncSpectral (d : ℕ) : ∃! W : NCSeries d, W = 1 - W * ncPhi W :=
  ⟨ncSpectralSeries d, ncSpectralSeries_solves d, fun _ hW ↦
    ncSpectral_unique hW (ncSpectralSeries_solves d)⟩

private lemma homogPart_mul (m : ℕ) (A B : NCSeries d) :
    homogPart m (A * B) = ∑ pq ∈ Finset.antidiagonal m, homogPart pq.1 A * homogPart pq.2 B := by
  ext w; rw [homogPart_wordCoeff, finset_sum_wordCoeff, mul_wordCoeff, List.wordConv_def,
    List.sum_map_wordSplits]
  simp_rw [mul_wordCoeff, List.wordConv_def, List.sum_map_wordSplits]
  by_cases hw : w.length = m
  · subst hw; rw [ite_eq_left rfl, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_le : i.1 ≤ w.length := Nat.lt_succ_iff.mp i.2
    rw [Finset.sum_eq_single (i.1, w.length - i.1)]
    · simp [List.length_take_of_le hi_le, List.length_drop]
    · intro pq hpq hne; rw [Finset.mem_antidiagonal] at hpq
      simp [List.length_take_of_le hi_le,
        show i.1 ≠ pq.1 from fun h1 ↦ hne (Prod.ext h1.symm (by omega))]
    · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hi_le))).elim
  · rw [ite_eq_right hw]; symm
    refine Finset.sum_eq_zero fun pq hpq ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq; simp only [homogPart_wordCoeff]
    have hsum : (w.take i.1).length + (w.drop i.1).length = w.length := by
      rw [← List.length_append, List.take_append_drop]
    by_cases h1 : (w.take i.1).length = pq.1
    · rw [ite_eq_right (by omega : (w.drop i.1).length ≠ pq.2), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private lemma homogPart_ncPhi_of_lt_two (B : NCSeries d) {k : ℕ} (hk : k < 2) :
    homogPart k (ncPhi B) = 0 := by
  ext w; rw [homogPart_wordCoeff, zero_wordCoeff]; split_ifs with hw
  · exact ncPhi_wordCoeff_of_length_lt_two B (by omega)
  · rfl

private lemma homogPart_ncPhi_add_two (q : ℕ) (B : NCSeries d) :
    homogPart (q + 2) (ncPhi B) = ncPhi (homogPart q B) := by
  ext w; simp only [homogPart_wordCoeff, ncPhi_wordCoeff]
  by_cases h2 : 2 ≤ w.length
  · have hmid : w.tail.dropLast.length = w.length - 2 := by
      simp only [List.length_dropLast, List.length_tail]; omega
    by_cases hhl : w.head? = w.getLast?
    · simp only [h2, hhl, and_self, ↓reduceIte, hmid]
      by_cases hlen : w.length = q + 2
      · simp [hlen]
      · rw [ite_eq_right hlen, ite_eq_right (by omega : w.length - 2 ≠ q)]
    · simp [hhl]
  · simp [h2, show w.length ≠ q + 2 by omega]

/-- Degree-$0$ Picard component: $W_{(0)} = 1$ for any solution of $W = 1 - W \cdot \Phi(W)$. -/
theorem homogPart_zero_ncSpectral {W : NCSeries d} (hW : W = 1 - W * ncPhi W) :
    homogPart 0 W = 1 := by
  ext w; rw [homogPart_wordCoeff, one_wordCoeff]
  by_cases hw : w = []
  · subst hw; simp [ncSpectral_wordCoeff_nil hW]
  · simp [hw, (List.length_pos_iff.mpr hw).ne']

/-- Picard graded recursion (`\label{ex:picard}`): for $n \ge 2$,
$W_{(n)} = -\sum_{p+q = n-2} \sum_\mu W_{(p)}\,\hat{x}_\mu\,W_{(q)}\,\hat{x}_\mu$. -/
theorem homogPart_ncSpectral_of_two_le {W : NCSeries d} (hW : W = 1 - W * ncPhi W)
    {n : ℕ} (hn : 2 ≤ n) :
    homogPart n W =
      -∑ pq ∈ Finset.antidiagonal (n - 2),
        ∑ μ : Fin d, homogPart pq.1 W * ncVar μ * homogPart pq.2 W * ncVar μ := by
  have hsub : homogPart n W = -homogPart n (W * ncPhi W) := by
    conv_lhs => rw [hW]
    ext w; simp only [homogPart_wordCoeff, sub_wordCoeff, neg_wordCoeff, one_wordCoeff]
    by_cases hw : w.length = n
    · by_cases hnil : w = []
      · subst hnil; simp at hw; omega
      · simp [hw, hnil]
    · simp [hw]
  rw [hsub, homogPart_mul]; congr 1
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun p q ↦ homogPart p W * homogPart q (ncPhi W)) n,
    show n.succ = (n - 2).succ + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    homogPart_ncPhi_of_lt_two W (by omega), homogPart_ncPhi_of_lt_two W (by omega),
    mul_zero, mul_zero, add_zero, add_zero, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q ↦ ∑ μ : Fin d, homogPart p W * ncVar μ * homogPart q W * ncVar μ) (n - 2)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_range] at hp
  rw [show n - p = (n - 2 - p) + 2 by omega, homogPart_ncPhi_add_two, mul_ncPhi]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]

/-- Odd-degree vanishing (`\label{ex:picard}`): $W_{(n)} = 0$ whenever $n$ is odd. -/
theorem homogPart_ncSpectral_of_odd {W : NCSeries d} (hW : W = 1 - W * ncPhi W) :
    ∀ {n : ℕ}, Odd n → homogPart n W = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hodd; rcases lt_or_ge n 2 with hlt | hge
    · obtain rfl : n = 1 := by obtain ⟨k, hk⟩ := hodd; omega
      ext w; rw [homogPart_wordCoeff, zero_wordCoeff]; split_ifs with hw
      · obtain ⟨μ, rfl⟩ := List.length_eq_one_iff.mp hw; exact ncSpectral_wordCoeff_singleton hW μ
      · rfl
    · rw [homogPart_ncSpectral_of_two_le hW hge, neg_eq_zero]
      refine Finset.sum_eq_zero fun pq hpq ↦ Finset.sum_eq_zero fun μ _ ↦ ?_
      rw [Finset.mem_antidiagonal] at hpq
      rcases Nat.even_or_odd pq.1 with ⟨k₂, hk₂⟩ | hodd1
      · obtain ⟨k, hk⟩ := hodd
        rw [ih pq.2 (by omega) ⟨k - 1 - k₂, by omega⟩, mul_zero, zero_mul]
      · rw [ih pq.1 (by omega) hodd1, zero_mul, zero_mul, zero_mul]

/-- Degree-$2$ Picard component (`\label{ex:picard}`): $W_{(2)} = -\sum_\mu \hat{x}_\mu^2$. -/
theorem homogPart_two_ncSpectral {W : NCSeries d} (hW : W = 1 - W * ncPhi W) :
    homogPart 2 W = -∑ μ : Fin d, ncVar μ ^ 2 := by
  rw [homogPart_ncSpectral_of_two_le hW (by norm_num), show 2 - 2 = 0 from rfl,
    Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q ↦ ∑ μ : Fin d, homogPart p W * ncVar μ * homogPart q W * ncVar μ) 0]
  simp [homogPart_zero_ncSpectral hW, sq]

/-- Degree-$4$ Picard component (`\label{ex:picard}`):
$W_{(4)} = \sum_{\mu, \nu} (\hat{x}_\mu \hat{x}_\nu^2 \hat{x}_\mu +
\hat{x}_\nu^2 \hat{x}_\mu^2)$. -/
theorem homogPart_four_ncSpectral {W : NCSeries d} (hW : W = 1 - W * ncPhi W) :
    homogPart 4 W =
      ∑ μ : Fin d, ∑ ν : Fin d,
        (ncVar μ * (ncVar ν ^ 2) * ncVar μ + (ncVar ν ^ 2) * (ncVar μ ^ 2)) := by
  have h0 := homogPart_zero_ncSpectral hW
  have h1 : homogPart 1 W = 0 := homogPart_ncSpectral_of_odd hW odd_one
  have h2 := homogPart_two_ncSpectral hW
  rw [homogPart_ncSpectral_of_two_le hW (by norm_num), show 4 - 2 = 2 from rfl,
    Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q ↦ ∑ μ : Fin d, homogPart p W * ncVar μ * homogPart q W * ncVar μ) 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    show 2 - 1 = 1 from rfl, Nat.sub_self, h0, h1, h2, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_neg_distrib, neg_add, neg_neg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ by simp only [sq, mul_assoc]

end NCSpectralEquation

section NoncrossingPairPartitionSolution

variable {d : ℕ}

/-- Colour-matched noncrossing pair partitions of a word `I : List (Fin d)`. -/
def colourMatchedNC2 (I : List (Fin d)) : Finset (PerfectMatching (Fin I.length)) :=
  Finset.univ.filter fun π ↦
    π.val.IsNoncrossingMatching ∧ ∀ k : Fin I.length, I.get (π.val k) = I.get k

/-- Unfolded filter definition of `colourMatchedNC2`. -/
theorem colourMatchedNC2_def (I : List (Fin d)) :
    colourMatchedNC2 I = Finset.univ.filter fun π : PerfectMatching (Fin I.length) ↦
      π.val.IsNoncrossingMatching ∧ ∀ k : Fin I.length, I.get (π.val k) = I.get k := by
  unfold colourMatchedNC2; rfl

@[simp]
theorem mem_colourMatchedNC2 {I : List (Fin d)} {π : PerfectMatching (Fin I.length)} :
    π ∈ colourMatchedNC2 I ↔
      π.val.IsNoncrossingMatching ∧ ∀ k : Fin I.length, I.get (π.val k) = I.get k := by
  simp [colourMatchedNC2]

/-- Combinatorial planar GUE moment $M_I$ (`\label{eq:W-nc-sol}`). -/
noncomputable def nc2Coeff (d : ℕ) (I : List (Fin d)) : ℂ :=
  (-1 : ℂ) ^ (I.length / 2) * ((colourMatchedNC2 I).card : ℂ)

/-- Unfolded formula for `nc2Coeff`. -/
theorem nc2Coeff_def (d : ℕ) (I : List (Fin d)) :
    nc2Coeff d I = (-1 : ℂ) ^ (I.length / 2) * ((colourMatchedNC2 I).card : ℂ) := by
  unfold nc2Coeff; rfl

/-- Combinatorial formal moment-generating series $W_{\mathrm{NC}_2}$ (`\label{eq:W-nc-sol}`). -/
noncomputable def nc2Series (d : ℕ) : NCSeries d := ofWordCoeff (nc2Coeff d)

/-- Unfolded `ofWordCoeff` definition of `nc2Series`. -/
theorem nc2Series_def (d : ℕ) : nc2Series d = ofWordCoeff (nc2Coeff d) := by
  unfold nc2Series; rfl

@[simp]
theorem nc2Series_wordCoeff (I : List (Fin d)) : wordCoeff (nc2Series d) I = nc2Coeff d I := by
  rw [nc2Series_def, wordCoeff_ofWordCoeff]

@[simp]
theorem nc2Coeff_nil (d : ℕ) : nc2Coeff d [] = 1 := by
  let π₀ : PerfectMatching (Fin ([] : List (Fin d)).length) :=
    PerfectMatching.mk 1 (fun x ↦ Fin.elim0 x) (fun x ↦ Fin.elim0 x)
  have heq : colourMatchedNC2 ([] : List (Fin d)) = {π₀} := by
    ext π; obtain rfl : π = π₀ := Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x)
    rw [mem_colourMatchedNC2, Finset.mem_singleton]
    simp [π₀, Equiv.Perm.isNoncrossingMatching_one]
  simp [nc2Coeff_def, heq]

/-- Odd planar GUE moments vanish (`\label{thm:nc2}`). -/
theorem nc2Coeff_of_odd {I : List (Fin d)} (h : Odd I.length) : nc2Coeff d I = 0 := by
  have : IsEmpty (PerfectMatching (Fin I.length)) :=
    isEmpty_perfectMatching_of_not_even (by rw [Fintype.card_fin]; exact Nat.not_even_iff_odd.mpr h)
  rw [nc2Coeff_def, Finset.eq_empty_of_isEmpty (colourMatchedNC2 I)]; simp

/-- Representation of `nc2Coeff d I` on `Fin (2 * n)` when `I.length = 2 * n`. -/
theorem nc2Coeff_eq_of_length_two_mul {n : ℕ} {I : List (Fin d)} (hI : I.length = 2 * n) :
    nc2Coeff d I = (-1 : ℂ) ^ n *
      ((Finset.univ.filter fun π : PerfectMatching (Fin (2 * n)) ↦
        π.val.IsNoncrossingMatching ∧
          ∀ k : Fin (2 * n),
            I.get (finCongr hI.symm (π.val k)) = I.get (finCongr hI.symm k)).card : ℂ) := by
  rw [nc2Coeff_def, show I.length / 2 = n by omega]; congr 2
  refine Finset.card_nbij (PerfectMatching.congr (finCongr hI))
    (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ (PerfectMatching.congr (finCongr hI)).injective h)
    (fun π' hπ' ↦ ?_)
  · simp only [Finset.mem_coe, mem_colourMatchedNC2, Finset.mem_filter, Finset.mem_univ,
      true_and] at hπ ⊢
    refine ⟨hπ.1.of_semiconj (e := finCongr hI.symm) (fun _ _ hab ↦ hab) fun k ↦ by
      rw [PerfectMatching.congr_val_apply]; simp, fun k ↦ by
      simpa [PerfectMatching.congr_val_apply] using hπ.2 (finCongr hI.symm k)⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
    refine ⟨PerfectMatching.congr (finCongr hI.symm) π', ?_,
      Subtype.ext (Equiv.ext fun k ↦ by simp)⟩
    simp only [Finset.mem_coe, mem_colourMatchedNC2]
    refine ⟨hπ'.1.of_semiconj (e := finCongr hI) (fun _ _ hab ↦ hab) fun k ↦ by
      rw [PerfectMatching.congr_val_apply]; simp, fun k ↦ by
      simpa [PerfectMatching.congr_val_apply] using hπ'.2 (finCongr hI k)⟩

/-- The number of noncrossing perfect matchings on `Fin (2 * n)` equals the $n$-th Catalan
number. -/
theorem card_isNoncrossingMatching_fin_eq_catalan (n : ℕ) :
    (Finset.univ.filter fun π : PerfectMatching (Fin (2 * n)) ↦
      π.val.IsNoncrossingMatching).card = catalan n := by
  rw [← Fintype.card_subtype, ← card_pairGenus_zero_eq_catalan n]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun π ↦ (pairGenus_eq_zero_iff π).symm)

/-- Exponential growth bound `‖wordCoeff (nc2Series d) I‖ ≤ 2 ^ I.length`. -/
theorem norm_nc2Coeff_le (d : ℕ) (I : List (Fin d)) :
    ‖wordCoeff (nc2Series d) I‖ ≤ (2 : ℝ) ^ I.length := by
  rw [nc2Series_wordCoeff]
  rcases Nat.even_or_odd I.length with ⟨n, hn⟩ | hodd
  · have hI : I.length = 2 * n := by omega
    rw [nc2Coeff_eq_of_length_two_mul hI, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Complex.norm_natCast]
    exact_mod_cast (calc
      (Finset.univ.filter fun π : PerfectMatching (Fin (2 * n)) ↦
        π.val.IsNoncrossingMatching ∧
          ∀ k : Fin (2 * n),
            I.get (finCongr hI.symm (π.val k)) = I.get (finCongr hI.symm k)).card
        ≤ (Finset.univ.filter fun π : PerfectMatching (Fin (2 * n)) ↦
            π.val.IsNoncrossingMatching).card :=
          Finset.card_le_card fun _ hπ ↦ by
            simp only [Finset.mem_filter] at hπ ⊢; exact ⟨hπ.1, hπ.2.1⟩
      _ = catalan n := card_isNoncrossingMatching_fin_eq_catalan n
      _ ≤ 4 ^ n := Nat.catalan_le_four_pow n
      _ = 2 ^ I.length := by rw [hI, pow_mul]; norm_num)
  · rw [nc2Coeff_of_odd hodd, norm_zero]; positivity

/-- `nc2Series d` has exponential coefficient growth. -/
theorem hasExpGrowth_nc2Series (d : ℕ) : HasExpGrowth (nc2Series d) :=
  ⟨1, zero_lt_one, 2, zero_lt_two, fun I ↦ by simpa using norm_nc2Coeff_le d I⟩

/-- Exponential-growth formal series bundle for `nc2Series d`. -/
noncomputable def nc2SeriesExp (d : ℕ) : NCSeriesExp d := ⟨nc2Series d, hasExpGrowth_nc2Series d⟩

/-- Unfolded subtype constructor for `nc2SeriesExp`. -/
theorem nc2SeriesExp_def (d : ℕ) :
    nc2SeriesExp d = ⟨nc2Series d, hasExpGrowth_nc2Series d⟩ := by unfold nc2SeriesExp; rfl

@[simp] theorem nc2SeriesExp_coe (d : ℕ) : (nc2SeriesExp d : NCSeries d) = nc2Series d := by
  unfold nc2SeriesExp; rfl

private lemma sdCases {m₁ m₂ : ℕ} (x : Fin (m₁ + 1 + m₂ + 1)) :
    (∃ i : Fin m₁, x = ⟨i.1, by omega⟩) ∨ x = ⟨m₁, by omega⟩ ∨
      (∃ j : Fin m₂, x = ⟨m₁ + 1 + j.1, by omega⟩) ∨ x = ⟨m₁ + 1 + m₂, by omega⟩ := by
  rcases lt_trichotomy x.1 m₁ with h1 | h2 | h3
  · exact .inl ⟨⟨x.1, h1⟩, rfl⟩
  · exact .inr (.inl (Fin.ext h2))
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ x.2) with h4 | h5
    · exact .inr (.inr (.inl ⟨⟨x.1 - (m₁ + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩))
    · exact .inr (.inr (.inr (Fin.ext h5)))

private def glueSDNat {m₁ m₂ : ℕ} (π₁ : PerfectMatching (Fin m₁))
    (π₂ : PerfectMatching (Fin m₂)) (x : ℕ) : ℕ :=
  if h1 : x < m₁ then (π₁.val ⟨x, h1⟩).1
  else if h2 : x = m₁ then m₁ + 1 + m₂
  else if h3 : x < m₁ + 1 + m₂ then m₁ + 1 + (π₂.val ⟨x - (m₁ + 1), by omega⟩).1 else m₁

private lemma glueSDNat_left {m₁ m₂ : ℕ} (π₁ : PerfectMatching (Fin m₁))
    (π₂ : PerfectMatching (Fin m₂)) (i : Fin m₁) :
    glueSDNat π₁ π₂ i.1 = (π₁.val i).1 := by simp [glueSDNat, i.2]

private lemma glueSDNat_pivot {m₁ m₂ : ℕ} (π₁ : PerfectMatching (Fin m₁))
    (π₂ : PerfectMatching (Fin m₂)) : glueSDNat π₁ π₂ m₁ = m₁ + 1 + m₂ := by simp [glueSDNat]

private lemma glueSDNat_right {m₁ m₂ : ℕ} (π₁ : PerfectMatching (Fin m₁))
    (π₂ : PerfectMatching (Fin m₂)) (j : Fin m₂) :
    glueSDNat π₁ π₂ (m₁ + 1 + j.1) = m₁ + 1 + (π₂.val j).1 := by
  simp [glueSDNat, show ¬ (m₁ + 1 + j.1 < m₁) by omega, show m₁ + 1 + j.1 ≠ m₁ by omega,
    show m₁ + 1 + j.1 < m₁ + 1 + m₂ by omega]

private lemma glueSDNat_last {m₁ m₂ : ℕ} (π₁ : PerfectMatching (Fin m₁))
    (π₂ : PerfectMatching (Fin m₂)) : glueSDNat π₁ π₂ (m₁ + 1 + m₂) = m₁ := by
  simp [glueSDNat, show ¬ (m₁ + 1 + m₂ < m₁) by omega, show m₁ + 1 + m₂ ≠ m₁ by omega]

private lemma glueSDNat_lt {m₁ m₂ : ℕ} (π₁ : PerfectMatching (Fin m₁))
    (π₂ : PerfectMatching (Fin m₂)) {x : ℕ} (hx : x < m₁ + 1 + m₂ + 1) :
    glueSDNat π₁ π₂ x < m₁ + 1 + m₂ + 1 := by
  rcases sdCases ⟨x, hx⟩ with ⟨i, hi⟩ | h | ⟨j, hj⟩ | h
  · have hx' : x = i.1 := congrArg Fin.val hi; rw [hx', glueSDNat_left]; have := (π₁.val i).2; omega
  · have hx' : x = m₁ := congrArg Fin.val h; rw [hx', glueSDNat_pivot]; omega
  · have hx' : x = m₁ + 1 + j.1 := congrArg Fin.val hj
    rw [hx', glueSDNat_right]; have := (π₂.val j).2; omega
  · have hx' : x = m₁ + 1 + m₂ := congrArg Fin.val h; rw [hx', glueSDNat_last]; omega

private def glueSDMatching {m₁ m₂ : ℕ} (π₁ : PerfectMatching (Fin m₁))
    (π₂ : PerfectMatching (Fin m₂)) : PerfectMatching (Fin (m₁ + 1 + m₂ + 1)) :=
  PerfectMatching.ofInvolutive (f := fun x ↦ ⟨glueSDNat π₁ π₂ x.1, glueSDNat_lt π₁ π₂ x.2⟩)
    (fun x ↦ Fin.ext <| by
      rcases sdCases x with ⟨i, rfl⟩ | rfl | ⟨j, rfl⟩ | rfl
      · change glueSDNat π₁ π₂ (glueSDNat π₁ π₂ i.1) = i.1
        rw [glueSDNat_left, glueSDNat_left, π₁.apply_apply]
      · change glueSDNat π₁ π₂ (glueSDNat π₁ π₂ m₁) = m₁; rw [glueSDNat_pivot, glueSDNat_last]
      · change glueSDNat π₁ π₂ (glueSDNat π₁ π₂ (m₁ + 1 + j.1)) = m₁ + 1 + j.1
        rw [glueSDNat_right, glueSDNat_right, π₂.apply_apply]
      · change glueSDNat π₁ π₂ (glueSDNat π₁ π₂ (m₁ + 1 + m₂)) = m₁ + 1 + m₂
        rw [glueSDNat_last, glueSDNat_pivot])
    (fun x hx ↦ by
      have hv : glueSDNat π₁ π₂ x.1 = x.1 := congrArg Fin.val hx
      rcases sdCases x with ⟨i, rfl⟩ | rfl | ⟨j, rfl⟩ | rfl
      · rw [glueSDNat_left] at hv; exact π₁.apply_ne i (Fin.ext hv)
      · dsimp at hv; rw [glueSDNat_pivot] at hv; omega
      · dsimp at hv; rw [glueSDNat_right] at hv; exact π₂.apply_ne j (Fin.ext (by omega))
      · dsimp at hv; rw [glueSDNat_last] at hv; omega)

private lemma glueSDMatching_val {m₁ m₂ : ℕ} (π₁ : PerfectMatching (Fin m₁))
    (π₂ : PerfectMatching (Fin m₂)) (x : Fin (m₁ + 1 + m₂ + 1)) :
    ((glueSDMatching π₁ π₂).val x).1 = glueSDNat π₁ π₂ x.1 :=
  congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ x)

private lemma glueSDMatching_isNoncrossing {m₁ m₂ : ℕ} {π₁ : PerfectMatching (Fin m₁)}
    {π₂ : PerfectMatching (Fin m₂)} (hnc₁ : π₁.val.IsNoncrossingMatching)
    (hnc₂ : π₂.val.IsNoncrossingMatching) :
    (glueSDMatching π₁ π₂).val.IsNoncrossingMatching := by
  rw [Equiv.Perm.isNoncrossingMatching_iff]; intro x y hxy hyf hfx_fy
  rw [Fin.lt_def] at hxy hyf hfx_fy
  rw [glueSDMatching_val] at hyf hfx_fy; rw [glueSDMatching_val _ _ y] at hfx_fy
  rcases sdCases x with ⟨i₁, rfl⟩ | rfl | ⟨j₁, rfl⟩ | rfl
  · change i₁.1 < y.1 at hxy; change y.1 < glueSDNat π₁ π₂ i₁.1 at hyf
    change glueSDNat π₁ π₂ i₁.1 < glueSDNat π₁ π₂ y.1 at hfx_fy; rw [glueSDNat_left] at hyf hfx_fy
    let i₂ : Fin m₁ := ⟨y.1, lt_trans hyf (π₁.val i₁).2⟩
    change (π₁.val i₁).1 < glueSDNat π₁ π₂ i₂.1 at hfx_fy; rw [glueSDNat_left] at hfx_fy
    exact (Equiv.Perm.isNoncrossingMatching_iff.mp hnc₁) (a := i₁) (b := i₂)
      (Fin.lt_def.mpr hxy) (Fin.lt_def.mpr hyf) (Fin.lt_def.mpr hfx_fy)
  · change glueSDNat π₁ π₂ m₁ < glueSDNat π₁ π₂ y.1 at hfx_fy
    rw [glueSDNat_pivot] at hfx_fy; have := glueSDNat_lt π₁ π₂ y.2; omega
  · change m₁ + 1 + j₁.1 < y.1 at hxy; change y.1 < glueSDNat π₁ π₂ (m₁ + 1 + j₁.1) at hyf
    change glueSDNat π₁ π₂ (m₁ + 1 + j₁.1) < glueSDNat π₁ π₂ y.1 at hfx_fy
    rw [glueSDNat_right] at hyf hfx_fy
    have hy_lt : y.1 < m₁ + 1 + m₂ := by have := (π₂.val j₁).2; omega
    let j₂ : Fin m₂ := ⟨y.1 - (m₁ + 1), by omega⟩; have hj₂ : j₂.1 = y.1 - (m₁ + 1) := rfl
    rw [show y.1 = m₁ + 1 + j₂.1 by omega, glueSDNat_right] at hfx_fy
    exact (Equiv.Perm.isNoncrossingMatching_iff.mp hnc₂) (a := j₁) (b := j₂)
      (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
  · change m₁ + 1 + m₂ < y.1 at hxy; have := y.2; omega

/-- **Planar Schwinger--Dyson moment recursion (`\label{eq:SD}`)**:
$M_{I\mu} = -\sum_{k=0}^{|I|-1} \delta_{I_k, \mu}\,M_{I_{<k}}\,M_{I_{>k}}$. -/
theorem nc2Coeff_sd (d : ℕ) (I : List (Fin d)) (μ : Fin d) :
    nc2Coeff d (I ++ [μ]) =
      -∑ k : Fin I.length,
        if I.get k = μ then nc2Coeff d (I.take k.1) * nc2Coeff d (I.drop (k.1 + 1)) else 0 := by
  let m := I.length; let L := I ++ [μ]
  have hL_len : L.length = m + 1 := by simp [L, m]
  rcases Nat.even_or_odd m with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [show I ++ [μ] = L from rfl, nc2Coeff_of_odd ⟨n, by omega⟩, eq_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hsum : (I.take k.1).length + (I.drop (k.1 + 1)).length = 2 * n - 1 := by
      rw [List.length_take_of_le k.2.le, List.length_drop]; have := k.2; omega
    rcases Nat.even_or_odd (I.take k.1).length with ⟨b, hb⟩ | hodd1
    · simp [nc2Coeff_of_odd (I := I.drop (k.1 + 1)) ⟨n - 1 - b, by have := k.2; omega⟩]
    · simp [nc2Coeff_of_odd hodd1]
  · let lastL : Fin L.length := ⟨m, by omega⟩
    let partnerIdx : PerfectMatching (Fin L.length) → Fin m := fun π ↦
      ⟨(π.val lastL).1, by
        have := (π.val lastL).2; have : (π.val lastL).1 ≠ m := fun h ↦ π.apply_ne lastL (Fin.ext h)
        omega⟩
    have hpart : (colourMatchedNC2 L).card =
        ∑ k : Fin m, ((colourMatchedNC2 L).filter (fun π ↦ partnerIdx π = k)).card := by
      simpa using Finset.card_eq_sum_card_fiberwise
        (f := partnerIdx) (s := colourMatchedNC2 L) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    change nc2Coeff d L = _
    rw [nc2Coeff_def, show L.length / 2 = n + 1 by omega, hpart, Nat.cast_sum, pow_succ,
      mul_neg_one, neg_mul, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let aL : Fin L.length := ⟨k.1, by omega⟩
    have hpartner_iff : ∀ π : PerfectMatching (Fin L.length),
        partnerIdx π = k ↔ π.val aL = lastL := fun π ↦
      ⟨fun hk ↦ π.apply_eq_of_apply_eq (Fin.ext (show (π.val lastL).1 = aL.1 from
          congrArg (Fin.val : Fin m → ℕ) hk)),
        fun ha ↦ Fin.ext (show (π.val lastL).1 = k.1 from
          congrArg Fin.val (π.apply_eq_of_apply_eq ha))⟩
    rcases Nat.even_or_odd k.1 with ⟨p, hp⟩ | hoddk
    · by_cases hcol_k : I.get k = μ
      · rw [ite_eq_left hcol_k]
        let I₁ := I.take k.1; let I₂ := I.drop (k.1 + 1)
        have hk1 : I₁.length = k.1 := List.length_take_of_le k.2.le
        have hm₁ : I₁.length = 2 * p := by omega
        have hm₂ : I₂.length = 2 * (n - p) := by rw [List.length_drop]; have := k.2; omega
        have hp_le : p ≤ n := by have := k.2; omega
        have hpow : (-1 : ℂ) ^ p * (-1 : ℂ) ^ (n - p) = (-1 : ℂ) ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hp_le]
        rw [nc2Coeff_def, nc2Coeff_def, show I₁.length / 2 = p by omega,
          show I₂.length / 2 = n - p by omega,
          show ((-1 : ℂ) ^ p * ((colourMatchedNC2 I₁).card : ℂ)) *
            ((-1 : ℂ) ^ (n - p) * ((colourMatchedNC2 I₂).card : ℂ)) =
            (-1 : ℂ) ^ n * (((colourMatchedNC2 I₁).card * (colourMatchedNC2 I₂).card : ℕ) : ℂ) by
              push_cast; linear_combination ((colourMatchedNC2 I₁).card : ℂ) *
                ((colourMatchedNC2 I₂).card : ℂ) * hpow]
        congr 2; rw [← Finset.card_product]
        have hlen_eq : I₁.length + 1 + I₂.length + 1 = L.length := by have := k.2; omega
        let glueCast : PerfectMatching (Fin I₁.length) × PerfectMatching (Fin I₂.length) →
            PerfectMatching (Fin L.length) :=
          fun q ↦ PerfectMatching.congr (finCongr hlen_eq) (glueSDMatching q.1 q.2)
        have hglue_val : ∀ q (x : Fin L.length),
            ((glueCast q).val x).1 = glueSDNat q.1 q.2 x.1 := fun q x ↦ by
          rw [PerfectMatching.congr_val_apply (finCongr hlen_eq) (glueSDMatching q.1 q.2) x]
          exact glueSDMatching_val q.1 q.2 ((finCongr hlen_eq).symm x)
        have hL_left : ∀ i : Fin I₁.length, L.get ⟨i.1, by omega⟩ = I₁.get i := fun i ↦ by
          have hi : i.1 < I.length := by omega
          simp [L, I₁, List.getElem_append_left hi, List.getElem_take]
        have hL_right : ∀ j : Fin I₂.length,
            L.get ⟨I₁.length + 1 + j.1, by omega⟩ = I₂.get j := fun j ↦ by
          have hj : k.1 + 1 + j.1 < I.length := by have := j.2; omega
          simp [L, I₂, hk1, List.getElem_append_left hj, List.getElem_drop]
        have hL_a : L.get aL = μ := by simpa [L, aL, List.getElem_append_left k.2] using hcol_k
        have hL_last : L.get lastL = μ := by simp [L, lastL, m]
        have haL : aL.1 = k.1 := rfl; have hlastL : lastL.1 = m := rfl
        symm
        refine Finset.card_nbij glueCast (fun q hq ↦ ?_) (fun q₁ _ q₂ _ heq ↦ ?_) (fun π hπ ↦ ?_)
        · simp only [Finset.mem_coe, Finset.mem_product, mem_colourMatchedNC2,
            Finset.mem_filter] at hq ⊢
          refine ⟨⟨(glueSDMatching_isNoncrossing hq.1.1 hq.2.1).of_semiconj
            (e := finCongr hlen_eq.symm) (fun _ _ hab ↦ hab)
            fun x ↦ by rw [PerfectMatching.congr_val_apply]; simp, fun x ↦ ?_⟩, ?_⟩
          · rcases sdCases (finCongr hlen_eq.symm x) with ⟨i, hi⟩ | hpiv | ⟨j, hj⟩ | hlst
            · have h1 : x.1 = i.1 := congrArg Fin.val hi
              have hg : (glueCast q).val x = ⟨(q.1.val i).1, by omega⟩ :=
                Fin.ext (by rw [hglue_val, h1, glueSDNat_left])
              rw [hg, show x = ⟨i.1, by omega⟩ from Fin.ext h1, hL_left, hL_left]; exact hq.1.2 i
            · have h1 : x.1 = I₁.length := congrArg Fin.val hpiv
              have hg : (glueCast q).val x = lastL :=
                Fin.ext (by rw [hglue_val, h1, glueSDNat_pivot]; omega)
              rw [hg, show x = aL from Fin.ext (by omega), hL_last, hL_a]
            · have h1 : x.1 = I₁.length + 1 + j.1 := congrArg Fin.val hj
              have hg : (glueCast q).val x = ⟨I₁.length + 1 + (q.2.val j).1, by omega⟩ :=
                Fin.ext (by rw [hglue_val, h1, glueSDNat_right])
              rw [hg, show x = ⟨I₁.length + 1 + j.1, by omega⟩ from Fin.ext h1,
                hL_right, hL_right]
              exact hq.2.2 j
            · have h1 : x.1 = I₁.length + 1 + I₂.length := congrArg Fin.val hlst
              have hg : (glueCast q).val x = aL :=
                Fin.ext (by rw [hglue_val, h1, glueSDNat_last]; omega)
              rw [hg, show x = lastL from Fin.ext (by omega), hL_a, hL_last]
          · rw [hpartner_iff]; apply Fin.ext
            rw [hglue_val, show aL.1 = I₁.length from hk1.symm, glueSDNat_pivot]; omega
        · apply Prod.ext <;> apply Subtype.ext <;> apply Equiv.ext
          · intro i; apply Fin.ext
            have h := congrArg
              (fun π : PerfectMatching (Fin L.length) ↦ (π.val ⟨i.1, by omega⟩).1) heq
            rwa [hglue_val, hglue_val, glueSDNat_left, glueSDNat_left] at h
          · intro j; apply Fin.ext
            have h := congrArg
              (fun π : PerfectMatching (Fin L.length) ↦ (π.val ⟨I₁.length + 1 + j.1, by omega⟩).1)
              heq
            rw [hglue_val, hglue_val, glueSDNat_right, glueSDNat_right] at h; omega
        · simp only [Finset.mem_coe, Finset.mem_filter, mem_colourMatchedNC2] at hπ
          have hπ_a : π.val aL = lastL := (hpartner_iff π).mp hπ.2
          have hπ_last : π.val lastL = aL := π.apply_eq_of_apply_eq hπ_a
          have hleft : ∀ i : Fin I₁.length, (π.val ⟨i.1, by omega⟩).1 < I₁.length := fun i ↦ by
            let x : Fin L.length := ⟨i.1, by omega⟩; have hx_val : x.1 = i.1 := rfl
            have hxa : x < aL := Fin.lt_def.mpr (by have := i.2; omega)
            by_contra hge; change ¬ (π.val x).1 < I₁.length at hge
            have hne_a : (π.val x).1 ≠ k.1 := fun h ↦ by
              have hv : lastL.1 = x.1 := congrArg Fin.val
                (hπ_a.symm.trans (π.apply_eq_of_apply_eq (Fin.ext (h.trans haL.symm))))
              have := i.2; have := k.2; omega
            have hne_l : (π.val x).1 ≠ m := fun h ↦
              hxa.ne (π.val.injective ((Fin.ext (h.trans hlastL.symm)).trans hπ_a.symm))
            exact (Equiv.Perm.isNoncrossingMatching_iff.mp hπ.1.1) hxa (Fin.lt_def.mpr (by omega))
              (by rw [hπ_a]; exact Fin.lt_def.mpr (by have := (π.val x).2; omega))
          have hright : ∀ j : Fin I₂.length,
              I₁.length < (π.val ⟨I₁.length + 1 + j.1, by omega⟩).1 ∧
                (π.val ⟨I₁.length + 1 + j.1, by omega⟩).1 < m := fun j ↦ by
            let y : Fin L.length := ⟨I₁.length + 1 + j.1, by omega⟩
            change I₁.length < (π.val y).1 ∧ (π.val y).1 < m
            have hy_val : y.1 = I₁.length + 1 + j.1 := rfl
            obtain ⟨h1, h2⟩ := hπ.1.1.apply_mem_Ioo π.prop.involutive (a := aL) (b := y)
              (Fin.lt_def.mpr (by omega))
              (by rw [hπ_a]; exact Fin.lt_def.mpr (by have := j.2; omega))
            rw [hπ_a] at h2; rw [Fin.lt_def] at h1 h2
            change aL.1 < (π.val y).1 at h1; change (π.val y).1 < lastL.1 at h2
            exact ⟨by omega, by omega⟩
          let π₁ : PerfectMatching (Fin I₁.length) := PerfectMatching.ofInvolutive
            (f := fun i ↦ ⟨(π.val ⟨i.1, by omega⟩).1, hleft i⟩)
            (fun i ↦ Fin.ext (by
              change (π.val ⟨(π.val ⟨i.1, by omega⟩).1, by omega⟩).1 = i.1
              rw [Fin.eta]; exact congrArg Fin.val (π.apply_apply ⟨i.1, by omega⟩)))
            (fun i h ↦ π.apply_ne ⟨i.1, by omega⟩ (Fin.ext (by
              have hv : (π.val ⟨i.1, by omega⟩).1 = i.1 := congrArg Fin.val h; exact hv)))
          let π₂ : PerfectMatching (Fin I₂.length) := PerfectMatching.ofInvolutive
            (f := fun j ↦ ⟨(π.val ⟨I₁.length + 1 + j.1, by omega⟩).1 - (I₁.length + 1), by
              have := hright j; omega⟩)
            (fun j ↦ Fin.ext (by
              have hb := hright j; set z := π.val ⟨I₁.length + 1 + j.1, by omega⟩
              have hsub : (⟨I₁.length + 1 + (z.1 - (I₁.length + 1)), by omega⟩ : Fin L.length) =
                  z := Fin.ext (by change I₁.length + 1 + (z.1 - (I₁.length + 1)) = z.1; omega)
              change (π.val ⟨I₁.length + 1 + (z.1 - (I₁.length + 1)), by omega⟩).1 -
                (I₁.length + 1) = j.1
              rw [hsub, show (π.val z).1 = I₁.length + 1 + j.1 from
                congrArg Fin.val (π.apply_apply ⟨I₁.length + 1 + j.1, by omega⟩)]; omega))
            (fun j h ↦ π.apply_ne ⟨I₁.length + 1 + j.1, by omega⟩ (Fin.ext (by
              have hb := hright j
              have hv : (π.val ⟨I₁.length + 1 + j.1, by omega⟩).1 - (I₁.length + 1) = j.1 :=
                congrArg Fin.val h
              change (π.val ⟨I₁.length + 1 + j.1, by omega⟩).1 = I₁.length + 1 + j.1; omega)))
          have hπ₁_val : ∀ i : Fin I₁.length, (π₁.val i).1 = (π.val ⟨i.1, by omega⟩).1 :=
            fun i ↦ congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ i)
          have hπ₂_val : ∀ j : Fin I₂.length,
              (π₂.val j).1 = (π.val ⟨I₁.length + 1 + j.1, by omega⟩).1 - (I₁.length + 1) :=
            fun j ↦ congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ j)
          have hsem₁ : Function.Semiconj (fun i : Fin I₁.length ↦ (⟨i.1, by omega⟩ : Fin L.length))
              π₁.val π.val := fun i ↦ Fin.ext (hπ₁_val i)
          have hsem₂ : Function.Semiconj
              (fun j : Fin I₂.length ↦ (⟨I₁.length + 1 + j.1, by omega⟩ : Fin L.length))
              π₂.val π.val := fun j ↦ Fin.ext (by
            change I₁.length + 1 + (π₂.val j).1 = (π.val ⟨I₁.length + 1 + j.1, by omega⟩).1
            rw [hπ₂_val]; have := hright j; omega)
          refine ⟨(π₁, π₂), ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_product, mem_colourMatchedNC2]
            refine ⟨⟨hπ.1.1.of_semiconj (e := fun i : Fin I₁.length ↦
                (⟨i.1, by omega⟩ : Fin L.length)) (fun _ _ hab ↦ hab) hsem₁, fun i ↦ ?_⟩,
              ⟨hπ.1.1.of_semiconj (e := fun j : Fin I₂.length ↦
                (⟨I₁.length + 1 + j.1, by omega⟩ : Fin L.length))
                (fun a b hab ↦ Fin.lt_def.mpr (by
                  change I₁.length + 1 + a.1 < I₁.length + 1 + b.1
                  exact Nat.add_lt_add_left hab _))
                hsem₂, fun j ↦ ?_⟩⟩
            · have heq : (⟨(π₁.val i).1, by omega⟩ : Fin L.length) = π.val ⟨i.1, by omega⟩ :=
                hsem₁ i
              rw [← hL_left, ← hL_left, heq]; exact hπ.1.2 _
            · have heq : (⟨I₁.length + 1 + (π₂.val j).1, by omega⟩ : Fin L.length) =
                  π.val ⟨I₁.length + 1 + j.1, by omega⟩ := hsem₂ j
              rw [← hL_right, ← hL_right, heq]; exact hπ.1.2 _
          · apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; rw [hglue_val]
            rcases sdCases (finCongr hlen_eq.symm x) with ⟨i, hi⟩ | hpiv | ⟨j, hj⟩ | hlst
            · have h1 : x.1 = i.1 := congrArg Fin.val hi
              rw [show x = ⟨i.1, by omega⟩ from Fin.ext h1, glueSDNat_left, hπ₁_val]
            · have h1 : x.1 = I₁.length := congrArg Fin.val hpiv
              rw [show x = aL from Fin.ext (by omega), show aL.1 = I₁.length by omega,
                glueSDNat_pivot, hπ_a]; omega
            · have h1 : x.1 = I₁.length + 1 + j.1 := congrArg Fin.val hj
              rw [show x = ⟨I₁.length + 1 + j.1, by omega⟩ from Fin.ext h1,
                glueSDNat_right, hπ₂_val]; have := hright j; omega
            · have h1 : x.1 = I₁.length + 1 + I₂.length := congrArg Fin.val hlst
              rw [show x = lastL from Fin.ext (by omega),
                show lastL.1 = I₁.length + 1 + I₂.length by omega, glueSDNat_last, hπ_last]; omega
      · rw [ite_eq_right hcol_k]
        have hemp : (colourMatchedNC2 L).filter (fun π ↦ partnerIdx π = k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro π hπ hk
          simp only [mem_colourMatchedNC2] at hπ
          have hcol := hπ.2 aL; rw [(hpartner_iff π).mp hk] at hcol
          have hLa : L.get aL = I.get k := by simp [L, aL, List.getElem_append_left k.2]
          exact hcol_k (hLa.symm.trans (hcol.symm.trans (by simp [L, lastL, m])))
        simp [hemp]
    · have hoddt : Odd (I.take k.1).length := by rw [List.length_take_of_le k.2.le]; exact hoddk
      simp only [nc2Coeff_of_odd hoddt, zero_mul, ite_self]
      have hemp : (colourMatchedNC2 L).filter (fun π ↦ partnerIdx π = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro π hπ hk
        simp only [mem_colourMatchedNC2] at hπ
        have ha : π.val aL = lastL := (hpartner_iff π).mp hk
        have hevS : Even (Finset.Ioo aL lastL).card := π.prop.even_card_of_mapsTo fun x hx ↦ by
          rw [Finset.mem_Ioo] at hx ⊢
          have hmem := hπ.1.apply_mem_Ioo π.prop.involutive hx.1 (ha ▸ hx.2); rwa [ha] at hmem
        have hScard : (Finset.Ioo aL lastL).card = m - (k.1 + 1) := by
          rw [Fin.card_Ioo]; change m - k.1 - 1 = m - (k.1 + 1); omega
        rw [hScard] at hevS; obtain ⟨r, hr⟩ := hevS; obtain ⟨q, hq⟩ := hoddk; have := k.2; omega
      simp [hemp]

private lemma mul_ncVar_mul_wordCoeff (A B : NCSeries d) (μ : Fin d) (I : List (Fin d)) :
    wordCoeff (A * ncVar μ * B) I =
      ∑ k : Fin I.length,
        if I.get k = μ then wordCoeff A (I.take k.1) * wordCoeff B (I.drop (k.1 + 1)) else 0 := by
  rw [mul_wordCoeff, List.wordConv_def, List.sum_map_wordSplits, Fin.sum_univ_succ]
  have h0 : wordCoeff (A * ncVar μ) (I.take (0 : Fin (I.length + 1)).1) *
      wordCoeff B (I.drop (0 : Fin (I.length + 1)).1) = 0 := by simp [mul_wordCoeff]
  rw [h0, zero_add]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htake : I.take (k.succ : Fin (I.length + 1)).1 = I.take k.1 ++ [I.get k] := by
    rw [Fin.val_succ, List.take_succ_eq_append_getElem k.2]; rfl
  rw [htake, mul_ncVar_wordCoeff_general]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.reverse_reverse, Fin.val_succ]
  split_ifs <;> simp

/-- **Pair-partition solution of the non-commutative spectral equation (`\label{thm:nc2}`)**:
`nc2Series d` satisfies $W = 1 - W \cdot \Phi(W)$. -/
theorem nc2Series_solves_ncSpectral (d : ℕ) :
    nc2Series d = 1 - nc2Series d * ncPhi (nc2Series d) := by
  ext w; induction w using List.reverseRecOn with
  | nil =>
    rw [nc2Series_wordCoeff, nc2Coeff_nil, sub_wordCoeff, one_wordCoeff,
      mul_ncPhi_wordCoeff_of_length_lt_two _ _ (by simp : ([] : List (Fin d)).length < 2)]
    simp
  | append_singleton I μ _ =>
    rw [nc2Series_wordCoeff, sub_wordCoeff, one_wordCoeff,
      ite_eq_right (List.append_ne_nil_of_right_ne_nil I (List.cons_ne_nil μ [])), zero_sub,
      mul_ncPhi, finset_sum_wordCoeff]
    have hsum : (∑ ν : Fin d, wordCoeff ((nc2Series d * ncVar ν) * (nc2Series d * ncVar ν))
        (I ++ [μ])) = wordCoeff (nc2Series d * ncVar μ * nc2Series d) I := by
      rw [Finset.sum_eq_single μ]
      · rw [← mul_assoc, mul_ncVar_append_coeff]
      · intro ν _ hν; rw [← mul_assoc, mul_ncVar_wordCoeff_general]; simp [Ne.symm hν]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    rw [hsum, mul_ncVar_mul_wordCoeff, nc2Coeff_sd]; simp only [nc2Series_wordCoeff]

/-- `nc2Series d` coincides with the algebraically constructed `ncSpectralSeries d`. -/
theorem nc2Series_eq_ncSpectralSeries (d : ℕ) : nc2Series d = ncSpectralSeries d :=
  ncSpectral_unique (nc2Series_solves_ncSpectral d) (ncSpectralSeries_solves d)

/-- **Planar path development equation (`\label{thm:CT}`)**: evaluating `nc2SeriesExp d` on any
smooth path `γ` and `s ≤ t` solves $\mathcal{W}(\gamma; s, t) = 1 - (\mathcal{W} \star_\gamma
\mathcal{W})(s, t)$. -/
theorem evSeries_nc2Series_solves_planar_eq (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) :
    evEquiv (nc2SeriesExp d) γ s t =
      1 - pathConv (evEquiv (nc2SeriesExp d)) (evEquiv (nc2SeriesExp d)) γ s t := by
  let Wf : SigFunctional d := evEquiv (nc2SeriesExp d)
  have halg : nc2SeriesExp d = 1 - bareLaplace Wf * ncPhiExp (bareLaplace Wf) := by
    apply NCSeriesExp.ext; simpa [Wf, bareLaplace_evEquiv] using nc2Series_solves_ncSpectral d
  calc evEquiv (nc2SeriesExp d) γ s t
      = evEquiv (1 - bareLaplace Wf * ncPhiExp (bareLaplace Wf)) γ s t := by rw [← halg]
    _ = 1 - evEquiv (bareLaplace Wf * ncPhiExp (bareLaplace Wf)) γ s t := by
        rw [map_sub]
        change evEquiv 1 γ s t - evEquiv (bareLaplace Wf * ncPhiExp (bareLaplace Wf)) γ s t = _
        rw [evEquiv_one]
    _ = 1 - pathConv Wf Wf γ s t := by rw [ev_bareLaplace_mul_ncPhi Wf Wf γ hst]

private def extColMatch {n : ℕ} (π : PerfectMatching (Fin (2 * n)))
    (g : (Finset.univ.filter fun k : Fin (2 * n) ↦ k < π.val k) → Fin d)
    (k : Fin (2 * n)) : Fin d :=
  if hk : k < π.val k then g ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  else g ⟨π.val k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [π.apply_apply]; exact lt_of_le_of_ne (not_lt.mp hk) (π.apply_ne _)⟩⟩

private lemma extColMatch_apply_partner {n : ℕ} (π : PerfectMatching (Fin (2 * n)))
    (g : (Finset.univ.filter fun k : Fin (2 * n) ↦ k < π.val k) → Fin d) (k : Fin (2 * n)) :
    extColMatch π g (π.val k) = extColMatch π g k := by
  by_cases hk : k < π.val k
  · have hnk : ¬ (π.val k < π.val (π.val k)) := by rw [π.apply_apply]; exact not_lt_of_gt hk
    rw [extColMatch, dite_eq_right hnk, extColMatch, dite_eq_left hk]
    congr 1; exact Subtype.ext (π.apply_apply k)
  · have hk' : π.val k < π.val (π.val k) := by
      rw [π.apply_apply]; exact lt_of_le_of_ne (not_lt.mp hk) (π.apply_ne k)
    rw [extColMatch, dite_eq_left hk', extColMatch, dite_eq_right hk]

/-- General contraction of a colour-matched product along a perfect matching `π` in any
commutative semiring `R`. -/
theorem sum_colourMatched_prod_general {R : Type*} [CommSemiring R] {n : ℕ}
    (π : PerfectMatching (Fin (2 * n))) (v : Fin (2 * n) → Fin d → R) :
    (∑ f : Fin (2 * n) → Fin d,
      if (∀ k : Fin (2 * n), f (π.val k) = f k) then ∏ k : Fin (2 * n), v k (f k) else 0) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ k < π.val k),
        ∑ c : Fin d, v k c * v (π.val k) c := by
  let Lset : Finset (Fin (2 * n)) := Finset.univ.filter fun k ↦ k < π.val k
  have hbij : (∑ g : Lset → Fin d, ∏ k : Fin (2 * n), v k (extColMatch π g k)) =
      ∑ f : Fin (2 * n) → Fin d,
        if (∀ k : Fin (2 * n), f (π.val k) = f k) then ∏ k : Fin (2 * n), v k (f k) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (extColMatch π)
      (fun g _ ↦ by simp [Finset.mem_filter, extColMatch_apply_partner π g])
      (fun g₁ _ g₂ _ h ↦ funext fun x ↦ by
        have hgx := congrFun h x.1; simpa [extColMatch, (Finset.mem_filter.mp x.2).2] using hgx)
      (fun f hf ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    refine ⟨fun x ↦ f x.1, Finset.mem_coe.mpr (Finset.mem_univ _), funext fun k ↦ ?_⟩
    by_cases hk : k < π.val k <;> simp [extColMatch, hk, hf k]
  rw [← hbij]
  have hprod_split : ∀ g : Lset → Fin d, (∏ k : Fin (2 * n), v k (extColMatch π g k)) =
      ∏ x : Lset, v x.1 (g x) * v (π.val x.1) (g x) := fun g ↦ by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin (2 * n) ↦ k < π.val k)]
    have hright : (∏ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ ¬ (k < π.val k)),
        v k (extColMatch π g k)) = ∏ k ∈ Lset, v (π.val k) (extColMatch π g (π.val k)) := by
      symm; refine Finset.prod_nbij π.val
        (fun k hk ↦ by
          simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, π.apply_apply] at hk ⊢
          exact not_lt_of_gt hk)
        (fun _ _ _ _ h ↦ π.val.injective h)
        (fun y hy ↦ ⟨π.val y, by
          simp only [Lset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            π.apply_apply] at hy ⊢
          exact lt_of_le_of_ne (not_lt.mp hy) (π.apply_ne y), π.apply_apply y⟩) (fun _ _ ↦ rfl)
    rw [hright, ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort Lset]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [extColMatch_apply_partner π g x.1, extColMatch, dite_eq_left (Finset.mem_filter.mp x.2).2]
  have hps := Fintype.prod_sum (fun (x : Lset) (c : Fin d) ↦ v x.1 c * v (π.val x.1) c)
  rw [Finset.sum_congr rfl fun g _ ↦ hprod_split g, ← hps, ← Finset.prod_coe_sort Lset]

/-- Contraction of a colour-matched product of Euclidean vectors along a perfect matching
`π : PerfectMatching (Fin (2 * n))`. -/
theorem sum_colourMatched_prod {n : ℕ} (π : PerfectMatching (Fin (2 * n)))
    (v : Fin (2 * n) → EuclideanSpace ℝ (Fin d)) :
    (∑ f : Fin (2 * n) → Fin d,
      if (∀ k : Fin (2 * n), f (π.val k) = f k) then ∏ k : Fin (2 * n), v k (f k) else 0) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ k < π.val k),
        inner ℝ (v k) (v (π.val k)) := by
  rw [sum_colourMatched_prod_general π (fun k c ↦ v k c)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

/-- Formula for `nc2Coeff d (List.ofFn f)` as an explicit sum over noncrossing matchings. -/
theorem nc2Coeff_ofFn {n : ℕ} (f : Fin (2 * n) → Fin d) :
    nc2Coeff d (List.ofFn f) = (-1 : ℂ) ^ n *
      ∑ π ∈ Finset.univ.filter
          (fun π : PerfectMatching (Fin (2 * n)) ↦ π.val.IsNoncrossingMatching),
        if (∀ k : Fin (2 * n), f (π.val k) = f k) then (1 : ℂ) else 0 := by
  rw [nc2Coeff_eq_of_length_two_mul (List.length_ofFn (f := f))]; congr 2
  have hflt : (Finset.univ.filter fun π : PerfectMatching (Fin (2 * n)) ↦
      π.val.IsNoncrossingMatching ∧
        ∀ k : Fin (2 * n),
          (List.ofFn f).get (finCongr List.length_ofFn.symm (π.val k)) =
            (List.ofFn f).get (finCongr List.length_ofFn.symm k)) =
      (Finset.univ.filter fun π : PerfectMatching (Fin (2 * n)) ↦
        π.val.IsNoncrossingMatching).filter fun π ↦ ∀ k : Fin (2 * n), f (π.val k) = f k := by
    ext π; simp [Finset.mem_filter]
  rw [Finset.card_eq_sum_ones, hflt, Finset.sum_filter]; simp

private lemma degree_two_mul_evSeries_eq_simplex {n : ℕ} (γ : SmoothPath d)
    {s t : ℝ} (hst : s ≤ t) :
    (∑ f : Fin (2 * n) → Fin d,
      nc2Coeff d (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ)) =
      (-1 : ℂ) ^ n * ∑ π ∈ Finset.univ.filter
          (fun π : PerfectMatching (Fin (2 * n)) ↦ π.val.IsNoncrossingMatching),
        ((∫ u in simplexSet (2 * n) s t,
          ∏ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ k < π.val k),
            inner ℝ (deriv γ.1 (u k)) (deriv γ.1 (u (π.val k))) : ℝ) : ℂ) := by
  simp_rw [nc2Coeff_ofFn, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hreal : (∑ f : Fin (2 * n) → Fin d,
      (if ∀ k : Fin (2 * n), f (π.val k) = f k then (1 : ℂ) else 0) *
        (pathSig γ.1 s t (List.ofFn f) : ℂ)) =
      ((∑ f : Fin (2 * n) → Fin d,
        if ∀ k : Fin (2 * n), f (π.val k) = f k then pathSig γ.1 s t (List.ofFn f) else 0 : ℝ) :
        ℂ) := by push_cast; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hreal]; congr 1
  have hcast : ∀ (f : Fin (2 * n) → Fin d) (m : ℕ) (hm : m = 2 * n) (g : Fin m → Fin d)
      (hg : ∀ k : Fin m, g k = f ⟨k.1, hm ▸ k.2⟩),
      (∫ u in simplexSet m s t, ∏ k : Fin m, deriv γ.1 (u k) (g k)) =
        ∫ u in simplexSet (2 * n) s t, ∏ k : Fin (2 * n), deriv γ.1 (u k) (f k) := by
    rintro f _ rfl g hg
    exact setIntegral_congr_fun (measurableSet_simplexSet (2 * n) s t) fun u _ ↦
      Finset.prod_congr rfl fun k _ ↦ by rw [hg k]
  have hite : ∀ f : Fin (2 * n) → Fin d,
      (if ∀ k : Fin (2 * n), f (π.val k) = f k then pathSig γ.1 s t (List.ofFn f) else 0) =
        ∫ u in simplexSet (2 * n) s t, if ∀ k : Fin (2 * n), f (π.val k) = f k then
          ∏ k : Fin (2 * n), deriv γ.1 (u k) (f k) else 0 := fun f ↦ by
    rw [pathSig_eq_simplexIntegral γ.contDiff_one hst (List.ofFn f),
      hcast f _ List.length_ofFn (fun k ↦ (List.ofFn f).get k) fun k ↦ by
        simp only [List.get_eq_getElem, List.getElem_ofFn]]; split_ifs <;> simp
  have hint : ∀ f : Fin (2 * n) → Fin d, IntegrableOn (fun u : Fin (2 * n) → ℝ ↦
      if ∀ k : Fin (2 * n), f (π.val k) = f k then
        ∏ k : Fin (2 * n), deriv γ.1 (u k) (f k) else 0) (simplexSet (2 * n) s t) := fun f ↦ by
    by_cases hinv : ∀ k : Fin (2 * n), f (π.val k) = f k
    · simp only [ite_eq_left hinv]
      exact ((continuous_finsetProd _ fun k _ ↦ (continuous_coord_deriv γ.contDiff_one (f k)).comp
        (continuous_apply k)).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦
          isCompact_Icc (a := s) (b := t))).mono_set fun u hu k _ ↦ ⟨(hu.1 k).1.le, (hu.1 k).2.le⟩
    · simp [hinv]
  simp_rw [hite]; rw [← MeasureTheory.integral_finsetSum Finset.univ fun f _ ↦ hint f]
  exact setIntegral_congr_fun (measurableSet_simplexSet (2 * n) s t) fun u _ ↦
    sum_colourMatched_prod π (fun k ↦ deriv γ.1 (u k))

/-- Even-degree convergence of the evaluation series `evSeries (nc2Series d) γ.1 s t`. -/
theorem hasSum_evSeries_nc2Series_even (γ : SmoothPath d) (s t : ℝ) :
    HasSum (fun n : ℕ ↦ ∑ f : Fin (2 * n) → Fin d,
        nc2Coeff d (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ))
      (evSeries (nc2Series d) γ.1 s t) := by
  have hs_sigma : Summable (fun p : Σ m : ℕ, (Fin m → Fin d) ↦
      wordCoeff (nc2Series d) (listSigmaEquiv d p) *
        (pathSig γ.1 s t (listSigmaEquiv d p) : ℂ)) :=
    (listSigmaEquiv d).summable_iff.mpr
      (summable_evSeries (hasExpGrowth_nc2Series d) γ.contDiff_one s t)
  have hsum_deg : HasSum (fun m : ℕ ↦ ∑ f : Fin m → Fin d,
      nc2Coeff d (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ))
      (evSeries (nc2Series d) γ.1 s t) := by
    rw [show evSeries (nc2Series d) γ.1 s t = ∑' m : ℕ, ∑' f : Fin m → Fin d,
        wordCoeff (nc2Series d) (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ) from by
      rw [evSeries_def, ← (listSigmaEquiv d).tsum_eq]
      exact hs_sigma.tsum_sigma' fun _ ↦ Summable.of_finite]
    exact hs_sigma.sigma.hasSum.congr_fun fun m ↦ by simp [nc2Series_wordCoeff]
  refine (Function.Injective.hasSum_iff (f := fun m : ℕ ↦ ∑ f : Fin m → Fin d,
      nc2Coeff d (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ))
      (g := fun n : ℕ ↦ 2 * n) (fun _ _ h ↦ by dsimp at h; omega) ?_).mpr hsum_deg
  intro m hm; rcases Nat.even_or_odd m with ⟨n, rfl⟩ | hodd
  · exact (hm ⟨n, by ring⟩).elim
  · exact Finset.sum_eq_zero fun f _ ↦ by rw [nc2Coeff_of_odd (by simpa using hodd), zero_mul]

/-- **Explicit $2n$-simplex integral expansion of the planar Wilson line (`\label{thm:complete}`,
`\label{eq:W-explicit}`)**. -/
theorem hasSum_evSeries_nc2Series_simplex (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) :
    HasSum (fun n : ℕ ↦
      (-1 : ℂ) ^ n * ∑ π ∈ Finset.univ.filter
          (fun π : PerfectMatching (Fin (2 * n)) ↦ π.val.IsNoncrossingMatching),
        ((∫ u in simplexSet (2 * n) s t,
          ∏ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ k < π.val k),
            inner ℝ (deriv γ.1 (u k)) (deriv γ.1 (u (π.val k))) : ℝ) : ℂ))
      (evSeries (nc2Series d) γ.1 s t) := by
  simpa only [← degree_two_mul_evSeries_eq_simplex γ hst] using
    hasSum_evSeries_nc2Series_even γ s t

end NoncrossingPairPartitionSolution

end Papers.arxiv_2608_02861
