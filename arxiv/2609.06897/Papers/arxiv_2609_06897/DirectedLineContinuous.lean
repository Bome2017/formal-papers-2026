module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework for
Edge Flow Network Analysis Against Nodal Attacks", arXiv:2609.06897,
https://arxiv.org/abs/2609.06897. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_06897.DirectedLineJordan

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Directed Line Networks: Impulse and Impulse-Train Vulnerability

Formalizes the continuous-time directed line network vulnerability theorems from Section IV-B of
Chanekar, Poolla, and Cortés (`arXiv:2609.06897`) on the canonical carriers from `Defs`,
`Gramians`, and `DirectedLineJordan`.

## Main declarations

- Impulse derivatives and Gramian ratios: `hasDerivAt_contImpulseState_directedLine`,
  `deriv_contImpulseState_directedLine_apply`, `hasDerivAt_contImpulseFlow_directedLine`,
  `deriv_contImpulseFlow_directedLine`, `contInfGramian_directedLine_adj_eq`.
- Single-impulse vulnerability (Theorem 12): `thm_line_impulse_continuous_node`,
  `thm_line_impulse_continuous_edge`, `thm_line_impulse_continuous_normEdgeFlow`,
  `thm_line_impulse_continuous_edgeFlow`, `thm_line_impulse_continuous_edgeFlow_div`.
- Impulse-train vulnerability (Theorem 13 and erratum):
  `hasDerivAt_contImpulseTrainState_directedLine`,
  `deriv_contImpulseTrainState_directedLine_apply`,
  `hasDerivAt_contImpulseTrainFlow_directedLine`, `deriv_contImpulseTrainFlow_directedLine`,
  `thm_line_impulse_train_continuous_node`, `thm_line_impulse_train_continuous_edge`,
  `thm_line_impulse_train_continuous_normEdgeFlow`, `thm_line_impulse_train_continuous_edgeFlow`,
  `thm_line_impulse_train_continuous_edgeFlow_div`,
  `thm_line_impulse_train_continuous_paper_formula_counterexample`.
- Continuous 7-node benchmark entry (`Table IV`): `sevenNodeCont_impulse_vm_0_edge01`.

## Source correspondence (`main.tex`)

- `\label{thm-line-network-impulse-continuous}`: `contInfGramian_directedLine_adj_eq`,
  `thm_line_impulse_continuous_node`, `thm_line_impulse_continuous_edge`,
  `thm_line_impulse_continuous_normEdgeFlow`, `thm_line_impulse_continuous_edgeFlow`,
  `thm_line_impulse_continuous_edgeFlow_div`.
- `\label{thm-line-network-impulse-train-continuous}`: `thm_line_impulse_train_continuous_node`,
  `thm_line_impulse_train_continuous_edge`, `thm_line_impulse_train_continuous_normEdgeFlow`,
  `thm_line_impulse_train_continuous_edgeFlow`, `thm_line_impulse_train_continuous_edgeFlow_div`,
  `thm_line_impulse_train_continuous_paper_formula_counterexample`.
- `\label{table:VM-continuous-impulse}`: `sevenNodeCont_impulse_vm_0_edge01`.

## Formalization Notes

- In `\label{thm-line-network-impulse-continuous}` (i), the second branch prints `i > k`,
  omitting `i = k` where the formula yields `-1 / (2c)`.
- In `\label{thm-line-network-impulse-train-continuous}` (i)–(ii), the braces place the
  infinite-horizon `W^k` sum inside `∑_{q=0}^{N-1}` (scaling it by `N` instead of `1`);
  `thm_line_impulse_train_continuous_paper_formula_counterexample` refutes this literal grouping.
-/

public section

namespace Papers.arxiv_2609_06897

open Filter MeasureTheory Topology
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Internal helpers -/

section Helpers

private theorem linePathProd_fin_ne_zero {n : ℕ} {w : ℕ → ℝ} (hw : ∀ r, r + 1 < n → w r ≠ 0)
    (f : Fin n) : linePathProd w 0 f.val ≠ 0 := by
  refine linePathProd_ne_zero w fun r hr ↦ ?_
  simp only [Finset.mem_Ico] at hr; exact hw r (by omega)

private lemma continuous_exp_smul_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) i j := by
  have h : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ Pi.single j 1 :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Matrix.hasDerivAt_exp_smul_mulVec A (Pi.single j 1) t).continuousAt
  exact ((continuous_apply i).comp h).congr fun t ↦ by simp

private lemma deriv_edgeFlow_sq_eq {n : Type*} {f : ℝ → ℝ → n → ℝ} (α : ℝ) (i j : n) (u : ℝ)
    (hd : ∀ t, DifferentiableAt ℝ (fun u' ↦ f u' t i) u ∧
      DifferentiableAt ℝ (fun u' ↦ f u' t j) u) :
    ∫ t in Set.Ioi (0 : ℝ), (deriv (fun u' ↦ edgeFlow α i j (f u' t)) u) ^ 2 =
      α ^ 2 * ∫ t in Set.Ioi (0 : ℝ), (deriv (fun u' ↦ f u' t i - f u' t j) u) ^ 2 := by
  have hpt : ∀ t, (deriv (fun u' ↦ edgeFlow α i j (f u' t)) u) ^ 2 =
      α ^ 2 * (deriv (fun u' ↦ f u' t i - f u' t j) u) ^ 2 := fun t ↦ by
    have hsub := (hd t).1.hasDerivAt.fun_sub (hd t).2.hasDerivAt
    have hflow : HasDerivAt (fun u' ↦ edgeFlow α i j (f u' t))
        (α * (deriv (fun u' ↦ f u' t i) u - deriv (fun u' ↦ f u' t j) u)) u :=
      (hsub.const_mul α).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u' ↦ by dsimp only; rw [edgeFlow_def])
    rw [hflow.deriv, hsub.deriv]; ring
  simp_rw [hpt, MeasureTheory.integral_const_mul]

end Helpers

/-! ### First-order impulse vulnerability on continuous-time directed line networks -/

section ContinuousLineImpulse

/-- Exact derivative of `contImpulseState` on `directedLineMatrix n w c` wrt impulse magnitude. -/
theorem hasDerivAt_contImpulseState_directedLine (n : ℕ) (w : ℕ → ℝ) (c : ℝ) (k i : Fin n)
    (x₀ : Fin n → ℝ) (u t : ℝ) :
    HasDerivAt (fun u' : ℝ ↦ contImpulseState (directedLineMatrix n w c) k x₀ u' t i)
      (NormedSpace.exp (t • directedLineMatrix n w c) i k) u := by
  have heq : (fun u' : ℝ ↦ contImpulseState (directedLineMatrix n w c) k x₀ u' t i) =
      fun u' : ℝ ↦ (NormedSpace.exp (t • directedLineMatrix n w c) *ᵥ x₀) i +
        u' * NormedSpace.exp (t • directedLineMatrix n w c) i k := by
    funext u'; simp [contImpulseState_def, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [heq]; simpa using (hasDerivAt_const u
    ((NormedSpace.exp (t • directedLineMatrix n w c) *ᵥ x₀) i)).fun_add
    ((hasDerivAt_id u).mul_const (NormedSpace.exp (t • directedLineMatrix n w c) i k))

/-- First-order sensitivity `∂x_i / ∂u` of `contImpulseState` on `directedLineMatrix n w c`. -/
@[simp]
theorem deriv_contImpulseState_directedLine_apply (n : ℕ) (w : ℕ → ℝ) (c : ℝ) (k i : Fin n)
    (x₀ : Fin n → ℝ) (u t : ℝ) :
    deriv (fun u' : ℝ ↦ contImpulseState (directedLineMatrix n w c) k x₀ u' t i) u =
      NormedSpace.exp (t • directedLineMatrix n w c) i k :=
  (hasDerivAt_contImpulseState_directedLine n w c k i x₀ u t).deriv

/-- Exact derivative of `contImpulseFlow` on `directedLineMatrix n w c` wrt impulse magnitude. -/
theorem hasDerivAt_contImpulseFlow_directedLine (n : ℕ) (w : ℕ → ℝ) (c α : ℝ)
    (i j k : Fin n) (x₀ : Fin n → ℝ) (u t : ℝ) :
    HasDerivAt (fun u' : ℝ ↦ contImpulseFlow (directedLineMatrix n w c) α i j k x₀ u' t)
      (α * (NormedSpace.exp (t • directedLineMatrix n w c) i k -
        NormedSpace.exp (t • directedLineMatrix n w c) j k)) u := by
  have hi := hasDerivAt_contImpulseState_directedLine n w c k i x₀ u t
  have hj := hasDerivAt_contImpulseState_directedLine n w c k j x₀ u t
  exact ((hi.fun_sub hj).const_mul α).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u' ↦ by dsimp only; rw [contImpulseFlow_def, edgeFlow_def])

/-- First-order sensitivity `∂F_{ij} / ∂u` of `contImpulseFlow` on `directedLineMatrix n w c`. -/
@[simp]
theorem deriv_contImpulseFlow_directedLine (n : ℕ) (w : ℕ → ℝ) (c α : ℝ)
    (i j k : Fin n) (x₀ : Fin n → ℝ) (u t : ℝ) :
    deriv (fun u' : ℝ ↦ contImpulseFlow (directedLineMatrix n w c) α i j k x₀ u' t) u =
      α * (NormedSpace.exp (t • directedLineMatrix n w c) i k -
        NormedSpace.exp (t • directedLineMatrix n w c) j k) :=
  (hasDerivAt_contImpulseFlow_directedLine n w c α i j k x₀ u t).deriv

/-- Adjacent-entry ratio identities for the infinite-horizon controllability Gramian `W^k`. -/
theorem contInfGramian_directedLine_adj_eq {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) {k i j : Fin n}
    (hki : k.val ≤ i.val) (hij : j.val = i.val + 1) :
    contInfGramian (directedLineMatrix n w c) k i j =
        -(w i.val * (2 * (i.val - k.val : ℕ) + 1 : ℝ)) /
            (2 * c * ((i.val - k.val : ℕ) + 1 : ℝ)) *
          contInfGramian (directedLineMatrix n w c) k i i ∧
      contInfGramian (directedLineMatrix n w c) k i j =
        -(c / w i.val) * contInfGramian (directedLineMatrix n w c) k j j := by
  have hkj : k.val ≤ j.val := by omega
  rw [contInfGramian_directedLine_apply hw hc, contInfGramian_directedLine_apply hw hc,
    contInfGramian_directedLine_apply hw hc]
  simp only [hki, hkj, and_self, ↓reduceIte]
  have hpath : linePathProd w 0 j.val = linePathProd w 0 i.val * w i.val := by
    rw [hij, linePathProd_succ w (Nat.zero_le i.val)]
  set d : ℕ := i.val - k.val
  rw [hpath, show j.val - k.val = d + 1 by omega, show i.val + i.val - 2 * k.val = 2 * d by omega,
    show i.val + j.val - 2 * k.val = 2 * d + 1 by omega,
    show j.val + j.val - 2 * k.val = 2 * d + 2 by omega]
  have hc_ne : c ≠ 0 := ne_of_lt hc; have hw_i : w i.val ≠ 0 := hw i.val (by omega)
  have hpk : linePathProd w 0 k.val ≠ 0 := linePathProd_fin_ne_zero hw k
  have hfd : (Nat.factorial d : ℝ) ≠ 0 := by positivity
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · rw [Nat.factorial_succ (2 * d), Nat.factorial_succ d, pow_succ (-2 * c) (2 * d + 1)]
    push_cast; field_simp [hc_ne, hpk, hfd, hd1]
  · rw [Nat.factorial_succ (2 * d + 1), Nat.factorial_succ d, pow_succ (-2 * c) (2 * d + 2)]
    push_cast; field_simp [hc_ne, hw_i, hpk, hfd, hd1]; ring

/-- First-order nodal sensitivity integral under a single impulse at node `k` (all `i`). -/
theorem thm_line_impulse_continuous_node {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) (k i : Fin n)
    (x₀ : Fin n → ℝ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
        (deriv (fun u' : ℝ ↦ contImpulseState (directedLineMatrix n w c) k x₀ u' t i) u) ^ 2 =
      if i.val < k.val then 0
      else
        linePathProd w 0 i.val ^ 2 * (Nat.factorial (2 * (i.val - k.val)) : ℝ) /
          (linePathProd w 0 k.val ^ 2 * (Nat.factorial (i.val - k.val) : ℝ) ^ 2 *
            (-2 * c) ^ (2 * (i.val - k.val) + 1)) := by
  have hgram : ∫ t in Set.Ioi (0 : ℝ),
      (deriv (fun u' : ℝ ↦ contImpulseState (directedLineMatrix n w c) k x₀ u' t i) u) ^ 2 =
      contInfGramian (directedLineMatrix n w c) k i i := by
    simp_rw [deriv_contImpulseState_directedLine_apply, sq]
    exact (contInfGramian_apply (isHurwitzStable_directedLineMatrix n w hc) k i i).symm
  rw [hgram, contInfGramian_directedLine_apply hw hc]
  by_cases hik : i.val < k.val
  · simp [hik, not_le.mpr hik]
  · simp only [hik, not_lt.mp hik, and_self, ↓reduceIte,
      show i.val + i.val - 2 * k.val = 2 * (i.val - k.val) by omega]; ring

/-- First-order normalized edge-flow sensitivity integral under a single impulse at node `k` on
an adjacent edge `i → j` (`j = i + 1`). -/
theorem thm_line_impulse_continuous_edge {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) {k i j : Fin n}
    (hij : j.val = i.val + 1) (x₀ : Fin n → ℝ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
        (deriv (fun u' : ℝ ↦ contImpulseState (directedLineMatrix n w c) k x₀ u' t i -
          contImpulseState (directedLineMatrix n w c) k x₀ u' t j) u) ^ 2 =
      if j.val < k.val then 0
      else if j.val = k.val then -(1 / (2 * c))
      else
        (1 + w i.val * (2 * (i.val - k.val : ℕ) + 1 : ℝ) * (2 * c + w i.val) /
            (2 * c ^ 2 * ((i.val - k.val : ℕ) + 1 : ℝ))) *
          contInfGramian (directedLineMatrix n w c) k i i := by
  have hA := isHurwitzStable_directedLineMatrix n w hc
  have hii := integrableOn_exp_entry_mul_of_isHurwitzStable hA k i i
  have hjj := integrableOn_exp_entry_mul_of_isHurwitzStable hA k j j
  have hij' := integrableOn_exp_entry_mul_of_isHurwitzStable hA k i j
  let e : Fin n → ℝ → ℝ := fun r t ↦ NormedSpace.exp (t • directedLineMatrix n w c) r k
  have hexp : ∀ t, (deriv (fun u' : ℝ ↦
      contImpulseState (directedLineMatrix n w c) k x₀ u' t i -
        contImpulseState (directedLineMatrix n w c) k x₀ u' t j) u) ^ 2 =
      e i t * e i t + e j t * e j t - 2 * (e i t * e j t) := fun t ↦ by
    rw [((hasDerivAt_contImpulseState_directedLine n w c k i x₀ u t).fun_sub
      (hasDerivAt_contImpulseState_directedLine n w c k j x₀ u t)).deriv]
    dsimp only [e]; ring
  have hcomb :
      ∫ t in Set.Ioi (0 : ℝ),
          (deriv (fun u' : ℝ ↦ contImpulseState (directedLineMatrix n w c) k x₀ u' t i -
            contImpulseState (directedLineMatrix n w c) k x₀ u' t j) u) ^ 2 =
        contInfGramian (directedLineMatrix n w c) k i i +
          contInfGramian (directedLineMatrix n w c) k j j -
          2 * contInfGramian (directedLineMatrix n w c) k i j := by
    simp_rw [hexp]
    calc
      ∫ t in Set.Ioi (0 : ℝ), (e i t * e i t + e j t * e j t - 2 * (e i t * e j t))
          = (∫ t in Set.Ioi (0 : ℝ), (e i t * e i t + e j t * e j t)) -
              ∫ t in Set.Ioi (0 : ℝ), 2 * (e i t * e j t) :=
            integral_sub (hii.add hjj) (hij'.const_mul 2)
      _ = (∫ t in Set.Ioi (0 : ℝ), e i t * e i t) + (∫ t in Set.Ioi (0 : ℝ), e j t * e j t) -
            2 * ∫ t in Set.Ioi (0 : ℝ), e i t * e j t := by
          rw [integral_add hii hjj, integral_const_mul]
      _ = _ := by
          dsimp only [e]; rw [← contInfGramian_apply hA k i i, ← contInfGramian_apply hA k j j,
            ← contInfGramian_apply hA k i j]
  rw [hcomb]
  by_cases hjk : j.val < k.val
  · simp [hjk, contInfGramian_directedLine_apply hw hc, show ¬ k.val ≤ i.val by omega,
      show ¬ k.val ≤ j.val by omega]
  · simp only [hjk, ↓reduceIte]
    by_cases hjeq : j.val = k.val
    · have hpk : linePathProd w 0 k.val ≠ 0 := linePathProd_fin_ne_zero hw k
      have hk : j = k := Fin.ext hjeq; subst hk; have hki : ¬ j.val ≤ i.val := by omega
      simp only [↓reduceIte, contInfGramian_directedLine_apply hw hc, hki, le_rfl, and_self,
        false_and, Nat.sub_self, show j.val + j.val - 2 * j.val = 0 by omega, Nat.factorial_zero,
        Nat.cast_one, zero_add, pow_one, mul_one, mul_zero, sub_zero]
      rw [← sq]; have hc_ne : c ≠ 0 := ne_of_lt hc; field_simp [hpk, hc_ne]
    · have hki : k.val ≤ i.val := by omega
      simp only [hjeq, ↓reduceIte]
      rcases contInfGramian_directedLine_adj_eq hw hc hki hij with ⟨h1, h2⟩
      have hc_ne : c ≠ 0 := ne_of_lt hc; have hw_i : w i.val ≠ 0 := hw i.val (by omega)
      have hjj_eq : contInfGramian (directedLineMatrix n w c) k j j =
          -(w i.val / c) * contInfGramian (directedLineMatrix n w c) k i j := by
        rw [h2]; field_simp [hc_ne, hw_i]
      rw [hjj_eq, h1]; have hd1 : ((i.val - k.val : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hc_ne, hd1]; ring

/-- First-order `normEdgeFlow` sensitivity integral under a single impulse at node `k` on an
adjacent edge `i → j` (`j = i + 1`). -/
theorem thm_line_impulse_continuous_normEdgeFlow {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) {k i j : Fin n}
    (hij : j.val = i.val + 1) (x₀ : Fin n → ℝ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
        (deriv (fun u' : ℝ ↦
          normEdgeFlow i j (contImpulseState (directedLineMatrix n w c) k x₀ u' t)) u) ^ 2 =
      if j.val < k.val then 0
      else if j.val = k.val then -(1 / (2 * c))
      else
        (1 + w i.val * (2 * (i.val - k.val : ℕ) + 1 : ℝ) * (2 * c + w i.val) /
            (2 * c ^ 2 * ((i.val - k.val : ℕ) + 1 : ℝ))) *
          contInfGramian (directedLineMatrix n w c) k i i := by
  simp_rw [normEdgeFlow_def]; exact thm_line_impulse_continuous_edge hw hc hij x₀ u

/-- First-order `contImpulseFlow` sensitivity integral with coefficient `α` under a single
impulse at node `k` on an adjacent edge `i → j` (`j = i + 1`). -/
theorem thm_line_impulse_continuous_edgeFlow {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) (α : ℝ) {k i j : Fin n}
    (hij : j.val = i.val + 1) (x₀ : Fin n → ℝ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
        (deriv (fun u' : ℝ ↦
          contImpulseFlow (directedLineMatrix n w c) α i j k x₀ u' t) u) ^ 2 =
      α ^ 2 *
        (if j.val < k.val then 0
        else if j.val = k.val then -(1 / (2 * c))
        else
          (1 + w i.val * (2 * (i.val - k.val : ℕ) + 1 : ℝ) * (2 * c + w i.val) /
              (2 * c ^ 2 * ((i.val - k.val : ℕ) + 1 : ℝ))) *
            contInfGramian (directedLineMatrix n w c) k i i) := by
  simp_rw [contImpulseFlow_def]
  rw [deriv_edgeFlow_sq_eq (f := fun u' t ↦ contImpulseState (directedLineMatrix n w c) k x₀ u' t)
    α i j u fun t ↦ ⟨(hasDerivAt_contImpulseState_directedLine n w c k i x₀ u t).differentiableAt,
      (hasDerivAt_contImpulseState_directedLine n w c k j x₀ u t).differentiableAt⟩,
    thm_line_impulse_continuous_edge hw hc hij x₀ u]

/-- Normalized `1 / α²` form of `thm_line_impulse_continuous_edgeFlow` for `α ≠ 0`. -/
theorem thm_line_impulse_continuous_edgeFlow_div {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) {α : ℝ} (hα : α ≠ 0)
    {k i j : Fin n} (hij : j.val = i.val + 1) (x₀ : Fin n → ℝ) (u : ℝ) :
    (1 / α ^ 2) * ∫ t in Set.Ioi (0 : ℝ),
        (deriv (fun u' : ℝ ↦
          contImpulseFlow (directedLineMatrix n w c) α i j k x₀ u' t) u) ^ 2 =
      if j.val < k.val then 0
      else if j.val = k.val then -(1 / (2 * c))
      else
        (1 + w i.val * (2 * (i.val - k.val : ℕ) + 1 : ℝ) * (2 * c + w i.val) /
            (2 * c ^ 2 * ((i.val - k.val : ℕ) + 1 : ℝ))) *
          contInfGramian (directedLineMatrix n w c) k i i := by
  rw [thm_line_impulse_continuous_edgeFlow hw hc α hij x₀ u]; field_simp [hα]

end ContinuousLineImpulse

/-! ### First-order impulse-train vulnerability on continuous-time directed line networks -/

section ContinuousLineImpulseTrain

/-- Exact derivative of `contImpulseTrainState` on `directedLineMatrix n w c` wrt `u`. -/
theorem hasDerivAt_contImpulseTrainState_directedLine (n : ℕ) (w : ℕ → ℝ) (c : ℝ)
    (k i : Fin n) (x₀ : Fin n → ℝ) (N : ℕ) (τ u t : ℝ) :
    HasDerivAt
      (fun u' : ℝ ↦ contImpulseTrainState (directedLineMatrix n w c) k x₀ N τ u' t i)
      (∑ p ∈ Finset.range (N + 1),
        if (p : ℝ) * τ ≤ t then
          NormedSpace.exp ((t - (p : ℝ) * τ) • directedLineMatrix n w c) i k else 0) u := by
  have heq :
      (fun u' : ℝ ↦ contImpulseTrainState (directedLineMatrix n w c) k x₀ N τ u' t i) =
        fun u' : ℝ ↦ (NormedSpace.exp (t • directedLineMatrix n w c) *ᵥ x₀) i +
          u' * ∑ p ∈ Finset.range (N + 1),
            if (p : ℝ) * τ ≤ t then
              NormedSpace.exp ((t - (p : ℝ) * τ) • directedLineMatrix n w c) i k else 0 := by
    funext u'; rw [contImpulseTrainState_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
  rw [heq]; simpa using (hasDerivAt_const u
    ((NormedSpace.exp (t • directedLineMatrix n w c) *ᵥ x₀) i)).fun_add
    ((hasDerivAt_id u).mul_const _)

/-- First-order sensitivity `∂x_i / ∂u` of `contImpulseTrainState` on `directedLineMatrix`. -/
@[simp]
theorem deriv_contImpulseTrainState_directedLine_apply (n : ℕ) (w : ℕ → ℝ) (c : ℝ)
    (k i : Fin n) (x₀ : Fin n → ℝ) (N : ℕ) (τ u t : ℝ) :
    deriv (fun u' : ℝ ↦ contImpulseTrainState (directedLineMatrix n w c) k x₀ N τ u' t i) u =
      ∑ p ∈ Finset.range (N + 1),
        if (p : ℝ) * τ ≤ t then
          NormedSpace.exp ((t - (p : ℝ) * τ) • directedLineMatrix n w c) i k else 0 :=
  (hasDerivAt_contImpulseTrainState_directedLine n w c k i x₀ N τ u t).deriv

/-- Exact derivative of `contImpulseTrainFlow` on `directedLineMatrix n w c` wrt `u`. -/
theorem hasDerivAt_contImpulseTrainFlow_directedLine (n : ℕ) (w : ℕ → ℝ) (c α : ℝ)
    (i j k : Fin n) (x₀ : Fin n → ℝ) (N : ℕ) (τ u t : ℝ) :
    HasDerivAt
      (fun u' : ℝ ↦ contImpulseTrainFlow (directedLineMatrix n w c) α i j k x₀ N τ u' t)
      (α * ((∑ p ∈ Finset.range (N + 1),
          if (p : ℝ) * τ ≤ t then
            NormedSpace.exp ((t - (p : ℝ) * τ) • directedLineMatrix n w c) i k else 0) -
        ∑ p ∈ Finset.range (N + 1),
          if (p : ℝ) * τ ≤ t then
            NormedSpace.exp ((t - (p : ℝ) * τ) • directedLineMatrix n w c) j k else 0)) u := by
  have hi := hasDerivAt_contImpulseTrainState_directedLine n w c k i x₀ N τ u t
  have hj := hasDerivAt_contImpulseTrainState_directedLine n w c k j x₀ N τ u t
  exact ((hi.fun_sub hj).const_mul α).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u' ↦ by
      dsimp only; rw [contImpulseTrainFlow_def, edgeFlow_def])

/-- First-order sensitivity `∂F_{ij} / ∂u` of `contImpulseTrainFlow` on `directedLineMatrix`. -/
@[simp]
theorem deriv_contImpulseTrainFlow_directedLine (n : ℕ) (w : ℕ → ℝ) (c α : ℝ)
    (i j k : Fin n) (x₀ : Fin n → ℝ) (N : ℕ) (τ u t : ℝ) :
    deriv (fun u' : ℝ ↦
        contImpulseTrainFlow (directedLineMatrix n w c) α i j k x₀ N τ u' t) u =
      α * ((∑ p ∈ Finset.range (N + 1),
          if (p : ℝ) * τ ≤ t then
            NormedSpace.exp ((t - (p : ℝ) * τ) • directedLineMatrix n w c) i k else 0) -
        ∑ p ∈ Finset.range (N + 1),
          if (p : ℝ) * τ ≤ t then
            NormedSpace.exp ((t - (p : ℝ) * τ) • directedLineMatrix n w c) j k else 0) :=
  (hasDerivAt_contImpulseTrainFlow_directedLine n w c α i j k x₀ N τ u t).deriv

private lemma sum_ite_mul_le_eq_of_mem_Ioo {N q : ℕ} (hq : q ≤ N) {τ t : ℝ} (hτ : 0 < τ)
    (ht : t ∈ Set.Ioo ((q : ℝ) * τ) (((q + 1 : ℕ) : ℝ) * τ)) (f : ℕ → ℝ) :
    (∑ p ∈ Finset.range (N + 1), if (p : ℝ) * τ ≤ t then f p else 0) =
      ∑ p ∈ Finset.range (q + 1), f p := by
  rw [← Finset.sum_subset (Finset.range_mono (by omega : q + 1 ≤ N + 1))]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpq : (p : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    simp only [le_trans (mul_le_mul_of_nonneg_right hpq hτ.le) ht.1.le, ↓reduceIte]
  · intro p _ hp
    have hqp : ((q + 1 : ℕ) : ℝ) ≤ (p : ℝ) :=
      Nat.cast_le.mpr (by simpa [Finset.mem_range] using hp)
    have hgt : t < (p : ℝ) * τ := lt_of_lt_of_le ht.2 (mul_le_mul_of_nonneg_right hqp hτ.le)
    simp only [not_le.mpr hgt, ↓reduceIte]

private lemma sum_ite_mul_le_eq_of_mem_Ioi (N : ℕ) {τ t : ℝ} (hτ : 0 ≤ τ)
    (ht : t ∈ Set.Ioi ((N : ℝ) * τ)) (f : ℕ → ℝ) :
    (∑ p ∈ Finset.range (N + 1), if (p : ℝ) * τ ≤ t then f p else 0) =
      ∑ p ∈ Finset.range (N + 1), f p := by
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpN : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
  simp only [le_trans (mul_le_mul_of_nonneg_right hpN hτ) (le_of_lt ht), ↓reduceIte]

private theorem sum_exp_shift_eq_phi_transpose_mul_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ) (q : ℕ) (θ : ℝ) :
    (∑ p ∈ Finset.range (q + 1), NormedSpace.exp ((((q : ℝ) * τ + θ) - (p : ℝ) * τ) • A)) =
      (contStepPhi A τ q)ᵀ * NormedSpace.exp (θ • A) := by
  have hterm : ∀ p ∈ Finset.range (q + 1),
      NormedSpace.exp ((((q : ℝ) * τ + θ) - (p : ℝ) * τ) • A) =
        NormedSpace.exp ((((q - p : ℕ) : ℝ) * τ) • A) * NormedSpace.exp (θ • A) := fun p hp ↦ by
    have hpq : p ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [show (((q : ℝ) * τ + θ) - (p : ℝ) * τ) • A = (((q - p : ℕ) : ℝ) * τ) • A + θ • A by
      rw [← add_smul, Nat.cast_sub hpq]; congr 1; ring]
    exact Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy, smul_smul, mul_comm])
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, transpose_contStepPhi]
  congr 1; simpa [Nat.add_sub_cancel] using
    (Finset.sum_range_reflect (fun p ↦ NormedSpace.exp (((p : ℝ) * τ) • A)) (q + 1))

private noncomputable def contTrainIntegrand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : ℕ) (τ : ℝ) (k : Fin n) (v : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ s : Fin n, v s * ∑ p ∈ Finset.range (N + 1),
    if (p : ℝ) * τ ≤ t then NormedSpace.exp ((t - (p : ℝ) * τ) • A) s k else 0) ^ 2

private noncomputable def contTrainSegment {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : ℕ) (τ : ℝ) (k : Fin n) (v : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ s : Fin n, v s *
    ∑ p ∈ Finset.range (q + 1), NormedSpace.exp ((t - (p : ℝ) * τ) • A) s k) ^ 2

private lemma contTrainIntegrand_eq_Ioo {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {N q : ℕ} (hq : q ≤ N) {τ t : ℝ} (hτ : 0 < τ)
    (ht : t ∈ Set.Ioo ((q : ℝ) * τ) (((q + 1 : ℕ) : ℝ) * τ)) (k : Fin n) (v : Fin n → ℝ) :
    contTrainIntegrand A N τ k v t = contTrainSegment A q τ k v t := by
  rw [contTrainIntegrand, contTrainSegment]
  exact congrArg (· ^ 2) (Finset.sum_congr rfl fun s _ ↦
    congrArg (v s * ·) (sum_ite_mul_le_eq_of_mem_Ioo hq hτ ht _))

private lemma contTrainIntegrand_eq_Ioi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : ℕ) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Set.Ioi ((N : ℝ) * τ))
    (k : Fin n) (v : Fin n → ℝ) :
    contTrainIntegrand A N τ k v t = contTrainSegment A N τ k v t := by
  rw [contTrainIntegrand, contTrainSegment]
  exact congrArg (· ^ 2) (Finset.sum_congr rfl fun s _ ↦
    congrArg (v s * ·) (sum_ite_mul_le_eq_of_mem_Ioi N hτ ht _))

private theorem impulseTrain_inner_sq_expand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (k : Fin n) (q : ℕ) (v : Fin n → ℝ) (θ : ℝ) :
    contTrainSegment A q τ k v ((q : ℝ) * τ + θ) =
      ∑ f : Fin n, ∑ g : Fin n, ((contStepPhi A τ q *ᵥ v) f * (contStepPhi A τ q *ᵥ v) g) *
        (NormedSpace.exp (θ • A) f k * NormedSpace.exp (θ • A) g k) := by
  rw [contTrainSegment]
  have hlin : (∑ s : Fin n, v s * ∑ p ∈ Finset.range (q + 1),
      NormedSpace.exp ((((q : ℝ) * τ + θ) - (p : ℝ) * τ) • A) s k) =
      ∑ f : Fin n, (contStepPhi A τ q *ᵥ v) f * NormedSpace.exp (θ • A) f k := by
    have hsum_eq : ∀ s : Fin n, (∑ p ∈ Finset.range (q + 1),
        NormedSpace.exp ((((q : ℝ) * τ + θ) - (p : ℝ) * τ) • A) s k) =
        ∑ f : Fin n, (contStepPhi A τ q) f s * NormedSpace.exp (θ • A) f k := fun s ↦ by
      have h := congrFun (congrFun (sum_exp_shift_eq_phi_transpose_mul_exp A τ q θ) s) k
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply] using h
    simp_rw [hsum_eq, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_; ring

private theorem inner_phi_sq_integral_finite {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ) (hτ : 0 < τ) (k : Fin n) (q : ℕ) (v : Fin n → ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) τ, contTrainSegment A q τ k v ((q : ℝ) * τ + θ) =
      ∑ f : Fin n, ∑ g : Fin n,
        (contStepPhi A τ q *ᵥ v) f * (contStepPhi A τ q *ᵥ v) g * contGramian A k τ f g := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.le]
  simp_rw [impulseTrain_inner_sq_expand]; rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun g _ ↦ by
        rw [intervalIntegral.integral_const_mul, contGramian_apply]
    · exact fun g _ ↦ (continuous_const.mul ((continuous_exp_smul_entry A f k).mul
        (continuous_exp_smul_entry A g k))).intervalIntegrable (μ := volume) 0 τ
  · exact fun f _ ↦ (continuous_finsetSum Finset.univ fun g _ ↦ continuous_const.mul
      ((continuous_exp_smul_entry A f k).mul
        (continuous_exp_smul_entry A g k))).intervalIntegrable (μ := volume) 0 τ

private theorem inner_phi_sq_integral_inf {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (τ : ℝ) (k : Fin n) (N : ℕ) (v : Fin n → ℝ) :
    ∫ θ in Set.Ioi (0 : ℝ), contTrainSegment A N τ k v ((N : ℝ) * τ + θ) =
      ∑ f : Fin n, ∑ g : Fin n,
        (contStepPhi A τ N *ᵥ v) f * (contStepPhi A τ N *ᵥ v) g * contInfGramian A k f g := by
  simp_rw [impulseTrain_inner_sq_expand]; rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun g _ ↦ by rw [integral_const_mul, contInfGramian_apply hA]
    · exact fun g _ ↦ (integrableOn_exp_entry_mul_of_isHurwitzStable hA k f g).const_mul _
  · exact fun f _ ↦ integrable_finsetSum _ fun g _ ↦
      (integrableOn_exp_entry_mul_of_isHurwitzStable hA k f g).const_mul _

private theorem integrableOn_Ioc_impulseTrain_linear {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {τ : ℝ} (hτ : 0 < τ) (N q : ℕ) (hq : q ≤ N) (k : Fin n) (v : Fin n → ℝ) :
    IntegrableOn (contTrainIntegrand A N τ k v)
      (Set.Ioc ((q : ℝ) * τ) (((q + 1 : ℕ) : ℝ) * τ)) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hcont : Continuous (contTrainSegment A q τ k v) := Continuous.pow
    (continuous_finsetSum Finset.univ fun s _ ↦ continuous_const.mul
      (continuous_finsetSum (Finset.range (q + 1)) fun p _ ↦
        (continuous_exp_smul_entry A s k).comp (continuous_id.sub continuous_const))) 2
  have hint := (hcont.integrableOn_Icc (μ := volume) (a := (q : ℝ) * τ)
    (b := ((q + 1 : ℕ) : ℝ) * τ)).mono_set Set.Ioo_subset_Icc_self
  exact hint.congr_fun (fun t ht ↦ (contTrainIntegrand_eq_Ioo A hq hτ ht k v).symm)
    measurableSet_Ioo

private theorem integrableOn_Ioi_impulseTrain_tail {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) {τ : ℝ} (hτ : 0 < τ) (N : ℕ) (k : Fin n) (v : Fin n → ℝ) :
    IntegrableOn (contTrainIntegrand A N τ k v) (Set.Ioi ((N : ℝ) * τ)) := by
  have hshift : IntegrableOn (fun θ : ℝ ↦ contTrainSegment A N τ k v ((N : ℝ) * τ + θ))
      (Set.Ioi (0 : ℝ)) := by
    simp_rw [impulseTrain_inner_sq_expand]
    exact integrable_finsetSum _ fun f _ ↦ integrable_finsetSum _ fun g _ ↦
      (integrableOn_exp_entry_mul_of_isHurwitzStable hA k f g).const_mul _
  have h := (measurePreserving_add_left volume ((N : ℝ) * τ)).integrableOn_image
    (measurableEmbedding_addLeft ((N : ℝ) * τ)) (s := Set.Ioi (0 : ℝ))
    (f := contTrainSegment A N τ k v)
  rw [Set.image_const_add_Ioi, add_zero] at h
  exact (h.mpr hshift).congr_fun (fun t ht ↦ (contTrainIntegrand_eq_Ioi A N hτ.le ht k v).symm)
    measurableSet_Ioi

private theorem integral_Ioi_impulseTrain_linear {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) {τ : ℝ} (hτ : 0 < τ) (N : ℕ) (k : Fin n) (v : Fin n → ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), contTrainIntegrand A N τ k v t =
      (∑ q ∈ Finset.range N, ∑ f : Fin n, ∑ g : Fin n,
          (contStepPhi A τ q *ᵥ v) f * (contStepPhi A τ q *ᵥ v) g * contGramian A k τ f g) +
        ∑ f : Fin n, ∑ g : Fin n,
          (contStepPhi A τ N *ᵥ v) f * (contStepPhi A τ N *ᵥ v) g * contInfGramian A k f g := by
  have hsplit : ∀ m : ℕ, m ≤ N →
      IntegrableOn (contTrainIntegrand A N τ k v) (Set.Ioc 0 ((m : ℝ) * τ)) ∧
        ∫ t in Set.Ioc (0 : ℝ) ((m : ℝ) * τ), contTrainIntegrand A N τ k v t =
          ∑ q ∈ Finset.range m, ∑ f : Fin n, ∑ g : Fin n,
            (contStepPhi A τ q *ᵥ v) f * (contStepPhi A τ q *ᵥ v) g * contGramian A k τ f g := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; rcases ih (Nat.le_of_succ_le hm) with ⟨hint_m, hval_m⟩
      have hstep_int := integrableOn_Ioc_impulseTrain_linear A hτ N m (Nat.le_of_succ_le hm) k v
      have hunion := Set.Ioc_union_Ioc_eq_Ioc (mul_nonneg (Nat.cast_nonneg m) hτ.le)
        (show (m : ℝ) * τ ≤ ((m + 1 : ℕ) : ℝ) * τ by push_cast; nlinarith)
      have hshift := (measurePreserving_add_left volume ((m : ℝ) * τ)).setIntegral_image_emb
        (measurableEmbedding_addLeft ((m : ℝ) * τ)) (contTrainSegment A m τ k v) (Set.Ioo 0 τ)
      rw [Set.image_const_add_Ioo, add_zero,
        show (m : ℝ) * τ + τ = ((m + 1 : ℕ) : ℝ) * τ by push_cast; ring] at hshift
      have hstep_val :
          ∫ t in Set.Ioc ((m : ℝ) * τ) (((m + 1 : ℕ) : ℝ) * τ), contTrainIntegrand A N τ k v t =
            ∑ f : Fin n, ∑ g : Fin n,
              (contStepPhi A τ m *ᵥ v) f * (contStepPhi A τ m *ᵥ v) g *
                contGramian A k τ f g := by
        rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo
            fun t ht ↦ contTrainIntegrand_eq_Ioo A (Nat.le_of_succ_le hm) hτ ht k v,
          hshift, inner_phi_sq_integral_finite A τ hτ k m v]
      refine ⟨hunion ▸ hint_m.union hstep_int, ?_⟩
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_m
          hstep_int, hval_m, hstep_val, Finset.sum_range_succ]
  rcases hsplit N le_rfl with ⟨hint_N, hval_N⟩
  have hshift_tail := (measurePreserving_add_left volume ((N : ℝ) * τ)).setIntegral_image_emb
    (measurableEmbedding_addLeft ((N : ℝ) * τ)) (contTrainSegment A N τ k v) (Set.Ioi 0)
  rw [Set.image_const_add_Ioi, add_zero] at hshift_tail
  have hunion : Set.Ioc (0 : ℝ) ((N : ℝ) * τ) ∪ Set.Ioi ((N : ℝ) * τ) = Set.Ioi 0 :=
    Set.Ioc_union_Ioi_eq_Ioi (mul_nonneg (Nat.cast_nonneg N) hτ.le)
  rw [← hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_N
      (integrableOn_Ioi_impulseTrain_tail hA hτ N k v),
    setIntegral_congr_fun measurableSet_Ioi
      fun t ht ↦ contTrainIntegrand_eq_Ioi A N hτ.le ht k v,
    hshift_tail, inner_phi_sq_integral_inf hA τ k N v, hval_N]

private theorem sum_restrict_Icc_gramian {n : ℕ} (k m : Fin n) (u : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (hu : ∀ s : Fin n, m.val < s.val → u s = 0)
    (hG : ∀ f g : Fin n, ¬ (k.val ≤ f.val ∧ k.val ≤ g.val) → G f g = 0) :
    (∑ f : Fin n, ∑ g : Fin n, u f * u g * G f g) =
      ∑ f ∈ Finset.Icc k m, ∑ g ∈ Finset.Icc k m, u f * u g * G f g := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Icc k m))]
  · refine Finset.sum_congr rfl fun f _ ↦
      (Finset.sum_subset (Finset.subset_univ (Finset.Icc k m)) fun g _ hg ↦ ?_).symm
    simp only [Finset.mem_Icc, Fin.le_def, not_and_or, not_le] at hg
    rcases hg with hgk | hmg
    · rw [hG f g (by omega), mul_zero]
    · rw [hu g hmg, mul_zero, zero_mul]
  · intro f _ hf; refine Finset.sum_eq_zero fun g _ ↦ ?_
    simp only [Finset.mem_Icc, Fin.le_def, not_and_or, not_le] at hf
    rcases hf with hfk | hmf
    · rw [hG f g (by omega), mul_zero]
    · rw [hu f hmf, zero_mul, zero_mul]

private theorem thm_line_impulse_train_Icc_aux {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) {τ : ℝ} (hτ : 0 < τ)
    (N : ℕ) (k m : Fin n) (v : Fin n → ℝ)
    (hv : ∀ q (s : Fin n), m.val < s.val →
      (contStepPhi (directedLineMatrix n w c) τ q *ᵥ v) s = 0) :
    ∫ t in Set.Ioi (0 : ℝ), contTrainIntegrand (directedLineMatrix n w c) N τ k v t =
      if m.val < k.val then 0
      else
        (∑ q ∈ Finset.range N, ∑ f ∈ Finset.Icc k m, ∑ g ∈ Finset.Icc k m,
            (contStepPhi (directedLineMatrix n w c) τ q *ᵥ v) f *
              (contStepPhi (directedLineMatrix n w c) τ q *ᵥ v) g *
              contGramian (directedLineMatrix n w c) k τ f g) +
          ∑ f ∈ Finset.Icc k m, ∑ g ∈ Finset.Icc k m,
            (contStepPhi (directedLineMatrix n w c) τ N *ᵥ v) f *
              (contStepPhi (directedLineMatrix n w c) τ N *ᵥ v) g *
              contInfGramian (directedLineMatrix n w c) k f g := by
  rw [integral_Ioi_impulseTrain_linear (isHurwitzStable_directedLineMatrix n w hc) hτ N k v]
  have hP0 : ∀ f g : Fin n, ¬ (k.val ≤ f.val ∧ k.val ≤ g.val) →
      contGramian (directedLineMatrix n w c) k τ f g = 0 := fun f g h ↦ by
    rw [contGramian_directedLine_apply hw hc, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
  have hW0 : ∀ f g : Fin n, ¬ (k.val ≤ f.val ∧ k.val ≤ g.val) →
      contInfGramian (directedLineMatrix n w c) k f g = 0 := fun f g h ↦ by
    rw [contInfGramian_directedLine_apply hw hc, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
  simp_rw [sum_restrict_Icc_gramian k m _ _ (hv _) hP0,
    sum_restrict_Icc_gramian k m _ _ (hv N) hW0]
  split_ifs with hmk
  · have hempty : Finset.Icc k m = ∅ := by
      ext x; simp only [Finset.mem_Icc, Fin.le_def, Finset.notMem_empty, iff_false]; omega
    simp [hempty]
  · rfl

/-- First-order nodal sensitivity integral under a uniform impulse train at node `k`
(repaired grouping with `W^k` outside `∑ q ∈ range N`). -/
theorem thm_line_impulse_train_continuous_node {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) {τ : ℝ} (hτ : 0 < τ)
    (N : ℕ) (k i : Fin n) (x₀ : Fin n → ℝ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
        (deriv (fun u' : ℝ ↦
          contImpulseTrainState (directedLineMatrix n w c) k x₀ N τ u' t i) u) ^ 2 =
      if i.val < k.val then 0
      else
        (∑ q ∈ Finset.range N, ∑ f ∈ Finset.Icc k i, ∑ g ∈ Finset.Icc k i,
            (contStepPhi (directedLineMatrix n w c) τ q *ᵥ Pi.single i 1) f *
              (contStepPhi (directedLineMatrix n w c) τ q *ᵥ Pi.single i 1) g *
              contGramian (directedLineMatrix n w c) k τ f g) +
          ∑ f ∈ Finset.Icc k i, ∑ g ∈ Finset.Icc k i,
            (contStepPhi (directedLineMatrix n w c) τ N *ᵥ Pi.single i 1) f *
              (contStepPhi (directedLineMatrix n w c) τ N *ᵥ Pi.single i 1) g *
              contInfGramian (directedLineMatrix n w c) k f g := by
  have hlin : (fun t : ℝ ↦ (deriv (fun u' : ℝ ↦
      contImpulseTrainState (directedLineMatrix n w c) k x₀ N τ u' t i) u) ^ 2) =
      contTrainIntegrand (directedLineMatrix n w c) N τ k (Pi.single i 1) := by
    funext t; rw [deriv_contImpulseTrainState_directedLine_apply, contTrainIntegrand]
    congr 1; rw [Finset.sum_eq_single i]; · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · simp
  rw [hlin]; refine thm_line_impulse_train_Icc_aux hw hc hτ N k i (Pi.single i 1) fun q s hs ↦ ?_
  rw [contStepPhi_directedLine_mulVec_single hw]; simp [not_le.mpr hs]

/-- First-order normalized edge-flow sensitivity integral under a uniform impulse train at node
`k` on `i → j` (`j = i + 1`) (repaired grouping with `W^k` outside `∑ q ∈ range N`). -/
theorem thm_line_impulse_train_continuous_edge {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) {τ : ℝ} (hτ : 0 < τ)
    (N : ℕ) {k i j : Fin n} (hij : j.val = i.val + 1) (x₀ : Fin n → ℝ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
        (deriv (fun u' : ℝ ↦
          contImpulseTrainState (directedLineMatrix n w c) k x₀ N τ u' t i -
            contImpulseTrainState (directedLineMatrix n w c) k x₀ N τ u' t j) u) ^ 2 =
      if j.val < k.val then 0
      else
        (∑ q ∈ Finset.range N, ∑ f ∈ Finset.Icc k j, ∑ g ∈ Finset.Icc k j,
            contLineMu n w c τ q i j f * contLineMu n w c τ q i j g *
              contGramian (directedLineMatrix n w c) k τ f g) +
          ∑ f ∈ Finset.Icc k j, ∑ g ∈ Finset.Icc k j,
            contLineMu n w c τ N i j f * contLineMu n w c τ N i j g *
              contInfGramian (directedLineMatrix n w c) k f g := by
  let v : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
  have hlin : (fun t : ℝ ↦ (deriv (fun u' : ℝ ↦
      contImpulseTrainState (directedLineMatrix n w c) k x₀ N τ u' t i -
        contImpulseTrainState (directedLineMatrix n w c) k x₀ N τ u' t j) u) ^ 2) =
      contTrainIntegrand (directedLineMatrix n w c) N τ k v := by
    funext t
    rw [((hasDerivAt_contImpulseTrainState_directedLine n w c k i x₀ N τ u t).fun_sub
      (hasDerivAt_contImpulseTrainState_directedLine n w c k j x₀ N τ u t)).deriv,
      contTrainIntegrand]
    congr 1; simp only [v, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; congr 1
    · rw [Finset.sum_eq_single i]; · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · simp
    · rw [Finset.sum_eq_single j]; · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · simp
  have hphi_v : ∀ q : ℕ,
      contStepPhi (directedLineMatrix n w c) τ q *ᵥ v = contLineMu n w c τ q i j := fun q ↦ by
    simp [v, contLineMu_def, Matrix.mulVec_sub]
  rw [hlin]
  have haux := thm_line_impulse_train_Icc_aux hw hc hτ N k j v fun q s hs ↦ by
    rw [hphi_v, contLineMu_apply hw c τ q hij s]
    simp [show ¬ s.val ≤ i.val by omega, show s ≠ j from fun h ↦ by subst h; omega]
  simpa only [hphi_v] using haux

/-- First-order `normEdgeFlow` sensitivity integral under a uniform impulse train at node `k` on
an adjacent edge `i → j` (`j = i + 1`). -/
theorem thm_line_impulse_train_continuous_normEdgeFlow {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) {τ : ℝ} (hτ : 0 < τ)
    (N : ℕ) {k i j : Fin n} (hij : j.val = i.val + 1) (x₀ : Fin n → ℝ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
        (deriv (fun u' : ℝ ↦
          normEdgeFlow i j
            (contImpulseTrainState (directedLineMatrix n w c) k x₀ N τ u' t)) u) ^ 2 =
      if j.val < k.val then 0
      else
        (∑ q ∈ Finset.range N, ∑ f ∈ Finset.Icc k j, ∑ g ∈ Finset.Icc k j,
            contLineMu n w c τ q i j f * contLineMu n w c τ q i j g *
              contGramian (directedLineMatrix n w c) k τ f g) +
          ∑ f ∈ Finset.Icc k j, ∑ g ∈ Finset.Icc k j,
            contLineMu n w c τ N i j f * contLineMu n w c τ N i j g *
              contInfGramian (directedLineMatrix n w c) k f g := by
  simp_rw [normEdgeFlow_def]; exact thm_line_impulse_train_continuous_edge hw hc hτ N hij x₀ u

/-- First-order `contImpulseTrainFlow` sensitivity integral with coefficient `α` under a uniform
impulse train at node `k` on an adjacent edge `i → j` (`j = i + 1`). -/
theorem thm_line_impulse_train_continuous_edgeFlow {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) {τ : ℝ} (hτ : 0 < τ) (α : ℝ)
    (N : ℕ) {k i j : Fin n} (hij : j.val = i.val + 1) (x₀ : Fin n → ℝ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
        (deriv (fun u' : ℝ ↦
          contImpulseTrainFlow (directedLineMatrix n w c) α i j k x₀ N τ u' t) u) ^ 2 =
      α ^ 2 *
        (if j.val < k.val then 0
        else
          (∑ q ∈ Finset.range N, ∑ f ∈ Finset.Icc k j, ∑ g ∈ Finset.Icc k j,
              contLineMu n w c τ q i j f * contLineMu n w c τ q i j g *
                contGramian (directedLineMatrix n w c) k τ f g) +
            ∑ f ∈ Finset.Icc k j, ∑ g ∈ Finset.Icc k j,
              contLineMu n w c τ N i j f * contLineMu n w c τ N i j g *
                contInfGramian (directedLineMatrix n w c) k f g) := by
  simp_rw [contImpulseTrainFlow_def]
  rw [deriv_edgeFlow_sq_eq
    (f := fun u' t ↦ contImpulseTrainState (directedLineMatrix n w c) k x₀ N τ u' t)
    α i j u fun t ↦
      ⟨(hasDerivAt_contImpulseTrainState_directedLine n w c k i x₀ N τ u t).differentiableAt,
        (hasDerivAt_contImpulseTrainState_directedLine n w c k j x₀ N τ u t).differentiableAt⟩,
    thm_line_impulse_train_continuous_edge hw hc hτ N hij x₀ u]

/-- Normalized `1 / α²` form of `thm_line_impulse_train_continuous_edgeFlow` for `α ≠ 0`. -/
theorem thm_line_impulse_train_continuous_edgeFlow_div {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) {τ : ℝ} (hτ : 0 < τ)
    {α : ℝ} (hα : α ≠ 0) (N : ℕ) {k i j : Fin n} (hij : j.val = i.val + 1)
    (x₀ : Fin n → ℝ) (u : ℝ) :
    (1 / α ^ 2) * ∫ t in Set.Ioi (0 : ℝ),
        (deriv (fun u' : ℝ ↦
          contImpulseTrainFlow (directedLineMatrix n w c) α i j k x₀ N τ u' t) u) ^ 2 =
      if j.val < k.val then 0
      else
        (∑ q ∈ Finset.range N, ∑ f ∈ Finset.Icc k j, ∑ g ∈ Finset.Icc k j,
            contLineMu n w c τ q i j f * contLineMu n w c τ q i j g *
              contGramian (directedLineMatrix n w c) k τ f g) +
          ∑ f ∈ Finset.Icc k j, ∑ g ∈ Finset.Icc k j,
            contLineMu n w c τ N i j f * contLineMu n w c τ N i j g *
              contInfGramian (directedLineMatrix n w c) k f g := by
  rw [thm_line_impulse_train_continuous_edgeFlow hw hc hτ α N hij x₀ u]; field_simp [hα]

/-- Counterexample refuting the literal outer-summation grouping printed in the continuous-time
impulse-train nodal sensitivity formula on a 2-node directed line (`n = 2`, `w = 1`, `c = -1`,
`k = 0`, `i = 0`, `N = 2`, `τ = 1`). -/
theorem thm_line_impulse_train_continuous_paper_formula_counterexample :
    ∫ t in Set.Ioi (0 : ℝ),
        (deriv (fun u' : ℝ ↦
          contImpulseTrainState
            (directedLineMatrix 2 (fun _ ↦ 1) (-1)) 0 0 2 1 u' t 0) 0) ^ 2 ≠
      ∑ q ∈ Finset.range 2, ∑ f ∈ Finset.Icc (0 : Fin 2) 0, ∑ g ∈ Finset.Icc (0 : Fin 2) 0,
        ((contStepPhi (directedLineMatrix 2 (fun _ ↦ 1) (-1)) 1 q *ᵥ Pi.single 0 1) f *
            (contStepPhi (directedLineMatrix 2 (fun _ ↦ 1) (-1)) 1 q *ᵥ Pi.single 0 1) g *
            contGramian (directedLineMatrix 2 (fun _ ↦ 1) (-1)) 0 1 f g +
          (contStepPhi (directedLineMatrix 2 (fun _ ↦ 1) (-1)) 1 2 *ᵥ Pi.single 0 1) f *
            (contStepPhi (directedLineMatrix 2 (fun _ ↦ 1) (-1)) 1 2 *ᵥ Pi.single 0 1) g *
            contInfGramian (directedLineMatrix 2 (fun _ ↦ 1) (-1)) 0 f g) := by
  have hw : ∀ r, r + 1 < 2 → (fun _ : ℕ ↦ (1 : ℝ)) r ≠ 0 := fun _ _ ↦ one_ne_zero
  have hc : (-1 : ℝ) < 0 := by norm_num
  rw [thm_line_impulse_train_continuous_node hw hc zero_lt_one 2 0 0 0 0]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
  set A := directedLineMatrix 2 (fun _ ↦ 1) (-1)
  have hphi : 0 < (contStepPhi A 1 2 *ᵥ Pi.single (0 : Fin 2) 1) 0 := by
    rw [contStepPhi_directedLine_mulVec_single hw]
    simp only [Fin.val_zero, le_refl, ↓reduceIte, linePathProd_self, Nat.sub_self, pow_zero,
      mul_one, Nat.factorial_zero, Nat.cast_one, one_mul, div_one]
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.nonempty_range_add_one
  have hW : 0 < contInfGramian A 0 0 0 := by
    rw [contInfGramian_directedLine_apply hw hc]; norm_num
  have hpos : 0 < (contStepPhi A 1 2 *ᵥ Pi.single (0 : Fin 2) 1) 0 *
      (contStepPhi A 1 2 *ᵥ Pi.single (0 : Fin 2) 1) 0 * contInfGramian A 0 0 0 := by positivity
  linarith

end ContinuousLineImpulseTrain

/-! ### Continuous-time 7-node directed line impulse benchmark check -/

section SevenNodeContinuousCheck

/-- Exact symbolic continuous-time impulse vulnerability entry `γ_{12} = 0.133525 ≈ 0.13`
for input at node `1` (`k = 0`) on edge `1 → 2` (`0 → 1`) of the 7-node directed line network
with self-loop weight `c = -1` and edge weight `w 0 = 0.7`. -/
theorem sevenNodeCont_impulse_vm_0_edge01 {w : ℕ → ℝ} (hw : ∀ r, r + 1 < 7 → w r ≠ 0)
    (hw0 : w 0 = 7 / 10) (x₀ : Fin 7 → ℝ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
        (deriv (fun u' : ℝ ↦
          contImpulseFlow (directedLineMatrix 7 w (-1)) (w 0) 0 1 0 x₀ u' t) u) ^ 2 =
      133525 / 1000000 := by
  have hc : (-1 : ℝ) < 0 := by norm_num
  rw [thm_line_impulse_continuous_edgeFlow hw hc (w 0) (i := 0) (j := 1) (k := 0) rfl x₀ u]
  simp only [Fin.val_zero, Fin.val_one, Nat.not_lt_zero, ↓reduceIte, one_ne_zero, Nat.sub_zero,
    Nat.cast_zero, mul_zero, zero_add, mul_one, contInfGramian_directedLine_apply hw hc]
  norm_num [hw0, linePathProd_self]

end SevenNodeContinuousCheck

end Papers.arxiv_2609_06897
