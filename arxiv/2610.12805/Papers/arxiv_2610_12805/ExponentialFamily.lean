module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Yu Lin, "A Sklar-Type Decomposition for
   Positive Binary Distributions and a Gibbs Interpretation", arXiv:2610.12805 (v1),
   https://arxiv.org/abs/2610.12805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12805.Walsh

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Higher-Order Potentials and Exponential-Family Binary Tables

This module formalizes the higher-order potential $R(x) = \sum_{|S| \ge 2} J_S \chi_S(x)$,
the exponential-family parameterization $p_{R, h}(x) = \exp(R(x) + h \cdot x) / Z_R(h)$, the
log-partition function $A_R(h) = \log Z_R(h)$, and the bijection $P \leftrightarrow h$ for fixed
higher-order dependence structure (Section 4.2 of `arXiv:2610.12805v1`).

## Main declarations

* `Papers.«arxiv-2610.12805».HigherOrderSet`: subsets $S \subseteq \{0, \dots, N-1\}$ with
  $|S| \ge 2$.
* `Papers.«arxiv-2610.12805».interactionPotential`: higher-order potential
  $R(x) = \sum_{|S| \ge 2} J_S \chi_S(x)$.
* `Papers.«arxiv-2610.12805».partitionFn`, `Papers.«arxiv-2610.12805».gibbsTable`, and
  `Papers.«arxiv-2610.12805».logPartitionFn`: $Z_R(h)$, $p_{R, h}$, and $A_R(h) = \log Z_R(h)$.
* `Papers.«arxiv-2610.12805».walshCoeff_gibbsTable_higher`,
  `Papers.«arxiv-2610.12805».walshCoeff_gibbsTable_singleton`,
  `Papers.«arxiv-2610.12805».gibbsTable_injective`, and
  `Papers.«arxiv-2610.12805».eq_gibbsTable_of_higherOrder`: exact recovery of higher-order and
  one-body Walsh coefficients and the bijection $P \leftrightarrow h$ for fixed $R$.

## Source correspondence

* Section 4.2 (`subsec:sklar-Npartite`, `eq:R-def`, `eq:fixed-R-logp`, `eq:ph`, `eq:Zh`,
  `eq:log-partition`): exponential-family representation at fixed higher-order dependence.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_12805

open scoped BigOperators

/-- Type of subsets $S \subseteq \{0, \dots, N-1\}$ of cardinality $|S| \ge 2$ indexing
higher-order interactions. -/
abbrev HigherOrderSet (N : ℕ) : Type := {S : Finset (Fin N) // 2 ≤ S.card}

/-- Higher-order interaction potential $R(x) = \sum_{|S| \ge 2} J_S \chi_S(x)$. -/
def interactionPotential {N : ℕ} (J : HigherOrderSet N → ℝ) (x : BinaryConfig N) : ℝ :=
  ∑ S : HigherOrderSet N, J S * walshChar S.1 x

theorem interactionPotential_def {N : ℕ} (J : HigherOrderSet N → ℝ) (x : BinaryConfig N) :
    interactionPotential J x = ∑ S : HigherOrderSet N, J S * walshChar S.1 x := rfl

/-- Partition function
$Z_R(h) = \sum_{x \in \{-1, +1\}^N} \exp(R(x) + \sum_{i=1}^N h_i x_i)$. -/
noncomputable def partitionFn {N : ℕ} (R : BinaryConfig N → ℝ) (h : Fin N → ℝ) : ℝ :=
  ∑ x : BinaryConfig N, Real.exp (R x + ∑ i : Fin N, h i * spinVal (x i))

theorem partitionFn_def {N : ℕ} (R : BinaryConfig N → ℝ) (h : Fin N → ℝ) :
    partitionFn R h =
      ∑ x : BinaryConfig N, Real.exp (R x + ∑ i : Fin N, h i * spinVal (x i)) := rfl

theorem partitionFn_pos {N : ℕ} (R : BinaryConfig N → ℝ) (h : Fin N → ℝ) :
    0 < partitionFn R h :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Exponential-family binary probability table
$p_{R, h}(x) = \frac{1}{Z_R(h)} \exp(R(x) + \sum_{i=1}^N h_i x_i)$. -/
noncomputable def gibbsTable {N : ℕ} (R : BinaryConfig N → ℝ) (h : Fin N → ℝ) :
    PMF (BinaryConfig N) :=
  mkPositiveTable
    (fun x => Real.exp (R x + ∑ i : Fin N, h i * spinVal (x i)) / partitionFn R h)
    (fun _ => div_pos (Real.exp_pos _) (partitionFn_pos R h))
    (by
      rw [← Finset.sum_div]
      exact div_self (partitionFn_pos R h).ne')

@[simp]
theorem prob_gibbsTable {N : ℕ} (R : BinaryConfig N → ℝ) (h : Fin N → ℝ) (x : BinaryConfig N) :
    prob (gibbsTable R h) x =
      Real.exp (R x + ∑ i : Fin N, h i * spinVal (x i)) / partitionFn R h :=
  prob_mkPositiveTable _ _ _ x

theorem isPositiveTable_gibbsTable {N : ℕ} (R : BinaryConfig N → ℝ) (h : Fin N → ℝ) :
    IsPositiveTable (gibbsTable R h) :=
  isPositiveTable_mkPositiveTable _ _ _

/-- Log-partition function $A_R(h) = \log Z_R(h)$. -/
noncomputable def logPartitionFn {N : ℕ} (R : BinaryConfig N → ℝ) (h : Fin N → ℝ) : ℝ :=
  Real.log (partitionFn R h)

theorem logPartitionFn_def {N : ℕ} (R : BinaryConfig N → ℝ) (h : Fin N → ℝ) :
    logPartitionFn R h = Real.log (partitionFn R h) := rfl

/-- Exact Walsh expansion of $\log p_{R, h}(x)$ when $R = \sum_{|S| \ge 2} J_S \chi_S$:
its constant coefficient is $-A_R(h)$, its one-body coefficients are $h_i$, and its higher-order
coefficients are $J_S$. -/
theorem log_prob_gibbsTable_interactionPotential {N : ℕ} (J : HigherOrderSet N → ℝ)
    (h : Fin N → ℝ) (x : BinaryConfig N) :
    Real.log (prob (gibbsTable (interactionPotential J) h) x) =
      ∑ S : Finset (Fin N),
        (if hS : 2 ≤ S.card then J ⟨S, hS⟩ else if S = ∅ then
          -logPartitionFn (interactionPotential J) h else
          ∑ i : Fin N, if S = {i} then h i else 0) * walshChar S x := by
  classical
  rw [prob_gibbsTable,
    Real.log_div (Real.exp_pos _).ne' (partitionFn_pos _ _).ne',
    Real.log_exp, ← logPartitionFn_def, interactionPotential_def]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin N)))
    (fun S => 2 ≤ S.card)
    (fun S => (if hS : 2 ≤ S.card then J ⟨S, hS⟩ else if S = ∅ then
      -logPartitionFn (interactionPotential J) h else
      ∑ i : Fin N, if S = {i} then h i else 0) * walshChar S x)).symm
  rw [hsplit]
  have hhi : ∑ S : Finset (Fin N) with 2 ≤ S.card,
      (if hS : 2 ≤ S.card then J ⟨S, hS⟩ else if S = ∅ then
        -logPartitionFn (interactionPotential J) h else
        ∑ i : Fin N, if S = {i} then h i else 0) * walshChar S x =
      ∑ S : HigherOrderSet N, J S * walshChar S.1 x := by
    rw [Finset.sum_subtype (p := fun S : Finset (Fin N) => 2 ≤ S.card)
      (Finset.univ.filter fun S : Finset (Fin N) => 2 ≤ S.card)
      (fun S => by simp)
      (fun S => (if hS : 2 ≤ S.card then J ⟨S, hS⟩ else if S = ∅ then
        -logPartitionFn (interactionPotential J) h else
        ∑ i : Fin N, if S = {i} then h i else 0) * walshChar S x)]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [S.2]
  have hlow_set : (Finset.univ.filter fun S : Finset (Fin N) => ¬2 ≤ S.card) =
      insert ∅ ((Finset.univ : Finset (Fin N)).image singleton) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · intro hlt
      have hcases : S.card = 0 ∨ S.card = 1 := by omega
      rcases hcases with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.1 h0)
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
        exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩) <;> simp
  have hlow : ∑ S : Finset (Fin N) with ¬2 ≤ S.card,
      (if hS : 2 ≤ S.card then J ⟨S, hS⟩ else if S = ∅ then
        -logPartitionFn (interactionPotential J) h else
        ∑ i : Fin N, if S = {i} then h i else 0) * walshChar S x =
      -logPartitionFn (interactionPotential J) h + ∑ i : Fin N, h i * spinVal (x i) := by
    rw [hlow_set, Finset.sum_insert (by simp),
      Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
    simp only [↓reduceIte, walshChar_empty, mul_one, Finset.singleton_ne_empty,
      Finset.singleton_inj, walshChar_singleton]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dite_eq_right (by simp), Finset.sum_ite_eq Finset.univ i]
    simp
  rw [hhi, hlow]
  ring

/-- Higher-order Walsh coefficients of $p_{R, h}$ recover $J_S$ when
$R = \sum_{|S| \ge 2} J_S \chi_S$. -/
theorem walshCoeff_gibbsTable_higher {N : ℕ} (J : HigherOrderSet N → ℝ) (h : Fin N → ℝ)
    (S : HigherOrderSet N) :
    walshCoeff (gibbsTable (interactionPotential J) h) S.1 = J S := by
  rw [walshCoeff_def,
    ← walsh_coeff_unique (log_prob_gibbsTable_interactionPotential J h) S.1]
  simp [S.2]

/-- One-body Walsh coefficients of $p_{R, h}$ recover the natural parameters $h_i$ when
$R = \sum_{|S| \ge 2} J_S \chi_S$. -/
theorem walshCoeff_gibbsTable_singleton {N : ℕ} (J : HigherOrderSet N → ℝ) (h : Fin N → ℝ)
    (i : Fin N) :
    walshCoeff (gibbsTable (interactionPotential J) h) {i} = h i := by
  classical
  rw [walshCoeff_def,
    ← walsh_coeff_unique (log_prob_gibbsTable_interactionPotential J h) {i}]
  simp

/-- Injectivity of $h \mapsto p_{R, h}$ for fixed higher-order potential $R$. -/
theorem gibbsTable_injective {N : ℕ} (J : HigherOrderSet N → ℝ) :
    Function.Injective (gibbsTable (interactionPotential J)) := by
  intro h₁ h₂ heq
  ext i
  have h1 := congrArg (fun p => walshCoeff p {i}) heq
  simpa [walshCoeff_gibbsTable_singleton] using h1

/-- Every strictly positive binary table $p$ with higher-order Walsh coefficients $J$ equals
$p_{R, h}$ for $h_i = J_{\{i\}}(p)$ (the bijection $P \leftrightarrow h$ for fixed $R$). -/
theorem eq_gibbsTable_of_higherOrder {N : ℕ} {p : PMF (BinaryConfig N)} (hp : IsPositiveTable p)
    (J : HigherOrderSet N → ℝ)
    (hJ : ∀ S : HigherOrderSet N, walshCoeff p S.1 = J S) :
    p = gibbsTable (interactionPotential J) (fun i => walshCoeff p {i}) := by
  let h : Fin N → ℝ := fun i => walshCoeff p {i}
  have hexp_eq : ∀ x : BinaryConfig N,
      prob p x = Real.exp (walshCoeff p ∅) *
        Real.exp (interactionPotential J x + ∑ i : Fin N, h i * spinVal (x i)) := by
    intro x
    have hlog := log_prob_eq_walsh_expansion p x
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin N)))
      (fun S => 2 ≤ S.card) (fun S => walshCoeff p S * walshChar S x)).symm
    rw [hsplit] at hlog
    have hhi : ∑ S : Finset (Fin N) with 2 ≤ S.card, walshCoeff p S * walshChar S x =
        interactionPotential J x := by
      rw [interactionPotential_def,
        Finset.sum_subtype (p := fun S : Finset (Fin N) => 2 ≤ S.card)
          (Finset.univ.filter fun S : Finset (Fin N) => 2 ≤ S.card)
          (fun S => by simp) (fun S => walshCoeff p S * walshChar S x)]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hJ S]
    have hlow_set : (Finset.univ.filter fun S : Finset (Fin N) => ¬2 ≤ S.card) =
        insert ∅ ((Finset.univ : Finset (Fin N)).image singleton) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · intro hlt
        have hcases : S.card = 0 ∨ S.card = 1 := by omega
        rcases hcases with h0 | h1
        · exact Or.inl (Finset.card_eq_zero.1 h0)
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
          exact Or.inr ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩) <;> simp
    have hlow : ∑ S : Finset (Fin N) with ¬2 ≤ S.card, walshCoeff p S * walshChar S x =
        walshCoeff p ∅ + ∑ i : Fin N, h i * spinVal (x i) := by
      rw [hlow_set, Finset.sum_insert (by simp),
        Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
      simp [h]
    rw [hhi, hlow] at hlog
    calc
      prob p x = Real.exp (Real.log (prob p x)) := (Real.exp_log (hp.prob_pos x)).symm
      _ = Real.exp (interactionPotential J x +
            (walshCoeff p ∅ + ∑ i : Fin N, h i * spinVal (x i))) := by rw [hlog]
      _ = Real.exp (walshCoeff p ∅) *
            Real.exp (interactionPotential J x + ∑ i : Fin N, h i * spinVal (x i)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
  have hZ : Real.exp (walshCoeff p ∅) * partitionFn (interactionPotential J) h = 1 := by
    calc
      Real.exp (walshCoeff p ∅) * partitionFn (interactionPotential J) h =
        ∑ x : BinaryConfig N, Real.exp (walshCoeff p ∅) *
          Real.exp (interactionPotential J x + ∑ i : Fin N, h i * spinVal (x i)) := by
        rw [partitionFn_def, Finset.mul_sum]
      _ = ∑ x : BinaryConfig N, prob p x := by simp_rw [← hexp_eq]
      _ = 1 := sum_prob p
  apply pmf_ext_prob
  intro x
  rw [prob_gibbsTable, hexp_eq, eq_inv_of_mul_eq_one_left hZ, inv_mul_eq_div]

end Papers.arxiv_2610_12805
