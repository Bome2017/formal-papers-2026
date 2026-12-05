module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharina Kormann, Murtazo Nazarov, Junjie
   Wen, "A second-order structure- and positivity-preserving convex limiting method for the
   Vlasov equations", arXiv:2609.28412, https://arxiv.org/abs/2609.28412. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Order Graph Viscosity, Discrete Maximum Principle, and Mass-Lumped Residual Viscosity

Low-order forward-Euler artificial viscosity scheme, CFL time-stepping condition, discrete
maximum principle, mass-lumped multi-mesh residual construction, and high-order residual
viscosity scheme for the Vlasov advection equation.

## Main declarations

* `GraphStencil`: symmetric, reflexive finite element nodal support graph `\mathcal{I}(i)`.
* `lumpedMass`, `lowOrderViscosity`, `lowOrderStep`, `cflTimeStep`: lumped mass matrix
  `m_i = \sum_{j \in \mathcal{I}(i)} m_{ij}`, graph viscosity `d_{ij}^L` (`\eqref{eq:dij_L}`),
  low-order forward-Euler update (`\eqref{eq:LO}`), and CFL time step (`\eqref{eq:CFL}`).
* `lowOrderStep_discrete_max_principle`, `lowOrderStep_nonneg`, `lowOrderStep_pos`,
  `lowOrderStep_mass_conserving`: discrete maximum principle (Proposition `\ref{prop:low_order}`),
  positivity preservation, and total mass conservation of the low-order scheme.
* `dtProjectionNodal`, `fluxProjectionNodal`, `massLumpedResidual`,
  `massLumpedResidual_zero_of_zero_advection`, `massLumpedResidual_zero_of_const_advection`:
  mass-lumped multi-mesh residual construction
  (`\eqref{eq:dtf_projection}`--`\eqref{eq:final_residual}`) and exact vanishing on constant and
  linear-advection states.
* `residualNormalization`, `residualViscosity`, `highOrderViscosity`, `IsHighOrderStep`,
  `IsHighOrderStep.mass_conserving`: residual-based viscosity (`\eqref{eq:dij_H}`) and high-order
  finite element scheme (`\eqref{eq:HO}`).

## Source correspondence

Corresponds to `vlasov_arxiv.tex` (`arXiv:2609.28412`),
Section , Subsection 3.1 (Equations `\eqref{eq:LO}`, `\eqref{eq:dij_L}`,
`\eqref{eq:CFL}`, Proposition `\ref{prop:low_order}`) and Subsection 3.2 (Equations
`\eqref{eq:dtf_projection}`, `\eqref{eq:flux_projection}`, `\eqref{eq:final_residual}`,
`\eqref{eq:dij_H}`, `\eqref{eq:HO}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_28412

open Finset MeasureTheory

/-! ### 1. Nodal Support Stencil and Lumped Mass -/

/-- Symmetric, reflexive nodal support stencil `\mathcal{I}(i)` of a continuous finite element
basis: `i \in \mathcal{I}(i)` and `j \in \mathcal{I}(i) \iff i \in \mathcal{I}(j)`. -/
@[ext] structure GraphStencil (ι : Type*) [DecidableEq ι] where
  /-- Set of nodes `\mathcal{I}(i)` within the support of the `i`-th basis function. -/
  stencil : ι → Finset ι
  /-- Every node belongs to its own support stencil. -/
  mem_self : ∀ i : ι, i ∈ stencil i
  /-- Support overlap symmetry `j \in \mathcal{I}(i) \implies i \in \mathcal{I}(j)`. -/
  symm : ∀ {i j : ι}, j ∈ stencil i → i ∈ stencil j

namespace GraphStencil

variable {ι : Type*} [DecidableEq ι] (S : GraphStencil ι)

/-- Equivalence `j \in \mathcal{I}(i) \iff i \in \mathcal{I}(j)` on a `GraphStencil`. -/
lemma mem_comm (i j : ι) : j ∈ S.stencil i ↔ i ∈ S.stencil j :=
  ⟨S.symm, S.symm⟩

/-- Every stencil `S.stencil i` is nonempty since `i \in S.stencil i`. -/
lemma stencil_nonempty (i : ι) : (S.stencil i).Nonempty :=
  ⟨i, S.mem_self i⟩

/-- Splitting a sum over `S.stencil i` into the diagonal `i` term and the off-diagonal
sum over `(S.stencil i).erase i`. -/
lemma sum_stencil_eq_add_erase (g : ι → ℝ) (i : ι) :
    ∑ j ∈ S.stencil i, g j = g i + ∑ j ∈ (S.stencil i).erase i, g j :=
  (Finset.add_sum_erase (S.stencil i) g (S.mem_self i)).symm

/-- Reindexing double stencil sums `\sum_i \sum_{j \in \mathcal{I}(i)} a_{ij}` by symmetry
of `S`. -/
lemma sum_sum_stencil_swap [Fintype ι] (a : ι → ι → ℝ) :
    ∑ i : ι, ∑ j ∈ S.stencil i, a i j = ∑ j : ι, ∑ i ∈ S.stencil j, a i j := by
  have h1 : ∀ i : ι, ∑ j ∈ S.stencil i, a i j =
      ∑ j : ι, if j ∈ S.stencil i then a i j else 0 := fun i ↦ by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∀ j : ι, ∑ i ∈ S.stencil j, a i j =
      ∑ i : ι, if i ∈ S.stencil j then a i j else 0 := fun j ↦ by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : j ∈ S.stencil i
  · have h' : i ∈ S.stencil j := S.symm h
    simp only [h, h', ↓reduceIte]
  · have h' : i ∉ S.stencil j := fun h' ↦ h (S.symm h')
    simp only [h, h', ↓reduceIte]

end GraphStencil

section LowOrderScheme

variable {ι : Type*} [DecidableEq ι]

/-- Lumped mass `m_i = \sum_{j \in \mathcal{I}(i)} m_{ij}` associated with a stencil `S` and
consistent mass matrix `m`. -/
def lumpedMass (S : GraphStencil ι) (m : ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ S.stencil i, m i j

/-- Definitional unfolding of `lumpedMass`. -/
lemma lumpedMass_def (S : GraphStencil ι) (m : ι → ι → ℝ) (i : ι) :
    lumpedMass S m i = ∑ j ∈ S.stencil i, m i j := rfl

/-- Low-order graph viscosity coefficients `d_{ij}^L` (`\eqref{eq:dij_L}`):
`d_{ij}^L = \max(|c_{ij}|, |c_{ji}|)` for `j ≠ i`, and
`d_{ii}^L = -\sum_{j \in \mathcal{I}(i) \setminus \{i\}} d_{ij}^L`. -/
def lowOrderViscosity (S : GraphStencil ι) (c : ι → ι → ℝ) (i j : ι) : ℝ :=
  if j = i then
    -∑ k ∈ (S.stencil i).erase i, max |c i k| |c k i|
  else
    max |c i j| |c j i|

/-- Off-diagonal evaluation of `lowOrderViscosity` (`j ≠ i`). -/
@[simp] lemma lowOrderViscosity_of_ne (S : GraphStencil ι) (c : ι → ι → ℝ)
    {i j : ι} (hij : j ≠ i) :
    lowOrderViscosity S c i j = max |c i j| |c j i| := by
  simp only [lowOrderViscosity, hij, ↓reduceIte]

/-- Diagonal evaluation of `lowOrderViscosity`. -/
@[simp] lemma lowOrderViscosity_self (S : GraphStencil ι) (c : ι → ι → ℝ) (i : ι) :
    lowOrderViscosity S c i i =
      -∑ k ∈ (S.stencil i).erase i, lowOrderViscosity S c i k := by
  have hsum : ∑ k ∈ (S.stencil i).erase i, max |c i k| |c k i| =
      ∑ k ∈ (S.stencil i).erase i, lowOrderViscosity S c i k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [lowOrderViscosity_of_ne S c (Finset.ne_of_mem_erase hk)]
  rw [lowOrderViscosity]
  simp only [↓reduceIte, hsum]

/-- Non-negativity of off-diagonal low-order viscosity `d_{ij}^L ≥ 0` (`j ≠ i`). -/
lemma lowOrderViscosity_nonneg_of_ne (S : GraphStencil ι) (c : ι → ι → ℝ)
    {i j : ι} (hij : j ≠ i) :
    0 ≤ lowOrderViscosity S c i j := by
  rw [lowOrderViscosity_of_ne S c hij]
  exact le_max_of_le_left (abs_nonneg _)

/-- Symmetry `d_{ij}^L = d_{ji}^L` of the low-order viscosity matrix. -/
lemma lowOrderViscosity_symm (S : GraphStencil ι) (c : ι → ι → ℝ) (i j : ι) :
    lowOrderViscosity S c i j = lowOrderViscosity S c j i := by
  by_cases hij : j = i
  · subst hij; rfl
  · have hji : i ≠ j := Ne.symm hij
    rw [lowOrderViscosity_of_ne S c hij, lowOrderViscosity_of_ne S c hji, max_comm]

/-- Zero row-sum property `\sum_{j \in \mathcal{I}(i)} d_{ij}^L = 0`. -/
lemma sum_lowOrderViscosity_row (S : GraphStencil ι) (c : ι → ι → ℝ) (i : ι) :
    ∑ j ∈ S.stencil i, lowOrderViscosity S c i j = 0 := by
  rw [S.sum_stencil_eq_add_erase, lowOrderViscosity_self]
  ring

/-- Zero column-sum property `\sum_{i \in \mathcal{I}(j)} d_{ij}^L = 0`. -/
lemma sum_lowOrderViscosity_col (S : GraphStencil ι) (c : ι → ι → ℝ) (j : ι) :
    ∑ i ∈ S.stencil j, lowOrderViscosity S c i j = 0 := by
  simp_rw [lowOrderViscosity_symm S c _ j]
  exact sum_lowOrderViscosity_row S c j

/-- Off-diagonal domination `|c_{ij}| ≤ d_{ij}^L` (`j ≠ i`). -/
lemma abs_le_lowOrderViscosity_of_ne (S : GraphStencil ι) (c : ι → ι → ℝ)
    {i j : ι} (hij : j ≠ i) :
    |c i j| ≤ lowOrderViscosity S c i j := by
  rw [lowOrderViscosity_of_ne S c hij]
  exact le_max_left _ _

/-- Off-diagonal convex weight non-negativity `-c_{ij} + d_{ij}^L ≥ 0` (`j ≠ i`). -/
lemma nonneg_neg_add_lowOrderViscosity_of_ne (S : GraphStencil ι) (c : ι → ι → ℝ)
    {i j : ι} (hij : j ≠ i) :
    0 ≤ -c i j + lowOrderViscosity S c i j := by
  have habs := abs_le_lowOrderViscosity_of_ne S c hij
  linarith [le_abs_self (c i j)]

/-- Off-diagonal convex weight upper bound `-c_{ij} + d_{ij}^L ≤ 2 d_{ij}^L` (`j ≠ i`). -/
lemma neg_add_lowOrderViscosity_le_two_mul_of_ne (S : GraphStencil ι) (c : ι → ι → ℝ)
    {i j : ι} (hij : j ≠ i) :
    -c i j + lowOrderViscosity S c i j ≤ 2 * lowOrderViscosity S c i j := by
  have habs := abs_le_lowOrderViscosity_of_ne S c hij
  linarith [neg_le_abs (c i j)]

/-! ### 2. Low-Order Forward Euler Scheme and Discrete Maximum Principle (`\ref{prop:low_order}`) -/

/-- Low-order forward-Euler update `f_i^{L, n+1}` (`\eqref{eq:LO}`):
`f_i^{L, n+1} = f_i^n + (\tau / m_i) \sum_{j \in \mathcal{I}(i)} (d_{ij}^L - c_{ij}) f_j^n`. -/
def lowOrderStep (S : GraphStencil ι) (m c : ι → ι → ℝ) (τ : ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  f i + (τ / lumpedMass S m i) *
    (∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f j - ∑ j ∈ S.stencil i, c i j * f j)

/-- Definitional unfolding of `lowOrderStep`. -/
lemma lowOrderStep_def (S : GraphStencil ι) (m c : ι → ι → ℝ) (τ : ℝ) (f : ι → ℝ) (i : ι) :
    lowOrderStep S m c τ f i =
      f i + (τ / lumpedMass S m i) *
        (∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f j -
          ∑ j ∈ S.stencil i, c i j * f j) := rfl

/-- CFL time step `\tau_n = \mathrm{cfl} \cdot
\min_i m_i / \sum_{j \in \mathcal{I}(i) \setminus \{i\}} d_{ij}^L`
(`\eqref{eq:CFL}`) on a nonempty finite node index type `ι`. -/
def cflTimeStep [Fintype ι] [Nonempty ι] (S : GraphStencil ι) (m c : ι → ι → ℝ) (cfl : ℝ) : ℝ :=
  cfl * Finset.univ.inf' Finset.univ_nonempty fun i ↦
    lumpedMass S m i / ∑ j ∈ (S.stencil i).erase i, lowOrderViscosity S c i j

/-- Whenever `0 ≤ cfl`, `0 < m_i`, and `\sum_{j \in \mathcal{I}(i) \setminus \{i\}} d_{ij}^L > 0`
for every node `i`, the CFL time step `\tau_n` (`\eqref{eq:CFL}`) satisfies `0 ≤ \tau_n` and
`\tau_n \sum_{j \in \mathcal{I}(i) \setminus \{i\}} d_{ij}^L ≤ \mathrm{cfl} \cdot m_i`. -/
theorem cflTimeStep_satisfies_bound [Fintype ι] [Nonempty ι] (S : GraphStencil ι)
    (m c : ι → ι → ℝ) {cfl : ℝ} (hcfl : 0 ≤ cfl)
    (hm : ∀ i : ι, 0 < lumpedMass S m i)
    (hd : ∀ i : ι, 0 < ∑ j ∈ (S.stencil i).erase i, lowOrderViscosity S c i j) :
    0 ≤ cflTimeStep S m c cfl ∧
      ∀ i : ι, cflTimeStep S m c cfl *
        (∑ j ∈ (S.stencil i).erase i, lowOrderViscosity S c i j) ≤ cfl * lumpedMass S m i := by
  refine ⟨mul_nonneg hcfl ((Finset.le_inf'_iff _ _).mpr fun i _ ↦
    div_nonneg (hm i).le (hd i).le), fun i ↦ ?_⟩
  have hle : Finset.univ.inf' Finset.univ_nonempty
      (fun k ↦ lumpedMass S m k / ∑ j ∈ (S.stencil k).erase k, lowOrderViscosity S c k j) ≤
      lumpedMass S m i / ∑ j ∈ (S.stencil i).erase i, lowOrderViscosity S c i j :=
    Finset.inf'_le _ (Finset.mem_univ i)
  calc
    cflTimeStep S m c cfl * (∑ j ∈ (S.stencil i).erase i, lowOrderViscosity S c i j)
        ≤ (cfl * (lumpedMass S m i / ∑ j ∈ (S.stencil i).erase i, lowOrderViscosity S c i j)) *
            (∑ j ∈ (S.stencil i).erase i, lowOrderViscosity S c i j) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle hcfl) (hd i).le
    _ = cfl * lumpedMass S m i := by
          rw [mul_assoc, div_mul_cancel₀ _ (hd i).ne']

/-- Convex-combination weights `\theta_{ij}` in Proposition `\ref{prop:low_order}`:
`\theta_{ii} = 1 - (\tau / m_i) \sum_{k \in \mathcal{I}(i) \setminus \{i\}} (-c_{ik} + d_{ik}^L)`
and `\theta_{ij} = (\tau / m_i)(-c_{ij} + d_{ij}^L)` for `j ≠ i`. -/
def lowOrderConvexWeight (S : GraphStencil ι) (m c : ι → ι → ℝ) (τ : ℝ) (i j : ι) : ℝ :=
  if j = i then
    1 - (τ / lumpedMass S m i) *
      ∑ k ∈ (S.stencil i).erase i, (-c i k + lowOrderViscosity S c i k)
  else
    (τ / lumpedMass S m i) * (-c i j + lowOrderViscosity S c i j)

/-- Sum of `lowOrderConvexWeight` over `j \in \mathcal{I}(i)` equals `1`. -/
lemma sum_lowOrderConvexWeight (S : GraphStencil ι) (m c : ι → ι → ℝ) (τ : ℝ) (i : ι) :
    ∑ j ∈ S.stencil i, lowOrderConvexWeight S m c τ i j = 1 := by
  rw [S.sum_stencil_eq_add_erase]
  have hoff : ∑ j ∈ (S.stencil i).erase i, lowOrderConvexWeight S m c τ i j =
      (τ / lumpedMass S m i) *
        ∑ j ∈ (S.stencil i).erase i, (-c i j + lowOrderViscosity S c i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [lowOrderConvexWeight, Finset.ne_of_mem_erase hj, ↓reduceIte]
  rw [hoff, lowOrderConvexWeight]
  simp only [↓reduceIte]
  ring

/-- Under the CFL inequality `0 ≤ \tau` and
`\tau \sum_{k \in \mathcal{I}(i) \setminus \{i\}} d_{ik}^L ≤ \mathrm{cfl} \cdot m_i`
with `cfl ≤ 1 / 2` and `0 < m_i`, every convex weight `\theta_{ij}` is non-negative. -/
lemma lowOrderConvexWeight_nonneg (S : GraphStencil ι) (m c : ι → ι → ℝ)
    {τ cfl : ℝ} (i : ι) (hm : 0 < lumpedMass S m i) (hτ : 0 ≤ τ) (hcfl : cfl ≤ 1 / 2)
    (hbound : τ * (∑ k ∈ (S.stencil i).erase i, lowOrderViscosity S c i k) ≤
      cfl * lumpedMass S m i) :
    ∀ j ∈ S.stencil i, 0 ≤ lowOrderConvexWeight S m c τ i j := by
  intro j _
  by_cases hji : j = i
  · subst hji
    simp only [lowOrderConvexWeight, ↓reduceIte]
    have hsum_le : ∑ k ∈ (S.stencil j).erase j, (-c j k + lowOrderViscosity S c j k) ≤
        2 * ∑ k ∈ (S.stencil j).erase j, lowOrderViscosity S c j k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦
        neg_add_lowOrderViscosity_le_two_mul_of_ne S c (Finset.ne_of_mem_erase hk)
    have hfrac : (τ / lumpedMass S m j) *
        ∑ k ∈ (S.stencil j).erase j, (-c j k + lowOrderViscosity S c j k) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hm]
      calc
        τ * ∑ k ∈ (S.stencil j).erase j, (-c j k + lowOrderViscosity S c j k)
            ≤ τ * (2 * ∑ k ∈ (S.stencil j).erase j, lowOrderViscosity S c j k) :=
              mul_le_mul_of_nonneg_left hsum_le hτ
        _ = 2 * (τ * ∑ k ∈ (S.stencil j).erase j, lowOrderViscosity S c j k) := by ring
        _ ≤ 2 * (cfl * lumpedMass S m j) := mul_le_mul_of_nonneg_left hbound (by norm_num)
        _ ≤ 2 * ((1 / 2) * lumpedMass S m j) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcfl hm.le) (by norm_num)
        _ = lumpedMass S m j := by ring
    linarith
  · simp only [lowOrderConvexWeight, hji, ↓reduceIte]
    exact mul_nonneg (div_nonneg hτ hm.le) (nonneg_neg_add_lowOrderViscosity_of_ne S c hji)

/-- Convex-combination identity `f_i^{L, n+1} = \sum_{j \in \mathcal{I}(i)} \theta_{ij} f_j^n`
when `\sum_{j \in \mathcal{I}(i)} c_{ij} = 0`. -/
theorem lowOrderStep_eq_sum_convexWeight (S : GraphStencil ι) (m c : ι → ι → ℝ)
    (τ : ℝ) (f : ι → ℝ) (i : ι) (hc_row : ∑ j ∈ S.stencil i, c i j = 0) :
    lowOrderStep S m c τ f i =
      ∑ j ∈ S.stencil i, lowOrderConvexWeight S m c τ i j * f j := by
  have hc_diff : ∑ j ∈ S.stencil i, c i j * f j =
      ∑ j ∈ (S.stencil i).erase i, (f j - f i) * c i j := by
    have h1 : ∑ j ∈ S.stencil i, c i j * f j =
        ∑ j ∈ S.stencil i, (f j - f i) * c i j := by
      have hsub : ∑ j ∈ S.stencil i, c i j * f i = 0 := by
        rw [← Finset.sum_mul, hc_row, zero_mul]
      calc
        ∑ j ∈ S.stencil i, c i j * f j
            = ∑ j ∈ S.stencil i, c i j * f j -
                ∑ j ∈ S.stencil i, c i j * f i := by rw [hsub, sub_zero]
        _ = ∑ j ∈ S.stencil i, (f j - f i) * c i j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, S.sum_stencil_eq_add_erase]
    simp
  have hd_diff : ∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f j =
      ∑ j ∈ (S.stencil i).erase i, (f j - f i) * lowOrderViscosity S c i j := by
    have h1 : ∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f j =
        ∑ j ∈ S.stencil i, (f j - f i) * lowOrderViscosity S c i j := by
      have hsub : ∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f i = 0 := by
        rw [← Finset.sum_mul, sum_lowOrderViscosity_row, zero_mul]
      calc
        ∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f j
            = ∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f j -
                ∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f i := by rw [hsub, sub_zero]
        _ = ∑ j ∈ S.stencil i, (f j - f i) * lowOrderViscosity S c i j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, S.sum_stencil_eq_add_erase]
    simp
  rw [lowOrderStep_def, hc_diff, hd_diff, S.sum_stencil_eq_add_erase]
  have hoff : ∑ j ∈ (S.stencil i).erase i, lowOrderConvexWeight S m c τ i j * f j =
      (τ / lumpedMass S m i) *
        ∑ j ∈ (S.stencil i).erase i, (-c i j + lowOrderViscosity S c i j) * f j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [lowOrderConvexWeight, Finset.ne_of_mem_erase hj, ↓reduceIte]
    ring
  rw [hoff, lowOrderConvexWeight]
  simp only [↓reduceIte]
  have hcomb :
      (∑ j ∈ (S.stencil i).erase i, (f j - f i) * lowOrderViscosity S c i j -
       ∑ j ∈ (S.stencil i).erase i, (f j - f i) * c i j) =
      ∑ j ∈ (S.stencil i).erase i, (-c i j + lowOrderViscosity S c i j) * (f j - f i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb]
  have hsplit :
      ∑ j ∈ (S.stencil i).erase i, (-c i j + lowOrderViscosity S c i j) * (f j - f i) =
      ∑ j ∈ (S.stencil i).erase i, (-c i j + lowOrderViscosity S c i j) * f j -
      (∑ j ∈ (S.stencil i).erase i, (-c i j + lowOrderViscosity S c i j)) * f i := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  ring

/-- **Proposition `\ref{prop:low_order}` (Discrete maximum principle for the low-order scheme)**:
under the CFL condition `0 ≤ \tau` and
`\tau \sum_{k \in \mathcal{I}(i) \setminus \{i\}} d_{ik}^L ≤ \mathrm{cfl} \cdot m_i`
with `cfl ≤ 1 / 2` and `0 < m_i`, the low-order update `f_i^{L, n+1}` (`\eqref{eq:LO}`) satisfies
`\min_{j \in \mathcal{I}(i)} f_j^n ≤ f_i^{L, n+1} ≤ \max_{j \in \mathcal{I}(i)} f_j^n`. -/
theorem lowOrderStep_discrete_max_principle (S : GraphStencil ι) (m c : ι → ι → ℝ)
    {τ cfl : ℝ} (f : ι → ℝ) (i : ι)
    (hm : 0 < lumpedMass S m i) (hτ : 0 ≤ τ) (hcfl : cfl ≤ 1 / 2)
    (hc_row : ∑ j ∈ S.stencil i, c i j = 0)
    (hbound : τ * (∑ k ∈ (S.stencil i).erase i, lowOrderViscosity S c i k) ≤
      cfl * lumpedMass S m i) :
    (S.stencil i).inf' (S.stencil_nonempty i) f ≤ lowOrderStep S m c τ f i ∧
      lowOrderStep S m c τ f i ≤ (S.stencil i).sup' (S.stencil_nonempty i) f := by
  rw [lowOrderStep_eq_sum_convexWeight S m c τ f i hc_row]
  have hw := lowOrderConvexWeight_nonneg S m c i hm hτ hcfl hbound
  have hsum := sum_lowOrderConvexWeight S m c τ i
  refine ⟨?_, ?_⟩
  · calc
      (S.stencil i).inf' (S.stencil_nonempty i) f
          = (∑ j ∈ S.stencil i, lowOrderConvexWeight S m c τ i j) *
              (S.stencil i).inf' (S.stencil_nonempty i) f := by rw [hsum, one_mul]
      _ = ∑ j ∈ S.stencil i,
            lowOrderConvexWeight S m c τ i j * (S.stencil i).inf' (S.stencil_nonempty i) f :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ S.stencil i, lowOrderConvexWeight S m c τ i j * f j :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le f hj) (hw j hj)
  · calc
      ∑ j ∈ S.stencil i, lowOrderConvexWeight S m c τ i j * f j
          ≤ ∑ j ∈ S.stencil i,
              lowOrderConvexWeight S m c τ i j * (S.stencil i).sup' (S.stencil_nonempty i) f :=
            Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' f hj) (hw j hj)
      _ = (∑ j ∈ S.stencil i, lowOrderConvexWeight S m c τ i j) *
            (S.stencil i).sup' (S.stencil_nonempty i) f :=
          (Finset.sum_mul _ _ _).symm
      _ = (S.stencil i).sup' (S.stencil_nonempty i) f := by rw [hsum, one_mul]

/-- Positivity preservation (`f^n ≥ 0 \implies f^{L, n+1} ≥ 0`) of the low-order scheme
under the CFL condition. -/
theorem lowOrderStep_nonneg (S : GraphStencil ι) (m c : ι → ι → ℝ)
    {τ cfl : ℝ} (f : ι → ℝ) (i : ι)
    (hm : 0 < lumpedMass S m i) (hτ : 0 ≤ τ) (hcfl : cfl ≤ 1 / 2)
    (hc_row : ∑ j ∈ S.stencil i, c i j = 0)
    (hbound : τ * (∑ k ∈ (S.stencil i).erase i, lowOrderViscosity S c i k) ≤
      cfl * lumpedMass S m i)
    (hf : ∀ j ∈ S.stencil i, 0 ≤ f j) :
    0 ≤ lowOrderStep S m c τ f i := by
  have hmin : 0 ≤ (S.stencil i).inf' (S.stencil_nonempty i) f :=
    (Finset.le_inf'_iff _ _).mpr hf
  exact hmin.trans
    (lowOrderStep_discrete_max_principle S m c f i hm hτ hcfl hc_row hbound).1

/-- Strict positivity preservation (`f^n > 0 \implies f^{L, n+1} > 0`) of the low-order scheme
under the CFL condition. -/
theorem lowOrderStep_pos (S : GraphStencil ι) (m c : ι → ι → ℝ)
    {τ cfl : ℝ} (f : ι → ℝ) (i : ι)
    (hm : 0 < lumpedMass S m i) (hτ : 0 ≤ τ) (hcfl : cfl ≤ 1 / 2)
    (hc_row : ∑ j ∈ S.stencil i, c i j = 0)
    (hbound : τ * (∑ k ∈ (S.stencil i).erase i, lowOrderViscosity S c i k) ≤
      cfl * lumpedMass S m i)
    (hf : ∀ j ∈ S.stencil i, 0 < f j) :
    0 < lowOrderStep S m c τ f i := by
  have hmin : 0 < (S.stencil i).inf' (S.stencil_nonempty i) f :=
    (Finset.lt_inf'_iff (S.stencil_nonempty i)).mpr hf
  exact hmin.trans_le
    (lowOrderStep_discrete_max_principle S m c f i hm hτ hcfl hc_row hbound).1

/-- **Total mass conservation of the low-order scheme**
(`\sum_i m_i f_i^{L, n+1} = \sum_i m_i f_i^n`):
whenever `m_i ≠ 0` for all `i` and the advection matrix has vanishing column sums
`\sum_{i \in \mathcal{I}(j)} c_{ij} = 0`, the low-order update conserves lumped mass. -/
theorem lowOrderStep_mass_conserving [Fintype ι] (S : GraphStencil ι) (m c : ι → ι → ℝ)
    (τ : ℝ) (f : ι → ℝ)
    (hm : ∀ i : ι, lumpedMass S m i ≠ 0)
    (hc_col : ∀ j : ι, ∑ i ∈ S.stencil j, c i j = 0) :
    ∑ i : ι, lumpedMass S m i * lowOrderStep S m c τ f i =
      ∑ i : ι, lumpedMass S m i * f i := by
  have hterm : ∀ i : ι, lumpedMass S m i * lowOrderStep S m c τ f i =
      lumpedMass S m i * f i +
        τ * (∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f j -
             ∑ j ∈ S.stencil i, c i j * f j) := by
    intro i
    simp only [lowOrderStep_def]
    calc
      lumpedMass S m i * (f i + τ / lumpedMass S m i *
          (∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f j - ∑ j ∈ S.stencil i, c i j * f j))
          = lumpedMass S m i * f i + (lumpedMass S m i * (τ / lumpedMass S m i)) *
              (∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f j -
               ∑ j ∈ S.stencil i, c i j * f j) := by ring
      _ = lumpedMass S m i * f i + τ *
              (∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f j -
               ∑ j ∈ S.stencil i, c i j * f j) := by
            rw [mul_div_cancel₀ _ (hm i)]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hd_sum : ∑ i : ι, ∑ j ∈ S.stencil i, lowOrderViscosity S c i j * f j = 0 := by
    rw [S.sum_sum_stencil_swap]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_lowOrderViscosity_col, zero_mul]
  have hc_sum : ∑ i : ι, ∑ j ∈ S.stencil i, c i j * f j = 0 := by
    rw [S.sum_sum_stencil_swap]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, hc_col j, zero_mul]
  rw [hd_sum, hc_sum, sub_zero, mul_zero, add_zero]

end LowOrderScheme

/-! ### 3. Mass-Lumped Multi-Mesh Residual and High-Order Viscosity -/

section HighOrderResidualViscosity

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι ιCoarse : Type*}

/-- Coarse-mesh mass-lumped time-derivative projection nodal values
(`\eqref{eq:dtf_projection}`):
`\widetilde{R}_{1,k}^n = \widetilde{m}_k^{-1}
(\beta_h^n \cdot \nabla f_h^n, \widetilde{\psi}_k)`. -/
def dtProjectionNodal (μ : Measure Ω) (mCoarse : ιCoarse → ℝ)
    (ψCoarse : ιCoarse → Ω → ℝ) (advSource : Ω → ℝ) (k : ιCoarse) : ℝ :=
  (mCoarse k)⁻¹ * ∫ z, advSource z * ψCoarse k z ∂μ

/-- Fine-mesh mass-lumped flux projection nodal values (`\eqref{eq:flux_projection}`):
`R_{2,i}^n = m_i^{-1} (\beta_h^n \cdot \nabla f_h^n, \psi_i)`. -/
def fluxProjectionNodal (μ : Measure Ω) (mFine : ι → ℝ)
    (ψFine : ι → Ω → ℝ) (advSource : Ω → ℝ) (i : ι) : ℝ :=
  (mFine i)⁻¹ * ∫ z, advSource z * ψFine i z ∂μ

/-- Mass-lumped Vlasov residual `R_h^n = I_h(\widetilde{R}_{1,h}^n) - R_{2,h}^n`
(`\eqref{eq:final_residual}`) for a linear interpolation operator
`I_h : (ιCoarse → ℝ) →ₗ[ℝ] (ι → ℝ)`. -/
def massLumpedResidual (μ : Measure Ω) (mCoarse : ιCoarse → ℝ)
    (ψCoarse : ιCoarse → Ω → ℝ) (mFine : ι → ℝ) (ψFine : ι → Ω → ℝ)
    (interp : (ιCoarse → ℝ) →ₗ[ℝ] (ι → ℝ)) (advSource : Ω → ℝ) : ι → ℝ :=
  interp (dtProjectionNodal μ mCoarse ψCoarse advSource) -
    fluxProjectionNodal μ mFine ψFine advSource

/-- Exact vanishing of `massLumpedResidual` when the advection source
`\beta_h^n \cdot \nabla f_h^n` vanishes (in particular, on spatially constant states
`f_h^n \equiv c`). -/
theorem massLumpedResidual_zero_of_zero_advection (μ : Measure Ω) (mCoarse : ιCoarse → ℝ)
    (ψCoarse : ιCoarse → Ω → ℝ) (mFine : ι → ℝ) (ψFine : ι → Ω → ℝ)
    (interp : (ιCoarse → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    massLumpedResidual μ mCoarse ψCoarse mFine ψFine interp 0 = 0 := by
  have h1 : dtProjectionNodal μ mCoarse ψCoarse 0 = 0 := by
    ext k; simp [dtProjectionNodal]
  have h2 : fluxProjectionNodal μ mFine ψFine 0 = 0 := by
    ext i; simp [fluxProjectionNodal]
  simp [massLumpedResidual, h1, h2]

/-- Exact vanishing of `massLumpedResidual` on constant-source linear advection
`\beta_h^n \cdot \nabla f_h^n \equiv \kappa` whenever the basis integrals match the lumped masses
and `I_h` preserves constant nodal vectors. -/
theorem massLumpedResidual_zero_of_const_advection (μ : Measure Ω) (mCoarse : ιCoarse → ℝ)
    (ψCoarse : ιCoarse → Ω → ℝ) (mFine : ι → ℝ) (ψFine : ι → Ω → ℝ)
    (interp : (ιCoarse → ℝ) →ₗ[ℝ] (ι → ℝ)) (κ : ℝ)
    (hmC : ∀ k : ιCoarse, mCoarse k ≠ 0)
    (hmF : ∀ i : ι, mFine i ≠ 0)
    (hintC : ∀ k : ιCoarse, ∫ z, ψCoarse k z ∂μ = mCoarse k)
    (hintF : ∀ i : ι, ∫ z, ψFine i z ∂μ = mFine i)
    (hinterp_const : interp (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) :
    massLumpedResidual μ mCoarse ψCoarse mFine ψFine interp (fun _ ↦ κ) = 0 := by
  have h1 : dtProjectionNodal μ mCoarse ψCoarse (fun _ ↦ κ) = κ • fun _ ↦ (1 : ℝ) := by
    ext k
    simp only [dtProjectionNodal, Pi.smul_apply, smul_eq_mul, mul_one,
      MeasureTheory.integral_const_mul, hintC k]
    rw [mul_comm κ (mCoarse k), ← mul_assoc, inv_mul_cancel₀ (hmC k), one_mul]
  have h2 : fluxProjectionNodal μ mFine ψFine (fun _ ↦ κ) = fun _ ↦ κ := by
    ext i
    simp only [fluxProjectionNodal, MeasureTheory.integral_const_mul, hintF i]
    rw [mul_comm κ (mFine i), ← mul_assoc, inv_mul_cancel₀ (hmF i), one_mul]
  rw [massLumpedResidual, h1, map_smul, hinterp_const, h2]
  ext i; simp

/-- Residual normalization factor
`n(f_h^n) = \max(\Vert f_h^n - \mathrm{mean}(f_h^n)\Vert_{L^\infty},
10^{-14} \Vert f_h^n\Vert_{L^\infty})`. -/
def residualNormalization (oscNorm supNorm : ℝ) : ℝ :=
  max oscNorm ((10 : ℝ) ^ (-14 : ℤ) * supNorm)

/-- Residual normalization is non-negative whenever the oscillation seminorm is non-negative. -/
lemma residualNormalization_nonneg {oscNorm supNorm : ℝ} (hosc : 0 ≤ oscNorm) :
    0 ≤ residualNormalization oscNorm supNorm :=
  le_max_of_le_left hosc

/-- Residual viscosity matrix `d_{ij}^R = m_{ij} \max(|R_i|, |R_j|) / n(f_h^n)`. -/
def residualViscosity (m : ι → ι → ℝ) (R : ι → ℝ) (normFactor : ℝ) (i j : ι) : ℝ :=
  m i j * (max |R i| |R j| / normFactor)

/-- Non-negativity of `residualViscosity` when `m_{ij} ≥ 0` and `normFactor ≥ 0`. -/
lemma residualViscosity_nonneg {m : ι → ι → ℝ} {R : ι → ℝ} {normFactor : ℝ}
    (hm : ∀ i j, 0 ≤ m i j) (hn : 0 ≤ normFactor) (i j : ι) :
    0 ≤ residualViscosity m R normFactor i j :=
  mul_nonneg (hm i j) (div_nonneg (le_max_of_le_left (abs_nonneg _)) hn)

/-- Symmetry `d_{ij}^R = d_{ji}^R` when the mass matrix is symmetric (`m_{ij} = m_{ji}`). -/
lemma residualViscosity_symm {m : ι → ι → ℝ} (hm_symm : ∀ i j, m i j = m j i)
    (R : ι → ℝ) (normFactor : ℝ) (i j : ι) :
    residualViscosity m R normFactor i j = residualViscosity m R normFactor j i := by
  simp only [residualViscosity, hm_symm i j, max_comm]

section HighOrderViscosity

variable [DecidableEq ι]

/-- High-order viscosity matrix `d_{ij}^H = \min(d_{ij}^L, d_{ij}^R)` for `j ≠ i`, and
`d_{ii}^H = -\sum_{k \in \mathcal{I}(i) \setminus \{i\}} d_{ik}^H` (`\eqref{eq:dij_H}`). -/
def highOrderViscosity (S : GraphStencil ι) (m c : ι → ι → ℝ) (R : ι → ℝ)
    (normFactor : ℝ) (i j : ι) : ℝ :=
  if j = i then
    -∑ k ∈ (S.stencil i).erase i,
      min (lowOrderViscosity S c i k) (residualViscosity m R normFactor i k)
  else
    min (lowOrderViscosity S c i j) (residualViscosity m R normFactor i j)

/-- Off-diagonal evaluation of `highOrderViscosity` (`j ≠ i`). -/
@[simp] lemma highOrderViscosity_of_ne (S : GraphStencil ι) (m c : ι → ι → ℝ) (R : ι → ℝ)
    (normFactor : ℝ) {i j : ι} (hij : j ≠ i) :
    highOrderViscosity S m c R normFactor i j =
      min (lowOrderViscosity S c i j) (residualViscosity m R normFactor i j) := by
  simp only [highOrderViscosity, hij, ↓reduceIte]

/-- Diagonal evaluation of `highOrderViscosity`. -/
@[simp] lemma highOrderViscosity_self (S : GraphStencil ι) (m c : ι → ι → ℝ) (R : ι → ℝ)
    (normFactor : ℝ) (i : ι) :
    highOrderViscosity S m c R normFactor i i =
      -∑ k ∈ (S.stencil i).erase i, highOrderViscosity S m c R normFactor i k := by
  have hsum : ∑ k ∈ (S.stencil i).erase i,
        min (lowOrderViscosity S c i k) (residualViscosity m R normFactor i k) =
      ∑ k ∈ (S.stencil i).erase i, highOrderViscosity S m c R normFactor i k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [highOrderViscosity_of_ne S m c R normFactor (Finset.ne_of_mem_erase hk)]
  rw [highOrderViscosity]
  simp only [↓reduceIte, hsum]

/-- Non-negativity of off-diagonal high-order viscosity `d_{ij}^H ≥ 0` (`j ≠ i`). -/
lemma highOrderViscosity_nonneg_of_ne (S : GraphStencil ι) {m c : ι → ι → ℝ} {R : ι → ℝ}
    {normFactor : ℝ} (hm : ∀ i j, 0 ≤ m i j) (hn : 0 ≤ normFactor)
    {i j : ι} (hij : j ≠ i) :
    0 ≤ highOrderViscosity S m c R normFactor i j := by
  rw [highOrderViscosity_of_ne S m c R normFactor hij]
  exact le_min (lowOrderViscosity_nonneg_of_ne S c hij)
    (residualViscosity_nonneg hm hn i j)

/-- Off-diagonal upper bound `d_{ij}^H ≤ d_{ij}^L` (`j ≠ i`). -/
lemma highOrderViscosity_le_lowOrderViscosity_of_ne (S : GraphStencil ι) (m c : ι → ι → ℝ)
    (R : ι → ℝ) (normFactor : ℝ) {i j : ι} (hij : j ≠ i) :
    highOrderViscosity S m c R normFactor i j ≤ lowOrderViscosity S c i j := by
  rw [highOrderViscosity_of_ne S m c R normFactor hij]
  exact min_le_left _ _

/-- Symmetry `d_{ij}^H = d_{ji}^H` of the high-order viscosity matrix. -/
lemma highOrderViscosity_symm (S : GraphStencil ι) {m : ι → ι → ℝ}
    (hm_symm : ∀ i j, m i j = m j i) (c : ι → ι → ℝ) (R : ι → ℝ) (normFactor : ℝ) (i j : ι) :
    highOrderViscosity S m c R normFactor i j = highOrderViscosity S m c R normFactor j i := by
  by_cases hij : j = i
  · subst hij; rfl
  · have hji : i ≠ j := Ne.symm hij
    rw [highOrderViscosity_of_ne S m c R normFactor hij,
      highOrderViscosity_of_ne S m c R normFactor hji,
      lowOrderViscosity_symm, residualViscosity_symm hm_symm]

/-- Zero row-sum property `\sum_{j \in \mathcal{I}(i)} d_{ij}^H = 0`. -/
lemma sum_highOrderViscosity_row (S : GraphStencil ι) (m c : ι → ι → ℝ) (R : ι → ℝ)
    (normFactor : ℝ) (i : ι) :
    ∑ j ∈ S.stencil i, highOrderViscosity S m c R normFactor i j = 0 := by
  rw [S.sum_stencil_eq_add_erase, highOrderViscosity_self]
  ring

/-- Zero column-sum property `\sum_{i \in \mathcal{I}(j)} d_{ij}^H = 0`. -/
lemma sum_highOrderViscosity_col (S : GraphStencil ι) {m : ι → ι → ℝ}
    (hm_symm : ∀ i j, m i j = m j i) (c : ι → ι → ℝ) (R : ι → ℝ) (normFactor : ℝ) (j : ι) :
    ∑ i ∈ S.stencil j, highOrderViscosity S m c R normFactor i j = 0 := by
  simp_rw [highOrderViscosity_symm S hm_symm c R normFactor _ j]
  exact sum_highOrderViscosity_row S m c R normFactor j

/-- High-order finite element update equation (`\eqref{eq:HO}`):
`\sum_{j \in \mathcal{I}(i)} m_{ij} f_j^{H, n+1} =
\sum_{j \in \mathcal{I}(i)} m_{ij} f_j^n - \tau_n \sum_{j \in \mathcal{I}(i)} c_{ij} f_j^n +
\tau_n \sum_{j \in \mathcal{I}(i)} d_{ij}^H f_j^n`. -/
def IsHighOrderStep (S : GraphStencil ι) (m c dH : ι → ι → ℝ)
    (τ : ℝ) (f fH : ι → ℝ) : Prop :=
  ∀ i : ι,
    ∑ j ∈ S.stencil i, m i j * fH j =
      ∑ j ∈ S.stencil i, m i j * f j -
      τ * ∑ j ∈ S.stencil i, c i j * f j +
      τ * ∑ j ∈ S.stencil i, dH i j * f j

/-- **Total mass conservation of the high-order scheme**
(`\sum_i m_i f_i^{H, n+1} = \sum_i m_i f_i^n`). -/
theorem IsHighOrderStep.mass_conserving [Fintype ι] {S : GraphStencil ι} {m c dH : ι → ι → ℝ}
    {τ : ℝ} {f fH : ι → ℝ} (hHO : IsHighOrderStep S m c dH τ f fH)
    (hm_symm : ∀ i j, m i j = m j i)
    (hc_col : ∀ j : ι, ∑ i ∈ S.stencil j, c i j = 0)
    (hdH_col : ∀ j : ι, ∑ i ∈ S.stencil j, dH i j = 0) :
    ∑ i : ι, lumpedMass S m i * fH i = ∑ i : ι, lumpedMass S m i * f i := by
  have hlhs : ∑ i : ι, lumpedMass S m i * fH i =
      ∑ i : ι, ∑ j ∈ S.stencil i, m i j * fH j := by
    rw [S.sum_sum_stencil_swap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [lumpedMass_def, Finset.sum_mul, hm_symm _ j]
  have hrhs : ∑ i : ι, lumpedMass S m i * f i =
      ∑ i : ι, ∑ j ∈ S.stencil i, m i j * f j := by
    rw [S.sum_sum_stencil_swap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [lumpedMass_def, Finset.sum_mul, hm_symm _ j]
  rw [hlhs, hrhs]
  have hHO_sum : ∑ i : ι, ∑ j ∈ S.stencil i, m i j * fH j =
      ∑ i : ι, (∑ j ∈ S.stencil i, m i j * f j -
        τ * ∑ j ∈ S.stencil i, c i j * f j +
        τ * ∑ j ∈ S.stencil i, dH i j * f j) :=
    Finset.sum_congr rfl fun i _ ↦ hHO i
  rw [hHO_sum]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hc_sum : ∑ i : ι, ∑ j ∈ S.stencil i, c i j * f j = 0 := by
    rw [S.sum_sum_stencil_swap]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, hc_col j, zero_mul]
  have hd_sum : ∑ i : ι, ∑ j ∈ S.stencil i, dH i j * f j = 0 := by
    rw [S.sum_sum_stencil_swap]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, hdH_col j, zero_mul]
  rw [hc_sum, hd_sum]
  ring

end HighOrderViscosity

end HighOrderResidualViscosity

end Papers.arxiv_2609_28412
