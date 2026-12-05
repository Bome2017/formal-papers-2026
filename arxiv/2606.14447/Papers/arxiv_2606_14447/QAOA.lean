module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Yusuf Tahir, "Dealing with
   locality in QAOA", arXiv:2606.14447, https://arxiv.org/abs/2606.14447. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2606_14447.LocalAlgebra
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge

import Mathlib.Tactic.Ring

/-!
# Standard, Commuting-`XX`, and Scheduled `XX+YY` Transport-Augmented QAOA Circuits

This module defines the MaxCut cost Hamiltonian, baseline QAOA circuits, commuting-`XX`
transport-augmented QAOA circuits, and scheduled `XX+YY` transport-augmented QAOA circuits (via
proper edge colorings from `TauCeti.Combinatorics.SimpleGraph.Coloring.Edge`) from Sections 2 and 3
of Mithilesh Kumar and Yusuf Tahir, *"Dealing with locality in QAOA"* (`arXiv:2606.14447`,
`main.tex:197-377`).

## Main definitions

* `edgeCost`, `maxCutHamiltonian`, `costUnitary`: MaxCut cost Hamiltonian `C` and phase unitary.
* `standardMixerHamiltonian`, `standardMixerUnitary`, `standardQAOAUnitary`:
  baseline QAOA (`main.tex:197-273`).
* `XXMixerParams`, `xxMixerHamiltonian`, `xxMixerUnitary`, `xxQAOAUnitary`, `xxQAOAState`:
  commuting-`XX` intermediate mixer family (Definition, `main.tex:321-346`).
* `XYMixerParams`, `xyEdgeGate`, `xyColorLayer`, `xyMixerUnitary`, `xyQAOAUnitary`:
  scheduled `XX+YY` transport mixer (Definition, `main.tex:348-377`).

## Main results

* `costUnitary_eq_noncommProd`, `xxMixerUnitary_eq_prod`, `standardMixerUnitary_eq_prod`:
  commuting gate factorizations, unitarity, and support containment.
* `xyEdgeGate_mem_unitaryGroup`, `xyColorLayer_mem_unitaryGroup`, `xyMixerUnitary_mem_unitaryGroup`,
  `xyQAOAUnitary_mem_unitaryGroup`: unitarity and support properties of scheduled `XX+YY` mixers.
-/

public section

noncomputable section

open Complex Finset Matrix NormedSpace SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2606_14447

section Sym2Helpers

variable {V : Type*} [DecidableEq V]

/-- The vertex support `{u, v}` of an unordered pair `e = s(u, v) : Sym2 V`. -/
def sym2Finset (e : Sym2 V) : Finset V :=
  Sym2.lift ⟨fun u v ↦ {u, v}, fun _ _ ↦ Finset.pair_comm _ _⟩ e

/-- Support of `s(u, v)` is `{u, v}`. -/
@[simp]
theorem sym2Finset_mk (u v : V) : sym2Finset (s(u, v) : Sym2 V) = {u, v} := by
  rfl

/-- Membership in `sym2Finset e` coincides with membership in `e : Sym2 V`. -/
theorem mem_sym2Finset {e : Sym2 V} {v : V} : v ∈ sym2Finset e ↔ v ∈ e := by
  induction e using Sym2.ind with
  | _ a b => simp [sym2Finset_mk]

end Sym2Helpers

section GraphEdgeHelpers

variable {V : Type*} [Fintype V]

/-- The finite edge set of a graph `G` (without requiring a `[DecidableRel G.Adj]` argument). -/
def graphEdgeFinset (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset

/-- Membership in `graphEdgeFinset G` coincides with membership in `G.edgeSet`. -/
theorem mem_graphEdgeFinset {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ graphEdgeFinset G ↔ e ∈ G.edgeSet := by
  classical
  simp [graphEdgeFinset]

/-- Equality between `graphEdgeFinset G` and `G.edgeFinset` when `[DecidableRel G.Adj]` is given. -/
theorem graphEdgeFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphEdgeFinset G = G.edgeFinset := by
  ext e
  simp [mem_graphEdgeFinset]

/-- The color class `ℳ_k` of edges assigned color `k : Fin q` by a proper edge coloring
`c : G_M.EdgeColoring (Fin q)` (`TauCeti.Combinatorics.SimpleGraph.Coloring.Edge`). -/
def colorClassEdges {q : ℕ} (G_M : SimpleGraph V) (c : G_M.EdgeColoring (Fin q))
    (k : Fin q) : Finset (Sym2 V) := by
  classical
  exact (graphEdgeFinset G_M).filter fun e ↦ ∃ he : e ∈ G_M.edgeSet, c ⟨e, he⟩ = k

/-- Membership in `colorClassEdges`. -/
theorem mem_colorClassEdges {q : ℕ} {G_M : SimpleGraph V} {c : G_M.EdgeColoring (Fin q)}
    {k : Fin q} {e : Sym2 V} :
    e ∈ colorClassEdges G_M c k ↔ ∃ he : e ∈ G_M.edgeSet, c ⟨e, he⟩ = k := by
  classical
  simp only [colorClassEdges, Finset.mem_filter, mem_graphEdgeFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

end GraphEdgeHelpers

section CostAndPauliPairs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two-qubit Pauli `X_u X_v` operator. -/
def pauliXX (u v : V) : QubitOp V := pauliXAt u * pauliXAt v

/-- Two-qubit Pauli `Y_u Y_v` operator. -/
def pauliYY (u v : V) : QubitOp V := pauliYAt u * pauliYAt v

/-- Two-qubit Pauli `Z_u Z_v` operator. -/
def pauliZZ (u v : V) : QubitOp V := pauliZAt u * pauliZAt v

/-- Expansion of `pauliXX u v`. -/
theorem pauliXX_eq (u v : V) : pauliXX u v = pauliXAt u * pauliXAt v := by rfl

/-- Expansion of `pauliYY u v`. -/
theorem pauliYY_eq (u v : V) : pauliYY u v = pauliYAt u * pauliYAt v := by rfl

/-- Expansion of `pauliZZ u v`. -/
theorem pauliZZ_eq (u v : V) : pauliZZ u v = pauliZAt u * pauliZAt v := by rfl

/-- Symmetry `pauliXX u v = pauliXX v u`. -/
theorem pauliXX_comm (u v : V) : pauliXX u v = pauliXX v u :=
  (commute_pauliXAt u v).eq

/-- Symmetry `pauliYY u v = pauliYY v u`. -/
theorem pauliYY_comm (u v : V) : pauliYY u v = pauliYY v u :=
  (commute_pauliYAt u v).eq

/-- Symmetry `pauliZZ u v = pauliZZ v u`. -/
theorem pauliZZ_comm (u v : V) : pauliZZ u v = pauliZZ v u :=
  (commute_pauliZAt u v).eq

/-- Unordered-edge lift of `X_u X_v` to `Sym2 V`. -/
def sym2PauliXX (e : Sym2 V) : QubitOp V :=
  Sym2.lift ⟨pauliXX, pauliXX_comm⟩ e

/-- Unordered-edge lift of `Y_u Y_v` to `Sym2 V`. -/
def sym2PauliYY (e : Sym2 V) : QubitOp V :=
  Sym2.lift ⟨pauliYY, pauliYY_comm⟩ e

/-- Unordered-edge lift of `Z_u Z_v` to `Sym2 V`. -/
def sym2PauliZZ (e : Sym2 V) : QubitOp V :=
  Sym2.lift ⟨pauliZZ, pauliZZ_comm⟩ e

/-- Evaluation of `sym2PauliXX` on `s(u, v)`. -/
@[simp]
theorem sym2PauliXX_mk (u v : V) : sym2PauliXX s(u, v) = pauliXX u v := by rfl

/-- Evaluation of `sym2PauliYY` on `s(u, v)`. -/
@[simp]
theorem sym2PauliYY_mk (u v : V) : sym2PauliYY s(u, v) = pauliYY u v := by rfl

/-- Evaluation of `sym2PauliZZ` on `s(u, v)`. -/
@[simp]
theorem sym2PauliZZ_mk (u v : V) : sym2PauliZZ s(u, v) = pauliZZ u v := by rfl

/-- `pauliXX u v` is Hermitian. -/
theorem pauliXX_isHermitian (u v : V) : (pauliXX u v).IsHermitian := by
  rw [pauliXX_eq, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    (pauliXAt_isHermitian u).eq, (pauliXAt_isHermitian v).eq, (commute_pauliXAt u v).eq]

/-- `pauliYY u v` is Hermitian. -/
theorem pauliYY_isHermitian (u v : V) : (pauliYY u v).IsHermitian := by
  rw [pauliYY_eq, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    (pauliYAt_isHermitian u).eq, (pauliYAt_isHermitian v).eq, (commute_pauliYAt u v).eq]

/-- `pauliZZ u v` is Hermitian. -/
theorem pauliZZ_isHermitian (u v : V) : (pauliZZ u v).IsHermitian := by
  rw [pauliZZ_eq, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    (pauliZAt_isHermitian u).eq, (pauliZAt_isHermitian v).eq, (commute_pauliZAt u v).eq]

/-- `sym2PauliXX e` is Hermitian. -/
theorem sym2PauliXX_isHermitian (e : Sym2 V) : (sym2PauliXX e).IsHermitian := by
  induction e using Sym2.ind with
  | _ u v => exact pauliXX_isHermitian u v

/-- `sym2PauliYY e` is Hermitian. -/
theorem sym2PauliYY_isHermitian (e : Sym2 V) : (sym2PauliYY e).IsHermitian := by
  induction e using Sym2.ind with
  | _ u v => exact pauliYY_isHermitian u v

/-- `pauliXX u v` squares to the identity. -/
@[simp]
theorem pauliXX_mul_self (u v : V) : pauliXX u v * pauliXX u v = 1 := by
  rw [pauliXX_eq]
  calc
    pauliXAt u * pauliXAt v * (pauliXAt u * pauliXAt v)
      = pauliXAt u * (pauliXAt v * pauliXAt u) * pauliXAt v := by simp only [Matrix.mul_assoc]
    _ = pauliXAt u * (pauliXAt u * pauliXAt v) * pauliXAt v := by
        rw [(commute_pauliXAt v u).eq]
    _ = (pauliXAt u * pauliXAt u) * (pauliXAt v * pauliXAt v) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by simp

/-- `pauliYY u v` squares to the identity. -/
@[simp]
theorem pauliYY_mul_self (u v : V) : pauliYY u v * pauliYY u v = 1 := by
  rw [pauliYY_eq]
  calc
    pauliYAt u * pauliYAt v * (pauliYAt u * pauliYAt v)
      = pauliYAt u * (pauliYAt v * pauliYAt u) * pauliYAt v := by simp only [Matrix.mul_assoc]
    _ = pauliYAt u * (pauliYAt u * pauliYAt v) * pauliYAt v := by
        rw [(commute_pauliYAt v u).eq]
    _ = (pauliYAt u * pauliYAt u) * (pauliYAt v * pauliYAt v) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by simp

/-- `pauliZZ u v` squares to the identity. -/
@[simp]
theorem pauliZZ_mul_self (u v : V) : pauliZZ u v * pauliZZ u v = 1 := by
  rw [pauliZZ_eq]
  calc
    pauliZAt u * pauliZAt v * (pauliZAt u * pauliZAt v)
      = pauliZAt u * (pauliZAt v * pauliZAt u) * pauliZAt v := by simp only [Matrix.mul_assoc]
    _ = pauliZAt u * (pauliZAt u * pauliZAt v) * pauliZAt v := by
        rw [(commute_pauliZAt v u).eq]
    _ = (pauliZAt u * pauliZAt u) * (pauliZAt v * pauliZAt v) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by simp

/-- `sym2PauliXX e` squares to the identity. -/
@[simp]
theorem sym2PauliXX_mul_self (e : Sym2 V) : sym2PauliXX e * sym2PauliXX e = 1 := by
  induction e using Sym2.ind with
  | _ u v => exact pauliXX_mul_self u v

/-- All `X_i X_j` terms commute with one another (`main.tex:444`). -/
theorem commute_pauliXX_pauliXX (i j k l : V) : Commute (pauliXX i j) (pauliXX k l) :=
  ((commute_pauliXAt i k).mul_right (commute_pauliXAt i l)).mul_left
    ((commute_pauliXAt j k).mul_right (commute_pauliXAt j l))

/-- Every `X_i X_j` commutes with every single-qubit `X_k` (`main.tex:446`). -/
theorem commute_pauliXX_pauliX (i j k : V) : Commute (pauliXX i j) (pauliXAt k) :=
  (commute_pauliXAt i k).mul_left (commute_pauliXAt j k)

/-- All `sym2PauliXX` terms commute with one another. -/
theorem commute_sym2PauliXX (e₁ e₂ : Sym2 V) : Commute (sym2PauliXX e₁) (sym2PauliXX e₂) := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d => exact commute_pauliXX_pauliXX a b c d

/-- On a single edge `(i, j)` with `i ≠ j`, `X_i X_j` and `Y_i Y_j` commute (`main.tex:457`). -/
theorem commute_pauliXX_pauliYY {i j : V} (hij : i ≠ j) :
    Commute (pauliXX i j) (pauliYY i j) := by
  change pauliXAt i * pauliXAt j * (pauliYAt i * pauliYAt j) =
    pauliYAt i * pauliYAt j * (pauliXAt i * pauliXAt j)
  have hXY_ij : pauliXAt j * pauliYAt i = pauliYAt i * pauliXAt j :=
    (commute_of_supportedOn_singleton_ne hij.symm
      (supportedOn_pauliXAt j) (supportedOn_pauliYAt i)).eq
  have hYX_ij : pauliYAt j * pauliXAt i = pauliXAt i * pauliYAt j :=
    (commute_of_supportedOn_singleton_ne hij.symm
      (supportedOn_pauliYAt j) (supportedOn_pauliXAt i)).eq
  calc
    pauliXAt i * pauliXAt j * (pauliYAt i * pauliYAt j)
      = pauliXAt i * (pauliXAt j * pauliYAt i) * pauliYAt j := by simp only [Matrix.mul_assoc]
    _ = pauliXAt i * (pauliYAt i * pauliXAt j) * pauliYAt j := by rw [hXY_ij]
    _ = (pauliXAt i * pauliYAt i) * (pauliXAt j * pauliYAt j) := by simp only [Matrix.mul_assoc]
    _ = (-(pauliYAt i * pauliXAt i)) * (-(pauliYAt j * pauliXAt j)) := by
        rw [pauliXAt_mul_pauliYAt_anticommute i, pauliXAt_mul_pauliYAt_anticommute j]
    _ = (pauliYAt i * pauliXAt i) * (pauliYAt j * pauliXAt j) := by rw [neg_mul_neg]
    _ = pauliYAt i * (pauliXAt i * pauliYAt j) * pauliXAt j := by simp only [Matrix.mul_assoc]
    _ = pauliYAt i * (pauliYAt j * pauliXAt i) * pauliXAt j := by rw [← hYX_ij]
    _ = pauliYAt i * pauliYAt j * (pauliXAt i * pauliXAt j) := by simp only [Matrix.mul_assoc]

/-- Support of `sym2PauliXX e` is contained in `sym2Finset e`. -/
theorem supportedOn_sym2PauliXX (e : Sym2 V) : SupportedOn (sym2Finset e) (sym2PauliXX e) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [sym2Finset_mk, sym2PauliXX_mk, pauliXX_eq]
    exact ((supportedOn_pauliXAt u).mono (by simp)).mul ((supportedOn_pauliXAt v).mono (by simp))

/-- Support of `sym2PauliYY e` is contained in `sym2Finset e`. -/
theorem supportedOn_sym2PauliYY (e : Sym2 V) : SupportedOn (sym2Finset e) (sym2PauliYY e) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [sym2Finset_mk, sym2PauliYY_mk, pauliYY_eq]
    exact ((supportedOn_pauliYAt u).mono (by simp)).mul ((supportedOn_pauliYAt v).mono (by simp))

/-- Local MaxCut edge cost operator `C_{uv} = (1/2) (I - Z_u Z_v)` (`main.tex:211, 248`). -/
def edgeCost (u v : V) : QubitOp V :=
  (2 : ℂ)⁻¹ • (1 - pauliZZ u v)

/-- Expansion of `edgeCost u v`. -/
theorem edgeCost_eq (u v : V) : edgeCost u v = (2 : ℂ)⁻¹ • (1 - pauliZZ u v) := by rfl

/-- Symmetry `edgeCost u v = edgeCost v u`. -/
theorem edgeCost_comm (u v : V) : edgeCost u v = edgeCost v u := by
  simp only [edgeCost_eq, pauliZZ_comm u v]

/-- Unordered-edge lift of `edgeCost` to `Sym2 V`. -/
def sym2EdgeCost (e : Sym2 V) : QubitOp V :=
  Sym2.lift ⟨edgeCost, edgeCost_comm⟩ e

/-- Evaluation of `sym2EdgeCost` on `s(u, v)`. -/
@[simp]
theorem sym2EdgeCost_mk (u v : V) : sym2EdgeCost s(u, v) = edgeCost u v := by rfl

/-- `edgeCost u v` is Hermitian. -/
theorem edgeCost_isHermitian (u v : V) : (edgeCost u v).IsHermitian := by
  rw [edgeCost_eq, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
    (pauliZZ_isHermitian u v).eq]
  simp

/-- `sym2EdgeCost e` is Hermitian. -/
theorem sym2EdgeCost_isHermitian (e : Sym2 V) : (sym2EdgeCost e).IsHermitian := by
  induction e using Sym2.ind with
  | _ u v => exact edgeCost_isHermitian u v

/-- `edgeCost u v` is an orthogonal projection (`C_{uv}^2 = C_{uv}`). -/
@[simp]
theorem edgeCost_mul_self (u v : V) : edgeCost u v * edgeCost u v = edgeCost u v := by
  rw [edgeCost_eq, smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, pauliZZ_mul_self]
  simp only [Matrix.one_mul, Matrix.mul_one]
  ext σ τ
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `sym2EdgeCost e` is an idempotent projection. -/
@[simp]
theorem sym2EdgeCost_mul_self (e : Sym2 V) : sym2EdgeCost e * sym2EdgeCost e = sym2EdgeCost e := by
  induction e using Sym2.ind with
  | _ u v => exact edgeCost_mul_self u v

/-- All `edgeCost` operators commute with one another. -/
theorem commute_edgeCost (u₁ v₁ u₂ v₂ : V) : Commute (edgeCost u₁ v₁) (edgeCost u₂ v₂) := by
  have hzz : Commute (pauliZZ u₁ v₁) (pauliZZ u₂ v₂) :=
    ((commute_pauliZAt u₁ u₂).mul_right (commute_pauliZAt u₁ v₂)).mul_left
      ((commute_pauliZAt v₁ u₂).mul_right (commute_pauliZAt v₁ v₂))
  change edgeCost u₁ v₁ * edgeCost u₂ v₂ = edgeCost u₂ v₂ * edgeCost u₁ v₁
  simp only [edgeCost_eq, smul_mul_smul_comm, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    hzz.eq]
  ext σ τ
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- All `sym2EdgeCost` operators commute with one another. -/
theorem commute_sym2EdgeCost (e₁ e₂ : Sym2 V) : Commute (sym2EdgeCost e₁) (sym2EdgeCost e₂) := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d => exact commute_edgeCost a b c d

/-- Support of `edgeCost u v` is contained in `{u, v}`. -/
theorem supportedOn_edgeCost (u v : V) : SupportedOn {u, v} (edgeCost u v) := by
  rw [edgeCost_eq, pauliZZ_eq]
  exact ((supportedOn_one {u, v}).sub
    (((supportedOn_pauliZAt u).mono (by simp)).mul
      ((supportedOn_pauliZAt v).mono (by simp)))).smul _

/-- Support of `sym2EdgeCost e` is contained in `sym2Finset e`. -/
theorem supportedOn_sym2EdgeCost (e : Sym2 V) : SupportedOn (sym2Finset e) (sym2EdgeCost e) := by
  induction e using Sym2.ind with
  | _ u v => exact supportedOn_edgeCost u v

/-- The MaxCut cost Hamiltonian `C = ∑_{e ∈ E} C_e` (`main.tex:139, 210`). -/
def maxCutHamiltonian (G : SimpleGraph V) : QubitOp V :=
  ∑ e ∈ graphEdgeFinset G, sym2EdgeCost e

/-- Expansion of `maxCutHamiltonian G` as a sum over `graphEdgeFinset G`. -/
theorem maxCutHamiltonian_eq (G : SimpleGraph V) :
    maxCutHamiltonian G = ∑ e ∈ graphEdgeFinset G, sym2EdgeCost e := by rfl

/-- `maxCutHamiltonian G` is Hermitian. -/
theorem maxCutHamiltonian_isHermitian (G : SimpleGraph V) :
    (maxCutHamiltonian G).IsHermitian := by
  rw [maxCutHamiltonian_eq, Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun e _ ↦ (sym2EdgeCost_isHermitian e).eq

/-- Single-edge cost gate `exp(-i γ C_e)`. -/
def costEdgeGate (e : Sym2 V) (γ : ℝ) : QubitOp V :=
  exp ((-Complex.I * (γ : ℂ)) • sym2EdgeCost e)

/-- Expansion of `costEdgeGate`. -/
theorem costEdgeGate_eq (e : Sym2 V) (γ : ℝ) :
    costEdgeGate e γ = exp ((-Complex.I * (γ : ℂ)) • sym2EdgeCost e) := by rfl

/-- `costEdgeGate e γ` is unitary. -/
theorem costEdgeGate_mem_unitaryGroup (e : Sym2 V) (γ : ℝ) :
    costEdgeGate e γ ∈ unitaryGroup (V → Bool) ℂ :=
  exp_neg_I_mul_real_mem_unitaryGroup (sym2EdgeCost_isHermitian e) γ

/-- `costEdgeGate e γ` is supported on `sym2Finset e`. -/
theorem supportedOn_costEdgeGate (e : Sym2 V) (γ : ℝ) :
    SupportedOn (sym2Finset e) (costEdgeGate e γ) :=
  ((supportedOn_sym2EdgeCost e).smul _).exp

/-- All `costEdgeGate` operators commute with one another. -/
theorem commute_costEdgeGate (e₁ e₂ : Sym2 V) (γ₁ γ₂ : ℝ) :
    Commute (costEdgeGate e₁ γ₁) (costEdgeGate e₂ γ₂) :=
  (((commute_sym2EdgeCost e₁ e₂).smul_left _).smul_right _).exp

/-- `costEdgeGate` is `2π`-periodic in `γ`. -/
theorem costEdgeGate_periodic (e : Sym2 V) (γ : ℝ) :
    costEdgeGate e (γ + 2 * Real.pi) = costEdgeGate e γ := by
  unfold costEdgeGate
  rw [exp_smul_of_mul_self_eq_self (sym2EdgeCost_mul_self e),
    exp_smul_of_mul_self_eq_self (sym2EdgeCost_mul_self e)]
  congr 2
  have harg : -Complex.I * ((γ + 2 * Real.pi : ℝ) : ℂ) =
      -Complex.I * (γ : ℂ) - 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- The MaxCut cost-phase unitary `U(C, γ) = exp(-i γ C)` (`main.tex:205`). -/
def costUnitary (G : SimpleGraph V) (γ : ℝ) : QubitOp V :=
  exp ((-Complex.I * (γ : ℂ)) • maxCutHamiltonian G)

/-- Expansion of `costUnitary`. -/
theorem costUnitary_eq (G : SimpleGraph V) (γ : ℝ) :
    costUnitary G γ = exp ((-Complex.I * (γ : ℂ)) • maxCutHamiltonian G) := by rfl

/-- `costUnitary G γ` is unitary. -/
theorem costUnitary_mem_unitaryGroup (G : SimpleGraph V) (γ : ℝ) :
    costUnitary G γ ∈ unitaryGroup (V → Bool) ℂ :=
  exp_neg_I_mul_real_mem_unitaryGroup (maxCutHamiltonian_isHermitian G) γ

/-- Commuting-product factorization `U(C, γ) = ∏_{e ∈ E} exp(-i γ C_e)` (`main.tex:205, 647`). -/
theorem costUnitary_eq_noncommProd (G : SimpleGraph V) (γ : ℝ) :
    costUnitary G γ =
      (graphEdgeFinset G).noncommProd (fun e ↦ costEdgeGate e γ)
        (fun e₁ _ e₂ _ _ ↦ commute_costEdgeGate e₁ e₂ γ γ) := by
  unfold costUnitary maxCutHamiltonian
  rw [Finset.smul_sum]
  exact Matrix.exp_sum_of_commute (graphEdgeFinset G)
    (fun e ↦ (-Complex.I * (γ : ℂ)) • sym2EdgeCost e)
    (fun e₁ _ e₂ _ _ ↦ ((commute_sym2EdgeCost e₁ e₂).smul_left _).smul_right _)

/-- `costUnitary G γ` is `2π`-periodic in `γ`. -/
theorem costUnitary_periodic (G : SimpleGraph V) (γ : ℝ) :
    costUnitary G (γ + 2 * Real.pi) = costUnitary G γ := by
  rw [costUnitary_eq_noncommProd, costUnitary_eq_noncommProd]
  exact Finset.noncommProd_congr rfl (fun e _ ↦ costEdgeGate_periodic e γ) _

end CostAndPauliPairs

/-- Standard QAOA mixer Hamiltonian `B = ∑_{v ∈ V} X_v` (`main.tex:215`). -/
def standardMixerHamiltonian (V : Type*) [Fintype V] [DecidableEq V] : QubitOp V :=
  ∑ v : V, pauliXAt v

section StandardAndXXQAOA

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-qubit `X` rotation gate `exp(-i β X_v)`. -/
def singleXGate (v : V) (β : ℝ) : QubitOp V :=
  exp ((-Complex.I * (β : ℂ)) • pauliXAt v)

/-- Expansion of `singleXGate`. -/
theorem singleXGate_eq (v : V) (β : ℝ) :
    singleXGate v β = exp ((-Complex.I * (β : ℂ)) • pauliXAt v) := by rfl

/-- `singleXGate v β` is unitary. -/
theorem singleXGate_mem_unitaryGroup (v : V) (β : ℝ) :
    singleXGate v β ∈ unitaryGroup (V → Bool) ℂ :=
  exp_neg_I_mul_real_mem_unitaryGroup (pauliXAt_isHermitian v) β

/-- `singleXGate v β` is supported on `{v}`. -/
theorem supportedOn_singleXGate (v : V) (β : ℝ) : SupportedOn {v} (singleXGate v β) :=
  ((supportedOn_pauliXAt v).smul _).exp

/-- All `singleXGate` operators commute with one another. -/
theorem commute_singleXGate (u v : V) (β₁ β₂ : ℝ) :
    Commute (singleXGate u β₁) (singleXGate v β₂) :=
  (((commute_pauliXAt u v).smul_left _).smul_right _).exp

/-- `singleXGate v β` is `2π`-periodic in `β`. -/
theorem singleXGate_periodic (v : V) (β : ℝ) :
    singleXGate v (β + 2 * Real.pi) = singleXGate v β := by
  unfold singleXGate
  rw [exp_neg_I_mul_of_mul_self_eq_one (pauliXAt_mul_self v),
    exp_neg_I_mul_of_mul_self_eq_one (pauliXAt_mul_self v)]
  have h1 : ((β + 2 * Real.pi : ℝ) : ℂ) = (β : ℂ) + 2 * Real.pi := by push_cast; ring
  rw [h1, Complex.cos_add_two_pi, Complex.sin_add_two_pi]

/-- Defining sum formula for `standardMixerHamiltonian`. -/
theorem standardMixerHamiltonian_eq :
    standardMixerHamiltonian V = ∑ v : V, pauliXAt v := by rfl

/-- `standardMixerHamiltonian V` is Hermitian. -/
theorem standardMixerHamiltonian_isHermitian : (standardMixerHamiltonian V).IsHermitian := by
  rw [standardMixerHamiltonian, Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun v _ ↦ (pauliXAt_isHermitian v).eq

/-- Standard QAOA mixer unitary `U(B, β) = exp(-i β B)` (`main.tex:217`). -/
def standardMixerUnitary (β : ℝ) : QubitOp V :=
  exp ((-Complex.I * (β : ℂ)) • standardMixerHamiltonian V)

/-- `standardMixerUnitary β` is unitary. -/
theorem standardMixerUnitary_mem_unitaryGroup (β : ℝ) :
    standardMixerUnitary (V := V) β ∈ unitaryGroup (V → Bool) ℂ :=
  exp_neg_I_mul_real_mem_unitaryGroup (standardMixerHamiltonian_isHermitian (V := V)) β

/-- Product factorization `U(B, β) = ∏_{v ∈ V} exp(-i β X_v)`. -/
theorem standardMixerUnitary_eq_noncommProd (β : ℝ) :
    standardMixerUnitary (V := V) β =
      Finset.univ.noncommProd (fun v : V ↦ singleXGate v β)
        (fun u _ v _ _ ↦ commute_singleXGate u v β β) := by
  unfold standardMixerUnitary standardMixerHamiltonian
  rw [Finset.smul_sum]
  exact Matrix.exp_sum_of_commute Finset.univ
    (fun v ↦ (-Complex.I * (β : ℂ)) • pauliXAt v)
    (fun u _ v _ _ ↦ ((commute_pauliXAt u v).smul_left _).smul_right _)

/-- `standardMixerUnitary` is `2π`-periodic in `β`. -/
theorem standardMixerUnitary_periodic (β : ℝ) :
    standardMixerUnitary (V := V) (β + 2 * Real.pi) = standardMixerUnitary β := by
  rw [standardMixerUnitary_eq_noncommProd, standardMixerUnitary_eq_noncommProd]
  exact Finset.noncommProd_congr rfl (fun v _ ↦ singleXGate_periodic v β) _

/-- Depth-`p` standard QAOA unitary `U(B, β_p) U(C, γ_p) ⋯ U(B, β_1) U(C, γ_1)`
(`main.tex:221-223`). -/
def standardQAOAUnitary (G : SimpleGraph V) :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → QubitOp V
  | 0, _, _ => 1
  | p + 1, γ, β =>
      (standardMixerUnitary (β (Fin.last p)) * costUnitary G (γ (Fin.last p))) *
        standardQAOAUnitary G p (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc)

/-- Depth-0 standard QAOA unitary is `1`. -/
@[simp]
theorem standardQAOAUnitary_zero (G : SimpleGraph V) (γ β : Fin 0 → ℝ) :
    standardQAOAUnitary G 0 γ β = 1 := by rfl

/-- Recursive step of `standardQAOAUnitary`. -/
theorem standardQAOAUnitary_succ (G : SimpleGraph V) (p : ℕ) (γ β : Fin (p + 1) → ℝ) :
    standardQAOAUnitary G (p + 1) γ β =
      (standardMixerUnitary (β (Fin.last p)) * costUnitary G (γ (Fin.last p))) *
        standardQAOAUnitary G p (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc) := by rfl

/-- `standardQAOAUnitary` is unitary. -/
theorem standardQAOAUnitary_mem_unitaryGroup (G : SimpleGraph V) (p : ℕ)
    (γ β : Fin p → ℝ) :
    standardQAOAUnitary G p γ β ∈ unitaryGroup (V → Bool) ℂ := by
  induction p with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (standardMixerUnitary_mem_unitaryGroup _)
        (costUnitary_mem_unitaryGroup G _))
      (ih _ _)

/-- Parameter bundle for a single commuting-`XX` mixer layer (Definition, `main.tex:321-346`):
a global single-qubit rotation angle `β₀` and per-edge `XX` coupling angles `β_e`. -/
@[ext]
structure XXMixerParams (V : Type*) where
  /-- Global single-qubit `X` mixer angle `β₀`. -/
  singleAngle : ℝ
  /-- Two-qubit `XX` transport angle `β_{ij}` on each unordered pair `s(i, j)`. -/
  edgeAngle : Sym2 V → ℝ

/-- Two-qubit `XX` edge gate `exp(-i θ X_i X_j)` on an unordered pair `e`. -/
def xxEdgeGate (e : Sym2 V) (θ : ℝ) : QubitOp V :=
  exp ((-Complex.I * (θ : ℂ)) • sym2PauliXX e)

/-- Expansion of `xxEdgeGate`. -/
theorem xxEdgeGate_eq (e : Sym2 V) (θ : ℝ) :
    xxEdgeGate e θ = exp ((-Complex.I * (θ : ℂ)) • sym2PauliXX e) := by rfl

/-- `xxEdgeGate e θ` is unitary. -/
theorem xxEdgeGate_mem_unitaryGroup (e : Sym2 V) (θ : ℝ) :
    xxEdgeGate e θ ∈ unitaryGroup (V → Bool) ℂ :=
  exp_neg_I_mul_real_mem_unitaryGroup (sym2PauliXX_isHermitian e) θ

/-- `xxEdgeGate e θ` is supported on `sym2Finset e`. -/
theorem supportedOn_xxEdgeGate (e : Sym2 V) (θ : ℝ) :
    SupportedOn (sym2Finset e) (xxEdgeGate e θ) :=
  ((supportedOn_sym2PauliXX e).smul _).exp

/-- All `xxEdgeGate` operators commute with one another. -/
theorem commute_xxEdgeGate (e₁ e₂ : Sym2 V) (θ₁ θ₂ : ℝ) :
    Commute (xxEdgeGate e₁ θ₁) (xxEdgeGate e₂ θ₂) :=
  (((commute_sym2PauliXX e₁ e₂).smul_left _).smul_right _).exp

/-- `xxEdgeGate e θ` is `2π`-periodic in `θ`. -/
theorem xxEdgeGate_periodic (e : Sym2 V) (θ : ℝ) :
    xxEdgeGate e (θ + 2 * Real.pi) = xxEdgeGate e θ := by
  unfold xxEdgeGate
  rw [exp_neg_I_mul_of_mul_self_eq_one (sym2PauliXX_mul_self e),
    exp_neg_I_mul_of_mul_self_eq_one (sym2PauliXX_mul_self e)]
  have h1 : ((θ + 2 * Real.pi : ℝ) : ℂ) = (θ : ℂ) + 2 * Real.pi := by push_cast; ring
  rw [h1, Complex.cos_add_two_pi, Complex.sin_add_two_pi]

/-- Commuting-`XX` mixer Hamiltonian `H_B(β) = β₀ ∑_j X_j + ∑_{(i,j) ∈ E_new} β_{ij} X_i X_j`
(Definition, `main.tex:329-333`). -/
def xxMixerHamiltonian (G_M : SimpleGraph V) (β : XXMixerParams V) : QubitOp V :=
  (β.singleAngle : ℂ) • standardMixerHamiltonian V +
    ∑ e ∈ graphEdgeFinset G_M, (β.edgeAngle e : ℂ) • sym2PauliXX e

/-- Expansion of `xxMixerHamiltonian`. -/
theorem xxMixerHamiltonian_eq (G_M : SimpleGraph V) (β : XXMixerParams V) :
    xxMixerHamiltonian G_M β =
      (β.singleAngle : ℂ) • standardMixerHamiltonian V +
        ∑ e ∈ graphEdgeFinset G_M, (β.edgeAngle e : ℂ) • sym2PauliXX e := by rfl

/-- `xxMixerHamiltonian G_M β` is Hermitian. -/
theorem xxMixerHamiltonian_isHermitian (G_M : SimpleGraph V) (β : XXMixerParams V) :
    (xxMixerHamiltonian G_M β).IsHermitian := by
  rw [xxMixerHamiltonian_eq, Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul,
    (standardMixerHamiltonian_isHermitian (V := V)).eq, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [conjTranspose_smul, (sym2PauliXX_isHermitian e).eq, Complex.star_def, Complex.conj_ofReal]

/-- Commuting-`XX` mixer unitary `U_B(β) = exp(-i H_B(β))` (Definition, `main.tex:337`). -/
def xxMixerUnitary (G_M : SimpleGraph V) (β : XXMixerParams V) : QubitOp V :=
  exp ((-Complex.I) • xxMixerHamiltonian G_M β)

/-- Expansion of `xxMixerUnitary`. -/
theorem xxMixerUnitary_eq (G_M : SimpleGraph V) (β : XXMixerParams V) :
    xxMixerUnitary G_M β = exp ((-Complex.I) • xxMixerHamiltonian G_M β) := by rfl

/-- `xxMixerUnitary G_M β` is unitary. -/
theorem xxMixerUnitary_mem_unitaryGroup (G_M : SimpleGraph V) (β : XXMixerParams V) :
    xxMixerUnitary G_M β ∈ unitaryGroup (V → Bool) ℂ :=
  exp_neg_I_smul_mem_unitaryGroup (xxMixerHamiltonian_isHermitian G_M β)

/-- Commutation between `standardMixerHamiltonian` and the `XX` edge sum. -/
theorem commute_standardMixer_sym2PauliXX (e : Sym2 V) :
    Commute (standardMixerHamiltonian V) (sym2PauliXX e) := by
  induction e using Sym2.ind with
  | _ u v =>
    unfold standardMixerHamiltonian
    exact Commute.sum_left _ _ _ fun w _ ↦ (commute_pauliXX_pauliX u v w).symm

/-- Factorization of `U_B(β)` into single-qubit and two-qubit commuting factors
(`main.tex:636-642`). -/
theorem xxMixerUnitary_eq_prod (G_M : SimpleGraph V) (β : XXMixerParams V) :
    xxMixerUnitary G_M β =
      standardMixerUnitary β.singleAngle *
        (graphEdgeFinset G_M).noncommProd (fun e ↦ xxEdgeGate e (β.edgeAngle e))
          (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _) := by
  unfold xxMixerUnitary xxMixerHamiltonian
  rw [smul_add, smul_smul, Finset.smul_sum]
  have hcomm_main : Commute ((-Complex.I * (β.singleAngle : ℂ)) • standardMixerHamiltonian V)
      (∑ e ∈ graphEdgeFinset G_M, (-Complex.I) • ((β.edgeAngle e : ℂ) • sym2PauliXX e)) := by
    refine Commute.sum_right _ _ _ fun e _ ↦ ?_
    exact ((commute_standardMixer_sym2PauliXX e).smul_left _).smul_right _ |>.smul_right _
  rw [Matrix.exp_add_of_commute _ _ hcomm_main]
  congr 1
  have hterm : (fun e : Sym2 V ↦ (-Complex.I) • ((β.edgeAngle e : ℂ) • sym2PauliXX e)) =
      (fun e : Sym2 V ↦ (-Complex.I * (β.edgeAngle e : ℂ)) • sym2PauliXX e) := by
    ext e σ τ
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hterm]
  exact Matrix.exp_sum_of_commute (graphEdgeFinset G_M)
    (fun e ↦ (-Complex.I * (β.edgeAngle e : ℂ)) • sym2PauliXX e)
    (fun e₁ _ e₂ _ _ ↦ ((commute_sym2PauliXX e₁ e₂).smul_left _).smul_right _)

/-- Depth-`p` commuting-`XX` transport-augmented QAOA unitary
`U_p = ∏_{ℓ=1}^p U_B(β^{(ℓ)}) U(C, γ_ℓ)` (Definition, `main.tex:342-344, 617`). -/
def xxQAOAUnitary (G G_M : SimpleGraph V) :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → XXMixerParams V) → QubitOp V
  | 0, _, _ => 1
  | p + 1, γ, β =>
      (xxMixerUnitary G_M (β (Fin.last p)) * costUnitary G (γ (Fin.last p))) *
        xxQAOAUnitary G G_M p (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc)

/-- Depth-0 commuting-`XX` QAOA unitary is `1`. -/
@[simp]
theorem xxQAOAUnitary_zero (G G_M : SimpleGraph V) (γ : Fin 0 → ℝ)
    (β : Fin 0 → XXMixerParams V) :
    xxQAOAUnitary G G_M 0 γ β = 1 := by rfl

/-- Recursive step of `xxQAOAUnitary`. -/
theorem xxQAOAUnitary_succ (G G_M : SimpleGraph V) (p : ℕ) (γ : Fin (p + 1) → ℝ)
    (β : Fin (p + 1) → XXMixerParams V) :
    xxQAOAUnitary G G_M (p + 1) γ β =
      (xxMixerUnitary G_M (β (Fin.last p)) * costUnitary G (γ (Fin.last p))) *
        xxQAOAUnitary G G_M p (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc) := by rfl

/-- `xxQAOAUnitary` is unitary. -/
theorem xxQAOAUnitary_mem_unitaryGroup (G G_M : SimpleGraph V) (p : ℕ)
    (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V) :
    xxQAOAUnitary G G_M p γ β ∈ unitaryGroup (V → Bool) ℂ := by
  induction p with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (xxMixerUnitary_mem_unitaryGroup G_M _)
        (costUnitary_mem_unitaryGroup G _))
      (ih _ _)

/-- Depth-`p` commuting-`XX` transport-augmented QAOA state `|γ, β⟩ = U_p |+⟩^{⊗ V}`. -/
def xxQAOAState (G G_M : SimpleGraph V) (p : ℕ) (γ : Fin p → ℝ)
    (β : Fin p → XXMixerParams V) : QubitSpace V :=
  WithLp.toLp 2 (xxQAOAUnitary G G_M p γ β *ᵥ (uniformState V).ofLp)

/-- Expansion of `xxQAOAState`. -/
theorem xxQAOAState_eq (G G_M : SimpleGraph V) (p : ℕ) (γ : Fin p → ℝ)
    (β : Fin p → XXMixerParams V) :
    xxQAOAState G G_M p γ β =
      WithLp.toLp 2 (xxQAOAUnitary G G_M p γ β *ᵥ (uniformState V).ofLp) := by rfl

/-- When `G_M = ⊥` (no transport edges), `xxQAOAUnitary` reduces to `standardQAOAUnitary`. -/
theorem xxQAOAUnitary_bot_eq_standard (G : SimpleGraph V) (p : ℕ) (γ β : Fin p → ℝ) :
    xxQAOAUnitary G ⊥ p γ (fun i ↦ ⟨β i, fun _ ↦ 0⟩) = standardQAOAUnitary G p γ β := by
  induction p with
  | zero => rfl
  | succ k ih =>
    rw [xxQAOAUnitary_succ, standardQAOAUnitary_succ]
    have hmix : xxMixerUnitary (⊥ : SimpleGraph V) ⟨β (Fin.last k), fun _ ↦ 0⟩ =
        standardMixerUnitary (β (Fin.last k)) := by
      rw [xxMixerUnitary_eq_prod]
      have hempty : graphEdgeFinset (⊥ : SimpleGraph V) = ∅ := by
        ext e; simp [mem_graphEdgeFinset]
      simp [hempty]
    rw [hmix, ih]

end StandardAndXXQAOA

section ScheduledXYQAOA

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Parameter bundle for a single scheduled `XX+YY` transport mixer layer
(Definition, `main.tex:348-377`). -/
@[ext]
structure XYMixerParams (V : Type*) where
  /-- Optional single-qubit `X` rotation angles `η_u`. -/
  singleAngle : V → ℝ
  /-- `XX` coupling angles `θ_{ij}^x`. -/
  angleX : Sym2 V → ℝ
  /-- `YY` coupling angles `θ_{ij}^y`. -/
  angleY : Sym2 V → ℝ

/-- Two-qubit `XX+YY` edge gate `exp(-i (θ_x X_i X_j + θ_y Y_i Y_j))` (`main.tex:358-362, 495`). -/
def xyEdgeGate (e : Sym2 V) (θx θy : ℝ) : QubitOp V :=
  exp ((-Complex.I) • ((θx : ℂ) • sym2PauliXX e + (θy : ℂ) • sym2PauliYY e))

/-- Expansion of `xyEdgeGate`. -/
theorem xyEdgeGate_eq (e : Sym2 V) (θx θy : ℝ) :
    xyEdgeGate e θx θy =
      exp ((-Complex.I) • ((θx : ℂ) • sym2PauliXX e + (θy : ℂ) • sym2PauliYY e)) := by rfl

/-- `xyEdgeGate e θx θy` is unitary. -/
theorem xyEdgeGate_mem_unitaryGroup (e : Sym2 V) (θx θy : ℝ) :
    xyEdgeGate e θx θy ∈ unitaryGroup (V → Bool) ℂ := by
  refine exp_neg_I_smul_mem_unitaryGroup ?_
  rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    (sym2PauliXX_isHermitian e).eq, (sym2PauliYY_isHermitian e).eq,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

/-- `xyEdgeGate e θx θy` is supported on `sym2Finset e`. -/
theorem supportedOn_xyEdgeGate (e : Sym2 V) (θx θy : ℝ) :
    SupportedOn (sym2Finset e) (xyEdgeGate e θx θy) :=
  ((((supportedOn_sym2PauliXX e).smul _).add ((supportedOn_sym2PauliYY e).smul _)).smul _).exp

/-- Distinct edges in the same color class of a proper edge coloring have disjoint vertex supports
(each color class `ℳ_k` is a matching, `main.tex:353, 696`). -/
theorem disjoint_sym2Finset_of_mem_colorClassEdges {q : ℕ} {G_M : SimpleGraph V}
    {c : G_M.EdgeColoring (Fin q)} {k : Fin q} {e₁ e₂ : Sym2 V}
    (h₁ : e₁ ∈ colorClassEdges G_M c k) (h₂ : e₂ ∈ colorClassEdges G_M c k) (hne : e₁ ≠ e₂) :
    Disjoint (sym2Finset e₁) (sym2Finset e₂) := by
  obtain ⟨he₁, hc₁⟩ := mem_colorClassEdges.1 h₁
  obtain ⟨he₂, hc₂⟩ := mem_colorClassEdges.1 h₂
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have hsub_ne : (⟨e₁, he₁⟩ : G_M.edgeSet) ≠ ⟨e₂, he₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
  exact c.ne_of_mem hsub_ne (mem_sym2Finset.1 hv₁) (mem_sym2Finset.1 hv₂) (hc₁.trans hc₂.symm)

/-- Gates within the same matching color class pairwise commute. -/
theorem commute_xyEdgeGate_of_mem_colorClass {q : ℕ} {G_M : SimpleGraph V}
    {c : G_M.EdgeColoring (Fin q)} {k : Fin q} (θ : XYMixerParams V) {e₁ e₂ : Sym2 V}
    (h₁ : e₁ ∈ colorClassEdges G_M c k) (h₂ : e₂ ∈ colorClassEdges G_M c k) :
    Commute (xyEdgeGate e₁ (θ.angleX e₁) (θ.angleY e₁))
      (xyEdgeGate e₂ (θ.angleX e₂) (θ.angleY e₂)) := by
  by_cases hne : e₁ = e₂
  · subst hne; exact Commute.refl _
  · exact (supportedOn_xyEdgeGate e₁ _ _).commute_of_disjoint
      (disjoint_sym2Finset_of_mem_colorClassEdges h₁ h₂ hne)
      (supportedOn_xyEdgeGate e₂ _ _)

/-- One matching sublayer `V_k(θ) = ∏_{e ∈ ℳ_k} exp(-i(θ_e^x X_e + θ_e^y Y_e))`
(Definition, `main.tex:355-362`). -/
def xyColorLayer {q : ℕ} (G_M : SimpleGraph V) (c : G_M.EdgeColoring (Fin q))
    (k : Fin q) (θ : XYMixerParams V) : QubitOp V :=
  (colorClassEdges G_M c k).noncommProd
    (fun e ↦ xyEdgeGate e (θ.angleX e) (θ.angleY e))
    (fun _ h₁ _ h₂ _ ↦ commute_xyEdgeGate_of_mem_colorClass θ h₁ h₂)

/-- Expansion of `xyColorLayer`. -/
theorem xyColorLayer_eq {q : ℕ} (G_M : SimpleGraph V) (c : G_M.EdgeColoring (Fin q))
    (k : Fin q) (θ : XYMixerParams V) :
    xyColorLayer G_M c k θ =
      (colorClassEdges G_M c k).noncommProd
        (fun e ↦ xyEdgeGate e (θ.angleX e) (θ.angleY e))
        (fun _ h₁ _ h₂ _ ↦ commute_xyEdgeGate_of_mem_colorClass θ h₁ h₂) := by rfl

/-- `xyColorLayer` is unitary. -/
theorem xyColorLayer_mem_unitaryGroup {q : ℕ} (G_M : SimpleGraph V)
    (c : G_M.EdgeColoring (Fin q)) (k : Fin q) (θ : XYMixerParams V) :
    xyColorLayer G_M c k θ ∈ unitaryGroup (V → Bool) ℂ :=
  noncommProd_mem_unitaryGroup _ _ _ fun e _ ↦ xyEdgeGate_mem_unitaryGroup e _ _

/-- Product of optional single-qubit `X` rotations `∏_{u ∈ V} exp(-i η_u X_u)` (`main.tex:372`). -/
def singleQubitXLayer (η : V → ℝ) : QubitOp V :=
  Finset.univ.noncommProd (fun u ↦ singleXGate u (η u))
    (fun u _ v _ _ ↦ commute_singleXGate u v _ _)

/-- Expansion of `singleQubitXLayer`. -/
theorem singleQubitXLayer_eq (η : V → ℝ) :
    singleQubitXLayer η =
      Finset.univ.noncommProd (fun u ↦ singleXGate u (η u))
        (fun u _ v _ _ ↦ commute_singleXGate u v _ _) := by rfl

/-- `standardMixerUnitary β` coincides with `singleQubitXLayer (fun _ ↦ β)`. -/
theorem standardMixerUnitary_eq_singleQubitXLayer (β : ℝ) :
    standardMixerUnitary (V := V) β = singleQubitXLayer (fun _ ↦ β) :=
  standardMixerUnitary_eq_noncommProd β

/-- `singleQubitXLayer η` is unitary. -/
theorem singleQubitXLayer_mem_unitaryGroup (η : V → ℝ) :
    singleQubitXLayer η ∈ unitaryGroup (V → Bool) ℂ :=
  noncommProd_mem_unitaryGroup _ _ _ fun u _ ↦ singleXGate_mem_unitaryGroup u (η u)

/-- Scheduled `XX+YY` mixer layer `U_B^{XY}(θ) = (∏_{k=1}^q V_k(θ)) (∏_{u ∈ V} exp(-i η_u X_u))`
(Definition, `main.tex:366-374`). -/
def xyMixerUnitary {q : ℕ} (G_M : SimpleGraph V) (c : G_M.EdgeColoring (Fin q))
    (θ : XYMixerParams V) : QubitOp V :=
  ((List.finRange q).map fun k ↦ xyColorLayer G_M c k θ).prod *
    singleQubitXLayer θ.singleAngle

/-- Expansion of `xyMixerUnitary`. -/
theorem xyMixerUnitary_eq {q : ℕ} (G_M : SimpleGraph V) (c : G_M.EdgeColoring (Fin q))
    (θ : XYMixerParams V) :
    xyMixerUnitary G_M c θ =
      ((List.finRange q).map fun k ↦ xyColorLayer G_M c k θ).prod *
        singleQubitXLayer θ.singleAngle := by rfl

/-- `xyMixerUnitary` is unitary. -/
theorem xyMixerUnitary_mem_unitaryGroup {q : ℕ} (G_M : SimpleGraph V)
    (c : G_M.EdgeColoring (Fin q)) (θ : XYMixerParams V) :
    xyMixerUnitary G_M c θ ∈ unitaryGroup (V → Bool) ℂ := by
  refine Submonoid.mul_mem _ ?_ (singleQubitXLayer_mem_unitaryGroup _)
  refine Submonoid.list_prod_mem _ fun U hU ↦ ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hU
  exact xyColorLayer_mem_unitaryGroup G_M c k θ

/-- Depth-`p` scheduled `XX+YY` transport-augmented QAOA unitary
`U_p^{XY} = ∏_{ℓ=1}^p U_B^{XY}(θ^{(ℓ)}) U(C, γ_ℓ)` (`main.tex:680-683`). -/
def xyQAOAUnitary {q : ℕ} (G G_M : SimpleGraph V) (c : G_M.EdgeColoring (Fin q)) :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → XYMixerParams V) → QubitOp V
  | 0, _, _ => 1
  | p + 1, γ, θ =>
      (xyMixerUnitary G_M c (θ (Fin.last p)) * costUnitary G (γ (Fin.last p))) *
        xyQAOAUnitary G G_M c p (fun i ↦ γ i.castSucc) (fun i ↦ θ i.castSucc)

/-- Depth-0 scheduled `XX+YY` QAOA unitary is `1`. -/
@[simp]
theorem xyQAOAUnitary_zero {q : ℕ} (G G_M : SimpleGraph V) (c : G_M.EdgeColoring (Fin q))
    (γ : Fin 0 → ℝ) (θ : Fin 0 → XYMixerParams V) :
    xyQAOAUnitary G G_M c 0 γ θ = 1 := by rfl

/-- Recursive step of `xyQAOAUnitary`. -/
theorem xyQAOAUnitary_succ {q : ℕ} (G G_M : SimpleGraph V) (c : G_M.EdgeColoring (Fin q))
    (p : ℕ) (γ : Fin (p + 1) → ℝ) (θ : Fin (p + 1) → XYMixerParams V) :
    xyQAOAUnitary G G_M c (p + 1) γ θ =
      (xyMixerUnitary G_M c (θ (Fin.last p)) * costUnitary G (γ (Fin.last p))) *
        xyQAOAUnitary G G_M c p (fun i ↦ γ i.castSucc) (fun i ↦ θ i.castSucc) := by rfl

/-- `xyQAOAUnitary` is unitary. -/
theorem xyQAOAUnitary_mem_unitaryGroup {q : ℕ} (G G_M : SimpleGraph V)
    (c : G_M.EdgeColoring (Fin q)) (p : ℕ) (γ : Fin p → ℝ) (θ : Fin p → XYMixerParams V) :
    xyQAOAUnitary G G_M c p γ θ ∈ unitaryGroup (V → Bool) ℂ := by
  induction p with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (xyMixerUnitary_mem_unitaryGroup G_M c _)
        (costUnitary_mem_unitaryGroup G _))
      (ih _ _)

end ScheduledXYQAOA

end Papers.arxiv_2606_14447
