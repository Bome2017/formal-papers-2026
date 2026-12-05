module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Schröeder, Yair Censor, Philipp Süss,
   Karl-Heinz Küfer, "Multi-Criteria Inverse Robustness in Radiotherapy Planning Using
   Semidefinite Programming", arXiv:2601.17750 (v1), https://arxiv.org/abs/2601.17750. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17750.RadiotherapySDP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Variable LP Reconstruction, Efficiency Transfer, and Pareto Navigation

This module formalizes under standard Lean axioms the single-variable linear programming (LP)
reconstruction method, all five efficiency transfer and converse theorems, and the Pareto-front
navigation slice and worst-case front coincidence properties from Sections 3–4 of
`arXiv:2601.17750v1`:

- **Single-variable LP reconstruction**: the feasible radius interval `reconstructRadiusSet` with
  closedness, compactness, upper boundedness, and nonemptiness via `0 ∈ reconstructRadiusSet` over
  arbitrary constraint index types, together with the optimal reconstructed radius
  `reconstructRadius` (`sSup`), the projected point `reconstructPoint`, unique minimization of
  `r ↦ -r`, QCQP feasibility, and preservation of primary clinical objectives.
- **Efficiency transfer and boundary equivalence theorems**: strict and classical Pareto efficiency
  of `reconstructPoint` under strict LP slice efficiency, weak $\varepsilon$-efficiency transfer
  under weak $\varepsilon$-efficiency on the LP slice, nominal-boundary (`r = 0`) weak efficiency
  transfer from the SDP to the QCQP, worst-case (`r = 1`) weak and classical Pareto efficiency
  transfer from the SDP to the QCQP via positive-semidefinite column rigidity, and the converse
  rank-one lift efficiency theorem from the QCQP to the SDP at `r = 1`.
- **Pareto-front navigation and worst-case front coincidence**: fixed-`r` LP slice re-optimization
  dominance and exact coincidence of the SDP and QCQP Pareto fronts and weak Pareto fronts on the
  worst-case slice `y (Sum.inr ()) = -1`, together with non-degenerate `Fin 2` joint-hypothesis
  witnesses for Theorems 3.1–3.5 and `reconstructPoint`.

## Main declarations

- `Papers.arxiv_2601_17750.reconstructRadiusSet`, `Papers.arxiv_2601_17750.reconstructRadius`,
  `Papers.arxiv_2601_17750.reconstructPoint`,
  `Papers.arxiv_2601_17750.reconstructPoint_mem_irQCQPFeasibleSet`,
  `Papers.arxiv_2601_17750.irQCQPObj_reconstructPoint_inl`.
- `Papers.arxiv_2601_17750.isStrictlyEfficient_reconstructPoint_of_isStrictlyEfficient`,
  `Papers.arxiv_2601_17750.isEfficient_reconstructPoint_of_isStrictlyEfficient`,
  `Papers.arxiv_2601_17750.isWeaklyEpsEfficient_reconstructPoint_of_isWeaklyEpsEfficient`,
  `Papers.arxiv_2601_17750.isWeaklyEfficient_of_isWeaklyEfficient_sdp_rob_eq_zero`,
  `Papers.arxiv_2601_17750.isWeaklyEfficient_of_isWeaklyEfficient_sdp_rob_eq_one`,
  `Papers.arxiv_2601_17750.isEfficient_of_isEfficient_sdp_rob_eq_one`,
  `Papers.arxiv_2601_17750.isEfficient_irRankOneLift_of_isEfficient_qcqp_rob_eq_one`.
- `Papers.arxiv_2601_17750.mem_and_irQCQPObj_le_of_robLP_dominates`,
  `Papers.arxiv_2601_17750.paretoFront_irSDP_inter_rob_eq_one`,
  `Papers.arxiv_2601_17750.weakParetoFront_irSDP_inter_rob_eq_one`.
- `Papers.arxiv_2601_17750.exists_fin2_nonRankOne_reconstructPoint_strictlyEfficient`,
  `Papers.arxiv_2601_17750.exists_fin2_boundary_r_zero_and_r_one_witness`.

## Source correspondence

Anchored to `IntervalMatricesInRadiotherapyPlanning.tex`
(`arXiv:2601.17750v1`):

- Section 3 (`\label{recmeth}`, `\label{eq:maxr}`, Figure 1, lines 504–561):
  `reconstructRadiusSet`, `isCompact_reconstructRadiusSet`, `zero_mem_reconstructRadiusSet`,
  `reconstructRadius`, `reconstructPoint`, `reconstructRadius_mem`,
  `isMinOn_neg_reconstructRadius`, `eq_reconstructRadius_of_isMinOn_neg`,
  `reconstructPoint_mem_irQCQPFeasibleSet`, `irQCQPObj_reconstructPoint_inl`.
- Theorem 3.1 (`\label{thmoptstr}`):
  `isStrictlyEfficient_reconstructPoint_of_isStrictlyEfficient`,
  `isEfficient_reconstructPoint_of_isStrictlyEfficient`,
  `isEfficient_reconstructPoint_of_isStrictlyEfficient_unbounded`, and sparse counterparts.
- Theorem 3.2 (`\label{thmoptw}`):
  `isWeaklyEpsEfficient_reconstructPoint_of_isWeaklyEpsEfficient`,
  `isWeaklyEpsEfficient_reconstructPoint_of_isWeaklyEpsEfficient_unbounded`, and sparse
  counterparts.
- Theorem 3.3 (`\label{coroptlb}`): `isWeaklyEfficient_of_isWeaklyEfficient_sdp_rob_eq_zero` and
  sparse counterpart.
- Theorem 3.4 (`\label{coroptub}`): `isWeaklyEfficient_of_isWeaklyEfficient_sdp_rob_eq_one`,
  `isEfficient_of_isEfficient_sdp_rob_eq_one`, and sparse counterparts.
- Theorem 3.5 (`\label{thmoptub}`): `isEfficient_irRankOneLift_of_isEfficient_qcqp_rob_eq_one` and
  sparse counterpart.
- Section 4 (`\label{paretonavmeth}`, lines 604–618): `mem_and_irQCQPObj_le_of_robLP_dominates`,
  `paretoFront_irSDP_inter_rob_eq_one`, `weakParetoFront_irSDP_inter_rob_eq_one`.
- Non-degenerate `Fin 2` witnesses exercising Theorems 3.1–3.5 and `reconstructPoint`:
  `exists_fin2_nonRankOne_reconstructPoint_strictlyEfficient`,
  `exists_fin2_boundary_r_zero_and_r_one_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_17750

open Matrix

/-! ### Single-variable linear programming reconstruction -/

section ReconstructionLP

/-- Feasible set of the single-variable reconstruction linear program minimizing `-r` over
`r ∈ [0, 1]` subject to
`r • (A_δ *ᵥ xPos + A_δ *ᵥ xNeg + b_δ) + A_c *ᵥ xPos - A_c *ᵥ xNeg - b_c ≤ 0`. -/
def reconstructRadiusSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ)
    (xPos xNeg : n → ℝ) : Set ℝ :=
  {r ∈ Set.Icc (0 : ℝ) 1 |
    r • (A_δ *ᵥ xPos + A_δ *ᵥ xNeg + b_δ) + A_c *ᵥ xPos - A_c *ᵥ xNeg - b_c ≤ 0}

theorem reconstructRadiusSet_def {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (xPos xNeg : n → ℝ) :
    reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg =
      {r ∈ Set.Icc (0 : ℝ) 1 |
        r • (A_δ *ᵥ xPos + A_δ *ᵥ xNeg + b_δ) + A_c *ᵥ xPos - A_c *ᵥ xNeg - b_c ≤ 0} := rfl

@[simp, grind =]
theorem mem_reconstructRadiusSet_iff {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {xPos xNeg : n → ℝ} {r : ℝ} :
    r ∈ reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg ↔
      r ∈ Set.Icc (0 : ℝ) 1 ∧
        r • (A_δ *ᵥ xPos + A_δ *ᵥ xNeg + b_δ) + A_c *ᵥ xPos - A_c *ᵥ xNeg - b_c ≤ 0 := Iff.rfl

/-- Inclusion of `reconstructRadiusSet` in `Set.Icc 0 1`. -/
theorem reconstructRadiusSet_subset_Icc {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (xPos xNeg : n → ℝ) :
    reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg ⊆ Set.Icc (0 : ℝ) 1 :=
  fun _ hr ↦ hr.1

/-- `reconstructRadiusSet` is bounded above by `1`. -/
theorem bddAbove_reconstructRadiusSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (xPos xNeg : n → ℝ) :
    BddAbove (reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg) :=
  ⟨1, fun _ hr ↦ hr.1.2⟩

/-- Closedness of `reconstructRadiusSet` over an arbitrary constraint index type `m`. -/
theorem isClosed_reconstructRadiusSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (xPos xNeg : n → ℝ) :
    IsClosed (reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg) := by
  have heq :
      reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg =
        Set.Icc (0 : ℝ) 1 ∩
          ⋂ i : m, {r : ℝ |
            r * ((A_δ *ᵥ xPos + A_δ *ᵥ xNeg + b_δ) i) +
              ((A_c *ᵥ xPos) i - (A_c *ᵥ xNeg) i - b_c i) ≤ 0} := by
    ext r
    simp only [mem_reconstructRadiusSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Pi.le_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by ring_nf
  rw [heq]
  exact isClosed_Icc.inter (isClosed_iInter fun i ↦
    isClosed_le ((continuous_id.mul continuous_const).add continuous_const) continuous_const)

/-- Compactness of `reconstructRadiusSet` over an arbitrary constraint index type `m`. -/
theorem isCompact_reconstructRadiusSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (xPos xNeg : n → ℝ) :
    IsCompact (reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg) :=
  isCompact_Icc.of_isClosed_subset (isClosed_reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg)
    (reconstructRadiusSet_subset_Icc A_c A_δ b_c b_δ xPos xNeg)

/-- Nominal feasibility of `r = 0` in `reconstructRadiusSet` for any sparse-SDP-feasible matrix
under nonnegative offset data `0 ≤ A_δ` and `0 ≤ b_δ`. -/
theorem zero_mem_reconstructRadiusSet_of_sparse {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    (0 : ℝ) ∈ reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) := by
  obtain ⟨hSymm, h00⟩ := isSymm_and_one_of_mem_sparse hZ
  refine ⟨⟨le_rfl, zero_le_one⟩, fun i ↦ ?_⟩
  have hCon := hZ.2.2.1 i
  rw [matInner_irSDPConMatrix_of_isSymm A_c A_δ b_c b_δ i hSymm h00] at hCon
  have hUP : 0 ≤ (A_δ *ᵥ sdpUPos Z) i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hZ.2.2.2.2.2.2.2.2.1 j)
  have hUN : 0 ≤ (A_δ *ᵥ sdpUNeg Z) i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hZ.2.2.2.2.2.2.2.2.2.1 j)
  have hRb : 0 ≤ sdpRob Z * b_δ i := mul_nonneg hZ.2.2.2.2.2.2.2.1 (hb i)
  simp only [zero_smul, zero_add, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at hCon ⊢
  linarith

/-- Nominal feasibility of `r = 0` in `reconstructRadiusSet` for any `Z ∈ irSDPFeasibleSet` under
`0 ≤ A_δ` and `0 ≤ b_δ`. -/
theorem zero_mem_reconstructRadiusSet {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    (0 : ℝ) ∈ reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) :=
  zero_mem_reconstructRadiusSet_of_sparse hA hb
    (irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ)

/-- Nonemptiness of `reconstructRadiusSet` for any sparse-SDP-feasible matrix under `0 ≤ A_δ` and
`0 ≤ b_δ`. -/
theorem nonempty_reconstructRadiusSet_of_sparse {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    (reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)).Nonempty :=
  ⟨0, zero_mem_reconstructRadiusSet_of_sparse hA hb hZ⟩

/-- Nonemptiness of `reconstructRadiusSet` for any `Z ∈ irSDPFeasibleSet` under `0 ≤ A_δ` and
`0 ≤ b_δ`. -/
theorem nonempty_reconstructRadiusSet {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    (reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)).Nonempty :=
  ⟨0, zero_mem_reconstructRadiusSet hA hb hZ⟩

/-- Optimal reconstructed robustness radius `sSup (reconstructRadiusSet ...)` solving the
single-variable reconstruction LP. -/
noncomputable def reconstructRadius {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (xPos xNeg : n → ℝ) : ℝ :=
  sSup (reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg)

theorem reconstructRadius_def {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (xPos xNeg : n → ℝ) :
    reconstructRadius A_c A_δ b_c b_δ xPos xNeg =
      sSup (reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg) := rfl

/-- Reconstructed QCQP candidate `(sdpXPos Z, sdpXNeg Z, reconstructRadius ...)` projected from an
SDP matrix `Z`. -/
noncomputable def reconstructPoint {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    (n → ℝ) × (n → ℝ) × ℝ :=
  (sdpXPos Z, sdpXNeg Z, reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z))

theorem reconstructPoint_def {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    reconstructPoint A_c A_δ b_c b_δ Z =
      (sdpXPos Z, sdpXNeg Z, reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)) := rfl

@[simp, grind =]
theorem reconstructPoint_fst {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    (reconstructPoint A_c A_δ b_c b_δ Z).1 = sdpXPos Z := rfl

@[simp, grind =]
theorem reconstructPoint_snd_fst {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    (reconstructPoint A_c A_δ b_c b_δ Z).2.1 = sdpXNeg Z := rfl

@[simp, grind =]
theorem reconstructPoint_snd_snd {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    (reconstructPoint A_c A_δ b_c b_δ Z).2.2 =
      reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) := rfl

/-- Every feasible radius `r ∈ reconstructRadiusSet` is bounded above by `reconstructRadius`. -/
theorem le_reconstructRadius {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {xPos xNeg : n → ℝ} {r : ℝ}
    (hr : r ∈ reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg) :
    r ≤ reconstructRadius A_c A_δ b_c b_δ xPos xNeg :=
  le_csSup (bddAbove_reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg) hr

/-- Attainment of the supremum `reconstructRadius ∈ reconstructRadiusSet` for any
sparse-SDP-feasible matrix under `0 ≤ A_δ` and `0 ≤ b_δ`. -/
theorem reconstructRadius_mem_of_sparse {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) ∈
      reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) :=
  (isCompact_reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)).sSup_mem
    (nonempty_reconstructRadiusSet_of_sparse hA hb hZ)

/-- Attainment of `reconstructRadius ∈ reconstructRadiusSet` for any `Z ∈ irSDPFeasibleSet` under
`0 ≤ A_δ` and `0 ≤ b_δ`. -/
theorem reconstructRadius_mem {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) ∈
      reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) :=
  reconstructRadius_mem_of_sparse hA hb
    (irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ)

/-- `reconstructRadius` minimizes the linear objective `r ↦ -r` over `reconstructRadiusSet`. -/
theorem isMinOn_neg_reconstructRadius {m n : Type*} [Fintype n]
    (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (xPos xNeg : n → ℝ) :
    IsMinOn (fun r ↦ -r) (reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg)
      (reconstructRadius A_c A_δ b_c b_δ xPos xNeg) :=
  fun _ hr ↦ neg_le_neg (le_reconstructRadius hr)

/-- Uniqueness of `reconstructRadius` as the optimal solution minimizing `r ↦ -r` on
`reconstructRadiusSet` for any sparse-SDP-feasible matrix under `0 ≤ A_δ` and `0 ≤ b_δ`. -/
theorem eq_reconstructRadius_of_isMinOn_neg_of_sparse {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ} {r : ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hr : r ∈ reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z))
    (hmin : IsMinOn (fun t ↦ -t)
      (reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)) r) :
    r = reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) := by
  have hle : r ≤ reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) :=
    le_reconstructRadius hr
  have hge : -r ≤ -reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) :=
    hmin (reconstructRadius_mem_of_sparse hA hb hZ)
  linarith

/-- Uniqueness of `reconstructRadius` as the optimal solution minimizing `r ↦ -r` on
`reconstructRadiusSet` for any `Z ∈ irSDPFeasibleSet` under `0 ≤ A_δ` and `0 ≤ b_δ`. -/
theorem eq_reconstructRadius_of_isMinOn_neg {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ} {r : ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hr : r ∈ reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z))
    (hmin : IsMinOn (fun t ↦ -t)
      (reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)) r) :
    r = reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) :=
  eq_reconstructRadius_of_isMinOn_neg_of_sparse hA hb
    (irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ) hr hmin

/-- Equivalence between QCQP bilinear inequality feasibility at `(xPos, xNeg, r)` with
`r ∈ [0, 1]` and membership `r ∈ reconstructRadiusSet`. -/
theorem mem_reconstructRadiusSet_iff_qcqp_con {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {xPos xNeg : n → ℝ} {r : ℝ} :
    r ∈ reconstructRadiusSet A_c A_δ b_c b_δ xPos xNeg ↔
      r ∈ Set.Icc (0 : ℝ) 1 ∧
        A_c *ᵥ xPos - A_c *ᵥ xNeg + r • (A_δ *ᵥ xPos) + r • (A_δ *ᵥ xNeg) + r • b_δ - b_c ≤ 0 := by
  rw [mem_reconstructRadiusSet_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Pi.le_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Feasibility of the reconstructed point (sparse SDP)**: for `0 ≤ A_δ`, `0 ≤ b_δ`, and
`Z ∈ irSDPSparseFeasibleSet`, the projected triple `reconstructPoint A_c A_δ b_c b_δ Z` is feasible
for `irQCQPFeasibleSet`. -/
theorem reconstructPoint_mem_irQCQPFeasibleSet_of_sparse {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    reconstructPoint A_c A_δ b_c b_δ Z ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
  obtain ⟨hrIcc, hCon⟩ := mem_reconstructRadiusSet_iff_qcqp_con.mp
    (reconstructRadius_mem_of_sparse hA hb hZ)
  exact ⟨hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1, hrIcc, hCon, hZ.2.2.2.1, hZ.2.2.2.2.1⟩

/-- **Feasibility of the reconstructed point**: for `0 ≤ A_δ`, `0 ≤ b_δ`, and
`Z ∈ irSDPFeasibleSet`, `reconstructPoint A_c A_δ b_c b_δ Z` belongs to `irQCQPFeasibleSet`. -/
theorem reconstructPoint_mem_irQCQPFeasibleSet {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    reconstructPoint A_c A_δ b_c b_δ Z ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u :=
  reconstructPoint_mem_irQCQPFeasibleSet_of_sparse hA hb
    (irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ)

/-- Horizontal projection property (sparse SDP): the reconstructed point preserves every clinical
objective `Sum.inl c` of `irSDPObj G Z`. -/
theorem irQCQPObj_reconstructPoint_inl_of_sparse {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) (c : k) :
    irQCQPObj G (reconstructPoint A_c A_δ b_c b_δ Z) (Sum.inl c) =
      irSDPObj G Z (Sum.inl c) := by
  rw [irSDPObj_eq_of_isSymm G (isSymm_and_one_of_mem_sparse hZ).1]
  rfl

/-- Horizontal projection property: for any `Z ∈ irSDPFeasibleSet`, `reconstructPoint` preserves
every clinical objective `Sum.inl c` of `irSDPObj G Z`. -/
theorem irQCQPObj_reconstructPoint_inl {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (c : k) :
    irQCQPObj G (reconstructPoint A_c A_δ b_c b_δ Z) (Sum.inl c) =
      irSDPObj G Z (Sum.inl c) :=
  irQCQPObj_reconstructPoint_inl_of_sparse G
    (irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ) c

end ReconstructionLP

/-! ### Efficiency transfer and boundary equivalence theorems -/

section EfficiencyTheorems

/-- **Strict Pareto efficiency of the projected point (sparse SDP)**: if `0 ≤ A_δ`, `0 ≤ b_δ`,
`Z ∈ irSDPSparseFeasibleSet`, and `(sdpXPos Z, sdpXNeg Z)` is strictly Pareto efficient for the
robustness-level LP at `reconstructRadius`, then `reconstructPoint A_c A_δ b_c b_δ Z` is strictly
Pareto efficient for `irQCQPFeasibleSet`. -/
theorem isStrictlyEfficient_reconstructPoint_of_isStrictlyEfficient_sparse
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hLP : IsStrictlyEfficient
      (robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
        (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
      (robLPObj G) (sdpXPos Z, sdpXNeg Z)) :
    IsStrictlyEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
      (reconstructPoint A_c A_δ b_c b_δ Z) := by
  refine isStrictlyEfficient_iff_eq_of_le.mpr
    ⟨reconstructPoint_mem_irQCQPFeasibleSet_of_sparse hA hb hZ, ?_⟩
  rintro ⟨xPos, xNeg, r⟩ hp hle
  have hr_ge : reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) ≤ r := by
    have hinr := hle (Sum.inr ())
    simp only [irQCQPObj_inr, reconstructPoint_snd_snd] at hinr
    linarith
  obtain ⟨hrIcc, hq_r⟩ := mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet.mp hp
  have hq_rec : (xPos, xNeg) ∈ robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
      (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)) :=
    robLPFeasibleSet_anti hA hb hr_ge hq_r
  have hobj_le : robLPObj G (xPos, xNeg) ≤ robLPObj G (sdpXPos Z, sdpXNeg Z) := fun c ↦
    hle (Sum.inl c)
  have hq_eq : (xPos, xNeg) = (sdpXPos Z, sdpXNeg Z) := hLP.eq_of_le hq_rec hobj_le
  injection hq_eq with hxP hxN
  subst hxP; subst hxN
  have hr_mem : r ∈ reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) :=
    mem_reconstructRadiusSet_iff_qcqp_con.mpr ⟨hrIcc, hp.2.2.2.1⟩
  have hr_le : r ≤ reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) :=
    le_reconstructRadius hr_mem
  have hr_eq : r = reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) :=
    le_antisymm hr_le hr_ge
  simp [reconstructPoint_def, hr_eq]

/-- **Pareto efficiency of the projected point (sparse SDP)**: under strict efficiency of
`(sdpXPos Z, sdpXNeg Z)` on the LP of robustness level `reconstructRadius`, the projected point
`reconstructPoint A_c A_δ b_c b_δ Z` is Pareto efficient for the inverse-robust QCQP. -/
theorem isEfficient_reconstructPoint_of_isStrictlyEfficient_sparse
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hLP : IsStrictlyEfficient
      (robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
        (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
      (robLPObj G) (sdpXPos Z, sdpXNeg Z)) :
    Multiobjective.IsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
      (reconstructPoint A_c A_δ b_c b_δ Z) :=
  (isStrictlyEfficient_reconstructPoint_of_isStrictlyEfficient_sparse hA hb hZ hLP).isEfficient

/-- **Strict Pareto efficiency of the projected point**: if `0 ≤ A_δ`, `0 ≤ b_δ`,
`Z ∈ irSDPFeasibleSet`, and `(sdpXPos Z, sdpXNeg Z)` is strictly Pareto efficient for the LP of
robustness level `reconstructRadius`, then `reconstructPoint A_c A_δ b_c b_δ Z` is strictly Pareto
efficient for `irQCQPFeasibleSet`. -/
theorem isStrictlyEfficient_reconstructPoint_of_isStrictlyEfficient
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hLP : IsStrictlyEfficient
      (robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
        (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
      (robLPObj G) (sdpXPos Z, sdpXNeg Z)) :
    IsStrictlyEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
      (reconstructPoint A_c A_δ b_c b_δ Z) :=
  isStrictlyEfficient_reconstructPoint_of_isStrictlyEfficient_sparse hA hb
    (irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ) hLP

/-- **Pareto efficiency of the projected point**: if `0 ≤ A_δ`, `0 ≤ b_δ`, `Z ∈ irSDPFeasibleSet`,
and `(sdpXPos Z, sdpXNeg Z)` is strictly Pareto efficient for the LP of robustness level
`reconstructRadius`, then `reconstructPoint A_c A_δ b_c b_δ Z` is Pareto efficient for
`irQCQPFeasibleSet`. -/
theorem isEfficient_reconstructPoint_of_isStrictlyEfficient
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hLP : IsStrictlyEfficient
      (robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
        (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
      (robLPObj G) (sdpXPos Z, sdpXNeg Z)) :
    Multiobjective.IsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
      (reconstructPoint A_c A_δ b_c b_δ Z) :=
  (isStrictlyEfficient_reconstructPoint_of_isStrictlyEfficient hA hb hZ hLP).isEfficient

/-- Unbounded-box corollary for strict efficiency of `reconstructPoint` (sparse SDP). -/
theorem isStrictlyEfficient_reconstructPoint_of_isStrictlyEfficient_unbounded_sparse
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hLP : IsStrictlyEfficient
      (robLPUnboundedFeasibleSet A_c A_δ b_c b_δ
        (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
      (robLPObj G) (sdpXPos Z, sdpXNeg Z)) :
    IsStrictlyEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
      (reconstructPoint A_c A_δ b_c b_δ Z) := by
  have hmem : (sdpXPos Z, sdpXNeg Z) ∈ robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
      (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)) :=
    (mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet.mp
      (reconstructPoint_mem_irQCQPFeasibleSet_of_sparse hA hb hZ)).2
  exact isStrictlyEfficient_reconstructPoint_of_isStrictlyEfficient_sparse hA hb hZ
    (hLP.of_subset (robLPFeasibleSet_subset_unbounded _ _ _ _ _ _ _) hmem)

/-- Unbounded-box corollary for Pareto efficiency of `reconstructPoint`. -/
theorem isEfficient_reconstructPoint_of_isStrictlyEfficient_unbounded
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hLP : IsStrictlyEfficient
      (robLPUnboundedFeasibleSet A_c A_δ b_c b_δ
        (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
      (robLPObj G) (sdpXPos Z, sdpXNeg Z)) :
    Multiobjective.IsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
      (reconstructPoint A_c A_δ b_c b_δ Z) :=
  (isStrictlyEfficient_reconstructPoint_of_isStrictlyEfficient_unbounded_sparse hA hb
    (irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ) hLP).isEfficient

/-- **Weak $\varepsilon$-efficiency of the projected point (sparse SDP)**: for `0 ≤ ε`, `0 ≤ A_δ`,
`0 ≤ b_δ`, and `Z ∈ irSDPSparseFeasibleSet`, if `(sdpXPos Z, sdpXNeg Z)` is weakly
$\varepsilon$-efficient for the LP of robustness level `reconstructRadius`, then
`reconstructPoint A_c A_δ b_c b_δ Z` is weakly $\varepsilon$-efficient for `irQCQPFeasibleSet`. -/
theorem isWeaklyEpsEfficient_reconstructPoint_of_isWeaklyEpsEfficient_sparse
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ} {ε : ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hε : 0 ≤ ε) (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hLP : IsWeaklyEpsEfficient
      (robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
        (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
      (robLPObj G) ε (sdpXPos Z, sdpXNeg Z)) :
    IsWeaklyEpsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) ε
      (reconstructPoint A_c A_δ b_c b_δ Z) := by
  refine ⟨reconstructPoint_mem_irQCQPFeasibleSet_of_sparse hA hb hZ, ?_⟩
  rintro ⟨xPos, xNeg, r⟩ hp hdom
  rw [Multiobjective.stronglyDominates_iff] at hdom
  have hr_ge : reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) ≤ r := by
    have hinr := hdom (Sum.inr ())
    simp only [irQCQPObj_inr, reconstructPoint_snd_snd] at hinr
    linarith
  obtain ⟨_, hq_r⟩ := mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet.mp hp
  have hq_rec : (xPos, xNeg) ∈ robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
      (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)) :=
    robLPFeasibleSet_anti hA hb hr_ge hq_r
  exact hLP.2 (xPos, xNeg) hq_rec
    (Multiobjective.stronglyDominates_iff.mpr fun c ↦ hdom (Sum.inl c))

/-- **Weak $\varepsilon$-efficiency of the projected point**: for `0 ≤ ε`, `0 ≤ A_δ`, `0 ≤ b_δ`,
and `Z ∈ irSDPFeasibleSet`, weak $\varepsilon$-efficiency of `(sdpXPos Z, sdpXNeg Z)` on the LP of
robustness level `reconstructRadius` implies weak $\varepsilon$-efficiency of
`reconstructPoint A_c A_δ b_c b_δ Z` on `irQCQPFeasibleSet`. -/
theorem isWeaklyEpsEfficient_reconstructPoint_of_isWeaklyEpsEfficient
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ} {ε : ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hε : 0 ≤ ε) (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hLP : IsWeaklyEpsEfficient
      (robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
        (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
      (robLPObj G) ε (sdpXPos Z, sdpXNeg Z)) :
    IsWeaklyEpsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) ε
      (reconstructPoint A_c A_δ b_c b_δ Z) :=
  isWeaklyEpsEfficient_reconstructPoint_of_isWeaklyEpsEfficient_sparse hε hA hb
    (irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ) hLP

/-- Unbounded-box corollary for weak $\varepsilon$-efficiency of `reconstructPoint` (sparse SDP). -/
theorem isWeaklyEpsEfficient_reconstructPoint_of_isWeaklyEpsEfficient_unbounded_sparse
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ} {ε : ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hε : 0 ≤ ε) (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hLP : IsWeaklyEpsEfficient
      (robLPUnboundedFeasibleSet A_c A_δ b_c b_δ
        (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
      (robLPObj G) ε (sdpXPos Z, sdpXNeg Z)) :
    IsWeaklyEpsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) ε
      (reconstructPoint A_c A_δ b_c b_δ Z) := by
  have hmem : (sdpXPos Z, sdpXNeg Z) ∈ robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
      (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)) :=
    (mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet.mp
      (reconstructPoint_mem_irQCQPFeasibleSet_of_sparse hA hb hZ)).2
  exact isWeaklyEpsEfficient_reconstructPoint_of_isWeaklyEpsEfficient_sparse hε hA hb hZ
    (hLP.of_subset (robLPFeasibleSet_subset_unbounded _ _ _ _ _ _ _) hmem)

/-- Unbounded-box corollary for weak $\varepsilon$-efficiency of `reconstructPoint`. -/
theorem isWeaklyEpsEfficient_reconstructPoint_of_isWeaklyEpsEfficient_unbounded
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ} {ε : ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hε : 0 ≤ ε) (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hLP : IsWeaklyEpsEfficient
      (robLPUnboundedFeasibleSet A_c A_δ b_c b_δ
        (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
      (robLPObj G) ε (sdpXPos Z, sdpXNeg Z)) :
    IsWeaklyEpsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) ε
      (reconstructPoint A_c A_δ b_c b_δ Z) :=
  isWeaklyEpsEfficient_reconstructPoint_of_isWeaklyEpsEfficient_unbounded_sparse hε hA hb
    (irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ) hLP

/-- **Nominal-boundary (`r = 0`) weak efficiency transfer (sparse SDP)**: for `0 ≤ A_δ`, if `Z` is
weakly Pareto efficient for `(irSDPSparseFeasibleSet, irSDPObj G)` and `sdpRob Z = 0`, then
`(sdpXPos Z, sdpXNeg Z, sdpRob Z)` is weakly Pareto efficient for `(irQCQPFeasibleSet, irQCQPObj G)`
with identical objective vector. -/
theorem isWeaklyEfficient_of_isWeaklyEfficient_sdp_sparse_rob_eq_zero
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ)
    (hEff : Multiobjective.IsWeaklyEfficient
      (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) Z)
    (hr0 : sdpRob Z = 0) :
    Multiobjective.IsWeaklyEfficient
      (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
      (sdpXPos Z, sdpXNeg Z, sdpRob Z) ∧
    irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) = irSDPObj G Z := by
  have hZ := hEff.mem
  obtain ⟨hSymm, h00⟩ := isSymm_and_one_of_mem_sparse hZ
  have hfeas : (sdpXPos Z, sdpXNeg Z, sdpRob Z) ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
    rw [mem_irQCQPFeasibleSet_iff]
    refine ⟨hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1, ?_, fun i ↦ ?_, hZ.2.2.2.1, hZ.2.2.2.2.1⟩
    · rw [hr0]; exact ⟨le_rfl, zero_le_one⟩
    · have hCon := hZ.2.2.1 i
      rw [matInner_irSDPConMatrix_of_isSymm A_c A_δ b_c b_δ i hSymm h00, hr0] at hCon
      have hUP : 0 ≤ (A_δ *ᵥ sdpUPos Z) i :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hZ.2.2.2.2.2.2.2.2.1 j)
      have hUN : 0 ≤ (A_δ *ᵥ sdpUNeg Z) i :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hZ.2.2.2.2.2.2.2.2.2.1 j)
      simp only [hr0, zero_smul, add_zero, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hCon ⊢
      linarith
  have hobj : irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) = irSDPObj G Z := by
    rw [irSDPObj_eq_of_isSymm G hSymm, irQCQPObj_def]
  refine ⟨⟨hfeas, fun p hp hdom ↦ ?_⟩, hobj⟩
  rw [hobj, ← irSDPObj_irRankOneLift G p] at hdom
  exact hEff.not_stronglyDominates (irRankOneLift_mem_irSDPSparseFeasibleSet.mp hp) hdom

/-- **Nominal-boundary (`r = 0`) weak efficiency transfer**: for `0 ≤ A_δ`, if `Z` is weakly Pareto
efficient for `(irSDPFeasibleSet, irSDPObj G)` and `sdpRob Z = 0`, then
`(sdpXPos Z, sdpXNeg Z, sdpRob Z)` is weakly Pareto efficient for `(irQCQPFeasibleSet, irQCQPObj G)`
with identical objective vector. -/
theorem isWeaklyEfficient_of_isWeaklyEfficient_sdp_rob_eq_zero
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hA : 0 ≤ A_δ)
    (hEff : Multiobjective.IsWeaklyEfficient
      (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) Z)
    (hr0 : sdpRob Z = 0) :
    Multiobjective.IsWeaklyEfficient
      (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
      (sdpXPos Z, sdpXNeg Z, sdpRob Z) ∧
    irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) = irSDPObj G Z := by
  have hSp := irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hEff.mem
  obtain ⟨hSymm, h00⟩ := isSymm_and_one_of_mem_sparse hSp
  have hfeas : (sdpXPos Z, sdpXNeg Z, sdpRob Z) ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
    rw [mem_irQCQPFeasibleSet_iff]
    refine ⟨hSp.2.2.2.2.2.1, hSp.2.2.2.2.2.2.1, ?_, fun i ↦ ?_, hSp.2.2.2.1, hSp.2.2.2.2.1⟩
    · rw [hr0]; exact ⟨le_rfl, zero_le_one⟩
    · have hCon := hSp.2.2.1 i
      rw [matInner_irSDPConMatrix_of_isSymm A_c A_δ b_c b_δ i hSymm h00, hr0] at hCon
      have hUP : 0 ≤ (A_δ *ᵥ sdpUPos Z) i :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hSp.2.2.2.2.2.2.2.2.1 j)
      have hUN : 0 ≤ (A_δ *ᵥ sdpUNeg Z) i :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hSp.2.2.2.2.2.2.2.2.2.1 j)
      simp only [hr0, zero_smul, add_zero, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hCon ⊢
      linarith
  have hobj : irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) = irSDPObj G Z := by
    rw [irSDPObj_eq_of_isSymm G hSymm, irQCQPObj_def]
  refine ⟨⟨hfeas, fun p hp hdom ↦ ?_⟩, hobj⟩
  rw [hobj, ← irSDPObj_irRankOneLift G p] at hdom
  exact hEff.not_stronglyDominates (irRankOneLift_mem_irSDPFeasibleSet.mp hp) hdom

/-- Positive-semidefinite column rigidity at `sdpRob Z = 1`: for any `Z ∈ irSDPSparseFeasibleSet`
with `sdpRob Z = 1` (requiring no sign assumptions on `A_δ` or `b_δ`), `sdpUPos Z = sdpXPos Z`,
`sdpUNeg Z = sdpXNeg Z`, and `(sdpXPos Z, sdpXNeg Z, sdpRob Z) ∈ irQCQPFeasibleSet`. -/
theorem mem_irQCQPFeasibleSet_of_mem_sparse_rob_eq_one
    {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) (hr1 : sdpRob Z = 1) :
    sdpUPos Z = sdpXPos Z ∧ sdpUNeg Z = sdpXNeg Z ∧
      (sdpXPos Z, sdpXNeg Z, sdpRob Z) ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
  obtain ⟨hSymm, h00⟩ := isSymm_and_one_of_mem_sparse hZ
  have hcol := (col_eq_border_of_posSemidef_border_one_diag_le_one hZ.1 h00 hr1
    hZ.2.2.2.2.2.2.2.2.2.2).2
  have hUP : sdpUPos Z = sdpXPos Z := by
    ext j
    rw [sdpUPos_apply, hcol (Sum.inr (Sum.inl (Sum.inl j))), sdpXPos_apply]
    exact hSymm.apply _ _
  have hUN : sdpUNeg Z = sdpXNeg Z := by
    ext j
    rw [sdpUNeg_apply, hcol (Sum.inr (Sum.inl (Sum.inr j))), sdpXNeg_apply]
    exact hSymm.apply _ _
  refine ⟨hUP, hUN, ?_⟩
  rw [mem_irQCQPFeasibleSet_iff]
  refine ⟨hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1, ?_, fun i ↦ ?_, hZ.2.2.2.1, hZ.2.2.2.2.1⟩
  · rw [hr1]; exact ⟨zero_le_one, le_rfl⟩
  · have hCon := hZ.2.2.1 i
    rw [matInner_irSDPConMatrix_of_isSymm A_c A_δ b_c b_δ i hSymm h00, hUP, hUN, hr1] at hCon
    simpa [hr1] using hCon

/-- **Worst-case (`r = 1`) weak efficiency transfer (sparse SDP)**: if `Z` is weakly Pareto
efficient for `(irSDPSparseFeasibleSet, irSDPObj G)` and `sdpRob Z = 1`, then
`(sdpXPos Z, sdpXNeg Z, sdpRob Z)` is weakly Pareto efficient for `(irQCQPFeasibleSet, irQCQPObj G)`
with identical objective vector. -/
theorem isWeaklyEfficient_of_isWeaklyEfficient_sdp_sparse_rob_eq_one
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hEff : Multiobjective.IsWeaklyEfficient
      (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) Z)
    (hr1 : sdpRob Z = 1) :
    Multiobjective.IsWeaklyEfficient
      (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
      (sdpXPos Z, sdpXNeg Z, sdpRob Z) ∧
    irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) = irSDPObj G Z := by
  have hfeas := (mem_irQCQPFeasibleSet_of_mem_sparse_rob_eq_one hEff.mem hr1).2.2
  have hobj : irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) = irSDPObj G Z := by
    rw [irSDPObj_eq_of_isSymm G (isSymm_and_one_of_mem_sparse hEff.mem).1, irQCQPObj_def]
  refine ⟨⟨hfeas, fun p hp hdom ↦ ?_⟩, hobj⟩
  rw [hobj, ← irSDPObj_irRankOneLift G p] at hdom
  exact hEff.not_stronglyDominates (irRankOneLift_mem_irSDPSparseFeasibleSet.mp hp) hdom

/-- **Worst-case (`r = 1`) weak efficiency transfer**: if `Z` is weakly Pareto efficient for
`(irSDPFeasibleSet, irSDPObj G)` and `sdpRob Z = 1`, then `(sdpXPos Z, sdpXNeg Z, sdpRob Z)` is
weakly Pareto efficient for `(irQCQPFeasibleSet, irQCQPObj G)` with identical objective vector. -/
theorem isWeaklyEfficient_of_isWeaklyEfficient_sdp_rob_eq_one
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hEff : Multiobjective.IsWeaklyEfficient
      (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) Z)
    (hr1 : sdpRob Z = 1) :
    Multiobjective.IsWeaklyEfficient
      (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
      (sdpXPos Z, sdpXNeg Z, sdpRob Z) ∧
    irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) = irSDPObj G Z := by
  have hSp := irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hEff.mem
  have hfeas := (mem_irQCQPFeasibleSet_of_mem_sparse_rob_eq_one hSp hr1).2.2
  have hobj : irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) = irSDPObj G Z := by
    rw [irSDPObj_eq_of_isSymm G (isSymm_and_one_of_mem_sparse hSp).1, irQCQPObj_def]
  refine ⟨⟨hfeas, fun p hp hdom ↦ ?_⟩, hobj⟩
  rw [hobj, ← irSDPObj_irRankOneLift G p] at hdom
  exact hEff.not_stronglyDominates (irRankOneLift_mem_irSDPFeasibleSet.mp hp) hdom

/-- **Worst-case (`r = 1`) Pareto efficiency transfer (sparse SDP)**: if `Z` is Pareto efficient for
`(irSDPSparseFeasibleSet, irSDPObj G)` and `sdpRob Z = 1`, then `(sdpXPos Z, sdpXNeg Z, sdpRob Z)`
is Pareto efficient for `(irQCQPFeasibleSet, irQCQPObj G)` with identical objective vector. -/
theorem isEfficient_of_isEfficient_sdp_sparse_rob_eq_one
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hEff : Multiobjective.IsEfficient
      (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) Z)
    (hr1 : sdpRob Z = 1) :
    Multiobjective.IsEfficient
      (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
      (sdpXPos Z, sdpXNeg Z, sdpRob Z) ∧
    irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) = irSDPObj G Z := by
  have hfeas := (mem_irQCQPFeasibleSet_of_mem_sparse_rob_eq_one hEff.mem hr1).2.2
  have hobj : irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) = irSDPObj G Z := by
    rw [irSDPObj_eq_of_isSymm G (isSymm_and_one_of_mem_sparse hEff.mem).1, irQCQPObj_def]
  refine ⟨Multiobjective.isEfficient_iff.mpr ⟨hfeas, fun p hp hlt ↦ ?_⟩, hobj⟩
  rw [hobj, ← irSDPObj_irRankOneLift G p] at hlt
  exact hEff.not_lt (irRankOneLift_mem_irSDPSparseFeasibleSet.mp hp) hlt

/-- **Worst-case (`r = 1`) Pareto efficiency transfer**: if `Z` is Pareto efficient for
`(irSDPFeasibleSet, irSDPObj G)` and `sdpRob Z = 1`, then `(sdpXPos Z, sdpXNeg Z, sdpRob Z)` is
Pareto efficient for `(irQCQPFeasibleSet, irQCQPObj G)` with identical objective vector. -/
theorem isEfficient_of_isEfficient_sdp_rob_eq_one
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hEff : Multiobjective.IsEfficient
      (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) Z)
    (hr1 : sdpRob Z = 1) :
    Multiobjective.IsEfficient
      (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
      (sdpXPos Z, sdpXNeg Z, sdpRob Z) ∧
    irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) = irSDPObj G Z := by
  have hSp := irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hEff.mem
  have hfeas := (mem_irQCQPFeasibleSet_of_mem_sparse_rob_eq_one hSp hr1).2.2
  have hobj : irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) = irSDPObj G Z := by
    rw [irSDPObj_eq_of_isSymm G (isSymm_and_one_of_mem_sparse hSp).1, irQCQPObj_def]
  refine ⟨Multiobjective.isEfficient_iff.mpr ⟨hfeas, fun p hp hlt ↦ ?_⟩, hobj⟩
  rw [hobj, ← irSDPObj_irRankOneLift G p] at hlt
  exact hEff.not_lt (irRankOneLift_mem_irSDPFeasibleSet.mp hp) hlt

/-- **Converse worst-case (`r = 1`) rank-one lift Pareto efficiency (sparse SDP)**: if `p` is Pareto
efficient for `(irQCQPFeasibleSet, irQCQPObj G)` with `p.2.2 = 1`, then its rank-one lift
`irRankOneLift p.1 p.2.1 p.2.2` is Pareto efficient for `(irSDPSparseFeasibleSet, irSDPObj G)`. -/
theorem isEfficient_irRankOneLift_of_isEfficient_qcqp_rob_eq_one_sparse
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {p : (n → ℝ) × (n → ℝ) × ℝ}
    (hEff : Multiobjective.IsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) p)
    (hr1 : p.2.2 = 1) :
    Multiobjective.IsEfficient (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G)
      (irRankOneLift p.1 p.2.1 p.2.2) := by
  rw [Multiobjective.isEfficient_iff]
  refine ⟨irRankOneLift_mem_irSDPSparseFeasibleSet.mp hEff.mem, fun Z hZ hlt ↦ ?_⟩
  rw [irSDPObj_irRankOneLift] at hlt
  obtain ⟨hSymm, _⟩ := isSymm_and_one_of_mem_sparse hZ
  have hRob_ge : 1 ≤ sdpRob Z := by
    have hinr := hlt.le (Sum.inr ())
    rw [irSDPObj_eq_of_isSymm G hSymm, Sum.elim_inr, irQCQPObj_inr, hr1] at hinr
    linarith
  have hRob_eq : sdpRob Z = 1 := le_antisymm (sdpRob_mem_Icc_of_sparse hZ).2 hRob_ge
  have hq_mem := (mem_irQCQPFeasibleSet_of_mem_sparse_rob_eq_one hZ hRob_eq).2.2
  have hobj : irSDPObj G Z = irQCQPObj G (sdpXPos Z, sdpXNeg Z, sdpRob Z) := by
    rw [irSDPObj_eq_of_isSymm G hSymm, irQCQPObj_def]
  rw [hobj] at hlt
  exact hEff.not_lt hq_mem hlt

/-- **Converse worst-case (`r = 1`) rank-one lift Pareto efficiency**: if `p` is Pareto efficient
for `(irQCQPFeasibleSet, irQCQPObj G)` with `p.2.2 = 1`, then `irRankOneLift p.1 p.2.1 p.2.2` is
Pareto efficient for `(irSDPFeasibleSet, irSDPObj G)`. -/
theorem isEfficient_irRankOneLift_of_isEfficient_qcqp_rob_eq_one
    {k m n : Type*} [Fintype n] {G : Matrix k n ℝ}
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {p : (n → ℝ) × (n → ℝ) × ℝ}
    (hEff : Multiobjective.IsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) p)
    (hr1 : p.2.2 = 1) :
    Multiobjective.IsEfficient (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G)
      (irRankOneLift p.1 p.2.1 p.2.2) :=
  (isEfficient_irRankOneLift_of_isEfficient_qcqp_rob_eq_one_sparse hEff hr1).of_subset
    (irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u)
    (irRankOneLift_mem_irSDPFeasibleSet.mp hEff.mem)

/-- Any feasible QCQP solution `p` achieving full robustness `p.2.2 = 1` lifts via `irRankOneLift`
to a weakly Pareto-efficient matrix of `irSDPSparseFeasibleSet` (minimizing the robustness criterion
`Sum.inr ()`). -/
theorem isWeaklyEfficient_irRankOneLift_of_mem_qcqp_rob_eq_one_sparse
    {k m n : Type*} [Fintype n] (G : Matrix k n ℝ)
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {p : (n → ℝ) × (n → ℝ) × ℝ}
    (hp : p ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (hr1 : p.2.2 = 1) :
    Multiobjective.IsWeaklyEfficient (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G)
      (irRankOneLift p.1 p.2.1 p.2.2) := by
  rw [Multiobjective.isWeaklyEfficient_iff]
  refine ⟨irRankOneLift_mem_irSDPSparseFeasibleSet.mp hp, fun Z hZ hdom ↦ ?_⟩
  have hinr := Multiobjective.stronglyDominates_iff.mp hdom (Sum.inr ())
  rw [irSDPObj_irRankOneLift, irQCQPObj_inr, hr1,
    irSDPObj_eq_of_isSymm G (isSymm_and_one_of_mem_sparse hZ).1, Sum.elim_inr] at hinr
  have hrob := (sdpRob_mem_Icc_of_sparse hZ).2
  linarith

/-- Any feasible QCQP solution `p` with `p.2.2 = 1` lifts via `irRankOneLift` to a weakly
Pareto-efficient matrix of `irSDPFeasibleSet`. -/
theorem isWeaklyEfficient_irRankOneLift_of_mem_qcqp_rob_eq_one
    {k m n : Type*} [Fintype n] (G : Matrix k n ℝ)
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {p : (n → ℝ) × (n → ℝ) × ℝ}
    (hp : p ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (hr1 : p.2.2 = 1) :
    Multiobjective.IsWeaklyEfficient (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G)
      (irRankOneLift p.1 p.2.1 p.2.2) :=
  (isWeaklyEfficient_irRankOneLift_of_mem_qcqp_rob_eq_one_sparse G hp hr1).of_subset
    (irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u)
    (irRankOneLift_mem_irSDPFeasibleSet.mp hp)

end EfficiencyTheorems

/-! ### Pareto-front navigation and worst-case front coincidence -/

section ParetoNavigation

/-- **Fixed-`r` LP slice re-optimization**: if `r ∈ [0, 1]` and `(xPos', xNeg')` is feasible for
`robLPFeasibleSet ... r` with `robLPObj G (xPos', xNeg') ≤ robLPObj G (xPos, xNeg)`, then
`(xPos', xNeg', r)` is feasible for `irQCQPFeasibleSet` and weakly dominates `(xPos, xNeg, r)`
across all `k ⊕ Unit` criteria. -/
theorem mem_and_irQCQPObj_le_of_robLP_dominates {k m n : Type*} [Fintype n]
    {G : Matrix k n ℝ} {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {xPos xNeg xPos' xNeg' : n → ℝ} {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hq' : (xPos', xNeg') ∈ robLPFeasibleSet A_c A_δ b_c b_δ ℓ u r)
    (hdom : robLPObj G (xPos', xNeg') ≤ robLPObj G (xPos, xNeg)) :
    (xPos', xNeg', r) ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
      irQCQPObj G (xPos', xNeg', r) ≤ irQCQPObj G (xPos, xNeg, r) := by
  refine ⟨mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet.mpr ⟨hr, hq'⟩, ?_⟩
  rintro (c | ⟨⟩)
  · exact hdom c
  · exact le_rfl

/-- **Worst-case (`r = 1`) Pareto-front coincidence (sparse SDP)**: the worst-case slice
`y (Sum.inr ()) = -1` of the sparse SDP Pareto front coincides with the worst-case slice of the
inverse-robust QCQP Pareto front. -/
theorem paretoFront_irSDPSparse_inter_rob_eq_one {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    {y ∈ Multiobjective.paretoFront
        (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) | y (Sum.inr ()) = -1} =
      {y ∈ Multiobjective.paretoFront
        (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) | y (Sum.inr ()) = -1} := by
  ext y
  simp only [Set.mem_ofPred_eq, Multiobjective.mem_paretoFront_iff]
  constructor
  · rintro ⟨⟨Z, hEff, rfl⟩, hy⟩
    have hr1 : sdpRob Z = 1 := by
      rw [irSDPObj_eq_of_isSymm G (isSymm_and_one_of_mem_sparse hEff.mem).1, Sum.elim_inr] at hy
      linarith
    obtain ⟨hPEff, hobj⟩ := isEfficient_of_isEfficient_sdp_sparse_rob_eq_one hEff hr1
    exact ⟨⟨_, hPEff, hobj⟩, hy⟩
  · rintro ⟨⟨p, hPEff, rfl⟩, hy⟩
    have hr1 : p.2.2 = 1 := by
      rw [irQCQPObj_inr] at hy; linarith
    exact ⟨⟨irRankOneLift p.1 p.2.1 p.2.2,
      isEfficient_irRankOneLift_of_isEfficient_qcqp_rob_eq_one_sparse hPEff hr1,
      irSDPObj_irRankOneLift G p⟩, hy⟩

/-- **Worst-case (`r = 1`) Pareto-front coincidence**: the worst-case slice `y (Sum.inr ()) = -1` of
the full radiotherapy SDP Pareto front coincides with the worst-case slice of the inverse-robust
QCQP Pareto front. -/
theorem paretoFront_irSDP_inter_rob_eq_one {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    {y ∈ Multiobjective.paretoFront
        (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) | y (Sum.inr ()) = -1} =
      {y ∈ Multiobjective.paretoFront
        (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) | y (Sum.inr ()) = -1} := by
  ext y
  simp only [Set.mem_ofPred_eq, Multiobjective.mem_paretoFront_iff]
  constructor
  · rintro ⟨⟨Z, hEff, rfl⟩, hy⟩
    have hSp := irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hEff.mem
    have hr1 : sdpRob Z = 1 := by
      rw [irSDPObj_eq_of_isSymm G (isSymm_and_one_of_mem_sparse hSp).1, Sum.elim_inr] at hy
      linarith
    obtain ⟨hPEff, hobj⟩ := isEfficient_of_isEfficient_sdp_rob_eq_one hEff hr1
    exact ⟨⟨_, hPEff, hobj⟩, hy⟩
  · rintro ⟨⟨p, hPEff, rfl⟩, hy⟩
    have hr1 : p.2.2 = 1 := by
      rw [irQCQPObj_inr] at hy; linarith
    exact ⟨⟨irRankOneLift p.1 p.2.1 p.2.2,
      isEfficient_irRankOneLift_of_isEfficient_qcqp_rob_eq_one hPEff hr1,
      irSDPObj_irRankOneLift G p⟩, hy⟩

/-- **Worst-case (`r = 1`) weak Pareto-front coincidence (sparse SDP)**: the worst-case slice
`y (Sum.inr ()) = -1` of the sparse SDP weak Pareto front coincides with the worst-case slice of the
QCQP weak Pareto front. -/
theorem weakParetoFront_irSDPSparse_inter_rob_eq_one {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    {y ∈ Multiobjective.weakParetoFront
        (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) | y (Sum.inr ()) = -1} =
      {y ∈ Multiobjective.weakParetoFront
        (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) | y (Sum.inr ()) = -1} := by
  ext y
  simp only [Set.mem_ofPred_eq, Multiobjective.mem_weakParetoFront_iff]
  constructor
  · rintro ⟨⟨Z, hEff, rfl⟩, hy⟩
    have hr1 : sdpRob Z = 1 := by
      rw [irSDPObj_eq_of_isSymm G (isSymm_and_one_of_mem_sparse hEff.mem).1, Sum.elim_inr] at hy
      linarith
    obtain ⟨hPEff, hobj⟩ := isWeaklyEfficient_of_isWeaklyEfficient_sdp_sparse_rob_eq_one hEff hr1
    exact ⟨⟨_, hPEff, hobj⟩, hy⟩
  · rintro ⟨⟨p, hPEff, rfl⟩, hy⟩
    have hr1 : p.2.2 = 1 := by
      rw [irQCQPObj_inr] at hy; linarith
    exact ⟨⟨irRankOneLift p.1 p.2.1 p.2.2,
      isWeaklyEfficient_irRankOneLift_of_mem_qcqp_rob_eq_one_sparse G hPEff.mem hr1,
      irSDPObj_irRankOneLift G p⟩, hy⟩

/-- **Worst-case (`r = 1`) weak Pareto-front coincidence**: the worst-case slice
`y (Sum.inr ()) = -1` of the full radiotherapy SDP weak Pareto front coincides with the worst-case
slice of the QCQP weak Pareto front. -/
theorem weakParetoFront_irSDP_inter_rob_eq_one {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    {y ∈ Multiobjective.weakParetoFront
        (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) | y (Sum.inr ()) = -1} =
      {y ∈ Multiobjective.weakParetoFront
        (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) | y (Sum.inr ()) = -1} := by
  ext y
  simp only [Set.mem_ofPred_eq, Multiobjective.mem_weakParetoFront_iff]
  constructor
  · rintro ⟨⟨Z, hEff, rfl⟩, hy⟩
    have hSp := irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hEff.mem
    have hr1 : sdpRob Z = 1 := by
      rw [irSDPObj_eq_of_isSymm G (isSymm_and_one_of_mem_sparse hSp).1, Sum.elim_inr] at hy
      linarith
    obtain ⟨hPEff, hobj⟩ := isWeaklyEfficient_of_isWeaklyEfficient_sdp_rob_eq_one hEff hr1
    exact ⟨⟨_, hPEff, hobj⟩, hy⟩
  · rintro ⟨⟨p, hPEff, rfl⟩, hy⟩
    have hr1 : p.2.2 = 1 := by
      rw [irQCQPObj_inr] at hy; linarith
    exact ⟨⟨irRankOneLift p.1 p.2.1 p.2.2,
      isWeaklyEfficient_irRankOneLift_of_mem_qcqp_rob_eq_one G hPEff.mem hr1,
      irSDPObj_irRankOneLift G p⟩, hy⟩

end ParetoNavigation

/-! ### Non-degenerate `Fin 2` joint-hypothesis witnesses -/

section Fin2Witnesses

/-- **Non-degenerate `Fin 2` non-rank-one reconstruction witness**: on `Fin 2`
(`Nontrivial (Fin 2)`), strictly positive interval data `A_δ > 0`, `b_δ > 0`, `ℓ < u`, objective
matrix `G = -1`, and the non-rank-one convex combination
`Z = 2⁻¹ • irRankOneLift ![2, 2] ![0, 0] 0 + 2⁻¹ • irRankOneLift ![0, 0] ![0, 0] (1 / 2)`
satisfy `Z ∈ irSDPFeasibleSet`, `sdpUPos Z ≠ sdpRob Z • sdpXPos Z`,
`0 < sdpRob Z < reconstructRadius ... = 1 / 2 < 1`, strict Pareto efficiency of
`(sdpXPos Z, sdpXNeg Z)` on the LP slice at `reconstructRadius`, and hence strict, classical, and
weak `0`-Pareto efficiency of `reconstructPoint` on `irQCQPFeasibleSet`. -/
theorem exists_fin2_nonRankOne_reconstructPoint_strictlyEfficient :
    ∃ (A_c A_δ : Matrix (Fin 2) (Fin 2) ℝ) (b_c b_δ : Fin 2 → ℝ) (ℓ u : Fin 2 → ℝ)
      (G : Matrix (Fin 2) (Fin 2) ℝ)
      (Z : Matrix (Unit ⊕ IRVarIdx (Fin 2)) (Unit ⊕ IRVarIdx (Fin 2)) ℝ),
      0 < A_δ ∧ 0 < b_δ ∧ ℓ < u ∧
      Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
      sdpUPos Z ≠ sdpRob Z • sdpXPos Z ∧
      0 < reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) ∧
      reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) < 1 ∧
      IsStrictlyEfficient
        (robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
          (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
        (robLPObj G) (sdpXPos Z, sdpXNeg Z) ∧
      IsStrictlyEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
        (reconstructPoint A_c A_δ b_c b_δ Z) ∧
      Multiobjective.IsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
        (reconstructPoint A_c A_δ b_c b_δ Z) ∧
      IsWeaklyEpsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) 0
        (reconstructPoint A_c A_δ b_c b_δ Z) := by
  let A_c : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
  let A_δ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  let b_c : Fin 2 → ℝ := ![5 / 2, 5 / 2]
  let b_δ : Fin 2 → ℝ := ![1, 1]
  let ℓ : Fin 2 → ℝ := ![0, 0]
  let u : Fin 2 → ℝ := ![2, 2]
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -1]
  let Z₁ := irRankOneLift (![2, 2] : Fin 2 → ℝ) ![0, 0] 0
  let Z₂ := irRankOneLift (![0, 0] : Fin 2 → ℝ) ![0, 0] (1 / 2)
  let Z : Matrix (Unit ⊕ IRVarIdx (Fin 2)) (Unit ⊕ IRVarIdx (Fin 2)) ℝ :=
    (2⁻¹ : ℝ) • Z₁ + (2⁻¹ : ℝ) • Z₂
  have hp₁ : ((![2, 2] : Fin 2 → ℝ), (![0, 0] : Fin 2 → ℝ), (0 : ℝ)) ∈
      irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
    rw [mem_irQCQPFeasibleSet_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num,
      ⟨le_rfl, zero_le_one⟩, fun i ↦ by fin_cases i <;>
        (simp only [A_c, A_δ, b_c, b_δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num),
      fun j ↦ by fin_cases j <;> norm_num [ℓ], fun j ↦ by fin_cases j <;> norm_num [u]⟩
  have hp₂ : ((![0, 0] : Fin 2 → ℝ), (![0, 0] : Fin 2 → ℝ), (1 / 2 : ℝ)) ∈
      irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
    rw [mem_irQCQPFeasibleSet_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num,
      ⟨by norm_num, by norm_num⟩, fun i ↦ by fin_cases i <;>
        (simp only [A_c, A_δ, b_c, b_δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num),
      fun j ↦ by fin_cases j <;> norm_num [ℓ], fun j ↦ by fin_cases j <;> norm_num [u]⟩
  have hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u :=
    convex_irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u
      (irRankOneLift_mem_irSDPFeasibleSet.mp hp₁)
      (irRankOneLift_mem_irSDPFeasibleSet.mp hp₂) (by norm_num) (by norm_num) (by norm_num)
  have hAδ : 0 < A_δ := Pi.lt_def.mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A_δ],
    0, Pi.lt_def.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [A_δ], 0, by norm_num [A_δ]⟩⟩
  have hbδ : 0 < b_δ := Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [b_δ],
    0, by norm_num [b_δ]⟩
  have hlu : ℓ < u := Pi.lt_def.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [ℓ, u],
    0, by norm_num [ℓ, u]⟩
  have hXP : sdpXPos Z = ![1, 1] := by
    ext j
    fin_cases j <;>
      · simp only [Z, Z₁, Z₂, sdpXPos_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          irRankOneLift_def, Matrix.vecMulVec_apply, irLiftVec_inl, irLiftVec_posVar]
        norm_num
  have hXN : sdpXNeg Z = ![0, 0] := by
    ext j
    fin_cases j <;>
      · simp only [Z, Z₁, Z₂, sdpXNeg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          irRankOneLift_def, Matrix.vecMulVec_apply, irLiftVec_inl, irLiftVec_negVar]
        norm_num
  have hneq : sdpUPos Z ≠ sdpRob Z • sdpXPos Z := by
    intro hne
    have h0 := congr_fun hne 0
    simp only [Z, Z₁, Z₂, sdpUPos_apply, sdpXPos_apply, sdpRob_def, Matrix.add_apply,
      Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, irRankOneLift_def, Matrix.vecMulVec_apply,
      irLiftVec_inl, irLiftVec_posVar, irLiftVec_robVar, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hhalf_mem : (1 / 2 : ℝ) ∈ reconstructRadiusSet A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) := by
    rw [mem_reconstructRadiusSet_iff, hXP, hXN]
    refine ⟨⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩
    fin_cases i <;>
      · simp only [A_c, A_δ, b_c, b_δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        norm_num
  have hrad : reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z) = 1 / 2 := by
    apply le_antisymm
    · refine csSup_le ⟨1 / 2, hhalf_mem⟩ fun r hr ↦ ?_
      have h0 := hr.2 0
      rw [hXP, hXN] at h0
      simp only [A_c, A_δ, b_c, b_δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h0
      linarith
    · exact le_reconstructRadius hhalf_mem
  have hLP :
      IsStrictlyEfficient
        (robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
          (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
        (robLPObj G) (sdpXPos Z, sdpXNeg Z) := by
    rw [hrad, isStrictlyEfficient_iff_eq_of_le]
    refine ⟨(mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet.mp ?_).2, fun ⟨xP, xN⟩ hq hle ↦ ?_⟩
    · rw [← hrad]
      exact reconstructPoint_mem_irQCQPFeasibleSet hAδ.le hbδ.le hZ
    · have hle0 := hle 0
      have hle1 := hle 1
      rw [hXP, hXN] at hle0 hle1
      simp only [robLPObj_apply, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply] at hle0 hle1
      have hcon0 := hq.2.2.1 0
      simp only [A_c, A_δ, b_c, b_δ, upperMatR_apply, lowerMatR_apply, lowerVecR_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.sub_apply] at hcon0
      have hxN0 : 0 ≤ xN 0 := hq.2.1 0
      have hxN1 : 0 ≤ xN 1 := hq.2.1 1
      have hxP0_eq : xP 0 = 1 := by linarith
      have hxP1_eq : xP 1 = 1 := by linarith
      have hxN0_eq : xN 0 = 0 := by linarith
      have hxN1_eq : xN 1 = 0 := by linarith
      rw [hXP, hXN]
      ext i
      · fin_cases i <;> simp [hxP0_eq, hxP1_eq]
      · fin_cases i <;> simp [hxN0_eq, hxN1_eq]
  have hStrictQCQP :=
    isStrictlyEfficient_reconstructPoint_of_isStrictlyEfficient hAδ.le hbδ.le hZ hLP
  have hWeak0LP :
      IsWeaklyEpsEfficient
        (robLPFeasibleSet A_c A_δ b_c b_δ ℓ u
          (reconstructRadius A_c A_δ b_c b_δ (sdpXPos Z) (sdpXNeg Z)))
        (robLPObj G) 0 (sdpXPos Z, sdpXNeg Z) :=
    isWeaklyEpsEfficient_zero_iff.mpr hLP.isEfficient.isWeaklyEfficient
  have hWeak0QCQP :=
    isWeaklyEpsEfficient_reconstructPoint_of_isWeaklyEpsEfficient le_rfl hAδ.le hbδ.le hZ hWeak0LP
  exact ⟨A_c, A_δ, b_c, b_δ, ℓ, u, G, Z, hAδ, hbδ, hlu, hZ, hneq,
    by linarith, by linarith, hLP, hStrictQCQP, hStrictQCQP.isEfficient, hWeak0QCQP⟩

/-- **Non-degenerate `Fin 2` boundary witnesses (`r = 0` and `r = 1`)**: on `Fin 2` with
`0 < A_δ`, `0 < b_δ`, and `ℓ < u`, `Z₀ = irRankOneLift ![2, 2] ![0, 0] 0` exercises Theorem 3.3
(`r = 0`), `Z₁ = irRankOneLift ![1 / 2, 1 / 2] ![0, 0] 1` exercises Theorem 3.4
(`r = 1`, SDP to QCQP), and `p₁ = (![3 / 4, 0], ![0, 0], 1)` exercises Theorem 3.5
(`r = 1`, QCQP to SDP). -/
theorem exists_fin2_boundary_r_zero_and_r_one_witness :
    ∃ (A_c A_δ : Matrix (Fin 2) (Fin 2) ℝ) (b_c b_δ : Fin 2 → ℝ) (ℓ u : Fin 2 → ℝ)
      (G : Matrix (Fin 2) (Fin 2) ℝ)
      (Z₀ Z₁ : Matrix (Unit ⊕ IRVarIdx (Fin 2)) (Unit ⊕ IRVarIdx (Fin 2)) ℝ)
      (p₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ),
      0 < A_δ ∧ 0 < b_δ ∧ ℓ < u ∧
      sdpRob Z₀ = 0 ∧
      Multiobjective.IsWeaklyEfficient (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) Z₀ ∧
      Multiobjective.IsWeaklyEfficient
        (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
        (sdpXPos Z₀, sdpXNeg Z₀, sdpRob Z₀) ∧
      irQCQPObj G (sdpXPos Z₀, sdpXNeg Z₀, sdpRob Z₀) = irSDPObj G Z₀ ∧
      sdpRob Z₁ = 1 ∧
      Multiobjective.IsEfficient (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) Z₁ ∧
      Multiobjective.IsEfficient
        (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G)
        (sdpXPos Z₁, sdpXNeg Z₁, sdpRob Z₁) ∧
      irQCQPObj G (sdpXPos Z₁, sdpXNeg Z₁, sdpRob Z₁) = irSDPObj G Z₁ ∧
      p₁.2.2 = 1 ∧
      Multiobjective.IsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) p₁ ∧
      Multiobjective.IsEfficient (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G)
        (irRankOneLift p₁.1 p₁.2.1 p₁.2.2) := by
  let A_c : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
  let A_δ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  let b_c : Fin 2 → ℝ := ![5 / 2, 5 / 2]
  let b_δ : Fin 2 → ℝ := ![1, 1]
  let ℓ : Fin 2 → ℝ := ![0, 0]
  let u : Fin 2 → ℝ := ![2, 2]
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -1]
  let Z₀ := irRankOneLift (![2, 2] : Fin 2 → ℝ) ![0, 0] 0
  let Z₁ := irRankOneLift (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 0] 1
  let p₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ := (![3 / 4, 0], ![0, 0], 1)
  have hAδ : 0 < A_δ := Pi.lt_def.mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A_δ],
    0, Pi.lt_def.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [A_δ], 0, by norm_num [A_δ]⟩⟩
  have hbδ : 0 < b_δ := Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [b_δ],
    0, by norm_num [b_δ]⟩
  have hlu : ℓ < u := Pi.lt_def.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [ℓ, u],
    0, by norm_num [ℓ, u]⟩
  have hp₀_mem : ((![2, 2] : Fin 2 → ℝ), (![0, 0] : Fin 2 → ℝ), (0 : ℝ)) ∈
      irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
    rw [mem_irQCQPFeasibleSet_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num,
      ⟨le_rfl, zero_le_one⟩, fun i ↦ by fin_cases i <;>
        (simp only [A_c, A_δ, b_c, b_δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num),
      fun j ↦ by fin_cases j <;> norm_num [ℓ], fun j ↦ by fin_cases j <;> norm_num [u]⟩
  have hZ₀_mem : Z₀ ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u :=
    irRankOneLift_mem_irSDPFeasibleSet.mp hp₀_mem
  have hZ₀_weak :
      Multiobjective.IsWeaklyEfficient (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) Z₀ := by
    refine ⟨hZ₀_mem, fun Z hZ hdom ↦ ?_⟩
    have hSp := irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ
    have h0 := Multiobjective.stronglyDominates_iff.mp hdom (Sum.inl 0)
    rw [irSDPObj_eq_of_isSymm G (isSymm_and_one_of_mem_sparse hSp).1] at h0
    change (G *ᵥ (sdpXPos Z - sdpXNeg Z)) 0 <
      irSDPObj G (irRankOneLift (![2, 2] : Fin 2 → ℝ) ![0, 0] 0) (Sum.inl 0) at h0
    rw [irSDPObj_irRankOneLift G (![2, 2], ![0, 0], 0), irQCQPObj_inl] at h0
    have hbox := hZ.2.2.2.2.1 0
    simp only [G, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply] at h0 hbox
    linarith
  obtain ⟨hZ₀_qcqp, hZ₀_obj⟩ :=
    isWeaklyEfficient_of_isWeaklyEfficient_sdp_rob_eq_zero hAδ.le hZ₀_weak
      (sdpRob_irRankOneLift _ _ _)
  have hp₁_Z₁_mem : ((![1 / 2, 1 / 2] : Fin 2 → ℝ), (![0, 0] : Fin 2 → ℝ), (1 : ℝ)) ∈
      irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
    rw [mem_irQCQPFeasibleSet_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num,
      ⟨zero_le_one, le_rfl⟩, fun i ↦ by fin_cases i <;>
        (simp only [A_c, A_δ, b_c, b_δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num),
      fun j ↦ by fin_cases j <;> norm_num [ℓ], fun j ↦ by fin_cases j <;> norm_num [u]⟩
  have hZ₁_mem : Z₁ ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u :=
    irRankOneLift_mem_irSDPFeasibleSet.mp hp₁_Z₁_mem
  have hZ₁_eff :
      Multiobjective.IsEfficient (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irSDPObj G) Z₁ := by
    rw [Multiobjective.isEfficient_iff]
    refine ⟨hZ₁_mem, fun Z hZ hlt ↦ ?_⟩
    have hSp := irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ
    obtain ⟨hSymm, _⟩ := isSymm_and_one_of_mem_sparse hSp
    have hinr := hlt.le (Sum.inr ())
    rw [irSDPObj_eq_of_isSymm G hSymm] at hinr
    change -sdpRob Z ≤
      irSDPObj G (irRankOneLift (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 0] 1) (Sum.inr ()) at hinr
    rw [irSDPObj_irRankOneLift G (![1 / 2, 1 / 2], ![0, 0], 1), irQCQPObj_inr] at hinr
    have hr1' : sdpRob Z = 1 :=
      le_antisymm (sdpRob_mem_Icc_of_sparse hSp).2 (by linarith)
    have hq_mem := (mem_irQCQPFeasibleSet_of_mem_sparse_rob_eq_one hSp hr1').2.2
    have hinl0 := hlt.le (Sum.inl 0)
    have hinl1 := hlt.le (Sum.inl 1)
    rw [irSDPObj_eq_of_isSymm G hSymm] at hinl0 hinl1
    change (G *ᵥ (sdpXPos Z - sdpXNeg Z)) 0 ≤
      irSDPObj G (irRankOneLift (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 0] 1) (Sum.inl 0) at hinl0
    change (G *ᵥ (sdpXPos Z - sdpXNeg Z)) 1 ≤
      irSDPObj G (irRankOneLift (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 0] 1) (Sum.inl 1) at hinl1
    rw [irSDPObj_irRankOneLift G (![1 / 2, 1 / 2], ![0, 0], 1), irQCQPObj_inl] at hinl0 hinl1
    have hcon0 := hq_mem.2.2.2.1 0
    simp only [G, A_c, A_δ, b_c, b_δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, hr1'] at hinl0 hinl1 hcon0
    have hxN0 : 0 ≤ sdpXNeg Z 0 := hq_mem.2.1 0
    have hxN1 : 0 ≤ sdpXNeg Z 1 := hq_mem.2.1 1
    have hx0 : sdpXPos Z 0 - sdpXNeg Z 0 = 1 / 2 := by linarith
    have hx1 : sdpXPos Z 1 - sdpXNeg Z 1 = 1 / 2 := by linarith
    have hdiff : sdpXPos Z - sdpXNeg Z = ![1 / 2, 1 / 2] := by
      ext j
      fin_cases j
      · exact hx0
      · exact hx1
    have heq : irSDPObj G Z = irSDPObj G Z₁ := by
      rw [irSDPObj_eq_of_isSymm G hSymm, hdiff, hr1']
      change Sum.elim (G *ᵥ ![1 / 2, 1 / 2]) (fun _ ↦ -(1 : ℝ)) =
        irSDPObj G (irRankOneLift (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 0] 1)
      rw [irSDPObj_irRankOneLift G (![1 / 2, 1 / 2], ![0, 0], 1), irQCQPObj_def]
      simp
    exact hlt.ne heq
  obtain ⟨hZ₁_qcqp, hZ₁_obj⟩ :=
    isEfficient_of_isEfficient_sdp_rob_eq_one hZ₁_eff (sdpRob_irRankOneLift _ _ _)
  have hp₁_mem : p₁ ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
    rw [mem_irQCQPFeasibleSet_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [p₁], fun j ↦ by fin_cases j <;> norm_num [p₁],
      ⟨zero_le_one, le_rfl⟩, fun i ↦ by fin_cases i <;>
        (simp only [p₁, A_c, A_δ, b_c, b_δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num),
      fun j ↦ by fin_cases j <;> norm_num [ℓ, p₁], fun j ↦ by fin_cases j <;> norm_num [u, p₁]⟩
  have hp₁_eff :
      Multiobjective.IsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) p₁ := by
    rw [Multiobjective.isEfficient_iff]
    refine ⟨hp₁_mem, fun q hq hlt ↦ ?_⟩
    have hinr := hlt.le (Sum.inr ())
    simp only [irQCQPObj_inr, p₁] at hinr
    have hr1' : q.2.2 = 1 := le_antisymm hq.2.2.1.2 (by linarith)
    have hinl0 := hlt.le (Sum.inl 0)
    have hinl1 := hlt.le (Sum.inl 1)
    have hcon0 := hq.2.2.2.1 0
    simp only [G, A_c, A_δ, b_c, b_δ, p₁, irQCQPObj_inl, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hr1'] at hinl0 hinl1 hcon0
    have hqN0 : 0 ≤ q.2.1 0 := hq.2.1 0
    have hqN1 : 0 ≤ q.2.1 1 := hq.2.1 1
    have hq0 : q.1 0 - q.2.1 0 = 3 / 4 := by linarith
    have hq1 : q.1 1 - q.2.1 1 = 0 := by linarith
    have hdiff : q.1 - q.2.1 = p₁.1 - p₁.2.1 := by
      ext j
      fin_cases j
      · simpa [p₁] using hq0
      · simpa [p₁] using hq1
    have heq : irQCQPObj G q = irQCQPObj G p₁ := by
      rw [irQCQPObj_def, irQCQPObj_def, hdiff, hr1']
    exact hlt.ne heq
  have hp₁_lift_eff := isEfficient_irRankOneLift_of_isEfficient_qcqp_rob_eq_one hp₁_eff rfl
  exact ⟨A_c, A_δ, b_c, b_δ, ℓ, u, G, Z₀, Z₁, p₁, hAδ, hbδ, hlu,
    sdpRob_irRankOneLift _ _ _, hZ₀_weak, hZ₀_qcqp, hZ₀_obj,
    sdpRob_irRankOneLift _ _ _, hZ₁_eff, hZ₁_qcqp, hZ₁_obj, rfl, hp₁_eff, hp₁_lift_eff⟩

end Fin2Witnesses

end Papers.arxiv_2601_17750
