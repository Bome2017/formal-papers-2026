module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kübra Tanınmış, Elisabeth Gaar, Jon
   Lee, Ivana Ljubić, Markus Sinnl, "On solving integer bilevel optimization problems with a
   non-convex quadratic follower objective function using disjunctive cuts", arXiv:2610.01197,
   https://arxiv.org/abs/2610.01197v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01197.DisjunctiveCuts

/-!
# Improving-Direction Generation via Redundancy-Minimizing MINLPs and Heuristics

This module formalizes the four improving-direction generation (IDG) strategies from Sections 3.2,
4.1, and 4.4 of Tanınmış, Gaar, Lee, Ljubić, and Sinnl (`arXiv:2610.01197`): the continuous-slack
MINLP minimizing the `L₁` redundancy-violation surrogate `‖v(Δy)‖₁`, the binary-indicator MINLP
minimizing the exact `L₀` count of non-redundant disjuncts, the follower-solution IDG `Δŷ = ŷ - y*`,
and the heuristic direction-pool IDG.

## Main declarations

- `ILPQILP.vFollower`, `vLo`, `vHi`, `ILPQILP.redundancyViolationVec`,
  `ILPQILP.redundancyViolationL1`, `ILPQILP.redundancyViolationSupportCard`: redundancy-violation
  vector `v(Δy) ∈ ℝ^{m₂ + 2 n₂}_{≥ 0}`, its `L₁`-norm, and its `L₀`-support cardinality, together
  with zero-entry characterizations and disjunct emptiness on `ccrSLR`.
- `SlackMINLPSol`, `SlackMINLPSol.obj`, `ILPQILP.IsSlackMINLPFeasible`,
  `ILPQILP.IsSlackMINLPOptimal`, `ILPQILP.tightSlackMINLPSol`: Slack-MINLP formulation, tight slack
  construction, soundness, feasibility equivalence with bilevel-infeasibility, and global minimum
  attainment.
- `BinaryMINLPSol`, `BinaryMINLPSol.obj`, `ILPQILP.IsBinaryMINLPFeasible`,
  `ILPQILP.IsBinaryMINLPOptimal`, `ILPQILP.tightBinaryMINLPSol`: Binary-MINLP formulation, exact
  `L₀` indicator characterization at optimal solutions, soundness, completeness, and global minimum
  attainment.
- `ILPQILP.followerSol_mem_interior_tPlus`, `ILPQILP.valueFun_eq_qInt_iff_isBilevelFeasible`,
  `ILPQILP.IsValidPoolDirection`, `ILPQILP.exists_mem_pool_valid_certifies_infeasible`,
  `unitDirectionPool`, `pool_idg_incomplete_nonconvex_example`: greedy and optimal follower-solution
  IDG, heuristic pool IDG soundness without explicit bilevel-feasibility checks, unit-vector pool
  initialization, and a non-convex witness of heuristic pool incompleteness.

## Source correspondence

- `\label{sec:improvingDir}` and `\label{sec:sepMINLP}` (`arxiv.tex` lines 671–688):
  `ILPQILP.vFollower`, `vLo`, `vHi`, `ILPQILP.redundancyViolationVec`,
  `ILPQILP.redundancyViolationL1`, `ILPQILP.redundancyViolationSupportCard`,
  `ILPQILP.disjunct_follower_inter_slrRel_eq_empty_of_vFollower_eq_zero`,
  `ILPQILP.disjunct_lo_inter_slrRel_eq_empty_of_vLo_eq_zero`,
  `ILPQILP.disjunct_hi_inter_slrRel_eq_empty_of_vHi_eq_zero`.
- `\label{eq:NewDeltayHat_1}` (`arxiv.tex` lines 689–711, 731): `SlackMINLPSol`,
  `ILPQILP.IsSlackMINLPFeasible`, `ILPQILP.IsSlackMINLPOptimal`, `ILPQILP.tightSlackMINLPSol`,
  `ILPQILP.qInt_add_lt_iff_quad_le_neg_one`, `ILPQILP.slackMINLP_soundness`,
  `ILPQILP.exists_slackMINLPFeasible_iff_isBilevelInfeasible`,
  `ILPQILP.not_exists_slackMINLPFeasible_iff_isBilevelFeasible`,
  `ILPQILP.IsSlackMINLPOptimal.slacks_eq_and_obj`,
  `ILPQILP.exists_slackMINLPOptimal_of_isBilevelInfeasible`.
- `\label{eq:NewDeltayHat_2}` (`arxiv.tex` lines 713–732): `BinaryMINLPSol`,
  `ILPQILP.IsBinaryMINLPFeasible`, `ILPQILP.IsBinaryMINLPOptimal`, `ILPQILP.tightBinaryMINLPSol`,
  `ILPQILP.binaryMINLP_soundness`, `ILPQILP.exists_binaryMINLPFeasible_iff_isBilevelInfeasible`,
  `ILPQILP.not_exists_binaryMINLPFeasible_iff_isBilevelFeasible`,
  `ILPQILP.IsBinaryMINLPOptimal.indicators_and_obj`,
  `ILPQILP.exists_binaryMINLPOptimal_of_isBilevelInfeasible`.
- `\label{sec:sepFeasibility}`, and `\label{sec:implPool}`
  (`arxiv.tex` lines 738–793, 847–863): `ILPQILP.followerSol_mem_interior_tPlus`,
  `ILPQILP.followerSol_isBilevelInfeasible`, `ILPQILP.valueFun_eq_qInt_iff_isBilevelFeasible`,
  `ILPQILP.followerOpt_mem_interior_tPlus_of_isBilevelInfeasible`, `ILPQILP.IsValidPoolDirection`,
  `ILPQILP.IsValidPoolDirection.soundness`, `ILPQILP.exists_mem_pool_valid_certifies_infeasible`,
  `unitDirectionPool`, `pool_idg_incomplete_nonconvex_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01197

open scoped Matrix
open Set

private lemma max_zero_neg_intCast_eq_zero_iff {z : ℤ} :
    max (0 : ℝ) (-(z : ℝ)) = 0 ↔ 0 ≤ z := by
  constructor
  · intro h
    have hle : -(z : ℝ) ≤ 0 := by linarith [le_max_right (0 : ℝ) (-(z : ℝ))]
    exact_mod_cast neg_nonpos.mp hle
  · intro h
    exact max_eq_left (neg_nonpos.mpr (by exact_mod_cast h))

private lemma sum_ite_zero_one_int {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∑ i : ι, if p i then (0 : ℤ) else 1) = ((Finset.univ.filter fun i ↦ ¬ p i).card : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp_all

/-! ### Redundancy-violation vector `v(Δy)` and disjunct emptiness on `ccrSLR` -/

section RedundancyViolation

variable {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)

/-- Lower-level constraint redundancy-violation component `max(0, -Bᵢ Δy)` for row `i : Fin m₂`. -/
def ILPQILP.vFollower (Δy : Fin n₂ → ℤ) (i : Fin m₂) : ℝ :=
  max 0 (-((P.B *ᵥ Δy) i : ℝ))

lemma ILPQILP.vFollower_def (Δy : Fin n₂ → ℤ) (i : Fin m₂) :
    P.vFollower Δy i = max 0 (-((P.B *ᵥ Δy) i : ℝ)) := by rfl

/-- Lower-bound redundancy-violation component `max(0, -Δyⱼ)` for follower coordinate `j`. -/
def vLo (Δy : Fin n₂ → ℤ) (j : Fin n₂) : ℝ :=
  max 0 (-(Δy j : ℝ))

lemma vLo_def (Δy : Fin n₂ → ℤ) (j : Fin n₂) : vLo Δy j = max 0 (-(Δy j : ℝ)) := by rfl

/-- Upper-bound redundancy-violation component `max(0, Δyⱼ)` for follower coordinate `j`. -/
def vHi (Δy : Fin n₂ → ℤ) (j : Fin n₂) : ℝ :=
  max 0 (Δy j : ℝ)

lemma vHi_def (Δy : Fin n₂ → ℤ) (j : Fin n₂) : vHi Δy j = max 0 (Δy j : ℝ) := by rfl

/-- Unified redundancy-violation vector `v(Δy) ∈ ℝ^{m₂ + 2 n₂}` concatenating follower-row,
lower-bound, and upper-bound violation entries. -/
def ILPQILP.redundancyViolationVec (Δy : Fin n₂ → ℤ) : Fin m₂ ⊕ Fin n₂ ⊕ Fin n₂ → ℝ :=
  Sum.elim (P.vFollower Δy) (Sum.elim (vLo Δy) (vHi Δy))

lemma ILPQILP.redundancyViolationVec_def (Δy : Fin n₂ → ℤ) :
    P.redundancyViolationVec Δy = Sum.elim (P.vFollower Δy) (Sum.elim (vLo Δy) (vHi Δy)) := by rfl

@[simp]
lemma ILPQILP.redundancyViolationVec_inl (Δy : Fin n₂ → ℤ) (i : Fin m₂) :
    P.redundancyViolationVec Δy (Sum.inl i) = P.vFollower Δy i := by rfl

@[simp]
lemma ILPQILP.redundancyViolationVec_inr_inl (Δy : Fin n₂ → ℤ) (j : Fin n₂) :
    P.redundancyViolationVec Δy (Sum.inr (Sum.inl j)) = vLo Δy j := by rfl

@[simp]
lemma ILPQILP.redundancyViolationVec_inr_inr (Δy : Fin n₂ → ℤ) (j : Fin n₂) :
    P.redundancyViolationVec Δy (Sum.inr (Sum.inr j)) = vHi Δy j := by rfl

/-- `L₁`-norm surrogate `‖v(Δy)‖₁ = ∑_k v_k(Δy)` of the redundancy-violation vector. -/
def ILPQILP.redundancyViolationL1 (Δy : Fin n₂ → ℤ) : ℝ :=
  ∑ k, P.redundancyViolationVec Δy k

lemma ILPQILP.redundancyViolationL1_def (Δy : Fin n₂ → ℤ) :
    P.redundancyViolationL1 Δy = ∑ k, P.redundancyViolationVec Δy k := by rfl

/-- `L₀`-support cardinality `|{k | v_k(Δy) ≠ 0}|` counting nonzero entries of `v(Δy)`. -/
noncomputable def ILPQILP.redundancyViolationSupportCard (Δy : Fin n₂ → ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter fun k ↦ P.redundancyViolationVec Δy k ≠ 0).card

/-- Every follower-row entry `vFollower P Δy i` is nonnegative. -/
theorem ILPQILP.vFollower_nonneg (Δy : Fin n₂ → ℤ) (i : Fin m₂) : 0 ≤ P.vFollower Δy i := by
  rw [P.vFollower_def]; exact le_max_left 0 _

/-- Every lower-bound entry `vLo Δy j` is nonnegative. -/
theorem vLo_nonneg (Δy : Fin n₂ → ℤ) (j : Fin n₂) : 0 ≤ vLo Δy j := by
  rw [vLo_def]; exact le_max_left 0 _

/-- Every upper-bound entry `vHi Δy j` is nonnegative. -/
theorem vHi_nonneg (Δy : Fin n₂ → ℤ) (j : Fin n₂) : 0 ≤ vHi Δy j := by
  rw [vHi_def]; exact le_max_left 0 _

/-- Every entry of `v(Δy)` is nonnegative. -/
theorem ILPQILP.redundancyViolationVec_nonneg (Δy : Fin n₂ → ℤ)
    (k : Fin m₂ ⊕ Fin n₂ ⊕ Fin n₂) :
    0 ≤ P.redundancyViolationVec Δy k := by
  rcases k with i | j | j
  · exact P.vFollower_nonneg Δy i
  · exact vLo_nonneg Δy j
  · exact vHi_nonneg Δy j

/-- Decomposition of `redundancyViolationL1` into follower-row, lower-bound, and upper-bound
sums. -/
theorem ILPQILP.redundancyViolationL1_eq_parts (Δy : Fin n₂ → ℤ) :
    P.redundancyViolationL1 Δy =
      (∑ i, P.vFollower Δy i) + ∑ j, (vLo Δy j + vHi Δy j) := by
  simp [ILPQILP.redundancyViolationL1_def, Fintype.sum_sum_type, Finset.sum_add_distrib]

/-- The `L₁`-norm `redundancyViolationL1 P Δy` is nonnegative and equals `∑_k |v_k(Δy)|`. -/
theorem ILPQILP.redundancyViolationL1_nonneg_and_abs (Δy : Fin n₂ → ℤ) :
    0 ≤ P.redundancyViolationL1 Δy ∧
      (∑ k, |P.redundancyViolationVec Δy k|) = P.redundancyViolationL1 Δy := by
  rw [P.redundancyViolationL1_def]
  exact ⟨Finset.sum_nonneg fun k _ ↦ P.redundancyViolationVec_nonneg Δy k,
    Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (P.redundancyViolationVec_nonneg Δy k)⟩

/-- Exact zero-entry characterization `vFollower P Δy i = 0 ↔ 0 ≤ (P.B *ᵥ Δy) i`. -/
@[simp]
theorem ILPQILP.vFollower_eq_zero_iff {Δy : Fin n₂ → ℤ} {i : Fin m₂} :
    P.vFollower Δy i = 0 ↔ 0 ≤ (P.B *ᵥ Δy) i := by
  rw [P.vFollower_def]; exact max_zero_neg_intCast_eq_zero_iff

/-- Exact zero-entry characterization `vLo Δy j = 0 ↔ 0 ≤ Δy j`. -/
@[simp]
theorem vLo_eq_zero_iff {Δy : Fin n₂ → ℤ} {j : Fin n₂} :
    vLo Δy j = 0 ↔ 0 ≤ Δy j := by
  rw [vLo_def]; exact max_zero_neg_intCast_eq_zero_iff

/-- Exact zero-entry characterization `vHi Δy j = 0 ↔ Δy j ≤ 0`. -/
@[simp]
theorem vHi_eq_zero_iff {Δy : Fin n₂ → ℤ} {j : Fin n₂} :
    vHi Δy j = 0 ↔ Δy j ≤ 0 := by
  have h := @max_zero_neg_intCast_eq_zero_iff (-Δy j)
  simp only [Int.cast_neg, neg_neg, Left.nonneg_neg_iff] at h
  rw [vHi_def]
  exact h

/-- Whenever `vFollower P Δy i = 0`, the lower-level disjunct `Dᵢ(Δy)` is disjoint from `ccrSLR`. -/
theorem ILPQILP.disjunct_follower_inter_slrRel_eq_empty_of_vFollower_eq_zero
    {Δy : Fin n₂ → ℤ} {i : Fin m₂} (hv : P.vFollower Δy i = 0) :
    P.disjunct Δy (.follower i) ∩ P.slrRel = ∅ := by
  have hB_real : (0 : ℝ) ≤ (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δy) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.intCastAddMonoidHom_apply]
    exact_mod_cast P.vFollower_eq_zero_iff.mp hv
  ext z
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hzD hzSLR
  have hD := P.disjunct_follower_iff.mp hzD
  rw [Matrix.mulVec_add, Pi.add_apply] at hD
  linarith [(P.followerConstrReal_iff.mp (P.mem_slrRel_iff.mp hzSLR).2).1 i]

/-- Whenever `vLo Δy j = 0`, the lower-bound disjunct `D_j^ℓ(Δy)` is disjoint from `ccrSLR`. -/
theorem ILPQILP.disjunct_lo_inter_slrRel_eq_empty_of_vLo_eq_zero
    {Δy : Fin n₂ → ℤ} {j : Fin n₂} (hv : vLo Δy j = 0) :
    P.disjunct Δy (.lo j) ∩ P.slrRel = ∅ := by
  have hΔ : (0 : ℝ) ≤ (Δy j : ℝ) := by exact_mod_cast vLo_eq_zero_iff.mp hv
  ext z
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hzD hzSLR
  linarith [P.disjunct_lo_iff.mp hzD,
    ((P.followerConstrReal_iff.mp (P.mem_slrRel_iff.mp hzSLR).2).2 j).1]

/-- Whenever `vHi Δy j = 0`, the upper-bound disjunct `D_j^u(Δy)` is disjoint from `ccrSLR`. -/
theorem ILPQILP.disjunct_hi_inter_slrRel_eq_empty_of_vHi_eq_zero
    {Δy : Fin n₂ → ℤ} {j : Fin n₂} (hv : vHi Δy j = 0) :
    P.disjunct Δy (.hi j) ∩ P.slrRel = ∅ := by
  have hΔ : (Δy j : ℝ) ≤ 0 := by exact_mod_cast vHi_eq_zero_iff.mp hv
  ext z
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hzD hzSLR
  linarith [P.disjunct_hi_iff.mp hzD,
    ((P.followerConstrReal_iff.mp (P.mem_slrRel_iff.mp hzSLR).2).2 j).2]

/-- Exact decomposition of `redundancyViolationSupportCard P Δy` into integer sign-violation
counts. -/
theorem ILPQILP.redundancyViolationSupportCard_eq_parts (Δy : Fin n₂ → ℤ) :
    P.redundancyViolationSupportCard Δy =
      (Finset.univ.filter fun i ↦ (P.B *ᵥ Δy) i < 0).card +
        ((Finset.univ.filter fun j ↦ Δy j < 0).card +
          (Finset.univ.filter fun j ↦ 0 < Δy j).card) := by
  classical
  have hsum : ∑ k : Fin m₂ ⊕ Fin n₂ ⊕ Fin n₂,
        (if P.redundancyViolationVec Δy k ≠ 0 then (1 : ℕ) else 0) =
      P.redundancyViolationSupportCard Δy := by
    change _ = (Finset.univ.filter fun k ↦ P.redundancyViolationVec Δy k ≠ 0).card
    rw [Finset.card_filter]
  rw [← hsum, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter,
    Finset.card_filter]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [redundancyViolationVec_inl, ne_eq, vFollower_eq_zero_iff, not_le]
  · congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [redundancyViolationVec_inr_inl, ne_eq, vLo_eq_zero_iff, not_le]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [redundancyViolationVec_inr_inr, ne_eq, vHi_eq_zero_iff, not_le]

end RedundancyViolation

/-! ### Integrality of the quadratic objective increment and core improving-direction bridge -/

section CoreDirectionBridge

variable {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)

/-- Integrality of `R` and `g` makes `qInt(y* + Δy) < qInt(y*)` equivalent to the integer quadratic
inequality `Δyᵀ R Δy + 2 Δyᵀ R y* + gᵀ Δy ≤ -1`. -/
theorem ILPQILP.qInt_add_lt_iff_quad_le_neg_one (yStar Δy : Fin n₂ → ℤ) :
    P.qInt (yStar + Δy) < P.qInt yStar ↔
      Δy ⬝ᵥ (P.R *ᵥ Δy) + 2 * (Δy ⬝ᵥ (P.R *ᵥ yStar)) + P.g ⬝ᵥ Δy ≤ -1 := by
  have hdiff := P.qInt_add_sub_qInt yStar Δy
  omega

/-- Any direction `Δy` with `qInt(y* + Δy) < qInt(y*)` satisfies `R Δy ≠ 0 ∨ gᵀ Δy < 0`. -/
theorem ILPQILP.dir_nondeg_of_qInt_add_lt {yStar Δy : Fin n₂ → ℤ}
    (hlt : P.qInt (yStar + Δy) < P.qInt yStar) :
    P.R *ᵥ Δy ≠ 0 ∨ P.g ⬝ᵥ Δy < 0 := by
  by_cases hR0 : P.R *ᵥ Δy = 0
  · right
    have hdiff := P.qInt_add_sub_qInt yStar Δy
    have hcross : Δy ⬝ᵥ (P.R *ᵥ yStar) = 0 := by
      calc
        Δy ⬝ᵥ (P.R *ᵥ yStar) = (Δy ᵥ* P.R) ⬝ᵥ yStar := Matrix.dotProduct_mulVec Δy P.R yStar
        _ = (P.Rᵀ *ᵥ Δy) ⬝ᵥ yStar := by rw [Matrix.mulVec_transpose]
        _ = (P.R *ᵥ Δy) ⬝ᵥ yStar := by rw [P.R_symm]
        _ = 0 := by rw [hR0, zero_dotProduct]
    rw [hR0, dotProduct_zero, hcross] at hdiff
    omega
  · exact Or.inl hR0

/-- Whenever `y* + Δy ∈ Y(x*)` and `qInt(y* + Δy) < qInt(y*)`, the cast point `(x*, y*)` lies in
`int(T⁺(Δy))`. -/
theorem ILPQILP.mem_interior_tPlus_of_add_mem_followerFeasible
    {xStar : Fin n₁ → ℤ} {yStar Δy : Fin n₂ → ℤ}
    (hfeas : yStar + Δy ∈ P.followerFeasible xStar)
    (hlt : P.qInt (yStar + Δy) < P.qInt yStar) :
    (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
      interior (P.tPlus Δy) := by
  have hdir := P.dir_nondeg_of_qInt_add_lt hlt
  have hadd : Pi.intCastAddMonoidHom (Fin n₂) yStar + Pi.intCastAddMonoidHom (Fin n₂) Δy =
      Pi.intCastAddMonoidHom (Fin n₂) (yStar + Δy) :=
    (map_add (Pi.intCastAddMonoidHom (Fin n₂)) yStar Δy).symm
  have hzT : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
      P.tSet Δy := by
    obtain ⟨hF, hB⟩ := P.mem_followerFeasible_iff.mp hfeas
    rw [P.mem_tSet_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
    · rw [hadd]
      have hi := hF i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.intCastAddMonoidHom_apply] at hi ⊢
      exact_mod_cast hi
    · have hj := hB j
      simp only [Pi.intCastAddMonoidHom_apply]
      exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    · rw [hadd, P.q_intCast, P.q_intCast]
      exact_mod_cast hlt
  have hzInt : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
      intProd n₁ n₂ := mem_intProd_iff.mpr ⟨⟨xStar, rfl⟩, ⟨yStar, rfl⟩⟩
  exact (P.tSet_inter_int_subset_interior_tPlus hdir ⟨hzT, hzInt⟩).1

/-- Whenever `(x*, y*) ∈ SLR` admits `Δy` with `y* + Δy ∈ Y(x*)` and `qInt(y* + Δy) < qInt(y*)`,
`(x*, y*)` is bilevel-infeasible. -/
theorem ILPQILP.isBilevelInfeasible_of_add_mem_followerFeasible
    {xStar : Fin n₁ → ℤ} {yStar Δy : Fin n₂ → ℤ}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈ P.slr)
    (hfeas : yStar + Δy ∈ P.followerFeasible xStar)
    (hlt : P.qInt (yStar + Δy) < P.qInt yStar) :
    P.IsBilevelInfeasible
      (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) := by
  have hdir := P.dir_nondeg_of_qInt_add_lt hlt
  have hint := P.mem_interior_tPlus_of_add_mem_followerFeasible hfeas hlt
  exact P.isBilevelInfeasible_iff.mpr
    ⟨hslr, P.isBilevelFree_iff.mp (P.isBilevelFree_interior_tPlus hdir) _ hint⟩

/-- Membership of `(x*, y*)` in `SLR` implies follower feasibility `y* ∈ Y(x*)`. -/
theorem ILPQILP.mem_followerFeasible_of_mem_slr {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
      P.slr) :
    yStar ∈ P.followerFeasible xStar :=
  (P.followerConstrReal_intCast_iff xStar yStar).mp
    (P.mem_slrRel_iff.mp (P.mem_slr_iff.mp hslr).1).2

/-- Characterization of bilevel-infeasibility of `(x*, y*) ∈ SLR` via existence of a feasible
strictly improving direction `Δy ∈ ℤ^{n₂}`. -/
theorem ILPQILP.isBilevelInfeasible_intCast_iff_exists_dir
    {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
      P.slr) :
    P.IsBilevelInfeasible
        (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ↔
      ∃ Δy : Fin n₂ → ℤ,
        yStar + Δy ∈ P.followerFeasible xStar ∧ P.qInt (yStar + Δy) < P.qInt yStar := by
  constructor
  · intro hbi
    obtain ⟨x, y, heq, _, _, y', hy', hlt⟩ := P.isBilevelInfeasible_iff_exists.mp hbi
    have hx : x = xStar :=
      funext fun i ↦ Int.cast_injective (congr_fun (congrArg Prod.fst heq) i).symm
    have hy : y = yStar :=
      funext fun j ↦ Int.cast_injective (congr_fun (congrArg Prod.snd heq) j).symm
    subst x y
    exact ⟨y' - yStar, by simpa using hy', by simpa using hlt⟩
  · rintro ⟨Δy, hfeas, hlt⟩
    exact P.isBilevelInfeasible_of_add_mem_followerFeasible hslr hfeas hlt

end CoreDirectionBridge

/-! ### Continuous-slack MINLP for improving-direction generation -/

/-- Candidate solution `(Δy, t, r, s)` of the continuous-slack improving-direction MINLP. -/
@[ext]
structure SlackMINLPSol (m₂ n₂ : ℕ) where
  /-- Integer candidate improving direction `Δy ∈ ℤ^{n₂}`. -/
  Δy : Fin n₂ → ℤ
  /-- Continuous nonnegative slack variables `t ∈ ℝ^{m₂}` for lower-level constraints. -/
  t : Fin m₂ → ℝ
  /-- Continuous nonnegative slack variables `r ∈ ℝ^{n₂}` for follower lower bounds. -/
  r : Fin n₂ → ℝ
  /-- Continuous nonnegative slack variables `s ∈ ℝ^{n₂}` for follower upper bounds. -/
  s : Fin n₂ → ℝ

/-- Linear `L₁`-surrogate objective `∑ᵢ tᵢ + ∑ⱼ (rⱼ + sⱼ)` of the Slack-MINLP. -/
def SlackMINLPSol.obj {m₂ n₂ : ℕ} (sol : SlackMINLPSol m₂ n₂) : ℝ :=
  (∑ i, sol.t i) + ∑ j, (sol.r j + sol.s j)

lemma SlackMINLPSol.obj_def {m₂ n₂ : ℕ} (sol : SlackMINLPSol m₂ n₂) :
    sol.obj = (∑ i, sol.t i) + ∑ j, (sol.r j + sol.s j) := by rfl

@[simp]
lemma SlackMINLPSol.obj_mk {m₂ n₂ : ℕ} (Δy : Fin n₂ → ℤ) (t : Fin m₂ → ℝ) (r s : Fin n₂ → ℝ) :
    (SlackMINLPSol.mk Δy t r s).obj = (∑ i, t i) + ∑ j, (r j + s j) := by rfl

section SlackMINLP

variable {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)

/-- Feasibility predicate of the continuous-slack improving-direction MINLP at `(x*, y*)`. -/
def ILPQILP.IsSlackMINLPFeasible (xStar : Fin n₁ → ℤ) (yStar : Fin n₂ → ℤ)
    (sol : SlackMINLPSol m₂ n₂) : Prop :=
  sol.Δy ⬝ᵥ (P.R *ᵥ sol.Δy) + 2 * (sol.Δy ⬝ᵥ (P.R *ᵥ yStar)) + P.g ⬝ᵥ sol.Δy ≤ -1 ∧
  (∀ i, -((P.B *ᵥ sol.Δy) i : ℝ) ≤ sol.t i) ∧
  (∀ i, -(P.B *ᵥ sol.Δy) i ≤ (P.A *ᵥ xStar) i + (P.B *ᵥ yStar) i - P.f i) ∧
  (∀ j, -(sol.Δy j : ℝ) ≤ sol.r j) ∧
  (∀ j, -sol.Δy j ≤ yStar j - P.ℓ j) ∧
  (∀ j, (sol.Δy j : ℝ) ≤ sol.s j) ∧
  (∀ j, sol.Δy j ≤ P.u j - yStar j) ∧
  (∀ i, 0 ≤ sol.t i) ∧ (∀ j, 0 ≤ sol.r j) ∧ (∀ j, 0 ≤ sol.s j)

@[simp]
lemma ILPQILP.isSlackMINLPFeasible_iff {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : SlackMINLPSol m₂ n₂} :
    P.IsSlackMINLPFeasible xStar yStar sol ↔
      sol.Δy ⬝ᵥ (P.R *ᵥ sol.Δy) + 2 * (sol.Δy ⬝ᵥ (P.R *ᵥ yStar)) + P.g ⬝ᵥ sol.Δy ≤ -1 ∧
      (∀ i, -((P.B *ᵥ sol.Δy) i : ℝ) ≤ sol.t i) ∧
      (∀ i, -(P.B *ᵥ sol.Δy) i ≤ (P.A *ᵥ xStar) i + (P.B *ᵥ yStar) i - P.f i) ∧
      (∀ j, -(sol.Δy j : ℝ) ≤ sol.r j) ∧
      (∀ j, -sol.Δy j ≤ yStar j - P.ℓ j) ∧
      (∀ j, (sol.Δy j : ℝ) ≤ sol.s j) ∧
      (∀ j, sol.Δy j ≤ P.u j - yStar j) ∧
      (∀ i, 0 ≤ sol.t i) ∧ (∀ j, 0 ≤ sol.r j) ∧ (∀ j, 0 ≤ sol.s j) := by rfl

/-- Every feasible Slack-MINLP solution yields a follower-feasible point `y* + Δy ∈ Y(x*)`. -/
theorem ILPQILP.IsSlackMINLPFeasible.add_mem_followerFeasible
    {P : ILPQILP n₁ n₂ m₁ m₂} {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : SlackMINLPSol m₂ n₂} (hsol : P.IsSlackMINLPFeasible xStar yStar sol) :
    yStar + sol.Δy ∈ P.followerFeasible xStar := by
  obtain ⟨_, _, hB, _, hlo, _, hhi, _, _, _⟩ := P.isSlackMINLPFeasible_iff.mp hsol
  rw [P.mem_followerFeasible_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩
  · have hi := hB i; rw [Matrix.mulVec_add, Pi.add_apply]; omega
  · have hj := hlo j; simp only [Pi.add_apply]; omega
  · have hj := hhi j; simp only [Pi.add_apply]; omega

/-- Every feasible Slack-MINLP solution strictly improves the integer follower objective `qInt`. -/
theorem ILPQILP.IsSlackMINLPFeasible.qInt_add_lt
    {P : ILPQILP n₁ n₂ m₁ m₂} {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : SlackMINLPSol m₂ n₂} (hsol : P.IsSlackMINLPFeasible xStar yStar sol) :
    P.qInt (yStar + sol.Δy) < P.qInt yStar :=
  (P.qInt_add_lt_iff_quad_le_neg_one yStar sol.Δy).mpr (P.isSlackMINLPFeasible_iff.mp hsol).1

/-- Soundness of Slack-MINLP: for `(x*, y*) ∈ SLR`, any feasible solution `sol` yields
`y* + Δy ∈ Y(x*)`, `qInt(y* + Δy) < qInt(y*)`, `R Δy ≠ 0 ∨ gᵀ Δy < 0`, `(x*, y*) ∈ int(T⁺(Δy))`,
and certifies `IsBilevelInfeasible (x*, y*)`. -/
theorem ILPQILP.slackMINLP_soundness {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : SlackMINLPSol m₂ n₂}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈ P.slr)
    (hsol : P.IsSlackMINLPFeasible xStar yStar sol) :
    yStar + sol.Δy ∈ P.followerFeasible xStar ∧
      P.qInt (yStar + sol.Δy) < P.qInt yStar ∧
      (P.R *ᵥ sol.Δy ≠ 0 ∨ P.g ⬝ᵥ sol.Δy < 0) ∧
      (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
        interior (P.tPlus sol.Δy) ∧
      P.IsBilevelInfeasible
        (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) := by
  have hfeas := hsol.add_mem_followerFeasible
  have hlt := hsol.qInt_add_lt
  exact ⟨hfeas, hlt, P.dir_nondeg_of_qInt_add_lt hlt,
    P.mem_interior_tPlus_of_add_mem_followerFeasible hfeas hlt,
    P.isBilevelInfeasible_of_add_mem_followerFeasible hslr hfeas hlt⟩

/-- Zero-slack redundancy property: at any feasible Slack-MINLP solution, `tᵢ = 0`, `rⱼ = 0`, or
`sⱼ = 0` forces emptiness of the corresponding disjunct on `ccrSLR`. -/
theorem ILPQILP.IsSlackMINLPFeasible.zero_slack_disjunct_empty
    {P : ILPQILP n₁ n₂ m₁ m₂} {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : SlackMINLPSol m₂ n₂} (hsol : P.IsSlackMINLPFeasible xStar yStar sol) :
    (∀ i, sol.t i = 0 → P.disjunct sol.Δy (.follower i) ∩ P.slrRel = ∅) ∧
      (∀ j, sol.r j = 0 → P.disjunct sol.Δy (.lo j) ∩ P.slrRel = ∅) ∧
      (∀ j, sol.s j = 0 → P.disjunct sol.Δy (.hi j) ∩ P.slrRel = ∅) := by
  obtain ⟨_, ht, _, hr, _, hs, _, _, _, _⟩ := P.isSlackMINLPFeasible_iff.mp hsol
  refine ⟨fun i hti ↦ P.disjunct_follower_inter_slrRel_eq_empty_of_vFollower_eq_zero ?_,
    fun j hrj ↦ P.disjunct_lo_inter_slrRel_eq_empty_of_vLo_eq_zero ?_,
    fun j hsj ↦ P.disjunct_hi_inter_slrRel_eq_empty_of_vHi_eq_zero ?_⟩
  · rw [P.vFollower_def, max_eq_left_iff]; linarith [ht i]
  · rw [vLo_def, max_eq_left_iff]; linarith [hr j]
  · rw [vHi_def, max_eq_left_iff]; linarith [hs j]

/-- Canonical tight-slack solution `(Δy, vFollower(Δy), vLo(Δy), vHi(Δy))` for a direction `Δy`. -/
def ILPQILP.tightSlackMINLPSol (Δy : Fin n₂ → ℤ) : SlackMINLPSol m₂ n₂ where
  Δy := Δy
  t := P.vFollower Δy
  r := vLo Δy
  s := vHi Δy

@[simp]
lemma ILPQILP.tightSlackMINLPSol_Δy (Δy : Fin n₂ → ℤ) : (P.tightSlackMINLPSol Δy).Δy = Δy := by rfl

/-- The objective value of `tightSlackMINLPSol P Δy` equals `redundancyViolationL1 P Δy`. -/
@[simp]
theorem ILPQILP.tightSlackMINLPSol_obj (Δy : Fin n₂ → ℤ) :
    (P.tightSlackMINLPSol Δy).obj = P.redundancyViolationL1 Δy := by
  rw [P.redundancyViolationL1_eq_parts]; rfl

/-- Feasibility of `tightSlackMINLPSol P Δy` is equivalent to `y* + Δy ∈ Y(x*)` and
`qInt(y* + Δy) < qInt(y*)`. -/
theorem ILPQILP.isSlackMINLPFeasible_tightSlackMINLPSol_iff
    {xStar : Fin n₁ → ℤ} {yStar Δy : Fin n₂ → ℤ} :
    P.IsSlackMINLPFeasible xStar yStar (P.tightSlackMINLPSol Δy) ↔
      yStar + Δy ∈ P.followerFeasible xStar ∧ P.qInt (yStar + Δy) < P.qInt yStar := by
  constructor
  · exact fun hsol ↦ ⟨hsol.add_mem_followerFeasible, hsol.qInt_add_lt⟩
  · rintro ⟨hfeas, hlt⟩
    obtain ⟨hF, hB⟩ := P.mem_followerFeasible_iff.mp hfeas
    rw [P.isSlackMINLPFeasible_iff]
    dsimp [tightSlackMINLPSol]
    refine ⟨(P.qInt_add_lt_iff_quad_le_neg_one yStar Δy).mp hlt,
      fun i ↦ le_max_right 0 _, fun i ↦ ?_,
      fun j ↦ le_max_right 0 _, fun j ↦ ?_,
      fun j ↦ le_max_right 0 _, fun j ↦ ?_,
      fun i ↦ P.vFollower_nonneg Δy i, fun j ↦ vLo_nonneg Δy j, fun j ↦ vHi_nonneg Δy j⟩
    · have hi := hF i; rw [Matrix.mulVec_add, Pi.add_apply] at hi; omega
    · have hj := (hB j).1; simp only [Pi.add_apply] at hj; omega
    · have hj := (hB j).2; simp only [Pi.add_apply] at hj; omega

/-- Every feasible Slack-MINLP solution has objective at least `redundancyViolationL1 P sol.Δy`,
with equality if and only if all slacks equal the tight violation entries. -/
theorem ILPQILP.IsSlackMINLPFeasible.redundancyViolationL1_le_obj_and_eq_iff
    {P : ILPQILP n₁ n₂ m₁ m₂} {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : SlackMINLPSol m₂ n₂} (hsol : P.IsSlackMINLPFeasible xStar yStar sol) :
    P.redundancyViolationL1 sol.Δy ≤ sol.obj ∧
      (sol.obj = P.redundancyViolationL1 sol.Δy ↔
        sol.t = P.vFollower sol.Δy ∧ sol.r = vLo sol.Δy ∧ sol.s = vHi sol.Δy) := by
  obtain ⟨_, ht, _, hr, _, hs, _, ht0, hr0, hs0⟩ := P.isSlackMINLPFeasible_iff.mp hsol
  have ht_le : ∀ i, P.vFollower sol.Δy i ≤ sol.t i := fun i ↦ max_le (ht0 i) (ht i)
  have hr_le : ∀ j, vLo sol.Δy j ≤ sol.r j := fun j ↦ max_le (hr0 j) (hr j)
  have hs_le : ∀ j, vHi sol.Δy j ≤ sol.s j := fun j ↦ max_le (hs0 j) (hs j)
  have hsum_t : ∑ i, P.vFollower sol.Δy i ≤ ∑ i, sol.t i := Finset.sum_le_sum fun i _ ↦ ht_le i
  have hsum_rs : ∑ j, (vLo sol.Δy j + vHi sol.Δy j) ≤ ∑ j, (sol.r j + sol.s j) :=
    Finset.sum_le_sum fun j _ ↦ add_le_add (hr_le j) (hs_le j)
  rw [P.redundancyViolationL1_eq_parts, sol.obj_def]
  refine ⟨add_le_add hsum_t hsum_rs, ⟨fun heq ↦ ?_, fun ⟨ht', hr', hs'⟩ ↦ by simp [ht', hr', hs']⟩⟩
  have ht_eq := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ ht_le i)).mp (by linarith)
  have hrs_eq :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ add_le_add (hr_le j) (hs_le j))).mp (by linarith)
  exact ⟨funext fun i ↦ (ht_eq i (Finset.mem_univ i)).symm,
    funext fun j ↦ by linarith [hrs_eq j (Finset.mem_univ j), hr_le j, hs_le j],
    funext fun j ↦ by linarith [hrs_eq j (Finset.mem_univ j), hr_le j, hs_le j]⟩

/-- Completeness / feasibility equivalence of Slack-MINLP: for `(x*, y*) ∈ SLR`, Slack-MINLP is
feasible if and only if `(x*, y*)` is bilevel-infeasible. -/
theorem ILPQILP.exists_slackMINLPFeasible_iff_isBilevelInfeasible
    {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
      P.slr) :
    (∃ sol, P.IsSlackMINLPFeasible xStar yStar sol) ↔
      P.IsBilevelInfeasible
        (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) := by
  rw [P.isBilevelInfeasible_intCast_iff_exists_dir hslr]
  exact ⟨fun ⟨sol, hsol⟩ ↦ ⟨sol.Δy, hsol.add_mem_followerFeasible, hsol.qInt_add_lt⟩,
    fun ⟨Δy, hfeas, hlt⟩ ↦ ⟨P.tightSlackMINLPSol Δy,
      P.isSlackMINLPFeasible_tightSlackMINLPSol_iff.mpr ⟨hfeas, hlt⟩⟩⟩

/-- Infeasibility of Slack-MINLP at `(x*, y*) ∈ SLR` certifies bilevel-feasibility of `(x*, y*)`. -/
theorem ILPQILP.not_exists_slackMINLPFeasible_iff_isBilevelFeasible
    {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
      P.slr) :
    (¬ ∃ sol, P.IsSlackMINLPFeasible xStar yStar sol) ↔
      P.IsBilevelFeasible
        (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) := by
  rw [P.exists_slackMINLPFeasible_iff_isBilevelInfeasible hslr, P.isBilevelInfeasible_iff,
    P.isBilevelFeasible_iff]
  tauto

/-- Global optimality predicate for the continuous-slack MINLP at `(x*, y*)`. -/
def ILPQILP.IsSlackMINLPOptimal (xStar : Fin n₁ → ℤ) (yStar : Fin n₂ → ℤ)
    (sol : SlackMINLPSol m₂ n₂) : Prop :=
  P.IsSlackMINLPFeasible xStar yStar sol ∧
    ∀ sol', P.IsSlackMINLPFeasible xStar yStar sol' → sol.obj ≤ sol'.obj

@[simp]
lemma ILPQILP.isSlackMINLPOptimal_iff {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : SlackMINLPSol m₂ n₂} :
    P.IsSlackMINLPOptimal xStar yStar sol ↔
      P.IsSlackMINLPFeasible xStar yStar sol ∧
        ∀ sol', P.IsSlackMINLPFeasible xStar yStar sol' → sol.obj ≤ sol'.obj := by rfl

/-- At every optimal solution `sol` of Slack-MINLP, the continuous slacks equal the tight entries
`max(0, -Bᵢ Δy)`, `max(0, -Δyⱼ)`, `max(0, Δyⱼ)` and `sol.obj = redundancyViolationL1 P sol.Δy`. -/
theorem ILPQILP.IsSlackMINLPOptimal.slacks_eq_and_obj
    {P : ILPQILP n₁ n₂ m₁ m₂} {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : SlackMINLPSol m₂ n₂} (hopt : P.IsSlackMINLPOptimal xStar yStar sol) :
    sol.t = P.vFollower sol.Δy ∧
      sol.r = vLo sol.Δy ∧
      sol.s = vHi sol.Δy ∧
      sol.obj = P.redundancyViolationL1 sol.Δy := by
  obtain ⟨hfeas, hmin⟩ := P.isSlackMINLPOptimal_iff.mp hopt
  have htight := P.isSlackMINLPFeasible_tightSlackMINLPSol_iff.mpr
    ⟨hfeas.add_mem_followerFeasible, hfeas.qInt_add_lt⟩
  have hle : sol.obj ≤ P.redundancyViolationL1 sol.Δy := by
    simpa [P.tightSlackMINLPSol_obj] using hmin (P.tightSlackMINLPSol sol.Δy) htight
  obtain ⟨hge, hiff⟩ := hfeas.redundancyViolationL1_le_obj_and_eq_iff
  have heq : sol.obj = P.redundancyViolationL1 sol.Δy := le_antisymm hle hge
  obtain ⟨ht, hr, hs⟩ := hiff.mp heq
  exact ⟨ht, hr, hs, heq⟩

/-- Global minimum attainment of Slack-MINLP: whenever `(x*, y*)` is bilevel-infeasible, Slack-MINLP
attains its global minimum. -/
theorem ILPQILP.exists_slackMINLPOptimal_of_isBilevelInfeasible
    {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    (hbi : P.IsBilevelInfeasible
      (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar)) :
    ∃ sol, P.IsSlackMINLPOptimal xStar yStar sol := by
  classical
  have hslr := (P.isBilevelInfeasible_iff.mp hbi).1
  obtain ⟨Δy₀, hfeas₀, hlt₀⟩ := (P.isBilevelInfeasible_intCast_iff_exists_dir hslr).mp hbi
  let impSet : Set (Fin n₂ → ℤ) := {ŷ ∈ P.followerFeasible xStar | P.qInt ŷ < P.qInt yStar}
  have himpFin : impSet.Finite := (P.finite_followerFeasible xStar).subset fun _ h ↦ h.1
  let s : Finset (Fin n₂ → ℤ) := himpFin.toFinset
  have hsne : s.Nonempty := ⟨yStar + Δy₀, (Set.Finite.mem_toFinset himpFin).mpr ⟨hfeas₀, hlt₀⟩⟩
  obtain ⟨ŷMin, hŷMem, hŷMin⟩ :=
    s.exists_min_image (fun ŷ ↦ P.redundancyViolationL1 (ŷ - yStar)) hsne
  obtain ⟨hŷFeas, hŷLt⟩ := (Set.Finite.mem_toFinset himpFin).mp hŷMem
  refine ⟨P.tightSlackMINLPSol (ŷMin - yStar),
    P.isSlackMINLPFeasible_tightSlackMINLPSol_iff.mpr ⟨by simpa using hŷFeas, by simpa using hŷLt⟩,
    fun sol' hsol' ↦ ?_⟩
  have h1 := hŷMin (yStar + sol'.Δy)
    ((Set.Finite.mem_toFinset himpFin).mpr ⟨hsol'.add_mem_followerFeasible, hsol'.qInt_add_lt⟩)
  simp only [add_sub_cancel_left] at h1
  rw [P.tightSlackMINLPSol_obj]
  exact h1.trans hsol'.redundancyViolationL1_le_obj_and_eq_iff.1

end SlackMINLP

/-! ### Binary-indicator MINLP for improving-direction generation -/

/-- Candidate solution `(Δy, τ, ρ, σ)` of the binary-indicator improving-direction MINLP. -/
@[ext]
structure BinaryMINLPSol (m₂ n₂ : ℕ) where
  /-- Integer candidate improving direction `Δy ∈ ℤ^{n₂}`. -/
  Δy : Fin n₂ → ℤ
  /-- Binary indicator variables `τ ∈ {0, 1}^{m₂}` for lower-level disjuncts. -/
  τ : Fin m₂ → ℤ
  /-- Binary indicator variables `ρ ∈ {0, 1}^{n₂}` for follower lower-bound disjuncts. -/
  ρ : Fin n₂ → ℤ
  /-- Binary indicator variables `σ ∈ {0, 1}^{n₂}` for follower upper-bound disjuncts. -/
  σ : Fin n₂ → ℤ

/-- Integer `L₀`-indicator objective `∑ᵢ τᵢ + ∑ⱼ (ρⱼ + σⱼ)` of the Binary-MINLP. -/
def BinaryMINLPSol.obj {m₂ n₂ : ℕ} (sol : BinaryMINLPSol m₂ n₂) : ℤ :=
  (∑ i, sol.τ i) + ∑ j, (sol.ρ j + sol.σ j)

lemma BinaryMINLPSol.obj_def {m₂ n₂ : ℕ} (sol : BinaryMINLPSol m₂ n₂) :
    sol.obj = (∑ i, sol.τ i) + ∑ j, (sol.ρ j + sol.σ j) := by rfl

@[simp]
lemma BinaryMINLPSol.obj_mk {m₂ n₂ : ℕ} (Δy : Fin n₂ → ℤ) (τ : Fin m₂ → ℤ) (ρ σ : Fin n₂ → ℤ) :
    (BinaryMINLPSol.mk Δy τ ρ σ).obj = (∑ i, τ i) + ∑ j, (ρ j + σ j) := by rfl

section BinaryMINLP

variable {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)

/-- Feasibility predicate of the binary-indicator improving-direction MINLP at `(x*, y*)`. -/
def ILPQILP.IsBinaryMINLPFeasible (xStar : Fin n₁ → ℤ) (yStar : Fin n₂ → ℤ)
    (sol : BinaryMINLPSol m₂ n₂) : Prop :=
  sol.Δy ⬝ᵥ (P.R *ᵥ sol.Δy) + 2 * (sol.Δy ⬝ᵥ (P.R *ᵥ yStar)) + P.g ⬝ᵥ sol.Δy ≤ -1 ∧
  (∀ i, -(P.B *ᵥ sol.Δy) i ≤ ((P.A *ᵥ xStar) i + (P.B *ᵥ yStar) i - P.f i) * sol.τ i) ∧
  (∀ j, -sol.Δy j ≤ (yStar j - P.ℓ j) * sol.ρ j) ∧
  (∀ j, sol.Δy j ≤ (P.u j - yStar j) * sol.σ j) ∧
  (∀ i, sol.τ i = 0 ∨ sol.τ i = 1) ∧
  (∀ j, sol.ρ j = 0 ∨ sol.ρ j = 1) ∧
  (∀ j, sol.σ j = 0 ∨ sol.σ j = 1)

@[simp]
lemma ILPQILP.isBinaryMINLPFeasible_iff {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : BinaryMINLPSol m₂ n₂} :
    P.IsBinaryMINLPFeasible xStar yStar sol ↔
      sol.Δy ⬝ᵥ (P.R *ᵥ sol.Δy) + 2 * (sol.Δy ⬝ᵥ (P.R *ᵥ yStar)) + P.g ⬝ᵥ sol.Δy ≤ -1 ∧
      (∀ i, -(P.B *ᵥ sol.Δy) i ≤ ((P.A *ᵥ xStar) i + (P.B *ᵥ yStar) i - P.f i) * sol.τ i) ∧
      (∀ j, -sol.Δy j ≤ (yStar j - P.ℓ j) * sol.ρ j) ∧
      (∀ j, sol.Δy j ≤ (P.u j - yStar j) * sol.σ j) ∧
      (∀ i, sol.τ i = 0 ∨ sol.τ i = 1) ∧
      (∀ j, sol.ρ j = 0 ∨ sol.ρ j = 1) ∧
      (∀ j, sol.σ j = 0 ∨ sol.σ j = 1) := by rfl

/-- Whenever `y* ∈ Y(x*)`, every feasible Binary-MINLP solution satisfies `y* + Δy ∈ Y(x*)`. -/
theorem ILPQILP.IsBinaryMINLPFeasible.add_mem_followerFeasible
    {P : ILPQILP n₁ n₂ m₁ m₂} {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : BinaryMINLPSol m₂ n₂} (hyStar : yStar ∈ P.followerFeasible xStar)
    (hsol : P.IsBinaryMINLPFeasible xStar yStar sol) :
    yStar + sol.Δy ∈ P.followerFeasible xStar := by
  obtain ⟨hF0, hB0⟩ := P.mem_followerFeasible_iff.mp hyStar
  obtain ⟨_, hτ, hρ, hσ, hτBin, hρBin, hσBin⟩ := P.isBinaryMINLPFeasible_iff.mp hsol
  rw [P.mem_followerFeasible_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩
  · have hi := hτ i; have hi0 := hF0 i
    rw [Matrix.mulVec_add, Pi.add_apply]
    (rcases hτBin i with h0 | h0) <;> rw [h0] at hi <;> omega
  · have hj := hρ j; have hj0 := (hB0 j).1
    simp only [Pi.add_apply]
    (rcases hρBin j with h0 | h0) <;> rw [h0] at hj <;> omega
  · have hj := hσ j; have hj0 := (hB0 j).2
    simp only [Pi.add_apply]
    (rcases hσBin j with h0 | h0) <;> rw [h0] at hj <;> omega

/-- Every feasible Binary-MINLP solution strictly improves `qInt`. -/
theorem ILPQILP.IsBinaryMINLPFeasible.qInt_add_lt
    {P : ILPQILP n₁ n₂ m₁ m₂} {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : BinaryMINLPSol m₂ n₂} (hsol : P.IsBinaryMINLPFeasible xStar yStar sol) :
    P.qInt (yStar + sol.Δy) < P.qInt yStar :=
  (P.qInt_add_lt_iff_quad_le_neg_one yStar sol.Δy).mpr (P.isBinaryMINLPFeasible_iff.mp hsol).1

/-- Soundness of Binary-MINLP: for `(x*, y*) ∈ SLR`, any feasible solution `sol` satisfies
`y* + Δy ∈ Y(x*)`, `qInt(y* + Δy) < qInt(y*)`, `R Δy ≠ 0 ∨ gᵀ Δy < 0`, `(x*, y*) ∈ int(T⁺(Δy))`,
and certifies `IsBilevelInfeasible (x*, y*)`. -/
theorem ILPQILP.binaryMINLP_soundness {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : BinaryMINLPSol m₂ n₂}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈ P.slr)
    (hsol : P.IsBinaryMINLPFeasible xStar yStar sol) :
    yStar + sol.Δy ∈ P.followerFeasible xStar ∧
      P.qInt (yStar + sol.Δy) < P.qInt yStar ∧
      (P.R *ᵥ sol.Δy ≠ 0 ∨ P.g ⬝ᵥ sol.Δy < 0) ∧
      (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
        interior (P.tPlus sol.Δy) ∧
      P.IsBilevelInfeasible
        (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) := by
  have hfeas := hsol.add_mem_followerFeasible (P.mem_followerFeasible_of_mem_slr hslr)
  have hlt := hsol.qInt_add_lt
  exact ⟨hfeas, hlt, P.dir_nondeg_of_qInt_add_lt hlt,
    P.mem_interior_tPlus_of_add_mem_followerFeasible hfeas hlt,
    P.isBilevelInfeasible_of_add_mem_followerFeasible hslr hfeas hlt⟩

/-- Canonical minimal-indicator Binary-MINLP solution setting each binary indicator to `0` exactly
when the corresponding redundancy condition holds. -/
def ILPQILP.tightBinaryMINLPSol (Δy : Fin n₂ → ℤ) : BinaryMINLPSol m₂ n₂ where
  Δy := Δy
  τ := fun i ↦ if 0 ≤ (P.B *ᵥ Δy) i then 0 else 1
  ρ := fun j ↦ if 0 ≤ Δy j then 0 else 1
  σ := fun j ↦ if Δy j ≤ 0 then 0 else 1

/-- The objective value of `tightBinaryMINLPSol P Δy` equals the `L₀`-support count
`redundancyViolationSupportCard P Δy`. -/
@[simp]
theorem ILPQILP.tightBinaryMINLPSol_obj (Δy : Fin n₂ → ℤ) :
    (P.tightBinaryMINLPSol Δy).obj = (P.redundancyViolationSupportCard Δy : ℤ) := by
  rw [P.redundancyViolationSupportCard_eq_parts Δy]
  change (∑ i, if 0 ≤ (P.B *ᵥ Δy) i then (0 : ℤ) else 1) +
      ∑ j, ((if 0 ≤ Δy j then (0 : ℤ) else 1) + (if Δy j ≤ 0 then (0 : ℤ) else 1)) = _
  rw [Finset.sum_add_distrib, sum_ite_zero_one_int, sum_ite_zero_one_int, sum_ite_zero_one_int]
  simp only [not_le]
  push_cast
  rfl

/-- Whenever `y* + Δy ∈ Y(x*)` and `qInt(y* + Δy) < qInt(y*)`, `tightBinaryMINLPSol P Δy` is
feasible for Binary-MINLP at `(x*, y*)`. -/
theorem ILPQILP.isBinaryMINLPFeasible_tightBinaryMINLPSol
    {xStar : Fin n₁ → ℤ} {yStar Δy : Fin n₂ → ℤ}
    (hfeas : yStar + Δy ∈ P.followerFeasible xStar)
    (hlt : P.qInt (yStar + Δy) < P.qInt yStar) :
    P.IsBinaryMINLPFeasible xStar yStar (P.tightBinaryMINLPSol Δy) := by
  obtain ⟨hF, hB⟩ := P.mem_followerFeasible_iff.mp hfeas
  rw [P.isBinaryMINLPFeasible_iff]
  dsimp [tightBinaryMINLPSol]
  refine ⟨(P.qInt_add_lt_iff_quad_le_neg_one yStar Δy).mp hlt,
    fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
    fun _ ↦ by split_ifs <;> simp, fun _ ↦ by split_ifs <;> simp, fun _ ↦ by split_ifs <;> simp⟩
  · have hf := hF i; rw [Matrix.mulVec_add, Pi.add_apply] at hf; split_ifs <;> omega
  · have hb := (hB j).1; simp only [Pi.add_apply] at hb; split_ifs <;> omega
  · have hb := (hB j).2; simp only [Pi.add_apply] at hb; split_ifs <;> omega

private lemma indicator_le_of_mul_bound {v s b : ℤ} (hb : b = 0 ∨ b = 1) (h : v ≤ s * b) :
    (if v ≤ 0 then (0 : ℤ) else 1) ≤ b := by
  split_ifs with hv
  · rcases hb with rfl | rfl <;> omega
  · rcases hb with rfl | rfl <;> omega

private lemma tightBinary_le_of_feasible {P : ILPQILP n₁ n₂ m₁ m₂}
    {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ} {sol : BinaryMINLPSol m₂ n₂}
    (hsol : P.IsBinaryMINLPFeasible xStar yStar sol) :
    (∀ i, (P.tightBinaryMINLPSol sol.Δy).τ i ≤ sol.τ i) ∧
      (∀ j, (P.tightBinaryMINLPSol sol.Δy).ρ j ≤ sol.ρ j) ∧
      (∀ j, (P.tightBinaryMINLPSol sol.Δy).σ j ≤ sol.σ j) := by
  obtain ⟨_, hτ, hρ, hσ, hτBin, hρBin, hσBin⟩ := P.isBinaryMINLPFeasible_iff.mp hsol
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ indicator_le_of_mul_bound (hσBin j) (hσ j)⟩
  · simpa [ILPQILP.tightBinaryMINLPSol, neg_nonpos] using
      indicator_le_of_mul_bound (hτBin i) (hτ i)
  · simpa [ILPQILP.tightBinaryMINLPSol, neg_nonpos] using
      indicator_le_of_mul_bound (hρBin j) (hρ j)

/-- Completeness / feasibility equivalence of Binary-MINLP: for `(x*, y*) ∈ SLR`, Binary-MINLP is
feasible if and only if `(x*, y*)` is bilevel-infeasible. -/
theorem ILPQILP.exists_binaryMINLPFeasible_iff_isBilevelInfeasible
    {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
      P.slr) :
    (∃ sol, P.IsBinaryMINLPFeasible xStar yStar sol) ↔
      P.IsBilevelInfeasible
        (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) := by
  rw [P.isBilevelInfeasible_intCast_iff_exists_dir hslr]
  exact ⟨fun ⟨sol, hsol⟩ ↦
      ⟨sol.Δy, hsol.add_mem_followerFeasible (P.mem_followerFeasible_of_mem_slr hslr),
        hsol.qInt_add_lt⟩,
    fun ⟨Δy, hfeas, hlt⟩ ↦
      ⟨P.tightBinaryMINLPSol Δy, P.isBinaryMINLPFeasible_tightBinaryMINLPSol hfeas hlt⟩⟩

/-- Infeasibility of Binary-MINLP at `(x*, y*) ∈ SLR` certifies bilevel-feasibility of
`(x*, y*)`. -/
theorem ILPQILP.not_exists_binaryMINLPFeasible_iff_isBilevelFeasible
    {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
      P.slr) :
    (¬ ∃ sol, P.IsBinaryMINLPFeasible xStar yStar sol) ↔
      P.IsBilevelFeasible
        (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) := by
  rw [P.exists_binaryMINLPFeasible_iff_isBilevelInfeasible hslr, P.isBilevelInfeasible_iff,
    P.isBilevelFeasible_iff]
  tauto

/-- Global optimality predicate for the binary-indicator MINLP at `(x*, y*)`. -/
def ILPQILP.IsBinaryMINLPOptimal (xStar : Fin n₁ → ℤ) (yStar : Fin n₂ → ℤ)
    (sol : BinaryMINLPSol m₂ n₂) : Prop :=
  P.IsBinaryMINLPFeasible xStar yStar sol ∧
    ∀ sol', P.IsBinaryMINLPFeasible xStar yStar sol' → sol.obj ≤ sol'.obj

@[simp]
lemma ILPQILP.isBinaryMINLPOptimal_iff {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : BinaryMINLPSol m₂ n₂} :
    P.IsBinaryMINLPOptimal xStar yStar sol ↔
      P.IsBinaryMINLPFeasible xStar yStar sol ∧
        ∀ sol', P.IsBinaryMINLPFeasible xStar yStar sol' → sol.obj ≤ sol'.obj := by rfl

/-- Exact `L₀` indicator characterization: for `(x*, y*) ∈ SLR`, at every optimal solution `sol` of
Binary-MINLP, `τᵢ = 0 ↔ 0 ≤ Bᵢ Δy`, `ρⱼ = 0 ↔ 0 ≤ Δyⱼ`, `σⱼ = 0 ↔ Δyⱼ ≤ 0`, and
`sol.obj = redundancyViolationSupportCard P sol.Δy`. -/
theorem ILPQILP.IsBinaryMINLPOptimal.indicators_and_obj
    {P : ILPQILP n₁ n₂ m₁ m₂} {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    {sol : BinaryMINLPSol m₂ n₂}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈ P.slr)
    (hopt : P.IsBinaryMINLPOptimal xStar yStar sol) :
    (∀ i, sol.τ i = 0 ↔ 0 ≤ (P.B *ᵥ sol.Δy) i) ∧
      (∀ j, sol.ρ j = 0 ↔ 0 ≤ sol.Δy j) ∧
      (∀ j, sol.σ j = 0 ↔ sol.Δy j ≤ 0) ∧
      sol.obj = (P.redundancyViolationSupportCard sol.Δy : ℤ) := by
  obtain ⟨hfeas, hmin⟩ := P.isBinaryMINLPOptimal_iff.mp hopt
  have hyPlus := hfeas.add_mem_followerFeasible (P.mem_followerFeasible_of_mem_slr hslr)
  have hobj_le := hmin (P.tightBinaryMINLPSol sol.Δy)
    (P.isBinaryMINLPFeasible_tightBinaryMINLPSol hyPlus hfeas.qInt_add_lt)
  obtain ⟨hτ_le, hρ_le, hσ_le⟩ := tightBinary_le_of_feasible hfeas
  have hsum_τ : ∑ i, (P.tightBinaryMINLPSol sol.Δy).τ i ≤ ∑ i, sol.τ i :=
    Finset.sum_le_sum fun i _ ↦ hτ_le i
  have hsum_ρσ : ∑ j, ((P.tightBinaryMINLPSol sol.Δy).ρ j + (P.tightBinaryMINLPSol sol.Δy).σ j) ≤
      ∑ j, (sol.ρ j + sol.σ j) :=
    Finset.sum_le_sum fun j _ ↦ add_le_add (hρ_le j) (hσ_le j)
  have hobj_eq : sol.obj = (P.tightBinaryMINLPSol sol.Δy).obj := by
    rw [sol.obj_def, (P.tightBinaryMINLPSol sol.Δy).obj_def] at hobj_le ⊢; omega
  have heq_τ : ∑ i, (P.tightBinaryMINLPSol sol.Δy).τ i = ∑ i, sol.τ i := by
    rw [sol.obj_def, (P.tightBinaryMINLPSol sol.Δy).obj_def] at hobj_eq; omega
  have heq_ρσ : ∑ j, ((P.tightBinaryMINLPSol sol.Δy).ρ j + (P.tightBinaryMINLPSol sol.Δy).σ j) =
      ∑ j, (sol.ρ j + sol.σ j) := by
    rw [sol.obj_def, (P.tightBinaryMINLPSol sol.Δy).obj_def] at hobj_eq; omega
  have hτ_eq := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hτ_le i)).mp heq_τ
  have hρσ_eq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ add_le_add (hρ_le j) (hσ_le j))).mp heq_ρσ
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, hobj_eq.trans (P.tightBinaryMINLPSol_obj sol.Δy)⟩
  · rw [← hτ_eq i (Finset.mem_univ i)]
    dsimp [ILPQILP.tightBinaryMINLPSol]
    split_ifs with h <;> simp [h]
  · have hj : sol.ρ j = (P.tightBinaryMINLPSol sol.Δy).ρ j := by
      have := hρσ_eq j (Finset.mem_univ j); have := hρ_le j; have := hσ_le j; omega
    rw [hj]; dsimp [ILPQILP.tightBinaryMINLPSol]; split_ifs with h <;> simp [h]
  · have hj : sol.σ j = (P.tightBinaryMINLPSol sol.Δy).σ j := by
      have := hρσ_eq j (Finset.mem_univ j); have := hρ_le j; have := hσ_le j; omega
    rw [hj]; dsimp [ILPQILP.tightBinaryMINLPSol]; split_ifs with h <;> simp [h]

/-- Global minimum attainment of Binary-MINLP: whenever `(x*, y*)` is bilevel-infeasible,
Binary-MINLP attains its global minimum. -/
theorem ILPQILP.exists_binaryMINLPOptimal_of_isBilevelInfeasible
    {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    (hbi : P.IsBilevelInfeasible
      (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar)) :
    ∃ sol, P.IsBinaryMINLPOptimal xStar yStar sol := by
  classical
  have hslr := (P.isBilevelInfeasible_iff.mp hbi).1
  have hyStar := P.mem_followerFeasible_of_mem_slr hslr
  obtain ⟨Δy₀, hfeas₀, hlt₀⟩ := (P.isBilevelInfeasible_intCast_iff_exists_dir hslr).mp hbi
  let impSet : Set (Fin n₂ → ℤ) := {ŷ ∈ P.followerFeasible xStar | P.qInt ŷ < P.qInt yStar}
  have himpFin : impSet.Finite := (P.finite_followerFeasible xStar).subset fun _ h ↦ h.1
  let s : Finset (Fin n₂ → ℤ) := himpFin.toFinset
  have hsne : s.Nonempty := ⟨yStar + Δy₀, (Set.Finite.mem_toFinset himpFin).mpr ⟨hfeas₀, hlt₀⟩⟩
  obtain ⟨ŷMin, hŷMem, hŷMin⟩ :=
    s.exists_min_image (fun ŷ ↦ P.redundancyViolationSupportCard (ŷ - yStar)) hsne
  obtain ⟨hŷFeas, hŷLt⟩ := (Set.Finite.mem_toFinset himpFin).mp hŷMem
  refine ⟨P.tightBinaryMINLPSol (ŷMin - yStar),
    P.isBinaryMINLPFeasible_tightBinaryMINLPSol (by simpa using hŷFeas) (by simpa using hŷLt),
    fun sol' hsol' ↦ ?_⟩
  have hnat := hŷMin (yStar + sol'.Δy)
    ((Set.Finite.mem_toFinset himpFin).mpr
      ⟨hsol'.add_mem_followerFeasible hyStar, hsol'.qInt_add_lt⟩)
  simp only [add_sub_cancel_left] at hnat
  have h1 : (P.redundancyViolationSupportCard (ŷMin - yStar) : ℤ) ≤
      (P.redundancyViolationSupportCard sol'.Δy : ℤ) := by exact_mod_cast hnat
  obtain ⟨hτ_le, hρ_le, hσ_le⟩ := tightBinary_le_of_feasible hsol'
  have htight_le : (P.tightBinaryMINLPSol sol'.Δy).obj ≤ sol'.obj := by
    rw [(P.tightBinaryMINLPSol sol'.Δy).obj_def, sol'.obj_def]
    exact add_le_add (Finset.sum_le_sum fun i _ ↦ hτ_le i)
      (Finset.sum_le_sum fun j _ ↦ add_le_add (hρ_le j) (hσ_le j))
  rw [P.tightBinaryMINLPSol_obj]
  rw [← P.tightBinaryMINLPSol_obj sol'.Δy] at h1
  exact h1.trans htight_le

end BinaryMINLP

/-! ### Follower-solution IDG and heuristic direction-pool IDG -/

section FollowerAndPoolIDG

variable {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)

/-- Greedy follower-solution IDG (`FG` / `FO`): any follower-feasible response `ŷ ∈ Y(x*)` with
`qInt(ŷ) < qInt(y*)` produces an improving direction `Δŷ = ŷ - y*` placing `(x*, y*)` in
`int(T⁺(ŷ - y*))`. -/
theorem ILPQILP.followerSol_mem_interior_tPlus {xStar : Fin n₁ → ℤ} {yStar ŷ : Fin n₂ → ℤ}
    (hŷ : ŷ ∈ P.followerFeasible xStar) (hlt : P.qInt ŷ < P.qInt yStar) :
    (P.R *ᵥ (ŷ - yStar) ≠ 0 ∨ P.g ⬝ᵥ (ŷ - yStar) < 0) ∧
      (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
        interior (P.tPlus (ŷ - yStar)) := by
  have hadd : yStar + (ŷ - yStar) = ŷ := add_sub_cancel yStar ŷ
  have hfeas' : yStar + (ŷ - yStar) ∈ P.followerFeasible xStar := by rw [hadd]; exact hŷ
  have hlt' : P.qInt (yStar + (ŷ - yStar)) < P.qInt yStar := by rw [hadd]; exact hlt
  exact ⟨P.dir_nondeg_of_qInt_add_lt hlt',
    P.mem_interior_tPlus_of_add_mem_followerFeasible hfeas' hlt'⟩

/-- Any strictly improving follower response `ŷ ∈ Y(x*)` certifies bilevel-infeasibility of
`(x*, y*) ∈ SLR`. -/
theorem ILPQILP.followerSol_isBilevelInfeasible {xStar : Fin n₁ → ℤ} {yStar ŷ : Fin n₂ → ℤ}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈ P.slr)
    (hŷ : ŷ ∈ P.followerFeasible xStar) (hlt : P.qInt ŷ < P.qInt yStar) :
    P.IsBilevelInfeasible
      (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) := by
  have hadd : yStar + (ŷ - yStar) = ŷ := add_sub_cancel yStar ŷ
  exact P.isBilevelInfeasible_of_add_mem_followerFeasible (Δy := ŷ - yStar) hslr
    (by rw [hadd]; exact hŷ) (by rw [hadd]; exact hlt)

/-- Implicit bilevel-feasibility check in optimal follower-solution IDG (`FO`): for
`(x*, y*) ∈ SLR`, `Φ(x*) = q(y*)` holds if and only if `(x*, y*)` is bilevel-feasible. -/
theorem ILPQILP.valueFun_eq_qInt_iff_isBilevelFeasible
    {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
      P.slr) :
    P.valueFun xStar = ((P.qInt yStar : ℝ) : WithTop ℝ) ↔
      P.IsBilevelFeasible
        (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) := by
  have hyStar := P.mem_followerFeasible_of_mem_slr hslr
  rw [P.valueFun_eq_coe_iff_mem_followerOpt hyStar, P.isBilevelFeasible_iff, P.mem_feasibleSet_iff]
  refine ⟨fun hopt ↦ ⟨xStar, yStar, rfl, (P.mem_slrRel_iff.mp (P.mem_slr_iff.mp hslr).1).1, hopt⟩,
    ?_⟩
  rintro ⟨x, y, heq, _, hopt⟩
  have hx : x = xStar :=
    funext fun i ↦ Int.cast_injective (congr_fun (congrArg Prod.fst heq) i).symm
  have hy : y = yStar :=
    funext fun j ↦ Int.cast_injective (congr_fun (congrArg Prod.snd heq) j).symm
  subst x y
  exact hopt

/-- Optimal follower-solution IDG (`FO`) at a bilevel-infeasible point `(x*, y*)`: every optimal
follower response `ŷ ∈ Ω(x*)` strictly improves `y*` and yields `(x*, y*) ∈ int(T⁺(ŷ - y*))`. -/
theorem ILPQILP.followerOpt_mem_interior_tPlus_of_isBilevelInfeasible
    {xStar : Fin n₁ → ℤ} {yStar ŷ : Fin n₂ → ℤ}
    (hbi : P.IsBilevelInfeasible
      (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar))
    (hŷOpt : ŷ ∈ P.followerOpt xStar) :
    P.qInt ŷ < P.qInt yStar ∧
      (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
        interior (P.tPlus (ŷ - yStar)) := by
  have hslr := (P.isBilevelInfeasible_iff.mp hbi).1
  obtain ⟨Δy, hfeas, hlt⟩ := (P.isBilevelInfeasible_intCast_iff_exists_dir hslr).mp hbi
  obtain ⟨hŷFeas, hŷMin⟩ := P.mem_followerOpt_iff.mp hŷOpt
  have hŷLt : P.qInt ŷ < P.qInt yStar := (hŷMin (yStar + Δy) hfeas).trans_lt hlt
  exact ⟨hŷLt, (P.followerSol_mem_interior_tPlus hŷFeas hŷLt).2⟩

/-- Heuristic pool direction check verifying follower feasibility `y* + Δy' ∈ Y(x*)` and the
integer quadratic improvement condition `Δy'ᵀ R Δy' + 2 Δy'ᵀ R y* + gᵀ Δy' ≤ -1`. -/
def ILPQILP.IsValidPoolDirection (xStar : Fin n₁ → ℤ) (yStar : Fin n₂ → ℤ)
    (Δy' : Fin n₂ → ℤ) : Prop :=
  yStar + Δy' ∈ P.followerFeasible xStar ∧
    Δy' ⬝ᵥ (P.R *ᵥ Δy') + 2 * (Δy' ⬝ᵥ (P.R *ᵥ yStar)) + P.g ⬝ᵥ Δy' ≤ -1

@[simp]
lemma ILPQILP.isValidPoolDirection_iff {xStar : Fin n₁ → ℤ} {yStar Δy' : Fin n₂ → ℤ} :
    P.IsValidPoolDirection xStar yStar Δy' ↔
      yStar + Δy' ∈ P.followerFeasible xStar ∧
        Δy' ⬝ᵥ (P.R *ᵥ Δy') + 2 * (Δy' ⬝ᵥ (P.R *ᵥ yStar)) + P.g ⬝ᵥ Δy' ≤ -1 := by rfl

/-- Soundness of a single valid pool direction `Δy'` at `(x*, y*) ∈ SLR`: `Δy'` certifies
`IsBilevelInfeasible (x*, y*)` and `(x*, y*) ∈ int(T⁺(Δy'))` without an explicit bilevel-feasibility
check. -/
theorem ILPQILP.IsValidPoolDirection.soundness {P : ILPQILP n₁ n₂ m₁ m₂}
    {xStar : Fin n₁ → ℤ} {yStar Δy' : Fin n₂ → ℤ}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈ P.slr)
    (hvalid : P.IsValidPoolDirection xStar yStar Δy') :
    P.qInt (yStar + Δy') < P.qInt yStar ∧
      (P.R *ᵥ Δy' ≠ 0 ∨ P.g ⬝ᵥ Δy' < 0) ∧
      (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
        interior (P.tPlus Δy') ∧
      P.IsBilevelInfeasible
        (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) := by
  obtain ⟨hfeas, hquad⟩ := P.isValidPoolDirection_iff.mp hvalid
  have hlt := (P.qInt_add_lt_iff_quad_le_neg_one yStar Δy').mpr hquad
  exact ⟨hlt, P.dir_nondeg_of_qInt_add_lt hlt,
    P.mem_interior_tPlus_of_add_mem_followerFeasible hfeas hlt,
    P.isBilevelInfeasible_of_add_mem_followerFeasible hslr hfeas hlt⟩

/-- Any direction in `pool : Finset (Fin n₂ → ℤ)` satisfying `IsValidPoolDirection` at
`(x*, y*) ∈ SLR` certifies `IsBilevelInfeasible (x*, y*)` and yields a pool member placing
`(x*, y*)` in `int(T⁺(Δy'))`. -/
theorem ILPQILP.exists_mem_pool_valid_certifies_infeasible
    {xStar : Fin n₁ → ℤ} {yStar : Fin n₂ → ℤ} {pool : Finset (Fin n₂ → ℤ)}
    (hslr : (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈ P.slr)
    (hpool : ∃ Δy' ∈ pool, P.IsValidPoolDirection xStar yStar Δy') :
    P.IsBilevelInfeasible
        (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∧
      ∃ Δy' ∈ pool,
        (P.R *ᵥ Δy' ≠ 0 ∨ P.g ⬝ᵥ Δy' < 0) ∧
        (Pi.intCastAddMonoidHom (Fin n₁) xStar, Pi.intCastAddMonoidHom (Fin n₂) yStar) ∈
          interior (P.tPlus Δy') := by
  obtain ⟨Δy', hmem, hvalid⟩ := hpool
  obtain ⟨_, hdir, hint, hbi⟩ := hvalid.soundness hslr
  exact ⟨hbi, Δy', hmem, hdir, hint⟩

end FollowerAndPoolIDG

/-! ### Initial `±1` unit-direction pool and heuristic incompleteness on non-convex instances -/

/-- Initial improving-direction pool `{±eⱼ | j ∈ Fin n₂}` of signed unit vectors in `ℤ^{n₂}`. -/
def unitDirectionPool (n₂ : ℕ) : Finset (Fin n₂ → ℤ) :=
  (Finset.univ.image fun j : Fin n₂ ↦ Pi.single j (1 : ℤ)) ∪
    (Finset.univ.image fun j : Fin n₂ ↦ Pi.single j (-1 : ℤ))

@[simp]
lemma mem_unitDirectionPool_iff {n₂ : ℕ} {Δy : Fin n₂ → ℤ} :
    Δy ∈ unitDirectionPool n₂ ↔
      (∃ j : Fin n₂, Pi.single j (1 : ℤ) = Δy) ∨ (∃ j : Fin n₂, Pi.single j (-1 : ℤ) = Δy) := by
  simp [unitDirectionPool]

private lemma single_int_injective {n₂ : ℕ} {c : ℤ} (hc : c ≠ 0) :
    Function.Injective (fun j : Fin n₂ ↦ Pi.single j c) := by
  intro j₁ j₂ h
  by_contra hne
  have h1 := congr_fun h j₁
  dsimp at h1
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
  exact hc h1

/-- The initial signed unit-vector pool `unitDirectionPool n₂` has cardinality `2 * n₂`. -/
@[simp]
theorem card_unitDirectionPool (n₂ : ℕ) :
    (unitDirectionPool n₂).card = 2 * n₂ := by
  have hdisj : Disjoint
      (Finset.univ.image fun j : Fin n₂ ↦ Pi.single j (1 : ℤ))
      (Finset.univ.image fun j : Fin n₂ ↦ Pi.single j (-1 : ℤ)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨j₂, _, h2⟩ := Finset.mem_image.mp hv2
    have eval1 := congr_fun h2 j₁
    by_cases hjk : j₁ = j₂
    · subst hjk; simp at eval1
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne hjk] at eval1; omega
  rw [unitDirectionPool, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (single_int_injective (by decide)),
    Finset.card_image_of_injective _ (single_int_injective (by decide)),
    Finset.card_fin]
  ring

/-- Non-convex benchmark witness demonstrating joint inhabitation of optimal Slack-MINLP and
Binary-MINLP solutions together with heuristic incompleteness of `unitDirectionPool`: on a bounded
`ILPQILP 1 1 2 1` instance with `R = [[-2]]` and `g = [3]`, `(x*, y*) = (0, 0)` is
bilevel-infeasible (since `q(2) = -2 < 0 = q(0)`), both exact MINLPs attain their global minimum,
yet no signed unit vector in `unitDirectionPool 1` is a valid improving direction. -/
theorem pool_idg_incomplete_nonconvex_example :
    ∃ (P : ILPQILP 1 1 2 1) (xStar : Fin 1 → ℤ) (yStar : Fin 1 → ℤ),
      P.IsBoundedSLR ∧
      P.IsBilevelInfeasible
        (Pi.intCastAddMonoidHom (Fin 1) xStar, Pi.intCastAddMonoidHom (Fin 1) yStar) ∧
      (∃ solS, P.IsSlackMINLPOptimal xStar yStar solS) ∧
      (∃ solB, P.IsBinaryMINLPOptimal xStar yStar solB) ∧
      (∀ Δy' ∈ unitDirectionPool 1, ¬ P.IsValidPoolDirection xStar yStar Δy') := by
  let P : ILPQILP 1 1 2 1 :=
    { c := fun _ ↦ 1
      d := fun _ ↦ 1
      M := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
      N := 0
      h := fun i ↦ if i = 0 then 0 else -1
      A := Matrix.of fun _ _ ↦ 1
      B := Matrix.of fun _ _ ↦ 1
      f := fun _ ↦ 0
      ℓ := fun _ ↦ 0
      u := fun _ ↦ 2
      R := Matrix.of fun _ _ ↦ -2
      g := fun _ ↦ 3
      R_symm := by ext i j; fin_cases i; fin_cases j; rfl }
  let xStar : Fin 1 → ℤ := 0
  let yStar : Fin 1 → ℤ := 0
  have hslr : (Pi.intCastAddMonoidHom (Fin 1) xStar, Pi.intCastAddMonoidHom (Fin 1) yStar) ∈
      P.slr := by
    rw [P.mem_slr_iff, P.mem_slrRel_iff, P.leaderConstr_iff, P.followerConstrReal_iff,
      mem_intProd_iff]
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩, ⟨xStar, rfl⟩, ⟨yStar, rfl⟩⟩
    · fin_cases i <;> simp [P, xStar, yStar, Matrix.mulVec, dotProduct]
    · fin_cases i; simp [P, xStar, yStar, Matrix.mulVec, dotProduct]
    · fin_cases j; simp [P, yStar]
  let Δy₂ : Fin 1 → ℤ := fun _ ↦ 2
  have hbi : P.IsBilevelInfeasible
      (Pi.intCastAddMonoidHom (Fin 1) xStar, Pi.intCastAddMonoidHom (Fin 1) yStar) := by
    refine P.isBilevelInfeasible_of_add_mem_followerFeasible (Δy := Δy₂) hslr ?_ ?_
    · rw [P.mem_followerFeasible_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i; simp [P, xStar, yStar, Δy₂, Matrix.mulVec, dotProduct]
      · fin_cases j; simp [P, yStar, Δy₂]
    · rw [P.qInt_def, P.qInt_def]
      simp [P, yStar, Δy₂, Matrix.mulVec, dotProduct]
  have hbdd : P.IsBoundedSLR := by
    rw [P.isBoundedSLR_iff, isBounded_iff_forall_norm_le]
    refine ⟨2, fun z hz ↦ ?_⟩
    obtain ⟨hL, hF⟩ := P.mem_slrRel_iff.mp hz
    obtain ⟨_, hB⟩ := P.followerConstrReal_iff.mp hF
    have hL0 := P.leaderConstr_iff.mp hL 0
    have hL1 := P.leaderConstr_iff.mp hL 1
    have hB0 := hB 0
    simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.zero_apply,
      Fin.sum_univ_one, Fin.isValue, ↓reduceIte, one_mul, zero_mul, add_zero, neg_mul,
      Int.cast_zero, Int.cast_ofNat, (show (1 : Fin 2) ≠ 0 by decide)] at hL0 hL1 hB0
    have hx : ‖z.1‖ ≤ 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j; fin_cases j
      change ‖z.1 0‖ ≤ 2
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
    have hy : ‖z.2‖ ≤ 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j; fin_cases j
      change ‖z.2 0‖ ≤ 2
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hB0.1], by linarith [hB0.2]⟩
    exact (Prod.norm_def z ▸ max_le hx hy)
  refine ⟨P, xStar, yStar, hbdd, hbi,
    P.exists_slackMINLPOptimal_of_isBilevelInfeasible hbi,
    P.exists_binaryMINLPOptimal_of_isBilevelInfeasible hbi, ?_⟩
  intro Δy' hmem hvalid
  obtain ⟨hfeas, hquad⟩ := P.isValidPoolDirection_iff.mp hvalid
  rcases mem_unitDirectionPool_iff.mp hmem with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · fin_cases j; simp [P, yStar, Matrix.mulVec, dotProduct] at hquad
  · fin_cases j
    have hb := ((P.mem_followerFeasible_iff.mp hfeas).2 0).1
    simp [P, yStar] at hb

end Papers.arxiv_2610_01197
