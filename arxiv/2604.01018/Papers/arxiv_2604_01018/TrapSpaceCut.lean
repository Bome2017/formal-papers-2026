module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyungduk Moon, Kangbok Lee, Loïc Paulevé,
   "A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem",
   arXiv:2604.01018, https://arxiv.org/abs/2604.01018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01018.BilevelModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Trap Space Cut and Subspace Separation IP (`arXiv:2604.01018`)

Formalizes control-preserving trap spaces, the trap space Benders feasibility cut, and the
subspace separation integer program `S*(d)` for the synchronous attractor control problem
(`SACP(Tmax)`) from Section 3.2 and Appendix proof
`\label{subsec:proof-trap-space-cut}` of Kyungduk Moon, Kangbok Lee, and Loïc Paulevé, *A Bilevel
Integer Programming Approach for the Synchronous Attractor Control Problem*
(`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **Control-preserving trap spaces**: `isTrapSpace_controlledUpdate_of_le`.
- **Trap space cut and validity**: `trapSpaceCutLHS`, `forall_phenGene_eq_false_of_h_eq_one`,
  `trapSpaceCut_valid_ulp`.
- **Subspace separation IP `S*(d)`**: `SubspaceVars`, `SubspaceVars.IsBinary`, `subspaceObj`,
  `subspaceObj_eq_cut_literals`, `IsSubspaceFeasible`, `isSubspaceFeasible_sound`.
- **Separation cut theorems**: `separation_cut_valid_ulp`, `separation_cut_excludes_candidate`,
  `not_one_le_trapSpaceCutLHS_of_isSubspaceFeasible`, `not_isULPFeasible_of_isSubspaceFeasible`.
- **Non-vacuity witness**: `toyZeroTrapSubspaceVars`,
  `isSufficientlyLargeTmax_toyTwoGeneCNF_two`, `toyTwoGeneCNF_subspace_separation_witness`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 3.2 (`\label{subsec:trap-space-cut}`, lines 1215–1372):
  - Theorem `\label{thm:control-preserving-trap-spaces}` (lines 1227–1265):
    `isTrapSpace_controlledUpdate_of_le`.
  - Trap space cut `\label{eq:trap-space-cut}` and Theorem `\label{thm:trap-space-cut}`
    (lines 1272–1285): `trapSpaceCutLHS`, `forall_phenGene_eq_false_of_h_eq_one`,
    `trapSpaceCut_valid_ulp`.
  - Subspace separation IP `\label{eq:separation-IP-obj}` through
    `\label{eq:separation-IP-domain}` (lines 1297–1332): `SubspaceVars`,
    `SubspaceVars.IsBinary`, `subspaceObj`, `subspaceObj_eq_cut_literals`, `IsSubspaceFeasible`,
    `isSubspaceFeasible_sound`.
  - Theorem `\label{thm:separation-1}` (lines 1359–1372): `separation_cut_valid_ulp`,
    `separation_cut_excludes_candidate`, `not_one_le_trapSpaceCutLHS_of_isSubspaceFeasible`,
    `not_isULPFeasible_of_isSubspaceFeasible`.
- Appendix `\label{subsec:proof-trap-space-cut}` (lines 1901–1917): `trapSpaceCut_valid_ulp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Control-Preserving Trap Spaces -/

section ControlPreservingTrapSpaces

/-- A trap space `h` under valid control `u` remains a trap space under any valid control `d`
extending `u` that never fixes a controllable gene `j` to `!k` when `h j.1 k = 1`
(`eq:trap-space-condition`). -/
theorem isTrapSpace_controlledUpdate_of_le {Gene : Type*} [DecidableEq Gene]
    (bn : BooleanNetwork Gene) {u d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ}
    (hu : IsControl u) (hd : IsControl d) (h_le : IsSubcontrol u d) {h : Gene → Bool → ℝ}
    (hh : IsTrapSpace (bn.controlledUpdate u) h)
    (h_cond : ∀ (j : {j : Gene // j ∈ bn.ctrl}) (k : Bool), h j.1 k = 1 → d j (!k) = 0) :
    IsTrapSpace (bn.controlledUpdate d) h := by
  refine ⟨hh.1, fun x hx i k hik ↦ ?_⟩
  have htrap_u : bn.controlledUpdate u x i = k := hh.2 x hx i k hik
  by_cases hi : i ∈ bn.ctrl
  · let j : {j : Gene // j ∈ bn.ctrl} := ⟨i, hi⟩
    have hdk_opp : d j (!k) = 0 := h_cond j k hik
    rcases (Optimization.isBinary_iff _).mp (hu.binary j k) with huk0 | huk1
    · rcases (Optimization.isBinary_iff _).mp (hu.binary j (!k)) with huopp0 | huopp1
      · rcases (Optimization.isBinary_iff _).mp (hd.binary j k) with hdk0 | hdk1
        · have hdf : d j false = 0 := by cases k <;> simpa using ‹_›
          have hdt : d j true = 0 := by cases k <;> simpa using ‹_›
          have huf : u j false = 0 := by cases k <;> simpa using ‹_›
          have hut : u j true = 0 := by cases k <;> simpa using ‹_›
          rw [BooleanNetwork.controlledUpdate_of_eq_zero hi hdf hdt]
          rwa [BooleanNetwork.controlledUpdate_of_eq_zero hi huf hut] at htrap_u
        · exact BooleanNetwork.controlledUpdate_of_eq_one hd hi hdk1
      · exfalso
        have hle_opp : u j (!k) ≤ d j (!k) := h_le j (!k)
        linarith
    · have hdk1 : d j k = 1 :=
        le_antisymm (hd.binary j k).le_one (huk1 ▸ h_le j k)
      exact BooleanNetwork.controlledUpdate_of_eq_one hd hi hdk1
  · rw [BooleanNetwork.controlledUpdate_of_not_mem hi]
    rwa [BooleanNetwork.controlledUpdate_of_not_mem hi] at htrap_u

end ControlPreservingTrapSpaces

/-! ### The Trap Space Cut and Validity for ULP -/

section TrapSpaceCut

/-- Left-hand side of the trap space cut (`eq:trap-space-cut`) for trap space `(u, h)` evaluated
at candidate control `d`. -/
def trapSpaceCutLHS {Gene : Type*} [DecidableEq Gene] (N : CNFBooleanNetwork Gene)
    (u : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (h : Gene → Bool → ℝ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) : ℝ :=
  ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool,
    (u j k * (1 - d j k) + (1 - u j k) * h j.1 k * d j (!k))

lemma trapSpaceCutLHS_def {Gene : Type*} [DecidableEq Gene] (N : CNFBooleanNetwork Gene)
    (u : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (h : Gene → Bool → ℝ) :
    trapSpaceCutLHS N u h = fun d ↦ ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool,
      (u j k * (1 - d j k) + (1 - u j k) * h j.1 k * d j (!k)) := rfl

@[simp, grind =]
lemma trapSpaceCutLHS_apply {Gene : Type*} [DecidableEq Gene] (N : CNFBooleanNetwork Gene)
    (u : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (h : Gene → Bool → ℝ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    trapSpaceCutLHS N u h d = ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool,
      (u j k * (1 - d j k) + (1 - u j k) * h j.1 k * d j (!k)) := rfl

/-- If `h N.phenGene false = 1`, then every state `x` in the subspace `h` satisfies
`x N.phenGene = false`. -/
lemma forall_phenGene_eq_false_of_h_eq_one {Gene : Type*} [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {h : Gene → Bool → ℝ} (h0 : h N.phenGene false = 1) :
    ∀ x, InSubspace h x → x N.phenGene = false :=
  fun _ hx ↦ hx N.phenGene false h0

private lemma trapSpaceCut_eq_zero_conditions {Gene : Type*} [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {u d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    {h : Gene → Bool → ℝ} (hu : IsControl u) (hd : IsControl d) (hh : IsSubspaceVec h)
    (hlt : trapSpaceCutLHS N u h d < 1) :
    IsSubcontrol u d ∧ ∀ (j : {j : Gene // j ∈ N.ctrl}) (k : Bool), h j.1 k = 1 → d j (!k) = 0 := by
  have ht1_bin : ∀ j k, Optimization.IsBinary (u j k * (1 - d j k)) := fun j k ↦
    (hu.binary j k).mul (hd.binary j k).one_sub
  have ht2_bin : ∀ j k, Optimization.IsBinary ((1 - u j k) * h j.1 k * d j (!k)) := fun j k ↦
    ((hu.binary j k).one_sub.mul (hh.1 j.1 k)).mul (hd.binary j (!k))
  have hterm_nonneg : ∀ (j : {j : Gene // j ∈ N.ctrl}) (k : Bool),
      0 ≤ u j k * (1 - d j k) + (1 - u j k) * h j.1 k * d j (!k) := fun j k ↦
    add_nonneg (ht1_bin j k).nonneg (ht2_bin j k).nonneg
  have hterm_lt : ∀ (j : {j : Gene // j ∈ N.ctrl}) (k : Bool),
      u j k * (1 - d j k) + (1 - u j k) * h j.1 k * d j (!k) < 1 := by
    intro j k
    have hinner : u j k * (1 - d j k) + (1 - u j k) * h j.1 k * d j (!k) ≤
        ∑ k' : Bool, (u j k' * (1 - d j k') + (1 - u j k') * h j.1 k' * d j (!k')) :=
      Finset.single_le_sum (fun k' _ ↦ hterm_nonneg j k') (Finset.mem_univ k)
    have houter : (∑ k' : Bool, (u j k' * (1 - d j k') + (1 - u j k') * h j.1 k' * d j (!k'))) ≤
        trapSpaceCutLHS N u h d := by
      rw [trapSpaceCutLHS_apply]
      exact Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hterm_nonneg j' k')
        (Finset.mem_univ j)
    linarith
  have ht1_zero : ∀ j k, u j k * (1 - d j k) = 0 := fun j k ↦
    (ht1_bin j k).eq_zero_of_ne_one fun h1 ↦ by
      linarith [hterm_lt j k, (ht2_bin j k).nonneg]
  have ht2_zero : ∀ j k, (1 - u j k) * h j.1 k * d j (!k) = 0 := fun j k ↦
    (ht2_bin j k).eq_zero_of_ne_one fun h1 ↦ by
      linarith [hterm_lt j k, (ht1_bin j k).nonneg]
  have hsub : IsSubcontrol u d := by
    intro j k
    rcases (Optimization.isBinary_iff _).mp (hu.binary j k) with hu0 | hu1
    · exact hu0 ▸ (hd.binary j k).nonneg
    · have hprod := ht1_zero j k
      rw [hu1, one_mul] at hprod
      linarith
  refine ⟨hsub, fun j k hik ↦ ?_⟩
  rcases (Optimization.isBinary_iff _).mp (hu.binary j k) with hu0 | hu1
  · have hprod := ht2_zero j k
    rw [hu0, sub_zero, one_mul, hik, one_mul] at hprod
    exact hprod
  · have hdk1 : d j k = 1 := le_antisymm (hd.binary j k).le_one (hu1 ▸ hsub j k)
    exact hd.eq_zero_of_eq_one hdk1

/-- Validity of the trap space cut (`eq:trap-space-cut`) for `ULP`: if `Tmax > 0` is sufficiently
large and `h` is a fully forbidden trap space under valid control `u`, then every ULP-feasible
control `d` satisfies `1 ≤ trapSpaceCutLHS N u h d`. -/
theorem trapSpaceCut_valid_ulp {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (hLarge : IsSufficientlyLargeTmax N.toBooleanNetwork Tmax)
    {u : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hu : IsControl u)
    {h : Gene → Bool → ℝ} (hh : IsTrapSpace (N.toBooleanNetwork.controlledUpdate u) h)
    (hforb : ∀ x, InSubspace h x → x N.phenGene = false)
    {targetSize : ℕ} {prevControls : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {p : ℝ}
    (hulp : IsULPFeasible N Tmax targetSize prevControls d p) :
    1 ≤ trapSpaceCutLHS N u h d := by
  by_contra hnot
  have hlt : trapSpaceCutLHS N u h d < 1 := lt_of_not_ge hnot
  obtain ⟨hd, _, _, _, hp1, sol, hopt, hsolp⟩ := (isULPFeasible_iff).mp hulp
  have hfc : IsFeasibleControl N.toBooleanNetwork Tmax d :=
    ((exists_isLLPOptimal_one_iff hTmax hd).mp ⟨sol, hopt, hsolp.trans hp1⟩).1
  have hfcInf : IsFeasibleControlInf N.toBooleanNetwork d :=
    (isFeasibleControl_iff_isFeasibleControlInf_of_isSufficientlyLarge hLarge d).mp hfc
  obtain ⟨h_le, h_cond⟩ := trapSpaceCut_eq_zero_conditions hu hd hh.1 hlt
  have htrap_d : IsTrapSpace (N.toBooleanNetwork.controlledUpdate d) h :=
    isTrapSpace_controlledUpdate_of_le N.toBooleanNetwork hu hd h_le hh h_cond
  obtain ⟨A, ⟨x₀, hx₀, rfl⟩, hsub⟩ := exists_attractor_subset_of_isTrapSpace htrap_d
  have hph_all : ∀ y ∈ attractorOrbit (N.toBooleanNetwork.controlledUpdate d) x₀,
      N.toBooleanNetwork.phenotype y = true :=
    ((isFeasibleControlInf_iff_forall_attractor N.toBooleanNetwork d).mp hfcInf).2 _
      ⟨x₀, hx₀, rfl⟩
  have hgene_all : ∀ y ∈ attractorOrbit (N.toBooleanNetwork.controlledUpdate d) x₀,
      y N.phenGene = true :=
    (forall_phenGene_eq_true_iff_forall_phenotype_eq_true N d hx₀).mpr hph_all
  have hx₀_mem := mem_attractorOrbit_self hx₀
  have hx₀_true : x₀ N.phenGene = true := hgene_all x₀ hx₀_mem
  have hx₀_false : x₀ N.phenGene = false := hforb x₀ (hsub hx₀_mem)
  rw [hx₀_true] at hx₀_false
  exact Bool.noConfusion hx₀_false

end TrapSpaceCut

/-! ### Subspace Separation IP `S*(d)` -/

section SubspaceSeparationIP

/-- Decision variables `(u, h)` of the subspace separation integer program `S*(d)` over CNF
Boolean network `N`. -/
@[ext]
structure SubspaceVars {Gene : Type*} [DecidableEq Gene] (N : CNFBooleanNetwork Gene) where
  /-- Auxiliary control indicator variables `u^k_j` for controllable genes `j ∈ N.ctrl`. -/
  u : {j : Gene // j ∈ N.ctrl} → Bool → ℝ
  /-- Trap space indicator variables `h^k_i` for genes `i : Gene`. -/
  h : Gene → Bool → ℝ

namespace SubspaceVars

variable {Gene : Type*} [DecidableEq Gene] {N : CNFBooleanNetwork Gene}

/-- Binary domain condition (`eq:separation-IP-domain`) requiring all variables of `sv` to lie
in `{0, 1}`. -/
def IsBinary (sv : SubspaceVars N) : Prop :=
  IsBinaryControl sv.u ∧ ∀ i k, Optimization.IsBinary (sv.h i k)

lemma isBinary_def (sv : SubspaceVars N) :
    sv.IsBinary = (IsBinaryControl sv.u ∧ ∀ i k, Optimization.IsBinary (sv.h i k)) := rfl

@[simp, grind =]
lemma isBinary_iff {sv : SubspaceVars N} :
    sv.IsBinary ↔ IsBinaryControl sv.u ∧ ∀ i k, Optimization.IsBinary (sv.h i k) := Iff.rfl

lemma IsBinary.u {sv : SubspaceVars N} (hb : sv.IsBinary) : IsBinaryControl sv.u := hb.1

lemma IsBinary.h {sv : SubspaceVars N} (hb : sv.IsBinary) (i : Gene) (k : Bool) :
    Optimization.IsBinary (sv.h i k) := hb.2 i k

end SubspaceVars

section SeparationModel

variable {Gene : Type*} [DecidableEq Gene]

/-- Objective of the subspace separation IP (`eq:separation-IP-obj`), summing trap-space
indicators over controllable genes. -/
def subspaceObj {N : CNFBooleanNetwork Gene} (sv : SubspaceVars N) : ℝ :=
  ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool, sv.h j.1 k

lemma subspaceObj_def {N : CNFBooleanNetwork Gene} (sv : SubspaceVars N) :
    subspaceObj sv = ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool, sv.h j.1 k := rfl

@[simp, grind =]
lemma subspaceObj_apply {N : CNFBooleanNetwork Gene} (sv : SubspaceVars N) :
    subspaceObj sv = ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool, sv.h j.1 k := rfl

/-- For binary subspace variables satisfying `sv.u j k ≤ sv.h j.1 k`, `subspaceObj sv` equals the
number of nonzero literals `sv.u j k + (1 - sv.u j k) * sv.h j.1 k` in the trap space cut. -/
theorem subspaceObj_eq_cut_literals {N : CNFBooleanNetwork Gene} {sv : SubspaceVars N}
    (hbin : sv.IsBinary) (hle : ∀ j k, sv.u j k ≤ sv.h j.1 k) :
    subspaceObj sv =
      ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool, (sv.u j k + (1 - sv.u j k) * sv.h j.1 k) := by
  rw [subspaceObj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rcases (Optimization.isBinary_iff _).mp (hbin.u j k) with hu0 | hu1
  · simp [hu0]
  · have h1 : sv.h j.1 k = 1 := le_antisymm (hbin.h j.1 k).le_one (hu1 ▸ hle j k)
    rw [hu1, h1]
    norm_num

/-- Feasibility predicate for the subspace separation IP `S*(d)`
(`eq:separation-IP-exclusivity-1` through `eq:separation-IP-domain`) given candidate control `d`.
-/
def IsSubspaceFeasible (N : CNFBooleanNetwork Gene)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (sv : SubspaceVars N) : Prop :=
  IsExclusiveControl sv.u ∧
    (∀ i, sv.h i false + sv.h i true ≤ 1) ∧
    (∀ j k, sv.u j k ≤ sv.h j.1 k) ∧
    (∀ i ∉ N.ctrl, ∀ k : Bool, ∀ c ∈ (if k then N.posClauses i else N.negClauses i),
      sv.h i k ≤ (∑ i' ∈ c.pos, sv.h i' true) + (∑ i' ∈ c.neg, sv.h i' false)) ∧
    (∀ j : {j // j ∈ N.ctrl}, ∀ k : Bool,
      ∀ c ∈ (if k then N.posClauses j.1 else N.negClauses j.1),
      sv.h j.1 k - sv.u j k ≤ (∑ i' ∈ c.pos, sv.h i' true) + (∑ i' ∈ c.neg, sv.h i' false)) ∧
    sv.h N.phenGene false = 1 ∧
    (∀ j k, d j (!k) ≤ sv.u j k + (1 - sv.h j.1 k)) ∧
    (∀ j k, sv.u j k ≤ d j k) ∧
    sv.IsBinary

lemma isSubspaceFeasible_def (N : CNFBooleanNetwork Gene)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (sv : SubspaceVars N) :
    IsSubspaceFeasible N d sv =
      (IsExclusiveControl sv.u ∧
        (∀ i, sv.h i false + sv.h i true ≤ 1) ∧
        (∀ j k, sv.u j k ≤ sv.h j.1 k) ∧
        (∀ i ∉ N.ctrl, ∀ k : Bool, ∀ c ∈ (if k then N.posClauses i else N.negClauses i),
          sv.h i k ≤ (∑ i' ∈ c.pos, sv.h i' true) + (∑ i' ∈ c.neg, sv.h i' false)) ∧
        (∀ j : {j // j ∈ N.ctrl}, ∀ k : Bool,
          ∀ c ∈ (if k then N.posClauses j.1 else N.negClauses j.1),
          sv.h j.1 k - sv.u j k ≤ (∑ i' ∈ c.pos, sv.h i' true) + (∑ i' ∈ c.neg, sv.h i' false)) ∧
        sv.h N.phenGene false = 1 ∧
        (∀ j k, d j (!k) ≤ sv.u j k + (1 - sv.h j.1 k)) ∧
        (∀ j k, sv.u j k ≤ d j k) ∧
        sv.IsBinary) := rfl

@[simp, grind =]
lemma isSubspaceFeasible_iff {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N} :
    IsSubspaceFeasible N d sv ↔
      IsExclusiveControl sv.u ∧
        (∀ i, sv.h i false + sv.h i true ≤ 1) ∧
        (∀ j k, sv.u j k ≤ sv.h j.1 k) ∧
        (∀ i ∉ N.ctrl, ∀ k : Bool, ∀ c ∈ (if k then N.posClauses i else N.negClauses i),
          sv.h i k ≤ (∑ i' ∈ c.pos, sv.h i' true) + (∑ i' ∈ c.neg, sv.h i' false)) ∧
        (∀ j : {j // j ∈ N.ctrl}, ∀ k : Bool,
          ∀ c ∈ (if k then N.posClauses j.1 else N.negClauses j.1),
          sv.h j.1 k - sv.u j k ≤ (∑ i' ∈ c.pos, sv.h i' true) + (∑ i' ∈ c.neg, sv.h i' false)) ∧
        sv.h N.phenGene false = 1 ∧
        (∀ j k, d j (!k) ≤ sv.u j k + (1 - sv.h j.1 k)) ∧
        (∀ j k, sv.u j k ≤ d j k) ∧
        sv.IsBinary := Iff.rfl

lemma IsSubspaceFeasible.exclusive_u {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (h : IsSubspaceFeasible N d sv) : IsExclusiveControl sv.u := h.1

lemma IsSubspaceFeasible.exclusive_h {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (h : IsSubspaceFeasible N d sv) (i : Gene) : sv.h i false + sv.h i true ≤ 1 := h.2.1 i

lemma IsSubspaceFeasible.u_le_h {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (h : IsSubspaceFeasible N d sv) (j : {j : Gene // j ∈ N.ctrl}) (k : Bool) :
    sv.u j k ≤ sv.h j.1 k := h.2.2.1 j k

lemma IsSubspaceFeasible.phenGene_eq_one {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (h : IsSubspaceFeasible N d sv) : sv.h N.phenGene false = 1 := h.2.2.2.2.2.1

lemma IsSubspaceFeasible.candidate_opp_le {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (h : IsSubspaceFeasible N d sv) (j : {j : Gene // j ∈ N.ctrl}) (k : Bool) :
    d j (!k) ≤ sv.u j k + (1 - sv.h j.1 k) := h.2.2.2.2.2.2.1 j k

lemma IsSubspaceFeasible.u_le_candidate {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (h : IsSubspaceFeasible N d sv) (j : {j : Gene // j ∈ N.ctrl}) (k : Bool) :
    sv.u j k ≤ d j k := h.2.2.2.2.2.2.2.1 j k

lemma IsSubspaceFeasible.isBinary {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (h : IsSubspaceFeasible N d sv) : sv.IsBinary := h.2.2.2.2.2.2.2.2

lemma IsSubspaceFeasible.isControl_u {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (h : IsSubspaceFeasible N d sv) : IsControl sv.u := ⟨h.isBinary.u, h.exclusive_u⟩

lemma IsSubspaceFeasible.isSubspaceVec_h {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (h : IsSubspaceFeasible N d sv) : IsSubspaceVec sv.h := ⟨h.isBinary.h, h.exclusive_h⟩

private lemma clause_eval_of_one_le_sum {Gene : Type*} {h : Gene → Bool → ℝ}
    (hbin : ∀ i k, Optimization.IsBinary (h i k)) {c : CNFClause Gene}
    (hsum : 1 ≤ (∑ i' ∈ c.pos, h i' true) + ∑ i' ∈ c.neg, h i' false)
    {x : Gene → Bool} (hx : InSubspace h x) : c.eval x = true := by
  by_cases hpos : ∃ i' ∈ c.pos, h i' true ≠ 0
  · obtain ⟨i', hi', hne⟩ := hpos
    have h1 : h i' true = 1 := (hbin i' true).eq_one_of_ne_zero hne
    exact CNFClause.eval_eq_true_iff.mpr (Or.inl ⟨i', hi', hx i' true h1⟩)
  · push Not at hpos
    have hsum_pos : ∑ i' ∈ c.pos, h i' true = 0 := Finset.sum_eq_zero fun i' hi' ↦ hpos i' hi'
    by_cases hneg : ∃ i' ∈ c.neg, h i' false ≠ 0
    · obtain ⟨i', hi', hne⟩ := hneg
      have h1 : h i' false = 1 := (hbin i' false).eq_one_of_ne_zero hne
      exact CNFClause.eval_eq_true_iff.mpr (Or.inr ⟨i', hi', hx i' false h1⟩)
    · push Not at hneg
      have hsum_neg : ∑ i' ∈ c.neg, h i' false = 0 := Finset.sum_eq_zero fun i' hi' ↦ hneg i' hi'
      exfalso
      linarith

private lemma evalCNF_eq_of_one_le_sum
    {N : CNFBooleanNetwork Gene} {h : Gene → Bool → ℝ}
    (hbin : ∀ i k, Optimization.IsBinary (h i k)) {i : Gene} {k : Bool}
    (hclauses : ∀ c ∈ (if k then N.posClauses i else N.negClauses i),
      1 ≤ (∑ i' ∈ c.pos, h i' true) + ∑ i' ∈ c.neg, h i' false)
    {x : Gene → Bool} (hx : InSubspace h x) :
    evalCNF (N.posClauses i) x = k := by
  cases k
  · simp only [Bool.false_eq_true, ↓reduceIte] at hclauses
    have hneg_true : evalCNF (N.negClauses i) x = true :=
      evalCNF_eq_true_iff.mpr fun c hc ↦ clause_eval_of_one_le_sum hbin (hclauses c hc) hx
    rw [N.negClauses_spec i x] at hneg_true
    simpa using hneg_true
  · simp only [↓reduceIte] at hclauses
    exact evalCNF_eq_true_iff.mpr fun c hc ↦ clause_eval_of_one_le_sum hbin (hclauses c hc) hx

/-- Soundness of the subspace separation IP `S*(d)`: any feasible solution `sv` yields a valid
control `sv.u` and a fully forbidden trap space `sv.h` under `sv.u`. -/
theorem isSubspaceFeasible_sound {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (hfeas : IsSubspaceFeasible N d sv) :
    IsControl sv.u ∧ IsTrapSpace (N.toBooleanNetwork.controlledUpdate sv.u) sv.h ∧
      (∀ x, InSubspace sv.h x → x N.phenGene = false) := by
  have hu : IsControl sv.u := hfeas.isControl_u
  have hh : IsSubspaceVec sv.h := hfeas.isSubspaceVec_h
  have hforb : ∀ x, InSubspace sv.h x → x N.phenGene = false :=
    forall_phenGene_eq_false_of_h_eq_one hfeas.phenGene_eq_one
  refine ⟨hu, ⟨hh, fun x hx i k hik ↦ ?_⟩, hforb⟩
  by_cases hi : i ∈ N.ctrl
  · let j : {j : Gene // j ∈ N.ctrl} := ⟨i, hi⟩
    rcases (Optimization.isBinary_iff _).mp (hu.binary j k) with huk0 | huk1
    · rcases (Optimization.isBinary_iff _).mp (hu.binary j (!k)) with huopp0 | huopp1
      · have huf : sv.u j false = 0 := by cases k <;> simpa using ‹_›
        have hut : sv.u j true = 0 := by cases k <;> simpa using ‹_›
        rw [controlledUpdate_of_eq_zero_ctrl hi huf hut]
        refine evalCNF_eq_of_one_le_sum hfeas.isBinary.h (fun c hc ↦ ?_) hx
        have hcon := hfeas.2.2.2.2.1 j k c hc
        rw [hik, huk0, sub_zero] at hcon
        exact hcon
      · exfalso
        have hle_opp : sv.u j (!k) ≤ sv.h i (!k) := hfeas.u_le_h j (!k)
        have hex_h : sv.h i false + sv.h i true ≤ 1 := hfeas.exclusive_h i
        cases k <;> simp only [Bool.not_false, Bool.not_true] at huopp1 hle_opp <;> linarith
    · exact controlledUpdate_of_eq_one_ctrl hu hi huk1
  · rw [controlledUpdate_of_not_mem_ctrl hi]
    refine evalCNF_eq_of_one_le_sum hfeas.isBinary.h (fun c hc ↦ ?_) hx
    have hcon := hfeas.2.2.2.1 i hi k c hc
    rwa [hik] at hcon

end SeparationModel

end SubspaceSeparationIP

/-! ### Main Separation Cut Theorems -/

section SeparationCut

/-- Validity of the trap space cut produced by `S*(dHat)` (`thm:separation-1`): if `Tmax > 0`
is sufficiently large and `sv` is feasible for `S*(dHat)`, then every ULP-feasible control `d`
satisfies `1 ≤ trapSpaceCutLHS N sv.u sv.h d`. -/
theorem separation_cut_valid_ulp {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (hLarge : IsSufficientlyLargeTmax N.toBooleanNetwork Tmax)
    {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (hsub : IsSubspaceFeasible N dHat sv)
    {targetSize : ℕ} {prevControls : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {p : ℝ}
    (hulp : IsULPFeasible N Tmax targetSize prevControls d p) :
    1 ≤ trapSpaceCutLHS N sv.u sv.h d := by
  obtain ⟨hu, htrap, hforb⟩ := isSubspaceFeasible_sound hsub
  exact trapSpaceCut_valid_ulp hTmax hLarge hu htrap hforb hulp

/-- Exclusion of the candidate control `dHat` (`thm:separation-1`): for any binary control `dHat`
and feasible solution `sv` of `S*(dHat)`, evaluating the trap space cut at `dHat` yields `0`. -/
theorem separation_cut_excludes_candidate {Gene : Type*} [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    {sv : SubspaceVars N} (hdHat : IsBinaryControl dHat)
    (hsub : IsSubspaceFeasible N dHat sv) :
    trapSpaceCutLHS N sv.u sv.h dHat = 0 := by
  rw [trapSpaceCutLHS_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  have ht1 : sv.u j k * (1 - dHat j k) = 0 := by
    rcases (Optimization.isBinary_iff _).mp (hdHat j k) with hd0 | hd1
    · have hu0 : sv.u j k = 0 :=
        le_antisymm (hd0 ▸ hsub.u_le_candidate j k) (hsub.isBinary.u j k).nonneg
      rw [hu0, zero_mul]
    · rw [hd1, sub_self, mul_zero]
  have ht2 : (1 - sv.u j k) * sv.h j.1 k * dHat j (!k) = 0 := by
    rcases (Optimization.isBinary_iff _).mp (hdHat j (!k)) with hd0 | hd1
    · rw [hd0, mul_zero]
    · have hcon := hsub.candidate_opp_le j k
      rw [hd1] at hcon
      rcases (Optimization.isBinary_iff _).mp (hsub.isBinary.u j k) with hu0 | hu1
      · have hh0 : sv.h j.1 k = 0 := by
          rcases (Optimization.isBinary_iff _).mp (hsub.isBinary.h j.1 k) with hh0 | hh1
          · exact hh0
          · rw [hu0, hh1] at hcon; norm_num at hcon
        rw [hh0, mul_zero, zero_mul]
      · rw [hu1, sub_self, zero_mul, zero_mul]
  linarith

/-- The candidate control `dHat` violates the trap space cut `1 ≤ trapSpaceCutLHS N sv.u sv.h dHat`
derived from any feasible solution `sv` of `S*(dHat)`. -/
theorem not_one_le_trapSpaceCutLHS_of_isSubspaceFeasible {Gene : Type*} [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    {sv : SubspaceVars N} (hdHat : IsBinaryControl dHat)
    (hsub : IsSubspaceFeasible N dHat sv) :
    ¬ (1 ≤ trapSpaceCutLHS N sv.u sv.h dHat) := by
  rw [separation_cut_excludes_candidate hdHat hsub]
  norm_num

/-- Any binary candidate control `dHat` for which `S*(dHat)` is feasible is excluded from the
ULP feasible region when `Tmax > 0` is sufficiently large. -/
theorem not_isULPFeasible_of_isSubspaceFeasible {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (hLarge : IsSufficientlyLargeTmax N.toBooleanNetwork Tmax)
    {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (hdHat : IsBinaryControl dHat) (hsub : IsSubspaceFeasible N dHat sv)
    (targetSize : ℕ) (prevControls : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)) (p : ℝ) :
    ¬ IsULPFeasible N Tmax targetSize prevControls dHat p := fun hulp ↦
  not_one_le_trapSpaceCutLHS_of_isSubspaceFeasible hdHat hsub
    (separation_cut_valid_ulp hTmax hLarge hsub hulp)

end SeparationCut

/-! ### Non-Vacuity Witness -/

section Examples

/-- Explicit feasible solution of `S*(zeroControl)` for `toyTwoGeneCNF`, corresponding to the
forbidden fixed point `(false, false)` under `zeroControl`. -/
def toyZeroTrapSubspaceVars : SubspaceVars toyTwoGeneCNF where
  u := zeroControl
  h _ k := if k then 0 else 1

/-- Horizon `Tmax = 2` is sufficiently large for `toyTwoGeneCNF.toBooleanNetwork` because every
controlled update admits only period-1 periodic points. -/
theorem isSufficientlyLargeTmax_toyTwoGeneCNF_two :
    IsSufficientlyLargeTmax toyTwoGeneCNF.toBooleanNetwork 2 := by
  intro d hd x hx hlt
  exfalso
  have hctrl : toyTwoGeneCNF.ctrl = {0} := rfl
  have hpos0 : toyTwoGeneCNF.posClauses 0 = {⟨{0}, ∅⟩} := rfl
  have hpos1 : toyTwoGeneCNF.posClauses 1 = {⟨{0}, ∅⟩} := rfl
  have hnot1 : (1 : Fin 2) ∉ toyTwoGeneCNF.toBooleanNetwork.ctrl := by
    rw [CNFBooleanNetwork.toBooleanNetwork_ctrl, hctrl]; decide
  have h0_mem : (0 : Fin 2) ∈ toyTwoGeneCNF.toBooleanNetwork.ctrl := by
    rw [CNFBooleanNetwork.toBooleanNetwork_ctrl, hctrl]; decide
  let g := toyTwoGeneCNF.toBooleanNetwork.controlledUpdate d
  have hg1 : ∀ z : Fin 2 → Bool, g z 1 = z 0 := fun z ↦ by
    dsimp only [g]
    rw [BooleanNetwork.controlledUpdate_of_not_mem hnot1,
      CNFBooleanNetwork.toBooleanNetwork_update, hpos1]
    cases hz0 : z 0 <;> simp [evalCNF_singleton, CNFClause.eval_apply, hz0]
  have hg0_const : ∀ z : Fin 2 → Bool, g (g z) 0 = g z 0 := fun z ↦ by
    dsimp only [g]
    rcases (Optimization.isBinary_iff _).mp (hd.1.binary ⟨0, h0_mem⟩ false) with hd0 | hd0
    · rcases (Optimization.isBinary_iff _).mp (hd.1.binary ⟨0, h0_mem⟩ true) with hd1 | hd1
      · have hstep : ∀ w : Fin 2 → Bool, g w 0 = w 0 := fun w ↦ by
          dsimp only [g]
          rw [BooleanNetwork.controlledUpdate_of_eq_zero h0_mem hd0 hd1,
            CNFBooleanNetwork.toBooleanNetwork_update, hpos0]
          cases hw0 : w 0 <;> simp [evalCNF_singleton, CNFClause.eval_apply, hw0]
        exact hstep (g z)
      · rw [BooleanNetwork.controlledUpdate_of_eq_one hd.1 h0_mem hd1,
          BooleanNetwork.controlledUpdate_of_eq_one hd.1 h0_mem hd1]
    · rw [BooleanNetwork.controlledUpdate_of_eq_one hd.1 h0_mem hd0,
        BooleanNetwork.controlledUpdate_of_eq_one hd.1 h0_mem hd0]
  have hstab : ∀ z : Fin 2 → Bool, g (g (g z)) = g (g z) := fun z ↦ by
    ext i
    fin_cases i
    · exact hg0_const (g z)
    · change g (g (g z)) 1 = g (g z) 1
      rw [hg1 (g (g z)), hg1 (g z)]
      exact hg0_const z
  have hstab_add : ∀ k : ℕ, ∀ z : Fin 2 → Bool, (g^[k + 2 + 1]) z = (g^[k + 2]) z := by
    intro k z
    induction k with
    | zero => simpa using hstab z
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega]
      calc (g^[((k + 2) + 1) + 1]) z = g ((g^[(k + 2) + 1]) z) :=
            Function.iterate_succ_apply' g _ z
        _ = g ((g^[k + 2]) z) := by rw [ih]
        _ = (g^[(k + 2) + 1]) z := (Function.iterate_succ_apply' g _ z).symm
  obtain ⟨n, hn, hper⟩ := hx
  have h3n : (g^[3 * n]) x = x := by rw [mul_comm]; exact (hper.mul_const 3).eq
  have hfix : g x = x := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ 3 * n)
    have hk_eq : 3 * n = k + 2 := hk
    calc g x = g ((g^[3 * n]) x) := by rw [h3n]
      _ = (g^[3 * n + 1]) x := (Function.iterate_succ_apply' g (3 * n) x).symm
      _ = (g^[k + 2 + 1]) x := by rw [hk_eq]
      _ = (g^[k + 2]) x := hstab_add k x
      _ = (g^[3 * n]) x := by rw [← hk_eq]
      _ = x := h3n
  have hmin1 : Function.minimalPeriod (toyTwoGeneCNF.toBooleanNetwork.controlledUpdate d) x = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  omega

/-- Concrete non-vacuity witness for `S*(d)`, `separation_cut_valid_ulp`, and
`separation_cut_excludes_candidate` on `toyTwoGeneCNF`: `toyZeroTrapSubspaceVars` is feasible for
`S*(zeroControl)`, excludes `zeroControl` (`LHS = 0`), and is satisfied (`LHS ≥ 1`) by the
ULP-feasible control `toyFixZeroTrueCtrl` at `Tmax = 2`. -/
theorem toyTwoGeneCNF_subspace_separation_witness :
    IsSubspaceFeasible toyTwoGeneCNF zeroControl toyZeroTrapSubspaceVars ∧
      subspaceObj toyZeroTrapSubspaceVars = 1 ∧
      trapSpaceCutLHS toyTwoGeneCNF toyZeroTrapSubspaceVars.u toyZeroTrapSubspaceVars.h
        zeroControl = 0 ∧
      1 ≤ trapSpaceCutLHS toyTwoGeneCNF toyZeroTrapSubspaceVars.u toyZeroTrapSubspaceVars.h
        toyFixZeroTrueCtrl := by
  have hctrl : toyTwoGeneCNF.ctrl = {0} := rfl
  have hphen : toyTwoGeneCNF.phenGene = 1 := rfl
  have hpos0 : toyTwoGeneCNF.posClauses 0 = {⟨{0}, ∅⟩} := rfl
  have hpos1 : toyTwoGeneCNF.posClauses 1 = {⟨{0}, ∅⟩} := rfl
  have hneg0 : toyTwoGeneCNF.negClauses 0 = {⟨∅, {0}⟩} := rfl
  have hneg1 : toyTwoGeneCNF.negClauses 1 = {⟨∅, {0}⟩} := rfl
  have hu : toyZeroTrapSubspaceVars.u = zeroControl := rfl
  have hh : toyZeroTrapSubspaceVars.h = fun _ k ↦ if k then 0 else 1 := rfl
  have hfeas : IsSubspaceFeasible toyTwoGeneCNF zeroControl toyZeroTrapSubspaceVars := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; rw [hu]; norm_num [zeroControl_apply]
    · intro i; rw [hh]; norm_num
    · intro j k; rw [hu, hh]; cases k <;> norm_num [zeroControl_apply]
    · intro i hi k c hc
      fin_cases i
      · exfalso; rw [hctrl] at hi; exact hi (Finset.mem_singleton_self 0)
      · change c ∈ (if k then toyTwoGeneCNF.posClauses 1 else toyTwoGeneCNF.negClauses 1) at hc
        cases k
        · simp only [Bool.false_eq_true, ↓reduceIte, hneg1, Finset.mem_singleton] at hc
          subst hc; rw [hh]; norm_num
        · simp only [↓reduceIte, hpos1, Finset.mem_singleton] at hc
          subst hc; rw [hh]; norm_num
    · intro j k c hc
      have hj0 : j.1 = 0 := Finset.mem_singleton.mp (by rw [← hctrl]; exact j.2)
      cases k
      · simp only [Bool.false_eq_true, ↓reduceIte, hj0, hneg0, Finset.mem_singleton] at hc
        subst hc; rw [hu, hh]; norm_num [zeroControl_apply]
      · simp only [↓reduceIte, hj0, hpos0, Finset.mem_singleton] at hc
        subst hc; rw [hu, hh]; norm_num [zeroControl_apply]
    · rw [hphen, hh]; rfl
    · intro j k; rw [hu, hh]; cases k <;> norm_num [zeroControl_apply]
    · intro j k; rw [hu]
    · refine ⟨fun j k ↦ ?_, fun i k ↦ ?_⟩
      · rw [hu, zeroControl_apply]; exact Optimization.isBinary_zero
      · rw [hh]; cases k <;> simp
  have hobj : subspaceObj toyZeroTrapSubspaceVars = 1 := by
    have h0_mem : (0 : Fin 2) ∈ toyTwoGeneCNF.ctrl := by rw [hctrl]; decide
    have hsum : (∑ j : {j : Fin 2 // j ∈ toyTwoGeneCNF.ctrl},
          ∑ k : Bool, toyZeroTrapSubspaceVars.h j.1 k) =
        ∑ k : Bool, toyZeroTrapSubspaceVars.h (⟨0, h0_mem⟩ :
          {j : Fin 2 // j ∈ toyTwoGeneCNF.ctrl}).1 k :=
      Finset.sum_eq_single ⟨0, h0_mem⟩
        (fun j _ hj ↦ absurd (Subtype.ext (Finset.mem_singleton.mp (by rw [← hctrl]; exact j.2)))
          hj)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [subspaceObj_apply, hsum, hh]
    norm_num
  have hcut0 : trapSpaceCutLHS toyTwoGeneCNF toyZeroTrapSubspaceVars.u toyZeroTrapSubspaceVars.h
      zeroControl = 0 :=
    separation_cut_excludes_candidate isControl_zeroControl.1 hfeas
  have hcut1 : 1 ≤ trapSpaceCutLHS toyTwoGeneCNF toyZeroTrapSubspaceVars.u toyZeroTrapSubspaceVars.h
      toyFixZeroTrueCtrl :=
    separation_cut_valid_ulp (by decide : 0 < 2) isSufficientlyLargeTmax_toyTwoGeneCNF_two hfeas
      toyTwoGeneCNF_ulp_and_subproblem_witness.1
  exact ⟨hfeas, hobj, hcut0, hcut1⟩

end Examples

end Papers.arxiv_2604_01018
