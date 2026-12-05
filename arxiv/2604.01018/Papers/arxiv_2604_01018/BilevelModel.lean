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

public import Papers.arxiv_2604_01018.SubproblemExtension

import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Upper-Level Problem Characterization and Bilevel Witnesses (`arXiv:2604.01018`)

Formalizes the upper-level problem (`ULP`) characterization in terms of minimal controls for
`SACP(Tmax)`, together with concrete non-vacuity witnesses on the augmented Figure 1 network and
the two-gene network `toyTwoGeneCNF`, from Section 2.2 of Kyungduk Moon,
Kangbok Lee, and Loïc Paulevé, *A Bilevel Integer Programming Approach for the Synchronous Attractor
Control Problem* (`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **ULP feasibility and minimal control characterization**: `isULPFeasible_iff_isMinimalControl`.
- **Non-vacuity witnesses**: `toyTwoGeneCNF`, `toyFixZeroTrueCtrl`,
  `figOne_augment_exists_isLLPOptimal_zero`, `toyTwoGeneCNF_ulp_and_subproblem_witness`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 2.2 (`\label{sec:model}`, lines 900–1031), upper-level problem
  (`\label{eq:ulp-objective}` through `\label{eq:ulp-llp-opt}`):
  `isULPFeasible_iff_isMinimalControl`.
- Companion decision variables, LLP MILP encodings, cycle equivalence, and decomposed subproblem
  extensions live in `LLPModel`, `LLPCycleEquivalence`, and `SubproblemExtension`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Upper-Level Problem Characterization -/

section ULPCharacterization

variable {Gene : Type*} [DecidableEq Gene]

private lemma controlSize_lt_of_isSubcontrol_of_ne {Ctrl : Type*} [Fintype Ctrl]
    {d₁ d₂ : Ctrl → Bool → ℝ} (hsub : IsSubcontrol d₁ d₂) (hne : d₁ ≠ d₂) :
    controlSize d₁ < controlSize d₂ := by
  have hex : ∃ j₀ k₀, d₁ j₀ k₀ ≠ d₂ j₀ k₀ := by
    by_contra hall; push Not at hall; exact hne (funext fun j ↦ funext fun k ↦ hall j k)
  obtain ⟨j₀, k₀, hjk⟩ := hex
  have hlt_coord : d₁ j₀ k₀ < d₂ j₀ k₀ := lt_of_le_of_ne (hsub j₀ k₀) hjk
  have hlt_j₀ : d₁ j₀ false + d₁ j₀ true < d₂ j₀ false + d₂ j₀ true := by
    cases k₀ <;> linarith [hsub j₀ false, hsub j₀ true]
  exact Finset.sum_lt_sum (fun j _ ↦ add_le_add (hsub j false) (hsub j true))
    ⟨j₀, Finset.mem_univ j₀, hlt_j₀⟩

lemma controlSize_toBooleanNetwork_eq (N : CNFBooleanNetwork Gene)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    @controlSize {j : Gene // j ∈ N.toBooleanNetwork.ctrl}
        inferInstance d = controlSize d := by
  simp only [controlSize_apply]
  exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl

private lemma exists_isMinimalControl_isSubcontrol {N : BooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hd : IsFeasibleControl N Tmax d) :
    ∃ dMin, IsMinimalControl N Tmax dMin ∧ IsSubcontrol dMin d := by
  let S : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ) :=
    {d' | IsFeasibleControl N Tmax d' ∧ IsSubcontrol d' d}
  have hS_fin : S.Finite := finite_isControl.subset fun _ hd' ↦ hd'.1.1
  let F := hS_fin.toFinset
  have hF_ne : F.Nonempty := ⟨d, hS_fin.mem_toFinset.mpr ⟨hd, isSubcontrol_refl d⟩⟩
  obtain ⟨dMin, hdMin_F, hmin⟩ := Finset.exists_min_image F controlSize hF_ne
  have hdMin_S : dMin ∈ S := hS_fin.mem_toFinset.mp hdMin_F
  refine ⟨dMin, ⟨hdMin_S.1, fun d' hd' hsub' ↦ ?_⟩, hdMin_S.2⟩
  by_contra hne
  have hd'_F : d' ∈ F := hS_fin.mem_toFinset.mpr ⟨hd', isSubcontrol_trans hsub' hdMin_S.2⟩
  linarith [controlSize_lt_of_isSubcontrol_of_ne hsub' hne, hmin d' hd'_F]

/-- When `0 < Tmax` and `prevControls` contains all minimal controls of size strictly less than
`targetSize`, `(d, p)` is ULP-feasible for some `p` if and only if `d` is a minimal control of size
`targetSize` for `SACP(Tmax)` inducing at least one periodic point of minimal period at most `Tmax`.
-/
theorem isULPFeasible_iff_isMinimalControl [Fintype Gene] {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (hTmax : 0 < Tmax) (targetSize : ℕ)
    {prevControls : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)}
    (hprev : prevControls =
      {d' | IsMinimalControl N.toBooleanNetwork Tmax d' ∧ controlSize d' < (targetSize : ℝ)})
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    (∃ p, IsULPFeasible N Tmax targetSize prevControls d p) ↔
      IsMinimalControl N.toBooleanNetwork Tmax d ∧ controlSize d = (targetSize : ℝ) ∧
        ∃ x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d),
          Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x ≤ Tmax := by
  constructor
  · rintro ⟨p, hd, _, hsize, hcut, rfl, hopt⟩
    obtain ⟨hfc, hex⟩ := (exists_isLLPOptimal_one_iff hTmax hd).mp hopt
    refine ⟨⟨hfc, fun d' hd' hsub' ↦ ?_⟩, hsize, hex⟩
    by_contra hne
    obtain ⟨dMin, hmin, hsub_min⟩ := exists_isMinimalControl_isSubcontrol hd'
    have hsub_d : IsSubcontrol dMin d := isSubcontrol_trans hsub_min hsub'
    have hne_d : dMin ≠ d := fun heq ↦ hne (isSubcontrol_antisymm hsub' (heq ▸ hsub_min))
    have hlt_size : @controlSize {j : Gene // j ∈ N.toBooleanNetwork.ctrl} inferInstance dMin <
        (targetSize : ℝ) := by
      have hlt_ctrl := controlSize_lt_of_isSubcontrol_of_ne hsub_d hne_d
      rw [controlSize_toBooleanNetwork_eq N d] at hlt_ctrl; linarith
    exact (one_le_minimalityCut_iff_not_isSubcontrol hmin.1.1.1 hd.1).mp
      (hcut dMin (hprev ▸ ⟨hmin, hlt_size⟩)) hsub_d
  · rintro ⟨hmin, hsize, hex⟩
    obtain ⟨sol, hopt, hp1⟩ := (exists_isLLPOptimal_one_iff hTmax hmin.1.1).mpr ⟨hmin.1, hex⟩
    refine ⟨1, hmin.1.1, Optimization.isBinary_one, hsize, fun dHat hdHat ↦ ?_, rfl, sol, hopt, hp1⟩
    rw [hprev] at hdHat
    have hnot_sub : ¬ IsSubcontrol dHat d := fun hsub ↦ by
      have heq := hmin.2 dHat hdHat.1.1 hsub
      have hlt : @controlSize {j : Gene // j ∈ N.toBooleanNetwork.ctrl} inferInstance dHat <
          (targetSize : ℝ) := hdHat.2
      rw [heq, controlSize_toBooleanNetwork_eq N d, hsize] at hlt; exact lt_irrefl _ hlt
    exact (one_le_minimalityCut_iff_not_isSubcontrol hdHat.1.1.1.1 hmin.1.1.1).mpr hnot_sub

end ULPCharacterization

/-! ### Non-Vacuity and Concrete Witnesses -/

section Examples

/-- Two-gene CNF Boolean network where gene `0` is controllable (`f_0(x) = x_0`) and gene `1`
is the phenotype gene (`f_1(x) = x_0`). -/
def toyTwoGeneCNF : CNFBooleanNetwork (Fin 2) where
  ctrl := {0}
  phenGene := 1
  phenGene_not_mem_ctrl := by decide
  posClauses | 0 => {⟨{0}, ∅⟩} | 1 => {⟨{0}, ∅⟩}
  negClauses | 0 => {⟨∅, {0}⟩} | 1 => {⟨∅, {0}⟩}
  negClauses_spec i x := by
    fin_cases i <;> cases hx0 : x 0 <;> simp [evalCNF_singleton, CNFClause.eval_apply, hx0]

/-- Control fixing gene `0` of `toyTwoGeneCNF` to `true`. -/
def toyFixZeroTrueCtrl : {j : Fin 2 // j ∈ toyTwoGeneCNF.ctrl} → Bool → ℝ :=
  fun _ k ↦ if k then 1 else 0

private lemma isControl_toyFixZeroTrueCtrl : IsControl toyFixZeroTrueCtrl :=
  ⟨fun ⟨_, _⟩ k ↦ by cases k <;> simp [toyFixZeroTrueCtrl],
    fun ⟨_, _⟩ ↦ by simp [toyFixZeroTrueCtrl]⟩

/-- Under `zeroControl`, the CNF augmentation of `figOneBooleanNetwork` admits an optimal LLP
solution at `Tmax = 1` with `p = 0`, witnessing a forbidden fixed point. -/
theorem figOne_augment_exists_isLLPOptimal_zero :
    ∃ sol,
      IsLLPOptimal (augmentWithPhenGene figOneBooleanNetwork) 1 zeroControl sol ∧ sol.p = 0 := by
  apply (exists_isLLPOptimal_zero_iff Nat.one_pos isControl_zeroControl).mpr
  by_contra hnone
  push Not at hnone
  have hfc : IsFeasibleControl (augmentWithPhenGene figOneBooleanNetwork).toBooleanNetwork 1
      zeroControl :=
    ⟨isControl_zeroControl, fun x hx hle ↦ Bool.eq_true_of_not_eq_false (hnone x hx hle)⟩
  rw [← augmentControlEquiv_zeroControl figOneBooleanNetwork,
    isFeasibleControl_augmentWithPhenGene_iff] at hfc
  exact not_isFeasibleControl_figOne_zeroControl hfc

/-- In `toyTwoGeneCNF`, `toyFixZeroTrueCtrl` (fixing gene `0` to `true`) is ULP-feasible for
`targetSize = 1` and `prevControls = ∅` at `Tmax = 2`, and the optimal subproblem value at
`T = 0` matches across horizons `1` and `2`. -/
theorem toyTwoGeneCNF_ulp_and_subproblem_witness :
    IsULPFeasible toyTwoGeneCNF 2 1 ∅ toyFixZeroTrueCtrl 1 ∧
      ∃ sol₀ : LLPVars toyTwoGeneCNF 1,
        IsSubproblemOptimal toyTwoGeneCNF 1 toyFixZeroTrueCtrl (Fin.last 0) sol₀ ∧
          IsSubproblemOptimal toyTwoGeneCNF 2 toyFixZeroTrueCtrl 0 (extendLLPVars 0 sol₀) ∧
          sol₀.p = 1 := by
  let g := toyTwoGeneCNF.toBooleanNetwork.controlledUpdate toyFixZeroTrueCtrl
  have hctrl := isControl_toyFixZeroTrueCtrl
  have h0_mem : (0 : Fin 2) ∈ toyTwoGeneCNF.ctrl := by decide
  have h1_not : (1 : Fin 2) ∉ toyTwoGeneCNF.ctrl := by decide
  have hg0 : ∀ x : Fin 2 → Bool, g x 0 = true := fun x ↦
    controlledUpdate_of_eq_one_ctrl hctrl h0_mem (by simp [toyFixZeroTrueCtrl])
  have hg1 : ∀ x : Fin 2 → Bool, g x 1 = x 0 := fun x ↦ by
    dsimp only [g]; rw [controlledUpdate_of_not_mem_ctrl h1_not]
    cases hx0 : x 0 <;> simp [toyTwoGeneCNF, evalCNF_singleton, CNFClause.eval_apply, hx0]
  have hg2 : ∀ x : Fin 2 → Bool, g (g x) = fun _ ↦ true := fun x ↦ by
    ext i; fin_cases i
    · exact hg0 (g x)
    · change g (g x) 1 = true; rw [hg1 (g x), hg0 x]
  let xTrue : Fin 2 → Bool := fun _ ↦ true
  have hfix : Function.IsFixedPt g xTrue := by
    ext i; fin_cases i
    · exact hg0 xTrue
    · change g xTrue 1 = xTrue 1; rw [hg1 xTrue]
  have hxTrue_per : xTrue ∈ Function.periodicPts g := ⟨1, Nat.one_pos, hfix.isPeriodicPt 1⟩
  have hxTrue_min : Function.minimalPeriod g xTrue = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  have hfeas : IsFeasibleControl toyTwoGeneCNF.toBooleanNetwork 2 toyFixZeroTrueCtrl := by
    refine ⟨hctrl, fun y ⟨n, hn, hper⟩ _ ↦ ?_⟩
    have h2n : (g^[2 * n]) y = y := by rw [mul_comm]; exact (hper.mul_const 2).eq
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ 2 * n)
    have hy_true : y = xTrue := by
      rw [← h2n, hm, add_comm, Function.iterate_add_apply, Function.iterate_succ_apply',
        Function.iterate_one, hg2]
    rw [hy_true, CNFBooleanNetwork.toBooleanNetwork_phenotype]
    simp [toyTwoGeneCNF, evalCNF_singleton, CNFClause.eval_apply, xTrue]
  have hnot_zero : ¬ IsFeasibleControl toyTwoGeneCNF.toBooleanNetwork 2 zeroControl := by
    intro ⟨_, hper0⟩
    let xFalse : Fin 2 → Bool := fun _ ↦ false
    have hfix0 : Function.IsFixedPt (toyTwoGeneCNF.toBooleanNetwork.controlledUpdate zeroControl)
        xFalse := by
      rw [BooleanNetwork.controlledUpdate_zeroControl]
      ext i; fin_cases i <;>
        simp [toyTwoGeneCNF, CNFBooleanNetwork.toBooleanNetwork_update, evalCNF_singleton,
          CNFClause.eval_apply, xFalse]
    have hph := hper0 xFalse ⟨1, Nat.one_pos, hfix0.isPeriodicPt 1⟩
      ((Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix0).trans_le (by decide))
    rw [CNFBooleanNetwork.toBooleanNetwork_phenotype] at hph
    simp [toyTwoGeneCNF, evalCNF_singleton, CNFClause.eval_apply, xFalse] at hph
  have hmin : IsMinimalControl toyTwoGeneCNF.toBooleanNetwork 2 toyFixZeroTrueCtrl := by
    refine ⟨hfeas, fun d' hd' hsub ↦ ?_⟩
    have hfalse0 : ∀ hj : (0 : Fin 2) ∈ toyTwoGeneCNF.toBooleanNetwork.ctrl,
        d' ⟨0, hj⟩ false = 0 := fun hj ↦ le_antisymm
      (by simpa [toyFixZeroTrueCtrl] using hsub ⟨0, hj⟩ false) (hd'.1.binary ⟨0, hj⟩ false).nonneg
    have hmem0 : ∀ j : Fin 2, j ∈ toyTwoGeneCNF.toBooleanNetwork.ctrl → j = 0 := fun j hj ↦ by
      rw [CNFBooleanNetwork.toBooleanNetwork_ctrl] at hj; exact Finset.mem_singleton.mp hj
    by_cases h1 : d' ⟨0, h0_mem⟩ true = 1
    · ext ⟨j, hj⟩ k; obtain rfl := hmem0 j hj
      cases k <;> simp [hfalse0, h1, toyFixZeroTrueCtrl]
    · exfalso
      have hd0 : d' = zeroControl := by
        ext ⟨j, hj⟩ k; obtain rfl := hmem0 j hj
        cases k
        · exact hfalse0 hj
        · exact (hd'.1.binary ⟨0, hj⟩ true).eq_zero_of_ne_one h1
      exact hnot_zero (by convert hd' using 2; exact hd0.symm)
  have hsize : controlSize toyFixZeroTrueCtrl = (1 : ℕ) := by
    have hsum : (∑ j : {j : Fin 2 // j ∈ toyTwoGeneCNF.ctrl},
          (toyFixZeroTrueCtrl j false + toyFixZeroTrueCtrl j true)) =
        toyFixZeroTrueCtrl ⟨0, h0_mem⟩ false + toyFixZeroTrueCtrl ⟨0, h0_mem⟩ true :=
      Finset.sum_eq_single ⟨0, h0_mem⟩
        (fun j _ hj ↦ absurd (Subtype.ext (Finset.mem_singleton.mp j.2)) hj)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [controlSize_apply, hsum]; norm_num [toyFixZeroTrueCtrl]
  have hulp : IsULPFeasible toyTwoGeneCNF 2 1 ∅ toyFixZeroTrueCtrl 1 := by
    have hprev : (∅ : Set ({j : Fin 2 // j ∈ toyTwoGeneCNF.ctrl} → Bool → ℝ)) =
        {d' | IsMinimalControl toyTwoGeneCNF.toBooleanNetwork 2 d' ∧ controlSize d' < (1 : ℕ)} := by
      ext d'; simp only [Set.mem_empty_iff_false, false_iff]; rintro ⟨hmin', hlt⟩
      by_cases hz : d' = zeroControl
      · rw [hz] at hmin'; exact hnot_zero hmin'.1
      · obtain ⟨j, k, hjk⟩ : ∃ j k, d' j k ≠ zeroControl j k := by
          by_contra hall; push Not at hall; exact hz (funext fun j ↦ funext fun k ↦ hall j k)
        have hj1 : d' j k = 1 := (hmin'.1.1.binary j k).eq_one_of_ne_zero (by simpa using hjk)
        have hjk_le : 1 ≤ d' j false + d' j true := by
          cases k <;> linarith [(hmin'.1.1.binary j false).nonneg, (hmin'.1.1.binary j true).nonneg]
        have hsum_ge := Finset.single_le_sum (f := fun i : {j : Fin 2 // j ∈ toyTwoGeneCNF.ctrl} ↦
            d' i false + d' i true)
          (fun i _ ↦ add_nonneg (hmin'.1.1.binary i false).nonneg
            (hmin'.1.1.binary i true).nonneg) (Finset.mem_univ j)
        have hlt' : controlSize d' < (1 : ℝ) := by
          rw [← controlSize_toBooleanNetwork_eq toyTwoGeneCNF d']; simpa using hlt
        rw [controlSize_apply] at hlt'; linarith
    obtain ⟨p, hp⟩ := (isULPFeasible_iff_isMinimalControl (by decide : 0 < 2) 1 hprev
      toyFixZeroTrueCtrl).mpr ⟨hmin, hsize, xTrue, hxTrue_per, hxTrue_min.trans_le (by decide)⟩
    rwa [hp.2.2.2.2.1] at hp
  have hfc1 : IsFeasibleControl toyTwoGeneCNF.toBooleanNetwork 1 toyFixZeroTrueCtrl :=
    ⟨hfeas.1, fun x hx hle ↦ hfeas.2 x hx (hle.trans (by decide))⟩
  obtain ⟨sol₀, hopt₀, hp₀⟩ := (exists_isLLPOptimal_one_iff Nat.one_pos hctrl).mpr
    ⟨hfc1, xTrue, hxTrue_per, hxTrue_min.le⟩
  obtain ⟨T₀, hsub₀⟩ := (isLLPFeasible_iff_exists_isSubproblemFeasible toyTwoGeneCNF 1
    toyFixZeroTrueCtrl sol₀).mp hopt₀.1
  have hT₀ : T₀ = Fin.last 0 := Fin.ext (by omega)
  subst hT₀
  have hsubOpt₀ : IsSubproblemOptimal toyTwoGeneCNF 1 toyFixZeroTrueCtrl (Fin.last 0) sol₀ :=
    ⟨hsub₀, fun sol' h' ↦ hopt₀.2 sol' h'.1⟩
  exact ⟨hulp, sol₀, hsubOpt₀, isSubproblemOptimal_extendLLPVars 0 hsubOpt₀, hp₀⟩

end Examples

end Papers.arxiv_2604_01018
