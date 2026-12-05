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

public import Papers.arxiv_2604_01018.AttractorIndicators

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Attractor Cut for Bilevel Synchronous Attractor Control (`arXiv:2604.01018`)

Formalizes the exact Benders attractor cut, candidate exclusion, cross-horizon validity,
exclusivity strengthening, and unit-period reduction from Section 3, Section 3.1, and
Appendix B.2 of Kyungduk Moon, Kangbok Lee, and Loïc
Paulevé, *A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem*
(`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **Attractor cut**: `attractorCutLHS`, `attractorCutLHS_eq_sum_attractorCharFn`,
  `one_le_attractorCutLHS_iff_not_isSubproblemFeasible`, `attractorCut_valid_ulp`,
  `attractorCut_cuts_candidate`, `attractorCut_cuts_inducing_controls`,
  `attractorCut_cuts_inducing_state_controls`, `attractorCut_valid_ulp_ge`,
  `attractorCut_term_mono_beta`, and `attractorCut_period_one`.
- **Non-vacuity witness**: `toyTwoGeneCNF_attractorCut_witness`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 3 (`\label{sec:benders-algorithm}`, line 1110): cross-horizon validity for any
  `Tmax' ≥ Tmax` (`attractorCut_valid_ulp_ge`).
- Section 3.1 (`\label{subsec:benders-attractor-cut}`, lines 1184–1205): the attractor cut and
  remarks on strengthening and
  unit-period reduction (`attractorCutLHS`, `attractorCutLHS_eq_sum_attractorCharFn`,
  `one_le_attractorCutLHS_iff_not_isSubproblemFeasible`, `attractorCut_valid_ulp`,
  `attractorCut_cuts_candidate`, `attractorCut_cuts_inducing_controls`,
  `attractorCut_cuts_inducing_state_controls`, `attractorCut_valid_ulp_ge`,
  `attractorCut_term_mono_beta`, `attractorCut_period_one`).
- Appendix B.2 (`\label{subsec:proof-attractor-cut}`, lines 1871–1899): cut validity proofs.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### The Attractor Cut -/

section AttractorCut

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

/-- Left-hand side of the Benders attractor cut `\label{eq:attractor-cut}` associated with an
LLP solution `sol`, evaluated at control `d`. -/
noncomputable def attractorCutLHS {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (sol : LLPVars N Tmax) (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) : ℝ :=
  ∑ j : {j : Gene // j ∈ N.ctrl},
    ((if alphaIndicator hTmax sol j then (0 : ℝ) else 1) * d j (kIndicator hTmax sol j) +
      (if betaIndicator sol j then (1 : ℝ) else 0) * d j (!(kIndicator hTmax sol j)) +
      (if betaIndicator sol j then (0 : ℝ) else 1) * (1 - d j (kIndicator hTmax sol j)))

lemma attractorCutLHS_def {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (sol : LLPVars N Tmax) (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    attractorCutLHS hTmax sol d =
      ∑ j : {j : Gene // j ∈ N.ctrl},
        ((if alphaIndicator hTmax sol j then (0 : ℝ) else 1) * d j (kIndicator hTmax sol j) +
          (if betaIndicator sol j then (1 : ℝ) else 0) * d j (!(kIndicator hTmax sol j)) +
          (if betaIndicator sol j then (0 : ℝ) else 1) * (1 - d j (kIndicator hTmax sol j))) :=
  rfl

lemma attractorCutLHS_apply {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (sol : LLPVars N Tmax) (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    attractorCutLHS hTmax sol d =
      ∑ j : {j : Gene // j ∈ N.ctrl},
        ((if alphaIndicator hTmax sol j then (0 : ℝ) else 1) * d j (kIndicator hTmax sol j) +
          (if betaIndicator sol j then (1 : ℝ) else 0) * d j (!(kIndicator hTmax sol j)) +
          (if betaIndicator sol j then (0 : ℝ) else 1) * (1 - d j (kIndicator hTmax sol j))) :=
  rfl

/-- Under `IsControl dHat` and `IsLLPFeasible N Tmax dHat sol`, the attractor cut left-hand side
equals the sum of the gene-wise characterization terms `attractorCharFn`. -/
theorem attractorCutLHS_eq_sum_attractorCharFn {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (hTmax : 0 < Tmax) {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hdHat : IsControl dHat) (hfeas : IsLLPFeasible N Tmax dHat sol)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    attractorCutLHS hTmax sol d =
      ∑ j : {j : Gene // j ∈ N.ctrl}, attractorCharFn hTmax sol j d := by
  rw [attractorCutLHS_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases alphaIndicator_or_betaIndicator_of_isLLPFeasible hTmax hdHat hfeas j with hα | hβ
  · cases hβ : betaIndicator sol j
    · simp [hα, hβ]
    · simp [hα, hβ]
  · cases hα : alphaIndicator hTmax sol j
    · simp only [hα, hβ, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero,
        attractorCharFn_of_alpha_false]
      cases kIndicator hTmax sol j <;> simp [add_comm]
    · simp [hα, hβ]

/-- Exact separation equivalence for the attractor cut: for any valid control `d`,
`1 ≤ attractorCutLHS ... sol d` holds if and only if `sol` is not feasible for the `T`-th
subproblem under `d`. -/
theorem one_le_attractorCutLHS_iff_not_isSubproblemFeasible {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {T : Fin Tmax} {dHat d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hdHat : IsControl dHat) (hfeas : IsSubproblemFeasible N Tmax dHat T sol) (hd : IsControl d) :
    1 ≤ attractorCutLHS (Nat.zero_lt_of_lt T.isLt) sol d ↔
      ¬ IsSubproblemFeasible N Tmax d T sol := by
  let hTmax := Nat.zero_lt_of_lt T.isLt
  rw [attractorCutLHS_eq_sum_attractorCharFn hTmax hdHat hfeas.1 d,
    attractor_characterization hdHat hfeas hd]
  have hbin : ∀ j, Optimization.IsBinary (attractorCharFn hTmax sol j d) := fun j ↦
    isBinary_attractorCharFn hTmax sol j hd
  constructor
  · intro hge hall
    have hzero : ∑ j : {j : Gene // j ∈ N.ctrl}, attractorCharFn hTmax sol j d = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hall j
    linarith
  · intro hnot
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    have hj₀_one : attractorCharFn hTmax sol j₀ d = 1 := (hbin j₀).eq_one_of_ne_zero hj₀
    have hle := Finset.single_le_sum (f := fun j ↦ attractorCharFn hTmax sol j d)
      (fun j _ ↦ (hbin j).nonneg) (Finset.mem_univ j₀)
    linarith

/-- Validity of the attractor cut: if `sol` is an optimal solution
to the `T`-th decomposed subproblem under valid control `dHat` with `sol.p = 0`, then every
ULP-feasible `(d, p)` satisfies `1 ≤ attractorCutLHS ... sol d`. -/
theorem attractorCut_valid_ulp {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {T : Fin Tmax} {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hdHat : IsControl dHat) (hopt : IsSubproblemOptimal N Tmax dHat T sol) (hp0 : sol.p = 0)
    {targetSize : ℕ} {prevControls : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {p : ℝ}
    (hulp : IsULPFeasible N Tmax targetSize prevControls d p) :
    1 ≤ attractorCutLHS (Nat.zero_lt_of_lt T.isLt) sol d := by
  obtain ⟨hd, _, _, _, hp1, sol', hopt', hsol'p⟩ := isULPFeasible_iff.mp hulp
  rw [one_le_attractorCutLHS_iff_not_isSubproblemFeasible hdHat hopt.1 hd]
  intro hsub
  have hle : sol'.p ≤ sol.p := hopt'.2 sol hsub.1
  linarith

/-- The attractor cut excludes the candidate control `dHat` that generated `sol`. -/
theorem attractorCut_cuts_candidate {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {T : Fin Tmax} {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hdHat : IsControl dHat) (hfeas : IsSubproblemFeasible N Tmax dHat T sol) :
    ¬ (1 ≤ attractorCutLHS (Nat.zero_lt_of_lt T.isLt) sol dHat) :=
  (one_le_attractorCutLHS_iff_not_isSubproblemFeasible hdHat hfeas hdHat).not_left.mpr hfeas

/-- The attractor cut excludes every valid control `d` that induces `sol` as an optimal solution
of the `T`-th decomposed subproblem. -/
theorem attractorCut_cuts_inducing_controls {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {T : Fin Tmax} {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hd : IsControl d) (hopt : IsSubproblemOptimal N Tmax d T sol) :
    ¬ (1 ≤ attractorCutLHS (Nat.zero_lt_of_lt T.isLt) sol d) :=
  attractorCut_cuts_candidate hd hopt.1

private lemma eq_of_isSubproblemFeasible_x_eq {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d₁ d₂ : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {T : Fin Tmax}
    {sol₁ sol₂ : LLPVars N Tmax}
    (h₁ : IsSubproblemFeasible N Tmax d₁ T sol₁)
    (h₂ : IsSubproblemFeasible N Tmax d₂ T sol₂)
    (hx : sol₁.x = sol₂.x) : sol₁ = sol₂ := by
  have hbin₁ := h₁.1.isBinary
  have hbin₂ := h₂.1.isBinary
  have hbase₁ := isLLPBaseConstraints_iff.mp h₁.1.base
  have hbase₂ := isLLPBaseConstraints_iff.mp h₂.1.base
  have hlit₁ := (llp_literal_iff hbin₁).mp
    ⟨hbase₁.2.2.1, hbase₁.2.2.2.1, hbase₁.2.2.2.2.1⟩
  have hlit₂ := (llp_literal_iff hbin₂).mp
    ⟨hbase₂.2.2.1, hbase₂.2.2.2.1, hbase₂.2.2.2.2.1⟩
  obtain ⟨T₁, ⟨_, hT₁0, hwrap₁⟩, _⟩ := (llp_w_sum_and_wrap_iff hbin₁.w
    (fun c t ↦ (hbin₁.y c t).mem_Icc)).mp ⟨hbase₁.2.2.2.2.2.1, hbase₁.2.2.2.2.2.2.1⟩
  obtain ⟨T₂, ⟨_, hT₂0, hwrap₂⟩, _⟩ := (llp_w_sum_and_wrap_iff hbin₂.w
    (fun c t ↦ (hbin₂.y c t).mem_Icc)).mp ⟨hbase₂.2.2.2.2.2.1, hbase₂.2.2.2.2.2.2.1⟩
  have hTT₁ : T = T₁ := by by_contra hne; linarith [hT₁0 T hne, h₁.2]
  have hTT₂ : T = T₂ := by by_contra hne; linarith [hT₂0 T hne, h₂.2]
  have hp₁ := (llp_ph_iff hbin₁).mp ⟨hbase₁.2.2.2.2.2.2.2.1, hbase₁.2.2.2.2.2.2.2.2.1⟩
  have hp₂ := (llp_ph_iff hbin₂).mp ⟨hbase₂.2.2.2.2.2.2.2.1, hbase₂.2.2.2.2.2.2.2.2.1⟩
  have hst : sol₁.stateAt = sol₂.stateAt := by
    ext t i; simp [LLPVars.stateAt_apply, hx]
  refine LLPVars.ext hx (funext fun c ↦ funext fun k ↦ ?_) (funext fun t ↦ ?_) ?_
  · refine Fin.cases ?_ (fun t ↦ ?_) k
    · have hw₁ : sol₁.y c 0 = sol₁.y c T.succ := hTT₁ ▸ hwrap₁ c
      have hw₂ : sol₂.y c 0 = sol₂.y c T.succ := hTT₂ ▸ hwrap₂ c
      rw [hw₁, hw₂, hlit₁ c T, hlit₂ c T, hst]
    · rw [hlit₁ c t, hlit₂ c t, hst]
  · by_cases ht : t = T
    · subst ht; rw [h₁.2, h₂.2]
    · rw [hT₁0 t (hTT₁ ▸ ht), hT₂0 t (hTT₂ ▸ ht)]
  · by_cases hall : ∀ t : Fin Tmax, sol₁.stateAt t N.phenGene = true
    · have hall₂ : ∀ t : Fin Tmax, sol₂.stateAt t N.phenGene = true := by
        intro t; rw [← hst]; exact hall t
      rw [hp₁.mpr hall, hp₂.mpr hall₂]
    · have hall₂ : ¬ ∀ t : Fin Tmax, sol₂.stateAt t N.phenGene = true := by
        intro h; exact hall fun t ↦ by rw [hst]; exact h t
      rw [hbin₁.p.eq_zero_of_ne_one (fun h ↦ hall (hp₁.mp h)),
        hbin₂.p.eq_zero_of_ne_one (fun h ↦ hall₂ (hp₂.mp h))]

/-- The attractor cut excludes every valid control `d` under which the same state trajectory
`sol.x` arises as an optimal solution `sol'` of the `T`-th decomposed subproblem. -/
theorem attractorCut_cuts_inducing_state_controls {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {T : Fin Tmax} {dHat d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    {sol sol' : LLPVars N Tmax} (hfeas : IsSubproblemFeasible N Tmax dHat T sol)
    (hd : IsControl d) (hopt' : IsSubproblemOptimal N Tmax d T sol')
    (hx : sol'.x = sol.x) :
    ¬ (1 ≤ attractorCutLHS (Nat.zero_lt_of_lt T.isLt) sol d) := by
  have heq : sol' = sol := eq_of_isSubproblemFeasible_x_eq hopt'.1 hfeas hx
  rw [← heq]
  exact attractorCut_cuts_inducing_controls hd hopt'

/-- Cross-horizon validity of the attractor cut: a cut generated from a forbidden attractor of
length `T + 1 ≤ Tmax` remains valid for `ULP` at any larger maximum horizon `Tmax' ≥ Tmax`. -/
theorem attractorCut_valid_ulp_ge {N : CNFBooleanNetwork Gene} {Tmax Tmax' : ℕ}
    (hle : Tmax ≤ Tmax') {T : Fin Tmax} {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    {sol : LLPVars N Tmax} (hdHat : IsControl dHat)
    (hopt : IsSubproblemOptimal N Tmax dHat T sol) (hp0 : sol.p = 0)
    {targetSize : ℕ} {prevControls : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {p : ℝ}
    (hulp : IsULPFeasible N Tmax' targetSize prevControls d p) :
    1 ≤ attractorCutLHS (Nat.zero_lt_of_lt T.isLt) sol d := by
  obtain ⟨hd, _, _, _, hp1, sol', hopt', hsol'p⟩ := isULPFeasible_iff.mp hulp
  rw [one_le_attractorCutLHS_iff_not_isSubproblemFeasible hdHat hopt.1 hd]
  intro hsub
  let T' : Fin Tmax' := ⟨T.val, Nat.lt_of_lt_of_le T.isLt hle⟩
  have hsub₀ : IsSubproblemFeasible N (T'.val + 1) d (Fin.last T'.val) (restrictLLPVars T sol) :=
    isSubproblemFeasible_restrictLLPVars hsub
  have hsub' : IsSubproblemFeasible N Tmax' d T' (extendLLPVars T' (restrictLLPVars T sol)) :=
    isSubproblemFeasible_extendLLPVars T' hsub₀
  have hle_p : sol'.p ≤ (extendLLPVars T' (restrictLLPVars T sol)).p := hopt'.2 _ hsub'.1
  rw [extendLLPVars_p, restrictLLPVars_p, hsol'p, hp1, hp0] at hle_p
  norm_num at hle_p

/-- Exclusivity strengthening of the attractor cut: for any valid control `d`,
`d j (!k) ≤ 1 - d j k`, so the cut coefficient when `β_j = true` is at most that when
`β_j = false`. -/
theorem attractorCut_term_mono_beta {Ctrl : Type*} {d : Ctrl → Bool → ℝ}
    (hd : IsControl d) (j : Ctrl) (k : Bool) :
    d j (!k) ≤ 1 - d j k := by
  have hex := hd.exclusive j
  cases k <;> simp only [Bool.not_false, Bool.not_true] <;> linarith

/-- When `Tmax = 1`, `alphaIndicator` is identically `true` and `attractorCutLHS` reduces to the
unit-period Benders feasibility cut. -/
theorem attractorCut_period_one {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (hTmax : 0 < Tmax) (h1 : Tmax = 1) (sol : LLPVars N Tmax)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    (∀ j, alphaIndicator hTmax sol j = true) ∧
      attractorCutLHS hTmax sol d = ∑ j : {j : Gene // j ∈ N.ctrl},
        ((if betaIndicator sol j then (1 : ℝ) else 0) * d j (!(kIndicator hTmax sol j)) +
          (if betaIndicator sol j then (0 : ℝ) else 1) * (1 - d j (kIndicator hTmax sol j))) := by
  subst h1
  have hα : ∀ j, alphaIndicator hTmax sol j = true := fun j ↦
    alphaIndicator_eq_true_iff.mpr fun t ↦ by rw [Fin.eq_zero t]; rfl
  refine ⟨hα, ?_⟩
  rw [attractorCutLHS_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [hα j]

end AttractorCut

/-! ### Non-Vacuity Witness on `toyTwoGeneCNF` -/

section Examples

private def toyZeroSubproblemSol : LLPVars toyTwoGeneCNF 1 where
  x _ _ := 0
  y _ _ := 0
  w _ := 1
  p := 0

private lemma toyTwoGeneCNF_mem_posClauses_iff (i : Fin 2) (c : CNFClause (Fin 2)) :
    c ∈ toyTwoGeneCNF.posClauses i ↔ c = ⟨{0}, ∅⟩ := by
  fin_cases i <;> exact Finset.mem_singleton

private lemma toyTwoGeneCNF_mem_posClauseSet_iff (c : CNFClause (Fin 2)) :
    c ∈ toyTwoGeneCNF.posClauseSet ↔ c = ⟨{0}, ∅⟩ := by
  rw [CNFBooleanNetwork.mem_posClauseSet_iff]
  constructor
  · rintro ⟨i, hi⟩; exact (toyTwoGeneCNF_mem_posClauses_iff i c).mp hi
  · intro hc; exact ⟨0, (toyTwoGeneCNF_mem_posClauses_iff 0 c).mpr hc⟩

private lemma toyZeroSubproblemSol_isSubproblemOptimal :
    IsSubproblemOptimal toyTwoGeneCNF 1 zeroControl (Fin.last 0) toyZeroSubproblemSol := by
  have hbin : toyZeroSubproblemSol.IsBinary :=
    ⟨fun _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ Optimization.isBinary_zero,
      fun _ ↦ Optimization.isBinary_one, Optimization.isBinary_zero⟩
  have hctrl : IsLLPCtrlConstraints toyTwoGeneCNF zeroControl toyZeroSubproblemSol := by
    rw [isLLPCtrlConstraints_iff]
    refine ⟨fun j t ↦ ?_, fun j c hc t ↦ ?_, fun j t ↦ ?_⟩
    · change (0 : ℝ) ≤ 1 - 0 ∧ 0 ≤ 0; norm_num
    · change (0 : ℝ) ≤ 0 + (0 + 0); norm_num
    · have hattach : ∑ c ∈ (toyTwoGeneCNF.posClauses j.1).attach, (1 - toyZeroSubproblemSol.y
          ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc) = 1 := by
        have hpos : toyTwoGeneCNF.posClauses j.1 = {⟨{0}, ∅⟩} := by
          rcases j with ⟨i, _⟩; fin_cases i <;> rfl
        have hterm : ∀ c ∈ (toyTwoGeneCNF.posClauses j.1).attach, (1 - toyZeroSubproblemSol.y
            ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc) = (1 : ℝ) :=
          fun c _ ↦ by change (1 : ℝ) - 0 = 1; norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, hpos,
          Finset.card_singleton]
        norm_num
      change 1 - ∑ c ∈ (toyTwoGeneCNF.posClauses j.1).attach, (1 - toyZeroSubproblemSol.y
          ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc) -
          (0 + 0) ≤ (0 : ℝ)
      rw [hattach]; norm_num
  have hbase : IsLLPBaseConstraints toyTwoGeneCNF toyZeroSubproblemSol := by
    rw [isLLPBaseConstraints_iff]
    refine ⟨fun i _ c _ t ↦ ?_, fun i hi t ↦ ?_, fun c l hl t ↦ ?_, fun c l hl t ↦ ?_,
      fun c t ↦ ?_, ?_, fun c t ↦ ?_, fun t ↦ ?_, ?_, hbin⟩
    · change (0 : ℝ) ≤ 0; rfl
    · have hi1 : i = 1 := by
        have hnot : i ∉ ({0} : Finset (Fin 2)) := hi
        fin_cases i
        · exact absurd (by decide) hnot
        · rfl
      subst hi1
      have hpos : toyTwoGeneCNF.posClauses 1 = {⟨{0}, ∅⟩} := rfl
      have hterm : ∀ c ∈ (toyTwoGeneCNF.posClauses 1).attach, (1 - toyZeroSubproblemSol.y
          ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨1, c.2⟩⟩ t.castSucc) = (1 : ℝ) :=
        fun c _ ↦ by change (1 : ℝ) - 0 = 1; norm_num
      change 1 - ∑ c ∈ (toyTwoGeneCNF.posClauses 1).attach, (1 - toyZeroSubproblemSol.y
          ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨1, c.2⟩⟩ t.castSucc) ≤ (0 : ℝ)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, hpos,
        Finset.card_singleton]
      norm_num
    · change (0 : ℝ) ≤ 0; rfl
    · exfalso
      have hc : c.1 = ⟨{0}, ∅⟩ := (toyTwoGeneCNF_mem_posClauseSet_iff c.1).mp c.2
      rw [hc] at hl; exact Finset.notMem_empty l hl
    · have hsum_nonneg : 0 ≤ (∑ l ∈ c.1.pos, toyZeroSubproblemSol.x l t) +
          ∑ l ∈ c.1.neg, (1 - toyZeroSubproblemSol.x l t) :=
        add_nonneg (Finset.sum_nonneg fun l _ ↦ (hbin.x l t).nonneg)
          (Finset.sum_nonneg fun l _ ↦ (hbin.x l t).one_sub.nonneg)
      change (0 : ℝ) ≤ _; exact hsum_nonneg
    · change ∑ _ : Fin 1, (1 : ℝ) = 1; simp
    · change -(1 - (1 : ℝ)) ≤ 0 - 0 ∧ (0 : ℝ) - 0 ≤ 1 - 1; norm_num
    · change (0 : ℝ) ≤ 0; rfl
    · have hsum : ∑ t : Fin 1, (1 - toyZeroSubproblemSol.x toyTwoGeneCNF.phenGene t) = 1 := by
        change ∑ _ : Fin 1, ((1 : ℝ) - 0) = 1; simp
      change 1 - ∑ t : Fin 1, (1 - toyZeroSubproblemSol.x toyTwoGeneCNF.phenGene t) ≤ (0 : ℝ)
      rw [hsum]; norm_num
  refine ⟨⟨⟨hctrl, hbase⟩, rfl⟩, fun sol' hfeas' ↦ ?_⟩
  change (0 : ℝ) ≤ sol'.p
  exact hfeas'.1.isBinary.p.nonneg

/-- Concrete non-vacuity witness on `toyTwoGeneCNF`: under `zeroControl`, the length-`1`
subproblem admits optimal solution `toyZeroSubproblemSol` with `p = 0`; the resulting attractor
cut equals `d ⟨0, _⟩ true` on any control `d`, excludes `zeroControl`, and is satisfied by the
ULP-feasible control `toyFixZeroTrueCtrl` across both horizon `1` and horizon `2`. -/
theorem toyTwoGeneCNF_attractorCut_witness :
    ∃ (sol : LLPVars toyTwoGeneCNF 1),
      IsSubproblemOptimal toyTwoGeneCNF 1 zeroControl (Fin.last 0) sol ∧
        sol.p = 0 ∧
        (∀ d, attractorCutLHS Nat.one_pos sol d = d ⟨0, by decide⟩ true) ∧
        ¬ (1 ≤ attractorCutLHS Nat.one_pos sol zeroControl) ∧
        1 ≤ attractorCutLHS Nat.one_pos sol toyFixZeroTrueCtrl ∧
        1 ≤ attractorCutLHS (Nat.zero_lt_of_lt (0 : Fin 2).isLt)
          (extendLLPVars (0 : Fin 2) sol) toyFixZeroTrueCtrl := by
  have hopt := toyZeroSubproblemSol_isSubproblemOptimal
  have hj0_unique : ∀ j : {j : Fin 2 // j ∈ toyTwoGeneCNF.ctrl}, j = ⟨0, by decide⟩ := by
    rintro ⟨j, hj⟩
    have hj' : j ∈ ({0} : Finset (Fin 2)) := hj
    exact Subtype.ext (Finset.mem_singleton.mp hj')
  have huniv : (Finset.univ : Finset {j : Fin 2 // j ∈ toyTwoGeneCNF.ctrl}) =
      {⟨0, by decide⟩} := by
    ext j; simp [hj0_unique j]
  have hcut_eq : ∀ d,
      attractorCutLHS Nat.one_pos toyZeroSubproblemSol d = d ⟨0, by decide⟩ true := by
    intro d
    have hper1 := (attractorCut_period_one Nat.one_pos rfl toyZeroSubproblemSol d).2
    have hk : kIndicator Nat.one_pos toyZeroSubproblemSol ⟨0, by decide⟩ = false := by
      rw [kIndicator_eq_false_iff]; change (0 : ℝ) ≠ 1; norm_num
    have hβ : betaIndicator toyZeroSubproblemSol ⟨0, by decide⟩ = true := by
      rw [betaIndicator_eq_true_iff]
      intro t
      constructor
      · intro hx1; change (0 : ℝ) = 1 at hx1; norm_num at hx1
      · intro hyall
        have hc0 : ⟨{0}, ∅⟩ ∈ toyTwoGeneCNF.posClauses 0 := by decide
        have hy1 := hyall ⟨{0}, ∅⟩ hc0
        change (0 : ℝ) = 1 at hy1; norm_num at hy1
    rw [hper1, huniv, Finset.sum_singleton, hk, hβ]
    norm_num
  have hnot_zero : ¬ (1 ≤ attractorCutLHS Nat.one_pos toyZeroSubproblemSol zeroControl) :=
    attractorCut_cuts_candidate isControl_zeroControl hopt.1
  have hulp2 : IsULPFeasible toyTwoGeneCNF 2 1 ∅ toyFixZeroTrueCtrl 1 :=
    toyTwoGeneCNF_ulp_and_subproblem_witness.1
  have hge : 1 ≤ attractorCutLHS Nat.one_pos toyZeroSubproblemSol toyFixZeroTrueCtrl :=
    attractorCut_valid_ulp_ge (by decide : 1 ≤ 2) isControl_zeroControl hopt rfl hulp2
  have hopt2 : IsSubproblemOptimal toyTwoGeneCNF 2 zeroControl (0 : Fin 2)
      (extendLLPVars (0 : Fin 2) toyZeroSubproblemSol) :=
    isSubproblemOptimal_extendLLPVars (0 : Fin 2) hopt
  have hvalid2 : 1 ≤ attractorCutLHS (Nat.zero_lt_of_lt (0 : Fin 2).isLt)
      (extendLLPVars (0 : Fin 2) toyZeroSubproblemSol) toyFixZeroTrueCtrl :=
    attractorCut_valid_ulp isControl_zeroControl hopt2 rfl hulp2
  exact ⟨toyZeroSubproblemSol, hopt, rfl, hcut_eq, hnot_zero, hge, hvalid2⟩

end Examples

end Papers.arxiv_2604_01018
