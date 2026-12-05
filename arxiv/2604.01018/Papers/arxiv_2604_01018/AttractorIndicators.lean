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

import Mathlib.Tactic.Linarith

/-!
# Binary Indicators and Attractor Control Characterization (`arXiv:2604.01018`)

Formalizes the binary indicator decomposition (`α`, `β`, `k`) and the exact characterization of
controls admitting a feasible synchronous attractor solution from Section 3.1 and Appendix B.1
of Kyungduk Moon, Kangbok Lee, and Loïc Paulevé,
*A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem*
(`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **Binary indicators**: `alphaIndicator`, `betaIndicator`, `kIndicator`, and
  `alphaIndicator_or_betaIndicator_of_isLLPFeasible` (together with its real-valued product form
  `one_sub_alphaIndicator_mul_one_sub_betaIndicator_eq_zero`).
- **Attractor characterization**: `attractorCharFn`, `attractor_characterization_ctrl`,
  `attractor_characterization`, and `attractor_characterization_horizon`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 3.1 (`\label{subsec:benders-attractor-cut}`, lines 1116–1174):
  - Binary indicators (`\label{def:binary-indicators}`, lines 1119–1143) and complementarity
    relation (line 1148): `alphaIndicator`, `betaIndicator`, `kIndicator`,
    `alphaIndicator_or_betaIndicator_of_isLLPFeasible`,
    `one_sub_alphaIndicator_mul_one_sub_betaIndicator_eq_zero`.
  - Characterization of feasible controls for a synchronous attractor
    (`\label{thm:attractor-characterization}`, `\label{eq:attractor-characterization-1}` through
    `\label{eq:attractor-characterization-3}`, lines 1150–1174): `attractorCharFn`,
    `attractor_characterization_ctrl`, `attractor_characterization`,
    `attractor_characterization_horizon`.
- Appendix B.1 (`\label{subsec:proof-attractor-characterization}`, lines 1767–1867): proofs of
  indicator complementarity and attractor characterization.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Binary Indicators -/

section BinaryIndicators

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

/-- Binary indicator `α_j` deciding whether controllable gene `j` takes the same activation
level at all time steps `t : Fin Tmax` as at `t = 0`. -/
noncomputable def alphaIndicator {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (sol : LLPVars N Tmax) (j : {j : Gene // j ∈ N.ctrl}) : Bool :=
  decide (∀ t : Fin Tmax, sol.x j.1 t = sol.x j.1 ⟨0, hTmax⟩)

lemma alphaIndicator_def {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (sol : LLPVars N Tmax) :
    alphaIndicator hTmax sol =
      fun j ↦ decide (∀ t : Fin Tmax, sol.x j.1 t = sol.x j.1 ⟨0, hTmax⟩) :=
  rfl

lemma alphaIndicator_apply {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (sol : LLPVars N Tmax) (j : {j : Gene // j ∈ N.ctrl}) :
    alphaIndicator hTmax sol j = decide (∀ t : Fin Tmax, sol.x j.1 t = sol.x j.1 ⟨0, hTmax⟩) :=
  rfl

@[simp, grind =]
lemma alphaIndicator_eq_true_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {hTmax : 0 < Tmax}
    {sol : LLPVars N Tmax} {j : {j : Gene // j ∈ N.ctrl}} :
    alphaIndicator hTmax sol j = true ↔ ∀ t : Fin Tmax, sol.x j.1 t = sol.x j.1 ⟨0, hTmax⟩ :=
  decide_eq_true_iff

@[simp, grind =]
lemma alphaIndicator_eq_false_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {hTmax : 0 < Tmax}
    {sol : LLPVars N Tmax} {j : {j : Gene // j ∈ N.ctrl}} :
    alphaIndicator hTmax sol j = false ↔ ∃ t : Fin Tmax, sol.x j.1 t ≠ sol.x j.1 ⟨0, hTmax⟩ := by
  simp [alphaIndicator_apply]

/-- Binary indicator `β_j` deciding whether controllable gene `j` follows its CNF transition
formula `x_{j,t} = 1 ↔ ∀ c ∈ C^1_j, y_{c,t-1} = 1` at all time steps `t : Fin Tmax`. -/
noncomputable def betaIndicator {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (sol : LLPVars N Tmax) (j : {j : Gene // j ∈ N.ctrl}) : Bool :=
  decide (∀ t : Fin Tmax, (sol.x j.1 t = 1) ↔
    ∀ c (hc : c ∈ N.posClauses j.1),
      sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc = 1)

lemma betaIndicator_def {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (sol : LLPVars N Tmax) :
    betaIndicator sol = fun j ↦ decide (∀ t : Fin Tmax, (sol.x j.1 t = 1) ↔
      ∀ c (hc : c ∈ N.posClauses j.1),
        sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc = 1) :=
  rfl

lemma betaIndicator_apply {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (sol : LLPVars N Tmax)
    (j : {j : Gene // j ∈ N.ctrl}) :
    betaIndicator sol j = decide (∀ t : Fin Tmax, (sol.x j.1 t = 1) ↔
      ∀ c (hc : c ∈ N.posClauses j.1),
        sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc = 1) :=
  rfl

@[simp, grind =]
lemma betaIndicator_eq_true_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {sol : LLPVars N Tmax} {j : {j : Gene // j ∈ N.ctrl}} :
    betaIndicator sol j = true ↔ ∀ t : Fin Tmax, (sol.x j.1 t = 1) ↔
      ∀ c (hc : c ∈ N.posClauses j.1),
        sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc = 1 :=
  decide_eq_true_iff

@[simp, grind =]
lemma betaIndicator_eq_false_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {sol : LLPVars N Tmax} {j : {j : Gene // j ∈ N.ctrl}} :
    betaIndicator sol j = false ↔ ¬ ∀ t : Fin Tmax, (sol.x j.1 t = 1) ↔
      ∀ c (hc : c ∈ N.posClauses j.1),
        sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc = 1 :=
  decide_eq_false_iff_not

/-- Binary indicator `k_j` recording the activation level `x_{j,1}` of controllable gene `j` at
the initial time step `⟨0, hTmax⟩`. -/
noncomputable def kIndicator {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (sol : LLPVars N Tmax) (j : {j : Gene // j ∈ N.ctrl}) : Bool :=
  decide (sol.x j.1 ⟨0, hTmax⟩ = 1)

lemma kIndicator_def {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (sol : LLPVars N Tmax) :
    kIndicator hTmax sol = fun j ↦ decide (sol.x j.1 ⟨0, hTmax⟩ = 1) :=
  rfl

lemma kIndicator_apply {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (sol : LLPVars N Tmax) (j : {j : Gene // j ∈ N.ctrl}) :
    kIndicator hTmax sol j = decide (sol.x j.1 ⟨0, hTmax⟩ = 1) :=
  rfl

@[simp, grind =]
lemma kIndicator_eq_true_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {hTmax : 0 < Tmax}
    {sol : LLPVars N Tmax} {j : {j : Gene // j ∈ N.ctrl}} :
    kIndicator hTmax sol j = true ↔ sol.x j.1 ⟨0, hTmax⟩ = 1 :=
  decide_eq_true_iff

@[simp, grind =]
lemma kIndicator_eq_false_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {hTmax : 0 < Tmax}
    {sol : LLPVars N Tmax} {j : {j : Gene // j ∈ N.ctrl}} :
    kIndicator hTmax sol j = false ↔ sol.x j.1 ⟨0, hTmax⟩ ≠ 1 := by
  simp [kIndicator_apply]

lemma kIndicator_eq_false_iff_eq_zero {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {hTmax : 0 < Tmax}
    {sol : LLPVars N Tmax} {j : {j : Gene // j ∈ N.ctrl}}
    (hx : Optimization.IsBinary (sol.x j.1 ⟨0, hTmax⟩)) :
    kIndicator hTmax sol j = false ↔ sol.x j.1 ⟨0, hTmax⟩ = 0 := by
  rw [kIndicator_eq_false_iff]
  rcases (Optimization.isBinary_iff _).mp hx with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma isLLPCtrlConstraints_uncontrolled_iff_beta {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {sol : LLPVars N Tmax} (hbin : sol.IsBinary) (j : {j : Gene // j ∈ N.ctrl}) :
    ((∀ c (hc : c ∈ N.posClauses j.1) (t : Fin Tmax),
        sol.x j.1 t ≤
          sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc) ∧
      (∀ t : Fin Tmax, 1 - (∑ c ∈ (N.posClauses j.1).attach,
        (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc)) ≤
        sol.x j.1 t)) ↔
      betaIndicator sol j = true := by
  rw [betaIndicator_eq_true_iff]
  constructor
  · rintro ⟨hub, hlb⟩ t
    constructor
    · intro hx1 c hc
      exact le_antisymm
        (hbin.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc).le_one
        (hx1 ▸ hub c hc t)
    · intro hyall
      have hsum : ∑ c ∈ (N.posClauses j.1).attach,
          (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc) =
          0 := Finset.sum_eq_zero fun c _ ↦ by rw [hyall c.1 c.2, sub_self]
      have hle := hlb t
      rw [hsum, sub_zero] at hle
      exact le_antisymm (hbin.x j.1 t).le_one hle
  · intro hβ
    refine ⟨fun c hc t ↦ ?_, fun t ↦ ?_⟩
    · rcases (Optimization.isBinary_iff _).mp (hbin.x j.1 t) with hx0 | hx1
      · rw [hx0]
        exact (hbin.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc).nonneg
      · rw [hx1, (hβ t).mp hx1 c hc]
    · by_cases hyall : ∀ c (hc : c ∈ N.posClauses j.1),
          sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc = 1
      · have hsum : ∑ c ∈ (N.posClauses j.1).attach,
            (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc) =
            0 := Finset.sum_eq_zero fun c _ ↦ by rw [hyall c.1 c.2, sub_self]
        rw [hsum, sub_zero, (hβ t).mpr hyall]
      · push Not at hyall
        obtain ⟨c₀, hc₀, hy0_ne⟩ := hyall
        have hy0 : sol.y ⟨c₀, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc₀⟩⟩ t.castSucc =
            0 := (hbin.y _ _).eq_zero_of_ne_one hy0_ne
        have hle_sum : 1 - sol.y ⟨c₀, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc₀⟩⟩
            t.castSucc ≤ ∑ c ∈ (N.posClauses j.1).attach,
              (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩
                t.castSucc) :=
          Finset.single_le_sum
            (f := fun c : {c // c ∈ N.posClauses j.1} ↦
              1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc)
            (fun c _ ↦ (hbin.y _ _).one_sub.nonneg) (Finset.mem_attach _ ⟨c₀, hc₀⟩)
        rw [hy0, sub_zero] at hle_sum
        linarith [(hbin.x j.1 t).nonneg]

/-- For every feasible LLP solution under a valid control `dHat`, each controllable gene `j`
satisfies `α_j = true` (constant activation) or `β_j = true` (follows the CNF transition). -/
lemma alphaIndicator_or_betaIndicator_of_isLLPFeasible {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (hTmax : 0 < Tmax) {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hdHat : IsControl dHat) (hfeas : IsLLPFeasible N Tmax dHat sol)
    (j : {j : Gene // j ∈ N.ctrl}) :
    alphaIndicator hTmax sol j = true ∨ betaIndicator sol j = true := by
  have hbin := hfeas.isBinary
  obtain ⟨hfix, hcon1, hcon2⟩ := isLLPCtrlConstraints_iff.mp hfeas.ctrl
  rcases (Optimization.isBinary_iff _).mp (hdHat.binary j false) with hd0 | hd0
  · rcases (Optimization.isBinary_iff _).mp (hdHat.binary j true) with hd1 | hd1
    · refine Or.inr ((isLLPCtrlConstraints_uncontrolled_iff_beta hbin j).mp ⟨?_, ?_⟩)
      · intro c hc t
        have h := hcon1 j c hc t
        rw [hd0, hd1, add_zero, add_zero] at h
        exact h
      · intro t
        have h := hcon2 j t
        rw [hd0, hd1, add_zero, sub_zero] at h
        exact h
    · refine Or.inl (alphaIndicator_eq_true_iff.mpr fun t ↦ ?_)
      have hxt : sol.x j.1 t = 1 :=
        le_antisymm (hbin.x j.1 t).le_one (hd1 ▸ (hfix j t).2)
      have hx0 : sol.x j.1 ⟨0, hTmax⟩ = 1 :=
        le_antisymm (hbin.x j.1 ⟨0, hTmax⟩).le_one (hd1 ▸ (hfix j ⟨0, hTmax⟩).2)
      rw [hxt, hx0]
  · refine Or.inl (alphaIndicator_eq_true_iff.mpr fun t ↦ ?_)
    have hxt : sol.x j.1 t = 0 :=
      le_antisymm (by linarith [(hfix j t).1]) (hbin.x j.1 t).nonneg
    have hx0 : sol.x j.1 ⟨0, hTmax⟩ = 0 :=
      le_antisymm (by linarith [(hfix j ⟨0, hTmax⟩).1]) (hbin.x j.1 ⟨0, hTmax⟩).nonneg
    rw [hxt, hx0]

/-- Complementarity identity `(1 - α_j)(1 - β_j) = 0` for any feasible LLP solution under a valid
control `dHat`. -/
lemma one_sub_alphaIndicator_mul_one_sub_betaIndicator_eq_zero {N : CNFBooleanNetwork Gene}
    {Tmax : ℕ} (hTmax : 0 < Tmax) {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    {sol : LLPVars N Tmax} (hdHat : IsControl dHat) (hfeas : IsLLPFeasible N Tmax dHat sol)
    (j : {j : Gene // j ∈ N.ctrl}) :
    (1 - (if alphaIndicator hTmax sol j then (1 : ℝ) else 0)) *
      (1 - (if betaIndicator sol j then (1 : ℝ) else 0)) = 0 := by
  rcases alphaIndicator_or_betaIndicator_of_isLLPFeasible hTmax hdHat hfeas j with hα | hβ
  · simp [hα]
  · simp [hβ]

end BinaryIndicators

/-! ### Characterization of Feasible Controls -/

section AttractorCharacterization

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

/-- Affine control-feasibility penalty `g_j(sol, d)` for controllable gene `j`
(`\label{eq:attractor-characterization-1}` through `\label{eq:attractor-characterization-3}`). -/
noncomputable def attractorCharFn {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (sol : LLPVars N Tmax) (j : {j : Gene // j ∈ N.ctrl})
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) : ℝ :=
  match alphaIndicator hTmax sol j, betaIndicator sol j with
  | true, true => d j (!(kIndicator hTmax sol j))
  | true, false => 1 - d j (kIndicator hTmax sol j)
  | false, _ => d j false + d j true

lemma attractorCharFn_def {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (sol : LLPVars N Tmax) (j : {j : Gene // j ∈ N.ctrl})
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    attractorCharFn hTmax sol j d =
      match alphaIndicator hTmax sol j, betaIndicator sol j with
      | true, true => d j (!(kIndicator hTmax sol j))
      | true, false => 1 - d j (kIndicator hTmax sol j)
      | false, _ => d j false + d j true :=
  rfl

@[simp]
lemma attractorCharFn_of_alpha_true_beta_true {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {hTmax : 0 < Tmax} {sol : LLPVars N Tmax} {j : {j : Gene // j ∈ N.ctrl}}
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ)
    (hα : alphaIndicator hTmax sol j = true) (hβ : betaIndicator sol j = true) :
    attractorCharFn hTmax sol j d = d j (!(kIndicator hTmax sol j)) := by
  simp [attractorCharFn, hα, hβ]

@[simp]
lemma attractorCharFn_of_alpha_true_beta_false {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {hTmax : 0 < Tmax} {sol : LLPVars N Tmax} {j : {j : Gene // j ∈ N.ctrl}}
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ)
    (hα : alphaIndicator hTmax sol j = true) (hβ : betaIndicator sol j = false) :
    attractorCharFn hTmax sol j d = 1 - d j (kIndicator hTmax sol j) := by
  simp [attractorCharFn, hα, hβ]

@[simp]
lemma attractorCharFn_of_alpha_false {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {hTmax : 0 < Tmax} {sol : LLPVars N Tmax} {j : {j : Gene // j ∈ N.ctrl}}
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (hα : alphaIndicator hTmax sol j = false) :
    attractorCharFn hTmax sol j d = d j false + d j true := by
  simp [attractorCharFn, hα]

/-- For any valid control `d`, each `attractorCharFn hTmax sol j d` is binary (`0` or `1`). -/
lemma isBinary_attractorCharFn {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (hTmax : 0 < Tmax) (sol : LLPVars N Tmax) (j : {j : Gene // j ∈ N.ctrl})
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hd : IsControl d) :
    Optimization.IsBinary (attractorCharFn hTmax sol j d) := by
  cases hα : alphaIndicator hTmax sol j <;> cases hβ : betaIndicator sol j
  · rw [attractorCharFn_of_alpha_false _ hα]; exact hd.sum_isBinary j
  · rw [attractorCharFn_of_alpha_false _ hα]; exact hd.sum_isBinary j
  · rw [attractorCharFn_of_alpha_true_beta_false _ hα hβ]; exact (hd.binary j _).one_sub
  · rw [attractorCharFn_of_alpha_true_beta_true _ hα hβ]; exact hd.binary j _

private lemma isLLPCtrlConstraints_gene_iff_attractorCharFn {N : CNFBooleanNetwork Gene}
    {Tmax : ℕ} (hTmax : 0 < Tmax) {sol : LLPVars N Tmax} (hbin : sol.IsBinary)
    (j : {j : Gene // j ∈ N.ctrl})
    (hαβ : alphaIndicator hTmax sol j = true ∨ betaIndicator sol j = true)
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hd : IsControl d) :
    ((∀ t : Fin Tmax, sol.x j.1 t ≤ 1 - d j false ∧ d j true ≤ sol.x j.1 t) ∧
      (∀ c (hc : c ∈ N.posClauses j.1) (t : Fin Tmax), sol.x j.1 t ≤
        sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc +
          (d j false + d j true)) ∧
      (∀ t : Fin Tmax, 1 - (∑ c ∈ (N.posClauses j.1).attach,
        (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc)) -
        (d j false + d j true) ≤ sol.x j.1 t)) ↔
      attractorCharFn hTmax sol j d = 0 := by
  have hcon_of_sum_one : d j false + d j true = 1 →
      (∀ c (hc : c ∈ N.posClauses j.1) (t : Fin Tmax), sol.x j.1 t ≤
        sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc +
          (d j false + d j true)) ∧
      (∀ t : Fin Tmax, 1 - (∑ c ∈ (N.posClauses j.1).attach,
        (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc)) -
        (d j false + d j true) ≤ sol.x j.1 t) := by
    intro hsum
    refine ⟨fun c hc t ↦ ?_, fun t ↦ ?_⟩
    · linarith [(hbin.x j.1 t).le_one,
        (hbin.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc).nonneg]
    · have hsum_nonneg : 0 ≤ ∑ c ∈ (N.posClauses j.1).attach,
          (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc) :=
        Finset.sum_nonneg fun c _ ↦ (hbin.y _ _).one_sub.nonneg
      linarith [(hbin.x j.1 t).nonneg]
  rcases (Optimization.isBinary_iff _).mp (hd.binary j false) with hd0 | hd0
  · rcases (Optimization.isBinary_iff _).mp (hd.binary j true) with hd1 | hd1
    · have hfix_true : ∀ t : Fin Tmax, sol.x j.1 t ≤ 1 - d j false ∧ d j true ≤ sol.x j.1 t := by
        intro t; rw [hd0, hd1, sub_zero]; exact ⟨(hbin.x j.1 t).le_one, (hbin.x j.1 t).nonneg⟩
      have hcon_iff : ((∀ c (hc : c ∈ N.posClauses j.1) (t : Fin Tmax), sol.x j.1 t ≤
          sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc +
            (d j false + d j true)) ∧
          (∀ t : Fin Tmax, 1 - (∑ c ∈ (N.posClauses j.1).attach,
            (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc)) -
            (d j false + d j true) ≤ sol.x j.1 t)) ↔
          betaIndicator sol j = true := by
        simpa only [hd0, hd1, add_zero, sub_zero] using
          isLLPCtrlConstraints_uncontrolled_iff_beta hbin j
      rw [show ((∀ t, sol.x j.1 t ≤ 1 - d j false ∧ d j true ≤ sol.x j.1 t) ∧ _) ↔
          betaIndicator sol j = true from
        ⟨fun h ↦ hcon_iff.mp ⟨h.2.1, h.2.2⟩, fun hβ ↦ ⟨hfix_true, hcon_iff.mpr hβ⟩⟩]
      have hdk : ∀ b : Bool, d j b = 0 := fun b ↦ by cases b <;> assumption
      cases hα : alphaIndicator hTmax sol j <;> cases hβ : betaIndicator sol j
      · exact absurd hαβ (by simp [hα, hβ])
      · simp [hα, hd0, hd1]
      · simp [hα, hβ, hdk]
      · simp [hα, hβ, hdk]
    · have hsum : d j false + d j true = 1 := by rw [hd0, hd1, zero_add]
      have hcon := hcon_of_sum_one hsum
      have hfix_iff : (∀ t : Fin Tmax, sol.x j.1 t ≤ 1 - d j false ∧ d j true ≤ sol.x j.1 t) ↔
          ∀ t : Fin Tmax, sol.x j.1 t = 1 := by
        refine forall_congr' fun t ↦ ?_
        rw [hd0, hd1, sub_zero]
        exact ⟨fun ⟨_, hge⟩ ↦ le_antisymm (hbin.x j.1 t).le_one hge,
          fun ht ↦ ⟨ht ▸ le_rfl, ht ▸ le_rfl⟩⟩
      rw [show ((∀ t, sol.x j.1 t ≤ 1 - d j false ∧ d j true ≤ sol.x j.1 t) ∧ _) ↔
          ∀ t : Fin Tmax, sol.x j.1 t = 1 from
        ⟨fun h ↦ hfix_iff.mp h.1, fun ht ↦ ⟨hfix_iff.mpr ht, hcon⟩⟩]
      cases hα : alphaIndicator hTmax sol j
      · have hnot : ¬ ∀ t : Fin Tmax, sol.x j.1 t = 1 := by
          intro hall
          have heq := alphaIndicator_eq_true_iff.mpr fun t ↦ by rw [hall t, hall ⟨0, hTmax⟩]
          rw [hα] at heq; exact Bool.noConfusion heq
        simp [hα, hnot, hsum]
      · have hk_iff : (∀ t : Fin Tmax, sol.x j.1 t = 1) ↔ kIndicator hTmax sol j = true := by
          rw [kIndicator_eq_true_iff]
          have hconst := alphaIndicator_eq_true_iff.mp hα
          exact ⟨fun hall ↦ hall ⟨0, hTmax⟩, fun h0 t ↦ (hconst t).trans h0⟩
        rw [hk_iff]
        cases hβ : betaIndicator sol j <;> cases hk : kIndicator hTmax sol j <;>
          simp [hα, hβ, hk, hd0, hd1]
  · have hd1 : d j true = 0 := hd.eq_zero_of_eq_one hd0
    have hsum : d j false + d j true = 1 := by rw [hd0, hd1, add_zero]
    have hcon := hcon_of_sum_one hsum
    have hfix_iff : (∀ t : Fin Tmax, sol.x j.1 t ≤ 1 - d j false ∧ d j true ≤ sol.x j.1 t) ↔
        ∀ t : Fin Tmax, sol.x j.1 t = 0 := by
      refine forall_congr' fun t ↦ ?_
      rw [hd0, hd1, sub_self]
      exact ⟨fun ⟨hle, _⟩ ↦ le_antisymm hle (hbin.x j.1 t).nonneg,
        fun ht ↦ ⟨ht ▸ le_rfl, ht ▸ le_rfl⟩⟩
    rw [show ((∀ t, sol.x j.1 t ≤ 1 - d j false ∧ d j true ≤ sol.x j.1 t) ∧ _) ↔
        ∀ t : Fin Tmax, sol.x j.1 t = 0 from
      ⟨fun h ↦ hfix_iff.mp h.1, fun ht ↦ ⟨hfix_iff.mpr ht, hcon⟩⟩]
    cases hα : alphaIndicator hTmax sol j
    · have hnot : ¬ ∀ t : Fin Tmax, sol.x j.1 t = 0 := by
        intro hall
        have heq := alphaIndicator_eq_true_iff.mpr fun t ↦ by rw [hall t, hall ⟨0, hTmax⟩]
        rw [hα] at heq; exact Bool.noConfusion heq
      simp [hα, hnot, hsum]
    · have hk_iff : (∀ t : Fin Tmax, sol.x j.1 t = 0) ↔ kIndicator hTmax sol j = false := by
        rw [kIndicator_eq_false_iff_eq_zero (hbin.x j.1 ⟨0, hTmax⟩)]
        have hconst := alphaIndicator_eq_true_iff.mp hα
        exact ⟨fun hall ↦ hall ⟨0, hTmax⟩, fun h0 t ↦ (hconst t).trans h0⟩
      rw [hk_iff]
      cases hβ : betaIndicator sol j <;> cases hk : kIndicator hTmax sol j <;>
        simp [hα, hβ, hk, hd0, hd1]

/-- Control-constraint characterization: given any `LLP^{Tmax}(dHat)`-feasible solution `sol` under
a valid control `dHat`, `sol` satisfies `IsLLPCtrlConstraints N d sol` for a valid control `d` if
and only if `attractorCharFn hTmax sol j d = 0` for every controllable gene `j`. -/
theorem attractor_characterization_ctrl {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    {dHat d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hdHat : IsControl dHat) (hfeas : IsLLPFeasible N Tmax dHat sol) (hd : IsControl d) :
    IsLLPCtrlConstraints N d sol ↔ ∀ j, attractorCharFn hTmax sol j d = 0 := by
  rw [isLLPCtrlConstraints_iff]
  have hsplit : ((∀ j t, sol.x j.1 t ≤ 1 - d j false ∧ d j true ≤ sol.x j.1 t) ∧
      (∀ j c (hc : c ∈ N.posClauses j.1) t, sol.x j.1 t ≤
        sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc +
          (d j false + d j true)) ∧
      (∀ j t, 1 - (∑ c ∈ (N.posClauses j.1).attach,
        (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc)) -
        (d j false + d j true) ≤ sol.x j.1 t)) ↔
      ∀ j, ((∀ t, sol.x j.1 t ≤ 1 - d j false ∧ d j true ≤ sol.x j.1 t) ∧
        (∀ c (hc : c ∈ N.posClauses j.1) t, sol.x j.1 t ≤
          sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc +
            (d j false + d j true)) ∧
        (∀ t, 1 - (∑ c ∈ (N.posClauses j.1).attach,
          (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc)) -
          (d j false + d j true) ≤ sol.x j.1 t)) :=
    ⟨fun ⟨h1, h2, h3⟩ j ↦ ⟨h1 j, h2 j, h3 j⟩,
      fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2.1, fun j ↦ (h j).2.2⟩⟩
  rw [hsplit]
  refine forall_congr' fun j ↦ isLLPCtrlConstraints_gene_iff_attractorCharFn hTmax
    hfeas.isBinary j (alphaIndicator_or_betaIndicator_of_isLLPFeasible hTmax hdHat hfeas j) hd

/-- Characterization of feasible controls for a synchronous attractor: given a feasible solution
`sol` of the `T`-th
decomposed subproblem under valid control `dHat`, `sol` remains feasible for the `T`-th
subproblem under another valid control `d` if and only if `attractorCharFn hTmax sol j d = 0` for
every controllable gene `j`. -/
theorem attractor_characterization {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {T : Fin Tmax} {dHat d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hdHat : IsControl dHat) (hfeas : IsSubproblemFeasible N Tmax dHat T sol) (hd : IsControl d) :
    IsSubproblemFeasible N Tmax d T sol ↔
      ∀ j, attractorCharFn (Nat.zero_lt_of_lt T.isLt) sol j d = 0 := by
  have hbase : IsLLPBaseConstraints N sol := hfeas.1.base
  have hw : sol.w T = 1 := hfeas.2
  rw [isSubproblemFeasible_iff, isLLPFeasible_iff,
    attractor_characterization_ctrl (Nat.zero_lt_of_lt T.isLt) hdHat hfeas.1 hd]
  exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, hbase⟩, hw⟩⟩

private lemma restrictLLPVars_extendLLPVars_eq {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (T : Fin Tmax) {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol₀ : LLPVars N (T.val + 1)}
    (hfeas₀ : IsSubproblemFeasible N (T.val + 1) dHat (Fin.last T.val) sol₀) :
    restrictLLPVars T (extendLLPVars T sol₀) = sol₀ := by
  have hbin₀ := hfeas₀.1.isBinary
  have hsum : ∑ s : Fin (T.val + 1), sol₀.w s = 1 := hfeas₀.1.base.2.2.2.2.2.1
  have hw_last : sol₀.w (Fin.last T.val) = 1 := hfeas₀.2
  have hw_zero : ∀ s ≠ Fin.last T.val, sol₀.w s = 0 := by
    intro s hs
    have herase : ∑ r ∈ Finset.univ.erase (Fin.last T.val), sol₀.w r = 0 := by
      linarith [Finset.add_sum_erase Finset.univ sol₀.w (Finset.mem_univ (Fin.last T.val))]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ (hbin₀.w r).nonneg).mp herase s
      (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
  refine LLPVars.ext (funext fun i ↦ funext fun s ↦ ?_) (funext fun c ↦ funext fun k ↦ ?_)
      (funext fun s ↦ ?_) ?_
  · rw [restrictLLPVars_x, extendLLPVars_x]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt s.isLt)
  · rw [restrictLLPVars_y]
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · have hk_eq : (⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ T.isLt)⟩ :
          Fin (Tmax + 1)) = 0 := Fin.ext hk0
      rw [hk_eq, extendLLPVars_y_zero]
      congr 1; exact Fin.ext hk0.symm
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hm_lt : m < T.val + 1 := by omega
      have hk_eq : (⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ T.isLt)⟩ :
          Fin (Tmax + 1)) =
          (⟨m, Nat.lt_of_lt_of_le hm_lt T.isLt⟩ : Fin Tmax).succ := Fin.ext (by simp [hm])
      rw [hk_eq, extendLLPVars_y_succ]
      congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt hm_lt, hm])
  · rw [restrictLLPVars_w, extendLLPVars_w]
    by_cases hs : s = Fin.last T.val
    · have hTs : (⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩ : Fin Tmax) = T :=
        Fin.ext (by subst hs; simp)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hTs h), hs, hw_last]
    · have hTs : (⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩ : Fin Tmax) ≠ T := fun heq ↦
        hs (Fin.ext (by simpa using congrArg Fin.val heq))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hTs), hw_zero s hs]
  · rw [restrictLLPVars_p, extendLLPVars_p]

/-- Horizon-`(T + 1)` attractor characterization via periodic extension `extendLLPVars`:
given a feasible solution `sol₀` of the horizon-`(T + 1)` subproblem under valid control `dHat`,
`sol₀` remains feasible under valid control `d` if and only if the `Tmax`-horizon characterization
holds on `extendLLPVars T sol₀`. -/
theorem attractor_characterization_horizon {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (T : Fin Tmax) {dHat d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    {sol₀ : LLPVars N (T.val + 1)} (hdHat : IsControl dHat)
    (hfeas₀ : IsSubproblemFeasible N (T.val + 1) dHat (Fin.last T.val) sol₀) (hd : IsControl d) :
    IsSubproblemFeasible N (T.val + 1) d (Fin.last T.val) sol₀ ↔
      ∀ j, attractorCharFn (Nat.zero_lt_of_lt T.isLt) (extendLLPVars T sol₀) j d = 0 := by
  rw [← attractor_characterization hdHat (isSubproblemFeasible_extendLLPVars T hfeas₀) hd]
  refine ⟨fun h ↦ isSubproblemFeasible_extendLLPVars T h, fun h ↦ ?_⟩
  have hres := isSubproblemFeasible_restrictLLPVars h
  rwa [restrictLLPVars_extendLLPVars_eq T hfeas₀] at hres

end AttractorCharacterization

end Papers.arxiv_2604_01018
