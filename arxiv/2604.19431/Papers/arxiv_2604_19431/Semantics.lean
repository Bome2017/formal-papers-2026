module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro G. Buda, Giuseppe Primiero,
   Leonardo Ceragioli, Melissa Antonelli, "Counting Worlds Branching Time Semantics for post-hoc
   Bias Mitigation in generative AI", arXiv:2604.19431, https://arxiv.org/abs/2604.19431.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19431.Paths
public import Papers.arxiv_2604_19431.Syntax
public import Papers.arxiv_2604_19431.Tree

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Semantics and Meta-Theorems of `CTLF`

This module formalizes Definition 7 (`def:prop_semantics`, `main.tex:308-339`) of
`arXiv:2604.19431` — the inductive satisfaction relations `ℳ, w ⊨ φ` for state formulas and
`ℳ, π ⊨ ψ` for path formulas — together with general semantic laws (threshold antitonicity,
denominator positivity, simplified modality characterizations, and exclusive-exhaustive atom
duality from `main.tex:163`).

## Main definitions

* `Papers.arxiv_2604_19431.StateSat`: satisfaction `ℳ, w ⊨_Σ φ` for state formulas.
* `Papers.arxiv_2604_19431.PathSat`: satisfaction `ℳ, π ⊨_Σ ψ` for path formulas.
* `Papers.arxiv_2604_19431.reSatSet`, `rfSatSet`, `rfOnPathSatSet`: filtered reachable sets
  `R_e^w(φ)`, `R_f^w(φ)`, and path-restricted `R_f^w(φ) ∩ π`.

## Main results

* `stateSat_wbox_mono`, `stateSat_bbox_mono`, `stateSat_sat_mono`, `stateSat_wnext_mono`,
  `pathSat_bstar_mono`, `pathSat_dagger_mono`: threshold antitonicity of all six modalities.
* `stateSat_sat_iff_div_length`, `stateSat_wbox_of_sat`, `stateSat_bbox_of_wbox`,
  `stateSat_bbox_congr_step`: structural relations among `□_q`, `■_q`, and `○_q`.
* `pathSat_bstar_iff_worlds`, `pathSat_dagger_iff_simplified`,
  `pathSat_dagger_one_of_complete`: exact characterizations of `▽_q` and `†_q`.
* `stateSat_neg_atom_iff_disj_other` and `sum_dist_eq_one_of_sigma`: exclusive-exhaustive
  event-space laws (`main.tex:163`).
-/

public section

namespace Papers.arxiv_2604_19431

/-- State-formula satisfaction `ℳ, w ⊨ φ` relative to a target distribution `μ`
(Definition 7, `main.tex:308-324`). Following the paper's worked examples (`main.tex:364-396`),
filtered sets test satisfaction at the bound world `w'`, and forward reachability in `▷_q` is
evaluated along the chosen `Σ`-compatible complete path `π`. -/
def StateSat {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat) :
    StateFormula Atom → World l n → Prop
  | .atom p => fun w ↦ p ∈ M.val w
  | .neg φ => fun w ↦ ¬ StateSat M μ φ w
  | .and φ₁ φ₂ => fun w ↦ StateSat M μ φ₁ w ∧ StateSat M μ φ₂ w
  | .or φ₁ φ₂ => fun w ↦ StateSat M μ φ₁ w ∨ StateSat M μ φ₂ w
  | .wbox q φ => fun w ↦
      (({w' : World l n | w' ∈ reSet w ∧ StateSat M μ φ w'}.ncard : ℚ) /
        ((reSet w).ncard : ℚ)) ≥ q.val
  | .bbox q φ => fun w ↦
      ∃ π ∈ sigmaCompletePaths M μ, ∃ w' ∈ levelWorlds l n w.step, w' ∈ π ∧
        (({u : World l n | u ∈ reSet w' ∧ StateSat M μ φ u}.ncard : ℚ) /
          ((reSet w').ncard : ℚ)) ≥ q.val
  | .sat q φ => fun w ↦
      ∃ π ∈ completePaths l n, w ∈ π ∧
        (({u : World l n | u ∈ reSet w ∧ StateSat M μ φ u}.ncard : ℚ) /
          (π.length : ℚ)) ≥ q.val
  | .wnext q φ => fun w ↦
      ∃ π ∈ sigmaCompletePaths M μ, ∃ w' : World l n,
        w'.step = w.step + 1 ∧ w ∈ π ∧ w' ∈ π ∧
        (({u : World l n | u ∈ rfOnPath w' π ∧ StateSat M μ φ u}.ncard : ℚ) /
          ((rfOnPath w' π).ncard : ℚ)) ≥ q.val

/-- Filtered backward reachable set `R_e^w(φ) = {w' ∈ R_e^w | ℳ, w' ⊨ φ}` (`main.tex:324`). -/
def reSatSet {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (w : World l n) (φ : StateFormula Atom) : Set (World l n) :=
  {w' | w' ∈ reSet w ∧ StateSat M μ φ w'}

/-- Tree-wide filtered forward reachable set `R_f^w(φ) = {w' ∈ R_f^w | ℳ, w' ⊨ φ}`
(`main.tex:302, 324`). -/
def rfSatSet {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (w : World l n) (φ : StateFormula Atom) : Set (World l n) :=
  {w' | w' ∈ rfSet w ∧ StateSat M μ φ w'}

/-- Path-restricted filtered forward reachable set `R_f^w(φ) ∩ π = {w' ∈ R_f^w ∩ π | ℳ, w' ⊨ φ}`
(`main.tex:370-374, 395`). -/
def rfOnPathSatSet {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (w : World l n) (π : Path l n) (φ : StateFormula Atom) : Set (World l n) :=
  {w' | w' ∈ rfOnPath w π ∧ StateSat M μ φ w'}

/-- Complete-path frequency predicate underlying `▽_q φ` (`main.tex:331`). -/
private def bstarHold {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (q : UnitRat) (φ : StateFormula Atom) (π : Path l n) : Prop :=
  π.IsComplete ∧ ((rfOnPathSatSet M μ π.head π φ).ncard : ℚ) / (π.length : ℚ) ≥ q.val

/-- Path-formula satisfaction `ℳ, π ⊨ ψ` relative to a target distribution `μ`
(Definition 7, `main.tex:329-338`). In `▽_q φ`, forward reachability from `π.head` is evaluated
along the complete path `π` (`main.tex:374`). -/
def PathSat {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat) :
    PathFormula Atom → Path l n → Prop
  | .bstar q φ => fun π ↦ bstarHold M μ q φ π
  | .dagger q φ => fun π ↦
      (∃ π' ∈ sigmaCompletePaths M μ,
        π.Subpath π' ∧ ∃ q' : UnitRat, bstarHold M μ q' φ π') ∧
        ((sigmaPathsFrom M μ π.last).ncard : ℚ) / ((pathsFrom l n π.last).ncard : ℚ) ≥ q.val

/-- Semantic clause for atomic formulas (`main.tex:311`). -/
theorem stateSat_atom_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (p : Atom) (w : World l n) :
    StateSat M μ (.atom p) w ↔ p ∈ M.val w := by rfl

/-- Semantic clause for negation (`main.tex:312`). -/
theorem stateSat_neg_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (φ : StateFormula Atom) (w : World l n) :
    StateSat M μ (.neg φ) w ↔ ¬ StateSat M μ φ w := by rfl

/-- Semantic clause for conjunction (`main.tex:313`). -/
theorem stateSat_and_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (φ₁ φ₂ : StateFormula Atom) (w : World l n) :
    StateSat M μ (.and φ₁ φ₂) w ↔ StateSat M μ φ₁ w ∧ StateSat M μ φ₂ w := by rfl

/-- Semantic clause for disjunction (`main.tex:314`). -/
theorem stateSat_or_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (φ₁ φ₂ : StateFormula Atom) (w : World l n) :
    StateSat M μ (.or φ₁ φ₂) w ↔ StateSat M μ φ₁ w ∨ StateSat M μ φ₂ w := by rfl

/-- Semantic clause for `□_q φ` (`main.tex:315`). -/
theorem stateSat_wbox_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (q : UnitRat) (φ : StateFormula Atom) (w : World l n) :
    StateSat M μ (.wbox q φ) w ↔
      ((reSatSet M μ w φ).ncard : ℚ) / ((reSet w).ncard : ℚ) ≥ q.val := by rfl

/-- Semantic clause for `■_q φ` (`main.tex:316-318`). -/
theorem stateSat_bbox_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (q : UnitRat) (φ : StateFormula Atom) (w : World l n) :
    StateSat M μ (.bbox q φ) w ↔
      ∃ π ∈ sigmaCompletePaths M μ, ∃ w' ∈ levelWorlds l n w.step, w' ∈ π ∧
        ((reSatSet M μ w' φ).ncard : ℚ) / ((reSet w').ncard : ℚ) ≥ q.val := by rfl

/-- Semantic clause for `○_q φ` (`main.tex:319-320`). -/
theorem stateSat_sat_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (q : UnitRat) (φ : StateFormula Atom) (w : World l n) :
    StateSat M μ (.sat q φ) w ↔
      ∃ π ∈ completePaths l n, w ∈ π ∧
        ((reSatSet M μ w φ).ncard : ℚ) / (π.length : ℚ) ≥ q.val := by rfl

/-- Semantic clause for `▷_q φ` (`main.tex:321-322`). -/
theorem stateSat_wnext_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (q : UnitRat) (φ : StateFormula Atom) (w : World l n) :
    StateSat M μ (.wnext q φ) w ↔
      ∃ π ∈ sigmaCompletePaths M μ, ∃ w' : World l n,
        w'.step = w.step + 1 ∧ w ∈ π ∧ w' ∈ π ∧
        ((rfOnPathSatSet M μ w' π φ).ncard : ℚ) / ((rfOnPath w' π).ncard : ℚ) ≥ q.val := by rfl

/-- Semantic clause for `▽_q φ` (`main.tex:331`). -/
theorem pathSat_bstar_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (q : UnitRat) (φ : StateFormula Atom) (π : Path l n) :
    PathSat M μ (.bstar q φ) π ↔
      π.IsComplete ∧
        ((rfOnPathSatSet M μ π.head π φ).ncard : ℚ) / (π.length : ℚ) ≥ q.val := by rfl

/-- Semantic clause for `†_q φ` (`main.tex:335-337`). -/
theorem pathSat_dagger_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (q : UnitRat) (φ : StateFormula Atom) (π : Path l n) :
    PathSat M μ (.dagger q φ) π ↔
      (∃ π' ∈ sigmaCompletePaths M μ,
        π.Subpath π' ∧ ∃ q' : UnitRat, PathSat M μ (.bstar q' φ) π') ∧
        ((sigmaPathsFrom M μ π.last).ncard : ℚ) / ((pathsFrom l n π.last).ncard : ℚ) ≥ q.val := by
  rfl

/-- Membership characterization of `reSatSet`. -/
theorem mem_reSatSet_iff {l n : ℕ} {Atom : Type*} {M : Model l n Atom} {μ : Atom → UnitRat}
    {w u : World l n} {φ : StateFormula Atom} :
    u ∈ reSatSet M μ w φ ↔ u ∈ reSet w ∧ StateSat M μ φ u := by rfl

/-- Membership characterization of `rfSatSet`. -/
theorem mem_rfSatSet_iff {l n : ℕ} {Atom : Type*} {M : Model l n Atom} {μ : Atom → UnitRat}
    {w u : World l n} {φ : StateFormula Atom} :
    u ∈ rfSatSet M μ w φ ↔ u ∈ rfSet w ∧ StateSat M μ φ u := by rfl

/-- Membership characterization of `rfOnPathSatSet`. -/
theorem mem_rfOnPathSatSet_iff {l n : ℕ} {Atom : Type*} {M : Model l n Atom} {μ : Atom → UnitRat}
    {w u : World l n} {π : Path l n} {φ : StateFormula Atom} :
    u ∈ rfOnPathSatSet M μ w π φ ↔ u ∈ rfOnPath w π ∧ StateSat M μ φ u := by rfl

/-- Semantics of finite disjunction `StateFormula.disj`. -/
theorem stateSat_disj_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (w : World l n) :
    ∀ (fs : List (StateFormula Atom)) (hne : fs ≠ []),
      StateSat M μ (StateFormula.disj fs hne) w ↔ ∃ φ ∈ fs, StateSat M μ φ w := by
  intro fs
  induction fs with
  | nil => intro hne; exact (hne rfl).elim
  | cons φ rest ih =>
    intro hne
    cases rest with
    | nil =>
      simp only [StateFormula.disj_singleton, List.mem_singleton, exists_eq_left]
    | cons ψ tail =>
      rw [StateFormula.disj_cons_cons, stateSat_or_iff, ih (List.cons_ne_nil _ _)]
      simp only [List.mem_cons, exists_eq_or_imp]

/-! ### Denominator Positivity and Ratio Bounds -/

/-- The denominator `|R_e^w|` in `□_q` and `■_q` is always strictly positive. -/
theorem reSet_ncard_pos {l n : ℕ} (w : World l n) : 0 < ((reSet w).ncard : ℚ) := by
  rw [ncard_reSet]
  exact Nat.cast_pos.mpr w.step_pos

/-- The denominator `|R_f^{w'} ∩ π|` in `▷_q` is always strictly positive when `w' ∈ π`. -/
theorem rfOnPath_ncard_pos {l n : ℕ} {w' : World l n} {π : Path l n} (hw' : w' ∈ π) :
    0 < ((rfOnPath w' π).ncard : ℚ) := by
  rw [ncard_rfOnPath hw']
  exact Nat.cast_pos.mpr (Nat.succ_pos _)

/-- The denominator `|Π^{[j.z]}|` in `†_q` is always strictly positive. -/
theorem pathsFrom_ncard_pos {l n : ℕ} (w : World l n) :
    0 < ((pathsFrom l n w).ncard : ℚ) := by
  rw [ncard_pathsFrom]
  exact Nat.cast_pos.mpr (pow_pos w.outcomes_pos _)

/-- `R_e^w(φ) ⊆ R_e^w`. -/
theorem reSatSet_subset_reSet {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (w : World l n) (φ : StateFormula Atom) :
    reSatSet M μ w φ ⊆ reSet w :=
  fun _ h ↦ h.1

/-- The counting ratio in `□_q` lies in `[0, 1]`. -/
theorem wbox_ratio_le_one {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (w : World l n) (φ : StateFormula Atom) :
    ((reSatSet M μ w φ).ncard : ℚ) / ((reSet w).ncard : ℚ) ≤ 1 := by
  rw [div_le_one (reSet_ncard_pos w)]
  exact_mod_cast Set.ncard_le_ncard (reSatSet_subset_reSet M μ w φ) (Set.toFinite _)

/-- The completion-probability ratio in `†_q` lies in `[0, 1]`. -/
theorem dagger_ratio_le_one {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (w : World l n) :
    ((sigmaPathsFrom M μ w).ncard : ℚ) / ((pathsFrom l n w).ncard : ℚ) ≤ 1 := by
  rw [div_le_one (pathsFrom_ncard_pos w)]
  exact_mod_cast Set.ncard_le_ncard (sigmaPathsFrom_subset_pathsFrom M μ w) (Set.toFinite _)

/-! ### Threshold Antitonicity and Zero-Threshold Validity -/

/-- Threshold antitonicity for `□_q`. -/
theorem stateSat_wbox_mono {l n : ℕ} {Atom : Type*} {M : Model l n Atom} {μ : Atom → UnitRat}
    {q₁ q₂ : UnitRat} (hq : q₁.val ≤ q₂.val) {φ : StateFormula Atom} {w : World l n}
    (h : StateSat M μ (.wbox q₂ φ) w) :
    StateSat M μ (.wbox q₁ φ) w :=
  le_trans hq h

/-- Threshold antitonicity for `■_q`. -/
theorem stateSat_bbox_mono {l n : ℕ} {Atom : Type*} {M : Model l n Atom} {μ : Atom → UnitRat}
    {q₁ q₂ : UnitRat} (hq : q₁.val ≤ q₂.val) {φ : StateFormula Atom} {w : World l n}
    (h : StateSat M μ (.bbox q₂ φ) w) :
    StateSat M μ (.bbox q₁ φ) w := by
  rcases (stateSat_bbox_iff M μ q₂ φ w).mp h with ⟨π, hπ, w', hw'l, hw'π, hrat⟩
  exact (stateSat_bbox_iff M μ q₁ φ w).mpr ⟨π, hπ, w', hw'l, hw'π, le_trans hq hrat⟩

/-- Threshold antitonicity for `○_q`. -/
theorem stateSat_sat_mono {l n : ℕ} {Atom : Type*} {M : Model l n Atom} {μ : Atom → UnitRat}
    {q₁ q₂ : UnitRat} (hq : q₁.val ≤ q₂.val) {φ : StateFormula Atom} {w : World l n}
    (h : StateSat M μ (.sat q₂ φ) w) :
    StateSat M μ (.sat q₁ φ) w := by
  rcases (stateSat_sat_iff M μ q₂ φ w).mp h with ⟨π, hπ, hwπ, hrat⟩
  exact (stateSat_sat_iff M μ q₁ φ w).mpr ⟨π, hπ, hwπ, le_trans hq hrat⟩

/-- Threshold antitonicity for `▷_q`. -/
theorem stateSat_wnext_mono {l n : ℕ} {Atom : Type*} {M : Model l n Atom} {μ : Atom → UnitRat}
    {q₁ q₂ : UnitRat} (hq : q₁.val ≤ q₂.val) {φ : StateFormula Atom} {w : World l n}
    (h : StateSat M μ (.wnext q₂ φ) w) :
    StateSat M μ (.wnext q₁ φ) w := by
  rcases (stateSat_wnext_iff M μ q₂ φ w).mp h with ⟨π, hπ, w', hs, hwπ, hw'π, hrat⟩
  exact (stateSat_wnext_iff M μ q₁ φ w).mpr ⟨π, hπ, w', hs, hwπ, hw'π, le_trans hq hrat⟩

/-- Threshold antitonicity for `▽_q`. -/
theorem pathSat_bstar_mono {l n : ℕ} {Atom : Type*} {M : Model l n Atom} {μ : Atom → UnitRat}
    {q₁ q₂ : UnitRat} (hq : q₁.val ≤ q₂.val) {φ : StateFormula Atom} {π : Path l n}
    (h : PathSat M μ (.bstar q₂ φ) π) :
    PathSat M μ (.bstar q₁ φ) π := by
  rcases (pathSat_bstar_iff M μ q₂ φ π).mp h with ⟨hcomp, hrat⟩
  exact (pathSat_bstar_iff M μ q₁ φ π).mpr ⟨hcomp, le_trans hq hrat⟩

/-- Threshold antitonicity for `†_q`. -/
theorem pathSat_dagger_mono {l n : ℕ} {Atom : Type*} {M : Model l n Atom} {μ : Atom → UnitRat}
    {q₁ q₂ : UnitRat} (hq : q₁.val ≤ q₂.val) {φ : StateFormula Atom} {π : Path l n}
    (h : PathSat M μ (.dagger q₂ φ) π) :
    PathSat M μ (.dagger q₁ φ) π := by
  rcases (pathSat_dagger_iff M μ q₂ φ π).mp h with ⟨hext, hrat⟩
  exact (pathSat_dagger_iff M μ q₁ φ π).mpr ⟨hext, le_trans hq hrat⟩

/-- `□_0 φ` is valid at every world. -/
theorem stateSat_wbox_zero {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (φ : StateFormula Atom) (w : World l n) :
    StateSat M μ (.wbox UnitRat.zero φ) w := by
  rw [stateSat_wbox_iff, UnitRat.coe_zero]
  positivity

/-- `○_0 φ` is valid at every world. -/
theorem stateSat_sat_zero {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (φ : StateFormula Atom) (w : World l n) :
    StateSat M μ (.sat UnitRat.zero φ) w := by
  rw [stateSat_sat_iff, UnitRat.coe_zero]
  obtain ⟨π, hπ, hwπ⟩ := exists_completePath_mem w
  exact ⟨π, hπ, hwπ, by positivity⟩

/-- `▽_0 φ` holds on every complete path. -/
theorem pathSat_bstar_zero {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (φ : StateFormula Atom) {π : Path l n} (hcomp : π.IsComplete) :
    PathSat M μ (.bstar UnitRat.zero φ) π := by
  rw [pathSat_bstar_iff, UnitRat.coe_zero]
  exact ⟨hcomp, by positivity⟩

/-! ### Structural Characterizations and Inter-Modality Relations -/

/-- Exact simplified characterization of `○_q φ`: since every complete path has length `n` and
every world extends to a complete path, `w ⊨ ○_q φ ↔ |R_e^w(φ)| / n ≥ q`. -/
theorem stateSat_sat_iff_div_length {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) (q : UnitRat) (φ : StateFormula Atom) (w : World l n) :
    StateSat M μ (.sat q φ) w ↔ ((reSatSet M μ w φ).ncard : ℚ) / (n : ℚ) ≥ q.val := by
  rw [stateSat_sat_iff]
  constructor
  · rintro ⟨π, hπ, _, hrat⟩
    rw [Path.length_eq_of_isComplete (mem_completePaths_iff.mp hπ)] at hrat
    exact hrat
  · intro hrat
    obtain ⟨π, hπ, hwπ⟩ := exists_completePath_mem w
    refine ⟨π, hπ, hwπ, ?_⟩
    rw [Path.length_eq_of_isComplete (mem_completePaths_iff.mp hπ)]
    exact hrat

/-- Global quota satisfaction implies past-frequency satisfaction: `○_q φ → □_q φ`. -/
theorem stateSat_wbox_of_sat {l n : ℕ} {Atom : Type*} {M : Model l n Atom} {μ : Atom → UnitRat}
    {q : UnitRat} {φ : StateFormula Atom} {w : World l n}
    (h : StateSat M μ (.sat q φ) w) :
    StateSat M μ (.wbox q φ) w := by
  rw [stateSat_sat_iff_div_length] at h
  rw [stateSat_wbox_iff, ncard_reSet]
  have hstep_pos : (0 : ℚ) < (w.step : ℚ) := Nat.cast_pos.mpr w.step_pos
  have hle : (w.step : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr w.step_le
  exact le_trans h (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hstep_pos hle)

/-- On any world lying on a `Σ`-compatible complete path, `□_q φ → ■_q φ`. -/
theorem stateSat_bbox_of_wbox {l n : ℕ} {Atom : Type*} {M : Model l n Atom} {μ : Atom → UnitRat}
    {q : UnitRat} {φ : StateFormula Atom} {w : World l n} {π : Path l n}
    (hπ : π ∈ sigmaCompletePaths M μ) (hw : w ∈ π)
    (h : StateSat M μ (.wbox q φ) w) :
    StateSat M μ (.bbox q φ) w :=
  (stateSat_bbox_iff M μ q φ w).mpr ⟨π, hπ, w, mem_levelWorlds_iff.mpr rfl, hw, h⟩

/-- `■_q φ` depends only on the time step `i` of the world `w_{i.j}`. -/
theorem stateSat_bbox_congr_step {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) (q : UnitRat) (φ : StateFormula Atom) {w₁ w₂ : World l n}
    (hstep : w₁.step = w₂.step) :
    StateSat M μ (.bbox q φ) w₁ ↔ StateSat M μ (.bbox q φ) w₂ := by
  simp only [stateSat_bbox_iff, hstep]

/-- No leaf world satisfies `▷_q φ` (there is no next step `n + 1`). -/
theorem not_stateSat_wnext_of_leaf {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) (q : UnitRat) (φ : StateFormula Atom) {w : World l n}
    (hw : w ∈ leafWorlds l n) :
    ¬ StateSat M μ (.wnext q φ) w := by
  rw [stateSat_wnext_iff]
  rintro ⟨_, _, w', hs, _⟩
  have hwn : w.step = n := mem_leafWorlds_iff.mp hw
  have hw'n : w'.step ≤ n := w'.step_le
  omega

/-- Simplified world-set characterization of `▽_q φ`: on a complete path `π*`,
`π* ⊨ ▽_q φ ↔ |{u ∈ π* | ℳ, u ⊨ φ}| / n ≥ q`. -/
theorem pathSat_bstar_iff_worlds {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) (q : UnitRat) (φ : StateFormula Atom) (π : Path l n) :
    PathSat M μ (.bstar q φ) π ↔
      π.IsComplete ∧
        (({u : World l n | u ∈ π ∧ StateSat M μ φ u}.ncard : ℚ) / (n : ℚ)) ≥ q.val := by
  rw [pathSat_bstar_iff]
  refine and_congr_right fun hcomp ↦ ?_
  have hset : rfOnPathSatSet M μ π.head π φ = {u : World l n | u ∈ π ∧ StateSat M μ φ u} := by
    ext u
    simp only [rfOnPathSatSet, Set.mem_ofPred_eq, rfOnPath_head]
  rw [hset, Path.length_eq_of_isComplete hcomp]

/-- Every `Σ`-compatible complete path `π* ∈ Π*_Σ` satisfies `▽_{μ(p)} p` for every atom `p`. -/
theorem pathSat_bstar_atom_of_sigma {l n : ℕ} {Atom : Type*} {M : Model l n Atom}
    {μ : Atom → UnitRat} {π : Path l n} (hπ : π ∈ sigmaCompletePaths M μ) (p : Atom) :
    PathSat M μ (.bstar (μ p) (.atom p)) π := by
  obtain ⟨hcomp, hfreq⟩ := (mem_sigmaCompletePaths_iff M μ).mp hπ
  rw [pathSat_bstar_iff_worlds]
  refine ⟨hcomp, ?_⟩
  have hfp := hfreq p
  rw [Path.length_eq_of_isComplete hcomp] at hfp
  have hset : {u : World l n | u ∈ π ∧ StateSat M μ (.atom p) u} =
      {w : World l n | w ∈ π ∧ p ∈ M.val w} := rfl
  rw [hset, hfp]

/-- Simplified characterization of `†_q φ`: since `0 ∈ ℚ_{[0,1]}` witnesses `▽_0 φ` on any
complete path `π'`, `π ⊨ †_q φ` holds iff `π` extends to some `π' ∈ Π*_Σ` and
`|Π^{π.last}_Σ| / l^{n - π.last.step} ≥ q`. -/
theorem pathSat_dagger_iff_simplified {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) (q : UnitRat) (φ : StateFormula Atom) (π : Path l n) :
    PathSat M μ (.dagger q φ) π ↔
      (∃ π' ∈ sigmaCompletePaths M μ, π.Subpath π') ∧
        ((sigmaPathsFrom M μ π.last).ncard : ℚ) / ((l ^ (n - π.last.step) : ℕ) : ℚ) ≥ q.val := by
  rw [pathSat_dagger_iff, ncard_pathsFrom]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · rintro ⟨π', hπ', hsub, _⟩
    exact ⟨π', hπ', hsub⟩
  · rintro ⟨π', hπ', hsub⟩
    have hcomp' : π'.IsComplete := ((mem_sigmaCompletePaths_iff M μ).mp hπ').1
    exact ⟨π', hπ', hsub, UnitRat.zero, pathSat_bstar_zero M μ φ hcomp'⟩

/-- On a complete path `π*`, `π* ⊨ †_1 φ` holds if and only if `π* ∈ Π*_Σ`. -/
theorem pathSat_dagger_one_of_complete {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) (φ : StateFormula Atom) {π : Path l n} (hcomp : π.IsComplete) :
    PathSat M μ (.dagger UnitRat.one φ) π ↔ π ∈ sigmaCompletePaths M μ := by
  rw [pathSat_dagger_iff_simplified, UnitRat.coe_one]
  have hlast_leaf : π.last ∈ leafWorlds l n := (Path.isComplete_iff.mp hcomp).2
  have hlast_step : π.last.step = n := mem_leafWorlds_iff.mp hlast_leaf
  rw [hlast_step, Nat.sub_self, pow_zero, Nat.cast_one, div_one]
  constructor
  · rintro ⟨⟨π', hπ', hsub⟩, _⟩
    have hcomp' : π'.IsComplete := ((mem_sigmaCompletePaths_iff M μ).mp hπ').1
    have hlast_mem : π.last ∈ π' := Path.mem_of_subpath hsub π.last_mem
    have hrf_last : rf π.last π'.last := (Path.mem_of_isComplete_iff hcomp').mp hlast_mem
    have hlast_eq : π'.last = π.last := (rf_of_mem_leafWorlds_iff hlast_leaf).mp hrf_last
    have heq : π' = π :=
      (existsUnique_completePath_of_leaf hlast_leaf).unique ⟨hcomp', hlast_eq⟩ ⟨hcomp, rfl⟩
    rwa [← heq]
  · intro hπ
    refine ⟨⟨π, hπ, Path.subpath_refl π⟩, ?_⟩
    have hmem_leaf : pathBetween (rf_refl π.last) ∈ sigmaPathsFrom M μ π.last := by
      rw [mem_sigmaPathsFrom_iff, mem_pathsFrom_iff]
      refine ⟨⟨pathBetween_head _, ?_⟩, ?_⟩
      · rw [pathBetween_last]; exact hlast_leaf
      · rw [pathBetween_last]
        have heq : pathFromRoot π.last = π :=
          (existsUnique_completePath_of_leaf hlast_leaf).unique
            ⟨pathFromRoot_isComplete hlast_leaf, pathFromRoot_last π.last⟩ ⟨hcomp, rfl⟩
        rwa [heq]
    have hpos : 0 < (sigmaPathsFrom M μ π.last).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmem_leaf⟩
    exact_mod_cast hpos

/-! ### Exclusive-Exhaustive Event Spaces (`main.tex:163`) and Binary Complements -/

/-- In an exclusive-exhaustive model (`main.tex:163`), the negation of an atom `p` is equivalent
to the finite disjunction of all other atoms in the sample space. -/
theorem stateSat_neg_atom_iff_disj_other {l n : ℕ} {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    {M : Model l n Atom} (hee : M.IsExclusiveExhaustive) (μ : Atom → UnitRat) (p : Atom)
    (hne : ((Finset.univ.erase p).toList.map StateFormula.atom) ≠ []) (w : World l n) :
    StateSat M μ (.neg (.atom p)) w ↔
      StateSat M μ (StateFormula.disj ((Finset.univ.erase p).toList.map StateFormula.atom) hne)
        w := by
  rw [stateSat_neg_iff, stateSat_atom_iff, stateSat_disj_iff]
  obtain ⟨q, hq, huniq⟩ := (Model.isExclusiveExhaustive_iff M).mp hee w
  constructor
  · intro hnp
    have hqp : q ≠ p := fun heq ↦ hnp (heq ▸ hq)
    refine ⟨.atom q, ?_, hq⟩
    rw [List.mem_map]
    exact ⟨q, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩), rfl⟩
  · rintro ⟨φ, hmem, hsat⟩ hp
    rw [List.mem_map] at hmem
    obtain ⟨r, hr, rfl⟩ := hmem
    have hrne : r ≠ p := (Finset.mem_erase.mp (Finset.mem_toList.mp hr)).1
    have hrq : r = q := huniq r hsat
    have hpq : p = q := huniq p hp
    exact hrne (hrq.trans hpq.symm)

/-- In an exclusive-exhaustive model with finite `Atom`, any target distribution `μ` admitting at
least one `Σ`-compatible complete path has frequencies summing to `1`. -/
theorem sum_dist_eq_one_of_sigma {l n : ℕ} {Atom : Type*} [Fintype Atom]
    {M : Model l n Atom} (hee : M.IsExclusiveExhaustive) {μ : Atom → UnitRat}
    (hne : (sigmaCompletePaths M μ).Nonempty) :
    ∑ p : Atom, (μ p).val = 1 := by
  classical
  obtain ⟨π, hπ⟩ := hne
  obtain ⟨_, hfreq⟩ := (mem_sigmaCompletePaths_iff M μ).mp hπ
  have hlen_pos : (0 : ℚ) < (π.length : ℚ) := Nat.cast_pos.mpr π.length_pos
  have hsum_eq : ∑ p : Atom, (μ p).val =
      (∑ p : Atom, ({w : World l n | w ∈ π ∧ p ∈ M.val w}.ncard : ℚ)) / (π.length : ℚ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ ↦ (hfreq p).symm
  rw [hsum_eq, div_eq_one_iff_eq (ne_of_gt hlen_pos)]
  have hpart :
      ({w : World l n | w ∈ π}).toFinset =
        Finset.univ.biUnion (fun p : Atom ↦ ({w : World l n | w ∈ π ∧ p ∈ M.val w}).toFinset) := by
    ext w
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hw
      obtain ⟨p, hp, _⟩ := (Model.isExclusiveExhaustive_iff M).mp hee w
      exact ⟨p, hw, hp⟩
    · rintro ⟨_, hw, _⟩
      exact hw
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset Atom) : Set Atom)
        (fun p : Atom ↦ ({w : World l n | w ∈ π ∧ p ∈ M.val w}).toFinset) := by
    intro p₁ _ p₂ _ hne_p
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [Set.mem_toFinset] at hw₁ hw₂
    obtain ⟨_, _, huniq⟩ := (Model.isExclusiveExhaustive_iff M).mp hee w
    exact hne_p ((huniq p₁ hw₁.2).trans (huniq p₂ hw₂.2).symm)
  have hcard_nat :
      ∑ p : Atom, {w : World l n | w ∈ π ∧ p ∈ M.val w}.ncard = π.length := by
    have h1 := Finset.card_biUnion (s := Finset.univ)
      (t := fun p : Atom ↦ ({w : World l n | w ∈ π ∧ p ∈ M.val w}).toFinset) hdisj
    rw [← hpart] at h1
    have h2 : ({w : World l n | w ∈ π}).toFinset.card = π.length := by
      simpa only [Set.ncard_eq_toFinset_card'] using ncard_path_worlds π
    rw [h2] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun p _ ↦ Set.ncard_eq_toFinset_card' _
  exact_mod_cast hcard_nat

/-- The past-reachable sets satisfying `φ` and `¬φ` partition `R_e^w`, so their ratios sum to
`1`. -/
theorem wbox_ratio_add_neg {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (w : World l n) (φ : StateFormula Atom) :
    ((reSatSet M μ w φ).ncard : ℚ) / ((reSet w).ncard : ℚ) +
      ((reSatSet M μ w (.neg φ)).ncard : ℚ) / ((reSet w).ncard : ℚ) = 1 := by
  classical
  have hunion :
      (reSet w).toFinset = (reSatSet M μ w φ).toFinset ∪ (reSatSet M μ w (.neg φ)).toFinset := by
    ext u
    simp only [Set.mem_toFinset, Finset.mem_union]
    change u ∈ reSet w ↔ (u ∈ reSet w ∧ StateSat M μ φ u) ∨ (u ∈ reSet w ∧ ¬ StateSat M μ φ u)
    tauto
  have hdisj : Disjoint (reSatSet M μ w φ).toFinset (reSatSet M μ w (.neg φ)).toFinset := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [Set.mem_toFinset] at h1 h2
    exact h2.2 h1.2
  have hcard :
      (reSatSet M μ w φ).ncard + (reSatSet M μ w (.neg φ)).ncard = (reSet w).ncard := by
    simp only [Set.ncard_eq_toFinset_card']
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion]
  rw [← add_div]
  have hpos : ((reSet w).ncard : ℚ) ≠ 0 := ne_of_gt (reSet_ncard_pos w)
  rw [div_eq_one_iff_eq hpos]
  exact_mod_cast hcard

/-- Exact past frequency is captured by the conjunction `□_q φ ∧ □_{1-q} (¬φ)`. -/
theorem stateSat_wbox_and_neg_iff_exact {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) (q : UnitRat) (φ : StateFormula Atom) (w : World l n) :
    StateSat M μ (.and (.wbox q φ)
      (.wbox ⟨1 - q.val, by linarith [q.le_one], by linarith [q.nonneg]⟩ (.neg φ))) w ↔
      ((reSatSet M μ w φ).ncard : ℚ) / (w.step : ℚ) = q.val := by
  rw [stateSat_and_iff, stateSat_wbox_iff, stateSat_wbox_iff]
  have hsum := wbox_ratio_add_neg M μ w φ
  rw [ncard_reSet] at hsum ⊢
  constructor
  · rintro ⟨h1, h2⟩
    linarith
  · intro heq
    exact ⟨le_of_eq heq.symm, by linarith⟩

end Papers.arxiv_2604_19431
