module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Salazar, Abraham Duarte, Mauricio G.
   C. Resende, J. Manuel Colmenar, "Metaheuristic algorithms for the induced P-median problem
   with upgrades", arXiv:2602.16170v1, https://arxiv.org/abs/2602.16170v1, DOI:
   https://doi.org/10.1016/j.knosys.2026.115579. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16170.Subproblem
public import Papers.arxiv_2602_16170.SwapNeighborhood

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Induced *p*-Median Problem with Upgrades: Constructive Heuristics (Algorithms 3 and 4)

This module formalizes Section 4.2 (`\label{sub:KHAlgo}`, Algorithm 3) and Section 4.3.1
(`\label{alg:build}`, Algorithm 4) of Sergio Salazar, Abraham Duarte, Mauricio G. C. Resende, and
J. Manuel Colmenar, *Metaheuristic algorithms for the induced $p$-median problem with upgrades*
(`IpMU.tex`, arXiv:2602.16170v1):

1. **Algorithm 3 — Kuehn–Hamburger Heuristic**:
   - `khStepLiteral` and `exists_khStepLiteral_choice` model literal Step 3 of Algorithm 3
     (`\arg\min_{i \in V} \mathcal{F}(S \cup \{i\})`), minimizing over all vertices `V` rather
     than unselected vertices `V \setminus S`.
   - `khStep` repairs the candidate pool to `Finset.univ \ S`, with cardinality growth
     (`khStep_card`), saturation (`khStep_of_card_ge`), and greedy step optimality
     (`khStep_obj_le`).
   - `khHeuristic` iterates `khStep` `p` times from `∅`, with base and inductive recurrences
     (`khHeuristic_zero`, `khHeuristic_succ`) and cardinality guarantees (`khHeuristic_card`
     attaining `min p (Fintype.card V)`, and `khHeuristic_card_eq` attaining `p` when
     `p ≤ Fintype.card V`).
2. **Algorithm 4 — GRASP Construction Phase**:
   - `rclThreshold` computes `\mu = f_{max} + \alpha (f_{min} - f_{max})` over the remaining
     candidate pool `CL = Finset.univ \ S`.
   - `rclSet` forms `RCL = {i ∈ Finset.univ \ S | f (insert i S) ≤ rclThreshold V f S α}`, with
     membership characterization (`mem_rclSet_iff`), candidate-pool inclusion
     (`rclSet_subset_sdiff`), nonemptiness for `S.card < Fintype.card V` and `α ≤ 1`
     (`rclSet_nonempty`), antitonicity in `α` (`rclSet_antitone_alpha`), and endpoint identities
     at `α = 0` (`rclSet_zero`, purely random phase) and `α = 1` (`mem_rclSet_one_iff`, purely
     greedy phase).
   - `buildStep` and `buildRun` execute the randomized-greedy construction trajectory from `∅`,
     with step cardinality laws (`buildStep_card`, `buildStep_of_card_ge`), recurrences
     (`buildRun_zero`, `buildRun_succ`), and cardinality guarantees (`buildRun_card` attaining
     `min p (Fintype.card V)`, and `buildRun_card_eq` attaining `p` when `p ≤ Fintype.card V`).

## Main declarations

- `Papers.arxiv_2602_16170.khStepLiteral`,
  `Papers.arxiv_2602_16170.khStepLiteral_def`,
  `Papers.arxiv_2602_16170.exists_khStepLiteral_choice`,
  `Papers.arxiv_2602_16170.khStep`, `Papers.arxiv_2602_16170.khStep_def`,
  `Papers.arxiv_2602_16170.khStep_card`,
  `Papers.arxiv_2602_16170.khStep_of_card_ge`,
  `Papers.arxiv_2602_16170.khStep_obj_le`,
  `Papers.arxiv_2602_16170.khHeuristic`,
  `Papers.arxiv_2602_16170.khHeuristic_def`,
  `Papers.arxiv_2602_16170.khHeuristic_zero`,
  `Papers.arxiv_2602_16170.khHeuristic_succ`,
  `Papers.arxiv_2602_16170.khHeuristic_card`,
  `Papers.arxiv_2602_16170.khHeuristic_card_eq`.
- `Papers.arxiv_2602_16170.rclThreshold`,
  `Papers.arxiv_2602_16170.rclThreshold_def`,
  `Papers.arxiv_2602_16170.rclSet`, `Papers.arxiv_2602_16170.rclSet_def`,
  `Papers.arxiv_2602_16170.mem_rclSet_iff`,
  `Papers.arxiv_2602_16170.rclSet_subset_sdiff`,
  `Papers.arxiv_2602_16170.rclSet_nonempty`,
  `Papers.arxiv_2602_16170.rclSet_antitone_alpha`,
  `Papers.arxiv_2602_16170.rclSet_zero`,
  `Papers.arxiv_2602_16170.mem_rclSet_one_iff`,
  `Papers.arxiv_2602_16170.buildStep`, `Papers.arxiv_2602_16170.buildStep_def`,
  `Papers.arxiv_2602_16170.buildStep_card`,
  `Papers.arxiv_2602_16170.buildStep_of_card_ge`,
  `Papers.arxiv_2602_16170.buildRun`,
  `Papers.arxiv_2602_16170.buildRun_zero`,
  `Papers.arxiv_2602_16170.buildRun_succ`,
  `Papers.arxiv_2602_16170.buildRun_card`,
  `Papers.arxiv_2602_16170.buildRun_card_eq`.

## Source correspondence

- `IpMU.tex` (`arXiv:2602.16170v1`):
  - Section 4.2, Algorithm 3 (`\label{alg:KH}`, lines 470–495):
    `khStepLiteral`, `exists_khStepLiteral_choice`, `khStep`, `khHeuristic`.
  - Section 4.3.1, Algorithm 4 (`\label{alg:build}`, lines 502–526):
    `rclThreshold`, `rclSet`, `buildStep`, `buildRun`.

## Formalization notes

- **Algorithm 3 candidate domain (`IpMU.tex:483`)**: Step 3 of Algorithm 3 writes
  `s \gets \arg\min_{i \in V} \mathcal{F}(S \cup \{i\})`, minimizing over all vertices `V` rather
  than unselected vertices `V \setminus S`. When an already selected median `s \in S` achieves a
  strictly lower objective than every `S \cup \{j\}` for `j \notin S`, literal `khStepLiteral`
  re-selects `s \in S` (`S \cup \{s\} = S`) and stalls at `|S| < p`, whereas `khStep` restricts
  the minimization to `Finset.univ \ S` and strictly increases `|S|` whenever `|S| < |V|`.
-/

@[expose] public section

namespace Papers.arxiv_2602_16170

/-! ### Algorithm 3: Kuehn–Hamburger heuristic -/

section KuehnHamburger

/-- Literal Step 3 of Algorithm 3: selects a minimizer `s ∈ Finset.univ` of `f (insert s S)` and
returns `insert s S` (or `S` if `V` is empty). -/
noncomputable def khStepLiteral (V : Type*) [Fintype V] (f : Finset V → ℝ) (S : Finset V) :
    Finset V := by
  classical
  exact if hV : (Finset.univ : Finset V).Nonempty then
    insert (Classical.choose
      (Finset.exists_min_image (Finset.univ : Finset V) (fun i ↦ f (insert i S)) hV)) S
  else S

/-- Definitional unfolding of `Papers.arxiv_2602_16170.khStepLiteral`. -/
lemma khStepLiteral_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (S : Finset V) :
    khStepLiteral V f S = (by
      classical
      exact if hV : (Finset.univ : Finset V).Nonempty then
        insert (Classical.choose
          (Finset.exists_min_image (Finset.univ : Finset V) (fun i ↦ f (insert i S)) hV)) S
      else S) := rfl

/-- When `Finset.univ` is nonempty, `khStepLiteral V f S` inserts a vertex `s : V` minimizing
`fun j ↦ f (insert j S)` over all of `V`. -/
theorem exists_khStepLiteral_choice {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset V → ℝ) (S : Finset V) (hV : (Finset.univ : Finset V).Nonempty) :
    ∃ s : V, khStepLiteral V f S = insert s S ∧ ∀ j : V, f (insert s S) ≤ f (insert j S) := by
  classical
  have hcongr : ∀ k : V, (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) k S) =
      insert k S := fun k ↦ by ext x; simp only [Finset.mem_insert]
  let g : V → ℝ := fun i ↦ f (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) i S)
  let s := Classical.choose (Finset.exists_min_image (Finset.univ : Finset V) g hV)
  have hspec := Classical.choose_spec (Finset.exists_min_image (Finset.univ : Finset V) g hV)
  refine ⟨s, ?_, ?_⟩
  · rw [khStepLiteral_def]; simp only [hV, ↓reduceDIte]; exact hcongr s
  · intro j; simpa only [s, g, hcongr] using hspec.2 j (Finset.mem_univ j)

/-- Repaired greedy step for Algorithm 3: selects a minimizer `s ∈ Finset.univ \ S` of
`f (insert s S)` whenever `Finset.univ \ S` is nonempty, and returns `S` otherwise. -/
noncomputable def khStep (V : Type*) [Fintype V] (f : Finset V → ℝ) (S : Finset V) : Finset V := by
  classical
  exact if hcl : (Finset.univ \ S).Nonempty then
    insert (Classical.choose
      (Finset.exists_min_image (Finset.univ \ S) (fun i ↦ f (insert i S)) hcl)) S
  else S

/-- Definitional unfolding of `Papers.arxiv_2602_16170.khStep`. -/
lemma khStep_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (S : Finset V) :
    khStep V f S = (by
      classical
      exact if hcl : (Finset.univ \ S).Nonempty then
        insert (Classical.choose
          (Finset.exists_min_image (Finset.univ \ S) (fun i ↦ f (insert i S)) hcl)) S
      else S) := rfl

private lemma sdiff_univ_nonempty_iff_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : (Finset.univ \ S).Nonempty ↔ S.card < Fintype.card V := by
  rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  omega

/-- When `S.card < Fintype.card V`, `khStep` increases the cardinality of `S` by `1`. -/
theorem khStep_card {V : Type*} [Fintype V] (f : Finset V → ℝ) {S : Finset V}
    (hS : S.card < Fintype.card V) : (khStep V f S).card = S.card + 1 := by
  classical
  have hcl : (Finset.univ \ S).Nonempty := (sdiff_univ_nonempty_iff_card_lt S).mpr hS
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (Finset.univ \ S) (fun i ↦ f (insert i S)) hcl)
  rw [khStep_def]; simp only [hcl, ↓reduceDIte]
  exact Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hspec.1).2

/-- Whenever `Fintype.card V ≤ S.card`, `khStep` leaves `S` unchanged. -/
theorem khStep_of_card_ge {V : Type*} [Fintype V] (f : Finset V → ℝ) {S : Finset V}
    (hS : Fintype.card V ≤ S.card) : khStep V f S = S := by
  classical
  have hnot : ¬ (Finset.univ \ S).Nonempty := by
    rw [sdiff_univ_nonempty_iff_card_lt]; exact not_lt_of_ge hS
  rw [khStep_def]; simp only [hnot, ↓reduceDIte]

/-- For every unselected vertex `i ∉ S`, `khStep V f S` attains objective at most `f (insert i S)`.
-/
theorem khStep_obj_le {V : Type*} [Fintype V] [DecidableEq V] (f : Finset V → ℝ) (S : Finset V) :
    ∀ i ∉ S, f (khStep V f S) ≤ f (insert i S) := by
  classical
  intro i hi
  have hcongr : ∀ k : V, (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) k S) =
      insert k S := fun k ↦ by ext x; simp only [Finset.mem_insert]
  have hsdiff : (@SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) Finset.univ S) =
      Finset.univ \ S := by ext x; simp only [Finset.mem_sdiff]
  have hcl : (@SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) Finset.univ
      S).Nonempty := by rw [hsdiff]; exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hspec := Classical.choose_spec
    (Finset.exists_min_image _ (fun j ↦ f (insert j S)) hcl)
  have hmem : i ∈ @SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) Finset.univ S :=
    hsdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
  rw [khStep_def]; simp only [hcl, ↓reduceDIte]
  simpa only [hcongr] using hspec.2 i hmem

/-- Repaired Kuehn–Hamburger heuristic: iterates `khStep V f` `p` times from `∅`. -/
noncomputable def khHeuristic (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) : Finset V :=
  (khStep V f)^[p] ∅

/-- Definitional unfolding of `Papers.arxiv_2602_16170.khHeuristic`. -/
lemma khHeuristic_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    khHeuristic V f p = (khStep V f)^[p] ∅ := rfl

/-- At `p = 0`, `Papers.arxiv_2602_16170.khHeuristic` returns `∅`. -/
@[simp, grind =]
theorem khHeuristic_zero (V : Type*) [Fintype V] (f : Finset V → ℝ) :
    khHeuristic V f 0 = ∅ := rfl

/-- One-step recurrence for `Papers.arxiv_2602_16170.khHeuristic`. -/
theorem khHeuristic_succ (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    khHeuristic V f (p + 1) = khStep V f (khHeuristic V f p) := by
  rw [khHeuristic_def, Function.iterate_succ_apply', khHeuristic_def]

/-- `khHeuristic V f p` selects `min p (Fintype.card V)` vertices. -/
theorem khHeuristic_card {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    (khHeuristic V f p).card = min p (Fintype.card V) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [khHeuristic_succ]
    by_cases hp : p < Fintype.card V
    · have hcard : (khHeuristic V f p).card < Fintype.card V := by
        rw [ih, min_eq_left hp.le]; exact hp
      rw [khStep_card f hcard, ih]; omega
    · have hcard : Fintype.card V ≤ (khHeuristic V f p).card := by
        rw [ih]; exact le_min (not_lt.mp hp) le_rfl
      rw [khStep_of_card_ge f hcard, ih]; omega

/-- When `p ≤ Fintype.card V`, `khHeuristic V f p` returns a subset of exact cardinality `p`. -/
theorem khHeuristic_card_eq {V : Type*} [Fintype V] (f : Finset V → ℝ) {p : ℕ}
    (hp : p ≤ Fintype.card V) : (khHeuristic V f p).card = p := by
  rw [khHeuristic_card, min_eq_left hp]

end KuehnHamburger

/-! ### Algorithm 4: GRASP construction phase -/

section GraspConstruction

/-- GRASP restricted candidate list threshold `\mu = f_{max} + \alpha (f_{min} - f_{max})` computed
over the candidate pool `CL = Finset.univ \ S` (or `0` when `CL` is empty). -/
noncomputable def rclThreshold (V : Type*) [Fintype V] (f : Finset V → ℝ) (S : Finset V)
    (α : ℝ) : ℝ := by
  classical
  let cl := (Finset.univ : Finset V) \ S
  exact if hcl : cl.Nonempty then
    let fmax := cl.sup' hcl (fun i ↦ f (insert i S))
    let fmin := cl.inf' hcl (fun i ↦ f (insert i S))
    fmax + α * (fmin - fmax)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2602_16170.rclThreshold`. -/
lemma rclThreshold_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (S : Finset V) (α : ℝ) :
    rclThreshold V f S α = (by
      classical
      let cl := (Finset.univ : Finset V) \ S
      exact if hcl : cl.Nonempty then
        let fmax := cl.sup' hcl (fun i ↦ f (insert i S))
        let fmin := cl.inf' hcl (fun i ↦ f (insert i S))
        fmax + α * (fmin - fmax)
      else 0) := rfl

/-- Restricted candidate list `RCL = {i ∈ Finset.univ \ S | f (insert i S) ≤ rclThreshold}`. -/
noncomputable def rclSet (V : Type*) [Fintype V] (f : Finset V → ℝ) (S : Finset V) (α : ℝ) :
    Finset V := by
  classical
  exact (Finset.univ \ S).filter (fun i ↦ f (insert i S) ≤ rclThreshold V f S α)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.rclSet`. -/
lemma rclSet_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (S : Finset V) (α : ℝ) :
    rclSet V f S α = (by
      classical
      exact (Finset.univ \ S).filter (fun i ↦ f (insert i S) ≤ rclThreshold V f S α)) := rfl

/-- Membership characterization for `Papers.arxiv_2602_16170.rclSet`. -/
@[simp, grind =]
theorem mem_rclSet_iff {V : Type*} [Fintype V] [DecidableEq V] {f : Finset V → ℝ}
    {S : Finset V} {α : ℝ} {i : V} :
    i ∈ rclSet V f S α ↔ i ∉ S ∧ f (insert i S) ≤ rclThreshold V f S α := by
  classical
  rw [rclSet_def]
  have hcongr : (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) i S) =
      insert i S := by ext x; simp only [Finset.mem_insert]
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, hcongr]

/-- Every element of `rclSet V f S α` belongs to the remaining candidate pool `Finset.univ \ S`. -/
theorem rclSet_subset_sdiff {V : Type*} [Fintype V] [DecidableEq V] (f : Finset V → ℝ)
    (S : Finset V) (α : ℝ) : rclSet V f S α ⊆ Finset.univ \ S := fun i hi ↦
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (mem_rclSet_iff.mp hi).1⟩

/-- For `S.card < Fintype.card V` and `α ≤ 1`, `rclSet V f S α` is nonempty. -/
theorem rclSet_nonempty {V : Type*} [Fintype V] (f : Finset V → ℝ) {S : Finset V} {α : ℝ}
    (hS : S.card < Fintype.card V) (hα1 : α ≤ 1) :
    (rclSet V f S α).Nonempty := by
  classical
  have hcl : ((Finset.univ : Finset V) \ S).Nonempty :=
    (sdiff_univ_nonempty_iff_card_lt S).mpr hS
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hcl (fun i ↦ f (insert i S))
  have hle_max : f (insert i₀ S) ≤ (Finset.univ \ S).sup' hcl (fun i ↦ f (insert i S)) :=
    Finset.le_sup' (fun i ↦ f (insert i S)) hi₀_mem
  have hthresh : f (insert i₀ S) ≤ rclThreshold V f S α := by
    rw [rclThreshold_def]; dsimp only; simp only [hcl, ↓reduceDIte, ← hi₀_eq]; nlinarith
  exact ⟨i₀, mem_rclSet_iff.mpr ⟨(Finset.mem_sdiff.mp hi₀_mem).2, hthresh⟩⟩

/-- Increasing greediness parameter `α` shrinks the restricted candidate list
(`rclSet V f S α₂ ⊆ rclSet V f S α₁` for `α₁ ≤ α₂`). -/
theorem rclSet_antitone_alpha {V : Type*} [Fintype V] (f : Finset V → ℝ) (S : Finset V)
    {α₁ α₂ : ℝ} (h12 : α₁ ≤ α₂) :
    rclSet V f S α₂ ⊆ rclSet V f S α₁ := by
  classical
  intro i hi
  rw [mem_rclSet_iff] at hi ⊢
  refine ⟨hi.1, hi.2.trans ?_⟩
  have hcl : ((Finset.univ : Finset V) \ S).Nonempty :=
    ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi.1⟩⟩
  rw [rclThreshold_def, rclThreshold_def]; dsimp only; simp only [hcl, ↓reduceDIte]
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hcl (fun j ↦ f (insert j S))
  have hmin_le_max := hi₀_eq ▸ Finset.le_sup' (fun j ↦ f (insert j S)) hi₀_mem
  nlinarith

/-- At `α = 0` (purely random phase), `rclSet` equals the entire remaining candidate pool
`Finset.univ \ S`. -/
@[simp]
theorem rclSet_zero {V : Type*} [Fintype V] [DecidableEq V] (f : Finset V → ℝ) (S : Finset V) :
    rclSet V f S 0 = Finset.univ \ S := by
  classical
  ext i
  rw [mem_rclSet_iff, Finset.mem_sdiff]
  refine ⟨fun ⟨hi, _⟩ ↦ ⟨Finset.mem_univ i, hi⟩, fun ⟨_, hi⟩ ↦ ⟨hi, ?_⟩⟩
  have hcongr : ∀ k : V, (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) k S) =
      insert k S := fun k ↦ by ext x; simp only [Finset.mem_insert]
  have hsdiff : (@SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) Finset.univ S) =
      Finset.univ \ S := by ext x; simp only [Finset.mem_sdiff]
  have hcl : (@SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) Finset.univ
      S).Nonempty := by rw [hsdiff]; exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  rw [rclThreshold_def]; dsimp only; simp only [hcl, ↓reduceDIte, zero_mul, add_zero]
  have hmem : i ∈ @SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) Finset.univ S :=
    hsdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
  simpa only [hcongr] using Finset.le_sup' (fun j ↦ f (insert j S)) hmem

/-- At `α = 1` (purely greedy phase), `rclSet` consists precisely of the unselected candidates
minimizing `f (insert i S)`. -/
theorem mem_rclSet_one_iff {V : Type*} [Fintype V] [DecidableEq V] {f : Finset V → ℝ}
    {S : Finset V} (hS : S.card < Fintype.card V) {i : V} :
    i ∈ rclSet V f S 1 ↔ i ∉ S ∧ ∀ j ∉ S, f (insert i S) ≤ f (insert j S) := by
  classical
  have hcl : ((Finset.univ : Finset V) \ S).Nonempty :=
    (sdiff_univ_nonempty_iff_card_lt S).mpr hS
  have hcongr : ∀ k : V, (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) k S) =
      insert k S := fun k ↦ by ext x; simp only [Finset.mem_insert]
  have hsdiff : (@SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) Finset.univ S) =
      Finset.univ \ S := by ext x; simp only [Finset.mem_sdiff]
  have hcl' : (@SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) Finset.univ
      S).Nonempty := hsdiff ▸ hcl
  have hthresh : rclThreshold V f S 1 = (Finset.univ \ S).inf' hcl (fun j ↦ f (insert j S)) := by
    rw [rclThreshold_def]; dsimp only; simp only [hcl', ↓reduceDIte, one_mul, add_sub_cancel]
    refine le_antisymm ?_ ?_
    · apply Finset.le_inf'
      intro j hj
      rw [← hcongr j]
      exact Finset.inf'_le _ (hsdiff.symm ▸ hj)
    · apply Finset.le_inf'
      intro j hj
      rw [hcongr j]
      exact Finset.inf'_le _ (hsdiff ▸ hj)
  rw [mem_rclSet_iff, hthresh, Finset.le_inf'_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h j hj ↦ h j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩),
     fun h j hj ↦ h j (Finset.mem_sdiff.mp hj).2⟩

/-- Single step of Algorithm 4 (`\mathtt{Build}(\alpha)`): selects `pick (rclSet V f S α)` if it
belongs to `rclSet V f S α`, otherwise a canonical witness in `rclSet V f S α`, and inserts it
into `S` (returning `S` unchanged when `rclSet` is empty). -/
noncomputable def buildStep (V : Type*) [Fintype V] (f : Finset V → ℝ) (α : ℝ)
    (pick : Finset V → V) (S : Finset V) : Finset V := by
  classical
  let rcl := rclSet V f S α
  exact if hrcl : rcl.Nonempty then
    let s := if pick rcl ∈ rcl then pick rcl else Classical.choose hrcl
    insert s S
  else S

/-- Definitional unfolding of `Papers.arxiv_2602_16170.buildStep`. -/
lemma buildStep_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (α : ℝ) (pick : Finset V → V)
    (S : Finset V) :
    buildStep V f α pick S = (by
      classical
      let rcl := rclSet V f S α
      exact if hrcl : rcl.Nonempty then
        let s := if pick rcl ∈ rcl then pick rcl else Classical.choose hrcl
        insert s S
      else S) := rfl

/-- When `S.card < Fintype.card V` and `α ≤ 1`, `buildStep` increases the cardinality of `S`
by `1`. -/
theorem buildStep_card {V : Type*} [Fintype V] (f : Finset V → ℝ) {α : ℝ}
    (pick : Finset V → V) {S : Finset V} (hS : S.card < Fintype.card V)
    (hα1 : α ≤ 1) : (buildStep V f α pick S).card = S.card + 1 := by
  classical
  have hrcl : (rclSet V f S α).Nonempty := rclSet_nonempty f hS hα1
  rw [buildStep_def]; dsimp only; simp only [hrcl, ↓reduceDIte]
  split_ifs with hp
  · exact Finset.card_insert_of_notMem (mem_rclSet_iff.mp hp).1
  · exact Finset.card_insert_of_notMem (mem_rclSet_iff.mp (Classical.choose_spec hrcl)).1

/-- Whenever `Fintype.card V ≤ S.card`, `buildStep` leaves `S` unchanged. -/
theorem buildStep_of_card_ge {V : Type*} [Fintype V] (f : Finset V → ℝ) (α : ℝ)
    (pick : Finset V → V) {S : Finset V} (hS : Fintype.card V ≤ S.card) :
    buildStep V f α pick S = S := by
  classical
  have hnot : ¬ (rclSet V f S α).Nonempty := fun ⟨i, hi⟩ ↦
    not_lt_of_ge hS ((sdiff_univ_nonempty_iff_card_lt S).mp ⟨i, rclSet_subset_sdiff f S α hi⟩)
  rw [buildStep_def]; dsimp only; simp only [hnot, ↓reduceDIte]

/-- Trajectory of Algorithm 4 (`\mathtt{Build}(\alpha)`): starting from `∅`, executes `p`
randomized-greedy `buildStep` insertions guided by `pick`. -/
noncomputable def buildRun (V : Type*) [Fintype V] (f : Finset V → ℝ) (α : ℝ)
    (pick : ℕ → Finset V → V) : ℕ → Finset V
  | 0 => ∅
  | k + 1 => buildStep V f α (pick k) (buildRun V f α pick k)

/-- At step `0`, `Papers.arxiv_2602_16170.buildRun` returns `∅`. -/
@[simp, grind =]
theorem buildRun_zero (V : Type*) [Fintype V] (f : Finset V → ℝ) (α : ℝ)
    (pick : ℕ → Finset V → V) : buildRun V f α pick 0 = ∅ := rfl

/-- One-step recurrence for `Papers.arxiv_2602_16170.buildRun`. -/
theorem buildRun_succ (V : Type*) [Fintype V] (f : Finset V → ℝ) (α : ℝ)
    (pick : ℕ → Finset V → V) (k : ℕ) :
    buildRun V f α pick (k + 1) = buildStep V f α (pick k) (buildRun V f α pick k) := rfl

/-- For `α ≤ 1`, `buildRun V f α pick p` constructs a subset of cardinality
`min p (Fintype.card V)`. -/
theorem buildRun_card {V : Type*} [Fintype V] (f : Finset V → ℝ) {α : ℝ}
    (hα1 : α ≤ 1) (pick : ℕ → Finset V → V) (p : ℕ) :
    (buildRun V f α pick p).card = min p (Fintype.card V) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [buildRun_succ]
    by_cases hp : p < Fintype.card V
    · have hcard : (buildRun V f α pick p).card < Fintype.card V := by
        rw [ih, min_eq_left hp.le]; exact hp
      rw [buildStep_card f (pick p) hcard hα1, ih]; omega
    · have hcard : Fintype.card V ≤ (buildRun V f α pick p).card := by
        rw [ih]; exact le_min (not_lt.mp hp) le_rfl
      rw [buildStep_of_card_ge f α (pick p) hcard, ih]; omega

/-- For `α ≤ 1` and `p ≤ Fintype.card V`, `buildRun V f α pick p` returns a subset of exact
cardinality `p`. -/
theorem buildRun_card_eq {V : Type*} [Fintype V] (f : Finset V → ℝ) {α : ℝ}
    (hα1 : α ≤ 1) (pick : ℕ → Finset V → V) {p : ℕ}
    (hp : p ≤ Fintype.card V) : (buildRun V f α pick p).card = p := by
  rw [buildRun_card f hα1 pick p, min_eq_left hp]

end GraspConstruction

end Papers.arxiv_2602_16170
