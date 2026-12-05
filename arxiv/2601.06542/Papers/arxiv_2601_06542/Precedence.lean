module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Precedence Paths, Minimum Distance Bounds, and Shortest-Path Equivalence

Theory of directed precedence paths (`PrecPath`), longest intermediate processing times, minimum
distance function `MD(u, v)`, maximal minimal distance `MD*(j)`, equivalence with negated-weight
shortest paths (`Quiver.shortestPathDist` and `Quiver.IsConservativeWeight`),
predecessor/successor time-window pruning, makespan lower-bound cuts in the Logic-Based Benders
Decomposition (LBBD) master problem, and earliest-start sharpness.

## Main declarations

- **Precedence paths & acyclicity**: `Papers.arxiv_2601_06542.PrecPath`,
  `Papers.arxiv_2601_06542.PrecPath.intermediates`,
  `Papers.arxiv_2601_06542.PrecPath.intermediateTime`,
  `Papers.arxiv_2601_06542.PrecPath.vertices`, `Papers.arxiv_2601_06542.PrecPath.length`,
  `Papers.arxiv_2601_06542.PrecPath.comp`,
  `Papers.arxiv_2601_06542.PrecPath.intermediateTime_comp`,
  `Papers.arxiv_2601_06542.IsAncestor`, `Papers.arxiv_2601_06542.IsAcyclicPrec`,
  `Papers.arxiv_2601_06542.PrecPath.vertices_nodup`,
  `Papers.arxiv_2601_06542.PrecPath.intermediates_nodup`,
  `Papers.arxiv_2601_06542.PrecPath.intermediateTime_le_sum`, and
  `Papers.arxiv_2601_06542.bddAbove_intermediateTime_range`.
- **Minimal starting-time bounds**: `Papers.arxiv_2601_06542.SatisfiesPrec`,
  `Papers.arxiv_2601_06542.start_ge_completion_add_intermediateTime`,
  `Papers.arxiv_2601_06542.maxIntermediateTime`,
  `Papers.arxiv_2601_06542.exists_longest_precPath`, and
  `Papers.arxiv_2601_06542.prop_minimal_starting_time`.
- **Minimum distance function `MD(u, v)`, `MD*(j)` & Benders cuts**:
  `Papers.arxiv_2601_06542.minDist`,
  `Papers.arxiv_2601_06542.benders_precedence_valid`,
  `Papers.arxiv_2601_06542.minDist_superadditive`,
  `Papers.arxiv_2601_06542.start_ge_minDist_of_pred`,
  `Papers.arxiv_2601_06542.completion_le_horizon_sub_minDist_of_succ`,
  `Papers.arxiv_2601_06542.prop_benders_minimal_makespan`,
  `Papers.arxiv_2601_06542.prop_benders_minimal_makespan_binary`,
  `Papers.arxiv_2601_06542.maxMinDist`,
  `Papers.arxiv_2601_06542.minDist_le_maxMinDist`,
  `Papers.arxiv_2601_06542.cor_benders_minimal_makespan_maxMinDist`, and
  `Papers.arxiv_2601_06542.cor_benders_minimal_makespan_maxMinDist_binary`.
- **Negated-weight shortest-path equivalence**: `Papers.arxiv_2601_06542.precQuiver`,
  `Papers.arxiv_2601_06542.negProcWeight`,
  `Papers.arxiv_2601_06542.isConservativeWeight_negProcWeight`, and
  `Papers.arxiv_2601_06542.shortestPathDist_negProcWeight_eq_neg_minDist`.
- **Earliest-start sharpness & witness**: `Papers.arxiv_2601_06542.earliestStart`,
  `Papers.arxiv_2601_06542.earliestStart_satisfiesPrec`,
  `Papers.arxiv_2601_06542.earliestStart_le_of_satisfiesPrec`,
  `Papers.arxiv_2601_06542.minDist_le_earliestStart`,
  `Papers.arxiv_2601_06542.earliestStart_attains_minDist`, and `Fin 4` DAG witness.

## Source correspondence

Corresponds to Section 5.1.1 (`Proposition 1`, `main_arxiv.tex:741`,
`\eqref{eq:minimal_starting_date}`,
`\eqref{eq:benders_precedences}`, `\eqref{eq:benders_startAndEndLimitations2}`) and Section 5.2
(`Proposition 3`, `main_arxiv.tex:917`, `\eqref{eq:benders-minimal-makespan-1}`; `Corollary 1`,
`main_arxiv.tex:937`, `\eqref{eq:benders-minimal-makespan-2}`) of
`main_arxiv.tex` (`arXiv:2601.06542v2`).

## Source formalization notes

In Section 5.1.1 of `main_arxiv.tex` (`arXiv:2601.06542v2`):
- Line 769 swaps `predecessor` and `successor` in the prose definition (`MD(i, j) < \infty`
  means `i` precedes `j`, i.e., `j` is a successor/descendant of `i`).
- Revision v2 corrected the right-hand side of `\eqref{eq:benders_startAndEndLimitations2}`
  (`main_arxiv.tex:781`) from `= 1` to `= 0`, while retaining `\cup \overline{\mathcal{J}}`
  (which introduces unrelated tasks with `MD = \infty`) and the successor lower summation bound
  `h - MD(j, j') + 1` omitting `- p_{j'}` relative to the sharp bound
  `S_j + MD(j, j') + p_{j'} \le h` (in 0-indexed start times). We formalize the sharp
  predecessor/successor pruning bounds in `start_ge_minDist_of_pred` and
  `completion_le_horizon_sub_minDist_of_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

universe u_task

/-! ### Precedence paths and acyclicity -/

section PrecPaths
variable {Task : Type u_task} (prec : Task → Task → Prop)

/-- Nonempty directed path of direct precedence arcs `u ≺ j₁ ≺ ⋯ ≺ jₗ ≺ v` from `u` to `v`. -/
inductive PrecPath : Task → Task → Type u_task
  /-- Single direct precedence arc `u ≺ v`. -/
  | single {u v : Task} (h : prec u v) : PrecPath u v
  /-- Prepend a direct precedence arc `u ≺ w` to a path from `w` to `v`. -/
  | cons {u w v : Task} (h : prec u w) (rest : PrecPath w v) : PrecPath u v

namespace PrecPath
variable {prec}

/-- List of intermediate tasks strictly between `u` and `v` along a `PrecPath`. -/
def intermediates : ∀ {u v : Task}, PrecPath prec u v → List Task
  | _, _, .single _ => []
  | _, _, @PrecPath.cons _ _ _ w _ _ rest => w :: rest.intermediates

/-- Total processing time `∑_{j ∈ L_{uv}} p_j` of intermediate tasks along a `PrecPath`. -/
def intermediateTime (p : Task → ℕ) : ∀ {u v : Task}, PrecPath prec u v → ℕ
  | _, _, .single _ => 0
  | _, _, @PrecPath.cons _ _ _ w _ _ rest => p w + rest.intermediateTime p

/-- Evaluation of `intermediateTime` on a single-arc path. -/
@[simp]
lemma intermediateTime_single (p : Task → ℕ) {u v : Task} (h : prec u v) :
    (PrecPath.single h).intermediateTime p = 0 := rfl

/-- Evaluation of `intermediateTime` on a `cons` path. -/
@[simp]
lemma intermediateTime_cons (p : Task → ℕ) {u w v : Task} (h : prec u w)
    (rest : PrecPath prec w v) :
    (PrecPath.cons h rest).intermediateTime p = p w + rest.intermediateTime p := rfl

/-- `intermediateTime` equals the sum of `p` mapped over `intermediates`. -/
lemma intermediateTime_eq_sum_map (p : Task → ℕ) {u v : Task} (path : PrecPath prec u v) :
    path.intermediateTime p = (path.intermediates.map p).sum := by
  induction path with
  | single _ => simp [intermediates]
  | cons _ _ ih => simp [intermediates, ih]

/-- List of all vertices `[u, j₁, ..., jₗ, v]` visited along a `PrecPath`. -/
def vertices : ∀ {u v : Task}, PrecPath prec u v → List Task
  | u, v, .single _ => [u, v]
  | u, _, .cons _ rest => u :: rest.vertices

/-- Decomposition of `vertices` into `u :: intermediates ++ [v]`. -/
lemma vertices_eq {u v : Task} (path : PrecPath prec u v) :
    path.vertices = u :: path.intermediates ++ [v] := by
  induction path with
  | single _ => rfl
  | cons _ _ ih => simp [vertices, intermediates, ih]

/-- Number of precedence arcs in a `PrecPath`. -/
def length : ∀ {u v : Task}, PrecPath prec u v → ℕ
  | _, _, .single _ => 1
  | _, _, .cons _ rest => rest.length + 1

/-- Every `PrecPath` has positive length. -/
lemma length_pos {u v : Task} (path : PrecPath prec u v) : 0 < path.length := by
  cases path <;> simp [length]

/-- Concatenation of compatible precedence paths `u →* w` and `w →* v`. -/
def comp : ∀ {u w v : Task}, PrecPath prec u w → PrecPath prec w v → PrecPath prec u v
  | _, _, _, .single h, q => .cons h q
  | _, _, _, .cons h rest, q => .cons h (rest.comp q)

/-- Append a single direct precedence arc `w ≺ v` to the end of a `PrecPath u w`. -/
def snoc : ∀ {u w v : Task}, PrecPath prec u w → prec w v → PrecPath prec u v
  | _, _, _, .single h, h' => .cons h (.single h')
  | _, _, _, .cons h rest, h' => .cons h (rest.snoc h')

/-- `snoc` agrees with `comp` by `.single`. -/
lemma snoc_eq_comp {u w v : Task} (path : PrecPath prec u w) (h : prec w v) :
    path.snoc h = path.comp (.single h) := by
  induction path with
  | single _ => rfl
  | cons _ _ ih => simp [snoc, comp, ih]

/-- Additivity of `intermediateTime` under path concatenation: the junction vertex `w` contributes
`p w`. -/
theorem intermediateTime_comp (p : Task → ℕ) {u w v : Task}
    (path₁ : PrecPath prec u w) (path₂ : PrecPath prec w v) :
    (path₁.comp path₂).intermediateTime p =
      path₁.intermediateTime p + p w + path₂.intermediateTime p := by
  induction path₁ with
  | single _ => simp [comp]
  | cons _ _ ih => simp [comp, ih]; omega

/-- Intermediate time of `path.snoc h` adds `p w`. -/
@[simp]
lemma intermediateTime_snoc (p : Task → ℕ) {u w v : Task}
    (path : PrecPath prec u w) (h : prec w v) :
    (path.snoc h).intermediateTime p = path.intermediateTime p + p w := by
  rw [snoc_eq_comp, intermediateTime_comp, intermediateTime_single, add_zero]

end PrecPath

/-- Task `u` is a strict ancestor of `v` (`L_{uv} ≠ ∅`) when a directed `PrecPath` connects
`u` to `v`. -/
def IsAncestor (u v : Task) : Prop :=
  Nonempty (PrecPath prec u v)

/-- Definitional formula for `IsAncestor`. -/
lemma isAncestor_def (u v : Task) :
    IsAncestor prec u v = Nonempty (PrecPath prec u v) := rfl

/-- Characterization of `IsAncestor`. -/
@[simp, grind =]
lemma isAncestor_iff {u v : Task} :
    IsAncestor prec u v ↔ Nonempty (PrecPath prec u v) := Iff.rfl

/-- Direct precedence `prec u v` implies `IsAncestor prec u v`. -/
lemma IsAncestor.of_prec {prec : Task → Task → Prop} {u v : Task} (h : prec u v) :
    IsAncestor prec u v :=
  ⟨.single h⟩

/-- Transitivity of `IsAncestor`. -/
lemma IsAncestor.trans {prec : Task → Task → Prop} {u w v : Task}
    (h1 : IsAncestor prec u w) (h2 : IsAncestor prec w v) :
    IsAncestor prec u v :=
  let ⟨p1⟩ := h1
  let ⟨p2⟩ := h2
  ⟨p1.comp p2⟩

/-- Direct precedence relation `prec` is acyclic when no task is an ancestor of itself. -/
def IsAcyclicPrec : Prop :=
  ∀ u : Task, ¬ IsAncestor prec u u

/-- Definitional formula for `IsAcyclicPrec`. -/
lemma isAcyclicPrec_def :
    IsAcyclicPrec prec = ∀ u : Task, ¬ IsAncestor prec u u := rfl

/-- Characterization of `IsAcyclicPrec`. -/
@[simp, grind =]
lemma isAcyclicPrec_iff :
    IsAcyclicPrec prec ↔ ∀ u : Task, ¬ IsAncestor prec u u := Iff.rfl

/-- In an acyclic precedence graph, `IsAncestor prec u v` implies `u ≠ v`. -/
lemma IsAcyclicPrec.ne_of_isAncestor {prec : Task → Task → Prop} (hacy : IsAcyclicPrec prec)
    {u v : Task} (h : IsAncestor prec u v) : u ≠ v := by
  rintro rfl
  exact hacy u h

/-- In an acyclic precedence graph, `IsAncestor` is asymmetric. -/
lemma IsAcyclicPrec.asymm {prec : Task → Task → Prop} (hacy : IsAcyclicPrec prec)
    {u v : Task} (h : IsAncestor prec u v) : ¬ IsAncestor prec v u :=
  fun h' ↦ hacy u (h.trans h')

private lemma mem_intermediates_split {prec : Task → Task → Prop} {u v x : Task}
    (path : PrecPath prec u v) (hx : x ∈ path.intermediates) :
    IsAncestor prec u x ∧ IsAncestor prec x v := by
  induction path with
  | single _ => simp [PrecPath.intermediates] at hx
  | @cons _ w _ h rest ih =>
    simp only [PrecPath.intermediates, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨⟨.single h⟩, ⟨rest⟩⟩
    · obtain ⟨h1, h2⟩ := ih hx'
      exact ⟨(IsAncestor.of_prec h).trans h1, h2⟩

/-- Under `IsAcyclicPrec`, the intermediate vertex list of every `PrecPath` has no duplicates. -/
theorem PrecPath.intermediates_nodup {prec : Task → Task → Prop} (hacy : IsAcyclicPrec prec)
    {u v : Task} (path : PrecPath prec u v) : path.intermediates.Nodup := by
  induction path with
  | single _ => simp [intermediates]
  | @cons _ w _ _ rest ih =>
    rw [intermediates, List.nodup_cons]
    refine ⟨fun hw ↦ ?_, ih⟩
    have ⟨hww, _⟩ := mem_intermediates_split rest hw
    exact hacy w hww

/-- Under `IsAcyclicPrec`, the full vertex list of every `PrecPath` has no duplicates. -/
theorem PrecPath.vertices_nodup {prec : Task → Task → Prop} (hacy : IsAcyclicPrec prec)
    {u v : Task} (path : PrecPath prec u v) : path.vertices.Nodup := by
  rw [path.vertices_eq]
  have hnd : path.intermediates.Nodup := path.intermediates_nodup hacy
  have hu_not : u ∉ path.intermediates := fun hu ↦
    hacy u (mem_intermediates_split path hu).1
  have hv_not : v ∉ path.intermediates := fun hv ↦
    hacy v (mem_intermediates_split path hv).2
  have huv : u ≠ v := hacy.ne_of_isAncestor ⟨path⟩
  have htail : (path.intermediates ++ [v]).Nodup :=
    List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun x hx1 y hy1 ↦ by
      simp only [List.mem_singleton] at hy1
      rintro rfl
      subst hy1
      exact hv_not hx1⟩
  refine List.nodup_cons.mpr ⟨fun hu ↦ ?_, htail⟩
  change u ∈ path.intermediates ++ [v] at hu
  rw [List.mem_append, List.mem_singleton] at hu
  rcases hu with hu1 | hu2
  · exact hu_not hu1
  · exact huv hu2

private lemma sum_map_le_sum_of_nodup {Task : Type u_task} (p : Task → ℕ)
    (l : List Task) (hnd : l.Nodup) :
    ∀ s : Finset Task, (∀ x ∈ l, x ∈ s) → (l.map p).sum ≤ ∑ x ∈ s, p x := by
  classical
  induction l with
  | nil =>
    intro s _
    simp
  | cons a l' ih =>
    intro s hs
    rw [List.nodup_cons] at hnd
    have ha : a ∈ s := hs a (by simp)
    have hl' : ∀ x ∈ l', x ∈ s.erase a := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxa ↦ hnd.1 (hxa ▸ hx), hs x (by simp [hx])⟩
    have hrec := ih hnd.2 (s.erase a) hl'
    have hsplit := Finset.add_sum_erase s p ha
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Under `IsAcyclicPrec` and finite `Task`, the intermediate processing time of any `PrecPath`
is bounded above by `∑ j : Task, p j`. -/
theorem PrecPath.intermediateTime_le_sum {prec : Task → Task → Prop} [Fintype Task]
    {u v : Task} (path : PrecPath prec u v) (p : Task → ℕ) (hacy : IsAcyclicPrec prec) :
    path.intermediateTime p ≤ ∑ j : Task, p j := by
  rw [path.intermediateTime_eq_sum_map]
  exact sum_map_le_sum_of_nodup p path.intermediates (path.intermediates_nodup hacy) Finset.univ
    fun _ _ ↦ Finset.mem_univ _

/-- Under `IsAcyclicPrec` and finite `Task`, the set of intermediate processing times of all
precedence paths from `u` to `v` is bounded above. -/
theorem bddAbove_intermediateTime_range [Finite Task] (hacy : IsAcyclicPrec prec)
    (p : Task → ℕ) (u v : Task) :
    BddAbove (Set.range fun path : PrecPath prec u v ↦ path.intermediateTime p) := by
  let _ := Fintype.ofFinite Task
  exact ⟨∑ j : Task, p j, by
    rintro _ ⟨path, rfl⟩
    exact path.intermediateTime_le_sum p hacy⟩

end PrecPaths

/-! ### Minimal starting times and Proposition 1 -/

section MinimalStartingTime
variable {Task : Type u_task}

/-- A 0-indexed start-time vector `σ : Task → ℕ` satisfies the precedence constraints `(prec, p)`
if `σ u + p u ≤ σ v` whenever `prec u v`. -/
def SatisfiesPrec (prec : Task → Task → Prop) (p : Task → ℕ) (σ : Task → ℕ) : Prop :=
  ∀ u v, prec u v → σ u + p u ≤ σ v

/-- Definitional formula for `SatisfiesPrec`. -/
lemma satisfiesPrec_def (prec : Task → Task → Prop) (p : Task → ℕ) (σ : Task → ℕ) :
    SatisfiesPrec prec p σ = ∀ u v, prec u v → σ u + p u ≤ σ v := rfl

/-- Characterization of `SatisfiesPrec`. -/
@[simp, grind =]
lemma satisfiesPrec_iff {prec : Task → Task → Prop} {p : Task → ℕ} {σ : Task → ℕ} :
    SatisfiesPrec prec p σ ↔ ∀ u v, prec u v → σ u + p u ≤ σ v := Iff.rfl

/-- **Path-wise minimal starting-date inequality**: for any precedence path `path` from `u` to
`v`, `σ u + p u + path.intermediateTime p ≤ σ v`. -/
theorem start_ge_completion_add_intermediateTime {prec : Task → Task → Prop} {p : Task → ℕ}
    {σ : Task → ℕ} (hσ : SatisfiesPrec prec p σ) {u v : Task} (path : PrecPath prec u v) :
    σ u + p u + path.intermediateTime p ≤ σ v := by
  induction path with
  | single h => simpa using hσ _ _ h
  | @cons u w v h rest ih =>
    have h1 : σ u + p u ≤ σ w := hσ u w h
    simp only [PrecPath.intermediateTime_cons]
    omega

/-- Maximum intermediate processing time `∑_{j ∈ L^*_{uv}} p_j` over all precedence paths from
`u` to `v` (returning `0` when no path exists). -/
noncomputable def maxIntermediateTime (prec : Task → Task → Prop) (p : Task → ℕ)
    (u v : Task) : ℕ :=
  sSup (Set.range fun path : PrecPath prec u v ↦ path.intermediateTime p)

/-- Definitional formula for `maxIntermediateTime`. -/
lemma maxIntermediateTime_def (prec : Task → Task → Prop) (p : Task → ℕ) (u v : Task) :
    maxIntermediateTime prec p u v =
      sSup (Set.range fun path : PrecPath prec u v ↦ path.intermediateTime p) := rfl

/-- Under `IsAcyclicPrec`, whenever `u` is an ancestor of `v`, there exists a longest path
`L^*_{uv} : PrecPath prec u v` attaining `maxIntermediateTime prec p u v`. -/
theorem exists_longest_precPath [Finite Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) (p : Task → ℕ) {u v : Task} (hanc : IsAncestor prec u v) :
    ∃ pathStar : PrecPath prec u v,
      pathStar.intermediateTime p = maxIntermediateTime prec p u v ∧
        ∀ path : PrecPath prec u v, path.intermediateTime p ≤ pathStar.intermediateTime p := by
  have hne : (Set.range fun path : PrecPath prec u v ↦ path.intermediateTime p).Nonempty :=
    let ⟨path⟩ := hanc
    ⟨path.intermediateTime p, path, rfl⟩
  have hbdd := bddAbove_intermediateTime_range prec hacy p u v
  obtain ⟨pathStar, hmem⟩ := Nat.sSup_mem hne hbdd
  dsimp only at hmem
  refine ⟨pathStar, hmem, fun path ↦ ?_⟩
  rw [hmem]
  exact le_csSup hbdd ⟨path, rfl⟩

/-- **Minimal starting-time bound**: if `prec` is acyclic, `σ` respects precedences, and `u` is
an ancestor of `v`, then `σ u + p u + maxIntermediateTime prec p u v ≤ σ v`. -/
theorem prop_minimal_starting_time [Finite Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) {p : Task → ℕ} {σ : Task → ℕ} (hσ : SatisfiesPrec prec p σ)
    {u v : Task} (hanc : IsAncestor prec u v) :
    σ u + p u + maxIntermediateTime prec p u v ≤ σ v := by
  obtain ⟨pathStar, hmax, _⟩ := exists_longest_precPath hacy p hanc
  rw [← hmax]
  exact start_ge_completion_add_intermediateTime hσ pathStar

end MinimalStartingTime

/-! ### Minimum distance function `MD(u, v)` and master precedence cuts -/

section MinDist
variable {Task : Type u_task}

/-- Minimum distance function `MD(u, v) ∈ ℕ ∪ {⊤}` equal to `p u + maxIntermediateTime prec p u v`
when `v` is a descendant of `u`, and `⊤` otherwise. -/
noncomputable def minDist (prec : Task → Task → Prop) (p : Task → ℕ) (u v : Task) : WithTop ℕ := by
  classical
  exact if IsAncestor prec u v then ((p u + maxIntermediateTime prec p u v : ℕ) : WithTop ℕ)
    else ⊤

/-- Definitional formula for `minDist`. -/
lemma minDist_def (prec : Task → Task → Prop) (p : Task → ℕ) (u v : Task) :
    minDist prec p u v =
      (by classical
        exact if IsAncestor prec u v then ((p u + maxIntermediateTime prec p u v : ℕ) : WithTop ℕ)
          else ⊤) := rfl

/-- Evaluation of `minDist` when `u` is an ancestor of `v`. -/
lemma minDist_eq_coe_of_isAncestor {prec : Task → Task → Prop} (p : Task → ℕ)
    {u v : Task} (h : IsAncestor prec u v) :
    minDist prec p u v = ((p u + maxIntermediateTime prec p u v : ℕ) : WithTop ℕ) := by
  classical
  rw [minDist_def]
  split_ifs
  rfl

/-- Evaluation of `minDist` when `u` is not an ancestor of `v`. -/
lemma minDist_eq_top_of_not_isAncestor {prec : Task → Task → Prop} (p : Task → ℕ)
    {u v : Task} (h : ¬ IsAncestor prec u v) :
    minDist prec p u v = ⊤ := by
  classical
  rw [minDist_def]
  split_ifs
  rfl

/-- `minDist prec p u v ≠ ⊤` iff `u` is an ancestor of `v`. -/
@[grind =]
lemma minDist_ne_top_iff (prec : Task → Task → Prop) (p : Task → ℕ) (u v : Task) :
    minDist prec p u v ≠ ⊤ ↔ IsAncestor prec u v := by
  by_cases h : IsAncestor prec u v
  · rw [minDist_eq_coe_of_isAncestor p h]
    exact ⟨fun _ ↦ h, fun _ ↦ WithTop.coe_ne_top⟩
  · rw [minDist_eq_top_of_not_isAncestor p h]
    exact ⟨fun hne ↦ absurd rfl hne, fun hanc ↦ absurd hanc h⟩

/-- `minDist prec p u v = ⊤` iff `u` is not an ancestor of `v`. -/
@[simp, grind =]
lemma minDist_eq_top_iff (prec : Task → Task → Prop) (p : Task → ℕ) (u v : Task) :
    minDist prec p u v = ⊤ ↔ ¬ IsAncestor prec u v := by
  rw [← not_iff_not, ← ne_eq, minDist_ne_top_iff, not_not]

/-- Characterization of `minDist prec p u v = (d : WithTop ℕ)`. -/
lemma minDist_eq_coe_iff {prec : Task → Task → Prop} {p : Task → ℕ} {u v : Task} {d : ℕ} :
    minDist prec p u v = (d : WithTop ℕ) ↔
      IsAncestor prec u v ∧ p u + maxIntermediateTime prec p u v = d := by
  have hcast :
      ((p u + maxIntermediateTime prec p u v : ℕ) : WithTop ℕ) = (d : WithTop ℕ) ↔
        p u + maxIntermediateTime prec p u v = d := by
    exact_mod_cast Iff.rfl
  by_cases h : IsAncestor prec u v
  · rw [minDist_eq_coe_of_isAncestor p h, hcast]
    exact ⟨fun heq ↦ ⟨h, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩
  · rw [minDist_eq_top_of_not_isAncestor p h]
    exact ⟨fun htop ↦ absurd htop WithTop.top_ne_coe, fun ⟨hanc, _⟩ ↦ absurd hanc h⟩

/-- **Master precedence cut validity**: under acyclic precedences, every schedule satisfying
`SatisfiesPrec` obeys `σ u + MD(u, v) ≤ σ v` whenever `MD(u, v) = d < ⊤`. -/
theorem benders_precedence_valid [Finite Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) {p : Task → ℕ} {σ : Task → ℕ} (hσ : SatisfiesPrec prec p σ)
    {u v : Task} {d : ℕ} (hmd : minDist prec p u v = (d : WithTop ℕ)) :
    σ u + d ≤ σ v := by
  obtain ⟨hanc, rfl⟩ := minDist_eq_coe_iff.mp hmd
  have h := prop_minimal_starting_time hacy hσ hanc
  omega

/-- **Superadditivity of `minDist`**: if `MD(u, w) = d₁ < ⊤` and `MD(w, v) = d₂ < ⊤`, then `u` is
an ancestor of `v` and `d₁ + d₂ ≤ d` for `d = MD(u, v)`. -/
theorem minDist_superadditive [Finite Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) (p : Task → ℕ) {u w v : Task} {d₁ d₂ : ℕ}
    (h1 : minDist prec p u w = (d₁ : WithTop ℕ)) (h2 : minDist prec p w v = (d₂ : WithTop ℕ)) :
    IsAncestor prec u v ∧ ∀ d : ℕ, minDist prec p u v = (d : WithTop ℕ) → d₁ + d₂ ≤ d := by
  obtain ⟨hanc1, hd1⟩ := minDist_eq_coe_iff.mp h1
  obtain ⟨hanc2, hd2⟩ := minDist_eq_coe_iff.mp h2
  refine ⟨hanc1.trans hanc2, fun d hd ↦ ?_⟩
  obtain ⟨_, hd_eq⟩ := minDist_eq_coe_iff.mp hd
  obtain ⟨L1, hL1, _⟩ := exists_longest_precPath hacy p hanc1
  obtain ⟨L2, hL2, _⟩ := exists_longest_precPath hacy p hanc2
  obtain ⟨Luv, hLuv, hLuv_max⟩ := exists_longest_precPath hacy p (hanc1.trans hanc2)
  have hcomp_le : (L1.comp L2).intermediateTime p ≤ Luv.intermediateTime p :=
    hLuv_max (L1.comp L2)
  rw [PrecPath.intermediateTime_comp, hL1, hL2, hLuv] at hcomp_le
  omega

end MinDist

/-! ### Negated-weight shortest-path equivalence (Johnson reduction) -/

section ShortestPathEquiv
variable {Task : Type u_task}

/-- Quiver structure on `Task` induced by direct precedence `prec u v`. -/
@[instance_reducible]
def precQuiver (prec : Task → Task → Prop) : Quiver Task where
  Hom u v := PLift (prec u v)

/-- Definitional formula for `precQuiver`. -/
lemma precQuiver_def (prec : Task → Task → Prop) :
    precQuiver prec = ⟨fun u v ↦ PLift (prec u v)⟩ := rfl

/-- Negated processing-time arc weight `w(u, v) = -p_u` on `precQuiver prec`. -/
def negProcWeight {prec : Task → Task → Prop} (p : Task → ℕ) {u v : Task}
    (_ : PLift (prec u v)) : ℤ :=
  -(p u : ℤ)

/-- Pointwise evaluation of `negProcWeight`. -/
@[simp, grind =]
lemma negProcWeight_apply {prec : Task → Task → Prop} (p : Task → ℕ) {u v : Task}
    (e : PLift (prec u v)) : negProcWeight p e = -(p u : ℤ) := rfl

private def precPathToQuiverPath {prec : Task → Task → Prop} :
    ∀ {u v : Task}, PrecPath prec u v → @Quiver.Path Task (precQuiver prec) u v
  | _, _, .single h =>
      @Quiver.Path.cons Task (precQuiver prec) _ _ _ (@Quiver.Path.nil Task (precQuiver prec) _) ⟨h⟩
  | _, _, .cons h rest =>
      @Quiver.Path.comp Task (precQuiver prec) _ _ _
        (@Quiver.Path.cons Task (precQuiver prec) _ _ _
          (@Quiver.Path.nil Task (precQuiver prec) _) ⟨h⟩)
        (precPathToQuiverPath rest)

private lemma addWeight_precPathToQuiverPath {prec : Task → Task → Prop} (p : Task → ℕ)
    {u v : Task} (path : PrecPath prec u v) :
    @Quiver.Path.addWeight Task (precQuiver prec) ℤ _ (negProcWeight (prec := prec) p) u v
        (precPathToQuiverPath path) =
      -((p u + path.intermediateTime p : ℕ) : ℤ) := by
  induction path with
  | single h =>
    simp [precPathToQuiverPath, @Quiver.Path.addWeight_cons Task (precQuiver prec),
      @Quiver.Path.addWeight_nil Task (precQuiver prec)]
  | @cons u w v h rest ih =>
    simp only [precPathToQuiverPath]
    rw [@Quiver.Path.addWeight_comp Task (precQuiver prec),
      @Quiver.Path.addWeight_cons Task (precQuiver prec),
      @Quiver.Path.addWeight_nil Task (precQuiver prec), negProcWeight_apply, ih,
      PrecPath.intermediateTime_cons]
    push_cast
    ring

private lemma exists_precPath_of_quiverPath_pos {prec : Task → Task → Prop} (p : Task → ℕ)
    {u v : Task} (q : @Quiver.Path Task (precQuiver prec) u v)
    (hq : @Quiver.Path.length Task (precQuiver prec) u v q > 0) :
    ∃ path : PrecPath prec u v,
      @Quiver.Path.addWeight Task (precQuiver prec) ℤ _ (negProcWeight (prec := prec) p) u v q =
        -((p u + path.intermediateTime p : ℕ) : ℤ) := by
  let _ : Quiver Task := precQuiver prec
  induction q with
  | nil => exact absurd hq (lt_irrefl 0)
  | @cons w b q' e ih =>
    by_cases hlen : @Quiver.Path.length Task (precQuiver prec) u w q' > 0
    · obtain ⟨path', hwt⟩ := ih hlen
      refine ⟨path'.snoc e.down, ?_⟩
      rw [@Quiver.Path.addWeight_cons Task (precQuiver prec), hwt, negProcWeight_apply,
        PrecPath.intermediateTime_snoc]
      push_cast
      ring
    · have hq0 : @Quiver.Path.length Task (precQuiver prec) u w q' = 0 := by omega
      cases q' with
      | nil =>
        refine ⟨PrecPath.single e.down, ?_⟩
        simp [@Quiver.Path.addWeight_cons Task (precQuiver prec),
          @Quiver.Path.addWeight_nil Task (precQuiver prec)]
      | cons _ _ => simp [@Quiver.Path.length_cons Task (precQuiver prec)] at hq0

/-- Under `IsAcyclicPrec prec`, the negated processing-time weight `negProcWeight p` is
conservative (`Quiver.IsConservativeWeight`). -/
theorem isConservativeWeight_negProcWeight {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) (p : Task → ℕ) :
    @Quiver.IsConservativeWeight Task (precQuiver prec) ℤ _ _ (negProcWeight (prec := prec) p) := by
  intro u q
  by_cases hlen : @Quiver.Path.length Task (precQuiver prec) u u q > 0
  · obtain ⟨path, _⟩ := exists_precPath_of_quiverPath_pos p q hlen
    exact absurd ⟨path⟩ (hacy u)
  · have hq0 : @Quiver.Path.length Task (precQuiver prec) u u q = 0 := by omega
    cases q with
    | nil => simp [@Quiver.Path.addWeight_nil Task (precQuiver prec)]
    | cons _ _ => simp [@Quiver.Path.length_cons Task (precQuiver prec)] at hq0

/-- **Shortest-path equivalence**: under `IsAcyclicPrec prec` and finite `Task`, for any distinct
tasks `u ≠ v`, `Quiver.shortestPathDist (negProcWeight p) u v` equals `-MD(u, v)` when
`MD(u, v) = d < ⊤`, and equals `⊤` when `MD(u, v) = ⊤`. -/
theorem shortestPathDist_negProcWeight_eq_neg_minDist [Finite Task]
    {prec : Task → Task → Prop} (hacy : IsAcyclicPrec prec) (p : Task → ℕ)
    {u v : Task} (hne : u ≠ v) :
    (∀ d : ℕ, minDist prec p u v = (d : WithTop ℕ) →
      @Quiver.shortestPathDist Task (precQuiver prec) ℤ _ _
        (negProcWeight (prec := prec) p) u v = ((-(d : ℤ) : ℤ) : WithTop ℤ)) ∧
    (minDist prec p u v = ⊤ →
      @Quiver.shortestPathDist Task (precQuiver prec) ℤ _ _
        (negProcWeight (prec := prec) p) u v = ⊤) := by
  constructor
  · intro d hmd
    obtain ⟨hanc, hd_eq⟩ := minDist_eq_coe_iff.mp hmd
    obtain ⟨pathStar, hmax, hle_max⟩ := exists_longest_precPath hacy p hanc
    let qStar : @Quiver.Path Task (precQuiver prec) u v := precPathToQuiverPath pathStar
    have hqStar_wt : @Quiver.Path.addWeight Task (precQuiver prec) ℤ _
        (negProcWeight (prec := prec) p) u v qStar = -(d : ℤ) := by
      rw [addWeight_precPathToQuiverPath, hmax, hd_eq]
    refine @Quiver.shortestPathDist_eq_of_isGLB Task (precQuiver prec) ℤ _ _
      (negProcWeight (prec := prec) p) u v ((-(d : ℤ) : ℤ) : WithTop ℤ)
      (IsLeast.isGLB ⟨⟨qStar, by simp [hqStar_wt]⟩, ?_⟩)
    rintro _ ⟨q, rfl⟩
    have hpos : @Quiver.Path.length Task (precQuiver prec) u v q > 0 := by
      cases q with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [@Quiver.Path.length_cons Task (precQuiver prec)]
    obtain ⟨path, hq_wt⟩ := exists_precPath_of_quiverPath_pos p q hpos
    dsimp only
    rw [hq_wt, WithTop.coe_le_coe]
    have hpath_le : path.intermediateTime p ≤ pathStar.intermediateTime p := hle_max path
    rw [hmax] at hpath_le
    omega
  · intro htop
    have hnot : ¬ IsAncestor prec u v := (minDist_eq_top_iff prec p u v).mp htop
    refine @Quiver.shortestPathDist_eq_top_of_isEmpty Task (precQuiver prec) ℤ _ _
      (negProcWeight (prec := prec) p) u v ⟨fun q ↦ ?_⟩
    have hpos : @Quiver.Path.length Task (precQuiver prec) u v q > 0 := by
      cases q with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [@Quiver.Path.length_cons Task (precQuiver prec)]
    obtain ⟨path, _⟩ := exists_precPath_of_quiverPath_pos p q hpos
    exact hnot ⟨path⟩

end ShortestPathEquiv

/-! ### Sharp time-window pruning bounds and makespan lower-bound cuts -/

section PruningAndMakespan
variable {Task : Type u_task}

/-- **Predecessor time-window lower bound**: if `MD(j', j) = d < ⊤`, any precedence-feasible
schedule starts task `j` at `σ j ≥ d`. -/
theorem start_ge_minDist_of_pred [Finite Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) {p : Task → ℕ} {σ : Task → ℕ} (hσ : SatisfiesPrec prec p σ)
    {j' j : Task} {d : ℕ} (hmd : minDist prec p j' j = (d : WithTop ℕ)) :
    d ≤ σ j := by
  have h := benders_precedence_valid hacy hσ hmd
  omega

/-- **Successor time-window upper bound**: if every task completes by `h` and
`MD(j, j') = d < ⊤`, then `σ j + d + p j' ≤ h`. -/
theorem completion_le_horizon_sub_minDist_of_succ [Finite Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) {p : Task → ℕ} {σ : Task → ℕ} (hσ : SatisfiesPrec prec p σ)
    {h : ℕ} (hhor : ∀ k, σ k + p k ≤ h) {j j' : Task} {d : ℕ}
    (hmd : minDist prec p j j' = (d : WithTop ℕ)) :
    σ j + d + p j' ≤ h := by
  have h1 := benders_precedence_valid hacy hσ hmd
  have h2 := hhor j'
  omega

/-- Subtracted form of the successor time-window upper bound: `σ j ≤ h - d - p j'`. -/
theorem start_le_horizon_sub_minDist_sub_of_succ [Finite Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) {p : Task → ℕ} {σ : Task → ℕ} (hσ : SatisfiesPrec prec p σ)
    {h : ℕ} (hhor : ∀ k, σ k + p k ≤ h) {j j' : Task} {d : ℕ}
    (hmd : minDist prec p j j' = (d : WithTop ℕ)) :
    σ j ≤ h - d - p j' := by
  have hle := completion_le_horizon_sub_minDist_of_succ hacy hσ hhor hmd
  omega

/-- **Makespan lower-bound cut**: if `σ` satisfies precedences and every task completes by makespan
variable `q`, then for any `MD(j, s) = d < ⊤` we have `σ j + d + p s ≤ q`. -/
theorem prop_benders_minimal_makespan [Finite Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) {p : Task → ℕ} {σ : Task → ℕ} (hσ : SatisfiesPrec prec p σ)
    {q : ℕ} (hq : ∀ k, σ k + p k ≤ q) {j s : Task} {d : ℕ}
    (hmd : minDist prec p j s = (d : WithTop ℕ)) :
    σ j + d + p s ≤ q :=
  completion_le_horizon_sub_minDist_of_succ hacy hσ hq hmd

private lemma exists_unique_one_of_sum_eq_one {α : Type*} (s : Finset α) (x : α → ℕ)
    (hx : ∑ t ∈ s, x t = 1) :
    ∃ t₀ ∈ s, x t₀ = 1 ∧ ∀ t ∈ s, t ≠ t₀ → x t = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha] at hx
    by_cases hxa : x a = 0
    · rw [hxa, zero_add] at hx
      obtain ⟨t₀, ht₀_mem, ht₀_one, ht₀_zero⟩ := ih hx
      refine ⟨t₀, Finset.mem_insert_of_mem ht₀_mem, ht₀_one, fun t ht hne ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hxa
      · exact ht₀_zero t ht' hne
    · have ha_one : x a = 1 := by omega
      have hs_zero : ∑ t ∈ s', x t = 0 := by omega
      rw [Finset.sum_eq_zero_iff] at hs_zero
      refine ⟨a, Finset.mem_insert_self a s', ha_one, fun t ht hne ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact absurd rfl hne
      · exact hs_zero t ht'

/-- One-hot time-indexed binary sum form of the makespan lower-bound cut: for a binary assignment
`x : ℕ → ℕ` with `∑ t ∈ range (h + 1), x t = 1` representing `σ j = ∑ t ∈ range (h + 1), t * x t`,
`(∑ t ∈ range (h + 1), t * x t) + d + p s ≤ q`. -/
theorem prop_benders_minimal_makespan_binary [Finite Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) {p : Task → ℕ} {σ : Task → ℕ} (hσ : SatisfiesPrec prec p σ)
    {q : ℕ} (hq : ∀ k, σ k + p k ≤ q) {j s : Task} {d : ℕ}
    (hmd : minDist prec p j s = (d : WithTop ℕ)) {h : ℕ} {x : ℕ → ℕ}
    (hx_sum : ∑ t ∈ Finset.range (h + 1), x t = 1)
    (hx_start : σ j = ∑ t ∈ Finset.range (h + 1), t * x t) :
    (∑ t ∈ Finset.range (h + 1), t * x t) + d + p s ≤ q := by
  have hx_bound : σ j ≤ h := by
    obtain ⟨t₀, ht₀_mem, ht₀_one, ht₀_zero⟩ :=
      exists_unique_one_of_sum_eq_one (Finset.range (h + 1)) x hx_sum
    have hsum_eq : ∑ t ∈ Finset.range (h + 1), t * x t = t₀ := by
      rw [Finset.sum_eq_single t₀]
      · simp [ht₀_one]
      · intro t ht hne
        simp [ht₀_zero t ht hne]
      · intro hnot
        exact absurd ht₀_mem hnot
    rw [hx_start, hsum_eq]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₀_mem)
  have hmain := prop_benders_minimal_makespan hacy hσ hq hmd
  omega

/-- Maximal minimal distance `MD*(j) = max_{s ∈ Succ(j)} MD(j, s)` over all strict descendants `s`
of task `j`, returning `0` when `j` has no descendants. -/
noncomputable def maxMinDist [Fintype Task] (prec : Task → Task → Prop) (p : Task → ℕ)
    (j : Task) : ℕ := by
  classical
  exact (Finset.univ.filter fun s ↦ IsAncestor prec j s).sup fun s ↦
    p j + maxIntermediateTime prec p j s

/-- Definitional formula for `maxMinDist`. -/
lemma maxMinDist_def [Fintype Task] (prec : Task → Task → Prop) (p : Task → ℕ) (j : Task) :
    maxMinDist prec p j =
      (by classical
        exact (Finset.univ.filter fun s ↦ IsAncestor prec j s).sup fun s ↦
          p j + maxIntermediateTime prec p j s) := rfl

/-- When task `j` has no descendants, `maxMinDist prec p j = 0`. -/
lemma maxMinDist_eq_zero_of_no_descendant [Fintype Task] {prec : Task → Task → Prop}
    (p : Task → ℕ) {j : Task} (hno : ∀ s, ¬ IsAncestor prec j s) :
    maxMinDist prec p j = 0 := by
  classical
  have hemp : @Finset.filter Task (fun s ↦ IsAncestor prec j s) (Classical.decPred _) Finset.univ =
      ∅ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact hno s
  rw [maxMinDist_def]
  convert congrArg (fun S : Finset Task ↦ S.sup fun s ↦ p j + maxIntermediateTime prec p j s) hemp
  simp

/-- Every finite `minDist prec p j s = d` bounds `maxMinDist prec p j` from below. -/
theorem minDist_le_maxMinDist [Fintype Task] {prec : Task → Task → Prop} (p : Task → ℕ)
    {j s : Task} {d : ℕ} (hmd : minDist prec p j s = (d : WithTop ℕ)) :
    d ≤ maxMinDist prec p j := by
  classical
  obtain ⟨hanc, hd_eq⟩ := minDist_eq_coe_iff.mp hmd
  rw [maxMinDist_def, ← hd_eq]
  exact Finset.le_sup (f := fun w ↦ p j + maxIntermediateTime prec p j w)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hanc⟩)

/-- **Maximal minimal distance makespan lower bound**: under acyclic precedences and strictly
positive processing times, if `σ` satisfies precedences and every task completes by `q`, then
`σ j + 1 + maxMinDist prec p j ≤ q`. -/
theorem cor_benders_minimal_makespan_maxMinDist [Fintype Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) {p : Task → ℕ} (hp : ∀ k, 0 < p k) {σ : Task → ℕ}
    (hσ : SatisfiesPrec prec p σ) {q : ℕ} (hq : ∀ k, σ k + p k ≤ q) (j : Task) :
    σ j + 1 + maxMinDist prec p j ≤ q := by
  classical
  by_cases hne : (Finset.univ.filter fun s ↦ IsAncestor prec j s).Nonempty
  · obtain ⟨s, hs_mem, hs_eq⟩ := Finset.exists_mem_eq_sup
      (Finset.univ.filter fun s ↦ IsAncestor prec j s) hne
      fun s ↦ p j + maxIntermediateTime prec p j s
    have hanc : IsAncestor prec j s := (Finset.mem_filter.mp hs_mem).2
    have hmd : minDist prec p j s = ((p j + maxIntermediateTime prec p j s : ℕ) : WithTop ℕ) :=
      minDist_eq_coe_of_isAncestor p hanc
    have hprop := prop_benders_minimal_makespan hacy hσ hq hmd
    have hps : 0 < p s := hp s
    rw [maxMinDist_def, hs_eq]
    omega
  · have hemp : (Finset.univ.filter fun s ↦ IsAncestor prec j s) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    have h0 : maxMinDist prec p j = 0 := by
      rw [maxMinDist_def, hemp, Finset.sup_empty]
      rfl
    have hpj : 0 < p j := hp j
    have hqj : σ j + p j ≤ q := hq j
    omega

/-- One-indexed binary sum form of the maximal minimal distance makespan lower bound: for `x : ℕ →
ℝ` over `Finset.Icc 1 h` with `∑ t ∈ Finset.Icc 1 h, (t : ℝ) * x t = (σ j + 1 : ℝ)`, we have
`(∑ t ∈ Finset.Icc 1 h, (t : ℝ) * x t) + (maxMinDist prec p j : ℝ) ≤ (q : ℝ)`. -/
theorem cor_benders_minimal_makespan_maxMinDist_binary [Fintype Task]
    {prec : Task → Task → Prop} (hacy : IsAcyclicPrec prec) {p : Task → ℕ} (hp : ∀ k, 0 < p k)
    {σ : Task → ℕ} (hσ : SatisfiesPrec prec p σ) {q : ℕ} (hq : ∀ k, σ k + p k ≤ q)
    {j : Task} {h : ℕ} {x : ℕ → ℝ}
    (hx_start : ∑ t ∈ Finset.Icc 1 h, (t : ℝ) * x t = (σ j + 1 : ℝ)) :
    (∑ t ∈ Finset.Icc 1 h, (t : ℝ) * x t) + (maxMinDist prec p j : ℝ) ≤ (q : ℝ) := by
  rw [hx_start]
  have hnat := cor_benders_minimal_makespan_maxMinDist hacy hp hσ hq j
  exact_mod_cast hnat

end PruningAndMakespan

/-! ### Earliest-start schedule and sharpness of Propositions 1 and 3 -/

section EarliestStart
variable {Task : Type u_task}

/-- Earliest precedence-compatible start time of task `v`: maximum of `p u + maxIntermediateTime
prec p u v` over all ancestors `u` of `v`, or `0` if `v` has no ancestors. -/
noncomputable def earliestStart [Fintype Task] (prec : Task → Task → Prop) (p : Task → ℕ)
    (v : Task) : ℕ := by
  classical
  exact (Finset.univ.filter fun u ↦ IsAncestor prec u v).sup fun u ↦
    p u + maxIntermediateTime prec p u v

/-- Definitional formula for `earliestStart`. -/
lemma earliestStart_def [Fintype Task] (prec : Task → Task → Prop) (p : Task → ℕ) (v : Task) :
    earliestStart prec p v =
      (by classical
        exact (Finset.univ.filter fun u ↦ IsAncestor prec u v).sup fun u ↦
          p u + maxIntermediateTime prec p u v) := rfl

/-- When task `v` has no ancestors, `earliestStart prec p v = 0`. -/
lemma earliestStart_eq_zero_of_no_ancestor [Fintype Task] {prec : Task → Task → Prop}
    (p : Task → ℕ) {v : Task} (hno : ∀ u, ¬ IsAncestor prec u v) :
    earliestStart prec p v = 0 := by
  classical
  have hemp : @Finset.filter Task (fun u ↦ IsAncestor prec u v) (Classical.decPred _) Finset.univ =
      ∅ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact hno u
  rw [earliestStart_def]
  convert congrArg (fun S : Finset Task ↦ S.sup fun u ↦ p u + maxIntermediateTime prec p u v) hemp
  simp

/-- Every finite `minDist prec p u v = d` bounds `earliestStart prec p v` from below. -/
theorem minDist_le_earliestStart [Fintype Task] {prec : Task → Task → Prop} (p : Task → ℕ)
    {u v : Task} {d : ℕ} (hmd : minDist prec p u v = (d : WithTop ℕ)) :
    d ≤ earliestStart prec p v := by
  classical
  obtain ⟨hanc, hd_eq⟩ := minDist_eq_coe_iff.mp hmd
  rw [earliestStart_def, ← hd_eq]
  exact Finset.le_sup (f := fun w ↦ p w + maxIntermediateTime prec p w v)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hanc⟩)

/-- `earliestStart` is precedence-feasible (`SatisfiesPrec prec p (earliestStart prec p)`) whenever
`prec` is acyclic. -/
theorem earliestStart_satisfiesPrec [Fintype Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) (p : Task → ℕ) :
    SatisfiesPrec prec p (earliestStart prec p) := by
  classical
  intro u v huv
  have hanc_uv : IsAncestor prec u v := IsAncestor.of_prec huv
  by_cases hne : (Finset.univ.filter fun w ↦ IsAncestor prec w u).Nonempty
  · obtain ⟨w, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_sup
      (Finset.univ.filter fun w ↦ IsAncestor prec w u) hne
      fun w ↦ p w + maxIntermediateTime prec p w u
    have hanc_wu : IsAncestor prec w u := (Finset.mem_filter.mp hw_mem).2
    have hanc_wv : IsAncestor prec w v := hanc_wu.trans hanc_uv
    obtain ⟨Lwu, hLwu, _⟩ := exists_longest_precPath hacy p hanc_wu
    obtain ⟨Lwv, hLwv, hLwv_max⟩ := exists_longest_precPath hacy p hanc_wv
    have hcomp : (Lwu.comp (.single huv)).intermediateTime p ≤ Lwv.intermediateTime p :=
      hLwv_max (Lwu.comp (.single huv))
    rw [PrecPath.intermediateTime_comp, PrecPath.intermediateTime_single, add_zero, hLwu, hLwv]
      at hcomp
    have hle_v : p w + maxIntermediateTime prec p w v ≤ earliestStart prec p v := by
      rw [earliestStart_def]
      exact Finset.le_sup (f := fun z ↦ p z + maxIntermediateTime prec p z v)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hanc_wv⟩)
    rw [earliestStart_def, hw_eq]
    omega
  · have hemp : (Finset.univ.filter fun w ↦ IsAncestor prec w u) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    have h0 : earliestStart prec p u = 0 := by
      rw [earliestStart_def, hemp, Finset.sup_empty]
      rfl
    have hle_v : p u + maxIntermediateTime prec p u v ≤ earliestStart prec p v := by
      rw [earliestStart_def]
      exact Finset.le_sup (f := fun z ↦ p z + maxIntermediateTime prec p z v)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hanc_uv⟩)
    omega

/-- Componentwise optimality of `earliestStart`: for every precedence-feasible schedule `σ`,
`earliestStart prec p v ≤ σ v` for all `v`. -/
theorem earliestStart_le_of_satisfiesPrec [Fintype Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) {p : Task → ℕ} {σ : Task → ℕ} (hσ : SatisfiesPrec prec p σ)
    (v : Task) : earliestStart prec p v ≤ σ v := by
  classical
  rw [earliestStart_def]
  refine Finset.sup_le fun u hu ↦ ?_
  have hanc := (Finset.mem_filter.mp hu).2
  have h := prop_minimal_starting_time hacy hσ hanc
  omega

private lemma exists_source_attaining_earliestStart [Fintype Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) (p : Task → ℕ) (v : Task) :
    ∀ n (u : Task),
      (@Finset.filter Task (fun w ↦ IsAncestor prec w u) (Classical.decPred _) Finset.univ).card =
        n →
      IsAncestor prec u v →
      p u + maxIntermediateTime prec p u v = earliestStart prec p v →
      ∃ u₀ : Task, IsAncestor prec u₀ v ∧ earliestStart prec p u₀ = 0 ∧
        p u₀ + maxIntermediateTime prec p u₀ v = earliestStart prec p v := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hcard hanc_uv hval
    by_cases hpred : ∃ w : Task, IsAncestor prec w u
    · obtain ⟨w, hanc_wu⟩ := hpred
      have hanc_wv : IsAncestor prec w v := hanc_wu.trans hanc_uv
      obtain ⟨Lwu, hLwu, _⟩ := exists_longest_precPath hacy p hanc_wu
      obtain ⟨Luv, hLuv, _⟩ := exists_longest_precPath hacy p hanc_uv
      obtain ⟨Lwv, hLwv, hLwv_max⟩ := exists_longest_precPath hacy p hanc_wv
      have hcomp := hLwv_max (Lwu.comp Luv)
      rw [PrecPath.intermediateTime_comp, hLwu, hLuv, hLwv] at hcomp
      have hle_sup : p w + maxIntermediateTime prec p w v ≤ earliestStart prec p v := by
        rw [earliestStart_def]
        exact Finset.le_sup (f := fun z ↦ p z + maxIntermediateTime prec p z v)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hanc_wv⟩)
      have hw_val : p w + maxIntermediateTime prec p w v = earliestStart prec p v := by omega
      have hsub :
          (@Finset.filter Task (fun z ↦ IsAncestor prec z w)
            (Classical.decPred _) Finset.univ) ⊂
          (@Finset.filter Task (fun z ↦ IsAncestor prec z u)
            (Classical.decPred _) Finset.univ) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hanc_wu⟩, ?_⟩
          intro hw
          exact hacy w (Finset.mem_filter.mp hw).2
        · intro z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
            ((Finset.mem_filter.mp hz).2).trans hanc_wu⟩
      have hlt :
          (@Finset.filter Task (fun z ↦ IsAncestor prec z w)
            (Classical.decPred _) Finset.univ).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      exact ih _ hlt w rfl hanc_wv hw_val
    · push Not at hpred
      exact ⟨u, hanc_uv, earliestStart_eq_zero_of_no_ancestor p hpred, hval⟩

/-- **Sharpness of `minDist` and `earliestStart`**: whenever `v` has at least one ancestor, there
exists an ancestor `u` with `earliestStart prec p u = 0` such that `earliestStart prec p v`
attains equality in `earliestStart prec p u + MD(u, v) = earliestStart prec p v` (and
`MD(u, v) = earliestStart prec p v`). -/
theorem earliestStart_attains_minDist [Fintype Task] {prec : Task → Task → Prop}
    (hacy : IsAcyclicPrec prec) (p : Task → ℕ) {v : Task} (hex : ∃ w, IsAncestor prec w v) :
    ∃ (u : Task) (d : ℕ),
      minDist prec p u v = (d : WithTop ℕ) ∧
        earliestStart prec p u = 0 ∧
        earliestStart prec p v = earliestStart prec p u + d := by
  classical
  have hne : (Finset.univ.filter fun u ↦ IsAncestor prec u v).Nonempty := by
    obtain ⟨w, hw⟩ := hex
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := Finset.exists_mem_eq_sup
    (Finset.univ.filter fun u ↦ IsAncestor prec u v) hne
    fun u ↦ p u + maxIntermediateTime prec p u v
  have hanc_u₀v : IsAncestor prec u₀ v := (Finset.mem_filter.mp hu₀_mem).2
  rw [← earliestStart_def] at hu₀_eq
  obtain ⟨u, hanc_uv, hu_zero, hu_val⟩ := exists_source_attaining_earliestStart hacy p v
    (@Finset.filter Task (fun w ↦ IsAncestor prec w u₀)
      (Classical.decPred _) Finset.univ).card u₀ rfl hanc_u₀v hu₀_eq.symm
  refine ⟨u, p u + maxIntermediateTime prec p u v, minDist_eq_coe_of_isAncestor p hanc_uv,
    hu_zero, ?_⟩
  omega

end EarliestStart

/-! ### Non-vacuity and sharpness witness on a 4-task DAG -/

section Witness

/-- 4-task diamond DAG `0 ≺ 1 ≺ 3` and `0 ≺ 2 ≺ 3` on `Fin 4`. -/
def diamondPrec (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

/-- Processing times `[2, 3, 1, 2]` on the 4-task diamond DAG. -/
def diamondProc (j : Fin 4) : ℕ :=
  match j with
  | 0 => 2
  | 1 => 3
  | 2 => 1
  | 3 => 2

private lemma diamondPrec_lt {u v : Fin 4} (path : PrecPath diamondPrec u v) : u < v := by
  induction path with
  | single h =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  | @cons a b c h _ ih =>
    have h1 : a < b := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    exact h1.trans ih

/-- `diamondPrec` is acyclic. -/
theorem isAcyclicPrec_diamondPrec : IsAcyclicPrec diamondPrec := by
  intro u ⟨path⟩
  exact lt_irrefl u (diamondPrec_lt path)

private lemma diamondPrec_zero_eq {w : Fin 4} (h : diamondPrec 0 w) : w.1 = 1 ∨ w.1 = 2 := by
  fin_cases w <;> simp [diamondPrec] at h ⊢

private lemma diamondPrec_mid_eq {w w2 : Fin 4} (hw : w.1 = 1 ∨ w.1 = 2)
    (h : diamondPrec w w2) : w2.1 = 3 := by
  fin_cases w <;> fin_cases w2 <;> simp [diamondPrec] at hw h ⊢

private lemma diamondPrec_intermediateTime_le_three {u v : Fin 4} (hu : u = 0)
    (path : PrecPath diamondPrec u v) : path.intermediateTime diamondProc ≤ 3 := by
  subst hu
  cases path with
  | single _ => simp
  | @cons _ w _ h1 rest =>
    cases rest with
    | single _ =>
      have hmax : diamondProc w ≤ 3 := by fin_cases w <;> decide
      simpa using hmax
    | @cons _ w2 _ h2 rest2 =>
      exfalso
      have hw := diamondPrec_zero_eq h1
      have hw2 := diamondPrec_mid_eq hw h2
      have hlt : w2.1 < v.1 := diamondPrec_lt rest2
      have hv : v.1 < 4 := v.2
      omega

/-- Concrete verification on `Fin 4` of `minDist`, shortest-path negation equivalence, reachability
`⊤`, earliest-start feasibility, and sharpness of the makespan lower-bound cut (`0 + 5 + 2 = 7`). -/
theorem diamond_minDist_and_earliestStart_witness :
    minDist diamondPrec diamondProc 0 3 = (5 : WithTop ℕ) ∧
      minDist diamondPrec diamondProc 3 0 = ⊤ ∧
      @Quiver.shortestPathDist (Fin 4) (precQuiver diamondPrec) ℤ _ _
        (negProcWeight diamondProc) 0 3 = ((-5 : ℤ) : WithTop ℤ) ∧
      @Quiver.shortestPathDist (Fin 4) (precQuiver diamondPrec) ℤ _ _
        (negProcWeight diamondProc) 3 0 = ⊤ ∧
      earliestStart diamondPrec diamondProc 0 = 0 ∧
      earliestStart diamondPrec diamondProc 3 = 5 ∧
      earliestStart diamondPrec diamondProc 0 + 5 + diamondProc 3 = 7 := by
  have hanc03 : IsAncestor diamondPrec 0 3 :=
    ⟨PrecPath.cons (Or.inl ⟨rfl, rfl⟩) (PrecPath.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  have hmax03 : maxIntermediateTime diamondPrec diamondProc 0 3 = 3 := by
    obtain ⟨Lstar, hLstar, hLmax⟩ :=
      exists_longest_precPath isAcyclicPrec_diamondPrec diamondProc hanc03
    let L13 : PrecPath diamondPrec 0 3 :=
      PrecPath.cons (Or.inl ⟨rfl, rfl⟩) (PrecPath.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hge : 3 ≤ Lstar.intermediateTime diamondProc :=
      calc
        3 = L13.intermediateTime diamondProc := rfl
        _ ≤ Lstar.intermediateTime diamondProc := hLmax L13
    have hle : Lstar.intermediateTime diamondProc ≤ 3 :=
      diamondPrec_intermediateTime_le_three rfl Lstar
    rw [← hLstar]
    omega
  have hmd03 : minDist diamondPrec diamondProc 0 3 = (5 : WithTop ℕ) := by
    rw [minDist_eq_coe_of_isAncestor diamondProc hanc03, hmax03]
    rfl
  have hnot30 : ¬ IsAncestor diamondPrec 3 0 := by
    rintro ⟨path⟩
    have hlt := diamondPrec_lt path
    exact absurd hlt (by decide)
  have hmd30 : minDist diamondPrec diamondProc 3 0 = ⊤ :=
    minDist_eq_top_of_not_isAncestor diamondProc hnot30
  have hsp03 := (shortestPathDist_negProcWeight_eq_neg_minDist isAcyclicPrec_diamondPrec
    diamondProc (u := 0) (v := 3) (by decide)).1 5 hmd03
  have hsp30 := (shortestPathDist_negProcWeight_eq_neg_minDist isAcyclicPrec_diamondPrec
    diamondProc (u := 3) (v := 0) (by decide)).2 hmd30
  have hes0 : earliestStart diamondPrec diamondProc 0 = 0 := by
    refine earliestStart_eq_zero_of_no_ancestor diamondProc fun u ⟨path⟩ ↦ ?_
    have hlt := diamondPrec_lt path
    exact absurd hlt (Nat.not_lt_zero _)
  have hes3 : earliestStart diamondPrec diamondProc 3 = 5 := by
    refine le_antisymm ?_ (minDist_le_earliestStart diamondProc hmd03)
    have hσ : SatisfiesPrec diamondPrec diamondProc (fun j ↦ match j with
        | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 5) := by
      intro u v huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    exact earliestStart_le_of_satisfiesPrec isAcyclicPrec_diamondPrec hσ 3
  exact ⟨hmd03, hmd30, hsp03, hsp30, hes0, hes3, by rw [hes0]; rfl⟩

end Witness

end Papers.arxiv_2601_06542
