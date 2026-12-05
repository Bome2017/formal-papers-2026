module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.CubeOrientations
import Mathlib.Tactic.FinCases

/-!
# Verification of Appendix Tables 1, 2, and 3 ($S_2 \wr S_3$ Sign Violations)

This module formalizes and machine-verifies all $48$ rows of Table 1 (`nac1`), Table 2 (`nac2`),
and Table 3 (`fig8Cube`) from Appendices A and B of Sandro M. Roch, *Signotopes Induce Unique
Sink Orientations on Grids* (`arXiv:2604.04097v1`), proving that no block signotope of any rank
induces an orientation containing $\mathrm{NAC}_1$, $\mathrm{NAC}_2$, or `fig8Cube`.

## Main declarations

* `Papers.arxiv_2604_04097.table1Rows`, `Papers.arxiv_2604_04097.table2Rows`,
  `Papers.arxiv_2604_04097.table3Rows`, `Papers.arxiv_2604_04097.ValidTableRow`: the 48-row
  Appendix tables and sign-change validity predicate.
* `Papers.arxiv_2604_04097.table1Rows_valid`, `Papers.arxiv_2604_04097.table2Rows_valid`,
  `Papers.arxiv_2604_04097.table3Rows_valid`: machine verification of Tables 1–3.
* `Papers.arxiv_2604_04097.BlockSignotope.not_containsOrientation_nac1`,
  `Papers.arxiv_2604_04097.BlockSignotope.not_containsOrientation_nac2`,
  `Papers.arxiv_2604_04097.BlockSignotope.not_containsOrientation_fig8Cube`: universal
  non-containment by any block signotope.

## Source correspondence

* Appendix A, Tables 1–2.
* Appendix B, Table 3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-- File-local decidability instance for `Fin r → ℕ`. -/
local instance instDecidableEqFinVecCubeTables {r : ℕ} : DecidableEq (Fin r → ℕ) :=
  Fintype.decidablePiFintype
/-- File-local decidability instance for `AdjInDim`. -/
local instance instDecidableAdjInDimCubeTables {r : ℕ} (i : Fin r) (u v : Fin r → ℕ) :
    Decidable (AdjInDim i u v) :=
  inferInstanceAs (Decidable (u i ≠ v i ∧ ∀ j : Fin r, j ≠ i → u j = v j))
/-- File-local decidability instance for `GridAdj`. -/
local instance instDecidableGridAdjCubeTables {r : ℕ} (u v : Fin r → ℕ) : Decidable (GridAdj u v) :=
  inferInstanceAs (Decidable (∃ i : Fin r, AdjInDim i u v))

/-- File-local decidability instance for `nac1Arc`. -/
local instance instDecidableRelNac1ArcCubeTables : DecidableRel nac1Arc := fun u v ↦ by
  unfold nac1Arc; infer_instance
/-- File-local decidability instance for `nac1.arc`. -/
local instance instDecidableRelNac1CubeTables : DecidableRel nac1.arc :=
  instDecidableRelNac1ArcCubeTables
/-- File-local decidability instance for `nac2Arc`. -/
local instance instDecidableRelNac2ArcCubeTables : DecidableRel nac2Arc := fun u v ↦ by
  unfold nac2Arc; infer_instance
/-- File-local decidability instance for `nac2.arc`. -/
local instance instDecidableRelNac2CubeTables : DecidableRel nac2.arc :=
  instDecidableRelNac2ArcCubeTables
/-- File-local decidability instance for `fig8CubeArc`. -/
local instance instDecidableRelFig8CubeArcCubeTables : DecidableRel fig8CubeArc := fun u v ↦ by
  unfold fig8CubeArc; infer_instance
/-- File-local decidability instance for `fig8Cube.arc`. -/
local instance instDecidableRelFig8CubeCubeTables : DecidableRel fig8Cube.arc :=
  instDecidableRelFig8CubeArcCubeTables

/-! ### 3. Verification of Appendix A & B (Tables 1, 2, and 3) -/

/-- The 12 undirected grid edges $(d, u, v)$ of `cube3Subgrid` with $u_d < v_d$. -/
def cube3Edges : List (Fin 3 × (Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  [(0, ![1, 3, 5], ![2, 3, 5]), (0, ![1, 3, 6], ![2, 3, 6]),
   (0, ![1, 4, 5], ![2, 4, 5]), (0, ![1, 4, 6], ![2, 4, 6]),
   (1, ![1, 3, 5], ![1, 4, 5]), (1, ![1, 3, 6], ![1, 4, 6]),
   (1, ![2, 3, 5], ![2, 4, 5]), (1, ![2, 3, 6], ![2, 4, 6]),
   (2, ![1, 3, 5], ![1, 3, 6]), (2, ![1, 4, 5], ![1, 4, 6]),
   (2, ![2, 3, 5], ![2, 3, 6]), (2, ![2, 4, 5], ![2, 4, 6])]

private lemma mem_cube3Edges_props :
    ∀ e ∈ cube3Edges, e.2.1 ∈ cube3Subgrid.verts ∧ e.2.2 ∈ cube3Subgrid.verts ∧
      AdjInDim e.1 e.2.1 e.2.2 ∧ AdjInDim e.1 e.2.2 e.2.1 := by decide

/-- The 4-element list $[\pi(u_0), \pi(u_1), \pi(u_2), \pi(v_d)]$ associated with an edge
$(d, u, v)$ under permutation $\pi$. -/
def edgeFourList (π : List ℕ) (e : Fin 3 × (Fin 3 → ℕ) × (Fin 3 → ℕ)) : List ℕ :=
  [cubePermApply π (e.2.1 0), cubePermApply π (e.2.1 1),
   cubePermApply π (e.2.1 2), cubePermApply π (e.2.2 e.1)]

/-- Boolean check that two lists of natural numbers have the same underlying set of elements. -/
def sameElemList (l₁ l₂ : List ℕ) : Bool := l₁.all (· ∈ l₂) && l₂.all (· ∈ l₁)

private lemma toFinset_eq_of_sameElemList {l₁ l₂ : List ℕ} (h : sameElemList l₁ l₂ = true) :
    l₁.toFinset = l₂.toFinset := by
  simp only [sameElemList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  ext x; simp only [List.mem_toFinset]; exact ⟨fun hx ↦ h.1 x hx, fun hx ↦ h.2 x hx⟩

/-- The sign (`some true` for $+$, `some false` for $-$, `none` for $*$) imposed on a 4-element
list $Q$ by a 3-cube orientation $O$ under permutation $\pi \in S_2 \wr S_3$. -/
def imposedSignList (O : GridOrientation 3) [DecidableRel O.arc]
    (π : List ℕ) (Q : List ℕ) : Option Bool :=
  match cube3Edges.find? (fun e ↦ sameElemList (edgeFourList π e) Q) with
  | none => none
  | some e =>
    if O.arc e.2.1 e.2.2 then
      if cubePermApply π (e.2.1 e.1) < cubePermApply π (e.2.2 e.1) then some true
      else if cubePermApply π (e.2.2 e.1) < cubePermApply π (e.2.1 e.1) then some false else none
    else if O.arc e.2.2 e.2.1 then
      if cubePermApply π (e.2.2 e.1) < cubePermApply π (e.2.1 e.1) then some true
      else if cubePermApply π (e.2.1 e.1) < cubePermApply π (e.2.2 e.1) then some false else none
    else none

/-- The 5-element sign pattern (`List (Option Bool)`) imposed on a sorted 5-element list $A$ by
permuting a 3-cube orientation $O$ by $\pi \in S_2 \wr S_3$ (Appendix A & B, Tables 1–3). -/
def imposedSignPatternList (O : GridOrientation 3) [DecidableRel O.arc]
    (π : List ℕ) (A : List ℕ) : List (Option Bool) :=
  (List.range A.length).map (fun i ↦ imposedSignList O π (A.eraseIdx i))

/-- Predicate asserting that a boolean sign sequence matches a pattern with optional wildcards
(`none` representing $*$). -/
def MatchesSignPattern : List Bool → List (Option Bool) → Prop
  | [], [] => True
  | _ :: bs, none :: ps => MatchesSignPattern bs ps
  | b :: bs, some p :: ps => b = p ∧ MatchesSignPattern bs ps
  | _, _ => False

/-- File-local decidability instance for `MatchesSignPattern`. -/
local instance instDecidableMatchesSignPatternCubeTables :
    ∀ (l : List Bool) (pat : List (Option Bool)), Decidable (MatchesSignPattern l pat)
  | [], [] => isTrue trivial | [], _ :: _ => isFalse not_false | _ :: _, [] => isFalse not_false
  | _ :: bs, none :: ps => instDecidableMatchesSignPatternCubeTables bs ps
  | b :: bs, some p :: ps =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (b = p)))
      (instDecidableMatchesSignPatternCubeTables bs ps)

private lemma eq_of_imposedSignList_eq_some {O : GridOrientation 3} [DecidableRel O.arc]
    {π : List ℕ} {χ : Finset ℕ → Bool} (h : ImposesCubeSigns O π χ)
    {Q : List ℕ} {b : Bool} (himp : imposedSignList O π Q = some b) :
    χ Q.toFinset = b := by
  unfold imposedSignList at himp
  rcases hfind : cube3Edges.find? (fun e ↦ sameElemList (edgeFourList π e) Q) with _ | e
  · simp [hfind] at himp
  · rw [hfind] at himp
    have he_mem : e ∈ cube3Edges := List.mem_of_find?_eq_some hfind
    have hsame : sameElemList (edgeFourList π e) Q = true :=
      List.find?_some (p := fun e' ↦ sameElemList (edgeFourList π e') Q) hfind
    have hQ : (edgeFourList π e).toFinset = Q.toFinset :=
      toFinset_eq_of_sameElemList hsame
    have hQ1 : ({cubePermApply π (e.2.1 0), cubePermApply π (e.2.1 1),
        cubePermApply π (e.2.1 2), cubePermApply π (e.2.2 e.1)} : Finset ℕ) = Q.toFinset := by
      simpa [edgeFourList] using hQ
    rcases mem_cube3Edges_props e he_mem with ⟨hu, hv, hadj, hadj_symm⟩
    have hQ2 : ({cubePermApply π (e.2.2 0), cubePermApply π (e.2.2 1),
        cubePermApply π (e.2.2 2), cubePermApply π (e.2.1 e.1)} : Finset ℕ) = Q.toFinset := by
      rw [← hQ1]
      rcases e with ⟨d, u, v⟩
      dsimp only at hadj ⊢
      fin_cases d
      · rw [hadj.2 1 (by decide), hadj.2 2 (by decide)]; ext x; simp; tauto
      · rw [hadj.2 0 (by decide), hadj.2 2 (by decide)]; ext x; simp; tauto
      · rw [hadj.2 0 (by decide), hadj.2 1 (by decide)]; ext x; simp; tauto
    dsimp only at himp
    split_ifs at himp with harc₁ hlt₁ hgt₁ harc₂ hlt₂ hgt₂
    · simp only [Option.some.injEq] at himp; subst himp
      exact (h e.1 e.2.1 hu e.2.2 hv hadj harc₁).elim (fun ⟨_, hc⟩ ↦ hQ1 ▸ hc)
        fun ⟨hgt, _⟩ ↦ False.elim (lt_asymm hlt₁ hgt)
    · simp only [Option.some.injEq] at himp; subst himp
      exact (h e.1 e.2.1 hu e.2.2 hv hadj harc₁).elim
        (fun ⟨hlt, _⟩ ↦ False.elim (lt_asymm hlt hgt₁)) fun ⟨_, hc⟩ ↦ hQ1 ▸ hc
    · simp only [Option.some.injEq] at himp; subst himp
      exact (h e.1 e.2.2 hv e.2.1 hu hadj_symm harc₂).elim (fun ⟨_, hc⟩ ↦ hQ2 ▸ hc)
        fun ⟨hgt, _⟩ ↦ False.elim (lt_asymm hlt₂ hgt)
    · simp only [Option.some.injEq] at himp; subst himp
      exact (h e.1 e.2.2 hv e.2.1 hu hadj_symm harc₂).elim
        (fun ⟨hlt, _⟩ ↦ False.elim (lt_asymm hlt hgt₂)) fun ⟨_, hc⟩ ↦ hQ2 ▸ hc

private lemma matchesSignPattern_map {α : Type*} (f : α → Bool) (g : α → Option Bool)
    (h : ∀ x, ∀ b, g x = some b → f x = b) :
    ∀ l : List α, MatchesSignPattern (l.map f) (l.map g)
  | [] => trivial
  | x :: xs => by
    simp only [List.map_cons]
    rcases hg : g x with _ | b
    · exact matchesSignPattern_map f g h xs
    · exact ⟨h x b hg, matchesSignPattern_map f g h xs⟩

/-- Validity predicate for a row $(\pi, A, \text{pat})$ of Appendix Tables 1, 2, and 3:
$A$ is a strictly increasing 5-element list in $\{1, 2, 3, 4, 5, 6\}$,
`imposedSignPatternList O π A = pat`, and every boolean sequence of length $5$ matching `pat` has
at least $2$ sign changes. -/
def ValidTableRow (O : GridOrientation 3) [DecidableRel O.arc]
    (row : List ℕ × List ℕ × List (Option Bool)) : Prop :=
  (∀ x ∈ row.2.1, x ∈ ([1, 2, 3, 4, 5, 6] : List ℕ)) ∧
  row.2.1.Pairwise (· < ·) ∧
  row.2.1.length = 5 ∧
  imposedSignPatternList O row.1 row.2.1 = row.2.2 ∧
  ∀ b₀ b₁ b₂ b₃ b₄ : Bool,
    MatchesSignPattern [b₀, b₁, b₂, b₃, b₄] row.2.2 →
      2 ≤ signChanges [b₀, b₁, b₂, b₃, b₄]

/-- File-local decidability instance for `ValidTableRow`. -/
local instance instDecidableValidTableRowCubeTables (O : GridOrientation 3)
    [DecidableRel O.arc] (row : List ℕ × List ℕ × List (Option Bool)) :
    Decidable (ValidTableRow O row) := by
  unfold ValidTableRow; infer_instance

private lemma not_isSignotope_of_validTableRow {O : GridOrientation 3} [DecidableRel O.arc]
    {row : List ℕ × List ℕ × List (Option Bool)} (hv : ValidTableRow O row)
    {χ : Finset ℕ → Bool} (himp : ImposesCubeSigns O row.1 χ) :
    ¬IsSignotope 4 {1, 2, 3, 4, 5, 6} χ := by
  rcases hv with ⟨hsub_list, hpair, hlen, hpat, hchanges⟩
  obtain ⟨a₁, a₂, a₃, a₄, a₅, hA⟩ : ∃ a₁ a₂ a₃ a₄ a₅, row.2.1 = [a₁, a₂, a₃, a₄, a₅] := by
    rcases h : row.2.1 with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, _ | ⟨a₅, _ | _⟩⟩⟩⟩⟩ <;>
      try (exfalso; simp only [h, List.length_cons, List.length_nil] at hlen; omega)
    exact ⟨a₁, a₂, a₃, a₄, a₅, rfl⟩
  rw [hA] at hsub_list hpair hpat
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true] at hpair
  have h12 : a₁ < a₂ := hpair.1.1; have h23 : a₂ < a₃ := hpair.2.1.1
  have h34 : a₃ < a₄ := hpair.2.2.1.1; have h45 : a₄ < a₅ := hpair.2.2.2.1.1
  let Aset : Finset ℕ := {a₁, a₂, a₃, a₄, a₅}
  have hsub : Aset ⊆ {1, 2, 3, 4, 5, 6} := fun x hx ↦ by
    simpa using hsub_list x (by simpa [Aset] using hx)
  have hcard : #Aset = 5 := by rw [← length_sortedList, sortedList_quint h12 h23 h34 h45]; rfl
  have hseq : signSeq χ Aset = (List.range ([a₁, a₂, a₃, a₄, a₅].length)).map
      (fun i ↦ χ (([a₁, a₂, a₃, a₄, a₅].eraseIdx i).toFinset)) := by
    have hto4 (x₁ x₂ x₃ x₄ : ℕ) :
        ([x₁, x₂, x₃, x₄] : List ℕ).toFinset = {x₁, x₂, x₃, x₄} := by ext; simp
    rw [signSeq_quint χ h12 h23 h34 h45]
    change [χ {a₂, a₃, a₄, a₅}, χ {a₁, a₃, a₄, a₅}, χ {a₁, a₂, a₄, a₅},
        χ {a₁, a₂, a₃, a₅}, χ {a₁, a₂, a₃, a₄}] =
      [χ ([a₂, a₃, a₄, a₅] : List ℕ).toFinset, χ ([a₁, a₃, a₄, a₅] : List ℕ).toFinset,
       χ ([a₁, a₂, a₄, a₅] : List ℕ).toFinset, χ ([a₁, a₂, a₃, a₅] : List ℕ).toFinset,
       χ ([a₁, a₂, a₃, a₄] : List ℕ).toFinset]
    simp only [hto4]
  have hmatch : MatchesSignPattern (signSeq χ Aset) row.2.2 := by
    rw [hseq, ← hpat, imposedSignPatternList]
    exact matchesSignPattern_map (fun i ↦ χ (([a₁, a₂, a₃, a₄, a₅].eraseIdx i).toFinset))
      (fun i ↦ imposedSignList O row.1 ([a₁, a₂, a₃, a₄, a₅].eraseIdx i))
      (fun _ _ h ↦ eq_of_imposedSignList_eq_some himp h) (List.range 5)
  intro hsig; have hmono : signChanges (signSeq χ Aset) ≤ 1 := hsig Aset hsub hcard
  rw [signSeq_quint χ h12 h23 h34 h45] at hmatch hmono
  have h2 := hchanges _ _ _ _ _ hmatch; omega

/-- Shorthand for `some true` ($+$) in the sign patterns of Appendix Tables 1–3. -/
abbrev sP : Option Bool := some true
/-- Shorthand for `some false` ($-$) in the sign patterns of Appendix Tables 1–3. -/
abbrev sM : Option Bool := some false
/-- Shorthand for `none` ($*$) in the sign patterns of Appendix Tables 1–3. -/
abbrev sU : Option Bool := none

/-- Shorthand 5-tuple `[2, 3, 4, 5, 6]` in Appendix Tables 1–3. -/
abbrev q1 : List ℕ := [2, 3, 4, 5, 6]
/-- Shorthand 5-tuple `[1, 3, 4, 5, 6]` in Appendix Tables 1–3. -/
abbrev q2 : List ℕ := [1, 3, 4, 5, 6]
/-- Shorthand 5-tuple `[1, 2, 4, 5, 6]` in Appendix Tables 1–3. -/
abbrev q3 : List ℕ := [1, 2, 4, 5, 6]
/-- Shorthand 5-tuple `[1, 2, 3, 5, 6]` in Appendix Tables 1–3. -/
abbrev q4 : List ℕ := [1, 2, 3, 5, 6]
/-- Shorthand 5-tuple `[1, 2, 3, 4, 6]` in Appendix Tables 1–3. -/
abbrev q5 : List ℕ := [1, 2, 3, 4, 6]
/-- Shorthand 5-tuple `[1, 2, 3, 4, 5]` in Appendix Tables 1–3. -/
abbrev q6 : List ℕ := [1, 2, 3, 4, 5]

/-- List of the 48 hyperoctahedral permutations in $S_2 \wr S_3$ matching Appendix Tables 1–3. -/
def tablePerms : List (List ℕ) :=
  [[1,2,3,4,5,6], [1,2,3,4,6,5], [1,2,4,3,5,6], [1,2,4,3,6,5], [1,2,5,6,3,4], [1,2,6,5,3,4],
   [1,2,5,6,4,3], [1,2,6,5,4,3], [2,1,3,4,5,6], [2,1,3,4,6,5], [2,1,4,3,5,6], [2,1,4,3,6,5],
   [2,1,5,6,3,4], [2,1,6,5,3,4], [2,1,5,6,4,3], [2,1,6,5,4,3], [3,4,1,2,5,6], [3,4,1,2,6,5],
   [4,3,1,2,5,6], [4,3,1,2,6,5], [5,6,1,2,3,4], [6,5,1,2,3,4], [5,6,1,2,4,3], [6,5,1,2,4,3],
   [3,4,2,1,5,6], [3,4,2,1,6,5], [4,3,2,1,5,6], [4,3,2,1,6,5], [5,6,2,1,3,4], [6,5,2,1,3,4],
   [5,6,2,1,4,3], [6,5,2,1,4,3], [3,4,5,6,1,2], [3,4,6,5,1,2], [4,3,5,6,1,2], [4,3,6,5,1,2],
   [5,6,3,4,1,2], [6,5,3,4,1,2], [5,6,4,3,1,2], [6,5,4,3,1,2], [3,4,5,6,2,1], [3,4,6,5,2,1],
   [4,3,5,6,2,1], [4,3,6,5,2,1], [5,6,3,4,2,1], [6,5,3,4,2,1], [5,6,4,3,2,1], [6,5,4,3,2,1]]

/-- All 48 rows of **Table 1** (`\label{app:tbl:pl:violated_sequences_first_cube}`, Appendix A)
listing for each $\pi \in S_2 \wr S_3$ a $5$-tuple and its violating sign sequence for
$\mathrm{NAC}_1$. -/
def table1Rows : List (List ℕ × List ℕ × List (Option Bool)) :=
  tablePerms.zip
   [(q1,[sU,sM,sP,sM,sM]), (q2,[sU,sP,sM,sP,sP]), (q6,[sP,sM,sP,sP,sU]), (q6,[sP,sM,sP,sP,sU]),
    (q2,[sU,sP,sP,sM,sP]), (q4,[sP,sM,sU,sP,sP]), (q1,[sU,sM,sM,sP,sM]), (q4,[sP,sM,sU,sP,sP]),
    (q2,[sU,sM,sP,sM,sM]), (q1,[sU,sP,sM,sP,sP]), (q6,[sM,sP,sM,sM,sU]), (q6,[sM,sP,sM,sM,sU]),
    (q1,[sU,sP,sP,sM,sP]), (q4,[sM,sP,sU,sM,sM]), (q2,[sU,sM,sM,sP,sM]), (q4,[sM,sP,sU,sM,sM]),
    (q6,[sP,sP,sM,sP,sU]), (q6,[sP,sP,sM,sP,sU]), (q6,[sM,sM,sP,sM,sU]), (q6,[sM,sM,sP,sM,sU]),
    (q5,[sM,sP,sM,sM,sU]), (q6,[sM,sP,sM,sM,sU]), (q6,[sP,sM,sP,sP,sU]), (q5,[sP,sM,sP,sP,sU]),
    (q3,[sP,sM,sU,sP,sP]), (q4,[sM,sP,sU,sM,sM]), (q4,[sP,sM,sU,sP,sP]), (q3,[sM,sP,sU,sM,sM]),
    (q5,[sP,sM,sP,sP,sU]), (q6,[sP,sM,sP,sP,sU]), (q6,[sM,sP,sM,sM,sU]), (q5,[sM,sP,sM,sM,sU]),
    (q4,[sP,sP,sU,sM,sP]), (q4,[sM,sM,sU,sP,sM]), (q3,[sP,sP,sU,sM,sP]), (q3,[sM,sM,sU,sP,sM]),
    (q6,[sP,sP,sM,sP,sU]), (q5,[sP,sP,sM,sP,sU]), (q6,[sM,sM,sP,sM,sU]), (q5,[sM,sM,sP,sM,sU]),
    (q3,[sM,sM,sU,sP,sM]), (q3,[sP,sP,sU,sM,sP]), (q4,[sM,sM,sU,sP,sM]), (q4,[sP,sP,sU,sM,sP]),
    (q5,[sM,sM,sP,sM,sU]), (q6,[sM,sM,sP,sM,sU]), (q5,[sP,sP,sM,sP,sU]), (q6,[sP,sP,sM,sP,sU])]

/-- All 48 rows of **Table 2** (`\label{app:tbl:pl:violated_sequences_second_cube}`, Appendix A)
listing for each $\pi \in S_2 \wr S_3$ a $5$-tuple and its violating sign sequence for
$\mathrm{NAC}_2$. -/
def table2Rows : List (List ℕ × List ℕ × List (Option Bool)) :=
  tablePerms.zip
   [(q4,[sP,sM,sU,sP,sP]), (q3,[sP,sM,sU,sP,sP]), (q3,[sP,sM,sU,sP,sP]), (q4,[sP,sM,sU,sP,sP]),
    (q6,[sP,sM,sP,sP,sU]), (q5,[sP,sM,sP,sP,sU]), (q5,[sP,sM,sP,sP,sU]), (q6,[sP,sM,sP,sP,sU]),
    (q4,[sM,sP,sU,sM,sM]), (q3,[sM,sP,sU,sM,sM]), (q3,[sM,sP,sU,sM,sM]), (q4,[sM,sP,sU,sM,sM]),
    (q6,[sM,sP,sM,sM,sU]), (q5,[sM,sP,sM,sM,sU]), (q5,[sM,sP,sM,sM,sU]), (q6,[sM,sP,sM,sM,sU]),
    (q3,[sM,sP,sU,sM,sM]), (q4,[sM,sP,sU,sM,sM]), (q4,[sM,sP,sU,sM,sM]), (q3,[sM,sP,sU,sM,sM]),
    (q5,[sM,sP,sM,sM,sU]), (q6,[sM,sP,sM,sM,sU]), (q6,[sM,sP,sM,sM,sU]), (q5,[sM,sP,sM,sM,sU]),
    (q3,[sP,sM,sU,sP,sP]), (q4,[sP,sM,sU,sP,sP]), (q4,[sP,sM,sU,sP,sP]), (q3,[sP,sM,sU,sP,sP]),
    (q5,[sP,sM,sP,sP,sU]), (q6,[sP,sM,sP,sP,sU]), (q6,[sP,sM,sP,sP,sU]), (q5,[sP,sM,sP,sP,sU]),
    (q5,[sP,sP,sM,sP,sU]), (q6,[sP,sP,sM,sP,sU]), (q5,[sM,sM,sP,sM,sU]), (q6,[sM,sM,sP,sM,sU]),
    (q6,[sM,sM,sP,sM,sU]), (q5,[sM,sM,sP,sM,sU]), (q6,[sP,sP,sM,sP,sU]), (q5,[sP,sP,sM,sP,sU]),
    (q6,[sP,sP,sM,sP,sU]), (q5,[sP,sP,sM,sP,sU]), (q6,[sM,sM,sP,sM,sU]), (q5,[sM,sM,sP,sM,sU]),
    (q5,[sM,sM,sP,sM,sU]), (q6,[sM,sM,sP,sM,sU]), (q5,[sP,sP,sM,sP,sU]), (q6,[sP,sP,sM,sP,sU])]

/-- All 48 rows of **Table 3** (`\label{app:tbl:pl:violated_sequences_admissible_cube}`,
Appendix B) listing for each $\pi \in S_2 \wr S_3$ a $5$-tuple and its violating sign sequence for
`fig8Cube` (Figure 8). -/
def table3Rows : List (List ℕ × List ℕ × List (Option Bool)) :=
  tablePerms.zip
   [(q6,[sM,sP,sM,sM,sU]), (q6,[sM,sM,sP,sM,sU]), (q5,[sP,sP,sM,sP,sU]), (q6,[sP,sP,sM,sP,sU]),
    (q4,[sM,sP,sU,sM,sM]), (q3,[sP,sP,sU,sM,sP]), (q4,[sM,sM,sU,sP,sM]), (q4,[sP,sP,sU,sM,sP]),
    (q6,[sP,sM,sP,sP,sU]), (q5,[sP,sM,sP,sP,sU]), (q4,[sP,sP,sU,sM,sP]), (q4,[sM,sM,sU,sP,sM]),
    (q5,[sP,sP,sM,sP,sU]), (q6,[sP,sP,sM,sP,sU]), (q5,[sM,sM,sP,sM,sU]), (q6,[sM,sM,sP,sM,sU]),
    (q4,[sP,sP,sU,sM,sP]), (q4,[sM,sM,sU,sP,sM]), (q5,[sM,sP,sM,sM,sU]), (q6,[sM,sP,sM,sM,sU]),
    (q6,[sP,sP,sM,sP,sU]), (q5,[sP,sP,sM,sP,sU]), (q6,[sM,sM,sP,sM,sU]), (q5,[sM,sM,sP,sM,sU]),
    (q6,[sM,sM,sP,sM,sU]), (q5,[sM,sM,sP,sM,sU]), (q6,[sP,sP,sM,sP,sU]), (q6,[sP,sM,sP,sP,sU]),
    (q4,[sM,sM,sU,sP,sM]), (q4,[sP,sP,sU,sM,sP]), (q3,[sM,sM,sU,sP,sM]), (q4,[sP,sM,sU,sP,sP]),
    (q5,[sP,sM,sP,sP,sU]), (q6,[sP,sM,sP,sP,sU]), (q2,[sU,sP,sM,sP,sP]), (q3,[sP,sM,sU,sP,sP]),
    (q3,[sP,sM,sU,sP,sP]), (q1,[sU,sM,sP,sM,sM]), (q6,[sP,sM,sP,sP,sU]), (q5,[sP,sM,sP,sP,sU]),
    (q5,[sM,sP,sM,sM,sU]), (q6,[sM,sP,sM,sM,sU]), (q1,[sU,sP,sM,sP,sP]), (q3,[sM,sP,sU,sM,sM]),
    (q3,[sM,sP,sU,sM,sM]), (q2,[sU,sM,sP,sM,sM]), (q6,[sM,sP,sM,sM,sU]), (q5,[sM,sP,sM,sM,sU])]

/-- Machine verification of all 48 rows of **Table 1**
(`\label{app:tbl:pl:violated_sequences_first_cube}`, Appendix A) for $\mathrm{NAC}_1$. -/
theorem table1Rows_valid :
    (∀ π ∈ hyperoctahedralList, π ∈ table1Rows.map Prod.fst) ∧
      ∀ row ∈ table1Rows, ValidTableRow nac1 row := by decide

/-- Machine verification of all 48 rows of **Table 2**
(`\label{app:tbl:pl:violated_sequences_second_cube}`, Appendix A) for $\mathrm{NAC}_2$. -/
theorem table2Rows_valid :
    (∀ π ∈ hyperoctahedralList, π ∈ table2Rows.map Prod.fst) ∧
      ∀ row ∈ table2Rows, ValidTableRow nac2 row := by decide

/-- Machine verification of all 48 rows of **Table 3**
(`\label{app:tbl:pl:violated_sequences_admissible_cube}`, Appendix B) for `fig8Cube`. -/
theorem table3Rows_valid :
    (∀ π ∈ hyperoctahedralList, π ∈ table3Rows.map Prod.fst) ∧
      ∀ row ∈ table3Rows, ValidTableRow fig8Cube row := by decide

private lemma not_isGridIso_of_validTable {O : GridOrientation 3} [DecidableRel O.arc]
    {rows : List (List ℕ × List ℕ × List (Option Bool))}
    (hvalid : (∀ π ∈ hyperoctahedralList, π ∈ rows.map Prod.fst) ∧
      ∀ row ∈ rows, ValidTableRow O row)
    (B : BlockSignotope 3) :
    ¬IsGridIso B.inducedOrientation B.toSubgrid O cube3Subgrid := by
  intro hiso; rcases hiso.symm with ⟨e⟩
  rcases B.exists_mem_hyperoctahedralGroup_of_gridIso O e with ⟨π, hπ, χ₀, hχ₀, himp⟩
  rcases List.mem_map.mp (hvalid.1 π hπ) with ⟨row, hrow, rfl⟩
  exact not_isSignotope_of_validTableRow (hvalid.2 row hrow) himp hχ₀

/-- No rank-4 block signotope $B : \mathrm{BlockSignotope}\ 3$ induces a grid orientation
isomorphic to $\mathrm{NAC}_1$ (Section 3.1, lines 368–374 and Appendix A, Table 1). -/
theorem BlockSignotope.not_isGridIso_nac1 (B : BlockSignotope 3) :
    ¬IsGridIso B.inducedOrientation B.toSubgrid nac1 cube3Subgrid :=
  not_isGridIso_of_validTable table1Rows_valid B

/-- No rank-4 block signotope $B : \mathrm{BlockSignotope}\ 3$ induces a grid orientation
isomorphic to $\mathrm{NAC}_2$ (Section 3.1, lines 368–374 and Appendix A, Table 2). -/
theorem BlockSignotope.not_isGridIso_nac2 (B : BlockSignotope 3) :
    ¬IsGridIso B.inducedOrientation B.toSubgrid nac2 cube3Subgrid :=
  not_isGridIso_of_validTable table2Rows_valid B

/-- No rank-4 block signotope $B : \mathrm{BlockSignotope}\ 3$ induces a grid orientation
isomorphic to `fig8Cube` (Section 3.1, lines 383–390 and Appendix B, Table 3). -/
theorem BlockSignotope.not_isGridIso_fig8Cube (B : BlockSignotope 3) :
    ¬IsGridIso B.inducedOrientation B.toSubgrid fig8Cube cube3Subgrid :=
  not_isGridIso_of_validTable table3Rows_valid B

private lemma not_containsOrientation_of_not_isGridIso_cube3 {r : ℕ} (B : BlockSignotope r)
    {O : GridOrientation 3}
    (hnot : ∀ B₃ : BlockSignotope 3, ¬IsGridIso B₃.inducedOrientation B₃.toSubgrid O cube3Subgrid) :
    ¬ContainsOrientation B.inducedOrientation B.toSubgrid O cube3Subgrid := by
  rintro ⟨S, hS, ⟨e⟩⟩
  have haux : ∀ (d : ℕ) (hd : d = 3) (B₃ : BlockSignotope d),
      ¬IsGridIso B₃.inducedOrientation B₃.toSubgrid O cube3Subgrid := by
    rintro d rfl B₃; exact hnot B₃
  exact haux S.gridDim (e.gridDim_eq.trans cube3Subgrid_gridDim) (B.contractToGridDim S hS)
    ⟨(B.gridIsoContractToGridDim S hS).symm.trans e⟩

/-- For any block signotope $B : \mathrm{BlockSignotope}\ r$, the induced grid orientation
$\mathcal{O}_\chi$ does not contain $\mathrm{NAC}_1$ (Section 3.1, lines 364–374). -/
theorem BlockSignotope.not_containsOrientation_nac1 {r : ℕ} (B : BlockSignotope r) :
    ¬ContainsOrientation B.inducedOrientation B.toSubgrid nac1 cube3Subgrid :=
  not_containsOrientation_of_not_isGridIso_cube3 B BlockSignotope.not_isGridIso_nac1

/-- For any block signotope $B : \mathrm{BlockSignotope}\ r$, the induced grid orientation
$\mathcal{O}_\chi$ does not contain $\mathrm{NAC}_2$ (Section 3.1, lines 364–374). -/
theorem BlockSignotope.not_containsOrientation_nac2 {r : ℕ} (B : BlockSignotope r) :
    ¬ContainsOrientation B.inducedOrientation B.toSubgrid nac2 cube3Subgrid :=
  not_containsOrientation_of_not_isGridIso_cube3 B BlockSignotope.not_isGridIso_nac2

/-- For any block signotope $B : \mathrm{BlockSignotope}\ r$, the induced grid orientation
$\mathcal{O}_\chi$ does not contain `fig8Cube` (Section 3.1, lines 383–390). -/
theorem BlockSignotope.not_containsOrientation_fig8Cube {r : ℕ} (B : BlockSignotope r) :
    ¬ContainsOrientation B.inducedOrientation B.toSubgrid fig8Cube cube3Subgrid :=
  not_containsOrientation_of_not_isGridIso_cube3 B BlockSignotope.not_isGridIso_fig8Cube

end Papers.arxiv_2604_04097
