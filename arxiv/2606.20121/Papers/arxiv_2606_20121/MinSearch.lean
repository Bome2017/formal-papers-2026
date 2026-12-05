module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghilain Bergeron, Vincent Trélat, "BARReL:
   a modern backend for Atelier B in Lean", arXiv:2606.20121, https://arxiv.org/abs/2606.20121.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Papers.arxiv_2606_20121.Builtins

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Case Study: Three-Level B Refinement Chain for Minimum Search

This module formalizes the complete three-level B refinement chain evaluated in Section 4 of
Bergeron and Trélat, *"BARReL: a modern backend for Atelier B in Lean"* (`arXiv:2606.20121`,
`main.tex:867-1077`):

1. **Abstract specification `MinSearch`** (Listing `lst:minsearch-mch`, `main.tex:888-924`) and its
   step invariant-preservation obligation (Listing `lst:minsearch-step-goal`, `main.tex:935-945`).
2. **First refinement `MinSearch_r1`** (Listing `lst:minsearch-r1-step`, `main.tex:954-961`),
   tightening `step` to add a single fresh element and update `m` incrementally.
3. **Second refinement `MinSearch_r2`** (Listing `lst:minsearch-r2`, `main.tex:978-1013`),
   enumerating `S` via a total injection `tab ∈ (1 .. n) ↣ S` with `n = card(S)` and
   `ran(tab) = S`, and scanning `tab` with an index `i` and candidate minimum `mc`.

Each machine is modeled as a labelled transition system (`Cslib.LTS`) with operation labels
`MinSearchLabel`, and both refinement steps are verified both at the level of individual B proof
obligations / well-definedness (WD) conditions and as formal forward simulations
(`Cslib.LTS.IsSimulation`), composed via `Cslib.LTS.IsSimulation.comp` and lifted to multi-step
executions via `Cslib.LTS.IsSimulation.sim_trace`.

## Main definitions

- `MinSearchLabel`: observable operation labels (`step` and `searchMin mi`).
- `MinSearchState`, `MinSearchInv`, `minSearchInit`, `minSearchStep`, `minSearchLTS`:
  abstract machine `MinSearch`.
- `minSearchR1Step`, `minSearchR1LTS`, `minSearchR1Glue`: first refinement `MinSearch_r1`.
- `MinSearchR2Props`, `MinSearchR2State`, `MinSearchR2Inv`, `minSearchR2Init`, `minSearchR2Step`,
  `minSearchR2LTS`, `minSearchR2Glue`: second refinement `MinSearch_r2`.

## Main results

- `minSearch_init_inv`, `minSearch_step_done_union_mem_fin1`, `minSearch_step_inv`,
  `minSearch_searchMin_correct`: proof obligations of `MinSearch`.
- `minSearchR1_step_inv`, `minSearchR1_step_simulates`, `minSearchR1_isSimulation`:
  proof obligations and simulation theorem for `MinSearch_r1`.
- `exists_minSearchR2Props`, `minSearchR2_init_simulates`, `minSearchR2_done_eq_iff`,
  `minSearchR2_step_simulates`, `minSearchR2_isSimulation_r1`:
  feasibility, proof obligations, and simulation theorem for `MinSearch_r2`.
- `minSearchR2_isSimulation_abstract`, `minSearchR2_trace_simulates_abstract`,
  `minSearchR2_terminates_with_min`: end-to-end composed refinement and correctness.
- `nonvacuity_minSearch_chain`, `nonvacuity_partial_operators`: concrete non-degenerate
  intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2606_20121

/-! ### Shared operation labels -/

/-- Observable operation labels for the `MinSearch` refinement chain: an internal `step`
transition or a `search_min` query returning `mi : ℤ`. -/
inductive MinSearchLabel where
  /-- One execution of operation `step`. -/
  | step
  /-- Execution of `mi <-- search_min` returning `mi`. -/
  | searchMin (mi : ℤ)
  deriving DecidableEq

/-! ### Level 0: Abstract specification `MinSearch` (`main.tex:883-950`) -/

/-- State of the abstract B machine `MinSearch` and its first refinement `MinSearch_r1`
(`VARIABLES done, m`, `main.tex:894`). -/
@[ext]
structure MinSearchState where
  /-- Explored non-empty subset `done ⊆ S`. -/
  done : Set ℤ
  /-- Current minimum candidate `m = min(done)`. -/
  m : ℤ

/-- Inductive invariant of `MinSearch` (`main.tex:895-898`):
`done ∈ FIN₁(S) ∧ m ∈ S ∧ m = min(done)`. -/
structure MinSearchInv (S : Set ℤ) (st : MinSearchState) : Prop where
  /-- `done ∈ FIN₁(S)`. -/
  done_fin1 : st.done ∈ bFin1 S
  /-- `m ∈ S`. -/
  m_mem : st.m ∈ S
  /-- `m = min(done)`, using the explicit WD proof derived from `done ∈ FIN₁(S)`. -/
  m_eq_min : st.m = bMin st.done (minWD_of_finite done_fin1)

/-- Initialisation relation of `MinSearch` (`main.tex:899-903`):
`ANY x WHERE x ∈ S THEN done := {x} || m := x END`. -/
def minSearchInit (S : Set ℤ) (st : MinSearchState) : Prop :=
  ∃ x ∈ S, st = ⟨{x}, x⟩

/-- Transition relation for `MinSearch.step` (`main.tex:913-921`). -/
def minSearchStep (S : Set ℤ) (st st' : MinSearchState) : Prop :=
  (st.done ≠ S ∧ ∃ add ∈ bFin1 (S \ st.done),
    ∃ wd : MinWD (st.done ∪ add), st' = ⟨st.done ∪ add, bMin (st.done ∪ add) wd⟩) ∨
  (st.done = S ∧ st' = st)

/-- Transition relation for `MinSearch.search_min` (`main.tex:909-912`):
`PRE done = S THEN mi := m END`. -/
def minSearchOutput (S : Set ℤ) (st : MinSearchState) (mi : ℤ) (st' : MinSearchState) : Prop :=
  st.done = S ∧ mi = st.m ∧ st' = st

/-- Labelled transition system (`Cslib.LTS`) of the abstract machine `MinSearch`. -/
def minSearchLTS (S : Set ℤ) : Cslib.LTS MinSearchState MinSearchLabel where
  Tr st μ st' :=
    match μ with
    | .step => minSearchStep S st st'
    | .searchMin mi => minSearchOutput S st mi st'

/-- Feasibility of `MinSearch` initialisation for any `S ∈ FIN₁(INTEGER)`. -/
theorem minSearch_init_nonempty {S : Set ℤ} (hS : S ∈ bFin1 bInteger) :
    ∃ st, minSearchInit S st := by
  rcases nonempty_of_mem_bFin1 hS with ⟨x, hx⟩
  exact ⟨⟨{x}, x⟩, x, hx, rfl⟩

/-- `MinSearch` initialisation establishes `MinSearchInv` (`main.tex:899-903`). -/
theorem minSearch_init_inv {S : Set ℤ} {st : MinSearchState} (hinit : minSearchInit S st) :
    MinSearchInv S st := by
  rcases hinit with ⟨x, hx, rfl⟩
  have hfin1 : ({x} : Set ℤ) ∈ bFin1 S :=
    mem_bFin1.mpr ⟨Set.singleton_subset_iff.mpr hx, Set.finite_singleton x,
      Set.singleton_nonempty x⟩
  refine ⟨hfin1, hx, ?_⟩
  exact (bMin_singleton (a := x)).symm

/-- First conjunct of invariant preservation for `MinSearch.step`
(Listing `lst:minsearch-step-goal`, `main.tex:935-945`):
if `done ∈ FIN₁(S)` and `add ∈ FIN₁(S \ done)`, then `done ∪ add ∈ FIN₁(S)`. -/
theorem minSearch_step_done_union_mem_fin1 {S done add : Set ℤ}
    (hdone : done ∈ bFin1 S) (hadd : add ∈ bFin1 (S \ done)) :
    done ∪ add ∈ bFin1 S := by
  refine mem_bFin1.mpr ⟨?_, ?_, ?_⟩
  · exact Set.union_subset (subset_of_mem_bFin1 hdone)
      ((subset_of_mem_bFin1 hadd).trans Set.sdiff_subset)
  · exact (finite_of_mem_bFin1 hdone).union (finite_of_mem_bFin1 hadd)
  · exact (nonempty_of_mem_bFin1 hdone).inl

/-- Well-definedness side obligation for `min(done ∪ add)` in `MinSearch.step`
(`main.tex:919, 947`). -/
theorem minSearch_step_wd {S done add : Set ℤ}
    (hdone : done ∈ bFin1 S) (hadd : add ∈ bFin1 (S \ done)) :
    MinWD (done ∪ add) :=
  minWD_of_finite (minSearch_step_done_union_mem_fin1 hdone hadd)

/-- Second conjunct of invariant preservation for `MinSearch.step`: `min(done ∪ add) ∈ S`. -/
theorem minSearch_step_min_mem {S done add : Set ℤ}
    (hdone : done ∈ bFin1 S) (hadd : add ∈ bFin1 (S \ done)) :
    bMin (done ∪ add) (minSearch_step_wd hdone hadd) ∈ S :=
  subset_of_mem_bFin1 (minSearch_step_done_union_mem_fin1 hdone hadd)
    (bMin_mem (minSearch_step_wd hdone hadd))

/-- Full invariant preservation for `MinSearch.step`. -/
theorem minSearch_step_inv {S : Set ℤ} {st st' : MinSearchState}
    (hinv : MinSearchInv S st) (hstep : minSearchStep S st st') :
    MinSearchInv S st' := by
  rcases hstep with ⟨_, add, hadd, wd, rfl⟩ | ⟨_, rfl⟩
  · have hfin1 : st.done ∪ add ∈ bFin1 S :=
      minSearch_step_done_union_mem_fin1 hinv.done_fin1 hadd
    refine ⟨hfin1, subset_of_mem_bFin1 hfin1 (bMin_mem wd), ?_⟩
    rfl
  · exact hinv

/-- Feasibility of the non-deterministic `ANY add` choice in `MinSearch.step` whenever
`done ≠ S` under `MinSearchInv`. -/
theorem minSearch_step_progress {S : Set ℤ} {st : MinSearchState}
    (hinv : MinSearchInv S st) (hne : st.done ≠ S) :
    ∃ add, add ∈ bFin1 (S \ st.done) := by
  have hsub : st.done ⊆ S := subset_of_mem_bFin1 hinv.done_fin1
  have hssub : st.done ⊂ S := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  rcases Set.exists_of_ssubset hssub with ⟨x, hxS, hxdone⟩
  exact ⟨{x}, mem_bFin1.mpr ⟨Set.singleton_subset_iff.mpr ⟨hxS, hxdone⟩,
    Set.finite_singleton x, Set.singleton_nonempty x⟩⟩

/-- Correctness of `MinSearch.search_min`: when `done = S`, the output `m` equals `min(S)`. -/
theorem minSearch_searchMin_correct {S : Set ℤ} (hS : S ∈ bFin1 bInteger) {st : MinSearchState}
    (hinv : MinSearchInv S st) (hdone : st.done = S) :
    st.m = bMin S (minWD_of_finite hS) := by
  have hEq := hinv.m_eq_min
  subst hdone
  exact hEq

/-! ### Level 1: First refinement `MinSearch_r1` (`main.tex:951-967`) -/

/-- Transition relation for `MinSearch_r1.step` (Listing `lst:minsearch-r1-step`,
`main.tex:954-961`): adds a single fresh element `x ∈ S \ done` and updates `m` incrementally. -/
def minSearchR1Step (S : Set ℤ) (st st' : MinSearchState) : Prop :=
  (st.done ≠ S ∧ ∃ x ∈ S \ st.done,
    st' = ⟨st.done ∪ {x}, if x < st.m then x else st.m⟩) ∨
  (st.done = S ∧ st' = st)

/-- Labelled transition system (`Cslib.LTS`) of the first refinement `MinSearch_r1`. -/
def minSearchR1LTS (S : Set ℤ) : Cslib.LTS MinSearchState MinSearchLabel where
  Tr st μ st' :=
    match μ with
    | .step => minSearchR1Step S st st'
    | .searchMin mi => minSearchOutput S st mi st'

/-- Gluing relation between `MinSearch_r1` and `MinSearch`: identical state satisfying the
abstract invariant. -/
def minSearchR1Glue (S : Set ℤ) (st₁ st₀ : MinSearchState) : Prop :=
  st₁ = st₀ ∧ MinSearchInv S st₁

/-- Simulation witness obligation for `MinSearch_r1.step`: a single fresh element `{x}` belongs
to `FIN₁(S \ done)`. -/
theorem minSearchR1_step_witness_fin1 {S done : Set ℤ} {x : ℤ} (hx : x ∈ S \ done) :
    ({x} : Set ℤ) ∈ bFin1 (S \ done) :=
  mem_bFin1.mpr ⟨Set.singleton_subset_iff.mpr hx, Set.finite_singleton x,
    Set.singleton_nonempty x⟩

/-- Set finiteness obligation for `MinSearch_r1.step`: `done ∪ {x} ∈ FIN₁(S)`. -/
theorem minSearchR1_step_union_singleton_fin1 {S done : Set ℤ} {x : ℤ}
    (hdone : done ∈ bFin1 S) (hx : x ∈ S \ done) :
    done ∪ {x} ∈ bFin1 S :=
  minSearch_step_done_union_mem_fin1 hdone (minSearchR1_step_witness_fin1 hx)

/-- Well-definedness obligation for `min(done ∪ {x})` in `MinSearch_r1.step`. -/
theorem minSearchR1_step_wd {S done : Set ℤ} {x : ℤ}
    (hdone : done ∈ bFin1 S) (hx : x ∈ S \ done) :
    MinWD (done ∪ {x}) :=
  minWD_of_finite (minSearchR1_step_union_singleton_fin1 hdone hx)

/-- Incremental minimum update in the `x < m` branch of `MinSearch_r1.step`. -/
theorem minSearchR1_step_min_lt {S : Set ℤ} {st : MinSearchState} {x : ℤ}
    (hinv : MinSearchInv S st) (hx : x ∈ S \ st.done) (hlt : x < st.m) :
    x = bMin (st.done ∪ {x}) (minSearchR1_step_wd hinv.done_fin1 hx) := by
  rw [bMin_union_singleton (minWD_of_finite hinv.done_fin1), ← hinv.m_eq_min,
    ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]

/-- Incremental minimum update in the `¬ x < m` branch of `MinSearch_r1.step`. -/
theorem minSearchR1_step_min_ge {S : Set ℤ} {st : MinSearchState} {x : ℤ}
    (hinv : MinSearchInv S st) (hx : x ∈ S \ st.done) (hge : ¬ x < st.m) :
    st.m = bMin (st.done ∪ {x}) (minSearchR1_step_wd hinv.done_fin1 hx) := by
  rw [bMin_union_singleton (minWD_of_finite hinv.done_fin1), ← hinv.m_eq_min,
    ite_eq_right_iff.mpr (fun h ↦ (hge h).elim)]

/-- Operation refinement PO: every `MinSearch_r1.step` transition from a valid state is a valid
`MinSearch.step` transition (`main.tex:951-966`). -/
theorem minSearchR1_step_simulates {S : Set ℤ} {st st' : MinSearchState}
    (hinv : MinSearchInv S st) (hstep : minSearchR1Step S st st') :
    minSearchStep S st st' := by
  rcases hstep with ⟨hne, x, hx, rfl⟩ | ⟨heq, rfl⟩
  · refine Or.inl ⟨hne, {x}, minSearchR1_step_witness_fin1 hx,
      minSearchR1_step_wd hinv.done_fin1 hx, ?_⟩
    congr 1
    rw [bMin_union_singleton (minWD_of_finite hinv.done_fin1), ← hinv.m_eq_min]
  · exact Or.inr ⟨heq, rfl⟩

/-- Invariant preservation for `MinSearch_r1.step`. -/
theorem minSearchR1_step_inv {S : Set ℤ} {st st' : MinSearchState}
    (hinv : MinSearchInv S st) (hstep : minSearchR1Step S st st') :
    MinSearchInv S st' :=
  minSearch_step_inv hinv (minSearchR1_step_simulates hinv hstep)

/-- Formal LTS forward simulation theorem: `MinSearch_r1` refines `MinSearch` via
`minSearchR1Glue` (`Cslib.LTS.IsSimulation`). -/
theorem minSearchR1_isSimulation (S : Set ℤ) :
    Cslib.LTS.IsSimulation (minSearchR1LTS S) (minSearchLTS S) (minSearchR1Glue S) := by
  intro st₁ st₀ hglue μ st₁' htr
  rcases hglue with ⟨rfl, hinv⟩
  cases μ with
  | step =>
    exact ⟨st₁', minSearchR1_step_simulates hinv htr, rfl, minSearchR1_step_inv hinv htr⟩
  | searchMin mi =>
    rcases htr with ⟨hdone, hmi, rfl⟩
    exact ⟨st₁', ⟨hdone, hmi, rfl⟩, rfl, hinv⟩

/-! ### Level 2: Second refinement `MinSearch_r2` (`main.tex:968-1019`) -/

/-- `PROPERTIES` clause of `MinSearch_r2` (Listing `lst:minsearch-r2`, `main.tex:982-986`):
`S ∈ FIN₁(INTEGER) ∧ tab ∈ (1..n) ↣ S ∧ n = card(S) ∧ ran(tab) = S`. -/
structure MinSearchR2Props (S : Set ℤ) (n : ℤ) (tab : SetRel ℤ ℤ) : Prop where
  /-- `S ∈ FIN₁(INTEGER)`. -/
  S_fin1 : S ∈ bFin1 bInteger
  /-- `tab ∈ (1 .. n) ↣ S`. -/
  tab_injTFun : tab ∈ bInterval 1 n ↣ S
  /-- `n = card(S)`. -/
  n_eq_card : n = bCard S (cardWD_of_mem_bFin1 S_fin1)
  /-- `ran(tab) = S`. -/
  ran_tab : tab.cod = S

/-- Concrete state of `MinSearch_r2` (`VARIABLES i, mc`, `main.tex:987`). -/
@[ext]
structure MinSearchR2State where
  /-- Current traversal index `i ∈ 1 .. n`. -/
  i : ℤ
  /-- Current minimum candidate `mc`. -/
  mc : ℤ

/-- Gluing invariant of `MinSearch_r2` (Listing `lst:minsearch-r2`, `main.tex:988-993`):
`i ∈ 1..n ∧ m = mc ∧ done = tab[1..i] ∧ mc ∈ tab[1..i] ∧ ∀ jj ∈ 1..i, mc ≤ tab(jj)`. -/
structure MinSearchR2Inv (S : Set ℤ) (n : ℤ) (tab : SetRel ℤ ℤ)
    (abs : MinSearchState) (conc : MinSearchR2State) : Prop where
  /-- `i ∈ 1 .. n`. -/
  i_mem : conc.i ∈ bInterval 1 n
  /-- `m = mc`. -/
  m_eq_mc : abs.m = conc.mc
  /-- `done = tab[1 .. i]`. -/
  done_eq_image : abs.done = tab.image (bInterval 1 conc.i)
  /-- `mc ∈ tab[1 .. i]`. -/
  mc_mem_image : conc.mc ∈ tab.image (bInterval 1 conc.i)
  /-- `∀ jj ∈ 1 .. i, mc ≤ tab(jj)`. -/
  mc_le_all : ∀ jj, jj ∈ bInterval 1 conc.i → ∀ wd : AppWD tab jj, conc.mc ≤ bApp tab jj wd

/-- Existence of valid `MinSearch_r2` constants `(n, tab)` for every `S ∈ FIN₁(INTEGER)`. -/
theorem exists_minSearchR2Props {S : Set ℤ} (hS : S ∈ bFin1 bInteger) :
    ∃ n tab, MinSearchR2Props S n tab := by
  have hfin : S.Finite := finite_of_mem_bFin1 hS
  let F : Finset ℤ := hfin.toFinset
  let e : Fin F.card ≃ { x : ℤ // x ∈ F } := F.equivFin.symm
  let n : ℤ := (F.card : ℤ)
  let tab : SetRel ℤ ℤ := { p | ∃ k : Fin F.card, p.1 = (k.1 : ℤ) + 1 ∧ p.2 = (e k).1 }
  have hn_card : n = bCard S (cardWD_of_mem_bFin1 hS) := by
    rw [bCard_eq_ncard, Set.ncard_eq_toFinset_card S hfin]
  have hsub : tab ⊆ bInterval 1 n ×ˢ S := by
    rintro ⟨a, b⟩ ⟨k, rfl, rfl⟩
    refine ⟨mem_bInterval.mpr ⟨by omega, Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr k.2)⟩,
      hfin.mem_toFinset.mp (e k).2⟩
  have hpf : tab ∈ bInterval 1 n ⇸ S := by
    refine mem_pfun.mpr ⟨hsub, ?_⟩
    rintro x y z ⟨k₁, hx₁, hy⟩ ⟨k₂, hx₂, hz⟩
    dsimp only at hx₁ hy hx₂ hz
    have hk : k₁ = k₂ := Fin.ext (by omega)
    rw [hy, hz, hk]
  have hdom : tab.dom = bInterval 1 n := by
    ext a
    constructor
    · intro ha
      rcases SetRel.mem_dom.mp ha with ⟨b, hab⟩
      exact (hsub hab).1
    · intro ha
      rcases mem_bInterval.mp ha with ⟨h1, hle⟩
      let m : ℕ := (a - 1).toNat
      have hm : m < F.card := by omega
      let k : Fin F.card := ⟨m, hm⟩
      refine SetRel.mem_dom.mpr ⟨(e k).1, k, ?_, rfl⟩
      dsimp only [k, m]
      omega
  have hpinj : tab ∈ bInterval 1 n ⤔ S := by
    refine mem_pinj.mpr ⟨hpf, ?_⟩
    rintro x y z ⟨k₁, hx₁, hz₁⟩ ⟨k₂, hy₂, hz₂⟩
    dsimp only at hx₁ hz₁ hy₂ hz₂
    have heq : e k₁ = e k₂ := Subtype.ext (hz₁.symm.trans hz₂)
    have hk : k₁ = k₂ := e.injective heq
    rw [hx₁, hy₂, hk]
  have hcod : tab.cod = S := by
    ext b
    constructor
    · intro hb
      rcases SetRel.mem_cod.mp hb with ⟨a, k, _, rfl⟩
      exact hfin.mem_toFinset.mp (e k).2
    · intro hb
      let b' : { x : ℤ // x ∈ F } := ⟨b, hfin.mem_toFinset.mpr hb⟩
      let k : Fin F.card := e.symm b'
      refine SetRel.mem_cod.mpr ⟨(k.1 : ℤ) + 1, k, rfl, ?_⟩
      simp only [k, Equiv.apply_symm_apply, b']
  exact ⟨n, tab, ⟨hS, mem_injTFun.mpr ⟨hpinj, mem_tfun.mpr ⟨hpf, hdom⟩⟩, hn_card, hcod⟩⟩

/-- From `MinSearchR2Props`, `1 ≤ n`. -/
theorem minSearchR2_one_le_n {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) : 1 ≤ n := by
  rw [hP.n_eq_card]
  exact one_le_bCard_of_mem_bFin1 hP.S_fin1

/-- Well-definedness side obligation for `tab(1)` in `MinSearch_r2` initialisation
(`main.tex:999`). -/
theorem minSearchR2_init_wd {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) : AppWD tab 1 :=
  appWD_of_mem_injTFun hP.tab_injTFun (mem_bInterval.mpr ⟨le_rfl, minSearchR2_one_le_n hP⟩)

/-- Initial state of `MinSearch_r2` (`i := 1 || mc := tab(1)`, `main.tex:998-999`). -/
noncomputable def minSearchR2Init {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) : MinSearchR2State :=
  ⟨1, bApp tab 1 (minSearchR2_init_wd hP)⟩

/-- Index component of `minSearchR2Init`. -/
@[simp]
theorem minSearchR2Init_i {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) : (minSearchR2Init hP).i = 1 := by
  rfl

/-- Candidate minimum component of `minSearchR2Init`. -/
@[simp]
theorem minSearchR2Init_mc {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) :
    (minSearchR2Init hP).mc = bApp tab 1 (minSearchR2_init_wd hP) := by
  rfl

/-- Transition relation for `MinSearch_r2.step` (`main.tex:1005-1011`). -/
def minSearchR2Step (n : ℤ) (tab : SetRel ℤ ℤ) (conc conc' : MinSearchR2State) : Prop :=
  (conc.i < n ∧ ∃ wd : AppWD tab (conc.i + 1),
    conc' = ⟨conc.i + 1,
      if bApp tab (conc.i + 1) wd < conc.mc then bApp tab (conc.i + 1) wd else conc.mc⟩) ∨
  (¬ conc.i < n ∧ conc' = conc)

/-- Transition relation for `MinSearch_r2.search_min` (`main.tex:1001-1004`):
`PRE i = n THEN mi := mc END`. -/
def minSearchR2Output (n : ℤ) (conc : MinSearchR2State) (mi : ℤ)
    (conc' : MinSearchR2State) : Prop :=
  conc.i = n ∧ mi = conc.mc ∧ conc' = conc

/-- Labelled transition system (`Cslib.LTS`) of the second refinement `MinSearch_r2`. -/
def minSearchR2LTS (n : ℤ) (tab : SetRel ℤ ℤ) : Cslib.LTS MinSearchR2State MinSearchLabel where
  Tr conc μ conc' :=
    match μ with
    | .step => minSearchR2Step n tab conc conc'
    | .searchMin mi => minSearchR2Output n conc mi conc'

/-- Combined gluing relation between `MinSearch_r2` and `MinSearch_r1`. -/
def minSearchR2Glue (S : Set ℤ) (n : ℤ) (tab : SetRel ℤ ℤ)
    (conc : MinSearchR2State) (abs : MinSearchState) : Prop :=
  MinSearchInv S abs ∧ MinSearchR2Inv S n tab abs conc

private theorem bInterval_one_one : bInterval 1 1 = ({1} : Set ℤ) := by
  ext z
  simp only [mem_bInterval, Set.mem_singleton_iff]
  omega

private theorem bInterval_one_succ {i : ℤ} (hi : 1 ≤ i) :
    bInterval 1 (i + 1) = bInterval 1 i ∪ {i + 1} := by
  ext z
  simp only [mem_bInterval, Set.mem_union, Set.mem_singleton_iff]
  omega

/-- Initialisation refinement PO for `MinSearch_r2`: `minSearchR2Init` simulates
`MinSearch_r1` initialisation and establishes all five gluing invariant conjuncts
(`main.tex:988-999`). -/
theorem minSearchR2_init_simulates {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) :
    ∃ abs, minSearchInit S abs ∧ minSearchR2Glue S n tab (minSearchR2Init hP) abs := by
  let wd1 : AppWD tab 1 := minSearchR2_init_wd hP
  let x : ℤ := bApp tab 1 wd1
  have hxS : x ∈ S :=
    bApp_mem_of_mem_pfun (mem_pfun_of_mem_tfun (mem_tfun_of_mem_injTFun hP.tab_injTFun)) wd1
  have himg : tab.image (bInterval 1 1) = {x} := by
    rw [bInterval_one_one, image_singleton_eq_bApp wd1]
  refine ⟨⟨{x}, x⟩, ⟨x, hxS, rfl⟩, minSearch_init_inv ⟨x, hxS, rfl⟩, ?_⟩
  refine ⟨mem_bInterval.mpr ⟨le_rfl, minSearchR2_one_le_n hP⟩, rfl, himg.symm, ?_, ?_⟩
  · rw [minSearchR2Init_i, minSearchR2Init_mc, himg]
    exact Set.mem_singleton x
  · intro jj hjj wdjj
    rw [minSearchR2Init_i] at hjj
    have hjj1 : jj = 1 := by
      rcases mem_bInterval.mp hjj with ⟨h1, h2⟩
      omega
    subst hjj1
    exact le_rfl

/-- Well-definedness side obligation for `tab(i + 1)` in `MinSearch_r2.step`
(`main.tex:1007-1009`). -/
theorem minSearchR2_step_wd {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) {i : ℤ} (hi : i ∈ bInterval 1 n) (hlt : i < n) :
    AppWD tab (i + 1) := by
  rcases mem_bInterval.mp hi with ⟨h1, _⟩
  exact appWD_of_mem_injTFun hP.tab_injTFun (mem_bInterval.mpr ⟨by omega, by omega⟩)

/-- Under `MinSearchR2Props`, `tab(i + 1)` is a fresh element of `S \ tab[1 .. i]`
whenever `i ∈ 1 .. n` and `i < n`. -/
theorem minSearchR2_next_mem_sdiff {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) {i : ℤ} (hi : i ∈ bInterval 1 n) (hlt : i < n) :
    bApp tab (i + 1) (minSearchR2_step_wd hP hi hlt) ∈ S \ tab.image (bInterval 1 i) := by
  have wd : AppWD tab (i + 1) := minSearchR2_step_wd hP hi hlt
  refine ⟨bApp_mem_of_mem_pfun (mem_pfun_of_mem_tfun (mem_tfun_of_mem_injTFun hP.tab_injTFun)) wd,
    ?_⟩
  intro hmem
  rcases SetRel.mem_image.mp hmem with ⟨jj, hjj, hpair⟩
  have hwdjj : AppWD tab jj :=
    appWD_of_mem_injTFun hP.tab_injTFun
      (mem_bInterval.mpr ⟨(mem_bInterval.mp hjj).1,
        (mem_bInterval.mp hjj).2.trans (mem_bInterval.mp hi).2⟩)
  have heq : bApp tab jj hwdjj = bApp tab (i + 1) wd := bApp_eq_of_mem hwdjj hpair
  have hjeq : jj = i + 1 :=
    bApp_injective_of_mem_pinj (mem_pinj_of_mem_injTFun hP.tab_injTFun) hwdjj wd heq
  have hle : jj ≤ i := (mem_bInterval.mp hjj).2
  omega

/-- Relational image update for `MinSearch_r2.step`:
`tab[1 .. (i + 1)] = tab[1 .. i] ∪ {tab(i + 1)}`. -/
theorem minSearchR2_image_succ {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) {i : ℤ} (hi : i ∈ bInterval 1 n) (hlt : i < n) :
    tab.image (bInterval 1 (i + 1)) =
      tab.image (bInterval 1 i) ∪ {bApp tab (i + 1) (minSearchR2_step_wd hP hi hlt)} := by
  rw [bInterval_one_succ (mem_bInterval.mp hi).1, image_union,
    image_singleton_eq_bApp (minSearchR2_step_wd hP hi hlt)]

/-- Equivalence between abstract termination (`done = S`) and concrete termination (`i = n`)
under the `MinSearch_r2` gluing invariant. -/
theorem minSearchR2_done_eq_iff {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) {abs : MinSearchState} {conc : MinSearchR2State}
    (hinv : MinSearchR2Inv S n tab abs conc) :
    abs.done = S ↔ conc.i = n := by
  constructor
  · intro hdone
    rcases (mem_bInterval.mp hinv.i_mem).2.eq_or_lt with heq | hlt
    · exact heq
    · exfalso
      have hfresh := minSearchR2_next_mem_sdiff hP hinv.i_mem hlt
      rw [← hinv.done_eq_image, hdone] at hfresh
      exact hfresh.2 hfresh.1
  · intro hin
    rw [hinv.done_eq_image, hin,
      ← dom_eq_of_mem_tfun (mem_tfun_of_mem_injTFun hP.tab_injTFun),
      image_dom_eq_cod, hP.ran_tab]

/-- Guard equivalence for `MinSearch_r2.step`: `i < n ↔ done ≠ S`. -/
theorem minSearchR2_step_guard_iff {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) {abs : MinSearchState} {conc : MinSearchR2State}
    (hinv : MinSearchR2Inv S n tab abs conc) :
    conc.i < n ↔ abs.done ≠ S := by
  have hle : conc.i ≤ n := (mem_bInterval.mp hinv.i_mem).2
  rw [ne_eq, minSearchR2_done_eq_iff hP hinv]
  omega

/-- Correctness of `MinSearch_r2.search_min`: when `i = n`, `mc = min(S)`. -/
theorem minSearchR2_searchMin_correct {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) {abs : MinSearchState} {conc : MinSearchR2State}
    (habs : MinSearchInv S abs) (hinv : MinSearchR2Inv S n tab abs conc)
    (hin : conc.i = n) :
    conc.mc = bMin S (minWD_of_finite hP.S_fin1) := by
  rw [← hinv.m_eq_mc]
  exact minSearch_searchMin_correct hP.S_fin1 habs ((minSearchR2_done_eq_iff hP hinv).mpr hin)

/-- Operation refinement PO for `MinSearch_r2.step`: every concrete step simulates
`MinSearch_r1.step` and preserves both `MinSearchInv` and all five conjuncts of
`MinSearchR2Inv` (`main.tex:988-1019`). -/
theorem minSearchR2_step_simulates {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) {abs : MinSearchState} {conc conc' : MinSearchR2State}
    (hglue : minSearchR2Glue S n tab conc abs) (hstep : minSearchR2Step n tab conc conc') :
    ∃ abs', minSearchR1Step S abs abs' ∧ minSearchR2Glue S n tab conc' abs' := by
  rcases hglue with ⟨habs, hinv⟩
  rcases hstep with ⟨hlt, wd, rfl⟩ | ⟨hnlt, rfl⟩
  · have hne : abs.done ≠ S := (minSearchR2_step_guard_iff hP hinv).mp hlt
    have hfresh_img : bApp tab (conc.i + 1) wd ∈ S \ tab.image (bInterval 1 conc.i) :=
      minSearchR2_next_mem_sdiff hP hinv.i_mem hlt
    have hfresh : bApp tab (conc.i + 1) wd ∈ S \ abs.done := by
      rwa [hinv.done_eq_image]
    let v : ℤ := bApp tab (conc.i + 1) wd
    let mc' : ℤ := if v < conc.mc then v else conc.mc
    let abs' : MinSearchState := ⟨abs.done ∪ {v}, mc'⟩
    have hr1 : minSearchR1Step S abs abs' := by
      refine Or.inl ⟨hne, v, hfresh, ?_⟩
      simp only [abs', mc', hinv.m_eq_mc]
    have habs' : MinSearchInv S abs' := minSearchR1_step_inv habs hr1
    have himg' : tab.image (bInterval 1 (conc.i + 1)) = tab.image (bInterval 1 conc.i) ∪ {v} :=
      minSearchR2_image_succ hP hinv.i_mem hlt
    have hi' : conc.i + 1 ∈ bInterval 1 n := by
      rcases mem_bInterval.mp hinv.i_mem with ⟨h1, _⟩
      exact mem_bInterval.mpr ⟨by omega, by omega⟩
    have hdone' : abs'.done = tab.image (bInterval 1 (conc.i + 1)) := by
      simp only [abs', himg', hinv.done_eq_image]
    have hmc'_mem : mc' ∈ tab.image (bInterval 1 (conc.i + 1)) := by
      rw [himg']
      simp only [mc']
      split_ifs
      · exact Or.inr (Set.mem_singleton v)
      · exact Or.inl hinv.mc_mem_image
    have hmc'_le : ∀ jj, jj ∈ bInterval 1 (conc.i + 1) →
        ∀ wdjj : AppWD tab jj, mc' ≤ bApp tab jj wdjj := by
      intro jj hjj wdjj
      rw [bInterval_one_succ (mem_bInterval.mp hinv.i_mem).1] at hjj
      rcases hjj with hjj_old | hjj_new
      · have hold : conc.mc ≤ bApp tab jj wdjj := hinv.mc_le_all jj hjj_old wdjj
        simp only [mc']
        split_ifs with hltv
        · exact hltv.le.trans hold
        · exact hold
      · have hjeq : jj = conc.i + 1 := Set.mem_singleton_iff.mp hjj_new
        subst hjeq
        simp only [mc', v]
        split_ifs with hltv
        · exact le_rfl
        · exact le_of_not_gt hltv
    exact ⟨abs', hr1, habs', ⟨hi', rfl, hdone', hmc'_mem, hmc'_le⟩⟩
  · have hdone : abs.done = S := by
      by_contra hne
      exact hnlt ((minSearchR2_step_guard_iff hP hinv).mpr hne)
    exact ⟨abs, Or.inr ⟨hdone, rfl⟩, habs, hinv⟩

/-- Formal LTS forward simulation theorem: `MinSearch_r2` refines `MinSearch_r1` via
`minSearchR2Glue` (`Cslib.LTS.IsSimulation`). -/
theorem minSearchR2_isSimulation_r1 {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) :
    Cslib.LTS.IsSimulation (minSearchR2LTS n tab) (minSearchR1LTS S) (minSearchR2Glue S n tab) := by
  intro conc abs hglue μ conc' htr
  cases μ with
  | step =>
    exact minSearchR2_step_simulates hP hglue htr
  | searchMin mi =>
    rcases htr with ⟨hin, rfl, rfl⟩
    have hdone : abs.done = S := (minSearchR2_done_eq_iff hP hglue.2).mpr hin
    exact ⟨abs, ⟨hdone, hglue.2.m_eq_mc.symm, rfl⟩, hglue⟩

/-! ### End-to-end composed refinement and trace correctness -/

/-- End-to-end LTS forward simulation theorem: `MinSearch_r2` refines the abstract specification
`MinSearch`, obtained directly by composing `minSearchR2_isSimulation_r1` and
`minSearchR1_isSimulation` via `Cslib.LTS.IsSimulation.comp`. -/
theorem minSearchR2_isSimulation_abstract {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) :
    Cslib.LTS.IsSimulation (minSearchR2LTS n tab) (minSearchLTS S)
      (Relation.Comp (minSearchR2Glue S n tab) (minSearchR1Glue S)) :=
  Cslib.LTS.IsSimulation.comp (minSearchR2Glue S n tab) (minSearchR1Glue S)
    (minSearchR2_isSimulation_r1 hP) (minSearchR1_isSimulation S)

/-- End-to-end multi-step trace simulation: every concrete execution trace of `MinSearch_r2` is
simulated by an execution trace of the abstract machine `MinSearch`
(`Cslib.LTS.IsSimulation.sim_trace`). -/
theorem minSearchR2_trace_simulates_abstract {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) {conc conc' : MinSearchR2State} {abs : MinSearchState}
    (hglue : minSearchR2Glue S n tab conc abs)
    {μs : List MinSearchLabel} (hmtr : (minSearchR2LTS n tab).MTr conc μs conc') :
    ∃ abs', (minSearchLTS S).MTr abs μs abs' ∧ minSearchR2Glue S n tab conc' abs' := by
  have hcomp : Relation.Comp (minSearchR2Glue S n tab) (minSearchR1Glue S) conc abs :=
    ⟨abs, hglue, rfl, hglue.1⟩
  rcases (minSearchR2_isSimulation_abstract hP).sim_trace hcomp μs conc' hmtr with
    ⟨abs', habs'_mtr, mid, hglue', rfl, _⟩
  exact ⟨mid, habs'_mtr, hglue'⟩

private theorem minSearchR2_steps_to_end {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) :
    ∀ k : ℕ, ∀ conc abs, minSearchR2Glue S n tab conc abs → n - conc.i = (k : ℤ) →
      ∃ conc' abs',
        (minSearchR2LTS n tab).MTr conc (List.replicate k .step) conc' ∧
        minSearchR2Glue S n tab conc' abs' ∧ conc'.i = n
  | 0, conc, abs, hglue, hk => by
    have hin : conc.i = n := by omega
    exact ⟨conc, abs, Cslib.LTS.MTr.refl, hglue, hin⟩
  | k + 1, conc, abs, hglue, hk => by
    have hlt : conc.i < n := by omega
    have wd : AppWD tab (conc.i + 1) := minSearchR2_step_wd hP hglue.2.i_mem hlt
    let v : ℤ := bApp tab (conc.i + 1) wd
    let conc₁ : MinSearchR2State := ⟨conc.i + 1, if v < conc.mc then v else conc.mc⟩
    have hstep : (minSearchR2LTS n tab).Tr conc .step conc₁ := Or.inl ⟨hlt, wd, rfl⟩
    rcases minSearchR2_step_simulates hP hglue hstep with ⟨abs₁, _, hglue₁⟩
    have hk' : n - conc₁.i = (k : ℤ) := by
      simp only [conc₁]
      omega
    rcases minSearchR2_steps_to_end hP k conc₁ abs₁ hglue₁ hk' with
      ⟨conc', abs', hmtr, hglue', hin⟩
    exact ⟨conc', abs', Cslib.LTS.MTr.stepL hstep hmtr, hglue', hin⟩

/-- Termination and end-to-end correctness of `MinSearch_r2`: starting from `minSearchR2Init`,
executing `(n - 1).toNat` `step` transitions followed by `search_min` succeeds in
`minSearchR2LTS` and outputs the exact minimum `bMin S (minWD_of_finite hP.S_fin1)`. -/
theorem minSearchR2_terminates_with_min {S : Set ℤ} {n : ℤ} {tab : SetRel ℤ ℤ}
    (hP : MinSearchR2Props S n tab) :
    ∃ conc',
      (minSearchR2LTS n tab).MTr (minSearchR2Init hP)
        (List.replicate (n - 1).toNat .step ++ [.searchMin (bMin S (minWD_of_finite hP.S_fin1))])
        conc' ∧ conc'.i = n ∧ conc'.mc = bMin S (minWD_of_finite hP.S_fin1) := by
  rcases minSearchR2_init_simulates hP with ⟨abs₀, _, hglue₀⟩
  have h1 : 1 ≤ n := minSearchR2_one_le_n hP
  have hk : n - (minSearchR2Init hP).i = ((n - 1).toNat : ℤ) := by
    simp only [minSearchR2Init]
    omega
  rcases minSearchR2_steps_to_end hP (n - 1).toNat (minSearchR2Init hP) abs₀ hglue₀ hk with
    ⟨conc', abs', hsteps, hglue', hin⟩
  have hmc : conc'.mc = bMin S (minWD_of_finite hP.S_fin1) :=
    minSearchR2_searchMin_correct hP hglue'.1 hglue'.2 hin
  have hout : (minSearchR2LTS n tab).Tr conc' (.searchMin (bMin S (minWD_of_finite hP.S_fin1)))
      conc' := ⟨hin, hmc.symm, rfl⟩
  exact ⟨conc', Cslib.LTS.MTr.stepR (minSearchR2LTS n tab) hsteps hout, hin, hmc⟩

/-! ### Non-degenerate intended-domain witnesses -/

/-- Concrete intended-domain non-vacuity witness for the full `MinSearch` → `MinSearch_r1` →
`MinSearch_r2` refinement chain on `S = {-3, 2, 7}` with `n = 3` and table
`tab = {(1, 7), (2, -3), (3, 2)}`, verifying `MinSearchR2Props`, `min(S) = -3`, and the complete
concrete execution trace ending in `.searchMin (-3)`. -/
theorem nonvacuity_minSearch_chain :
    let S : Set ℤ := {-3, 2, 7}
    let tab : SetRel ℤ ℤ := {(1, 7), (2, -3), (3, 2)}
    ∃ (hP : MinSearchR2Props S 3 tab),
      bMin S (minWD_of_finite hP.S_fin1) = -3 ∧
      ∃ conc',
        (minSearchR2LTS 3 tab).MTr (minSearchR2Init hP) [.step, .step, .searchMin (-3)] conc' ∧
        conc' = ⟨3, -3⟩ := by
  let S : Set ℤ := {-3, 2, 7}
  let tab : SetRel ℤ ℤ := {(1, 7), (2, -3), (3, 2)}
  have hS_fin : S.Finite :=
    ((Set.finite_singleton (7 : ℤ)).insert 2).insert (-3)
  have hS_fin1 : S ∈ bFin1 bInteger :=
    mem_bFin1.mpr ⟨fun z _ ↦ mem_bInteger z, hS_fin, ⟨-3, Or.inl rfl⟩⟩
  have htab_sub : tab ⊆ bInterval 1 3 ×ˢ S := by
    rintro ⟨a, b⟩ (h | h | h)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨mem_bInterval.mpr ⟨by omega, by omega⟩, Or.inr (Or.inr rfl)⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨mem_bInterval.mpr ⟨by omega, by omega⟩, Or.inl rfl⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨mem_bInterval.mpr ⟨by omega, by omega⟩, Or.inr (Or.inl rfl)⟩
  have htab_pfun : tab ∈ bInterval 1 3 ⇸ S := by
    refine mem_pfun.mpr ⟨htab_sub, ?_⟩
    rintro x y z (h₁ | h₁ | h₁) (h₂ | h₂ | h₂) <;>
      rcases Prod.mk.inj h₁ with ⟨rfl, rfl⟩ <;>
      rcases Prod.mk.inj h₂ with ⟨hx, hy⟩ <;>
      first | exact hy.symm | omega
  have htab_dom : tab.dom = bInterval 1 3 := by
    ext x
    constructor
    · intro hx
      rcases SetRel.mem_dom.mp hx with ⟨y, h⟩
      exact (htab_sub h).1
    · intro hx
      rcases mem_bInterval.mp hx with ⟨h1, h3⟩
      have hcases : x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact SetRel.mem_dom.mpr ⟨7, Or.inl rfl⟩
      · exact SetRel.mem_dom.mpr ⟨-3, Or.inr (Or.inl rfl)⟩
      · exact SetRel.mem_dom.mpr ⟨2, Or.inr (Or.inr rfl)⟩
  have htab_pinj : tab ∈ bInterval 1 3 ⤔ S := by
    refine mem_pinj.mpr ⟨htab_pfun, ?_⟩
    rintro x y z (h₁ | h₁ | h₁) (h₂ | h₂ | h₂) <;>
      rcases Prod.mk.inj h₁ with ⟨rfl, rfl⟩ <;>
      rcases Prod.mk.inj h₂ with ⟨hx, hy⟩ <;>
      first | exact hx.symm | omega
  have htab_cod : tab.cod = S := by
    ext y
    constructor
    · intro hy
      rcases SetRel.mem_cod.mp hy with ⟨x, h⟩
      exact (htab_sub h).2
    · rintro (rfl | rfl | rfl)
      · exact SetRel.mem_cod.mpr ⟨2, Or.inr (Or.inl rfl)⟩
      · exact SetRel.mem_cod.mpr ⟨3, Or.inr (Or.inr rfl)⟩
      · exact SetRel.mem_cod.mpr ⟨1, Or.inl rfl⟩
  have htab_injTFun : tab ∈ bInterval 1 3 ↣ S :=
    mem_injTFun.mpr ⟨htab_pinj, mem_tfun.mpr ⟨htab_pfun, htab_dom⟩⟩
  have htab_bij : tab ∈ bInterval 1 3 ⤖ S :=
    mem_bij_iff_injTFun_cod.mpr ⟨htab_injTFun, htab_cod⟩
  have hcard : (3 : ℤ) = bCard S (cardWD_of_mem_bFin1 hS_fin1) := by
    have hbij := bCard_eq_of_mem_bij htab_bij (cardWD_interval 1 3) (cardWD_of_mem_bFin1 hS_fin1)
    rw [bCard_interval_one (by omega)] at hbij
    exact hbij
  have hP : MinSearchR2Props S 3 tab := ⟨hS_fin1, htab_injTFun, hcard, htab_cod⟩
  have hmin : bMin S (minWD_of_finite hP.S_fin1) = -3 := by
    refine bMin_eq_of_isLeast _ (Or.inl rfl) ?_
    rintro y (rfl | rfl | rfl) <;> omega
  rcases minSearchR2_terminates_with_min hP with ⟨conc', hmtr, hi, hmc⟩
  have hconc' : conc' = ⟨3, -3⟩ := by
    ext
    · exact hi
    · rw [hmc, hmin]
  have htrace : (minSearchR2LTS 3 tab).MTr (minSearchR2Init hP)
      [.step, .step, .searchMin (-3)] conc' := by
    have hlab : List.replicate ((3 : ℤ) - 1).toNat MinSearchLabel.step ++
        [.searchMin (bMin S (minWD_of_finite hP.S_fin1))] =
        [.step, .step, .searchMin (-3)] := by
      rw [hmin]
      rfl
    rwa [hlab] at hmtr
  exact ⟨hP, hmin, conc', htrace, hconc'⟩

/-- Concrete non-degenerate witness showing that `MinWD`, `MaxWD`, `AppWD`, `CardWD`, and `SizeWD`
are simultaneously inhabited on a non-trivial sequence `tab = {(1, 7), (2, -3), (3, 2)}` over
`S = {-3, 2, 7}`. -/
theorem nonvacuity_partial_operators :
    let S : Set ℤ := {-3, 2, 7}
    let tab : SetRel ℤ ℤ := {(1, 7), (2, -3), (3, 2)}
    ∃ (wdMin : MinWD S) (wdMax : MaxWD S) (wdApp : AppWD tab 2)
      (wdCard : CardWD S) (wdSize : SizeWD tab),
      bMin S wdMin = -3 ∧ bMax S wdMax = 7 ∧ bApp tab 2 wdApp = -3 ∧
      bCard S wdCard = 3 ∧ bSize tab wdSize = 3 := by
  rcases nonvacuity_minSearch_chain with ⟨hP, hmin, _⟩
  let S : Set ℤ := {-3, 2, 7}
  let tab : SetRel ℤ ℤ := {(1, 7), (2, -3), (3, 2)}
  have wdMin : MinWD S := minWD_of_finite hP.S_fin1
  have wdMax : MaxWD S := maxWD_of_finite hP.S_fin1
  have wdApp : AppWD tab 2 :=
    appWD_of_mem_injTFun hP.tab_injTFun (mem_bInterval.mpr ⟨by omega, by omega⟩)
  have wdCard : CardWD S := cardWD_of_mem_bFin1 hP.S_fin1
  have hseq : tab ∈ bSeq S :=
    mem_bSeq.mpr ⟨3, by omega, mem_tfun_of_mem_injTFun hP.tab_injTFun⟩
  have wdSize : SizeWD tab := sizeWD_of_mem_bSeq hseq
  refine ⟨wdMin, wdMax, wdApp, wdCard, wdSize, hmin, ?_, ?_, ?_, ?_⟩
  · refine bMax_eq_of_isGreatest wdMax (Or.inr (Or.inr rfl)) ?_
    rintro y (rfl | rfl | rfl) <;> omega
  · exact bApp_eq_of_mem wdApp (Or.inr (Or.inl rfl))
  · exact hP.n_eq_card.symm
  · exact bSize_eq_of_mem_tfun (by omega) (mem_tfun_of_mem_injTFun hP.tab_injTFun) wdSize

end Papers.arxiv_2606_20121
