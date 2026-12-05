module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Online
   Coloring for Graphs of Large Odd Girth", arXiv:2604.27690, https://arxiv.org/abs/2604.27690.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import PaperLib.Combinatorics.SimpleGraph.OddGirth

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Online Coloring of Graphs of Large Odd Girth

This module provides the foundational definitions and basic API for the formalization of
H. Yoneda and M. Yoneda, *Online Coloring for Graphs of Large Odd Girth* (`arXiv:2604.27690`,
Sections 1–2 and Conclusion).

## Main definitions

* `OnlineColoringAlg`: a deterministic, causally online graph coloring algorithm.
* `OnlineColoringAlg.run`, `OnlineColoringAlg.ValidOn`, `OnlineColoringAlg.numColors`: execution,
  properness, and color count on finite graphs `SimpleGraph (Fin n)`.
* `OnlineColoringAlg.ofStateful`, `stateAt`: builder and trace API for stateful online coloring
  algorithms.
* `mex`: minimum excluded natural number of a finite set, together with `firstFitAlg`.
* `evenDist`, `evenDiam`: even-distance and even-diameter in a simple graph (Definition 3,
  `main.tex:190-192`).
* `oddGirthGeReal`: real lower bound on `SimpleGraph.eoddGirth` (including bipartite graphs).
* `GraphClass`, `GraphClass.IsHereditary`, `GraphClass.ClosedUnderIsolatedPad`, `oddGirthClass`:
  hereditary and padding-closed graph classes for Lemma `lem:n-is-known`.
* `OddGirthColoringConjecture`: the open conjecture stated in the Conclusion (`main.tex:569-571`).

## Main results

* `OnlineColoringAlg.run_eq_of_prefix_eq`: strict online causality.
* `eoddGirth_eq_iInf_closedWalk`: characterization of odd girth via shortest odd closed walks
  (Definition 2, `main.tex:184-186`).
* `evenDist_le_nat_iff`, `evenDiam_le_nat_iff`, `evenDiam_neighborSet_le_two`, `evenDiam_anti`:
  even-distance and even-diameter API.
* `firstFitAlg_valid`, `firstFitAlg_exists_adj_of_lt`: correctness and minimality of First-Fit.
-/

public section

namespace Papers.arxiv_2604_27690

open SimpleGraph

/-! ### 1. Minimum Excluded Natural Number -/

/-- The minimum excluded natural number of a finite set `s : Finset ℕ`. -/
noncomputable def mex (s : Finset ℕ) : ℕ := by
  classical
  exact Nat.find (Infinite.exists_notMem_finset s)

/-- `mex s` does not belong to `s`. -/
theorem mex_notMem (s : Finset ℕ) : mex s ∉ s := by
  classical
  exact Nat.find_spec (Infinite.exists_notMem_finset s)

/-- Every natural number strictly smaller than `mex s` belongs to `s`. -/
theorem mem_of_lt_mex {s : Finset ℕ} {c : ℕ} (hc : c < mex s) : c ∈ s := by
  classical
  by_contra hnot
  exact Nat.find_min (Infinite.exists_notMem_finset s) hc hnot

/-- `mex s` is at most the cardinality of `s`. -/
theorem mex_le_card (s : Finset ℕ) : mex s ≤ s.card := by
  have hsub : Finset.range (mex s) ⊆ s := fun c hc ↦
    mem_of_lt_mex (Finset.mem_range.mp hc)
  simpa using Finset.card_le_card hsub

/-- Characterization of `mex s` by non-membership and minimality. -/
theorem mex_eq_of_notMem_of_forall_lt {s : Finset ℕ} {m : ℕ}
    (hm : m ∉ s) (hmin : ∀ c < m, c ∈ s) : mex s = m := by
  apply le_antisymm
  · by_contra hgt
    exact hm (mem_of_lt_mex (Nat.lt_of_not_ge hgt))
  · by_contra hlt
    exact mex_notMem s (hmin (mex s) (Nat.lt_of_not_ge hlt))

/-! ### 2. Prefix Graphs, Isolated Padding, and Online Coloring -/

/-- The induced subgraph of `G : SimpleGraph (Fin n)` on the first `t + 1` vertices `0, …, t`. -/
def prefixGraph {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) (ht : t < n) :
    SimpleGraph (Fin (t + 1)) :=
  G.comap (Fin.castLEEmb (Nat.succ_le_of_lt ht))

@[simp]
theorem prefixGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) (ht : t < n)
    (u v : Fin (t + 1)) :
    (prefixGraph G t ht).Adj u v ↔
      G.Adj ⟨u.1, lt_of_lt_of_le u.2 (Nat.succ_le_of_lt ht)⟩
        ⟨v.1, lt_of_lt_of_le v.2 (Nat.succ_le_of_lt ht)⟩ := by
  rfl

/-- Taking a prefix of a prefix graph agrees with taking the shorter prefix directly. -/
theorem prefixGraph_comap_castLE {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) (ht : t + 1 < n) :
    (prefixGraph G (t + 1) ht).comap (Fin.castLEEmb (Nat.le_succ (t + 1))) =
      prefixGraph G t (Nat.lt_of_succ_lt ht) := by
  ext u v
  rfl

/-- Extend a graph `G : SimpleGraph (Fin m)` to `Fin M` (`m ≤ M`) by adding `M - m` isolated
vertices. -/
def isolatedPad {m M : ℕ} (_ : m ≤ M) (G : SimpleGraph (Fin m)) : SimpleGraph (Fin M) where
  Adj u v := ∃ (hu : u.1 < m) (hv : v.1 < m), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hu, _, hadj⟩ ↦ G.loopless.irrefl ⟨_, hu⟩ hadj⟩

@[simp]
theorem isolatedPad_adj {m M : ℕ} (h : m ≤ M) (G : SimpleGraph (Fin m)) (u v : Fin M) :
    (isolatedPad h G).Adj u v ↔
      ∃ (hu : u.1 < m) (hv : v.1 < m), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  rfl

/-- Pulling back `isolatedPad h G` to `Fin m` recovers `G`. -/
theorem isolatedPad_comap_castLE {m M : ℕ} (h : m ≤ M) (G : SimpleGraph (Fin m)) :
    (isolatedPad h G).comap (Fin.castLEEmb h) = G := by
  ext u v
  simp only [comap_adj, Fin.castLEEmb_apply, Fin.val_castLE, isolatedPad_adj]
  exact ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨u.2, v.2, hadj⟩⟩

/-- Prefix graphs of `isolatedPad h G` at indices `t < m` coincide with prefix graphs of `G`. -/
theorem prefixGraph_isolatedPad {m M : ℕ} (h : m ≤ M) (G : SimpleGraph (Fin m))
    (t : ℕ) (ht : t < m) :
    prefixGraph (isolatedPad h G) t (lt_of_lt_of_le ht h) = prefixGraph G t ht := by
  ext u v
  simp only [prefixGraph_adj, isolatedPad_adj]
  exact ⟨fun ⟨_, _, hadj⟩ ↦ hadj,
    fun hadj ↦ ⟨lt_of_lt_of_le u.2 (Nat.succ_le_of_lt ht),
      lt_of_lt_of_le v.2 (Nat.succ_le_of_lt ht), hadj⟩⟩

private theorem exists_pullWalk_isolatedPad {m M : ℕ} {h : m ≤ M} {G : SimpleGraph (Fin m)}
    {u v : Fin M} (w : (isolatedPad h G).Walk u v) (hu : u.1 < m) (hv : v.1 < m) :
    ∃ w' : G.Walk ⟨u.1, hu⟩ ⟨v.1, hv⟩, w'.length = w.length := by
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c hadj rest ih =>
    have ⟨_, hb, hadj'⟩ := hadj
    obtain ⟨w', hw'⟩ := ih hb hv
    exact ⟨.cons hadj' w', congrArg (· + 1) hw'⟩

/-- Adding isolated vertices preserves the extended odd girth. -/
theorem eoddGirth_isolatedPad {m M : ℕ} (h : m ≤ M) (G : SimpleGraph (Fin m)) :
    (isolatedPad h G).eoddGirth = G.eoddGirth := by
  apply le_antisymm
  · have hcopy : G ⊑ isolatedPad h G :=
      ⟨⟨⟨Fin.castLEEmb h, fun {u v} hadj ↦ ⟨u.2, v.2, hadj⟩⟩, (Fin.castLEEmb h).injective⟩⟩
    exact hcopy.eoddGirth_le
  · rw [le_eoddGirth]
    intro a w hw hodd
    cases w with
    | nil => exact absurd rfl hw.ne_nil
    | @cons _ b _ hadj rest =>
      have ha : a.1 < m := hadj.1
      obtain ⟨w', hlen⟩ := exists_pullWalk_isolatedPad (.cons hadj rest) ha ha
      have hodd' : Odd w'.length := by simpa [hlen] using hodd
      simpa [hlen] using w'.eoddGirth_le_length_of_odd hodd'

/-- A deterministic online graph coloring algorithm (Definition 1, `main.tex:178-180`).
At step `t`, the algorithm receives only the induced subgraph on the `t + 1` vertices revealed
so far and must immediately output a color in `ℕ` for vertex `t`. -/
@[ext]
structure OnlineColoringAlg where
  /-- Color assigned to vertex `Fin.last t` given the induced subgraph on `Fin (t + 1)`. -/
  color : ∀ t : ℕ, SimpleGraph (Fin (t + 1)) → ℕ

namespace OnlineColoringAlg

/-- Run an online coloring algorithm on `G : SimpleGraph (Fin n)` with arrival order `0, …, n-1`. -/
def run (A : OnlineColoringAlg) {n : ℕ} (G : SimpleGraph (Fin n)) : Fin n → ℕ :=
  fun i ↦ A.color i.1 (prefixGraph G i.1 i.2)

/-- Evaluation of `A.run G` at vertex `i`. -/
theorem run_apply (A : OnlineColoringAlg) {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    A.run G i = A.color i.1 (prefixGraph G i.1 i.2) := by
  rfl

/-- `A.ValidOn G` holds when the coloring produced by `A` on `G` is proper. -/
def ValidOn (A : OnlineColoringAlg) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v : Fin n, G.Adj u v → A.run G u ≠ A.run G v

/-- Characterization of `OnlineColoringAlg.ValidOn`. -/
theorem validOn_iff (A : OnlineColoringAlg) {n : ℕ} (G : SimpleGraph (Fin n)) :
    A.ValidOn G ↔ ∀ u v : Fin n, G.Adj u v → A.run G u ≠ A.run G v :=
  Iff.rfl

/-- Every online coloring algorithm is valid on the empty graph (`n = 0`). -/
theorem validOn_zero (A : OnlineColoringAlg) (G : SimpleGraph (Fin 0)) : A.ValidOn G :=
  fun u ↦ u.elim0

/-- Lift a valid online run to Mathlib's `SimpleGraph.Coloring ℕ`. -/
def toColoring {A : OnlineColoringAlg} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : A.ValidOn G) : G.Coloring ℕ :=
  SimpleGraph.Coloring.mk (A.run G) (fun hadj ↦ h _ _ hadj)

/-- Number of distinct colors used by `A` on `G`, i.e., `|{c(v) : v ∈ V}|`. -/
def numColors (A : OnlineColoringAlg) {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.image (A.run G)).card

/-- Cardinality formula for `OnlineColoringAlg.numColors`. -/
theorem numColors_eq (A : OnlineColoringAlg) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableEq ℕ] :
    A.numColors G = (Finset.univ.image (A.run G)).card := by
  simp only [numColors]
  congr 1
  ext c
  simp

/-- Strict online causality: if `G₁` and `G₂` agree on their first `k` vertices, `A` assigns the
exact same colors to those `k` vertices. -/
theorem run_eq_of_prefix_eq (A : OnlineColoringAlg) {n₁ n₂ k : ℕ}
    (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂)
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (hpref : G₁.comap (Fin.castLEEmb hk₁) = G₂.comap (Fin.castLEEmb hk₂))
    (i : Fin k) :
    A.run G₁ (Fin.castLE hk₁ i) = A.run G₂ (Fin.castLE hk₂ i) := by
  have hG : prefixGraph G₁ i.1 (lt_of_lt_of_le i.2 hk₁) =
      prefixGraph G₂ i.1 (lt_of_lt_of_le i.2 hk₂) := by
    ext u v
    have hEq := congrFun (congrFun (congrArg SimpleGraph.Adj hpref)
      ⟨u.1, lt_of_lt_of_le u.2 (Nat.succ_le_of_lt i.2)⟩)
      ⟨v.1, lt_of_lt_of_le v.2 (Nat.succ_le_of_lt i.2)⟩
    simpa [prefixGraph, Fin.castLE] using hEq
  simpa [run] using congrArg (A.color i.1) hG

/-- Running `A` on an `isolatedPad` agrees with running `A` on the original graph on the prefix. -/
theorem run_isolatedPad (A : OnlineColoringAlg) {m M : ℕ} (h : m ≤ M)
    (G : SimpleGraph (Fin m)) (i : Fin m) :
    A.run (isolatedPad h G) (Fin.castLE h i) = A.run G i := by
  apply run_eq_of_prefix_eq A h le_rfl (isolatedPad h G) G
  rw [isolatedPad_comap_castLE]
  ext u v
  rfl

/-- On an empty graph (`n = 0`), any online coloring algorithm is valid and uses `0` colors. -/
@[simp]
theorem numColors_zero (A : OnlineColoringAlg) (G : SimpleGraph (Fin 0)) :
    A.numColors G = 0 := by
  classical
  simp [numColors]

/-- Every valid coloring of a nonempty graph uses at least `1` color. -/
theorem one_le_numColors (A : OnlineColoringAlg) {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) : 1 ≤ A.numColors G := by
  classical
  have hne : (Finset.univ.image (A.run G)).Nonempty :=
    ⟨A.run G ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  exact Finset.one_le_card.mpr hne

/-- If all colors assigned by `A` on `G` lie in `Finset.range B`, then `A.numColors G ≤ B`. -/
theorem numColors_le_of_forall_lt {A : OnlineColoringAlg} {n B : ℕ}
    {G : SimpleGraph (Fin n)} (hB : ∀ v : Fin n, A.run G v < B) :
    A.numColors G ≤ B := by
  classical
  have hsub : Finset.univ.image (A.run G) ⊆ Finset.range B := by
    intro c hc
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_range.mpr (hB v)
  simpa [numColors] using Finset.card_le_card hsub

/-- Run a stateful online transition function across prefixes `0, …, t` of `H`. -/
noncomputable def runPrefix {σ : Type*} (init : σ)
    (step : ∀ t : ℕ, σ → (Fin t → Prop) → σ × ℕ) :
    ∀ t : ℕ, SimpleGraph (Fin (t + 1)) → σ × ℕ
  | 0, _ => step 0 init Fin.elim0
  | t + 1, H =>
    let prev := runPrefix init step t (H.comap (Fin.castLEEmb (Nat.le_succ (t + 1))))
    step (t + 1) prev.1 (fun j ↦ H.Adj j.castSucc (Fin.last (t + 1)))

/-- Build a deterministic `OnlineColoringAlg` from a stateful online transition machine. -/
noncomputable def ofStateful {σ : Type*} (init : σ)
    (step : ∀ t : ℕ, σ → (Fin t → Prop) → σ × ℕ) : OnlineColoringAlg :=
  ⟨fun t H ↦ (runPrefix init step t H).2⟩

/-- State of a stateful online machine after processing the first `k` vertices of `G`. -/
noncomputable def stateAt {σ : Type*} (init : σ)
    (step : ∀ t : ℕ, σ → (Fin t → Prop) → σ × ℕ)
    {n : ℕ} (G : SimpleGraph (Fin n)) : ∀ k : ℕ, k ≤ n → σ
  | 0, _ => init
  | k + 1, hk =>
    (step k (stateAt init step G k (Nat.le_of_succ_le hk))
      (fun j ↦ G.Adj ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ ⟨k, hk⟩)).1

@[simp]
theorem stateAt_zero {σ : Type*} (init : σ)
    (step : ∀ t : ℕ, σ → (Fin t → Prop) → σ × ℕ)
    {n : ℕ} (G : SimpleGraph (Fin n)) (h0 : 0 ≤ n) :
    stateAt init step G 0 h0 = init := by
  simp [stateAt]

/-- One-step recurrence for `stateAt`. -/
theorem stateAt_succ {σ : Type*} (init : σ)
    (step : ∀ t : ℕ, σ → (Fin t → Prop) → σ × ℕ)
    {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (hk : k + 1 ≤ n) :
    stateAt init step G (k + 1) hk =
      (step k (stateAt init step G k (Nat.le_of_succ_le hk))
        (fun j ↦ G.Adj ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ ⟨k, hk⟩)).1 := by
  simp [stateAt]

/-- `runPrefix` on `prefixGraph G t ht` matches a single `step` from `stateAt init step G t`. -/
theorem runPrefix_prefixGraph {σ : Type*} (init : σ)
    (step : ∀ t : ℕ, σ → (Fin t → Prop) → σ × ℕ)
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (t : ℕ) (ht : t < n),
      runPrefix init step t (prefixGraph G t ht) =
        step t (stateAt init step G t (le_of_lt ht))
          (fun j ↦ G.Adj ⟨j.1, lt_trans j.2 ht⟩ ⟨t, ht⟩)
  | 0, ht => by
    have hfun : (fun j : Fin 0 ↦ G.Adj ⟨j.1, lt_trans j.2 ht⟩ ⟨0, ht⟩) = Fin.elim0 :=
      funext fun j ↦ j.elim0
    simp [runPrefix, stateAt, hfun]
  | t + 1, ht => by
    have ih := runPrefix_prefixGraph init step G t (Nat.lt_of_succ_lt ht)
    simp only [runPrefix, prefixGraph_comap_castLE, ih]
    rfl

/-- Evaluation of `ofStateful` on vertex `i : Fin n` equals the color output of `step` from
`stateAt init step G i.1`. -/
theorem run_ofStateful {σ : Type*} (init : σ)
    (step : ∀ t : ℕ, σ → (Fin t → Prop) → σ × ℕ)
    {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    (ofStateful init step).run G i =
      (step i.1 (stateAt init step G i.1 (le_of_lt i.2))
        (fun j ↦ G.Adj ⟨j.1, lt_trans j.2 i.2⟩ i)).2 := by
  simpa [ofStateful, run] using congrArg Prod.snd (runPrefix_prefixGraph init step G i.1 i.2)

end OnlineColoringAlg

/-! ### 3. First-Fit Online Coloring -/

/-- One step of the First-Fit online coloring algorithm. -/
noncomputable def firstFitStep (t : ℕ) (col : ℕ → ℕ) (adj : Fin t → Prop) : (ℕ → ℕ) × ℕ := by
  classical
  let nbrCols : Finset ℕ := (Finset.univ.filter adj).image (fun j : Fin t ↦ col j.1)
  let c := mex nbrCols
  exact (Function.update col t c, c)

/-- The First-Fit online coloring algorithm: each arriving vertex receives the smallest natural
number not assigned to any previously arrived neighbor. -/
noncomputable def firstFitAlg : OnlineColoringAlg :=
  OnlineColoringAlg.ofStateful (fun _ : ℕ ↦ 0) firstFitStep

private theorem firstFit_stateAt_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin n), i.1 < k →
      OnlineColoringAlg.stateAt (fun _ ↦ 0) firstFitStep G k hk i.1 = firstFitAlg.run G i
  | 0, _, _, hi => by omega
  | k + 1, hk, i, hi => by
    rw [OnlineColoringAlg.stateAt_succ]
    simp only [firstFitStep, Function.update]
    by_cases hik : i.1 = k
    · have hi' : i = ⟨k, hk⟩ := Fin.ext hik
      subst hi'
      simp only [↓reduceDIte]
      rw [firstFitAlg, OnlineColoringAlg.run_ofStateful]
      rfl
    · simp only [hik, ↓reduceDIte]
      exact firstFit_stateAt_eq G k (Nat.le_of_succ_le hk) i (by omega)

/-- First-Fit produces a proper coloring on every finite simple graph. -/
theorem firstFitAlg_valid {n : ℕ} (G : SimpleGraph (Fin n)) : firstFitAlg.ValidOn G := by
  classical
  intro u v huv
  wlog hlt : u.1 < v.1 generalizing u v
  · have hne : u.1 ≠ v.1 := fun h ↦ G.ne_of_adj huv (Fin.ext h)
    exact (this v u huv.symm (by omega)).symm
  intro heq
  have hv_eq : firstFitAlg.run G v =
      mex ((Finset.univ.filter (fun j : Fin v.1 ↦ G.Adj ⟨j.1, lt_trans j.2 v.2⟩ v)).image
        (fun j : Fin v.1 ↦
          OnlineColoringAlg.stateAt (fun _ ↦ 0) firstFitStep G v.1 (le_of_lt v.2) j.1)) := by
    rw [firstFitAlg, OnlineColoringAlg.run_ofStateful]
    rfl
  have hmem : firstFitAlg.run G u ∈
      (Finset.univ.filter (fun j : Fin v.1 ↦ G.Adj ⟨j.1, lt_trans j.2 v.2⟩ v)).image
        (fun j : Fin v.1 ↦
          OnlineColoringAlg.stateAt (fun _ ↦ 0) firstFitStep G v.1 (le_of_lt v.2) j.1) := by
    refine Finset.mem_image.mpr ⟨⟨u.1, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact huv
    · exact firstFit_stateAt_eq G v.1 (le_of_lt v.2) u hlt
  rw [heq, hv_eq] at hmem
  exact mex_notMem _ hmem

/-- Minimality of First-Fit: if vertex `v` receives color `c`, then for every color `c' < c`,
there exists an earlier neighbor `u` of `v` with color `c'`. -/
theorem firstFitAlg_exists_adj_of_lt {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) {c' : ℕ}
    (hc' : c' < firstFitAlg.run G v) :
    ∃ u : Fin n, u.1 < v.1 ∧ G.Adj u v ∧ firstFitAlg.run G u = c' := by
  classical
  rw [firstFitAlg, OnlineColoringAlg.run_ofStateful] at hc'
  simp only [firstFitStep] at hc'
  have hmem := mem_of_lt_mex hc'
  obtain ⟨j, hjf, hjc⟩ := Finset.mem_image.mp hmem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjf
  refine ⟨⟨j.1, lt_trans j.2 v.2⟩, j.2, hjf, ?_⟩
  rw [← hjc]
  exact (firstFit_stateAt_eq G v.1 (le_of_lt v.2) ⟨j.1, lt_trans j.2 v.2⟩ j.2).symm

/-! ### 4. Odd Girth Closed-Walk Characterization and Even-Diameter -/

/-- Definition 2 (`main.tex:184-186`): the extended odd girth equals the length of the shortest
odd-length closed walk in `G` (or `⊤` if none exists). -/
theorem eoddGirth_eq_iInf_closedWalk {V : Type*} (G : SimpleGraph V) :
    G.eoddGirth = ⨅ a : V, ⨅ w : G.Walk a a, ⨅ (_ : Odd w.length), (w.length : ℕ∞) := by
  apply le_antisymm
  · refine le_iInf fun a ↦ le_iInf fun w ↦ le_iInf fun hodd ↦ ?_
    exact w.eoddGirth_le_length_of_odd hodd
  · rw [le_eoddGirth]
    intro a w _ hodd
    exact iInf_le_of_le a (iInf_le_of_le w (iInf_le_of_le hodd le_rfl))

/-- Real-valued lower bound on the extended odd girth of `G`: every finite odd girth (hence every
odd cycle length) is at least `x`. Bipartite graphs (`G.eoddGirth = ⊤`) satisfy this for all `x`. -/
def oddGirthGeReal {V : Type*} (G : SimpleGraph V) (x : ℝ) : Prop :=
  ∀ m : ℕ, G.eoddGirth = (m : ℕ∞) → x ≤ (m : ℝ)

/-- `oddGirthGeReal` at a natural number `g` is equivalent to `(g : ℕ∞) ≤ G.eoddGirth`. -/
theorem oddGirthGeReal_nat_iff {V : Type*} (G : SimpleGraph V) (g : ℕ) :
    oddGirthGeReal G (g : ℝ) ↔ (g : ℕ∞) ≤ G.eoddGirth := by
  constructor
  · intro h
    cases hg : G.eoddGirth with
    | top => exact le_top
    | coe m =>
      have hm : (g : ℝ) ≤ (m : ℝ) := h m hg
      exact ENat.natCast_le_natCast.mpr (Nat.cast_le.mp hm)
  · intro h m hm
    rw [hm, ENat.natCast_le_natCast] at h
    exact Nat.cast_le.mpr h

/-- `oddGirthGeReal` is antitone in the real threshold. -/
theorem oddGirthGeReal.mono {V : Type*} {G : SimpleGraph V} {x y : ℝ}
    (hxy : x ≤ y) (hy : oddGirthGeReal G y) : oddGirthGeReal G x :=
  fun m hm ↦ hxy.trans (hy m hm)

/-- `oddGirthGeReal` is preserved under subgraphs / embeddings (`G' ⊑ G`). -/
theorem oddGirthGeReal.of_eoddGirth_le {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {x : ℝ} (hle : G.eoddGirth ≤ G'.eoddGirth) (hG : oddGirthGeReal G x) :
    oddGirthGeReal G' x := by
  intro m hm
  cases hg : G.eoddGirth with
  | top =>
    rw [hg, top_le_iff] at hle
    exact absurd (hm.symm.trans hle) (ENat.natCast_ne_top m)
  | coe k =>
    have hkm : k ≤ m := by
      rw [hg, hm, ENat.natCast_le_natCast] at hle
      exact hle
    exact (hG k hg).trans (Nat.cast_le.mpr hkm)

/-- Definition 3 (`main.tex:190-192`): the even-distance between `s` and `t` in `G` is the length
of the shortest even-length walk between `s` and `t`, or `⊤` if none exists. -/
noncomputable def evenDist {V : Type*} (G : SimpleGraph V) (s t : V) : ℕ∞ :=
  ⨅ (w : G.Walk s t) (_ : Even w.length), (w.length : ℕ∞)

/-- Definition 3 (`main.tex:190-192`): the even-diameter of a vertex set `S` in `G` is the
supremum of the even-distances between pairs of vertices in `S`. -/
noncomputable def evenDiam {V : Type*} (G : SimpleGraph V) (S : Set V) : ℕ∞ :=
  ⨆ s ∈ S, ⨆ t ∈ S, evenDist G s t

/-- The even-distance from any vertex to itself is `0`. -/
@[simp]
theorem evenDist_self {V : Type*} (G : SimpleGraph V) (s : V) : evenDist G s s = 0 := by
  apply le_antisymm _ zero_le
  exact iInf_le_of_le .nil (iInf_le_of_le (by simp) (by simp))

/-- Even-distance is symmetric. -/
theorem evenDist_symm {V : Type*} (G : SimpleGraph V) (s t : V) :
    evenDist G s t = evenDist G t s := by
  apply le_antisymm
  · refine le_iInf fun w ↦ le_iInf fun hw ↦ ?_
    exact iInf_le_of_le w.reverse (iInf_le_of_le (by simpa using hw) (by simp))
  · refine le_iInf fun w ↦ le_iInf fun hw ↦ ?_
    exact iInf_le_of_le w.reverse (iInf_le_of_le (by simpa using hw) (by simp))

/-- `evenDist G s t ≤ d` iff there exists an even-length walk from `s` to `t` of length `≤ d`. -/
theorem evenDist_le_nat_iff {V : Type*} {G : SimpleGraph V} {s t : V} {d : ℕ} :
    evenDist G s t ≤ (d : ℕ∞) ↔ ∃ w : G.Walk s t, Even w.length ∧ w.length ≤ d := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hge : ((d + 1 : ℕ) : ℕ∞) ≤ evenDist G s t := by
      refine le_iInf fun w ↦ le_iInf fun hw ↦ ?_
      have hgt : d < w.length := hnone w hw
      exact ENat.natCast_le_natCast.mpr hgt
    have hcontr : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := hge.trans h
    have := ENat.natCast_le_natCast.mp hcontr
    omega
  · rintro ⟨w, hw, hlen⟩
    exact iInf_le_of_le w (iInf_le_of_le hw (ENat.natCast_le_natCast.mpr hlen))

/-- `evenDiam G S ≤ d` iff every pair `s, t ∈ S` is connected by an even walk of length `≤ d`. -/
theorem evenDiam_le_nat_iff {V : Type*} {G : SimpleGraph V} {S : Set V} {d : ℕ} :
    evenDiam G S ≤ (d : ℕ∞) ↔
      ∀ s ∈ S, ∀ t ∈ S, ∃ w : G.Walk s t, Even w.length ∧ w.length ≤ d := by
  simp only [evenDiam, iSup_le_iff, evenDist_le_nat_iff]

/-- Every neighborhood `G.neighborSet w` has even-diameter at most `2`. -/
theorem evenDiam_neighborSet_le_two {V : Type*} (G : SimpleGraph V) (w : V) :
    evenDiam G (G.neighborSet w) ≤ 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, evenDiam_le_nat_iff]
  intro s hs t ht
  exact ⟨.cons hs.symm (.cons ht .nil), ⟨1, rfl⟩, le_rfl⟩

/-- Any subset of a set with even-diameter `≤ d` also has even-diameter `≤ d`. -/
theorem evenDiam_mono_set {V : Type*} (G : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    evenDiam G S ≤ evenDiam G T := by
  refine iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  exact le_iSup_of_le s (le_iSup_of_le (hST hs) (le_iSup_of_le t (le_iSup_of_le (hST ht) le_rfl)))

/-- Adding edges to a graph can only decrease even-distances. -/
theorem evenDist_anti {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (s t : V) :
    evenDist G₂ s t ≤ evenDist G₁ s t := by
  refine le_iInf fun w ↦ le_iInf fun hw ↦ ?_
  exact iInf_le_of_le (w.mapLe h) (iInf_le_of_le (by simpa using hw) (by simp))

/-- Adding edges to a graph can only decrease even-diameters. -/
theorem evenDiam_anti {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (S : Set V) :
    evenDiam G₂ S ≤ evenDiam G₁ S := by
  refine iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  exact (evenDist_anti h s t).trans
    (le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le t (le_iSup_of_le ht le_rfl))))

/-- If `evenDiam G X ≤ d` and `d + 5 ≤ G.eoddGirth`, then no two vertices adjacent to `X` can be
adjacent to each other. -/
theorem not_adj_of_evenDiam_le {V : Type*} {G : SimpleGraph V} {X : Set V} {d : ℕ}
    (hX : evenDiam G X ≤ (d : ℕ∞)) (hg : ((d + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    {y₁ y₂ x₁ x₂ : V} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hy₁ : G.Adj y₁ x₁) (hy₂ : G.Adj y₂ x₂) : ¬ G.Adj y₁ y₂ := by
  intro hadj
  obtain ⟨w, hweven, hwlen⟩ := (evenDiam_le_nat_iff.mp hX) x₁ hx₁ x₂ hx₂
  let cw : G.Walk y₁ y₁ := .cons hy₁ (w.append (.cons hy₂.symm (.cons hadj.symm .nil)))
  have hlen : cw.length = w.length + 3 := by
    simp only [cw, Walk.length_cons, Walk.length_append, Walk.length_nil]
  have hodd : Odd cw.length := by
    obtain ⟨m, hm⟩ := hweven
    exact ⟨m + 1, by omega⟩
  have hle : G.eoddGirth ≤ (cw.length : ℕ∞) := cw.eoddGirth_le_length_of_odd hodd
  have hcontr : ((d + 5 : ℕ) : ℕ∞) ≤ (cw.length : ℕ∞) := hg.trans hle
  have hnat : d + 5 ≤ cw.length := ENat.natCast_le_natCast.mp hcontr
  omega

/-! ### 5. Graph Classes and Conclusion Conjecture -/

/-- A class of finite simple graphs on `Fin n` for every `n : ℕ`. -/
abbrev GraphClass : Type := ∀ n : ℕ, SimpleGraph (Fin n) → Prop

/-- A graph class is hereditary if it is closed under induced subgraphs (arbitrary embeddings). -/
def GraphClass.IsHereditary (C : GraphClass) : Prop :=
  ∀ {m n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n), C n G → C m (G.comap f)

/-- Apply hereditariness of a graph class to an embedding `f : Fin m ↪ Fin n`. -/
theorem GraphClass.IsHereditary.comap {C : GraphClass} (hC : C.IsHereditary)
    {m n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n) (hG : C n G) :
    C m (G.comap f) :=
  hC G f hG

/-- A graph class is closed under adding isolated vertices. -/
def GraphClass.ClosedUnderIsolatedPad (C : GraphClass) : Prop :=
  ∀ {m M : ℕ} (h : m ≤ M) (G : SimpleGraph (Fin m)), C m G → C M (isolatedPad h G)

/-- Apply isolated-vertex padding closure to `G : SimpleGraph (Fin m)`. -/
theorem GraphClass.ClosedUnderIsolatedPad.pad {C : GraphClass} (hC : C.ClosedUnderIsolatedPad)
    {m M : ℕ} (h : m ≤ M) {G : SimpleGraph (Fin m)} (hG : C m G) :
    C M (isolatedPad h G) :=
  hC h G hG

/-- The class of finite simple graphs with extended odd girth at least `g`. -/
def oddGirthClass (g : ℕ) : GraphClass :=
  fun _ G ↦ (g : ℕ∞) ≤ G.eoddGirth

/-- Membership characterization for `oddGirthClass`. -/
theorem oddGirthClass_iff (g n : ℕ) (G : SimpleGraph (Fin n)) :
    oddGirthClass g n G ↔ (g : ℕ∞) ≤ G.eoddGirth :=
  Iff.rfl

/-- `oddGirthClass g` is hereditary. -/
theorem oddGirthClass_isHereditary (g : ℕ) : (oddGirthClass g).IsHereditary := by
  intro m n G f hG
  have hcont : G.comap f ⊑ G := ⟨⟨⟨f, fun {_ _} h ↦ h⟩, f.injective⟩⟩
  exact hG.trans hcont.eoddGirth_le

/-- `oddGirthClass g` is closed under adding isolated vertices. -/
theorem oddGirthClass_closedUnderIsolatedPad (g : ℕ) :
    (oddGirthClass g).ClosedUnderIsolatedPad := by
  intro m M h G hG
  simpa [oddGirthClass, eoddGirth_isolatedPad] using hG

/-- Open conjecture from the Conclusion (`main.tex:569-571`): there exists a constant `c ≥ 1`
such that for every constant odd girth `g`, there is a deterministic online coloring algorithm
achieving `O(n^(c / g))` colors. -/
def OddGirthColoringConjecture : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ g : ℕ, 3 ≤ g → Odd g →
    ∃ (A : OnlineColoringAlg) (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (g : ℕ∞) ≤ G.eoddGirth →
        A.ValidOn G ∧ (A.numColors G : ℝ) ≤ C * (n : ℝ) ^ (c / (g : ℝ))

end Papers.arxiv_2604_27690
