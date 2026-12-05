module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, David Barros Hulak, Ruy J.
   G. B. de Queiroz, "Pair-Trace Absorption Certificates for Regular Induced Subgraphs",
   arXiv:2604.23882, https://arxiv.org/abs/2604.23882. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Pair-Trace Absorption Certificates

This module defines the shared graph-theoretic and linear-algebraic objects for the formalization of
Ramos, Hulak, and de Queiroz, *Pair-Trace Absorption Certificates for Regular Induced Subgraphs*
(`arXiv:2604.23882`):

- Induced degree `inducedDeg`, regular induced subsets `IsRegularInduced`, maximum regular induced
  order `maxRegularInducedSize` (`f(G)`), and extremal function `minMaxRegularInducedSize` (`F(n)`).
- `q`-modular witnesses `IsModular` (§2) and the exact-size modular-witness threshold
  `modularWitnessThreshold` (`M(q, m)`, §4), together with its finiteness via Ramsey's theorem.
- Deletion-tail degree count `tailCount` (`ρ_R`), traces `traceOn` and trace multiplicities
  `traceMultiplicity` (`n_B`), indicator vectors, and quotient spaces modulo constants
  `QuotConst R U = (U → R) ⧸ ⟨1_U⟩` (§5–§6).
- Top-bit labels `IsTopBitLabel` (`b_A`), `q`-fold twin tails `IsQFoldTwinTail` (§8, Def. 8.1),
  core synchronization `CoreSynchronized`, and disjoint equal-trace `q`-tuple deletions
  `IsDisjointEqualTraceTuples`.
-/

namespace Papers.arxiv_2604_23882

public section

variable {V W : Type*}

/-! ### Induced degrees and regular induced subgraphs (§1) -/

/-- Degree of vertex `v` inside the subset `S` of a simple graph `G`, i.e. `deg_S(v) = |N(v) ∩ S|`.
Note that `tailCount G R v` is the same formula when `R` is a deletion tail. -/
noncomputable def inducedDeg (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  let _ := Classical.decRel G.Adj
  (S.filter (G.Adj v)).card

lemma inducedDeg_def (G : SimpleGraph V) (S : Finset V) (v : V) :
    inducedDeg G S v = (@Finset.filter V (G.Adj v) (Classical.decPred _) S).card := by
  rfl

@[simp]
lemma inducedDeg_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    inducedDeg G S v = (S.filter (G.Adj v)).card := by
  rw [inducedDeg_def]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

lemma inducedDeg_eq_induce_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {v : V} (hv : v ∈ S) :
    inducedDeg G S v = (G.induce (S : Set V)).degree ⟨v, hv⟩ := by
  rw [inducedDeg_eq_card_filter, SimpleGraph.degree]
  refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    simp [SimpleGraph.mem_neighborFinset, hu.2]
  · intro u₁ _ u₂ _ h
    exact congrArg Subtype.val h
  · intro ⟨u, huS⟩ hu
    refine ⟨u, Finset.mem_filter.mpr ⟨huS, ?_⟩, rfl⟩
    simpa [SimpleGraph.mem_neighborFinset] using hu

lemma inducedDeg_lt_card (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
    inducedDeg G S v < S.card := by
  classical
  rw [inducedDeg_eq_card_filter]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩
  intro hsub
  have hmem := hsub hv
  rw [Finset.mem_filter] at hmem
  exact G.loopless.irrefl v hmem.2

lemma inducedDeg_le_card_sub_one (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
    inducedDeg G S v ≤ S.card - 1 :=
  Nat.le_sub_one_of_lt (inducedDeg_lt_card G hv)

lemma inducedDeg_congr_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Finset V) (v : V) :
    inducedDeg H (S.map e.toEquiv.toEmbedding) (e v) = inducedDeg G S v := by
  classical
  rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter]
  refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter, Finset.mem_map] at hw
    rcases hw with ⟨⟨u, huS, rfl⟩, hadj⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simpa using huS
    · simpa [e.map_rel_iff] using hadj
  · intro w₁ _ w₂ _ h
    exact e.symm.injective h
  · intro u hu
    rw [Finset.mem_filter] at hu
    refine ⟨e u, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨u, hu.1, rfl⟩, ?_⟩, by simp⟩
    exact (e.map_rel_iff).mpr hu.2

/-- A subset `S` induces a regular subgraph `G[S]` if all vertices of `S` have the same degree
inside `G[S]`. -/
def IsRegularInduced (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ d : ℕ, ∀ v ∈ S, inducedDeg G S v = d

lemma isRegularInduced_def (G : SimpleGraph V) (S : Finset V) :
    IsRegularInduced G S = ∃ d : ℕ, ∀ v ∈ S, inducedDeg G S v = d := by
  rfl

lemma isRegularInduced_iff (G : SimpleGraph V) (S : Finset V) :
    IsRegularInduced G S ↔ ∃ d : ℕ, ∀ v ∈ S, inducedDeg G S v = d := by
  rfl

lemma isRegularInduced_iff_induce_isRegularOfDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    IsRegularInduced G S ↔ ∃ d : ℕ, (G.induce (S : Set V)).IsRegularOfDegree d := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, fun ⟨v, hv⟩ => ?_⟩
    rw [← inducedDeg_eq_induce_degree G S hv]
    exact hd v hv
  · rintro ⟨d, hd⟩
    refine ⟨d, fun v hv => ?_⟩
    rw [inducedDeg_eq_induce_degree G S hv]
    exact hd ⟨v, hv⟩

@[simp]
lemma isRegularInduced_empty (G : SimpleGraph V) : IsRegularInduced G ∅ := by
  exact ⟨0, fun _ hv => absurd hv (Finset.notMem_empty _)⟩

lemma isRegularInduced_singleton (G : SimpleGraph V) (v : V) : IsRegularInduced G {v} := by
  classical
  refine ⟨0, fun u hu => ?_⟩
  rw [Finset.mem_singleton.mp hu, inducedDeg_eq_card_filter, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro w hw
  rw [Finset.mem_singleton.mp hw]
  exact G.loopless.irrefl v

lemma isRegularInduced_of_isClique {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsClique (S : Set V)) : IsRegularInduced G S := by
  classical
  refine ⟨S.card - 1, fun v hv => ?_⟩
  rw [inducedDeg_eq_card_filter]
  have hfilt : S.filter (G.Adj v) = S.erase v := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hu, hadj⟩
      exact ⟨(G.ne_of_adj hadj).symm, hu⟩
    · rintro ⟨huv, hu⟩
      exact ⟨hu, hS hv hu huv.symm⟩
  rw [hfilt, Finset.card_erase_of_mem hv]

lemma isRegularInduced_of_isIndepSet {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) : IsRegularInduced G S := by
  classical
  refine ⟨0, fun v hv => ?_⟩
  rw [inducedDeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu hadj
  exact hS hv hu (G.ne_of_adj hadj) hadj

lemma isRegularInduced_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Finset V} :
    IsRegularInduced H (S.map e.toEquiv.toEmbedding) ↔ IsRegularInduced G S := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, fun v hv => ?_⟩
    rw [← inducedDeg_congr_iso e S v]
    exact hd (e v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
  · rintro ⟨d, hd⟩
    refine ⟨d, fun w hw => ?_⟩
    rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
    change inducedDeg H (S.map e.toEquiv.toEmbedding) (e v) = d
    rw [inducedDeg_congr_iso e S v]
    exact hd v hv

/-- `f(G) = max { |S| : G[S] is regular }` (§1). -/
noncomputable def maxRegularInducedSize (G : SimpleGraph V) [Fintype V] : ℕ :=
  let _ := Classical.decPred (IsRegularInduced G)
  ((Finset.univ.filter (IsRegularInduced G)).image Finset.card).max'
    (by
      refine ⟨0, Finset.mem_image.mpr ⟨∅, ?_, Finset.card_empty⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isRegularInduced_empty G⟩)

lemma card_le_maxRegularInducedSize [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsRegularInduced G S) : S.card ≤ maxRegularInducedSize G := by
  classical
  unfold maxRegularInducedSize
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩

lemma exists_isRegularInduced_card_eq_max [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsRegularInduced G S ∧ S.card = maxRegularInducedSize G := by
  classical
  have hmem : maxRegularInducedSize G ∈
      ((Finset.univ.filter (IsRegularInduced G)).image Finset.card) := by
    unfold maxRegularInducedSize
    exact Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨S, hS, hcard⟩
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard⟩

lemma maxRegularInducedSize_le_card [Fintype V] (G : SimpleGraph V) :
    maxRegularInducedSize G ≤ Fintype.card V := by
  rcases exists_isRegularInduced_card_eq_max G with ⟨S, _, hcard⟩
  rw [← hcard]
  exact Finset.card_le_univ S

lemma maxRegularInducedSize_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    maxRegularInducedSize G = maxRegularInducedSize H := by
  apply le_antisymm
  · rcases exists_isRegularInduced_card_eq_max G with ⟨S, hS, hcard⟩
    rw [← hcard, ← Finset.card_map e.toEquiv.toEmbedding]
    exact card_le_maxRegularInducedSize ((isRegularInduced_map_iso e).mpr hS)
  · rcases exists_isRegularInduced_card_eq_max H with ⟨T, hT, hcard⟩
    rw [← hcard, ← Finset.card_map e.symm.toEquiv.toEmbedding]
    exact card_le_maxRegularInducedSize ((isRegularInduced_map_iso e.symm).mpr hT)

lemma cliqueNum_le_maxRegularInducedSize [Fintype V] (G : SimpleGraph V) :
    G.cliqueNum ≤ maxRegularInducedSize G := by
  rcases G.exists_isNClique_cliqueNum with ⟨S, hS⟩
  rw [← hS.card_eq]
  exact card_le_maxRegularInducedSize (isRegularInduced_of_isClique hS.isClique)

lemma indepNum_le_maxRegularInducedSize [Fintype V] (G : SimpleGraph V) :
    G.indepNum ≤ maxRegularInducedSize G := by
  rcases G.exists_isNIndepSet_indepNum with ⟨S, hS⟩
  rw [← hS.card_eq]
  exact card_le_maxRegularInducedSize (isRegularInduced_of_isIndepSet hS.isIndepSet)

/-- `F(n) = min_{|V(G)| = n} f(G)` (§1). -/
noncomputable def minMaxRegularInducedSize (n : ℕ) : ℕ :=
  sInf (Set.range (fun G : SimpleGraph (Fin n) => maxRegularInducedSize G))

lemma minMaxRegularInducedSize_le [Fintype V] (G : SimpleGraph V) :
    minMaxRegularInducedSize (Fintype.card V) ≤ maxRegularInducedSize G := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  have hiso : G ≃g H := SimpleGraph.Iso.map e G
  rw [maxRegularInducedSize_congr_iso hiso]
  exact Nat.sInf_le ⟨H, rfl⟩

lemma le_minMaxRegularInducedSize_iff (n k : ℕ) :
    k ≤ minMaxRegularInducedSize n ↔
      ∀ G : SimpleGraph (Fin n), k ≤ maxRegularInducedSize G := by
  have hne : (Set.range (fun G : SimpleGraph (Fin n) => maxRegularInducedSize G)).Nonempty :=
    ⟨_, ⊥, rfl⟩
  constructor
  · intro hk G
    exact hk.trans (Nat.sInf_le ⟨G, rfl⟩)
  · intro h
    refine le_csInf hne ?_
    rintro _ ⟨G, rfl⟩
    exact h G

lemma exists_graph_maxRegularInducedSize_eq_min (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), maxRegularInducedSize G = minMaxRegularInducedSize n := by
  have hne : (Set.range (fun G : SimpleGraph (Fin n) => maxRegularInducedSize G)).Nonempty :=
    ⟨_, ⊥, rfl⟩
  exact Nat.sInf_mem hne

/-! ### Modular witnesses and exact-size thresholds (§2, §4) -/

/-- A subset `U ⊆ V(G)` is `q`-modular if all induced degrees in `G[U]` are congruent modulo `q`
(§2). -/
def IsModular (G : SimpleGraph V) (q : ℕ) (U : Finset V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, inducedDeg G U u ≡ inducedDeg G U v [MOD q]

lemma isModular_def (G : SimpleGraph V) (q : ℕ) (U : Finset V) :
    IsModular G q U = ∀ u ∈ U, ∀ v ∈ U, inducedDeg G U u ≡ inducedDeg G U v [MOD q] := by
  rfl

lemma isModular_iff (G : SimpleGraph V) (q : ℕ) (U : Finset V) :
    IsModular G q U ↔ ∀ u ∈ U, ∀ v ∈ U, inducedDeg G U u ≡ inducedDeg G U v [MOD q] := by
  rfl

lemma isModular_of_isRegularInduced {G : SimpleGraph V} {q : ℕ} {U : Finset V}
    (hU : IsRegularInduced G U) : IsModular G q U := by
  rcases hU with ⟨d, hd⟩
  intro u hu v hv
  rw [hd u hu, hd v hv]

lemma isModular_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {q : ℕ} {U : Finset V} :
    IsModular H q (U.map e.toEquiv.toEmbedding) ↔ IsModular G q U := by
  constructor
  · intro h u hu v hv
    rw [← inducedDeg_congr_iso e U u, ← inducedDeg_congr_iso e U v]
    exact h (e u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩) (e v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
  · intro h x hx y hy
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
    change inducedDeg H (U.map e.toEquiv.toEmbedding) (e u) ≡
      inducedDeg H (U.map e.toEquiv.toEmbedding) (e v) [MOD q]
    rw [inducedDeg_congr_iso e U u, inducedDeg_congr_iso e U v]
    exact h u hu v hv

lemma isModular_iff_exists_residue {G : SimpleGraph V} {q : ℕ} {U : Finset V} :
    IsModular G q U ↔ ∃ d : ℕ, ∀ u ∈ U, inducedDeg G U u ≡ d [MOD q] := by
  constructor
  · intro h
    by_cases hU : U.Nonempty
    · rcases hU with ⟨u₀, hu₀⟩
      exact ⟨inducedDeg G U u₀, fun u hu => h u hu u₀ hu₀⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      exact ⟨0, fun _ hu => absurd hu (Finset.notMem_empty _)⟩
  · rintro ⟨d, hd⟩ u hu v hv
    exact (hd u hu).trans (hd v hv).symm

/-- Predicate asserting that every graph with at least `N` vertices contains a `q`-modular witness
of exact size `m` (§4). -/
def ModularWitnessProperty (q m N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
    ∃ U : Finset (Fin n), IsModular G q U ∧ U.card = m

lemma modularWitnessProperty_def (q m N : ℕ) :
    ModularWitnessProperty q m N =
      ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
        ∃ U : Finset (Fin n), IsModular G q U ∧ U.card = m := by
  rfl

lemma modularWitnessProperty_mono {q m N₁ N₂ : ℕ} (h : N₁ ≤ N₂)
    (h1 : ModularWitnessProperty q m N₁) : ModularWitnessProperty q m N₂ :=
  fun n hn => h1 n (h.trans hn)

/-- Finiteness of `M(q, m)` by Ramsey's theorem (§4): every graph on at least `C(2m, m)` vertices
contains a clique or an independent set of size `m`, which is `q`-modular. -/
lemma exists_modularWitnessProperty (q m : ℕ) : ∃ N : ℕ, ModularWitnessProperty q m N := by
  cases m with
  | zero =>
    refine ⟨0, fun n _ G => ⟨∅, isModular_of_isRegularInduced (isRegularInduced_empty G), rfl⟩⟩
  | succ k =>
    refine ⟨(k + k).choose k, fun n hn G => ?_⟩
    have hcard : (k + k).choose k ≤ Nat.card (Fin n) := by simpa using hn
    rcases G.exists_isNClique_or_isNIndepSet_of_choose_le hcard with ⟨A, hA⟩ | ⟨B, hB⟩
    · exact ⟨A, isModular_of_isRegularInduced (isRegularInduced_of_isClique hA.isClique),
        hA.card_eq⟩
    · exact ⟨B, isModular_of_isRegularInduced (isRegularInduced_of_isIndepSet hB.isIndepSet),
        hB.card_eq⟩

/-- `M(q, m)`: the least `N` such that every graph with at least `N` vertices contains a
`q`-modular witness of exact size `m` (§4). -/
noncomputable def modularWitnessThreshold (q m : ℕ) : ℕ :=
  sInf {N : ℕ | ModularWitnessProperty q m N}

lemma modularWitnessProperty_threshold (q m : ℕ) :
    ModularWitnessProperty q m (modularWitnessThreshold q m) := by
  rcases exists_modularWitnessProperty q m with ⟨N, hN⟩
  exact Nat.sInf_mem (s := {N : ℕ | ModularWitnessProperty q m N}) ⟨N, hN⟩

lemma modularWitnessThreshold_le {q m N : ℕ} (h : ModularWitnessProperty q m N) :
    modularWitnessThreshold q m ≤ N :=
  Nat.sInf_le h

lemma exists_isModular_of_threshold_le [Fintype V] {q m : ℕ}
    (hN : modularWitnessThreshold q m ≤ Fintype.card V) (G : SimpleGraph V) :
    ∃ U : Finset V, IsModular G q U ∧ U.card = m := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  have hiso : G ≃g H := SimpleGraph.Iso.map e G
  rcases modularWitnessProperty_threshold q m (Fintype.card V) hN H with ⟨U, hU, hcard⟩
  refine ⟨U.map hiso.symm.toEquiv.toEmbedding, (isModular_map_iso hiso.symm).mpr hU, ?_⟩
  simpa using hcard

/-! ### Deletion tails, traces, and trace multiplicities (§5–§6) -/

/-- Deletion-tail degree count `ρ_R(v) = |N(v) ∩ R|` (§5). -/
noncomputable def tailCount (G : SimpleGraph V) (R : Finset V) (v : V) : ℕ :=
  inducedDeg G R v

lemma tailCount_def (G : SimpleGraph V) (R : Finset V) (v : V) :
    tailCount G R v = inducedDeg G R v := by
  rfl

@[simp]
lemma tailCount_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (v : V) :
    tailCount G R v = (R.filter (G.Adj v)).card :=
  inducedDeg_eq_card_filter G R v

lemma inducedDeg_add_tailCount [DecidableEq V] (G : SimpleGraph V) {W A : Finset V}
    (hWA : W ⊆ A) (v : V) :
    inducedDeg G W v + tailCount G (A \ W) v = inducedDeg G A v := by
  classical
  rw [tailCount_def, inducedDeg_eq_card_filter, inducedDeg_eq_card_filter,
    inducedDeg_eq_card_filter]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨huW, hadj⟩ | ⟨⟨huA, _⟩, hadj⟩)
      · exact ⟨hWA huW, hadj⟩
      · exact ⟨huA, hadj⟩
    · rintro ⟨huA, hadj⟩
      by_cases huW : u ∈ W
      · exact Or.inl ⟨huW, hadj⟩
      · exact Or.inr ⟨⟨huA, huW⟩, hadj⟩
  · exact Finset.disjoint_filter_filter Finset.disjoint_sdiff

/-- The trace of a vertex `x` on a core `U`, namely `N(x) ∩ U` viewed as a `Finset U` (§6). -/
noncomputable def traceOn (G : SimpleGraph V) (U : Finset V) (x : V) : Finset U :=
  let _ := Classical.decRel G.Adj
  Finset.univ.filter (fun u : U => G.Adj x u.1)

lemma traceOn_def (G : SimpleGraph V) (U : Finset V) (x : V) :
    traceOn G U x = @Finset.filter U (fun u : U => G.Adj x u.1) (Classical.decPred _)
      Finset.univ := by
  rfl

@[simp]
lemma mem_traceOn {G : SimpleGraph V} {U : Finset V} {x : V} {u : U} :
    u ∈ traceOn G U x ↔ G.Adj x u.1 := by
  classical
  rw [traceOn_def]
  simp

/-- Multiplicity `n_B = |{x ∈ R : N(x) ∩ U = B}|` of trace `B ⊆ U` in tail `R` (§6). -/
noncomputable def traceMultiplicity (G : SimpleGraph V) (U R : Finset V) (B : Finset U) : ℕ :=
  let _ := Classical.decEq (Finset U)
  (R.filter (fun x => traceOn G U x = B)).card

lemma traceMultiplicity_def (G : SimpleGraph V) (U R : Finset V) (B : Finset U) :
    traceMultiplicity G U R B =
      (@Finset.filter V (fun x => traceOn G U x = B) (Classical.decPred _) R).card := by
  rfl

lemma traceMultiplicity_eq_card_filter (G : SimpleGraph V) (U R : Finset V) (B : Finset U)
    [DecidablePred (fun x => traceOn G U x = B)] :
    traceMultiplicity G U R B = (R.filter (fun x => traceOn G U x = B)).card := by
  rw [traceMultiplicity_def]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Indicator vector `1_B : U → R` of a trace `B : Finset U` in a semiring `R`. -/
noncomputable def indicatorVec (R : Type*) [Zero R] [One R] {U : Type*} (B : Finset U) (u : U) :
    R :=
  let _ := Classical.decPred (· ∈ B)
  if u ∈ B then 1 else 0

lemma indicatorVec_def (R : Type*) [Zero R] [One R] {U : Type*} (B : Finset U) (u : U) :
    indicatorVec R B u = @ite R (u ∈ B) (Classical.dec _) 1 0 := by
  rfl

@[simp]
lemma indicatorVec_of_mem (R : Type*) [Zero R] [One R] {U : Type*} {B : Finset U} {u : U}
    (hu : u ∈ B) : indicatorVec R B u = 1 := by
  classical
  simp [indicatorVec_def, hu]

@[simp]
lemma indicatorVec_of_notMem (R : Type*) [Zero R] [One R] {U : Type*} {B : Finset U} {u : U}
    (hu : u ∉ B) : indicatorVec R B u = 0 := by
  classical
  simp [indicatorVec_def, hu]

@[simp]
lemma indicatorVec_empty (R : Type*) [Zero R] [One R] {U : Type*} :
    indicatorVec R (∅ : Finset U) = 0 := by
  ext u
  simp

@[simp]
lemma indicatorVec_univ (R : Type*) [Zero R] [One R] {U : Type*} [Fintype U] :
    indicatorVec R (Finset.univ : Finset U) = fun _ => 1 := by
  ext u
  simp

lemma indicatorVec_compl (R : Type*) [Ring R] {U : Type*} [Fintype U] [DecidableEq U]
    (B : Finset U) :
    indicatorVec R Bᶜ = (fun _ : U => (1 : R)) - indicatorVec R B := by
  ext u
  by_cases hu : u ∈ B <;> simp [hu]

/-- Decomposition `ρ_R(u) = ∑_{B ⊆ U} n_B · 1_B(u)` (§6). -/
lemma tailCount_eq_sum_traceMultiplicity (G : SimpleGraph V) (U R : Finset V) (u : U) :
    tailCount G R u.1 =
      ∑ B : Finset U, traceMultiplicity G U R B * indicatorVec ℕ B u := by
  classical
  rw [tailCount_eq_card_filter]
  have hpart : R.filter (G.Adj u.1) =
      (Finset.univ.filter (fun B : Finset U => u ∈ B)).biUnion
        (fun B => R.filter (fun x => traceOn G U x = B)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hxR, hadj⟩
      exact ⟨traceOn G U x, mem_traceOn.mpr hadj.symm, hxR, rfl⟩
    · rintro ⟨B, huB, hxR, rfl⟩
      exact ⟨hxR, (mem_traceOn.mp huB).symm⟩
  rw [hpart, Finset.card_biUnion]
  · trans ∑ B ∈ Finset.univ.filter (fun B : Finset U => u ∈ B),
        traceMultiplicity G U R B * indicatorVec ℕ B u
    · refine Finset.sum_congr rfl fun B hB => ?_
      have huB : u ∈ B := (Finset.mem_filter.mp hB).2
      rw [indicatorVec_of_mem ℕ huB, mul_one, traceMultiplicity_eq_card_filter]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases huB : u ∈ B <;> simp [huB]
  · intro B₁ _ B₂ _ hne
    change Disjoint (R.filter (fun x => traceOn G U x = B₁))
      (R.filter (fun x => traceOn G U x = B₂))
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

lemma tailCount_cast_eq_sum_traceMultiplicity (R_ring : Type*) [CommRing R_ring]
    (G : SimpleGraph V) (U R : Finset V) (u : U) :
    (tailCount G R u.1 : R_ring) =
      ∑ B : Finset U, (traceMultiplicity G U R B : R_ring) * indicatorVec R_ring B u := by
  rw [tailCount_eq_sum_traceMultiplicity]
  push_cast
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hu : u ∈ B <;> simp [hu]

/-! ### Quotient space modulo constant functions (§6, §8) -/

/-- The `R`-submodule of constant functions `⟨1_U⟩ ⊆ R^U`. -/
def constSubmodule (R : Type*) [CommRing R] (U : Type*) : Submodule R (U → R) :=
  Submodule.span R {fun _ : U => (1 : R)}

lemma constSubmodule_def (R : Type*) [CommRing R] (U : Type*) :
    constSubmodule R U = Submodule.span R {fun _ : U => (1 : R)} := by
  rfl

@[simp]
lemma mem_constSubmodule_iff {R : Type*} [CommRing R] {U : Type*} {f : U → R} :
    f ∈ constSubmodule R U ↔ ∃ c : R, ∀ u : U, f u = c := by
  rw [constSubmodule_def, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun u => by simpa using (congrFun hc u).symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by ext u; simpa using (hc u).symm⟩

/-- Quotient module `R^U / ⟨1_U⟩` of functions on `U` modulo constant functions. -/
abbrev QuotConst (R : Type*) [CommRing R] (U : Type*) : Type _ :=
  (U → R) ⧸ constSubmodule R U

/-- Quotient projection `R^U →ₗ[R] R^U / ⟨1_U⟩`. -/
abbrev quotMk (R : Type*) [CommRing R] (U : Type*) : (U → R) →ₗ[R] QuotConst R U :=
  (constSubmodule R U).mkQ

lemma quotMk_eq_zero_iff {R : Type*} [CommRing R] {U : Type*} {f : U → R} :
    quotMk R U f = 0 ↔ ∃ c : R, ∀ u : U, f u = c := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_constSubmodule_iff]

lemma quotMk_eq_iff {R : Type*} [CommRing R] {U : Type*} {f g : U → R} :
    quotMk R U f = quotMk R U g ↔ ∃ c : R, ∀ u : U, f u - g u = c := by
  rw [← sub_eq_zero, ← map_sub, quotMk_eq_zero_iff]
  rfl

lemma quotMk_const (R : Type*) [CommRing R] (U : Type*) (c : R) :
    quotMk R U (fun _ : U => c) = 0 :=
  quotMk_eq_zero_iff.mpr ⟨c, fun _ => rfl⟩

lemma quotMk_indicatorVec_empty (R : Type*) [CommRing R] {U : Type*} :
    quotMk R U (indicatorVec R (∅ : Finset U)) = 0 := by
  rw [indicatorVec_empty, map_zero]

lemma quotMk_indicatorVec_univ (R : Type*) [CommRing R] {U : Type*} [Fintype U] :
    quotMk R U (indicatorVec R (Finset.univ : Finset U)) = 0 := by
  rw [indicatorVec_univ, quotMk_const]

lemma quotMk_indicatorVec_compl (R : Type*) [CommRing R] {U : Type*} [Fintype U] [DecidableEq U]
    (B : Finset U) :
    quotMk R U (indicatorVec R Bᶜ) = -quotMk R U (indicatorVec R B) := by
  rw [indicatorVec_compl, map_sub, quotMk_const, zero_sub]

/-! ### Top-bit labels (§5) -/

/-- A function `b : V → ZMod 2` is a top-bit label on a `q`-modular witness `A` relative to lift
`d` if `deg_A(v) ≡ d + q · b(v) (mod 2q)` for all `v ∈ A` (§5). -/
def IsTopBitLabel (G : SimpleGraph V) (q : ℕ) (A : Finset V) (d : ℕ) (b : V → ZMod 2) : Prop :=
  ∀ v ∈ A, inducedDeg G A v ≡ d + q * (b v).val [MOD 2 * q]

lemma isTopBitLabel_def (G : SimpleGraph V) (q : ℕ) (A : Finset V) (d : ℕ) (b : V → ZMod 2) :
    IsTopBitLabel G q A d b = ∀ v ∈ A, inducedDeg G A v ≡ d + q * (b v).val [MOD 2 * q] := by
  rfl

lemma exists_topBitLabel {G : SimpleGraph V} {q : ℕ} (hq : 0 < q) {A : Finset V}
    (hA : IsModular G q A) :
    ∃ (d : ℕ) (b : V → ZMod 2), IsTopBitLabel G q A d b := by
  rcases isModular_iff_exists_residue.mp hA with ⟨d, hd⟩
  let b : V → ZMod 2 := fun v =>
    if inducedDeg G A v % (2 * q) = d % (2 * q) then 0 else 1
  refine ⟨d, b, fun v hv => ?_⟩
  have hmod : inducedDeg G A v % q = d % q := hd v hv
  have hcases : ∀ x : ℕ, x % (2 * q) = x % q ∨ x % (2 * q) = x % q + q := by
    intro x
    have hdiv := Nat.div_add_mod x q
    have hrem : x % q < q := Nat.mod_lt x hq
    rcases Nat.even_or_odd (x / q) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      have hx : x = x % q + 2 * q * k := by
        calc x = q * (x / q) + x % q := hdiv.symm
          _ = q * (k + k) + x % q := by rw [hk]
          _ = x % q + 2 * q * k := by ring
      conv_lhs => rw [hx]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · right
      have hx : x = (x % q + q) + 2 * q * k := by
        calc x = q * (x / q) + x % q := hdiv.symm
          _ = q * (2 * k + 1) + x % q := by rw [hk]
          _ = (x % q + q) + 2 * q * k := by ring
      conv_lhs => rw [hx]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  change inducedDeg G A v % (2 * q) = (d + q * (b v).val) % (2 * q)
  by_cases heq : inducedDeg G A v % (2 * q) = d % (2 * q)
  · simp [b, heq]
  · have hb : (b v).val = 1 := by simp [b, heq]; rfl
    rw [hb, mul_one]
    have hadd : (d + q) % (2 * q) = (d % (2 * q) + q) % (2 * q) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show q < 2 * q by omega)]
    have hlt : d % q < q := Nat.mod_lt d hq
    rcases hcases (inducedDeg G A v) with hv1 | hv2 <;> rcases hcases d with hd1 | hd2
    · exact absurd (hv1.trans (hmod.trans hd1.symm)) heq
    · rw [hadd, hd2, hv1, hmod]
      have hsum : d % q + q + q = d % q + 2 * q * 1 := by ring
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show d % q < 2 * q by omega)]
    · rw [hadd, hd1, hv2, hmod, Nat.mod_eq_of_lt (show d % q + q < 2 * q by omega)]
    · exact absurd (hv2.trans (by rw [hmod, ← hd2])) heq

lemma topBitLabel_quotMk_eq {G : SimpleGraph V} {q : ℕ} (hq : 0 < q) {A U : Finset V}
    (hUA : U ⊆ A) {d₁ d₂ : ℕ} {b₁ b₂ : V → ZMod 2}
    (hb₁ : IsTopBitLabel G q A d₁ b₁) (hb₂ : IsTopBitLabel G q A d₂ b₂) :
    quotMk (ZMod 2) U (fun u : U => b₁ u.1) = quotMk (ZMod 2) U (fun u : U => b₂ u.1) := by
  by_cases hU : U.Nonempty
  · rcases hU with ⟨u₀, hu₀⟩
    rw [quotMk_eq_iff]
    refine ⟨b₁ u₀ - b₂ u₀, fun u => ?_⟩
    have hrel : ∀ v ∈ A, ((d₁ : ℤ) + q * (b₁ v).val : ℤ) ≡
        ((d₂ : ℤ) + q * (b₂ v).val : ℤ) [ZMOD (2 * q : ℤ)] := by
      intro v hv
      have h1 := hb₁ v hv
      have h2 := hb₂ v hv
      have h3 : d₁ + q * (b₁ v).val ≡ d₂ + q * (b₂ v).val [MOD 2 * q] := h1.symm.trans h2
      exact_mod_cast h3
    have hdiff := (hrel u.1 (hUA u.2)).sub (hrel u₀ (hUA hu₀))
    have hsimp : ((d₁ : ℤ) + q * (b₁ u.1).val) - ((d₁ : ℤ) + q * (b₁ u₀).val) =
        (q : ℤ) * ((b₁ u.1).val - (b₁ u₀).val) := by ring
    have hsimp2 : ((d₂ : ℤ) + q * (b₂ u.1).val) - ((d₂ : ℤ) + q * (b₂ u₀).val) =
        (q : ℤ) * ((b₂ u.1).val - (b₂ u₀).val) := by ring
    rw [hsimp, hsimp2] at hdiff
    rw [Int.modEq_iff_dvd] at hdiff
    rcases hdiff with ⟨k, hk⟩
    have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    have hdiv : ((b₂ u.1).val : ℤ) - (b₂ u₀).val - (((b₁ u.1).val : ℤ) - (b₁ u₀).val) =
        2 * k := by
      have : (q : ℤ) * (((b₂ u.1).val : ℤ) - (b₂ u₀).val -
          (((b₁ u.1).val : ℤ) - (b₁ u₀).val)) = (q : ℤ) * (2 * k) := by linarith
      exact mul_left_cancel₀ hq0 this
    have hz : ((b₂ u.1 - b₂ u₀ - (b₁ u.1 - b₁ u₀) : ZMod 2)) = 0 := by
      have hcast : ((((b₂ u.1).val : ℤ) - (b₂ u₀).val -
          (((b₁ u.1).val : ℤ) - (b₁ u₀).val) : ℤ) : ZMod 2) = 0 := by
        rw [hdiv]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        simp [h2]
      simpa using hcast
    have : b₁ u.1 - b₂ u.1 = b₁ u₀ - b₂ u₀ := by
      rw [← sub_eq_zero]
      have hneg : b₁ u.1 - b₂ u.1 - (b₁ u₀ - b₂ u₀) =
          -(b₂ u.1 - b₂ u₀ - (b₁ u.1 - b₁ u₀)) := by ring
      rw [hneg, hz, neg_zero]
    exact this
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    rw [quotMk_eq_iff]
    refine ⟨0, fun ⟨x, hx⟩ => ?_⟩
    rw [hU] at hx
    exact absurd hx (Finset.notMem_empty _)

/-! ### `q`-fold twin tails, core synchronization, and equal-trace deletions (§8) -/

/-- `D = A \ U` is a `q`-fold twin tail over `U` with blocks `P_i` and common traces `B_i`
(Definition 8.1, `def:q-fold-tail`). -/
structure IsQFoldTwinTail [DecidableEq V] (G : SimpleGraph V) (q : ℕ) (A U : Finset V)
    {ι : Type*} [Fintype ι] (P : ι → Finset V) (B : ι → Finset U) : Prop where
  pairwiseDisjoint : Pairwise (fun i j => Disjoint (P i) (P j))
  biUnion_eq : Finset.univ.biUnion P = A \ U
  card_eq : ∀ i, (P i).card = q
  trace_eq : ∀ i, ∀ x ∈ P i, traceOn G U x = B i

lemma IsQFoldTwinTail.subset_sdiff [DecidableEq V] {G : SimpleGraph V} {q : ℕ} {A U : Finset V}
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (h : IsQFoldTwinTail G q A U P B) (i : ι) : P i ⊆ A \ U := by
  rw [← h.biUnion_eq]
  exact Finset.subset_biUnion_of_mem P (Finset.mem_univ i)

lemma IsQFoldTwinTail.tailCount_biUnion [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    {A U : Finset V} {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (h : IsQFoldTwinTail G q A U P B) (I : Finset ι) (u : U) :
    tailCount G (I.biUnion P) u.1 = q * (I.filter (fun i => u ∈ B i)).card := by
  classical
  rw [tailCount_eq_card_filter, Finset.filter_biUnion, Finset.card_biUnion]
  · have hterm : ∀ i ∈ I.filter (fun i => u ∈ B i), (P i).filter (G.Adj u.1) = P i := by
      intro i hi
      rw [Finset.filter_eq_self]
      intro x hx
      have htr : traceOn G U x = B i := h.trace_eq i x hx
      have huB : u ∈ traceOn G U x := htr.symm ▸ (Finset.mem_filter.mp hi).2
      exact (mem_traceOn.mp huB).symm
    have hzero : ∀ i ∈ I, u ∉ B i → ((P i).filter (G.Adj u.1)).card = 0 := by
      intro i _ hnot
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hadj
      have htr : traceOn G U x = B i := h.trace_eq i x hx
      exact hnot (htr ▸ mem_traceOn.mpr hadj.symm)
    rw [← Finset.sum_filter_add_sum_filter_not I (fun i => u ∈ B i)]
    have h2 : ∑ i ∈ I.filter (fun i => u ∉ B i), ((P i).filter (G.Adj u.1)).card = 0 :=
      Finset.sum_eq_zero fun i hi => hzero i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    rw [h2, add_zero]
    trans ∑ i ∈ I.filter (fun i => u ∈ B i), q
    · exact Finset.sum_congr rfl fun i hi => by rw [hterm i hi, h.card_eq i]
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro i _ j _ hij
    exact Finset.disjoint_filter_filter (h.pairwiseDisjoint hij)

/-- Formula `ρ_D(u) = q · |{i : u ∈ B_i}|` from Definition 8.1 (`def:q-fold-tail`). -/
lemma IsQFoldTwinTail.tailCount_eq [DecidableEq V] {G : SimpleGraph V} {q : ℕ} {A U : Finset V}
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (h : IsQFoldTwinTail G q A U P B) (u : U) :
    tailCount G (A \ U) u.1 = q * (Finset.univ.filter (fun i => u ∈ B i)).card := by
  rw [← h.biUnion_eq]
  exact h.tailCount_biUnion Finset.univ u

/-- The core `U` is synchronized modulo `m` inside `G[W]` if all vertices of `U` have congruent
degrees modulo `m` inside `G[W]` (§8). -/
def CoreSynchronized (G : SimpleGraph V) (m : ℕ) (W U : Finset V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, inducedDeg G W u ≡ inducedDeg G W v [MOD m]

lemma coreSynchronized_def (G : SimpleGraph V) (m : ℕ) (W U : Finset V) :
    CoreSynchronized G m W U =
      ∀ u ∈ U, ∀ v ∈ U, inducedDeg G W u ≡ inducedDeg G W v [MOD m] := by
  rfl

lemma coreSynchronized_self_iff (G : SimpleGraph V) (m : ℕ) (U : Finset V) :
    CoreSynchronized G m U U ↔ IsModular G m U := by
  rfl

/-- `E ⊆ A \ U` is a disjoint union of `k` equal-trace `q`-tuples over `U` from `A \ U` (§8). -/
def IsDisjointEqualTraceTuplesCard [DecidableEq V] (G : SimpleGraph V) (q : ℕ)
    (A U E : Finset V) (k : ℕ) : Prop :=
  ∃ (P : Fin k → Finset V) (B : Fin k → Finset U),
    Pairwise (fun i j => Disjoint (P i) (P j)) ∧
    Finset.univ.biUnion P = E ∧
    E ⊆ A \ U ∧
    (∀ i, (P i).card = q) ∧
    (∀ i, ∀ x ∈ P i, traceOn G U x = B i)

lemma isDisjointEqualTraceTuplesCard_def [DecidableEq V] (G : SimpleGraph V) (q : ℕ)
    (A U E : Finset V) (k : ℕ) :
    IsDisjointEqualTraceTuplesCard G q A U E k =
      ∃ (P : Fin k → Finset V) (B : Fin k → Finset U),
        Pairwise (fun i j => Disjoint (P i) (P j)) ∧
        Finset.univ.biUnion P = E ∧
        E ⊆ A \ U ∧
        (∀ i, (P i).card = q) ∧
        (∀ i, ∀ x ∈ P i, traceOn G U x = B i) := by
  rfl

lemma isDisjointEqualTraceTuplesCard_iff [DecidableEq V] (G : SimpleGraph V) (q : ℕ)
    (A U E : Finset V) (k : ℕ) :
    IsDisjointEqualTraceTuplesCard G q A U E k ↔
      ∃ (P : Fin k → Finset V) (B : Fin k → Finset U),
        Pairwise (fun i j => Disjoint (P i) (P j)) ∧
        Finset.univ.biUnion P = E ∧
        E ⊆ A \ U ∧
        (∀ i, (P i).card = q) ∧
        (∀ i, ∀ x ∈ P i, traceOn G U x = B i) := by
  rfl

/-- `E ⊆ A \ U` is a disjoint union of finitely many equal-trace `q`-tuples over `U` from
`A \ U` (§8). -/
def IsDisjointEqualTraceTuples [DecidableEq V] (G : SimpleGraph V) (q : ℕ)
    (A U E : Finset V) : Prop :=
  ∃ k : ℕ, IsDisjointEqualTraceTuplesCard G q A U E k

lemma isDisjointEqualTraceTuples_def [DecidableEq V] (G : SimpleGraph V) (q : ℕ)
    (A U E : Finset V) :
    IsDisjointEqualTraceTuples G q A U E =
      ∃ k : ℕ, IsDisjointEqualTraceTuplesCard G q A U E k := by
  rfl

lemma isDisjointEqualTraceTuples_iff [DecidableEq V] (G : SimpleGraph V) (q : ℕ)
    (A U E : Finset V) :
    IsDisjointEqualTraceTuples G q A U E ↔
      ∃ k : ℕ, IsDisjointEqualTraceTuplesCard G q A U E k := by
  rfl

lemma isDisjointEqualTraceTuplesCard_card_eq [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    {A U E : Finset V} {k : ℕ} (h : IsDisjointEqualTraceTuplesCard G q A U E k) :
    E.card = k * q := by
  rcases h with ⟨P, _, hdisj, hunion, _, hcard, _⟩
  rw [← hunion, Finset.card_biUnion (fun i _ j _ hij => hdisj hij)]
  simp [hcard]

lemma isDisjointEqualTraceTuplesCard_tailCount [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    {U E : Finset V} {k : ℕ} {P : Fin k → Finset V} {B : Fin k → Finset U}
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hunion : Finset.univ.biUnion P = E)
    (hcard : ∀ i, (P i).card = q)
    (htrace : ∀ i, ∀ x ∈ P i, traceOn G U x = B i) (u : U) :
    tailCount G E u.1 = q * (Finset.univ.filter (fun i => u ∈ B i)).card := by
  classical
  rw [← hunion, tailCount_eq_card_filter, Finset.filter_biUnion, Finset.card_biUnion]
  · have hterm : ∀ i ∈ Finset.univ.filter (fun i => u ∈ B i),
        (P i).filter (G.Adj u.1) = P i := by
      intro i hi
      rw [Finset.filter_eq_self]
      intro x hx
      have huB : u ∈ traceOn G U x := (htrace i x hx).symm ▸ (Finset.mem_filter.mp hi).2
      exact (mem_traceOn.mp huB).symm
    have hzero : ∀ i ∈ Finset.univ, u ∉ B i → ((P i).filter (G.Adj u.1)).card = 0 := by
      intro i _ hnot
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hadj
      exact hnot ((htrace i x hx) ▸ mem_traceOn.mpr hadj.symm)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => u ∈ B i)]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => u ∉ B i), ((P i).filter (G.Adj u.1)).card = 0 :=
      Finset.sum_eq_zero fun i hi => hzero i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    rw [h2, add_zero]
    trans ∑ i ∈ Finset.univ.filter (fun i => u ∈ B i), q
    · exact Finset.sum_congr rfl fun i hi => by rw [hterm i hi, hcard i]
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro i _ j _ hij
    exact Finset.disjoint_filter_filter (hdisj hij)

end

end Papers.arxiv_2604_23882
