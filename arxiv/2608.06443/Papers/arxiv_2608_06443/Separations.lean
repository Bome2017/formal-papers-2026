module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa-Marie Jaser, Jacobo Torán, "The blue
   pebbling cost and the space in tree-like and negative Resolution", arXiv:2608.06443,
   https://arxiv.org/abs/2608.06443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06443.RoadGraphBounds
public import Papers.arxiv_2608_06443.PositiveResolutionLower
public import Papers.arxiv_2608_06443.PTC76
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Separating Space in Tree-Like, Negative, and Positive Resolution

This module formalizes Section 6 (`newversion-3.tex:1807-1872`), establishing both directions of
space separations between tree-like Resolution and negative/positive Resolution, together with
unconditional non-degenerate joint-hypothesis witnesses for the main theorems of the paper.

## Main results

* `Papers.arxiv_2608_06443.nClauseSpace_pebOr_roadDigraph_two_le`: `N-CS(Peb_{R(2, l)}[∨]) ≤ 11`
  for all `l ≥ 2`.
* `Papers.arxiv_2608_06443.exists_tree_vs_neg_log_separation`: **Theorem L1814**
  (`newversion-3.tex:1814-1822`), the family `F_n = Peb_{R(2, n + 2)}[∨]` has `≤ 4n + 8` variables,
  `T-CS(F_n) = Θ(log n)`, and `N-CS(F_n) ≤ 11`.
* `Papers.arxiv_2608_06443.treeClauseSpace_pebFormula_le_three`,
  `Papers.arxiv_2608_06443.treeClauseSpace_pebFormulaNeg_le_three`: `T-CS(Peb_G) ≤ 3` and
  `T-CS(\widehat{Peb_G}) ≤ 3` for every finite acyclic digraph `G`.
* `Papers.arxiv_2608_06443.exists_tree_vs_pos_neg_separation`: **Theorem `thm:tree-pcs`**
  (`newversion-3.tex:1829-1872`), the unsatisfiable families `F_k = Peb_{G_k}` and
  `H_k = \widehat{Peb_{G_k}}` on the Paul–Tarjan–Celoni DAGs `G_k` have `N_k` variables,
  `T-CS(F_k) ≤ 3`, `T-CS(H_k) ≤ 3`, `P-CS(F_k) ≥ c · N_k / log N_k`, and
  `N-CS(H_k) ≥ c · N_k / log N_k` for an explicit constant `c > 0`.
* `Papers.arxiv_2608_06443.main_theorems_nonvacuous`: unconditional non-degenerate witness
  simultaneously realizing the hypotheses of the main results.
-/

public section

namespace Papers.arxiv_2608_06443

open Cslib.Pebbling Cslib.Logic.PL

section RoadGraphNegativeUpper

/-- Helper: picking one negated copy `((u, f u), false)` per predecessor `u ∈ L` produces a clause
in `liftOrClause (L.map (·, false) ++ [(w, true)])`. -/
private theorem mem_liftOrClause_pebChoice {V : Type*} (L : List V) (w : V) (f : V → Bool) :
    L.map (fun u => ((u, f u), false)) ++ [((w, false), true), ((w, true), true)] ∈
      liftOrClause (L.map (·, false) ++ [(w, true)]) := by
  induction L with
  | nil => simp [liftOrClause_nil, liftOrClause_cons_true]
  | cons u rest ih =>
    simp only [List.map_cons, List.cons_append,
      liftOrClause_cons_false, List.mem_append, List.mem_map]
    cases f u
    · exact Or.inl ⟨_, ih, rfl⟩
    · exact Or.inr ⟨_, ih, rfl⟩

/-- Axiom membership in `toSetCNF (pebOr G z)` for any vertex `w` with exact predecessor pair
`{u₁, u₂}` (`u₁ ≠ u₂`). -/
private theorem mem_toSetCNF_pebOr_pair {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} {z w u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (hpred : ∀ u, G.Adj u w ↔ u = u₁ ∨ u = u₂) (a b : Bool) :
    ({((u₁, a), false), ((u₂, b), false), ((w, false), true), ((w, true), true)} :
        SetClause (V × Bool)) ∈ toSetCNF (pebOr G z) := by
  let f : V → Bool := fun u => if u = u₁ then a else b
  have hcl := mem_liftOrClause_pebChoice (predList G w) w f
  have hmem : (predList G w).map (fun u => ((u, f u), false)) ++
      [((w, false), true), ((w, true), true)] ∈ pebOr G z := by
    simp only [pebOr_eq_liftOrCNF, liftOrCNF_eq_flatMap, List.mem_flatMap]
    refine ⟨pebClause G w, ?_, hcl⟩
    simp only [pebFormula_eq_cons, List.mem_cons, List.mem_map]
    exact Or.inr ⟨w, Finset.mem_toList.2 (Finset.mem_univ w), rfl⟩
  have hset : ((predList G w).map (fun u => ((u, f u), false)) ++
      [((w, false), true), ((w, true), true)]).toFinset =
      {((u₁, a), false), ((u₂, b), false), ((w, false), true), ((w, true), true)} := by
    ext l
    simp only [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨u, hu, rfl⟩ | rfl | rfl)
      · rcases (hpred u).1 ((mem_predList G).1 hu) with rfl | rfl
        · exact Or.inl (by simp [f])
        · exact Or.inr (Or.inl (by simp [f, hne.symm]))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl ⟨u₁, (mem_predList G).2 ((hpred u₁).2 (Or.inl rfl)), by simp [f]⟩
      · exact Or.inl ⟨u₂, (mem_predList G).2 ((hpred u₂).2 (Or.inr rfl)), by simp [f, hne.symm]⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  rw [← hset]
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, hmem, rfl⟩)

/-- Axiom membership in `toSetCNF (pebOr G z)` for any source vertex `w`. -/
private theorem mem_toSetCNF_pebOr_source {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} {z w : V} (hsrc : ∀ u, ¬ G.Adj u w) :
    ({((w, false), true), ((w, true), true)} : SetClause (V × Bool)) ∈ toSetCNF (pebOr G z) := by
  have hnil : predList G w = [] := by
    cases h : predList G w with
    | nil => rfl
    | cons u _ =>
      exfalso
      exact hsrc u ((mem_predList G).1 (h ▸ List.mem_cons_self))
  have hmem : [((w, false), true), ((w, true), true)] ∈ pebOr G z := by
    simp only [pebOr_eq_liftOrCNF, liftOrCNF_eq_flatMap, List.mem_flatMap]
    refine ⟨pebClause G w, ?_, ?_⟩
    · simp only [pebFormula_eq_cons, List.mem_cons, List.mem_map]
      exact Or.inr ⟨w, Finset.mem_toList.2 (Finset.mem_univ w), rfl⟩
    · simp [pebClause_eq_append, hnil, liftOrClause_nil, liftOrClause_cons_true]
  have hset : ([((w, false), true), ((w, true), true)] : Clause (V × Bool)).toFinset =
      {((w, false), true), ((w, true), true)} := by
    ext l; simp
  rw [← hset]
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, hmem, rfl⟩)

/-- Sink unit axioms in `toSetCNF (pebOr G z)`. -/
private theorem mem_toSetCNF_pebOr_sink {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} (z : V) (b : Bool) :
    ({((z, b), false)} : SetClause (V × Bool)) ∈ toSetCNF (pebOr G z) := by
  have hmem : [((z, b), false)] ∈ pebOr G z := by
    simp only [pebOr_eq_liftOrCNF, liftOrCNF_eq_flatMap, List.mem_flatMap]
    refine ⟨[(z, false)], List.mem_cons_self, ?_⟩
    cases b <;> simp [liftOrClause_nil, liftOrClause_cons_false]
  have hset : ([((z, b), false)] : Clause (V × Bool)).toFinset = {((z, b), false)} := by
    ext l; simp
  rw [← hset]
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, hmem, rfl⟩)

/-- Two-step negative Resolution macro: given an axiom
`A = insert (x₀, true) (insert (x₁, true) N)` (`x₀ ≠ x₁`, `N` purely negative) and two purely
negative clauses `C₀ = insert (x₀, false) E`, `C₁ = insert (x₁, false) E` already in memory `M`
with `M.card + 2 ≤ s` and `(x₁, false) ∉ E`, `(x₀, false) ∉ E`, derives `N ∪ E` in `nConfigLTS`
returning to `insert (N ∪ E) M`. -/
private theorem nConfigLTS_resolve_two_pos {W : Type*} [DecidableEq W]
    {Φ : SetCNF W} {s : ℕ} {M : Finset (SetClause W)} {x₀ x₁ : W} (hx : x₀ ≠ x₁)
    {N E : SetClause W}
    (hNneg : IsNegSetClause N) (hEneg : IsNegSetClause E)
    (hx0E : (x₀, false) ∉ E) (hx1E : (x₁, false) ∉ E)
    (hA : insert (x₀, true) (insert (x₁, true) N) ∈ Φ)
    (hC0 : insert (x₀, false) E ∈ M) (hC1 : insert (x₁, false) E ∈ M)
    (hM : M.card + 2 ≤ s) :
    ∃ ms, (nConfigLTS Φ s).MTr M ms (insert (N ∪ E) M) := by
  set A : SetClause W := insert (x₀, true) (insert (x₁, true) N)
  set C₀ : SetClause W := insert (x₀, false) E
  set C₁ : SetClause W := insert (x₁, false) E
  set H : SetClause W := insert (x₁, true) (N ∪ E)
  have hC0_neg : IsNegSetClause C₀ := fun l hl =>
    (Finset.mem_insert.1 hl).elim (fun h => by rw [h]) (hEneg l)
  have hC1_neg : IsNegSetClause C₁ := fun l hl =>
    (Finset.mem_insert.1 hl).elim (fun h => by rw [h]) (hEneg l)
  have hres1 : setResolvent A C₀ x₀ = H := by
    ext ⟨u, b⟩
    simp only [setResolvent_eq_union, A, C₀, H, Finset.mem_union, Finset.mem_erase,
      Finset.mem_insert,
      Prod.mk.injEq]
    constructor
    · rintro (⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | huN⟩ | ⟨hne, ⟨rfl, rfl⟩ | huE⟩)
      · exact (hne rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl huN)
      · exact (hne rfl).elim
      · exact Or.inr (Or.inr huE)
    · rintro (⟨rfl, rfl⟩ | huN | huE)
      · exact Or.inl ⟨fun h => hx (Prod.mk.inj h).1.symm, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · have hbf := hNneg (u, b) huN
        exact Or.inl ⟨fun h => (by have hb := (Prod.mk.inj h).2; rw [hb] at hbf; cases hbf),
          Or.inr (Or.inr huN)⟩
      · exact Or.inr ⟨fun h => hx0E (h ▸ huE), Or.inr huE⟩
  have hres2 : setResolvent H C₁ x₁ = N ∪ E := by
    ext ⟨u, b⟩
    simp only [setResolvent_eq_union, H, C₁, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Prod.mk.injEq]
    constructor
    · rintro (⟨hne, ⟨rfl, rfl⟩ | huN | huE⟩ | ⟨hne, ⟨rfl, rfl⟩ | huE⟩)
      · exact (hne rfl).elim
      · exact Or.inl huN
      · exact Or.inr huE
      · exact (hne rfl).elim
      · exact Or.inr huE
    · rintro (huN | huE)
      · have hbf := hNneg (u, b) huN
        exact Or.inl ⟨fun h => (by have hb := (Prod.mk.inj h).2; rw [hb] at hbf; cases hbf),
          Or.inr (Or.inl huN)⟩
      · exact Or.inr ⟨fun h => hx1E (h ▸ huE), Or.inr huE⟩
  have hcard1 : (insert A M).card ≤ s := (Finset.card_insert_le _ _).trans (by omega)
  have hcard2 : (insert H (insert A M)).card ≤ s :=
    (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans
      (by omega))
  -- Step 1: download `A`, infer `H`, erase back to `insert H M`!
  have hsub1 : insert H M ⊆ insert H (insert A M) :=
    Finset.insert_subset_insert H (Finset.subset_insert A M)
  obtain ⟨ms1, hms1⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := s) hsub1 hcard2
  have hcard3 : (insert H M).card ≤ s := (Finset.card_insert_le _ _).trans (by omega)
  have hcard4 : (insert (N ∪ E) (insert H M)).card ≤ s :=
    (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans
      (by omega))
  have hsub2 : insert (N ∪ E) M ⊆ insert (N ∪ E) (insert H M) :=
    Finset.insert_subset_insert (N ∪ E) (Finset.subset_insert H M)
  obtain ⟨ms2, hms2⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := s) hsub2 hcard4
  refine ⟨.download A :: .infer A C₀ x₀ :: (ms1 ++ .infer H C₁ x₁ :: ms2), ?_⟩
  refine .stepL ⟨.download hA, hcard1⟩ ?_
  refine .stepL ⟨hres1 ▸ NConfigStep.infer x₀ (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem hC0) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    hC0_neg, hcard2⟩ ?_
  refine Cslib.LTS.MTr.comp _ hms1 ?_
  refine .stepL ⟨hres2 ▸ NConfigStep.infer x₁ (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem hC1) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    hC1_neg, hcard4⟩ hms2

/-- Row-0 vertex `(0, c)` of `R(2, l)` for `c + 1 < l`. -/
private def road2V0 {l : ℕ} (c : ℕ) (hc : c + 1 < l) : RoadVertex 2 l :=
  ⟨⟨0, by decide⟩, c, by dsimp; omega⟩

/-- Row-1 vertex `(1, c)` of `R(2, l)` for `c < l`. -/
private def road2V1 {l : ℕ} (c : ℕ) (hc : c < l) : RoadVertex 2 l :=
  ⟨⟨1, by decide⟩, c, by dsimp; omega⟩

private theorem road2V0_ne_road2V1 {l : ℕ} {c₁ c₂ : ℕ} (h1 : c₁ + 1 < l) (h2 : c₂ < l) :
    road2V0 c₁ h1 ≠ road2V1 c₂ h2 := fun h => by
  have := congrArg (fun v => v.row.val) h; simp [road2V0, road2V1] at this

private theorem road2_pred_v0 {l : ℕ} {c : ℕ} (hc : c + 2 < l) (u : RoadVertex 2 l) :
    (roadDigraph 2 l).Adj u (road2V0 (c + 1) (by omega)) ↔
      u = road2V0 c (by omega) ∨ u = road2V1 c (by omega) := by
  constructor
  · rintro ⟨hcol, hr | hr | ⟨hr1, _, _⟩⟩
    · left; ext
      · exact congrArg Fin.val hr.symm
      · simp only [road2V0] at hcol ⊢; omega
    · simp [road2V0] at hr
    · right; ext
      · simp only [road2V1]; omega
      · simp only [road2V0] at hcol; simp only [road2V1]; omega
  · rintro (rfl | rfl)
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, by dsimp [road2V1]; omega⟩)⟩

private theorem road2_pred_v1 {l : ℕ} {c : ℕ} (hc : c + 1 < l) (u : RoadVertex 2 l) :
    (roadDigraph 2 l).Adj u (road2V1 (c + 1) hc) ↔
      u = road2V0 c hc ∨ u = road2V1 c (by omega) := by
  constructor
  · rintro ⟨hcol, hr | hr | ⟨_, hr0, _⟩⟩
    · right; ext
      · exact congrArg Fin.val hr.symm
      · simp only [road2V1] at hcol ⊢; omega
    · left; ext
      · simp only [road2V1] at hr; simp only [road2V0]; omega
      · simp only [road2V1] at hcol; simp only [road2V0]; omega
    · simp [road2V1] at hr0
  · rintro (rfl | rfl)
    · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨rfl, Or.inl rfl⟩

/-- The four purely negative layer clauses `{¬v₀(c, a), ¬v₁(c, b)}` at column `c` of `R(2, l)`. -/
private def road2Layer {l : ℕ} (c : ℕ) (hc : c + 1 < l) :
    Finset (SetClause (RoadVertex 2 l × Bool)) :=
  let v0 := road2V0 c hc
  let v1 := road2V1 c (by omega)
  { {((v0, false), false), ((v1, false), false)},
    {((v0, false), false), ((v1, true), false)},
    {((v0, true), false), ((v1, false), false)},
    {((v0, true), false), ((v1, true), false)} }

private theorem card_road2Layer_le {l : ℕ} (c : ℕ) (hc : c + 1 < l) :
    (road2Layer c hc).card ≤ 4 := by
  unfold road2Layer
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)

private theorem mem_road2Layer {l : ℕ} (c : ℕ) (hc : c + 1 < l) (a b : Bool) :
    ({((road2V0 c hc, a), false), ((road2V1 c (by omega), b), false)} :
        SetClause (RoadVertex 2 l × Bool)) ∈ road2Layer c hc := by
  cases a <;> cases b <;> simp [road2Layer]

private theorem road2_phase1 {l : ℕ} (hl : 2 ≤ l) :
    let G := roadDigraph 2 l
    let z := roadSink (by omega : 1 ≤ 2) hl
    ∃ ms, (nConfigLTS (toSetCNF (pebOr G z)) 11).MTr ∅ ms (road2Layer (l - 2) (by omega)) := by
  intro G z
  set Φ := toSetCNF (pebOr G z)
  have hz_eq : z = road2V1 (l - 1) (by omega) := by
    ext <;> simp [z, roadSink_row, roadSink_col, road2V1]
  let C₀ : SetClause (RoadVertex 2 l × Bool) := {((z, false), false)}
  let C₁ : SetClause (RoadVertex 2 l × Bool) := {((z, true), false)}
  let M0 : Finset (SetClause (RoadVertex 2 l × Bool)) := {C₀, C₁}
  have hM0_reach : ∃ ms, (nConfigLTS Φ 11).MTr ∅ ms M0 := by
    refine ⟨[.download C₁, .download C₀], ?_⟩
    exact .stepL ⟨.download (mem_toSetCNF_pebOr_sink z true), by simp⟩
      (.stepL ⟨.download (mem_toSetCNF_pebOr_sink z false),
        (Finset.card_insert_le _ _).trans (by simp)⟩ .refl)
  have hpred_z : ∀ u, G.Adj u z ↔
      u = road2V0 (l - 2) (by omega) ∨ u = road2V1 (l - 2) (by omega) := by
    rw [hz_eq]
    have hl1 : l - 1 = (l - 2) + 1 := by omega
    have h := road2_pred_v1 (l := l) (c := l - 2) (by omega)
    simpa [road2V1, hl1] using h
  have hadd_pair : ∀ (M : Finset (SetClause (RoadVertex 2 l × Bool))) (a b : Bool),
      C₀ ∈ M → C₁ ∈ M → M.card ≤ 9 →
      ∃ ms, (nConfigLTS Φ 11).MTr M ms
        (insert ({((road2V0 (l - 2) (by omega), a), false),
          ((road2V1 (l - 2) (by omega), b), false)}) M) := by
    intro M a b h0 h1 hMc
    let N : SetClause (RoadVertex 2 l × Bool) :=
      {((road2V0 (l - 2) (by omega), a), false), ((road2V1 (l - 2) (by omega), b), false)}
    have hA_eq : insert ((z, false), true) (insert ((z, true), true) N) =
        {((road2V0 (l - 2) (by omega), a), false), ((road2V1 (l - 2) (by omega), b), false),
          ((z, false), true), ((z, true), true)} := by
      ext x; simp only [N, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hA : insert ((z, false), true) (insert ((z, true), true) N) ∈ Φ := by
      rw [hA_eq]
      exact mem_toSetCNF_pebOr_pair (road2V0_ne_road2V1 _ _) hpred_z a b
    have hres := nConfigLTS_resolve_two_pos (Φ := Φ) (s := 11) (M := M)
      (x₀ := (z, false)) (x₁ := (z, true)) (by simp) (N := N) (E := ∅)
      (fun l hl => by
        rcases Finset.mem_insert.1 hl with rfl | h2
        · rfl
        · rw [Finset.mem_singleton.1 h2])
      (fun _ h => absurd h (Finset.notMem_empty _))
      (Finset.notMem_empty _) (Finset.notMem_empty _) hA
      (by simpa [C₀] using h0) (by simpa [C₁] using h1) (by omega)
    simpa [N] using hres
  obtain ⟨ms0, h0⟩ := hM0_reach
  let P_ab : Bool → Bool → SetClause (RoadVertex 2 l × Bool) := fun a b =>
    {((road2V0 (l := l) (l - 2) (by omega), a), false),
      ((road2V1 (l := l) (l - 2) (by omega), b), false)}
  have hM0_card : M0.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨ms1, h1⟩ := hadd_pair M0 false false (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by omega)
  let M1 : Finset (SetClause (RoadVertex 2 l × Bool)) := insert (P_ab false false) M0
  have hM1_card : M1.card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨ms2, h2⟩ := hadd_pair M1 false true
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (by omega)
  let M2 : Finset (SetClause (RoadVertex 2 l × Bool)) := insert (P_ab false true) M1
  have hM2_card : M2.card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨ms3, h3⟩ := hadd_pair M2 true false
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) (by omega)
  let M3 : Finset (SetClause (RoadVertex 2 l × Bool)) := insert (P_ab true false) M2
  have hM3_card : M3.card ≤ 5 := (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨ms4, h4⟩ := hadd_pair M3 true true
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))) (by omega)
  let M4 : Finset (SetClause (RoadVertex 2 l × Bool)) := insert (P_ab true true) M3
  have hM4_card : M4.card ≤ 6 := (Finset.card_insert_le _ _).trans (by omega)
  have hsub : road2Layer (l - 2) (by omega) ⊆ M4 := by
    simp only [road2Layer, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _))),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      Finset.mem_insert_self _ _⟩
  obtain ⟨ms5, h5⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := 11) hsub (by omega)
  exact ⟨_, Cslib.LTS.MTr.comp _ h0 (Cslib.LTS.MTr.comp _ h1 (Cslib.LTS.MTr.comp _ h2
    (Cslib.LTS.MTr.comp _ h3 (Cslib.LTS.MTr.comp _ h4 h5))))⟩

private theorem road2_step_layer {l : ℕ} (hl : 2 ≤ l) (c : ℕ) (hc : c + 2 < l) :
    let G := roadDigraph 2 l
    let z := roadSink (by omega : 1 ≤ 2) hl
    ∃ ms, (nConfigLTS (toSetCNF (pebOr G z)) 11).MTr
      (road2Layer (c + 1) hc) ms (road2Layer c (by omega)) := by
  intro G z
  set Φ := toSetCNF (pebOr G z)
  let w0 : RoadVertex 2 l := road2V0 (l := l) (c + 1) hc
  let w1 : RoadVertex 2 l := road2V1 (l := l) (c + 1) (by omega)
  let v0 : RoadVertex 2 l := road2V0 (l := l) c (by omega)
  let v1 : RoadVertex 2 l := road2V1 (l := l) c (by omega)
  have hv0_ne_w1 : v0 ≠ w1 := road2V0_ne_road2V1 _ _
  have hv1_ne_w1 : v1 ≠ w1 := fun h => by
    have := congrArg RoadVertex.col h; simp [v1, w1, road2V1] at this
  have hw0_ne_w1 : w0 ≠ w1 := road2V0_ne_road2V1 _ _
  have hadd_one : ∀ (M : Finset (SetClause (RoadVertex 2 l × Bool))) (a b : Bool),
      road2Layer (c + 1) hc ⊆ M → M.card ≤ 7 →
      ∃ ms, (nConfigLTS Φ 11).MTr M ms
        (insert ({((v0, a), false), ((v1, b), false)}) M) := by
    intro M a b hlay hMc
    let N : SetClause (RoadVertex 2 l × Bool) := {((v0, a), false), ((v1, b), false)}
    have hNneg : IsNegSetClause N := fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | h2
      · rfl
      · rw [Finset.mem_singleton.1 h2]
    have hA0 : insert ((w0, false), true) (insert ((w0, true), true) N) ∈ Φ := by
      have heq : insert ((w0, false), true) (insert ((w0, true), true) N) =
          {((v0, a), false), ((v1, b), false), ((w0, false), true), ((w0, true), true)} := by
        ext x; simp only [N, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq]
      exact mem_toSetCNF_pebOr_pair (road2V0_ne_road2V1 _ _) (road2_pred_v0 hc) a b
    have hA1 : insert ((w1, false), true) (insert ((w1, true), true) N) ∈ Φ := by
      have heq : insert ((w1, false), true) (insert ((w1, true), true) N) =
          {((v0, a), false), ((v1, b), false), ((w1, false), true), ((w1, true), true)} := by
        ext x; simp only [N, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq]
      exact mem_toSetCNF_pebOr_pair (road2V0_ne_road2V1 _ _) (road2_pred_v1 (by omega)) a b
    let Qf : SetClause (RoadVertex 2 l × Bool) := N ∪ {((w1, false), false)}
    have hQf_eq : Qf = insert ((w1, false), false) N := by
      dsimp only [Qf]; rw [Finset.union_comm, Finset.singleton_union]
    obtain ⟨ms1, hms1⟩ := nConfigLTS_resolve_two_pos (Φ := Φ) (s := 11) (M := M)
      (x₀ := (w0, false)) (x₁ := (w0, true)) (by simp) (N := N) (E := {((w1, false), false)})
      hNneg (fun x hx => by rw [Finset.mem_singleton.1 hx])
      (by simp [hw0_ne_w1]) (by simp [hw0_ne_w1]) hA0
      (hlay (mem_road2Layer (c + 1) hc false false))
      (hlay (mem_road2Layer (c + 1) hc true false)) (by omega)
    let Qt : SetClause (RoadVertex 2 l × Bool) := N ∪ {((w1, true), false)}
    have hQt_eq : Qt = insert ((w1, true), false) N := by
      dsimp only [Qt]; rw [Finset.union_comm, Finset.singleton_union]
    have hM1_card : (insert Qf M).card ≤ 8 := (Finset.card_insert_le _ _).trans (by omega)
    obtain ⟨ms2, hms2⟩ := nConfigLTS_resolve_two_pos (Φ := Φ) (s := 11) (M := insert Qf M)
      (x₀ := (w0, false)) (x₁ := (w0, true)) (by simp) (N := N) (E := {((w1, true), false)})
      hNneg (fun x hx => by rw [Finset.mem_singleton.1 hx])
      (by simp [hw0_ne_w1]) (by simp [hw0_ne_w1]) hA0
      (Finset.mem_insert_of_mem (hlay (mem_road2Layer (c + 1) hc false true)))
      (Finset.mem_insert_of_mem (hlay (mem_road2Layer (c + 1) hc true true))) (by omega)
    have hM2_card : (insert Qt (insert Qf M)).card ≤ 9 :=
      (Finset.card_insert_le _ _).trans (by omega)
    have hw1f_N : ((w1, false), false) ∉ N := by
      simp [N, hv0_ne_w1.symm, hv1_ne_w1.symm]
    have hw1t_N : ((w1, true), false) ∉ N := by
      simp [N, hv0_ne_w1.symm, hv1_ne_w1.symm]
    obtain ⟨ms3, hms3⟩ := nConfigLTS_resolve_two_pos (Φ := Φ) (s := 11)
      (M := insert Qt (insert Qf M))
      (x₀ := (w1, false)) (x₁ := (w1, true)) (by simp) (N := N) (E := N)
      hNneg hNneg hw1f_N hw1t_N hA1
      (hQf_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (hQt_eq ▸ Finset.mem_insert_self _ _) (by omega)
    rw [Finset.union_idempotent] at hms3
    have hsub : insert N M ⊆ insert N (insert Qt (insert Qf M)) :=
      Finset.insert_subset_insert N
        ((Finset.subset_insert Qf M).trans (Finset.subset_insert Qt _))
    have hcard3 : (insert N (insert Qt (insert Qf M))).card ≤ 11 :=
      (Finset.card_insert_le _ _).trans (by omega)
    obtain ⟨ms4, hms4⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := 11) hsub hcard3
    exact ⟨_, Cslib.LTS.MTr.comp _ hms1 (Cslib.LTS.MTr.comp _ hms2
      (Cslib.LTS.MTr.comp _ hms3 hms4))⟩
  set L1 := road2Layer (l := l) (c + 1) hc
  let Q_ab : Bool → Bool → SetClause (RoadVertex 2 l × Bool) := fun a b =>
    {((v0, a), false), ((v1, b), false)}
  have hL1c : L1.card ≤ 4 := card_road2Layer_le (c + 1) hc
  obtain ⟨ms1, h1⟩ := hadd_one L1 false false le_rfl (by omega)
  let M1 : Finset (SetClause (RoadVertex 2 l × Bool)) := insert (Q_ab false false) L1
  have hM1c : M1.card ≤ 5 := (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨ms2, h2⟩ := hadd_one M1 false true (Finset.subset_insert _ _) (by omega)
  let M2 : Finset (SetClause (RoadVertex 2 l × Bool)) := insert (Q_ab false true) M1
  have hM2c : M2.card ≤ 6 := (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨ms3, h3⟩ := hadd_one M2 true false
    ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) (by omega)
  let M3 : Finset (SetClause (RoadVertex 2 l × Bool)) := insert (Q_ab true false) M2
  have hM3c : M3.card ≤ 7 := (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨ms4, h4⟩ := hadd_one M3 true true
    ((Finset.subset_insert _ _).trans ((Finset.subset_insert _ _).trans
      (Finset.subset_insert _ _))) (by omega)
  let M4 : Finset (SetClause (RoadVertex 2 l × Bool)) := insert (Q_ab true true) M3
  have hM4c : M4.card ≤ 8 := (Finset.card_insert_le _ _).trans (by omega)
  have hsub : road2Layer (l := l) c (by omega) ⊆ M4 := by
    simp only [road2Layer, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _))),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      Finset.mem_insert_self _ _⟩
  obtain ⟨ms5, h5⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := 11) hsub (by omega)
  exact ⟨_, Cslib.LTS.MTr.comp _ h1 (Cslib.LTS.MTr.comp _ h2
    (Cslib.LTS.MTr.comp _ h3 (Cslib.LTS.MTr.comp _ h4 h5)))⟩

/-- **Constant-space negative Resolution upper bound on `R(2, l)`**:
for every `l ≥ 2`, `N-CS(Peb_{R(2, l)}[∨]) ≤ 11`. -/
theorem nClauseSpace_pebOr_roadDigraph_two_le {l : ℕ} (hl : 2 ≤ l) :
    nClauseSpace (pebOr (roadDigraph 2 l) (roadSink (by omega) hl)) ≤ 11 := by
  apply nClauseSpace_le
  set G := roadDigraph 2 l
  set z := roadSink (by omega : 1 ≤ 2) hl
  set Φ := toSetCNF (pebOr G z)
  -- Sweep backwards from `l - 2` down to `0`!
  have hreach_layer : ∀ c : ℕ, (hc : c + 1 < l) →
      ∃ ms, (nConfigLTS Φ 11).MTr ∅ ms (road2Layer c hc) := by
    intro c hc
    induction hdiff : l - 2 - c generalizing c with
    | zero =>
      have heq : c = l - 2 := by omega
      subst heq; exact road2_phase1 hl
    | succ d ih =>
      obtain ⟨ms1, h1⟩ := ih (c + 1) (by omega) (by omega)
      obtain ⟨ms2, h2⟩ := road2_step_layer hl c (by omega)
      exact ⟨ms1 ++ ms2, Cslib.LTS.MTr.comp _ h1 h2⟩
  -- Phase 3: finish from `road2Layer 0` using the two source axioms `v0 0`, `v1 0`!
  obtain ⟨ms_base, hbase⟩ := hreach_layer 0 (by omega)
  let s0 : RoadVertex 2 l := road2V0 (l := l) 0 (by omega)
  let s1 : RoadVertex 2 l := road2V1 (l := l) 0 (by omega)
  have hs0_ne_s1 : s0 ≠ s1 := road2V0_ne_road2V1 _ _
  have hA_s0 : insert ((s0, false), true) (insert ((s0, true), true) ∅) ∈ Φ := by
    have h := mem_toSetCNF_pebOr_source (G := G) (z := z) (w := s0)
      (fun u hu => by have := hu.1; simp [s0, road2V0] at this)
    simpa using h
  have hA_s1 : insert ((s1, false), true) (insert ((s1, true), true) ∅) ∈ Φ := by
    have h := mem_toSetCNF_pebOr_source (G := G) (z := z) (w := s1)
      (fun u hu => by have := hu.1; simp [s1, road2V1] at this)
    simpa using h
  have hL0c : (road2Layer 0 (by omega : 0 + 1 < l)).card ≤ 4 := card_road2Layer_le 0 (by omega)
  obtain ⟨ms_f, hf⟩ := nConfigLTS_resolve_two_pos (Φ := Φ) (s := 11)
    (M := road2Layer 0 (by omega)) (x₀ := (s0, false)) (x₁ := (s0, true)) (by simp)
    (N := ∅) (E := {((s1, false), false)})
    (fun _ h => absurd h (Finset.notMem_empty _)) (fun x hx => by rw [Finset.mem_singleton.1 hx])
    (by simp [hs0_ne_s1]) (by simp [hs0_ne_s1]) hA_s0
    (mem_road2Layer 0 (by omega) false false)
    (mem_road2Layer 0 (by omega) true false) (by omega)
  simp only [Finset.empty_union] at hf
  have hM1c : (insert ({((s1, false), false)} : SetClause (RoadVertex 2 l × Bool))
      (road2Layer 0 (by omega))).card ≤ 5 := (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨ms_t, ht⟩ := nConfigLTS_resolve_two_pos (Φ := Φ) (s := 11)
    (M := insert {((s1, false), false)} (road2Layer 0 (by omega)))
    (x₀ := (s0, false)) (x₁ := (s0, true)) (by simp)
    (N := ∅) (E := {((s1, true), false)})
    (fun _ h => absurd h (Finset.notMem_empty _)) (fun x hx => by rw [Finset.mem_singleton.1 hx])
    (by simp [hs0_ne_s1]) (by simp [hs0_ne_s1]) hA_s0
    (Finset.mem_insert_of_mem (mem_road2Layer 0 (by omega) false true))
    (Finset.mem_insert_of_mem (mem_road2Layer 0 (by omega) true true)) (by omega)
  simp only [Finset.empty_union] at ht
  have hM2c : (insert ({((s1, true), false)} : SetClause (RoadVertex 2 l × Bool))
      (insert {((s1, false), false)} (road2Layer 0 (by omega)))).card ≤ 6 :=
    (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨ms_end, hend⟩ := nConfigLTS_resolve_two_pos (Φ := Φ) (s := 11)
    (M := insert {((s1, true), false)}
      (insert {((s1, false), false)} (road2Layer 0 (by omega))))
    (x₀ := (s1, false)) (x₁ := (s1, true)) (by simp)
    (N := ∅) (E := ∅)
    (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
    (Finset.notMem_empty _) (Finset.notMem_empty _) hA_s1
    (by simp)
    (by simp) (by omega)
  simp only [Finset.empty_union] at hend
  exact ⟨_, _, Cslib.LTS.MTr.comp _ hbase
    (Cslib.LTS.MTr.comp _ hf (Cslib.LTS.MTr.comp _ ht hend)), Finset.mem_insert_self _ _⟩

/-- **Theorem L1814 (`newversion-3.tex:1814-1822`)**:
the family `F_n = Peb_{R(2, n + 2)}[∨]` has at most `4 * n + 8` variables, tree-like clause space
`Θ(log n)` (explicitly bounded between `(1/2) * max (log ((n + 2) / 2)) 1` and
`20 * max (log ((n + 2) / 2)) 1 + 3`), and constant negative Resolution clause space `≤ 11`. -/
theorem exists_tree_vs_neg_log_separation :
    ∀ n : ℕ,
      let F := pebOr (roadDigraph 2 (n + 2)) (roadSink (by omega) (by omega))
      Fintype.card (RoadVertex 2 (n + 2) × Bool) ≤ 4 * n + 8 ∧
        ¬ F.Satisfiable ∧
        (1 / 2 : ℝ) * max (Real.log (((n + 2 : ℕ) : ℝ) / 2)) 1 ≤ (treeClauseSpace F : ℝ) ∧
        (treeClauseSpace F : ℝ) ≤ 20 * max (Real.log (((n + 2 : ℕ) : ℝ) / 2)) 1 + 3 ∧
        nClauseSpace F ≤ 11 := by
  intro n
  have hl : 2 ≤ n + 2 := by omega
  have hcard : Fintype.card (RoadVertex 2 (n + 2) × Bool) ≤ 4 * n + 8 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    have := card_roadVertex_le (s := 2) (l := n + 2) hl
    omega
  have hunsat : ¬ (pebOr (roadDigraph 2 (n + 2)) (roadSink (by omega) hl)).Satisfiable :=
    not_satisfiable_pebOr (wellFounded_roadDigraph 2 (n + 2)) _
  obtain ⟨hblue_lo, hblue_hi⟩ := bluePrice_roadDigraph_bounds (s := 2) (l := n + 2) le_rfl hl
  obtain ⟨ht_lo, ht_hi⟩ := treeClauseSpace_pebOr_bounds (wellFounded_roadDigraph 2 (n + 2))
    (roadSink (by omega) hl)
  have ht_loR : (bluePrice (roadDigraph 2 (n + 2)) (roadSink (by omega) hl) : ℝ) + 1 ≤
      (treeClauseSpace (pebOr (roadDigraph 2 (n + 2)) (roadSink (by omega) hl)) : ℝ) := by
    exact_mod_cast ht_lo
  have ht_hiR :
      (treeClauseSpace (pebOr (roadDigraph 2 (n + 2)) (roadSink (by omega) hl)) : ℝ) ≤
        max 3 ((bluePrice (roadDigraph 2 (n + 2)) (roadSink (by omega) hl) : ℝ) + 1) := by
    have : treeClauseSpace (pebOr (roadDigraph 2 (n + 2)) (roadSink (by omega) hl)) ≤
        bluePrice (roadDigraph 2 (n + 2)) (roadSink (by omega) hl) + 3 := by omega
    have hmax : (bluePrice (roadDigraph 2 (n + 2)) (roadSink (by omega) hl) : ℝ) + 1 ≤
        max 3 ((bluePrice (roadDigraph 2 (n + 2)) (roadSink (by omega) hl) : ℝ) + 1) :=
      le_max_right _ _
    rcases le_total 3 (bluePrice (roadDigraph 2 (n + 2)) (roadSink (by omega) hl) + 1) with
      h3 | h3
    · rw [max_eq_right h3] at ht_hi
      exact (Nat.cast_le.2 ht_hi).trans (by push_cast; exact hmax)
    · rw [max_eq_left h3] at ht_hi
      exact (Nat.cast_le.2 ht_hi).trans (by push_cast; exact le_max_left _ _)
  have hmax_nn : (1 : ℝ) ≤ max (Real.log (((n + 2 : ℕ) : ℝ) / 2)) 1 := le_max_right _ _
  refine ⟨hcard, hunsat, ?_, ?_, nClauseSpace_pebOr_roadDigraph_two_le hl⟩
  · push_cast at hblue_lo ⊢
    linarith
  · push_cast at hblue_hi hmax_nn ⊢
    have : max (3 : ℝ) ((bluePrice (roadDigraph 2 (n + 2)) (roadSink (by omega) hl) : ℝ) + 1) ≤
        20 * max (Real.log (((n : ℝ) + 2) / 2)) 1 + 3 :=
      max_le (by linarith) (by linarith)
    linarith

end RoadGraphNegativeUpper

section TreeSpacePebblingFormulas

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Prover wins the Prover–Delayer game on `pebFormula G z` with at most `1` point by querying
vertices in topological order (from sources to sink). -/
theorem pdWins_pebFormula_one {G : Digraph V} (hG : WellFounded G.Adj) (z : V) :
    PDWins (pebFormula G z) 1 (fun _ => none) := by
  classical
  -- Invariant: on any partial assignment `ρ` setting a downward-closed set `S` to `some true`
  -- and leaving `Sᶜ` unset, Prover wins in at most `1` point!
  have haux : ∀ (n : ℕ) (S : Finset V) (ρ : V → Option Bool),
      (Finset.univ \ S).card = n →
      (∀ v ∈ S, ∀ u, G.Adj u v → u ∈ S) →
      (∀ v, ρ v = if v ∈ S then some true else none) →
      PDWins (pebFormula G z) 1 ρ := by
    intro n
    induction n with
    | zero =>
      intro S ρ hcard _ hρ
      have hSuniv : S = Finset.univ := by
        ext v; constructor
        · intro _; exact Finset.mem_univ v
        · intro hv
          by_contra hvS
          have hmem : v ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨hv, hvS⟩
          have := Finset.card_pos.2 ⟨v, hmem⟩
          omega
      refine .win (c := [(z, false)]) List.mem_cons_self ?_
      intro l hl
      rw [List.mem_singleton.1 hl]
      simp [hρ z, hSuniv]
    | succ n ih =>
      intro S ρ hcard hdown hρ
      have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.1 (by omega)
      -- Pick a `G`-minimal vertex `v ∈ Finset.univ \ S` using `WellFounded.min`!
      let v : V := hG.min {x | x ∈ Finset.univ \ S} (let ⟨x, hx⟩ := hne; ⟨x, hx⟩)
      have hv_mem : v ∈ Finset.univ \ S := hG.min_mem {x | x ∈ Finset.univ \ S} _
      have hvS : v ∉ S := (Finset.mem_sdiff.1 hv_mem).2
      have hv_preds : ∀ u, G.Adj u v → u ∈ S := by
        intro u huv
        by_contra huS
        exact hG.not_lt_min (s := {x | x ∈ Finset.univ \ S})
          (Finset.mem_sdiff.2 ⟨Finset.mem_univ u, huS⟩) huv
      have hρv : ρ v = none := by simp [hρ v, hvS]
      have hax_v : pebClause G v ∈ pebFormula G z :=
        List.mem_cons_of_mem _ (List.mem_map.2 ⟨v, Finset.mem_toList.2 (Finset.mem_univ v), rfl⟩)
      have hwin_false : PDWins (pebFormula G z) 0 (Function.update ρ v (some false)) := by
        refine .win hax_v ?_
        intro l hl
        simp only [pebClause_eq_append, List.mem_append, List.mem_map, List.mem_singleton] at hl
        rcases hl with ⟨u, hu, rfl⟩ | rfl
        · have huv : G.Adj u v := (mem_predList G).1 hu
          have huS : u ∈ S := hv_preds u huv
          have hne_uv : u ≠ v := fun h => hvS (h ▸ huS)
          simp [Function.update_of_ne hne_uv, hρ u, huS]
        · simp [Function.update_self]
      have hdown' : ∀ x ∈ insert v S, ∀ u, G.Adj u x → u ∈ insert v S := by
        intro x hx u hux
        rcases Finset.mem_insert.1 hx with rfl | hxS
        · exact Finset.mem_insert_of_mem (hv_preds u hux)
        · exact Finset.mem_insert_of_mem (hdown x hxS u hux)
      have hcard' : (Finset.univ \ insert v S).card = n := by
        have heq : Finset.univ \ insert v S = (Finset.univ \ S).erase v := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        rw [heq, Finset.card_erase_of_mem hv_mem, hcard]; rfl
      have hρ' : ∀ x, Function.update ρ v (some true) x =
          if x ∈ insert v S then some true else none := by
        intro x
        by_cases hxv : x = v
        · subst hxv; simp [Function.update_self]
        · simp [hρ x, hxv]
      exact .query v hρv (hwin_false.mono (Nat.zero_le 1))
        (ih (insert v S) (Function.update ρ v (some true)) hcard' hdown' hρ')
        false hwin_false
  exact haux (Fintype.card V) ∅ (fun _ => none) (by simp)
    (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ => by simp)

/-- Literal negation preserves Prover–Delayer winnability with the same point budget. -/
theorem pdWins_negateCNF {W : Type*} [DecidableEq W] {φ : CNF W} {k : ℕ} {ρ : W → Option Bool}
    (h : PDWins φ k ρ) :
    PDWins (negateCNF φ) k (fun v => (ρ v).map (!·)) := by
  induction h with
  | @win k ρ c hc hf =>
    refine .win (List.mem_map.2 ⟨c, hc, rfl⟩) ?_
    intro l hl
    rcases List.mem_map.1 hl with ⟨⟨v, b⟩, hmem, rfl⟩
    have hfv := hf (v, b) hmem
    simp only [hfv, Option.map_some, Bool.not_not]
  | @query k ρ v hv _ _ b _ ih0 ih1 ihs =>
    have hup : ∀ a : Bool, (fun w => (Function.update ρ v (some a) w).map (!·)) =
        Function.update (fun w => (ρ w).map (!·)) v (some (!a)) := by
      intro a; funext w
      by_cases hwv : w = v
      · subst hwv; simp [Function.update_self]
      · simp [Function.update_of_ne hwv]
    rw [hup false] at ih0
    rw [hup true] at ih1
    rw [hup b] at ihs
    simp only [Bool.not_false, Bool.not_true] at ih0 ih1
    exact .query v (by simp [hv]) ih1 ih0 (!b) ihs

/-- **Tree-like clause space upper bound on `Peb_G`**: for every finite acyclic digraph `G` and
vertex `z`, `T-CS(Peb_G) ≤ 3`. -/
theorem treeClauseSpace_pebFormula_le_three {G : Digraph V} (hG : WellFounded G.Adj) (z : V) :
    treeClauseSpace (pebFormula G z) ≤ 3 :=
  treeClauseSpace_le_of_pdWins (pdWins_pebFormula_one hG z)

/-- **Tree-like clause space upper bound on `\widehat{Peb_G}`**: for every finite acyclic digraph
`G` and vertex `z`, `T-CS(\widehat{Peb_G}) ≤ 3`. -/
theorem treeClauseSpace_pebFormulaNeg_le_three {G : Digraph V} (hG : WellFounded G.Adj) (z : V) :
    treeClauseSpace (pebFormulaNeg G z) ≤ 3 := by
  have hpd := pdWins_negateCNF (pdWins_pebFormula_one hG z)
  have hfun : (fun _ : V => (none : Option Bool).map (!·)) = (fun _ : V => none) := rfl
  rw [hfun] at hpd
  exact treeClauseSpace_le_of_pdWins hpd

end TreeSpacePebblingFormulas

section TheoremTreeVsPosNeg

/-- **Theorem `thm:tree-pcs` (`newversion-3.tex:1829-1872`)**:
there is an explicit constant `c > 0` (`c = log 2 / ptcSizeConst`) such that the unsatisfiable
formula families `F_k = Peb_{ptcDigraph k}` and `H_k = \widehat{Peb_{ptcDigraph k}}` on
`N_k = Fintype.card (PtcVertex k) ≥ 16 * 2^k` variables satisfy:
1. `T-CS(F_k) ≤ 3` while `P-CS(F_k) ≥ c · N_k / log N_k`;
2. `T-CS(H_k) ≤ 3` while `N-CS(H_k) ≥ c · N_k / log N_k`. -/
theorem exists_tree_vs_pos_neg_separation :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      let G := ptcDigraph k
      let z := ptcSink k
      let F := pebFormula G z
      let H := pebFormulaNeg G z
      let N := Fintype.card (PtcVertex k)
      16 * 2 ^ k ≤ N ∧
        ¬ F.Satisfiable ∧
        ¬ H.Satisfiable ∧
        treeClauseSpace F ≤ 3 ∧
        c * ((N : ℝ) / Real.log (N : ℝ)) ≤ (pClauseSpace F : ℝ) ∧
        treeClauseSpace H ≤ 3 ∧
        c * ((N : ℝ) / Real.log (N : ℝ)) ≤ (nClauseSpace H : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : (0 : ℝ) < ptcSizeConst := Nat.cast_pos.2 ptcSizeConst_pos
  refine ⟨Real.log 2 / ptcSizeConst, div_pos hlog2_pos hC_pos, fun k => ?_⟩
  let G := ptcDigraph k
  let z := ptcSink k
  let F := pebFormula G z
  let H := pebFormulaNeg G z
  let N := Fintype.card (PtcVertex k)
  have hwf := wellFounded_ptcDigraph k
  have hdeg := inDegree_le_two_ptcDigraph k
  have hN_ge : 16 * 2 ^ k ≤ N := card_ptcVertex_ge k
  have hN_le : N ≤ ptcSizeConst * (k + 1) * 2 ^ k := card_ptcVertex_le k
  have hunsatF : ¬ F.Satisfiable := not_satisfiable_pebFormula hwf z
  have hunsatH : ¬ H.Satisfiable := by
    rintro ⟨σ, hσ⟩
    refine hunsatF ⟨fun v => !σ v, ?_⟩
    simp only [H, pebFormulaNeg_eq_negateCNF, negateCNF_eq_map, CNF.eval, List.all_map] at hσ
    simp only [F, CNF.eval, List.all_eq_true] at hσ ⊢
    intro c hc
    have h1 := hσ c hc
    simp only [Function.comp_apply, negateClause_eq_map, Clause.eval, List.any_map,
      List.any_eq_true,
      Literal.eval] at h1 ⊢
    rcases h1 with ⟨⟨v, b⟩, hmem, hval⟩
    refine ⟨(v, b), hmem, ?_⟩
    cases hsv : σ v <;> rw [hsv] at hval <;> cases b <;> simp_all
  have hlogN_ge : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (N : ℝ) := by
      have hnat : 2 ^ (k + 1) ≤ N := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      exact_mod_cast hnat
    have h1 := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at h1
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
    linarith
  have h2k_bound : (Real.log 2 / ptcSizeConst) * ((N : ℝ) / Real.log (N : ℝ)) ≤
      ((2 ^ k : ℕ) : ℝ) := by
    have hNR : (N : ℝ) ≤ (ptcSizeConst : ℝ) * ((k + 1 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hN_le
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hC_pos hlogN_pos)]
    have h1 : Real.log 2 * (N : ℝ) ≤
        Real.log 2 * ((ptcSizeConst : ℝ) * ((k + 1 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hNR (le_of_lt hlog2_pos)
    have h2 : ((2 ^ k : ℕ) : ℝ) * ((ptcSizeConst : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.log 2)) ≤
        ((2 ^ k : ℕ) : ℝ) * ((ptcSizeConst : ℝ) * Real.log (N : ℝ)) := by
      have hnn : 0 ≤ ((2 ^ k : ℕ) : ℝ) * (ptcSizeConst : ℝ) := by positivity
      nlinarith
    linarith
  have hblack : 2 ^ k ≤ blackPebblingPrice G z := blackPebblingPrice_ptcDigraph_ge k
  have hp_ge : 2 ^ k ≤ pClauseSpace F :=
    hblack.trans (blackPebblingPrice_le_pClauseSpace_pebFormula hwf hdeg z)
  have hn_ge : 2 ^ k ≤ nClauseSpace H :=
    hblack.trans (blackPebblingPrice_le_nClauseSpace_pebFormulaNeg hwf hdeg z)
  have hpR : ((2 ^ k : ℕ) : ℝ) ≤ (pClauseSpace F : ℝ) := by exact_mod_cast hp_ge
  have hnR : ((2 ^ k : ℕ) : ℝ) ≤ (nClauseSpace H : ℝ) := by exact_mod_cast hn_ge
  exact ⟨hN_ge, hunsatF, hunsatH, treeClauseSpace_pebFormula_le_three hwf z,
    h2k_bound.trans hpR, treeClauseSpace_pebFormulaNeg_le_three hwf z, h2k_bound.trans hnR⟩

/-- **Unconditional non-degenerate joint-hypothesis witness**:
verifies that on the concrete non-trivial acyclic in-degree-`≤ 2` digraph `G = R(2, 4)` (7
vertices, sink `(1, 3)`), all standing hypotheses of the paper's main theorems hold jointly:
`WellFounded G.Adj`, in-degree `≤ 2`, `¬ (pebOr G z).Satisfiable`, `¬ (pebXor G z).Satisfiable`,
`¬ (pebFormula G z).Satisfiable`, `Black(G, z) ≤ Blue(G, z) ≤ Rev(G, z)`, and the tree-like and
negative Resolution space bounds are simultaneously inhabited. -/
theorem main_theorems_nonvacuous :
    let G := roadDigraph 2 4
    let z := roadSink (by omega : 1 ≤ 2) (by omega : 2 ≤ 4)
    WellFounded G.Adj ∧
      (∀ v, (predList G v).length ≤ 2) ∧
      2 ≤ Fintype.card (RoadVertex 2 4) ∧
      ¬ (pebFormula G z).Satisfiable ∧
      ¬ (pebOr G z).Satisfiable ∧
      ¬ (pebXor G z).Satisfiable ∧
      blackPebblingPrice G z ≤ bluePrice G z ∧
      bluePrice G z ≤ persistentReversiblePebblingPrice G z ∧
      blackPebblingPrice G z ≤ nClauseSpace (pebOr G z) ∧
      nClauseSpace (pebOr G z) ≤ 2 * bluePrice G z + 2 ∧
      blackPebblingPrice G z ≤ nClauseSpace (pebXor G z) ∧
      nClauseSpace (pebXor G z) ≤ 2 * persistentReversiblePebblingPrice G z + 4 ∧
      treeClauseSpace (pebFormula G z) ≤ 3 ∧
      nClauseSpace (pebOr G z) ≤ 11 := by
  let G := roadDigraph 2 4
  let z := roadSink (by omega : 1 ≤ 2) (by omega : 2 ≤ 4)
  have hwf : WellFounded G.Adj := wellFounded_roadDigraph 2 4
  have hdeg : ∀ v, (predList G v).length ≤ 2 := by
    intro v
    classical
    rw [← List.toFinset_card_of_nodup (nodup_predList G v)]
    obtain ⟨p, hp_card, hp_cov⟩ := roadDigraph_inDegree_le_two (s := 2) (l := 4) v
    have hsub : (predList G v).toFinset ⊆ p := fun u hu =>
      hp_cov u ((mem_predList G).1 (List.mem_toFinset.1 hu))
    exact (Finset.card_le_card hsub).trans hp_card
  have hcard : 2 ≤ Fintype.card (RoadVertex 2 4) := by
    have hne : road2V0 (l := 4) 0 (by omega) ≠ road2V1 (l := 4) 0 (by omega) :=
      road2V0_ne_road2V1 _ _
    have hsub : ({road2V0 0 (by omega), road2V1 0 (by omega)} : Finset (RoadVertex 2 4)) ⊆
        Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne, Finset.card_univ] at hc
    exact hc
  exact ⟨hwf, hdeg, hcard, not_satisfiable_pebFormula hwf z, not_satisfiable_pebOr hwf z,
    not_satisfiable_pebXor hwf z, blackPebblingPrice_le_bluePrice hwf z,
    bluePrice_le_persistentReversiblePebblingPrice hwf z,
    blackPebblingPrice_le_nClauseSpace_pebOr hwf z,
    nClauseSpace_pebOr_le hwf z,
    blackPebblingPrice_le_nClauseSpace_pebXor hwf hdeg z,
    nClauseSpace_pebXor_le hwf z,
    treeClauseSpace_pebFormula_le_three hwf z,
    nClauseSpace_pebOr_roadDigraph_two_le (by omega)⟩

end TheoremTreeVsPosNeg

end Papers.arxiv_2608_06443
