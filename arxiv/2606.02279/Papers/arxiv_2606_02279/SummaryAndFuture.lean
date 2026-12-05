module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorik Jooken, Carol T. Zamfirescu,
   "Counting Hamiltonian paths between prescribed vertices in traceable graphs with a forbidden
   induced subgraph", arXiv:2606.02279, https://arxiv.org/abs/2606.02279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02279.Defs
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2606_02279.CyclesAndAlgo
import Papers.arxiv_2606_02279.Families
import Papers.arxiv_2606_02279.MainAlphaBound

/-!
# Main Dichotomy Theorem and Future Work (Theorem 1 and Section 6)

This module formalizes the complete $P_3 + s P_1$ forbidden-subgraph characterization, the main
Hamiltonian-path counting dichotomy theorem of Jooken and Zamfirescu (*Counting Hamiltonian paths
between prescribed vertices in traceable graphs with a forbidden induced subgraph*), and the three
Section 6 directions for future work (`Problem`, `Question`, and `Conjecture`).

## Main declarations

* `Papers.arxiv_2606_02279.not_isIndContained_p3PlusSP1_iff`: exact characterization of finite
  graphs `F` not embedding as an induced subgraph of `p3PlusSP1 s` for any `s : ℕ` as those
  containing a cycle, a vertex of degree at least `3`, an induced `2 P_2`, or an induced `P_4`.
* `Papers.arxiv_2606_02279.th_summary`: the sharp dichotomy between infinite `F`-free families
  with a unique Hamiltonian path between two prescribed vertices and the exponential lower bound
  `2 ^ (Fintype.card V / c s)` (`c s = 2^{Θ(s)}`) for induced subgraphs of `P_3 + s P_1`.
* `Papers.arxiv_2606_02279.admissibleHamPathCounts`,
  `Papers.arxiv_2606_02279.minHamPathCount`,
  `Papers.arxiv_2606_02279.le_minHamPathCount_of_p3PlusSP1`,
  `Papers.arxiv_2606_02279.minHamPathCount_eq_one_frequently_of_not_p3PlusSP1`,
  `Papers.arxiv_2606_02279.IsThetaMinHamPathCount`: formalization of Section 6 `Problem`
  for `m_F(n)` together with exponential lower bounds, constant upper witnesses, and the
  `minHamPathCount (p3PlusSP1 0) 3 = 1` benchmark.
* `Papers.arxiv_2606_02279.HasInfiniteUniqueHamPathFamily`,
  `Papers.arxiv_2606_02279.hasInfiniteUniqueHamPathFamily_unique_iff`: formalization of Section 6
  `Question` for forbidden graph families `ℱ` and proof of the complete dichotomy when `|ℱ| = 1`.
* `Papers.arxiv_2606_02279.ConjectureP4PlusSP1NotUniquelyHamiltonian`,
  `Papers.arxiv_2606_02279.conjectureP4PlusSP1NotUniquelyHamiltonian_iff_forall_type`,
  `Papers.arxiv_2606_02279.p4PlusZeroP1_not_isUniquelyHamiltonian`: formalization of the
  Section 6 `Conjecture` for Hamiltonian `(P_4 + s P_1)`-free graphs (`s ≥ 1`) as a `Prop`
  predicate, its lifting to arbitrary finite vertex types, and the unconditional `s = 0` case.

## Source correspondence

Corresponds to `main__3_.tex`, Introduction / Section 4
(`\label{th:summary}`, lines 103–106 and 749) and Section 6 (lines 786–819):
* `\label{th:summary}`: `not_isIndContained_p3PlusSP1_iff`, `th_summary`.
* Section 6 `Problem` (lines 790–806): `admissibleHamPathCounts`, `minHamPathCount`,
  `le_minHamPathCount_of_p3PlusSP1`, `le_minHamPathCount_self_p3PlusSP1`,
  `minHamPathCount_eq_one_frequently_of_not_p3PlusSP1`, `IsThetaMinHamPathCount`,
  `two_pow_div_le_of_isThetaMinHamPathCount`, `minHamPathCount_p3PlusSP1_zero_three`.
* Section 6 `Question` (lines 809–814): `HasInfiniteUniqueHamPathFamily`,
  `hasInfiniteUniqueHamPathFamily_unique_iff`.
* Section 6 `Conjecture` (lines 816–818): `ConjectureP4PlusSP1NotUniquelyHamiltonian`,
  `conjectureP4PlusSP1NotUniquelyHamiltonian_iff_forall_type`,
  `p4PlusZeroP1_not_isUniquelyHamiltonian`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02279

open SimpleGraph Finset

/-! ### 1. Characterization of Induced Subgraphs of $P_3 + s P_1$ and `th:summary` -/

section MainDichotomy

universe u w

private lemma exists_p4_or_not_inl_mem {W : Type*} {F : SimpleGraph W} {s : ℕ}
    (e : F ↪g p4PlusSP1 s) :
    (pathGraph 4 ⊴ F) ∨ ∃ i₀ : Fin 4, ∀ w : W, e w ≠ .inl i₀ := by
  classical
  by_cases h : ∀ i : Fin 4, ∃ w : W, e w = .inl i
  · choose f hf using h
    refine Or.inl ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
    · intro i j hij
      have h1 : (Sum.inl i : Fin 4 ⊕ Fin s) = .inl j :=
        (hf i).symm.trans ((congrArg e hij).trans (hf j))
      exact Sum.inl.inj h1
    · intro i j
      have hadj := e.map_rel_iff (a := f i) (b := f j)
      rw [hf i, hf j, p4PlusSP1_def, sum_adj_inl] at hadj
      exact hadj.symm
  · push Not at h
    exact Or.inr h

private def omitInlCore : Fin 4 → Fin 4 → Fin 3 ⊕ Fin 1
  | 0, 0 => .inr 0
  | 0, 1 => .inl 0
  | 0, 2 => .inl 1
  | 0, 3 => .inl 2
  | 1, 0 => .inr 0
  | 1, 1 => .inr 0
  | 1, 2 => .inl 0
  | 1, 3 => .inl 1
  | 2, 0 => .inl 0
  | 2, 1 => .inl 1
  | 2, 2 => .inr 0
  | 2, 3 => .inr 0
  | 3, 0 => .inl 0
  | 3, 1 => .inl 1
  | 3, 2 => .inl 2
  | 3, 3 => .inr 0

private lemma omitInlCore_inj :
    ∀ i₀ a b : Fin 4, a ≠ i₀ → b ≠ i₀ →
      omitInlCore i₀ a = omitInlCore i₀ b → a = b := by
  intro i₀ a b ha hb heq
  fin_cases i₀ <;> fin_cases a <;> fin_cases b <;> simp_all [omitInlCore]

private lemma omitInlCore_adj_iff :
    ∀ i₀ a b : Fin 4, a ≠ i₀ → b ≠ i₀ →
      ((pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))).Adj
          (omitInlCore i₀ a) (omitInlCore i₀ b) ↔
        (pathGraph 4).Adj a b) := by
  intro i₀ a b ha hb
  fin_cases i₀ <;> fin_cases a <;> fin_cases b <;>
    simp_all [omitInlCore, pathGraph_adj]

private def liftCoreToP3 (s : ℕ) : Fin 3 ⊕ Fin 1 → Fin 3 ⊕ Fin (s + 1)
  | .inl k => .inl k
  | .inr _ => .inr (Fin.last s)

private lemma liftCoreToP3_inj (s : ℕ) : Function.Injective (liftCoreToP3 s) := by
  rintro (a | i) (b | j) h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr (Fin.ext (by omega))

private lemma liftCoreToP3_adj_iff (s : ℕ) (x y : Fin 3 ⊕ Fin 1) :
    (p3PlusSP1 (s + 1)).Adj (liftCoreToP3 s x) (liftCoreToP3 s y) ↔
      (pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))).Adj x y := by
  rw [p3PlusSP1_def]
  cases x <;> cases y <;> simp [liftCoreToP3]

private def omitInlToP3 (i₀ : Fin 4) {s : ℕ} : Fin 4 ⊕ Fin s → Fin 3 ⊕ Fin (s + 1)
  | .inl a => liftCoreToP3 s (omitInlCore i₀ a)
  | .inr j => .inr j.castSucc

private lemma omitInlToP3_inj (i₀ : Fin 4) {s : ℕ} {x y : Fin 4 ⊕ Fin s}
    (hx : x ≠ .inl i₀) (hy : y ≠ .inl i₀) (hxy : omitInlToP3 i₀ x = omitInlToP3 i₀ y) :
    x = y := by
  rcases x with a | i <;> rcases y with b | j
  · have ha : a ≠ i₀ := fun h ↦ hx (congrArg Sum.inl h)
    have hb : b ≠ i₀ := fun h ↦ hy (congrArg Sum.inl h)
    dsimp only [omitInlToP3] at hxy
    exact congrArg Sum.inl (omitInlCore_inj i₀ a b ha hb (liftCoreToP3_inj s hxy))
  · dsimp only [omitInlToP3] at hxy
    cases hcore : omitInlCore i₀ a with
    | inl k =>
      rw [hcore] at hxy
      exact absurd hxy Sum.inl_ne_inr
    | inr _ =>
      rw [hcore] at hxy
      have hlast : Fin.last s = j.castSucc := Sum.inr.inj hxy
      exact absurd hlast (Fin.castSucc_lt_last j).ne'
  · dsimp only [omitInlToP3] at hxy
    cases hcore : omitInlCore i₀ b with
    | inl k =>
      rw [hcore] at hxy
      exact absurd hxy Sum.inr_ne_inl
    | inr _ =>
      rw [hcore] at hxy
      have hlast : i.castSucc = Fin.last s := Sum.inr.inj hxy
      exact absurd hlast (Fin.castSucc_lt_last i).ne
  · exact congrArg Sum.inr (Fin.castSucc_injective s (Sum.inr.inj hxy))

private lemma omitInlToP3_adj_iff (i₀ : Fin 4) {s : ℕ} {x y : Fin 4 ⊕ Fin s}
    (hx : x ≠ .inl i₀) (hy : y ≠ .inl i₀) :
    (p3PlusSP1 (s + 1)).Adj (omitInlToP3 i₀ x) (omitInlToP3 i₀ y) ↔
      (p4PlusSP1 s).Adj x y := by
  rcases x with a | i <;> rcases y with b | j
  · have ha : a ≠ i₀ := fun h ↦ hx (congrArg Sum.inl h)
    have hb : b ≠ i₀ := fun h ↦ hy (congrArg Sum.inl h)
    dsimp only [omitInlToP3]
    rw [liftCoreToP3_adj_iff, p4PlusSP1_def, sum_adj_inl]
    exact omitInlCore_adj_iff i₀ a b ha hb
  · rw [p3PlusSP1_def, p4PlusSP1_def]
    dsimp only [omitInlToP3]
    cases omitInlCore i₀ a <;> simp [liftCoreToP3]
  · rw [p3PlusSP1_def, p4PlusSP1_def]
    dsimp only [omitInlToP3]
    cases omitInlCore i₀ b <;> simp [liftCoreToP3]
  · rw [p3PlusSP1_def, p4PlusSP1_def]
    simp [omitInlToP3]

/-- A finite graph `F` fails to embed as an induced subgraph of `p3PlusSP1 s` for all `s : ℕ`
if and only if `F` contains a cycle, a vertex of degree at least `3`, an induced `2 P_2`, or an
induced `P_4`. -/
theorem not_isIndContained_p3PlusSP1_iff {W : Type*} [Finite W] (F : SimpleGraph W) :
    (∀ s : ℕ, ¬ (F ⊴ p3PlusSP1 s)) ↔
      (∃ (u : W) (c : F.Walk u u), c.IsCycle) ∨
        (∃ u : W, 3 ≤ (F.neighborSet u).ncard) ∨
        ((pathGraph 2 ⊕g pathGraph 2) ⊴ F) ∨
        (pathGraph 4 ⊴ F) := by
  constructor
  · intro hnot
    by_contra! hcond
    rcases hcond with ⟨hcyc, hdeg, h2P2, hp4⟩
    have hcan : ¬ (∀ s : ℕ, ¬ (F ⊴ p4PlusSP1 s)) := by
      rw [not_isIndContained_p4PlusSP1_iff F]
      rintro (⟨u, c, hc⟩ | ⟨u, hu⟩ | h2)
      · exact hcyc u c hc
      · exact absurd hu (not_le.mpr (hdeg u))
      · exact h2P2 h2
    push Not at hcan
    obtain ⟨s, ⟨e⟩⟩ := hcan
    rcases exists_p4_or_not_inl_mem e with hp4' | ⟨i₀, hno⟩
    · exact hp4 hp4'
    · let emb : F ↪g p3PlusSP1 (s + 1) :=
        { toFun := fun w ↦ omitInlToP3 i₀ (e w)
          inj' := fun u v heq ↦ e.injective (omitInlToP3_inj i₀ (hno u) (hno v) heq)
          map_rel_iff' := fun {u v} ↦ by
            change (p3PlusSP1 (s + 1)).Adj (omitInlToP3 i₀ (e u)) (omitInlToP3 i₀ (e v)) ↔
              F.Adj u v
            rw [omitInlToP3_adj_iff i₀ (hno u) (hno v), e.map_rel_iff] }
      exact hnot (s + 1) ⟨emb⟩
  · rintro (hcyc | hdeg | h2P2 | hp4) s ⟨e⟩
    · have h := (not_isIndContained_p4PlusSP1_iff F).mpr (Or.inl hcyc) s
      exact h (IsIndContained.trans ⟨e⟩ (p3PlusSP1_isIndContained_p4PlusSP1 s))
    · have h := (not_isIndContained_p4PlusSP1_iff F).mpr (Or.inr (Or.inl hdeg)) s
      exact h (IsIndContained.trans ⟨e⟩ (p3PlusSP1_isIndContained_p4PlusSP1 s))
    · have h := (not_isIndContained_p4PlusSP1_iff F).mpr (Or.inr (Or.inr h2P2)) s
      exact h (IsIndContained.trans ⟨e⟩ (p3PlusSP1_isIndContained_p4PlusSP1 s))
    · obtain ⟨e4⟩ := hp4
      let e' : pathGraph 4 ↪g p3PlusSP1 s := e4.trans e
      have hex : ∀ i : Fin 4, ∃ a : Fin 3, e' i = .inl a := fun i ↦ by
        have hnb : ∃ j : Fin 4, (pathGraph 4).Adj i j := by
          fin_cases i
          · exact ⟨1, by simp [pathGraph_adj]⟩
          · exact ⟨0, by simp [pathGraph_adj]⟩
          · exact ⟨3, by simp [pathGraph_adj]⟩
          · exact ⟨2, by simp [pathGraph_adj]⟩
        obtain ⟨j, hij⟩ := hnb
        cases hi : e' i with
        | inl a => exact ⟨a, rfl⟩
        | inr k =>
          have hadj : (p3PlusSP1 s).Adj (.inr k) (e' j) := by
            rw [← hi]
            exact e'.map_adj_iff.mpr hij
          have hnr : ∀ y : Fin 3 ⊕ Fin s, ¬ (p3PlusSP1 s).Adj (.inr k) y := fun y ↦ by
            rw [p3PlusSP1_def]; cases y <;> simp
          exact absurd hadj (hnr (e' j))
      classical
      choose g hg using hex
      have hg_inj : Function.Injective g := fun i j hij ↦
        e'.injective ((hg i).trans ((congrArg Sum.inl hij).trans (hg j).symm))
      have hle := Fintype.card_le_of_injective g hg_inj
      simp at hle

/-- **Main Dichotomy Theorem**: for any finite simple graph `F`,
1. If `F` is not an induced subgraph of `P_3 + s P_1` for any `s : ℕ`, then arbitrarily large
   `F`-free finite graphs exist with two distinct vertices connected by a unique Hamiltonian path.
2. Otherwise, there is `c : ℕ → ℕ` satisfying `1 ≤ c s` and `c s = 2^{Θ(s)}` such that whenever
   `F ⊴ P_3 + s P_1`, every `F`-free finite graph `G` with at least one Hamiltonian `a`-`b` path
   contains at least `2 ^ (Fintype.card V / c s)` distinct Hamiltonian `a`-`b` paths. -/
theorem th_summary {W : Type w} [Finite W] (F : SimpleGraph W) :
    ((∀ s : ℕ, ¬ (F ⊴ p3PlusSP1 s)) →
      ∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        N ≤ n ∧ G.IsInducedSubgraphFree F ∧
          ∃ a b : Fin n, a ≠ b ∧ G.hamPathCount a b = 1) ∧
    (∃ c : ℕ → ℕ,
      (∀ s : ℕ, 1 ≤ c s) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ s : ℕ, 1 ≤ s →
        (2 : ℝ) ^ (c₁ * s) ≤ (c s : ℝ) ∧ (c s : ℝ) ≤ (2 : ℝ) ^ (c₂ * s)) ∧
      ∀ s : ℕ, F ⊴ p3PlusSP1 s →
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (a b : V),
          G.IsInducedSubgraphFree F → 1 ≤ G.hamPathCount a b →
          2 ^ (Fintype.card V / c s) ≤ G.hamPathCount a b) := by
  constructor
  · intro hnot N
    rcases (not_isIndContained_p3PlusSP1_iff F).mp hnot with hcyc | hdeg | h2P2 | hp4
    · obtain ⟨n, G, hn, hfree, huniq⟩ := obs_infFam1 (Or.inl hcyc) N
      obtain ⟨a, b, hab, hcnt⟩ := exists_unique_hamPath_of_isUniquelyHamiltonian huniq
      exact ⟨n, G, hn, hfree, a, b, hab, hcnt⟩
    · obtain ⟨n, G, hn, hfree, huniq⟩ := obs_infFam1 (Or.inr hdeg) N
      obtain ⟨a, b, hab, hcnt⟩ := exists_unique_hamPath_of_isUniquelyHamiltonian huniq
      exact ⟨n, G, hn, hfree, a, b, hab, hcnt⟩
    · obtain ⟨n, G, hn, hfree2P2, huniq⟩ := obs_infFam2 N
      obtain ⟨a, b, hab, hcnt⟩ := exists_unique_hamPath_of_isUniquelyHamiltonian huniq
      exact ⟨n, G, hn, hfree2P2.mono_right h2P2, a, b, hab, hcnt⟩
    · obtain ⟨n, G, hn, hfreeP4, a₁, b₁, _, _, hne, _, _, hcnt, _⟩ := obs_infFam3 N
      exact ⟨n, G, hn, hfreeP4.mono_right hp4, a₁, b₁, hne, hcnt⟩
  · refine ⟨fun s ↦ SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10), fun s ↦ ?_,
      obs_Ramsey2ThetaS, fun s hF V _ G a b hG hp ↦ ?_⟩
    · have hlo := two_pow_le_ramsey_5s7 s
      have hpow : (8 : ℕ) ≤ 2 ^ (2 * s + 3) := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (2 * s + 3) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      exact le_trans (by decide : 1 ≤ 8) (le_trans hpow hlo)
    · exact cor_countingsP3PlussP1 (hG.mono_right hF) hp

end MainDichotomy

/-! ### 2. Minimum Hamiltonian Path Count `m_F(n)` (Section 6 Problem) -/

section FutureProblem

/-- The set of positive Hamiltonian path counts `G.hamPathCount a b` realized by `F`-free simple
graphs `G` on `Fin n` and vertices `a, b : Fin n`. -/
def admissibleHamPathCounts {W : Type*} (F : SimpleGraph W) (n : ℕ) : Set ℕ :=
  { k : ℕ | ∃ (G : SimpleGraph (Fin n)) (a b : Fin n),
    G.IsInducedSubgraphFree F ∧ 1 ≤ G.hamPathCount a b ∧ G.hamPathCount a b = k }

lemma admissibleHamPathCounts_def {W : Type*} (F : SimpleGraph W) (n : ℕ) :
    admissibleHamPathCounts F n =
      { k : ℕ | ∃ (G : SimpleGraph (Fin n)) (a b : Fin n),
        G.IsInducedSubgraphFree F ∧ 1 ≤ G.hamPathCount a b ∧ G.hamPathCount a b = k } := rfl

@[simp, grind =]
theorem mem_admissibleHamPathCounts_iff {W : Type*} (F : SimpleGraph W) (n k : ℕ) :
    k ∈ admissibleHamPathCounts F n ↔
      ∃ (G : SimpleGraph (Fin n)) (a b : Fin n),
        G.IsInducedSubgraphFree F ∧ 1 ≤ G.hamPathCount a b ∧ G.hamPathCount a b = k :=
  Iff.rfl

/-- Any `F`-free finite graph `G` on `Fintype.card V = n` vertices with a Hamiltonian `a`-`b` path
realizes `G.hamPathCount a b ∈ admissibleHamPathCounts F n`. -/
theorem hamPathCount_mem_admissibleHamPathCounts {W V : Type*} [Fintype V]
    {F : SimpleGraph W} {G : SimpleGraph V} {n : ℕ} (hn : Fintype.card V = n)
    (hfree : G.IsInducedSubgraphFree F) {a b : V} (hp : 1 ≤ G.hamPathCount a b) :
    G.hamPathCount a b ∈ admissibleHamPathCounts F n := by
  classical
  let e : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr hn)
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G' ≃g G := Iso.comap e.symm G
  have hfree' : G'.IsInducedSubgraphFree F := (iso.isInducedSubgraphFree_iff_left F).mpr hfree
  have hcnt : G'.hamPathCount (e a) (e b) = G.hamPathCount a b := by
    have ha : iso (e a) = a := e.symm_apply_apply a
    have hb : iso (e b) = b := e.symm_apply_apply b
    simpa [ha, hb] using iso.hamPathCount_eq (e a) (e b)
  exact ⟨G', e a, e b, hfree', hcnt.symm ▸ hp, hcnt⟩

/-- Minimum number `m_F(n)` of Hamiltonian paths between two vertices in an `n`-vertex `F`-free
graph admitting at least one such path (defined via `sInf`, returning `0` when
`admissibleHamPathCounts F n` is empty). -/
noncomputable def minHamPathCount {W : Type*} (F : SimpleGraph W) (n : ℕ) : ℕ :=
  sInf (admissibleHamPathCounts F n)

lemma minHamPathCount_def {W : Type*} (F : SimpleGraph W) (n : ℕ) :
    minHamPathCount F n = sInf (admissibleHamPathCounts F n) := rfl

/-- Any `F`-free finite graph `G` with `1 ≤ G.hamPathCount a b` bounds `minHamPathCount` from
above. -/
theorem minHamPathCount_le_of_isInducedSubgraphFree {W V : Type*} [Fintype V]
    {F : SimpleGraph W} {G : SimpleGraph V} (hfree : G.IsInducedSubgraphFree F)
    {a b : V} (hp : 1 ≤ G.hamPathCount a b) :
    minHamPathCount F (Fintype.card V) ≤ G.hamPathCount a b :=
  Nat.sInf_le (hamPathCount_mem_admissibleHamPathCounts rfl hfree hp)

/-- When `admissibleHamPathCounts F n` is nonempty, `minHamPathCount F n` is at least `1`. -/
theorem minHamPathCount_pos_of_nonempty {W : Type*} {F : SimpleGraph W} {n : ℕ}
    (hne : (admissibleHamPathCounts F n).Nonempty) :
    1 ≤ minHamPathCount F n := by
  obtain ⟨G, a, b, -, hp, heq⟩ := Nat.sInf_mem hne
  rw [minHamPathCount_def, ← heq]
  exact hp

private lemma list_nodup_isChain_top {V : Type*} :
    ∀ l : List V, l.Nodup → l.IsChain (⊤ : SimpleGraph V).Adj
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: ts, h => by
    rw [List.isChain_cons_cons]
    have hnd := List.nodup_cons.mp h
    refine ⟨?_, list_nodup_isChain_top (b :: ts) hnd.2⟩
    intro heq
    subst heq
    exact hnd.1 (List.mem_cons_self)

private lemma top_one_le_hamPathCount {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (⊤ : SimpleGraph (Fin n)).hamPathCount ⟨0, hn⟩ ⟨n - 1, by omega⟩ := by
  classical
  let l : List (Fin n) := List.finRange n
  have hnd : l.Nodup := List.nodup_finRange n
  have hlen : l.length = Fintype.card (Fin n) := by simp [l]
  have hchain : l.IsChain (⊤ : SimpleGraph (Fin n)).Adj := list_nodup_isChain_top l hnd
  have hhead : l.head? = some ⟨0, hn⟩ := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    simp [l, List.finRange_succ]
  have hlast : l.getLast? = some ⟨n - 1, by omega⟩ := by
    have hne : l ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [l] at this
      omega
    rw [List.getLast?_eq_some_getLast hne]
    refine congrArg some (Fin.ext ?_)
    have hget : l.getLast hne = l[l.length - 1]'(by
        have : l.length = n := by simp [l]
        omega) := List.getLast_eq_getElem hne
    rw [hget]
    simp [l]
  let p := walkOfHamList l hchain hhead hlast
  have hp : p.IsHamiltonian := walkOfHamList_isHamiltonian l hnd hlen hchain hhead hlast
  rw [hamPathCount_def, Finset.one_le_card]
  exact ⟨p.edges.toFinset, mem_hamPathEdgeSets_iff_isHamiltonian.mpr
    ⟨p, hp, fun _ ↦ List.mem_toFinset⟩⟩

/-- If `1 ≤ n` and `F` contains an induced non-edge `(⊥ : SimpleGraph (Fin 2))`, then `K_n` is
`F`-free and traceable, so `admissibleHamPathCounts F n` is nonempty. -/
theorem admissibleHamPathCounts_nonempty_of_nonEdge {W : Type*} {F : SimpleGraph W} {n : ℕ}
    (hn : 1 ≤ n) (hnon : (⊥ : SimpleGraph (Fin 2)) ⊴ F) :
    (admissibleHamPathCounts F n).Nonempty := by
  have hfree_top : (⊤ : SimpleGraph (Fin n)).IsInducedSubgraphFree F := by
    rw [isInducedSubgraphFree_iff, isEmpty_iff]
    intro e
    obtain ⟨e2⟩ := hnon
    let e' : (⊥ : SimpleGraph (Fin 2)) ↪g (⊤ : SimpleGraph (Fin n)) := e2.trans e
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj (e' 0) (e' 1) := e'.injective.ne (by decide)
    have hf : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := e'.map_rel_iff.mp hadj
    exact absurd hf (by simp)
  exact ⟨_, ⊤, ⟨0, hn⟩, ⟨n - 1, by omega⟩, hfree_top, top_one_le_hamPathCount hn, rfl⟩

/-- Every `P_3 + s P_1` contains an induced non-edge `(⊥ : SimpleGraph (Fin 2))`. -/
theorem nonEdge_isIndContained_p3PlusSP1 (s : ℕ) :
    (⊥ : SimpleGraph (Fin 2)) ⊴ p3PlusSP1 s := by
  refine ⟨{ toFun := fun i ↦ if i = 0 then .inl 0 else .inl 2, inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j
    change (p3PlusSP1 s).Adj (if i = 0 then .inl 0 else .inl 2)
      (if j = 0 then .inl 0 else .inl 2) ↔ (⊥ : SimpleGraph (Fin 2)).Adj i j
    rw [p3PlusSP1_def]
    fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]

/-- If `2 ≤ n` and `F ⊴ K_2`, no `F`-free graph on `n` vertices has a Hamiltonian path, so
`minHamPathCount F n = 0`. -/
theorem minHamPathCount_eq_zero_of_isIndContained_top_two {W : Type*} {F : SimpleGraph W} {n : ℕ}
    (hn : 2 ≤ n) (hF : F ⊴ (⊤ : SimpleGraph (Fin 2))) :
    minHamPathCount F n = 0 := by
  have hemp : admissibleHamPathCounts F n = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro k ⟨G, a, b, hfree, hp, -⟩
    have hK2 : G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin 2)) := hfree.mono_right hF
    have hno_edge : ∀ u v : Fin n, ¬ G.Adj u v := fun u v huv ↦ by
      rw [isInducedSubgraphFree_iff] at hK2
      let emb : (⊤ : SimpleGraph (Fin 2)) ↪g G :=
        { toFun := fun i ↦ if i = 0 then u else v
          inj' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [huv.ne]
          map_rel_iff' := fun {i j} ↦ by
            change G.Adj (if i = 0 then u else v) (if j = 0 then u else v) ↔
              (⊤ : SimpleGraph (Fin 2)).Adj i j
            fin_cases i <;> fin_cases j
            · simp
            · exact iff_of_true huv (by decide)
            · exact iff_of_true huv.symm (by decide)
            · simp }
      exact hK2.false emb
    rw [hamPathCount_def, Finset.one_le_card] at hp
    obtain ⟨S, hS⟩ := hp
    obtain ⟨p, hp_ham, -⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS
    cases p with
    | nil =>
      have hlen := hp_ham.length_eq
      rw [Walk.length_nil, Fintype.card_fin] at hlen
      omega
    | @cons _ w _ hadj _ => exact hno_edge a w hadj
  rw [minHamPathCount_def, hemp, Nat.sInf_empty]

/-- If `F ⊴ P_3 + s P_1` and `admissibleHamPathCounts F n` is nonempty, then
`2 ^ (n / R(5s + 7, 5s + 10)) ≤ minHamPathCount F n`. -/
theorem le_minHamPathCount_of_p3PlusSP1 {W : Type*} {F : SimpleGraph W} {s n : ℕ}
    (hF : F ⊴ p3PlusSP1 s) (hne : (admissibleHamPathCounts F n).Nonempty) :
    2 ^ (n / SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)) ≤ minHamPathCount F n := by
  obtain ⟨G, a, b, hfree, hp, heq⟩ := Nat.sInf_mem hne
  rw [minHamPathCount_def, ← heq]
  have hcnt := cor_countingsP3PlussP1 (hfree.mono_right hF) hp
  rwa [Fintype.card_fin] at hcnt

/-- Unconditional exponential lower bound on `minHamPathCount (p3PlusSP1 s) n` for all `n ≥ 1`. -/
theorem le_minHamPathCount_self_p3PlusSP1 (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n / SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)) ≤
      minHamPathCount (p3PlusSP1 s) n :=
  le_minHamPathCount_of_p3PlusSP1 IsIndContained.rfl
    (admissibleHamPathCounts_nonempty_of_nonEdge hn (nonEdge_isIndContained_p3PlusSP1 s))

/-- When `F` is not an induced subgraph of `P_3 + s P_1` for any `s : ℕ`, `minHamPathCount F n = 1`
holds for arbitrarily large `n`. -/
theorem minHamPathCount_eq_one_frequently_of_not_p3PlusSP1 {W : Type*} [Finite W]
    {F : SimpleGraph W} (hnot : ∀ s : ℕ, ¬ (F ⊴ p3PlusSP1 s)) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ minHamPathCount F n = 1 := by
  intro N
  obtain ⟨n, G, hN, hfree, a, b, -, hcnt⟩ := (th_summary.{0, _} F).1 hnot N
  have hmem : (1 : ℕ) ∈ admissibleHamPathCounts F n :=
    ⟨G, a, b, hfree, by omega, hcnt⟩
  have hle : minHamPathCount F n ≤ 1 := Nat.sInf_le hmem
  have hge : 1 ≤ minHamPathCount F n := minHamPathCount_pos_of_nonempty ⟨1, hmem⟩
  exact ⟨n, hN, by omega⟩

/-- Asymptotic relation `m_F(n) = Θ(g(n))` (`minHamPathCount F n = Θ(g n)`). -/
def IsThetaMinHamPathCount {W : Type*} (F : SimpleGraph W) (g : ℕ → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, ∃ N : ℕ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ n : ℕ, N ≤ n →
      c₁ * g n ≤ (minHamPathCount F n : ℝ) ∧ (minHamPathCount F n : ℝ) ≤ c₂ * g n

lemma isThetaMinHamPathCount_def {W : Type*} (F : SimpleGraph W) (g : ℕ → ℝ) :
    IsThetaMinHamPathCount F g =
      (∃ c₁ c₂ : ℝ, ∃ N : ℕ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ n : ℕ, N ≤ n →
          c₁ * g n ≤ (minHamPathCount F n : ℝ) ∧ (minHamPathCount F n : ℝ) ≤ c₂ * g n) := rfl

/-- Any function `g` satisfying `m_F(n) = Θ(g n)` for a graph `F ⊴ P_3 + s P_1` with a non-edge
must eventually grow at least as fast as `2 ^ (n / R(5s + 7, 5s + 10))`. -/
theorem two_pow_div_le_of_isThetaMinHamPathCount {W : Type*} {F : SimpleGraph W} {s : ℕ}
    {g : ℕ → ℝ} (hF : F ⊴ p3PlusSP1 s) (hnon : (⊥ : SimpleGraph (Fin 2)) ⊴ F)
    (htheta : IsThetaMinHamPathCount F g) :
    ∃ c₂ : ℝ, ∃ N : ℕ, 0 < c₂ ∧ ∀ n : ℕ, N ≤ n →
      (2 ^ (n / SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)) : ℝ) ≤ c₂ * g n := by
  obtain ⟨_, c₂, N, -, hc₂, hbound⟩ := htheta
  refine ⟨c₂, max 1 N, hc₂, fun n hn ↦ ?_⟩
  have hle_m : 2 ^ (n / SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)) ≤
      minHamPathCount F n :=
    le_minHamPathCount_of_p3PlusSP1 hF
      (admissibleHamPathCounts_nonempty_of_nonEdge (le_trans (le_max_left 1 N) hn) hnon)
  have hle_mR : (2 ^ (n / SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)) : ℝ) ≤
      (minHamPathCount F n : ℝ) := by exact_mod_cast hle_m
  exact hle_mR.trans (hbound n (le_trans (le_max_right 1 N) hn)).2

/-- Intended-domain benchmark for `minHamPathCount`: `m_{P_3}(3) = 1`, witnessed by `K_3`. -/
theorem minHamPathCount_p3PlusSP1_zero_three : minHamPathCount (p3PlusSP1 0) 3 = 1 := by
  have hge : 1 ≤ minHamPathCount (p3PlusSP1 0) 3 :=
    minHamPathCount_pos_of_nonempty
      (admissibleHamPathCounts_nonempty_of_nonEdge (by decide)
        (nonEdge_isIndContained_p3PlusSP1 0))
  have hfree_p3 : (⊤ : SimpleGraph (Fin 3)).IsInducedSubgraphFree (pathGraph 3) := by
    rw [isInducedSubgraphFree_iff, isEmpty_iff]
    intro e
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj (e 0) (e 2) := e.injective.ne (by decide)
    have h02 : (pathGraph 3).Adj 0 2 := e.map_rel_iff.mp hadj
    rw [pathGraph_adj] at h02
    omega
  have hfree : (⊤ : SimpleGraph (Fin 3)).IsInducedSubgraphFree (p3PlusSP1 0) :=
    (isInducedSubgraphFree_p3PlusSP1_zero_iff (⊤ : SimpleGraph (Fin 3))).mpr hfree_p3
  have h1 : 1 ≤ (⊤ : SimpleGraph (Fin 3)).hamPathCount (0 : Fin 3) 2 :=
    top_one_le_hamPathCount (by decide : 1 ≤ 3)
  have h2 : (⊤ : SimpleGraph (Fin 3)).hamPathCount (0 : Fin 3) 2 ≤
      (⊤ : SimpleGraph (Fin 3)).hamCycleCount :=
    hamPathCount_le_hamCycleCount (by decide) (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
  have huniq : (⊤ : SimpleGraph (Fin 3)).hamCycleCount = 1 := by
    rw [hamCycleCount_def, ← isUniquelyHamiltonian_def]
    exact isUniquelyHamiltonian_top_fin_three
  have hcnt : (⊤ : SimpleGraph (Fin 3)).hamPathCount (0 : Fin 3) 2 = 1 := by omega
  have hle : minHamPathCount (p3PlusSP1 0) 3 ≤ 1 := by
    rw [← hcnt]
    exact minHamPathCount_le_of_isInducedSubgraphFree hfree h1
  omega

end FutureProblem

/-! ### 3. Forbidden Families of Graphs (Section 6 Question) -/

section FutureQuestion

/-- Section 6 `Question` predicate: a family `F : ι → SimpleGraph (W i)` admits arbitrarily
large finite graphs `G` free of every `F i` as an induced subgraph and having two distinct vertices
joined by a unique Hamiltonian path. -/
def HasInfiniteUniqueHamPathFamily {ι : Type*} {W : ι → Type*}
    (F : ∀ i : ι, SimpleGraph (W i)) : Prop :=
  ∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    N ≤ n ∧ (∀ i : ι, G.IsInducedSubgraphFree (F i)) ∧
      ∃ a b : Fin n, a ≠ b ∧ G.hamPathCount a b = 1

lemma hasInfiniteUniqueHamPathFamily_def {ι : Type*} {W : ι → Type*}
    (F : ∀ i : ι, SimpleGraph (W i)) :
    HasInfiniteUniqueHamPathFamily F =
      (∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        N ≤ n ∧ (∀ i : ι, G.IsInducedSubgraphFree (F i)) ∧
          ∃ a b : Fin n, a ≠ b ∧ G.hamPathCount a b = 1) := rfl

/-- Complete dichotomy for `HasInfiniteUniqueHamPathFamily` when the forbidden family has
cardinality `1` (`[Unique ι]`): such an infinite family exists if and only if the unique forbidden
graph `F default` is not an induced subgraph of `P_3 + s P_1` for any `s : ℕ`. -/
theorem hasInfiniteUniqueHamPathFamily_unique_iff {ι : Type*} [Unique ι]
    {W : ι → Type*} [Finite (W default)] (F : ∀ i : ι, SimpleGraph (W i)) :
    HasInfiniteUniqueHamPathFamily F ↔ ∀ s : ℕ, ¬ (F default ⊴ p3PlusSP1 s) := by
  constructor
  · intro hfam s hF
    obtain ⟨c, hc1, -, hcbound⟩ := (th_summary.{0, _} (F default)).2
    obtain ⟨n, G, hn, hfree, a, b, -, hcnt⟩ := hfam (c s)
    have hpow := hcbound s hF G a b (hfree default) (by omega)
    have hcpos := hc1 s
    have h1le : 1 ≤ n / c s := Nat.div_pos hn hcpos
    have h2 : 2 ≤ 2 ^ (n / c s) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1le
    rw [Fintype.card_fin] at hpow
    omega
  · intro hnot N
    obtain ⟨n, G, hN, hfree, a, b, hab, hcnt⟩ := (th_summary.{0, _} (F default)).1 hnot N
    refine ⟨n, G, hN, fun i ↦ ?_, a, b, hab, hcnt⟩
    rw [Unique.eq_default i]
    exact hfree

end FutureQuestion

/-! ### 4. Conjecture on Hamiltonian `(P_4 + s P_1)`-Free Graphs (Section 6 Conjecture) -/

section FutureConjecture

universe v

/-- **Section 6 Conjecture** of Jooken and Zamfirescu (`arXiv:2606.02279`): for every integer
`s ≥ 1`, there exists a constant `n₀` depending on `s` such that no Hamiltonian
`(P_4 + s P_1)`-free graph on `n ≥ n₀` vertices is uniquely Hamiltonian. Stated strictly as a
`Prop` predicate (neither proved nor assumed as an axiom). -/
def ConjectureP4PlusSP1NotUniquelyHamiltonian : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    n₀ ≤ n → G.HasHamiltonianCycle → G.IsInducedSubgraphFree (p4PlusSP1 s) →
      ¬ G.IsUniquelyHamiltonian

lemma conjectureP4PlusSP1NotUniquelyHamiltonian_def :
    ConjectureP4PlusSP1NotUniquelyHamiltonian =
      (∀ s : ℕ, 1 ≤ s → ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        n₀ ≤ n → G.HasHamiltonianCycle → G.IsInducedSubgraphFree (p4PlusSP1 s) →
          ¬ G.IsUniquelyHamiltonian) := rfl

/-- Graph-isomorphism lifting of `ConjectureP4PlusSP1NotUniquelyHamiltonian` to arbitrary finite
vertex types `V : Type v`. -/
theorem conjectureP4PlusSP1NotUniquelyHamiltonian_iff_forall_type :
    ConjectureP4PlusSP1NotUniquelyHamiltonian ↔
      ∀ s : ℕ, 1 ≤ s → ∃ n₀ : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        n₀ ≤ Fintype.card V → G.HasHamiltonianCycle → G.IsInducedSubgraphFree (p4PlusSP1 s) →
          ¬ G.IsUniquelyHamiltonian := by
  classical
  constructor
  · intro hconj s hs
    obtain ⟨n₀, hn₀⟩ := hconj s hs
    refine ⟨n₀, fun {V} _ G hn hham hfree huniq ↦ ?_⟩
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let iso : G' ≃g G := Iso.comap e.symm G
    have hham' : G'.HasHamiltonianCycle := by
      rw [hasHamiltonianCycle_iff_one_le_hamCycleCount, iso.hamCycleCount_eq,
        ← hasHamiltonianCycle_iff_one_le_hamCycleCount]
      exact hham
    have hfree' : G'.IsInducedSubgraphFree (p4PlusSP1 s) :=
      (iso.isInducedSubgraphFree_iff_left (p4PlusSP1 s)).mpr hfree
    have huniq' : G'.IsUniquelyHamiltonian := iso.isUniquelyHamiltonian_iff.mpr huniq
    exact hn₀ (Fintype.card V) G' hn hham' hfree' huniq'
  · intro htype s hs
    obtain ⟨n₀, hn₀⟩ := htype s hs
    refine ⟨n₀, fun n G hn hham hfree huniq ↦ ?_⟩
    let G' : SimpleGraph (ULift.{v} (Fin n)) := G.comap Equiv.ulift
    let iso : G' ≃g G := Iso.comap Equiv.ulift G
    have hcard : n₀ ≤ Fintype.card (ULift.{v} (Fin n)) := by simp [hn]
    have hham' : G'.HasHamiltonianCycle := by
      rw [hasHamiltonianCycle_iff_one_le_hamCycleCount, iso.hamCycleCount_eq,
        ← hasHamiltonianCycle_iff_one_le_hamCycleCount]
      exact hham
    have hfree' : G'.IsInducedSubgraphFree (p4PlusSP1 s) :=
      (iso.isInducedSubgraphFree_iff_left (p4PlusSP1 s)).mpr hfree
    have huniq' : G'.IsUniquelyHamiltonian := iso.isUniquelyHamiltonian_iff.mpr huniq
    exact hn₀ G' hcard hham' hfree' huniq'

/-- Unconditional `s = 0` counterpart of `ConjectureP4PlusSP1NotUniquelyHamiltonian`: every
Hamiltonian `(P_4 + 0 P_1)`-free finite graph on at least `5` vertices is not uniquely
Hamiltonian. -/
theorem p4PlusZeroP1_not_isUniquelyHamiltonian {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 5 ≤ Fintype.card V) (hham : G.HasHamiltonianCycle)
    (hfree : G.IsInducedSubgraphFree (p4PlusSP1 0)) :
    ¬ G.IsUniquelyHamiltonian :=
  obs_p4Free_not_isUniquelyHamiltonian hn hham
    ((isInducedSubgraphFree_p4PlusSP1_zero_iff G).mp hfree)

end FutureConjecture

end Papers.arxiv_2606_02279
