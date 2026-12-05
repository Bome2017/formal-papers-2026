module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingcheng Zeng, Yumei Xue, Cheng Zeng,
   Dehui Wang, "Secure Domination in Odd-order Sierpinski Graphs", arXiv:2610.28222 (v1),
   https://arxiv.org/abs/2610.28222. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.TerminalClique

import Mathlib.Tactic.FinCases

/-!
# Sierpiński Graphs, Extreme Vertices, and Terminal Cliques

This module binds the paper's notation for the Sierpiński graph $S_k^n$ on `Fin n → Fin k`, its
extreme vertices $i^n$, terminal cliques $Q_u$, bridging endpoints, and outside neighbors directly
to the canonical `PaperLib` carriers
`((⊤ : SimpleGraph (Fin k)).sierpinskiGraph n)` (`SimpleGraph.sierpinskiGraph`),
`SimpleGraph.sierpinskiExtreme`, `SimpleGraph.sierpinskiExtremeSet`,
`SimpleGraph.sierpinskiTerminalClique`, `SimpleGraph.sierpinskiBridgeEndpoint`, and
`SimpleGraph.sierpinskiOutNeighbor`, together with `PaperLib` theorems on connectivity,
degrees, and terminal-clique incidence.

## Main declarations

- **Canonical Sierpiński graphs**: `sierpinskiGraph`, `sierpinskiGraph_def`,
  `sierpinskiGraph_adj_iff`, `sierpinskiGraph_one_iso`, `sierpinskiGraph_one_iso_apply`,
  `sierpinskiGraph_one_iso_symm_apply`, `sierpinskiGraph_snoc_adj_iff`, `sierpinskiGraph_connected`.
- **Extreme vertices**: `extremeVertex`, `extremeVertex_def`, `extremeVertex_apply`,
  `extremeVertex_injective`, `extremeVertex_inj_iff`, `init_extremeVertex`,
  `extremeVertex_succ_eq_snoc`, `IsExtremeVertex`, `isExtremeVertex_def`,
  `isExtremeVertex_iff`, `isExtremeVertex_extremeVertex`, `isExtremeVertex_one`,
  `isExtremeVertex_init_of_isExtremeVertex`, `isExtremeVertex_snoc_extremeVertex_iff`.
- **Terminal cliques and bridging endpoints**: `terminalClique`, `terminalClique_def`,
  `mem_terminalClique_iff`, `snoc_mem_terminalClique`, `terminalClique_card`,
  `terminalClique_disjoint`, `terminalClique_isClique`, `adj_of_snoc_adj_ne`,
  `init_adj_of_adj_ne_init`, `existsUnique_snoc_adj_of_adj`, `bridgeEndpoint`,
  `init_bridgeEndpoint`, `bridgeEndpoint_mem`, `bridgeEndpoint_adj_swap`,
  `eq_bridgeEndpoint_of_adj`, `eq_bridgeEndpoint_right_of_adj`, `bridgeEndpoint_inj_right`,
  `ne_init_of_adj_outside_same_terminalClique`.
- **Outside neighbors and vertex degrees**: `outNeighbor`, `outNeighbor_not_mem_terminalClique`,
  `adj_outNeighbor`, `eq_extremeVertex_init_of_adj_extremeVertex`, `eq_outNeighbor_of_adj`,
  `adj_not_mem_terminalClique_unique`, `not_isExtremeVertex_iff_exists_adj_not_mem_terminalClique`,
  `not_isExtremeVertex_outNeighbor`, `outNeighbor_outNeighbor`, `init_adj_init_outNeighbor`,
  `outNeighbor_eq_bridgeEndpoint`, `ne_outNeighbor_of_ne`,
  `exists_adj_outside_snoc_extremeVertex_iff`, `neighborFinset_extremeVertex`,
  `neighborFinset_of_not_isExtremeVertex`, `degree_of_isExtremeVertex`,
  `degree_of_not_isExtremeVertex`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2610_28222

/-! ### 1. Canonical Sierpiński Graphs -/

/-- The Sierpiński graph $S_k^n$ on `Fin n → Fin k`, defined as
`((⊤ : SimpleGraph (Fin k)).sierpinskiGraph n)`. -/
public abbrev sierpinskiGraph (k n : ℕ) : SimpleGraph (Fin n → Fin k) :=
  (⊤ : SimpleGraph (Fin k)).sierpinskiGraph n

theorem sierpinskiGraph_def (k n : ℕ) :
    (sierpinskiGraph k n).Adj = fun u v ↦
      ∃ h : Fin n, (∀ t < h, u t = v t) ∧ u h ≠ v h ∧ (∀ t > h, u t = v h ∧ v t = u h) := by
  ext u v
  exact SimpleGraph.sierpinskiGraph_top_adj

theorem sierpinskiGraph_adj_iff (k n : ℕ) (u v : Fin n → Fin k) :
    (sierpinskiGraph k n).Adj u v ↔
      ∃ h : Fin n, (∀ t < h, u t = v t) ∧ u h ≠ v h ∧ (∀ t > h, u t = v h ∧ v t = u h) :=
  SimpleGraph.sierpinskiGraph_top_adj

/-- The order-1 Sierpiński graph $S_k^1$ is isomorphic to the complete graph $K_k$. -/
public abbrev sierpinskiGraph_one_iso (k : ℕ) :
    sierpinskiGraph k 1 ≃g (⊤ : SimpleGraph (Fin k)) :=
  SimpleGraph.sierpinskiGraphOneIsoFinTop k

theorem sierpinskiGraph_one_iso_apply (k : ℕ) (u : Fin 1 → Fin k) :
    sierpinskiGraph_one_iso k u = u 0 :=
  SimpleGraph.sierpinskiGraphOneIsoFinTop_apply k u

theorem sierpinskiGraph_one_iso_symm_apply (k : ℕ) (i : Fin k) (t : Fin 1) :
    (sierpinskiGraph_one_iso k).symm i t = i :=
  SimpleGraph.sierpinskiGraphOneIsoFinTop_symm_apply k i t

/-- Characterization of adjacency in $S_k^{m+1}$ in `Fin.snoc` form. -/
theorem sierpinskiGraph_snoc_adj_iff (k m : ℕ) (u v : Fin m → Fin k) (a b : Fin k) :
    (sierpinskiGraph k (m + 1)).Adj (Fin.snoc u a) (Fin.snoc v b) ↔
      (u = v ∧ a ≠ b) ∨
        (∃ h : Fin m, (∀ t < h, u t = v t) ∧ u h ≠ v h ∧
          (∀ t > h, u t = v h ∧ v t = u h) ∧ a = v h ∧ b = u h) :=
  SimpleGraph.sierpinskiGraph_top_succ_adj_snoc_iff

/-- Every Sierpiński graph $S_k^n$ with $k \ge 1$ is connected. -/
theorem sierpinskiGraph_connected (k n : ℕ) [NeZero k] : (sierpinskiGraph k n).Connected :=
  SimpleGraph.connected_sierpinskiGraph_top (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)) n

/-! ### 2. Extreme Vertices -/

/-- The `i`-th extreme vertex $i^n = ii\cdots i$ of $S_k^n$. -/
public abbrev extremeVertex (k n : ℕ) (i : Fin k) : Fin n → Fin k :=
  SimpleGraph.sierpinskiExtreme k n i

theorem extremeVertex_def (k n : ℕ) (i : Fin k) :
    extremeVertex k n i = fun _ ↦ i :=
  SimpleGraph.sierpinskiExtreme_def k n i

theorem extremeVertex_apply (k n : ℕ) (i : Fin k) (t : Fin n) :
    extremeVertex k n i t = i :=
  SimpleGraph.sierpinskiExtreme_apply k n i t

theorem extremeVertex_injective (k n : ℕ) [NeZero n] : Function.Injective (extremeVertex k n) :=
  SimpleGraph.sierpinskiExtreme_injective (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))

theorem extremeVertex_inj_iff (k n : ℕ) [NeZero n] (i j : Fin k) :
    extremeVertex k n i = extremeVertex k n j ↔ i = j :=
  (extremeVertex_injective k n).eq_iff

theorem init_extremeVertex (k m : ℕ) (i : Fin k) :
    Fin.init (extremeVertex k (m + 1) i) = extremeVertex k m i :=
  SimpleGraph.init_sierpinskiExtreme k m i

theorem extremeVertex_succ_eq_snoc (k m : ℕ) (i : Fin k) :
    extremeVertex k (m + 1) i = Fin.snoc (extremeVertex k m i) i :=
  SimpleGraph.sierpinskiExtreme_succ_eq_snoc k m i

/-- Predicate asserting that `u` is an extreme vertex $i^n$ of $S_k^n$. -/
public abbrev IsExtremeVertex (k n : ℕ) (u : Fin n → Fin k) : Prop :=
  u ∈ SimpleGraph.sierpinskiExtremeSet k n

theorem isExtremeVertex_def (k n : ℕ) :
    IsExtremeVertex k n = fun u ↦ ∃ i, u = extremeVertex k n i := by
  ext u
  exact SimpleGraph.mem_sierpinskiExtremeSet.trans ⟨fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨i,
    h.symm⟩⟩

theorem isExtremeVertex_iff (k n : ℕ) (u : Fin n → Fin k) :
    IsExtremeVertex k n u ↔ ∃ i, u = extremeVertex k n i :=
  SimpleGraph.mem_sierpinskiExtremeSet.trans ⟨fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩

theorem isExtremeVertex_extremeVertex (k n : ℕ) (i : Fin k) :
    IsExtremeVertex k n (extremeVertex k n i) :=
  SimpleGraph.sierpinskiExtreme_mem_sierpinskiExtremeSet k n i

theorem isExtremeVertex_one (k : ℕ) (u : Fin 1 → Fin k) : IsExtremeVertex k 1 u :=
  SimpleGraph.mem_sierpinskiExtremeSet.mpr ⟨u 0, by ext t; fin_cases t; simp⟩

theorem isExtremeVertex_init_of_isExtremeVertex {k m : ℕ} {x : Fin (m + 1) → Fin k}
    (hx : IsExtremeVertex k (m + 1) x) : IsExtremeVertex k m (Fin.init x) :=
  SimpleGraph.sierpinskiExtreme_init_of_mem_sierpinskiExtremeSet hx

theorem isExtremeVertex_snoc_extremeVertex_iff {k m : ℕ} (hm : 1 ≤ m) (i a : Fin k) :
    IsExtremeVertex k (m + 1) (Fin.snoc (extremeVertex k m i) a) ↔ a = i :=
  SimpleGraph.snoc_sierpinskiExtreme_mem_sierpinskiExtremeSet_iff hm i a

/-! ### 3. Terminal Cliques and Bridging Endpoints -/

/-- The terminal clique $Q_u = \{ua : a \in [k]\}$ in $S_k^{m+1}$ indexed by $u \in V(S_k^m)$. -/
public abbrev terminalClique (k m : ℕ) (u : Fin m → Fin k) : Finset (Fin (m + 1) → Fin k) :=
  SimpleGraph.sierpinskiTerminalClique k m u

theorem terminalClique_def (k m : ℕ) (u : Fin m → Fin k) :
    terminalClique k m u = Finset.univ.image (Fin.snoc u) :=
  SimpleGraph.sierpinskiTerminalClique_def k m u

theorem mem_terminalClique_iff (k m : ℕ) (u : Fin m → Fin k) (x : Fin (m + 1) → Fin k) :
    x ∈ terminalClique k m u ↔ Fin.init x = u :=
  SimpleGraph.mem_sierpinskiTerminalClique

theorem snoc_mem_terminalClique (k m : ℕ) (u : Fin m → Fin k) (a : Fin k) :
    Fin.snoc u a ∈ terminalClique k m u :=
  SimpleGraph.snoc_mem_sierpinskiTerminalClique k m u a

theorem terminalClique_card (k m : ℕ) (u : Fin m → Fin k) :
    (terminalClique k m u).card = k :=
  SimpleGraph.card_sierpinskiTerminalClique k m u

theorem terminalClique_disjoint {k m : ℕ} {u v : Fin m → Fin k} (huv : u ≠ v) :
    Disjoint (terminalClique k m u) (terminalClique k m v) :=
  SimpleGraph.disjoint_sierpinskiTerminalClique huv

theorem terminalClique_isClique (k m : ℕ) (u : Fin m → Fin k) :
    (sierpinskiGraph k (m + 1)).IsClique (terminalClique k m u : Set (Fin (m + 1) → Fin k)) :=
  SimpleGraph.isClique_sierpinskiTerminalClique k m u

theorem adj_of_snoc_adj_ne {k m : ℕ} {u v : Fin m → Fin k} (huv : u ≠ v) {a b : Fin k}
    (hadj : (sierpinskiGraph k (m + 1)).Adj (Fin.snoc u a) (Fin.snoc v b)) :
    (sierpinskiGraph k m).Adj u v :=
  SimpleGraph.adj_of_snoc_adj_ne huv hadj

theorem init_adj_of_adj_ne_init {k m : ℕ} {x y : Fin (m + 1) → Fin k}
    (hxy : Fin.init x ≠ Fin.init y) (hadj : (sierpinskiGraph k (m + 1)).Adj x y) :
    (sierpinskiGraph k m).Adj (Fin.init x) (Fin.init y) :=
  SimpleGraph.init_adj_of_adj_ne_init hxy hadj

/-- Every edge `u ~ v` in $S_k^m$ lifts to a unique bridging edge between `Q_u` and `Q_v`. -/
theorem existsUnique_snoc_adj_of_adj {k m : ℕ} {u v : Fin m → Fin k}
    (huv : (sierpinskiGraph k m).Adj u v) :
    ∃! p : Fin k × Fin k, (sierpinskiGraph k (m + 1)).Adj (Fin.snoc u p.1) (Fin.snoc v p.2) :=
  SimpleGraph.existsUnique_snoc_adj_of_adj huv

/-- For adjacent vertices `u` and `v` in $S_k^m$, the unique endpoint in `terminalClique k m u`
of the bridging edge between `terminalClique k m u` and `terminalClique k m v`. -/
public noncomputable abbrev bridgeEndpoint {k m : ℕ} {u v : Fin m → Fin k}
    (huv : (sierpinskiGraph k m).Adj u v) : Fin (m + 1) → Fin k :=
  SimpleGraph.sierpinskiBridgeEndpoint huv

theorem init_bridgeEndpoint {k m : ℕ} {u v : Fin m → Fin k}
    (huv : (sierpinskiGraph k m).Adj u v) :
    Fin.init (bridgeEndpoint huv) = u :=
  SimpleGraph.init_sierpinskiBridgeEndpoint huv

theorem bridgeEndpoint_mem {k m : ℕ} {u v : Fin m → Fin k}
    (huv : (sierpinskiGraph k m).Adj u v) :
    bridgeEndpoint huv ∈ terminalClique k m u :=
  SimpleGraph.sierpinskiBridgeEndpoint_mem huv

theorem bridgeEndpoint_adj_swap {k m : ℕ} {u v : Fin m → Fin k}
    (huv : (sierpinskiGraph k m).Adj u v) :
    (sierpinskiGraph k (m + 1)).Adj (bridgeEndpoint huv) (bridgeEndpoint huv.symm) :=
  SimpleGraph.sierpinskiBridgeEndpoint_adj_swap huv

theorem eq_bridgeEndpoint_of_adj {k m : ℕ} {u v : Fin m → Fin k}
    (huv : (sierpinskiGraph k m).Adj u v) {x y : Fin (m + 1) → Fin k}
    (hx : x ∈ terminalClique k m u) (hy : y ∈ terminalClique k m v)
    (hxy : (sierpinskiGraph k (m + 1)).Adj x y) :
    x = bridgeEndpoint huv :=
  SimpleGraph.eq_sierpinskiBridgeEndpoint_of_adj huv hx hy hxy

theorem eq_bridgeEndpoint_right_of_adj {k m : ℕ} {u v : Fin m → Fin k}
    (huv : (sierpinskiGraph k m).Adj u v) {x y : Fin (m + 1) → Fin k}
    (hx : x ∈ terminalClique k m u) (hy : y ∈ terminalClique k m v)
    (hxy : (sierpinskiGraph k (m + 1)).Adj x y) :
    y = bridgeEndpoint huv.symm :=
  SimpleGraph.eq_sierpinskiBridgeEndpoint_right_of_adj huv hx hy hxy

theorem bridgeEndpoint_inj_right {k m : ℕ} {u v₁ v₂ : Fin m → Fin k}
    (h₁ : (sierpinskiGraph k m).Adj u v₁) (h₂ : (sierpinskiGraph k m).Adj u v₂)
    (heq : bridgeEndpoint h₁ = bridgeEndpoint h₂) : v₁ = v₂ :=
  SimpleGraph.sierpinskiBridgeEndpoint_inj_right h₁ h₂ heq

theorem ne_init_of_adj_outside_same_terminalClique {k m : ℕ} {u v : Fin m → Fin k}
    {x₁ x₂ y₁ y₂ : Fin (m + 1) → Fin k} (huv : u ≠ v)
    (hx₁ : x₁ ∈ terminalClique k m u) (hy₁ : y₁ ∈ terminalClique k m v)
    (hadj₁ : (sierpinskiGraph k (m + 1)).Adj x₁ y₁)
    (hx₂ : x₂ ∈ terminalClique k m u) (hy₂ : y₂ ∈ terminalClique k m v)
    (hadj₂ : (sierpinskiGraph k (m + 1)).Adj x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  SimpleGraph.ne_init_of_adj_outside_same_sierpinskiTerminalClique
    huv hx₁ hy₁ hadj₁ hx₂ hy₂ hadj₂

/-! ### 4. Outside Neighbors and Vertex Degrees -/

/-- For a nonextreme vertex `x` of $S_k^{m+1}$, its unique neighbor outside
`terminalClique k m (Fin.init x)`. -/
public abbrev outNeighbor {k m : ℕ} {x : Fin (m + 1) → Fin k}
    (hx : ¬ IsExtremeVertex k (m + 1) x) : Fin (m + 1) → Fin k :=
  SimpleGraph.sierpinskiOutNeighbor hx

theorem outNeighbor_not_mem_terminalClique {k m : ℕ} {x : Fin (m + 1) → Fin k}
    (hx : ¬ IsExtremeVertex k (m + 1) x) :
    outNeighbor hx ∉ terminalClique k m (Fin.init x) :=
  SimpleGraph.sierpinskiOutNeighbor_notMem_sierpinskiTerminalClique hx

theorem adj_outNeighbor {k m : ℕ} {x : Fin (m + 1) → Fin k}
    (hx : ¬ IsExtremeVertex k (m + 1) x) :
    (sierpinskiGraph k (m + 1)).Adj x (outNeighbor hx) :=
  SimpleGraph.adj_sierpinskiOutNeighbor hx

theorem eq_extremeVertex_init_of_adj_extremeVertex {k m : ℕ} {i : Fin k}
    {y : Fin (m + 1) → Fin k}
    (h : (sierpinskiGraph k (m + 1)).Adj (extremeVertex k (m + 1) i) y) :
    y ∈ terminalClique k m (extremeVertex k m i) :=
  SimpleGraph.eq_sierpinskiExtreme_init_of_adj_sierpinskiExtreme h

theorem eq_outNeighbor_of_adj {k m : ℕ} {x y : Fin (m + 1) → Fin k}
    (hx : ¬ IsExtremeVertex k (m + 1) x)
    (hy : y ∉ terminalClique k m (Fin.init x))
    (hxy : (sierpinskiGraph k (m + 1)).Adj x y) :
    y = outNeighbor hx :=
  SimpleGraph.eq_sierpinskiOutNeighbor_of_adj hx hy hxy

theorem adj_not_mem_terminalClique_unique {k m : ℕ} {x y₁ y₂ : Fin (m + 1) → Fin k}
    (hy₁ : y₁ ∉ terminalClique k m (Fin.init x)) (h₁ : (sierpinskiGraph k (m + 1)).Adj x y₁)
    (hy₂ : y₂ ∉ terminalClique k m (Fin.init x)) (h₂ : (sierpinskiGraph k (m + 1)).Adj x y₂) :
    y₁ = y₂ :=
  SimpleGraph.adj_notMem_sierpinskiTerminalClique_unique hy₁ h₁ hy₂ h₂

theorem not_isExtremeVertex_iff_exists_adj_not_mem_terminalClique {k m : ℕ}
    (x : Fin (m + 1) → Fin k) :
    ¬ IsExtremeVertex k (m + 1) x ↔
      ∃ y ∉ terminalClique k m (Fin.init x), (sierpinskiGraph k (m + 1)).Adj x y :=
  SimpleGraph.notMem_sierpinskiExtremeSet_iff_exists_adj_notMem_sierpinskiTerminalClique x

theorem not_isExtremeVertex_outNeighbor {k m : ℕ} {x : Fin (m + 1) → Fin k}
    (hx : ¬ IsExtremeVertex k (m + 1) x) :
    ¬ IsExtremeVertex k (m + 1) (outNeighbor hx) :=
  SimpleGraph.sierpinskiOutNeighbor_notMem_sierpinskiExtremeSet hx

theorem outNeighbor_outNeighbor {k m : ℕ} {x : Fin (m + 1) → Fin k}
    (hx : ¬ IsExtremeVertex k (m + 1) x) :
    outNeighbor (not_isExtremeVertex_outNeighbor hx) = x :=
  SimpleGraph.sierpinskiOutNeighbor_sierpinskiOutNeighbor hx

theorem init_adj_init_outNeighbor {k m : ℕ} {x : Fin (m + 1) → Fin k}
    (hx : ¬ IsExtremeVertex k (m + 1) x) :
    (sierpinskiGraph k m).Adj (Fin.init x) (Fin.init (outNeighbor hx)) :=
  SimpleGraph.init_adj_init_sierpinskiOutNeighbor hx

theorem outNeighbor_eq_bridgeEndpoint {k m : ℕ} {x : Fin (m + 1) → Fin k}
    (hx : ¬ IsExtremeVertex k (m + 1) x) :
    outNeighbor hx = bridgeEndpoint (init_adj_init_outNeighbor hx).symm :=
  SimpleGraph.sierpinskiOutNeighbor_eq_sierpinskiBridgeEndpoint hx

theorem ne_outNeighbor_of_ne {k m : ℕ} {x₁ x₂ : Fin (m + 1) → Fin k}
    (hx₁ : ¬ IsExtremeVertex k (m + 1) x₁) (hx₂ : ¬ IsExtremeVertex k (m + 1) x₂)
    (hne : x₁ ≠ x₂) : outNeighbor hx₁ ≠ outNeighbor hx₂ :=
  SimpleGraph.ne_sierpinskiOutNeighbor_of_ne hx₁ hx₂ hne

theorem exists_adj_outside_snoc_extremeVertex_iff {k m : ℕ} (hm : 1 ≤ m) (i a : Fin k) :
    (∃ y ∉ terminalClique k m (extremeVertex k m i),
      (sierpinskiGraph k (m + 1)).Adj (Fin.snoc (extremeVertex k m i) a) y) ↔ a ≠ i :=
  SimpleGraph.exists_adj_outside_snoc_sierpinskiExtreme_iff hm i a

theorem neighborFinset_extremeVertex (k m : ℕ) (i : Fin k) :
    (sierpinskiGraph k (m + 1)).neighborFinset (extremeVertex k (m + 1) i) =
      (terminalClique k m (extremeVertex k m i)).erase (extremeVertex k (m + 1) i) :=
  SimpleGraph.neighborFinset_sierpinskiExtreme k m i

theorem neighborFinset_of_not_isExtremeVertex {k m : ℕ} {x : Fin (m + 1) → Fin k}
    (hx : ¬ IsExtremeVertex k (m + 1) x) :
    (sierpinskiGraph k (m + 1)).neighborFinset x =
      insert (outNeighbor hx) ((terminalClique k m (Fin.init x)).erase x) :=
  SimpleGraph.neighborFinset_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet hx

/-- Every extreme vertex of $S_k^n$ (`n ≥ 1`) has degree `k - 1`. -/
theorem degree_of_isExtremeVertex {k n : ℕ} (hn : 1 ≤ n) {u : Fin n → Fin k}
    (hu : IsExtremeVertex k n u) : (sierpinskiGraph k n).degree u = k - 1 :=
  SimpleGraph.degree_sierpinskiGraph_top_of_mem_sierpinskiExtremeSet hn hu

/-- Every nonextreme vertex of $S_k^n$ (`n ≥ 1`) has degree `k`. -/
theorem degree_of_not_isExtremeVertex {k n : ℕ} (hn : 1 ≤ n) {u : Fin n → Fin k}
    (hu : ¬ IsExtremeVertex k n u) : (sierpinskiGraph k n).degree u = k :=
  SimpleGraph.degree_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet hn hu

end Papers.arxiv_2610_28222
