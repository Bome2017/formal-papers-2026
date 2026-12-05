module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Máximo
   Pérez-López, Simon R. Tarnow, "Tighter Bounds for Wheeler Determinization", arXiv:2607.01007,
   https://arxiv.org/abs/2607.01007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01007.Wheeler
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Ring

/-!
# Tight Family of Wheeler NFAs and WDFA Minimality

This module formalizes Section 5 ("Tight family", Figures 1 and 2, `main.tex:211–318`) of
Philip Bille, Inge Li Gørtz, Máximo Pérez-López, and Simon R. Tarnow,
*Tighter Bounds for Wheeler Determinization* (`arXiv:2607.01007`).

For any `k ≥ 1` (number of top-row `a`-labelled states) and `r ≥ 0` (number of bottom-row states,
giving alphabet size `σ = r + 2`), we construct the Wheeler NFA `tightWNFA k r hk` with
`n_A = k + σ` vertices and `m_A = k + σ` edges (recovering Figure 1 at `k = 4, r = 4`), compute
its exact language and Wheeler determinization `D` (`n_D = k + σ ≤ 2 n_A - 1 - σ`,
`m_D = k (σ - 1) + 2`, recovering Figure 2 at `k = 4, r = 4`), prove `m_D = Θ(n_A σ)` whenever
`σ ≤ n_A / 2 + 1`, and prove that `D` simultaneously minimizes both vertex count and edge count
among all deterministic Wheeler automata accepting `L(tightWNFA k r hk)`.

## Main definitions

* `Papers.arxiv_2607_01007.tightWNFA`: the parametric family of Wheeler NFAs `A_{k,r}`.

## Main results

* `Papers.arxiv_2607_01007.tightWNFA_isWheelerNFA`: `A_{k,r}` is a valid WNFA.
* `Papers.arxiv_2607_01007.tightWNFA_mem_language_iff`: exact characterization of `L(A_{k,r})`.
* `Papers.arxiv_2607_01007.tightWNFA_detNumVertices`: `n_D = k + r + 2 ≤ 2 n_A - 1 - σ`.
* `Papers.arxiv_2607_01007.tightWNFA_detNumEdges`: `m_D = k * (r + 1) + 2`.
* `Papers.arxiv_2607_01007.tightWNFA_detNumEdges_theta`: `n_A * σ ≤ 4 * m_D` and
  `m_D ≤ n_A * σ` for `2 ≤ σ ≤ n_A / 2 + 1`.
* `Papers.arxiv_2607_01007.tightWNFA_wdfa_minimal_vertices` and
  `Papers.arxiv_2607_01007.tightWNFA_wdfa_minimal_edges`: every WDFA accepting `L(A_{k,r})`
  has at least `n_D` vertices and at least `m_D` edges.
* `Papers.arxiv_2607_01007.figure1_tight_witness`: exact specialization to Figures 1 and 2
  (`k = 4, r = 4`, `n_A = m_A = n_D = 10`, `m_D = 22`).
-/

public section

namespace Papers.arxiv_2607_01007

/-! ### Parametric tight family `A_{k,r}` -/

/-- Character `a` (index `0`) in the tight-family alphabet `Fin (r + 2)`. -/
@[expose]
def tightCharA (r : ℕ) : Fin (r + 2) :=
  ⟨0, by omega⟩

/-- Bottom-row character `c_j` (index `j + 1`) in `Fin (r + 2)`. -/
@[expose]
def tightCharMid {r : ℕ} (j : Fin r) : Fin (r + 2) :=
  ⟨j.val + 1, by omega⟩

/-- Terminal character `f` (index `r + 1`) in `Fin (r + 2)`. -/
@[expose]
def tightCharF (r : ℕ) : Fin (r + 2) :=
  ⟨r + 1, by omega⟩

/-- Edge predicate for the parametric tight Wheeler NFA `A_{k,r}` on `Fin (k + r + 2)` vertices
and alphabet `Fin (r + 2)` (`k ≥ 1`, `σ = r + 2`). -/
@[expose]
def tightEdgePred (k r : ℕ) (e : Fin (k + r + 2) × Fin (k + r + 2) × Fin (r + 2)) : Prop :=
  (e.1.val = 0 ∧ e.2.1.val = 1 ∧ e.2.2.val = 0) ∨
  (e.1.val = 1 ∧ e.2.1.val = 1 ∧ e.2.2.val = 0) ∨
  (1 ≤ e.1.val ∧ e.1.val < k ∧ e.2.1.val = e.1.val + 1 ∧ e.2.2.val = 0) ∨
  (e.1.val = 1 ∧ k + 1 ≤ e.2.1.val ∧ e.2.1.val < k + r + 1 ∧
    e.2.2.val + k = e.2.1.val) ∨
  (e.1.val = k ∧ e.2.1.val = k + r + 1 ∧ e.2.2.val = r + 1)

instance decidableTightEdgePred (k r : ℕ) : DecidablePred (tightEdgePred k r) := fun e ↦ by
  unfold tightEdgePred
  infer_instance

/-- The parametric tight Wheeler NFA `A_{k,r}` (Section 5, `main.tex:217–263`):
- `v_0` (start, source), `v_1 .. v_k` (top `a`-row), `v_{k+1} .. v_{k+r}` (bottom row with unique
  incoming labels `1 .. r`), and `v_{k+r+1}` (final `f`-sink);
- edges: `(0, 1, a)`, loop `(1, 1, a)`, chain `(i, i+1, a)` for `1 ≤ i < k`,
  `(1, k + 1 + j, j + 1)` for `0 ≤ j < r`, and `(k, k + r + 1, f)`;
- all vertices are accepting (`F = V`). -/
def tightWNFA (k r : ℕ) (_hk : 0 < k) : Automaton (Fin (k + r + 2)) (Fin (r + 2)) where
  edges := Finset.univ.filter (tightEdgePred k r)
  start := ⟨0, by omega⟩
  accept := Finset.univ

theorem mem_tightWNFA_edges {k r : ℕ} (hk : 0 < k)
    (e : Fin (k + r + 2) × Fin (k + r + 2) × Fin (r + 2)) :
    e ∈ (tightWNFA k r hk).edges ↔ tightEdgePred k r e := by
  simp [tightWNFA]

theorem tightWNFA_numVertices {k r : ℕ} (hk : 0 < k) :
    (tightWNFA k r hk).numVertices = k + r + 2 := by
  rw [Automaton.numVertices_eq, Fintype.card_fin]

/-- Every vertex other than `0` has an incoming edge in `tightWNFA k r hk`, and `0` does not. -/
theorem tightWNFA_hasInEdge_iff {k r : ℕ} (hk : 0 < k) (v : Fin (k + r + 2)) :
    (tightWNFA k r hk).HasInEdge v ↔ 0 < v.val := by
  rw [Automaton.hasInEdge_iff]
  constructor
  · rintro ⟨u, a, he⟩
    rw [mem_tightWNFA_edges] at he
    dsimp only [tightEdgePred] at he
    rcases he with ⟨_, hv, _⟩ | ⟨_, hv, _⟩ | ⟨_, _, hv, _⟩ | ⟨_, hv, _, _⟩ | ⟨_, hv, _⟩ <;> omega
  · intro hv
    by_cases h1 : v.val = 1
    · refine ⟨⟨0, by omega⟩, tightCharA r, (mem_tightWNFA_edges hk _).2 ?_⟩
      exact Or.inl ⟨rfl, h1, rfl⟩
    by_cases h2 : v.val ≤ k
    · refine ⟨⟨v.val - 1, by omega⟩, tightCharA r, (mem_tightWNFA_edges hk _).2 ?_⟩
      exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, rfl⟩))
    by_cases h3 : v.val < k + r + 1
    · refine ⟨⟨1, by omega⟩, ⟨v.val - k, by omega⟩, (mem_tightWNFA_edges hk _).2 ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega, h3,
        by dsimp only; omega⟩)))
    · refine ⟨⟨k, by omega⟩, tightCharF r, (mem_tightWNFA_edges hk _).2 ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega, rfl⟩)))

/-- `tightWNFA k r hk` is a valid Wheeler NFA (strict W1, W2, sources first, start is source). -/
theorem tightWNFA_isWheelerNFA {k r : ℕ} (hk : 0 < k) :
    (tightWNFA k r hk).IsWheelerNFA := by
  rw [Automaton.isWheelerNFA_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- Strict W1
    intro u v a u' v' a' he₁ he₂ hlt
    rw [mem_tightWNFA_edges] at he₁ he₂
    dsimp only [tightEdgePred] at he₁ he₂
    change a.val < a'.val at hlt
    change v.val < v'.val
    rcases he₁ with ⟨_, hv₁, ha₁⟩ | ⟨_, hv₁, ha₁⟩ | ⟨_, _, hv₁, ha₁⟩ |
        ⟨_, hv₁lo, hv₁hi, ha₁⟩ | ⟨_, hv₁, ha₁⟩ <;>
      rcases he₂ with ⟨_, hv₂, ha₂⟩ | ⟨_, hv₂, ha₂⟩ | ⟨_, _, hv₂, ha₂⟩ |
        ⟨_, hv₂lo, hv₂hi, ha₂⟩ | ⟨_, hv₂, ha₂⟩ <;>
      omega
  · -- W2
    intro u v u' v' a he₁ he₂ hlt
    rw [mem_tightWNFA_edges] at he₁ he₂
    dsimp only [tightEdgePred] at he₁ he₂
    change u.val < u'.val at hlt
    change v.val ≤ v'.val
    rcases he₁ with ⟨hu₁, hv₁, ha₁⟩ | ⟨hu₁, hv₁, ha₁⟩ | ⟨hu₁lo, hu₁hi, hv₁, ha₁⟩ |
        ⟨hu₁, hv₁lo, hv₁hi, ha₁⟩ | ⟨hu₁, hv₁, ha₁⟩ <;>
      rcases he₂ with ⟨hu₂, hv₂, ha₂⟩ | ⟨hu₂, hv₂, ha₂⟩ | ⟨hu₂lo, hu₂hi, hv₂, ha₂⟩ |
        ⟨hu₂, hv₂lo, hv₂hi, ha₂⟩ | ⟨hu₂, hv₂, ha₂⟩ <;>
      omega
  · -- Sources first
    intro v v' hno hhas
    rw [tightWNFA_hasInEdge_iff hk] at hno hhas
    change v.val < v'.val
    omega
  · -- Start vertex `0` has no incoming edge
    rw [tightWNFA_hasInEdge_iff hk]
    simp [tightWNFA]

/-- `tightWNFA k r hk` has `m_A = k + r + 2 = n_A` edges. -/
theorem tightWNFA_numEdges {k r : ℕ} (hk : 0 < k) :
    (tightWNFA k r hk).numEdges = k + r + 2 := by
  -- Biject `Fin (k + r + 2)` onto `(tightWNFA k r hk).edges`:
  -- `0 ↦ (0, 1, 0)`, `1 ↦ (1, 1, 0)`, `i (2 ≤ i ≤ k) ↦ (i - 1, i, 0)`,
  -- `j (k + 1 ≤ j < k + r + 1) ↦ (1, j, j - k)`, `k + r + 1 ↦ (k, k + r + 1, r + 1)`.
  let f : Fin (k + r + 2) → Fin (k + r + 2) × Fin (k + r + 2) × Fin (r + 2) := fun x ↦
    if hx0 : x.val = 0 then (⟨0, by omega⟩, ⟨1, by omega⟩, tightCharA r)
    else if hx1 : x.val = 1 then (⟨1, by omega⟩, ⟨1, by omega⟩, tightCharA r)
    else if hxk : x.val ≤ k then (⟨x.val - 1, by omega⟩, x, tightCharA r)
    else if hxr : x.val < k + r + 1 then (⟨1, by omega⟩, x, ⟨x.val - k, by omega⟩)
    else (⟨k, by omega⟩, ⟨k + r + 1, by omega⟩, tightCharF r)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Fin.ext
    dsimp only [f] at hxy
    split_ifs at hxy <;> simp only [Prod.mk.injEq, Fin.ext_iff] at hxy <;> omega
  have hf_img : Finset.univ.image f = (tightWNFA k r hk).edges := by
    ext e
    rw [Finset.mem_image, mem_tightWNFA_edges]
    constructor
    · rintro ⟨x, _, rfl⟩
      dsimp only [f]
      split_ifs with h0 h1 h2 h3
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega, h3,
          by dsimp only; omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
    · intro he
      rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ |
          ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
      · refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
        ext <;> simp [f, tightCharA, h1, h2, h3]
      · refine ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext <;> simp [f, tightCharA, h1, h2, h3]
      · refine ⟨⟨e.2.1.val, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f]
        have hn0 : ¬ e.2.1.val = 0 := by omega
        have hn1 : ¬ e.2.1.val = 1 := by omega
        have hle : e.2.1.val ≤ k := by omega
        simp only [hn0, hn1, hle, ↓reduceDIte]
        ext <;> simp [tightCharA, h3, h4]
      · refine ⟨e.2.1, Finset.mem_univ _, ?_⟩
        dsimp only [f]
        have hn0 : ¬ e.2.1.val = 0 := by omega
        have hn1 : ¬ e.2.1.val = 1 := by omega
        have hnk : ¬ e.2.1.val ≤ k := by omega
        simp only [hn0, hn1, hnk, h3, ↓reduceDIte]
        ext
        · simp [h1]
        · simp
        · simp; omega
      · refine ⟨⟨k + r + 1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f]
        have hn0 : ¬ k + r + 1 = 0 := by omega
        have hn1 : ¬ k + r + 1 = 1 := by omega
        have hnk : ¬ k + r + 1 ≤ k := by omega
        have hnr : ¬ k + r + 1 < k + r + 1 := by omega
        simp only [hn0, hn1, hnk, hnr, ↓reduceDIte]
        ext <;> simp [tightCharF, h1, h2, h3]
  rw [Automaton.numEdges_eq, ← hf_img, Finset.card_image_of_injective _ hf_inj,
    Finset.card_univ, Fintype.card_fin]

/-! ### Exact reachable intervals and language of `tightWNFA` -/

/-- Canonical top-row interval `[1, t]` for `1 ≤ t ≤ k` in `tightWNFA k r hk`. -/
def tightTopInterval (k r t : ℕ) (ht1 : 1 ≤ t) (htk : t ≤ k) : Interval (k + r + 2) :=
  ⟨⟨1, by omega⟩, ⟨t, by omega⟩, by change 1 ≤ t; exact ht1⟩

theorem tightWNFA_stepSet_start {k r : ℕ} (hk : 0 < k) (c : Fin (r + 2)) :
    (tightWNFA k r hk).stepSet {⟨0, by omega⟩} c =
      if c = tightCharA r then (tightTopInterval k r 1 le_rfl hk).toSet else ∅ := by
  ext v
  split_ifs with hc
  · subst hc
    rw [Automaton.mem_stepSet_iff, Interval.mem_toSet, Interval.mem_iff]
    simp only [Set.mem_singleton_iff, exists_eq_left, mem_tightWNFA_edges, tightEdgePred,
      tightCharA, tightTopInterval, Fin.le_def]
    constructor
    · rintro (⟨_, hv, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _⟩) <;> omega
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨trivial, by omega, trivial⟩
  · rw [Automaton.mem_stepSet_iff]
    simp only [Set.mem_singleton_iff, exists_eq_left, mem_tightWNFA_edges, tightEdgePred,
      Set.mem_empty_iff_false, iff_false]
    rintro (⟨_, _, ha⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _⟩)
    · exact hc (Fin.ext ha)
    · omega
    · omega
    · omega
    · omega

theorem tightWNFA_stepSet_top {k r t : ℕ} (hk : 0 < k) (ht1 : 1 ≤ t) (htk : t ≤ k)
    (c : Fin (r + 2)) :
    (tightWNFA k r hk).stepSet (tightTopInterval k r t ht1 htk).toSet c =
      if c = tightCharA r then
        (tightTopInterval k r (min (t + 1) k) (by omega) (Nat.min_le_right _ _)).toSet
      else if c = tightCharF r then
        if t = k then {⟨k + r + 1, by omega⟩} else ∅
      else
        {⟨k + c.val, by omega⟩} := by
  ext v
  by_cases hca : c = tightCharA r
  · simp only [hca, ↓reduceIte]
    subst hca
    rw [Automaton.mem_stepSet_iff, Interval.mem_toSet, Interval.mem_iff]
    simp only [Interval.mem_toSet, Interval.mem_iff, tightTopInterval, mem_tightWNFA_edges,
      tightEdgePred, tightCharA, Fin.le_def]
    constructor
    · rintro ⟨u, ⟨hu1, hut⟩, h⟩
      rcases h with ⟨h0, _, _⟩ | ⟨_, hv, _⟩ | ⟨_, huk, hv, _⟩ | ⟨_, _, _, ha⟩ | ⟨_, _, ha⟩ <;>
        omega
    · rintro ⟨hv1, hvt⟩
      have hvt1 : v.val ≤ t + 1 := (le_min_iff.1 hvt).1
      have hvtk : v.val ≤ k := (le_min_iff.1 hvt).2
      by_cases h1 : v.val = 1
      · exact ⟨⟨1, by omega⟩, ⟨le_rfl, ht1⟩, Or.inr (Or.inl ⟨rfl, h1, trivial⟩)⟩
      · exact ⟨⟨v.val - 1, by omega⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩,
          Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, trivial⟩))⟩
  · simp only [hca, ↓reduceIte]
    by_cases hcf : c = tightCharF r
    · simp only [hcf, ↓reduceIte]
      subst hcf
      by_cases htkEq : t = k
      · subst htkEq
        simp only [↓reduceIte, Automaton.mem_stepSet_iff, Set.mem_singleton_iff, Fin.ext_iff,
          Interval.mem_toSet, Interval.mem_iff, tightTopInterval, mem_tightWNFA_edges,
          tightEdgePred, tightCharF, Fin.le_def]
        constructor
        · rintro ⟨u, ⟨hu1, huk⟩, h⟩
          rcases h with ⟨_, _, ha⟩ | ⟨_, _, ha⟩ | ⟨_, _, _, ha⟩ | ⟨_, _, _, ha⟩ | ⟨_, hv, _⟩ <;>
            omega
        · intro hv
          exact ⟨⟨t, by omega⟩, ⟨hk, le_rfl⟩, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hv, trivial⟩)))⟩
      · simp only [htkEq, ↓reduceIte, Automaton.mem_stepSet_iff, Interval.mem_toSet,
          Interval.mem_iff, tightTopInterval, mem_tightWNFA_edges, tightEdgePred, tightCharF,
          Fin.le_def, Set.mem_empty_iff_false, iff_false]
        rintro ⟨u, ⟨hu1, hut⟩, h⟩
        rcases h with ⟨_, _, ha⟩ | ⟨_, _, ha⟩ | ⟨_, _, _, ha⟩ | ⟨_, _, _, ha⟩ | ⟨hu, _, _⟩ <;>
          omega
    · simp only [hcf, ↓reduceIte, Automaton.mem_stepSet_iff, Set.mem_singleton_iff, Fin.ext_iff,
        Interval.mem_toSet, Interval.mem_iff, tightTopInterval, mem_tightWNFA_edges,
        tightEdgePred, Fin.le_def]
      have hca' : c.val ≠ 0 := fun h ↦ hca (Fin.ext h)
      have hcf' : c.val ≠ r + 1 := fun h ↦ hcf (Fin.ext h)
      constructor
      · rintro ⟨u, ⟨hu1, hut⟩, h⟩
        rcases h with ⟨_, _, ha⟩ | ⟨_, _, ha⟩ | ⟨_, _, _, ha⟩ | ⟨_, _, _, ha⟩ | ⟨_, _, ha⟩ <;>
          omega
      · intro hv
        exact ⟨⟨1, by omega⟩, ⟨le_rfl, ht1⟩,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)))⟩

theorem tightWNFA_stepSet_sink {k r : ℕ} (hk : 0 < k) {v : Fin (k + r + 2)}
    (hv : k + 1 ≤ v.val) (c : Fin (r + 2)) :
    (tightWNFA k r hk).stepSet {v} c = ∅ := by
  ext x
  simp only [Automaton.mem_stepSet_iff, Set.mem_singleton_iff, exists_eq_left,
    mem_tightWNFA_edges, tightEdgePred, Set.mem_empty_iff_false, iff_false]
  rintro (⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _⟩) <;> omega

theorem tightWNFA_reachSet_replicateA {k r : ℕ} (hk : 0 < k) :
    ∀ (t : ℕ) (ht : 1 ≤ t),
      (tightWNFA k r hk).reachSet (List.replicate t (tightCharA r)) =
        (tightTopInterval k r (min t k) (Nat.le_min.2 ⟨ht, hk⟩) (Nat.min_le_right _ _)).toSet
  | 0, ht => by omega
  | 1, _ => by
    have h1 : List.replicate 1 (tightCharA r) = [] ++ [tightCharA r] := rfl
    rw [h1, Automaton.reachSet_snoc, Automaton.reachSet_nil]
    change (tightWNFA k r hk).stepSet {⟨0, by omega⟩} (tightCharA r) = _
    rw [tightWNFA_stepSet_start hk]
    have hmin : min 1 k = 1 := Nat.min_eq_left hk
    simp [hmin]
  | t + 2, _ => by
    have hrep : List.replicate (t + 2) (tightCharA r) =
        List.replicate (t + 1) (tightCharA r) ++ [tightCharA r] := by
      simp [List.replicate_succ']
    rw [hrep, Automaton.reachSet_snoc, tightWNFA_reachSet_replicateA hk (t + 1) (by omega),
      tightWNFA_stepSet_top hk]
    have hmin : min (min (t + 1) k + 1) k = min (t + 2) k := by omega
    simp [hmin]

theorem tightWNFA_reachSet_mid {k r t : ℕ} (hk : 0 < k) (ht : 1 ≤ t) (j : Fin r) :
    (tightWNFA k r hk).reachSet (List.replicate t (tightCharA r) ++ [tightCharMid j]) =
      {⟨k + 1 + j.val, by omega⟩} := by
  rw [Automaton.reachSet_snoc, tightWNFA_reachSet_replicateA hk t ht, tightWNFA_stepSet_top hk]
  have h1 : tightCharMid j ≠ tightCharA r := by
    intro h; have := congrArg Fin.val h; simp [tightCharMid, tightCharA] at this
  have h2 : tightCharMid j ≠ tightCharF r := by
    intro h; have := congrArg Fin.val h; simp [tightCharMid, tightCharF] at this; omega
  simp only [h1, h2, ↓reduceIte]
  congr 1; apply Fin.ext; dsimp only [tightCharMid]; omega

theorem tightWNFA_reachSet_final {k r t : ℕ} (hk : 0 < k) (ht : 1 ≤ t) :
    (tightWNFA k r hk).reachSet (List.replicate t (tightCharA r) ++ [tightCharF r]) =
      if k ≤ t then {⟨k + r + 1, by omega⟩} else ∅ := by
  rw [Automaton.reachSet_snoc, tightWNFA_reachSet_replicateA hk t ht, tightWNFA_stepSet_top hk]
  have h1 : tightCharF r ≠ tightCharA r := by
    intro h; have := congrArg Fin.val h; simp [tightCharF, tightCharA] at this
  have hmin : min t k = k ↔ k ≤ t := by omega
  simp [h1, hmin]

private theorem tightWNFA_reachSet_cases {k r : ℕ} (hk : 0 < k) (w : List (Fin (r + 2))) :
    (w = [] ∧ (tightWNFA k r hk).reachSet w = {⟨0, by omega⟩}) ∨
    (∃ (t : ℕ) (ht : 1 ≤ t), w = List.replicate t (tightCharA r) ∧
      (tightWNFA k r hk).reachSet w =
        (tightTopInterval k r (min t k) (Nat.le_min.2 ⟨ht, hk⟩) (Nat.min_le_right _ _)).toSet) ∨
    (∃ t ≥ 1, ∃ j : Fin r, w = List.replicate t (tightCharA r) ++ [tightCharMid j] ∧
      (tightWNFA k r hk).reachSet w = {⟨k + 1 + j.val, by omega⟩}) ∨
    (∃ t ≥ k, w = List.replicate t (tightCharA r) ++ [tightCharF r] ∧
      (tightWNFA k r hk).reachSet w = {⟨k + r + 1, by omega⟩}) ∨
    (tightWNFA k r hk).reachSet w = ∅ := by
  induction w using List.reverseRecOn with
  | nil =>
    exact Or.inl ⟨rfl, by rw [Automaton.reachSet_nil]; rfl⟩
  | append_singleton w c ih =>
    rw [Automaton.reachSet_snoc]
    rcases ih with ⟨rfl, h⟩ | ⟨t, ht, rfl, h⟩ | ⟨t, ht, j, rfl, h⟩ |
        ⟨t, ht, rfl, h⟩ | h
    · rw [h, tightWNFA_stepSet_start hk]
      by_cases hc : c = tightCharA r
      · subst hc
        refine Or.inr (Or.inl ⟨1, le_rfl, rfl, ?_⟩)
        have hmin : min 1 k = 1 := Nat.min_eq_left hk
        simp [hmin]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [hc]))))
    · rw [h, tightWNFA_stepSet_top hk]
      by_cases hca : c = tightCharA r
      · subst hca
        refine Or.inr (Or.inl ⟨t + 1, by omega, by simp [List.replicate_succ'], ?_⟩)
        have hmin : min (min t k + 1) k = min (t + 1) k := by omega
        simp [hmin]
      · by_cases hcf : c = tightCharF r
        · subst hcf
          by_cases htk : k ≤ t
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨t, htk, rfl, ?_⟩)))
            have hmin : min t k = k := Nat.min_eq_right htk
            simp [hca, hmin]
          · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
            have hne : min t k ≠ k := by omega
            simp [hca, hne]
        · have hca' : c.val ≠ 0 := fun h0 ↦ hca (Fin.ext h0)
          have hcf' : c.val ≠ r + 1 := fun h0 ↦ hcf (Fin.ext h0)
          let j : Fin r := ⟨c.val - 1, by omega⟩
          have hcj : c = tightCharMid j := by
            apply Fin.ext; dsimp only [tightCharMid, j]; omega
          refine Or.inr (Or.inr (Or.inl ⟨t, ht, j, by rw [hcj], ?_⟩))
          simp only [hca, hcf, ↓reduceIte]
          congr 1; apply Fin.ext; dsimp only [j]; omega
    · rw [h, tightWNFA_stepSet_sink hk (by dsimp only; omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rw [h, tightWNFA_stepSet_sink hk (by dsimp only; omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rw [h, Automaton.stepSet_empty]
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Exact characterization of the language `L(tightWNFA k r hk)`:
`{ε} ∪ {a^t | t ≥ 1} ∪ {a^t c_j | t ≥ 1, j < r} ∪ {a^t f | t ≥ k}`. -/
theorem tightWNFA_mem_language_iff {k r : ℕ} (hk : 0 < k) (w : List (Fin (r + 2))) :
    w ∈ (tightWNFA k r hk).language ↔
      w = [] ∨
      (∃ t ≥ 1, w = List.replicate t (tightCharA r)) ∨
      (∃ t ≥ 1, ∃ j : Fin r, w = List.replicate t (tightCharA r) ++ [tightCharMid j]) ∨
      (∃ t ≥ k, w = List.replicate t (tightCharA r) ++ [tightCharF r]) := by
  rw [Automaton.mem_language_iff]
  have hacc : ∀ v : Fin (k + r + 2), v ∈ (tightWNFA k r hk).accept := fun _ ↦ Finset.mem_univ _
  simp only [hacc, and_true]
  constructor
  · rintro ⟨v, hv⟩
    rcases tightWNFA_reachSet_cases hk w with ⟨rfl, _⟩ | ⟨t, ht, rfl, _⟩ |
        ⟨t, ht, j, rfl, _⟩ | ⟨t, ht, rfl, _⟩ | hemp
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t, ht, j, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩))
    · rw [hemp] at hv
      exact hv.elim
  · rintro (rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, j, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨⟨0, by omega⟩, by rw [Automaton.reachSet_nil]; rfl⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [tightWNFA_reachSet_replicateA hk t ht, Interval.mem_toSet]
      exact (tightTopInterval k r (min t k) (by omega) (Nat.min_le_right _ _)).lo_mem
    · refine ⟨⟨k + 1 + j.val, by omega⟩, ?_⟩
      rw [tightWNFA_reachSet_mid hk ht j]
      rfl
    · refine ⟨⟨k + r + 1, by omega⟩, ?_⟩
      rw [tightWNFA_reachSet_final hk (by omega)]
      simp [ht]

/-! ### Exact determinization size `n_D = k + σ` and `m_D = k(σ - 1) + 2` -/

/-- Canonical enumeration of the `k + r + 2` reachable intervals of `tightWNFA k r hk`. -/
def tightDetInterval (k r : ℕ) (_hk : 0 < k) (i : Fin (k + r + 2)) : Interval (k + r + 2) :=
  if h0 : i.val = 0 then Interval.singleton ⟨0, by omega⟩
  else if hk' : i.val ≤ k then tightTopInterval k r i.val (by omega) hk'
  else Interval.singleton i

theorem tightDetInterval_injective {k r : ℕ} (hk : 0 < k) :
    Function.Injective (tightDetInterval k r hk) := by
  intro i j hij
  apply Fin.ext
  have hlo := congrArg (fun I : Interval (k + r + 2) ↦ I.lo.val) hij
  have hhi := congrArg (fun I : Interval (k + r + 2) ↦ I.hi.val) hij
  dsimp only [tightDetInterval, tightTopInterval] at hlo hhi
  split_ifs at hlo hhi <;> simp only [Interval.singleton_lo, Interval.singleton_hi] at hlo hhi <;>
    omega

theorem tightWNFA_reachableIntervals_eq {k r : ℕ} (hk : 0 < k) :
    (tightWNFA k r hk).reachableIntervals = Set.range (tightDetInterval k r hk) := by
  ext I
  rw [Automaton.mem_reachableIntervals_iff]
  constructor
  · rintro ⟨w, hw⟩
    rcases tightWNFA_reachSet_cases hk w with ⟨rfl, h⟩ | ⟨t, ht, rfl, h⟩ |
        ⟨t, ht, j, rfl, h⟩ | ⟨t, ht, rfl, h⟩ | h
    · refine ⟨⟨0, by omega⟩, Interval.toSet_injective ?_⟩
      simp only [tightDetInterval, ↓reduceDIte, Interval.toSet_singleton]
      exact h.symm.trans hw.symm
    · refine ⟨⟨min t k, by omega⟩, Interval.toSet_injective ?_⟩
      have hn0 : ¬ min t k = 0 := by omega
      have hle : min t k ≤ k := Nat.min_le_right _ _
      simp only [tightDetInterval, hn0, hle, ↓reduceDIte]
      exact h.symm.trans hw.symm
    · refine ⟨⟨k + 1 + j.val, by omega⟩, Interval.toSet_injective ?_⟩
      have hn0 : ¬ k + 1 + j.val = 0 := by omega
      have hnk : ¬ k + 1 + j.val ≤ k := by omega
      simp only [tightDetInterval, hn0, hnk, ↓reduceDIte, Interval.toSet_singleton]
      exact h.symm.trans hw.symm
    · refine ⟨⟨k + r + 1, by omega⟩, Interval.toSet_injective ?_⟩
      have hn0 : ¬ k + r + 1 = 0 := by omega
      have hnk : ¬ k + r + 1 ≤ k := by omega
      simp only [tightDetInterval, hn0, hnk, ↓reduceDIte, Interval.toSet_singleton]
      exact h.symm.trans hw.symm
    · exfalso
      have hlo : I.lo ∈ (∅ : Set (Fin (k + r + 2))) :=
        h ▸ hw ▸ (Interval.mem_toSet I I.lo).2 I.lo_mem
      exact hlo
  · rintro ⟨i, rfl⟩
    dsimp only [tightDetInterval]
    split_ifs with h0 hk'
    · exact ⟨[], by rw [Automaton.reachSet_nil]; exact Interval.toSet_singleton _⟩
    · refine ⟨List.replicate i.val (tightCharA r), ?_⟩
      rw [tightWNFA_reachSet_replicateA hk i.val (by omega)]
      have hmin : min i.val k = i.val := Nat.min_eq_left hk'
      simp [hmin]
    · by_cases hr : i.val < k + r + 1
      · let j : Fin r := ⟨i.val - (k + 1), by omega⟩
        refine ⟨List.replicate 1 (tightCharA r) ++ [tightCharMid j], ?_⟩
        rw [tightWNFA_reachSet_mid hk le_rfl j, Interval.toSet_singleton]
        congr 1; apply Fin.ext; dsimp only [j]; omega
      · refine ⟨List.replicate k (tightCharA r) ++ [tightCharF r], ?_⟩
        rw [tightWNFA_reachSet_final hk hk, Interval.toSet_singleton]
        simp only [le_refl, ↓reduceIte]
        congr 1; apply Fin.ext; dsimp only; omega

/-- Exact vertex count of the Wheeler determinization of `tightWNFA k r hk`:
`n_D = k + r + 2 = n_A ≤ 2 * n_A - 1 - σ`. -/
theorem tightWNFA_detNumVertices {k r : ℕ} (hk : 0 < k) :
    detNumVertices (tightWNFA k r hk) = k + r + 2 := by
  rw [detNumVertices_eq, tightWNFA_reachableIntervals_eq hk,
    Set.ncard_range_of_injective (tightDetInterval_injective hk), Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem tightWNFA_detNumVertices_le {k r : ℕ} (hk : 0 < k) :
    detNumVertices (tightWNFA k r hk) ≤
      2 * (tightWNFA k r hk).numVertices - 1 - Fintype.card (Fin (r + 2)) := by
  rw [tightWNFA_detNumVertices hk, tightWNFA_numVertices hk, Fintype.card_fin]
  omega

/-- Exact edge count of the Wheeler determinization of `tightWNFA k r hk`:
`m_D = k * (r + 1) + 2 = k * (σ - 1) + 2`. -/
theorem tightWNFA_detNumEdges {k r : ℕ} (hk : 0 < k) :
    (wheelerDet (tightWNFA k r hk)).numEdges = k * (r + 1) + 2 := by
  classical
  -- Since `wheelerDet` is deterministic, `(I, J, c) ↦ (I, c)` injects `edges` onto the
  -- `(I, c)` pairs for which `stepSet I c` is nonempty.
  let A := tightWNFA k r hk
  let validPair : Fin (k + r + 2) × Fin (r + 2) → Prop := fun p ↦
    (p.1.val = 0 ∧ p.2.val = 0) ∨
    (1 ≤ p.1.val ∧ p.1.val ≤ k ∧ p.2.val ≤ r) ∨
    (p.1.val = k ∧ p.2.val = r + 1)
  have hstep_nonempty : ∀ (i : Fin (k + r + 2)) (c : Fin (r + 2)),
      (A.stepSet (tightDetInterval k r hk i).toSet c).Nonempty ↔ validPair (i, c) := by
    intro i c
    dsimp only [tightDetInterval]
    split_ifs with h0 hk'
    · rw [Interval.toSet_singleton, tightWNFA_stepSet_start hk]
      simp only [validPair, h0, tightCharA, Fin.ext_iff]
      split_ifs with hc
      · simp only [hc, and_self, true_or, iff_true]
        exact ⟨⟨1, by omega⟩, (Interval.mem_toSet _ _).2
          (tightTopInterval k r 1 le_rfl hk).lo_mem⟩
      · simp only [Set.not_nonempty_empty, false_iff, not_or, not_and]
        exact ⟨fun _ ↦ hc, fun h1 ↦ absurd h1 (by omega), fun h1 ↦ absurd h1 (by omega)⟩
    · rw [tightWNFA_stepSet_top hk]
      simp only [validPair, tightCharA, tightCharF, Fin.ext_iff]
      by_cases hca : c.val = 0
      · simp only [hca, ↓reduceIte]
        constructor
        · intro _; exact Or.inr (Or.inl ⟨by omega, hk', Nat.zero_le _⟩)
        · intro _
          exact ⟨⟨1, by omega⟩, (Interval.mem_toSet _ _).2
            (tightTopInterval k r (min (i.val + 1) k) (by omega)
              (Nat.min_le_right _ _)).lo_mem⟩
      · by_cases hcf : c.val = r + 1
        · have hrne : ¬ r + 1 = 0 := by omega
          simp only [hcf, hrne, ↓reduceIte]
          by_cases hik : i.val = k
          · simp only [hik, ↓reduceIte]
            exact ⟨fun _ ↦ Or.inr (Or.inr ⟨trivial, trivial⟩), fun _ ↦ Set.singleton_nonempty _⟩
          · simp only [hik, ↓reduceIte]
            refine ⟨fun h ↦ absurd h Set.not_nonempty_empty, ?_⟩
            rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩)
            · exact h.elim
            · omega
            · exact h.elim
        · simp only [hca, hcf, ↓reduceIte]
          exact ⟨fun _ ↦ Or.inr (Or.inl ⟨by omega, hk', by omega⟩),
            fun _ ↦ Set.singleton_nonempty _⟩
    · rw [Interval.toSet_singleton, tightWNFA_stepSet_sink hk (by omega)]
      simp only [Set.not_nonempty_empty, false_iff, validPair, not_or, not_and]
      exact ⟨fun h _ ↦ h0 h, fun _ h _ ↦ hk' h, fun h _ ↦ hk' h.le⟩
  let S : Finset (Fin (k + r + 2) × Fin (r + 2)) :=
    Finset.univ.filter fun p ↦ validPair p
  let idxOf : DetState A → Fin (k + r + 2) := fun I ↦
    ((tightWNFA_reachableIntervals_eq hk ▸ I.2) : I.1 ∈ Set.range (tightDetInterval k r hk)).choose
  have hidx_spec : ∀ I : DetState A, tightDetInterval k r hk (idxOf I) = I.1 := fun I ↦
    ((tightWNFA_reachableIntervals_eq hk ▸ I.2) :
      I.1 ∈ Set.range (tightDetInterval k r hk)).choose_spec
  let proj : DetState A × DetState A × Fin (r + 2) → Fin (k + r + 2) × Fin (r + 2) :=
    fun e ↦ (idxOf e.1, e.2.2)
  have hproj_inj : Set.InjOn proj (wheelerDet A).edges := by
    intro e₁ he₁ e₂ he₂ heq
    simp only [proj, Prod.mk.injEq] at heq
    have h1 : e₁.1 = e₂.1 := Subtype.ext (by rw [← hidx_spec e₁.1, ← hidx_spec e₂.1, heq.1])
    have h3 : e₁.2.2 = e₂.2.2 := heq.2
    have h2 : e₁.2.1 = e₂.2.1 := by
      have hm₁ := (mem_wheelerDet_edges A e₁.1 e₁.2.1 e₁.2.2).1 he₁
      have hm₂ := (mem_wheelerDet_edges A e₂.1 e₂.2.1 e₂.2.2).1 he₂
      rw [h1, h3] at hm₁
      exact Subtype.ext (Interval.toSet_injective (hm₁.trans hm₂.symm))
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hproj_img : (wheelerDet A).edges.image proj = S := by
    ext ⟨i, c⟩
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨I, J, c'⟩, he, hp⟩
      simp only [proj, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [mem_wheelerDet_edges] at he
      rw [← hstep_nonempty, hidx_spec I, ← he]
      exact ⟨J.1.lo, (Interval.mem_toSet _ _).2 J.1.lo_mem⟩
    · intro hval
      have hne := (hstep_nonempty i c).2 hval
      obtain ⟨J, hJ⟩ := stepSet_isInterval (tightWNFA_isWheelerNFA hk).isWheeler
        (tightDetInterval k r hk i) c hne
      have hImem : tightDetInterval k r hk i ∈ A.reachableIntervals := by
        rw [tightWNFA_reachableIntervals_eq hk]; exact ⟨i, rfl⟩
      obtain ⟨w, hw⟩ := (A.mem_reachableIntervals_iff _).1 hImem
      have hJmem : J ∈ A.reachableIntervals :=
        (A.mem_reachableIntervals_iff _).2
          ⟨w ++ [c], by rw [Automaton.reachSet_snoc, ← hw]; exact hJ⟩
      let Is : DetState A := ⟨tightDetInterval k r hk i, hImem⟩
      let Js : DetState A := ⟨J, hJmem⟩
      refine ⟨(Is, Js, c), (mem_wheelerDet_edges A Is Js c).2 hJ, ?_⟩
      simp only [proj, Prod.mk.injEq, and_true]
      exact tightDetInterval_injective hk (hidx_spec Is)
  have hS_card : S.card = k * (r + 1) + 2 := by
    let S₁ : Finset (Fin (k + r + 2) × Fin (r + 2)) := {(⟨0, by omega⟩, ⟨0, by omega⟩)}
    let S₂ : Finset (Fin (k + r + 2) × Fin (r + 2)) :=
      (Finset.univ.filter fun i : Fin (k + r + 2) ↦ 1 ≤ i.val ∧ i.val ≤ k) ×ˢ
        (Finset.univ.filter fun c : Fin (r + 2) ↦ c.val ≤ r)
    let S₃ : Finset (Fin (k + r + 2) × Fin (r + 2)) := {(⟨k, by omega⟩, ⟨r + 1, by omega⟩)}
    have hSeq : S = S₁ ∪ S₂ ∪ S₃ := by
      ext ⟨i, c⟩
      simp only [S, S₁, S₂, S₃, validPair, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq, Fin.ext_iff]
      tauto
    have hd12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [S₁, S₂, Finset.mem_singleton, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      subst h1
      dsimp only at h2
      omega
    have hd123 : Disjoint (S₁ ∪ S₂) S₃ := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_singleton, Finset.mem_product,
        Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      subst h2
      rcases h1 with h | h
      · have := congrArg (fun q ↦ q.2.val) h; dsimp only at this; omega
      · dsimp only at h; omega
    have hcard_top : (Finset.univ.filter fun i : Fin (k + r + 2) ↦ 1 ≤ i.val ∧ i.val ≤ k).card =
        k := by
      let g : Fin k → Fin (k + r + 2) := fun t ↦ ⟨t.val + 1, by omega⟩
      have hginj : Function.Injective g := fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp only [g] at this; omega)
      have hgimg : Finset.univ.image g =
          Finset.univ.filter fun i : Fin (k + r + 2) ↦ 1 ≤ i.val ∧ i.val ≤ k := by
        ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨t, rfl⟩; dsimp only [g]; omega
        · rintro ⟨h1, h2⟩; exact ⟨⟨i.val - 1, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩
      rw [← hgimg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    have hcard_chr : (Finset.univ.filter fun c : Fin (r + 2) ↦ c.val ≤ r).card = r + 1 := by
      let g : Fin (r + 1) → Fin (r + 2) := fun t ↦ ⟨t.val, by omega⟩
      have hginj : Function.Injective g := fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; exact this)
      have hgimg : Finset.univ.image g =
          Finset.univ.filter fun c : Fin (r + 2) ↦ c.val ≤ r := by
        ext c
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨t, rfl⟩; exact Nat.le_of_lt_succ t.isLt
        · intro hc; exact ⟨⟨c.val, by omega⟩, rfl⟩
      rw [← hgimg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    rw [hSeq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      Finset.card_singleton, Finset.card_singleton, Finset.card_product, hcard_top, hcard_chr]
    omega
  rw [Automaton.numEdges_eq, ← Finset.card_image_of_injOn hproj_inj, hproj_img, hS_card]

/-- Asymptotic `Θ(n_A * σ)` edge tightness of the family (`main.tex:126,217`):
whenever `σ ≤ n_A / 2 + 1` (equivalently `r + 1 ≤ k`), we have
`n_A * σ ≤ 4 * m_D` and `m_D ≤ n_A * σ`. -/
theorem tightWNFA_detNumEdges_theta {k r : ℕ} (hk : 0 < k) (hbal : r + 1 ≤ k) :
    (tightWNFA k r hk).numVertices * Fintype.card (Fin (r + 2)) ≤
      4 * (wheelerDet (tightWNFA k r hk)).numEdges ∧
    (wheelerDet (tightWNFA k r hk)).numEdges ≤
      (tightWNFA k r hk).numVertices * Fintype.card (Fin (r + 2)) := by
  rw [tightWNFA_numVertices hk, tightWNFA_detNumEdges hk, Fintype.card_fin]
  constructor
  · -- `(k + r + 2) * (r + 2) ≤ 4 * (k * (r + 1) + 2)` when `r + 1 ≤ k` and `1 ≤ k`
    have h1 : k + r + 2 ≤ 2 * k + 1 := by omega
    have h2 : r + 2 ≤ 2 * (r + 1) := by omega
    have h3 : (k + r + 2) * (r + 2) ≤ (2 * k + 1) * (2 * (r + 1)) := Nat.mul_le_mul h1 h2
    have h4 : (2 * k + 1) * (2 * (r + 1)) = 4 * k * (r + 1) + 2 * (r + 1) := by ring
    have h5 : 2 * (r + 1) ≤ 4 * k * (r + 1) := by
      have : 1 ≤ 2 * k := by omega
      calc
        2 * (r + 1) ≤ (2 * k) * (2 * (r + 1)) := Nat.le_mul_of_pos_left _ (by omega)
        _ = 4 * k * (r + 1) := by ring
    -- Even tighter: directly prove `(k + r + 2) * (r + 2) ≤ 4 * k * (r + 1) + 8`
    have h6 : (k + r + 2) * (r + 2) = k * (r + 1) + k + (r + 2) * (r + 2) := by ring
    have h7 : (r + 2) * (r + 2) = (r + 1) * (r + 1) + 2 * (r + 1) + 1 := by ring
    have h8 : (r + 1) * (r + 1) ≤ k * (r + 1) := Nat.mul_le_mul_right _ hbal
    have h9 : 2 * (r + 1) ≤ 2 * k * (r + 1) := by
      calc
        2 * (r + 1) = 1 * (2 * (r + 1)) := (Nat.one_mul _).symm
        _ ≤ k * (2 * (r + 1)) := Nat.mul_le_mul_right _ hk
        _ = 2 * k * (r + 1) := by ring
    have h10 : k ≤ k * (r + 1) := Nat.le_mul_of_pos_right k (by omega)
    -- Wait: check if `4 * (k * (r + 1) + 2) = 4 * k * (r + 1) + 8`:
    -- Sum of terms: `k*(r+1) + k + (r+1)*(r+1) + 2*(r+1) + 1`
    -- `≤ k*(r+1) + k*(r+1) + k*(r+1) + 2*k*(r+1) + 1 = 5*k*(r+1) + 1`.
    -- Tighten `k + 2*(r+1) ≤ 2*k*(r+1) + 4`!
    -- For `r = 0`: `(k+2)*2 = 2k+4 ≤ 4k+8`.
    -- For `r ≥ 1`: `2*(r+1) ≤ 2*k` and `k + 2*k = 3*k ≤ 2*k*(r+1)` (since `2*(r+1) ≥ 4 > 3`)!
    by_cases hr : r = 0
    · subst hr; omega
    · have hkr : k + 2 * (r + 1) ≤ 2 * (k * (r + 1)) := by
        have hr2 : 2 ≤ r + 1 := by omega
        have hstep : 3 * k ≤ 2 * (k * (r + 1)) := by
          calc
            3 * k ≤ 4 * k := by omega
            _ = 2 * (k * 2) := by ring
            _ ≤ 2 * (k * (r + 1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k hr2)
        omega
      omega
  · have h1 : k * (r + 1) + 2 ≤ (k + 1) * (r + 2) := by
      have : (k + 1) * (r + 2) = k * (r + 1) + k + r + 2 := by ring
      omega
    have h2 : (k + 1) * (r + 2) ≤ (k + r + 2) * (r + 2) := Nat.mul_le_mul_right _ (by omega)
    exact h1.trans h2

/-! ### Minimality of `wheelerDet (tightWNFA k r hk)` among all WDFAs -/

private theorem mtr_unique_of_det {V α : Type*} {D : Automaton V α} (hdet : D.IsDeterministic)
    {w : List α} {v₁ v₂ : V}
    (h₁ : D.toCslibNA.MTr D.start w v₁) (h₂ : D.toCslibNA.MTr D.start w v₂) : v₁ = v₂ :=
  hdet.reachSet_subsingleton w ((D.mem_reachSet_iff_mtr w v₁).2 h₁)
    ((D.mem_reachSet_iff_mtr w v₂).2 h₂)

private theorem exists_state_of_mem_lang {V α : Type*} {D : Automaton V α} {w : List α}
    (hw : w ∈ D.language) : ∃ v, D.toCslibNA.MTr D.start w v ∧ v ∈ D.accept := by
  rw [Automaton.mem_language_iff] at hw
  obtain ⟨v, hv, hacc⟩ := hw
  exact ⟨v, (D.mem_reachSet_iff_mtr w v).1 hv, hacc⟩

/-- **Minimality (vertices, Section 5, `main.tex:217–219`)**: every deterministic Wheeler automaton
`D'` (over any finite linearly ordered state space `V'`) accepting `L(tightWNFA k r hk)` has at
least `n_D = k + r + 2` states. -/
theorem tightWNFA_wdfa_minimal_vertices {k r : ℕ} (hk : 0 < k)
    {V' : Type*} [Fintype V'] [LinearOrder V']
    {D' : Automaton V' (Fin (r + 2))} (hW : D'.IsWheelerDFA)
    (hlang : D'.language = (tightWNFA k r hk).language) :
    detNumVertices (tightWNFA k r hk) ≤ D'.numVertices := by
  classical
  -- For each `t ∈ {0, ..., k}`, pick the unique state `qTop t` reached by `a^t`.
  have hTopEx : ∀ t : Fin (k + 1), ∃ q : V',
      D'.toCslibNA.MTr D'.start (List.replicate t.val (tightCharA r)) q := by
    intro t
    have hmem : List.replicate t.val (tightCharA r) ∈ D'.language := by
      rw [hlang, tightWNFA_mem_language_iff hk]
      by_cases ht : t.val = 0
      · exact Or.inl (by simp [ht])
      · exact Or.inr (Or.inl ⟨t.val, by omega, rfl⟩)
    obtain ⟨q, hq, _⟩ := exists_state_of_mem_lang hmem
    exact ⟨q, hq⟩
  let qTop (t : Fin (k + 1)) : V' := (hTopEx t).choose
  have hqTop : ∀ t : Fin (k + 1),
      D'.toCslibNA.MTr D'.start (List.replicate t.val (tightCharA r)) (qTop t) :=
    fun t ↦ (hTopEx t).choose_spec
  -- For each `c ∈ {1, ..., r + 1}` (indices `c.val + 1`), pick a state reached by an incoming
  -- edge labelled `⟨c.val + 1, _⟩` whose right language does NOT contain `a^k f`.
  have hSinkEx : ∀ c : Fin (r + 1), ∃ q : V',
      (∃ u, (u, q, ⟨c.val + 1, by omega⟩) ∈ D'.edges) ∧
      ∃ w, D'.toCslibNA.MTr D'.start w q ∧ w ++ List.replicate k (tightCharA r) ++ [tightCharF r] ∉
        D'.language := by
    intro c
    by_cases hcr : c.val < r
    · let j : Fin r := ⟨c.val, hcr⟩
      let w := List.replicate 1 (tightCharA r) ++ [tightCharMid j]
      have hmem : w ∈ D'.language := by
        rw [hlang, tightWNFA_mem_language_iff hk]
        exact Or.inr (Or.inr (Or.inl ⟨1, le_rfl, j, rfl⟩))
      obtain ⟨q, hq, _⟩ := exists_state_of_mem_lang hmem
      rw [Cslib.LTS.MTr.append_iff] at hq
      obtain ⟨u, hu, hstep⟩ := hq
      rw [Cslib.LTS.MTr.cons_iff] at hstep
      obtain ⟨q', huq', hq'q⟩ := hstep
      rw [Cslib.LTS.MTr.nil_iff] at hq'q
      rw [hq'q] at huq'
      refine ⟨q, ⟨u, huq'⟩, w, Cslib.LTS.MTr.stepR _ hu huq', ?_⟩
      rw [hlang, tightWNFA_mem_language_iff hk]
      rintro (h0 | ⟨t, _, ht⟩ | ⟨t, _, j', ht⟩ | ⟨t, _, ht⟩)
      · have := congrArg List.length h0; simp [w] at this
      · have hmem' : tightCharMid j ∈ List.replicate t (tightCharA r) := by
          rw [← ht]; simp [w]
        rw [List.mem_replicate] at hmem'
        have := congrArg Fin.val hmem'.2; simp [tightCharMid, tightCharA] at this
      · have hlen := congrArg List.length ht
        simp only [w, List.length_append, List.length_replicate, List.length_singleton] at hlen
        -- At index `1` of LHS we have `tightCharMid j`, whereas index `1` of `a^t ++ [c_{j'}]`
        -- is `a` because `t = 1 + k + 1 ≥ 2`.
        have hget := congrArg (fun l : List (Fin (r + 2)) ↦ l[1]?) ht
        have h1 : (w ++ List.replicate k (tightCharA r) ++ [tightCharF r])[1]? =
            some (tightCharMid j) := by simp [w]
        have h2 : (List.replicate t (tightCharA r) ++ [tightCharMid j'])[1]? =
            some (tightCharA r) := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [show 1 < t by omega]
        rw [h1, h2] at hget
        have := congrArg Fin.val (Option.some.inj hget)
        simp [tightCharMid, tightCharA] at this
      · have hlen := congrArg List.length ht
        simp only [w, List.length_append, List.length_replicate, List.length_singleton] at hlen
        have hget := congrArg (fun l : List (Fin (r + 2)) ↦ l[1]?) ht
        have h1 : (w ++ List.replicate k (tightCharA r) ++ [tightCharF r])[1]? =
            some (tightCharMid j) := by simp [w]
        have h2 : (List.replicate t (tightCharA r) ++ [tightCharF r])[1]? =
            some (tightCharA r) := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [show 1 < t by omega]
        rw [h1, h2] at hget
        have := congrArg Fin.val (Option.some.inj hget)
        simp [tightCharMid, tightCharA] at this
    · have hceq : (⟨c.val + 1, by omega⟩ : Fin (r + 2)) = tightCharF r := by
        apply Fin.ext; dsimp only [tightCharF]; omega
      let w := List.replicate k (tightCharA r) ++ [tightCharF r]
      have hmem : w ∈ D'.language := by
        rw [hlang, tightWNFA_mem_language_iff hk]
        exact Or.inr (Or.inr (Or.inr ⟨k, le_rfl, rfl⟩))
      obtain ⟨q, hq, _⟩ := exists_state_of_mem_lang hmem
      rw [Cslib.LTS.MTr.append_iff] at hq
      obtain ⟨u, hu, hstep⟩ := hq
      rw [Cslib.LTS.MTr.cons_iff] at hstep
      obtain ⟨q', huq', hq'q⟩ := hstep
      rw [Cslib.LTS.MTr.nil_iff] at hq'q
      rw [hq'q] at huq'
      refine ⟨q, ⟨u, hceq ▸ huq'⟩, w, Cslib.LTS.MTr.stepR _ hu huq', ?_⟩
      rw [hlang, tightWNFA_mem_language_iff hk]
      rintro (h0 | ⟨t, _, ht⟩ | ⟨t, _, j', ht⟩ | ⟨t, _, ht⟩)
      · have := congrArg List.length h0; simp [w] at this
      · have hmem' : tightCharF r ∈ List.replicate t (tightCharA r) := by
          rw [← ht]; simp [w]
        rw [List.mem_replicate] at hmem'
        have := congrArg Fin.val hmem'.2; simp [tightCharF, tightCharA] at this
      · have hlen := congrArg List.length ht
        simp only [w, List.length_append, List.length_replicate, List.length_singleton] at hlen
        have hget := congrArg (fun l : List (Fin (r + 2)) ↦ l[k]?) ht
        have h1 : (w ++ List.replicate k (tightCharA r) ++ [tightCharF r])[k]? =
            some (tightCharF r) := by
          rw [List.append_assoc, List.getElem?_append_left (by simp [w]),
            List.getElem?_append_right (by simp)]
          simp
        have h2 : (List.replicate t (tightCharA r) ++ [tightCharMid j'])[k]? =
            some (tightCharA r) := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [show k < t by omega]
        rw [h1, h2] at hget
        have := congrArg Fin.val (Option.some.inj hget)
        simp [tightCharF, tightCharA] at this
      · have hlen := congrArg List.length ht
        simp only [w, List.length_append, List.length_replicate, List.length_singleton] at hlen
        have hget := congrArg (fun l : List (Fin (r + 2)) ↦ l[k]?) ht
        have h1 : (w ++ List.replicate k (tightCharA r) ++ [tightCharF r])[k]? =
            some (tightCharF r) := by
          rw [List.append_assoc, List.getElem?_append_left (by simp [w]),
            List.getElem?_append_right (by simp)]
          simp
        have h2 : (List.replicate t (tightCharA r) ++ [tightCharF r])[k]? =
            some (tightCharA r) := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [show k < t by omega]
        rw [h1, h2] at hget
        have := congrArg Fin.val (Option.some.inj hget)
        simp [tightCharF, tightCharA] at this
  let qSink (c : Fin (r + 1)) : V' := (hSinkEx c).choose
  have hqSink_in : ∀ c : Fin (r + 1), ∃ u, (u, qSink c, ⟨c.val + 1, by omega⟩) ∈ D'.edges :=
    fun c ↦ (hSinkEx c).choose_spec.1
  have hqSink_rej : ∀ c : Fin (r + 1), ∃ w, D'.toCslibNA.MTr D'.start w (qSink c) ∧
      w ++ List.replicate k (tightCharA r) ++ [tightCharF r] ∉ D'.language :=
    fun c ↦ (hSinkEx c).choose_spec.2
  -- Step 1: `qTop` is injective (distinguished by `a^{k - t₂} f`).
  have hTop_inj : Function.Injective qTop := by
    intro t₁ t₂ heq
    by_contra hne
    wlog hlt : t₁.val < t₂.val generalizing t₁ t₂
    · exact this (t₁ := t₂) (t₂ := t₁) heq.symm (Ne.symm hne) (by omega)
    let suf := List.replicate (k - t₂.val) (tightCharA r) ++ [tightCharF r]
    have hacc₂ : List.replicate t₂.val (tightCharA r) ++ suf ∈ D'.language := by
      rw [hlang, tightWNFA_mem_language_iff hk]
      refine Or.inr (Or.inr (Or.inr ⟨t₂.val + (k - t₂.val), by omega, ?_⟩))
      simp only [suf, ← List.append_assoc, List.replicate_add]
    obtain ⟨f, hf_mtr, hf_acc⟩ := exists_state_of_mem_lang hacc₂
    rw [Cslib.LTS.MTr.append_iff] at hf_mtr
    obtain ⟨q₂, hq₂, hq₂f⟩ := hf_mtr
    have hq₂eq : q₂ = qTop t₂ := mtr_unique_of_det hW.isDeterministic hq₂ (hqTop t₂)
    rw [hq₂eq, ← heq] at hq₂f
    have hacc₁ : List.replicate t₁.val (tightCharA r) ++ suf ∈ D'.language := by
      rw [Automaton.mem_language_iff]
      exact ⟨f, (D'.mem_reachSet_iff_mtr _ f).2
        ((Cslib.LTS.MTr.append_iff _).2 ⟨qTop t₁, hqTop t₁, hq₂f⟩), hf_acc⟩
    rw [hlang, tightWNFA_mem_language_iff hk] at hacc₁
    rcases hacc₁ with h0 | ⟨t, _, ht⟩ | ⟨t, _, j', ht⟩ | ⟨t, htk, ht⟩
    · have := congrArg List.length h0; simp [suf] at this
    · have hmem' : tightCharF r ∈ List.replicate t (tightCharA r) := by
        rw [← ht]; simp [suf]
      rw [List.mem_replicate] at hmem'
      have := congrArg Fin.val hmem'.2; simp [tightCharF, tightCharA] at this
    · have hlast := congrArg List.getLast? ht
      simp only [suf, ← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq, Fin.ext_iff, tightCharF, tightCharMid] at hlast
      omega
    · have hlen := congrArg List.length ht
      simp only [suf, List.length_append, List.length_replicate, List.length_singleton] at hlen
      omega
  -- Step 2: `qSink` is injective (by strict W1 / input consistency!).
  have hSink_inj : Function.Injective qSink := by
    intro c₁ c₂ heq
    obtain ⟨u₁, he₁⟩ := hqSink_in c₁
    obtain ⟨u₂, he₂⟩ := hqSink_in c₂
    rw [heq] at he₁
    have hlbl := hW.isWheeler.input_consistent he₁ he₂
    exact Fin.ext (by have := congrArg Fin.val hlbl; dsimp only at this; omega)
  -- Step 3: `qTop t ≠ qSink c` for all `t, c` (`a^k f` is accepted from `qTop t`, not `qSink c`).
  have hDisj : ∀ (t : Fin (k + 1)) (c : Fin (r + 1)), qTop t ≠ qSink c := by
    intro t c heq
    obtain ⟨w, hmw, hrej⟩ := hqSink_rej c
    have hacc : List.replicate t.val (tightCharA r) ++
        List.replicate k (tightCharA r) ++ [tightCharF r] ∈ D'.language := by
      rw [hlang, tightWNFA_mem_language_iff hk]
      refine Or.inr (Or.inr (Or.inr ⟨t.val + k, by omega, ?_⟩))
      rw [List.replicate_add]
    obtain ⟨f, hf_mtr, hf_acc⟩ := exists_state_of_mem_lang hacc
    rw [List.append_assoc, Cslib.LTS.MTr.append_iff] at hf_mtr
    obtain ⟨q, hq, hqf⟩ := hf_mtr
    have hqeq : q = qTop t := mtr_unique_of_det hW.isDeterministic hq (hqTop t)
    rw [hqeq, heq] at hqf
    apply hrej
    rw [Automaton.mem_language_iff]
    exact ⟨f, (D'.mem_reachSet_iff_mtr _ f).2 (by
      rw [List.append_assoc]
      exact (Cslib.LTS.MTr.append_iff _).2 ⟨qSink c, hmw, hqf⟩), hf_acc⟩
  -- Combine into an injection from `Fin (k + 1) ⊕ Fin (r + 1)` into `V'`.
  let emb : Fin (k + 1) ⊕ Fin (r + 1) → V' := Sum.elim qTop qSink
  have hemb_inj : Function.Injective emb := by
    rintro (t₁ | c₁) (t₂ | c₂) h
    · exact congrArg Sum.inl (hTop_inj h)
    · exact absurd h (hDisj t₁ c₂)
    · exact absurd h.symm (hDisj t₂ c₁)
    · exact congrArg Sum.inr (hSink_inj h)
  rw [tightWNFA_detNumVertices hk, Automaton.numVertices_eq]
  have hcard := Fintype.card_le_of_injective emb hemb_inj
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- **Minimality (edges, Section 5, `main.tex:217–219`)**: every deterministic Wheeler automaton
`D'` accepting `L(tightWNFA k r hk)` has at least `m_D = k * (r + 1) + 2` edges. -/
theorem tightWNFA_wdfa_minimal_edges {k r : ℕ} (hk : 0 < k)
    {V' : Type*} [LinearOrder V']
    {D' : Automaton V' (Fin (r + 2))} (hW : D'.IsWheelerDFA)
    (hlang : D'.language = (tightWNFA k r hk).language) :
    (wheelerDet (tightWNFA k r hk)).numEdges ≤ D'.numEdges := by
  classical
  have hTopEx : ∀ t : Fin (k + 1), ∃ q : V',
      D'.toCslibNA.MTr D'.start (List.replicate t.val (tightCharA r)) q := by
    intro t
    have hmem : List.replicate t.val (tightCharA r) ∈ D'.language := by
      rw [hlang, tightWNFA_mem_language_iff hk]
      by_cases ht : t.val = 0
      · exact Or.inl (by simp [ht])
      · exact Or.inr (Or.inl ⟨t.val, by omega, rfl⟩)
    obtain ⟨q, hq, _⟩ := exists_state_of_mem_lang hmem
    exact ⟨q, hq⟩
  let qTop (t : Fin (k + 1)) : V' := (hTopEx t).choose
  have hqTop : ∀ t : Fin (k + 1),
      D'.toCslibNA.MTr D'.start (List.replicate t.val (tightCharA r)) (qTop t) :=
    fun t ↦ (hTopEx t).choose_spec
  have hTop_inj : Function.Injective qTop := by
    intro t₁ t₂ heq
    by_contra hne
    wlog hlt : t₁.val < t₂.val generalizing t₁ t₂
    · exact this (t₁ := t₂) (t₂ := t₁) heq.symm (Ne.symm hne) (by omega)
    let suf := List.replicate (k - t₂.val) (tightCharA r) ++ [tightCharF r]
    have hacc₂ : List.replicate t₂.val (tightCharA r) ++ suf ∈ D'.language := by
      rw [hlang, tightWNFA_mem_language_iff hk]
      refine Or.inr (Or.inr (Or.inr ⟨t₂.val + (k - t₂.val), by omega, ?_⟩))
      simp only [suf, ← List.append_assoc, List.replicate_add]
    obtain ⟨f, hf_mtr, hf_acc⟩ := exists_state_of_mem_lang hacc₂
    rw [Cslib.LTS.MTr.append_iff] at hf_mtr
    obtain ⟨q₂, hq₂, hq₂f⟩ := hf_mtr
    have hq₂eq : q₂ = qTop t₂ := mtr_unique_of_det hW.isDeterministic hq₂ (hqTop t₂)
    rw [hq₂eq, ← heq] at hq₂f
    have hacc₁ : List.replicate t₁.val (tightCharA r) ++ suf ∈ D'.language := by
      rw [Automaton.mem_language_iff]
      exact ⟨f, (D'.mem_reachSet_iff_mtr _ f).2
        ((Cslib.LTS.MTr.append_iff _).2 ⟨qTop t₁, hqTop t₁, hq₂f⟩), hf_acc⟩
    rw [hlang, tightWNFA_mem_language_iff hk] at hacc₁
    rcases hacc₁ with h0 | ⟨t, _, ht⟩ | ⟨t, _, j', ht⟩ | ⟨t, htk, ht⟩
    · have := congrArg List.length h0; simp [suf] at this
    · have hmem' : tightCharF r ∈ List.replicate t (tightCharA r) := by
        rw [← ht]; simp [suf]
      rw [List.mem_replicate] at hmem'
      have := congrArg Fin.val hmem'.2; simp [tightCharF, tightCharA] at this
    · have hlast := congrArg List.getLast? ht
      simp only [suf, ← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq, Fin.ext_iff, tightCharF, tightCharMid] at hlast
      omega
    · have hlen := congrArg List.length ht
      simp only [suf, List.length_append, List.length_replicate, List.length_singleton] at hlen
      omega
  -- Helper: if `a^t ++ [c] ∈ L(D')`, then `(qTop t, c)` appears as `(tail, label)` of an edge.
  have hout : ∀ (t : Fin (k + 1)) (c : Fin (r + 2)),
      List.replicate t.val (tightCharA r) ++ [c] ∈ D'.language →
      ∃ v, (qTop t, v, c) ∈ D'.edges := by
    intro t c hmem
    obtain ⟨v, hv, _⟩ := exists_state_of_mem_lang hmem
    rw [Cslib.LTS.MTr.append_iff] at hv
    obtain ⟨u, hu, hstep⟩ := hv
    rw [Cslib.LTS.MTr.cons_iff] at hstep
    obtain ⟨v', huv', hv'v⟩ := hstep
    rw [Cslib.LTS.MTr.nil_iff] at hv'v
    rw [hv'v] at huv'
    have huEq : u = qTop t := mtr_unique_of_det hW.isDeterministic hu (hqTop t)
    exact ⟨v, huEq ▸ huv'⟩
  -- Build a finset of `k * (r + 1) + 2` distinct `(tail, label)` pairs realized by `D'.edges`:
  -- (1) `(qTop t, a)` for `t ∈ {0, ..., k}` (`k + 1` pairs),
  -- (2) `(qTop t, c_j)` for `t ∈ {1, ..., k}`, `j : Fin r` (`k * r` pairs),
  -- (3) `(qTop k, f)` (`1` pair).
  let pairs : Finset (V' × Fin (r + 2)) :=
    (Finset.univ.image fun t : Fin (k + 1) ↦ (qTop t, tightCharA r)) ∪
    (((Finset.univ.filter fun t : Fin (k + 1) ↦ 1 ≤ t.val).image qTop) ×ˢ
      (Finset.univ.image fun j : Fin r ↦ tightCharMid j)) ∪
    {(qTop ⟨k, by omega⟩, tightCharF r)}
  have hpairs_sub : pairs ⊆ D'.edges.image fun e ↦ (e.1, e.2.2) := by
    intro p hp
    simp only [pairs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_filter, Finset.mem_singleton] at hp
    rcases hp with (⟨t, rfl⟩ | ⟨⟨t, ht, hqt⟩, ⟨j, hj⟩⟩) | rfl
    · have hmem : List.replicate t.val (tightCharA r) ++ [tightCharA r] ∈ D'.language := by
        rw [hlang, tightWNFA_mem_language_iff hk]
        exact Or.inr (Or.inl ⟨t.val + 1, by omega, by simp [List.replicate_succ']⟩)
      obtain ⟨v, he⟩ := hout t (tightCharA r) hmem
      exact Finset.mem_image.2 ⟨(qTop t, v, tightCharA r), he, rfl⟩
    · have hmem : List.replicate t.val (tightCharA r) ++ [tightCharMid j] ∈ D'.language := by
        rw [hlang, tightWNFA_mem_language_iff hk]
        exact Or.inr (Or.inr (Or.inl ⟨t.val, ht, j, rfl⟩))
      obtain ⟨v, he⟩ := hout t (tightCharMid j) hmem
      exact Finset.mem_image.2 ⟨(qTop t, v, tightCharMid j), he, by rw [hqt, hj]⟩
    · have hmem : List.replicate k (tightCharA r) ++ [tightCharF r] ∈ D'.language := by
        rw [hlang, tightWNFA_mem_language_iff hk]
        exact Or.inr (Or.inr (Or.inr ⟨k, le_rfl, rfl⟩))
      obtain ⟨v, he⟩ := hout ⟨k, by omega⟩ (tightCharF r) hmem
      exact Finset.mem_image.2 ⟨(qTop ⟨k, by omega⟩, v, tightCharF r), he, rfl⟩
  let P₁ := Finset.univ.image fun t : Fin (k + 1) ↦ (qTop t, tightCharA r)
  let P₂ := ((Finset.univ.filter fun t : Fin (k + 1) ↦ 1 ≤ t.val).image qTop) ×ˢ
    (Finset.univ.image fun j : Fin r ↦ tightCharMid j)
  let P₃ : Finset (V' × Fin (r + 2)) := {(qTop ⟨k, by omega⟩, tightCharF r)}
  have hd12 : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [P₁, P₂, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product] at h1 h2
    obtain ⟨t, rfl⟩ := h1
    obtain ⟨_, ⟨j, hj⟩⟩ := h2
    have := congrArg Fin.val hj
    simp [tightCharMid, tightCharA] at this
  have hd123 : Disjoint (P₁ ∪ P₂) P₃ := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_singleton] at h1 h2
    subst h2
    rcases h1 with ⟨t, ht⟩ | ⟨_, ⟨j, hj⟩⟩
    · have := congrArg (fun q ↦ q.2.val) ht
      simp [tightCharA, tightCharF] at this
    · have := congrArg Fin.val hj
      simp [tightCharMid, tightCharF] at this; omega
  have hP₁ : P₁.card = k + 1 := by
    have hinj : Function.Injective (fun t : Fin (k + 1) ↦ (qTop t, tightCharA r)) :=
      fun a b h ↦ hTop_inj (congrArg Prod.fst h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hP₂ : P₂.card = k * r := by
    have hfilt : (Finset.univ.filter fun t : Fin (k + 1) ↦ 1 ≤ t.val).card = k := by
      let g : Fin k → Fin (k + 1) := fun i ↦ ⟨i.val + 1, by omega⟩
      have hginj : Function.Injective g := fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp only [g] at this; omega)
      have hgimg : Finset.univ.image g = Finset.univ.filter fun t : Fin (k + 1) ↦ 1 ≤ t.val := by
        ext t
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩; exact Nat.succ_pos _
        · intro ht; exact ⟨⟨t.val - 1, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩
      rw [← hgimg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    have hmid_inj : Function.Injective (@tightCharMid r) := fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; simp only [tightCharMid] at this; omega)
    rw [Finset.card_product, Finset.card_image_of_injective _ hTop_inj, hfilt,
      Finset.card_image_of_injective _ hmid_inj, Finset.card_univ, Fintype.card_fin]
  have hpairs_card : pairs.card = k * (r + 1) + 2 := by
    change (P₁ ∪ P₂ ∪ P₃).card = _
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      hP₁, hP₂, Finset.card_singleton]
    ring
  rw [tightWNFA_detNumEdges hk, Automaton.numEdges_eq, ← hpairs_card]
  exact (Finset.card_le_card hpairs_sub).trans Finset.card_image_le

/-! ### Concrete specialization to Figures 1 and 2 (`k = 4, r = 4`) -/

/-- Exact quantitative match with Figures 1 and 2 of `arXiv:2607.01007` (`main.tex:223–318`):
for `k = 4, r = 4` (`σ = 6`), `A` has `n_A = 10` vertices and `m_A = 10` edges, its Wheeler
determinization `D` has `n_D = 10` vertices and `m_D = 22` edges, and `D` is minimum among all
WDFAs accepting `L(A)`. -/
theorem figure1_tight_witness :
    let A := tightWNFA 4 4 (by omega)
    A.IsWheelerNFA ∧
    A.numVertices = 10 ∧
    A.numEdges = 10 ∧
    detNumVertices A = 10 ∧
    (wheelerDet A).numEdges = 22 := by
  refine ⟨tightWNFA_isWheelerNFA (by omega), tightWNFA_numVertices (by omega),
    tightWNFA_numEdges (by omega), tightWNFA_detNumVertices (by omega),
    tightWNFA_detNumEdges (by omega)⟩

end Papers.arxiv_2607_01007
