module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Achintya Raya Polavarapu, "Proof of Thomassen's Conjecture on Highly connected subgraphs with
large chromatic number", arXiv:2605.02543 (v1), https://arxiv.org/abs/2605.02543v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_02543/README.md. -/

public import Papers.arxiv_2605_02543.HallObstruction

import PaperLib.Combinatorics.SimpleGraph.DistanceLayerColoring

/-!
# Proof of Thomassen's Conjecture and Main Chromatic-Connectivity Bound

This module completes the formalization of `arXiv:2605.02543v1` (Section 5), deriving:
- `g(k, m) ≤ max (m + 2k - 2) (3k + 1)` for all integers `k ≥ 1` and `m ≥ 2`,
  both for arbitrary `Type*`-indexed simple graphs and via `thomassenBound` / `thomassenG`;
- Thomassen's 1983 conjecture `g(k, k + 1) ≤ 3k + 1` for all `k ≥ 1`.

## Main declarations

- `Papers.arxiv_2605_02543.exists_highlyConnectedHighChromaticSubgraph_of_chromaticNumber`:
  universe-polymorphic version of `\label{thm:main}` for any `{V : Type*}` and `(G : SimpleGraph V)`
  with `max (m + 2k - 2) (3k + 1) ≤ G.chromaticNumber` (`1 ≤ k`, `2 ≤ m`).
- `Papers.arxiv_2605_02543.thomassen_bound_main`: `thomassenBound k m (max (m + 2k - 2) (3k + 1))`
  and `thomassenG k m ≤ max (m + 2k - 2) (3k + 1)` (`1 ≤ k`, `2 ≤ m`).
- `Papers.arxiv_2605_02543.thomassen_conjecture_main`: Thomassen's conjecture: every graph
  `G` with `3k + 1 ≤ G.chromaticNumber` (`1 ≤ k`) contains a `(k + 1)`-connected induced subgraph
  with chromatic number at least `k + 1`, and `thomassenG k (k + 1) ≤ 3k + 1`.

## Source correspondence

- `main.tex`:
  - Section 1 & Section 5, Theorem `\ref{thm:main}`:
    `exists_highlyConnectedHighChromaticSubgraph_of_chromaticNumber`, `thomassen_bound_main`.
  - Section 1 & Abstract, Conjecture `\ref{conj:thomassen}`:
    `thomassen_conjecture_main`.

## Formalization Notes

Theorem `\ref{thm:main}` and Conjecture `\ref{conj:thomassen}` contain no mathematical
discrepancies (`k ≥ 1`, `m ≥ 2` are explicit in both).
-/

@[expose] public section

namespace Papers.arxiv_2605_02543

section MainTheorem

private lemma exists_finite_induce_chromaticNumber_ge_main {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (hchi : (n : ℕ∞) ≤ G.chromaticNumber) :
    ∃ W : Finset V, (n : ℕ∞) ≤ (G.induce (W : Set V)).chromaticNumber := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, by simp⟩
  · by_cases hcol : G.Colorable (n - 1)
    · have hle := hcol.chromaticNumber_le.trans' hchi
      have hlt : ((n - 1 : ℕ) : ℕ∞) < (n : ℕ∞) := by
        exact_mod_cast Nat.sub_lt hn Nat.one_pos
      exact absurd hle hlt.not_ge
    · rw [SimpleGraph.colorable_iff_forall_finite_induce] at hcol
      push Not at hcol
      obtain ⟨S, hSfin, hSnc⟩ := hcol
      refine ⟨hSfin.toFinset, ?_⟩
      by_contra hlt
      push Not at hlt
      have hle : (G.induce (hSfin.toFinset : Set V)).chromaticNumber ≤ ((n - 1 : ℕ) : ℕ∞) := by
        cases h : (G.induce (hSfin.toFinset : Set V)).chromaticNumber with
        | top =>
          rw [h] at hlt
          exact absurd hlt (not_lt.mpr le_top)
        | coe m =>
          rw [h] at hlt
          have hm : m < n := by exact_mod_cast hlt
          exact_mod_cast (by omega : m ≤ n - 1)
      have hcolS : (G.induce S).Colorable (n - 1) := by
        have hcol' : (G.induce (hSfin.toFinset : Set V)).Colorable (n - 1) :=
          SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
        rcases hcol' with ⟨φ⟩
        refine ⟨φ.comp ⟨fun x ↦ ⟨x.1, hSfin.mem_toFinset.mpr x.2⟩, fun hadj ↦ hadj⟩⟩
      exact hSnc hcolS

/-- **Main chromatic-connectivity bound (universe-polymorphic)**: for any `k ≥ 1`, `m ≥ 2`,
and any simple graph `G` on an arbitrary vertex type `V`, if
`max (m + 2k - 2) (3k + 1) ≤ G.chromaticNumber`, then `G` contains a `(k + 1)`-vertex-connected
induced subgraph of chromatic number at least `m`. -/
theorem exists_highlyConnectedHighChromaticSubgraph_of_chromaticNumber {V : Type*}
    (G : SimpleGraph V) {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hGchi : ((max (m + 2 * k - 2) (3 * k + 1) : ℕ) : ℕ∞) ≤ G.chromaticNumber) :
    HasHighlyConnectedHighChromaticSubgraph G k m := by
  let N : ℕ := max (m + 2 * k - 2) (3 * k + 1)
  obtain ⟨U₀, hU₀_chi⟩ := exists_finite_induce_chromaticNumber_ge_main G N hGchi
  let c : ℕ := N - 1
  have hc_ge : 3 * k ≤ c := by omega
  have hC3k1 : 3 * k - 1 ≤ c := by omega
  have hU₀_nc : ¬ (G.induce (U₀ : Set V)).Colorable c := by
    intro hcol
    have hle := hcol.chromaticNumber_le.trans' hU₀_chi
    have hlt : (c : ℕ∞) < (N : ℕ∞) := by
      exact_mod_cast (by omega : c < N)
    exact hlt.not_ge hle
  have hU₀_inext : IsInextensible (G.induce (U₀ : Set V)) (Fin c) k :=
    isInextensible_of_not_colorable hk (by simpa [Fintype.card_fin] using hU₀_nc)
  obtain ⟨U₁, hU₁_min⟩ := exists_isMinInextensible_induce hU₀_inext
  let H := (G.induce (U₀ : Set V)).induce (U₁ : Set (U₀ : Set V))
  obtain ⟨T, hT⟩ :=
    exists_isGood_of_isInextensible hk (by simpa [Fintype.card_fin] using hC3k1) hU₁_min.1
  have hH_conn : H.IsVertexConnected (k + 1 : ℕ) :=
    hU₁_min.isVertexConnected hk (by simpa [Fintype.card_fin] using hC3k1)
  have hH_chi_lb := exact_nguyen_chromatic hk (by simpa [Fintype.card_fin] using hc_ge) T hT
  have hm_le : m ≤ Fintype.card (Fin c) - 2 * k + 3 := by
    rw [Fintype.card_fin]
    omega
  have hH_chi : (m : ℕ∞) ≤ H.chromaticNumber :=
    (ENat.natCast_le_natCast.mpr hm_le).trans hH_chi_lb
  let W : Set V := {v : V | ∃ hv : v ∈ (U₀ : Set V), (⟨v, hv⟩ : (U₀ : Set V)) ∈ (U₁ : Set _)}
  have e : H ≃g G.induce W :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨W, e.isVertexConnected_iff.mpr hH_conn, ?_⟩
  rw [SimpleGraph.le_chromaticNumber_iff_colorable] at hH_chi ⊢
  intro r hr
  rcases hr with ⟨col⟩
  exact hH_chi r ⟨col.comp e.toHom⟩

/-- **Main chromatic-connectivity bound**: for all integers `k ≥ 1` and `m ≥ 2`,
`thomassenBound k m (max (m + 2k - 2) (3k + 1))` holds and
`g(k, m) ≤ max (m + 2k - 2) (3k + 1)`. -/
theorem thomassen_bound_main {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    thomassenBound k m (max (m + 2 * k - 2) (3 * k + 1)) ∧
      thomassenG k m ≤ max (m + 2 * k - 2) (3 * k + 1) := by
  have hb : thomassenBound k m (max (m + 2 * k - 2) (3 * k + 1)) := fun G hGchi ↦
    exists_highlyConnectedHighChromaticSubgraph_of_chromaticNumber G hk hm hGchi
  exact ⟨hb, thomassenG_le_of_bound (by omega) hb⟩

/-- **Thomassen's conjecture**: for every integer `k ≥ 1`, every graph `G` with chromatic number
strictly more than `3k` (i.e. `≥ 3k + 1`) contains a `(k + 1)`-connected induced subgraph with
chromatic number strictly more than `k` (i.e. `≥ k + 1`), and `g(k, k + 1) ≤ 3k + 1`. -/
theorem thomassen_conjecture_main {k : ℕ} (hk : 1 ≤ k) :
    (∀ {V : Type*} (G : SimpleGraph V),
      ((3 * k + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber →
      HasHighlyConnectedHighChromaticSubgraph G k (k + 1)) ∧
    thomassenG k (k + 1) ≤ 3 * k + 1 := by
  have hmax : max (k + 1 + 2 * k - 2) (3 * k + 1) = 3 * k + 1 := by omega
  constructor
  · intro V G hGchi
    refine exists_highlyConnectedHighChromaticSubgraph_of_chromaticNumber G hk (by omega) ?_
    rwa [hmax]
  · have h := (thomassen_bound_main hk (by omega : 2 ≤ k + 1)).2
    rwa [hmax] at h

end MainTheorem

end Papers.arxiv_2605_02543
