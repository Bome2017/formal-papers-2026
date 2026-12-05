module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "Maximum Forest Number of
   General Bipartite Graphs: Structural and Complexity Results", arXiv:2606.26761 (v1),
   https://arxiv.org/abs/2606.26761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26761.OreUpperBound
public import Papers.arxiv_2606_26761.OreSharpness

/-!
# Exact Closed-Form Maximum Forest Number of Ore-Type Bipartite Graphs

Combines the Ore-type upper bound (`Papers.arxiv_2606_26761.OreUpperBound`) and the explicit
extremal sharpness constructions (`Papers.arxiv_2606_26761.OreSharpness`) to establish the exact
closed-form maximum forest number theorem of Daniel Iľkovič, *Maximum Forest
Number of General Bipartite Graphs: Structural and Complexity Results* (`arXiv:2606.26761v1`),
under standard Lean axioms.

For every triple $(m, n, d)$ satisfying $2 \le m \le n$ and $2 \le d \le 2m$, the family
$\mathcal{B}_{m,n,d}$ (`Papers.arxiv_2606_26761.bipartiteOreFamily m n d`) of simple bipartite
graphs on $\mathrm{Fin}\,m \oplus \mathrm{Fin}\,n$ with Ore-type same-side degree sum
$\sigma_2(B) \ge d$ is nonempty, attains its maximum forest number at an explicit member
$B \in \mathcal{B}_{m,n,d}$, and satisfies
\[
  \max_{B \in \mathcal{B}_{m,n,d}} f(B) = \mathrm{maxForestNumOre}(m, n, d),
\]
equivalently characterized as a supremum (`sSup (forestNum '' bipartiteOreFamily m n d)`), as an
attained maximum (`∃ B ∈ bipartiteOreFamily m n d, forestNum B = maxForestNumOre m n d`), and
via `IsGreatest (forestNum '' bipartiteOreFamily m n d) (maxForestNumOre m n d)` as well as across
arbitrary finite vertex types equipped with a vertex-covering bipartition `G.IsBipartiteWith X Y`.

## Main declarations

- `Papers.arxiv_2606_26761.exists_mem_bipartiteOreFamily_forestNum_eq_maxForestNumOre`:
  attained-maximum form showing some `B ∈ bipartiteOreFamily m n d` satisfies
  `forestNum B = maxForestNumOre m n d`.
- `Papers.arxiv_2606_26761.isGreatest_forestNum_bipartiteOreFamily`: exact `IsGreatest` form of
  the main theorem over `forestNum '' bipartiteOreFamily m n d`.
- `Papers.arxiv_2606_26761.sSup_forestNum_bipartiteOreFamily`: exact closed-form `sSup` identity
  `sSup (forestNum '' bipartiteOreFamily m n d) = maxForestNumOre m n d`.
- `Papers.arxiv_2606_26761.maxForestNumOre_eq_iff`: universal-upper-bound-plus-attainment
  characterization of `maxForestNumOre m n d`.
- `Papers.arxiv_2606_26761.isGreatest_forestNum_isBipartiteWith_bipartiteOreSigma2`:
  type-polymorphic `IsGreatest` formulation over all finite simple graphs on `V` admitting a
  vertex-covering bipartition `(X, Y)` of sizes `(m, n)` with `d ≤ bipartiteOreSigma2 G X Y`.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2606.26761v1`), Section 3,
`\label{thm:main}` (lines 78–182).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_26761

open SimpleGraph

/-- **Attained Maximum Forest Number over $\mathcal{B}_{m,n,d}$**: for all `2 ≤ m ≤ n` and
`2 ≤ d ≤ 2 * m`, there exists a bipartite graph `B ∈ bipartiteOreFamily m n d` whose forest number
is equal to `maxForestNumOre m n d`. -/
theorem exists_mem_bipartiteOreFamily_forestNum_eq_maxForestNumOre {m n d : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hd2 : 2 ≤ d) (hdm : d ≤ 2 * m) :
    ∃ B ∈ bipartiteOreFamily m n d, forestNum B = maxForestNumOre m n d := by
  obtain ⟨B, hB, hge⟩ := exists_mem_bipartiteOreFamily_maxForestNumOre_le hm hmn hd2 hdm
  exact ⟨B, hB, le_antisymm (forestNum_le_maxForestNumOre hm hmn hd2 hdm hB) hge⟩

/-- **Exact Maximum Forest Number Theorem (`IsGreatest` form)**: for all `2 ≤ m ≤ n` and
`2 ≤ d ≤ 2 * m`, `maxForestNumOre m n d` is the greatest element of
`forestNum '' bipartiteOreFamily m n d`. -/
theorem isGreatest_forestNum_bipartiteOreFamily {m n d : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hd2 : 2 ≤ d) (hdm : d ≤ 2 * m) :
    IsGreatest (forestNum '' bipartiteOreFamily m n d) (maxForestNumOre m n d) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB, heq⟩ := exists_mem_bipartiteOreFamily_forestNum_eq_maxForestNumOre hm hmn hd2 hdm
    exact ⟨B, hB, heq⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact forestNum_le_maxForestNumOre hm hmn hd2 hdm hB

/-- **Exact Maximum Forest Number Theorem (`sSup` form)**: for all `2 ≤ m ≤ n` and `2 ≤ d ≤ 2 * m`,
`sSup (forestNum '' bipartiteOreFamily m n d) = maxForestNumOre m n d`. -/
theorem sSup_forestNum_bipartiteOreFamily {m n d : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hd2 : 2 ≤ d) (hdm : d ≤ 2 * m) :
    sSup (forestNum '' bipartiteOreFamily m n d) = maxForestNumOre m n d := by
  refine le_antisymm (sSup_forestNum_bipartiteOreFamily_le hm hmn hd2 hdm) ?_
  obtain ⟨B, hB, heq⟩ := exists_mem_bipartiteOreFamily_forestNum_eq_maxForestNumOre hm hmn hd2 hdm
  have hbdd : BddAbove (forestNum '' bipartiteOreFamily m n d) :=
    ⟨m + n, by rintro _ ⟨B', _, rfl⟩; simpa using forestNum_le_card B'⟩
  exact heq ▸ le_csSup hbdd ⟨B, hB, rfl⟩

/-- Characterization of the exact closed-form value `k = maxForestNumOre m n d` as the unique
integer bounded above all `B ∈ bipartiteOreFamily m n d` and attained on the family. -/
theorem maxForestNumOre_eq_iff {m n d k : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hd2 : 2 ≤ d) (hdm : d ≤ 2 * m) :
    maxForestNumOre m n d = k ↔
      (∀ B ∈ bipartiteOreFamily m n d, forestNum B ≤ k) ∧
        ∃ B ∈ bipartiteOreFamily m n d, forestNum B = k := by
  constructor
  · rintro rfl
    exact ⟨fun B hB ↦ forestNum_le_maxForestNumOre hm hmn hd2 hdm hB,
      exists_mem_bipartiteOreFamily_forestNum_eq_maxForestNumOre hm hmn hd2 hdm⟩
  · rintro ⟨hub, B, hB, rfl⟩
    exact le_antisymm
      (by
        obtain ⟨B₀, hB₀, heq₀⟩ :=
          exists_mem_bipartiteOreFamily_forestNum_eq_maxForestNumOre hm hmn hd2 hdm
        exact heq₀ ▸ hub B₀ hB₀)
      (forestNum_le_maxForestNumOre hm hmn hd2 hdm hB)

/-- Type-polymorphic `IsGreatest` formulation over any finite vertex type `V` of cardinality
`m + n`: `maxForestNumOre m n d` is the greatest forest number among all simple graphs `G` on `V`
admitting a vertex-covering bipartition `(X, Y)` of sizes `(m, n)` with
`d ≤ bipartiteOreSigma2 G X Y`. -/
theorem isGreatest_forestNum_isBipartiteWith_bipartiteOreSigma2
    {V : Type*} [Finite V] {m n d : ℕ} (hcard : Nat.card V = m + n)
    (hm : 2 ≤ m) (hmn : m ≤ n) (hd2 : 2 ≤ d) (hdm : d ≤ 2 * m) :
    IsGreatest
      {s : ℕ | ∃ (G : SimpleGraph V) (X Y : Set V),
        G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧
          X.ncard = m ∧ Y.ncard = n ∧ d ≤ bipartiteOreSigma2 G X Y ∧ forestNum G = s}
      (maxForestNumOre m n d) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨B, ⟨hB_bip, hB_sig⟩, hB_eq⟩ :=
      exists_mem_bipartiteOreFamily_forestNum_eq_maxForestNumOre hm hmn hd2 hdm
    let e : V ≃ Fin m ⊕ Fin n :=
      (Finite.equivFinOfCardEq hcard).trans finSumFinEquiv.symm
    let G : SimpleGraph V := B.comap e
    let f : G ≃g B := ⟨e, Iff.rfl⟩
    let X : Set V := f ⁻¹' Set.range Sum.inl
    let Y : Set V := f ⁻¹' Set.range Sum.inr
    have hG_bip : G.IsBipartiteWith X Y :=
      ⟨hB_bip.disjoint.preimage f, fun _ _ hadj ↦ hB_bip.mem_of_adj (f.map_adj_iff.mpr hadj)⟩
    have hcov : X ∪ Y = Set.univ := by
      ext v; simp only [X, Y, Set.mem_union, Set.mem_preimage, Set.mem_range, Set.mem_univ,
        iff_true]
      rcases f v with i | j
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    have hX : X.ncard = m := by
      change (e ⁻¹' Set.range Sum.inl).ncard = m
      rw [← Equiv.image_symm_eq_preimage, Set.ncard_image_of_injective _ e.symm.injective,
        Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
    have hY : Y.ncard = n := by
      change (e ⁻¹' Set.range Sum.inr).ncard = n
      rw [← Equiv.image_symm_eq_preimage, Set.ncard_image_of_injective _ e.symm.injective,
        Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
    have hsig : d ≤ bipartiteOreSigma2 G X Y := by
      dsimp only [X, Y]; rw [Iso.bipartiteOreSigma2_preimage f]; exact hB_sig
    exact ⟨G, X, Y, hG_bip, hcov, hX, hY, hsig, (Iso.forestNum_eq f).trans hB_eq⟩
  · rintro _ ⟨G, X, Y, hB, hcov, hX, hY, hsig, rfl⟩
    exact IsBipartiteWith.forestNum_le_maxForestNumOre hB hcov hX hY hm hmn hd2 hdm hsig

end Papers.arxiv_2606_26761
