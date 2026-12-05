module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Aubian, Luis Kuffner,
   "(Claw, C_3)-free Digraphs with Unbounded Dichromatic Number", arXiv:2602.08736 (v1),
   https://arxiv.org/abs/2602.08736v1. Original paper copyright (c) 2026 Guillaume Aubian,
   Luis Kuffner, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import Papers.arxiv_2602_08736.RookGraphClawFree
public import Papers.arxiv_2602_08736.RookOrientation

/-!
# $(\text{Claw}, \vec{C}_3)$-Free Digraphs with Unbounded Dichromatic Number (`arXiv:2602.08736v1`)

This module establishes the main results of Guillaume Aubian and Luis Kuffner,
*(Claw, $\vec{C}_3$)-free Digraphs with Unbounded Dichromatic Number* (`arXiv:2602.08736v1`,
`main.tex`), proved under standard Lean axioms on the binary-bit
oriented $N \times N$ rook digraph `Papers.arxiv_2602_08736.rookOrientationDigraph N`:

1. **Absence of directed triangles ($\vec{C}_3$-freeness)**: For every $N \in \mathbb{N}$,
   `rookOrientationDigraph N` contains no cyclic triangle (`Digraph.IsCyclicTriangle`), contains no
   copy of `Digraph.cycTournamentFinThree` or `Digraph.directedCycle 3`, and admits no induced
   subdigraph isomorphic to either `Digraph.cycTournamentFinThree` or `Digraph.directedCycle 3`.
2. **Absence of induced oriented claws**: For every $N \in \mathbb{N}$ and every orientation $S$ of
   the claw $K_{1,3}$ (`completeBipartiteGraph (Fin 1) (Fin 3)`), `rookOrientationDigraph N`
   contains no induced subdigraph isomorphic to $S$.
3. **Unbounded dichromatic number**: For every $k \in \mathbb{N}$, there exists $N \ge 1$ such that
   `rookOrientationDigraph N` is not $k$-acyclically colorable (`¬ AcyclicColorable k`), hence
   satisfies $k < (\text{rookOrientationDigraph } N).\text{chromaticNumber}$ and
   $(k : \mathbb{N}_\infty) < (\text{rookOrientationDigraph } N).\text{echromaticNumber}$; in
   particular, the family $((\text{rookOrientationDigraph } N).\text{chromaticNumber})_{N \ge 1}$ is
   unbounded above (`¬ BddAbove`).
4. **Disproof of the Aboulker--Charbit--Naserasr conjecture**: Packaging all structural and
   chromatic properties simultaneously, for every $k \in \mathbb{N}$ there exists $N \ge 1$ such
   that `rookOrientationDigraph N` is an oriented graph orienting the claw-free rook graph
   `rookGraph (squareBoard N)`, excludes every orientation of $K_{1,3}$ as an induced subdigraph, is
   $\vec{C}_3$-free, and has dichromatic number strictly exceeding $k$.
5. **Linear upper bound and small-$N$ benchmarks**: Coloring each vertex by its column index shows
   that `rookOrientationDigraph N` is $N$-acyclically colorable (`chromaticNumber ≤ N`), with exact
   values `chromaticNumber = 0, 1, 2` at $N = 0, 1, 2$.

## Main declarations

- **$\vec{C}_3$-freeness**:
  `Papers.arxiv_2602_08736.not_exists_isCyclicTriangle_rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.isFree_cycTournamentFinThree_rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.isFree_directedCycle_three_rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.not_exists_induce_iso_cycTournamentFinThree_rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.not_exists_induce_iso_directedCycle_three_rookOrientationDigraph`.
- **Oriented claw-freeness**:
  `Papers.arxiv_2602_08736.exists_isOrientationOf_claw`,
  `Papers.arxiv_2602_08736.not_exists_induce_iso_orientedClaw_rookOrientationDigraph`.
- **Unbounded dichromatic number and combined counterexample**:
  `Papers.arxiv_2602_08736.exists_not_acyclicColorable_rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.exists_lt_chromaticNumber_rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.exists_lt_echromaticNumber_rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.not_bddAbove_chromaticNumber_rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.exists_clawFree_c3Free_oriented_lt_chromaticNumber`.
- **Upper bound and small-$N$ exact values**:
  `Papers.arxiv_2602_08736.acyclicColorable_rookOrientationDigraph_self`,
  `Papers.arxiv_2602_08736.chromaticNumber_rookOrientationDigraph_le`,
  `Papers.arxiv_2602_08736.chromaticNumber_rookOrientationDigraph_zero`,
  `Papers.arxiv_2602_08736.chromaticNumber_rookOrientationDigraph_one`,
  `Papers.arxiv_2602_08736.chromaticNumber_rookOrientationDigraph_two`.

## Source correspondence

- `main.tex` (`arXiv:2602.08736v1`):
  - Section 2, Proposition 1 (lines 50--55, "$D_N$ contains no $\vec{C}_3$"):
    `not_exists_isCyclicTriangle_rookOrientationDigraph`,
    `isFree_cycTournamentFinThree_rookOrientationDigraph`,
    `isFree_directedCycle_three_rookOrientationDigraph`,
    `not_exists_induce_iso_cycTournamentFinThree_rookOrientationDigraph`,
    `not_exists_induce_iso_directedCycle_three_rookOrientationDigraph`.
  - Section 1 (line 40) & Section 2 (line 48, $D_N$ avoids every orientation of $K_{1,3}$ as an
    induced subdigraph):
    `exists_isOrientationOf_claw`,
    `not_exists_induce_iso_orientedClaw_rookOrientationDigraph`.
  - Section 2, Theorem 1 (lines 69--75, "The family $(D_N)_{N \ge 1}$ has unbounded dichromatic
    number"):
    `exists_not_acyclicColorable_rookOrientationDigraph`,
    `exists_lt_chromaticNumber_rookOrientationDigraph`,
    `exists_lt_echromaticNumber_rookOrientationDigraph`,
    `not_bddAbove_chromaticNumber_rookOrientationDigraph`.
  - Abstract (lines 27--29) & Section 1 (lines 36--40, counterexample to the
    Aboulker--Charbit--Naserasr conjecture for $H = \vec{C}_3$ and oriented claws $S$):
    `exists_clawFree_c3Free_oriented_lt_chromaticNumber`.
  - Column-coloring upper bound $\vec{\chi}(D_N) \le N$ and exact small-$N$ values ($N = 0, 1, 2$):
    `acyclicColorable_rookOrientationDigraph_self`,
    `chromaticNumber_rookOrientationDigraph_le`,
    `chromaticNumber_rookOrientationDigraph_zero`,
    `chromaticNumber_rookOrientationDigraph_one`,
    `chromaticNumber_rookOrientationDigraph_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_08736

open Combinatorics.Chessboard

/-! ### 1. Absence of directed triangles ($\vec{C}_3$-freeness) -/

section TriangleFree

/-- For every `N : ℕ`, the oriented rook digraph `rookOrientationDigraph N` contains no cyclic
triangle `C : Set (squareBoard N)`. -/
theorem not_exists_isCyclicTriangle_rookOrientationDigraph (N : ℕ) :
    ¬ ∃ C : Set (squareBoard N), (rookOrientationDigraph N).IsCyclicTriangle C := by
  rintro ⟨C, hC⟩
  obtain ⟨u, v, w, -, -, -, -, huv, hvw, hwu⟩ := Digraph.isCyclicTriangle_iff.mp hC
  exact not_directed_triangle_rookOrientationDigraph huv hvw hwu

/-- For every `N : ℕ`, the oriented rook digraph `rookOrientationDigraph N` is free of copies of
the cyclic `3`-tournament `Digraph.cycTournamentFinThree`. -/
theorem isFree_cycTournamentFinThree_rookOrientationDigraph (N : ℕ) :
    Digraph.cycTournamentFinThree.IsFree (rookOrientationDigraph N) := by
  rw [Digraph.isFree_iff, Digraph.containsCopy_iff]
  rintro ⟨f⟩
  have h01 : (rookOrientationDigraph N).Adj (f 0) (f 1) :=
    f.map_adj ((Digraph.cycTournamentFinThree_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
  have h12 : (rookOrientationDigraph N).Adj (f 1) (f 2) :=
    f.map_adj ((Digraph.cycTournamentFinThree_adj 1 2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h20 : (rookOrientationDigraph N).Adj (f 2) (f 0) :=
    f.map_adj ((Digraph.cycTournamentFinThree_adj 2 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  exact not_directed_triangle_rookOrientationDigraph h01 h12 h20

/-- For every `N : ℕ`, the oriented rook digraph `rookOrientationDigraph N` is free of copies of
the directed `3`-cycle `Digraph.directedCycle 3`. -/
theorem isFree_directedCycle_three_rookOrientationDigraph (N : ℕ) :
    (Digraph.directedCycle 3).IsFree (rookOrientationDigraph N) := by
  rw [Digraph.isFree_iff, Digraph.containsCopy_iff]
  rintro ⟨f⟩
  have h01 : (rookOrientationDigraph N).Adj (f 0) (f 1) :=
    f.map_adj ((Digraph.directedCycle_adj (n := 3) 0 1).mpr rfl)
  have h12 : (rookOrientationDigraph N).Adj (f 1) (f 2) :=
    f.map_adj ((Digraph.directedCycle_adj (n := 3) 1 2).mpr rfl)
  have h20 : (rookOrientationDigraph N).Adj (f 2) (f 0) :=
    f.map_adj ((Digraph.directedCycle_adj (n := 3) 2 0).mpr rfl)
  exact not_directed_triangle_rookOrientationDigraph h01 h12 h20

/-- For every `N : ℕ`, `rookOrientationDigraph N` contains no induced subdigraph isomorphic to the
cyclic `3`-tournament `Digraph.cycTournamentFinThree`. -/
theorem not_exists_induce_iso_cycTournamentFinThree_rookOrientationDigraph (N : ℕ) :
    ¬ ∃ X : Set (squareBoard N),
      Nonempty (Digraph.cycTournamentFinThree.Iso ((rookOrientationDigraph N).induce X)) := by
  rintro ⟨X, ⟨φ⟩⟩
  exact (Digraph.isFree_iff.mp (isFree_cycTournamentFinThree_rookOrientationDigraph N))
    (Digraph.containsCopy_iff.mpr
      ⟨(Digraph.Copy.induce (rookOrientationDigraph N) X).comp (Digraph.Copy.ofIso φ)⟩)

/-- For every `N : ℕ`, `rookOrientationDigraph N` contains no induced subdigraph isomorphic to the
directed `3`-cycle `Digraph.directedCycle 3`. -/
theorem not_exists_induce_iso_directedCycle_three_rookOrientationDigraph (N : ℕ) :
    ¬ ∃ X : Set (squareBoard N),
      Nonempty ((Digraph.directedCycle 3).Iso ((rookOrientationDigraph N).induce X)) := by
  rintro ⟨X, ⟨φ⟩⟩
  exact (Digraph.isFree_iff.mp (isFree_directedCycle_three_rookOrientationDigraph N))
    (Digraph.containsCopy_iff.mpr
      ⟨(Digraph.Copy.induce (rookOrientationDigraph N) X).comp (Digraph.Copy.ofIso φ)⟩)

end TriangleFree

/-! ### 2. Oriented claw-freeness -/

section OrientedClawFree

/-- Non-vacuity witness: the claw `completeBipartiteGraph (Fin 1) (Fin 3)` admits an orientation. -/
theorem exists_isOrientationOf_claw :
    ∃ S : Digraph (Fin 1 ⊕ Fin 3),
      S.IsOrientationOf (completeBipartiteGraph (Fin 1) (Fin 3)) :=
  SimpleGraph.exists_isOrientationOf _

/-- For every `N : ℕ` and every orientation `S` of the claw
`completeBipartiteGraph (Fin 1) (Fin 3)`, the oriented rook digraph `rookOrientationDigraph N`
contains no induced subdigraph isomorphic to `S`. -/
theorem not_exists_induce_iso_orientedClaw_rookOrientationDigraph {N : ℕ}
    {S : Digraph (Fin 1 ⊕ Fin 3)}
    (hS : S.IsOrientationOf (completeBipartiteGraph (Fin 1) (Fin 3))) :
    ¬ ∃ X : Set (squareBoard N), Nonempty (S.Iso ((rookOrientationDigraph N).induce X)) :=
  not_exists_induce_iso_of_isClawFree
    (isClawFree_rookGraph_squareBoard N) (isOrientationOf_rookOrientationDigraph N) hS

end OrientedClawFree

/-! ### 3. Unbounded dichromatic number and combined counterexample -/

section UnboundedDichromaticNumber

private lemma isAcyclic_induce_of_subset {V : Type*} {D : Digraph V} {S T : Set V}
    (hsub : S ⊆ T) (hT : (D.induce T).IsAcyclic) : (D.induce S).IsAcyclic := by
  let ι : (D.induce S).Hom (D.induce T) :=
    ⟨fun u ↦ ⟨u.1, hsub u.2⟩, fun {u v} huv ↦ by
      have hadj : D.Adj u.1 v.1 := Digraph.induce_adj.mp huv
      exact Digraph.induce_adj.mpr hadj⟩
  exact ι.isAcyclic_of_codomain hT

/-- For every `k : ℕ`, there exists `N ≥ 1` such that `rookOrientationDigraph N` admits no acyclic
`k`-coloring: any `k`-coloring of `squareBoard N` has a monochromatic axis-parallel square whose
four corners induce a directed `4`-cycle. -/
theorem exists_not_acyclicColorable_rookOrientationDigraph (k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ¬ (rookOrientationDigraph N).AcyclicColorable k := by
  obtain ⟨N, hN, hsq⟩ := exists_monochromatic_axisParallelSquare_fin k
  refine ⟨N, hN, fun hcol ↦ ?_⟩
  obtain ⟨c, hc⟩ := Digraph.acyclicColorable_iff.mp hcol
  obtain ⟨x, y, t, i, hxy, hxty, hxyt, hxtyt, -, -, ht, hc00, hc10, hc01, hc11⟩ := hsq c
  obtain ⟨hx1, hx2, hy1, hy2⟩ := mem_squareBoard_iff.mp hxy
  obtain ⟨hxt1, hxt2, -, -⟩ := mem_squareBoard_iff.mp hxty
  obtain ⟨-, -, hyt1, hyt2⟩ := mem_squareBoard_iff.mp hxyt
  have hx : x ∈ Set.Icc (1 : ℤ) N := ⟨hx1, hx2⟩
  have hy : y ∈ Set.Icc (1 : ℤ) N := ⟨hy1, hy2⟩
  have hxt : x + t ∈ Set.Icc (1 : ℤ) N := ⟨hxt1, hxt2⟩
  have hyt : y + t ∈ Set.Icc (1 : ℤ) N := ⟨hyt1, hyt2⟩
  have h11_eq : (⟨(x + t, y + t), ⟨hxt, hyt⟩⟩ : squareBoard N) = ⟨(x + t, y + t), hxtyt⟩ := rfl
  let S4 : Set (squareBoard N) :=
    {⟨(x, y), ⟨hx, hy⟩⟩, ⟨(x, y + t), ⟨hx, hyt⟩⟩,
      ⟨(x + t, y + t), ⟨hxt, hyt⟩⟩, ⟨(x + t, y), ⟨hxt, hy⟩⟩}
  have hsub : S4 ⊆ c ⁻¹' {i} := by
    rintro u (rfl | rfl | rfl | rfl)
    · exact hc00
    · exact hc01
    · exact h11_eq ▸ hc11
    · exact hc10
  have hacyc : ((rookOrientationDigraph N).induce S4).IsAcyclic :=
    isAcyclic_induce_of_subset hsub (Digraph.isAcyclicColoring_iff.mp hc i)
  have hne : x ≠ x + t := by omega
  have habs : |x - (x + t)| = |y - (y + t)| := by
    have h1 : x - (x + t) = -t := by omega
    have h2 : y - (y + t) = -t := by omega
    rw [h1, h2]
  exact not_isAcyclic_induce_four_corners hx hy hxt hyt hne habs hacyc

/-- For every `k : ℕ`, there exists `N ≥ 1` such that the dichromatic number
`(rookOrientationDigraph N).chromaticNumber` strictly exceeds `k`. -/
theorem exists_lt_chromaticNumber_rookOrientationDigraph (k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ k < (rookOrientationDigraph N).chromaticNumber := by
  obtain ⟨N, hN, hnot⟩ := exists_not_acyclicColorable_rookOrientationDigraph k
  exact ⟨N, hN, not_le.mp (hnot ∘
    (Digraph.chromaticNumber_le_iff_acyclicColorable (isLoopless_rookOrientationDigraph N)).mp)⟩

/-- For every `k : ℕ`, there exists `N ≥ 1` such that the extended dichromatic number
`(rookOrientationDigraph N).echromaticNumber` strictly exceeds `(k : ℕ∞)`. -/
theorem exists_lt_echromaticNumber_rookOrientationDigraph (k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ (k : ℕ∞) < (rookOrientationDigraph N).echromaticNumber := by
  obtain ⟨N, hN, hnot⟩ := exists_not_acyclicColorable_rookOrientationDigraph k
  exact ⟨N, hN, not_le.mp (hnot ∘ Digraph.echromaticNumber_le_iff_acyclicColorable.mp)⟩

/-- The set of dichromatic numbers `(rookOrientationDigraph N).chromaticNumber` over all integers
`N ≥ 1` is not bounded above in `ℕ`. -/
theorem not_bddAbove_chromaticNumber_rookOrientationDigraph :
    ¬ BddAbove
      (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ (rookOrientationDigraph N.1).chromaticNumber) := by
  rintro ⟨k, hk⟩
  obtain ⟨N, hN, hlt⟩ := exists_lt_chromaticNumber_rookOrientationDigraph k
  exact hlt.not_ge (hk ⟨⟨N, hN⟩, rfl⟩)

/-- Combined `(Claw, C₃)`-free unbounded-dichromatic-number theorem: for every `k : ℕ`, there
exists `N ≥ 1` such that `rookOrientationDigraph N` is an oriented graph orienting the claw-free
rook graph `rookGraph (squareBoard N)`, excludes every orientation of `K_{1,3}` as an induced
subdigraph, is free of copies of both `Digraph.cycTournamentFinThree` and
`Digraph.directedCycle 3`, and satisfies `k < (rookOrientationDigraph N).chromaticNumber`. -/
theorem exists_clawFree_c3Free_oriented_lt_chromaticNumber (k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧
      (rookOrientationDigraph N).IsOriented ∧
      (rookOrientationDigraph N).IsOrientationOf (rookGraph (squareBoard N)) ∧
      (rookGraph (squareBoard N)).IsClawFree ∧
      (∀ S : Digraph (Fin 1 ⊕ Fin 3),
        S.IsOrientationOf (completeBipartiteGraph (Fin 1) (Fin 3)) →
        ¬ ∃ X : Set (squareBoard N), Nonempty (S.Iso ((rookOrientationDigraph N).induce X))) ∧
      Digraph.cycTournamentFinThree.IsFree (rookOrientationDigraph N) ∧
      (Digraph.directedCycle 3).IsFree (rookOrientationDigraph N) ∧
      k < (rookOrientationDigraph N).chromaticNumber := by
  obtain ⟨N, hN, hlt⟩ := exists_lt_chromaticNumber_rookOrientationDigraph k
  exact ⟨N, hN,
    isOriented_rookOrientationDigraph N,
    isOrientationOf_rookOrientationDigraph N,
    isClawFree_rookGraph_squareBoard N,
    fun _ hS ↦ not_exists_induce_iso_orientedClaw_rookOrientationDigraph hS,
    isFree_cycTournamentFinThree_rookOrientationDigraph N,
    isFree_directedCycle_three_rookOrientationDigraph N,
    hlt⟩

end UnboundedDichromaticNumber

/-! ### 4. Linear upper bound and small-$N$ benchmarks -/

section UpperBoundAndBenchmarks

/-- For every `N : ℕ`, coloring each board square `u : squareBoard N` by its column index in
`Fin N` yields an acyclic `N`-coloring of `rookOrientationDigraph N`. -/
theorem acyclicColorable_rookOrientationDigraph_self (N : ℕ) :
    (rookOrientationDigraph N).AcyclicColorable N := by
  let c : squareBoard N → Fin N := fun u ↦ (rookGraphSquareIso N u).1
  refine Digraph.acyclicColorable_iff.mpr ⟨c, Digraph.isAcyclicColoring_iff.mpr fun i ↦ ?_⟩
  have hsub : c ⁻¹' {i} ⊆ {u : squareBoard N | u.1.1 = (i : ℤ) + 1} := by
    intro u hu
    have hval : (c u).1 = i.1 := congrArg Fin.val hu
    dsimp only [c] at hval
    rw [rookGraphSquareIso_apply] at hval
    dsimp only at hval
    have hmem := mem_squareBoard_iff.mp u.2
    change u.1.1 = (i : ℤ) + 1
    omega
  exact isAcyclic_induce_of_subset hsub (isAcyclic_induce_fst_eq N ((i : ℤ) + 1))

/-- For every `N : ℕ`, the dichromatic number of `rookOrientationDigraph N` is at most `N`. -/
theorem chromaticNumber_rookOrientationDigraph_le (N : ℕ) :
    (rookOrientationDigraph N).chromaticNumber ≤ N :=
  (Digraph.chromaticNumber_le_iff_acyclicColorable (isLoopless_rookOrientationDigraph N)).mpr
    (acyclicColorable_rookOrientationDigraph_self N)

/-- On the empty `0 × 0` board, `(rookOrientationDigraph 0).chromaticNumber = 0`. -/
@[simp]
theorem chromaticNumber_rookOrientationDigraph_zero :
    (rookOrientationDigraph 0).chromaticNumber = 0 :=
  Nat.eq_zero_of_le_zero (chromaticNumber_rookOrientationDigraph_le 0)

/-- On the `1 × 1` board, `(rookOrientationDigraph 1).chromaticNumber = 1`. -/
@[simp]
theorem chromaticNumber_rookOrientationDigraph_one :
    (rookOrientationDigraph 1).chromaticNumber = 1 := by
  have hle : (rookOrientationDigraph 1).chromaticNumber ≤ 1 :=
    chromaticNumber_rookOrientationDigraph_le 1
  have hne0 : (rookOrientationDigraph 1).chromaticNumber ≠ 0 := by
    intro h0
    have hemp : IsEmpty (squareBoard 1) :=
      Digraph.acyclicColorable_zero_iff.mp <|
        (Digraph.chromaticNumber_le_iff_acyclicColorable
          (isLoopless_rookOrientationDigraph 1)).mp h0.le
    exact hemp.false ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
  omega

/-- On the `2 × 2` board, `(rookOrientationDigraph 2).chromaticNumber = 2`, since the four corners
`(1, 1), (1, 2), (2, 2), (2, 1)` form a directed `4`-cycle. -/
@[simp]
theorem chromaticNumber_rookOrientationDigraph_two :
    (rookOrientationDigraph 2).chromaticNumber = 2 := by
  have hle : (rookOrientationDigraph 2).chromaticNumber ≤ 2 :=
    chromaticNumber_rookOrientationDigraph_le 2
  have hnot1 : ¬ (rookOrientationDigraph 2).chromaticNumber ≤ 1 := by
    intro hle1
    have hacyc : (rookOrientationDigraph 2).IsAcyclic :=
      Digraph.acyclicColorable_one_iff.mp <|
        (Digraph.chromaticNumber_le_iff_acyclicColorable
          (isLoopless_rookOrientationDigraph 2)).mp hle1
    have h1 : (1 : ℤ) ∈ Set.Icc (1 : ℤ) (2 : ℕ) := ⟨by omega, by omega⟩
    have h2 : (2 : ℤ) ∈ Set.Icc (1 : ℤ) (2 : ℕ) := ⟨by omega, by omega⟩
    exact not_isAcyclic_induce_four_corners h1 h1 h2 h2 (by omega) rfl (hacyc.induce _)
  omega

end UpperBoundAndBenchmarks

end Papers.arxiv_2602_08736
