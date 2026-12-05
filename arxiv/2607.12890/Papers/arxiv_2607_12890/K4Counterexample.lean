module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Lozano, Shahla Nasserasr, Thomas
   Wall, "Claw-free cubic graphs and zero forcing", arXiv:2607.12890v1,
   https://arxiv.org/abs/2607.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12890.QuestionOneNoBracelet

/-!
# Counterexample Witnesses on $K_4$ (`arXiv:2607.12890v1`)

Concrete counterexample theorems showing that the complete graph
$K_4 = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 4))$ is a connected, claw-free, cubic,
diamond-free graph that violates the unguarded literal statements of:
- Section 1, line 118 (unique partition of $V(G)$ into triangle and diamond units),
- Section 1, line 336 ($Z(G) \le \alpha(G) + 1$),
- Lemma 2.3 (`\label{triangleonly}`, line 550: $\alpha(G) = n / 3 = T$).

Excluding $G \cong K_4$ repairs all three statements cleanly (see `UnitPartition.lean`,
`DiamondFreeTwelve.lean`, and `QuestionOneMain.lean`).

## Main declarations

- `top_fin4_connected`, `top_fin4_isClawFree`, `top_fin4_isRegularOfDegree_three`,
  `top_fin4_isDiamondFree`: $K_4$ satisfies all standing and local hypotheses.
- `top_fin4_triangleUnitCount`: `triangleUnitCount (⊤ : SimpleGraph (Fin 4)) = 4`.
- `top_fin4_not_indepNum_mul_three_eq_card`, `top_fin4_indepNum_ne_triangleUnitCount`:
  counterexamples to literal Lemma 2.3 (`\label{triangleonly}`, line 550) without $G \not\cong K_4$.
- `top_fin4_not_zeroForcingNumber_le_indepNum_add_one`: counterexample to literal Section 1,
  line 336 ($Z(G) \le \alpha(G) + 1$) without $G \not\cong K_4$.
- `top_fin4_not_unit_partition`: counterexample to literal Section 1, line 118 (partition into
  triangle/diamond units) without $G \not\cong K_4$.

## Formalization Notes

See `Papers/arxiv_2607_12890/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

section K4Counterexample

/-- The complete graph $K_4$ is connected. -/
theorem top_fin4_connected : (⊤ : SimpleGraph (Fin 4)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases h : u = v
  · subst h; exact Reachable.refl u
  · exact Adj.reachable h

/-- The complete graph $K_4$ is claw-free (no three vertices form an independent set). -/
theorem top_fin4_isClawFree : (⊤ : SimpleGraph (Fin 4)).IsClawFree := by
  intro v s _ ⟨hind, hcard⟩
  obtain ⟨a, b, _, hab, _, _, rfl⟩ := Finset.card_eq_three.mp hcard
  exact hind (by simp) (by simp) hab hab

/-- The complete graph $K_4$ is cubic (`3`-regular). -/
theorem top_fin4_isRegularOfDegree_three :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
  fin_cases v <;> decide

/-- The complete graph $K_4$ is diamond-free (every induced subgraph is complete, whereas
`diamondGraph` has non-adjacent vertices `0` and `3`). -/
theorem top_fin4_isDiamondFree : IsDiamondFree (⊤ : SimpleGraph (Fin 4)) := by
  rw [isDiamondFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hne : f 0 ≠ f 3 := fun h ↦ absurd (f.injective h) (by decide)
  have hadj : SimpleGraph.diamondGraph.Adj 0 3 := f.map_adj_iff.mp hne
  exact absurd hadj (by decide)

/-- The complete graph $K_4$ has no diamond units. -/
theorem top_fin4_not_isDiamondUnit (d : Finset (Fin 4)) :
    ¬ IsDiamondUnit (⊤ : SimpleGraph (Fin 4)) d :=
  not_isDiamondUnit_of_isDiamondFree top_fin4_isDiamondFree d

/-- Every `3`-subset of $K_4$ is a triangle unit, so `triangleUnitCount K₄ = 4`. -/
theorem top_fin4_triangleUnitCount :
    triangleUnitCount (⊤ : SimpleGraph (Fin 4)) = 4 := by
  classical
  have htri : triangleUnits (⊤ : SimpleGraph (Fin 4)) = Finset.powersetCard 3 Finset.univ := by
    ext s
    rw [mem_triangleUnits_iff, isTriangleUnit_iff, Finset.mem_powersetCard]
    refine ⟨fun ⟨hs, _⟩ ↦ ⟨Finset.subset_univ s, hs.card_eq⟩, fun ⟨_, hc⟩ ↦ ⟨⟨?_, hc⟩, ?_⟩⟩
    · intro x _ y _ hxy; exact hxy
    · intro d hd _; exact top_fin4_not_isDiamondUnit d hd
  rw [triangleUnitCount_def, htri, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

/-- Counterexample to literal Lemma 2.3 (`\label{triangleonly}`, line 550) without
$G \not\cong K_4$: $K_4$ is connected, claw-free, cubic, and diamond-free on $4$ vertices, yet
$3 \cdot \alpha(K_4) = 3 \ne 4 = |V(K_4)|$. -/
theorem top_fin4_not_indepNum_mul_three_eq_card :
    3 * (⊤ : SimpleGraph (Fin 4)).indepNum ≠ Fintype.card (Fin 4) := by
  rw [top_fin4_indepNum, Fintype.card_fin]
  decide

/-- Counterexample to the triangle-unit equality in literal Lemma 2.3 (`\label{triangleonly}`,
line 550) without $G \not\cong K_4$: $\alpha(K_4) = 1 \ne 4 = T(K_4)$. -/
theorem top_fin4_indepNum_ne_triangleUnitCount :
    (⊤ : SimpleGraph (Fin 4)).indepNum ≠ triangleUnitCount (⊤ : SimpleGraph (Fin 4)) := by
  rw [top_fin4_indepNum, top_fin4_triangleUnitCount]
  decide

/-- Counterexample to the literal Davila–Henning bound in Section 1 (line 336) without
$G \not\cong K_4$: $K_4$ is connected, claw-free, and cubic, yet
$Z(K_4) = 3 > 2 = \alpha(K_4) + 1$. -/
theorem top_fin4_not_zeroForcingNumber_le_indepNum_add_one :
    ¬ (⊤ : SimpleGraph (Fin 4)).zeroForcingNumber ≤ (⊤ : SimpleGraph (Fin 4)).indepNum + 1 := by
  rw [top_fin4_zeroForcingNumber, top_fin4_indepNum]
  decide

/-- Counterexample to the literal Henning–Löwenstein unit-partition claim in Section 1 (line 118)
without $G \not\cong K_4$: $V(K_4)$ cannot be partitioned into pairwise disjoint triangle or
diamond units (every unit is a `3`-clique, whereas $3 \nmid 4$). -/
theorem top_fin4_not_unit_partition :
    ¬ ∃ P : Finset (Finset (Fin 4)),
        (∀ s ∈ P, IsTriangleUnit (⊤ : SimpleGraph (Fin 4)) s ∨
          IsDiamondUnit (⊤ : SimpleGraph (Fin 4)) s) ∧
        (P : Set (Finset (Fin 4))).PairwiseDisjoint id ∧
        P.biUnion id = Finset.univ := by
  rintro ⟨P, hunit, hdisj, hcov⟩
  have hcard : (P.biUnion id).card = ∑ s ∈ P, s.card := Finset.card_biUnion hdisj
  have hsum : ∑ s ∈ P, s.card = 3 * P.card := by
    have hall : ∀ s ∈ P, s.card = 3 := fun s hs ↦ by
      rcases hunit s hs with htri | hdiam
      · exact htri.card_eq
      · exact absurd hdiam (top_fin4_not_isDiamondUnit s)
    rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hcov, Finset.card_univ, Fintype.card_fin, hsum] at hcard
  omega

end K4Counterexample

end Papers.arxiv_2607_12890
