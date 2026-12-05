module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prateek R. Srivastava, "A Ten-Vertex
   Counterexample to a Conjecture on Unstable Graphs", arXiv:2608.15281,
   https://arxiv.org/abs/2608.15281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15281.CycleEnumeration
public import Papers.arxiv_2608_15281.Instability

/-!
# Main Counterexample Theorem and Refutation of Mizzi's Cycle-Pair Conjecture

Completes the proof of the main theorem of `arXiv:2608.15281`:

1. Exact characterization of contained cycle lengths in `tenVertexGraph` (`k = 5 ∨ k = 6`).
2. Case analysis over odd `k ≥ 3` matching the paper's proof:
   - `k = 3`: `tenVertexGraph` contains no `C_3` (`not_hasCycleOfLength_tenVertexGraph_three`);
   - `k = 5`: `tenVertexGraph` contains no `C_{10}` (`not_hasCycleOfLength_tenVertexGraph_ten`);
   - `k ≥ 7`: `2 * k > 10 = |V(tenVertexGraph)|`, so `tenVertexGraph` contains no `C_{2k}`
     (`not_hasCycleOfLength_tenVertexGraph_two_mul_of_seven_le`).
3. Proof of the main theorem on both `tenVertexGraph : SimpleGraph (Fin 10)` and the `1`-based
   graph `tenVertexGraphIcc : SimpleGraph (Finset.Icc (1 : ℕ) 10)`, in both `HasCycleOfLength`
   form and direct `SimpleGraph.cycleGraph` subgraph-containment form.
4. Universe-polymorphic refutation of Mizzi's cycle-pair assertion for finite nontrivially unstable
   graphs, alongside a positive non-vacuity benchmark showing `HasOddCycleAndDouble` holds on `K_6`.

## Main declarations

- `Papers.arxiv_2608_15281.hasCycleOfLength_tenVertexGraph_five`,
  `Papers.arxiv_2608_15281.hasCycleOfLength_tenVertexGraph_six`,
  `Papers.arxiv_2608_15281.hasCycleOfLength_tenVertexGraph_iff`,
  `Papers.arxiv_2608_15281.hasCycleOfLength_tenVertexGraphIcc_iff`
- `Papers.arxiv_2608_15281.not_hasCycleOfLength_tenVertexGraph_three`,
  `Papers.arxiv_2608_15281.not_hasCycleOfLength_tenVertexGraph_ten`,
  `Papers.arxiv_2608_15281.not_hasCycleOfLength_tenVertexGraph_two_mul_of_seven_le`,
  `Papers.arxiv_2608_15281.not_hasOddCycleAndDouble_tenVertexGraph`,
  `Papers.arxiv_2608_15281.not_hasOddCycleAndDouble_tenVertexGraphIcc`
- `Papers.arxiv_2608_15281.tenVertexGraph_main`,
  `Papers.arxiv_2608_15281.tenVertexGraph_main_cycleGraph`,
  `Papers.arxiv_2608_15281.tenVertexGraphIcc_main`,
  `Papers.arxiv_2608_15281.tenVertexGraphIcc_main_cycleGraph`
- `Papers.arxiv_2608_15281.exists_fin_isNontriviallyUnstable_not_hasOddCycleAndDouble`,
  `Papers.arxiv_2608_15281.not_forall_isNontriviallyUnstable_hasOddCycleAndDouble`,
  `Papers.arxiv_2608_15281.hasOddCycleAndDouble_completeGraph_fin_six`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15281`):
- Section 1, lines 50–63: Mizzi's conjecture and `\ref{thm:main}` (`\eqref{eq:edges}`).
- Section 2, lines 110–112: final odd-`k` case split (`k = 3`, `k = 5`, and odd `k ≥ 7`) proving
  `\ref{thm:main}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15281

open Finset Function SimpleGraph

universe u

/-! ### 1. Exact Cycle-Length Spectrum of the Ten-Vertex Graph -/

/-- `tenVertexGraph` contains a simple cycle of length `5`. -/
theorem hasCycleOfLength_tenVertexGraph_five : HasCycleOfLength tenVertexGraph 5 :=
  hasCycleOfLength_iff_exists_simpleCycle.mpr ⟨thetaCycle13, length_thetaCycle13⟩

/-- `tenVertexGraph` contains a simple cycle of length `6`. -/
theorem hasCycleOfLength_tenVertexGraph_six : HasCycleOfLength tenVertexGraph 6 :=
  hasCycleOfLength_iff_exists_simpleCycle.mpr ⟨thetaCycle12, length_thetaCycle12⟩

/-- `tenVertexGraph` contains a simple cycle of length `k` if and only if `k = 5` or `k = 6`. -/
theorem hasCycleOfLength_tenVertexGraph_iff (k : ℕ) :
    HasCycleOfLength tenVertexGraph k ↔ k = 5 ∨ k = 6 := by
  constructor
  · intro hk
    obtain ⟨γ, rfl⟩ := hasCycleOfLength_iff_exists_simpleCycle.mp hk
    exact simpleCycle_length_eq_five_or_six γ
  · rintro (rfl | rfl)
    · exact hasCycleOfLength_tenVertexGraph_five
    · exact hasCycleOfLength_tenVertexGraph_six

/-- `tenVertexGraphIcc` on `{1, ..., 10}` contains a simple cycle of length `k` if and only if
`k = 5` or `k = 6`. -/
theorem hasCycleOfLength_tenVertexGraphIcc_iff (k : ℕ) :
    HasCycleOfLength tenVertexGraphIcc k ↔ k = 5 ∨ k = 6 :=
  (hasCycleOfLength_iff_of_iso tenVertexGraphIsoIcc).symm.trans
    (hasCycleOfLength_tenVertexGraph_iff k)

/-! ### 2. Odd-`k` Case Analysis (`k = 3`, `k = 5`, `k ≥ 7`) -/

/-- Case `k = 3`: `tenVertexGraph` contains no triangle `C_3`. -/
theorem not_hasCycleOfLength_tenVertexGraph_three : ¬ HasCycleOfLength tenVertexGraph 3 := by
  rw [hasCycleOfLength_tenVertexGraph_iff]
  omega

/-- Case `k = 5`: `tenVertexGraph` contains no Hamiltonian cycle `C_{10}`. -/
theorem not_hasCycleOfLength_tenVertexGraph_ten : ¬ HasCycleOfLength tenVertexGraph 10 := by
  rw [hasCycleOfLength_tenVertexGraph_iff]
  omega

/-- Case `k ≥ 7`: `C_{2k}` has `2k > 10` vertices, so `tenVertexGraph` cannot contain `C_{2k}`. -/
theorem not_hasCycleOfLength_tenVertexGraph_two_mul_of_seven_le {k : ℕ} (hk : 7 ≤ k) :
    ¬ HasCycleOfLength tenVertexGraph (2 * k) := by
  intro h2k
  have hle : 2 * k ≤ Fintype.card (Fin 10) := h2k.card_le
  rw [Fintype.card_fin] at hle
  omega

/-- There is no odd `k` for which `tenVertexGraph` contains both `C_k` and `C_{2k}`. -/
theorem not_hasOddCycleAndDouble_tenVertexGraph : ¬ HasOddCycleAndDouble tenVertexGraph := by
  rw [hasOddCycleAndDouble_iff]
  rintro ⟨k, hodd, hk, h2k⟩
  have h3 : 3 ≤ k := (hasCycleOfLength_iff.mp hk).1
  obtain ⟨m, rfl⟩ := hodd
  have hmcases : m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
  rcases hmcases with rfl | rfl | hm3
  · exact not_hasCycleOfLength_tenVertexGraph_three hk
  · exact not_hasCycleOfLength_tenVertexGraph_ten h2k
  · exact not_hasCycleOfLength_tenVertexGraph_two_mul_of_seven_le (by omega) h2k

/-- There is no odd `k` for which `tenVertexGraphIcc` on `{1, ..., 10}` contains both `C_k` and
`C_{2k}`. -/
theorem not_hasOddCycleAndDouble_tenVertexGraphIcc : ¬ HasOddCycleAndDouble tenVertexGraphIcc :=
  fun h ↦ not_hasOddCycleAndDouble_tenVertexGraph
    ((hasOddCycleAndDouble_iff_of_iso tenVertexGraphIsoIcc).mpr h)

/-! ### 3. Main Counterexample Theorem -/

/-- Main theorem on `Fin 10`: `tenVertexGraph` is connected and nontrivially unstable, yet there is
no odd `k` for which `tenVertexGraph` contains both `C_k` and `C_{2k}`. -/
theorem tenVertexGraph_main :
    tenVertexGraph.Connected ∧
      IsNontriviallyUnstable tenVertexGraph ∧
      ¬ ∃ k : ℕ, Odd k ∧ HasCycleOfLength tenVertexGraph k ∧
        HasCycleOfLength tenVertexGraph (2 * k) :=
  ⟨connected_tenVertexGraph, isNontriviallyUnstable_tenVertexGraph,
    fun h ↦ not_hasOddCycleAndDouble_tenVertexGraph (hasOddCycleAndDouble_iff.mpr h)⟩

/-- Main theorem on `Fin 10` stated directly in terms of `SimpleGraph.IsStable`,
`SimpleGraph.IsBipartite`, `SimpleGraph.IsTwinFree`, and `SimpleGraph.cycleGraph` subgraph
containment. -/
theorem tenVertexGraph_main_cycleGraph :
    tenVertexGraph.Connected ∧
      ¬ tenVertexGraph.IsStable ∧
      ¬ tenVertexGraph.IsBipartite ∧
      tenVertexGraph.IsTwinFree ∧
      ¬ ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧
        cycleGraph k ⊑ tenVertexGraph ∧ cycleGraph (2 * k) ⊑ tenVertexGraph := by
  refine ⟨connected_tenVertexGraph, not_isStable_tenVertexGraph, not_isBipartite_tenVertexGraph,
    isTwinFree_tenVertexGraph, ?_⟩
  rintro ⟨k, hodd, hk3, hck, hc2k⟩
  exact not_hasOddCycleAndDouble_tenVertexGraph
    (hasOddCycleAndDouble_iff.mpr
      ⟨k, hodd, hasCycleOfLength_iff.mpr ⟨hk3, hck⟩,
        hasCycleOfLength_iff.mpr ⟨by omega, hc2k⟩⟩)

/-- Main theorem on the `1`-based vertex set `Finset.Icc (1 : ℕ) 10` (`{1, ..., 10}`):
`tenVertexGraphIcc` is connected and nontrivially unstable, yet there is no odd `k` for which
`tenVertexGraphIcc` contains both `C_k` and `C_{2k}`. -/
theorem tenVertexGraphIcc_main :
    tenVertexGraphIcc.Connected ∧
      IsNontriviallyUnstable tenVertexGraphIcc ∧
      ¬ ∃ k : ℕ, Odd k ∧ HasCycleOfLength tenVertexGraphIcc k ∧
        HasCycleOfLength tenVertexGraphIcc (2 * k) :=
  ⟨connected_tenVertexGraphIcc, isNontriviallyUnstable_tenVertexGraphIcc,
    fun h ↦ not_hasOddCycleAndDouble_tenVertexGraphIcc (hasOddCycleAndDouble_iff.mpr h)⟩

/-- Main theorem on `{1, ..., 10}` stated directly in terms of `SimpleGraph.IsStable`,
`SimpleGraph.IsBipartite`, `SimpleGraph.IsTwinFree`, and `SimpleGraph.cycleGraph` subgraph
containment. -/
theorem tenVertexGraphIcc_main_cycleGraph :
    tenVertexGraphIcc.Connected ∧
      ¬ tenVertexGraphIcc.IsStable ∧
      ¬ tenVertexGraphIcc.IsBipartite ∧
      tenVertexGraphIcc.IsTwinFree ∧
      ¬ ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧
        cycleGraph k ⊑ tenVertexGraphIcc ∧ cycleGraph (2 * k) ⊑ tenVertexGraphIcc := by
  have hnu := isNontriviallyUnstable_iff.mp isNontriviallyUnstable_tenVertexGraphIcc
  refine ⟨connected_tenVertexGraphIcc, hnu.1, hnu.2.2.1, hnu.2.2.2, ?_⟩
  rintro ⟨k, hodd, hk3, hck, hc2k⟩
  exact not_hasOddCycleAndDouble_tenVertexGraphIcc
    (hasOddCycleAndDouble_iff.mpr
      ⟨k, hodd, hasCycleOfLength_iff.mpr ⟨hk3, hck⟩,
        hasCycleOfLength_iff.mpr ⟨by omega, hc2k⟩⟩)

/-! ### 4. Refutation of Mizzi's Cycle-Pair Assertion and Non-Vacuity Benchmarks -/

/-- Existence of a finite nontrivially unstable simple graph on `Fin n` (specifically `n = 10`)
with no odd `k` for which both `C_k` and `C_{2k}` are subgraphs. -/
theorem exists_fin_isNontriviallyUnstable_not_hasOddCycleAndDouble :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsNontriviallyUnstable G ∧ ¬ HasOddCycleAndDouble G :=
  ⟨10, tenVertexGraph, isNontriviallyUnstable_tenVertexGraph,
    not_hasOddCycleAndDouble_tenVertexGraph⟩

private def tenVertexGraphUlift : SimpleGraph (ULift.{u} (Fin 10)) :=
  tenVertexGraph.comap Equiv.ulift

private def tenVertexGraphUliftIso : tenVertexGraphUlift.{u} ≃g tenVertexGraph where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

/-- Universe-polymorphic refutation of Mizzi's cycle-pair assertion: it is false that every finite
nontrivially unstable simple graph contains `C_k` and `C_{2k}` for some odd `k`. -/
theorem not_forall_isNontriviallyUnstable_hasOddCycleAndDouble :
    ¬ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      IsNontriviallyUnstable G → HasOddCycleAndDouble G := by
  intro hall
  have hnu : IsNontriviallyUnstable tenVertexGraphUlift.{u} :=
    (isNontriviallyUnstable_iff_of_iso tenVertexGraphUliftIso.{u}).mpr
      isNontriviallyUnstable_tenVertexGraph
  have hodd : HasOddCycleAndDouble tenVertexGraphUlift.{u} :=
    hall (ULift.{u} (Fin 10)) tenVertexGraphUlift.{u} hnu
  exact not_hasOddCycleAndDouble_tenVertexGraph
    ((hasOddCycleAndDouble_iff_of_iso tenVertexGraphUliftIso.{u}).mp hodd)

private lemma cycleGraph_isContained_completeGraph {m n : ℕ} (hmn : m ≤ n) :
    cycleGraph m ⊑ completeGraph (Fin n) := by
  refine ⟨{
    toHom := {
      toFun := Fin.castLE hmn
      map_rel' := fun hadj ↦ (Fin.castLE_injective hmn).ne hadj.ne
    }
    injective' := Fin.castLE_injective hmn
  }⟩

/-- Positive non-vacuity benchmark: the complete graph `K_6` satisfies `HasOddCycleAndDouble`
(witnessed by `k = 3`, containing both `C_3` and `C_6`). -/
theorem hasOddCycleAndDouble_completeGraph_fin_six :
    HasOddCycleAndDouble (completeGraph (Fin 6)) :=
  hasOddCycleAndDouble_iff.mpr
    ⟨3, by decide,
      hasCycleOfLength_iff.mpr ⟨by omega, cycleGraph_isContained_completeGraph (by omega)⟩,
      hasCycleOfLength_iff.mpr ⟨by omega, cycleGraph_isContained_completeGraph (by omega)⟩⟩

end Papers.arxiv_2608_15281
