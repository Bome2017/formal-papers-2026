module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Guo, Mark Jerrum, "Approximate
   counting of vertices of 0/1 polytopes: a stronger hardness result", arXiv:2608.22290,
   https://arxiv.org/abs/2608.22290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22290.PolytopeReduction

/-!
# Variant Reduction from `#Ret(H_4)` to `#Vertices of a 0/1 Polytope` (Lemma 3)

Formalizes the retraction counting problem `#Ret(H_4)` with singleton-or-full vertex lists
$|S_v| \in \{1, |V(H_4)|\}$ (`arXiv:2608.22290`, Section 2, pp. 4–5) and proves **Lemma 3**:
`#Ret(H_4)` reduces parsimoniously (and hence via an
`AP`-reduction) to `#Vertices of a 0/1 Polytope`.
-/

public section

namespace Papers.arxiv_2608_22290

open Cslib.Complexity PaperLib PaperLib.Computability Turing.MultiTapeTM

/-- Paper's set-family formulation of a `#Ret(H_4)` constraint system $\mathbf{S} = \{S_v \subseteq
V(H_4) : v \in V(G)\}$ satisfying $|S_v| \in \{1, |V(H_4)|\}$ (`arXiv:2608.22290`, Section 2,
p. 4). -/
def IsSingletonOrFullListFamily (G : Graph)
    (S : {v // v ∈ G.vertices} → Finset H4Vertex) : Prop :=
  ∀ v, (S v).card = 1 ∨ (S v).card = Fintype.card H4Vertex

/-- Convert an `Option H4Vertex` pin to a `Finset H4Vertex` of cardinality `1` or `|V(H_4)| = 4`. -/
def pinOptionToFinset : Option H4Vertex → Finset H4Vertex
  | none => Finset.univ
  | some c => {c}

/-- Every `PinnedGraph H4Vertex` induces a valid singleton-or-full list family `S_v` whose list
homomorphism count equals `h4Graph.retCount I`. -/
theorem retCount_eq_card_listHom (I : PinnedGraph H4Vertex) :
    let S : {v // v ∈ I.graph.vertices} → Finset H4Vertex :=
      fun v => pinOptionToFinset (I.pinAt (I.graph.vertexEquiv.symm v))
    IsSingletonOrFullListFamily I.graph S ∧
      h4Graph.retCount I =
        Nat.card {σ : {v // v ∈ I.graph.vertices} → H4Vertex //
          (∀ u v, I.graph.induced.Adj u v → h4Graph.Adj (σ u) (σ v)) ∧
          ∀ v, σ v ∈ S v} := by
  intro S
  refine ⟨fun v => ?_, ?_⟩
  · dsimp only [S, pinOptionToFinset]
    cases I.pinAt (I.graph.vertexEquiv.symm v) with
    | none => right; exact Finset.card_univ
    | some c => left; exact Finset.card_singleton c
  · refine h4Graph.retCount_eq_natCard_of_iff I fun σ => and_congr_right fun _ => ?_
    constructor
    · intro hpin v
      dsimp only [S, pinOptionToFinset]
      cases hp : I.pinAt (I.graph.vertexEquiv.symm v) with
      | none => exact Finset.mem_univ _
      | some c =>
        have h := hpin (I.graph.vertexEquiv.symm v) c hp
        rw [Equiv.apply_symm_apply] at h
        exact Finset.mem_singleton.2 h
    · intro hS i c hpi
      have hv := hS (I.graph.vertexEquiv i)
      dsimp only [S, pinOptionToFinset] at hv
      rw [Equiv.symm_apply_apply, hpi] at hv
      exact Finset.mem_singleton.1 hv

/-- **Deterministic parsimonious reduction from `#Ret(H_4)` to `#Vertices of a 0/1 Polytope`**
(`arXiv:2608.22290`, proof of Lemma 3). -/
theorem ret_h4_parsimoniousReducible :
    PromiseParsimoniousReducible (encPinnedGraph encH4Vertex) encZeroOnePolytopeInput
      Set.univ ZeroOnePolytopePromise h4Graph.retCount polytopeVertexCount :=
  ⟨retPolytopeInput, computableInPolyTime_retPolytopeInput,
    fun I _ => ⟨retPolytopeInput_mem_promise I, (polytopeVertexCount_retPolytopeInput I).symm⟩⟩

/-- **Lemma 3 (`\label{lem:variantreduction}` of `arXiv:2608.22290`)**: `#Ret(H_4)` is
`AP`-reducible to `#Vertices of a 0/1 Polytope`. -/
theorem ret_h4_apReducible :
    PromiseAPReducible (encPinnedGraph encH4Vertex) encZeroOnePolytopeInput
      Set.univ ZeroOnePolytopePromise h4Graph.retCount polytopeVertexCount :=
  ret_h4_parsimoniousReducible.promiseAPReducible

end Papers.arxiv_2608_22290
