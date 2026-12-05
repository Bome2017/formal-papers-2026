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

public import Papers.arxiv_2608_22290.H4Hardness
public import Papers.arxiv_2608_22290.RetractionReduction
public import Papers.arxiv_2608_22290.TotalUnimodularity

/-!
# Classification of $H_4$ and Main Hardness Theorem (Theorem 1)

Completes the formalization of Guo and Jerrum (`arXiv:2608.22290`) entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Structural Classification of $H_4$ (Section 2, p. 5)**:
   * `h4Graph_isConnected`: $H_4$ is connected (`00 — 11` with reflexive triangle `{10, 01, 11}`).
   * `h4Graph_isSquareFree`: $H_4$ is square-free (no 4-cycle in its underlying simple graph, since
     `00` has degree `1` among `4` vertices).
   * `h4Graph_not_isReflexiveClique`: $H_4$ is not a reflexive clique (`00` is unlooped).
   * `h4Graph_not_isIrreflexiveCompleteBipartite`: $H_4$ is not an irreflexive complete bipartite
     graph (`11` is looped).
   * `h4Graph_not_isIrreflexiveCaterpillar`: $H_4$ is not an irreflexive caterpillar (`11` is
     looped).
   * `h4Graph_not_hasBISLoopedSkeleton`: $H_4 \notin \mathcal{H}_{\mathrm{BIS}}$ (`m = 1` forces
     `p₀` and `p₂` to be non-adjacent, contradicting the looped triangle in $H_4$).
2. **Main Hardness Theorem (`\label{thm:main}`, Theorem 1)**:
   * `zeroOnePolytopeVertices_sharpPHardPromiseAP`: `#Vertices of a 0/1 Polytope` is `#P`-hard
     under `AP`-reductions (proved unconditionally via `#Hom(H_4)` / `#Ret(H_4)` in `H4Hardness`).
   * `no_promiseFPRAS_zeroOnePolytopeVertices_unless_rp_eq_np` &
     `no_boundedErrorFPRAS_zeroOnePolytopeVertices_unless_rp_eq_np`: `#Vertices of a 0/1 Polytope`
     admits no `FPRAS` unless `RP = NP` (across all injective binary encodings).
   * `no_promiseFPTAS_zeroOnePolytopeVertices_unless_p_eq_np`: `#Vertices of a 0/1 Polytope`
     admits no deterministic `FPTAS` unless `P = NP` (Section 1, p. 2).
   * `hom_h4_sharpPHardAP_implies_main`: standalone reduction from any `#P`-AP hardness proof of
     `#Hom(H_4)` to Theorem 1 via Lemma 2 (`hom_h4_apReducible`).
-/

public section

namespace Papers.arxiv_2608_22290

open Cslib Cslib.Complexity PaperLib PaperLib.Computability Turing.MultiTapeTM

/-! ### 1. Six Structural Checks on $H_4$ (`arXiv:2608.22290`, Section 2, p. 5) -/

/-- Unlooped leaf vertex `00` of $H_4$. -/
def h4V00 : H4Vertex := ![false, false]

/-- Looped vertex `10` of $H_4$. -/
def h4V10 : H4Vertex := ![true, false]

/-- Looped vertex `01` of $H_4$. -/
def h4V01 : H4Vertex := ![false, true]

/-- Looped hub vertex `11` of $H_4$. -/
def h4V11 : H4Vertex := ![true, true]

private lemma h4Vertex_cases (c : H4Vertex) :
    c = h4V00 ∨ c = h4V10 ∨ c = h4V01 ∨ c = h4V11 := by
  rcases h0 : c 0 <;> rcases h1 : c 1
  · refine Or.inl (funext fun i => ?_); fin_cases i <;> simp [h4V00, h0, h1]
  · refine Or.inr (Or.inr (Or.inl (funext fun i => ?_))); fin_cases i <;> simp [h4V01, h0, h1]
  · refine Or.inr (Or.inl (funext fun i => ?_)); fin_cases i <;> simp [h4V10, h0, h1]
  · refine Or.inr (Or.inr (Or.inr (funext fun i => ?_))); fin_cases i <;> simp [h4V11, h0, h1]

/-- Every vertex of $H_4$ is adjacent (or equal) to the hub vertex `11`. -/
private lemma h4_walk_to_v11 (c : H4Vertex) :
    SimpleGraph.Reachable h4Graph.toSimpleGraph c h4V11 := by
  by_cases hc : c = h4V11
  · subst hc; exact SimpleGraph.Reachable.refl _
  · refine ⟨SimpleGraph.Walk.cons ⟨hc, ?_⟩ .nil⟩
    rcases h4Vertex_cases c with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact False.elim (hc rfl)

/-- $H_4$ is connected (`arXiv:2608.22290`, Section 2, p. 5). -/
theorem h4Graph_isConnected : h4Graph.IsConnected := by
  refine ⟨fun u v => ?_⟩
  exact (h4_walk_to_v11 u).trans (h4_walk_to_v11 v).symm

/-- $H_4$ is square-free: any 4-cycle on the 4-element vertex set `H4Vertex` must visit `00`,
whose two distinct neighbors on the 4-cycle would both have to be adjacent to `00`, whereas `11`
is the unique neighbor of `00` (`arXiv:2608.22290`, Section 2, p. 5). -/
theorem h4Graph_isSquareFree : h4Graph.IsSquareFree := by
  rintro ⟨v₀, v₁, v₂, v₃, h01, h12, h23, h30, h02, h13, hadj01, hadj12, hadj23, hadj30⟩
  have h00_unique_nbr : ∀ w : H4Vertex, h4Graph.toSimpleGraph.Adj h4V00 w → w = h4V11 := by
    intro w ⟨_, hadj⟩
    rcases h4Vertex_cases w with rfl | rfl | rfl | rfl
    · exfalso; revert hadj; decide
    · exfalso; revert hadj; decide
    · exfalso; revert hadj; decide
    · rfl
  -- By pigeonhole (`Fintype.card H4Vertex = 4`), `{v₀, v₁, v₂, v₃}` covers `H4Vertex`, so `00`
  -- equals one of `v₀, v₁, v₂, v₃`:
  have hcard4 : Fintype.card H4Vertex = 4 := by decide
  let S : Finset H4Vertex := {v₀, v₁, v₂, v₃}
  have hS_card : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h30.symm]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_pair h23]
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (hS_card.trans hcard4.symm)
  have h00_mem : h4V00 ∈ S := hS_univ ▸ Finset.mem_univ h4V00
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at h00_mem
  rcases h00_mem with h0 | h1 | h2 | h3
  · subst h0
    exact h13 ((h00_unique_nbr v₁ hadj01).trans (h00_unique_nbr v₃ hadj30.symm).symm)
  · subst h1
    exact h02 ((h00_unique_nbr v₀ hadj01.symm).trans (h00_unique_nbr v₂ hadj12).symm)
  · subst h2
    exact h13 ((h00_unique_nbr v₁ hadj12.symm).trans (h00_unique_nbr v₃ hadj23).symm)
  · subst h3
    exact h02 ((h00_unique_nbr v₀ hadj30).trans (h00_unique_nbr v₂ hadj23.symm).symm)

/-- $H_4$ is not a reflexive clique because `00` has no self-loop (`|00|_1 + |00|_1 = 0 < 2`). -/
theorem h4Graph_not_isReflexiveClique : ¬ h4Graph.IsReflexiveClique := by
  intro hRefl
  have h := hRefl h4V00 h4V00
  revert h
  decide

/-- $H_4$ is not an irreflexive complete bipartite graph because `11` carries a self-loop. -/
theorem h4Graph_not_isIrreflexiveCompleteBipartite :
    ¬ h4Graph.IsIrreflexiveCompleteBipartite := by
  rintro ⟨hLoopless, _⟩
  exact hLoopless h4V11 (show h4Graph.Adj h4V11 h4V11 by decide)

/-- $H_4$ is not an irreflexive caterpillar because `11` carries a self-loop. -/
theorem h4Graph_not_isIrreflexiveCaterpillar :
    ¬ h4Graph.IsIrreflexiveCaterpillar := by
  rintro ⟨hLoopless, _⟩
  exact hLoopless h4V11 (show h4Graph.Adj h4V11 h4V11 by decide)

/-- $H_4$ does not belong to $\mathcal{H}_{\mathrm{BIS}}$ (`¬ h4Graph.HasBISLoopedSkeleton`,
`arXiv:2608.22290`, Section 2, p. 5): $H_4$ has only `3` looped vertices (`10, 01, 11`), forcing
`m = 1` and `p₀ ≁ p₂` via `K₀ ∩ K₁ = {p₁}`, whereas every pair of looped vertices of $H_4$ has
Hamming weight at least `1` each and is therefore adjacent. -/
theorem h4Graph_not_hasBISLoopedSkeleton : ¬ h4Graph.HasBISLoopedSkeleton := by
  rintro ⟨m, p, K, hm_pos, hinj, hpLoop, _, hpK, hInt, _, _, hEdge⟩
  -- Every looped vertex of `H_4` is unequal to `00` and has Hamming weight `≥ 1`:
  have hwt_pos_of_loop : ∀ w : H4Vertex, h4Graph.HasLoop w → 1 ≤ h4Weight w ∧ w ≠ h4V00 := by
    intro w hw
    rcases h4Vertex_cases w with rfl | rfl | rfl | rfl
    · exfalso; change h4Graph.Adj h4V00 h4V00 at hw; revert hw; decide
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  -- `p` maps `Fin (m + 2)` injectively into `{w : H4Vertex // w ≠ h4V00}`, which has size `3`:
  let pSub (i : Fin (m + 2)) : {w : H4Vertex // w ≠ h4V00} :=
    ⟨p i, (hwt_pos_of_loop (p i) (hpLoop i)).2⟩
  have hpSub_inj : Function.Injective pSub := fun i j hij =>
    hinj (congrArg Subtype.val hij)
  have hcard_le : m + 2 ≤ 3 := by
    have h1 := Fintype.card_le_of_injective pSub hpSub_inj
    have h3 : Fintype.card {w : H4Vertex // w ≠ h4V00} = 3 := by decide
    simpa [h3] using h1
  have hm1 : m = 1 := by omega
  subst hm1
  -- Both `p 0` and `p 2` are looped, so `h4Graph.Adj (p 0) (p 2)`:
  have hadj02 : h4Graph.Adj (p 0) (p 2) := by
    rw [h4Graph_adj_iff]
    have h0 := (hwt_pos_of_loop (p 0) (hpLoop 0)).1
    have h2 := (hwt_pos_of_loop (p 2) (hpLoop 2)).1
    omega
  have hInt0 : K 0 ∩ K 1 = {p 1} := hInt 0
  obtain ⟨k, hk0, hk2⟩ := hEdge (p 0) (p 2) (hpLoop 0) (hpLoop 2) hadj02
  fin_cases k
  · have hp2_in : p 2 ∈ K 0 ∩ K 1 := ⟨hk2, (hpK 1).2⟩
    rw [hInt0] at hp2_in
    exact absurd (hinj (Set.mem_singleton_iff.1 hp2_in)) (by decide)
  · have hp0_in : p 0 ∈ K 0 ∩ K 1 := ⟨(hpK 0).1, hk0⟩
    rw [hInt0] at hp0_in
    exact absurd (hinj (Set.mem_singleton_iff.1 hp0_in)) (by decide)

/-! ### 2. Main Hardness Theorem (`\label{thm:main}`, Theorem 1) -/

/-- **Theorem 1, Part 1 (`\label{thm:main}` of `arXiv:2608.22290`)**:
`#Vertices of a 0/1 Polytope` is hard for `#P` under `AP`-reductions (proved unconditionally
under standard Lean axioms via `ret_h4_sharpPHardAP` and Lemma 3 `ret_h4_apReducible`, and
equivalently via `hom_h4_sharpPHardAP` and Lemma 2 `hom_h4_apReducible`). -/
theorem zeroOnePolytopeVertices_sharpPHardPromiseAP :
    SharpPHardPromiseAP encZeroOnePolytopeInput ZeroOnePolytopePromise polytopeVertexCount :=
  SharpPHardPromiseAP.trans ret_h4_sharpPHardAP ret_h4_apReducible

/-- **Theorem 1, Part 2 (`\label{thm:main}` of `arXiv:2608.22290`, `PromiseFPRAS` form)**:
there is no `FPRAS` for `#Vertices of a 0/1 Polytope` unless `RP = NP` (on every encoded instance
domain). -/
theorem no_promiseFPRAS_zeroOnePolytopeVertices_unless_rp_eq_np
    (hFPRAS : polytopeVertexCount ∈ PromiseFPRAS encZeroOnePolytopeInput ZeroOnePolytopePromise)
    {α : Type} (enc : α ↪ List Bool) :
    RP enc = NP enc :=
  rp_eq_np_of_sharpPHardPromiseAP_of_mem_PromiseFPRAS
    zeroOnePolytopeVertices_sharpPHardPromiseAP hFPRAS enc

/-- **Theorem 1, Part 2 (`\label{thm:main}` of `arXiv:2608.22290`, bounded-error `(3 / 4)` form
matching Section 1, p. 1)**: if any strict `PPT` algorithm approximates `polytopeVertexCount`
within relative error `1 / p` with probability at least `3 / 4` on `ZeroOnePolytopePromise`, then
`RP = NP` on every encoded instance domain. -/
theorem no_boundedErrorFPRAS_zeroOnePolytopeVertices_unless_rp_eq_np
    {Z : ZeroOnePolytopeInput → ℕ → ProbComp (ℕ × ℕ)}
    (hZ : IsBoundedErrorFPRAS encZeroOnePolytopeInput ZeroOnePolytopePromise polytopeVertexCount Z)
    {α : Type} (enc : α ↪ List Bool) :
    RP enc = NP enc :=
  no_promiseFPRAS_zeroOnePolytopeVertices_unless_rp_eq_np
    (mem_PromiseFPRAS_iff_exists_isBoundedErrorFPRAS.2 ⟨Z, hZ⟩) enc

/-- **Theorem 1 via `#Hom(H_4)`** (`arXiv:2608.22290`, Section 2, p. 4, first proof of Theorem 1):
from `#P`-AP hardness of `#Hom(H_4)` (proved unconditionally in `hom_h4_sharpPHardAP`), Lemma 2
(`hom_h4_apReducible`) immediately yields both `#P`-AP hardness of `#Vertices of a 0/1 Polytope`
and the `RP = NP` collapse. -/
theorem hom_h4_sharpPHardAP_implies_main
    (hKelk : SharpPHardAP encGraph h4Graph.homCount) :
    SharpPHardPromiseAP encZeroOnePolytopeInput ZeroOnePolytopePromise polytopeVertexCount ∧
      (polytopeVertexCount ∈ PromiseFPRAS encZeroOnePolytopeInput ZeroOnePolytopePromise →
        ∀ {α : Type} (enc : α ↪ List Bool), RP enc = NP enc) := by
  have hMain : SharpPHardPromiseAP encZeroOnePolytopeInput ZeroOnePolytopePromise
      polytopeVertexCount :=
    SharpPHardPromiseAP.trans hKelk hom_h4_apReducible
  exact ⟨hMain, fun hFPRAS {_} enc =>
    rp_eq_np_of_sharpPHardPromiseAP_of_mem_PromiseFPRAS hMain hFPRAS enc⟩

/-- **Deterministic `FPTAS` Pullback (`arXiv:2608.22290`, Section 1, p. 2)**: because Lemma 2 and
Lemma 3 are deterministic parsimonious reductions, any deterministic `FPTAS` for `#Vertices of a
0/1 Polytope` pulls back to deterministic `FPTAS` algorithms for `#Hom(H_4)` and `#Ret(H_4)`. -/
theorem deterministic_fptas_pullback
    (hFPTAS : polytopeVertexCount ∈ PromiseFPTAS encZeroOnePolytopeInput ZeroOnePolytopePromise) :
    h4Graph.homCount ∈ FPTAS encGraph ∧
      h4Graph.retCount ∈ FPTAS (encPinnedGraph encH4Vertex) :=
  ⟨hom_h4_parsimoniousReducible.mem_PromiseFPTAS hFPTAS,
    ret_h4_parsimoniousReducible.mem_PromiseFPTAS hFPTAS⟩

/-- **Deterministic `FPTAS` Collapse (`arXiv:2608.22290`, Section 1, p. 2)**: there is no
deterministic `FPTAS` for `#Vertices of a 0/1 Polytope` unless `P = NP` (on every encoded instance
domain). -/
theorem no_promiseFPTAS_zeroOnePolytopeVertices_unless_p_eq_np
    (hFPTAS : polytopeVertexCount ∈ PromiseFPTAS encZeroOnePolytopeInput ZeroOnePolytopePromise)
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  p_eq_np_of_sharpSAT_mem_FPTAS
    (sharpSAT_mem_FPTAS_of_hom_h4_mem_FPTAS (deterministic_fptas_pullback hFPTAS).1) enc

/-- **Joint Non-Vacuity Theorem**: exhibits a concrete, non-empty, non-trivial instance (`Q(C_3)`)
simultaneously satisfying `ZeroOnePolytopePromise`, `polytopeVertexCount = 30`, and
`¬ A.IsTotallyUnimodular`, while `h4Graph` satisfies all 6 structural hypotheses of the
Focke–Goldberg–Živný classification. -/
theorem main_joint_nonvacuity :
    ∃ S : ZeroOnePolytopeInput,
      S ∈ ZeroOnePolytopePromise ∧
      polytopeVertexCount S = 30 ∧
      ¬ S.A.IsTotallyUnimodular ∧
      h4Graph.IsConnected ∧
      h4Graph.IsSquareFree ∧
      ¬ h4Graph.IsReflexiveClique ∧
      ¬ h4Graph.IsIrreflexiveCompleteBipartite ∧
      ¬ h4Graph.IsIrreflexiveCaterpillar ∧
      ¬ h4Graph.HasBISLoopedSkeleton :=
  ⟨homPolytopeInput c3Graph,
    c3Polytope_mem_promise,
    polytopeVertexCount_c3Graph,
    not_isTotallyUnimodular_c3Polytope,
    h4Graph_isConnected,
    h4Graph_isSquareFree,
    h4Graph_not_isReflexiveClique,
    h4Graph_not_isIrreflexiveCompleteBipartite,
    h4Graph_not_isIrreflexiveCaterpillar,
    h4Graph_not_hasBISLoopedSkeleton⟩

end Papers.arxiv_2608_22290
