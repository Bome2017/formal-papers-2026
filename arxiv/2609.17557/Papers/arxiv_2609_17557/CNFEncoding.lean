module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Lecomte, "An improved lower bound
   for the blowup defective chromatic separation constant", arXiv:2609.17557,
   https://arxiv.org/abs/2609.17557. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17557.Defs
public import Papers.arxiv_2609_17557.BaseInstance
public import PaperLib.Computability.Complexity.PolynomialHierarchy

import Mathlib.Tactic

/-!
# CNF Encoding of List-Colourability of the Base Instance `(B, L)`

Formalization of the SAT/CNF encoding from Section 4 of Lecomte
(`arXiv:2609.17557`), proved under standard Lean axioms:

- **General list-colouring CNF**: `listColorCNF` and its satisfiability equivalence
  `satisfiable_listColorCNF_iff_hasListColoring`.
- **Base CNF `baseCNF`**: `baseCNFVar` (`90` active variables in `baseCNFActiveVars` with
  `baseCNF_activeVars_length` and `baseCNFActiveVars_nodup`), `30` vertex clauses
  `baseCNFVertexClauses`, and `90` edge-conflict clauses `baseCNFEdgeClauses`, giving `120`
  clauses total (`baseCNF_length`).
- **Equivalence & unsatisfiability**: `satisfiable_baseCNF_iff_hasListColoring` and
  `not_satisfiable_baseCNF`.
-/

public section

namespace Papers.arxiv_2609_17557

open SimpleGraph Computability
open scoped Finset

/-! ### 1. General List-Colouring CNF Equivalence -/

section GeneralCNF

/-- The list-colouring CNF encoding of a vertex list `verts`, directed edge list `edges`,
vertex colour lists `lists`, and variable map `var`. -/
def listColorCNF {V C : Type*} [DecidableEq C] (verts : List V) (edges : List (V × V))
    (lists : V → List C) (var : V → C → ℕ) : CNFFormula :=
  (verts.map fun v ↦ (lists v).map fun c ↦ (var v c, true)) ++
    (edges.flatMap fun p ↦
      ((lists p.1).filter fun c ↦ decide (c ∈ lists p.2)).map fun c ↦
        [(var p.1 c, false), (var p.2 c, false)])

/-- Definitional expansion of `listColorCNF`. -/
lemma listColorCNF_def {V C : Type*} [DecidableEq C] (verts : List V) (edges : List (V × V))
    (lists : V → List C) (var : V → C → ℕ) :
    listColorCNF verts edges lists var =
      (verts.map fun v ↦ (lists v).map fun c ↦ (var v c, true)) ++
        (edges.flatMap fun p ↦
          ((lists p.1).filter fun c ↦ decide (c ∈ lists p.2)).map fun c ↦
            [(var p.1 c, false), (var p.2 c, false)]) := by
  rfl

/-- A list-colouring CNF formula is satisfiable iff the underlying graph admits a proper
list colouring respecting `L`. -/
theorem satisfiable_listColorCNF_iff_hasListColoring {V C : Type*} [DecidableEq C]
    {G : SimpleGraph V} {L : V → Finset C} {verts : List V} {edges : List (V × V)}
    {lists : V → List C} {var : V → C → ℕ}
    (hverts : ∀ v : V, v ∈ verts)
    (hedges : ∀ u v : V, G.Adj u v ↔ (u, v) ∈ edges ∨ (v, u) ∈ edges)
    (hL : ∀ v : V, ∀ c : C, c ∈ L v ↔ c ∈ lists v)
    (hvar : Function.Injective (fun p : V × C ↦ var p.1 p.2)) :
    (∃ σ : ℕ → Bool, (listColorCNF verts edges lists var).Satisfies σ) ↔
      G.HasListColoring L := by
  classical
  rw [hasListColoring_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNFFormula.satisfies_iff] at hσ
    have hex : ∀ v : V, ∃ c ∈ lists v, σ (var v c) = true := by
      intro v
      have hcl : ((lists v).map fun c ↦ (var v c, true)) ∈
          listColorCNF verts edges lists var := by
        rw [listColorCNF_def]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hverts v, rfl⟩)
      have hsat := hσ _ hcl
      rw [Clause.satisfies_iff] at hsat
      rcases hsat with ⟨lit, hlit_mem, hlit_sat⟩
      rw [Literal.satisfies_iff] at hlit_sat
      rw [List.mem_map] at hlit_mem
      rcases hlit_mem with ⟨c, hc, rfl⟩
      exact ⟨c, hc, hlit_sat⟩
    choose ψ hψ_mem hψ_true using hex
    have hno_edge : ∀ {a b : V}, (a, b) ∈ edges → ψ a = ψ b → False := by
      intro a b hab hcol
      have hca : ψ a ∈ (lists a).filter fun c ↦ decide (c ∈ lists b) :=
        List.mem_filter.mpr ⟨hψ_mem a, decide_eq_true (hcol ▸ hψ_mem b)⟩
      have hcl : [(var a (ψ a), false), (var b (ψ a), false)] ∈
          listColorCNF verts edges lists var := by
        rw [listColorCNF_def]
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a, b), hab, ?_⟩)
        exact List.mem_map.mpr ⟨ψ a, hca, rfl⟩
      have hsat := hσ _ hcl
      rw [Clause.satisfies_iff] at hsat
      rcases hsat with ⟨lit, hlit_mem, hlit_sat⟩
      rw [Literal.satisfies_iff] at hlit_sat
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit_mem
      rcases hlit_mem with rfl | rfl
      · exact Bool.false_ne_true (hlit_sat.symm.trans (hψ_true a))
      · exact Bool.false_ne_true (hlit_sat.symm.trans (hcol ▸ hψ_true b))
    have hvalid : ∀ {u v : V}, G.Adj u v → ψ u ≠ ψ v := fun {u v} huv hcol ↦ by
      rcases (hedges u v).mp huv with h | h
      · exact hno_edge h hcol
      · exact hno_edge h hcol.symm
    exact ⟨Coloring.mk ψ hvalid, fun v ↦ (hL v (ψ v)).mpr (hψ_mem v)⟩
  · rintro ⟨col, hcol⟩
    let σ : ℕ → Bool := fun k ↦ decide (∃ v : V, k = var v (col v))
    refine ⟨σ, CNFFormula.satisfies_iff.mpr fun cl hcl ↦ ?_⟩
    rw [listColorCNF_def, List.mem_append] at hcl
    rcases hcl with hcl | hcl
    · rw [List.mem_map] at hcl
      rcases hcl with ⟨v, _, rfl⟩
      rw [Clause.satisfies_iff]
      refine ⟨(var v (col v), true), ?_, ?_⟩
      · exact List.mem_map.mpr ⟨col v, (hL v (col v)).mp (hcol v), rfl⟩
      · rw [Literal.satisfies_iff]
        exact decide_eq_true ⟨v, rfl⟩
    · rw [List.mem_flatMap] at hcl
      rcases hcl with ⟨p, hp, hcl⟩
      rw [List.mem_map] at hcl
      rcases hcl with ⟨c, _, rfl⟩
      have hadj : G.Adj p.1 p.2 := (hedges p.1 p.2).mpr (Or.inl hp)
      have hne : col p.1 ≠ col p.2 := col.valid hadj
      rw [Clause.satisfies_iff]
      by_cases h1 : σ (var p.1 c) = false
      · exact ⟨(var p.1 c, false), by simp, by rw [Literal.satisfies_iff]; exact h1⟩
      · have h1t : σ (var p.1 c) = true := Bool.eq_true_of_not_eq_false h1
        obtain ⟨v₁, hv₁⟩ := decide_eq_true_eq.mp h1t
        have hp1 : p.1 = v₁ ∧ c = col v₁ :=
          Prod.ext_iff.mp (hvar (a₁ := (p.1, c)) (a₂ := (v₁, col v₁)) hv₁)
        have hc1 : c = col p.1 := hp1.1 ▸ hp1.2
        have h2 : σ (var p.2 c) = false := by
          refine Bool.eq_false_iff.mpr fun h2t ↦ ?_
          obtain ⟨v₂, hv₂⟩ := decide_eq_true_eq.mp h2t
          have hp2 : p.2 = v₂ ∧ c = col v₂ :=
            Prod.ext_iff.mp (hvar (a₁ := (p.2, c)) (a₂ := (v₂, col v₂)) hv₂)
          exact hne (hc1.symm.trans (hp2.1 ▸ hp2.2))
        exact ⟨(var p.2 c, false), by simp, by rw [Literal.satisfies_iff]; exact h2⟩

end GeneralCNF

/-! ### 2. Explicit 90-Variable, 120-Clause CNF for `(baseGraph, baseLists)` -/

section BaseCNF

/-- Variable index `10 * v + c` encoding `(v, c) : Fin 30 × Fin 10` in `baseCNF`. -/
def baseCNFVar (v : Fin 30) (c : Fin 10) : ℕ :=
  10 * v.1 + c.1

/-- Definitional expansion of `baseCNFVar`. -/
lemma baseCNFVar_def (v : Fin 30) (c : Fin 10) : baseCNFVar v c = 10 * v.1 + c.1 := by
  rfl

/-- `baseCNFVar` is injective on `Fin 30 × Fin 10`. -/
theorem baseCNFVar_injective :
    Function.Injective (fun p : Fin 30 × Fin 10 ↦ baseCNFVar p.1 p.2) := by
  intro ⟨u, c₁⟩ ⟨v, c₂⟩ heq
  dsimp only at heq
  rw [baseCNFVar_def, baseCNFVar_def] at heq
  have hc₁ : c₁.1 < 10 := c₁.2
  have hc₂ : c₂.1 < 10 := c₂.2
  have huv : u.1 = v.1 := by omega
  have hcc : c₁.1 = c₂.1 := by omega
  exact Prod.ext (Fin.ext huv) (Fin.ext hcc)

/-- The `90` active Boolean variable indices `baseCNFVar v c` for `v : Fin 30` and
`c ∈ baseColorList v`. -/
def baseCNFActiveVars : List ℕ :=
  (List.finRange 30).flatMap fun v ↦ (baseColorList v).map fun c ↦ baseCNFVar v c

/-- Definitional expansion of `baseCNFActiveVars`. -/
lemma baseCNFActiveVars_def :
    baseCNFActiveVars =
      (List.finRange 30).flatMap fun v ↦ (baseColorList v).map fun c ↦ baseCNFVar v c := by
  rfl

/-- `baseCNFActiveVars` has length `90`. -/
theorem baseCNF_activeVars_length : baseCNFActiveVars.length = 90 := by
  rw [baseCNFActiveVars_def, List.length_flatMap]
  have hmap : ((List.finRange 30).map fun v ↦
      ((baseColorList v).map fun c ↦ baseCNFVar v c).length) =
      (List.finRange 30).map fun _ ↦ 3 := by
    refine List.map_congr_left fun v _ ↦ ?_
    rw [List.length_map, baseColorList_length v]
  rw [hmap]
  decide

/-- The `90` variable indices in `baseCNFActiveVars` are pairwise distinct. -/
theorem baseCNFActiveVars_nodup : baseCNFActiveVars.Nodup := by
  rw [baseCNFActiveVars_def, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro v _
    refine (baseColorList_nodup v).map fun c₁ c₂ heq ↦ ?_
    exact (Prod.ext_iff.mp (baseCNFVar_injective (a₁ := (v, c₁)) (a₂ := (v, c₂)) heq)).2
  · refine (List.nodup_finRange 30).pairwise_of_forall_ne fun u _ v _ huv ↦ ?_
    intro k hku hkv
    rw [List.mem_map] at hku hkv
    rcases hku with ⟨c₁, _, h1⟩
    rcases hkv with ⟨c₂, _, h2⟩
    have hprod := baseCNFVar_injective (a₁ := (u, c₁)) (a₂ := (v, c₂)) (h1.trans h2.symm)
    exact huv (Prod.ext_iff.mp hprod).1

/-- Vertex at-least-one clauses `⋁_{c ∈ L(v)} x_{v,c}` for `v : Fin 30`. -/
def baseCNFVertexClauses : List Clause :=
  (List.finRange 30).map fun v ↦ (baseColorList v).map fun c ↦ (baseCNFVar v c, true)

/-- Definitional expansion of `baseCNFVertexClauses`. -/
lemma baseCNFVertexClauses_def :
    baseCNFVertexClauses =
      (List.finRange 30).map fun v ↦ (baseColorList v).map fun c ↦ (baseCNFVar v c, true) := by
  rfl

/-- `baseCNFVertexClauses` contains `30` clauses. -/
theorem baseCNFVertexClauses_length : baseCNFVertexClauses.length = 30 := by
  rw [baseCNFVertexClauses_def, List.length_map, List.length_finRange]

/-- Edge-conflict clauses `¬x_{u,c} ∨ ¬x_{v,c}` for each edge `uv` of `baseGraph` and common
colour `c ∈ baseLists u ∩ baseLists v`. -/
def baseCNFEdgeClauses : List Clause :=
  baseEdgePairs.flatMap fun p ↦
    ((baseColorList p.1).filter fun c ↦ decide (c ∈ baseColorList p.2)).map fun c ↦
      [(baseCNFVar p.1 c, false), (baseCNFVar p.2 c, false)]

/-- Definitional expansion of `baseCNFEdgeClauses`. -/
lemma baseCNFEdgeClauses_def :
    baseCNFEdgeClauses =
      baseEdgePairs.flatMap fun p ↦
        ((baseColorList p.1).filter fun c ↦ decide (c ∈ baseColorList p.2)).map fun c ↦
          [(baseCNFVar p.1 c, false), (baseCNFVar p.2 c, false)] := by
  rfl

private lemma baseEdgePairs_commonColor_sum :
    (baseEdgePairs.map fun p ↦
      ((baseColorList p.1).filter fun c ↦ decide (c ∈ baseColorList p.2)).length).sum = 90 := by
  decide

/-- `baseCNFEdgeClauses` contains `90` clauses. -/
theorem baseCNFEdgeClauses_length : baseCNFEdgeClauses.length = 90 := by
  rw [baseCNFEdgeClauses_def, List.length_flatMap]
  have hmap :
      (baseEdgePairs.map fun p ↦
        (((baseColorList p.1).filter fun c ↦ decide (c ∈ baseColorList p.2)).map fun c ↦
          [(baseCNFVar p.1 c, false), (baseCNFVar p.2 c, false)]).length) =
      baseEdgePairs.map fun p ↦
        ((baseColorList p.1).filter fun c ↦ decide (c ∈ baseColorList p.2)).length := by
    refine List.map_congr_left fun p _ ↦ ?_
    rw [List.length_map]
  rw [hmap, baseEdgePairs_commonColor_sum]

/-- The `120`-clause CNF encoding of list-colourability of `(baseGraph, baseLists)`. -/
def baseCNF : CNFFormula :=
  baseCNFVertexClauses ++ baseCNFEdgeClauses

/-- Definitional expansion of `baseCNF`. -/
lemma baseCNF_def : baseCNF = baseCNFVertexClauses ++ baseCNFEdgeClauses := by
  rfl

/-- `baseCNF` coincides with `listColorCNF` on
`(List.finRange 30, baseEdgePairs, baseColorList, baseCNFVar)`. -/
lemma baseCNF_eq_listColorCNF :
    baseCNF = listColorCNF (List.finRange 30) baseEdgePairs baseColorList baseCNFVar := by
  rw [baseCNF_def, baseCNFVertexClauses_def, baseCNFEdgeClauses_def, listColorCNF_def]

/-- `baseCNF` contains `120` clauses. -/
theorem baseCNF_length : baseCNF.length = 120 := by
  rw [baseCNF_def, List.length_append, baseCNFVertexClauses_length, baseCNFEdgeClauses_length]

/-- The variable indices occurring in `baseCNF` are precisely those in `baseCNFActiveVars`. -/
theorem mem_baseCNFActiveVars_iff {k : ℕ} :
    k ∈ baseCNFActiveVars ↔ ∃ cl ∈ baseCNF, ∃ lit ∈ cl, lit.1 = k := by
  constructor
  · intro hk
    rw [baseCNFActiveVars_def, List.mem_flatMap] at hk
    rcases hk with ⟨v, hv, hk⟩
    rw [List.mem_map] at hk
    rcases hk with ⟨c, hc, rfl⟩
    refine ⟨(baseColorList v).map fun c' ↦ (baseCNFVar v c', true), ?_,
      (baseCNFVar v c, true), List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩
    rw [baseCNF_def, baseCNFVertexClauses_def]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  · rintro ⟨cl, hcl, lit, hlit, rfl⟩
    rw [baseCNFActiveVars_def, List.mem_flatMap]
    rw [baseCNF_def, List.mem_append] at hcl
    rcases hcl with hcl | hcl
    · rw [baseCNFVertexClauses_def, List.mem_map] at hcl
      rcases hcl with ⟨v, hv, rfl⟩
      rw [List.mem_map] at hlit
      rcases hlit with ⟨c, hc, rfl⟩
      exact ⟨v, hv, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
    · rw [baseCNFEdgeClauses_def, List.mem_flatMap] at hcl
      rcases hcl with ⟨p, _, hcl⟩
      rw [List.mem_map] at hcl
      rcases hcl with ⟨c, hc, rfl⟩
      rw [List.mem_filter] at hc
      simp only [decide_eq_true_eq] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl
      · exact ⟨p.1, List.mem_finRange p.1, List.mem_map.mpr ⟨c, hc.1, rfl⟩⟩
      · exact ⟨p.2, List.mem_finRange p.2, List.mem_map.mpr ⟨c, hc.2, rfl⟩⟩

/-- `baseCNF` is satisfiable iff `(baseGraph, baseLists)` admits a proper list colouring. -/
theorem satisfiable_baseCNF_iff_hasListColoring :
    (∃ σ : ℕ → Bool, baseCNF.Satisfies σ) ↔ baseGraph.HasListColoring baseLists := by
  rw [baseCNF_eq_listColorCNF]
  exact satisfiable_listColorCNF_iff_hasListColoring
    (fun v ↦ List.mem_finRange v)
    (fun u v ↦ baseGraph_adj_iff)
    (fun v c ↦ mem_baseLists_iff)
    baseCNFVar_injective

/-- Consequently, `baseCNF` is unsatisfiable. -/
theorem not_satisfiable_baseCNF : ¬ ∃ σ : ℕ → Bool, baseCNF.Satisfies σ := by
  rw [satisfiable_baseCNF_iff_hasListColoring]
  exact not_hasListColoring_baseGraph

end BaseCNF

end Papers.arxiv_2609_17557
