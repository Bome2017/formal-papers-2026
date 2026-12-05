module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10941.ProofSystems
public import Papers.arxiv_2605_10941.RandomGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Width and Algorithm 1 for Triangle-DAGs (Section 4.1)

This module formalizes the non-edge rectangle family `ℛ`, block width `bw(T, x)` / `bw(T, y)`,
Algorithm 1 (`alg:1`), Lemma 4.3 (`lemma:many x are assigned`), and Claim 4.4 from Section 4
(`sec-binCliqueDagCP.tex`) of de Rezende, Engström, Ghannane, Janett, and Riazanov,
*Average-Case Hardness of Binary-Encoded Clique in Proof and Communication Complexity*
(`arXiv:2605.10941`).

## Main definitions

* `Papers.arxiv_2605_10941.HalfAssign`, `Papers.arxiv_2605_10941.blockVarHalfEquiv`: bipartite
  variable partition `V_X ⊔ V_Y` of `BClique_block(G, k)` into the first `h` and last `h` bits
  of each block.
* `Papers.arxiv_2605_10941.NonEdgePair`, `Papers.arxiv_2605_10941.HasBlockCoverX`,
  `Papers.arxiv_2605_10941.blockWidthX`, `Papers.arxiv_2605_10941.blockWidthY`: non-edge
  rectangles `R_{u,v}` and block-width functions.
* `Papers.arxiv_2605_10941.alg1State`, `Papers.arxiv_2605_10941.alg1AssignedX`,
  `Papers.arxiv_2605_10941.alg1AssignedY`: Algorithm 1 bottleneck assignment map `μ`.

## Main results

* `Papers.arxiv_2605_10941.lemma_many_assigned` (`lemma:many x are assigned`): Algorithm 1
  assigns at least `|X ⊔ Y| / 4` inputs.
* `Papers.arxiv_2605_10941.claim_alg1_blockWidth_le_two_q`: invariant `bw(T'_u, z) ≤ 2q` during
  Algorithm 1.
-/

public section

namespace Papers.arxiv_2605_10941

open Finset Cslib.Logic.PL

/-! ### Variable Partition, Non-Edge Rectangles, and Block Width -/

section RectanglesAndBlockWidth

/-- Half-assignment type `X = Y = ({0,1}^h)^k` represented as `(Fin k × Fin h) → Bool`. -/
abbrev HalfAssign (k h : ℕ) := (Fin k × Fin h) → Bool

/-- Extract the `h`-bit vector assigned to block `i` by a half-assignment `x`. -/
@[expose]
def blockPart {k h : ℕ} (x : HalfAssign k h) (i : Fin k) : Fin h → Bool :=
  fun a ↦ x (i, a)

/-- Update block `i` of a half-assignment `x` to `v : Fin h → Bool`. -/
@[expose]
def updateBlock {k h : ℕ} (x : HalfAssign k h) (i : Fin k) (v : Fin h → Bool) :
    HalfAssign k h :=
  fun p ↦ if p.1 = i then v p.2 else x p

/-- Variable partition `V_X ⊔ V_Y` of `BlockVar k (2 * h)` splitting each block's `2h` bits into
the first `h` bits (`X`) and last `h` bits (`Y`). -/
@[expose]
def blockVarHalfEquiv (k h : ℕ) :
    BlockVar k (2 * h) ≃ (Fin k × Fin h) ⊕ (Fin k × Fin h) where
  toFun p :=
    if ha : p.2.1 < h then Sum.inl (p.1, ⟨p.2.1, ha⟩)
    else Sum.inr (p.1, ⟨p.2.1 - h, by omega⟩)
  invFun
    | Sum.inl (i, a) => (i, ⟨a.1, by omega⟩)
    | Sum.inr (i, a) => (i, ⟨h + a.1, by omega⟩)
  left_inv := by
    rintro ⟨i, ⟨a, ha⟩⟩
    by_cases hlt : a < h
    · simp [hlt]
    · have heq : h + (a - h) = a := by omega
      simp [hlt, heq]
  right_inv := by
    rintro (⟨i, ⟨a, ha⟩⟩ | ⟨i, ⟨a, ha⟩⟩)
    · simp [ha]
    · have hnot : ¬ h + a < h := by omega
      have hsub : h + a - h = a := by omega
      simp [hnot, hsub]

/-- Evaluation of `Sum.elim x y ∘ blockVarHalfEquiv k h` on block `i` produces
`mkHalfVertex i (blockPart x i) (blockPart y i)`. -/
theorem mergeHalfAssign_eq_mkHalfVertex {k h : ℕ} (x y : HalfAssign k h) (i : Fin k) :
    (i, fun a : Fin (2 * h) ↦ Sum.elim x y (blockVarHalfEquiv k h (i, a))) =
      mkHalfVertex i (blockPart x i) (blockPart y i) := by
  refine Prod.ext rfl (funext fun a ↦ ?_)
  rw [mkHalfVertex_snd, splitHalfEquiv_symm_apply]
  simp only [blockVarHalfEquiv, Equiv.coe_fn_mk, blockPart]
  split_ifs with ha <;> rfl

/-- A non-edge pair `(u, v)` between distinct blocks `i ≠ j` in `G`, indexing a rectangle
`R_{u,v} ∈ ℛ`. -/
@[ext]
structure NonEdgePair {k h : ℕ} (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))) where
  /-- First block index. -/
  i : Fin k
  /-- Second block index. -/
  j : Fin k
  /-- Distinctness of the two blocks. -/
  hij : i ≠ j
  /-- First vertex's `X`-half bits. -/
  x_i : Fin h → Bool
  /-- First vertex's `Y`-half bits. -/
  y_i : Fin h → Bool
  /-- Second vertex's `X`-half bits. -/
  x_j : Fin h → Bool
  /-- Second vertex's `Y`-half bits. -/
  y_j : Fin h → Bool
  /-- Non-adjacency in `G`. -/
  nonAdj : ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)

/-- `X`-projection of the rectangle `R_{u,v}`. -/
@[expose]
def NonEdgePair.XSet {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (r : NonEdgePair G) : Set (HalfAssign k h) :=
  {x | blockPart x r.i = r.x_i ∧ blockPart x r.j = r.x_j}

/-- `Y`-projection of the rectangle `R_{u,v}`. -/
@[expose]
def NonEdgePair.YSet {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (r : NonEdgePair G) : Set (HalfAssign k h) :=
  {y | blockPart y r.i = r.y_i ∧ blockPart y r.j = r.y_j}

/-- The combinatorial rectangle `R_{u,v} = X_R × Y_R ⊆ X × Y`. -/
@[expose]
def NonEdgePair.rect {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (r : NonEdgePair G) : Set (HalfAssign k h × HalfAssign k h) :=
  r.XSet ×ˢ r.YSet

/-- The two blocks `{i, j}` mentioned by `r`. -/
@[expose]
def NonEdgePair.blocks {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (r : NonEdgePair G) : Finset (Fin k) :=
  {r.i, r.j}

/-- Membership characterization for `NonEdgePair.blocks`. -/
theorem NonEdgePair.mem_blocks_iff {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (r : NonEdgePair G) (t : Fin k) :
    t ∈ r.blocks ↔ t = r.i ∨ t = r.j := by
  simp [NonEdgePair.blocks]

/-- First block belongs to `r.blocks`. -/
@[simp]
theorem NonEdgePair.i_mem_blocks {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (r : NonEdgePair G) : r.i ∈ r.blocks :=
  (r.mem_blocks_iff r.i).2 (Or.inl rfl)

/-- Second block belongs to `r.blocks`. -/
@[simp]
theorem NonEdgePair.j_mem_blocks {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (r : NonEdgePair G) : r.j ∈ r.blocks :=
  (r.mem_blocks_iff r.j).2 (Or.inr rfl)

/-- Orient a `NonEdgePair` so that `i < j`. -/
def NonEdgePair.orient {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (r : NonEdgePair G) : NonEdgePair G :=
  if _hlt : r.i < r.j then r
  else
    { i := r.j
      j := r.i
      hij := r.hij.symm
      x_i := r.x_j
      y_i := r.y_j
      x_j := r.x_i
      y_j := r.y_i
      nonAdj := fun hadj ↦ r.nonAdj ((G.adj_comm _ _).1 hadj) }

/-- `r.orient` always satisfies `r.orient.i < r.orient.j`. -/
theorem NonEdgePair.orient_lt {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (r : NonEdgePair G) : r.orient.i < r.orient.j := by
  unfold NonEdgePair.orient
  split_ifs with hlt
  · exact hlt
  · exact lt_of_le_of_ne (not_lt.1 hlt) r.hij.symm

/-- Orientation preserves the underlying rectangle. -/
theorem NonEdgePair.orient_rect {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (r : NonEdgePair G) : r.orient.rect = r.rect := by
  unfold NonEdgePair.orient
  split_ifs with hlt
  · rfl
  · ext ⟨x, y⟩
    simp only [NonEdgePair.rect, Set.mem_prod, NonEdgePair.XSet, NonEdgePair.YSet,
      Set.mem_ofPred_eq]
    tauto

/-- Orientation preserves the two mentioned blocks. -/
theorem NonEdgePair.orient_blocks {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} (r : NonEdgePair G) :
    r.orient.blocks = r.blocks := by
  unfold NonEdgePair.orient
  split_ifs with hlt
  · rfl
  · simp [NonEdgePair.blocks, Finset.pair_comm]

/-- Every output preimage of `clauseSearchBipartite (bCliqueBlockCNF G)` is a non-edge rectangle
`r.rect`. -/
theorem clauseSearchBipartite_preimage_eq_rect {k h : ℕ}
    (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)))
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    (o : Fin (bCliqueBlockCNF G).length) :
    ∃ r : NonEdgePair G,
      (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)).preimage o =
        r.rect := by
  have hmem : (bCliqueBlockCNF G).get o ∈ bCliqueBlockCNF G := List.get_mem _ _
  obtain ⟨i, j, u, v, hij, hadj, hcl⟩ := (mem_bCliqueBlockCNF_iff G _).1 hmem
  let p_u := splitHalfEquiv h u
  let p_v := splitHalfEquiv h v
  have hu : (i, u) = mkHalfVertex i p_u.1 p_u.2 :=
    Prod.ext rfl ((splitHalfEquiv h).symm_apply_apply u).symm
  have hv : (j, v) = mkHalfVertex j p_v.1 p_v.2 :=
    Prod.ext rfl ((splitHalfEquiv h).symm_apply_apply v).symm
  refine ⟨⟨i, j, hij, p_u.1, p_u.2, p_v.1, p_v.2, by rwa [← hu, ← hv]⟩, ?_⟩
  ext ⟨x, y⟩
  rw [mem_clauseSearchBipartite_preimage_iff, hcl, blockEdgeClause_eval_false_iff]
  simp only [NonEdgePair.rect, Set.mem_prod, NonEdgePair.XSet, NonEdgePair.YSet, Set.mem_ofPred_eq]
  have hx_eq : (fun a ↦ Sum.elim x y (blockVarHalfEquiv k h (i, a))) =
      (splitHalfEquiv h).symm (blockPart x i, blockPart y i) :=
    congrArg Prod.snd (mergeHalfAssign_eq_mkHalfVertex x y i)
  have hy_eq : (fun a ↦ Sum.elim x y (blockVarHalfEquiv k h (j, a))) =
      (splitHalfEquiv h).symm (blockPart x j, blockPart y j) :=
    congrArg Prod.snd (mergeHalfAssign_eq_mkHalfVertex x y j)
  have h1 : (∀ a : Fin (2 * h), Sum.elim x y (blockVarHalfEquiv k h (i, a)) = u a) ↔
      blockPart x i = p_u.1 ∧ blockPart y i = p_u.2 := by
    rw [← funext_iff, hx_eq]
    constructor
    · intro heq
      have h' := congrArg (splitHalfEquiv h) heq
      simp only [Equiv.apply_symm_apply] at h'
      exact Prod.mk.inj h'
    · rintro ⟨h1, h2⟩
      have hpair : (blockPart x i, blockPart y i) = p_u := Prod.ext h1 h2
      rw [hpair]
      exact (splitHalfEquiv h).symm_apply_apply u
  have h2 : (∀ a : Fin (2 * h), Sum.elim x y (blockVarHalfEquiv k h (j, a)) = v a) ↔
      blockPart x j = p_v.1 ∧ blockPart y j = p_v.2 := by
    rw [← funext_iff, hy_eq]
    constructor
    · intro heq
      have h' := congrArg (splitHalfEquiv h) heq
      simp only [Equiv.apply_symm_apply] at h'
      exact Prod.mk.inj h'
    · rintro ⟨h1, h2⟩
      have hpair : (blockPart x j, blockPart y j) = p_v := Prod.ext h1 h2
      rw [hpair]
      exact (splitHalfEquiv h).symm_apply_apply v
  rw [h1, h2]
  tauto

/-- `T^x` is covered by non-edge rectangles whose blocks all lie in `B`. -/
@[expose]
def HasBlockCoverX {k h : ℕ} (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)))
    (T : Set (HalfAssign k h × HalfAssign k h)) (x : HalfAssign k h)
    (B : Finset (Fin k)) : Prop :=
  ∃ S : Finset (NonEdgePair G),
    (∀ r ∈ S, r.blocks ⊆ B) ∧ ∀ y : HalfAssign k h, (x, y) ∈ T → ∃ r ∈ S, (x, y) ∈ r.rect

/-- `T^y` is covered by non-edge rectangles whose blocks all lie in `B`. -/
@[expose]
def HasBlockCoverY {k h : ℕ} (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)))
    (T : Set (HalfAssign k h × HalfAssign k h)) (y : HalfAssign k h)
    (B : Finset (Fin k)) : Prop :=
  ∃ S : Finset (NonEdgePair G),
    (∀ r ∈ S, r.blocks ⊆ B) ∧ ∀ x : HalfAssign k h, (x, y) ∈ T → ∃ r ∈ S, (x, y) ∈ r.rect

/-- Block width `bw(T, x)` of `x ∈ X` in `T ⊆ X × Y` (`sec-binCliqueDagCP.tex:53-56`). -/
noncomputable def blockWidthX {k h : ℕ} (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)))
    (T : Set (HalfAssign k h × HalfAssign k h)) (x : HalfAssign k h) : ℕ :=
  sInf {d : ℕ | ∃ B : Finset (Fin k), B.card ≤ d ∧ HasBlockCoverX G T x B}

/-- Block width `bw(T, y)` of `y ∈ Y` in `T ⊆ X × Y`. -/
noncomputable def blockWidthY {k h : ℕ} (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)))
    (T : Set (HalfAssign k h × HalfAssign k h)) (y : HalfAssign k h) : ℕ :=
  sInf {d : ℕ | ∃ B : Finset (Fin k), B.card ≤ d ∧ HasBlockCoverY G T y B}

private theorem hasBlockCoverX_univ_of_unsat {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    (T : Set (HalfAssign k h × HalfAssign k h)) (x : HalfAssign k h) :
    HasBlockCoverX G T x Finset.univ := by
  classical
  let pick : HalfAssign k h → NonEdgePair G := fun y ↦
    let o := ((clauseSearchBipartite (bCliqueBlockCNF G) hunsat
      (blockVarHalfEquiv k h)).total (x, y)).choose
    (clauseSearchBipartite_preimage_eq_rect G hunsat o).choose
  refine ⟨Finset.univ.image pick, fun _ _ ↦ Finset.subset_univ _, fun y _ ↦ ?_⟩
  refine ⟨pick y, Finset.mem_image_of_mem pick (Finset.mem_univ y), ?_⟩
  let Sprob := clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)
  let o := (Sprob.total (x, y)).choose
  have ho : Sprob.rel (x, y) o := (Sprob.total (x, y)).choose_spec
  have hpre := (clauseSearchBipartite_preimage_eq_rect G hunsat o).choose_spec
  have hmem : (x, y) ∈ Sprob.preimage o := ho
  rwa [hpre] at hmem

private theorem hasBlockCoverY_univ_of_unsat {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    (T : Set (HalfAssign k h × HalfAssign k h)) (y : HalfAssign k h) :
    HasBlockCoverY G T y Finset.univ := by
  classical
  let pick : HalfAssign k h → NonEdgePair G := fun x ↦
    let o := ((clauseSearchBipartite (bCliqueBlockCNF G) hunsat
      (blockVarHalfEquiv k h)).total (x, y)).choose
    (clauseSearchBipartite_preimage_eq_rect G hunsat o).choose
  refine ⟨Finset.univ.image pick, fun _ _ ↦ Finset.subset_univ _, fun x _ ↦ ?_⟩
  refine ⟨pick x, Finset.mem_image_of_mem pick (Finset.mem_univ x), ?_⟩
  let Sprob := clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)
  let o := (Sprob.total (x, y)).choose
  have ho : Sprob.rel (x, y) o := (Sprob.total (x, y)).choose_spec
  have hpre := (clauseSearchBipartite_preimage_eq_rect G hunsat o).choose_spec
  have hmem : (x, y) ∈ Sprob.preimage o := ho
  rwa [hpre] at hmem

/-- Characterization of `blockWidthX G T x ≤ d` for unsatisfiable `bCliqueBlockCNF G`. -/
theorem blockWidthX_le_iff {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    {T : Set (HalfAssign k h × HalfAssign k h)} {x : HalfAssign k h} {d : ℕ} :
    blockWidthX G T x ≤ d ↔ ∃ B : Finset (Fin k), B.card ≤ d ∧ HasBlockCoverX G T x B := by
  have hne : {m : ℕ | ∃ B : Finset (Fin k), B.card ≤ m ∧ HasBlockCoverX G T x B}.Nonempty :=
    ⟨k, Finset.univ, by simp, hasBlockCoverX_univ_of_unsat hunsat T x⟩
  constructor
  · intro hle
    obtain ⟨B, hBcard, hBcov⟩ := Nat.sInf_mem hne
    exact ⟨B, hBcard.trans hle, hBcov⟩
  · intro hex
    exact Nat.sInf_le hex

/-- Characterization of `blockWidthY G T y ≤ d` for unsatisfiable `bCliqueBlockCNF G`. -/
theorem blockWidthY_le_iff {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    {T : Set (HalfAssign k h × HalfAssign k h)} {y : HalfAssign k h} {d : ℕ} :
    blockWidthY G T y ≤ d ↔ ∃ B : Finset (Fin k), B.card ≤ d ∧ HasBlockCoverY G T y B := by
  have hne : {m : ℕ | ∃ B : Finset (Fin k), B.card ≤ m ∧ HasBlockCoverY G T y B}.Nonempty :=
    ⟨k, Finset.univ, by simp, hasBlockCoverY_univ_of_unsat hunsat T y⟩
  constructor
  · intro hle
    obtain ⟨B, hBcard, hBcov⟩ := Nat.sInf_mem hne
    exact ⟨B, hBcard.trans hle, hBcov⟩
  · intro hex
    exact Nat.sInf_le hex

/-- `blockWidthX` is monotone in `T`. -/
theorem blockWidthX_mono {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    {T₁ T₂ : Set (HalfAssign k h × HalfAssign k h)} (hsub : T₁ ⊆ T₂) (x : HalfAssign k h) :
    blockWidthX G T₁ x ≤ blockWidthX G T₂ x := by
  rw [blockWidthX_le_iff hunsat]
  obtain ⟨B, hBc, S, hSB, hSc⟩ := (blockWidthX_le_iff hunsat).1 le_rfl
  exact ⟨B, hBc, S, hSB, fun y hy ↦ hSc y (hsub hy)⟩

/-- `blockWidthY` is monotone in `T`. -/
theorem blockWidthY_mono {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    {T₁ T₂ : Set (HalfAssign k h × HalfAssign k h)} (hsub : T₁ ⊆ T₂) (y : HalfAssign k h) :
    blockWidthY G T₁ y ≤ blockWidthY G T₂ y := by
  rw [blockWidthY_le_iff hunsat]
  obtain ⟨B, hBc, S, hSB, hSc⟩ := (blockWidthY_le_iff hunsat).1 le_rfl
  exact ⟨B, hBc, S, hSB, fun x hx ↦ hSc x (hsub hx)⟩

private theorem blockWidthX_union_le {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    (T₁ T₂ : Set (HalfAssign k h × HalfAssign k h)) (x : HalfAssign k h) :
    blockWidthX G (T₁ ∪ T₂) x ≤ blockWidthX G T₁ x + blockWidthX G T₂ x := by
  classical
  rw [blockWidthX_le_iff hunsat]
  obtain ⟨B₁, hB₁, S₁, hS₁B, hS₁c⟩ := (blockWidthX_le_iff hunsat).1 (le_refl (blockWidthX G T₁ x))
  obtain ⟨B₂, hB₂, S₂, hS₂B, hS₂c⟩ := (blockWidthX_le_iff hunsat).1 (le_refl (blockWidthX G T₂ x))
  refine ⟨B₁ ∪ B₂, (Finset.card_union_le B₁ B₂).trans (Nat.add_le_add hB₁ hB₂), S₁ ∪ S₂, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_union.1 hr with h1 | h2
    · exact (hS₁B r h1).trans Finset.subset_union_left
    · exact (hS₂B r h2).trans Finset.subset_union_right
  · intro y hy
    rcases hy with h1 | h2
    · obtain ⟨r, hr, hmem⟩ := hS₁c y h1
      exact ⟨r, Finset.mem_union_left _ hr, hmem⟩
    · obtain ⟨r, hr, hmem⟩ := hS₂c y h2
      exact ⟨r, Finset.mem_union_right _ hr, hmem⟩

private theorem blockWidthY_union_le {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    (T₁ T₂ : Set (HalfAssign k h × HalfAssign k h)) (y : HalfAssign k h) :
    blockWidthY G (T₁ ∪ T₂) y ≤ blockWidthY G T₁ y + blockWidthY G T₂ y := by
  classical
  rw [blockWidthY_le_iff hunsat]
  obtain ⟨B₁, hB₁, S₁, hS₁B, hS₁c⟩ := (blockWidthY_le_iff hunsat).1 (le_refl (blockWidthY G T₁ y))
  obtain ⟨B₂, hB₂, S₂, hS₂B, hS₂c⟩ := (blockWidthY_le_iff hunsat).1 (le_refl (blockWidthY G T₂ y))
  refine ⟨B₁ ∪ B₂, (Finset.card_union_le B₁ B₂).trans (Nat.add_le_add hB₁ hB₂), S₁ ∪ S₂, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_union.1 hr with h1 | h2
    · exact (hS₁B r h1).trans Finset.subset_union_left
    · exact (hS₂B r h2).trans Finset.subset_union_right
  · intro x hx
    rcases hx with h1 | h2
    · obtain ⟨r, hr, hmem⟩ := hS₁c x h1
      exact ⟨r, Finset.mem_union_left _ hr, hmem⟩
    · obtain ⟨r, hr, hmem⟩ := hS₂c x h2
      exact ⟨r, Finset.mem_union_right _ hr, hmem⟩

private theorem blockWidthX_le_two_of_subset_rect {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    {T : Set (HalfAssign k h × HalfAssign k h)} {r : NonEdgePair G} (hsub : T ⊆ r.rect)
    (x : HalfAssign k h) : blockWidthX G T x ≤ 2 := by
  classical
  rw [blockWidthX_le_iff hunsat]
  refine ⟨r.blocks, ?_, {r}, ?_, fun y hy ↦ ⟨r, Finset.mem_singleton_self r, hsub hy⟩⟩
  · simp [NonEdgePair.blocks, Finset.card_pair r.hij]
  · intro r' hr'; rw [Finset.mem_singleton.1 hr']

private theorem blockWidthY_le_two_of_subset_rect {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    {T : Set (HalfAssign k h × HalfAssign k h)} {r : NonEdgePair G} (hsub : T ⊆ r.rect)
    (y : HalfAssign k h) : blockWidthY G T y ≤ 2 := by
  classical
  rw [blockWidthY_le_iff hunsat]
  refine ⟨r.blocks, ?_, {r}, ?_, fun x hx ↦ ⟨r, Finset.mem_singleton_self r, hsub hx⟩⟩
  · simp [NonEdgePair.blocks, Finset.card_pair r.hij]
  · intro r' hr'; rw [Finset.mem_singleton.1 hr']

end RectanglesAndBlockWidth

/-! ### Algorithm 1, Lemma 4.3, and Claim 4.4 -/

section Algorithm1

/-- Single step of Algorithm 1 (`alg:1`, `sec-binCliqueDagCP.tex:100-124`) at node `u`:
remove all remaining `x ∈ X'` with `bw(T_u ∩ (X' × Y'), x) > q`, then remove all remaining
`y ∈ Y'` with `bw(T_u ∩ (X'_1 × Y'), y) > q`. -/
noncomputable def alg1Step {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable}
    (D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)))
    (q : ℝ) (u : Fin D.size)
    (st : Finset (HalfAssign k h) × Finset (HalfAssign k h)) :
    Finset (HalfAssign k h) × Finset (HalfAssign k h) := by
  classical
  let T1 : Set (HalfAssign k h × HalfAssign k h) :=
    D.shape u ∩ ((st.1 : Set _) ×ˢ (st.2 : Set _))
  let X1 : Finset (HalfAssign k h) := st.1.filter fun x ↦ (blockWidthX G T1 x : ℝ) ≤ q
  let T2 : Set (HalfAssign k h × HalfAssign k h) :=
    D.shape u ∩ ((X1 : Set _) ×ˢ (st.2 : Set _))
  let Y1 : Finset (HalfAssign k h) := st.2.filter fun y ↦ (blockWidthY G T2 y : ℝ) ≤ q
  exact (X1, Y1)

/-- State `(X'_t, Y'_t)` of unassigned inputs after processing the first `t` nodes `0, ..., t - 1`
in topological order (`alg:1`). -/
noncomputable def alg1State {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable}
    (D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)))
    (q : ℝ) : ℕ → Finset (HalfAssign k h) × Finset (HalfAssign k h)
  | 0 => (Finset.univ, Finset.univ)
  | t + 1 =>
    if ht : t < D.size then alg1Step D q ⟨t, ht⟩ (alg1State D q t)
    else alg1State D q t

/-- Elements of `X` assigned by `μ` to node `u` in Algorithm 1. -/
noncomputable def alg1AssignedX {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable}
    (D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)))
    (q : ℝ) (u : Fin D.size) : Finset (HalfAssign k h) := by
  classical
  exact (alg1State D q u.1).1 \ (alg1State D q (u.1 + 1)).1

/-- Elements of `Y` assigned by `μ` to node `u` in Algorithm 1. -/
noncomputable def alg1AssignedY {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable}
    (D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)))
    (q : ℝ) (u : Fin D.size) : Finset (HalfAssign k h) := by
  classical
  exact (alg1State D q u.1).2 \ (alg1State D q (u.1 + 1)).2

/-- Monotonicity (antitonicity) of the unassigned sets along Algorithm 1. -/
theorem alg1State_anti {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable}
    (D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)))
    (q : ℝ) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (alg1State D q t₂).1 ⊆ (alg1State D q t₁).1 ∧ (alg1State D q t₂).2 ⊆ (alg1State D q t₁).2 := by
  induction hle with
  | refl => exact ⟨Subset.rfl, Subset.rfl⟩
  | @step m _ ih =>
    simp only [alg1State]
    split_ifs with hm
    · exact ⟨(Finset.filter_subset _ _).trans ih.1, (Finset.filter_subset _ _).trans ih.2⟩
    · exact ih

/-- Characterization of membership in `alg1AssignedX D q u`. -/
theorem mem_alg1AssignedX_iff {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable}
    (D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)))
    (q : ℝ) (u : Fin D.size) (x : HalfAssign k h) :
    x ∈ alg1AssignedX D q u ↔
      x ∈ (alg1State D q u.1).1 ∧
        q < (blockWidthX G
          (D.shape u ∩ (((alg1State D q u.1).1 : Set _) ×ˢ ((alg1State D q u.1).2 : Set _)))
          x : ℝ) := by
  classical
  simp only [alg1AssignedX, Finset.mem_sdiff, alg1State, u.2, ↓reduceDIte, alg1Step,
    Finset.mem_filter, not_and, not_le]
  constructor
  · rintro ⟨hx, hnot⟩; exact ⟨hx, hnot hx⟩
  · rintro ⟨hx, hgt⟩; exact ⟨hx, fun _ ↦ hgt⟩

/-- Characterization of membership in `alg1AssignedY D q u`. -/
theorem mem_alg1AssignedY_iff {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable}
    (D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)))
    (q : ℝ) (u : Fin D.size) (y : HalfAssign k h) :
    y ∈ alg1AssignedY D q u ↔
      y ∈ (alg1State D q u.1).2 ∧
        q < (blockWidthY G
          (D.shape u ∩ (((alg1State D q (u.1 + 1)).1 : Set _) ×ˢ ((alg1State D q u.1).2 : Set _)))
          y : ℝ) := by
  classical
  simp only [alg1AssignedY, Finset.mem_sdiff, alg1State, u.2, ↓reduceDIte, alg1Step,
    Finset.mem_filter, not_and, not_le]
  constructor
  · rintro ⟨hy, hnot⟩; exact ⟨hy, hnot hy⟩
  · rintro ⟨hy, hgt⟩; exact ⟨hy, fun _ ↦ hgt⟩

/-- Every element removed during Algorithm 1 is accounted for in the sum of per-node assignments. -/
theorem alg1State_compl_card_le_sum {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable}
    (D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)))
    (q : ℝ) :
    ((Finset.univ \ (alg1State D q D.size).1).card +
      (Finset.univ \ (alg1State D q D.size).2).card) ≤
      ∑ u : Fin D.size, ((alg1AssignedX D q u).card + (alg1AssignedY D q u).card) := by
  classical
  have hcovX : Finset.univ \ (alg1State D q D.size).1 ⊆
      Finset.univ.biUnion (alg1AssignedX D q) := by
    intro x hx
    have hnot : x ∉ (alg1State D q D.size).1 := (Finset.mem_sdiff.1 hx).2
    have hex : ∃ t : ℕ, t ≤ D.size ∧ x ∉ (alg1State D q t).1 := ⟨D.size, le_rfl, hnot⟩
    have ht_spec := Nat.find_spec hex
    set t := Nat.find hex
    have ht_pos : 0 < t := by
      by_contra h0
      have htz : t = 0 := by omega
      rw [htz] at ht_spec
      have h0mem : x ∈ (alg1State D q 0).1 := by simp [alg1State]
      exact ht_spec.2 h0mem
    have hlt : t - 1 < D.size := by omega
    have hprev : x ∈ (alg1State D q (t - 1)).1 := by
      by_contra hnp
      have hmin := Nat.find_min hex (show t - 1 < t by omega)
      exact hmin ⟨by omega, hnp⟩
    have hsucc : t - 1 + 1 = t := by omega
    refine Finset.mem_biUnion.2 ⟨⟨t - 1, hlt⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_sdiff.2 ⟨hprev, by dsimp only; rw [hsucc]; exact ht_spec.2⟩
  have hcovY : Finset.univ \ (alg1State D q D.size).2 ⊆
      Finset.univ.biUnion (alg1AssignedY D q) := by
    intro y hy
    have hnot : y ∉ (alg1State D q D.size).2 := (Finset.mem_sdiff.1 hy).2
    have hex : ∃ t : ℕ, t ≤ D.size ∧ y ∉ (alg1State D q t).2 := ⟨D.size, le_rfl, hnot⟩
    have ht_spec := Nat.find_spec hex
    set t := Nat.find hex
    have ht_pos : 0 < t := by
      by_contra h0
      have htz : t = 0 := by omega
      rw [htz] at ht_spec
      have h0mem : y ∈ (alg1State D q 0).2 := by simp [alg1State]
      exact ht_spec.2 h0mem
    have hlt : t - 1 < D.size := by omega
    have hprev : y ∈ (alg1State D q (t - 1)).2 := by
      by_contra hnp
      have hmin := Nat.find_min hex (show t - 1 < t by omega)
      exact hmin ⟨by omega, hnp⟩
    have hsucc : t - 1 + 1 = t := by omega
    refine Finset.mem_biUnion.2 ⟨⟨t - 1, hlt⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_sdiff.2 ⟨hprev, by dsimp only; rw [hsucc]; exact ht_spec.2⟩
  have hX := (Finset.card_le_card hcovX).trans Finset.card_biUnion_le
  have hY := (Finset.card_le_card hcovY).trans Finset.card_biUnion_le
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add hX hY

/-- Cylinder of half-assignments agreeing with `val` on every block in `F`. -/
noncomputable def halfCyl {k h : ℕ} (F : Finset (Fin k))
    (val : Fin k → Fin h → Bool) : Finset (HalfAssign k h) := by
  classical
  exact Finset.univ.filter fun x ↦ ∀ i ∈ F, blockPart x i = val i

/-- Membership in `halfCyl F val`. -/
theorem mem_halfCyl_iff {k h : ℕ} {F : Finset (Fin k)} {val : Fin k → Fin h → Bool}
    {x : HalfAssign k h} :
    x ∈ halfCyl F val ↔ ∀ i ∈ F, blockPart x i = val i := by
  classical
  simp [halfCyl]

/-- Exact cardinality of `halfCyl F val`: `|halfCyl F val| * (2^h)^|F| = |X|`. -/
theorem card_halfCyl {k h : ℕ} (F : Finset (Fin k))
    (val : Fin k → Fin h → Bool) :
    (halfCyl F val).card * (2 ^ h) ^ F.card = Fintype.card (HalfAssign k h) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp [halfCyl]
  | @insert a F ha ih =>
    have hstep : (halfCyl (insert a F) val).card * (2 ^ h) = (halfCyl F val).card := by
      have hbij : (halfCyl F val).card =
          ((halfCyl (insert a F) val) ×ˢ (Finset.univ : Finset (Fin h → Bool))).card := by
        refine Finset.card_bij (fun x _ ↦ (updateBlock x a (val a), blockPart x a)) ?_ ?_ ?_
        · intro x hx
          have hxF := (Finset.mem_filter.1 hx).2
          refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_univ _⟩
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hiF
          · funext b; simp [blockPart, updateBlock]
          · have hne : i ≠ a := fun h ↦ ha (h ▸ hiF)
            funext b
            simp only [blockPart, updateBlock, hne, ↓reduceIte]
            exact congr_fun (hxF i hiF) b
        · intro x₁ _ x₂ _ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          funext ⟨i, b⟩
          by_cases hi : i = a
          · subst hi; exact congr_fun h2 b
          · have := congr_fun h1 (i, b)
            simpa [updateBlock, hi] using this
        · rintro ⟨x, v⟩ hxv
          have hx := (Finset.mem_filter.1 (Finset.mem_product.1 hxv).1).2
          refine ⟨updateBlock x a v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro i hiF
            have hne : i ≠ a := fun h ↦ ha (h ▸ hiF)
            funext b
            simpa [blockPart, updateBlock, hne] using
              congr_fun (hx i (Finset.mem_insert_of_mem hiF)) b
          · apply Prod.ext
            · funext ⟨i, b⟩
              by_cases hi : i = a
              · subst hi
                have hval : x (i, b) = val i b :=
                  congr_fun (hx i (Finset.mem_insert_self i F)) b
                simp [updateBlock, hval]
              · simp [updateBlock, hi]
            · funext b; simp [blockPart, updateBlock]
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    rw [Finset.card_insert_of_notMem ha, pow_succ]
    calc (halfCyl (insert a F) val).card * ((2 ^ h) ^ F.card * 2 ^ h)
        = (halfCyl (insert a F) val).card * 2 ^ h * (2 ^ h) ^ F.card := by ring
      _ = (halfCyl F val).card * (2 ^ h) ^ F.card := by rw [hstep]
      _ = Fintype.card (HalfAssign k h) := ih

/-- Twice the number of strictly ordered pairs in a finite linearly ordered set `C` is at most
`|C|^2`. -/
theorem card_ordered_pairs_mul_two_le {α : Type*} [LinearOrder α] (C : Finset α) :
    2 * ((C ×ˢ C).filter fun p : α × α ↦ p.1 < p.2).card ≤ C.card * C.card := by
  classical
  let P1 := (C ×ˢ C).filter fun p : α × α ↦ p.1 < p.2
  let P2 := (C ×ˢ C).filter fun p : α × α ↦ p.2 < p.1
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.1 hp1).2 (Finset.mem_filter.1 hp2).2
  have heq : P1.card = P2.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hmem
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h2, h1⟩, hlt⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hmem
      exact ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h2, h1⟩, hlt⟩, rfl⟩
  have hsub : P1 ∪ P2 ⊆ C ×ˢ C := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ← heq, Finset.card_product] at hcard
  linarith

/-- **Lemma 4.3 (`lemma:many x are assigned`, `sec-binCliqueDagCP.tex:128-159`)**:
If `G` is `s`-almost-complete (`0 ≤ s`), `0 ≤ q`, and `q ≤ n^(1/4) / √s` (equivalently
`q^2 * s ≤ 2^h`), then Algorithm 1 assigns at least `|X ⊔ Y| / 4 = |X| / 2` inputs. -/
theorem lemma_many_assigned {k h : ℕ} {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable} {s q : ℝ}
    (hs : 0 ≤ s) (hqs : q ^ 2 * s ≤ (2 ^ h : ℝ))
    (hG : IsAlmostComplete G s)
    (D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h))) :
    ((Fintype.card (HalfAssign k h) : ℝ) + (Fintype.card (HalfAssign k h) : ℝ)) / 4 ≤
      ((Finset.univ \ (alg1State D q D.size).1).card : ℝ) +
        ((Finset.univ \ (alg1State D q D.size).2).card : ℝ) := by
  classical
  let X' := (alg1State D q D.size).1
  let Y' := (alg1State D q D.size).2
  by_cases hXe : X' = ∅
  · have hXcard : (Finset.univ \ X').card = Fintype.card (HalfAssign k h) := by
      simp [hXe]
    have hYnn : (0 : ℝ) ≤ ((Finset.univ \ Y').card : ℝ) := by positivity
    rw [hXcard]
    linarith
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hXe
  have hsub_root := alg1State_anti D q (show D.root.1 + 1 ≤ D.size by omega)
  have hx_root : x ∈ (alg1State D q (D.root.1 + 1)).1 := hsub_root.1 hx
  have hbw_x : (blockWidthX G ((X' : Set _) ×ˢ (Y' : Set _)) x : ℝ) ≤ q := by
    have hstep : (alg1State D q (D.root.1 + 1)).1 =
        (alg1State D q D.root.1).1.filter fun x' ↦
          (blockWidthX G (D.shape D.root ∩
            (((alg1State D q D.root.1).1 : Set _) ×ˢ ((alg1State D q D.root.1).2 : Set _)))
            x' : ℝ) ≤ q := by
      simp [alg1State, D.root.2, alg1Step]
    rw [hstep, Finset.mem_filter] at hx_root
    have hanti_r := alg1State_anti D q (show D.root.1 ≤ D.size by omega)
    have hsub_T : ((X' : Set _) ×ˢ (Y' : Set _)) ⊆
        D.shape D.root ∩
          (((alg1State D q D.root.1).1 : Set _) ×ˢ ((alg1State D q D.root.1).2 : Set _)) := by
      rw [D.root_shape, Set.univ_inter]
      exact Set.prod_mono (Finset.coe_subset.2 hanti_r.1) (Finset.coe_subset.2 hanti_r.2)
    have hmono := blockWidthX_mono hunsat hsub_T x
    exact (Nat.cast_le.2 hmono).trans hx_root.2
  obtain ⟨B, hBcard_nat, S, hSB, hScov⟩ := (blockWidthX_le_iff hunsat).1 (le_refl _)
  have hBcard : (B.card : ℝ) ≤ q := (Nat.cast_le.2 hBcard_nat).trans hbw_x
  let S₀ : Finset (NonEdgePair G) := (S.image NonEdgePair.orient).filter fun r ↦ x ∈ r.XSet
  have hY'_sub : Y' ⊆ S₀.biUnion fun r ↦ Finset.univ.filter fun y ↦ y ∈ r.YSet := by
    intro y hy
    obtain ⟨r, hrS, hxy⟩ := hScov y ⟨hx, hy⟩
    rw [← r.orient_rect] at hxy
    exact Finset.mem_biUnion.2 ⟨r.orient,
      Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hrS, hxy.1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy.2⟩⟩
  have hYset_card : ∀ r : NonEdgePair G,
      ((Finset.univ.filter fun y : HalfAssign k h ↦ y ∈ r.YSet).card : ℝ) *
        ((2 ^ h : ℝ) ^ 2) = (Fintype.card (HalfAssign k h) : ℝ) := by
    intro r
    let val : Fin k → Fin h → Bool := fun t ↦ if t = r.i then r.y_i else r.y_j
    have hfeq : (Finset.univ.filter fun y : HalfAssign k h ↦ y ∈ r.YSet) =
        halfCyl r.blocks val := by
      ext y
      rw [Finset.mem_filter, mem_halfCyl_iff]
      simp only [Finset.mem_univ, true_and, NonEdgePair.YSet, Set.mem_ofPred_eq,
        NonEdgePair.blocks, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hj⟩ t (rfl | rfl)
        · simp [val, hi]
        · simp [val, r.hij.symm, hj]
      · intro hall
        exact ⟨by simpa [val] using hall r.i (Or.inl rfl),
               by simpa [val, r.hij.symm] using hall r.j (Or.inr rfl)⟩
    rw [hfeq]
    have hnat := card_halfCyl r.blocks val
    rw [NonEdgePair.blocks, Finset.card_pair r.hij] at hnat
    exact_mod_cast hnat
  have hS₀_card : (S₀.card : ℝ) ≤ (B.card : ℝ) ^ 2 / 2 * (2 ^ h : ℝ) * s := by
    let pairsB := (B ×ˢ B).filter fun p : Fin k × Fin k ↦ p.1 < p.2
    let f : NonEdgePair G → (Fin k × Fin k) × (Fin h → Bool) × (Fin h → Bool) :=
      fun r ↦ ((r.i, r.j), r.y_i, r.y_j)
    have hf_inj : Set.InjOn f S₀ := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      have hx₁ := (Finset.mem_filter.1 hr₁).2
      have hx₂ := (Finset.mem_filter.1 hr₂).2
      simp only [f, Prod.mk.injEq] at hfeq
      obtain ⟨⟨hi, hj⟩, hyi, hyj⟩ := hfeq
      have hxi : r₁.x_i = r₂.x_i := by rw [← hx₁.1, ← hx₂.1, hi]
      have hxj : r₁.x_j = r₂.x_j := by rw [← hx₁.2, ← hx₂.2, hj]
      exact NonEdgePair.ext hi hj hxi hyi hxj hyj
    let target : Finset ((Fin k × Fin k) × (Fin h → Bool) × (Fin h → Bool)) :=
      pairsB.biUnion fun ij ↦
        (Finset.univ : Finset (Fin h → Bool)).biUnion fun y_i ↦
          (Finset.univ.filter fun y_j : Fin h → Bool ↦
            ¬ G.Adj (mkHalfVertex ij.1 (blockPart x ij.1) y_i)
              (mkHalfVertex ij.2 (blockPart x ij.2) y_j)).image fun y_j ↦ (ij, y_i, y_j)
    have hsub_t : S₀.image f ⊆ target := by
      intro w hw
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨himg, hxmem⟩ := Finset.mem_filter.1 hr
      obtain ⟨r₀, hr₀S, rfl⟩ := Finset.mem_image.1 himg
      have hblk : r₀.orient.blocks ⊆ B := by
        rw [r₀.orient_blocks]; exact hSB r₀ hr₀S
      have hiB : r₀.orient.i ∈ B := hblk (by simp [NonEdgePair.blocks])
      have hjB : r₀.orient.j ∈ B := hblk (by simp [NonEdgePair.blocks])
      refine Finset.mem_biUnion.2 ⟨(r₀.orient.i, r₀.orient.j),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hiB, hjB⟩, r₀.orient_lt⟩, ?_⟩
      refine Finset.mem_biUnion.2 ⟨r₀.orient.y_i, Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.2 ⟨r₀.orient.y_j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [hxmem.1, hxmem.2]
      exact r₀.orient.nonAdj
    have hcard_le : S₀.card ≤ target.card := by
      rw [← Finset.card_image_of_injOn hf_inj]
      exact Finset.card_le_card hsub_t
    have htarget_le : (target.card : ℝ) ≤ (pairsB.card : ℝ) * (2 ^ h : ℝ) * s := by
      have h1 : (target.card : ℝ) ≤ ∑ ij ∈ pairsB, ∑ y_i : Fin h → Bool,
          ((Finset.univ.filter fun y_j : Fin h → Bool ↦
            ¬ G.Adj (mkHalfVertex ij.1 (blockPart x ij.1) y_i)
              (mkHalfVertex ij.2 (blockPart x ij.2) y_j)).card : ℝ) := by
        have hnat : target.card ≤ ∑ ij ∈ pairsB, ∑ y_i : Fin h → Bool,
            (Finset.univ.filter fun y_j : Fin h → Bool ↦
              ¬ G.Adj (mkHalfVertex ij.1 (blockPart x ij.1) y_i)
                (mkHalfVertex ij.2 (blockPart x ij.2) y_j)).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ij _ ↦ ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y_i _ ↦ ?_)
          exact Finset.card_image_le
        exact_mod_cast hnat
      refine h1.trans ?_
      have hinner : ∀ ij ∈ pairsB,
          (∑ y_i : Fin h → Bool, ((Finset.univ.filter fun y_j : Fin h → Bool ↦
            ¬ G.Adj (mkHalfVertex ij.1 (blockPart x ij.1) y_i)
              (mkHalfVertex ij.2 (blockPart x ij.2) y_j)).card : ℝ)) ≤ (2 ^ h : ℝ) * s := by
        intro ij hij
        have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.1 hij).2
        calc ∑ y_i : Fin h → Bool, _
            ≤ ∑ _y_i : Fin h → Bool, s := Finset.sum_le_sum fun y_i _ ↦
              hG.card_nonAdj_right_le hne (blockPart x ij.1) y_i (blockPart x ij.2)
          _ = (2 ^ h : ℝ) * s := by simp
      calc ∑ ij ∈ pairsB, _
          ≤ ∑ _ij ∈ pairsB, ((2 ^ h : ℝ) * s) := Finset.sum_le_sum hinner
        _ = (pairsB.card : ℝ) * (2 ^ h : ℝ) * s := by simp [mul_assoc]
    have hpairs_le : (pairsB.card : ℝ) ≤ (B.card : ℝ) ^ 2 / 2 := by
      have hnat : (2 * pairsB.card : ℝ) ≤ (B.card : ℝ) * (B.card : ℝ) := by
        exact_mod_cast card_ordered_pairs_mul_two_le B
      nlinarith
    calc (S₀.card : ℝ) ≤ (target.card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (pairsB.card : ℝ) * (2 ^ h : ℝ) * s := htarget_le
      _ ≤ (B.card : ℝ) ^ 2 / 2 * (2 ^ h : ℝ) * s := by gcongr
  have hm_pos : (0 : ℝ) < (2 ^ h : ℝ) := by positivity
  have hY'_le : (Y'.card : ℝ) ≤ (Fintype.card (HalfAssign k h) : ℝ) / 2 := by
    have h1 : (Y'.card : ℝ) ≤
        ∑ r ∈ S₀, ((Finset.univ.filter fun y : HalfAssign k h ↦ y ∈ r.YSet).card : ℝ) := by
      have hnat : Y'.card ≤
          ∑ r ∈ S₀, (Finset.univ.filter fun y : HalfAssign k h ↦ y ∈ r.YSet).card :=
        (Finset.card_le_card hY'_sub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have h2 : (Y'.card : ℝ) * ((2 ^ h : ℝ) ^ 2) ≤
        (S₀.card : ℝ) * (Fintype.card (HalfAssign k h) : ℝ) := by
      calc (Y'.card : ℝ) * ((2 ^ h : ℝ) ^ 2)
          ≤ (∑ r ∈ S₀, ((Finset.univ.filter fun y : HalfAssign k h ↦ y ∈ r.YSet).card : ℝ)) *
              ((2 ^ h : ℝ) ^ 2) := by gcongr
        _ = ∑ r ∈ S₀, ((Finset.univ.filter fun y : HalfAssign k h ↦ y ∈ r.YSet).card : ℝ) *
              ((2 ^ h : ℝ) ^ 2) := Finset.sum_mul _ _ _
        _ = ∑ _r ∈ S₀, (Fintype.card (HalfAssign k h) : ℝ) :=
              Finset.sum_congr rfl fun r _ ↦ hYset_card r
        _ = (S₀.card : ℝ) * (Fintype.card (HalfAssign k h) : ℝ) := by simp
    have hS₀_le_m2 : (S₀.card : ℝ) ≤ (2 ^ h : ℝ) ^ 2 / 2 := by
      have hBsq : (B.card : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) hBcard 2
      calc (S₀.card : ℝ) ≤ (B.card : ℝ) ^ 2 / 2 * (2 ^ h : ℝ) * s := hS₀_card
        _ ≤ q ^ 2 / 2 * (2 ^ h : ℝ) * s := by gcongr
        _ = (q ^ 2 * s) * (2 ^ h : ℝ) / 2 := by ring
        _ ≤ (2 ^ h : ℝ) * (2 ^ h : ℝ) / 2 := by gcongr
        _ = (2 ^ h : ℝ) ^ 2 / 2 := by ring
    have h3 : (Y'.card : ℝ) * ((2 ^ h : ℝ) ^ 2) ≤
        ((Fintype.card (HalfAssign k h) : ℝ) / 2) * ((2 ^ h : ℝ) ^ 2) := by
      have hcard_nn : (0 : ℝ) ≤ (Fintype.card (HalfAssign k h) : ℝ) := by positivity
      calc (Y'.card : ℝ) * ((2 ^ h : ℝ) ^ 2)
          ≤ (S₀.card : ℝ) * (Fintype.card (HalfAssign k h) : ℝ) := h2
        _ ≤ ((2 ^ h : ℝ) ^ 2 / 2) * (Fintype.card (HalfAssign k h) : ℝ) := by gcongr
        _ = ((Fintype.card (HalfAssign k h) : ℝ) / 2) * ((2 ^ h : ℝ) ^ 2) := by ring
    exact le_of_mul_le_mul_right h3 (pow_pos hm_pos 2)
  have hYcomp : ((Finset.univ \ Y').card : ℝ) + (Y'.card : ℝ) =
      (Fintype.card (HalfAssign k h) : ℝ) := by
    have hnat : (Finset.univ \ Y').card + Y'.card = Fintype.card (HalfAssign k h) := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y'), Finset.card_univ]
    exact_mod_cast hnat
  have hXnn : (0 : ℝ) ≤ ((Finset.univ \ X').card : ℝ) := by positivity
  linarith

/-- **Claim 4.4 (`sec-binCliqueDagCP.tex:162-164`)**: If `1 ≤ q`, then right before processing any
node `u` in Algorithm 1, every `x ∈ X'_u` has `bw(T'_u, x) ≤ 2q` and every `y ∈ Y'_u` has
`bw(T'_u, y) ≤ 2q`. -/
theorem claim_alg1_blockWidth_le_two_q {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable} {q : ℝ} (hq : 1 ≤ q)
    (D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)))
    (u : Fin D.size) :
    let X' := (alg1State D q u.1).1
    let Y' := (alg1State D q u.1).2
    let T' : Set (HalfAssign k h × HalfAssign k h) :=
      D.shape u ∩ ((X' : Set _) ×ˢ (Y' : Set _))
    (∀ x ∈ X', (blockWidthX G T' x : ℝ) ≤ 2 * q) ∧
    (∀ y ∈ Y', (blockWidthY G T' y : ℝ) ≤ 2 * q) := by
  intro X' Y' T'
  cases hch : D.children u with
  | none =>
    obtain ⟨o, ho⟩ := D.leaf_sound u hch
    obtain ⟨r, hr⟩ := clauseSearchBipartite_preimage_eq_rect G hunsat o
    have hsub : T' ⊆ r.rect := by
      intro p hp
      exact hr ▸ ho hp.1
    refine ⟨fun x _ ↦ ?_, fun y _ ↦ ?_⟩
    · have h2 : (blockWidthX G T' x : ℝ) ≤ 2 := by
        exact_mod_cast blockWidthX_le_two_of_subset_rect hunsat hsub x
      linarith
    · have h2 : (blockWidthY G T' y : ℝ) ≤ 2 := by
        exact_mod_cast blockWidthY_le_two_of_subset_rect hunsat hsub y
      linarith
  | some vw =>
    rcases vw with ⟨v, w⟩
    obtain ⟨hv_lt, hw_lt⟩ := D.acyclic u v w hch
    have hcov := D.internal_cover u v w hch
    have hanti_v := alg1State_anti D q (show v.1 + 1 ≤ u.1 by omega)
    have hanti_w := alg1State_anti D q (show w.1 + 1 ≤ u.1 by omega)
    have hanti_v0 := alg1State_anti D q (show v.1 ≤ u.1 by omega)
    have hanti_w0 := alg1State_anti D q (show w.1 ≤ u.1 by omega)
    have hsub_union : T' ⊆
        (D.shape v ∩ ((X' : Set _) ×ˢ (Y' : Set _))) ∪
        (D.shape w ∩ ((X' : Set _) ×ˢ (Y' : Set _))) := by
      intro p hp
      rcases hcov hp.1 with hv | hw
      · exact Or.inl ⟨hv, hp.2⟩
      · exact Or.inr ⟨hw, hp.2⟩
    constructor
    · intro x hx
      have hxv : x ∈ (alg1State D q (v.1 + 1)).1 := hanti_v.1 hx
      have hxw : x ∈ (alg1State D q (w.1 + 1)).1 := hanti_w.1 hx
      have hstep_v : (alg1State D q (v.1 + 1)).1 =
          (alg1State D q v.1).1.filter fun x' ↦
            (blockWidthX G (D.shape v ∩
              (((alg1State D q v.1).1 : Set _) ×ˢ ((alg1State D q v.1).2 : Set _)))
              x' : ℝ) ≤ q := by
        simp [alg1State, v.2, alg1Step]
      have hstep_w : (alg1State D q (w.1 + 1)).1 =
          (alg1State D q w.1).1.filter fun x' ↦
            (blockWidthX G (D.shape w ∩
              (((alg1State D q w.1).1 : Set _) ×ˢ ((alg1State D q w.1).2 : Set _)))
              x' : ℝ) ≤ q := by
        simp [alg1State, w.2, alg1Step]
      rw [hstep_v, Finset.mem_filter] at hxv
      rw [hstep_w, Finset.mem_filter] at hxw
      have hsub_v : D.shape v ∩ ((X' : Set _) ×ˢ (Y' : Set _)) ⊆
          D.shape v ∩ (((alg1State D q v.1).1 : Set _) ×ˢ ((alg1State D q v.1).2 : Set _)) :=
        Set.inter_subset_inter_right _
          (Set.prod_mono (Finset.coe_subset.2 hanti_v0.1) (Finset.coe_subset.2 hanti_v0.2))
      have hsub_w : D.shape w ∩ ((X' : Set _) ×ˢ (Y' : Set _)) ⊆
          D.shape w ∩ (((alg1State D q w.1).1 : Set _) ×ˢ ((alg1State D q w.1).2 : Set _)) :=
        Set.inter_subset_inter_right _
          (Set.prod_mono (Finset.coe_subset.2 hanti_w0.1) (Finset.coe_subset.2 hanti_w0.2))
      have hle_v : (blockWidthX G (D.shape v ∩ ((X' : Set _) ×ˢ (Y' : Set _))) x : ℝ) ≤ q :=
        (Nat.cast_le.2 (blockWidthX_mono hunsat hsub_v x)).trans hxv.2
      have hle_w : (blockWidthX G (D.shape w ∩ ((X' : Set _) ×ˢ (Y' : Set _))) x : ℝ) ≤ q :=
        (Nat.cast_le.2 (blockWidthX_mono hunsat hsub_w x)).trans hxw.2
      have htot : (blockWidthX G T' x : ℝ) ≤
          (blockWidthX G (D.shape v ∩ ((X' : Set _) ×ˢ (Y' : Set _))) x : ℝ) +
          (blockWidthX G (D.shape w ∩ ((X' : Set _) ×ˢ (Y' : Set _))) x : ℝ) := by
        have hnat := (blockWidthX_mono hunsat hsub_union x).trans
          (blockWidthX_union_le hunsat _ _ x)
        exact_mod_cast hnat
      linarith
    · intro y hy
      have hyv : y ∈ (alg1State D q (v.1 + 1)).2 := hanti_v.2 hy
      have hyw : y ∈ (alg1State D q (w.1 + 1)).2 := hanti_w.2 hy
      have hstep_v : (alg1State D q (v.1 + 1)).2 =
          (alg1State D q v.1).2.filter fun y' ↦
            (blockWidthY G (D.shape v ∩
              (((alg1State D q (v.1 + 1)).1 : Set _) ×ˢ ((alg1State D q v.1).2 : Set _)))
              y' : ℝ) ≤ q := by
        simp [alg1State, v.2, alg1Step]
      have hstep_w : (alg1State D q (w.1 + 1)).2 =
          (alg1State D q w.1).2.filter fun y' ↦
            (blockWidthY G (D.shape w ∩
              (((alg1State D q (w.1 + 1)).1 : Set _) ×ˢ ((alg1State D q w.1).2 : Set _)))
              y' : ℝ) ≤ q := by
        simp [alg1State, w.2, alg1Step]
      rw [hstep_v, Finset.mem_filter] at hyv
      rw [hstep_w, Finset.mem_filter] at hyw
      have hsub_v : D.shape v ∩ ((X' : Set _) ×ˢ (Y' : Set _)) ⊆
          D.shape v ∩ (((alg1State D q (v.1 + 1)).1 : Set _) ×ˢ ((alg1State D q v.1).2 : Set _)) :=
        Set.inter_subset_inter_right _
          (Set.prod_mono (Finset.coe_subset.2 hanti_v.1) (Finset.coe_subset.2 hanti_v0.2))
      have hsub_w : D.shape w ∩ ((X' : Set _) ×ˢ (Y' : Set _)) ⊆
          D.shape w ∩ (((alg1State D q (w.1 + 1)).1 : Set _) ×ˢ ((alg1State D q w.1).2 : Set _)) :=
        Set.inter_subset_inter_right _
          (Set.prod_mono (Finset.coe_subset.2 hanti_w.1) (Finset.coe_subset.2 hanti_w0.2))
      have hle_v : (blockWidthY G (D.shape v ∩ ((X' : Set _) ×ˢ (Y' : Set _))) y : ℝ) ≤ q :=
        (Nat.cast_le.2 (blockWidthY_mono hunsat hsub_v y)).trans hyv.2
      have hle_w : (blockWidthY G (D.shape w ∩ ((X' : Set _) ×ˢ (Y' : Set _))) y : ℝ) ≤ q :=
        (Nat.cast_le.2 (blockWidthY_mono hunsat hsub_w y)).trans hyw.2
      have htot : (blockWidthY G T' y : ℝ) ≤
          (blockWidthY G (D.shape v ∩ ((X' : Set _) ×ˢ (Y' : Set _))) y : ℝ) +
          (blockWidthY G (D.shape w ∩ ((X' : Set _) ×ˢ (Y' : Set _))) y : ℝ) := by
        have hnat := (blockWidthY_mono hunsat hsub_union y).trans
          (blockWidthY_union_le hunsat _ _ y)
        exact_mod_cast hnat
      linarith

end Algorithm1

end Papers.arxiv_2605_10941
