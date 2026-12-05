module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 3-torus: a return-map and odometer view", arXiv:2603.24708,
   https://arxiv.org/abs/2603.24708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24708.Defs

/-!
# Explicit Hamilton Decomposition Witness for $m = 4$

This module formalizes the finite witness establishing a directed Hamilton decomposition of
$D_3(4)$, under standard Lean axioms.

The witness specifies at each vertex $(i, j, k) \in (\mathbb{Z}_4)^3$ an explicit triple of
coordinate directions $(d_0, d_1, d_2) \in \{0, 1, 2\}^3$. We verify by finite evaluation over the
$64$ vertices that:

1. Every vertex carries a permutation of $\{0, 1, 2\}$, so the table defines a valid direction
   assignment `m4Dir : DirectionAssignment 4`.
2. Each induced color map `m4Dir.colorMap c` admits an explicit cyclic coordinate map
   `Vertex 4 → ZMod 64` intertwining `m4Dir.colorMap c` with `(+ 1)` on `ZMod 64`, hence is a
   single `64`-cycle (`IsSingleCycle`).
3. Consequently `m4Dir` induces a valid coloring `m4Coloring : Coloring 4` whose three color
   classes form a directed Hamilton decomposition `m4_main : HasDirectedHamiltonDecomp (d3Torus 4)`.

## Main declarations

- `Papers.arxiv_2603_24708.m4DirTriple`
- `Papers.arxiv_2603_24708.m4RawDir`
- `Papers.arxiv_2603_24708.m4RawDir_isDirectionAssignment`
- `Papers.arxiv_2603_24708.m4Dir`
- `Papers.arxiv_2603_24708.m4Dir_colorMap_isSingleCycle`
- `Papers.arxiv_2603_24708.m4Dir_isColoring`
- `Papers.arxiv_2603_24708.m4Coloring`
- `Papers.arxiv_2603_24708.m4Coloring_isHamilton`
- `Papers.arxiv_2603_24708.m4Coloring_isHamiltonDecomp`
- `Papers.arxiv_2603_24708.m4_main`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Section 6: `m4Dir_isColoring`, `m4Coloring`,
    `m4_main`.
  - Appendix D: `m4DirTriple`, `m4RawDir`, `m4RawDir_isDirectionAssignment`,
    `m4Dir`, `m4Dir_colorMap_isSingleCycle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24708

/-- The explicit direction triple `(d₀, d₁, d₂)` at vertex `v` of `D₃(4)`. -/
def m4DirTriple (v : Vertex 4) : Fin 3 × Fin 3 × Fin 3 :=
  let pick4 {α : Type} (a₀ a₁ a₂ a₃ : α) (x : ZMod 4) : α :=
    match x.val with
    | 0 => a₀
    | 1 => a₁
    | 2 => a₂
    | _ => a₃
  pick4
    (pick4
      (pick4 (2, 1, 0) (0, 1, 2) (1, 2, 0) (0, 2, 1))
      (pick4 (2, 0, 1) (0, 2, 1) (1, 2, 0) (2, 1, 0))
      (pick4 (1, 2, 0) (0, 1, 2) (2, 0, 1) (2, 1, 0))
      (pick4 (2, 0, 1) (2, 0, 1) (2, 1, 0) (1, 0, 2)))
    (pick4
      (pick4 (1, 2, 0) (2, 1, 0) (1, 2, 0) (2, 1, 0))
      (pick4 (1, 0, 2) (0, 2, 1) (2, 0, 1) (0, 1, 2))
      (pick4 (0, 2, 1) (2, 0, 1) (2, 1, 0) (1, 2, 0))
      (pick4 (2, 1, 0) (2, 0, 1) (0, 1, 2) (2, 0, 1)))
    (pick4
      (pick4 (0, 2, 1) (2, 1, 0) (2, 0, 1) (0, 2, 1))
      (pick4 (0, 1, 2) (2, 0, 1) (1, 2, 0) (2, 1, 0))
      (pick4 (2, 1, 0) (1, 2, 0) (2, 1, 0) (1, 0, 2))
      (pick4 (1, 0, 2) (1, 0, 2) (0, 1, 2) (2, 1, 0)))
    (pick4
      (pick4 (0, 2, 1) (2, 0, 1) (0, 1, 2) (1, 2, 0))
      (pick4 (2, 1, 0) (2, 1, 0) (1, 2, 0) (0, 2, 1))
      (pick4 (2, 0, 1) (0, 2, 1) (2, 0, 1) (2, 1, 0))
      (pick4 (2, 0, 1) (1, 2, 0) (2, 0, 1) (2, 1, 0)))
    v.1 v.2.1 v.2.2

/-- The explicit direction map `c ↦ v ↦ d_c(v)` on `D₃(4)`. -/
def m4RawDir (c : Fin 3) (v : Vertex 4) : Fin 3 :=
  let t := m4DirTriple v
  match c.val with
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

/-- Definitional unfolding of `m4RawDir` in terms of `m4DirTriple`. -/
lemma m4RawDir_def (c : Fin 3) (v : Vertex 4) :
    m4RawDir c v =
      match c.val with
      | 0 => (m4DirTriple v).1
      | 1 => (m4DirTriple v).2.1
      | _ => (m4DirTriple v).2.2 := rfl

/-- Evaluation of `m4RawDir` on color `0`. -/
@[simp, grind =] theorem m4RawDir_zero (v : Vertex 4) :
    m4RawDir 0 v = (m4DirTriple v).1 := rfl

/-- Evaluation of `m4RawDir` on color `1`. -/
@[simp, grind =] theorem m4RawDir_one (v : Vertex 4) :
    m4RawDir 1 v = (m4DirTriple v).2.1 := rfl

/-- Evaluation of `m4RawDir` on color `2`. -/
@[simp, grind =] theorem m4RawDir_two (v : Vertex 4) :
    m4RawDir 2 v = (m4DirTriple v).2.2 := rfl

private lemma m4DirTriple_distinct :
    ∀ i j k : Fin 4,
      let t := m4DirTriple (i, j, k)
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  decide

/-- At every vertex of `D₃(4)`, `m4RawDir` assigns a permutation of the three coordinate
directions. -/
theorem m4RawDir_isDirectionAssignment : IsDirectionAssignment m4RawDir := by
  intro v
  obtain ⟨h01, h02, h12⟩ := m4DirTriple_distinct v.1 v.2.1 v.2.2
  refine (Fintype.bijective_iff_injective_and_card (fun c ↦ m4RawDir c v)).mpr ⟨?_, rfl⟩
  intro c₁ c₂ heq
  fin_cases c₁ <;> fin_cases c₂
  · rfl
  · exact absurd heq h01
  · exact absurd heq h02
  · exact absurd heq.symm h01
  · rfl
  · exact absurd heq h12
  · exact absurd heq.symm h02
  · exact absurd heq.symm h12
  · rfl

/-- The explicit direction assignment witness on `D₃(4)`. -/
def m4Dir : DirectionAssignment 4 :=
  DirectionAssignment.mk m4RawDir m4RawDir_isDirectionAssignment

/-- Definitional unfolding of `m4Dir`. -/
lemma m4Dir_def :
    m4Dir = DirectionAssignment.mk m4RawDir m4RawDir_isDirectionAssignment := rfl

/-- Evaluating `m4Dir.dir c v` yields `m4RawDir c v`. -/
@[simp, grind =] theorem m4Dir_dir (c : Fin 3) (v : Vertex 4) :
    m4Dir.dir c v = m4RawDir c v := rfl

private def m4OrbitIndex (c : Fin 3) (v : Vertex 4) : ZMod 64 :=
  let pick4 {α : Type} (a₀ a₁ a₂ a₃ : α) (x : ZMod 4) : α :=
    match x.val with
    | 0 => a₀
    | 1 => a₁
    | 2 => a₂
    | _ => a₃
  let t : ZMod 64 × ZMod 64 × ZMod 64 :=
    pick4
      (pick4
        (pick4 (0, 0, 0) (1, 21, 9) (30, 62, 10) (39, 63, 23))
        (pick4 (53, 1, 53) (54, 22, 34) (31, 23, 15) (52, 24, 24))
        (pick4 (34, 54, 54) (15, 55, 35) (32, 36, 36) (33, 25, 45))
        (pick4 (35, 7, 63) (36, 56, 8) (37, 61, 37) (38, 26, 62)))
      (pick4
        (pick4 (41, 9, 1) (2, 10, 30) (3, 39, 11) (40, 40, 40))
        (pick4 (42, 2, 26) (55, 11, 27) (4, 12, 16) (5, 41, 25))
        (pick4 (43, 43, 55) (16, 44, 28) (17, 37, 17) (18, 42, 46))
        (pick4 (20, 8, 56) (21, 57, 29) (22, 38, 38) (19, 27, 39)))
      (pick4
        (pick4 (62, 30, 2) (47, 31, 31) (48, 48, 12) (49, 29, 41))
        (pick4 (7, 3, 3) (56, 32, 4) (57, 13, 13) (6, 14, 42))
        (pick4 (44, 4, 48) (45, 45, 5) (58, 46, 18) (59, 15, 47))
        (pick4 (61, 5, 57) (46, 58, 58) (23, 47, 59) (60, 28, 60)))
      (pick4
        (pick4 (63, 19, 51) (28, 20, 32) (29, 49, 21) (50, 18, 22))
        (pick4 (8, 52, 52) (9, 33, 33) (10, 50, 14) (51, 51, 43))
        (pick4 (13, 53, 49) (14, 34, 6) (11, 35, 19) (12, 16, 44))
        (pick4 (26, 6, 50) (27, 59, 7) (24, 60, 20) (25, 17, 61)))
      v.1 v.2.1 v.2.2
  match c.val with
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

private lemma isSingleCycle_add_one (n : ℕ) [NeZero n] :
    IsSingleCycle (fun t : ZMod n ↦ t + 1) := by
  refine isSingleCycle_of_forall_exists_iterate fun x y ↦ ⟨(y - x).val, ?_⟩
  have hiter : ∀ k : ℕ, ((fun t : ZMod n ↦ t + 1)^[k]) x = x + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_assoc]
  rw [hiter, ZMod.natCast_zmod_val, add_sub_cancel]

private lemma isSingleCycle_of_semiconj_zmod {α : Type*} [Fintype α] {n : ℕ} [NeZero n]
    (hcard : Fintype.card α = n) (v₀ : α) (f : α → α) (idx : α → ZMod n)
    (hstep : ∀ v : α, idx (f v) = idx v + 1) : IsSingleCycle f := by
  have hsurj : Function.Surjective idx := by
    have hiter : ∀ k : ℕ, idx ((f^[k]) v₀) = idx v₀ + k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', hstep, ih, Nat.cast_succ, add_assoc]
    intro t
    refine ⟨(f^[(t - idx v₀).val]) v₀, ?_⟩
    rw [hiter, ZMod.natCast_zmod_val, add_sub_cancel]
  have hbij : Function.Bijective idx :=
    (Fintype.bijective_iff_surjective_and_card idx).mpr ⟨hsurj, by rw [hcard, ZMod.card]⟩
  let e : α ≃ ZMod n := Equiv.ofBijective idx hbij
  have hconj : f = e.symm ∘ (fun t : ZMod n ↦ t + 1) ∘ e.symm.symm := by
    funext v
    apply e.injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.symm_symm]
    exact hstep v
  rw [hconj]
  exact (isSingleCycle_conj_iff e.symm (fun t : ZMod n ↦ t + 1)).mpr (isSingleCycle_add_one n)

private lemma m4OrbitIndex_step_zero :
    ∀ i j k : Fin 4,
      m4OrbitIndex 0 (m4Dir.colorMap 0 (i, j, k)) = m4OrbitIndex 0 (i, j, k) + 1 := by
  decide

private lemma m4OrbitIndex_step_one :
    ∀ i j k : Fin 4,
      m4OrbitIndex 1 (m4Dir.colorMap 1 (i, j, k)) = m4OrbitIndex 1 (i, j, k) + 1 := by
  decide

private lemma m4OrbitIndex_step_two :
    ∀ i j k : Fin 4,
      m4OrbitIndex 2 (m4Dir.colorMap 2 (i, j, k)) = m4OrbitIndex 2 (i, j, k) + 1 := by
  decide

/-- Each induced color map of `m4Dir` is a single `64`-cycle on `Vertex 4`. -/
theorem m4Dir_colorMap_isSingleCycle (c : Fin 3) : IsSingleCycle (m4Dir.colorMap c) := by
  have hcard : Fintype.card (Vertex 4) = 64 := by
    change Fintype.card (ZMod 4 × ZMod 4 × ZMod 4) = 64
    simp [ZMod.card]
  refine isSingleCycle_of_semiconj_zmod hcard (0, 0, 0) (m4Dir.colorMap c) (m4OrbitIndex c)
    fun v ↦ ?_
  fin_cases c
  · exact m4OrbitIndex_step_zero v.1 v.2.1 v.2.2
  · exact m4OrbitIndex_step_one v.1 v.2.1 v.2.2
  · exact m4OrbitIndex_step_two v.1 v.2.1 v.2.2

/-- The explicit direction assignment `m4Dir` defines a valid coloring of `D₃(4)`. -/
theorem m4Dir_isColoring : m4Dir.IsColoring :=
  DirectionAssignment.isColoring_of_singleCycle m4Dir_colorMap_isSingleCycle

/-- The explicit arc-coloring witness on `D₃(4)` induced by `m4Dir`. -/
noncomputable def m4Coloring : Coloring 4 :=
  m4Dir.toColoring m4Dir_isColoring

/-- Definitional unfolding of `m4Coloring`. -/
lemma m4Coloring_def : m4Coloring = m4Dir.toColoring m4Dir_isColoring := rfl

/-- Evaluating `m4Coloring.perm c v` yields `m4Dir.colorMap c v`. -/
@[simp, grind =] theorem m4Coloring_perm (c : Fin 3) (v : Vertex 4) :
    m4Coloring.perm c v = m4Dir.colorMap c v := rfl

/-- Each color class of `m4Coloring` is a Hamilton cycle on `D₃(4)`. -/
theorem m4Coloring_isHamilton (c : Fin 3) : m4Coloring.IsHamilton c :=
  m4Dir_colorMap_isSingleCycle c

/-- `m4Coloring` forms a directed Hamilton decomposition of `D₃(4)`. -/
theorem m4Coloring_isHamiltonDecomp : m4Coloring.IsHamiltonDecomp :=
  m4Coloring_isHamilton

/-- The directed `3`-torus `D₃(4)` admits a decomposition into three directed Hamilton cycles. -/
theorem m4_main : HasDirectedHamiltonDecomp (d3Torus 4) :=
  DirectionAssignment.hasDirectedHamiltonDecomp_of_singleCycle (by omega)
    m4Dir_colorMap_isSingleCycle

end Papers.arxiv_2603_24708
