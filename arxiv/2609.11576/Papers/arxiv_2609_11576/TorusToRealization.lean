module

public import Papers.arxiv_2609_11576.Defs

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Pawlowski, "Medvedev Logic is Not
   Decidable. It is π01 -complete. Who Would Have Guessed?", arXiv:2609.11576 (v1),
   https://arxiv.org/abs/2609.11576v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_11576/README.md.
-/

/-!
# From a Torus Tiling to a Finite Realization

Formalizes the compressed realization construction of Pawel
Pawlowski, *Medvedev Logic is Not Decidable. It is $\Pi^0_1$-complete. Who Would Have Guessed?*
(`arXiv:2609.11576v1`).

## Main declarations

- `Papers.arxiv_2609_11576.StateName`: the finite index set of state names `I`, with surjective
  role assignment `StateName.role` onto `WMMid T`.
- `Papers.arxiv_2609_11576.Marker`: the marker set `J`, forming the compressed carrier
  `Marker T m n × WMMax T` of cardinality `(m + n + |T| + 1) * (4|T| + 8)`.
- `Papers.arxiv_2609_11576.blocklist`, `Papers.arxiv_2609_11576.stateSet`: blocklist
  specifications and represented subsets `E_a`.
- `Papers.arxiv_2609_11576.stateSet_subset_union_iff`: response-containment criterion.
- `Papers.arxiv_2609_11576.stateSet_ne_univ`, `Papers.arxiv_2609_11576.stateSet_two_points`,
  `Papers.arxiv_2609_11576.snd_image_stateSet`: support properties.
- `Papers.arxiv_2609_11576.stateSet_not_subset_of_role_ne`: role separation.
- `Papers.arxiv_2609_11576.compressedRole`: role map satisfying `(H0)` and `(H1)`.
- `Papers.arxiv_2609_11576.torusTiling_realization`,
  `Papers.arxiv_2609_11576.torusTiling_hasFiniteRealization`: realization constructed from any
  torus tiling.
-/

public section

namespace Papers.arxiv_2609_11576

universe u

/-! ### State Names and Surjective Role Assignment -/

/-- The formal state names `I` indexing the subsets `E_a ⊆ K` of the compressed construction. -/
inductive StateName (T : Type u) (m n : ℕ) : Type u where
  | p (i : ZMod m) : StateName T m n
  | q (i : ZMod m) : StateName T m n
  | v (j : ZMod n) : StateName T m n
  | w (j : ZMod n) : StateName T m n
  | r_h : StateName T m n
  | s_h : StateName T m n
  | r_v : StateName T m n
  | s_v : StateName T m n
  | c (i : ZMod m) (j : ZMod n) : StateName T m n
  | cBar (t : T) : StateName T m n
  | f (g : WMGen T) : StateName T m n
  | l_h (i : ZMod m) (j : ZMod n) : StateName T m n
  | b_h (i : ZMod m) (j : ZMod n) : StateName T m n
  | l_v (i : ZMod m) (j : ZMod n) : StateName T m n
  | b_v (i : ZMod m) (j : ZMod n) : StateName T m n
  | lBar_h (t : T) : StateName T m n
  | bBar_h (t : T) : StateName T m n
  | lBar_v (t : T) : StateName T m n
  | bBar_v (t : T) : StateName T m n
  | u_h (i : ZMod m) : StateName T m n
  | u_v (j : ZMod n) : StateName T m n
  | o_h (i : ZMod m) (j : ZMod n) : StateName T m n
  | o_v (i : ZMod m) (j : ZMod n) : StateName T m n
  | oBar_h (t : T) : StateName T m n
  | oBar_v (t : T) : StateName T m n
  deriving DecidableEq

/-- Prescribed Mid-role `λ(a)` associated to a state name `a` under tiling map `τ`. -/
def StateName.role {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T) :
    StateName T m n → WMMid T
  | .p _ => .col
  | .q _ => .colSep
  | .v _ => .row
  | .w _ => .rowSep
  | .r_h => .notNextCol
  | .s_h => .notSameCol
  | .r_v => .notNextRow
  | .s_v => .notSameRow
  | .c i j => .cell (τ (i, j))
  | .cBar t => .cell t
  | .f g => .provider g
  | .l_h i j => .gen (.hSource (τ (i, j)))
  | .b_h i j => .gen (.hCandidate (τ (i, j)))
  | .l_v i j => .gen (.vSource (τ (i, j)))
  | .b_v i j => .gen (.vCandidate (τ (i, j)))
  | .lBar_h t => .gen (.hSource t)
  | .bBar_h t => .gen (.hCandidate t)
  | .lBar_v t => .gen (.vSource t)
  | .bBar_v t => .gen (.vCandidate t)
  | .u_h _ => .gen .colStep
  | .u_v _ => .gen .rowStep
  | .o_h i j => .hExpected (τ (i, j))
  | .o_v i j => .vExpected (τ (i, j))
  | .oBar_h t => .hExpected t
  | .oBar_v t => .vExpected t

section RoleSimp
variable {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T)

@[simp] lemma StateName.role_p (i : ZMod m) :
    (StateName.p i : StateName T m n).role τ = .col := by rfl

@[simp] lemma StateName.role_q (i : ZMod m) :
    (StateName.q i : StateName T m n).role τ = .colSep := by rfl

@[simp] lemma StateName.role_v (j : ZMod n) :
    (StateName.v j : StateName T m n).role τ = .row := by rfl

@[simp] lemma StateName.role_w (j : ZMod n) :
    (StateName.w j : StateName T m n).role τ = .rowSep := by rfl

@[simp] lemma StateName.role_r_h :
    (StateName.r_h : StateName T m n).role τ = .notNextCol := by rfl

@[simp] lemma StateName.role_s_h :
    (StateName.s_h : StateName T m n).role τ = .notSameCol := by rfl

@[simp] lemma StateName.role_r_v :
    (StateName.r_v : StateName T m n).role τ = .notNextRow := by rfl

@[simp] lemma StateName.role_s_v :
    (StateName.s_v : StateName T m n).role τ = .notSameRow := by rfl

@[simp] lemma StateName.role_c (i : ZMod m) (j : ZMod n) :
    (StateName.c i j : StateName T m n).role τ = .cell (τ (i, j)) := by rfl

@[simp] lemma StateName.role_cBar (t : T) :
    (StateName.cBar t : StateName T m n).role τ = .cell t := by rfl

@[simp] lemma StateName.role_f (g : WMGen T) :
    (StateName.f g : StateName T m n).role τ = .provider g := by rfl

@[simp] lemma StateName.role_l_h (i : ZMod m) (j : ZMod n) :
    (StateName.l_h i j : StateName T m n).role τ = .gen (.hSource (τ (i, j))) := by rfl

@[simp] lemma StateName.role_b_h (i : ZMod m) (j : ZMod n) :
    (StateName.b_h i j : StateName T m n).role τ = .gen (.hCandidate (τ (i, j))) := by rfl

@[simp] lemma StateName.role_l_v (i : ZMod m) (j : ZMod n) :
    (StateName.l_v i j : StateName T m n).role τ = .gen (.vSource (τ (i, j))) := by rfl

@[simp] lemma StateName.role_b_v (i : ZMod m) (j : ZMod n) :
    (StateName.b_v i j : StateName T m n).role τ = .gen (.vCandidate (τ (i, j))) := by rfl

@[simp] lemma StateName.role_lBar_h (t : T) :
    (StateName.lBar_h t : StateName T m n).role τ = .gen (.hSource t) := by rfl

@[simp] lemma StateName.role_bBar_h (t : T) :
    (StateName.bBar_h t : StateName T m n).role τ = .gen (.hCandidate t) := by rfl

@[simp] lemma StateName.role_lBar_v (t : T) :
    (StateName.lBar_v t : StateName T m n).role τ = .gen (.vSource t) := by rfl

@[simp] lemma StateName.role_bBar_v (t : T) :
    (StateName.bBar_v t : StateName T m n).role τ = .gen (.vCandidate t) := by rfl

@[simp] lemma StateName.role_u_h (i : ZMod m) :
    (StateName.u_h i : StateName T m n).role τ = .gen .colStep := by rfl

@[simp] lemma StateName.role_u_v (j : ZMod n) :
    (StateName.u_v j : StateName T m n).role τ = .gen .rowStep := by rfl

@[simp] lemma StateName.role_o_h (i : ZMod m) (j : ZMod n) :
    (StateName.o_h i j : StateName T m n).role τ = .hExpected (τ (i, j)) := by rfl

@[simp] lemma StateName.role_o_v (i : ZMod m) (j : ZMod n) :
    (StateName.o_v i j : StateName T m n).role τ = .vExpected (τ (i, j)) := by rfl

@[simp] lemma StateName.role_oBar_h (t : T) :
    (StateName.oBar_h t : StateName T m n).role τ = .hExpected t := by rfl

@[simp] lemma StateName.role_oBar_v (t : T) :
    (StateName.oBar_v t : StateName T m n).role τ = .vExpected t := by rfl

end RoleSimp

/-- Every Mid-role occurs in the state table, so `StateName.role τ` is surjective. -/
theorem StateName.role_surjective {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T) :
    Function.Surjective (StateName.role τ) := by
  intro r
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | t | t | t | g | g
  · exact ⟨.p 0, rfl⟩
  · exact ⟨.q 0, rfl⟩
  · exact ⟨.r_h, rfl⟩
  · exact ⟨.s_h, rfl⟩
  · exact ⟨.v 0, rfl⟩
  · exact ⟨.w 0, rfl⟩
  · exact ⟨.r_v, rfl⟩
  · exact ⟨.s_v, rfl⟩
  · exact ⟨.cBar t, rfl⟩
  · exact ⟨.oBar_h t, rfl⟩
  · exact ⟨.oBar_v t, rfl⟩
  · rcases g with _ | _ | t | t | t | t
    · exact ⟨.u_h 0, rfl⟩
    · exact ⟨.u_v 0, rfl⟩
    · exact ⟨.lBar_h t, rfl⟩
    · exact ⟨.bBar_h t, rfl⟩
    · exact ⟨.lBar_v t, rfl⟩
    · exact ⟨.bBar_v t, rfl⟩
  · exact ⟨.f g, rfl⟩

/-! ### Compressed Carrier `Marker T m n × WMMax T` and Cardinality -/

/-- The formal marker symbols `J = {x_i} ⊔ {y_j} ⊔ {z} ⊔ {z_t}`. -/
inductive Marker (T : Type u) (m n : ℕ) : Type u where
  | x (i : ZMod m) : Marker T m n
  | y (j : ZMod n) : Marker T m n
  | z : Marker T m n
  | zTile (t : T) : Marker T m n
  deriving DecidableEq

/-- Explicit equivalence `Marker T m n ≃ ZMod m ⊕ ZMod n ⊕ Unit ⊕ T`. -/
def Marker.equivSum (T : Type u) (m n : ℕ) : Marker T m n ≃ ZMod m ⊕ ZMod n ⊕ Unit ⊕ T where
  toFun
    | .x i => Sum.inl i
    | .y j => Sum.inr (Sum.inl j)
    | .z => Sum.inr (Sum.inr (Sum.inl ()))
    | .zTile t => Sum.inr (Sum.inr (Sum.inr t))
  invFun
    | Sum.inl i => .x i
    | Sum.inr (Sum.inl j) => .y j
    | Sum.inr (Sum.inr (Sum.inl ())) => .z
    | Sum.inr (Sum.inr (Sum.inr t)) => .zTile t
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with i | j | ⟨⟩ | t <;> rfl

instance Marker.instFintype {T : Type u} {m n : ℕ} [Fintype T] [NeZero m] [NeZero n] :
    Fintype (Marker T m n) :=
  Fintype.ofEquiv _ (Marker.equivSum T m n).symm

instance Marker.instFinite {T : Type u} {m n : ℕ} [Finite T] [NeZero m] [NeZero n] :
    Finite (Marker T m n) := by
  let : Fintype T := Fintype.ofFinite T
  exact inferInstance

/-- `Marker T m n` is finite whenever `T` is finite and `m, n > 0`. -/
theorem Marker.finite_of_pos {T : Type u} {m n : ℕ} [Finite T] (hm : 0 < m) (hn : 0 < n) :
    Finite (Marker T m n) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  exact inferInstance

instance Marker.instNonempty {T : Type u} {m n : ℕ} : Nonempty (Marker T m n) :=
  ⟨.z⟩

instance WMMax.instNonempty {T : Type u} : Nonempty (WMMax T) :=
  ⟨.sameCol⟩

/-- Compressed carrier `Marker T m n × WMMax T` is finite whenever `T` is finite and `m, n > 0`. -/
theorem compressed_carrier_finite {T : Type u} [Finite T] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) : Finite (Marker T m n × WMMax T) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  exact inferInstance

/-- Exact cardinality `|J| = m + n + |T| + 1` for `m, n > 0`. -/
theorem card_marker {T : Type u} [Fintype T] {m n : ℕ} [NeZero m] [NeZero n] :
    Fintype.card (Marker T m n) = m + n + Fintype.card T + 1 := by
  rw [Fintype.card_congr (Marker.equivSum T m n)]
  simp only [Fintype.card_sum, ZMod.card, Fintype.card_unit]
  ring

/-- Exact cardinality `|Marker T m n × WMMax T| = (m + n + |T| + 1)(4|T| + 8)`. -/
theorem card_compressed_carrier {T : Type u} [Fintype T] {m n : ℕ} [NeZero m] [NeZero n] :
    Fintype.card (Marker T m n × WMMax T) =
      (m + n + Fintype.card T + 1) * (4 * Fintype.card T + 8) := by
  rw [Fintype.card_prod, card_marker, card_wmMax]

/-! ### Blocklists and Represented Sets `E_a` -/

/-- Blocklist `B_χ(a) ⊆ J` specifying markers omitted from the `χ`-block of `E_a`. -/
def blocklist {T : Type u} {m n : ℕ} (_τ : ZMod m × ZMod n → T) :
    StateName T m n → WMMax T → Set (Marker T m n)
  | .p i, .nextCol => {.x (i - 1), .z}
  | .p i, .sameCol => {.x i}
  | .p _, .tagCol => {.z}
  | .q i, .nextCol => {.x i}
  | .q i, .sameCol => {.x i, .z}
  | .q _, .tagCol => {.z}
  | .v j, .nextRow => {.y (j - 1), .z}
  | .v j, .sameRow => {.y j}
  | .v _, .tagRow => {.z}
  | .w j, .nextRow => {.y j}
  | .w j, .sameRow => {.y j, .z}
  | .w _, .tagRow => {.z}
  | .c i _, .nextCol => {.x (i - 1), .z}
  | .c i _, .sameCol => {.x i}
  | .c _ j, .nextRow => {.y (j - 1), .z}
  | .c _ j, .sameRow => {.y j}
  | .cBar t, .nextCol => {.zTile t}
  | .cBar t, .sameCol => {.zTile t}
  | .cBar t, .nextRow => {.zTile t}
  | .cBar t, .sameRow => {.zTile t}
  | .l_h i _, .sameCol => {.x i}
  | .l_h _ j, .sameRow => {.y j}
  | .l_h _ _, .key (.hSource _) => {.z}
  | .b_h i _, .nextCol => {.x (i - 1), .z}
  | .b_h _ j, .sameRow => {.y j}
  | .b_h _ _, .key (.hCandidate _) => {.z}
  | .l_v _ j, .sameRow => {.y j}
  | .l_v i _, .sameCol => {.x i}
  | .l_v _ _, .key (.vSource _) => {.z}
  | .b_v _ j, .nextRow => {.y (j - 1), .z}
  | .b_v i _, .sameCol => {.x i}
  | .b_v _ _, .key (.vCandidate _) => {.z}
  | .lBar_h t, .sameCol => {.zTile t}
  | .lBar_h t, .sameRow => {.zTile t}
  | .lBar_h _, .key (.hSource _) => {.z}
  | .bBar_h t, .nextCol => {.zTile t}
  | .bBar_h t, .sameRow => {.zTile t}
  | .bBar_h _, .key (.hCandidate _) => {.z}
  | .lBar_v t, .sameRow => {.zTile t}
  | .lBar_v t, .sameCol => {.zTile t}
  | .lBar_v _, .key (.vSource _) => {.z}
  | .bBar_v t, .nextRow => {.zTile t}
  | .bBar_v t, .sameCol => {.zTile t}
  | .bBar_v _, .key (.vCandidate _) => {.z}
  | .u_h i, .nextCol => {.x i}
  | .u_h i, .sameCol => {.x i, .z}
  | .u_h _, .key .colStep => {.z}
  | .u_v j, .nextRow => {.y j}
  | .u_v j, .sameRow => {.y j, .z}
  | .u_v _, .key .rowStep => {.z}
  | .o_h i _, .nextCol => {.x i}
  | .o_h _ j, .sameRow => {.y j}
  | .o_h _ _, .key (.hSource _) => {.z}
  | .o_h _ _, .key .colStep => {.z}
  | .o_v _ j, .nextRow => {.y j}
  | .o_v i _, .sameCol => {.x i}
  | .o_v _ _, .key (.vSource _) => {.z}
  | .o_v _ _, .key .rowStep => {.z}
  | .oBar_h _, .nextCol => {.y 0}
  | .oBar_h _, .sameRow => {.y 0}
  | .oBar_h _, .key (.hSource _) => {.y 0}
  | .oBar_h _, .key .colStep => {.y 0}
  | .oBar_v _, .nextRow => {.x 0}
  | .oBar_v _, .sameCol => {.x 0}
  | .oBar_v _, .key (.vSource _) => {.x 0}
  | .oBar_v _, .key .rowStep => {.x 0}
  | _, _ => ∅

/-- Represented subset `E_a = {(u, χ) : χ ∈ S_a ∧ u ∉ B_χ(a)}` associated to state `a`. -/
def stateSet {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T) (a : StateName T m n) :
    Set (Marker T m n × WMMax T) :=
  {p | (a.role τ).HasMax p.2 ∧ p.1 ∉ blocklist τ a p.2}

/-- Definitional unfolding of `stateSet`. -/
lemma stateSet_def {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T) (a : StateName T m n) :
    stateSet τ a = {p | (a.role τ).HasMax p.2 ∧ p.1 ∉ blocklist τ a p.2} := by
  rfl

/-- Membership characterization for `stateSet τ a`. -/
@[simp, grind =]
lemma mem_stateSet_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} {p : Marker T m n × WMMax T} :
    p ∈ stateSet τ a ↔ (a.role τ).HasMax p.2 ∧ p.1 ∉ blocklist τ a p.2 := by
  rfl

/-! ### Response-Column Criterion (`lem:response-columns`) -/

/-- Sufficient blockwise condition for `E_d ⊆ E_a ∪ E_b`. -/
lemma stateSet_subset_union_of {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {d a b : StateName T m n}
    (hS : ∀ chi : WMMax T, (d.role τ).HasMax chi →
      (a.role τ).HasMax chi ∨ (b.role τ).HasMax chi)
    (hB : ∀ chi : WMMax T, (d.role τ).HasMax chi →
      ((a.role τ).HasMax chi → ¬ (b.role τ).HasMax chi →
        blocklist τ a chi ⊆ blocklist τ d chi) ∧
      ((b.role τ).HasMax chi → ¬ (a.role τ).HasMax chi →
        blocklist τ b chi ⊆ blocklist τ d chi) ∧
      ((a.role τ).HasMax chi → (b.role τ).HasMax chi →
        blocklist τ a chi ∩ blocklist τ b chi ⊆ blocklist τ d chi)) :
    stateSet τ d ⊆ stateSet τ a ∪ stateSet τ b := by
  rintro ⟨u, chi⟩ hmem
  obtain ⟨hd, hud⟩ := mem_stateSet_iff.mp hmem
  by_cases ha : (a.role τ).HasMax chi
  · by_cases hb : (b.role τ).HasMax chi
    · have hnot : u ∉ blocklist τ a chi ∩ blocklist τ b chi :=
        fun hmem' ↦ hud ((hB chi hd).2.2 ha hb hmem')
      rw [Set.mem_inter_iff, not_and_or] at hnot
      rcases hnot with hna | hnb
      · exact Or.inl (mem_stateSet_iff.mpr ⟨ha, hna⟩)
      · exact Or.inr (mem_stateSet_iff.mpr ⟨hb, hnb⟩)
    · exact Or.inl (mem_stateSet_iff.mpr ⟨ha, fun hua ↦ hud ((hB chi hd).1 ha hb hua)⟩)
  · rcases hS chi hd with ha' | hb
    · exact (ha ha').elim
    · exact Or.inr (mem_stateSet_iff.mpr ⟨hb, fun hub ↦ hud ((hB chi hd).2.1 hb ha hub)⟩)

/-- Characterization of `E_d ⊆ E_a ∪ E_b` when every supported block of `E_d` is populated. -/
theorem stateSet_subset_union_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {d a b : StateName T m n}
    (hpop : ∀ chi : WMMax T, (d.role τ).HasMax chi →
      ∃ u : Marker T m n, (u, chi) ∈ stateSet τ d) :
    stateSet τ d ⊆ stateSet τ a ∪ stateSet τ b ↔
      (∀ chi : WMMax T, (d.role τ).HasMax chi →
        (a.role τ).HasMax chi ∨ (b.role τ).HasMax chi) ∧
      (∀ chi : WMMax T, (d.role τ).HasMax chi →
        ((a.role τ).HasMax chi → ¬ (b.role τ).HasMax chi →
          blocklist τ a chi ⊆ blocklist τ d chi) ∧
        ((b.role τ).HasMax chi → ¬ (a.role τ).HasMax chi →
          blocklist τ b chi ⊆ blocklist τ d chi) ∧
        ((a.role τ).HasMax chi → (b.role τ).HasMax chi →
          blocklist τ a chi ∩ blocklist τ b chi ⊆ blocklist τ d chi)) := by
  refine ⟨fun hsub ↦ ⟨?_, ?_⟩, fun ⟨hS, hB⟩ ↦ stateSet_subset_union_of hS hB⟩
  · intro chi hd
    obtain ⟨u, hu⟩ := hpop chi hd
    rcases hsub hu with hua | hub
    · exact Or.inl (mem_stateSet_iff.mp hua).1
    · exact Or.inr (mem_stateSet_iff.mp hub).1
  · intro chi hd
    refine ⟨fun ha hnb u hua ↦ ?_, fun hb hna u hub ↦ ?_, fun ha hb u ⟨hua, hub⟩ ↦ ?_⟩
    · by_contra hud
      rcases hsub ((mem_stateSet_iff (p := (u, chi))).mpr ⟨hd, hud⟩) with h1 | h2
      · exact (mem_stateSet_iff.mp h1).2 hua
      · exact hnb (mem_stateSet_iff.mp h2).1
    · by_contra hud
      rcases hsub ((mem_stateSet_iff (p := (u, chi))).mpr ⟨hd, hud⟩) with h1 | h2
      · exact hna (mem_stateSet_iff.mp h1).1
      · exact (mem_stateSet_iff.mp h2).2 hub
    · by_contra hud
      rcases hsub ((mem_stateSet_iff (p := (u, chi))).mpr ⟨hd, hud⟩) with h1 | h2
      · exact (mem_stateSet_iff.mp h1).2 hua
      · exact (mem_stateSet_iff.mp h2).2 hub

/-! ### Support Properties (`lem:compressed-support`) -/

private lemma blocklist_two_outside {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T)
    (a : StateName T m n) (chi : WMMax T) :
    ∃ u₁ u₂ : Marker T m n, u₁ ≠ u₂ ∧ u₁ ∉ blocklist τ a chi ∧ u₂ ∉ blocklist τ a chi := by
  cases a with
  | p _ | q _ | u_h _ =>
    refine ⟨.y 0, .zTile (τ (0, 0)), by simp, ?_, ?_⟩ <;>
      rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t | t | t | t) <;> simp [blocklist]
  | v _ | w _ | u_v _ | oBar_h _ =>
    refine ⟨.x 0, .zTile (τ (0, 0)), by simp, ?_, ?_⟩ <;>
      rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t | t | t | t) <;> simp [blocklist]
  | oBar_v _ =>
    refine ⟨.y 0, .zTile (τ (0, 0)), by simp, ?_, ?_⟩ <;>
      rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t | t | t | t) <;> simp [blocklist]
  | r_h | s_h | r_v | s_v | f _ | cBar _ | lBar_h _ | bBar_h _ | lBar_v _ | bBar_v _ =>
    refine ⟨.x 0, .y 0, by simp, ?_, ?_⟩ <;>
      rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t | t | t | t) <;> simp [blocklist]
  | c _ _ | l_h _ _ | b_h _ _ | l_v _ _ | b_v _ _ | o_h _ _ | o_v _ _ =>
    rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t | t | t | t)
    · exact ⟨.y 0, .zTile (τ (0, 0)), by simp, by simp [blocklist], by simp [blocklist]⟩
    · exact ⟨.y 0, .zTile (τ (0, 0)), by simp, by simp [blocklist], by simp [blocklist]⟩
    all_goals exact ⟨.x 0, .zTile (τ (0, 0)), by simp, by simp [blocklist], by simp [blocklist]⟩

/-- Every represented set `E_a` is a proper subset of the compressed carrier. -/
theorem stateSet_ne_univ {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T)
    (a : StateName T m n) : stateSet τ a ≠ Set.univ := by
  have hmiss : ¬ (a.role τ).HasMax .tagCol ∨ ¬ (a.role τ).HasMax .tagRow := by
    cases a.role τ with
    | gen g => cases g <;> simp
    | _ => simp
  intro huniv
  rcases hmiss with h | h
  · have hmem : (.z, (.tagCol : WMMax T)) ∈ stateSet τ a := by rw [huniv]; trivial
    exact h (mem_stateSet_iff.mp hmem).1
  · have hmem : (.z, (.tagRow : WMMax T)) ∈ stateSet τ a := by rw [huniv]; trivial
    exact h (mem_stateSet_iff.mp hmem).1

/-- Every represented set `E_a` contains at least two distinct points. -/
theorem stateSet_two_points {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T)
    (a : StateName T m n) :
    ∃ p q : Marker T m n × WMMax T, p ∈ stateSet τ a ∧ q ∈ stateSet τ a ∧ p ≠ q := by
  obtain ⟨chi, hchi⟩ := (a.role τ).exists_hasMax
  obtain ⟨u₁, u₂, hne, hu₁, hu₂⟩ := blocklist_two_outside τ a chi
  exact ⟨(u₁, chi), (u₂, chi), mem_stateSet_iff.mpr ⟨hchi, hu₁⟩,
    mem_stateSet_iff.mpr ⟨hchi, hu₂⟩, fun h ↦ hne (congrArg Prod.fst h)⟩

/-- Every represented set `E_a` is nonempty. -/
theorem stateSet_nonempty {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T)
    (a : StateName T m n) : (stateSet τ a).Nonempty := by
  obtain ⟨p, _, hp, _⟩ := stateSet_two_points τ a
  exact ⟨p, hp⟩

/-- Projection onto `WMMax T` recovers the exact prescribed support `Max(λ(a))`. -/
theorem snd_image_stateSet {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T)
    (a : StateName T m n) :
    Prod.snd '' stateSet τ a = {chi : WMMax T | (a.role τ).HasMax chi} := by
  ext chi
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, chi'⟩, hp, rfl⟩
    exact (mem_stateSet_iff.mp hp).1
  · intro hchi
    obtain ⟨u, _, _, hu, _⟩ := blocklist_two_outside τ a chi
    exact ⟨(u, chi), mem_stateSet_iff.mpr ⟨hchi, hu⟩, rfl⟩

/-! ### Role Separation (`lem:compressed-separation`) -/

private lemma role_eq_col_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} : a.role τ = .col ↔ ∃ i, a = .p i := by cases a <;> simp

private lemma role_eq_colSep_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} : a.role τ = .colSep ↔ ∃ i, a = .q i := by cases a <;> simp

private lemma role_eq_row_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} : a.role τ = .row ↔ ∃ j, a = .v j := by cases a <;> simp

private lemma role_eq_rowSep_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} : a.role τ = .rowSep ↔ ∃ j, a = .w j := by cases a <;> simp

private lemma role_eq_notNextCol_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} : a.role τ = .notNextCol ↔ a = .r_h := by cases a <;> simp

private lemma role_eq_notSameCol_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} : a.role τ = .notSameCol ↔ a = .s_h := by cases a <;> simp

private lemma role_eq_notNextRow_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} : a.role τ = .notNextRow ↔ a = .r_v := by cases a <;> simp

private lemma role_eq_notSameRow_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} : a.role τ = .notSameRow ↔ a = .s_v := by cases a <;> simp

private lemma role_eq_cell_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} {t : T} :
    a.role τ = .cell t ↔ (∃ i j, a = .c i j ∧ τ (i, j) = t) ∨ a = .cBar t := by
  cases a <;> simp [eq_comm]

private lemma role_eq_provider_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} {g : WMGen T} : a.role τ = .provider g ↔ a = .f g := by
  cases a <;> simp [eq_comm]

private lemma role_eq_colStep_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} : a.role τ = .gen .colStep ↔ ∃ i, a = .u_h i := by cases a <;> simp

private lemma role_eq_rowStep_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} : a.role τ = .gen .rowStep ↔ ∃ j, a = .u_v j := by cases a <;> simp

private lemma role_eq_hSource_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} {t : T} :
    a.role τ = .gen (.hSource t) ↔ (∃ i j, a = .l_h i j ∧ τ (i, j) = t) ∨ a = .lBar_h t := by
  cases a <;> simp [eq_comm]

private lemma role_eq_hCandidate_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} {t : T} :
    a.role τ = .gen (.hCandidate t) ↔
      (∃ i j, a = .b_h i j ∧ τ (i, j) = t) ∨ a = .bBar_h t := by
  cases a <;> simp [eq_comm]

private lemma role_eq_vSource_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} {t : T} :
    a.role τ = .gen (.vSource t) ↔ (∃ i j, a = .l_v i j ∧ τ (i, j) = t) ∨ a = .lBar_v t := by
  cases a <;> simp [eq_comm]

private lemma role_eq_vCandidate_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} {t : T} :
    a.role τ = .gen (.vCandidate t) ↔
      (∃ i j, a = .b_v i j ∧ τ (i, j) = t) ∨ a = .bBar_v t := by
  cases a <;> simp [eq_comm]

private lemma role_eq_hExpected_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} {t : T} :
    a.role τ = .hExpected t ↔ (∃ i j, a = .o_h i j ∧ τ (i, j) = t) ∨ a = .oBar_h t := by
  cases a <;> simp [eq_comm]

private lemma role_eq_vExpected_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a : StateName T m n} {t : T} :
    a.role τ = .vExpected t ↔ (∃ i j, a = .o_v i j ∧ τ (i, j) = t) ∨ a = .oBar_v t := by
  cases a <;> simp [eq_comm]

private def IsSingletonMid {T : Type u} : WMMid T → Prop
  | .notNextCol | .notSameCol | .notNextRow | .notSameRow | .provider _ => True
  | _ => False

private lemma mid_hasMax_subset_cases {T : Type u} {r₁ r₂ : WMMid T} (hne : r₁ ≠ r₂)
    (hsub : ∀ chi : WMMax T, r₁.HasMax chi → r₂.HasMax chi) :
    (IsSingletonMid r₁ ∧ ¬ IsSingletonMid r₂) ∨
    (r₁ = .col ∧ r₂ = .colSep) ∨ (r₁ = .colSep ∧ r₂ = .col) ∨
    (r₁ = .row ∧ r₂ = .rowSep) ∨ (r₁ = .rowSep ∧ r₂ = .row) ∨
    (∃ t u : T, t ≠ u ∧ r₁ = .cell t ∧ r₂ = .cell u) := by
  cases r₁ with
  | col =>
    have h := hsub .tagCol (by simp)
    cases r₂ with | colSep => simp | gen g' => cases g' <;> simp_all | _ => simp_all
  | colSep =>
    have h := hsub .tagCol (by simp)
    cases r₂ with | col => simp | gen g' => cases g' <;> simp_all | _ => simp_all
  | notNextCol =>
    left; refine ⟨trivial, ?_⟩
    have h := hsub .nextCol (by simp)
    cases r₂ with
    | gen g' => cases g' <;> simp_all [IsSingletonMid]
    | _ => simp_all [IsSingletonMid]
  | notSameCol =>
    left; refine ⟨trivial, ?_⟩
    have h := hsub .sameCol (by simp)
    cases r₂ with
    | gen g' => cases g' <;> simp_all [IsSingletonMid]
    | _ => simp_all [IsSingletonMid]
  | row =>
    have h := hsub .tagRow (by simp)
    cases r₂ with | rowSep => simp | gen g' => cases g' <;> simp_all | _ => simp_all
  | rowSep =>
    have h := hsub .tagRow (by simp)
    cases r₂ with | row => simp | gen g' => cases g' <;> simp_all | _ => simp_all
  | notNextRow =>
    left; refine ⟨trivial, ?_⟩
    have h := hsub .nextRow (by simp)
    cases r₂ with
    | gen g' => cases g' <;> simp_all [IsSingletonMid]
    | _ => simp_all [IsSingletonMid]
  | notSameRow =>
    left; refine ⟨trivial, ?_⟩
    have h := hsub .sameRow (by simp)
    cases r₂ with
    | gen g' => cases g' <;> simp_all [IsSingletonMid]
    | _ => simp_all [IsSingletonMid]
  | cell t =>
    have h1 := hsub .sameCol (by simp)
    have h2 := hsub .nextCol (by simp)
    have h3 := hsub .sameRow (by simp)
    have h4 := hsub .nextRow (by simp)
    cases r₂ with
    | cell u => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨t, u, fun ht ↦ hne (by subst ht; rfl), rfl, rfl⟩))))
    | gen g' => cases g' <;> simp_all
    | _ => simp_all
  | hExpected t =>
    have h1 := hsub (.key (.hSource t)) (by simp)
    have h2 := hsub (.key .colStep) (by simp)
    cases r₂ with | gen g' => cases g' <;> simp_all | _ => simp_all
  | vExpected t =>
    have h1 := hsub (.key (.vSource t)) (by simp)
    have h2 := hsub (.key .rowStep) (by simp)
    cases r₂ with | gen g' => cases g' <;> simp_all | _ => simp_all
  | gen g =>
    rcases g with _ | _ | t | t | t | t
    · have h1 := hsub .sameCol (by simp)
      have h2 := hsub (.key .colStep) (by simp)
      cases r₂ with | gen g' => cases g' <;> simp_all | _ => simp_all
    · have h1 := hsub .sameRow (by simp)
      have h2 := hsub (.key .rowStep) (by simp)
      cases r₂ with | gen g' => cases g' <;> simp_all | _ => simp_all
    · have h1 := hsub .sameCol (by simp)
      have h2 := hsub (.key (.hSource t)) (by simp)
      cases r₂ with | gen g' => cases g' <;> simp_all | _ => simp_all
    · have h1 := hsub .nextCol (by simp)
      have h2 := hsub (.key (.hCandidate t)) (by simp)
      cases r₂ with | gen g' => cases g' <;> simp_all | _ => simp_all
    · have h1 := hsub .sameRow (by simp)
      have h2 := hsub (.key (.vSource t)) (by simp)
      cases r₂ with | gen g' => cases g' <;> simp_all | _ => simp_all
    · have h1 := hsub .nextRow (by simp)
      have h2 := hsub (.key (.vCandidate t)) (by simp)
      cases r₂ with | gen g' => cases g' <;> simp_all | _ => simp_all
  | provider g =>
    left; refine ⟨trivial, ?_⟩
    have h := hsub (.key g) (by simp)
    cases r₂ with
    | gen g' => cases g' <;> simp_all [IsSingletonMid]
    | _ => simp_all [IsSingletonMid]

private lemma blocklist_empty_of_isSingleton {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T)
    {a : StateName T m n} (hs : IsSingletonMid (a.role τ)) (chi : WMMax T) :
    blocklist τ a chi = ∅ := by
  cases a <;> simp_all [IsSingletonMid, blocklist]

private lemma blocklist_nonempty_of_not_isSingleton {T : Type u} {m n : ℕ}
    (τ : ZMod m × ZMod n → T) {b : StateName T m n} (hns : ¬ IsSingletonMid (b.role τ))
    {chi : WMMax T} (hmax : (b.role τ).HasMax chi) : (blocklist τ b chi).Nonempty := by
  cases b with
  | r_h | s_h | r_v | s_v | f _ => simp [IsSingletonMid] at hns
  | _ =>
    rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
      simp_all [blocklist]

private lemma stateSet_not_subset_of_role_ne_left {T : Type u} {m n : ℕ}
    {τ : ZMod m × ZMod n → T} {a b : StateName T m n} (hne : a.role τ ≠ b.role τ) :
    ¬ (stateSet τ a ⊆ stateSet τ b) := by
  intro hsub
  have hmax : ∀ chi : WMMax T, (a.role τ).HasMax chi → (b.role τ).HasMax chi := by
    intro chi hchi
    have himg : Prod.snd '' stateSet τ a ⊆ Prod.snd '' stateSet τ b := Set.image_mono hsub
    rw [snd_image_stateSet, snd_image_stateSet] at himg
    exact himg hchi
  rcases mid_hasMax_subset_cases hne hmax with
    ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨t, u, htu, ha, hb⟩
  · obtain ⟨chi, hchia⟩ := (a.role τ).exists_hasMax
    obtain ⟨u, hu⟩ := blocklist_nonempty_of_not_isSingleton τ hb (hmax chi hchia)
    have hua : (u, chi) ∈ stateSet τ a := by
      rw [mem_stateSet_iff, blocklist_empty_of_isSingleton τ ha]
      exact ⟨hchia, by simp⟩
    exact (mem_stateSet_iff.mp (hsub hua)).2 hu
  · obtain ⟨i, rfl⟩ := role_eq_col_iff.mp ha
    obtain ⟨k, rfl⟩ := role_eq_colSep_iff.mp hb
    have hmem : (.z, (.sameCol : WMMax T)) ∈ stateSet τ (.p i) := by simp [blocklist]
    have hmem' := hsub hmem
    simp [blocklist] at hmem'
  · obtain ⟨i, rfl⟩ := role_eq_colSep_iff.mp ha
    obtain ⟨k, rfl⟩ := role_eq_col_iff.mp hb
    have hmem : (.z, (.nextCol : WMMax T)) ∈ stateSet τ (.q i) := by simp [blocklist]
    have hmem' := hsub hmem
    simp [blocklist] at hmem'
  · obtain ⟨j, rfl⟩ := role_eq_row_iff.mp ha
    obtain ⟨l, rfl⟩ := role_eq_rowSep_iff.mp hb
    have hmem : (.z, (.sameRow : WMMax T)) ∈ stateSet τ (.v j) := by simp [blocklist]
    have hmem' := hsub hmem
    simp [blocklist] at hmem'
  · obtain ⟨j, rfl⟩ := role_eq_rowSep_iff.mp ha
    obtain ⟨l, rfl⟩ := role_eq_row_iff.mp hb
    have hmem : (.z, (.nextRow : WMMax T)) ∈ stateSet τ (.w j) := by simp [blocklist]
    have hmem' := hsub hmem
    simp [blocklist] at hmem'
  · rcases role_eq_cell_iff.mp ha with ⟨i, j, rfl, ht⟩ | rfl <;>
      rcases role_eq_cell_iff.mp hb with ⟨k, l, rfl, hu⟩ | rfl
    · have hijkl : (i, j) ≠ (k, l) := fun h ↦ htu (by rw [← ht, ← hu, h])
      by_cases hik : i = k
      · have hjl : j ≠ l := fun h ↦ hijkl (Prod.ext hik h)
        have hmem : (.y l, (.sameRow : WMMax T)) ∈ stateSet τ (.c i j) := by
          simp [blocklist, hjl.symm]
        have hmem' := hsub hmem
        simp [blocklist] at hmem'
      · have hmem : (.x k, (.sameCol : WMMax T)) ∈ stateSet τ (.c i j) := by
          simp [blocklist, Ne.symm hik]
        have hmem' := hsub hmem
        simp [blocklist] at hmem'
    · have hmem : (.zTile u, (.sameCol : WMMax T)) ∈ stateSet τ (.c i j) := by
        simp [blocklist]
      have hmem' := hsub hmem
      simp [blocklist] at hmem'
    · have hmem : (.x k, (.sameCol : WMMax T)) ∈ stateSet τ (.cBar t) := by
        simp [blocklist]
      have hmem' := hsub hmem
      simp [blocklist] at hmem'
    · have hmem : (.zTile u, (.sameCol : WMMax T)) ∈ stateSet τ (.cBar t) := by
        simp [blocklist, htu.symm]
      have hmem' := hsub hmem
      simp [blocklist] at hmem'

/-- Distinct Mid-roles yield inclusion-incomparable represented sets. -/
theorem stateSet_not_subset_of_role_ne {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a b : StateName T m n} (hne : a.role τ ≠ b.role τ) :
    ¬ (stateSet τ a ⊆ stateSet τ b) ∧ ¬ (stateSet τ b ⊆ stateSet τ a) :=
  ⟨stateSet_not_subset_of_role_ne_left hne, stateSet_not_subset_of_role_ne_left hne.symm⟩

/-! ### Partial Role Assignment and Verification of `(H0)–(H1)` (`prop:compressed-roles`) -/

/-- Partial role map assigning `root`, Max-roles on singletons, and `λ(a)` on `E_a`. -/
noncomputable def compressedRole {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T)
    (X : {X : Set (Marker T m n × WMMax T) // X.Nonempty}) : Option (WMRole T) := by
  classical
  exact if X.1 = Set.univ then some .root
    else if h : ∃ p, X.1 = {p} then some (.max h.choose.2)
    else if h : ∃ a : StateName T m n, X.1 = stateSet τ a then
      some (.mid (h.choose.role τ))
    else none

private lemma singleton_ne_univ {T : Type u} {m n : ℕ} (p : Marker T m n × WMMax T) :
    ({p} : Set (Marker T m n × WMMax T)) ≠ Set.univ := by
  intro h
  by_cases hp : p.2 = .sameCol
  · have hmem : (p.1, (.nextCol : WMMax T)) ∈ ({p} : Set _) := by rw [h]; trivial
    rw [Set.mem_singleton_iff, Prod.ext_iff] at hmem
    rw [hp] at hmem
    cases hmem.2
  · have hmem : (p.1, (.sameCol : WMMax T)) ∈ ({p} : Set _) := by rw [h]; trivial
    rw [Set.mem_singleton_iff, Prod.ext_iff] at hmem
    exact hp hmem.2.symm

/-- The full carrier `K` receives the root role. -/
@[simp]
theorem compressedRole_univ {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T) :
    compressedRole τ ⟨Set.univ, Set.univ_nonempty⟩ = some .root := by
  classical
  simp [compressedRole]

/-- Every singleton `{(u, χ)}` receives its second-coordinate Max-role `χ`. -/
@[simp]
theorem compressedRole_singleton {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T)
    (p : Marker T m n × WMMax T) :
    compressedRole τ ⟨{p}, Set.singleton_nonempty p⟩ = some (.max p.2) := by
  classical
  have hne : ({p} : Set (Marker T m n × WMMax T)) ≠ Set.univ := singleton_ne_univ p
  simp [compressedRole, hne]

/-- Each represented set `E_a` receives its prescribed Mid-role `λ(a)`. -/
@[simp]
theorem compressedRole_stateSet {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T)
    (a : StateName T m n) :
    compressedRole τ ⟨stateSet τ a, stateSet_nonempty τ a⟩ = some (.mid (a.role τ)) := by
  classical
  have hne : stateSet τ a ≠ Set.univ := stateSet_ne_univ τ a
  have hns : ¬ ∃ p : Marker T m n × WMMax T, stateSet τ a = {p} := by
    rintro ⟨p, hp⟩
    obtain ⟨q₁, q₂, hq₁, hq₂, hqne⟩ := stateSet_two_points τ a
    rw [hp] at hq₁ hq₂
    exact hqne (by rw [Set.mem_singleton_iff.mp hq₁, Set.mem_singleton_iff.mp hq₂])
  have hex : ∃ b : StateName T m n, stateSet τ a = stateSet τ b := ⟨a, rfl⟩
  have hrole : hex.choose.role τ = a.role τ := by
    by_contra hneRole
    exact stateSet_not_subset_of_role_ne_left hneRole hex.choose_spec.symm.subset
  simp [compressedRole, hne, hns, hex, hrole]

private lemma compressedRole_eq_some_cases {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {X : {X : Set (Marker T m n × WMMax T) // X.Nonempty}} {r : WMRole T}
    (hr : compressedRole τ X = some r) :
    (r = .root ∧ X.1 = Set.univ) ∨
    (∃ u : Marker T m n, ∃ x : WMMax T, r = .max x ∧ X.1 = {(u, x)}) ∨
    (∃ a : StateName T m n, r = .mid (a.role τ) ∧ X.1 = stateSet τ a) := by
  classical
  rw [compressedRole] at hr
  split_ifs at hr with h1 h2 h3
  · cases hr; exact Or.inl ⟨rfl, h1⟩
  · cases hr; exact Or.inr (Or.inl ⟨h2.choose.1, h2.choose.2, rfl, h2.choose_spec⟩)
  · cases hr; exact Or.inr (Or.inr ⟨h3.choose, rfl, h3.choose_spec⟩)

private lemma compressedRole_h1a {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T)
    (A : {X : Set (Marker T m n × WMMax T) // X.Nonempty}) (lam gam : WMRole T)
    (hA : compressedRole τ A = some lam) (hle : lam ≤ gam) :
    ∃ (C : Set (Marker T m n × WMMax T)) (hC : C.Nonempty),
      C ⊆ A.1 ∧ compressedRole τ ⟨C, hC⟩ = some gam := by
  rcases compressedRole_eq_some_cases hA with ⟨rfl, hAeq⟩ | ⟨u, x, rfl, hAeq⟩ | ⟨a, rfl, hAeq⟩
  · rcases gam with _ | m' | x
    · exact ⟨Set.univ, Set.univ_nonempty, hAeq ▸ Set.Subset.rfl, compressedRole_univ τ⟩
    · obtain ⟨a, ha⟩ := StateName.role_surjective τ m'
      refine ⟨stateSet τ a, stateSet_nonempty τ a, hAeq ▸ Set.subset_univ _, ?_⟩
      rw [compressedRole_stateSet, ha]
    · exact ⟨{(.z, x)}, Set.singleton_nonempty _, hAeq ▸ Set.subset_univ _,
        compressedRole_singleton τ (.z, x)⟩
  · rcases gam with _ | _ | x'
    · cases WMRole.le_root_iff.mp hle
    · exact (WMRole.not_max_le_mid x _ hle).elim
    · obtain rfl : x = x' := WMRole.max_le_max_iff.mp hle
      exact ⟨A.1, A.2, Set.Subset.rfl, hA⟩
  · rcases gam with _ | m' | x
    · cases WMRole.le_root_iff.mp hle
    · obtain rfl : a.role τ = m' := WMRole.mid_le_mid_iff.mp hle
      exact ⟨A.1, A.2, Set.Subset.rfl, hA⟩
    · have hmax : (a.role τ).HasMax x := WMRole.mid_le_max_iff.mp hle
      have himg : x ∈ Prod.snd '' stateSet τ a := by rw [snd_image_stateSet]; exact hmax
      obtain ⟨⟨u, x'⟩, hmem, rfl⟩ := himg
      refine ⟨{(u, x')}, Set.singleton_nonempty _, ?_, compressedRole_singleton τ (u, x')⟩
      rw [hAeq]
      exact Set.singleton_subset_iff.mpr hmem

private lemma compressedRole_h1b {T : Type u} {m n : ℕ} (τ : ZMod m × ZMod n → T)
    (A B : {X : Set (Marker T m n × WMMax T) // X.Nonempty}) (lam gam : WMRole T)
    (hA : compressedRole τ A = some lam) (hB : compressedRole τ B = some gam)
    (hBA : B.1 ⊆ A.1) : lam ≤ gam := by
  rcases compressedRole_eq_some_cases hA with ⟨rfl, hAeq⟩ | ⟨u, x, rfl, hAeq⟩ | ⟨a, rfl, hAeq⟩
  · exact WMRole.root_le gam
  · rcases compressedRole_eq_some_cases hB with ⟨rfl, hBeq⟩ | ⟨u', x', rfl, hBeq⟩ | ⟨b, rfl, hBeq⟩
    · exact (singleton_ne_univ (u, x) (Set.Subset.antisymm (Set.subset_univ _)
        (hBeq ▸ hAeq ▸ hBA))).elim
    · rw [hAeq, hBeq, Set.singleton_subset_singleton, Prod.ext_iff] at hBA
      exact le_of_eq (congrArg WMRole.max hBA.2.symm)
    · obtain ⟨p₁, p₂, hp₁, hp₂, hpne⟩ := stateSet_two_points τ b
      rw [← hBeq] at hp₁ hp₂
      have hp₁' := hAeq ▸ hBA hp₁
      have hp₂' := hAeq ▸ hBA hp₂
      exact (hpne (by rw [Set.mem_singleton_iff.mp hp₁', Set.mem_singleton_iff.mp hp₂'])).elim
  · rcases compressedRole_eq_some_cases hB with ⟨rfl, hBeq⟩ | ⟨u, x, rfl, hBeq⟩ | ⟨b, rfl, hBeq⟩
    · exact (stateSet_ne_univ τ a (Set.Subset.antisymm (Set.subset_univ _)
        (hBeq ▸ hAeq ▸ hBA))).elim
    · have hmem : (u, x) ∈ stateSet τ a := hAeq ▸ hBA (hBeq ▸ Set.mem_singleton (u, x))
      exact WMRole.mid_le_max_iff.mpr (mem_stateSet_iff.mp hmem).1
    · rw [hAeq, hBeq] at hBA
      have hrole : b.role τ = a.role τ := by
        by_contra hne
        exact stateSet_not_subset_of_role_ne_left hne hBA
      rw [hrole]

/-! ### Demand Responses `(D1)–(D7)` and Torus Realization (`thm:torus-realization`) -/

private def respStateOrdered {T : Type u} {m n : ℕ} :
    StateName T m n → StateName T m n → Option (StateName T m n)
  | .p i, .r_h => some (.q i)
  | .q i, .s_h => some (.p (i + 1))
  | .v j, .r_v => some (.w j)
  | .w j, .s_v => some (.v (j + 1))
  | .p i, .v j => some (.c i j)
  | .c i j, .f (.hSource _) => some (.l_h i j)
  | .cBar t, .f (.hSource _) => some (.lBar_h t)
  | .c i j, .f (.hCandidate _) => some (.b_h i j)
  | .cBar t, .f (.hCandidate _) => some (.bBar_h t)
  | .c i j, .f (.vSource _) => some (.l_v i j)
  | .cBar t, .f (.vSource _) => some (.lBar_v t)
  | .c i j, .f (.vCandidate _) => some (.b_v i j)
  | .cBar t, .f (.vCandidate _) => some (.bBar_v t)
  | .q i, .f .colStep => some (.u_h i)
  | .w j, .f .rowStep => some (.u_v j)
  | .l_h i j, .u_h k => some (if k = i then .o_h i j else .s_h)
  | .lBar_h _, .u_h _ => some .s_h
  | .l_v i j, .u_v k => some (if k = j then .o_v i j else .s_v)
  | .lBar_v _, .u_v _ => some .s_v
  | .o_h i _, .b_h k _ => some (if k = i + 1 then .s_v else .r_h)
  | .o_h _ _, .bBar_h _ => some .r_h
  | .oBar_h _, .b_h _ _ => some .r_h
  | .oBar_h _, .bBar_h _ => some .r_h
  | .o_v _ j, .b_v _ l => some (if l = j + 1 then .s_h else .r_v)
  | .o_v _ _, .bBar_v _ => some .r_v
  | .oBar_v _, .b_v _ _ => some .r_v
  | .oBar_v _, .bBar_v _ => some .r_v
  | _, _ => none

/-- Symmetric response state selector `ρ(a, b)` for demanded state pairs `(D1)–(D7)`. -/
def respState {T : Type u} {m n : ℕ}
    (a b : StateName T m n) : StateName T m n :=
  match respStateOrdered a b with
  | some d => d
  | none =>
    match respStateOrdered b a with
    | some d => d
    | none => .r_h

private lemma respStateOrdered_disjoint {T : Type u} {m n : ℕ} {a b d : StateName T m n}
    (h : respStateOrdered a b = some d) : respStateOrdered b a = none := by
  cases a <;> cases b <;> simp [respStateOrdered] at h ⊢

/-- Symmetry `ρ(a, b) = ρ(b, a)` of the state response selector. -/
theorem respState_symm {T : Type u} {m n : ℕ} (a b : StateName T m n) :
    respState a b = respState b a := by
  dsimp only [respState]
  cases ha : respStateOrdered a b with
  | some d => rw [respStateOrdered_disjoint ha]
  | none =>
    cases hb : respStateOrdered b a with
    | some d => rfl
    | none => rfl

private lemma symm_resp_iff {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {a b : StateName T m n} :
    (stateSet τ (respState a b) ⊆ stateSet τ a ∪ stateSet τ b ∧
      (respState a b).role τ ≠ a.role τ ∧ (respState a b).role τ ≠ b.role τ) ↔
    (stateSet τ (respState b a) ⊆ stateSet τ b ∪ stateSet τ a ∧
      (respState b a).role τ ≠ b.role τ ∧ (respState b a).role τ ≠ a.role τ) := by
  rw [respState_symm b a, Set.union_comm (stateSet τ b),
    @and_comm ((respState a b).role τ ≠ a.role τ) ((respState a b).role τ ≠ b.role τ)]

private lemma of_sym2_eq {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {x y : WMMid T} {a b : StateName T m n} (hxy : s(x, y) = s(a.role τ, b.role τ))
    (h : ∀ a' b' : StateName T m n, a'.role τ = x → b'.role τ = y →
      stateSet τ (respState a' b') ⊆ stateSet τ a' ∪ stateSet τ b' ∧
        (respState a' b').role τ ≠ a'.role τ ∧ (respState a' b').role τ ≠ b'.role τ) :
    stateSet τ (respState a b) ⊆ stateSet τ a ∪ stateSet τ b ∧
      (respState a b).role τ ≠ a.role τ ∧ (respState a b).role τ ≠ b.role τ := by
  rw [Sym2.eq_iff] at hxy
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact h a b hx.symm hy.symm
  · rw [symm_resp_iff]
    exact h b a hx.symm hy.symm

private lemma respState_eq_of_ordered {T : Type u} {m n : ℕ} {a b d : StateName T m n}
    (h : respStateOrdered a b = some d) : respState a b = d := by
  simp [respState, h]

private lemma singleton_mismatch_subset {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    {d a b : StateName T m n} {chi₀ : WMMax T}
    (hd : ∀ chi : WMMax T, (d.role τ).HasMax chi → chi = chi₀)
    (ha : (a.role τ).HasMax chi₀) (hb : (b.role τ).HasMax chi₀)
    (hdisj : Disjoint (blocklist τ a chi₀) (blocklist τ b chi₀)) :
    stateSet τ d ⊆ stateSet τ a ∪ stateSet τ b := by
  apply stateSet_subset_union_of
  · intro chi hchi; rw [hd chi hchi]; exact Or.inl ha
  · intro chi hchi
    obtain rfl : chi = chi₀ := hd chi hchi
    refine ⟨fun _ hnb ↦ (hnb hb).elim, fun _ hna ↦ (hna ha).elim, fun _ _ u ⟨hu1, hu2⟩ ↦ ?_⟩
    exact (Set.disjoint_left.mp hdisj hu1 hu2).elim

private lemma union_check_d1_col {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    (i : ZMod m) : stateSet τ (.q i) ⊆ stateSet τ (.p i) ∪ stateSet τ .r_h := by
  apply stateSet_subset_union_of
  · intro chi hchi; rcases chi <;> simp_all
  · intro chi hchi; rcases chi <;> simp_all [blocklist]

private lemma union_check_d1_colSep {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    (i : ZMod m) : stateSet τ (.p (i + 1)) ⊆ stateSet τ (.q i) ∪ stateSet τ .s_h := by
  apply stateSet_subset_union_of
  · intro chi hchi; rcases chi <;> simp_all
  · intro chi hchi; rcases chi <;> simp_all [blocklist]

private lemma union_check_d1_row {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    (j : ZMod n) : stateSet τ (.w j) ⊆ stateSet τ (.v j) ∪ stateSet τ .r_v := by
  apply stateSet_subset_union_of
  · intro chi hchi; rcases chi <;> simp_all
  · intro chi hchi; rcases chi <;> simp_all [blocklist]

private lemma union_check_d1_rowSep {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    (j : ZMod n) : stateSet τ (.v (j + 1)) ⊆ stateSet τ (.w j) ∪ stateSet τ .s_v := by
  apply stateSet_subset_union_of
  · intro chi hchi; rcases chi <;> simp_all
  · intro chi hchi; rcases chi <;> simp_all [blocklist]

private lemma union_check_d2 {T : Type u} {m n : ℕ} {τ : ZMod m × ZMod n → T}
    (i : ZMod m) (j : ZMod n) :
    stateSet τ (.c i j) ⊆ stateSet τ (.p i) ∪ stateSet τ (.v j) := by
  apply stateSet_subset_union_of
  · intro chi hchi; rcases chi <;> simp_all
  · intro chi hchi; rcases chi <;> simp_all [blocklist]

/-- Every demanded pair `(a, b)` maps under `respState` to a valid non-dominated response set. -/
theorem stateSet_respState_subset_union {T : Type u} {m n : ℕ}
    {D : WangSystem T} {τ : ZMod m × ZMod n → T} (hτ : IsTorusTiling D τ)
    {a b : StateName T m n} (hd : WMDemand D s(a.role τ, b.role τ)) :
    stateSet τ (respState a b) ⊆ stateSet τ a ∪ stateSet τ b ∧
      (respState a b).role τ ≠ a.role τ ∧ (respState a b).role τ ≠ b.role τ := by
  suffices h : ∀ d : Sym2 (WMMid T), WMDemand D d →
      ∀ a b : StateName T m n, d = s(a.role τ, b.role τ) →
        stateSet τ (respState a b) ⊆ stateSet τ a ∪ stateSet τ b ∧
          (respState a b).role τ ≠ a.role τ ∧ (respState a b).role τ ≠ b.role τ from
    h s(a.role τ, b.role τ) hd a b rfl
  rintro d hd a b hdxy
  rcases hd with _ | _ | _ | _ | _ | t | t | t | t | _ | _ | t | t | hh | hv
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain ⟨i, rfl⟩ := role_eq_col_iff.mp ha
    obtain rfl := role_eq_notNextCol_iff.mp hb
    rw [respState_eq_of_ordered (by rfl : respStateOrdered (.p i) .r_h = some (.q i))]
    exact ⟨union_check_d1_col i, by simp⟩
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain ⟨i, rfl⟩ := role_eq_colSep_iff.mp ha
    obtain rfl := role_eq_notSameCol_iff.mp hb
    rw [respState_eq_of_ordered (by rfl : respStateOrdered (.q i) .s_h = some (.p (i + 1)))]
    exact ⟨union_check_d1_colSep i, by simp⟩
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain ⟨j, rfl⟩ := role_eq_row_iff.mp ha
    obtain rfl := role_eq_notNextRow_iff.mp hb
    rw [respState_eq_of_ordered (by rfl : respStateOrdered (.v j) .r_v = some (.w j))]
    exact ⟨union_check_d1_row j, by simp⟩
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain ⟨j, rfl⟩ := role_eq_rowSep_iff.mp ha
    obtain rfl := role_eq_notSameRow_iff.mp hb
    rw [respState_eq_of_ordered (by rfl : respStateOrdered (.w j) .s_v = some (.v (j + 1)))]
    exact ⟨union_check_d1_rowSep j, by simp⟩
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain ⟨i, rfl⟩ := role_eq_col_iff.mp ha
    obtain ⟨j, rfl⟩ := role_eq_row_iff.mp hb
    rw [respState_eq_of_ordered (by rfl : respStateOrdered (.p i) (.v j) = some (.c i j))]
    exact ⟨union_check_d2 i j, by simp⟩
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain rfl := role_eq_provider_iff.mp hb
    rcases role_eq_cell_iff.mp ha with ⟨i, j, rfl, _⟩ | rfl
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.c i j) (.f (.hSource t)) = some (.l_h i j))]
      refine ⟨stateSet_subset_union_of ?_ ?_, by simp⟩ <;> intro chi hchi <;>
        rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
        simp_all [blocklist]
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.cBar t) (.f (.hSource t)) = some (.lBar_h t))]
      refine ⟨stateSet_subset_union_of ?_ ?_, by simp⟩ <;> intro chi hchi <;>
        rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
        simp_all [blocklist]
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain rfl := role_eq_provider_iff.mp hb
    rcases role_eq_cell_iff.mp ha with ⟨i, j, rfl, _⟩ | rfl
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.c i j) (.f (.hCandidate t)) = some (.b_h i j))]
      refine ⟨stateSet_subset_union_of ?_ ?_, by simp⟩ <;> intro chi hchi <;>
        rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
        simp_all [blocklist]
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.cBar t) (.f (.hCandidate t)) = some (.bBar_h t))]
      refine ⟨stateSet_subset_union_of ?_ ?_, by simp⟩ <;> intro chi hchi <;>
        rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
        simp_all [blocklist]
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain rfl := role_eq_provider_iff.mp hb
    rcases role_eq_cell_iff.mp ha with ⟨i, j, rfl, _⟩ | rfl
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.c i j) (.f (.vSource t)) = some (.l_v i j))]
      refine ⟨stateSet_subset_union_of ?_ ?_, by simp⟩ <;> intro chi hchi <;>
        rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
        simp_all [blocklist]
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.cBar t) (.f (.vSource t)) = some (.lBar_v t))]
      refine ⟨stateSet_subset_union_of ?_ ?_, by simp⟩ <;> intro chi hchi <;>
        rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
        simp_all [blocklist]
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain rfl := role_eq_provider_iff.mp hb
    rcases role_eq_cell_iff.mp ha with ⟨i, j, rfl, _⟩ | rfl
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.c i j) (.f (.vCandidate t)) = some (.b_v i j))]
      refine ⟨stateSet_subset_union_of ?_ ?_, by simp⟩ <;> intro chi hchi <;>
        rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
        simp_all [blocklist]
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.cBar t) (.f (.vCandidate t)) = some (.bBar_v t))]
      refine ⟨stateSet_subset_union_of ?_ ?_, by simp⟩ <;> intro chi hchi <;>
        rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
        simp_all [blocklist]
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain ⟨i, rfl⟩ := role_eq_colSep_iff.mp ha
    obtain rfl := role_eq_provider_iff.mp hb
    rw [respState_eq_of_ordered (by rfl : respStateOrdered (.q i) (.f .colStep) = some (.u_h i))]
    refine ⟨stateSet_subset_union_of ?_ ?_, by simp⟩ <;> intro chi hchi <;>
      rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
      simp_all [blocklist]
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain ⟨j, rfl⟩ := role_eq_rowSep_iff.mp ha
    obtain rfl := role_eq_provider_iff.mp hb
    rw [respState_eq_of_ordered (by rfl : respStateOrdered (.w j) (.f .rowStep) = some (.u_v j))]
    refine ⟨stateSet_subset_union_of ?_ ?_, by simp⟩ <;> intro chi hchi <;>
      rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
      simp_all [blocklist]
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain ⟨k, rfl⟩ := role_eq_colStep_iff.mp hb
    rcases role_eq_hSource_iff.mp ha with ⟨i, j, rfl, _⟩ | rfl
    · by_cases hki : k = i
      · subst hki
        rw [respState_eq_of_ordered (d := .o_h k j) (by simp [respStateOrdered])]
        refine ⟨stateSet_subset_union_of ?_ ?_, by simp⟩ <;> intro chi hchi <;>
          rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
          simp_all [blocklist]
      · rw [respState_eq_of_ordered (d := .s_h) (by simp [respStateOrdered, hki])]
        exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notSameCol _).mp h)
          (by simp) (by simp) (by simp [blocklist, Ne.symm hki]), by simp⟩
    · rw [respState_eq_of_ordered (by rfl : respStateOrdered (.lBar_h t) (.u_h k) = some .s_h)]
      exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notSameCol _).mp h)
        (by simp) (by simp) (by simp [blocklist]), by simp⟩
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    obtain ⟨k, rfl⟩ := role_eq_rowStep_iff.mp hb
    rcases role_eq_vSource_iff.mp ha with ⟨i, j, rfl, _⟩ | rfl
    · by_cases hkj : k = j
      · subst hkj
        rw [respState_eq_of_ordered (d := .o_v i k) (by simp [respStateOrdered])]
        refine ⟨stateSet_subset_union_of ?_ ?_, by simp⟩ <;> intro chi hchi <;>
          rcases chi with _ | _ | _ | _ | _ | _ | (_ | _ | t' | t' | t' | t') <;>
          simp_all [blocklist]
      · rw [respState_eq_of_ordered (d := .s_v) (by simp [respStateOrdered, hkj])]
        exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notSameRow _).mp h)
          (by simp) (by simp) (by simp [blocklist, Ne.symm hkj]), by simp⟩
    · rw [respState_eq_of_ordered (by rfl : respStateOrdered (.lBar_v t) (.u_v k) = some .s_v)]
      exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notSameRow _).mp h)
        (by simp) (by simp) (by simp [blocklist]), by simp⟩
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    rcases role_eq_hExpected_iff.mp ha with ⟨i, j, rfl, ht⟩ | rfl <;>
      rcases role_eq_hCandidate_iff.mp hb with ⟨k, l, rfl, hu⟩ | rfl
    · by_cases hk : k = i + 1
      · have hl : l ≠ j := by
          intro hlj
          rw [hk, hlj] at hu
          exact hh (by simpa [ht, hu] using ((isTorusTiling_iff.mp hτ).2.2 i j).1)
        rw [respState_eq_of_ordered (d := .s_v) (by simp [respStateOrdered, hk])]
        exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notSameRow _).mp h)
          (by simp) (by simp) (by simp [blocklist, hl.symm]), by simp⟩
      · have hki : k - 1 ≠ i := fun hsub ↦ hk (sub_eq_iff_eq_add.mp hsub)
        rw [respState_eq_of_ordered (d := .r_h) (by simp [respStateOrdered, hk])]
        exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notNextCol _).mp h)
          (by simp) (by simp) (by simp [blocklist, hki.symm]), by simp⟩
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.o_h i j) (.bBar_h _) = some .r_h)]
      exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notNextCol _).mp h)
        (by simp) (by simp) (by simp [blocklist]), by simp⟩
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.oBar_h _) (.b_h k l) = some .r_h)]
      exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notNextCol _).mp h)
        (by simp) (by simp) (by simp [blocklist]), by simp⟩
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.oBar_h _) (.bBar_h _) = some .r_h)]
      exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notNextCol _).mp h)
        (by simp) (by simp) (by simp [blocklist]), by simp⟩
  · refine of_sym2_eq hdxy fun a b ha hb ↦ ?_
    rcases role_eq_vExpected_iff.mp ha with ⟨i, j, rfl, ht⟩ | rfl <;>
      rcases role_eq_vCandidate_iff.mp hb with ⟨k, l, rfl, hu⟩ | rfl
    · by_cases hl : l = j + 1
      · have hk : k ≠ i := by
          intro hki
          rw [hki, hl] at hu
          exact hv (by simpa [ht, hu] using ((isTorusTiling_iff.mp hτ).2.2 i j).2)
        rw [respState_eq_of_ordered (d := .s_h) (by simp [respStateOrdered, hl])]
        exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notSameCol _).mp h)
          (by simp) (by simp) (by simp [blocklist, hk.symm]), by simp⟩
      · have hlj : l - 1 ≠ j := fun hsub ↦ hl (sub_eq_iff_eq_add.mp hsub)
        rw [respState_eq_of_ordered (d := .r_v) (by simp [respStateOrdered, hl])]
        exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notNextRow _).mp h)
          (by simp) (by simp) (by simp [blocklist, hlj.symm]), by simp⟩
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.o_v i j) (.bBar_v _) = some .r_v)]
      exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notNextRow _).mp h)
        (by simp) (by simp) (by simp [blocklist]), by simp⟩
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.oBar_v _) (.b_v k l) = some .r_v)]
      exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notNextRow _).mp h)
        (by simp) (by simp) (by simp [blocklist]), by simp⟩
    · rw [respState_eq_of_ordered
        (by rfl : respStateOrdered (.oBar_v _) (.bBar_v _) = some .r_v)]
      exact ⟨singleton_mismatch_subset (fun _ h ↦ (WMMid.hasMax_notNextRow _).mp h)
        (by simp) (by simp) (by simp [blocklist]), by simp⟩

/-- Finite realization of `WM(D)` constructed on `Marker T m n × WMMax T` from a torus tiling
`τ : ZMod m × ZMod n → T`. -/
noncomputable def torusTiling_realization {T : Type u} [Finite T] {m n : ℕ}
    {D : WangSystem T} {τ : ZMod m × ZMod n → T} (hτ : IsTorusTiling D τ) :
    @WMRealization T D (Marker T m n × WMMax T)
      (compressed_carrier_finite (isTorusTiling_iff.mp hτ).1 (isTorusTiling_iff.mp hτ).2.1)
      inferInstance := by
  let : Finite (Marker T m n × WMMax T) :=
    compressed_carrier_finite (isTorusTiling_iff.mp hτ).1 (isTorusTiling_iff.mp hτ).2.1
  exact
    { role := compressedRole τ
      h0_univ := compressedRole_univ τ
      h0_singleton := fun k ↦ ⟨k.2, compressedRole_singleton τ k⟩
      h1a := compressedRole_h1a τ
      h1b := compressedRole_h1b τ
      h2 := fun lam gam hd X Y hX hY ↦ by
        obtain ⟨a, ha, hXeq⟩ : ∃ a : StateName T m n, a.role τ = lam ∧ X.1 = stateSet τ a := by
          rcases compressedRole_eq_some_cases hX with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨a, h, hXeq⟩
          · cases h
          · cases h
          · exact ⟨a, (WMRole.mid.inj h).symm, hXeq⟩
        obtain ⟨b, hb, hYeq⟩ : ∃ b : StateName T m n, b.role τ = gam ∧ Y.1 = stateSet τ b := by
          rcases compressedRole_eq_some_cases hY with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨b, h, hYeq⟩
          · cases h
          · cases h
          · exact ⟨b, (WMRole.mid.inj h).symm, hYeq⟩
        have hd' : WMDemand D s(a.role τ, b.role τ) := by rwa [ha, hb]
        obtain ⟨hsub, hne1, hne2⟩ := stateSet_respState_subset_union hτ hd'
        refine ⟨stateSet τ (respState a b), stateSet_nonempty τ _,
          .mid ((respState a b).role τ), ?_, compressedRole_stateSet τ _, ?_, ?_⟩
        · rwa [hXeq, hYeq]
        · rw [← ha, WMRole.mid_le_mid_iff]
          exact hne1.symm
        · rw [← hb, WMRole.mid_le_mid_iff]
          exact hne2.symm }

/-- Exact cardinality `(m + n + |T| + 1)(4|T| + 8)` of the compressed realization carrier. -/
theorem card_torusTiling_carrier {T : Type u} [Fintype T] {m n : ℕ} [NeZero m] [NeZero n] :
    Fintype.card (Marker T m n × WMMax T) =
      (m + n + Fintype.card T + 1) * (4 * Fintype.card T + 8) :=
  card_compressed_carrier

/-- Every finite torus-tiling Wang system `D` admits a finite realization of `WM(D)`. -/
theorem torusTiling_hasFiniteRealization {T : Type u} [Finite T] {D : WangSystem T}
    (hD : TilesTorus D) : HasFiniteRealization D := by
  obtain ⟨m, n, τ, hτ⟩ := tilesTorus_iff.mp hD
  let : Finite (Marker T m n × WMMax T) :=
    compressed_carrier_finite (isTorusTiling_iff.mp hτ).1 (isTorusTiling_iff.mp hτ).2.1
  exact hasFiniteRealization_of_realization (torusTiling_realization hτ)

end Papers.arxiv_2609_11576
