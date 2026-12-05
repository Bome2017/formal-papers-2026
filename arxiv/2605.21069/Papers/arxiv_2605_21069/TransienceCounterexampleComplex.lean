module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21069.TransienceCriteria

/-!
# Non-Pure `2`-Dimensional Coned Binary-Tree Weighted Simplicial Complex

Constructs the underlying `2`-dimensional locally summable weighted simplicial complex
`(binComplex, binWeight)` used to exhibit the source erratum in Theorem 5.5(a)
(`README.md#formalization-notes`):

- `BinTreeVert`: vertex set consisting of an isolated vertex `.iso`, two root edge endpoints
  `.vL, .vR`, and midpoint vertices `.mid w` indexed by binary words `w : List Bool`.
- `binEdge` / `binEdgeSet`: recursive binary subdivision of the root edge `(.vL, .vR)`, where
  each edge `e_w = (a_w, b_w)` splits into `e_{false :: w} = (a_w, .mid w)` and
  `e_{true :: w} = (.mid w, b_w)` across the triangle `binTri w = {a_w, b_w, .mid w}`.
- `binComplex`: non-pure `2`-dimensional simplicial complex formed by `{.iso}` together with all
  nonempty faces of `binTri w` (`w : List Bool`).
- `binWeight` / `binComplexWeighted`: locally summable weights assigning `(1/2)^{|w|}` to
  `1`-simplices `binEdgeSet w` and `4^{|w|}` to `2`-simplices `binTri w`, together with
  `binCoboundary`.

## Main declarations

- `Papers.arxiv_2605_21069.BinTreeVert`, `Papers.arxiv_2605_21069.binEdge`,
  `Papers.arxiv_2605_21069.binEdgeSet`, `Papers.arxiv_2605_21069.binTri`.
- `Papers.arxiv_2605_21069.binComplex`, `Papers.arxiv_2605_21069.binWeight`,
  `Papers.arxiv_2605_21069.binComplexWeighted`, `Papers.arxiv_2605_21069.binCoboundary`.
- `Papers.arxiv_2605_21069.bin_dim_two`, `Papers.arxiv_2605_21069.bin_iso_link_empty`.

## Source correspondence

- Supports `Papers.arxiv_2605_21069.theorem_5_5_a_counterexample`
  (`README.md#formalization-notes`, Section 5.3,
  Theorem 5.5(a)).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2605_21069

open scoped Papers.arxiv_2605_21069 Papers.arxiv_2605_21069.WeightedGraph

/-! ### 1. Vertices, binary edge subdivision, and triangles -/

/-- Vertices of the coned binary-tree `2`-complex together with an isolated vertex `.iso`. -/
inductive BinTreeVert : Type
  | iso
  | vL
  | vR
  | mid (w : List Bool)
  deriving DecidableEq

/-- Explicit equivalence between `BinTreeVert` and `Unit ⊕ Unit ⊕ Unit ⊕ List Bool`. -/
def binVertEquiv : BinTreeVert ≃ Unit ⊕ Unit ⊕ Unit ⊕ List Bool where
  toFun
    | .iso => Sum.inl ()
    | .vL => Sum.inr (Sum.inl ())
    | .vR => Sum.inr (Sum.inr (Sum.inl ()))
    | .mid w => Sum.inr (Sum.inr (Sum.inr w))
  invFun
    | Sum.inl () => .iso
    | Sum.inr (Sum.inl ()) => .vL
    | Sum.inr (Sum.inr (Sum.inl ())) => .vR
    | Sum.inr (Sum.inr (Sum.inr w)) => .mid w
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ <;> rfl

/-- Linear order on `BinTreeVert` induced by `binVertEquiv` for `alternatingCoboundary`. -/
@[instance_reducible]
def binLinearOrder : LinearOrder BinTreeVert :=
  @LinearOrder.lift' BinTreeVert ℕ _
    (Encodable.ofEquiv _ binVertEquiv).encode
    (Encodable.ofEquiv _ binVertEquiv).encode_injective

/-- Tree depth of a vertex in `BinTreeVert`. -/
def binVertDepth : BinTreeVert → ℕ
  | .iso => 0
  | .vL => 0
  | .vR => 0
  | .mid w => w.length + 1

/-- Ordered endpoints `(a_w, b_w)` of the `1`-simplex indexed by `w : List Bool`. -/
def binEdge : List Bool → BinTreeVert × BinTreeVert
  | [] => (.vL, .vR)
  | false :: w => ((binEdge w).1, .mid w)
  | true :: w => (.mid w, (binEdge w).2)

@[simp] theorem binEdge_nil : binEdge [] = (.vL, .vR) := rfl
@[simp] theorem binEdge_false (w : List Bool) :
    binEdge (false :: w) = ((binEdge w).1, .mid w) := rfl
@[simp] theorem binEdge_true (w : List Bool) :
    binEdge (true :: w) = (.mid w, (binEdge w).2) := rfl

/-- Unordered `2`-element vertex set `{a_w, b_w}` of edge `w : List Bool`. -/
def binEdgeSet (w : List Bool) : Finset BinTreeVert :=
  {(binEdge w).1, (binEdge w).2}

@[simp] theorem binEdgeSet_def (w : List Bool) :
    binEdgeSet w = {(binEdge w).1, (binEdge w).2} := rfl

/-- The `3`-element vertex set `{a_w, b_w, .mid w}` of the `2`-simplex at `w : List Bool`. -/
def binTri (w : List Bool) : Finset BinTreeVert :=
  {(binEdge w).1, (binEdge w).2, .mid w}

@[simp] theorem binTri_def (w : List Bool) :
    binTri w = {(binEdge w).1, (binEdge w).2, .mid w} := rfl

private theorem binEdge_depth_and_ne (w : List Bool) :
    binVertDepth (binEdge w).1 ≤ w.length ∧
    binVertDepth (binEdge w).2 ≤ w.length ∧
    (binEdge w).1 ≠ (binEdge w).2 ∧
    (binEdge w).1 ≠ .iso ∧
    (binEdge w).2 ≠ .iso := by
  induction w with
  | nil =>
    refine ⟨le_rfl, le_rfl, ?_, ?_, ?_⟩ <;> decide
  | cons b w ih =>
    rcases ih with ⟨hd1, hd2, hne, hiso1, hiso2⟩
    cases b
    · simp only [binEdge, binVertDepth, List.length_cons]
      refine ⟨Nat.le_succ_of_le hd1, le_rfl, ?_, hiso1, fun h ↦ by cases h⟩
      intro h
      rw [h] at hd1
      simp only [binVertDepth] at hd1
      omega
    · simp only [binEdge, binVertDepth, List.length_cons]
      refine ⟨le_rfl, Nat.le_succ_of_le hd2, ?_, ?_, hiso2⟩
      · intro h
        rw [← h] at hd2
        simp only [binVertDepth] at hd2
        omega
      · intro h
        cases h

theorem binEdge_fst_ne_snd (w : List Bool) : (binEdge w).1 ≠ (binEdge w).2 :=
  (binEdge_depth_and_ne w).2.2.1

private theorem mid_ne_binEdge (w : List Bool) :
    BinTreeVert.mid w ≠ (binEdge w).1 ∧ BinTreeVert.mid w ≠ (binEdge w).2 := by
  obtain ⟨hd1, hd2, _, _, _⟩ := binEdge_depth_and_ne w
  exact ⟨fun h ↦ by rw [← h] at hd1; simp [binVertDepth] at hd1,
    fun h ↦ by rw [← h] at hd2; simp [binVertDepth] at hd2⟩

theorem binEdgeSet_card (w : List Bool) : (binEdgeSet w).card = 2 :=
  Finset.card_pair (binEdge_fst_ne_snd w)

theorem binTri_card (w : List Bool) : (binTri w).card = 3 := by
  obtain ⟨hd1, hd2, hne, _, _⟩ := binEdge_depth_and_ne w
  have h1m : (binEdge w).1 ≠ .mid w := (mid_ne_binEdge w).1.symm
  have h2m : (binEdge w).2 ≠ .mid w := (mid_ne_binEdge w).2.symm
  simp only [binTri]
  rw [Finset.card_insert_of_notMem, Finset.card_pair h2m]
  simp [hne, h1m]

private theorem mem_binEdgeSet_depth_le {w : List Bool} {x : BinTreeVert} (hx : x ∈ binEdgeSet w) :
    binVertDepth x ≤ w.length := by
  simp only [binEdgeSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact (binEdge_depth_and_ne w).1
  · exact (binEdge_depth_and_ne w).2.1

private theorem mid_eq_binEdge_fst_iff (u w : List Bool) :
    BinTreeVert.mid u = (binEdge w).1 ↔ ∃ k : ℕ, w = List.replicate k false ++ true :: u := by
  induction w with
  | nil =>
    simp [binEdge]
  | cons b w ih =>
    cases b
    · simp only [binEdge]
      rw [ih]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k + 1, rfl⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hk
          exact ⟨k, hk⟩
    · simp only [binEdge, BinTreeVert.mid.injEq]
      constructor
      · rintro rfl
        exact ⟨0, rfl⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; exact hk.symm
        | succ k => simp [List.replicate_succ] at hk

private theorem mid_eq_binEdge_snd_iff (u w : List Bool) :
    BinTreeVert.mid u = (binEdge w).2 ↔ ∃ k : ℕ, w = List.replicate k true ++ false :: u := by
  induction w with
  | nil =>
    simp [binEdge]
  | cons b w ih =>
    cases b
    · simp only [binEdge, BinTreeVert.mid.injEq]
      constructor
      · rintro rfl
        exact ⟨0, rfl⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; exact hk.symm
        | succ k => simp [List.replicate_succ] at hk
    · simp only [binEdge]
      rw [ih]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k + 1, rfl⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hk
          exact ⟨k, hk⟩

private theorem mid_mem_binEdgeSet_iff (u w : List Bool) :
    BinTreeVert.mid u ∈ binEdgeSet w ↔
      (∃ k : ℕ, w = List.replicate k false ++ true :: u) ∨
      (∃ k : ℕ, w = List.replicate k true ++ false :: u) := by
  simp only [binEdgeSet, Finset.mem_insert, Finset.mem_singleton,
    mid_eq_binEdge_fst_iff, mid_eq_binEdge_snd_iff]

theorem binEdgeSet_injective : Function.Injective binEdgeSet := by
  intro w₁ w₂ heq
  cases w₁ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons b₂ w₂ =>
      have hm : BinTreeVert.mid w₂ ∈ binEdgeSet (b₂ :: w₂) := by
        cases b₂ <;> simp [binEdgeSet, binEdge]
      rw [← heq] at hm
      simp [binEdgeSet, binEdge] at hm
  | cons b₁ w₁ =>
    have hm₁ : BinTreeVert.mid w₁ ∈ binEdgeSet (b₁ :: w₁) := by
      cases b₁ <;> simp [binEdgeSet, binEdge]
    rw [heq] at hm₁
    rcases (mid_mem_binEdgeSet_iff w₁ w₂).mp hm₁ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · cases k with
      | zero =>
        cases b₁ with
        | false =>
          exfalso
          have h1 : (binEdge w₁).1 ∈ binEdgeSet (false :: w₁) := by simp [binEdgeSet, binEdge]
          rw [heq] at h1
          simp only [List.replicate_zero, List.nil_append, binEdgeSet, binEdge,
            Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h1 | h1
          · have hd := (binEdge_depth_and_ne w₁).1
            rw [h1] at hd; simp [binVertDepth] at hd
          · exact binEdge_fst_ne_snd w₁ h1
        | true => rfl
      | succ k =>
        exfalso
        have hm₂ : BinTreeVert.mid (List.replicate k false ++ true :: w₁) ∈
            binEdgeSet (List.replicate (k + 1) false ++ true :: w₁) := by
          simp only [List.replicate_succ, List.cons_append, binEdgeSet, binEdge,
            Finset.mem_insert, Finset.mem_singleton, or_true]
        rw [← heq] at hm₂
        have hd := mem_binEdgeSet_depth_le hm₂
        simp [binVertDepth] at hd
        omega
    · cases k with
      | zero =>
        cases b₁ with
        | false => rfl
        | true =>
          exfalso
          have h1 : (binEdge w₁).2 ∈ binEdgeSet (true :: w₁) := by simp [binEdgeSet, binEdge]
          rw [heq] at h1
          simp only [List.replicate_zero, List.nil_append, binEdgeSet, binEdge,
            Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h1 | h1
          · exact binEdge_fst_ne_snd w₁ h1.symm
          · have hd := (binEdge_depth_and_ne w₁).2.1
            rw [h1] at hd; simp [binVertDepth] at hd
      | succ k =>
        exfalso
        have hm₂ : BinTreeVert.mid (List.replicate k true ++ false :: w₁) ∈
            binEdgeSet (List.replicate (k + 1) true ++ false :: w₁) := by
          simp only [List.replicate_succ, List.cons_append, binEdgeSet, binEdge,
            Finset.mem_insert, Finset.mem_singleton, true_or]
        rw [← heq] at hm₂
        have hd := mem_binEdgeSet_depth_le hm₂
        simp [binVertDepth] at hd
        omega

private theorem mid_mem_binTri_length_le {w₁ w₂ : List Bool}
    (hm : BinTreeVert.mid w₁ ∈ binTri w₂) : w₁.length ≤ w₂.length := by
  simp only [binTri, Finset.mem_insert, Finset.mem_singleton, BinTreeVert.mid.injEq] at hm
  rcases hm with h | h | rfl
  · have hd := (binEdge_depth_and_ne w₂).1; rw [← h] at hd; simp [binVertDepth] at hd; omega
  · have hd := (binEdge_depth_and_ne w₂).2.1; rw [← h] at hd; simp [binVertDepth] at hd; omega
  · exact le_rfl

theorem binTri_injective : Function.Injective binTri := by
  intro w₁ w₂ heq
  have hle1 : w₁.length ≤ w₂.length := mid_mem_binTri_length_le (heq ▸ by simp [binTri])
  have hle2 : w₂.length ≤ w₁.length := mid_mem_binTri_length_le (heq.symm ▸ by simp [binTri])
  have hm : BinTreeVert.mid w₁ ∈ binTri w₂ := heq ▸ by simp [binTri]
  simp only [binTri, Finset.mem_insert, Finset.mem_singleton, BinTreeVert.mid.injEq] at hm
  rcases hm with h | h | rfl
  · exfalso; have hd := (binEdge_depth_and_ne w₂).1; rw [← h] at hd
    simp [binVertDepth] at hd; omega
  · exfalso; have hd := (binEdge_depth_and_ne w₂).2.1; rw [← h] at hd
    simp [binVertDepth] at hd; omega
  · rfl

/-! ### 2. Non-pure `2`-complex, locally summable weights, and coboundary -/

/-- Non-pure `2`-dimensional abstract simplicial complex on `BinTreeVert`: an isolated vertex
`{.iso}` together with all nonempty faces of the triangles `binTri w`. -/
def binComplex : PreAbstractSimplicialComplex BinTreeVert where
  faces := {s : Finset BinTreeVert | s = {.iso} ∨
    ∃ w : List Bool, s ⊆ binTri w ∧ s.Nonempty}
  isRelLowerSet_faces := by
    rintro σ hσ
    refine ⟨?_, ?_⟩
    · change σ = {.iso} ∨ ∃ w, σ ⊆ binTri w ∧ σ.Nonempty at hσ
      rcases hσ with rfl | ⟨_, _, hne⟩
      · exact Finset.singleton_nonempty BinTreeVert.iso
      · exact hne
    · rintro τ hτσ hτ
      change τ = {.iso} ∨ ∃ w, τ ⊆ binTri w ∧ τ.Nonempty
      change σ = {.iso} ∨ ∃ w, σ ⊆ binTri w ∧ σ.Nonempty at hσ
      rcases hσ with rfl | ⟨w, hsub, _⟩
      · left
        exact Finset.eq_of_subset_of_card_le hτσ
          (by rw [Finset.card_singleton]; exact Finset.card_pos.mpr hτ)
      · right
        exact ⟨w, hτσ.trans hsub, hτ⟩

theorem mem_binComplex_iff {s : Finset BinTreeVert} :
    s ∈ binComplex.faces ↔ s = {.iso} ∨ ∃ w : List Bool, s ⊆ binTri w ∧ s.Nonempty :=
  Iff.rfl

private theorem card_two_subset_binTri_iff {s : Finset BinTreeVert} {w : List Bool}
    (hcard : s.card = 2) (hsub : s ⊆ binTri w) :
    s = binEdgeSet w ∨ s = binEdgeSet (false :: w) ∨ s = binEdgeSet (true :: w) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ binTri w := hsub (by simp)
  have hb : b ∈ binTri w := hsub (by simp)
  simp only [binTri, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact False.elim (hab rfl)
  · left; rfl
  · right; left; rfl
  · left; exact Finset.pair_comm _ _
  · exact False.elim (hab rfl)
  · right; right; exact Finset.pair_comm _ _
  · right; left; exact Finset.pair_comm _ _
  · right; right; rfl
  · exact False.elim (hab rfl)

theorem card_two_mem_binComplex_iff {s : Finset BinTreeVert} (hcard : s.card = 2) :
    s ∈ binComplex.faces ↔ ∃ w : List Bool, s = binEdgeSet w := by
  constructor
  · intro hmem
    rw [mem_binComplex_iff] at hmem
    rcases hmem with rfl | ⟨w, hsub, _⟩
    · simp at hcard
    · rcases card_two_subset_binTri_iff hcard hsub with rfl | rfl | rfl
      · exact ⟨w, rfl⟩
      · exact ⟨false :: w, rfl⟩
      · exact ⟨true :: w, rfl⟩
  · rintro ⟨w, rfl⟩
    rw [mem_binComplex_iff]
    right
    refine ⟨w, ?_, ⟨(binEdge w).1, by simp [binEdgeSet]⟩⟩
    intro z hz
    simp only [binEdgeSet, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [binTri]

theorem card_three_mem_binComplex_iff {s : Finset BinTreeVert} (hcard : s.card = 3) :
    s ∈ binComplex.faces ↔ ∃ w : List Bool, s = binTri w := by
  constructor
  · intro hmem
    rw [mem_binComplex_iff] at hmem
    rcases hmem with rfl | ⟨w, hsub, _⟩
    · simp at hcard
    · refine ⟨w, Finset.eq_of_subset_of_card_le hsub ?_⟩
      rw [hcard, binTri_card]
  · rintro ⟨w, rfl⟩
    rw [mem_binComplex_iff]
    right
    exact ⟨w, Finset.Subset.rfl, ⟨(binEdge w).1, by simp [binTri]⟩⟩

/-- Positive weight assignment `m : Finset BinTreeVert → ℝ`: `1` on `{.iso}` and `∅`,
`(1/2)^{|w| + 1}` on `{.mid w}`, `(1/2)^{|w|}` on `binEdgeSet w`, and `4^{|w|}` on `binTri w`. -/
def binWeight (s : Finset BinTreeVert) : ℝ := by
  classical
  exact if h2 : ∃ w : List Bool, s = binEdgeSet w then
    (1 / 2 : ℝ) ^ (Classical.choose h2).length
  else if h3 : ∃ w : List Bool, s = binTri w then
    (4 : ℝ) ^ (Classical.choose h3).length
  else if hv : ∃ w : List Bool, s = {.mid w} then
    (1 / 2 : ℝ) ^ ((Classical.choose hv).length + 1)
  else
    1

theorem binWeight_edge (w : List Bool) :
    binWeight (binEdgeSet w) = (1 / 2 : ℝ) ^ w.length := by
  classical
  have h2 : ∃ u : List Bool, binEdgeSet w = binEdgeSet u := ⟨w, rfl⟩
  unfold binWeight
  rw [dite_eq_left]
  · rw [binEdgeSet_injective (Classical.choose_spec h2).symm]
  · exact h2

theorem binWeight_tri (w : List Bool) :
    binWeight (binTri w) = (4 : ℝ) ^ w.length := by
  classical
  have hn2 : ¬ ∃ u : List Bool, binTri w = binEdgeSet u := by
    rintro ⟨u, hu⟩
    have h := congrArg Finset.card hu
    rw [binTri_card, binEdgeSet_card] at h
    omega
  have h3 : ∃ u : List Bool, binTri w = binTri u := ⟨w, rfl⟩
  unfold binWeight
  rw [dite_eq_right hn2, dite_eq_left]
  · rw [binTri_injective (Classical.choose_spec h3).symm]
  · exact h3

theorem binWeight_pos (s : Finset BinTreeVert) : 0 < binWeight s := by
  classical
  unfold binWeight
  split_ifs <;> positivity

theorem bin_activeSimplices_eq :
    activeSimplices binComplex binWeight = binComplex.faces := by
  classical
  rw [activeSimplices_def, ite_eq_right]
  intro hsum
  have hmid (w : List Bool) : ({.mid w} : Finset BinTreeVert) ∈ binComplex := by
    change ({.mid w} : Finset BinTreeVert) ∈ binComplex.faces
    rw [mem_binComplex_iff]
    right
    exact ⟨w, by simp [binTri], Finset.singleton_nonempty _⟩
  let f : List Bool → {x : BinTreeVert // ({x} : Finset BinTreeVert) ∈ binComplex} :=
    fun w ↦ ⟨.mid w, hmid w⟩
  have hf_inj : Function.Injective f := fun w₁ w₂ h ↦
    BinTreeVert.mid.inj (congrArg Subtype.val h)
  have hsub : Summable (fun w : List Bool ↦ binWeight ({.mid w} : Finset BinTreeVert)) :=
    hsum.comp_injective hf_inj
  have hval (w : List Bool) :
      binWeight ({.mid w} : Finset BinTreeVert) = (1 / 2 : ℝ) ^ (w.length + 1) := by
    have hn2 : ¬ ∃ u, ({.mid w} : Finset BinTreeVert) = binEdgeSet u := by
      rintro ⟨u, hu⟩; have h := congrArg Finset.card hu; rw [binEdgeSet_card] at h; simp at h
    have hn3 : ¬ ∃ u, ({.mid w} : Finset BinTreeVert) = binTri u := by
      rintro ⟨u, hu⟩; have h := congrArg Finset.card hu; rw [binTri_card] at h; simp at h
    have hv : ∃ u, ({.mid w} : Finset BinTreeVert) = {.mid u} := ⟨w, rfl⟩
    unfold binWeight
    rw [dite_eq_right hn2, dite_eq_right hn3, dite_eq_left]
    · have hu : Classical.choose hv = w :=
        BinTreeVert.mid.inj (Finset.singleton_injective (Classical.choose_spec hv).symm)
      rw [hu]
    · exact hv
  rw [funext hval] at hsub
  have hfib : Summable (fun k : ℕ ↦ ∑' p : {w : List Bool // w.length = k},
      (1 / 2 : ℝ) ^ (p.1.length + 1)) :=
    ((Equiv.sigmaFiberEquiv List.length).summable_iff.mpr hsub).sigma
  have hconst : (fun k : ℕ ↦ ∑' p : {w : List Bool // w.length = k},
      (1 / 2 : ℝ) ^ (p.1.length + 1)) = fun _ : ℕ ↦ (1 / 2 : ℝ) := by
    ext k
    have hfin : Fintype {w : List Bool // w.length = k} :=
      Fintype.ofEquiv (List.Vector Bool k)
        { toFun := fun v ↦ ⟨v.1, v.2⟩
          invFun := fun w ↦ ⟨w.1, w.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hcard : Fintype.card {w : List Bool // w.length = k} = 2 ^ k := by
      have e : {w : List Bool // w.length = k} ≃ List.Vector Bool k :=
        { toFun := fun w ↦ ⟨w.1, w.2⟩
          invFun := fun v ↦ ⟨v.1, v.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e, card_vector, Fintype.card_bool]
    rw [tsum_fintype]
    have hcongr : (∑ p : {w : List Bool // w.length = k}, (1 / 2 : ℝ) ^ (p.1.length + 1)) =
        ∑ _p : {w : List Bool // w.length = k}, (1 / 2 : ℝ) ^ (k + 1) :=
      Finset.sum_congr rfl fun p _ ↦ by rw [p.2]
    rw [hcongr, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, pow_succ, ← mul_assoc]
    have hpow : ((2 ^ k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k = 1 := by
      push_cast; rw [← mul_pow]; norm_num
    rw [hpow, one_mul]
  rw [hconst] at hfib
  have htend := hfib.tendsto_atTop_zero
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  exact hne (tendsto_nhds_unique tendsto_const_nhds htend)

private theorem vL_mem_binEdgeSet_iff (w : List Bool) :
    BinTreeVert.vL ∈ binEdgeSet w ↔ ∃ k : ℕ, w = List.replicate k false := by
  induction w with
  | nil =>
    exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ by simp [binEdgeSet, binEdge]⟩
  | cons b w ih =>
    cases b
    · simp only [binEdgeSet, binEdge, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · obtain ⟨k, rfl⟩ := ih.mp (by simp [binEdgeSet, h])
          exact ⟨k + 1, rfl⟩
        · cases h
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k =>
          simp only [List.replicate_succ, List.cons.injEq, true_and] at hk
          have hm : BinTreeVert.vL ∈ binEdgeSet w := ih.mpr ⟨k, hk⟩
          simp only [binEdgeSet, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inl h
          · exfalso
            clear hk ih
            induction w with
            | nil => simp only [binEdge] at h; cases h
            | cons b' w' ih' =>
              cases b' with
              | false => simp only [binEdge] at h; cases h
              | true => simp only [binEdge] at h; exact ih' h
    · simp only [binEdgeSet, binEdge, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · cases h
        · exfalso
          clear ih
          induction w with
          | nil => simp only [binEdge] at h; cases h
          | cons b' w' ih' =>
            cases b' with
            | false => simp only [binEdge] at h; cases h
            | true => simp only [binEdge] at h; exact ih' h
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k => simp [List.replicate_succ] at hk

private theorem vR_mem_binEdgeSet_iff (w : List Bool) :
    BinTreeVert.vR ∈ binEdgeSet w ↔ ∃ k : ℕ, w = List.replicate k true := by
  induction w with
  | nil =>
    exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ by simp [binEdgeSet, binEdge]⟩
  | cons b w ih =>
    cases b
    · simp only [binEdgeSet, binEdge, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exfalso
          clear ih
          induction w with
          | nil => simp only [binEdge] at h; cases h
          | cons b' w' ih' =>
            cases b' with
            | false => simp only [binEdge] at h; exact ih' h
            | true => simp only [binEdge] at h; cases h
        · cases h
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k => simp [List.replicate_succ] at hk
    · simp only [binEdgeSet, binEdge, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · cases h
        · obtain ⟨k, rfl⟩ := ih.mp (by simp [binEdgeSet, h])
          exact ⟨k + 1, rfl⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k =>
          simp only [List.replicate_succ, List.cons.injEq, true_and] at hk
          have hm : BinTreeVert.vR ∈ binEdgeSet w := ih.mpr ⟨k, hk⟩
          simp only [binEdgeSet, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exfalso
            clear hk ih
            induction w with
            | nil => simp only [binEdge] at h; cases h
            | cons b' w' ih' =>
              cases b' with
              | false => simp only [binEdge] at h; exact ih' h
              | true => simp only [binEdge] at h; cases h
          · exact Or.inr h

/-- `binEdgeSet w` is a subset of `binTri u` iff `u = w` or `w = false :: u` or `w = true :: u`. -/
theorem binEdgeSet_subset_binTri_iff (w u : List Bool) :
    binEdgeSet w ⊆ binTri u ↔ u = w ∨ w = false :: u ∨ w = true :: u := by
  constructor
  · intro hsub
    rcases card_two_subset_binTri_iff (binEdgeSet_card w) hsub with h | h | h
    · exact Or.inl (binEdgeSet_injective h).symm
    · exact Or.inr (Or.inl (binEdgeSet_injective h))
    · exact Or.inr (Or.inr (binEdgeSet_injective h))
  · rintro (rfl | rfl | rfl)
    · intro z hz; simp [binEdgeSet, binTri] at hz ⊢; tauto
    · intro z hz; simp [binEdgeSet, binEdge, binTri] at hz ⊢; tauto
    · intro z hz; simp [binEdgeSet, binEdge, binTri] at hz ⊢; tauto

theorem bin_locally_summable :
    ∀ τ : {τ : Finset BinTreeVert // τ ∈ activeSimplices binComplex binWeight},
      by classical exact Summable (fun σ : {σ : Finset BinTreeVert //
        σ ∈ activeSimplices binComplex binWeight} ↦
        if IsFace τ.1 σ.1 then binWeight σ.1 else 0) := by
  classical
  intro τ
  have hτ_mem : τ.1 ∈ binComplex.faces :=
    (Set.ext_iff.mp bin_activeSimplices_eq τ.1).mp τ.2
  have hτ_ne : τ.1.Nonempty := (binComplex.isRelLowerSet_faces hτ_mem).1
  have hτ_le : τ.1.card ≤ 3 := by
    rw [mem_binComplex_iff] at hτ_mem
    rcases hτ_mem with h_iso | ⟨w, hsub, _⟩
    · simp [h_iso]
    · exact (Finset.card_le_card hsub).trans (binTri_card w).le
  have hcard_cases : τ.1.card = 1 ∨ τ.1.card = 2 ∨ τ.1.card = 3 := by
    have := Finset.card_pos.mpr hτ_ne; omega
  rcases hcard_cases with h1 | h2 | h3
  · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
    let φ : {w : List Bool // x ∈ binEdgeSet w} →
        {σ : Finset BinTreeVert // σ ∈ activeSimplices binComplex binWeight} :=
      fun w ↦ ⟨binEdgeSet w.1,
        (Set.ext_iff.mp bin_activeSimplices_eq (binEdgeSet w.1)).mpr
          ((card_two_mem_binComplex_iff (binEdgeSet_card w.1)).mpr ⟨w.1, rfl⟩)⟩
    have hφ_inj : Function.Injective φ := fun w₁ w₂ h ↦
      Subtype.ext (binEdgeSet_injective (congrArg Subtype.val h))
    have hsupp : Function.support (fun σ : {σ : Finset BinTreeVert //
        σ ∈ activeSimplices binComplex binWeight} ↦
        if IsFace τ.1 σ.1 then binWeight σ.1 else 0) ⊆ Set.range φ := by
      intro σ hσ
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hσ
      obtain ⟨hf, _⟩ := hσ
      have hσ_mem : σ.1 ∈ binComplex.faces :=
        (Set.ext_iff.mp bin_activeSimplices_eq σ.1).mp σ.2
      have hσ_card : σ.1.card = 2 := by rw [hf.2, h1]
      obtain ⟨w, hw_eq⟩ := (card_two_mem_binComplex_iff hσ_card).mp hσ_mem
      have hx_w : x ∈ binEdgeSet w := by
        rw [← hw_eq]; exact hf.1 (hx_eq ▸ Finset.mem_singleton_self x)
      exact ⟨⟨w, hx_w⟩, Subtype.ext hw_eq.symm⟩
    have hgeom : Summable (fun w : {w : List Bool // x ∈ binEdgeSet w} ↦
        (1 / 2 : ℝ) ^ w.1.length) := by
      cases x with
      | iso =>
        have hempty : IsEmpty {w : List Bool // BinTreeVert.iso ∈ binEdgeSet w} := by
          refine ⟨fun w ↦ ?_⟩
          have hw := w.2
          simp only [binEdgeSet, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with h | h
          · exact (binEdge_depth_and_ne w.1).2.2.2.1 h.symm
          · exact (binEdge_depth_and_ne w.1).2.2.2.2 h.symm
        have := hempty
        exact Summable.of_finite
      | vL =>
        let g : {w : List Bool // BinTreeVert.vL ∈ binEdgeSet w} → ℕ := fun w ↦ w.1.length
        have hg_inj : Function.Injective g := by
          intro w₁ w₂ h
          dsimp only [g] at h
          obtain ⟨k₁, hk₁⟩ := (vL_mem_binEdgeSet_iff w₁.1).mp w₁.2
          obtain ⟨k₂, hk₂⟩ := (vL_mem_binEdgeSet_iff w₂.1).mp w₂.2
          have hk_eq : k₁ = k₂ := by
            have hl1 := congrArg List.length hk₁
            have hl2 := congrArg List.length hk₂
            simp only [List.length_replicate] at hl1 hl2
            omega
          exact Subtype.ext (by rw [hk₁, hk₂, hk_eq])
        exact summable_geometric_two.comp_injective hg_inj
      | vR =>
        let g : {w : List Bool // BinTreeVert.vR ∈ binEdgeSet w} → ℕ := fun w ↦ w.1.length
        have hg_inj : Function.Injective g := by
          intro w₁ w₂ h
          dsimp only [g] at h
          obtain ⟨k₁, hk₁⟩ := (vR_mem_binEdgeSet_iff w₁.1).mp w₁.2
          obtain ⟨k₂, hk₂⟩ := (vR_mem_binEdgeSet_iff w₂.1).mp w₂.2
          have hk_eq : k₁ = k₂ := by
            have hl1 := congrArg List.length hk₁
            have hl2 := congrArg List.length hk₂
            simp only [List.length_replicate] at hl1 hl2
            omega
          exact Subtype.ext (by rw [hk₁, hk₂, hk_eq])
        exact summable_geometric_two.comp_injective hg_inj
      | mid u =>
        let g : {w : List Bool // BinTreeVert.mid u ∈ binEdgeSet w} → ℕ := fun w ↦
          if h : ∃ k, w.1 = List.replicate k false ++ true :: u then
            2 * Classical.choose h
          else
            2 * (w.1.length - (u.length + 1)) + 1
        have hg_inj : Function.Injective g := by
          intro w₁ w₂ h
          dsimp only [g] at h
          split_ifs at h with h1 h2 h2
          · have hk : Classical.choose h1 = Classical.choose h2 := by omega
            exact Subtype.ext (by rw [Classical.choose_spec h1, Classical.choose_spec h2, hk])
          · omega
          · omega
          · obtain ⟨k₁, hk₁⟩ := ((mid_mem_binEdgeSet_iff u w₁.1).mp w₁.2).resolve_left h1
            obtain ⟨k₂, hk₂⟩ := ((mid_mem_binEdgeSet_iff u w₂.1).mp w₂.2).resolve_left h2
            have hk_eq : k₁ = k₂ := by
              have hlen1 : w₁.1.length = k₁ + (u.length + 1) := by simp [hk₁]
              have hlen2 : w₂.1.length = k₂ + (u.length + 1) := by simp [hk₂]
              omega
            exact Subtype.ext (by rw [hk₁, hk₂, hk_eq])
        have hle : ∀ w : {w : List Bool // BinTreeVert.mid u ∈ binEdgeSet w},
            (1 / 2 : ℝ) ^ w.1.length ≤ (1 / 2 : ℝ) ^ (g w / 2) := by
          intro w
          dsimp only [g]
          split_ifs with h1
          · have hk := Classical.choose_spec h1
            have hdiv : 2 * Classical.choose h1 / 2 = Classical.choose h1 :=
              Nat.mul_div_right _ (by omega)
            rw [hdiv]
            have hlen : Classical.choose h1 ≤ w.1.length := by
              have hl := congrArg List.length hk
              simp only [List.length_append, List.length_replicate, List.length_cons] at hl
              omega
            exact pow_le_pow_of_le_one (by positivity) (by norm_num) hlen
          · have hdiv : (2 * (w.1.length - (u.length + 1)) + 1) / 2 =
                w.1.length - (u.length + 1) := by omega
            rw [hdiv]
            exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.sub_le _ _)
        have hgeom_g : Summable (fun w : {w : List Bool // BinTreeVert.mid u ∈ binEdgeSet w} ↦
            (1 / 2 : ℝ) ^ (g w / 2)) := by
          have hsub_nat : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n / 2)) := by
            have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
              rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
            have hroot : Summable (fun n : ℕ ↦ 2 * (1 / Real.sqrt 2 : ℝ) ^ n) :=
              (summable_geometric_of_lt_one (by positivity) (by
                rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
                exact Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))).mul_left 2
            refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hroot
            have hstep : (1 / 2 : ℝ) ^ (n / 2) = 2 * ((1 / 2 : ℝ) ^ (n / 2 + 1)) := by
              rw [pow_succ]; ring
            rw [hstep]
            gcongr
            conv_lhs => rw [← hsq]
            rw [← pow_mul]
            exact pow_le_pow_of_le_one (by positivity)
              (div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (by positivity))
              (by omega)
          exact hsub_nat.comp_injective hg_inj
        exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hgeom_g
    have hrange : Summable ((fun σ : {σ : Finset BinTreeVert //
        σ ∈ activeSimplices binComplex binWeight} ↦
        if IsFace τ.1 σ.1 then binWeight σ.1 else 0) ∘ φ) := by
      refine Summable.of_nonneg_of_le
        (fun w ↦ by
          dsimp only [Function.comp_apply, φ]
          split_ifs
          · exact (binWeight_pos _).le
          · exact le_rfl)
        (fun w ↦ ?_) hgeom
      dsimp only [Function.comp_apply, φ]
      split_ifs
      · rw [binWeight_edge]
      · positivity
    exact (hφ_inj.summable_iff fun σ hσ ↦
      by_contra fun hn ↦ hσ (hsupp (Function.mem_support.mpr hn))).mp hrange
  · obtain ⟨w, hw_eq⟩ := (card_two_mem_binComplex_iff h2).mp hτ_mem
    let mkT (u : List Bool) :
        {σ : Finset BinTreeVert // σ ∈ activeSimplices binComplex binWeight} :=
      ⟨binTri u, (Set.ext_iff.mp bin_activeSimplices_eq (binTri u)).mpr
        ((card_three_mem_binComplex_iff (binTri_card u)).mpr ⟨u, rfl⟩)⟩
    refine summable_of_ne_finset_zero (s := ({mkT w, mkT w.tail} : Finset _)) fun σ hσ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
    rw [ite_eq_right]
    intro hf
    have hσ_mem : σ.1 ∈ binComplex.faces :=
      (Set.ext_iff.mp bin_activeSimplices_eq σ.1).mp σ.2
    have hσ_card : σ.1.card = 3 := by rw [hf.2, h2]
    obtain ⟨u, hu_eq⟩ := (card_three_mem_binComplex_iff hσ_card).mp hσ_mem
    have hsub : binEdgeSet w ⊆ binTri u := by rw [← hw_eq, ← hu_eq]; exact hf.1
    rcases (binEdgeSet_subset_binTri_iff w u).mp hsub with rfl | rfl | rfl
    · exact hσ.1 (Subtype.ext hu_eq)
    · exact hσ.2 (Subtype.ext hu_eq)
    · exact hσ.2 (Subtype.ext hu_eq)
  · have hzero : (fun σ : {σ : Finset BinTreeVert //
        σ ∈ activeSimplices binComplex binWeight} ↦
        if IsFace τ.1 σ.1 then binWeight σ.1 else 0) = fun _ ↦ 0 := by
      ext σ
      rw [ite_eq_right]
      intro hf
      have hσ_mem : σ.1 ∈ binComplex.faces :=
        (Set.ext_iff.mp bin_activeSimplices_eq σ.1).mp σ.2
      have hσ_le : σ.1.card ≤ 3 := by
        rw [mem_binComplex_iff] at hσ_mem
        rcases hσ_mem with h_iso | ⟨w, hsub, _⟩
        · simp [h_iso]
        · exact (Finset.card_le_card hsub).trans (binTri_card w).le
      have := hf.2
      omega
    rw [hzero]
    exact summable_zero

/-- Locally summable weighted simplicial complex `(binComplex, binWeight)`. -/
def binComplexWeighted : WeightedSimplicialComplex binComplex where
  weight := binWeight
  weight_pos τ _ := binWeight_pos τ
  locally_summable := bin_locally_summable

/-- Alternating coboundary operator on `binComplexWeighted` induced by `binLinearOrder`. -/
def binCoboundary : CoboundaryOperator binComplexWeighted :=
  @alternatingCoboundary _ _ binLinearOrder binComplexWeighted

theorem mem_binComplex_active {s : Finset BinTreeVert} (hs : s ∈ binComplex.faces) :
    s ∈ activeSimplices binComplex binComplexWeighted.weight := by
  change s ∈ activeSimplices binComplex binWeight
  rwa [bin_activeSimplices_eq]

/-- `binComplexWeighted` has maximal active simplex dimension `d = 2`. -/
theorem bin_dim_two : IsSimplicialComplexDim binComplexWeighted 2 := by
  refine ⟨fun σ ↦ ?_, ?_⟩
  · have hmem : σ.1 ∈ binComplex.faces :=
      (Set.ext_iff.mp bin_activeSimplices_eq σ.1).mp σ.2
    rw [mem_binComplex_iff] at hmem
    rcases hmem with h_iso | ⟨w, hsub, _⟩
    · rw [simplexDim_def]; simp [h_iso]
    · have hle : σ.1.card ≤ 3 := (Finset.card_le_card hsub).trans (binTri_card w).le
      rw [simplexDim_def]; omega
  · refine ⟨⟨binTri [], mem_binComplex_active
      ((card_three_mem_binComplex_iff (binTri_card [])).mpr ⟨[], rfl⟩)⟩, ?_⟩
    rw [simplexDim_def, binTri_card]; norm_num

/-- The isolated `0`-simplex `{.iso}` has empty link vertex set in `binComplexWeighted`. -/
theorem bin_iso_link_empty :
    IsEmpty (LinkVertex binComplexWeighted
      ⟨{.iso}, mem_binComplex_active (mem_binComplex_iff.mpr (Or.inl rfl))⟩) := by
  refine ⟨fun v ↦ ?_⟩
  have hmem : insert v.1 ({.iso} : Finset BinTreeVert) ∈ binComplex.faces :=
    (Set.ext_iff.mp bin_activeSimplices_eq (insert v.1 ({.iso} : Finset BinTreeVert))).mp v.2.2
  rw [mem_binComplex_iff] at hmem
  rcases hmem with hsing | ⟨w, hsub, _⟩
  · have hv_mem : v.1 ∈ insert v.1 ({.iso} : Finset BinTreeVert) := Finset.mem_insert_self v.1 _
    rw [hsing, Finset.mem_singleton] at hv_mem
    exact v.2.1 (Finset.mem_singleton.mpr hv_mem)
  · have hiso : BinTreeVert.iso ∈ binTri w := hsub (by simp)
    simp only [binTri, Finset.mem_insert, Finset.mem_singleton] at hiso
    rcases hiso with h | h | h
    · exact (binEdge_depth_and_ne w).2.2.2.1 h.symm
    · exact (binEdge_depth_and_ne w).2.2.2.2 h.symm
    · cases h

/-! ### 3. Simplex constructors and alternating coboundary sign helpers -/

/-- Active `1`-simplex `binEdgeSet w`. -/
def binEdgeSimplex (w : List Bool) : binComplexWeighted.Simplex :=
  ⟨binEdgeSet w, mem_binComplex_active
    ((card_two_mem_binComplex_iff (binEdgeSet_card w)).mpr ⟨w, rfl⟩)⟩

@[simp] theorem binEdgeSimplex_val (w : List Bool) :
    (binEdgeSimplex w).1 = binEdgeSet w := rfl

/-- Active `2`-simplex `binTri w`. -/
def binTriSimplex (w : List Bool) : binComplexWeighted.Simplex :=
  ⟨binTri w, mem_binComplex_active
    ((card_three_mem_binComplex_iff (binTri_card w)).mpr ⟨w, rfl⟩)⟩

@[simp] theorem binTriSimplex_val (w : List Bool) :
    (binTriSimplex w).1 = binTri w := rfl

theorem binTriSimplex_injective : Function.Injective binTriSimplex := fun _ _ h ↦
  binTri_injective (congrArg Subtype.val h)

/-- Active `0`-simplex `{x}` for `x ∈ binTri w`. -/
def mkBinVert (x : BinTreeVert) (w : List Bool) (hx : x ∈ binTri w) :
    binComplexWeighted.Simplex :=
  ⟨{x}, mem_binComplex_active (mem_binComplex_iff.mpr
    (Or.inr ⟨w, Finset.singleton_subset_iff.mpr hx, Finset.singleton_nonempty x⟩))⟩

@[simp] theorem mkBinVert_val (x : BinTreeVert) (w : List Bool) (hx : x ∈ binTri w) :
    (mkBinVert x w hx).1 = {x} := rfl

/-- Active `1`-simplex `{a, b}` for `a, b ∈ binTri w` (`a ≠ b`). -/
def mkBinEdge (a b : BinTreeVert) (w : List Bool) (ha : a ∈ binTri w) (hb : b ∈ binTri w) :
    binComplexWeighted.Simplex :=
  ⟨{a, b}, mem_binComplex_active (mem_binComplex_iff.mpr
    (Or.inr ⟨w, by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption,
      ⟨a, by simp⟩⟩))⟩

theorem binCoboundary_sign_eq (τ σ : binComplexWeighted.Simplex) :
    binCoboundary.sign τ σ =
      (@alternatingCoboundary _ _ binLinearOrder binComplexWeighted).sign τ σ := rfl

theorem binAlternating_edge_sign_antisymm {a b : BinTreeVert} (hab : a ≠ b)
    (va vb e : binComplexWeighted.Simplex) (hva : va.1 = {a}) (hvb : vb.1 = {b})
    (he : e.1 = {a, b}) :
    binCoboundary.sign vb e = - binCoboundary.sign va e := by
  have hb_not : b ∉ ({a} : Finset BinTreeVert) := by simp [hab.symm]
  have ha_not : a ∉ ({b} : Finset BinTreeVert) := by simp [hab]
  have hs1 : @alternatingSign _ binLinearOrder {b} {a, b} =
      (-1 : ℝ) ^ (({b} : Finset BinTreeVert).filter (fun u ↦ binLinearOrder.lt u a)).card := by
    convert @alternatingSign_insert _ binLinearOrder _ _ ha_not
  have hs2 : @alternatingSign _ binLinearOrder {a} {a, b} =
      (-1 : ℝ) ^ (({a} : Finset BinTreeVert).filter (fun u ↦ binLinearOrder.lt u b)).card := by
    rw [Finset.pair_comm a b]
    convert @alternatingSign_insert _ binLinearOrder _ _ hb_not
  rw [binCoboundary_sign_eq, binCoboundary_sign_eq]
  change @alternatingSign _ binLinearOrder vb.1 e.1 =
    - @alternatingSign _ binLinearOrder va.1 e.1
  rw [hva, hvb, he, hs1, hs2]
  rcases @lt_or_gt_of_ne _ binLinearOrder a b hab with hlt | hgt
  · have c1 : (({a} : Finset BinTreeVert).filter (fun u ↦ binLinearOrder.lt u b)).card = 1 := by
      have : ({a} : Finset BinTreeVert).filter (fun u ↦ binLinearOrder.lt u b) = {a} :=
        Finset.filter_true_of_mem fun u hu ↦ (Finset.mem_singleton.mp hu) ▸ hlt
      rw [this, Finset.card_singleton]
    have c2 : (({b} : Finset BinTreeVert).filter (fun u ↦ binLinearOrder.lt u a)).card = 0 := by
      have : ({b} : Finset BinTreeVert).filter (fun u ↦ binLinearOrder.lt u a) = ∅ :=
        Finset.filter_false_of_mem fun u hu ↦
          (Finset.mem_singleton.mp hu) ▸ @lt_asymm _ binLinearOrder.toPreorder _ _ hlt
      rw [this, Finset.card_empty]
    rw [c1, c2]; norm_num
  · have c1 : (({a} : Finset BinTreeVert).filter (fun u ↦ binLinearOrder.lt u b)).card = 0 := by
      have : ({a} : Finset BinTreeVert).filter (fun u ↦ binLinearOrder.lt u b) = ∅ :=
        Finset.filter_false_of_mem fun u hu ↦
          (Finset.mem_singleton.mp hu) ▸ @lt_asymm _ binLinearOrder.toPreorder _ _ hgt
      rw [this, Finset.card_empty]
    have c2 : (({b} : Finset BinTreeVert).filter (fun u ↦ binLinearOrder.lt u a)).card = 1 := by
      have : ({b} : Finset BinTreeVert).filter (fun u ↦ binLinearOrder.lt u a) = {b} :=
        Finset.filter_true_of_mem fun u hu ↦ (Finset.mem_singleton.mp hu) ▸ hgt
      rw [this, Finset.card_singleton]
    rw [c1, c2]; norm_num

end Papers.arxiv_2605_21069
