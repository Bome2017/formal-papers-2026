module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Harlander, Maizie Quatrone, "Circuit
   Decomposition for Triangulations of Surfaces", arXiv:2609.02701v1,
   https://arxiv.org/abs/2609.02701v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02701.Defs
public import PaperLib.Topology.Covering.DoubleCover
public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplicialQuotient
public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Orientability

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact

/-!
# Section 5: Orientation Double Cover, Deck Invariance, and Non-Orientable Surfaces

Formalization of Section 5 (`main.tex`, lines 288--330) of Jens
Harlander and Maizie Quatrone, *Circuit Decompositions for Triangulations of Surfaces*
(`arXiv:2609.02701`), under standard Lean axioms.

## Source correspondence

- Covering star isomorphism and $3$-divisibility (line 290):
  `orientableDoubleCover_vertexLink_facesEquiv`, `isDivisibleInDim_orientableDoubleCover_iff`.
- Lemma 5 (`\label{j_deck_trafo_lemma}`, lines 292--300):
  `IsWeakEdgeLabeling.comp_simplicialAut`, `IsWeakEdgeLabeling.comp_sheetSwapAut`.
- Theorem 6 (`\label{j_double_theorem}`, lines 302--313):
  `exists_isWeakEdgeLabeling_iff_orientableDoubleCover`.
- Corollary 2 (lines 325--330):
  `isSphereTriangulation_orientableDoubleCover_of_isProjectivePlaneTriangulation`,
  `isSphereTriangulation_and_divisible_orientableDoubleCover`.
-/

public section

namespace Papers.arxiv_2609_02701

open AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap SimplicialEquiv SimplicialAut cycAdj cycNext
  cycPrev cycNext_val cycPrev_val cycNext_cycPrev cycPrev_cycNext cycAdj_iff_eq_next_or_prev
  isLinkCycle_of_cyclic_enum mem_vertices_of_oneSkeleton_adj)

/-! ### 1. Local Vertex Orientations and Parallel Transport -/

section LocalOrientation
variable {ι : Type*}

private lemma cycNext_ne_cycPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycNext (by omega : 0 < m) i ≠ cycPrev (by omega : 0 < m) i := fun he ↦ by
  have hv := congrArg Fin.val he; simp only [cycNext_val, cycPrev_val] at hv; have := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv; omega
  · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val - 1 < m)] at hv
    by_cases h1 : i.val + 1 = m
    · rw [h1, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] at hv; omega

private lemma eq_not_of_ne_bool {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h
private lemma tri_rot [DecidableEq ι] {K : AbstractSimplicialComplex ι} {a b c : ι}
    (h : ({a, b, c} : Finset ι) ∈ K) : ({b, c, a} : Finset ι) ∈ K := by
  convert h using 1; ext x; simp [or_comm, or_left_comm]
private lemma tri_swap12 [DecidableEq ι] {K : AbstractSimplicialComplex ι} {a b c : ι}
    (h : ({a, b, c} : Finset ι) ∈ K) : ({b, a, c} : Finset ι) ∈ K := by
  convert h using 1; ext x; simp [or_left_comm]
private lemma tri_swap23 [DecidableEq ι] {K : AbstractSimplicialComplex ι} {a b c : ι}
    (h : ({a, b, c} : Finset ι) ∈ K) : ({a, c, b} : Finset ι) ∈ K := by
  convert h using 1; ext x; simp [or_comm]
private lemma adj_of_tri [DecidableEq ι] {K : AbstractSimplicialComplex ι} {a b c : ι}
    (hab : a ≠ b) (h : ({a, b, c} : Finset ι) ∈ K) : K.oneSkeleton.Adj a b :=
  AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, (K.isRelLowerSet_faces h).2
    (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩
private lemma link_cyc {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (v : ι) : (K.vertexLink v).IsLinkCycle := isInteriorVertex_iff.mp (hK.isInteriorVertex v)
private lemma link_adj [DecidableEq ι] {K : AbstractSimplicialComplex ι} {v x y : ι}
    (hxy : x ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (h : ({v, x, y} : Finset ι) ∈ K) :
    (K.vertexLink v).oneSkeleton.Adj x y := oneSkeleton_vertexLink_adj_iff.mpr ⟨hxy, hvx, hvy, h⟩
private lemma enum_adj {K : AbstractSimplicialComplex ι} {v : ι} {m : ℕ} {c : Fin m → ι}
    (hv : (K.vertexLink v).vertices = Set.range c) (i : Fin m) : K.oneSkeleton.Adj v (c i) :=
  mem_vertices_vertexLink_iff.mp ((Set.ext_iff.mp hv _).mpr (Set.mem_range_self i))
private lemma zmod2_cases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  rcases h2 a with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
private lemma zmod2_mul_smul_aux {α : Type*} (f : α → α) (hf : Function.Involutive f)
    (g h : Multiplicative (ZMod 2)) (x : α) :
    (if Multiplicative.toAdd (g * h) = 0 then x else f x) =
      (if Multiplicative.toAdd g = 0 then (if Multiplicative.toAdd h = 0 then x else f x)
       else f (if Multiplicative.toAdd h = 0 then x else f x)) := by
  rcases zmod2_cases g with rfl | rfl <;> rcases zmod2_cases h with rfl | rfl <;>
    simp [hf x, toAdd_mul, show (1 + 1 : ZMod 2) = 0 by decide]

private noncomputable def baseOrientStep (K : AbstractSimplicialComplex ι) (v x y : ι) : Prop := by
  classical
  exact if h : (K.vertexLink v).IsLinkCycle then
    let hm0 : 0 < (K.vertexLink v).vertices.ncard := by have := h.three_le_ncard_vertices; omega
    ∃ i : Fin (K.vertexLink v).vertices.ncard,
      h.exists_cyclic_enum.choose i = x ∧ h.exists_cyclic_enum.choose (cycNext hm0 i) = y
  else False

private lemma baseOrientStep_enum_iff {K : AbstractSimplicialComplex ι} {v : ι}
    (h : (K.vertexLink v).IsLinkCycle) (i j : Fin (K.vertexLink v).vertices.ncard) :
    baseOrientStep K v (h.exists_cyclic_enum.choose i) (h.exists_cyclic_enum.choose j) ↔
      j = cycNext (by have := h.three_le_ncard_vertices; omega) i := by
  classical
  have hinj := h.exists_cyclic_enum.choose_spec.1; unfold baseOrientStep; simp only [h, ↓reduceDIte]
  exact ⟨fun ⟨_, hk1, hk2⟩ ↦ hinj (hk2.symm.trans (by rw [hinj hk1])), fun hj ↦ ⟨i, rfl, hj ▸ rfl⟩⟩

/-- Under local orientation `b : Bool` at `v` (`false` = base cyclic link enumeration, `true` =
reversed), `y` immediately follows `x` in `K.vertexLink v`. -/
noncomputable def localOrientStep (K : AbstractSimplicialComplex ι) (v : ι) (b : Bool)
    (x y : ι) : Prop := if b then baseOrientStep K v y x else baseOrientStep K v x y

/-- Reversing the local orientation bit reverses `localOrientStep`. -/
theorem localOrientStep_not_bool_iff_symm (K : AbstractSimplicialComplex ι) (v : ι) (b : Bool)
    (x y : ι) : localOrientStep K v (!b) x y ↔ localOrientStep K v b y x := by cases b <;> rfl

/-- For adjacent vertices `x, y` in a cyclic link, stepping `y → x` negates stepping `x → y`. -/
theorem localOrientStep_symm_iff {K : AbstractSimplicialComplex ι} {v : ι}
    (h : (K.vertexLink v).IsLinkCycle) (b : Bool) {x y : ι}
    (hadj : (K.vertexLink v).oneSkeleton.Adj x y) :
    localOrientStep K v b y x ↔ ¬ localOrientStep K v b x y := by
  have hb : ∀ {a c}, (K.vertexLink v).oneSkeleton.Adj a c →
      (baseOrientStep K v c a ↔ ¬ baseOrientStep K v a c) := fun {a c} hac ↦ by
    have hm := h.three_le_ncard_vertices; have hm0 : 0 < (K.vertexLink v).vertices.ncard := by omega
    obtain ⟨_, hr, ha⟩ := h.exists_cyclic_enum.choose_spec
    obtain ⟨i, rfl⟩ := hr ▸ mem_vertices_of_oneSkeleton_adj hac.symm
    obtain ⟨j, rfl⟩ := hr ▸ mem_vertices_of_oneSkeleton_adj hac
    rw [baseOrientStep_enum_iff h, baseOrientStep_enum_iff h]
    rcases (cycAdj_iff_eq_next_or_prev hm0 i j).mp ((ha i j).mp hac) with rfl | rfl
    · exact ⟨fun h1 _ ↦ cycNext_ne_cycPrev hm i
        (by have h2 := congrArg (cycPrev hm0) h1; rw [cycPrev_cycNext] at h2; exact h2.symm),
        fun h1 ↦ (h1 rfl).elim⟩
    · exact ⟨fun _ ↦ (cycNext_ne_cycPrev hm i).symm, fun _ ↦ (cycNext_cycPrev _ i).symm⟩
  cases b; exacts [hb hadj, hb hadj.symm]

/-- Flipping the local orientation bit negates `localOrientStep` on adjacent link vertices. -/
theorem localOrientStep_not_bool_iff {K : AbstractSimplicialComplex ι} {v : ι}
    (h : (K.vertexLink v).IsLinkCycle) (b : Bool) {x y : ι}
    (hadj : (K.vertexLink v).oneSkeleton.Adj x y) :
    localOrientStep K v (!b) x y ↔ ¬ localOrientStep K v b x y :=
  (localOrientStep_not_bool_iff_symm K v b x y).trans (localOrientStep_symm_iff h b hadj)

private lemma localOrientStep_two_neighbors {K : AbstractSimplicialComplex ι} {v : ι}
    (h : (K.vertexLink v).IsLinkCycle) (b : Bool) {u w₁ w₂ : ι}
    (h1 : (K.vertexLink v).oneSkeleton.Adj u w₁) (h2 : (K.vertexLink v).oneSkeleton.Adj u w₂)
    (hne : w₁ ≠ w₂) : localOrientStep K v b u w₂ ↔ ¬ localOrientStep K v b u w₁ := by
  have hb : baseOrientStep K v u w₂ ↔ ¬ baseOrientStep K v u w₁ := by
    have hm := h.three_le_ncard_vertices; have hm0 : 0 < (K.vertexLink v).vertices.ncard := by omega
    obtain ⟨_, hr, ha⟩ := h.exists_cyclic_enum.choose_spec
    obtain ⟨i, rfl⟩ := hr ▸ mem_vertices_of_oneSkeleton_adj h1.symm
    obtain ⟨j₁, rfl⟩ := hr ▸ mem_vertices_of_oneSkeleton_adj h1
    obtain ⟨j₂, rfl⟩ := hr ▸ mem_vertices_of_oneSkeleton_adj h2
    rw [baseOrientStep_enum_iff h, baseOrientStep_enum_iff h]
    rcases (cycAdj_iff_eq_next_or_prev hm0 i j₁).mp ((ha i j₁).mp h1) with rfl | rfl <;>
      rcases (cycAdj_iff_eq_next_or_prev hm0 i j₂).mp ((ha i j₂).mp h2) with rfl | rfl <;>
      try exact (hne rfl).elim
    · exact ⟨fun h' ↦ (cycNext_ne_cycPrev hm i h'.symm).elim, fun h' ↦ (h' rfl).elim⟩
    · exact ⟨fun _ ↦ (cycNext_ne_cycPrev hm i).symm, fun _ ↦ rfl⟩
  cases b
  · exact hb
  · change localOrientStep K v false w₂ u ↔ ¬ localOrientStep K v false w₁ u
    rw [localOrientStep_symm_iff h false h2, localOrientStep_symm_iff h false h1]
    exact not_congr hb

/-- Parallel transport of local orientation `b : Bool` along an edge `{u, v}` of `K`. -/
noncomputable def transportSign (K : AbstractSimplicialComplex ι) (u v : ι) (b : Bool) : Bool := by
  classical
  exact if h : ∃ w : ι, w ≠ u ∧ w ≠ v ∧ (∃ t ∈ K, (t : Set ι) = {u, v, w}) then
    if decide (localOrientStep K u b v h.choose) = decide (localOrientStep K v false h.choose u)
    then false else true
  else b

private lemma localOrientStep_transportSign_iff [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {u v w : ι} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hmem : ({u, v, w} : Finset ι) ∈ K) (b : Bool) :
    localOrientStep K u b v w ↔ localOrientStep K v (transportSign K u v b) w u := by
  classical
  have hex : ∃ w' : ι, w' ≠ u ∧ w' ≠ v ∧ (∃ t ∈ K, (t : Set ι) = {u, v, w'}) :=
    ⟨w, hwu, hwv, {u, v, w}, hmem, by simp⟩
  let w₀ := hex.choose; have hw₀' := hex.choose_spec
  have hw₀m : ({u, v, w₀} : Finset ι) ∈ K := by
    obtain ⟨t, ht, hset⟩ := hw₀'.2.2
    have hteq : t = {u, v, w₀} := Finset.coe_inj.mp (by simpa using hset); rwa [← hteq]
  have hu0 := link_adj hw₀'.2.1.symm huv hw₀'.1.symm hw₀m
  have hv0 := link_adj hw₀'.1.symm huv.symm hw₀'.2.1.symm (tri_swap12 hw₀m)
  have hbase : localOrientStep K u b v w₀ ↔ localOrientStep K v (transportSign K u v b) w₀ u := by
    rw [show transportSign K u v b = if decide (localOrientStep K u b v w₀) =
        decide (localOrientStep K v false w₀ u) then false else true by
          unfold transportSign; simp only [hex, ↓reduceDIte]; rfl]
    split_ifs with heq
    · exact decide_eq_decide.mp heq
    · rw [show localOrientStep K v true w₀ u ↔ ¬ localOrientStep K v false w₀ u by
        simpa using localOrientStep_not_bool_iff (link_cyc hK v) false hv0.symm]
      exact ⟨fun h h2 ↦ heq (decide_eq_decide.mpr ⟨fun _ ↦ h2, fun _ ↦ h⟩), fun h ↦ by_contra
        fun h1 ↦ heq (decide_eq_decide.mpr ⟨fun a ↦ (h1 a).elim, fun a ↦ (h a).elim⟩)⟩
  by_cases hww₀ : w = w₀
  · exact hww₀ ▸ hbase
  · have hv1 := link_adj hwu.symm huv.symm hwv.symm (tri_swap12 hmem)
    rw [localOrientStep_two_neighbors (link_cyc hK u) b hu0
        (link_adj hwv.symm huv hwu.symm hmem) (Ne.symm hww₀),
      localOrientStep_symm_iff (link_cyc hK v) _ hv1, localOrientStep_two_neighbors (link_cyc hK v)
        _ hv0 hv1 (Ne.symm hww₀), ← localOrientStep_symm_iff (link_cyc hK v) _ hv0]
    exact not_congr hbase

private lemma eq_transportSign_of_iff [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {u v w : ι} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hmem : ({u, v, w} : Finset ι) ∈ K) {b b' : Bool}
    (hiff : localOrientStep K u b v w ↔ localOrientStep K v b' w u) :
    b' = transportSign K u v b := by
  have hsame := hiff.symm.trans (localOrientStep_transportSign_iff hK huv hwu hwv hmem b)
  by_contra hne
  rw [eq_not_of_ne_bool hne, localOrientStep_not_bool_iff (link_cyc hK v) _
    (link_adj hwu hwv.symm huv.symm (tri_rot hmem))] at hsame
  exact iff_not_self hsame.symm

/-- Parallel transport commutes with reversing the local orientation bit. -/
theorem transportSign_not {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    {u v : ι} (huv : K.oneSkeleton.Adj u v) (b : Bool) :
    transportSign K u v (!b) = !(transportSign K u v b) := by
  classical
  obtain ⟨w₁, _, _, hw₁u, hw₁v, _, _, hm₁, _, _⟩ := hK.exists_two_triangles_of_edge huv
  refine (eq_transportSign_of_iff hK huv.ne hw₁u hw₁v hm₁ ?_).symm
  rw [localOrientStep_not_bool_iff (link_cyc hK u) b (link_adj hw₁v.symm huv.ne hw₁u.symm hm₁),
    localOrientStep_not_bool_iff (link_cyc hK v) _
      (link_adj hw₁u hw₁v.symm huv.ne.symm (tri_rot hm₁))]
  exact not_congr (localOrientStep_transportSign_iff hK huv.ne hw₁u hw₁v hm₁ b)

/-- Parallel transport along an edge and back is the identity. -/
theorem transportSign_symm {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    {u v : ι} (huv : K.oneSkeleton.Adj u v) (b : Bool) :
    transportSign K v u (transportSign K u v b) = b := by
  classical
  obtain ⟨w₁, _, _, hw₁u, hw₁v, _, _, hm₁, _, _⟩ := hK.exists_two_triangles_of_edge huv
  refine (eq_transportSign_of_iff hK huv.ne.symm hw₁v hw₁u (tri_swap12 hm₁) ?_).symm
  rw [localOrientStep_symm_iff (link_cyc hK v) _
      (link_adj hw₁u.symm huv.ne.symm hw₁v.symm (tri_swap12 hm₁)).symm,
    localOrientStep_symm_iff (link_cyc hK u) _ (link_adj hw₁v.symm huv.ne hw₁u.symm hm₁)]
  exact not_congr (localOrientStep_transportSign_iff hK huv.ne hw₁u hw₁v hm₁ b).symm

end LocalOrientation

/-! ### 2. Explicit Simplicial Orientation Double Cover -/

section DoubleCoverDef
variable {ι : Type*}

/-- The explicit simplicial orientation double cover `orientableDoubleCover K` on `ι × Bool`:
a nonempty finset `τ` is a simplex iff `Prod.fst` is injective on `τ`, its projection is a simplex
of `K`, and every pair of vertices with cyclic links agrees on all incident triangles of `K`. -/
def orientableDoubleCover (K : AbstractSimplicialComplex ι) :
    AbstractSimplicialComplex (ι × Bool) where
  faces := {τ : Finset (ι × Bool) |
    τ.Nonempty ∧ Set.InjOn Prod.fst (τ : Set (ι × Bool)) ∧
    (∃ σ ∈ K, (σ : Set ι) = Prod.fst '' (τ : Set (ι × Bool))) ∧
    ∀ x ∈ τ, ∀ y ∈ τ, x ≠ y → ∀ w : ι, w ≠ x.1 → w ≠ y.1 →
      (∃ t ∈ K, (t : Set ι) = {x.1, y.1, w}) → (K.vertexLink x.1).IsLinkCycle →
      (K.vertexLink y.1).IsLinkCycle →
      (localOrientStep K x.1 x.2 y.1 w ↔ localOrientStep K y.1 y.2 w x.1)}
  isRelLowerSet_faces := by
    classical
    rintro τ ⟨hτne, hinj, ⟨σ, hσK, hσeq⟩, hcompat⟩
    exact ⟨hτne, fun {τ'} hsub hτ'ne ↦ ⟨hτ'ne, hinj.mono (Finset.coe_subset.mpr hsub),
      ⟨τ'.image Prod.fst, (K.isRelLowerSet_faces hσK).2 (fun v hv ↦ by
        rw [← Finset.mem_coe, hσeq]
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv; exact ⟨p, hsub hp, rfl⟩) (hτ'ne.image _),
        by simp⟩, fun x hx y hy hxy w hwx hwy ht hcx hcy ↦
        hcompat x (hsub hx) y (hsub hy) hxy w hwx hwy ht hcx hcy⟩⟩
  singleton_mem p := ⟨Finset.singleton_nonempty p, by simp, ⟨{p.1}, K.singleton_mem p.1, by simp⟩,
    fun x hx y hy hxy ↦ (hxy ((Finset.mem_singleton.mp hx).trans
      (Finset.mem_singleton.mp hy).symm)).elim⟩

theorem orientableDoubleCover_def (K : AbstractSimplicialComplex ι) :
    (orientableDoubleCover K).faces = {τ : Finset (ι × Bool) |
      τ.Nonempty ∧ Set.InjOn Prod.fst (τ : Set (ι × Bool)) ∧
      (∃ σ ∈ K, (σ : Set ι) = Prod.fst '' (τ : Set (ι × Bool))) ∧
      ∀ x ∈ τ, ∀ y ∈ τ, x ≠ y → ∀ w : ι, w ≠ x.1 → w ≠ y.1 →
        (∃ t ∈ K, (t : Set ι) = {x.1, y.1, w}) → (K.vertexLink x.1).IsLinkCycle →
        (K.vertexLink y.1).IsLinkCycle →
        (localOrientStep K x.1 x.2 y.1 w ↔ localOrientStep K y.1 y.2 w x.1)} := by rfl

theorem mem_orientableDoubleCover_iff [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {τ : Finset (ι × Bool)} :
    τ ∈ orientableDoubleCover K ↔
      τ.Nonempty ∧ Set.InjOn Prod.fst (τ : Set (ι × Bool)) ∧ τ.image Prod.fst ∈ K ∧
      ∀ x ∈ τ, ∀ y ∈ τ, x ≠ y → ∀ w : ι, w ≠ x.1 → w ≠ y.1 → ({x.1, y.1, w} : Finset ι) ∈ K →
        (K.vertexLink x.1).IsLinkCycle → (K.vertexLink y.1).IsLinkCycle →
        (localOrientStep K x.1 x.2 y.1 w ↔ localOrientStep K y.1 y.2 w x.1) := by
  change τ ∈ (orientableDoubleCover K).faces ↔ _
  rw [orientableDoubleCover_def]; simp only [Set.mem_ofPred_eq]
  have hcoe : ∀ s : Finset ι, (∃ σ ∈ K, (σ : Set ι) = (s : Set ι)) ↔ s ∈ K := fun s ↦
    ⟨fun ⟨_, hσ, h⟩ ↦ Finset.coe_inj.mp h ▸ hσ, fun h ↦ ⟨s, h, rfl⟩⟩
  simp_rw [← Finset.coe_image, hcoe,
    show ∀ a b c : ι, (∃ t ∈ K, (t : Set ι) = {a, b, c}) ↔ ({a, b, c} : Finset ι) ∈ K from
      fun a b c ↦ by simpa [Finset.coe_insert, Finset.coe_singleton] using hcoe {a, b, c}]

/-- Sheet-exchange involution `(v, b) ↦ (v, !b)` on `ι × Bool`. -/
@[expose] def sheetSwap (p : ι × Bool) : ι × Bool := (p.1, !p.2)
@[simp, grind =] theorem sheetSwap_fst (p : ι × Bool) : (sheetSwap p).1 = p.1 := rfl
@[simp, grind =] theorem sheetSwap_snd (p : ι × Bool) : (sheetSwap p).2 = !p.2 := rfl
@[simp, grind =] theorem sheetSwap_sheetSwap (p : ι × Bool) : sheetSwap (sheetSwap p) = p := by
  rcases p with ⟨v, b⟩; simp [sheetSwap]
theorem sheetSwap_involutive : Function.Involutive (sheetSwap (ι := ι)) := sheetSwap_sheetSwap
theorem sheetSwap_injective : Function.Injective (sheetSwap (ι := ι)) :=
  sheetSwap_involutive.injective

/-- Action of `Multiplicative (ZMod 2)` on `ι × Bool` by sheet exchange `(v, b) ↦ (v, !b)`. -/
scoped instance instSheetExchangeMulAction : MulAction (Multiplicative (ZMod 2)) (ι × Bool) where
  smul g p := if Multiplicative.toAdd g = 0 then p else sheetSwap p
  one_smul p := by change (if (0 : ZMod 2) = 0 then p else sheetSwap p) = p; simp
  mul_smul g h p := by exact zmod2_mul_smul_aux sheetSwap sheetSwap_involutive g h p

@[scoped simp] theorem sheetExchange_ofAdd_one_smul (p : ι × Bool) :
    (Multiplicative.ofAdd (1 : ZMod 2)) • p = sheetSwap p := by
  change (if (1 : ZMod 2) = 0 then p else sheetSwap p) = sheetSwap p; simp
@[scoped simp] theorem sheetExchange_smul_fst (g : Multiplicative (ZMod 2)) (p : ι × Bool) :
    (g • p).1 = p.1 := by rcases zmod2_cases g with rfl | rfl <;> simp

private lemma image_fst_map_smul [DecidableEq ι] (g : Multiplicative (ZMod 2))
    (τ : Finset (ι × Bool)) :
    (τ.map ⟨(g • ·), MulAction.injective g⟩).image Prod.fst = τ.image Prod.fst := by
  ext v; simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hv⟩ ↦ ⟨p, hp, (sheetExchange_smul_fst g p).symm.trans hv⟩,
    fun ⟨p, hp, hv⟩ ↦ ⟨g • p, ⟨p, hp, rfl⟩, (sheetExchange_smul_fst g p).trans hv⟩⟩

private lemma sheetSwap_mem_orientableDoubleCover {K : AbstractSimplicialComplex ι}
    {τ : Finset (ι × Bool)} (hτ : τ ∈ orientableDoubleCover K) :
    τ.map ⟨sheetSwap, sheetSwap_injective⟩ ∈ orientableDoubleCover K := by
  classical
  rw [mem_orientableDoubleCover_iff] at hτ ⊢; obtain ⟨hne, hinj, himg, hcompat⟩ := hτ
  have hfst : (τ.map ⟨sheetSwap, sheetSwap_injective⟩).image Prod.fst = τ.image Prod.fst := by
    simpa [sheetExchange_ofAdd_one_smul] using image_fst_map_smul (Multiplicative.ofAdd 1) τ
  refine ⟨Finset.Nonempty.map hne, fun x hx y hy h ↦ ?_, hfst.symm ▸ himg,
    fun x hx y hy hxy w hwx hwy hmem hcx hcy ↦ ?_⟩
  · obtain ⟨_, hx₀, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨_, hy₀, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact congrArg sheetSwap (hinj hx₀ hy₀ h)
  · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
    dsimp only [Function.Embedding.coeFn_mk, sheetSwap_fst] at hwx hwy hmem hcx hcy
    have hxy₀ : x₀ ≠ y₀ := fun h ↦ hxy (congrArg sheetSwap h)
    have hx₁y₁ : x₀.1 ≠ y₀.1 := fun h ↦ hxy₀ (hinj hx₀ hy₀ h)
    change localOrientStep K x₀.1 (!x₀.2) y₀.1 w ↔ localOrientStep K y₀.1 (!y₀.2) w x₀.1
    rw [localOrientStep_not_bool_iff hcx x₀.2 (link_adj hwy.symm hx₁y₁ hwx.symm hmem),
      localOrientStep_not_bool_iff hcy y₀.2 (link_adj hwx hwy.symm hx₁y₁.symm (tri_rot hmem))]
    exact not_congr (hcompat x₀ hx₀ y₀ hy₀ hxy₀ w hwx hwy hmem hcx hcy)

/-- Sheet exchange gives a simplicial `Multiplicative (ZMod 2)`-action on
`orientableDoubleCover K`. -/
scoped instance instIsSimplicialActionOrientableDoubleCover (K : AbstractSimplicialComplex ι) :
    (orientableDoubleCover K).IsSimplicialAction (Multiplicative (ZMod 2)) where
  smul_mem g σ hσ := by
    rcases zmod2_cases g with rfl | rfl
    · convert hσ using 1; ext p; simp
    · convert sheetSwap_mem_orientableDoubleCover hσ using 1; ext p; simp

private def sheetSwapEquiv : (ι × Bool) ≃ (ι × Bool) :=
  ⟨sheetSwap, sheetSwap, sheetSwap_involutive, sheetSwap_involutive⟩

/-- Sheet-exchange simplicial automorphism `(v, b) ↦ (v, !b)` of `orientableDoubleCover K`. -/
def sheetSwapAut (K : AbstractSimplicialComplex ι) :
    (orientableDoubleCover K).toPreAbstractSimplicialComplex.SimplicialAut where
  toEquiv := sheetSwapEquiv
  map_mem_iff' σ := ⟨fun h ↦ by
    change σ ∈ orientableDoubleCover K; convert sheetSwap_mem_orientableDoubleCover h using 1
    ext p; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hp ↦ ⟨sheetSwap p, ⟨p, hp, rfl⟩, sheetSwap_sheetSwap p⟩, fun ⟨_, ⟨q, hq, hqa⟩, h2⟩ ↦
      by change sheetSwap q = _ at hqa; rw [← h2, ← hqa, sheetSwap_sheetSwap]; exact hq⟩,
    sheetSwap_mem_orientableDoubleCover⟩
@[simp, grind =] theorem sheetSwapAut_apply (K : AbstractSimplicialComplex ι) (p : ι × Bool) :
    sheetSwapAut K p = sheetSwap p := by rfl

/-- Characterization of edges in `orientableDoubleCover K` via parallel transport. -/
theorem orientableDoubleCover_oneSkeleton_adj_iff {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (u v : ι) (b_u b_v : Bool) :
    (orientableDoubleCover K).oneSkeleton.Adj (u, b_u) (v, b_v) ↔
      K.oneSkeleton.Adj u v ∧ b_v = transportSign K u v b_u := by
  classical
  rw [AbstractSimplicialComplex.oneSkeleton_adj, mem_orientableDoubleCover_iff]; constructor
  · rintro ⟨hne, -, hinj, himg, hcompat⟩
    have huv_ne : u ≠ v := fun h ↦ hne (hinj (by simp) (by simp) h)
    have huv : K.oneSkeleton.Adj u v := AbstractSimplicialComplex.oneSkeleton_adj.mpr
      ⟨huv_ne, by convert himg using 1; ext x; simp⟩
    obtain ⟨w₁, _, _, hw₁u, hw₁v, _, _, hm₁, _, _⟩ := hK.exists_two_triangles_of_edge huv
    exact ⟨huv, eq_transportSign_of_iff hK huv_ne hw₁u hw₁v hm₁
      (hcompat (u, b_u) (by simp) (v, b_v) (by simp) hne w₁ hw₁u hw₁v hm₁
        (link_cyc hK u) (link_cyc hK v))⟩
  · rintro ⟨huv, rfl⟩
    refine ⟨fun h ↦ huv.ne (congrArg Prod.fst h), Finset.insert_nonempty _ _, fun x hx y hy h ↦ ?_,
      by convert (AbstractSimplicialComplex.oneSkeleton_adj.mp huv).2 using 1; ext x; simp,
      fun x hx y hy hxy w hwx hwy hmem _ _ ↦ ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | rfl | exact (huv.ne h).elim | exact (huv.ne h.symm).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> try exact (hxy rfl).elim
      · exact localOrientStep_transportSign_iff hK huv.ne hwx hwy hmem b_u
      · simpa [transportSign_symm hK huv b_u] using
          localOrientStep_transportSign_iff hK huv.ne.symm hwx hwy hmem (transportSign K u v b_u)

/-- Characterization of $2$-simplices in `orientableDoubleCover K` via parallel transport. -/
theorem orientableDoubleCover_triangle_mem_iff [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {u v w : ι} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hmem : ({u, v, w} : Finset ι) ∈ K) (b_u b_v b_w : Bool) :
    ({(u, b_u), (v, b_v), (w, b_w)} : Finset (ι × Bool)) ∈ orientableDoubleCover K ↔
      b_v = transportSign K u v b_u ∧ b_w = transportSign K u w b_u := by
  constructor
  · intro hτ
    have hedge : ∀ (x : ι) (bx : Bool), u ≠ x →
        (x, bx) ∈ ({(u, b_u), (v, b_v), (w, b_w)} : Finset (ι × Bool)) →
        bx = transportSign K u x b_u := fun x bx hux hx ↦
      ((orientableDoubleCover_oneSkeleton_adj_iff hK u x b_u bx).mp
        (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨fun h ↦ hux (congrArg Prod.fst h),
          ((orientableDoubleCover K).isRelLowerSet_faces hτ).2
            (by simp [Finset.insert_subset_iff, hx]) (Finset.insert_nonempty _ _)⟩)).2
    exact ⟨hedge v b_v huv (by simp), hedge w b_w huw (by simp)⟩
  · rintro ⟨rfl, rfl⟩
    have hbw_vw : transportSign K u w b_u = transportSign K v w (transportSign K u v b_u) := by
      refine eq_transportSign_of_iff hK hvw huv huw (tri_rot hmem) ?_
      have h1 := localOrientStep_transportSign_iff hK huv huw.symm hvw.symm hmem b_u
      have h2 := localOrientStep_transportSign_iff hK huw huv.symm hvw (tri_swap23 hmem) b_u
      rw [localOrientStep_symm_iff (link_cyc hK u) b_u (link_adj hvw huv huw hmem),
        localOrientStep_symm_iff (link_cyc hK w) _
          (link_adj huv huw.symm hvw.symm (tri_rot (tri_rot hmem)))] at h2
      exact h1.symm.trans (not_iff_not.mp h2)
    rw [mem_orientableDoubleCover_iff]
    refine ⟨Finset.insert_nonempty _ _, fun x hx y hy h ↦ ?_, by convert hmem using 1; ext x; simp,
      fun x hx y hy hxy z hzx hzy htz _ _ ↦ ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | rfl | exact (huv h).elim | exact (huv h.symm).elim | exact (huw h).elim |
          exact (huw h.symm).elim | exact (hvw h).elim | exact (hvw h.symm).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        try exact (hxy rfl).elim
      · exact localOrientStep_transportSign_iff hK huv hzx hzy htz b_u
      · exact localOrientStep_transportSign_iff hK huw hzx hzy htz b_u
      · simpa [transportSign_symm hK (adj_of_tri huv hmem)] using
          localOrientStep_transportSign_iff hK huv.symm hzx hzy htz (transportSign K u v b_u)
      · rw [hbw_vw]; exact localOrientStep_transportSign_iff hK hvw hzx hzy htz _
      · simpa [transportSign_symm hK (adj_of_tri huw (tri_swap23 hmem))] using
          localOrientStep_transportSign_iff hK huw.symm hzx hzy htz (transportSign K u w b_u)
      · have hs : transportSign K w v (transportSign K u w b_u) = transportSign K u v b_u := by
          rw [hbw_vw, transportSign_symm hK (adj_of_tri hvw (tri_rot hmem))]
        simpa [hs] using
          localOrientStep_transportSign_iff hK hvw.symm hzx hzy htz (transportSign K u w b_u)

private lemma exists_lift_simplex [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {σ : Finset ι} (hσ : σ ∈ K) :
    ∃ τ ∈ orientableDoubleCover K, τ.image Prod.fst = σ := by
  have := hK.isSurfaceTriangulation.isPure_two.card_le hσ
  have := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1
  rcases (show σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 by omega) with h1 | h2 | h3
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    exact ⟨{(v, false)}, (orientableDoubleCover K).singleton_mem _, by simp⟩
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
    exact ⟨{(u, false), (v, transportSign K u v false)},
      (AbstractSimplicialComplex.oneSkeleton_adj.mp
        ((orientableDoubleCover_oneSkeleton_adj_iff hK u v false _).mpr
          ⟨AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huv, hσ⟩, rfl⟩)).2, by ext x; simp⟩
  · obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp h3
    exact ⟨{(u, false), (v, transportSign K u v false), (w, transportSign K u w false)},
      (orientableDoubleCover_triangle_mem_iff hK huv hvw huw hσ false _ _).mpr ⟨rfl, rfl⟩,
      by ext x; simp⟩

private lemma exists_smul_eq_of_image_fst_eq [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {σ τ : Finset (ι × Bool)}
    (hσ : σ ∈ orientableDoubleCover K) (hτ : τ ∈ orientableDoubleCover K)
    (heq : σ.image Prod.fst = τ.image Prod.fst) :
    ∃ g : Multiplicative (ZMod 2), τ = σ.map ⟨(g • ·), MulAction.injective g⟩ := by
  obtain ⟨⟨⟨u₀, b₀⟩, hu₀σ⟩, _, _, _⟩ := mem_orientableDoubleCover_iff.mp hσ
  obtain ⟨⟨u₁, b₀'⟩, hu₀'τ, hu₀eq⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem _ hu₀σ)
  dsimp only at hu₀eq; subst hu₀eq
  let g : Multiplicative (ZMod 2) := if b₀ = b₀' then 1 else Multiplicative.ofAdd 1
  have hg₀ : g • (u₁, b₀) = (u₁, b₀') := by
    dsimp only [g]; split_ifs with hb
    · rw [hb, one_smul]
    · rw [sheetExchange_ofAdd_one_smul]; exact Prod.ext rfl (eq_not_of_ne_bool (Ne.symm hb)).symm
  let σ' := σ.map ⟨(g • ·), MulAction.injective g⟩
  have hσ' : σ' ∈ orientableDoubleCover K := IsSimplicialAction.smul_mem g hσ
  have hu₀σ' : (u₁, b₀') ∈ σ' := Finset.mem_map.mpr ⟨(u₁, b₀), hu₀σ, hg₀⟩
  have himgσ' : σ'.image Prod.fst = τ.image Prod.fst := (image_fst_map_smul g σ).trans heq
  refine ⟨g, Finset.eq_of_subset_of_card_le (fun ⟨v, bv⟩ hvτ ↦ ?_) (by
    rw [← Finset.card_image_of_injOn (mem_orientableDoubleCover_iff.mp hσ').2.1,
      ← Finset.card_image_of_injOn (mem_orientableDoubleCover_iff.mp hτ).2.1, himgσ'])⟩
  obtain ⟨⟨v', bv'⟩, hv'σ', hveq⟩ := Finset.mem_image.mp
    (himgσ'.symm ▸ Finset.mem_image_of_mem _ hvτ)
  dsimp only at hveq; subst hveq; suffices hbv : bv' = bv by rwa [← hbv]
  by_cases hvu : v' = u₁
  · subst hvu
    exact (congrArg Prod.snd ((mem_orientableDoubleCover_iff.mp hσ').2.1 hv'σ' hu₀σ' rfl)).trans
      (congrArg Prod.snd ((mem_orientableDoubleCover_iff.mp hτ).2.1 hvτ hu₀'τ rfl)).symm
  · have hp : ∀ {C : Finset (ι × Bool)} {b}, C ∈ orientableDoubleCover K → (u₁, b₀') ∈ C →
        (v', b) ∈ C → b = transportSign K u₁ v' b₀' := fun {_ b} hC huC hvC ↦
      ((orientableDoubleCover_oneSkeleton_adj_iff hK u₁ v' b₀' b).mp
        (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨fun h ↦ hvu (congrArg Prod.fst h).symm,
          ((orientableDoubleCover K).isRelLowerSet_faces hC).2
            (by simp [Finset.insert_subset_iff, huC, hvC]) (Finset.insert_nonempty _ _)⟩)).2
    exact (hp hσ' hu₀σ' hv'σ').trans (hp hτ hu₀'τ hvτ).symm

/-- Sheet exchange defines a free simplicial action of `Multiplicative (ZMod 2)` on
`orientableDoubleCover K`. -/
theorem isFreeSimplicialAction_orientableDoubleCover {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) :
    (orientableDoubleCover K).IsFreeSimplicialAction (Multiplicative (ZMod 2)) where
  eq_one_of_smul_mem g σ hσ u hu hgu := by
    classical
    have hEq := (mem_orientableDoubleCover_iff.mp hσ).2.1 hgu hu (sheetExchange_smul_fst g u)
    rcases zmod2_cases g with rfl | rfl
    · rfl
    · have hs := congrArg Prod.snd (sheetExchange_ofAdd_one_smul u ▸ hEq)
      simp only [sheetSwap_snd] at hs; cases u.2 <;> simp at hs
  exists_smul_eq_of_image_mk_eq σ τ hσ hτ himg := by
    classical
    have hsub : ∀ {A B : Finset (ι × Bool)},
        Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod 2)) (ι × Bool)) '' (A : Set _) =
          Quotient.mk _ '' (B : Set _) → A.image Prod.fst ⊆ B.image Prod.fst :=
      fun {A B} hAB v hv ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨q, hq, hqp⟩ : ∃ q ∈ B,
          Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod 2)) (ι × Bool)) q =
            Quotient.mk _ p := by
        have hm : Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod 2)) (ι × Bool)) p ∈
            Quotient.mk _ '' (B : Set _) := hAB ▸ ⟨p, hp, rfl⟩
        exact hm
      obtain ⟨g, hg⟩ := Quotient.exact hqp; change g • p = q at hg
      exact Finset.mem_image.mpr ⟨q, hq, by rw [← hg, sheetExchange_smul_fst]⟩
    exact exists_smul_eq_of_image_fst_eq hK hσ hτ
      (Finset.Subset.antisymm (hsub himg) (hsub himg.symm))

private lemma orbitRel_mk_eq_of_fst_eq {p q : ι × Bool} (h : p.1 = q.1) :
    Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod 2)) (ι × Bool)) p =
      Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod 2)) (ι × Bool)) q := by
  rcases p with ⟨u, bp⟩; rcases q with ⟨v, bq⟩; dsimp only at h; subst h
  cases bp <;> cases bq <;>
    first | rfl | exact Quotient.sound ⟨Multiplicative.ofAdd 1, by simp [sheetSwap]⟩

/-- Canonical simplicial equivalence between `(orientableDoubleCover K).quotient (Multiplicative
(ZMod 2))` and `K`. -/
def orientableDoubleCoverQuotientEquiv {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) :
    SimplicialEquiv ((orientableDoubleCover K).quotient
      (Multiplicative (ZMod 2))).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex where
  toEquiv :=
    { toFun := Quotient.lift Prod.fst fun _ _ ⟨g, hg⟩ ↦ by
        change g • _ = _ at hg; rw [← hg, sheetExchange_smul_fst]
      invFun := fun v ↦ Quotient.mk _ (v, false)
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | h p => exact orbitRel_mk_eq_of_fst_eq rfl
      right_inv := fun _ ↦ rfl }
  map_mem_iff' s := by
    classical
    change s.map _ ∈ K ↔ s ∈ (orientableDoubleCover K).quotient (Multiplicative (ZMod 2))
    rw [mem_quotient_iff_image]; constructor
    · intro hsK; obtain ⟨τ, hτ, hτimg⟩ := exists_lift_simplex hK hsK
      refine ⟨τ, hτ, ?_⟩; ext q; induction q using Quotient.inductionOn with | h p =>
      simp only [Finset.mem_image]; refine ⟨fun ⟨x, hxτ, hxp⟩ ↦ ?_, fun hqs ↦ ?_⟩
      · obtain ⟨g, hg⟩ := Quotient.exact hxp; change g • p = x at hg
        obtain ⟨q', hq's, hq'eq⟩ := Finset.mem_map.mp
          (hτimg ▸ Finset.mem_image.mpr ⟨x, hxτ, by rw [← hg, sheetExchange_smul_fst]⟩)
        rwa [← (by induction q' using Quotient.inductionOn with
          | h r => exact orbitRel_mk_eq_of_fst_eq hq'eq : q' = Quotient.mk _ p)]
      · obtain ⟨x, hxτ, hxp1⟩ := Finset.mem_image.mp
          (hτimg.symm ▸ Finset.mem_map.mpr ⟨Quotient.mk _ p, hqs, rfl⟩)
        exact ⟨x, hxτ, orbitRel_mk_eq_of_fst_eq hxp1⟩
    · rintro ⟨τ, hτ, rfl⟩; convert (mem_orientableDoubleCover_iff.mp hτ).2.2.1 using 1
      ext v; simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨x, hxτ, rfl⟩, hxv⟩ ↦ ⟨x, hxτ, hxv⟩,
        fun ⟨x, hxτ, hxv⟩ ↦ ⟨Quotient.mk _ x, ⟨x, hxτ, rfl⟩, hxv⟩⟩

/-- Canonical combinatorial orientation on `orientableDoubleCover K`. -/
noncomputable def doubleCoverOrient (K : AbstractSimplicialComplex ι)
    (a b c : ι × Bool) : Bool := by
  classical exact decide (localOrientStep K a.1 a.2 b.1 c.1)

/-- `doubleCoverOrient K` is a combinatorial orientation on `orientableDoubleCover K`. -/
theorem isCombOrientation_doubleCoverOrient {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) :
    IsCombOrientation (orientableDoubleCover K) (doubleCoverOrient K) := by
  classical
  refine isCombOrientation_iff.mpr ⟨fun a b c hab hbc hac ⟨σ, hσ, hset⟩ ↦ ?_,
    fun a b c d hab hac hbc had hbd hcd ⟨σ, hσ, hset₁⟩ ⟨τ, hτ, hset₂⟩ ↦ ?_⟩
  · have : σ = {a, b, c} := Finset.coe_inj.mp (by simpa using hset); subst this
    obtain ⟨_, hj, hi, hc⟩ := mem_orientableDoubleCover_iff.mp hσ
    have hab1 : a.1 ≠ b.1 := fun h ↦ hab (hj (by simp) (by simp) h)
    have hbc1 : b.1 ≠ c.1 := fun h ↦ hbc (hj (by simp) (by simp) h)
    have hac1 : a.1 ≠ c.1 := fun h ↦ hac (hj (by simp) (by simp) h)
    have htri : ({a.1, b.1, c.1} : Finset ι) ∈ K := by convert hi using 1; ext x; simp
    have hst := hc a (by simp) b (by simp) hab c.1 hac1.symm hbc1.symm htri
      (link_cyc hK a.1) (link_cyc hK b.1)
    constructor <;> simp only [doubleCoverOrient]
    · rw [localOrientStep_symm_iff (link_cyc hK b.1) b.2
        (link_adj hac1.symm hbc1 hab1.symm (tri_rot htri)), ← hst]
      by_cases hp : localOrientStep K a.1 a.2 b.1 c.1 <;> simp [hp]
    · rw [localOrientStep_symm_iff (link_cyc hK a.1) a.2 (link_adj hbc1 hab1 hac1 htri)]
      by_cases hp : localOrientStep K a.1 a.2 b.1 c.1 <;> simp [hp]
  · have hσeq : σ = {a, b, c} := Finset.coe_inj.mp (by simpa using hset₁)
    have hτeq : τ = {a, b, d} := Finset.coe_inj.mp (by simpa using hset₂); subst hσeq; subst hτeq
    obtain ⟨_, hj₁, hi₁, _⟩ := mem_orientableDoubleCover_iff.mp hσ
    obtain ⟨_, hj₂, hi₂, _⟩ := mem_orientableDoubleCover_iff.mp hτ
    have hab1 : a.1 ≠ b.1 := fun h ↦ hab (hj₁ (by simp) (by simp) h)
    have hac1 : a.1 ≠ c.1 := fun h ↦ hac (hj₁ (by simp) (by simp) h)
    have hbc1 : b.1 ≠ c.1 := fun h ↦ hbc (hj₁ (by simp) (by simp) h)
    have had1 : a.1 ≠ d.1 := fun h ↦ had (hj₂ (by simp) (by simp) h)
    have hbd1 : b.1 ≠ d.1 := fun h ↦ hbd (hj₂ (by simp) (by simp) h)
    have ht₁ : ({a.1, b.1, c.1} : Finset ι) ∈ K := by convert hi₁ using 1; ext x; simp
    have ht₂ : ({a.1, b.1, d.1} : Finset ι) ∈ K := by convert hi₂ using 1; ext x; simp
    have hcd1 : c.1 ≠ d.1 := fun h ↦ hcd <| Prod.ext h <|
      ((orientableDoubleCover_triangle_mem_iff hK hab1 hbc1 hac1 ht₁ _ _ _).mp hσ).2.trans
        (h ▸ ((orientableDoubleCover_triangle_mem_iff hK hab1 hbd1 had1 ht₂ _ _ _).mp hτ).2.symm)
    have hflip := localOrientStep_two_neighbors (link_cyc hK a.1) a.2 (link_adj hbc1 hab1 hac1 ht₁)
      (link_adj hbd1 hab1 had1 ht₂) hcd1
    intro heq; simp only [doubleCoverOrient, decide_eq_decide] at heq
    exact iff_not_self (heq.trans hflip)

/-- `orientableDoubleCover K` is always combinatorially orientable. -/
theorem isCombinatoriallyOrientable_orientableDoubleCover {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) : (orientableDoubleCover K).IsCombinatoriallyOrientable :=
  (isCombinatoriallyOrientable_iff_exists_isCombOrientation _).mpr
    ⟨doubleCoverOrient K, isCombOrientation_doubleCoverOrient hK⟩

end DoubleCoverDef

/-! ### 3. Vertex Links, Divisibility, Connectedness, and Euler Characteristic -/

section LinksConnectednessEuler
variable {ι : Type*}

private lemma mem_vertexLink_orientableDoubleCover_iff [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) (v : ι) (b : Bool)
    {ρ : Finset (ι × Bool)} :
    ρ ∈ (orientableDoubleCover K).vertexLink (v, b) ↔
      ρ.Nonempty ∧ Set.InjOn Prod.fst (ρ : Set (ι × Bool)) ∧ ρ.image Prod.fst ∈ K.vertexLink v ∧
      ∀ x ∈ ρ, x.2 = transportSign K v x.1 b := by
  rw [mem_vertexLink_iff, mem_vertexLink_iff]; constructor
  · rintro ⟨hρne, hvbnot, hins⟩; obtain ⟨_, hinj, himg, _⟩ := mem_orientableDoubleCover_iff.mp hins
    have hvnot : v ∉ ρ.image Prod.fst := fun hv ↦ by
      obtain ⟨x, hxρ, hxv⟩ := Finset.mem_image.mp hv
      exact hvbnot ((hinj (Finset.mem_insert_of_mem hxρ) (Finset.mem_insert_self _ _) hxv) ▸ hxρ)
    refine ⟨hρne, hinj.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)),
      ⟨hρne.image _, hvnot, by simpa [Finset.image_insert] using himg⟩, fun x hxρ ↦
      ((orientableDoubleCover_oneSkeleton_adj_iff hK v x.1 b x.2).mp
        (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨fun h ↦ hvbnot (h ▸ hxρ),
          ((orientableDoubleCover K).isRelLowerSet_faces hins).2
            (by simp [Finset.insert_subset_iff, hxρ]) (Finset.insert_nonempty _ _)⟩)).2⟩
  · rintro ⟨hρne, hinj, ⟨_, hvnot, hinsK⟩, hsign⟩
    refine ⟨hρne, fun h ↦ hvnot (Finset.mem_image_of_mem Prod.fst h), ?_⟩
    have h3 := hK.isSurfaceTriangulation.isPure_two.card_le hinsK
    rw [Finset.card_insert_of_notMem hvnot, Finset.card_image_of_injOn hinj] at h3
    have := Finset.card_pos.mpr hρne
    rcases (show ρ.card = 1 ∨ ρ.card = 2 by omega) with h1 | h2
    · obtain ⟨⟨u, bu⟩, rfl⟩ := Finset.card_eq_one.mp h1
      have hbu : bu = transportSign K v u b := hsign (u, bu) (by simp); rw [hbu]
      exact (AbstractSimplicialComplex.oneSkeleton_adj.mp
        ((orientableDoubleCover_oneSkeleton_adj_iff hK v u b _).mpr
          ⟨AbstractSimplicialComplex.oneSkeleton_adj.mpr
            ⟨fun h ↦ hvnot (by simp [h]), by simpa using hinsK⟩, rfl⟩)).2
    · obtain ⟨⟨u, bu⟩, ⟨w, bw⟩, hne, rfl⟩ := Finset.card_eq_two.mp h2
      have hbu : bu = transportSign K v u b := hsign (u, bu) (by simp)
      have hbw : bw = transportSign K v w b := hsign (w, bw) (by simp); rw [hbu, hbw]
      exact (orientableDoubleCover_triangle_mem_iff hK (fun h ↦ hvnot (by simp [h]))
        (fun h ↦ hne (hinj (by simp) (by simp) h)) (fun h ↦ hvnot (by simp [h]))
        (by simpa [Finset.image_insert] using hinsK) b _ _).mpr ⟨rfl, rfl⟩

private lemma image_lift_mem_vertexLink [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v : ι) (b : Bool) {ρ : Finset ι}
    (hρ : ρ ∈ K.vertexLink v) :
    ρ.image (fun u ↦ (u, transportSign K v u b)) ∈ (orientableDoubleCover K).vertexLink (v, b) := by
  refine (mem_vertexLink_orientableDoubleCover_iff hK v b).mpr
    ⟨(mem_vertexLink_iff.mp hρ).1.image _, fun x hx y hy hfst ↦ ?_,
     by rwa [show (ρ.image fun u ↦ (u, transportSign K v u b)).image Prod.fst = ρ by ext u; simp],
     fun x hx ↦ by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; rfl⟩
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  exact congrArg (fun u ↦ (u, transportSign K v u b)) hfst

private lemma vertexLink_eq_of_image_fst_eq [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {v : ι} {b : Bool} {τ₁ τ₂ : Finset (ι × Bool)}
    (h₁ : τ₁ ∈ (orientableDoubleCover K).vertexLink (v, b))
    (h₂ : τ₂ ∈ (orientableDoubleCover K).vertexLink (v, b))
    (heq : τ₁.image Prod.fst = τ₂.image Prod.fst) : τ₁ = τ₂ := by
  have hsub : ∀ {A B : Finset (ι × Bool)}, A ∈ (orientableDoubleCover K).vertexLink (v, b) →
      B ∈ (orientableDoubleCover K).vertexLink (v, b) → A.image Prod.fst = B.image Prod.fst →
      A ⊆ B := fun hA hB hAB ⟨u, bu⟩ hm ↦ by
    obtain ⟨⟨u', bu'⟩, hm', hu⟩ := Finset.mem_image.mp (hAB ▸ Finset.mem_image_of_mem _ hm)
    dsimp only at hu; subst hu
    have hbb : bu = bu' := (((mem_vertexLink_orientableDoubleCover_iff hK v b).mp hA).2.2.2
      _ hm).trans (((mem_vertexLink_orientableDoubleCover_iff hK v b).mp hB).2.2.2 _ hm').symm
    rwa [hbb]
  exact Finset.Subset.antisymm (hsub h₁ h₂ heq) (hsub h₂ h₁ heq.symm)

/-- Explicit face bijection between `K.vertexLink v` and `(orientableDoubleCover K).vertexLink
(v, b)`. -/
noncomputable def orientableDoubleCover_vertexLink_facesEquiv {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v : ι) (b : Bool) :
    (K.vertexLink v).faces ≃ ((orientableDoubleCover K).vertexLink (v, b)).faces := by
  classical
  exact
    { toFun := fun ρ ↦ ⟨ρ.1.image (fun u ↦ (u, transportSign K v u b)),
        image_lift_mem_vertexLink hK v b ρ.2⟩
      invFun := fun τ ↦ ⟨τ.1.image Prod.fst,
        ((mem_vertexLink_orientableDoubleCover_iff hK v b).mp τ.2).2.2.1⟩
      left_inv := fun _ ↦ Subtype.ext (by ext u; simp)
      right_inv := fun τ ↦ Subtype.ext (vertexLink_eq_of_image_fst_eq hK
        (image_lift_mem_vertexLink hK v b
          ((mem_vertexLink_orientableDoubleCover_iff hK v b).mp τ.2).2.2.1)
        τ.2 (by ext u; simp)) }

private lemma lifted_cyclic_enum_iff {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v : ι) (b : Bool) {m : ℕ} (c : Fin m → ι) :
    (Function.Injective c ∧ (K.vertexLink v).vertices = Set.range c ∧
      ∀ i j, (K.vertexLink v).oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j) ↔
    (Function.Injective (fun i ↦ (c i, transportSign K v (c i) b)) ∧
      ((orientableDoubleCover K).vertexLink (v, b)).vertices =
        Set.range (fun i ↦ (c i, transportSign K v (c i) b)) ∧
      ∀ i j, ((orientableDoubleCover K).vertexLink (v, b)).oneSkeleton.Adj
        (c i, transportSign K v (c i) b) (c j, transportSign K v (c j) b) ↔ cycAdj m i j) := by
  classical
  let lift : ι → ι × Bool := fun u ↦ (u, transportSign K v u b)
  have hinj : Function.Injective c ↔ Function.Injective (lift ∘ c) :=
    ⟨fun h i j hij ↦ h (congrArg Prod.fst hij), fun h i j hij ↦ h (congrArg lift hij)⟩
  have hverts : (K.vertexLink v).vertices = Set.range c ↔
      ((orientableDoubleCover K).vertexLink (v, b)).vertices = Set.range (lift ∘ c) := by
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · ext ⟨u, bu⟩; rw [mem_vertices_vertexLink_iff, orientableDoubleCover_oneSkeleton_adj_iff hK]
      simp only [Set.mem_range, Function.comp_apply, lift]
      refine ⟨fun ⟨hadj, hbu⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · obtain ⟨i, hi⟩ := (Set.ext_iff.mp hv u).mp (mem_vertices_vertexLink_iff.mpr hadj)
        exact ⟨i, by rw [hi, hbu]⟩
      · have h1 := congrArg Prod.fst hi; have h2 := congrArg Prod.snd hi
        dsimp only at h1 h2; subst h1; subst h2; exact ⟨enum_adj hv i, rfl⟩
    · ext u; rw [mem_vertices_vertexLink_iff]
      refine ⟨fun huv ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸
        ((orientableDoubleCover_oneSkeleton_adj_iff hK v (c i) b _).mp (enum_adj hv i)).1⟩
      obtain ⟨i, hi⟩ := (Set.ext_iff.mp hv (lift u)).mp (mem_vertices_vertexLink_iff.mpr
        ((orientableDoubleCover_oneSkeleton_adj_iff hK v u b _).mpr ⟨huv, rfl⟩))
      exact ⟨i, congrArg Prod.fst hi⟩
  have hadj : ∀ (hv : (K.vertexLink v).vertices = Set.range c) (i j : Fin m),
      ((orientableDoubleCover K).vertexLink (v, b)).oneSkeleton.Adj (lift (c i)) (lift (c j)) ↔
        (K.vertexLink v).oneSkeleton.Adj (c i) (c j) := fun hv i j ↦ by
    have hci := (enum_adj hv i).ne; have hcj := (enum_adj hv j).ne
    rw [oneSkeleton_vertexLink_adj_iff, oneSkeleton_vertexLink_adj_iff]
    exact ⟨fun ⟨hne, _, _, htri⟩ ↦ ⟨fun h ↦ hne (congrArg lift h), hci, hcj,
        by convert (mem_orientableDoubleCover_iff.mp htri).2.2.1 using 1; ext x; simp [lift]⟩,
      fun ⟨hne, _, _, htri⟩ ↦ ⟨fun h ↦ hne (congrArg Prod.fst h),
        fun h ↦ hci (congrArg Prod.fst h), fun h ↦ hcj (congrArg Prod.fst h),
        (orientableDoubleCover_triangle_mem_iff hK hci hne hcj htri b _ _).mpr ⟨rfl, rfl⟩⟩⟩
  exact ⟨fun ⟨hi, hv, ha⟩ ↦ ⟨hinj.mp hi, hverts.mp hv, fun i j ↦ (hadj hv i j).trans (ha i j)⟩,
    fun ⟨hi, hv, ha⟩ ↦ ⟨hinj.mpr hi, hverts.mpr hv,
      fun i j ↦ (hadj (hverts.mpr hv) i j).symm.trans (ha i j)⟩⟩

/-- Every vertex link `(orientableDoubleCover K).vertexLink (v, b)` is a link cycle. -/
theorem orientableDoubleCover_vertexLink_isLinkCycle {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v : ι) (b : Bool) :
    ((orientableDoubleCover K).vertexLink (v, b)).IsLinkCycle := by
  classical
  have hcyc := link_cyc hK v; obtain ⟨c, hc_inj, hc_verts, hc_adj⟩ := hcyc.exists_cyclic_enum
  have hpure : ((orientableDoubleCover K).vertexLink (v, b)).IsPure 1 :=
    PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ hρ ↦ by
      obtain ⟨_, _, hρimg, hsign⟩ := (mem_vertexLink_orientableDoubleCover_iff hK v b).mp hρ
      obtain ⟨e, he, hsub, hecard⟩ :=
        (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hcyc).2.1.exists_coface hρimg
      exact ⟨e.image (fun u ↦ (u, transportSign K v u b)), image_lift_mem_vertexLink hK v b he,
        fun x hx ↦ Finset.mem_image.mpr ⟨x.1, hsub (Finset.mem_image_of_mem Prod.fst hx),
          Prod.ext rfl (hsign x hx).symm⟩,
        by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), hecard]⟩
  obtain ⟨h1, h2, h3⟩ := (lifted_cyclic_enum_iff hK v b c).mp ⟨hc_inj, hc_verts, hc_adj⟩
  exact isLinkCycle_of_cyclic_enum hcyc.three_le_ncard_vertices hpure _ h1 h2 h3

private lemma valency_two_eq_ncard_link_edges {κ : Type*} (M : AbstractSimplicialComplex κ)
    (x : κ) : valency M 2 x = {ρ : Finset κ | ρ ∈ M.vertexLink x ∧ ρ.card = 2}.ncard := by
  classical
  rw [valency_def]
  refine Set.BijOn.ncard_eq (f := fun σ : Finset _ ↦ σ.erase x) ⟨fun σ ⟨hσ, hcard, hx⟩ ↦
    ⟨mem_vertexLink_iff.mpr ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx, hcard]; omega),
       Finset.notMem_erase x σ, by rwa [Finset.insert_erase hx]⟩,
     by rw [Finset.card_erase_of_mem hx, hcard]⟩,
    fun σ₁ h₁ σ₂ h₂ heq ↦ by
      dsimp only at heq; rw [← Finset.insert_erase h₁.2.2, ← Finset.insert_erase h₂.2.2, heq],
    fun ρ ⟨hρ, hcard⟩ ↦ by
      obtain ⟨_, hxnot, hins⟩ := mem_vertexLink_iff.mp hρ
      exact ⟨insert x ρ, ⟨hins, by rw [Finset.card_insert_of_notMem hxnot, hcard],
        Finset.mem_insert_self x ρ⟩, Finset.erase_insert hxnot⟩⟩

/-- The $2$-valency at `(v, b)` in `orientableDoubleCover K` equals the $2$-valency at `v` in
`K`. -/
theorem valency_orientableDoubleCover_two {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v : ι) (b : Bool) :
    valency (orientableDoubleCover K) 2 (v, b) = valency K 2 v := by
  classical
  rw [valency_two_eq_ncard_link_edges, valency_two_eq_ncard_link_edges]
  refine Set.BijOn.ncard_eq (f := fun ρ : Finset (ι × Bool) ↦ ρ.image Prod.fst)
    ⟨fun ρ ⟨hρ, hc⟩ ↦ ⟨((mem_vertexLink_orientableDoubleCover_iff hK v b).mp hρ).2.2.1,
       by rw [Finset.card_image_of_injOn
         ((mem_vertexLink_orientableDoubleCover_iff hK v b).mp hρ).2.1, hc]⟩,
     fun _ h₁ _ h₂ heq ↦ vertexLink_eq_of_image_fst_eq hK h₁.1 h₂.1 heq,
     fun σ ⟨hσ, hc⟩ ↦ ⟨σ.image (fun u ↦ (u, transportSign K v u b)),
       ⟨image_lift_mem_vertexLink hK v b hσ,
        by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), hc]⟩,
       by ext u; simp⟩⟩

/-- `orientableDoubleCover K` is $3$-divisible in dimension $2$ iff `K` is. -/
theorem isDivisibleInDim_orientableDoubleCover_iff {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) :
    IsDivisibleInDim (orientableDoubleCover K) 3 2 ↔ IsDivisibleInDim K 3 2 := by
  simp only [isDivisibleInDim_iff, valency_orientableDoubleCover_two hK]
  exact ⟨fun h v ↦ h (v, false), fun h ⟨v, _⟩ ↦ h v⟩

/-- When `K` is a non-orientable closed surface triangulation, the $1$-skeleton of
`orientableDoubleCover K` is connected. -/
theorem oneSkeleton_connected_orientableDoubleCover {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hnon : ¬ K.IsCombinatoriallyOrientable) :
    (orientableDoubleCover K).oneSkeleton.Connected := by
  classical
  obtain ⟨v₀⟩ := hK.isSurfaceTriangulation.nonempty
  have hlift : ∀ v, ∃ b, (orientableDoubleCover K).oneSkeleton.Reachable (v₀, false) (v, b) :=
    fun v ↦ by
      have hrt := (SimpleGraph.reachable_iff_reflTransGen v₀ v).mp
        (hK.isSurfaceTriangulation.oneSkeleton_connected.preconnected v₀ v)
      induction hrt with
      | refl => exact ⟨false, .refl _⟩
      | @tail a c _ hac ih =>
        obtain ⟨ba, hba⟩ := ih
        exact ⟨transportSign K a c ba, hba.trans
          (((orientableDoubleCover_oneSkeleton_adj_iff hK a c ba _).mpr ⟨hac, rfl⟩).reachable)⟩
  have hsw : ∀ x y, (orientableDoubleCover K).oneSkeleton.Reachable x y →
      (orientableDoubleCover K).oneSkeleton.Reachable (sheetSwap x) (sheetSwap y) :=
    fun x y hxy ↦ ((sheetSwapAut K).oneSkeleton_reachable_iff x y).mpr hxy
  have hflip : (orientableDoubleCover K).oneSkeleton.Reachable (v₀, false) (v₀, true) := by
    by_contra hnr
    have huniq : ∀ v, ∃! b, (orientableDoubleCover K).oneSkeleton.Reachable (v₀, false) (v, b) :=
      fun v ↦ by
        obtain ⟨b, hb⟩ := hlift v
        refine ⟨b, hb, fun b' hb' ↦ by_contra fun hne ↦ hnr (hb'.trans ?_)⟩
        rw [eq_not_of_ne_bool hne]; exact (hsw (v₀, false) (v, b) hb).symm
    let s : ι → ι × Bool := fun v ↦ (v, (huniq v).choose)
    have hse : ∀ u v, K.oneSkeleton.Adj u v → (s v).2 = transportSign K u v (s u).2 :=
      fun u v huv ↦ ((huniq v).choose_spec.2 _ (((huniq u).choose_spec.1).trans
        (((orientableDoubleCover_oneSkeleton_adj_iff hK u v (s u).2 _).mpr
          ⟨huv, rfl⟩).reachable))).symm
    have hst : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset ι) ∈ K →
        ({s a, s b, s c} : Finset (ι × Bool)) ∈ orientableDoubleCover K :=
      fun a b c hab hbc hac hm ↦
        (orientableDoubleCover_triangle_mem_iff hK hab hbc hac hm (s a).2 (s b).2 (s c).2).mpr
          ⟨hse a b (adj_of_tri hab hm), hse a c (adj_of_tri hac (tri_swap23 hm))⟩
    obtain ⟨ho1, ho2⟩ := isCombOrientation_iff.mp (isCombOrientation_doubleCoverOrient hK)
    have hne : ∀ {x y : ι}, x ≠ y → s x ≠ s y := fun h h' ↦ h (congrArg Prod.fst h')
    exact hnon <| (isCombinatoriallyOrientable_iff_finset (K := K)).mpr
      ⟨fun a b c ↦ doubleCoverOrient K (s a) (s b) (s c),
        fun a b c hab hbc hac hm ↦ ho1 (s a) (s b) (s c) (hne hab) (hne hbc) (hne hac)
          ⟨_, hst a b c hab hbc hac hm, by simp⟩,
        fun a b c d hab hac hbc had hbd hcd h1 h2 ↦ ho2 (s a) (s b) (s c) (s d) (hne hab)
          (hne hac) (hne hbc) (hne had) (hne hbd) (hne hcd)
          ⟨_, hst a b c hab hbc hac h1, by simp⟩ ⟨_, hst a b d hab hbd had h2, by simp⟩⟩
  have hall : ∀ x : ι × Bool, (orientableDoubleCover K).oneSkeleton.Reachable (v₀, false) x := by
    rintro ⟨v, b⟩; obtain ⟨b', hb'⟩ := hlift v
    by_cases hbb' : b = b'
    · rwa [hbb']
    · rw [eq_not_of_ne_bool hbb']; exact hflip.trans (hsw (v₀, false) (v, b') hb')
  have _ : Nonempty (ι × Bool) := ⟨(v₀, false)⟩
  exact ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩

/-- When `K` is a non-orientable closed surface triangulation, `orientableDoubleCover K` is a
surface triangulation. -/
theorem isSurfaceTriangulation_orientableDoubleCover {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hnon : ¬ K.IsCombinatoriallyOrientable) :
    (orientableDoubleCover K).IsSurfaceTriangulation := by
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  exact isSurfaceTriangulation_iff.mpr ⟨inferInstance,
    oneSkeleton_connected_orientableDoubleCover hK hnon,
    fun ⟨v, b⟩ ↦ Or.inl (orientableDoubleCover_vertexLink_isLinkCycle hK v b)⟩

/-- When `K` is a non-orientable closed surface triangulation, `orientableDoubleCover K` is a
closed surface triangulation. -/
theorem isClosedSurfaceTriangulation_orientableDoubleCover {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hnon : ¬ K.IsCombinatoriallyOrientable) :
    (orientableDoubleCover K).IsClosedSurfaceTriangulation :=
  isClosedSurfaceTriangulation_iff.mpr ⟨isSurfaceTriangulation_orientableDoubleCover hK hnon,
    fun ⟨v, b⟩ ↦ isInteriorVertex_iff.mpr (orientableDoubleCover_vertexLink_isLinkCycle hK v b)⟩

/-- Every $k$-simplex count doubles in `orientableDoubleCover K`. -/
theorem faceCount_orientableDoubleCover {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (k : ℕ) :
    (orientableDoubleCover K).faceCount k = 2 * K.faceCount k := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  let A := {τ : Finset (ι × Bool) //
    τ ∈ (orientableDoubleCover K).toPreAbstractSimplicialComplex ∧ τ.card = k + 1}
  let B := {σ : Finset ι // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = k + 1}
  let liftF : B → Finset (ι × Bool) := fun σ ↦ (exists_lift_simplex hK σ.2.1).choose
  have hlm : ∀ σ : B, liftF σ ∈ orientableDoubleCover K :=
    fun σ ↦ (exists_lift_simplex hK σ.2.1).choose_spec.1
  have hli : ∀ σ : B, (liftF σ).image Prod.fst = σ.1 :=
    fun σ ↦ (exists_lift_simplex hK σ.2.1).choose_spec.2
  let f : B × Multiplicative (ZMod 2) → A := fun ⟨σ, g⟩ ↦
    ⟨(liftF σ).map ⟨(g • ·), MulAction.injective g⟩, IsSimplicialAction.smul_mem g (hlm σ), by
      rw [Finset.card_map, ← Finset.card_image_of_injOn
        (mem_orientableDoubleCover_iff.mp (hlm σ)).2.1, hli σ, σ.2.2]⟩
  have hbij : Function.Bijective f := ⟨fun ⟨σ₁, g₁⟩ ⟨σ₂, g₂⟩ heq ↦ by
    have hv : (liftF σ₁).map ⟨(g₁ • ·), MulAction.injective g₁⟩ =
        (liftF σ₂).map ⟨(g₂ • ·), MulAction.injective g₂⟩ := congrArg Subtype.val heq
    have hσ : σ₁ = σ₂ := Subtype.ext (by
      rw [← hli σ₁, ← image_fst_map_smul g₁, hv, image_fst_map_smul g₂, hli σ₂])
    subst hσ; obtain ⟨⟨p, hp⟩, hinj, _, _⟩ := mem_orientableDoubleCover_iff.mp (hlm σ₁)
    obtain ⟨q, hq, hqp⟩ := Finset.mem_map.mp (hv ▸ Finset.mem_map.mpr ⟨p, hp, rfl⟩ :
      g₁ • p ∈ (liftF σ₁).map ⟨(g₂ • ·), MulAction.injective g₂⟩)
    dsimp only [Function.Embedding.coeFn_mk] at hqp
    have : q = p := hinj hq hp (by simpa using congrArg Prod.fst hqp); subst this
    refine Prod.ext rfl ?_
    rcases zmod2_cases g₁ with rfl | rfl <;> rcases zmod2_cases g₂ with rfl | rfl <;>
      first | rfl | (have hs := congrArg Prod.snd hqp; simp at hs),
    fun τ ↦ by
      obtain ⟨_, hinj, himg, _⟩ := mem_orientableDoubleCover_iff.mp τ.2.1
      let σ : B := ⟨τ.1.image Prod.fst, himg, by rw [Finset.card_image_of_injOn hinj, τ.2.2]⟩
      obtain ⟨g, hg⟩ := exists_smul_eq_of_image_fst_eq hK (hlm σ) τ.2.1 (hli σ)
      exact ⟨(σ, g), Subtype.ext hg.symm⟩⟩
  rw [AbstractSimplicialComplex.faceCount_def, AbstractSimplicialComplex.faceCount_def,
    PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
    Set.ncard_ofPred, Set.ncard_ofPred]
  change Nat.card A = 2 * Nat.card B
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card,
    mul_comm]

/-- The combinatorial Euler characteristic doubles: $\chi(\tilde K) = 2 \chi(K)$. -/
theorem eulerChar_orientableDoubleCover {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) :
    (orientableDoubleCover K).eulerChar = 2 * K.eulerChar := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  have hle : ∀ τ ∈ orientableDoubleCover K, τ.card ≤ 2 + 1 := fun τ hτ ↦ by
    obtain ⟨_, hinj, himg, _⟩ := mem_orientableDoubleCover_iff.mp hτ
    rw [← Finset.card_image_of_injOn hinj]; exact hK.isSurfaceTriangulation.isPure_two.card_le himg
  rw [AbstractSimplicialComplex.eulerChar_eq_sum_faceCount (Set.toFinite _) hle,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hK.isSurfaceTriangulation.eulerChar_eq, faceCount_orientableDoubleCover hK 0,
    faceCount_orientableDoubleCover hK 1, faceCount_orientableDoubleCover hK 2]
  push_cast; ring

end LinksConnectednessEuler

/-! ### 4. Topological Double Cover on Geometric Realizations -/

section TopologicalDoubleCover
variable {ι : Type*}

/-- The sheet-exchange self-homeomorphism on `(orientableDoubleCover K).Realization`. -/
noncomputable def sheetSwapHomeomorph (K : AbstractSimplicialComplex ι) :
    (orientableDoubleCover K).Realization ≃ₜ (orientableDoubleCover K).Realization := by
  classical
  let f := (sheetSwapAut K).toSimplicialMap
  have hff : f.comp f = SimplicialMap.id (orientableDoubleCover K).toPreAbstractSimplicialComplex :=
    DFunLike.ext _ _ fun p ↦ by
      simp [f, SimplicialMap.comp_apply, SimplicialMap.id_apply,
        SimplicialEquiv.toSimplicialMap_apply]
  exact f.realizationHomeomorph f hff hff

@[simp] theorem sheetSwapHomeomorph_val (K : AbstractSimplicialComplex ι)
    (x : (orientableDoubleCover K).Realization) :
    (sheetSwapHomeomorph K x : (ι × Bool) →₀ ℝ) = Finsupp.mapDomain sheetSwap x.1 := by
  classical
  unfold sheetSwapHomeomorph
  rw [SimplicialMap.realizationHomeomorph_apply, SimplicialMap.realizationMap_val]; congr 1

theorem sheetSwapHomeomorph_involutive (K : AbstractSimplicialComplex ι) :
    Function.Involutive (sheetSwapHomeomorph K) := fun x ↦ Subtype.ext <| by
  rw [sheetSwapHomeomorph_val, sheetSwapHomeomorph_val, ← Finsupp.mapDomain_comp,
    show sheetSwap ∘ sheetSwap = (id : ι × Bool → ι × Bool) from funext sheetSwap_sheetSwap,
    Finsupp.mapDomain_id]

theorem sheetSwapHomeomorph_ne_self (K : AbstractSimplicialComplex ι)
    (x : (orientableDoubleCover K).Realization) : sheetSwapHomeomorph K x ≠ x := by
  classical
  intro heq; obtain ⟨⟨p, hp⟩, hinj, _, _⟩ := mem_orientableDoubleCover_iff.mp (support_mem _ x)
  have hval := congrArg (fun y : (orientableDoubleCover K).Realization ↦ y.1 (sheetSwap p)) heq
  rw [sheetSwapHomeomorph_val, Finsupp.mapDomain_apply_of_injective sheetSwap_injective] at hval
  have hsnd := congrArg Prod.snd (hinj (show sheetSwap p ∈ x.1.support from
    Finsupp.mem_support_iff.mpr (hval ▸ Finsupp.mem_support_iff.mp hp)) hp rfl)
  simp only [sheetSwap_snd] at hsnd; cases p.2 <;> simp at hsnd

/-- Left `Multiplicative (ZMod 2)`-action on `(orientableDoubleCover K).Realization` by sheet
exchange. -/
noncomputable scoped instance instRealizationMulActionOrientableDoubleCover
    (K : AbstractSimplicialComplex ι) :
    MulAction (Multiplicative (ZMod 2)) (orientableDoubleCover K).Realization where
  smul g x := if Multiplicative.toAdd g = 0 then x else sheetSwapHomeomorph K x
  one_smul x := by change (if (0 : ZMod 2) = 0 then x else sheetSwapHomeomorph K x) = x; simp
  mul_smul g h x := by
    exact zmod2_mul_smul_aux (sheetSwapHomeomorph K) (sheetSwapHomeomorph_involutive K) g h x

@[scoped simp] theorem sheetExchange_realization_ofAdd_one_smul (K : AbstractSimplicialComplex ι)
    (x : (orientableDoubleCover K).Realization) :
    (Multiplicative.ofAdd (1 : ZMod 2)) • x = sheetSwapHomeomorph K x := by
  change (if (1 : ZMod 2) = 0 then x else sheetSwapHomeomorph K x) = sheetSwapHomeomorph K x; simp

/-- The orbit quotient map of `(orientableDoubleCover K).Realization` is a topological double
cover (`IsDoubleCover`). -/
theorem isDoubleCover_orbitRelQuotient_orientableDoubleCover (K : AbstractSimplicialComplex ι) :
    IsDoubleCover (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod 2))
      (orientableDoubleCover K).Realization)) := by
  have hrel : MulAction.orbitRel (Subgroup.zpowers (sheetSwapHomeomorph K))
        (orientableDoubleCover K).Realization =
      MulAction.orbitRel (Multiplicative (ZMod 2)) (orientableDoubleCover K).Realization := by
    ext x y; simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]; constructor
    · rintro ⟨γ, rfl⟩
      rcases (Homeomorph.mem_zpowers_iff_eq_one_or_eq (sheetSwapHomeomorph_involutive K)).mp γ.2
        with h1 | hτ
      · exact ⟨1, by simp [MulAction.subgroup_smul_def, h1]⟩
      · exact ⟨Multiplicative.ofAdd 1, (sheetExchange_realization_ofAdd_one_smul K y).trans
          (by change sheetSwapHomeomorph K y = (γ : _ ≃ₜ _) y; rw [hτ])⟩
    · rintro ⟨g, rfl⟩; rcases zmod2_cases g with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨⟨sheetSwapHomeomorph K, Subgroup.mem_zpowers _⟩,
          (sheetExchange_realization_ofAdd_one_smul K y).symm⟩
  exact (Homeomorph.isDoubleCover_orbitRelQuotient_zpowers (sheetSwapHomeomorph_involutive K)
    (sheetSwapHomeomorph_ne_self K)).homeomorph_comp
    { toFun := Quotient.lift (Quotient.mk _) fun _ _ h ↦ Quotient.sound (hrel ▸ h)
      invFun := Quotient.lift (Quotient.mk _) fun _ _ h ↦ Quotient.sound (hrel.symm ▸ h)
      left_inv := fun q ↦ by induction q using Quotient.inductionOn with | h x => rfl
      right_inv := fun q ↦ by induction q using Quotient.inductionOn with | h x => rfl
      continuous_toFun := continuous_quot_lift _ continuous_quot_mk
      continuous_invFun := continuous_quot_lift _ continuous_quot_mk }

/-- The simplicial covering projection `orientableDoubleCover K → K` given by `Prod.fst`. -/
def orientableDoubleCoverProjSimplicialMap [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    SimplicialMap (orientableDoubleCover K).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex where
  toFun := Prod.fst
  map_face' _ hτ := (mem_orientableDoubleCover_iff.mp hτ).2.2.1
@[simp, grind =] theorem orientableDoubleCoverProjSimplicialMap_apply [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (p : ι × Bool) :
    orientableDoubleCoverProjSimplicialMap K p = p.1 := by rfl

private lemma projRealizationMap_smul [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (g : Multiplicative (ZMod 2)) (x : (orientableDoubleCover K).Realization) :
    (orientableDoubleCoverProjSimplicialMap K).realizationMap (g • x) =
      (orientableDoubleCoverProjSimplicialMap K).realizationMap x := Subtype.ext <| by
  rcases zmod2_cases g with rfl | rfl
  · simp
  · rw [sheetExchange_realization_ofAdd_one_smul, SimplicialMap.realizationMap_val,
      SimplicialMap.realizationMap_val, sheetSwapHomeomorph_val, ← Finsupp.mapDomain_comp]; rfl

/-- The orbit quotient of `(orientableDoubleCover K).Realization` by sheet exchange is homeomorphic
to `K.Realization`. -/
noncomputable def orientableDoubleCoverRealizationQuotientHomeomorph [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) :
    MulAction.orbitRel.Quotient (Multiplicative (ZMod 2))
      (orientableDoubleCover K).Realization ≃ₜ K.Realization := by
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  have _ : CompactSpace (orientableDoubleCover K).Realization :=
    (compactSpace_realization_iff_finite _).mpr inferInstance
  let pMap := (orientableDoubleCoverProjSimplicialMap K).realizationMap
  let qProj : MulAction.orbitRel.Quotient (Multiplicative (ZMod 2))
      (orientableDoubleCover K).Realization → K.Realization :=
    Quotient.lift pMap fun x y ⟨g, hg⟩ ↦ by
      change g • y = x at hg; rw [← hg]; exact projRealizationMap_smul K g y
  have hcoord : ∀ (x : (orientableDoubleCover K).Realization) {p : ι × Bool},
      p ∈ x.1.support → (pMap x).1 p.1 = x.1 p := fun x {_} hp ↦ by
    rw [SimplicialMap.realizationMap_val]
    exact Finsupp.mapDomain_apply' (x.1.support : Set (ι × Bool)) x.1 Set.Subset.rfl
      (mem_orientableDoubleCover_iff.mp (support_mem _ x)).2.1 hp
  have hbij : Function.Bijective qProj := ⟨fun q₁ q₂ heq ↦ by
    induction q₁ using Quotient.inductionOn with | h x₁ =>
    induction q₂ using Quotient.inductionOn with | h x₂ =>
    change pMap x₁ = pMap x₂ at heq
    have hsupp : ∀ x : (orientableDoubleCover K).Realization,
        (pMap x).1.support = x.1.support.image Prod.fst := fun x ↦ by
      have h := TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap
        (orientableDoubleCoverProjSimplicialMap K) x
      rwa [show ⇑(orientableDoubleCoverProjSimplicialMap K) = Prod.fst from
        funext (orientableDoubleCoverProjSimplicialMap_apply K)] at h
    obtain ⟨g, hg⟩ := exists_smul_eq_of_image_fst_eq hK (support_mem _ x₁) (support_mem _ x₂)
      ((hsupp x₁).symm.trans ((congrArg (fun z : K.Realization ↦ z.1.support) heq).trans
        (hsupp x₂)))
    refine Quotient.sound ⟨g⁻¹, ?_⟩; change g⁻¹ • x₂ = x₁
    suffices h : g • x₁ = x₂ by rw [← h, inv_smul_smul]
    have hgx : (g • x₁).1.support = x₂.1.support := by
      rw [hg]; rcases zmod2_cases g with rfl | rfl
      · ext p; simp
      · rw [sheetExchange_realization_ofAdd_one_smul]; ext p
        simp only [Finsupp.mem_support_iff, sheetSwapHomeomorph_val, Finset.mem_map,
          Function.Embedding.coeFn_mk, sheetExchange_ofAdd_one_smul]
        refine ⟨fun hne ↦ ⟨sheetSwap p, ?_, sheetSwap_sheetSwap p⟩, fun ⟨q, hq, hqp⟩ ↦ by
          rwa [← hqp, Finsupp.mapDomain_apply_of_injective sheetSwap_injective]⟩
        rwa [← Finsupp.mapDomain_apply_of_injective sheetSwap_injective x₁.1 (sheetSwap p),
          sheetSwap_sheetSwap]
    have hpg : pMap (g • x₁) = pMap x₂ := (projRealizationMap_smul K g x₁).trans heq
    apply Subtype.ext; ext r
    by_cases hr : r ∈ x₂.1.support
    · rw [← hcoord (g • x₁) (hgx ▸ hr), ← hcoord x₂ hr]
      exact congrArg (fun z : K.Realization ↦ z.1 r.1) hpg
    · rw [Finsupp.notMem_support_iff.mp (hgx ▸ hr), Finsupp.notMem_support_iff.mp hr],
    fun y ↦ by
      obtain ⟨τ, hτ, hτimg⟩ := exists_lift_simplex hK (support_mem K y)
      let s : ι → ι × Bool := fun v ↦ if (v, false) ∈ τ then (v, false) else (v, true)
      have hsm : ∀ p ∈ τ, s p.1 = p := fun ⟨v, bv⟩ hvτ ↦ by
        dsimp only [s]; split_ifs with hf
        · exact (mem_orientableDoubleCover_iff.mp hτ).2.1 hf hvτ rfl
        · cases bv; exacts [(hf hvτ).elim, rfl]
      have hs_img : y.1.support.image s = τ := by
        ext p; simp only [Finset.mem_image]
        refine ⟨fun ⟨u, hu, hsu⟩ ↦ ?_, fun hpτ ↦
          ⟨p.1, hτimg ▸ Finset.mem_image_of_mem Prod.fst hpτ, hsm p hpτ⟩⟩
        obtain ⟨q, hqτ, hqu⟩ := Finset.mem_image.mp (hτimg.symm ▸ hu)
        rwa [← hsu, ← hqu, hsm q hqτ]
      have hx_mem : Finsupp.mapDomain s y.1 ∈
          (standardGeometricComplex (orientableDoubleCover K)).space := by
        refine mem_realization_iff.mpr ⟨τ, hτ, ?_⟩
        convert (mem_standardSimplex_iff (σ := τ) (x := Finsupp.mapDomain s y.1)).mpr
          ⟨fun p ↦ ?_, ?_, Finsupp.mapDomain_support.trans (by rw [hs_img])⟩ using 1
        · ext z; simp
        · rw [Finsupp.mapDomain, Finsupp.sum_apply]; refine Finsupp.sum_nonneg fun v _ ↦ ?_
          rw [Finsupp.single_apply]; split_ifs; exacts [Realization.nonneg K y v, le_rfl]
        · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
          exact Realization.sum_eq_one K y
      refine ⟨Quotient.mk _ ⟨Finsupp.mapDomain s y.1, hx_mem⟩, Subtype.ext ?_⟩
      change (pMap ⟨Finsupp.mapDomain s y.1, hx_mem⟩).1 = y.1
      rw [SimplicialMap.realizationMap_val]
      change Finsupp.mapDomain Prod.fst (Finsupp.mapDomain s y.1) = y.1
      rw [← Finsupp.mapDomain_comp, show Prod.fst ∘ s = id from funext fun v ↦ by
        dsimp only [Function.comp_apply, id_eq, s]; split_ifs <;> rfl, Finsupp.mapDomain_id]⟩
  exact (continuous_quot_lift _ pMap.continuous).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective qProj hbij)

/-- The geometric realization of the covering projection `orientableDoubleCover K → K` is a
topological double cover (`IsDoubleCover`). -/
theorem isDoubleCover_projRealizationMap [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) :
    IsDoubleCover (orientableDoubleCoverProjSimplicialMap K).realizationMap :=
  (isDoubleCover_orbitRelQuotient_orientableDoubleCover K).homeomorph_comp
    (orientableDoubleCoverRealizationQuotientHomeomorph hK)

end TopologicalDoubleCover

/-! ### 5. Weak Edge Labelings, Deck Invariance, and Non-Orientable Surfaces -/

section LabelingsAndSection5
variable {ι κ : Type*}

/-- A weak edge labeling on `K`: an edge map `lam : Sym2 ι → ZMod 3` valued in `{0, 1}` on every
edge of `K`, whose zeros around every cyclic vertex link occupy a single residue class mod `3`. -/
def IsWeakEdgeLabeling (K : AbstractSimplicialComplex ι) (lam : Sym2 ι → ZMod 3) : Prop :=
  (∀ u v : ι, K.oneSkeleton.Adj u v → lam s(u, v) = 0 ∨ lam s(u, v) = 1) ∧
    ∀ v : ι, ∀ (m : ℕ) (c : Fin m → ι), Function.Injective c →
      (K.vertexLink v).vertices = Set.range c →
      (∀ i j, (K.vertexLink v).oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j) →
      ∃ r : Fin 3, ∀ i : Fin m, lam s(v, c i) = 0 ↔ i.val % 3 = r.val

theorem isWeakEdgeLabeling_def (K : AbstractSimplicialComplex ι) (lam : Sym2 ι → ZMod 3) :
    IsWeakEdgeLabeling K lam ↔
      (∀ u v : ι, K.oneSkeleton.Adj u v → lam s(u, v) = 0 ∨ lam s(u, v) = 1) ∧
        ∀ v : ι, ∀ (m : ℕ) (c : Fin m → ι), Function.Injective c →
          (K.vertexLink v).vertices = Set.range c →
          (∀ i j, (K.vertexLink v).oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j) →
          ∃ r : Fin 3, ∀ i : Fin m, lam s(v, c i) = 0 ↔ i.val % 3 = r.val := by rfl

@[simp, grind =]
theorem isWeakEdgeLabeling_iff {K : AbstractSimplicialComplex ι} {lam : Sym2 ι → ZMod 3} :
    IsWeakEdgeLabeling K lam ↔
      (∀ u v : ι, K.oneSkeleton.Adj u v → lam s(u, v) = 0 ∨ lam s(u, v) = 1) ∧
        ∀ v : ι, ∀ (m : ℕ) (c : Fin m → ι), Function.Injective c →
          (K.vertexLink v).vertices = Set.range c →
          (∀ i j, (K.vertexLink v).oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j) →
          ∃ r : Fin 3, ∀ i : Fin m, lam s(v, c i) = 0 ↔ i.val % 3 = r.val := by rfl

/-- Pulling back a weak edge labeling along any simplicial equivalence preserves weak labelings. -/
theorem IsWeakEdgeLabeling.comp_simplicialEquiv {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ}
    (e : SimplicialEquiv K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {lam : Sym2 κ → ZMod 3} (hlam : IsWeakEdgeLabeling L lam) :
    IsWeakEdgeLabeling K (lam ∘ Sym2.map e) := by
  classical
  refine ⟨fun u v huv ↦ hlam.1 (e u) (e v) ((e.oneSkeleton_adj_iff u v).mpr huv),
    fun v m c hc_inj hc_verts hc_adj ↦ hlam.2 (e v) m (fun i ↦ e (c i))
      (e.toEquiv.injective.comp hc_inj) (by
        ext y; rw [mem_vertices_vertexLink_iff]
        refine ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ (e.oneSkeleton_adj_iff v (c i)).mpr
          (enum_adj hc_verts i)⟩
        obtain ⟨i, hi⟩ := (Set.ext_iff.mp hc_verts (e.symm y)).mp <| mem_vertices_vertexLink_iff.mpr
          <| (e.oneSkeleton_adj_iff v (e.symm y)).mp (by simpa [e.apply_symm_apply] using hy)
        exact ⟨i, by dsimp only; rw [hi, e.apply_symm_apply]⟩) (fun i j ↦ by
        rw [← hc_adj i j, oneSkeleton_vertexLink_adj_iff, oneSkeleton_vertexLink_adj_iff,
          show ({e v, e (c i), e (c j)} : Finset κ) = ({v, c i, c j} : Finset ι).image e by
            ext y; simp]
        exact and_congr e.toEquiv.injective.ne_iff (and_congr e.toEquiv.injective.ne_iff
          (and_congr e.toEquiv.injective.ne_iff (e.image_mem_iff _))))⟩

/-- Pulling back a weak edge labeling along any simplicial automorphism `d` yields a weak edge
labeling `lam ∘ Sym2.map d`. -/
theorem IsWeakEdgeLabeling.comp_simplicialAut {K : AbstractSimplicialComplex ι}
    (d : SimplicialAut K.toPreAbstractSimplicialComplex) {lam : Sym2 ι → ZMod 3}
    (hlam : IsWeakEdgeLabeling K lam) : IsWeakEdgeLabeling K (lam ∘ Sym2.map d) :=
  hlam.comp_simplicialEquiv d

/-- Deck-transformation invariance for the sheet-exchange automorphism of
`orientableDoubleCover K`. -/
theorem IsWeakEdgeLabeling.comp_sheetSwapAut {K : AbstractSimplicialComplex ι}
    {lam : Sym2 (ι × Bool) → ZMod 3} (hlam : IsWeakEdgeLabeling (orientableDoubleCover K) lam) :
    IsWeakEdgeLabeling (orientableDoubleCover K) (lam ∘ Sym2.map (sheetSwapAut K)) :=
  hlam.comp_simplicialAut (sheetSwapAut K)

/-- Explicit `Multiplicative (ZMod 2)` deck action on weak edge labelings of
`orientableDoubleCover K`. -/
@[instance_reducible]
def deckWeakLabelingMulAction (K : AbstractSimplicialComplex ι) :
    MulAction (Multiplicative (ZMod 2))
      {lam : Sym2 (ι × Bool) → ZMod 3 // IsWeakEdgeLabeling (orientableDoubleCover K) lam} where
  smul g lam := if Multiplicative.toAdd g = 0 then lam
    else ⟨lam.1 ∘ Sym2.map (sheetSwapAut K), lam.2.comp_sheetSwapAut⟩
  one_smul lam := by change (if (0 : ZMod 2) = 0 then lam else _) = lam; simp
  mul_smul g h lam := by
    exact zmod2_mul_smul_aux (fun w ↦ ⟨w.1 ∘ Sym2.map (sheetSwapAut K), w.2.comp_sheetSwapAut⟩)
      (fun w ↦ Subtype.ext <| funext fun e ↦ by
        simp [Function.comp_def, Sym2.map_map, sheetSwapAut_apply, sheetSwap_sheetSwap]) g h lam

private lemma mod3_of_dvd {m a : ℕ} (h3 : 3 ∣ m) : (a % m) % 3 = a % 3 := by
  obtain ⟨q, rfl⟩ := h3; exact Nat.mod_mul_right_mod a 3 q

private lemma cycAdj_mod3_ne {m : ℕ} (hm0 : 0 < m) (h3 : 3 ∣ m) {i j : Fin m}
    (hadj : cycAdj m i j) : i.val % 3 ≠ j.val % 3 := by
  rcases (cycAdj_iff_eq_next_or_prev hm0 i j).mp hadj with rfl | rfl
  · have h := congrArg (· % 3) (cycNext_val hm0 i); rw [mod3_of_dvd h3] at h; omega
  · have h := congrArg (· % 3) (cycNext_val hm0 (cycPrev hm0 i))
    rw [cycNext_cycPrev, mod3_of_dvd h3] at h; omega

private lemma exists_cycAdj_mod3 {m : ℕ} (hm0 : 0 < m) (h3 : 3 ∣ m) (i : Fin m) {r : Fin 3}
    (hne : i.val % 3 ≠ r.val) : ∃ j : Fin m, cycAdj m i j ∧ j.val % 3 = r.val := by
  have hnx : (cycNext hm0 i).val % 3 = (i.val + 1) % 3 := by rw [cycNext_val, mod3_of_dvd h3]
  have hpr : (cycPrev hm0 i).val % 3 = (i.val + 2) % 3 := by
    have h := congrArg (· % 3) (cycNext_val hm0 (cycPrev hm0 i))
    rw [cycNext_cycPrev, mod3_of_dvd h3] at h; omega
  by_cases h1 : (i.val + 1) % 3 = r.val
  · exact ⟨cycNext hm0 i, (cycAdj_iff_eq_next_or_prev hm0 _ _).mpr (Or.inl rfl), hnx.trans h1⟩
  · exact ⟨cycPrev hm0 i, (cycAdj_iff_eq_next_or_prev hm0 _ _).mpr (Or.inr rfl),
      hpr.trans (by have := r.isLt; omega)⟩

private lemma weakLabeling_eq_at_neighbors_of_same_res {L : AbstractSimplicialComplex κ}
    {l₁ l₂ : Sym2 κ → ZMod 3} (hl₁ : IsWeakEdgeLabeling L l₁) (hl₂ : IsWeakEdgeLabeling L l₂)
    {v : κ} {m : ℕ} {c : Fin m → κ} (hc_v : (L.vertexLink v).vertices = Set.range c) {r : Fin 3}
    (hr₁ : ∀ i : Fin m, l₁ s(v, c i) = 0 ↔ i.val % 3 = r.val)
    (hr₂ : ∀ i : Fin m, l₂ s(v, c i) = 0 ↔ i.val % 3 = r.val) :
    ∀ u, L.oneSkeleton.Adj v u → l₁ s(v, u) = l₂ s(v, u) := fun u hvu ↦ by
  obtain ⟨i, rfl⟩ := (Set.ext_iff.mp hc_v u).mp (mem_vertices_vertexLink_iff.mpr hvu)
  have h0 : l₁ s(v, c i) = 0 ↔ l₂ s(v, c i) = 0 := (hr₁ i).trans (hr₂ i).symm
  rcases hl₁.1 v (c i) hvu with h1 | h1 <;> rcases hl₂.1 v (c i) hvu with h2 | h2
  · rw [h1, h2]
  · exact absurd (h0.mp h1) (by rw [h2]; decide)
  · exact absurd (h0.mpr h2) (by rw [h1]; decide)
  · rw [h1, h2]

private lemma weakLabeling_triangle_ne_zero [DecidableEq κ] {L : AbstractSimplicialComplex κ}
    (hL : L.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim L 3 2) {l : Sym2 κ → ZMod 3}
    (hl : IsWeakEdgeLabeling L l) {v w z : κ} (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (htri : ({v, w, z} : Finset κ) ∈ L) (hl0 : l s(v, z) = 0) : l s(w, z) ≠ 0 := fun hlwz ↦ by
  have hcz := link_cyc hL z
  have hmz : 0 < (L.vertexLink z).vertices.ncard := by have := hcz.three_le_ncard_vertices; omega
  obtain ⟨cz, hcz_inj, hcz_v, hcz_adj⟩ := hcz.exists_cyclic_enum
  obtain ⟨rz, hrz⟩ := hl.2 z _ cz hcz_inj hcz_v hcz_adj
  obtain ⟨av, hav⟩ := (Set.ext_iff.mp hcz_v v).mp
    (mem_vertices_vertexLink_iff.mpr (adj_of_tri hvz.symm (tri_rot (tri_rot htri))))
  obtain ⟨aw, haw⟩ := (Set.ext_iff.mp hcz_v w).mp (mem_vertices_vertexLink_iff.mpr
    (adj_of_tri hwz.symm (tri_swap23 (tri_rot (tri_rot htri)))))
  exact cycAdj_mod3_ne hmz ((isDivisibleInDim_three_two_iff hL).mp hdiv z)
    ((hcz_adj av aw).mp (by
      rw [hav, haw]
      exact link_adj hvw hvz.symm hwz.symm (tri_rot (tri_rot htri))))
    (((hrz av).mp (by rw [hav, Sym2.eq_swap]; exact hl0)).trans
      ((hrz aw).mp (by rw [haw, Sym2.eq_swap]; exact hlwz)).symm)

private lemma weakLabeling_eq_of_eq_at_vertex {L : AbstractSimplicialComplex κ}
    (hL : L.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim L 3 2)
    {l₁ l₂ : Sym2 κ → ZMod 3} (hl₁ : IsWeakEdgeLabeling L l₁) (hl₂ : IsWeakEdgeLabeling L l₂)
    {v₀ : κ} (hag₀ : ∀ u, L.oneSkeleton.Adj v₀ u → l₁ s(v₀, u) = l₂ s(v₀, u)) :
    ∀ u v, L.oneSkeleton.Adj u v → l₁ s(u, v) = l₂ s(u, v) := fun u ↦ by
  classical
  have hrt := (SimpleGraph.reachable_iff_reflTransGen v₀ u).mp
    (hL.isSurfaceTriangulation.oneSkeleton_connected.preconnected v₀ u)
  induction hrt with
  | refl => exact hag₀
  | @tail v w _ hvw hag =>
    have hcw := link_cyc hL w
    have hmw : 0 < (L.vertexLink w).vertices.ncard := by have := hcw.three_le_ncard_vertices; omega
    obtain ⟨cw, hcw_inj, hcw_v, hcw_adj⟩ := hcw.exists_cyclic_enum
    obtain ⟨r₁, hr₁⟩ := hl₁.2 w _ cw hcw_inj hcw_v hcw_adj
    obtain ⟨r₂, hr₂⟩ := hl₂.2 w _ cw hcw_inj hcw_v hcw_adj
    obtain ⟨iv, hiv⟩ := (Set.ext_iff.mp hcw_v v).mp (mem_vertices_vertexLink_iff.mpr hvw.symm)
    have hreq : r₁ = r₂ := by
      by_cases h0 : l₁ s(v, w) = 0
      · have h0' : l₂ s(v, w) = 0 := (hag w hvw).symm.trans h0
        rw [Sym2.eq_swap, ← hiv] at h0 h0'
        exact Fin.ext (((hr₁ iv).mp h0).symm.trans ((hr₂ iv).mp h0'))
      · have hcv := link_cyc hL v
        have hmv : 0 < (L.vertexLink v).vertices.ncard := by
          have := hcv.three_le_ncard_vertices; omega
        obtain ⟨cv, hcv_inj, hcv_v, hcv_adj⟩ := hcv.exists_cyclic_enum
        obtain ⟨rv, hrv⟩ := hl₁.2 v _ cv hcv_inj hcv_v hcv_adj
        obtain ⟨iw, hiw⟩ := (Set.ext_iff.mp hcv_v w).mp (mem_vertices_vertexLink_iff.mpr hvw)
        obtain ⟨iz, hadj_wz, hiz_r⟩ := exists_cycAdj_mod3 hmv
          ((isDivisibleInDim_three_two_iff hL).mp hdiv v) iw (fun h ↦ h0 (hiw ▸ (hrv iw).mpr h))
        obtain ⟨hne_wz, hvw_ne, hvz_ne, htri⟩ := oneSkeleton_vertexLink_adj_iff.mp
          (hiw ▸ (hcv_adj iw iz).mpr hadj_wz)
        set z := cv iz
        have hlvz₁ : l₁ s(v, z) = 0 := (hrv iz).mpr hiz_r
        have hlvz₂ : l₂ s(v, z) = 0 :=
          (hag z (adj_of_tri hvz_ne (tri_swap23 htri))).symm.trans hlvz₁
        obtain ⟨izw, hizw⟩ := (Set.ext_iff.mp hcw_v z).mp
          (mem_vertices_vertexLink_iff.mpr (adj_of_tri hne_wz (tri_rot htri)))
        have hne_mod := cycAdj_mod3_ne hmw ((isDivisibleInDim_three_two_iff hL).mp hdiv w)
          ((hcw_adj iv izw).mp (by
            rw [hiv, hizw]; exact link_adj hvz_ne hvw_ne.symm hne_wz (tri_swap12 htri)))
        have h1v : iv.val % 3 ≠ r₁.val :=
          fun h ↦ h0 (by rw [Sym2.eq_swap, ← hiv]; exact (hr₁ iv).mpr h)
        have h2v : iv.val % 3 ≠ r₂.val :=
          fun h ↦ h0 ((hag w hvw).trans (by rw [Sym2.eq_swap, ← hiv]; exact (hr₂ iv).mpr h))
        have h1z : izw.val % 3 ≠ r₁.val := fun h ↦
          weakLabeling_triangle_ne_zero hL hdiv hl₁ hvw_ne hvz_ne hne_wz htri hlvz₁
            (by rw [← hizw]; exact (hr₁ izw).mpr h)
        have h2z : izw.val % 3 ≠ r₂.val := fun h ↦
          weakLabeling_triangle_ne_zero hL hdiv hl₂ hvw_ne hvz_ne hne_wz htri hlvz₂
            (by rw [← hizw]; exact (hr₂ izw).mpr h)
        exact Fin.ext (by have := r₁.isLt; have := r₂.isLt; omega)
    subst hreq; exact weakLabeling_eq_at_neighbors_of_same_res hl₁ hl₂ hcw_v hr₁ hr₂

/-- Forward lift of a weak edge labeling from `K` to `orientableDoubleCover K`. -/
theorem IsWeakEdgeLabeling.lift_orientableDoubleCover {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {lam : Sym2 ι → ZMod 3}
    (hlam : IsWeakEdgeLabeling K lam) :
    IsWeakEdgeLabeling (orientableDoubleCover K) (lam ∘ Sym2.map Prod.fst) := by
  classical
  refine ⟨fun x y hxy ↦
      hlam.1 x.1 y.1 ((orientableDoubleCover_oneSkeleton_adj_iff hK x.1 y.1 x.2 y.2).mp hxy).1,
    fun ⟨v, b⟩ m cCov hcCov_inj hcCov_v hcCov_adj ↦ ?_⟩
  let c : Fin m → ι := fun i ↦ (cCov i).1
  have hc_eq : (fun i ↦ (c i, transportSign K v (c i) b)) = cCov := funext fun i ↦ Prod.ext rfl <|
    ((orientableDoubleCover_oneSkeleton_adj_iff hK v (cCov i).1 b (cCov i).2).mp
      (enum_adj hcCov_v i)).2.symm
  obtain ⟨hc_inj, hc_v, hc_adj⟩ := (lifted_cyclic_enum_iff hK v b c).mpr
    ⟨by rw [hc_eq]; exact hcCov_inj, by rw [hc_eq]; exact hcCov_v,
      fun i j ↦ by rw [congrFun hc_eq i, congrFun hc_eq j]; exact hcCov_adj i j⟩
  exact hlam.2 v m c hc_inj hc_v hc_adj

/-- If `orientableDoubleCover K` admits a weak edge labeling, it admits a deck-invariant one:
if a weak labeling is not fixed by sheet exchange, then it and its deck image occupy two distinct
zero-residue classes at every vertex, so the unique complementary third weak labeling is fixed by
sheet exchange. -/
theorem exists_deckInvariant_isWeakEdgeLabeling_orientableDoubleCover
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (hnon : ¬ K.IsCombinatoriallyOrientable) (hdiv : IsDivisibleInDim K 3 2)
    (hex : ∃ lam, IsWeakEdgeLabeling (orientableDoubleCover K) lam) :
    ∃ lam : Sym2 (ι × Bool) → ZMod 3,
      IsWeakEdgeLabeling (orientableDoubleCover K) lam ∧
      ∀ e : Sym2 (ι × Bool), lam (Sym2.map (sheetSwapAut K) e) = lam e := by
  classical
  have hL := isClosedSurfaceTriangulation_orientableDoubleCover hK hnon
  have hdivL := (isDivisibleInDim_orientableDoubleCover_iff hK).mpr hdiv
  obtain ⟨lam₀, hlam₀⟩ := hex
  let l₁ : Sym2 (ι × Bool) → ZMod 3 := fun e ↦
    if e ∈ (orientableDoubleCover K).oneSkeleton.edgeSet then lam₀ e else 0
  have hl₁ : IsWeakEdgeLabeling (orientableDoubleCover K) l₁ := ⟨fun x y hxy ↦ by
      have he : s(x, y) ∈ (orientableDoubleCover K).oneSkeleton.edgeSet := hxy
      simpa [l₁, he] using hlam₀.1 x y hxy, fun v m c hi hv ha ↦ by
      obtain ⟨r, hr⟩ := hlam₀.2 v m c hi hv ha
      exact ⟨r, fun i ↦ by
        have he : s(v, c i) ∈ (orientableDoubleCover K).oneSkeleton.edgeSet := enum_adj hv i
        simpa [l₁, he] using hr i⟩⟩
  let l₂ : Sym2 (ι × Bool) → ZMod 3 := l₁ ∘ Sym2.map (sheetSwapAut K)
  have hl₂ : IsWeakEdgeLabeling (orientableDoubleCover K) l₂ := hl₁.comp_sheetSwapAut
  have hswap_edge : ∀ e : Sym2 (ι × Bool),
      Sym2.map (sheetSwapAut K) e ∈ (orientableDoubleCover K).oneSkeleton.edgeSet ↔
        e ∈ (orientableDoubleCover K).oneSkeleton.edgeSet := fun e ↦ by
    induction e using Sym2.ind with | _ x y => exact (sheetSwapAut K).oneSkeleton_adj_iff x y
  by_cases hfix : ∀ x y, (orientableDoubleCover K).oneSkeleton.Adj x y → l₂ s(x, y) = l₁ s(x, y)
  · refine ⟨l₁, hl₁, fun e ↦ ?_⟩; induction e using Sym2.ind with | _ x y =>
    by_cases hxy : (orientableDoubleCover K).oneSkeleton.Adj x y
    · exact hfix x y hxy
    · have he : s(x, y) ∉ (orientableDoubleCover K).oneSkeleton.edgeSet := hxy
      have hse := mt (hswap_edge s(x, y)).mp he; simp only [l₁, he, hse, ↓reduceIte]
  · let l₃ : Sym2 (ι × Bool) → ZMod 3 := fun e ↦
      if e ∈ (orientableDoubleCover K).oneSkeleton.edgeSet then
        (if l₁ e = 1 ∧ l₂ e = 1 then 0 else 1) else 0
    refine ⟨l₃, ⟨fun x y hxy ↦ by
        have he : s(x, y) ∈ (orientableDoubleCover K).oneSkeleton.edgeSet := hxy
        simp only [l₃, he, ↓reduceIte]; split_ifs <;> simp, fun v m c hi hv ha ↦ ?_⟩, fun e ↦ ?_⟩
    · obtain ⟨r₁, hr₁⟩ := hl₁.2 v m c hi hv ha; obtain ⟨r₂, hr₂⟩ := hl₂.2 v m c hi hv ha
      have hrne : r₁ ≠ r₂ := fun hreq ↦ hfix fun x y hxy ↦
        (weakLabeling_eq_of_eq_at_vertex hL hdivL hl₁ hl₂
          (weakLabeling_eq_at_neighbors_of_same_res hl₁ hl₂ hv hr₁ (hreq ▸ hr₂)) x y hxy).symm
      refine ⟨⟨3 - r₁.val - r₂.val, by have := r₁.isLt; have := r₂.isLt; omega⟩, fun i ↦ ?_⟩
      have hadj := enum_adj hv i
      have he : s(v, c i) ∈ (orientableDoubleCover K).oneSkeleton.edgeSet := hadj
      simp only [l₃, he, ↓reduceIte, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
      have hval1 : ∀ {l} (hl : IsWeakEdgeLabeling (orientableDoubleCover K) l) {r : Fin 3},
          (l s(v, c i) = 0 ↔ i.val % 3 = r.val) → (l s(v, c i) = 1 ↔ i.val % 3 ≠ r.val) :=
        fun {l} hl {r} hr ↦ by
          rcases hl.1 v (c i) hadj with h0 | h1
          · simp [h0, hr.mp h0]
          · simp [h1, mt hr.mpr (show l s(v, c i) ≠ 0 by rw [h1]; decide)]
      rw [hval1 hl₁ (hr₁ i), hval1 hl₂ (hr₂ i)]
      have hne : r₁.val ≠ r₂.val := fun h ↦ hrne (Fin.ext h)
      have := r₁.isLt; have := r₂.isLt; omega
    · have hl₂_sw : l₂ (Sym2.map (sheetSwapAut K) e) = l₁ e := by
        simp [l₂, Function.comp_def, Sym2.map_map, sheetSwapAut_apply, sheetSwap_sheetSwap]
      by_cases he : e ∈ (orientableDoubleCover K).oneSkeleton.edgeSet
      · have hse := (hswap_edge e).mpr he; simp only [l₃, he, hse, ↓reduceIte, hl₂_sw]
        change (if l₂ e = 1 ∧ l₁ e = 1 then (0 : ZMod 3) else 1) =
          if l₁ e = 1 ∧ l₂ e = 1 then 0 else 1
        simp only [and_comm]
      · have hse := mt (hswap_edge e).mp he; simp only [l₃, he, hse, ↓reduceIte]

/-- A non-orientable $3$-divisible closed surface triangulation `K` admits a weak edge labeling iff
its orientable double cover `orientableDoubleCover K` does. -/
theorem exists_isWeakEdgeLabeling_iff_orientableDoubleCover {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hnon : ¬ K.IsCombinatoriallyOrientable)
    (hdiv : IsDivisibleInDim K 3 2) :
    (∃ lam, IsWeakEdgeLabeling K lam) ↔
      (∃ lam, IsWeakEdgeLabeling (orientableDoubleCover K) lam) := by
  classical
  refine ⟨fun ⟨lam, hlam⟩ ↦ ⟨lam ∘ Sym2.map Prod.fst, hlam.lift_orientableDoubleCover hK⟩,
    fun hex ↦ ?_⟩
  obtain ⟨lamCov, hlamCov, hinv⟩ :=
    exists_deckInvariant_isWeakEdgeLabeling_orientableDoubleCover hK hnon hdiv hex
  let lam : Sym2 ι → ZMod 3 := Sym2.lift
    ⟨fun u v ↦ if K.oneSkeleton.Adj u v then
        lamCov s((u, false), (v, transportSign K u v false)) else 0, fun u v ↦ by
      by_cases huv : K.oneSkeleton.Adj u v
      · simp only [huv, huv.symm, ↓reduceIte]
        have hsym := transportSign_symm hK huv false
        have hnot := transportSign_not hK huv.symm false
        cases hb : transportSign K u v false
        · rw [hb] at hsym; rw [hsym, Sym2.eq_swap]
        · rw [hb] at hsym
          have hvu : transportSign K v u false = true := by
            cases hc : transportSign K v u false <;> simp_all
          rw [hvu, show s((v, false), (u, true)) =
            Sym2.map (sheetSwapAut K) s((u, false), (v, true)) by
              simp [sheetSwapAut_apply, sheetSwap, Sym2.eq_swap], hinv]
      · have hvu : ¬ K.oneSkeleton.Adj v u := fun h ↦ huv h.symm; simp only [huv, hvu, ↓reduceIte]⟩
  refine ⟨lam, fun u v huv ↦ ?_, fun v m c hc_inj hc_v hc_adj ↦ ?_⟩
  · simp only [lam, Sym2.lift_mk, huv, ↓reduceIte]
    exact hlamCov.1 (u, false) (v, transportSign K u v false)
      ((orientableDoubleCover_oneSkeleton_adj_iff hK u v false _).mpr ⟨huv, rfl⟩)
  · obtain ⟨h1, h2, h3⟩ := (lifted_cyclic_enum_iff hK v false c).mp ⟨hc_inj, hc_v, hc_adj⟩
    obtain ⟨r, hr⟩ := hlamCov.2 (v, false) m _ h1 h2 h3
    exact ⟨r, fun i ↦ by simp only [lam, Sym2.lift_mk, enum_adj hc_v i, ↓reduceIte]; exact hr i⟩

/-- The orientable double cover of any combinatorial projective plane triangulation is a
combinatorial sphere triangulation ($\chi(\tilde K) = 2\chi(K) = 2$, connected, orientable). -/
theorem isSphereTriangulation_orientableDoubleCover_of_isProjectivePlaneTriangulation
    {K : AbstractSimplicialComplex ι} (hP : K.IsProjectivePlaneTriangulation) :
    (orientableDoubleCover K).IsSphereTriangulation := by
  obtain ⟨hK, hnon, hχ⟩ := isProjectivePlaneTriangulation_iff.mp hP
  refine isSphereTriangulation_iff.mpr
    ⟨isClosedSurfaceTriangulation_orientableDoubleCover hK hnon,
     isCombinatoriallyOrientable_orientableDoubleCover hK, ?_⟩
  rw [eulerChar_orientableDoubleCover hK, hχ]; rfl

/-- The orientable double cover of a $3$-divisible projective plane triangulation is a
$3$-divisible sphere triangulation. -/
theorem isSphereTriangulation_and_divisible_orientableDoubleCover
    {K : AbstractSimplicialComplex ι} (hP : K.IsProjectivePlaneTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) :
    (orientableDoubleCover K).IsSphereTriangulation ∧
      IsDivisibleInDim (orientableDoubleCover K) 3 2 :=
  ⟨isSphereTriangulation_orientableDoubleCover_of_isProjectivePlaneTriangulation hP,
    (isDivisibleInDim_orientableDoubleCover_iff (isProjectivePlaneTriangulation_iff.mp hP).1).mpr
      hdiv⟩

end LabelingsAndSection5

end Papers.arxiv_2609_02701
