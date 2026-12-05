module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakamigawa, "Star Decompositions of
   a Cyclic Polygon", arXiv:2601.14585, https://arxiv.org/abs/2601.14585. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14585.UniformPolygon
public import Papers.arxiv_2601_14585.Examples

/-!
# Existence of Crossing-Free Maximal Star Decompositions of `P_n^k`

Construction of uniform edge-length cyclic polygons `P_n^k` on arbitrary finite subsets of
`Circle`, inductive existence of a `(k + 1)`-crossing-free maximal star decomposition of every
`P_n^k`, and concrete regular realizations `regUniformPoly n k`.

## Main declarations

- `CyclicPolygon.uniformPolyOfFinset`, `CyclicPolygon.uniformPolyOfFinset_isUniformLength`:
  construction of `P_n^k` on any finite subset of `Circle` of size at least `2 * k + 1`.
- `CyclicPolygon.IsUniformLength.exists_maximalStarDecomp_noCrossing`:
  every uniform edge-length cyclic polygon `P_n^k` admits a maximal star decomposition without any
  `(k + 1)`-crossing.
- `CyclicPolygon.regUniformPoly`, `CyclicPolygon.regUniformPoly_card_vertices`,
  `CyclicPolygon.regUniformPoly_isUniformLength`:
  concrete regular realization of `P_n^k` for every `1 ≤ k` and `2 * k + 1 ≤ n`.

## Proof status

All theorems in this file are completely proved using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_14585

namespace CyclicPolygon

section UniformPolygonConstruction

private lemma add_mod_add_eq (a b c m : ℕ) : ((a + b) % m + c) % m = (a + b + c) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma two_mul_choose_two (s : ℕ) : 2 * s.choose 2 = s * (s - 1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    cases s with
    | zero => rfl
    | succ s =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
      simp only [Nat.add_sub_cancel]; ring

/-- Construct a cyclic polygon on any finite set `V` ordered strictly counterclockwise via
`f : Fin m → Circle`, connecting each `f i` to `f ((i + k) % m)` (`1 ≤ k`, `2 * k + 1 ≤ m`). -/
private noncomputable def uniformPolyOfSeq {m : ℕ} {u₀ : Circle} (f : Fin m → Circle)
    (hf : StrictMono (fun i ↦ Circle.angleDiff u₀ (f i))) (k : ℕ) (hk : 1 ≤ k)
    (hm : 2 * k + 1 ≤ m) : CyclicPolygon := by
  classical
  let nextIdx : Fin m → Fin m := fun i ↦ ⟨(i.val + k) % m, Nat.mod_lt _ (by omega)⟩
  let prevIdx : Fin m → Fin m := fun i ↦ ⟨(i.val + m - k) % m, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective f := fun _ _ h ↦ hf.injective (congrArg _ h)
  have hnp : ∀ i, nextIdx (prevIdx i) = i := fun i ↦ Fin.ext (sub_mod_add_mod_eq i.isLt (by omega))
  have hpn : ∀ i, prevIdx (nextIdx i) = i := fun i ↦ Fin.ext (by
    change ((i.val + k) % m + m - k) % m = i.val
    have ha := add_mod_lt_eq i.isLt (show k < m by omega)
    change (i.val + k) % m = if i.val + k < m then i.val + k else i.val + k - m at ha
    rw [ha]; split_ifs
    · rw [show i.val + k + m - k = m + i.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    · rw [show i.val + k - m + m - k = i.val by omega, Nat.mod_eq_of_lt i.isLt])
  refine
    { vertices := Finset.univ.image f
      edges := Finset.univ.image fun i : Fin m ↦ (f i, f (nextIdx i))
      nonempty := ⟨f ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      edges_subset := by
        rintro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      indeg_eq_one := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
        refine ⟨f (prevIdx j), Finset.mem_image.mpr ⟨prevIdx j, Finset.mem_univ _, by rw [hnp]⟩,
          fun u hu ↦ ?_⟩
        rcases Finset.mem_image.mp hu with ⟨i', _, hi'⟩
        have hji : prevIdx j = i' := by rw [← hinj (Prod.mk.inj hi').2, hpn]
        rw [← (Prod.mk.inj hi').1, hji]
      outdeg_eq_one := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        refine ⟨f (nextIdx i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, fun w hw ↦ ?_⟩
        rcases Finset.mem_image.mp hw with ⟨i', _, hi'⟩
        rw [← (Prod.mk.inj hi').2, hinj (Prod.mk.inj hi').1]
      anticlockwise := by
        intro u v w huv hvw
        rcases Finset.mem_image.mp huv with ⟨i, _, hi⟩
        rcases Finset.mem_image.mp hvw with ⟨j, _, hj⟩
        have hj_eq : j = nextIdx i := hinj ((Prod.mk.inj hj).1.trans (Prod.mk.inj hi).2.symm)
        rw [← (Prod.mk.inj hi).1, ← (Prod.mk.inj hi).2, ← (Prod.mk.inj hj).2, hj_eq,
          isStrictCyclicTriple_of_strictMono hf]
        have h1 : (nextIdx i).val = if i.val + k < m then i.val + k else i.val + k - m :=
          add_mod_lt_eq i.isLt (by omega)
        have h2v : (nextIdx (nextIdx i)).val = (i.val + 2 * k) % m := by
          change ((i.val + k) % m + k) % m = (i.val + 2 * k) % m
          rw [add_mod_add_eq, add_assoc, two_mul]
        have h2 : (nextIdx (nextIdx i)).val =
            if i.val + 2 * k < m then i.val + 2 * k else i.val + 2 * k - m := by
          rw [h2v]; exact add_mod_lt_eq i.isLt (by omega)
        by_cases ha : i.val + k < m
        · have ha1 : (nextIdx i).val = i.val + k := by rw [h1, ite_eq_left_iff.mpr (by omega)]
          by_cases hb : i.val + 2 * k < m
          · have hb1 : (nextIdx (nextIdx i)).val = i.val + 2 * k := by
              rw [h2, ite_eq_left_iff.mpr (by omega)]
            exact Or.inl ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
          · have hb1 : (nextIdx (nextIdx i)).val = i.val + 2 * k - m := by
              rw [h2, ite_eq_right_iff.mpr (by omega)]
            exact Or.inr (Or.inr ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩)
        · have ha1 : (nextIdx i).val = i.val + k - m := by
            rw [h1, ite_eq_right_iff.mpr (by omega)]
          have hb1 : (nextIdx (nextIdx i)).val = i.val + 2 * k - m := by
            rw [h2, ite_eq_right_iff.mpr (by omega)]
          exact Or.inr (Or.inl ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩) }

private lemma uniformPolyOfSeq_isUniformLength {m : ℕ} {u₀ : Circle} (f : Fin m → Circle)
    (hf : StrictMono (fun i ↦ Circle.angleDiff u₀ (f i))) (k : ℕ) (hk : 1 ≤ k)
    (hm : 2 * k + 1 ≤ m) :
    (uniformPolyOfSeq f hf k hk hm).IsUniformLength k := by
  classical
  refine isUniformLength_iff.mpr ⟨hk, fun e he ↦ ?_⟩
  change e ∈ Finset.univ.image (fun i : Fin m ↦
    (f i, f ⟨(i.val + k) % m, Nat.mod_lt _ (by omega)⟩)) at he
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  let j : Fin m := ⟨(i.val + k) % m, Nat.mod_lt _ (by omega)⟩
  have hjv : j.val = if i.val + k < m then i.val + k else i.val + k - m :=
    add_mod_lt_eq i.isLt (by omega)
  have hij : i ≠ j := fun h ↦ by
    have := congrArg Fin.val h; rw [hjv] at this; split_ifs at this <;> omega
  change edgeLength (Finset.univ.image f) (f i) (f j) = k
  rw [edgeLength_of_strictMono hf hij, hjv]
  split_ifs
  · rw [show i.val + k + m - i.val = m + k by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val + k - m + m - i.val = k by omega, Nat.mod_eq_of_lt (by omega)]

private lemma uniformPolyOfSeq_next_prev {m : ℕ} {u₀ : Circle} (f : Fin m → Circle)
    (hf : StrictMono (fun i ↦ Circle.angleDiff u₀ (f i))) (k : ℕ) (hk : 1 ≤ k)
    (hm : 2 * k + 1 ≤ m) (i : Fin m) :
    (uniformPolyOfSeq f hf k hk hm).next (f i) =
      f ⟨(i.val + k) % m, Nat.mod_lt _ (by omega)⟩ ∧
    (uniformPolyOfSeq f hf k hk hm).prev (f i) =
      f ⟨(i.val + m - k) % m, Nat.mod_lt _ (by omega)⟩ := by
  classical
  set Q := uniformPolyOfSeq f hf k hk hm
  let i₁ : Fin m := ⟨(i.val + k) % m, Nat.mod_lt _ (by omega)⟩
  let j : Fin m := ⟨(i.val + m - k) % m, Nat.mod_lt _ (by omega)⟩
  have he1 : (f i, f i₁) ∈ Q.edges := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hj : (⟨(j.val + k) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i :=
    Fin.ext (sub_mod_add_mod_eq i.isLt (by omega))
  have he2 : (f j, f i) ∈ Q.edges := by
    have he := Finset.mem_image_of_mem (fun a : Fin m ↦
      (f a, f ⟨(a.val + k) % m, Nat.mod_lt _ (by omega)⟩)) (Finset.mem_univ j)
    change (f j, f ⟨(j.val + k) % m, Nat.mod_lt _ (by omega)⟩) ∈ Q.edges at he
    rwa [hj] at he
  exact ⟨(Q.eq_next_of_edge_mem he1).symm, (Q.eq_prev_of_edge_mem he2).symm⟩

private lemma uniformPolyOfSeq_mem_edges_iff {m : ℕ} {u₀ : Circle} (f : Fin m → Circle)
    (hf : StrictMono (fun i ↦ Circle.angleDiff u₀ (f i))) (k : ℕ) (hk : 1 ≤ k)
    (hm : 2 * k + 1 ≤ m) (i₁ i₂ : Fin m) :
    (f i₁, f i₂) ∈ (uniformPolyOfSeq f hf k hk hm).edges ↔ i₂.val = (i₁.val + k) % m := by
  classical
  have hinj : Function.Injective f := fun _ _ h ↦ hf.injective (congrArg _ h)
  rw [(uniformPolyOfSeq f hf k hk hm).edge_mem_iff_eq_next,
    (uniformPolyOfSeq_next_prev f hf k hk hm i₁).1]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
  · exact congrArg Fin.val (hinj h)
  · exact congrArg f (Fin.ext h)

private lemma uniformPolyOfSeq_card {m : ℕ} {u₀ : Circle} (f : Fin m → Circle)
    (hf : StrictMono (fun i ↦ Circle.angleDiff u₀ (f i))) (k : ℕ) (hk : 1 ≤ k)
    (hm : 2 * k + 1 ≤ m) :
    (uniformPolyOfSeq f hf k hk hm).vertices.card = m := by
  classical
  have hinj : Function.Injective f := fun _ _ h ↦ hf.injective (congrArg _ h)
  change (Finset.univ.image f).card = m
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Construct the unique uniform edge-length cyclic polygon `P_n^k` on any finite set `V` of at
least `2 * k + 1` points on `Circle` (`1 ≤ k`). -/
noncomputable def uniformPolyOfFinset (V : Finset Circle) (k : ℕ)
    (hk : 1 ≤ k) (hV : 2 * k + 1 ≤ V.card) : CyclicPolygon := by
  classical
  have hne : V.Nonempty := Finset.card_pos.mp (by omega)
  exact uniformPolyOfSeq (cyclicEnum V hne.choose)
    (cyclicEnum_strictMono_angleDiff V hne.choose) k hk hV

/-- The vertex set of `uniformPolyOfFinset V k hk hV` is `V`. -/
@[simp]
lemma uniformPolyOfFinset_vertices (V : Finset Circle) (k : ℕ)
    (hk : 1 ≤ k) (hV : 2 * k + 1 ≤ V.card) :
    (uniformPolyOfFinset V k hk hV).vertices = V := by
  classical
  have hne : V.Nonempty := Finset.card_pos.mp (by omega)
  change Finset.univ.image (cyclicEnum V hne.choose) = V
  exact image_cyclicEnum_univ V hne.choose

/-- `uniformPolyOfFinset V k hk hV` has uniform edge length `k`. -/
theorem uniformPolyOfFinset_isUniformLength (V : Finset Circle) (k : ℕ)
    (hk : 1 ≤ k) (hV : 2 * k + 1 ≤ V.card) :
    (uniformPolyOfFinset V k hk hV).IsUniformLength k := by
  classical
  have hne : V.Nonempty := Finset.card_pos.mp (by omega)
  exact uniformPolyOfSeq_isUniformLength (cyclicEnum V hne.choose)
    (cyclicEnum_strictMono_angleDiff V hne.choose) k hk hV

/-- Edge membership in any uniform edge-length polygon `P_n^k` is completely determined by
`u ≠ v` and `edgeLength P.vertices u v = k`. -/
lemma IsUniformLength.mem_edges_iff {P : CyclicPolygon} {k : ℕ} (hP : P.IsUniformLength k)
    {u v : Circle} :
    (u, v) ∈ P.edges ↔
      u ∈ P.vertices ∧ v ∈ P.vertices ∧ u ≠ v ∧ edgeLength P.vertices u v = k := by
  have hn := hP.two_mul_add_one_le_card
  refine ⟨fun h ↦ ⟨(P.edges_subset _ h).1, (P.edges_subset _ h).2, P.ne_of_edge_mem h,
    (isUniformLength_iff.mp hP).2 _ h⟩, ?_⟩
  rintro ⟨hu, hv, huv, hlen⟩
  obtain ⟨v₀, _⟩ := P.nonempty
  obtain ⟨i, rfl⟩ := exists_cyclicEnum_eq v₀ hu; obtain ⟨j, rfl⟩ := exists_cyclicEnum_eq v₀ hv
  rw [P.edge_mem_iff_eq_next]
  refine ⟨hu, ?_⟩
  rw [hP.next_cyclicEnum v₀ i]; congr 1
  exact Fin.ext (eq_add_mod_of_edgeLength_cyclicEnum (fun h ↦ huv (h ▸ rfl)) (by omega) hlen)

end UniformPolygonConstruction

section ExistenceNoCrossing

private lemma card_lt_openArc_of_pairwise_crossing {V : Finset Circle} {v₀ a b : Circle}
    (hv₀ : v₀ ∈ openArc V a b) {C : Finset (Sym2 Circle)}
    (hsub : ∀ d ∈ C, ∀ x ∈ d, x ∈ V) (havoid : ∀ d ∈ C, v₀ ∉ d)
    (hpw_ab : ∀ e ∈ C, ChordsCross s(a, b) e)
    (hpw_C : Set.Pairwise (C : Set (Sym2 Circle)) ChordsCross) :
    C.card < (openArc V a b).card := by
  classical
  have hex : ∀ e : Sym2 Circle, e ∈ C → ∃ x ∈ openArc V a b, x ∈ e := fun e he ↦ by
    induction e using Sym2.ind with | _ c d =>
    rcases Circle.separates_iff.mp (chordsCross_mk_iff.mp (hpw_ab _ he)) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨c, mem_openArc_iff.mpr ⟨hsub _ he c (by simp), h1⟩, by simp⟩
    · exact ⟨d, mem_openArc_iff.mpr ⟨hsub _ he d (by simp), h1⟩, by simp⟩
  let g : {e : Sym2 Circle // e ∈ C} → {x // x ∈ (openArc V a b).erase v₀} := fun e ↦
    ⟨(hex e.1 e.2).choose, Finset.mem_erase.mpr
      ⟨fun hv ↦ havoid e.1 e.2 (hv ▸ (hex e.1 e.2).choose_spec.2),
        (hex e.1 e.2).choose_spec.1⟩⟩
  have hinj : Function.Injective g := fun e₁ e₂ heq ↦ by
    by_contra hne
    have hdisj := (hpw_C e₁.2 e₂.2 (fun h ↦ hne (Subtype.ext h))).disjoint_endpoints
      (hex e₁.1 e₁.2).choose_spec.2
    have hmem : (hex e₁.1 e₁.2).choose ∈ e₂.1 := by
      have hval : (g e₁).1 = (g e₂).1 := congrArg Subtype.val heq
      change (hex e₁.1 e₁.2).choose = (hex e₂.1 e₂.2).choose at hval
      rw [hval]; exact (hex e₂.1 e₂.2).choose_spec.2
    exact hdisj hmem
  have hle := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem hv₀] at hle
  have hpos : 0 < (openArc V a b).card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  omega

private lemma borderIdx_strictMono {n k : ℕ} (hn : 2 * k + 1 < n) :
    StrictMono fun t : Fin (2 * k + 1) ↦
      (if t.val ≤ k then ⟨t.val, by omega⟩ else ⟨n + t.val - (2 * k + 1), by omega⟩ : Fin n) :=
  fun _ _ hab ↦ by
    dsimp only; split_ifs
    · exact Fin.mk_lt_mk.mpr hab
    · exact Fin.mk_lt_mk.mpr (by omega)
    · omega
    · exact Fin.mk_lt_mk.mpr (by omega)

private lemma star_angle_subset_poly {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {T : CyclicPolygon} (hT : T ∈ P.starDecompStars D)
    {w : Circle} (hwT : w ∈ T.vertices) (t : Circle)
    (ht : t = T.prev w ∨ Circle.IsStrictCyclicTriple (T.next w) t (T.prev w)) :
    t = P.prev w ∨ Circle.IsStrictCyclicTriple (P.next w) t (P.prev w) := by
  have hinT : (T.prev w, w) ∈ P.allEdges D := by
    rw [← hD.biUnion_edges, mem_familyEdges_iff]; exact ⟨T, hT, T.prev_edge_mem hwT⟩
  have hwP := (mem_vertices_of_mem_allEdges hD.1 hinT).2
  have hfn_eq : P.fNext D (T.prev w, w) = (w, T.next w) := by
    obtain ⟨e₀, _, hC, rfl⟩ := mem_starDecompStars_iff.mp hT
    set Tc := cycleOfEdges (P.orbit D e₀) hC
    have hfn := fNext_mem_orbit hD.1 (Tc.prev_edge_mem hwT)
    have hfn_all := fNext_spec hD.1 (mem_orbit_iff.mp (Tc.prev_edge_mem hwT)).1
    have hpair : P.fNext D (Tc.prev w, w) = (w, (P.fNext D (Tc.prev w, w)).2) :=
      Prod.ext hfn_all.1 rfl
    rw [hpair]; exact congrArg (w, ·) ((Tc.outdeg_eq_one w hwT).unique (hpair ▸ hfn)
      (Tc.next_edge_mem hwT))
  have hspec := (fNext_eq_iff hD.1 hinT).mp hfn_eq
  have hP_lt := (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
    (P.prev_vertex_next_isStrictCyclicTriple hwP).rotate).2
  have hdiag : ∀ {x : Circle}, s(w, x) ∈ D →
      Circle.angleDiff w (P.next w) < Circle.angleDiff w x ∧
      Circle.angleDiff w x < Circle.angleDiff w (P.prev w) := fun h ↦
    (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hP_lt).mp
      (isLinkable_iff.mp (isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD.1 h)))).2.2.1
  have hin_le : Circle.angleDiff w (T.prev w) ≤ Circle.angleDiff w (P.prev w) := by
    rcases mem_allEdges_iff.mp hinT with hPe | hDe
    · rw [eq_prev_of_edge_mem hPe]
    · have hsd : s(w, T.prev w) ∈ D := by
        rw [Sym2.eq_swap]; exact (mem_directedDiags_of_subset hD.1).mp hDe
      exact (hdiag hsd).2.le
  have hout_le : Circle.angleDiff w (P.next w) ≤ Circle.angleDiff w (T.next w) := by
    rcases mem_allEdges_iff.mp hspec.1 with hPe | hDe
    · rw [eq_next_of_edge_mem hPe]
    · exact (hdiag ((mem_directedDiags_of_subset hD.1).mp hDe)).1.le
  have hT_lt := (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hspec.2.1.rotate).2
  have ht_ang : Circle.angleDiff w (P.next w) < Circle.angleDiff w t ∧
      Circle.angleDiff w t ≤ Circle.angleDiff w (P.prev w) := by
    rcases ht with rfl | htr
    · exact ⟨hout_le.trans_lt hT_lt, hin_le⟩
    · have hm := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hT_lt).mp htr
      exact ⟨hout_le.trans_lt hm.1, hm.2.le.trans hin_le⟩
  rcases eq_or_ne t (P.prev w) with rfl | ht_ne
  · exact Or.inl rfl
  · exact Or.inr ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hP_lt).mpr
      ⟨ht_ang.1, lt_of_le_of_ne ht_ang.2 (Circle.angleDiff_ne_of_ne ht_ne)⟩)

private lemma exists_maximalStarDecomp_noCrossing_step {Q : CyclicPolygon} {k : ℕ}
    (hQ : Q.IsUniformLength k) (hnQ : 2 * k + 1 < Q.vertices.card)
    (ih : ∀ m < Q.vertices.card, ∀ R : CyclicPolygon, R.vertices.card = m →
      R.IsUniformLength k → ∃ D, R.IsMaximalStarDecomp D ∧ ¬ HasKCrossing D (k + 1)) :
    ∃ D : Finset (Sym2 Circle), Q.IsMaximalStarDecomp D ∧ ¬ HasKCrossing D (k + 1) := by
  classical
  have hk := (isUniformLength_iff.mp hQ).1
  set n := Q.vertices.card; obtain ⟨v₀, hv₀⟩ := Q.nonempty
  set c := cyclicEnum Q.vertices v₀; have hc0 : c ⟨0, Q.nonempty.card_pos⟩ = v₀ :=
    cyclicEnum_zero hv₀
  let bIdx : Fin (2 * k + 1) → Fin n := fun t ↦
    if t.val ≤ k then ⟨t.val, by omega⟩ else ⟨n + t.val - (2 * k + 1), by omega⟩
  let fS : Fin (2 * k + 1) → Circle := fun t ↦ c (bIdx t)
  have hfS : StrictMono (fun t ↦ Circle.angleDiff v₀ (fS t)) :=
    (cyclicEnum_strictMono_angleDiff Q.vertices v₀).comp (borderIdx_strictMono hnQ)
  set S := uniformPolyOfSeq fS hfS k hk (le_refl _)
  have hSs : S.IsKStar k := isKStar_iff.mpr ⟨hk, uniformPolyOfSeq_card fS hfS k hk (le_refl _),
    (isUniformLength_iff.mp (uniformPolyOfSeq_isUniformLength fS hfS k hk (le_refl _))).2⟩
  let fP' : Fin (n - 1) → Circle := fun i ↦ c ⟨i.val + 1, by omega⟩
  have hfP' : StrictMono (fun i ↦ Circle.angleDiff v₀ (fP' i)) :=
    (cyclicEnum_strictMono_angleDiff Q.vertices v₀).comp fun a b h ↦ by
      change a.val + 1 < b.val + 1; exact Nat.add_lt_add_right (Fin.lt_def.mp h) 1
  set P' := uniformPolyOfSeq fP' hfP' k hk (by omega)
  have hP'_card : P'.vertices.card = n - 1 := uniformPolyOfSeq_card fP' hfP' k hk (by omega)
  have hPu : P'.IsUniformLength k := uniformPolyOfSeq_isUniformLength fP' hfP' k hk (by omega)
  have hP'_V : P'.vertices = Q.vertices.erase v₀ := by
    change Finset.univ.image fP' = Q.vertices.erase v₀
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, fP']
    constructor
    · rintro ⟨i, rfl⟩; refine ⟨fun h ↦ ?_, cyclicEnum_mem _ _ _⟩
      have heq := congrArg Fin.val (cyclicEnum_injective Q.vertices v₀ (h.trans hc0.symm))
      simp at heq
    · rintro ⟨hxne, hxV⟩; obtain ⟨j, rfl⟩ := exists_cyclicEnum_eq v₀ hxV
      have hj0 : j.val ≠ 0 := fun h0 ↦ hxne (by
        have hjz : j = ⟨0, Q.nonempty.card_pos⟩ := Fin.ext h0
        rw [hjz]; exact hc0)
      exact ⟨⟨j.val - 1, by omega⟩, congrArg c (Fin.ext (by simp; omega))⟩
  obtain ⟨D_sub, hD_sub_max, hD_sub_nc⟩ := ih (n - 1) (by omega) P' hP'_card hPu
  set D_S := starBoundaryDiags Q S; set D₀ := D_sub ∪ D_S
  have hc_ne0 : ∀ i : Fin n, i.val ≠ 0 → c i ≠ v₀ := fun i hi0 h ↦
    hi0 (congrArg Fin.val (cyclicEnum_injective _ _ (h.trans hc0.symm)))
  have hS_edge_cases : ∀ u v, (u, v) ∈ S.edges → (u, v) ∈ Q.edges ∨
      ((u, v) ∉ Q.edges ∧ (v, u) ∈ P'.edges ∧ s(u, v) ∈ Q.linkablePairs ∧
       (openArc Q.vertices v u).card = k ∧ v₀ ∈ openArc Q.vertices v u ∧ u ≠ v₀ ∧ v ≠ v₀) := by
    intro u v huv; change (u, v) ∈ Finset.univ.image _ at huv
    rcases Finset.mem_image.mp huv with ⟨t, _, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    let tn : Fin (2 * k + 1) := ⟨(t.val + k) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    change (fS t, fS tn) ∈ Q.edges ∨ _
    by_cases ht0 : t.val = 0
    · left; have h1 : bIdx t = ⟨0, by omega⟩ := by simp [bIdx, ht0]
      have h2 : bIdx tn = ⟨k, by omega⟩ := by
        have hm : tn.val = k := by simp [tn, ht0, Nat.mod_eq_of_lt (by omega : k < 2 * k + 1)]
        simp [bIdx, hm]
      rw [show fS t = c (bIdx t) from rfl, show fS tn = c (bIdx tn) from rfl, h1, h2,
        Q.edge_mem_iff_eq_next, hQ.next_cyclicEnum v₀ ⟨0, by omega⟩]
      exact ⟨cyclicEnum_mem _ _ _, congrArg c (Fin.ext (by
        change k = (0 + k) % n; rw [zero_add, Nat.mod_eq_of_lt (by omega)]))⟩
    · by_cases htk : t.val ≤ k
      · right
        have htn : tn.val = t.val + k := Nat.mod_eq_of_lt (by omega)
        have h1 : bIdx t = ⟨t.val, by omega⟩ := by simp [bIdx, htk]
        have h2 : bIdx tn = ⟨n + t.val - (k + 1), by omega⟩ := by
          simp only [bIdx, show ¬ tn.val ≤
            k by omega, ↓reduceIte]; exact Fin.ext (by simp [htn]; omega)
        set i₁ : Fin n := ⟨t.val, by omega⟩; set i₂ : Fin n := ⟨n + t.val - (k + 1), by omega⟩
        have hi12 : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; simp [i₁, i₂] at this; omega
        have hQ_len12 : edgeLength Q.vertices (c i₁) (c i₂) = n - (k + 1) := by
          rw [edgeLength_cyclicEnum hi12, show i₂.val + n - i₁.val = n + (n - (k + 1)) by
            simp [i₁, i₂]; omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hQ_len21 : edgeLength Q.vertices (c i₂) (c i₁) = k + 1 := by
          rw [edgeLength_cyclicEnum hi12.symm, show i₁.val + n - i₂.val = k + 1 by
            simp [i₁, i₂]; omega, Nat.mod_eq_of_lt (by omega)]
        have hP'_e : (c i₂, c i₁) ∈ P'.edges := by
          have hi2' : c i₂ = fP' ⟨n + t.val - (k + 2), by omega⟩ :=
            congrArg c (Fin.ext (by simp [i₂]; omega))
          have hi1' : c i₁ = fP' ⟨t.val - 1, by omega⟩ :=
            congrArg c (Fin.ext (by simp [i₁]; omega))
          rw [hi2', hi1', uniformPolyOfSeq_mem_edges_iff]
          have hml := Nat.add_mod_left (n - 1) (t.val - 1)
          rw [show n - 1 + (t.val - 1) = n + t.val - (k + 2) + k by omega] at hml
          change t.val - 1 = (n + t.val - (k + 2) + k) % (n - 1)
          rw [hml, Nat.mod_eq_of_lt (by omega)]
        have hv₀_arc : v₀ ∈ openArc Q.vertices (c i₂) (c i₁) := by
          rw [mem_openArc_iff]; refine ⟨hv₀, ?_⟩
          rw [← hc0, isStrictCyclicTriple_cyclicEnum_iff]
          exact Or.inr (Or.inl ⟨Fin.lt_def.mpr (by dsimp only [i₁]; omega),
            Fin.lt_def.mpr (by dsimp only [i₁, i₂]; omega)⟩)
        have harc : (openArc Q.vertices (c i₂) (c i₁)).card = k := by
          have := hQ_len21; rw [edgeLength_eq_openArc_add_one] at this; omega
        rw [show fS t = c (bIdx t) from rfl, show fS tn = c (bIdx tn) from rfl, h1, h2]
        refine ⟨fun h ↦ by have := (hQ.mem_edges_iff.mp h).2.2.2; rw [hQ_len12] at this; omega,
          hP'_e, ?_, harc, hv₀_arc, hc_ne0 i₁ (by dsimp only [i₁]; omega),
            hc_ne0 i₂ (by dsimp only [i₂]; omega)⟩
        rw [mem_linkablePairs_iff, isDiag_mk_iff,
          hQ.isLinkable_iff (cyclicEnum_mem _ _ _) (cyclicEnum_mem _ _ _), hQ_len12, hQ_len21]
        omega
      · left
        have htn : tn.val = t.val - (k + 1) := by
          have hml := Nat.add_mod_left (2 * k + 1) (t.val - (k + 1))
          rw [show 2 * k + 1 + (t.val - (k + 1)) = t.val + k by omega] at hml
          change (t.val + k) % (2 * k + 1) = t.val - (k + 1); rw [hml, Nat.mod_eq_of_lt (by omega)]
        have h1 : bIdx t = ⟨n + t.val - (2 * k + 1), by omega⟩ := by simp [bIdx, htk]
        have h2 : bIdx tn = ⟨t.val - (k + 1), by omega⟩ := by
          simp only [bIdx, show tn.val ≤ k by omega, ↓reduceIte]; exact Fin.ext htn
        rw [show fS t = c (bIdx t) from rfl, show fS tn = c (bIdx tn) from rfl, h1, h2,
          Q.edge_mem_iff_eq_next, hQ.next_cyclicEnum v₀ ⟨n + t.val - (2 * k + 1), by omega⟩]
        refine ⟨cyclicEnum_mem _ _ _, congrArg c (Fin.ext ?_)⟩
        have hml := Nat.add_mod_left n (t.val - (k + 1))
        rw [show n + (t.val - (k + 1)) = n + t.val - (2 * k + 1) + k by omega] at hml
        change _ = (n + t.val - (2 * k + 1) + k) % n; rw [hml, Nat.mod_eq_of_lt (by omega)]
  have hP'_edge_cases : ∀ u v, (u, v) ∈ P'.edges → (u, v) ∈ Q.edges ∨ (v, u) ∈ S.edges := by
    intro u v huv; change (u, v) ∈ Finset.univ.image _ at huv
    rcases Finset.mem_image.mp huv with ⟨i, _, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    let j : Fin (n - 1) := ⟨(i.val + k) % (n - 1), Nat.mod_lt _ (by omega)⟩
    change (fP' i, fP' j) ∈ Q.edges ∨ (fP' j, fP' i) ∈ S.edges
    by_cases hij : i.val + k < n - 1
    · left; have hjv : j.val = i.val + k := Nat.mod_eq_of_lt hij
      rw [Q.edge_mem_iff_eq_next]; refine ⟨cyclicEnum_mem _ _ _, ?_⟩
      change c ⟨j.val + 1, _⟩ = Q.next (c ⟨i.val + 1, _⟩)
      rw [hQ.next_cyclicEnum v₀]; exact congrArg c (Fin.ext (by
        change j.val + 1 = (i.val + 1 + k) % n; rw [hjv, Nat.mod_eq_of_lt (by omega)]; omega))
    · right
      have hml := Nat.add_mod_left (n - 1) (i.val + k - (n - 1))
      rw [show n - 1 + (i.val + k - (n - 1)) = i.val + k by omega] at hml
      have hjv : j.val = i.val + k - (n - 1) := by
        change (i.val + k) % (n - 1) = _; rw [hml, Nat.mod_eq_of_lt (by omega)]
      let t₁ : Fin (2 * k + 1) := ⟨j.val + 1, by omega⟩
      let t₂ : Fin (2 * k + 1) := ⟨i.val + 2 * k + 2 - n, by omega⟩
      have hb1 : fS t₁ = fP' j := congrArg c (Fin.ext (by
        simp [bIdx, show t₁.val ≤ k by simp [t₁]; omega, t₁]))
      have hb2 : fS t₂ = fP' i := congrArg c (Fin.ext (by
        simp [bIdx, show ¬ t₂.val ≤ k by simp [t₂]; omega, t₂]; omega))
      rw [← hb1, ← hb2, uniformPolyOfSeq_mem_edges_iff]
      change i.val + 2 * k + 2 - n = (j.val + 1 + k) % (2 * k + 1)
      rw [hjv, Nat.mod_eq_of_lt (by omega)]; omega
  have hQ_edge_cases : ∀ u v, (u, v) ∈ Q.edges → (u, v) ∈ S.edges ∨ (u, v) ∈ P'.edges := by
    intro u v huv; obtain ⟨huV, hvV, huv_ne, hlen⟩ := hQ.mem_edges_iff.mp huv
    obtain ⟨i, rfl⟩ := exists_cyclicEnum_eq v₀ huV; obtain ⟨j, rfl⟩ := exists_cyclicEnum_eq v₀ hvV
    have hi_lt : i.val < n := i.isLt
    have hij : i ≠ j := fun h ↦ huv_ne (congrArg c h)
    have hjv : j.val = (i.val + k) % n := eq_add_mod_of_edgeLength_cyclicEnum hij (by omega) hlen
    by_cases hi0 : i.val = 0
    · left; let t₁ : Fin (2 * k + 1) := ⟨0, by omega⟩; let t₂ : Fin (2 * k + 1) := ⟨k, by omega⟩
      have hb1 : fS t₁ = cyclicEnum Q.vertices v₀ i :=
        congrArg c (Fin.ext (by simp [bIdx, t₁, hi0]))
      have hb2 : fS t₂ = cyclicEnum Q.vertices v₀ j := congrArg c (Fin.ext (by
        simp only [bIdx, t₂, le_refl, ↓reduceIte]
        rw [hjv, hi0, zero_add, Nat.mod_eq_of_lt (by omega)]))
      rw [← hb1, ← hb2, uniformPolyOfSeq_mem_edges_iff]
      simp [t₁, t₂, Nat.mod_eq_of_lt (by omega : k < 2 * k + 1)]
    · by_cases hik : n - k ≤ i.val
      · left; let t₁ : Fin (2 * k + 1) := ⟨i.val + 2 * k + 1 - n, by omega⟩
        let t₂ : Fin (2 * k + 1) := ⟨i.val + k - n, by omega⟩
        have hb1 : fS t₁ = cyclicEnum Q.vertices v₀ i := congrArg c (Fin.ext (by
          simp [bIdx, show ¬ t₁.val ≤ k by simp [t₁]; omega, t₁]; omega))
        have hb2 : fS t₂ = cyclicEnum Q.vertices v₀ j := congrArg c (Fin.ext (by
          simp only [bIdx, show t₂.val ≤ k by simp [t₂]; omega, ↓reduceIte, t₂]
          have hml := Nat.add_mod_left n (i.val + k - n)
          rw [show n + (i.val + k - n) = i.val + k by omega] at hml
          rw [hjv, hml, Nat.mod_eq_of_lt (by omega)]))
        rw [← hb1, ← hb2, uniformPolyOfSeq_mem_edges_iff]
        have hml := Nat.add_mod_left (2 * k + 1) t₂.val
        rw [show 2 * k + 1 + t₂.val = t₁.val + k by simp [t₁, t₂]; omega] at hml
        change t₂.val = (t₁.val + k) % (2 * k + 1); rw [hml, Nat.mod_eq_of_lt t₂.isLt]
      · right; have hb1 : fP' ⟨i.val - 1, by omega⟩ = cyclicEnum Q.vertices v₀ i :=
          congrArg c (Fin.ext (by simp; omega))
        have hb2 : fP' ⟨i.val - 1 + k, by omega⟩ = cyclicEnum Q.vertices v₀ j :=
          congrArg c (Fin.ext (by
            change i.val - 1 + k + 1 = j.val; rw [hjv, Nat.mod_eq_of_lt (by omega)]; omega))
        rw [← hb1, ← hb2, uniformPolyOfSeq_mem_edges_iff]
        simp [Nat.mod_eq_of_lt (by omega : i.val - 1 + k < n - 1)]
  have hD_S_sub : D_S ⊆ Q.linkablePairs := fun d hd ↦ by
    rcases mem_starBoundaryDiags_iff.mp hd with ⟨a, b, hab_S, hab_not, rfl⟩
    exact (hS_edge_cases a b hab_S).elim (absurd · hab_not) (·.2.2.1)
  have hD_S_avoid : ∀ d ∈ D_S, v₀ ∉ d := fun d hd ↦ by
    rcases mem_starBoundaryDiags_iff.mp hd with ⟨a, b, hab_S, hab_not, rfl⟩
    have hdiag := (hS_edge_cases a b hab_S).resolve_left hab_not
    simp only [Sym2.mem_iff, not_or]; exact ⟨hdiag.2.2.2.2.2.1.symm, hdiag.2.2.2.2.2.2.symm⟩
  have hD_S_arc : ∀ d ∈ D_S, ∃ a b, d = s(a, b) ∧
      (openArc Q.vertices a b).card = k ∧ v₀ ∈ openArc Q.vertices a b := fun d hd ↦ by
    rcases mem_starBoundaryDiags_iff.mp hd with ⟨a, b, hab_S, hab_not, rfl⟩
    have hdiag := (hS_edge_cases a b hab_S).resolve_left hab_not
    exact ⟨b, a, Sym2.eq_swap, hdiag.2.2.2.1, hdiag.2.2.2.2.1⟩
  have hD_sub_V' : ∀ d ∈ D_sub, ∀ x ∈ d, x ∈ Q.vertices.erase v₀ := fun d hd x hx ↦ by
    rcases mem_linkablePairs_iff.mp (hD_sub_max.1.1 hd) with ⟨u, v, rfl, huv⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [exact hP'_V ▸ huv.1; exact hP'_V ▸ huv.2.1]
  have hD_sub_Q : D_sub ⊆ Q.linkablePairs := fun d hd ↦ by
    rcases mem_linkablePairs_iff.mp (hD_sub_max.1.1 hd) with ⟨u, v, rfl, huv⟩
    have huv' := (hPu.isLinkable_iff huv.1 huv.2.1).mp huv
    have huV' : u ∈ Q.vertices.erase v₀ := hP'_V ▸ huv.1
    have hvV' : v ∈ Q.vertices.erase v₀ := hP'_V ▸ huv.2.1
    have hle : ∀ x y, edgeLength P'.vertices x y ≤ edgeLength Q.vertices x y := fun x y ↦ by
      rw [edgeLength_eq_openArc_add_one, edgeLength_eq_openArc_add_one, hP'_V]
      have hsub : openArc (Q.vertices.erase v₀) x y ⊆ openArc Q.vertices x y := fun z hz ↦ by
        rw [mem_openArc_iff, Finset.mem_erase] at hz; exact mem_openArc_iff.mpr ⟨hz.1.2, hz.2⟩
      have := Finset.card_le_card hsub; omega
    rw [mem_linkablePairs_iff, isDiag_mk_iff,
      hQ.isLinkable_iff (Finset.mem_erase.mp huV').2 (Finset.mem_erase.mp hvV').2]
    exact ⟨lt_of_lt_of_le huv'.1 (hle u v), lt_of_lt_of_le huv'.2 (hle v u)⟩
  have hD₀_sub := Finset.union_subset hD_sub_Q hD_S_sub
  have hS_not_mem : S ∉ P'.starDecompStars D_sub := fun hS_in ↦ by
    have hv₀_S : v₀ ∈ S.vertices := by
      change v₀ ∈ Finset.univ.image fS
      refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      simp [fS, bIdx, hc0]
    have hall : (v₀, S.next v₀) ∈ P'.allEdges D_sub := by
      rw [← hD_sub_max.1.biUnion_edges, mem_familyEdges_iff]
      exact ⟨S, hS_in, S.next_edge_mem hv₀_S⟩
    have hv₀_P' := (mem_vertices_of_mem_allEdges hD_sub_max.1.1 hall).1
    rw [hP'_V] at hv₀_P'; exact (Finset.mem_erase.mp hv₀_P').1 rfl
  have hall_part : familyEdges (insert S (P'.starDecompStars D_sub)) = Q.allEdges D₀ := by
    ext ⟨a, b⟩; rw [mem_familyEdges_iff, mem_allEdges_iff]
    simp only [Finset.mem_insert, exists_eq_or_imp, ← mem_familyEdges_iff,
      hD_sub_max.1.biUnion_edges, mem_allEdges_iff, mem_directedDiags_of_subset hD_sub_max.1.1]
    rw [mem_directedDiags_of_subset hD₀_sub]
    constructor
    · rintro (hab_S | (hab_P' | hab_sub))
      · exact (hS_edge_cases a b hab_S).elim Or.inl fun hdiag ↦
          Or.inr (Finset.mem_union_right _
            (mem_starBoundaryDiags_iff.mpr ⟨a, b, hab_S, hdiag.1, rfl⟩))
      · rcases hP'_edge_cases a b hab_P' with hQ_e | hba_S
        · exact Or.inl hQ_e
        · exact (hS_edge_cases b a hba_S).elim (fun hba ↦ absurd hba fun hba' ↦ by
            have h1 := (hPu.mem_edges_iff.mp hab_P').2.2.2
            have hba_len := (isUniformLength_iff.mp hQ).2 (b, a) hba'
            rw [edgeLength_eq_openArc_add_one] at h1 hba_len
            have hins : openArc Q.vertices a b ⊆ insert v₀ (openArc P'.vertices a b) :=
              fun z hz ↦ by
              rw [mem_openArc_iff] at hz; by_cases hzv : z = v₀
              · rw [hzv]; exact Finset.mem_insert_self v₀ _
              · rw [hP'_V]; exact Finset.mem_insert_of_mem
                  (mem_openArc_iff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, hz.1⟩, hz.2⟩)
            have hc := (Finset.card_le_card hins).trans (Finset.card_insert_le _ _)
            have hsum := card_openArc_add_card_openArc (Q.edges_subset _ hba').2
              (Q.edges_subset _ hba').1 (Q.ne_of_edge_mem hba').symm
            dsimp only at hba_len hsum
            have hcard1 : (openArc P'.vertices a b).card = k - 1 := by omega
            have hcard2 : (openArc Q.vertices b a).card = k - 1 := by omega
            have hcard3 : (openArc Q.vertices a b).card ≤ k := by omega
            omega) (fun hdiag ↦ Or.inr (Finset.mem_union_right _
              (mem_starBoundaryDiags_iff.mpr ⟨b, a, hba_S, hdiag.1, Sym2.eq_swap⟩)))
      · exact Or.inr (Finset.mem_union_left _ hab_sub)
    · rintro (hab_Q | hab_D₀)
      · exact (hQ_edge_cases a b hab_Q).elim Or.inl (Or.inr ∘ Or.inl)
      · rcases Finset.mem_union.mp hab_D₀ with hab_sub | hab_S
        · exact Or.inr (Or.inr hab_sub)
        · rcases mem_starBoundaryDiags_iff.mp hab_S with ⟨x, y, hxy_S, hxy_not, hxy⟩
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl hxy_S
          · exact Or.inr (Or.inl ((hS_edge_cases b a hxy_S).resolve_left hxy_not).2.1)
  have hnot_ov : ∀ {w}, w ∈ S.vertices → w ∈ P'.vertices →
      ¬ AreOverlapped (S.prev w) w (S.next w) (P'.prev w) w (P'.next w) := by
    intro w hwS hwP'; change w ∈ Finset.univ.image fS at hwS
    rcases Finset.mem_image.mp hwS with ⟨t, _, rfl⟩
    have hw_ne : fS t ≠ v₀ := fun h ↦ (Finset.mem_erase.mp (hP'_V ▸ hwP')).1 h
    have ht0 : t.val ≠ 0 := fun h ↦ hw_ne (by simp [fS, bIdx, h, hc0])
    obtain ⟨hSn, hSp⟩ := uniformPolyOfSeq_next_prev fS hfS k hk (le_refl _) t
    change S.next (fS t) = _ at hSn; change S.prev (fS t) = _ at hSp
    rw [areOverlapped_iff_endpoints, not_and]; intro _
    by_cases htk : t.val ≤ k
    · have hwP : fS t = fP' ⟨t.val - 1, by omega⟩ :=
        congrArg c (Fin.ext (by simp [bIdx, htk]; omega))
      obtain ⟨hPn, hPp⟩ := uniformPolyOfSeq_next_prev fP' hfP' k hk (by omega) ⟨t.val - 1, by omega⟩
      rw [← hwP] at hPn hPp
      have hSn' : S.next (fS t) = c ⟨n + t.val - (k + 1), by omega⟩ := by
        rw [hSn]; apply congrArg c; apply Fin.ext
        have hm : (t.val + k) % (2 * k + 1) = t.val + k := Nat.mod_eq_of_lt (by omega)
        simp only [bIdx, hm]; rw [ite_eq_right_iff.mpr (by omega)]; simp; omega
      have hPn' : P'.next (fS t) = c ⟨t.val + k, by omega⟩ := by
        rw [hPn]; apply congrArg c; apply Fin.ext
        simp [Nat.mod_eq_of_lt (by omega : t.val - 1 + k < n - 1)]; omega
      have hPp' : P'.prev (fS t) = c ⟨n + t.val - (k + 1), by omega⟩ := by
        rw [hPp]; apply congrArg c; apply Fin.ext
        simp [Nat.mod_eq_of_lt (by omega : t.val - 1 + (n - 1) - k < n - 1)]; omega
      rw [hSn', hPn', hPp']
      by_cases htk_lt : t.val < k
      · have hSp' : S.prev (fS t) = c ⟨n + t.val - k, by omega⟩ := by
          rw [hSp]; apply congrArg c; apply Fin.ext
          have hm : (t.val + (2 * k + 1) - k) % (2 * k + 1) = t.val + k + 1 := by
            rw [show t.val + (2 * k + 1) - k = t.val + k + 1 by omega, Nat.mod_eq_of_lt (by omega)]
          simp only [bIdx, hm]; rw [ite_eq_right_iff.mpr (by omega)]; simp; omega
        rw [hSp']; rintro (heq | htr | htr)
        · have := congrArg Fin.val (cyclicEnum_injective _ _ heq); simp at this; omega
        · rcases (isStrictCyclicTriple_cyclicEnum_iff _ _ _).mp htr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1,
          h2⟩
          · have := Fin.lt_def.mp h2; dsimp at this; omega
          · have := Fin.lt_def.mp h2; dsimp at this; omega
          · have := Fin.lt_def.mp h1; dsimp at this; omega
        · exact htr.ne_one_two rfl
      · have htk_eq : t.val = k := by omega
        have hSp' : S.prev (fS t) = c ⟨0, by omega⟩ := by
          rw [hSp]; apply congrArg c; apply Fin.ext
          have hm : (t.val + (2 * k + 1) - k) % (2 * k + 1) = 0 := by
            rw [htk_eq, show k + (2 * k + 1) - k = 2 * k + 1 by omega, Nat.mod_self]
          simp [bIdx, hm]
        rw [hSp']; rintro (heq | htr | htr)
        · have := congrArg Fin.val (cyclicEnum_injective _ _ heq); simp at this; omega
        · rcases (isStrictCyclicTriple_cyclicEnum_iff _ _ _).mp htr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1,
          h2⟩
          · have := Fin.lt_def.mp h1; dsimp at this; omega
          · have := Fin.lt_def.mp h2; dsimp at this; omega
          · have := Fin.lt_def.mp h1; dsimp at this; omega
        · exact htr.ne_one_two rfl
    · have hwP : fS t = fP' ⟨n + t.val - (2 * k + 2), by omega⟩ :=
        congrArg c (Fin.ext (by simp [bIdx, htk]; omega))
      obtain ⟨hPn, hPp⟩ := uniformPolyOfSeq_next_prev fP' hfP' k hk (by omega)
        ⟨n + t.val - (2 * k + 2), by omega⟩
      rw [← hwP] at hPn hPp
      have hSp' : S.prev (fS t) = c ⟨t.val - k, by omega⟩ := by
        rw [hSp]; apply congrArg c; apply Fin.ext
        have hm : (t.val + (2 * k + 1) - k) % (2 * k + 1) = t.val - k := by
          have hml := Nat.add_mod_left (2 * k + 1) (t.val - k)
          rw [show 2 * k + 1 + (t.val - k) = t.val + (2 * k + 1) - k by omega] at hml
          rw [hml, Nat.mod_eq_of_lt (by omega)]
        simp only [bIdx, hm]; rw [ite_eq_left_iff.mpr (by omega)]
      have hSn' : S.next (fS t) = c ⟨t.val - (k + 1), by omega⟩ := by
        rw [hSn]; apply congrArg c; apply Fin.ext
        have hm : (t.val + k) % (2 * k + 1) = t.val - (k + 1) := by
          have hml := Nat.add_mod_left (2 * k + 1) (t.val - (k + 1))
          rw [show 2 * k + 1 + (t.val - (k + 1)) = t.val + k by omega] at hml
          rw [hml, Nat.mod_eq_of_lt (by omega)]
        simp only [bIdx, hm]; rw [ite_eq_left_iff.mpr (by omega)]
      have hPn' : P'.next (fS t) = c ⟨t.val - k, by omega⟩ := by
        rw [hPn]; apply congrArg c; apply Fin.ext
        have hml := Nat.add_mod_left (n - 1) (t.val - (k + 1))
        rw [show n - 1 + (t.val - (k + 1)) = n + t.val - (2 * k + 2) + k by omega] at hml
        simp [hml, Nat.mod_eq_of_lt (by omega : t.val - (k + 1) < n - 1)]; omega
      have hPp' : P'.prev (fS t) = c ⟨n + t.val - (3 * k + 1), by omega⟩ := by
        rw [hPp]; apply congrArg c; apply Fin.ext
        simp [show n + t.val - (2 * k + 2) + (n - 1) - k =
          (n - 1) + (n + t.val - (3 * k + 2)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : n + t.val - (3 * k + 2) < n - 1)]; omega
      rw [hSp', hSn', hPn', hPp']; rintro (heq | htr | htr)
      · have := congrArg Fin.val (cyclicEnum_injective _ _ heq); simp at this; omega
      · exact htr.ne_one_two rfl
      · rcases (isStrictCyclicTriple_cyclicEnum_iff _ _ _).mp htr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1,
        h2⟩
        · have := Fin.lt_def.mp h2; dsimp at this; omega
        · have := Fin.lt_def.mp h2; dsimp at this; omega
        · have := Fin.lt_def.mp h1; dsimp at this; omega
  have hF_star : ∀ T ∈ insert S (P'.starDecompStars D_sub), T.IsStar := fun T hT ↦
    (Finset.mem_insert.mp hT).elim (fun h ↦ h ▸ isStar_iff.mpr ⟨k, hSs⟩)
      (fun h ↦ hD_sub_max.1.star_of_mem h)
  have hF_indep : AreIndependent (insert S (P'.starDecompStars D_sub)) := by
    intro T₁ hT₁ T₂ hT₂ hne w hw₁ hw₂
    rcases Finset.mem_insert.mp hT₁ with rfl | hT₁' <;>
    rcases Finset.mem_insert.mp hT₂ with rfl | hT₂'
    · exact absurd rfl hne
    · have hwP' := (mem_vertices_of_mem_allEdges hD_sub_max.1.1 (by
        rw [← hD_sub_max.1.biUnion_edges, mem_familyEdges_iff]; exact ⟨T₂, hT₂',
          T₂.prev_edge_mem hw₂⟩)).2
      exact fun ⟨_, t, ht₁, ht₂⟩ ↦ hnot_ov hw₁ hwP' ⟨rfl, t, ht₁,
        star_angle_subset_poly hD_sub_max.1 hT₂' hw₂ t ht₂⟩
    · have hwP' := (mem_vertices_of_mem_allEdges hD_sub_max.1.1 (by
        rw [← hD_sub_max.1.biUnion_edges, mem_familyEdges_iff]; exact ⟨T₁, hT₁',
          T₁.prev_edge_mem hw₁⟩)).2
      exact fun ⟨_, t, ht₁, ht₂⟩ ↦ hnot_ov hw₂ hwP' ⟨rfl, t, ht₂,
        star_angle_subset_poly hD_sub_max.1 hT₁' hw₁ t ht₁⟩
    · exact hD_sub_max.1.areIndependent T₁ hT₁' T₂ hT₂' hne w hw₁ hw₂
  have hD₀_decomp : Q.IsStarDecomp D₀ := isStarDecomp_iff_exists_independent_partition.mpr
    ⟨hD₀_sub, insert S (P'.starDecompStars D_sub), hF_star, hall_part, hF_indep⟩
  have hF_stars := starDecompStars_eq_of_partition hD₀_sub hF_star hall_part hF_indep
  have hcard_D₀ : D₀.card = k * (n - 2 * k - 1) := by
    have hsum : ∑ T ∈ Q.starDecompStars D₀, T.rotationNumber = k * (Q.starDecompStars D₀).card := by
      rw [hF_stars, Finset.sum_insert hS_not_mem, hSs.rotationNumber_eq,
        hPu.sum_rotationNumber_maximal hD_sub_max, Finset.card_insert_of_notMem hS_not_mem]; ring
    have h1 := sum_rotationNumber_starDecompStars hD₀_decomp
    rw [hsum, la_num_stars hD₀_decomp, hQ.rotationNumber_eq,
      show n - 2 * k = (n - 2 * k - 1) + 1 by omega, mul_add, mul_one] at h1
    omega
  have hD₀_max : Q.IsMaximalStarDecomp D₀ := by
    rw [isMaximalStarDecomp_iff_card_eq hD₀_decomp, hQ.rotationNumber_eq]
    set s := n - 2 * k; have h2 := hQ.two_mul_card_linkablePairs; have := two_mul_choose_two s
    rw [show n * (s - 1) = (s + 2 * k) * (s - 1) by congr 1; omega,
      show (s + 2 * k) * (s - 1) = s * (s - 1) + 2 * (k * (s - 1)) by ring] at h2
    omega
  refine ⟨D₀, hD₀_max, fun hC ↦ ?_⟩
  rcases hasKCrossing_iff.mp hC with ⟨C, hCD₀, hCk⟩
  obtain ⟨hCc, hCp⟩ := isKCrossing_iff.mp hCk
  have hCQ : ∀ d ∈ C, ∀ x ∈ d, x ∈ Q.vertices := fun d hd x hx ↦ by
    rcases mem_linkablePairs_iff.mp (hD₀_sub (hCD₀ hd)) with ⟨u, v, rfl, huv⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [exact huv.1; exact huv.2.1]
  have hCa : ∀ d ∈ C, v₀ ∉ d := fun d hd ↦ (Finset.mem_union.mp (hCD₀ hd)).elim
    (fun h hmem ↦ (Finset.mem_erase.mp (hD_sub_V' d h v₀ hmem)).1 rfl) (fun h ↦ hD_S_avoid d h)
  by_cases hCsub : C ⊆ D_sub
  · exact hD_sub_nc (hasKCrossing_iff.mpr ⟨C, hCsub, isKCrossing_iff.mpr ⟨hCc, hCp⟩⟩)
  · obtain ⟨d₀, hd₀_C, hd₀_not⟩ := Finset.not_subset.mp hCsub
    obtain ⟨a, b, rfl, harc, hv₀_arc⟩ :=
      hD_S_arc d₀ ((Finset.mem_union.mp (hCD₀ hd₀_C)).resolve_left hd₀_not)
    have hlt := card_lt_openArc_of_pairwise_crossing hv₀_arc (C := C.erase s(a, b))
      (fun d hd ↦ hCQ d (Finset.mem_of_mem_erase hd))
      (fun d hd ↦ hCa d (Finset.mem_of_mem_erase hd))
      (fun e he ↦ hCp hd₀_C (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he).symm)
      (hCp.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
    rw [Finset.card_erase_of_mem hd₀_C, hCc, harc] at hlt; omega

/-- **Existence of a `(k + 1)`-crossing-free maximal star decomposition of `P_n^k`**:
every uniform edge-length cyclic polygon `P_n^k` admits a maximal star decomposition containing no
`(k + 1)`-crossing. -/
theorem IsUniformLength.exists_maximalStarDecomp_noCrossing {P : CyclicPolygon} {k : ℕ}
    (hP : P.IsUniformLength k) :
    ∃ D : Finset (Sym2 Circle), P.IsMaximalStarDecomp D ∧ ¬ HasKCrossing D (k + 1) := by
  classical
  suffices hmain : ∀ n (Q : CyclicPolygon), Q.vertices.card = n → Q.IsUniformLength k →
      ∃ D : Finset (Sym2 Circle), Q.IsMaximalStarDecomp D ∧ ¬ HasKCrossing D (k + 1) from
    hmain P.vertices.card P rfl hP
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro Q hcard hQ; have hk := (isUniformLength_iff.mp hQ).1
  have hn_le := hQ.two_mul_add_one_le_card; rw [hcard] at hn_le
  rcases eq_or_lt_of_le hn_le with hbase | hstep
  · have hQs := hQ.isKStar_of_card_eq (hcard.trans hbase.symm)
    have hlink0 := (isStar_iff.mpr ⟨k, hQs⟩).linkablePairs_eq_empty
    have hD : Q.IsStarDecomp ∅ := isStarDecomp_iff_exists_independent_partition.mpr
      ⟨Finset.empty_subset _, {Q}, fun _ h ↦ (Finset.mem_singleton.mp h) ▸ ⟨k, hQs⟩,
        by ext e; simp only [mem_familyEdges_iff, Finset.mem_singleton, exists_eq_left,
          mem_allEdges_iff, mem_directedDiags_iff, Finset.notMem_empty, false_and, or_false],
        fun _ h1 _ h2 hne ↦ absurd ((Finset.mem_singleton.mp h1).trans
          (Finset.mem_singleton.mp h2).symm) hne⟩
    refine ⟨∅, ⟨hD, fun D' hs hD' ↦ absurd hs (not_ssubset_of_subset (hlink0 ▸ hD'.1))⟩, ?_⟩
    intro hC; rcases hasKCrossing_iff.mp hC with ⟨C, hC0, hCk⟩
    have hCc := (isKCrossing_iff.mp hCk).1
    rw [Finset.subset_empty.mp hC0, Finset.card_empty] at hCc; omega
  · subst hcard; exact exists_maximalStarDecomp_noCrossing_step hQ hstep ih

private lemma regPt_strictMono_angleDiff (n : ℕ) (hn : 0 < n) :
    StrictMono (fun i : Fin n ↦ Circle.angleDiff (regPt n ⟨0, hn⟩) (regPt n i)) := by
  intro i j hij; dsimp only; rw [angleDiff_regPt, angleDiff_regPt]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (i.val + n - 0) % n = i.val := by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have h2 : (j.val + n - 0) % n = j.val := by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  rw [h1, h2]; gcongr; exact_mod_cast hij

/-- Concrete regular `n`-gon realization of `P_n^k` for `1 ≤ k` and `2 * k + 1 ≤ n`. -/
noncomputable def regUniformPoly (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) : CyclicPolygon :=
  uniformPolyOfSeq (regPt n) (regPt_strictMono_angleDiff n (by omega)) k hk hn

/-- The regular realization `regUniformPoly n k hk hn` has `n` vertices. -/
theorem regUniformPoly_card_vertices (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (regUniformPoly n k hk hn).vertices.card = n :=
  uniformPolyOfSeq_card (regPt n) (regPt_strictMono_angleDiff n (by omega)) k hk hn

/-- The regular realization `regUniformPoly n k hk hn` has uniform edge length `k`. -/
theorem regUniformPoly_isUniformLength (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (regUniformPoly n k hk hn).IsUniformLength k :=
  uniformPolyOfSeq_isUniformLength (regPt n) (regPt_strictMono_angleDiff n (by omega)) k hk hn

end ExistenceNoCrossing

end CyclicPolygon

end Papers.arxiv_2601_14585
