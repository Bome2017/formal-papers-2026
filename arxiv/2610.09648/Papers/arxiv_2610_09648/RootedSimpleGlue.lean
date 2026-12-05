module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.RootedSubURestore

/-!
# Return Path Classification and Case 1 / Case 2 Orientation Gluing (`arXiv:2610.09648`)

Defines the zero/positive classification of simple return paths (`IsZeroReturn`, `IsPosReturn`),
the canonical candidate-return validity predicate (`CandValid`), and glues recursive child
orientations for Case 1 (`J - root` disconnected: `case1_glueOrientation`) and Case 2
(`J - root` connected with a single root neighbour: `case2_glueOrientation`) for Section 3 of
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Source correspondence

* `new.tex`, Section 3 (`\label{lem:rooted-orientations}`,
  lines 181–210; `\label{lem:ambient-savings}`, lines 298–300;
  `\label{lem:independent-root-step}`, lines 338–341).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648
open Set
open scoped Graph Sym2 ArmedRootedGraph

section WalkCopyHelpers
variable {γ δ : Type*}

private lemma followsOrientation_copy {G : Graph γ δ} {o : G.Orientation} {a a' b b' : γ}
    {w : G.Walk a b} (ha : a = a') (hb : b = b') :
    (w.copy ha hb).FollowsOrientation o ↔ w.FollowsOrientation o := by
  subst ha hb; simp

private lemma isPath_copy {G : Graph γ δ} {a a' b b' : γ} {w : G.Walk a b}
    (ha : a = a') (hb : b = b') : (w.copy ha hb).IsPath ↔ w.IsPath := by
  subst ha hb; simp

private lemma mapLe_copy {G H : Graph γ δ} (hle : G ≤ H) {a a' b b' : γ} {w : G.Walk a b}
    (ha : a = a') (hb : b = b') :
    (w.copy ha hb).mapLe hle = (w.mapLe hle).copy ha hb := by
  subst ha hb; rw [Graph.Walk.copy_rfl_rfl, Graph.Walk.copy_rfl_rfl]

end WalkCopyHelpers

section ReturnClassification
variable {α β : Type*}

/-- A simple directed return `q : J.graph.Walk u J.root` is zero if its final edge is an ordinary
root edge `Sum.inl e₀` preceded by an ordinary walk in `J.ordVerts`. -/
def IsZeroReturn (J : ArmedRootedGraph α β) (oJ : J.graph.Orientation) {u : α ⊕ ℕ}
    (q : J.graph.Walk u J.root) : Prop :=
  q.IsPath ∧ q.FollowsOrientation oJ ∧
    ∃ (e₀ : β) (y₀ : α ⊕ ℕ) (h₀ : J.graph.IsLink (Sum.inl e₀) y₀ J.root)
      (r : J.graph.Walk u y₀),
      q = r.append h₀.toWalk ∧ y₀ ∈ J.ordVerts ∧ (∀ z ∈ r.support, z ∈ J.ordVerts)

lemma isZeroReturn_def (J : ArmedRootedGraph α β) (oJ : J.graph.Orientation) {u : α ⊕ ℕ}
    (q : J.graph.Walk u J.root) :
    IsZeroReturn J oJ q ↔ q.IsPath ∧ q.FollowsOrientation oJ ∧
      ∃ (e₀ : β) (y₀ : α ⊕ ℕ) (h₀ : J.graph.IsLink (Sum.inl e₀) y₀ J.root)
        (r : J.graph.Walk u y₀),
        q = r.append h₀.toWalk ∧ y₀ ∈ J.ordVerts ∧ (∀ z ∈ r.support, z ∈ J.ordVerts) := Iff.rfl

/-- A simple directed return `q : J.graph.Walk u J.root` is positive with actual arm target `s`
if it ends with the reverse of `J.mainArm s hs` or `J.secArm s hs`. -/
def IsPosReturn (J : ArmedRootedGraph α β) (oJ : J.graph.Orientation) {u : α ⊕ ℕ}
    (q : J.graph.Walk u J.root) (s : α ⊕ ℕ) : Prop :=
  q.IsPath ∧ q.FollowsOrientation oJ ∧
    ∃ hs : s ∈ J.armTargets, ∃ r : J.graph.Walk u s,
      (q = r.append (J.mainArm s hs).reverse ∨ q = r.append (J.secArm s hs).reverse) ∧
      r.IsPath ∧ (∀ z ∈ r.support, z ∈ J.ordVerts)

lemma isPosReturn_def (J : ArmedRootedGraph α β) (oJ : J.graph.Orientation) {u : α ⊕ ℕ}
    (q : J.graph.Walk u J.root) (s : α ⊕ ℕ) :
    IsPosReturn J oJ q s ↔ q.IsPath ∧ q.FollowsOrientation oJ ∧
      ∃ hs : s ∈ J.armTargets, ∃ r : J.graph.Walk u s,
        (q = r.append (J.mainArm s hs).reverse ∨ q = r.append (J.secArm s hs).reverse) ∧
        r.IsPath ∧ (∀ z ∈ r.support, z ∈ J.ordVerts) := Iff.rfl

/-- A simple directed return `q : J.graph.Walk u J.root` for `u ∈ J.ordVerts` is either zero or
positive. -/
theorem return_zero_or_pos (J : ArmedRootedGraph α β) {oJ : J.graph.Orientation} {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) {q : J.graph.Walk u J.root} (hp : q.IsPath)
    (hfo : q.FollowsOrientation oJ) :
    IsZeroReturn J oJ q ∨ ∃ s, IsPosReturn J oJ q s := by
  rcases J.isPath_to_root_cases hu hp with
    ⟨e₀, y₀, h₀, r, hq, hy₀, -, hr_sup, -⟩ | ⟨s, hs, r, hq, hr_p, hr_sup, -⟩
  · exact Or.inl ⟨hp, hfo, e₀, y₀, h₀, r, hq, hy₀, hr_sup⟩
  · exact Or.inr ⟨s, hp, hfo, hs, r, hq, hr_p, hr_sup⟩

/-- Zero and positive returns are mutually exclusive. -/
theorem isZeroReturn_not_isPosReturn (J : ArmedRootedGraph α β) {oJ : J.graph.Orientation}
    {u s : α ⊕ ℕ} {q : J.graph.Walk u J.root} (hz : IsZeroReturn J oJ q)
    (hp : IsPosReturn J oJ q s) : False := by
  rcases hz with ⟨_, _, e₀, y₀, h₀, r₀, hq₀, _⟩
  rcases hp with ⟨_, _, hs, r₁, hq₁, _, hr₁_sup⟩
  have he₀ : Sum.inl e₀ ∈ q.edges := by
    rw [hq₀, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]; simp
  obtain ⟨arm, harm_eq, hq_arm⟩ : ∃ arm : J.graph.Walk J.root s,
      (arm = J.mainArm s hs ∨ arm = J.secArm s hs) ∧ q = r₁.append arm.reverse :=
    hq₁.elim (fun h ↦ ⟨J.mainArm s hs, Or.inl rfl, h⟩)
      (fun h ↦ ⟨J.secArm s hs, Or.inr rfl, h⟩)
  rw [hq_arm, Graph.Walk.edges_append, List.mem_append, Graph.Walk.edges_reverse,
    List.mem_reverse] at he₀
  rcases he₀ with h1 | h2
  · obtain ⟨a, b, hab, p₁, p₂, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp h1
    have ha : a ∈ (p₁.append (Graph.Walk.cons (Sum.inl e₀) hab p₂)).support := by
      simp [Graph.Walk.support_append]
    have hb : b ∈ (p₁.append (Graph.Walk.cons (Sum.inl e₀) hab p₂)).support := by
      simp [Graph.Walk.support_append, Graph.Walk.support_cons]
    rcases hab.eq_and_eq_or_eq_and_eq h₀ with ⟨_, hr⟩ | ⟨hr, _⟩
    · exact J.root_notMem_ordVerts (hr ▸ hr₁_sup b hb)
    · exact J.root_notMem_ordVerts (hr ▸ hr₁_sup a ha)
  · rcases harm_eq with rfl | rfl
    · obtain ⟨_, hk⟩ := J.mainArm_edges_inr s hs _ h2; cases hk
    · obtain ⟨_, hk⟩ := J.secArm_edges_inr s hs _ h2; cases hk

/-- The actual arm target `s` of a positive return is unique. -/
theorem isPosReturn_arm_unique (J : ArmedRootedGraph α β) {oJ : J.graph.Orientation}
    {u s₁ s₂ : α ⊕ ℕ} {q : J.graph.Walk u J.root}
    (hp₁ : IsPosReturn J oJ q s₁) (hp₂ : IsPosReturn J oJ q s₂) : s₁ = s₂ := by
  by_contra hne
  rcases hp₁ with ⟨_, _, hs₁, r₁, hq₁, _, _⟩
  rcases hp₂ with ⟨_, _, hs₂, r₂, hq₂, _, hr₂⟩
  have hedge : ∀ (s : α ⊕ ℕ) (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s},
      (arm = J.mainArm s hs ∨ arm = J.secArm s hs) → ∃ e, e ∈ arm.edges ∧
      e ∈ (J.mainArm s hs).edges ++ (J.secArm s hs).edges := by
    intro s hs arm harm
    have hpos : 0 < arm.length :=
      harm.elim (· ▸ J.mainArm_length_pos hs) (· ▸ J.secArm_length_pos hs)
    cases arm with
    | nil => simp at hpos
    | cons e _ _ =>
      exact ⟨e, by simp, harm.elim (fun h ↦ by simp [← h]) (fun h ↦ by simp [← h])⟩
  obtain ⟨arm₁, harm₁_eq, hq₁_eq⟩ : ∃ arm₁ : J.graph.Walk J.root s₁,
      (arm₁ = J.mainArm s₁ hs₁ ∨ arm₁ = J.secArm s₁ hs₁) ∧ q = r₁.append arm₁.reverse :=
    hq₁.elim (fun h ↦ ⟨J.mainArm s₁ hs₁, Or.inl rfl, h⟩)
      (fun h ↦ ⟨J.secArm s₁ hs₁, Or.inr rfl, h⟩)
  obtain ⟨e, he_arm, he_app⟩ := hedge s₁ hs₁ harm₁_eq
  have he_q : e ∈ q.edges := by
    rw [hq₁_eq, Graph.Walk.edges_append, List.mem_append, Graph.Walk.edges_reverse,
      List.mem_reverse]
    exact Or.inr he_arm
  have he_not_r₂ : e ∉ r₂.edges := fun he₂ ↦ by
    obtain ⟨a, b, hab, p₁, p₂, hr₂_eq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he₂
    have ha : a ∈ r₂.support := hr₂_eq ▸ by simp [Graph.Walk.support_append]
    have hb : b ∈ r₂.support :=
      hr₂_eq ▸ by simp [Graph.Walk.support_append, Graph.Walk.support_cons]
    have he_ord := J.ordEdges_of_isLink_ordVerts hab (hr₂ a ha) (hr₂ b hb)
    exact ((mem_ordEdges_iff J).mp he_ord).2 ((mem_armEdges_iff J).mpr
      ⟨s₁, hs₁, harm₁_eq.elim (fun h ↦ Or.inl (h ▸ he_arm)) (fun h ↦ Or.inr (h ▸ he_arm))⟩)
  have he_arm₂ : e ∈ (J.mainArm s₂ hs₂).edges ++ (J.secArm s₂ hs₂).edges := by
    rcases hq₂ with h | h <;> rw [h, Graph.Walk.edges_append, List.mem_append,
      Graph.Walk.edges_reverse, List.mem_reverse] at he_q <;>
      [exact List.mem_append_left _ (he_q.resolve_left he_not_r₂);
       exact List.mem_append_right _ (he_q.resolve_left he_not_r₂)]
  exact J.arms_ne_disjoint_edges s₁ hs₁ s₂ hs₂ hne e he_app he_arm₂

lemma isZeroReturn_length_pos (J : ArmedRootedGraph α β) {oJ : J.graph.Orientation} {u : α ⊕ ℕ}
    {q : J.graph.Walk u J.root} (hz : IsZeroReturn J oJ q) : 1 ≤ q.length := by
  rcases hz with ⟨_, _, _, _, _, r, rfl, _⟩
  rw [Graph.Walk.length_append, Graph.IsLink.length_toWalk]; omega

lemma isPosReturn_length_ge (J : ArmedRootedGraph α β) {oJ : J.graph.Orientation} {u s : α ⊕ ℕ}
    {q : J.graph.Walk u J.root} (hp : IsPosReturn J oJ q s) :
    J.graph.dist J.root s ≤ q.length := by
  rcases hp with ⟨_, _, hs, r, hq, _⟩
  rcases hq with rfl | rfl <;> rw [Graph.Walk.length_append, Graph.Walk.length_reverse]
  · rw [J.mainArm_length]; omega
  · rw [J.secArm_length]; omega

/-- Valid candidate return predicate for `R` and saving `g`: zero returns carry no length cap,
while positive returns with actual arm endpoint `s` must simultaneously satisfy `I_R(z)`,
`W_R(w)`, and `F_R - g`. -/
def CandValid (J : ArmedRootedGraph α β) (oJ : J.graph.Orientation) (R g : ℕ) (u : α ⊕ ℕ)
    (q : J.graph.Walk u J.root) : Prop :=
  q.IsPath ∧ q.FollowsOrientation oJ ∧
    (IsZeroReturn J oJ q ∨
      ∃ s, IsPosReturn J oJ q s ∧
        q.length ≤ boundI R (J.graph.dist J.root u) ∧
        q.length ≤ boundW R (J.graph.dist J.root s) ∧
        (q.length : ℤ) ≤ (boundF R : ℤ) - g)

lemma candValid_def (J : ArmedRootedGraph α β) (oJ : J.graph.Orientation) (R g : ℕ) (u : α ⊕ ℕ)
    (q : J.graph.Walk u J.root) :
    CandValid J oJ R g u q ↔ q.IsPath ∧ q.FollowsOrientation oJ ∧
      (IsZeroReturn J oJ q ∨
        ∃ s, IsPosReturn J oJ q s ∧
          q.length ≤ boundI R (J.graph.dist J.root u) ∧
          q.length ≤ boundW R (J.graph.dist J.root s) ∧
          (q.length : ℤ) ≤ (boundF R : ℤ) - g) := Iff.rfl

lemma candValid_mono {J : ArmedRootedGraph α β} {oJ : J.graph.Orientation} {R₁ R₂ g₁ g₂ : ℕ}
    (hR : R₁ ≤ R₂) (hg : g₂ ≤ g₁) {u : α ⊕ ℕ} {q : J.graph.Walk u J.root}
    (hq : CandValid J oJ R₁ g₁ u q) : CandValid J oJ R₂ g₂ u q := by
  refine ⟨hq.1, hq.2.1, hq.2.2.imp id fun ⟨s, hpos, hI, hW, hF⟩ ↦ ⟨s, hpos,
    hI.trans (boundI_mono_left hR), hW.trans (boundW_mono_left hR), ?_⟩⟩
  have hFm := boundF_mono hR; omega

lemma candValid_of_lt_ecc {J : ArmedRootedGraph α β} {oJ : J.graph.Orientation} {R' R g : ℕ}
    (hR' : R' < R) (hg : g ≤ 2 * R - 7) {u : α ⊕ ℕ} {q : J.graph.Walk u J.root}
    (hq : CandValid J oJ R' 0 u q) : CandValid J oJ R g u q := by
  refine ⟨hq.1, hq.2.1, hq.2.2.imp id fun ⟨s, hpos, hI, hW, hF⟩ ↦ ⟨s, hpos,
    hI.trans (boundI_mono_left (Nat.le_of_lt hR')),
    hW.trans (boundW_mono_left (Nat.le_of_lt hR')), ?_⟩⟩
  have h1 : boundF R' ≤ boundF (R - 1) := boundF_mono (by omega)
  have h2 : (boundF (R - 1) : ℤ) = boundF R - 2 * R + 2 := by
    simp only [boundF_def]
    zify [show 1 ≤ R by omega, show R ≤ R * R by nlinarith,
      show R - 1 ≤ (R - 1) * (R - 1) by nlinarith]
    ring
  omega

/-- Minimum candidate return length at `u` for `(J, oJ, R, g)`. -/
noncomputable def candMinLen (J : ArmedRootedGraph α β) (oJ : J.graph.Orientation)
    (R g : ℕ) (u : α ⊕ ℕ) : ℕ :=
  sInf {k : ℕ | ∃ q : J.graph.Walk u J.root, CandValid J oJ R g u q ∧ q.length = k}

lemma candMinLen_le {J : ArmedRootedGraph α β} {oJ : J.graph.Orientation} {R g : ℕ} {u : α ⊕ ℕ}
    {q : J.graph.Walk u J.root} (hq : CandValid J oJ R g u q) :
    candMinLen J oJ R g u ≤ q.length :=
  Nat.sInf_le ⟨q, hq, rfl⟩

lemma exists_candValid_length_eq_candMinLen {J : ArmedRootedGraph α β} {oJ : J.graph.Orientation}
    {R g : ℕ} {u : α ⊕ ℕ} (hne : ∃ q : J.graph.Walk u J.root, CandValid J oJ R g u q) :
    ∃ q : J.graph.Walk u J.root, CandValid J oJ R g u q ∧ q.length = candMinLen J oJ R g u := by
  obtain ⟨q, hq⟩ := hne
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ q : J.graph.Walk u J.root, CandValid J oJ R g u q ∧ q.length = k})
    ⟨q.length, q, hq, rfl⟩

end ReturnClassification

section Case1Gluing
variable {α β : Type*}

private lemma case1_edge_exists_comp (J : ArmedRootedGraph α β)
    {e : β ⊕ ℕ} (he : e ∈ E(J.graph)) :
    ∃ (K : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})),
      e ∈ E((case1Child J hK).graph) := by
  have : J.graph.Loopless := J.loopless
  obtain ⟨x, y, hl⟩ := J.graph.exists_isLink_of_mem_edgeSet he
  have hxy : x ≠ y := hl.ne
  have step : ∀ a b, J.graph.IsLink e a b → a ≠ J.root →
      ∃ (K : Graph (α ⊕ ℕ) (β ⊕ ℕ))
        (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})),
        e ∈ E((case1Child J hK).graph) := fun a b hab hanr ↦ by
    have haD : a ∈ V(J.graph.deleteVerts {J.root}) := by
      simp [Graph.vertexSet_deleteVerts, hab.left_mem, hanr]
    let C := (J.graph.deleteVerts {J.root}).connectedComponentOf a haD
    let K : Graph (α ⊕ ℕ) (β ⊕ ℕ) := C.1
    have hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}) := C.2
    have haC : a ∈ V(K) := Graph.mem_vertexSet_connectedComponentOf_self haD
    have hb_in : b ∈ insert J.root V(K) := by
      by_cases hbr : b = J.root
      · exact hbr ▸ mem_insert _ _
      · have hlD : (J.graph.deleteVerts {J.root}).IsLink e a b :=
          (J.graph.deleteVerts_isLink {J.root}).mpr ⟨hab, hanr, hbr⟩
        exact mem_insert_of_mem _ ((hK.isClosedSubgraph.mem_iff_of_isLink hlD).mp haC)
    refine ⟨K, hK, ?_⟩
    rw [case1Child_graph]
    exact ((case1Graph_isLink J K).mpr ⟨hab, mem_insert_of_mem _ haC, hb_in⟩).edge_mem
  by_cases hxr : x = J.root
  · exact step y x hl.symm (fun hyr ↦ hxy (hxr.trans hyr.symm))
  · exact step x y hl hxr

private lemma case1_edge_comp_unique (J : ArmedRootedGraph α β)
    {K₁ K₂ : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK₁ : K₁.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
    (hK₂ : K₂.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
    {e : β ⊕ ℕ} (he₁ : e ∈ E((case1Child J hK₁).graph))
    (he₂ : e ∈ E((case1Child J hK₂).graph)) : K₁ = K₂ := by
  have : J.graph.Loopless := J.loopless
  rw [case1Child_graph] at he₁ he₂
  obtain ⟨x, y, hl₁⟩ := (case1Graph J K₁).exists_isLink_of_mem_edgeSet he₁
  obtain ⟨u, v, hl₂⟩ := (case1Graph J K₂).exists_isLink_of_mem_edgeSet he₂
  have h1 := ((case1Graph_isLink J K₁).mp hl₁).1
  have h2 := ((case1Graph_isLink J K₂).mp hl₂).1
  have hxK : x ≠ J.root → x ∈ V(K₁) ∧ x ∈ V(K₂) := fun hxr ↦ by
    have hx₁ : x ∈ V(K₁) := (((case1Graph_isLink J K₁).mp hl₁).2.1).resolve_left hxr
    rcases h1.eq_and_eq_or_eq_and_eq h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨hx₁, (((case1Graph_isLink J K₂).mp hl₂).2.1).resolve_left hxr⟩
    · exact ⟨hx₁, (((case1Graph_isLink J K₂).mp hl₂).2.2).resolve_left hxr⟩
  have hyK : y ≠ J.root → y ∈ V(K₁) ∧ y ∈ V(K₂) := fun hyr ↦ by
    have hy₁ : y ∈ V(K₁) := (((case1Graph_isLink J K₁).mp hl₁).2.2).resolve_left hyr
    rcases h1.eq_and_eq_or_eq_and_eq h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨hy₁, (((case1Graph_isLink J K₂).mp hl₂).2.2).resolve_left hyr⟩
    · exact ⟨hy₁, (((case1Graph_isLink J K₂).mp hl₂).2.1).resolve_left hyr⟩
  by_cases hxr : x = J.root
  · obtain ⟨hy₁, hy₂⟩ := hyK (fun hyr ↦ h1.ne (hxr.trans hyr.symm))
    exact hK₁.eq_of_mem_of_mem hK₂ hy₁ hy₂
  · obtain ⟨hx₁, hx₂⟩ := hxK hxr
    exact hK₁.eq_of_mem_of_mem hK₂ hx₁ hx₂

/-- Glue orientations `oK` of `case1Child J hK` across all components `K` of `J - {J.root}`. -/
noncomputable def case1_glueOrientation (J : ArmedRootedGraph α β)
    (oK : ∀ (K : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})),
      (case1Child J hK).graph.Orientation) : J.graph.Orientation := by
  classical
  refine Graph.Orientation.ofHead (fun e ↦
    let hex := case1_edge_exists_comp J e.2
    ⟨((oK hex.choose hex.choose_spec.choose).head ⟨e.1, hex.choose_spec.choose_spec⟩).1,
      (case1Child_le J hex.choose_spec.choose).vertexSet_mono
        ((oK hex.choose hex.choose_spec.choose).head ⟨e.1, hex.choose_spec.choose_spec⟩).2⟩)
    fun e ↦ ?_
  let hex := case1_edge_exists_comp J e.2
  exact ((oK hex.choose hex.choose_spec.choose).head_inc
    ⟨e.1, hex.choose_spec.choose_spec⟩).mono (case1Child_le J hex.choose_spec.choose)

lemma case1_glueOrientation_restrict (J : ArmedRootedGraph α β)
    (oK : ∀ (K : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})),
      (case1Child J hK).graph.Orientation)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    (case1_glueOrientation J oK).restrict (case1Child_le J hK) = oK K hK := by
  classical
  apply Graph.Orientation.ext_of_head; intro e; apply Subtype.ext
  rw [Graph.Orientation.coe_restrict_head, case1_glueOrientation, Graph.Orientation.ofHead_head]
  dsimp only; generalize_proofs hex hK' heK'
  have hEq : hex.choose = K := case1_edge_comp_unique J hK' hK heK' e.2
  have hc : ∀ {K₁ K₂ : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
      (h₁ : K₁.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
      (h₂ : K₂.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
      (he₁ : e.1 ∈ E((case1Child J h₁).graph)) (he₂ : e.1 ∈ E((case1Child J h₂).graph)),
      K₁ = K₂ → (((oK K₁ h₁).head ⟨e.1, he₁⟩ : α ⊕ ℕ) =
        ((oK K₂ h₂).head ⟨e.1, he₂⟩ : α ⊕ ℕ)) := fun _ _ _ _ h ↦ by subst h; rfl
  exact hc hK' hK heK' e.2 hEq

theorem case1_glueOrientation_isStronglyConnected (J : ArmedRootedGraph α β)
    (oK : ∀ (K : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})),
      (case1Child J hK).graph.Orientation)
    (hoK : ∀ (K : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})),
      @Quiver.IsStronglyConnected V((case1Child J hK).graph) ⟨(oK K hK).Hom⟩) :
    @Quiver.IsStronglyConnected V(J.graph) ⟨(case1_glueOrientation J oK).Hom⟩ := by
  let oJ := case1_glueOrientation J oK
  have hroot : ∀ u (hu : u ∈ V(J.graph)),
      (∃ p : J.graph.Walk J.root u, p.FollowsOrientation oJ) ∧
      (∃ q : J.graph.Walk u J.root, q.FollowsOrientation oJ) := fun u hu ↦ by
    by_cases hur : u = J.root
    · subst hur; exact ⟨⟨.nil, Graph.Walk.followsOrientation_nil _⟩,
        ⟨.nil, Graph.Walk.followsOrientation_nil _⟩⟩
    · have huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
        simp [Graph.vertexSet_deleteVerts, hu, hur]
      let C := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
      let K : Graph (α ⊕ ℕ) (β ⊕ ℕ) := C.1
      have hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}) := C.2
      have huC : u ∈ V((case1Child J hK).graph) := by
        rw [case1Child_graph, case1Graph_vertexSet]
        exact mem_insert_of_mem _ (Graph.mem_vertexSet_connectedComponentOf_self huD)
      have hrest := case1_glueOrientation_restrict J oK hK
      obtain ⟨pC⟩ := hoK K hK ⟨(case1Child J hK).root, (case1Child J hK).root_mem⟩ ⟨u, huC⟩
      obtain ⟨p', _, _⟩ := Graph.Orientation.edist_le_iff_exists_isPath.mp
        (Graph.Orientation.edist_le_length pC)
      obtain ⟨qC⟩ := hoK K hK ⟨u, huC⟩ ⟨(case1Child J hK).root, (case1Child J hK).root_mem⟩
      obtain ⟨q', _, _⟩ := Graph.Orientation.edist_le_iff_exists_isPath.mp
        (Graph.Orientation.edist_le_length qC)
      have hfp := followsOrientation_mapLe_of_restrict (case1Child_le J hK) hrest
        ((oK K hK).followsOrientation_forgetWalk p')
      have hfq := followsOrientation_mapLe_of_restrict (case1Child_le J hK) hrest
        ((oK K hK).followsOrientation_forgetWalk q')
      exact ⟨⟨((oK K hK).forgetWalk p').mapLe (case1Child_le J hK) |>.copy
          (case1Child_root J hK) rfl, (followsOrientation_copy _ _).mpr hfp⟩,
        ⟨((oK K hK).forgetWalk q').mapLe (case1Child_le J hK) |>.copy
          rfl (case1Child_root J hK), (followsOrientation_copy _ _).mpr hfq⟩⟩
  intro a b
  obtain ⟨⟨_, hpa⟩, ⟨_, hqa⟩⟩ := hroot a.1 a.2
  obtain ⟨⟨_, hpb⟩, ⟨_, hqb⟩⟩ := hroot b.1 b.2
  exact (Graph.Orientation.nonempty_arrowWalk_iff oJ a b).mpr
    ⟨_, (Graph.Walk.followsOrientation_append ..).mpr ⟨hqa, hpb⟩⟩

private lemma isPath_of_length_eq_dist {γ δ : Type*} {G : Graph γ δ} {a b : γ}
    (ha : a ∈ V(G)) {p : G.Walk a b} (hp : p.length = G.dist a b) : p.IsPath := by
  classical
  have hlt : ∀ {x y : γ} (w : G.Walk x y), ¬ w.IsPath → w.bypass.length < w.length := by
    intro x y w; induction w with
    | nil => exact fun hn ↦ (hn (by simp)).elim
    | @cons u v z e h q ih =>
      intro hn; rw [Graph.Walk.bypass_cons]; split_ifs with hx
      · rw [Graph.Walk.length_cons]
        exact Nat.lt_succ_of_le
          ((q.bypass.length_dropUntil_le_length hx).trans q.length_bypass_le_length)
      · rw [Graph.Walk.length_cons, Graph.Walk.length_cons]
        exact Nat.add_lt_add_right (ih fun hq ↦ hn ((Graph.Walk.isPath_cons e h q).mpr
          ⟨hq, fun hxm ↦ hx (by rwa [hq.bypass_eq_self])⟩)) 1
  by_contra hnp
  exact Nat.lt_irrefl _ <| (Graph.Walk.dist_le p.bypass ha).trans_lt ((hlt p hnp).trans_eq hp)

lemma case1_hasPosGeodesic_iff (J : ArmedRootedGraph α β)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
    {u : α ⊕ ℕ} (huK : u ∈ V(K)) :
    HasPosGeodesic (case1Child J hK) u ↔ HasPosGeodesic J u := by
  classical
  have hd_eq : (case1Child J hK).graph.dist (case1Child J hK).root u = J.graph.dist J.root u := by
    rw [case1Child_root, case1Child_dist J hK
      (by rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ huK)]
  rw [hasPosGeodesic_iff, hasPosGeodesic_iff]; constructor
  · rintro ⟨s, hs, r, hlen⟩
    have hs' : s ∈ J.armTargets := by rw [case1Child_armTargets] at hs; exact hs.1
    have hmain := congrArg Graph.Walk.length (case1Child_mainArm_mapLe J hK hs)
    rw [Graph.Walk.length_mapLe, Graph.Walk.length_copy] at hmain
    refine ⟨s, hs', r.mapLe (case1Child_le J hK), ?_⟩
    rw [Graph.Walk.length_mapLe, ← hd_eq, ← hmain]; exact hlen
  · rintro ⟨s, hs, r, hlen⟩
    have hqp : ((J.mainArm s hs).append r).IsPath := isPath_of_length_eq_dist J.root_mem (by
      rw [Graph.Walk.length_append]; exact hlen)
    have hroot_r : J.root ∉ r.support := fun hm ↦ by
      have hnd := hqp.support_nodup; rw [Graph.Walk.support_append, List.nodup_append] at hnd
      rcases (r.mem_support_iff).mp hm with h | h
      · exact (J.armTargets_subset hs).2 h.symm
      · exact hnd.2.2 J.root (J.mainArm s hs).start_mem_support J.root h rfl
    have hsub_ne : ∀ z ∈ r.support, z ≠ J.root := fun z hz h0 ↦ hroot_r (h0 ▸ hz)
    have hr_edges : ∀ e ∈ r.edges, ∃ a b, J.graph.IsLink e a b ∧ a ∈ r.support ∧
        b ∈ r.support := fun e he ↦ by
      obtain ⟨a, b, hab, p₁, p₂, hr_eq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he
      exact ⟨a, b, hab, hr_eq ▸ by simp [Graph.Walk.support_append],
        hr_eq ▸ by simp [Graph.Walk.support_append, Graph.Walk.support_cons]⟩
    have huD : u ∈ V(J.graph.deleteVerts {J.root}) := hK.isClosedSubgraph.le.vertexSet_mono huK
    have hsK : s ∈ V(K) := by
      let rD : (J.graph.deleteVerts {J.root}).Walk u s :=
        r.reverse.transfer Graph.deleteVerts_le fun e he ↦ by
          rw [Graph.Walk.edges_reverse, List.mem_reverse] at he
          obtain ⟨a, b, hab, ha, hb⟩ := hr_edges e he
          exact ((J.graph.deleteVerts_isLink {J.root}).mpr
            ⟨hab, hsub_ne a ha, hsub_ne b hb⟩).edge_mem
      exact hK.isClosedSubgraph.mem_vertexSet_of_reachable huK (rD.reachable huD)
    have hr_sub : ∀ e ∈ r.edges, e ∈ E((case1Child J hK).graph) := fun e he ↦ by
      obtain ⟨a, b, hab, ha, hb⟩ := hr_edges e he
      have hm : ∀ z (hz : z ∈ r.support), z ∈ insert J.root V(K) := fun z hz ↦ by
        let rD : (J.graph.deleteVerts {J.root}).Walk z u :=
          (r.dropUntil z hz).transfer Graph.deleteVerts_le fun f hf ↦ by
            obtain ⟨a', b', hlk', p₁, p₂, hd_eq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hf
            have hz1 : a' ∈ r.support := r.support_dropUntil_subset_support hz
              (hd_eq.symm ▸ (by simp [Graph.Walk.support_append] :
                a' ∈ (p₁.append (Graph.Walk.cons f hlk' p₂)).support))
            have hz2 : b' ∈ r.support := r.support_dropUntil_subset_support hz
              (hd_eq.symm ▸ (by simp [Graph.Walk.support_append, Graph.Walk.support_cons] :
                b' ∈ (p₁.append (Graph.Walk.cons f hlk' p₂)).support))
            exact ((J.graph.deleteVerts_isLink {J.root}).mpr
              ⟨hlk', hsub_ne a' hz1, hsub_ne b' hz2⟩).edge_mem
        exact mem_insert_of_mem _ (hK.isClosedSubgraph.mem_vertexSet_of_reachable huK
          (rD.reverse.reachable huD))
      rw [case1Child_graph]
      exact ((case1Graph_isLink J K).mpr ⟨hab, hm a ha, hm b hb⟩).edge_mem
    have hs' : s ∈ (case1Child J hK).armTargets := by
      rw [case1Child_armTargets]; exact ⟨hs, hsK⟩
    have hmain := congrArg Graph.Walk.length (case1Child_mainArm_mapLe J hK hs')
    rw [Graph.Walk.length_mapLe, Graph.Walk.length_copy] at hmain
    refine ⟨s, hs', r.transfer (case1Child_le J hK) hr_sub, ?_⟩
    rw [Graph.Walk.length_transfer, hd_eq, hmain]; exact hlen

lemma case1_candValid_mapLe (J : ArmedRootedGraph α β)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
    {oJ : J.graph.Orientation} {oK : (case1Child J hK).graph.Orientation}
    (hrest : oJ.restrict (case1Child_le J hK) = oK) {R g : ℕ} {u : α ⊕ ℕ} (huK : u ∈ V(K))
    {qK : (case1Child J hK).graph.Walk u (case1Child J hK).root}
    (hq : CandValid (case1Child J hK) oK R g u qK) :
    CandValid J oJ R g u ((qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK)) := by
  have hp : ((qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK)).IsPath :=
    (isPath_copy rfl _).mpr ((Graph.Walk.isPath_mapLe (case1Child_le J hK) qK).mpr hq.1)
  have hfo :
      ((qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK)).FollowsOrientation oJ :=
    (followsOrientation_copy rfl _).mpr
      (followsOrientation_mapLe_of_restrict (case1Child_le J hK) hrest hq.2.1)
  have hKord : (case1Child J hK).ordVerts ⊆ J.ordVerts := by
    rw [case1Child_ordVerts]; exact inter_subset_left
  refine ⟨hp, hfo, ?_⟩
  rcases hq.2.2 with ⟨_, _, e₀, y₀, h₀, r, hqr, hy₀, hr_sup⟩ |
      ⟨s, ⟨_, _, hs, r, hqr, hr_p, hr_sup⟩, hI, hW, hF⟩
  · left
    have h₀' : J.graph.IsLink (Sum.inl e₀) y₀ J.root := by
      rw [← case1Child_root J hK]; exact h₀.mono (case1Child_le J hK)
    refine ⟨hp, hfo, e₀, y₀, h₀', r.mapLe (case1Child_le J hK), ?_, hKord hy₀, fun z hz ↦ by
        rw [Graph.Walk.support_mapLe_eq_support] at hz; exact hKord (hr_sup z hz)⟩
    apply Graph.Walk.ext_edges
    have heq := congrArg Graph.Walk.edges hqr
    simp [Graph.Walk.edges_mapLe_eq_edges, Graph.IsLink.edges_toWalk, heq]
  · right
    have hs' : s ∈ J.armTargets := by rw [case1Child_armTargets] at hs; exact hs.1
    have hdu : (case1Child J hK).graph.dist (case1Child J hK).root u = J.graph.dist J.root u := by
      rw [case1Child_root, case1Child_dist J hK
        (by rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ huK)]
    have hds : (case1Child J hK).graph.dist (case1Child J hK).root s = J.graph.dist J.root s := by
      rw [case1Child_root, case1Child_dist J hK ((case1Child J hK).armTargets_subset hs).1]
    refine ⟨s, ⟨hp, hfo, hs', r.mapLe (case1Child_le J hK), ?_,
      (Graph.Walk.isPath_mapLe (case1Child_le J hK) r).mpr hr_p,
      fun z hz ↦ by rw [Graph.Walk.support_mapLe_eq_support] at hz; exact hKord (hr_sup z hz)⟩,
      by simpa [hdu] using hI, by simpa [hds] using hW, by simpa using hF⟩
    rcases hqr with hqr | hqr
    · left; apply Graph.Walk.ext_edges
      have h1 := congrArg Graph.Walk.edges (case1Child_mainArm_mapLe J hK hs)
      have h2 := congrArg Graph.Walk.edges hqr
      simp only [Graph.Walk.edges_copy, Graph.Walk.edges_mapLe_eq_edges,
        Graph.Walk.edges_append, Graph.Walk.edges_reverse] at h1 h2 ⊢
      rw [h2, h1]
    · right; apply Graph.Walk.ext_edges
      have h1 := congrArg Graph.Walk.edges (case1Child_secArm_mapLe J hK hs)
      have h2 := congrArg Graph.Walk.edges hqr
      simp only [Graph.Walk.edges_copy, Graph.Walk.edges_mapLe_eq_edges,
        Graph.Walk.edges_append, Graph.Walk.edges_reverse] at h1 h2 ⊢
      rw [h2, h1]

end Case1Gluing

section Case2Gluing
variable {α β : Type*}

private lemma case2_no_armInteriors (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    J.armInteriors = ∅ ∧ J.armTargets ⊆ {v} := by
  have hat : J.armTargets ⊆ {v} ∧
      ∀ s (hs : s ∈ J.armTargets), (J.mainArm s hs).length = 1 ∧ (J.secArm s hs).length = 1 := by
    have step : ∀ s (hs : s ∈ J.armTargets), s = v ∧ (J.mainArm s hs).length = 1 ∧
        (J.secArm s hs).length = 1 := fun s hs ↦ by
      have hm1 : walkGetVert (J.mainArm s hs) 1 ∈ rootNeighbors J := by
        cases hw : J.mainArm s hs with
        | nil => have := J.mainArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
        | cons e hl _ => exact (mem_rootNeighbors_iff J _).mpr ⟨e, by simpa using hl⟩
      have hs1 : walkGetVert (J.secArm s hs) 1 ∈ rootNeighbors J := by
        cases hw : J.secArm s hs with
        | nil => have := J.secArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
        | cons e hl _ => exact (mem_rootNeighbors_iff J _).mpr ⟨e, by simpa using hl⟩
      have hm_sup : v ∈ (J.mainArm s hs).support := by
        rw [← huniq _ hm1]; cases hw : J.mainArm s hs with
        | nil => have := J.mainArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
        | cons _ _ q => simp [q.start_mem_support]
      have hs_sup : v ∈ (J.secArm s hs).support := by
        rw [← huniq _ hs1]; cases hw : J.secArm s hs with
        | nil => have := J.secArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
        | cons _ _ q => simp [q.start_mem_support]
      have hvs : v = s := by
        rcases Graph.Walk.internallyDisjoint_def.mp (J.arms_internallyDisjoint s hs) v
          hm_sup hs_sup with h | h
        · exact ((rootNeighbors_subset J hv).2 h).elim
        · exact h
      subst hvs
      have hd := dist_eq_one_of_mem_rootNeighbors J hv
      exact ⟨rfl, (J.mainArm_length v hs).trans hd, (J.secArm_length v hs).trans hd⟩
    exact ⟨fun s hs ↦ mem_singleton_iff.mpr (step s hs).1, fun s hs ↦ (step s hs).2⟩
  refine ⟨eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_, hat.1⟩
  obtain ⟨s, hs, hm | hs', hur, hus⟩ := (mem_armInteriors_iff J).mp hu
  · have := arm_len_ge_two_of_interior hm hur hus; have := (hat.2 s hs).1; omega
  · have := arm_len_ge_two_of_interior hs' hur hus; have := (hat.2 s hs).2; omega

/-- Glue an orientation `oC` of `case2Child J hconn hv huniq` with opposite orientations on two
root edges `e₁ : J.root → v` and `e₂ : v → J.root` (`new.tex` line 209). -/
noncomputable def case2_glueOrientation (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {e₁ e₂ : β ⊕ ℕ} (h₁ : J.graph.IsLink e₁ J.root v) (h₂ : J.graph.IsLink e₂ J.root v)
    (oC : (case2Child J hconn hv huniq).graph.Orientation) : J.graph.Orientation := by
  classical
  refine Graph.Orientation.ofHead (fun e ↦
    if he₁ : e.1 = e₁ then ⟨v, h₁.right_mem⟩
    else if he₂ : e.1 = e₂ then ⟨J.root, J.root_mem⟩
    else if heD : e.1 ∈ E((case2Child J hconn hv huniq).graph) then
      ⟨(oC.head ⟨e.1, heD⟩).1,
        (by have hle : (case2Child J hconn hv huniq).graph ≤ J.graph := by
              rw [case2Child_graph]; exact Graph.deleteVerts_le
            exact hle.vertexSet_mono (oC.head ⟨e.1, heD⟩).2)⟩
    else (Graph.Orientation.ofEdgeEnds J.graph).head e) fun e ↦ ?_
  split_ifs with he₁ he₂ heD
  · exact he₁ ▸ h₁.inc_right
  · exact he₂ ▸ h₂.inc_left
  · have hle : (case2Child J hconn hv huniq).graph ≤ J.graph := by
      rw [case2Child_graph]; exact Graph.deleteVerts_le
    exact (oC.head_inc ⟨e.1, heD⟩).mono hle
  · exact (Graph.Orientation.ofEdgeEnds J.graph).head_inc e

lemma case2_glueOrientation_restrict (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {e₁ e₂ : β ⊕ ℕ} (h₁ : J.graph.IsLink e₁ J.root v) (h₂ : J.graph.IsLink e₂ J.root v)
    (oC : (case2Child J hconn hv huniq).graph.Orientation) :
    (case2_glueOrientation J hconn hv huniq h₁ h₂ oC).restrict
      (by rw [case2Child_graph]; exact Graph.deleteVerts_le) = oC := by
  classical
  apply Graph.Orientation.ext_of_head; intro e; apply Subtype.ext
  rw [Graph.Orientation.coe_restrict_head, case2_glueOrientation, Graph.Orientation.ofHead_head]
  have heD : e.1 ∈ E(J.graph.deleteVerts {J.root}) := by
    rw [← case2Child_graph J hconn hv huniq]; exact e.2
  obtain ⟨a, b, hl⟩ := (J.graph.deleteVerts {J.root}).exists_isLink_of_mem_edgeSet heD
  rw [Graph.deleteVerts_isLink, mem_singleton_iff] at hl
  have hne₁ : e.1 ≠ e₁ := fun heq ↦ by
    subst heq; rcases hl.1.eq_and_eq_or_eq_and_eq h₁ with ⟨h0, _⟩ | ⟨_, h0⟩ <;>
      [exact hl.2.1 h0; exact hl.2.2 h0]
  have hne₂ : e.1 ≠ e₂ := fun heq ↦ by
    subst heq; rcases hl.1.eq_and_eq_or_eq_and_eq h₂ with ⟨h0, _⟩ | ⟨_, h0⟩ <;>
      [exact hl.2.1 h0; exact hl.2.2 h0]
  simp [hne₁, hne₂, e.2]

lemma case2_glueOrientation_rootLinks (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {e₁ e₂ : β ⊕ ℕ} (h₁ : J.graph.IsLink e₁ J.root v) (h₂ : J.graph.IsLink e₂ J.root v)
    (hne : e₁ ≠ e₂) (oC : (case2Child J hconn hv huniq).graph.Orientation) :
    h₁.toWalk.FollowsOrientation (case2_glueOrientation J hconn hv huniq h₁ h₂ oC) ∧
    h₂.symm.toWalk.FollowsOrientation (case2_glueOrientation J hconn hv huniq h₁ h₂ oC) := by
  classical
  let oJ := case2_glueOrientation J hconn hv huniq h₁ h₂ oC
  have hh₁ : (oJ.head ⟨e₁, h₁.edge_mem⟩ : α ⊕ ℕ) = v := by
    simp [oJ, case2_glueOrientation]
  have ht₁ : (oJ.tail ⟨e₁, h₁.edge_mem⟩ : α ⊕ ℕ) = J.root := by
    have hlk := oJ.isLink ⟨e₁, h₁.edge_mem⟩; rw [hh₁] at hlk; exact hlk.left_unique h₁
  have hh₂ : (oJ.head ⟨e₂, h₂.edge_mem⟩ : α ⊕ ℕ) = J.root := by
    simp [oJ, case2_glueOrientation, hne.symm]
  have ht₂ : (oJ.tail ⟨e₂, h₂.edge_mem⟩ : α ⊕ ℕ) = v := by
    have hlk := oJ.isLink ⟨e₂, h₂.edge_mem⟩; rw [hh₂] at hlk; exact hlk.left_unique h₂.symm
  rw [Graph.IsLink.followsOrientation_toWalk_iff, Graph.IsLink.followsOrientation_toWalk_iff]
  exact ⟨⟨ht₁, hh₁⟩, ⟨ht₂, hh₂⟩⟩

theorem case2_glueOrientation_isStronglyConnected (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {e₁ e₂ : β ⊕ ℕ} (h₁ : J.graph.IsLink e₁ J.root v) (h₂ : J.graph.IsLink e₂ J.root v)
    (hne : e₁ ≠ e₂) (oC : (case2Child J hconn hv huniq).graph.Orientation)
    (hoC : @Quiver.IsStronglyConnected V((case2Child J hconn hv huniq).graph) ⟨oC.Hom⟩) :
    @Quiver.IsStronglyConnected V(J.graph)
      ⟨(case2_glueOrientation J hconn hv huniq h₁ h₂ oC).Hom⟩ := by
  let oJ := case2_glueOrientation J hconn hv huniq h₁ h₂ oC
  have hrest := case2_glueOrientation_restrict J hconn hv huniq h₁ h₂ oC
  have hlks := case2_glueOrientation_rootLinks J hconn hv huniq h₁ h₂ hne oC
  have hle : (case2Child J hconn hv huniq).graph ≤ J.graph := by
    rw [case2Child_graph]; exact Graph.deleteVerts_le
  have hroot : ∀ u (hu : u ∈ V(J.graph)),
      (∃ p : J.graph.Walk J.root u, p.FollowsOrientation oJ) ∧
      (∃ q : J.graph.Walk u J.root, q.FollowsOrientation oJ) := fun u hu ↦ by
    by_cases hur : u = J.root
    · subst hur; exact ⟨⟨.nil, Graph.Walk.followsOrientation_nil _⟩,
        ⟨.nil, Graph.Walk.followsOrientation_nil _⟩⟩
    · have huC : u ∈ V((case2Child J hconn hv huniq).graph) := by
        rw [case2Child_graph, Graph.vertexSet_deleteVerts]; exact ⟨hu, hur⟩
      obtain ⟨pC⟩ := hoC ⟨(case2Child J hconn hv huniq).root,
        (case2Child J hconn hv huniq).root_mem⟩ ⟨u, huC⟩
      obtain ⟨p', _, _⟩ := Graph.Orientation.edist_le_iff_exists_isPath.mp
        (Graph.Orientation.edist_le_length pC)
      obtain ⟨qC⟩ := hoC ⟨u, huC⟩
        ⟨(case2Child J hconn hv huniq).root, (case2Child J hconn hv huniq).root_mem⟩
      obtain ⟨q', _, _⟩ := Graph.Orientation.edist_le_iff_exists_isPath.mp
        (Graph.Orientation.edist_le_length qC)
      have hp' := (followsOrientation_copy (case2Child_root J hconn hv huniq) rfl).mpr
        (followsOrientation_mapLe_of_restrict hle hrest (oC.followsOrientation_forgetWalk p'))
      have hq' := (followsOrientation_copy rfl (case2Child_root J hconn hv huniq)).mpr
        (followsOrientation_mapLe_of_restrict hle hrest (oC.followsOrientation_forgetWalk q'))
      refine ⟨⟨h₁.toWalk.append ((oC.forgetWalk p').mapLe hle |>.copy (case2Child_root ..) rfl),
          (Graph.Walk.followsOrientation_append ..).mpr ⟨hlks.1, hp'⟩⟩,
        ⟨((oC.forgetWalk q').mapLe hle |>.copy rfl (case2Child_root ..)).append h₂.symm.toWalk,
          (Graph.Walk.followsOrientation_append ..).mpr ⟨hq', hlks.2⟩⟩⟩
  intro a b
  obtain ⟨⟨_, hpa⟩, ⟨_, hqa⟩⟩ := hroot a.1 a.2
  obtain ⟨⟨_, hpb⟩, ⟨_, hqb⟩⟩ := hroot b.1 b.2
  exact (Graph.Orientation.nonempty_arrowWalk_iff oJ a b).mpr
    ⟨_, (Graph.Walk.followsOrientation_append ..).mpr ⟨hqa, hpb⟩⟩

lemma case2_ordVert_isPath_append (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {e₀ : β ⊕ ℕ} (h₀ : J.graph.IsLink e₀ v J.root)
    {u : α ⊕ ℕ} (r : (case2Child J hconn hv huniq).graph.Walk u v) (hr_p : r.IsPath) :
    ((r.mapLe (by rw [case2Child_graph]; exact Graph.deleteVerts_le)).append
      h₀.toWalk).IsPath := by
  have hle : (case2Child J hconn hv huniq).graph ≤ J.graph := by
    rw [case2Child_graph]; exact Graph.deleteVerts_le
  have hroot_r : J.root ∉ (r.mapLe hle).support := fun h ↦ by
    rw [Graph.Walk.support_mapLe_eq_support] at h
    have hr' : J.root ∈ r.reverse.support := by rwa [Graph.Walk.support_reverse, List.mem_reverse]
    have hvm : v ∈ V((case2Child J hconn hv huniq).graph) := by
      rw [case2Child_graph, Graph.vertexSet_deleteVerts]
      exact ⟨(rootNeighbors_subset J hv).1, (rootNeighbors_subset J hv).2⟩
    have hv' := r.reverse.support_subset_vertexSet hvm J.root hr'
    rw [case2Child_graph, Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff] at hv'
    exact hv'.2 rfl
  rw [Graph.Walk.isPath_def, Graph.Walk.support_append, Graph.IsLink.support_toWalk,
    List.tail_cons, List.nodup_append]
  refine ⟨((Graph.Walk.isPath_mapLe hle r).mpr hr_p).support_nodup,
    List.nodup_singleton J.root, fun a ha b hb hab ↦ ?_⟩
  simp only [List.mem_singleton] at hb; subst hb hab; exact hroot_r ha

lemma case2_hasPosGeodesic_iff (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    HasPosGeodesic J u ↔ v ∈ J.armTargets := by
  rw [hasPosGeodesic_iff]; constructor
  · rintro ⟨s, hs, _⟩
    exact ((case2_no_armInteriors J hv huniq).2 hs) ▸ hs
  · intro htar
    obtain ⟨e₁, _, h₁, _, _, hmain⟩ := case2_exists_two_root_links J hv huniq
    have huD : u ∈ V((case2Child J hconn hv huniq).graph) := by
      rw [case2Child_graph, Graph.vertexSet_deleteVerts]
      exact ⟨J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1⟩
    obtain ⟨r, _, hrl⟩ := (case2Child J hconn hv huniq).connected.reachable
      (case2Child J hconn hv huniq).root_mem huD |>.exists_path_of_dist
    have hd := case2Child_dist J hconn hv huniq huD
    have hr_len : r.length = (case2Child J hconn hv huniq).graph.dist v u := by
      simpa [case2Child_root] using hrl
    have hle : (case2Child J hconn hv huniq).graph ≤ J.graph := by
      rw [case2Child_graph]; exact Graph.deleteVerts_le
    let r' := (r.copy (case2Child_root J hconn hv huniq) rfl).mapLe hle
    refine ⟨v, htar, r', ?_⟩
    dsimp only [r']; rw [Graph.Walk.length_mapLe, Graph.Walk.length_copy, hr_len,
      (hmain htar).1, Graph.IsLink.length_toWalk]; omega

lemma case2_restore_return (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {e₁ e₂ : β ⊕ ℕ} (h₁ : J.graph.IsLink e₁ J.root v) (h₂ : J.graph.IsLink e₂ J.root v)
    (hne : e₁ ≠ e₂) (harm : ∀ hs : v ∈ J.armTargets,
      J.mainArm v hs = h₁.toWalk ∧ J.secArm v hs = h₂.toWalk)
    (oC : (case2Child J hconn hv huniq).graph.Orientation) {R g : ℕ}
    (u : α ⊕ ℕ) (hu : u ∈ J.ordVerts)
    (qC : (case2Child J hconn hv huniq).graph.Walk u (case2Child J hconn hv huniq).root)
    (hq_p : qC.IsPath) (hq_fo : qC.FollowsOrientation oC)
    (hq_bd : qC.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1))
    (hq_g : (qC.length : ℤ) ≤ (boundA (R - 1) : ℤ) - g) (hR : 1 ≤ R)
    (hdist : J.graph.dist J.root u ≤ R) :
    let oJ := case2_glueOrientation J hconn hv huniq h₁ h₂ oC
    let q : J.graph.Walk u J.root :=
      ((qC.mapLe (by rw [case2Child_graph]; exact Graph.deleteVerts_le)).copy rfl
        (case2Child_root J hconn hv huniq)).append h₂.symm.toWalk
    CandValid J oJ R g u q ∧ q.length = qC.length + 1 ∧
      q.length ≤ boundI R (J.graph.dist J.root u) ∧ (q.length : ℤ) ≤ (boundF R : ℤ) - g := by
  dsimp only; set oJ := case2_glueOrientation J hconn hv huniq h₁ h₂ oC
  have hle : (case2Child J hconn hv huniq).graph ≤ J.graph := by
    rw [case2Child_graph]; exact Graph.deleteVerts_le
  have hrest := case2_glueOrientation_restrict J hconn hv huniq h₁ h₂ oC
  have hlks := case2_glueOrientation_rootLinks J hconn hv huniq h₁ h₂ hne oC
  have hp : (((qC.mapLe hle).copy rfl (case2Child_root ..)).append h₂.symm.toWalk).IsPath := by
    rw [← mapLe_copy]
    exact case2_ordVert_isPath_append J hconn hv huniq h₂.symm
      (qC.copy rfl (case2Child_root ..)) ((isPath_copy rfl _).mpr hq_p)
  have hfo : (((qC.mapLe hle).copy rfl (case2Child_root ..)).append
      h₂.symm.toWalk).FollowsOrientation oJ :=
    (Graph.Walk.followsOrientation_append ..).mpr
      ⟨(followsOrientation_copy rfl _).mpr (followsOrientation_mapLe_of_restrict hle hrest hq_fo),
       hlks.2⟩
  have hlen : (((qC.mapLe hle).copy rfl (case2Child_root ..)).append h₂.symm.toWalk).length =
      qC.length + 1 := by
    rw [Graph.Walk.length_append, Graph.Walk.length_copy, Graph.Walk.length_mapLe,
      Graph.IsLink.length_toWalk]
  have hz_pos : 1 ≤ J.graph.dist J.root u :=
    (J.connected.reachable J.root_mem (J.ordVerts_subset hu)).pos_dist_of_ne
      (Ne.symm ((mem_ordVerts_iff J).mp hu).2.1)
  have hI : qC.length + 1 ≤ boundI R (J.graph.dist J.root u) :=
    (Nat.add_le_add_right hq_bd 1).trans_eq (boundC_pred_add_one hz_pos hdist)
  have hF : (qC.length : ℤ) + 1 ≤ (boundF R : ℤ) - g := by
    have ha : boundA (R - 1) + 1 = boundF R := (boundA_pred_add_one hR).trans (boundW_one hR)
    omega
  have hr_ord : ∀ z ∈ ((qC.mapLe hle).copy rfl (case2Child_root ..)).support, z ∈ J.ordVerts := by
    intro z hz; rw [Graph.Walk.support_copy, Graph.Walk.support_mapLe_eq_support] at hz
    have hz' : z ∈ qC.reverse.support := by rwa [Graph.Walk.support_reverse, List.mem_reverse]
    have hzD := qC.reverse.support_subset_vertexSet (case2Child J hconn hv huniq).root_mem z hz'
    rw [case2Child_graph, Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff] at hzD
    exact (mem_ordVerts_iff J).mpr ⟨hzD.1, hzD.2, fun h ↦ by
      rw [(case2_no_armInteriors J hv huniq).1] at h; exact h⟩
  refine ⟨⟨hp, hfo, ?_⟩, hlen, hlen ▸ hI, hlen ▸ hF⟩
  by_cases htar : v ∈ J.armTargets
  · right
    have hsec : h₂.symm.toWalk = (J.secArm v htar).reverse := by
      rw [(harm htar).2, Graph.IsLink.reverse_toWalk]
    have hW : qC.length + 1 ≤ boundW R (J.graph.dist J.root v) := by
      rw [dist_eq_one_of_mem_rootNeighbors J hv, boundW_one hR]; omega
    refine ⟨v, ⟨hp, hfo, htar, (qC.mapLe hle).copy rfl (case2Child_root ..),
      Or.inr (by rw [hsec]), (isPath_copy rfl _).mpr
        ((Graph.Walk.isPath_mapLe hle qC).mpr hq_p), hr_ord⟩,
      hlen ▸ hI, hlen ▸ hW, hlen ▸ hF⟩
  · left
    have he_ord : e₂ ∈ J.ordEdges := (mem_ordEdges_iff J).mpr ⟨h₂.edge_mem, fun hm ↦ by
      obtain ⟨s, hs, _⟩ := (mem_armEdges_iff J).mp hm
      exact htar (((case2_no_armInteriors J hv huniq).2 hs) ▸ hs)⟩
    obtain ⟨e₀, rfl⟩ := J.ordEdges_eq_inl he_ord
    have hv_ord : v ∈ J.ordVerts := (mem_ordVerts_iff J).mpr
      ⟨(rootNeighbors_subset J hv).1, (rootNeighbors_subset J hv).2,
        (case2_no_armInteriors J hv huniq).1 ▸ notMem_empty v⟩
    exact ⟨hp, hfo, e₀, v, h₂.symm, (qC.mapLe hle).copy rfl (case2Child_root ..), rfl, hv_ord,
      hr_ord⟩

lemma case2_restore_input (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {e₁ e₂ : β ⊕ ℕ} (h₁ : J.graph.IsLink e₁ J.root v) (h₂ : J.graph.IsLink e₂ J.root v)
    (hne : e₁ ≠ e₂)
    (oC : (case2Child J hconn hv huniq).graph.Orientation) {R g : ℕ}
    (u : α ⊕ ℕ) (hu : u ∈ J.ordVerts)
    (pC : (case2Child J hconn hv huniq).graph.Walk (case2Child J hconn hv huniq).root u)
    (hp_p : pC.IsPath) (hp_fo : pC.FollowsOrientation oC)
    (hp_bd : pC.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1))
    (hp_g : (pC.length : ℤ) ≤ (boundA (R - 1) : ℤ) - g) (hR : 1 ≤ R)
    (hdist : J.graph.dist J.root u ≤ R) :
    let oJ := case2_glueOrientation J hconn hv huniq h₁ h₂ oC
    let p : J.graph.Walk J.root u :=
      h₁.toWalk.append ((pC.mapLe (by rw [case2Child_graph]; exact Graph.deleteVerts_le)).copy
        (case2Child_root J hconn hv huniq) rfl)
    p.IsPath ∧ p.FollowsOrientation oJ ∧ p.length = pC.length + 1 ∧
      p.length ≤ boundI R (J.graph.dist J.root u) ∧ (p.length : ℤ) ≤ (boundF R : ℤ) - g := by
  dsimp only
  have hle : (case2Child J hconn hv huniq).graph ≤ J.graph := by
    rw [case2Child_graph]; exact Graph.deleteVerts_le
  have hrest := case2_glueOrientation_restrict J hconn hv huniq h₁ h₂ oC
  have hlks := case2_glueOrientation_rootLinks J hconn hv huniq h₁ h₂ hne oC
  have hp : (h₁.toWalk.append ((pC.mapLe hle).copy (case2Child_root ..) rfl)).IsPath := by
    rw [← Graph.Walk.isPath_reverse, Graph.Walk.reverse_append, Graph.IsLink.reverse_toWalk,
      Graph.Walk.reverse_copy, Graph.Walk.reverse_mapLe, ← mapLe_copy]
    exact case2_ordVert_isPath_append J hconn hv huniq h₁.symm
      (pC.reverse.copy rfl (case2Child_root ..))
      ((isPath_copy rfl _).mpr ((Graph.Walk.isPath_reverse pC).mpr hp_p))
  have hfo : (h₁.toWalk.append ((pC.mapLe hle).copy
      (case2Child_root ..) rfl)).FollowsOrientation
      (case2_glueOrientation J hconn hv huniq h₁ h₂ oC) :=
    (Graph.Walk.followsOrientation_append ..).mpr
      ⟨hlks.1, (followsOrientation_copy _ rfl).mpr
        (followsOrientation_mapLe_of_restrict hle hrest hp_fo)⟩
  have hlen : (h₁.toWalk.append ((pC.mapLe hle).copy (case2Child_root ..) rfl)).length =
      pC.length + 1 := by
    rw [Graph.Walk.length_append, Graph.IsLink.length_toWalk, Graph.Walk.length_copy,
      Graph.Walk.length_mapLe, Nat.add_comm]
  have hz_pos : 1 ≤ J.graph.dist J.root u :=
    (J.connected.reachable J.root_mem (J.ordVerts_subset hu)).pos_dist_of_ne
      (Ne.symm ((mem_ordVerts_iff J).mp hu).2.1)
  have hI : pC.length + 1 ≤ boundI R (J.graph.dist J.root u) :=
    (Nat.add_le_add_right hp_bd 1).trans_eq (boundC_pred_add_one hz_pos hdist)
  have hF : (pC.length : ℤ) + 1 ≤ (boundF R : ℤ) - g := by
    have ha : boundA (R - 1) + 1 = boundF R := (boundA_pred_add_one hR).trans (boundW_one hR)
    omega
  exact ⟨hp, hfo, hlen, hlen ▸ hI, hlen ▸ hF⟩

end Case2Gluing

end Papers.arxiv_2610_09648
