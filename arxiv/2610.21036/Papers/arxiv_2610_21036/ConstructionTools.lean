module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.MatchingTools

/-!
# Shared Construction Helpers for Complete-Graph Colorings (`arXiv:2610.21036`)

Common involution-matching builders, edge-partition colorings, and palette-saturation lemmas used
across Constructions I, II, and III (Section 3.3 of `arXiv:2610.21036`), formalized under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2610_21036

open Set
open SimpleGraph (completeGraph)

section ConstructionTools

/-- Simple graph whose edges are `{u, σ u}` for an involution `σ` with `σ u ≠ u`. -/
def graphOfInvol {V : Type*} (σ : V → V) (hσ : Function.Involutive σ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ σ u = v
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [← h, hσ _]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `graphOfInvol`. -/
theorem graphOfInvol_def {V : Type*} (σ : V → V) (hσ : Function.Involutive σ) :
    graphOfInvol σ hσ =
      { Adj := fun u v ↦ u ≠ v ∧ σ u = v
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [← h, hσ _]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

/-- Adjacency characterization for `graphOfInvol`. -/
@[simp]
theorem graphOfInvol_adj {V : Type*} {σ : V → V} {hσ : Function.Involutive σ} {u v : V} :
    (graphOfInvol σ hσ).Adj u v ↔ u ≠ v ∧ σ u = v := Iff.rfl

/-- Every vertex has degree at most `1` in `graphOfInvol σ hσ`. -/
theorem graphOfInvol_match {V : Type*} (σ : V → V) (hσ : Function.Involutive σ)
    {u v₁ v₂ : V} (h₁ : (graphOfInvol σ hσ).Adj u v₁) (h₂ : (graphOfInvol σ hσ).Adj u v₂) :
    v₁ = v₂ :=
  (graphOfInvol_adj.mp h₁).2.symm.trans (graphOfInvol_adj.mp h₂).2

/-- Pushforward of `graphOfInvol σ hσ` along an injection `ι : D ↪ W`. -/
def liftGraphOfInvol {D W : Type*} (ι : D ↪ W) (σ : D → D) (hσ : Function.Involutive σ) :
    SimpleGraph W where
  Adj u v := ∃ d, ι d = u ∧ σ d ≠ d ∧ ι (σ d) = v
  symm := ⟨fun _ _ ⟨d, h1, hne, h2⟩ ↦
    ⟨σ d, h2, fun h ↦ hne (by simpa [hσ d] using h.symm), h1 ▸ congrArg ι (hσ d)⟩⟩
  loopless := ⟨fun _ ⟨d, h1, hne, h2⟩ ↦ hne (ι.injective (h2.trans h1.symm))⟩

/-- Definitional unfolding of `liftGraphOfInvol`. -/
theorem liftGraphOfInvol_def {D W : Type*} (ι : D ↪ W) (σ : D → D)
    (hσ : Function.Involutive σ) :
    liftGraphOfInvol ι σ hσ =
      { Adj := fun u v ↦ ∃ d, ι d = u ∧ σ d ≠ d ∧ ι (σ d) = v
        symm := ⟨fun _ _ ⟨d, h1, hne, h2⟩ ↦
          ⟨σ d, h2, fun h ↦ hne (by simpa [hσ d] using h.symm), h1 ▸ congrArg ι (hσ d)⟩⟩
        loopless := ⟨fun _ ⟨d, h1, hne, h2⟩ ↦ hne (ι.injective (h2.trans h1.symm))⟩ } := by
  rfl

/-- Adjacency characterization for `liftGraphOfInvol`. -/
@[simp]
theorem liftGraphOfInvol_adj {D W : Type*} (ι : D ↪ W) (σ : D → D)
    (hσ : Function.Involutive σ) (u v : W) :
    (liftGraphOfInvol ι σ hσ).Adj u v ↔ ∃ d, ι d = u ∧ σ d ≠ d ∧ ι (σ d) = v :=
  Iff.rfl

/-- Every vertex has degree at most `1` in `liftGraphOfInvol ι σ hσ`. -/
theorem liftGraphOfInvol_match {D W : Type*} (ι : D ↪ W) (σ : D → D)
    (hσ : Function.Involutive σ) {u v₁ v₂ : W}
    (h₁ : (liftGraphOfInvol ι σ hσ).Adj u v₁) (h₂ : (liftGraphOfInvol ι σ hσ).Adj u v₂) :
    v₁ = v₂ := by
  rw [liftGraphOfInvol_adj] at h₁ h₂
  obtain ⟨d₁, rfl, _, rfl⟩ := h₁
  obtain ⟨d₂, hd, _, rfl⟩ := h₂
  rw [ι.injective hd]

/-- Adjacency characterization at an embedded vertex `ι d`. -/
theorem liftGraphOfInvol_adj_img {D W : Type*} (ι : D ↪ W) (σ : D → D)
    (hσ : Function.Involutive σ) (d : D) (v : W) :
    (liftGraphOfInvol ι σ hσ).Adj (ι d) v ↔ σ d ≠ d ∧ ι (σ d) = v := by
  rw [liftGraphOfInvol_adj]
  exact ⟨fun ⟨d', hd', hne, hv⟩ ↦ by cases ι.injective hd'; exact ⟨hne, hv⟩,
    fun ⟨hne, hv⟩ ↦ ⟨d, rfl, hne, hv⟩⟩

/-- Covering witness in `liftGraphOfInvol` from `σ d₁ = d₂` with `d₁ ≠ d₂`. -/
theorem liftGraphOfInvol_cov {D W : Type*} (ι : D ↪ W) {σ : D → D}
    (hσ : Function.Involutive σ) {d₁ d₂ : D} (hne : d₁ ≠ d₂) (h : σ d₁ = d₂) :
    (liftGraphOfInvol ι σ hσ).Adj (ι d₁) (ι d₂) :=
  (liftGraphOfInvol_adj_img ι σ hσ d₁ (ι d₂)).mpr ⟨h ▸ hne.symm, congrArg ι h⟩

/-- Disjointness helper for a family of `liftGraphOfInvol` matchings. -/
theorem liftGraphOfInvol_disj {D W C : Type*} (ι : D ↪ W) (σ : C → D → D)
    (hσ : ∀ t, Function.Involutive (σ t))
    (hdisj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σ t₁ d₁ = d₂ → σ t₂ d₁ = d₂ → t₁ = t₂)
    {t₁ t₂ : C} {p q : W}
    (h₁ : (liftGraphOfInvol ι (σ t₁) (hσ t₁)).Adj p q)
    (h₂ : (liftGraphOfInvol ι (σ t₂) (hσ t₂)).Adj p q) : t₁ = t₂ := by
  rw [liftGraphOfInvol_adj] at h₁ h₂
  obtain ⟨d₁, hd1, hne1, hd1'⟩ := h₁
  obtain ⟨d₂, hd2, _, hd2'⟩ := h₂
  cases ι.injective (hd2.trans hd1.symm)
  exact hdisj _ _ d₁ (σ t₁ d₁) (fun h ↦ hne1 h.symm) rfl (ι.injective (hd2'.trans hd1'.symm))

/-- Edge labeling of `completeGraph V` induced by a partition `M : C → SimpleGraph V` of its
edges. -/
noncomputable def coloringOfPartition {V C : Type*} (M : C → SimpleGraph V)
    (hdisj : ∀ γ₁ γ₂ u v, (M γ₁).Adj u v → (M γ₂).Adj u v → γ₁ = γ₂)
    (hcov : ∀ u v : V, u ≠ v → ∃ γ : C, (M γ).Adj u v) :
    (completeGraph V).EdgeLabeling C :=
  SimpleGraph.EdgeLabeling.mk (fun u v hne ↦ Classical.choose (hcov u v hne))
    (fun u v hne ↦ hdisj _ _ u v (Classical.choose_spec (hcov v u hne.symm)).symm
      (Classical.choose_spec (hcov u v hne)))

/-- Color lookup characterization for `coloringOfPartition`. -/
theorem coloringOfPartition_get_iff {V C : Type*} (M : C → SimpleGraph V)
    (hdisj : ∀ γ₁ γ₂ u v, (M γ₁).Adj u v → (M γ₂).Adj u v → γ₁ = γ₂)
    (hcov : ∀ u v : V, u ≠ v → ∃ γ : C, (M γ).Adj u v)
    {u v : V} (huv : u ≠ v) (γ : C) :
    (coloringOfPartition M hdisj hcov).get u v huv = γ ↔ (M γ).Adj u v := by
  have hspec : (M ((coloringOfPartition M hdisj hcov).get u v huv)).Adj u v := by
    rw [coloringOfPartition, SimpleGraph.EdgeLabeling.get_mk]
    exact Classical.choose_spec (hcov u v huv)
  exact ⟨fun h ↦ h ▸ hspec, fun h ↦ hdisj _ _ u v hspec h⟩

/-- Properness of `coloringOfPartition` when each `M γ` is a matching. -/
theorem coloringOfPartition_isProper {V C : Type*} (M : C → SimpleGraph V)
    (hmatch : ∀ γ u v₁ v₂, (M γ).Adj u v₁ → (M γ).Adj u v₂ → v₁ = v₂)
    (hdisj : ∀ γ₁ γ₂ u v, (M γ₁).Adj u v → (M γ₂).Adj u v → γ₁ = γ₂)
    (hcov : ∀ u v : V, u ≠ v → ∃ γ : C, (M γ).Adj u v) :
    (completeGraph V).IsProperEdgeColoring (coloringOfPartition M hdisj hcov) := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  intro u v₁ v₂ h₁ h₂ hcol
  exact hmatch _ u v₁ v₂ ((coloringOfPartition_get_iff M hdisj hcov h₁ _).mp rfl)
    ((coloringOfPartition_get_iff M hdisj hcov h₂ _).mp hcol.symm)

/-- Vertex palette characterization for `coloringOfPartition`. -/
theorem coloringOfPartition_mem_incidentColorSet_iff {V C : Type*} (M : C → SimpleGraph V)
    (hdisj : ∀ γ₁ γ₂ u v, (M γ₁).Adj u v → (M γ₂).Adj u v → γ₁ = γ₂)
    (hcov : ∀ u v : V, u ≠ v → ∃ γ : C, (M γ).Adj u v) (u : V) (γ : C) :
    γ ∈ (coloringOfPartition M hdisj hcov).incidentColorSet u ↔ ∃ v : V, (M γ).Adj u v := by
  simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, SimpleGraph.top_adj]
  exact ⟨fun ⟨v, huv, hget⟩ ↦ ⟨v, (coloringOfPartition_get_iff M hdisj hcov huv γ).mp hget⟩,
    fun ⟨v, hadj⟩ ↦ ⟨v, hadj.ne, (coloringOfPartition_get_iff M hdisj hcov hadj.ne γ).mpr hadj⟩⟩

private lemma card_incidentColorSet_filter {V C : Type*} [Fintype V]
    [Fintype C] {φ : (completeGraph V).EdgeLabeling C}
    (hφ : (completeGraph V).IsProperEdgeColoring φ) (u : V)
    [DecidablePred fun γ : C ↦ γ ∈ φ.incidentColorSet u] :
    (Finset.univ.filter fun γ : C ↦ γ ∈ φ.incidentColorSet u).card = Fintype.card V - 1 := by
  classical
  let g : {w : V // w ∈ Finset.univ.erase u} → C :=
    fun w ↦ φ.get u w.1 (Finset.mem_erase.mp w.2).1.symm
  have hginj : Function.Injective g := fun w₁ w₂ hcol ↦ Subtype.ext <|
    (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφ) u w₁.1 w₂.1 _ _ hcol
  have himg : (Finset.univ.erase u).attach.image g =
      Finset.univ.filter fun γ : C ↦ γ ∈ φ.incidentColorSet u := by
    ext γ
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_erase,
      Finset.mem_univ, and_true, Finset.mem_filter,
      SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, SimpleGraph.top_adj]
    exact ⟨fun ⟨w, hwu, h⟩ ↦ ⟨w, hwu.symm, h⟩, fun ⟨w, huw, h⟩ ↦ ⟨w, huw.symm, h⟩⟩
  rw [← himg, Finset.card_image_of_injective _ hginj, Finset.card_attach,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

/-- Cardinality-counting form of the complementary palette condition for `completeGraph V`:
in a proper `(2 * |V| - 3)`-edge-coloring, any `(|V| - 2)`-element subset `pal` disjoint from
`Φ(u)` and contained in `Φ(t)` forces `Φ(t) \ {φ(ut)} = C \ Φ(u)`. -/
theorem palette_diff_eq_of_card {V C : Type*} [Fintype V] [Fintype C]
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsProperEdgeColoring φ)
    {u t : V} (hut : u ≠ t) (pal : Finset C)
    (hC : Fintype.card C = 2 * Fintype.card V - 3) (hV : 2 ≤ Fintype.card V)
    (hpal : pal.card = Fintype.card V - 2)
    (hmiss : ∀ γ ∈ pal, γ ∉ φ.incidentColorSet u)
    (hhit : ∀ γ ∈ pal, γ ∈ φ.incidentColorSet t) :
    φ.incidentColorSet t \ {φ.get u t hut} = Set.univ \ φ.incidentColorSet u := by
  classical
  let incU : Finset C := Finset.univ.filter fun γ ↦ γ ∈ φ.incidentColorSet u
  let incT : Finset C := Finset.univ.filter fun γ ↦ γ ∈ φ.incidentColorSet t
  have hincU : incU.card = Fintype.card V - 1 := card_incidentColorSet_filter hφ u
  have hincT : incT.card = Fintype.card V - 1 := card_incidentColorSet_filter hφ t
  have hcomp_eq : pal = Finset.univ \ incU := Finset.eq_of_subset_of_card_le
    (fun γ hγ ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦
      hmiss γ hγ (Finset.mem_filter.mp hm).2⟩)
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hC, hincU, hpal]
        omega)
  have hgetT : φ.get u t hut ∈ incT := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, u, hut.symm, SimpleGraph.EdgeLabeling.get_comm u t hut.symm⟩
  have hhit_eq : pal = incT.erase (φ.get u t hut) := Finset.eq_of_subset_of_card_le
    (fun γ hγ ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hmiss _ hγ ⟨t, hut, heq.symm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit γ hγ⟩⟩)
    (by rw [Finset.card_erase_of_mem hgetT, hincT, hpal]; omega)
  ext γ
  constructor
  · rintro ⟨hγT, hγne⟩
    have hm : γ ∈ Finset.univ \ incU := by
      rw [← hcomp_eq, hhit_eq, Finset.mem_erase, Finset.mem_filter]
      exact ⟨hγne, Finset.mem_univ _, hγT⟩
    exact ⟨Set.mem_univ _,
      fun h ↦ (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  · rintro ⟨_, hγU⟩
    have hm : γ ∈ incT.erase (φ.get u t hut) := by
      rw [← hhit_eq, hcomp_eq, Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun ⟨_, h⟩ ↦ hγU h⟩
    rw [Finset.mem_erase, Finset.mem_filter] at hm
    exact ⟨hm.2.2, hm.1⟩

end ConstructionTools

end Papers.arxiv_2610_21036
