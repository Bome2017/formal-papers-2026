module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Ramani, "Cographs and Minimum
   Diamond-Generating Edge Sets in Boolean Lattices", arXiv:2607.19048,
   https://arxiv.org/abs/2607.19048. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19048.CoverEdge

/-!
# Direction Support, Minimum-Size Stars, Symmetry Lemma, and Graph Neighborhood Seeds

This module establishes the minimum-cardinality characterization and graph encoding of
diamond-generating cover-edge sets in $\mathcal{B}_X$ (`arXiv:2607.19048v1`), together with
Boolean face embeddings and induced-subgraph inheritance:

1. **Direction support and minimum size**:
   - `BooleanLattice.dir_ne_of_mem_diamondClosure`: diamond closure cannot introduce a coordinate
     direction absent from the seed set.
   - `BooleanLattice.card_le_ncard_of_isDiamondGenerating`: every finite diamond-generating set
     has cardinality at least `Nat.card X`.
   - `BooleanLattice.botStar`, `BooleanLattice.topStar`,
     `BooleanLattice.isDiamondGenerating_botStar`, `BooleanLattice.isDiamondGenerating_topStar`,
     and `BooleanLattice.minSize_classification`.
   - `BooleanLattice.IsMinDiamondGenerating` and its characterization on finite types
     `BooleanLattice.isMinDiamondGenerating_iff_isDiamondGenerating_and_ncard_eq`.
2. **Complement duality and symmetry lemma**:
   - `BooleanLattice.CoverEdge.compl` and `BooleanLattice.Diamond.compl`, preserving diamond
     generation (`BooleanLattice.isDiamondGenerating_image_compl`).
   - `BooleanLattice.bijOn_dir_of_isDiamondGenerating_of_ncard_eq` and
     `BooleanLattice.mem_base_iff_mem_base_of_isDiamondGenerating_of_ncard_eq`.
3. **Graph neighborhood seeds, graph encoding, faces, and induced subgraphs**:
   - `SimpleGraph.neighborCoverEdge` and `SimpleGraph.diamondSeed` defining
     $S_G = \{e_v(N_G(v)) : v \in X\}$, with `SimpleGraph.diamondSeed_injective`,
     `SimpleGraph.existsUnique_simpleGraph_diamondSeed_eq`, `SimpleGraph.diamondSeed_bot`,
     `SimpleGraph.diamondSeed_top`, and complement duality
     `SimpleGraph.isDiamondGenerating_diamondSeed_compl`.
   - `BooleanLattice.liftBotFace` and `BooleanLattice.liftTopFace` embedding $\mathcal{B}_Y$
     into the bottom and top faces $F_Y^0, F_Y^1$ of $\mathcal{B}_X$, preserving diamond
     closure.
   - `SimpleGraph.coordProj_diamondSeed` and
     `BooleanLattice.IsDiamondGenerating.diamondSeed_induce`.

## Main declarations

* `BooleanLattice.dir_ne_of_mem_diamondClosure`,
  `BooleanLattice.card_le_ncard_of_isDiamondGenerating`,
  `BooleanLattice.minSize_classification`, `BooleanLattice.IsMinDiamondGenerating`
* `BooleanLattice.botStar`, `BooleanLattice.topStar`,
  `BooleanLattice.isDiamondGenerating_botStar`, `BooleanLattice.isDiamondGenerating_topStar`
* `BooleanLattice.bijOn_dir_of_isDiamondGenerating_of_ncard_eq`,
  `BooleanLattice.mem_base_iff_mem_base_of_isDiamondGenerating_of_ncard_eq`
* `SimpleGraph.neighborCoverEdge`, `SimpleGraph.diamondSeed`,
  `SimpleGraph.diamondSeed_injective`, `SimpleGraph.existsUnique_simpleGraph_diamondSeed_eq`,
  `SimpleGraph.isDiamondGenerating_diamondSeed_compl`,
  `SimpleGraph.coordProj_diamondSeed`, `BooleanLattice.IsDiamondGenerating.diamondSeed_induce`
* `BooleanLattice.liftBotFace`, `BooleanLattice.liftTopFace`,
  `BooleanLattice.liftBotFace_image_diamondClosure_subset`,
  `BooleanLattice.liftTopFace_image_diamondClosure_subset`

## Source correspondence

Formalizes Section 3 and Section 6 plus Boolean face infrastructure for
Section 5 of `arXiv:2607.19048v1` (`diamond_arxiv_v1.tex`):
* : `BooleanLattice.dir_ne_of_mem_diamondClosure`,
  `BooleanLattice.exists_dir_eq_of_mem_diamondClosure`,
  `BooleanLattice.exists_dir_eq_of_isDiamondGenerating`.
* : `BooleanLattice.botStar`, `BooleanLattice.topStar`,
  `BooleanLattice.card_le_ncard_of_isDiamondGenerating`,
  `BooleanLattice.isDiamondGenerating_botStar`, `BooleanLattice.isDiamondGenerating_topStar`,
  `BooleanLattice.minSize_classification`, `BooleanLattice.IsMinDiamondGenerating`,
  `BooleanLattice.isMinDiamondGenerating_iff_isDiamondGenerating_and_ncard_eq`.
* : `BooleanLattice.bijOn_dir_of_isDiamondGenerating_of_ncard_eq`,
  `BooleanLattice.mem_base_iff_mem_base_of_isDiamondGenerating_of_ncard_eq`.
* : `SimpleGraph.neighborCoverEdge`, `SimpleGraph.diamondSeed`,
  `SimpleGraph.diamondSeed_injective`, `SimpleGraph.existsUnique_simpleGraph_diamondSeed_eq`.
* : `SimpleGraph.diamondSeed_bot`, `SimpleGraph.diamondSeed_top`.
* : `SimpleGraph.coordProj_diamondSeed`,
  `BooleanLattice.IsDiamondGenerating.diamondSeed_induce`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set

namespace BooleanLattice

/-! ### Direction support -/

section Directions

variable {X : Type*}

/-- One diamond completion step cannot introduce a coordinate direction absent from `S`. -/
theorem dir_ne_of_mem_diamondClosureStep {S : Set (CoverEdge X)} {i : X}
    (hno : ∀ e ∈ S, e.dir ≠ i) {e : CoverEdge X} (he : e ∈ diamondClosureStep S) :
    e.dir ≠ i := by
  rcases he with heS | ⟨d, htrig, hed⟩
  · exact hno e heS
  · intro heq
    rcases d.dir_eq_fst_or_snd hed with hfst | hsnd
    · have hdi : d.fst = i := hfst.symm.trans heq
      rcases htrig with hL | hU
      · exact hno d.lowerFst (hL d.lowerFst_mem_lowerHalf) hdi
      · exact hno d.upperFst (hU d.upperFst_mem_upperHalf) hdi
    · have hdi : d.snd = i := hsnd.symm.trans heq
      rcases htrig with hL | hU
      · exact hno d.lowerSnd (hL d.lowerSnd_mem_lowerHalf) hdi
      · exact hno d.upperSnd (hU d.upperSnd_mem_upperHalf) hdi

/-- Iterated diamond completion rounds preserve the absence of direction `i`. -/
theorem dir_ne_of_mem_diamondClosureRound {S : Set (CoverEdge X)} {i : X}
    (hno : ∀ e ∈ S, e.dir ≠ i) :
    ∀ t : ℕ, ∀ {e : CoverEdge X}, e ∈ diamondClosureRound t S → e.dir ≠ i
  | 0, _, he => hno _ he
  | t + 1, _, he =>
    dir_ne_of_mem_diamondClosureStep (fun _ h ↦ dir_ne_of_mem_diamondClosureRound hno t h) he

/-- **Direction support lemma**: if no edge of `S` has direction `i`,
then no edge of $\mathrm{cl}_{\diamond, X}(S)$ has direction `i`. -/
theorem dir_ne_of_mem_diamondClosure {S : Set (CoverEdge X)} {i : X}
    (hno : ∀ e ∈ S, e.dir ≠ i) {e : CoverEdge X} (he : e ∈ diamondClosure S) :
    e.dir ≠ i := by
  obtain ⟨t, ht⟩ := mem_diamondClosure_iff.mp he
  exact dir_ne_of_mem_diamondClosureRound hno t ht

/-- Any cover edge in $\mathrm{cl}_{\diamond, X}(S)$ shares its direction with some edge in `S`. -/
theorem exists_dir_eq_of_mem_diamondClosure {S : Set (CoverEdge X)} {e : CoverEdge X}
    (he : e ∈ diamondClosure S) : ∃ s ∈ S, s.dir = e.dir := by
  by_contra hno
  push Not at hno
  exact dir_ne_of_mem_diamondClosure hno he rfl

/-- Every diamond-generating set of cover edges contains at least one edge in every direction. -/
theorem exists_dir_eq_of_isDiamondGenerating {S : Set (CoverEdge X)}
    (hS : IsDiamondGenerating S) (i : X) : ∃ e ∈ S, e.dir = i := by
  have hi : (⟨∅, i, notMem_empty i⟩ : CoverEdge X) ∈ diamondClosure S := by
    rw [isDiamondGenerating_iff.mp hS]
    exact mem_univ _
  exact exists_dir_eq_of_mem_diamondClosure hi

/-- The direction map maps every diamond-generating set `S` onto `Set.univ : Set X`. -/
theorem image_dir_eq_univ_of_isDiamondGenerating {S : Set (CoverEdge X)}
    (hS : IsDiamondGenerating S) : CoverEdge.dir '' S = Set.univ :=
  eq_univ_of_forall fun i ↦ exists_dir_eq_of_isDiamondGenerating hS i

/-- Every diamond-generating set of cover edges on a finite type `X` has cardinality at least
`Nat.card X`. -/
theorem card_le_ncard_of_isDiamondGenerating [Finite X] {S : Set (CoverEdge X)}
    (hS : IsDiamondGenerating S) : Nat.card X ≤ S.ncard := by
  rw [← Set.ncard_univ X, ← image_dir_eq_univ_of_isDiamondGenerating hS]
  exact Set.ncard_image_le (Set.toFinite S)

end Directions

/-! ### Complement involution, stars, and minimum-size characterization -/

section StarsAndMinSize

variable {X : Type*}

/-- Complement involution on cover edges: sends $e_i(A) : A \to A \cup \{i\}$ to
$e_i((A \cup \{i\})^c) : (A \cup \{i\})^c \to A^c$. -/
def CoverEdge.compl (e : CoverEdge X) : CoverEdge X where
  base := (e.target)ᶜ
  dir := e.dir
  notMem := fun h ↦ h e.dir_mem_target

@[simp] theorem CoverEdge.compl_base (e : CoverEdge X) : e.compl.base = (e.target)ᶜ := rfl
@[simp] theorem CoverEdge.compl_dir (e : CoverEdge X) : e.compl.dir = e.dir := rfl

@[simp]
theorem CoverEdge.compl_target (e : CoverEdge X) : e.compl.target = (e.base)ᶜ := by
  ext x
  simp only [target, compl_base, compl_dir, mem_insert_iff, mem_compl_iff, not_or]
  constructor
  · rintro (rfl | ⟨_, hnx⟩)
    · exact e.notMem
    · exact hnx
  · intro hnx
    by_cases hx : x = e.dir
    · exact Or.inl hx
    · exact Or.inr ⟨hx, hnx⟩

@[simp]
theorem CoverEdge.compl_compl (e : CoverEdge X) : e.compl.compl = e :=
  CoverEdge.ext (by simp) rfl

/-- Complementation on cover edges is injective. -/
theorem CoverEdge.compl_injective : Injective (CoverEdge.compl (X := X)) :=
  fun _ _ h ↦ by simpa only [CoverEdge.compl_compl] using congrArg CoverEdge.compl h

/-- Complementation on cover edges is surjective. -/
theorem CoverEdge.compl_surjective : Surjective (CoverEdge.compl (X := X)) :=
  fun e ↦ ⟨e.compl, e.compl_compl⟩

/-- Complementation on cover edges is bijective. -/
theorem CoverEdge.compl_bijective : Bijective (CoverEdge.compl (X := X)) :=
  ⟨CoverEdge.compl_injective, CoverEdge.compl_surjective⟩

/-- Complementation on diamond faces, mapping lower halves to upper halves and vice versa. -/
def Diamond.compl (d : Diamond X) : Diamond X where
  base := (insert d.fst (insert d.snd d.base))ᶜ
  fst := d.fst
  snd := d.snd
  fst_notMem := not_not.mpr (mem_insert _ _)
  snd_notMem := not_not.mpr (Or.inr (mem_insert _ _))
  ne := d.ne

/-- Complementing the upper first edge of `d` yields the lower first edge of `d.compl`. -/
theorem Diamond.upperFst_compl (d : Diamond X) : d.upperFst.compl = d.compl.lowerFst :=
  CoverEdge.ext rfl rfl

/-- Complementing the upper second edge of `d` yields the lower second edge of `d.compl`. -/
theorem Diamond.upperSnd_compl (d : Diamond X) : d.upperSnd.compl = d.compl.lowerSnd := by
  refine CoverEdge.ext ?_ rfl
  simp only [CoverEdge.compl_base, CoverEdge.target_def, upperSnd_base, upperSnd_dir,
    lowerSnd_base, Diamond.compl]
  rw [insert_comm d.snd d.fst]

/-- Complementing the lower first edge of `d` yields the upper first edge of `d.compl`. -/
theorem Diamond.lowerFst_compl (d : Diamond X) : d.lowerFst.compl = d.compl.upperFst := by
  refine CoverEdge.ext ?_ rfl
  ext x
  simp only [CoverEdge.compl_base, CoverEdge.target_def, lowerFst_base, lowerFst_dir,
    upperFst_base, Diamond.compl, mem_compl_iff, mem_insert_iff, not_or]
  constructor
  · rintro ⟨hx1, hxbase⟩
    by_cases hx2 : x = d.snd
    · exact Or.inl hx2
    · exact Or.inr ⟨hx1, hx2, hxbase⟩
  · rintro (rfl | ⟨hx1, _, hxbase⟩)
    · exact ⟨d.ne.symm, d.snd_notMem⟩
    · exact ⟨hx1, hxbase⟩

/-- Complementing the lower second edge of `d` yields the upper second edge of `d.compl`. -/
theorem Diamond.lowerSnd_compl (d : Diamond X) : d.lowerSnd.compl = d.compl.upperSnd := by
  refine CoverEdge.ext ?_ rfl
  ext x
  simp only [CoverEdge.compl_base, CoverEdge.target_def, lowerSnd_base, lowerSnd_dir,
    upperSnd_base, Diamond.compl, mem_compl_iff, mem_insert_iff, not_or]
  constructor
  · rintro ⟨hx2, hxbase⟩
    by_cases hx1 : x = d.fst
    · exact Or.inl hx1
    · exact Or.inr ⟨hx1, hx2, hxbase⟩
  · rintro (rfl | ⟨_, hx2, hxbase⟩)
    · exact ⟨d.ne, d.fst_notMem⟩
    · exact ⟨hx2, hxbase⟩

@[simp]
theorem Diamond.compl_compl (d : Diamond X) : d.compl.compl = d := by
  have hbase : d.compl.compl.base = d.base := by
    change d.compl.compl.lowerFst.base = d.lowerFst.base
    rw [← Diamond.upperFst_compl, ← Diamond.lowerFst_compl, CoverEdge.compl_compl]
  exact Diamond.ext hbase rfl rfl

/-- The complement image of a diamond's lower half equals the upper half of `d.compl`. -/
theorem Diamond.image_compl_lowerHalf (d : Diamond X) :
    CoverEdge.compl '' d.lowerHalf = d.compl.upperHalf := by
  simp only [Diamond.lowerHalf_def, Diamond.upperHalf_def, image_pair,
    d.lowerFst_compl, d.lowerSnd_compl]

/-- The complement image of a diamond's upper half equals the lower half of `d.compl`. -/
theorem Diamond.image_compl_upperHalf (d : Diamond X) :
    CoverEdge.compl '' d.upperHalf = d.compl.lowerHalf := by
  simp only [Diamond.lowerHalf_def, Diamond.upperHalf_def, image_pair,
    d.upperFst_compl, d.upperSnd_compl]

/-- The complement image of a diamond's four-edge boundary equals the boundary of `d.compl`. -/
theorem Diamond.image_compl_edgeSet (d : Diamond X) :
    CoverEdge.compl '' d.edgeSet = d.compl.edgeSet := by
  simp only [Diamond.edgeSet_def, image_union, d.image_compl_lowerHalf, d.image_compl_upperHalf,
    union_comm]

/-- A diamond `d` is triggered by `S` if and only if `d.compl` is triggered by the complement
image of `S`. -/
theorem Diamond.isTriggered_compl_image (d : Diamond X) (S : Set (CoverEdge X)) :
    d.compl.IsTriggered (CoverEdge.compl '' S) ↔ d.IsTriggered S := by
  simp only [Diamond.isTriggered_iff, ← d.image_compl_lowerHalf, ← d.image_compl_upperHalf,
    Set.image_subset_image_iff CoverEdge.compl_injective, or_comm]

/-- One synchronous diamond-completion step commutes with cover-edge complementation. -/
theorem diamondClosureStep_image_compl (S : Set (CoverEdge X)) :
    diamondClosureStep (CoverEdge.compl '' S) = CoverEdge.compl '' diamondClosureStep S := by
  ext e
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨d, htrig, hed⟩)
    · exact ⟨s, Or.inl hs, rfl⟩
    · have hed' : e.compl ∈ d.compl.edgeSet := by
        rw [← d.image_compl_edgeSet]
        exact ⟨e, hed, rfl⟩
      have htrig' : d.compl.IsTriggered S := by
        have h1 := d.compl.isTriggered_compl_image S
        rw [d.compl_compl] at h1
        exact h1.mp htrig
      exact ⟨e.compl, Or.inr ⟨d.compl, htrig', hed'⟩, e.compl_compl⟩
  · rintro ⟨s, hs | ⟨d, htrig, hsd⟩, rfl⟩
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨d.compl, (d.isTriggered_compl_image S).mpr htrig,
        d.image_compl_edgeSet ▸ ⟨s, hsd, rfl⟩⟩

/-- Every finite diamond-closure round commutes with cover-edge complementation. -/
theorem diamondClosureRound_image_compl (t : ℕ) (S : Set (CoverEdge X)) :
    diamondClosureRound t (CoverEdge.compl '' S) = CoverEdge.compl '' diamondClosureRound t S := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [diamondClosureRound_succ, ih, diamondClosureStep_image_compl]

/-- Diamond closure commutes with cover-edge complementation. -/
theorem diamondClosure_image_compl (S : Set (CoverEdge X)) :
    diamondClosure (CoverEdge.compl '' S) = CoverEdge.compl '' diamondClosure S := by
  simp only [diamondClosure_def, diamondClosureRound_image_compl, image_iUnion]

/-- Complementing every cover edge in `S` preserves diamond generation. -/
@[simp]
theorem isDiamondGenerating_image_compl (S : Set (CoverEdge X)) :
    IsDiamondGenerating (CoverEdge.compl '' S) ↔ IsDiamondGenerating S := by
  rw [isDiamondGenerating_iff, isDiamondGenerating_iff, diamondClosure_image_compl]
  constructor
  · intro h
    refine eq_univ_of_forall fun e ↦ ?_
    have hm : e.compl ∈ CoverEdge.compl '' diamondClosure S := h ▸ mem_univ _
    rcases hm with ⟨f, hf, hfe⟩
    have heq : f = e := CoverEdge.compl_injective hfe
    exact heq ▸ hf
  · intro h
    rw [h]
    exact eq_univ_of_forall fun e ↦ ⟨e.compl, mem_univ _, e.compl_compl⟩

/-- The bottom star edge $e_i(\varnothing) : \varnothing \to \{i\}$ in direction `i`. -/
def CoverEdge.botEdge (i : X) : CoverEdge X := ⟨∅, i, notMem_empty i⟩

/-- The top star edge $e_i(X \setminus \{i\}) : (X \setminus \{i\}) \to X$ in direction `i`. -/
def CoverEdge.topEdge (i : X) : CoverEdge X := ⟨{i}ᶜ, i, fun h ↦ h rfl⟩

@[simp] theorem CoverEdge.botEdge_base (i : X) : (CoverEdge.botEdge i).base = ∅ := rfl
@[simp] theorem CoverEdge.botEdge_dir (i : X) : (CoverEdge.botEdge i).dir = i := rfl
@[simp] theorem CoverEdge.topEdge_base (i : X) : (CoverEdge.topEdge i).base = {i}ᶜ := rfl
@[simp] theorem CoverEdge.topEdge_dir (i : X) : (CoverEdge.topEdge i).dir = i := rfl

@[simp]
theorem CoverEdge.compl_botEdge (i : X) : (CoverEdge.botEdge i).compl = CoverEdge.topEdge i := by
  refine CoverEdge.ext ?_ rfl
  simp [CoverEdge.target_def]

@[simp]
theorem CoverEdge.compl_topEdge (i : X) : (CoverEdge.topEdge i).compl = CoverEdge.botEdge i := by
  rw [← CoverEdge.compl_botEdge, CoverEdge.compl_compl]

/-- The bottom star $S_{\mathrm{bot}} = \{e_i(\varnothing) : i \in X\}$ of $\mathcal{B}_X$. -/
def botStar (X : Type*) : Set (CoverEdge X) := Set.range CoverEdge.botEdge

/-- The top star $S_{\mathrm{top}} = \{e_i(X \setminus \{i\}) : i \in X\}$ of
$\mathcal{B}_X$. -/
def topStar (X : Type*) : Set (CoverEdge X) := Set.range CoverEdge.topEdge

/-- Definitional expansion of `BooleanLattice.botStar`. -/
lemma botStar_def (X : Type*) : botStar X = Set.range CoverEdge.botEdge := rfl

/-- Definitional expansion of `BooleanLattice.topStar`. -/
lemma topStar_def (X : Type*) : topStar X = Set.range CoverEdge.topEdge := rfl

@[simp]
theorem mem_botStar_iff {e : CoverEdge X} : e ∈ botStar X ↔ e.base = ∅ :=
  ⟨fun ⟨_, hi⟩ ↦ hi ▸ rfl, fun hb ↦ ⟨e.dir, CoverEdge.ext hb.symm rfl⟩⟩

@[simp]
theorem mem_topStar_iff {e : CoverEdge X} : e ∈ topStar X ↔ e.base = {e.dir}ᶜ :=
  ⟨fun ⟨_, hi⟩ ↦ hi ▸ rfl, fun hb ↦ ⟨e.dir, CoverEdge.ext hb.symm rfl⟩⟩

@[simp]
theorem image_compl_botStar (X : Type*) : CoverEdge.compl '' botStar X = topStar X := by
  ext e
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨i, rfl⟩ := hf
    exact ⟨i, (CoverEdge.compl_botEdge i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨CoverEdge.botEdge i, ⟨i, rfl⟩, CoverEdge.compl_botEdge i⟩

@[simp]
theorem ncard_botStar (X : Type*) : (botStar X).ncard = Nat.card X := by
  have hinj : Injective (CoverEdge.botEdge (X := X)) :=
    fun _ _ h ↦ congrArg CoverEdge.dir h
  rw [botStar_def, Set.ncard_range_of_injective hinj]

@[simp]
theorem ncard_topStar (X : Type*) : (topStar X).ncard = Nat.card X := by
  have hinj : Injective (CoverEdge.topEdge (X := X)) :=
    fun _ _ h ↦ congrArg CoverEdge.dir h
  rw [topStar_def, Set.ncard_range_of_injective hinj]

/-- The bottom star $S_{\mathrm{bot}}$ diamond-generates $\mathcal{B}_X$ for every finite `X`. -/
theorem isDiamondGenerating_botStar (X : Type*) [Finite X] : IsDiamondGenerating (botStar X) := by
  have hgen : ∀ r : ℕ, ∀ e : CoverEdge X, e.base.ncard ≤ r → e ∈ diamondClosure (botStar X) := by
    intro r
    induction r with
    | zero =>
      intro e he
      have hb0 : e.base.ncard = 0 := Nat.eq_zero_of_le_zero he
      have hfin : e.base.Finite := Set.toFinite e.base
      rw [Set.ncard_eq_zero hfin] at hb0
      exact subset_diamondClosure (botStar X) (mem_botStar_iff.mpr hb0)
    | succ r ih =>
      intro e he
      by_cases hle : e.base.ncard ≤ r
      · exact ih e hle
      · have hpos : 0 < e.base.ncard := by omega
        obtain ⟨j, hj⟩ := Set.nonempty_of_ncard_ne_zero (by omega : e.base.ncard ≠ 0)
        let B : Set X := e.base \ {j}
        have hjB : j ∉ B := fun h ↦ h.2 rfl
        have hBfin : B.Finite := Set.toFinite B
        have hins : insert j B = e.base :=
          Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hj)
        have hcardB : e.base.ncard = B.ncard + 1 := by
          rw [← hins, Set.ncard_insert_of_notMem hjB hBfin]
        have hB_le : B.ncard ≤ r := by omega
        let d : Diamond X :=
          ⟨B, e.dir, j, fun h ↦ e.notMem h.1, hjB, fun heq ↦ e.notMem (heq ▸ hj)⟩
        have hL1 : d.lowerFst ∈ diamondClosure (botStar X) := ih d.lowerFst hB_le
        have hL2 : d.lowerSnd ∈ diamondClosure (botStar X) := ih d.lowerSnd hB_le
        have htrig : d.IsTriggered (diamondClosure (botStar X)) := by
          refine Or.inl ?_
          rintro f (rfl | rfl) <;> assumption
        have hup : d.upperFst ∈ diamondClosure (botStar X) :=
          isDiamondClosed_diamondClosure (botStar X) d htrig d.upperFst_mem_edgeSet
        have hueq : d.upperFst = e := CoverEdge.ext hins rfl
        rwa [hueq] at hup
  rw [isDiamondGenerating_iff]
  refine eq_univ_of_forall fun e ↦ hgen e.base.ncard e le_rfl

/-- The top star $S_{\mathrm{top}}$ diamond-generates $\mathcal{B}_X$ for every finite `X`. -/
theorem isDiamondGenerating_topStar (X : Type*) [Finite X] : IsDiamondGenerating (topStar X) := by
  rw [← image_compl_botStar X, isDiamondGenerating_image_compl]
  exact isDiamondGenerating_botStar X

/-- **Minimum size**: every diamond-generating subset of
$E(\mathcal{B}_X)$ has cardinality at least `Nat.card X`, and this bound is attained. -/
theorem minSize_classification (X : Type*) [Finite X] :
    (∀ S : Set (CoverEdge X), IsDiamondGenerating S → Nat.card X ≤ S.ncard) ∧
      ∃ S : Set (CoverEdge X), IsDiamondGenerating S ∧ S.ncard = Nat.card X :=
  ⟨fun _ hS ↦ card_le_ncard_of_isDiamondGenerating hS,
    botStar X, isDiamondGenerating_botStar X, ncard_botStar X⟩

/-- A set `S : Set (CoverEdge X)` is a *minimum-cardinality diamond-generating set* if it
diamond-generates $\mathcal{B}_X$ and has cardinality no larger than any other diamond-generating
set. -/
def IsMinDiamondGenerating (S : Set (CoverEdge X)) : Prop :=
  IsDiamondGenerating S ∧ ∀ T : Set (CoverEdge X), IsDiamondGenerating T → S.ncard ≤ T.ncard

/-- Definitional expansion of `BooleanLattice.IsMinDiamondGenerating`. -/
lemma isMinDiamondGenerating_def (S : Set (CoverEdge X)) :
    IsMinDiamondGenerating S = (IsDiamondGenerating S ∧
      ∀ T : Set (CoverEdge X), IsDiamondGenerating T → S.ncard ≤ T.ncard) :=
  rfl

/-- Equivalence unfolding `BooleanLattice.IsMinDiamondGenerating`. -/
@[grind =]
theorem isMinDiamondGenerating_iff {S : Set (CoverEdge X)} :
    IsMinDiamondGenerating S ↔
      IsDiamondGenerating S ∧ ∀ T : Set (CoverEdge X), IsDiamondGenerating T → S.ncard ≤ T.ncard :=
  Iff.rfl

/-- Any minimum-cardinality diamond-generating set diamond-generates $\mathcal{B}_X$. -/
theorem IsMinDiamondGenerating.isDiamondGenerating {S : Set (CoverEdge X)}
    (h : IsMinDiamondGenerating S) : IsDiamondGenerating S := h.1

/-- On a finite ground type `X`, `S` is a minimum-cardinality diamond-generating set if and only if
`S` diamond-generates $\mathcal{B}_X$ and `S.ncard = Nat.card X`. -/
theorem isMinDiamondGenerating_iff_isDiamondGenerating_and_ncard_eq [Finite X]
    {S : Set (CoverEdge X)} :
    IsMinDiamondGenerating S ↔ IsDiamondGenerating S ∧ S.ncard = Nat.card X := by
  refine ⟨fun ⟨hS, hmin⟩ ↦ ⟨hS, le_antisymm ?_ (card_le_ncard_of_isDiamondGenerating hS)⟩,
    fun ⟨hS, hcard⟩ ↦ ⟨hS, fun T hT ↦ hcard ▸ card_le_ncard_of_isDiamondGenerating hT⟩⟩
  simpa only [ncard_botStar] using hmin (botStar X) (isDiamondGenerating_botStar X)

/-- Every finite Boolean lattice $\mathcal{B}_X$ admits a minimum-cardinality diamond-generating
set. -/
theorem exists_isMinDiamondGenerating (X : Type*) [Finite X] :
    ∃ S : Set (CoverEdge X), IsMinDiamondGenerating S :=
  ⟨botStar X, isMinDiamondGenerating_iff_isDiamondGenerating_and_ncard_eq.mpr
    ⟨isDiamondGenerating_botStar X, ncard_botStar X⟩⟩

end StarsAndMinSize

/-! ### Direction bijection and symmetry lemma -/

section Symmetry

variable {X : Type*}

/-- Every minimum-cardinality diamond-generating set on a finite type `X` maps bijectively by
`CoverEdge.dir` onto `Set.univ : Set X`. -/
theorem bijOn_dir_of_isDiamondGenerating_of_ncard_eq [Finite X] {S : Set (CoverEdge X)}
    (hS : IsDiamondGenerating S) (hcard : S.ncard = Nat.card X) :
    BijOn CoverEdge.dir S Set.univ := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype S := Fintype.ofFinite S
  let g : S → X := fun e ↦ e.1.dir
  have hsurj : Surjective g := fun i ↦ by
    obtain ⟨e, heS, rfl⟩ := exists_dir_eq_of_isDiamondGenerating hS i
    exact ⟨⟨e, heS⟩, rfl⟩
  have hcard_coe : Fintype.card S = Fintype.card X := by
    rw [← Nat.card_eq_fintype_card (α := S), ← Nat.card_eq_fintype_card (α := X),
      _root_.Nat.card_coe_set_eq S, hcard]
  have hinj : Injective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, hcard_coe⟩ |>.1
  refine ⟨mapsTo_univ CoverEdge.dir S, fun e₁ he₁ e₂ he₂ heq ↦ ?_,
    fun i _ ↦ exists_dir_eq_of_isDiamondGenerating hS i⟩
  exact congrArg Subtype.val (hinj (a₁ := ⟨e₁, he₁⟩) (a₂ := ⟨e₂, he₂⟩) heq)

/-- Every minimum-cardinality diamond-generating set on a finite type `X` contains a unique cover
edge in each direction `i : X`. -/
theorem existsUnique_dir_eq_of_isDiamondGenerating_of_ncard_eq [Finite X] {S : Set (CoverEdge X)}
    (hS : IsDiamondGenerating S) (hcard : S.ncard = Nat.card X) (i : X) :
    ∃! e : CoverEdge X, e ∈ S ∧ e.dir = i := by
  obtain ⟨e, heS, hedir⟩ := exists_dir_eq_of_isDiamondGenerating hS i
  refine ⟨e, ⟨heS, hedir⟩, fun e' ⟨he'S, he'dir⟩ ↦ ?_⟩
  exact (bijOn_dir_of_isDiamondGenerating_of_ncard_eq hS hcard).injOn he'S heS
    (he'dir.trans hedir.symm)

private lemma not_mem_base_and_notMem_base_two_coord [Finite X] {S : Set (CoverEdge X)}
    (hS : IsDiamondGenerating S) (hcard : S.ncard = Nat.card X)
    {e₁ e₂ : CoverEdge X} (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (hne : e₁.dir ≠ e₂.dir)
    (hin : e₂.dir ∈ e₁.base) (hout : e₁.dir ∉ e₂.base) : False := by
  let Y : Set X := {e₁.dir, e₂.dir}
  let a : Y := ⟨e₁.dir, Or.inl rfl⟩
  let b : Y := ⟨e₂.dir, Or.inr rfl⟩
  have hab : a ≠ b := fun h ↦ hne (congrArg Subtype.val h)
  have hY_all : ∀ y : Y, y = a ∨ y = b := by
    rintro ⟨y, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  let f₁ : CoverEdge Y := e₁.restrict (Or.inl rfl)
  let f₂ : CoverEdge Y := e₂.restrict (Or.inr rfl)
  have hproj_eq : coordProj Y S = {f₁, f₂} := by
    ext f
    constructor
    · rintro ⟨e, heS, heY, rfl⟩
      have hinj := (bijOn_dir_of_isDiamondGenerating_of_ncard_eq hS hcard).injOn
      rcases heY with heY | heY
      · obtain rfl : e = e₁ := hinj heS he₁ heY
        exact Or.inl rfl
      · obtain rfl : e = e₂ := hinj heS he₂ heY
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact restrict_mem_coordProj he₁ (Or.inl rfl)
      · exact restrict_mem_coordProj he₂ (Or.inr rfl)
  have hf₁b : b ∈ f₁.base := hin
  have hf₂b : f₂.base = ∅ := by
    ext y
    simp only [mem_empty_iff_false, iff_false]
    rcases hY_all y with rfl | rfl
    · exact hout
    · exact e₂.notMem
  have hclosed : IsDiamondClosed (coordProj Y S) := by
    rw [hproj_eq]
    intro d htrig
    have hd_base : d.base = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      have hy_or : y = d.fst ∨ y = d.snd := by
        rcases hY_all d.fst with h1 | h1 <;> rcases hY_all d.snd with h2 | h2 <;>
          rcases hY_all y with hy | hy
        · exact (d.ne (h1.trans h2.symm)).elim
        · exact (d.ne (h1.trans h2.symm)).elim
        · exact Or.inl (hy.trans h1.symm)
        · exact Or.inr (hy.trans h2.symm)
        · exact Or.inr (hy.trans h2.symm)
        · exact Or.inl (hy.trans h1.symm)
        · exact (d.ne (h1.trans h2.symm)).elim
        · exact (d.ne (h1.trans h2.symm)).elim
      intro hyb
      exact hy_or.elim (fun h ↦ d.fst_notMem (h ▸ hyb)) (fun h ↦ d.snd_notMem (h ▸ hyb))
    exfalso
    rcases htrig with hL | hU
    · have h1 := hL d.lowerFst_mem_lowerHalf
      have h2 := hL d.lowerSnd_mem_lowerHalf
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact d.ne (congrArg CoverEdge.dir (h1.trans h2.symm))
      · have hm : b ∈ d.lowerFst.base := h1 ▸ hf₁b
        rw [d.lowerFst_base, hd_base] at hm; exact hm
      · have hm : b ∈ d.lowerSnd.base := h2 ▸ hf₁b
        rw [d.lowerSnd_base, hd_base] at hm; exact hm
      · exact d.ne (congrArg CoverEdge.dir (h1.trans h2.symm))
    · have h1 := hU d.upperFst_mem_upperHalf
      have h2 := hU d.upperSnd_mem_upperHalf
      have hn1 : d.snd ∈ d.upperFst.base := Or.inl rfl
      have hn2 : d.fst ∈ d.upperSnd.base := Or.inl rfl
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact d.ne (congrArg CoverEdge.dir (h1.trans h2.symm))
      · have hm : d.fst ∈ f₂.base := h2 ▸ hn2
        rw [hf₂b] at hm; exact hm
      · have hm : d.snd ∈ f₂.base := h1 ▸ hn1
        rw [hf₂b] at hm; exact hm
      · exact d.ne (congrArg CoverEdge.dir (h1.trans h2.symm))
  have hgenY : IsDiamondGenerating (coordProj Y S) := hS.coordProj Y
  have hcl : diamondClosure (coordProj Y S) = coordProj Y S :=
    diamondClosure_eq_self_of_isDiamondClosed hclosed
  have hmem : (⟨∅, a, notMem_empty a⟩ : CoverEdge Y) ∈ coordProj Y S := by
    rw [← hcl, isDiamondGenerating_iff.mp hgenY]
    exact mem_univ _
  rw [hproj_eq] at hmem
  rcases hmem with h1 | h2
  · have hm : b ∈ (⟨∅, a, notMem_empty a⟩ : CoverEdge Y).base := h1 ▸ hf₁b
    exact hm
  · exact hab (congrArg CoverEdge.dir h2)

/-- **Symmetry lemma**: if a diamond-generating set `S` has cardinality
`Nat.card X`, and `e₁, e₂ ∈ S` have distinct directions `e₁.dir ≠ e₂.dir`, then
`e₂.dir ∈ e₁.base ↔ e₁.dir ∈ e₂.base`. -/
theorem mem_base_iff_mem_base_of_isDiamondGenerating_of_ncard_eq [Finite X]
    {S : Set (CoverEdge X)} (hS : IsDiamondGenerating S) (hcard : S.ncard = Nat.card X)
    {e₁ e₂ : CoverEdge X} (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (hne : e₁.dir ≠ e₂.dir) :
    e₂.dir ∈ e₁.base ↔ e₁.dir ∈ e₂.base := by
  refine ⟨fun hin ↦ ?_, fun hin ↦ ?_⟩
  · by_contra hout
    exact not_mem_base_and_notMem_base_two_coord hS hcard he₁ he₂ hne hin hout
  · by_contra hout
    exact not_mem_base_and_notMem_base_two_coord hS hcard he₂ he₁ hne.symm hin hout

end Symmetry

end BooleanLattice

/-! ### Graph neighborhood seeds, graph encoding, faces, and induced subgraphs -/

namespace SimpleGraph

section Seeds

variable {X : Type*}

/-- The cover edge $e_v(N_G(v)) : N_G(v) \to N_G(v) \cup \{v\}$ associated to vertex `v` in a
simple graph `G`. -/
def neighborCoverEdge (G : SimpleGraph X) (v : X) : BooleanLattice.CoverEdge X :=
  ⟨G.neighborSet v, v, G.loopless.irrefl v⟩

/-- Definitional expansion of `SimpleGraph.neighborCoverEdge`. -/
lemma neighborCoverEdge_def (G : SimpleGraph X) (v : X) :
    G.neighborCoverEdge v = ⟨G.neighborSet v, v, G.loopless.irrefl v⟩ := rfl

@[simp]
theorem neighborCoverEdge_base (G : SimpleGraph X) (v : X) :
    (G.neighborCoverEdge v).base = G.neighborSet v := rfl

@[simp]
theorem neighborCoverEdge_dir (G : SimpleGraph X) (v : X) :
    (G.neighborCoverEdge v).dir = v := rfl

@[simp]
theorem neighborCoverEdge_target (G : SimpleGraph X) (v : X) :
    (G.neighborCoverEdge v).target = insert v (G.neighborSet v) := rfl

/-- Distinct vertices have distinct neighborhood cover edges in `G`. -/
theorem neighborCoverEdge_injective (G : SimpleGraph X) : Injective G.neighborCoverEdge :=
  fun _ _ h ↦ congrArg BooleanLattice.CoverEdge.dir h

/-- The neighborhood seed edge set $S_G = \{e_v(N_G(v)) : v \in X\}$ of `G` in
$\mathcal{B}_X$. -/
def diamondSeed (G : SimpleGraph X) : Set (BooleanLattice.CoverEdge X) :=
  Set.range G.neighborCoverEdge

/-- Definitional expansion of `SimpleGraph.diamondSeed`. -/
lemma diamondSeed_def (G : SimpleGraph X) :
    G.diamondSeed = Set.range G.neighborCoverEdge := rfl

@[simp]
theorem mem_diamondSeed_iff {G : SimpleGraph X} {e : BooleanLattice.CoverEdge X} :
    e ∈ G.diamondSeed ↔ e.base = G.neighborSet e.dir :=
  ⟨fun ⟨_, hv⟩ ↦ hv ▸ rfl, fun hb ↦ ⟨e.dir, BooleanLattice.CoverEdge.ext hb.symm rfl⟩⟩

/-- Each vertex's neighborhood cover edge belongs to `G.diamondSeed`. -/
theorem neighborCoverEdge_mem_diamondSeed (G : SimpleGraph X) (v : X) :
    G.neighborCoverEdge v ∈ G.diamondSeed :=
  ⟨v, rfl⟩

@[simp]
theorem ncard_diamondSeed (G : SimpleGraph X) : G.diamondSeed.ncard = Nat.card X := by
  rw [diamondSeed_def, Set.ncard_range_of_injective G.neighborCoverEdge_injective]

/-- The map $G \mapsto S_G$ is injective on simple graphs on `X`. -/
theorem diamondSeed_injective (X : Type*) : Injective (diamondSeed (X := X)) := by
  intro G₁ G₂ heq
  ext u v
  have hv : G₁.neighborCoverEdge v ∈ G₂.diamondSeed := heq ▸ G₁.neighborCoverEdge_mem_diamondSeed v
  have hN : G₁.neighborSet v = G₂.neighborSet v := mem_diamondSeed_iff.mp hv
  have hu := Set.ext_iff.mp hN u
  simpa only [mem_neighborSet, G₁.adj_comm, G₂.adj_comm] using hu

/-- **Graph encoding**: every diamond-generating set of cover edges of
cardinality `Nat.card X` is equal to `G.diamondSeed` for a unique simple graph `G` on `X`. -/
theorem existsUnique_simpleGraph_diamondSeed_eq [Finite X]
    {S : Set (BooleanLattice.CoverEdge X)} (hS : BooleanLattice.IsDiamondGenerating S)
    (hcard : S.ncard = Nat.card X) : ∃! G : SimpleGraph X, G.diamondSeed = S := by
  let adj : X → X → Prop := fun i j ↦ ∃ e ∈ S, e.dir = i ∧ j ∈ e.base
  have hsymm : Std.Symm adj := ⟨by
    rintro i j ⟨e₁, he₁, rfl, hj⟩
    have hne : e₁.dir ≠ j := fun heq ↦ e₁.notMem (heq ▸ hj)
    obtain ⟨e₂, he₂, rfl⟩ := BooleanLattice.exists_dir_eq_of_isDiamondGenerating hS j
    exact ⟨e₂, he₂, rfl,
      (BooleanLattice.mem_base_iff_mem_base_of_isDiamondGenerating_of_ncard_eq hS hcard
        he₁ he₂ hne).mp hj⟩⟩
  have hloopless : Std.Irrefl adj := ⟨fun i ⟨e, _, hid, hii⟩ ↦ e.notMem (hid ▸ hii)⟩
  let G : SimpleGraph X := ⟨adj, hsymm, hloopless⟩
  have hG_eq : G.diamondSeed = S := by
    ext e
    rw [mem_diamondSeed_iff]
    constructor
    · intro hb
      obtain ⟨e', he'S, he'dir⟩ := BooleanLattice.exists_dir_eq_of_isDiamondGenerating hS e.dir
      have hbe : e.base = e'.base := by
        rw [hb]
        ext j
        change (∃ e'' ∈ S, e''.dir = e.dir ∧ j ∈ e''.base) ↔ j ∈ e'.base
        refine ⟨fun ⟨e'', he''S, he''dir, hj''⟩ ↦ ?_, fun hj ↦ ⟨e', he'S, he'dir, hj⟩⟩
        have hee : e'' = e' :=
          (BooleanLattice.bijOn_dir_of_isDiamondGenerating_of_ncard_eq hS hcard).injOn
            he''S he'S (he''dir.trans he'dir.symm)
        rwa [← hee]
      exact (BooleanLattice.CoverEdge.ext hbe he'dir.symm).symm ▸ he'S
    · intro heS
      ext j
      change j ∈ e.base ↔ ∃ e' ∈ S, e'.dir = e.dir ∧ j ∈ e'.base
      refine ⟨fun hj ↦ ⟨e, heS, rfl, hj⟩, fun ⟨e', he'S, he'dir, hj'⟩ ↦ ?_⟩
      have hee : e' = e :=
        (BooleanLattice.bijOn_dir_of_isDiamondGenerating_of_ncard_eq hS hcard).injOn
          he'S heS he'dir
      rwa [← hee]
  exact ⟨G, hG_eq, fun G' hG' ↦ diamondSeed_injective X (hG'.trans hG_eq.symm)⟩

/-- For the empty graph `⊥`, `diamondSeed` equals the bottom star. -/
@[simp]
theorem diamondSeed_bot (X : Type*) :
    (⊥ : SimpleGraph X).diamondSeed = BooleanLattice.botStar X := by
  ext e
  simp

/-- For the complete graph `⊤`, `diamondSeed` equals the top star. -/
@[simp]
theorem diamondSeed_top (X : Type*) :
    (⊤ : SimpleGraph X).diamondSeed = BooleanLattice.topStar X := by
  ext e
  simp [neighborSet_top]

@[simp]
theorem compl_neighborCoverEdge (G : SimpleGraph X) (v : X) :
    (G.neighborCoverEdge v).compl = Gᶜ.neighborCoverEdge v := by
  refine BooleanLattice.CoverEdge.ext ?_ rfl
  ext w
  simp only [BooleanLattice.CoverEdge.compl_base, neighborCoverEdge_target, mem_compl_iff,
    mem_insert_iff, mem_neighborSet, not_or]
  rw [neighborCoverEdge_base, mem_neighborSet, compl_adj]
  exact ⟨fun ⟨hwv, hnad⟩ ↦ ⟨Ne.symm hwv, hnad⟩, fun ⟨hvw, hnad⟩ ↦ ⟨Ne.symm hvw, hnad⟩⟩

@[simp]
theorem image_compl_diamondSeed (G : SimpleGraph X) :
    BooleanLattice.CoverEdge.compl '' G.diamondSeed = Gᶜ.diamondSeed := by
  ext e
  constructor
  · rintro ⟨f, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, (compl_neighborCoverEdge G v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨G.neighborCoverEdge v, ⟨v, rfl⟩, compl_neighborCoverEdge G v⟩

/-- Complementing a simple graph preserves whether its neighborhood seed diamond-generates
$\mathcal{B}_X$. -/
@[simp]
theorem isDiamondGenerating_diamondSeed_compl (G : SimpleGraph X) :
    BooleanLattice.IsDiamondGenerating Gᶜ.diamondSeed ↔
      BooleanLattice.IsDiamondGenerating G.diamondSeed := by
  rw [← image_compl_diamondSeed, BooleanLattice.isDiamondGenerating_image_compl]

end Seeds

end SimpleGraph

/-! ### Boolean face embeddings and induced-subgraph inheritance -/

namespace BooleanLattice

section Faces

variable {X : Type*}

/-- Embed a cover edge of $\mathcal{B}_Y$ into the bottom Boolean face
$F_Y^0 = \{A \subseteq X : A \subseteq Y\}$ of $\mathcal{B}_X$. -/
def liftBotFace (Y : Set X) (f : CoverEdge Y) : CoverEdge X where
  base := Subtype.val '' f.base
  dir := f.dir.1
  notMem := fun ⟨_, hy, hy_eq⟩ ↦ f.notMem (Subtype.ext hy_eq ▸ hy)

@[simp] theorem liftBotFace_base (Y : Set X) (f : CoverEdge Y) :
    (liftBotFace Y f).base = Subtype.val '' f.base := rfl

@[simp] theorem liftBotFace_dir (Y : Set X) (f : CoverEdge Y) :
    (liftBotFace Y f).dir = f.dir.1 := rfl

/-- Embed a cover edge of $\mathcal{B}_Y$ into the top Boolean face
$F_Y^1 = \{(X \setminus Y) \cup A : A \subseteq Y\}$ of $\mathcal{B}_X$. -/
def liftTopFace (Y : Set X) (f : CoverEdge Y) : CoverEdge X where
  base := Yᶜ ∪ Subtype.val '' f.base
  dir := f.dir.1
  notMem := by
    rintro (hy | ⟨_, hy, hy_eq⟩)
    · exact hy f.dir.2
    · exact f.notMem (Subtype.ext hy_eq ▸ hy)

@[simp] theorem liftTopFace_base (Y : Set X) (f : CoverEdge Y) :
    (liftTopFace Y f).base = Yᶜ ∪ Subtype.val '' f.base := rfl

@[simp] theorem liftTopFace_dir (Y : Set X) (f : CoverEdge Y) :
    (liftTopFace Y f).dir = f.dir.1 := rfl

/-- Top-face lifting coincides with conjugating bottom-face lifting by cover-edge
complementation. -/
theorem liftTopFace_eq_compl_liftBotFace_compl (Y : Set X) (f : CoverEdge Y) :
    liftTopFace Y f = (liftBotFace Y f.compl).compl := by
  refine CoverEdge.ext ?_ rfl
  ext x
  rw [liftTopFace_base, mem_union, mem_compl_iff, mem_image,
    CoverEdge.compl_base, mem_compl_iff, CoverEdge.mem_target_iff, liftBotFace_dir,
    liftBotFace_base, CoverEdge.compl_dir, CoverEdge.compl_base, mem_image, not_or]
  by_cases hxY : x ∈ Y
  · constructor
    · rintro (hx | ⟨y, hyb, rfl⟩)
      · exact (hx hxY).elim
      · refine ⟨fun heq ↦ f.notMem (Subtype.ext heq ▸ hyb), ?_⟩
        rintro ⟨z, hzcomp, hzy⟩
        exact hzcomp (Subtype.ext hzy ▸ CoverEdge.subset_target f hyb)
    · rintro ⟨hxne, hnot⟩
      refine Or.inr ⟨⟨x, hxY⟩, ?_, rfl⟩
      by_contra hnb
      refine hnot ⟨⟨x, hxY⟩, ?_, rfl⟩
      intro hm
      rcases (CoverEdge.mem_target_iff f).mp hm with hdir | hb
      · exact hxne (congrArg Subtype.val hdir)
      · exact hnb hb
  · have hno2 : ¬ ∃ a ∈ (f.target)ᶜ, (a : X) = x := by
      rintro ⟨a, _, rfl⟩
      exact hxY a.2
    have hxne : x ≠ f.dir.1 := fun heq ↦ hxY (heq ▸ f.dir.2)
    exact ⟨fun _ ↦ ⟨hxne, hno2⟩, fun _ ↦ Or.inl hxY⟩

@[simp]
theorem liftBotFace_botEdge (Y : Set X) (y : Y) :
    liftBotFace Y (CoverEdge.botEdge y) = CoverEdge.botEdge y.1 :=
  CoverEdge.ext (by simp) rfl

@[simp]
theorem liftTopFace_topEdge (Y : Set X) (y : Y) :
    liftTopFace Y (CoverEdge.topEdge y) = CoverEdge.topEdge y.1 := by
  refine CoverEdge.ext ?_ rfl
  ext x
  simp only [liftTopFace_base, CoverEdge.topEdge_base, mem_union, mem_compl_iff, mem_image,
    mem_singleton_iff, Subtype.exists]
  constructor
  · rintro (hxY | ⟨z, _, hzne, rfl⟩)
    · exact fun heq ↦ hxY (heq ▸ y.2)
    · exact fun heq ↦ hzne (Subtype.ext heq)
  · intro hxne
    by_cases hxY : x ∈ Y
    · exact Or.inr ⟨x, hxY, fun h ↦ hxne (congrArg Subtype.val h), rfl⟩
    · exact Or.inl hxY

private def liftBotFaceDiamond (Y : Set X) (d : Diamond Y) : Diamond X where
  base := Subtype.val '' d.base
  fst := d.fst.1
  snd := d.snd.1
  fst_notMem := fun ⟨_, hy, hy_eq⟩ ↦ d.fst_notMem (Subtype.ext hy_eq ▸ hy)
  snd_notMem := fun ⟨_, hy, hy_eq⟩ ↦ d.snd_notMem (Subtype.ext hy_eq ▸ hy)
  ne := Subtype.coe_ne_coe.mpr d.ne

private lemma liftBotFaceDiamond_lowerFst (Y : Set X) (d : Diamond Y) :
    (liftBotFaceDiamond Y d).lowerFst = liftBotFace Y d.lowerFst := rfl

private lemma liftBotFaceDiamond_lowerSnd (Y : Set X) (d : Diamond Y) :
    (liftBotFaceDiamond Y d).lowerSnd = liftBotFace Y d.lowerSnd := rfl

private lemma liftBotFaceDiamond_upperFst (Y : Set X) (d : Diamond Y) :
    (liftBotFaceDiamond Y d).upperFst = liftBotFace Y d.upperFst :=
  CoverEdge.ext (by simp [Diamond.upperFst_base, liftBotFaceDiamond]) rfl

private lemma liftBotFaceDiamond_upperSnd (Y : Set X) (d : Diamond Y) :
    (liftBotFaceDiamond Y d).upperSnd = liftBotFace Y d.upperSnd :=
  CoverEdge.ext (by simp [Diamond.upperSnd_base, liftBotFaceDiamond]) rfl

private lemma liftBotFaceDiamond_edgeSet (Y : Set X) (d : Diamond Y) :
    liftBotFace Y '' d.edgeSet = (liftBotFaceDiamond Y d).edgeSet := by
  simp only [Diamond.edgeSet_def, Diamond.lowerHalf_def, Diamond.upperHalf_def, image_union,
    image_pair, liftBotFaceDiamond_lowerFst, liftBotFaceDiamond_lowerSnd,
    liftBotFaceDiamond_upperFst, liftBotFaceDiamond_upperSnd]

private lemma liftBotFaceDiamond_isTriggered (Y : Set X) (d : Diamond Y)
    {T : Set (CoverEdge Y)} (h : d.IsTriggered T) :
    (liftBotFaceDiamond Y d).IsTriggered (liftBotFace Y '' T) := by
  rcases h with hL | hU
  · refine Or.inl ?_
    rintro g (rfl | rfl)
    · exact ⟨d.lowerFst, hL d.lowerFst_mem_lowerHalf, rfl⟩
    · exact ⟨d.lowerSnd, hL d.lowerSnd_mem_lowerHalf, rfl⟩
  · refine Or.inr ?_
    rintro g (rfl | rfl)
    · exact ⟨d.upperFst, hU d.upperFst_mem_upperHalf, (liftBotFaceDiamond_upperFst Y d).symm⟩
    · exact ⟨d.upperSnd, hU d.upperSnd_mem_upperHalf, (liftBotFaceDiamond_upperSnd Y d).symm⟩

/-- Lifting along the bottom face $F_Y^0$ preserves diamond-closure rounds. -/
theorem liftBotFace_image_diamondClosureRound_subset (Y : Set X) (T : Set (CoverEdge Y))
    (t : ℕ) :
    liftBotFace Y '' diamondClosureRound t T ⊆ diamondClosureRound t (liftBotFace Y '' T) := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih =>
    rintro g ⟨f, hf | ⟨d, htrig, hfd⟩, rfl⟩
    · exact subset_diamondClosureRound_succ t _ (ih ⟨f, hf, rfl⟩)
    · have htrigX :
          (liftBotFaceDiamond Y d).IsTriggered (diamondClosureRound t (liftBotFace Y '' T)) :=
        (liftBotFaceDiamond_isTriggered Y d htrig).mono ih
      have hmemX : liftBotFace Y f ∈ (liftBotFaceDiamond Y d).edgeSet := by
        rw [← liftBotFaceDiamond_edgeSet Y d]
        exact ⟨f, hfd, rfl⟩
      exact Or.inr ⟨liftBotFaceDiamond Y d, htrigX, hmemX⟩

/-- Lifting along the bottom face $F_Y^0$ preserves diamond closure:
$\iota_Y^0(\mathrm{cl}_{\diamond, Y}(T)) \subseteq \mathrm{cl}_{\diamond, X}(\iota_Y^0(T))$. -/
theorem liftBotFace_image_diamondClosure_subset (Y : Set X) (T : Set (CoverEdge Y)) :
    liftBotFace Y '' diamondClosure T ⊆ diamondClosure (liftBotFace Y '' T) := by
  rintro g ⟨f, hf, rfl⟩
  obtain ⟨t, ht⟩ := mem_diamondClosure_iff.mp hf
  exact diamondClosureRound_subset_diamondClosure t _
    (liftBotFace_image_diamondClosureRound_subset Y T t ⟨f, ht, rfl⟩)

/-- Lifting along the top face $F_Y^1$ preserves diamond closure:
$\iota_Y^1(\mathrm{cl}_{\diamond, Y}(T)) \subseteq \mathrm{cl}_{\diamond, X}(\iota_Y^1(T))$. -/
theorem liftTopFace_image_diamondClosure_subset (Y : Set X) (T : Set (CoverEdge Y)) :
    liftTopFace Y '' diamondClosure T ⊆ diamondClosure (liftTopFace Y '' T) := by
  have himg : liftTopFace Y '' T =
      CoverEdge.compl '' (liftBotFace Y '' (CoverEdge.compl '' T)) := by
    ext g
    constructor
    · rintro ⟨f, hfT, rfl⟩
      refine ⟨liftBotFace Y f.compl, ⟨f.compl, ⟨f, hfT, rfl⟩, rfl⟩, ?_⟩
      exact (liftTopFace_eq_compl_liftBotFace_compl Y f).symm
    · rintro ⟨_, ⟨_, ⟨f, hfT, rfl⟩, rfl⟩, rfl⟩
      exact ⟨f, hfT, liftTopFace_eq_compl_liftBotFace_compl Y f⟩
  rintro g ⟨f, hf, rfl⟩
  rw [himg, diamondClosure_image_compl]
  have hf_compl : f.compl ∈ diamondClosure (CoverEdge.compl '' T) := by
    rw [diamondClosure_image_compl]
    exact ⟨f, hf, rfl⟩
  have hbot : liftBotFace Y f.compl ∈ diamondClosure (liftBotFace Y '' (CoverEdge.compl '' T)) :=
    liftBotFace_image_diamondClosure_subset Y (CoverEdge.compl '' T) ⟨f.compl, hf_compl, rfl⟩
  exact ⟨liftBotFace Y f.compl, hbot, (liftTopFace_eq_compl_liftBotFace_compl Y f).symm⟩

end Faces

end BooleanLattice

namespace SimpleGraph

section InducedAndFaces

variable {X : Type*}

/-- **Coordinate projection of neighborhood seeds**: $\pi_Y(S_G) = S_{G[Y]}$ for every subset
$Y \subseteq X$. -/
@[simp]
theorem coordProj_diamondSeed (G : SimpleGraph X) (Y : Set X) :
    BooleanLattice.coordProj Y G.diamondSeed = (G.induce Y).diamondSeed := by
  ext f
  constructor
  · rintro ⟨e, he, heY, rfl⟩
    rw [mem_diamondSeed_iff] at he ⊢
    change Subtype.val ⁻¹' e.base = (G.induce Y).neighborSet ⟨e.dir, heY⟩
    rw [he]
    ext ⟨_, _⟩
    rfl
  · intro hf
    rw [mem_diamondSeed_iff] at hf
    refine ⟨G.neighborCoverEdge f.dir.1, G.neighborCoverEdge_mem_diamondSeed f.dir.1, f.dir.2, ?_⟩
    refine BooleanLattice.CoverEdge.ext ?_ (Subtype.ext rfl)
    rw [hf]
    ext ⟨_, _⟩
    rfl

/-- If no edge of `G` crosses between `Y` and `Yᶜ`, then the bottom-face embedding of
`(G.induce Y).diamondSeed` lies inside `G.diamondSeed`. -/
theorem liftBotFace_image_diamondSeed_induce_subset {G : SimpleGraph X} {Y : Set X}
    (hno : ∀ ⦃u v : X⦄, u ∈ Y → v ∉ Y → ¬ G.Adj u v) :
    BooleanLattice.liftBotFace Y '' (G.induce Y).diamondSeed ⊆ G.diamondSeed := by
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_diamondSeed_iff] at hf ⊢
  simp only [BooleanLattice.liftBotFace_base, BooleanLattice.liftBotFace_dir]
  rw [hf]
  ext x
  simp only [mem_image, mem_neighborSet, induce_adj, Subtype.exists]
  constructor
  · rintro ⟨y, _, hxy, rfl⟩
    exact hxy
  · intro hadj
    by_cases hxY : x ∈ Y
    · exact ⟨x, hxY, hadj, rfl⟩
    · exact (hno f.dir.2 hxY hadj).elim

/-- If every vertex in `Y` is adjacent in `G` to every vertex in `Yᶜ`, then the top-face embedding
of `(G.induce Y).diamondSeed` lies inside `G.diamondSeed`. -/
theorem liftTopFace_image_diamondSeed_induce_subset {G : SimpleGraph X} {Y : Set X}
    (hall : ∀ ⦃u v : X⦄, u ∈ Y → v ∉ Y → G.Adj u v) :
    BooleanLattice.liftTopFace Y '' (G.induce Y).diamondSeed ⊆ G.diamondSeed := by
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_diamondSeed_iff] at hf ⊢
  simp only [BooleanLattice.liftTopFace_base, BooleanLattice.liftTopFace_dir]
  rw [hf]
  ext x
  simp only [mem_union, mem_compl_iff, mem_image, mem_neighborSet, induce_adj, Subtype.exists]
  constructor
  · rintro (hxY | ⟨y, _, hadj, rfl⟩)
    · exact hall f.dir.2 hxY
    · exact hadj
  · intro hadj
    by_cases hxY : x ∈ Y
    · exact Or.inr ⟨x, hxY, hadj, rfl⟩
    · exact Or.inl hxY

end InducedAndFaces

end SimpleGraph

namespace BooleanLattice

/-- **Induced-subgraph inheritance**: if `G.diamondSeed`
diamond-generates $\mathcal{B}_X$, then `(G.induce Y).diamondSeed` diamond-generates
$\mathcal{B}_Y$ for every subset $Y \subseteq X$. -/
theorem IsDiamondGenerating.diamondSeed_induce {X : Type*} {G : SimpleGraph X}
    (hG : IsDiamondGenerating G.diamondSeed) (Y : Set X) :
    IsDiamondGenerating (G.induce Y).diamondSeed := by
  rw [← SimpleGraph.coordProj_diamondSeed]
  exact hG.coordProj Y

end BooleanLattice
