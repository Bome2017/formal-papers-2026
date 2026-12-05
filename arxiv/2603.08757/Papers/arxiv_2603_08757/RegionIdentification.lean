module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna B. Romanowska, Jonathan D. H. Smith,
   Anna Zamojska-Dzienio, "On the intrinsic geometry of polyhedra: Convex polygon coordinates",
   arXiv:2603.08757, https://arxiv.org/abs/2603.08757v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08757.ChordalTrees

/-!
# Recursive Region Identification, Parsing-Tree Word Indexing, and Topological Duality

Recursive region lifting, edge-incidence laws, parsing-tree word indexing (`\tau^\Lambda`), and
topological duality from Sections 4.1.2 and 4.2.2--4.2.4 of Romanowska, Smith, and
Zamojska-Dzienio (`arXiv:2603.08757v1`).

## Main declarations

* `ChordalDecomposition.baseRegion`, `liftLeftRegion`, `liftRightRegion`, `regions_eq_union`,
  `card_regions`, `existsUnique_region_of_boundary_edge`, `card_regions_of_mem_chords`,
  `exists_external_side_of_lt_six`.
* `ParseDir`, `ParseTreeValidWord`, `ChordalDecomposition.regionAt`, `regionAtEquiv`.
* `parseTreeAdjGraph`, `ChordalDecomposition.regionDualGraph`, `regionDualGraphIso`.

## Source correspondence

* `arXiv:2603.08757v1` (`BACPCem_4.tex`, Sections 4.1.2 &
  4.2.2--4.2.4): `\label{F:HexDcomp}`,
  `\label{E:Hodgdual}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_08757

open Finset SimpleGraph

private lemma val_one_fin {m : ℕ} : (1 : Fin (m + 3)).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
private lemma sym2_map_isDiag_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (e : Sym2 α) : (e.map f).IsDiag ↔ e.IsDiag := by
  induction e using Sym2.ind with | _ a b => simp [Sym2.mk_isDiag_iff, hf.eq_iff]
private lemma not_isDiag_of_edge {V : Type*} {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ¬ e.IsDiag := by
  induction e using Sym2.ind with | _ a b =>
    rw [Sym2.mk_isDiag_iff]; rintro rfl; rw [mem_edgeSet] at he; exact G.loopless.irrefl a he
private lemma not_isDiag_of_mem_sides {n : ℕ} {τ : OrientedRegion n} {e : Sym2 (Fin n)}
    (he : e ∈ τ.sides) : ¬ e.IsDiag := by
  have : τ.1.1.val < τ.1.2.1.val := τ.2.1; have : τ.1.2.1.val < τ.1.2.2.val := τ.2.2
  rcases (τ.mem_sides_iff e).mp he with rfl | rfl | rfl
  all_goals rw [Sym2.mk_isDiag_iff, Fin.ext_iff]; omega
private lemma zero_one_mem_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (s(⟨0, by omega⟩, ⟨1, by omega⟩) : Sym2 (Fin n)) ∈ (cycleGraph n).edgeSet := by
  rw [mem_edgeSet, cycleGraph_adj_iff_val hn (Fin.lt_def.mpr (by dsimp only; omega))]
  exact Or.inl rfl

/-! ### Recursive Region Lifting, Decomposition, and Edge-Incidence Laws -/

namespace ChordalDecomposition

private lemma map_left_zero_one {m : ℕ} {d : Fin (m + 3)} (hd : 1 < d.val) :
    (s(⟨0, by have := d.isLt; omega⟩, ⟨1, by have := d.isLt; omega⟩) :
      Sym2 (Fin (m + 4 - d.val))).map (leftSubVert d) = s(0, d) := by
  rw [Sym2.map_mk]; exact congrArg₂ Sym2.mk (Fin.ext (by simp [val_leftSubVert]))
    (Fin.ext (by simp only [val_leftSubVert, one_ne_zero, ↓reduceIte]; omega))
private lemma map_right_zero_one {m : ℕ} {d : Fin (m + 3)} (hd : 1 < d.val) :
    (s(⟨0, by omega⟩, ⟨1, by omega⟩) : Sym2 (Fin d.val)).map (rightSubVert d) = s(1, d) := by
  rw [Sym2.map_mk, Sym2.eq_swap]; apply congrArg₂ Sym2.mk <;>
    (ext; simp only [val_rightSubVert, val_one_fin, one_ne_zero, ↓reduceIte])
private lemma zero_one_not_mem_chords {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    (s(0, 1) : Sym2 (Fin (m + 3))) ∉ δ.chords := fun hc ↦
  (isPolygonChord_iff.mp (δ.isChord _ hc)).2 (by
    rw [mem_edgeSet, cycleGraph_adj_iff_val (by omega)
      (Fin.lt_def.mpr (by rw [Fin.val_zero, val_one_fin]; omega)), Fin.val_zero, val_one_fin]
    exact Or.inl rfl)
private lemma three_le_left_iff {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    3 ≤ m + 4 - δ.baseApex.val ↔ s(0, δ.baseApex) ∈ δ.chords := by
  have hd := δ.baseApex_spec.1; have := δ.baseApex.isLt
  refine ⟨fun _ ↦ ((fullGraph_adj_zero_iff δ hd).mp δ.baseApex_spec.2.1).resolve_left (by omega),
    fun hch ↦ ?_⟩
  have := (isPolygonChord_mk_iff_of_lt (by omega)
    (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega))).mp (δ.isChord _ hch)
  rw [Fin.val_zero] at this; omega
private lemma three_le_right_iff {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    3 ≤ δ.baseApex.val ↔ s(1, δ.baseApex) ∈ δ.chords := by
  have hd := δ.baseApex_spec.1
  refine ⟨fun _ ↦ ((fullGraph_adj_one_iff δ hd).mp δ.baseApex_spec.2.2).resolve_left (by omega),
    fun hch ↦ ?_⟩
  have := (isPolygonChord_mk_iff_of_lt (by omega)
    (Fin.lt_def.mpr (by rw [val_one_fin]; omega))).mp (δ.isChord _ hch)
  rw [val_one_fin] at this; omega

/-- The unique base oriented region `(0, 1, δ.baseApex)` selected by the base edge `0 → 1`. -/
def baseRegion {m : ℕ} (δ : ChordalDecomposition (m + 3)) : OrientedRegion (m + 3) :=
  OrientedRegion.mk' 0 1 δ.baseApex (Fin.lt_def.mpr (by rw [Fin.val_zero, val_one_fin]; omega))
    (Fin.lt_def.mpr (by rw [val_one_fin]; exact δ.baseApex_spec.1))

/-- Underlying vertex triple of `δ.baseRegion`. -/
@[simp] theorem val_baseRegion {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    δ.baseRegion.1 = (0, 1, δ.baseApex) := by simp [baseRegion]

private lemma mem_sides_baseRegion {m : ℕ} (δ : ChordalDecomposition (m + 3))
    (e : Sym2 (Fin (m + 3))) :
    e ∈ δ.baseRegion.sides ↔ e = s(0, 1) ∨ e = s(1, δ.baseApex) ∨ e = s(0, δ.baseApex) := by
  rw [OrientedRegion.mem_sides_iff, val_baseRegion]

/-- `δ.baseRegion` belongs to `δ.regions`. -/
theorem baseRegion_mem_regions {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    δ.baseRegion ∈ δ.regions := by
  rw [mem_regions_iff, val_baseRegion]
  refine ⟨(δ.fullGraph_adj 0 1).mpr (Or.inl ?_), δ.baseApex_spec.2.2, δ.baseApex_spec.2.1⟩
  rw [cycleGraph_adj_iff_val (by omega)
    (Fin.lt_def.mpr (by rw [Fin.val_zero, val_one_fin]; omega)), Fin.val_zero, val_one_fin]
  exact Or.inl rfl

/-- Lift an oriented region of `[0, d, d+1, ..., m+2]` to `OrientedRegion (m + 3)`. -/
def liftLeftRegion {m : ℕ} {d : Fin (m + 3)} (hd : 1 < d.val)
    (τ : OrientedRegion (m + 4 - d.val)) : OrientedRegion (m + 3) :=
  OrientedRegion.mk' (leftSubVert d τ.1.1) (leftSubVert d τ.1.2.1) (leftSubVert d τ.1.2.2)
    (leftSubVert_strictMono (by omega) τ.2.1) (leftSubVert_strictMono (by omega) τ.2.2)

/-- Lift an oriented region of `[d, 1, 2, ..., d-1]` to `OrientedRegion (m + 3)`, cycling vertex
`0` (which maps to `d`) to the third slot so counterclockwise order `<` is preserved. -/
def liftRightRegion {m : ℕ} {d : Fin (m + 3)} (τ : OrientedRegion d.val) :
    OrientedRegion (m + 3) :=
  have h12 : τ.1.1.val < τ.1.2.1.val := τ.2.1; have h23 : τ.1.2.1.val < τ.1.2.2.val := τ.2.2
  if h0 : τ.1.1.val = 0 then
    OrientedRegion.mk' (rightSubVert d τ.1.2.1) (rightSubVert d τ.1.2.2) (rightSubVert d τ.1.1)
      (Fin.lt_def.mpr (by simp only [val_rightSubVert]; split_ifs <;> omega))
      (Fin.lt_def.mpr (by have := τ.1.2.2.isLt; simp only [val_rightSubVert, h0]
                          split_ifs <;> omega))
  else
    OrientedRegion.mk' (rightSubVert d τ.1.1) (rightSubVert d τ.1.2.1) (rightSubVert d τ.1.2.2)
      (Fin.lt_def.mpr (by simp only [val_rightSubVert]; split_ifs <;> omega))
      (Fin.lt_def.mpr (by simp only [val_rightSubVert]; split_ifs <;> omega))

/-- Bounding sides of `liftLeftRegion hd τ` equal the embedded sides of `τ`. -/
theorem liftLeftRegion_sides {m : ℕ} {d : Fin (m + 3)} (hd : 1 < d.val)
    (τ : OrientedRegion (m + 4 - d.val)) :
    (liftLeftRegion hd τ).sides = τ.sides.image (Sym2.map (leftSubVert d)) := by
  ext e; simp [liftLeftRegion, eq_comm]
/-- Bounding sides of `liftRightRegion τ` equal the embedded sides of `τ`. -/
theorem liftRightRegion_sides {m : ℕ} {d : Fin (m + 3)} (τ : OrientedRegion d.val) :
    (liftRightRegion τ).sides = τ.sides.image (Sym2.map (rightSubVert d)) := by
  ext e; unfold liftRightRegion; dsimp only; split_ifs
  · simp only [OrientedRegion.mem_sides_iff, OrientedRegion.val_mk', mem_image]
    exact ⟨fun h ↦ h.elim (fun h ↦ ⟨_, Or.inr (Or.inl rfl), by rw [h, Sym2.map_mk]⟩) fun h ↦
        h.elim (fun h ↦ ⟨_, Or.inr (Or.inr rfl), by rw [h, Sym2.map_mk, Sym2.eq_swap]⟩)
          (fun h ↦ ⟨_, Or.inl rfl, by rw [h, Sym2.map_mk, Sym2.eq_swap]⟩),
      fun ⟨_, hx, he⟩ ↦ hx.elim
        (fun h ↦ Or.inr (Or.inr (by rw [← he, h, Sym2.map_mk, Sym2.eq_swap])))
        fun hx ↦ hx.elim (fun h ↦ Or.inl (by rw [← he, h, Sym2.map_mk]))
          (fun h ↦ Or.inr (Or.inl (by rw [← he, h, Sym2.map_mk, Sym2.eq_swap])))⟩
  · simp [OrientedRegion.mem_sides_iff, eq_comm]
/-- Injectivity of `liftLeftRegion hd`. -/
theorem liftLeftRegion_injective {m : ℕ} {d : Fin (m + 3)} (hd : 1 < d.val) :
    Function.Injective (liftLeftRegion hd) := by
  intro τ₁ τ₂ h; have hinj := (leftSubVert_strictMono (d := d) (by omega)).injective
  have h' := congrArg Subtype.val h
  simp only [liftLeftRegion, OrientedRegion.val_mk', Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (hinj h'.1) (Prod.ext (hinj h'.2.1) (hinj h'.2.2)))
/-- Injectivity of `liftRightRegion`. -/
theorem liftRightRegion_injective {m : ℕ} {d : Fin (m + 3)} :
    Function.Injective (liftRightRegion (d := d)) := by
  intro τ₁ τ₂ h; have hinj := rightSubVert_injective d; have h' := congrArg Subtype.val h
  have hbad (a b : OrientedRegion d.val) (ha : a.1.1.val = 0)
      (he : rightSubVert d a.1.1 = rightSubVert d b.1.2.2) : False := by
    have h3 := congrArg Fin.val he; have := b.1.2.2.isLt
    have : b.1.1.val < b.1.2.1.val := b.2.1; have : b.1.2.1.val < b.1.2.2.val := b.2.2
    simp only [val_rightSubVert, ha, ↓reduceIte] at h3; split_ifs at h3 <;> omega
  unfold liftRightRegion at h'; dsimp only at h'; split_ifs at h' with h1 h2 h2 <;>
    simp only [OrientedRegion.val_mk', Prod.mk.injEq] at h'
  · exact Subtype.ext (Prod.ext (hinj h'.2.2) (Prod.ext (hinj h'.1) (hinj h'.2.1)))
  · exact (hbad τ₁ τ₂ h1 h'.2.2).elim
  · exact (hbad τ₂ τ₁ h2 h'.2.2.symm).elim
  · exact Subtype.ext (Prod.ext (hinj h'.1) (Prod.ext (hinj h'.2.1) (hinj h'.2.2)))
private lemma liftLeftRegion_mem_regions {m : ℕ} (δ : ChordalDecomposition (m + 3))
    (τ : OrientedRegion (m + 4 - δ.baseApex.val)) :
    liftLeftRegion δ.baseApex_spec.1 τ ∈ δ.regions ↔ τ ∈ δ.leftDecomp.regions := by
  rw [mem_regions_iff_sides_subset, mem_regions_iff_sides_subset, liftLeftRegion_sides]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    mem_edgeSet_fullGraph_leftDecomp]
private lemma liftRightRegion_mem_regions {m : ℕ} (δ : ChordalDecomposition (m + 3))
    (τ : OrientedRegion δ.baseApex.val) :
    liftRightRegion τ ∈ δ.regions ↔ τ ∈ δ.rightDecomp.regions := by
  rw [mem_regions_iff_sides_subset, mem_regions_iff_sides_subset, liftRightRegion_sides]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    mem_edgeSet_fullGraph_rightDecomp]
private lemma left_right_sides_disjoint {m : ℕ} {d : Fin (m + 3)} (hd : 1 < d.val)
    (τL : OrientedRegion (m + 4 - d.val)) (τR : OrientedRegion d.val)
    {e : Sym2 (Fin (m + 3))} (hL : e ∈ (liftLeftRegion hd τL).sides)
    (hR : e ∈ (liftRightRegion τR).sides) : False := by
  obtain ⟨qL, hqL, rfl⟩ := mem_image.mp (liftLeftRegion_sides hd τL ▸ hL)
  obtain ⟨qR, hqR, heq⟩ := mem_image.mp (liftRightRegion_sides τR ▸ hR)
  exact left_right_map_ne (not_isDiag_of_mem_sides hqL) (not_isDiag_of_mem_sides hqR) heq.symm
/-- Recursive region decomposition: `δ.regions` decomposes into `{δ.baseRegion}`, the lifted left
regions, and the lifted right regions, all pairwise disjoint. -/
theorem regions_eq_union {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    δ.regions = {δ.baseRegion} ∪
      δ.leftDecomp.regions.image (liftLeftRegion δ.baseApex_spec.1) ∪
      δ.rightDecomp.regions.image (liftRightRegion (d := δ.baseApex)) ∧
    δ.baseRegion ∉ δ.leftDecomp.regions.image (liftLeftRegion δ.baseApex_spec.1) ∧
    δ.baseRegion ∉ δ.rightDecomp.regions.image (liftRightRegion (d := δ.baseApex)) ∧
    Disjoint (δ.leftDecomp.regions.image (liftLeftRegion δ.baseApex_spec.1))
      (δ.rightDecomp.regions.image (liftRightRegion (d := δ.baseApex))) := by
  let d := δ.baseApex; have hd : 1 < d.val := δ.baseApex_spec.1; have hdlt := d.isLt
  have hB_L : δ.baseRegion ∉ δ.leftDecomp.regions.image (liftLeftRegion hd) := by
    rw [mem_image]; rintro ⟨τ, _, h⟩; have h1 := congrArg (fun r ↦ r.1.2.1) h
    simp only [liftLeftRegion, OrientedRegion.val_mk', val_baseRegion] at h1
    exact leftSubVert_ne_one hd τ.1.2.1 h1
  have hB_R : δ.baseRegion ∉ δ.rightDecomp.regions.image (liftRightRegion (d := d)) := by
    rw [mem_image]; rintro ⟨τ, _, h⟩; have h0 := congrArg (fun r ↦ r.1.1) h
    rw [val_baseRegion] at h0; unfold liftRightRegion at h0; dsimp only at h0
    split_ifs at h0 <;> simp only [OrientedRegion.val_mk'] at h0
    · exact rightSubVert_ne_zero hd τ.1.2.1 h0
    · exact rightSubVert_ne_zero hd τ.1.1 h0
  have hdisj : Disjoint (δ.leftDecomp.regions.image (liftLeftRegion hd))
      (δ.rightDecomp.regions.image (liftRightRegion (d := d))) := by
    rw [Finset.disjoint_left]; rintro _ hL hR
    obtain ⟨τL, _, rfl⟩ := mem_image.mp hL; obtain ⟨τR, _, heq⟩ := mem_image.mp hR
    have hs : s((liftLeftRegion hd τL).1.1, (liftLeftRegion hd τL).1.2.1) ∈
        (liftLeftRegion hd τL).sides := by simp
    exact left_right_sides_disjoint hd τL τR hs (heq ▸ hs)
  refine ⟨Finset.ext fun τ ↦ ⟨fun hτ ↦ ?_, fun hmem ↦ ?_⟩, hB_L, hB_R, hdisj⟩
  · obtain ⟨h12, h23, h13⟩ := (mem_regions_iff δ τ).mp hτ
    rcases τ with ⟨⟨a, b, c⟩, hab, hbc⟩; dsimp only at hab hbc h12 h23 h13
    have hac := lt_trans hab hbc
    have ha_lt : a.val < b.val := hab; have hb_lt : b.val < c.val := hbc; have hc_lt := c.isLt
    have := fullGraph_adj_no_cross δ hab h12; have := fullGraph_adj_no_cross δ hbc h23
    have := fullGraph_adj_no_cross δ hac h13; have : d.val = δ.baseApex.val := rfl
    by_cases hbase : a.val = 0 ∧ b.val = 1
    · have ha0 : a = 0 := Fin.ext hbase.1
      have hb1 : b = 1 := Fin.ext (by rw [val_one_fin]; exact hbase.2)
      have hcd : c = d := (δ.eq_baseApex_iff c).mpr ⟨by omega, ha0 ▸ h13, hb1 ▸ h23⟩
      exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr
        (Subtype.ext (by rw [val_baseRegion]; exact Prod.ext ha0 (Prod.ext hb1 hcd)))))
    · by_cases hL : (a.val = 0 ∨ d.val ≤ a.val) ∧ d.val ≤ b.val
      · let τL : OrientedRegion (m + 4 - d.val) :=
          ⟨(⟨if a.val = 0 then 0 else a.val - d.val + 1, by split_ifs <;> omega⟩,
            ⟨b.val - d.val + 1, by omega⟩, ⟨c.val - d.val + 1, by omega⟩),
            Fin.lt_def.mpr (by dsimp only; split_ifs <;> omega),
            Fin.lt_def.mpr (by dsimp only; omega)⟩
        have hlift : liftLeftRegion hd τL = ⟨(a, b, c), hab, hbc⟩ := by
          unfold liftLeftRegion; apply Subtype.ext; rw [OrientedRegion.val_mk']
          refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
          · rw [val_leftSubVert]; dsimp only [τL]; by_cases ha0 : a.val = 0; · simp [ha0]
            simp only [ha0, ↓reduceIte, Nat.add_one_ne_zero]; omega
          · simp only [val_leftSubVert, τL, Nat.add_one_ne_zero, ↓reduceIte]; omega
          · simp only [val_leftSubVert, τL, Nat.add_one_ne_zero, ↓reduceIte]; omega
        exact mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨τL, (liftLeftRegion_mem_regions δ τL).mp (hlift ▸ hτ), hlift⟩))
      · have ha0 : a.val ≠ 0 := by omega
        have hb0 : b.val ≠ 0 := by omega
        by_cases hcd : c.val = d.val
        · let τR : OrientedRegion d.val :=
            ⟨(⟨0, by omega⟩, ⟨a.val, by omega⟩, ⟨b.val, by omega⟩),
              Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩
          have hlift : liftRightRegion (d := d) τR = ⟨(a, b, c), hab, hbc⟩ := by
            unfold liftRightRegion; dsimp only [τR]; split_ifs with h0; swap; · exact (h0 rfl).elim
            exact Subtype.ext (Prod.ext (Fin.ext (by simp [val_rightSubVert, ha0]))
              (Prod.ext (Fin.ext (by simp [val_rightSubVert, hb0]))
                (Fin.ext (by simp [val_rightSubVert, hcd]))))
          exact mem_union_right _
            (mem_image.mpr ⟨τR, (liftRightRegion_mem_regions δ τR).mp (hlift ▸ hτ), hlift⟩)
        · let τR : OrientedRegion d.val :=
            ⟨(⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩),
              Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩
          have hlift : liftRightRegion (d := d) τR = ⟨(a, b, c), hab, hbc⟩ := by
            unfold liftRightRegion; dsimp only [τR]; split_ifs with h0; · exact (ha0 h0).elim
            exact Subtype.ext (Prod.ext (Fin.ext (by simp [val_rightSubVert, ha0]))
              (Prod.ext (Fin.ext (by simp [val_rightSubVert, hb0]))
                (Fin.ext (by simp [val_rightSubVert, show c.val ≠ 0 by omega]))))
          exact mem_union_right _
            (mem_image.mpr ⟨τR, (liftRightRegion_mem_regions δ τR).mp (hlift ▸ hτ), hlift⟩)
  · rcases mem_union.mp hmem with hBL | hR
    · rcases mem_union.mp hBL with hB | hL
      · exact mem_singleton.mp hB ▸ δ.baseRegion_mem_regions
      · obtain ⟨τL, hτL, rfl⟩ := mem_image.mp hL; exact (liftLeftRegion_mem_regions δ τL).mpr hτL
    · obtain ⟨τR, hτR, rfl⟩ := mem_image.mp hR; exact (liftRightRegion_mem_regions δ τR).mpr hτR
private lemma regions_eq_empty_of_lt_three {n : ℕ} (hn : n < 3) (δ : ChordalDecomposition n) :
    δ.regions = ∅ := by
  rw [eq_empty_iff_forall_notMem]; rintro ⟨⟨a, b, c⟩, hab, hbc⟩ _
  have := a.isLt; have := b.isLt; have := c.isLt
  have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
/-- Every chordal decomposition of an `n`-gon (`2 ≤ n`) has `n - 2` oriented regions. -/
theorem card_regions : ∀ {n : ℕ} (_ : 2 ≤ n) (δ : ChordalDecomposition n), δ.regions.card = n - 2
  | 0, hn, _ | 1, hn, _ => by omega
  | 2, _, δ => by rw [regions_eq_empty_of_lt_three (by omega), card_empty]
  | m + 3, _, δ => by
    have hd := δ.baseApex_spec.1; have hdlt := δ.baseApex.isLt
    obtain ⟨hun, hB_L, hB_R, hLR⟩ := δ.regions_eq_union
    rw [hun, card_union_of_disjoint (disjoint_union_left.mpr ⟨by simp [hB_R], hLR⟩),
      card_union_of_disjoint (by simp [hB_L]), card_singleton,
      card_image_of_injective _ (liftLeftRegion_injective hd),
      card_image_of_injective _ liftRightRegion_injective,
      card_regions (by omega) δ.leftDecomp, card_regions (by omega) δ.rightDecomp]; omega
termination_by n => n
decreasing_by all_goals have := δ.baseApex_spec.1; have := δ.baseApex.isLt; omega
private lemma card_regions_filter_edge {m : ℕ} (δ : ChordalDecomposition (m + 3))
    (e : Sym2 (Fin (m + 3))) :
    (δ.regions.filter fun τ ↦ e ∈ τ.sides).card =
      (if e ∈ δ.baseRegion.sides then 1 else 0) +
      (δ.leftDecomp.regions.filter fun τ ↦ e ∈ (liftLeftRegion δ.baseApex_spec.1 τ).sides).card +
      (δ.rightDecomp.regions.filter fun τ ↦ e ∈ (liftRightRegion τ).sides).card := by
  have hd := δ.baseApex_spec.1; obtain ⟨hun, hB_L, hB_R, hLR⟩ := δ.regions_eq_union
  have hd1 : Disjoint ({δ.baseRegion} : Finset _)
      (δ.leftDecomp.regions.image (liftLeftRegion hd)) := by simp [hB_L]
  have hd2 : Disjoint ({δ.baseRegion} ∪ δ.leftDecomp.regions.image (liftLeftRegion hd))
      (δ.rightDecomp.regions.image (liftRightRegion (d := δ.baseApex))) :=
    disjoint_union_left.mpr ⟨by simp [hB_R], hLR⟩
  rw [hun, filter_union, card_union_of_disjoint (hd2.mono (filter_subset _ _) (filter_subset _ _)),
    filter_union, card_union_of_disjoint (hd1.mono (filter_subset _ _) (filter_subset _ _)),
    filter_singleton, filter_image, filter_image,
    card_image_of_injective _ (liftLeftRegion_injective hd),
    card_image_of_injective _ liftRightRegion_injective]; split_ifs <;> simp
private lemma filter_lift_zero {m k : ℕ} (S : Finset (OrientedRegion k))
    (f : Fin k → Fin (m + 3)) (liftR : OrientedRegion k → OrientedRegion (m + 3))
    (hsides : ∀ τ, (liftR τ).sides = τ.sides.image (Sym2.map f))
    (p : Sym2 (Fin (m + 3))) (hp : ∀ x : Sym2 (Fin k), x.map f ≠ p) :
    (S.filter fun τ ↦ p ∈ (liftR τ).sides).card = 0 :=
  card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ by
    obtain ⟨x, _, hxp⟩ := mem_image.mp (hsides τ ▸ (mem_filter.mp hτ).2); exact hp x hxp)
private lemma filter_lift_card {m k : ℕ} (S : Finset (OrientedRegion k))
    (f : Fin k → Fin (m + 3)) (hf : Function.Injective f)
    (liftR : OrientedRegion k → OrientedRegion (m + 3))
    (hsides : ∀ τ, (liftR τ).sides = τ.sides.image (Sym2.map f)) (q : Sym2 (Fin k)) :
    (S.filter fun τ ↦ q.map f ∈ (liftR τ).sides).card = (S.filter fun τ ↦ q ∈ τ.sides).card := by
  congr 1; ext τ; simp only [mem_filter, hsides, mem_image]
  exact ⟨fun ⟨h1, x, hx, hxq⟩ ↦ ⟨h1, (Sym2.map.injective hf hxq) ▸ hx⟩,
    fun ⟨h1, hq⟩ ↦ ⟨h1, q, hq, rfl⟩⟩
private lemma sub_edge_filter_card {m k : ℕ} (δ : ChordalDecomposition (m + 3))
    (δS : ChordalDecomposition k) (hk2 : 2 ≤ k) (f : Fin k → Fin (m + 3))
    (e₀ : Sym2 (Fin (m + 3))) {q : Sym2 (Fin k)} (hq_full : q ∈ δS.fullGraph.edgeSet)
    (hq01 : (s(⟨0, by omega⟩, ⟨1, by omega⟩) : Sym2 (Fin k)).map f = e₀)
    (hB_iff : q.map f ∈ δ.baseRegion.sides ↔ q.map f = e₀)
    (hch_iff : q ∈ δS.chords ↔ q.map f ∈ δ.chords.erase e₀) (he₀_ch : 3 ≤ k ↔ e₀ ∈ δ.chords)
    (ih : 3 ≤ k →
      (q ∈ (cycleGraph k).edgeSet → (δS.regions.filter fun τ ↦ q ∈ τ.sides).card = 1) ∧
      (q ∈ δS.chords → (δS.regions.filter fun τ ↦ q ∈ τ.sides).card = 2)) :
    (q.map f ∈ (cycleGraph (m + 3)).edgeSet →
      (if q.map f ∈ δ.baseRegion.sides then 1 else 0) +
        (δS.regions.filter fun τ ↦ q ∈ τ.sides).card = 1) ∧
    (q.map f ∈ δ.chords →
      (if q.map f ∈ δ.baseRegion.sides then 1 else 0) +
        (δS.regions.filter fun τ ↦ q ∈ τ.sides).card = 2) := by
  by_cases hk3 : 3 ≤ k
  · by_cases he0 : q.map f = e₀
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (hB_iff.mpr he0)).elim]
      refine ⟨fun hcyc ↦ ((isPolygonChord_iff.mp (δ.isChord _ (he₀_ch.mp hk3))).2
        (he0 ▸ hcyc)).elim, fun _ ↦ ?_⟩
      rw [(ih hk3).1 (((δS.mem_edgeSet_fullGraph q).mp hq_full).resolve_right
        fun hqch ↦ (mem_erase.mp (hch_iff.mp hqch)).1 he0)]
    · rw [ite_eq_right_iff.mpr fun h ↦ (he0 (hB_iff.mp h)).elim, zero_add]
      exact ⟨fun hcyc ↦ (ih hk3).1 (((δS.mem_edgeSet_fullGraph q).mp hq_full).resolve_right
          fun hqch ↦ (isPolygonChord_iff.mp (δ.isChord _ (mem_erase.mp (hch_iff.mp hqch)).2)).2
            hcyc),
        fun hch ↦ (ih hk3).2 (hch_iff.mpr (mem_erase.mpr ⟨he0, hch⟩))⟩
  · obtain ⟨a, b, hab, rfl⟩ := exists_lt_mk_of_not_isDiag (not_isDiag_of_edge hq_full)
    have ha := a.isLt; have hb := b.isLt; have : a.val < b.val := hab
    have hq_eq : s(a, b) = (s(⟨0, by omega⟩, ⟨1, by omega⟩) : Sym2 (Fin k)) :=
      congrArg₂ Sym2.mk (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    have he0 : s(a, b).map f = e₀ := hq_eq ▸ hq01
    rw [ite_eq_left_iff.mpr fun h ↦ (h (hB_iff.mpr he0)).elim,
      regions_eq_empty_of_lt_three (by omega) δS, filter_empty, card_empty]
    exact ⟨fun _ ↦ rfl, fun hch ↦ (hk3 (he₀_ch.mpr (he0 ▸ hch))).elim⟩
private lemma card_regions_of_edge_aux : ∀ {n : ℕ} (_ : 3 ≤ n) (δ : ChordalDecomposition n)
    (e : Sym2 (Fin n)),
    (e ∈ (cycleGraph n).edgeSet → (δ.regions.filter fun τ ↦ e ∈ τ.sides).card = 1) ∧
    (e ∈ δ.chords → (δ.regions.filter fun τ ↦ e ∈ τ.sides).card = 2)
  | 0, hn, _, _ | 1, hn, _, _ | 2, hn, _, _ => by omega
  | m + 3, _, δ, e => by
    by_cases he : e ∈ δ.fullGraph.edgeSet
    · set d := δ.baseApex; have hd := δ.baseApex_spec.1; have hdlt := d.isLt
      have hinjL := (leftSubVert_strictMono (d := d) (by omega)).injective
      have hinjR := rightSubVert_injective d; rw [card_regions_filter_edge]
      rcases fullGraph_edge_trichotomy δ he with rfl | ⟨q, hq_full, rfl⟩ | ⟨q, hq_full, rfl⟩
      · rw [filter_lift_zero _ _ _ (liftLeftRegion_sides hd) _
            (fun x hx ↦ map_leftSubVert_ne_one_mk hd 0 x (by rwa [Sym2.eq_swap])),
          filter_lift_zero _ _ _ liftRightRegion_sides _ (map_rightSubVert_ne_zero_mk hd 1)]
        exact ⟨fun _ ↦ by simp, fun hc ↦ (δ.zero_one_not_mem_chords hc).elim⟩
      · have hnd := not_isDiag_of_edge hq_full
        rw [filter_lift_zero _ _ _ liftRightRegion_sides _ (fun x hx ↦ left_right_map_ne hnd
            (by rw [← sym2_map_isDiag_iff hinjR, hx, sym2_map_isDiag_iff hinjL]; exact hnd)
            hx.symm), add_zero, filter_lift_card _ _ hinjL _ (liftLeftRegion_sides hd)]
        exact sub_edge_filter_card δ δ.leftDecomp (by omega) (leftSubVert d) s(0, d) hq_full
          (map_left_zero_one hd) ⟨fun hm ↦ ((δ.mem_sides_baseRegion _).mp hm).elim
            (fun h ↦ (map_leftSubVert_ne_one_mk hd 0 q (by rwa [Sym2.eq_swap])).elim)
            (fun h ↦ h.elim (fun h1 ↦ (map_leftSubVert_ne_one_mk hd d q h1).elim) id),
           fun h ↦ h ▸ (δ.mem_sides_baseRegion _).mpr (by simp [d])⟩
          (mem_chords_leftDecomp δ q) δ.three_le_left_iff
          (fun hk ↦ card_regions_of_edge_aux hk δ.leftDecomp q)
      · have hnd := not_isDiag_of_edge hq_full
        rw [filter_lift_zero _ _ _ (liftLeftRegion_sides hd) _ (fun x hx ↦ left_right_map_ne
            (by rw [← sym2_map_isDiag_iff hinjL, hx, sym2_map_isDiag_iff hinjR]; exact hnd)
            hnd hx), add_zero, filter_lift_card _ _ hinjR _ liftRightRegion_sides]
        exact sub_edge_filter_card δ δ.rightDecomp (by omega) (rightSubVert d) s(1, d) hq_full
          (map_right_zero_one hd) ⟨fun hm ↦ ((δ.mem_sides_baseRegion _).mp hm).elim
            (fun h ↦ (map_rightSubVert_ne_zero_mk hd 1 q h).elim)
            (fun h ↦ h.elim id (fun h0 ↦ (map_rightSubVert_ne_zero_mk hd d q h0).elim)),
           fun h ↦ h ▸ (δ.mem_sides_baseRegion _).mpr (by simp [d])⟩
          (mem_chords_rightDecomp δ q) δ.three_le_right_iff
          (fun hk ↦ card_regions_of_edge_aux hk δ.rightDecomp q)
    · rw [mem_edgeSet_fullGraph] at he
      exact ⟨fun h ↦ (he (Or.inl h)).elim, fun h ↦ (he (Or.inr h)).elim⟩
termination_by n => n
decreasing_by all_goals have := δ.baseApex_spec.1; have := δ.baseApex.isLt; omega

/-- Every external boundary edge `s(i, finRotate n i)` belongs to a unique `τ ∈ δ.regions`. -/
theorem existsUnique_region_of_boundary_edge {n : ℕ} (hn : 3 ≤ n) (δ : ChordalDecomposition n)
    (i : Fin n) :
    ∃! τ : OrientedRegion n, τ ∈ δ.regions ∧ s(i, finRotate n i) ∈ τ.sides := by
  have hadj : s(i, finRotate n i) ∈ (cycleGraph n).edgeSet := by
    match n, hn, δ, i with
    | m + 3, _, _, i =>
      rw [mem_edgeSet, cycleGraph_adj]
      have hrot : finRotate (m + 3) i = i + 1 := by
        ext; rw [coe_finRotate, Fin.val_add, val_one_fin]; have hi := i.isLt
        by_cases hlast : i = Fin.last (m + 2); · subst hlast; simp [Fin.last]
        have : i.val ≠ m + 2 := fun h ↦ hlast (Fin.ext h)
        simp only [hlast, ↓reduceIte]; exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hrot]; right; simp
  obtain ⟨τ, hτ⟩ := card_eq_one.mp ((card_regions_of_edge_aux hn δ s(i, finRotate n i)).1 hadj)
  exact ⟨τ, mem_filter.mp (hτ.symm ▸ mem_singleton_self τ),
    fun τ' hτ' ↦ mem_singleton.mp (hτ ▸ mem_filter.mpr hτ')⟩

/-- Every internal chord `e ∈ δ.chords` belongs to two distinct regions of `δ.regions`. -/
theorem card_regions_of_mem_chords {n : ℕ} (hn : 3 ≤ n) (δ : ChordalDecomposition n)
    {e : Sym2 (Fin n)} (he : e ∈ δ.chords) :
    (δ.regions.filter fun τ ↦ e ∈ τ.sides).card = 2 := by
  exact (card_regions_of_edge_aux hn δ e).2 he
/-- For `n < 6`, every oriented region `τ ∈ δ.regions` has at least one external boundary side in
`(SimpleGraph.cycleGraph n).edgeSet`. -/
theorem exists_external_side_of_lt_six {n : ℕ} (hn : n < 6) (δ : ChordalDecomposition n)
    {τ : OrientedRegion n} (hτ : τ ∈ δ.regions) :
    ∃ e ∈ τ.sides, e ∈ (cycleGraph n).edgeSet := by
  by_contra hnone; push Not at hnone
  have hsub : τ.sides ⊆ δ.chords := fun e he ↦ ((δ.mem_edgeSet_fullGraph e).mp
    ((δ.mem_regions_iff_sides_subset τ).mp hτ e he)).resolve_left (hnone e he)
  have hs : τ.sides = {s(τ.1.1, τ.1.2.1), s(τ.1.2.1, τ.1.2.2), s(τ.1.1, τ.1.2.2)} := by ext; simp
  have : τ.1.1.val < τ.1.2.1.val := τ.2.1; have : τ.1.2.1.val < τ.1.2.2.val := τ.2.2
  have hcard : τ.sides.card = 3 := by
    rw [hs, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      (simp only [mem_insert, mem_singleton, Sym2.eq_iff, Fin.ext_iff]; omega)
  have hle := card_le_card hsub; rw [hcard, δ.card_chords] at hle; omega
end ChordalDecomposition

/-! ### Word-Indexed Recursive Procedure (`\tau^\Lambda`) -/

/-- Binary branching direction (`L` or `R`) in a coproduct parsing tree. -/
inductive ParseDir where
  /-- Left branch (`L`), selecting the subpolygon `[0, d, d+1, ..., r]`. -/
  | left
  /-- Right branch (`R`), selecting the subpolygon `[d, 1, 2, ..., d-1]`. -/
  | right
  deriving DecidableEq
/-- Finite enumeration of `{ParseDir.left, ParseDir.right}`. -/
instance instFintypeParseDir : Fintype ParseDir where
  elems := {.left, .right}
  complete x := by cases x <;> simp
/-- Predicate asserting that a direction word `w : List ParseDir` addresses an internal node of the
rooted binary parsing tree `t : BinaryTree Unit`. -/
def ParseTreeValidWord : BinaryTree Unit → List ParseDir → Prop
  | .nil, _ => False
  | .node () _ _, [] => True
  | .node () l _, .left :: w => ParseTreeValidWord l w
  | .node () _ r, .right :: w => ParseTreeValidWord r w
/-- No direction word is valid on the empty tree `.nil`. -/
@[simp] theorem not_parseTreeValidWord_nil (w : List ParseDir) : ¬ ParseTreeValidWord .nil w := by
  simp [ParseTreeValidWord]
/-- The empty direction word `[]` is valid at the root of `.node () l r`. -/
@[simp] theorem parseTreeValidWord_node_nil (l r : BinaryTree Unit) :
    ParseTreeValidWord (.node () l r) [] := by simp [ParseTreeValidWord]
/-- Validity of `.left :: w` on `.node () l r` reduces to validity of `w` on `l`. -/
@[simp] theorem parseTreeValidWord_node_cons_left (l r : BinaryTree Unit) (w : List ParseDir) :
    ParseTreeValidWord (.node () l r) (.left :: w) ↔ ParseTreeValidWord l w := by rfl
/-- Validity of `.right :: w` on `.node () l r` reduces to validity of `w` on `r`. -/
@[simp] theorem parseTreeValidWord_node_cons_right (l r : BinaryTree Unit) (w : List ParseDir) :
    ParseTreeValidWord (.node () l r) (.right :: w) ↔ ParseTreeValidWord r w := by rfl
/-- Finset of all valid internal-node direction words of a binary parsing tree `t`. -/
def parseTreeWords : BinaryTree Unit → Finset (List ParseDir)
  | .nil => ∅
  | .node () l r =>
    insert [] ((parseTreeWords l).map ⟨List.cons .left, List.cons_injective⟩ ∪
      (parseTreeWords r).map ⟨List.cons .right, List.cons_injective⟩)
/-- Membership in `parseTreeWords t` characterizes `ParseTreeValidWord t`. -/
@[simp] theorem mem_parseTreeWords : ∀ {t : BinaryTree Unit} {w : List ParseDir},
    w ∈ parseTreeWords t ↔ ParseTreeValidWord t w
  | .nil, _ => by simp [parseTreeWords]
  | .node () _ _, [] => by simp [parseTreeWords]
  | .node () _ _, .left :: _ | .node () _ _, .right :: _ =>
    by simp [parseTreeWords, mem_parseTreeWords]
private lemma card_parseTreeWords : ∀ t : BinaryTree Unit, (parseTreeWords t).card = t.numNodes
  | .nil => by simp [parseTreeWords, BinaryTree.numNodes]
  | .node () l r => by
    rw [parseTreeWords, card_insert_of_notMem (by simp),
      card_union_of_disjoint (by rw [Finset.disjoint_left]; simp),
      card_map, card_map, card_parseTreeWords l, card_parseTreeWords r, BinaryTree.numNodes]
/-- Decidability of `ParseTreeValidWord t`. -/
instance instDecidablePredParseTreeValidWord (t : BinaryTree Unit) :
    DecidablePred (ParseTreeValidWord t) :=
  fun w ↦ decidable_of_iff (w ∈ parseTreeWords t) mem_parseTreeWords
/-- Finite enumeration of valid parsing-tree node words `{ w // ParseTreeValidWord t w }`. -/
instance instFintypeParseTreeValidWord (t : BinaryTree Unit) :
    Fintype { w : List ParseDir // ParseTreeValidWord t w } :=
  Fintype.ofEquiv ↥(parseTreeWords t) (Equiv.subtypeEquivRight fun _ ↦ mem_parseTreeWords)

namespace ChordalDecomposition
private lemma not_validWord_of_lt_three : ∀ {n : ℕ} (_ : n < 3) (δ : ChordalDecomposition n)
    (w : List ParseDir), ¬ ParseTreeValidWord (δ.toBinaryTree n) w
  | 0, _, _, _ | 1, _, _, _ | 2, _, _, _ => by simp
  | _ + 3, hn, _, _ => by omega
/-- Word-indexed recursive region selection (`\tau^\Lambda`), mapping each valid node word `w` of
`δ.toBinaryTree n` to its corresponding oriented triangular region in `δ`. -/
def regionAt : ∀ {n : ℕ} (δ : ChordalDecomposition n) (w : List ParseDir),
    ParseTreeValidWord (δ.toBinaryTree n) w → OrientedRegion n
  | 0, _, _, hw | 1, _, _, hw | 2, _, _, hw =>
    False.elim (by exact not_validWord_of_lt_three (by omega) _ _ hw)
  | _ + 3, δ, [], _ => δ.baseRegion
  | _ + 3, δ, .left :: w, hw => liftLeftRegion δ.baseApex_spec.1 (δ.leftDecomp.regionAt w
      (by rwa [toBinaryTree_add_three, parseTreeValidWord_node_cons_left] at hw))
  | _ + 3, δ, .right :: w, hw => liftRightRegion (δ.rightDecomp.regionAt w
      (by rwa [toBinaryTree_add_three, parseTreeValidWord_node_cons_right] at hw))
termination_by n => n
decreasing_by all_goals have := δ.baseApex_spec.1; have := δ.baseApex.isLt; omega
/-- At the empty word `[]`, `δ.regionAt` selects `δ.baseRegion` (`\tau^\varnothing`). -/
@[simp] theorem regionAt_nil {m : ℕ} (δ : ChordalDecomposition (m + 3))
    (hw : ParseTreeValidWord (δ.toBinaryTree (m + 3)) []) :
    δ.regionAt [] hw = δ.baseRegion := by rw [regionAt]
/-- At `.left :: w`, `δ.regionAt` lifts the region selected by `w` in `δ.leftDecomp`. -/
@[simp] theorem regionAt_cons_left {m : ℕ} (δ : ChordalDecomposition (m + 3)) (w : List ParseDir)
    (hw : ParseTreeValidWord (δ.toBinaryTree (m + 3)) (.left :: w)) :
    δ.regionAt (.left :: w) hw = liftLeftRegion δ.baseApex_spec.1 (δ.leftDecomp.regionAt w
      (by rwa [toBinaryTree_add_three, parseTreeValidWord_node_cons_left] at hw)) := by
  rw [regionAt]
/-- At `.right :: w`, `δ.regionAt` lifts the region selected by `w` in `δ.rightDecomp`. -/
@[simp] theorem regionAt_cons_right {m : ℕ} (δ : ChordalDecomposition (m + 3)) (w : List ParseDir)
    (hw : ParseTreeValidWord (δ.toBinaryTree (m + 3)) (.right :: w)) :
    δ.regionAt (.right :: w) hw = liftRightRegion (δ.rightDecomp.regionAt w
      (by rwa [toBinaryTree_add_three, parseTreeValidWord_node_cons_right] at hw)) := by
  rw [regionAt]
/-- Every oriented region selected by `δ.regionAt` belongs to `δ.regions`. -/
theorem regionAt_mem_regions : ∀ {n : ℕ} (δ : ChordalDecomposition n) (w : List ParseDir)
    (hw : ParseTreeValidWord (δ.toBinaryTree n) w), δ.regionAt w hw ∈ δ.regions
  | 0, _, _, hw | 1, _, _, hw | 2, _, _, hw => by
    exact (not_validWord_of_lt_three (by omega) _ _ hw).elim
  | _ + 3, δ, [], _ => by rw [regionAt_nil]; exact δ.baseRegion_mem_regions
  | _ + 3, δ, .left :: w, _ => by
    rw [regionAt_cons_left, liftLeftRegion_mem_regions]; exact δ.leftDecomp.regionAt_mem_regions w _
  | _ + 3, δ, .right :: w, _ => by
    rw [regionAt_cons_right, liftRightRegion_mem_regions]
    exact δ.rightDecomp.regionAt_mem_regions w _
termination_by n => n
decreasing_by all_goals have := δ.baseApex_spec.1; have := δ.baseApex.isLt; omega
private lemma regionAt_eq_baseRegion_iff {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    ∀ (w : List ParseDir) (hw : ParseTreeValidWord (δ.toBinaryTree (m + 3)) w),
    δ.regionAt w hw = δ.baseRegion ↔ w = []
  | [], _ => by simp
  | .left :: u, _ => ⟨fun h ↦ (δ.regions_eq_union.2.1
      (mem_image.mpr ⟨_, δ.leftDecomp.regionAt_mem_regions u _, by simpa using h⟩)).elim, by simp⟩
  | .right :: u, _ => ⟨fun h ↦ (δ.regions_eq_union.2.2.1
      (mem_image.mpr ⟨_, δ.rightDecomp.regionAt_mem_regions u _, by simpa using h⟩)).elim, by simp⟩
private lemma regionAt_injective : ∀ {n : ℕ} (δ : ChordalDecomposition n) (w₁ w₂ : List ParseDir)
    (hw₁ : ParseTreeValidWord (δ.toBinaryTree n) w₁)
    (hw₂ : ParseTreeValidWord (δ.toBinaryTree n) w₂),
    δ.regionAt w₁ hw₁ = δ.regionAt w₂ hw₂ → w₁ = w₂
  | 0, _, _, _, hw₁, _, _ | 1, _, _, _, hw₁, _, _ | 2, _, _, _, hw₁, _, _ =>
    (not_validWord_of_lt_three (by omega) _ _ hw₁).elim
  | _ + 3, δ, [], w₂, _, hw₂, heq =>
    ((δ.regionAt_eq_baseRegion_iff w₂ hw₂).mp (by simpa using heq.symm)).symm
  | _ + 3, δ, w₁, [], hw₁, _, heq => (δ.regionAt_eq_baseRegion_iff w₁ hw₁).mp (by simpa using heq)
  | _ + 3, δ, .left :: u₁, .left :: u₂, _, _, heq => congrArg (List.cons .left)
      (δ.leftDecomp.regionAt_injective u₁ u₂ _ _ (liftLeftRegion_injective _ (by simpa using heq)))
  | _ + 3, δ, .right :: u₁, .right :: u₂, _, _, heq => congrArg (List.cons .right)
      (δ.rightDecomp.regionAt_injective u₁ u₂ _ _ (liftRightRegion_injective (by simpa using heq)))
  | _ + 3, δ, .left :: u₁, .right :: u₂, _, _, heq =>
    (Finset.disjoint_left.mp δ.regions_eq_union.2.2.2
      (mem_image.mpr ⟨_, δ.leftDecomp.regionAt_mem_regions u₁ _, rfl⟩)
      (mem_image.mpr ⟨_, δ.rightDecomp.regionAt_mem_regions u₂ _, by simpa using heq.symm⟩)).elim
  | _ + 3, δ, .right :: u₁, .left :: u₂, _, _, heq =>
    (Finset.disjoint_left.mp δ.regions_eq_union.2.2.2
      (mem_image.mpr ⟨_, δ.leftDecomp.regionAt_mem_regions u₂ _, rfl⟩)
      (mem_image.mpr ⟨_, δ.rightDecomp.regionAt_mem_regions u₁ _, by simpa using heq⟩)).elim
termination_by n => n
decreasing_by all_goals have := δ.baseApex_spec.1; have := δ.baseApex.isLt; omega
/-- Bijection between valid parsing-tree node words
`{ w // ParseTreeValidWord (δ.toBinaryTree n) w }` and the oriented regions `↥δ.regions` of `δ`. -/
noncomputable def regionAtEquiv {n : ℕ} (δ : ChordalDecomposition n) :
    { w : List ParseDir // ParseTreeValidWord (δ.toBinaryTree n) w } ≃ ↥δ.regions :=
  Equiv.ofBijective (fun w ↦ ⟨δ.regionAt w.1 w.2, δ.regionAt_mem_regions w.1 w.2⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun u v h ↦ Subtype.ext (δ.regionAt_injective u.1 v.1 u.2 v.2 (congrArg Subtype.val h)), ?_⟩
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_parseTreeWords).symm,
      Fintype.card_coe, card_parseTreeWords, Fintype.card_coe]
    match n, δ with
    | 0, δ | 1, δ => simp [regions_eq_empty_of_lt_three (by omega) δ, BinaryTree.numNodes]
    | _ + 2, δ => rw [numNodes_toBinaryTree (by omega) δ, card_regions (by omega) δ]
/-- Underlying oriented region of `δ.regionAtEquiv w`. -/
@[simp] theorem coe_regionAtEquiv {n : ℕ} (δ : ChordalDecomposition n)
    (w : { w : List ParseDir // ParseTreeValidWord (δ.toBinaryTree n) w }) :
    (δ.regionAtEquiv w).1 = δ.regionAt w.1 w.2 := by rfl
end ChordalDecomposition

/-! ### Topological Duality Between Parsing Trees and Region Decompositions -/

/-- Parent-child adjacency graph on the valid internal-node words of a binary parsing tree `t`. -/
def parseTreeAdjGraph (t : BinaryTree Unit) :
    SimpleGraph { w : List ParseDir // ParseTreeValidWord t w } where
  Adj u v := ∃ dir : ParseDir, v.1 = u.1 ++ [dir] ∨ u.1 = v.1 ++ [dir]
  symm := ⟨fun _ _ ⟨dir, h⟩ ↦ ⟨dir, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ by
    rcases h with h | h <;> (have := congrArg List.length h; simp at this)⟩
/-- Adjacency criterion in `parseTreeAdjGraph t`. -/
@[simp] theorem parseTreeAdjGraph_adj (t : BinaryTree Unit)
    (u v : { w : List ParseDir // ParseTreeValidWord t w }) :
    (parseTreeAdjGraph t).Adj u v ↔
      ∃ dir : ParseDir, v.1 = u.1 ++ [dir] ∨ u.1 = v.1 ++ [dir] := by rfl

namespace ChordalDecomposition
/-- Dual graph on the oriented triangular regions `↥δ.regions` of `δ`, in which two distinct
regions are adjacent iff they share an internal chord `e ∈ δ.chords`. -/
def regionDualGraph {n : ℕ} (δ : ChordalDecomposition n) : SimpleGraph ↥δ.regions where
  Adj τ₁ τ₂ := τ₁ ≠ τ₂ ∧ ∃ e ∈ δ.chords, e ∈ τ₁.1.sides ∧ e ∈ τ₂.1.sides
  symm := ⟨fun _ _ ⟨hne, e, he, h1, h2⟩ ↦ ⟨hne.symm, e, he, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
/-- Adjacency criterion in `δ.regionDualGraph`. -/
@[simp] theorem regionDualGraph_adj {n : ℕ} (δ : ChordalDecomposition n) (τ₁ τ₂ : ↥δ.regions) :
    δ.regionDualGraph.Adj τ₁ τ₂ ↔
      τ₁ ≠ τ₂ ∧ ∃ e ∈ δ.chords, e ∈ τ₁.1.sides ∧ e ∈ τ₂.1.sides := by rfl
private lemma three_le_of_validWord {n : ℕ} {δ : ChordalDecomposition n} {w : List ParseDir}
    (hw : ParseTreeValidWord (δ.toBinaryTree n) w) : 3 ≤ n := by
  by_contra h; exact not_validWord_of_lt_three (by omega) δ w hw
private lemma zero_one_side_unique {n : ℕ} (hn : 3 ≤ n) (δ : ChordalDecomposition n)
    {τ₁ τ₂ : OrientedRegion n} (hτ₁ : τ₁ ∈ δ.regions) (hτ₂ : τ₂ ∈ δ.regions)
    (hs₁ : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ τ₁.sides)
    (hs₂ : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ τ₂.sides) : τ₁ = τ₂ :=
  Finset.card_le_one.mp (le_of_eq ((card_regions_of_edge_aux hn δ _).1
    (zero_one_mem_cycleGraph hn))) τ₁ (mem_filter.mpr ⟨hτ₁, hs₁⟩) τ₂ (mem_filter.mpr ⟨hτ₂, hs₂⟩)
private lemma zero_one_mem_regionAt_sides_iff : ∀ {n : ℕ} (hn : 3 ≤ n) (δ : ChordalDecomposition n)
    (u : List ParseDir) (hu : ParseTreeValidWord (δ.toBinaryTree n) u),
    s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ (δ.regionAt u hu).sides ↔ u = []
  | 0, hn, _, _, _ | 1, hn, _, _, _ | 2, hn, _, _, _ => by omega
  | k + 3, _, δ, u, hu => by
    have he01 : (s(⟨0, by omega⟩, ⟨1, by omega⟩) : Sym2 (Fin (k + 3))) = s(0, 1) :=
      congrArg₂ Sym2.mk (Fin.ext (by simp)) (Fin.ext (by rw [val_one_fin]))
    have hnil : ParseTreeValidWord (δ.toBinaryTree (k + 3)) [] := by simp
    have hB : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ (δ.regionAt [] hnil).sides := by
      rw [he01, regionAt_nil, mem_sides_baseRegion]; exact Or.inl rfl
    exact ⟨fun hs ↦ δ.regionAt_injective u [] hu hnil (zero_one_side_unique (by omega) δ
      (δ.regionAt_mem_regions u hu) (δ.regionAt_mem_regions [] hnil) hs hB), fun h ↦ h ▸ hB⟩
private lemma base_lift_dualAdj_iff {m k : ℕ} (δ : ChordalDecomposition (m + 3))
    (δS : ChordalDecomposition k) (f : Fin k → Fin (m + 3)) (hf : Function.Injective f)
    (liftR : OrientedRegion k → OrientedRegion (m + 3))
    (hlift_sides : ∀ τ, (liftR τ).sides = τ.sides.image (Sym2.map f))
    (hB_not : δ.baseRegion ∉ δS.regions.image liftR) (e₀ e₁ : Sym2 (Fin (m + 3)))
    (hB_sides : ∀ e, e ∈ δ.baseRegion.sides ↔ e = s(0, 1) ∨ e = e₀ ∨ e = e₁)
    (h_ne : ∀ q : Sym2 (Fin k), q.map f ≠ e₁) (he₀_ch : 3 ≤ k → e₀ ∈ δ.chords)
    (hq01 : ∀ hk : 3 ≤ k, (s(⟨0, by omega⟩, ⟨1, by omega⟩) : Sym2 (Fin k)).map f = e₀)
    (u : List ParseDir) (hu : ParseTreeValidWord (δS.toBinaryTree k) u) :
    (δ.baseRegion ≠ liftR (δS.regionAt u hu) ∧
      ∃ e ∈ δ.chords, e ∈ δ.baseRegion.sides ∧ e ∈ (liftR (δS.regionAt u hu)).sides) ↔ u = [] := by
  have hk : 3 ≤ k := three_le_of_validWord hu; rw [← zero_one_mem_regionAt_sides_iff hk δS u hu]
  refine ⟨fun ⟨_, e, hec, heB, heS⟩ ↦ ?_, fun h01 ↦
    ⟨fun heq ↦ hB_not (mem_image.mpr ⟨_, δS.regionAt_mem_regions u hu, heq.symm⟩), e₀, he₀_ch hk,
      (hB_sides e₀).mpr (Or.inr (Or.inl rfl)), hlift_sides _ ▸ mem_image.mpr ⟨_, h01, hq01 hk⟩⟩⟩
  obtain ⟨q, hq, rfl⟩ := mem_image.mp (hlift_sides _ ▸ heS)
  rcases (hB_sides _).mp heB with h01 | he0 | he1
  · exact (δ.zero_one_not_mem_chords (h01 ▸ hec)).elim
  · rwa [Sym2.map.injective hf (he0.trans (hq01 hk).symm)] at hq
  · exact (h_ne q he1).elim
private lemma sub_lift_dualAdj_iff {m k : ℕ} (δ : ChordalDecomposition (m + 3))
    (δS : ChordalDecomposition k) (f : Fin k → Fin (m + 3)) (hf : Function.Injective f)
    (liftR : OrientedRegion k → OrientedRegion (m + 3)) (hlift_inj : Function.Injective liftR)
    (hlift_sides : ∀ τ, (liftR τ).sides = τ.sides.image (Sym2.map f)) (e₀ : Sym2 (Fin (m + 3)))
    (hq01 : ∀ hk : 3 ≤ k, (s(⟨0, by omega⟩, ⟨1, by omega⟩) : Sym2 (Fin k)).map f = e₀)
    (hmem_ch : ∀ q, q ∈ δS.chords ↔ q.map f ∈ δ.chords.erase e₀) (u₁ u₂ : List ParseDir)
    (hu₁ : ParseTreeValidWord (δS.toBinaryTree k) u₁)
    (hu₂ : ParseTreeValidWord (δS.toBinaryTree k) u₂) :
    (liftR (δS.regionAt u₁ hu₁) ≠ liftR (δS.regionAt u₂ hu₂) ∧
      ∃ e ∈ δ.chords, e ∈ (liftR (δS.regionAt u₁ hu₁)).sides ∧
        e ∈ (liftR (δS.regionAt u₂ hu₂)).sides) ↔
      (δS.regionAt u₁ hu₁ ≠ δS.regionAt u₂ hu₂ ∧
        ∃ q ∈ δS.chords, q ∈ (δS.regionAt u₁ hu₁).sides ∧ q ∈ (δS.regionAt u₂ hu₂).sides) := by
  have hk : 3 ≤ k := three_le_of_validWord hu₁; simp only [hlift_inj.ne_iff, hlift_sides]
  refine and_congr_right fun hne ↦ ⟨fun ⟨e, hec, h1, h2⟩ ↦ ?_, fun ⟨q, hqc, h1, h2⟩ ↦ ?_⟩
  · obtain ⟨q₁, hq₁, rfl⟩ := mem_image.mp h1; obtain ⟨q₂, hq₂, heq⟩ := mem_image.mp h2
    rw [Sym2.map.injective hf heq] at hq₂
    refine ⟨q₁, (hmem_ch q₁).mpr (mem_erase.mpr ⟨fun he0 ↦ hne ?_, hec⟩), hq₁, hq₂⟩
    rw [Sym2.map.injective hf (he0.trans (hq01 hk).symm)] at hq₁ hq₂
    exact zero_one_side_unique hk δS (δS.regionAt_mem_regions u₁ hu₁)
      (δS.regionAt_mem_regions u₂ hu₂) hq₁ hq₂
  · exact ⟨q.map f, (mem_erase.mp ((hmem_ch q).mp hqc)).2,
      mem_image.mpr ⟨q, h1, rfl⟩, mem_image.mpr ⟨q, h2, rfl⟩⟩
private lemma regionAt_dualAdj_iff : ∀ {n : ℕ} (δ : ChordalDecomposition n)
    (w₁ w₂ : List ParseDir) (hw₁ : ParseTreeValidWord (δ.toBinaryTree n) w₁)
    (hw₂ : ParseTreeValidWord (δ.toBinaryTree n) w₂),
    (δ.regionAt w₁ hw₁ ≠ δ.regionAt w₂ hw₂ ∧
      ∃ e ∈ δ.chords, e ∈ (δ.regionAt w₁ hw₁).sides ∧ e ∈ (δ.regionAt w₂ hw₂).sides) ↔
      ∃ dir : ParseDir, w₂ = w₁ ++ [dir] ∨ w₁ = w₂ ++ [dir]
  | 0, _, _, _, hw₁, _ | 1, _, _, _, hw₁, _ | 2, _, _, _, hw₁, _ =>
    (not_validWord_of_lt_three (by omega) _ _ hw₁).elim
  | m + 3, δ, w₁, w₂, _, _ => by
    set d := δ.baseApex; have hd := δ.baseApex_spec.1; have hdlt := d.isLt
    have hinjL := (leftSubVert_strictMono (d := d) (by omega)).injective
    have hL0 (u : List ParseDir) (hu : ParseTreeValidWord (δ.leftDecomp.toBinaryTree _) u) :=
      base_lift_dualAdj_iff δ δ.leftDecomp (leftSubVert d) hinjL (liftLeftRegion hd)
        (liftLeftRegion_sides hd) δ.regions_eq_union.2.1 s(0, d) s(1, d)
        (fun e ↦ by rw [δ.mem_sides_baseRegion e]; tauto) (map_leftSubVert_ne_one_mk hd d)
        δ.three_le_left_iff.mp (fun _ ↦ map_left_zero_one hd) u hu
    have hR0 (u : List ParseDir) (hu : ParseTreeValidWord (δ.rightDecomp.toBinaryTree _) u) :=
      base_lift_dualAdj_iff δ δ.rightDecomp (rightSubVert d) (rightSubVert_injective d)
        liftRightRegion liftRightRegion_sides δ.regions_eq_union.2.2.1 s(1, d) s(0, d)
        δ.mem_sides_baseRegion (map_rightSubVert_ne_zero_mk hd d)
        δ.three_le_right_iff.mp (fun _ ↦ map_right_zero_one hd) u hu
    have hsymm {τ₁ τ₂ : OrientedRegion (m + 3)} :
        (τ₁ ≠ τ₂ ∧ ∃ e ∈ δ.chords, e ∈ τ₁.sides ∧ e ∈ τ₂.sides) ↔
          (τ₂ ≠ τ₁ ∧ ∃ e ∈ δ.chords, e ∈ τ₂.sides ∧ e ∈ τ₁.sides) :=
      ⟨fun ⟨h, e, hc, h1, h2⟩ ↦ ⟨h.symm, e, hc, h2, h1⟩,
       fun ⟨h, e, hc, h1, h2⟩ ↦ ⟨h.symm, e, hc, h2, h1⟩⟩
    match w₁, w₂ with
    | [], [] => simp
    | [], .left :: u => rw [regionAt_nil, regionAt_cons_left, hL0 u _]; exact
      ⟨fun h ↦ ⟨.left, Or.inl (by simp [h])⟩, fun ⟨_, h⟩ ↦ h.elim (by simp) (by simp)⟩
    | [], .right :: u => rw [regionAt_nil, regionAt_cons_right, hR0 u _]; exact
      ⟨fun h ↦ ⟨.right, Or.inl (by simp [h])⟩, fun ⟨_, h⟩ ↦ h.elim (by simp) (by simp)⟩
    | .left :: u, [] => rw [hsymm, regionAt_nil, regionAt_cons_left, hL0 u _]; exact
      ⟨fun h ↦ ⟨.left, Or.inr (by simp [h])⟩, fun ⟨_, h⟩ ↦ h.elim (by simp) (by simp)⟩
    | .right :: u, [] => rw [hsymm, regionAt_nil, regionAt_cons_right, hR0 u _]; exact
      ⟨fun h ↦ ⟨.right, Or.inr (by simp [h])⟩, fun ⟨_, h⟩ ↦ h.elim (by simp) (by simp)⟩
    | .left :: _, .right :: _ => rw [regionAt_cons_left, regionAt_cons_right]; exact
      ⟨fun ⟨_, _, _, hL, hR⟩ ↦ (left_right_sides_disjoint hd _ _ hL hR).elim,
        fun ⟨_, h⟩ ↦ h.elim (by simp) (by simp)⟩
    | .right :: _, .left :: _ => rw [regionAt_cons_right, regionAt_cons_left]; exact
      ⟨fun ⟨_, _, _, hR, hL⟩ ↦ (left_right_sides_disjoint hd _ _ hL hR).elim,
        fun ⟨_, h⟩ ↦ h.elim (by simp) (by simp)⟩
    | .left :: u₁, .left :: u₂ =>
      rw [regionAt_cons_left, regionAt_cons_left, sub_lift_dualAdj_iff δ δ.leftDecomp
        (leftSubVert d) hinjL (liftLeftRegion hd) (liftLeftRegion_injective hd)
        (liftLeftRegion_sides hd) s(0, d) (fun _ ↦ map_left_zero_one hd)
        (mem_chords_leftDecomp δ) u₁ u₂ _ _, regionAt_dualAdj_iff δ.leftDecomp u₁ u₂ _ _]
      simp [List.cons_append]
    | .right :: u₁, .right :: u₂ =>
      rw [regionAt_cons_right, regionAt_cons_right, sub_lift_dualAdj_iff δ δ.rightDecomp
        (rightSubVert d) (rightSubVert_injective d) liftRightRegion liftRightRegion_injective
        liftRightRegion_sides s(1, d) (fun _ ↦ map_right_zero_one hd)
        (mem_chords_rightDecomp δ) u₁ u₂ _ _, regionAt_dualAdj_iff δ.rightDecomp u₁ u₂ _ _]
      simp [List.cons_append]
termination_by n => n
decreasing_by all_goals have := δ.baseApex_spec.1; have := δ.baseApex.isLt; omega
/-- Topological duality isomorphism between the coproduct parsing tree `δ.toBinaryTree n` and the
internal-chord dual graph `δ.regionDualGraph` on `↥δ.regions`. -/
noncomputable def regionDualGraphIso {n : ℕ} (δ : ChordalDecomposition n) :
    parseTreeAdjGraph (δ.toBinaryTree n) ≃g δ.regionDualGraph where
  toEquiv := δ.regionAtEquiv
  map_rel_iff' {u v} := by
    rw [regionDualGraph_adj, parseTreeAdjGraph_adj, ne_eq, Subtype.ext_iff, ← ne_eq,
      coe_regionAtEquiv, coe_regionAtEquiv]
    exact δ.regionAt_dualAdj_iff u.1 v.1 u.2 v.2
end ChordalDecomposition
end Papers.arxiv_2603_08757
end
