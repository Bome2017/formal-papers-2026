module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Tommaso Cremaschi, "The
   Asayama-Matsumoto conjecture and a refined discrepancy bound", arXiv:2608.21585,
   https://arxiv.org/abs/2608.21585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SurfaceEmbedding.PlanarRotation
public import Mathlib.Data.Nat.Dist

/-!
# Polychromatic 2-Colorings and Discrepancy Definitions

Foundational definitions and structural API for polychromatic red--blue vertex colorings and
minimum discrepancy on canonical `SimpleGraph.PlanarRotation` and `SimpleGraph.SurfaceEmbedding`
plane-triangulation carriers:

1. **Coloring discrepancy (`coloringDiscrepancy`)**:
   the absolute difference `||R| - |B||` of the two Boolean color classes, with characterizations
   via `Nat.dist`, `Fintype.card V - 2 * min |R| |B|`, global color negation, equivalence
   transport, parity invariance, and balanced lower-bound estimates.
2. **Polychromatic 2-colorings**:
   `IsRotationPolychromatic`, `IsSurfacePolychromatic`, and `IsTrianglePolychromatic`, together with
   bidirectional bridges along `SurfaceEmbedding.toPlanarRotation` and
   `PlanarRotation.toSurfaceEmbedding`, graph-isomorphism transport, and `3`-clique implications.
3. **Minimum polychromatic discrepancy $\mathrm{disc}(T)$**:
   `rotationDiscrepancy`, `enatRotationDiscrepancy`, `surfaceDiscrepancy`, and
   `enatSurfaceDiscrepancy`, with attainment, lower-bound criteria, isomorphism invariance, and
   bridge equalities.

## Main declarations

* `Papers.arxiv_2608_21585.coloringDiscrepancy`,
  `Papers.arxiv_2608_21585.coloringDiscrepancy_eq_natDist`,
  `Papers.arxiv_2608_21585.coloringDiscrepancy_eq_card_sub_two_mul_min`,
  `Papers.arxiv_2608_21585.coloringDiscrepancy_le_of_min_le`,
  `Papers.arxiv_2608_21585.coloringDiscrepancy_mod_two_eq`,
  `Papers.arxiv_2608_21585.one_le_coloringDiscrepancy_of_odd`.
* `Papers.arxiv_2608_21585.IsRotationPolychromatic`,
  `Papers.arxiv_2608_21585.IsSurfacePolychromatic`,
  `Papers.arxiv_2608_21585.IsTrianglePolychromatic`,
  `Papers.arxiv_2608_21585.isSurfacePolychromatic_toPlanarRotation_iff`,
  `Papers.arxiv_2608_21585.isRotationPolychromatic_toSurfaceEmbedding_iff`,
  `Papers.arxiv_2608_21585.IsTrianglePolychromatic.rotation`,
  `Papers.arxiv_2608_21585.IsTrianglePolychromatic.surface`.
* `Papers.arxiv_2608_21585.rotationDiscrepancySet`,
  `Papers.arxiv_2608_21585.rotationDiscrepancy`,
  `Papers.arxiv_2608_21585.enatRotationDiscrepancy`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancySet`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancy`,
  `Papers.arxiv_2608_21585.enatSurfaceDiscrepancy`.

## Source correspondence

Corresponds to the definitions in Section 1 of `asayama_matsumoto_conj.tex`
(`arXiv:2608.21585`).

## Formalization Notes

None.
-/

public section

universe u w

open scoped Finset

namespace Papers.arxiv_2608_21585

open SimpleGraph

/-! ### 1. Coloring Discrepancy -/

section Discrepancy

private lemma card_filter_true_add_card_filter_false {V : Type*} [Fintype V] (c : V → Bool) :
    #{v : V | c v = true} + #{v : V | c v = false} = Fintype.card V := by
  have hpart : #{v : V | c v = true} + #{v : V | ¬ c v = true} = Fintype.card V :=
    Finset.card_filter_add_card_filter_not (fun v ↦ c v = true)
  have hneg : #{v : V | ¬ c v = true} = #{v : V | c v = false} :=
    congrArg Finset.card (by ext v; simp)
  rwa [hneg] at hpart

/-- The discrepancy `||R| - |B||` of a Boolean vertex coloring `c : V → Bool` on a finite
vertex type `V`. -/
def coloringDiscrepancy {V : Type*} [Fintype V] (c : V → Bool) : ℕ :=
  Int.natAbs ((#{v : V | c v = true} : ℤ) - (#{v : V | c v = false} : ℤ))

/-- Definitional expansion of `coloringDiscrepancy`. -/
theorem coloringDiscrepancy_def {V : Type*} [Fintype V] (c : V → Bool) :
    coloringDiscrepancy c =
      Int.natAbs ((#{v : V | c v = true} : ℤ) - (#{v : V | c v = false} : ℤ)) := by rfl

/-- The coloring discrepancy equals `Nat.dist #{v | c v = true} #{v | c v = false}`. -/
theorem coloringDiscrepancy_eq_natDist {V : Type*} [Fintype V] (c : V → Bool) :
    coloringDiscrepancy c = Nat.dist #{v : V | c v = true} #{v : V | c v = false} := by
  rw [coloringDiscrepancy_def, Nat.dist]
  omega

/-- The coloring discrepancy equals `|V| - 2 * min #{v | c v = true} #{v | c v = false}`. -/
theorem coloringDiscrepancy_eq_card_sub_two_mul_min {V : Type*} [Fintype V] (c : V → Bool) :
    coloringDiscrepancy c =
      Fintype.card V - 2 * min #{v : V | c v = true} #{v : V | c v = false} := by
  have hsum := card_filter_true_add_card_filter_false c
  rw [coloringDiscrepancy_def]
  omega

/-- Global Boolean negation preserves coloring discrepancy. -/
@[simp]
theorem coloringDiscrepancy_not {V : Type*} [Fintype V] (c : V → Bool) :
    coloringDiscrepancy (fun v ↦ !c v) = coloringDiscrepancy c := by
  have h1 : #{v : V | (!c v) = true} = #{v : V | c v = false} :=
    congrArg Finset.card (by ext v; simp)
  have h2 : #{v : V | (!c v) = false} = #{v : V | c v = true} :=
    congrArg Finset.card (by ext v; simp)
  rw [coloringDiscrepancy_def, coloringDiscrepancy_def, h1, h2]
  omega

/-- Pulling back a Boolean coloring along a vertex equivalence preserves discrepancy. -/
theorem coloringDiscrepancy_comp_equiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (c : W → Bool) : coloringDiscrepancy (c ∘ e) = coloringDiscrepancy c := by
  have hcard (b : Bool) : #{v : V | (c ∘ e) v = b} = #{w : W | c w = b} := by
    refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ e.injective h)
      (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, true_and] at hv ⊢
      exact hv
    · simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, e.apply_symm_apply,
        true_and] at hw ⊢
      exact hw
  rw [coloringDiscrepancy_def, coloringDiscrepancy_def, hcard true, hcard false]

/-- If both Boolean color classes have cardinality at least `k`, then `coloringDiscrepancy c` is at
most `Fintype.card V - 2 * k`. -/
theorem coloringDiscrepancy_le_of_min_le {V : Type*} [Fintype V] {c : V → Bool} {k : ℕ}
    (ht : k ≤ #{v : V | c v = true}) (hf : k ≤ #{v : V | c v = false}) :
    coloringDiscrepancy c ≤ Fintype.card V - 2 * k := by
  rw [coloringDiscrepancy_eq_card_sub_two_mul_min]
  have hmin : k ≤ min #{v : V | c v = true} #{v : V | c v = false} := le_min ht hf
  omega

/-- The discrepancy of any Boolean vertex coloring on `V` has the same parity as
`Fintype.card V`. -/
theorem coloringDiscrepancy_mod_two_eq {V : Type*} [Fintype V] (c : V → Bool) :
    coloringDiscrepancy c % 2 = Fintype.card V % 2 := by
  have hsum := card_filter_true_add_card_filter_false c
  have hmin : 2 * min #{v : V | c v = true} #{v : V | c v = false} ≤ Fintype.card V := by omega
  rw [coloringDiscrepancy_eq_card_sub_two_mul_min]
  omega

/-- On a finite vertex type of odd cardinality, every Boolean vertex coloring has discrepancy at
least `1`. -/
theorem one_le_coloringDiscrepancy_of_odd {V : Type*} [Fintype V] (c : V → Bool)
    (hodd : Fintype.card V % 2 = 1) :
    1 ≤ coloringDiscrepancy c := by
  have hmod := coloringDiscrepancy_mod_two_eq c
  omega

end Discrepancy

/-! ### 2. Polychromatic 2-Colorings on Rotation Systems, Surface Embeddings, and Graphs -/

section Polychromatic

/-- A Boolean vertex coloring `c : V → Bool` is *polychromatic* with respect to a planar rotation
system `P : G.PlanarRotation` if the three corners `(d.fst, d.snd, (P.facePerm d).fst)` around
every dart `d` meet both `true` and `false`. -/
def IsRotationPolychromatic {V : Type*} {G : SimpleGraph V} (P : G.PlanarRotation)
    (c : V → Bool) : Prop :=
  ∀ d : G.Dart,
    (c d.fst = true ∨ c d.snd = true ∨ c (P.facePerm d).fst = true) ∧
      (c d.fst = false ∨ c d.snd = false ∨ c (P.facePerm d).fst = false)

/-- Definitional expansion of `IsRotationPolychromatic`. -/
theorem isRotationPolychromatic_def {V : Type*} {G : SimpleGraph V} (P : G.PlanarRotation)
    (c : V → Bool) :
    IsRotationPolychromatic P c =
      ∀ d : G.Dart,
        (c d.fst = true ∨ c d.snd = true ∨ c (P.facePerm d).fst = true) ∧
          (c d.fst = false ∨ c d.snd = false ∨ c (P.facePerm d).fst = false) := by rfl

@[simp, grind =]
theorem isRotationPolychromatic_iff {V : Type*} {G : SimpleGraph V} {P : G.PlanarRotation}
    {c : V → Bool} :
    IsRotationPolychromatic P c ↔
      ∀ d : G.Dart,
        (c d.fst = true ∨ c d.snd = true ∨ c (P.facePerm d).fst = true) ∧
          (c d.fst = false ∨ c d.snd = false ∨ c (P.facePerm d).fst = false) := Iff.rfl

/-- A Boolean coloring is `P`-polychromatic if and only if no dart triple is monochromatic. -/
theorem isRotationPolychromatic_iff_not_eq {V : Type*} {G : SimpleGraph V}
    {P : G.PlanarRotation} {c : V → Bool} :
    IsRotationPolychromatic P c ↔
      ∀ d : G.Dart, ¬ (c d.fst = c d.snd ∧ c d.snd = c (P.facePerm d).fst) := by
  rw [isRotationPolychromatic_iff]
  refine forall_congr' fun d ↦ ?_
  cases h1 : c d.fst <;> cases h2 : c d.snd <;> cases h3 : c (P.facePerm d).fst <;> simp

/-- Global Boolean negation preserves `IsRotationPolychromatic`. -/
theorem isRotationPolychromatic_not {V : Type*} {G : SimpleGraph V} {P : G.PlanarRotation}
    {c : V → Bool} : IsRotationPolychromatic P (fun v ↦ !c v) ↔ IsRotationPolychromatic P c := by
  rw [isRotationPolychromatic_iff_not_eq, isRotationPolychromatic_iff_not_eq]
  refine forall_congr' fun d ↦ ?_
  cases c d.fst <;> cases c d.snd <;> cases c (P.facePerm d).fst <;> simp

/-- Graph isomorphisms preserve and reflect `IsRotationPolychromatic` via
`PlanarRotation.ofIso`. -/
theorem isRotationPolychromatic_ofIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {P : G.PlanarRotation} (e : G ≃g H) {c : W → Bool} :
    IsRotationPolychromatic (P.ofIso e) c ↔ IsRotationPolychromatic P (c ∘ e) := by
  rw [isRotationPolychromatic_iff, isRotationPolychromatic_iff]
  let ed : G.Dart ≃ H.Dart := isoDartEquiv e
  have hface : ∀ d : H.Dart,
      (P.ofIso e).facePerm d = ed (P.facePerm (ed.symm d)) := fun d ↦ by
    apply Dart.ext; apply Prod.ext <;> rfl
  refine ⟨fun h d ↦ ?_, fun h d ↦ ?_⟩
  · have hd := h (ed d)
    rw [hface (ed d), ed.symm_apply_apply] at hd
    exact hd
  · have hd := h (ed.symm d)
    have hfst : e (ed.symm d).fst = d.fst := e.apply_symm_apply d.fst
    have hsnd : e (ed.symm d).snd = d.snd := e.apply_symm_apply d.snd
    have hfp : ((P.ofIso e).facePerm d).fst = e (P.facePerm (ed.symm d)).fst := by
      rw [hface d]; rfl
    simpa only [Function.comp_apply, hfst, hsnd, ← hfp] using hd

/-- A Boolean vertex coloring `c : V → Bool` is *polychromatic* with respect to a closed 2-cell
surface embedding `Φ : G.SurfaceEmbedding` if every face's boundary vertices contain both `true`
and `false`. -/
def IsSurfacePolychromatic {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) (c : V → Bool) : Prop :=
  ∀ f : Φ.Face, (∃ v ∈ Φ.faceVertices f, c v = true) ∧ (∃ v ∈ Φ.faceVertices f, c v = false)

/-- Definitional expansion of `IsSurfacePolychromatic`. -/
theorem isSurfacePolychromatic_def {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) (c : V → Bool) :
    IsSurfacePolychromatic Φ c =
      ∀ f : Φ.Face,
        (∃ v ∈ Φ.faceVertices f, c v = true) ∧ (∃ v ∈ Φ.faceVertices f, c v = false) := by rfl

@[simp, grind =]
theorem isSurfacePolychromatic_iff {V : Type u} {G : SimpleGraph V}
    {Φ : G.SurfaceEmbedding.{u, w}} {c : V → Bool} :
    IsSurfacePolychromatic Φ c ↔
      ∀ f : Φ.Face,
        (∃ v ∈ Φ.faceVertices f, c v = true) ∧ (∃ v ∈ Φ.faceVertices f, c v = false) := Iff.rfl

/-- Global Boolean negation preserves `IsSurfacePolychromatic`. -/
theorem isSurfacePolychromatic_not {V : Type u} {G : SimpleGraph V}
    {Φ : G.SurfaceEmbedding.{u, w}} {c : V → Bool} :
    IsSurfacePolychromatic Φ (fun v ↦ !c v) ↔ IsSurfacePolychromatic Φ c := by
  simp only [isSurfacePolychromatic_iff]
  refine forall_congr' fun f ↦ ?_
  have hb (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  have hf (b : Bool) : (!b) = false ↔ b = true := by cases b <;> decide
  simp only [hb, hf]
  exact and_comm

/-- For a genus-`0` triangulation `Φ : G.SurfaceEmbedding`, polychromaticity on
`Φ.toPlanarRotation hg` coincides with polychromaticity on `Φ`. -/
theorem isSurfacePolychromatic_toPlanarRotation_iff {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3)
    (c : V → Bool) :
    IsRotationPolychromatic (Φ.toPlanarRotation hg) c ↔ IsSurfacePolychromatic Φ c := by
  rw [isRotationPolychromatic_iff, isSurfacePolychromatic_iff]
  constructor
  · intro h f
    obtain ⟨d, hd⟩ := Quotient.exists_rep (Φ.toPlanarRotationFaceEquiv hg f)
    have hfv := Φ.faceVertices_eq_of_sides_eq_three hg (htri f) hd
    have hd_pol := h d
    rw [hfv]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    exact hd_pol
  · intro h d
    set f := (Φ.toPlanarRotationFaceEquiv hg).symm
      (Quotient.mk (Equiv.Perm.SameCycle.setoid (Φ.toPlanarRotation hg).facePerm) d)
    have hd : Quotient.mk (Equiv.Perm.SameCycle.setoid (Φ.toPlanarRotation hg).facePerm) d =
        Φ.toPlanarRotationFaceEquiv hg f :=
      ((Φ.toPlanarRotationFaceEquiv hg).apply_symm_apply _).symm
    have hfv := Φ.faceVertices_eq_of_sides_eq_three hg (htri f) hd
    have hf_pol := h f
    rw [hfv] at hf_pol
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left] using
      hf_pol

/-- For a triangular planar rotation `P : G.PlanarRotation`, polychromaticity on
`P.toSurfaceEmbedding hconn hne` coincides with polychromaticity on `P`. -/
theorem isRotationPolychromatic_toSurfaceEmbedding_iff {V : Type u} [Finite V]
    {G : SimpleGraph V} (P : G.PlanarRotation) (hP : P.IsTriangularRotation)
    (hconn : G.Connected) (hne : Nonempty G.Dart) (c : V → Bool) :
    IsSurfacePolychromatic (P.toSurfaceEmbedding hconn hne) c ↔ IsRotationPolychromatic P c := by
  rw [isSurfacePolychromatic_iff, isRotationPolychromatic_iff]
  constructor
  · intro h d
    have hf := h (Quotient.mk (Equiv.Perm.SameCycle.setoid P.facePerm) d)
    rw [P.faceVertices_toSurfaceEmbedding_eq hP hconn hne d] at hf
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left] using
      hf
  · intro h f
    obtain ⟨d, rfl⟩ := Quotient.exists_rep f
    rw [P.faceVertices_toSurfaceEmbedding_eq hP hconn hne d]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    exact h d

/-- A Boolean vertex coloring `c : V → Bool` is *triangle-polychromatic* on `G` if every
`3`-clique `{u, v, w}` of `G` contains both `true` and `false`. -/
def IsTrianglePolychromatic {V : Type*} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj v w → G.Adj u w →
    (c u = true ∨ c v = true ∨ c w = true) ∧ (c u = false ∨ c v = false ∨ c w = false)

/-- Definitional expansion of `IsTrianglePolychromatic`. -/
theorem isTrianglePolychromatic_def {V : Type*} (G : SimpleGraph V) (c : V → Bool) :
    IsTrianglePolychromatic G c =
      ∀ u v w : V, G.Adj u v → G.Adj v w → G.Adj u w →
        (c u = true ∨ c v = true ∨ c w = true) ∧ (c u = false ∨ c v = false ∨ c w = false) := by rfl

@[simp, grind =]
theorem isTrianglePolychromatic_iff {V : Type*} {G : SimpleGraph V} {c : V → Bool} :
    IsTrianglePolychromatic G c ↔
      ∀ u v w : V, G.Adj u v → G.Adj v w → G.Adj u w →
        (c u = true ∨ c v = true ∨ c w = true) ∧ (c u = false ∨ c v = false ∨ c w = false) :=
  Iff.rfl

/-- Global Boolean negation preserves `IsTrianglePolychromatic`. -/
theorem isTrianglePolychromatic_not {V : Type*} {G : SimpleGraph V} {c : V → Bool} :
    IsTrianglePolychromatic G (fun v ↦ !c v) ↔ IsTrianglePolychromatic G c := by
  simp only [isTrianglePolychromatic_iff]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ forall_congr' fun w ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  cases c u <;> cases c v <;> cases c w <;> simp

/-- Every triangle-polychromatic coloring of `G` is polychromatic on any triangular planar rotation
`P : G.PlanarRotation`. -/
theorem IsTrianglePolychromatic.rotation {V : Type*} {G : SimpleGraph V}
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) {c : V → Bool}
    (hc : IsTrianglePolychromatic G c) : IsRotationPolychromatic P c := by
  rw [isRotationPolychromatic_iff]
  intro d
  obtain ⟨_, h01, h20, h12, _, _, _⟩ := hP.triangle_of_dart d
  exact hc d.fst d.snd (P.facePerm d).fst h01 h12 h20.symm

/-- Every triangle-polychromatic coloring of `G` is polychromatic on any closed 2-cell surface
embedding `Φ : G.SurfaceEmbedding` whose faces all have length `3`. -/
theorem IsTrianglePolychromatic.surface {V : Type u} {G : SimpleGraph V}
    {Φ : G.SurfaceEmbedding.{u, w}} (htri : ∀ f : Φ.Face, Φ.sides f = 3) {c : V → Bool}
    (hc : IsTrianglePolychromatic G c) : IsSurfacePolychromatic Φ c := by
  rw [isSurfacePolychromatic_iff]
  intro f
  have hf := htri f
  have hadj0 : G.Adj (Φ.faceVertex f ⟨0, by omega⟩) (Φ.faceVertex f ⟨1, by omega⟩) := by
    have hadj := (Φ.side f ⟨0, by omega⟩).adj
    have ht := Φ.tgt_side f ⟨0, by omega⟩
    have hrot : finRotate (Φ.sides f) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      have _ : NeZero (Φ.sides f) := ⟨by omega⟩
      ext; rw [finRotate_apply]; simp [hf]
    rwa [ht, hrot] at hadj
  have hadj1 : G.Adj (Φ.faceVertex f ⟨1, by omega⟩) (Φ.faceVertex f ⟨2, by omega⟩) := by
    have hadj := (Φ.side f ⟨1, by omega⟩).adj
    have ht := Φ.tgt_side f ⟨1, by omega⟩
    have hrot : finRotate (Φ.sides f) ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
      have _ : NeZero (Φ.sides f) := ⟨by omega⟩
      ext; rw [finRotate_apply]; simp [Fin.val_add, hf]
    rwa [ht, hrot] at hadj
  have hadj2 : G.Adj (Φ.faceVertex f ⟨2, by omega⟩) (Φ.faceVertex f ⟨0, by omega⟩) := by
    have hadj := (Φ.side f ⟨2, by omega⟩).adj
    have ht := Φ.tgt_side f ⟨2, by omega⟩
    have hrot : finRotate (Φ.sides f) ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
      have _ : NeZero (Φ.sides f) := ⟨by omega⟩
      ext; rw [finRotate_apply]; simp [Fin.val_add, hf]
    rwa [ht, hrot] at hadj
  obtain ⟨ht, hfa⟩ := hc _ _ _ hadj0 hadj1 hadj2.symm
  simp only [Φ.mem_faceVertices_iff]
  refine ⟨?_, ?_⟩
  · rcases ht with h | h | h
    · exact ⟨_, ⟨⟨0, by omega⟩, rfl⟩, h⟩
    · exact ⟨_, ⟨⟨1, by omega⟩, rfl⟩, h⟩
    · exact ⟨_, ⟨⟨2, by omega⟩, rfl⟩, h⟩
  · rcases hfa with h | h | h
    · exact ⟨_, ⟨⟨0, by omega⟩, rfl⟩, h⟩
    · exact ⟨_, ⟨⟨1, by omega⟩, rfl⟩, h⟩
    · exact ⟨_, ⟨⟨2, by omega⟩, rfl⟩, h⟩

end Polychromatic

/-! ### 3. Minimum Polychromatic Discrepancy $\mathrm{disc}(T)$ -/

section PolychromaticDiscrepancy

/-- The set of discrepancies realized by polychromatic Boolean colorings of `P`. -/
def rotationDiscrepancySet {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : G.PlanarRotation) : Set ℕ :=
  {k : ℕ | ∃ c : V → Bool, IsRotationPolychromatic P c ∧ coloringDiscrepancy c = k}

/-- Definitional expansion of `rotationDiscrepancySet`. -/
theorem rotationDiscrepancySet_def {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) :
    rotationDiscrepancySet P =
      {k : ℕ | ∃ c : V → Bool, IsRotationPolychromatic P c ∧ coloringDiscrepancy c = k} := by rfl

@[simp, grind =]
theorem mem_rotationDiscrepancySet_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : G.PlanarRotation} {k : ℕ} :
    k ∈ rotationDiscrepancySet P ↔
      ∃ c : V → Bool, IsRotationPolychromatic P c ∧ coloringDiscrepancy c = k := Iff.rfl

/-- Equivalence between nonemptiness of `rotationDiscrepancySet P` and existence of a
polychromatic Boolean coloring of `P`. -/
theorem rotationDiscrepancySet_nonempty_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : G.PlanarRotation} :
    (rotationDiscrepancySet P).Nonempty ↔ ∃ c : V → Bool, IsRotationPolychromatic P c :=
  ⟨fun ⟨_, c, hc, _⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨coloringDiscrepancy c, c, hc, rfl⟩⟩

/-- The minimum polychromatic discrepancy $\mathrm{disc}(P)$ in `ℕ` (totalized to `0` if no
polychromatic coloring exists). -/
noncomputable def rotationDiscrepancy {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) : ℕ :=
  sInf (rotationDiscrepancySet P)

/-- Definitional expansion of `rotationDiscrepancy`. -/
theorem rotationDiscrepancy_def {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : G.PlanarRotation) :
    rotationDiscrepancy P = sInf (rotationDiscrepancySet P) := by rfl

/-- The minimum polychromatic discrepancy of `P` in `ℕ∞` (`⊤` if no polychromatic coloring
exists). -/
noncomputable def enatRotationDiscrepancy {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) : ℕ∞ :=
  sInf ((↑) '' rotationDiscrepancySet P)

/-- Definitional expansion of `enatRotationDiscrepancy`. -/
theorem enatRotationDiscrepancy_def {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) :
    enatRotationDiscrepancy P = sInf ((↑) '' rotationDiscrepancySet P) := by rfl

/-- Every `P`-polychromatic coloring upper-bounds `rotationDiscrepancy P`. -/
theorem rotationDiscrepancy_le_of_isPolychromatic {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : G.PlanarRotation} {c : V → Bool}
    (hc : IsRotationPolychromatic P c) :
    rotationDiscrepancy P ≤ coloringDiscrepancy c :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- When `P` admits at least one polychromatic coloring, `rotationDiscrepancy P` is attained
by some polychromatic coloring. -/
theorem exists_isRotationPolychromatic_eq_discrepancy {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : G.PlanarRotation} (hne : (rotationDiscrepancySet P).Nonempty) :
    ∃ c : V → Bool, IsRotationPolychromatic P c ∧ coloringDiscrepancy c = rotationDiscrepancy P :=
  Nat.sInf_mem hne

/-- When `rotationDiscrepancySet P` is nonempty, `enatRotationDiscrepancy P` equals
`(rotationDiscrepancy P : ℕ∞)`. -/
theorem enatRotationDiscrepancy_eq_coe_of_nonempty {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : G.PlanarRotation} (hne : (rotationDiscrepancySet P).Nonempty) :
    enatRotationDiscrepancy P = rotationDiscrepancy P := by
  rw [enatRotationDiscrepancy_def, rotationDiscrepancy_def]
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨sInf (rotationDiscrepancySet P), Nat.sInf_mem hne, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨k, hk, rfl⟩
    exact Nat.cast_le.mpr (Nat.sInf_le hk)

/-- If `P` admits a polychromatic coloring and every polychromatic coloring has discrepancy at
least `k`, then `k ≤ rotationDiscrepancy P`. -/
theorem le_rotationDiscrepancy_of_forall {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : G.PlanarRotation} (hne : (rotationDiscrepancySet P).Nonempty)
    {k : ℕ} (h : ∀ c : V → Bool, IsRotationPolychromatic P c → k ≤ coloringDiscrepancy c) :
    k ≤ rotationDiscrepancy P := by
  obtain ⟨c, hc, hdisc⟩ := exists_isRotationPolychromatic_eq_discrepancy hne
  exact hdisc ▸ h c hc

/-- Graph isomorphisms preserve `rotationDiscrepancySet`. -/
theorem rotationDiscrepancySet_ofIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (P : G.PlanarRotation) (e : G ≃g H) :
    rotationDiscrepancySet (P.ofIso e) = rotationDiscrepancySet P := by
  ext k
  simp only [mem_rotationDiscrepancySet_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c ∘ e, (isRotationPolychromatic_ofIso e).mp hc,
      coloringDiscrepancy_comp_equiv e.toEquiv c⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ e.symm, (isRotationPolychromatic_ofIso e).mpr ?_, ?_⟩
    · convert hc using 1; ext v; simp
    · change coloringDiscrepancy (c ∘ e.symm.toEquiv) = coloringDiscrepancy c
      rw [coloringDiscrepancy_comp_equiv e.symm.toEquiv c]

/-- Graph isomorphisms preserve `rotationDiscrepancy`. -/
theorem rotationDiscrepancy_ofIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (P : G.PlanarRotation) (e : G ≃g H) :
    rotationDiscrepancy (P.ofIso e) = rotationDiscrepancy P := by
  rw [rotationDiscrepancy_def, rotationDiscrepancy_def, rotationDiscrepancySet_ofIso P e]

/-- Graph isomorphisms preserve `enatRotationDiscrepancy`. -/
theorem enatRotationDiscrepancy_ofIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (P : G.PlanarRotation) (e : G ≃g H) :
    enatRotationDiscrepancy (P.ofIso e) = enatRotationDiscrepancy P := by
  rw [enatRotationDiscrepancy_def, enatRotationDiscrepancy_def, rotationDiscrepancySet_ofIso P e]

/-- The set of discrepancies realized by polychromatic Boolean colorings of `Φ`. -/
def surfaceDiscrepancySet {V : Type u} [Fintype V] {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) : Set ℕ :=
  {k : ℕ | ∃ c : V → Bool, IsSurfacePolychromatic Φ c ∧ coloringDiscrepancy c = k}

/-- Definitional expansion of `surfaceDiscrepancySet`. -/
theorem surfaceDiscrepancySet_def {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) :
    surfaceDiscrepancySet Φ =
      {k : ℕ | ∃ c : V → Bool, IsSurfacePolychromatic Φ c ∧ coloringDiscrepancy c = k} := by rfl

@[simp, grind =]
theorem mem_surfaceDiscrepancySet_iff {V : Type u} [Fintype V]
    {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}} {k : ℕ} :
    k ∈ surfaceDiscrepancySet Φ ↔
      ∃ c : V → Bool, IsSurfacePolychromatic Φ c ∧ coloringDiscrepancy c = k := Iff.rfl

/-- Equivalence between nonemptiness of `surfaceDiscrepancySet Φ` and existence of a
polychromatic Boolean coloring of `Φ`. -/
theorem surfaceDiscrepancySet_nonempty_iff {V : Type u} [Fintype V]
    {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}} :
    (surfaceDiscrepancySet Φ).Nonempty ↔ ∃ c : V → Bool, IsSurfacePolychromatic Φ c :=
  ⟨fun ⟨_, c, hc, _⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨coloringDiscrepancy c, c, hc, rfl⟩⟩

/-- The minimum polychromatic discrepancy $\mathrm{disc}(\Phi)$ in `ℕ` (totalized to `0` if no
polychromatic coloring exists). -/
noncomputable def surfaceDiscrepancy {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) : ℕ :=
  sInf (surfaceDiscrepancySet Φ)

/-- Definitional expansion of `surfaceDiscrepancy`. -/
theorem surfaceDiscrepancy_def {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) :
    surfaceDiscrepancy Φ = sInf (surfaceDiscrepancySet Φ) := by rfl

/-- The minimum polychromatic discrepancy of `Φ` in `ℕ∞` (`⊤` if no polychromatic coloring
exists). -/
noncomputable def enatSurfaceDiscrepancy {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) : ℕ∞ :=
  sInf ((↑) '' surfaceDiscrepancySet Φ)

/-- Definitional expansion of `enatSurfaceDiscrepancy`. -/
theorem enatSurfaceDiscrepancy_def {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) :
    enatSurfaceDiscrepancy Φ = sInf ((↑) '' surfaceDiscrepancySet Φ) := by rfl

/-- Every `Φ`-polychromatic coloring upper-bounds `surfaceDiscrepancy Φ`. -/
theorem surfaceDiscrepancy_le_of_isPolychromatic {V : Type u} [Fintype V]
    {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}} {c : V → Bool}
    (hc : IsSurfacePolychromatic Φ c) :
    surfaceDiscrepancy Φ ≤ coloringDiscrepancy c :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- When `Φ` admits at least one polychromatic coloring, `surfaceDiscrepancy Φ` is attained
by some polychromatic coloring. -/
theorem exists_isSurfacePolychromatic_eq_discrepancy {V : Type u}
    [Fintype V] {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
    (hne : (surfaceDiscrepancySet Φ).Nonempty) :
    ∃ c : V → Bool, IsSurfacePolychromatic Φ c ∧ coloringDiscrepancy c = surfaceDiscrepancy Φ :=
  Nat.sInf_mem hne

/-- When `surfaceDiscrepancySet Φ` is nonempty, `enatSurfaceDiscrepancy Φ` equals
`(surfaceDiscrepancy Φ : ℕ∞)`. -/
theorem enatSurfaceDiscrepancy_eq_coe_of_nonempty {V : Type u} [Fintype V]
    {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
    (hne : (surfaceDiscrepancySet Φ).Nonempty) :
    enatSurfaceDiscrepancy Φ = surfaceDiscrepancy Φ := by
  rw [enatSurfaceDiscrepancy_def, surfaceDiscrepancy_def]
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨sInf (surfaceDiscrepancySet Φ), Nat.sInf_mem hne, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨k, hk, rfl⟩
    exact Nat.cast_le.mpr (Nat.sInf_le hk)

/-- If `Φ` admits a polychromatic coloring and every polychromatic coloring has discrepancy at
least `k`, then `k ≤ surfaceDiscrepancy Φ`. -/
theorem le_surfaceDiscrepancy_of_forall {V : Type u} [Fintype V]
    {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
    (hne : (surfaceDiscrepancySet Φ).Nonempty) {k : ℕ}
    (h : ∀ c : V → Bool, IsSurfacePolychromatic Φ c → k ≤ coloringDiscrepancy c) :
    k ≤ surfaceDiscrepancy Φ := by
  obtain ⟨c, hc, hdisc⟩ := exists_isSurfacePolychromatic_eq_discrepancy hne
  exact hdisc ▸ h c hc

/-- Passing from a genus-`0` triangulated `SurfaceEmbedding` `Φ` to `Φ.toPlanarRotation hg`
preserves `surfaceDiscrepancySet`. -/
theorem surfaceDiscrepancySet_toPlanarRotation {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0)
    (htri : ∀ f : Φ.Face, Φ.sides f = 3) :
    rotationDiscrepancySet (Φ.toPlanarRotation hg) = surfaceDiscrepancySet Φ := by
  ext k
  simp only [mem_rotationDiscrepancySet_iff, mem_surfaceDiscrepancySet_iff]
  exact exists_congr fun c ↦
    and_congr_left fun _ ↦ isSurfacePolychromatic_toPlanarRotation_iff Φ hg htri c

/-- Passing from a genus-`0` triangulated `SurfaceEmbedding` `Φ` to `Φ.toPlanarRotation hg`
preserves discrepancy. -/
theorem surfaceDiscrepancy_toPlanarRotation {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0)
    (htri : ∀ f : Φ.Face, Φ.sides f = 3) :
    rotationDiscrepancy (Φ.toPlanarRotation hg) = surfaceDiscrepancy Φ := by
  rw [rotationDiscrepancy_def, surfaceDiscrepancy_def,
    surfaceDiscrepancySet_toPlanarRotation Φ hg htri]

/-- Passing from a genus-`0` triangulated `SurfaceEmbedding` `Φ` to `Φ.toPlanarRotation hg`
preserves `enatSurfaceDiscrepancy`. -/
theorem enatSurfaceDiscrepancy_toPlanarRotation {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0)
    (htri : ∀ f : Φ.Face, Φ.sides f = 3) :
    enatRotationDiscrepancy (Φ.toPlanarRotation hg) = enatSurfaceDiscrepancy Φ := by
  rw [enatRotationDiscrepancy_def, enatSurfaceDiscrepancy_def,
    surfaceDiscrepancySet_toPlanarRotation Φ hg htri]

/-- Passing from a triangular `PlanarRotation` `P` to `P.toSurfaceEmbedding hconn hne` preserves
discrepancy sets. -/
theorem rotationDiscrepancySet_toSurfaceEmbedding {V : Type u} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) (hP : P.IsTriangularRotation)
    (hconn : G.Connected) (hne : Nonempty G.Dart) :
    surfaceDiscrepancySet (P.toSurfaceEmbedding hconn hne) = rotationDiscrepancySet P := by
  ext k
  simp only [mem_surfaceDiscrepancySet_iff, mem_rotationDiscrepancySet_iff]
  exact exists_congr fun c ↦ and_congr_left fun _ ↦
    isRotationPolychromatic_toSurfaceEmbedding_iff P hP hconn hne c

/-- Passing from a triangular `PlanarRotation` `P` to `P.toSurfaceEmbedding hconn hne` preserves
discrepancy. -/
theorem rotationDiscrepancy_toSurfaceEmbedding {V : Type u} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) (hP : P.IsTriangularRotation)
    (hconn : G.Connected) (hne : Nonempty G.Dart) :
    surfaceDiscrepancy (P.toSurfaceEmbedding hconn hne) = rotationDiscrepancy P := by
  rw [surfaceDiscrepancy_def, rotationDiscrepancy_def,
    rotationDiscrepancySet_toSurfaceEmbedding P hP hconn hne]

/-- Passing from a triangular `PlanarRotation` `P` to `P.toSurfaceEmbedding hconn hne` preserves
`enatRotationDiscrepancy`. -/
theorem enatRotationDiscrepancy_toSurfaceEmbedding {V : Type u} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) (hP : P.IsTriangularRotation)
    (hconn : G.Connected) (hne : Nonempty G.Dart) :
    enatSurfaceDiscrepancy (P.toSurfaceEmbedding hconn hne) = enatRotationDiscrepancy P := by
  rw [enatSurfaceDiscrepancy_def, enatRotationDiscrepancy_def,
    rotationDiscrepancySet_toSurfaceEmbedding P hP hconn hne]

end PolychromaticDiscrepancy

end Papers.arxiv_2608_21585
