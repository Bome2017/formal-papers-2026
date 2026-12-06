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

public import Papers.arxiv_2608_21585.Defs

import PaperLib.Combinatorics.SurfaceEmbedding.Iso

/-!
# Stellar-Subdivision Gadgets and Apex Color-Cap Invariants

Develops local face-coloring invariants and $2$-step / $3$-step stellar-subdivision gadget
constructions inside triangular planar rotation systems (`SimpleGraph.PlanarRotation`), preserving
$3$-vertex-connectivity and increasing the minimum true-class discrepancy deficit inductively:

1. **Local bichromaticity and apex color-cap invariants**:
   `TripleBichromatic`, `DartBichromatic`, `IsPolychromaticAway`, and `ApexGadgetInv`, together with
   their `_def`/`_iff` API, dart-cycle exclusion (`ne_faceCycle_of_pair_ne`), and polychromatic
   extraction (`isPolychromaticAway_of_isPolychromatic`).
2. **Two-vertex and three-vertex stellar subdivision gadgets**:
   `stellarGadget2_exists` (inserting two vertices inside a triangular face and bounding added
   `true` vertices by at most `1`, forcing `0` when both base neighbors are `true`) and
   `stellarGadget3_exists` (inserting three vertices inside a triangular face, advancing
   `ApexGadgetInv P d₀ M` to `ApexGadgetInv P₃ d_out (M + 1)` while preserving
   `3`-vertex-connectivity and non-target face cycles).

## Main declarations

* `Papers.arxiv_2608_21585.TripleBichromatic`,
  `Papers.arxiv_2608_21585.DartBichromatic`,
  `Papers.arxiv_2608_21585.IsPolychromaticAway`,
  `Papers.arxiv_2608_21585.ApexGadgetInv`.
* `Papers.arxiv_2608_21585.ne_faceCycle_of_pair_ne`,
  `Papers.arxiv_2608_21585.isPolychromaticAway_of_isPolychromatic`,
  `Papers.arxiv_2608_21585.rot_snd_eq_facePerm_fst`,
  `Papers.arxiv_2608_21585.false_or_of_tripleBichromatic_true`.
* `Papers.arxiv_2608_21585.stellarGadget2_exists`,
  `Papers.arxiv_2608_21585.stellarGadget3_exists`.

## Source correspondence

Supports the constructive extremal family constructions in Section 1 (line 66) and Section 3
(`\label{tab:census}`, attainment at $n = 10$ and $n = 12$) of
`asayama_matsumoto_conj.tex` (`arXiv:2608.21585`).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_21585

open SimpleGraph

section StellarGadgets

/-- A triple of vertices `(u, v, w)` is *bichromatic* under `c : V → Bool` if it contains both
`true` and `false`. -/
def TripleBichromatic {V : Type*} (c : V → Bool) (u v w : V) : Prop :=
  (c u = true ∨ c v = true ∨ c w = true) ∧ (c u = false ∨ c v = false ∨ c w = false)

/-- Definitional expansion of `TripleBichromatic`. -/
theorem tripleBichromatic_def {V : Type*} (c : V → Bool) (u v w : V) :
    TripleBichromatic c u v w =
      ((c u = true ∨ c v = true ∨ c w = true) ∧
        (c u = false ∨ c v = false ∨ c w = false)) := by rfl

@[simp, grind =]
theorem tripleBichromatic_iff {V : Type*} {c : V → Bool} {u v w : V} :
    TripleBichromatic c u v w ↔
      (c u = true ∨ c v = true ∨ c w = true) ∧
        (c u = false ∨ c v = false ∨ c w = false) := by exact Iff.rfl

/-- A facial dart `d` of `P : G.PlanarRotation` is *bichromatic* under `c : V → Bool` if its
three facial vertices `(d.fst, d.snd, (P.facePerm d).fst)` meet both `true` and `false`. -/
def DartBichromatic {V : Type*} {G : SimpleGraph V} (P : G.PlanarRotation)
    (c : V → Bool) (d : G.Dart) : Prop :=
  TripleBichromatic c d.fst d.snd (P.facePerm d).fst

/-- Definitional expansion of `DartBichromatic`. -/
theorem dartBichromatic_def {V : Type*} {G : SimpleGraph V} (P : G.PlanarRotation)
    (c : V → Bool) (d : G.Dart) :
    DartBichromatic P c d = TripleBichromatic c d.fst d.snd (P.facePerm d).fst := by rfl

@[simp, grind =]
theorem dartBichromatic_iff {V : Type*} {G : SimpleGraph V} {P : G.PlanarRotation}
    {c : V → Bool} {d : G.Dart} :
    DartBichromatic P c d ↔ TripleBichromatic c d.fst d.snd (P.facePerm d).fst := by
  exact Iff.rfl

/-- A Boolean coloring `c` is *polychromatic away from* the face cycle of `d₀` if every dart
outside `{d₀, P.facePerm d₀, P.facePerm (P.facePerm d₀)}` is `DartBichromatic`. -/
def IsPolychromaticAway {V : Type*} {G : SimpleGraph V} (P : G.PlanarRotation)
    (d₀ : G.Dart) (c : V → Bool) : Prop :=
  ∀ d : G.Dart, d ≠ d₀ → d ≠ P.facePerm d₀ → d ≠ P.facePerm (P.facePerm d₀) →
    DartBichromatic P c d

/-- Definitional expansion of `IsPolychromaticAway`. -/
theorem isPolychromaticAway_def {V : Type*} {G : SimpleGraph V} (P : G.PlanarRotation)
    (d₀ : G.Dart) (c : V → Bool) :
    IsPolychromaticAway P d₀ c =
      ∀ d : G.Dart, d ≠ d₀ → d ≠ P.facePerm d₀ → d ≠ P.facePerm (P.facePerm d₀) →
        DartBichromatic P c d := by rfl

@[simp, grind =]
theorem isPolychromaticAway_iff {V : Type*} {G : SimpleGraph V} {P : G.PlanarRotation}
    {d₀ : G.Dart} {c : V → Bool} :
    IsPolychromaticAway P d₀ c ↔
      ∀ d : G.Dart, d ≠ d₀ → d ≠ P.facePerm d₀ → d ≠ P.facePerm (P.facePerm d₀) →
        DartBichromatic P c d := by exact Iff.rfl

/-- Inductive apex color-cap invariant at root dart `d₀`: whenever `c` is polychromatic away from
the face of `d₀` and `c d₀.fst = true`, at most `M + 1` vertices are colored `true`, and at most
`M` vertices are colored `true` if either remaining corner of `d₀`'s face is `false`. -/
def ApexGadgetInv {V : Type*} [Fintype V] {G : SimpleGraph V} (P : G.PlanarRotation)
    (d₀ : G.Dart) (M : ℕ) : Prop :=
  ∀ c : V → Bool, IsPolychromaticAway P d₀ c → c d₀.fst = true →
    #{v : V | c v = true} ≤ M + 1 ∧
      ((c d₀.snd = false ∨ c (P.facePerm d₀).fst = false) → #{v : V | c v = true} ≤ M)

/-- Definitional expansion of `ApexGadgetInv`. -/
theorem apexGadgetInv_def {V : Type*} [Fintype V] {G : SimpleGraph V} (P : G.PlanarRotation)
    (d₀ : G.Dart) (M : ℕ) :
    ApexGadgetInv P d₀ M =
      ∀ c : V → Bool, IsPolychromaticAway P d₀ c → c d₀.fst = true →
        #{v : V | c v = true} ≤ M + 1 ∧
          ((c d₀.snd = false ∨ c (P.facePerm d₀).fst = false) →
            #{v : V | c v = true} ≤ M) := by rfl

@[simp, grind =]
theorem apexGadgetInv_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {P : G.PlanarRotation}
    {d₀ : G.Dart} {M : ℕ} :
    ApexGadgetInv P d₀ M ↔
      ∀ c : V → Bool, IsPolychromaticAway P d₀ c → c d₀.fst = true →
        #{v : V | c v = true} ≤ M + 1 ∧
          ((c d₀.snd = false ∨ c (P.facePerm d₀).fst = false) →
            #{v : V | c v = true} ≤ M) := by exact Iff.rfl

/-- Distinguishing a dart `d` from the three darts in the triangular face cycle of `d₀` via
endpoint-pair inequalities. -/
theorem ne_faceCycle_of_pair_ne {V : Type*} {G : SimpleGraph V} {P : G.PlanarRotation}
    (hP : P.IsTriangularRotation) {d₀ d : G.Dart}
    (h0 : ¬ (d.fst = d₀.fst ∧ d.snd = d₀.snd))
    (h1 : ¬ (d.fst = (P.facePerm d₀).fst ∧ d.snd = d₀.fst))
    (h2 : ¬ (d.fst = d₀.snd ∧ d.snd = (P.facePerm d₀).fst)) :
    d ≠ d₀ ∧ d ≠ P.facePerm d₀ ∧ d ≠ P.facePerm (P.facePerm d₀) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; exact h0 ⟨rfl, rfl⟩
  · subst h; exact h1 ⟨rfl, P.facePerm_snd d₀⟩
  · subst h; exact h2 ⟨(hP.triangle_of_dart d₀).1, P.facePerm_snd (P.facePerm d₀)⟩

/-- Any `P`-polychromatic coloring is polychromatic away from `d₀` and makes `d₀` bichromatic. -/
theorem isPolychromaticAway_of_isPolychromatic {V : Type*} {G : SimpleGraph V}
    {P : G.PlanarRotation} {c : V → Bool} (hc : IsRotationPolychromatic P c) (d₀ : G.Dart) :
    IsPolychromaticAway P d₀ c ∧ DartBichromatic P c d₀ := by
  rw [isRotationPolychromatic_iff] at hc
  rw [isPolychromaticAway_iff, dartBichromatic_iff, tripleBichromatic_iff]
  exact ⟨fun d _ _ _ ↦ hc d, hc d₀⟩

private lemma card_filter_option_true {V : Type*} [Fintype V] (c : Option V → Bool) :
    #{x : Option V | c x = true} =
      #{v : V | c (some v) = true} + (if c none = true then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_option]
  omega

/-- Target vertex of `Q.rot x` equals source vertex of `Q.facePerm x`. -/
theorem rot_snd_eq_facePerm_fst {V : Type*} {G : SimpleGraph V} (Q : G.PlanarRotation)
    (x : G.Dart) : (Q.rot x).snd = (Q.facePerm x).fst := by
  rw [PlanarRotation.facePerm_apply]
  rfl

private lemma stellarSubdivide_new_faces {V : Type*} [Finite V] {G : SimpleGraph V}
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) (d₀ : G.Dart) :
    let z := d₀.fst
    let a := d₀.snd
    let b := (P.facePerm d₀).fst
    let P' := P.stellarSubdivide d₀ (hP.facePerm_apply_three d₀)
    let d_za : (stellarSubdivide G z a b).Dart := d₀.toStellarSubdivide
    let d_zm : (stellarSubdivide G z a b).Dart := ⟨(some z, none), Or.inl rfl⟩
    let d_ma : (stellarSubdivide G z a b).Dart := ⟨(none, some a), Or.inr (Or.inl rfl)⟩
    (P'.facePerm d_za).fst = none ∧
      (P'.facePerm d_zm).fst = some b ∧
      (P'.facePerm d_ma).fst = some b ∧
      ∀ d : G.Dart, d ≠ d₀ → d ≠ P.facePerm d₀ → d ≠ P.facePerm (P.facePerm d₀) →
        P'.facePerm d.toStellarSubdivide = (P.facePerm d).toStellarSubdivide := by
  intro z a b P' d_za d_zm d_ma
  have hP' : P'.IsTriangularRotation := hP.stellarSubdivide d₀
  obtain ⟨hza, hout⟩ := P.stellarSubdivide_facePerm_toStellarSubdivide (hP.facePerm_apply_three d₀)
  obtain ⟨_, _, _, _, hza_ne, hzb_ne, hab_ne⟩ := hP.triangle_of_dart d₀
  have hzm : (P'.facePerm d_zm).fst = some b := by
    set f₁ := P'.facePerm d_zm
    obtain ⟨hf₂_fst, _, _, hadj_m, _, hz_ne_f₁, hm_ne_f₁⟩ := hP'.triangle_of_dart d_zm
    change d_zm.fst ≠ f₁.fst at hz_ne_f₁
    change d_zm.snd ≠ f₁.fst at hm_ne_f₁
    change (stellarSubdivide G z a b).Adj d_zm.snd f₁.fst at hadj_m
    rcases hf₁_eq : f₁.fst with _ | u
    · exact absurd hf₁_eq.symm hm_ne_f₁
    · rw [hf₁_eq] at hadj_m hz_ne_f₁
      rcases stellarSubdivide_adj_none_some.mp hadj_m with rfl | rfl | rfl
      · exact absurd rfl hz_ne_f₁
      · exfalso
        have hf₁_snd : f₁.snd = some z := P'.facePerm_snd d_zm
        have hf₁_symm : f₁ = d₀.symm.toStellarSubdivide :=
          Dart.ext _ _ (Prod.ext hf₁_eq hf₁_snd)
        have hsymm_ne := ne_faceCycle_of_pair_ne hP (d₀ := d₀) (d := d₀.symm)
          (fun h ↦ hza_ne h.1.symm) (fun h ↦ hab_ne h.1) (fun h ↦ hzb_ne h.2)
        have hfp := hout d₀.symm hsymm_ne.1 hsymm_ne.2.1 hsymm_ne.2.2
        rw [← hf₁_symm] at hfp
        have hsome : (P'.facePerm f₁).fst = some (P.facePerm d₀.symm).fst := by
          rw [hfp, Dart.toStellarSubdivide_fst]
        exact nomatch (hf₂_fst.symm.trans hsome : none = some _)
      · rfl
  have hma : (P'.facePerm d_ma).fst = some b := by
    set e_z := P'.facePerm d_za
    set e_b := P'.facePerm (P'.facePerm d_zm)
    have he_z_fst : e_z.fst = none := hza
    have he_z_snd : e_z.snd = some z := P'.facePerm_snd d_za
    have he_z_fp : (P'.facePerm e_z).fst = some a := (hP'.triangle_of_dart d_za).1
    have he_b_fst : e_b.fst = none := (hP'.triangle_of_dart d_zm).1
    have he_b_snd : e_b.snd = some b := (P'.facePerm_snd (P'.facePerm d_zm)).trans hzm
    have he_b_fp : (P'.facePerm e_b).fst = some z := by
      change (P'.facePerm (P'.facePerm (P'.facePerm d_zm))).fst = some z
      rw [hP'.facePerm_apply_three d_zm]
    obtain ⟨_, _, hadj_ma, _, _, hm_ne_ma, _⟩ := hP'.triangle_of_dart d_ma
    rcases hma_eq : (P'.facePerm d_ma).fst with _ | w
    · exact absurd hma_eq.symm hm_ne_ma
    · rw [hma_eq] at hadj_ma
      rcases stellarSubdivide_adj_some_none.mp hadj_ma with rfl | rfl | rfl
      · exfalso
        have hrot_eq : P'.rot d_ma = P'.rot e_b := by
          apply Dart.ext; apply Prod.ext
          · rw [P'.fst_rot, P'.fst_rot, he_b_fst]
          · rw [rot_snd_eq_facePerm_fst, rot_snd_eq_facePerm_fst, hma_eq, he_b_fp]
        have hd_eq : d_ma = e_b := P'.rot.injective hrot_eq
        have hsnd_eq : some a = some b := (congrArg (fun x ↦ x.snd) hd_eq).trans he_b_snd
        exact hab_ne (Option.some.inj hsnd_eq)
      · exfalso
        have hrot_eq : P'.rot d_ma = P'.rot e_z := by
          apply Dart.ext; apply Prod.ext
          · rw [P'.fst_rot, P'.fst_rot, he_z_fst]
          · rw [rot_snd_eq_facePerm_fst, rot_snd_eq_facePerm_fst, hma_eq, he_z_fp]
        have hd_eq : d_ma = e_z := P'.rot.injective hrot_eq
        have hsnd_eq : some z = some a := he_z_snd.symm.trans (congrArg (fun x ↦ x.snd) hd_eq.symm)
        exact hza_ne (Option.some.inj hsnd_eq)
      · rfl
  exact ⟨hza, hzm, hma, hout⟩

/-- If `(z, u, v)` is bichromatic and `c z = true`, then either `c u = false` or `c v = false`. -/
theorem false_or_of_tripleBichromatic_true {V : Type*} {c : V → Bool} {z u v : V}
    (h : TripleBichromatic c z u v) (hz : c z = true) :
    c u = false ∨ c v = false := by
  rw [tripleBichromatic_iff] at h
  rcases h.2 with hz' | hu | hv
  · exact absurd (hz.symm.trans hz') (by decide)
  · exact .inl hu
  · exact .inr hv

private lemma gadget2_bool_bound {cm ce₁ ca cb : Bool}
    (h_ze₁m : ce₁ = false ∨ cm = false)
    (h_mab : cm = false ∨ ca = false ∨ cb = false)
    (h_zae₁ : ca = false ∨ ce₁ = false) :
    let k := (if cm = true then 1 else 0) + (if ce₁ = true then 1 else 0)
    k ≤ 1 ∧ (ca = true ∧ cb = true → k = 0) := by
  cases cm <;> cases ce₁ <;> cases ca <;> cases cb <;> simp_all

private lemma gadget3_bool_bound {cm ce₁ ce₂ ca cb : Bool}
    (h_ze₁m : ce₁ = false ∨ cm = false)
    (h_mab : (cm = true ∨ ca = true ∨ cb = true) ∧ (cm = false ∨ ca = false ∨ cb = false))
    (h_zme₂ : cm = false ∨ ce₂ = false)
    (h_ze₂b : ce₂ = false ∨ cb = false) :
    let k := (if cm = true then 1 else 0) + (if ce₁ = true then 1 else 0) +
      (if ce₂ = true then 1 else 0)
    k ≤ 2 ∧
      (ca = true ∧ cb = true → k ≤ 1) ∧
      (ca = false ∨ ce₁ = false → k ≤ 1) ∧
      (ca = false ∨ ce₁ = false → ca = true ∧ cb = true → k = 0) := by
  cases cm <;> cases ce₁ <;> cases ce₂ <;> cases ca <;> cases cb <;> simp_all

/-- Two-vertex stellar subdivision gadget inside the triangular face of `d₀`: preserves
triangularity and `3`-vertex-connectivity while adding `2` vertices of which at most `1` (and
`0` if both remaining face corners are `true`) can be colored `true`. -/
theorem stellarGadget2_exists {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) (d₀ : G.Dart) :
    let lift2 (v : V) : Option (Option V) := some (some v)
    ∃ (G₂ : SimpleGraph (Option (Option V))) (P₂ : G₂.PlanarRotation)
        (liftD : G.Dart → G₂.Dart),
      P₂.IsTriangularRotation ∧
        (G.IsVertexConnected 3 → G₂.IsVertexConnected 3) ∧
        (∀ d : G.Dart, (liftD d).fst = lift2 d.fst ∧ (liftD d).snd = lift2 d.snd) ∧
        (∀ d : G.Dart, d ≠ d₀ → d ≠ P.facePerm d₀ → d ≠ P.facePerm (P.facePerm d₀) →
          P₂.facePerm (liftD d) = liftD (P.facePerm d)) ∧
        (∀ d_keep : G.Dart,
          d_keep ≠ d₀ → d_keep ≠ P.facePerm d₀ → d_keep ≠ P.facePerm (P.facePerm d₀) →
          ∀ c : Option (Option V) → Bool,
            IsPolychromaticAway P₂ (liftD d_keep) c →
            c (lift2 d₀.fst) = true →
            ∃ k : ℕ,
              #{x : Option (Option V) | c x = true} = #{v : V | c (lift2 v) = true} + k ∧
              k ≤ 1 ∧
              (c (lift2 d₀.snd) = true ∧ c (lift2 (P.facePerm d₀).fst) = true → k = 0)) := by
  intro lift2
  set z := d₀.fst
  set a := d₀.snd
  set b := (P.facePerm d₀).fst
  set P₁ := P.stellarSubdivide d₀ (hP.facePerm_apply_three d₀)
  have hP₁ : P₁.IsTriangularRotation := hP.stellarSubdivide d₀
  set g₁ : (stellarSubdivide G z a b).Dart := d₀.toStellarSubdivide
  set G₂ := stellarSubdivide (stellarSubdivide G z a b) g₁.fst g₁.snd (P₁.facePerm g₁).fst
  set P₂ := P₁.stellarSubdivide g₁ (hP₁.facePerm_apply_three g₁)
  obtain ⟨_, _, _, _, hza_ne, hzb_ne, hab_ne⟩ := hP.triangle_of_dart d₀
  obtain ⟨hg₁_fp, _, hg₃_fp, hout₁⟩ := stellarSubdivide_new_faces hP d₀
  set g₃ : (stellarSubdivide G z a b).Dart := ⟨(none, some a), Or.inr (Or.inl rfl)⟩
  obtain ⟨_, _, _, _, hza₁, hzm₁, ham₁⟩ := hP₁.triangle_of_dart g₁
  obtain ⟨hh₁_fp, hh₂_fp, _, hout₂⟩ := stellarSubdivide_new_faces hP₁ g₁
  have hP₂ : P₂.IsTriangularRotation := hP₁.stellarSubdivide g₁
  have h3_pres : G.IsVertexConnected 3 → G₂.IsVertexConnected 3 := fun h3 ↦
    (h3.stellarSubdivide hza_ne hab_ne hzb_ne.symm).stellarSubdivide hza₁ ham₁ hzm₁.symm
  have hd_lift_ne : ∀ d : G.Dart, d ≠ d₀ →
      d.toStellarSubdivide ≠ g₁ ∧
        d.toStellarSubdivide ≠ P₁.facePerm g₁ ∧
        d.toStellarSubdivide ≠ P₁.facePerm (P₁.facePerm g₁) := fun d hd0 ↦
    ne_faceCycle_of_pair_ne hP₁ (d₀ := g₁) (d := d.toStellarSubdivide)
      (fun h ↦ hd0 (Dart.ext _ _ (Prod.ext (Option.some.inj h.1) (Option.some.inj h.2))))
      (fun h ↦ nomatch (h.1.trans hg₁_fp : some _ = none))
      (fun h ↦ nomatch (h.2.trans hg₁_fp : some _ = none))
  have hout_all : ∀ d : G.Dart, d ≠ d₀ → d ≠ P.facePerm d₀ → d ≠ P.facePerm (P.facePerm d₀) →
      P₂.facePerm d.toStellarSubdivide.toStellarSubdivide =
        (P.facePerm d).toStellarSubdivide.toStellarSubdivide := fun d hd0 hd1 hd2 ↦ by
    obtain ⟨hn0, hn1, hn2⟩ := hd_lift_ne d hd0
    rw [hout₂ _ hn0 hn1 hn2, hout₁ d hd0 hd1 hd2]
  refine ⟨G₂, P₂, fun d ↦ d.toStellarSubdivide.toStellarSubdivide,
    hP₂, h3_pres, fun _ ↦ ⟨rfl, rfl⟩, hout_all, fun d_keep hk0 hk1 hk2 c hc hz_true ↦ ?_⟩
  rw [isPolychromaticAway_iff] at hc
  set dk₂ := d_keep.toStellarSubdivide.toStellarSubdivide
  have hdk₂_fp : (P₂.facePerm dk₂).fst = lift2 (P.facePerm d_keep).fst := by
    rw [hout_all d_keep hk0 hk1 hk2]; rfl
  have hg₃_ne₁ := ne_faceCycle_of_pair_ne hP₁ (d₀ := g₁) (d := g₃)
    (fun h ↦ Option.some_ne_none _ h.1.symm)
    (fun h ↦ hza_ne (Option.some.inj h.2.symm))
    (fun h ↦ Option.some_ne_none _ h.1.symm)
  have hg₃_lift_fp : (P₂.facePerm g₃.toStellarSubdivide).fst = lift2 b := by
    rw [hout₂ g₃ hg₃_ne₁.1 hg₃_ne₁.2.1 hg₃_ne₁.2.2]
    exact congrArg Option.some hg₃_fp
  set h₁ : G₂.Dart := g₁.toStellarSubdivide
  set h₂ : G₂.Dart := ⟨(some g₁.fst, none), Or.inl rfl⟩
  have hg₃_ne_dk := ne_faceCycle_of_pair_ne hP₂ (d₀ := dk₂) (d := g₃.toStellarSubdivide)
    (fun h ↦ Option.some_ne_none _ (Option.some.inj h.1).symm)
    (fun h ↦ Option.some_ne_none _ (Option.some.inj (h.1.trans hdk₂_fp)).symm)
    (fun h ↦ Option.some_ne_none _ (Option.some.inj h.1).symm)
  have hh₁_ne_dk := ne_faceCycle_of_pair_ne hP₂ (d₀ := dk₂) (d := h₁)
    (fun h ↦ hk0 (Dart.ext _ _ (Prod.ext
      (Option.some.inj (Option.some.inj h.1)).symm
      (Option.some.inj (Option.some.inj h.2)).symm)))
    (fun h ↦ by
      have hd_eq : h₁ = P₂.facePerm dk₂ :=
        Dart.ext _ _ (Prod.ext h.1 (h.2.trans (P₂.facePerm_snd dk₂).symm))
      have hfp2 : (P₂.facePerm h₁).fst = dk₂.snd := by
        rw [hd_eq]; exact (hP₂.triangle_of_dart dk₂).1
      exact Option.some_ne_none _ (hh₁_fp.symm.trans hfp2).symm)
    (fun h ↦ by
      have hd_eq : h₁ = P₂.facePerm (P₂.facePerm dk₂) :=
        Dart.ext _ _ (Prod.ext (h.1.trans (hP₂.triangle_of_dart dk₂).1.symm)
          (h.2.trans (P₂.facePerm_snd (P₂.facePerm dk₂)).symm))
      have hfp3 : (P₂.facePerm h₁).fst = dk₂.fst := by
        rw [hd_eq, hP₂.facePerm_apply_three dk₂]
      exact Option.some_ne_none _ (hh₁_fp.symm.trans hfp3).symm)
  have hh₂_ne_dk := ne_faceCycle_of_pair_ne hP₂ (d₀ := dk₂) (d := h₂)
    (fun h ↦ Option.some_ne_none _ h.2.symm)
    (fun h ↦ Option.some_ne_none _ h.2.symm)
    (fun h ↦ Option.some_ne_none _ (h.2.trans hdk₂_fp).symm)
  have h_mab : DartBichromatic P₂ c g₃.toStellarSubdivide :=
    hc g₃.toStellarSubdivide hg₃_ne_dk.1 hg₃_ne_dk.2.1 hg₃_ne_dk.2.2
  have h_zae₁ : DartBichromatic P₂ c h₁ :=
    hc h₁ hh₁_ne_dk.1 hh₁_ne_dk.2.1 hh₁_ne_dk.2.2
  have h_ze₁m : DartBichromatic P₂ c h₂ :=
    hc h₂ hh₂_ne_dk.1 hh₂_ne_dk.2.1 hh₂_ne_dk.2.2
  change TripleBichromatic c (some none) (lift2 a) (P₂.facePerm g₃.toStellarSubdivide).fst at h_mab
  rw [hg₃_lift_fp, tripleBichromatic_iff] at h_mab
  change TripleBichromatic c (lift2 z) (lift2 a) (P₂.facePerm h₁).fst at h_zae₁
  rw [hh₁_fp] at h_zae₁
  change TripleBichromatic c (lift2 z) none (P₂.facePerm h₂).fst at h_ze₁m
  rw [hh₂_fp, hg₁_fp] at h_ze₁m
  obtain ⟨hk_le, hk_zero⟩ := gadget2_bool_bound
    (false_or_of_tripleBichromatic_true h_ze₁m hz_true)
    h_mab.2
    (false_or_of_tripleBichromatic_true h_zae₁ hz_true)
  refine ⟨(if c (some none) = true then 1 else 0) + (if c none = true then 1 else 0),
    ?_, hk_le, hk_zero⟩
  rw [card_filter_option_true, card_filter_option_true]
  dsimp only [lift2]
  omega

private lemma card_filter_lift3_true {V : Type*} [Fintype V]
    (c : Option (Option (Option V)) → Bool) :
    #{x : Option (Option (Option V)) | c x = true} =
      #{v : V | c (some (some (some v))) = true} +
        ((if c (some (some none)) = true then 1 else 0) +
          (if c (some none) = true then 1 else 0) +
          (if c none = true then 1 else 0)) := by
  rw [card_filter_option_true, card_filter_option_true, card_filter_option_true]
  omega

private lemma stellarGadget3_apexInv {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) {d₀ : G.Dart}
    {G₃ : SimpleGraph (Option (Option (Option V)))} {P₃ : G₃.PlanarRotation}
    (hP₃ : P₃.IsTriangularRotation) (d_out h₂' g₃'' q₁ q₂ : G₃.Dart)
    (liftD : G.Dart → G₃.Dart)
    (hlift : ∀ d : G.Dart,
      (liftD d).fst = some (some (some d.fst)) ∧ (liftD d).snd = some (some (some d.snd)))
    (hd_out_fst : d_out.fst = some (some (some d₀.fst)))
    (hd_out_snd : d_out.snd = some (some (some d₀.snd)))
    (hd_out_fp : (P₃.facePerm d_out).fst = some none)
    (hh₂'_fst : h₂'.fst = some (some (some d₀.fst))) (hh₂'_snd : h₂'.snd = some none)
    (hh₂'_fp : (P₃.facePerm h₂').fst = some (some none))
    (hg₃''_fst : g₃''.fst = some (some none))
    (hg₃''_snd : g₃''.snd = some (some (some d₀.snd)))
    (hg₃''_fp : (P₃.facePerm g₃'').fst = some (some (some (P.facePerm d₀).fst)))
    (hq₁_fst : q₁.fst = some (some (some d₀.fst))) (hq₁_snd : q₁.snd = some (some none))
    (hq₁_fp : (P₃.facePerm q₁).fst = none)
    (hq₂_fst : q₂.fst = some (some (some d₀.fst))) (hq₂_snd : q₂.snd = none)
    (hq₂_fp : (P₃.facePerm q₂).fst = some (some (some (P.facePerm d₀).fst)))
    (hout_all : ∀ d : G.Dart, d ≠ d₀ → d ≠ P.facePerm d₀ → d ≠ P.facePerm (P.facePerm d₀) →
      P₃.facePerm (liftD d) = liftD (P.facePerm d))
    (M : ℕ) (hinv : ApexGadgetInv P d₀ M) :
    ApexGadgetInv P₃ d_out (M + 1) := by
  let lift3 := fun v : V ↦ (some (some (some v)) : Option (Option (Option V)))
  obtain ⟨_, _, _, _, hza_ne, _, _⟩ := hP.triangle_of_dart d₀
  rw [apexGadgetInv_iff]
  intro c hc hz_true
  rw [isPolychromaticAway_iff] at hc
  have hz_lift : c (lift3 d₀.fst) = true := by
    dsimp only [lift3]
    rwa [← hd_out_fst]
  have hc_old : IsPolychromaticAway P d₀ (fun v ↦ c (lift3 v)) := by
    intro d hd0 hd1 hd2
    have hdl_ne := ne_faceCycle_of_pair_ne hP₃ (d₀ := d_out) (d := liftD d)
      (fun h ↦ hd0 (Dart.ext _ _ (Prod.ext
        (Option.some.inj (Option.some.inj (Option.some.inj
          ((hlift d).1.symm.trans (h.1.trans hd_out_fst)))))
        (Option.some.inj (Option.some.inj (Option.some.inj
          ((hlift d).2.symm.trans (h.2.trans hd_out_snd))))))))
      (fun h ↦ Option.some_ne_none _ (Option.some.inj
        ((hlift d).1.symm.trans (h.1.trans hd_out_fp))))
      (fun h ↦ Option.some_ne_none _ (Option.some.inj
        ((hlift d).2.symm.trans (h.2.trans hd_out_fp))))
    have hdb := hc (liftD d) hdl_ne.1 hdl_ne.2.1 hdl_ne.2.2
    change TripleBichromatic c (liftD d).fst (liftD d).snd (P₃.facePerm (liftD d)).fst at hdb
    rw [(hlift d).1, (hlift d).2, hout_all d hd0 hd1 hd2, (hlift (P.facePerm d)).1] at hdb
    exact hdb
  rw [apexGadgetInv_iff] at hinv
  obtain ⟨hM1, hM0⟩ := hinv (fun v ↦ c (lift3 v)) hc_old hz_lift
  have hh₂'_ne := ne_faceCycle_of_pair_ne hP₃ (d₀ := d_out) (d := h₂')
    (fun h ↦ Option.some_ne_none _
      (Option.some.inj (hh₂'_snd.symm.trans (h.2.trans hd_out_snd))).symm)
    (fun h ↦ Option.some_ne_none _
      (Option.some.inj (hh₂'_snd.symm.trans (h.2.trans hd_out_fst))).symm)
    (fun h ↦ hza_ne (Option.some.inj (Option.some.inj (Option.some.inj
      (hh₂'_fst.symm.trans (h.1.trans hd_out_snd))))))
  have hg₃''_ne := ne_faceCycle_of_pair_ne hP₃ (d₀ := d_out) (d := g₃'')
    (fun h ↦ Option.some_ne_none _ (Option.some.inj (Option.some.inj
      (hg₃''_fst.symm.trans (h.1.trans hd_out_fst)))).symm)
    (fun h ↦ Option.some_ne_none _ (Option.some.inj (hg₃''_fst.symm.trans (h.1.trans hd_out_fp))))
    (fun h ↦ Option.some_ne_none _ (Option.some.inj (Option.some.inj
      (hg₃''_fst.symm.trans (h.1.trans hd_out_snd)))).symm)
  have hq₁_ne := ne_faceCycle_of_pair_ne hP₃ (d₀ := d_out) (d := q₁)
    (fun h ↦ Option.some_ne_none _ (Option.some.inj (Option.some.inj
      (hq₁_snd.symm.trans (h.2.trans hd_out_snd)))).symm)
    (fun h ↦ Option.some_ne_none _ (Option.some.inj (hq₁_fst.symm.trans (h.1.trans hd_out_fp))))
    (fun h ↦ Option.some_ne_none _ (Option.some.inj (hq₁_snd.symm.trans (h.2.trans hd_out_fp))))
  have hq₂_ne := ne_faceCycle_of_pair_ne hP₃ (d₀ := d_out) (d := q₂)
    (fun h ↦ Option.some_ne_none _ (hq₂_snd.symm.trans (h.2.trans hd_out_snd)).symm)
    (fun h ↦ Option.some_ne_none _ (hq₂_snd.symm.trans (h.2.trans hd_out_fst)).symm)
    (fun h ↦ Option.some_ne_none _ (hq₂_snd.symm.trans (h.2.trans hd_out_fp)).symm)
  have h_ze₁m := hc h₂' hh₂'_ne.1 hh₂'_ne.2.1 hh₂'_ne.2.2
  have h_mab := hc g₃'' hg₃''_ne.1 hg₃''_ne.2.1 hg₃''_ne.2.2
  have h_zme₂ := hc q₁ hq₁_ne.1 hq₁_ne.2.1 hq₁_ne.2.2
  have h_ze₂b := hc q₂ hq₂_ne.1 hq₂_ne.2.1 hq₂_ne.2.2
  change TripleBichromatic c h₂'.fst h₂'.snd (P₃.facePerm h₂').fst at h_ze₁m
  rw [hh₂'_fst, hh₂'_snd, hh₂'_fp] at h_ze₁m
  change TripleBichromatic c g₃''.fst g₃''.snd (P₃.facePerm g₃'').fst at h_mab
  rw [hg₃''_fst, hg₃''_snd, hg₃''_fp, tripleBichromatic_iff] at h_mab
  change TripleBichromatic c q₁.fst q₁.snd (P₃.facePerm q₁).fst at h_zme₂
  rw [hq₁_fst, hq₁_snd, hq₁_fp] at h_zme₂
  change TripleBichromatic c q₂.fst q₂.snd (P₃.facePerm q₂).fst at h_ze₂b
  rw [hq₂_fst, hq₂_snd, hq₂_fp] at h_ze₂b
  obtain ⟨hk_le2, hk_ab_le1, hk_ae₁_le1, hk_zero⟩ := gadget3_bool_bound
    (false_or_of_tripleBichromatic_true h_ze₁m hz_lift)
    h_mab
    (false_or_of_tripleBichromatic_true h_zme₂ hz_lift)
    (false_or_of_tripleBichromatic_true h_ze₂b hz_lift)
  dsimp only [lift3] at hM1 hM0
  rw [card_filter_lift3_true c]
  refine ⟨?_, fun h_ae₁ ↦ ?_⟩
  · by_cases hab : c (lift3 d₀.snd) = false ∨ c (lift3 (P.facePerm d₀).fst) = false
    · have hbase := hM0 hab; omega
    · push Not at hab
      have h1 := hk_ab_le1
        ⟨Bool.eq_true_of_not_eq_false hab.1, Bool.eq_true_of_not_eq_false hab.2⟩
      omega
  · rw [hd_out_snd, hd_out_fp] at h_ae₁
    by_cases hab : c (lift3 d₀.snd) = false ∨ c (lift3 (P.facePerm d₀).fst) = false
    · have hbase := hM0 hab
      have h1 := hk_ae₁_le1 h_ae₁
      omega
    · push Not at hab
      have h0 := hk_zero h_ae₁
        ⟨Bool.eq_true_of_not_eq_false hab.1, Bool.eq_true_of_not_eq_false hab.2⟩
      omega

private lemma stellarGadget3_modeA {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : G.PlanarRotation} {d₀ : G.Dart}
    {G₃ : SimpleGraph (Option (Option (Option V)))} {P₃ : G₃.PlanarRotation}
    (hP₃ : P₃.IsTriangularRotation) (d_out h₂' g₃'' q₁ q₂ : G₃.Dart)
    (liftD : G.Dart → G₃.Dart)
    (hlift : ∀ d : G.Dart,
      (liftD d).fst = some (some (some d.fst)) ∧ (liftD d).snd = some (some (some d.snd)))
    (hd_out_fst : d_out.fst = some (some (some d₀.fst)))
    (hd_out_snd : d_out.snd = some (some (some d₀.snd)))
    (hd_out_fp : (P₃.facePerm d_out).fst = some none)
    (hh₂'_fst : h₂'.fst = some (some (some d₀.fst))) (hh₂'_snd : h₂'.snd = some none)
    (hh₂'_fp : (P₃.facePerm h₂').fst = some (some none))
    (hg₃''_fst : g₃''.fst = some (some none))
    (hg₃''_snd : g₃''.snd = some (some (some d₀.snd)))
    (hg₃''_fp : (P₃.facePerm g₃'').fst = some (some (some (P.facePerm d₀).fst)))
    (hq₁_fst : q₁.fst = some (some (some d₀.fst))) (hq₁_snd : q₁.snd = some (some none))
    (hq₁_fp : (P₃.facePerm q₁).fst = none)
    (hq₂_fst : q₂.fst = some (some (some d₀.fst))) (hq₂_snd : q₂.snd = none)
    (hq₂_fp : (P₃.facePerm q₂).fst = some (some (some (P.facePerm d₀).fst)))
    (hout_all : ∀ d : G.Dart, d ≠ d₀ → d ≠ P.facePerm d₀ → d ≠ P.facePerm (P.facePerm d₀) →
      P₃.facePerm (liftD d) = liftD (P.facePerm d))
    (d_keep₁ d_keep₂ : G.Dart)
    (hk10 : d_keep₁ ≠ d₀) (hk11 : d_keep₁ ≠ P.facePerm d₀)
    (hk12 : d_keep₁ ≠ P.facePerm (P.facePerm d₀))
    (hk20 : d_keep₂ ≠ d₀) (hk21 : d_keep₂ ≠ P.facePerm d₀)
    (hk22 : d_keep₂ ≠ P.facePerm (P.facePerm d₀))
    (c : Option (Option (Option V)) → Bool)
    (hc : ∀ e : G₃.Dart,
      e ≠ liftD d_keep₁ → e ≠ P₃.facePerm (liftD d_keep₁) →
        e ≠ P₃.facePerm (P₃.facePerm (liftD d_keep₁)) →
      e ≠ liftD d_keep₂ → e ≠ P₃.facePerm (liftD d_keep₂) →
        e ≠ P₃.facePerm (P₃.facePerm (liftD d_keep₂)) →
      DartBichromatic P₃ c e)
    (hz_true : c (some (some (some d₀.fst))) = true) :
    ∃ k : ℕ,
      #{x : Option (Option (Option V)) | c x = true} =
        #{v : V | c (some (some (some v))) = true} + k ∧
      k ≤ 1 ∧
      (c (some (some (some d₀.snd))) = true ∧
        c (some (some (some (P.facePerm d₀).fst))) = true → k = 0) := by
  let lift3 := fun v : V ↦ (some (some (some v)) : Option (Option (Option V)))
  let m₃ : Option (Option (Option V)) := some (some none)
  let e₁₃ : Option (Option (Option V)) := some none
  let e₂₃ : Option (Option (Option V)) := none
  have h_ne_dk : ∀ (dk : G.Dart),
      dk ≠ d₀ → dk ≠ P.facePerm d₀ → dk ≠ P.facePerm (P.facePerm d₀) →
      let dk₃ := liftD dk
      (d_out ≠ dk₃ ∧ d_out ≠ P₃.facePerm dk₃ ∧ d_out ≠ P₃.facePerm (P₃.facePerm dk₃)) ∧
        (h₂' ≠ dk₃ ∧ h₂' ≠ P₃.facePerm dk₃ ∧ h₂' ≠ P₃.facePerm (P₃.facePerm dk₃)) ∧
        (g₃'' ≠ dk₃ ∧ g₃'' ≠ P₃.facePerm dk₃ ∧ g₃'' ≠ P₃.facePerm (P₃.facePerm dk₃)) ∧
        (q₁ ≠ dk₃ ∧ q₁ ≠ P₃.facePerm dk₃ ∧ q₁ ≠ P₃.facePerm (P₃.facePerm dk₃)) ∧
        (q₂ ≠ dk₃ ∧ q₂ ≠ P₃.facePerm dk₃ ∧ q₂ ≠ P₃.facePerm (P₃.facePerm dk₃)) := by
    intro dk hk0 hk1 hk2 dk₃
    have hdk₃_fp : (P₃.facePerm dk₃).fst = lift3 (P.facePerm dk).fst := by
      dsimp only [dk₃]
      rw [hout_all dk hk0 hk1 hk2, (hlift (P.facePerm dk)).1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ne_faceCycle_of_pair_ne hP₃ (d₀ := dk₃) (d := d_out)
        (fun h ↦ hk0 (Dart.ext _ _ (Prod.ext
          (Option.some.inj (Option.some.inj (Option.some.inj
            ((hlift dk).1.symm.trans (h.1.symm.trans hd_out_fst)))))
          (Option.some.inj (Option.some.inj (Option.some.inj
            ((hlift dk).2.symm.trans (h.2.symm.trans hd_out_snd))))))))
        (fun h ↦ by
          have hd_eq : d_out = P₃.facePerm dk₃ :=
            Dart.ext _ _ (Prod.ext h.1 (h.2.trans (P₃.facePerm_snd dk₃).symm))
          have hfp2 : (P₃.facePerm d_out).fst = dk₃.snd := by
            rw [hd_eq]; exact (hP₃.triangle_of_dart dk₃).1
          exact Option.some_ne_none _
            (Option.some.inj (hd_out_fp.symm.trans (hfp2.trans (hlift dk).2))).symm)
        (fun h ↦ by
          have hd_eq : d_out = P₃.facePerm (P₃.facePerm dk₃) :=
            Dart.ext _ _ (Prod.ext (h.1.trans (hP₃.triangle_of_dart dk₃).1.symm)
              (h.2.trans (P₃.facePerm_snd (P₃.facePerm dk₃)).symm))
          have hfp3 : (P₃.facePerm d_out).fst = dk₃.fst := by
            rw [hd_eq, hP₃.facePerm_apply_three dk₃]
          exact Option.some_ne_none _
            (Option.some.inj (hd_out_fp.symm.trans (hfp3.trans (hlift dk).1))).symm)
    · exact ne_faceCycle_of_pair_ne hP₃ (d₀ := dk₃) (d := h₂')
        (fun h ↦ Option.some_ne_none _
          (Option.some.inj (hh₂'_snd.symm.trans (h.2.trans (hlift dk).2))).symm)
        (fun h ↦ Option.some_ne_none _
          (Option.some.inj (hh₂'_snd.symm.trans (h.2.trans (hlift dk).1))).symm)
        (fun h ↦ Option.some_ne_none _
          (Option.some.inj (hh₂'_snd.symm.trans (h.2.trans hdk₃_fp))).symm)
    · exact ne_faceCycle_of_pair_ne hP₃ (d₀ := dk₃) (d := g₃'')
        (fun h ↦ Option.some_ne_none _ (Option.some.inj (Option.some.inj
          (hg₃''_fst.symm.trans (h.1.trans (hlift dk).1)))).symm)
        (fun h ↦ Option.some_ne_none _ (Option.some.inj (Option.some.inj
          (hg₃''_fst.symm.trans (h.1.trans hdk₃_fp)))).symm)
        (fun h ↦ Option.some_ne_none _ (Option.some.inj (Option.some.inj
          (hg₃''_fst.symm.trans (h.1.trans (hlift dk).2)))).symm)
    · exact ne_faceCycle_of_pair_ne hP₃ (d₀ := dk₃) (d := q₁)
        (fun h ↦ Option.some_ne_none _ (Option.some.inj (Option.some.inj
          (hq₁_snd.symm.trans (h.2.trans (hlift dk).2)))).symm)
        (fun h ↦ Option.some_ne_none _ (Option.some.inj (Option.some.inj
          (hq₁_snd.symm.trans (h.2.trans (hlift dk).1)))).symm)
        (fun h ↦ Option.some_ne_none _ (Option.some.inj (Option.some.inj
          (hq₁_snd.symm.trans (h.2.trans hdk₃_fp)))).symm)
    · exact ne_faceCycle_of_pair_ne hP₃ (d₀ := dk₃) (d := q₂)
        (fun h ↦ Option.some_ne_none _ (hq₂_snd.symm.trans (h.2.trans (hlift dk).2)).symm)
        (fun h ↦ Option.some_ne_none _ (hq₂_snd.symm.trans (h.2.trans (hlift dk).1)).symm)
        (fun h ↦ Option.some_ne_none _ (hq₂_snd.symm.trans (h.2.trans hdk₃_fp)).symm)
  obtain ⟨hn1_out, hn1_h₂, hn1_g₃, hn1_q₁, hn1_q₂⟩ := h_ne_dk d_keep₁ hk10 hk11 hk12
  obtain ⟨hn2_out, hn2_h₂, hn2_g₃, hn2_q₁, hn2_q₂⟩ := h_ne_dk d_keep₂ hk20 hk21 hk22
  have h_zae₁ := hc d_out hn1_out.1 hn1_out.2.1 hn1_out.2.2 hn2_out.1 hn2_out.2.1 hn2_out.2.2
  have h_ze₁m := hc h₂' hn1_h₂.1 hn1_h₂.2.1 hn1_h₂.2.2 hn2_h₂.1 hn2_h₂.2.1 hn2_h₂.2.2
  have h_mab := hc g₃'' hn1_g₃.1 hn1_g₃.2.1 hn1_g₃.2.2 hn2_g₃.1 hn2_g₃.2.1 hn2_g₃.2.2
  have h_zme₂ := hc q₁ hn1_q₁.1 hn1_q₁.2.1 hn1_q₁.2.2 hn2_q₁.1 hn2_q₁.2.1 hn2_q₁.2.2
  have h_ze₂b := hc q₂ hn1_q₂.1 hn1_q₂.2.1 hn1_q₂.2.2 hn2_q₂.1 hn2_q₂.2.1 hn2_q₂.2.2
  change TripleBichromatic c d_out.fst d_out.snd (P₃.facePerm d_out).fst at h_zae₁
  rw [hd_out_fst, hd_out_snd, hd_out_fp] at h_zae₁
  change TripleBichromatic c h₂'.fst h₂'.snd (P₃.facePerm h₂').fst at h_ze₁m
  rw [hh₂'_fst, hh₂'_snd, hh₂'_fp] at h_ze₁m
  change TripleBichromatic c g₃''.fst g₃''.snd (P₃.facePerm g₃'').fst at h_mab
  rw [hg₃''_fst, hg₃''_snd, hg₃''_fp, tripleBichromatic_iff] at h_mab
  change TripleBichromatic c q₁.fst q₁.snd (P₃.facePerm q₁).fst at h_zme₂
  rw [hq₁_fst, hq₁_snd, hq₁_fp] at h_zme₂
  change TripleBichromatic c q₂.fst q₂.snd (P₃.facePerm q₂).fst at h_ze₂b
  rw [hq₂_fst, hq₂_snd, hq₂_fp] at h_ze₂b
  obtain ⟨_, _, hk_le1, hk_zero⟩ := gadget3_bool_bound
    (false_or_of_tripleBichromatic_true h_ze₁m hz_true)
    h_mab
    (false_or_of_tripleBichromatic_true h_zme₂ hz_true)
    (false_or_of_tripleBichromatic_true h_ze₂b hz_true)
  have h_ae₁ := false_or_of_tripleBichromatic_true h_zae₁ hz_true
  exact ⟨(if c m₃ = true then 1 else 0) +
    (if c e₁₃ = true then 1 else 0) + (if c e₂₃ = true then 1 else 0),
    card_filter_lift3_true c, hk_le1 h_ae₁, hk_zero h_ae₁⟩

/-- Three-vertex stellar subdivision gadget inside the triangular face of `d₀`: preserves
triangularity and `3`-vertex-connectivity, advances `ApexGadgetInv P d₀ M` to
`ApexGadgetInv P₃ d_out (M + 1)`, and satisfies the localized two-dart bichromatic bound. -/
theorem stellarGadget3_exists {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) (d₀ : G.Dart) :
    let lift3 (v : V) : Option (Option (Option V)) := some (some (some v))
    ∃ (G₃ : SimpleGraph (Option (Option (Option V)))) (P₃ : G₃.PlanarRotation)
        (d_out : G₃.Dart) (liftD : G.Dart → G₃.Dart),
      P₃.IsTriangularRotation ∧
        (G.IsVertexConnected 3 → G₃.IsVertexConnected 3) ∧
        (∀ d : G.Dart, (liftD d).fst = lift3 d.fst ∧ (liftD d).snd = lift3 d.snd) ∧
        (∀ d : G.Dart, d ≠ d₀ → d ≠ P.facePerm d₀ → d ≠ P.facePerm (P.facePerm d₀) →
          P₃.facePerm (liftD d) = liftD (P.facePerm d)) ∧
        (∀ M : ℕ, ApexGadgetInv P d₀ M → ApexGadgetInv P₃ d_out (M + 1)) ∧
        (∀ (d_keep₁ d_keep₂ : G.Dart),
          d_keep₁ ≠ d₀ → d_keep₁ ≠ P.facePerm d₀ → d_keep₁ ≠ P.facePerm (P.facePerm d₀) →
          d_keep₂ ≠ d₀ → d_keep₂ ≠ P.facePerm d₀ → d_keep₂ ≠ P.facePerm (P.facePerm d₀) →
          ∀ c : Option (Option (Option V)) → Bool,
            (∀ e : G₃.Dart,
              e ≠ liftD d_keep₁ → e ≠ P₃.facePerm (liftD d_keep₁) →
                e ≠ P₃.facePerm (P₃.facePerm (liftD d_keep₁)) →
              e ≠ liftD d_keep₂ → e ≠ P₃.facePerm (liftD d_keep₂) →
                e ≠ P₃.facePerm (P₃.facePerm (liftD d_keep₂)) →
              DartBichromatic P₃ c e) →
            c (lift3 d₀.fst) = true →
            ∃ k : ℕ,
              #{x : Option (Option (Option V)) | c x = true} = #{v : V | c (lift3 v) = true} + k ∧
              k ≤ 1 ∧
              (c (lift3 d₀.snd) = true ∧ c (lift3 (P.facePerm d₀).fst) = true → k = 0)) := by
  intro lift3
  set z := d₀.fst
  set a := d₀.snd
  set b := (P.facePerm d₀).fst
  set P₁ := P.stellarSubdivide d₀ (hP.facePerm_apply_three d₀)
  have hP₁ : P₁.IsTriangularRotation := hP.stellarSubdivide d₀
  set g₁ : (stellarSubdivide G z a b).Dart := d₀.toStellarSubdivide
  set g₂ : (stellarSubdivide G z a b).Dart := ⟨(some z, none), Or.inl rfl⟩
  set G₂ := stellarSubdivide (stellarSubdivide G z a b) g₁.fst g₁.snd (P₁.facePerm g₁).fst
  set P₂ := P₁.stellarSubdivide g₁ (hP₁.facePerm_apply_three g₁)
  have hP₂ : P₂.IsTriangularRotation := hP₁.stellarSubdivide g₁
  set g₂' : G₂.Dart := g₂.toStellarSubdivide
  set G₃ := stellarSubdivide G₂ g₂'.fst g₂'.snd (P₂.facePerm g₂').fst
  set P₃ := P₂.stellarSubdivide g₂' (hP₂.facePerm_apply_three g₂')
  set d_out : G₃.Dart := g₁.toStellarSubdivide.toStellarSubdivide
  obtain ⟨_, _, _, _, hza_ne, hzb_ne, hab_ne⟩ := hP.triangle_of_dart d₀
  obtain ⟨hg₁_fp, hg₂_fp, hg₃_fp, hout₁⟩ := stellarSubdivide_new_faces hP d₀
  set g₃ : (stellarSubdivide G z a b).Dart := ⟨(none, some a), Or.inr (Or.inl rfl)⟩
  obtain ⟨_, _, _, _, hza₁, hzm₁, ham₁⟩ := hP₁.triangle_of_dart g₁
  obtain ⟨hh₁_fp, hh₂_fp, _, hout₂⟩ := stellarSubdivide_new_faces hP₁ g₁
  have hg₂_ne₁ := ne_faceCycle_of_pair_ne hP₁ (d₀ := g₁) (d := g₂)
    (fun h ↦ Option.some_ne_none _ h.2.symm)
    (fun h ↦ Option.some_ne_none _ (h.1.trans hg₁_fp))
    (fun h ↦ hza_ne (Option.some.inj h.1))
  have hg₂'_fp : (P₂.facePerm g₂').fst = some (some b) := by
    rw [hout₂ g₂ hg₂_ne₁.1 hg₂_ne₁.2.1 hg₂_ne₁.2.2]
    exact congrArg Option.some hg₂_fp
  have hg₃_ne₁ := ne_faceCycle_of_pair_ne hP₁ (d₀ := g₁) (d := g₃)
    (fun h ↦ Option.some_ne_none _ h.1.symm)
    (fun h ↦ hza_ne (Option.some.inj h.2.symm))
    (fun h ↦ Option.some_ne_none _ h.1.symm)
  have hg₃'_fp : (P₂.facePerm g₃.toStellarSubdivide).fst = some (some b) := by
    rw [hout₂ g₃ hg₃_ne₁.1 hg₃_ne₁.2.1 hg₃_ne₁.2.2]
    exact congrArg Option.some hg₃_fp
  obtain ⟨_, _, _, _, hz_m₂, hz_b₂, hm_b₂⟩ := hP₂.triangle_of_dart g₂'
  obtain ⟨hq₁_fp, hq₂_fp, _, hout₃⟩ := stellarSubdivide_new_faces hP₂ g₂'
  have hP₃ : P₃.IsTriangularRotation := hP₂.stellarSubdivide g₂'
  have h3_pres : G.IsVertexConnected 3 → G₃.IsVertexConnected 3 := fun h3 ↦
    ((h3.stellarSubdivide hza_ne hab_ne hzb_ne.symm).stellarSubdivide
      hza₁ ham₁ hzm₁.symm).stellarSubdivide hz_m₂ hm_b₂ hz_b₂.symm
  have hd_out_ne₂ := ne_faceCycle_of_pair_ne hP₂ (d₀ := g₂') (d := g₁.toStellarSubdivide)
    (fun h ↦ Option.some_ne_none _ (Option.some.inj h.2))
    (fun h ↦ hzb_ne (Option.some.inj (Option.some.inj (h.1.trans hg₂'_fp))))
    (fun h ↦ Option.some_ne_none _ (Option.some.inj h.1))
  have hd_out_fp : (P₃.facePerm d_out).fst = some none := by
    rw [hout₃ _ hd_out_ne₂.1 hd_out_ne₂.2.1 hd_out_ne₂.2.2]
    exact congrArg Option.some hh₁_fp
  have hout_all : ∀ d : G.Dart, d ≠ d₀ → d ≠ P.facePerm d₀ → d ≠ P.facePerm (P.facePerm d₀) →
      P₃.facePerm d.toStellarSubdivide.toStellarSubdivide.toStellarSubdivide =
        (P.facePerm d).toStellarSubdivide.toStellarSubdivide.toStellarSubdivide := by
    intro d hd0 hd1 hd2
    have hn₁ := ne_faceCycle_of_pair_ne hP₁ (d₀ := g₁) (d := d.toStellarSubdivide)
      (fun h ↦ hd0 (Dart.ext _ _ (Prod.ext (Option.some.inj h.1) (Option.some.inj h.2))))
      (fun h ↦ Option.some_ne_none _ (h.1.trans hg₁_fp))
      (fun h ↦ Option.some_ne_none _ (h.2.trans hg₁_fp))
    have hn₂ := ne_faceCycle_of_pair_ne hP₂ (d₀ := g₂')
      (d := d.toStellarSubdivide.toStellarSubdivide)
      (fun h ↦ Option.some_ne_none _ (Option.some.inj h.2))
      (fun h ↦ hd1 (Dart.ext _ _ (Prod.ext
        (Option.some.inj (Option.some.inj (h.1.trans hg₂'_fp)))
        (Option.some.inj (Option.some.inj h.2) |>.trans (P.facePerm_snd d₀).symm))))
      (fun h ↦ Option.some_ne_none _ (Option.some.inj h.1))
    rw [hout₃ _ hn₂.1 hn₂.2.1 hn₂.2.2, hout₂ _ hn₁.1 hn₁.2.1 hn₁.2.2, hout₁ d hd0 hd1 hd2]
  set h₂' : G₃.Dart :=
    (⟨(some g₁.fst, none), Or.inl rfl⟩ : G₂.Dart).toStellarSubdivide
  set g₃'' : G₃.Dart := g₃.toStellarSubdivide.toStellarSubdivide
  set q₁ : G₃.Dart := g₂'.toStellarSubdivide
  set q₂ : G₃.Dart := ⟨(some g₂'.fst, none), Or.inl rfl⟩
  have hh₂'_fp : (P₃.facePerm h₂').fst = some (some none) := by
    have hn := ne_faceCycle_of_pair_ne hP₂ (d₀ := g₂') (d := ⟨(some g₁.fst, none), Or.inl rfl⟩)
      (fun h ↦ Option.some_ne_none _ h.2.symm)
      (fun h ↦ Option.some_ne_none _ h.2.symm)
      (fun h ↦ Option.some_ne_none _ (Option.some.inj h.1))
    rw [hout₃ _ hn.1 hn.2.1 hn.2.2, Dart.toStellarSubdivide_fst, hh₂_fp, hg₁_fp]
  have hg₃''_fp : (P₃.facePerm g₃'').fst = lift3 b := by
    have hn := ne_faceCycle_of_pair_ne hP₂ (d₀ := g₂') (d := g₃.toStellarSubdivide)
      (fun h ↦ Option.some_ne_none _ (Option.some.inj h.1).symm)
      (fun h ↦ Option.some_ne_none _ (Option.some.inj (h.1.trans hg₂'_fp)).symm)
      (fun h ↦ hab_ne (Option.some.inj (Option.some.inj (h.2.trans hg₂'_fp))))
    rw [hout₃ _ hn.1 hn.2.1 hn.2.2]
    exact congrArg Option.some hg₃'_fp
  have hq₂_fp' : (P₃.facePerm q₂).fst = lift3 b := by
    rw [hq₂_fp, hg₂'_fp]
  let liftD : G.Dart → G₃.Dart := fun d ↦ d.toStellarSubdivide.toStellarSubdivide.toStellarSubdivide
  refine ⟨G₃, P₃, d_out, liftD, hP₃, h3_pres, fun _ ↦ ⟨rfl, rfl⟩, hout_all,
    stellarGadget3_apexInv hP hP₃ d_out h₂' g₃'' q₁ q₂ liftD (fun _ ↦ ⟨rfl, rfl⟩)
      rfl rfl hd_out_fp rfl rfl hh₂'_fp rfl rfl hg₃''_fp rfl rfl hq₁_fp rfl rfl hq₂_fp' hout_all,
    stellarGadget3_modeA hP₃ d_out h₂' g₃'' q₁ q₂ liftD (fun _ ↦ ⟨rfl, rfl⟩)
      rfl rfl hd_out_fp rfl rfl hh₂'_fp rfl rfl hg₃''_fp rfl rfl hq₁_fp rfl rfl hq₂_fp' hout_all⟩

end StellarGadgets

end Papers.arxiv_2608_21585
