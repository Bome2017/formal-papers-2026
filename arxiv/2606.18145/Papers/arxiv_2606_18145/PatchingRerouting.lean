module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouzhen Gu, Lily Wang, Aleksander Kubica,
   "A polynomial-time approximation scheme for minimum-weight decoding of topological codes",
   arXiv:2606.18145, https://arxiv.org/abs/2606.18145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18145.Portals
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Patching and Rerouting Properties for 2D TTI and Toric Codes

This file formalizes Properties `lem:patching` and `lem:rerouting` (`main.tex:373-404`) and
Lemmas `lem:patching_TTI` and `lem:rerouting_TTI` (`main.tex:513-554`) for general 2D TTI codes
whose syndrome has no excitations adjacent to shifted square boundaries. The 2D toric code
specializations and counterexamples to the unadjusted literal bounds are in `ToricPatching.lean`
and `ToricRerouting.lean`.

## Main definitions

* `HasPatchingProperty`, `HasReroutingProperty`: Properties `lem:patching` and `lem:rerouting`.
* `PlaquetteAdjToGrid`, `NoBoundaryExcitations`: plaquettes adjacent to `(c, d)` grid lines and
  the excitation-free boundary condition of Section 5.

## Main results

* `tti_patching_property`: Lemma `lem:patching_TTI` (`g = 4q`, `β = 4q`).
* `tti_rerouting_property`: Lemma `lem:rerouting_TTI` (`g' = 24q²`, `β' = 4q`).
* `patching_disjoint_lowerLevel`: derives item 3 of `HasPatchingProperty` from buffer support.
-/

public section

namespace Papers.arxiv_2606_18145

open InformationTheory.Coding

/-! ### 1. Properties `lem:patching` and `lem:rerouting` -/

/-- **Property `lem:patching` (`main.tex:373-382`)**: for every level `1 ≤ i ≤ i₀`, level-`i`
segment `T`, and global error `e₀` with syndrome `σ`, the restriction `e` of `e₀` to `T^\circ`
admits an equivalent error `e'` supported on `B_T` with:
1. `|e'| ≤ g * sideLen i`,
2. `|supp e' ∩ T| ≤ β`,
3. `(supp e' \ T) ∩ T' = ∅` for every segment `T'` of level `j ≤ i` (the sharp form of item 3
   valid even when `T ⊊ T'`; see `patching_literal_disjoint_subsegment_counterexample`). -/
@[expose] def HasPatchingProperty (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) (σ : Syndrome P.L p₀) (g β : ℕ) : Prop :=
  ∀ (i : ℕ), 1 ≤ i → i ≤ P.i₀ → ∀ (T : Segment P.toGridSpec i) (e₀ : PauliError P.L P.q),
    C.syndrome e₀ = σ →
    let e := restrictError (siteQubits P.q (segInterior sh T)) e₀
    ∃ e' : PauliError P.L P.q,
      errorSupport e' ⊆ siteQubits P.q (segBuffer sh T) ∧
      C.syndrome e' = C.syndrome e ∧
      errorWeight e' ≤ g * P.sideLen i ∧
      (errorSupport e' ∩ siteQubits P.q (segSites sh T)).card ≤ β ∧
      ∀ (j : ℕ), 1 ≤ j → j ≤ i → ∀ (T' : Segment P.toGridSpec j),
        Disjoint (errorSupport e' \ siteQubits P.q (segSites sh T))
          (siteQubits P.q (segSites sh T'))

/-- **Property `lem:rerouting` (`main.tex:396-404`)**: for every level `1 ≤ i ≤ i₀`, level-`i`
segment `T`, and global error `e₀` with syndrome `σ`, the restriction `e` of `e₀` to `T^\circ`
admits an equivalent error `e'` supported on `B_T` with:
1. `supp e' ∩ T ⊆ P_T`,
2. `|supp e' ∩ T| ≤ β' * |supp e \ P_T| + |supp e ∩ P_T|` (in particular `≤ β' * |e|` for
   `1 ≤ β'`, and leaving existing portal qubits unmultiplied),
3. `|e'| ≤ |e| + (g' * L / (2^i * m)) * |supp e \ P_T|` (the sharp weight-increase bound valid
   even when `sideLen i < 2 * m'`; see `rerouting_literal_weight_bound_counterexample`). -/
@[expose] def HasReroutingProperty (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) (σ : Syndrome P.L p₀) (g' β' : ℕ) : Prop :=
  ∀ (i : ℕ), 1 ≤ i → i ≤ P.i₀ → ∀ (T : Segment P.toGridSpec i) (e₀ : PauliError P.L P.q),
    C.syndrome e₀ = σ →
    let e := restrictError (siteQubits P.q (segInterior sh T)) e₀
    let nonPortalWt := (errorSupport e \ P.segPortals sh T).card
    let portalWt := (errorSupport e ∩ P.segPortals sh T).card
    ∃ e' : PauliError P.L P.q,
      errorSupport e' ⊆ siteQubits P.q (segBuffer sh T) ∧
      C.syndrome e' = C.syndrome e ∧
      errorSupport e' ∩ siteQubits P.q (segSites sh T) ⊆ P.segPortals sh T ∧
      (errorSupport e' ∩ siteQubits P.q (segSites sh T)).card ≤ β' * nonPortalWt + portalWt ∧
      (errorWeight e' : ℝ) ≤ (errorWeight e : ℝ) +
        ((g' * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ))) * (nonPortalWt : ℝ)

/-- Any error supported on `siteQubits q (segBuffer sh T)` automatically satisfies item 3 of
`HasPatchingProperty` by Lemma `lem:bufferproperties`. -/
theorem patching_disjoint_lowerLevel {G : GridSpec} (sh : Shift G) {i : ℕ} (hi : i ≤ G.i₀)
    (T : Segment G i) {e' : PauliError G.L G.q}
    (hbuf : errorSupport e' ⊆ siteQubits G.q (segBuffer sh T)) :
    ∀ (j : ℕ), 1 ≤ j → j ≤ i → ∀ (T' : Segment G j),
      Disjoint (errorSupport e' \ siteQubits G.q (segSites sh T))
        (siteQubits G.q (segSites sh T')) := by
  intro j _ hji T'
  rw [Finset.disjoint_left]
  intro ⟨v, b⟩ hv1 hv2
  rw [Finset.mem_sdiff] at hv1
  have hvBuf : v ∈ segBuffer sh T := (mem_siteQubits (q := G.q)).mp (hbuf hv1.1)
  have hvNotT : v ∉ segSites sh T := fun h ↦ hv1.2 ((mem_siteQubits (q := G.q)).mpr h)
  have hvT' : v ∈ segSites sh T' := (mem_siteQubits (q := G.q)).mp hv2
  exact Finset.disjoint_left.mp
    (buffer_disjoint_of_level_ge sh (Nat.le_trans hji hi) hji hi T' T)
    (Finset.mem_sdiff.mpr ⟨hvBuf, hvNotT⟩) hvT'

/-! ### 2. Boundary-adjacent plaquettes and `NoBoundaryExcitations` -/

/-- A plaquette `p` is adjacent to the `(c, d)` dissection grid if at least one of its four
vertices lies on some `(c, d)` grid line. -/
@[expose] def PlaquetteAdjToGrid {G : GridSpec} (c d : Fin G.s₀) (p : Plaquette G.L) : Prop :=
  ∃ ℓ : GridLine G, ∃ v ∈ plaquetteVertices p, v ∈ lineSites c d ℓ

/-- Syndrome `σ` has no excitations on plaquettes adjacent to the `(c, d)` grid lines
(`main.tex:485, 515, 544`). Note this condition depends only on `(c, d)`, not on `(a, b)`. -/
@[expose] def NoBoundaryExcitations {G : GridSpec} {p₀ : ℕ} (c d : Fin G.s₀)
    (σ : Syndrome G.L p₀) : Prop :=
  ∀ p : Plaquette G.L, PlaquetteAdjToGrid c d p → ∀ k : Fin p₀, σ (p, k) = 0

/-! ### 3. General 2D TTI Ring Annihilation, Patching (`lem:patching_TTI`), and Rerouting
(`lem:rerouting_TTI`) -/

private theorem plaquetteVertices_segOffsetPoint {G : GridSpec} (sh : Shift G) {i : ℕ}
    (T : Segment G i) (t : ℕ) (d : ℤ) :
    plaquetteVertices (segOffsetPoint sh T t d) =
      {segOffsetPoint sh T t d, segOffsetPoint sh T (t + 1) d,
       segOffsetPoint sh T t (d + 1), segOffsetPoint sh T (t + 1) (d + 1)} := by
  ext ⟨vx, vy⟩
  simp only [mem_plaquetteVertices, Finset.mem_insert, Finset.mem_singleton]
  have h1 : ∀ a : ℕ, ((a + (t + 1) : ℕ) : ZMod G.L) = ((a + t : ℕ) : ZMod G.L) + 1 := fun a ↦ by
    push_cast; ring
  have h2 : ((d + 1 : ℤ) : ZMod G.L) = (d : ZMod G.L) + 1 := by push_cast; rfl
  cases ho : T.orient with
  | horiz =>
    simp only [segOffsetPoint_of_horiz sh ho, Prod.ext_iff, h1, h2]
    constructor
    · rintro ⟨hx | hx, hy | hy⟩
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hx, by rw [hy]; ring⟩))
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hx, by rw [hy]; ring⟩))
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨Or.inl hx, Or.inl hy⟩
      · exact ⟨Or.inr hx, Or.inl hy⟩
      · exact ⟨Or.inl hx, Or.inr (by rw [hy]; ring)⟩
      · exact ⟨Or.inr hx, Or.inr (by rw [hy]; ring)⟩
  | vert =>
    simp only [segOffsetPoint_of_vert sh ho, Prod.ext_iff, h1, h2]
    constructor
    · rintro ⟨hx | hx, hy | hy⟩
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [hx]; ring, hy⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [hx]; ring, hy⟩))
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨Or.inl hx, Or.inl hy⟩
      · exact ⟨Or.inl hx, Or.inr hy⟩
      · exact ⟨Or.inr (by rw [hx]; ring), Or.inl hy⟩
      · exact ⟨Or.inr (by rw [hx]; ring), Or.inr hy⟩

private theorem isAdjPlaquette_segOffsetPoint_t {G : GridSpec} (sh : Shift G) {i : ℕ}
    (T : Segment G i) (t : ℕ) (d : ℤ) :
    IsAdjPlaquette (segOffsetPoint sh T (t + 1) d) (segOffsetPoint sh T t d) := by
  have h1 : ∀ a : ℕ, ((a + (t + 1) : ℕ) : ZMod G.L) = ((a + t : ℕ) : ZMod G.L) + 1 := fun a ↦ by
    push_cast; ring
  cases ho : T.orient with
  | horiz =>
    rw [segOffsetPoint_of_horiz sh ho, segOffsetPoint_of_horiz sh ho, h1]
    exact (isAdjPlaquette_add_one_fst _ _).symm
  | vert =>
    rw [segOffsetPoint_of_vert sh ho, segOffsetPoint_of_vert sh ho, h1]
    exact (isAdjPlaquette_add_one_snd _ _).symm

private theorem isAdjPlaquette_segOffsetPoint_d {G : GridSpec} (sh : Shift G) {i : ℕ}
    (T : Segment G i) (t : ℕ) (d : ℤ) :
    IsAdjPlaquette (segOffsetPoint sh T t d) (segOffsetPoint sh T t (d + 1)) := by
  have h2 : ((d + 1 : ℤ) : ZMod G.L) = (d : ZMod G.L) + 1 := by push_cast; rfl
  cases ho : T.orient with
  | horiz =>
    rw [segOffsetPoint_of_horiz sh ho, segOffsetPoint_of_horiz sh ho, h2, ← add_assoc]
    exact isAdjPlaquette_add_one_snd _ _
  | vert =>
    rw [segOffsetPoint_of_vert sh ho, segOffsetPoint_of_vert sh ho, h2, ← add_assoc]
    exact isAdjPlaquette_add_one_fst _ _

private def boxSites {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) (a b : ℕ) :
    Finset (Site G.L) :=
  ((Finset.Icc a b) ×ˢ (Finset.Icc (-1 : ℤ) 1)).image fun p ↦ segOffsetPoint sh T p.1 p.2

private def ringPlaquettes {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) (a b : ℕ) :
    Finset (Plaquette G.L) :=
  ((Finset.Icc (a - 1) b).image fun t ↦ segOffsetPoint sh T t 1) ∪
  ((Finset.Icc (a - 1) b).image fun t ↦ segOffsetPoint sh T t (-2)) ∪
  {segOffsetPoint sh T (a - 1) (-1), segOffsetPoint sh T (a - 1) 0,
   segOffsetPoint sh T b (-1), segOffsetPoint sh T b 0}

private theorem ring_path_horiz {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i)
    {a b : ℕ} (d : ℤ) (hd : d = 1 ∨ d = -2)
    (t : ℕ) (ht1 : a - 1 ≤ t) (ht2 : t ≤ b) :
    ∃ path, Code2DTTI.IsPlaquettePath (ringPlaquettes sh T a b)
      (segOffsetPoint sh T t d) (segOffsetPoint sh T (a - 1) d) path := by
  have hmem : ∀ u, a - 1 ≤ u → u ≤ b →
      segOffsetPoint sh T u d ∈ ringPlaquettes sh T a b := by
    intro u hu1 hu2
    unfold ringPlaquettes
    rcases hd with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu1, hu2⟩, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu1, hu2⟩, rfl⟩))
  obtain ⟨k, rfl⟩ : ∃ k, t = (a - 1) + k := ⟨t - (a - 1), by omega⟩
  induction k with
  | zero =>
    refine ⟨[], rfl, hmem (a - 1) le_rfl (by omega)⟩
  | succ k ih =>
    obtain ⟨path, hpath⟩ := ih (by omega) (by omega)
    refine ⟨segOffsetPoint sh T ((a - 1) + k) d :: path,
      hmem ((a - 1) + (k + 1)) (by omega) ht2,
      isAdjPlaquette_segOffsetPoint_t sh T ((a - 1) + k) d, hpath⟩

private theorem ringPlaquettes_connected {G : GridSpec} (sh : Shift G) {i : ℕ}
    (T : Segment G i) {a b : ℕ} (hab : a ≤ b) :
    let target := segOffsetPoint sh T (a - 1) 1
    target ∈ ringPlaquettes sh T a b ∧
    ∀ p ∈ ringPlaquettes sh T a b,
      ∃ path, Code2DTTI.IsPlaquettePath (ringPlaquettes sh T a b) p target path := by
  intro target
  have ha_le : a - 1 ≤ b := by omega
  have hmem_top : ∀ u, a - 1 ≤ u → u ≤ b →
      segOffsetPoint sh T u 1 ∈ ringPlaquettes sh T a b := fun u hu1 hu2 ↦
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu1, hu2⟩, rfl⟩))
  have hmem_bot : ∀ u, a - 1 ≤ u → u ≤ b →
      segOffsetPoint sh T u (-2) ∈ ringPlaquettes sh T a b := fun u hu1 hu2 ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu1, hu2⟩, rfl⟩))
  have hmem_lm1 : segOffsetPoint sh T (a - 1) (-1) ∈ ringPlaquettes sh T a b := by
    unfold ringPlaquettes; simp
  have hmem_l0 : segOffsetPoint sh T (a - 1) 0 ∈ ringPlaquettes sh T a b := by
    unfold ringPlaquettes; simp
  have hmem_rm1 : segOffsetPoint sh T b (-1) ∈ ringPlaquettes sh T a b := by
    unfold ringPlaquettes; simp
  have hmem_r0 : segOffsetPoint sh T b 0 ∈ ringPlaquettes sh T a b := by
    unfold ringPlaquettes; simp
  have hpath_l0 : ∃ path, Code2DTTI.IsPlaquettePath (ringPlaquettes sh T a b)
      (segOffsetPoint sh T (a - 1) 0) target path :=
    ⟨[target], hmem_l0, by simpa using isAdjPlaquette_segOffsetPoint_d sh T (a - 1) 0,
      rfl, hmem_top (a - 1) le_rfl ha_le⟩
  have hpath_lm1 : ∃ path, Code2DTTI.IsPlaquettePath (ringPlaquettes sh T a b)
      (segOffsetPoint sh T (a - 1) (-1)) target path := by
    obtain ⟨p0, hp0⟩ := hpath_l0
    exact ⟨segOffsetPoint sh T (a - 1) 0 :: p0, hmem_lm1,
      by simpa using isAdjPlaquette_segOffsetPoint_d sh T (a - 1) (-1), hp0⟩
  have hpath_lm2 : ∃ path, Code2DTTI.IsPlaquettePath (ringPlaquettes sh T a b)
      (segOffsetPoint sh T (a - 1) (-2)) target path := by
    obtain ⟨pm1, hpm1⟩ := hpath_lm1
    exact ⟨segOffsetPoint sh T (a - 1) (-1) :: pm1, hmem_bot (a - 1) le_rfl ha_le,
      by simpa using isAdjPlaquette_segOffsetPoint_d sh T (a - 1) (-2), hpm1⟩
  have hcat : ∀ {J : Finset (Plaquette G.L)} {p q r : Plaquette G.L} {l₁ l₂ : List (Plaquette G.L)},
      Code2DTTI.IsPlaquettePath J p q l₁ → Code2DTTI.IsPlaquettePath J q r l₂ →
      Code2DTTI.IsPlaquettePath J p r (l₁ ++ l₂) := by
    intro J p q r l₁ l₂ h₁ h₂
    induction l₁ generalizing p with
    | nil => rcases h₁ with ⟨rfl, _⟩; exact h₂
    | cons x xs ih =>
      rcases h₁ with ⟨hpJ, hadj, hrest⟩
      exact ⟨hpJ, hadj, ih hrest⟩
  refine ⟨hmem_top (a - 1) le_rfl ha_le, ?_⟩
  intro p hp
  unfold ringPlaquettes at hp
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton] at hp
  rcases hp with ((⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩) | rfl | rfl | rfl | rfl)
  · exact ring_path_horiz sh T 1 (Or.inl rfl) t ht1 ht2
  · obtain ⟨l₁, hl₁⟩ := ring_path_horiz sh T (-2) (Or.inr rfl) t ht1 ht2
    obtain ⟨l₂, hl₂⟩ := hpath_lm2
    exact ⟨l₁ ++ l₂, hcat hl₁ hl₂⟩
  · exact hpath_lm1
  · exact hpath_l0
  · obtain ⟨lt, hlt⟩ := ring_path_horiz sh T 1 (Or.inl rfl) b ha_le le_rfl
    have hr0 : Code2DTTI.IsPlaquettePath (ringPlaquettes sh T a b)
        (segOffsetPoint sh T b 0) target (segOffsetPoint sh T b 1 :: lt) :=
      ⟨hmem_r0, by simpa using isAdjPlaquette_segOffsetPoint_d sh T b 0, hlt⟩
    exact ⟨segOffsetPoint sh T b 0 :: segOffsetPoint sh T b 1 :: lt, hmem_rm1,
      by simpa using isAdjPlaquette_segOffsetPoint_d sh T b (-1), hr0⟩
  · obtain ⟨lt, hlt⟩ := ring_path_horiz sh T 1 (Or.inl rfl) b ha_le le_rfl
    exact ⟨segOffsetPoint sh T b 1 :: lt, hmem_r0,
      by simpa using isAdjPlaquette_segOffsetPoint_d sh T b 0, hlt⟩

private theorem regionVertices_ringPlaquettes_props {G : GridSpec} (sh : Shift G) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ G.i₀) (T : Segment G i) {a b : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ G.sideLen i - 2) :
    regionVertices (ringPlaquettes sh T a b) ⊆ segBuffer sh T ∧
    (regionVertices (ringPlaquettes sh T a b)).card ≤ 4 * (b - a + 3) + 4 ∧
    regionVertices (ringPlaquettes sh T a b) ∩ segSites sh T ⊆
      {segPoint sh T (a - 1), segPoint sh T a, segPoint sh T b, segPoint sh T (b + 1)} ∧
    boxSites sh T a b \ ((Finset.Ioo a b).image (segPoint sh T)) ⊆
      regionVertices (ringPlaquettes sh T a b) := by
  have hs_lt : G.sideLen i < G.L := G.sideLen_lt_L hi1 hi2
  let offT : Finset (Site G.L) :=
    ((Finset.Icc (a - 1) (b + 1)) ×ˢ ({-2, -1, 1, 2} : Finset ℤ)).image
      fun p ↦ segOffsetPoint sh T p.1 p.2
  let onT : Finset (Site G.L) :=
    {segPoint sh T (a - 1), segPoint sh T a, segPoint sh T b, segPoint sh T (b + 1)}
  have hsub_union : regionVertices (ringPlaquettes sh T a b) ⊆ offT ∪ onT := by
    intro v hv
    rw [mem_regionVertices] at hv
    obtain ⟨p, hpJ, hvp⟩ := hv
    unfold ringPlaquettes at hpJ
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton] at hpJ
    have hmem_off : ∀ (t : ℕ) (d : ℤ), a - 1 ≤ t → t ≤ b + 1 →
        (d = -2 ∨ d = -1 ∨ d = 1 ∨ d = 2) → segOffsetPoint sh T t d ∈ offT ∪ onT := by
      intro t d ht1 ht2 hd
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(t, d), Finset.mem_product.mpr ?_, rfl⟩)
      exact ⟨Finset.mem_Icc.mpr ⟨ht1, ht2⟩, by simp [hd]⟩
    rcases hpJ with ((⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩) | rfl | rfl | rfl | rfl)
    · rw [plaquetteVertices_segOffsetPoint] at hvp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
      rcases hvp with rfl | rfl | rfl | rfl
      · exact hmem_off t 1 ht1 (by omega) (by omega)
      · exact hmem_off (t + 1) 1 (by omega) (by omega) (by omega)
      · exact hmem_off t 2 ht1 (by omega) (by omega)
      · exact hmem_off (t + 1) 2 (by omega) (by omega) (by omega)
    · rw [plaquetteVertices_segOffsetPoint] at hvp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
      rcases hvp with rfl | rfl | rfl | rfl
      · exact hmem_off t (-2) ht1 (by omega) (by omega)
      · exact hmem_off (t + 1) (-2) (by omega) (by omega) (by omega)
      · exact hmem_off t (-1) ht1 (by omega) (by omega)
      · exact hmem_off (t + 1) (-1) (by omega) (by omega) (by omega)
    · rw [plaquetteVertices_segOffsetPoint] at hvp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
      rcases hvp with rfl | rfl | rfl | rfl
      · exact hmem_off (a - 1) (-1) le_rfl (by omega) (by omega)
      · exact hmem_off (a - 1 + 1) (-1) (by omega) (by omega) (by omega)
      · exact Finset.mem_union_right _ (by simp [onT, segPoint_eq_segOffsetPoint])
      · have ha1 : a - 1 + 1 = a := by omega
        rw [ha1]; exact Finset.mem_union_right _ (by simp [onT, segPoint_eq_segOffsetPoint])
    · rw [plaquetteVertices_segOffsetPoint] at hvp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
      rcases hvp with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_right _ (by simp [onT, segPoint_eq_segOffsetPoint])
      · have ha1 : a - 1 + 1 = a := by omega
        rw [ha1]; exact Finset.mem_union_right _ (by simp [onT, segPoint_eq_segOffsetPoint])
      · exact hmem_off (a - 1) 1 le_rfl (by omega) (by omega)
      · exact hmem_off (a - 1 + 1) 1 (by omega) (by omega) (by omega)
    · rw [plaquetteVertices_segOffsetPoint] at hvp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
      rcases hvp with rfl | rfl | rfl | rfl
      · exact hmem_off b (-1) (by omega) (by omega) (by omega)
      · exact hmem_off (b + 1) (-1) (by omega) le_rfl (by omega)
      · exact Finset.mem_union_right _ (by simp [onT, segPoint_eq_segOffsetPoint])
      · exact Finset.mem_union_right _ (by simp [onT, segPoint_eq_segOffsetPoint])
    · rw [plaquetteVertices_segOffsetPoint] at hvp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
      rcases hvp with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_right _ (by simp [onT, segPoint_eq_segOffsetPoint])
      · exact Finset.mem_union_right _ (by simp [onT, segPoint_eq_segOffsetPoint])
      · exact hmem_off b 1 (by omega) (by omega) (by omega)
      · exact hmem_off (b + 1) 1 (by omega) le_rfl (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hsub_union.trans (Finset.union_subset ?_ ?_)
    · intro v hv
      simp only [offT, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton] at hv
      obtain ⟨⟨t, d⟩, ⟨⟨ht1, ht2⟩, hd⟩, rfl⟩ := hv
      exact (mem_segBuffer sh T).mpr ⟨t, d, by omega, by omega, by omega, by omega, rfl⟩
    · intro v hv
      simp only [onT, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        exact (mem_segBuffer sh T).mpr ⟨_, 0, by omega, by omega, by omega, by omega, rfl⟩
  · have hoff_card : offT.card ≤ 4 * (b - a + 3) := by
      calc offT.card
          ≤ ((Finset.Icc (a - 1) (b + 1)) ×ˢ ({-2, -1, 1, 2} : Finset ℤ)).card :=
            Finset.card_image_le
        _ = (Finset.Icc (a - 1) (b + 1)).card * ({-2, -1, 1, 2} : Finset ℤ).card :=
            Finset.card_product _ _
        _ = (b + 1 + 1 - (a - 1)) * 4 := by simp
        _ = 4 * (b - a + 3) := by omega
    have hon_card : onT.card ≤ 4 := by
      unfold onT
      calc ({_, _, _, _} : Finset (Site G.L)).card
          ≤ ({_, _, _} : Finset (Site G.L)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({_, _} : Finset (Site G.L)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({_} : Finset (Site G.L)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    calc (regionVertices (ringPlaquettes sh T a b)).card
        ≤ (offT ∪ onT).card := Finset.card_le_card hsub_union
      _ ≤ offT.card + onT.card := Finset.card_union_le _ _
      _ ≤ 4 * (b - a + 3) + 4 := Nat.add_le_add hoff_card hon_card
  · intro v hv
    rw [Finset.mem_inter] at hv
    have hvU := hsub_union hv.1
    rw [Finset.mem_union] at hvU
    rcases hvU with hvOff | hvOn
    · exfalso
      simp only [offT, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton] at hvOff
      obtain ⟨⟨t, d⟩, ⟨⟨ht1, ht2⟩, hd⟩, rfl⟩ := hvOff
      obtain ⟨t', ht', heq⟩ := (mem_segSites sh T).mp hv.2
      have hne := (segOffsetPoint_inj sh T (t₁ := t') (t₂ := t) (d₁ := 0) (d₂ := d)
        (by omega) (by omega) (by omega) (by omega) heq).2
      omega
    · exact hvOn
  · intro v hv
    rw [Finset.mem_sdiff] at hv
    rcases hv with ⟨hbox, hnotOpen⟩
    simp only [boxSites, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hbox
    obtain ⟨⟨t, d⟩, ⟨⟨ht1, ht2⟩, ⟨hd1, hd2⟩⟩, rfl⟩ := hbox
    rw [mem_regionVertices]
    rcases (by omega : d = -1 ∨ d = 0 ∨ d = 1) with rfl | rfl | rfl
    · refine ⟨segOffsetPoint sh T t (-2), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, ht2⟩, rfl⟩))
      · rw [plaquetteVertices_segOffsetPoint]
        have : (-2 : ℤ) + 1 = -1 := by norm_num
        simp [this]
    · have hta_or_b : t = a ∨ t = b := by
        by_contra h
        push Not at h
        apply hnotOpen
        exact Finset.mem_image.mpr ⟨t, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, rfl⟩
      rcases hta_or_b with hta | htb
      · subst hta
        refine ⟨segOffsetPoint sh T (t - 1) 0, by unfold ringPlaquettes; simp, ?_⟩
        rw [plaquetteVertices_segOffsetPoint]
        have ha1 : t - 1 + 1 = t := by omega
        simp [ha1]
      · subst htb
        refine ⟨segOffsetPoint sh T t 0, by unfold ringPlaquettes; simp, ?_⟩
        rw [plaquetteVertices_segOffsetPoint]
        simp
    · refine ⟨segOffsetPoint sh T t 1, ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, ht2⟩, rfl⟩))
      · rw [plaquetteVertices_segOffsetPoint]
        simp

/-- **Core Rectangular-Ring Annihilation Lemma (`main.tex:519-525, 549-553`)**: under
`NoBoundaryExcitations`, for any segment `T` (`1 ≤ i ≤ i₀`) and interval `[a, b]` with
`2 ≤ a ≤ b ≤ sideLen i - 2`, the restriction of `e₀` to `boxSites sh T a b = [a, b] × {-1, 0, 1}`
admits an equivalent error supported on `regionVertices (ringPlaquettes sh T a b)`. -/
private theorem tti_ring_annihilate {G : GridSpec} {p₀ : ℕ} (C : Code2DTTI G.L G.q p₀)
    (sh : Shift G) {i : ℕ} (_hi1 : 1 ≤ i) (hi2 : i ≤ G.i₀) (T : Segment G i)
    {σ : Syndrome G.L p₀} (hno : NoBoundaryExcitations sh.c sh.d σ)
    {e₀ : PauliError G.L G.q} (he₀ : C.syndrome e₀ = σ)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ G.sideLen i - 2) :
    ∃ e' : PauliError G.L G.q,
      errorSupport e' ⊆ siteQubits G.q (regionVertices (ringPlaquettes sh T a b)) ∧
      C.syndrome e' = C.syndrome (restrictError (siteQubits G.q (boxSites sh T a b)) e₀) := by
  obtain ⟨htarget, hconn⟩ := ringPlaquettes_connected sh T hab
  refine C.exists_equiv_supported_on_region htarget hconn ?_
  intro p hpNotJ k
  let eBox := restrictError (siteQubits G.q (boxSites sh T a b)) e₀
  by_cases hdisj : Disjoint (siteQubits G.q (boxSites sh T a b))
      (siteQubits G.q (plaquetteVertices p))
  · refine C.syndrome_eq_zero_of_disjoint_plaquette (fun v hv j hvmem ↦ ?_) k
    rw [errorSupport_restrictError] at hvmem
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hvmem).2
      ((mem_siteQubits (q := G.q)).mpr hv)
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨⟨v, _⟩, hvBox, hvP⟩ := hdisj
    rw [mem_siteQubits] at hvBox hvP
    simp only [boxSites, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hvBox
    obtain ⟨⟨t, d⟩, ⟨⟨ht1, ht2⟩, ⟨hd1, hd2⟩⟩, rfl⟩ := hvBox
    have hp_form : ∃ (t' : ℕ) (d' : ℤ), (t' = t - 1 ∨ t' = t) ∧ (d' = d - 1 ∨ d' = d) ∧
        p = segOffsetPoint sh T t' d' := by
      rw [mem_plaquetteVertices] at hvP
      rcases p with ⟨px, py⟩
      have hsub1 : ∀ (n : ℕ), 1 ≤ n → ((n : ℕ) : ZMod G.L) - 1 = ((n - 1 : ℕ) : ZMod G.L) := by
        intro n hn; rw [Nat.cast_sub hn]; simp
      cases ho : T.orient with
      | horiz =>
        rw [segOffsetPoint_of_horiz sh ho] at hvP
        have hpx : px = ((sh.xOriginNat + T.segPos.val * G.sideLen i + t : ℕ) : ZMod G.L) ∨
            px = ((sh.xOriginNat + T.segPos.val * G.sideLen i + (t - 1) : ℕ) : ZMod G.L) := by
          rcases hvP.1 with h | h
          · exact Or.inl h.symm
          · right
            have : px = ((sh.xOriginNat + T.segPos.val * G.sideLen i + t : ℕ) : ZMod G.L) - 1 :=
              eq_sub_of_add_eq h.symm
            rw [this, hsub1 _ (by omega)]
            congr 1; omega
        have hpy : py = ((sh.yOriginNat + T.linePos.val * G.sideLen i : ℕ) : ZMod G.L) +
              (d : ZMod G.L) ∨
            py = ((sh.yOriginNat + T.linePos.val * G.sideLen i : ℕ) : ZMod G.L) +
              ((d - 1 : ℤ) : ZMod G.L) := by
          rcases hvP.2 with h | h
          · exact Or.inl h.symm
          · right
            have : py = (((sh.yOriginNat + T.linePos.val * G.sideLen i : ℕ) : ZMod G.L) +
                (d : ZMod G.L)) - 1 := eq_sub_of_add_eq h.symm
            rw [this]; push_cast; ring
        rcases hpx with hpx | hpx <;> rcases hpy with hpy | hpy
        · exact ⟨t, d, Or.inr rfl, Or.inr rfl, by rw [segOffsetPoint_of_horiz sh ho, hpx, hpy]⟩
        · exact ⟨t, d - 1, Or.inr rfl, Or.inl rfl, by rw [segOffsetPoint_of_horiz sh ho, hpx, hpy]⟩
        · exact ⟨t - 1, d, Or.inl rfl, Or.inr rfl, by rw [segOffsetPoint_of_horiz sh ho, hpx, hpy]⟩
        · exact ⟨t - 1, d - 1, Or.inl rfl, Or.inl rfl,
            by rw [segOffsetPoint_of_horiz sh ho, hpx, hpy]⟩
      | vert =>
        rw [segOffsetPoint_of_vert sh ho] at hvP
        have hpx : px = ((sh.xOriginNat + T.linePos.val * G.sideLen i : ℕ) : ZMod G.L) +
              (d : ZMod G.L) ∨
            px = ((sh.xOriginNat + T.linePos.val * G.sideLen i : ℕ) : ZMod G.L) +
              ((d - 1 : ℤ) : ZMod G.L) := by
          rcases hvP.1 with h | h
          · exact Or.inl h.symm
          · right
            have : px = (((sh.xOriginNat + T.linePos.val * G.sideLen i : ℕ) : ZMod G.L) +
                (d : ZMod G.L)) - 1 := eq_sub_of_add_eq h.symm
            rw [this]; push_cast; ring
        have hpy : py = ((sh.yOriginNat + T.segPos.val * G.sideLen i + t : ℕ) : ZMod G.L) ∨
            py = ((sh.yOriginNat + T.segPos.val * G.sideLen i + (t - 1) : ℕ) : ZMod G.L) := by
          rcases hvP.2 with h | h
          · exact Or.inl h.symm
          · right
            have : py = ((sh.yOriginNat + T.segPos.val * G.sideLen i + t : ℕ) : ZMod G.L) - 1 :=
              eq_sub_of_add_eq h.symm
            rw [this, hsub1 _ (by omega)]
            congr 1; omega
        rcases hpx with hpx | hpx <;> rcases hpy with hpy | hpy
        · exact ⟨t, d, Or.inr rfl, Or.inr rfl, by rw [segOffsetPoint_of_vert sh ho, hpx, hpy]⟩
        · exact ⟨t - 1, d, Or.inl rfl, Or.inr rfl, by rw [segOffsetPoint_of_vert sh ho, hpx, hpy]⟩
        · exact ⟨t, d - 1, Or.inr rfl, Or.inl rfl, by rw [segOffsetPoint_of_vert sh ho, hpx, hpy]⟩
        · exact ⟨t - 1, d - 1, Or.inl rfl, Or.inl rfl,
            by rw [segOffsetPoint_of_vert sh ho, hpx, hpy]⟩
    obtain ⟨t', d', ht', hd', rfl⟩ := hp_form
    have ht'_range : a - 1 ≤ t' ∧ t' ≤ b := by omega
    have hd'_range : -2 ≤ d' ∧ d' ≤ 1 := by omega
    have hd'_not1 : d' ≠ 1 := fun h ↦ hpNotJ (by
      subst h
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨t', Finset.mem_Icc.mpr ht'_range, rfl⟩)))
    have hd'_notm2 : d' ≠ -2 := fun h ↦ hpNotJ (by
      subst h
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨t', Finset.mem_Icc.mpr ht'_range, rfl⟩)))
    have hd'_in : d' = -1 ∨ d' = 0 := by omega
    have ht'_notl : t' ≠ a - 1 := fun h ↦ hpNotJ (by
      subst h
      rcases hd'_in with rfl | rfl <;> (unfold ringPlaquettes; simp))
    have ht'_notr : t' ≠ b := fun h ↦ hpNotJ (by
      subst h
      rcases hd'_in with rfl | rfl <;> (unfold ringPlaquettes; simp))
    have ht'_in : a ≤ t' ∧ t' + 1 ≤ b := by omega
    have hall : plaquetteVertices (segOffsetPoint sh T t' d') ⊆ boxSites sh T a b := by
      rw [plaquetteVertices_segOffsetPoint]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [boxSites, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨(t', d'), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩
      · exact ⟨(t' + 1, d'), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩
      · exact ⟨(t', d' + 1), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩
      · exact ⟨(t' + 1, d' + 1), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩
    rw [C.syndrome_restrict_eq_of_plaquette_subset hall k, he₀]
    refine hno (segOffsetPoint sh T t' d') ?_ k
    refine ⟨segGridLine sh T, segPoint sh T t', ?_, ?_⟩
    · rw [plaquetteVertices_segOffsetPoint]
      rcases hd'_in with rfl | rfl
      · simp [segPoint_eq_segOffsetPoint]
      · simp [segPoint_eq_segOffsetPoint]
    · exact segSites_subset_lineSites sh hi2 T ((mem_segSites sh T).mpr ⟨t', by omega, rfl⟩)

/-- **Lemma `lem:patching_TTI` (`main.tex:513-527`)**: for any 2D TTI code and any syndrome `σ` with
`NoBoundaryExcitations sh.c sh.d σ`, Property `lem:patching` holds with `g = 4 * q` and
`β = 4 * q`. -/
theorem tti_patching_property (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) {σ : Syndrome P.L p₀} (hno : NoBoundaryExcitations sh.c sh.d σ) :
    HasPatchingProperty P C sh σ (4 * P.q) (4 * P.q) := by
  intro i hi1 hi2 T e₀ he₀
  dsimp only
  have hs4 := P.four_le_sideLen i
  let a := 2
  let b := P.sideLen i - 2
  have ha : 2 ≤ a := le_rfl
  have hab : a ≤ b := by omega
  have hb : b ≤ P.sideLen i - 2 := le_rfl
  obtain ⟨hbuf, hcardJ, honT, hboxDiff⟩ :=
    regionVertices_ringPlaquettes_props sh hi1 hi2 T ha hab hb
  obtain ⟨eJ, heJ_supp, heJ_syn⟩ := tti_ring_annihilate C sh hi1 hi2 T hno he₀ ha hab hb
  let U := siteQubits P.q (boxSites sh T a b)
  let W := siteQubits P.q (segInterior sh T)
  let eDiff := restrictError (U \ W ∪ W \ U) e₀
  let e' := eJ + eDiff
  have hsymm_sub : U \ W ∪ W \ U ⊆ siteQubits P.q (regionVertices (ringPlaquettes sh T a b)) := by
    refine Finset.union_subset ?_ ?_
    · intro ⟨v, j⟩ hv
      rw [Finset.mem_sdiff, mem_siteQubits, mem_siteQubits] at hv
      rw [mem_siteQubits]
      refine hboxDiff (Finset.mem_sdiff.mpr ⟨hv.1, ?_⟩)
      intro hvOpen
      apply hv.2
      simp only [Finset.mem_image, Finset.mem_Ioo] at hvOpen
      obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hvOpen
      exact (mem_segInterior sh T).mpr ⟨t, by omega, by omega, rfl⟩
    · intro ⟨v, j⟩ hv
      rw [Finset.mem_sdiff, mem_siteQubits, mem_siteQubits] at hv
      rw [mem_siteQubits]
      obtain ⟨t, ht1, ht2, rfl⟩ := (mem_segInterior sh T).mp hv.1
      have hts : t = 1 ∨ t = P.sideLen i - 1 := by
        by_contra h
        push Not at h
        apply hv.2
        exact Finset.mem_image.mpr ⟨(t, 0),
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩, rfl⟩
      rw [mem_regionVertices]
      rcases hts with rfl | rfl
      · refine ⟨segOffsetPoint sh T (a - 1) 0, by unfold ringPlaquettes; simp, ?_⟩
        rw [plaquetteVertices_segOffsetPoint]
        have ha1 : a - 1 = 1 := rfl
        simp [segPoint_eq_segOffsetPoint, ha1]
      · refine ⟨segOffsetPoint sh T b 0, by unfold ringPlaquettes; simp, ?_⟩
        rw [plaquetteVertices_segOffsetPoint]
        have hb1 : b + 1 = P.sideLen i - 1 := by omega
        simp [segPoint_eq_segOffsetPoint, hb1]
  have he'_suppJ : errorSupport e' ⊆ siteQubits P.q (regionVertices (ringPlaquettes sh T a b)) := by
    refine (errorSupport_add_subset eJ eDiff).trans (Finset.union_subset heJ_supp ?_)
    rw [errorSupport_restrictError]
    exact Finset.inter_subset_right.trans hsymm_sub
  have he'_buf : errorSupport e' ⊆ siteQubits P.q (segBuffer sh T) :=
    he'_suppJ.trans fun ⟨v, j⟩ hv ↦
      (mem_siteQubits (q := P.q)).mpr (hbuf ((mem_siteQubits (q := P.q)).mp hv))
  have he_eq : restrictError U e₀ + eDiff = restrictError W e₀ := by
    funext q
    simp only [Pi.add_apply, eDiff]
    by_cases hU : q ∈ U <;> by_cases hW : q ∈ W
    · have hnot : q ∉ U \ W ∪ W \ U := by simp [hU, hW]
      simp [hU, hW, hnot]
    · have hmem : q ∈ U \ W ∪ W \ U := by simp [hU, hW]
      simp only [restrictError_apply_of_mem hU, restrictError_apply_of_mem hmem,
        restrictError_apply_of_notMem hW]
      ext <;> exact CharTwo.add_self_eq_zero _
    · have hmem : q ∈ U \ W ∪ W \ U := by simp [hU, hW]
      simp [hU, hW, hmem]
    · have hnot : q ∉ U \ W ∪ W \ U := by simp [hU, hW]
      simp [hU, hW, hnot]
  refine ⟨e', he'_buf, ?_, ?_, ?_, patching_disjoint_lowerLevel sh hi2 T he'_buf⟩
  · rw [C.syndrome_add, heJ_syn, ← C.syndrome_add, he_eq]
  · calc errorWeight e'
        = (errorSupport e').card := (card_errorSupport e').symm
      _ ≤ (siteQubits P.q (regionVertices (ringPlaquettes sh T a b))).card :=
          Finset.card_le_card he'_suppJ
      _ = (regionVertices (ringPlaquettes sh T a b)).card * P.q := card_siteQubits _
      _ ≤ (4 * (b - a + 3) + 4) * P.q := Nat.mul_le_mul_right P.q hcardJ
      _ = 4 * P.q * P.sideLen i := by
          have : 4 * (b - a + 3) + 4 = 4 * P.sideLen i := by omega
          rw [this]; ring
  · have hsubT : errorSupport e' ∩ siteQubits P.q (segSites sh T) ⊆
        siteQubits P.q
          ({segPoint sh T (a - 1), segPoint sh T a, segPoint sh T b, segPoint sh T (b + 1)}) := by
      intro ⟨v, j⟩ hv
      rw [Finset.mem_inter] at hv
      rw [mem_siteQubits]
      exact honT (Finset.mem_inter.mpr
        ⟨(mem_siteQubits (q := P.q)).mp (he'_suppJ hv.1),
         (mem_siteQubits (q := P.q)).mp hv.2⟩)
    calc (errorSupport e' ∩ siteQubits P.q (segSites sh T)).card
        ≤ (siteQubits P.q ({segPoint sh T (a - 1), segPoint sh T a, segPoint sh T b,
            segPoint sh T (b + 1)})).card := Finset.card_le_card hsubT
      _ = ({segPoint sh T (a - 1), segPoint sh T a, segPoint sh T b,
            segPoint sh T (b + 1)} : Finset (Site P.L)).card * P.q := card_siteQubits _
      _ ≤ 4 * P.q := by
          refine Nat.mul_le_mul_right P.q ?_
          calc ({_, _, _, _} : Finset (Site P.L)).card
              ≤ ({_, _, _} : Finset (Site P.L)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({_, _} : Finset (Site P.L)).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ ≤ ({_} : Finset (Site P.L)).card + 1 + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ = 4 := by simp

theorem portalStep_mul_bound (P : PortalSpec) {i : ℕ} (hi : i ≤ P.i₀)
    (hge : 2 * P.mPrime ≤ P.sideLen i) (c : ℕ) :
    ((c * P.portalStep i * P.q : ℕ) : ℝ) ≤
      (((4 * c * P.q ^ 2 : ℕ) * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ))) := by
  obtain ⟨_, hmul⟩ := P.four_le_portalStep hi hge
  have hm_le := P.portalBound_le_four_mul
  have hm_pos : (0 : ℝ) < (P.portalBound : ℝ) := by
    have := P.four_le_portalBound; positivity
  have h2i_pos : (0 : ℝ) < (2 ^ i : ℝ) := by positivity
  have hL : (2 ^ i : ℕ) * P.sideLen i = P.L := P.two_pow_mul_sideLen hi
  have hm_sub : P.mPrime - 1 = 2 ^ P.portalExp := by
    rw [PortalSpec.mPrime_eq]; exact Nat.add_sub_cancel _ 1
  rw [hm_sub] at hm_le
  rw [le_div_iff₀ (mul_pos h2i_pos hm_pos)]
  have hnat : c * P.portalStep i * P.q * (2 ^ i * P.portalBound) ≤
      (4 * c * P.q ^ 2) * P.L := by
    calc c * P.portalStep i * P.q * (2 ^ i * P.portalBound)
        ≤ c * P.portalStep i * P.q * (2 ^ i * (4 * 2 ^ P.portalExp * P.q)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm_le)
      _ = (4 * c * P.q ^ 2) * (2 ^ i * (P.portalStep i * 2 ^ P.portalExp)) := by ring
      _ = (4 * c * P.q ^ 2) * (2 ^ i * P.sideLen i) := by rw [hmul]
      _ = (4 * c * P.q ^ 2) * P.L := by rw [hL]
  exact_mod_cast hnat

/-- **Lemma `lem:rerouting_TTI` (`main.tex:542-554`)**: for any 2D TTI code and any syndrome `σ`
with `NoBoundaryExcitations sh.c sh.d σ`, Property `lem:rerouting` holds with `g' = 24 * q²` and
`β' = 4 * q`. -/
theorem tti_rerouting_property (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) {σ : Syndrome P.L p₀} (hno : NoBoundaryExcitations sh.c sh.d σ) :
    HasReroutingProperty P C sh σ (24 * P.q ^ 2) (4 * P.q) := by
  intro i hi1 hi2 T e₀ he₀
  dsimp only
  let e := restrictError (siteQubits P.q (segInterior sh T)) e₀
  by_cases hsmall : P.sideLen i < 2 * P.mPrime
  · have hsubP : siteQubits P.q (segInterior sh T) ⊆ P.segPortals sh T := by
      intro ⟨v, b⟩ hv
      rw [mem_siteQubits] at hv
      rw [PortalSpec.mem_segPortals, PortalSpec.mem_segPortalSites]
      obtain ⟨t, ht1, ht2, rfl⟩ := (mem_segInterior sh T).mp hv
      exact ⟨t, by omega, ⟨by omega, Or.inl hsmall⟩, rfl⟩
    have he_subP : errorSupport e ⊆ P.segPortals sh T := by
      rw [errorSupport_restrictError]
      exact Finset.inter_subset_right.trans hsubP
    have hnonP : (errorSupport e \ P.segPortals sh T).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      exact he_subP
    refine ⟨e, ?_, rfl, ?_, ?_, ?_⟩
    · rw [errorSupport_restrictError]
      exact Finset.inter_subset_right.trans fun ⟨v, b⟩ hv ↦
        (mem_siteQubits (q := P.q)).mpr (segInterior_subset_segBuffer sh T
          ((mem_siteQubits (q := P.q)).mp hv))
    · exact Finset.inter_subset_left.trans he_subP
    · rw [hnonP, mul_zero, zero_add]
      exact Finset.card_le_card fun x hx ↦
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, he_subP (Finset.mem_inter.mp hx).1⟩
    · rw [hnonP]; simp only [Nat.cast_zero, mul_zero, add_zero]; exact le_rfl
  · push Not at hsmall
    obtain ⟨hstep4, hmul⟩ := P.four_le_portalStep hi2 hsmall
    obtain ⟨hgap_rng, hgap_sep, hgap_cov, hgap_caps⟩ := P.portalGap_spec hi2 hsmall
    have hs_lt : P.sideLen i < P.L := P.sideLen_lt_L hi1 hi2
    let Wk : ℕ → Finset (Qubit P.L P.q) := fun k ↦
      siteQubits P.q ((Finset.Ioo (P.gapLeft i k) (P.gapRight i k)).image (segPoint sh T))
    let K : Finset ℕ :=
      (Finset.range (2 ^ P.portalExp)).filter fun k ↦ (errorSupport e ∩ Wk k).Nonempty
    have hWk_disj_P : ∀ k < 2 ^ P.portalExp, Disjoint (Wk k) (P.segPortals sh T) := by
      intro k hk
      rw [Finset.disjoint_left]
      intro ⟨v, b⟩ hvW hvP
      simp only [Wk, mem_siteQubits, Finset.mem_image, Finset.mem_Ioo] at hvW
      obtain ⟨t, ⟨htl, htr⟩, rfl⟩ := hvW
      rw [PortalSpec.mem_segPortals, PortalSpec.mem_segPortalSites] at hvP
      obtain ⟨t', ht'le, ht'port, heq⟩ := hvP
      have hkr := hgap_rng k hk
      have htt' : t' = t := (segOffsetPoint_inj sh T (d₁ := 0) (d₂ := 0)
        (by omega) (by omega) (by omega) (by omega) heq).1
      subst htt'
      rcases ht'port.2 with hlt' | ht2 | hts2 | ⟨m, hm, htm⟩
      · omega
      · omega
      · omega
      · have hleft_ge : k * P.portalStep i + 1 ≤ P.gapLeft i k := by
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [P.gapLeft_of_ne_zero i hk0]
        have hright_le : P.gapRight i k ≤ (k + 1) * P.portalStep i - 1 := by
          by_cases hkl : k + 1 = 2 ^ P.portalExp
          · rw [P.gapRight_of_last i hkl]
            have : (k + 1) * P.portalStep i = P.sideLen i := by rw [hkl, mul_comm, hmul]
            omega
          · rw [P.gapRight_of_ne_last i hkl]
        by_cases hmk : m ≤ k
        · have : m * P.portalStep i ≤ k * P.portalStep i := Nat.mul_le_mul_right _ hmk
          rcases htm with h | h | h <;> omega
        · have : (k + 1) * P.portalStep i ≤ m * P.portalStep i :=
            Nat.mul_le_mul_right _ (by omega)
          rcases htm with h | h | h <;> omega
    have hWk_pw : ∀ k₁ ∈ Finset.range (2 ^ P.portalExp), ∀ k₂ ∈ Finset.range (2 ^ P.portalExp),
        k₁ ≠ k₂ → Disjoint (Wk k₁) (Wk k₂) := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Finset.mem_range] at hk₁ hk₂
      rw [Finset.disjoint_left]
      intro ⟨v, b⟩ hv1 hv2
      simp only [Wk, mem_siteQubits, Finset.mem_image, Finset.mem_Ioo] at hv1 hv2
      obtain ⟨t₁, ⟨h1l, h1r⟩, rfl⟩ := hv1
      obtain ⟨t₂, ⟨h2l, h2r⟩, heq⟩ := hv2
      have hr1 := hgap_rng k₁ hk₁
      have hr2 := hgap_rng k₂ hk₂
      have htt : t₂ = t₁ := (segOffsetPoint_inj sh T (d₁ := 0) (d₂ := 0)
        (by omega) (by omega) (by omega) (by omega) heq).1
      subst htt
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hgap_sep k₁ k₂ hlt hk₂; omega
      · have := hgap_sep k₂ k₁ hgt hk₁; omega
    have hK_card : K.card ≤ (errorSupport e \ P.segPortals sh T).card := by
      have hbi_sub : K.biUnion (fun k ↦ errorSupport e ∩ Wk k) ⊆
          errorSupport e \ P.segPortals sh T := by
        refine Finset.biUnion_subset.mpr fun k hk ↦ ?_
        have hklt : k < 2 ^ P.portalExp := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        intro q hq
        rw [Finset.mem_inter] at hq
        exact Finset.mem_sdiff.mpr ⟨hq.1, Finset.disjoint_left.mp (hWk_disj_P k hklt) hq.2⟩
      have hdisj : (K : Set ℕ).PairwiseDisjoint (fun k ↦ errorSupport e ∩ Wk k) := by
        intro k₁ hk₁ k₂ hk₂ hne
        exact (hWk_pw k₁ (Finset.mem_filter.mp hk₁).1 k₂ (Finset.mem_filter.mp hk₂).1 hne).mono
          Finset.inter_subset_right Finset.inter_subset_right
      calc K.card
          = ∑ _k ∈ K, 1 := by simp
        _ ≤ ∑ k ∈ K, (errorSupport e ∩ Wk k).card :=
            Finset.sum_le_sum fun k hk ↦ Finset.card_pos.mpr (Finset.mem_filter.mp hk).2
        _ = (K.biUnion fun k ↦ errorSupport e ∩ Wk k).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (errorSupport e \ P.segPortals sh T).card := Finset.card_le_card hbi_sub
    have hgap_valid : ∀ k ∈ K,
        2 ≤ P.gapLeft i k ∧ P.gapLeft i k ≤ P.gapRight i k ∧
        P.gapRight i k ≤ P.sideLen i - 2 := by
      intro k hk
      have hklt : k < 2 ^ P.portalExp := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      obtain ⟨h2, hle, _⟩ := hgap_rng k hklt
      obtain ⟨⟨v, b⟩, hq⟩ := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_inter] at hq
      simp only [Wk, mem_siteQubits, Finset.mem_image, Finset.mem_Ioo] at hq
      obtain ⟨t, ⟨htl, htr⟩, _⟩ := hq.2
      exact ⟨h2, by omega, hle⟩
    have hrk_exists : ∀ k ∈ K,
        ∃ r : PauliError P.L P.q,
          errorSupport r ⊆ siteQubits P.q (segBuffer sh T) ∧
          C.syndrome r = C.syndrome (restrictError (Wk k) e) ∧
          errorSupport r ∩ siteQubits P.q (segSites sh T) ⊆ P.segPortals sh T ∧
          (errorSupport r ∩ siteQubits P.q (segSites sh T)).card ≤ 4 * P.q ∧
          errorWeight r ≤ 6 * P.portalStep i * P.q := by
      intro k hk
      have hklt : k < 2 ^ P.portalExp := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      obtain ⟨ha, hab, hb⟩ := hgap_valid k hk
      have hdiff_le := (hgap_rng k hklt).2.2
      obtain ⟨hbuf, hcardJ, honT, hboxDiff⟩ :=
        regionVertices_ringPlaquettes_props sh hi1 hi2 T ha hab hb
      obtain ⟨eJ, heJ_supp, heJ_syn⟩ := tti_ring_annihilate C sh hi1 hi2 T hno he₀ ha hab hb
      let Uk := siteQubits P.q (boxSites sh T (P.gapLeft i k) (P.gapRight i k))
      let eDiff := restrictError (Uk \ Wk k) e₀
      let rk := eJ + eDiff
      have hWk_sub_Uk : Wk k ⊆ Uk := by
        intro ⟨v, b⟩ hv
        simp only [Wk, Uk, mem_siteQubits, boxSites, Finset.mem_image, Finset.mem_Ioo,
          Finset.mem_product, Finset.mem_Icc] at hv ⊢
        obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hv
        exact ⟨(t, 0), ⟨⟨by omega, by omega⟩, by omega⟩, rfl⟩
      have hWk_sub_int : Wk k ⊆ siteQubits P.q (segInterior sh T) := by
        intro ⟨v, b⟩ hv
        simp only [Wk, mem_siteQubits, Finset.mem_image, Finset.mem_Ioo] at hv
        obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hv
        exact (mem_siteQubits (q := P.q)).mpr
          ((mem_segInterior sh T).mpr ⟨t, by omega, by omega, rfl⟩)
      have heDiff_subJ : Uk \ Wk k ⊆
          siteQubits P.q
            (regionVertices (ringPlaquettes sh T (P.gapLeft i k) (P.gapRight i k))) := by
        intro ⟨v, b⟩ hv
        rw [Finset.mem_sdiff, mem_siteQubits, mem_siteQubits] at hv
        rw [mem_siteQubits]
        exact hboxDiff (Finset.mem_sdiff.mpr hv)
      have hrk_suppJ : errorSupport rk ⊆
          siteQubits P.q
            (regionVertices (ringPlaquettes sh T (P.gapLeft i k) (P.gapRight i k))) := by
        refine (errorSupport_add_subset eJ eDiff).trans (Finset.union_subset heJ_supp ?_)
        rw [errorSupport_restrictError]
        exact Finset.inter_subset_right.trans heDiff_subJ
      have hrk_buf : errorSupport rk ⊆ siteQubits P.q (segBuffer sh T) :=
        hrk_suppJ.trans fun ⟨v, b⟩ hv ↦
          (mem_siteQubits (q := P.q)).mpr (hbuf ((mem_siteQubits (q := P.q)).mp hv))
      have he_eq : restrictError Uk e₀ + eDiff = restrictError (Wk k) e := by
        funext q
        simp only [Pi.add_apply, eDiff, e]
        by_cases hW : q ∈ Wk k
        · have hU := hWk_sub_Uk hW
          have hI := hWk_sub_int hW
          have hnot : q ∉ Uk \ Wk k := by simp [hW]
          simp [hW, hU, hI, hnot]
        · by_cases hU : q ∈ Uk
          · have hmem : q ∈ Uk \ Wk k := Finset.mem_sdiff.mpr ⟨hU, hW⟩
            simp only [restrictError_apply_of_mem hU, restrictError_apply_of_mem hmem,
              restrictError_apply_of_notMem hW]
            ext <;> exact CharTwo.add_self_eq_zero _
          · have hnot : q ∉ Uk \ Wk k := by simp [hU]
            simp [hW, hU, hnot]
      have hcaps := hgap_caps k hklt
      have honT_subP :
          {segPoint sh T (P.gapLeft i k - 1), segPoint sh T (P.gapLeft i k),
           segPoint sh T (P.gapRight i k), segPoint sh T (P.gapRight i k + 1)} ⊆
          P.segPortalSites sh T := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        have hmem_int : ∀ t ∈ P.segInteriorPortalOffsets i,
            segPoint sh T t ∈ P.segPortalSites sh T := fun t ht ↦
          P.segInteriorPortalSites_subset_segPortalSites sh T
            ((P.mem_segInteriorPortalSites sh T).mpr ⟨t, ht, rfl⟩)
        rcases hv with rfl | rfl | rfl | rfl
        · exact hmem_int _ hcaps.1
        · exact hmem_int _ hcaps.2.1
        · exact hmem_int _ hcaps.2.2.1
        · exact hmem_int _ hcaps.2.2.2
      have hrk_onT : errorSupport rk ∩ siteQubits P.q (segSites sh T) ⊆
          siteQubits P.q
            {segPoint sh T (P.gapLeft i k - 1), segPoint sh T (P.gapLeft i k),
             segPoint sh T (P.gapRight i k), segPoint sh T (P.gapRight i k + 1)} := by
        intro ⟨v, b⟩ hv
        rw [Finset.mem_inter] at hv
        rw [mem_siteQubits]
        exact honT (Finset.mem_inter.mpr
          ⟨(mem_siteQubits (q := P.q)).mp (hrk_suppJ hv.1),
           (mem_siteQubits (q := P.q)).mp hv.2⟩)
      refine ⟨rk, hrk_buf, ?_, ?_, ?_, ?_⟩
      · rw [C.syndrome_add, heJ_syn, ← C.syndrome_add, he_eq]
      · exact hrk_onT.trans fun ⟨v, b⟩ hv ↦
          (PortalSpec.mem_segPortals P sh T).mpr (honT_subP ((mem_siteQubits (q := P.q)).mp hv))
      · calc (errorSupport rk ∩ siteQubits P.q (segSites sh T)).card
            ≤ (siteQubits P.q {segPoint sh T (P.gapLeft i k - 1), segPoint sh T (P.gapLeft i k),
                segPoint sh T (P.gapRight i k), segPoint sh T (P.gapRight i k + 1)}).card :=
              Finset.card_le_card hrk_onT
          _ = ({segPoint sh T (P.gapLeft i k - 1), segPoint sh T (P.gapLeft i k),
                segPoint sh T (P.gapRight i k), segPoint sh T (P.gapRight i k + 1)} :
                Finset (Site P.L)).card * P.q := card_siteQubits _
          _ ≤ 4 * P.q := by
              refine Nat.mul_le_mul_right P.q ?_
              calc ({_, _, _, _} : Finset (Site P.L)).card
                  ≤ ({_, _, _} : Finset (Site P.L)).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({_, _} : Finset (Site P.L)).card + 1 + 1 := by
                    gcongr; exact Finset.card_insert_le _ _
                _ ≤ ({_} : Finset (Site P.L)).card + 1 + 1 + 1 := by
                    gcongr; exact Finset.card_insert_le _ _
                _ = 4 := by simp
      · calc errorWeight rk
            = (errorSupport rk).card := (card_errorSupport rk).symm
          _ ≤ (siteQubits P.q
                (regionVertices (ringPlaquettes sh T (P.gapLeft i k) (P.gapRight i k)))).card :=
              Finset.card_le_card hrk_suppJ
          _ = (regionVertices (ringPlaquettes sh T (P.gapLeft i k) (P.gapRight i k))).card * P.q :=
              card_siteQubits _
          _ ≤ (4 * (P.gapRight i k - P.gapLeft i k + 3) + 4) * P.q :=
              Nat.mul_le_mul_right P.q hcardJ
          _ ≤ (6 * P.portalStep i) * P.q :=
              Nat.mul_le_mul_right P.q (by omega)
    classical
    let rkFn : ℕ → PauliError P.L P.q := fun k ↦
      if hk : k ∈ K then (hrk_exists k hk).choose else 0
    let ePort := restrictError (P.segPortals sh T) e
    let e' := ePort + ∑ k ∈ K, rkFn k
    have hePort_supp : errorSupport ePort ⊆ P.segPortals sh T := by
      rw [errorSupport_restrictError]; exact Finset.inter_subset_right
    have hePort_buf : errorSupport ePort ⊆ siteQubits P.q (segBuffer sh T) := by
      refine (errorSupport_restrictError (P.segPortals sh T) e).symm ▸
        (Finset.inter_subset_left.trans ?_)
      rw [errorSupport_restrictError]
      exact Finset.inter_subset_right.trans fun ⟨v, b⟩ hv ↦
        (mem_siteQubits (q := P.q)).mpr (segInterior_subset_segBuffer sh T
          ((mem_siteQubits (q := P.q)).mp hv))
    have he'_decomp : ePort + ∑ k ∈ K, restrictError (Wk k) e = e := by
      funext ⟨v, b⟩
      simp only [Pi.add_apply, Finset.sum_apply, ePort]
      by_cases hP : (v, b) ∈ P.segPortals sh T
      · have hzero : ∀ k ∈ K, (v, b) ∉ Wk k := fun k hk hW ↦
          Finset.disjoint_left.mp (hWk_disj_P k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
            hW hP
        have hsum0 : (∑ k ∈ K, restrictError (Wk k) e (v, b)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [hzero k hk]
        simp [hP, hsum0]
      · simp only [restrictError_apply_of_notMem hP, zero_add]
        by_cases hev : e (v, b) = 0
        · rw [hev]
          exact Finset.sum_eq_zero fun k _ ↦ by
            by_cases hW : (v, b) ∈ Wk k <;> simp [hW, hev]
        · have hvInt : v ∈ segInterior sh T := by
            have hmem : (v, b) ∈ errorSupport e := (mem_errorSupport).mpr hev
            rw [errorSupport_restrictError] at hmem
            exact (mem_siteQubits (q := P.q)).mp (Finset.mem_inter.mp hmem).2
          obtain ⟨t, ht1, ht2, rfl⟩ := (mem_segInterior sh T).mp hvInt
          have hnotP : ¬ P.IsPortalOffset i t := fun hpo ↦
            hP ((PortalSpec.mem_segPortals P sh T).mpr
              ((PortalSpec.mem_segPortalSites P sh T).mpr ⟨t, by omega, hpo, rfl⟩))
          obtain ⟨hklt, hkl, hkr⟩ := hgap_cov t ht1 ht2 hnotP
          let k₀ := t / P.portalStep i
          have hWk0 : (segPoint sh T t, b) ∈ Wk k₀ := by
            simp only [Wk, mem_siteQubits, Finset.mem_image, Finset.mem_Ioo]
            exact ⟨t, ⟨hkl, hkr⟩, rfl⟩
          have hk0K : k₀ ∈ K := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, ?_⟩
            exact ⟨(segPoint sh T t, b), Finset.mem_inter.mpr ⟨(mem_errorSupport).mpr hev, hWk0⟩⟩
          rw [Finset.sum_eq_single k₀]
          · simp [hWk0]
          · intro k hk hne
            have hnotW : (segPoint sh T t, b) ∉ Wk k :=
              Finset.disjoint_left.mp
                (hWk_pw k₀ (Finset.mem_range.mpr hklt) k (Finset.mem_filter.mp hk).1 hne.symm) hWk0
            simp [hnotW]
          · intro hnot; exact (hnot hk0K).elim
    refine ⟨e', ?_, ?_, ?_, ?_, ?_⟩
    · refine (errorSupport_add_subset ePort _).trans
        (Finset.union_subset hePort_buf ((errorSupport_sum_subset K rkFn).trans ?_))
      refine Finset.biUnion_subset.mpr fun k hk ↦ ?_
      simp only [rkFn, hk, ↓reduceDIte]
      exact (hrk_exists k hk).choose_spec.1
    · rw [C.syndrome_add, C.syndrome_sum]
      have hcongr : (∑ k ∈ K, C.syndrome (rkFn k)) = ∑ k ∈ K, C.syndrome (restrictError (Wk k) e) :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp only [rkFn, hk, ↓reduceDIte]
          exact (hrk_exists k hk).choose_spec.2.1
      rw [hcongr, ← C.syndrome_sum, ← C.syndrome_add, he'_decomp]
    · intro q hq
      rw [Finset.mem_inter] at hq
      have hq' := errorSupport_add_subset ePort _ hq.1
      rw [Finset.mem_union] at hq'
      rcases hq' with hqP | hqSum
      · exact hePort_supp hqP
      · have hqBi := errorSupport_sum_subset K rkFn hqSum
        rw [Finset.mem_biUnion] at hqBi
        obtain ⟨k, hk, hqk⟩ := hqBi
        simp only [rkFn, hk, ↓reduceDIte] at hqk
        exact (hrk_exists k hk).choose_spec.2.2.1 (Finset.mem_inter.mpr ⟨hqk, hq.2⟩)
    · have hsub : errorSupport e' ∩ siteQubits P.q (segSites sh T) ⊆
          errorSupport ePort ∪
            K.biUnion (fun k ↦ errorSupport (rkFn k) ∩ siteQubits P.q (segSites sh T)) := by
        intro q hq
        rw [Finset.mem_inter] at hq
        have hq' := errorSupport_add_subset ePort _ hq.1
        rw [Finset.mem_union] at hq' ⊢
        rcases hq' with h1 | h2
        · exact Or.inl h1
        · right
          obtain ⟨k, hk, hqk⟩ := Finset.mem_biUnion.mp (errorSupport_sum_subset K rkFn h2)
          exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_inter.mpr ⟨hqk, hq.2⟩⟩
      have hcard_ePort : (errorSupport ePort).card = (errorSupport e ∩ P.segPortals sh T).card := by
        rw [errorSupport_restrictError]
      calc (errorSupport e' ∩ siteQubits P.q (segSites sh T)).card
          ≤ (errorSupport ePort ∪
              K.biUnion (fun k ↦ errorSupport (rkFn k) ∩ siteQubits P.q (segSites sh T))).card :=
            Finset.card_le_card hsub
        _ ≤ (errorSupport ePort).card +
              (K.biUnion (fun k ↦ errorSupport (rkFn k) ∩ siteQubits P.q (segSites sh T))).card :=
            Finset.card_union_le _ _
        _ ≤ (errorSupport e ∩ P.segPortals sh T).card +
              ∑ k ∈ K, (errorSupport (rkFn k) ∩ siteQubits P.q (segSites sh T)).card := by
            rw [hcard_ePort]; exact Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ (errorSupport e ∩ P.segPortals sh T).card + ∑ _k ∈ K, 4 * P.q := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun k hk ↦ ?_) _
            simp only [rkFn, hk, ↓reduceDIte]
            exact (hrk_exists k hk).choose_spec.2.2.2.1
        _ = (errorSupport e ∩ P.segPortals sh T).card + K.card * (4 * P.q) := by simp
        _ ≤ (errorSupport e ∩ P.segPortals sh T).card +
              (errorSupport e \ P.segPortals sh T).card * (4 * P.q) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hK_card) _
        _ = 4 * P.q * (errorSupport e \ P.segPortals sh T).card +
              (errorSupport e ∩ P.segPortals sh T).card := by ring
    · have hwt_nat : errorWeight e' ≤
          errorWeight e + K.card * (6 * P.portalStep i * P.q) := by
        have h1 : errorWeight ePort ≤ errorWeight e := by
          rw [← card_errorSupport, ← card_errorSupport, errorSupport_restrictError]
          exact Finset.card_le_card Finset.inter_subset_left
        have h2 : errorWeight (∑ k ∈ K, rkFn k) ≤ K.card * (6 * P.portalStep i * P.q) := by
          calc errorWeight (∑ k ∈ K, rkFn k)
              = (errorSupport (∑ k ∈ K, rkFn k)).card := (card_errorSupport _).symm
            _ ≤ (K.biUnion fun k ↦ errorSupport (rkFn k)).card :=
                Finset.card_le_card (errorSupport_sum_subset K rkFn)
            _ ≤ ∑ k ∈ K, (errorSupport (rkFn k)).card := Finset.card_biUnion_le
            _ = ∑ k ∈ K, errorWeight (rkFn k) := by
                refine Finset.sum_congr rfl fun k _ ↦ card_errorSupport _
            _ ≤ ∑ _k ∈ K, (6 * P.portalStep i * P.q) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                simp only [rkFn, hk, ↓reduceDIte]
                exact (hrk_exists k hk).choose_spec.2.2.2.2
            _ = K.card * (6 * P.portalStep i * P.q) := by simp
        exact (errorWeight_add_le ePort _).trans (Nat.add_le_add h1 h2)
      have hstep_le : ((6 * P.portalStep i * P.q : ℕ) : ℝ) ≤
          ((24 * P.q ^ 2 : ℕ) * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ)) := by
        simpa [show 4 * 6 = 24 by norm_num] using portalStep_mul_bound P hi2 hsmall 6
      have hK_real : (K.card : ℝ) ≤ ((errorSupport e \ P.segPortals sh T).card : ℝ) := by
        exact_mod_cast hK_card
      have hfrac_nonneg : (0 : ℝ) ≤
          ((24 * P.q ^ 2 : ℕ) * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ)) := by positivity
      calc (errorWeight e' : ℝ)
          ≤ (errorWeight e : ℝ) + (K.card : ℝ) * ((6 * P.portalStep i * P.q : ℕ) : ℝ) := by
            exact_mod_cast hwt_nat
        _ ≤ (errorWeight e : ℝ) + (K.card : ℝ) *
              (((24 * P.q ^ 2 : ℕ) * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ))) := by
            gcongr
        _ ≤ (errorWeight e : ℝ) + ((errorSupport e \ P.segPortals sh T).card : ℝ) *
              (((24 * P.q ^ 2 : ℕ) * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ))) := by
            gcongr
        _ = (errorWeight e : ℝ) +
              (((24 * P.q ^ 2 : ℕ) * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ))) *
              ((errorSupport e \ P.segPortals sh T).card : ℝ) := by ring


end Papers.arxiv_2606_18145
