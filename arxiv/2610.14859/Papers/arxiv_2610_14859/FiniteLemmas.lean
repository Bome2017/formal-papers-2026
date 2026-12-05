module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
   "A Countable Three-Generated Orthomodular Lattice with No $\sigma$-Complete
   Embedding", arXiv:2610.14859, https://arxiv.org/abs/2610.14859. Original paper
   copyright (c) 2026 Joaquim Reizi Higuchi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2610_14859/README.md. -/

public import PaperLib.Order.Ortholattice.Subalgebra

/-!
# Finite Lemmas in an Arbitrary Orthomodular Lattice

This module formalizes Section 3 of Joaquim Reizi Higuchi,
*A Countable Three-Generated Orthomodular Lattice with No $\sigma$-Complete Embedding*
(`arXiv:2610.14859`, `oml_negative_preprint.tex`),
deriving all target orthomodular-lattice lemmas under standard Lean axioms.

Every result is stated universe-polymorphically over an arbitrary complementation-based
orthomodular lattice `{L : Type*} [ComplOrthomodularLattice L]` using the canonical
carriers `Ortholattice.sasakiProj`, `Ortholattice.sasakiHook`, `Ortholattice.sasakiWord`,
`Ortholattice.Commutes`, `Ortholattice.Subalgebra`, and `Ortholattice.commutant` from
`PaperLib.Order.Ortholattice.{Hom,Subalgebra}`.

## Main declarations

- `dual_sasakiProj_eq_self`, `sasakiProj_of_le`, `compl_sup_eq_compl_sup_sasakiProj`:
  dual orthomodular projection identity below `b` and the complement-join identity.
- `sasakiProj_le_iff_le_sasakiHook`, `isLUB_sasakiProj_image_of_isLUB`,
  `isLUB_sasakiWord_image_of_isLUB`: Sasaki residuation adjunction and preservation of
  arbitrary existing suprema by Sasaki projections and iterated Sasaki words.
- `commutes_decomp_of_sasakiProj_le`, `sasakiProj_eq_inf_of_decomp`,
  `commutes_pair_of_sasakiProj_le`: projection stability, symmetric compatibility
  decompositions, and the converse projection-meet reduction.
- `eq_inf_corners_of_le`, `commutant_corner_iff`, `commutant_sup_closed`,
  `commutant_compl_closed`, `commutant_inf_closed`, `commutant_bot_mem`,
  `commutant_top_mem`, `isSubalgebra_commutant`, `commutant_orthomodular`,
  `sasakiProj_eq_inf_of_commutes`, `closure_le_commutant_of_sasakiProj_le`:
  corner characterization, bounded sub-OML closure of `Ortholattice.commutant`, and
  reduction of Sasaki projections on commuting pairs.
- `finiteLemmas_witness_closedSubmodule_euclideanFin2`: non-degenerate witness on the
  non-distributive orthomodular lattice `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`.

## Source correspondence

Corresponds to Section 3 of `oml_negative_preprint.tex`:

- , , :
  `dual_sasakiProj_eq_self`, `sasakiProj_of_le`, `compl_sup_eq_compl_sup_sasakiProj`.
- , , :
  `sasakiProj_le_iff_le_sasakiHook`, `sasakiProj_le_iff_sasakiHook`,
  `isLUB_sasakiProj_image_of_isLUB`, `isLUB_sasakiWord_image_of_isLUB`.
- , :
  `commutes_decomp_of_sasakiProj_le`, `sasakiProj_eq_inf_of_decomp`,
  `commutes_pair_of_sasakiProj_le`.
- :
  `eq_inf_corners_of_le`, `commutant_corner_iff`, `commutant_sup_closed`,
  `commutant_compl_closed`, `commutant_inf_closed`, `commutant_bot_mem`,
  `commutant_top_mem`, `isSubalgebra_commutant`, `commutant_orthomodular`,
  `sasakiProj_eq_inf_of_commutes`, `closure_le_commutant_of_sasakiProj_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14859

open Ortholattice

section FiniteLemmas

variable {L : Type*} [ComplOrthomodularLattice L]

/-! ### Dual orthomodular identity and complement-join law -/

/-- Dual orthomodular projection law: if `z ≤ b`, then `b ⊓ (bᶜ ⊔ z) = z`. -/
theorem dual_sasakiProj_eq_self {z b : L} (h : z ≤ b) : b ⊓ (bᶜ ⊔ z) = z := by
  have h1 : zᶜ = bᶜ ⊔ (zᶜ ⊓ bᶜᶜ) :=
    ComplOrthomodularLattice.orthomodular (compl_anti h)
  have h2 : zᶜᶜ = (bᶜ ⊔ (zᶜ ⊓ bᶜᶜ))ᶜ := congrArg Compl.compl h1
  simp only [Ortholattice.compl_compl, Ortholattice.compl_sup,
    Ortholattice.compl_inf] at h2
  rw [sup_comm] at h2
  exact h2.symm

/-- Bridge from `dual_sasakiProj_eq_self` to `Ortholattice.sasakiProj_eq_self_of_le`. -/
theorem sasakiProj_of_le {z b : L} (h : z ≤ b) : sasakiProj b z = z :=
  Ortholattice.sasakiProj_eq_self_of_le h

/-- Complement-join law in an orthomodular lattice: `bᶜ ⊔ x = bᶜ ⊔ sasakiProj b x`. -/
theorem compl_sup_eq_compl_sup_sasakiProj (b x : L) :
    bᶜ ⊔ x = bᶜ ⊔ sasakiProj b x := by
  have h := ComplOrthomodularLattice.orthomodular (le_sup_left : bᶜ ≤ bᶜ ⊔ x)
  rwa [Ortholattice.compl_compl, inf_comm, ← sasakiProj_def] at h

/-! ### Sasaki adjunction and preservation of existing suprema -/

/-- Sasaki residuation adjunction in explicit hook form:
`sasakiProj b x ≤ y ↔ x ≤ bᶜ ⊔ (b ⊓ y)`. -/
theorem sasakiProj_le_iff_le_sasakiHook (b x y : L) :
    sasakiProj b x ≤ y ↔ x ≤ bᶜ ⊔ (b ⊓ y) := by
  constructor
  · intro h
    have hby : sasakiProj b x ≤ b ⊓ y := le_inf (sasakiProj_le b x) h
    calc
      x ≤ bᶜ ⊔ x := le_sup_right
      _ = bᶜ ⊔ sasakiProj b x := compl_sup_eq_compl_sup_sasakiProj b x
      _ ≤ bᶜ ⊔ (b ⊓ y) := sup_le_sup_left hby bᶜ
  · intro h
    calc
      sasakiProj b x ≤ sasakiProj b (bᶜ ⊔ (b ⊓ y)) := sasakiProj_mono b h
      _ = b ⊓ (bᶜ ⊔ (bᶜ ⊔ (b ⊓ y))) := sasakiProj_def b (bᶜ ⊔ (b ⊓ y))
      _ = b ⊓ (bᶜ ⊔ (b ⊓ y)) := by rw [← sup_assoc, sup_idem]
      _ = b ⊓ y := dual_sasakiProj_eq_self inf_le_left
      _ ≤ y := inf_le_right

/-- Bridge from `sasakiProj_le_iff_le_sasakiHook` to `Ortholattice.sasakiHook`. -/
theorem sasakiProj_le_iff_sasakiHook (b x y : L) :
    sasakiProj b x ≤ y ↔ x ≤ sasakiHook b y := by
  rw [sasakiHook_def]
  exact sasakiProj_le_iff_le_sasakiHook b x y

/-- If `Y` has an existing supremum `j`, then `sasakiProj b '' Y` has supremum
`sasakiProj b j`. -/
theorem isLUB_sasakiProj_image_of_isLUB (b : L) {Y : Set L} {j : L} (hj : IsLUB Y j) :
    IsLUB (sasakiProj b '' Y) (sasakiProj b j) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact sasakiProj_mono b (hj.1 hy)
  · intro v hv
    have hvY : bᶜ ⊔ (b ⊓ v) ∈ upperBounds Y := by
      intro y hy
      exact (sasakiProj_le_iff_le_sasakiHook b y v).mp (hv ⟨y, hy, rfl⟩)
    exact (sasakiProj_le_iff_le_sasakiHook b j v).mpr (hj.2 hvY)

/-- Every iterated Sasaki word `sasakiWord w` preserves arbitrary existing suprema. -/
theorem isLUB_sasakiWord_image_of_isLUB (w : List L) {Y : Set L} {j : L}
    (hj : IsLUB Y j) :
    IsLUB (sasakiWord w '' Y) (sasakiWord w j) := by
  induction w with
  | nil =>
    have himg : sasakiWord ([] : List L) '' Y = Y := by
      ext y
      simp [sasakiWord_nil]
    rw [himg, sasakiWord_nil]
    exact hj
  | cons s w ih =>
    have himg : sasakiWord (s :: w) '' Y = sasakiProj s '' (sasakiWord w '' Y) := by
      ext y
      simp [Set.mem_image, sasakiWord_cons]
    rw [himg, sasakiWord_cons]
    exact isLUB_sasakiProj_image_of_isLUB s ih

/-! ### Projection stability and symmetric compatibility -/

/-- Projection stability `sasakiProj s c ≤ c` yields both symmetric compatibility
decompositions `c = (c ⊓ s) ⊔ (c ⊓ sᶜ)` and `s = (s ⊓ c) ⊔ (s ⊓ cᶜ)`. -/
theorem commutes_decomp_of_sasakiProj_le {s c : L} (h : sasakiProj s c ≤ c) :
    (c = (c ⊓ s) ⊔ (c ⊓ sᶜ)) ∧ (s = (s ⊓ c) ⊔ (s ⊓ cᶜ)) := by
  let u : L := sasakiProj s c
  have hus : u ≤ s := sasakiProj_le s c
  have hu : u = s ⊓ c := le_antisymm (le_inf hus h) (inf_le_sasakiProj s c)
  have huc : u ≤ c := h
  have hc_om : c = u ⊔ (c ⊓ uᶜ) := ComplOrthomodularLattice.orthomodular huc
  let v : L := c ⊓ uᶜ
  have hsu : sᶜ ≤ uᶜ := compl_anti hus
  have hcs_v : c ⊓ sᶜ ≤ v := inf_le_inf_left c hsu
  have hcv_le : v ≤ uᶜ ⊓ (u ⊔ sᶜ) := by
    refine le_inf inf_le_right (inf_le_left.trans ?_)
    rw [sup_comm u sᶜ, ← compl_sup_eq_compl_sup_sasakiProj s c]
    exact le_sup_right
  have hdual_v : uᶜ ⊓ (u ⊔ sᶜ) = sᶜ := by
    have hs' := dual_sasakiProj_eq_self hsu
    rwa [Ortholattice.compl_compl] at hs'
  have hv_le_s : v ≤ sᶜ := hcv_le.trans_eq hdual_v
  have hv : v = c ⊓ sᶜ := le_antisymm (le_inf inf_le_left hv_le_s) hcs_v
  have hc_decomp : c = (c ⊓ s) ⊔ (c ⊓ sᶜ) :=
    hc_om.trans (congrArg₂ (· ⊔ ·) (hu.trans (inf_comm s c)) hv)
  have hs_om : s = u ⊔ (s ⊓ uᶜ) := ComplOrthomodularLattice.orthomodular hus
  let w : L := s ⊓ uᶜ
  have hsv : s ≤ vᶜ := le_compl_iff_le_compl.mp hv_le_s
  have hw_le_c : w ≤ cᶜ := by
    have hw_le_uv : w ≤ uᶜ ⊓ vᶜ := le_inf inf_le_right (inf_le_left.trans hsv)
    have huv_c : uᶜ ⊓ vᶜ = cᶜ := by rw [← Ortholattice.compl_sup, ← hc_om]
    exact hw_le_uv.trans_eq huv_c
  have hsc_w : s ⊓ cᶜ ≤ w := inf_le_inf_left s (compl_anti huc)
  have hw : w = s ⊓ cᶜ := le_antisymm (le_inf inf_le_left hw_le_c) hsc_w
  have hs_decomp : s = (s ⊓ c) ⊔ (s ⊓ cᶜ) := hs_om.trans (congrArg₂ (· ⊔ ·) hu hw)
  exact ⟨hc_decomp, hs_decomp⟩

/-- Conversely, a compatibility decomposition `c = (c ⊓ s) ⊔ (c ⊓ sᶜ)` forces
`sasakiProj s c = s ⊓ c`. -/
theorem sasakiProj_eq_inf_of_decomp {s c : L} (h : c = (c ⊓ s) ⊔ (c ⊓ sᶜ)) :
    sasakiProj s c = s ⊓ c := by
  have hsup : sᶜ ⊔ c = sᶜ ⊔ (s ⊓ c) := by
    calc
      sᶜ ⊔ c = sᶜ ⊔ ((c ⊓ s) ⊔ (c ⊓ sᶜ)) := by rw [← h]
      _ = (c ⊓ s) ⊔ (sᶜ ⊔ (c ⊓ sᶜ)) := by ac_rfl
      _ = (c ⊓ s) ⊔ sᶜ := by rw [sup_eq_left.mpr (inf_le_right : c ⊓ sᶜ ≤ sᶜ)]
      _ = sᶜ ⊔ (s ⊓ c) := by rw [sup_comm, inf_comm]
  rw [sasakiProj_def, hsup]
  exact dual_sasakiProj_eq_self inf_le_left

/-- Bridge from `commutes_decomp_of_sasakiProj_le` to
`Ortholattice.commutes_of_sasakiProj_le`. -/
theorem commutes_pair_of_sasakiProj_le {s c : L} (h : sasakiProj s c ≤ c) :
    Commutes c s ∧ Commutes s c :=
  Ortholattice.commutes_of_sasakiProj_le h

/-! ### Corner decomposition and sub-OML closure of a commutant -/

/-- Corner uniqueness: if `x = u ⊔ v` with `u ≤ c` and `v ≤ cᶜ`, then `x ⊓ c = u` and
`x ⊓ cᶜ = v`. -/
theorem eq_inf_corners_of_le {c x u v : L} (hu : u ≤ c) (hv : v ≤ cᶜ)
    (hx : x = u ⊔ v) :
    x ⊓ c = u ∧ x ⊓ cᶜ = v := by
  have hcv : c ≤ vᶜ := le_compl_iff_le_compl.mp hv
  have hxc_le : x ⊓ c ≤ u := by
    have h1 : x ⊓ c ≤ vᶜ ⊓ (v ⊔ u) := by
      rw [hx, sup_comm]
      exact (inf_le_inf_left (v ⊔ u) hcv).trans_eq (inf_comm _ _)
    have h2 : vᶜ ⊓ (v ⊔ u) = u := by
      have hd := dual_sasakiProj_eq_self (hu.trans hcv)
      rwa [Ortholattice.compl_compl] at hd
    exact h1.trans_eq h2
  have hxc : x ⊓ c = u := le_antisymm hxc_le (le_inf (hx ▸ le_sup_left) hu)
  have hcu : cᶜ ≤ uᶜ := compl_anti hu
  have hxcc_le : x ⊓ cᶜ ≤ v := by
    have h1 : x ⊓ cᶜ ≤ uᶜ ⊓ (u ⊔ v) := by
      rw [hx]
      exact (inf_le_inf_left (u ⊔ v) hcu).trans_eq (inf_comm _ _)
    have h2 : uᶜ ⊓ (u ⊔ v) = v := by
      have hd := dual_sasakiProj_eq_self (hv.trans hcu)
      rwa [Ortholattice.compl_compl] at hd
    exact h1.trans_eq h2
  have hxcc : x ⊓ cᶜ = v := le_antisymm hxcc_le (le_inf (hx ▸ le_sup_right) hv)
  exact ⟨hxc, hxcc⟩

/-- Corner decomposition characterizing membership in `Ortholattice.commutant c`. -/
theorem commutant_corner_iff (c x : L) :
    x ∈ Ortholattice.commutant c ↔ ∃ u v : L, u ≤ c ∧ v ≤ cᶜ ∧ x = u ⊔ v := by
  constructor
  · intro hx
    rw [mem_commutant_iff, commutes_iff] at hx
    exact ⟨x ⊓ c, x ⊓ cᶜ, inf_le_right, inf_le_right, hx⟩
  · rintro ⟨u, v, hu, hv, hxeq⟩
    obtain ⟨hxc, hxcc⟩ := eq_inf_corners_of_le hu hv hxeq
    have hdecomp : x = (x ⊓ c) ⊔ (x ⊓ cᶜ) := by rw [hxc, hxcc, hxeq]
    have hproj : sasakiProj c x = c ⊓ x := sasakiProj_eq_inf_of_decomp hdecomp
    have hle : sasakiProj c x ≤ x := hproj ▸ inf_le_right
    rw [mem_commutant_iff, commutes_iff]
    exact (commutes_decomp_of_sasakiProj_le hle).1

/-- The commutant `Ortholattice.commutant c` is closed under binary joins `⊔`. -/
theorem commutant_sup_closed (c : L) {x y : L}
    (hx : x ∈ Ortholattice.commutant c) (hy : y ∈ Ortholattice.commutant c) :
    x ⊔ y ∈ Ortholattice.commutant c := by
  obtain ⟨u₁, v₁, hu₁, hv₁, rfl⟩ := (commutant_corner_iff c x).mp hx
  obtain ⟨u₂, v₂, hu₂, hv₂, rfl⟩ := (commutant_corner_iff c y).mp hy
  refine (commutant_corner_iff c _).mpr ⟨u₁ ⊔ u₂, v₁ ⊔ v₂, sup_le hu₁ hu₂,
    sup_le hv₁ hv₂, ?_⟩
  ac_rfl

/-- The commutant `Ortholattice.commutant c` is closed under orthocomplements `ᶜ`. -/
theorem commutant_compl_closed (c : L) {x : L}
    (hx : x ∈ Ortholattice.commutant c) :
    xᶜ ∈ Ortholattice.commutant c := by
  obtain ⟨u, v, hu, hv, hxeq⟩ := (commutant_corner_iff c x).mp hx
  let B : L := (c ⊓ uᶜ) ⊔ (cᶜ ⊓ vᶜ)
  have hc_le_vc : c ≤ vᶜ := le_compl_iff_le_compl.mp hv
  have hcc_le_uc : cᶜ ≤ uᶜ := compl_anti hu
  have hB_le : B ≤ xᶜ := by
    rw [hxeq, Ortholattice.compl_sup]
    exact sup_le (le_inf inf_le_right (inf_le_left.trans hc_le_vc))
      (le_inf (inf_le_left.trans hcc_le_uc) inf_le_right)
  have hxB_top : x ⊔ B = ⊤ := by
    have hc_om : c = u ⊔ (c ⊓ uᶜ) := ComplOrthomodularLattice.orthomodular hu
    have hcc_om : cᶜ = v ⊔ (cᶜ ⊓ vᶜ) := ComplOrthomodularLattice.orthomodular hv
    calc
      x ⊔ B = (u ⊔ v) ⊔ ((c ⊓ uᶜ) ⊔ (cᶜ ⊓ vᶜ)) := by rw [hxeq]
      _ = (u ⊔ (c ⊓ uᶜ)) ⊔ (v ⊔ (cᶜ ⊓ vᶜ)) := by ac_rfl
      _ = c ⊔ cᶜ := by rw [← hc_om, ← hcc_om]
      _ = ⊤ := sup_compl_eq_top c
  have hxc_om : xᶜ = B ⊔ (xᶜ ⊓ Bᶜ) := ComplOrthomodularLattice.orthomodular hB_le
  have hbot : xᶜ ⊓ Bᶜ = ⊥ := by
    rw [← Ortholattice.compl_sup, hxB_top, Ortholattice.compl_top]
  have hxc_eq : xᶜ = (c ⊓ uᶜ) ⊔ (cᶜ ⊓ vᶜ) := by rw [hxc_om, hbot, sup_bot_eq]
  exact (commutant_corner_iff c xᶜ).mpr ⟨c ⊓ uᶜ, cᶜ ⊓ vᶜ, inf_le_left, inf_le_left, hxc_eq⟩

/-- The commutant `Ortholattice.commutant c` is closed under binary meets `⊓`. -/
theorem commutant_inf_closed (c : L) {x y : L}
    (hx : x ∈ Ortholattice.commutant c) (hy : y ∈ Ortholattice.commutant c) :
    x ⊓ y ∈ Ortholattice.commutant c := by
  have hdem : x ⊓ y = (xᶜ ⊔ yᶜ)ᶜ := by
    rw [Ortholattice.compl_sup, Ortholattice.compl_compl, Ortholattice.compl_compl]
  rw [hdem]
  exact commutant_compl_closed c
    (commutant_sup_closed c (commutant_compl_closed c hx) (commutant_compl_closed c hy))

/-- The bottom element `⊥` belongs to `Ortholattice.commutant c`. -/
theorem commutant_bot_mem (c : L) : (⊥ : L) ∈ Ortholattice.commutant c :=
  (commutant_corner_iff c ⊥).mpr ⟨⊥, ⊥, bot_le, bot_le, (sup_bot_eq ⊥).symm⟩

/-- The top element `⊤` belongs to `Ortholattice.commutant c`. -/
theorem commutant_top_mem (c : L) : (⊤ : L) ∈ Ortholattice.commutant c :=
  (commutant_corner_iff c ⊤).mpr ⟨c, cᶜ, le_rfl, le_rfl, (sup_compl_eq_top c).symm⟩

/-- The carrier of `Ortholattice.commutant c` satisfies `Ortholattice.IsSubalgebra`. -/
theorem isSubalgebra_commutant (c : L) :
    IsSubalgebra (Ortholattice.commutant c : Set L) :=
  (Ortholattice.commutant c).isSubalgebra

/-- The subtype `Ortholattice.commutant c` inherits Husimi's orthomodular law as a
bounded sub-OML. -/
theorem commutant_orthomodular (c : L) {x y : Ortholattice.commutant c} (h : x ≤ y) :
    y = x ⊔ (y ⊓ xᶜ) :=
  ComplOrthomodularLattice.orthomodular h

/-- For any element `x ∈ Ortholattice.commutant c`, `sasakiProj x c = x ⊓ c`. -/
theorem sasakiProj_eq_inf_of_commutes {x c : L} (hx : x ∈ Ortholattice.commutant c) :
    sasakiProj x c = x ⊓ c := by
  obtain ⟨u, v, hu, hv, hxeq⟩ := (commutant_corner_iff c x).mp hx
  obtain ⟨hxc, hxcc⟩ := eq_inf_corners_of_le hu hv hxeq
  have hx_decomp : x = (x ⊓ c) ⊔ (x ⊓ cᶜ) := by rw [hxc, hxcc, hxeq]
  have hcx_proj : sasakiProj c x ≤ x := by
    rw [sasakiProj_eq_inf_of_decomp hx_decomp]
    exact inf_le_right
  have hc_decomp : c = (c ⊓ x) ⊔ (c ⊓ xᶜ) :=
    (commutes_decomp_of_sasakiProj_le hcx_proj).2
  exact sasakiProj_eq_inf_of_decomp hc_decomp

/-- If every generator `s ∈ S` stabilizes `c` (`sasakiProj s c ≤ c`), then the whole
generated subalgebra `Subalgebra.closure S` lies in `Ortholattice.commutant c`. -/
theorem closure_le_commutant_of_sasakiProj_le {S : Set L} {c : L}
    (hS : ∀ s ∈ S, sasakiProj s c ≤ c) :
    Subalgebra.closure S ≤ Ortholattice.commutant c := by
  refine Subalgebra.closure_le.mpr fun s hs ↦ ?_
  change s ∈ Ortholattice.commutant c
  rw [mem_commutant_iff]
  exact (commutes_pair_of_sasakiProj_le (hS s hs)).2

end FiniteLemmas

section ConcreteWitness

/-- Non-degenerate sanity witness on the non-distributive Hilbert subspace OML
`ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`: it fails distributivity, its commutant
contains nontrivial proper subspaces satisfying `sasakiProj x c ≤ c` and
`sasakiProj x c = x ⊓ c`, omits the diagonal line (so the commutant is proper), and
preserves non-singleton pair suprema under iterated Sasaki words. -/
theorem finiteLemmas_witness_closedSubmodule_euclideanFin2 :
    let e₀ := EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1
    let e₁ := EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1
    let L₀ := ClosedSubmodule.ofSubmodule (ℝ ∙ e₀)
    let L₁ := ClosedSubmodule.ofSubmodule (ℝ ∙ e₁)
    let Ldiag := ClosedSubmodule.ofSubmodule (ℝ ∙ (e₀ + e₁))
    (∃ X Y Z : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)),
      X ⊓ (Y ⊔ Z) ≠ (X ⊓ Y) ⊔ (X ⊓ Z)) ∧
    L₁ ∈ Ortholattice.commutant L₀ ∧ L₁ ≠ ⊥ ∧ L₁ ≠ ⊤ ∧
    Ldiag ∉ Ortholattice.commutant L₀ ∧ Ortholattice.commutant L₀ ≠ ⊤ ∧
    sasakiProj L₁ L₀ ≤ L₀ ∧ sasakiProj L₁ L₀ = L₁ ⊓ L₀ ∧
    IsLUB (sasakiWord [Ldiag, L₀] '' ({L₀, L₁} : Set _))
      (sasakiWord [Ldiag, L₀] (L₀ ⊔ L₁)) := by
  intro e₀ e₁ L₀ L₁ Ldiag
  obtain ⟨hmem, hneBot, hneTop⟩ :=
    Ortholattice.mem_commutant_ortho_closedSubmodule_euclideanFin2
  obtain ⟨hnot, hneComTop⟩ :=
    Ortholattice.not_mem_commutant_diag_closedSubmodule_euclideanFin2
  have hproj : sasakiProj L₁ L₀ = L₁ ⊓ L₀ := sasakiProj_eq_inf_of_commutes hmem
  have hle : sasakiProj L₁ L₀ ≤ L₀ := hproj ▸ inf_le_right
  have hlub : IsLUB ({L₀, L₁} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))))
      (L₀ ⊔ L₁) := isLUB_pair
  exact ⟨ClosedSubmodule.not_distrib_closedSubmodule_euclideanFin2, hmem, hneBot, hneTop,
    hnot, hneComTop, hle, hproj, isLUB_sasakiWord_image_of_isLUB [Ldiag, L₀] hlub⟩

end ConcreteWitness

end Papers.arxiv_2610_14859
