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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square Decomposition, Plaquette Locality, and `r`-Light Gluing

This file provides the geometric partitioning of level-`i` squares into four level-`(i + 1)`
subsquares (`squarePlaquettes_partition`, `squareInterior_subsquares_props`), portal consistency
on shared subsquare boundaries (`subPortals_inter_subsquare_boundary`), and the gluing theorem
for `r`-light errors (`isRLight_gluing`, `main.tex:290-292`).

## Main definitions

* `subPortals`, `subBoundary`: union of portal qubits and boundary sites of the four subsquares.

## Main results

* `plaquetteVertices_subset_interior_union_boundary`: plaquette locality within a square.
* `squarePlaquettes_partition`, `squareInterior_subsquares_props`: exact 4-way square decomposition.
* `isRLight_iff_interior`, `isRLight_gluing`: `r`-lightness gluing across subsquares.
-/

public section

namespace Papers.arxiv_2606_18145

/-! ### 1. Square Decomposition, Plaquette Locality, and `r`-Light Gluing -/

/-- Union of portal qubits of the four level-`(i + 1)` subsquares of `S`. -/
@[expose] def subPortals (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ}
    (S : Square P.toGridSpec i) : Finset (Qubit P.L P.q) :=
  Finset.univ.biUnion fun j : Fin 4 ↦ P.squarePortals sh (subsquares S j)

/-- Membership in `subPortals`. -/
theorem mem_subPortals (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ}
    (S : Square P.toGridSpec i) {q : Qubit P.L P.q} :
    q ∈ subPortals P sh S ↔ ∃ j : Fin 4, q ∈ P.squarePortals sh (subsquares S j) := by
  simp [subPortals]

/-- Union of boundary sites of the four level-`(i + 1)` subsquares of `S`. -/
@[expose] def subBoundary {G : GridSpec} (sh : Shift G) {i : ℕ}
    (S : Square G i) : Finset (Site G.L) :=
  Finset.univ.biUnion fun j : Fin 4 ↦ squareBoundary sh (subsquares S j)

/-- At level `0`, `squareBoundary` is `∅`. -/
theorem squareBoundary_zero {G : GridSpec} (sh : Shift G) (S : Square G 0) :
    squareBoundary sh S = ∅ := by
  ext v; simp [mem_squareBoundary]

/-- At level `0`, `squarePlaquettes` is `Finset.univ`. -/
theorem squarePlaquettes_zero {G : GridSpec} (sh : Shift G) (S : Square G 0) :
    squarePlaquettes sh S = Finset.univ := by
  ext ⟨px, py⟩
  simp only [Finset.mem_univ, iff_true, mem_squarePlaquettes, GridSpec.sideLen_zero]
  refine ⟨(px - (squareOrigin sh S).1).val, ZMod.val_lt _,
    (py - (squareOrigin sh S).2).val, ZMod.val_lt _, ?_⟩
  simp

/-- Coordinates of `squareOrigin` for a subsquare `subsquares S j`. -/
theorem squareOrigin_subsquares {G : GridSpec} (sh : Shift G) {i : ℕ} (hi : i < G.i₀)
    (S : Square G i) (j : Fin 4) :
    squareOrigin sh (subsquares S j) =
      ((squareOrigin sh S).1 + (if j = 1 ∨ j = 3 then (G.sideLen (i + 1) : ZMod G.L) else 0),
       (squareOrigin sh S).2 + (if j = 2 ∨ j = 3 then (G.sideLen (i + 1) : ZMod G.L) else 0)) := by
  have hs2 := G.sideLen_eq_two_mul_succ hi
  rw [squareOrigin_eq, squareOrigin_fst, squareOrigin_snd]
  fin_cases j <;> (refine Prod.ext ?_ ?_ <;> (simp [hs2]; ring))

/-- Every vertex of a plaquette inside `S` lies in `squareInterior sh S ∪ squareBoundary sh S`. -/
theorem plaquetteVertices_subset_interior_union_boundary {G : GridSpec} (sh : Shift G)
    {i : ℕ} (hi : i ≤ G.i₀) (S : Square G i) {p : Plaquette G.L}
    (hp : p ∈ squarePlaquettes sh S) :
    plaquetteVertices p ⊆ squareInterior sh S ∪ squareBoundary sh S := by
  by_cases hi0 : i = 0
  · subst hi0; rw [squareInterior_zero]; intro v _; simp
  · obtain ⟨dx, hdx, dy, hdy, rfl⟩ := (mem_squarePlaquettes sh S).mp hp
    intro v hv
    rw [mem_plaquetteVertices] at hv
    have hdx' : ∃ dx' ≤ G.sideLen i, v.1 = (squareOrigin sh S).1 + (dx' : ZMod G.L) := by
      rcases hv.1 with h | h
      · exact ⟨dx, le_of_lt hdx, h⟩
      · exact ⟨dx + 1, hdx, by rw [h]; push_cast; ring⟩
    have hdy' : ∃ dy' ≤ G.sideLen i, v.2 = (squareOrigin sh S).2 + (dy' : ZMod G.L) := by
      rcases hv.2 with h | h
      · exact ⟨dy, le_of_lt hdy, h⟩
      · exact ⟨dy + 1, hdy, by rw [h]; push_cast; ring⟩
    obtain ⟨dx', hdx', hv1⟩ := hdx'
    obtain ⟨dy', hdy', hv2⟩ := hdy'
    have hv_eq : v = ((squareOrigin sh S).1 + (dx' : ZMod G.L),
        (squareOrigin sh S).2 + (dy' : ZMod G.L)) := Prod.ext hv1 hv2
    by_cases hint : 0 < dx' ∧ dx' < G.sideLen i ∧ 0 < dy' ∧ dy' < G.sideLen i
    · exact Finset.mem_union_left _
        ((mem_squareInterior_of_ne_zero sh hi0 S).mpr ⟨dx', hint.1, hint.2.1, dy', hint.2.2.1,
          hint.2.2.2, hv_eq⟩)
    · refine Finset.mem_union_right _ ((mem_squareBoundary sh S).mpr ⟨hi0, ?_⟩)
      have hmod_side : ∀ (u : Fin (2 ^ i)),
          (((u.val + 1) % 2 ^ i * G.sideLen i : ℕ) : ZMod G.L) =
            ((u.val * G.sideLen i + G.sideLen i : ℕ) : ZMod G.L) := by
        intro u
        have hmulL := G.two_pow_mul_sideLen hi
        by_cases hlast : u.val + 1 = 2 ^ i
        · rw [hlast, Nat.mod_self, zero_mul, Nat.cast_zero]
          have h1 : u.val * G.sideLen i + G.sideLen i = G.L := by
            calc u.val * G.sideLen i + G.sideLen i
                = (u.val + 1) * G.sideLen i := by ring
              _ = 2 ^ i * G.sideLen i := by rw [hlast]
              _ = G.L := hmulL
          rw [h1, ZMod.natCast_self]
        · have hlt : u.val + 1 < 2 ^ i := by have := u.isLt; omega
          rw [Nat.mod_eq_of_lt hlt]
          have : (u.val + 1) * G.sideLen i = u.val * G.sideLen i + G.sideLen i := by ring
          rw [this]
      have hbd : dx' = 0 ∨ dx' = G.sideLen i ∨ dy' = 0 ∨ dy' = G.sideLen i := by omega
      rcases hbd with rfl | rfl | rfl | rfl
      · refine ⟨2, (mem_segSites sh (squareSides S 2)).mpr ⟨dy', hdy', ?_⟩⟩
        rw [hv_eq]
        simp only [squareSides_two, segPoint_vert, squareOrigin_fst, squareOrigin_snd,
          Nat.cast_zero, add_zero]
        congr 1; push_cast; ring
      · refine ⟨3, (mem_segSites sh (squareSides S 3)).mpr ⟨dy', hdy', ?_⟩⟩
        rw [hv_eq]
        simp only [squareSides_three, segPoint_vert, squareOrigin_fst, squareOrigin_snd]
        refine Prod.ext ?_ (by push_cast; ring)
        dsimp only
        rw [Nat.cast_add, hmod_side S.ux]; push_cast; ring
      · refine ⟨0, (mem_segSites sh (squareSides S 0)).mpr ⟨dx', hdx', ?_⟩⟩
        rw [hv_eq]
        simp only [squareSides_zero, segPoint_horiz, squareOrigin_fst, squareOrigin_snd,
          Nat.cast_zero, add_zero]
        congr 1; push_cast; ring
      · refine ⟨1, (mem_segSites sh (squareSides S 1)).mpr ⟨dx', hdx', ?_⟩⟩
        rw [hv_eq]
        simp only [squareSides_one, segPoint_horiz, squareOrigin_fst, squareOrigin_snd]
        refine Prod.ext (by push_cast; ring) ?_
        dsimp only
        rw [Nat.cast_add, hmod_side S.uy]; push_cast; ring

/-- Coordinates mod `L` inside `[0, sideLen i)` uniquely determine `(dx, dy)` when `i ≤ i₀`. -/
private theorem zmod_offset_inj {G : GridSpec} {i : ℕ} (hi : i ≤ G.i₀) (a : ZMod G.L)
    {d₁ d₂ : ℕ} (h1 : d₁ < G.sideLen i) (h2 : d₂ < G.sideLen i)
    (heq : a + (d₁ : ZMod G.L) = a + (d₂ : ZMod G.L)) : d₁ = d₂ := by
  have hs_le : G.sideLen i ≤ G.L := by
    have h := G.two_pow_mul_sideLen hi
    have h1' : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    nlinarith
  have hsub : ((d₁ : ℕ) : ZMod G.L) = ((d₂ : ℕ) : ZMod G.L) := add_left_cancel heq
  have hmod := (ZMod.natCast_eq_natCast_iff' d₁ d₂ G.L).mp hsub
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod

/-- The four level-`(i + 1)` subsquares partition `squarePlaquettes sh S`. -/
theorem squarePlaquettes_partition {G : GridSpec} (sh : Shift G) {i : ℕ} (hi : i < G.i₀)
    (S : Square G i) :
    squarePlaquettes sh S =
      Finset.univ.biUnion (fun j : Fin 4 ↦ squarePlaquettes sh (subsquares S j)) ∧
    ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
      Disjoint (squarePlaquettes sh (subsquares S j₁)) (squarePlaquettes sh (subsquares S j₂)) := by
  have hs2 := G.sideLen_eq_two_mul_succ hi
  constructor
  · ext p
    rw [mem_squarePlaquettes, Finset.mem_biUnion]
    constructor
    · rintro ⟨dx, hdx, dy, hdy, rfl⟩
      by_cases hx : dx < G.sideLen (i + 1) <;> by_cases hy : dy < G.sideLen (i + 1)
      · refine ⟨0, Finset.mem_univ _, (mem_squarePlaquettes sh _).mpr ⟨dx, hx, dy, hy, ?_⟩⟩
        rw [squareOrigin_subsquares sh hi S 0]; simp
      · refine ⟨2, Finset.mem_univ _,
          (mem_squarePlaquettes sh _).mpr ⟨dx, hx, dy - G.sideLen (i + 1), by omega, ?_⟩⟩
        rw [squareOrigin_subsquares sh hi S 2]
        simp only [show ¬ ((2 : Fin 4) = 1 ∨ (2 : Fin 4) = 3) by decide, ↓reduceIte, add_zero,
          true_or]
        congr 1; rw [Nat.cast_sub (by omega)]; ring
      · refine ⟨1, Finset.mem_univ _,
          (mem_squarePlaquettes sh _).mpr ⟨dx - G.sideLen (i + 1), by omega, dy, hy, ?_⟩⟩
        rw [squareOrigin_subsquares sh hi S 1]
        simp only [true_or, ↓reduceIte, show ¬ ((1 : Fin 4) = 2 ∨ (1 : Fin 4) = 3) by decide,
          add_zero]
        congr 1; rw [Nat.cast_sub (by omega)]; ring
      · refine ⟨3, Finset.mem_univ _,
          (mem_squarePlaquettes sh _).mpr
            ⟨dx - G.sideLen (i + 1), by omega, dy - G.sideLen (i + 1), by omega, ?_⟩⟩
        rw [squareOrigin_subsquares sh hi S 3]
        simp only [or_true, ↓reduceIte]
        congr 1 <;> (rw [Nat.cast_sub (by omega)]; ring)
    · rintro ⟨j, _, hp⟩
      obtain ⟨dx, hdx, dy, hdy, rfl⟩ := (mem_squarePlaquettes sh _).mp hp
      rw [squareOrigin_subsquares sh hi S j]
      fin_cases j
      · exact ⟨dx, by omega, dy, by omega, by simp⟩
      · refine ⟨G.sideLen (i + 1) + dx, by omega, dy, by omega, ?_⟩
        simp [Nat.cast_add, add_assoc]
      · refine ⟨dx, by omega, G.sideLen (i + 1) + dy, by omega, ?_⟩
        simp [Nat.cast_add, add_assoc]
      · refine ⟨G.sideLen (i + 1) + dx, by omega, G.sideLen (i + 1) + dy, by omega, ?_⟩
        simp [Nat.cast_add, add_assoc]
  · intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨dx₁, hdx₁, dy₁, hdy₁, hp1⟩ := (mem_squarePlaquettes sh _).mp h1
    obtain ⟨dx₂, hdx₂, dy₂, hdy₂, hp2⟩ := (mem_squarePlaquettes sh _).mp h2
    have heq := hp1.symm.trans hp2
    rw [squareOrigin_subsquares sh hi S j₁, squareOrigin_subsquares sh hi S j₂] at heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    dsimp only at hx hy
    have hlift : ∀ (b₁ b₂ : Bool) (d₁ d₂ : ℕ), d₁ < G.sideLen (i + 1) → d₂ < G.sideLen (i + 1) →
        ∀ a : ZMod G.L,
          a + (if b₁ then (G.sideLen (i + 1) : ZMod G.L) else 0) + (d₁ : ZMod G.L) =
          a + (if b₂ then (G.sideLen (i + 1) : ZMod G.L) else 0) + (d₂ : ZMod G.L) →
          b₁ = b₂ := by
      intro b₁ b₂ d₁ d₂ hd1 hd2 a h
      have heq' : a + (((if b₁ then G.sideLen (i + 1) else 0) + d₁ : ℕ) : ZMod G.L) =
          a + (((if b₂ then G.sideLen (i + 1) else 0) + d₂ : ℕ) : ZMod G.L) := by
        cases b₁ <;> cases b₂ <;> simpa [Nat.cast_add, add_assoc] using h
      have hnat := zmod_offset_inj (Nat.le_of_lt hi) a
        (by cases b₁ <;> simp <;> omega) (by cases b₂ <;> simp <;> omega) heq'
      cases b₁ <;> cases b₂ <;> simp_all; omega
    have hbx := hlift (decide (j₁ = 1 ∨ j₁ = 3)) (decide (j₂ = 1 ∨ j₂ = 3)) dx₁ dx₂ hdx₁ hdx₂
      (squareOrigin sh S).1 (by simpa using hx)
    have hby := hlift (decide (j₁ = 2 ∨ j₁ = 3)) (decide (j₂ = 2 ∨ j₂ = 3)) dy₁ dy₂ hdy₁ hdy₂
      (squareOrigin sh S).2 (by simpa using hy)
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all

/-- Any two distinct level-`(i + 1)` squares have disjoint interiors, and each subsquare interior
is contained in `squareInterior sh S` and disjoint from `subBoundary sh S`. -/
theorem squareInterior_subsquares_props {G : GridSpec} (sh : Shift G) {i : ℕ} (hi : i < G.i₀)
    (S : Square G i) :
    (∀ j : Fin 4, squareInterior sh (subsquares S j) ⊆ squareInterior sh S) ∧
    (∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
      Disjoint (squareInterior sh (subsquares S j₁)) (squareInterior sh (subsquares S j₂))) ∧
    (∀ j : Fin 4, Disjoint (squareInterior sh (subsquares S j)) (subBoundary sh S)) ∧
    (∀ v ∈ squareInterior sh S,
      v ∈ subBoundary sh S ∨ ∃ j : Fin 4, v ∈ squareInterior sh (subsquares S j)) := by
  have hs2 := G.sideLen_eq_two_mul_succ hi
  have hsucc : i + 1 ≠ 0 := Nat.succ_ne_zero i
  -- Notice every vertex of `squareInterior sh (subsquares S j)` is the bottom-left corner of
  -- a plaquette in `squarePlaquettes sh (subsquares S j)` with `0 < dx, dy < sideLen (i + 1)`!
  have hsub_plaq : ∀ j : Fin 4, squareInterior sh (subsquares S j) ⊆
      squarePlaquettes sh (subsquares S j) := by
    intro j v hv
    obtain ⟨dx, h1, h2, dy, h3, h4, rfl⟩ := (mem_squareInterior_of_ne_zero sh hsucc _).mp hv
    exact (mem_squarePlaquettes sh _).mpr ⟨dx, h2, dy, h4, rfl⟩
  have hnot_on_grid : ∀ (j : Fin 4) (v : Site G.L), v ∈ squareInterior sh (subsquares S j) →
      ∀ (k : Fin 4) (S' : Square G (i + 1)), v ∉ segSites sh (squareSides S' k) := by
    intro j v hv k S' hvSeg
    obtain ⟨dx, hdx1, hdx2, dy, hdy1, hdy2, rfl⟩ := (mem_squareInterior_of_ne_zero sh hsucc _).mp hv
    obtain ⟨t, ht, hpt⟩ := (mem_segSites sh _).mp hvSeg
    have hdvd_L : (G.sideLen (i + 1) : ℤ) ∣ (G.L : ℤ) := Int.ofNat_dvd.mpr (G.sideLen_dvd_L hi)
    have hcontra : ∀ (orig u₁ u₂ d : ℕ), 0 < d → d < G.sideLen (i + 1) →
        (((orig + u₁ * G.sideLen (i + 1) : ℕ) : ZMod G.L) + (d : ZMod G.L) =
          ((orig + u₂ * G.sideLen (i + 1) : ℕ) : ZMod G.L)) → False := by
      intro orig u₁ u₂ d hd1 hd2 h
      have hZ : (G.L : ℤ) ∣ (((orig + u₁ * G.sideLen (i + 1) + d : ℕ) : ℤ) -
          ((orig + u₂ * G.sideLen (i + 1) : ℕ) : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast at h ⊢; exact sub_eq_zero.mpr h
      have h1 : (G.sideLen (i + 1) : ℤ) ∣ ((u₁ * G.sideLen (i + 1) : ℕ) : ℤ) + (d : ℤ) -
          ((u₂ * G.sideLen (i + 1) : ℕ) : ℤ) := by
        convert hdvd_L.trans hZ using 1; push_cast; ring
      have h2 : (G.sideLen (i + 1) : ℤ) ∣ ((u₁ * G.sideLen (i + 1) : ℕ) : ℤ) -
          ((u₂ * G.sideLen (i + 1) : ℕ) : ℤ) := by
        push_cast; exact dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
      have hdvd : G.sideLen (i + 1) ∣ d := Int.ofNat_dvd.mp (by simpa using dvd_sub h1 h2)
      have := Nat.le_of_dvd hd1 hdvd
      omega
    fin_cases k
    · have hy := congrArg Prod.snd hpt
      simp only [Fin.reduceFinMk, squareSides_zero, segPoint_horiz, squareOrigin_snd] at hy
      exact hcontra sh.yOriginNat _ _ dy hdy1 hdy2 hy.symm
    · have hy := congrArg Prod.snd hpt
      simp only [Fin.reduceFinMk, squareSides_one, segPoint_horiz, squareOrigin_snd] at hy
      exact hcontra sh.yOriginNat _ _ dy hdy1 hdy2 hy.symm
    · have hx := congrArg Prod.fst hpt
      simp only [Fin.reduceFinMk, squareSides_two, segPoint_vert, squareOrigin_fst] at hx
      exact hcontra sh.xOriginNat _ _ dx hdx1 hdx2 hx.symm
    · have hx := congrArg Prod.fst hpt
      simp only [Fin.reduceFinMk, squareSides_three, segPoint_vert, squareOrigin_fst] at hx
      exact hcontra sh.xOriginNat _ _ dx hdx1 hdx2 hx.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j v hv
    by_cases hi0 : i = 0
    · subst hi0; rw [squareInterior_zero]; exact Finset.mem_univ _
    · obtain ⟨dx, h1, h2, dy, h3, h4, rfl⟩ := (mem_squareInterior_of_ne_zero sh hsucc _).mp hv
      rw [squareOrigin_subsquares sh hi S j, mem_squareInterior_of_ne_zero sh hi0 S]
      fin_cases j
      · exact ⟨dx, h1, by omega, dy, h3, by omega, by simp⟩
      · refine ⟨G.sideLen (i + 1) + dx, by omega, by omega, dy, h3, by omega, ?_⟩
        simp [Nat.cast_add, add_assoc]
      · refine ⟨dx, h1, by omega, G.sideLen (i + 1) + dy, by omega, by omega, ?_⟩
        simp [Nat.cast_add, add_assoc]
      · refine ⟨G.sideLen (i + 1) + dx, by omega, by omega, G.sideLen (i + 1) + dy, by omega,
          by omega, ?_⟩
        simp [Nat.cast_add, add_assoc]
  · intro j₁ j₂ hne
    exact ((squarePlaquettes_partition sh hi S).2 j₁ j₂ hne).mono (hsub_plaq j₁) (hsub_plaq j₂)
  · intro j
    rw [Finset.disjoint_left]
    intro v hv hvSub
    simp only [subBoundary, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_squareBoundary] at hvSub
    obtain ⟨j', _, k, hvk⟩ := hvSub
    exact hnot_on_grid j v hv k (subsquares S j') hvk
  · intro v hv
    -- Every `v ∈ squareInterior sh S` is also in `squarePlaquettes sh S`!
    have hvP : v ∈ squarePlaquettes sh S := by
      by_cases hi0 : i = 0
      · subst hi0; rw [squarePlaquettes_zero]; exact Finset.mem_univ _
      · obtain ⟨dx, _, hdx, dy, _, hdy, rfl⟩ := (mem_squareInterior_of_ne_zero sh hi0 S).mp hv
        exact (mem_squarePlaquettes sh S).mpr ⟨dx, hdx, dy, hdy, rfl⟩
    rw [(squarePlaquettes_partition sh hi S).1, Finset.mem_biUnion] at hvP
    obtain ⟨j, _, hvPj⟩ := hvP
    have hsubV := plaquetteVertices_subset_interior_union_boundary sh hi (subsquares S j) hvPj
    have hv_in : v ∈ plaquetteVertices v := by
      rw [mem_plaquetteVertices]; exact ⟨Or.inl rfl, Or.inl rfl⟩
    rcases Finset.mem_union.mp (hsubV hv_in) with hInt | hBd
    · exact Or.inr ⟨j, hInt⟩
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hBd⟩)

/-- For any subsquare `S_j`, `subPortals P sh S ∩ siteQubits q (squareBoundary sh S_j) ⊆
P.squarePortals sh S_j`. -/
theorem subPortals_inter_subsquare_boundary (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (hi : i < P.i₀) (S : Square P.toGridSpec i) (j : Fin 4) :
    subPortals P sh S ∩ siteQubits P.q (squareBoundary sh (subsquares S j)) ⊆
      P.squarePortals sh (subsquares S j) := by
  have hsucc : i + 1 ≠ 0 := Nat.succ_ne_zero i
  have hs_lt : P.sideLen (i + 1) < P.L := P.sideLen_lt_L (by omega) hi
  intro ⟨v, b⟩ hv
  rw [Finset.mem_inter, subPortals, Finset.mem_biUnion] at hv
  obtain ⟨⟨j', _, hvP'⟩, hvB⟩ := hv
  rw [mem_siteQubits, mem_squareBoundary] at hvB
  obtain ⟨_, k, hvSk⟩ := hvB
  obtain ⟨t, ht, hpt⟩ := (mem_segSites sh (squareSides (subsquares S j) k)).mp hvSk
  -- If `t = 0` or `t = sideLen (i + 1)`, `v` is a corner of `S_j`, hence automatically a portal!
  by_cases hend : t = 0 ∨ t = P.sideLen (i + 1)
  · simp only [PortalSpec.squarePortals_eq_siteQubits, mem_siteQubits,
      P.squarePortalSites_of_ne_zero sh hsucc, Finset.mem_biUnion, Finset.mem_univ, true_and,
      PortalSpec.mem_segPortalSites]
    refine ⟨k, t, ht, ⟨ht, ?_⟩, hpt⟩
    rcases hend with rfl | rfl <;> omega
  · -- Otherwise `0 < t < sideLen (i + 1)` (`v ∈ segInterior` of side `k` of `S_j`).
    -- Since `v` is a portal of some side `k'` of `S_{j'}` (same level `i + 1`), either `side k'`
    -- equals `side k` (so `v` is already a portal of `side k`!) or `v` is disjoint by same-level
    -- segment geometry!
    simp only [PortalSpec.squarePortals_eq_siteQubits, mem_siteQubits,
      P.squarePortalSites_of_ne_zero sh hsucc, Finset.mem_biUnion, Finset.mem_univ, true_and,
      PortalSpec.mem_segPortalSites] at hvP' ⊢
    obtain ⟨k', t', ht', hpo', hpt'⟩ := hvP'
    have hT_eq : squareSides (subsquares S j') k' = squareSides (subsquares S j) k := by
      -- Since `0 < t < sideLen (i + 1)`, `v` is strictly interior to `T = squareSides (S_j) k`
      -- and lies on `T' = squareSides (S_{j'}) k'` of the SAME level `i + 1`.
      -- By modular arithmetic mod `sideLen (i + 1)`, `T` and `T'` MUST be the exact same segment!
      let T := squareSides (subsquares S j) k
      let T' := squareSides (subsquares S j') k'
      have heq_pt : segPoint sh T' t' = segPoint sh T t := hpt'.trans hpt.symm
      have hdvd_L : (P.sideLen (i + 1) : ℤ) ∣ (P.L : ℤ) :=
        Int.ofNat_dvd.mpr (P.sideLen_dvd_L hi)
      have hmul_L := P.two_pow_mul_sideLen hi
      have hperp_absurd : ∀ (orig p₁ p₂ : ℕ),
          (((orig + p₁ * P.sideLen (i + 1) : ℕ) : ZMod P.L) =
            ((orig + p₂ * P.sideLen (i + 1) + t : ℕ) : ZMod P.L)) → False := by
        intro orig p₁ p₂ h
        have hZ : (P.L : ℤ) ∣ (((orig + p₁ * P.sideLen (i + 1) : ℕ) : ℤ) -
            ((orig + p₂ * P.sideLen (i + 1) + t : ℕ) : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast at h ⊢; exact sub_eq_zero.mpr h
        have h1 : (P.sideLen (i + 1) : ℤ) ∣ ((p₁ * P.sideLen (i + 1) : ℕ) : ℤ) -
            ((p₂ * P.sideLen (i + 1) : ℕ) : ℤ) - (t : ℤ) := by
          convert hdvd_L.trans hZ using 1; push_cast; ring
        have h2 : (P.sideLen (i + 1) : ℤ) ∣ ((p₁ * P.sideLen (i + 1) : ℕ) : ℤ) -
            ((p₂ * P.sideLen (i + 1) : ℕ) : ℤ) := by
          push_cast; exact dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
        have htdvd : P.sideLen (i + 1) ∣ t := Int.ofNat_dvd.mp (by simpa using dvd_sub h2 h1)
        have := Nat.le_of_dvd (by omega) htdvd
        omega
      have ho : T'.orient = T.orient := by
        cases ho' : T'.orient <;> cases ho : T.orient
        · rfl
        · exfalso
          have hy := congrArg Prod.snd heq_pt
          rw [segPoint_of_horiz sh ho', segPoint_of_vert sh ho] at hy
          exact hperp_absurd sh.yOriginNat T'.linePos.val T.segPos.val hy
        · exfalso
          have hx := congrArg Prod.fst heq_pt
          rw [segPoint_of_vert sh ho', segPoint_of_horiz sh ho] at hx
          exact hperp_absurd sh.xOriginNat T'.linePos.val T.segPos.val hx
        · rfl
      have hlp : T'.linePos = T.linePos := by
        apply Fin.ext
        have hcoord : ∀ (orig : ℕ),
            (((orig + T'.linePos.val * P.sideLen (i + 1) : ℕ) : ZMod P.L) =
              ((orig + T.linePos.val * P.sideLen (i + 1) : ℕ) : ZMod P.L)) →
            T'.linePos.val = T.linePos.val := by
          intro orig h
          have hsub : ((T'.linePos.val * P.sideLen (i + 1) : ℕ) : ZMod P.L) =
              ((T.linePos.val * P.sideLen (i + 1) : ℕ) : ZMod P.L) := by
            push_cast at h ⊢; exact add_left_cancel h
          have hlt1 : T'.linePos.val * P.sideLen (i + 1) < P.L := by
            rw [← hmul_L]; exact Nat.mul_lt_mul_of_pos_right T'.linePos.isLt (P.sideLen_pos _)
          have hlt2 : T.linePos.val * P.sideLen (i + 1) < P.L := by
            rw [← hmul_L]; exact Nat.mul_lt_mul_of_pos_right T.linePos.isLt (P.sideLen_pos _)
          have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hsub
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
          exact Nat.eq_of_mul_eq_mul_right (P.sideLen_pos _) hmod
        cases ho1 : T'.orient
        · have hy := congrArg Prod.snd heq_pt
          rw [segPoint_of_horiz sh ho1, segPoint_of_horiz sh (ho.symm.trans ho1)] at hy
          exact hcoord sh.yOriginNat hy
        · have hx := congrArg Prod.fst heq_pt
          rw [segPoint_of_vert sh ho1, segPoint_of_vert sh (ho.symm.trans ho1)] at hx
          exact hcoord sh.xOriginNat hx
      have hsp : T'.segPos = T.segPos := by
        apply Fin.ext
        have hcoord : ∀ (orig : ℕ),
            (((orig + T'.segPos.val * P.sideLen (i + 1) + t' : ℕ) : ZMod P.L) =
              ((orig + T.segPos.val * P.sideLen (i + 1) + t : ℕ) : ZMod P.L)) →
            T'.segPos.val = T.segPos.val := by
          intro orig h
          have hsub : ((T'.segPos.val * P.sideLen (i + 1) + t' : ℕ) : ZMod P.L) =
              ((T.segPos.val * P.sideLen (i + 1) + t : ℕ) : ZMod P.L) := by
            push_cast at h ⊢; linear_combination h
          have ht'_lt : t' < P.sideLen (i + 1) := by
            by_contra hge
            have ht'_eq : t' = P.sideLen (i + 1) := by omega
            rw [ht'_eq] at h
            exact hperp_absurd orig (T'.segPos.val + 1) T.segPos.val
              (by simpa [add_mul, Nat.add_assoc] using h)
          have hmul_L' : 2 ^ (i + 1) * P.sideLen (i + 1) = P.L := hmul_L
          have hlt1 : T'.segPos.val * P.sideLen (i + 1) + t' < P.L := by
            rw [← hmul_L']
            have h1 : (T'.segPos.val + 1) * P.sideLen (i + 1) ≤ 2 ^ (i + 1) * P.sideLen (i + 1) :=
              Nat.mul_le_mul_right _ T'.segPos.isLt
            have h2 : (T'.segPos.val + 1) * P.sideLen (i + 1) =
                T'.segPos.val * P.sideLen (i + 1) + P.sideLen (i + 1) := by ring
            omega
          have hlt2 : T.segPos.val * P.sideLen (i + 1) + t < P.L := by
            rw [← hmul_L']
            have h1 : (T.segPos.val + 1) * P.sideLen (i + 1) ≤ 2 ^ (i + 1) * P.sideLen (i + 1) :=
              Nat.mul_le_mul_right _ T.segPos.isLt
            have h2 : (T.segPos.val + 1) * P.sideLen (i + 1) =
                T.segPos.val * P.sideLen (i + 1) + P.sideLen (i + 1) := by ring
            omega
          have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hsub
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
          have hdiv := congrArg (· / P.sideLen (i + 1)) hmod
          have hspos := P.sideLen_pos (i + 1)
          rw [mul_comm T'.segPos.val, mul_comm T.segPos.val,
            Nat.mul_add_div hspos, Nat.mul_add_div hspos,
            Nat.div_eq_of_lt ht'_lt, Nat.div_eq_of_lt (by omega), add_zero, add_zero] at hdiv
          exact hdiv
        cases ho1 : T'.orient
        · have hx := congrArg Prod.fst heq_pt
          rw [segPoint_of_horiz sh ho1, segPoint_of_horiz sh (ho.symm.trans ho1)] at hx
          exact hcoord sh.xOriginNat hx
        · have hy := congrArg Prod.snd heq_pt
          rw [segPoint_of_vert sh ho1, segPoint_of_vert sh (ho.symm.trans ho1)] at hy
          exact hcoord sh.yOriginNat hy
      exact Segment.ext ho hlp hsp
    exact ⟨k, t', ht', hpo', hT_eq ▸ hpt'⟩

/-- **Characterization of `IsRLight` via segment interiors** (since endpoints `{0, sideLen l}` are
always portals): `e` is `r`-light iff on every segment interior `T^\circ`, `supp e ∩ T^\circ ⊆ P_T`
and `|supp e ∩ T^\circ| ≤ r`. -/
theorem isRLight_iff_interior (P : PortalSpec) (sh : Shift P.toGridSpec) (e : PauliError P.L P.q) :
    P.IsRLight sh e ↔
      ∀ (l : ℕ), 1 ≤ l → l ≤ P.i₀ → ∀ (T : Segment P.toGridSpec l),
        errorSupport e ∩ siteQubits P.q (segInterior sh T) ⊆ P.segPortals sh T ∧
        (errorSupport e ∩ siteQubits P.q (segInterior sh T)).card ≤ P.r := by
  constructor
  · intro h l hl1 hl2 T
    obtain ⟨hP, hC⟩ := h l hl1 hl2 T
    exact ⟨(Finset.inter_subset_inter_left fun ⟨v, b⟩ hv ↦
      (mem_siteQubits (q := P.q)).mpr
        (segInterior_subset_segSites sh T ((mem_siteQubits (q := P.q)).mp hv))).trans hP, hC⟩
  · intro h l hl1 hl2 T
    obtain ⟨hP, hC⟩ := h l hl1 hl2 T
    refine ⟨?_, hC⟩
    intro ⟨v, b⟩ hv
    rw [Finset.mem_inter] at hv
    by_cases hvInt : v ∈ segInterior sh T
    · exact hP (Finset.mem_inter.mpr ⟨hv.1, (mem_siteQubits (q := P.q)).mpr hvInt⟩)
    · obtain ⟨t, ht, rfl⟩ := (mem_segSites sh T).mp ((mem_siteQubits (q := P.q)).mp hv.2)
      have ht_end : t = 0 ∨ t = P.sideLen l := by
        by_contra hnot; push Not at hnot
        exact hvInt ((mem_segInterior sh T).mpr ⟨t, by omega, by omega, rfl⟩)
      exact (PortalSpec.mem_segPortals P sh T).mpr
        ((P.mem_segPortalSites sh T).mpr
          ⟨t, ht, ⟨ht, by rcases ht_end with rfl | rfl <;> omega⟩, rfl⟩)

/-- **Gluing lemma for `IsRLight` (`main.tex:290-292`)**: if `f⁺` is `r`-light on `subPortals`
and each `e_j` (`j : Fin 4`) is `r`-light on `siteQubits q (squareInterior sh (subsquares S j))`,
then `f⁺ + ∑ j, e_j` is `r`-light! -/
theorem isRLight_gluing (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ} (hi : i < P.i₀)
    (S : Square P.toGridSpec i) {fPlus : PauliError P.L P.q}
    (hfL : P.IsRLight sh fPlus) (hfSupp : errorSupport fPlus ⊆ subPortals P sh S)
    {ej : Fin 4 → PauliError P.L P.q}
    (hejL : ∀ j, P.IsRLight sh (ej j))
    (hejSupp : ∀ j, errorSupport (ej j) ⊆ siteQubits P.q (squareInterior sh (subsquares S j))) :
    P.IsRLight sh (fPlus + ∑ j : Fin 4, ej j) := by
  rw [isRLight_iff_interior]
  have hsucc : i + 1 ≠ 0 := Nat.succ_ne_zero i
  have hf_sub_bd : errorSupport fPlus ⊆ siteQubits P.q (subBoundary sh S) :=
    hfSupp.trans fun ⟨v, b⟩ hv ↦ by
      simp only [subPortals, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
      obtain ⟨j, hj⟩ := hv
      rw [mem_siteQubits]
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        P.squarePortalSites_subset_boundary sh (subsquares S j)
          ((mem_siteQubits (q := P.q)).mp hj)⟩
  intro l hl1 hl2 T
  -- Case split on whether `segInterior sh T` intersects `squareInterior sh (subsquares S j)` for
  -- some `j : Fin 4`.
  by_cases hex : ∃ j : Fin 4, ∃ v ∈ segInterior sh T, v ∈ squareInterior sh (subsquares S j)
  · obtain ⟨j₀, v₀, hv0T, hv0Int⟩ := hex
    -- Prove `segInterior sh T ⊆ squareInterior sh (subsquares S j₀)`!
    -- First, `i + 1 < l` (a segment of level `≤ i + 1` has line coordinate a multiple of
    -- `sideLen (i + 1)` and can never hit `squareInterior sh (subsquares S j₀)`).
    have hl_gt : i + 1 < l := by
      by_contra hle
      push Not at hle
      obtain ⟨r, hr⟩ := P.sideLen_dvd_sideLen hle hi
      obtain ⟨dx, hdx1, hdx2, dy, hdy1, hdy2, hv0Eq⟩ :=
        (mem_squareInterior_of_ne_zero sh hsucc _).mp hv0Int
      obtain ⟨t, _, _, hv0Pt⟩ := (mem_segInterior sh T).mp hv0T
      have heq := hv0Pt.trans hv0Eq
      have hdvdL : (P.sideLen (i + 1) : ℤ) ∣ (P.L : ℤ) := Int.ofNat_dvd.mpr (P.sideLen_dvd_L hi)
      have hobs : ∀ (orig u₁ u₂ d : ℕ), 0 < d → d < P.sideLen (i + 1) →
          (((orig + u₁ * P.sideLen l : ℕ) : ZMod P.L) =
            ((orig + u₂ * P.sideLen (i + 1) : ℕ) : ZMod P.L) + (d : ZMod P.L)) → False := by
        intro orig u₁ u₂ d hd1 hd2 h
        have hZ : (P.L : ℤ) ∣ (((orig + u₁ * P.sideLen l : ℕ) : ℤ) -
            ((orig + u₂ * P.sideLen (i + 1) + d : ℕ) : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast at h ⊢; exact sub_eq_zero.mpr h
        have h1 : (P.sideLen (i + 1) : ℤ) ∣ ((u₁ * P.sideLen l : ℕ) : ℤ) -
            ((u₂ * P.sideLen (i + 1) : ℕ) : ℤ) - (d : ℤ) := by
          convert hdvdL.trans hZ using 1; push_cast; ring
        have h2 : (P.sideLen (i + 1) : ℤ) ∣ ((u₁ * P.sideLen l : ℕ) : ℤ) -
            ((u₂ * P.sideLen (i + 1) : ℕ) : ℤ) := by
          rw [hr]; push_cast
          exact dvd_sub ⟨(u₁ : ℤ) * (r : ℤ), by ring⟩ ⟨(u₂ : ℤ), by ring⟩
        have hdvd : P.sideLen (i + 1) ∣ d := Int.ofNat_dvd.mp (by simpa using dvd_sub h2 h1)
        have := Nat.le_of_dvd hd1 hdvd; omega
      cases ho : T.orient
      · have hy := congrArg Prod.snd heq
        rw [segPoint_of_horiz sh ho, squareOrigin_snd] at hy
        exact hobs sh.yOriginNat T.linePos.val (subsquares S j₀).uy.val dy hdy1 hdy2 hy
      · have hx := congrArg Prod.fst heq
        rw [segPoint_of_vert sh ho, squareOrigin_fst] at hx
        exact hobs sh.xOriginNat T.linePos.val (subsquares S j₀).ux.val dx hdx1 hdx2 hx
    have hT_sub_j0 : segInterior sh T ⊆ squareInterior sh (subsquares S j₀) := by
      -- Since `i + 1 < l`, `sideLen l ∣ sideLen (i + 1)`. Every point `segPoint sh T t`
      -- (`0 < t < sideLen l`) lies in the same `(i + 1)`-cell as `v₀ = segPoint sh T t₀`!
      obtain ⟨r, hr⟩ := P.sideLen_dvd_sideLen (Nat.le_of_lt hl_gt) hl2
      obtain ⟨dx0, hdx0a, hdx0b, dy0, hdy0a, hdy0b, hv0Eq⟩ :=
        (mem_squareInterior_of_ne_zero sh hsucc _).mp hv0Int
      obtain ⟨t0, ht0a, ht0b, hv0Pt⟩ := (mem_segInterior sh T).mp hv0T
      have hmul_sub : ∀ (orig sp u d0 t : ℕ), 0 < t0 → t0 < P.sideLen l →
          0 < t → t < P.sideLen l → 0 < d0 → d0 < P.sideLen (i + 1) →
          (((orig + sp * P.sideLen l + t0 : ℕ) : ZMod P.L) =
            ((orig + u * P.sideLen (i + 1) : ℕ) : ZMod P.L) + (d0 : ZMod P.L)) →
          ∃ d, 0 < d ∧ d < P.sideLen (i + 1) ∧
            ((orig + sp * P.sideLen l + t : ℕ) : ZMod P.L) =
              ((orig + u * P.sideLen (i + 1) : ℕ) : ZMod P.L) + (d : ZMod P.L) := by
        intro orig sp u d0 t _ ht0b ht1 ht2 hd0a hd0b heq
        have hrem : d0 % P.sideLen l = t0 := by
          have hZ : (P.L : ℤ) ∣ (((orig + sp * P.sideLen l + t0 : ℕ) : ℤ) -
              ((orig + u * P.sideLen (i + 1) + d0 : ℕ) : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast at heq ⊢; exact sub_eq_zero.mpr heq
          have hsl : (P.sideLen l : ℤ) ∣ (P.L : ℤ) := Int.ofNat_dvd.mpr (P.sideLen_dvd_L hl2)
          have h1 : (P.sideLen l : ℤ) ∣ ((sp * P.sideLen l : ℕ) : ℤ) + (t0 : ℤ) -
              ((u * P.sideLen (i + 1) : ℕ) : ℤ) - (d0 : ℤ) := by
            convert hsl.trans hZ using 1; push_cast; ring
          have h2 : (P.sideLen l : ℤ) ∣ ((sp * P.sideLen l : ℕ) : ℤ) -
              ((u * P.sideLen (i + 1) : ℕ) : ℤ) := by
            rw [hr]; push_cast
            exact dvd_sub ⟨(sp : ℤ), by ring⟩ ⟨(u : ℤ) * (r : ℤ), by ring⟩
          have hd : (P.sideLen l : ℤ) ∣ ((t0 : ℤ) - (d0 : ℤ)) := by
            convert dvd_sub h1 h2 using 1; ring
          have hmodEq : d0 ≡ t0 [MOD P.sideLen l] := by
            rw [← Int.natCast_modEq_iff]
            exact (Int.modEq_iff_dvd.mpr hd)
          rw [Nat.ModEq, Nat.mod_eq_of_lt ht0b] at hmodEq
          exact hmodEq
        have hbase_le : d0 / P.sideLen l * P.sideLen l + P.sideLen l ≤ P.sideLen (i + 1) := by
          rw [hr]
          have hq_lt : d0 / P.sideLen l < r := by
            rw [Nat.div_lt_iff_lt_mul (P.sideLen_pos l), mul_comm, ← hr]; exact hd0b
          calc d0 / P.sideLen l * P.sideLen l + P.sideLen l
              = (d0 / P.sideLen l + 1) * P.sideLen l := by ring
            _ ≤ r * P.sideLen l := Nat.mul_le_mul_right _ hq_lt
            _ = P.sideLen l * r := mul_comm _ _
        refine ⟨d0 / P.sideLen l * P.sideLen l + t, by omega, by omega, ?_⟩
        have hd0_eq : d0 = d0 / P.sideLen l * P.sideLen l + t0 := by
          rw [← hrem, mul_comm]; exact (Nat.div_add_mod d0 (P.sideLen l)).symm
        have hshift : ((orig + sp * P.sideLen l + t : ℕ) : ZMod P.L) =
            ((orig + sp * P.sideLen l + t0 : ℕ) : ZMod P.L) + (t : ZMod P.L) - (t0 : ZMod P.L) := by
          push_cast; ring
        have hd0_cast : (d0 : ZMod P.L) =
            ((d0 / P.sideLen l * P.sideLen l + t0 : ℕ) : ZMod P.L) := congrArg Nat.cast hd0_eq
        rw [hshift, heq, hd0_cast]; push_cast; ring
      intro v hv
      obtain ⟨t, ht1, ht2, rfl⟩ := (mem_segInterior sh T).mp hv
      rw [mem_squareInterior_of_ne_zero sh hsucc _]
      have heq0 := hv0Pt.trans hv0Eq
      cases ho : T.orient
      · have hx0 := congrArg Prod.fst heq0
        have hy0 := congrArg Prod.snd heq0
        rw [segPoint_of_horiz sh ho, squareOrigin_fst] at hx0
        rw [segPoint_of_horiz sh ho, squareOrigin_snd] at hy0
        obtain ⟨dx, hdx1, hdx2, hxeq⟩ :=
          hmul_sub sh.xOriginNat T.segPos.val (subsquares S j₀).ux.val dx0 t ht0a ht0b ht1 ht2
            hdx0a hdx0b hx0
        refine ⟨dx, hdx1, hdx2, dy0, hdy0a, hdy0b, ?_⟩
        rw [segPoint_of_horiz sh ho, squareOrigin_fst, squareOrigin_snd]
        exact Prod.ext hxeq hy0
      · have hx0 := congrArg Prod.fst heq0
        have hy0 := congrArg Prod.snd heq0
        rw [segPoint_of_vert sh ho, squareOrigin_fst] at hx0
        rw [segPoint_of_vert sh ho, squareOrigin_snd] at hy0
        obtain ⟨dy, hdy1, hdy2, hyeq⟩ :=
          hmul_sub sh.yOriginNat T.segPos.val (subsquares S j₀).uy.val dy0 t ht0a ht0b ht1 ht2
            hdy0a hdy0b hy0
        refine ⟨dx0, hdx0a, hdx0b, dy, hdy1, hdy2, ?_⟩
        rw [segPoint_of_vert sh ho, squareOrigin_fst, squareOrigin_snd]
        exact Prod.ext hx0 hyeq
    -- On `segInterior sh T ⊆ squareInterior sh (subsquares S j₀)`, `fPlus` and `ej j` (`j ≠ j₀`)
    -- ALL VANISH! So `fPlus + ∑ j, ej j` agrees identically with `ej j₀` on `segInterior sh T`!
    have hprops := squareInterior_subsquares_props sh hi S
    have heq_on_T : errorSupport (fPlus + ∑ j : Fin 4, ej j) ∩ siteQubits P.q (segInterior sh T) =
        errorSupport (ej j₀) ∩ siteQubits P.q (segInterior sh T) := by
      ext ⟨v, b⟩
      simp only [Finset.mem_inter, mem_errorSupport, Pi.add_apply, Finset.sum_apply]
      refine and_congr_left fun hvInt ↦ ?_
      have hv0 : v ∈ squareInterior sh (subsquares S j₀) :=
        hT_sub_j0 ((mem_siteQubits (q := P.q)).mp hvInt)
      have hf0 : fPlus (v, b) = 0 := by
        by_contra hne
        have hvBd := (mem_siteQubits (q := P.q)).mp (hf_sub_bd ((mem_errorSupport).mpr hne))
        exact Finset.disjoint_left.mp (hprops.2.2.1 j₀) hv0 hvBd
      have hsum : (∑ j : Fin 4, ej j (v, b)) = ej j₀ (v, b) := by
        refine Finset.sum_eq_single j₀ (fun j _ hne ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
        by_contra hne0
        have hvj := (mem_siteQubits (q := P.q)).mp (hejSupp j ((mem_errorSupport).mpr hne0))
        exact Finset.disjoint_left.mp (hprops.2.1 j₀ j hne.symm) hv0 hvj
      rw [hf0, zero_add, hsum]
    rw [heq_on_T]
    exact (isRLight_iff_interior P sh (ej j₀)).mp (hejL j₀) l hl1 hl2 T
  · -- `segInterior sh T` is disjoint from ALL four `squareInterior sh (subsquares S j)`!
    -- So every `ej j` vanishes on `segInterior sh T`, and `fPlus + ∑ j, ej j` agrees with `fPlus`!
    push Not at hex
    have heq_on_T : errorSupport (fPlus + ∑ j : Fin 4, ej j) ∩ siteQubits P.q (segInterior sh T) =
        errorSupport fPlus ∩ siteQubits P.q (segInterior sh T) := by
      ext ⟨v, b⟩
      simp only [Finset.mem_inter, mem_errorSupport, Pi.add_apply, Finset.sum_apply]
      refine and_congr_left fun hvInt ↦ ?_
      have hvT := (mem_siteQubits (q := P.q)).mp hvInt
      have hsum0 : (∑ j : Fin 4, ej j (v, b)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_contra hne0
        have hvj := (mem_siteQubits (q := P.q)).mp (hejSupp j ((mem_errorSupport).mpr hne0))
        exact hex j v hvT hvj
      rw [hsum0, add_zero]
    rw [heq_on_T]
    exact (isRLight_iff_interior P sh fPlus).mp hfL l hl1 hl2 T


end Papers.arxiv_2606_18145
