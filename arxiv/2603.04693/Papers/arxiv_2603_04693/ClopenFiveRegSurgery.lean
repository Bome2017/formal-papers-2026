module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.ClopenFiveRegOffset

import Mathlib.Tactic.Linarith

/-!
# Orbit-Level Asymmetric Notch Surgery and Invariance

This module formalizes the orbit-level asymmetric notch surgery `surgeryPiece`, its partition
coherence, nondegeneracy, and invariance under shifts and finite-window agreement for Section 7
of Su Gao and Steve Jackson, *On regulated partitions* (`arXiv:2603.04693v1`).
All results hold under standard Lean axioms.

## Main declarations

- Orbit-level surgery construction, coherence, nondegeneracy, and invariance:
  `Papers.arxiv_2603_04693.surgeryPiece`,
  `Papers.arxiv_2603_04693.mem_surgeryPiece_self`,
  `Papers.arxiv_2603_04693.surgeryPiece_eq_notchBox`,
  `Papers.arxiv_2603_04693.surgeryPiece_coherence`,
  `Papers.arxiv_2603_04693.surgeryPiece_sideLen_ge_one`,
  `Papers.arxiv_2603_04693.surgeryPiece_shift`,
  `Papers.arxiv_2603_04693.surgeryPiece_zero_congr`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 7: orbit-level notch surgery construction, coherence, nondegeneracy,
  and invariance for Theorem `\label{thm:3dim5reg}`.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set
open Combinatorics.Grid (GenIntRect)
open Descriptive (addFreePart intVecSupNorm intVecSupDist supBallFinset)

/-! ### 1. Orbit-Level Asymmetric Notch Surgery -/

section OrbitSurgery

lemma notchBox_interior_bd_eq {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {sz : Bool} {v : Fin 3 → ℤ} (hv : v ∈ partnersOf d R sz) (c : Fin 3)
    {t : ℤ} (ht : t = (notchBox d v).lower c ∨ t = (notchBox d v).upper c + 1)
    (hint : R.lower c < t ∧ t ≤ R.upper c) :
    ∃ s : Bool, t = v c + if s then (d.trDelta v : ℤ) else -(d.trDelta v : ℤ) := by
  obtain ⟨htr, hpeq⟩ := (mem_partnersOf_iff d).mp hv
  have hps := partner_spec d htr sz; rw [hpeq] at hps
  have hc1 : d.trAxis v ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom v htr).1
  have h12 := (otherHoriz_ne_self hc1).symm; have h23 := otherHoriz_ne_two (d.trAxis v)
  rw [notchBox_lower_of_isTr d htr, notchBox_upper_of_isTr d htr] at ht
  rcases fin3_cases_horiz hc1 c with rfl | rfl | rfl
  · simp only [↓reduceIte] at ht
    rcases ht with rfl | rfl
    · exact ⟨false, by simp; omega⟩
    · exact ⟨true, by simp⟩
  · simp only [h12.symm, h23, ↓reduceIte] at ht; have hf := hps.2.2.1
    cases hs : d.trSide v <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at ht hf
    · rcases ht with rfl | rfl
      · exact ⟨false, by simp; omega⟩
      · omega
    · rcases ht with rfl | rfl
      · omega
      · exact ⟨true, by simp⟩
  · simp only [hc1.symm, ↓reduceIte] at ht
    rcases ht with rfl | rfl
    · exact ⟨false, by simp; omega⟩
    · exact ⟨true, by simp⟩

lemma notchBox_horiz_subset_partner {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {sz : Bool} {v : Fin 3 → ℤ} (hv : v ∈ partnersOf d R sz) (c : Fin 3)
    (hc : c ≠ 2) : R.lower c ≤ (notchBox d v).lower c ∧ (notchBox d v).upper c ≤ R.upper c := by
  obtain ⟨htr, hpeq⟩ := (mem_partnersOf_iff d).mp hv
  have hps := partner_spec d htr sz; rw [hpeq] at hps
  have hc1 : d.trAxis v ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom v htr).1
  have h12 := (otherHoriz_ne_self hc1).symm; have h23 := otherHoriz_ne_two (d.trAxis v)
  have hδ := d.delta_bounds v htr; have hB := d.hB; have hside := d.side_z_ge hps.1 c
  rw [notchBox_lower_of_isTr d htr, notchBox_upper_of_isTr d htr]
  rcases fin3_cases_horiz hc1 c with rfl | rfl | rfl
  · simp only [↓reduceIte]; have := hps.2.2.2.1; have := hps.2.2.2.2; omega
  · simp only [h12.symm, h23, ↓reduceIte]; have hf := hps.2.2.1
    cases hs : d.trSide v <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hf ⊢ <;> omega
  · exact absurd rfl hc

/-- Finite set of vertical (`z`-coordinate) cut planes induced inside `R` by the notch boxes of
its bottom and top troublesome partner vertices. -/
noncomputable def zCutsOf {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) : Finset ℤ := by
  classical
  exact ((partnersOf d R true).image fun v ↦ v 2 + (d.trDelta v : ℤ)) ∪
    ((partnersOf d R false).image fun v ↦ v 2 - (d.trDelta v : ℤ))

@[simp] lemma mem_zCutsOf_iff {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {z : ℤ} :
    z ∈ zCutsOf d R ↔
      (∃ v ∈ partnersOf d R true, v 2 + (d.trDelta v : ℤ) = z) ∨
      (∃ v ∈ partnersOf d R false, v 2 - (d.trDelta v : ℤ) = z) := by
  classical
  simp [zCutsOf]

/-- Bottom-partner troublesome vertices of `R` whose notch box reaches height `z`. -/
noncomputable def actBotOf {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (z : ℤ) : Finset (Fin 3 → ℤ) := by
  classical
  exact (partnersOf d R true).filter fun v ↦ z < v 2 + (d.trDelta v : ℤ)

@[simp] lemma mem_actBotOf_iff {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {z : ℤ} {v : Fin 3 → ℤ} :
    v ∈ actBotOf d R z ↔ v ∈ partnersOf d R true ∧ z < v 2 + (d.trDelta v : ℤ) := by
  classical
  simp [actBotOf]

/-- Top-partner troublesome vertices of `R` whose notch box reaches height `z`. -/
noncomputable def actTopOf {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (z : ℤ) : Finset (Fin 3 → ℤ) := by
  classical
  exact (partnersOf d R false).filter fun v ↦ v 2 - (d.trDelta v : ℤ) ≤ z

@[simp] lemma mem_actTopOf_iff {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {z : ℤ} {v : Fin 3 → ℤ} :
    v ∈ actTopOf d R z ↔ v ∈ partnersOf d R false ∧ v 2 - (d.trDelta v : ℤ) ≤ z := by
  classical
  simp [actTopOf]

lemma actBot_actTop_not_both {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} (hR : R ∈ d.P) {z : ℤ} :
    ¬ ((actBotOf d R z).Nonempty ∧ (actTopOf d R z).Nonempty) := by
  classical
  rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
  obtain ⟨hp1, hz1⟩ := Finset.mem_filter.mp hv₁; obtain ⟨hp2, hz2⟩ := Finset.mem_filter.mp hv₂
  obtain ⟨htr1, hpeq1⟩ := (mem_partnersOf_iff d).mp hp1
  obtain ⟨htr2, hpeq2⟩ := (mem_partnersOf_iff d).mp hp2
  have hps1 := partner_spec d htr1 true; rw [hpeq1] at hps1
  have hps2 := partner_spec d htr2 false; rw [hpeq2] at hps2
  have hδ1 := d.delta_bounds v₁ htr1; have hδ2 := d.delta_bounds v₂ htr2
  have hside := d.side_z_ge hR 2; have hB := d.hB
  simp only [↓reduceIte, Bool.false_eq_true] at hps1 hps2; omega

/-- Active horizontal cutting regime `(A, p)` at height `z` inside `R`, choosing primary cut
axis `1` for active bottom partners and `0` for active top partners. -/
noncomputable def regimeAt {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (z : ℤ) : Option (Finset (Fin 3 → ℤ) × Fin 3) := by
  classical
  exact if (actBotOf d R z).Nonempty then some (actBotOf d R z, 1)
    else if (actTopOf d R z).Nonempty then some (actTopOf d R z, 0)
    else none

lemma regimeAt_eq_some_iff {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {z : ℤ} {A : Finset (Fin 3 → ℤ)} {p : Fin 3} :
    regimeAt d R z = some (A, p) ↔
      ((actBotOf d R z).Nonempty ∧ A = actBotOf d R z ∧ p = 1) ∨
      (¬ (actBotOf d R z).Nonempty ∧ (actTopOf d R z).Nonempty ∧
        A = actTopOf d R z ∧ p = 0) := by
  classical
  dsimp only [regimeAt]
  split_ifs with hB hT
  · simp [hB, eq_comm]
  · simp [hB, hT, eq_comm]
  · simp [hB, hT]

lemma regimeAt_congr {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R₁ R₂ : GenIntRect 3} {z₁ z₂ : ℤ}
    (hb : actBotOf d R₁ z₁ = actBotOf d R₂ z₂)
    (ht : actTopOf d R₁ z₁ = actTopOf d R₂ z₂) :
    regimeAt d R₁ z₁ = regimeAt d R₂ z₂ := by
  classical
  dsimp only [regimeAt]; rw [hb, ht]

lemma regimeAt_spec {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {z : ℤ} {A : Finset (Fin 3 → ℤ)} {p : Fin 3}
    (hreg : regimeAt d R z = some (A, p)) :
    p ≠ 2 ∧ ∃ sz : Bool, ∀ v ∈ A, v ∈ partnersOf d R sz ∧
      (R.lower 2 ≤ z → z ≤ R.upper 2 →
        (notchBox d v).lower 2 ≤ z ∧ z ≤ (notchBox d v).upper 2) := by
  classical
  dsimp only [regimeAt] at hreg; split_ifs at hreg with hB hT
  · cases hreg
    refine ⟨by decide, true, fun v hv ↦ ⟨(Finset.mem_filter.mp hv).1, fun hz1 _ ↦ ?_⟩⟩
    obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hv
    have htr := ((mem_partnersOf_iff d).mp hp).1
    have hps := (partner_spec d htr true).2.1; rw [((mem_partnersOf_iff d).mp hp).2] at hps
    have hc1 : d.trAxis v ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom v htr).1
    have hδ := (d.delta_bounds v htr).1
    rw [notchBox_lower_of_isTr d htr, notchBox_upper_of_isTr d htr]
    simp only [hc1.symm, ↓reduceIte] at hps ⊢; omega
  · cases hreg
    refine ⟨by decide, false, fun v hv ↦ ⟨(Finset.mem_filter.mp hv).1, fun _ hz2 ↦ ?_⟩⟩
    obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hv
    have htr := ((mem_partnersOf_iff d).mp hp).1
    have hps := (partner_spec d htr false).2.1; rw [((mem_partnersOf_iff d).mp hp).2] at hps
    have hc1 : d.trAxis v ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom v htr).1
    have hδ := (d.delta_bounds v htr).1
    rw [notchBox_lower_of_isTr d htr, notchBox_upper_of_isTr d htr]
    simp only [hc1.symm, Bool.false_eq_true, ↓reduceIte] at hps ⊢; omega

private lemma regimeAt_eq_of_mem_zSlab {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {z z' : ℤ} (hz : R.lower 2 ≤ z ∧ z ≤ R.upper 2)
    (hz1 : cutLo (R.lower 2) (zCutsOf d R) z ≤ z')
    (hz2 : z' ≤ cutHi (R.upper 2) (zCutsOf d R) z) :
    regimeAt d R z' = regimeAt d R z := by
  classical
  have hab : actBotOf d R z' = actBotOf d R z := by
    ext v; simp only [actBotOf, Finset.mem_filter]; refine and_congr_right fun hv ↦ ?_
    have hc : v 2 + (d.trDelta v : ℤ) ∈ zCutsOf d R :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    rcases cutLo_cutHi_no_cut_between (lo := R.lower 2) (hi := R.upper 2) (t := z) hc with h | h
    · have := cutLo_le_self (cuts := zCutsOf d R) hz.1; omega
    · have := self_le_cutHi (cuts := zCutsOf d R) hz.2; omega
  have hat : actTopOf d R z' = actTopOf d R z := by
    ext v; simp only [actTopOf, Finset.mem_filter]; refine and_congr_right fun hv ↦ ?_
    have hc : v 2 - (d.trDelta v : ℤ) ∈ zCutsOf d R :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    rcases cutLo_cutHi_no_cut_between (lo := R.lower 2) (hi := R.upper 2) (t := z) hc with h | h
    · have := cutLo_le_self (cuts := zCutsOf d R) hz.1; omega
    · have := self_le_cutHi (cuts := zCutsOf d R) hz.2; omega
  dsimp only [regimeAt]; rw [hab, hat]

/-- Interior coordinate cut values along axis `p` inside `R` induced by the notch boxes of
vertices in `A`. -/
noncomputable def axisCutsOf {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (A : Finset (Fin 3 → ℤ)) (p : Fin 3) : Finset ℤ := by
  classical
  exact (A.biUnion fun v ↦ {(notchBox d v).lower p, (notchBox d v).upper p + 1}).filter
    fun t ↦ R.lower p < t ∧ t ≤ R.upper p

@[simp] lemma mem_axisCutsOf_iff {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {A : Finset (Fin 3 → ℤ)} {p : Fin 3} {t : ℤ} :
    t ∈ axisCutsOf d R A p ↔
      (∃ v ∈ A, t = (notchBox d v).lower p ∨ t = (notchBox d v).upper p + 1) ∧
      R.lower p < t ∧ t ≤ R.upper p := by
  classical
  simp [axisCutsOf]

/-- Lower and upper coordinate bounds `(lo, hi)` of the $2$-dimensional strip decomposition of
`R` at point `w` along horizontal axis `c` under primary cut axis `primary`. -/
noncomputable def cut2DCoord {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (A : Finset (Fin 3 → ℤ)) (primary c : Fin 3) (w : Fin 3 → ℤ) : ℤ × ℤ := by
  classical
  exact if c = primary then
    (cutLo (R.lower primary) (axisCutsOf d R A primary) (w primary),
     cutHi (R.upper primary) (axisCutsOf d R A primary) (w primary))
  else
    let stripA := A.filter fun v ↦
      (notchBox d v).lower primary ≤ w primary ∧ w primary ≤ (notchBox d v).upper primary
    (cutLo (R.lower c) (axisCutsOf d R stripA c) (w c),
     cutHi (R.upper c) (axisCutsOf d R stripA c) (w c))

lemma cut2DCoord_self {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (A : Finset (Fin 3 → ℤ)) (primary : Fin 3) (w : Fin 3 → ℤ) :
    cut2DCoord d R A primary primary w =
      (cutLo (R.lower primary) (axisCutsOf d R A primary) (w primary),
       cutHi (R.upper primary) (axisCutsOf d R A primary) (w primary)) := by
  classical
  simp [cut2DCoord]

lemma cut2DCoord_of_ne {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (A : Finset (Fin 3 → ℤ)) {primary c : Fin 3} (hc : c ≠ primary)
    (w : Fin 3 → ℤ)
    [DecidablePred fun v ↦
      (notchBox d v).lower primary ≤ w primary ∧ w primary ≤ (notchBox d v).upper primary] :
    cut2DCoord d R A primary c w =
      let stripA := A.filter fun v ↦
        (notchBox d v).lower primary ≤ w primary ∧ w primary ≤ (notchBox d v).upper primary
      (cutLo (R.lower c) (axisCutsOf d R stripA c) (w c),
       cutHi (R.upper c) (axisCutsOf d R stripA c) (w c)) := by
  classical
  simp only [cut2DCoord, hc, ↓reduceIte]
  congr 1 <;> congr 2 <;> ext v <;> simp

private lemma cut2DCoord_bounds {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} (A : Finset (Fin 3 → ℤ)) (primary : Fin 3) {c : Fin 3} {w : Fin 3 → ℤ}
    (hwc : R.lower c ≤ w c ∧ w c ≤ R.upper c) :
    R.lower c ≤ (cut2DCoord d R A primary c w).1 ∧
    (cut2DCoord d R A primary c w).1 ≤ w c ∧
    w c ≤ (cut2DCoord d R A primary c w).2 ∧
    (cut2DCoord d R A primary c w).2 ≤ R.upper c := by
  classical
  dsimp only [cut2DCoord]; split_ifs with h
  · rw [h] at hwc ⊢; exact ⟨le_cutLo, cutLo_le_self hwc.1, self_le_cutHi hwc.2, cutHi_le⟩
  · exact ⟨le_cutLo, cutLo_le_self hwc.1, self_le_cutHi hwc.2, cutHi_le⟩

/-- Coordinate interval `(lo, hi)` of the non-notch slab piece of `R` containing `w` along axis
`c`. -/
noncomputable def slabPair {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (w : Fin 3 → ℤ) (c : Fin 3) : ℤ × ℤ :=
  if c = 2 then (cutLo (R.lower 2) (zCutsOf d R) (w 2), cutHi (R.upper 2) (zCutsOf d R) (w 2))
  else match regimeAt d R (w 2) with
    | some (A, p) => cut2DCoord d R A p c w
    | none => (R.lower c, R.upper c)

lemma slabPair_two {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (w : Fin 3 → ℤ) :
    slabPair d R w 2 =
      (cutLo (R.lower 2) (zCutsOf d R) (w 2), cutHi (R.upper 2) (zCutsOf d R) (w 2)) := by
  simp [slabPair]

lemma slabPair_of_ne_two {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (w : Fin 3 → ℤ) {c : Fin 3} (hc : c ≠ 2) :
    slabPair d R w c =
      match regimeAt d R (w 2) with
      | some (A, p) => cut2DCoord d R A p c w
      | none => (R.lower c, R.upper c) := by
  dsimp only [slabPair]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
  cases regimeAt d R (w 2) <;> rfl

/-- Integer subrectangle of `R` assigned to a point `w ∈ R` outside all partner notch boxes. -/
noncomputable def nonNotchPiece {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (w : Fin 3 → ℤ) (hw : w ∈ R.toSet) : GenIntRect 3 :=
  { lower := fun c ↦ (slabPair d R w c).1
    upper := fun c ↦ (slabPair d R w c).2
    le := fun c ↦ by
      dsimp only [slabPair]; split_ifs with hc2
      · exact (cutLo_le_self (hw 2).1).trans (self_le_cutHi (hw 2).2)
      · cases hreg : regimeAt d R (w 2) with
        | none => exact (hw c).1.trans (hw c).2
        | some ap =>
          have hb := cut2DCoord_bounds d ap.1 ap.2 (hw c); exact hb.2.1.trans hb.2.2.1 }

@[simp] lemma nonNotchPiece_lower {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (w : Fin 3 → ℤ) (hw : w ∈ R.toSet) (c : Fin 3) :
    (nonNotchPiece d R w hw).lower c = (slabPair d R w c).1 := by
  simp [nonNotchPiece]

@[simp] lemma nonNotchPiece_upper {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (w : Fin 3 → ℤ) (hw : w ∈ R.toSet) (c : Fin 3) :
    (nonNotchPiece d R w hw).upper c = (slabPair d R w c).2 := by
  simp [nonNotchPiece]

/-- Final post-surgery $3$-dimensional integer rectangle containing lattice point `w`, returning
the enclosing notch box `L_v` if `w` lies in a partner notch and `nonNotchPiece` otherwise. -/
noncomputable def surgeryPiece {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (w : Fin 3 → ℤ) : GenIntRect 3 := by
  classical
  exact if h : ∃ v ∈ partnersOf d (d.piece w) true ∪ partnersOf d (d.piece w) false,
      w ∈ (notchBox d v).toSet then
    notchBox d h.choose
  else
    nonNotchPiece d (d.piece w) w (d.hpiece w).2

lemma surgeryPiece_of_not_exists_notchBox {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {w : Fin 3 → ℤ}
    (h : ¬ ∃ v ∈ partnersOf d (d.piece w) true ∪ partnersOf d (d.piece w) false,
      w ∈ (notchBox d v).toSet) :
    surgeryPiece d w = nonNotchPiece d (d.piece w) w (d.hpiece w).2 := by
  classical
  dsimp only [surgeryPiece]; simp only [h, ↓reduceDIte]

lemma mem_surgeryPiece_self {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (w : Fin 3 → ℤ) : w ∈ (surgeryPiece d w).toSet := by
  classical
  dsimp only [surgeryPiece]; split_ifs with h
  · exact h.choose_spec.2
  · intro c; dsimp only [nonNotchPiece, slabPair]; split_ifs with hc2
    · rw [hc2]; exact ⟨cutLo_le_self ((d.hpiece w).2 2).1, self_le_cutHi ((d.hpiece w).2 2).2⟩
    · cases regimeAt d (d.piece w) (w 2) with
      | none => exact (d.hpiece w).2 c
      | some ap =>
        have hb := cut2DCoord_bounds d ap.1 ap.2 ((d.hpiece w).2 c); exact ⟨hb.2.1, hb.2.2.1⟩

lemma surgeryPiece_eq_notchBox {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {v w : Fin 3 → ℤ} (hv : d.isTr v) (hw : w ∈ (notchBox d v).toSet) :
    surgeryPiece d w = notchBox d v := by
  classical
  have hpeq := piece_eq_partner_of_mem_notchBox d hv hw
  have hv_in : v ∈ partnersOf d (d.piece w) true ∪ partnersOf d (d.piece w) false := by
    cases h : decide (v 2 ≤ w 2) <;> rw [h] at hpeq
    · exact Finset.mem_union_right _ ((mem_partnersOf_iff d).mpr ⟨hv, hpeq.symm⟩)
    · exact Finset.mem_union_left _ ((mem_partnersOf_iff d).mpr ⟨hv, hpeq.symm⟩)
  have hex : ∃ v' ∈ partnersOf d (d.piece w) true ∪ partnersOf d (d.piece w) false,
      w ∈ (notchBox d v').toSet := ⟨v, hv_in, hw⟩
  dsimp only [surgeryPiece]; simp only [hex, ↓reduceDIte]
  have hch := hex.choose_spec
  have htr' : d.isTr hex.choose := (Finset.mem_union.mp hch.1).elim
    (fun h1 ↦ ((mem_partnersOf_iff d).mp h1).1) (fun h1 ↦ ((mem_partnersOf_iff d).mp h1).1)
  by_contra hne
  exact Set.disjoint_left.mp (notchBox_disjoint d htr' hv fun e ↦ hne (e ▸ rfl)) hch.2 hw

private lemma nonNotchPiece_subset {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {w : Fin 3 → ℤ} (hw : w ∈ R.toSet) :
    (nonNotchPiece d R w hw).toSet ⊆ R.toSet := by
  intro w' hw' c; have hwc := hw' c; dsimp only [nonNotchPiece, slabPair] at hwc
  split_ifs at hwc with hc2
  · rw [hc2] at hwc ⊢; exact ⟨le_cutLo.trans hwc.1, hwc.2.trans cutHi_le⟩
  · cases hreg : regimeAt d R (w 2) with
    | none => simpa only [hreg] using hwc
    | some ap =>
      simp only [hreg] at hwc
      have hb := cut2DCoord_bounds d ap.1 ap.2 (hw c)
      exact ⟨hb.1.trans hwc.1, hwc.2.trans hb.2.2.2⟩

private lemma interval_mem_iff_of_axisCuts {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {A : Finset (Fin 3 → ℤ)} {p : Fin 3} {v : Fin 3 → ℤ}
    (hvA : v ∈ A) (hsub_lo : R.lower p ≤ (notchBox d v).lower p)
    (hsub_hi : (notchBox d v).upper p ≤ R.upper p)
    {t t' : ℤ} (ht : R.lower p ≤ t ∧ t ≤ R.upper p)
    (h1 : cutLo (R.lower p) (axisCutsOf d R A p) t ≤ t')
    (h2 : t' ≤ cutHi (R.upper p) (axisCutsOf d R A p) t) :
    ((notchBox d v).lower p ≤ t' ∧ t' ≤ (notchBox d v).upper p) ↔
      ((notchBox d v).lower p ≤ t ∧ t ≤ (notchBox d v).upper p) := by
  classical
  have ht'_lo : R.lower p ≤ t' := le_cutLo.trans h1
  have ht'_hi : t' ≤ R.upper p := h2.trans cutHi_le
  refine and_congr ?_ ?_
  · by_cases heq : (notchBox d v).lower p = R.lower p
    · rw [heq]; exact ⟨fun _ ↦ ht.1, fun _ ↦ ht'_lo⟩
    · have hcut : (notchBox d v).lower p ∈ axisCutsOf d R A p :=
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hvA, by simp⟩,
          ⟨by omega, ((notchBox d v).le p).trans hsub_hi⟩⟩
      rcases cutLo_cutHi_no_cut_between (lo := R.lower p) (hi := R.upper p) (t := t) hcut with h | h
      · have := cutLo_le_self (cuts := axisCutsOf d R A p) ht.1; omega
      · have := self_le_cutHi (cuts := axisCutsOf d R A p) ht.2; omega
  · by_cases heq : (notchBox d v).upper p = R.upper p
    · rw [heq]; exact ⟨fun _ ↦ ht.2, fun _ ↦ ht'_hi⟩
    · have hcut : (notchBox d v).upper p + 1 ∈ axisCutsOf d R A p :=
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hvA, by simp⟩,
          ⟨by have := (notchBox d v).le p; omega, by omega⟩⟩
      rcases cutLo_cutHi_no_cut_between (lo := R.lower p) (hi := R.upper p) (t := t) hcut with h | h
      · have := cutLo_le_self (cuts := axisCutsOf d R A p) ht.1; omega
      · have := self_le_cutHi (cuts := axisCutsOf d R A p) ht.2; omega

private lemma cut2DCoord_coherence {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {A : Finset (Fin 3 → ℤ)} {p : Fin 3} (hp : p ≠ 2)
    (hsub : ∀ v ∈ A, ∀ c : Fin 3, c ≠ 2 →
      R.lower c ≤ (notchBox d v).lower c ∧ (notchBox d v).upper c ≤ R.upper c)
    {w w' : Fin 3 → ℤ} (hw : w ∈ R.toSet)
    (hmem : ∀ c : Fin 3, c ≠ 2 →
      (cut2DCoord d R A p c w).1 ≤ w' c ∧ w' c ≤ (cut2DCoord d R A p c w).2) :
    (∀ c : Fin 3, c ≠ 2 → cut2DCoord d R A p c w' = cut2DCoord d R A p c w) ∧
    (∀ v ∈ A, (∀ c : Fin 3, c ≠ 2 → (notchBox d v).lower c ≤ w' c ∧ w' c ≤ (notchBox d v).upper c) →
      ∀ c : Fin 3, c ≠ 2 → (notchBox d v).lower c ≤ w c ∧ w c ≤ (notchBox d v).upper c) := by
  classical
  have hp_mem : cutLo (R.lower p) (axisCutsOf d R A p) (w p) ≤ w' p ∧
      w' p ≤ cutHi (R.upper p) (axisCutsOf d R A p) (w p) := by
    have := hmem p hp; dsimp only [cut2DCoord] at this; simpa only [↓reduceIte] using this
  have hstrip : (A.filter fun v ↦ (notchBox d v).lower p ≤ w' p ∧ w' p ≤ (notchBox d v).upper p) =
      (A.filter fun v ↦ (notchBox d v).lower p ≤ w p ∧ w p ≤ (notchBox d v).upper p) := by
    ext v; simp only [Finset.mem_filter]; refine and_congr_right fun hvA ↦ ?_
    exact interval_mem_iff_of_axisCuts d hvA (hsub v hvA p hp).1 (hsub v hvA p hp).2
      (hw p) hp_mem.1 hp_mem.2
  have hsec_ne := otherHoriz_ne_self hp; have hsec_ne2 := otherHoriz_ne_two p
  let stripA := A.filter fun v ↦ (notchBox d v).lower p ≤ w p ∧ w p ≤ (notchBox d v).upper p
  have hs_mem : cutLo (R.lower (otherHoriz p)) (axisCutsOf d R stripA (otherHoriz p))
        (w (otherHoriz p)) ≤ w' (otherHoriz p) ∧
      w' (otherHoriz p) ≤ cutHi (R.upper (otherHoriz p))
        (axisCutsOf d R stripA (otherHoriz p)) (w (otherHoriz p)) := by
    have := hmem (otherHoriz p) hsec_ne2; dsimp only [cut2DCoord] at this
    simpa only [hsec_ne, ↓reduceIte] using this
  refine ⟨fun c hc ↦ ?_, fun v hvA hv' c hc ↦ ?_⟩
  · dsimp only [cut2DCoord]; split_ifs with hcp
    · exact Prod.ext (cutLo_eq_of_mem (hw p).1 hp_mem.1 hp_mem.2)
        (cutHi_eq_of_mem (hw p).2 hp_mem.1 hp_mem.2)
    · have hcs : c = otherHoriz p := by
        rcases fin3_cases_horiz hp c with h1 | h1 | h1
        · exact absurd h1 hcp
        · exact h1
        · exact absurd h1 hc
      rw [hcs]; simp_rw [hstrip]
      exact Prod.ext (cutLo_eq_of_mem (hw _).1 hs_mem.1 hs_mem.2)
        (cutHi_eq_of_mem (hw _).2 hs_mem.1 hs_mem.2)
  · rcases fin3_cases_horiz hp c with hcp | hcs | hc2
    · rw [hcp]; exact (interval_mem_iff_of_axisCuts d hvA (hsub v hvA p hp).1 (hsub v hvA p hp).2
        (hw p) hp_mem.1 hp_mem.2).mp (hv' p hp)
    · rw [hcs]
      have hwp := (interval_mem_iff_of_axisCuts d hvA (hsub v hvA p hp).1 (hsub v hvA p hp).2
        (hw p) hp_mem.1 hp_mem.2).mp (hv' p hp)
      exact (interval_mem_iff_of_axisCuts d (Finset.mem_filter.mpr ⟨hvA, hwp⟩)
        (hsub v hvA _ hsec_ne2).1 (hsub v hvA _ hsec_ne2).2 (hw _) hs_mem.1 hs_mem.2).mp
        (hv' _ hsec_ne2)
    · exact absurd hc2 hc

lemma surgeryPiece_coherence {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {w w' : Fin 3 → ℤ} (hw' : w' ∈ (surgeryPiece d w).toSet) :
    surgeryPiece d w' = surgeryPiece d w := by
  classical
  by_cases h : ∃ v ∈ partnersOf d (d.piece w) true ∪ partnersOf d (d.piece w) false,
      w ∈ (notchBox d v).toSet
  · have htr : d.isTr h.choose := (Finset.mem_union.mp h.choose_spec.1).elim
      (fun h1 ↦ ((mem_partnersOf_iff d).mp h1).1) (fun h1 ↦ ((mem_partnersOf_iff d).mp h1).1)
    have hsp := surgeryPiece_eq_notchBox d htr h.choose_spec.2
    rw [hsp] at hw' ⊢; exact surgeryPiece_eq_notchBox d htr hw'
  · have hsp : surgeryPiece d w = nonNotchPiece d (d.piece w) w (d.hpiece w).2 := by
      dsimp only [surgeryPiece]; simp only [h, ↓reduceDIte]
    rw [hsp] at hw' ⊢
    have hw'R : w' ∈ (d.piece w).toSet := nonNotchPiece_subset d (d.hpiece w).2 hw'
    have hpiece_eq : d.piece w' = d.piece w := d.piece_eq_of_mem (d.hpiece w).1 hw'R
    have hzw' : cutLo ((d.piece w).lower 2) (zCutsOf d (d.piece w)) (w 2) ≤ w' 2 ∧
        w' 2 ≤ cutHi ((d.piece w).upper 2) (zCutsOf d (d.piece w)) (w 2) := by
      have := hw' 2; dsimp only [nonNotchPiece, slabPair] at this
      simpa only [↓reduceIte] using this
    have hreg_eq := regimeAt_eq_of_mem_zSlab d ((d.hpiece w).2 2) hzw'.1 hzw'.2
    have hno' : ¬ ∃ v ∈ partnersOf d (d.piece w') true ∪ partnersOf d (d.piece w') false,
        w' ∈ (notchBox d v).toSet := by
      rw [hpiece_eq]; rintro ⟨v, hvP, hw'v⟩
      have htr : d.isTr v := (Finset.mem_union.mp hvP).elim
        (fun h1 ↦ ((mem_partnersOf_iff d).mp h1).1) (fun h1 ↦ ((mem_partnersOf_iff d).mp h1).1)
      have hc1 : d.trAxis v ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom v htr).1
      have hw'z := hw'v 2; rw [notchBox_lower_of_isTr d htr, notchBox_upper_of_isTr d htr] at hw'z
      simp only [hc1.symm, ↓reduceIte] at hw'z
      have hv_reg : ∃ A p, regimeAt d (d.piece w) (w 2) = some (A, p) ∧ v ∈ A := by
        rw [← hreg_eq]; dsimp only [regimeAt]
        rcases Finset.mem_union.mp hvP with hvB | hvT
        · have hvA : v ∈ actBotOf d (d.piece w) (w' 2) := Finset.mem_filter.mpr ⟨hvB, by omega⟩
          exact ⟨_, 1, by simp [show (actBotOf d (d.piece w) (w' 2)).Nonempty from ⟨v, hvA⟩], hvA⟩
        · have hvA : v ∈ actTopOf d (d.piece w) (w' 2) := Finset.mem_filter.mpr ⟨hvT, by omega⟩
          have hnoB : ¬ (actBotOf d (d.piece w) (w' 2)).Nonempty := fun hB ↦
            actBot_actTop_not_both d (d.hpiece w).1 ⟨hB, ⟨v, hvA⟩⟩
          exact ⟨_, 0, by
            simp [hnoB, show (actTopOf d (d.piece w) (w' 2)).Nonempty from ⟨v, hvA⟩], hvA⟩
      obtain ⟨A, p, hreg, hvA⟩ := hv_reg
      obtain ⟨hp2, _, hAspec⟩ := regimeAt_spec d hreg
      have hcoh := cut2DCoord_coherence d hp2
        (fun u hu c hc ↦ notchBox_horiz_subset_partner d (hAspec u hu).1 c hc)
        (d.hpiece w).2 fun c hc ↦ by
          have := hw' c; dsimp only [nonNotchPiece, slabPair] at this
          simpa only [hc, ↓reduceIte, hreg] using this
      have hwh := hcoh.2 v hvA (fun c _ ↦ hw'v c)
      have hwz := (hAspec v hvA).2 ((d.hpiece w).2 2).1 ((d.hpiece w).2 2).2
      exact h ⟨v, hvP, fun c ↦ if hc2 : c = 2 then hc2 ▸ hwz else hwh c hc2⟩
    have hsp' : surgeryPiece d w' = nonNotchPiece d (d.piece w) w' hw'R := by
      dsimp only [surgeryPiece]; simp only [hno', ↓reduceDIte]
      ext c <;> simp only [nonNotchPiece, hpiece_eq]
    rw [hsp']
    have hpair_eq : ∀ c : Fin 3, slabPair d (d.piece w) w' c = slabPair d (d.piece w) w c :=
        fun c ↦ by
      dsimp only [slabPair]; rw [hreg_eq]; split_ifs with hc2
      · exact Prod.ext (cutLo_eq_of_mem ((d.hpiece w).2 2).1 hzw'.1 hzw'.2)
          (cutHi_eq_of_mem ((d.hpiece w).2 2).2 hzw'.1 hzw'.2)
      · cases hreg : regimeAt d (d.piece w) (w 2) with
        | none => rfl
        | some ap =>
          obtain ⟨hp2, _, hAspec⟩ := regimeAt_spec d hreg
          exact (cut2DCoord_coherence d hp2
            (fun u hu a ha ↦ notchBox_horiz_subset_partner d (hAspec u hu).1 a ha)
            (d.hpiece w).2 fun a ha ↦ by
              have := hw' a; dsimp only [nonNotchPiece, slabPair] at this
              simpa only [ha, ↓reduceIte, hreg] using this).1 c hc2
    ext c
    · exact congr_arg Prod.fst (hpair_eq c)
    · exact congr_arg Prod.snd (hpair_eq c)

lemma surgeryPiece_sideLen_ge_one {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (w : Fin 3 → ℤ) (c : Fin 3) : 1 ≤ (surgeryPiece d w).sideLen c := by
  classical
  set R := d.piece w; have hR : R ∈ d.P := (d.hpiece w).1; have hwR : w ∈ R.toSet := (d.hpiece w).2
  dsimp only [surgeryPiece]; split_ifs with h
  · exact notchBox_sideLen d ((Finset.mem_union.mp h.choose_spec.1).elim
      (fun h1 ↦ ((mem_partnersOf_iff d).mp h1).1) (fun h1 ↦ ((mem_partnersOf_iff d).mp h1).1)) c
  · have hcut_sep : ∀ (ax : Fin 3) (cuts : Finset ℤ),
        (∀ t ∈ cuts, ∃ (v : Fin 3 → ℤ) (sz : Bool) (s : Bool), v ∈ partnersOf d R sz ∧
          t = v ax + if s then (d.trDelta v : ℤ) else -(d.trDelta v : ℤ)) →
        (∀ t ∈ cuts, R.lower ax < t ∧ t ≤ R.upper ax) →
        cutLo (R.lower ax) cuts (w ax) + 1 ≤ cutHi (R.upper ax) cuts (w ax) := by
      intro ax cuts hform hrange
      refine cutLo_lt_cutHi_of_sep (hwR ax).1 (hwR ax).2 (by have := d.side_z_ge hR ax; omega)
        (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ hne ↦ ?_)
      · have hr := hrange t ht; obtain ⟨v, _, s, hvP, rfl⟩ := hform t ht
        have htr := ((mem_partnersOf_iff d).mp hvP).1
        have hd := mem_partnersOf_dist_le d hR hvP hwR
        have h1 := d.sep_old v htr R hR ⟨w, hwR, by omega⟩ ax s (R.lower ax) (Or.inl rfl)
        have h2 := d.sep_old v htr R hR ⟨w, hwR, by omega⟩ ax s (R.upper ax + 1) (Or.inr rfl)
        rw [abs_of_nonneg (by omega)] at h1; rw [abs_sub_comm, abs_of_nonneg (by omega)] at h2
        omega
      · obtain ⟨v₁, _, s₁, hv₁, rfl⟩ := hform t₁ ht₁
        obtain ⟨v₂, _, s₂, hv₂, rfl⟩ := hform t₂ ht₂
        have htr₁ := ((mem_partnersOf_iff d).mp hv₁).1
        have htr₂ := ((mem_partnersOf_iff d).mp hv₂).1
        by_cases heq : v₁ = v₂
        · subst heq; have hδ := (d.delta_bounds v₁ htr₁).1
          cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
          · exact absurd rfl hne
          · rw [abs_sub_comm, abs_of_nonneg (by omega)]; omega
          · rw [abs_of_nonneg (by omega)]; omega
          · exact absurd rfl hne
        · have hd1 := mem_partnersOf_dist_le d hR hv₁ hwR
          have hd2 := mem_partnersOf_dist_le d hR hv₂ hwR
          have htri := intVecSupDist_triangle v₁ w v₂
          rw [Descriptive.intVecSupDist_comm v₁ w] at htri
          exact d.sep_new v₁ v₂ htr₁ htr₂ heq (by omega) ax s₁ s₂
    have haxis : ∀ (ax : Fin 3) (A : Finset (Fin 3 → ℤ)) (sz : Bool),
        (∀ v ∈ A, v ∈ partnersOf d R sz) →
        cutLo (R.lower ax) (axisCutsOf d R A ax) (w ax) + 1 ≤
          cutHi (R.upper ax) (axisCutsOf d R A ax) (w ax) := fun ax A sz hA ↦
      hcut_sep ax (axisCutsOf d R A ax)
        (fun t ht ↦ by
          obtain ⟨ht1, htrng⟩ := Finset.mem_filter.mp ht
          obtain ⟨v, hvA, htv⟩ := Finset.mem_biUnion.mp ht1
          simp only [Finset.mem_insert, Finset.mem_singleton] at htv
          obtain ⟨s, hs⟩ := notchBox_interior_bd_eq d (hA v hvA) ax htv htrng
          exact ⟨v, sz, s, hA v hvA, hs⟩) (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
    have hnat := (nonNotchPiece d R w hwR).natCast_sideLen c
    have hdiff : (1 : ℤ) ≤ (slabPair d R w c).2 - (slabPair d R w c).1 := by
      dsimp only [slabPair]; split_ifs with hc2
      · have hz := hcut_sep 2 (zCutsOf d R)
          (fun t ht ↦ (Finset.mem_union.mp ht).elim
            (fun h1 ↦ by
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1; exact ⟨v, true, true, hv, rfl⟩)
            (fun h1 ↦ by
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1; exact ⟨v, false, false, hv, rfl⟩))
          (fun t ht ↦ by
            have hside := d.side_z_ge hR 2; have hB := d.hB
            rcases Finset.mem_union.mp ht with h1 | h1
            · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨htr, hpeq⟩ := (mem_partnersOf_iff d).mp hv
              have hps := partner_spec d htr true; rw [hpeq] at hps
              have hδ := d.delta_bounds v htr; simp only [↓reduceIte] at hps; omega
            · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨htr, hpeq⟩ := (mem_partnersOf_iff d).mp hv
              have hps := partner_spec d htr false; rw [hpeq] at hps
              have hδ := d.delta_bounds v htr
              simp only [Bool.false_eq_true, ↓reduceIte] at hps; omega)
        omega
      · cases hreg : regimeAt d R (w 2) with
        | none => dsimp only; have := d.side_z_ge hR c; omega
        | some ap =>
          obtain ⟨_, sz, hAspec⟩ := regimeAt_spec d hreg
          dsimp only [cut2DCoord]; split_ifs with hcp
          · have := haxis ap.2 ap.1 sz fun v hv ↦ (hAspec v hv).1; omega
          · have := haxis c (ap.1.filter fun v ↦
              (notchBox d v).lower ap.2 ≤ w ap.2 ∧ w ap.2 ≤ (notchBox d v).upper ap.2) sz
              fun v hv ↦ (hAspec v (Finset.mem_filter.mp hv).1).1
            omega
    have hge : (1 : ℤ) ≤ ((nonNotchPiece d R w hwR).sideLen c : ℤ) := by
      rw [hnat]; exact hdiff
    exact Int.ofNat_le.mp hge

/-! ### 2. Shift-Invariance and Local-Window Congruence of `surgeryPiece` -/

private lemma notchBox_shift {B D_max : ℕ} (d₁ d₂ : OrbitSurgeryData B D_max) (g : Fin 3 → ℤ)
    (h_tr : ∀ v, d₂.isTr v ↔ d₁.isTr (v + g))
    (h_data : ∀ v, d₂.isTr v →
      d₂.trAxis v = d₁.trAxis (v + g) ∧
      d₂.trSide v = d₁.trSide (v + g) ∧
      d₂.trDelta v = d₁.trDelta (v + g))
    {v : Fin 3 → ℤ} (hv : d₂.isTr v) :
    notchBox d₂ v = rectShift (-g) (notchBox d₁ (v + g)) := by
  have hv₁ : d₁.isTr (v + g) := (h_tr v).mp hv
  obtain ⟨hax, hside, hdel⟩ := h_data v hv
  ext c
  · rw [notchBox_lower_of_isTr d₂ hv, rectShift_lower, notchBox_lower_of_isTr d₁ hv₁,
      hax, hside, hdel]
    simp only [Pi.neg_apply, Pi.add_apply]
    split_ifs with h1 h2 h3 <;> simp_all <;> ring
  · rw [notchBox_upper_of_isTr d₂ hv, rectShift_upper, notchBox_upper_of_isTr d₁ hv₁,
      hax, hside, hdel]
    simp only [Pi.neg_apply, Pi.add_apply]
    split_ifs with h1 h2 h3 <;> simp_all <;> ring

private lemma partner_shift {B D_max : ℕ} (d₁ d₂ : OrbitSurgeryData B D_max) (g : Fin 3 → ℤ)
    (h_piece : ∀ w, d₂.piece w = rectShift (-g) (d₁.piece (w + g)))
    (h_data : ∀ v, d₂.isTr v →
      d₂.trAxis v = d₁.trAxis (v + g) ∧
      d₂.trSide v = d₁.trSide (v + g) ∧
      d₂.trDelta v = d₁.trDelta (v + g))
    {v : Fin 3 → ℤ} (hv : d₂.isTr v) (sz : Bool) :
    partner d₂ v sz = rectShift (-g) (partner d₁ (v + g) sz) := by
  obtain ⟨hax, hside, _⟩ := h_data v hv
  rw [partner_def, partner_def, h_piece]
  congr 1; congr 1
  ext c
  simp only [cornerCell_apply, Pi.add_apply, hax, hside]
  split_ifs <;> ring

private lemma partnersOf_shift {B D_max : ℕ} (d₁ d₂ : OrbitSurgeryData B D_max) (g : Fin 3 → ℤ)
    (h_piece : ∀ w, d₂.piece w = rectShift (-g) (d₁.piece (w + g)))
    (h_tr : ∀ v, d₂.isTr v ↔ d₁.isTr (v + g))
    (h_data : ∀ v, d₂.isTr v →
      d₂.trAxis v = d₁.trAxis (v + g) ∧
      d₂.trSide v = d₁.trSide (v + g) ∧
      d₂.trDelta v = d₁.trDelta (v + g))
    (w : Fin 3 → ℤ) (sz : Bool) :
    partnersOf d₂ (d₂.piece w) sz =
      (partnersOf d₁ (d₁.piece (w + g)) sz).image (· + (-g)) := by
  classical
  ext v
  simp only [mem_partnersOf_iff, Finset.mem_image]
  constructor
  · rintro ⟨hv, hpeq⟩
    refine ⟨v + g, ⟨(h_tr v).mp hv, ?_⟩, by simp⟩
    have hps := partner_shift d₁ d₂ g h_piece h_data hv sz
    rw [hpeq, h_piece] at hps
    ext c
    · have h := congr_arg (fun R : GenIntRect 3 ↦ R.lower c) hps
      simp only [rectShift_lower] at h; omega
    · have h := congr_arg (fun R : GenIntRect 3 ↦ R.upper c) hps
      simp only [rectShift_upper] at h; omega
  · rintro ⟨u, ⟨hu, hpeq⟩, rfl⟩
    have huv : d₂.isTr (u + (-g)) := (h_tr (u + (-g))).mpr (by simpa using hu)
    refine ⟨huv, ?_⟩
    rw [partner_shift d₁ d₂ g h_piece h_data huv sz, h_piece]
    simp [hpeq]

theorem surgeryPiece_shift {B D_max : ℕ} (d₁ d₂ : OrbitSurgeryData B D_max) (g : Fin 3 → ℤ)
    (h_piece : ∀ w, d₂.piece w = rectShift (-g) (d₁.piece (w + g)))
    (h_tr : ∀ v, d₂.isTr v ↔ d₁.isTr (v + g))
    (h_data : ∀ v, d₂.isTr v →
      d₂.trAxis v = d₁.trAxis (v + g) ∧
      d₂.trSide v = d₁.trSide (v + g) ∧
      d₂.trDelta v = d₁.trDelta (v + g)) :
    ∀ w : Fin 3 → ℤ, surgeryPiece d₂ w = rectShift (-g) (surgeryPiece d₁ (w + g)) := by
  classical
  intro w
  by_cases h₂ : ∃ v ∈ partnersOf d₂ (d₂.piece w) true ∪ partnersOf d₂ (d₂.piece w) false,
      w ∈ (notchBox d₂ v).toSet
  · obtain ⟨v, hvP, hwv⟩ := h₂
    have hv : d₂.isTr v := (Finset.mem_union.mp hvP).elim
      (fun h ↦ ((mem_partnersOf_iff d₂).mp h).1) (fun h ↦ ((mem_partnersOf_iff d₂).mp h).1)
    have hv₁ : d₁.isTr (v + g) := (h_tr v).mp hv
    have hnb := notchBox_shift d₁ d₂ g h_tr h_data hv
    have hwv₁ : w + g ∈ (notchBox d₁ (v + g)).toSet := by
      rw [hnb, mem_rectShift_toSet_iff] at hwv
      simpa [sub_neg_eq_add] using hwv
    rw [surgeryPiece_eq_notchBox d₂ hv hwv, surgeryPiece_eq_notchBox d₁ hv₁ hwv₁, hnb]
  · have h₁ : ¬ ∃ u ∈ partnersOf d₁ (d₁.piece (w + g)) true ∪
        partnersOf d₁ (d₁.piece (w + g)) false, (w + g) ∈ (notchBox d₁ u).toSet := by
      rintro ⟨u, huP, hwu⟩
      have hu : d₁.isTr u := (Finset.mem_union.mp huP).elim
        (fun h ↦ ((mem_partnersOf_iff d₁).mp h).1) (fun h ↦ ((mem_partnersOf_iff d₁).mp h).1)
      have hv : d₂.isTr (u + (-g)) := (h_tr (u + (-g))).mpr (by simpa using hu)
      have hnb := notchBox_shift d₁ d₂ g h_tr h_data hv
      have huP' :
          u + (-g) ∈ partnersOf d₂ (d₂.piece w) true ∪ partnersOf d₂ (d₂.piece w) false := by
        rw [partnersOf_shift d₁ d₂ g h_piece h_tr h_data w true,
          partnersOf_shift d₁ d₂ g h_piece h_tr h_data w false, ← Finset.image_union]
        exact Finset.mem_image_of_mem _ huP
      have hwu' : w ∈ (notchBox d₂ (u + (-g))).toSet := by
        rw [hnb, mem_rectShift_toSet_iff]
        simpa [add_neg_cancel_right] using hwu
      exact h₂ ⟨u + (-g), huP', hwu'⟩
    have hsp₂ : surgeryPiece d₂ w = nonNotchPiece d₂ (d₂.piece w) w (d₂.hpiece w).2 := by
      dsimp only [surgeryPiece]; simp only [h₂, ↓reduceDIte]
    have hsp₁ : surgeryPiece d₁ (w + g) =
        nonNotchPiece d₁ (d₁.piece (w + g)) (w + g) (d₁.hpiece (w + g)).2 := by
      dsimp only [surgeryPiece]; simp only [h₁, ↓reduceDIte]
    rw [hsp₂, hsp₁]
    set R₁ := d₁.piece (w + g)
    have hR₂ : d₂.piece w = rectShift (-g) R₁ := h_piece w
    have hp_t : partnersOf d₂ (d₂.piece w) true = (partnersOf d₁ R₁ true).image (· + (-g)) :=
      partnersOf_shift d₁ d₂ g h_piece h_tr h_data w true
    have hp_f : partnersOf d₂ (d₂.piece w) false = (partnersOf d₁ R₁ false).image (· + (-g)) :=
      partnersOf_shift d₁ d₂ g h_piece h_tr h_data w false
    have htr_mem : ∀ {u : Fin 3 → ℤ} {sz : Bool},
        u ∈ partnersOf d₁ R₁ sz → d₂.isTr (u + (-g)) := fun hu ↦
      (h_tr _).mpr (by simpa using ((mem_partnersOf_iff d₁).mp hu).1)
    have hnb_of_isTr : ∀ {u : Fin 3 → ℤ}, d₁.isTr u →
        notchBox d₂ (u + (-g)) = rectShift (-g) (notchBox d₁ u) := fun {u} hu ↦ by
      have hv : d₂.isTr (u + (-g)) := (h_tr (u + (-g))).mpr (by simpa using hu)
      have h := notchBox_shift d₁ d₂ g h_tr h_data hv
      rwa [neg_add_cancel_right] at h
    have hzc : zCutsOf d₂ (d₂.piece w) = (zCutsOf d₁ R₁).image (· + (-g 2)) := by
      ext z
      simp only [zCutsOf, Finset.mem_union, Finset.mem_image, hp_t, hp_f]
      constructor
      · rintro (⟨v, ⟨u, hu, rfl⟩, rfl⟩ | ⟨v, ⟨u, hu, rfl⟩, rfl⟩)
        · have hd := (h_data _ (htr_mem hu)).2.2
          have hd' : d₂.trDelta (u + (-g)) = d₁.trDelta u := by simpa using hd
          exact ⟨u 2 + (d₁.trDelta u : ℤ), Or.inl ⟨u, hu, rfl⟩, by simp [hd']; ring⟩
        · have hd := (h_data _ (htr_mem hu)).2.2
          have hd' : d₂.trDelta (u + (-g)) = d₁.trDelta u := by simpa using hd
          exact ⟨u 2 - (d₁.trDelta u : ℤ), Or.inr ⟨u, hu, rfl⟩, by simp [hd']; ring⟩
      · rintro ⟨z', (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩), rfl⟩
        · have hd := (h_data _ (htr_mem hu)).2.2
          have hd' : d₂.trDelta (u + (-g)) = d₁.trDelta u := by simpa using hd
          exact Or.inl ⟨u + (-g), ⟨u, hu, rfl⟩, by simp [hd']; ring⟩
        · have hd := (h_data _ (htr_mem hu)).2.2
          have hd' : d₂.trDelta (u + (-g)) = d₁.trDelta u := by simpa using hd
          exact Or.inr ⟨u + (-g), ⟨u, hu, rfl⟩, by simp [hd']; ring⟩
    have hab : actBotOf d₂ (d₂.piece w) (w 2) =
        (actBotOf d₁ R₁ ((w + g) 2)).image (· + (-g)) := by
      ext v
      simp only [actBotOf, Finset.mem_filter, Finset.mem_image, hp_t]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hlt⟩
        have hd := (h_data _ (htr_mem hu)).2.2
        have hd' : d₂.trDelta (u + (-g)) = d₁.trDelta u := by simpa using hd
        refine ⟨u, ⟨hu, ?_⟩, rfl⟩
        simp only [Pi.add_apply, Pi.neg_apply, hd'] at hlt ⊢; omega
      · rintro ⟨u, ⟨hu, hlt⟩, rfl⟩
        have hd := (h_data _ (htr_mem hu)).2.2
        have hd' : d₂.trDelta (u + (-g)) = d₁.trDelta u := by simpa using hd
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        simp only [Pi.add_apply, Pi.neg_apply, hd'] at hlt ⊢; omega
    have hat : actTopOf d₂ (d₂.piece w) (w 2) =
        (actTopOf d₁ R₁ ((w + g) 2)).image (· + (-g)) := by
      ext v
      simp only [actTopOf, Finset.mem_filter, Finset.mem_image, hp_f]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hle⟩
        have hd := (h_data _ (htr_mem hu)).2.2
        have hd' : d₂.trDelta (u + (-g)) = d₁.trDelta u := by simpa using hd
        refine ⟨u, ⟨hu, ?_⟩, rfl⟩
        simp only [Pi.add_apply, Pi.neg_apply, hd'] at hle ⊢; omega
      · rintro ⟨u, ⟨hu, hle⟩, rfl⟩
        have hd := (h_data _ (htr_mem hu)).2.2
        have hd' : d₂.trDelta (u + (-g)) = d₁.trDelta u := by simpa using hd
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        simp only [Pi.add_apply, Pi.neg_apply, hd'] at hle ⊢; omega
    have hreg : regimeAt d₂ (d₂.piece w) (w 2) =
        (regimeAt d₁ R₁ ((w + g) 2)).map fun p ↦ (p.1.image (· + (-g)), p.2) := by
      dsimp only [regimeAt]
      rw [hab, hat]
      have hneB : ((actBotOf d₁ R₁ ((w + g) 2)).image (· + (-g))).Nonempty ↔
          (actBotOf d₁ R₁ ((w + g) 2)).Nonempty := Finset.image_nonempty
      have hneT : ((actTopOf d₁ R₁ ((w + g) 2)).image (· + (-g))).Nonempty ↔
          (actTopOf d₁ R₁ ((w + g) 2)).Nonempty := Finset.image_nonempty
      split_ifs with hB1 hB2 hT2 hT1 <;> simp_all
    have haxis_sh : ∀ (A : Finset (Fin 3 → ℤ)) (p : Fin 3),
        (∀ u ∈ A, d₁.isTr u) →
        axisCutsOf d₂ (d₂.piece w) (A.image (· + (-g))) p =
          (axisCutsOf d₁ R₁ A p).image (· + (-g p)) := by
      intro A p hAtr
      ext t
      simp only [axisCutsOf, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_insert, Finset.mem_singleton, hR₂, rectShift_lower, rectShift_upper]
      constructor
      · rintro ⟨⟨v, ⟨u, hu, rfl⟩, hv⟩, hlo, hup⟩
        rw [hnb_of_isTr (hAtr u hu), rectShift_lower, rectShift_upper, Pi.neg_apply] at hv
        rcases hv with rfl | rfl
        · exact ⟨(notchBox d₁ u).lower p,
            ⟨⟨u, hu, Or.inl rfl⟩, by simp only [Pi.neg_apply] at hlo hup ⊢; omega⟩, rfl⟩
        · exact ⟨(notchBox d₁ u).upper p + 1,
            ⟨⟨u, hu, Or.inr rfl⟩, by simp only [Pi.neg_apply] at hlo hup ⊢; omega⟩, by ring⟩
      · rintro ⟨t', ⟨⟨u, hu, ht'⟩, hlo, hup⟩, rfl⟩
        refine ⟨⟨u + (-g), ⟨u, hu, rfl⟩, ?_⟩,
          by simp only [Pi.neg_apply] at hlo hup ⊢; omega⟩
        rw [hnb_of_isTr (hAtr u hu), rectShift_lower, rectShift_upper, Pi.neg_apply]
        rcases ht' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by ring)
    have hcut_eq : ∀ (A : Finset (Fin 3 → ℤ)) (p c : Fin 3),
        (∀ u ∈ A, d₁.isTr u) →
        cut2DCoord d₂ (d₂.piece w) (A.image (· + (-g))) p c w =
          ((cut2DCoord d₁ R₁ A p c (w + g)).1 + (-g c),
           (cut2DCoord d₁ R₁ A p c (w + g)).2 + (-g c)) := by
      intro A p c hAtr
      dsimp only [cut2DCoord]
      split_ifs with hcp
      · subst hcp
        rw [haxis_sh A c hAtr, hR₂, rectShift_lower, rectShift_upper]
        simp only [Pi.neg_apply]
        have hw_eq : w c = (w + g) c + -g c := by simp only [Pi.add_apply]; ring
        rw [hw_eq, cutLo_shift, cutHi_shift]
      · have hstrip :
            ((A.image (· + (-g))).filter fun v ↦
              (notchBox d₂ v).lower p ≤ w p ∧ w p ≤ (notchBox d₂ v).upper p) =
            (A.filter fun u ↦ (notchBox d₁ u).lower p ≤ (w + g) p ∧
              (w + g) p ≤ (notchBox d₁ u).upper p).image (· + (-g)) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hlo, hup⟩
            rw [hnb_of_isTr (hAtr u hu)] at hlo hup
            rw [rectShift_lower, Pi.neg_apply] at hlo
            rw [rectShift_upper, Pi.neg_apply] at hup
            exact ⟨u, ⟨hu, by simp only [Pi.add_apply]; omega⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hlo, hup⟩, rfl⟩
            refine ⟨⟨u, hu, rfl⟩, ?_⟩
            rw [hnb_of_isTr (hAtr u hu), rectShift_lower, rectShift_upper, Pi.neg_apply]
            simp only [Pi.add_apply] at hlo hup; omega
        rw [hstrip, haxis_sh _ c (fun u hu ↦ hAtr u (Finset.mem_filter.mp hu).1), hR₂,
          rectShift_lower, rectShift_upper]
        simp only [Pi.neg_apply]
        have hw_eq : w c = (w + g) c + -g c := by simp only [Pi.add_apply]; ring
        rw [hw_eq, cutLo_shift, cutHi_shift]
    have hpair : ∀ c : Fin 3,
        slabPair d₂ (d₂.piece w) w c =
          ((slabPair d₁ R₁ (w + g) c).1 + (-g c),
           (slabPair d₁ R₁ (w + g) c).2 + (-g c)) := fun c ↦ by
      dsimp only [slabPair]
      split_ifs with hc2
      · subst hc2
        rw [hzc, hR₂, rectShift_lower, rectShift_upper]
        simp only [Pi.neg_apply]
        have hw_eq : w 2 = (w + g) 2 + -g 2 := by simp only [Pi.add_apply]; ring
        rw [hw_eq, cutLo_shift, cutHi_shift]
      · rw [hreg]
        cases hreg1 : regimeAt d₁ R₁ ((w + g) 2) with
        | none =>
          simp only [Option.map_none, hR₂, rectShift_lower, rectShift_upper]
          rfl
        | some ap =>
          simp only [Option.map_some]
          obtain ⟨_, sz, hAspec⟩ := regimeAt_spec d₁ hreg1
          exact hcut_eq ap.1 ap.2 c fun u hu ↦ ((mem_partnersOf_iff d₁).mp (hAspec u hu).1).1
    ext c
    · dsimp only [nonNotchPiece]
      rw [rectShift_lower, Pi.neg_apply]
      exact congr_arg Prod.fst (hpair c)
    · dsimp only [nonNotchPiece]
      rw [rectShift_upper, Pi.neg_apply]
      exact congr_arg Prod.snd (hpair c)

theorem surgeryPiece_zero_congr {B D_max : ℕ} (d₁ d₂ : OrbitSurgeryData B D_max)
    (h_piece : d₂.piece 0 = d₁.piece 0)
    (h_box : ∀ v ∈ Fintype.piFinset fun c : Fin 3 ↦
        Finset.Icc ((d₁.piece 0).lower c) ((d₁.piece 0).upper c + 1),
      (d₂.isTr v ↔ d₁.isTr v) ∧
      (d₁.isTr v →
        d₂.trAxis v = d₁.trAxis v ∧
        d₂.trSide v = d₁.trSide v ∧
        d₂.trDelta v = d₁.trDelta v ∧
        partner d₂ v true = partner d₁ v true ∧
        partner d₂ v false = partner d₁ v false)) :
    surgeryPiece d₂ 0 = surgeryPiece d₁ 0 := by
  classical
  let Box₀ := Fintype.piFinset fun c : Fin 3 ↦
    Finset.Icc ((d₁.piece 0).lower c) ((d₁.piece 0).upper c + 1)
  have htr_mem : ∀ {v : Fin 3 → ℤ} {sz : Bool},
      v ∈ partnersOf d₁ (d₁.piece 0) sz → v ∈ Box₀ := fun {v} {sz} hv ↦ by
    obtain ⟨hv1, hpeq⟩ := (mem_partnersOf_iff d₁).mp hv
    have hps := partner_spec d₁ hv1 sz; rw [hpeq] at hps
    have hc1 : d₁.trAxis v ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d₁.tr_geom v hv1).1
    refine Fintype.mem_piFinset.mpr fun c ↦ Finset.mem_Icc.mpr ?_
    have := (d₁.piece 0).le c
    rcases fin3_cases_horiz hc1 c with rfl | rfl | rfl
    · omega
    · have hf := hps.2.2.1
      cases h : d₁.trSide v <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hf <;> omega
    · have hf := hps.2.1
      cases sz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf <;> omega
  have htr_mem₂ : ∀ {v : Fin 3 → ℤ} {sz : Bool},
      v ∈ partnersOf d₂ (d₁.piece 0) sz → v ∈ Box₀ := fun {v} {sz} hv ↦ by
    obtain ⟨hv2, hpeq⟩ := (mem_partnersOf_iff d₂).mp hv
    have hps := partner_spec d₂ hv2 sz; rw [hpeq] at hps
    have hc1 : d₂.trAxis v ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d₂.tr_geom v hv2).1
    refine Fintype.mem_piFinset.mpr fun c ↦ Finset.mem_Icc.mpr ?_
    have := (d₁.piece 0).le c
    rcases fin3_cases_horiz hc1 c with rfl | rfl | rfl
    · omega
    · have hf := hps.2.2.1
      cases h : d₂.trSide v <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hf <;> omega
    · have hf := hps.2.1
      cases sz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf <;> omega
  have hpartners : ∀ sz : Bool, partnersOf d₂ (d₂.piece 0) sz = partnersOf d₁ (d₁.piece 0) sz :=
    fun sz ↦ by
      ext v
      simp only [mem_partnersOf_iff, h_piece]
      constructor
      · rintro ⟨hv2, hp2⟩
        have hvB : v ∈ Box₀ := htr_mem₂ ((mem_partnersOf_iff d₂).mpr ⟨hv2, hp2⟩)
        have h1 := (h_box v hvB).1.mp hv2
        obtain ⟨_, _, _, hpt, hpf⟩ := (h_box v hvB).2 h1
        refine ⟨h1, ?_⟩
        cases sz <;> [exact hpf.symm.trans hp2; exact hpt.symm.trans hp2]
      · rintro ⟨hv1, hp1⟩
        have hvB : v ∈ Box₀ := htr_mem ((mem_partnersOf_iff d₁).mpr ⟨hv1, hp1⟩)
        have h2 := (h_box v hvB).1.mpr hv1
        obtain ⟨_, _, _, hpt, hpf⟩ := (h_box v hvB).2 hv1
        refine ⟨h2, ?_⟩
        cases sz <;> [exact hpf.trans hp1; exact hpt.trans hp1]
  have hnb_eq : ∀ {v : Fin 3 → ℤ}, v ∈ Box₀ → d₁.isTr v → notchBox d₂ v = notchBox d₁ v :=
    fun {v} hvB hv1 ↦ by
      have hv2 := (h_box v hvB).1.mpr hv1
      obtain ⟨hax, hside, hdel, _, _⟩ := (h_box v hvB).2 hv1
      ext c
      · rw [notchBox_lower_of_isTr d₂ hv2, notchBox_lower_of_isTr d₁ hv1, hax, hside, hdel]
      · rw [notchBox_upper_of_isTr d₂ hv2, notchBox_upper_of_isTr d₁ hv1, hax, hside, hdel]
  have hdel_eq : ∀ {v : Fin 3 → ℤ} {sz : Bool},
      v ∈ partnersOf d₁ (d₁.piece 0) sz → d₂.trDelta v = d₁.trDelta v := fun hv ↦
    ((h_box _ (htr_mem hv)).2 ((mem_partnersOf_iff d₁).mp hv).1).2.2.1
  by_cases h₁ : ∃ v ∈ partnersOf d₁ (d₁.piece 0) true ∪ partnersOf d₁ (d₁.piece 0) false,
      (0 : Fin 3 → ℤ) ∈ (notchBox d₁ v).toSet
  · obtain ⟨v, hvP, hv0⟩ := h₁
    have hv1 : d₁.isTr v := (Finset.mem_union.mp hvP).elim
      (fun h ↦ ((mem_partnersOf_iff d₁).mp h).1) (fun h ↦ ((mem_partnersOf_iff d₁).mp h).1)
    have hvB : v ∈ Box₀ := (Finset.mem_union.mp hvP).elim htr_mem htr_mem
    have hv2 : d₂.isTr v := (h_box v hvB).1.mpr hv1
    have hnb := hnb_eq hvB hv1
    rw [surgeryPiece_eq_notchBox d₂ hv2 (hnb ▸ hv0), surgeryPiece_eq_notchBox d₁ hv1 hv0, hnb]
  · have h₂ : ¬ ∃ v ∈ partnersOf d₂ (d₂.piece 0) true ∪ partnersOf d₂ (d₂.piece 0) false,
        (0 : Fin 3 → ℤ) ∈ (notchBox d₂ v).toSet := by
      rintro ⟨v, hvP, hv0⟩
      rw [hpartners true, hpartners false] at hvP
      have hv1 : d₁.isTr v := (Finset.mem_union.mp hvP).elim
        (fun h ↦ ((mem_partnersOf_iff d₁).mp h).1) (fun h ↦ ((mem_partnersOf_iff d₁).mp h).1)
      have hvB : v ∈ Box₀ := (Finset.mem_union.mp hvP).elim htr_mem htr_mem
      exact h₁ ⟨v, hvP, hnb_eq hvB hv1 ▸ hv0⟩
    have hsp₁ : surgeryPiece d₁ 0 = nonNotchPiece d₁ (d₁.piece 0) 0 (d₁.hpiece 0).2 := by
      dsimp only [surgeryPiece]; simp only [h₁, ↓reduceDIte]
    have hsp₂ : surgeryPiece d₂ 0 = nonNotchPiece d₂ (d₂.piece 0) 0 (d₂.hpiece 0).2 := by
      dsimp only [surgeryPiece]; simp only [h₂, ↓reduceDIte]
    rw [hsp₂, hsp₁]
    have hzc : zCutsOf d₂ (d₂.piece 0) = zCutsOf d₁ (d₁.piece 0) := by
      ext z
      simp only [zCutsOf, hpartners true, hpartners false, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact Or.inl ⟨v, hv, by rw [hdel_eq hv]⟩
        · exact Or.inr ⟨v, hv, by rw [hdel_eq hv]⟩
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact Or.inl ⟨v, hv, by rw [hdel_eq hv]⟩
        · exact Or.inr ⟨v, hv, by rw [hdel_eq hv]⟩
    have hab : actBotOf d₂ (d₂.piece 0) 0 = actBotOf d₁ (d₁.piece 0) 0 := by
      ext v; simp only [actBotOf, hpartners true, Finset.mem_filter]
      refine and_congr_right fun hv ↦ ?_; rw [hdel_eq hv]
    have hat : actTopOf d₂ (d₂.piece 0) 0 = actTopOf d₁ (d₁.piece 0) 0 := by
      ext v; simp only [actTopOf, hpartners false, Finset.mem_filter]
      refine and_congr_right fun hv ↦ ?_; rw [hdel_eq hv]
    have hreg : regimeAt d₂ (d₂.piece 0) 0 = regimeAt d₁ (d₁.piece 0) 0 := by
      dsimp only [regimeAt]; rw [hab, hat]
    have haxis_eq : ∀ (A : Finset (Fin 3 → ℤ)) (p : Fin 3),
        (∀ v ∈ A, v ∈ Box₀ ∧ d₁.isTr v) →
        axisCutsOf d₂ (d₂.piece 0) A p = axisCutsOf d₁ (d₁.piece 0) A p := by
      intro A p hA
      ext t
      simp only [axisCutsOf, h_piece, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton]
      refine and_congr_left fun _ ↦ exists_congr fun v ↦ and_congr_right fun hvA ↦ ?_
      rw [hnb_eq (hA v hvA).1 (hA v hvA).2]
    have hcut_eq : ∀ (A : Finset (Fin 3 → ℤ)) (p c : Fin 3),
        (∀ v ∈ A, v ∈ Box₀ ∧ d₁.isTr v) →
        cut2DCoord d₂ (d₂.piece 0) A p c 0 = cut2DCoord d₁ (d₁.piece 0) A p c 0 := by
      intro A p c hA
      dsimp only [cut2DCoord]
      split_ifs with hcp
      · rw [haxis_eq A p hA, h_piece]
      · have hstrip :
            (A.filter fun v ↦ (notchBox d₂ v).lower p ≤ (0 : Fin 3 → ℤ) p ∧
              (0 : Fin 3 → ℤ) p ≤ (notchBox d₂ v).upper p) =
            (A.filter fun v ↦ (notchBox d₁ v).lower p ≤ (0 : Fin 3 → ℤ) p ∧
              (0 : Fin 3 → ℤ) p ≤ (notchBox d₁ v).upper p) := by
          ext v; simp only [Finset.mem_filter]; refine and_congr_right fun hvA ↦ ?_
          rw [hnb_eq (hA v hvA).1 (hA v hvA).2]
        rw [hstrip, haxis_eq _ c (fun v hv ↦ hA v (Finset.mem_filter.mp hv).1), h_piece]
    have hpair : ∀ c : Fin 3,
        slabPair d₂ (d₂.piece 0) 0 c = slabPair d₁ (d₁.piece 0) 0 c := fun c ↦ by
      dsimp only [slabPair]
      split_ifs with hc2
      · rw [hzc, h_piece]
      · simp only [Pi.zero_apply]
        rw [hreg]
        cases hreg1 : regimeAt d₁ (d₁.piece 0) 0 with
        | none => rw [h_piece]
        | some ap =>
          obtain ⟨_, sz, hAspec⟩ := regimeAt_spec d₁ hreg1
          exact hcut_eq ap.1 ap.2 c fun v hv ↦
            ⟨htr_mem (hAspec v hv).1, ((mem_partnersOf_iff d₁).mp (hAspec v hv).1).1⟩
    ext c
    · exact congr_arg Prod.fst (hpair c)
    · exact congr_arg Prod.snd (hpair c)

end OrbitSurgery

end Papers.arxiv_2603_04693
