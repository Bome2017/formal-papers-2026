/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haocong Chen, Jiacheng An, Fengling Li,
   "Coloring-allowed Invariants and the 4-phases Functions of Knotoids", arXiv:2606.10362 (v1),
   https://arxiv.org/abs/2606.10362. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10362.FourPhasesInvariance
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Symmetries, Product Additivity, and Homotopy Invariance of the 4-Phases Functions

This module formalizes the remaining general Section 4 properties of Chen–An–Li
(`arXiv:2606.10362v1`):

1. **Theorem 4.2** (`fourPhaseB_reverse`, `fourPhaseC_reverse`, `fourPhaseTildeB_reverse`,
   `fourPhaseTildeC_reverse`): behavior under orientation reversal `-D = D.reverse`, together with
   the chord-index laws `hIndex_reverse`, `tildeGIndex_reverse`, and `tildeHIndex_reverse`.
2. **Corollary 4.1(1)** (`fourPhaseB_eq_of_isInvertible`, `fourPhaseC_eq_of_isInvertible`):
   symmetry identities for invertible planar knotoids (`IsInvertible D`); Corollary 4.1(2) for
   `\widetilde{B}` and `\widetilde{C}` is omitted because invariance under `ReidemeisterEquiv`
   fails for those two functions.
3. **Theorem 4.3** (`fourPhaseB_verticalMirror`, `fourPhaseC_verticalMirror`,
   `fourPhaseTildeB_verticalMirror`, `fourPhaseTildeC_verticalMirror`): behavior under vertical
   mirror `D* = D.verticalMirror`, together with `hIndex_verticalMirror`,
   `tildeGIndex_verticalMirror`, and `tildeHIndex_verticalMirror`.
4. **Corollary 4.2(1)** (`fourPhaseB_eq_of_isAmphicheiral`): symmetry identity for amphicheiral
   planar knotoids (`IsAmphicheiral D`); Corollary 4.2(2) for `\widetilde{B}` and `\widetilde{C}`
   is omitted for the same reason.
5. **Proposition 4.1** (`fourPhaseB_append`, `fourPhaseC_append`, `fourPhaseTildeB_append`,
   `fourPhaseTildeC_append`): additivity under diagram product `D₁D₂ = D₁.append D₂`.
6. **Proposition 4.2 & Corollary 4.3** (`fourPhaseC_eq_of_knotoidHomotopy`,
   `fourPhaseC_eq_zero_of_knotoidHomotopy_empty`): invariance of `fourPhaseC` under
   `KnotoidHomotopy` (`flipCrossing` and planar Reidemeister moves) and vanishing when homotopic to
   `BasedOrientedGaussCode.empty`.
7. **Non-vacuity witnesses** (`fourPhaseSymmetries_nonvacuous`): non-trivial planar witnesses for
   `IsInvertible` (`2₁` with `fourPhaseB ≠ 0`, plus `positiveKink`), `IsAmphicheiral`
   (`positiveKink`), `KnotoidHomotopy` (`positiveKink` to `empty`, and a genuine crossing change on
   `refutationD2`), plus a non-planar 2-crossing witness with `fourPhaseC ≠ 0` (since every planar
   diagram with `IsPlanarKnotoid` embeds on `S²`, where flat homotopy is trivial and `fourPhaseC`
   vanishes).
-/

public section

namespace Papers.arxiv_2606_10362

open scoped BigOperators
open TauCeti TauCeti.BasedOrientedGaussCode KnotTheory.GaussCode

variable {n m : ℕ}

/-! ### Helper Lemmas for Exponent Maps on `ColoringAllowedInvariant` -/

section Helpers

private theorem coloringAllowedInvariant_single_reverse
    (F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → PhaseValue)
    (g : PhaseValue → PhaseValue) (D : BasedOrientedGaussCode n)
    (hF : ∀ c : Fin n, F D.reverse c = g (F D c)) :
    coloringAllowedInvariant
        (fun G c => AddMonoidAlgebra.single (F G c) (1 : ℤ)) D.reverse =
      -mapExponent g (coloringAllowedInvariant
        (fun G c => AddMonoidAlgebra.single (F G c) (1 : ℤ)) D) := by
  rw [coloringAllowedInvariant_def, coloringAllowedInvariant_def, map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coloringNumber_reverse, neg_zsmul, hF c, mapExponent_zsmul, mapExponent_single]

private theorem coloringAllowedInvariant_single_verticalMirror
    (F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → PhaseValue)
    (g : PhaseValue → PhaseValue) (D : BasedOrientedGaussCode n)
    (hF : ∀ c : Fin n, F D.verticalMirror c = g (F D c)) :
    coloringAllowedInvariant
        (fun G c => AddMonoidAlgebra.single (F G c) (1 : ℤ)) D.verticalMirror =
      mapExponent g (coloringAllowedInvariant
        (fun G c => AddMonoidAlgebra.single (F G c) (1 : ℤ)) D) := by
  rw [coloringAllowedInvariant_def, coloringAllowedInvariant_def, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coloringNumber_verticalMirror, hF c, mapExponent_zsmul, mapExponent_single]

private theorem coloringAllowedInvariant_single_append
    (F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → PhaseValue)
    (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m)
    (hL : ∀ c : Fin n, F (D.append E) (Fin.castAdd m c) = F D c)
    (hR : ∀ d : Fin m, F (D.append E) (Fin.natAdd n d) = F E d) :
    coloringAllowedInvariant
        (fun G c => AddMonoidAlgebra.single (F G c) (1 : ℤ)) (D.append E) =
      coloringAllowedInvariant
        (fun G c => AddMonoidAlgebra.single (F G c) (1 : ℤ)) D +
      coloringAllowedInvariant
        (fun G c => AddMonoidAlgebra.single (F G c) (1 : ℤ)) E := by
  rw [coloringAllowedInvariant_def, coloringAllowedInvariant_def,
    coloringAllowedInvariant_def, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun c _ => ?_
  · rw [coloringNumber_append_castAdd, hL c]
  · rw [coloringNumber_append_natAdd, hR c]

private theorem mapExponent_id {α : Type*} (x : AddMonoidAlgebra ℤ α) :
    mapExponent (id : α → α) x = x := by
  ext
  simp [mapExponent_def, Finsupp.mapDomain_id]

end Helpers

/-! ### Orientation Reversal (`-D = D.reverse`) — Theorem 4.2 & Corollary 4.1(1) -/

section Reverse

/-- Behavior of `hIndex` under orientation reversal: `h_{c, -D}(v) = h_{c, D}(v⁻¹)`. -/
theorem hIndex_reverse (D : BasedOrientedGaussCode n) (c : Fin n) :
    hIndex D.reverse c =
      phaseRingCast (D.natAbs_degree_reverse c) (phaseRingInvEquiv _ (hIndex D c)) := by
  have hlo : D.reverse.leadOutFinset c = D.leadOutFinset c := by
    ext e; simp
  have hli : D.reverse.leadInFinset c = D.leadInFinset c := by
    ext e; simp
  rw [hIndex_def, hIndex_def, hlo, hli]
  simp only [map_sub, map_sum, map_zsmul, phaseRingInvEquiv_phaseVar, phaseRingCast_phaseVar,
    D.sign_reverse, D.degree_reverse, neg_neg]

/-- Behavior of `tildeGIndex` under orientation reversal:
`\widetilde{g}_{c, -D}(v) = -\widetilde{g}_{c, D}(v⁻¹)`. -/
theorem tildeGIndex_reverse (D : BasedOrientedGaussCode n) (c : Fin n) :
    tildeGIndex D.reverse c =
      phaseRingCast (D.natAbs_degree_reverse c) (-phaseRingInvEquiv _ (tildeGIndex D c)) := by
  have hr : D.reverse.rightFinset c = D.leftFinset c := by
    ext e; simp
  have hl : D.reverse.leftFinset c = D.rightFinset c := by
    ext e; simp
  rw [tildeGIndex_def, tildeGIndex_def, hr, hl]
  simp only [map_neg, map_sub, map_sum, map_zsmul, phaseRingInvEquiv_phaseVar,
    phaseRingCast_phaseVar, D.sign_reverse, D.intersectionIndex_reverse, neg_neg]
  ring

/-- Behavior of `tildeHIndex` under orientation reversal:
`\widetilde{h}_{c, -D}(v) = \widetilde{h}_{c, D}(v)`. -/
theorem tildeHIndex_reverse (D : BasedOrientedGaussCode n) (c : Fin n) :
    tildeHIndex D.reverse c =
      phaseRingCast (D.natAbs_degree_reverse c) (tildeHIndex D c) := by
  have hlo : D.reverse.leadOutFinset c = D.leadOutFinset c := by
    ext e; simp
  have hli : D.reverse.leadInFinset c = D.leadInFinset c := by
    ext e; simp
  rw [tildeHIndex_def, tildeHIndex_def, hlo, hli]
  simp only [map_sub, map_sum, map_zsmul, phaseRingCast_phaseVar, D.sign_reverse,
    D.intersectionIndex_reverse]

/-- Behavior of `fourPhaseB` under orientation reversal: `B_{-D}(x, v) = -B_D(x⁻¹, v)`. -/
theorem fourPhaseB_reverse (D : BasedOrientedGaussCode n) :
    fourPhaseB D.reverse = -mapExponent phaseValueNeg (fourPhaseB D) := by
  refine coloringAllowedInvariant_single_reverse
    (fun G c => ofPhaseRing (G.gIndex c)) phaseValueNeg D fun c => ?_
  rw [D.gIndex_reverse c, ofPhaseRing_phaseRingCast, phaseValueNeg_ofPhaseRing]

/-- Behavior of `fourPhaseC` under orientation reversal: `C_{-D}(x, v) = -C_D(x, v⁻¹)`. -/
theorem fourPhaseC_reverse (D : BasedOrientedGaussCode n) :
    fourPhaseC D.reverse = -mapExponent phaseValueInv (fourPhaseC D) := by
  refine coloringAllowedInvariant_single_reverse
    (fun G c => ofPhaseRing (hIndex G c)) phaseValueInv D fun c => ?_
  rw [hIndex_reverse D c, ofPhaseRing_phaseRingCast, phaseValueInv_ofPhaseRing]

/-- Behavior of `fourPhaseTildeB` under orientation reversal:
`\widetilde{B}_{-D}(x, v) = -\widetilde{B}_D(x⁻¹, v⁻¹)`. -/
theorem fourPhaseTildeB_reverse (D : BasedOrientedGaussCode n) :
    fourPhaseTildeB D.reverse =
      -mapExponent (phaseValueInv ∘ phaseValueNeg) (fourPhaseTildeB D) := by
  refine coloringAllowedInvariant_single_reverse
    (fun G c => ofPhaseRing (tildeGIndex G c)) (phaseValueInv ∘ phaseValueNeg) D fun c => ?_
  rw [tildeGIndex_reverse D c, ofPhaseRing_phaseRingCast, Function.comp_apply,
    phaseValueNeg_ofPhaseRing, phaseValueInv_ofPhaseRing, map_neg]

/-- Behavior of `fourPhaseTildeC` under orientation reversal:
`\widetilde{C}_{-D}(x, v) = -\widetilde{C}_D(x, v)`. -/
theorem fourPhaseTildeC_reverse (D : BasedOrientedGaussCode n) :
    fourPhaseTildeC D.reverse = -fourPhaseTildeC D := by
  have hid : -mapExponent (id : PhaseValue → PhaseValue) (fourPhaseTildeC D) =
      -fourPhaseTildeC D := by
    rw [mapExponent_id]
  rw [← hid]
  refine coloringAllowedInvariant_single_reverse
    (fun G c => ofPhaseRing (tildeHIndex G c)) id D fun c => ?_
  rw [tildeHIndex_reverse D c, ofPhaseRing_phaseRingCast, id_eq]

/-- Symmetry identity of `fourPhaseB` for invertible planar knotoids:
`B_D(x, v) = -B_D(x⁻¹, v)`. -/
theorem fourPhaseB_eq_of_isInvertible {D : BasedOrientedGaussCode n} (h : IsInvertible D) :
    fourPhaseB D = -mapExponent phaseValueNeg (fourPhaseB D) :=
  (fourPhaseB_eq_of_reidemeisterEquiv h).trans (fourPhaseB_reverse D)

/-- Symmetry identity of `fourPhaseC` for invertible planar knotoids:
`C_D(x, v) = -C_D(x, v⁻¹)`. -/
theorem fourPhaseC_eq_of_isInvertible {D : BasedOrientedGaussCode n} (h : IsInvertible D) :
    fourPhaseC D = -mapExponent phaseValueInv (fourPhaseC D) :=
  (fourPhaseC_eq_of_reidemeisterEquiv h).trans (fourPhaseC_reverse D)

end Reverse

/-! ### Vertical Mirror (`D* = D.verticalMirror`) — Theorem 4.3 & Corollary 4.2(1) -/

section VerticalMirror

/-- Behavior of `hIndex` under vertical mirror image: `h_{c, D*}(v) = h_{c, D}(v)`. -/
theorem hIndex_verticalMirror (D : BasedOrientedGaussCode n) (c : Fin n) :
    hIndex D.verticalMirror c =
      phaseRingCast (D.natAbs_degree_verticalMirror c) (hIndex D c) := by
  have hlo : D.verticalMirror.leadOutFinset c = D.leadInFinset c := by
    ext e; simp
  have hli : D.verticalMirror.leadInFinset c = D.leadOutFinset c := by
    ext e; simp
  rw [hIndex_def, hIndex_def, hlo, hli]
  simp only [map_sub, map_sum, map_zsmul, phaseRingCast_phaseVar, D.sign_verticalMirror,
    Units.val_neg, D.degree_verticalMirror, neg_smul, Finset.sum_neg_distrib, neg_neg]
  ring

/-- Behavior of `tildeGIndex` under vertical mirror image:
`\widetilde{g}_{c, D*}(v) = -\widetilde{g}_{c, D}(v)`. -/
theorem tildeGIndex_verticalMirror (D : BasedOrientedGaussCode n) (c : Fin n) :
    tildeGIndex D.verticalMirror c =
      phaseRingCast (D.natAbs_degree_verticalMirror c) (-tildeGIndex D c) := by
  have hr : D.verticalMirror.rightFinset c = D.rightFinset c := by
    ext e; simp
  have hl : D.verticalMirror.leftFinset c = D.leftFinset c := by
    ext e; simp
  rw [tildeGIndex_def, tildeGIndex_def, hr, hl]
  simp only [map_neg, map_sub, map_sum, map_zsmul, phaseRingCast_phaseVar, D.sign_verticalMirror,
    Units.val_neg, D.intersectionIndex_verticalMirror, neg_smul, Finset.sum_neg_distrib]
  ring

/-- Behavior of `tildeHIndex` under vertical mirror image:
`\widetilde{h}_{c, D*}(v) = \widetilde{h}_{c, D}(v⁻¹)`. -/
theorem tildeHIndex_verticalMirror (D : BasedOrientedGaussCode n) (c : Fin n) :
    tildeHIndex D.verticalMirror c =
      phaseRingCast (D.natAbs_degree_verticalMirror c)
        (phaseRingInvEquiv _ (tildeHIndex D c)) := by
  have hlo : D.verticalMirror.leadOutFinset c = D.leadInFinset c := by
    ext e; simp
  have hli : D.verticalMirror.leadInFinset c = D.leadOutFinset c := by
    ext e; simp
  rw [tildeHIndex_def, tildeHIndex_def, hlo, hli]
  simp only [map_sub, map_sum, map_zsmul, phaseRingInvEquiv_phaseVar, phaseRingCast_phaseVar,
    D.sign_verticalMirror, Units.val_neg, D.intersectionIndex_verticalMirror, neg_smul,
    Finset.sum_neg_distrib, neg_neg]
  ring

/-- Behavior of `fourPhaseB` under vertical mirror image: `B_{D*}(x, v) = B_D(x⁻¹, v⁻¹)`. -/
theorem fourPhaseB_verticalMirror (D : BasedOrientedGaussCode n) :
    fourPhaseB D.verticalMirror =
      mapExponent (phaseValueInv ∘ phaseValueNeg) (fourPhaseB D) := by
  refine coloringAllowedInvariant_single_verticalMirror
    (fun G c => ofPhaseRing (G.gIndex c)) (phaseValueInv ∘ phaseValueNeg) D fun c => ?_
  rw [D.gIndex_verticalMirror c, ofPhaseRing_phaseRingCast, Function.comp_apply,
    phaseValueNeg_ofPhaseRing, phaseValueInv_ofPhaseRing, map_neg]

/-- Behavior of `fourPhaseC` under vertical mirror image: `C_{D*}(x, v) = C_D(x, v)`. -/
theorem fourPhaseC_verticalMirror (D : BasedOrientedGaussCode n) :
    fourPhaseC D.verticalMirror = fourPhaseC D := by
  have hid : mapExponent (id : PhaseValue → PhaseValue) (fourPhaseC D) = fourPhaseC D :=
    mapExponent_id (fourPhaseC D)
  rw [← hid]
  refine coloringAllowedInvariant_single_verticalMirror
    (fun G c => ofPhaseRing (hIndex G c)) id D fun c => ?_
  rw [hIndex_verticalMirror D c, ofPhaseRing_phaseRingCast, id_eq]

/-- Behavior of `fourPhaseTildeB` under vertical mirror image:
`\widetilde{B}_{D*}(x, v) = \widetilde{B}_D(x⁻¹, v)`. -/
theorem fourPhaseTildeB_verticalMirror (D : BasedOrientedGaussCode n) :
    fourPhaseTildeB D.verticalMirror = mapExponent phaseValueNeg (fourPhaseTildeB D) := by
  refine coloringAllowedInvariant_single_verticalMirror
    (fun G c => ofPhaseRing (tildeGIndex G c)) phaseValueNeg D fun c => ?_
  rw [tildeGIndex_verticalMirror D c, ofPhaseRing_phaseRingCast, phaseValueNeg_ofPhaseRing]

/-- Behavior of `fourPhaseTildeC` under vertical mirror image:
`\widetilde{C}_{D*}(x, v) = \widetilde{C}_D(x, v⁻¹)`. -/
theorem fourPhaseTildeC_verticalMirror (D : BasedOrientedGaussCode n) :
    fourPhaseTildeC D.verticalMirror = mapExponent phaseValueInv (fourPhaseTildeC D) := by
  refine coloringAllowedInvariant_single_verticalMirror
    (fun G c => ofPhaseRing (tildeHIndex G c)) phaseValueInv D fun c => ?_
  rw [tildeHIndex_verticalMirror D c, ofPhaseRing_phaseRingCast, phaseValueInv_ofPhaseRing]

/-- Symmetry identity of `fourPhaseB` for amphicheiral planar knotoids:
`B_D(x, v) = B_D(x⁻¹, v⁻¹)`. -/
theorem fourPhaseB_eq_of_isAmphicheiral {D : BasedOrientedGaussCode n} (h : IsAmphicheiral D) :
    fourPhaseB D = mapExponent (phaseValueInv ∘ phaseValueNeg) (fourPhaseB D) :=
  (fourPhaseB_eq_of_reidemeisterEquiv h).trans (fourPhaseB_verticalMirror D)

end VerticalMirror

/-! ### Diagram Product Additivity (`D.append E`) — Proposition 4.1 -/

section Append

/-- Restriction of `hIndex` on `D.append E` to crossings of the left factor `D`. -/
theorem hIndex_append_castAdd (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m)
    (c : Fin n) :
    hIndex (D.append E) (Fin.castAdd m c) =
      phaseRingCast (congrArg Int.natAbs (D.degree_append_castAdd E c).symm) (hIndex D c) := by
  rw [hIndex_eq_if_isLeadLeft, hIndex_eq_if_isLeadLeft, D.isLeadLeft_append_castAdd E c,
    D.gIndex_append_castAdd E c]
  cases D.isLeadLeft c <;> simp

/-- Restriction of `hIndex` on `D.append E` to crossings of the right factor `E`. -/
theorem hIndex_append_natAdd (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m)
    (d : Fin m) :
    hIndex (D.append E) (Fin.natAdd n d) =
      phaseRingCast (congrArg Int.natAbs (D.degree_append_natAdd E d).symm) (hIndex E d) := by
  rw [hIndex_eq_if_isLeadLeft, hIndex_eq_if_isLeadLeft, D.isLeadLeft_append_natAdd E d,
    D.gIndex_append_natAdd E d]
  cases E.isLeadLeft d <;> simp

/-- Restriction of `tildeGIndex` on `D.append E` to crossings of the left factor `D`. -/
theorem tildeGIndex_append_castAdd (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m)
    (c : Fin n) :
    tildeGIndex (D.append E) (Fin.castAdd m c) =
      phaseRingCast (congrArg Int.natAbs (D.degree_append_castAdd E c).symm)
        (tildeGIndex D c) := by
  simp only [tildeGIndex_def, rightFinset_def, leftFinset_def, Finset.sum_filter, map_sub,
    map_sum, phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar, Fin.sum_univ_add,
    pointsRight_append_castAdd_left, pointsRight_append_castAdd_right,
    pointsLeft_append_castAdd_left, pointsLeft_append_castAdd_right,
    sign_append_castAdd, intersectionIndex_append_castAdd, ↓reduceIte,
    Finset.sum_const_zero, add_zero]

/-- Restriction of `tildeGIndex` on `D.append E` to crossings of the right factor `E`. -/
theorem tildeGIndex_append_natAdd (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m)
    (d : Fin m) :
    tildeGIndex (D.append E) (Fin.natAdd n d) =
      phaseRingCast (congrArg Int.natAbs (D.degree_append_natAdd E d).symm)
        (tildeGIndex E d) := by
  simp only [tildeGIndex_def, rightFinset_def, leftFinset_def, Finset.sum_filter, map_sub,
    map_sum, phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar, Fin.sum_univ_add,
    pointsRight_append_natAdd_left, pointsRight_append_natAdd_right,
    pointsLeft_append_natAdd_left, pointsLeft_append_natAdd_right,
    sign_append_natAdd, intersectionIndex_append_natAdd, ↓reduceIte,
    Finset.sum_const_zero, zero_add]

/-- Restriction of `tildeHIndex` on `D.append E` to crossings of the left factor `D`. -/
theorem tildeHIndex_append_castAdd (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m)
    (c : Fin n) :
    tildeHIndex (D.append E) (Fin.castAdd m c) =
      phaseRingCast (congrArg Int.natAbs (D.degree_append_castAdd E c).symm)
        (tildeHIndex D c) := by
  rw [tildeHIndex_eq_if_isLeadLeft, tildeHIndex_eq_if_isLeadLeft, D.isLeadLeft_append_castAdd E c,
    tildeGIndex_append_castAdd D E c]
  cases D.isLeadLeft c <;> simp

/-- Restriction of `tildeHIndex` on `D.append E` to crossings of the right factor `E`. -/
theorem tildeHIndex_append_natAdd (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m)
    (d : Fin m) :
    tildeHIndex (D.append E) (Fin.natAdd n d) =
      phaseRingCast (congrArg Int.natAbs (D.degree_append_natAdd E d).symm)
        (tildeHIndex E d) := by
  rw [tildeHIndex_eq_if_isLeadLeft, tildeHIndex_eq_if_isLeadLeft, D.isLeadLeft_append_natAdd E d,
    tildeGIndex_append_natAdd D E d]
  cases E.isLeadLeft d <;> simp

/-- Product additivity for `fourPhaseB`: `B_{D₁D₂}(x, v) = B_{D₁}(x, v) + B_{D₂}(x, v)`. -/
theorem fourPhaseB_append (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m) :
    fourPhaseB (D.append E) = fourPhaseB D + fourPhaseB E := by
  refine coloringAllowedInvariant_single_append
    (fun G c => ofPhaseRing (G.gIndex c)) D E (fun c => ?_) (fun d => ?_)
  · rw [D.gIndex_append_castAdd E c, ofPhaseRing_phaseRingCast]
  · rw [D.gIndex_append_natAdd E d, ofPhaseRing_phaseRingCast]

/-- Product additivity for `fourPhaseC`: `C_{D₁D₂}(x, v) = C_{D₁}(x, v) + C_{D₂}(x, v)`. -/
theorem fourPhaseC_append (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m) :
    fourPhaseC (D.append E) = fourPhaseC D + fourPhaseC E := by
  refine coloringAllowedInvariant_single_append
    (fun G c => ofPhaseRing (hIndex G c)) D E (fun c => ?_) (fun d => ?_)
  · rw [hIndex_append_castAdd D E c, ofPhaseRing_phaseRingCast]
  · rw [hIndex_append_natAdd D E d, ofPhaseRing_phaseRingCast]

/-- Product additivity for `fourPhaseTildeB`:
`\widetilde{B}_{D₁D₂}(x, v) = \widetilde{B}_{D₁}(x, v) + \widetilde{B}_{D₂}(x, v)`. -/
theorem fourPhaseTildeB_append (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m) :
    fourPhaseTildeB (D.append E) = fourPhaseTildeB D + fourPhaseTildeB E := by
  refine coloringAllowedInvariant_single_append
    (fun G c => ofPhaseRing (tildeGIndex G c)) D E (fun c => ?_) (fun d => ?_)
  · rw [tildeGIndex_append_castAdd D E c, ofPhaseRing_phaseRingCast]
  · rw [tildeGIndex_append_natAdd D E d, ofPhaseRing_phaseRingCast]

/-- Product additivity for `fourPhaseTildeC`:
`\widetilde{C}_{D₁D₂}(x, v) = \widetilde{C}_{D₁}(x, v) + \widetilde{C}_{D₂}(x, v)`. -/
theorem fourPhaseTildeC_append (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m) :
    fourPhaseTildeC (D.append E) = fourPhaseTildeC D + fourPhaseTildeC E := by
  refine coloringAllowedInvariant_single_append
    (fun G c => ofPhaseRing (tildeHIndex G c)) D E (fun c => ?_) (fun d => ?_)
  · rw [tildeHIndex_append_castAdd D E c, ofPhaseRing_phaseRingCast]
  · rw [tildeHIndex_append_natAdd D E d, ofPhaseRing_phaseRingCast]

end Append

/-! ### Homotopy Invariance of `fourPhaseC` — Proposition 4.2 & Corollary 4.3 -/

section Homotopy

private theorem hIndex_flipCrossing_self (D : BasedOrientedGaussCode n) (c₀ : Fin n) :
    hIndex (D.flipCrossing c₀) c₀ =
      phaseRingCast (D.natAbs_degree_flipCrossing c₀ c₀) (hIndex D c₀) := by
  rw [hIndex_def, hIndex_def, leadOutFinset_def, leadOutFinset_def,
    leadInFinset_def, leadInFinset_def]
  simp only [Finset.sum_filter, map_sub, map_sum, phaseRingCast_ite_zero, map_zsmul,
    phaseRingCast_phaseVar]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> by_cases he : e = c₀
  · subst he; simp
  · simp [pointsOutOfLead_def, he, D.degree_flipCrossing]
  · subst he; simp
  · simp [pointsIntoLead_def, he, D.degree_flipCrossing]

private theorem hIndex_flipCrossing_ne (D : BasedOrientedGaussCode n) {c₀ c : Fin n}
    (hc : c ≠ c₀) :
    hIndex (D.flipCrossing c₀) c =
      phaseRingCast (D.natAbs_degree_flipCrossing c₀ c) (hIndex D c) := by
  rw [hIndex_eq_if_isLeadLeft, hIndex_eq_if_isLeadLeft, D.isLeadLeft_flipCrossing_ne hc,
    D.gIndex_flipCrossing_ne hc]
  cases D.isLeadLeft c <;> simp

/-- Under a single-crossing change at `c₀`, `hIndex` is preserved at every crossing `c`. -/
theorem hIndex_flipCrossing (D : BasedOrientedGaussCode n) (c₀ c : Fin n) :
    hIndex (D.flipCrossing c₀) c =
      phaseRingCast (D.natAbs_degree_flipCrossing c₀ c) (hIndex D c) := by
  by_cases hc : c = c₀
  · subst hc; exact hIndex_flipCrossing_self D c
  · exact hIndex_flipCrossing_ne D hc

/-- Under a single-crossing change at `c₀`, `fourPhaseC` is invariant. -/
theorem fourPhaseC_flipCrossing (D : BasedOrientedGaussCode n) (c₀ : Fin n) :
    fourPhaseC (D.flipCrossing c₀) = fourPhaseC D := by
  rw [fourPhaseC_def, fourPhaseC_def, coloringAllowedInvariant_def, coloringAllowedInvariant_def]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coloringNumber_flipCrossing, hIndex_flipCrossing, ofPhaseRing_phaseRingCast]

private theorem over_flipCrossing (D : BasedOrientedGaussCode n) (c₀ : Fin n)
    (i : Fin (2 * n)) :
    (D.flipCrossing c₀).over i =
      if D.visit i = c₀ then !D.over i else D.over i := by
  by_cases hv : D.visit i = c₀
  · cases ho : D.over i
    · have hi : i = D.underVisit c₀ := eq_underVisit_iff.mpr ⟨hv, ho⟩
      have hov : (D.flipCrossing c₀).overVisit c₀ = D.underVisit c₀ := by simp
      conv_lhs => rw [hi, ← hov, (D.flipCrossing c₀).over_overVisit c₀]
      simp [hv]
    · have hi : i = D.overVisit c₀ := eq_overVisit_iff.mpr ⟨hv, ho⟩
      have huv : (D.flipCrossing c₀).underVisit c₀ = D.overVisit c₀ := by simp
      conv_lhs => rw [hi, ← huv, (D.flipCrossing c₀).over_underVisit c₀]
      simp [hv]
  · cases ho : D.over i
    · have hi : i = D.underVisit (D.visit i) := eq_underVisit_iff.mpr ⟨rfl, ho⟩
      have huv : (D.flipCrossing c₀).underVisit (D.visit i) = D.underVisit (D.visit i) := by
        simp [hv]
      conv_lhs => rw [hi, ← huv, (D.flipCrossing c₀).over_underVisit (D.visit i)]
      simp [hv]
    · have hi : i = D.overVisit (D.visit i) := eq_overVisit_iff.mpr ⟨rfl, ho⟩
      have hov : (D.flipCrossing c₀).overVisit (D.visit i) = D.overVisit (D.visit i) := by
        simp [hv]
      conv_lhs => rw [hi, ← hov, (D.flipCrossing c₀).over_overVisit (D.visit i)]
      simp [hv]

private def fastFaceStep {n : ℕ} (hn : 0 < n) (y : Fin (4 * n) ⊕ Bool) : Fin (4 * n) ⊕ Bool :=
  match y with
  | Sum.inr false => Sum.inl ⟨0, by omega⟩
  | Sum.inr true => Sum.inl ⟨4 * n - 1, by omega⟩
  | Sum.inl u =>
    if u.val = 0 then Sum.inr false
    else if u.val = 4 * n - 1 then Sum.inr true
    else
      let p1 : Fin (2 * n) := ⟨u.val / 2, by omega⟩
      let p2 : Bool := decide (u.val % 2 = 1)
      if p2 = false then
        let prev : Fin (2 * n) := ⟨if p1.val = 0 then 2 * n - 1 else p1.val - 1, by
          split_ifs <;> omega⟩
        Sum.inl ⟨2 * prev.val + 1, by omega⟩
      else
        let next : Fin (2 * n) := ⟨(p1.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
        Sum.inl ⟨2 * next.val, by omega⟩

private theorem fastFacePermFun_flipCrossing {n : ℕ} (hn : 0 < n)
    (D : BasedOrientedGaussCode n) (c₀ : Fin n) (x : Fin (4 * n) ⊕ Bool) :
    fastFacePermFun hn (D.flipCrossing c₀) x = fastFacePermFun hn D x := by
  cases x with
  | inr b =>
    rw [fastFacePermFun_def, fastFacePermFun_def]
  | inl u =>
    rw [fastFacePermFun_def, fastFacePermFun_def]
    set p1 : Fin (2 * n) := ⟨u.val / 2, by omega⟩
    have hnb :
        (if decide (u.val % 2 = 1) = false then
          if (D.flipCrossing c₀).over p1 then
            !(decide ((D.flipCrossing c₀).sign ((D.flipCrossing c₀).visit p1) = 1))
          else decide ((D.flipCrossing c₀).sign ((D.flipCrossing c₀).visit p1) = 1)
        else
          if (D.flipCrossing c₀).over p1 then
            decide ((D.flipCrossing c₀).sign ((D.flipCrossing c₀).visit p1) = 1)
          else !(decide ((D.flipCrossing c₀).sign ((D.flipCrossing c₀).visit p1) = 1))) =
        (if decide (u.val % 2 = 1) = false then
          if D.over p1 then !(decide (D.sign (D.visit p1) = 1))
          else decide (D.sign (D.visit p1) = 1)
        else
          if D.over p1 then decide (D.sign (D.visit p1) = 1)
          else !(decide (D.sign (D.visit p1) = 1))) := by
      rw [D.visit_flipCrossing c₀, over_flipCrossing D c₀ p1,
        D.sign_flipCrossing c₀ (D.visit p1)]
      by_cases hv : D.visit p1 = c₀
      · rcases Int.units_eq_one_or (D.sign c₀) with hs | hs <;>
          cases D.over p1 <;> cases decide (u.val % 2 = 1) <;> simp [hv, hs]
      · simp [hv]
    refine congrArg (fastFaceStep hn) (congrArg Sum.inl (Fin.ext ?_))
    dsimp only
    rw [D.partner_flipCrossing c₀, hnb]

/-- Crossing changes preserve planarity of a knotoid diagram (`knotoidFaceCount` is unchanged). -/
theorem isPlanarKnotoid_flipCrossing (D : BasedOrientedGaussCode n) (c₀ : Fin n) :
    IsPlanarKnotoid (D.flipCrossing c₀) ↔ IsPlanarKnotoid D := by
  by_cases hn : 0 < n
  · have hperm : knotoidFacePerm hn (D.flipCrossing c₀) = knotoidFacePerm hn D := by
      ext x
      rw [knotoidFacePermFun_eq, knotoidFacePermFun_eq, knotoidFacePermFun_eq_fast,
        knotoidFacePermFun_eq_fast, fastFacePermFun_flipCrossing]
    rw [IsPlanarKnotoid_def, IsPlanarKnotoid_def, knotoidFaceCount_def, knotoidFaceCount_def,
      dite_eq_left hn, dite_eq_left hn, hperm]
  · exact Fin.elim0 ⟨c₀.val, by omega⟩

/-- Homotopy invariance of `fourPhaseC`: homotopic planar knotoid diagrams have equal `fourPhaseC`
polynomials. -/
theorem fourPhaseC_eq_of_knotoidHomotopy {D : BasedOrientedGaussCode n}
    {D' : BasedOrientedGaussCode m} (h : KnotoidHomotopy D D') :
    fourPhaseC D = fourPhaseC D' := by
  refine Relation.EqvGen.rec
    (motive := fun a b (_ : Relation.EqvGen HomotopyStep a b) =>
      fourPhaseC a.2 = fourPhaseC b.2) ?_ (fun _ => rfl) (fun _ _ _ ih => ih.symm)
    (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2) h
  rintro a b (⟨hR⟩ | ⟨D₀, c₀, _, _⟩)
  · exact coloringAllowedInvariant_eq_of_planarReidemeisterStep
      isColoringAllowed_ofPhaseRing_hIndex.single hR
  · exact (fourPhaseC_flipCrossing D₀ c₀).symm

/-- Vanishing of `fourPhaseC` on planar knotoid diagrams homotopic to the trivial knotoid
diagram. -/
theorem fourPhaseC_eq_zero_of_knotoidHomotopy_empty {D : BasedOrientedGaussCode n}
    (h : KnotoidHomotopy D BasedOrientedGaussCode.empty) :
    fourPhaseC D = 0 :=
  (fourPhaseC_eq_of_knotoidHomotopy h).trans
    (fourPhaseC_eq_zero_of_isZeroHeight _ isZeroHeight_empty)

end Homotopy

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

private theorem isPlanarKnotoid_of_cycles1 (D : BasedOrientedGaussCode 1)
    (rep : Fin 2 → Fin 4 ⊕ Bool) (len : Fin 2 → ℕ)
    (hlen : ∀ i, 0 < len i) (hle : ∀ i, len i ≤ 5)
    (hper : ∀ i : Fin 2, (fastFacePermFun (by decide : 0 < 1) D)^[len i] (rep i) = rep i)
    (hdisj : ∀ i j : Fin 2, ∀ k : Fin 5, k.val < len j →
      (fastFacePermFun (by decide : 0 < 1) D)^[k.val] (rep j) = rep i → i = j)
    (hcov1 : ∀ u : Fin 4, ∃ i : Fin 2, ∃ k : Fin 5,
      k.val < len i ∧ (fastFacePermFun (by decide : 0 < 1) D)^[k.val] (rep i) = .inl u)
    (hcov2 : ∀ b : Bool, ∃ i : Fin 2, ∃ k : Fin 5,
      k.val < len i ∧ (fastFacePermFun (by decide : 0 < 1) D)^[k.val] (rep i) = .inr b) :
    IsPlanarKnotoid D := by
  refine isPlanarKnotoid_of_fastCycles (by decide) D rep len hlen hper
    (fun i j k hk h => hdisj i j ⟨k, lt_of_lt_of_le hk (hle j)⟩ hk h) ?_
  rintro (u | b)
  · obtain ⟨i, k, hk, h⟩ := hcov1 u; exact ⟨i, k.val, hk, h⟩
  · obtain ⟨i, k, hk, h⟩ := hcov2 b; exact ⟨i, k.val, hk, h⟩

private theorem isPlanarKnotoid_of_cycles2 (D : BasedOrientedGaussCode 2)
    (rep : Fin 3 → Fin 8 ⊕ Bool) (len : Fin 3 → ℕ)
    (hlen : ∀ i, 0 < len i) (hle : ∀ i, len i ≤ 4)
    (hper : ∀ i : Fin 3, (fastFacePermFun (by decide : 0 < 2) D)^[len i] (rep i) = rep i)
    (hdisj : ∀ i j : Fin 3, ∀ k : Fin 4, k.val < len j →
      (fastFacePermFun (by decide : 0 < 2) D)^[k.val] (rep j) = rep i → i = j)
    (hcov1 : ∀ u : Fin 8, ∃ i : Fin 3, ∃ k : Fin 4,
      k.val < len i ∧ (fastFacePermFun (by decide : 0 < 2) D)^[k.val] (rep i) = .inl u)
    (hcov2 : ∀ b : Bool, ∃ i : Fin 3, ∃ k : Fin 4,
      k.val < len i ∧ (fastFacePermFun (by decide : 0 < 2) D)^[k.val] (rep i) = .inr b) :
    IsPlanarKnotoid D := by
  refine isPlanarKnotoid_of_fastCycles (by decide) D rep len hlen hper
    (fun i j k hk h => hdisj i j ⟨k, lt_of_lt_of_le hk (hle j)⟩ hk h) ?_
  rintro (u | b)
  · obtain ⟨i, k, hk, h⟩ := hcov1 u; exact ⟨i, k.val, hk, h⟩
  · obtain ⟨i, k, hk, h⟩ := hcov2 b; exact ⟨i, k.val, hk, h⟩

private def kinkPartner : Fin 2 → Fin 2 := ![1, 0]

private def positiveKinkRev : BasedOrientedGaussCode 1 where
  visit := ![0, 0]
  over := ![false, true]
  sign := ![1]
  partner := ⟨⟨kinkPartner, kinkPartner,
    fun i => by revert i; decide, fun i => by revert i; decide⟩,
    isPerfectMatching_iff.mpr ⟨fun i => by revert i; decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide

private def positiveKinkMirror : BasedOrientedGaussCode 1 where
  visit := ![0, 0]
  over := ![false, true]
  sign := ![-1]
  partner := ⟨⟨kinkPartner, kinkPartner,
    fun i => by revert i; decide, fun i => by revert i; decide⟩,
    isPerfectMatching_iff.mpr ⟨fun i => by revert i; decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide

private theorem eq_empty_insertKink_of_data (D : BasedOrientedGaussCode 1) (o : Bool) (s : ℤˣ)
    (hv0 : D.visit 0 = 0) (hv1 : D.visit 1 = 0)
    (ho0 : D.over 0 = o) (ho1 : D.over 1 = !o) (hs : D.sign 0 = s) :
    D = BasedOrientedGaussCode.empty.insertKink 0 o s := by
  have h0 : (kinkVisitEquiv 0 0 (.inr 0) : Fin 2) = 0 := by
    ext; rw [kinkVisitEquiv_apply_inr_val]; rfl
  have h1 : (kinkVisitEquiv 0 0 (.inr 1) : Fin 2) = 1 := by
    ext; rw [kinkVisitEquiv_apply_inr_val]; rfl
  refine BasedOrientedGaussCode.ext ?_ ?_ ?_
  · funext i; fin_cases i
    · change D.visit 0 = (BasedOrientedGaussCode.empty.insertKink 0 o s).visit 0
      conv_rhs => rw [← h0, visit_insertKink_inr]
      exact hv0
    · change D.visit 1 = (BasedOrientedGaussCode.empty.insertKink 0 o s).visit 1
      conv_rhs => rw [← h1, visit_insertKink_inr]
      exact hv1
  · funext i; fin_cases i
    · change D.over 0 = (BasedOrientedGaussCode.empty.insertKink 0 o s).over 0
      conv_rhs => rw [← h0, over_insertKink_inr_zero]
      exact ho0
    · change D.over 1 = (BasedOrientedGaussCode.empty.insertKink 0 o s).over 1
      conv_rhs => rw [← h1, over_insertKink_inr_one]
      exact ho1
  · funext c; fin_cases c
    change D.sign 0 = (BasedOrientedGaussCode.empty.insertKink 0 o s).sign 0
    rw [hs]
    exact (sign_insertKink_last BasedOrientedGaussCode.empty 0 o s).symm

private theorem positiveKink_eq_insertKink :
    positiveKink = BasedOrientedGaussCode.empty.insertKink 0 true 1 :=
  eq_empty_insertKink_of_data positiveKink true 1
    (by simp) (by simp) (by simp) (by simp) (by simp)

private theorem positiveKinkRev_eq_insertKink :
    positiveKinkRev = BasedOrientedGaussCode.empty.insertKink 0 false 1 :=
  eq_empty_insertKink_of_data positiveKinkRev false 1 rfl rfl rfl rfl rfl

private theorem positiveKinkMirror_eq_insertKink :
    positiveKinkMirror = BasedOrientedGaussCode.empty.insertKink 0 false (-1) :=
  eq_empty_insertKink_of_data positiveKinkMirror false (-1) rfl rfl rfl rfl rfl

private theorem positiveKink_reverse_eq : positiveKink.reverse = positiveKinkRev := by
  refine BasedOrientedGaussCode.ext ?_ ?_ ?_
  · funext i; fin_cases i <;> simp only [visit_reverse, visit_positiveKink] <;> decide
  · funext i; fin_cases i <;> simp only [over_reverse, over_positiveKink] <;> decide
  · funext c; fin_cases c; simp only [sign_reverse, sign_positiveKink]; decide

private theorem positiveKink_verticalMirror_eq :
    positiveKink.verticalMirror = positiveKinkMirror := by
  refine BasedOrientedGaussCode.ext ?_ ?_ ?_
  · funext i; fin_cases i <;> simp only [visit_verticalMirror, visit_positiveKink] <;> decide
  · funext i; fin_cases i <;> simp only [over_verticalMirror, over_positiveKink] <;> decide
  · funext c; fin_cases c; simp only [sign_verticalMirror, sign_positiveKink]; decide

private theorem isPlanarKnotoid_positiveKink : IsPlanarKnotoid positiveKink := by
  have hk : positiveKink = positiveKinkRev.reverse := by
    rw [← positiveKink_reverse_eq, reverse_reverse]
  -- Check directly on a transparent copy of `positiveKink` with decidable fields.
  have hcopy : positiveKink =
      (⟨![0, 0], ![true, false], ![1],
        ⟨⟨kinkPartner, kinkPartner, fun i => by revert i; decide, fun i => by revert i; decide⟩,
          isPerfectMatching_iff.mpr ⟨fun i => by revert i; decide, by decide⟩⟩,
        by decide, by decide⟩ : BasedOrientedGaussCode 1) := by
    refine BasedOrientedGaussCode.ext ?_ ?_ ?_
    · funext i; fin_cases i <;> simp [visit_positiveKink]
    · funext i; fin_cases i <;> simp [over_positiveKink]
    · funext c; fin_cases c; simp [sign_positiveKink]
  rw [hcopy]
  exact isPlanarKnotoid_of_cycles1 _ ![.inl 0, .inl 2] ![5, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem isPlanarKnotoid_positiveKinkRev : IsPlanarKnotoid positiveKinkRev :=
  isPlanarKnotoid_of_cycles1 positiveKinkRev ![.inl 0, .inl 1] ![5, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem isPlanarKnotoid_positiveKinkMirror : IsPlanarKnotoid positiveKinkMirror :=
  isPlanarKnotoid_of_cycles1 positiveKinkMirror ![.inl 0, .inl 2] ![5, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def knotoid21Partner : Fin 4 → Fin 4 := ![2, 3, 0, 1]

private def knotoid21 : BasedOrientedGaussCode 2 where
  visit := ![0, 1, 0, 1]
  over := ![true, false, false, true]
  sign := ![1, 1]
  partner := ⟨⟨knotoid21Partner, knotoid21Partner,
    fun i => by revert i; decide, fun i => by revert i; decide⟩,
    isPerfectMatching_iff.mpr ⟨fun i => by revert i; decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide

private def knotoid21Rev : BasedOrientedGaussCode 2 where
  visit := ![1, 0, 1, 0]
  over := ![true, false, false, true]
  sign := ![1, 1]
  partner := ⟨⟨knotoid21Partner, knotoid21Partner,
    fun i => by revert i; decide, fun i => by revert i; decide⟩,
    isPerfectMatching_iff.mpr ⟨fun i => by revert i; decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide

private theorem knotoid21_reverse_eq : knotoid21.reverse = knotoid21Rev := by
  refine BasedOrientedGaussCode.ext ?_ ?_ ?_
  · funext i; fin_cases i <;> simp [visit_reverse, knotoid21, knotoid21Rev]
  · funext i; fin_cases i <;> simp [over_reverse, knotoid21, knotoid21Rev]
  · funext c; fin_cases c <;> simp [sign_reverse, knotoid21, knotoid21Rev]

private theorem knotoid21Rev_eq_relabel :
    knotoid21Rev = knotoid21.relabel (Equiv.swap (0 : Fin 2) 1) := by
  refine BasedOrientedGaussCode.ext ?_ ?_ ?_
  · funext i; fin_cases i <;> simp [visit_relabel, knotoid21, knotoid21Rev]
  · funext i; fin_cases i <;> simp [over_relabel, knotoid21, knotoid21Rev]
  · funext c; fin_cases c <;> simp [sign_relabel, knotoid21, knotoid21Rev]

private theorem isPlanarKnotoid_knotoid21 : IsPlanarKnotoid knotoid21 :=
  isPlanarKnotoid_of_cycles2 knotoid21 ![.inl 0, .inl 1, .inl 2] ![4, 2, 4]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem isPlanarKnotoid_knotoid21Rev : IsPlanarKnotoid knotoid21Rev :=
  isPlanarKnotoid_of_cycles2 knotoid21Rev ![.inl 0, .inl 1, .inl 2] ![4, 2, 4]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def virtual2 : BasedOrientedGaussCode 2 where
  visit := ![0, 1, 0, 1]
  over := ![true, true, false, false]
  sign := ![1, 1]
  partner := ⟨⟨knotoid21Partner, knotoid21Partner,
    fun i => by revert i; decide, fun i => by revert i; decide⟩,
    isPerfectMatching_iff.mpr ⟨fun i => by revert i; decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide

private theorem fourPhaseB_knotoid21_ne_zero : fourPhaseB knotoid21 ≠ 0 := by
  have hov : ∀ c : Fin 2, knotoid21.overVisit c = ![0, 3] c := fun c =>
    overVisit_eq_of_visit_of_over (by revert c; decide) (by revert c; decide)
  have huv : ∀ c : Fin 2, knotoid21.underVisit c = ![2, 1] c := fun c =>
    underVisit_eq_of_visit_of_not_over (by revert c; decide) (by revert c; decide)
  have hd0 : knotoid21.degree 0 = 1 := by
    have hp0 : ¬ knotoid21.pointsRight 0 0 := knotoid21.not_pointsRight_self 0
    have hl0 : ¬ knotoid21.pointsLeft 0 0 := knotoid21.not_pointsLeft_self 0
    have hp1 : knotoid21.pointsRight 0 1 := by
      simp [pointsRight_def, isLeadLeft_def, pointsOutOfLead_def, inInterior_def,
        inExterior_def, firstVisit_def, secondVisit_def, hov, huv]
    have hl1 : ¬ knotoid21.pointsLeft 0 1 := knotoid21.not_pointsLeft_of_pointsRight hp1
    rw [knotoid21.degree_eq_sum_sign, rightFinset_def, leftFinset_def, Finset.sum_filter,
      Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hp0, hl0, hp1, hl1, ↓reduceIte]
    rfl
  have hd1 : knotoid21.degree 1 = -1 := by
    have hp1 : ¬ knotoid21.pointsRight 1 1 := knotoid21.not_pointsRight_self 1
    have hl1 : ¬ knotoid21.pointsLeft 1 1 := knotoid21.not_pointsLeft_self 1
    have hp0 : ¬ knotoid21.pointsRight 1 0 := by
      simp [pointsRight_def, isLeadLeft_def, pointsIntoLead_def, inInterior_def,
        inExterior_def, firstVisit_def, secondVisit_def, hov, huv]
    have hl0 : knotoid21.pointsLeft 1 0 := by
      simp [pointsLeft_def, isLeadLeft_def, pointsOutOfLead_def, inInterior_def,
        inExterior_def, firstVisit_def, secondVisit_def, hov, huv]
    rw [knotoid21.degree_eq_sum_sign, rightFinset_def, leftFinset_def, Finset.sum_filter,
      Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hp1, hl1, hp0, hl0, ↓reduceIte]
    rfl
  have hu0 : coloringNumber knotoid21 0 = 1 := by
    rw [coloringNumber_eq_degree_mul_sign, hd0]; rfl
  have hu1 : coloringNumber knotoid21 1 = -1 := by
    rw [coloringNumber_eq_degree_mul_sign, hd1]; rfl
  intro h0
  have hp : polyF knotoid21 = 0 := by
    rw [← mapExponent_phaseValueEvalOne_fourPhaseB, h0, map_zero]
  have hc : (polyF knotoid21).coeff 1 = 0 := by rw [hp, AddMonoidAlgebra.coeff_zero]; rfl
  rw [polyF_def, coloringAllowedInvariant_def, Fin.sum_univ_two, hu0, hu1] at hc
  simp only [one_smul, neg_smul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
    AddMonoidAlgebra.coeff_single, hd0, hd1] at hc
  norm_num at hc

private theorem fourPhaseC_virtual2_ne_zero : fourPhaseC virtual2 ≠ 0 := by
  have hov : ∀ c : Fin 2, virtual2.overVisit c = ![0, 1] c := fun c =>
    overVisit_eq_of_visit_of_over (by revert c; decide) (by revert c; decide)
  have huv : ∀ c : Fin 2, virtual2.underVisit c = ![2, 3] c := fun c =>
    underVisit_eq_of_visit_of_not_over (by revert c; decide) (by revert c; decide)
  have hi0 : virtual2.intersectionIndex 0 = -1 := by
    have hpo0 : ¬ virtual2.pointsOutOfLead 0 0 := virtual2.not_pointsOutOfLead_self 0
    have hpi0 : ¬ virtual2.pointsIntoLead 0 0 := virtual2.not_pointsIntoLead_self 0
    have hpo1 : ¬ virtual2.pointsOutOfLead 0 1 := by
      simp [pointsOutOfLead_def, inInterior_def, inExterior_def, firstVisit_def,
        secondVisit_def, hov, huv]
    have hpi1 : virtual2.pointsIntoLead 0 1 := by
      simp [pointsIntoLead_def, inInterior_def, inExterior_def, firstVisit_def,
        secondVisit_def, hov, huv]
    rw [virtual2.intersectionIndex_def, leadOutFinset_def, leadInFinset_def,
      Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hpo0, hpi0, hpo1, hpi1, ↓reduceIte]
    rfl
  have hi1 : virtual2.intersectionIndex 1 = 1 := by
    have hpo1 : ¬ virtual2.pointsOutOfLead 1 1 := virtual2.not_pointsOutOfLead_self 1
    have hpi1 : ¬ virtual2.pointsIntoLead 1 1 := virtual2.not_pointsIntoLead_self 1
    have hpo0 : virtual2.pointsOutOfLead 1 0 := by
      simp [pointsOutOfLead_def, inInterior_def, inExterior_def, firstVisit_def,
        secondVisit_def, hov, huv]
    have hpi0 : ¬ virtual2.pointsIntoLead 1 0 :=
      fun h => virtual2.not_pointsOutOfLead_of_pointsIntoLead h hpo0
    rw [virtual2.intersectionIndex_def, leadOutFinset_def, leadInFinset_def,
      Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hpo1, hpi1, hpo0, hpi0, ↓reduceIte]
    rfl
  have hu0 : coloringNumber virtual2 0 = -1 := by
    rw [coloringNumber_eq_degree_mul_sign, virtual2.degree_eq_if_isLeadLeft]
    have hll0 : virtual2.isLeadLeft 0 = true := by simp [isLeadLeft_def, hov, huv]
    simp only [hll0, hi0, ↓reduceIte]
    rfl
  have hu1 : coloringNumber virtual2 1 = 1 := by
    rw [coloringNumber_eq_degree_mul_sign, virtual2.degree_eq_if_isLeadLeft]
    have hll1 : virtual2.isLeadLeft 1 = true := by simp [isLeadLeft_def, hov, huv]
    simp only [hll1, hi1, ↓reduceIte]
    rfl
  intro h0
  have hp : polyG virtual2 = 0 := by
    rw [← mapExponent_phaseValueEvalOne_fourPhaseC, h0, map_zero]
  have hc : (polyG virtual2).coeff 1 = 0 := by rw [hp, AddMonoidAlgebra.coeff_zero]; rfl
  rw [polyG_def, coloringAllowedInvariant_def, Fin.sum_univ_two, hu0, hu1] at hc
  simp only [one_smul, neg_smul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
    AddMonoidAlgebra.coeff_single, hi0, hi1] at hc
  norm_num at hc

private def ref2CopyPartner : Fin 16 → Fin 16 :=
  ![10, 8, 6, 13, 15, 14, 2, 12, 1, 11, 0, 9, 7, 3, 5, 4]

private def ref2Copy : BasedOrientedGaussCode 8 where
  visit := ![7, 3, 1, 2, 4, 0, 1, 5, 3, 6, 7, 6, 5, 2, 0, 4]
  over := ![true, false, true, true, false, false, false, false,
    true, false, false, true, true, false, true, true]
  sign := ![1, -1, 1, 1, -1, -1, -1, -1]
  partner := ⟨⟨ref2CopyPartner, ref2CopyPartner,
    fun i => by revert i; decide, fun i => by revert i; decide⟩,
    isPerfectMatching_iff.mpr ⟨fun i => by revert i; decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide

private def ref2CopyRep : Fin 9 → Fin 32 ⊕ Bool :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 10]

private def ref2CopyLen : Fin 9 → ℕ := ![4, 4, 3, 6, 4, 3, 3, 5, 2]

private theorem isPlanarKnotoid_ref2Copy : IsPlanarKnotoid ref2Copy := by
  refine isPlanarKnotoid_of_fastCycles (by decide) ref2Copy ref2CopyRep ref2CopyLen
    (by decide) (by decide) (fun i j k hk h => (by decide : ∀ i j : Fin 9, ∀ k : Fin 6,
      k.val < ref2CopyLen j →
      (fastFacePermFun (by decide : 0 < 8) ref2Copy)^[k.val] (ref2CopyRep j) =
        ref2CopyRep i → i = j) i j ⟨k, lt_of_lt_of_le hk ((by decide : ∀ i, ref2CopyLen i ≤ 6) j)⟩
      hk h) ?_
  rintro (u | b)
  · obtain ⟨i, k, hk, h⟩ := (by decide : ∀ u : Fin 32, ∃ i : Fin 9, ∃ k : Fin 6,
      k.val < ref2CopyLen i ∧
      (fastFacePermFun (by decide : 0 < 8) ref2Copy)^[k.val] (ref2CopyRep i) = .inl u) u
    exact ⟨i, k.val, hk, h⟩
  · obtain ⟨i, k, hk, h⟩ := (by decide : ∀ b : Bool, ∃ i : Fin 9, ∃ k : Fin 6,
      k.val < ref2CopyLen i ∧
      (fastFacePermFun (by decide : 0 < 8) ref2Copy)^[k.val] (ref2CopyRep i) = .inr b) b
    exact ⟨i, k.val, hk, h⟩

private def finSum8 {α : Type*} [Add α] [Zero α] : ∀ (k : ℕ), (Fin k → α) → α
  | 0, _ => 0
  | k + 1, f => finSum8 k (fun i => f i.castSucc) + f (Fin.last k)

private theorem sum_eq_finSum8 {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin k → α) :
    ∑ i : Fin k, f i = finSum8 k f := by
  induction k with
  | zero => simp [finSum8]
  | succ k ih => rw [Fin.sum_univ_castSucc, ih]; rfl

private theorem fourPhaseB_ref2Copy_ne_zero : fourPhaseB ref2Copy ≠ 0 := by
  let ov : Fin 8 → Fin 16 := ![14, 2, 3, 8, 15, 12, 11, 0]
  let uv : Fin 8 → Fin 16 := ![5, 6, 13, 1, 4, 7, 9, 10]
  have hov : ∀ c : Fin 8, ref2Copy.overVisit c = ov c := fun c =>
    overVisit_eq_of_visit_of_over (by revert c; decide) (by revert c; decide)
  have huv : ∀ c : Fin 8, ref2Copy.underVisit c = uv c := fun c =>
    underVisit_eq_of_visit_of_not_over (by revert c; decide) (by revert c; decide)
  let ptsIn : Fin 8 → Fin 8 → Bool := fun c e =>
    decide ((min (ov c) (uv c) < ov e ∧ ov e < max (ov c) (uv c)) ∧
      (uv e < min (ov c) (uv c) ∨ max (ov c) (uv c) < uv e))
  let ptsOut : Fin 8 → Fin 8 → Bool := fun c e =>
    decide ((ov e < min (ov c) (uv c) ∨ max (ov c) (uv c) < ov e) ∧
      (min (ov c) (uv c) < uv e ∧ uv e < max (ov c) (uv c)))
  let deg : Fin 8 → ℤ := fun c => finSum8 8 fun e =>
    let r := if decide (ov c < uv c) then ptsOut c e else ptsIn c e
    let l := if decide (ov c < uv c) then ptsIn c e else ptsOut c e
    (if r then ((ref2Copy.sign e : ℤˣ) : ℤ) else 0) -
      (if l then ((ref2Copy.sign e : ℤˣ) : ℤ) else 0)
  have hdeg : ∀ c : Fin 8, ref2Copy.degree c = deg c := by
    intro c
    have hl : ref2Copy.isLeadLeft c = decide (ov c < uv c) := by
      simp [isLeadLeft_def, hov, huv]
    have hpi : ∀ e, ref2Copy.pointsIntoLead c e ↔ ptsIn c e = true := fun e => by
      simp [pointsIntoLead_def, inInterior_def, inExterior_def, firstVisit_def,
        secondVisit_def, ptsIn, hov, huv]
    have hpo : ∀ e, ref2Copy.pointsOutOfLead c e ↔ ptsOut c e = true := fun e => by
      simp [pointsOutOfLead_def, inInterior_def, inExterior_def, firstVisit_def,
        secondVisit_def, ptsOut, hov, huv]
    have hpr : ∀ e, ref2Copy.pointsRight c e ↔
        (if decide (ov c < uv c) then ptsOut c e else ptsIn c e) = true := fun e => by
      rw [pointsRight_def, hl]
      cases decide (ov c < uv c) <;> simp [hpo, hpi]
    have hpl : ∀ e, ref2Copy.pointsLeft c e ↔
        (if decide (ov c < uv c) then ptsIn c e else ptsOut c e) = true := fun e => by
      rw [pointsLeft_def, hl]
      cases decide (ov c < uv c) <;> simp [hpo, hpi]
    rw [ref2Copy.degree_eq_sum_sign, rightFinset_def, leftFinset_def, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_sub_distrib, sum_eq_finSum8]
    congr 1; funext e; simp [hpr, hpl]
  intro h0
  have hp : polyF ref2Copy = 0 := by
    rw [← mapExponent_phaseValueEvalOne_fourPhaseB, h0, map_zero]
  have hc : (polyF ref2Copy).coeff 1 = 0 := by rw [hp, AddMonoidAlgebra.coeff_zero]; rfl
  rw [polyF_def, coloringAllowedInvariant_def] at hc
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hc
  rw [sum_eq_finSum8] at hc
  have hsum : (finSum8 8 fun c => (coloringNumber ref2Copy c •
      AddMonoidAlgebra.single (ref2Copy.degree c) (1 : ℤ)).coeff 1) =
      finSum8 8 fun c => if deg c = 1 then deg c * ((ref2Copy.sign c : ℤˣ) : ℤ) else 0 := by
    congr 1; funext c
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      coloringNumber_eq_degree_mul_sign, hdeg]
    split_ifs <;> simp
  rw [hsum] at hc
  have hval : (finSum8 8 fun c =>
      if deg c = 1 then deg c * ((ref2Copy.sign c : ℤˣ) : ℤ) else 0) = -1 := by
    decide
  omega

/-- Standing-hypothesis non-vacuity witnesses for `IsInvertible`, `IsAmphicheiral`,
`KnotoidHomotopy`, and the 4-phases functions:
1. `knotoid21` (`n = 2`) is planar, invertible, and has `fourPhaseB knotoid21 ≠ 0`;
2. `positiveKink` (`n = 1`) is planar, invertible, amphicheiral, and homotopic to `empty`;
3. `refutationD2` (`n = 8`) is planar with `fourPhaseB refutationD2 ≠ 0` and admits a genuine
   crossing-change homotopy `KnotoidHomotopy refutationD2 (refutationD2.flipCrossing 0)` to a
   distinct planar diagram;
4. `virtual2` (`n = 2`) witnesses `fourPhaseC virtual2 ≠ 0` on `BasedOrientedGaussCode` (no planar
   diagram has `fourPhaseC D ≠ 0`, as `IsPlanarKnotoid` describes spherical diagrams on `S²`). -/
theorem fourPhaseSymmetries_nonvacuous :
    (∃ D : BasedOrientedGaussCode 2,
      IsPlanarKnotoid D ∧ IsInvertible D ∧ fourPhaseB D ≠ 0) ∧
    (∃ D : BasedOrientedGaussCode 1,
      IsPlanarKnotoid D ∧ IsInvertible D ∧ IsAmphicheiral D ∧
        KnotoidHomotopy D BasedOrientedGaussCode.empty) ∧
    (∃ (D D' : BasedOrientedGaussCode 8),
      IsPlanarKnotoid D ∧ IsPlanarKnotoid D' ∧ D ≠ D' ∧
        KnotoidHomotopy D D' ∧ fourPhaseB D ≠ 0) ∧
    (∃ D : BasedOrientedGaussCode 2, fourPhaseC D ≠ 0) := by
  refine ⟨⟨knotoid21, isPlanarKnotoid_knotoid21, ?_, fourPhaseB_knotoid21_ne_zero⟩,
    ⟨positiveKink, isPlanarKnotoid_positiveKink, ?_, ?_, ?_⟩,
    ⟨ref2Copy, ref2Copy.flipCrossing 0, isPlanarKnotoid_ref2Copy,
      (isPlanarKnotoid_flipCrossing ref2Copy 0).mpr isPlanarKnotoid_ref2Copy,
      ?_, ?_, fourPhaseB_ref2Copy_ne_zero⟩,
    ⟨virtual2, fourPhaseC_virtual2_ne_zero⟩⟩
  · rw [IsInvertible_def, knotoid21_reverse_eq]
    exact Relation.EqvGen.rel _ _ (PlanarReidemeisterStep.relabel isPlanarKnotoid_knotoid21
      isPlanarKnotoid_knotoid21Rev ⟨Equiv.swap 0 1, knotoid21Rev_eq_relabel⟩)
  · rw [IsInvertible_def, positiveKink_reverse_eq]
    exact Relation.EqvGen.trans _ ⟨0, BasedOrientedGaussCode.empty⟩ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        (PlanarReidemeisterStep.omega1a isPlanarKnotoid_empty isPlanarKnotoid_positiveKink
          ⟨0, true, positiveKink_eq_insertKink⟩)))
      (Relation.EqvGen.rel _ _
        (PlanarReidemeisterStep.omega1a isPlanarKnotoid_empty isPlanarKnotoid_positiveKinkRev
          ⟨0, false, positiveKinkRev_eq_insertKink⟩))
  · rw [IsAmphicheiral_def, positiveKink_verticalMirror_eq]
    exact Relation.EqvGen.trans _ ⟨0, BasedOrientedGaussCode.empty⟩ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        (PlanarReidemeisterStep.omega1a isPlanarKnotoid_empty isPlanarKnotoid_positiveKink
          ⟨0, true, positiveKink_eq_insertKink⟩)))
      (Relation.EqvGen.rel _ _
        (PlanarReidemeisterStep.omega1b isPlanarKnotoid_empty isPlanarKnotoid_positiveKinkMirror
          ⟨0, false, positiveKinkMirror_eq_insertKink⟩))
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      (HomotopyStep.reidemeister (PlanarReidemeisterStep.omega1a isPlanarKnotoid_empty
        isPlanarKnotoid_positiveKink ⟨0, true, positiveKink_eq_insertKink⟩)))
  · intro heq
    have hs := congrArg (fun D : BasedOrientedGaussCode 8 => D.sign 0) heq
    rw [ref2Copy.sign_flipCrossing 0 0, ite_eq_left_iff.mpr (fun h => (h rfl).elim)] at hs
    have h1 : ref2Copy.sign 0 = 1 := by decide
    rw [h1] at hs
    exact (by decide : (1 : ℤˣ) ≠ -1) hs
  · exact Relation.EqvGen.rel _ _ (HomotopyStep.crossingChange ref2Copy 0
      isPlanarKnotoid_ref2Copy
      ((isPlanarKnotoid_flipCrossing ref2Copy 0).mpr isPlanarKnotoid_ref2Copy))

end NonVacuity

end Papers.arxiv_2606_10362
