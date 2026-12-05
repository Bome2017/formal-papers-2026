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

public import Papers.arxiv_2606_10362.ColoringAllowed
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The 4-Phases Functions: Definition, `v = 1` Specialization, and Reidemeister Invariance

This module formalizes **Definition 4.1** and **Theorem 4.1** of Chen–An–Li (`arXiv:2606.10362v1`):

1. **Definition 4.1**: `fourPhaseB` (`B_D(x, v)`), `fourPhaseC` (`C_D(x, v)`), `fourPhaseTildeB`
   (`\widetilde{B}_D(x, v)`), and `fourPhaseTildeC` (`\widetilde{C}_D(x, v)`), valued in
   `AddMonoidAlgebra ℤ PhaseValue`.
2. **Specialization at `v = 1`**: `mapExponent phaseValueEvalOne` sends `fourPhaseB` and
   `fourPhaseTildeB` to `polyF`, and `fourPhaseC` and `fourPhaseTildeC` to `polyG`.
3. **Theorem 4.1 (positive half)**: `ofPhaseRing (D.gIndex c)` and `ofPhaseRing (hIndex D c)` are
   coloring-allowed functions, hence `fourPhaseB` and `fourPhaseC` are oriented planar knotoid
   invariants (`ReidemeisterEquiv`) and vanish on zero-height diagrams (`IsZeroHeight`).
4. **Formalization note (refutation of `\widetilde{B}` and `\widetilde{C}`)**: invariance
   under `ReidemeisterEquiv` fails in general for `fourPhaseTildeB` and `fourPhaseTildeC`,
   proved via an explicit 8-crossing planar `Ω₃a` pair `(refutationD1, refutationD2)` together
   with the standing-hypothesis non-vacuity witness
   `fourPhaseB refutationD2 ≠ 0 ∧ fourPhaseTildeC refutationD2 ≠ 0`.
-/

public section

namespace Papers.arxiv_2606_10362

open scoped BigOperators
open TauCeti TauCeti.BasedOrientedGaussCode KnotTheory.GaussCode

variable {n m : ℕ}

/-! ### Part 1: Definition 4.1 and `v = 1` Specialization -/

section Definition

/-- **Definition 4.1**: the `$B$-function` `B_D(x, v) = ∑_{c ∈ C(D)} u(c) x^{g_c(v)}`. -/
@[expose] noncomputable def fourPhaseB (D : BasedOrientedGaussCode n) :
    AddMonoidAlgebra ℤ PhaseValue :=
  coloringAllowedInvariant (fun G c => AddMonoidAlgebra.single (ofPhaseRing (G.gIndex c)) (1 : ℤ)) D

/-- Definitional formula for `fourPhaseB`. -/
theorem fourPhaseB_def (D : BasedOrientedGaussCode n) :
    fourPhaseB D = coloringAllowedInvariant
      (fun G c => AddMonoidAlgebra.single (ofPhaseRing (G.gIndex c)) (1 : ℤ)) D :=
  rfl

/-- Direct finite-sum expansion of `fourPhaseB`. -/
theorem fourPhaseB_eq_sum (D : BasedOrientedGaussCode n) :
    fourPhaseB D = ∑ c : Fin n,
      coloringNumber D c • AddMonoidAlgebra.single (ofPhaseRing (D.gIndex c)) (1 : ℤ) :=
  rfl

/-- **Definition 4.1**: the `$C$-function` `C_D(x, v) = ∑_{c ∈ C(D)} u(c) x^{h_c(v)}`. -/
@[expose] noncomputable def fourPhaseC (D : BasedOrientedGaussCode n) :
    AddMonoidAlgebra ℤ PhaseValue :=
  coloringAllowedInvariant (fun G c => AddMonoidAlgebra.single (ofPhaseRing (hIndex G c)) (1 : ℤ)) D

/-- Definitional formula for `fourPhaseC`. -/
theorem fourPhaseC_def (D : BasedOrientedGaussCode n) :
    fourPhaseC D = coloringAllowedInvariant
      (fun G c => AddMonoidAlgebra.single (ofPhaseRing (hIndex G c)) (1 : ℤ)) D :=
  rfl

/-- Direct finite-sum expansion of `fourPhaseC`. -/
theorem fourPhaseC_eq_sum (D : BasedOrientedGaussCode n) :
    fourPhaseC D = ∑ c : Fin n,
      coloringNumber D c • AddMonoidAlgebra.single (ofPhaseRing (hIndex D c)) (1 : ℤ) :=
  rfl

/-- **Definition 4.1**: the `\widetilde{B}`-function
`\widetilde{B}_D(x, v) = ∑_{c ∈ C(D)} u(c) x^{\widetilde{g}_c(v)}`. -/
@[expose] noncomputable def fourPhaseTildeB (D : BasedOrientedGaussCode n) :
    AddMonoidAlgebra ℤ PhaseValue :=
  coloringAllowedInvariant
    (fun G c => AddMonoidAlgebra.single (ofPhaseRing (tildeGIndex G c)) (1 : ℤ)) D

/-- Definitional formula for `fourPhaseTildeB`. -/
theorem fourPhaseTildeB_def (D : BasedOrientedGaussCode n) :
    fourPhaseTildeB D = coloringAllowedInvariant
      (fun G c => AddMonoidAlgebra.single (ofPhaseRing (tildeGIndex G c)) (1 : ℤ)) D :=
  rfl

/-- Direct finite-sum expansion of `fourPhaseTildeB`. -/
theorem fourPhaseTildeB_eq_sum (D : BasedOrientedGaussCode n) :
    fourPhaseTildeB D = ∑ c : Fin n,
      coloringNumber D c • AddMonoidAlgebra.single (ofPhaseRing (tildeGIndex D c)) (1 : ℤ) :=
  rfl

/-- **Definition 4.1**: the `\widetilde{C}`-function
`\widetilde{C}_D(x, v) = ∑_{c ∈ C(D)} u(c) x^{\widetilde{h}_c(v)}`. -/
@[expose] noncomputable def fourPhaseTildeC (D : BasedOrientedGaussCode n) :
    AddMonoidAlgebra ℤ PhaseValue :=
  coloringAllowedInvariant
    (fun G c => AddMonoidAlgebra.single (ofPhaseRing (tildeHIndex G c)) (1 : ℤ)) D

/-- Definitional formula for `fourPhaseTildeC`. -/
theorem fourPhaseTildeC_def (D : BasedOrientedGaussCode n) :
    fourPhaseTildeC D = coloringAllowedInvariant
      (fun G c => AddMonoidAlgebra.single (ofPhaseRing (tildeHIndex G c)) (1 : ℤ)) D :=
  rfl

/-- Direct finite-sum expansion of `fourPhaseTildeC`. -/
theorem fourPhaseTildeC_eq_sum (D : BasedOrientedGaussCode n) :
    fourPhaseTildeC D = ∑ c : Fin n,
      coloringNumber D c • AddMonoidAlgebra.single (ofPhaseRing (tildeHIndex D c)) (1 : ℤ) :=
  rfl

/-- Specializing `fourPhaseB` at `v = 1` recovers `polyF`. -/
theorem mapExponent_phaseValueEvalOne_fourPhaseB (D : BasedOrientedGaussCode n) :
    mapExponent phaseValueEvalOne (fourPhaseB D) = polyF D := by
  rw [fourPhaseB_def, coloringAllowedInvariant_def, polyF_def, coloringAllowedInvariant_def,
    map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mapExponent_zsmul, mapExponent_single, phaseValueEvalOne_ofPhaseRing, phaseRingEvalOne_gIndex]

/-- Specializing `fourPhaseC` at `v = 1` recovers `polyG`. -/
theorem mapExponent_phaseValueEvalOne_fourPhaseC (D : BasedOrientedGaussCode n) :
    mapExponent phaseValueEvalOne (fourPhaseC D) = polyG D := by
  rw [fourPhaseC_def, coloringAllowedInvariant_def, polyG_def, coloringAllowedInvariant_def,
    map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mapExponent_zsmul, mapExponent_single, phaseValueEvalOne_ofPhaseRing, phaseRingEvalOne_hIndex]

/-- Specializing `fourPhaseTildeB` at `v = 1` recovers `polyF`. -/
theorem mapExponent_phaseValueEvalOne_fourPhaseTildeB (D : BasedOrientedGaussCode n) :
    mapExponent phaseValueEvalOne (fourPhaseTildeB D) = polyF D := by
  rw [fourPhaseTildeB_def, coloringAllowedInvariant_def, polyF_def, coloringAllowedInvariant_def,
    map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mapExponent_zsmul, mapExponent_single, phaseValueEvalOne_ofPhaseRing,
    phaseRingEvalOne_tildeGIndex]

/-- Specializing `fourPhaseTildeC` at `v = 1` recovers `polyG`. -/
theorem mapExponent_phaseValueEvalOne_fourPhaseTildeC (D : BasedOrientedGaussCode n) :
    mapExponent phaseValueEvalOne (fourPhaseTildeC D) = polyG D := by
  rw [fourPhaseTildeC_def, coloringAllowedInvariant_def, polyG_def, coloringAllowedInvariant_def,
    map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mapExponent_zsmul, mapExponent_single, phaseValueEvalOne_ofPhaseRing,
    phaseRingEvalOne_tildeHIndex]

end Definition

/-! ### Part 2: Reidemeister Move Laws for `gIndex` and `hIndex`, and Theorem 4.1 (Positive Half) -/

section Invariance

private theorem phaseVar_eq_of_eq_add_mul {a b d : ℤ} (q : ℤ) (h : a = b + d * q) :
    (phaseVar a : PhaseRing d.natAbs) = phaseVar b :=
  h ▸ phaseVar_add_mul_natAbs b q

/-- Under `Ω₁a` / `Ω₁b` kink insertion, `gIndex` on any untouched crossing is preserved. -/
theorem gIndex_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c : Fin n) :
    (D.insertKink k o ε).gIndex c.castSucc =
      phaseRingCast (congrArg Int.natAbs (degree_insertKink_castSucc D k o ε c).symm)
        (D.gIndex c) := by
  simp only [gIndex_def, rightFinset_def, leftFinset_def, Finset.sum_filter, map_sub, map_sum,
    phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar, Fin.sum_univ_castSucc]
  simp only [not_pointsRight_insertKink_castSucc_last, not_pointsLeft_insertKink_castSucc_last,
    ↓reduceIte, add_zero, pointsRight_insertKink_castSucc, pointsLeft_insertKink_castSucc,
    degree_insertKink_castSucc, sign_insertKink_castSucc]

namespace Omega2aWitness

variable {D : BasedOrientedGaussCode n} {D' : BasedOrientedGaussCode (n + 2)}
  (w : Omega2aWitness D D')

/-- Under `Ω₂a`, `gIndex` on any untouched crossing is preserved. -/
theorem gIndex_emb (c : Fin n) :
    D'.gIndex (w.crossEmb c) =
      phaseRingCast (congrArg Int.natAbs (w.degree_emb c).symm) (D.gIndex c) := by
  rw [D'.gIndex_def, D.gIndex_def]
  simp only [rightFinset_def, leftFinset_def, Finset.sum_filter, map_sub, map_sum,
    phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar]
  rw [w.sum_eq, w.sum_eq]
  simp only [w.degree_c₁_eq_c₂, w.sign_c₂, Units.val_neg, w.pointsRight_emb_c₁_iff_c₂,
    w.pointsLeft_emb_c₁_iff_c₂, w.pointsRight_emb, w.pointsLeft_emb, w.degree_emb, w.sign_emb]
  split_ifs <;> ring

/-- Under `Ω₂a`, the two newly created crossings carry identical `gIndex` values. -/
theorem gIndex_c₁_eq_c₂ :
    D'.gIndex w.c₁ =
      phaseRingCast (congrArg Int.natAbs w.degree_c₁_eq_c₂.symm) (D'.gIndex w.c₂) := by
  rw [D'.gIndex_def, D'.gIndex_def]
  simp only [rightFinset_def, leftFinset_def, Finset.sum_filter, map_sub, map_sum,
    phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar]
  rw [w.sum_eq, w.sum_eq, w.sum_eq, w.sum_eq]
  simp only [D'.not_pointsRight_self, D'.not_pointsLeft_self, w.pointsLeft_c₁_c₂,
    w.not_pointsRight_c₁_c₂, w.pointsRight_c₂_c₁, w.not_pointsLeft_c₂_c₁,
    w.pointsRight_c₁_emb_iff_c₂, w.pointsLeft_c₁_emb_iff_c₂, w.degree_c₁_eq_c₂, w.sign_c₂,
    Units.val_neg, ↓reduceIte]
  have hpow : (phaseVar (-D'.degree w.c₂) : PhaseRing (D'.degree w.c₁).natAbs) =
      phaseVar (D'.degree w.c₂) := by
    rw [w.degree_c₁_eq_c₂]
    exact phaseVar_eq_of_eq_add_mul (-2) (by ring)
  rw [hpow]
  ring

end Omega2aWitness

namespace Omega3aWitness

variable {D D' : BasedOrientedGaussCode n} (w : Omega3aWitness D D')

include w in
/-- Under `Ω₃a`, `gIndex` is preserved on every crossing (both local and untouched). -/
theorem gIndex_eq (c : Fin n) :
    D'.gIndex c =
      phaseRingCast (congrArg Int.natAbs (w.degree_eq c).symm) (D.gIndex c) := by
  have hsum := w.degree_c₂_eq_add
  have hsign1 : D'.sign w.c₁ = 1 := by rw [w.sign_eq, w.sign_c₁]
  have hsign2 : D'.sign w.c₂ = -1 := by rw [w.sign_eq, w.sign_c₂]
  have hsign3 : D'.sign w.c₃ = 1 := by rw [w.sign_eq, w.sign_c₃]
  rw [D'.gIndex_def, D.gIndex_def]
  simp only [rightFinset_def, leftFinset_def, Finset.sum_filter, map_sub, map_sum,
    phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar]
  have hrest : ∀ x : Fin n,
      (∑ e ∈ Finset.univ.filter (fun e => e ≠ w.c₁ ∧ e ≠ w.c₂ ∧ e ≠ w.c₃),
        if D'.pointsRight x e then ((D'.sign e : ℤˣ) : ℤ) •
          (phaseVar (D'.degree e) : PhaseRing (D'.degree c).natAbs) else 0) =
      (∑ e ∈ Finset.univ.filter (fun e => e ≠ w.c₁ ∧ e ≠ w.c₂ ∧ e ≠ w.c₃),
        if D.pointsRight x e then ((D.sign e : ℤˣ) : ℤ) •
          (phaseVar (D.degree e) : PhaseRing (D'.degree c).natAbs) else 0) ∧
      (∑ e ∈ Finset.univ.filter (fun e => e ≠ w.c₁ ∧ e ≠ w.c₂ ∧ e ≠ w.c₃),
        if D'.pointsLeft x e then ((D'.sign e : ℤˣ) : ℤ) •
          (phaseVar (-D'.degree e) : PhaseRing (D'.degree c).natAbs) else 0) =
      (∑ e ∈ Finset.univ.filter (fun e => e ≠ w.c₁ ∧ e ≠ w.c₂ ∧ e ≠ w.c₃),
        if D.pointsLeft x e then ((D.sign e : ℤˣ) : ℤ) •
          (phaseVar (-D.degree e) : PhaseRing (D'.degree c).natAbs) else 0) := by
    intro x
    constructor <;> refine Finset.sum_congr rfl fun e he => ?_ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    · simp only [w.pointsRight_triple_other x e he.1 he.2.1 he.2.2, w.degree_eq, w.sign_eq]
    · simp only [w.pointsLeft_triple_other x e he.1 he.2.1 he.2.2, w.degree_eq, w.sign_eq]
  by_cases h1 : c = w.c₁
  · subst h1
    rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₁).1, (hrest w.c₁).2]
    rcases w.local_relations_dichotomy with ⟨hD, hD'⟩ | ⟨hD, hD'⟩
    · have hdeg : (phaseVar (D.degree w.c₂) : PhaseRing (D'.degree w.c₁).natAbs) =
          phaseVar (D.degree w.c₃) := by
        rw [w.degree_eq w.c₁]; exact phaseVar_eq_of_eq_add_mul 1 (by omega)
      simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
        D'.not_pointsLeft_self, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD'.1, hD'.2.1, hD'.2.2.1,
        hD'.2.2.2.1, w.sign_c₂, w.sign_c₃, ↓reduceIte, Units.val_one, Units.val_neg,
        hdeg]; ring
    · have hdeg : (phaseVar (-D.degree w.c₂) : PhaseRing (D'.degree w.c₁).natAbs) =
          phaseVar (-D.degree w.c₃) := by
        rw [w.degree_eq w.c₁]; exact phaseVar_eq_of_eq_add_mul (-1) (by omega)
      simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
        D'.not_pointsLeft_self, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD'.1, hD'.2.1, hD'.2.2.1,
        hD'.2.2.2.1, hsign2, hsign3, w.degree_eq, ↓reduceIte, Units.val_one, Units.val_neg,
        hdeg]; ring
  · by_cases h2 : c = w.c₂
    · subst h2
      rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₂).1, (hrest w.c₂).2]
      rcases w.local_relations_dichotomy with ⟨hD, hD'⟩ | ⟨hD, hD'⟩
      · have hD21l := (D.pointsLeft_iff_pointsRight w.c₂ w.c₁).mpr hD.1
        have hD21nr := eq_false (fun h => D.not_pointsLeft_of_pointsRight h hD21l)
        have hD'21nr := eq_false (fun h => hD'.2.1 ((D'.pointsLeft_iff_pointsRight _ _).mpr h))
        have hD'21nl := eq_false (fun h => hD'.1 ((D'.pointsRight_iff_pointsLeft _ _).mpr h))
        have hdeg : (phaseVar (-D.degree w.c₁) : PhaseRing (D'.degree w.c₂).natAbs) =
            phaseVar (D.degree w.c₃) := by
          rw [w.degree_eq w.c₂]; exact phaseVar_eq_of_eq_add_mul (-1) (by omega)
        simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
          D'.not_pointsLeft_self, hD21l, hD21nr, hD.2.2.2.2.1, hD.2.2.2.2.2, hD'21nr, hD'21nl,
          hD'.2.2.2.2.1, hD'.2.2.2.2.2, w.sign_c₁, w.sign_c₃, ↓reduceIte,
          Units.val_one, hdeg]; ring
      · have hD21nr := eq_false (fun h => hD.2.1 ((D.pointsLeft_iff_pointsRight _ _).mpr h))
        have hD21nl := eq_false (fun h => hD.1 ((D.pointsRight_iff_pointsLeft _ _).mpr h))
        have hD'21r := (D'.pointsRight_iff_pointsLeft w.c₂ w.c₁).mpr hD'.2.1
        have hD'21nl := eq_false (D'.not_pointsLeft_of_pointsRight hD'21r)
        have hdeg : (phaseVar (D.degree w.c₁) : PhaseRing (D'.degree w.c₂).natAbs) =
            phaseVar (-D.degree w.c₃) := by
          rw [w.degree_eq w.c₂]; exact phaseVar_eq_of_eq_add_mul 1 (by omega)
        simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
          D'.not_pointsLeft_self, hD21nr, hD21nl, hD.2.2.2.2.1, hD.2.2.2.2.2, hD'21r, hD'21nl,
          hD'.2.2.2.2.1, hD'.2.2.2.2.2, hsign1, hsign3, w.degree_eq, ↓reduceIte, Units.val_one,
          hdeg]; ring
    · by_cases h3 : c = w.c₃
      · subst h3
        rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₃).1, (hrest w.c₃).2]
        rcases w.local_relations_dichotomy with ⟨hD, hD'⟩ | ⟨hD, hD'⟩
        · have hD31l := (D.pointsLeft_iff_pointsRight w.c₃ w.c₁).mpr hD.2.2.1
          have hD32l := (D.pointsLeft_iff_pointsRight w.c₃ w.c₂).mpr hD.2.2.2.2.1
          have hD31nr := eq_false (fun h => D.not_pointsLeft_of_pointsRight h hD31l)
          have hD32nr := eq_false (fun h => D.not_pointsLeft_of_pointsRight h hD32l)
          have hD'31nr :=
            eq_false (fun h => hD'.2.2.2.1 ((D'.pointsLeft_iff_pointsRight _ _).mpr h))
          have hD'31nl := eq_false (fun h => hD'.2.2.1 ((D'.pointsRight_iff_pointsLeft _ _).mpr h))
          have hD'32nr := eq_false
            (fun h => hD'.2.2.2.2.2 ((D'.pointsLeft_iff_pointsRight _ _).mpr h))
          have hD'32nl := eq_false
            (fun h => hD'.2.2.2.2.1 ((D'.pointsRight_iff_pointsLeft _ _).mpr h))
          have hdeg : (phaseVar (-D.degree w.c₂) : PhaseRing (D'.degree w.c₃).natAbs) =
              phaseVar (-D.degree w.c₁) := by
            rw [w.degree_eq w.c₃]; exact phaseVar_eq_of_eq_add_mul (-1) (by omega)
          simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
            D'.not_pointsLeft_self, hD31l, hD31nr, hD32l, hD32nr, hD'31nr, hD'31nl, hD'32nr,
            hD'32nl, w.sign_c₁, w.sign_c₂, ↓reduceIte, Units.val_one, Units.val_neg,
            hdeg]; ring
        · have hD31nr := eq_false (fun h => hD.2.2.2.1 ((D.pointsLeft_iff_pointsRight _ _).mpr h))
          have hD31nl := eq_false (fun h => hD.2.2.1 ((D.pointsRight_iff_pointsLeft _ _).mpr h))
          have hD32nr := eq_false
            (fun h => hD.2.2.2.2.2 ((D.pointsLeft_iff_pointsRight _ _).mpr h))
          have hD32nl := eq_false
            (fun h => hD.2.2.2.2.1 ((D.pointsRight_iff_pointsLeft _ _).mpr h))
          have hD'31r := (D'.pointsRight_iff_pointsLeft w.c₃ w.c₁).mpr hD'.2.2.2.1
          have hD'32r := (D'.pointsRight_iff_pointsLeft w.c₃ w.c₂).mpr hD'.2.2.2.2.2
          have hD'31nl := eq_false (D'.not_pointsLeft_of_pointsRight hD'31r)
          have hD'32nl := eq_false (D'.not_pointsLeft_of_pointsRight hD'32r)
          have hdeg : (phaseVar (D.degree w.c₂) : PhaseRing (D'.degree w.c₃).natAbs) =
              phaseVar (D.degree w.c₁) := by
            rw [w.degree_eq w.c₃]; exact phaseVar_eq_of_eq_add_mul 1 (by omega)
          simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
            D'.not_pointsLeft_self, hD31nr, hD31nl, hD32nr, hD32nl, hD'31r, hD'31nl, hD'32r,
            hD'32nl, hsign1, hsign2, w.degree_eq, ↓reduceIte, Units.val_one, Units.val_neg,
            hdeg]; ring
      · congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
        · simp only [w.pointsRight_other c e h1 h2 h3, w.degree_eq, w.sign_eq]
        · simp only [w.pointsLeft_other c e h1 h2 h3, w.degree_eq, w.sign_eq]

end Omega3aWitness

/-- Under crossing relabeling, `hIndex` is transported via `e.symm`. -/
theorem hIndex_relabel (D : BasedOrientedGaussCode n) (e : Equiv.Perm (Fin n)) (c : Fin n) :
    hIndex (D.relabel e) c =
      phaseRingCast (congrArg Int.natAbs (D.chordDegree_relabel e c).symm)
        (hIndex D (e.symm c)) := by
  rw [hIndex_eq_if_isLeadLeft, hIndex_eq_if_isLeadLeft, D.isLeadLeft_relabel, D.gIndex_relabel]
  cases D.isLeadLeft (e.symm c) <;> simp

/-- Under `Ω₁a` / `Ω₁b` kink insertion, `hIndex` on any untouched crossing is preserved. -/
theorem hIndex_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c : Fin n) :
    hIndex (D.insertKink k o ε) c.castSucc =
      phaseRingCast (congrArg Int.natAbs (degree_insertKink_castSucc D k o ε c).symm)
        (hIndex D c) := by
  rw [hIndex_eq_if_isLeadLeft, hIndex_eq_if_isLeadLeft, isLeadLeft_insertKink_castSucc,
    gIndex_insertKink_castSucc]
  cases D.isLeadLeft c <;> simp

/-- Under `Ω₂a`, `hIndex` on any untouched crossing is preserved. -/
theorem Omega2aWitness.hIndex_emb {D : BasedOrientedGaussCode n}
    {D' : BasedOrientedGaussCode (n + 2)} (w : Omega2aWitness D D') (c : Fin n) :
    hIndex D' (w.crossEmb c) =
      phaseRingCast (congrArg Int.natAbs (w.degree_emb c).symm) (hIndex D c) := by
  rw [hIndex_eq_if_isLeadLeft, hIndex_eq_if_isLeadLeft, w.isLeadLeft_emb, w.gIndex_emb]
  cases D.isLeadLeft c <;> simp

/-- Under `Ω₂a`, the two newly created crossings carry identical `hIndex` values. -/
theorem Omega2aWitness.hIndex_c₁_eq_c₂ {D : BasedOrientedGaussCode n}
    {D' : BasedOrientedGaussCode (n + 2)} (w : Omega2aWitness D D') :
    hIndex D' w.c₁ =
      phaseRingCast (congrArg Int.natAbs w.degree_c₁_eq_c₂.symm) (hIndex D' w.c₂) := by
  rw [hIndex_eq_if_isLeadLeft, hIndex_eq_if_isLeadLeft, w.isLeadLeft_c₁_eq_c₂, w.gIndex_c₁_eq_c₂]
  cases D'.isLeadLeft w.c₂ <;> simp

/-- Under `Ω₃a`, `hIndex` is preserved on every crossing (both local and untouched). -/
theorem Omega3aWitness.hIndex_eq {D D' : BasedOrientedGaussCode n}
    (w : Omega3aWitness D D') (c : Fin n) :
    hIndex D' c =
      phaseRingCast (congrArg Int.natAbs (w.degree_eq c).symm) (hIndex D c) := by
  rw [hIndex_eq_if_isLeadLeft, hIndex_eq_if_isLeadLeft, w.isLeadLeft_eq, w.gIndex_eq]
  cases D.isLeadLeft c <;> simp

/-- **Theorem 4.1 (`g_c(v)`)**: `ofPhaseRing (D.gIndex c)` is a coloring-allowed function. -/
theorem isColoringAllowed_ofPhaseRing_gIndex :
    IsColoringAllowed (fun D c => ofPhaseRing (D.gIndex c)) where
  relabel D e c := by simp [D.gIndex_relabel e c]
  omega1 D k o ε c := by simp [gIndex_insertKink_castSucc D k o ε c]
  omega2a_new w := by simp [w.gIndex_c₁_eq_c₂]
  omega2a_other w c := by simp [w.gIndex_emb c]
  omega3a_eq w c := by simp [w.gIndex_eq c]

/-- **Theorem 4.1 (`h_c(v)`)**: `ofPhaseRing (hIndex D c)` is a coloring-allowed function. -/
theorem isColoringAllowed_ofPhaseRing_hIndex :
    IsColoringAllowed (fun D c => ofPhaseRing (hIndex D c)) where
  relabel D e c := by simp [hIndex_relabel D e c]
  omega1 D k o ε c := by simp [hIndex_insertKink_castSucc D k o ε c]
  omega2a_new w := by simp [w.hIndex_c₁_eq_c₂]
  omega2a_other w c := by simp [w.hIndex_emb c]
  omega3a_eq w c := by simp [w.hIndex_eq c]

/-- **Theorem 4.1 (`B`-function)**: `fourPhaseB` is an invariant of oriented planar knotoids. -/
theorem fourPhaseB_eq_of_reidemeisterEquiv {D : BasedOrientedGaussCode n}
    {D' : BasedOrientedGaussCode m} (h : ReidemeisterEquiv D D') :
    fourPhaseB D = fourPhaseB D' :=
  coloringAllowedInvariant_eq_of_reidemeisterEquiv isColoringAllowed_ofPhaseRing_gIndex.single h

/-- **Theorem 4.1 (`C`-function)**: `fourPhaseC` is an invariant of oriented planar knotoids. -/
theorem fourPhaseC_eq_of_reidemeisterEquiv {D : BasedOrientedGaussCode n}
    {D' : BasedOrientedGaussCode m} (h : ReidemeisterEquiv D D') :
    fourPhaseC D = fourPhaseC D' :=
  coloringAllowedInvariant_eq_of_reidemeisterEquiv isColoringAllowed_ofPhaseRing_hIndex.single h

/-- Vanishing of `fourPhaseB` on zero-height planar knotoid diagrams. -/
theorem fourPhaseB_eq_zero_of_isZeroHeight (D : BasedOrientedGaussCode n) (hZ : IsZeroHeight D) :
    fourPhaseB D = 0 :=
  coloringAllowedInvariant_eq_zero_of_isZeroHeight _ D hZ

/-- Vanishing of `fourPhaseC` on zero-height planar knotoid diagrams. -/
theorem fourPhaseC_eq_zero_of_isZeroHeight (D : BasedOrientedGaussCode n) (hZ : IsZeroHeight D) :
    fourPhaseC D = 0 :=
  coloringAllowedInvariant_eq_zero_of_isZeroHeight _ D hZ

end Invariance

section FastPlanarity

private def fastHalfEdge {n : ℕ} (i : Fin (2 * n)) (b : Bool) : Fin (4 * n) :=
  ⟨2 * i.val + b.toNat, by cases b <;> simp <;> omega⟩

private def fastVisitOfHalf {n : ℕ} (u : Fin (4 * n)) : Fin (2 * n) :=
  ⟨u.val / 2, by omega⟩

private def fastOutOfHalf {n : ℕ} (u : Fin (4 * n)) : Bool :=
  decide (u.val % 2 = 1)

private theorem visitHalfEdgeEquiv_eq_fast {n : ℕ} (i : Fin (2 * n)) (b : Bool) :
    visitHalfEdgeEquiv n (i, b) = fastHalfEdge i b := by
  ext
  exact visitHalfEdgeEquiv_apply n i b

private theorem visitHalfEdgeEquiv_symm_eq_fast {n : ℕ} (u : Fin (4 * n)) :
    (visitHalfEdgeEquiv n).symm u = (fastVisitOfHalf u, fastOutOfHalf u) := by
  apply (visitHalfEdgeEquiv n).injective
  rw [Equiv.apply_symm_apply]
  ext
  rw [visitHalfEdgeEquiv_apply]
  simp only [fastVisitOfHalf, fastOutOfHalf]
  by_cases h : u.val % 2 = 1 <;> simp [h] <;> omega

private theorem firstInHalf_eq_fast {n : ℕ} (hn : 0 < n) :
    firstInHalf hn = ⟨0, by omega⟩ := by
  ext
  change (visitHalfEdgeEquiv n (⟨0, by omega⟩, false)).val = 0
  rw [visitHalfEdgeEquiv_apply]
  rfl

private theorem lastOutHalf_eq_fast {n : ℕ} (hn : 0 < n) :
    lastOutHalf hn = ⟨4 * n - 1, by omega⟩ := by
  ext
  change (visitHalfEdgeEquiv n (⟨2 * n - 1, by omega⟩, true)).val = 4 * n - 1
  rw [visitHalfEdgeEquiv_apply]
  simp only [Bool.toNat_true]
  omega

private theorem finRotate_eq_fast {N : ℕ} (hN : N ≠ 0) (i : Fin N) :
    finRotate N i = ⟨(i.val + 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero hN with ⟨m, rfl⟩
  ext
  simp [Fin.val_add]

private theorem finRotate_symm_eq_fast {N : ℕ} (hN : N ≠ 0) (i : Fin N) :
    (finRotate N).symm i = ⟨if i.val = 0 then N - 1 else i.val - 1, by
      split_ifs <;> omega⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero hN with ⟨m, rfl⟩
  let y : Fin (m + 1) := (finRotate (m + 1)).symm i
  have hy : finRotate (m + 1) y = i := (finRotate (m + 1)).apply_symm_apply i
  have h1 : y + 1 = i := by rwa [finRotate_apply] at hy
  have hval : (y.val + 1) % (m + 1) = i.val := by
    have := congrArg Fin.val h1
    simpa [Fin.val_add] using this
  have hlt : y.val < m + 1 := y.isLt
  have hmod : (y.val + 1) % (m + 1) = if y.val + 1 < m + 1 then y.val + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : y.val + 1 = m + 1 := by omega
      rw [this, Nat.mod_self]
  ext
  change y.val = if i.val = 0 then (m + 1) - 1 else i.val - 1
  by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceIte] <;> split_ifs at hmod <;> omega

/-- Computable kernel-reducible face transition function on `Fin (4 * n) ⊕ Bool`, coinciding
with `knotoidFacePermFun hn D`. -/
@[expose] def fastFacePermFun {n : ℕ} (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    Fin (4 * n) ⊕ Bool → Fin (4 * n) ⊕ Bool :=
  fun x =>
    let y : Fin (4 * n) ⊕ Bool :=
      match x with
      | Sum.inl u =>
        let p1 : Fin (2 * n) := ⟨u.val / 2, by omega⟩
        let p2 : Bool := decide (u.val % 2 = 1)
        let c := D.visit p1
        let q := D.partner.val p1
        let nb : Bool :=
          if p2 = false then
            if D.over p1 then !(decide (D.sign c = 1)) else decide (D.sign c = 1)
          else
            if D.over p1 then decide (D.sign c = 1) else !(decide (D.sign c = 1))
        Sum.inl ⟨2 * q.val + nb.toNat, by cases nb <;> simp <;> omega⟩
      | Sum.inr b => Sum.inr b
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

theorem fastFacePermFun_def {n : ℕ} (hn : 0 < n) (D : BasedOrientedGaussCode n)
    (x : Fin (4 * n) ⊕ Bool) :
    fastFacePermFun hn D x =
      let y : Fin (4 * n) ⊕ Bool :=
        match x with
        | Sum.inl u =>
          let p1 : Fin (2 * n) := ⟨u.val / 2, by omega⟩
          let p2 : Bool := decide (u.val % 2 = 1)
          let c := D.visit p1
          let q := D.partner.val p1
          let nb : Bool :=
            if p2 = false then
              if D.over p1 then !(decide (D.sign c = 1)) else decide (D.sign c = 1)
            else
              if D.over p1 then decide (D.sign c = 1) else !(decide (D.sign c = 1))
          Sum.inl ⟨2 * q.val + nb.toNat, by cases nb <;> simp <;> omega⟩
        | Sum.inr b => Sum.inr b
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
            Sum.inl ⟨2 * next.val, by omega⟩ :=
  rfl

theorem knotoidFacePermFun_eq_fast {n : ℕ} (hn : 0 < n) (D : BasedOrientedGaussCode n)
    (x : Fin (4 * n) ⊕ Bool) :
    knotoidFacePermFun hn D x = fastFacePermFun hn D x := by
  let f₁ : Fin (4 * n) ⊕ Bool → Fin (4 * n) ⊕ Bool := fun x =>
    match x with
    | Sum.inl u =>
      let p1 : Fin (2 * n) := ⟨u.val / 2, by omega⟩
      let p2 : Bool := decide (u.val % 2 = 1)
      let c := D.visit p1
      let q := D.partner.val p1
      let nb : Bool :=
        if p2 = false then
          if D.over p1 then !(decide (D.sign c = 1)) else decide (D.sign c = 1)
        else
          if D.over p1 then decide (D.sign c = 1) else !(decide (D.sign c = 1))
      Sum.inl ⟨2 * q.val + nb.toNat, by cases nb <;> simp <;> omega⟩
    | Sum.inr b => Sum.inr b
  have hf₁ : (match x with
      | Sum.inl u =>
        let p := (visitHalfEdgeEquiv n).symm u
        let c := D.visit p.1
        if p.2 = false then
          if D.over p.1 then
            if D.sign c = 1 then Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
            else Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
          else
            if D.sign c = 1 then Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
            else Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
        else
          if D.over p.1 then
            if D.sign c = 1 then Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
            else Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
          else
            if D.sign c = 1 then Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
            else Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
      | Sum.inr b => Sum.inr b) = f₁ x := by
    cases x with
    | inr b => rfl
    | inl u =>
      dsimp only [f₁]
      simp only [visitHalfEdgeEquiv_symm_eq_fast, visitHalfEdgeEquiv_eq_fast]
      dsimp only [fastVisitOfHalf, fastOutOfHalf, fastHalfEdge]
      by_cases hp2 : u.val % 2 = 1 <;>
        by_cases ho : D.over ⟨u.val / 2, by omega⟩ = true <;>
        by_cases hs : D.sign (D.visit ⟨u.val / 2, by omega⟩) = 1 <;>
        simp [hp2, ho, hs, Bool.toNat]
  change (match (match x with
      | Sum.inl u =>
        let p := (visitHalfEdgeEquiv n).symm u
        let c := D.visit p.1
        if p.2 = false then
          if D.over p.1 then
            if D.sign c = 1 then Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
            else Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
          else
            if D.sign c = 1 then Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
            else Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
        else
          if D.over p.1 then
            if D.sign c = 1 then Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
            else Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
          else
            if D.sign c = 1 then Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
            else Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
      | Sum.inr b => Sum.inr b) with
    | Sum.inr false => Sum.inl (firstInHalf hn)
    | Sum.inr true => Sum.inl (lastOutHalf hn)
    | Sum.inl u =>
      if u = firstInHalf hn then Sum.inr false
      else if u = lastOutHalf hn then Sum.inr true
      else
        let p := (visitHalfEdgeEquiv n).symm u
        if p.2 = false then
          Sum.inl (visitHalfEdgeEquiv n ((finRotate (2 * n)).symm p.1, true))
        else
          Sum.inl (visitHalfEdgeEquiv n (finRotate (2 * n) p.1, false))) =
    (match f₁ x with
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
          Sum.inl ⟨2 * next.val, by omega⟩)
  rw [hf₁]
  cases f₁ x with
  | inr b =>
    cases b <;> simp [firstInHalf_eq_fast, lastOutHalf_eq_fast]
  | inl u =>
    dsimp only
    rw [firstInHalf_eq_fast hn, lastOutHalf_eq_fast hn]
    by_cases h0 : u.val = 0
    · have hu : u = ⟨0, by omega⟩ := Fin.ext h0
      simp [hu]
    · have hu0 : u ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
      by_cases hl : u.val = 4 * n - 1
      · have hu : u = ⟨4 * n - 1, by omega⟩ := Fin.ext hl
        simp [hu]
      · have hul : u ≠ ⟨4 * n - 1, by omega⟩ := fun h => hl (congrArg Fin.val h)
        simp only [hu0, hul, h0, hl, ↓reduceIte, visitHalfEdgeEquiv_symm_eq_fast,
          visitHalfEdgeEquiv_eq_fast]
        dsimp only [fastVisitOfHalf, fastOutOfHalf, fastHalfEdge]
        rw [finRotate_symm_eq_fast (by omega), finRotate_eq_fast (by omega)]
        by_cases hp2 : u.val % 2 = 1 <;> simp [hp2, Bool.toNat]

/-- Kernel-reducible orbit-counting criterion for `IsPlanarKnotoid D` (`n > 0`) using
`fastFacePermFun`. -/
theorem isPlanarKnotoid_of_fastCycles {n : ℕ} (hn : 0 < n) (D : BasedOrientedGaussCode n)
    (rep : Fin (n + 1) → Fin (4 * n) ⊕ Bool) (len : Fin (n + 1) → ℕ)
    (hlen : ∀ i, 0 < len i)
    (hperiod : ∀ i, (fastFacePermFun hn D)^[len i] (rep i) = rep i)
    (hdisj : ∀ i j (k : ℕ), k < len j →
      (fastFacePermFun hn D)^[k] (rep j) = rep i → i = j)
    (hcover : ∀ x : Fin (4 * n) ⊕ Bool, ∃ (i : Fin (n + 1)) (k : ℕ),
      k < len i ∧ (fastFacePermFun hn D)^[k] (rep i) = x) :
    IsPlanarKnotoid D := by
  have hfun : knotoidFacePermFun hn D = fastFacePermFun hn D :=
    funext (knotoidFacePermFun_eq_fast hn D)
  have hper' : ∀ i, (knotoidFacePermFun hn D)^[len i] (rep i) = rep i := by
    simpa only [hfun] using hperiod
  have hdisj' : ∀ i j (k : ℕ), k < len j →
      (knotoidFacePermFun hn D)^[k] (rep j) = rep i → i = j := by
    simpa only [hfun] using hdisj
  have hcov' : ∀ x : Fin (4 * n) ⊕ Bool, ∃ (i : Fin (n + 1)) (k : ℕ),
      k < len i ∧ (knotoidFacePermFun hn D)^[k] (rep i) = x := by
    simpa only [hfun] using hcover
  exact isPlanarKnotoid_of_cycles hn D rep len hlen hper' hdisj' hcov'

end FastPlanarity

/-! ### Part 3: Refutation of Theorem 4.1 for `\widetilde{B}` and `\widetilde{C}` -/

section Refutation

private def ref1PartnerFun : Fin 16 → Fin 16 :=
  ![10, 8, 14, 5, 15, 3, 13, 12, 1, 11, 0, 9, 7, 6, 2, 4]

private def ref2PartnerFun : Fin 16 → Fin 16 :=
  ![10, 8, 6, 13, 15, 14, 2, 12, 1, 11, 0, 9, 7, 3, 5, 4]

/-- First 8-crossing planar knotoid diagram in the counterexample pair for `\widetilde{B}`
and `\widetilde{C}`. -/
def refutationD1 : BasedOrientedGaussCode 8 where
  visit := ![7, 3, 2, 1, 4, 1, 0, 5, 3, 6, 7, 6, 5, 0, 2, 4]
  over := ![true, false, true, true, false, false, false, false,
    true, false, false, true, true, true, false, true]
  sign := ![1, -1, 1, 1, -1, -1, -1, -1]
  partner := ⟨⟨ref1PartnerFun, ref1PartnerFun,
    fun i => by revert i; decide, fun i => by revert i; decide⟩,
    isPerfectMatching_iff.mpr ⟨fun i => by revert i; decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide

/-- Second 8-crossing planar knotoid diagram in the counterexample pair, obtained from
`refutationD1` by one `Ω₃a` move at `(c₁, c₂, c₃) = (0, 1, 2)` and `(p, q, r) = (2, 13, 5)`. -/
def refutationD2 : BasedOrientedGaussCode 8 where
  visit := ![7, 3, 1, 2, 4, 0, 1, 5, 3, 6, 7, 6, 5, 2, 0, 4]
  over := ![true, false, true, true, false, false, false, false,
    true, false, false, true, true, false, true, true]
  sign := ![1, -1, 1, 1, -1, -1, -1, -1]
  partner := ⟨⟨ref2PartnerFun, ref2PartnerFun,
    fun i => by revert i; decide, fun i => by revert i; decide⟩,
    isPerfectMatching_iff.mpr ⟨fun i => by revert i; decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide

private def ref1Rep : Fin 9 → Fin 32 ⊕ Bool :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 13]

private def ref1Len : Fin 9 → ℕ := ![4, 4, 3, 6, 5, 3, 3, 4, 2]

private def ref2Rep : Fin 9 → Fin 32 ⊕ Bool :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 10]

private def ref2Len : Fin 9 → ℕ := ![4, 4, 3, 6, 4, 3, 3, 5, 2]

private theorem isPlanarKnotoid_of_cycles8 (D : BasedOrientedGaussCode 8)
    (rep : Fin 9 → Fin 32 ⊕ Bool) (len : Fin 9 → ℕ)
    (hlen : ∀ i, 0 < len i) (hle : ∀ i, len i ≤ 6)
    (hper : ∀ i : Fin 9, (fastFacePermFun (by decide : 0 < 8) D)^[len i] (rep i) = rep i)
    (hdisj : ∀ i j : Fin 9, ∀ k : Fin 6, k.val < len j →
      (fastFacePermFun (by decide : 0 < 8) D)^[k.val] (rep j) = rep i → i = j)
    (hcov1 : ∀ u : Fin 32, ∃ i : Fin 9, ∃ k : Fin 6,
      k.val < len i ∧ (fastFacePermFun (by decide : 0 < 8) D)^[k.val] (rep i) = .inl u)
    (hcov2 : ∀ b : Bool, ∃ i : Fin 9, ∃ k : Fin 6,
      k.val < len i ∧ (fastFacePermFun (by decide : 0 < 8) D)^[k.val] (rep i) = .inr b) :
    IsPlanarKnotoid D := by
  refine isPlanarKnotoid_of_fastCycles (by decide) D rep len hlen hper
    (fun i j k hk h => hdisj i j ⟨k, lt_of_lt_of_le hk (hle j)⟩ hk h) ?_
  rintro (u | b)
  · obtain ⟨i, k, hk, h⟩ := hcov1 u; exact ⟨i, k.val, hk, h⟩
  · obtain ⟨i, k, hk, h⟩ := hcov2 b; exact ⟨i, k.val, hk, h⟩

/-- `refutationD1` is a planar knotoid diagram (`knotoidFaceCount refutationD1 = 9`). -/
theorem isPlanarKnotoid_refutationD1 : IsPlanarKnotoid refutationD1 :=
  isPlanarKnotoid_of_cycles8 refutationD1 ref1Rep ref1Len
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `refutationD2` is a planar knotoid diagram (`knotoidFaceCount refutationD2 = 9`). -/
theorem isPlanarKnotoid_refutationD2 : IsPlanarKnotoid refutationD2 :=
  isPlanarKnotoid_of_cycles8 refutationD2 ref2Rep ref2Len
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit one-step `Ω₃a` witness relating `refutationD1` and `refutationD2`. -/
def refutationOmega3a : Omega3aWitness refutationD1 refutationD2 where
  c₁ := 0
  c₂ := 1
  c₃ := 2
  c₁_ne_c₂ := by decide
  c₁_ne_c₃ := by decide
  c₂_ne_c₃ := by decide
  sign_eq := by funext c; revert c; decide
  sign_c₁ := by decide
  sign_c₂ := by decide
  sign_c₃ := by decide
  p := 2
  q := 13
  r := 5
  hp := by decide
  hq := by decide
  hr := by decide
  disjoint_pq := by decide
  disjoint_pr := by decide
  disjoint_qr := by decide
  visit_D_p := by decide
  visit_D_p1 := by decide
  over_D_p := by decide
  over_D_p1 := by decide
  visit_D'_p := by decide
  visit_D'_p1 := by decide
  over_D'_p := by decide
  over_D'_p1 := by decide
  visit_D_q := by decide
  visit_D_q1 := by decide
  over_D_q := by decide
  over_D_q1 := by decide
  visit_D'_q := by decide
  visit_D'_q1 := by decide
  over_D'_q := by decide
  over_D'_q1 := by decide
  visit_D_r := by decide
  visit_D_r1 := by decide
  over_D_r := by decide
  over_D_r1 := by decide
  visit_D'_r := by decide
  visit_D'_r1 := by decide
  over_D'_r := by decide
  over_D'_r1 := by decide
  visit_other := by
    have h : ∀ i : Fin 16,
        ¬ (i.val ≠ 2 ∧ i.val ≠ 3 ∧ i.val ≠ 13 ∧ i.val ≠ 14 ∧ i.val ≠ 5 ∧ i.val ≠ 6) ∨
          refutationD2.visit i = refutationD1.visit i := by decide
    intro i h1 h2 h3 h4 h5 h6; exact (h i).resolve_left (not_not.mpr ⟨h1, h2, h3, h4, h5, h6⟩)
  over_other := by
    have h : ∀ i : Fin 16,
        ¬ (i.val ≠ 2 ∧ i.val ≠ 3 ∧ i.val ≠ 13 ∧ i.val ≠ 14 ∧ i.val ≠ 5 ∧ i.val ≠ 6) ∨
          refutationD2.over i = refutationD1.over i := by decide
    intro i h1 h2 h3 h4 h5 h6; exact (h i).resolve_left (not_not.mpr ⟨h1, h2, h3, h4, h5, h6⟩)

/-- `refutationD1` and `refutationD2` are Reidemeister-equivalent planar knotoid diagrams. -/
theorem reidemeisterEquiv_refutation : ReidemeisterEquiv refutationD1 refutationD2 :=
  Relation.EqvGen.rel _ _
    (PlanarReidemeisterStep.omega3a isPlanarKnotoid_refutationD1 isPlanarKnotoid_refutationD2
      ⟨refutationOmega3a⟩)

private def ref1OverVisit : Fin 8 → Fin 16 := ![13, 3, 2, 8, 15, 12, 11, 0]
private def ref1UnderVisit : Fin 8 → Fin 16 := ![6, 5, 14, 1, 4, 7, 9, 10]
private def ref2OverVisit : Fin 8 → Fin 16 := ![14, 2, 3, 8, 15, 12, 11, 0]
private def ref2UnderVisit : Fin 8 → Fin 16 := ![5, 6, 13, 1, 4, 7, 9, 10]

private theorem ref1_ov (c : Fin 8) : refutationD1.overVisit c = ref1OverVisit c :=
  overVisit_eq_of_visit_of_over (by revert c; decide) (by revert c; decide)
private theorem ref1_uv (c : Fin 8) : refutationD1.underVisit c = ref1UnderVisit c :=
  underVisit_eq_of_visit_of_not_over (by revert c; decide) (by revert c; decide)
private theorem ref2_ov (c : Fin 8) : refutationD2.overVisit c = ref2OverVisit c :=
  overVisit_eq_of_visit_of_over (by revert c; decide) (by revert c; decide)
private theorem ref2_uv (c : Fin 8) : refutationD2.underVisit c = ref2UnderVisit c :=
  underVisit_eq_of_visit_of_not_over (by revert c; decide) (by revert c; decide)

private def finSum {α : Type*} [Add α] [Zero α] : ∀ (k : ℕ), (Fin k → α) → α
  | 0, _ => 0
  | k + 1, f => finSum k (fun i => f i.castSucc) + f (Fin.last k)

private theorem sum_eq_finSum {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin k → α) :
    ∑ i : Fin k, f i = finSum k f := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => rw [Fin.sum_univ_castSucc, ih]; rfl

private def cIsLeadLeft (ov uv : Fin n → Fin (2 * n)) (c : Fin n) : Bool := decide (ov c < uv c)
private def cPtsInLead (ov uv : Fin n → Fin (2 * n)) (c e : Fin n) : Bool :=
  decide ((min (ov c) (uv c) < ov e ∧ ov e < max (ov c) (uv c)) ∧
    (uv e < min (ov c) (uv c) ∨ max (ov c) (uv c) < uv e))
private def cPtsOutLead (ov uv : Fin n → Fin (2 * n)) (c e : Fin n) : Bool :=
  decide ((ov e < min (ov c) (uv c) ∨ max (ov c) (uv c) < ov e) ∧
    (min (ov c) (uv c) < uv e ∧ uv e < max (ov c) (uv c)))
private def cPtsRight (ov uv : Fin n → Fin (2 * n)) (c e : Fin n) : Bool :=
  if cIsLeadLeft ov uv c then cPtsOutLead ov uv c e else cPtsInLead ov uv c e
private def cPtsLeft (ov uv : Fin n → Fin (2 * n)) (c e : Fin n) : Bool :=
  if cIsLeadLeft ov uv c then cPtsInLead ov uv c e else cPtsOutLead ov uv c e
private def cDegree (ov uv : Fin n → Fin (2 * n)) (sgn : Fin n → ℤˣ) (c : Fin n) : ℤ :=
  finSum n fun e => ((if cPtsRight ov uv c e then ((sgn e : ℤˣ) : ℤ) else 0) -
    if cPtsLeft ov uv c e then ((sgn e : ℤˣ) : ℤ) else 0)
private def cIdx (ov uv : Fin n → Fin (2 * n)) (sgn : Fin n → ℤˣ) (c : Fin n) : ℤ :=
  finSum n fun e => ((if cPtsOutLead ov uv c e then ((sgn e : ℤˣ) : ℤ) else 0) -
    if cPtsInLead ov uv c e then ((sgn e : ℤˣ) : ℤ) else 0)
private def cColNum (ov uv : Fin n → Fin (2 * n)) (sgn : Fin n → ℤˣ) (c : Fin n) : ℤ :=
  cDegree ov uv sgn c * (sgn c : ℤ)

private theorem pointsIntoLead_iff_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (c e : Fin n) :
    D.pointsIntoLead c e ↔ cPtsInLead ov uv c e = true := by
  simp [pointsIntoLead_def, inInterior_def, inExterior_def, firstVisit_def, secondVisit_def,
    cPtsInLead, hov, huv]
private theorem pointsOutOfLead_iff_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (c e : Fin n) :
    D.pointsOutOfLead c e ↔ cPtsOutLead ov uv c e = true := by
  simp [pointsOutOfLead_def, inInterior_def, inExterior_def, firstVisit_def, secondVisit_def,
    cPtsOutLead, hov, huv]
private theorem pointsRight_iff_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (c e : Fin n) :
    D.pointsRight c e ↔ cPtsRight ov uv c e = true := by
  have hl : D.isLeadLeft c = cIsLeadLeft ov uv c := by simp [isLeadLeft_def, cIsLeadLeft, hov, huv]
  simp only [pointsRight_def, cPtsRight, hl, pointsOutOfLead_iff_c hov huv,
    pointsIntoLead_iff_c hov huv]
  cases cIsLeadLeft ov uv c <;> simp
private theorem pointsLeft_iff_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (c e : Fin n) :
    D.pointsLeft c e ↔ cPtsLeft ov uv c e = true := by
  have hl : D.isLeadLeft c = cIsLeadLeft ov uv c := by simp [isLeadLeft_def, cIsLeadLeft, hov, huv]
  simp only [pointsLeft_def, cPtsLeft, hl, pointsOutOfLead_iff_c hov huv,
    pointsIntoLead_iff_c hov huv]
  cases cIsLeadLeft ov uv c <;> simp
private theorem degree_eq_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (c : Fin n) :
    D.degree c = cDegree ov uv D.sign c := by
  rw [D.degree_eq_sum_sign, rightFinset_def, leftFinset_def, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib, sum_eq_finSum, cDegree]
  congr 1; funext e; simp [pointsRight_iff_c hov huv, pointsLeft_iff_c hov huv]
private theorem intersectionIndex_eq_c {D : BasedOrientedGaussCode n}
    {ov uv : Fin n → Fin (2 * n)} (hov : ∀ c, D.overVisit c = ov c)
    (huv : ∀ c, D.underVisit c = uv c) (c : Fin n) :
    D.intersectionIndex c = cIdx ov uv D.sign c := by
  rw [D.intersectionIndex_def, leadOutFinset_def, leadInFinset_def, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_sub_distrib, sum_eq_finSum, cIdx]
  congr 1; funext e; simp [pointsOutOfLead_iff_c hov huv, pointsIntoLead_iff_c hov huv]
private theorem coloringNumber_eq_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (c : Fin n) :
    coloringNumber D c = cColNum ov uv D.sign c := by
  rw [coloringNumber_eq_degree_mul_sign, degree_eq_c hov huv, cColNum]

private noncomputable def phaseCoeffMod3 : PhaseValue → ℤ :=
  Quotient.lift
    (fun a : Σ m : ℕ, PhaseRing m =>
      if h : a.1 = 3 then (h ▸ a.2 : PhaseRing 3).coeff (1 : ZMod 3) else 0) <| by
    rintro ⟨m₁, p₁⟩ ⟨m₂, p₂⟩ (⟨k, hk1, hk2⟩ | h)
    · dsimp only at hk1 hk2 ⊢
      have hzero : ∀ (m : ℕ) (p : PhaseRing m), p = algebraMap ℤ (PhaseRing m) k →
          (if h : m = 3 then (h ▸ p : PhaseRing 3).coeff (1 : ZMod 3) else 0) = 0 := by
        rintro m p rfl
        split_ifs with hm
        · subst hm
          rw [AddMonoidAlgebra.coe_algebraMap]
          simp [Function.comp_apply, AddMonoidAlgebra.coeff_single]
        · rfl
      rw [hzero m₁ p₁ hk1, hzero m₂ p₂ hk2]
    · rw [h]

private theorem phaseCoeffMod3_ofPhaseRing_eq {m : ℕ} (h : m = 3) (p : PhaseRing m) :
    phaseCoeffMod3 (ofPhaseRing p) = (phaseRingCast h p).coeff (1 : ZMod 3) := by
  subst h; rw [ofPhaseRing_def, phaseCoeffMod3, Quotient.lift_mk]; simp

private theorem phaseCoeffMod3_ofPhaseRing_ne {m : ℕ} (h : m ≠ 3) (p : PhaseRing m) :
    phaseCoeffMod3 (ofPhaseRing p) = 0 := by
  rw [ofPhaseRing_def, phaseCoeffMod3, Quotient.lift_mk]; simp [h]

private theorem phaseCoeffMod3_sum_sub {m : ℕ} (hm : m = 3) (pR pL : Fin n → Bool)
    (sgn : Fin n → ℤˣ) (idx : Fin n → ℤ) :
    phaseCoeffMod3 (ofPhaseRing (m := m)
      (∑ e ∈ Finset.univ.filter (fun e => pR e = true), ((sgn e : ℤˣ) : ℤ) • phaseVar (idx e) -
        ∑ e ∈ Finset.univ.filter (fun e => pL e = true),
          ((sgn e : ℤˣ) : ℤ) • phaseVar (-idx e))) =
      finSum n (fun e =>
        ((if pR e then (if ((idx e : ℤ) : ZMod 3) = 1 then ((sgn e : ℤˣ) : ℤ) else 0) else 0) -
          if pL e then (if ((-idx e : ℤ) : ZMod 3) = 1 then ((sgn e : ℤˣ) : ℤ) else 0)
          else 0)) := by
  subst hm
  rw [phaseCoeffMod3_ofPhaseRing_eq rfl, Finset.sum_filter, Finset.sum_filter, map_sub, map_sum,
    map_sum, AddMonoidAlgebra.coeff_sub]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    ← Finset.sum_sub_distrib]
  rw [sum_eq_finSum]
  congr 1; funext e
  rw [phaseRingCast_ite_zero, phaseRingCast_ite_zero, phaseRingCast_refl]
  simp only [RingEquiv.coe_refl, id_eq, phaseVar_def, Int.cast_neg]
  by_cases hR : pR e = true <;> by_cases hL : pL e = true <;>
    by_cases h1 : ((idx e : ℤ) : ZMod 3) = 1 <;>
    by_cases h2 : -((idx e : ℤ) : ZMod 3) = 1 <;>
    simp [hR, hL, h1, h2, Finsupp.single_apply]

private def cTildeMod3 (pR pL : Fin n → Fin n → Bool) (ov uv : Fin n → Fin (2 * n))
    (sgn : Fin n → ℤˣ) (c : Fin n) : ℤ :=
  if (cDegree ov uv sgn c).natAbs = 3 then
    finSum n fun e =>
      ((if pR c e then (if ((cIdx ov uv sgn e : ℤ) : ZMod 3) = 1 then ((sgn e : ℤˣ) : ℤ) else 0)
        else 0) -
        if pL c e then (if ((-cIdx ov uv sgn e : ℤ) : ZMod 3) = 1 then ((sgn e : ℤˣ) : ℤ) else 0)
        else 0)
  else 0

private theorem phaseCoeffMod3_tildeGIndex {D : BasedOrientedGaussCode n}
    {ov uv : Fin n → Fin (2 * n)} (hov : ∀ c, D.overVisit c = ov c)
    (huv : ∀ c, D.underVisit c = uv c) (c : Fin n) :
    phaseCoeffMod3 (ofPhaseRing (tildeGIndex D c)) =
      cTildeMod3 (cPtsRight ov uv) (cPtsLeft ov uv) ov uv D.sign c := by
  rw [cTildeMod3, ← degree_eq_c hov huv c]
  by_cases h3 : (D.degree c).natAbs = 3
  · simp only [h3, ↓reduceIte, tildeGIndex_def, rightFinset_def, leftFinset_def]
    simp_rw [pointsRight_iff_c hov huv, pointsLeft_iff_c hov huv, intersectionIndex_eq_c hov huv]
    exact phaseCoeffMod3_sum_sub h3 (cPtsRight ov uv c) (cPtsLeft ov uv c) D.sign
      (cIdx ov uv D.sign)
  · simp only [h3, ↓reduceIte, phaseCoeffMod3_ofPhaseRing_ne h3]

private theorem phaseCoeffMod3_tildeHIndex {D : BasedOrientedGaussCode n}
    {ov uv : Fin n → Fin (2 * n)} (hov : ∀ c, D.overVisit c = ov c)
    (huv : ∀ c, D.underVisit c = uv c) (c : Fin n) :
    phaseCoeffMod3 (ofPhaseRing (tildeHIndex D c)) =
      cTildeMod3 (cPtsOutLead ov uv) (cPtsInLead ov uv) ov uv D.sign c := by
  rw [cTildeMod3, ← degree_eq_c hov huv c]
  by_cases h3 : (D.degree c).natAbs = 3
  · simp only [h3, ↓reduceIte, tildeHIndex_def, leadOutFinset_def, leadInFinset_def]
    simp_rw [pointsOutOfLead_iff_c hov huv, pointsIntoLead_iff_c hov huv,
      intersectionIndex_eq_c hov huv]
    exact phaseCoeffMod3_sum_sub h3 (cPtsOutLead ov uv c) (cPtsInLead ov uv c) D.sign
      (cIdx ov uv D.sign)
  · simp only [h3, ↓reduceIte, phaseCoeffMod3_ofPhaseRing_ne h3]

private theorem coeff_mapExponent_coloringAllowedInvariant {α : Type*}
    (F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → α) (g : α → ℤ)
    (D : BasedOrientedGaussCode n) (a : ℤ) :
    (mapExponent g (coloringAllowedInvariant
      (fun G c => AddMonoidAlgebra.single (F G c) (1 : ℤ)) D)).coeff a =
      finSum n fun c => if g (F D c) = a then coloringNumber D c else 0 := by
  rw [coloringAllowedInvariant_def, map_sum]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [sum_eq_finSum]
  congr 1; funext c
  rw [mapExponent_zsmul, mapExponent_single]
  change (coloringNumber D c • AddMonoidAlgebra.single (g (F D c)) (1 : ℤ)).coeff a = _
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

private theorem coeff_neg_one_fourPhaseTildeC_ref2 :
    (mapExponent phaseCoeffMod3 (fourPhaseTildeC refutationD2)).coeff (-1) = 3 := by
  rw [fourPhaseTildeC_def, coeff_mapExponent_coloringAllowedInvariant]
  simp_rw [phaseCoeffMod3_tildeHIndex ref2_ov ref2_uv, coloringNumber_eq_c ref2_ov ref2_uv]
  decide

/-- **Refutation of Theorem 4.1 (`\widetilde{B}`)**: `fourPhaseTildeB` is NOT invariant
under oriented planar Reidemeister equivalence `ReidemeisterEquiv`. -/
theorem fourPhaseTildeB_not_reidemeisterInvariant :
    ∃ (n m : ℕ) (D : BasedOrientedGaussCode n) (D' : BasedOrientedGaussCode m),
      IsPlanarKnotoid D ∧ IsPlanarKnotoid D' ∧ ReidemeisterEquiv D D' ∧
        fourPhaseTildeB D ≠ fourPhaseTildeB D' := by
  refine ⟨8, 8, refutationD1, refutationD2, isPlanarKnotoid_refutationD1,
    isPlanarKnotoid_refutationD2, reidemeisterEquiv_refutation, ?_⟩
  have h1 : (mapExponent phaseCoeffMod3 (fourPhaseTildeB refutationD1)).coeff (-1) = 0 := by
    rw [fourPhaseTildeB_def, coeff_mapExponent_coloringAllowedInvariant]
    simp_rw [phaseCoeffMod3_tildeGIndex ref1_ov ref1_uv, coloringNumber_eq_c ref1_ov ref1_uv]
    decide
  have h2 : (mapExponent phaseCoeffMod3 (fourPhaseTildeB refutationD2)).coeff (-1) = 3 := by
    rw [fourPhaseTildeB_def, coeff_mapExponent_coloringAllowedInvariant]
    simp_rw [phaseCoeffMod3_tildeGIndex ref2_ov ref2_uv, coloringNumber_eq_c ref2_ov ref2_uv]
    decide
  intro h
  have hc := congrArg (fun x => (mapExponent phaseCoeffMod3 x).coeff (-1)) h
  rw [h1, h2] at hc; omega

/-- **Refutation of Theorem 4.1 (`\widetilde{C}`)**: `fourPhaseTildeC` is NOT invariant
under oriented planar Reidemeister equivalence `ReidemeisterEquiv`. -/
theorem fourPhaseTildeC_not_reidemeisterInvariant :
    ∃ (n m : ℕ) (D : BasedOrientedGaussCode n) (D' : BasedOrientedGaussCode m),
      IsPlanarKnotoid D ∧ IsPlanarKnotoid D' ∧ ReidemeisterEquiv D D' ∧
        fourPhaseTildeC D ≠ fourPhaseTildeC D' := by
  refine ⟨8, 8, refutationD1, refutationD2, isPlanarKnotoid_refutationD1,
    isPlanarKnotoid_refutationD2, reidemeisterEquiv_refutation, ?_⟩
  have h1 : (mapExponent phaseCoeffMod3 (fourPhaseTildeC refutationD1)).coeff (-1) = 0 := by
    rw [fourPhaseTildeC_def, coeff_mapExponent_coloringAllowedInvariant]
    simp_rw [phaseCoeffMod3_tildeHIndex ref1_ov ref1_uv, coloringNumber_eq_c ref1_ov ref1_uv]
    decide
  intro h
  have hc := congrArg (fun x => (mapExponent phaseCoeffMod3 x).coeff (-1)) h
  rw [h1, coeff_neg_one_fourPhaseTildeC_ref2] at hc; omega

/-- Standing-hypothesis non-vacuity witness: `refutationD2` is a planar 8-crossing knotoid diagram
with both `fourPhaseB refutationD2 ≠ 0` and `fourPhaseTildeC refutationD2 ≠ 0`. -/
theorem fourPhaseInvariance_nonvacuous :
    ∃ D : BasedOrientedGaussCode 8,
      IsPlanarKnotoid D ∧ fourPhaseB D ≠ 0 ∧ fourPhaseTildeC D ≠ 0 := by
  refine ⟨refutationD2, isPlanarKnotoid_refutationD2, ?_, ?_⟩
  · intro h0
    have hp : polyF refutationD2 = 0 := by
      rw [← mapExponent_phaseValueEvalOne_fourPhaseB, h0, map_zero]
    have hc : (polyF refutationD2).coeff 1 = 0 := by rw [hp, AddMonoidAlgebra.coeff_zero]; rfl
    rw [polyF_def, coloringAllowedInvariant_def] at hc
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hc
    rw [sum_eq_finSum] at hc
    have hsum : (finSum 8 fun c => (coloringNumber refutationD2 c •
        AddMonoidAlgebra.single (refutationD2.degree c) (1 : ℤ)).coeff 1) =
        finSum 8 fun c => if cDegree ref2OverVisit ref2UnderVisit refutationD2.sign c = 1 then
          cColNum ref2OverVisit ref2UnderVisit refutationD2.sign c else 0 := by
      congr 1; funext c
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        degree_eq_c ref2_ov ref2_uv, coloringNumber_eq_c ref2_ov ref2_uv]
      split_ifs <;> simp
    rw [hsum] at hc
    have hval : (finSum 8 fun c => if cDegree ref2OverVisit ref2UnderVisit refutationD2.sign c = 1
        then cColNum ref2OverVisit ref2UnderVisit refutationD2.sign c else 0) = -1 := by
      decide
    omega
  · intro h0
    have hc : (mapExponent phaseCoeffMod3 (fourPhaseTildeC refutationD2)).coeff (-1) = 0 := by
      rw [h0, map_zero, AddMonoidAlgebra.coeff_zero]; rfl
    rw [coeff_neg_one_fourPhaseTildeC_ref2] at hc; omega

end Refutation

end Papers.arxiv_2606_10362
