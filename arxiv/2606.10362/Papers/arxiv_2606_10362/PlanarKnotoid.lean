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

public import PaperLib.KnotTheory.GaussCode.KnotoidOperations
public import TauCeti.KnotTheory.GaussCode.PDCode.Basic
public import TauCeti.KnotTheory.PDCode.Planar
public import TauCeti.KnotTheory.GaussCode.Kink
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Planar Knotoid Diagrams, Zero-Height Knotoids, and Oriented Reidemeister Moves

This module formalizes Section 2 of Chen–An–Li (`arXiv:2606.10362v1`) on canonical
`TauCeti.BasedOrientedGaussCode` carriers:

* The knotoid ribbon graph on `Fin (4 * n) ⊕ Bool` (cutting the basepoint edge of
  `D.toOrientedPDCode` into 1-valent leg and head vertices), defining `IsPlanarKnotoid D`
  (`F = n + 1`, Euler characteristic `V - E + F = 2`) and `IsZeroHeight D` (planar knotoid whose
  leg and head lie on the same face).
* The exact equivalence `isZeroHeight_iff_toOrientedPDCode_isPlanar`: a knotoid diagram is
  zero-height iff its closed planar diagram `D.toOrientedPDCode.toPDCode` is planar.
* Polyak's generating set of oriented Reidemeister moves (`Omega1aStep`, `Omega1bStep`,
  `Omega2aStep`, `Omega3aStep`), crossing relabeling, `ReidemeisterEquiv`, `IsInvertible`,
  `IsAmphicheiral`, and `KnotoidHomotopy`.
-/

public section

namespace Papers.arxiv_2606_10362

open TauCeti TauCeti.BasedOrientedGaussCode KnotTheory.GaussCode

section Planarity

variable {n : ℕ}

/-- The incoming half-edge at visit `0` (attached to the leg in the knotoid ribbon graph). -/
@[expose] def firstInHalf (hn : 0 < n) : Fin (4 * n) :=
  visitHalfEdgeEquiv n (⟨0, by omega⟩, false)

/-- The outgoing half-edge at visit `2 * n - 1` (attached to the head in the knotoid ribbon
graph). -/
@[expose] def lastOutHalf (hn : 0 < n) : Fin (4 * n) :=
  visitHalfEdgeEquiv n (⟨2 * n - 1, by omega⟩, true)

theorem firstInHalf_ne_lastOutHalf (hn : 0 < n) : firstInHalf hn ≠ lastOutHalf hn := by
  intro h
  have h1 := visitHalfEdgeEquiv n |>.injective h
  simp at h1

/-- Vertex rotation permutation of the knotoid ribbon graph on `Fin (4 * n) ⊕ Bool`:
4-valent crossing rotations on `Sum.inl` and 1-valent leg (`Sum.inr false`) / head
(`Sum.inr true`) vertices on `Sum.inr`. -/
@[expose] noncomputable def knotoidVertexRot (D : BasedOrientedGaussCode n) :
    Equiv.Perm (Fin (4 * n) ⊕ Bool) :=
  Equiv.Perm.sumCongr D.toOrientedPDCode.toPDCode.crossingRotation 1

/-- Edge-pairing involution of the knotoid ribbon graph (`n > 0`): cuts the closed basepoint edge
`lastOutHalf -- firstInHalf` of `D.toOrientedPDCode` and attaches `firstInHalf` to the leg
`Sum.inr false` and `lastOutHalf` to the head `Sum.inr true`. -/
@[expose] noncomputable def knotoidEdgePair (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    Equiv.Perm (Fin (4 * n) ⊕ Bool) :=
  let a : Fin (4 * n) ⊕ Bool := Sum.inl (firstInHalf hn)
  let b : Fin (4 * n) ⊕ Bool := Sum.inl (lastOutHalf hn)
  let l : Fin (4 * n) ⊕ Bool := Sum.inr false
  let h : Fin (4 * n) ⊕ Bool := Sum.inr true
  Equiv.swap a l * Equiv.swap b h * Equiv.swap a b *
    Equiv.Perm.sumCongr D.toOrientedPDCode.toPDCode.edgePair.val 1

/-- Face permutation `σ₁ * σ₀` of the knotoid ribbon graph (`n > 0`). -/
@[expose] noncomputable def knotoidFacePerm (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    Equiv.Perm (Fin (4 * n) ⊕ Bool) :=
  knotoidEdgePair hn D * knotoidVertexRot D

/-- Number of faces of the knotoid ribbon graph of `D` (`1` for the crossingless diagram). -/
@[expose] noncomputable def knotoidFaceCount (D : BasedOrientedGaussCode n) : ℕ :=
  if hn : 0 < n then orbitCount (knotoidFacePerm hn D) else 1

theorem knotoidFaceCount_def (D : BasedOrientedGaussCode n) :
    knotoidFaceCount D = if hn : 0 < n then orbitCount (knotoidFacePerm hn D) else 1 :=
  rfl

/-- Computable face transition function `Fin (4 * n) ⊕ Bool → Fin (4 * n) ⊕ Bool` of the
knotoid ribbon graph (`n > 0`), coinciding with `knotoidFacePerm hn D`. -/
@[expose] def knotoidFacePermFun (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    Fin (4 * n) ⊕ Bool → Fin (4 * n) ⊕ Bool :=
  fun x =>
    let y : Fin (4 * n) ⊕ Bool :=
      match x with
      | Sum.inl u =>
        let p := (visitHalfEdgeEquiv n).symm u
        let c := D.visit p.1
        if p.2 = false then
          if D.over p.1 then
            if D.sign c = 1 then
              Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
            else
              Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
          else
            if D.sign c = 1 then
              Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
            else
              Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
        else
          if D.over p.1 then
            if D.sign c = 1 then
              Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
            else
              Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
          else
            if D.sign c = 1 then
              Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
            else
              Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
      | Sum.inr b => Sum.inr b
    match y with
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
          Sum.inl (visitHalfEdgeEquiv n (finRotate (2 * n) p.1, false))

/-- A knotoid diagram `D` is planar (`IsPlanarKnotoid D`) when its connected ribbon graph
(`V = n + 2` vertices, `E = 2 * n + 1` edges) has Euler characteristic `2`, i.e., `n + 1` faces. -/
@[expose] def IsPlanarKnotoid (D : BasedOrientedGaussCode n) : Prop :=
  knotoidFaceCount D = n + 1

theorem IsPlanarKnotoid_def (D : BasedOrientedGaussCode n) :
    IsPlanarKnotoid D ↔ knotoidFaceCount D = n + 1 :=
  Iff.rfl

/-- A knotoid diagram `D` is zero-height (`IsZeroHeight D`) when it is planar and its leg and head
vertices lie on the same face of the knotoid ribbon graph. -/
@[expose] def IsZeroHeight (D : BasedOrientedGaussCode n) : Prop :=
  IsPlanarKnotoid D ∧
    ∀ hn : 0 < n, (knotoidFacePerm hn D).SameCycle (Sum.inr false) (Sum.inr true)

theorem isPlanarKnotoid_empty : IsPlanarKnotoid (BasedOrientedGaussCode.empty) := by
  simp [IsPlanarKnotoid, knotoidFaceCount]

theorem isZeroHeight_empty : IsZeroHeight (BasedOrientedGaussCode.empty) := by
  refine ⟨isPlanarKnotoid_empty, fun hn => (Nat.not_lt_zero 0 hn).elim⟩

private theorem edgePair_invol (D : BasedOrientedGaussCode n) (x : Fin (4 * n)) :
    D.toOrientedPDCode.toPDCode.edgePair.val (D.toOrientedPDCode.toPDCode.edgePair.val x) = x :=
  (isPerfectMatching_iff.mp D.toOrientedPDCode.toPDCode.edgePair.prop).1 x

private theorem edgePair_ne_self (D : BasedOrientedGaussCode n) (x : Fin (4 * n)) :
    D.toOrientedPDCode.toPDCode.edgePair.val x ≠ x :=
  (isPerfectMatching_iff.mp D.toOrientedPDCode.toPDCode.edgePair.prop).2 x

private theorem finRotate_val_of_ne_zero {N : ℕ} (hN : N ≠ 0) (x : Fin N) :
    (finRotate N x).val = (x.val + 1) % N := by
  rcases Nat.exists_eq_succ_of_ne_zero hN with ⟨m, rfl⟩
  simp [Fin.val_add]

private theorem finRotate_last_eq_zero (hn : 0 < n) :
    finRotate (2 * n) ⟨2 * n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  ext
  rw [finRotate_val_of_ne_zero (by omega)]
  have h : 2 * n - 1 + 1 = 2 * n := by omega
  rw [h, Nat.mod_self]

private theorem finRotate_of_lt_succ {k : ℕ} (hk : k + 1 < 2 * n) :
    finRotate (2 * n) ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  ext
  rw [finRotate_val_of_ne_zero (by omega)]
  exact Nat.mod_eq_of_lt hk

private theorem edgePair_lastOutHalf (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    D.toOrientedPDCode.toPDCode.edgePair.val (lastOutHalf hn) = firstInHalf hn := by
  unfold lastOutHalf firstInHalf
  have h := D.toOrientedPDCode_edgePair_visitHalfEdge ⟨2 * n - 1, by omega⟩ true
  simp only [↓reduceIte] at h
  rw [h, finRotate_last_eq_zero hn]

private theorem edgePair_firstInHalf (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    D.toOrientedPDCode.toPDCode.edgePair.val (firstInHalf hn) = lastOutHalf hn := by
  have h := edgePair_lastOutHalf hn D
  have hinv := edgePair_invol D (lastOutHalf hn)
  rw [h] at hinv
  exact hinv

private theorem knotoidEdgePair_apply_firstInHalf (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    knotoidEdgePair hn D (Sum.inl (firstInHalf hn)) = Sum.inr false := by
  have hab : (Sum.inl (firstInHalf hn) : Fin (4 * n) ⊕ Bool) ≠ Sum.inl (lastOutHalf hn) :=
    fun h => firstInHalf_ne_lastOutHalf hn (Sum.inl.inj h)
  simp [knotoidEdgePair, edgePair_firstInHalf hn D, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hab (by simp : Sum.inl (firstInHalf hn) ≠ Sum.inr true)]

private theorem knotoidEdgePair_apply_lastOutHalf (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    knotoidEdgePair hn D (Sum.inl (lastOutHalf hn)) = Sum.inr true := by
  have hab : (Sum.inl (lastOutHalf hn) : Fin (4 * n) ⊕ Bool) ≠ Sum.inl (firstInHalf hn) :=
    fun h => firstInHalf_ne_lastOutHalf hn (Sum.inl.inj h).symm
  simp [knotoidEdgePair, edgePair_lastOutHalf hn D, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (by simp : Sum.inr true ≠ Sum.inl (firstInHalf hn))
      (by simp : (Sum.inr true : Fin (4 * n) ⊕ Bool) ≠ Sum.inr false)]

private theorem knotoidEdgePair_apply_leg (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    knotoidEdgePair hn D (Sum.inr false) = Sum.inl (firstInHalf hn) := by
  simp [knotoidEdgePair,
    Equiv.swap_apply_of_ne_of_ne (by simp : (Sum.inr false : Fin (4 * n) ⊕ Bool) ≠
      Sum.inl (firstInHalf hn))
      (by simp : (Sum.inr false : Fin (4 * n) ⊕ Bool) ≠ Sum.inl (lastOutHalf hn)),
    Equiv.swap_apply_of_ne_of_ne (by simp : (Sum.inr false : Fin (4 * n) ⊕ Bool) ≠
      Sum.inl (lastOutHalf hn))
      (by simp : (Sum.inr false : Fin (4 * n) ⊕ Bool) ≠ Sum.inr true)]

private theorem knotoidEdgePair_apply_head (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    knotoidEdgePair hn D (Sum.inr true) = Sum.inl (lastOutHalf hn) := by
  simp [knotoidEdgePair,
    Equiv.swap_apply_of_ne_of_ne (by simp : (Sum.inr true : Fin (4 * n) ⊕ Bool) ≠
      Sum.inl (firstInHalf hn))
      (by simp : (Sum.inr true : Fin (4 * n) ⊕ Bool) ≠ Sum.inl (lastOutHalf hn)),
    Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne
      (fun h => firstInHalf_ne_lastOutHalf hn (Sum.inl.inj h).symm)
      (by simp : (Sum.inl (lastOutHalf hn) : Fin (4 * n) ⊕ Bool) ≠ Sum.inr false)]

private theorem knotoidEdgePair_apply_inl_of_ne (hn : 0 < n) (D : BasedOrientedGaussCode n)
    {x : Fin (4 * n)} (hx1 : x ≠ firstInHalf hn) (hx2 : x ≠ lastOutHalf hn) :
    knotoidEdgePair hn D (Sum.inl x) = Sum.inl (D.toOrientedPDCode.toPDCode.edgePair.val x) := by
  have hy1 : D.toOrientedPDCode.toPDCode.edgePair.val x ≠ firstInHalf hn := by
    intro h
    apply hx2
    have hinv := edgePair_invol D x
    rw [h, edgePair_firstInHalf hn D] at hinv
    exact hinv.symm
  have hy2 : D.toOrientedPDCode.toPDCode.edgePair.val x ≠ lastOutHalf hn := by
    intro h
    apply hx1
    have hinv := edgePair_invol D x
    rw [h, edgePair_lastOutHalf hn D] at hinv
    exact hinv.symm
  simp only [knotoidEdgePair, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => hy1 (Sum.inl.inj h)) (fun h => hy2 (Sum.inl.inj h)),
    Equiv.swap_apply_of_ne_of_ne (fun h => hy2 (Sum.inl.inj h)) (by simp),
    Equiv.swap_apply_of_ne_of_ne (fun h => hy1 (Sum.inl.inj h)) (by simp)]

private theorem knotoidEdgePair_involutive (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    Function.Involutive (knotoidEdgePair hn D) := by
  intro x
  cases x with
  | inr b =>
    cases b
    · rw [knotoidEdgePair_apply_leg, knotoidEdgePair_apply_firstInHalf]
    · rw [knotoidEdgePair_apply_head, knotoidEdgePair_apply_lastOutHalf]
  | inl u =>
    by_cases h1 : u = firstInHalf hn
    · subst h1
      rw [knotoidEdgePair_apply_firstInHalf, knotoidEdgePair_apply_leg]
    · by_cases h2 : u = lastOutHalf hn
      · subst h2
        rw [knotoidEdgePair_apply_lastOutHalf, knotoidEdgePair_apply_head]
      · rw [knotoidEdgePair_apply_inl_of_ne hn D h1 h2]
        have hy1 : D.toOrientedPDCode.toPDCode.edgePair.val u ≠ firstInHalf hn := by
          intro h; apply h2
          have := edgePair_invol D u
          rw [h, edgePair_firstInHalf hn D] at this; exact this.symm
        have hy2 : D.toOrientedPDCode.toPDCode.edgePair.val u ≠ lastOutHalf hn := by
          intro h; apply h1
          have := edgePair_invol D u
          rw [h, edgePair_lastOutHalf hn D] at this; exact this.symm
        rw [knotoidEdgePair_apply_inl_of_ne hn D hy1 hy2, edgePair_invol D u]

private theorem knotoidEdgePair_fixed_false (hn : 0 < n) (D : BasedOrientedGaussCode n)
    (x : Fin (4 * n) ⊕ Bool) : knotoidEdgePair hn D x ≠ x := by
  cases x with
  | inr b =>
    cases b
    · rw [knotoidEdgePair_apply_leg]; simp
    · rw [knotoidEdgePair_apply_head]; simp
  | inl u =>
    by_cases h1 : u = firstInHalf hn
    · subst h1; rw [knotoidEdgePair_apply_firstInHalf]; simp
    · by_cases h2 : u = lastOutHalf hn
      · subst h2; rw [knotoidEdgePair_apply_lastOutHalf]; simp
      · rw [knotoidEdgePair_apply_inl_of_ne hn D h1 h2]
        intro heq
        exact edgePair_ne_self D u (Sum.inl.inj heq)

private theorem orbitCount_sumCongr_one {α β : Type*} [Finite α] [Fintype β]
    (σ : Equiv.Perm α) :
    orbitCount (Equiv.Perm.sumCongr σ (1 : Equiv.Perm β)) = orbitCount σ + Fintype.card β := by
  classical
  let e : Quotient (Equiv.Perm.SameCycle.setoid (Equiv.Perm.sumCongr σ (1 : Equiv.Perm β))) ≃
      Quotient (Equiv.Perm.SameCycle.setoid σ) ⊕ β :=
    { toFun := Quotient.lift
        (fun x => match x with
          | Sum.inl a => Sum.inl (Quotient.mk _ a)
          | Sum.inr b => Sum.inr b)
        (by
          intro x y hxy
          rcases hxy with ⟨k, rfl⟩
          cases x with
          | inl a =>
            have hk : ((Equiv.Perm.sumCongr σ (1 : Equiv.Perm β)) ^ k) (Sum.inl a) =
                Sum.inl ((σ ^ k) a) := by
              rw [Equiv.Perm.sumCongr_zpow]; simp
            rw [hk]
            exact congrArg Sum.inl (Quotient.sound ⟨k, rfl⟩)
          | inr b =>
            have hk : ((Equiv.Perm.sumCongr σ (1 : Equiv.Perm β)) ^ k) (Sum.inr b) =
                Sum.inr b := by
              rw [Equiv.Perm.sumCongr_zpow]; simp
            rw [hk])
      invFun := fun s => match s with
        | Sum.inl q => Quotient.lift (fun a => Quotient.mk _ (Sum.inl a))
            (by
              intro a₁ a₂ ⟨k, hk⟩
              refine Quotient.sound ⟨k, ?_⟩
              rw [Equiv.Perm.sumCongr_zpow]; simp [hk]) q
        | Sum.inr b => Quotient.mk _ (Sum.inr b)
      left_inv := by
        intro q
        refine Quotient.inductionOn q fun x => ?_
        cases x <;> rfl
      right_inv := by
        intro s
        cases s with
        | inl q =>
          refine Quotient.inductionOn q fun a => rfl
        | inr b => rfl }
  rw [orbitCount_def, orbitCount_def, Nat.card_congr e, Nat.card_sum,
    Nat.card_eq_fintype_card (α := β)]

private theorem orbitCount_knotoidVertexRot (D : BasedOrientedGaussCode n) :
    orbitCount (knotoidVertexRot D) = n + 2 := by
  rw [knotoidVertexRot, orbitCount_sumCongr_one, PDCode.orbitCount_crossingRotation]
  simp

private theorem orbitCount_knotoidEdgePair (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    orbitCount (knotoidEdgePair hn D) = 2 * n + 1 := by
  classical
  have hinv := knotoidEdgePair_involutive hn D
  have hfix := knotoidEdgePair_fixed_false hn D
  have hcard : 2 * orbitCount (knotoidEdgePair hn D) = Fintype.card (Fin (4 * n) ⊕ Bool) := by
    let Q := Quotient (Equiv.Perm.SameCycle.setoid (knotoidEdgePair hn D))
    have hsum : ∑ q : Q, (Finset.univ.filter fun x => Quotient.mk _ x = q).card =
        Fintype.card (Fin (4 * n) ⊕ Bool) := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := fun x : Fin (4 * n) ⊕ Bool => (Quotient.mk _ x : Q))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa using h.symm
    have htwo : ∀ q : Q, (Finset.univ.filter fun x => Quotient.mk _ x = q).card = 2 := by
      intro q
      refine Quotient.inductionOn q fun a => ?_
      have hset : (Finset.univ.filter fun x =>
          Quotient.mk (Equiv.Perm.SameCycle.setoid (knotoidEdgePair hn D)) x =
            Quotient.mk _ a) = {a, knotoidEdgePair hn D a} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [Quotient.eq]
        exact hinv.sameCycle_iff x a
      rw [hset, Finset.card_pair (Ne.symm (hfix a))]
    simp_rw [htwo, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have hq : Fintype.card Q = orbitCount (knotoidEdgePair hn D) := by
      rw [orbitCount_def, Nat.card_eq_fintype_card]
    omega
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hcard
  omega

private theorem crossingRotation_sq_visitHalfEdge (D : BasedOrientedGaussCode n)
    (i : Fin (2 * n)) :
    D.toOrientedPDCode.toPDCode.crossingRotation
        (D.toOrientedPDCode.toPDCode.crossingRotation (visitHalfEdgeEquiv n (i, false))) =
      visitHalfEdgeEquiv n (i, true) := by
  let P := D.toOrientedPDCode.toPDCode
  have hslot : ∃ s : Fin 4,
      D.crossingVisit (D.visit i) s = i ∧ D.crossingOutgoing (D.visit i) s = false := by
    have hbij : Function.Bijective (fun p : Fin n × Fin 4 =>
        visitHalfEdgeEquiv n (D.crossingVisit p.1 p.2, D.crossingOutgoing p.1 p.2)) := by
      have heq : (fun p : Fin n × Fin 4 =>
          visitHalfEdgeEquiv n (D.crossingVisit p.1 p.2, D.crossingOutgoing p.1 p.2)) =
          fun p => D.toOrientedPDCode.halfEdge (PDCode.crossingSlotEquiv n p) := by
        funext p
        exact (D.toOrientedPDCode_crossing p.1 p.2).symm
      rw [heq]
      exact D.toOrientedPDCode.halfEdge.bijective.comp (PDCode.crossingSlotEquiv n).bijective
    rcases hbij.2 (visitHalfEdgeEquiv n (i, false)) with ⟨⟨c, s⟩, hcs⟩
    have hpair := (visitHalfEdgeEquiv n).injective hcs
    have hcv : D.crossingVisit c s = i := congrArg Prod.fst hpair
    have hco : D.crossingOutgoing c s = false := congrArg Prod.snd hpair
    have hvc : c = D.visit i := by rw [← hcv, D.visit_crossingVisit]
    subst hvc
    exact ⟨s, hcv, hco⟩
  rcases hslot with ⟨s, hs_v, hs_o⟩
  have ha : visitHalfEdgeEquiv n (i, false) =
      P.halfEdge (PDCode.crossingSlotEquiv n (D.visit i, s)) := by
    change visitHalfEdgeEquiv n (i, false) =
      D.toOrientedPDCode.halfEdge (PDCode.crossingSlotEquiv n (D.visit i, s))
    rw [D.toOrientedPDCode_crossing, hs_v, hs_o]
  rw [ha, PDCode.crossingRotation_crossing, PDCode.crossing_apply, PDCode.crossingRotation_crossing,
    PDCode.crossing_apply]
  have hc : (s + 1) + 1 = PDCode.oppositeCrossingSlot s := by
    rw [PDCode.oppositeCrossingSlot_apply, add_assoc]
    rfl
  rw [hc]
  change D.toOrientedPDCode.halfEdge
      (PDCode.crossingSlotEquiv n (D.visit i, PDCode.oppositeCrossingSlot s)) = _
  rw [D.toOrientedPDCode_crossing, D.crossingVisit_oppositeCrossingSlot,
    D.crossingOutgoing_oppositeCrossingSlot, hs_v, hs_o]
  rfl

private theorem crossingRotation_mem_orbit_step (D : BasedOrientedGaussCode n) (i : Fin (2 * n)) :
    visitHalfEdgeEquiv n (i, true) ∈
      MulAction.orbit D.toOrientedPDCode.toPDCode.toPermutationTriple.monodromyGroup
        (visitHalfEdgeEquiv n (i, false)) := by
  let P := D.toOrientedPDCode.toPDCode
  refine ⟨⟨P.crossingRotation * P.crossingRotation,
    Subgroup.mul_mem _ (PDCode.crossingRotation_mem_monodromyGroup P)
      (PDCode.crossingRotation_mem_monodromyGroup P)⟩, ?_⟩
  simpa [Equiv.Perm.mul_apply] using crossingRotation_sq_visitHalfEdge D i

/-- Every based oriented Gauss code with `n > 0` has a connected closed `PDCode` permutation triple
(since the single strand visits all `2 * n` crossing sites in order). -/
theorem isConnected_toOrientedPDCode (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    D.toOrientedPDCode.toPDCode.toPermutationTriple.IsConnected := by
  let P := D.toOrientedPDCode.toPDCode
  let G := P.toPermutationTriple.monodromyGroup
  have h2n : 0 < 2 * n := by omega
  let base := visitHalfEdgeEquiv n (⟨0, h2n⟩, false)
  have hstep : ∀ k : ℕ, (hk : k < 2 * n) →
      visitHalfEdgeEquiv n (⟨k, hk⟩, false) ∈ MulAction.orbit G base := by
    intro k
    induction k with
    | zero => intro _; exact MulAction.mem_orbit_self _
    | succ k ih =>
      intro hk
      have hk' : k < 2 * n := by omega
      have h1 := ih hk'
      have h2 := crossingRotation_mem_orbit_step D ⟨k, hk'⟩
      have h3 : visitHalfEdgeEquiv n (⟨k + 1, hk⟩, false) ∈
          MulAction.orbit G (visitHalfEdgeEquiv n (⟨k, hk'⟩, true)) := by
        refine ⟨⟨P.edgePair.val, PDCode.edgePair_mem_monodromyGroup P⟩, ?_⟩
        change P.edgePair.val (visitHalfEdgeEquiv n (⟨k, hk'⟩, true)) =
          visitHalfEdgeEquiv n (⟨k + 1, hk⟩, false)
        rw [D.toOrientedPDCode_edgePair_visitHalfEdge ⟨k, hk'⟩ true]
        simp only [↓reduceIte, finRotate_of_lt_succ hk]
      exact MulAction.orbit_eq_iff.mpr h1 ▸ MulAction.orbit_eq_iff.mpr h2 ▸ h3
  have hall : ∀ h : Fin (4 * n), h ∈ MulAction.orbit G base := by
    intro h
    obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective h
    have hi : visitHalfEdgeEquiv n (i, false) ∈ MulAction.orbit G base := by
      simpa using hstep i.val i.isLt
    cases b
    · exact hi
    · exact MulAction.orbit_eq_iff.mpr hi ▸ crossingRotation_mem_orbit_step D i
  rw [PermutationTriple.isConnected_iff]
  refine ⟨by omega, ⟨fun x y => ?_⟩⟩
  obtain ⟨gx, hgx⟩ := hall x
  obtain ⟨gy, hgy⟩ := hall y
  refine ⟨gy * gx⁻¹, ?_⟩
  rw [mul_smul, ← hgx, inv_smul_smul]
  exact hgy

private theorem knotoid_monodromy_pretransitive (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    MulAction.IsPretransitive
      (Subgroup.closure ({knotoidVertexRot D, knotoidEdgePair hn D} :
        Set (Equiv.Perm (Fin (4 * n) ⊕ Bool))))
      (Fin (4 * n) ⊕ Bool) := by
  let K := Subgroup.closure ({knotoidVertexRot D, knotoidEdgePair hn D} :
    Set (Equiv.Perm (Fin (4 * n) ⊕ Bool)))
  have hrot : knotoidVertexRot D ∈ K := Subgroup.subset_closure (by simp)
  have hedge : knotoidEdgePair hn D ∈ K := Subgroup.subset_closure (by simp)
  have h2n : 0 < 2 * n := by omega
  let base : Fin (4 * n) ⊕ Bool := Sum.inl (firstInHalf hn)
  have hrot_step : ∀ i : Fin (2 * n),
      (Sum.inl (visitHalfEdgeEquiv n (i, true)) : Fin (4 * n) ⊕ Bool) ∈
        MulAction.orbit K (Sum.inl (visitHalfEdgeEquiv n (i, false))) := by
    intro i
    refine ⟨⟨knotoidVertexRot D * knotoidVertexRot D, Subgroup.mul_mem _ hrot hrot⟩, ?_⟩
    change knotoidVertexRot D (knotoidVertexRot D (Sum.inl (visitHalfEdgeEquiv n (i, false)))) =
      Sum.inl (visitHalfEdgeEquiv n (i, true))
    simp only [knotoidVertexRot, Equiv.Perm.sumCongr_apply, Sum.map_inl]
    exact congrArg Sum.inl (crossingRotation_sq_visitHalfEdge D i)
  have hstep : ∀ k : ℕ, (hk : k < 2 * n) →
      (Sum.inl (visitHalfEdgeEquiv n (⟨k, hk⟩, false)) : Fin (4 * n) ⊕ Bool) ∈
        MulAction.orbit K base := by
    intro k
    induction k with
    | zero => intro _; exact MulAction.mem_orbit_self _
    | succ k ih =>
      intro hk
      have hk' : k < 2 * n := by omega
      have h1 := ih hk'
      have h2 := hrot_step ⟨k, hk'⟩
      have hne1 : visitHalfEdgeEquiv n (⟨k, hk'⟩, true) ≠ firstInHalf hn := by
        intro h; have := (visitHalfEdgeEquiv n).injective h; simp at this
      have hne2 : visitHalfEdgeEquiv n (⟨k, hk'⟩, true) ≠ lastOutHalf hn := by
        intro h; have := (visitHalfEdgeEquiv n).injective h
        have hv : k = 2 * n - 1 := by simpa [Fin.ext_iff] using congrArg Prod.fst this
        omega
      have h3 : (Sum.inl (visitHalfEdgeEquiv n (⟨k + 1, hk⟩, false)) : Fin (4 * n) ⊕ Bool) ∈
          MulAction.orbit K (Sum.inl (visitHalfEdgeEquiv n (⟨k, hk'⟩, true))) := by
        refine ⟨⟨knotoidEdgePair hn D, hedge⟩, ?_⟩
        change knotoidEdgePair hn D (Sum.inl (visitHalfEdgeEquiv n (⟨k, hk'⟩, true))) = _
        rw [knotoidEdgePair_apply_inl_of_ne hn D hne1 hne2]
        congr 1
        rw [D.toOrientedPDCode_edgePair_visitHalfEdge ⟨k, hk'⟩ true]
        simp only [↓reduceIte, finRotate_of_lt_succ hk]
      exact MulAction.orbit_eq_iff.mpr h1 ▸ MulAction.orbit_eq_iff.mpr h2 ▸ h3
  have hall : ∀ x : Fin (4 * n) ⊕ Bool, x ∈ MulAction.orbit K base := by
    intro x
    cases x with
    | inl u =>
      obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective u
      have hi : (Sum.inl (visitHalfEdgeEquiv n (i, false)) : Fin (4 * n) ⊕ Bool) ∈
          MulAction.orbit K base := by simpa using hstep i.val i.isLt
      cases b
      · exact hi
      · exact MulAction.orbit_eq_iff.mpr hi ▸ hrot_step i
    | inr b =>
      cases b
      · refine ⟨⟨knotoidEdgePair hn D, hedge⟩, ?_⟩
        exact knotoidEdgePair_apply_firstInHalf hn D
      · have hlast_in : (Sum.inl (visitHalfEdgeEquiv n (⟨2 * n - 1, by omega⟩, false)) :
            Fin (4 * n) ⊕ Bool) ∈ MulAction.orbit K base := hstep (2 * n - 1) (by omega)
        have hlast_out : (Sum.inl (lastOutHalf hn) : Fin (4 * n) ⊕ Bool) ∈
            MulAction.orbit K base :=
          MulAction.orbit_eq_iff.mpr hlast_in ▸ hrot_step ⟨2 * n - 1, by omega⟩
        have hhead : (Sum.inr true : Fin (4 * n) ⊕ Bool) ∈
            MulAction.orbit K (Sum.inl (lastOutHalf hn)) :=
          ⟨⟨knotoidEdgePair hn D, hedge⟩, knotoidEdgePair_apply_lastOutHalf hn D⟩
        exact MulAction.orbit_eq_iff.mpr hlast_out ▸ hhead
  refine ⟨fun x y => ?_⟩
  obtain ⟨gx, hgx⟩ := hall x
  obtain ⟨gy, hgy⟩ := hall y
  refine ⟨gy * gx⁻¹, ?_⟩
  rw [mul_smul, ← hgx, inv_smul_smul]
  exact hgy

/-- Euler's inequality for the knotoid ribbon graph: `knotoidFaceCount D ≤ n + 1`. -/
theorem knotoidFaceCount_le (D : BasedOrientedGaussCode n) :
    knotoidFaceCount D ≤ n + 1 := by
  by_cases hn : 0 < n
  · simp only [knotoidFaceCount, hn, ↓reduceDIte]
    have hle := Equiv.Perm.orbitCount_add_orbitCount_add_orbitCount_mul_le
      (knotoidVertexRot D) (knotoidEdgePair hn D)
    have htrans : MulAction.IsPretransitive
        (Subgroup.closure ({knotoidVertexRot D, knotoidEdgePair hn D} :
          Set (Equiv.Perm (Fin (4 * n) ⊕ Bool))))
        (Fin (4 * n) ⊕ Bool) := knotoid_monodromy_pretransitive hn D
    have hne : Nonempty (Fin (4 * n) ⊕ Bool) := ⟨Sum.inr false⟩
    have hsub : Subsingleton
        (MulAction.orbitRel.Quotient
          (Subgroup.closure ({knotoidVertexRot D, knotoidEdgePair hn D} :
            Set (Equiv.Perm (Fin (4 * n) ⊕ Bool))))
          (Fin (4 * n) ⊕ Bool)) := by
      refine ⟨fun q₁ q₂ => ?_⟩
      refine Quotient.inductionOn₂ q₁ q₂ fun x y => Quotient.sound ?_
      exact @MulAction.exists_smul_eq _ _ _ htrans y x
    have hcard_orb : Nat.card
        (MulAction.orbitRel.Quotient
          (Subgroup.closure ({knotoidVertexRot D, knotoidEdgePair hn D} :
            Set (Equiv.Perm (Fin (4 * n) ⊕ Bool))))
          (Fin (4 * n) ⊕ Bool)) = 1 := @Nat.card_unique _ ⟨Quotient.mk _ (Sum.inr false)⟩ hsub
    have hcard_α : Nat.card (Fin (4 * n) ⊕ Bool) = 4 * n + 2 := by
      rw [Nat.card_eq_fintype_card]; simp
    rw [orbitCount_knotoidVertexRot, orbitCount_knotoidEdgePair hn D, hcard_α, hcard_orb] at hle
    change orbitCount (knotoidEdgePair hn D * knotoidVertexRot D) ≤ n + 1
    omega
  · simp only [knotoidFaceCount, hn, ↓reduceDIte]
    omega

private theorem knotoidFacePerm_decomp (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    knotoidFacePerm hn D =
      Equiv.swap (Sum.inl (firstInHalf hn)) (Sum.inr false) *
        (Equiv.swap (Sum.inl (lastOutHalf hn)) (Sum.inr true) *
          (Equiv.swap (Sum.inl (firstInHalf hn)) (Sum.inl (lastOutHalf hn)) *
            Equiv.Perm.sumCongr D.toOrientedPDCode.toPDCode.facePerm 1)) := by
  simp only [knotoidFacePerm, knotoidEdgePair, knotoidVertexRot, mul_assoc]
  congr 3
  ext x
  cases x <;> simp [PDCode.facePerm_apply]

private theorem not_sameCycle_of_fixed {α : Type*} {σ : Equiv.Perm α} {x y : α}
    (hfix : σ y = y) (hne : x ≠ y) : ¬ σ.SameCycle x y := by
  intro hsc
  have h : (x = y) = (y = y) :=
    hsc.apply_eq_of_apply_eq (f := fun z => z = y) fun z =>
      propext ⟨fun hz => σ.injective (hz.trans hfix.symm), fun hz => hz ▸ hfix⟩
  exact hne (h.mpr rfl)

private theorem perm_mem_periodicPts {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α) :
    x ∈ Function.periodicPts (σ : α → α) := by
  let _ := Fintype.ofFinite α
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  change ((σ : α → α)^[orderOf σ]) x = x
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]

private theorem knotoidFaceCount_and_sameCycle (hn : 0 < n) (D : BasedOrientedGaussCode n) :
    ((knotoidFacePerm hn D).SameCycle (Sum.inr false) (Sum.inr true) ∧
        orbitCount (knotoidFacePerm hn D) + 1 = D.toOrientedPDCode.toPDCode.faceCount) ∨
      (¬ (knotoidFacePerm hn D).SameCycle (Sum.inr false) (Sum.inr true) ∧
        orbitCount (knotoidFacePerm hn D) = D.toOrientedPDCode.toPDCode.faceCount + 1) := by
  let fC := D.toOrientedPDCode.toPDCode.facePerm
  let f₀ : Equiv.Perm (Fin (4 * n) ⊕ Bool) := Equiv.Perm.sumCongr fC 1
  let a : Fin (4 * n) ⊕ Bool := Sum.inl (firstInHalf hn)
  let b : Fin (4 * n) ⊕ Bool := Sum.inl (lastOutHalf hn)
  let l : Fin (4 * n) ⊕ Bool := Sum.inr false
  let h : Fin (4 * n) ⊕ Bool := Sum.inr true
  let f₁ := Equiv.swap a b * f₀
  let f₂ := Equiv.swap b h * f₁
  have hfK : knotoidFacePerm hn D = Equiv.swap a l * f₂ := knotoidFacePerm_decomp hn D
  have hab : a ≠ b := fun heq => firstInHalf_ne_lastOutHalf hn (Sum.inl.inj heq)
  have hf0_card : orbitCount f₀ = D.toOrientedPDCode.toPDCode.faceCount + 2 := by
    rw [PDCode.faceCount_def]
    simp [f₀, fC]
  have hf₁_h : f₁ h = h := by
    simp [f₁, f₀, a, b, h, Equiv.swap_apply_of_ne_of_ne]
  have hf₁_l : f₁ l = l := by
    simp [f₁, f₀, a, b, l, Equiv.swap_apply_of_ne_of_ne]
  have hnot_bh : ¬ f₁.SameCycle b h := not_sameCycle_of_fixed hf₁_h (by simp [b, h])
  have hf₂_card : orbitCount f₂ + 1 = orbitCount f₁ :=
    orbitCount_swap_mul_add_one_of_not_sameCycle hnot_bh
  have hf₂_bh : f₂.SameCycle b h :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle (perm_mem_periodicPts f₁ h) hnot_bh
  have hf₂_l : f₂ l = l := by
    simp [f₂, hf₁_l, b, h, l, Equiv.swap_apply_of_ne_of_ne]
  have hnot_al : ¬ f₂.SameCycle a l := not_sameCycle_of_fixed hf₂_l (by simp [a, l])
  have hfK_card : orbitCount (knotoidFacePerm hn D) + 1 = orbitCount f₂ := by
    rw [hfK]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle hnot_al
  have hfK_al : (knotoidFacePerm hn D).SameCycle a l := by
    rw [hfK]
    exact sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (perm_mem_periodicPts f₂ l) hnot_al
  by_cases hsc : f₀.SameCycle a b
  · right
    have hf₁_card : orbitCount f₁ = orbitCount f₀ + 1 :=
      orbitCount_swap_mul_of_sameCycle hab hsc
    have hnot_ab1 : ¬ f₁.SameCycle a b := not_sameCycle_swap_mul_of_ne_of_sameCycle hab hsc
    have hnot_ah1 : ¬ f₁.SameCycle a h := not_sameCycle_of_fixed hf₁_h (by simp [a, h])
    have hnot_ah2 : ¬ f₂.SameCycle a h := by
      intro hah2
      rcases Equiv.Perm.SameCycle.sameCycle_or_of_swap_mul hah2 with hah1 | ⟨ha1, _⟩
      · exact hnot_ah1 hah1
      · rcases ha1 with hab1 | hah1
        · exact hnot_ab1 hab1
        · exact hnot_ah1 hah1
    have hnot_hl2 : ¬ f₂.SameCycle h l := not_sameCycle_of_fixed hf₂_l (by simp [h, l])
    have hnot_lh : ¬ (knotoidFacePerm hn D).SameCycle l h := by
      intro hlh
      have hahK : (knotoidFacePerm hn D).SameCycle a h := hfK_al.trans hlh
      rw [hfK] at hahK
      rcases Equiv.Perm.SameCycle.sameCycle_or_of_swap_mul hahK with hah2 | ⟨_, hh2⟩
      · exact hnot_ah2 hah2
      · rcases hh2 with hha2 | hhl2
        · exact hnot_ah2 hha2.symm
        · exact hnot_hl2 hhl2
    exact ⟨hnot_lh, by omega⟩
  · left
    have hf₁_card : orbitCount f₁ + 1 = orbitCount f₀ :=
      orbitCount_swap_mul_add_one_of_not_sameCycle hsc
    have hab1 : f₁.SameCycle a b :=
      sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle (perm_mem_periodicPts f₀ b) hsc
    have hab2 : f₂.SameCycle a b := Equiv.Perm.SameCycle.swap_mul_of_sameCycle hf₂_bh hab1
    have hah2 : f₂.SameCycle a h := hab2.trans hf₂_bh
    have hahK : (knotoidFacePerm hn D).SameCycle a h := by
      rw [hfK]
      exact Equiv.Perm.SameCycle.swap_mul_of_sameCycle (by rwa [← hfK]) hah2
    exact ⟨hfK_al.symm.trans hahK, by omega⟩

/-- **Zero-height characterization**: a knotoid diagram `D` is zero-height (`IsZeroHeight D`,
planar with leg and head in the same face) if and only if its closed planar diagram
`D.toOrientedPDCode.toPDCode` is planar. -/
theorem isZeroHeight_iff_toOrientedPDCode_isPlanar (D : BasedOrientedGaussCode n) :
    IsZeroHeight D ↔ D.toOrientedPDCode.toPDCode.IsPlanar := by
  by_cases hn : 0 < n
  · have hconn : D.toOrientedPDCode.toPDCode.toPermutationTriple.IsConnected :=
      isConnected_toOrientedPDCode hn D
    rw [PDCode.isPlanar_iff_faceCount_eq_of_isConnected hconn]
    have hcases := knotoidFaceCount_and_sameCycle hn D
    have hle := knotoidFaceCount_le D
    simp only [knotoidFaceCount, hn, ↓reduceDIte] at hle
    constructor
    · rintro ⟨hF, hsc⟩
      simp only [IsPlanarKnotoid, knotoidFaceCount, hn, ↓reduceDIte] at hF
      have hsc' := hsc hn
      rcases hcases with ⟨_, hEq⟩ | ⟨hnot, _⟩
      · omega
      · exact (hnot hsc').elim
    · intro hFC
      rcases hcases with ⟨hsc, hEq⟩ | ⟨_, hEq⟩
      · refine ⟨?_, fun _ => hsc⟩
        simp only [IsPlanarKnotoid, knotoidFaceCount, hn, ↓reduceDIte]
        omega
      · omega
  · have hn0 : n = 0 := by omega
    subst hn0
    constructor
    · intro _; exact PDCode.isPlanar_of_zero _
    · intro _
      refine ⟨by simp [IsPlanarKnotoid, knotoidFaceCount], fun h => (Nat.not_lt_zero 0 h).elim⟩

private theorem knotoidVertexRot_apply_inl (D : BasedOrientedGaussCode n) (u : Fin (4 * n)) :
    knotoidVertexRot D (Sum.inl u) =
      let p := (visitHalfEdgeEquiv n).symm u
      let c := D.visit p.1
      if p.2 = false then
        if D.over p.1 then
          if D.sign c = 1 then
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
          else
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
        else
          if D.sign c = 1 then
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
          else
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
      else
        if D.over p.1 then
          if D.sign c = 1 then
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
          else
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
        else
          if D.sign c = 1 then
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
          else
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true)) := by
  let p := (visitHalfEdgeEquiv n).symm u
  let c := D.visit p.1
  have hpartner : ∀ s : Fin 4,
      (D.over (D.crossingVisit c s) ≠ D.over p.1) →
        D.crossingVisit c s = D.partner.val p.1 := by
    intro s hne
    have hv : D.visit (D.crossingVisit c s) = D.visit p.1 := D.visit_crossingVisit c s
    rcases (D.visit_eq_iff _ _).mp hv with h | h
    · exact absurd (congrArg D.over h).symm hne
    · have this := congrArg D.partner.val h
      rw [(isPerfectMatching_iff.mp D.partner.prop).1 _] at this
      exact this.symm
  have hs_uniq : ∀ s : Fin 4,
      D.over (D.crossingVisit c s) = D.over p.1 →
      D.crossingOutgoing c s = p.2 →
      D.crossingVisit c s = p.1 := by
    intro s ho _
    have hv : D.visit (D.crossingVisit c s) = D.visit p.1 := D.visit_crossingVisit c s
    rcases (D.visit_eq_iff _ _).mp hv with h | h
    · exact h.symm
    · exact absurd (h ▸ ho.symm) (D.over_partner_ne _)
  rcases Int.units_eq_one_or (D.sign c) with hs | hs
  · have hco0 : D.crossingOutgoing c 0 = false := by simp [D.crossingOutgoing_def, hs]
    have hco1 : D.crossingOutgoing c 1 = false := by simp [D.crossingOutgoing_def, hs]
    have hco2 : D.crossingOutgoing c 2 = true := by simp [D.crossingOutgoing_def, hs]
    have hco3 : D.crossingOutgoing c 3 = true := by simp [D.crossingOutgoing_def, hs]
    have hov0 : D.over (D.crossingVisit c 0) = true := by simp [D.over_crossingVisit]
    have hov1 : D.over (D.crossingVisit c 1) = false := by simp [D.over_crossingVisit]
    have hov2 : D.over (D.crossingVisit c 2) = true := by simp [D.over_crossingVisit]
    have hov3 : D.over (D.crossingVisit c 3) = false := by simp [D.over_crossingVisit]
    let s₀ : Fin 4 :=
      if p.2 = false then if D.over p.1 then 0 else 1
      else if D.over p.1 then 2 else 3
    have hs_v : D.crossingVisit c s₀ = p.1 := by
      cases hb : p.2 <;> cases ho : D.over p.1 <;>
        simp only [s₀, hb, ho, Bool.false_eq_true, ↓reduceIte]
      · exact hs_uniq 1 (by simp [hov1, ho]) (by simp [hco1, hb])
      · exact hs_uniq 0 (by simp [hov0, ho]) (by simp [hco0, hb])
      · exact hs_uniq 3 (by simp [hov3, ho]) (by simp [hco3, hb])
      · exact hs_uniq 2 (by simp [hov2, ho]) (by simp [hco2, hb])
    have hs_o : D.crossingOutgoing c s₀ = p.2 := by
      cases hb : p.2 <;> cases ho : D.over p.1 <;> simp [s₀, hb, ho, hco0, hco1, hco2, hco3]
    have hu : u =
        D.toOrientedPDCode.toPDCode.halfEdge (PDCode.crossingSlotEquiv n (c, s₀)) := by
      rw [D.toOrientedPDCode_crossing, hs_v, hs_o]
      exact ((visitHalfEdgeEquiv n).apply_symm_apply u).symm
    change Sum.inl (D.toOrientedPDCode.toPDCode.crossingRotation u) = _
    rw [hu, PDCode.crossingRotation_crossing, PDCode.crossing_apply, ← hu]
    change Sum.inl
      (D.toOrientedPDCode.halfEdge (PDCode.crossingSlotEquiv n (c, s₀ + 1))) =
      if p.2 = false then
        if D.over p.1 then
          if D.sign c = 1 then
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
          else
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
        else
          if D.sign c = 1 then
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
          else
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
      else
        if D.over p.1 then
          if D.sign c = 1 then
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
          else
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
        else
          if D.sign c = 1 then
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
          else
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
    rw [D.toOrientedPDCode_crossing]
    cases hb : p.2 <;> cases ho : D.over p.1
    · have hs0_eq : s₀ = 1 := by simp [s₀, hb, ho]
      have ha : s₀ + 1 = 2 := by rw [hs0_eq]; decide
      have hp' := hpartner 2 (by simp [hov2, ho])
      rw [ha, hp', hco2]
      simp [hs]
    · have hs0_eq : s₀ = 0 := by simp [s₀, hb, ho]
      have ha : s₀ + 1 = 1 := by rw [hs0_eq]; decide
      have hp' := hpartner 1 (by simp [hov1, ho])
      rw [ha, hp', hco1]
      simp [hs]
    · have hs0_eq : s₀ = 3 := by simp [s₀, hb, ho]
      have ha : s₀ + 1 = 0 := by rw [hs0_eq]; decide
      have hp' := hpartner 0 (by simp [hov0, ho])
      rw [ha, hp', hco0]
      simp [hs]
    · have hs0_eq : s₀ = 2 := by simp [s₀, hb, ho]
      have ha : s₀ + 1 = 3 := by rw [hs0_eq]; decide
      have hp' := hpartner 3 (by simp [hov3, ho])
      rw [ha, hp', hco3]
      simp [hs]
  · have hne : D.sign c ≠ 1 := by rw [hs]; decide
    have hco0 : D.crossingOutgoing c 0 = false := by simp [D.crossingOutgoing_def, hne]
    have hco1 : D.crossingOutgoing c 1 = true := by simp [D.crossingOutgoing_def, hne]
    have hco2 : D.crossingOutgoing c 2 = true := by simp [D.crossingOutgoing_def, hne]
    have hco3 : D.crossingOutgoing c 3 = false := by simp [D.crossingOutgoing_def, hne]
    have hov0 : D.over (D.crossingVisit c 0) = true := by simp [D.over_crossingVisit]
    have hov1 : D.over (D.crossingVisit c 1) = false := by simp [D.over_crossingVisit]
    have hov2 : D.over (D.crossingVisit c 2) = true := by simp [D.over_crossingVisit]
    have hov3 : D.over (D.crossingVisit c 3) = false := by simp [D.over_crossingVisit]
    let s₀ : Fin 4 :=
      if p.2 = false then if D.over p.1 then 0 else 3
      else if D.over p.1 then 2 else 1
    have hs_v : D.crossingVisit c s₀ = p.1 := by
      cases hb : p.2 <;> cases ho : D.over p.1 <;>
        simp only [s₀, hb, ho, Bool.false_eq_true, ↓reduceIte]
      · exact hs_uniq 3 (by simp [hov3, ho]) (by simp [hco3, hb])
      · exact hs_uniq 0 (by simp [hov0, ho]) (by simp [hco0, hb])
      · exact hs_uniq 1 (by simp [hov1, ho]) (by simp [hco1, hb])
      · exact hs_uniq 2 (by simp [hov2, ho]) (by simp [hco2, hb])
    have hs_o : D.crossingOutgoing c s₀ = p.2 := by
      cases hb : p.2 <;> cases ho : D.over p.1 <;> simp [s₀, hb, ho, hco0, hco1, hco2, hco3]
    have hu : u =
        D.toOrientedPDCode.toPDCode.halfEdge (PDCode.crossingSlotEquiv n (c, s₀)) := by
      rw [D.toOrientedPDCode_crossing, hs_v, hs_o]
      exact ((visitHalfEdgeEquiv n).apply_symm_apply u).symm
    change Sum.inl (D.toOrientedPDCode.toPDCode.crossingRotation u) = _
    rw [hu, PDCode.crossingRotation_crossing, PDCode.crossing_apply, ← hu]
    change Sum.inl
      (D.toOrientedPDCode.halfEdge (PDCode.crossingSlotEquiv n (c, s₀ + 1))) =
      if p.2 = false then
        if D.over p.1 then
          if D.sign c = 1 then
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
          else
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
        else
          if D.sign c = 1 then
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
          else
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
      else
        if D.over p.1 then
          if D.sign c = 1 then
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
          else
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
        else
          if D.sign c = 1 then
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false))
          else
            Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))
    rw [D.toOrientedPDCode_crossing]
    cases hb : p.2 <;> cases ho : D.over p.1
    · have hs0_eq : s₀ = 3 := by simp [s₀, hb, ho]
      have ha : s₀ + 1 = 0 := by rw [hs0_eq]; decide
      have hp' := hpartner 0 (by simp [hov0, ho])
      rw [ha, hp', hco0]
      simp [hne]
    · have hs0_eq : s₀ = 0 := by simp [s₀, hb, ho]
      have ha : s₀ + 1 = 1 := by rw [hs0_eq]; decide
      have hp' := hpartner 1 (by simp [hov1, ho])
      rw [ha, hp', hco1]
      simp [hne]
    · have hs0_eq : s₀ = 1 := by simp [s₀, hb, ho]
      have ha : s₀ + 1 = 2 := by rw [hs0_eq]; decide
      have hp' := hpartner 2 (by simp [hov2, ho])
      rw [ha, hp', hco2]
      simp [hne]
    · have hs0_eq : s₀ = 2 := by simp [s₀, hb, ho]
      have ha : s₀ + 1 = 3 := by rw [hs0_eq]; decide
      have hp' := hpartner 3 (by simp [hov3, ho])
      rw [ha, hp', hco3]
      simp [hne]

theorem knotoidFacePermFun_eq (hn : 0 < n) (D : BasedOrientedGaussCode n)
    (x : Fin (4 * n) ⊕ Bool) :
    knotoidFacePerm hn D x = knotoidFacePermFun hn D x := by
  rw [knotoidFacePerm, Equiv.Perm.mul_apply]
  cases x with
  | inr b =>
    have hrot : knotoidVertexRot D (Sum.inr b) = Sum.inr b := by
      simp [knotoidVertexRot]
    rw [hrot]
    cases b
    · rw [knotoidEdgePair_apply_leg]
      simp [knotoidFacePermFun]
    · rw [knotoidEdgePair_apply_head]
      simp [knotoidFacePermFun]
  | inl u =>
    rw [knotoidVertexRot_apply_inl]
    dsimp only [knotoidFacePermFun]
    set p := (visitHalfEdgeEquiv n).symm u
    set c := D.visit p.1
    set nextU : Fin (4 * n) :=
      if p.2 = false then
        if D.over p.1 then
          if D.sign c = 1 then visitHalfEdgeEquiv n (D.partner.val p.1, false)
          else visitHalfEdgeEquiv n (D.partner.val p.1, true)
        else
          if D.sign c = 1 then visitHalfEdgeEquiv n (D.partner.val p.1, true)
          else visitHalfEdgeEquiv n (D.partner.val p.1, false)
      else
        if D.over p.1 then
          if D.sign c = 1 then visitHalfEdgeEquiv n (D.partner.val p.1, true)
          else visitHalfEdgeEquiv n (D.partner.val p.1, false)
        else
          if D.sign c = 1 then visitHalfEdgeEquiv n (D.partner.val p.1, false)
          else visitHalfEdgeEquiv n (D.partner.val p.1, true)
    have hsum : (if p.2 = false then
        if D.over p.1 then
          if D.sign c = 1 then (Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, false)) :
            Fin (4 * n) ⊕ Bool)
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
          else Sum.inl (visitHalfEdgeEquiv n (D.partner.val p.1, true))) = Sum.inl nextU := by
      simp only [nextU]
      cases p.2 <;> cases D.over p.1 <;> split_ifs <;> rfl
    rw [hsum]
    dsimp only
    by_cases h1 : nextU = firstInHalf hn
    · rw [h1, knotoidEdgePair_apply_firstInHalf]
      simp
    · by_cases h2 : nextU = lastOutHalf hn
      · have hne : lastOutHalf hn ≠ firstInHalf hn := (firstInHalf_ne_lastOutHalf hn).symm
        rw [h2, knotoidEdgePair_apply_lastOutHalf]
        simp [hne]
      · rw [knotoidEdgePair_apply_inl_of_ne hn D h1 h2]
        simp only [h1, ↓reduceIte, h2]
        obtain ⟨⟨i, b⟩, hq⟩ := (visitHalfEdgeEquiv n).surjective nextU
        rw [← hq, Equiv.symm_apply_apply]
        change Sum.inl (D.toOrientedPDCode.edgePair.val (visitHalfEdgeEquiv n (i, b))) = _
        rw [D.toOrientedPDCode_edgePair_visitHalfEdge i b]
        cases b <;> rfl

/-- Orbit-counting criterion for `IsPlanarKnotoid D` (`n > 0`): given `n + 1` pairwise distinct
representatives `rep : Fin (n + 1) → Fin (4 * n) ⊕ Bool` whose `knotoidFacePermFun` orbits
partition `Fin (4 * n) ⊕ Bool`, `IsPlanarKnotoid D` holds. -/
theorem isPlanarKnotoid_of_cycles (hn : 0 < n) (D : BasedOrientedGaussCode n)
    (rep : Fin (n + 1) → Fin (4 * n) ⊕ Bool) (len : Fin (n + 1) → ℕ)
    (hlen : ∀ i, 0 < len i)
    (hperiod : ∀ i, (knotoidFacePermFun hn D)^[len i] (rep i) = rep i)
    (hdisj : ∀ i j (k : ℕ), k < len j →
      (knotoidFacePermFun hn D)^[k] (rep j) = rep i → i = j)
    (hcover : ∀ x : Fin (4 * n) ⊕ Bool, ∃ (i : Fin (n + 1)) (k : ℕ),
      k < len i ∧ (knotoidFacePermFun hn D)^[k] (rep i) = x) :
    IsPlanarKnotoid D := by
  classical
  have hfun : (knotoidFacePerm hn D : Fin (4 * n) ⊕ Bool → Fin (4 * n) ⊕ Bool) =
      knotoidFacePermFun hn D := funext (knotoidFacePermFun_eq hn D)
  simp only [IsPlanarKnotoid, knotoidFaceCount, hn, ↓reduceDIte, orbitCount_def]
  let Q := Quotient (Equiv.Perm.SameCycle.setoid (knotoidFacePerm hn D))
  let toQ : Fin (n + 1) → Q := fun i => Quotient.mk _ (rep i)
  have hbij : Function.Bijective toQ := by
    constructor
    · intro i j hij
      have hsc : (knotoidFacePerm hn D).SameCycle (rep j) (rep i) := (Quotient.exact hij).symm
      rcases Equiv.Perm.SameCycle.exists_nat_pow_eq hsc with ⟨m, hm⟩
      rw [Equiv.Perm.coe_pow, hfun] at hm
      have hper : ∀ t : ℕ, (knotoidFacePermFun hn D)^[t * len j] (rep j) = rep j := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          have hm1 : (t + 1) * len j = t * len j + len j := Nat.succ_mul t (len j)
          rw [hm1, Function.iterate_add_apply, hperiod j, ih]
      have hk_lt : m % len j < len j := Nat.mod_lt m (hlen j)
      have hrem : (knotoidFacePermFun hn D)^[m % len j] (rep j) = rep i := by
        have hdiv : m % len j + (m / len j) * len j = m := by
          rw [add_comm, mul_comm]
          exact Nat.div_add_mod m (len j)
        rw [← hdiv, Function.iterate_add_apply, hper (m / len j)] at hm
        exact hm
      exact hdisj i j (m % len j) hk_lt hrem
    · intro q
      refine Quotient.inductionOn q fun x => ?_
      rcases hcover x with ⟨i, k, _, hk⟩
      refine ⟨i, Quotient.sound ?_⟩
      exact ⟨(k : ℤ), by simpa [zpow_natCast, Equiv.Perm.coe_pow, hfun] using hk⟩
  have heq : Nat.card Q = Nat.card (Fin (n + 1)) := Nat.card_congr (Equiv.ofBijective toQ hbij).symm
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_fin]

end Planarity

section ReidemeisterMoves

/-- Crossing-index relabeling step (`D' = D.relabel e`). -/
@[expose] def RelabelStep {n : ℕ} (D D' : BasedOrientedGaussCode n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), D' = D.relabel e

/-- Positive oriented Reidemeister I move (`Ω₁a`): inserting a positive isolated kink. -/
@[expose] def Omega1aStep {n : ℕ} (D : BasedOrientedGaussCode n)
    (D' : BasedOrientedGaussCode (n + 1)) : Prop :=
  ∃ (k : Fin (2 * n + 1)) (o : Bool), D' = D.insertKink k o 1

/-- Negative oriented Reidemeister I move (`Ω₁b`): inserting a negative isolated kink. -/
@[expose] def Omega1bStep {n : ℕ} (D : BasedOrientedGaussCode n)
    (D' : BasedOrientedGaussCode (n + 1)) : Prop :=
  ∃ (k : Fin (2 * n + 1)) (o : Bool), D' = D.insertKink k o (-1)

/-- Oriented Reidemeister II move (`Ω₂a`, parallel strands, Figure 8 & Figure 15):
`D'` is obtained from `D` by inserting two opposite-sign crossings `c₁, c₂` whose over-visits
occupy an adjacent pair `(p, p + 1)` and whose under-visits occupy a disjoint adjacent pair
`(q, q + 1)` in the same order `(c₁, c₂)`. -/
structure Omega2aWitness {n : ℕ} (D : BasedOrientedGaussCode n)
    (D' : BasedOrientedGaussCode (n + 2)) where
  /-- Embedding of existing crossings of `D` into `D'`. -/
  crossEmb : Fin n ↪ Fin (n + 2)
  /-- Order-preserving embedding of existing visits of `D` into `D'`. -/
  visitEmb : Fin (2 * n) ↪o Fin (2 * (n + 2))
  /-- First new crossing (visited first on both over and under strands). -/
  c₁ : Fin (n + 2)
  /-- Second new crossing (visited second on both over and under strands). -/
  c₂ : Fin (n + 2)
  /-- The two new crossings are distinct. -/
  c₁_ne_c₂ : c₁ ≠ c₂
  /-- `c₁` is not in the image of `crossEmb`. -/
  c₁_notMem : c₁ ∉ Set.range crossEmb
  /-- `c₂` is not in the image of `crossEmb`. -/
  c₂_notMem : c₂ ∉ Set.range crossEmb
  /-- `c₁` and `c₂` have opposite signs (`sgn(c₁) = -sgn(c₂)`). -/
  sign_c₂ : D'.sign c₂ = -D'.sign c₁
  /-- Start index `p` of the adjacent over-visit pair `(p, p + 1)`. -/
  p : ℕ
  /-- Start index `q` of the adjacent under-visit pair `(q, q + 1)`. -/
  q : ℕ
  /-- Bound for `p + 1`. -/
  hp : p + 1 < 2 * (n + 2)
  /-- Bound for `q + 1`. -/
  hq : q + 1 < 2 * (n + 2)
  /-- The two adjacent pairs `(p, p + 1)` and `(q, q + 1)` are disjoint. -/
  disjoint_pq : p + 1 < q ∨ q + 1 < p
  /-- Over-visits of `c₁` and `c₂` sit at `p` and `p + 1`. -/
  visit_p : D'.visit ⟨p, by omega⟩ = c₁
  visit_p1 : D'.visit ⟨p + 1, hp⟩ = c₂
  over_p : D'.over ⟨p, by omega⟩ = true
  over_p1 : D'.over ⟨p + 1, hp⟩ = true
  /-- Under-visits of `c₁` and `c₂` sit at `q` and `q + 1`. -/
  visit_q : D'.visit ⟨q, by omega⟩ = c₁
  visit_q1 : D'.visit ⟨q + 1, hq⟩ = c₂
  over_q : D'.over ⟨q, by omega⟩ = false
  over_q1 : D'.over ⟨q + 1, hq⟩ = false
  /-- Preserved visits map via `crossEmb` with identical over/under flags and signs. -/
  visit_emb : ∀ i : Fin (2 * n), D'.visit (visitEmb i) = crossEmb (D.visit i)
  over_emb : ∀ i : Fin (2 * n), D'.over (visitEmb i) = D.over i
  sign_emb : ∀ c : Fin n, D'.sign (crossEmb c) = D.sign c

/-- Proposition-level `Ω₂a` move between `D` and `D'`. -/
@[expose] def Omega2aStep {n : ℕ} (D : BasedOrientedGaussCode n)
    (D' : BasedOrientedGaussCode (n + 2)) : Prop :=
  Nonempty (Omega2aWitness D D')

/-- Oriented Reidemeister III move (`Ω₃a`, Figure 8 & Figure 16):
three distinct crossings `c₁, c₂, c₃` with signs `(+1, -1, +1)` occupy three disjoint adjacent
visit pairs `(p, p + 1)` (top/over-over strand), `(q, q + 1)` (middle/over-under strand), and
`(r, r + 1)` (bottom/under-under strand), swapping each adjacent pair between `D` and `D'`. -/
structure Omega3aWitness {n : ℕ} (D D' : BasedOrientedGaussCode n) where
  /-- First local crossing (sign `+1`). -/
  c₁ : Fin n
  /-- Second local crossing (sign `-1`). -/
  c₂ : Fin n
  /-- Third local crossing (sign `+1`). -/
  c₃ : Fin n
  c₁_ne_c₂ : c₁ ≠ c₂
  c₁_ne_c₃ : c₁ ≠ c₃
  c₂_ne_c₃ : c₂ ≠ c₃
  sign_eq : D'.sign = D.sign
  sign_c₁ : D.sign c₁ = 1
  sign_c₂ : D.sign c₂ = -1
  sign_c₃ : D.sign c₃ = 1
  /-- Start index `p` of the top/over-over strand pair `(p, p + 1)`. -/
  p : ℕ
  /-- Start index `q` of the middle/over-under strand pair `(q, q + 1)`. -/
  q : ℕ
  /-- Start index `r` of the bottom/under-under strand pair `(r, r + 1)`. -/
  r : ℕ
  hp : p + 1 < 2 * n
  hq : q + 1 < 2 * n
  hr : r + 1 < 2 * n
  disjoint_pq : p + 1 < q ∨ q + 1 < p
  disjoint_pr : p + 1 < r ∨ r + 1 < p
  disjoint_qr : q + 1 < r ∨ r + 1 < q
  /-- Strand A `(p, p + 1)` in `D`: `(O c₃, O c₂)`; in `D'`: `(O c₂, O c₃)`. -/
  visit_D_p : D.visit ⟨p, by omega⟩ = c₃
  visit_D_p1 : D.visit ⟨p + 1, hp⟩ = c₂
  over_D_p : D.over ⟨p, by omega⟩ = true
  over_D_p1 : D.over ⟨p + 1, hp⟩ = true
  visit_D'_p : D'.visit ⟨p, by omega⟩ = c₂
  visit_D'_p1 : D'.visit ⟨p + 1, hp⟩ = c₃
  over_D'_p : D'.over ⟨p, by omega⟩ = true
  over_D'_p1 : D'.over ⟨p + 1, hp⟩ = true
  /-- Strand B `(q, q + 1)` in `D`: `(O c₁, U c₃)`; in `D'`: `(U c₃, O c₁)`. -/
  visit_D_q : D.visit ⟨q, by omega⟩ = c₁
  visit_D_q1 : D.visit ⟨q + 1, hq⟩ = c₃
  over_D_q : D.over ⟨q, by omega⟩ = true
  over_D_q1 : D.over ⟨q + 1, hq⟩ = false
  visit_D'_q : D'.visit ⟨q, by omega⟩ = c₃
  visit_D'_q1 : D'.visit ⟨q + 1, hq⟩ = c₁
  over_D'_q : D'.over ⟨q, by omega⟩ = false
  over_D'_q1 : D'.over ⟨q + 1, hq⟩ = true
  /-- Strand C `(r, r + 1)` in `D`: `(U c₂, U c₁)`; in `D'`: `(U c₁, U c₂)`. -/
  visit_D_r : D.visit ⟨r, by omega⟩ = c₂
  visit_D_r1 : D.visit ⟨r + 1, hr⟩ = c₁
  over_D_r : D.over ⟨r, by omega⟩ = false
  over_D_r1 : D.over ⟨r + 1, hr⟩ = false
  visit_D'_r : D'.visit ⟨r, by omega⟩ = c₁
  visit_D'_r1 : D'.visit ⟨r + 1, hr⟩ = c₂
  over_D'_r : D'.over ⟨r, by omega⟩ = false
  over_D'_r1 : D'.over ⟨r + 1, hr⟩ = false
  /-- All visits outside the three local strand pairs are untouched. -/
  visit_other : ∀ i : Fin (2 * n),
    i.val ≠ p → i.val ≠ p + 1 → i.val ≠ q → i.val ≠ q + 1 → i.val ≠ r → i.val ≠ r + 1 →
      D'.visit i = D.visit i
  over_other : ∀ i : Fin (2 * n),
    i.val ≠ p → i.val ≠ p + 1 → i.val ≠ q → i.val ≠ q + 1 → i.val ≠ r → i.val ≠ r + 1 →
      D'.over i = D.over i

/-- Proposition-level `Ω₃a` move between `D` and `D'`. -/
@[expose] def Omega3aStep {n : ℕ} (D D' : BasedOrientedGaussCode n) : Prop :=
  Nonempty (Omega3aWitness D D')

/-- Elementary oriented planar Reidemeister step on planar knotoid diagrams (generated by
crossing relabeling and Polyak's generating set `Ω₁a`, `Ω₁b`, `Ω₂a`, `Ω₃a`). -/
inductive PlanarReidemeisterStep :
    (Σ n : ℕ, BasedOrientedGaussCode n) → (Σ n : ℕ, BasedOrientedGaussCode n) → Prop
  | relabel {n : ℕ} {D D' : BasedOrientedGaussCode n}
      (hP : IsPlanarKnotoid D) (hP' : IsPlanarKnotoid D') (h : RelabelStep D D') :
      PlanarReidemeisterStep ⟨n, D⟩ ⟨n, D'⟩
  | omega1a {n : ℕ} {D : BasedOrientedGaussCode n} {D' : BasedOrientedGaussCode (n + 1)}
      (hP : IsPlanarKnotoid D) (hP' : IsPlanarKnotoid D') (h : Omega1aStep D D') :
      PlanarReidemeisterStep ⟨n, D⟩ ⟨n + 1, D'⟩
  | omega1b {n : ℕ} {D : BasedOrientedGaussCode n} {D' : BasedOrientedGaussCode (n + 1)}
      (hP : IsPlanarKnotoid D) (hP' : IsPlanarKnotoid D') (h : Omega1bStep D D') :
      PlanarReidemeisterStep ⟨n, D⟩ ⟨n + 1, D'⟩
  | omega2a {n : ℕ} {D : BasedOrientedGaussCode n} {D' : BasedOrientedGaussCode (n + 2)}
      (hP : IsPlanarKnotoid D) (hP' : IsPlanarKnotoid D') (h : Omega2aStep D D') :
      PlanarReidemeisterStep ⟨n, D⟩ ⟨n + 2, D'⟩
  | omega3a {n : ℕ} {D D' : BasedOrientedGaussCode n}
      (hP : IsPlanarKnotoid D) (hP' : IsPlanarKnotoid D') (h : Omega3aStep D D') :
      PlanarReidemeisterStep ⟨n, D⟩ ⟨n, D'⟩

/-- Oriented planar knotoid equivalence (Section 2, Polyak's generating set). -/
@[expose] def ReidemeisterEquiv {n m : ℕ} (D : BasedOrientedGaussCode n)
    (D' : BasedOrientedGaussCode m) : Prop :=
  Relation.EqvGen PlanarReidemeisterStep ⟨n, D⟩ ⟨m, D'⟩

theorem reidemeisterEquiv_refl {n : ℕ} (D : BasedOrientedGaussCode n) :
    ReidemeisterEquiv D D :=
  Relation.EqvGen.refl _

theorem reidemeisterEquiv_symm {n m : ℕ} {D : BasedOrientedGaussCode n}
    {D' : BasedOrientedGaussCode m} (h : ReidemeisterEquiv D D') :
    ReidemeisterEquiv D' D :=
  Relation.EqvGen.symm _ _ h

theorem reidemeisterEquiv_trans {n m k : ℕ} {D : BasedOrientedGaussCode n}
    {D' : BasedOrientedGaussCode m} {D'' : BasedOrientedGaussCode k}
    (h1 : ReidemeisterEquiv D D') (h2 : ReidemeisterEquiv D' D'') :
    ReidemeisterEquiv D D'' :=
  Relation.EqvGen.trans _ _ _ h1 h2

/-- A planar knotoid diagram `D` is invertible when `D` is equivalent to its inverse `-D`
(`D.reverse`). -/
@[expose] def IsInvertible {n : ℕ} (D : BasedOrientedGaussCode n) : Prop :=
  ReidemeisterEquiv D D.reverse

theorem IsInvertible_def {n : ℕ} (D : BasedOrientedGaussCode n) :
    IsInvertible D ↔ ReidemeisterEquiv D D.reverse :=
  Iff.rfl

/-- A planar knotoid diagram `D` is amphicheiral when `D` is equivalent to its mirror image `D*`
(`D.verticalMirror`). -/
@[expose] def IsAmphicheiral {n : ℕ} (D : BasedOrientedGaussCode n) : Prop :=
  ReidemeisterEquiv D D.verticalMirror

theorem IsAmphicheiral_def {n : ℕ} (D : BasedOrientedGaussCode n) :
    IsAmphicheiral D ↔ ReidemeisterEquiv D D.verticalMirror :=
  Iff.rfl

/-- Elementary homotopy step on planar knotoid diagrams: either an oriented planar Reidemeister
step or a single crossing change `D.flipCrossing c₀`. -/
inductive HomotopyStep :
    (Σ n : ℕ, BasedOrientedGaussCode n) → (Σ n : ℕ, BasedOrientedGaussCode n) → Prop
  | reidemeister {a b : Σ n : ℕ, BasedOrientedGaussCode n} (h : PlanarReidemeisterStep a b) :
      HomotopyStep a b
  | crossingChange {n : ℕ} (D : BasedOrientedGaussCode n) (c₀ : Fin n)
      (hP : IsPlanarKnotoid D) (hP' : IsPlanarKnotoid (D.flipCrossing c₀)) :
      HomotopyStep ⟨n, D⟩ ⟨n, D.flipCrossing c₀⟩

/-- Homotopy equivalence of planar knotoid diagrams (Section 4, before Proposition 4.2). -/
@[expose] def KnotoidHomotopy {n m : ℕ} (D : BasedOrientedGaussCode n)
    (D' : BasedOrientedGaussCode m) : Prop :=
  Relation.EqvGen HomotopyStep ⟨n, D⟩ ⟨m, D'⟩

end ReidemeisterMoves

end Papers.arxiv_2606_10362
