module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin T. Luu, "Weyl orbit particles",
   arXiv:2606.23887, https://arxiv.org/abs/2606.23887, DOI:
   https://doi.org/10.1088/1751-8121/ae02cd. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23887.CarterWeyl
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.BaseChange

import Mathlib.GroupTheory.OrderOfElement
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The $E_6(a_1)$ Carter-Diagram Representatives and Cyclic Orbit Decomposition

This module formalizes the $E_6(a_1)$ Carter-diagram examples and root-orbit calculations from
Section 2 (`JPA-Toda-mathematics-revised.tex:151-174,300-349`) of Martin T. Luu,
*Weyl orbit particles* (`arXiv:2606.23887`), on the canonical complex type-$E_6$ root system
`TauCeti.DynkinType.E6.rootSystemBaseChange (by decide) ℂ`.

## Main declarations

* `Papers.arxiv_2606_23887.e6RootSystem`: the canonical complex type-$E_6$ root system.
* `Papers.arxiv_2606_23887.e6Alpha34`, `Papers.arxiv_2606_23887.e6Alpha24`,
  `Papers.arxiv_2606_23887.e6Alpha234`, `Papers.arxiv_2606_23887.e6NegRootIdx`: explicit
  indices for $\alpha_3+\alpha_4$, $\alpha_2+\alpha_4$, $\alpha_2+\alpha_3+\alpha_4$, and
  root negation.
* `Papers.arxiv_2606_23887.e6Sigma1`, `Papers.arxiv_2606_23887.e6CarterRoots1`: first
  $E_6(a_1)$ representative (`JPA-Toda-mathematics-revised.tex:302-308`), its Carter diagram with
  dotted edge $(\alpha_2, \alpha_2+\alpha_3+\alpha_4)$, and the 9-element orbit of $\alpha_2$
  containing $-\alpha_4$ (`JPA-Toda-mathematics-revised.tex:309-315`).
* `Papers.arxiv_2606_23887.e6Sigma2`, `Papers.arxiv_2606_23887.e6Sigma2_eq_conj_e6Sigma1`:
  second $E_6(a_1)$ representative conjugate to `e6Sigma1` by $r_{\alpha_2}$.
* `Papers.arxiv_2606_23887.e6CarterRoots2Unsigned`,
  `Papers.arxiv_2606_23887.e6CarterRoots2`: unsigned Carter diagram
  (`JPA-Toda-mathematics-revised.tex:157-173,317-325`) and signed Carter roots
  (`JPA-Toda-mathematics-revised.tex:346-348`).
* `Papers.arxiv_2606_23887.e6Sigma2_orderOf`, `Papers.arxiv_2606_23887.e6OrbitList`,
  `Papers.arxiv_2606_23887.e6OrbitRep_natCard_quotient`,
  `Papers.arxiv_2606_23887.e6CarterRoots2_distinct_orbits`: full 8-orbit decomposition of
  the 72 roots into 9-element $\langle \sigma_2 \rangle$-orbits $\mathcal{O}_1, \dots,
  \mathcal{O}_8$ (`JPA-Toda-mathematics-revised.tex:327-345`), showing the 6 signed Carter roots
  lie in distinct orbits (`\mathcal{O}_1, \mathcal{O}_2, \mathcal{O}_4, \mathcal{O}_5,
  \mathcal{O}_6, \mathcal{O}_8`).
* `Papers.arxiv_2606_23887.e6Sigma2_weylReflectionLength`,
  `Papers.arxiv_2606_23887.e6Sigma1_weylReflectionLength`: proof that $l(\sigma_1) = l(\sigma_2)
  = 6$ and linear independence of the Carter roots, all under standard Lean axioms.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_23887

open Matrix RootPairing TauCeti TauCeti.DynkinType
open scoped Matrix

/-! ### 1. Pinned $E_6$ Root System and Explicit Root Coordinate Bridge -/

section E6CoordinateBridge

/-- The canonical complex root system of type `E₆` obtained by base change of the pinned simply
connected integral root datum. -/
noncomputable abbrev e6RootSystem :
    RootPairing (Fin 72) ℂ (Fin 6 → ℂ) (Fin 6 → ℂ) :=
  TauCeti.DynkinType.E6.rootSystemBaseChange (by decide) ℂ

scoped instance instIsCrystallographicE6RootSystem : e6RootSystem.IsCrystallographic := by
  change (TauCeti.DynkinType.E6.rootSystemBaseChange (by decide) ℂ).IsCrystallographic
  exact TauCeti.DynkinType.instIsCrystallographicRootSystemBaseChange E6 (by decide) ℂ

scoped instance instIsRootSystemE6RootSystem : e6RootSystem.IsRootSystem := by
  change (TauCeti.DynkinType.E6.rootSystemBaseChange (by decide) ℂ).IsRootSystem
  exact TauCeti.DynkinType.instIsRootSystemRootSystemBaseChange E6 (by decide) ℂ

scoped instance instIsReducedE6RootSystem : e6RootSystem.IsReduced := by
  change (TauCeti.DynkinType.E6.rootSystemBaseChange (by decide) ℂ).IsReduced
  exact TauCeti.DynkinType.instIsReducedRootSystemBaseChange E6 (by decide) ℂ

private lemma e6Rank_eq : Module.finrank ℂ (Fin 6 → ℂ) = 6 := Module.finrank_fin_fun ℂ

private def e6CartanMat : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![2, 0, -1, 0, 0, 0], ![0, 2, 0, -1, 0, 0], ![-1, 0, 2, -1, 0, 0],
    ![0, -1, -1, 2, -1, 0], ![0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, -1, 2]]

private lemma e6CartanMat_eq : CartanMatrix.E 6 = e6CartanMat := by
  rw [CartanMatrix.E_six_eq]; decide

private def e6PosVec : Fin 36 → (Fin 6 → ℤ) := ![
  ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 1, 1, 0],
  ![0, 0, 1, 1, 0, 0], ![0, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 1],
  ![0, 0, 1, 1, 1, 0], ![0, 1, 0, 1, 1, 0], ![0, 1, 1, 1, 0, 0], ![1, 0, 1, 1, 0, 0],
  ![0, 0, 1, 1, 1, 1], ![0, 1, 0, 1, 1, 1], ![0, 1, 1, 1, 1, 0], ![1, 0, 1, 1, 1, 0],
  ![1, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 1], ![0, 1, 1, 2, 1, 0], ![1, 0, 1, 1, 1, 1],
  ![1, 1, 1, 1, 1, 0], ![0, 1, 1, 2, 1, 1], ![1, 1, 1, 1, 1, 1], ![1, 1, 1, 2, 1, 0],
  ![0, 1, 1, 2, 2, 1], ![1, 1, 1, 2, 1, 1], ![1, 1, 2, 2, 1, 0], ![1, 1, 1, 2, 2, 1],
  ![1, 1, 2, 2, 1, 1], ![1, 1, 2, 2, 2, 1], ![1, 1, 2, 3, 2, 1], ![1, 2, 2, 3, 2, 1]]

private def e6Vec (k : Fin 72) : Fin 6 → ℤ :=
  if h : (k : ℕ) < 36 then e6PosVec ⟨k, h⟩ else -e6PosVec ⟨(k : ℕ) - 36, by omega⟩

private lemma e6Vec_injective : Function.Injective e6Vec := by decide +kernel

private def e6PosParent : Fin 30 → Fin 6 × Fin 36 := ![
  (4, 5), (3, 4), (2, 3), (1, 3), (0, 2), (3, 6), (2, 7), (1, 7), (1, 8), (0, 8),
  (2, 11), (1, 11), (1, 12), (0, 12), (0, 14), (1, 16), (3, 18), (0, 16), (0, 18), (3, 21),
  (0, 21), (0, 22), (4, 25), (0, 25), (2, 27), (0, 28), (2, 29), (2, 31), (3, 33), (1, 34)]

private lemma e6PosParent_lt : ∀ m : Fin 30, ((e6PosParent m).2 : ℕ) < (m : ℕ) + 6 := by
  decide +kernel

private lemma e6PosParent_step :
    ∀ m : Fin 30,
      e6PosVec ⟨(m : ℕ) + 6, by omega⟩ =
        e6PosVec (e6PosParent m).2 -
          (e6CartanMat (e6PosParent m).1 ⬝ᵥ e6PosVec (e6PosParent m).2) •
            Pi.single (e6PosParent m).1 1 := by
  decide +kernel

private def e6TreeNat : ℕ → Fin 72
  | k =>
    if h6 : k < 6 then e6SimpleIndex ⟨k, h6⟩
    else if _h36 : k < 36 then
      let p := e6PosParent ⟨k - 6, by omega⟩
      if _hlt : (p.2 : ℕ) < k then
        e6SimplyConnectedRootDatum.reflectionPerm (e6SimpleIndex p.1) (e6TreeNat p.2)
      else 0
    else if _h72 : k < 72 then
      let q := e6TreeNat (k - 36)
      e6SimplyConnectedRootDatum.reflectionPerm q q
    else 0
termination_by k => k

private def e6TreeIdx (k : Fin 72) : Fin 72 := e6TreeNat k

private lemma e6PosVec_single (i : Fin 6) :
    Pi.single i 1 = e6Vec ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩ := by
  revert i; decide +kernel

private lemma e6NegVec_single (i : Fin 6) :
    e6Vec ⟨i.1 + 36, Nat.add_lt_of_lt_sub (Nat.lt_of_lt_of_le i.isLt (by decide))⟩ =
      -Pi.single i 1 := by
  revert i; decide +kernel

private lemma e6Coroot_e6TreeNat (k : ℕ) (hk : k < 72) :
    e6Coroot (e6TreeNat k) = e6Vec ⟨k, hk⟩ := by
  rw [e6TreeNat]
  by_cases h6 : k < 6
  · simp only [h6, ↓reduceDIte, coroot_e6SimpleIndex]
    simpa using e6PosVec_single ⟨k, h6⟩
  · simp only [h6, ↓reduceDIte]
    by_cases h36 : k < 36
    · let m : Fin 30 := ⟨k - 6, by omega⟩
      have hlt : ((e6PosParent m).2 : ℕ) < k := by
        have hm := e6PosParent_lt m; dsimp only [m] at hm ⊢; omega
      simp only [h36, ↓reduceDIte]
      simp only [show ((e6PosParent ⟨k - 6, by omega⟩).2 : ℕ) < k from hlt, ↓reduceDIte]
      have hp36 : ((e6PosParent m).2 : ℕ) < 36 := (e6PosParent m).2.isLt
      have ih := e6Coroot_e6TreeNat (e6PosParent m).2 (by omega)
      have hrefl := e6SimplyConnectedRootDatum.reflectionPerm_coroot
        (e6SimpleIndex (e6PosParent m).1) (e6TreeNat (e6PosParent m).2)
      simp only [e6SimplyConnectedRootDatum_coroot, e6SimplyConnectedRootDatum_root,
        e6SimplyConnectedRootDatum_toLinearMap] at hrefl
      rw [← hrefl, ih, root_e6SimpleIndex, coroot_e6SimpleIndex, e6CartanMat_eq]
      have hvecp : e6Vec ⟨(e6PosParent m).2, by omega⟩ = e6PosVec (e6PosParent m).2 := by
        simp [e6Vec, hp36]
      have hveck : e6Vec ⟨k, hk⟩ = e6PosVec ⟨k, h36⟩ := by simp [e6Vec, h36]
      rw [hvecp, hveck]
      have hstep := e6PosParent_step m
      have hk_eq : (⟨(m : ℕ) + 6, by omega⟩ : Fin 36) = ⟨k, h36⟩ := Fin.ext (by simp [m]; omega)
      rw [hk_eq] at hstep
      exact hstep.symm
    · simp only [h36, hk, ↓reduceDIte]
      have ih := e6Coroot_e6TreeNat (k - 36) (by omega)
      have hrefl := e6SimplyConnectedRootDatum.reflectionPerm_coroot
        (e6TreeNat (k - 36)) (e6TreeNat (k - 36))
      simp only [e6SimplyConnectedRootDatum_coroot, e6SimplyConnectedRootDatum_root,
        e6SimplyConnectedRootDatum_toLinearMap, e6Root_dotProduct_e6Coroot_self] at hrefl
      rw [← hrefl, ih, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
      have hk36 : k - 36 < 36 := by omega
      have hnot36 : ¬ k < 36 := h36
      dsimp only [e6Vec]
      simp only [hk36, hnot36, ↓reduceDIte]
termination_by k

private lemma e6Coroot_e6TreeIdx (k : Fin 72) : e6Coroot (e6TreeIdx k) = e6Vec k :=
  e6Coroot_e6TreeNat k k.isLt

private lemma e6TreeIdx_injective : Function.Injective e6TreeIdx := fun a b h ↦
  e6Vec_injective (by rw [← e6Coroot_e6TreeIdx a, ← e6Coroot_e6TreeIdx b, h])

/-- Canonical identification of the concrete Bourbaki root ordering `e6Vec` with the `Fin 72`
root indices of `e6RootSystem`. -/
noncomputable def e6IndexEquiv : Fin 72 ≃ Fin 72 :=
  Equiv.ofBijective e6TreeIdx
    ((Fintype.bijective_iff_injective_and_card e6TreeIdx).mpr ⟨e6TreeIdx_injective, rfl⟩)

@[simp] private lemma e6Coroot_e6IndexEquiv (k : Fin 72) :
    e6Coroot (e6IndexEquiv k) = e6Vec k :=
  e6Coroot_e6TreeIdx k

private lemma e6Root_e6IndexEquiv (k : Fin 72) :
    e6Root (e6IndexEquiv k) = e6CartanMat *ᵥ e6Vec k := by
  rw [e6Root_eq_mulVec, e6Coroot_e6IndexEquiv, e6CartanMat_eq]

private lemma e6RootSystem_reflectionPerm_eq :
    e6RootSystem.reflectionPerm = e6SimplyConnectedRootDatum.reflectionPerm := by
  have h1 : (E6.rootSystemBaseChange (by decide) ℂ).reflectionPerm =
      (E6.rationalRootSystem (by decide)).reflectionPerm :=
    TauCeti.reflectionPerm_rootPairingBaseChange ℂ
      (E6.rationalRootSystem (by decide)) (E6.toLinearMap_rationalRootSystem (by decide))
  have h2 : (E6.rationalRootSystem (by decide)).reflectionPerm =
      e6SimplyConnectedRootDatum.reflectionPerm := by
    rw [reflectionPerm_rationalRootSystem, simplyConnectedRootDatum_E6]
  exact h1.trans h2

private lemma e6RootSystem_root_e6IndexEquiv (k : Fin 72) :
    e6RootSystem.root (e6IndexEquiv k) = fun j ↦ (((e6CartanMat *ᵥ e6Vec k) j : ℤ) : ℂ) := by
  have h1 : (E6.rootSystemBaseChange (by decide) ℂ).root (e6IndexEquiv k) =
      Pi.algebraMap (Fin E6.rank) ℚ ℂ
        ((E6.rationalRootSystem (by decide)).root (e6IndexEquiv k)) :=
    TauCeti.root_rootPairingBaseChange ℂ
      (E6.rationalRootSystem (by decide)) (E6.toLinearMap_rationalRootSystem (by decide))
      (e6IndexEquiv k)
  ext j
  have h1j := congrFun h1 j
  erw [piAlgebraMap_apply, root_rationalRootSystem] at h1j
  have hsc : ((E6.simplyConnectedRootDatum (by decide)).root (e6IndexEquiv k) j : ℚ) =
      ((e6SimplyConnectedRootDatum.root (e6IndexEquiv k) j : ℤ) : ℚ) := by
    simp only [simplyConnectedRootDatum_E6]; rfl
  rw [hsc] at h1j
  simp only [map_intCast] at h1j
  change (E6.rootSystemBaseChange (by decide) ℂ).root (e6IndexEquiv k) j = _
  rw [h1j, e6SimplyConnectedRootDatum_root, e6Root_e6IndexEquiv]

private lemma e6RootSystem_pairing_e6IndexEquiv (a b : Fin 72) :
    e6RootSystem.pairing (e6IndexEquiv a) (e6IndexEquiv b) =
      (((e6CartanMat *ᵥ e6Vec a) ⬝ᵥ e6Vec b : ℤ) : ℂ) := by
  let a' : Fin E6.numRoots := e6IndexEquiv a
  let b' : Fin E6.numRoots := e6IndexEquiv b
  have h1 : (E6.rootSystemBaseChange (by decide) ℂ).pairing a' b' =
      algebraMap ℚ ℂ ((E6.rationalRootSystem (by decide)).pairing a' b') :=
    TauCeti.pairing_rootPairingBaseChange ℂ
      (E6.rationalRootSystem (by decide)) (E6.toLinearMap_rationalRootSystem (by decide)) a' b'
  have h2 : (E6.rationalRootSystem (by decide)).pairing a' b' =
      ((e6SimplyConnectedRootDatum.pairing (e6IndexEquiv a) (e6IndexEquiv b) : ℤ) : ℚ) := by
    rw [pairing_rationalRootSystem, simplyConnectedRootDatum_E6]
    rfl
  have h3 : e6RootSystem.pairing (e6IndexEquiv a) (e6IndexEquiv b) =
      (E6.rootSystemBaseChange (by decide) ℂ).pairing a' b' := rfl
  rw [h3, h1, h2, map_intCast, e6SimplyConnectedRootDatum_pairing, e6Root_e6IndexEquiv,
    e6Coroot_e6IndexEquiv]

private lemma e6RootSystem_pairingIn_e6IndexEquiv (a b : Fin 72) :
    e6RootSystem.pairingIn ℤ (e6IndexEquiv a) (e6IndexEquiv b) =
      (e6CartanMat *ᵥ e6Vec a) ⬝ᵥ e6Vec b := by
  let a' : Fin E6.numRoots := e6IndexEquiv a
  let b' : Fin E6.numRoots := e6IndexEquiv b
  have h1 : (E6.rootSystemBaseChange (by decide) ℂ).pairingIn ℤ a' b' =
      (E6.rationalRootSystem (by decide)).pairingIn ℤ a' b' :=
    TauCeti.pairingIn_rootPairingBaseChange ℂ
      (E6.rationalRootSystem (by decide)) (E6.toLinearMap_rationalRootSystem (by decide)) a' b'
  have h2 : (E6.rationalRootSystem (by decide)).pairingIn ℤ a' b' =
      e6SimplyConnectedRootDatum.pairing (e6IndexEquiv a) (e6IndexEquiv b) := by
    have h4 : (E6.rationalRootSystem (by decide)).pairingIn ℤ a' b' =
        e6SimplyConnectedRootDatum.pairingIn ℤ (e6IndexEquiv a) (e6IndexEquiv b) := by
      rw [pairingIn_rationalRootSystem, simplyConnectedRootDatum_E6]
      rfl
    rw [h4]
    simpa using e6SimplyConnectedRootDatum.algebraMap_pairingIn ℤ
      (e6IndexEquiv a) (e6IndexEquiv b)
  have h3 : e6RootSystem.pairingIn ℤ (e6IndexEquiv a) (e6IndexEquiv b) =
      (E6.rootSystemBaseChange (by decide) ℂ).pairingIn ℤ a' b' := rfl
  rw [h3, h1, h2, e6SimplyConnectedRootDatum_pairing, e6Root_e6IndexEquiv,
    e6Coroot_e6IndexEquiv]

/-- Negation of a root index in `e6RootSystem` via self-reflection. -/
noncomputable def e6NegRootIdx (idx : Fin 72) : Fin 72 :=
  e6RootSystem.reflectionPerm idx idx

theorem e6NegRootIdx_def (idx : Fin 72) :
    e6NegRootIdx idx = e6RootSystem.reflectionPerm idx idx := by rfl

@[simp] theorem e6RootSystem_root_negRootIdx (idx : Fin 72) :
    e6RootSystem.root (e6NegRootIdx idx) = -e6RootSystem.root idx := by
  rw [e6NegRootIdx_def, e6RootSystem.root_reflectionPerm, e6RootSystem.reflection_apply_self]

theorem e6RootSystem_ofIdx_negRootIdx (idx : Fin 72) :
    RootPairing.weylGroup.ofIdx e6RootSystem (e6NegRootIdx idx) =
      RootPairing.weylGroup.ofIdx e6RootSystem idx := by
  apply RootPairing.weylGroup.ext
  intro x
  rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, RootPairing.Equiv.reflection_smul]
  exact congrArg (fun f ↦ f x) (RootPairing.reflection_indexNeg_neg (P := e6RootSystem) idx)

@[simp] theorem e6NegRootIdx_e6PositiveIndex (i : Fin 36) :
    e6NegRootIdx (e6PositiveIndex i) = e6NegativeIndex i := by
  apply e6Coroot.injective
  have hr := e6SimplyConnectedRootDatum.reflectionPerm_coroot
    (e6PositiveIndex i) (e6PositiveIndex i)
  simp only [e6SimplyConnectedRootDatum_coroot, e6SimplyConnectedRootDatum_root,
    e6SimplyConnectedRootDatum_toLinearMap, e6Root_dotProduct_e6Coroot_self] at hr
  rw [e6NegRootIdx_def, e6RootSystem_reflectionPerm_eq, ← hr, e6Coroot_e6NegativeIndex, two_smul]
  abel

@[simp] theorem e6IndexEquiv_simple (i : Fin 6) :
    e6IndexEquiv ⟨i, by omega⟩ = e6SimpleIndex i := by
  change e6TreeNat i = e6SimpleIndex i
  rw [e6TreeNat]
  simp only [i.isLt, ↓reduceDIte]

@[simp] theorem e6IndexEquiv_neg_simple (i : Fin 6) :
    e6IndexEquiv ⟨i + 36, by omega⟩ = e6NegativeIndex ⟨i, by omega⟩ := by
  apply e6Coroot.injective
  rw [e6Coroot_e6IndexEquiv, e6Coroot_e6NegativeIndex]
  have hpos : e6PositiveIndex ⟨i, by omega⟩ = e6SimpleIndex i := Fin.ext (by simp)
  rw [hpos, coroot_e6SimpleIndex]
  exact e6NegVec_single i

private lemma e6IndexEquiv_neg (k : Fin 72) :
    e6IndexEquiv ⟨(k + 36) % 72, Nat.mod_lt _ (by omega)⟩ =
      e6NegRootIdx (e6IndexEquiv k) := by
  apply e6Coroot.injective
  have hr := e6SimplyConnectedRootDatum.reflectionPerm_coroot (e6IndexEquiv k) (e6IndexEquiv k)
  simp only [e6SimplyConnectedRootDatum_coroot, e6SimplyConnectedRootDatum_root,
    e6SimplyConnectedRootDatum_toLinearMap, e6Root_dotProduct_e6Coroot_self] at hr
  rw [e6Coroot_e6IndexEquiv, e6NegRootIdx_def, e6RootSystem_reflectionPerm_eq, ← hr,
    e6Coroot_e6IndexEquiv, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
  exact (by decide +kernel :
    ∀ x : Fin 72, e6Vec ⟨(x + 36) % 72, Nat.mod_lt _ (by omega)⟩ = -e6Vec x) k

/-- Root index for $\alpha_3 + \alpha_4 = r_{\alpha_3}(\alpha_4)$. -/
noncomputable def e6Alpha34 : Fin 72 :=
  e6RootSystem.reflectionPerm (e6SimpleIndex 2) (e6SimpleIndex 3)

/-- Root index for $\alpha_2 + \alpha_4 = r_{\alpha_2}(\alpha_4)$. -/
noncomputable def e6Alpha24 : Fin 72 :=
  e6RootSystem.reflectionPerm (e6SimpleIndex 1) (e6SimpleIndex 3)

/-- Root index for $\alpha_2 + \alpha_3 + \alpha_4 = r_{\alpha_2}(\alpha_3 + \alpha_4)$. -/
noncomputable def e6Alpha234 : Fin 72 :=
  e6RootSystem.reflectionPerm (e6SimpleIndex 1) e6Alpha34

@[simp] private lemma e6IndexEquiv_8 : e6IndexEquiv 8 = e6Alpha34 := by
  apply e6Coroot.injective
  have hr := e6SimplyConnectedRootDatum.reflectionPerm_coroot
    (e6SimpleIndex 2) (e6SimpleIndex 3)
  simp only [e6SimplyConnectedRootDatum_coroot, e6SimplyConnectedRootDatum_root,
    e6SimplyConnectedRootDatum_toLinearMap] at hr
  rw [e6Alpha34, e6RootSystem_reflectionPerm_eq, ← hr, e6Coroot_e6IndexEquiv,
    root_e6SimpleIndex, coroot_e6SimpleIndex, coroot_e6SimpleIndex, e6CartanMat_eq]
  decide

@[simp] private lemma e6IndexEquiv_9 : e6IndexEquiv 9 = e6Alpha24 := by
  apply e6Coroot.injective
  have hr := e6SimplyConnectedRootDatum.reflectionPerm_coroot
    (e6SimpleIndex 1) (e6SimpleIndex 3)
  simp only [e6SimplyConnectedRootDatum_coroot, e6SimplyConnectedRootDatum_root,
    e6SimplyConnectedRootDatum_toLinearMap] at hr
  rw [e6Alpha24, e6RootSystem_reflectionPerm_eq, ← hr, e6Coroot_e6IndexEquiv,
    root_e6SimpleIndex, coroot_e6SimpleIndex, coroot_e6SimpleIndex, e6CartanMat_eq]
  decide

@[simp] private lemma e6IndexEquiv_14 : e6IndexEquiv 14 = e6Alpha234 := by
  apply e6Coroot.injective
  have hr := e6SimplyConnectedRootDatum.reflectionPerm_coroot (e6SimpleIndex 1) e6Alpha34
  simp only [e6SimplyConnectedRootDatum_coroot, e6SimplyConnectedRootDatum_root,
    e6SimplyConnectedRootDatum_toLinearMap] at hr
  rw [e6Alpha234, e6RootSystem_reflectionPerm_eq, ← hr, e6Coroot_e6IndexEquiv, ← e6IndexEquiv_8,
    e6Coroot_e6IndexEquiv, root_e6SimpleIndex, coroot_e6SimpleIndex, e6CartanMat_eq]
  decide

theorem e6RootSystem_root_e6Alpha34 :
    e6RootSystem.root e6Alpha34 =
      e6RootSystem.root (e6SimpleIndex 2) + e6RootSystem.root (e6SimpleIndex 3) := by
  rw [← e6IndexEquiv_8, ← e6IndexEquiv_simple 2, ← e6IndexEquiv_simple 3]
  ext j
  simp only [e6RootSystem_root_e6IndexEquiv, Pi.add_apply]
  rw [← Int.cast_add, Int.cast_inj]
  fin_cases j <;> decide

theorem e6RootSystem_root_e6Alpha24 :
    e6RootSystem.root e6Alpha24 =
      e6RootSystem.root (e6SimpleIndex 1) + e6RootSystem.root (e6SimpleIndex 3) := by
  rw [← e6IndexEquiv_9, ← e6IndexEquiv_simple 1, ← e6IndexEquiv_simple 3]
  ext j
  simp only [e6RootSystem_root_e6IndexEquiv, Pi.add_apply]
  rw [← Int.cast_add, Int.cast_inj]
  fin_cases j <;> decide

theorem e6RootSystem_root_e6Alpha234 :
    e6RootSystem.root e6Alpha234 =
      e6RootSystem.root (e6SimpleIndex 1) + e6RootSystem.root (e6SimpleIndex 2) +
        e6RootSystem.root (e6SimpleIndex 3) := by
  rw [← e6IndexEquiv_14, ← e6IndexEquiv_simple 1, ← e6IndexEquiv_simple 2,
    ← e6IndexEquiv_simple 3]
  ext j
  simp only [e6RootSystem_root_e6IndexEquiv, Pi.add_apply]
  rw [← Int.cast_add, ← Int.cast_add, Int.cast_inj]
  fin_cases j <;> decide

/-! ### 2. Computable Reflection Action on the 8 Generators -/

private def e6GenIdx : Fin 8 → Fin 72 := ![0, 1, 3, 4, 5, 8, 9, 14]

private def e6GenRefl : Fin 8 → Fin 72 → Fin 72 := ![
  ![36, 1, 10, 3, 4, 5, 6, 7, 15, 9, 2, 11, 19, 13, 20, 8, 23, 17, 24, 12, 14, 26, 27, 16,
    18, 29, 21, 22, 31, 25, 30, 28, 32, 33, 34, 35, 0, 37, 46, 39, 40, 41, 42, 43, 51, 45, 38, 47,
    55, 49, 56, 44, 59, 53, 60, 48, 50, 62, 63, 52, 54, 65, 57, 58, 67, 61, 66, 64, 68, 69, 70, 71],
  ![0, 37, 2, 9, 4, 5, 6, 13, 14, 3, 10, 17, 18, 7, 8, 20, 21, 11, 12, 24, 15, 16, 22, 26,
    19, 25, 23, 27, 28, 29, 30, 31, 32, 33, 35, 34, 36, 1, 38, 45, 40, 41, 42, 49, 50, 39, 46, 53,
    54, 43, 44, 56, 57, 47, 48, 60, 51, 52, 58, 62, 55, 61, 59, 63, 64, 65, 66, 67, 68, 69, 71, 70],
  ![0, 9, 8, 39, 7, 5, 11, 4, 2, 1, 15, 6, 12, 13, 14, 10, 16, 17, 22, 19, 20, 25, 18, 23,
    27, 21, 29, 24, 28, 26, 30, 31, 32, 34, 33, 35, 36, 45, 44, 3, 43, 41, 47, 40, 38, 37, 51, 42,
    48, 49, 50, 46, 52, 53, 58, 55, 56, 61, 54, 59, 63, 57, 65, 60, 64, 62, 66, 67, 68, 70, 69, 71],
  ![0, 1, 2, 7, 40, 6, 5, 3, 12, 13, 10, 11, 8, 9, 18, 19, 16, 17, 14, 15, 24, 21, 22, 23,
    20, 28, 26, 27, 25, 31, 30, 29, 33, 32, 34, 35, 36, 37, 38, 43, 4, 42, 41, 39, 48, 49, 46, 47,
    44, 45, 54, 55, 52, 53, 50, 51, 60, 57, 58, 59, 56, 64, 62, 63, 61, 67, 66, 65, 69, 68, 70, 71],
  ![0, 1, 2, 3, 6, 41, 4, 11, 8, 9, 10, 7, 16, 17, 14, 15, 12, 13, 21, 23, 20, 18, 25, 19,
    26, 22, 24, 29, 28, 27, 32, 31, 30, 33, 34, 35, 36, 37, 38, 39, 42, 5, 40, 47, 44, 45, 46, 43,
    52, 53, 50, 51, 48, 49, 57, 59, 56, 54, 61, 55, 62, 58, 60, 65, 64, 63, 68, 67, 66, 69, 70, 71],
  ![15, 14, 39, 38, 12, 5, 16, 7, 44, 9, 10, 11, 4, 22, 1, 0, 6, 25, 18, 19, 20, 21, 13, 23,
    30, 17, 32, 27, 28, 29, 24, 34, 26, 33, 31, 35, 51, 50, 3, 2, 48, 41, 52, 43, 8, 45, 46, 47,
    40, 58, 37, 36, 42, 61, 54, 55, 56, 57, 49, 59, 66, 53, 68, 63, 64, 65, 60, 70, 62, 69, 67, 71],
  ![0, 39, 14, 37, 13, 5, 17, 7, 8, 45, 20, 11, 22, 4, 2, 15, 25, 6, 18, 27, 10, 21, 12, 29,
    24, 16, 26, 19, 28, 23, 30, 31, 32, 35, 34, 33, 36, 3, 50, 1, 49, 41, 53, 43, 44, 9, 56, 47,
    58, 40, 38, 51, 61, 42, 54, 63, 46, 57, 48, 65, 60, 52, 62, 55, 64, 59, 66, 67, 68, 71, 70, 69],
  ![20, 44, 45, 3, 18, 5, 21, 22, 37, 38, 10, 25, 12, 13, 50, 15, 16, 17, 4, 30, 0, 6, 7, 32,
    24, 11, 26, 27, 28, 29, 19, 35, 23, 33, 34, 31, 56, 8, 9, 39, 54, 41, 57, 58, 1, 2, 46, 61,
    48, 49, 14, 51, 52, 53, 40, 66, 36, 42, 43, 68, 60, 47, 62, 63, 64, 65, 55, 71, 59, 69, 70, 67]]

private lemma e6GenRefl_spec :
    ∀ (g : Fin 8) (j : Fin 72),
      e6Vec (e6GenRefl g j) =
        e6Vec j - ((e6CartanMat *ᵥ e6Vec (e6GenIdx g)) ⬝ᵥ e6Vec j) • e6Vec (e6GenIdx g) := by
  decide +kernel

private lemma e6RootSystem_reflectionPerm_gen (g : Fin 8) (j : Fin 72) :
    e6RootSystem.reflectionPerm (e6IndexEquiv (e6GenIdx g)) (e6IndexEquiv j) =
      e6IndexEquiv (e6GenRefl g j) := by
  apply e6Coroot.injective
  have hr := e6SimplyConnectedRootDatum.reflectionPerm_coroot
    (e6IndexEquiv (e6GenIdx g)) (e6IndexEquiv j)
  simp only [e6SimplyConnectedRootDatum_coroot, e6SimplyConnectedRootDatum_root,
    e6SimplyConnectedRootDatum_toLinearMap] at hr
  rw [e6RootSystem_reflectionPerm_eq, ← hr, e6Root_e6IndexEquiv]
  simp_rw [e6Coroot_e6IndexEquiv]
  rw [e6GenRefl_spec]

private lemma weylGroupToPerm_ofIdx_gen (g : Fin 8) (j : Fin 72) :
    e6RootSystem.weylGroupToPerm
        (RootPairing.weylGroup.ofIdx e6RootSystem (e6IndexEquiv (e6GenIdx g)))
        (e6IndexEquiv j) =
      e6IndexEquiv (e6GenRefl g j) := by
  rw [RootPairing.weylGroupToPerm_ofIdx_apply, e6RootSystem_reflectionPerm_gen]

end E6CoordinateBridge

/-! ### 3. First $E_6(a_1)$ Representative, Carter Diagram, and Shared Orbit -/

section RepOne

/-- First $E_6(a_1)$ representative
$\sigma_1 = r_{\alpha_1} r_{\alpha_2} r_{\alpha_5} r_{\alpha_4} r_{\alpha_6}
r_{\alpha_2+\alpha_3+\alpha_4}$. -/
noncomputable def e6Sigma1 : e6RootSystem.weylGroup :=
  RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 0) *
  RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 1) *
  RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 4) *
  RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 3) *
  RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 5) *
  RootPairing.weylGroup.ofIdx e6RootSystem e6Alpha234

theorem e6Sigma1_def :
    e6Sigma1 =
      RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 0) *
      RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 1) *
      RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 4) *
      RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 3) *
      RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 5) *
      RootPairing.weylGroup.ofIdx e6RootSystem e6Alpha234 := by rfl

private lemma list_finRange_filter_map_cast {m n : ℕ} (h : m = n) {α : Type*}
    (p : Fin n → Bool) (f : Fin n → α) :
    ((List.finRange m).filter fun i ↦ p (Fin.cast h i)).map (fun i ↦ f (Fin.cast h i)) =
      ((List.finRange n).filter p).map f := by
  subst h; simp

private noncomputable def mkE6CarterRoots (σ : e6RootSystem.weylGroup)
    (v : Fin 6 → Fin 72) (b : Fin 6 → Bool)
    (hortho : ∀ i j : Fin 6, i ≠ j → b i = b j → e6RootSystem.pairing (v i) (v j) = 0)
    (hprod :
      (((List.finRange 6).filter fun i ↦ b i).map
          fun i ↦ RootPairing.weylGroup.ofIdx e6RootSystem (v i)).prod *
        (((List.finRange 6).filter fun i ↦ !b i).map
          fun i ↦ RootPairing.weylGroup.ofIdx e6RootSystem (v i)).prod = σ) :
    CarterRoots e6RootSystem σ where
  idx i := v (Fin.cast e6Rank_eq i)
  isPlus i := b (Fin.cast e6Rank_eq i)
  ortho_of_eq {i j} hij hs :=
    hortho (Fin.cast e6Rank_eq i) (Fin.cast e6Rank_eq j)
      (fun h ↦ hij (Fin.ext (congrArg (fun x : Fin 6 ↦ (x : ℕ)) h))) hs
  prod_eq := by
    rw [list_finRange_filter_map_cast e6Rank_eq b
        (fun i ↦ RootPairing.weylGroup.ofIdx e6RootSystem (v i)),
      list_finRange_filter_map_cast e6Rank_eq (fun i ↦ !b i)
        (fun i ↦ RootPairing.weylGroup.ofIdx e6RootSystem (v i))]
    exact hprod

private lemma e6AdmissibleWeight_of_idx {σ : e6RootSystem.weylGroup}
    (cr : CarterRoots e6RootSystem σ) (lst : Fin 6 → Fin 72) (edges : Fin 6 → Fin 6 → Bool)
    (hidx : ∀ i : Fin 6, cr.idx (Fin.cast e6Rank_eq.symm i) = e6IndexEquiv (lst i))
    (hcheck : ∀ a b : Fin 6,
      ((e6CartanMat *ᵥ e6Vec (lst a)) ⬝ᵥ e6Vec (lst b)) *
        ((e6CartanMat *ᵥ e6Vec (lst b)) ⬝ᵥ e6Vec (lst a)) =
      if a = b then 4 else if edges a b then 1 else 0) (i j : Fin 6) :
    cr.admissibleWeight (Fin.cast e6Rank_eq.symm i) (Fin.cast e6Rank_eq.symm j) =
      if i = j then 4 else if edges i j then 1 else 0 := by
  rw [CarterRoots.admissibleWeight_def, CarterRoots.carterMatrix_apply,
    CarterRoots.carterMatrix_apply, hidx i, hidx j, e6RootSystem_pairing_e6IndexEquiv,
    e6RootSystem_pairing_e6IndexEquiv]
  have hij := hcheck i j
  rw [← Int.cast_mul (α := ℂ), hij]
  split_ifs <;> simp

/-- Root index list (`Fin 72` coordinates under `e6IndexEquiv`) for `e6CarterRoots1`. -/
def e6Rep1List : Fin 6 → Fin 72 := ![0, 1, 4, 3, 5, 14]

/-- Bipartitioned Carter roots $(\alpha_1, \alpha_2, \alpha_5; \alpha_4, \alpha_6,
\alpha_2+\alpha_3+\alpha_4)$ for the first $E_6(a_1)$ representative `e6Sigma1`. -/
noncomputable def e6CarterRoots1 : CarterRoots e6RootSystem e6Sigma1 :=
  mkE6CarterRoots e6Sigma1 (fun i ↦ e6IndexEquiv (e6Rep1List i)) (fun i ↦ decide (i.1 < 3))
    (fun i j hij hs ↦ by
      rw [e6RootSystem_pairing_e6IndexEquiv]
      have h : ∀ a b : Fin 6, a ≠ b → decide (a.1 < 3) = decide (b.1 < 3) →
          (e6CartanMat *ᵥ e6Vec (e6Rep1List a)) ⬝ᵥ e6Vec (e6Rep1List b) = 0 := by
        decide +kernel
      rw [h i j hij hs]; simp)
    (by
      have hlist :
          ((List.finRange 6).filter fun i ↦ decide (i.1 < 3)) = [0, 1, 2] ∧
          ((List.finRange 6).filter fun i ↦ !decide (i.1 < 3)) = [3, 4, 5] := by decide
      rw [hlist.1, hlist.2]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        e6Rep1List, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      erw [e6IndexEquiv_simple 0, e6IndexEquiv_simple 1, e6IndexEquiv_simple 4,
        e6IndexEquiv_simple 3, e6IndexEquiv_simple 5, e6IndexEquiv_14, e6Sigma1_def]
      simp only [mul_assoc])

@[simp] theorem e6CarterRoots1_idx (i : Fin 6) :
    e6CarterRoots1.idx (Fin.cast (Module.finrank_fin_fun ℂ).symm i) =
      e6IndexEquiv (e6Rep1List i) := by rfl

@[simp] theorem e6CarterRoots1_isPlus (i : Fin 6) :
    e6CarterRoots1.isPlus (Fin.cast (Module.finrank_fin_fun ℂ).symm i) = decide (i.1 < 3) := by
  rfl

/-- Adjacency matrix of the 2×3 admissible diagram for `e6CarterRoots1`. -/
def e6Rep1Edges : Fin 6 → Fin 6 → Bool := ![
  ![false, false, false, false, false, true], ![false, false, false, true, false, true],
  ![false, false, false, true, true, true], ![false, true, true, false, false, false],
  ![false, false, true, false, false, false], ![true, true, true, false, false, false]]

/-- Admissible-diagram edge weights $N_{i,j} = K_{i,j} K_{j,i}$ for `e6CarterRoots1` match the
2×3 $E_6(a_1)$ admissible diagram. -/
theorem e6CarterRoots1_admissibleWeight (i j : Fin 6) :
    e6CarterRoots1.admissibleWeight
        (Fin.cast (Module.finrank_fin_fun ℂ).symm i)
        (Fin.cast (Module.finrank_fin_fun ℂ).symm j) =
      if i = j then 4 else if e6Rep1Edges i j then 1 else 0 :=
  e6AdmissibleWeight_of_idx e6CarterRoots1 e6Rep1List e6Rep1Edges e6CarterRoots1_idx
    (by decide +kernel) i j

/-- In the Carter diagram of `e6CarterRoots1`, the unique dotted edge connects $\alpha_2$ (`1`)
and $\alpha_2+\alpha_3+\alpha_4$ (`5`). -/
theorem e6CarterRoots1_isDottedCarterEdge (i j : Fin 6) :
    e6CarterRoots1.isDottedCarterEdge
        (Fin.cast (Module.finrank_fin_fun ℂ).symm i)
        (Fin.cast (Module.finrank_fin_fun ℂ).symm j) ↔
      (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by
  rw [CarterRoots.isDottedCarterEdge_def, e6CarterRoots1_idx, e6CarterRoots1_idx,
    e6RootSystem_pairingIn_e6IndexEquiv]
  have hcast :
      Fin.cast (Module.finrank_fin_fun ℂ).symm i ≠
        Fin.cast (Module.finrank_fin_fun ℂ).symm j ↔ i ≠ j :=
    (Fin.cast_injective _).ne_iff
  rw [hcast]
  exact (by decide +kernel : ∀ a b : Fin 6,
    (a ≠ b ∧ 0 < (e6CartanMat *ᵥ e6Vec (e6Rep1List a)) ⬝ᵥ e6Vec (e6Rep1List b)) ↔
      (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1)) i j

private def e6Sigma1Perm (j : Fin 72) : Fin 72 :=
  e6GenRefl 0 (e6GenRefl 1 (e6GenRefl 3 (e6GenRefl 2 (e6GenRefl 4 (e6GenRefl 7 j)))))

private lemma weylGroupToPerm_e6Sigma1 (j : Fin 72) :
    e6RootSystem.weylGroupToPerm e6Sigma1 (e6IndexEquiv j) = e6IndexEquiv (e6Sigma1Perm j) := by
  rw [e6Sigma1_def]
  simp only [map_mul, Equiv.Perm.mul_apply, e6Sigma1Perm]
  rw [← e6IndexEquiv_14, show (14 : Fin 72) = e6GenIdx 7 from rfl, weylGroupToPerm_ofIdx_gen,
    ← e6IndexEquiv_simple 5, show (⟨(5 : Fin 6), by omega⟩ : Fin 72) = e6GenIdx 4 from rfl,
    weylGroupToPerm_ofIdx_gen,
    ← e6IndexEquiv_simple 3, show (⟨(3 : Fin 6), by omega⟩ : Fin 72) = e6GenIdx 2 from rfl,
    weylGroupToPerm_ofIdx_gen,
    ← e6IndexEquiv_simple 4, show (⟨(4 : Fin 6), by omega⟩ : Fin 72) = e6GenIdx 3 from rfl,
    weylGroupToPerm_ofIdx_gen,
    ← e6IndexEquiv_simple 1, show (⟨(1 : Fin 6), by omega⟩ : Fin 72) = e6GenIdx 1 from rfl,
    weylGroupToPerm_ofIdx_gen,
    ← e6IndexEquiv_simple 0, show (⟨(0 : Fin 6), by omega⟩ : Fin 72) = e6GenIdx 0 from rfl,
    weylGroupToPerm_ofIdx_gen]

/-- Explicit 9-element orbit sequence of $\alpha_2$ under $\sigma_1$ in `e6IndexEquiv`
coordinates. -/
def e6Sigma1OrbitIdx : Fin 9 → Fin 72 := ![1, 46, 54, 53, 39, 13, 11, 15, 2]

/-- The 9-element $\langle \sigma_1 \rangle$-orbit of $\alpha_2$ (`1`), containing
$-\alpha_4$ (`39`) at step 4. -/
noncomputable def e6Sigma1Alpha2OrbitList : List (Fin 72) :=
  (List.finRange 9).map fun k ↦ e6IndexEquiv (e6Sigma1OrbitIdx k)

theorem e6Sigma1_pow_alpha2 (k : Fin 9) :
    (e6Sigma1 ^ (k : ℕ)) • e6SimpleIndex 1 = e6IndexEquiv (e6Sigma1OrbitIdx k) := by
  have hiter : ∀ m : Fin 9, (e6Sigma1Perm^[m]) 1 = e6Sigma1OrbitIdx m := by decide +kernel
  have hperm : ∀ m : ℕ,
      (e6Sigma1 ^ m) • e6IndexEquiv 1 = e6IndexEquiv ((e6Sigma1Perm^[m]) 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_smul, ih, Function.iterate_succ_apply']
      exact weylGroupToPerm_e6Sigma1 _
  rw [← e6IndexEquiv_simple 1, show (⟨(1 : Fin 6), by omega⟩ : Fin 72) = 1 from rfl, hperm,
    hiter k]

/-- Applying $\sigma_1^4$ to $\alpha_2$ gives $-\alpha_4$, so the signed Carter roots for
$\sigma_1$ do not lie in distinct $\langle \sigma_1 \rangle$-orbits. -/
theorem e6Sigma1_pow_four_alpha2 :
    (e6Sigma1 ^ 4) • e6SimpleIndex 1 = e6NegativeIndex 3 := by
  have h4 := e6Sigma1_pow_alpha2 4
  have hidx : e6Sigma1OrbitIdx 4 = ⟨(3 : Fin 6).1 + 36, by decide⟩ := by decide
  rw [show (4 : ℕ) = (4 : Fin 9).1 from rfl, h4, hidx]
  exact e6IndexEquiv_neg_simple 3

theorem e6Sigma1_alpha2_same_orbit_neg_alpha4 :
    (Quotient.mk'' (e6SimpleIndex 1) :
      Quotient (MulAction.orbitRel (Subgroup.zpowers e6Sigma1) (Fin 72))) =
        Quotient.mk'' (e6NegativeIndex 3) :=
  (Quotient.sound (MulAction.orbitRel_apply.mpr
    ⟨⟨e6Sigma1 ^ 4, Subgroup.npow_mem_zpowers e6Sigma1 4⟩, e6Sigma1_pow_four_alpha2⟩)).symm

end RepOne

/-! ### 4. Second $E_6(a_1)$ Representative, Conjugacy, and Signed/Unsigned Diagrams -/

section RepTwo

/-- Second $E_6(a_1)$ representative
$\sigma_2 = r_{\alpha_1} r_{\alpha_2} r_{\alpha_5} r_{\alpha_6} r_{\alpha_2+\alpha_4}
r_{\alpha_3+\alpha_4}$. -/
noncomputable def e6Sigma2 : e6RootSystem.weylGroup :=
  RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 0) *
  RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 1) *
  RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 4) *
  RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 5) *
  RootPairing.weylGroup.ofIdx e6RootSystem e6Alpha24 *
  RootPairing.weylGroup.ofIdx e6RootSystem e6Alpha34

theorem e6Sigma2_def :
    e6Sigma2 =
      RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 0) *
      RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 1) *
      RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 4) *
      RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 5) *
      RootPairing.weylGroup.ofIdx e6RootSystem e6Alpha24 *
      RootPairing.weylGroup.ofIdx e6RootSystem e6Alpha34 := by rfl

private def e6Sigma2Perm (j : Fin 72) : Fin 72 :=
  e6GenRefl 0 (e6GenRefl 1 (e6GenRefl 3 (e6GenRefl 4 (e6GenRefl 6 (e6GenRefl 5 j)))))

private lemma weylGroupToPerm_e6Sigma2 (j : Fin 72) :
    e6RootSystem.weylGroupToPerm e6Sigma2 (e6IndexEquiv j) = e6IndexEquiv (e6Sigma2Perm j) := by
  rw [e6Sigma2_def]
  simp only [map_mul, Equiv.Perm.mul_apply, e6Sigma2Perm]
  rw [← e6IndexEquiv_8, show (8 : Fin 72) = e6GenIdx 5 from rfl, weylGroupToPerm_ofIdx_gen,
    ← e6IndexEquiv_9, show (9 : Fin 72) = e6GenIdx 6 from rfl, weylGroupToPerm_ofIdx_gen,
    ← e6IndexEquiv_simple 5, show (⟨(5 : Fin 6), by omega⟩ : Fin 72) = e6GenIdx 4 from rfl,
    weylGroupToPerm_ofIdx_gen,
    ← e6IndexEquiv_simple 4, show (⟨(4 : Fin 6), by omega⟩ : Fin 72) = e6GenIdx 3 from rfl,
    weylGroupToPerm_ofIdx_gen,
    ← e6IndexEquiv_simple 1, show (⟨(1 : Fin 6), by omega⟩ : Fin 72) = e6GenIdx 1 from rfl,
    weylGroupToPerm_ofIdx_gen,
    ← e6IndexEquiv_simple 0, show (⟨(0 : Fin 6), by omega⟩ : Fin 72) = e6GenIdx 0 from rfl,
    weylGroupToPerm_ofIdx_gen]

/-- Conjugacy witness: $r_{\alpha_2} \sigma_1 r_{\alpha_2}^{-1} = \sigma_2$. -/
theorem e6Sigma2_eq_conj_e6Sigma1 :
    RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 1) * e6Sigma1 *
        (RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 1))⁻¹ =
      e6Sigma2 := by
  apply RootPairing.weylGroupToPerm_injective e6RootSystem
  ext x
  obtain ⟨j, rfl⟩ := e6IndexEquiv.surjective x
  have hinv : (RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 1))⁻¹ =
      RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 1) :=
    (mul_eq_one_iff_eq_inv.mp
      (RootPairing.weylGroup.ofIdx_mul_self e6RootSystem (e6SimpleIndex 1))).symm
  rw [hinv, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    ← e6IndexEquiv_simple 1, show (⟨(1 : Fin 6), by omega⟩ : Fin 72) = e6GenIdx 1 from rfl,
    weylGroupToPerm_ofIdx_gen, weylGroupToPerm_e6Sigma1, weylGroupToPerm_ofIdx_gen,
    weylGroupToPerm_e6Sigma2]
  have hconj : ∀ k : Fin 72, e6GenRefl 1 (e6Sigma1Perm (e6GenRefl 1 k)) = e6Sigma2Perm k := by
    decide +kernel
  rw [hconj j]

/-- Root index list (`Fin 72` coordinates under `e6IndexEquiv`) for `e6CarterRoots2Unsigned`. -/
def e6Rep2UnsignedList : Fin 6 → Fin 72 := ![0, 1, 4, 5, 9, 8]

/-- Root index list (`Fin 72` coordinates under `e6IndexEquiv`) for `e6CarterRoots2`. -/
def e6Rep2SignedList : Fin 6 → Fin 72 := ![0, 1, 4, 41, 45, 44]

private lemma e6OfIdx_neg41 :
    RootPairing.weylGroup.ofIdx e6RootSystem (e6IndexEquiv 41) =
      RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 5) := by
  have h41 : e6IndexEquiv 41 = e6NegRootIdx (e6SimpleIndex 5) := by
    calc e6IndexEquiv 41
        = e6IndexEquiv ⟨((5 : Fin 72) + 36) % 72, Nat.mod_lt _ (by omega)⟩ := rfl
      _ = e6NegRootIdx (e6IndexEquiv 5) := e6IndexEquiv_neg 5
      _ = e6NegRootIdx (e6SimpleIndex 5) := by
        rw [← e6IndexEquiv_simple 5]; rfl
  rw [h41, e6RootSystem_ofIdx_negRootIdx]

private lemma e6OfIdx_neg45 :
    RootPairing.weylGroup.ofIdx e6RootSystem (e6IndexEquiv 45) =
      RootPairing.weylGroup.ofIdx e6RootSystem e6Alpha24 := by
  have h45 : e6IndexEquiv 45 = e6NegRootIdx e6Alpha24 := by
    calc e6IndexEquiv 45
        = e6IndexEquiv ⟨((9 : Fin 72) + 36) % 72, Nat.mod_lt _ (by omega)⟩ := rfl
      _ = e6NegRootIdx (e6IndexEquiv 9) := e6IndexEquiv_neg 9
      _ = e6NegRootIdx e6Alpha24 := by rw [e6IndexEquiv_9]
  rw [h45, e6RootSystem_ofIdx_negRootIdx]

private lemma e6OfIdx_neg44 :
    RootPairing.weylGroup.ofIdx e6RootSystem (e6IndexEquiv 44) =
      RootPairing.weylGroup.ofIdx e6RootSystem e6Alpha34 := by
  have h44 : e6IndexEquiv 44 = e6NegRootIdx e6Alpha34 := by
    calc e6IndexEquiv 44
        = e6IndexEquiv ⟨((8 : Fin 72) + 36) % 72, Nat.mod_lt _ (by omega)⟩ := rfl
      _ = e6NegRootIdx (e6IndexEquiv 8) := e6IndexEquiv_neg 8
      _ = e6NegRootIdx e6Alpha34 := by rw [e6IndexEquiv_8]
  rw [h44, e6RootSystem_ofIdx_negRootIdx]

/-- Unsigned Carter roots $(\alpha_1, \alpha_2, \alpha_5; \alpha_6, \alpha_2+\alpha_4,
\alpha_3+\alpha_4)$ for `e6Sigma2`, matching the bicolored Carter diagram. -/
noncomputable def e6CarterRoots2Unsigned : CarterRoots e6RootSystem e6Sigma2 :=
  mkE6CarterRoots e6Sigma2 (fun i ↦ e6IndexEquiv (e6Rep2UnsignedList i))
    (fun i ↦ decide (i.1 < 3))
    (fun i j hij hs ↦ by
      rw [e6RootSystem_pairing_e6IndexEquiv]
      have h : ∀ a b : Fin 6, a ≠ b → decide (a.1 < 3) = decide (b.1 < 3) →
          (e6CartanMat *ᵥ e6Vec (e6Rep2UnsignedList a)) ⬝ᵥ e6Vec (e6Rep2UnsignedList b) = 0 := by
        decide +kernel
      rw [h i j hij hs]; simp)
    (by
      have hlist :
          ((List.finRange 6).filter fun i ↦ decide (i.1 < 3)) = [0, 1, 2] ∧
          ((List.finRange 6).filter fun i ↦ !decide (i.1 < 3)) = [3, 4, 5] := by decide
      rw [hlist.1, hlist.2]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        e6Rep2UnsignedList, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show (0 : Fin 72) = ⟨(0 : Fin 6), by omega⟩ from rfl, e6IndexEquiv_simple 0,
        show (1 : Fin 72) = ⟨(1 : Fin 6), by omega⟩ from rfl, e6IndexEquiv_simple 1,
        show (4 : Fin 72) = ⟨(4 : Fin 6), by omega⟩ from rfl, e6IndexEquiv_simple 4,
        show (5 : Fin 72) = ⟨(5 : Fin 6), by omega⟩ from rfl, e6IndexEquiv_simple 5,
        e6IndexEquiv_9, e6IndexEquiv_8, e6Sigma2_def]
      simp only [mul_assoc])

/-- Signed Carter roots $(\alpha_1, \alpha_2, \alpha_5; -\alpha_6, -(\alpha_2+\alpha_4),
-(\alpha_3+\alpha_4))$ for `e6Sigma2`, lying in distinct $\langle \sigma_2 \rangle$-orbits. -/
noncomputable def e6CarterRoots2 : CarterRoots e6RootSystem e6Sigma2 :=
  mkE6CarterRoots e6Sigma2 (fun i ↦ e6IndexEquiv (e6Rep2SignedList i))
    (fun i ↦ decide (i.1 < 3))
    (fun i j hij hs ↦ by
      rw [e6RootSystem_pairing_e6IndexEquiv]
      have h : ∀ a b : Fin 6, a ≠ b → decide (a.1 < 3) = decide (b.1 < 3) →
          (e6CartanMat *ᵥ e6Vec (e6Rep2SignedList a)) ⬝ᵥ e6Vec (e6Rep2SignedList b) = 0 := by
        decide +kernel
      rw [h i j hij hs]; simp)
    (by
      have hlist :
          ((List.finRange 6).filter fun i ↦ decide (i.1 < 3)) = [0, 1, 2] ∧
          ((List.finRange 6).filter fun i ↦ !decide (i.1 < 3)) = [3, 4, 5] := by decide
      rw [hlist.1, hlist.2]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        e6Rep2SignedList, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show (0 : Fin 72) = ⟨(0 : Fin 6), by omega⟩ from rfl, e6IndexEquiv_simple 0,
        show (1 : Fin 72) = ⟨(1 : Fin 6), by omega⟩ from rfl, e6IndexEquiv_simple 1,
        show (4 : Fin 72) = ⟨(4 : Fin 6), by omega⟩ from rfl, e6IndexEquiv_simple 4,
        e6OfIdx_neg41, e6OfIdx_neg45, e6OfIdx_neg44, e6Sigma2_def]
      simp only [mul_assoc])

@[simp] theorem e6CarterRoots2Unsigned_idx (i : Fin 6) :
    e6CarterRoots2Unsigned.idx (Fin.cast (Module.finrank_fin_fun ℂ).symm i) =
      e6IndexEquiv (e6Rep2UnsignedList i) := by rfl

@[simp] theorem e6CarterRoots2_idx (i : Fin 6) :
    e6CarterRoots2.idx (Fin.cast (Module.finrank_fin_fun ℂ).symm i) =
      e6IndexEquiv (e6Rep2SignedList i) := by rfl

/-- Adjacency matrix of the 2×3 admissible diagram for `e6CarterRoots2Unsigned` and
`e6CarterRoots2`. -/
def e6Rep2Edges : Fin 6 → Fin 6 → Bool := ![
  ![false, false, false, false, false, true], ![false, false, false, false, true, true],
  ![false, false, false, true, true, true], ![false, false, true, false, false, false],
  ![false, true, true, false, false, false], ![true, true, true, false, false, false]]

/-- Admissible-diagram edge weights $N_{i,j} = K_{i,j} K_{j,i}$ for `e6CarterRoots2Unsigned` match
the 2×3 $E_6(a_1)$ admissible diagram. -/
theorem e6CarterRoots2Unsigned_admissibleWeight (i j : Fin 6) :
    e6CarterRoots2Unsigned.admissibleWeight
        (Fin.cast (Module.finrank_fin_fun ℂ).symm i)
        (Fin.cast (Module.finrank_fin_fun ℂ).symm j) =
      if i = j then 4 else if e6Rep2Edges i j then 1 else 0 :=
  e6AdmissibleWeight_of_idx e6CarterRoots2Unsigned e6Rep2UnsignedList e6Rep2Edges
    e6CarterRoots2Unsigned_idx (by decide +kernel) i j

/-- In the unsigned Carter diagram `e6CarterRoots2Unsigned`, the unique dotted edge connects
$\alpha_2$ (`1`) and $\alpha_2+\alpha_4$ (`4`). -/
theorem e6CarterRoots2Unsigned_isDottedCarterEdge (i j : Fin 6) :
    e6CarterRoots2Unsigned.isDottedCarterEdge
        (Fin.cast (Module.finrank_fin_fun ℂ).symm i)
        (Fin.cast (Module.finrank_fin_fun ℂ).symm j) ↔
      (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) := by
  rw [CarterRoots.isDottedCarterEdge_def, e6CarterRoots2Unsigned_idx, e6CarterRoots2Unsigned_idx,
    e6RootSystem_pairingIn_e6IndexEquiv]
  have hcast :
      Fin.cast (Module.finrank_fin_fun ℂ).symm i ≠
        Fin.cast (Module.finrank_fin_fun ℂ).symm j ↔ i ≠ j :=
    (Fin.cast_injective _).ne_iff
  rw [hcast]
  exact (by decide +kernel : ∀ a b : Fin 6,
    (a ≠ b ∧ 0 < (e6CartanMat *ᵥ e6Vec (e6Rep2UnsignedList a)) ⬝ᵥ
        e6Vec (e6Rep2UnsignedList b)) ↔
      (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1)) i j

/-- Admissible-diagram edge weights for the signed Carter roots `e6CarterRoots2` agree with those
of `e6CarterRoots2Unsigned`. -/
theorem e6CarterRoots2_admissibleWeight (i j : Fin 6) :
    e6CarterRoots2.admissibleWeight
        (Fin.cast (Module.finrank_fin_fun ℂ).symm i)
        (Fin.cast (Module.finrank_fin_fun ℂ).symm j) =
      if i = j then 4 else if e6Rep2Edges i j then 1 else 0 :=
  e6AdmissibleWeight_of_idx e6CarterRoots2 e6Rep2SignedList e6Rep2Edges
    e6CarterRoots2_idx (by decide +kernel) i j

end RepTwo

/-! ### 5. Order 9, Eight 9-Element Orbits, Distinct Signed Carter Roots, and Reflection Length 6 -/

section OrbitDecompositionAndLength

private def e6OrbitIndicesPos : Fin 4 → Fin 9 → Fin 72 := ![
  ![0, 18, 23, 22, 5, 42, 63, 57, 51], ![1, 10, 12, 11, 9, 43, 53, 56, 38],
  ![3, 55, 64, 65, 50, 13, 26, 30, 16], ![4, 31, 35, 32, 8, 60, 69, 70, 61]]

/-- Table of the 8 cyclic $\langle \sigma_2 \rangle$-orbits in `e6IndexEquiv` coordinates. -/
def e6OrbitIndices (m : Fin 8) (k : Fin 9) : Fin 72 :=
  if h : m.1 < 4 then e6OrbitIndicesPos ⟨m.1, h⟩ k
  else ⟨(e6OrbitIndicesPos ⟨m.1 - 4, by omega⟩ k + 36) % 72, Nat.mod_lt _ (by omega)⟩

/-- Explicit 9-element lists realizing the eight $\langle \sigma_2 \rangle$-orbits
$\mathcal{O}_1, \dots, \mathcal{O}_8$ in `Fin 72`. -/
noncomputable def e6OrbitList (m : Fin 8) : List (Fin 72) :=
  (List.finRange 9).map fun k ↦ e6IndexEquiv (e6OrbitIndices m k)

/-- Representatives of the eight $\langle \sigma_2 \rangle$-orbits:
$\alpha_1, \alpha_2, \alpha_4, \alpha_5, -\alpha_1, -\alpha_2, -\alpha_4, -\alpha_5$. -/
noncomputable def e6OrbitRep (m : Fin 8) : Fin 72 :=
  e6IndexEquiv (e6OrbitIndices m 0)

theorem e6OrbitRep_def (m : Fin 8) :
    e6OrbitRep m = e6IndexEquiv (e6OrbitIndices m 0) := by rfl

theorem e6OrbitList_neg (m : Fin 4) (k : Fin 9) :
    e6IndexEquiv (e6OrbitIndices ⟨m.1 + 4, by omega⟩ k) =
      e6NegRootIdx (e6IndexEquiv (e6OrbitIndices ⟨m.1, by omega⟩ k)) := by
  have hm : ¬ (m.1 + 4 < 4) := by omega
  have hm0 : m.1 < 4 := m.isLt
  simp only [e6OrbitIndices, hm, ↓reduceDIte, hm0]
  exact e6IndexEquiv_neg _

/-- The order of $\sigma_2$ in the $E_6$ Weyl group is $9$. -/
theorem e6Sigma2_orderOf : orderOf e6Sigma2 = 9 := by
  have hpow9 : ∀ j : Fin 72, (e6Sigma2Perm^[9]) j = j := by decide +kernel
  have hne : ∀ k : Fin 9, 0 < k.1 → (e6Sigma2Perm^[k.1]) 0 ≠ 0 := by decide +kernel
  have hperm : ∀ (m : ℕ) (j : Fin 72),
      e6RootSystem.weylGroupToPerm (e6Sigma2 ^ m) (e6IndexEquiv j) =
        e6IndexEquiv ((e6Sigma2Perm^[m]) j) := by
    intro m j
    induction m with
    | zero => rw [pow_zero, map_one, Equiv.Perm.one_apply, Function.iterate_zero_apply]
    | succ m ih =>
      rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
      exact weylGroupToPerm_e6Sigma2 _
  rw [orderOf_eq_iff (by omega)]
  refine ⟨?_, fun m hm9 hm0 hpow ↦ ?_⟩
  · apply RootPairing.weylGroupToPerm_injective e6RootSystem
    ext x
    obtain ⟨j, rfl⟩ := e6IndexEquiv.surjective x
    rw [hperm 9 j, hpow9 j, map_one, Equiv.Perm.one_apply]
  · have h0 := congrArg (fun g : e6RootSystem.weylGroup ↦
        e6RootSystem.weylGroupToPerm g (e6IndexEquiv 0)) hpow
    rw [hperm m 0, map_one, Equiv.Perm.one_apply] at h0
    exact hne ⟨m, hm9⟩ hm0 (e6IndexEquiv.injective h0)

/-- The order of $\sigma_1$ in the $E_6$ Weyl group is $9$. -/
theorem e6Sigma1_orderOf : orderOf e6Sigma1 = 9 := by
  rw [← e6Sigma2_orderOf, ← e6Sigma2_eq_conj_e6Sigma1, mul_assoc]
  exact ((MulAut.conj (RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 1))).orderOf_eq
    e6Sigma1).symm

theorem e6Sigma2_pow_orbit (m : Fin 8) (k : Fin 9) :
    (e6Sigma2 ^ (k : ℕ)) • e6OrbitRep m = e6IndexEquiv (e6OrbitIndices m k) := by
  have hstep : ∀ (m : Fin 8) (k : Fin 9),
      (e6Sigma2Perm^[k.1]) (e6OrbitIndices m 0) = e6OrbitIndices m k := by
    decide +kernel
  have hperm : ∀ (n : ℕ) (j : Fin 72),
      (e6Sigma2 ^ n) • e6IndexEquiv j = e6IndexEquiv ((e6Sigma2Perm^[n]) j) := by
    intro n j
    induction n with
    | zero => rw [pow_zero, one_smul, Function.iterate_zero_apply]
    | succ n ih =>
      rw [pow_succ', mul_smul, ih, Function.iterate_succ_apply']
      exact weylGroupToPerm_e6Sigma2 _
  rw [e6OrbitRep_def, hperm, hstep]

theorem e6OrbitList_eq_orbit (m : Fin 8) :
    MulAction.orbit (Subgroup.zpowers e6Sigma2) (e6OrbitRep m) = {x | x ∈ e6OrbitList m} := by
  ext x
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have h9 : e6Sigma2 ^ (9 : ℤ) = 1 := by
      have h : e6Sigma2 ^ (9 : ℕ) = 1 := e6Sigma2_orderOf ▸ pow_orderOf_eq_one e6Sigma2
      simpa using h
    have hdiv : e6Sigma2 ^ n = e6Sigma2 ^ (n % 9).toNat := by
      have hmod : (n % 9 : ℤ) = ((n % 9).toNat : ℤ) :=
        (Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))).symm
      calc
        e6Sigma2 ^ n = e6Sigma2 ^ (9 * (n / 9) + n % 9) := by rw [Int.mul_ediv_add_emod]
        _ = (e6Sigma2 ^ (9 : ℤ)) ^ (n / 9) * e6Sigma2 ^ (n % 9) := by
          rw [_root_.zpow_add, _root_.zpow_mul]
        _ = e6Sigma2 ^ ((n % 9).toNat : ℤ) := by rw [h9, _root_.one_zpow, one_mul, ← hmod]
        _ = e6Sigma2 ^ (n % 9).toNat := zpow_natCast _ _
    have hr : (n % 9).toNat < 9 := by
      have hlt : n % 9 < 9 := Int.emod_lt_of_pos n (by omega)
      have hnn : 0 ≤ n % 9 := Int.emod_nonneg n (by omega)
      omega
    have hx : (e6Sigma2 ^ n) • e6OrbitRep m =
        e6IndexEquiv (e6OrbitIndices m ⟨(n % 9).toNat, hr⟩) := by
      rw [hdiv]
      exact e6Sigma2_pow_orbit m ⟨(n % 9).toNat, hr⟩
    change (e6Sigma2 ^ n) • e6OrbitRep m ∈ {x | x ∈ e6OrbitList m}
    rw [hx]
    simp only [Set.mem_ofPred_eq, e6OrbitList, List.mem_map, List.mem_finRange, true_and]
    exact ⟨⟨(n % 9).toNat, hr⟩, rfl⟩
  · intro hx
    simp only [Set.mem_ofPred_eq, e6OrbitList, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨k, rfl⟩ := hx
    exact ⟨⟨e6Sigma2 ^ (k : ℕ), Subgroup.npow_mem_zpowers e6Sigma2 (k : ℕ)⟩,
      e6Sigma2_pow_orbit m k⟩

private lemma e6OrbitIndices_cover :
    ∀ j : Fin 72, ∃ m : Fin 8, ∃ k : Fin 9, e6OrbitIndices m k = j := by decide +kernel

private lemma e6OrbitIndices_disjoint :
    ∀ (m₁ m₂ : Fin 8) (k₁ k₂ : Fin 9),
      e6OrbitIndices m₁ k₁ = e6OrbitIndices m₂ k₂ → m₁ = m₂ ∧ k₁ = k₂ := by decide +kernel

/-- The eight representatives `e6OrbitRep` lie in pairwise distinct
$\langle \sigma_2 \rangle$-orbits. -/
theorem e6OrbitRep_injective_orbits :
    Function.Injective (fun m : Fin 8 ↦
      (Quotient.mk'' (e6OrbitRep m) :
        Quotient (MulAction.orbitRel (Subgroup.zpowers e6Sigma2) (Fin 72)))) := by
  intro m₁ m₂ hm
  have hrel : e6OrbitRep m₁ ∈ MulAction.orbit (Subgroup.zpowers e6Sigma2) (e6OrbitRep m₂) := by
    have heq : MulAction.orbitRel (Subgroup.zpowers e6Sigma2) (Fin 72)
        (e6OrbitRep m₁) (e6OrbitRep m₂) := Quotient.exact hm
    rw [MulAction.orbitRel_apply, ← MulAction.orbit_eq_iff] at heq
    rw [← heq]
    exact MulAction.mem_orbit_self _
  rw [e6OrbitList_eq_orbit] at hrel
  simp only [Set.mem_ofPred_eq, e6OrbitList, List.mem_map, List.mem_finRange, true_and] at hrel
  obtain ⟨k, hk⟩ := hrel
  rw [e6OrbitRep_def] at hk
  exact (e6OrbitIndices_disjoint m₂ m₁ k 0 (e6IndexEquiv.injective hk)).1.symm

/-- Every root index of `e6RootSystem` lies in the $\langle \sigma_2 \rangle$-orbit of a unique
representative `e6OrbitRep m` (`m : Fin 8`). -/
theorem e6OrbitRep_orbit_cover (x : Fin 72) :
    ∃! m : Fin 8, x ∈ MulAction.orbit (Subgroup.zpowers e6Sigma2) (e6OrbitRep m) := by
  obtain ⟨j, rfl⟩ := e6IndexEquiv.surjective x
  obtain ⟨m, k, hm⟩ := e6OrbitIndices_cover j
  refine ⟨m, ?_, fun m' hm' ↦ ?_⟩
  · dsimp only
    rw [e6OrbitList_eq_orbit, Set.mem_ofPred_eq, e6OrbitList, List.mem_map]
    exact ⟨k, List.mem_finRange _, by rw [hm]⟩
  · dsimp only at hm'
    rw [e6OrbitList_eq_orbit, Set.mem_ofPred_eq, e6OrbitList, List.mem_map] at hm'
    obtain ⟨k', _, hk'⟩ := hm'
    rw [← hm] at hk'
    exact (e6OrbitIndices_disjoint m' m k' k (e6IndexEquiv.injective hk')).1

/-- Equivalence between `Fin 8` and the quotient of the 72 roots by $\langle \sigma_2 \rangle$. -/
noncomputable def e6OrbitEquivQuotient :
    Fin 8 ≃ Quotient (MulAction.orbitRel (Subgroup.zpowers e6Sigma2) (Fin 72)) :=
  Equiv.ofBijective (fun m ↦ Quotient.mk'' (e6OrbitRep m))
    ⟨e6OrbitRep_injective_orbits, fun q ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      obtain ⟨m, hm, _⟩ := e6OrbitRep_orbit_cover x
      refine ⟨m, Quotient.sound ?_⟩
      change MulAction.orbitRel (Subgroup.zpowers e6Sigma2) (Fin 72) (e6OrbitRep m) x
      rw [MulAction.orbitRel_apply, ← MulAction.orbit_eq_iff]
      exact (MulAction.orbit_eq_iff.mpr hm).symm⟩

/-- There are exactly 8 cyclic orbits of $\langle \sigma_2 \rangle$ on the 72 roots of $E_6$. -/
theorem e6OrbitRep_natCard_quotient :
    Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers e6Sigma2) (Fin 72))) = 8 := by
  simpa using (Nat.card_congr e6OrbitEquivQuotient.symm)

/-- Orbit indices (`0..7`) matching the six signed Carter roots of `e6CarterRoots2`. -/
def e6CarterRoots2OrbitIdx : Fin 6 → Fin 8 := ![0, 1, 3, 4, 5, 7]

theorem e6CarterRoots2_mem_orbit (j : Fin 6) :
    e6CarterRoots2.idx (Fin.cast (Module.finrank_fin_fun ℂ).symm j) ∈
      MulAction.orbit (Subgroup.zpowers e6Sigma2) (e6OrbitRep (e6CarterRoots2OrbitIdx j)) := by
  have hmem : ∀ a : Fin 6, ∃ k : Fin 9,
      e6OrbitIndices (e6CarterRoots2OrbitIdx a) k = e6Rep2SignedList a := by
    decide +kernel
  obtain ⟨k, hk⟩ := hmem j
  rw [e6CarterRoots2_idx, e6OrbitList_eq_orbit, Set.mem_ofPred_eq, e6OrbitList, List.mem_map]
  exact ⟨k, List.mem_finRange _, by rw [hk]⟩

/-- The six signed Carter roots $\alpha_1, \alpha_2, \alpha_5, -\alpha_6, -(\alpha_2+\alpha_4),
-(\alpha_3+\alpha_4)$ for $\sigma_2$ lie in pairwise distinct $\langle \sigma_2 \rangle$-orbits
(specifically $\mathcal{O}_1, \mathcal{O}_2, \mathcal{O}_4, \mathcal{O}_5, \mathcal{O}_6,
\mathcal{O}_8$, leaving $\mathcal{O}_3$ and $\mathcal{O}_7$ unmatched). -/
theorem e6CarterRoots2_distinct_orbits :
    Function.Injective (fun j : Fin (Module.finrank ℂ (Fin 6 → ℂ)) ↦
      (Quotient.mk'' (e6CarterRoots2.idx j) :
        Quotient (MulAction.orbitRel (Subgroup.zpowers e6Sigma2) (Fin 72)))) := by
  intro j₁ j₂ hj
  have h1 := e6CarterRoots2_mem_orbit (Fin.cast e6Rank_eq j₁)
  have h2 := e6CarterRoots2_mem_orbit (Fin.cast e6Rank_eq j₂)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at h1 h2
  have heq_orb : e6CarterRoots2.idx j₁ ∈
      MulAction.orbit (Subgroup.zpowers e6Sigma2)
        (e6OrbitRep (e6CarterRoots2OrbitIdx (Fin.cast e6Rank_eq j₂))) := by
    have hq : MulAction.orbitRel (Subgroup.zpowers e6Sigma2) (Fin 72)
        (e6CarterRoots2.idx j₁) (e6CarterRoots2.idx j₂) := Quotient.exact hj
    rw [MulAction.orbitRel_apply, ← MulAction.orbit_eq_iff] at hq
    have h2' := MulAction.orbit_eq_iff.mpr h2
    exact MulAction.orbit_eq_iff.mp (hq.trans h2')
  have hm := (e6OrbitRep_orbit_cover (e6CarterRoots2.idx j₁)).unique h1 heq_orb
  have hinj : Function.Injective e6CarterRoots2OrbitIdx := by decide +kernel
  exact Fin.ext (by simpa using congrArg Fin.val (hinj hm))

private lemma e6Sigma2_sum_orbit_zero (j : Fin 72) :
    ∑ k ∈ Finset.range 9, (e6Sigma2 ^ k) • e6RootSystem.root (e6IndexEquiv j) = 0 := by
  have hsum : ∀ x : Fin 72, ∑ k ∈ Finset.range 9, e6Vec ((e6Sigma2Perm^[k]) x) = 0 := by
    decide +kernel
  have hperm : ∀ (m : ℕ) (x : Fin 72),
      (e6Sigma2 ^ m) • e6RootSystem.root (e6IndexEquiv x) =
        e6RootSystem.root (e6IndexEquiv ((e6Sigma2Perm^[m]) x)) := by
    intro m x
    induction m with
    | zero => rw [pow_zero, one_smul, Function.iterate_zero_apply]
    | succ m ih =>
      rw [pow_succ', mul_smul, ih, Function.iterate_succ_apply',
        RootPairing.weylGroup_apply_root, weylGroupToPerm_e6Sigma2]
  ext c
  simp_rw [hperm, e6RootSystem_root_e6IndexEquiv]
  simp only [Finset.sum_apply, ← Int.cast_sum]
  have hlin : (∑ k ∈ Finset.range 9, (e6CartanMat *ᵥ e6Vec ((e6Sigma2Perm^[k]) j)) c) =
      (e6CartanMat *ᵥ (∑ k ∈ Finset.range 9, e6Vec ((e6Sigma2Perm^[k]) j))) c := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hlin, hsum j]
  simp

private lemma span_e6SimpleRoots_eq_top :
    Submodule.span ℂ (Set.range fun i : Fin 6 ↦ e6RootSystem.root (e6SimpleIndex i)) = ⊤ := by
  have hdet : ((CartanMatrix.E 6).map (algebraMap ℤ ℂ)).det ≠ 0 := by
    have hmap : ((CartanMatrix.E 6).map (algebraMap ℤ ℂ)) =
        (algebraMap ℤ ℂ).mapMatrix (CartanMatrix.E 6) := rfl
    rw [hmap, ← RingHom.map_det, CartanMatrix.E₆_det]
    norm_num
  have hrow : (fun i : Fin 6 ↦ e6RootSystem.root (e6SimpleIndex i)) =
      fun i ↦ ((CartanMatrix.E 6).map (algebraMap ℤ ℂ)) i := by
    ext i k
    rw [← e6IndexEquiv_simple i, e6RootSystem_root_e6IndexEquiv, Matrix.map_apply,
      e6CartanMat_eq]
    have hvec : e6Vec ⟨i, by omega⟩ = Pi.single i 1 :=
      (by decide +kernel : ∀ a : Fin 6, e6Vec ⟨a, by omega⟩ = Pi.single a 1) i
    rw [hvec, Matrix.mulVec_single_one]
    have hsym : e6CartanMat.IsSymm := by rw [← e6CartanMat_eq]; exact CartanMatrix.E_isSymm 6
    simp [hsym.apply i k]
  have hli : LinearIndependent ℂ (fun i : Fin 6 ↦ e6RootSystem.root (e6SimpleIndex i)) := by
    rw [hrow]
    exact Matrix.linearIndependent_rows_of_det_ne_zero hdet
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

/-- `1` is not an eigenvalue of $\sigma_2$ on the $E_6$ root space. -/
theorem e6Sigma2_eigenspace_one_eq_bot :
    Module.End.eigenspace (e6RootSystem.weylGroupRootRep e6Sigma2) 1 = ⊥ := by
  rw [Module.End.eigenspace_def, one_smul, LinearMap.ker_eq_bot']
  intro v hv
  have hv_fix : e6Sigma2 • v = v := sub_eq_zero.mp hv
  have hpow_fix : ∀ k : ℕ, (e6Sigma2 ^ k) • v = v := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, one_smul]
    | succ k ih => rw [pow_succ', mul_smul, ih, hv_fix]
  let S : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) :=
    ∑ k ∈ Finset.range 9, e6RootSystem.weylGroupRootRep (e6Sigma2 ^ k)
  have hS_zero : S = 0 := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.zero_apply]
    have hx : x ∈ Submodule.span ℂ
        (Set.range fun i : Fin 6 ↦ e6RootSystem.root (e6SimpleIndex i)) :=
      span_e6SimpleRoots_eq_top.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨i, rfl⟩ := hy
      dsimp only [S]
      rw [LinearMap.sum_apply, ← e6IndexEquiv_simple i]
      exact e6Sigma2_sum_orbit_zero ⟨i, by omega⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul a _ _ ha => rw [map_smul, ha, smul_zero]
  have hSv := congrArg (fun f : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) ↦ f v) hS_zero
  dsimp only [S] at hSv
  rw [LinearMap.sum_apply, LinearMap.zero_apply] at hSv
  have hsum_v : (9 : ℂ) • v = 0 := by
    have h9 : ∑ _k ∈ Finset.range 9, v = (9 : ℂ) • v := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ 9 v]
      norm_num
    rw [← h9, ← hSv]
    exact (Finset.sum_congr rfl fun k _ ↦ hpow_fix k).symm
  exact (smul_eq_zero_iff_right (by norm_num : (9 : ℂ) ≠ 0)).mp hsum_v

private lemma e6_weylReflectionLength_of_eigenspace_eq_bot (σ : e6RootSystem.weylGroup)
    (heig : Module.End.eigenspace (e6RootSystem.weylGroupRootRep σ) 1 = ⊥) :
    weylReflectionLength e6RootSystem σ = 6 := by
  have hk : LinearMap.ker (e6RootSystem.weylGroupRootRep σ - 1) = ⊥ := by
    simpa [Module.End.eigenspace_def, one_smul] using heig
  have hrk := (e6RootSystem.weylGroupRootRep σ - 1).finrank_range_add_finrank_ker
  rw [hk, finrank_bot, add_zero, e6Rank_eq] at hrk
  rw [weylReflectionLength_eq_finrank_range, hrk]

/-- The second $E_6(a_1)$ representative has full reflection length $l(\sigma_2) = 6$. -/
theorem e6Sigma2_weylReflectionLength :
    weylReflectionLength e6RootSystem e6Sigma2 = 6 :=
  e6_weylReflectionLength_of_eigenspace_eq_bot e6Sigma2 e6Sigma2_eigenspace_one_eq_bot

/-- The first $E_6(a_1)$ representative has full reflection length $l(\sigma_1) = 6$. -/
theorem e6Sigma1_weylReflectionLength :
    weylReflectionLength e6RootSystem e6Sigma1 = 6 := by
  refine e6_weylReflectionLength_of_eigenspace_eq_bot e6Sigma1 ?_
  rw [Module.End.eigenspace_def, one_smul, LinearMap.ker_eq_bot']
  intro v hv
  have hv' : e6Sigma1 • v = v := sub_eq_zero.mp hv
  let u := RootPairing.weylGroup.ofIdx e6RootSystem (e6SimpleIndex 1)
  have hu2 : e6Sigma2 • (u • v) = u • v := by
    rw [← e6Sigma2_eq_conj_e6Sigma1, mul_smul, mul_smul, inv_smul_smul]
    change u • (e6Sigma1 • v) = u • v
    rw [hv']
  have hu_mem : u • v ∈ Module.End.eigenspace (e6RootSystem.weylGroupRootRep e6Sigma2) 1 := by
    rw [Module.End.mem_eigenspace_iff, one_smul]; exact hu2
  rw [e6Sigma2_eigenspace_one_eq_bot, Submodule.mem_bot] at hu_mem
  have h0 := congrArg (fun x ↦ u⁻¹ • x) hu_mem
  simpa [inv_smul_smul] using h0

/-- Linear independence of the Carter roots of `e6CarterRoots1`. -/
theorem e6CarterRoots1_linearIndependent :
    LinearIndependent ℂ (fun j ↦ e6RootSystem.root (e6CarterRoots1.idx j)) :=
  e6CarterRoots1.linearIndependent (e6Sigma1_weylReflectionLength.trans e6Rank_eq.symm)

/-- Linear independence of the unsigned Carter roots of `e6CarterRoots2Unsigned`. -/
theorem e6CarterRoots2Unsigned_linearIndependent :
    LinearIndependent ℂ (fun j ↦ e6RootSystem.root (e6CarterRoots2Unsigned.idx j)) :=
  e6CarterRoots2Unsigned.linearIndependent (e6Sigma2_weylReflectionLength.trans e6Rank_eq.symm)

/-- Linear independence of the signed Carter roots of `e6CarterRoots2`. -/
theorem e6CarterRoots2_linearIndependent :
    LinearIndependent ℂ (fun j ↦ e6RootSystem.root (e6CarterRoots2.idx j)) :=
  e6CarterRoots2.linearIndependent (e6Sigma2_weylReflectionLength.trans e6Rank_eq.symm)

end OrbitDecompositionAndLength

end Papers.arxiv_2606_23887
