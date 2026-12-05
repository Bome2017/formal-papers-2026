module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev and Nikita Gaevoy,
   "Intersection Theorems: A Potential Approach to Proof Complexity Lower Bounds",
   lipics-itcs-2026-8, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.8. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.ProofSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Cook–Reckhow Proof System Intersection

This module defines the intersection `P ⋏ Q` of two Cook–Reckhow propositional proof systems
(Definition 4 of the source paper) and p-equivalence (`PEquivalent`) on top of
`Cslib.Complexity.ProofSystem`, and proves that `interProofSystem P Q` is the meet of `P` and `Q`
in the p-simulation preorder.

## Main definitions

* `Papers.lipics_itcs_2026_8.PEquivalent`: mutual p-simulation of two proof systems.
* `Papers.lipics_itcs_2026_8.interProofSystem`: the Cook–Reckhow intersection `P ⋏ Q` of two
  proof systems `P` and `Q` for the same language `L`.

## Main results

* `Papers.lipics_itcs_2026_8.interProofSystem_frame_append`: a pair `(ζ, ξ)` of `P`- and
  `Q`-proofs of the same member `a` is an `(interProofSystem P Q)`-proof of `a`.
* `Papers.lipics_itcs_2026_8.pSimulates_interProofSystem_left`,
  `Papers.lipics_itcs_2026_8.pSimulates_interProofSystem_right`: both `P` and `Q` p-simulate
  `P ⋏ Q`.
* `Papers.lipics_itcs_2026_8.interProofSystem_pSimulates`: if both `P` and `Q` p-simulate `R`,
  then `P ⋏ Q` p-simulates `R`.
-/

public section

namespace Papers.lipics_itcs_2026_8

open Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {L : Set α}

/-- Two Cook–Reckhow proof systems are **p-equivalent** when each p-simulates the other. -/
def PEquivalent (P Q : ProofSystem enc L) : Prop :=
  P.PSimulates Q ∧ Q.PSimulates P

/-- p-equivalence is reflexive. -/
theorem PEquivalent.refl (P : ProofSystem enc L) : PEquivalent P P :=
  ⟨.refl, .refl⟩

/-- p-equivalence is symmetric. -/
theorem PEquivalent.symm {P Q : ProofSystem enc L} (h : PEquivalent P Q) : PEquivalent Q P :=
  ⟨h.2, h.1⟩

/-- p-equivalence is transitive. -/
theorem PEquivalent.trans {P Q R : ProofSystem enc L}
    (hPQ : PEquivalent P Q) (hQR : PEquivalent Q R) : PEquivalent P R :=
  ⟨hPQ.1.trans hQR.1, hQR.2.trans hPQ.2⟩

/-- The **intersection** `P ⋏ Q` of two Cook–Reckhow proof systems `P` and `Q` for `L`
(Definition 4). A proof word encodes a pair `(ζ, ξ)` as `frame ζ ++ ξ`; if `P ζ = Q ξ` then it
proves that common member of `L`, and otherwise it defaults to the fixed member `P [] ∈ L`. -/
noncomputable def interProofSystem [DecidableEq α] (P Q : ProofSystem enc L) :
    ProofSystem enc L where
  toFun π := if decide (P (unframe π) = Q (dropFrame π)) then P (unframe π) else P []
  computable := by
    have hP : ComputableInPolyTime (fun π => P (unframe π)) encBits enc :=
      P.computable.comp unframe
    have hQ : ComputableInPolyTime (fun π => Q (dropFrame π)) encBits enc :=
      Q.computable.comp dropFrame
    have hcond : ComputableInPolyTime
        (fun π => decide (P (unframe π) = Q (dropFrame π))) encBits encBool :=
      decide_eq' hP hQ
    exact hcond.ite' hP (const (P []))
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs
      · exact P.mem _
      · exact P.mem _
    · obtain ⟨ζ, hζ⟩ := P.exists_eq ha
      obtain ⟨ξ, hξ⟩ := Q.exists_eq ha
      refine ⟨frame ζ ++ ξ, ?_⟩
      simp [unframe_frame_append, dropFrame_frame_append, hζ, hξ]

/-- A framed pair of matching proofs `ζ` (in `P`) and `ξ` (in `Q`) proves their common target in
`P ⋏ Q`. -/
theorem interProofSystem_frame_append [DecidableEq α] (P Q : ProofSystem enc L)
    {ζ ξ : List Bool} {a : α} (hζ : P ζ = a) (hξ : Q ξ = a) :
    interProofSystem P Q (frame ζ ++ ξ) = a := by
  change (if decide (P (unframe (frame ζ ++ ξ)) = Q (dropFrame (frame ζ ++ ξ))) then _ else _) = a
  simp [unframe_frame_append, dropFrame_frame_append, hζ, hξ]

/-- `P` p-simulates `P ⋏ Q`. -/
theorem pSimulates_interProofSystem_left [DecidableEq α] (P Q : ProofSystem enc L) :
    P.PSimulates (interProofSystem P Q) := by
  refine ⟨fun π => if decide (P (unframe π) = Q (dropFrame π)) then unframe π else [],
    ?_, fun π => ?_⟩
  · have hP : ComputableInPolyTime (fun π => P (unframe π)) encBits enc :=
      P.computable.comp unframe
    have hQ : ComputableInPolyTime (fun π => Q (dropFrame π)) encBits enc :=
      Q.computable.comp dropFrame
    have hcond : ComputableInPolyTime
        (fun π => decide (P (unframe π) = Q (dropFrame π))) encBits encBool :=
      decide_eq' hP hQ
    exact hcond.ite' unframe (const [])
  · change P (if decide (P (unframe π) = Q (dropFrame π)) then unframe π else []) =
      if decide (P (unframe π) = Q (dropFrame π)) then P (unframe π) else P []
    split_ifs <;> rfl

/-- `Q` p-simulates `P ⋏ Q`. -/
theorem pSimulates_interProofSystem_right [DecidableEq α] (P Q : ProofSystem enc L) :
    Q.PSimulates (interProofSystem P Q) := by
  obtain ⟨ξ₀, hξ₀⟩ := Q.exists_eq (P.mem [])
  refine ⟨fun π => if decide (P (unframe π) = Q (dropFrame π)) then dropFrame π else ξ₀,
    ?_, fun π => ?_⟩
  · have hP : ComputableInPolyTime (fun π => P (unframe π)) encBits enc :=
      P.computable.comp unframe
    have hQ : ComputableInPolyTime (fun π => Q (dropFrame π)) encBits enc :=
      Q.computable.comp dropFrame
    have hcond : ComputableInPolyTime
        (fun π => decide (P (unframe π) = Q (dropFrame π))) encBits encBool :=
      decide_eq' hP hQ
    exact hcond.ite' dropFrame (const ξ₀)
  · change Q (if decide (P (unframe π) = Q (dropFrame π)) then dropFrame π else ξ₀) =
      if decide (P (unframe π) = Q (dropFrame π)) then P (unframe π) else P []
    split_ifs with h
    · exact (of_decide_eq_true h).symm
    · exact hξ₀

/-- Universal property of intersection: if both `P` and `Q` p-simulate `R`, then `P ⋏ Q`
p-simulates `R`. -/
theorem interProofSystem_pSimulates [DecidableEq α] {P Q R : ProofSystem enc L}
    (hPR : P.PSimulates R) (hQR : Q.PSimulates R) :
    (interProofSystem P Q).PSimulates R := by
  obtain ⟨tP, htP, hP⟩ := hPR
  obtain ⟨tQ, htQ, hQ⟩ := hQR
  refine ⟨fun π => frame (tP π) ++ tQ π, ?_, fun π => ?_⟩
  · have hpair : ComputableInPolyTime (fun π => (tP π, tQ π)) encBits (encPair encBits encBits) :=
      htP.prod htQ
    exact encoding_comp hpair
  · exact interProofSystem_frame_append P Q (hP π) (hQ π)

/-- Concrete non-vacuity witness: intersecting a proof system with itself is p-equivalent to
itself. -/
theorem pEquivalent_interProofSystem_self [DecidableEq α] (P : ProofSystem enc L) :
    PEquivalent (interProofSystem P P) P :=
  ⟨interProofSystem_pSimulates .refl .refl, pSimulates_interProofSystem_left P P⟩

end Papers.lipics_itcs_2026_8
